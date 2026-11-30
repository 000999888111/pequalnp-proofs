import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87557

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3936921728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x40c361bc00cd9b68#64 ++ 0x02061b0de0066cdb#64 ++ 0xe7c7e3fc07ffffff#64 ++ 0xff3e3f1fe03fffff#64 : BitVec 256),
   (0x2a18ac55ba22c5a4#64 ++ 0x0950c562add1162d#64 ++ 0xfa38fc7ffa23c7ea#64 ++ 0xffd1c7e3ffd11e3f#64 : BitVec 256),
   (0x942d168adc3468c2#64 ++ 0x04a168b456e1a346#64 ++ 0xfc3f1f8ffc3c78f3#64 ++ 0x5fe1f8fc7fe1e3c7#64 : BitVec 256),
   (0x1f401f606f407601#64 ++ 0x20fa00fb037a03b0#64 ++ 0x7fc01ff07fc07f1c#64 ++ 0x6bfe00ff83fe03f8#64 : BitVec 256),
   (0xbfbec00077bb0000#64 ++ 0x95fdf60003bdd800#64 ++ 0xbfffe0007fff801f#64 ++ 0x8dffff0003fffc00#64 : BitVec 256),
   (0x5ff7fbff00000000#64 ++ 0x7affbfdff8000000#64 ++ 0xdfffffff80000000#64 ++ 0x0efffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x1500000045000000 0x00a8000002280000 0x05c0000005c00014 0x002e0000002e0000

def z1 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z2 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z3 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z4 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xdfffffff80000000 0x0efffffffc000000

def z5 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z6 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z7 : W := mkw 0x1425128a00000000 0x00a1289450000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z8 : W := mkw 0x2a18800032220000 0x0150c40001911000 0xba38e0007a23800a 0x8dd1c70003d11c00

def z9 : W := mkw 0x5fd2fb7500000000 0x7afe97dba8000000 0x5fc0fff000000000 0x0afe07ff80000000

def z10 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x18381c0380000000 0x00c1c0e01c000000

def z11 : W := mkw 0x942c000054300000 0x04a1600002a18000 0xbc3f00007c3c0013 0x0de1f80003e1e000

def z12 : W := mkw 0xbf3cac55ff32c5a4 0x9df9e562aff9962d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z13 : W := mkw 0x6bdaed75ba22c5a4 0x7b5ed76badd1162d 0xfbf8fc7ffa23c7ea 0xffdfc7e3ffd11e3f

def z14 : W := mkw 0x000004004c006000 0x0000002002600300 0x200000007c007810 0x4100000003e003c0

def z15 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0x200000007c3c78f3 0x5100000003e1e3c7

def z16 : W := mkw 0x0000000045403201 0x00000000022a0190 0x0000000005c03814 0x00000000002e01c0

def z17 : W := mkw 0x1f001e406f006401 0x20f800f203780320 0x18001c0078000000 0x00c000e003c00000

def z18 : W := mkw 0x40c341a800cd1a48 0x02061a0d400668d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z19 : W := mkw 0x9425128a44142842 0x04a128945220a142 0x04070380041c3811 0x0020381c0020e1c0

def z20 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0x200000007a23c7ea 0xf100000003d11e3f

def z21 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z22 : W := mkw 0x942c0400dc304080 0x04a1602006e18204 0xfc3f1c0ffc3c40f3 0x5fe1f8e07fe1e207

def z23 : W := mkw 0x2a10a85522028524 0x09508542a9101429 0xda38fc7f82038708 0xaed1c7e3fc101c38

def z24 : W := mkw 0x2a10ac55aa02c5a4 0x09508562ad50162d 0x4200fc7f8203c7e8 0xf21007e3fc101e3f

def z25 : W := mkw 0x0b40096023401601 0x205a004b011a00b0 0x03c0007003c0070c 0x201e0003801e0038

def z26 : W := mkw 0x5ff7fbff23401601 0x7affbfdff91a00b0 0xdfffffff83c0070c 0x2efffffffc1e0038

def z27 : W := mkw 0x3f92c000678b0000 0x91fc9600033c5800 0x3fc0e0007fc3801c 0x89fe070003fe1c00

def z28 : W := mkw 0x20080400ba224484 0x0100402005d11224 0x0000000078000000 0x0000000003c00000

def z29 : W := mkw 0x2a188c41ba224484 0x0950c4620dd11224 0x18381c03f8000000 0x00c1c0e01fc00000

def z30 : W := mkw 0xbfbfd28a77bf2842 0x95fdfe9453bdf942 0xbfffe3807fffb81f 0x8dffff1c03fffdc0

def z31 : W := mkw 0x00401f6008407601 0x200200fb004203b0 0x67c01ff007c07f1c 0x6b3e00ff803e03f8

def z32 : W := mkw 0x1f50bb7500000000 0x28fa85dba8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z33 : W := mkw 0x4083609c008d8968 0x02041b04e0046c4b 0x8007e00c003f80e3 0x94003f006001fc07

def z34 : W := mkw 0x0a10ac552a004400 0x08508562a9500220 0xfa38fc7ffa004708 0x6fd1c7e3ffd00238

def z35 : W := mkw 0x4083609c008d8968 0x02041b04e0046c4b 0xa7c7e00c07ff80ff 0x9d3e3f00603ffc07

def z36 : W := mkw 0xb5ae400077bb0000 0x95ad720003bdd800 0x25c700007fff801f 0x812e380003fffc00

def z37 : W := mkw 0xbfbeec55ffbbc5a4 0x9dfdf762affdde2d 0xfffffc7fffffc7ff 0xffffffe3fffffe3f

def z38 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x240703807c3c78f3 0x5120381c03e1e3c7

def z39 : W := mkw 0x4bd2e97500c99328 0x7a5e974ba8064c99 0x03c0e07003c3870c 0xa01e0703801e1c38

def z40 : W := mkw 0x1fb6c00000000000 0x10fdb60000000000 0x9fffe00000000000 0x0cffff0000000000

def z41 : W := mkw 0xfffffbff77bb0000 0xffffffdffbbdd800 0xffffffffffff801f 0x8ffffffffffffc00

def z42 : W := mkw 0x5fb7fadf00000000 0x7afdbfd6f8000000 0x983ffc0f80000000 0x04c1ffe07c000000

def z43 : W := mkw 0x80080000903408c2 0x040040000481a046 0x00000000003c00e3 0x100000000001e007

def z44 : W := mkw 0xa00804007ffb7601 0x8500402003ffdbb0 0x200000007fffff1f 0xe100000003fffff8

def z45 : W := mkw 0xa008000077bb0000 0x8500400003bdd800 0x200000007fff801f 0x8100000003fffc00

def z46 : W := mkw 0xbffeff75fffbf7a5 0xbdfff7fbafffdfbd 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x0040012000401200 0x0002000900020090 0x400003f000007f00 0x6200001f800003f8

def z48 : W := mkw 0x004005206f407601 0x00020029037a03b0 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z49 : W := mkw 0x5ff7fbff00c99328 0x7affbfdff8064c99 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z50 : W := mkw 0x1f651fea6f407601 0x20fb28ff537a03b0 0xffff1fffffc07f1c 0x6ffff8fffffe03f8

def z51 : W := mkw 0x8009168adc3468c2 0x040048b456e1a346 0x60001f8ffc3c78f3 0x530000fc7fe1e3c7

def z52 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z53 : W := mkw 0x7fffffffba22c5a4 0x7bfffffffdd1162d 0xfffffffffa23c7ea 0xffffffffffd11e3f

def z54 : W := mkw 0x0000000000040840 0x0000000000002042 0x20000000043c78f3 0x510000000021e3c7

def z55 : W := mkw 0x40413ffc0844ff69 0x220209ffe04227fb 0x40001ffc00007fe0 0x720000ffe00003ff

def z56 : W := mkw 0x5fc37ffc6fcdff69 0x22fe1bffe37e6ffb 0xffc7fffc7fffffff 0xfffe3fffe3ffffff

def z57 : W := mkw 0x40b7e09f00000000 0x5a05bf04f8000000 0x803fe00f80000000 0x0401ff007c000000

def z58 : W := mkw 0x6adbedfdbaefdfec 0x0b56df6fedd77eff 0xffffffffffffffff 0xffffffffffffffff

def z59 : W := mkw 0xe0bfe09c10bf8968 0x9705ff04e085fc4b 0x803fe00c003f80e3 0x9401ff006001fc07

def z60 : W := mkw 0x5ff7fbff67000000 0x7affbfdffb380000 0xffffffffffc0001c 0x0ffffffffffe0000

def z61 : W := mkw 0xbe3dbedffe36ede6 0x0df1edf6fff1b76f 0xfe3ffffffe3ffffb 0xfff1fffffff1ffff

def z62 : W := mkw 0x0000000000890000 0x0000000000044800 0x2000000007ff801f 0x81000000003ffc00

def z63 : W := mkw 0x404121bc00449b68 0x0202090de00224db 0x400003fc00007fe0 0x7200001fe00003ff

def z64 : W := mkw 0xffffe1bc77ff9b68 0x97ffff0de3bffcdb 0xffffe3fc7fffffff 0xffffff1fe3ffffff

def z65 : W := mkw 0x0a00084022000400 0x0050004201100020 0x0200007002000708 0x2010000380100038

def z66 : W := mkw 0x14081600dc206080 0x00a040b006e10304 0xfc381f8ffc2078f2 0x5fe1c0fc7fe103c7

def z67 : W := mkw 0x40c341a800cd9b68 0x02061a0d40066cdb 0x25c7038007ffffff 0xf12e381c003fffff

def z68 : W := mkw 0x0000000000000000 0x0000000000000000 0xe000000c002040e2 0x5f00000060010207

def z69 : W := mkw 0x00002c558800c5a4 0x08000162ac40062d 0x40001c7f800047e0 0x720000e3fc00023f

def z70 : W := mkw 0x2b92c000238b0000 0x915c9600011c5800 0x03c0e00003c3800c 0x801e0700001e1c00

def z71 : W := mkw 0x1424120200000000 0x00a1209010000000 0x18381c0380000000 0x00c1c0e01c000000

def z72 : W := mkw 0x54e773be00000000 0x02a73b9df0000000 0xdfffffff80000000 0x0efffffffc000000

def z73 : W := mkw 0x0a000c402a004400 0x0050006201500220 0x7a001c707a004708 0x6bd000e383d00238

def z74 : W := mkw 0x1f401b6000000000 0x20fa00db00000000 0x5fc01ff000000000 0x0afe00ff80000000

def z75 : W := mkw 0x1f349e436f006401 0x78f9a4f21b780320 0x18381c03f8000000 0x00c1c0e01fc00000

def z76 : W := mkw 0x0000040008407601 0x00000020004203b0 0x0000000000007f00 0x60000000000003f8

def z77 : W := mkw 0x54b7f29f00000000 0x5aa5bf94f8000000 0xdc3fff8f80000000 0x0ee1fffc7c000000

def z78 : W := mkw 0x00401f6008407601 0x200200fb004203b0 0x40001ff000007f00 0x620000ff800003f8

def z79 : W := mkw 0xa0bec00010bb0000 0x9505f6000085d800 0x803fe000003f8003 0x8401ff000001fc00

def z80 : W := mkw 0x4bd2e97500000000 0x7a5e974ba8000000 0xdbf8fc7f80000000 0x0edfc7e3fc000000

def z81 : W := mkw 0x0001008800040840 0x0000080440002042 0xe407038c043c78f3 0x5f20381c6021e3c7

def z82 : W := mkw 0x40c2613400c99328 0x02061309a0064c99 0xa7c7e07007ff871f 0xad3e3f03803ffc38

def z83 : W := mkw 0x00090488982448c0 0x0000482444c12246 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z84 : W := mkw 0x9425128a44142842 0x04a128945220a142 0xe407038c043c78f3 0x5f20381c6021e3c7

def z85 : W := mkw 0x5fe75fea6f407601 0x72ff3aff537a03b0 0x7fc71ff07fc07f1c 0x6bfe38ff83fe03f8

def z86 : W := mkw 0x3f58bf75ff62f7a5 0x29fac5fbaffb17bd 0xfff8ffffffe3fffe 0xffffc7ffffff1fff

def z87 : W := mkw 0x802c000290300082 0x0401600014818004 0x0038000380000000 0x0001c0001c000000

def z88 : W := mkw 0x140016004c006000 0x00a000b002600300 0x7c001f807c007810 0x4be000fc03e003c0

def z89 : W := mkw 0x802d008a903408c2 0x040168045481a046 0x803f000f803c00e3 0x1401f8007c01e007

def z90 : W := mkw 0x0008040098204080 0x0000402004c10204 0xf8381c0ff82040e2 0x5fc1c0e07fc10207

def z91 : W := mkw 0x0000000000cd9b68 0x0000000000066cdb 0x2000000007ffffff 0xf1000000003fffff

def z92 : W := mkw 0x1f34800000000000 0x10f9a40000000000 0x1838000000000000 0x00c1c00000000000

def z93 : W := mkw 0x40b7e09f008d8968 0x5a05bf04f8046c4b 0x803fe00f803f80e3 0x9401ff007c01fc07

def z94 : W := mkw 0x2a18a85532220000 0x0950c542a9911000 0xfa38fc7ffa23800a 0x8fd1c7e3ffd11c00

def z95 : W := mkw 0x0140012001401201 0x200a0009000a0090 0x01c0000001c00004 0x000e0000000e0000

def z96 : W := mkw 0x000004006f407601 0x00000020037a03b0 0x200000007fc07f1c 0x6100000003fe03f8

def z97 : W := mkw 0x6bd2e97522028524 0x7b5e974ba9101429 0x03c0e07002038708 0xa01e070380101c38

def z98 : W := mkw 0x404137be8844fbea 0x020209bdf44227df 0x40001fff80007fe0 0x720000fffc0003ff

def z99 : W := mkw 0xbf3c800077320000 0x95f9e40003b99000 0x1838000078000000 0x00c1c00003c00000

def z100 : W := mkw 0x40c2613400c99328 0x02061309a0064c99 0xe3c0e07c03e3c7ee 0xff1e0703e01f1e3f

def z101 : W := mkw 0x9424000044100000 0x04a1200002208000 0x04070000041c0011 0x002038000020e000

def z102 : W := mkw 0x40c361bc00000000 0x02061b0de0000000 0xc7c7e3fc00000000 0x0e3e3f1fe0000000

def z103 : W := mkw 0x80080400dc306082 0x0400402006e18304 0x0000000078000000 0x0000000003c00000

def z104 : W := mkw 0x942c1602dc306082 0x04a160b016e18304 0x18381c03f8000000 0x00c1c0e01fc00000

def z105 : W := mkw 0x0000000000000000 0x0000000000000000 0xd8381c0f80000000 0x0ec1c0e07c000000

def z106 : W := mkw 0xab9ac00077bb0000 0x955cd60003bdd800 0x23c0e0007fff801f 0x811e070003fffc00

def z107 : W := mkw 0x0009168a982468c2 0x000048b454c12346 0xf8381f8ff82078e2 0x5fc1c0fc7fc103c7

def z108 : W := mkw 0x0a10a85500008120 0x08508542a8000409 0xfa38fc7f8223c7ea 0xffd1c7e3fc111e3f

def z109 : W := mkw 0x0000000000c99328 0x0000000000064c99 0x0000000003c3870c 0xa0000000001e1c38

def z110 : W := mkw 0x5ff7fbff00890000 0x7affbfdff8044800 0xffffffff87ff801f 0x8ffffffffc3ffc00

def z111 : W := mkw 0x1f401b6067000000 0x20fa00db03380000 0x7fc01ff07fc0001c 0x0bfe00ff83fe0000

def z112 : W := mkw 0x9f6c1f607f707601 0x24fb60fb03fb83b0 0xffff1ff07ffc7f1f 0x6ffff8ff83ffe3f8

def z113 : W := mkw 0x802c000010300000 0x0401600000818000 0x803f0000003c0003 0x0401f8000001e000

def z114 : W := mkw 0x1f00000067000000 0x00f8000003380000 0x3fc000007fc0001c 0x09fe000003fe0000

def z115 : W := mkw 0x40412dfd8844dfec 0x0a02096fec4226ff 0x40001fff80007fe0 0x720000fffc0003ff

def z116 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x58381f8ff80078e0 0x52c1c0fc7fc003c7

def z117 : W := mkw 0x3f18ac55ff22c5a4 0x09f8c562aff9162d 0xfff8fc7fffe3c7fe 0xffffc7e3ffff1e3f

def z118 : W := mkw 0x3f481f60ff62f7a5 0x21fa40fb07fb17bd 0x7fc01ff07fe3fffe 0xfbfe00ff83ff1fff

def z119 : W := mkw 0x55e753aa00000000 0x72af3a9d50000000 0x05c7038000000000 0x002e381c00000000

def z120 : W := mkw 0xd4e773be44ddbb6a 0x06a73b9df226eddb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z121 : W := mkw 0x1fb6da4300000000 0x78fdb6d218000000 0x9ffffc0380000000 0x0cffffe01c000000

def z122 : W := mkw 0x0000201400008120 0x00000100a0000409 0xe200e07c0223c7ea 0xff100703e0111e3f

def z123 : W := mkw 0x0a00000022000000 0x0050000001100000 0x3a0000007a000008 0x09d0000003d00000

def z124 : W := mkw 0x7ffffbff902281a4 0x7bffffdffc81140d 0xdfffffff802380e2 0x9efffffffc011c07

def z125 : W := mkw 0xd4bff69fdc3468c2 0x5ea5ffb4fee1a346 0xfc3fff8ffc3c78f3 0x5fe1fffc7fe1e3c7

def z126 : W := mkw 0x4ad3e9fd00000000 0x0a569f4fe8000000 0xdfffffff80000000 0x0efffffffc000000

def z127 : W := mkw 0x40c2613400c99328 0x02061309a0064c99 0x03c0e07003c3870c 0xa01e0703801e1c38

def z128 : W := mkw 0x000824149820c1a0 0x00004120a4c1060d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z129 : W := mkw 0x802d048adc3468c2 0x0401682456e1a346 0xa03f000ffc3c78f3 0x5501f8007fe1e3c7

def z130 : W := mkw 0xd5e761bc45dd9b68 0x96af3b0de22eecdb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z131 : W := mkw 0xfffffbff77ff9b68 0xffffffdffbbffcdb 0xffffffffffffffff 0xffffffffffffffff

def z132 : W := mkw 0x55c353a845cd3a49 0x22ae1a9d422e69d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z133 : W := mkw 0xbffedf607ffb7601 0xb5fff6fb03ffdbb0 0xfffffff07fffff1f 0xefffffff83fffff8

def z134 : W := mkw 0x60cb65bcbaefdfec 0x03065b2de5d77eff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z135 : W := mkw 0x20082c55ba22c5a4 0x09004162add1162d 0x60001c7ffa23c7ea 0xf30000e3ffd11e3f

def z136 : W := mkw 0x0000000000401200 0x0000000000020090 0x2000000007c07f1c 0x61000000003e03f8

def z137 : W := mkw 0xd4af769edcbde9ea 0x06a57bb4f6e5ef4f 0xfc3fff8ffc3ff8f3 0xdfe1fffc7fe1ffc7

def z138 : W := mkw 0x2a18a855902281a4 0x0950c542ac81140d 0xda38fc7f802380e2 0x9ed1c7e3fc011c07

def z139 : W := mkw 0x0a10884100000000 0x0850844208000000 0x18381c0380000000 0x00c1c0e01c000000

def z140 : W := mkw 0xd46d37bedc74fbea 0x06a369bdf6e3a7df 0xfc3f1ffffc3c7ff3 0x7fe1f8ffffe1e3ff

def z141 : W := mkw 0x00002c558800c5a4 0x08000162ac40062d 0xe200fc7f8223c7ea 0xff1007e3fc111e3f

def z142 : W := mkw 0x4ab7e8df00000000 0x5a55bf46f8000000 0xda3ffc7f80000000 0x0ed1ffe3fc000000

def z143 : W := mkw 0x1f651bea00000000 0x20fb28df50000000 0xdfff1fff80000000 0x0efff8fffc000000

def z144 : W := mkw 0x54653bff00000000 0x6aa329dff8000000 0xdc3f1fff80000000 0x0ee1f8fffc000000

def z145 : W := mkw 0x5ff7fbff00401200 0x7affbfdff8020090 0xffffffff87c07f1c 0x6ffffffffc3e03f8

def z146 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0x0200e07000000000 0x0010070380000000

def z147 : W := mkw 0x0001128a00000000 0x0000089450000000 0x40001f8f80000000 0x020000fc7c000000

def z148 : W := mkw 0x0001168a880468c2 0x000008b454402346 0x40001f8f800078e0 0x520000fc7c0003c7

def z149 : W := mkw 0x6abfecdfba22c5a4 0x5b55ff66fdd1162d 0xfa3ffc7ffa23c7ea 0xffd1ffe3ffd11e3f

def z150 : W := mkw 0xbfbfd68affbf68c2 0x95fdfeb457fdfb46 0xffffff8ffffff8ff 0xdffffffc7fffffc7

def z151 : W := mkw 0x1f749f636f407601 0x78fba4fb1b7a03b0 0x7ff81ff3ffc07f1c 0x6bffc0ff9ffe03f8

def z152 : W := mkw 0x1f40012067401200 0x00fa0009033a0090 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z153 : W := mkw 0x5ff7fbff008d8968 0x7affbfdff8046c4b 0xdfffffff803f80e3 0x9efffffffc01fc07

def z154 : W := mkw 0x1f401f602a004400 0x20fa00fb01500220 0x7fc01ff07a004708 0x6bfe00ff83d00238

def z155 : W := mkw 0x0a000c406f407601 0x00500062037a03b0 0x7a001c707fc07f1c 0x6bd000e383fe03f8

def z156 : W := mkw 0x7ffffbff32220000 0x7bffffdff9911000 0xfffffffffa23800a 0x8fffffffffd11c00

def z157 : W := mkw 0x4a51bbff00000000 0x6a528ddff8000000 0xda38ffff80000000 0x0ed1c7fffc000000

def z158 : W := mkw 0x80090488dc3468c2 0x0400482446e1a346 0xe407038c7c3c78f3 0x5f20381c63e1e3c7

def z159 : W := mkw 0x144017204c407200 0x00a200b902620390 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z160 : W := mkw 0xd4ef77bedcfdfbea 0x06a77bbdf6e7efdf 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0xffffd3aa77bb0000 0xf7fffe9d53bdd800 0xbfffe3807fff801f 0x8dffff1c03fffc00

def z162 : W := mkw 0x4bd2e97500000000 0x7a5e974ba8000000 0x03c0e07000000000 0x001e070380000000

def z163 : W := mkw 0x3e3dbedfba22c5a4 0x09f1edf6fdd1162d 0xfe3ffffffa23c7ea 0xfff1ffffffd11e3f

def z164 : W := mkw 0x0040012000401200 0x0002000900020090 0x67c003f007c07f1c 0x6b3e001f803e03f8

def z165 : W := mkw 0x5ff7ffff6f407601 0x7affbffffb7a03b0 0xffffffffffc07f1c 0x6ffffffffffe03f8

def z166 : W := mkw 0x0025008a00000000 0x0001280450000000 0x803f000f80000000 0x0401f8007c000000

def z167 : W := mkw 0xe0ffe1bc10ff9b68 0x9707ff0de087fcdb 0xe7ffe3fc07ffffff 0xff3fff1fe03fffff

def z168 : W := mkw 0x40413bff00449b68 0x6a0209dff80224db 0x40001fff80007fe0 0x720000fffc0003ff

def z169 : W := mkw 0xa08a400077bb0000 0x8504520003bdd800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z170 : W := mkw 0xc0cb65bcdcfdfbea 0x06065b2de6e7efdf 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z171 : W := mkw 0x0040012000401200 0x0002000900020090 0x05c0038005c03814 0x002e001c002e01c0

def z172 : W := mkw 0xbfbec4007ffb7601 0x95fdf62003ffdbb0 0xbfffe0007fffff1f 0xedffff0003fffff8

def z173 : W := mkw 0xfefffffffeffffee 0x0ff7fffffff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z174 : W := mkw 0xbe3c9e43fe326486 0x0df1e4f21ff19324 0x18381c03f8000000 0x00c1c0e01fc00000

def z175 : W := mkw 0x95a6400045990000 0x94ad3200022cc800 0x05c7000005dc0015 0x002e3800002ee000

def z176 : W := mkw 0x8025008a00140842 0x040128045000a042 0x00070000001c0001 0x000038000000e000

def z177 : W := mkw 0x1540132045403201 0x20aa0099022a0190 0x05c0038005c03814 0x002e001c002e01c0

def z178 : W := mkw 0x4092e01500000000 0x5a049700a8000000 0x0000e00000000000 0x0000070000000000

def z179 : W := mkw 0x9f481f60ff747ec3 0x24fa40fb07fba3f6 0x7fc01ff07ffc7fff 0x7bfe00ff83ffe3ff

def z180 : W := mkw 0x00401f606f407601 0x200200fb037a03b0 0x60001ff07fc07f1c 0x630000ff83fe03f8

def z181 : W := mkw 0x404121bc00449b68 0x0202090de00224db 0x67c003fc07c07ffc 0x7b3e001fe03e03ff

def z182 : W := mkw 0x0a10800000000000 0x0050840000000000 0x9a38e00000000000 0x0cd1c70000000000

def z183 : W := mkw 0x9fb6c00045990000 0x94fdb600022cc800 0x9fffe00005dc0015 0x0cffff00002ee000

def z184 : W := mkw 0x0000000023401601 0x00000000011a00b0 0x0000000003c0070c 0x20000000001e0038

def z185 : W := mkw 0xffffedfdffffdfec 0x9fffff6feffffeff 0xffffffffffffffff 0xffffffffffffffff

def z186 : W := mkw 0x942c1602dc306082 0x04a160b016e18304 0xf8381c0ff82040e2 0x5fc1c0e07fc10207

def z187 : W := mkw 0x2018a4159822c1a4 0x0900c520acc1160d 0xf838fc0ff823c0e2 0xdfc1c7e07fc11e07

def z188 : W := mkw 0x40f7fbff00000000 0x7a07bfdff8000000 0xc03fffff80000000 0x0601fffffc000000

def z189 : W := mkw 0xdfffffffdc3468c2 0x7efffffffee1a346 0xfffffffffc3c78f3 0x5fffffffffe1e3c7

def z190 : W := mkw 0x1500120045002001 0x20a8009002280100 0x0000000000000000 0x0000000000000000

def z191 : W := mkw 0x140016004c006000 0x00a000b002600300 0x18001c0078000000 0x00c000e003c00000

def z192 : W := mkw 0x0000201400000000 0x00000100a0000000 0xc200e07c00000000 0x0e100703e0000000

def z193 : W := mkw 0x9f3d9ecbdc3468c2 0x7cf9ecf65ee1a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z194 : W := mkw 0x5fc361bc67cd9b68 0x02fe1b0de33e6cdb 0xffc7e3fc7fffffff 0xfffe3f1fe3ffffff

def z195 : W := mkw 0x942d168adcfdfbea 0x04a168b456e7efdf 0xfc3f1f8fffffffff 0xffe1f8fc7fffffff

def z196 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x2200e0707a23c7ea 0xf110070383d11e3f

def z197 : W := mkw 0x404121bc00000000 0x0202090de0000000 0x400003fc00000000 0x0200001fe0000000

def z198 : W := mkw 0xb4bfd68adcbf68c2 0x95a5feb456e5fb46 0xfc3fff8ffc3ff8f3 0xdfe1fffc7fe1ffc7

def z199 : W := mkw 0x94af568adcbd68c2 0x04a57ab456e5eb46 0xffffff8ffffff8ff 0xdffffffc7fffffc7

def z200 : W := mkw 0x0b400d606f407601 0x205a006b037a03b0 0x23c000707fc07f1c 0x611e000383fe03f8

def z201 : W := mkw 0x942d128a54300000 0x04a1689452a18000 0xfc3f1f8ffc3c0013 0x0fe1f8fc7fe1e000

def z202 : W := mkw 0x0000000000cd1a48 0x00000000000668d2 0x0000000005dc3815 0x00000000002ee1c0

def z203 : W := mkw 0x20080000902281a4 0x010040000481140d 0x00000000002380e2 0x9000000000011c07

def z204 : W := mkw 0x9425168acc1468c2 0x04a128b45660a346 0x44071f8f841c78f1 0x522038fc7c20e3c7

def z205 : W := mkw 0x1425168a880468c2 0x00a128b454402346 0xdc3f1f8f800078e0 0x5ee1f8fc7c0003c7

def z206 : W := mkw 0x802d008a903408c2 0x040168045481a046 0xe43f038f843c78f3 0x5f21f81c7c21e3c7

def z207 : W := mkw 0x942d008ad43408c2 0x04a1680456a1a046 0xbc3f000ffc3c00f3 0x1de1f8007fe1e007

def z208 : W := mkw 0x2b92e855238b8524 0x995c9742a91c5c29 0x03c0e07003c3870c 0xa01e0703801e1c38

def z209 : W := mkw 0x2a10ac552a02c524 0x09508562a9501629 0x7a00fc707a03c708 0xebd007e383d01e38

def z210 : W := mkw 0x802d168a983468c2 0x040168b454c1a346 0xc03f1f8f803c78e3 0x5601f8fc7c01e3c7

def z211 : W := mkw 0x0b400d602b405601 0x205a006b015a02b0 0x7bc01c707bc0470c 0x6bde00e383de0238

def z212 : W := mkw 0x1f359acb00000000 0x78f9acd658000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z213 : W := mkw 0x9fa6400067990000 0x94fd3200033cc800 0x3fc700007fdc001d 0x09fe380003fee000

def z214 : W := mkw 0xbfbed6007fbb6000 0x95fdf6b003fddb00 0xffffff807ffff81f 0xcffffffc03ffffc0

def z215 : W := mkw 0xbfbffedfffbfede6 0x9dfdfff6fffdff6f 0xffffffffffffffff 0xffffffffffffffff

def z216 : W := mkw 0x95ae400055b90000 0x94ad720002adc800 0xbdff00007dfc0017 0x0deff80003efe000

def z217 : W := mkw 0x1fb6e85500000000 0x18fdb742a8000000 0xdffffc7f80000000 0x0effffe3fc000000

def z218 : W := mkw 0x5ff7ffff08407601 0x7affbffff84203b0 0xdfffffff80007f00 0x6efffffffc0003f8

def z219 : W := mkw 0x40c2613400000000 0x02061309a0000000 0x03c0e07000000000 0x001e070380000000

def z220 : W := mkw 0x0a000c402a004400 0x0050006201500220 0x18001c0078000000 0x00c000e003c00000

def z221 : W := mkw 0x0b00084023000401 0x2058004201180020 0x0000000000000000 0x0000000000000000

def z222 : W := mkw 0x1400000044000000 0x00a0000002200000 0x3c0000007c000010 0x09e0000003e00000

def z223 : W := mkw 0x1540132045403201 0x20aa0099022a0190 0x67c003f007c07f1c 0x6b3e001f803e03f8

def z224 : W := mkw 0x5ff7fbff00cd1a48 0x7affbfdff80668d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z225 : W := mkw 0x0b401f602b407601 0x205a00fb015a03b0 0x43c01ff003c07f0c 0x621e00ff801e03f8

def z226 : W := mkw 0x40c361bc00401200 0x02061b0de0020090 0xe7c7e3fc07c07f1c 0x6f3e3f1fe03e03f8

def z227 : W := mkw 0x2a18ac55ff62f7a5 0x0950c562affb17bd 0xfa38fc7fffe3fffe 0xffd1c7e3ffff1fff

def z228 : W := mkw 0x94081600dc3468c2 0x04a040b006e1a346 0x7c001f807c3c78f3 0x5be000fc03e1e3c7

def z229 : W := mkw 0x154017206f407601 0x20aa00b9037a03b0 0x25c003807fc07f1c 0x612e001c03fe03f8

def z230 : W := mkw 0x142d168a98204080 0x00a168b454c10204 0xfc3f1f8ff82040e2 0x5fe1f8fc7fc10207

def z231 : W := mkw 0x4bd3e9fd00000000 0x7a5e9f4fe8000000 0xc7c7e3fc00000000 0x0e3e3f1fe0000000

def z232 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z233 : W := mkw 0x20080400ff62f7a5 0x0100402007fb17bd 0x200000007fe3fffe 0xf100000003ff1fff

def z234 : W := mkw 0x5ff7fbff45403201 0x7affbfdffa2a0190 0xdfffffff85c03814 0x0efffffffc2e01c0

def z235 : W := mkw 0x9f6d1feaff747ec3 0x24fb68ff57fba3f6 0xffff1ffffffc7fff 0x7ffff8ffffffe3ff

def z236 : W := mkw 0xd4ef77bedc3468c2 0x06a77bbdf6e1a346 0xfffffffffc3c78f3 0x5fffffffffe1e3c7

def z237 : W := mkw 0x1400120044002000 0x00a0009002200100 0x0400038004003810 0x0020001c002001c0

def z238 : W := mkw 0x0040096000401601 0x2002004b000200b0 0x0000007000000700 0x2000000380000038

def z239 : W := mkw 0xbe3d9ecbfe366cc6 0x0df1ecf65ff1b366 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z240 : W := mkw 0x942d3edfdc34ede6 0x0ca169f6fee1a76f 0xfc3f1ffffc3c7ff3 0x7fe1f8ffffe1e3ff

def z241 : W := mkw 0xfffee97577bb0000 0xfffff74babbdd800 0xbfffe0707fff801f 0x8dffff0383fffc00

def z242 : W := mkw 0xbfbec400ffbbc5a4 0x95fdf62007fdde2d 0xbfffe0007fffc7ff 0xfdffff0003fffe3f

def z243 : W := mkw 0x40413bff00000000 0x6a0209dff8000000 0x40001fff80000000 0x020000fffc000000

def z244 : W := mkw 0x0008040098204080 0x0000402004c10204 0x18381c03f8000000 0x00c1c0e01fc00000

def z245 : W := mkw 0xa0080400fe36ede6 0x0500402007f1b76f 0x200000007e3ffffb 0xf100000003f1ffff

def z246 : W := mkw 0xa008000077ff9b68 0x8500400003bffcdb 0x200000007fffffff 0xf100000003ffffff

def z247 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x83c7e07c03ff87ef 0xb41e3f03e01ffc3f

def z248 : W := mkw 0xbfbec400ffbf68c2 0x95fdf62007fdfb46 0xbfffe0007ffff8ff 0xddffff0003ffffc7

def z249 : W := mkw 0x1400120000000000 0x00a0009000000000 0x5c001f8000000000 0x0ae000fc00000000

def z250 : W := mkw 0x1fb6c00067000000 0x10fdb60003380000 0xbfffe0007fc0001c 0x0dffff0003fe0000

def z251 : W := mkw 0xbfbec00077ff9b68 0x95fdf60003bffcdb 0xbfffe0007fffffff 0xfdffff0003ffffff

def z252 : W := mkw 0x5f75bbff00000000 0x7afbaddff8000000 0x58381fff80000000 0x02c1c0fffc000000

def z253 : W := mkw 0x55e753aa45403201 0x72af3a9d522a0190 0x05c7038005c03814 0x002e381c002e01c0

def z254 : W := mkw 0xc0bfe09f903408c2 0x5e05ff04fc81a046 0x803fe00f803c00e3 0x1401ff007c01e007

def z255 : W := mkw 0x0b40096023401601 0x205a004b011a00b0 0x67c003f007c07f1c 0x6b3e001f803e03f8

def z256 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x58381c7ff80047e0 0x72c1c0e3ffc0023f

def z257 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x85c7e38c05ffb8f7 0x942e3f1c602ffdc7

def z258 : W := mkw 0x4bd2e97523401601 0x7a5e974ba91a00b0 0x03c0e07003c0070c 0x201e0703801e0038

def z259 : W := mkw 0x0001128a00042842 0x0000089450002142 0x0000038000003800 0x0000001c000001c0

def z260 : W := mkw 0x5ff7fbff00008120 0x7affbfdff8000409 0xffffffff8223c7ea 0xfffffffffc111e3f

def z261 : W := mkw 0xc0af609e90bd89ea 0x06057b04f485ec4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z262 : W := mkw 0x1f401f604c006000 0x20fa00fb02600300 0x7fc01ff07c007810 0x4bfe00ff83e003c0

def z263 : W := mkw 0xa0080400ffbf68c2 0x8500402007fdfb46 0x200000007ffff8ff 0xd100000003ffffc7

def z264 : W := mkw 0xbfbee85577bb0000 0x9dfdf742abbdd800 0xfffffc7fffff801f 0x8fffffe3fffffc00

def z265 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1fc0000000000000 0x08fe000000000000

def z266 : W := mkw 0x942c16005c306000 0x04a160b002e18300 0xfc3f1f807c3c7813 0x4fe1f8fc03e1e3c0

def z267 : W := mkw 0x1f001e406f006401 0x20f800f203780320 0x7a001c707a004708 0x6bd000e383d00238

def z268 : W := mkw 0x8000000044142842 0x040000000220a142 0x00000000041c3811 0x000000000020e1c0

def z269 : W := mkw 0x2a9aec55baabc5a4 0x0954d762add55e2d 0xfffffc7fffffc7ff 0xffffffe3fffffe3f

def z270 : W := mkw 0x6a9becddbaafcdec 0x0b54df66edd57e6f 0xfa3ffc7ffa3fc7eb 0xffd1ffe3ffd1fe3f

def z271 : W := mkw 0xbf3c9e407f326401 0xb5f9e4f203f99320 0x18381c0078000000 0x00c1c0e003c00000

def z272 : W := mkw 0x6ad2e97522cb972c 0x0b56974ba9165cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z273 : W := mkw 0xbfbed602ffbb6082 0x95fdf6b017fddb04 0xbffffc03ffff801f 0x8dffffe01ffffc00

def z274 : W := mkw 0x942c0400dc3468c2 0x04a1602006e1a346 0xbc3f00007c3c78f3 0x5de1f80003e1e3c7

def z275 : W := mkw 0x1540132000000000 0x20aa009900000000 0x05c0038000000000 0x002e001c00000000

def z276 : W := mkw 0x956513aa45543a43 0x24ab289d522aa1d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z277 : W := mkw 0x40c361bc00cd1a48 0x02061b0de00668d2 0xc7c7e3fc05dc3815 0x0e3e3f1fe02ee1c0

def z278 : W := mkw 0xb42d168affbf68c2 0x85a168b457fdfb46 0xfc3f1f8ffffff8ff 0xdfe1f8fc7fffffc7

def z279 : W := mkw 0x00834088008d0840 0x00041a0440046842 0xe7c7e38c07fff8ff 0xdf3e3f1c603fffc7

def z280 : W := mkw 0x4ac36dfc2acddf68 0x02561b6fe1566efb 0xffc7fffc7fffffff 0xfffe3fffe3ffffff

def z281 : W := mkw 0x942d128ad43428c2 0x04a1689456a1a146 0x843f038f843c38f3 0x1421f81c7c21e1c7

def z282 : W := mkw 0x0040132000403201 0x2002009900020190 0x0000038000003800 0x0000001c000001c0

def z283 : W := mkw 0x55e773be00cd9b68 0x72af3b9df0066cdb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z284 : W := mkw 0x2a10a85522028524 0x09508542a9101429 0x0200e07002038708 0xa010070380101c38

def z285 : W := mkw 0x946d17aadc747ac2 0x04a368bd56e3a3d6 0xffff1ffffffc7fff 0x7ffff8ffffffe3ff

def z286 : W := mkw 0xfffffffffe36ede6 0x7ffffffffff1b76f 0xfffffffffe3ffffb 0xfffffffffff1ffff

def z287 : W := mkw 0x2a188c41ba224484 0x0950c4620dd11224 0xba38fc03fa23800a 0x8dd1c7e01fd11c00

def z288 : W := mkw 0x2018a015902281a4 0x0900c500ac81140d 0x8038e00f802380e2 0x9401c7007c011c07

def z289 : W := mkw 0xfffffbff10bb0000 0xffffffdff885d800 0xdfffffff803f8003 0x8efffffffc01fc00

def z290 : W := mkw 0x20080400baefdfec 0x0100402005d77eff 0x200000007fffffff 0xf100000003ffffff

def z291 : W := mkw 0x5fffffff98204080 0x7afffffffcc10204 0xfffffffff82040e2 0x5fffffffffc10207

def z292 : W := mkw 0x1f401f606f006401 0x20fa00fb03780320 0x5fc01ff078000000 0x0afe00ff83c00000

def z293 : W := mkw 0x80080400dcfdfbea 0x0400402006e7efdf 0x200000007fffffff 0xf100000003ffffff

def z294 : W := mkw 0x1f82400067890000 0x00fc1200033c4800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z295 : W := mkw 0x0001008800040840 0x0000080440002042 0x04070380041c3811 0x0020381c0020e1c0

def z296 : W := mkw 0x40c2412000c91208 0x0206120900064890 0x01c0000001c00004 0x000e0000000e0000

def z297 : W := mkw 0xffffffffffbbc5a4 0xfffffffffffdde2d 0xffffffffffffc7ff 0xfffffffffffffe3f

def z298 : W := mkw 0x00001a4300000000 0x680000d218000000 0x00001c0380000000 0x000000e01c000000

def z299 : W := mkw 0xaa18ac55ffbbc5a4 0x8d50c562affdde2d 0xfa38fc7fffffc7ff 0xffd1c7e3fffffe3f

def z300 : W := mkw 0xbe3cac55fe32c5a4 0x0df1e562aff1962d 0xfe3ffc7ffe3fc7fb 0xfff1ffe3fff1fe3f

def z301 : W := mkw 0x4ad3e9fd00cd9b68 0x0a569f4fe8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z302 : W := mkw 0x0000160288006082 0x000000b014400304 0x00001c0380000000 0x000000e01c000000

def z303 : W := mkw 0x9e3dbedfdc3468c2 0x0cf1edf6fee1a346 0xfe3ffffffc3c78f3 0x5ff1ffffffe1e3c7

def z304 : W := mkw 0x15401f604d407601 0x20aa00fb026a03b0 0x45c01ff005c07f14 0x622e00ff802e03f8

def z305 : W := mkw 0x404121bc00cd9b68 0x0202090de0066cdb 0x600003fc07ffffff 0xf300001fe03fffff

def z306 : W := mkw 0x2a188400ba224080 0x0150c42005d11204 0xfa38fc0ffa23c0ea 0xdfd1c7e07fd11e07

def z307 : W := mkw 0x0001008800000000 0x0000080440000000 0xc407038c00000000 0x0e20381c60000000

def z308 : W := mkw 0x3f589f607f627601 0x21fac4fb03fb13b0 0xfff8fff07fe3ff1e 0xefffc7ff83ff1ff8

def z309 : W := mkw 0x54c377bc4ccdfb68 0x02a61bbde2666fdb 0xffc7fffc7fffffff 0xfffe3fffe3ffffff

def z310 : W := mkw 0x80080400ff747ec3 0x0400402007fba3f6 0x200000007ffc7fff 0x7100000003ffe3ff

def z311 : W := mkw 0x7fffffffbaefdfec 0x7bfffffffdd77eff 0xffffffffffffffff 0xffffffffffffffff

def z312 : W := mkw 0x40c37bff00cd9b68 0x6a061bdff8066cdb 0xe7c7ffff87ffffff 0xff3e3ffffc3fffff

def z313 : W := mkw 0xbf3c9602ff326082 0x95f9e4b017f99304 0x18381c03f8000000 0x00c1c0e01fc00000

def z314 : W := mkw 0xdfffffffff747ec3 0x7efffffffffba3f6 0xfffffffffffc7fff 0x7fffffffffffe3ff

def z315 : W := mkw 0x00c2412000c91200 0x0006120900064890 0xe7c7e3f007ffff1f 0xef3e3f1f803ffff8

def z316 : W := mkw 0x946d1feadc747ec3 0x24a368ff56e3a3f6 0xfc3f1ffffc3c7ff3 0x7fe1f8ffffe1e3ff

def z317 : W := mkw 0x1e001e406e006400 0x00f000f203700320 0x7e001ff07e007f18 0x6bf000ff83f003f8

def z318 : W := mkw 0x2b9ac00033ab0000 0x915cd600019d5800 0xbbf8e0007be3800e 0x8ddfc70003df1c00

def z319 : W := mkw 0x2a58ad75ba62d7a4 0x0952c56badd316bd 0xfff8ffffffe3fffe 0xffffc7ffffff1fff

def z320 : W := mkw 0x2a18a855b22285a4 0x0950c542ad91142d 0x8238e07f822387ea 0xb411c703fc111c3f

def z321 : W := mkw 0x5ff6fb7700000000 0x7affb7dbb8000000 0x1bf8fc7380000000 0x00dfc7e39c000000

def z322 : W := mkw 0xdfffffffdc306082 0x7efffffffee18304 0xdffffffff8000000 0x0effffffffc00000

def z323 : W := mkw 0x2b50a97523429725 0x295a854ba91a14b9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z324 : W := mkw 0x956d17aadd747ac3 0x24ab68bd56eba3d6 0xfdff1f8ffdfc78f7 0x5feff8fc7fefe3c7

def z325 : W := mkw 0x802d048a983448c2 0x0401682454c1a246 0xf83f1c0ff83c40e3 0x5fc1f8e07fc1e207

def z326 : W := mkw 0xdfef7ffefffdffeb 0x26ff7bfff7ffefff 0xffffffffffffffff 0xffffffffffffffff

def z327 : W := mkw 0x4001209c00048968 0x02000904e000244b 0x0000000c000000e0 0x1000000060000007

def z328 : W := mkw 0xdfffffffdcfdfbea 0x7efffffffee7efdf 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0xbf481f607ffb7601 0xa5fa40fb03ffdbb0 0x7fc01ff07fffff1f 0xebfe00ff83fffff8

def z330 : W := mkw 0x2010a01500028124 0x09008500a8001409 0x0000e00000038000 0x8000070000001c00

def z331 : W := mkw 0xc0ef61be90fd9bea 0x06077b0df487ecdf 0xe7ffe3ff87ffffff 0xff3fff1ffc3fffff

def z332 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0xf8381c0ffa23c7ea 0xffc1c0e07fd11e3f

def z333 : W := mkw 0x1f50bf756f407601 0x28fa85fbab7a03b0 0xfff8ffffffc07f1c 0x6fffc7fffffe03f8

def z334 : W := mkw 0x154017204d407201 0x20aa00b9026a0390 0x7dc01f807dc07814 0x4bee00fc03ee03c0

def z335 : W := mkw 0x2a18ac55baefdfec 0x0950c562add77eff 0xfa38fc7fffffffff 0xffd1c7e3ffffffff

def z336 : W := mkw 0xbf7dbfffff76ffe7 0x2dfbedfffffbb7ff 0xffffffffffffffff 0xffffffffffffffff

def z337 : W := mkw 0xffbfe09f77bb0000 0xdffdff04fbbdd800 0xbfffe00fffff801f 0x8dffff007ffffc00

def z338 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4070000043c0013 0x0d2038000021e000

def z339 : W := mkw 0xfffee13477fb9328 0x97fff709a3bfdc99 0xbfffe0707fff871f 0xadffff0383fffc38

def z340 : W := mkw 0x0082400000890000 0x0004120000044800 0xa7c7e00007ff801f 0x8d3e3f00003ffc00

def z341 : W := mkw 0x0b92c00000000000 0x105c960000000000 0x03c0e00000000000 0x001e070000000000

def z342 : W := mkw 0x404113aa00000000 0x6202089d50000000 0x0000038000000000 0x0000001c00000000

def z343 : W := mkw 0x942c1602dc3468c2 0x04a160b016e1a346 0x38381c03fc3c78f3 0x51c1c0e01fe1e3c7

def z344 : W := mkw 0x1f001e406f006401 0x20f800f203780320 0x3fc01c007fc0001c 0x09fe00e003fe0000

def z345 : W := mkw 0x0082400000cd9b68 0x0004120000066cdb 0xa7c7e00007ffffff 0xfd3e3f00003fffff

def z346 : W := mkw 0x5fc37bfc00000000 0x22fe1bdfe0000000 0xdfc7fffc00000000 0x0efe3fffe0000000

def z347 : W := mkw 0x40c361bc00c99328 0x02061b0de0064c99 0xc7c7e3fc03c3870c 0xae3e3f1fe01e1c38

def z348 : W := mkw 0x2018a415ba22c5a4 0x0900c520add1162d 0xa038e00ffa23c7ea 0xf501c7007fd11e3f

def z349 : W := mkw 0x0000285500008524 0x08000142a8000429 0x0000007000000700 0x2000000380000038

def z350 : W := mkw 0x1f411feaef447ec3 0x20fa08ff577a23f6 0x7fc01fffffc07ffc 0x7bfe00fffffe03ff

def z351 : W := mkw 0x80a6400000990000 0x940532000004c800 0x00070000001c0001 0x000038000000e000

def z352 : W := mkw 0x1f00000067000000 0x00f8000003380000 0x1800000078000000 0x00c0000003c00000

def z353 : W := mkw 0x9f6d1feadc3468c2 0x24fb68ff56e1a346 0xffff1ffffc3c78f3 0x5ffff8ffffe1e3c7

def z354 : W := mkw 0xbfffdfeaffff7ec3 0xb5fffeff57fffbf6 0xffffffffffffffff 0xffffffffffffffff

def z355 : W := mkw 0xbfbeda4377bb0000 0xfdfdf6d21bbdd800 0xbffffc03ffff801f 0x8dffffe01ffffc00

def z356 : W := mkw 0xfffffffc7fffff69 0xb7ffffffe3fffffb 0xfffffffc7fffffff 0xffffffffe3ffffff

def z357 : W := mkw 0xb4bec00054bb0000 0x95a5f60002a5d800 0xbc3fe0007c3f8013 0x8de1ff0003e1fc00

def z358 : W := mkw 0x94ae400054b90000 0x04a5720002a5c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z359 : W := mkw 0xbfbee015f7bb81a4 0x9dfdf700afbddc0d 0xbfffe00fffff80ff 0x9dffff007ffffc07

def z360 : W := mkw 0x0a401f602a407601 0x205200fb015203b0 0x7a001ff07a007f08 0x6bd000ff83d003f8

def z361 : W := mkw 0xbfbfc08877bf0840 0x95fdfe0443bdf842 0xffffe38c7ffff8ff 0xdfffff1c63ffffc7

def z362 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x1bf8e0007bc3800c 0x80dfc70003de1c00

def z363 : W := mkw 0x3f18be55ff22e5a5 0x29f8c5f2aff9172d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z364 : W := mkw 0x4083609c00000000 0x02041b04e0000000 0x8007e00c00000000 0x04003f0060000000

def z365 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200e0000223800a 0x8d10070000111c00

def z366 : W := mkw 0xaabec00032bb0000 0x9555f6000195d800 0xba3fe0007a3f800b 0x8dd1ff0003d1fc00

def z367 : W := mkw 0x4bc2697423c99729 0x225e134ba11e4cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z368 : W := mkw 0x1425168a4c006000 0x00a128b452600300 0xfc3f1f8ffc007810 0x4fe1f8fc7fe003c0

def z369 : W := mkw 0x15a6400000000000 0x10ad320000000000 0x05c7000000000000 0x002e380000000000

def z370 : W := mkw 0x55e753aa00000000 0x72af3a9d50000000 0xddff1f8f80000000 0x0eeff8fc7c000000

def z371 : W := mkw 0x0034800300000000 0x5801a40018000000 0x0038000380000000 0x0001c0001c000000

def z372 : W := mkw 0x4bf7e9ff00000000 0x7a5fbf4ff8000000 0x83ffe07f80000000 0x041fff03fc000000

def z373 : W := mkw 0x0000285500000000 0x08000142a8000000 0x40001c7f80000000 0x020000e3fc000000

def z374 : W := mkw 0x40c361bc008d8968 0x02061b0de0046c4b 0xc7c7e3fc003f80e3 0x9e3e3f1fe001fc07

def z375 : W := mkw 0x40c341a800cd1a48 0x02061a0d400668d2 0xa7c7e38007ffb81f 0x8d3e3f1c003ffdc0

def z376 : W := mkw 0x3f589f61ff627685 0x29fac4fb0ffb13b4 0x7ff81ff3ffc07f1c 0x6bffc0ff9ffe03f8

def z377 : W := mkw 0x942d128a54342842 0x04a1689452a1a142 0xbc3f03807c3c3813 0x0de1f81c03e1e1c0

def z378 : W := mkw 0x140016006f407601 0x00a000b0037a03b0 0x7c001f807fc07f1c 0x6be000fc03fe03f8

def z379 : W := mkw 0x00002015800081a4 0x08000100ac00040d 0x0000000f800000e0 0x100000007c000007

def z380 : W := mkw 0x1f403f746f40f721 0x20fa01fba37a07b9 0xffc0fffc7fe3fffe 0xfffe07ffe3ff1fff

def z381 : W := mkw 0x1524120200000000 0x70a9209010000000 0x0000000000000000 0x0000000000000000

def z382 : W := mkw 0x2a10884122020404 0x0950844209101020 0x0000000000000000 0x0000000000000000

def z383 : W := mkw 0xb43db69fdc36e9e6 0x0da1edb4fee1b74f 0xfc3fff8ffc3ff8f3 0xdfe1fffc7fe1ffc7

def z384 : W := mkw 0xbfbecc41ffbb4484 0x9dfdf6620ffdda24 0xbffffc03ffff801f 0x8dffffe01ffffc00

def z385 : W := mkw 0x1fb6c00000890000 0x10fdb60000044800 0xbfffe00007ff801f 0x8dffff00003ffc00

def z386 : W := mkw 0x404121bc00449b68 0x0202090de00224db 0xe40703fc043c7ff3 0x7f20381fe021e3ff

def z387 : W := mkw 0x00b6c00000000000 0x1005b60000000000 0x803fe00000000000 0x0401ff0000000000

def z388 : W := mkw 0x5f413fff6f407601 0x6afa09fffb7a03b0 0x7fc01fffffc07f1c 0x6bfe00fffffe03f8

def z389 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x983f1c0ff83c00e3 0x14c1f8e07fc1e007

def z390 : W := mkw 0x40413fff08407601 0x6a0209fff84203b0 0x40001fff80007f00 0x620000fffc0003f8

def z391 : W := mkw 0x5ff7fbff00040840 0x7affbfdff8002042 0xffffffff843c78f3 0x5ffffffffc21e3c7

def z392 : W := mkw 0x20082414ba22c5a4 0x01004120a5d1162d 0xe200e07c7a23c7ea 0xff100703e3d11e3f

def z393 : W := mkw 0x9f651fea6f547e43 0x24fb28ff537aa3f2 0x7fc71ff07fdc7f1d 0x6bfe38ff83fee3f8

def z394 : W := mkw 0x1f0004006f407601 0x00f80020037a03b0 0x3fc000007fc07f1c 0x69fe000003fe03f8

def z395 : W := mkw 0xbf3c800077320000 0x95f9e40003b99000 0x3ff800007fc0001c 0x09ffc00003fe0000

def z396 : W := mkw 0x60bfe09f902281a4 0x5b05ff04fc81140d 0x803fe00f802380e2 0x9401ff007c011c07

def z397 : W := mkw 0x5fd2ff756f407601 0x7afe97fbab7a03b0 0x7fc0fff07fc07f1c 0x6bfe07ff83fe03f8

def z398 : W := mkw 0x0000000000000000 0x0000000000000000 0x27c0000007c0001c 0x093e0000003e0000

def z399 : W := mkw 0x5ff7d3aa00000000 0x72ffbe9d50000000 0x9fffe38000000000 0x0cffff1c00000000

def z400 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0xf8381c0ffc3c78f3 0x5fc1c0e07fe1e3c7

def z401 : W := mkw 0xa008000077320000 0x8500400003b99000 0x0000000078000000 0x0000000003c00000

def z402 : W := mkw 0x95e6532045d93201 0xb4af3299022ec990 0x05c7038005dc3815 0x002e381c002ee1c0

def z403 : W := mkw 0x0a002c542a00c520 0x00500162a1500629 0xfa00fc7c7a23c7ea 0xffd007e3e3d11e3f

def z404 : W := mkw 0x5ff7ffff8800c5a4 0x7affbffffc40062d 0xdfffffff800047e0 0x7efffffffc00023f

def z405 : W := mkw 0x6adbedfdba22c5a4 0x0b56df6fedd1162d 0xfffffffffa23c7ea 0xffffffffffd11e3f

def z406 : W := mkw 0x40c341a800cd1a48 0x02061a0d400668d2 0x67c703f007dc7f1d 0x6b3e381f803ee3f8

def z407 : W := mkw 0x1ff6db6000000000 0x30ffb6db00000000 0xdffffff000000000 0x0effffff80000000

def z408 : W := mkw 0x1f001e406f006401 0x20f800f203780320 0x7c001f807c007810 0x4be000fc03e003c0

def z409 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x1dff00007ddc0015 0x00eff80003eee000

def z410 : W := mkw 0x7ff7fbff238b0000 0xfbffbfdff91c5800 0xdfffffff83c3800c 0x8efffffffc1e1c00

def z411 : W := mkw 0x6adbe1bc32ef9b68 0x0356df0de1977cdb 0xffffe3fc7fffffff 0xffffff1fe3ffffff

def z412 : W := mkw 0x1fb7d28a00000000 0x10fdbe9450000000 0xdfffff8f80000000 0x0efffffc7c000000

def z413 : W := mkw 0xa008000010bb0000 0x850040000085d800 0x00000000003f8003 0x800000000001fc00

def z414 : W := mkw 0x5ff7e1bc00cd9b68 0x12ffbf0de0066cdb 0xffffe3fc07ffffff 0xffffff1fe03fffff

def z415 : W := mkw 0x3f50bf756f42f725 0x29fa85fbab7a17b9 0x7fc0fff07fc3ff1c 0xebfe07ff83fe1ff8

def z416 : W := mkw 0xdff7fbff45990000 0xfeffbfdffa2cc800 0xdfffffff85dc0015 0x0efffffffc2ee000

def z417 : W := mkw 0x3f3cbe57ba22c5a4 0x79f9e5f2bdd1162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z418 : W := mkw 0x14401f604c407601 0x20a200fb026203b0 0x7c001ff07c007f10 0x6be000ff83e003f8

def z419 : W := mkw 0xbffec96077fb1601 0xb5fff64b03bfd8b0 0xbfffe0707fff871f 0xadffff0383fffc38

def z420 : W := mkw 0x0001008a800408c2 0x0000080454002046 0x0000000f800000e0 0x100000007c000007

def z421 : W := mkw 0x1e35badf00000000 0x08f1add6f8000000 0xde3fffff80000000 0x0ef1fffffc000000

def z422 : W := mkw 0x0182400001890000 0x900c1200000c4800 0x01c0000001c00004 0x000e0000000e0000

def z423 : W := mkw 0xbf3c8c41ff324484 0x9df9e4620ff99224 0x18381c03f8000000 0x00c1c0e01fc00000

def z424 : W := mkw 0x6bd2e13423cb9328 0x935e9709a11e5c99 0x03c0e07003c3870c 0xa01e0703801e1c38

def z425 : W := mkw 0x2a18a85532228524 0x0950c542a9911429 0xba38e0707a23870a 0xadd1c70383d11c38

def z426 : W := mkw 0x942c1602dc306082 0x04a160b016e18304 0x7c381f83fc007810 0x4be1c0fc1fe003c0

def z427 : W := mkw 0x2a18a015b22281a4 0x0950c500ad91140d 0xba38e00ffa2380ea 0x9dd1c7007fd11c07

def z428 : W := mkw 0x5ff7dbeb00000000 0x7affbedf58000000 0x1dff1f8380000000 0x00eff8fc1c000000

def z429 : W := mkw 0x0008000010200000 0x0000400000810000 0xb838000078200002 0x0dc1c00003c10000

def z430 : W := mkw 0xb42c000077bb0000 0x85a1600003bdd800 0xbc3f00007fff801f 0x8de1f80003fffc00

def z431 : W := mkw 0x0000040008004000 0x0000002000400200 0x78001c0078004000 0x4bc000e003c00200

def z432 : W := mkw 0xa0bfc08a90bf08c2 0x9505fe045485f846 0x803fe00f803f80e3 0x9401ff007c01fc07

def z433 : W := mkw 0x55e773be00000000 0x72af3b9df0000000 0xc7c7e3fc00000000 0x0e3e3f1fe0000000

def z434 : W := mkw 0xa03da09f903689e6 0x0d01ed04fc81b44f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z435 : W := mkw 0x1f403f75ef40f7a5 0x28fa01fbaf7a07bd 0x7fc01fffffc07ffc 0x7bfe00fffffe03ff

def z436 : W := mkw 0x1f401b6045403201 0x20fa00db022a0190 0x5fc01ff005c03814 0x0afe00ff802e01c0

def z437 : W := mkw 0xa0080400ffbbc5a4 0x8500402007fdde2d 0x200000007fffc7ff 0xf100000003fffe3f

def z438 : W := mkw 0x5f413ffc6f44ff69 0x22fa09ffe37a27fb 0x7fc01ffc7fc07ffc 0x7bfe00ffe3fe03ff

def z439 : W := mkw 0x0001008800040840 0x0000080440002042 0x8007000c003c00e3 0x140038006001e007

def z440 : W := mkw 0x404121bc00449b68 0x0202090de00224db 0xe200e3fc0223ffea 0xff10071fe0111fff

def z441 : W := mkw 0x2a18a01432228120 0x0150c500a1911409 0xfa38e07c7a23c7ea 0xffd1c703e3d11e3f

def z442 : W := mkw 0x00000400880468c2 0x0000002004402346 0x00000000000078e0 0x50000000000003c7

def z443 : W := mkw 0x942d128a903408c2 0x04a168945481a046 0xdc3f1f8f803c00e3 0x1ee1f8fc7c01e007

def z444 : W := mkw 0x3f58bf75ba22c5a4 0x29fac5fbadd1162d 0xfff8fffffa23c7ea 0xffffc7ffffd11e3f

def z445 : W := mkw 0x5ff7ffff4c006000 0x7affbffffa600300 0xfffffffffc007810 0x4fffffffffe003c0

def z446 : W := mkw 0xffffe1bc77bb0000 0x97ffff0de3bdd800 0xffffe3fc7fff801f 0x8fffff1fe3fffc00

def z447 : W := mkw 0x55e753aa00cd1a48 0x72af3a9d500668d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z448 : W := mkw 0x0a400d602a405600 0x0052006b015202b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z449 : W := mkw 0x2b10800023020000 0x9158840001181000 0x0000000000000000 0x0000000000000000

def z450 : W := mkw 0x2000000022028524 0x0100000001101429 0x0000000002038708 0xa000000000101c38

def z451 : W := mkw 0x41c2412000000000 0x720e120900000000 0x01c0000000000000 0x000e000000000000

def z452 : W := mkw 0x2092c000008b0000 0x9104960000045800 0x0000e00000038000 0x8000070000001c00

def z453 : W := mkw 0x0a002c55aa00c5a4 0x08500162ad50062d 0x7a001c7ffa0047e8 0x7bd000e3ffd0023f

def z454 : W := mkw 0x0082400000890000 0x0004120000044800 0x8007e000003f8003 0x84003f000001fc00

def z455 : W := mkw 0x4083609c00cd9b68 0x02041b04e0066cdb 0xa007e00c07ffffff 0xf5003f00603fffff

def z456 : W := mkw 0x40c37bff00000000 0x6a061bdff8000000 0xc7c7ffff80000000 0x0e3e3ffffc000000

def z457 : W := mkw 0x5ff6e97500000000 0x7affb74ba8000000 0x9fffe07000000000 0x0cffff0380000000

def z458 : W := mkw 0xbffedb6077bb0000 0xb5fff6db03bdd800 0xfffffff07fff801f 0x8fffffff83fffc00

def z459 : W := mkw 0x9425128a44142842 0x04a128945220a142 0xdc3f1f8f841c3811 0x0ee1f8fc7c20e1c0

def z460 : W := mkw 0x0008040098204080 0x0000402004c10204 0x20000000782040e2 0x5100000003c10207

def z461 : W := mkw 0x9fbfd68adc3468c2 0x14fdfeb456e1a346 0xffffff8ffc3c78f3 0x5ffffffc7fe1e3c7

def z462 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x1a38fc73fa038708 0xa0d1c7e39fd01c38

def z463 : W := mkw 0x1f401f6008407601 0x20fa00fb004203b0 0x5fc01ff000007f00 0x6afe00ff800003f8

def z464 : W := mkw 0x1f001a4000000000 0x20f800d200000000 0x18001c0000000000 0x00c000e000000000

def z465 : W := mkw 0xbfbee85577bb8524 0x9dfdf742abbddc29 0xbfffe0707fff871f 0xadffff0383fffc38

def z466 : W := mkw 0x004101a800441a40 0x0002080d400220d2 0xe7c703fc07fc7fff 0x7f3e381fe03fe3ff

def z467 : W := mkw 0x4bc369fc23cd9f69 0x225e1b4fe11e6cfb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z468 : W := mkw 0x2a188c403a224400 0x0150c46201d11220 0xfa38fc707a23c70a 0xefd1c7e383d11e38

def z469 : W := mkw 0x5fb7e09f00000000 0x5afdbf04f8000000 0x9fffe00f80000000 0x0cffff007c000000

def z470 : W := mkw 0x1f34ba5700000000 0x78f9a5d2b8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z471 : W := mkw 0x7ff7fbff22028524 0x7bffbfdff9101429 0xdfffffff82038708 0xaefffffffc101c38

def z472 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x45c703fc05dc7ff5 0x722e381fe02ee3ff

def z473 : W := mkw 0x54e773be00cd9b68 0x02a73b9df0066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z474 : W := mkw 0x0001209c00048960 0x00000904e000244b 0xe607e3fc063ffffb 0xff303f1fe031ffff

def z475 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x1bc01c707bc0070c 0x20de00e383de0038

def z476 : W := mkw 0x2a9ac00032ab0000 0x0154d60001955800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z477 : W := mkw 0x00000c4188004484 0x080000620c400224 0x00001c0380000000 0x000000e01c000000

def z478 : W := mkw 0x9425168a4c146842 0x04a128b45260a342 0x7c071f807c1c7811 0x4be038fc03e0e3c0

def z479 : W := mkw 0x0000201400008120 0x00000100a0000409 0x4000007c000047e0 0x72000003e000023f

def z480 : W := mkw 0x0000000067000000 0x0000000003380000 0x200000007fc0001c 0x0100000003fe0000

def z481 : W := mkw 0x942d168adc306082 0x04a168b456e18304 0xdc3f1f8ff8000000 0x0ee1f8fc7fc00000

def z482 : W := mkw 0x40c361bc00890000 0x02061b0de0044800 0xe7c7e3fc07ff801f 0x8f3e3f1fe03ffc00

def z483 : W := mkw 0x2008000032220000 0x0100400001911000 0x200000007a23800a 0x8100000003d11c00

def z484 : W := mkw 0x000004008800c5a4 0x000000200440062d 0x00000000000047e0 0x700000000000023f

def z485 : W := mkw 0x3fd2df606fcb7601 0xb1fe96fb037e5bb0 0x7fc0fff07fc3ff1c 0xebfe07ff83fe1ff8

def z486 : W := mkw 0x2018a015902281a4 0x0900c500ac81140d 0xe238e07f8223c7ea 0xff11c703fc111e3f

def z487 : W := mkw 0x0082400000890000 0x0004120000044800 0x05c7000005dc0015 0x002e3800002ee000

def z488 : W := mkw 0x1424000000000000 0x00a1200000000000 0x9c3f000000000000 0x0ce1f80000000000

def z489 : W := mkw 0xdffffbff54300000 0x7effffdffaa18000 0xfffffffffc3c0013 0x0fffffffffe1e000

def z490 : W := mkw 0x40c2613400cd9b68 0x02061309a0066cdb 0x23c0e07007ffffff 0xf11e0703803fffff

def z491 : W := mkw 0x942d168aff747ec3 0x04a168b457fba3f6 0xfc3f1f8ffffc7fff 0x7fe1f8fc7fffe3ff

def z492 : W := mkw 0x609be09d90af89ec 0x0b04df04ec857c4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z493 : W := mkw 0x7fffffffba224484 0x7bfffffffdd11224 0xdffffffff8000000 0x0effffffffc00000

def z494 : W := mkw 0xbe3d968afe3668c2 0x05f1ecb457f1b346 0xfe3fff8ffe3ff8fb 0xdff1fffc7ff1ffc7

def z495 : W := mkw 0x5ff7fbff00449b68 0x7affbfdff80224db 0xdfffffff80007fe0 0x7efffffffc0003ff

def z496 : W := mkw 0xfffffbff77320000 0xffffffdffbb99000 0xdffffffff8000000 0x0effffffffc00000

def z497 : W := mkw 0x1f401b6000401200 0x20fa00db00020090 0x7fc01ff007c07f1c 0x6bfe00ff803e03f8

def z498 : W := mkw 0xdff7fbff44142842 0x7effbfdffa20a142 0xdfffffff841c3811 0x0efffffffc20e1c0

def z499 : W := mkw 0x1f40096067401601 0x20fa004b033a00b0 0x3fc000707fc0071c 0x29fe000383fe0038

def z500 : W := mkw 0x6bd3e1bc23cf9b68 0x935e9f0de11e7cdb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z501 : W := mkw 0x5fe75bea00000000 0x72ff3adf50000000 0x5fc71ff000000000 0x0afe38ff80000000

def z502 : W := mkw 0x5fc27f746fc9f729 0x22fe13fba37e4fb9 0x7fc0fff07fc3ff1c 0xebfe07ff83fe1ff8

def z503 : W := mkw 0x0000000000000000 0x0000000000000000 0x6200007002004708 0x6b10000380100238

def z504 : W := mkw 0x3f189e41ff226485 0x29f8c4f20ff91324 0x18381c03f8000000 0x00c1c0e01fc00000

def z505 : W := mkw 0x9f2c1e42ff306483 0x24f960f217f98324 0x18381c03f8000000 0x00c1c0e01fc00000

def z506 : W := mkw 0x000004002a004400 0x0000002001500220 0x200000007a004708 0x6100000003d00238

def z507 : W := mkw 0x0000201400008120 0x00000100a0000409 0x8000e00c002380e2 0x9400070060011c07

def z508 : W := mkw 0x9f2c000077300000 0x04f9600003b98000 0xbfff00007ffc001f 0x0dfff80003ffe000

def z509 : W := mkw 0xbf3c800077bb0000 0x95f9e40003bdd800 0x383800007fff801f 0x81c1c00003fffc00

def z510 : W := mkw 0x1f401b6067403601 0x20fa00db033a01b0 0x07c003f007c03f1c 0x203e001f803e01f8

def z511 : W := mkw 0x1425128a00000000 0x00a1289450000000 0x0407038000000000 0x0020381c00000000

def z512 : W := mkw 0x4040213400409328 0x02020109a0020499 0x0000007000000700 0x2000000380000038

def z513 : W := mkw 0x0082400000890000 0x0004120000044800 0x03c0e00003c3800c 0x801e0700001e1c00

def z514 : W := mkw 0x2a58bf75ba62f7a5 0x2952c5fbadd317bd 0xfa38fffffa23ffea 0xffd1c7ffffd11fff

def z515 : W := mkw 0x9fe65f606fd97601 0xb4ff32fb037ecbb0 0x7fc71ff07fdc7f1d 0x6bfe38ff83fee3f8

def z516 : W := mkw 0x0040012000000000 0x0002000900000000 0x47c003f000000000 0x0a3e001f80000000

def z517 : W := mkw 0x2a188c41ba224484 0x0950c4620dd11224 0x7a381c73fa004708 0x6bd1c0e39fd00238

def z518 : W := mkw 0x40c341a800000000 0x02061a0d40000000 0x05c7038000000000 0x002e381c00000000

def z519 : W := mkw 0x1f401b6023401601 0x20fa00db011a00b0 0x5fc01ff003c0070c 0x2afe00ff801e0038

def z520 : W := mkw 0x9e2d1ecafe346cc2 0x04f168f657f1a366 0xfe3f1ffffe3c7ffb 0x7ff1f8fffff1e3ff

def z521 : W := mkw 0xbfbec400ffbb4080 0x95fdf62007fdda04 0xfffffc0fffffc0ff 0xdfffffe07ffffe07

def z522 : W := mkw 0xbf7c9f607f727601 0xb5fbe4fb03fb93b0 0x7ff81ff07fc07f1c 0x6bffc0ff83fe03f8

def z523 : W := mkw 0x5ff7ffff6fcdff69 0x7affbffffb7e6ffb 0xffffffffffffffff 0xffffffffffffffff

def z524 : W := mkw 0xe0bfe09f10bb0000 0xdf05ff04f885d800 0x803fe00f803f8003 0x8401ff007c01fc00

def z525 : W := mkw 0xbfbec00077320000 0x95fdf60003b99000 0x9fffe00078000000 0x0cffff0003c00000

def z526 : W := mkw 0x40f7e1bf00cd9b68 0x5a07bf0df8066cdb 0xe7ffe3ff87ffffff 0xff3fff1ffc3fffff

def z527 : W := mkw 0x9f2d168aff3468c2 0x04f968b457f9a346 0xffff1f8ffffc78ff 0x5ffff8fc7fffe3c7

def z528 : W := mkw 0xbf3d968aff3668c2 0x95f9ecb457f9b346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z529 : W := mkw 0x40413fff880468c2 0x6a0209fffc402346 0x40001fff800078e0 0x520000fffc0003c7

def z530 : W := mkw 0xe0cb61bc77ff9b68 0x87065b0de3bffcdb 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z531 : W := mkw 0x0040213400409320 0x00020109a0020499 0xe7c0e3fc07e3fffe 0xff3e071fe03f1fff

def z532 : W := mkw 0x40834088008d0848 0x02041a0440046842 0x00070000001c0001 0x000038000000e000

def z533 : W := mkw 0xbfbede407fbb6401 0xb5fdf6f203fddb20 0xbffffc007fff801f 0x8dffffe003fffc00

def z534 : W := mkw 0x2a18ac55ba224484 0x0950c562add11224 0xda38fc7ff8000000 0x0ed1c7e3ffc00000

def z535 : W := mkw 0x8008000054300000 0x0400400002a18000 0x200000007c3c0013 0x0100000003e1e000

def z536 : W := mkw 0x2b9aec55bbabc5a4 0x995cd762addd5e2d 0xfbf8fc7ffbe3c7ee 0xffdfc7e3ffdf1e3f

def z537 : W := mkw 0x5ff7ffff6f006401 0x7affbffffb780320 0xdffffffff8000000 0x0effffffffc00000

def z538 : W := mkw 0x1f40132067403201 0x20fa0099033a0190 0x3fc003807fc0381c 0x09fe001c03fe01c0

def z539 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x58001ff078007f00 0x62c000ff83c003f8

def z540 : W := mkw 0xbfbec00010bb0000 0x95fdf6000085d800 0x9fffe000003f8003 0x8cffff000001fc00

def z541 : W := mkw 0x0000000000008120 0x0000000000000409 0x200000000223c7ea 0xf100000000111e3f

def z542 : W := mkw 0xaa3dacdfba36cde6 0x0d51ed66fdd1b66f 0xfa3ffc7ffa3fc7eb 0xffd1ffe3ffd1fe3f

def z543 : W := mkw 0xbfbfd28a77bb0000 0x95fdfe9453bdd800 0xffffff8fffff801f 0x8ffffffc7ffffc00

def z544 : W := mkw 0x40c361bc00008120 0x02061b0de0000409 0xe7c7e3fc0223c7ea 0xff3e3f1fe0111e3f

def z545 : W := mkw 0x1425128a00040840 0x00a1289450002042 0xfc3f1f8f843c78f3 0x5fe1f8fc7c21e3c7

def z546 : W := mkw 0x2bd2c96023cb1601 0xb15e964b011e58b0 0x03c0e07003c3870c 0xa01e0703801e1c38

def z547 : W := mkw 0x9f2d1ecaff346cc3 0x24f968f657f9a366 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z548 : W := mkw 0xa0bee01590bb81a4 0x9d05f700ac85dc0d 0x803fe00f803f80e3 0x9401ff007c01fc07

def z549 : W := mkw 0xd4e753aa44dd3a4a 0x06a73a9d5226e9d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z550 : W := mkw 0x55f7f3bf00000000 0x7aafbf9df8000000 0x85ffe38f80000000 0x042fff1c7c000000

def z551 : W := mkw 0x0000201400cd9b68 0x00000100a0066cdb 0xe200e07c07ffffff 0xff100703e03fffff

def z552 : W := mkw 0x20000000238b0000 0x81000000011c5800 0x0000000003c3800c 0x80000000001e1c00

def z553 : W := mkw 0x4083609c008d8968 0x02041b04e0046c4b 0xe207e07c023fc7eb 0xff103f03e011fe3f

def z554 : W := mkw 0x40413fff8800c5a4 0x6a0209fffc40062d 0x40001fff800047e0 0x720000fffc00023f

def z555 : W := mkw 0xd5e741a845dd1a48 0x96af3a0d422ee8d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z556 : W := mkw 0x5ff7e1bc00000000 0x12ffbf0de0000000 0xdfffe3fc00000000 0x0effff1fe0000000

def z557 : W := mkw 0xd4ef61bc54fd9b68 0x06a77b0de2a7ecdb 0xffffe3fc7fffffff 0xffffff1fe3ffffff

def z558 : W := mkw 0x00000c4008004400 0x0000006200400220 0x40001c7000004700 0x620000e380000238

def z559 : W := mkw 0x3fbec00032220000 0x11fdf60001911000 0xbfffe0007a23800a 0x8dffff0003d11c00

def z560 : W := mkw 0x0001008800cd9b68 0x0000080440066cdb 0xe407038c07ffffff 0xff20381c603fffff

def z561 : W := mkw 0x2018800010220000 0x0100c40000811000 0x8038e00000238002 0x8401c70000011c00

def z562 : W := mkw 0x40c37ffc08cdff69 0x22061bffe0466ffb 0xe7c7fffc07ffffff 0xff3e3fffe03fffff

def z563 : W := mkw 0x0001008800040840 0x0000080440002042 0x4000038c000078e0 0x5200001c600003c7

def z564 : W := mkw 0x942c000054300000 0x04a1600002a18000 0x1838000078000000 0x00c1c00003c00000

def z565 : W := mkw 0x2a080c40ba22c5a4 0x0150406205d1162d 0x7a001c707a23c7ea 0xfbd000e383d11e3f

def z566 : W := mkw 0x2a18800032220000 0x0150c40001911000 0x1838000078000000 0x00c1c00003c00000

def z567 : W := mkw 0xd4ef57aadcfd7aca 0x06a77abd56e7ebd6 0xfdff1f8ffdfc78f7 0x5feff8fc7fefe3c7

def z568 : W := mkw 0x4083609c008d8968 0x02041b04e0046c4b 0xe407e38c043ff8f3 0xdf203f1c6021ffc7

def z569 : W := mkw 0x6ad3e9fd22cf9f6c 0x0b569f4fe9167cfb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z570 : W := mkw 0x3fb6c000238b0000 0x91fdb600011c5800 0x9fffe00003c3800c 0x8cffff00001e1c00

def z571 : W := mkw 0x404101a800441a48 0x0202080d400220d2 0x0000038000003800 0x0000001c000001c0

def z572 : W := mkw 0x40c2613400c99328 0x02061309a0064c99 0x67c0e3f007c3ff1c 0xeb3e071f803e1ff8

def z573 : W := mkw 0xbfbfc08af7bf08c2 0x95fdfe0457bdf846 0xbfffe00fffff80ff 0x9dffff007ffffc07

def z574 : W := mkw 0x3f3c9e43ba224484 0x79f9e4f21dd11224 0x18381c03f8000000 0x00c1c0e01fc00000

def z575 : W := mkw 0xaa18ac55fe36ede6 0x0d50c562aff1b76f 0xfa38fc7ffe3ffffb 0xffd1c7e3fff1ffff

def z576 : W := mkw 0xbffec12077fb1200 0x95fff60903bfd890 0xffffe3f07fffff1f 0xefffff1f83fffff8

def z577 : W := mkw 0x00000000008d8968 0x0000000000046c4b 0x00000000003f80e3 0x900000000001fc07

def z578 : W := mkw 0xffbfe09c77bf8968 0x97fdff04e3bdfc4b 0xbfffe00c7fff80ff 0x9dffff0063fffc07

def z579 : W := mkw 0x1f001e406f407601 0x20f800f2037a03b0 0x38001c007fc07f1c 0x61c000e003fe03f8

def z580 : W := mkw 0x1f401f606fcdff69 0x20fa00fb037e6ffb 0x7fc01ff07fffffff 0xfbfe00ff83ffffff

def z581 : W := mkw 0x5ff7ffff2a004400 0x7affbffff9500220 0xfffffffffa004708 0x6fffffffffd00238

def z582 : W := mkw 0x2a10800022020000 0x0150840001101000 0x0200e00002038008 0x8010070000101c00

def z583 : W := mkw 0x0010a01500000000 0x08008500a8000000 0x8038e00f80000000 0x0401c7007c000000

def z584 : W := mkw 0x4040297500000000 0x6a02014ba8000000 0x0000007000000000 0x0000000380000000

def z585 : W := mkw 0x0008000090200080 0x0000400004810004 0x8038000f802000e2 0x1401c0007c010007

def z586 : W := mkw 0x9fbec00054300000 0x14fdf60002a18000 0xbfffe0007c3c0013 0x0dffff0003e1e000

def z587 : W := mkw 0x1401168acc0468c2 0x00a008b456602346 0x7c001f8ffc0078f0 0x5be000fc7fe003c7

def z588 : W := mkw 0x0000040088004080 0x0000002004400204 0x40001c0f800040e0 0x520000e07c000207

def z589 : W := mkw 0x40c361bc00449b68 0x02061b0de00224db 0xc7c7e3fc00007fe0 0x7e3e3f1fe00003ff

def z590 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x1dc01f807dc03814 0x00ee00fc03ee01c0

def z591 : W := mkw 0xbfbee01477bb8120 0x95fdf700a3bddc09 0xffffe07c7fffc7ff 0xffffff03e3fffe3f

def z592 : W := mkw 0x6a59adfdba66dfec 0x0b52cd6fedd336ff 0xfa38fffffa23ffea 0xffd1c7ffffd11fff

def z593 : W := mkw 0xb42d168afe36ede6 0x05a168b457f1b76f 0xfc3f1f8ffe3ffffb 0xffe1f8fc7ff1ffff

def z594 : W := mkw 0x0000160008006000 0x000000b000400300 0x40001f8000007800 0x420000fc000003c0

def z595 : W := mkw 0x0a00084000000000 0x0050004200000000 0x5a001c7000000000 0x0ad000e380000000

def z596 : W := mkw 0x000004006f006401 0x0000002003780320 0x0000000078000000 0x0000000003c00000

def z597 : W := mkw 0x140116884c046840 0x00a008b442602342 0xfc071f8c7c3c78f3 0x5fe038fc63e1e3c7

def z598 : W := mkw 0x0040012000cd9b68 0x0002000900066cdb 0x67c003f007ffffff 0xfb3e001f803fffff

def z599 : W := mkw 0x00411fea88447ec3 0x200208ff544223f6 0x40001fff80007fe0 0x720000fffc0003ff

def z600 : W := mkw 0xa03c800010320000 0x9501e40000819000 0x0038000000000000 0x0001c00000000000

def z601 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x1c3f1f83fc1c3811 0x00e1f8fc1fe0e1c0

def z602 : W := mkw 0x1ff6df606f407601 0x30ffb6fb037a03b0 0xfffffff07fc07f1c 0x6fffffff83fe03f8

def z603 : W := mkw 0xbf3c800077320000 0x95f9e40003b99000 0xba38e0007a23800a 0x8dd1c70003d11c00

def z604 : W := mkw 0x2018800190220084 0x0900c4000c811004 0x0038000380000000 0x0001c0001c000000

def z605 : W := mkw 0x3fbeec55ba22c5a4 0x19fdf762add1162d 0xfffffc7ffa23c7ea 0xffffffe3ffd11e3f

def z606 : W := mkw 0x0000000000449b68 0x00000000000224db 0x0000000000007fe0 0x70000000000003ff

def z607 : W := mkw 0x9f3c9e43dc306082 0x7cf9e4f21ee18304 0x18381c03f8000000 0x00c1c0e01fc00000

def z608 : W := mkw 0x5fc37ffc6f407601 0x22fe1bffe37a03b0 0xffc7fffc7fc07f1c 0x6ffe3fffe3fe03f8

def z609 : W := mkw 0xbfbecc407fbb4400 0x95fdf66203fdda20 0xfffffc707fffc71f 0xefffffe383fffe38

def z610 : W := mkw 0x6adaed75baebd7ac 0x0b56d76badd75ebd 0xfbf8fc7ffbe3c7ee 0xffdfc7e3ffdf1e3f

def z611 : W := mkw 0xa0bec00010bb0000 0x9505f6000085d800 0xa7ffe00007ff801f 0x8d3fff00003ffc00

def z612 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x983fe000783f8003 0x84c1ff0003c1fc00

def z613 : W := mkw 0xaa18800077bb0000 0x8550c40003bdd800 0xba38e0007fff801f 0x8dd1c70003fffc00

def z614 : W := mkw 0xbe3c800076320000 0x05f1e40003b19000 0xbe3fe0007e3f801b 0x8df1ff0003f1fc00

def z615 : W := mkw 0x0000000000000000 0x0000000000000000 0x6400038004007810 0x4b20001c002003c0

def z616 : W := mkw 0x2b58ad75bb62d7a5 0x295ac56baddb16bd 0xfbf8fc7ffbe3c7ee 0xffdfc7e3ffdf1e3f

def z617 : W := mkw 0x40cb65bc98eddbe8 0x02065b2de4c76edf 0xffffffffffffffff 0xffffffffffffffff

def z618 : W := mkw 0x40c341a800cd1a48 0x02061a0d400668d2 0xe5c7038c05fc78f7 0x5f2e381c602fe3c7

def z619 : W := mkw 0x942d008854340840 0x04a1680442a1a042 0xfc3f038c7c3c78f3 0x5fe1f81c63e1e3c7

def z620 : W := mkw 0xffffffffffbf68c2 0xfffffffffffdfb46 0xfffffffffffff8ff 0xdfffffffffffffc7

def z621 : W := mkw 0x1f749b6300000000 0x78fba4db18000000 0x5ff81ff380000000 0x0affc0ff9c000000

def z622 : W := mkw 0x7fffffffff62f7a5 0x7bfffffffffb17bd 0xffffffffffe3fffe 0xffffffffffff1fff

def z623 : W := mkw 0x1f000c406f004400 0x00f8006203780220 0x7fc01c707fc0471c 0x6bfe00e383fe0238

def z624 : W := mkw 0xd5e753aa44142842 0x76af3a9d5220a142 0x05c70380041c3811 0x002e381c0020e1c0

def z625 : W := mkw 0x2a188c41ba22c5a4 0x0950c4620dd1162d 0x38381c03fa23c7ea 0xf1c1c0e01fd11e3f

def z626 : W := mkw 0x55c373bc45cdbb69 0x22ae1b9de22e6ddb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z627 : W := mkw 0x1fc25f606fc97601 0x20fe12fb037e4bb0 0xffc7fff07fffff1f 0xeffe3fff83fffff8

def z628 : W := mkw 0x942c1602dc306082 0x04a160b016e18304 0xbc3f1c03fc3c0013 0x0de1f8e01fe1e000

def z629 : W := mkw 0xd5e753aa45990000 0xf6af3a9d522cc800 0x05c7038005dc0015 0x002e381c002ee000

def z630 : W := mkw 0xbffed32077fb3201 0xb5fff69903bfd990 0xbfffe3807fffb81f 0x8dffff1c03fffdc0

def z631 : W := mkw 0x942d369edc34e9e2 0x04a169b4f6e1a74f 0xfe3ffffffe3ffffb 0xfff1fffffff1ffff

def z632 : W := mkw 0x55e77bff00000000 0x7aaf3bdff8000000 0x45c71fff80000000 0x022e38fffc000000

def z633 : W := mkw 0x4001209f00000000 0x4a000904f8000000 0x0000000f80000000 0x000000007c000000

def z634 : W := mkw 0x0082601400898120 0x00041300a0044c09 0xe7c7e07c07ffc7ff 0xff3e3f03e03ffe3f

def z635 : W := mkw 0x40c36dfd88cddfec 0x0a061b6fec466eff 0xe7c7ffff87ffffff 0xff3e3ffffc3fffff

def z636 : W := mkw 0x60dbe1bd90ef9bec 0x0b06df0dec877cdf 0xe7ffe3ff87ffffff 0xff3fff1ffc3fffff

def z637 : W := mkw 0xdffffbff903408c2 0x7effffdffc81a046 0xdfffffff803c00e3 0x1efffffffc01e007

def z638 : W := mkw 0xaabeec55babbc5a4 0x9d55f762add5de2d 0xfa3ffc7ffa3fc7eb 0xffd1ffe3ffd1fe3f

def z639 : W := mkw 0x4bd3fbff00000000 0x7a5e9fdff8000000 0x43c0ffff80000000 0x021e07fffc000000

def z640 : W := mkw 0x5fc37bfc00cd9b68 0x22fe1bdfe0066cdb 0xffc7fffc07ffffff 0xfffe3fffe03fffff

def z641 : W := mkw 0xbf08000077bb0000 0x85f8400003bdd800 0x3fc000007fff801f 0x89fe000003fffc00

def z642 : W := mkw 0x0a080c40ba204480 0x0050406205d10224 0xfa381c7ffa2047ea 0x7fd1c0e3ffd1023f

def z643 : W := mkw 0xd5ef57aadc3468c2 0x76af7abd56e1a346 0xfdff1f8ffc3c78f3 0x5feff8fc7fe1e3c7

def z644 : W := mkw 0x5ff7ffff880468c2 0x7affbffffc402346 0xdfffffff800078e0 0x5efffffffc0003c7

def z645 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x9838fc0ff82380e2 0x94c1c7e07fc11c07

def z646 : W := mkw 0xbf3c800077320000 0x95f9e40003b99000 0xbc3f00007c3c0013 0x0de1f80003e1e000

def z647 : W := mkw 0x40f7e1bf00000000 0x5a07bf0df8000000 0xc7ffe3ff80000000 0x0e3fff1ffc000000

def z648 : W := mkw 0x1f481f60ff607681 0x20fa40fb07fb03b4 0xfff81fffffe07ffe 0x7fffc0ffffff03ff

def z649 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x07c7e3f007dfbf1d 0xa03e3f1f803efdf8

def z650 : W := mkw 0x6bd2e975238b0000 0xfb5e974ba91c5800 0x03c0e07003c3800c 0x801e0703801e1c00

def z651 : W := mkw 0x3e18be55fe22e5a4 0x09f0c5f2aff1172d 0xfe38fffffe23fffa 0xfff1c7fffff11fff

def z652 : W := mkw 0x95a7528a459d2842 0x94ad3a94522ce942 0x05c7038005dc3815 0x002e381c002ee1c0

def z653 : W := mkw 0x0b00000023000000 0x0058000001180000 0x03c0000003c0000c 0x001e0000001e0000

def z654 : W := mkw 0x1f411fe86f447e41 0x20fa08ff437a23f2 0xffc71ffc7ffc7fff 0x7ffe38ffe3ffe3ff

def z655 : W := mkw 0xbf3c9a4377320000 0xfdf9e4d21bb99000 0x18381c03f8000000 0x00c1c0e01fc00000

def z656 : W := mkw 0x2a19bedfba26ede6 0x0950cdf6fdd1376f 0xfa38fffffa23ffea 0xffd1c7ffffd11fff

def z657 : W := mkw 0x40a7408a00000000 0x52053a0450000000 0x0007000000000000 0x0000380000000000

def z658 : W := mkw 0xbe3cbe57fe32e5a6 0x0df1e5f2bff1972d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z659 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x43c0e3fc03c3ffec 0xf21e071fe01e1fff

def z660 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x07c7e3f000000000 0x003e3f1f80000000

def z661 : W := mkw 0x0b10884100000000 0x7858844208000000 0x0000000000000000 0x0000000000000000

def z662 : W := mkw 0x1f0016006f006000 0x00f800b003780300 0x7fc01f807fc0781c 0x4bfe00fc03fe03c0

def z663 : W := mkw 0x0040012000401200 0x0002000900020090 0x03c0007003c0070c 0x201e0003801e0038

def z664 : W := mkw 0x9524000045100000 0x94a9200002288000 0x0000000000000000 0x0000000000000000

def z665 : W := mkw 0x5fc35fe86fcd7e49 0x22fe1aff437e6bf2 0x7fc71ff07fdc7f1d 0x6bfe38ff83fee3f8

def z666 : W := mkw 0x0000201400008120 0x00000100a0000409 0x0200e07002038708 0xa010070380101c38

def z667 : W := mkw 0x4082601400898128 0x02041300a0044c09 0x0000e00000038000 0x8000070000001c00

def z668 : W := mkw 0x8000000045990000 0x84000000022cc800 0x0000000005dc0015 0x00000000002ee000

def z669 : W := mkw 0x000004006fcdff69 0x00000020037e6ffb 0x200000007fffffff 0xf100000003ffffff

def z670 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0xc007e3fc003fffe3 0xf6003f1fe001ffff

def z671 : W := mkw 0x0001168a880468c2 0x000008b454402346 0xe4071f8f843c78f3 0x5f2038fc7c21e3c7

def z672 : W := mkw 0x00082c559820c5a4 0x08004162acc1062d 0xf8381c7ff82047e2 0x7fc1c0e3ffc1023f

def z673 : W := mkw 0x00401b6000000000 0x200200db00000000 0x40001ff000000000 0x020000ff80000000

def z674 : W := mkw 0x9424120244102002 0x04a1209012208100 0x0000000000000000 0x0000000000000000

def z675 : W := mkw 0x95a6400045990000 0x94ad3200022cc800 0xa7c7e00007ff801f 0x8d3e3f00003ffc00

def z676 : W := mkw 0x0a18ac5598204080 0x0850c562acc10204 0xfa38fc7ff82040e2 0x5fd1c7e3ffc10207

def z677 : W := mkw 0x00013edf8804ede6 0x080009f6fc40276f 0x40001fff80007fe0 0x720000fffc0003ff

def z678 : W := mkw 0x2b92c000238b0000 0x915c9600011c5800 0xa7c7e00007ff801f 0x8d3e3f00003ffc00

def z679 : W := mkw 0x0082400000000000 0x0004120000000000 0x87c7e00000000000 0x0c3e3f0000000000

def z680 : W := mkw 0x2a10a85522028524 0x09508542a9101429 0xe200e07c0223c7ea 0xff100703e0111e3f

def z681 : W := mkw 0x95af568addbd68c2 0x94ad7ab456edeb46 0xfdff1f8ffdfc78f7 0x5feff8fc7fefe3c7

def z682 : W := mkw 0xd46d3fffdc3468c2 0x6ea369fffee1a346 0xfc3f1ffffc3c78f3 0x5fe1f8ffffe1e3c7

def z683 : W := mkw 0xa0bec00077bb0000 0x9505f60003bdd800 0xa03fe0007fff801f 0x8501ff0003fffc00

def z684 : W := mkw 0x2a19acddba26cde4 0x0950cd66edd1366f 0xfe3ffffffe3ffffb 0xfff1fffffff1ffff

def z685 : W := mkw 0x00001e4008006401 0x200000f200400320 0x00001c0000000000 0x000000e000000000

def z686 : W := mkw 0x0b40096000000000 0x205a004b00000000 0x03c0007000000000 0x001e000380000000

def z687 : W := mkw 0x2a188c41ba224484 0x0950c4620dd11224 0xf8381c0ff82040e2 0x5fc1c0e07fc10207

def z688 : W := mkw 0xb5bec00055bb0000 0x95adf60002add800 0x85ffe00005ff8017 0x842fff00002ffc00

def z689 : W := mkw 0x2018ac559822c5a4 0x0900c562acc1162d 0xc038fc7f8023c7e2 0xf601c7e3fc011e3f

def z690 : W := mkw 0xffffc1a877ff1a48 0x97fffe0d43bff8d2 0xbfffe3807fffb81f 0x8dffff1c03fffdc0

def z691 : W := mkw 0xbfb6c000679b0000 0x95fdb600033cd800 0x07c7e00007df801d 0x803e3f00003efc00

def z692 : W := mkw 0x4bd3e9fd00cd9b68 0x7a5e9f4fe8066cdb 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z693 : W := mkw 0x00403f758840f7a5 0x280201fbac4207bd 0x40001fff80007fe0 0x720000fffc0003ff

def z694 : W := mkw 0xfffff7befffffbea 0x97ffffbdf7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z695 : W := mkw 0x40c361bc00040840 0x02061b0de0002042 0xe7c7e3fc043c78f3 0x5f3e3f1fe021e3c7

def z696 : W := mkw 0x0a10ac558800c5a4 0x08508562ac40062d 0xda38fc7f800047e0 0x7ed1c7e3fc00023f

def z697 : W := mkw 0x5f413bff00000000 0x6afa09dff8000000 0x5fc01fff80000000 0x0afe00fffc000000

def z698 : W := mkw 0x40c377be88cdfbea 0x02061bbdf4466fdf 0xe7c7ffff87ffffff 0xff3e3ffffc3fffff

def z699 : W := mkw 0xabbec00033bb0000 0x955df600019dd800 0x83ffe00003ff800f 0x841fff00001ffc00

def z700 : W := mkw 0x6a59bfffba22c5a4 0x6b52cdfffdd1162d 0xfa38fffffa23c7ea 0xffd1c7ffffd11e3f

def z701 : W := mkw 0x2a188400ba22c5a4 0x0150c42005d1162d 0xba38e0007a23c7ea 0xfdd1c70003d11e3f

def z702 : W := mkw 0x7fdbfffdffefffed 0x2bfedfffefff7fff 0xffffffffffffffff 0xffffffffffffffff

def z703 : W := mkw 0x3f18800077220000 0x01f8c40003b91000 0xbff8e0007fe3801e 0x8dffc70003ff1c00

def z704 : W := mkw 0xffffffff7ffb7601 0xfffffffffbffdbb0 0xffffffffffffff1f 0xeffffffffffffff8

def z705 : W := mkw 0x40c365bc6fcdff69 0x02061b2de37e6ffb 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z706 : W := mkw 0x9f6c1f62ff707683 0x24fb60fb17fb83b4 0x7ff81ff3ffc07f1c 0x6bffc0ff9ffe03f8

def z707 : W := mkw 0x95ae4400ddbd68c2 0x94ad722006edeb46 0x25c700007dfc78f7 0x512e380003efe3c7

def z708 : W := mkw 0x0a10ac552a00c520 0x08508562a9500629 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z709 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x9c3f1f8ffc3c38f3 0x14e1f8fc7fe1e1c7

def z710 : W := mkw 0xbf3c9e41ff326485 0xbdf9e4f20ff99324 0x18381c03f8000000 0x00c1c0e01fc00000

def z711 : W := mkw 0x5fb7fadf008d8968 0x7afdbfd6f8046c4b 0x983ffc0f803f80e3 0x94c1ffe07c01fc07

def z712 : W := mkw 0xa0fedf6018fb7601 0xb507f6fb00c7dbb0 0xc03ffff0003fff03 0xe601ffff8001fff8

def z713 : W := mkw 0xb4ae400077bb0000 0x85a5720003bdd800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z714 : W := mkw 0x5f837edc6f8ded69 0x22fc1bf6e37c6f6b 0x9807fc0c783f80e3 0x94c03fe063c1fc07

def z715 : W := mkw 0x7ff7fbff678b0000 0xfbffbfdffb3c5800 0xffffffffffc3801c 0x8ffffffffffe1c00

def z716 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff802040e2 0x5ffffffffc010207

def z717 : W := mkw 0x0b400d606f407601 0x205a006b037a03b0 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z718 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff843c0013 0x0ffffffffc21e000

def z719 : W := mkw 0x1f349a4345002001 0x78f9a4d21a280100 0x18381c0380000000 0x00c1c0e01c000000

def z720 : W := mkw 0x95481720dd747ac3 0x24aa40b906eba3d6 0x25c003807dfc78f7 0x512e001c03efe3c7

def z721 : W := mkw 0x0a400d606f407601 0x0052006b037a03b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z722 : W := mkw 0x1440012044401200 0x00a2000902220090 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z723 : W := mkw 0x4075bbff00000000 0x7a03addff8000000 0x40381fff80000000 0x0201c0fffc000000

def z724 : W := mkw 0xb5ae4400ffbbc5a4 0x95ad722007fdde2d 0x25c700007fffc7ff 0xf12e380003fffe3f

def z725 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z726 : W := mkw 0xbfbec00377bb0000 0xddfdf6001bbdd800 0xbfffe003ffff801f 0x8dffff001ffffc00

def z727 : W := mkw 0x5425329f00000000 0x4aa12994f8000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z728 : W := mkw 0x2b18ac55ba22c5a4 0x7958c562add1162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z729 : W := mkw 0x2a18a414ba22c1a0 0x0150c520a5d1160d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z730 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x27c7e0007fff801f 0x813e3f0003fffc00

def z731 : W := mkw 0x60cb45a8baefdfec 0x03065a2d45d77eff 0x25c703807fffffff 0xf12e381c03ffffff

def z732 : W := mkw 0x000804009820c5a4 0x0000402004c1062d 0x20000000782047e2 0x7100000003c1023f

def z733 : W := mkw 0x5ff7fbff44002000 0x7affbfdffa200100 0xdfffffff84003810 0x0efffffffc2001c0

def z734 : W := mkw 0x4a92e85500000000 0x5a549742a8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z735 : W := mkw 0xbebec00076bb0000 0x05f5f60003b5d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z736 : W := mkw 0x1f509f606f407601 0x20fa84fb037a03b0 0xfff8fff07fc07f1c 0x6fffc7ff83fe03f8

def z737 : W := mkw 0x1f641f626f407601 0x20fb20fb137a03b0 0x7ff81ff3ffc07f1c 0x6bffc0ff9ffe03f8

def z738 : W := mkw 0x2a10a85522028524 0x09508542a9101429 0x1a38fc7382038708 0xa0d1c7e39c101c38

def z739 : W := mkw 0xabbec00033bb0000 0x955df600019dd800 0xbbffe0007bff800f 0x8ddfff0003dffc00

def z740 : W := mkw 0x5ff6fb7700000000 0x7affb7dbb8000000 0x5ff8fff380000000 0x0affc7ff9c000000

def z741 : W := mkw 0xa0bec00077bb0000 0x9505f60003bdd800 0xa7ffe0007fff801f 0x8d3fff0003fffc00

def z742 : W := mkw 0x5ff7fbff01890000 0xfaffbfdff80c4800 0xdfffffff81c00004 0x0efffffffc0e0000

def z743 : W := mkw 0x1f401f604c407200 0x20fa00fb02620390 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z744 : W := mkw 0x1fb6da4300000000 0x78fdb6d218000000 0x983ffc0380000000 0x04c1ffe01c000000

def z745 : W := mkw 0x4ab7e8df008d8968 0x5a55bf46f8046c4b 0xfa3ffc7f823fc7eb 0xffd1ffe3fc11fe3f

def z746 : W := mkw 0xe0cb65bcffffdfec 0x87065b2de7fffeff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z747 : W := mkw 0x1f749b6300000000 0x78fba4db18000000 0x1bf81c7380000000 0x00dfc0e39c000000

def z748 : W := mkw 0x20080400ba224484 0x0100402005d11224 0x20000000782040e2 0x5100000003c10207

def z749 : W := mkw 0x3f349a4322020404 0x79f9a4d219101020 0x18381c0380000000 0x00c1c0e01c000000

def z750 : W := mkw 0xbfbeda4077bb0000 0xb5fdf6d203bdd800 0xbffffc007fff801f 0x8dffffe003fffc00

def z751 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0xffc71ff07ffc7f1f 0x6ffe38ff83ffe3f8

def z752 : W := mkw 0xdff7fbff44dd3a4a 0x7effbfdffa26e9d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z753 : W := mkw 0x54a7528a00000000 0x52a53a9450000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z754 : W := mkw 0x1f10a85500000000 0x08f88542a8000000 0xdff8fc7f80000000 0x0effc7e3fc000000

def z755 : W := mkw 0x5ff7fbff00048960 0x7affbfdff800244b 0xffffffff863ffffb 0xfffffffffc31ffff

def z756 : W := mkw 0xe0bfe09e90bf89ea 0x9705ff04f485fc4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z757 : W := mkw 0x3f509f606f427601 0xb1fa84fb037a13b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z758 : W := mkw 0x95a66c55cd99c5a4 0x9cad3362ae6cce2d 0x45c71c7f85dc47f5 0x722e38e3fc2ee23f

def z759 : W := mkw 0x2a10a85522020404 0x09508542a9101020 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z760 : W := mkw 0x546533be00449b68 0x02a3299df00224db 0xdc3f1fff80007fe0 0x7ee1f8fffc0003ff

def z761 : W := mkw 0x952d168adc3468c2 0x74a968b456e1a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z762 : W := mkw 0xab9ac400ffbf68c2 0x955cd62007fdfb46 0x23c0e0007ffff8ff 0xd11e070003ffffc7

def z763 : W := mkw 0x55f7f3bf00000000 0x7aafbf9df8000000 0xddffff8f80000000 0x0eeffffc7c000000

def z764 : W := mkw 0x6bd2e97523cb972d 0x2b5e974ba91e5cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z765 : W := mkw 0xab9aec55ffbbc5a4 0x9d5cd762affdde2d 0x23c0e0707fffc7ff 0xf11e070383fffe3f

def z766 : W := mkw 0xbe35badf6616ad66 0x0df1add6fb30b56b 0x0607e3f0061fbf19 0xa0303f1f8030fdf8

def z767 : W := mkw 0x8b6d09eab3741ec3 0x245b684f559ba0f6 0x83ff007f83fc07ef 0x341ff803fc1fe03f

def z768 : W := mkw 0x5ff7fbff00040840 0x7affbfdff8002042 0xdfffffff841c3811 0x0efffffffc20e1c0

def z769 : W := mkw 0x154017206f407601 0x20aa00b9037a03b0 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z770 : W := mkw 0xb4bec00054bb0000 0x95a5f60002a5d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z771 : W := mkw 0x20082414ba22c5a4 0x01004120a5d1162d 0x6000007c7a23c7ea 0xf3000003e3d11e3f

def z772 : W := mkw 0x154017204d407201 0x20aa00b9026a0390 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z773 : W := mkw 0x5ff7f3be00000000 0x12ffbf9df0000000 0xdfffffff80000000 0x0efffffffc000000

def z774 : W := mkw 0x0025128a00000000 0x0001289450000000 0xc03f1f8f80000000 0x0601f8fc7c000000

def z775 : W := mkw 0x6bdaed75ba22c5a4 0x7b5ed76badd1162d 0x23c0e0707a23c7ea 0xf11e070383d11e3f

def z776 : W := mkw 0x1f10a85567000000 0x08f88542ab380000 0xfff8fc7fffc0001c 0x0fffc7e3fffe0000

def z777 : W := mkw 0x5f759beb00000000 0x7afbacdf58000000 0x18381f8380000000 0x00c1c0fc1c000000

def z778 : W := mkw 0xbfbed20277bb0000 0x95fdf69013bdd800 0xbffffc03ffff801f 0x8dffffe01ffffc00

def z779 : W := mkw 0x00349a4300000000 0x7801a4d218000000 0x00381c0380000000 0x0001c0e01c000000

def z780 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0xe000000c7c3c78f3 0x5f00000063e1e3c7

def z781 : W := mkw 0x5ff7fbff00409328 0x7affbfdff8020499 0xdfffffff80000700 0x2efffffffc000038

def z782 : W := mkw 0x2a188400ba22c5a4 0x0150c42005d1162d 0x2200e0007a23c7ea 0xf110070003d11e3f

def z783 : W := mkw 0x2a10a85500028124 0x09508542a8001409 0xda38fc7f80038000 0x8ed1c7e3fc001c00

def z784 : W := mkw 0x1f349a4300cd9b68 0x78f9a4d218066cdb 0x38381c0387ffffff 0xf1c1c0e01c3fffff

def z785 : W := mkw 0x1f509f616f407601 0x78fa84fb0b7a03b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z786 : W := mkw 0x3f349a4323020000 0xf9f9a4d219181000 0x18381c0380000000 0x00c1c0e01c000000

def z787 : W := mkw 0xaa9ac00077bb0000 0x8554d60003bdd800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z788 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0x1a38fc7380000000 0x00d1c7e39c000000

def z789 : W := mkw 0x75ef57aaba22c5a4 0x73af7abd55d1162d 0x25c703807a23c7ea 0xf12e381c03d11e3f

def z790 : W := mkw 0x5ff7fbff00449b68 0x7affbfdff80224db 0xffffffff8223ffea 0xfffffffffc111fff

def z791 : W := mkw 0x5ff7fbff67cd9b68 0x7affbfdffb3e6cdb 0xffffffffffffffff 0xffffffffffffffff

def z792 : W := mkw 0x0001008800000000 0x0000080440000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z793 : W := mkw 0x802d048adc3468c2 0x0401682456e1a346 0x200700007c3c78f3 0x5100380003e1e3c7

def z794 : W := mkw 0x0a401f602a407601 0x205200fb015203b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z795 : W := mkw 0x0a082c54ba20c5a0 0x00504162a5d1062d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z796 : W := mkw 0xa0080400ff3668c2 0x8500402007f9b346 0x200000007c3c78f3 0x5100000003e1e3c7

def z797 : W := mkw 0x55e753aa00cd1a48 0x72af3a9d500668d2 0xfdff1f8f85fc78f7 0x5feff8fc7c2fe3c7

def z798 : W := mkw 0x1f34ba5700008120 0x78f9a5d2b8000409 0xfa38fc7f8223c7ea 0xffd1c7e3fc111e3f

def z799 : W := mkw 0x5ff7fbff00441a48 0x7affbfdff80220d2 0xdfffffff80003800 0x0efffffffc0001c0

def z800 : W := mkw 0x942c0400dc3468c2 0x04a1602006e1a346 0x240700007c3c78f3 0x5120380003e1e3c7

def z801 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff85ffb8f7 0x9efffffffc2ffdc7

def z802 : W := mkw 0x4ad3e9fd00cd1a48 0x0a569f4fe80668d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z803 : W := mkw 0x2b9ac00033ab0000 0x915cd600019d5800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z804 : W := mkw 0xfff7fbff679b0000 0xffffbfdffb3cd800 0xdfffffff87df801d 0x8efffffffc3efc00

def z805 : W := mkw 0x1fb6da4300890000 0x78fdb6d218044800 0xbffffc0387ff801f 0x8dffffe01c3ffc00

def z806 : W := mkw 0xc0bfe09f90bd89ea 0x5e05ff04fc85ec4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z807 : W := mkw 0x40f7fbff00cd9b68 0x7a07bfdff8066cdb 0xe7ffffff87ffffff 0xff3ffffffc3fffff

def z808 : W := mkw 0x9f349a4345100000 0xfcf9a4d21a288000 0x18381c0380000000 0x00c1c0e01c000000

def z809 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xd83f1f8ff83c78e3 0x56c1f8fc7fc1e3c7

def z810 : W := mkw 0x0a10a85500008120 0x08508542a8000409 0xda38fc7f802380e2 0x9ed1c7e3fc011c07

def z811 : W := mkw 0x6bd2e97522cb972c 0x7b5e974ba9165cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z812 : W := mkw 0x1f509f616f407601 0x28fa84fb0b7a03b0 0x7ff81ff3ffc07f1c 0x6bffc0ff9ffe03f8

def z813 : W := mkw 0x000804009820c1a0 0x0000402004c1060d 0x200000007a23c7ea 0xf100000003d11e3f

def z814 : W := mkw 0x0000000000000000 0x0000000000000000 0x18381c0380000000 0x00c1c0e01c000000

def z815 : W := mkw 0x4bd2e97500000000 0x7a5e974ba8000000 0x1bf8fc7380000000 0x00dfc7e39c000000

def z816 : W := mkw 0x0a10884100000000 0x0850844208000000 0x9a38fc0380000000 0x0cd1c7e01c000000

def z817 : W := mkw 0x1f759beb00000000 0x78fbacdf58000000 0xdfff1fff80000000 0x0efff8fffc000000

def z818 : W := mkw 0x3fb6da43238b0000 0xf9fdb6d2191c5800 0x1bf8fc0383c3800c 0x80dfc7e01c1e1c00

def z819 : W := mkw 0x00c2412000cd9b68 0x0006120900066cdb 0xe7c7e3f007ffffff 0xff3e3f1f803fffff

def z820 : W := mkw 0x5ff6fb7700000000 0x7affb7dbb8000000 0xdbf8fc7f80000000 0x0edfc7e3fc000000

def z821 : W := mkw 0x608b649cbaafcdec 0x03045b24e5d57e6f 0xa007e00c7a3fc7eb 0xf5003f0063d1fe3f

def z822 : W := mkw 0x80080400dc34ede6 0x0400402006e1a76f 0x200000007c3c7ff3 0x7100000003e1e3ff

def z823 : W := mkw 0x5ff7fbff67890000 0x7affbfdffb3c4800 0xffffffffffff801f 0x8ffffffffffffc00

def z824 : W := mkw 0x1f25128a00000000 0x00f9289450000000 0xdfff1f8f80000000 0x0efff8fc7c000000

def z825 : W := mkw 0x1435928b00000000 0x58a1ac9458000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z826 : W := mkw 0x1f641f626f407601 0x70fb20fb137a03b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z827 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0x620000707a23c7ea 0xfb10000383d11e3f

def z828 : W := mkw 0x1f749f606f407601 0x30fba4fb037a03b0 0x7ff81ff07fc07f1c 0x6bffc0ff83fe03f8

def z829 : W := mkw 0xdff7fbff00990000 0xfeffbfdff804c800 0xdfffffff801c0001 0x0efffffffc00e000

def z830 : W := mkw 0x40413fff8844ffee 0x0a0209fffc4227ff 0x40001fff80007fe0 0x720000fffc0003ff

def z831 : W := mkw 0x1525128a00000000 0x70a9289450000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z832 : W := mkw 0xa0080400ffbb4484 0x8500402007fdda24 0x200000007fff801f 0x8100000003fffc00

def z833 : W := mkw 0x20080400ff226485 0x0100402007f91324 0x0000000078000000 0x0000000003c00000

def z834 : W := mkw 0x1425128a00040840 0x00a1289450002042 0xdc3f1f8f803c00e3 0x1ee1f8fc7c01e007

def z835 : W := mkw 0x9f080400ff3468c2 0x04f8402007f9a346 0x3fc000007ffc78ff 0x59fe000003ffe3c7

def z836 : W := mkw 0xcbdaed75dc3468c2 0x7e5ed76baee1a346 0x23c0e0707c3c78f3 0x511e070383e1e3c7

def z837 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xfff8fc7fffe3c7fe 0xffffc7e3ffff1e3f

def z838 : W := mkw 0x5ff7e9fd00000000 0x1affbf4fe8000000 0xdfffffff80000000 0x0efffffffc000000

def z839 : W := mkw 0x1f359acb00000000 0x78f9acd658000000 0x58381f8f80000000 0x02c1c0fc7c000000

def z840 : W := mkw 0x40f7fbff00cd9b68 0x7a07bfdff8066cdb 0xc03fffff803fffe3 0xf601fffffc01ffff

def z841 : W := mkw 0x1425128a00000000 0x00a1289450000000 0x983f1c0f80000000 0x04c1f8e07c000000

def z842 : W := mkw 0x808a400054b90000 0x0404520002a5c800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z843 : W := mkw 0x1e251aca00000000 0x00f128d650000000 0xde3f1fff80000000 0x0ef1f8fffc000000

def z844 : W := mkw 0x5ff7fbff00890000 0x7affbfdff8044800 0xdfffffff83c3800c 0x8efffffffc1e1c00

def z845 : W := mkw 0x5fb7fadf00000000 0x7afdbfd6f8000000 0xdc3fff8f80000000 0x0ee1fffc7c000000

def z846 : W := mkw 0x0025008a00000000 0x0001280450000000 0xd83f1c0f80000000 0x0ec1f8e07c000000

def z847 : W := mkw 0x20480520ba62d7a4 0x0102402905d316bd 0x67c003f07fe3fffe 0xfb3e001f83ff1fff

def z848 : W := mkw 0x80080400983468c2 0x0400402004c1a346 0x00000000003c78e3 0x500000000001e3c7

def z849 : W := mkw 0x0008040098204080 0x0000402004c10204 0x0000000078000000 0x0000000003c00000

def z850 : W := mkw 0x3fbec00032ab0000 0x11fdf60001955800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z851 : W := mkw 0x5ff7fbff67403601 0x7affbfdffb3a01b0 0xdfffffff87c03f1c 0x2efffffffc3e01f8

def z852 : W := mkw 0x4af7e9ff00000000 0x5a57bf4ff8000000 0xdfffffff80000000 0x0efffffffc000000

def z853 : W := mkw 0x1425128a44000000 0x00a1289452200000 0xfc3f1f8ffc000010 0x0fe1f8fc7fe00000

def z854 : W := mkw 0x0a11a8dd00040840 0x08508d46e8002042 0xfe3fffff843c78f3 0x5ff1fffffc21e3c7

def z855 : W := mkw 0x2b18ac55bb22c5a4 0x9958c562add9162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z856 : W := mkw 0xabbec00077bb0000 0x955df60003bdd800 0xa3ffe0007fff801f 0x851fff0003fffc00

def z857 : W := mkw 0x9425128a44102002 0x04a1289452208100 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z858 : W := mkw 0x20080400ba26ede6 0x0100402005d1376f 0x200000007a23ffea 0xf100000003d11fff

def z859 : W := mkw 0xa0080400ba36cde6 0x0500402005d1b66f 0x200000007a3fc7eb 0xf100000003d1fe3f

def z860 : W := mkw 0xd5e753aa45dd3a4a 0x96af3a9d522ee9d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z861 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0xfff81fffffc07f1c 0x6fffc0fffffe03f8

def z862 : W := mkw 0xa0080400fffffbea 0x8500402007ffffdf 0x200000007fffffff 0xf100000003ffffff

def z863 : W := mkw 0x1482400044890000 0x00a4120002244800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z864 : W := mkw 0x80080400ddbd68c2 0x8400402006edeb46 0x200000007dfc78f7 0x5100000003efe3c7

def z865 : W := mkw 0xd5e753aa45dd1a48 0xf6af3a9d522ee8d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z866 : W := mkw 0x1f401b6067403601 0x20fa00db033a01b0 0x3fc003f07fc03f1c 0x29fe001f83fe01f8

def z867 : W := mkw 0x0b10a85500000000 0x78588542a8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z868 : W := mkw 0x942d0488dc3448c0 0x04a1682446e1a246 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z869 : W := mkw 0x40b7e49f6f407601 0x5a05bf24fb7a03b0 0xa03fe00fffc07f1c 0x6501ff007ffe03f8

def z870 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff83ff87ef 0xbefffffffc1ffc3f

def z871 : W := mkw 0xd5e753aa44dd3a4a 0x76af3a9d5226e9d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z872 : W := mkw 0x20482534ff62f7a5 0x01024129a7fb17bd 0xe7c0e3fc7fe3fffe 0xff3e071fe3ff1fff

def z873 : W := mkw 0xb5af568affbf68c2 0x95ad7ab457fdfb46 0x25c703807ffff8ff 0xd12e381c03ffffc7

def z874 : W := mkw 0xaa18ac55fe36ede6 0x0d50c562aff1b76f 0x2200e0707e3ffffb 0xf110070383f1ffff

def z875 : W := mkw 0xbfbec84177bb0000 0xfdfdf6420bbdd800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z876 : W := mkw 0xdff7fbff45dd9b68 0xfeffbfdffa2eecdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z877 : W := mkw 0x80080400dc306082 0x0400402006e18304 0x200000007c007810 0x4100000003e003c0

def z878 : W := mkw 0x2018a415ba22c5a4 0x0900c520add1162d 0x2000e0007a23c7ea 0xf100070003d11e3f

def z879 : W := mkw 0xa0080400babbc5a4 0x8500402005d5de2d 0x200000007a3fc7eb 0xf100000003d1fe3f

def z880 : W := mkw 0x1f749b6300000000 0x78fba4db18000000 0x1df81f8380000000 0x00efc0fc1c000000

def z881 : W := mkw 0x9f641f606f507601 0xb4fb20fb037a83b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z882 : W := mkw 0xa009249cfe36ede6 0x05004924e7f1b76f 0xe607e3fc7e3ffffb 0xff303f1fe3f1ffff

def z883 : W := mkw 0x1f40096067401601 0x20fa004b033a00b0 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z884 : W := mkw 0xb5ae400077bb0000 0x95ad720003bdd800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z885 : W := mkw 0xbfbec84077bb0000 0x95fdf64203bdd800 0xfffffc707fff801f 0x8fffffe383fffc00

def z886 : W := mkw 0x9425128a00140842 0x04a128945000a042 0xdc3f1f8f801c0001 0x0ee1f8fc7c00e000

def z887 : W := mkw 0x55e773be00000000 0x72af3b9df0000000 0xdfffffff80000000 0x0efffffffc000000

def z888 : W := mkw 0xd5ef57aadc3468c2 0x76af7abd56e1a346 0x25c703807c3c78f3 0x512e381c03e1e3c7

def z889 : W := mkw 0x14a7528a00000000 0x00a53a9450000000 0xdfffff8f80000000 0x0efffffc7c000000

def z890 : W := mkw 0x40413ffd8844ffed 0x2a0209ffec4227ff 0x40001fff80007fe0 0x720000fffc0003ff

def z891 : W := mkw 0x802d168a983468c2 0x040168b454c1a346 0xf83f1f8ff83c78e3 0x5fc1f8fc7fc1e3c7

def z892 : W := mkw 0x5ff7dbeb00000000 0x7affbedf58000000 0x9fffff8380000000 0x0cfffffc1c000000

def z893 : W := mkw 0xd4ee7736dcf9f3aa 0x06a773b9b6e7cf9d 0x1bf8fc73fbc3870c 0xa0dfc7e39fde1c38

def z894 : W := mkw 0x6adbcde9baef5ecc 0x0b56de6f4dd77af6 0x1dff1f83fddc3815 0x00eff8fc1feee1c0

def z895 : W := mkw 0x6adbedfdbaefdfec 0x0b56df6fedd77eff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z896 : W := mkw 0x200804009822c1a4 0x0100402004c1160d 0x200000007823c0e2 0xd100000003c11e07

def z897 : W := mkw 0x5ff7fbff008d8968 0x7affbfdff8046c4b 0xffffffff87ff80ff 0x9ffffffffc3ffc07

def z898 : W := mkw 0x20080400ffefffed 0x0100402007ff7fff 0x200000007fffffff 0xf100000003ffffff

def z899 : W := mkw 0x80080400dc74fbea 0x0400402006e3a7df 0x200000007c3c7ff3 0x7100000003e1e3ff

def z900 : W := mkw 0x1f4017206f407200 0x00fa00b9037a0390 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z901 : W := mkw 0x54f7f3bf00000000 0x5aa7bf9df8000000 0xdfffffff80000000 0x0efffffffc000000

def z902 : W := mkw 0x20080400ba224484 0x0100402005d11224 0x200000007a004708 0x6100000003d00238

def z903 : W := mkw 0x1425128a00040840 0x00a1289450002042 0xdc3f1f8f841c3811 0x0ee1f8fc7c20e1c0

def z904 : W := mkw 0x208a400032ab0000 0x0104520001955800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z905 : W := mkw 0x1fb6c00000000000 0x10fdb60000000000 0xdffffc0f80000000 0x0effffe07c000000

def z906 : W := mkw 0xc08b609c90bd89ea 0x06045b04e485ec4f 0x8007e00c003f80e3 0x94003f006001fc07

def z907 : W := mkw 0x5ff6fb7700c99328 0x7affb7dbb8064c99 0x1bf8fc7383c3870c 0xa0dfc7e39c1e1c38

def z908 : W := mkw 0x7ff7fbff008b0000 0xfbffbfdff8045800 0xdfffffff80038000 0x8efffffffc001c00

def z909 : W := mkw 0xd4ef77bedcfdfbea 0x06a77bbdf6e7efdf 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z910 : W := mkw 0xa0080400fe326486 0x0500402007f19324 0x0000000078000000 0x0000000003c00000

def z911 : W := mkw 0x1e34ba5700000000 0x08f1a5d2b8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z912 : W := mkw 0x156513aa45403201 0x20ab289d522a0190 0xddff1f8f85c03814 0x0eeff8fc7c2e01c0

def z913 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xd838fc7ff823c7e2 0xf6c1c7e3ffc11e3f

def z914 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x5a381c7380000000 0x0ad1c0e39c000000

def z915 : W := mkw 0xbfbec84177bb0000 0x9dfdf6420bbdd800 0xbffffc03ffff801f 0x8dffffe01ffffc00

def z916 : W := mkw 0x3e35badf22028524 0x09f1add6f9101429 0xde3fffff82038708 0xaef1fffffc101c38

def z917 : W := mkw 0x142d168a982448c0 0x00a168b454c12246 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z918 : W := mkw 0x5fd3fbfd00cd9b68 0x2afe9fdfe8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z919 : W := mkw 0xd5e753aa45dd3a4b 0x26af3a9d522ee9d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z920 : W := mkw 0xbfbed20077bb0000 0x95fdf69003bdd800 0xffffff807fff801f 0x8ffffffc03fffc00

def z921 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x9c3f1c0380000000 0x0ce1f8e01c000000

def z922 : W := mkw 0x2b58ad75ff62f7a5 0x295ac56baffb17bd 0x23c0e0707fe3fffe 0xf11e070383ff1fff

def z923 : W := mkw 0x1ff7dbea00000000 0x30ffbedf50000000 0xdfffffff80000000 0x0efffffffc000000

def z924 : W := mkw 0x95a7528a45990000 0x94ad3a94522cc800 0xddff1f8f85dc0015 0x0eeff8fc7c2ee000

def z925 : W := mkw 0x5fd2fb7500000000 0x7afe97dba8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z926 : W := mkw 0x40c361bf00cd9b68 0x4a061b0df8066cdb 0xe7c7e3ff87ffffff 0xff3e3f1ffc3fffff

def z927 : W := mkw 0x1f35badf00000000 0x78f9add6f8000000 0xde3fffff80000000 0x0ef1fffffc000000

def z928 : W := mkw 0x40b7e8df00000000 0x5a05bf46f8000000 0xc03ffc7f80000000 0x0601ffe3fc000000

def z929 : W := mkw 0x80080400ff306483 0x0400402007f98324 0x0000000078000000 0x0000000003c00000

def z930 : W := mkw 0x0ab6e85500000000 0x1855b742a8000000 0xda3ffc7f80000000 0x0ed1ffe3fc000000

def z931 : W := mkw 0x4ad3fbff00cd9b68 0x6a569fdff8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z932 : W := mkw 0x1f10ba5500000000 0x28f885d2a8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z933 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x1ff81c0380000000 0x08ffc0e01c000000

def z934 : W := mkw 0x80090488dc3468c2 0x0400482446e1a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z935 : W := mkw 0x2b93d68aab8f68c2 0x915c9eb4555c7b46 0x43c0ff8f83c3f8ec 0xd21e07fc7c1e1fc7

def z936 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x9a38fc7ffa2387ea 0xb4d1c7e3ffd11c3f

def z937 : W := mkw 0x0a34a85700000000 0x5851a542b8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z938 : W := mkw 0x404125bc8844dbe8 0x0202092de44226df 0x40001fff80007fe0 0x720000fffc0003ff

def z939 : W := mkw 0x6bd2e97523cb9328 0xfb5e974ba91e5c99 0x03c0e07003c3870c 0xa01e0703801e1c38

def z940 : W := mkw 0x5ff7fbff008d8968 0x7affbfdff8046c4b 0xffffffff823fc7eb 0xfffffffffc11fe3f

def z941 : W := mkw 0x9425128a44142842 0x04a128945220a142 0x1c3f1f83841c3811 0x00e1f8fc1c20e1c0

def z942 : W := mkw 0x2bd2e97523cb9725 0xb95e974ba91e5cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z943 : W := mkw 0x3558b335d562b3a5 0x29aac599aeab159d 0x85f8e38f85e3b8f6 0x942fc71c7c2f1dc7

def z944 : W := mkw 0xa0080400ffff7ec3 0x8500402007fffbf6 0x200000007fffffff 0xf100000003ffffff

def z945 : W := mkw 0x4af7fbff00000000 0x7a57bfdff8000000 0xda3fffff80000000 0x0ed1fffffc000000

def z946 : W := mkw 0x20080400ba224484 0x0100402005d11224 0x200000007a23800a 0x8100000003d11c00

def z947 : W := mkw 0x7ff7fbff22cf9f6c 0x7bffbfdff9167cfb 0xffffffff87ffffff 0xfffffffffc3fffff

def z948 : W := mkw 0x0a109a4300000000 0x685084d218000000 0x18381c0380000000 0x00c1c0e01c000000

def z949 : W := mkw 0x4a50a97500000000 0x6a52854ba8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z950 : W := mkw 0x404125bc0844ff69 0x0202092de04227fb 0x400003fc00007fe0 0x7200001fe00003ff

def z951 : W := mkw 0x5f75bbff00000000 0x7afbaddff8000000 0xda38ffff80000000 0x0ed1c7fffc000000

def z952 : W := mkw 0x0a40012022401200 0x0052000901120090 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z953 : W := mkw 0x00080400ba204480 0x0000402005d10224 0x200000007a2047ea 0x7100000003d1023f

def z954 : W := mkw 0x80080400dcbd68c2 0x0400402006e5eb46 0x200000007ffff8ff 0xd100000003ffffc7

def z955 : W := mkw 0x2b18ac55bb22c5a5 0x2958c562add9162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z956 : W := mkw 0x1434920300000000 0x58a1a49018000000 0x18381c0380000000 0x00c1c0e01c000000

def z957 : W := mkw 0x9e35badf44142842 0x0cf1add6fa20a142 0xde3fffff841c3811 0x0ef1fffffc20e1c0

def z958 : W := mkw 0xe08b609c10bf8968 0x87045b04e085fc4b 0x8007e00c003f80e3 0x94003f006001fc07

def z959 : W := mkw 0x5ff7fbff008d0848 0x7affbfdff8046842 0xdfffffff801c0001 0x0efffffffc00e000

def z960 : W := mkw 0x40413fff8844dfec 0x6a0209fffc4226ff 0x40001fff80007fe0 0x720000fffc0003ff

def z961 : W := mkw 0x1fb7d28a008d0840 0x10fdbe9450046842 0xffffff8f87fff8ff 0xdffffffc7c3fffc7

def z962 : W := mkw 0x1fb6da4300000000 0x78fdb6d218000000 0x1bf8fc0380000000 0x00dfc7e01c000000

def z963 : W := mkw 0x8b480d60ff747ec3 0x245a406b07fba3f6 0x23c000707ffc7fff 0x711e000383ffe3ff

def z964 : W := mkw 0x0b50a97500000000 0x285a854ba8000000 0xdbf8fc7f80000000 0x0edfc7e3fc000000

def z965 : W := mkw 0x1f401b6067401200 0x20fa00db033a0090 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z966 : W := mkw 0xff7da1bc77769b68 0x97fbed0de3bbb4db 0x583803fc78007fe0 0x72c1c01fe3c003ff

def z967 : W := mkw 0x3f34ba5722028524 0x79f9a5d2b9101429 0x1a38fc7382038708 0xa0d1c7e39c101c38

def z968 : W := mkw 0x546513aa00000000 0x62a3289d50000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z969 : W := mkw 0x804905a8ff747ec3 0x0402482d47fba3f6 0xe7c703fc7ffc7fff 0x7f3e381fe3ffe3ff

def z970 : W := mkw 0xa0080400fffbf7a5 0x8500402007ffdfbd 0x200000007fffffff 0xf100000003ffffff

def z971 : W := mkw 0x1f25128a67000000 0x00f9289453380000 0xffff1f8fffc0001c 0x0ffff8fc7ffe0000

def z972 : W := mkw 0x942d128a54340840 0x04a1689452a1a042 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z973 : W := mkw 0xe0bfe09d90bf89ec 0x9f05ff04ec85fc4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z974 : W := mkw 0xd4ef57aadcfdfbea 0x06a77abd56e7efdf 0x25c703807fffffff 0xf12e381c03ffffff

def z975 : W := mkw 0x5ff7fbff00040840 0x7affbfdff8002042 0xdfffffff803c00e3 0x1efffffffc01e007

def z976 : W := mkw 0x5fe77bfe00cd9b68 0x22ff3bdff0066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z977 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff803fffe3 0xfefffffffc01ffff

def z978 : W := mkw 0x20082414ba22c5a4 0x01004120a5d1162d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z979 : W := mkw 0xdff7fbff67990000 0xfeffbfdffb3cc800 0xffffffffffdc001d 0x0ffffffffffee000

def z980 : W := mkw 0x1f349a4367000000 0x78f9a4d21b380000 0x3ff81c03ffc0001c 0x09ffc0e01ffe0000

def z981 : W := mkw 0x1425168a4c046840 0x00a128b452602342 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z982 : W := mkw 0x1e10ba5500000000 0x08f085d2a8000000 0xde38ffff80000000 0x0ef1c7fffc000000

def z983 : W := mkw 0xe0493bff77bb0000 0xef0249dffbbdd800 0x60001fffffff801f 0x830000fffffffc00

def z984 : W := mkw 0x5ff7fbff45002001 0x7affbfdffa280100 0xdfffffff80000000 0x0efffffffc000000

def z985 : W := mkw 0x0010a01500000000 0x08008500a8000000 0xd838fc0f80000000 0x0ec1c7e07c000000

def z986 : W := mkw 0x1f401b6000000000 0x20fa00db00000000 0xdff81fff80000000 0x0effc0fffc000000

def z987 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xfe3f1ffffe3c7ffb 0x7ff1f8fffff1e3ff

def z988 : W := mkw 0x80080400ff707683 0x0400402007fb83b4 0x200000007fc07f1c 0x6100000003fe03f8

def z989 : W := mkw 0x5eb7fadf00000000 0x5af5bfd6f8000000 0xde3fffff80000000 0x0ef1fffffc000000

def z990 : W := mkw 0x0001008800040840 0x0000080440002042 0xfc3f1f8f843c78f3 0x5fe1f8fc7c21e3c7

def z991 : W := mkw 0x5ff7fbff67403201 0x7affbfdffb3a0190 0xffffffffffc0381c 0x0ffffffffffe01c0

def z992 : W := mkw 0xbf8a400077bb0000 0x85fc520003bdd800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z993 : W := mkw 0x20080400baabc5a4 0x0100402005d55e2d 0x200000007fffc7ff 0xf100000003fffe3f

def z994 : W := mkw 0x95ae400055b90000 0x94ad720002adc800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z995 : W := mkw 0xdff7fbff45543a43 0x7effbfdffa2aa1d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z996 : W := mkw 0x5fb6fa5700000000 0x7afdb7d2b8000000 0x1838fc0380000000 0x00c1c7e01c000000

def z997 : W := mkw 0x5ff7fbff00449b68 0x7affbfdff80224db 0xffffffff87c07ffc 0x7ffffffffc3e03ff

def z998 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x27c003f07fc07f1c 0x613e001f83fe03f8

def z999 : W := mkw 0x2a18a85532228120 0x0950c542a9911409 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z1000 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0xfffffc0fffff801f 0x8fffffe07ffffc00

def z1001 : W := mkw 0x20080400ba224080 0x0100402005d11204 0x200000007a23c0ea 0xd100000003d11e07

def z1002 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0xfa38fc7f802040e2 0x5fd1c7e3fc010207

def z1003 : W := mkw 0x0a50a97500000000 0x0852854ba8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z1004 : W := mkw 0x40c361bc00cd9b68 0x02061b0de0066cdb 0x27c7e3f007ffffff 0xf13e3f1f803fffff

def z1005 : W := mkw 0x9424120244102002 0x04a1209012208100 0x18381c0380000000 0x00c1c0e01c000000

def z1006 : W := mkw 0x1400120000000000 0x00a0009000000000 0xdc381f8f80000000 0x0ee1c0fc7c000000

def z1007 : W := mkw 0xc08b649cdcbde9ea 0x06045b24e6e5ef4f 0xa007e00c7c3ff8f3 0xd5003f0063e1ffc7

def z1008 : W := mkw 0x5ff7fbff00cd1a48 0x7affbfdff80668d2 0xffffffff87dc7f1d 0x6ffffffffc3ee3f8

def z1009 : W := mkw 0x5ff7fbff44000000 0x7affbfdffa200000 0xfffffffffc000010 0x0fffffffffe00000

def z1010 : W := mkw 0x40653bff00000000 0x6a0329dff8000000 0xc03f1fff80000000 0x0601f8fffc000000

def z1011 : W := mkw 0x1fb6c00067890000 0x10fdb600033c4800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1012 : W := mkw 0x14a7528a00890000 0x00a53a9450044800 0xffffff8f87ff801f 0x8ffffffc7c3ffc00

def z1013 : W := mkw 0x5ff7fbff008d8968 0x7affbfdff8046c4b 0xffffffff843ff8f3 0xdffffffffc21ffc7

def z1014 : W := mkw 0x2a10a85522020000 0x09508542a9101000 0xda38fc7f82038008 0x8ed1c7e3fc101c00

def z1015 : W := mkw 0x952d168add3468c3 0x24a968b456e9a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1016 : W := mkw 0x1425128a00000000 0x00a1289450000000 0x1c3f1f8380000000 0x00e1f8fc1c000000

def z1017 : W := mkw 0x55e753aa45cd3a49 0x72af3a9d522e69d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z1018 : W := mkw 0xab9ac00077bb0000 0x955cd60003bdd800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z1019 : W := mkw 0x2018a4159822c1a4 0x0900c520acc1160d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z1020 : W := mkw 0x408b609c90ad89e8 0x02045b04e4856c4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z1021 : W := mkw 0x5ff7fbff00441a40 0x7affbfdff80220d2 0xffffffff87fc7fff 0x7ffffffffc3fe3ff

def z1022 : W := mkw 0x60cb65bcffefffed 0x03065b2de7ff7fff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z1023 : W := mkw 0x7ff7fbff23cb1601 0xfbffbfdff91e58b0 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1024 : W := mkw 0x00090488982448c0 0x0000482444c12246 0xe407038c7c3c78f3 0x5f20381c63e1e3c7

def z1025 : W := mkw 0x7ff7fbff00028124 0x7bffbfdff8001409 0xdfffffff80038000 0x8efffffffc001c00

def z1026 : W := mkw 0x004005204c407200 0x0002002902620390 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z1027 : W := mkw 0x0009168a982468c2 0x000048b454c12346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1028 : W := mkw 0x5ff7fbff45403201 0x7affbfdffa2a0190 0xffffffff87c07f1c 0x6ffffffffc3e03f8

def z1029 : W := mkw 0x1fb7fadf00000000 0x18fdbfd6f8000000 0xdfffffff80000000 0x0efffffffc000000

def z1030 : W := mkw 0xbfbed20277bb0000 0xf5fdf69013bdd800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1031 : W := mkw 0x1425128a00000000 0x00a1289450000000 0xfc3f1f8f843c0013 0x0fe1f8fc7c21e000

def z1032 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0xffffe0707fffc71f 0xefffff0383fffe38

def z1033 : W := mkw 0x80090488dc3468c2 0x0400482446e1a346 0x240703807c3c78f3 0x5120381c03e1e3c7

def z1034 : W := mkw 0x1fb7dacb00000000 0x78fdbed658000000 0xdfffff8f80000000 0x0efffffc7c000000

def z1035 : W := mkw 0x4bd2e97523c99729 0x7a5e974ba91e4cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z1036 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xe407038c7c3c78f3 0x5f20381c63e1e3c7

def z1037 : W := mkw 0x1f749b6323401601 0x78fba4db191a00b0 0x1bf81c7383c0070c 0x20dfc0e39c1e0038

def z1038 : W := mkw 0x00080400982448c0 0x0000402004c12246 0x200000007c3c78f3 0x5100000003e1e3c7

def z1039 : W := mkw 0x6adaed75baefdfec 0x0b56d76badd77eff 0x23c0e0707fffffff 0xf11e070383ffffff

def z1040 : W := mkw 0x1fb6fa5700000000 0x78fdb7d2b8000000 0xdffffc7f80000000 0x0effffe3fc000000

def z1041 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0x58381c7f80000000 0x02c1c0e3fc000000

def z1042 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0xffffe00c7fffc0ff 0xdfffff0063fffe07

def z1043 : W := mkw 0x4bd3fbff00000000 0x7a5e9fdff8000000 0xdbf8ffff80000000 0x0edfc7fffc000000

def z1044 : W := mkw 0x00c2613400c99320 0x00061309a0064c99 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z1045 : W := mkw 0x1f641b6200000000 0x20fb20db10000000 0x5ff81ff380000000 0x0affc0ff9c000000

def z1046 : W := mkw 0x2a080c40ba22c5a4 0x0150406205d1162d 0x220000707a23c7ea 0xf110000383d11e3f

def z1047 : W := mkw 0x40c361bc00000000 0x02061b0de0000000 0xdfffffff80000000 0x0efffffffc000000

def z1048 : W := mkw 0x0a10a85522000000 0x08508542a9100000 0xfa38fc7ffa000008 0x0fd1c7e3ffd00000

def z1049 : W := mkw 0x1424120200000000 0x00a1209010000000 0xd8381c0f80000000 0x0ec1c0e07c000000

def z1050 : W := mkw 0x9f349a4344102002 0x7cf9a4d21a208100 0x18381c0380000000 0x00c1c0e01c000000

def z1051 : W := mkw 0x0a50a97500401200 0x0852854ba8020090 0xfff8ffff87c07f1c 0x6fffc7fffc3e03f8

def z1052 : W := mkw 0x546533be00000000 0x02a3299df0000000 0xdc3f1fff80000000 0x0ee1f8fffc000000

def z1053 : W := mkw 0x5ff7fbff00403201 0x7affbfdff8020190 0xdfffffff80003800 0x0efffffffc0001c0

def z1054 : W := mkw 0x808a4400dcbd68c2 0x0404522006e5eb46 0xa7c7e0007ffff8ff 0xdd3e3f0003ffffc7

def z1055 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x9bffe0007bff800f 0x84dfff0003dffc00

def z1056 : W := mkw 0x40413fff8844fbea 0x6a0209fffc4227df 0x40001fff80007fe0 0x720000fffc0003ff

def z1057 : W := mkw 0xbf3c9e43ff326487 0x2df9e4f21ff99324 0x18381c03f8000000 0x00c1c0e01fc00000

def z1058 : W := mkw 0x54a7729e008d8968 0x02a53b94f0046c4b 0xdc3fff8f803f80e3 0x9ee1fffc7c01fc07

def z1059 : W := mkw 0x1435b29f00000000 0x08a1ad94f8000000 0xdc3fff8f80000000 0x0ee1fffc7c000000

def z1060 : W := mkw 0x0a18ac559820c1a0 0x0850c562acc1060d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z1061 : W := mkw 0xa0080400ff76ffe7 0x0500402007fbb7ff 0x200000007fffffff 0xf100000003ffffff

def z1062 : W := mkw 0x5ff7fbff00048968 0x7affbfdff800244b 0xdfffffff800000e0 0x1efffffffc000007

def z1063 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x1ffffff380000000 0x00ffffff9c000000

def z1064 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x5a38fc7ffa03c7e8 0xf2d1c7e3ffd01e3f

def z1065 : W := mkw 0x0a10884100000000 0x0850844208000000 0xd8381c0f80000000 0x0ec1c0e07c000000

def z1066 : W := mkw 0x404125bc8844fbea 0x0202092de44227df 0x400003fc00007fe0 0x7200001fe00003ff

def z1067 : W := mkw 0x00c341a800cd1a40 0x00061a0d400668d2 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z1068 : W := mkw 0x9fae400077b90000 0x04fd720003bdc800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1069 : W := mkw 0x1f34ba5700000000 0x78f9a5d2b8000000 0x1a38fc7380000000 0x00d1c7e39c000000

def z1070 : W := mkw 0xe0bfe09f90bf89ee 0x0f05ff04fc85fc4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z1071 : W := mkw 0x4a93e8dd00000000 0x0a549f46e8000000 0xda3ffc7f80000000 0x0ed1ffe3fc000000

def z1072 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xe200e07c7a23c7ea 0xff100703e3d11e3f

def z1073 : W := mkw 0x5f75bbff00000000 0x7afbaddff8000000 0x5ff81fff80000000 0x0affc0fffc000000

def z1074 : W := mkw 0x1f749b6300000000 0x78fba4db18000000 0x58381ff380000000 0x02c1c0ff9c000000

def z1075 : W := mkw 0x80080400dc306082 0x0400402006e18304 0x20000000782040e2 0x5100000003c10207

def z1076 : W := mkw 0xdff7fbff45dd1a48 0xfeffbfdffa2ee8d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z1077 : W := mkw 0x80080400dc306082 0x0400402006e18304 0x200000007c3c0013 0x0100000003e1e000

def z1078 : W := mkw 0x0a82400022890000 0x0054120001144800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z1079 : W := mkw 0x14651bea00000000 0x20a328df50000000 0xdc3f1fff80000000 0x0ee1f8fffc000000

def z1080 : W := mkw 0x3fb6e855238b8524 0x99fdb742a91c5c29 0xdffffc7f83c3870c 0xaeffffe3fc1e1c38

def z1081 : W := mkw 0x40413fff0844ff69 0x6a0209fff84227fb 0x40001fff80007fe0 0x720000fffc0003ff

def z1082 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff8223800a 0x8ffffffffc111c00

def z1083 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x5c3f1f8ffc1c78f1 0x52e1f8fc7fe0e3c7

def z1084 : W := mkw 0x0a10a85500008120 0x08508542a8000409 0xda38fc7f82038708 0xaed1c7e3fc101c38

def z1085 : W := mkw 0x4a11a8df00000000 0x4a508d46f8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z1086 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x5dc01ff07dc07f14 0x62ee00ff83ee03f8

def z1087 : W := mkw 0x2b9ac400bbabc5a4 0x915cd62005dd5e2d 0x23c0e0007be3c7ee 0xf11e070003df1e3f

def z1088 : W := mkw 0x1f401f60ef407681 0x20fa00fb077a03b4 0x7fc01fffffc07ffc 0x7bfe00fffffe03ff

def z1089 : W := mkw 0x1425128a00040840 0x00a1289450002042 0xdc3f1f8f800078e0 0x5ee1f8fc7c0003c7

def z1090 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x1fffe0007fdf801d 0x80ffff0003fefc00

def z1091 : W := mkw 0x1524120200000000 0x70a9209010000000 0x18381c0380000000 0x00c1c0e01c000000

def z1092 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x9a38fc0380000000 0x0cd1c7e01c000000

def z1093 : W := mkw 0x4ab7e8df00000000 0x5a55bf46f8000000 0x983ffc0f80000000 0x04c1ffe07c000000

def z1094 : W := mkw 0x95e753aa45dd3a43 0xb4af3a9d522ee9d2 0x05c7038005dc3815 0x002e381c002ee1c0

def z1095 : W := mkw 0x20080400ff22c5a4 0x0100402007f9162d 0x200000007fe3c7fe 0xf100000003ff1e3f

def z1096 : W := mkw 0x4ad2e97500c99328 0x0a56974ba8064c99 0xdbf8fc7f83c3870c 0xaedfc7e3fc1e1c38

def z1097 : W := mkw 0x1fb6d20200000000 0x10fdb69010000000 0x9ffffc0380000000 0x0cffffe01c000000

def z1098 : W := mkw 0x80090488dc3468c2 0x0400482446e1a346 0xa007000c7c3c78f3 0x5500380063e1e3c7

def z1099 : W := mkw 0xa08a6414ffbbc5a4 0x85045320a7fdde2d 0xe7c7e07c7fffc7ff 0xff3e3f03e3fffe3f

def z1100 : W := mkw 0x1f349a4323000401 0x78f9a4d219180020 0x18381c0380000000 0x00c1c0e01c000000

def z1101 : W := mkw 0x40413bff00000000 0x6a0209dff8000000 0xd8381fff80000000 0x0ec1c0fffc000000

def z1102 : W := mkw 0x0b10884100000000 0x7858844208000000 0x18381c0380000000 0x00c1c0e01c000000

def z1103 : W := mkw 0x1425128a44002000 0x00a1289452200100 0xdc3f1f8f84003810 0x0ee1f8fc7c2001c0

def z1104 : W := mkw 0x6bd2e97523cb972c 0x9b5e974ba91e5cb9 0x03c0e07003c3870c 0xa01e0703801e1c38

def z1105 : W := mkw 0x80080400983448c2 0x0400402004c1a246 0x20000000783c40e3 0x5100000003c1e207

def z1106 : W := mkw 0x54e753aa00000000 0x02a73a9d50000000 0xddff1f8f80000000 0x0eeff8fc7c000000

def z1107 : W := mkw 0x5ef7fbff00cd9b68 0x0af7bfdff8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1108 : W := mkw 0x5ff7fbff00008120 0x7affbfdff8000409 0xdfffffff82038708 0xaefffffffc101c38

def z1109 : W := mkw 0x5ff7fbff67401601 0x7affbfdffb3a00b0 0xffffffffffc0071c 0x2ffffffffffe0038

def z1110 : W := mkw 0x5ff7fbff23cd9f69 0x7affbfdff91e6cfb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1111 : W := mkw 0x9f359acb44142842 0x7cf9acd65a20a142 0x1c3f1f83841c3811 0x00e1f8fc1c20e1c0

def z1112 : W := mkw 0x3f50bb7523429725 0x29fa85dba91a14b9 0xdff8ffff83c3870c 0xaeffc7fffc1e1c38

def z1113 : W := mkw 0xa0080400ffffdfec 0x8500402007fffeff 0x200000007fffffff 0xf100000003ffffff

def z1114 : W := mkw 0x2a080400ba22c5a4 0x0150402005d1162d 0x3a0000007a23c7ea 0xf9d0000003d11e3f

def z1115 : W := mkw 0x008a400010a90000 0x0004520000854800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1116 : W := mkw 0x20080400bbabc5a4 0x8100402005dd5e2d 0x200000007be3c7ee 0xf100000003df1e3f

def z1117 : W := mkw 0x80480520dc747ac2 0x0402402906e3a3d6 0x67c003f07ffc7fff 0x7b3e001f83ffe3ff

def z1118 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0x000000007c1c3811 0x0000000003e0e1c0

def z1119 : W := mkw 0x5ff7dbeb00cd1a48 0x7affbedf580668d2 0x1dff1f8385dc3815 0x00eff8fc1c2ee1c0

def z1120 : W := mkw 0xc0ca6534dcfdfbea 0x06065329a6e7efdf 0x23c0e0707fffffff 0xf11e070383ffffff

def z1121 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0x00000000780078e0 0x5000000003c003c7

def z1122 : W := mkw 0x5ff7fbff45000000 0x7affbfdffa280000 0xdfffffff85c00014 0x0efffffffc2e0000

def z1123 : W := mkw 0x1f401f602a405600 0x20fa00fb015202b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1124 : W := mkw 0x0083609c008d8960 0x00041b04e0046c4b 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z1125 : W := mkw 0xbfbed20077bb2000 0x95fdf69003bdd900 0xbfffe3807fffb81f 0x8dffff1c03fffdc0

def z1126 : W := mkw 0x54b7f29f008d8968 0x5aa5bf94f8046c4b 0xfc3fff8f843ff8f3 0xdfe1fffc7c21ffc7

def z1127 : W := mkw 0x14251acb00000000 0x68a128d658000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z1128 : W := mkw 0x40b7f29f00000000 0x5a05bf94f8000000 0xc03fff8f80000000 0x0601fffc7c000000

def z1129 : W := mkw 0x1f359acb00000000 0x78f9acd658000000 0x983f1c0f80000000 0x04c1f8e07c000000

def z1130 : W := mkw 0x0000000000000000 0x0000000000000000 0xf8381c0f802040e2 0x5fc1c0e07c010207

def z1131 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0xe000000c7a23c7ea 0xff00000063d11e3f

def z1132 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x9bfffc7f80000000 0x04dfffe3fc000000

def z1133 : W := mkw 0x60bfe09f90af89ec 0x5b05ff04fc857c4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z1134 : W := mkw 0x404125bc8844dfec 0x0202092de44226ff 0x400003fc00007fe0 0x7200001fe00003ff

def z1135 : W := mkw 0x20082c55ba22c5a4 0x09004162add1162d 0x200000707a23c7ea 0xf100000383d11e3f

def z1136 : W := mkw 0x5ff7fbff67000000 0x7affbfdffb380000 0xdffffffff8000000 0x0effffffffc00000

def z1137 : W := mkw 0x15401f604d407601 0x20aa00fb026a03b0 0x7dc01ff07dc07f14 0x6bee00ff83ee03f8

def z1138 : W := mkw 0x7ff7fbff23cf9b68 0xfbffbfdff91e7cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1139 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x5bc01ff07bc07f0c 0x62de00ff83de03f8

def z1140 : W := mkw 0x5ff7dbeb00000000 0x7affbedf58000000 0x5fff1ff380000000 0x0afff8ff9c000000

def z1141 : W := mkw 0xc0cb45a8dcfd7aca 0x06065a2d46e7ebd6 0x25c703807dfc78f7 0x512e381c03efe3c7

def z1142 : W := mkw 0x1f75bbff00000000 0x28fbaddff8000000 0xdfffffff80000000 0x0efffffffc000000

def z1143 : W := mkw 0x14b7d28a00000000 0x10a5be9450000000 0xdc3fff8f80000000 0x0ee1fffc7c000000

def z1144 : W := mkw 0x9fb6e85545990000 0x9cfdb742aa2cc800 0xdffffc7f85dc0015 0x0effffe3fc2ee000

def z1145 : W := mkw 0x5ff7fbff00cd1a48 0x7affbfdff80668d2 0xffffffff85fc78f7 0x5ffffffffc2fe3c7

def z1146 : W := mkw 0x14241a4300000000 0x68a120d218000000 0x18381c0380000000 0x00c1c0e01c000000

def z1147 : W := mkw 0x60ca6534baebd7ac 0x03065329a5d75ebd 0x23c0e0707be3c7ee 0xf11e070383df1e3f

def z1148 : W := mkw 0x952d168add3468c2 0x04a968b456e9a346 0xfdff1f8ffdfc78f7 0x5feff8fc7fefe3c7

def z1149 : W := mkw 0x20082414ba22c5a4 0x01004120a5d1162d 0x2200e0707a23c7ea 0xf110070383d11e3f

def z1150 : W := mkw 0x80090488dc3468c2 0x0400482446e1a346 0x6000038c7c3c78f3 0x5300001c63e1e3c7

def z1151 : W := mkw 0x5ff7fbff00890000 0x7affbfdff8044800 0xdfffffff803f8003 0x8efffffffc01fc00

def z1152 : W := mkw 0x9fb7d28a459d2842 0x94fdbe94522ce942 0xdfffff8f85dc3815 0x0efffffc7c2ee1c0

def z1153 : W := mkw 0x40f7fbff00000000 0x7a07bfdff8000000 0xc7ffffff80000000 0x0e3ffffffc000000

def z1154 : W := mkw 0x0000201400008120 0x00000100a0000409 0xfa38fc7f8223c7ea 0xffd1c7e3fc111e3f

def z1155 : W := mkw 0x956d17aaff747ec3 0x24ab68bd57fba3f6 0x25c703807ffc7fff 0x712e381c03ffe3ff

def z1156 : W := mkw 0x4a51a9fd00449b68 0x0a528d4fe80224db 0xda38ffff80007fe0 0x7ed1c7fffc0003ff

def z1157 : W := mkw 0x3f9ac00077ab0000 0x01fcd60003bd5800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1158 : W := mkw 0xa0080400ffbfede6 0x8500402007fdff6f 0x200000007fffffff 0xf100000003ffffff

def z1159 : W := mkw 0x0008040098204080 0x0000402004c10204 0xe000000c782040e2 0x5f00000063c10207

def z1160 : W := mkw 0x0b92e85500000000 0x185c9742a8000000 0xdbf8fc7f80000000 0x0edfc7e3fc000000

def z1161 : W := mkw 0x0a10a85500cd9b68 0x08508542a8066cdb 0xfa38fc7f87ffffff 0xffd1c7e3fc3fffff

def z1162 : W := mkw 0x9425128a44100000 0x04a1289452208000 0xdc3f1f8f841c0011 0x0ee1f8fc7c20e000

def z1163 : W := mkw 0xe0bfe09f10bf8968 0xdf05ff04f885fc4b 0x803fe00f803f80e3 0x9401ff007c01fc07

def z1164 : W := mkw 0x40b7fadf00000000 0x7a05bfd6f8000000 0x803ffc0f80000000 0x0401ffe07c000000

def z1165 : W := mkw 0x2a188c41ba224484 0x0950c4620dd11224 0x0000000078000000 0x0000000003c00000

def z1166 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xfe38fffffe23fffa 0xfff1c7fffff11fff

def z1167 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff85dc7ff5 0x7efffffffc2ee3ff

def z1168 : W := mkw 0x156513aa00000000 0x20ab289d50000000 0xddff1f8f80000000 0x0eeff8fc7c000000

def z1169 : W := mkw 0x20080400bb62d7a5 0x0100402005db16bd 0x200000007be3c7ee 0xf100000003df1e3f

def z1170 : W := mkw 0x942c1602dc3468c2 0x04a160b016e1a346 0x200000007c3c78f3 0x5100000003e1e3c7

def z1171 : W := mkw 0x208a4400baabc5a4 0x0104522005d55e2d 0xa7c7e0007fffc7ff 0xfd3e3f0003fffe3f

def z1172 : W := mkw 0x1f74bb7700000000 0x78fba5dbb8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z1173 : W := mkw 0x4bf7fbff00000000 0x7a5fbfdff8000000 0xc3ffffff80000000 0x061ffffffc000000

def z1174 : W := mkw 0x00082c559820c5a4 0x08004162acc1062d 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z1175 : W := mkw 0x5ff7fbff67401200 0x7affbfdffb3a0090 0xffffffffffc07f1c 0x6ffffffffffe03f8

def z1176 : W := mkw 0x1f34a85500000000 0x18f9a542a8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z1177 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x5bf8ffff80000000 0x02dfc7fffc000000

def z1178 : W := mkw 0xa0080400ff32c5a4 0x8500402007f9962d 0x200000007a23c7ea 0xf100000003d11e3f

def z1179 : W := mkw 0x4a51bbff00000000 0x6a528ddff8000000 0x58381fff80000000 0x02c1c0fffc000000

def z1180 : W := mkw 0x1f109a4100000000 0x28f884d208000000 0x18381c0380000000 0x00c1c0e01c000000

def z1181 : W := mkw 0x0a50bb7500000000 0x285285dba8000000 0xda38ffff80000000 0x0ed1c7fffc000000

def z1182 : W := mkw 0xa0080400fe366cc6 0x0500402007f1b366 0x200000007c3c78f3 0x5100000003e1e3c7

def z1183 : W := mkw 0x604925bcba66dfec 0x0302492de5d336ff 0x600003fc7a23ffea 0xf300001fe3d11fff

def z1184 : W := mkw 0x000824149820c1a0 0x00004120a4c1060d 0xe200e07c7a23c7ea 0xff100703e3d11e3f

def z1185 : W := mkw 0x20080400ba62d7a4 0x0100402005d316bd 0x200000007fe3fffe 0xf100000003ff1fff

def z1186 : W := mkw 0x20080400ff22e5a5 0x0100402007f9172d 0x200000007a23c7ea 0xf100000003d11e3f

def z1187 : W := mkw 0x7ff7fbff22cb972c 0x7bffbfdff9165cb9 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1188 : W := mkw 0x0a34884300000000 0x5851a44218000000 0x18381c0380000000 0x00c1c0e01c000000

def z1189 : W := mkw 0x4bd3e9fd00cd9b68 0x7a5e9f4fe8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1190 : W := mkw 0xbfbec002f7bb0082 0x95fdf60017bdd804 0xbfffe003ffff801f 0x8dffff001ffffc00

def z1191 : W := mkw 0x00401f606f407601 0x200200fb037a03b0 0x67c01ff07fc07f1c 0x6b3e00ff83fe03f8

def z1192 : W := mkw 0x20080400baebd7ac 0x0100402005d75ebd 0x200000007be3c7ee 0xf100000003df1e3f

def z1193 : W := mkw 0x5ff7fbff00401200 0x7affbfdff8020090 0xdfffffff85c03814 0x0efffffffc2e01c0

def z1194 : W := mkw 0x5ff7fbff00c91200 0x7affbfdff8064890 0xffffffff87ffff1f 0xeffffffffc3ffff8

def z1195 : W := mkw 0x5e75bbff00000000 0x6af3addff8000000 0xde3fffff80000000 0x0ef1fffffc000000

def z1196 : W := mkw 0xa0080400fe32c5a4 0x0500402007f1962d 0x200000007e3fc7fb 0xf100000003f1fe3f

def z1197 : W := mkw 0x1f35928a00000000 0x10f9ac9450000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z1198 : W := mkw 0xc0cb65bcfffdffeb 0x06065b2de7ffefff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z1199 : W := mkw 0x40412dfc0844df68 0x0202096fe04226fb 0x40001ffc00007fe0 0x720000ffe00003ff

def z1200 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0x1fc01ff07fc03f1c 0x20fe00ff83fe01f8

def z1201 : W := mkw 0x5ff7fbff00042842 0x7affbfdff8002142 0xdfffffff80003800 0x0efffffffc0001c0

def z1202 : W := mkw 0x4ad2e97500000000 0x0a56974ba8000000 0xdbf8fc7f80000000 0x0edfc7e3fc000000

def z1203 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0x9838fc0f80000000 0x04c1c7e07c000000

def z1204 : W := mkw 0x1425128a00000000 0x00a1289450000000 0xfc3f1f8f802040e2 0x5fe1f8fc7c010207

def z1205 : W := mkw 0x2a10884122020404 0x0950844209101020 0x18381c0380000000 0x00c1c0e01c000000

def z1206 : W := mkw 0x54e77bff00cd9b68 0x6aa73bdff8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1207 : W := mkw 0x1424120200000000 0x00a1209010000000 0x5c381f8380000000 0x0ae1c0fc1c000000

def z1208 : W := mkw 0x1f509b6100000000 0x28fa84db08000000 0x5ff81ff380000000 0x0affc0ff9c000000

def z1209 : W := mkw 0x1f34920200000000 0x10f9a49010000000 0x18381c0380000000 0x00c1c0e01c000000

def z1210 : W := mkw 0x80080400dc34e9e2 0x0400402006e1a74f 0x200000007e3ffffb 0xf100000003f1ffff

def z1211 : W := mkw 0x609be09c10af8968 0x0304df04e0857c4b 0x803fe00c003f80e3 0x9401ff006001fc07

def z1212 : W := mkw 0xb5bec00077bb0000 0x95adf60003bdd800 0xa5ffe0007fff801f 0x852fff0003fffc00

def z1213 : W := mkw 0x2b18ac55bb22c5a4 0x0958c562add9162d 0xfbf8fc7ffbe3c7ee 0xffdfc7e3ffdf1e3f

def z1214 : W := mkw 0xdff7fbff45d93201 0xfeffbfdffa2ec990 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z1215 : W := mkw 0x2a10a85522028524 0x09508542a9101429 0xfa38fc7f8223c7ea 0xffd1c7e3fc111e3f

def z1216 : W := mkw 0x9fbec00054b90000 0x14fdf60002a5c800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1217 : W := mkw 0x0000285500000000 0x08000142a8000000 0xd8381c7f80000000 0x0ec1c0e3fc000000

def z1218 : W := mkw 0x0040012067401200 0x00020009033a0090 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z1219 : W := mkw 0x0b401f606f407601 0x205a00fb037a03b0 0x63c01ff07fc07f1c 0x631e00ff83fe03f8

def z1220 : W := mkw 0x00080400dc206080 0x0000402006e10304 0x200000007c2078f2 0x5100000003e103c7

def z1221 : W := mkw 0x60cb65bcba22c5a4 0x03065b2de5d1162d 0xe7c7e3fc7a23c7ea 0xff3e3f1fe3d11e3f

def z1222 : W := mkw 0x7ff7fbff23429725 0x7bffbfdff91a14b9 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1223 : W := mkw 0x5ff7fbff00898128 0x7affbfdff8044c09 0xdfffffff80038000 0x8efffffffc001c00

def z1224 : W := mkw 0x4bd2e97500c99328 0x7a5e974ba8064c99 0xfbf8fc7f83e3c7ee 0xffdfc7e3fc1f1e3f

def z1225 : W := mkw 0xa0080400feffffee 0x0500402007f7ffff 0x200000007fffffff 0xf100000003ffffff

def z1226 : W := mkw 0x1f40132067403201 0x20fa0099033a0190 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z1227 : W := mkw 0x5ff7fbff00401200 0x7affbfdff8020090 0xdfffffff80007f00 0x6efffffffc0003f8

def z1228 : W := mkw 0x5ff7fbff00401200 0x7affbfdff8020090 0xdfffffff83c0070c 0x2efffffffc1e0038

def z1229 : W := mkw 0x20080400baafcdec 0x0100402005d57e6f 0x200000007a3fc7eb 0xf100000003d1fe3f

def z1230 : W := mkw 0x5ff7fbff00008120 0x7affbfdff8000409 0xdfffffff802380e2 0x9efffffffc011c07

def z1231 : W := mkw 0x200804009822c5a4 0x0100402004c1162d 0x000000000023c7e2 0xf000000000011e3f

def z1232 : W := mkw 0x1e359acb00000000 0x08f1acd658000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z1233 : W := mkw 0x0a10a85500008524 0x08508542a8000429 0xda38fc7f80000700 0x2ed1c7e3fc000038

def z1234 : W := mkw 0x54b7f29f00000000 0x5aa5bf94f8000000 0x983ffc0f80000000 0x04c1ffe07c000000

def z1235 : W := mkw 0x0a92e85500000000 0x08549742a8000000 0xdffffc7f80000000 0x0effffe3fc000000

def z1236 : W := mkw 0x0a10800000000000 0x0050840000000000 0xda38fc0f80000000 0x0ed1c7e07c000000

def z1237 : W := mkw 0x2b92e855238b0000 0x995c9742a91c5800 0xdbf8fc7f83c3800c 0x8edfc7e3fc1e1c00

def z1238 : W := mkw 0x1fb6c84100000000 0x18fdb64208000000 0x9ffffc0380000000 0x0cffffe01c000000

def z1239 : W := mkw 0xd4e773be44ddbb6a 0x06a73b9df226eddb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1240 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0xfa38fc7f82004708 0x6fd1c7e3fc100238

def z1241 : W := mkw 0xbf3c9e42ff326483 0xb5f9e4f217f99324 0x18381c03f8000000 0x00c1c0e01fc00000

def z1242 : W := mkw 0x5ff7fbff22000400 0x7affbfdff9100020 0xdfffffff82000708 0x2efffffffc100038

def z1243 : W := mkw 0x5fd3fbfd00000000 0x2afe9fdfe8000000 0xdfffffff80000000 0x0efffffffc000000

def z1244 : W := mkw 0x1e349a4300000000 0x08f1a4d218000000 0x18381c0380000000 0x00c1c0e01c000000

def z1245 : W := mkw 0x0a11badf00000000 0x08508dd6f8000000 0xda38ffff80000000 0x0ed1c7fffc000000

def z1246 : W := mkw 0x80082414dc34e9e2 0x04004120a6e1a74f 0xe200e07c7e3ffffb 0xff100703e3f1ffff

def z1247 : W := mkw 0x1425128a00042842 0x00a1289450002142 0xdc3f1f8f80003800 0x0ee1f8fc7c0001c0

def z1248 : W := mkw 0xa0080400ff326082 0x8500402007f99304 0x0000000078000000 0x0000000003c00000

def z1249 : W := mkw 0x1e34a85500000000 0x08f1a542a8000000 0xde3ffc7f80000000 0x0ef1ffe3fc000000

def z1250 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff87c0001c 0x0ffffffffc3e0000

def z1251 : W := mkw 0x40413ffe8844ffeb 0x220209fff44227ff 0x40001fff80007fe0 0x720000fffc0003ff

def z1252 : W := mkw 0x5ff7fbff00c99328 0x7affbfdff8064c99 0xffffffff87c3ff1c 0xeffffffffc3e1ff8

def z1253 : W := mkw 0x7ff7fbff22028524 0x7bffbfdff9101429 0xffffffff8223c7ea 0xfffffffffc111e3f

def z1254 : W := mkw 0x54f7fbff00000000 0x7aa7bfdff8000000 0xdc3fffff80000000 0x0ee1fffffc000000

def z1255 : W := mkw 0x0b50a97523401601 0x285a854ba91a00b0 0xdbf8fc7f83c0070c 0x2edfc7e3fc1e0038

def z1256 : W := mkw 0x4ad3fbff00000000 0x6a569fdff8000000 0xdfffffff80000000 0x0efffffffc000000

def z1257 : W := mkw 0x5f51bbff00000000 0x6afa8ddff8000000 0xdff8ffff80000000 0x0effc7fffc000000

def z1258 : W := mkw 0x40b7e09f00000000 0x5a05bf04f8000000 0xd83ffc0f80000000 0x0ec1ffe07c000000

def z1259 : W := mkw 0x5ff7fbff00401601 0x7affbfdff80200b0 0xdfffffff80000700 0x2efffffffc000038

def z1260 : W := mkw 0xc04925bcdc74fbea 0x0602492de6e3a7df 0x600003fc7c3c7ff3 0x7300001fe3e1e3ff

def z1261 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x9dffff8f80000000 0x04effffc7c000000

def z1262 : W := mkw 0x94081600dc3468c2 0x04a040b006e1a346 0x240003807c3c78f3 0x5120001c03e1e3c7

def z1263 : W := mkw 0x1f749b6300401200 0x78fba4db18020090 0x7ff81ff387c07f1c 0x6bffc0ff9c3e03f8

def z1264 : W := mkw 0xb5bec00055bb0000 0x95adf60002add800 0xbdffe0007dff8017 0x8defff0003effc00

def z1265 : W := mkw 0x7ff7fbff22020404 0x7bffbfdff9101020 0xdfffffff80000000 0x0efffffffc000000

def z1266 : W := mkw 0x1f359acb00000000 0x78f9acd658000000 0x1c3f1f8380000000 0x00e1f8fc1c000000

def z1267 : W := mkw 0x5ff7fbff00409320 0x7affbfdff8020499 0xffffffff87e3fffe 0xfffffffffc3f1fff

def z1268 : W := mkw 0x404137bc0844fb68 0x020209bde04227db 0x40001ffc00007fe0 0x720000ffe00003ff

def z1269 : W := mkw 0x3f509f606f427601 0x21fa84fb037a13b0 0x7fc0fff07fc3ff1c 0xebfe07ff83fe1ff8

def z1270 : W := mkw 0x5ff7fbff22000000 0x7affbfdff9100000 0xfffffffffa000008 0x0fffffffffd00000

def z1271 : W := mkw 0x5ff7f3be00cd9b68 0x12ffbf9df0066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1272 : W := mkw 0x9f651bea45543a43 0x24fb28df522aa1d2 0xdfff1fff85dc3815 0x0efff8fffc2ee1c0

def z1273 : W := mkw 0x5ff7fbff00449b68 0x7affbfdff80224db 0xffffffff843c7ff3 0x7ffffffffc21e3ff

def z1274 : W := mkw 0x1424000000000000 0x00a1200000000000 0xdc3f1c0f80000000 0x0ee1f8e07c000000

def z1275 : W := mkw 0x7ff7fbff238b8524 0xfbffbfdff91c5c29 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1276 : W := mkw 0xa0bfe09f90bf89e6 0x9d05ff04fc85fc4f 0x803fe00f803f80e3 0x9401ff007c01fc07

def z1277 : W := mkw 0x4bf7e9ff00000000 0x7a5fbf4ff8000000 0xdbfffc7f80000000 0x0edfffe3fc000000

def z1278 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xd83fffff80000000 0x06c1fffffc000000

def z1279 : W := mkw 0x1f651bea00441a40 0x20fb28df500220d2 0xffff1fff87fc7fff 0x7ffff8fffc3fe3ff

def z1280 : W := mkw 0xdff7fbff44102002 0x7effbfdffa208100 0xdfffffff80000000 0x0efffffffc000000

def z1281 : W := mkw 0x14253adf00000000 0x08a129d6f8000000 0xdc3f1fff80000000 0x0ee1f8fffc000000

def z1282 : W := mkw 0x5ff6e97500000000 0x7affb74ba8000000 0xdffffc7f80000000 0x0effffe3fc000000

def z1283 : W := mkw 0x20080400fe22e5a4 0x0100402007f1172d 0x200000007e23fffa 0xf100000003f11fff

def z1284 : W := mkw 0x3f080400ff22c5a4 0x01f8402007f9162d 0x3fc000007fe3c7fe 0xf9fe000003ff1e3f

def z1285 : W := mkw 0x1f34ba5700000000 0x78f9a5d2b8000000 0x58381c7f80000000 0x02c1c0e3fc000000

def z1286 : W := mkw 0x5f75bbff00000000 0x7afbaddff8000000 0xdc3f1fff80000000 0x0ee1f8fffc000000

def z1287 : W := mkw 0x7ff7fbff238b0000 0xfbffbfdff91c5800 0xffffffff87ff801f 0x8ffffffffc3ffc00

def z1288 : W := mkw 0x0008040098eddbe8 0x0000402004c76edf 0x200000007fffffff 0xf100000003ffffff

def z1289 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0x00000000783c00e3 0x1000000003c1e007

def z1290 : W := mkw 0xa0080400ffbb4080 0x8500402007fdda04 0x200000007fffc0ff 0xd100000003fffe07

def z1291 : W := mkw 0x1f50bb7545403201 0x28fa85dbaa2a0190 0xdff8ffff85c03814 0x0effc7fffc2e01c0

def z1292 : W := mkw 0x9f641f626f507603 0x24fb20fb137a83b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1293 : W := mkw 0x9f641f606f507601 0x24fb20fb037a83b0 0x7fc71ff07fdc7f1d 0x6bfe38ff83fee3f8

def z1294 : W := mkw 0xbfbec000f7bb0080 0x95fdf60007bdd804 0xbfffe00fffff80ff 0x9dffff007ffffc07

def z1295 : W := mkw 0x5fb7f29f00000000 0x5afdbf94f8000000 0xdfffff8f80000000 0x0efffffc7c000000

def z1296 : W := mkw 0xdff7fbff45990000 0xfeffbfdffa2cc800 0xffffffff87ff801f 0x8ffffffffc3ffc00

def z1297 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff82004708 0x6ffffffffc100238

def z1298 : W := mkw 0x1f001e406f006400 0x00f800f203780320 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1299 : W := mkw 0x1f4005206f407601 0x00fa0029037a03b0 0x7fc003f07fc07f1c 0x6bfe001f83fe03f8

def z1300 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0x9dffe0007dff8017 0x84efff0003effc00

def z1301 : W := mkw 0x9fb6da4345990000 0xfcfdb6d21a2cc800 0x1dff1c0385dc0015 0x00eff8e01c2ee000

def z1302 : W := mkw 0x6ad3e9fd22cf9f6c 0x0b569f4fe9167cfb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1303 : W := mkw 0x4a51a9fd00000000 0x0a528d4fe8000000 0xda38ffff80000000 0x0ed1c7fffc000000

def z1304 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0xd8381c0f80000000 0x0ec1c0e07c000000

def z1305 : W := mkw 0x5f75bbff00449b68 0x7afbaddff80224db 0x58381fff80007fe0 0x72c1c0fffc0003ff

def z1306 : W := mkw 0x40cb65bc98eddbe8 0x02065b2de4c76edf 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z1307 : W := mkw 0xc0cb65bcdc3468c2 0x06065b2de6e1a346 0xe7c7e3fc7c3c78f3 0x5f3e3f1fe3e1e3c7

def z1308 : W := mkw 0xdff7fbff00140842 0x7effbfdff800a042 0xdfffffff801c0001 0x0efffffffc00e000

def z1309 : W := mkw 0x1ff6fb7500000000 0x38ffb7dba8000000 0xdfffffff80000000 0x0efffffffc000000

def z1310 : W := mkw 0x1425329e00008120 0x00a12994f0000409 0xfe3fffff8223c7ea 0xfff1fffffc111e3f

def z1311 : W := mkw 0x952d168add3468c2 0x94a968b456e9a346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1312 : W := mkw 0x5ff7fbff23c99729 0x7affbfdff91e4cb9 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1313 : W := mkw 0x5ff7fbff00890000 0x7affbfdff8044800 0xdfffffff85dc0015 0x0efffffffc2ee000

def z1314 : W := mkw 0x0040052008405200 0x0002002900420290 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1315 : W := mkw 0x80080400dcbde9ea 0x0400402006e5ef4f 0x200000007c3ff8f3 0xd100000003e1ffc7

def z1316 : W := mkw 0x5ff7e9fd00cd9b68 0x1affbf4fe8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1317 : W := mkw 0x14091688dc2468c0 0x00a048b446e12346 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1318 : W := mkw 0x0082400067890000 0x00041200033c4800 0xa7c7e0007fff801f 0x8d3e3f0003fffc00

def z1319 : W := mkw 0x0a10a85522000400 0x08508542a9100020 0xda38fc7f82000708 0x2ed1c7e3fc100038

def z1320 : W := mkw 0x20080400ba26cde4 0x0100402005d1366f 0x200000007e3ffffb 0xf100000003f1ffff

def z1321 : W := mkw 0x54e773be00c99328 0x02a73b9df0064c99 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1322 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0x00000000782380e2 0x9000000003c11c07

def z1323 : W := mkw 0x144017206f407601 0x00a200b9037a03b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1324 : W := mkw 0x3fb7d28a238b0000 0x91fdbe94511c5800 0xdfffff8f83c3800c 0x8efffffc7c1e1c00

def z1325 : W := mkw 0x80080400dc747ac2 0x0400402006e3a3d6 0x200000007ffc7fff 0x7100000003ffe3ff

def z1326 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0x040703807c1c3811 0x0020381c03e0e1c0

def z1327 : W := mkw 0xbfbec84077bb0401 0xb5fdf64203bdd820 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1328 : W := mkw 0x4af7e9ff00cd9b68 0x5a57bf4ff8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1329 : W := mkw 0x5ff7dbeb00000000 0x7affbedf58000000 0xddff1f8f80000000 0x0eeff8fc7c000000

def z1330 : W := mkw 0x1f401f636f407601 0x68fa00fb1b7a03b0 0x7fc01ff3ffc07f1c 0x6bfe00ff9ffe03f8

def z1331 : W := mkw 0x4051bbff00000000 0x6a028ddff8000000 0xc038ffff80000000 0x0601c7fffc000000

def z1332 : W := mkw 0x608b609c90af89ec 0x03045b04e4857c4f 0x8007e00c003f80e3 0x94003f006001fc07

def z1333 : W := mkw 0x15a7528a00000000 0x10ad3a9450000000 0xddff1f8f80000000 0x0eeff8fc7c000000

def z1334 : W := mkw 0x7ff7fbff23cb9328 0xfbffbfdff91e5c99 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1335 : W := mkw 0xbfbec84177bb0404 0x9dfdf6420bbdd820 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1336 : W := mkw 0x1425128a00cd9b68 0x00a1289450066cdb 0xfc3f1f8f87ffffff 0xffe1f8fc7c3fffff

def z1337 : W := mkw 0x0a10a85500000000 0x08508542a8000000 0xfa38fc7f8223800a 0x8fd1c7e3fc111c00

def z1338 : W := mkw 0x146513aa00000000 0x00a3289d50000000 0xdfff1fff80000000 0x0efff8fffc000000

def z1339 : W := mkw 0x0a92e85500890000 0x08549742a8044800 0xfffffc7f87ff801f 0x8fffffe3fc3ffc00

def z1340 : W := mkw 0x1ff6db6300000000 0x78ffb6db18000000 0xdffffff380000000 0x0effffff9c000000

def z1341 : W := mkw 0x80080400fe346cc2 0x0400402007f1a366 0x200000007e3c7ffb 0x7100000003f1e3ff

def z1342 : W := mkw 0x5ff7fbff00c91208 0x7affbfdff8064890 0xdfffffff81c00004 0x0efffffffc0e0000

def z1343 : W := mkw 0x1f359acb00040840 0x78f9acd658002042 0xfc3f1f8f843c78f3 0x5fe1f8fc7c21e3c7

def z1344 : W := mkw 0x5fb7dacb00000000 0x7afdbed658000000 0x183f1c0380000000 0x00c1f8e01c000000

def z1345 : W := mkw 0x1f749b6345403201 0x78fba4db1a2a0190 0x1df81f8385c03814 0x00efc0fc1c2e01c0

def z1346 : W := mkw 0x1f401f62ef407683 0x20fa00fb177a03b4 0x7fc01ff3ffc07f1c 0x6bfe00ff9ffe03f8

def z1347 : W := mkw 0x1f251aca00000000 0x20f928d650000000 0xdc3f1f8f80000000 0x0ee1f8fc7c000000

def z1348 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0xffffffff84007810 0x4ffffffffc2003c0

def z1349 : W := mkw 0x3f509f616f427605 0x29fa84fb0b7a13b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1350 : W := mkw 0x1425128a00000000 0x00a1289450000000 0xfc3f1f8f84007810 0x4fe1f8fc7c2003c0

def z1351 : W := mkw 0x80080400dc304080 0x0400402006e18204 0x200000007c3c40f3 0x5100000003e1e207

def z1352 : W := mkw 0x004005202a405600 0x00020029015202b0 0x67c003f07fc07f1c 0x6b3e001f83fe03f8

def z1353 : W := mkw 0x20080400ba62f7a5 0x0100402005d317bd 0x200000007a23ffea 0xf100000003d11fff

def z1354 : W := mkw 0xbfbec84077bb0400 0x95fdf64203bdd820 0xbfffe0707fff871f 0xadffff0383fffc38

def z1355 : W := mkw 0x8009168adc3468c2 0x040048b456e1a346 0x200003807c3c78f3 0x5100001c03e1e3c7

def z1356 : W := mkw 0x1f400d606f405600 0x00fa006b037a02b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1357 : W := mkw 0xbf3c9e43ff326486 0x9df9e4f21ff99324 0x18381c03f8000000 0x00c1c0e01fc00000

def z1358 : W := mkw 0x1f641f606f407601 0x20fb20fb037a03b0 0xffff1ff07fc07f1c 0x6ffff8ff83fe03f8

def z1359 : W := mkw 0x80080400dc747ec3 0x0400402006e3a3f6 0x200000007c3c7ff3 0x7100000003e1e3ff

def z1360 : W := mkw 0xe0cb65bcfeffffee 0x07065b2de7f7ffff 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z1361 : W := mkw 0x55e773be00cd9b68 0x72af3b9df0066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1362 : W := mkw 0xbfbec001f7bb0084 0x9dfdf6000fbdd804 0xbfffe003ffff801f 0x8dffff001ffffc00

def z1363 : W := mkw 0x00413fff8844ffe7 0x280209fffc4227ff 0x40001fff80007fe0 0x720000fffc0003ff

def z1364 : W := mkw 0x4a51bbff00449b68 0x6a528ddff80224db 0xfa38ffff8223ffea 0xffd1c7fffc111fff

def z1365 : W := mkw 0x0001128a00000000 0x0000089450000000 0xd8381f8f80000000 0x0ec1c0fc7c000000

def z1366 : W := mkw 0xb42d168afe36ede6 0x05a168b457f1b76f 0x240703807e3ffffb 0xf120381c03f1ffff

def z1367 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0xffc01ffc7fe07ffe 0x7ffe00ffe3ff03ff

def z1368 : W := mkw 0x20080400ff627685 0x0100402007fb13b4 0x200000007fc07f1c 0x6100000003fe03f8

def z1369 : W := mkw 0x1425128a00000000 0x00a1289450000000 0x58381f8f80000000 0x02c1c0fc7c000000

def z1370 : W := mkw 0x942c1602dc306082 0x04a160b016e18304 0x0000000078000000 0x0000000003c00000

def z1371 : W := mkw 0xbfb6c000679b0000 0x95fdb600033cd800 0x3fc7e0007fdf801d 0x89fe3f0003fefc00

def z1372 : W := mkw 0x5ff7fbff23000000 0x7affbfdff9180000 0xdfffffff83c0000c 0x0efffffffc1e0000

def z1373 : W := mkw 0x1f349a4367000000 0x78f9a4d21b380000 0x18381c03f8000000 0x00c1c0e01fc00000

def z1374 : W := mkw 0x5fb7fadf00000000 0x7afdbfd6f8000000 0x9ffffc0f80000000 0x0cffffe07c000000

def z1375 : W := mkw 0x54f7f3bf00cd9b68 0x5aa7bf9df8066cdb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1376 : W := mkw 0x2b480d60bb62d7a5 0x215a406b05db16bd 0x23c000707be3c7ee 0xf11e000383df1e3f

def z1377 : W := mkw 0xbfbed20277bb2002 0x95fdf69013bdd900 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1378 : W := mkw 0xa0080400fe32e5a6 0x0500402007f1972d 0x200000007a23c7ea 0xf100000003d11e3f

def z1379 : W := mkw 0x20090488ba26cde4 0x0100482445d1366f 0xe407038c7e3ffffb 0xff20381c63f1ffff

def z1380 : W := mkw 0x1f401f606f407601 0x20fa00fb037a03b0 0xffc0fff07fe3ff1e 0xeffe07ff83ff1ff8

def z1381 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0x00000000780047e0 0x7000000003c0023f

def z1382 : W := mkw 0x15401f606f407601 0x20aa00fb037a03b0 0x65c01ff07fc07f1c 0x632e00ff83fe03f8

def z1383 : W := mkw 0x5fe77bfe00000000 0x22ff3bdff0000000 0xdfffffff80000000 0x0efffffffc000000

def z1384 : W := mkw 0x0000201400000000 0x00000100a0000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z1385 : W := mkw 0x5ff7fbff01401201 0x7affbfdff80a0090 0xdfffffff81c00004 0x0efffffffc0e0000

def z1386 : W := mkw 0x5f35badf00000000 0x7af9add6f8000000 0x18381c0f80000000 0x00c1c0e07c000000

def z1387 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xfe3fff8ffe3ff8fb 0xdff1fffc7ff1ffc7

def z1388 : W := mkw 0x14401f604c407601 0x20a200fb026203b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1389 : W := mkw 0x942d168adc3468c2 0x04a168b456e1a346 0xffff1f8ffffc78ff 0x5ffff8fc7fffe3c7

def z1390 : W := mkw 0x54a7729e00000000 0x02a53b94f0000000 0xdc3fff8f80000000 0x0ee1fffc7c000000

def z1391 : W := mkw 0x5fb7e8df00000000 0x5afdbf46f8000000 0xdffffc7f80000000 0x0effffe3fc000000

def z1392 : W := mkw 0xa0080400dcbf68c2 0x8500402006e5fb46 0x200000007c3ff8f3 0xd100000003e1ffc7

def z1393 : W := mkw 0x5ef7fbff00000000 0x0af7bfdff8000000 0xdfffffff80000000 0x0efffffffc000000

def z1394 : W := mkw 0x5ff7fbff00898120 0x7affbfdff8044c09 0xffffffff87ffc7ff 0xfffffffffc3ffe3f

def z1395 : W := mkw 0x5ff7fbff23000401 0x7affbfdff9180020 0xdfffffff80000000 0x0efffffffc000000

def z1396 : W := mkw 0x1e35928a00000000 0x00f1ac9450000000 0xde3fff8f80000000 0x0ef1fffc7c000000

def z1397 : W := mkw 0x20080400ba66dfec 0x0100402005d336ff 0x200000007a23ffea 0xf100000003d11fff

def z1398 : W := mkw 0x54653bff00000000 0x6aa329dff8000000 0x58381fff80000000 0x02c1c0fffc000000

def z1399 : W := mkw 0x0a10ba5700000000 0x685085d2b8000000 0xda38fc7f80000000 0x0ed1c7e3fc000000

def z1400 : W := mkw 0xdff7fbff459d2842 0xfeffbfdffa2ce942 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z1401 : W := mkw 0x80080400fffdffeb 0x0400402007ffefff 0x200000007fffffff 0xf100000003ffffff

def z1402 : W := mkw 0x0010a85500000000 0x08008542a8000000 0xc038fc7f80000000 0x0601c7e3fc000000

def z1403 : W := mkw 0x5f74bb7700000000 0x7afba5dbb8000000 0x18381c7380000000 0x00c1c0e39c000000

def z1404 : W := mkw 0x1f401f61ef407685 0x28fa00fb0f7a03b4 0x7fc01ff3ffc07f1c 0x6bfe00ff9ffe03f8

def z1405 : W := mkw 0x1e35badf00048960 0x08f1add6f800244b 0xfe3fffff863ffffb 0xfff1fffffc31ffff

def z1406 : W := mkw 0x9fa6400067990000 0x94fd3200033cc800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z1407 : W := mkw 0x5ff7fbff008d0840 0x7affbfdff8046842 0xffffffff87fff8ff 0xdffffffffc3fffc7

def z1408 : W := mkw 0xd4e773be44dd3a4a 0x06a73b9df226e9d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z1409 : W := mkw 0xbfbec00077bb0000 0x95fdf60003bdd800 0xffffe3807ffff81f 0xcfffff1c03ffffc0

def z1410 : W := mkw 0x5f653bff00000000 0x6afb29dff8000000 0xdfff1fff80000000 0x0efff8fffc000000

def z1411 : W := mkw 0x9425128a44142842 0x04a128945220a142 0xfc3f1f8f843c78f3 0x5fe1f8fc7c21e3c7

def z1412 : W := mkw 0x1f50bb7500409320 0x28fa85dba8020499 0xfff8ffff87e3fffe 0xffffc7fffc3f1fff

def z1413 : W := mkw 0xaabec00032bb0000 0x9555f6000195d800 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1414 : W := mkw 0x802d048a983448c2 0x0401682454c1a246 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1415 : W := mkw 0x1fb6da4300000000 0x78fdb6d218000000 0x1dff1c0380000000 0x00eff8e01c000000

def z1416 : W := mkw 0x7ff7fbff23020000 0xfbffbfdff9181000 0xdfffffff80000000 0x0efffffffc000000

def z1417 : W := mkw 0x1f34ba5700000000 0x78f9a5d2b8000000 0x9838fc0f80000000 0x04c1c7e07c000000

def z1418 : W := mkw 0x5ff7fbff00c99328 0x7affbfdff8064c99 0xffffffff83e3c7ee 0xfffffffffc1f1e3f

def z1419 : W := mkw 0xa08b4488ffbf68c2 0x85045a2447fdfb46 0xe7c7e38c7ffff8ff 0xdf3e3f1c63ffffc7

def z1420 : W := mkw 0x5ff7fbff00c99328 0x7affbfdff8064c99 0xffffffff87ff871f 0xaffffffffc3ffc38

def z1421 : W := mkw 0x5fe75bea00000000 0x72ff3adf50000000 0xdfff1fff80000000 0x0efff8fffc000000

def z1422 : W := mkw 0x80080400dcfd7aca 0x0400402006e7ebd6 0x200000007dfc78f7 0x5100000003efe3c7

def z1423 : W := mkw 0x0b400d602b405601 0x205a006b015a02b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1424 : W := mkw 0x5ff7fbff23401601 0x7affbfdff91a00b0 0xffffffff87c07f1c 0x6ffffffffc3e03f8

def z1425 : W := mkw 0xc0af609c10bd8968 0x06057b04e085ec4b 0x803fe00c003f80e3 0x9401ff006001fc07

def z1426 : W := mkw 0x5ff7fbff45cdbb69 0x7affbfdffa2e6ddb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1427 : W := mkw 0xbf3c800077320000 0x05f9e40003b99000 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1428 : W := mkw 0x5ff7fbff00cd1a48 0x7affbfdff80668d2 0xffffffff87ffb81f 0x8ffffffffc3ffdc0

def z1429 : W := mkw 0x35481720ff62f7a5 0x21aa40b907fb17bd 0x25c003807fe3fffe 0xf12e001c03ff1fff

def z1430 : W := mkw 0x1f349a4300000000 0x78f9a4d218000000 0x5c381f8380000000 0x0ae1c0fc1c000000

def z1431 : W := mkw 0x5ff7fbff00008120 0x7affbfdff8000409 0xdfffffff800047e0 0x7efffffffc00023f

def z1432 : W := mkw 0x1424120200000000 0x00a1209010000000 0x9c3f1c0380000000 0x0ce1f8e01c000000

def z1433 : W := mkw 0xe0cb65bcfffffbea 0x87065b2de7ffffdf 0xe7c7e3fc7fffffff 0xff3e3f1fe3ffffff

def z1434 : W := mkw 0xbfbed20077bb2001 0xb5fdf69003bdd900 0xbfffe0007fff801f 0x8dffff0003fffc00

def z1435 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0xa200e0007a23c7ea 0xfd10070003d11e3f

def z1436 : W := mkw 0x5ff7fbff45cd3a49 0x7affbfdffa2e69d2 0xdfffffff85dc3815 0x0efffffffc2ee1c0

def z1437 : W := mkw 0x0a10884100000000 0x0850844208000000 0x5a381c7380000000 0x0ad1c0e39c000000

def z1438 : W := mkw 0x1425329e00000000 0x00a12994f0000000 0xde3fffff80000000 0x0ef1fffffc000000

def z1439 : W := mkw 0x1fb6e85500898120 0x18fdb742a8044c09 0xfffffc7f87ffc7ff 0xffffffe3fc3ffe3f

def z1440 : W := mkw 0x55f7fbff00000000 0x7aafbfdff8000000 0xc5ffffff80000000 0x062ffffffc000000

def z1441 : W := mkw 0x004121bc00449b60 0x0002090de00224db 0xe7c7e3fc07ffffff 0xff3e3f1fe03fffff

def z1442 : W := mkw 0x20080400ba22c5a4 0x0100402005d1162d 0x000000007a038708 0xa000000003d01c38

def z1443 : W := mkw 0x0a00084000000000 0x0050004200000000 0xda381c7f80000000 0x0ed1c0e3fc000000

def z1444 : W := mkw 0xa0080400fe3668c2 0x0500402007f1b346 0x200000007e3ff8fb 0xd100000003f1ffc7

def z1445 : W := mkw 0xdff7fbff44142842 0x7effbfdffa20a142 0xffffffff843c78f3 0x5ffffffffc21e3c7

def z1446 : W := mkw 0x5ff6db6300000000 0x7affb6db18000000 0x19f81c0380000000 0x00cfc0e01c000000

def z1447 : W := mkw 0x1f241a4200000000 0x20f920d210000000 0x18381c0380000000 0x00c1c0e01c000000

def z1448 : W := mkw 0x00080400982468c2 0x0000402004c12346 0x20000000782078e2 0x5100000003c103c7

def z1449 : W := mkw 0x5ff7fbff00040840 0x7affbfdff8002042 0xdfffffff800078e0 0x5efffffffc0003c7

def z1450 : W := mkw 0x2018ac559822c5a4 0x0900c562acc1162d 0xf838fc7ff823c7e2 0xffc1c7e3ffc11e3f

def z1451 : W := mkw 0xdff7fbff45100000 0xfeffbfdffa288000 0xdfffffff80000000 0x0efffffffc000000

def z1452 : W := mkw 0xdff7fbff44ddbb6a 0x7effbfdffa26eddb 0xffffffff87ffffff 0xfffffffffc3fffff

def z1453 : W := mkw 0x0b401f602b407601 0x205a00fb015a03b0 0x7bc01ff07bc07f0c 0x6bde00ff83de03f8

def z1454 : W := mkw 0x0a11a8dd00000000 0x08508d46e8000000 0xde3fffff80000000 0x0ef1fffffc000000

def z1455 : W := mkw 0x2a188c41ba22c5a4 0x0950c4620dd1162d 0x200000007a23c7ea 0xf100000003d11e3f

def z1456 : W := mkw 0x54e753aa00cd1a48 0x02a73a9d500668d2 0xddff1f8f85dc3815 0x0eeff8fc7c2ee1c0

def z1457 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff87dfbf1d 0xaefffffffc3efdf8

def z1458 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0xa40700007c3c78f3 0x5d20380003e1e3c7

def z1459 : W := mkw 0x5ff7fbff00cd9b68 0x7affbfdff8066cdb 0xdfffffff83c3ffec 0xfefffffffc1e1fff

def z1460 : W := mkw 0x80080400ff3468c2 0x0400402007f9a346 0x200000007ffc78ff 0x5100000003ffe3c7

def z1461 : W := mkw 0x94080400dc3468c2 0x04a0402006e1a346 0x3c0000007c3c78f3 0x59e0000003e1e3c7

def z1462 : W := mkw 0x3f92c000678b0000 0x91fc9600033c5800 0xbfc7e0007fff801f 0x8dfe3f0003fffc00

def z1463 : W := mkw 0x4bd3e9fd00000000 0x7a5e9f4fe8000000 0xdfffffff80000000 0x0efffffffc000000

def z1464 : W := mkw 0x2a188c40ba224480 0x0150c46205d11224 0xfa38fc7ffa23c7ea 0xffd1c7e3ffd11e3f

def z1465 : W := mkw 0xa0080400ff324484 0x8500402007f99224 0x0000000078000000 0x0000000003c00000

def z1466 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0xfe3ffc7ffe3fc7fb 0xfff1ffe3fff1fe3f

def z1467 : W := mkw 0x1f34884100000000 0x18f9a44208000000 0x18381c0380000000 0x00c1c0e01c000000

def z1468 : W := mkw 0x1f651bea23401601 0x20fb28df511a00b0 0xdfff1fff83c0070c 0x2efff8fffc1e0038

def z1469 : W := mkw 0x80080400dd747ac3 0x0400402006eba3d6 0x200000007dfc78f7 0x5100000003efe3c7

def z1470 : W := mkw 0xdff7fbff44100000 0x7effbfdffa208000 0xdfffffff841c0011 0x0efffffffc20e000

def z1471 : W := mkw 0x146513aa00401200 0x00a3289d50020090 0xffff1fff87c07f1c 0x6ffff8fffc3e03f8

def z1472 : W := mkw 0x5ff7fbff00000000 0x7affbfdff8000000 0x5dff1fff80000000 0x02eff8fffc000000

def z1473 : W := mkw 0xa0080400ffbb6082 0x8500402007fddb04 0x200000007fff801f 0x8100000003fffc00

def z1474 : W := mkw 0x5fb7fadf00000000 0x7afdbfd6f8000000 0xda3ffc7f80000000 0x0ed1ffe3fc000000

def z1475 : W := mkw 0x4a93e8dd008d8968 0x0a549f46e8046c4b 0xda3ffc7f803f80e3 0x9ed1ffe3fc01fc07

def z1476 : W := mkw 0x5ff7d3aa00000000 0x72ffbe9d50000000 0xdfffff8f80000000 0x0efffffc7c000000

def z1477 : W := mkw 0x54e77bff00000000 0x6aa73bdff8000000 0xdfffffff80000000 0x0efffffffc000000

def z1478 : W := mkw 0x00080400ff607681 0x0000402007fb03b4 0x200000007fe07ffe 0x7100000003ff03ff

def z1479 : W := mkw 0x5ff6fb7700000000 0x7affb7dbb8000000 0x9ffffc7380000000 0x0cffffe39c000000

def z1480 : W := mkw 0xa0080400dc36e9e6 0x0500402006e1b74f 0x200000007c3ff8f3 0xd100000003e1ffc7

def z1481 : W := mkw 0x1e401f606e407600 0x00f200fb037203b0 0x7fc01ff07fc07f1c 0x6bfe00ff83fe03f8

def z1482 : W := mkw 0x55e77bff00000000 0x7aaf3bdff8000000 0xddff1fff80000000 0x0eeff8fffc000000

def z1483 : W := mkw 0x80080400ff346cc3 0x0400402007f9a366 0x200000007c3c78f3 0x5100000003e1e3c7

def z1484 : W := mkw 0x20082414ba22c5a4 0x01004120a5d1162d 0xa000e00c7a23c7ea 0xf500070063d11e3f

def z1485 : W := mkw 0x2a18ac55ba22c5a4 0x0950c562add1162d 0x0200e0707a038708 0xa010070383d01c38

def z1486 : W := mkw 0x0a10a85500008120 0x08508542a8000409 0xda38fc7f800047e0 0x7ed1c7e3fc00023f

def z1487 : W := mkw 0x54653bff00449b68 0x6aa329dff80224db 0xfc3f1fff843c7ff3 0x7fe1f8fffc21e3ff

def z1488 : W := mkw 0x80080400dc3468c2 0x0400402006e1a346 0x640003807c3c78f3 0x5b20001c03e1e3c7

def z1489 : W := mkw 0x0a35a8df00000000 0x0851ad46f8000000 0xda3ffc7f80000000 0x0ed1ffe3fc000000

def z1490 : W := mkw 0x6ad3e9fd22cb972c 0x0b569f4fe9165cb9 0xdfffffff83c3870c 0xaefffffffc1e1c38

def z1491 : W := mkw 0x5ff7fbff00008524 0x7affbfdff8000429 0xdfffffff80000700 0x2efffffffc000038

def z1492 : W := mkw 0x942c1600dc306080 0x04a160b006e18304 0xfc3f1f8ffc3c78f3 0x5fe1f8fc7fe1e3c7

def z1493 : W := mkw 0x7ff7fbff22020000 0x7bffbfdff9101000 0xdfffffff82038008 0x8efffffffc101c00

def z1494 : W := mkw 0x55e753aa00000000 0x72af3a9d50000000 0x1dff1f8380000000 0x00eff8fc1c000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z8,z2,z3,z5,z6])],[(0,[z1,z2,z3,z9,z4,z5,z6]),(0,[z10,z1,z2,z3,z11,z5,z6]),(0,[z1,z2,z3,z4,z5,z12,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z13,z5,z6]),(0,[z14,z1,z2,z3,z15,z5,z6])],[(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z7,z17,z1,z2,z3,z5,z6]),(0,[z1,z18,z3,z4,z19,z5,z6]),(0,[z7,z1,z2,z18,z3,z5,z6]),(0,[z1,z20,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z22,z5,z6]),(0,[z1,z23,z2,z3,z4,z5,z6]),(0,[z1,z24,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z25,z1,z2,z3,z26,z5,z6]),(0,[z1,z2,z27,z3,z4,z5,z6]),(0,[z1,z28,z29,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z30]),(0,[z31,z1,z2,z3,z4,z5,z6])],[(0,[z1,z32,z2,z3,z4,z5,z6]),(1,[z17,z2,z33,z4,z5,z6]),(0,[z34,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z35,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z36,z6]),(1,[z1,z8,z3,z4,z5,z37])],[(0,[z25,z1,z2,z3,z15,z5,z6]),(1,[z1,z2,z3,z38,z5,z6]),(0,[z1,z2,z3,z39,z21,z5,z6]),(0,[z1,z40,z2,z3,z4,z5,z41])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z43,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z44,z6]),(0,[z1,z2,z3,z5,z45,z6,z41])],[(0,[z1,z2,z3,z4,z5,z6,z46]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z1,z8,z2,z3,z15,z5,z6]),(1,[z48,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z49,z5,z6]),(0,[z1,z50,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z51,z5,z6])]],
   [[(0,[z52,z1,z3,z4,z53,z5,z6]),(0,[z54,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z55,z3,z56,z4,z5]),(0,[z52,z1,z2,z57,z3,z5,z6]),(0,[z10,z1,z2,z3,z58,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z59])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z60,z5,z6]),(0,[z7,z1,z2,z3,z5,z61,z6]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z63,z3,z4,z5,z64])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z67,z3,z5,z6]),(0,[z52,z1,z2,z3,z53,z5,z6]),(0,[z1,z2,z3,z21,z15,z5,z6]),(0,[z1,z2,z63,z3,z4,z5,z45])],[(0,[z25,z1,z20,z2,z3,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z52,z1,z29,z2,z3,z5,z6]),(0,[z1,z2,z67,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z61,z6]),(0,[z69,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z70,z3,z21,z5,z6]),(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z72,z4,z5,z6])],[(0,[z73,z52,z1,z2,z3,z5,z6]),(0,[z74,z1,z2,z3,z21,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z77,z5,z6]),(1,[z78,z2,z3,z4,z5,z79]),(1,[z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z80,z19,z5,z6]),(0,[z81,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z82,z3,z4,z5,z6])],[(0,[z17,z10,z1,z2,z3,z5,z6]),(1,[z83,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z84,z5,z6]),(0,[z1,z2,z3,z85,z4,z5,z6])],[(0,[z10,z1,z2,z86,z3,z5,z6]),(0,[z1,z2,z3,z4,z87,z5,z6]),(0,[z7,z74,z1,z2,z3,z5,z6]),(0,[z25,z88,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z3,z89,z5,z6]),(1,[z90,z1,z3,z4,z61,z6]),(0,[z91,z10,z1,z2,z4,z5,z6]),(0,[z92,z10,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z20,z2,z3,z15,z5,z6]),(0,[z1,z2,z93,z3,z4,z5,z6]),(0,[z1,z94,z2,z3,z4,z5,z6])],[(0,[z95,z1,z2,z3,z4,z5,z6]),(1,[z96,z2,z57,z3,z5,z6]),(0,[z1,z2,z3,z4,z97,z5,z6]),(0,[z7,z10,z1,z2,z3,z5,z6]),(1,[z1,z2,z98,z3,z4,z5]),(1,[z1,z2,z63,z4,z5,z99])],[(0,[z1,z2,z100,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z101,z5,z6]),(0,[z1,z2,z102,z4,z21,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z64]),(0,[z1,z2,z3,z103,z104,z5,z6]),(0,[z105,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z106,z6])],[(0,[z69,z1,z20,z2,z3,z5,z6]),(0,[z1,z20,z2,z70,z3,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z109,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z110,z5,z6]),(0,[z1,z2,z3,z15,z5,z45,z6]),(0,[z111,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z112,z6]),(0,[z1,z2,z70,z3,z4,z11,z5])],[(0,[z1,z2,z3,z4,z113,z5,z6]),(0,[z78,z114,z2,z3,z4,z5,z6]),(0,[z7,z114,z1,z2,z3,z5,z6]),(0,[z1,z2,z115,z3,z4,z5,z6]),(1,[z52,z1,z20,z3,z5,z6]),(0,[z1,z2,z3,z15,z19,z5,z6]),(0,[z1,z2,z3,z4,z116,z5,z6])],[(0,[z1,z2,z117,z3,z4,z5,z6]),(0,[z1,z2,z118,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z119,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z120]),(0,[z10,z1,z2,z4,z21,z5,z6]),(0,[z1,z2,z3,z4,z103,z5,z6]),(1,[z1,z121,z2,z3,z5,z6])],[(0,[z25,z10,z1,z2,z3,z5,z6]),(0,[z122,z1,z2,z3,z21,z5,z6])],[(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z124,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z125]),(1,[z1,z2,z3,z126,z5,z6]),(0,[z52,z1,z2,z2,z3,z5,z6]),(0,[z52,z1,z2,z127,z3,z5,z6]),(0,[z1,z20,z20,z2,z3,z5,z6]),(1,[z128,z1,z3,z4,z5,z6]),(0,[z7,z1,z40,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z129,z5,z6]),(0,[z52,z1,z2,z3,z5,z79,z6]),(0,[z1,z2,z3,z4,z5,z6,z130]),(0,[z1,z2,z3,z4,z5,z6,z131])],[(0,[z1,z2,z3,z132,z4,z5,z6]),(0,[z114,z2,z3,z4,z5,z6,z133]),(0,[z1,z2,z3,z4,z134,z5,z6]),(0,[z1,z135,z2,z3,z4,z5,z6])],[(0,[z136,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z137]),(0,[z1,z138,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z89,z6]),(0,[z139,z1,z29,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z140]),(0,[z141,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z142,z4,z5,z6]),(0,[z74,z1,z2,z3,z15,z5,z6]),(1,[z1,z143,z2,z3,z5,z6]),(0,[z1,z121,z2,z63,z3,z5,z6]),(0,[z1,z2,z70,z3,z4,z5,z6]),(0,[z1,z2,z3,z144,z4,z5,z6])],[(0,[z1,z2,z3,z4,z145,z5,z6]),(0,[z17,z1,z2,z56,z4,z5,z6]),(0,[z25,z7,z1,z2,z3,z5,z6]),(0,[z114,z1,z2,z63,z3,z4,z5]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z71,z10,z1,z2,z3,z5,z6]),(0,[z147,z7,z1,z2,z3,z5,z6]),(1,[z148,z1,z2,z70,z3,z4])],[(0,[z73,z2,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z52,z1,z2,z3,z5,z6,z150]),(0,[z69,z10,z1,z2,z3,z5,z6]),(0,[z10,z1,z151,z2,z3,z5,z6]),(0,[z1,z2,z127,z4,z104,z5,z6]),(0,[z152,z2,z3,z4,z5,z6,z64])],[(0,[z1,z2,z3,z4,z153,z5,z6]),(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z90,z1,z2,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z156,z5,z6]),(0,[z1,z2,z3,z157,z4,z5,z6]),(1,[z1,z2,z3,z158,z5,z6]),(0,[z159,z2,z3,z4,z5,z6,z160])],[(0,[z114,z1,z2,z3,z4,z5,z133]),(0,[z90,z1,z18,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z161]),(0,[z90,z1,z2,z3,z21,z5,z6]),(0,[z10,z1,z2,z3,z162,z5,z6]),(0,[z7,z1,z2,z163,z3,z5,z6])]],
   [[(0,[z164,z2,z3,z4,z165,z5,z6]),(0,[z1,z2,z3,z56,z4,z5,z6]),(0,[z166,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z57,z3,z5,z6,z41]),(0,[z1,z2,z3,z4,z5,z6,z167]),(0,[z122,z1,z2,z18,z4,z5,z6]),(0,[z1,z2,z168,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z169]),(0,[z1,z2,z3,z4,z5,z6,z170])],[(0,[z171,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z172]),(0,[z52,z1,z2,z3,z5,z6,z133]),(0,[z1,z2,z3,z4,z5,z6,z173]),(0,[z1,z2,z3,z4,z5,z174,z6]),(0,[z7,z1,z2,z3,z5,z175,z6]),(0,[z148,z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z176,z5,z6]),(0,[z177,z1,z2,z3,z21,z5,z6]),(0,[z74,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z178,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z79,z6]),(0,[z10,z151,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z179,z6]),(0,[z180,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z181,z3,z4,z5,z6]),(0,[z182,z52,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z11,z5,z6]),(0,[z1,z2,z3,z4,z5,z183,z6]),(0,[z1,z2,z3,z4,z5,z175,z6]),(0,[z69,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z162,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z6,z41])],[(0,[z184,z1,z2,z3,z4,z5,z6]),(0,[z122,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z185]),(0,[z1,z2,z3,z4,z186,z5,z6])],[(0,[z1,z187,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z188,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z189])],[(0,[z190,z1,z2,z3,z4,z5,z6]),(0,[z191,z1,z2,z3,z4,z5,z6]),(0,[z192,z52,z1,z2,z3,z5,z6]),(0,[z1,z20,z2,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z193,z6]),(1,[z1,z40,z2,z3,z5,z41]),(0,[z148,z1,z2,z3,z4,z11,z6])],[(0,[z1,z2,z3,z194,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z79,z6]),(0,[z1,z2,z3,z4,z5,z195,z6]),(0,[z7,z1,z196,z2,z3,z5,z6]),(0,[z1,z40,z2,z3,z4,z5,z6])]],
   [[(0,[z17,z2,z33,z3,z4,z5,z6]),(0,[z1,z2,z197,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z198,z6]),(0,[z10,z1,z2,z3,z5,z45,z6]),(0,[z1,z2,z3,z4,z5,z199,z6]),(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z201,z5,z6])],[(0,[z2,z33,z3,z56,z4,z5,z6]),(0,[z10,z1,z2,z57,z3,z5,z6]),(0,[z1,z2,z3,z126,z58,z5,z6]),(0,[z1,z2,z3,z15,z104,z5,z6])],[(0,[z1,z2,z3,z21,z5,z6,z133]),(0,[z52,z1,z2,z3,z58,z5,z6]),(0,[z202,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z21,z5,z6]),(0,[z1,z203,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z204,z5,z6]),(0,[z205,z1,z2,z3,z4,z5,z6])],[(0,[z96,z164,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z206,z5,z6]),(0,[z1,z2,z3,z4,z207,z5,z6]),(0,[z10,z1,z2,z3,z53,z5,z6]),(0,[z1,z2,z208,z3,z4,z5,z6])],[(0,[z1,z209,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z210,z5,z6]),(0,[z10,z1,z29,z2,z3,z5,z6]),(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z37]),(0,[z212,z1,z2,z127,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z213,z6]),(0,[z1,z2,z3,z4,z5,z6,z214]),(0,[z90,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z215]),(0,[z1,z2,z3,z4,z5,z216,z6])],[(0,[z1,z29,z2,z4,z58,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z37]),(0,[z1,z217,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z15,z5,z6]),(0,[z148,z1,z2,z3,z15,z5,z6])]],
   [[(0,[z177,z1,z2,z3,z15,z5,z6]),(0,[z17,z1,z2,z33,z4,z5,z6]),(0,[z10,z1,z2,z3,z89,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z133]),(0,[z1,z2,z3,z4,z218,z5,z6]),(0,[z1,z2,z219,z3,z4,z5,z6]),(1,[z10,z1,z2,z3,z5,z169]),(0,[z81,z1,z2,z3,z4,z6,z160])],[(0,[z220,z1,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z86,z3,z5,z6]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z222,z1,z2,z3,z4,z5,z6]),(0,[z81,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z63,z3,z4,z5,z41])],[(0,[z73,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z3,z21,z5,z6]),(0,[z223,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z224,z5,z6]),(0,[z1,z20,z2,z3,z11,z5,z6]),(0,[z225,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z226,z3,z4,z5,z6]),(0,[z1,z2,z227,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z228,z5,z6]),(0,[z229,z1,z2,z3,z4,z5,z6]),(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z231,z4,z5,z6])],[(0,[z1,z2,z33,z3,z4,z5,z6]),(0,[z232,z52,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z5,z6,z64]),(0,[z90,z1,z20,z2,z3,z5,z6]),(0,[z90,z1,z2,z3,z4,z61,z6]),(0,[z81,z1,z2,z4,z5,z6,z160])],[(0,[z1,z233,z2,z3,z4,z5,z6]),(0,[z177,z1,z2,z3,z234,z5,z6]),(1,[z164,z2,z56,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z235,z6]),(0,[z1,z2,z3,z21,z58,z5,z6]),(0,[z52,z229,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z236]),(0,[z7,z1,z2,z3,z21,z5,z6])],[(0,[z237,z1,z2,z3,z4,z5,z6]),(0,[z238,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z239,z6]),(0,[z148,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z240,z6]),(0,[z1,z2,z127,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z241])],[(0,[z177,z1,z20,z2,z3,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z242]),(0,[z1,z2,z3,z4,z21,z5,z6]),(1,[z212,z1,z2,z3,z5,z6]),(0,[z1,z2,z243,z3,z15,z5,z6])]],
   [[(0,[z244,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z245,z6]),(0,[z10,z1,z2,z127,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z169,z6]),(0,[z1,z2,z3,z4,z5,z246,z6])],[(0,[z1,z2,z247,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z160]),(0,[z1,z2,z3,z15,z5,z6,z248])],[(0,[z249,z1,z2,z3,z4,z5,z6]),(0,[z1,z250,z2,z3,z4,z5,z6]),(0,[z78,z2,z3,z4,z5,z79,z6]),(0,[z1,z20,z2,z3,z58,z5,z6]),(0,[z1,z2,z3,z58,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z251]),(1,[z1,z2,z3,z252,z5,z6])],[(0,[z164,z1,z2,z3,z145,z5,z6]),(0,[z122,z7,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z253,z4,z5,z6]),(1,[z25,z2,z3,z4,z89,z6]),(0,[z1,z2,z3,z4,z5,z6,z254])],[(0,[z255,z1,z2,z3,z4,z5,z6]),(0,[z1,z256,z2,z3,z4,z5,z6]),(0,[z1,z121,z2,z3,z4,z5,z6])],[(0,[z1,z2,z257,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z56,z5,z6]),(0,[z52,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z258,z4,z5,z6]),(0,[z1,z2,z3,z4,z224,z5,z6]),(0,[z90,z10,z1,z2,z3,z5,z6]),(0,[z259,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z157,z5,z175,z6]),(0,[z10,z1,z2,z3,z5,z6,z150])],[(0,[z1,z2,z243,z57,z3,z5,z6]),(0,[z1,z2,z3,z4,z260,z5,z6]),(0,[z81,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z261]),(0,[z1,z2,z3,z15,z5,z99,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z263,z6])]],
   [[(0,[z1,z20,z2,z86,z3,z5,z6]),(0,[z17,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z188,z4,z5,z6]),(0,[z52,z1,z2,z3,z5,z6,z264])],[(0,[z177,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z57,z3,z4,z5,z6]),(0,[z265,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z266,z5,z6]),(0,[z48,z10,z2,z3,z4,z5,z6])],[(0,[z267,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z268,z5,z6]),(0,[z1,z2,z269,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z270,z5,z6]),(0,[z2,z3,z4,z89,z5,z235,z6]),(0,[z1,z2,z3,z4,z5,z271,z6]),(0,[z1,z2,z3,z4,z272,z58,z6]),(0,[z1,z20,z2,z3,z5,z6,z64]),(0,[z7,z1,z2,z3,z15,z5,z6])],[(1,[z52,z1,z3,z53,z5,z6]),(0,[z90,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z93,z3,z21,z5,z6]),(1,[z1,z2,z3,z103,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z273]),(0,[z1,z23,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z274,z5,z6])],[(0,[z275,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z276,z6]),(1,[z114,z2,z3,z4,z5,z133]),(0,[z1,z2,z3,z4,z15,z5,z6])],[(0,[z78,z1,z2,z63,z3,z4,z5]),(0,[z1,z20,z2,z277,z3,z5,z6]),(0,[z81,z1,z20,z2,z3,z5,z6]),(0,[z148,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z70,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z278,z6]),(0,[z279,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z280,z4,z5,z6]),(0,[z1,z2,z3,z4,z281,z5,z6]),(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z20,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z5,z6,z189]),(0,[z1,z2,z3,z53,z15,z5,z6]),(0,[z1,z2,z3,z283,z4,z5,z6]),(0,[z1,z284,z3,z4,z19,z5,z6]),(0,[z108,z1,z2,z3,z21,z5,z6]),(1,[z91,z10,z1,z2,z5,z6]),(0,[z1,z2,z3,z15,z5,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z285,z6]),(0,[z1,z2,z3,z4,z5,z6,z286]),(1,[z1,z2,z3,z134,z5,z6]),(0,[z7,z1,z2,z3,z119,z5,z6]),(0,[z1,z287,z2,z3,z4,z5,z6])],[(0,[z177,z1,z288,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z133]),(0,[z1,z2,z3,z4,z5,z6,z289]),(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z291,z5,z6]),(0,[z292,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z293,z5,z6])],[(0,[z1,z2,z3,z4,z234,z5,z6]),(0,[z1,z294,z2,z3,z4,z5,z6]),(0,[z295,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z296,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z297]),(0,[z7,z1,z20,z2,z3,z5,z6]),(0,[z298,z10,z1,z2,z3,z5,z6]),(0,[z54,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z299,z6]),(0,[z1,z2,z3,z4,z5,z300,z6]),(0,[z1,z2,z3,z4,z11,z5,z150])],[(1,[z1,z2,z3,z145,z5,z6]),(0,[z192,z1,z2,z3,z4,z5,z6]),(0,[z122,z1,z3,z4,z58,z5,z6]),(1,[z1,z2,z3,z301,z5,z6]),(0,[z52,z1,z2,z3,z5,z45,z6]),(0,[z302,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z63,z3,z4,z11,z5]),(0,[z148,z1,z2,z63,z3,z4,z5])],[(0,[z96,z1,z2,z3,z165,z5,z6]),(0,[z52,z1,z2,z3,z5,z303,z6]),(0,[z52,z1,z2,z3,z19,z5,z6]),(0,[z304,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z153,z5,z6]),(0,[z1,z2,z3,z119,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z61,z6]),(0,[z1,z2,z305,z3,z4,z5,z6]),(0,[z1,z306,z2,z3,z4,z5,z6])],[(0,[z307,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z11,z150])],[(0,[z1,z2,z33,z3,z153,z5,z6]),(0,[z25,z2,z3,z4,z89,z5,z6]),(0,[z52,z1,z2,z3,z38,z5,z6]),(0,[z1,z2,z308,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z170])]],
   [[(0,[z1,z2,z3,z309,z4,z5,z6]),(0,[z1,z2,z3,z310,z5,z235,z6]),(0,[z1,z20,z2,z3,z162,z5,z6]),(0,[z1,z2,z3,z21,z311,z5,z6]),(0,[z1,z2,z3,z312,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z313,z6])],[(0,[z1,z2,z3,z21,z5,z6,z189])],[(0,[z1,z2,z3,z4,z5,z6,z314]),(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z316,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z318,z3,z4,z5,z6])],[(0,[z1,z2,z319,z3,z4,z5,z6]),(0,[z1,z320,z2,z3,z4,z5,z6]),(0,[z114,z1,z2,z3,z60,z5,z6]),(0,[z81,z1,z2,z3,z321,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z322]),(0,[z1,z2,z63,z3,z4,z5,z6]),(1,[z7,z1,z2,z3,z6,z189])],[(0,[z1,z2,z323,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z21,z5,z6]),(0,[z1,z2,z3,z165,z5,z6,z41]),(0,[z1,z2,z168,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z324,z6]),(0,[z1,z2,z3,z4,z325,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z326]),(0,[z1,z2,z327,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z6,z328]),(0,[z10,z1,z2,z243,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z329,z6])],[(1,[z1,z32,z2,z3,z5,z6]),(0,[z177,z288,z2,z3,z4,z5,z6]),(0,[z1,z330,z2,z3,z4,z5,z6]),(0,[z164,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z331]),(0,[z1,z20,z2,z3,z5,z6,z189]),(0,[z81,z7,z1,z2,z3,z5,z6]),(0,[z1,z332,z2,z3,z4,z5,z6])],[(0,[z52,z52,z1,z2,z3,z5,z6]),(0,[z1,z333,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z162,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z106,z6])]],
   [[(0,[z1,z2,z3,z21,z53,z5,z6]),(0,[z334,z1,z2,z3,z4,z5,z6])],[(0,[z232,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z335,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z5,z79,z6]),(0,[z52,z1,z2,z63,z3,z5,z6]),(0,[z91,z52,z1,z2,z3,z5,z6]),(0,[z1,z20,z2,z3,z5,z45,z6]),(0,[z7,z7,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z336,z6]),(0,[z1,z20,z2,z57,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z337]),(0,[z52,z1,z2,z3,z5,z6,z41]),(0,[z1,z217,z2,z3,z5,z6,z37]),(0,[z1,z40,z2,z3,z21,z5,z6]),(0,[z338,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z339]),(0,[z340,z1,z2,z3,z4,z5,z64]),(0,[z341,z1,z2,z3,z4,z5,z6])],[(0,[z73,z2,z33,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z89,z5,z6]),(0,[z1,z2,z342,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z343,z5,z6]),(0,[z340,z1,z2,z3,z4,z5,z45]),(0,[z344,z1,z2,z3,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z346,z4,z5,z6]),(0,[z88,z1,z2,z3,z4,z5,z6]),(1,[z105,z1,z2,z3,z5,z6]),(0,[z1,z20,z2,z3,z53,z5,z6]),(0,[z1,z2,z70,z3,z15,z5,z6]),(0,[z1,z2,z347,z3,z4,z5,z6])],[(0,[z1,z348,z2,z3,z4,z5,z6]),(0,[z1,z20,z29,z2,z3,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z350,z2,z3,z4,z5,z6])],[(0,[z10,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z162,z4,z15,z6])]],
   [[(0,[z1,z2,z3,z4,z351,z5,z6]),(0,[z52,z1,z2,z3,z56,z5,z6]),(0,[z352,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z353,z6]),(0,[z1,z2,z3,z4,z5,z6,z354]),(0,[z1,z20,z2,z3,z89,z5,z6]),(1,[z10,z151,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z355]),(0,[z1,z2,z3,z15,z5,z6,z170])],[(0,[z1,z2,z3,z4,z5,z6,z356]),(0,[z1,z2,z3,z56,z15,z5,z6]),(0,[z1,z143,z2,z3,z5,z235,z6]),(0,[z1,z2,z3,z4,z5,z357,z6]),(0,[z52,z1,z2,z3,z104,z5,z6]),(0,[z1,z2,z3,z4,z5,z358,z6])],[(0,[z1,z2,z3,z4,z5,z6,z359]),(0,[z7,z1,z2,z3,z5,z6,z133]),(0,[z360,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z15,z5,z175,z6]),(0,[z1,z2,z3,z4,z5,z6,z361]),(0,[z1,z2,z3,z4,z5,z362,z6])],[(0,[z164,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z363,z3,z4,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6]),(0,[z96,z52,z1,z2,z3,z5,z6]),(0,[z139,z52,z1,z2,z3,z5,z6]),(0,[z71,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z11,z5,z6])],[(0,[z73,z1,z2,z3,z21,z5,z6]),(0,[z74,z1,z2,z57,z3,z5,z6]),(0,[z365,z1,z2,z3,z4,z5,z6]),(0,[z340,z1,z8,z2,z3,z4,z5]),(0,[z1,z8,z2,z63,z3,z4,z5]),(1,[z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z366,z6]),(0,[z1,z2,z3,z367,z4,z5,z6]),(0,[z368,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z77,z4,z5,z6]),(0,[z369,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z245,z6]),(0,[z1,z2,z3,z370,z4,z5,z6]),(1,[z81,z1,z2,z4,z6,z160])]],
   [[(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z33,z3,z21,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6]),(0,[z373,z52,z1,z2,z3,z5,z6]),(1,[z108,z1,z2,z3,z5,z6]),(0,[z340,z1,z2,z3,z4,z5,z99])],[(0,[z1,z2,z374,z3,z4,z5,z6]),(0,[z1,z20,z2,z127,z3,z5,z6]),(0,[z232,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z127,z3,z4,z6,z160]),(0,[z1,z40,z2,z3,z15,z5,z6])],[(1,[z1,z20,z3,z119,z5,z6]),(0,[z1,z284,z2,z3,z4,z19,z6]),(0,[z1,z2,z375,z3,z4,z5,z6]),(0,[z1,z2,z127,z3,z21,z5,z6]),(0,[z1,z2,z3,z21,z5,z6,z150])],[(0,[z164,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z376,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z377,z5,z6]),(0,[z69,z1,z2,z63,z3,z4,z5]),(0,[z378,z1,z2,z3,z4,z5,z6])],[(0,[z379,z1,z2,z3,z4,z5,z6]),(1,[z88,z2,z3,z4,z235,z6]),(0,[z52,z88,z1,z2,z3,z5,z6]),(0,[z1,z380,z2,z3,z4,z5,z6]),(0,[z122,z1,z3,z4,z19,z5,z6]),(0,[z381,z1,z2,z3,z4,z5,z6]),(0,[z1,z382,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z242])],[(0,[z1,z2,z3,z4,z5,z383,z6]),(0,[z52,z1,z2,z3,z5,z235,z6]),(0,[z7,z1,z2,z3,z58,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z384]),(1,[z1,z2,z3,z224,z5,z6]),(0,[z52,z1,z20,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z19,z5,z6]),(0,[z1,z385,z2,z3,z4,z5,z6]),(0,[z1,z2,z386,z3,z4,z5,z6])],[(0,[z164,z88,z2,z3,z4,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z114,z1,z2,z3,z188,z5,z6]),(1,[z1,z2,z3,z260,z5,z6]),(0,[z1,z2,z3,z103,z15,z5,z6]),(1,[z1,z2,z3,z5,z263,z6])],[(0,[z1,z20,z2,z3,z56,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z150]),(0,[z1,z2,z3,z388,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z389,z5,z6]),(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z1,z29,z18,z3,z4,z5,z6]),(0,[z1,z40,z20,z2,z3,z5,z6]),(0,[z90,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z15,z5,z6,z37]),(0,[z1,z2,z3,z21,z11,z5,z6]),(0,[z81,z1,z2,z3,z391,z5,z6]),(1,[z1,z2,z3,z4,z5,z358])],[(1,[z73,z86,z3,z4,z5,z6]),(0,[z52,z1,z2,z33,z3,z5,z6]),(0,[z69,z1,z8,z3,z4,z5,z6]),(1,[z1,z392,z2,z3,z5,z6])],[(0,[z1,z288,z2,z3,z4,z5,z6]),(0,[z52,z1,z288,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z393,z6]),(0,[z394,z1,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z86,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z395,z6]),(0,[z1,z28,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z396,z5,z6]),(0,[z1,z2,z3,z397,z4,z5,z6])],[(0,[z73,z1,z2,z3,z15,z5,z6]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z243,z3,z165,z5,z6]),(0,[z1,z2,z3,z399,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z59]),(1,[z1,z2,z3,z15,z5,z6])],[(0,[z164,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z57,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z400,z5,z6]),(0,[z1,z2,z3,z4,z5,z401,z6])],[(0,[z1,z32,z2,z86,z3,z5,z6]),(0,[z1,z2,z33,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z402,z6]),(0,[z122,z90,z1,z3,z4,z5,z6]),(0,[z10,z1,z284,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z391,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z64])],[(0,[z403,z1,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z3,z5,z99,z6]),(0,[z52,z1,z2,z243,z3,z5,z6]),(0,[z1,z2,z3,z4,z404,z5,z6]),(0,[z1,z2,z3,z4,z405,z5,z6])]],
   [[(0,[z1,z2,z406,z3,z4,z5,z6]),(0,[z1,z407,z2,z3,z4,z5,z6]),(0,[z371,z10,z1,z2,z3,z5,z6]),(1,[z48,z10,z2,z3,z5,z6]),(1,[z1,z2,z3,z293,z5,z6]),(0,[z408,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z127,z3,z15,z5,z6])],[(1,[z1,z2,z3,z234,z5,z6]),(0,[z177,z1,z2,z3,z142,z5,z6]),(0,[z1,z2,z3,z4,z5,z409,z6]),(0,[z52,z1,z2,z102,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z261,z160]),(0,[z166,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z70,z3,z410,z5,z6])],[(0,[z340,z114,z1,z2,z3,z4,z5]),(0,[z122,z52,z1,z2,z3,z5,z6]),(0,[z1,z284,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z411,z5,z6]),(1,[z69,z1,z3,z4,z5,z175]),(0,[z1,z2,z3,z15,z5,z6,z160]),(1,[z1,z412,z2,z3,z5,z6]),(0,[z1,z2,z70,z3,z144,z5,z6])],[(0,[z73,z1,z20,z2,z3,z5,z6]),(0,[z164,z2,z3,z56,z4,z5,z6]),(0,[z164,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z413,z6]),(0,[z114,z1,z2,z3,z4,z5,z6]),(1,[z1,z20,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z175,z6,z37]),(0,[z10,z1,z2,z63,z3,z5,z6]),(0,[z1,z2,z3,z414,z4,z5,z6]),(0,[z1,z412,z2,z3,z5,z6,z150])],[(1,[z1,z2,z3,z77,z5,z6]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z381,z10,z1,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z41])],[(0,[z52,z17,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z5,z36,z6]),(0,[z1,z2,z3,z5,z175,z6,z416]),(0,[z10,z1,z2,z417,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z193,z6]),(0,[z418,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z419]),(0,[z420,z1,z2,z3,z4,z5,z6]),(1,[z421,z1,z2,z3,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z1,z2,z3,z4,z424,z5,z6]),(0,[z1,z196,z2,z3,z4,z5,z6]),(0,[z1,z425,z2,z3,z4,z5,z6])],[(0,[z164,z17,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z426,z5,z6]),(0,[z1,z427,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z122,z1,z2,z3,z428,z5,z6]),(0,[z340,z52,z1,z2,z3,z5,z6]),(0,[z429,z1,z2,z3,z4,z5,z6]),(0,[z91,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z430,z6])]],
   [[(0,[z431,z1,z2,z3,z4,z5,z6]),(0,[z78,z52,z1,z2,z3,z5,z6]),(0,[z1,z284,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z80,z4,z5,z6]),(1,[z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z432,z6])],[(0,[z1,z2,z3,z433,z4,z5,z6]),(0,[z1,z2,z3,z119,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z434,z6]),(0,[z1,z8,z2,z3,z4,z5,z175]),(0,[z1,z435,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z6,z64]),(0,[z1,z2,z243,z3,z5,z45,z6])],[(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z437,z6]),(0,[z340,z1,z2,z3,z4,z5,z41]),(0,[z1,z2,z3,z438,z4,z5,z6]),(0,[z200,z7,z1,z2,z3,z5,z6])],[(0,[z164,z1,z2,z56,z4,z5,z6]),(0,[z439,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z57,z3,z15,z5,z6]),(0,[z1,z2,z440,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z104,z5,z6]),(0,[z1,z441,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z162,z5,z6]),(0,[z442,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z443,z5,z6]),(0,[z1,z2,z3,z301,z4,z5,z6]),(0,[z1,z3,z4,z19,z5,z61,z6]),(1,[z7,z1,z2,z3,z15,z6])],[(0,[z73,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z444,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z445,z5,z6]),(0,[z52,z1,z2,z3,z5,z61,z6]),(1,[z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z446]),(0,[z1,z2,z3,z447,z4,z5,z6]),(0,[z1,z2,z417,z3,z4,z5,z6]),(0,[z340,z1,z2,z3,z110,z5,z6])],[(0,[z1,z2,z3,z4,z26,z5,z6]),(1,[z448,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z243,z3,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z175]),(0,[z1,z2,z449,z3,z4,z5,z6]),(0,[z1,z2,z98,z3,z4,z5,z6]),(0,[z1,z2,z3,z15,z15,z5,z6])],[(0,[z88,z2,z33,z3,z4,z5,z6]),(0,[z1,z450,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z451,z4,z5,z6]),(0,[z1,z2,z63,z3,z21,z5,z6])]],
   [[(0,[z1,z452,z2,z3,z4,z5,z6]),(0,[z453,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z321,z5,z6])],[(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z158,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z189])],[(0,[z96,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z455,z3,z4,z5,z6]),(0,[z88,z2,z3,z4,z5,z235,z6]),(0,[z139,z1,z2,z3,z4,z5,z6]),(0,[z90,z1,z2,z127,z3,z4,z6]),(0,[z1,z2,z3,z456,z4,z5,z6]),(0,[z1,z2,z3,z457,z4,z5,z6])],[(0,[z73,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z458]),(0,[z1,z2,z3,z21,z165,z5,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z459,z5,z6]),(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z169]),(1,[z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z461,z6]),(0,[z1,z2,z3,z4,z11,z6,z150])],[(0,[z52,z177,z1,z2,z3,z5,z6])],[(0,[z288,z2,z86,z3,z4,z5,z6]),(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z232,z1,z2,z3,z21,z5,z6]),(0,[z1,z462,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z45,z6]),(0,[z463,z1,z2,z3,z4,z5,z6]),(0,[z148,z1,z2,z3,z4,z5,z150])],[(0,[z464,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z57,z3,z5,z6]),(0,[z88,z1,z2,z3,z4,z235,z6]),(0,[z10,z1,z2,z3,z5,z235,z6]),(0,[z1,z2,z3,z4,z5,z6,z465]),(1,[z152,z2,z3,z4,z5,z6])],[(0,[z466,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z467,z4,z5,z6]),(0,[z52,z114,z1,z2,z3,z5,z6]),(0,[z1,z468,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z469,z4,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z119,z15,z5,z6]),(0,[z1,z2,z3,z4,z471,z5,z6]),(0,[z1,z2,z472,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z328]),(0,[z1,z151,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z355]),(0,[z1,z2,z3,z473,z4,z5,z6])]],
   [[(0,[z1,z20,z2,z3,z165,z5,z6]),(0,[z96,z1,z20,z2,z3,z5,z6]),(0,[z470,z1,z2,z18,z3,z5,z6]),(0,[z7,z1,z2,z3,z53,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z160]),(0,[z475,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z243,z3,z4,z5,z41])],[(0,[z88,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z476,z3,z4,z58,z5]),(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z29,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z478,z5,z6]),(0,[z10,z1,z2,z33,z3,z5,z6]),(0,[z479,z1,z2,z3,z4,z5,z6]),(0,[z122,z1,z2,z4,z58,z5,z6]),(0,[z52,z1,z40,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z53,z5,z6]),(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z212,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z63,z4,z5,z99,z6])],[(0,[z10,z1,z288,z2,z3,z5,z6]),(0,[z480,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z481,z5,z6]),(1,[z340,z1,z2,z4,z5,z64]),(0,[z249,z7,z1,z2,z3,z5,z6])],[(0,[z74,z2,z3,z4,z165,z5,z6]),(0,[z7,z1,z2,z3,z89,z5,z6]),(0,[z105,z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z482,z3,z4,z5,z6])],[(1,[z1,z2,z476,z3,z4,z5]),(0,[z52,z1,z2,z3,z301,z5,z6]),(0,[z1,z483,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z72,z5,z6]),(0,[z1,z2,z63,z3,z15,z5,z6])],[(0,[z1,z2,z3,z4,z89,z5,z6]),(0,[z484,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z485,z3,z4,z5,z6])],[(0,[z164,z1,z2,z33,z4,z5,z6]),(0,[z1,z486,z2,z3,z4,z5,z6]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z358,z160]),(0,[z488,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z489])]],
   [[(0,[z52,z1,z284,z2,z3,z5,z6]),(0,[z1,z2,z3,z21,z103,z5,z6]),(0,[z1,z2,z3,z21,z5,z45,z6]),(0,[z10,z1,z2,z3,z5,z99,z6]),(0,[z7,z1,z2,z3,z473,z5,z6]),(0,[z1,z2,z490,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z491,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z4,z493,z5,z6]),(0,[z1,z2,z3,z21,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z494,z6]),(0,[z10,z1,z392,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z495,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z496])],[(0,[z177,z1,z86,z3,z4,z5,z6]),(0,[z96,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z102,z3,z4,z5,z6]),(0,[z10,z1,z2,z102,z3,z5,z6]),(0,[z497,z1,z2,z3,z4,z5,z6])],[(0,[z74,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z498]),(0,[z1,z2,z3,z21,z5,z6,z131]),(1,[z1,z196,z2,z3,z5,z6]),(0,[z232,z1,z2,z3,z15,z5,z6]),(0,[z499,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z500,z5,z6])],[(0,[z1,z2,z3,z501,z4,z5,z6]),(0,[z52,z1,z2,z3,z5,z175,z6]),(0,[z10,z1,z8,z2,z3,z5,z6]),(0,[z1,z2,z3,z502,z4,z5,z6]),(0,[z7,z1,z2,z127,z3,z5,z6])],[(0,[z503,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z504,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z505,z6]),(0,[z1,z2,z3,z4,z272,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z416]),(0,[z10,z1,z2,z3,z4,z5,z6])],[(0,[z73,z177,z2,z3,z4,z5,z6]),(0,[z506,z1,z2,z3,z4,z5,z6]),(0,[z507,z1,z2,z3,z4,z5,z6]),(0,[z2,z57,z3,z4,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z508,z6]),(0,[z10,z1,z2,z18,z3,z5,z6]),(0,[z1,z20,z2,z3,z19,z5,z6]),(1,[z1,z2,z3,z157,z5,z6]),(0,[z1,z2,z3,z4,z5,z509,z6])],[(0,[z88,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6]),(1,[z10,z1,z2,z3,z5,z355]),(0,[z1,z2,z347,z3,z15,z5,z6])]],
   [[(0,[z2,z33,z3,z4,z89,z5,z6]),(0,[z510,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z102,z21,z5,z6]),(0,[z340,z1,z2,z4,z5,z6,z64])],[(1,[z74,z2,z3,z165,z5,z6]),(0,[z511,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z80,z5,z6]),(0,[z1,z385,z2,z3,z21,z5,z6]),(0,[z1,z2,z512,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z59,z64])],[(0,[z7,z1,z2,z3,z56,z5,z6]),(0,[z448,z2,z3,z4,z58,z5,z6]),(0,[z232,z1,z20,z2,z3,z5,z6]),(0,[z513,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z150])],[(0,[z1,z2,z514,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z272,z6]),(0,[z1,z2,z3,z4,z5,z515,z6])],[(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z1,z517,z2,z3,z4,z5,z6]),(0,[z1,z2,z518,z3,z4,z5,z6]),(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z519,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z150]),(0,[z1,z2,z3,z4,z410,z5,z6])],[(0,[z1,z2,z3,z4,z5,z520,z6]),(0,[z1,z2,z55,z3,z4,z5,z6]),(0,[z114,z2,z33,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z69,z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z521]),(1,[z1,z2,z3,z391,z5,z6]),(0,[z1,z2,z4,z104,z5,z6,z160]),(0,[z1,z2,z3,z4,z5,z522,z6]),(0,[z1,z2,z3,z5,z263,z6,z150])],[(0,[z1,z288,z2,z3,z21,z5,z6]),(0,[z88,z1,z20,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z61,z6]),(0,[z1,z2,z3,z21,z523,z5,z6]),(0,[z1,z2,z63,z3,z495,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z524])],[(0,[z164,z1,z2,z3,z15,z5,z6]),(0,[z2,z3,z4,z5,z79,z6,z133]),(0,[z1,z20,z284,z2,z3,z5,z6]),(0,[z1,z2,z3,z19,z5,z6,z498]),(0,[z1,z28,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z525,z6]),(0,[z307,z7,z1,z2,z3,z5,z6])]],
   [[(1,[z1,z233,z2,z3,z5,z6]),(0,[z1,z2,z3,z526,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z527,z6]),(0,[z1,z2,z3,z4,z5,z6,z133]),(0,[z52,z1,z2,z3,z5,z6,z37]),(0,[z1,z2,z3,z21,z5,z6,z41]),(0,[z1,z2,z3,z4,z5,z528,z6]),(0,[z1,z2,z529,z3,z4,z5,z6]),(0,[z1,z2,z3,z162,z15,z5,z6])],[(0,[z2,z33,z3,z4,z5,z79,z6]),(1,[z1,z28,z2,z3,z5,z6]),(1,[z1,z2,z3,z370,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z530])],[(0,[z531,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z532,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z261]),(0,[z1,z2,z3,z4,z11,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z533]),(0,[z10,z74,z1,z2,z3,z5,z6]),(0,[z1,z534,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6]),(0,[z1,z2,z536,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z537,z5,z6]),(0,[z1,z20,z2,z63,z3,z5,z6]),(0,[z538,z1,z2,z3,z4,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z340,z1,z2,z3,z252,z5,z6])],[(0,[z1,z2,z3,z4,z5,z540,z6]),(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z41]),(0,[z10,z10,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z162,z15,z6]),(0,[z1,z2,z243,z3,z4,z5,z45])],[(0,[z1,z294,z2,z3,z56,z4,z5]),(0,[z1,z2,z3,z4,z5,z542,z6]),(1,[z1,z2,z115,z3,z4,z5]),(0,[z1,z284,z2,z3,z370,z5,z6]),(0,[z1,z284,z2,z3,z21,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z543])],[(0,[z114,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z544,z3,z4,z5,z6]),(0,[z90,z1,z284,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z104,z5,z6]),(0,[z71,z1,z2,z3,z104,z5,z6])]],
   [[(0,[z88,z10,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z21,z5,z6]),(0,[z545,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z543]),(0,[z1,z2,z3,z535,z15,z5,z6])],[(0,[z1,z2,z546,z3,z4,z5,z6]),(1,[z470,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z5,z437,z6])],[(0,[z1,z2,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z547,z6]),(0,[z1,z2,z3,z4,z58,z5,z6]),(0,[z52,z1,z2,z3,z5,z6,z160]),(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z1,z2,z3,z4,z5,z6,z549]),(0,[z232,z7,z1,z2,z3,z5,z6]),(0,[z148,z1,z2,z70,z3,z4,z5])],[(0,[z1,z29,z2,z3,z21,z5,z6]),(0,[z91,z1,z2,z3,z21,z5,z6]),(0,[z10,z1,z40,z2,z3,z5,z6]),(0,[z1,z2,z3,z252,z4,z5,z6])],[(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z288,z2,z3,z15,z5,z6]),(0,[z96,z2,z33,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z4,z89,z6]),(0,[z1,z143,z2,z3,z4,z5,z6]),(1,[z122,z1,z4,z58,z5,z6]),(0,[z2,z3,z4,z492,z58,z5,z6]),(0,[z1,z20,z2,z3,z104,z5,z6]),(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z490,z3,z5,z6]),(0,[z1,z552,z2,z3,z4,z5,z6])],[(0,[z1,z2,z553,z3,z4,z5,z6]),(1,[z1,z2,z3,z26,z5,z6]),(0,[z1,z2,z554,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z555]),(0,[z1,z2,z3,z556,z4,z5,z6])],[(0,[z88,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z557])],[(0,[z558,z1,z2,z3,z4,z5,z6]),(0,[z164,z2,z3,z4,z5,z79,z6]),(0,[z1,z2,z559,z3,z4,z5,z6]),(1,[z151,z2,z3,z4,z5,z6]),(0,[z511,z7,z1,z2,z3,z5,z6]),(0,[z560,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z561,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z562,z4,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z355]),(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z564,z5,z6])],[(0,[z1,z565,z2,z3,z4,z5,z6]),(0,[z1,z566,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z567]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z447,z21,z5,z6]),(0,[z7,z1,z2,z243,z3,z5,z6]),(0,[z1,z2,z70,z3,z4,z6,z150])],[(0,[z1,z2,z3,z21,z5,z235,z6]),(0,[z1,z2,z568,z3,z4,z5,z6]),(0,[z460,z90,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z569,z5,z6]),(0,[z1,z2,z570,z3,z4,z5,z6])],[(0,[z1,z2,z571,z3,z4,z5,z6]),(0,[z1,z2,z98,z3,z4,z5,z160]),(0,[z1,z2,z3,z4,z5,z6,z64])],[(0,[z1,z2,z572,z3,z4,z5,z6]),(0,[z1,z2,z115,z3,z4,z58,z5]),(0,[z1,z28,z20,z2,z3,z5,z6]),(0,[z1,z284,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z21,z5,z6,z160]),(0,[z92,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z142,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z573]),(0,[z114,z1,z2,z3,z15,z5,z6]),(0,[z1,z29,z2,z18,z4,z5,z6]),(0,[z52,z1,z333,z2,z3,z5,z6]),(0,[z1,z2,z574,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z5,z175,z6]),(0,[z1,z2,z3,z4,z5,z575,z6])],[(0,[z1,z2,z3,z4,z5,z6,z576]),(0,[z577,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z578]),(0,[z96,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z126,z4,z5,z6]),(0,[z52,z1,z8,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z15,z5,z6]),(1,[z1,z2,z3,z471,z5,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z235,z6]),(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z340,z1,z2,z63,z4,z5,z6])]],
   [[(0,[z52,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z4,z459,z5,z6]),(0,[z1,z580,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z581,z5,z6]),(0,[z96,z2,z57,z3,z4,z5,z6]),(1,[z2,z3,z4,z492,z5,z6]),(0,[z1,z29,z2,z3,z15,z5,z6]),(0,[z52,z1,z2,z70,z3,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z160]),(0,[z1,z582,z2,z3,z4,z5,z6]),(0,[z91,z1,z2,z3,z15,z5,z6]),(0,[z128,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z5,z6])],[],[(0,[z1,z20,z2,z33,z3,z5,z6]),(0,[z7,z1,z2,z3,z165,z5,z6]),(0,[z25,z1,z2,z3,z4,z5,z6]),(0,[z583,z52,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z119,z5,z6]),(0,[z1,z284,z2,z3,z471,z5,z6]),(0,[z147,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z584,z3,z4,z5,z6]),(0,[z1,z40,z2,z3,z5,z6,z41])],[(0,[z585,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z288,z2,z3,z5,z6]),(0,[z114,z1,z20,z2,z3,z5,z6]),(0,[z421,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z99,z6]),(0,[z7,z1,z50,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z586,z6])],[(0,[z1,z2,z3,z4,z165,z5,z6]),(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z83,z1,z2,z3,z4,z58,z6]),(0,[z52,z1,z20,z2,z3,z5,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z442,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z589,z3,z4,z5,z6])],[(0,[z114,z1,z2,z3,z4,z5,z79]),(0,[z590,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z591]),(0,[z90,z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z264]),(0,[z1,z20,z2,z3,z5,z593,z6]),(0,[z1,z2,z3,z5,z437,z6,z37])]],
   [[(0,[z594,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z310,z5,z6]),(0,[z595,z52,z1,z2,z3,z5,z6]),(0,[z148,z52,z1,z2,z3,z5,z6]),(0,[z91,z1,z20,z2,z3,z5,z6]),(1,[z1,z2,z3,z495,z5,z6])],[(0,[z596,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z99,z6]),(0,[z10,z1,z2,z3,z5,z6,z37]),(1,[z1,z2,z3,z473,z5,z6]),(0,[z7,z1,z2,z3,z4,z6,z189])],[(0,[z597,z1,z2,z3,z4,z5,z6]),(0,[z598,z1,z2,z3,z4,z5,z6]),(0,[z599,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z498]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z549,z160])],[(0,[z1,z2,z3,z4,z5,z600,z6]),(0,[z1,z2,z3,z4,z601,z5,z6]),(0,[z436,z1,z20,z2,z3,z5,z6]),(0,[z1,z20,z2,z102,z3,z5,z6]),(0,[z1,z602,z2,z3,z4,z5,z6])],[(0,[z288,z2,z33,z3,z4,z5,z6]),(1,[z1,z2,z55,z3,z4,z5]),(0,[z96,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z603,z6]),(1,[z1,z2,z3,z5,z6,z416]),(0,[z1,z2,z3,z15,z5,z6,z189])],[(0,[z164,z288,z2,z3,z4,z5,z6]),(0,[z1,z604,z2,z3,z4,z5,z6]),(0,[z52,z74,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z311,z5,z6]),(0,[z1,z20,z8,z2,z3,z5,z6]),(0,[z421,z1,z2,z3,z5,z61,z6]),(0,[z460,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z605,z3,z4,z5,z6])],[(0,[z7,z177,z1,z2,z3,z5,z6]),(0,[z114,z10,z1,z2,z3,z5,z6]),(1,[z1,z290,z2,z3,z5,z6]),(0,[z1,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z102,z3,z21,z5,z6]),(0,[z497,z1,z2,z3,z21,z5,z6]),(0,[z606,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z607,z6]),(0,[z1,z2,z3,z4,z5,z6,z189]),(0,[z1,z2,z3,z268,z15,z5,z6])],[(0,[z2,z33,z3,z4,z165,z5,z6]),(1,[z1,z2,z3,z428,z5,z6]),(0,[z1,z2,z3,z428,z4,z5,z6]),(0,[z1,z20,z2,z18,z3,z5,z6]),(0,[z52,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z608,z4,z5,z6])]],
   [[(0,[z73,z1,z288,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z609]),(0,[z1,z450,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z610,z5,z6])],[(0,[z1,z2,z3,z4,z5,z611,z6]),(0,[z7,z1,z2,z3,z19,z5,z6]),(0,[z10,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z39,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z612,z6]),(0,[z1,z20,z3,z119,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z613,z6]),(0,[z1,z2,z3,z21,z5,z61,z6]),(0,[z1,z2,z3,z4,z5,z614,z6]),(0,[z91,z10,z1,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z169,z6]),(0,[z1,z2,z3,z4,z5,z45,z6])],[(0,[z615,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z616,z3,z4,z5,z6]),(0,[z52,z25,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z303,z6]),(0,[z1,z2,z3,z617,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z1,z2,z618,z3,z4,z5,z6]),(1,[z1,z2,z3,z410,z5,z6])],[(0,[z164,z114,z2,z3,z4,z5,z6]),(0,[z96,z1,z2,z57,z3,z5,z6]),(0,[z460,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z63,z3,z4,z5,z99]),(1,[z1,z2,z3,z144,z5,z6])],[(0,[z78,z340,z1,z2,z3,z4,z5]),(0,[z52,z7,z1,z2,z3,z5,z6]),(0,[z81,z1,z2,z127,z4,z5,z6]),(0,[z1,z2,z3,z4,z619,z5,z6])],[(0,[z1,z2,z3,z4,z38,z5,z6]),(0,[z1,z284,z2,z127,z3,z4,z6]),(0,[z1,z2,z4,z5,z99,z6,z64]),(0,[z1,z2,z3,z4,z5,z6,z620])],[(0,[z1,z2,z3,z15,z89,z5,z6]),(0,[z122,z1,z29,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z61,z6])]],
   [[(1,[z1,z621,z2,z3,z5,z6]),(0,[z81,z52,z1,z2,z3,z5,z6]),(0,[z340,z1,z2,z3,z21,z5,z6]),(0,[z91,z7,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z622,z5,z6]),(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z21,z5,z6]),(0,[z1,z20,z2,z118,z3,z5,z6]),(1,[z460,z1,z2,z3,z5,z6]),(0,[z623,z1,z2,z3,z4,z5,z6]),(1,[z71,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z624])],[(0,[z81,z1,z284,z2,z3,z4,z6]),(0,[z7,z1,z284,z2,z3,z5,z6]),(0,[z1,z625,z2,z3,z4,z5,z6]),(0,[z148,z340,z1,z2,z3,z4,z5]),(0,[z1,z412,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z626,z4,z5,z6]),(0,[z1,z2,z3,z4,z60,z5,z6]),(0,[z122,z1,z2,z3,z260,z5,z6]),(1,[z159,z2,z3,z4,z5,z6]),(0,[z1,z627,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z628,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z629])],[(0,[z1,z2,z3,z4,z5,z6,z630]),(0,[z1,z2,z3,z4,z5,z631,z6]),(0,[z83,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z632,z4,z5,z6]),(0,[z1,z2,z102,z3,z15,z5,z6])],[(0,[z1,z2,z633,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z635,z4,z5,z6]),(0,[z139,z10,z1,z2,z3,z5,z6])],[(0,[z73,z1,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z636,z5,z6]),(0,[z1,z483,z20,z2,z3,z5,z6]),(1,[z1,z3,z4,z5,z6,z549]),(0,[z1,z2,z127,z3,z4,z104,z6])],[(0,[z1,z2,z3,z4,z5,z6,z637]),(0,[z1,z2,z3,z4,z5,z638,z6]),(0,[z484,z1,z20,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z15,z5,z6]),(0,[z340,z1,z2,z3,z4,z11,z5]),(0,[z7,z1,z2,z63,z3,z5,z6]),(0,[z1,z40,z2,z243,z3,z5,z6]),(0,[z1,z40,z2,z3,z4,z5,z45]),(0,[z1,z2,z3,z639,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z523,z5,z6]),(0,[z1,z2,z3,z640,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z641,z6]),(0,[z642,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z79,z6]),(0,[z1,z2,z3,z4,z5,z6,z643]),(0,[z7,z1,z2,z3,z5,z6,z41]),(0,[z1,z2,z3,z4,z644,z5,z6])],[(0,[z1,z645,z2,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z58,z5,z6]),(1,[z139,z1,z2,z3,z5,z6]),(1,[z1,z217,z2,z3,z5,z6]),(0,[z464,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z646,z6]),(0,[z1,z2,z3,z4,z5,z179,z6])],[(0,[z1,z203,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z647,z4,z5,z6]),(0,[z122,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z70,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z41])],[(0,[z96,z7,z1,z2,z3,z5,z6]),(0,[z1,z648,z2,z3,z4,z5,z6]),(0,[z1,z2,z649,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z650,z5,z6])],[(0,[z1,z20,z2,z3,z134,z5,z6]),(0,[z10,z1,z2,z3,z119,z5,z6]),(0,[z545,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z110,z5,z6])],[(1,[z1,z294,z2,z3,z4,z5]),(0,[z1,z2,z651,z3,z4,z5,z6]),(0,[z48,z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z293,z5,z6,z160]),(0,[z1,z2,z3,z15,z5,z6,z150]),(1,[z1,z2,z243,z3,z5,z45]),(0,[z1,z2,z3,z4,z5,z652,z6])],[(0,[z1,z2,z86,z3,z21,z5,z6]),(0,[z653,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z20,z2,z3,z5,z6]),(1,[z1,z284,z3,z4,z19,z6]),(0,[z1,z2,z243,z3,z21,z5,z6]),(0,[z1,z654,z2,z3,z4,z5,z6]),(0,[z340,z1,z2,z3,z15,z5,z6]),(0,[z519,z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z655,z6]),(0,[z1,z2,z656,z3,z4,z5,z6])],[(0,[z1,z2,z657,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z15,z5,z6]),(0,[z506,z1,z20,z2,z3,z5,z6]),(0,[z69,z1,z3,z4,z5,z175,z6]),(0,[z1,z2,z3,z4,z5,z658,z6]),(0,[z7,z1,z2,z3,z104,z5,z6])]],
   [[(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z122,z1,z20,z2,z3,z5,z6]),(0,[z105,z90,z1,z2,z3,z5,z6]),(0,[z81,z1,z2,z3,z4,z104,z6]),(0,[z1,z2,z163,z3,z4,z5,z6]),(0,[z1,z2,z659,z3,z4,z5,z6])],[(0,[z1,z2,z3,z15,z5,z6,z133]),(0,[z1,z2,z476,z3,z4,z5,z6]),(0,[z1,z2,z3,z660,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z175,z6]),(0,[z1,z2,z3,z4,z104,z5,z6])],[(0,[z1,z233,z2,z86,z3,z5,z6]),(0,[z661,z1,z2,z3,z4,z5,z6]),(0,[z662,z1,z2,z3,z4,z5,z6])],[(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z664,z6]),(0,[z1,z2,z3,z665,z4,z5,z6]),(0,[z1,z2,z3,z162,z4,z6,z189]),(0,[z1,z2,z3,z15,z11,z5,z6])],[(0,[z666,z1,z2,z3,z4,z5,z6])],[(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z4,z5,z6]),(0,[z340,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z277,z3,z4,z5,z6]),(0,[z81,z90,z1,z2,z3,z4,z6]),(0,[z148,z1,z2,z3,z4,z5,z6])],[(0,[z177,z1,z2,z3,z4,z5,z6]),(0,[z1,z621,z2,z33,z3,z5,z6]),(0,[z1,z2,z667,z3,z4,z5,z6]),(0,[z78,z1,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z668,z5,z6]),(0,[z1,z20,z2,z3,z5,z183,z6]),(0,[z1,z20,z2,z3,z5,z175,z6]),(0,[z1,z8,z3,z4,z5,z6,z37])],[(0,[z669,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z670,z3,z4,z5,z6]),(0,[z1,z3,z119,z4,z53,z5,z6]),(1,[z1,z2,z3,z459,z5,z6]),(0,[z1,z2,z3,z4,z158,z5,z6]),(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z671,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z78,z1,z2,z3,z4,z5,z79]),(0,[z1,z8,z2,z3,z4,z5,z37]),(0,[z488,z7,z1,z2,z3,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6])],[(0,[z164,z2,z3,z4,z89,z5,z6]),(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z674,z5,z6]),(0,[z1,z2,z3,z4,z5,z675,z6]),(0,[z90,z1,z3,z4,z5,z61,z6]),(0,[z676,z1,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z5,z235,z6]),(0,[z122,z10,z1,z2,z3,z5,z6]),(0,[z677,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z678,z3,z4,z5,z6])],[(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z21,z5,z6]),(0,[z1,z2,z3,z321,z4,z5,z6]),(1,[z1,z2,z3,z49,z5,z6]),(0,[z1,z680,z2,z3,z4,z5,z6]),(0,[z148,z1,z2,z70,z3,z4,z6])],[(0,[z1,z2,z86,z3,z15,z5,z6]),(0,[z96,z74,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z235,z6]),(0,[z1,z2,z3,z4,z5,z235,z6]),(0,[z128,z1,z3,z4,z5,z6,z160]),(0,[z7,z1,z2,z3,z5,z6,z160])],[(0,[z69,z1,z2,z3,z4,z5,z37]),(0,[z1,z2,z3,z21,z5,z6,z37]),(0,[z1,z2,z3,z4,z5,z681,z6]),(1,[z1,z2,z127,z4,z104,z6]),(0,[z1,z2,z243,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z682])],[(0,[z164,z1,z2,z3,z42,z5,z6]),(0,[z7,z1,z2,z33,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z683,z6]),(0,[z10,z1,z2,z3,z5,z79,z6]),(0,[z541,z1,z20,z2,z3,z5,z6]),(1,[z10,z1,z2,z21,z5,z6]),(0,[z1,z2,z684,z3,z4,z5,z6])],[(0,[z7,z1,z288,z2,z3,z5,z6]),(0,[z685,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z310,z5,z6]),(0,[z25,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z146,z52,z1,z2,z3,z5,z6]),(0,[z340,z10,z1,z2,z3,z5,z6]),(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z127,z3,z49,z5,z6])]],
   [[(0,[z164,z73,z2,z3,z4,z5,z6]),(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z78,z10,z1,z2,z3,z5,z6]),(0,[z1,z290,z2,z3,z58,z5,z6]),(0,[z1,z2,z3,z5,z245,z61,z6]),(0,[z1,z2,z3,z21,z5,z401,z6]),(0,[z1,z687,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z248])],[(0,[z1,z2,z3,z4,z5,z688,z6]),(1,[z177,z288,z3,z4,z5,z6]),(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z1,z689,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z690]),(0,[z1,z2,z3,z4,z5,z691,z6]),(0,[z1,z8,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z692,z4,z5,z6])],[(0,[z1,z2,z3,z165,z15,z5,z6]),(0,[z448,z1,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z5,z6,z37]),(0,[z69,z340,z1,z2,z3,z4,z5]),(0,[z661,z10,z1,z2,z3,z5,z6]),(0,[z1,z392,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z355]),(0,[z7,z1,z2,z3,z4,z15,z6])],[(0,[z693,z1,z2,z3,z4,z5,z6]),(1,[z545,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z694])],[(0,[z1,z2,z3,z4,z5,z593,z6]),(0,[z91,z1,z2,z102,z4,z5,z6]),(0,[z1,z2,z3,z15,z5,z6,z64]),(0,[z7,z1,z2,z3,z5,z99,z6]),(0,[z1,z2,z695,z3,z4,z5,z6]),(0,[z1,z2,z570,z3,z15,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6])],[(0,[z164,z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z697,z4,z5,z6]),(0,[z596,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z21,z21,z5,z6]),(0,[z148,z10,z1,z2,z3,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z340,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z698,z4,z5,z6])],[(0,[z17,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z699,z6]),(0,[z78,z7,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z162,z5,z6]),(0,[z69,z1,z2,z3,z21,z5,z6]),(0,[z7,z1,z2,z102,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z99,z6]),(0,[z1,z2,z3,z15,z5,z575,z6]),(0,[z1,z2,z3,z4,z700,z5,z6]),(0,[z1,z701,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z702,z5,z6]),(0,[z1,z2,z703,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z704]),(0,[z1,z2,z3,z705,z4,z5,z6]),(0,[z10,z1,z2,z3,z5,z6,z133]),(0,[z1,z2,z3,z72,z5,z6,z160]),(0,[z1,z2,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z5,z707,z6]),(0,[z708,z1,z3,z21,z5,z6])],[(0,[z81,z1,z4,z6,z549,z160])],[(0,[z159,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z127,z104,z6]),(0,[z10,z1,z2,z301,z5,z6])],[(0,[z17,z2,z33,z153,z5,z6]),(0,[z497,z2,z3,z523,z5,z6])],[(0,[z1,z2,z3,z4,z709,z6]),(0,[z1,z2,z4,z5,z710,z6])],[(0,[z1,z2,z3,z711,z5,z6]),(0,[z1,z2,z3,z4,z5,z712]),(0,[z1,z3,z4,z5,z6,z549]),(0,[z373,z1,z2,z3,z5,z36]),(0,[z10,z1,z2,z3,z5,z713]),(0,[z159,z2,z3,z293,z5,z6])],[(0,[z17,z2,z714,z4,z5,z6]),(0,[z1,z2,z3,z715,z5,z6]),(0,[z1,z2,z3,z716,z5,z6]),(0,[z717,z71,z2,z3,z5,z6]),(0,[z10,z1,z2,z692,z5,z6]),(0,[z1,z2,z3,z718,z5,z6])],[(0,[z719,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z720,z6]),(0,[z721,z2,z3,z4,z5,z6]),(0,[z722,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z188,z5,z6])],[(0,[z1,z294,z2,z723,z3,z5]),(0,[z621,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z5,z724,z6]),(0,[z340,z52,z1,z2,z5,z64]),(0,[z1,z2,z725,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z726]),(0,[z1,z2,z3,z727,z5,z6]),(0,[z1,z728,z3,z4,z5,z6]),(0,[z1,z729,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z730])],[(0,[z1,z2,z3,z731,z5,z6]),(0,[z506,z2,z118,z3,z5,z6]),(0,[z732,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z733,z5,z6]),(0,[z1,z2,z3,z734,z5,z6]),(0,[z83,z1,z2,z115,z3,z4]),(0,[z1,z2,z3,z4,z5,z735]),(0,[z52,z1,z2,z3,z11,z150]),(0,[z736,z2,z3,z4,z5,z6]),(0,[z52,z1,z3,z405,z5,z6]),(0,[z737,z2,z3,z4,z5,z6])],[(0,[z10,z2,z3,z5,z6,z59])],[(0,[z52,z1,z284,z3,z19,z6]),(0,[z1,z738,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z739]),(0,[z1,z2,z3,z740,z5,z6]),(0,[z52,z159,z2,z3,z5,z6]),(0,[z1,z2,z347,z103,z5,z6])],[(0,[z1,z2,z3,z4,z5,z741]),(0,[z1,z2,z3,z742,z5,z6]),(0,[z743,z2,z3,z21,z5,z6]),(0,[z10,z1,z2,z63,z5,z99])],[(0,[z1,z744,z2,z3,z5,z6]),(0,[z545,z1,z2,z3,z6,z160])],[(0,[z1,z2,z3,z745,z5,z6]),(0,[z1,z2,z3,z5,z6,z746])],[(0,[z1,z2,z3,z258,z15,z6]),(0,[z1,z747,z2,z3,z5,z6]),(0,[z1,z748,z2,z3,z5,z6]),(0,[z1,z2,z749,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z750]),(0,[z751,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z752])],[(0,[z1,z2,z3,z753,z5,z6]),(0,[z754,z1,z2,z3,z5,z6]),(0,[z2,z115,z3,z4,z492,z5])],[(0,[z1,z2,z3,z459,z5,z6]),(0,[z52,z1,z441,z3,z5,z6])],[(0,[z10,z152,z2,z3,z5,z6])],[(0,[z1,z2,z374,z21,z5,z6]),(0,[z1,z2,z3,z755,z5,z6]),(0,[z545,z1,z2,z3,z11,z6]),(0,[z2,z3,z4,z5,z6,z756]),(0,[z2,z757,z3,z4,z5,z6])],[(0,[z164,z2,z56,z4,z5,z6]),(0,[z1,z3,z4,z5,z758,z37]),(0,[z91,z10,z1,z2,z5,z169]),(0,[z1,z759,z2,z3,z5,z6]),(0,[z1,z2,z3,z760,z5,z6])],[(0,[z1,z2,z3,z49,z5,z6]),(0,[z48,z2,z3,z158,z5,z6]),(0,[z10,z1,z2,z3,z761,z6]),(0,[z1,z121,z2,z3,z5,z41]),(0,[z1,z2,z3,z5,z762,z6])],[(0,[z1,z2,z3,z763,z5,z6]),(0,[z1,z2,z3,z4,z764,z6]),(0,[z1,z2,z3,z5,z765,z6])],[(0,[z17,z2,z33,z21,z5,z6]),(0,[z52,z1,z444,z3,z5,z6]),(0,[z1,z20,z94,z3,z5,z6]),(0,[z1,z3,z4,z19,z766,z6])],[],[(0,[z108,z177,z1,z3,z5,z6]),(0,[z2,z3,z4,z767,z5,z6]),(0,[z1,z2,z3,z252,z5,z6]),(0,[z2,z3,z21,z5,z6,z59])],[(0,[z1,z2,z3,z768,z5,z6]),(0,[z52,z769,z2,z3,z5,z6]),(0,[z460,z1,z3,z5,z575,z6])]],
   [[(0,[z164,z2,z194,z4,z5,z6]),(0,[z2,z3,z4,z5,z712,z6]),(0,[z78,z2,z3,z438,z4,z5]),(0,[z151,z2,z3,z15,z5,z6])],[(0,[z1,z2,z3,z4,z5,z770])],[(0,[z1,z771,z2,z3,z5,z6])],[(0,[z1,z28,z2,z134,z5,z6]),(0,[z772,z2,z3,z4,z5,z6])],[(0,[z177,z288,z3,z234,z5,z6]),(0,[z1,z2,z3,z773,z5,z6])],[(0,[z774,z1,z2,z3,z5,z6])],[(0,[z122,z1,z260,z58,z5,z6]),(0,[z1,z290,z2,z115,z3,z5]),(0,[z90,z1,z3,z4,z766,z6]),(0,[z596,z2,z93,z3,z5,z6])],[(0,[z34,z1,z20,z3,z5,z6]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z151,z20,z2,z3,z5,z6])],[(0,[z1,z2,z243,z3,z5,z641]),(0,[z776,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z777,z5,z6]),(0,[z71,z1,z2,z3,z5,z778])],[(0,[z779,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z780,z5,z6]),(0,[z1,z2,z63,z21,z5,z99]),(0,[z1,z2,z3,z781,z5,z6]),(0,[z1,z782,z2,z3,z5,z6])],[(0,[z73,z32,z86,z3,z5,z6]),(0,[z1,z783,z2,z3,z5,z6]),(0,[z2,z3,z4,z89,z767,z6]),(0,[z1,z2,z102,z473,z5,z6]),(0,[z10,z784,z1,z2,z5,z6]),(0,[z785,z2,z3,z4,z5,z6]),(0,[z1,z2,z786,z3,z5,z6])],[(0,[z96,z151,z2,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z37]),(0,[z340,z1,z2,z4,z411,z5]),(0,[z10,z1,z2,z3,z5,z787])],[(0,[z788,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z789,z5,z6]),(0,[z1,z2,z3,z790,z5,z6]),(0,[z91,z1,z2,z5,z6,z170])],[(0,[z1,z2,z3,z791,z5,z6]),(0,[z122,z10,z1,z58,z5,z6]),(0,[z81,z128,z1,z3,z4,z6]),(0,[z1,z2,z98,z3,z15,z5])],[(0,[z48,z2,z3,z4,z5,z6]),(0,[z792,z1,z2,z3,z5,z6]),(0,[z792,z83,z1,z2,z3,z6]),(0,[z1,z2,z21,z5,z607,z6])],[(0,[z1,z2,z3,z793,z5,z6]),(0,[z436,z2,z3,z165,z5,z6]),(0,[z794,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z3,z5,z358])]],
   [[(0,[z159,z10,z2,z3,z5,z6])],[(0,[z795,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z796,z6])],[(0,[z164,z2,z56,z145,z5,z6]),(0,[z1,z2,z3,z797,z5,z6]),(0,[z1,z2,z3,z4,z11,z150])],[(0,[z798,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z799,z5,z6]),(0,[z1,z3,z119,z789,z5,z6])],[(0,[z52,z1,z2,z3,z5,z6]),(0,[z78,z2,z3,z4,z5,z79]),(0,[z1,z2,z3,z800,z5,z6])],[(0,[z1,z2,z3,z165,z5,z355])],[(0,[z1,z2,z3,z801,z5,z6]),(0,[z52,z1,z294,z2,z3,z5]),(0,[z1,z2,z3,z802,z5,z6]),(0,[z1,z2,z803,z3,z4,z5]),(0,[z1,z2,z3,z5,z6,z804]),(0,[z1,z805,z2,z3,z5,z6]),(0,[z545,z1,z2,z3,z103,z6]),(0,[z2,z3,z21,z5,z6,z806]),(0,[z1,z151,z2,z3,z5,z355]),(0,[z721,z10,z2,z3,z5,z6])],[(0,[z1,z2,z3,z807,z5,z6]),(0,[z108,z1,z8,z3,z5,z6]),(0,[z1,z2,z3,z5,z808,z6]),(0,[z7,z1,z2,z3,z461,z6])],[(0,[z1,z2,z3,z4,z809,z6]),(0,[z810,z1,z2,z3,z5,z6]),(0,[z1,z2,z476,z3,z126,z5]),(0,[z1,z2,z3,z4,z811,z6]),(0,[z52,z812,z2,z3,z5,z6]),(0,[z1,z2,z3,z21,z5,z169]),(0,[z813,z128,z1,z3,z5,z6])],[(0,[z73,z319,z3,z4,z5,z6]),(0,[z814,z1,z2,z3,z5,z6]),(0,[z460,z1,z2,z3,z593,z6]),(0,[z1,z284,z3,z80,z19,z6]),(0,[z128,z1,z3,z4,z5,z358])],[(0,[z1,z2,z3,z815,z5,z6]),(0,[z816,z1,z2,z3,z5,z6]),(0,[z1,z385,z2,z3,z5,z131])],[(0,[z1,z817,z2,z3,z5,z6]),(0,[z52,z1,z20,z3,z5,z6]),(0,[z1,z2,z818,z3,z5,z6])],[(0,[z1,z2,z226,z21,z5,z6]),(0,[z819,z1,z2,z4,z5,z6]),(0,[z1,z29,z2,z134,z5,z6]),(0,[z10,z1,z8,z3,z5,z37])],[(0,[z10,z1,z2,z455,z5,z6]),(0,[z83,z2,z3,z4,z492,z6]),(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z2,z21,z5,z6,z170]),(1,[z151,z2,z3,z5,z355])],[(0,[z1,z2,z3,z821,z5,z6]),(0,[z128,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z822,z5,z6])],[(0,[z1,z294,z2,z3,z823,z5]),(0,[z824,z1,z2,z3,z5,z6]),(0,[z1,z29,z2,z301,z5,z6]),(0,[z7,z1,z2,z3,z343,z6])]],
   [[(0,[z164,z2,z280,z4,z5,z6]),(0,[z164,z7,z2,z56,z5,z6]),(0,[z825,z1,z2,z3,z5,z6])],[(0,[z105,z1,z2,z3,z5,z6]),(0,[z10,z826,z2,z3,z5,z6]),(0,[z128,z1,z3,z293,z5,z6])],[(0,[z1,z827,z2,z3,z5,z6]),(0,[z10,z828,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z45,z355])],[(0,[z1,z2,z3,z5,z6,z829]),(0,[z1,z2,z830,z3,z4,z5]),(0,[z831,z1,z2,z3,z272,z6]),(0,[z139,z1,z392,z3,z5,z6]),(0,[z1,z2,z3,z5,z832,z6]),(0,[z1,z2,z3,z15,z459,z6]),(0,[z1,z392,z2,z3,z5,z169])],[(0,[z545,z1,z2,z70,z3,z6]),(0,[z159,z2,z3,z15,z5,z6])],[(0,[z1,z833,z2,z3,z5,z6]),(0,[z834,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z835,z6]),(0,[z1,z2,z3,z158,z5,z6]),(0,[z1,z2,z3,z162,z6,z836])],[(0,[z1,z3,z15,z5,z6,z549])],[(0,[z1,z837,z3,z4,z5,z6]),(0,[z1,z2,z3,z838,z5,z6]),(0,[z1,z2,z3,z162,z158,z6]),(0,[z166,z200,z2,z3,z5,z6]),(0,[z839,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z840,z5,z6]),(0,[z52,z1,z3,z5,z6,z549])],[(0,[z841,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z842,z5,z170])],[(0,[z843,z1,z2,z3,z5,z6]),(0,[z1,z2,z127,z301,z5,z6]),(0,[z7,z2,z3,z5,z6,z261]),(0,[z1,z2,z3,z844,z5,z6])],[(0,[z1,z2,z3,z845,z5,z6]),(0,[z1,z2,z3,z5,z245,z6]),(0,[z159,z20,z2,z3,z5,z6]),(0,[z1,z23,z3,z268,z5,z6])],[(0,[z846,z1,z2,z3,z5,z6]),(0,[z1,z847,z2,z3,z5,z6]),(0,[z1,z2,z3,z848,z5,z6]),(0,[z849,z1,z2,z3,z5,z6])],[(0,[z52,z1,z3,z132,z5,z6]),(0,[z1,z2,z850,z3,z4,z5]),(0,[z1,z2,z3,z851,z5,z6]),(0,[z1,z40,z2,z3,z5,z41])],[(0,[z1,z2,z3,z852,z5,z6]),(0,[z853,z1,z2,z3,z5,z6]),(0,[z854,z1,z2,z3,z5,z6]),(0,[z1,z20,z3,z119,z5,z6]),(0,[z52,z1,z2,z3,z5,z355])],[(0,[z73,z20,z86,z3,z5,z6]),(1,[z2,z3,z4,z5,z712]),(0,[z448,z2,z3,z126,z5,z6]),(0,[z1,z2,z3,z4,z766,z6]),(0,[z1,z855,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z856]),(0,[z75,z1,z2,z21,z5,z6]),(0,[z1,z2,z3,z857,z5,z6]),(0,[z1,z2,z127,z21,z104,z6]),(0,[z1,z858,z2,z3,z5,z6])],[(0,[z294,z2,z33,z3,z4,z5]),(0,[z96,z621,z2,z3,z5,z6]),(0,[z25,z2,z3,z4,z767,z6]),(0,[z1,z2,z3,z5,z859,z6]),(0,[z1,z2,z115,z3,z126,z5]),(0,[z105,z1,z2,z3,z303,z6]),(0,[z1,z3,z4,z5,z6,z860]),(0,[z7,z861,z2,z3,z5,z6])],[(0,[z1,z2,z3,z260,z5,z6]),(0,[z1,z2,z3,z5,z862,z6])],[(0,[z863,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z864,z5,z6]),(0,[z1,z3,z4,z5,z6,z865])],[(0,[z177,z288,z3,z21,z5,z6]),(0,[z25,z2,z3,z21,z89,z6]),(0,[z866,z2,z3,z4,z5,z6]),(0,[z2,z3,z72,z5,z6,z261]),(0,[z867,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z358])],[(0,[z1,z2,z243,z3,z5,z36])],[(0,[z1,z284,z3,z471,z19,z6])],[(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z20,z534,z3,z5,z6]),(0,[z1,z2,z3,z5,z183,z41]),(0,[z551,z10,z1,z2,z5,z6]),(0,[z108,z1,z3,z5,z175,z6]),(0,[z10,z1,z2,z3,z5,z169])],[(0,[z1,z2,z869,z3,z5,z6]),(0,[z1,z2,z3,z870,z5,z6]),(0,[z1,z3,z21,z5,z6,z871]),(0,[z340,z1,z2,z110,z5,z64]),(0,[z7,z1,z2,z3,z274,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z5,z6,z261])],[(0,[z1,z872,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z873,z6])],[(0,[z164,z2,z56,z15,z5,z6]),(0,[z10,z2,z3,z492,z5,z6]),(0,[z1,z2,z3,z5,z874,z6]),(0,[z1,z284,z3,z4,z610,z6]),(0,[z69,z1,z3,z5,z175,z416]),(0,[z10,z1,z2,z3,z5,z875])],[(0,[z7,z17,z2,z33,z5,z6]),(0,[z1,z2,z476,z3,z4,z272]),(0,[z1,z2,z3,z5,z6,z876]),(0,[z48,z10,z2,z3,z5,z6]),(0,[z1,z2,z3,z293,z5,z6])],[(0,[z1,z2,z3,z877,z5,z6]),(0,[z1,z878,z2,z3,z5,z6]),(0,[z114,z2,z3,z21,z5,z133]),(0,[z1,z2,z3,z5,z879,z6]),(0,[z128,z159,z3,z4,z5,z6])],[(0,[z10,z1,z2,z476,z3,z5]),(0,[z1,z412,z2,z3,z5,z6])],[(0,[z1,z880,z2,z3,z5,z6]),(0,[z2,z33,z4,z636,z5,z6]),(1,[z2,z869,z3,z5,z6]),(0,[z2,z3,z4,z5,z881,z6]),(0,[z1,z2,z3,z5,z882,z6]),(0,[z1,z2,z3,z158,z5,z355]),(0,[z883,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z21,z5,z271,z6]),(0,[z52,z1,z2,z3,z5,z884]),(0,[z7,z1,z2,z3,z619,z6])],[(0,[z52,z1,z2,z3,z5,z885])],[(0,[z1,z2,z3,z886,z5,z6]),(0,[z78,z10,z2,z3,z5,z79]),(0,[z1,z2,z3,z887,z5,z6]),(0,[z139,z1,z2,z67,z5,z6]),(0,[z421,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z888]),(0,[z889,z1,z2,z3,z5,z6])],[(0,[z1,z2,z890,z3,z4,z5]),(0,[z1,z2,z3,z4,z891,z6]),(0,[z1,z2,z3,z892,z5,z6]),(0,[z1,z3,z4,z5,z358,z549])],[(0,[z122,z1,z428,z58,z5,z6]),(0,[z1,z23,z2,z3,z5,z6])],[(0,[z52,z1,z2,z115,z3,z5]),(0,[z1,z2,z4,z6,z893,z160])],[(0,[z1,z3,z4,z894,z5,z6]),(0,[z1,z2,z3,z895,z5,z6])],[],[(0,[z1,z896,z2,z3,z5,z6]),(0,[z867,z1,z3,z5,z6,z549])],[(0,[z1,z2,z3,z897,z5,z6]),(0,[z1,z392,z3,z58,z5,z6])],[(0,[z1,z898,z2,z3,z5,z6]),(0,[z90,z1,z3,z21,z61,z6])],[(0,[z2,z3,z21,z492,z5,z6]),(0,[z1,z2,z3,z899,z5,z6])],[(0,[z1,z2,z3,z5,z169,z41]),(0,[z900,z2,z3,z4,z5,z6])],[(0,[z75,z2,z33,z4,z5,z6]),(0,[z1,z8,z3,z15,z5,z37])],[(0,[z1,z2,z3,z901,z5,z6]),(0,[z1,z902,z2,z3,z5,z6]),(0,[z83,z1,z2,z3,z126,z6]),(0,[z903,z1,z2,z3,z5,z6]),(0,[z1,z196,z3,z119,z5,z6]),(0,[z90,z1,z196,z3,z5,z6])],[(0,[z1,z2,z3,z134,z5,z6]),(0,[z52,z1,z3,z789,z5,z6]),(0,[z1,z20,z904,z2,z3,z5]),(0,[z1,z905,z2,z3,z5,z6]),(0,[z2,z3,z5,z6,z906,z170])]],
   [[(0,[z1,z20,z2,z127,z104,z6]),(0,[z90,z1,z684,z3,z4,z6]),(0,[z1,z2,z3,z907,z5,z6]),(0,[z48,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z11,z199]),(0,[z717,z7,z2,z3,z5,z6]),(0,[z205,z1,z2,z3,z15,z6])],[(0,[z1,z2,z3,z908,z5,z6])],[(0,[z1,z2,z3,z145,z5,z6]),(0,[z152,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z301,z5,z6]),(0,[z1,z2,z3,z5,z6,z909])],[],[(0,[z696,z1,z20,z3,z5,z6]),(0,[z1,z2,z3,z5,z910,z6]),(0,[z1,z28,z3,z447,z5,z6]),(0,[z1,z2,z3,z15,z11,z150])],[(0,[z1,z2,z347,z21,z5,z6]),(0,[z911,z1,z2,z3,z5,z6])],[(0,[z912,z1,z2,z3,z5,z6]),(0,[z78,z2,z3,z15,z5,z79])],[(0,[z73,z10,z86,z3,z5,z6]),(0,[z1,z913,z3,z4,z5,z6]),(0,[z48,z20,z2,z3,z5,z6])],[],[(0,[z52,z1,z417,z3,z5,z6])],[(0,[z914,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z189]),(0,[z1,z412,z2,z3,z11,z150])],[(0,[z1,z2,z3,z725,z5,z6]),(0,[z1,z20,z2,z3,z11,z150]),(0,[z10,z1,z2,z3,z5,z915])],[(0,[z122,z448,z4,z58,z5,z6]),(0,[z1,z2,z916,z3,z5,z6]),(0,[z917,z1,z2,z3,z21,z6])],[(0,[z1,z32,z2,z3,z5,z6]),(0,[z1,z2,z3,z918,z5,z6]),(0,[z78,z20,z2,z3,z5,z79]),(0,[z1,z20,z284,z3,z19,z6]),(0,[z2,z3,z293,z5,z6,z261])],[(0,[z164,z52,z2,z56,z5,z6]),(0,[z1,z3,z4,z5,z6,z919])],[(0,[z1,z2,z3,z4,z5,z920]),(0,[z769,z2,z3,z4,z5,z6]),(0,[z1,z196,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z303,z6]),(0,[z340,z1,z2,z252,z5,z64])]],
   [[(0,[z10,z1,z2,z473,z5,z6]),(0,[z128,z1,z3,z15,z5,z6]),(0,[z7,z1,z2,z127,z104,z6]),(0,[z921,z1,z2,z3,z5,z6])],[(0,[z1,z2,z922,z3,z5,z6]),(0,[z1,z923,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z924,z6])],[(0,[z1,z2,z3,z925,z5,z6]),(0,[z1,z2,z926,z4,z5,z6]),(0,[z927,z1,z2,z3,z5,z6]),(0,[z784,z1,z2,z3,z5,z6]),(0,[z371,z48,z2,z3,z5,z6]),(0,[z148,z10,z1,z2,z70,z3]),(0,[z307,z1,z2,z473,z5,z6])],[(0,[z108,z1,z3,z53,z5,z6]),(0,[z1,z2,z928,z3,z5,z6])],[(0,[z1,z2,z3,z929,z5,z6]),(0,[z930,z1,z2,z3,z5,z6]),(0,[z10,z1,z2,z283,z5,z6]),(0,[z1,z2,z3,z931,z5,z6])],[(0,[z932,z1,z2,z3,z5,z6]),(0,[z74,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z884]),(0,[z90,z7,z1,z3,z61,z6]),(0,[z519,z2,z3,z43,z5,z6])],[(0,[z1,z2,z3,z4,z5,z885]),(0,[z74,z151,z2,z3,z5,z6]),(0,[z933,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z934,z6]),(0,[z1,z2,z70,z935,z3,z4])],[(0,[z164,z2,z42,z56,z5,z6]),(0,[z1,z936,z3,z4,z5,z6]),(0,[z937,z1,z2,z3,z5,z6]),(0,[z25,z7,z2,z3,z89,z6]),(0,[z1,z2,z938,z3,z4,z5]),(0,[z1,z2,z3,z21,z939,z6]),(0,[z1,z98,z3,z4,z5,z549])],[(0,[z1,z2,z3,z940,z5,z6]),(0,[z10,z151,z2,z3,z5,z6]),(0,[z1,z2,z3,z941,z5,z6])],[(0,[z1,z2,z942,z3,z4,z6]),(0,[z177,z943,z3,z4,z5,z6]),(0,[z96,z2,z93,z3,z5,z6]),(0,[z96,z2,z3,z5,z179,z6]),(0,[z1,z2,z3,z5,z944,z6]),(0,[z151,z2,z3,z4,z5,z169])],[(0,[z1,z2,z3,z945,z5,z6]),(0,[z1,z946,z2,z3,z5,z6]),(0,[z1,z2,z3,z947,z5,z6]),(0,[z948,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z949,z5,z6])],[(0,[z1,z2,z950,z3,z4,z5]),(0,[z1,z2,z3,z951,z5,z6]),(0,[z952,z2,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z5,z355]),(0,[z71,z1,z2,z127,z104,z6]),(0,[z1,z2,z63,z495,z5,z99]),(0,[z7,z1,z2,z3,z11,z150])],[(0,[z953,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z643]),(0,[z1,z2,z649,z21,z5,z6]),(0,[z1,z2,z3,z954,z5,z6])],[(0,[z10,z1,z2,z55,z3,z5]),(0,[z1,z955,z3,z4,z5,z6]),(0,[z7,z1,z284,z3,z19,z6]),(0,[z3,z4,z5,z6,z261,z549])],[(0,[z164,z2,z714,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z261]),(0,[z956,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z957,z6]),(0,[z7,z159,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z958])],[(0,[z1,z2,z3,z959,z5,z6]),(0,[z90,z108,z1,z3,z5,z6]),(0,[z90,z545,z1,z2,z3,z6]),(0,[z1,z2,z960,z3,z21,z5]),(0,[z1,z961,z2,z3,z5,z6])]],
   [[(0,[z164,z2,z3,z60,z5,z6]),(0,[z1,z962,z2,z3,z5,z6])],[(0,[z1,z20,z227,z3,z5,z6]),(0,[z1,z2,z3,z963,z5,z6]),(0,[z964,z1,z2,z3,z5,z6]),(0,[z965,z2,z3,z21,z5,z6]),(0,[z1,z2,z98,z3,z293,z5]),(0,[z1,z2,z3,z4,z5,z966])],[(0,[z1,z2,z967,z3,z5,z6]),(0,[z1,z2,z3,z968,z5,z6])],[(0,[z88,z2,z3,z4,z235,z6]),(0,[z1,z2,z3,z969,z5,z6]),(0,[z52,z1,z2,z725,z5,z6]),(1,[z1,z3,z4,z5,z758])],[(0,[z1,z2,z3,z5,z970,z6]),(0,[z52,z1,z3,z700,z5,z6])],[(0,[z971,z1,z2,z3,z5,z6]),(0,[z90,z1,z20,z3,z61,z6]),(0,[z1,z2,z3,z4,z972,z6]),(0,[z7,z737,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z263,z6])],[(0,[z122,z83,z1,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z973]),(0,[z1,z2,z3,z5,z6,z974]),(0,[z52,z2,z3,z5,z6,z59]),(0,[z1,z2,z3,z15,z5,z358])],[(0,[z1,z2,z3,z823,z5,z6]),(0,[z1,z2,z3,z975,z5,z6]),(0,[z52,z1,z3,z13,z5,z6]),(0,[z128,z10,z1,z3,z5,z6])],[(0,[z1,z2,z3,z976,z5,z6]),(0,[z1,z2,z3,z977,z5,z6]),(0,[z10,z1,z978,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z979]),(0,[z1,z2,z3,z26,z5,z6]),(0,[z980,z1,z2,z3,z5,z6])],[(0,[z981,z1,z2,z3,z4,z6]),(0,[z982,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z79,z712]),(0,[z1,z2,z3,z293,z5,z358]),(1,[z1,z2,z3,z5,z983])],[(0,[z1,z2,z3,z15,z5,z6]),(0,[z1,z2,z3,z984,z5,z6])],[(0,[z985,z1,z2,z3,z5,z6]),(0,[z986,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z987,z6]),(0,[z1,z20,z2,z3,z5,z358]),(0,[z1,z2,z3,z988,z5,z6])],[(0,[z1,z2,z3,z989,z5,z6]),(0,[z1,z2,z3,z4,z767,z6]),(0,[z448,z2,z3,z21,z5,z6]),(0,[z990,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z367,z6]),(0,[z7,z1,z2,z3,z228,z6]),(0,[z52,z152,z2,z3,z5,z6]),(0,[z1,z2,z3,z991,z5,z6]),(0,[z10,z1,z2,z3,z5,z992]),(0,[z1,z993,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z994]),(0,[z71,z737,z2,z3,z5,z6]),(0,[z81,z7,z1,z2,z6,z160])],[(0,[z1,z2,z3,z5,z6,z995]),(0,[z1,z2,z3,z996,z5,z6]),(0,[z1,z2,z3,z997,z5,z6]),(0,[z122,z1,z21,z58,z5,z6]),(0,[z52,z998,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z682]),(0,[z442,z1,z2,z570,z3,z5])],[(0,[z1,z20,z2,z3,z5,z6]),(0,[z52,z1,z348,z3,z5,z6]),(0,[z1,z999,z3,z21,z5,z6]),(0,[z10,z151,z2,z3,z5,z355]),(0,[z1,z2,z243,z3,z5,z106])],[(0,[z1,z2,z3,z77,z5,z6]),(0,[z108,z1,z3,z58,z5,z6])],[(0,[z52,z1,z2,z3,z5,z1000]),(0,[z1,z1001,z2,z3,z5,z6]),(0,[z1,z2,z127,z4,z6,z893])],[(0,[z10,z1,z2,z526,z5,z6]),(1,[z2,z3,z4,z767,z6]),(0,[z90,z421,z1,z3,z61,z6]),(0,[z10,z785,z2,z3,z5,z6]),(0,[z1002,z1,z2,z3,z5,z6])],[(0,[z1003,z1,z2,z3,z5,z6]),(0,[z52,z1,z2,z1004,z5,z6]),(0,[z1,z2,z3,z1005,z5,z6])],[(0,[z1006,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1007]),(0,[z1,z290,z2,z476,z3,z5]),(0,[z1,z20,z23,z3,z5,z6]),(0,[z545,z1,z2,z3,z6,z189])],[(0,[z1,z2,z3,z1008,z5,z6]),(0,[z2,z3,z4,z5,z79,z578]),(0,[z1,z2,z3,z1009,z5,z6]),(0,[z1,z2,z1010,z3,z5,z6]),(0,[z460,z1,z2,z3,z459,z6]),(0,[z1,z1011,z2,z3,z21,z5]),(0,[z1012,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1013,z5,z6]),(0,[z7,z1,z2,z3,z5,z856]),(0,[z1,z1014,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z1015,z6]),(0,[z96,z2,z869,z3,z5,z6]),(0,[z1016,z1,z2,z3,z5,z6])],[(0,[z177,z288,z3,z142,z5,z6]),(0,[z1,z3,z1017,z4,z5,z6]),(0,[z1,z4,z894,z58,z5,z6]),(0,[z1,z3,z789,z53,z5,z6]),(0,[z545,z1,z2,z3,z6,z328]),(0,[z1,z2,z3,z4,z5,z1018]),(0,[z7,z1,z2,z3,z15,z6])],[(0,[z1,z1019,z3,z4,z5,z6]),(0,[z826,z2,z3,z4,z5,z6]),(0,[z182,z1,z2,z3,z5,z264]),(0,[z1,z2,z63,z4,z5,z966])],[(0,[z1,z2,z4,z894,z5,z6]),(0,[z484,z1,z2,z3,z5,z183]),(0,[z769,z10,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z358]),(0,[z1,z2,z3,z5,z6,z983])],[(0,[z598,z10,z1,z2,z5,z6]),(0,[z105,z998,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z498])],[(0,[z1,z2,z3,z126,z272,z6]),(0,[z2,z1020,z3,z4,z5,z6]),(0,[z1,z2,z3,z321,z5,z6])]],
   [[(0,[z1,z2,z55,z3,z4,z5]),(0,[z1,z2,z3,z1021,z5,z6]),(0,[z122,z1,z476,z4,z58,z5]),(0,[z139,z769,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z416]),(0,[z81,z1,z20,z2,z6,z160])],[(0,[z1,z2,z3,z1022,z5,z6]),(0,[z1,z2,z3,z1023,z5,z6]),(0,[z105,z1,z2,z3,z5,z1000]),(0,[z1024,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z842,z5])],[(0,[z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1025,z5,z6]),(0,[z1,z2,z3,z4,z5,z713]),(0,[z1026,z2,z3,z4,z5,z6])],[(0,[z52,z1,z3,z149,z5,z6]),(0,[z1027,z1,z2,z3,z4,z6]),(0,[z105,z1,z2,z1004,z5,z6]),(0,[z828,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z104,z6,z893])],[(0,[z7,z1,z294,z2,z3,z5]),(0,[z1,z2,z3,z1028,z5,z6]),(0,[z1,z1029,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z1030]),(0,[z152,z2,z3,z15,z5,z6])],[(0,[z1031,z1,z2,z3,z5,z6]),(0,[z340,z1,z2,z4,z5,z557])],[(0,[z1,z20,z3,z5,z6,z549]),(0,[z1,z2,z3,z4,z5,z355])],[(0,[z1,z2,z3,z4,z5,z1032]),(0,[z1,z2,z3,z1033,z5,z6]),(0,[z52,z1,z163,z3,z5,z6]),(0,[z1,z2,z127,z4,z569,z6]),(0,[z1,z1034,z2,z3,z5,z6])],[(0,[z1,z2,z115,z3,z4,z272]),(0,[z10,z1,z2,z312,z5,z6])],[(0,[z1,z2,z3,z1035,z4,z6]),(0,[z48,z10,z2,z3,z5,z355])],[(0,[z1,z2,z3,z1036,z5,z6]),(0,[z340,z1,z2,z4,z5,z64])],[(0,[z48,z2,z57,z3,z5,z6]),(0,[z1,z1037,z2,z3,z5,z6]),(0,[z152,z20,z2,z3,z5,z6])],[(0,[z1,z2,z476,z3,z4,z5]),(0,[z1038,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1039,z5,z6]),(0,[z1038,z83,z1,z2,z3,z6]),(0,[z1,z1040,z2,z3,z5,z6]),(0,[z1,z20,z2,z3,z5,z355])],[(0,[z52,z177,z288,z3,z5,z6]),(0,[z1,z294,z20,z2,z3,z5]),(0,[z52,z1,z625,z3,z5,z6]),(0,[z1,z284,z2,z3,z38,z6]),(0,[z71,z1,z2,z3,z5,z6]),(0,[z298,z1,z2,z3,z5,z169])],[(0,[z7,z1,z2,z3,z129,z6])],[(0,[z48,z2,z3,z42,z5,z6]),(0,[z1041,z1,z2,z3,z5,z6]),(0,[z784,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1042]),(0,[z1,z2,z3,z1043,z5,z6]),(0,[z91,z48,z10,z2,z5,z6])],[(0,[z88,z10,z2,z3,z235,z6]),(0,[z90,z1,z3,z245,z61,z6])],[(0,[z74,z2,z869,z3,z5,z6]),(0,[z81,z1,z2,z21,z6,z160])],[(0,[z1044,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z3,z6,z125]),(0,[z90,z1,z3,z4,z631,z6]),(0,[z90,z52,z1,z3,z61,z6]),(0,[z90,z1,z392,z3,z5,z6]),(0,[z1,z1045,z2,z3,z5,z6]),(0,[z1,z2,z3,z6,z836,z189]),(0,[z1,z2,z3,z4,z6,z836])],[(0,[z1,z1046,z2,z3,z5,z6]),(0,[z1,z2,z1047,z3,z5,z6])],[(0,[z1048,z1,z2,z3,z5,z6]),(0,[z139,z1,z2,z3,z5,z6]),(0,[z1049,z1,z2,z3,z5,z6]),(0,[z1,z217,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1050,z6])],[(0,[z1051,z1,z2,z3,z5,z6]),(0,[z1,z2,z21,z5,z6,z530]),(0,[z7,z1,z3,z5,z6,z549]),(0,[z1,z2,z3,z1052,z5,z6])],[(0,[z1,z2,z3,z1053,z5,z6]),(0,[z1,z2,z102,z21,z5,z6]),(0,[z1,z2,z3,z1054,z5,z6])],[(0,[z288,z943,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1055]),(0,[z1,z2,z1056,z3,z21,z5])],[(0,[z1,z2,z4,z5,z1057,z6]),(0,[z1,z294,z2,z3,z4,z5]),(0,[z1,z2,z3,z1058,z5,z6]),(0,[z122,z1,z115,z4,z58,z5]),(0,[z1,z2,z3,z4,z5,z1000]),(0,[z1,z2,z243,z3,z5,z45])],[(0,[z1059,z1,z2,z3,z5,z6]),(0,[z597,z7,z1,z2,z3,z6]),(0,[z1,z284,z3,z4,z19,z6]),(0,[z69,z1,z3,z157,z5,z175]),(0,[z1060,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1061,z6]),(0,[z1,z2,z3,z1062,z5,z6]),(0,[z114,z627,z2,z3,z4,z5]),(0,[z1,z2,z3,z1063,z5,z6]),(0,[z90,z1,z296,z3,z4,z6]),(0,[z1,z3,z21,z5,z6,z549])],[(0,[z73,z86,z3,z21,z5,z6]),(0,[z708,z1,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z355]),(0,[z1,z1064,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z893]),(0,[z1,z2,z473,z104,z5,z6])],[(0,[z1065,z1,z2,z3,z5,z6]),(0,[z1,z2,z1066,z3,z5,z170])],[(0,[z1067,z1,z2,z4,z5,z6]),(0,[z1,z2,z301,z5,z6,z160]),(0,[z81,z1,z2,z4,z6,z893])],[(0,[z1,z2,z3,z4,z5,z1068]),(0,[z69,z1,z3,z4,z592,z5]),(0,[z2,z3,z15,z5,z6,z261])]],
   [[(0,[z90,z1,z2,z3,z38,z6]),(0,[z1069,z1,z2,z3,z5,z6])],[(0,[z448,z7,z2,z3,z5,z6]),(0,[z83,z1,z2,z476,z3,z4])],[(0,[z831,z1,z2,z3,z5,z6]),(0,[z10,z1,z728,z3,z5,z6])],[(0,[z2,z33,z714,z4,z5,z6]),(0,[z1,z20,z2,z115,z3,z5]),(0,[z2,z3,z4,z5,z6,z1070])],[(0,[z17,z621,z2,z33,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z1072,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z778])],[(0,[z1,z2,z3,z1073,z5,z6]),(0,[z88,z2,z3,z15,z235,z6]),(0,[z1,z1074,z2,z3,z5,z6]),(0,[z52,z448,z2,z3,z5,z6]),(0,[z1,z2,z115,z3,z4,z5]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z69,z1,z3,z21,z5,z175]),(0,[z1,z2,z98,z3,z72,z5]),(0,[z1,z2,z3,z5,z6,z1076]),(0,[z1,z2,z3,z1077,z5,z6])],[(0,[z1078,z1,z2,z3,z4,z5]),(0,[z122,z1,z2,z134,z5,z6]),(0,[z83,z7,z1,z2,z3,z6]),(0,[z1,z3,z21,z5,z6,z865]),(0,[z10,z1,z2,z98,z3,z5]),(0,[z340,z10,z1,z2,z5,z64]),(0,[z1,z2,z3,z252,z5,z45])],[(0,[z2,z33,z4,z5,z6,z331]),(0,[z1079,z1,z2,z3,z5,z6]),(0,[z1,z2,z1080,z3,z5,z6])],[(0,[z470,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z787]),(0,[z7,z1,z2,z3,z5,z920])],[(0,[z1,z2,z1081,z3,z4,z5]),(0,[z1,z2,z3,z1082,z5,z6]),(0,[z122,z1,z2,z301,z5,z6]),(0,[z1,z2,z3,z11,z263,z150])],[(0,[z10,z1,z2,z3,z272,z6]),(0,[z1,z284,z2,z3,z459,z6]),(0,[z1,z20,z335,z3,z5,z6]),(0,[z151,z392,z2,z3,z5,z6]),(0,[z1,z978,z3,z4,z5,z6])],[(0,[z111,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z310,z5,z6]),(0,[z1,z2,z3,z4,z1083,z6]),(0,[z448,z2,z3,z4,z272,z6]),(0,[z1084,z1,z2,z3,z5,z6])],[(0,[z88,z20,z2,z3,z235,z6]),(0,[z1,z2,z3,z1085,z5,z6]),(0,[z1086,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z63,z5,z99]),(0,[z1,z2,z1087,z3,z5,z6]),(0,[z1088,z2,z3,z4,z5,z6]),(0,[z1,z23,z3,z19,z5,z6]),(0,[z1089,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z983,z41])],[(0,[z1,z2,z3,z4,z5,z1090]),(0,[z1,z20,z3,z789,z5,z6]),(0,[z1,z20,z3,z5,z6,z624]),(0,[z1091,z1,z2,z3,z5,z6]),(0,[z743,z2,z3,z4,z5,z6]),(0,[z48,z139,z2,z3,z5,z6]),(0,[z1,z2,z127,z49,z104,z6])],[(0,[z81,z52,z1,z2,z6,z160]),(0,[z1092,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1093,z5,z6]),(0,[z52,z1,z2,z3,z5,z169]),(0,[z545,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z1094,z6]),(0,[z1,z1095,z2,z3,z5,z6]),(0,[z122,z4,z492,z58,z5,z6])],[(0,[z315,z1,z2,z21,z5,z6])],[(0,[z114,z2,z327,z3,z4,z5]),(0,[z1,z2,z63,z562,z4,z5])],[(0,[z52,z2,z3,z492,z5,z6]),(0,[z7,z1,z2,z115,z3,z5]),(0,[z105,z1,z2,z725,z5,z6]),(0,[z1,z2,z3,z1096,z5,z6]),(0,[z1,z2,z103,z5,z6,z170]),(0,[z1,z1097,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1098,z5,z6]),(0,[z1,z2,z3,z5,z1099,z6])],[(0,[z1100,z1,z2,z3,z5,z6]),(0,[z1,z2,z1101,z3,z5,z6]),(0,[z1102,z1,z2,z3,z5,z6])],[(0,[z1103,z1,z2,z3,z5,z6]),(0,[z83,z1,z20,z2,z3,z6]),(0,[z1,z2,z3,z4,z1104,z6]),(0,[z1,z2,z4,z5,z966,z64])],[(0,[z1,z2,z3,z1105,z5,z6]),(0,[z1,z2,z3,z1106,z5,z6]),(0,[z1,z2,z3,z1107,z5,z6]),(0,[z1,z8,z3,z4,z5,z758])],[(0,[z17,z2,z33,z4,z5,z6]),(0,[z1,z2,z55,z3,z15,z5]),(0,[z497,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z1108,z5,z6]),(0,[z1,z2,z63,z698,z4,z5]),(0,[z1,z2,z3,z1109,z5,z6])],[(0,[z1,z2,z3,z1110,z5,z6])],[(0,[z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z5,z1111,z6])],[],[(0,[z1,z2,z1112,z3,z5,z6]),(0,[z1,z2,z3,z5,z1113,z6]),(0,[z105,z90,z1,z3,z61,z6]),(0,[z2,z3,z4,z5,z358,z261])],[(0,[z1,z1114,z2,z3,z5,z6]),(0,[z90,z1,z2,z3,z459,z6]),(0,[z1115,z1,z2,z3,z4,z5]),(0,[z1,z1116,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1117,z5,z6]),(0,[z1,z2,z3,z1118,z5,z6]),(0,[z1,z2,z3,z1119,z5,z6]),(0,[z298,z151,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1120]),(0,[z1,z2,z3,z1121,z5,z6])],[(0,[z1,z2,z3,z1122,z5,z6]),(0,[z1123,z2,z3,z21,z5,z6])]],
   [[(0,[z1,z2,z1004,z4,z5,z6]),(0,[z1124,z1,z2,z4,z5,z6]),(0,[z69,z7,z1,z3,z5,z175]),(0,[z1,z2,z3,z473,z5,z6]),(0,[z1,z2,z3,z158,z5,z169])],[(0,[z1,z2,z3,z4,z5,z1125]),(0,[z81,z1,z2,z72,z6,z160]),(0,[z1,z2,z935,z3,z4,z6])],[(0,[z83,z1,z2,z3,z4,z6]),(0,[z81,z1,z2,z473,z5,z6])],[(0,[z73,z943,z3,z4,z5,z6]),(0,[z1,z2,z3,z1126,z5,z6]),(0,[z1,z2,z3,z39,z103,z6]),(0,[z1127,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z15,z842,z5])],[(0,[z1,z2,z476,z3,z15,z5]),(0,[z146,z1,z2,z3,z38,z6]),(0,[z1026,z2,z3,z15,z5,z6]),(0,[z2,z3,z4,z5,z6,z906]),(0,[z1,z2,z1128,z3,z5,z6])],[(0,[z1129,z1,z2,z3,z5,z6]),(0,[z1130,z1,z2,z3,z5,z6]),(0,[z1,z2,z63,z4,z5,z99]),(0,[z1,z2,z3,z535,z5,z248])],[],[(0,[z1,z196,z3,z19,z5,z6]),(0,[z1,z1131,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1132,z5,z6]),(0,[z164,z2,z705,z4,z5,z6]),(0,[z2,z3,z4,z1133,z5,z6]),(0,[z1,z2,z1134,z3,z4,z5]),(0,[z1,z2,z3,z15,z5,z355]),(0,[z1,z1135,z2,z3,z5,z6])],[(0,[z177,z20,z288,z3,z5,z6]),(0,[z1,z2,z3,z1136,z5,z6]),(0,[z52,z88,z2,z3,z235,z6]),(0,[z151,z2,z3,z5,z6,z355])],[(0,[z1137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1138,z5,z6]),(0,[z1139,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1140,z5,z6]),(0,[z1,z2,z98,z3,z21,z5]),(0,[z1,z2,z3,z144,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1141]),(0,[z1,z2,z3,z252,z5,z41]),(0,[z340,z1,z2,z15,z5,z64])],[(0,[z1,z1142,z2,z3,z5,z6]),(0,[z1143,z1,z2,z3,z5,z6]),(0,[z1,z450,z2,z3,z459,z6]),(0,[z147,z1,z2,z3,z5,z106])],[(0,[z288,z3,z4,z270,z5,z6]),(0,[z1,z2,z3,z21,z272,z6]),(0,[z1,z2,z3,z5,z1144,z6]),(0,[z1,z2,z3,z1145,z5,z6]),(0,[z1146,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1147,z5,z6]),(0,[z1,z2,z3,z15,z195,z6]),(0,[z1,z2,z243,z3,z5,z169])]],
   [[(0,[z1,z2,z3,z4,z1148,z6]),(0,[z1,z2,z57,z3,z5,z355]),(0,[z460,z1,z2,z3,z5,z6]),(0,[z69,z1,z20,z3,z5,z175]),(0,[z1,z1149,z2,z3,z5,z6]),(0,[z1,z2,z3,z1150,z5,z6]),(0,[z148,z1,z2,z70,z3,z4])],[(0,[z1,z294,z2,z3,z15,z5]),(0,[z114,z2,z3,z60,z5,z133]),(0,[z10,z2,z3,z5,z6,z261]),(0,[z81,z1,z2,z391,z6,z160])],[(0,[z1,z2,z3,z1151,z5,z6]),(0,[z1,z2,z3,z5,z1152,z6])],[(0,[z1,z2,z3,z1153,z5,z6]),(0,[z1,z2,z21,z5,z655,z6]),(0,[z464,z151,z2,z3,z5,z6]),(0,[z1154,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z750]),(0,[z74,z333,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1018])],[(0,[z460,z1,z23,z3,z5,z6]),(0,[z7,z1,z2,z3,z51,z6]),(0,[z1,z2,z3,z15,z6,z836]),(0,[z1,z40,z2,z3,z5,z983])],[(0,[z1,z2,z3,z5,z1155,z6]),(0,[z448,z290,z2,z3,z5,z6]),(0,[z1,z2,z3,z1156,z5,z6]),(0,[z10,z1,z2,z67,z5,z6]),(0,[z998,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1157,z3,z4,z5]),(0,[z52,z1,z8,z3,z5,z37]),(0,[z1,z483,z2,z3,z5,z242]),(0,[z1,z2,z3,z5,z1158,z6]),(0,[z105,z1,z163,z3,z5,z6])],[(0,[z1159,z1,z2,z3,z5,z6])],[(0,[z717,z2,z3,z4,z5,z6]),(0,[z1160,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z761,z6]),(0,[z1161,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1162,z5,z6]),(0,[z2,z3,z4,z5,z6,z1163])],[(0,[z1,z2,z1164,z3,z5,z6])],[(0,[z2,z3,z4,z767,z235,z6]),(0,[z139,z812,z2,z3,z5,z6]),(0,[z1,z1165,z2,z3,z5,z6]),(0,[z1,z284,z3,z15,z19,z6]),(0,[z1,z2,z3,z252,z5,z169])],[(0,[z1,z1166,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z353,z6]),(0,[z1,z2,z115,z3,z15,z5]),(0,[z52,z1,z135,z3,z5,z6]),(0,[z1,z2,z3,z1167,z5,z6])],[(0,[z1,z2,z63,z3,z60,z5])],[(0,[z1168,z1,z2,z3,z5,z6]),(0,[z1,z1169,z2,z3,z5,z6]),(0,[z71,z1,z2,z3,z5,z1018])]],
   [[(0,[z1,z2,z3,z1170,z5,z6]),(0,[z52,z151,z2,z3,z5,z6]),(0,[z2,z98,z3,z4,z5,z261]),(0,[z511,z1,z196,z3,z5,z6]),(0,[z1,z2,z935,z3,z4,z11])],[(0,[z1,z1171,z2,z3,z5,z6]),(0,[z7,z1,z2,z725,z5,z6])],[(0,[z1,z1172,z2,z3,z5,z6]),(0,[z1,z2,z3,z1173,z5,z6]),(0,[z1,z2,z544,z21,z5,z6]),(0,[z151,z2,z3,z21,z5,z6]),(0,[z1174,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z1175,z5,z6])],[(0,[z152,z2,z63,z3,z4,z5]),(0,[z1176,z1,z2,z3,z5,z6]),(0,[z71,z1,z2,z490,z5,z6])],[(0,[z83,z52,z1,z2,z3,z6]),(0,[z1,z904,z2,z3,z4,z5]),(0,[z91,z10,z151,z2,z5,z6]),(0,[z661,z1,z2,z3,z158,z6]),(0,[z1,z2,z3,z1177,z5,z6]),(0,[z7,z2,z3,z5,z6,z59]),(0,[z1,z2,z3,z5,z1178,z6])],[(0,[z88,z2,z3,z310,z235,z6]),(0,[z1,z2,z3,z1179,z5,z6])],[(0,[z1180,z1,z2,z3,z5,z6]),(0,[z1181,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z492,z272,z6]),(0,[z1,z2,z3,z5,z1182,z6]),(0,[z1,z2,z3,z1183,z5,z6]),(0,[z1184,z1,z2,z3,z5,z6])],[(0,[z1,z1185,z2,z3,z5,z6]),(0,[z1,z1186,z2,z3,z5,z6]),(0,[z1,z2,z3,z1187,z5,z6])],[(0,[z1188,z1,z2,z3,z5,z6]),(0,[z2,z33,z3,z60,z5,z6]),(0,[z1,z2,z3,z1189,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1190]),(0,[z52,z1,z605,z3,z5,z6]),(0,[z1,z2,z482,z21,z5,z6]),(0,[z1191,z2,z3,z4,z5,z6])],[(0,[z52,z1,z196,z3,z5,z6]),(0,[z71,z1,z2,z3,z5,z355]),(0,[z1,z1192,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1193,z5,z6]),(0,[z1,z2,z3,z1194,z5,z6]),(0,[z1,z2,z3,z1195,z5,z6]),(0,[z545,z1,z2,z3,z15,z6]),(0,[z10,z1,z2,z3,z5,z726]),(0,[z1,z40,z2,z3,z5,z543])],[(0,[z114,z2,z3,z188,z5,z133]),(0,[z48,z2,z3,z4,z5,z169]),(0,[z1,z2,z127,z4,z104,z6]),(0,[z7,z1,z2,z3,z6,z836]),(0,[z1,z2,z3,z5,z45,z248]),(0,[z1,z2,z3,z5,z1196,z6])],[(0,[z1,z2,z3,z97,z15,z6]),(0,[z10,z1,z2,z21,z5,z6]),(0,[z7,z152,z2,z3,z5,z6]),(0,[z1197,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1198]),(0,[z7,z1,z2,z3,z158,z6])],[(0,[z1,z20,z138,z3,z5,z6]),(0,[z7,z998,z2,z3,z5,z6])]],
   [[(0,[z177,z288,z3,z4,z5,z6]),(0,[z25,z2,z3,z4,z89,z6]),(0,[z560,z10,z1,z2,z5,z6]),(0,[z340,z2,z4,z5,z59,z64])],[(0,[z177,z10,z288,z3,z5,z6])],[(0,[z1,z2,z1199,z3,z4,z5]),(0,[z164,z20,z2,z56,z5,z6]),(0,[z1200,z2,z3,z4,z5,z6]),(0,[z1,z20,z3,z5,z6,z629]),(0,[z1,z2,z3,z1201,z5,z6]),(0,[z139,z1,z2,z3,z5,z355]),(0,[z1,z2,z3,z1202,z5,z6]),(0,[z7,z1,z2,z3,z5,z1000])],[(0,[z1203,z1,z2,z3,z5,z6]),(0,[z1204,z1,z2,z3,z5,z6]),(0,[z1,z290,z2,z3,z272,z6]),(0,[z1,z1205,z2,z3,z5,z6]),(0,[z1,z2,z3,z162,z38,z6]),(0,[z20,z2,z3,z5,z6,z59])],[(0,[z152,z2,z1164,z3,z5,z6]),(0,[z7,z1,z2,z1004,z5,z6])],[(0,[z91,z1,z2,z134,z5,z6]),(0,[z340,z152,z2,z4,z5,z64]),(0,[z1,z2,z3,z1206,z5,z6])],[(0,[z1207,z1,z2,z3,z5,z6])],[(0,[z1,z1208,z2,z3,z5,z6]),(0,[z105,z1,z196,z3,z5,z6])],[(0,[z52,z1,z3,z53,z5,z6]),(0,[z1,z2,z3,z103,z5,z6]),(0,[z1209,z1,z2,z3,z5,z6])],[(0,[z114,z2,z3,z4,z5,z133]),(0,[z52,z1,z2,z476,z3,z5]),(0,[z81,z1,z2,z98,z4,z160])],[(0,[z17,z2,z33,z15,z5,z6]),(0,[z1,z2,z3,z1210,z5,z6]),(0,[z83,z1,z2,z3,z15,z6]),(0,[z2,z3,z4,z1211,z5,z6]),(0,[z48,z392,z2,z3,z5,z6])],[(0,[z91,z10,z1,z2,z5,z6]),(0,[z48,z71,z2,z3,z5,z6]),(0,[z128,z3,z4,z5,z6,z261]),(0,[z152,z2,z3,z1175,z5,z6])],[(0,[z52,z1,z2,z3,z5,z1212]),(0,[z1,z2,z3,z38,z5,z6]),(0,[z212,z1,z2,z127,z104,z6])],[(0,[z200,z2,z57,z3,z5,z6]),(0,[z1,z1213,z3,z4,z5,z6])],[(0,[z1,z2,z3,z15,z491,z6]),(0,[z1,z2,z3,z5,z6,z1214]),(0,[z290,z2,z3,z492,z5,z6]),(0,[z1,z2,z18,z473,z5,z6]),(0,[z69,z52,z1,z3,z5,z175]),(0,[z1,z1215,z2,z3,z5,z6]),(0,[z10,z1,z2,z305,z5,z6])],[(0,[z1,z2,z3,z21,z5,z1216])]],
   [[(0,[z1,z2,z3,z158,z104,z6])],[(0,[z1217,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z650,z15,z6]),(0,[z1218,z2,z3,z4,z5,z6])],[(0,[z10,z151,z2,z3,z5,z169]),(0,[z1219,z7,z2,z3,z5,z6])],[(0,[z1220,z1,z2,z3,z5,z6]),(0,[z139,z1,z2,z3,z5,z884]),(0,[z1,z2,z3,z1221,z5,z6])],[(0,[z1,z2,z3,z1222,z5,z6]),(0,[z2,z3,z15,z5,z6,z906])],[(0,[z1,z2,z3,z1223,z5,z6]),(0,[z90,z1,z3,z4,z61,z6]),(0,[z1,z2,z3,z1224,z5,z6]),(0,[z159,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z5,z1225,z6]),(0,[z1226,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z21,z5,z355]),(0,[z717,z10,z2,z3,z5,z6]),(0,[z10,z1,z2,z127,z104,z6]),(0,[z1,z2,z63,z15,z5,z99])],[(0,[z96,z2,z57,z3,z5,z6])],[],[(0,[z1,z2,z3,z1227,z5,z6]),(0,[z148,z1,z2,z70,z3,z15])],[(0,[z7,z177,z288,z3,z5,z6]),(0,[z1,z2,z589,z21,z5,z6]),(0,[z340,z1,z2,z4,z5,z966])],[(0,[z96,z2,z3,z42,z5,z6]),(0,[z2,z3,z4,z89,z6,z137]),(0,[z1,z121,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1228,z5,z6]),(0,[z1,z1229,z2,z3,z5,z6]),(0,[z1,z2,z168,z3,z5,z45])],[(0,[z1,z2,z3,z1230,z5,z6]),(0,[z1,z1231,z2,z3,z5,z6]),(0,[z1,z2,z3,z126,z5,z6]),(0,[z1232,z1,z2,z3,z5,z6])],[(0,[z368,z1,z2,z3,z15,z6]),(0,[z122,z1,z617,z4,z5,z6]),(1,[z1,z3,z789,z5,z6]),(0,[z1,z284,z3,z19,z6,z498])]],
   [[(0,[z1,z2,z3,z4,z5,z758]),(0,[z1233,z1,z2,z3,z5,z6])],[(0,[z1,z3,z4,z766,z61,z6])],[(0,[z1,z143,z2,z3,z5,z6]),(0,[z1,z2,z277,z21,z5,z6]),(0,[z1,z2,z3,z1234,z5,z6])],[(0,[z1235,z1,z2,z3,z5,z6])],[(0,[z1236,z1,z2,z3,z5,z6]),(0,[z1,z2,z1237,z3,z5,z6]),(0,[z1,z392,z3,z119,z5,z6]),(0,[z10,z1,z284,z3,z19,z6])],[(0,[z52,z114,z2,z3,z5,z133]),(0,[z1,z1238,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1239])],[(0,[z52,z1,z2,z3,z5,z915])],[(0,[z1,z2,z3,z4,z5,z169]),(0,[z1,z385,z2,z3,z5,z41]),(0,[z1191,z10,z2,z3,z5,z6])],[(0,[z1240,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z1241,z6])],[(0,[z1,z2,z3,z1242,z5,z6]),(0,[z1,z2,z3,z1243,z5,z6]),(0,[z164,z2,z309,z4,z5,z6]),(0,[z1244,z1,z2,z3,z5,z6]),(0,[z1245,z1,z2,z3,z5,z6])],[(0,[z164,z10,z2,z56,z5,z6]),(0,[z1,z2,z3,z1246,z5,z6]),(0,[z1,z20,z2,z63,z5,z99]),(0,[z1247,z1,z2,z3,z5,z6]),(0,[z48,z10,z2,z3,z5,z169])],[(0,[z108,z1,z28,z3,z5,z6]),(0,[z52,z1,z3,z5,z6,z555]),(0,[z1,z2,z3,z4,z5,z875]),(0,[z148,z1,z2,z3,z4,z140]),(0,[z148,z1,z2,z70,z3,z410])],[(0,[z1,z2,z3,z4,z5,z992]),(0,[z1,z2,z3,z5,z1248,z6]),(0,[z10,z737,z2,z3,z5,z6])],[(0,[z164,z2,z56,z21,z5,z6]),(0,[z1,z20,z2,z3,z5,z169]),(0,[z139,z1,z417,z3,z5,z6]),(0,[z1249,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1250,z5,z6]),(0,[z1,z2,z1251,z3,z4,z5]),(0,[z1,z20,z3,z5,z299,z6]),(0,[z784,z1,z2,z102,z5,z6])],[(0,[z1,z2,z3,z1252,z5,z6]),(0,[z1,z3,z4,z5,z766,z6]),(0,[z1,z2,z3,z1253,z5,z6])]],
   [[(0,[z88,z545,z1,z2,z3,z6]),(0,[z1,z2,z3,z1254,z5,z6]),(0,[z1255,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1256,z5,z6]),(0,[z91,z784,z1,z2,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1212]),(0,[z1,z2,z3,z1257,z5,z6]),(0,[z1,z2,z3,z224,z5,z6]),(0,[z1,z2,z1258,z3,z5,z6])],[(0,[z7,z1,z2,z3,z424,z6]),(0,[z1,z2,z63,z4,z5,z655])],[(0,[z1,z2,z3,z1259,z5,z6]),(0,[z122,z1,z126,z58,z5,z6]),(0,[z1,z2,z850,z3,z21,z5]),(0,[z1,z2,z3,z4,z939,z6]),(0,[z1,z2,z3,z5,z6,z1260])],[(0,[z1,z2,z3,z1261,z5,z6]),(0,[z2,z3,z21,z5,z6,z261])],[(0,[z1,z2,z3,z1262,z5,z6]),(0,[z1,z1263,z2,z3,z5,z6]),(0,[z1,z392,z2,z3,z5,z6]),(0,[z52,z1,z332,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1264]),(0,[z1,z2,z3,z1265,z5,z6]),(0,[z1266,z1,z2,z3,z5,z6]),(0,[z1,z121,z2,z3,z5,z355])],[(0,[z1,z2,z3,z1267,z5,z6]),(0,[z1,z2,z1268,z3,z4,z5]),(0,[z2,z1269,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1270,z5,z6]),(0,[z52,z1,z2,z55,z3,z5]),(0,[z1,z2,z3,z1271,z5,z6])],[(0,[z1,z2,z3,z5,z1272,z6]),(0,[z1,z2,z3,z1273,z5,z6])],[(0,[z1274,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1275,z5,z6]),(0,[z7,z1,z2,z63,z5,z99])],[(0,[z2,z3,z4,z5,z1276,z6])],[(0,[z2,z943,z3,z4,z5,z6]),(0,[z1,z2,z3,z1277,z5,z6]),(0,[z17,z10,z2,z33,z5,z6]),(0,[z148,z1,z2,z935,z3,z4])],[(0,[z1,z2,z3,z234,z5,z6]),(0,[z1,z3,z4,z5,z175,z758]),(0,[z965,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z169])],[(0,[z139,z1,z2,z301,z5,z6]),(0,[z52,z1,z2,z98,z3,z5]),(0,[z212,z1,z2,z3,z5,z6]),(0,[z1,z2,z127,z15,z104,z6])],[(0,[z1,z2,z3,z1278,z5,z6]),(0,[z1,z1279,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1280]),(0,[z52,z736,z2,z3,z5,z6]),(0,[z1,z8,z3,z21,z5,z37]),(0,[z1281,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z943,z3,z4,z5,z6]),(0,[z2,z3,z126,z492,z5,z6])],[(0,[z7,z2,z3,z492,z5,z6]),(0,[z83,z1,z290,z2,z3,z6]),(0,[z1,z2,z3,z1282,z5,z6])],[(0,[z177,z288,z3,z15,z5,z6]),(0,[z1,z1283,z2,z3,z5,z6]),(0,[z25,z2,z3,z15,z89,z6]),(0,[z1,z2,z1284,z3,z5,z6]),(0,[z52,z1,z2,z3,z272,z6]),(0,[z52,z1,z701,z3,z5,z6]),(0,[z48,z2,z3,z21,z5,z6])],[(0,[z52,z25,z2,z3,z89,z6]),(0,[z122,z1,z58,z15,z5,z6]),(1,[z1,z2,z725,z5,z6]),(0,[z7,z1,z2,z3,z400,z6]),(0,[z1285,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1286,z5,z6])],[(0,[z10,z1,z2,z3,z5,z741]),(0,[z1,z2,z3,z1287,z5,z6])],[(0,[z1288,z1,z2,z3,z5,z6]),(0,[z159,z2,z3,z72,z5,z6])],[(0,[z1,z2,z3,z1289,z5,z6]),(0,[z122,z7,z1,z58,z5,z6]),(0,[z1,z2,z3,z5,z1290,z6]),(0,[z1,z2,z3,z21,z11,z150])],[(1,[z943,z3,z4,z5,z6]),(0,[z1,z1291,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z1292,z6]),(0,[z2,z3,z4,z5,z1293,z6])],[(0,[z1,z2,z3,z4,z5,z1294]),(0,[z78,z2,z3,z21,z5,z79])],[(0,[z10,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1295,z5,z6]),(0,[z25,z20,z2,z3,z89,z6]),(0,[z1,z2,z3,z5,z6,z1296])],[(0,[z448,z2,z3,z4,z5,z6]),(0,[z403,z52,z1,z3,z5,z6]),(0,[z25,z2,z3,z77,z89,z6]),(0,[z148,z1,z2,z70,z3,z144])],[(0,[z164,z294,z2,z3,z4,z5]),(0,[z10,z1,z294,z2,z3,z5]),(0,[z114,z2,z3,z15,z5,z133]),(0,[z1,z2,z3,z4,z5,z915])],[(0,[z122,z1,z4,z272,z58,z6]),(0,[z1,z2,z3,z21,z811,z6]),(0,[z71,z1,z2,z3,z158,z6])],[(0,[z1,z2,z3,z1297,z5,z6]),(0,[z73,z7,z86,z3,z5,z6])],[(0,[z1298,z2,z3,z4,z5,z6]),(0,[z1,z999,z3,z4,z5,z6]),(0,[z1299,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z6,z836])],[(0,[z1,z2,z3,z4,z5,z1300]),(0,[z2,z869,z3,z165,z5,z6]),(0,[z52,z1,z392,z3,z5,z6]),(0,[z1,z2,z3,z5,z1301,z6]),(0,[z1,z2,z3,z1302,z5,z6])]],
   [[(0,[z20,z2,z3,z492,z5,z6]),(0,[z2,z3,z4,z5,z6,z806]),(0,[z1,z2,z3,z1303,z5,z6])],[(0,[z1304,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1305,z5,z6])],[(0,[z114,z20,z2,z3,z5,z133]),(0,[z1,z2,z3,z1306,z5,z6]),(0,[z1,z2,z3,z5,z6,z1307]),(0,[z128,z1,z3,z21,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1308]),(0,[z1,z1309,z2,z3,z5,z6]),(0,[z164,z2,z55,z56,z4,z5])],[(0,[z1,z2,z3,z153,z5,z6]),(0,[z114,z2,z3,z4,z5,z712]),(0,[z1310,z1,z2,z3,z5,z6]),(0,[z1,z2,z1066,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1311,z6]),(0,[z1,z20,z8,z3,z5,z37])],[(0,[z1,z2,z3,z1312,z5,z6]),(0,[z122,z1,z20,z58,z5,z6]),(0,[z2,z3,z492,z15,z5,z6]),(0,[z917,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z6,z170])],[(0,[z17,z20,z2,z33,z5,z6]),(0,[z1,z2,z3,z1313,z5,z6]),(0,[z1314,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1315,z5,z6]),(0,[z90,z1,z3,z15,z61,z6]),(0,[z1,z8,z269,z3,z4,z5]),(0,[z1,z2,z3,z158,z6,z160]),(0,[z81,z1,z2,z5,z6,z170])],[(0,[z1,z2,z21,z134,z5,z6]),(0,[z1,z3,z5,z6,z549,z752]),(1,[z1,z2,z4,z5,z966])],[(0,[z151,z2,z3,z5,z6,z41])],[(0,[z1,z2,z3,z1316,z5,z6]),(0,[z1,z2,z3,z5,z45,z983])],[(0,[z73,z233,z86,z3,z5,z6]),(0,[z88,z143,z2,z3,z235,z6])],[(0,[z1317,z1,z2,z3,z4,z6]),(0,[z1318,z1,z2,z3,z4,z5]),(0,[z1319,z1,z2,z3,z5,z6]),(0,[z1,z1320,z2,z3,z5,z6]),(0,[z1,z2,z3,z1321,z5,z6])],[(0,[z1,z1322,z2,z3,z5,z6]),(0,[z192,z1,z2,z301,z5,z6]),(0,[z1323,z2,z3,z4,z5,z6]),(0,[z1,z2,z1324,z3,z5,z6])],[(0,[z1,z2,z3,z1325,z5,z6]),(0,[z340,z1,z2,z194,z4,z5]),(0,[z122,z1,z4,z894,z5,z6]),(0,[z1,z2,z3,z1326,z5,z6]),(0,[z148,z1,z2,z70,z3,z21])]],
   [[(0,[z1,z2,z3,z4,z5,z1327])],[(0,[z1,z2,z3,z4,z5,z778])],[(0,[z1,z2,z3,z1328,z5,z6]),(0,[z114,z2,z3,z4,z5,z576]),(0,[z1,z2,z3,z157,z5,z6]),(0,[z676,z1,z20,z3,z5,z6]),(1,[z784,z1,z2,z5,z6])],[(0,[z1,z2,z3,z5,z6,z836]),(0,[z54,z1,z2,z5,z6,z170])],[(0,[z1,z2,z3,z1329,z5,z6]),(0,[z1330,z2,z3,z4,z5,z6])],[(0,[z7,z1,z8,z3,z5,z37]),(0,[z10,z1,z2,z3,z11,z150])],[(0,[z1,z2,z1331,z3,z5,z6]),(0,[z1,z904,z2,z3,z134,z5]),(0,[z1,z2,z3,z21,z972,z6])],[(0,[z519,z2,z3,z165,z5,z6]),(0,[z20,z2,z3,z1332,z5,z6]),(0,[z1333,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1334,z5,z6]),(0,[z14,z2,z3,z5,z179,z6])],[(0,[z1,z2,z3,z4,z5,z1335]),(0,[z1,z2,z3,z21,z5,z358]),(0,[z1336,z1,z2,z3,z5,z6]),(0,[z91,z10,z1,z2,z5,z355]),(0,[z1337,z1,z2,z3,z5,z6])],[(0,[z1338,z1,z2,z3,z5,z6]),(0,[z1,z2,z960,z3,z4,z5]),(0,[z105,z1,z2,z3,z38,z6]),(0,[z1339,z1,z2,z3,z5,z6]),(0,[z1,z20,z3,z447,z5,z6]),(0,[z1,z40,z2,z3,z5,z355]),(0,[z1,z2,z3,z15,z5,z169])],[(0,[z1,z1340,z2,z3,z5,z6]),(0,[z1,z2,z705,z21,z5,z6]),(0,[z52,z1,z565,z3,z5,z6])],[(0,[z1,z2,z3,z1341,z5,z6]),(0,[z812,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1342,z5,z6]),(0,[z1343,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1344,z5,z6]),(0,[z1,z1345,z2,z3,z5,z6]),(0,[z164,z294,z2,z56,z4,z5]),(0,[z1346,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z21,z5,z6]),(0,[z1347,z1,z2,z3,z5,z6]),(0,[z1,z28,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z5,z730]),(0,[z1,z2,z3,z370,z5,z6]),(0,[z90,z1,z23,z3,z5,z6]),(0,[z128,z7,z1,z3,z5,z6])],[(0,[z1,z2,z3,z1348,z5,z6]),(0,[z2,z1349,z3,z4,z5,z6]),(0,[z861,z2,z3,z4,z5,z6]),(0,[z7,z151,z2,z3,z5,z6]),(0,[z81,z1,z2,z4,z6,z160])],[(0,[z1350,z1,z2,z3,z5,z6]),(0,[z2,z57,z869,z3,z5,z6]),(0,[z108,z1,z2,z3,z5,z6]),(0,[z90,z10,z1,z3,z61,z6]),(0,[z1,z2,z3,z1351,z5,z6])]],
   [[(0,[z1352,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z45,z242])],[(0,[z25,z10,z2,z3,z89,z6]),(0,[z1,z1353,z2,z3,z5,z6]),(0,[z81,z1,z2,z293,z6,z160]),(0,[z1,z2,z935,z3,z4,z150])],[(0,[z474,z90,z1,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z871])],[(0,[z1,z2,z3,z4,z5,z1354]),(0,[z83,z448,z2,z3,z4,z6]),(0,[z1,z2,z3,z1355,z5,z6])],[(0,[z1356,z2,z3,z4,z5,z6]),(0,[z583,z229,z2,z3,z5,z6]),(0,[z1,z28,z2,z277,z5,z6]),(0,[z1,z2,z4,z5,z1357,z6]),(0,[z7,z1358,z2,z3,z5,z6])],[(0,[z1,z20,z3,z253,z5,z6]),(0,[z394,z2,z57,z3,z5,z6]),(0,[z1,z2,z3,z1359,z5,z6]),(0,[z78,z2,z3,z4,z5,z712]),(0,[z1,z2,z473,z58,z5,z6]),(0,[z1,z2,z3,z5,z6,z1360]),(0,[z1,z2,z3,z39,z15,z6]),(0,[z48,z7,z2,z3,z5,z6])],[(0,[z1,z20,z2,z1134,z3,z5]),(0,[z108,z1,z20,z3,z5,z6]),(0,[z1,z2,z3,z1361,z5,z6]),(0,[z151,z2,z243,z3,z5,z6])],[(0,[z943,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1362]),(0,[z1,z20,z2,z476,z3,z5])],[(0,[z73,z86,z3,z4,z5,z6]),(0,[z1363,z1,z2,z3,z4,z5]),(0,[z1,z217,z8,z3,z5,z37]),(0,[z1,z2,z3,z1364,z5,z6])],[(0,[z1365,z1,z2,z3,z5,z6])],[(0,[z114,z10,z2,z3,z5,z133]),(0,[z10,z1,z2,z115,z3,z5]),(0,[z1,z2,z3,z5,z1366,z6]),(0,[z128,z1,z127,z3,z4,z6])],[(0,[z2,z3,z4,z5,z6,z59]),(0,[z78,z7,z2,z3,z5,z79]),(0,[z1367,z2,z3,z4,z5,z6]),(0,[z83,z1,z18,z3,z4,z6]),(0,[z1,z1368,z2,z3,z5,z6]),(0,[z1,z23,z3,z53,z5,z6]),(0,[z371,z1,z2,z3,z5,z355]),(0,[z1369,z1,z2,z3,z5,z6])],[],[(0,[z340,z1,z2,z3,z60,z5]),(0,[z83,z10,z1,z2,z3,z6]),(0,[z1,z2,z3,z1370,z5,z6]),(0,[z128,z1,z20,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1371]),(0,[z159,z2,z98,z3,z4,z5])],[(0,[z1,z2,z3,z1372,z5,z6])]],
   [[(0,[z1373,z1,z2,z3,z5,z6]),(0,[z315,z114,z2,z3,z4,z5]),(0,[z1,z18,z4,z5,z6,z120]),(0,[z981,z1,z2,z3,z21,z6]),(0,[z1,z2,z570,z3,z5,z41])],[(0,[z1,z2,z3,z1374,z5,z6]),(0,[z2,z3,z714,z4,z5,z6]),(0,[z2,z33,z4,z5,z6,z167]),(0,[z1,z2,z617,z21,z5,z6]),(0,[z69,z1,z3,z4,z5,z175]),(0,[z128,z1,z3,z72,z5,z6])],[(0,[z1,z1011,z2,z3,z4,z5]),(0,[z1,z2,z3,z1375,z5,z6]),(0,[z1,z2,z1376,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1377]),(0,[z1,z2,z3,z471,z5,z6]),(1,[z1,z3,z4,z766,z6]),(0,[z1,z2,z3,z5,z1378,z6])],[(0,[z1,z2,z3,z15,z443,z6]),(0,[z25,z2,z3,z26,z89,z6])],[(0,[z88,z2,z3,z4,z285,z6]),(0,[z122,z52,z1,z58,z5,z6]),(0,[z1,z2,z3,z4,z5,z1030]),(0,[z1,z1379,z2,z3,z5,z6])],[(0,[z1380,z2,z3,z4,z5,z6]),(0,[z1,z1381,z2,z3,z5,z6])],[(0,[z52,z1382,z2,z3,z5,z6]),(0,[z1352,z2,z3,z134,z5,z6]),(0,[z152,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z1383,z5,z6]),(0,[z88,z2,z3,z4,z767,z6]),(0,[z7,z1,z2,z476,z3,z5]),(0,[z1,z2,z3,z21,z5,z355]),(0,[z10,z1,z2,z3,z5,z358]),(0,[z1,z2,z243,z3,z5,z983])],[(0,[z1384,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z169,z355]),(0,[z340,z1,z2,z4,z5,z530])],[(0,[z1,z2,z3,z1385,z5,z6]),(0,[z1,z2,z3,z1386,z5,z6]),(0,[z1,z2,z3,z4,z1387,z6])],[(0,[z541,z1,z2,z134,z5,z6]),(0,[z1,z8,z3,z5,z437,z37]),(0,[z81,z10,z1,z2,z6,z160])],[(0,[z73,z52,z86,z3,z5,z6]),(0,[z460,z90,z1,z3,z61,z6]),(0,[z71,z1,z2,z3,z5,z169]),(0,[z488,z1,z2,z3,z5,z543])],[(0,[z1,z250,z2,z3,z5,z41]),(0,[z448,z2,z3,z15,z5,z6]),(0,[z1,z2,z102,z301,z5,z6]),(0,[z1,z2,z3,z495,z5,z6]),(0,[z1323,z10,z2,z3,z5,z6]),(0,[z1388,z2,z3,z4,z5,z6]),(0,[z1,z2,z1066,z3,z15,z5])],[(0,[z1,z2,z3,z4,z1389,z6]),(0,[z2,z869,z3,z4,z5,z6]),(0,[z1,z2,z1134,z3,z134,z5]),(0,[z81,z159,z2,z4,z6,z160])],[(0,[z1,z2,z3,z1390,z5,z6]),(0,[z48,z151,z2,z3,z5,z6]),(0,[z159,z3,z4,z5,z6,z549])],[(0,[z10,z1330,z2,z3,z5,z6]),(0,[z345,z10,z1,z2,z5,z6])]],
   [[(0,[z10,z812,z2,z3,z5,z6]),(0,[z92,z1,z2,z3,z5,z355]),(0,[z81,z2,z4,z6,z261,z160]),(0,[z1,z2,z935,z3,z4,z5])],[],[(0,[z1,z392,z2,z3,z5,z355])],[(0,[z1,z2,z3,z1391,z5,z6]),(0,[z1,z2,z3,z5,z1392,z6]),(0,[z448,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z1393,z5,z6]),(0,[z1,z2,z3,z1394,z5,z6]),(0,[z139,z1,z2,z3,z5,z169]),(0,[z1,z2,z104,z5,z6,z170])],[(1,[z1,z2,z4,z6,z893])],[(0,[z1,z2,z3,z1395,z5,z6]),(0,[z1396,z1,z2,z3,z5,z6]),(0,[z1,z1397,z2,z3,z5,z6])],[(0,[z1,z2,z55,z3,z21,z5]),(0,[z96,z2,z118,z3,z5,z6]),(0,[z1,z2,z3,z1398,z5,z6]),(0,[z1399,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1400])],[(0,[z25,z545,z1,z2,z3,z6]),(0,[z69,z10,z1,z3,z5,z175]),(0,[z1,z2,z3,z410,z5,z6])],[(0,[z1,z2,z3,z1401,z5,z6]),(0,[z1402,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1403,z5,z6])],[(0,[z1404,z2,z3,z4,z5,z6])],[(0,[z1123,z2,z3,z4,z5,z6]),(0,[z545,z1,z284,z2,z3,z6]),(0,[z10,z1,z2,z3,z5,z1018]),(0,[z148,z7,z1,z2,z70,z3])],[(0,[z1,z621,z2,z3,z5,z6]),(0,[z2,z3,z4,z1332,z5,z6]),(0,[z1405,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z72,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1406]),(0,[z1,z2,z3,z1407,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1408]),(0,[z108,z1,z3,z311,z5,z6]),(0,[z2,z3,z21,z1133,z5,z6])],[(0,[z1,z2,z3,z1035,z21,z6]),(0,[z10,z1,z2,z490,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1409]),(0,[z10,z1,z3,z5,z6,z549])],[(0,[z1,z2,z3,z1410,z5,z6]),(0,[z1,z20,z3,z5,z575,z6])],[(0,[z1,z2,z476,z3,z21,z5]),(0,[z1,z2,z1056,z3,z4,z5])],[(0,[z7,z114,z2,z3,z5,z133]),(0,[z1,z2,z3,z1411,z5,z6])],[(0,[z1,z1412,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z712,z133]),(0,[z108,z1,z3,z19,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1413])],[(0,[z1,z2,z3,z4,z1414,z6]),(0,[z1,z20,z2,z55,z3,z5]),(0,[z436,z203,z2,z3,z5,z6]),(0,[z1,z1415,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z355]),(0,[z1,z2,z3,z1416,z5,z6])],[(0,[z1417,z1,z2,z3,z5,z6]),(0,[z88,z2,z3,z21,z235,z6]),(0,[z1,z2,z3,z1418,z5,z6]),(0,[z1,z2,z3,z5,z1419,z6]),(0,[z1,z2,z3,z1420,z5,z6])],[(0,[z621,z151,z2,z3,z5,z6]),(0,[z1,z2,z3,z80,z5,z6]),(0,[z10,z1,z2,z21,z5,z169])],[(0,[z74,z50,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z272,z6]),(0,[z545,z1,z2,z3,z104,z6]),(0,[z151,z2,z3,z158,z5,z6])],[(0,[z1,z2,z3,z1421,z5,z6]),(0,[z128,z52,z1,z3,z5,z6]),(0,[z148,z1,z20,z2,z70,z3]),(0,[z1,z3,z72,z5,z6,z549])],[(0,[z52,z2,z3,z5,z6,z261]),(0,[z1,z20,z2,z98,z3,z5]),(0,[z69,z1,z3,z4,z5,z758]),(0,[z1,z2,z3,z391,z5,z6]),(0,[z340,z7,z1,z2,z5,z64]),(0,[z1219,z2,z3,z4,z5,z6])],[(0,[z448,z2,z476,z3,z4,z5]),(0,[z108,z1,z29,z3,z5,z6]),(0,[z1,z2,z3,z1422,z5,z6]),(0,[z1,z392,z3,z19,z5,z6]),(0,[z48,z10,z2,z21,z5,z6])],[(0,[z1423,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z414,z5,z6]),(0,[z1,z2,z3,z1424,z5,z6]),(0,[z2,z3,z4,z5,z6,z1425])],[(0,[z1,z233,z2,z3,z5,z6]),(0,[z1,z2,z3,z1426,z5,z6]),(0,[z1,z294,z2,z3,z21,z5]),(0,[z1358,z2,z3,z4,z5,z6]),(0,[z1026,z2,z3,z5,z6,z170])]],
   [[(0,[z1,z20,z2,z3,z272,z6]),(0,[z1,z284,z3,z4,z766,z6]),(0,[z2,z3,z21,z5,z6,z1163]),(0,[z1,z2,z4,z5,z6,z893]),(0,[z81,z1,z2,z15,z6,z160]),(0,[z1,z2,z4,z5,z99,z966])],[(0,[z1,z2,z3,z4,z5,z1427]),(0,[z1,z2,z723,z3,z5,z6]),(0,[z1,z2,z3,z1428,z5,z6])],[(0,[z1,z2,z1429,z3,z5,z6]),(0,[z1430,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1431,z5,z6]),(0,[z7,z1,z2,z3,z193,z6])],[(0,[z52,z861,z2,z3,z5,z6]),(0,[z48,z52,z2,z3,z5,z6])],[(0,[z1,z2,z3,z15,z593,z6]),(0,[z71,z1,z2,z473,z5,z6]),(0,[z1432,z1,z2,z3,z5,z6]),(0,[z249,z50,z2,z3,z5,z6]),(0,[z1,z2,z3,z162,z15,z6]),(0,[z1,z2,z3,z5,z6,z1433])],[(0,[z1,z2,z3,z4,z5,z1434]),(0,[z1,z1435,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1436,z5,z6]),(0,[z7,z1,z2,z55,z3,z5]),(0,[z1437,z1,z2,z3,z5,z6]),(0,[z1438,z1,z2,z3,z5,z6]),(0,[z1,z392,z29,z3,z5,z6]),(0,[z1,z2,z4,z5,z6,z966])],[(0,[z139,z1,z2,z3,z5,z915]),(0,[z81,z1,z2,z617,z4,z6]),(0,[z1,z1439,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1440,z5,z6]),(0,[z1441,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z5,z437,z6]),(0,[z1,z1442,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z884])],[(0,[z1443,z1,z2,z3,z5,z6]),(0,[z78,z52,z2,z3,z5,z79]),(0,[z1,z2,z3,z272,z1187,z6]),(0,[z1,z3,z4,z19,z6,z567]),(0,[z1352,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1444,z6]),(0,[z10,z1,z2,z3,z934,z6])],[(0,[z73,z86,z3,z15,z5,z6]),(0,[z73,z108,z1,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1445]),(0,[z1,z2,z3,z1446,z5,z6]),(0,[z128,z1,z98,z3,z4,z5]),(0,[z7,z1,z2,z3,z5,z778])],[(0,[z1447,z1,z2,z3,z5,z6]),(0,[z122,z1,z4,z58,z5,z6]),(0,[z448,z10,z2,z3,z5,z6]),(0,[z1,z2,z115,z3,z21,z5]),(0,[z1448,z1,z2,z3,z5,z6]),(0,[z381,z1,z392,z3,z5,z6]),(0,[z1,z2,z3,z15,z278,z6])],[(0,[z340,z1,z20,z2,z5,z64]),(0,[z71,z151,z2,z3,z5,z6]),(0,[z1,z2,z3,z1449,z5,z6]),(0,[z81,z128,z1,z4,z6,z160]),(0,[z7,z1,z2,z98,z3,z5]),(0,[z2,z3,z15,z5,z6,z59])],[(0,[z1,z1450,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1451]),(0,[z105,z1,z2,z3,z5,z730]),(0,[z1382,z2,z3,z4,z5,z6]),(0,[z71,z1,z2,z3,z193,z6])],[(0,[z151,z2,z3,z4,z5,z6]),(0,[z52,z17,z2,z33,z5,z6]),(0,[z1,z2,z3,z459,z6,z189]),(0,[z1,z2,z3,z5,z6,z1452]),(0,[z1453,z2,z3,z4,z5,z6]),(0,[z1454,z1,z2,z3,z5,z6]),(0,[z1,z1455,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1456,z5,z6]),(0,[z1,z3,z1017,z21,z5,z6]),(0,[z1,z2,z1081,z3,z21,z5]),(0,[z1,z2,z695,z21,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z272,z6]),(0,[z105,z861,z2,z3,z5,z6]),(0,[z1,z2,z3,z1457,z5,z6]),(0,[z1,z2,z3,z1458,z5,z6]),(0,[z1,z2,z3,z1459,z5,z6])],[(0,[z2,z714,z56,z4,z5,z6]),(0,[z10,z1,z2,z640,z5,z6]),(0,[z1,z2,z3,z1460,z5,z6]),(0,[z1,z284,z2,z3,z158,z6]),(0,[z7,z1,z2,z3,z6,z236])],[(0,[z1,z2,z3,z1461,z5,z6]),(0,[z10,z1299,z2,z3,z5,z6])],[(0,[z1,z2,z1462,z3,z4,z5]),(0,[z2,z3,z1332,z134,z5,z6]),(0,[z69,z1,z3,z15,z5,z175])],[(0,[z1,z2,z3,z142,z5,z6]),(0,[z1,z2,z3,z1463,z5,z6]),(0,[z139,z151,z2,z3,z5,z6]),(0,[z81,z1,z2,z321,z6,z160]),(0,[z1,z121,z2,z63,z5,z99])],[(0,[z1,z1464,z3,z4,z5,z6])],[(0,[z448,z2,z115,z3,z4,z5]),(0,[z1,z2,z3,z5,z1465,z6]),(0,[z1,z1466,z3,z4,z5,z6])],[(0,[z90,z1,z2,z725,z5,z6]),(0,[z1467,z1,z2,z3,z5,z6])],[(0,[z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z574,z21,z5,z6])],[(0,[z1,z1468,z2,z3,z5,z6])],[(0,[z2,z476,z3,z4,z492,z5]),(0,[z813,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1469,z5,z6]),(0,[z1,z2,z3,z5,z6,z1470]),(0,[z1,z2,z127,z103,z104,z6]),(0,[z1,z2,z3,z15,z201,z6])],[(0,[z1,z2,z714,z4,z5,z6]),(0,[z1471,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1472,z5,z6]),(0,[z1,z2,z3,z272,z15,z6]),(0,[z1,z2,z3,z789,z5,z6]),(0,[z81,z1,z2,z4,z358,z160]),(0,[z1,z2,z3,z5,z1473,z6]),(1,[z1,z2,z935,z3,z4])],[],[(0,[z1,z2,z3,z60,z5,z6]),(0,[z1,z3,z4,z5,z758,z6]),(0,[z340,z1,z2,z21,z5,z64])],[(0,[z1,z2,z3,z1474,z5,z6]),(0,[z1,z2,z3,z1475,z5,z6]),(0,[z1,z40,z2,z3,z5,z264]),(0,[z1,z2,z63,z635,z4,z5]),(0,[z1,z2,z3,z4,z5,z983])]],
   [[(0,[z48,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z1476,z5,z6])],[(0,[z122,z1,z290,z58,z5,z6]),(0,[z1,z2,z3,z1477,z5,z6])],[(0,[z230,z1,z2,z3,z15,z6])],[(1,[z2,z714,z4,z5,z6]),(0,[z1478,z1,z2,z3,z5,z6]),(0,[z784,z1,z2,z21,z5,z6])],[(0,[z90,z1,z2,z3,z158,z6]),(0,[z1,z2,z168,z3,z5,z401]),(0,[z1,z2,z3,z1479,z5,z6]),(0,[z1,z3,z293,z5,z6,z549]),(0,[z340,z152,z2,z3,z4,z5]),(0,[z1,z121,z2,z3,z5,z45])],[(0,[z1,z2,z3,z5,z1480,z6]),(0,[z1,z290,z2,z3,z5,z6]),(0,[z1481,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z730]),(0,[z1,z2,z98,z3,z4,z5])],[(0,[z1,z2,z3,z428,z5,z6]),(0,[z1,z2,z3,z1482,z5,z6]),(0,[z1384,z128,z1,z3,z5,z6])],[(0,[z1,z2,z3,z1483,z5,z6]),(0,[z1,z2,z3,z110,z5,z6])],[(0,[z1,z1484,z2,z3,z5,z6]),(0,[z83,z1,z2,z3,z21,z6]),(0,[z1,z1485,z2,z3,z5,z6]),(0,[z151,z2,z3,z4,z5,z355]),(0,[z1486,z1,z2,z3,z5,z6])],[(0,[z148,z52,z1,z2,z70,z3]),(0,[z10,z151,z2,z21,z5,z6]),(0,[z1,z2,z3,z15,z481,z6])],[(0,[z88,z7,z2,z3,z235,z6]),(0,[z7,z1,z2,z3,z38,z6]),(0,[z1,z2,z3,z72,z5,z358])],[(0,[z229,z2,z57,z3,z5,z6]),(0,[z122,z83,z1,z4,z58,z6]),(0,[z1,z2,z3,z1487,z5,z6]),(0,[z1,z2,z3,z4,z5,z1216])],[(0,[z1,z2,z3,z1488,z5,z6]),(0,[z1489,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1490,z5,z6]),(0,[z1,z2,z3,z1491,z5,z6])],[(0,[z159,z2,z3,z4,z5,z358])],[(0,[z2,z3,z42,z165,z5,z6]),(0,[z595,z333,z2,z3,z5,z6]),(0,[z1,z284,z3,z370,z19,z6]),(0,[z1,z284,z3,z21,z19,z6]),(0,[z1060,z1,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z1492,z6]),(0,[z1,z2,z3,z1493,z5,z6]),(0,[z1,z2,z3,z1494,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 496) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 496).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 995).take 498) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1493).take 14) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1507)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [496, 499, 498, 14] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 147).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 147).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 284).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 436).take 76).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [147, 137, 152, 76] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_87557

theorem PEqualNP.Outside.L_meta_87557 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3936921728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3936921728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87557.solve