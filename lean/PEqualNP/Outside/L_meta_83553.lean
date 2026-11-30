import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83553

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
  Nat.testBit (3939033216 * 2 ^ 32 + 3934314624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4215c1e1b0b6e1b4#64 ++ 0x04215c1e1b0b6e1b#64 ++ 0x7f3fc3e3f1ffe3ff#64 ++ 0x77f3fc3e3f1ffe3f#64 : BitVec 256),
   (0x214c1eec56716c52#64 ++ 0x2214c1eec56716c5#64 ++ 0xafcc7ffc7e71fc75#64 ++ 0xdafcc7ffc7e71fc7#64 : BitVec 256),
   (0x10b06c16eb8196e1#64 ++ 0x110b06c16eb8196e#64 ++ 0xcff07c3fff81fff9#64 ++ 0xfcff07c3fff81fff#64 : BitVec 256),
   (0x09ee803b0d5a3b00#64 ++ 0x809ee803b0d5a3b0#64 ++ 0xf7ff803f8ffe3f8e#64 ++ 0x6f7ff803f8ffe3f8#64 : BitVec 256),
   (0x06fb77400fedc000#64 ++ 0x706fb77400fedc00#64 ++ 0xfbffffc00fffc00f#64 ++ 0x8fbffffc00fffc00#64 : BitVec 256),
   (0xfefffbbff0000000#64 ++ 0x0fefffbbff000000#64 ++ 0x02fffffff000000f#64 ++ 0xf02fffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z2 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z3 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z4 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z5 : W := mkw 0xe601138010000000 0x0e60113801000000 0x000003c000000000 0x0000003c00000000

def z6 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x02fffffff000000f 0xf02fffffff000000

def z7 : W := mkw 0xf8ee88bff0000000 0x0f8ee88bff000000 0x02ff803ff000000e 0x702ff803ff000000

def z8 : W := mkw 0x00000c0442010440 0x000000c044201044 0x8fc07c3c7e01fc71 0xd8fc07c3c7e01fc7

def z9 : W := mkw 0x420581e110366114 0x0420581e11036611 0x300f83c0007e0006 0x0300f83c0007e000

def z10 : W := mkw 0xf80488bff00016e1 0x0f80488bff00016e 0x0400003ff0003ff0 0x70400003ff0003ff

def z11 : W := mkw 0x00104c04e28184e0 0x000104c04e28184e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z12 : W := mkw 0x635ddfedf6f7edf6 0x2635ddfedf6f7edf 0xffffffffffffffff 0xffffffffffffffff

def z13 : W := mkw 0x00481e4446614440 0x200481e444661444 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z14 : W := mkw 0x09ea801b0d4a1b00 0x809ea801b0d4a1b0 0xd0f3801f8f8e1f8a 0x2d0f3801f8f8e1f8

def z15 : W := mkw 0x204c1aac50000000 0x0204c1aac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z16 : W := mkw 0xfffffffff6716c52 0x2fffffffff6716c5 0xaffffffffe71fc7f 0xfaffffffffe71fc7

def z17 : W := mkw 0x0611774002a5c000 0x70611774002a5c00 0x08007fc00001c001 0x808007fc00001c00

def z18 : W := mkw 0xfffffbbffd5a3b00 0x8fffffbbffd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z19 : W := mkw 0x0000800100020100 0x0000080010002010 0x50338003818e038a 0x250338003818e038

def z20 : W := mkw 0xf6117b84f0000000 0x0f6117b84f000000 0x00007fc070000001 0x900007fc07000000

def z21 : W := mkw 0xf615fbe5f0b6e1b4 0x0f615fbe5f0b6e1b 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z22 : W := mkw 0x01000c4446716c52 0x201000c4446716c5 0xafc07c3c7e71fc71 0xdafc07c3c7e71fc7

def z23 : W := mkw 0xdeb7e1f3b0b6e1b4 0x0deb7e1f3b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z24 : W := mkw 0x0000004000b6e1b4 0x00000004000b6e1b 0x7d00000001ffe3f0 0x07d00000001ffe3f

def z25 : W := mkw 0xfefffbfff0b6e1b4 0x0fefffbfff0b6e1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z26 : W := mkw 0x065b534004ecc000 0x6065b534004ecc00 0x7b3fc3c001ffc00f 0x07b3fc3c001ffc00

def z27 : W := mkw 0x625ddbedf0b6e1b4 0x0625ddbedf0b6e1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z28 : W := mkw 0x0100044006716c52 0x20100044006716c5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z29 : W := mkw 0xf6b17b96f0000000 0x0f6b17b96f000000 0x02f07ffff0000009 0xf02f07ffff000000

def z30 : W := mkw 0x0000044002214452 0x2000004400221445 0x080000000001c070 0x0080000000001c07

def z31 : W := mkw 0x52b5edf7fbb7f7f5 0x152b5edf7fbb7f7f 0xffffffffffffffff 0xffffffffffffffff

def z32 : W := mkw 0x0000044006614000 0x2000004400661400 0xa90000000e71c000 0x0a90000000e71c00

def z33 : W := mkw 0x06fb730000000000 0x006fb73000000000 0x02ffffc00000000f 0x802ffffc00000000

def z34 : W := mkw 0x21481e0c46410c42 0x221481e0c46410c4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z35 : W := mkw 0x421141c0b0a4c0b4 0x0421141c0b0a4c0b 0x4f3043e3f181e3f9 0x74f3043e3f181e3f

def z36 : W := mkw 0x00104000a08080a0 0x000104000a08080a 0x4f304023f181e3f9 0x74f304023f181e3f

def z37 : W := mkw 0x000004400fedc000 0x7000004400fedc00 0xf90000000fffc000 0x0f90000000fffc00

def z38 : W := mkw 0x010000000d5a3b00 0x8010000000d5a3b0 0xf50000000ffe3f80 0x0f50000000ffe3f8

def z39 : W := mkw 0x29ee9eff5f7b7f52 0xa29ee9eff5f7b7f5 0xffffffffffffffff 0xffffffffffffffff

def z40 : W := mkw 0x29ee9e3f4f5b3f42 0xa29ee9e3f4f5b3f4 0xf7ffbc3f8ffe3f8e 0xef7ffbc3f8ffe3f8

def z41 : W := mkw 0xfceebabff0000000 0x0fceebabff000000 0x00c03c3ff0000000 0xf00c03c3ff000000

def z42 : W := mkw 0x000000c010204010 0x0000000c01020401 0x080043c07001c071 0x1080043c07001c07

def z43 : W := mkw 0x014c802904522900 0x0014c80290452290 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z44 : W := mkw 0xdeb3e113a0000000 0x0deb3e113a000000 0x003380038000000a 0x2003380038000000

def z45 : W := mkw 0x20001ec452214452 0x220001ec45221445 0x08007fc07001c071 0x908007fc07001c07

def z46 : W := mkw 0x6215dfe5f2b7e5f6 0x26215dfe5f2b7e5f 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z47 : W := mkw 0x10a02c164b011641 0x110a02c164b01164 0xc7f03c3f8f803f88 0xec7f03c3f8f803f8

def z48 : W := mkw 0x000400a010000000 0x0000400a01000000 0x020c43e070000005 0x5020c43e07000000

def z49 : W := mkw 0x16fb7f56efedd6e1 0x716fb7f56efedd6e 0xffffffffffffffff 0xffffffffffffffff

def z50 : W := mkw 0x214c12e814706812 0x2214c12e81470681 0x200c03c000700004 0x0200c03c00070000

def z51 : W := mkw 0x0004002000102000 0x0000400200010200 0x270c002000702004 0x4270c00200070200

def z52 : W := mkw 0x09ea001a0d481a00 0x809ea001a0d481a0 0x80c0001c0e001c00 0x080c0001c0e001c0

def z53 : W := mkw 0x18feec3feb8196e1 0x118feec3feb8196e 0xcffffc3fff81ffff 0xfcffffc3fff81fff

def z54 : W := mkw 0x094c803b04523b00 0x8094c803b04523b0 0xa7cc003f8e703f84 0x6a7cc003f8e703f8

def z55 : W := mkw 0x400480e1b0b6e1b4 0x0400480e1b0b6e1b 0x7d000023f1ffe3f0 0x77d000023f1ffe3f

def z56 : W := mkw 0x000004000b8196e1 0x1000004000b8196e 0xcd0000000f81fff0 0x0cd0000000f81fff

def z57 : W := mkw 0xf9ee88bffd5a3b00 0x8f9ee88bffd5a3b0 0xf7ff803ffffe3f8e 0x7f7ff803ffffe3f8

def z58 : W := mkw 0x06b377400badc000 0x706b377400badc00 0x5833ffc0018fc00b 0x85833ffc0018fc00

def z59 : W := mkw 0x00ea00000d480000 0x000ea00000d48000 0xf3ff80000ffe000e 0x0f3ff80000ffe000

def z60 : W := mkw 0x0904803b00123b00 0x80904803b00123b0 0x0400003f80003f80 0x60400003f80003f8

def z61 : W := mkw 0xfefb7b9ef0000000 0x0fefb7b9ef000000 0x00c07fdc70000001 0x900c07fdc7000000

def z62 : W := mkw 0xee4f9bad50000000 0x0ee4f9bad5000000 0x02cffffc70000007 0xd02cffffc7000000

def z63 : W := mkw 0x27ff77e81ffde812 0x727ff77e81ffde81 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z64 : W := mkw 0xf80488bff0000000 0x0f80488bff000000 0x0000003ff0000000 0x70000003ff000000

def z65 : W := mkw 0x08a28013090a1300 0x808a28013090a130 0x50338003818e038a 0x250338003818e038

def z66 : W := mkw 0x014c00e814706810 0x0014c00e81470681 0xafcc43fc7e71fc75 0x5afcc43fc7e71fc7

def z67 : W := mkw 0xfeffffffffedc000 0x7feffffffffedc00 0xfbffffffffffc00f 0xffbffffffffffc00

def z68 : W := mkw 0x061177400fedc000 0x7061177400fedc00 0xf9007fc00fffc001 0x8f9007fc00fffc00

def z69 : W := mkw 0x4215c1a1b0000000 0x04215c1a1b000000 0x023fc3e3f000000f 0x7023fc3e3f000000

def z70 : W := mkw 0xbcea3a1e40000000 0x0bcea3a1e4000000 0x00c03c1c00000000 0x800c03c1c0000000

def z71 : W := mkw 0x0ffff77b0ffffb00 0xf0ffff77b0ffffb0 0xffffffff8fffff8f 0xeffffffff8fffff8

def z72 : W := mkw 0x4b5fc1e9b4fee9b4 0x84b5fc1e9b4fee9b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z73 : W := mkw 0x19fee83fed5a3b00 0x819fee83fed5a3b0 0xf7fffc3ffffe3f8f 0xff7fffc3ffffe3f8

def z74 : W := mkw 0x10b06816e0000000 0x010b06816e000000 0x02f07c3ff0000009 0xf02f07c3ff000000

def z75 : W := mkw 0xfeffffbffb8196e1 0x1feffffbffb8196e 0xcfffffffff81ffff 0xfcfffffffff81fff

def z76 : W := mkw 0x21481e4c46716c52 0x221481e4c46716c5 0xadc03c1c0e71fc70 0x8adc03c1c0e71fc7

def z77 : W := mkw 0x00a0001209001200 0x000a000120900120 0xc7f0003f8f803f88 0x6c7f0003f8f803f8

def z78 : W := mkw 0x214c9eed56736d52 0x2214c9eed56736d5 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0xfffffbfffdfefbb4 0x8fffffbfffdfefbb 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0x10b4ec37eb93b7e1 0x110b4ec37eb93b7e 0xfffffc3fffffffff 0xffffffc3ffffffff

def z81 : W := mkw 0x0611774002a5c000 0x70611774002a5c00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z82 : W := mkw 0x00a4803309123300 0x000a480330912330 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z83 : W := mkw 0x00000040046c4000 0x600000040046c400 0x30000000007e0000 0x030000000007e000

def z84 : W := mkw 0x0000004000a4c000 0x00000004000a4c00 0x7900000001ffc000 0x07900000001ffc00

def z85 : W := mkw 0x000004400fedd6e1 0x7000004400fedd6e 0xfd0000000ffffff0 0x0fd0000000ffffff

def z86 : W := mkw 0x31ec3efe5f717e53 0x331ec3efe5f717e5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z87 : W := mkw 0x0048164006614000 0x2004816400661400 0xabcc7fc00e71c005 0x8abcc7fc00e71c00

def z88 : W := mkw 0x0004802100122100 0x0000480210012210 0x773f802381fe238e 0x6773f802381fe238

def z89 : W := mkw 0x010004400ff1fef3 0x3010004400ff1fef 0xed0000000ff1fff0 0x0ed0000000ff1fff

def z90 : W := mkw 0x31fc7efefff1fef3 0x331fc7efefff1fef 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z91 : W := mkw 0x00ee80210d5a2100 0x000ee80210d5a210 0xf7ff80238ffe238e 0x6f7ff80238ffe238

def z92 : W := mkw 0x0dea361a0f491a00 0xf0dea361a0f491a0 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z93 : W := mkw 0x000400e010306010 0x0000400e01030601 0x2f0c43e07071e075 0x52f0c43e07071e07

def z94 : W := mkw 0x00b04012a98092a0 0x000b04012a98092a 0xcff0403fff81fff9 0x7cff0403fff81fff

def z95 : W := mkw 0x4211c101a08681a4 0x04211c101a08681a 0x50338003818e038a 0x250338003818e038

def z96 : W := mkw 0x421141c0b0a4c0b4 0x0421141c0b0a4c0b 0x080043c07001c071 0x1080043c07001c07

def z97 : W := mkw 0x204c1eac52010440 0x0204c1eac5201044 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z98 : W := mkw 0x10000804e00004e1 0x010000804e00004e 0x0000000070000070 0x1000000007000007

def z99 : W := mkw 0x0010400000808000 0x0001040000080800 0x4b3040000181c009 0x04b3040000181c00

def z100 : W := mkw 0x27ff7fec5ffdec52 0x727ff7fec5ffdec5 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z101 : W := mkw 0x0211414000a4c000 0x00211414000a4c00 0x7b3fc3c001ffc00f 0x07b3fc3c001ffc00

def z102 : W := mkw 0x10a02c164b011641 0x110a02c164b01164 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z103 : W := mkw 0x00ea16400f694000 0x200ea16400f69400 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z104 : W := mkw 0xf615fba5f0000000 0x0f615fba5f000000 0x023fffe3f000000f 0xf023fffe3f000000

def z105 : W := mkw 0x214c1eec5ffdec52 0x7214c1eec5ffdec5 0xffcc7ffc7ffffc75 0xdffcc7ffc7ffffc7

def z106 : W := mkw 0x46fff3e1b0b6e1b4 0x046fff3e1b0b6e1b 0x7fffffe3f1ffe3ff 0xf7fffffe3f1ffe3f

def z107 : W := mkw 0x29ea1e1e4f491e42 0xa29ea1e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z108 : W := mkw 0x465fd3e1b4fee1b4 0x6465fd3e1b4fee1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z109 : W := mkw 0x000004000b818000 0x1000004000b81800 0xc90000000f81c000 0x0c90000000f81c00

def z110 : W := mkw 0x19feec3fefdbbfe1 0x919feec3fefdbbfe 0xfffffc3fffffffff 0xffffffc3ffffffff

def z111 : W := mkw 0x5bffedfffffffff5 0x95bffedfffffffff 0xffffffffffffffff 0xffffffffffffffff

def z112 : W := mkw 0xfeb3fb97f0000000 0x0feb3fb97f000000 0x0033ffc3f000000b 0xb0033ffc3f000000

def z113 : W := mkw 0x30b07ed6fba1d6f3 0x330b07ed6fba1d6f 0xcff07fffff81fff9 0xfcff07fffff81fff

def z114 : W := mkw 0x09ea001a0d5a3b00 0x809ea001a0d5a3b0 0xf5c0001c0ffe3f80 0x0f5c0001c0ffe3f8

def z115 : W := mkw 0xeefff7e91fedc000 0x7eefff7e91fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z116 : W := mkw 0x00104040a0b6e1b4 0x000104040a0b6e1b 0x7f304023f1ffe3f9 0x77f304023f1ffe3f

def z117 : W := mkw 0x04ea36400fedc000 0x704ea36400fedc00 0xf9c03c000fffc000 0x8f9c03c000fffc00

def z118 : W := mkw 0xfefffbbffd480000 0x0fefffbbffd48000 0xf3fffffffffe000f 0xff3fffffffffe000

def z119 : W := mkw 0x00a00c164b011640 0x000a00c164b01164 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z120 : W := mkw 0x06b365400fedc000 0x706b365400fedc00 0xf93380000fffc00a 0x0f93380000fffc00

def z121 : W := mkw 0x07fb77400ffdec52 0x707fb77400ffdec5 0xffffffc00ffffc7f 0x8ffffffc00ffffc7

def z122 : W := mkw 0x210408ac50102c52 0x0210408ac50102c5 0x0400003c70003c70 0x50400003c70003c7

def z123 : W := mkw 0x21481ecc56614c52 0x221481ecc56614c5 0x88c07fdc7e01dc71 0x988c07fdc7e01dc7

def z124 : W := mkw 0x094e8029045a2900 0x8094e8029045a290 0xb7cf803c0e7e3c06 0x4b7cf803c0e7e3c0

def z125 : W := mkw 0xfefffbbff08681a4 0x0fefffbbff08681a 0x52fffffff18e038f 0xf52fffffff18e038

def z126 : W := mkw 0x4215c1a1b01221b4 0x04215c1a1b01221b 0x063fc3e3f00023ff 0x7063fc3e3f00023f

def z127 : W := mkw 0x52b5e9b7f0000000 0x052b5e9b7f000000 0x02fffffff000000f 0xf02fffffff000000

def z128 : W := mkw 0x09a4803b09123b00 0x809a4803b09123b0 0xc7f0003f8f803f88 0x6c7f0003f8f803f8

def z129 : W := mkw 0x04ea36000f490000 0x704ea36000f49000 0x80c03c000e000000 0x880c03c000e00000

def z130 : W := mkw 0x400480a1b01221b4 0x0400480a1b01221b 0x04000023f00023f0 0x704000023f00023f

def z131 : W := mkw 0x06fb73000d480000 0x006fb73000d48000 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z132 : W := mkw 0xf80488bff01221b4 0x0f80488bff01221b 0x0400003ff00023f0 0x70400003ff00023f

def z133 : W := mkw 0x26ff7bac50000000 0x026ff7bac5000000 0x02fffffc7000000f 0xd02fffffc7000000

def z134 : W := mkw 0x0601134000244000 0x6060113400024400 0x000003c000000000 0x0000003c00000000

def z135 : W := mkw 0x10b06012a98092a1 0x110b06012a98092a 0x4030000381800388 0x2403000038180038

def z136 : W := mkw 0xfefffbbff98092a1 0x1fefffbbff98092a 0x42fffffff180038f 0xf42fffffff180038

def z137 : W := mkw 0x04fa76000fc98000 0x704fa76000fc9800 0xcbf07c000f81c009 0x8cbf07c000f81c00

def z138 : W := mkw 0x09ee847b0ffffb00 0xf09ee847b0ffffb0 0xffff803f8fffff8e 0x6ffff803f8fffff8

def z139 : W := mkw 0x46fff3a1b0000000 0x046fff3a1b000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z140 : W := mkw 0x46fff7e1bfffe1b4 0x746fff7e1bfffe1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z141 : W := mkw 0xd6116100a0000000 0x0d6116100a000000 0x0000000000000000 0x0000000000000000

def z142 : W := mkw 0xfefffbbff90a1300 0x8fefffbbff90a130 0x52fffffff18e038f 0xf52fffffff18e038

def z143 : W := mkw 0x0004806100b6e1b4 0x00004806100b6e1b 0x7f3f802381ffe3fe 0x67f3f802381ffe3f

def z144 : W := mkw 0x06b36100098c8000 0x506b36100098c800 0x50338000018e000a 0x050338000018e000

def z145 : W := mkw 0x001440e0b0b0e0b0 0x0001440e0b0b0e0b 0x6f3c43e3f1f1e3fd 0x76f3c43e3f1f1e3f

def z146 : W := mkw 0x10b06c56efedd6e1 0x710b06c56efedd6e 0xfff07c3ffffffff9 0xffff07c3ffffffff

def z147 : W := mkw 0x52b1e113a98693a5 0x152b1e113a98693a 0x50338003818e038a 0x250338003818e038

def z148 : W := mkw 0x000004400bb7f7f5 0x1000004400bb7f7f 0xfd0000000ffffff0 0x0fd0000000ffffff

def z149 : W := mkw 0xee4f93a910000000 0x0ee4f93a91000000 0x000f83c000000006 0x0000f83c00000000

def z150 : W := mkw 0x08ee803b090a1300 0x808ee803b090a130 0x52ff803f818e038e 0x652ff803f818e038

def z151 : W := mkw 0x00000c044b8196e1 0x100000c044b8196e 0xcfc07c3c7f81fff1 0xdcfc07c3c7f81fff

def z152 : W := mkw 0x010404e016716c52 0x2010404e016716c5 0xaf0c43e07e71fc75 0x5af0c43e07e71fc7

def z153 : W := mkw 0x064b1340046c4000 0x6064b1340046c400 0x300f83c0007e0006 0x0300f83c0007e000

def z154 : W := mkw 0x10000816e00016e1 0x010000816e00016e 0x0400003ff0003ff0 0x70400003ff0003ff

def z155 : W := mkw 0xfefffbbff9001200 0x0fefffbbff900120 0xc7ffffffff803f8f 0xfc7ffffffff803f8

def z156 : W := mkw 0x0000000000000000 0x0000000000000000 0x0f0040207001e071 0x50f0040207001e07

def z157 : W := mkw 0x4201810100060104 0x0420181010006010 0x10038000000e0002 0x010038000000e000

def z158 : W := mkw 0xdeb3ed17eb8196e1 0x1deb3ed17eb8196e 0xcff3fc3fff81fffb 0xfcff3fc3fff81fff

def z159 : W := mkw 0x010004400ffdec52 0x7010004400ffdec5 0xfd0000000ffffc70 0x0fd0000000ffffc7

def z160 : W := mkw 0x214c1aac50102c52 0x0214c1aac50102c5 0x06cc7ffc70003c75 0xd06cc7ffc70003c7

def z161 : W := mkw 0x064b1740066d4000 0x6064b1740066d400 0xbbcfffc00e7fc007 0x8bbcfffc00e7fc00

def z162 : W := mkw 0x4bef81fb1d7e7b14 0x84bef81fb1d7e7b1 0xf7ff83ff8ffe3f8e 0x6f7ff83ff8ffe3f8

def z163 : W := mkw 0x21041eec52316c52 0x221041eec52316c5 0x0c007ffc7001fc71 0xd0c007ffc7001fc7

def z164 : W := mkw 0x4bffc1fbbdfefbb4 0x84bffc1fbbdfefbb 0xffffc3ffffffffff 0x7ffffc3fffffffff

def z165 : W := mkw 0x10106c04e28184e1 0x110106c04e28184e 0x08007c007001c071 0x908007c007001c07

def z166 : W := mkw 0x56fffff7fffff7f5 0x756fffff7fffff7f 0xffffffffffffffff 0xffffffffffffffff

def z167 : W := mkw 0x08ee803b00000000 0x008ee803b0000000 0x02ff803f8000000e 0x602ff803f8000000

def z168 : W := mkw 0xdefbf313a0000000 0x0defbf313a000000 0x02ffffc38000000f 0xa02ffffc38000000

def z169 : W := mkw 0x0000044002a5c000 0x70000044002a5c00 0x080000000001c000 0x0080000000001c00

def z170 : W := mkw 0xfeffffbff2010440 0x0feffffbff201044 0x8ffffffffe01fc7f 0xf8ffffffffe01fc7

def z171 : W := mkw 0x16b36d16eb8d96e1 0x516b36d16eb8d96e 0xdff3fc3fff8ffffb 0xfdff3fc3fff8ffff

def z172 : W := mkw 0x06fb61000dcc8000 0x506fb61000dcc800 0xf3ff80000ffe000e 0x0f3ff80000ffe000

def z173 : W := mkw 0x0000000000122100 0x0000000000012210 0x7500000001fe2380 0x07500000001fe238

def z174 : W := mkw 0x420581e110366114 0x0420581e11036611 0x773f83e381fe238e 0x6773f83e381fe238

def z175 : W := mkw 0xbcee3abe50000000 0x0bcee3abe5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z176 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0x48307c03f181c3f9 0xb48307c03f181c3f

def z177 : W := mkw 0x4211c101a08681a4 0x04211c101a08681a 0x5f33c023f18fe3fb 0x75f33c023f18fe3f

def z178 : W := mkw 0x09ee80fb1d7a7b10 0x809ee80fb1d7a7b1 0xffffc3ffffffffff 0x7ffffc3fffffffff

def z179 : W := mkw 0x0211414000b6e1b4 0x00211414000b6e1b 0x7f3fc3c001ffe3ff 0x07f3fc3c001ffe3f

def z180 : W := mkw 0xfefffbbff00016e1 0x0fefffbbff00016e 0x06fffffff0003fff 0xf06fffffff0003ff

def z181 : W := mkw 0x10a00816e90016e1 0x010a00816e90016e 0xc7f0003fff803ff8 0x7c7f0003fff803ff

def z182 : W := mkw 0xf90488bff0123b00 0x8f90488bff0123b0 0x0400003ff0003f80 0x70400003ff0003f8

def z183 : W := mkw 0x0904802900122900 0x8090480290012290 0x0000000000000000 0x0000000000000000

def z184 : W := mkw 0xdeb3e113a98c8000 0x5deb3e113a98c800 0x50338003818e000a 0x250338003818e000

def z185 : W := mkw 0x635dd3e9b4f6e9b6 0x2635dd3e9b4f6e9b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z186 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0xc0f03c1f8f801f88 0xac0f03c1f8f801f8

def z187 : W := mkw 0xffffffbff6410c42 0x2ffffffbff6410c4 0x82fffffffe001c0f 0xf82fffffffe001c0

def z188 : W := mkw 0x0100000000123b00 0x80100000000123b0 0x0400000000003f80 0x00400000000003f8

def z189 : W := mkw 0x46fff7e11fffe114 0x746fff7e11fffe11 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z190 : W := mkw 0xfe5ffbadf0000000 0x0fe5ffbadf000000 0x000fffc070000007 0x9000fffc07000000

def z191 : W := mkw 0x09a280130d5a3b00 0x809a280130d5a3b0 0xf53380038ffe3f8a 0x2f53380038ffe3f8

def z192 : W := mkw 0x021145400fedc000 0x7021145400fedc00 0xfb3fc3c00fffc00f 0x0fb3fc3c00fffc00

def z193 : W := mkw 0x31b46cbefb91bef3 0x131b46cbefb91bef 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z194 : W := mkw 0x0000040002010440 0x0000004000201044 0x8d0000000e01fc70 0x08d0000000e01fc7

def z195 : W := mkw 0xfffffbbff0102c52 0x0fffffbbff0102c5 0x06fffffff0003c7f 0xf06fffffff0003c7

def z196 : W := mkw 0x065b774006edc000 0x7065b774006edc00 0x380fffc0007fc007 0x8380fffc0007fc00

def z197 : W := mkw 0x10b06c16e2010440 0x010b06c16e201044 0x8ff07c3ffe01fc79 0xf8ff07c3ffe01fc7

def z198 : W := mkw 0x094e803b045a3b00 0x8094e803b045a3b0 0x340f803f807e3f86 0x6340f803f807e3f8

def z199 : W := mkw 0x42114180b0000000 0x042114180b000000 0x000043c070000001 0x1000043c07000000

def z200 : W := mkw 0x214c12e814706812 0x2214c12e81470681 0x2f0c43e07071e075 0x52f0c43e07071e07

def z201 : W := mkw 0x094e8029045a2900 0x8094e8029045a290 0x300f8000007e0006 0x0300f8000007e000

def z202 : W := mkw 0x09ee803b045a2900 0x809ee803b045a290 0x32ff803f807e000e 0x632ff803f807e000

def z203 : W := mkw 0x0100000004502800 0x0010000000450280 0xa50000000e703c00 0x0a50000000e703c0

def z204 : W := mkw 0x00a024000b010000 0x100a024000b01000 0x80c03c000e000000 0x880c03c000e00000

def z205 : W := mkw 0x46b3e101a98e81a4 0x546b3e101a98e81a 0x50338003818e038a 0x250338003818e038

def z206 : W := mkw 0x064b130000000000 0x0064b13000000000 0x000f83c000000006 0x0000f83c00000000

def z207 : W := mkw 0x000000000d480000 0x0000000000d48000 0xf10000000ffe0000 0x0f10000000ffe000

def z208 : W := mkw 0xfefffffff2214452 0x2fefffffff221445 0x0afffffff001c07f 0xf0afffffff001c07

def z209 : W := mkw 0x4ab3c113a98e93a4 0x84ab3c113a98e93a 0x50338003818e038a 0x250338003818e038

def z210 : W := mkw 0xe80480a910000000 0x0e80480a91000000 0x0000000000000000 0x0000000000000000

def z211 : W := mkw 0xfffffbbffd481a00 0x8fffffbbffd481a0 0x82fffffffe001c0f 0xf82fffffffe001c0

def z212 : W := mkw 0x08ee803b00122100 0x008ee803b0012210 0x77ff803f81fe238e 0x677ff803f81fe238

def z213 : W := mkw 0x10fa6c16efc996e1 0x110fa6c16efc996e 0xfffffc3fffffffff 0xffffffc3ffffffff

def z214 : W := mkw 0x06fb77400fedd6e1 0x706fb77400fedd6e 0xffffffc00fffffff 0x8ffffffc00ffffff

def z215 : W := mkw 0xf75d7fecf6716c52 0x2f75d7fecf6716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z216 : W := mkw 0x610488adf0122df6 0x0610488adf0122df 0x0400003ff0003ff0 0x70400003ff0003ff

def z217 : W := mkw 0x73fdfffffff7fff7 0x373fdfffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z218 : W := mkw 0xf8b4e8bff0000000 0x0f8b4e8bff000000 0x02f07c3ff0000009 0xf02f07c3ff000000

def z219 : W := mkw 0x00000000098c8000 0x500000000098c800 0x50000000018e0000 0x050000000018e000

def z220 : W := mkw 0xffffffffff7b7f52 0xaffffffffff7b7f5 0xffffffffffffffff 0xffffffffffffffff

def z221 : W := mkw 0x02fb41400decc000 0x002fb41400decc00 0xfbffc3c00fffc00f 0x0fbffc3c00fffc00

def z222 : W := mkw 0xfefffbfff0a4c0b4 0x0fefffbfff0a4c0b 0x0afffffff001c07f 0xf0afffffff001c07

def z223 : W := mkw 0x00a0001209001200 0x000a000120900120 0x4030000381800388 0x2403000038180038

def z224 : W := mkw 0x52116dc4f2a5c4f5 0x152116dc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z225 : W := mkw 0x0100004004706812 0x2010000400470681 0x2000000000700000 0x0200000000070000

def z226 : W := mkw 0x16fb7b16e0000000 0x016fb7b16e000000 0x02fffffff000000f 0xf02fffffff000000

def z227 : W := mkw 0x204c1eec56614000 0x2204c1eec5661400 0xabcc7ffc7e71c005 0xdabcc7ffc7e71c00

def z228 : W := mkw 0x00ea04400fedc000 0x700ea04400fedc00 0xfbff80000fffc00e 0x0fbff80000fffc00

def z229 : W := mkw 0x21040cac52112c52 0x021040cac52112c5 0x8fc07c3c7e01fc71 0xd8fc07c3c7e01fc7

def z230 : W := mkw 0x00b064000b818000 0x100b064000b81800 0xcbf07c000f81c009 0x8cbf07c000f81c00

def z231 : W := mkw 0x0000000000000000 0x0000000000000000 0x87c0003c0e003c00 0x487c0003c0e003c0

def z232 : W := mkw 0xf65d7bacf0000000 0x0f65d7bacf000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z233 : W := mkw 0x014c046806716c52 0x2014c046806716c5 0xafcc003c0e71fc74 0x4afcc003c0e71fc7

def z234 : W := mkw 0xfffffffffff1fef3 0x3fffffffffff1fef 0xeffffffffff1ffff 0xfeffffffffff1fff

def z235 : W := mkw 0x500488b7f01237f5 0x0500488b7f01237f 0x0400003ff0003ff0 0x70400003ff0003ff

def z236 : W := mkw 0xfffffbbff0123b00 0x8fffffbbff0123b0 0x06fffffff0003f8f 0xf06fffffff0003f8

def z237 : W := mkw 0x4215c5e1bfffe1b4 0x74215c5e1bfffe1b 0xff3fc3e3ffffe3ff 0x7ff3fc3e3ffffe3f

def z238 : W := mkw 0x16fb7f16eb8196e1 0x116fb7f16eb8196e 0xcfffffffff81ffff 0xfcfffffffff81fff

def z239 : W := mkw 0x01ec003a0d503a00 0x001ec003a0d503a0 0xe7fc003f8ff03f8c 0x6e7fc003f8ff03f8

def z240 : W := mkw 0x4b15c1fbb0b6fbb4 0x84b15c1fbb0b6fbb 0x7f3fc3fff1ffffff 0x77f3fc3fff1fffff

def z241 : W := mkw 0x09fee43b0fdbbb00 0x909fee43b0fdbbb0 0xfffffc3f8fffff8f 0xefffffc3f8fffff8

def z242 : W := mkw 0x09a6803b091a3b00 0x809a6803b091a3b0 0x5433803f818e3f8a 0x65433803f818e3f8

def z243 : W := mkw 0xfeffffffffffe1b4 0x7feffffffffffe1b 0xffffffffffffe3ff 0xfffffffffffffe3f

def z244 : W := mkw 0x00ea00120d481200 0x000ea00120d48120 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z245 : W := mkw 0x14ea3e164f491641 0x714ea3e164f49164 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z246 : W := mkw 0x12b16d56eba5d6e1 0x112b16d56eba5d6e 0xffffffffffffffff 0xffffffffffffffff

def z247 : W := mkw 0x0010640002818000 0x1001064000281800 0x08007c000001c001 0x808007c000001c00

def z248 : W := mkw 0x00040ce452316450 0x000040ce45231645 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z249 : W := mkw 0x0deeb63b0f5b3b00 0xf0deeb63b0f5b3b0 0xf7ffbc3f8ffe3f8e 0xef7ffbc3f8ffe3f8

def z250 : W := mkw 0x20001ec452214452 0x220001ec45221445 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z251 : W := mkw 0x000400e010b6e1b4 0x0000400e010b6e1b 0x7f0c43e071ffe3f5 0x57f0c43e071ffe3f

def z252 : W := mkw 0x00104400ab8196e1 0x100104400ab8196e 0xcf304023ff81fff9 0x7cf304023ff81fff

def z253 : W := mkw 0x10b06816e00016e1 0x010b06816e00016e 0x06f07c3ff0003ff9 0xf06f07c3ff0003ff

def z254 : W := mkw 0x18b2e013a98a93a1 0x918b2e013a98a93a 0x50338003818e038a 0x250338003818e038

def z255 : W := mkw 0x4affc1fbb0b6e1b4 0x04affc1fbb0b6e1b 0x7fffc3fff1ffe3ff 0x77fffc3fff1ffe3f

def z256 : W := mkw 0x420581a110000000 0x0420581a11000000 0x000f83c000000006 0x0000f83c00000000

def z257 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0x380fc3c0707fc077 0x1380fc3c0707fc07

def z258 : W := mkw 0x02114140a0a4c0a0 0x002114140a0a4c0a 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z259 : W := mkw 0x67ffffedffffedf6 0x767ffffedffffedf 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0xfefffbbff01221b4 0x0fefffbbff01221b 0x06fffffff00023ff 0xf06fffffff00023f

def z261 : W := mkw 0x00f876400fe1c000 0x300f876400fe1c00 0xebfc7fc00ff1c00d 0x8ebfc7fc00ff1c00

def z262 : W := mkw 0x6bffdffffffffff6 0xa6bffdffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z263 : W := mkw 0x0ffb775a0fedda00 0xf0ffb775a0fedda0 0xfbffffdc0fffdc0f 0x8fbffffdc0fffdc0

def z264 : W := mkw 0x000004400fffe1b4 0x7000004400fffe1b 0xfd0000000fffe3f0 0x0fd0000000fffe3f

def z265 : W := mkw 0x0100044006f7edf6 0x20100044006f7edf 0xfd0000000ffffff0 0x0fd0000000ffffff

def z266 : W := mkw 0x09ee847b0f7b7f52 0xa09ee847b0f7b7f5 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z267 : W := mkw 0x4215c1a1b08080a0 0x04215c1a1b08080a 0x4f3fc3e3f181e3ff 0x74f3fc3e3f181e3f

def z268 : W := mkw 0x21040cec56716c52 0x221040cec56716c5 0xad00003c7e71fc70 0x5ad00003c7e71fc7

def z269 : W := mkw 0x10b06c16e28184e1 0x110b06c16e28184e 0x0af07c3ff001c079 0xf0af07c3ff001c07

def z270 : W := mkw 0xee5fd3e9b0b6e1b4 0x0ee5fd3e9b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z271 : W := mkw 0x08ea001a00000000 0x008ea001a0000000 0x00c0001c00000000 0x000c0001c0000000

def z272 : W := mkw 0x200408ac50000000 0x0200408ac5000000 0x0000003c70000000 0x50000003c7000000

def z273 : W := mkw 0x00000400028184e1 0x100000400028184e 0x080000000001c070 0x0080000000001c07

def z274 : W := mkw 0x0eb3e113098e9300 0xd0eb3e113098e930 0x50338003818e038a 0x250338003818e038

def z275 : W := mkw 0xfefff3bbb0000000 0x0fefff3bbb000000 0x003f83c38000000e 0x2003f83c38000000

def z276 : W := mkw 0x00b06c044b818440 0x100b06c044b81844 0xcff07c3c7f81fc79 0xdcff07c3c7f81fc7

def z277 : W := mkw 0xf84c9abff0000000 0x0f84c9abff000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z278 : W := mkw 0x010004000fdbbfe1 0x9010004000fdbbfe 0xfd0000000ffffff0 0x0fd0000000ffffff

def z279 : W := mkw 0x52b1ed17eb8797e5 0x152b1ed17eb8797e 0xdff3fc3fff8ffffb 0xfdff3fc3fff8ffff

def z280 : W := mkw 0x10b06412ab8192a1 0x110b06412ab8192a 0xcbf07c038f81c389 0xacbf07c038f81c38

def z281 : W := mkw 0x4211c141a0a6c1a4 0x04211c141a0a6c1a 0x7b3fc3c381ffc38f 0x27b3fc3c381ffc38

def z282 : W := mkw 0x10b06c16eb011641 0x110b06c16eb01164 0x82f07c3ffe001c09 0xf82f07c3ffe001c0

def z283 : W := mkw 0xbdea3e1e46410c42 0x2bdea3e1e46410c4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z284 : W := mkw 0x00b0600000000000 0x000b060000000000 0x02f07c0000000009 0x802f07c000000000

def z285 : W := mkw 0x214c12e814706812 0x2214c12e81470681 0xa7cc03fc0e703c04 0x4a7cc03fc0e703c0

def z286 : W := mkw 0xf90488bff0102c52 0x0f90488bff0102c5 0x0400003ff0003c70 0x70400003ff0003c7

def z287 : W := mkw 0x014c002804502800 0x0014c00280450280 0xa7cc003c0e703c04 0x4a7cc003c0e703c0

def z288 : W := mkw 0xeeef93bb10000000 0x0eeef93bb1000000 0x02ff83ff8000000e 0x602ff83ff8000000

def z289 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0xb0cf801c0e7e1c06 0x0b0cf801c0e7e1c0

def z290 : W := mkw 0x46fff7e1bfedc000 0x746fff7e1bfedc00 0xfbffffe3ffffc00f 0xffbffffe3ffffc00

def z291 : W := mkw 0xfefffbbff98c8000 0x5fefffbbff98c800 0x52fffffff18e000f 0xf52fffffff18e000

def z292 : W := mkw 0x04a2200009080000 0x504a220000908000 0x0000000000000000 0x0000000000000000

def z293 : W := mkw 0x09ea001a0d481a00 0x809ea001a0d481a0 0xf3ff801c0ffe1c0e 0x0f3ff801c0ffe1c0

def z294 : W := mkw 0x09fec03baddabba0 0x809fec03baddabba 0xffffc03fffffffff 0x7ffffc03ffffffff

def z295 : W := mkw 0x5215c9f7f0b6f7f5 0x05215c9f7f0b6f7f 0x7f3fc3fff1ffffff 0x77f3fc3fff1fffff

def z296 : W := mkw 0xdefbf753afedc000 0x7defbf753afedc00 0xfbffffc38fffc00f 0xafbffffc38fffc00

def z297 : W := mkw 0xb4003a0440000000 0x0b4003a044000000 0x00003c0000000000 0x800003c000000000

def z298 : W := mkw 0x30fc7abef0000000 0x030fc7abef000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z299 : W := mkw 0x11b06c56eff1fef3 0x311b06c56eff1fef 0xeff07c3ffff1fff9 0xfeff07c3ffff1fff

def z300 : W := mkw 0x204c12a810000000 0x0204c12a81000000 0x000c03c000000004 0x0000c03c00000000

def z301 : W := mkw 0x20481ec456614452 0x220481ec45661445 0xabcc7fc07e71c075 0x9abcc7fc07e71c07

def z302 : W := mkw 0x0048120000000000 0x0004812000000000 0x02cc7fc000000005 0x802cc7fc00000000

def z303 : W := mkw 0x00b06400ab8180a0 0x100b06400ab8180a 0xcff07c23ff81e3f9 0xfcff07c23ff81e3f

def z304 : W := mkw 0x26ff7fec5fedc000 0x726ff7fec5fedc00 0xfbfffffc7fffc00f 0xdfbfffffc7fffc00

def z305 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z306 : W := mkw 0x0211414000a4c000 0x00211414000a4c00 0x080043c00001c001 0x0080043c00001c00

def z307 : W := mkw 0xefef93bb1d5a3b00 0x8efef93bb1d5a3b0 0xf7ff83ff8ffe3f8e 0x6f7ff83ff8ffe3f8

def z308 : W := mkw 0x46fbf741afefc1a4 0x746fbf741afefc1a 0xfbffffc38fffc38f 0xafbffffc38fffc38

def z309 : W := mkw 0x29ee9abf5d5a3b00 0x829ee9abf5d5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z310 : W := mkw 0x214c1e2c46512c42 0x2214c1e2c46512c4 0xa7cc3c3c0e703c04 0xca7cc3c3c0e703c0

def z311 : W := mkw 0x06fb734000a4c000 0x006fb734000a4c00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z312 : W := mkw 0x62115fc4f2a5c4f6 0x262115fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z313 : W := mkw 0x625ddbadf0000000 0x0625ddbadf000000 0x02fffffff000000f 0xf02fffffff000000

def z314 : W := mkw 0x214c1eec56f7edf6 0x2214c1eec56f7edf 0xffcc7ffc7ffffff5 0xdffcc7ffc7ffffff

def z315 : W := mkw 0x10b06816e98096e1 0x110b06816e98096e 0x4430003ff1803ff8 0x74430003ff1803ff

def z316 : W := mkw 0x4211c1c1b0a6c1b4 0x04211c1c1b0a6c1b 0x5833c3c3f18fc3fb 0x35833c3c3f18fc3f

def z317 : W := mkw 0x010004400ffffb00 0xf010004400ffffb0 0xfd0000000fffff80 0x0fd0000000fffff8

def z318 : W := mkw 0x290488bf50123f52 0x8290488bf50123f5 0x0400003ff0003ff0 0x70400003ff0003ff

def z319 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0x88c07fc00e01c001 0x888c07fc00e01c00

def z320 : W := mkw 0x20041ee452316452 0x220041ee45231645 0x2f0c7fe07071e075 0xd2f0c7fe07071e07

def z321 : W := mkw 0x0000040002010000 0x0000004000201000 0x8bc07c000e01c001 0x88bc07c000e01c00

def z322 : W := mkw 0xfefffbbff0122100 0x0fefffbbff012210 0x77fffffff1fe238f 0xf77fffffff1fe238

def z323 : W := mkw 0x37ff7ffefffdfef3 0x737ff7ffefffdfef 0xffffffffffffffff 0xffffffffffffffff

def z324 : W := mkw 0x0000001200001200 0x0000000120000120 0x0400003f80003f80 0x60400003f80003f8

def z325 : W := mkw 0x4315c1e1bdfefbb4 0x84315c1e1bdfefbb 0xff3fc3e3ffffffff 0x7ff3fc3e3fffffff

def z326 : W := mkw 0x06eb37400f6d4000 0x706eb37400f6d400 0xb0cfbfc00e7e0006 0x8b0cfbfc00e7e000

def z327 : W := mkw 0x0004802100122100 0x0000480210012210 0x0400002380002380 0x6040000238000238

def z328 : W := mkw 0x29ee88bf5d5a3f52 0x829ee88bf5d5a3f5 0xf7ff803ffffe3ffe 0x7f7ff803ffffe3ff

def z329 : W := mkw 0xfa15c9fff0b6e1b4 0x0fa15c9fff0b6e1b 0x7f3fc3fff1ffe3ff 0x77f3fc3fff1ffe3f

def z330 : W := mkw 0x00000000090a1300 0x800000000090a130 0x50000000018e0380 0x050000000018e038

def z331 : W := mkw 0x06fb7300098c8000 0x506fb7300098c800 0x52ffffc0018e000f 0x852ffffc0018e000

def z332 : W := mkw 0x0048160006410000 0x2004816000641000 0x80c03c000e000000 0x880c03c000e00000

def z333 : W := mkw 0xfffffbbff45a2900 0x8fffffbbff45a290 0x32fffffff07e000f 0xf32fffffff07e000

def z334 : W := mkw 0x10000012a00012a1 0x010000012a00012a 0x0000000380000380 0x2000000038000038

def z335 : W := mkw 0x000480e110326110 0x0000480e11032611 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z336 : W := mkw 0x04ea320000000000 0x004ea32000000000 0x00c03c0000000000 0x800c03c000000000

def z337 : W := mkw 0x064b17400fedc000 0x7064b17400fedc00 0xf90f83c00fffc006 0x0f90f83c00fffc00

def z338 : W := mkw 0x00a2000009080000 0x000a200000908000 0x50338000018e000a 0x050338000018e000

def z339 : W := mkw 0x014c00280d5a3b00 0x8014c00280d5a3b0 0xf7cc003c0ffe3f84 0x4f7cc003c0ffe3f8

def z340 : W := mkw 0x000400a010102010 0x0000400a01010201 0x0400002070002070 0x5040000207000207

def z341 : W := mkw 0xfeefbbbf50000000 0x0feefbbbf5000000 0x00cfbfdc00000006 0x800cfbfdc0000000

def z342 : W := mkw 0x214c1eac56410c42 0x2214c1eac56410c4 0x82cc7ffc7e001c05 0xd82cc7ffc7e001c0

def z343 : W := mkw 0x42ffc1e1bdfee1b4 0x042ffc1e1bdfee1b 0xffffc3e3ffffe3ff 0x7ffffc3e3ffffe3f

def z344 : W := mkw 0x1904883fe0123fe1 0x81904883fe0123fe 0x0400003ff0003ff0 0x70400003ff0003ff

def z345 : W := mkw 0x46fb77c0bfedc0b4 0x746fb77c0bfedc0b 0xfbffffc07fffc07f 0x9fbffffc07fffc07

def z346 : W := mkw 0xfeffffbffb011641 0x1feffffbffb01164 0x82fffffffe001c0f 0xf82fffffffe001c0

def z347 : W := mkw 0x06fb7340046c4000 0x606fb7340046c400 0x32ffffc0007e000f 0x832ffffc0007e000

def z348 : W := mkw 0x01ee00280d582800 0x001ee00280d58280 0xf7ff803c0ffe3c0e 0x4f7ff803c0ffe3c0

def z349 : W := mkw 0xfefffbbff08080a0 0x0fefffbbff08080a 0x4ffffffff181e3ff 0xf4ffffffff181e3f

def z350 : W := mkw 0x25ea3e0c4f490c42 0x725ea3e0c4f490c4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z351 : W := mkw 0xf6117fc4f2214452 0x2f6117fc4f221445 0x08007fc07001c071 0x908007fc07001c07

def z352 : W := mkw 0x4211c101a0000000 0x04211c101a000000 0x003380038000000a 0x2003380038000000

def z353 : W := mkw 0x2000088450000452 0x0200008845000045 0x0000000070000070 0x1000000007000007

def z354 : W := mkw 0xd8008013a0000000 0x0d8008013a000000 0x0000000380000000 0x2000000038000000

def z355 : W := mkw 0x10b06412ab8196e1 0x110b06412ab8196e 0xcd3000038f81fff8 0x2cd3000038f81fff

def z356 : W := mkw 0xf6fb7b84f0000000 0x0f6fb7b84f000000 0x02ffffc07000000f 0x902ffffc07000000

def z357 : W := mkw 0x10000c16e20116e1 0x010000c16e20116e 0x8fc07c3ffe01fff1 0xf8fc07c3ffe01fff

def z358 : W := mkw 0x29ee1efe5f797e52 0xa29ee1efe5f797e5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z359 : W := mkw 0x0148164006716c52 0x20148164006716c5 0xafcc7fc00e71fc75 0x8afcc7fc00e71fc7

def z360 : W := mkw 0x10106804e0000000 0x010106804e000000 0x00007c0070000001 0x900007c007000000

def z361 : W := mkw 0x16fb7f56efedc000 0x716fb7f56efedc00 0xfbffffffffffc00f 0xffbffffffffffc00

def z362 : W := mkw 0x2fffffff5fffff52 0xf2fffffff5fffff5 0xffffffffffffffff 0xffffffffffffffff

def z363 : W := mkw 0x400480e1b03261b4 0x0400480e1b03261b 0x2f0c43e3f071e3f5 0x72f0c43e3f071e3f

def z364 : W := mkw 0x06ff77e01ffde010 0x706ff77e01ffde01 0xffffffe07fffe07f 0xdffffffe07fffe07

def z365 : W := mkw 0x210408ec50306c52 0x0210408ec50306c5 0x2f0c43fc7071fc75 0x52f0c43fc7071fc7

def z366 : W := mkw 0x20001a8450000000 0x020001a845000000 0x00007fc070000001 0x900007fc07000000

def z367 : W := mkw 0xdeffe13ba0000000 0x0deffe13ba000000 0x02ff803f8000000e 0x602ff803f8000000

def z368 : W := mkw 0x294e9eed567b6d52 0xa294e9eed567b6d5 0xbfcffffc7e7ffc77 0xdbfcffffc7e7ffc7

def z369 : W := mkw 0x21001ec456716c52 0x221001ec456716c5 0xad007fc07e71fc71 0x9ad007fc07e71fc7

def z370 : W := mkw 0x4215c1e1b0a4c0b4 0x04215c1e1b0a4c0b 0x0a3fc3e3f001c07f 0x70a3fc3e3f001c07

def z371 : W := mkw 0x0611610000848000 0x5061161000084800 0x0000000000000000 0x0000000000000000

def z372 : W := mkw 0x06fb77520fedd200 0x706fb77520fedd20 0xffffffff8fffff8f 0xeffffffff8fffff8

def z373 : W := mkw 0x10b06816e98092a1 0x110b06816e98092a 0x42f07c3ff1800389 0xf42f07c3ff180038

def z374 : W := mkw 0xfefffbfff0a4c000 0x0fefffbfff0a4c00 0x7bfffffff1ffc00f 0xf7bfffffff1ffc00

def z375 : W := mkw 0x26117fc452a5c452 0x726117fc452a5c45 0x08007fc07001c071 0x908007fc07001c07

def z376 : W := mkw 0x52b16dd6fba5d6f5 0x152b16dd6fba5d6f 0xcff07fffff81fff9 0xfcff07fffff81fff

def z377 : W := mkw 0x16b36112a98c92a1 0x516b36112a98c92a 0x50338003818e038a 0x250338003818e038

def z378 : W := mkw 0x6315c9edf0b6edf6 0x06315c9edf0b6edf 0x7f3fc3fff1ffffff 0x77f3fc3fff1fffff

def z379 : W := mkw 0x0211410000000000 0x0021141000000000 0x023fc3c00000000f 0x0023fc3c00000000

def z380 : W := mkw 0x27ff7fec56716c52 0x227ff7fec56716c5 0xaffffffc7e71fc7f 0xdaffffffc7e71fc7

def z381 : W := mkw 0x000004000f490000 0x7000004000f49000 0x800000000e000000 0x0800000000e00000

def z382 : W := mkw 0x010004400f7b7f52 0xa010004400f7b7f5 0xfd0000000ffffff0 0x0fd0000000ffffff

def z383 : W := mkw 0xdfffe13bad5a3b00 0x8dfffe13bad5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z384 : W := mkw 0x40000080b00000b4 0x040000080b00000b 0x0000000070000070 0x1000000007000007

def z385 : W := mkw 0xf0000884f0000000 0x0f0000884f000000 0x0000000070000000 0x1000000007000000

def z386 : W := mkw 0x0100040006410c42 0x20100040006410c4 0x800000000e001c00 0x0800000000e001c0

def z387 : W := mkw 0x08ea80130d4a1300 0x808ea80130d4a130 0xf3ff80038ffe038e 0x2f3ff80038ffe038

def z388 : W := mkw 0x30fc7ebefb8196e1 0x130fc7ebefb8196e 0xcffc7fffff81fffd 0xfcffc7fffff81fff

def z389 : W := mkw 0xeefff3a910000000 0x0eefff3a91000000 0x02ffffc00000000f 0x802ffffc00000000

def z390 : W := mkw 0x0000000000000000 0x0000000000000000 0x4730002381802388 0x6473000238180238

def z391 : W := mkw 0xef4f93e914706812 0x2ef4f93e91470681 0x200f83c000700006 0x0200f83c00070000

def z392 : W := mkw 0x06fb77400fffe1b4 0x706fb77400fffe1b 0xffffffc00fffe3ff 0x8ffffffc00fffe3f

def z393 : W := mkw 0xf94c9efff6716c52 0x2f94c9efff6716c5 0xafcc7ffffe71fc75 0xfafcc7ffffe71fc7

def z394 : W := mkw 0x214c1aac54502800 0x0214c1aac5450280 0xa7cc7ffc7e703c05 0xda7cc7ffc7e703c0

def z395 : W := mkw 0x0611730000000000 0x0061173000000000 0x00007fc000000001 0x800007fc00000000

def z396 : W := mkw 0x0211410000848000 0x0021141000084800 0x50338000018e000a 0x050338000018e000

def z397 : W := mkw 0x00ea000000000000 0x000ea00000000000 0x02ff80000000000e 0x002ff80000000000

def z398 : W := mkw 0x28ee9abf50000000 0x028ee9abf5000000 0x02fffffff000000f 0xf02fffffff000000

def z399 : W := mkw 0x0000080440000000 0x0000008044000000 0x02c07c3c70000001 0xd02c07c3c7000000

def z400 : W := mkw 0x014c002804502800 0x0014c00280450280 0x200c000000700004 0x0200c00000070000

def z401 : W := mkw 0x634d93e914766916 0x2634d93e91476691 0x300f83c0007e0006 0x0300f83c0007e000

def z402 : W := mkw 0x20481a0c40000000 0x020481a0c4000000 0x00c03c1c00000000 0x800c03c1c0000000

def z403 : W := mkw 0xbcfa7e1eeb8196e1 0x1bcfa7e1eeb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z404 : W := mkw 0x10104816e08096e1 0x010104816e08096e 0x4f30403ff181fff9 0x74f30403ff181fff

def z405 : W := mkw 0x16117f44e2a5c4e1 0x716117f44e2a5c4e 0x08007fc07001c071 0x908007fc07001c07

def z406 : W := mkw 0x42114100a08480a4 0x042114100a08480a 0x0000000000000000 0x0000000000000000

def z407 : W := mkw 0x06b365000b8d8000 0x506b365000b8d800 0xdbf3fc000f8fc00b 0x8dbf3fc000f8fc00

def z408 : W := mkw 0x10b06012a98092a1 0x110b06012a98092a 0x4f304023f181e3f9 0x74f304023f181e3f

def z409 : W := mkw 0xdeb7e1b3b0000000 0x0deb7e1b3b000000 0x023fc3e3f000000f 0x7023fc3e3f000000

def z410 : W := mkw 0x004a000004480000 0x0004a00000448000 0x300f8000007e0006 0x0300f8000007e000

def z411 : W := mkw 0x0ffff33b0d5a3b00 0x80ffff33b0d5a3b0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z412 : W := mkw 0x10b06c164b819641 0x110b06c164b81964 0xcbf07c1c0f81dc09 0x8cbf07c1c0f81dc0

def z413 : W := mkw 0x00104000a08080a0 0x000104000a08080a 0x080040007001c071 0x1080040007001c07

def z414 : W := mkw 0x614c9eedf6736df6 0x2614c9eedf6736df 0xafcc7ffffe71fff5 0xfafcc7ffffe71fff

def z415 : W := mkw 0xfeffffbffb818000 0x1feffffbffb81800 0xcbffffffff81c00f 0xfcbffffffff81c00

def z416 : W := mkw 0x06fb77000fcd8000 0x706fb77000fcd800 0xd0f3bc000f8e000a 0x8d0f3bc000f8e000

def z417 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0x0c0043e3f001e3f1 0x70c0043e3f001e3f

def z418 : W := mkw 0xfefbfb1fe0000000 0x0fefbfb1fe000000 0x00f3bc1f8000000a 0xa00f3bc1f8000000

def z419 : W := mkw 0x004c002800000000 0x0004c00280000000 0x02cc003c00000004 0x402cc003c0000000

def z420 : W := mkw 0xdeb3e113a90a1300 0x8deb3e113a90a130 0x50338003818e038a 0x250338003818e038

def z421 : W := mkw 0xee4f93e9146c4000 0x6ee4f93e9146c400 0x300f83c0007e0006 0x0300f83c0007e000

def z422 : W := mkw 0x39fefefffffbfff3 0xb39fefefffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z423 : W := mkw 0x19b4ec3feb93bfe1 0x919b4ec3feb93bfe 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z424 : W := mkw 0x420581e1b03661b4 0x0420581e1b03661b 0x340f83e3f07e23f6 0x7340f83e3f07e23f

def z425 : W := mkw 0x08ee803b0d480000 0x008ee803b0d48000 0xf3ff803f8ffe000e 0x6f3ff803f8ffe000

def z426 : W := mkw 0xbdea3a1e4d481a00 0x8bdea3a1e4d481a0 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z427 : W := mkw 0x004816400fedc000 0x7004816400fedc00 0xfbcc7fc00fffc005 0x8fbcc7fc00fffc00

def z428 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0x280c7fc07071c075 0x9280c7fc07071c07

def z429 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0xa0cc3fdc0e701c04 0x8a0cc3fdc0e701c0

def z430 : W := mkw 0xfe4f9bbff0000000 0x0fe4f9bbff000000 0x000f83fff0000006 0x7000f83fff000000

def z431 : W := mkw 0x4b4f81e9147e6914 0x84b4f81e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z432 : W := mkw 0x29ee92fb1d7a7b12 0xa29ee92fb1d7a7b1 0xf7ff83ff8ffe3f8e 0x6f7ff83ff8ffe3f8

def z433 : W := mkw 0x00000000000016e1 0x000000000000016e 0x0400000000003ff0 0x00400000000003ff

def z434 : W := mkw 0x42b5c1f3b9b6f3b4 0x042b5c1f3b9b6f3b 0xffffc3ffffffffff 0x7ffffc3fffffffff

def z435 : W := mkw 0x010000000d481a00 0x8010000000d481a0 0x800000000e001c00 0x0800000000e001c0

def z436 : W := mkw 0x30107ec4f2a1c4f3 0x330107ec4f2a1c4f 0x08007fc07001c071 0x908007fc07001c07

def z437 : W := mkw 0xfffffbbff4502800 0x0fffffbbff450280 0xa7fffffffe703c0f 0xfa7fffffffe703c0

def z438 : W := mkw 0x10a02c16eb0116e1 0x110a02c16eb0116e 0x84c03c3ffe003ff0 0xf84c03c3ffe003ff

def z439 : W := mkw 0x4014c0a1b092a1b4 0x04014c0a1b092a1b 0x4f304023f181e3f9 0x74f304023f181e3f

def z440 : W := mkw 0x400480a1b0000000 0x0400480a1b000000 0x00000023f0000000 0x700000023f000000

def z441 : W := mkw 0x0efff33b00000000 0x00efff33b0000000 0x02ffffff8000000f 0xe02ffffff8000000

def z442 : W := mkw 0xce03810100000000 0x0ce0381010000000 0x0003800000000002 0x0000380000000000

def z443 : W := mkw 0x0000000009001200 0x0000000000900120 0xc50000000f803f80 0x0c50000000f803f8

def z444 : W := mkw 0x52b5e1f3b9b6f3b5 0x152b5e1f3b9b6f3b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z445 : W := mkw 0x464f93e1147e6114 0x6464f93e1147e611 0x300f83c0007e0006 0x0300f83c0007e000

def z446 : W := mkw 0x1000081640001641 0x0100008164000164 0x0000001c00001c00 0x00000001c00001c0

def z447 : W := mkw 0x294e92e9147a6912 0xa294e92e9147a691 0x300f83c0007e0006 0x0300f83c0007e000

def z448 : W := mkw 0x18b2ec17eb8b97e1 0x918b2ec17eb8b97e 0xdff3fc3fff8ffffb 0xfdff3fc3fff8ffff

def z449 : W := mkw 0xdeb3e917e0000000 0x0deb3e917e000000 0x02f3fc3ff000000b 0xf02f3fc3ff000000

def z450 : W := mkw 0x10106000a08080a1 0x110106000a08080a 0x0000000000000000 0x0000000000000000

def z451 : W := mkw 0x10a0201209001201 0x110a020120900120 0x0000000000000000 0x0000000000000000

def z452 : W := mkw 0x400480a1b01221b4 0x0400480a1b01221b 0x773f8023f1fe23fe 0x7773f8023f1fe23f

def z453 : W := mkw 0xfe15fbbff0000000 0x0fe15fbbff000000 0x00007ffff0000001 0xf00007ffff000000

def z454 : W := mkw 0x0000004000306010 0x0000000400030601 0x2d0000000071e070 0x02d0000000071e07

def z455 : W := mkw 0xee5fd3a9b0000000 0x0ee5fd3a9b000000 0x023fc3e3f000000f 0x7023fc3e3f000000

def z456 : W := mkw 0x4315c5e1b6f7edf6 0x24315c5e1b6f7edf 0xff3fc3e3ffffffff 0x7ff3fc3e3fffffff

def z457 : W := mkw 0x0ffff7690fffe900 0xf0ffff7690fffe90 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z458 : W := mkw 0x06b3610000000000 0x006b361000000000 0x003380000000000a 0x0003380000000000

def z459 : W := mkw 0x19eeac3f4f5b3f41 0x919eeac3f4f5b3f4 0xf7ffbc3f8ffe3f8e 0xef7ffbc3f8ffe3f8

def z460 : W := mkw 0xf6fb7fc4ffedc000 0x7f6fb7fc4ffedc00 0xfbffffc07fffc00f 0x9fbffffc07fffc00

def z461 : W := mkw 0x0100000000102c52 0x00100000000102c5 0x0400000000003c70 0x00400000000003c7

def z462 : W := mkw 0x4215c121a096a1a4 0x04215c121a096a1a 0x773f802381fe238e 0x6773f802381fe238

def z463 : W := mkw 0xbceeba3f40000000 0x0bceeba3f4000000 0x02ffbc3f8000000e 0xe02ffbc3f8000000

def z464 : W := mkw 0x02b165400ba5c000 0x102b165400ba5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z465 : W := mkw 0x10106c04eb8196e1 0x110106c04eb8196e 0xcd007c007f81fff1 0x9cd007c007f81fff

def z466 : W := mkw 0x215c5eecf6f1ecf2 0x2215c5eecf6f1ecf 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z467 : W := mkw 0x46b7e1e1b9bee1b4 0x546b7e1e1b9bee1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z468 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0x84c0003f8e003f80 0x684c0003f8e003f8

def z469 : W := mkw 0x420581e110366114 0x0420581e11036611 0x3f0fc3e0707fe077 0x53f0fc3e0707fe07

def z470 : W := mkw 0x09ee843b0fdbbfe1 0x909ee843b0fdbbfe 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z471 : W := mkw 0x461177c0b2a5c0b4 0x7461177c0b2a5c0b 0x08007fc07001c071 0x908007fc07001c07

def z472 : W := mkw 0x4ab7c1f3b9bef3b4 0x84ab7c1f3b9bef3b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z473 : W := mkw 0xbefb7b1e40000000 0x0befb7b1e4000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z474 : W := mkw 0x0000004000204000 0x0000000400020400 0x2b0c43c00071c005 0x02b0c43c00071c00

def z475 : W := mkw 0x19fa6c1eefc99ee1 0x919fa6c1eefc99ee 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z476 : W := mkw 0x09ea001a0d481a00 0x809ea001a0d481a0 0xc7f0003f8f803f88 0x6c7f0003f8f803f8

def z477 : W := mkw 0x01a000120d5a3b00 0x801a000120d5a3b0 0xf7f0003f8ffe3f88 0x6f7f0003f8ffe3f8

def z478 : W := mkw 0xef4f9fed56716c52 0x2ef4f9fed56716c5 0xafcffffc7e71fc77 0xdafcffffc7e71fc7

def z479 : W := mkw 0x10b06012a98092a1 0x110b06012a98092a 0xc7f0003f8f803f88 0x6c7f0003f8f803f8

def z480 : W := mkw 0x4215c1a1b0122100 0x04215c1a1b012210 0x773fc3e3f1fe238f 0x7773fc3e3f1fe238

def z481 : W := mkw 0x27fb7f4c4fedcc42 0x727fb7f4c4fedcc4 0xfbffffdc0fffdc0f 0x8fbffffdc0fffdc0

def z482 : W := mkw 0xdeb3e113a08681a4 0x0deb3e113a08681a 0x50338003818e038a 0x250338003818e038

def z483 : W := mkw 0x06b177400ba5c000 0x706b177400ba5c00 0xcbf07fc00f81c009 0x8cbf07fc00f81c00

def z484 : W := mkw 0x0048124004604000 0x2004812400460400 0x200c03c000700004 0x0200c03c00070000

def z485 : W := mkw 0xfefffbfff46c4000 0x6fefffbfff46c400 0x32fffffff07e000f 0xf32fffffff07e000

def z486 : W := mkw 0xf6b17f96fb8196e1 0x1f6b17f96fb8196e 0xcff07fffff81fff9 0xfcff07fffff81fff

def z487 : W := mkw 0x09ee803b00123b00 0x809ee803b00123b0 0x06ff803f80003f8e 0x606ff803f80003f8

def z488 : W := mkw 0x31e83e1e4f411e43 0x331e83e1e4f411e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z489 : W := mkw 0x044a120004480000 0x6044a12000448000 0x0000000000000000 0x0000000000000000

def z490 : W := mkw 0x06fb7f444fedc440 0x706fb7f444fedc44 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z491 : W := mkw 0x2148120804400802 0x2214812080440080 0x0000000000000000 0x0000000000000000

def z492 : W := mkw 0xbdeeba3f4d5a3b00 0x8bdeeba3f4d5a3b0 0xf7ffbc3f8ffe3f8e 0xef7ffbc3f8ffe3f8

def z493 : W := mkw 0x1fffff7fefffffe1 0xf1fffff7fefffffe 0xffffffffffffffff 0xffffffffffffffff

def z494 : W := mkw 0x425dd7e1b6f7e1b4 0x2425dd7e1b6f7e1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z495 : W := mkw 0x4215c5e1bbb7f7f5 0x14215c5e1bbb7f7f 0xff3fc3e3ffffffff 0x7ff3fc3e3fffffff

def z496 : W := mkw 0x04ea36400f694000 0x704ea36400f69400 0xabcc7fc00e71c005 0x8abcc7fc00e71c00

def z497 : W := mkw 0x11b06c16efdbbfe1 0x911b06c16efdbbfe 0xfff07c3ffffffff9 0xffff07c3ffffffff

def z498 : W := mkw 0x200012c010204012 0x2200012c01020401 0x000003c000000000 0x0000003c00000000

def z499 : W := mkw 0xfeffffbff28184e1 0x1feffffbff28184e 0x0afffffff001c07f 0xf0afffffff001c07

def z500 : W := mkw 0xfefffbfff0366114 0x0fefffbfff036611 0x32fffffff07e000f 0xf32fffffff07e000

def z501 : W := mkw 0x08a68033091a3300 0x808a68033091a330 0x773f802381fe238e 0x6773f802381fe238

def z502 : W := mkw 0x31f87e1eefc19ee3 0x331f87e1eefc19ee 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z503 : W := mkw 0xf8b4ecbffb8196e1 0x1f8b4ecbffb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z504 : W := mkw 0x0004802100122100 0x0000480210012210 0x300f8000007e0006 0x0300f8000007e000

def z505 : W := mkw 0x0104002800102800 0x0010400280010280 0x0400003c00003c00 0x40400003c00003c0

def z506 : W := mkw 0xffffffbfffdbbfe1 0x9ffffffbfffdbbfe 0xffffffffffffffff 0xffffffffffffffff

def z507 : W := mkw 0x0000080440000440 0x0000008044000044 0x0400003c70003c70 0x50400003c70003c7

def z508 : W := mkw 0x4215c1a1b096a1b4 0x04215c1a1b096a1b 0x54338023f18e23fa 0x754338023f18e23f

def z509 : W := mkw 0x9ca2201200000000 0x09ca220120000000 0x0000000000000000 0x0000000000000000

def z510 : W := mkw 0x094a000804480800 0x8094a00080448080 0x0000000000000000 0x0000000000000000

def z511 : W := mkw 0x0f4f9369047e6900 0xe0f4f9369047e690 0x300f83c0007e0006 0x0300f83c0007e000

def z512 : W := mkw 0x400480a110122114 0x0400480a11012211 0x0000000000000000 0x0000000000000000

def z513 : W := mkw 0x274f1fec567d6c52 0x6274f1fec567d6c5 0xbfcffffc7e7ffc77 0xdbfcffffc7e7ffc7

def z514 : W := mkw 0xfa15c9bff0000000 0x0fa15c9bff000000 0x023fc3fff000000f 0x7023fc3fff000000

def z515 : W := mkw 0xbcea3e1e4f490000 0x7bcea3e1e4f49000 0x80c03c1c0e000000 0x880c03c1c0e00000

def z516 : W := mkw 0x214c1eac56512c52 0x2214c1eac56512c5 0x84c03c3c7e003c70 0xd84c03c3c7e003c7

def z517 : W := mkw 0x0904803b0d5a3b00 0x80904803b0d5a3b0 0xf500003f8ffe3f80 0x6f500003f8ffe3f8

def z518 : W := mkw 0xdeb3e113a98092a1 0x1deb3e113a98092a 0x403380038180038a 0x2403380038180038

def z519 : W := mkw 0xfeb7e9bff0000000 0x0feb7e9bff000000 0x0033803ff000000a 0x70033803ff000000

def z520 : W := mkw 0x4affc1bbb0000000 0x04affc1bbb000000 0x02ffc3fff000000f 0x702ffc3fff000000

def z521 : W := mkw 0x0efff77b0fedc000 0x70efff77b0fedc00 0xfbffffff8fffc00f 0xefbffffff8fffc00

def z522 : W := mkw 0x06fb77000b818000 0x106fb77000b81800 0xcbffffc00f81c00f 0x8cbffffc00f81c00

def z523 : W := mkw 0x0000004000a4c0b4 0x00000004000a4c0b 0x080000000001c070 0x0080000000001c07

def z524 : W := mkw 0x0904803b00123b00 0x80904803b00123b0 0x773f803f81fe3f8e 0x6773f803f81fe3f8

def z525 : W := mkw 0xfeffffbfff490000 0x7feffffbfff49000 0x82fffffffe00000f 0xf82fffffffe00000

def z526 : W := mkw 0x004c16e016716010 0x2004c16e01671601 0xafcc7fe07e71e075 0xdafcc7fe07e71e07

def z527 : W := mkw 0x010000400dfefbb4 0x8010000400dfefbb 0xfd0000000ffffff0 0x0fd0000000ffffff

def z528 : W := mkw 0x52b5edb7fb8196e1 0x152b5edb7fb8196e 0xcfffffffff81ffff 0xfcfffffffff81fff

def z529 : W := mkw 0x0bffc17b0dfefb00 0x80bffc17b0dfefb0 0xffffc3ff8fffff8f 0x6ffffc3ff8fffff8

def z530 : W := mkw 0x094e8029045a2900 0x8094e8029045a290 0x773f802381fe238e 0x6773f802381fe238

def z531 : W := mkw 0x094e80290d5a3b00 0x8094e80290d5a3b0 0xf50f80000ffe3f86 0x0f50f80000ffe3f8

def z532 : W := mkw 0x00a004120b8196e1 0x100a004120b8196e 0xcff0003f8f81fff8 0x6cff0003f8f81fff

def z533 : W := mkw 0x0259574006e5c000 0x20259574006e5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z534 : W := mkw 0x4bffc1bbbd5a3b00 0x84bffc1bbbd5a3b0 0xf7ffc3fffffe3f8f 0x7f7ffc3fffffe3f8

def z535 : W := mkw 0x09ee80290d5a2900 0x809ee80290d5a290 0xf3ff80000ffe000e 0x0f3ff80000ffe000

def z536 : W := mkw 0x10000816e0000000 0x010000816e000000 0x0000003ff0000000 0x70000003ff000000

def z537 : W := mkw 0xee4f93e910366114 0x0ee4f93e91036611 0x300f83c0007e0006 0x0300f83c0007e000

def z538 : W := mkw 0x0fef937b0d7e7b00 0xe0fef937b0d7e7b0 0xf7ff83ff8ffe3f8e 0x6f7ff83ff8ffe3f8

def z539 : W := mkw 0x10a02c164b8196e1 0x110a02c164b8196e 0xcdc03c1c0f81fff0 0x8cdc03c1c0f81fff

def z540 : W := mkw 0x21ec1efe5f717e52 0x221ec1efe5f717e5 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z541 : W := mkw 0x06fb774002a5c000 0x706fb774002a5c00 0x0affffc00001c00f 0x80affffc00001c00

def z542 : W := mkw 0xbdee3efe56716c52 0x2bdee3efe56716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z543 : W := mkw 0x08a2001209081200 0x808a200120908120 0x0000000000000000 0x0000000000000000

def z544 : W := mkw 0xf6117bc4f0a4c0b4 0x0f6117bc4f0a4c0b 0x08007fc07001c071 0x908007fc07001c07

def z545 : W := mkw 0x10000c16eb8196e1 0x110000c16eb8196e 0xcd00003fff81fff0 0x7cd00003fff81fff

def z546 : W := mkw 0x0659774006e5c000 0x70659774006e5c00 0xabcc7fc00e71c005 0x8abcc7fc00e71c00

def z547 : W := mkw 0xef4f93a9145a2900 0x8ef4f93a9145a290 0x300f83c0007e0006 0x0300f83c0007e000

def z548 : W := mkw 0x4615f7e1b2b7e1b4 0x74615f7e1b2b7e1b 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z549 : W := mkw 0x214c1eec5ff1fef3 0x3214c1eec5ff1fef 0xefcc7ffc7ff1fff5 0xdefcc7ffc7ff1fff

def z550 : W := mkw 0x25ee3eec5f796c52 0x725ee3eec5f796c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z551 : W := mkw 0x00a0001200000000 0x000a000120000000 0x02f0003f80000008 0x602f0003f8000000

def z552 : W := mkw 0x06b3614009acc000 0x506b3614009acc00 0x7b3fc3c001ffc00f 0x07b3fc3c001ffc00

def z553 : W := mkw 0x00000000001221b4 0x000000000001221b 0x04000000000023f0 0x004000000000023f

def z554 : W := mkw 0x07fb77400ffffb00 0xf07fb77400ffffb0 0xffffffc00fffff8f 0x8ffffffc00fffff8

def z555 : W := mkw 0x06fb73400decc000 0x706fb73400decc00 0x703f83c001fe000e 0x0703f83c001fe000

def z556 : W := mkw 0x275d7fec56f5ec52 0x7275d7fec56f5ec5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z557 : W := mkw 0x0148000804400800 0x0014800080440080 0x80c0001c0e001c00 0x080c0001c0e001c0

def z558 : W := mkw 0x0000000000000000 0x0000000000000000 0x733f800001fe000e 0x0733f800001fe000

def z559 : W := mkw 0x10b06816e08080a0 0x010b06816e08080a 0x4ff07c3ff181e3f9 0xf4ff07c3ff181e3f

def z560 : W := mkw 0x635d5fecf6f5ecf6 0x2635d5fecf6f5ecf 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z561 : W := mkw 0x10f87e56efe1d6e1 0x310f87e56efe1d6e 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z562 : W := mkw 0x214c1eec5f7b7f52 0xa214c1eec5f7b7f5 0xffcc7ffc7ffffff5 0xdffcc7ffc7ffffff

def z563 : W := mkw 0x10b06c16eb818000 0x110b06c16eb81800 0xcbf07c3fff81c009 0xfcbf07c3fff81c00

def z564 : W := mkw 0x4215c1e1b0366114 0x04215c1e1b036611 0x323fc3e3f07e000f 0x7323fc3e3f07e000

def z565 : W := mkw 0x0efbf7530fefd300 0xf0efbf7530fefd30 0xfbffffc38fffc38f 0xafbffffc38fffc38

def z566 : W := mkw 0x04ea36000f490000 0x704ea36000f49000 0xf3ffbc000ffe000e 0x8f3ffbc000ffe000

def z567 : W := mkw 0x420581e110b6e1b4 0x0420581e110b6e1b 0x7d0f83c001ffe3f6 0x07d0f83c001ffe3f

def z568 : W := mkw 0x49ee80bbbd5a3bb4 0x849ee80bbbd5a3bb 0xf7ff803ffffe3ffe 0x7f7ff803ffffe3ff

def z569 : W := mkw 0x09ee8c3f4f5b3f40 0x809ee8c3f4f5b3f4 0xfffffc3fffffffff 0xffffffc3ffffffff

def z570 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0x703f800381fe038e 0x2703f800381fe038

def z571 : W := mkw 0x0900001a00001a00 0x80900001a00001a0 0x0000001c00001c00 0x00000001c00001c0

def z572 : W := mkw 0x09ee807b0dfefbb4 0x809ee807b0dfefbb 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z573 : W := mkw 0x29ee9eff56716c52 0x229ee9eff56716c5 0xaffffffffe71fc7f 0xfaffffffffe71fc7

def z574 : W := mkw 0x0215c16100b6e100 0x00215c16100b6e10 0x7f3fc3e381ffe38f 0x67f3fc3e381ffe38

def z575 : W := mkw 0x4215c1e1b0a4c000 0x04215c1e1b0a4c00 0x7b3fc3e3f1ffc00f 0x77b3fc3e3f1ffc00

def z576 : W := mkw 0x10b06816e9001200 0x010b06816e900120 0xc7f07c3fff803f89 0xfc7f07c3fff803f8

def z577 : W := mkw 0x00ea00000d480000 0x000ea00000d48000 0x80c000000e000000 0x080c000000e00000

def z578 : W := mkw 0x274f13e8147c6812 0x6274f13e8147c681 0x300f83c0007e0006 0x0300f83c0007e000

def z579 : W := mkw 0x00000000098092a1 0x100000000098092a 0x4000000001800380 0x0400000000180038

def z580 : W := mkw 0x21481e4c46614c42 0x221481e4c46614c4 0xabcc7fdc0e71dc05 0x8abcc7fdc0e71dc0

def z581 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0x703f83c381fe038e 0x2703f83c381fe038

def z582 : W := mkw 0xfefffffff6614000 0x2fefffffff661400 0xabfffffffe71c00f 0xfabfffffffe71c00

def z583 : W := mkw 0x021541e010b4e010 0x0021541e010b4e01 0x7f3fc3e071ffe07f 0x57f3fc3e071ffe07

def z584 : W := mkw 0x21ee1eec5f796c52 0x221ee1eec5f796c5 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z585 : W := mkw 0x421141c0b0a4c0b4 0x0421141c0b0a4c0b 0x7b3fc3c071ffc07f 0x17b3fc3c071ffc07

def z586 : W := mkw 0x07ff77680ffde800 0x707ff77680ffde80 0xfffffffc0ffffc0f 0xcfffffffc0ffffc0

def z587 : W := mkw 0x00104000a08080a0 0x000104000a08080a 0x4030000381800388 0x2403000038180038

def z588 : W := mkw 0x00b0600009808000 0x100b060000980800 0x4030000001800008 0x0403000000180000

def z589 : W := mkw 0x20001e0442010442 0x220001e044201044 0x00003c0000000000 0x800003c000000000

def z590 : W := mkw 0x235d5fec56f5ec52 0x2235d5fec56f5ec5 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z591 : W := mkw 0x214c16e816716c52 0x2214c16e816716c5 0xad0c03c00e71fc74 0x0ad0c03c00e71fc7

def z592 : W := mkw 0x14fa7e16efc996e1 0x714fa7e16efc996e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z593 : W := mkw 0x09ee803b0d481a00 0x809ee803b0d481a0 0x82ff803f8e001c0e 0x682ff803f8e001c0

def z594 : W := mkw 0x52b5e9f7f0b6e1b4 0x052b5e9f7f0b6e1b 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z595 : W := mkw 0x16fb7752afedd2a1 0x716fb7752afedd2a 0xfbffffc38fffc38f 0xafbffffc38fffc38

def z596 : W := mkw 0x08ee803b09001200 0x008ee803b0900120 0xc7ff803f8f803f8e 0x6c7ff803f8f803f8

def z597 : W := mkw 0x314c1efef6717ef3 0x2314c1efef6717ef 0xafcc7ffffe71fff5 0xfafcc7ffffe71fff

def z598 : W := mkw 0x214c16e816716812 0x2214c16e81671681 0xabcc7fc00e71c005 0x8abcc7fc00e71c00

def z599 : W := mkw 0x50b4ecb7fb93b7f5 0x150b4ecb7fb93b7f 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z600 : W := mkw 0x4211c141a0b6e1b4 0x04211c141a0b6e1b 0x7d33800381ffe3fa 0x27d33800381ffe3f

def z601 : W := mkw 0xfffffffffffffb00 0xffffffffffffffb0 0xffffffffffffff8f 0xfffffffffffffff8

def z602 : W := mkw 0xfffffffff6f7edf6 0x2fffffffff6f7edf 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x00000000a00000a0 0x000000000a00000a 0x04000023f00023f0 0x704000023f00023f

def z604 : W := mkw 0x08a2801300000000 0x008a280130000000 0x003380038000000a 0x2003380038000000

def z605 : W := mkw 0x10a0281640000000 0x010a028164000000 0x00c03c1c00000000 0x800c03c1c0000000

def z606 : W := mkw 0x0000004000366114 0x0000000400036611 0x30000000007e0000 0x030000000007e000

def z607 : W := mkw 0x10106c16e28196e1 0x110106c16e28196e 0x0c007c3ff001fff1 0xf0c007c3ff001fff

def z608 : W := mkw 0xb800081e40000000 0x0b800081e4000000 0x0000001c00000000 0x00000001c0000000

def z609 : W := mkw 0x10106c04e28184e1 0x110106c04e28184e 0x8fc07c3c7e01fc71 0xd8fc07c3c7e01fc7

def z610 : W := mkw 0x06030100000c0000 0x406030100000c000 0x10038000000e0002 0x010038000000e000

def z611 : W := mkw 0x10a02c164b011641 0x110a02c164b01164 0x8fc07c3c7e01fc71 0xd8fc07c3c7e01fc7

def z612 : W := mkw 0x315c7eecf6f1ecf3 0x3315c7eecf6f1ecf 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z613 : W := mkw 0x26fb7fc45fedc452 0x726fb7fc45fedc45 0xfbffffc07fffc07f 0x9fbffffc07fffc07

def z614 : W := mkw 0x16b17f56eba5d6e1 0x716b17f56eba5d6e 0xcff07fffff81fff9 0xfcff07fffff81fff

def z615 : W := mkw 0x000400e010306010 0x0000400e01030601 0x200c03c000700004 0x0200c03c00070000

def z616 : W := mkw 0x2100080c40000c42 0x02100080c40000c4 0x0000001c00001c00 0x00000001c00001c0

def z617 : W := mkw 0x06fb7740afedc0a0 0x706fb7740afedc0a 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z618 : W := mkw 0x06eb13400d6c4000 0x606eb13400d6c400 0xf3ff83c00ffe000e 0x0f3ff83c00ffe000

def z619 : W := mkw 0x214c1aec54706c52 0x2214c1aec54706c5 0x240c03fc70703c74 0x5240c03fc70703c7

def z620 : W := mkw 0x4215c1e1b0306010 0x04215c1e1b030601 0x2f3fc3e3f071e07f 0x72f3fc3e3f071e07

def z621 : W := mkw 0x294c9eff56737f52 0xa294c9eff56737f5 0xafcc7ffffe71fff5 0xfafcc7ffffe71fff

def z622 : W := mkw 0x09ee967b0f7b7b00 0xa09ee967b0f7b7b0 0xffffffff8fffff8f 0xeffffffff8fffff8

def z623 : W := mkw 0x21fc7eec5ff1ec52 0x321fc7eec5ff1ec5 0xeffc7ffc7ff1fc7d 0xdeffc7ffc7ff1fc7

def z624 : W := mkw 0xac4a120800000000 0x0ac4a12080000000 0x0000000000000000 0x0000000000000000

def z625 : W := mkw 0x214c1aec54706812 0x2214c1aec5470681 0x22cc7ffc70700005 0xd22cc7ffc7070000

def z626 : W := mkw 0x19ee883fed5a3fe1 0x819ee883fed5a3fe 0xf7ff803ffffe3ffe 0x7f7ff803ffffe3ff

def z627 : W := mkw 0x421141c0b0b6e1b4 0x0421141c0b0b6e1b 0x7d0043c071ffe3f1 0x17d0043c071ffe3f

def z628 : W := mkw 0x310408bef0103ef3 0x0310408bef0103ef 0x0400003ff0003ff0 0x70400003ff0003ff

def z629 : W := mkw 0x10b06012a0000000 0x010b06012a000000 0x0030000380000008 0x2003000038000000

def z630 : W := mkw 0x09ee003a0d583a00 0x809ee003a0d583a0 0xa7cc003c0e703c04 0x4a7cc003c0e703c0

def z631 : W := mkw 0x4215c1e110b6e114 0x04215c1e110b6e11 0x7b3fc3c001ffc00f 0x07b3fc3c001ffc00

def z632 : W := mkw 0x635ddfedf6716c52 0x2635ddfedf6716c5 0xaffffffffe71fc7f 0xfaffffffffe71fc7

def z633 : W := mkw 0xbcfa7a1ee0000000 0x0bcfa7a1ee000000 0x02f07c3ff0000009 0xf02f07c3ff000000

def z634 : W := mkw 0x210400a810102812 0x0210400a81010281 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0x4215cde5f2b7e5f4 0x04215cde5f2b7e5f 0xffffffffffffffff 0xffffffffffffffff

def z636 : W := mkw 0x634d9fed56776d56 0x2634d9fed56776d5 0xbfcffffc7e7ffc77 0xdbfcffffc7e7ffc7

def z637 : W := mkw 0xfffffffffffdec52 0x7fffffffffffdec5 0xfffffffffffffc7f 0xffffffffffffffc7

def z638 : W := mkw 0xbefb7f5e4fedc000 0x7befb7f5e4fedc00 0xfbffffdc0fffc00f 0x8fbffffdc0fffc00

def z639 : W := mkw 0x0800801300021300 0x8080080130002130 0x0000000380000380 0x2000000038000038

def z640 : W := mkw 0x01ea00000d5a3b00 0x801ea00000d5a3b0 0xf7ff80000ffe3f8e 0x0f7ff80000ffe3f8

def z641 : W := mkw 0xfeffffffffedd6e1 0x7feffffffffedd6e 0xffffffffffffffff 0xffffffffffffffff

def z642 : W := mkw 0x08a28013090a1300 0x808a28013090a130 0xd7f3803f8f8e3f8a 0x6d7f3803f8f8e3f8

def z643 : W := mkw 0xfefffbfff0306010 0x0fefffbfff030601 0x2ffffffff071e07f 0xf2ffffffff071e07

def z644 : W := mkw 0x00000000008681a4 0x000000000008681a 0x50000000018e0380 0x050000000018e038

def z645 : W := mkw 0xf6117fc4f2a5c000 0x7f6117fc4f2a5c00 0x08007fc07001c001 0x908007fc07001c00

def z646 : W := mkw 0x19fee03baddabba1 0x919fee03baddabba 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z647 : W := mkw 0x00b064400fedc000 0x700b064400fedc00 0xfbf07c000fffc009 0x8fbf07c000fffc00

def z648 : W := mkw 0xbcea3e1e4b011641 0x1bcea3e1e4b01164 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z649 : W := mkw 0x4ffff7fbbffffbb4 0xf4ffff7fbbffffbb 0xffffffffffffffff 0xffffffffffffffff

def z650 : W := mkw 0x10106c04e28184e1 0x110106c04e28184e 0x4f307c23f181e3f9 0xf4f307c23f181e3f

def z651 : W := mkw 0xfefffffffbb7f7f5 0x1fefffffffbb7f7f 0xffffffffffffffff 0xffffffffffffffff

def z652 : W := mkw 0x0014c021a092a1a0 0x00014c021a092a1a 0x7f3fc023f1ffe3ff 0x77f3fc023f1ffe3f

def z653 : W := mkw 0x5215ede5f2b7e5f5 0x15215ede5f2b7e5f 0x7f3fffe3f1ffe3ff 0xf7f3fffe3f1ffe3f

def z654 : W := mkw 0x00a0000009000000 0x000a000000900000 0xc3f000000f800008 0x0c3f000000f80000

def z655 : W := mkw 0xfffffbfff4706812 0x2fffffbfff470681 0x22fffffff070000f 0xf22fffffff070000

def z656 : W := mkw 0x00000c0442010440 0x000000c044201044 0x08007c007001c071 0x908007c007001c07

def z657 : W := mkw 0x40008001a00201a4 0x040008001a00201a 0x0000000380000380 0x2000000038000038

def z658 : W := mkw 0x204c1eec52214452 0x2204c1eec5221445 0x0acc7ffc7001c075 0xd0acc7ffc7001c07

def z659 : W := mkw 0x214c08ac54502c52 0x0214c08ac54502c5 0xa7cc003c7e703c74 0x5a7cc003c7e703c7

def z660 : W := mkw 0x06fff7610fffe100 0x706fff7610fffe10 0xffffffe38fffe38f 0xeffffffe38fffe38

def z661 : W := mkw 0x0fffe13b0ddebb00 0xd0fffe13b0ddebb0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z662 : W := mkw 0x00104000a0000000 0x000104000a000000 0x02304023f0000009 0x702304023f000000

def z663 : W := mkw 0x014c0c2c46512c40 0x0014c0c2c46512c4 0xafcc7c3c7e71fc75 0xdafcc7c3c7e71fc7

def z664 : W := mkw 0x421541e0b0b4e0b4 0x0421541e0b0b4e0b 0x2f0c43e07071e075 0x52f0c43e07071e07

def z665 : W := mkw 0x21481e0c46410c42 0x221481e0c46410c4 0x8fc07c3c7e01fc71 0xd8fc07c3c7e01fc7

def z666 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0x88c07c1c7e01dc71 0x988c07c1c7e01dc7

def z667 : W := mkw 0x0000164002214000 0x2000016400221400 0x08007fc00001c001 0x808007fc00001c00

def z668 : W := mkw 0xfefffffff2a5c000 0x7fefffffff2a5c00 0x0afffffff001c00f 0xf0afffffff001c00

def z669 : W := mkw 0x08028001000a0100 0x808028001000a010 0x10038000000e0002 0x010038000000e000

def z670 : W := mkw 0x10b06c56ebb7f7f5 0x110b06c56ebb7f7f 0xfff07c3ffffffff9 0xffff07c3ffffffff

def z671 : W := mkw 0x00a0001209001200 0x000a000120900120 0x80c0001c0e001c00 0x080c0001c0e001c0

def z672 : W := mkw 0x0004802100000000 0x0000480210000000 0x023f80238000000e 0x6023f80238000000

def z673 : W := mkw 0x000004000b011641 0x1000004000b01164 0x800000000e001c00 0x0800000000e001c0

def z674 : W := mkw 0x0804803b00000000 0x00804803b0000000 0x0000003f80000000 0x60000003f8000000

def z675 : W := mkw 0x014c166806716800 0x2014c16680671680 0xafcc7ffc0e71fc05 0xcafcc7ffc0e71fc0

def z676 : W := mkw 0x010480210d5a3b00 0x8010480210d5a3b0 0xf73f80238ffe3f8e 0x6f73f80238ffe3f8

def z677 : W := mkw 0x31fc7efef6716c52 0x231fc7efef6716c5 0xaffc7ffffe71fc7d 0xfaffc7ffffe71fc7

def z678 : W := mkw 0x0201014000244000 0x0020101400024400 0x300f83c0007e0006 0x0300f83c0007e000

def z679 : W := mkw 0x00fa64000fc98000 0x100fa64000fc9800 0xfbfffc000fffc00f 0x8fbfffc000fffc00

def z680 : W := mkw 0x16fb7f44efedc4e1 0x716fb7f44efedc4e 0xfbffffc07fffc07f 0x9fbffffc07fffc07

def z681 : W := mkw 0x18fee83fe0000000 0x018fee83fe000000 0x02fffc3ff000000f 0xf02fffc3ff000000

def z682 : W := mkw 0x00b064120b819200 0x100b064120b81920 0xcff07c3f8f81ff89 0xecff07c3f8f81ff8

def z683 : W := mkw 0x4bffc13baddebba4 0x84bffc13baddebba 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z684 : W := mkw 0x4215c1a1b08681a4 0x04215c1a1b08681a 0x523fc3e3f18e038f 0x7523fc3e3f18e038

def z685 : W := mkw 0x01000000045a2900 0x801000000045a290 0x30000000007e0000 0x030000000007e000

def z686 : W := mkw 0x490480bbb0123bb4 0x8490480bbb0123bb 0x0400003ff0003ff0 0x70400003ff0003ff

def z687 : W := mkw 0x435dc1e9b4f6e9b4 0x0435dc1e9b4f6e9b 0xffffc3ffffffffff 0x7ffffc3fffffffff

def z688 : W := mkw 0x084e802900000000 0x0084e80290000000 0x000f800000000006 0x0000f80000000000

def z689 : W := mkw 0x42b5e5e1bbb7e1b4 0x142b5e5e1bbb7e1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z690 : W := mkw 0x00000000008080a0 0x000000000008080a 0x4d0000000181e3f0 0x04d0000000181e3f

def z691 : W := mkw 0x09ee803b04502800 0x009ee803b0450280 0xa7ff803f8e703c0e 0x6a7ff803f8e703c0

def z692 : W := mkw 0x00000c0442010440 0x000000c044201044 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z693 : W := mkw 0x06fb77000f490000 0x706fb77000f49000 0x82ffffc00e00000f 0x882ffffc00e00000

def z694 : W := mkw 0xf6117f84f28184e1 0x1f6117f84f28184e 0x08007fc07001c071 0x908007fc07001c07

def z695 : W := mkw 0x10002c0442010441 0x110002c044201044 0x00003c0000000000 0x800003c000000000

def z696 : W := mkw 0x11fc6c3eefd1bee1 0x111fc6c3eefd1bee 0xeffc7c3ffff1fffd 0xfeffc7c3ffff1fff

def z697 : W := mkw 0x204c1aec50306010 0x0204c1aec5030601 0x2fcc7ffc7071e075 0xd2fcc7ffc7071e07

def z698 : W := mkw 0x16fb7f564fedd641 0x716fb7f564fedd64 0xfbffffdc0fffdc0f 0x8fbffffdc0fffdc0

def z699 : W := mkw 0x10b46cf6fbb1f6f1 0x110b46cf6fbb1f6f 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z700 : W := mkw 0x00b064000b8196e1 0x100b064000b8196e 0xcff07c000f81fff9 0x8cff07c000f81fff

def z701 : W := mkw 0x0400360002010000 0x7040036000201000 0x00003c0000000000 0x800003c000000000

def z702 : W := mkw 0x10b06c04eb8184e1 0x110b06c04eb8184e 0xcbf07c007f81c079 0x9cbf07c007f81c07

def z703 : W := mkw 0x0048000004400000 0x0004800000440000 0xa3cc00000e700004 0x0a3cc00000e70000

def z704 : W := mkw 0x420101c010244014 0x0420101c01024401 0x000003c000000000 0x0000003c00000000

def z705 : W := mkw 0x06fb774006614000 0x206fb77400661400 0xabffffc00e71c00f 0x8abffffc00e71c00

def z706 : W := mkw 0x19ea2c1e4f491e41 0x919ea2c1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z707 : W := mkw 0xe6fb738010000000 0x0e6fb73801000000 0x02ffffc00000000f 0x802ffffc00000000

def z708 : W := mkw 0xeefff3bb10000000 0x0eefff3bb1000000 0x02ffffff8000000f 0xe02ffffff8000000

def z709 : W := mkw 0xfffffbbff4502c52 0x0fffffbbff4502c5 0xa7fffffffe703c7f 0xfa7fffffffe703c7

def z710 : W := mkw 0xf7117b84fd5a3b00 0x8f7117b84fd5a3b0 0xf5007fc07ffe3f81 0x9f5007fc07ffe3f8

def z711 : W := mkw 0x0215c1e110b6e110 0x00215c1e110b6e11 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z712 : W := mkw 0x000004400ffde010 0x7000004400ffde01 0xfd0000000fffe070 0x0fd0000000fffe07

def z713 : W := mkw 0x1eb3e113a98e93a1 0xd1eb3e113a98e93a 0x50338003818e038a 0x250338003818e038

def z714 : W := mkw 0x06fb730000000000 0x006fb73000000000 0x73ffffc001fe000f 0x873ffffc001fe000

def z715 : W := mkw 0x10a02c16eb8196e1 0x110a02c16eb8196e 0xcdc03c3fff81fff0 0xfcdc03c3fff81fff

def z716 : W := mkw 0xbcea3a9e50000000 0x0bcea3a9e5000000 0x00c07fdc70000001 0x900c07fdc7000000

def z717 : W := mkw 0xfffffbbffd4a1b00 0x8fffffbbffd4a1b0 0xd2ffffffff8e1f8f 0xfd2ffffffff8e1f8

def z718 : W := mkw 0x19eea03b0d5a3b01 0x919eea03b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z719 : W := mkw 0x16fb7b16ed481200 0x016fb7b16ed48120 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z720 : W := mkw 0xeffff3bb1d5a3b00 0x8effff3bb1d5a3b0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z721 : W := mkw 0x390488bff0123ff3 0x8390488bff0123ff 0x0400003ff0003ff0 0x70400003ff0003ff

def z722 : W := mkw 0x0100044006614c52 0x20100044006614c5 0x880000000e01dc70 0x0880000000e01dc7

def z723 : W := mkw 0x21040cec5ffdec52 0x721040cec5ffdec5 0xfd00003c7ffffc70 0x5fd00003c7ffffc7

def z724 : W := mkw 0x06fb73000dcc8000 0x506fb73000dcc800 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z725 : W := mkw 0x000004400bb7e1b4 0x1000004400bb7e1b 0xfd0000000fffe3f0 0x0fd0000000fffe3f

def z726 : W := mkw 0x52a5adf75b377755 0x152a5adf75b37775 0xb0cfbfdc0e7e1c06 0x8b0cfbfdc0e7e1c0

def z727 : W := mkw 0xf6117b96f00016e1 0x0f6117b96f00016e 0x04007ffff0003ff1 0xf04007ffff0003ff

def z728 : W := mkw 0xfffffbbffd583a00 0x8fffffbbffd583a0 0xa7fffffffe703c0f 0xfa7fffffffe703c0

def z729 : W := mkw 0x20481a8450000000 0x020481a845000000 0x02cc7fc070000005 0x902cc7fc07000000

def z730 : W := mkw 0x46fff3a1bd5a2100 0x046fff3a1bd5a210 0xf7ffffe3fffe238f 0xff7ffffe3fffe238

def z731 : W := mkw 0x28a29ed75b2b5752 0xa28a29ed75b2b575 0x5833ffc3f18fc3fb 0xb5833ffc3f18fc3f

def z732 : W := mkw 0xd6b16112a98092a1 0x1d6b16112a98092a 0x4030000381800388 0x2403000038180038

def z733 : W := mkw 0xac4e1aac50000000 0x0ac4e1aac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z734 : W := mkw 0xfefffbbffdcc8000 0x5fefffbbffdcc800 0xf3fffffffffe000f 0xff3fffffffffe000

def z735 : W := mkw 0xeefff3a9b0000000 0x0eefff3a9b000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z736 : W := mkw 0x44eeb6a1bf5b21b4 0x744eeb6a1bf5b21b 0x84c03c23fe0023f0 0xf84c03c23fe0023f

def z737 : W := mkw 0x0659774006e5c000 0x70659774006e5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z738 : W := mkw 0xd6b16d16eb8196e1 0x1d6b16d16eb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z739 : W := mkw 0xf6117b84f0000452 0x0f6117b84f000045 0x00007fc070000071 0x900007fc07000007

def z740 : W := mkw 0xfefffbbffd5a2100 0x0fefffbbffd5a210 0xf7fffffffffe238f 0xff7fffffffffe238

def z741 : W := mkw 0x00000c0442010440 0x000000c044201044 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z742 : W := mkw 0x010004400f796c52 0x7010004400f796c5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z743 : W := mkw 0x62115b84f0000000 0x062115b84f000000 0x00007fc070000001 0x900007fc07000000

def z744 : W := mkw 0x000004400fedd2a1 0x7000004400fedd2a 0xf90000000fffc380 0x0f90000000fffc38

def z745 : W := mkw 0xea15c1e9b0b6e1b4 0x0ea15c1e9b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z746 : W := mkw 0x0000044002214452 0x2000004400221445 0x8d0000000e01fc70 0x08d0000000e01fc7

def z747 : W := mkw 0x04a224400fedc000 0x704a224400fedc00 0xf90000000fffc000 0x0f90000000fffc00

def z748 : W := mkw 0x6359df0de6c78de6 0x26359df0de6c78de 0xd0f3bc1f8f8e1f8a 0xad0f3bc1f8f8e1f8

def z749 : W := mkw 0xf8ee9abff0000000 0x0f8ee9abff000000 0x02fffffff000000f 0xf02fffffff000000

def z750 : W := mkw 0xf6b17b84f0000000 0x0f6b17b84f000000 0x02f07fc070000009 0x902f07fc07000000

def z751 : W := mkw 0x004804400fedc000 0x7004804400fedc00 0xfbcc00000fffc004 0x0fbcc00000fffc00

def z752 : W := mkw 0xfeb5fbbff0000000 0x0feb5fbbff000000 0x02f07ffff0000009 0xf02f07ffff000000

def z753 : W := mkw 0x195eec2de6dbade1 0x9195eec2de6dbade 0x380ffc00707fc077 0x9380ffc00707fc07

def z754 : W := mkw 0x06fb7740afedd6e1 0x706fb7740afedd6e 0xffffffe3ffffffff 0xfffffffe3fffffff

def z755 : W := mkw 0x0611654002a5c000 0x70611654002a5c00 0x080000000001c000 0x0080000000001c00

def z756 : W := mkw 0x0dee923b0d5a3b00 0xe0dee923b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z757 : W := mkw 0x12b16916e0000000 0x012b16916e000000 0x02fffffff000000f 0xf02fffffff000000

def z758 : W := mkw 0x500488a5f01225f5 0x0500488a5f01225f 0x04000023f00023f0 0x704000023f00023f

def z759 : W := mkw 0x27fb77480fedc802 0x727fb77480fedc80 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z760 : W := mkw 0x0904803b0d5a3b00 0x80904803b0d5a3b0 0xf73f803f8ffe3f8e 0x6f73f803f8ffe3f8

def z761 : W := mkw 0x0611734000a4c000 0x00611734000a4c00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z762 : W := mkw 0x420581e110366114 0x0420581e11036611 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z763 : W := mkw 0x600488adf01221b4 0x0600488adf01221b 0x0400003ff00023f0 0x70400003ff00023f

def z764 : W := mkw 0x004c122800000000 0x0004c12280000000 0x02cc7ffc00000005 0xc02cc7ffc0000000

def z765 : W := mkw 0x294c92e914726912 0xa294c92e91472691 0x200c03c000700004 0x0200c03c00070000

def z766 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0x783fffc001ffc00f 0x8783fffc001ffc00

def z767 : W := mkw 0x0000044002a5c000 0x70000044002a5c00 0x7900000001ffc000 0x07900000001ffc00

def z768 : W := mkw 0xadee923b0d5a3b00 0x8adee923b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z769 : W := mkw 0xf9ee9abffd5a3b00 0x8f9ee9abffd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z770 : W := mkw 0x28ee9abf590a1300 0x828ee9abf590a130 0x52fffffff18e038f 0xf52fffffff18e038

def z771 : W := mkw 0x204c1aac50000440 0x0204c1aac5000044 0x06cc7ffc70003c75 0xd06cc7ffc70003c7

def z772 : W := mkw 0xfffffbbffd5a3b00 0x8fffffbbffd5a3b0 0xb2fffffffe7e1c0f 0xfb2fffffffe7e1c0

def z773 : W := mkw 0x09ee923b0d5a3b00 0x809ee923b0d5a3b0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z774 : W := mkw 0xfffffbbff4523b00 0x8fffffbbff4523b0 0xa7fffffffe703f8f 0xfa7fffffffe703f8

def z775 : W := mkw 0x064b1740066d4000 0x6064b1740066d400 0x380fffc0007fc007 0x8380fffc0007fc00

def z776 : W := mkw 0xfe13fb85f0000000 0x0fe13fb85f000000 0x0003ffc070000003 0x90003ffc07000000

def z777 : W := mkw 0x0f15f77b02b7fb00 0xf0f15f77b02b7fb0 0x0c007fff8001ff81 0xe0c007fff8001ff8

def z778 : W := mkw 0x02114140a0b6e1b4 0x002114140a0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z779 : W := mkw 0xf611fb85f08681a4 0x0f611fb85f08681a 0x5033ffc3f18e038b 0xb5033ffc3f18e038

def z780 : W := mkw 0x30fc7abef98092a1 0x130fc7abef98092a 0x42fc7ffff180038d 0xf42fc7ffff180038

def z781 : W := mkw 0x164b1b56e46c56e1 0x6164b1b56e46c56e 0x340f83fff07e3ff6 0x7340f83fff07e3ff

def z782 : W := mkw 0x000004400fedd200 0x7000004400fedd20 0xfd0000000fffff80 0x0fd0000000fffff8

def z783 : W := mkw 0x4615e1e1b0b6e1b4 0x54615e1e1b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z784 : W := mkw 0xeeef9bbf50000000 0x0eeef9bbf5000000 0x02fffffff000000f 0xf02fffffff000000

def z785 : W := mkw 0xfeff7bbef0000000 0x0feff7bbef000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z786 : W := mkw 0xff15fbbff0123b00 0x8ff15fbbff0123b0 0x04007ffff0003f81 0xf04007ffff0003f8

def z787 : W := mkw 0x0000044002b7e1b4 0x70000044002b7e1b 0x7d00000001ffe3f0 0x07d00000001ffe3f

def z788 : W := mkw 0xdfb3e553a6716c52 0x2dfb3e553a6716c5 0xad3380038e71fc7a 0x2ad3380038e71fc7

def z789 : W := mkw 0x00a004400fedc000 0x700a004400fedc00 0xfbf000000fffc008 0x0fbf000000fffc00

def z790 : W := mkw 0xee4f97a91b8196e1 0x1ee4f97a91b8196e 0xcd0f83c00f81fff6 0x0cd0f83c00f81fff

def z791 : W := mkw 0xfefffbbff0001641 0x0fefffbbff000164 0x02fffffff0001c0f 0xf02fffffff0001c0

def z792 : W := mkw 0x2148164806716c52 0x22148164806716c5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z793 : W := mkw 0x21000cc456716c52 0x221000cc456716c5 0xad0000007e71fc70 0x1ad0000007e71fc7

def z794 : W := mkw 0x12114956e0a4d6e1 0x012114956e0a4d6e 0x7f3fc3fff1ffffff 0x77f3fc3fff1fffff

def z795 : W := mkw 0xfefffbbff98092a0 0x0fefffbbff98092a 0xcfffffffff81ffff 0xfcfffffffff81fff

def z796 : W := mkw 0x061177400fedc000 0x7061177400fedc00 0xfb3fffc00fffc00f 0x8fb3fffc00fffc00

def z797 : W := mkw 0xefef9bbf5d5a3b00 0x8efef9bbf5d5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z798 : W := mkw 0x06fb77520fedd200 0x706fb77520fedd20 0xfbffffdc0fffdc0f 0x8fbffffdc0fffdc0

def z799 : W := mkw 0xaefb77480fedc000 0x7aefb77480fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z800 : W := mkw 0x4211c1c1b0a6c1b4 0x04211c1c1b0a6c1b 0x7b3fc3c3f1ffc3ff 0x37b3fc3c3f1ffc3f

def z801 : W := mkw 0x21040cec52316c52 0x221040cec52316c5 0x0c00003c7001fc70 0x50c00003c7001fc7

def z802 : W := mkw 0xf6117fc4f2a5c4e1 0x7f6117fc4f2a5c4e 0x08007fc07001c071 0x908007fc07001c07

def z803 : W := mkw 0x29ee9abf5d5a3f52 0x829ee9abf5d5a3f5 0xf7fffffffffe3fff 0xff7fffffffffe3ff

def z804 : W := mkw 0x10000c56efedd6e1 0x710000c56efedd6e 0xfd00003ffffffff0 0x7fd00003ffffffff

def z805 : W := mkw 0x06fb730004480000 0x006fb73000448000 0x32ffffc0007e000f 0x832ffffc0007e000

def z806 : W := mkw 0x06fb77400fedc0a0 0x706fb77400fedc0a 0xffffffc00fffe3ff 0x8ffffffc00fffe3f

def z807 : W := mkw 0xf6ff7bacf0000000 0x0f6ff7bacf000000 0x02fffffc7000000f 0xd02fffffc7000000

def z808 : W := mkw 0x36ff7bbef0000000 0x036ff7bbef000000 0x02fffffff000000f 0xf02fffffff000000

def z809 : W := mkw 0x16fb7b04e0000000 0x016fb7b04e000000 0x02ffffc07000000f 0x902ffffc07000000

def z810 : W := mkw 0x31fc72fabdf0fab3 0x331fc72fabdf0fab 0x603c03c381f0038c 0x2603c03c381f0038

def z811 : W := mkw 0x52b16112a98492a5 0x152b16112a98492a 0x4030000381800388 0x2403000038180038

def z812 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0xffffc3ffffffffff 0x7ffffc3fffffffff

def z813 : W := mkw 0x400480e1b0b6e1b4 0x0400480e1b0b6e1b 0x0c000023f001e3f0 0x70c000023f001e3f

def z814 : W := mkw 0x010004400f7b7b00 0xa010004400f7b7b0 0xfd0000000fffff80 0x0fd0000000fffff8

def z815 : W := mkw 0x0efff33b098e9300 0xd0efff33b098e930 0x52ffffff818e038f 0xe52ffffff818e038

def z816 : W := mkw 0x0000120000000000 0x0000012000000000 0x00007fc000000001 0x800007fc00000000

def z817 : W := mkw 0xf6117b96f0000000 0x0f6117b96f000000 0x00007ffff0000001 0xf00007ffff000000

def z818 : W := mkw 0x46fff3a110000000 0x046fff3a11000000 0x02ffffc00000000f 0x802ffffc00000000

def z819 : W := mkw 0x16b16d16eb8596e1 0x516b16d16eb8596e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z820 : W := mkw 0x20001a8450000000 0x020001a845000000 0x02c07ffc70000001 0xd02c07ffc7000000

def z821 : W := mkw 0x0100044006716c52 0x20100044006716c5 0xaf0040207e71fc71 0x5af0040207e71fc7

def z822 : W := mkw 0x010004400fffedf6 0x7010004400fffedf 0xfd0000000ffffff0 0x0fd0000000ffffff

def z823 : W := mkw 0x000004400f6d4000 0x7000004400f6d400 0xb00000000e7e0000 0x0b00000000e7e000

def z824 : W := mkw 0xbdea3e1e4f491e42 0xabdea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z825 : W := mkw 0x0ffb77480fedc800 0xf0ffb77480fedc80 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z826 : W := mkw 0x0ffb775a0fedda00 0xf0ffb775a0fedda0 0xffffffff8fffff8f 0xeffffffff8fffff8

def z827 : W := mkw 0xfefffbbff0848000 0x5fefffbbff084800 0x02fffffff000000f 0xf02fffffff000000

def z828 : W := mkw 0xfefffbbf50000000 0x0fefffbbf5000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z829 : W := mkw 0xfefffbbff98a93a1 0x9fefffbbff98a93a 0x52fffffff18e038f 0xf52fffffff18e038

def z830 : W := mkw 0x01a480330d5a3b00 0x801a480330d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z831 : W := mkw 0xdefff3b3b0000000 0x0defff3b3b000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z832 : W := mkw 0x0659730000000000 0x0065973000000000 0x02cc7fc000000005 0x802cc7fc00000000

def z833 : W := mkw 0x290488ad50122d52 0x8290488ad50122d5 0x0400003c70003c70 0x50400003c70003c7

def z834 : W := mkw 0xf65d7bacf0000000 0x0f65d7bacf000000 0x000c7fc070000005 0x9000c7fc07000000

def z835 : W := mkw 0x16b16112a98492a1 0x516b16112a98492a 0x4030000381800388 0x2403000038180038

def z836 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x00ffbfdf8000000e 0xa00ffbfdf8000000

def z837 : W := mkw 0xfefffbbff08681a4 0x0fefffbbff08681a 0x5ffffffff18fe3ff 0xf5ffffffff18fe3f

def z838 : W := mkw 0x29ee92bb1d5a3b00 0x829ee92bb1d5a3b0 0xf7ff83ff8ffe3f8e 0x6f7ff83ff8ffe3f8

def z839 : W := mkw 0x52b5e9b7f98693a5 0x152b5e9b7f98693a 0x52fffffff18e038f 0xf52fffffff18e038

def z840 : W := mkw 0x294e9eed567b6d52 0xa294e9eed567b6d5 0xffffffffffffffff 0xffffffffffffffff

def z841 : W := mkw 0x09ea801b0d5a3b00 0x809ea801b0d5a3b0 0xf5f3801f8ffe3f8a 0x2f5f3801f8ffe3f8

def z842 : W := mkw 0xfe4f9bbff0000000 0x0fe4f9bbff000000 0x02cffffff0000007 0xf02cffffff000000

def z843 : W := mkw 0x000004400f694000 0x2000004400f69400 0xf90000000fffc000 0x0f90000000fffc00

def z844 : W := mkw 0x590488bff0123ff5 0x8590488bff0123ff 0x0400003ff0003ff0 0x70400003ff0003ff

def z845 : W := mkw 0x06fb73400d6c4000 0x606fb73400d6c400 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z846 : W := mkw 0x014c1e6c46716c40 0x2014c1e6c46716c4 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z847 : W := mkw 0x010004400fffff52 0xf010004400fffff5 0xfd0000000ffffff0 0x0fd0000000ffffff

def z848 : W := mkw 0x00ea12000d480000 0x000ea12000d48000 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z849 : W := mkw 0xfffffbbffddebb00 0xdfffffbbffddebb0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z850 : W := mkw 0xf8048cffffedc000 0x7f8048cffffedc00 0xf900003fffffc000 0x7f900003fffffc00

def z851 : W := mkw 0x5215e1e1b0b6e1b5 0x15215e1e1b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z852 : W := mkw 0x31040cfefff1fef3 0x331040cfefff1fef 0xed00003ffff1fff0 0x7ed00003ffff1fff

def z853 : W := mkw 0x4bfb41dabdecdab4 0x84bfb41dabdecdab 0x88c043dc7e01dc71 0x188c043dc7e01dc7

def z854 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0xfffffc3fffffffff 0xffffffc3ffffffff

def z855 : W := mkw 0x2efffbbf50000000 0x02efffbbf5000000 0x02fffffff000000f 0xf02fffffff000000

def z856 : W := mkw 0x010004400ffde800 0x7010004400ffde80 0xfd0000000ffffc00 0x0fd0000000ffffc0

def z857 : W := mkw 0x27ff7bac5d582800 0x027ff7bac5d58280 0xf7fffffc7ffe3c0f 0xdf7fffffc7ffe3c0

def z858 : W := mkw 0xfeb3fb97f0000000 0x0feb3fb97f000000 0x02f3fffff000000b 0xf02f3fffff000000

def z859 : W := mkw 0xbcea3a5e40b6e1b4 0x0bcea3a5e40b6e1b 0x7dc03c1c01ffe3f0 0x87dc03c1c01ffe3f

def z860 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xffffffe38fffe38f 0xeffffffe38fffe38

def z861 : W := mkw 0x0000044002a1c4f3 0x30000044002a1c4f 0x080000000001c070 0x0080000000001c07

def z862 : W := mkw 0x0211654002a5c000 0x10211654002a5c00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z863 : W := mkw 0x06fb730000848000 0x006fb73000084800 0x52ffffc0018e000f 0x852ffffc0018e000

def z864 : W := mkw 0x010004400fffffe1 0xf010004400fffffe 0xfd0000000ffffff0 0x0fd0000000ffffff

def z865 : W := mkw 0x06b1730000000000 0x006b173000000000 0x02f07fc000000009 0x802f07fc00000000

def z866 : W := mkw 0x000004400fedc452 0x7000004400fedc45 0xf90000000fffc070 0x0f90000000fffc07

def z867 : W := mkw 0x56117fc4f2a5c4f5 0x756117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z868 : W := mkw 0x10b06c16eb8d96e1 0x510b06c16eb8d96e 0xdff07c3fff8ffff9 0xfdff07c3fff8ffff

def z869 : W := mkw 0x16b36d16eb8196e1 0x116b36d16eb8196e 0xcff3fc3fff81fffb 0xfcff3fc3fff81fff

def z870 : W := mkw 0xfefffbbff9808000 0x1fefffbbff980800 0x42fffffff180000f 0xf42fffffff180000

def z871 : W := mkw 0xfceebabff0000000 0x0fceebabff000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z872 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xffffffe07fffe07f 0xdffffffe07fffe07

def z873 : W := mkw 0x014c80290d5a3b00 0x8014c80290d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z874 : W := mkw 0x16117b04e0000000 0x016117b04e000000 0x00007fc070000001 0x900007fc07000000

def z875 : W := mkw 0xbeeb3b1e40000000 0x0beeb3b1e4000000 0x00cfbfdc00000006 0x800cfbfdc0000000

def z876 : W := mkw 0xdeb3e553afedc000 0x7deb3e553afedc00 0xf93380038fffc00a 0x2f93380038fffc00

def z877 : W := mkw 0x064b130000000000 0x0064b13000000000 0x02cfffc000000007 0x802cfffc00000000

def z878 : W := mkw 0x00ea16400fedc000 0x700ea16400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z879 : W := mkw 0x10106c16e28196e1 0x110106c16e28196e 0x8fc07c3ffe01fff1 0xf8fc07c3ffe01fff

def z880 : W := mkw 0x16b36552afedd6e1 0x716b36552afedd6e 0xfd3380038ffffffa 0x2fd3380038ffffff

def z881 : W := mkw 0xfe11fb97f0000000 0x0fe11fb97f000000 0x00007fc3f0000001 0xb00007fc3f000000

def z882 : W := mkw 0x00ee80330d5a3300 0x000ee80330d5a330 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z883 : W := mkw 0x2ffffbbf5d5a3b00 0x82ffffbbf5d5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z884 : W := mkw 0x4215c5a1bb8196e1 0x14215c5a1bb8196e 0xcf3fc3e3ff81ffff 0x7cf3fc3e3ff81fff

def z885 : W := mkw 0xfefffbbff096a1b4 0x0fefffbbff096a1b 0x56fffffff18e23ff 0xf56fffffff18e23f

def z886 : W := mkw 0x00a0001209001200 0x000a000120900120 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z887 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x73fffffff1fe000f 0xf73fffffff1fe000

def z888 : W := mkw 0x52116984f0000000 0x052116984f000000 0x00007fc070000001 0x900007fc07000000

def z889 : W := mkw 0xfffffbbffd582800 0x0fffffbbffd58280 0xf7fffffffffe3c0f 0xff7fffffffffe3c0

def z890 : W := mkw 0x06b37300098c8000 0x506b37300098c800 0x5033ffc0018e000b 0x85033ffc0018e000

def z891 : W := mkw 0xdeb3e113a98a93a1 0x9deb3e113a98a93a 0x50338003818e038a 0x250338003818e038

def z892 : W := mkw 0x00ea04400fedc000 0x700ea04400fedc00 0xf9c000000fffc000 0x0f9c000000fffc00

def z893 : W := mkw 0x09ee80bb1d5a3b00 0x809ee80bb1d5a3b0 0xf7ffc3fffffe3f8f 0x7f7ffc3fffffe3f8

def z894 : W := mkw 0xe84c9aad50000000 0x0e84c9aad5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z895 : W := mkw 0x06fff32100122100 0x006fff3210012210 0x77ffffe381fe238f 0xe77ffffe381fe238

def z896 : W := mkw 0x08ee923b00000000 0x008ee923b0000000 0x02ffffff8000000f 0xe02ffffff8000000

def z897 : W := mkw 0xf6013b8450000000 0x0f6013b845000000 0x00003fc000000000 0x800003fc00000000

def z898 : W := mkw 0x06fb7300a0000000 0x006fb7300a000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z899 : W := mkw 0x065b77400fedc000 0x7065b77400fedc00 0xf90fffc00fffc007 0x8f90fffc00fffc00

def z900 : W := mkw 0x064b3740066d4000 0x7064b3740066d400 0x300fbfc0007e0006 0x8300fbfc0007e000

def z901 : W := mkw 0x0100044006f1ecf2 0x20100044006f1ecf 0xed0000000ff1fff0 0x0ed0000000ff1fff

def z902 : W := mkw 0x06fb774006e5c000 0x206fb774006e5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z903 : W := mkw 0x0259534000a4c000 0x00259534000a4c00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z904 : W := mkw 0x4eb3e113a98e93a4 0xd4eb3e113a98e93a 0x50338003818e038a 0x250338003818e038

def z905 : W := mkw 0x27b769ac599cac52 0x527b769ac599cac5 0x5433803c718e3c7a 0x55433803c718e3c7

def z906 : W := mkw 0xfefffbbff08080a0 0x0fefffbbff08080a 0x0afffffff001c07f 0xf0afffffff001c07

def z907 : W := mkw 0x060305400fedc000 0x7060305400fedc00 0xf90380000fffc002 0x0f90380000fffc00

def z908 : W := mkw 0xf611fb85f0000000 0x0f611fb85f000000 0x0033ffc3f000000b 0xb0033ffc3f000000

def z909 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0xffffc03fffffffff 0x7ffffc03ffffffff

def z910 : W := mkw 0x29ee923b0d5a3b02 0xa29ee923b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z911 : W := mkw 0x0611730000000000 0x0061173000000000 0x023fffc00000000f 0x8023fffc00000000

def z912 : W := mkw 0x08ee803b0d481200 0x008ee803b0d48120 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z913 : W := mkw 0xf6fd7bbef0000000 0x0f6fd7bbef000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z914 : W := mkw 0xd615e1e1b0b6e1b4 0x0d615e1e1b0b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z915 : W := mkw 0x16fb7752afedd6e1 0x716fb7752afedd6e 0xffffffc38fffffff 0xaffffffc38ffffff

def z916 : W := mkw 0xfefffbbff98096e1 0x1fefffbbff98096e 0x46fffffff1803fff 0xf46fffffff1803ff

def z917 : W := mkw 0xfffffbbffddabba0 0x8fffffbbffddabba 0xffffffffffffffff 0xffffffffffffffff

def z918 : W := mkw 0x08a284530fefd300 0xf08a284530fefd30 0xf93380038fffc38a 0x2f93380038fffc38

def z919 : W := mkw 0x214c9eed56716c52 0x2214c9eed56716c5 0xaffffffffe71fc7f 0xfaffffffffe71fc7

def z920 : W := mkw 0x12b16d16eb8196e1 0x112b16d16eb8196e 0xcfffffffff81ffff 0xfcfffffffff81fff

def z921 : W := mkw 0x0100044006f5ec52 0x20100044006f5ec5 0xfd0000000ffffc70 0x0fd0000000ffffc7

def z922 : W := mkw 0x00a00c164b8196e1 0x100a00c164b8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z923 : W := mkw 0xfffffbbff4522900 0x0fffffbbff452290 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z924 : W := mkw 0x604c9aadf01221b4 0x0604c9aadf01221b 0x06cc7ffff00023f5 0xf06cc7ffff00023f

def z925 : W := mkw 0x06fb774006edc000 0x706fb774006edc00 0x3affffc0007fc00f 0x83affffc0007fc00

def z926 : W := mkw 0xf65b7b84f0000000 0x0f65b7b84f000000 0x000fffc070000007 0x9000fffc07000000

def z927 : W := mkw 0x064b1340046c4000 0x6064b1340046c400 0x32cfffc0007e0007 0x832cfffc0007e000

def z928 : W := mkw 0xfe5ffbbff0000000 0x0fe5ffbbff000000 0x000ffffff0000007 0xf000ffffff000000

def z929 : W := mkw 0xfefffbbff9001200 0x0fefffbbff900120 0x42fffffff180038f 0xf42fffffff180038

def z930 : W := mkw 0x025957400fedc000 0x7025957400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z931 : W := mkw 0xdefbfb17e0000000 0x0defbfb17e000000 0x02fffffff000000f 0xf02fffffff000000

def z932 : W := mkw 0x0148044806716c52 0x20148044806716c5 0xadc0001c0e71fc70 0x0adc0001c0e71fc7

def z933 : W := mkw 0x0000044002316450 0x0000004400231645 0xad0000000e71fc70 0x0ad0000000e71fc7

def z934 : W := mkw 0xfefffbbff08096e1 0x0fefffbbff08096e 0x4ffffffff181ffff 0xf4ffffffff181fff

def z935 : W := mkw 0x02b1610000000000 0x002b161000000000 0x02ffffc00000000f 0x802ffffc00000000

def z936 : W := mkw 0x9cb26c16eb8196e1 0x19cb26c16eb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z937 : W := mkw 0x10a02c16eb0116e1 0x110a02c16eb0116e 0x8fc07c3ffe01fff1 0xf8fc07c3ffe01fff

def z938 : W := mkw 0x09ee847b0ffffbb4 0xf09ee847b0ffffbb 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z939 : W := mkw 0xfeefbbbf50000000 0x0feefbbbf5000000 0x02cffffc70000007 0xd02cffffc7000000

def z940 : W := mkw 0x9deea03b0d5a3b00 0x89deea03b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z941 : W := mkw 0x094e8029045a2900 0x8094e8029045a290 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z942 : W := mkw 0x14b26c16eb8996e1 0x514b26c16eb8996e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z943 : W := mkw 0x214c1aac5d5a3b00 0x8214c1aac5d5a3b0 0xf7cc7ffc7ffe3f85 0xdf7cc7ffc7ffe3f8

def z944 : W := mkw 0xfeefbbbff0000000 0x0feefbbbff000000 0x00cfbffff0000006 0xf00cfbffff000000

def z945 : W := mkw 0xd6fb7300a0000000 0x0d6fb7300a000000 0x02ffffc00000000f 0x802ffffc00000000

def z946 : W := mkw 0x000004400fffe100 0x7000004400fffe10 0xfd0000000fffe380 0x0fd0000000fffe38

def z947 : W := mkw 0x204c1aac50102000 0x0204c1aac5010200 0x27cc7ffc70702005 0xd27cc7ffc7070200

def z948 : W := mkw 0xdefff33ba0000000 0x0defff33ba000000 0x02ffffff8000000f 0xe02ffffff8000000

def z949 : W := mkw 0x06eb17400f6d4000 0x606eb17400f6d400 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z950 : W := mkw 0x0000044002b7e5f5 0x10000044002b7e5f 0x7d00000001ffe3f0 0x07d00000001ffe3f

def z951 : W := mkw 0x0ffff33b0ddebb00 0xd0ffff33b0ddebb0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z952 : W := mkw 0x00ee84610fffe1b4 0x700ee84610fffe1b 0xffff80238fffe3fe 0x6ffff80238fffe3f

def z953 : W := mkw 0x000004400fe1c000 0x3000004400fe1c00 0xe90000000ff1c000 0x0e90000000ff1c00

def z954 : W := mkw 0x01000440067b6d52 0xa01000440067b6d5 0xbd0000000e7ffc70 0x0bd0000000e7ffc7

def z955 : W := mkw 0xfffffbbff0122df6 0x0fffffbbff0122df 0x06fffffff0003fff 0xf06fffffff0003ff

def z956 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0xeffc7ffffff1fffd 0xfeffc7ffffff1fff

def z957 : W := mkw 0x29ee8cff5f7b7f52 0xa29ee8cff5f7b7f5 0xffff803ffffffffe 0x7ffff803ffffffff

def z958 : W := mkw 0x5ab3e113a98e93a5 0x95ab3e113a98e93a 0x50338003818e038a 0x250338003818e038

def z959 : W := mkw 0x0efff32900000000 0x00efff3290000000 0x02ffffc00000000f 0x802ffffc00000000

def z960 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x0ffffffff001e07f 0xf0ffffffff001e07

def z961 : W := mkw 0x710488bff0123ff7 0x0710488bff0123ff 0x0400003ff0003ff0 0x70400003ff0003ff

def z962 : W := mkw 0xdffff33bad5a3b00 0x8dffff33bad5a3b0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z963 : W := mkw 0x04ea320000000000 0x004ea32000000000 0x02cc7fc000000005 0x802cc7fc00000000

def z964 : W := mkw 0x06fb730000000000 0x006fb73000000000 0x00c07fc000000001 0x800c07fc00000000

def z965 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x87fffffffe003c0f 0xf87fffffffe003c0

def z966 : W := mkw 0xfefffbbff98e93a4 0x8fefffbbff98e93a 0x52fffffff18e038f 0xf52fffffff18e038

def z967 : W := mkw 0xbefb7b1ee0000000 0x0befb7b1ee000000 0x02fffffff000000f 0xf02fffffff000000

def z968 : W := mkw 0x214c1eac52112c52 0x0214c1eac52112c5 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z969 : W := mkw 0x0100044006f5ecf6 0x20100044006f5ecf 0xad0000000e71fc70 0x0ad0000000e71fc7

def z970 : W := mkw 0xfffffbbff0102800 0x0fffffbbff010280 0x06fffffff0003c0f 0xf06fffffff0003c0

def z971 : W := mkw 0x09ee847b06716c52 0x209ee847b06716c5 0xafff803f8e71fc7e 0x6afff803f8e71fc7

def z972 : W := mkw 0x06fb73400decc000 0x706fb73400decc00 0x72ffffc001fe000f 0x872ffffc001fe000

def z973 : W := mkw 0xf00488a5f01221b4 0x0f00488a5f01221b 0x04000023f00023f0 0x704000023f00023f

def z974 : W := mkw 0x09a4803b09123b00 0x809a4803b09123b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z975 : W := mkw 0x214c1aec54706810 0x0214c1aec5470681 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z976 : W := mkw 0x21040cec52316c52 0x021040cec52316c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z977 : W := mkw 0xfffffbbff4400802 0x2fffffbbff440080 0x02fffffff000000f 0xf02fffffff000000

def z978 : W := mkw 0xfffffbbff0123b00 0x8fffffbbff0123b0 0x77fffffff1fe3f8f 0xf77fffffff1fe3f8

def z979 : W := mkw 0x1ffffb3fed5a3b00 0x81ffffb3fed5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z980 : W := mkw 0x014c122804502800 0x0014c12280450280 0xa7cc7ffc0e703c05 0xca7cc7ffc0e703c0

def z981 : W := mkw 0x000480e110b6e1b4 0x0000480e110b6e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z982 : W := mkw 0x06fb77520fedd6e1 0x706fb77520fedd6e 0xffffffff8fffffff 0xeffffffff8ffffff

def z983 : W := mkw 0x06fb731200000000 0x006fb73120000000 0x02ffffff8000000f 0xe02ffffff8000000

def z984 : W := mkw 0xf6117b84f0000000 0x0f6117b84f000000 0x02307fe3f0000009 0xf02307fe3f000000

def z985 : W := mkw 0xfeb7fbb7f0000000 0x0feb7fbb7f000000 0x023fffe3f000000f 0xf023fffe3f000000

def z986 : W := mkw 0xaefb730800000000 0x0aefb73080000000 0x02ffffc00000000f 0x802ffffc00000000

def z987 : W := mkw 0x010004400f717e53 0x3010004400f717e5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z988 : W := mkw 0x26fb7b0c40000000 0x026fb7b0c4000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z989 : W := mkw 0x5215e9a5f0000000 0x05215e9a5f000000 0x023fffe3f000000f 0xf023fffe3f000000

def z990 : W := mkw 0xfefffbadf0000000 0x0fefffbadf000000 0x02ffffc07000000f 0x902ffffc07000000

def z991 : W := mkw 0x09ee847b0fffff52 0xf09ee847b0fffff5 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z992 : W := mkw 0x09a280130d5a3b00 0x809a280130d5a3b0 0xf7f3803f8ffe3f8a 0x6f7f3803f8ffe3f8

def z993 : W := mkw 0x214c9eed56736d52 0x2214c9eed56736d5 0xafcc7ffffe71fff5 0xfafcc7ffffe71fff

def z994 : W := mkw 0x26fb7b8450000000 0x026fb7b845000000 0x02ffffc07000000f 0x902ffffc07000000

def z995 : W := mkw 0x010004400fedcc42 0x7010004400fedcc4 0xf90000000fffdc00 0x0f90000000fffdc0

def z996 : W := mkw 0x014c046806716c52 0x2014c046806716c5 0xad0c00000e71fc74 0x0ad0c00000e71fc7

def z997 : W := mkw 0x06fb77400fedc440 0x706fb77400fedc44 0xffffffc00ffffc7f 0x8ffffffc00ffffc7

def z998 : W := mkw 0x01ea04400f796c52 0x201ea04400f796c5 0xffff80000ffffc7e 0x0ffff80000ffffc7

def z999 : W := mkw 0xfffffbbffd5a3b00 0x8fffffbbffd5a3b0 0x86fffffffe003f8f 0xf86fffffffe003f8

def z1000 : W := mkw 0x0000044006e5c000 0x70000044006e5c00 0xa90000000e71c000 0x0a90000000e71c00

def z1001 : W := mkw 0xfe4fbbad50000000 0x0fe4fbbad5000000 0x000fbfc000000006 0x8000fbfc00000000

def z1002 : W := mkw 0xf6fb7b96f0000000 0x0f6fb7b96f000000 0x02fffffff000000f 0xf02fffffff000000

def z1003 : W := mkw 0x000004400ffff7f5 0x7000004400ffff7f 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1004 : W := mkw 0xfefffbbff0102010 0x0fefffbbff010201 0x06fffffff000207f 0xf06fffffff000207

def z1005 : W := mkw 0x52b16d16eb8596e5 0x152b16d16eb8596e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1006 : W := mkw 0x0000044002b7e5f4 0x00000044002b7e5f 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1007 : W := mkw 0x09ea001a0d481a00 0x809ea001a0d481a0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1008 : W := mkw 0x01000c4446716c52 0x201000c4446716c5 0xad00003c7e71fc70 0x5ad00003c7e71fc7

def z1009 : W := mkw 0x0014c0e1b0b2e1b0 0x00014c0e1b0b2e1b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1010 : W := mkw 0x00b064400fedc000 0x700b064400fedc00 0xf93000000fffc008 0x0f93000000fffc00

def z1011 : W := mkw 0x0611774002a5c000 0x70611774002a5c00 0x380fffc0007fc007 0x8380fffc0007fc00

def z1012 : W := mkw 0x065b774006edc000 0x7065b774006edc00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z1013 : W := mkw 0x10104c16e28196e1 0x010104c16e28196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1014 : W := mkw 0xb84c1abe50000000 0x0b84c1abe5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1015 : W := mkw 0x00000440066d4000 0x600000440066d400 0xb90000000e7fc000 0x0b90000000e7fc00

def z1016 : W := mkw 0x214c1aac54502c52 0x0214c1aac54502c5 0xa7cc7ffc7e703c75 0xda7cc7ffc7e703c7

def z1017 : W := mkw 0x4215c1a1b092a1a0 0x04215c1a1b092a1a 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1018 : W := mkw 0x000004400fedc4e1 0x7000004400fedc4e 0xf90000000fffc070 0x0f90000000fffc07

def z1019 : W := mkw 0x20001e8452010440 0x020001e845201044 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z1020 : W := mkw 0xfefffbbff0808000 0x0fefffbbff080800 0x4bfffffff181c00f 0xf4bfffffff181c00

def z1021 : W := mkw 0x4215c9a5f0000000 0x04215c9a5f000000 0x02fffffff000000f 0xf02fffffff000000

def z1022 : W := mkw 0xb6117b0440000000 0x0b6117b044000000 0x00007fc000000001 0x800007fc00000000

def z1023 : W := mkw 0x305c7aacf0000000 0x0305c7aacf000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1024 : W := mkw 0x000408a450000000 0x0000408a45000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1025 : W := mkw 0x000004400ba5c000 0x7000004400ba5c00 0xc90000000f81c000 0x0c90000000f81c00

def z1026 : W := mkw 0x204c1aac50000000 0x0204c1aac5000000 0x0fcc7ffc7001e075 0xd0fcc7ffc7001e07

def z1027 : W := mkw 0xb44c3aac50000000 0x0b44c3aac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1028 : W := mkw 0x000004400fedc0a0 0x7000004400fedc0a 0xfd0000000fffe3f0 0x0fd0000000fffe3f

def z1029 : W := mkw 0x000004400ba5c000 0x1000004400ba5c00 0xf90000000fffc000 0x0f90000000fffc00

def z1030 : W := mkw 0x014c0cec56716c50 0x0014c0cec56716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1031 : W := mkw 0x08ea80130d4a1300 0x808ea80130d4a130 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1032 : W := mkw 0xfffffbbff0000c42 0x0fffffbbff0000c4 0x02fffffff0001c0f 0xf02fffffff0001c0

def z1033 : W := mkw 0x10b06452afedd2a1 0x710b06452afedd2a 0xf93000038fffc388 0x2f93000038fffc38

def z1034 : W := mkw 0x06fb73000d480000 0x006fb73000d48000 0x82ffffc00e00000f 0x882ffffc00e00000

def z1035 : W := mkw 0x6bffdbbffd5a3b00 0x86bffdbbffd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1036 : W := mkw 0xfefffbbffd480000 0x0fefffbbffd48000 0x82fffffffe00000f 0xf82fffffffe00000

def z1037 : W := mkw 0xfffffbbff0123f52 0x8fffffbbff0123f5 0x06fffffff0003fff 0xf06fffffff0003ff

def z1038 : W := mkw 0xf90488bff0122df6 0x0f90488bff0122df 0x0400003ff0003ff0 0x70400003ff0003ff

def z1039 : W := mkw 0x4f4f93e9147e6914 0xe4f4f93e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z1040 : W := mkw 0x09ee803b0d5a3b00 0x809ee803b0d5a3b0 0xf0ff801f8ffe1f8e 0x2f0ff801f8ffe1f8

def z1041 : W := mkw 0xf6fb7b84fd480000 0x0f6fb7b84fd48000 0xf3ffffc07ffe000f 0x9f3ffffc07ffe000

def z1042 : W := mkw 0xfefffbbffd4a1300 0x8fefffbbffd4a130 0xf3fffffffffe038f 0xff3fffffffffe038

def z1043 : W := mkw 0x52b5e9b7f01237f5 0x052b5e9b7f01237f 0x06fffffff0003fff 0xf06fffffff0003ff

def z1044 : W := mkw 0xff5ffbadf45a2900 0x8ff5ffbadf45a290 0x300fffc0707e0007 0x9300fffc0707e000

def z1045 : W := mkw 0x000004400fedc440 0x7000004400fedc44 0xfd0000000ffffc70 0x0fd0000000ffffc7

def z1046 : W := mkw 0x16fb77520fedd201 0x716fb77520fedd20 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1047 : W := mkw 0x06fb7752afedd2a0 0x706fb7752afedd2a 0xffffffffffffffff 0xffffffffffffffff

def z1048 : W := mkw 0x06eb330000000000 0x006eb33000000000 0x00cfbfc000000006 0x800cfbfc00000000

def z1049 : W := mkw 0xfffffbbffd5a3b00 0x8fffffbbffd5a3b0 0x72fffffff1fe038f 0xf72fffffff1fe038

def z1050 : W := mkw 0x205c5aacf0000000 0x0205c5aacf000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1051 : W := mkw 0x16b36112a98092a1 0x116b36112a98092a 0x403380038180038a 0x2403380038180038

def z1052 : W := mkw 0x00ea120000000000 0x000ea12000000000 0x02ffffc00000000f 0x802ffffc00000000

def z1053 : W := mkw 0x004c1ee456716450 0x2004c1ee45671645 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1054 : W := mkw 0x214c1eec567d6c52 0x6214c1eec567d6c5 0xbfcc7ffc7e7ffc75 0xdbfcc7ffc7e7ffc7

def z1055 : W := mkw 0x065b774006edc000 0x7065b774006edc00 0xbbcfffc00e7fc007 0x8bbcfffc00e7fc00

def z1056 : W := mkw 0x20ec1abe59001200 0x020ec1abe5900120 0xc7fc7fffff803f8d 0xfc7fc7fffff803f8

def z1057 : W := mkw 0x06fb77000fc98000 0x106fb77000fc9800 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1058 : W := mkw 0x01040ce456716c52 0x201040ce456716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1059 : W := mkw 0x1dea3e1e4f491e41 0xf1dea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1060 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0xa8cc7fdc7e71dc75 0x9a8cc7fdc7e71dc7

def z1061 : W := mkw 0x28ee1abe50000000 0x028ee1abe5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1062 : W := mkw 0x294e9aad545a2900 0x8294e9aad545a290 0x32cffffc707e0007 0xd32cffffc707e000

def z1063 : W := mkw 0xfefffbbff0000452 0x0fefffbbff000045 0x02fffffff000007f 0xf02fffffff000007

def z1064 : W := mkw 0x06fff32100000000 0x006fff3210000000 0x02ffffe38000000f 0xe02ffffe38000000

def z1065 : W := mkw 0xfefffbbffd481200 0x0fefffbbffd48120 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1066 : W := mkw 0x4215c1e1b0a4c0a0 0x04215c1e1b0a4c0a 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1067 : W := mkw 0x094e8469067b6d52 0xa094e8469067b6d5 0xbd0f80000e7ffc76 0x0bd0f80000e7ffc7

def z1068 : W := mkw 0x010004400ff7fff7 0x3010004400ff7fff 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1069 : W := mkw 0x16fb7b1640000000 0x016fb7b164000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z1070 : W := mkw 0x0215c161a0b6e1a0 0x00215c161a0b6e1a 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1071 : W := mkw 0x06fb77400fedd2a1 0x706fb77400fedd2a 0xfbffffc00fffc38f 0x8fbffffc00fffc38

def z1072 : W := mkw 0x001044400fedc000 0x7001044400fedc00 0xfb3040000fffc009 0x0fb3040000fffc00

def z1073 : W := mkw 0x16fb7312a0000000 0x016fb7312a000000 0x02ffffc38000000f 0xa02ffffc38000000

def z1074 : W := mkw 0xfefffbbff98693a5 0x1fefffbbff98693a 0x52fffffff18e038f 0xf52fffffff18e038

def z1075 : W := mkw 0x06fb734009acc000 0x506fb734009acc00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z1076 : W := mkw 0x0048120004400000 0x0004812000440000 0xa3cc7fc00e700005 0x8a3cc7fc00e70000

def z1077 : W := mkw 0x06eb37400f6d4000 0x706eb37400f6d400 0xf3ffbfc00ffe000e 0x8f3ffbfc00ffe000

def z1078 : W := mkw 0x010004400ffffbb4 0xf010004400ffffbb 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1079 : W := mkw 0xfffffbbffd5a3f52 0x8fffffbbffd5a3f5 0xf7fffffffffe3fff 0xff7fffffffffe3ff

def z1080 : W := mkw 0xf90488bff0122900 0x8f90488bff012290 0x0000003ff0000000 0x70000003ff000000

def z1081 : W := mkw 0x02fb57400fedc000 0x202fb57400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1082 : W := mkw 0xbdee3abe5d583a00 0x8bdee3abe5d583a0 0xa7cc7ffc7e703c05 0xda7cc7ffc7e703c0

def z1083 : W := mkw 0x11000c56e6717ef3 0x211000c56e6717ef 0xad00003ffe71fff0 0x7ad00003ffe71fff

def z1084 : W := mkw 0xfffffbbff45a2900 0x8fffffbbff45a290 0xb7fffffffe7e3c0f 0xfb7fffffffe7e3c0

def z1085 : W := mkw 0x08a68033091a3300 0x808a68033091a330 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1086 : W := mkw 0x0904847b0ffffb00 0xf0904847b0ffffb0 0xfd00003f8fffff80 0x6fd00003f8fffff8

def z1087 : W := mkw 0x635ddbadf0122df6 0x0635ddbadf0122df 0x06fffffff0003fff 0xf06fffffff0003ff

def z1088 : W := mkw 0x010004400fedda00 0xf010004400fedda0 0xf90000000fffdc00 0x0f90000000fffdc0

def z1089 : W := mkw 0x214c1aac54400802 0x2214c1aac5440080 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1090 : W := mkw 0x06fb730004480000 0x606fb73000448000 0x02ffffc00000000f 0x802ffffc00000000

def z1091 : W := mkw 0x09ee847b0ffffff5 0x909ee847b0ffffff 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1092 : W := mkw 0xfefffbbff9081200 0x8fefffbbff908120 0x02fffffff000000f 0xf02fffffff000000

def z1093 : W := mkw 0x0048164006614000 0x2004816400661400 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1094 : W := mkw 0x09ee847b0ffffff6 0xa09ee847b0ffffff 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1095 : W := mkw 0xf9048cfff6716c52 0x2f9048cfff6716c5 0xad00003ffe71fc70 0x7ad00003ffe71fc7

def z1096 : W := mkw 0xffefbbbf5d5a3b00 0x8ffefbbbf5d5a3b0 0xf7ffbfff8ffe3f8e 0xef7ffbfff8ffe3f8

def z1097 : W := mkw 0x0100044006716c52 0x20100044006716c5 0xafc0003c0e71fc70 0x4afc0003c0e71fc7

def z1098 : W := mkw 0xf75d7bacf4502800 0x0f75d7bacf450280 0xa7cc7ffc7e703c05 0xda7cc7ffc7e703c0

def z1099 : W := mkw 0x0259530000000000 0x0025953000000000 0x02ffffc00000000f 0x802ffffc00000000

def z1100 : W := mkw 0x010004400ffdfef3 0x7010004400ffdfef 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1101 : W := mkw 0x06fb77400fedd200 0x706fb77400fedd20 0xffffffc00fffff8f 0x8ffffffc00fffff8

def z1102 : W := mkw 0xf80488bff0122100 0x0f80488bff012210 0x0400003ff0002380 0x70400003ff000238

def z1103 : W := mkw 0x16b17b16e0000000 0x016b17b16e000000 0x02f07ffff0000009 0xf02f07ffff000000

def z1104 : W := mkw 0x000004400fedc0b4 0x7000004400fedc0b 0xf90000000fffc070 0x0f90000000fffc07

def z1105 : W := mkw 0xe64d1bac50000000 0x0e64d1bac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1106 : W := mkw 0x0000044002214000 0x2000004400221400 0x080000000001c000 0x0080000000001c00

def z1107 : W := mkw 0x06fb730009808000 0x106fb73000980800 0x42ffffc00180000f 0x842ffffc00180000

def z1108 : W := mkw 0xbffb7b1e4d481a00 0x8bffb7b1e4d481a0 0xf3ffffdc0ffe1c0f 0x8f3ffffdc0ffe1c0

def z1109 : W := mkw 0xd6fb7740afedc000 0x7d6fb7740afedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1110 : W := mkw 0x4615f3a1b0000000 0x04615f3a1b000000 0x023fffe3f000000f 0xf023fffe3f000000

def z1111 : W := mkw 0x4211c141a0a6c1a4 0x04211c141a0a6c1a 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1112 : W := mkw 0x214c1aac50102812 0x0214c1aac5010281 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1113 : W := mkw 0x09a284530f7b7f52 0xa09a284530f7b7f5 0xfd3380038ffffffa 0x2fd3380038ffffff

def z1114 : W := mkw 0x00a484730bb7f7f5 0x100a484730bb7f7f 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1115 : W := mkw 0x06fb734000244000 0x006fb73400024400 0x32ffffc0007e000f 0x832ffffc0007e000

def z1116 : W := mkw 0x20ee1aac5d480000 0x020ee1aac5d48000 0xf3fffffc7ffe000f 0xdf3fffffc7ffe000

def z1117 : W := mkw 0x06fb730009080000 0x006fb73000908000 0x52ffffc0018e000f 0x852ffffc0018e000

def z1118 : W := mkw 0xf6117b84f0000000 0x0f6117b84f000000 0x023fffc07000000f 0x9023fffc07000000

def z1119 : W := mkw 0x010004400ffffff5 0x9010004400ffffff 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1120 : W := mkw 0x52b5e9b7f9123300 0x052b5e9b7f912330 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1121 : W := mkw 0xfe15fbbff0000000 0x0fe15fbbff000000 0x023ffffff000000f 0xf023ffffff000000

def z1122 : W := mkw 0x35ea3e1e4f491e43 0x735ea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1123 : W := mkw 0x46117380b0000000 0x046117380b000000 0x00007fc070000001 0x900007fc07000000

def z1124 : W := mkw 0x094e84690fffe900 0xf094e84690fffe90 0xf90f80000fffc006 0x0f90f80000fffc00

def z1125 : W := mkw 0x00104c04eb8196e1 0x100104c04eb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1126 : W := mkw 0x09a6803b0d5a3b00 0x809a6803b0d5a3b0 0xf533803f8ffe3f8a 0x6f533803f8ffe3f8

def z1127 : W := mkw 0xfefffbbff00000a0 0x0fefffbbff00000a 0x06fffffff00023ff 0xf06fffffff00023f

def z1128 : W := mkw 0x61048cedf6f7edf6 0x261048cedf6f7edf 0xfd00003ffffffff0 0x7fd00003ffffffff

def z1129 : W := mkw 0xfefffbbff0021300 0x8fefffbbff002130 0x02fffffff000038f 0xf02fffffff000038

def z1130 : W := mkw 0x0000044002a5c452 0x70000044002a5c45 0x080000000001c070 0x0080000000001c07

def z1131 : W := mkw 0xf6117b84f08080a0 0x0f6117b84f08080a 0x4f307fe3f181e3f9 0xf4f307fe3f181e3f

def z1132 : W := mkw 0xf6117b84f08080a1 0x1f6117b84f08080a 0x00007fc070000001 0x900007fc07000000

def z1133 : W := mkw 0xfeb37b96f0000000 0x0feb37b96f000000 0x00007fc070000001 0x900007fc07000000

def z1134 : W := mkw 0x01481e4446716c52 0x201481e4446716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1135 : W := mkw 0x20041aa450000000 0x020041aa45000000 0x020c7fe070000005 0xd020c7fe07000000

def z1136 : W := mkw 0x06fb77400fedc452 0x706fb77400fedc45 0xfbffffc00fffc07f 0x8fbffffc00fffc07

def z1137 : W := mkw 0x09ea045a0fedda00 0xf09ea045a0fedda0 0xf9c0001c0fffdc00 0x0f9c0001c0fffdc0

def z1138 : W := mkw 0x21481ecc56614c52 0x221481ecc56614c5 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z1139 : W := mkw 0x10b06816e98092a0 0x010b06816e98092a 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1140 : W := mkw 0x10000c16e28196e1 0x110000c16e28196e 0x0c00003ff001fff0 0x70c00003ff001fff

def z1141 : W := mkw 0x06fb77400f6d4000 0x706fb77400f6d400 0xb2ffffc00e7e000f 0x8b2ffffc00e7e000

def z1142 : W := mkw 0x21041eec52316c52 0x221041eec52316c5 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z1143 : W := mkw 0x06ff732800000000 0x006ff73280000000 0x02fffffc0000000f 0xc02fffffc0000000

def z1144 : W := mkw 0x29ee1abe5d481a00 0x829ee1abe5d481a0 0x82cc7ffc7e001c05 0xd82cc7ffc7e001c0

def z1145 : W := mkw 0x04ea32000d480000 0x004ea32000d48000 0x80c03c000e000000 0x880c03c000e00000

def z1146 : W := mkw 0x6affdbbff0000000 0x06affdbbff000000 0x02fffffff000000f 0xf02fffffff000000

def z1147 : W := mkw 0x27ff7fec5f796c52 0x227ff7fec5f796c5 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z1148 : W := mkw 0x065b730000000000 0x0065b73000000000 0x000fffc000000007 0x8000fffc00000000

def z1149 : W := mkw 0xfefffbbff01237f5 0x0fefffbbff01237f 0x06fffffff0003fff 0xf06fffffff0003ff

def z1150 : W := mkw 0x20481a8c50000000 0x020481a8c5000000 0x00c07fdc70000001 0x900c07fdc7000000

def z1151 : W := mkw 0x0000044002a5c4e1 0x70000044002a5c4e 0x080000000001c070 0x0080000000001c07

def z1152 : W := mkw 0x204c1eec52214452 0x2204c1eec5221445 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z1153 : W := mkw 0x000004400ba1d6f3 0x3000004400ba1d6f 0xcd0000000f81fff0 0x0cd0000000f81fff

def z1154 : W := mkw 0x06fb77400f694000 0x206fb77400f69400 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1155 : W := mkw 0xee4f9bad50000000 0x0ee4f9bad5000000 0x00cfbfdc00000006 0x800cfbfdc0000000

def z1156 : W := mkw 0x26ff7bac598c8000 0x526ff7bac598c800 0x52fffffc718e000f 0xd52fffffc718e000

def z1157 : W := mkw 0x66fffbadf0000000 0x066fffbadf000000 0x02fffffff000000f 0xf02fffffff000000

def z1158 : W := mkw 0x09ee803b04522900 0x009ee803b0452290 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1159 : W := mkw 0xf6b37b84f0000000 0x0f6b37b84f000000 0x0033ffc07000000b 0x90033ffc07000000

def z1160 : W := mkw 0x10a02c164b011641 0x110a02c164b01164 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1161 : W := mkw 0xfeb7fbbff0000000 0x0feb7fbbff000000 0x0033fffff000000b 0xf0033fffff000000

def z1162 : W := mkw 0x16fb7f16efc996e1 0x116fb7f16efc996e 0xffffffffffffffff 0xffffffffffffffff

def z1163 : W := mkw 0x674f93e9147e6916 0x6674f93e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z1164 : W := mkw 0x20000cc452214452 0x220000cc45221445 0x080000007001c070 0x1080000007001c07

def z1165 : W := mkw 0x0104046006716c52 0x20104046006716c5 0xaf0c00200e71fc74 0x4af0c00200e71fc7

def z1166 : W := mkw 0x00b06412ab8192a0 0x100b06412ab8192a 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1167 : W := mkw 0xf94c9abff4523b00 0x8f94c9abff4523b0 0xa7cc7ffffe703f85 0xfa7cc7ffffe703f8

def z1168 : W := mkw 0x46fbf301a0000000 0x046fbf301a000000 0x02ffffc38000000f 0xa02ffffc38000000

def z1169 : W := mkw 0x304c1abef00016e1 0x0304c1abef00016e 0x06cc7ffff0003ff5 0xf06cc7ffff0003ff

def z1170 : W := mkw 0xdeb3f313a0000000 0x0deb3f313a000000 0x0033ffc38000000b 0xa0033ffc38000000

def z1171 : W := mkw 0x46fbf301a08681a4 0x046fbf301a08681a 0x52ffffc3818e038f 0xa52ffffc3818e038

def z1172 : W := mkw 0x06b365400badc000 0x706b365400badc00 0x58338000018fc00a 0x058338000018fc00

def z1173 : W := mkw 0x10f87a16e0000000 0x010f87a16e000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1174 : W := mkw 0x09ee847b0fffffe1 0xf09ee847b0fffffe 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1175 : W := mkw 0x07fb77480fedc800 0x707fb77480fedc80 0xfbffffdc0fffdc0f 0x8fbffffdc0fffdc0

def z1176 : W := mkw 0x16fb7752afedd2a1 0x716fb7752afedd2a 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z1177 : W := mkw 0x10b06856e0b6e1b4 0x010b06856e0b6e1b 0x7ff07c3ff1ffe3f9 0xf7ff07c3ff1ffe3f

def z1178 : W := mkw 0xdefbf313ad4a1300 0x8defbf313ad4a130 0xf3ffffc38ffe038f 0xaf3ffffc38ffe038

def z1179 : W := mkw 0x400484e1bfffe1b4 0x7400484e1bfffe1b 0xfd000023ffffe3f0 0x7fd000023ffffe3f

def z1180 : W := mkw 0xfefffbbff08080a0 0x0fefffbbff08080a 0x42fffffff180038f 0xf42fffffff180038

def z1181 : W := mkw 0x9efb731200000000 0x09efb73120000000 0x02ffffc00000000f 0x802ffffc00000000

def z1182 : W := mkw 0x044a16400fedc000 0x7044a16400fedc00 0xf90000000fffc000 0x0f90000000fffc00

def z1183 : W := mkw 0x0000044006716010 0x2000004400671601 0xad0000000e71e070 0x0ad0000000e71e07

def z1184 : W := mkw 0x06b177400ba5c000 0x706b177400ba5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1185 : W := mkw 0xfefbfb97f0000000 0x0fefbfb97f000000 0x02ffffc3f000000f 0xb02ffffc3f000000

def z1186 : W := mkw 0x21001ec456716c52 0x221001ec456716c5 0xafc07ffc7e71fc71 0xdafc07ffc7e71fc7

def z1187 : W := mkw 0xef4f93e914766916 0x2ef4f93e91476691 0x300f83c0007e0006 0x0300f83c0007e000

def z1188 : W := mkw 0xfefffbbff98e9300 0xdfefffbbff98e930 0x52fffffff18e038f 0xf52fffffff18e038

def z1189 : W := mkw 0xfefffbbff9001201 0x1fefffbbff900120 0x02fffffff000000f 0xf02fffffff000000

def z1190 : W := mkw 0x0fffe57b0ffffb00 0xf0fffe57b0ffffb0 0xffff803f8fffff8e 0x6ffff803f8fffff8

def z1191 : W := mkw 0x20481ec456614452 0x220481ec45661445 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1192 : W := mkw 0xfefffbbff00c0000 0x4fefffbbff00c000 0x12fffffff00e000f 0xf12fffffff00e000

def z1193 : W := mkw 0x0100044006f1ecf3 0x30100044006f1ecf 0xad0000000e71fc70 0x0ad0000000e71fc7

def z1194 : W := mkw 0x10a00c16eb0116e1 0x010a00c16eb0116e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1195 : W := mkw 0x20041ee452316452 0x220041ee45231645 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1196 : W := mkw 0xf80488bff01237f5 0x0f80488bff01237f 0x0400003ff0003ff0 0x70400003ff0003ff

def z1197 : W := mkw 0xf04c1aacf0000000 0x0f04c1aacf000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1198 : W := mkw 0x690488bff0123ff6 0x8690488bff0123ff 0x0400003ff0003ff0 0x70400003ff0003ff

def z1199 : W := mkw 0xfefff3bbb0000000 0x0fefff3bbb000000 0x02ffffc38000000f 0xa02ffffc38000000

def z1200 : W := mkw 0xfeefbbbf50000000 0x0feefbbbf5000000 0x02ffbfff8000000e 0xe02ffbfff8000000

def z1201 : W := mkw 0x0000044002316452 0x2000004400231645 0x2d0000000071e070 0x02d0000000071e07

def z1202 : W := mkw 0x4215c1e1b0326110 0x04215c1e1b032611 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1203 : W := mkw 0x52b16996f0000000 0x052b16996f000000 0x02f07ffff0000009 0xf02f07ffff000000

def z1204 : W := mkw 0x00f8720000000000 0x000f872000000000 0x02fc7fc00000000d 0x802fc7fc00000000

def z1205 : W := mkw 0x06fb77400fedc4e1 0x706fb77400fedc4e 0xfbffffc00fffc07f 0x8fbffffc00fffc07

def z1206 : W := mkw 0xfefffbbff4480000 0x6fefffbbff448000 0x02fffffff000000f 0xf02fffffff000000

def z1207 : W := mkw 0xfeeb3b9e50000000 0x0feeb3b9e5000000 0x00c03fdc00000000 0x800c03fdc0000000

def z1208 : W := mkw 0xf615fba5f0000000 0x0f615fba5f000000 0x00007fe3f0000001 0xf00007fe3f000000

def z1209 : W := mkw 0xfe5ffbadf0000000 0x0fe5ffbadf000000 0x023fffe3f000000f 0xf023fffe3f000000

def z1210 : W := mkw 0xf6b37b84f98c8000 0x5f6b37b84f98c800 0x5033ffc0718e000b 0x95033ffc0718e000

def z1211 : W := mkw 0x014c16e816716810 0x2014c16e81671681 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1212 : W := mkw 0x0048044006614000 0x2004804400661400 0xabcc00000e71c004 0x0abcc00000e71c00

def z1213 : W := mkw 0x52b1e553abb7f7f5 0x152b1e553abb7f7f 0xfd3380038ffffffa 0x2fd3380038ffffff

def z1214 : W := mkw 0xfefffbbff0122114 0x0fefffbbff012211 0x02fffffff000000f 0xf02fffffff000000

def z1215 : W := mkw 0x204c12a810000000 0x0204c12a81000000 0x02cc7fc000000005 0x802cc7fc00000000

def z1216 : W := mkw 0x66117fc4f2a5c4f6 0x766117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1217 : W := mkw 0x614c92e914726916 0x2614c92e91472691 0x200c03c000700004 0x0200c03c00070000

def z1218 : W := mkw 0x0100044006716c52 0x20100044006716c5 0xa00000000e701c00 0x0a00000000e701c0

def z1219 : W := mkw 0x0000044002a5c0b4 0x70000044002a5c0b 0x080000000001c070 0x0080000000001c07

def z1220 : W := mkw 0x10b06c16eb8196e1 0x110b06c16eb8196e 0x8cc07c3ffe01fff1 0xf8cc07c3ffe01fff

def z1221 : W := mkw 0x01ee003a0d583a00 0x001ee003a0d583a0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1222 : W := mkw 0x0efb775a0fedc000 0x70efb775a0fedc00 0xfbffffdc0fffc00f 0x8fbffffdc0fffc00

def z1223 : W := mkw 0xfefffbbff9080000 0x0fefffbbff908000 0x52fffffff18e000f 0xf52fffffff18e000

def z1224 : W := mkw 0x00000c04e20104e0 0x000000c04e20104e 0x8fc07c3ffe01fff1 0xf8fc07c3ffe01fff

def z1225 : W := mkw 0xf90488bff0123bb4 0x8f90488bff0123bb 0x0400003ff0003ff0 0x70400003ff0003ff

def z1226 : W := mkw 0x07b365400ffdec52 0x707b365400ffdec5 0xfd3380000ffffc7a 0x0fd3380000ffffc7

def z1227 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x47fffffff180238f 0xf47fffffff180238

def z1228 : W := mkw 0x214c1eec567b6d52 0xa214c1eec567b6d5 0xbfcc7ffc7e7ffc75 0xdbfcc7ffc7e7ffc7

def z1229 : W := mkw 0xf615fba5f0122100 0x0f615fba5f012210 0x773fffe3f1fe238f 0xf773fffe3f1fe238

def z1230 : W := mkw 0x400488a5f01225f4 0x0400488a5f01225f 0x0400003ff0003ff0 0x70400003ff0003ff

def z1231 : W := mkw 0x08ee803b09123300 0x008ee803b0912330 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1232 : W := mkw 0x56fffbb7f0000000 0x056fffbb7f000000 0x02fffffff000000f 0xf02fffffff000000

def z1233 : W := mkw 0xeffff3a91d5a2900 0x8effff3a91d5a290 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z1234 : W := mkw 0x010404e016716c52 0x2010404e016716c5 0xad0000207e71fc70 0x5ad0000207e71fc7

def z1235 : W := mkw 0x16fb7312a98092a1 0x116fb7312a98092a 0x42ffffc38180038f 0xa42ffffc38180038

def z1236 : W := mkw 0x0211454002a5c000 0x00211454002a5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1237 : W := mkw 0x265d7bac50000000 0x0265d7bac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1238 : W := mkw 0x18b26c16eb8996e1 0x918b26c16eb8996e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1239 : W := mkw 0x10b06c16e28184e0 0x010b06c16e28184e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1240 : W := mkw 0xee5fdbadf0000000 0x0ee5fdbadf000000 0x02fffffff000000f 0xf02fffffff000000

def z1241 : W := mkw 0x06ff73a010000000 0x006ff73a01000000 0x02ffffe07000000f 0xd02ffffe07000000

def z1242 : W := mkw 0x00481a0440000000 0x000481a044000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1243 : W := mkw 0x01ee80290d5a2900 0x001ee80290d5a290 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1244 : W := mkw 0x004a04400fedc000 0x7004a04400fedc00 0xf90f80000fffc006 0x0f90f80000fffc00

def z1245 : W := mkw 0x204c1aac54400000 0x0204c1aac5440000 0xa3cc7ffc7e700005 0xda3cc7ffc7e70000

def z1246 : W := mkw 0x00001e4442214440 0x200001e444221444 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z1247 : W := mkw 0xf6117b84f00004e1 0x0f6117b84f00004e 0x00007fc070000071 0x900007fc07000007

def z1248 : W := mkw 0x000004400fe1d6e1 0x3000004400fe1d6e 0xed0000000ff1fff0 0x0ed0000000ff1fff

def z1249 : W := mkw 0x600488a5f01225f6 0x0600488a5f01225f 0x04000023f00023f0 0x704000023f00023f

def z1250 : W := mkw 0x0100044006736d52 0x20100044006736d5 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1251 : W := mkw 0x46b3e541afffe1b4 0x746b3e541afffe1b 0xfd3380038fffe3fa 0x2fd3380038fffe3f

def z1252 : W := mkw 0x0000044006f7e1b4 0x20000044006f7e1b 0xfd0000000fffe3f0 0x0fd0000000fffe3f

def z1253 : W := mkw 0xfe117b9ef0000000 0x0fe117b9ef000000 0x00007fdc70000001 0x900007fdc7000000

def z1254 : W := mkw 0x10b06c16eb011640 0x010b06c16eb01164 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1255 : W := mkw 0xf6b17b96f0000000 0x0f6b17b96f000000 0x00307fc3f0000009 0xb00307fc3f000000

def z1256 : W := mkw 0xfffffbbff0001a00 0x8fffffbbff0001a0 0x02fffffff0001c0f 0xf02fffffff0001c0

def z1257 : W := mkw 0x04ea36400f694000 0x704ea36400f69400 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1258 : W := mkw 0x290488bf50123b00 0x8290488bf50123b0 0x0400003ff0003f80 0x70400003ff0003f8

def z1259 : W := mkw 0x014c046806716800 0x2014c04680671680 0xafcc003c0e71fc04 0x4afcc003c0e71fc0

def z1260 : W := mkw 0x214c1aac50000c42 0x0214c1aac50000c4 0x02cc7ffc70001c05 0xd02cc7ffc70001c0

def z1261 : W := mkw 0x0100044006716812 0x2010004400671681 0xa90000000e71c000 0x0a90000000e71c00

def z1262 : W := mkw 0x204c1aac50000000 0x0204c1aac5000000 0x87cc7ffc7e003c05 0xd87cc7ffc7e003c0

def z1263 : W := mkw 0x204c9aad50122100 0x0204c9aad5012210 0x77fffffff1fe238f 0xf77fffffff1fe238

def z1264 : W := mkw 0x00b06c164b819640 0x100b06c164b81964 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1265 : W := mkw 0x214e1eec56796c52 0x2214e1eec56796c5 0xbfcffffc7e7ffc77 0xdbfcffffc7e7ffc7

def z1266 : W := mkw 0xef4f9bad545a2900 0x8ef4f9bad545a290 0xb7cffffc7e7e3c07 0xdb7cffffc7e7e3c0

def z1267 : W := mkw 0x004a164006694000 0x2004a16400669400 0xbbcfffc00e7fc007 0x8bbcfffc00e7fc00

def z1268 : W := mkw 0xfefffbbff0020100 0x0fefffbbff002010 0x52fffffff18e038f 0xf52fffffff18e038

def z1269 : W := mkw 0x0211574002a5c000 0x20211574002a5c00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z1270 : W := mkw 0x00000c1642011640 0x000000c164201164 0x8fc07c3ffe01fff1 0xf8fc07c3ffe01fff

def z1271 : W := mkw 0x06fb730000848000 0x506fb73000084800 0x02ffffc00000000f 0x802ffffc00000000

def z1272 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xf0ffbfc00ffe000e 0x8f0ffbfc00ffe000

def z1273 : W := mkw 0x214c1eac56410c42 0x2214c1eac56410c4 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z1274 : W := mkw 0x000004400fedc000 0x7000004400fedc00 0xfb3f80000fffc00e 0x0fb3f80000fffc00

def z1275 : W := mkw 0x0000044002b7e5f6 0x20000044002b7e5f 0x7d00000001ffe3f0 0x07d00000001ffe3f

def z1276 : W := mkw 0x021145400fedc000 0x7021145400fedc00 0xf93380000fffc00a 0x0f93380000fffc00

def z1277 : W := mkw 0x064b1740066d4000 0x6064b1740066d400 0xb0cfbfc00e7e0006 0x8b0cfbfc00e7e000

def z1278 : W := mkw 0x210404e816716c52 0x2210404e816716c5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z1279 : W := mkw 0x06fb731209001200 0x006fb73120900120 0xc7ffffff8f803f8f 0xec7ffffff8f803f8

def z1280 : W := mkw 0x06fb7300000c0000 0x406fb7300000c000 0x12ffffc0000e000f 0x812ffffc0000e000

def z1281 : W := mkw 0x214c1eec56776d56 0x2214c1eec56776d5 0xbfcc7ffc7e7ffc75 0xdbfcc7ffc7e7ffc7

def z1282 : W := mkw 0x06fb730000808000 0x006fb73000080800 0x4bffffc00181c00f 0x84bffffc00181c00

def z1283 : W := mkw 0xfefffbbff0102000 0x0fefffbbff010200 0x27fffffff070200f 0xf27fffffff070200

def z1284 : W := mkw 0x72117fc4f2a5c4f7 0x372117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1285 : W := mkw 0x0000044006e5c000 0x20000044006e5c00 0xf90000000fffc000 0x0f90000000fffc00

def z1286 : W := mkw 0x4315c1e9b0b6e9b4 0x04315c1e9b0b6e9b 0x7f3fc3fff1ffffff 0x77f3fc3fff1fffff

def z1287 : W := mkw 0xfefffbbff096a1a4 0x0fefffbbff096a1a 0x77fffffff1fe238f 0xf77fffffff1fe238

def z1288 : W := mkw 0x06fb65400fedc000 0x706fb65400fedc00 0xfbff80000fffc00e 0x0fbff80000fffc00

def z1289 : W := mkw 0xf6117b84f0000000 0x0f6117b84f000000 0x02c07ffc70000001 0xd02c07ffc7000000

def z1290 : W := mkw 0x010004400ff1ec52 0x3010004400ff1ec5 0xed0000000ff1fc70 0x0ed0000000ff1fc7

def z1291 : W := mkw 0xe94c9eed56716c52 0x2e94c9eed56716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1292 : W := mkw 0x0100044006736df6 0x20100044006736df 0xad0000000e71fff0 0x0ad0000000e71fff

def z1293 : W := mkw 0x0deeb23b0d5a3b00 0x80deeb23b0d5a3b0 0xf7ffbc3f8ffe3f8e 0xef7ffbc3f8ffe3f8

def z1294 : W := mkw 0xe9ee80bb1d5a3b00 0x8e9ee80bb1d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1295 : W := mkw 0x421141c0b0a4c0b4 0x0421141c0b0a4c0b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1296 : W := mkw 0xfefbfb1fe0000000 0x0fefbfb1fe000000 0x02ffffdf8000000f 0xa02ffffdf8000000

def z1297 : W := mkw 0xf90488bff0123f52 0x8f90488bff0123f5 0x0400003ff0003ff0 0x70400003ff0003ff

def z1298 : W := mkw 0x000004400fedd641 0x7000004400fedd64 0xf90000000fffdc00 0x0f90000000fffdc0

def z1299 : W := mkw 0x21041aac50102c52 0x021041aac50102c5 0x04007ffc70003c71 0xd04007ffc70003c7

def z1300 : W := mkw 0xfffffbbffd481a00 0x8fffffbbffd481a0 0xf3fffffffffe1c0f 0xff3fffffffffe1c0

def z1301 : W := mkw 0xbcee3abe50000000 0x0bcee3abe5000000 0x00cc3fdc00000004 0x800cc3fdc0000000

def z1302 : W := mkw 0x010004400f796c52 0x2010004400f796c5 0xfd0000000ffffc70 0x0fd0000000ffffc7

def z1303 : W := mkw 0x00040ca452010440 0x000040ca45201044 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z1304 : W := mkw 0x0100044006737f52 0xa0100044006737f5 0xad0000000e71fff0 0x0ad0000000e71fff

def z1305 : W := mkw 0x12b16d16eb8596e1 0x112b16d16eb8596e 0xdff3fc3fff8ffffb 0xfdff3fc3fff8ffff

def z1306 : W := mkw 0x07fb77400fedcc42 0x707fb77400fedcc4 0xfbffffc00fffdc0f 0x8fbffffc00fffdc0

def z1307 : W := mkw 0x000484610fffe100 0x7000484610fffe10 0xff3f80238fffe38e 0x6ff3f80238fffe38

def z1308 : W := mkw 0x00104440afedc0a0 0x700104440afedc0a 0xff304023ffffe3f9 0x7ff304023ffffe3f

def z1309 : W := mkw 0x42114dc4f2a5c4f4 0x042114dc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1310 : W := mkw 0xdeb7e9b7f0000000 0x0deb7e9b7f000000 0x02fffffff000000f 0xf02fffffff000000

def z1311 : W := mkw 0x0100044006716800 0x2010004400671680 0xad0000000e71fc00 0x0ad0000000e71fc0

def z1312 : W := mkw 0x5affe9bff0000000 0x05affe9bff000000 0x02fffffff000000f 0xf02fffffff000000

def z1313 : W := mkw 0x000004400ba5d6e1 0x7000004400ba5d6e 0xcd0000000f81fff0 0x0cd0000000f81fff

def z1314 : W := mkw 0x08ee847b0fedc000 0x708ee847b0fedc00 0xfbff803f8fffc00e 0x6fbff803f8fffc00

def z1315 : W := mkw 0x46fb7740afedc0a4 0x746fb7740afedc0a 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1316 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0xfffffffc7ffffc7f 0xdfffffffc7ffffc7

def z1317 : W := mkw 0x214c92e914726912 0x2214c92e91472691 0x300f83c0007e0006 0x0300f83c0007e000

def z1318 : W := mkw 0x064b130004480000 0x0064b13000448000 0x300f83c0007e0006 0x0300f83c0007e000

def z1319 : W := mkw 0x0100044006776d56 0x20100044006776d5 0xbd0000000e7ffc70 0x0bd0000000e7ffc7

def z1320 : W := mkw 0x294c9abf50123b00 0x8294c9abf50123b0 0x06cc7ffff0003f85 0xf06cc7ffff0003f8

def z1321 : W := mkw 0x01a004520f717e52 0x201a004520f717e5 0xeff0003f8ff1fff8 0x6eff0003f8ff1fff

def z1322 : W := mkw 0x065b7340046c4000 0x6065b7340046c400 0x300fffc0007e0007 0x8300fffc0007e000

def z1323 : W := mkw 0x06fb7740066d4000 0x606fb7740066d400 0xbbffffc00e7fc00f 0x8bbffffc00e7fc00

def z1324 : W := mkw 0xb6fb7b0440000000 0x0b6fb7b044000000 0x02ffffc00000000f 0x802ffffc00000000

def z1325 : W := mkw 0x30107a84f0000000 0x030107a84f000000 0x00007fc070000001 0x900007fc07000000

def z1326 : W := mkw 0xfefffbbff90a1300 0x8fefffbbff90a130 0xd7ffffffff8e3f8f 0xfd7ffffffff8e3f8

def z1327 : W := mkw 0xbefffb3f40000000 0x0befffb3f4000000 0x02ffffff8000000f 0xe02ffffff8000000

def z1328 : W := mkw 0x5bffe9bffd5a3b00 0x85bffe9bffd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1329 : W := mkw 0xfffffbbff4400800 0x0fffffbbff440080 0x82fffffffe001c0f 0xf82fffffffe001c0

def z1330 : W := mkw 0x000004400fefc1a4 0x7000004400fefc1a 0xf90000000fffc380 0x0f90000000fffc38

def z1331 : W := mkw 0xfffffbbff91a3b00 0x8fffffbbff91a3b0 0x56fffffff18e3f8f 0xf56fffffff18e3f8

def z1332 : W := mkw 0xf6117b84f00000b4 0x0f6117b84f00000b 0x00007fc070000071 0x900007fc07000007

def z1333 : W := mkw 0xfefffbbff98092a1 0x1fefffbbff98092a 0x4ffffffff181e3ff 0xf4ffffffff181e3f

def z1334 : W := mkw 0x00ea04520fedd6e1 0x700ea04520fedd6e 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1335 : W := mkw 0x09ee80bb1d5a3b10 0x809ee80bb1d5a3b1 0xf7ff803ffffe3ffe 0x7f7ff803ffffe3ff

def z1336 : W := mkw 0xfefffbbff98092a1 0x1fefffbbff98092a 0xc7ffffffff803f8f 0xfc7ffffffff803f8

def z1337 : W := mkw 0xdeb3e113a98e93a4 0x8deb3e113a98e93a 0x50338003818e038a 0x250338003818e038

def z1338 : W := mkw 0x0100044006f5ec52 0x70100044006f5ec5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z1339 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xfffffffc0ffffc0f 0xcfffffffc0ffffc0

def z1340 : W := mkw 0x06fb77400ba5c000 0x106fb77400ba5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1341 : W := mkw 0x46fff3a1b01221b4 0x046fff3a1b01221b 0x06ffffe3f00023ff 0xf06ffffe3f00023f

def z1342 : W := mkw 0xbffffb3f4d5a3b00 0x8bffffb3f4d5a3b0 0xf7ffffff8ffe3f8f 0xef7ffffff8ffe3f8

def z1343 : W := mkw 0x400480e1b03261b4 0x0400480e1b03261b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1344 : W := mkw 0x214c1aac50102800 0x0214c1aac5010280 0x06cc7ffc70003c05 0xd06cc7ffc70003c0

def z1345 : W := mkw 0x2f4f93e9147e6912 0xe2f4f93e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z1346 : W := mkw 0xeefffbad50000000 0x0eefffbad5000000 0x02fffffc7000000f 0xd02fffffc7000000

def z1347 : W := mkw 0xfefffbbff9123300 0x0fefffbbff912330 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1348 : W := mkw 0xf615fba5f0000000 0x0f615fba5f000000 0x000fffc070000007 0x9000fffc07000000

def z1349 : W := mkw 0xfe15fbadf0000000 0x0fe15fbadf000000 0x00007fc070000001 0x900007fc07000000

def z1350 : W := mkw 0x01000440067d6c52 0x601000440067d6c5 0xbd0000000e7ffc70 0x0bd0000000e7ffc7

def z1351 : W := mkw 0xbcea3e1e4f491641 0x7bcea3e1e4f49164 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1352 : W := mkw 0xfefbfb9ff0000000 0x0fefbfb9ff000000 0x00f3ffdff000000b 0xb00f3ffdff000000

def z1353 : W := mkw 0xad4e1eec56716c52 0x2ad4e1eec56716c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1354 : W := mkw 0xfffffbbff45a2900 0x8fffffbbff45a290 0x77fffffff1fe238f 0xf77fffffff1fe238

def z1355 : W := mkw 0x06eb3340046c4000 0x606eb3340046c400 0x30cfbfc0007e0006 0x830cfbfc0007e000

def z1356 : W := mkw 0x2dea3e1e4f491e42 0xf2dea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1357 : W := mkw 0x00b06c04eb8184e0 0x100b06c04eb8184e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1358 : W := mkw 0x214c9eed56736d52 0x2214c9eed56736d5 0xbfcffffc7e7ffc77 0xdbfcffffc7e7ffc7

def z1359 : W := mkw 0x49ee80bb1d5a3b14 0x849ee80bb1d5a3b1 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1360 : W := mkw 0xfefffbbff01221b4 0x0fefffbbff01221b 0x77fffffff1fe23ff 0xf77fffffff1fe23f

def z1361 : W := mkw 0xfe5b7b8cf0000000 0x0fe5b7b8cf000000 0x00007fc070000001 0x900007fc07000000

def z1362 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x003fffc3f000000f 0xb003fffc3f000000

def z1363 : W := mkw 0x0100044006716c52 0x20100044006716c5 0x280000000071c070 0x0280000000071c07

def z1364 : W := mkw 0x010004400f797e52 0xa010004400f797e5 0xad0000000e71fc70 0x0ad0000000e71fc7

def z1365 : W := mkw 0x4b15c1e9b0b6e9b4 0x84b15c1e9b0b6e9b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1366 : W := mkw 0x0104046806716c52 0x20104046806716c5 0xad00003c0e71fc70 0x4ad00003c0e71fc7

def z1367 : W := mkw 0xfefffbbff092a1b4 0x0fefffbbff092a1b 0x4ffffffff181e3ff 0xf4ffffffff181e3f

def z1368 : W := mkw 0x014c846906f7edf6 0x2014c846906f7edf 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1369 : W := mkw 0xb4003a8450000000 0x0b4003a845000000 0x00007fc070000001 0x900007fc07000000

def z1370 : W := mkw 0xe611738010000000 0x0e61173801000000 0x00007fc000000001 0x800007fc00000000

def z1371 : W := mkw 0x06fb7740afedc0a0 0x706fb7740afedc0a 0xfbffffc38fffc38f 0xafbffffc38fffc38

def z1372 : W := mkw 0x01ec047a0ff1fef3 0x301ec047a0ff1fef 0xeffc003f8ff1fffc 0x6effc003f8ff1fff

def z1373 : W := mkw 0x26ff73a810000000 0x026ff73a81000000 0x02ffffc00000000f 0x802ffffc00000000

def z1374 : W := mkw 0x00b04c16eb8196e0 0x000b04c16eb8196e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1375 : W := mkw 0x204c1aac50000452 0x0204c1aac5000045 0x02cc7ffc70000075 0xd02cc7ffc7000007

def z1376 : W := mkw 0x00481e0442010440 0x000481e044201044 0x8fcc7ffc7e01fc75 0xd8fcc7ffc7e01fc7

def z1377 : W := mkw 0x000004400f694000 0x7000004400f69400 0xa90000000e71c000 0x0a90000000e71c00

def z1378 : W := mkw 0x00fa76400fe9c000 0x300fa76400fe9c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1379 : W := mkw 0x09ea045a0f797e52 0xa09ea045a0f797e5 0xadc0001c0e71fc70 0x0adc0001c0e71fc7

def z1380 : W := mkw 0x4311c541a6f7edf6 0x24311c541a6f7edf 0xfd3380038ffffffa 0x2fd3380038ffffff

def z1381 : W := mkw 0x06fb7740afedc0a0 0x706fb7740afedc0a 0xfbffffc07fffc07f 0x9fbffffc07fffc07

def z1382 : W := mkw 0xf6117b84f08480a4 0x0f6117b84f08480a 0x00007fc070000001 0x900007fc07000000

def z1383 : W := mkw 0x09ea801b0d4a1b00 0x809ea801b0d4a1b0 0xf3ff801f8ffe1f8e 0x2f3ff801f8ffe1f8

def z1384 : W := mkw 0x000004400fedc000 0x7000004400fedc00 0x880000000e01c000 0x0880000000e01c00

def z1385 : W := mkw 0x065b574006edc000 0x6065b574006edc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1386 : W := mkw 0x284e9aad50000000 0x0284e9aad5000000 0x02cffffc70000007 0xd02cffffc7000000

def z1387 : W := mkw 0x0efb77520fedd200 0xf0efb77520fedd20 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1388 : W := mkw 0x0000044002a5c4f5 0x10000044002a5c4f 0x080000000001c070 0x0080000000001c07

def z1389 : W := mkw 0x204c9aad50000000 0x0204c9aad5000000 0x02fffffff000000f 0xf02fffffff000000

def z1390 : W := mkw 0x06fb774002a5c000 0x706fb774002a5c00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z1391 : W := mkw 0x20001ec452214452 0x220001ec45221445 0x88c07fdc7e01dc71 0x988c07fdc7e01dc7

def z1392 : W := mkw 0x06b3610009080000 0x006b361000908000 0x50338000018e000a 0x050338000018e000

def z1393 : W := mkw 0xbcfe7abef0000000 0x0bcfe7abef000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1394 : W := mkw 0x094c803b04523b00 0x8094c803b04523b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1395 : W := mkw 0x30b07a96f0000000 0x030b07a96f000000 0x02f07ffff0000009 0xf02f07ffff000000

def z1396 : W := mkw 0x214c1eec56736d52 0x2214c1eec56736d5 0xffcc7ffc7ffffff5 0xdffcc7ffc7ffffff

def z1397 : W := mkw 0x27ff7bac50102c52 0x027ff7bac50102c5 0x06fffffc70003c7f 0xd06fffffc70003c7

def z1398 : W := mkw 0x0000044006edc000 0x70000044006edc00 0x38000000007fc000 0x038000000007fc00

def z1399 : W := mkw 0x02f977400fe5c000 0x302f977400fe5c00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1400 : W := mkw 0x00a204400fedc000 0x700a204400fedc00 0xf93380000fffc00a 0x0f93380000fffc00

def z1401 : W := mkw 0x0249174006654000 0x2024917400665400 0xbbcfffc00e7fc007 0x8bbcfffc00e7fc00

def z1402 : W := mkw 0x06fb77520fedd200 0x706fb77520fedd20 0xfbffffc38fffc38f 0xafbffffc38fffc38

def z1403 : W := mkw 0x06fb77400fedc0b4 0x706fb77400fedc0b 0xfbffffc00fffc07f 0x8fbffffc00fffc07

def z1404 : W := mkw 0x225d5bac50000000 0x0225d5bac5000000 0x02fffffc7000000f 0xd02fffffc7000000

def z1405 : W := mkw 0x07fb73000d5a3b00 0x807fb73000d5a3b0 0xf7ffffc00ffe3f8f 0x8f7ffffc00ffe3f8

def z1406 : W := mkw 0x06b365400badc000 0x506b365400badc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1407 : W := mkw 0xfefffbbff9000000 0x0fefffbbff900000 0xc3ffffffff80000f 0xfc3ffffffff80000

def z1408 : W := mkw 0x29ee80bb1d5a3b12 0x829ee80bb1d5a3b1 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1409 : W := mkw 0x52b1e113a98092a1 0x152b1e113a98092a 0x403380038180038a 0x2403380038180038

def z1410 : W := mkw 0x40b4e4a1bb93a1b4 0x140b4e4a1bb93a1b 0xcff07c23ff81e3f9 0xfcff07c23ff81e3f

def z1411 : W := mkw 0x39ea3e1e4f491e43 0xb39ea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1412 : W := mkw 0x01ea00120d5a3b00 0x801ea00120d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1413 : W := mkw 0x50048cf7fbb7f7f5 0x150048cf7fbb7f7f 0xfd00003ffffffff0 0x7fd00003ffffffff

def z1414 : W := mkw 0xf6b5fbb7f0000000 0x0f6b5fbb7f000000 0x02fffffff000000f 0xf02fffffff000000

def z1415 : W := mkw 0x72fdfbbff0000000 0x072fdfbbff000000 0x02fffffff000000f 0xf02fffffff000000

def z1416 : W := mkw 0x16fb7740afedc0a1 0x716fb7740afedc0a 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1417 : W := mkw 0x10b26c16eb8996e1 0x110b26c16eb8996e 0xdff3fc3fff8ffffb 0xfdff3fc3fff8ffff

def z1418 : W := mkw 0x46fb7380b0000000 0x046fb7380b000000 0x02ffffc07000000f 0x902ffffc07000000

def z1419 : W := mkw 0x4efff3bbb0000000 0x04efff3bbb000000 0x02fffffff000000f 0xf02fffffff000000

def z1420 : W := mkw 0xfefffbbff00a0100 0x8fefffbbff00a010 0x12fffffff00e000f 0xf12fffffff00e000

def z1421 : W := mkw 0xf6157ba4f0000000 0x0f6157ba4f000000 0x020c7fe070000005 0xd020c7fe07000000

def z1422 : W := mkw 0xfffb7b9efd481a00 0x8fffb7b9efd481a0 0x80c07fdc7e001c01 0x980c07fdc7e001c0

def z1423 : W := mkw 0x20fc7aac50000000 0x020fc7aac5000000 0x02fc7ffc7000000d 0xd02fc7ffc7000000

def z1424 : W := mkw 0x06fb7740afedc000 0x706fb7740afedc00 0xfbffffe3ffffc00f 0xffbffffe3ffffc00

def z1425 : W := mkw 0x21481e4c46614c42 0x221481e4c46614c4 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1426 : W := mkw 0x00000cc452214450 0x000000cc45221445 0x8fc07ffc7e01fc71 0xd8fc07ffc7e01fc7

def z1427 : W := mkw 0xfefb7b9ef0000000 0x0fefb7b9ef000000 0x02ffffdc7000000f 0x902ffffdc7000000

def z1428 : W := mkw 0xfefb7b9ef0000000 0x0fefb7b9ef000000 0x02f07ffff0000009 0xf02f07ffff000000

def z1429 : W := mkw 0x010004400ffffff6 0xa010004400ffffff 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1430 : W := mkw 0x06fb77000f490000 0x706fb77000f49000 0xf3ffffc00ffe000f 0x8f3ffffc00ffe000

def z1431 : W := mkw 0x0100044002316c52 0x20100044002316c5 0x0c0000000001fc70 0x00c0000000001fc7

def z1432 : W := mkw 0xfffffbbff45a3b00 0x8fffffbbff45a3b0 0x36fffffff07e3f8f 0xf36fffffff07e3f8

def z1433 : W := mkw 0x29ee9abf50123f52 0x829ee9abf50123f5 0x06fffffff0003fff 0xf06fffffff0003ff

def z1434 : W := mkw 0xfefffbbff08080a1 0x1fefffbbff08080a 0x02fffffff000000f 0xf02fffffff000000

def z1435 : W := mkw 0x02b1614000a4c000 0x002b1614000a4c00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z1436 : W := mkw 0x4ffff3bbbd5a3b00 0x84ffff3bbbd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1437 : W := mkw 0x06b377400badc000 0x706b377400badc00 0x7b3fffc001ffc00f 0x87b3fffc001ffc00

def z1438 : W := mkw 0xe6011b8450000000 0x0e6011b845000000 0x00007fc070000001 0x900007fc07000000

def z1439 : W := mkw 0xfefffbbff0001200 0x0fefffbbff000120 0x06fffffff0003f8f 0xf06fffffff0003f8

def z1440 : W := mkw 0x000004400ba5d6e1 0x1000004400ba5d6e 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1441 : W := mkw 0xfefffbbff0122100 0x0fefffbbff012210 0x32fffffff07e000f 0xf32fffffff07e000

def z1442 : W := mkw 0x0611730000848000 0x5061173000084800 0x00007fc000000001 0x800007fc00000000

def z1443 : W := mkw 0xfffffbbffddabba1 0x9fffffbbffddabba 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1444 : W := mkw 0x204c1aac50000000 0x0204c1aac5000000 0x000c7fc070000005 0x9000c7fc07000000

def z1445 : W := mkw 0x214c1aac54502800 0x0214c1aac5450280 0x22cc7ffc70700005 0xd22cc7ffc7070000

def z1446 : W := mkw 0x0efb731a00000000 0x00efb731a0000000 0x02ffffdc0000000f 0x802ffffdc0000000

def z1447 : W := mkw 0xfefffbbff90016e1 0x0fefffbbff90016e 0xc7ffffffff803fff 0xfc7ffffffff803ff

def z1448 : W := mkw 0xdeb3e113a98c92a1 0x5deb3e113a98c92a 0x50338003818e038a 0x250338003818e038

def z1449 : W := mkw 0x625d5bacf0000000 0x0625d5bacf000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1450 : W := mkw 0x0000044006614452 0x2000004400661445 0xa90000000e71c070 0x0a90000000e71c07

def z1451 : W := mkw 0x0ffb731a0d481a00 0x80ffb731a0d481a0 0x82ffffdc0e001c0f 0x882ffffdc0e001c0

def z1452 : W := mkw 0x6b4f93e9147e6916 0xa6b4f93e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z1453 : W := mkw 0x210488ad50122d52 0x0210488ad50122d5 0x0400003ff0003ff0 0x70400003ff0003ff

def z1454 : W := mkw 0x614c9eed56736d56 0x2614c9eed56736d5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1455 : W := mkw 0x304c1abef0000000 0x0304c1abef000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z1456 : W := mkw 0xbefb7b1e40000000 0x0befb7b1e4000000 0x00c07fdc00000001 0x800c07fdc0000000

def z1457 : W := mkw 0x16fb7752afedd2a1 0x716fb7752afedd2a 0xffffffff8fffff8f 0xeffffffff8fffff8

def z1458 : W := mkw 0x500488b7f01221b4 0x0500488b7f01221b 0x0400003ff00023f0 0x70400003ff00023f

def z1459 : W := mkw 0xfefffbbff4480000 0x0fefffbbff448000 0x32fffffff07e000f 0xf32fffffff07e000

def z1460 : W := mkw 0x36117fc4f2a5c4f3 0x736117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1461 : W := mkw 0xf6157bacf0000000 0x0f6157bacf000000 0x00007ffc70000001 0xd00007ffc7000000

def z1462 : W := mkw 0x000004400fefd300 0xf000004400fefd30 0xf90000000fffc380 0x0f90000000fffc38

def z1463 : W := mkw 0xfefffbbff00201a4 0x0fefffbbff00201a 0x02fffffff000038f 0xf02fffffff000038

def z1464 : W := mkw 0x02b165400fedc000 0x702b165400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1465 : W := mkw 0x000004400badc000 0x7000004400badc00 0x58000000018fc000 0x058000000018fc00

def z1466 : W := mkw 0x20ee1aac50000000 0x020ee1aac5000000 0x02fffffc7000000f 0xd02fffffc7000000

def z1467 : W := mkw 0x31fc7abefd503a00 0x031fc7abefd503a0 0xe7fc7ffffff03f8d 0xfe7fc7ffffff03f8

def z1468 : W := mkw 0x10106c04e28184e1 0x110106c04e28184e 0xcff07c3fff81fff9 0xfcff07c3fff81fff

def z1469 : W := mkw 0x610488ad50122d56 0x0610488ad50122d5 0x0400003c70003c70 0x50400003c70003c7

def z1470 : W := mkw 0x0ffff33b00123b00 0x80ffff33b00123b0 0x06ffffff80003f8f 0xe06ffffff80003f8

def z1471 : W := mkw 0x004c12a010000000 0x0004c12a01000000 0x02cc7fe070000005 0xd02cc7fe07000000

def z1472 : W := mkw 0x06b3730000000000 0x006b373000000000 0x0033ffc00000000b 0x80033ffc00000000

def z1473 : W := mkw 0xcefbf30100000000 0x0cefbf3010000000 0x02ffffc00000000f 0x802ffffc00000000

def z1474 : W := mkw 0x42b5e1a1b0000000 0x042b5e1a1b000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z1475 : W := mkw 0x6315c1e9b0b6e9b6 0x06315c1e9b0b6e9b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1476 : W := mkw 0xfffffbbff0102812 0x0fffffbbff010281 0x02fffffff000000f 0xf02fffffff000000

def z1477 : W := mkw 0xf6117b84f0848000 0x5f6117b84f084800 0x00007fc070000001 0x900007fc07000000

def z1478 : W := mkw 0x294e1eec56796c52 0xa294e1eec56796c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1479 : W := mkw 0xf6117fc4f2a5c4f5 0x1f6117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1480 : W := mkw 0x10000c16eb8196e1 0x110000c16eb8196e 0xcfc07c3fff81fff1 0xfcfc07c3fff81fff

def z1481 : W := mkw 0x31fc7abef0103ef3 0x031fc7abef0103ef 0x06fc7ffff0003ffd 0xf06fc7ffff0003ff

def z1482 : W := mkw 0xfab5e9bff0000000 0x0fab5e9bff000000 0x02fffffff000000f 0xf02fffffff000000

def z1483 : W := mkw 0xfefffbbff0848000 0x0fefffbbff084800 0x52fffffff18e000f 0xf52fffffff18e000

def z1484 : W := mkw 0x39fefabffd5a3b00 0x839fefabffd5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1485 : W := mkw 0x204c1eec56614440 0x2204c1eec5661444 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1486 : W := mkw 0xfefffbbff00012a1 0x0fefffbbff00012a 0x02fffffff000038f 0xf02fffffff000038

def z1487 : W := mkw 0x00b0600009000000 0x000b060000900000 0xc3f07c000f800009 0x8c3f07c000f80000

def z1488 : W := mkw 0x284c9abf50000000 0x0284c9abf5000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z1489 : W := mkw 0x56b3e113a98e93a5 0x556b3e113a98e93a 0x50338003818e038a 0x250338003818e038

def z1490 : W := mkw 0x425dd3a1b0000000 0x0425dd3a1b000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z1491 : W := mkw 0xf7157bacf0102c52 0x0f7157bacf0102c5 0x04007ffc70003c71 0xd04007ffc70003c7

def z1492 : W := mkw 0x21481ecc56614c52 0x221481ecc56614c5 0xabcc7fdc7e71dc75 0x9abcc7fdc7e71dc7

def z1493 : W := mkw 0x21481ecc56716c52 0x221481ecc56716c5 0xadc07fdc7e71fc71 0x9adc07fdc7e71fc7

def z1494 : W := mkw 0xfffffbbff9123b00 0x8fffffbbff9123b0 0xc7ffffffff803f8f 0xfc7ffffffff803f8

def z1495 : W := mkw 0xfefffbbff0000440 0x0fefffbbff000044 0x06fffffff0003c7f 0xf06fffffff0003c7

def z1496 : W := mkw 0x29048cff5f7b7f52 0xa29048cff5f7b7f5 0xfd00003ffffffff0 0x7fd00003ffffffff

def z1497 : W := mkw 0x0efbf313090a1300 0x80efbf313090a130 0x52ffffc3818e038f 0xa52ffffc3818e038

def z1498 : W := mkw 0xfa5ddbbff0000000 0x0fa5ddbbff000000 0x02fffffff000000f 0xf02fffffff000000

def z1499 : W := mkw 0x000004400bb1f6f1 0x1000004400bb1f6f 0xed0000000ff1fff0 0x0ed0000000ff1fff

def z1500 : W := mkw 0xee4f93a910000000 0x0ee4f93a91000000 0x02cfffc000000007 0x802cfffc00000000

def z1501 : W := mkw 0xef4f93e9147a6912 0xaef4f93e9147a691 0x300f83c0007e0006 0x0300f83c0007e000

def z1502 : W := mkw 0x1efffb3fe0000000 0x01efffb3fe000000 0x02fffffff000000f 0xf02fffffff000000

def z1503 : W := mkw 0x0000044006614440 0x2000004400661444 0xad0000000e71fc70 0x0ad0000000e71fc7

def z1504 : W := mkw 0x204c1eec52316450 0x0204c1eec5231645 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1505 : W := mkw 0x12b16112a98492a1 0x112b16112a98492a 0x50338003818e038a 0x250338003818e038

def z1506 : W := mkw 0x410484e1b6736df6 0x2410484e1b6736df 0xad000023fe71fff0 0x7ad000023fe71fff

def z1507 : W := mkw 0xf6fffba5f0000000 0x0f6fffba5f000000 0x02ffffe3f000000f 0xf02ffffe3f000000

def z1508 : W := mkw 0xfe5ffbadf0000000 0x0fe5ffbadf000000 0x02cffffc70000007 0xd02cffffc7000000

def z1509 : W := mkw 0xf65dfbadf0000000 0x0f65dfbadf000000 0x02fffffff000000f 0xf02fffffff000000

def z1510 : W := mkw 0x06fb77520fedc000 0x706fb77520fedc00 0xfbffffff8fffc00f 0xefbffffff8fffc00

def z1511 : W := mkw 0x06fb730009080000 0x506fb73000908000 0x02ffffc00000000f 0x802ffffc00000000

def z1512 : W := mkw 0xfffffbbffd5a2900 0x8fffffbbffd5a290 0xf3fffffffffe000f 0xff3fffffffffe000

def z1513 : W := mkw 0x06fb7300a08080a0 0x006fb7300a08080a 0x4fffffe3f181e3ff 0xf4fffffe3f181e3f

def z1514 : W := mkw 0x4215c1e1b0b6e1b4 0x04215c1e1b0b6e1b 0x783fc3c3f1ffc3ff 0x3783fc3c3f1ffc3f

def z1515 : W := mkw 0xfffffbbff0123fe1 0x8fffffbbff0123fe 0x06fffffff0003fff 0xf06fffffff0003ff

def z1516 : W := mkw 0x214c1eec56614c52 0x2214c1eec56614c5 0x8acc7ffc7e01dc75 0xd8acc7ffc7e01dc7

def z1517 : W := mkw 0xdeb3e113a98693a5 0x1deb3e113a98693a 0x50338003818e038a 0x250338003818e038

def z1518 : W := mkw 0xfffffbbffd481a00 0x8fffffbbffd481a0 0xc7ffffffff803f8f 0xfc7ffffffff803f8

def z1519 : W := mkw 0x46fff3a1b98e81a4 0x546fff3a1b98e81a 0x52ffffe3f18e038f 0xf52ffffe3f18e038

def z1520 : W := mkw 0xfffffbbff0103ef3 0x0fffffbbff0103ef 0x06fffffff0003fff 0xf06fffffff0003ff

def z1521 : W := mkw 0x20041aac50000000 0x020041aac5000000 0x00007ffc70000001 0xd00007ffc7000000

def z1522 : W := mkw 0xfefffbbff9080000 0x5fefffbbff908000 0x02fffffff000000f 0xf02fffffff000000

def z1523 : W := mkw 0x010004400fffe900 0xf010004400fffe90 0xf90000000fffc000 0x0f90000000fffc00

def z1524 : W := mkw 0x06fb73400decc000 0x006fb73400decc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1525 : W := mkw 0xf6fb7b84f0000000 0x0f6fb7b84f000000 0x00c07fc070000001 0x900c07fc07000000

def z1526 : W := mkw 0x00a004520fedd200 0x700a004520fedd20 0xfff0003f8fffff88 0x6fff0003f8fffff8

def z1527 : W := mkw 0x205c5aacf08080a0 0x0205c5aacf08080a 0x4ffc7ffff181e3fd 0xf4ffc7ffff181e3f

def z1528 : W := mkw 0xfefffbbff98e81a4 0x5fefffbbff98e81a 0x52fffffff18e038f 0xf52fffffff18e038

def z1529 : W := mkw 0x604c9aadf0000000 0x0604c9aadf000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z1530 : W := mkw 0x20001a8450000452 0x020001a845000045 0x00007fc070000071 0x900007fc07000007

def z1531 : W := mkw 0x16fb7b16e98c92a1 0x516fb7b16e98c92a 0x52fffffff18e038f 0xf52fffffff18e038

def z1532 : W := mkw 0xf0001a84f0000000 0x0f0001a84f000000 0x00007fc070000001 0x900007fc07000000

def z1533 : W := mkw 0x0efbf31300000000 0x00efbf3130000000 0x02ffffc38000000f 0xa02ffffc38000000

def z1534 : W := mkw 0xf8fcfabff0000000 0x0f8fcfabff000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1535 : W := mkw 0xf8049abff0000000 0x0f8049abff000000 0x00007ffff0000001 0xf00007ffff000000

def z1536 : W := mkw 0x0904847b06737f52 0xa0904847b06737f5 0xad00003f8e71fff0 0x6ad00003f8e71fff

def z1537 : W := mkw 0x625ddbadf08681a4 0x0625ddbadf08681a 0x52fffffff18e038f 0xf52fffffff18e038

def z1538 : W := mkw 0x26117b8450000000 0x026117b845000000 0x00007fc070000001 0x900007fc07000000

def z1539 : W := mkw 0x10b06c16e20116e1 0x010b06c16e20116e 0x8ff07c3ffe01fff9 0xf8ff07c3ffe01fff

def z1540 : W := mkw 0x0ffff329045a2900 0x80ffff329045a290 0x32ffffc0007e000f 0x832ffffc0007e000

def z1541 : W := mkw 0xfffffbbffd503a00 0x0fffffbbffd503a0 0xe7fffffffff03f8f 0xfe7fffffffff03f8

def z1542 : W := mkw 0x000004400fffe114 0x7000004400fffe11 0xf90000000fffc000 0x0f90000000fffc00

def z1543 : W := mkw 0x254e1eec56796c52 0x6254e1eec56796c5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1544 : W := mkw 0xbceebabf50000000 0x0bceebabf5000000 0x02fffffff000000f 0xf02fffffff000000

def z1545 : W := mkw 0x46fff3e1bdfee1b4 0x046fff3e1bdfee1b 0xffffffe3ffffe3ff 0xfffffffe3ffffe3f

def z1546 : W := mkw 0x07fb77400fedda00 0xf07fb77400fedda0 0xfbffffc00fffdc0f 0x8fbffffc00fffdc0

def z1547 : W := mkw 0x00000c4442214440 0x000000c444221444 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1548 : W := mkw 0xf6117b84f08080a0 0x0f6117b84f08080a 0x08007fc07001c071 0x908007fc07001c07

def z1549 : W := mkw 0xfefffbbff00004e1 0x0fefffbbff00004e 0x02fffffff000007f 0xf02fffffff000007

def z1550 : W := mkw 0x0100044006717ef3 0x20100044006717ef 0xad0000000e71fff0 0x0ad0000000e71fff

def z1551 : W := mkw 0x0004802100122100 0x0000480210012210 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1552 : W := mkw 0xf6b17b96f0000000 0x0f6b17b96f000000 0x00c07fdc70000001 0x900c07fdc7000000

def z1553 : W := mkw 0x0148044006716c52 0x20148044006716c5 0xafcc00000e71fc74 0x0afcc00000e71fc7

def z1554 : W := mkw 0x01ee04680ffdec52 0x701ee04680ffdec5 0xffff803c0ffffc7e 0x4ffff803c0ffffc7

def z1555 : W := mkw 0xbdeebabf5d5a3b00 0x8bdeebabf5d5a3b0 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1556 : W := mkw 0xfefffbbff98c92a1 0x5fefffbbff98c92a 0x52fffffff18e038f 0xf52fffffff18e038

def z1557 : W := mkw 0x09ee847b0f7b7b00 0xa09ee847b0f7b7b0 0xffff803f8fffff8e 0x6ffff803f8fffff8

def z1558 : W := mkw 0x000004400ba5d6f5 0x1000004400ba5d6f 0xcd0000000f81fff0 0x0cd0000000f81fff

def z1559 : W := mkw 0xf615fba5f01221b4 0x0f615fba5f01221b 0x04007fe3f00023f1 0xf04007fe3f00023f

def z1560 : W := mkw 0x4211c541afefc1a4 0x74211c541afefc1a 0xf93380038fffc38a 0x2f93380038fffc38

def z1561 : W := mkw 0xfefffbbff08480a4 0x0fefffbbff08480a 0x02fffffff000000f 0xf02fffffff000000

def z1562 : W := mkw 0xfffffbbffd5a3fe1 0x8fffffbbffd5a3fe 0xf7fffffffffe3fff 0xff7fffffffffe3ff

def z1563 : W := mkw 0x294c9eed56736d52 0xa294c9eed56736d5 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1564 : W := mkw 0xfeb3fb97f90a1300 0x8feb3fb97f90a130 0x5033ffc3f18e038b 0xb5033ffc3f18e038

def z1565 : W := mkw 0x06eb37400f6d4000 0x706eb37400f6d400 0xbbcfffc00e7fc007 0x8bbcfffc00e7fc00

def z1566 : W := mkw 0x204c1aac50102010 0x0204c1aac5010201 0x06cc7ffc70002075 0xd06cc7ffc7000207

def z1567 : W := mkw 0xfffffbbffddebba4 0x8fffffbbffddebba 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1568 : W := mkw 0x01104440a6f1ecf2 0x201104440a6f1ecf 0xef304023fff1fff9 0x7ef304023fff1fff

def z1569 : W := mkw 0x06eb37400fedc000 0x706eb37400fedc00 0xf9cfbfc00fffc006 0x8f9cfbfc00fffc00

def z1570 : W := mkw 0xfefffbbff092a1a0 0x0fefffbbff092a1a 0x7ffffffff1ffe3ff 0xf7ffffffff1ffe3f

def z1571 : W := mkw 0x0100044006614c42 0x20100044006614c4 0xa90000000e71dc00 0x0a90000000e71dc0

def z1572 : W := mkw 0xbeff7bbe50000000 0x0beff7bbe5000000 0x02fffffc7000000f 0xd02fffffc7000000

def z1573 : W := mkw 0x38fefabff0000000 0x038fefabff000000 0x02fffffff000000f 0xf02fffffff000000

def z1574 : W := mkw 0x635ddbadf4522900 0x0635ddbadf452290 0xf7fffffffffe3f8f 0xff7fffffffffe3f8

def z1575 : W := mkw 0x0000044002a5c4f6 0x20000044002a5c4f 0x080000000001c070 0x0080000000001c07

def z1576 : W := mkw 0x01ec803b0d523b00 0x001ec803b0d523b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1577 : W := mkw 0x06fb734004ecc000 0x606fb734004ecc00 0x7bffffc001ffc00f 0x87bffffc001ffc00

def z1578 : W := mkw 0x061165400fedc000 0x7061165400fedc00 0xf90000000fffc000 0x0f90000000fffc00

def z1579 : W := mkw 0x214c0cec56716c52 0x2214c0cec56716c5 0xafcc003c7e71fc74 0x5afcc003c7e71fc7

def z1580 : W := mkw 0x20481a0c40000000 0x020481a0c4000000 0x02cc7fdc00000005 0x802cc7fdc0000000

def z1581 : W := mkw 0xee5ff3a910000000 0x0ee5ff3a91000000 0x000fffc000000007 0x8000fffc00000000

def z1582 : W := mkw 0x06fb730004400000 0x006fb73000440000 0xa3ffffc00e70000f 0x8a3ffffc00e70000

def z1583 : W := mkw 0xd6117300a0000000 0x0d6117300a000000 0x00007fc000000001 0x800007fc00000000

def z1584 : W := mkw 0x294e9eed56716c52 0x2294e9eed56716c5 0xafcffffc7e71fc77 0xdafcffffc7e71fc7

def z1585 : W := mkw 0x11b06452aff1fef3 0x311b06452aff1fef 0xed3000038ff1fff8 0x2ed3000038ff1fff

def z1586 : W := mkw 0x624d9bad50000000 0x0624d9bad5000000 0x02cffffc70000007 0xd02cffffc7000000

def z1587 : W := mkw 0x264f1bac50000000 0x0264f1bac5000000 0x02cffffc70000007 0xd02cffffc7000000

def z1588 : W := mkw 0xfffffbbff0123bb4 0x8fffffbbff0123bb 0x06fffffff0003fff 0xf06fffffff0003ff

def z1589 : W := mkw 0x06fb77400fedd641 0x706fb77400fedd64 0xfbffffc00fffdc0f 0x8fbffffc00fffdc0

def z1590 : W := mkw 0xfffffbbff0122900 0x8fffffbbff012290 0x02fffffff000000f 0xf02fffffff000000

def z1591 : W := mkw 0x0104846106736d52 0x20104846106736d5 0xff3f80238ffffffe 0x6ff3f80238ffffff

def z1592 : W := mkw 0xbdea3e1e4f491e41 0x9bdea3e1e4f491e4 0x80c03c1c0e001c00 0x880c03c1c0e001c0

def z1593 : W := mkw 0xf90488bff0123fe1 0x8f90488bff0123fe 0x0400003ff0003ff0 0x70400003ff0003ff

def z1594 : W := mkw 0x06fb7b0440000000 0x006fb7b044000000 0x02fffffc7000000f 0xd02fffffc7000000

def z1595 : W := mkw 0xeeefb3a910000000 0x0eeefb3a91000000 0x00cfbfc000000006 0x800cfbfc00000000

def z1596 : W := mkw 0xf80488bff0122114 0x0f80488bff012211 0x0000003ff0000000 0x70000003ff000000

def z1597 : W := mkw 0xf6597b84f0000000 0x0f6597b84f000000 0x02cc7fc070000005 0x902cc7fc07000000

def z1598 : W := mkw 0xfefffbbff9001200 0x0fefffbbff900120 0x82fffffffe001c0f 0xf82fffffffe001c0

def z1599 : W := mkw 0xfe5dfbbff0000000 0x0fe5dfbbff000000 0x02cc7ffff0000005 0xf02cc7ffff000000

def z1600 : W := mkw 0x06fb730009000000 0x006fb73000900000 0xc3ffffc00f80000f 0x8c3ffffc00f80000

def z1601 : W := mkw 0xf6b17b96f98092a1 0x1f6b17b96f98092a 0x40307fc3f1800389 0xb40307fc3f180038

def z1602 : W := mkw 0xf6b17b96f9001200 0x0f6b17b96f900120 0xc7f07fffff803f89 0xfc7f07fffff803f8

def z1603 : W := mkw 0x9efb77520fedc000 0x79efb77520fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1604 : W := mkw 0x021541e0b0b4e0b0 0x0021541e0b0b4e0b 0x7f3fc3e3f1ffe3ff 0x77f3fc3e3f1ffe3f

def z1605 : W := mkw 0x02fb65400fedc000 0x102fb65400fedc00 0xfbffffc00fffc00f 0x8fbffffc00fffc00

def z1606 : W := mkw 0x00ea04400f694000 0x200ea04400f69400 0xfbff80000fffc00e 0x0fbff80000fffc00

def z1607 : W := mkw 0x12116d44e2a5c4e1 0x112116d44e2a5c4e 0x08007fc07001c071 0x908007fc07001c07

def z1608 : W := mkw 0xfffffbbff4480800 0x8fffffbbff448080 0x02fffffff000000f 0xf02fffffff000000

def z1609 : W := mkw 0x014c04680ffde800 0x7014c04680ffde80 0xffcc003c0ffffc04 0x4ffcc003c0ffffc0

def z1610 : W := mkw 0xbcea3a1e40000000 0x0bcea3a1e4000000 0x02cc7fdc00000005 0x802cc7fdc0000000

def z1611 : W := mkw 0x010004400ffde812 0x7010004400ffde81 0xf90000000fffc000 0x0f90000000fffc00

def z1612 : W := mkw 0xfefffbbff00000b4 0x0fefffbbff00000b 0x02fffffff000007f 0xf02fffffff000007

def z1613 : W := mkw 0x16fb7b16e00016e1 0x016fb7b16e00016e 0x06fffffff0003fff 0xf06fffffff0003ff

def z1614 : W := mkw 0x214c1eac56512c40 0x0214c1eac56512c4 0xafcc7ffc7e71fc75 0xdafcc7ffc7e71fc7

def z1615 : W := mkw 0x16fb7752afedc000 0x716fb7752afedc00 0xfbffffc38fffc00f 0xafbffffc38fffc00

def z1616 : W := mkw 0x0fb3e5530ffffb00 0xf0fb3e5530ffffb0 0xfd3380038fffff8a 0x2fd3380038fffff8

def z1617 : W := mkw 0x214c1aac54400800 0x0214c1aac5440080 0x82cc7ffc7e001c05 0xd82cc7ffc7e001c0

def z1618 : W := mkw 0xfefffbbff4400000 0x0fefffbbff440000 0xa3fffffffe70000f 0xfa3fffffffe70000

def z1619 : W := mkw 0xffefbbbf5d5a3b00 0x8ffefbbbf5d5a3b0 0xb0cfbfdc0e7e1c06 0x8b0cfbfdc0e7e1c0

def z1620 : W := mkw 0x064b17400fedc000 0x7064b17400fedc00 0xfbcfffc00fffc007 0x8fbcfffc00fffc00

def z1621 : W := mkw 0x09ee847b0ffbfff3 0xb09ee847b0ffbfff 0xffff803f8ffffffe 0x6ffff803f8ffffff

def z1622 : W := mkw 0x204c1aac50000000 0x0204c1aac5000000 0x00cc3fdc00000004 0x800cc3fdc0000000

def z1623 : W := mkw 0xfefffbbff91a3300 0x8fefffbbff91a330 0x77fffffff1fe238f 0xf77fffffff1fe238

def z1624 : W := mkw 0x06fb77400fedc000 0x706fb77400fedc00 0xb8cfffc00e7fc007 0x8b8cfffc00e7fc00

def z1625 : W := mkw 0xfffffbbff4502800 0x0fffffbbff450280 0x22fffffff070000f 0xf22fffffff070000

def z1626 : W := mkw 0x30ec3abe50000000 0x030ec3abe5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1627 : W := mkw 0x21000c4c46716c52 0x221000c4c46716c5 0xad00001c0e71fc70 0x0ad00001c0e71fc7

def z1628 : W := mkw 0xfffffbbffd5a3bb4 0x8fffffbbffd5a3bb 0xf7fffffffffe3fff 0xff7fffffffffe3ff

def z1629 : W := mkw 0x214c1eec56716c52 0x2214c1eec56716c5 0x8cc07ffc7e01fc71 0xd8cc07ffc7e01fc7

def z1630 : W := mkw 0x10b468b6f0000000 0x010b468b6f000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1631 : W := mkw 0x010004400f717e52 0x2010004400f717e5 0xed0000000ff1fff0 0x0ed0000000ff1fff

def z1632 : W := mkw 0x07ff732804502800 0x007ff73280450280 0xa7fffffc0e703c0f 0xca7fffffc0e703c0

def z1633 : W := mkw 0x6215dba5f0000000 0x06215dba5f000000 0x023fffe3f000000f 0xf023fffe3f000000

def z1634 : W := mkw 0xef4f93e9147e6914 0x8ef4f93e9147e691 0x300f83c0007e0006 0x0300f83c0007e000

def z1635 : W := mkw 0x24ee3aac50000000 0x024ee3aac5000000 0x02cc7ffc70000005 0xd02cc7ffc7000000

def z1636 : W := mkw 0x0deea03b0d5a3b00 0xd0deea03b0d5a3b0 0xf7ff803f8ffe3f8e 0x6f7ff803f8ffe3f8

def z1637 : W := mkw 0x010004400ffbfff3 0xb010004400ffbfff 0xfd0000000ffffff0 0x0fd0000000ffffff

def z1638 : W := mkw 0xfefffbbff0060104 0x0fefffbbff006010 0x12fffffff00e000f 0xf12fffffff00e000

def z1639 : W := mkw 0xf6117fc4f2a5c4f6 0x2f6117fc4f2a5c4f 0x08007fc07001c071 0x908007fc07001c07

def z1640 : W := mkw 0xf6597b8cf0000000 0x0f6597b8cf000000 0x00c07fdc70000001 0x900c07fdc7000000

def z1641 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x00c07ffff0000001 0xf00c07ffff000000

def z1642 : W := mkw 0xfefffbbff0000000 0x0fefffbbff000000 0x00cfffdc70000007 0x900cfffdc7000000

def z1643 : W := mkw 0xfefffbbff0122100 0x0fefffbbff012210 0x06fffffff000238f 0xf06fffffff000238

def z1644 : W := mkw 0x20ec1abe50000000 0x020ec1abe5000000 0x02fc7ffff000000d 0xf02fc7ffff000000

def z1645 : W := mkw 0xee4f9bad50000000 0x0ee4f9bad5000000 0x000fffc070000007 0x9000fffc07000000

def z1646 : W := mkw 0x0211410000000000 0x0021141000000000 0x733fc3c001fe000f 0x0733fc3c001fe000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z0,z1,z2,z3,z4,z7,z6]),(0,[z8,z0,z1,z3,z9,z4,z6]),(0,[z0,z1,z2,z3,z4,z10,z6]),(0,[z11,z0,z1,z3,z4,z12,z6])],[(1,[z13,z0,z1,z2,z4,z6]),(0,[z0,z14,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z16])],[(0,[z17,z0,z1,z2,z3,z4,z18]),(0,[z19,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z21]),(0,[z22,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z23,z6]),(0,[z24,z0,z1,z2,z3,z4,z25])],[(0,[z26,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z27,z6]),(0,[z28,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z29,z6]),(1,[z30,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z9,z4,z31,z6])],[(1,[z32,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z2,z34,z3,z4]),(0,[z0,z1,z2,z3,z35,z4,z6])],[(0,[z36,z33,z0,z1,z2,z3,z4]),(0,[z37,z38,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z34,z39,z4,z6]),(0,[z0,z1,z2,z3,z40,z4,z6])],[(0,[z37,z0,z1,z2,z3,z4,z25]),(0,[z36,z0,z1,z2,z3,z9,z6])],[],[(0,[z0,z1,z2,z3,z4,z41,z6]),(0,[z42,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z4,z44,z6])],[],[(0,[z30,z28,z0,z1,z2,z3,z4])],[(0,[z33,z0,z1,z2,z45,z3,z4])],[(0,[z0,z1,z2,z3,z4,z46,z6]),(0,[z0,z1,z47,z2,z3,z4,z6]),(0,[z48,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z49,z50,z3,z4,z6]),(0,[z51,z0,z1,z2,z3,z4,z6]),(0,[z0,z52,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z53,z3,z4,z6])],[(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z0,z54,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z55,z4,z6]),(0,[z56,z33,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z57,z6]),(0,[z58,z0,z1,z2,z3,z4,z6])],[(0,[z59,z0,z1,z2,z3,z4,z6]),(0,[z17,z60,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z61,z6]),(0,[z0,z1,z2,z3,z4,z62,z6]),(0,[z0,z1,z2,z3,z63,z4,z6])],[(0,[z1,z2,z49,z3,z4,z64,z6]),(0,[z28,z0,z65,z1,z2,z3,z4]),(0,[z66,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z15,z3,z4,z67]),(0,[z68,z0,z1,z2,z3,z4,z6])],[(0,[z37,z0,z1,z2,z3,z69,z4]),(0,[z24,z0,z1,z2,z3,z4,z70])],[(0,[z0,z1,z71,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z72,z6]),(0,[z0,z1,z2,z73,z3,z4,z6])],[(0,[z0,z1,z2,z45,z3,z4,z20]),(1,[z0,z1,z2,z3,z4,z62]),(1,[z0,z1,z74,z3,z4,z75])],[(0,[z28,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z76,z3,z4,z6])],[(0,[z59,z0,z1,z2,z3,z4,z18]),(0,[z77,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z78,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z79])],[],[(0,[z37,z0,z1,z2,z3,z4,z70]),(0,[z0,z1,z2,z80,z3,z4,z6]),(1,[z81,z1,z2,z3,z4,z6])],[(0,[z82,z0,z2,z3,z4,z31,z6])],[(0,[z33,z0,z1,z2,z3,z4,z64]),(0,[z83,z37,z0,z1,z2,z3,z4])],[(1,[z33,z60,z1,z2,z3,z4]),(0,[z84,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z15,z4,z6])],[(0,[z85,z0,z1,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z86,z4,z6]),(0,[z0,z1,z2,z3,z4,z25,z75])]],
   [[(0,[z8,z87,z0,z1,z2,z4,z6]),(0,[z88,z77,z0,z2,z3,z4,z6]),(0,[z77,z0,z1,z2,z3,z4,z18]),(0,[z89,z0,z1,z2,z3,z90,z4])],[(0,[z13,z0,z1,z2,z3,z4,z6]),(0,[z91,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z4,z16])],[(0,[z0,z1,z92,z2,z3,z4,z6]),(0,[z93,z33,z0,z1,z2,z3,z4]),(0,[z94,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z34,z3,z95,z6])],[(0,[z0,z52,z2,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z20]),(0,[z36,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z97,z4,z6,z75])],[(0,[z0,z1,z98,z2,z3,z4,z6]),(0,[z99,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z100,z4]),(0,[z101,z0,z1,z102,z2,z3,z6]),(1,[z103,z1,z2,z3,z4,z6]),(0,[z0,z52,z1,z2,z3,z4,z104]),(0,[z28,z0,z1,z2,z3,z9,z4])],[(0,[z0,z1,z2,z3,z105,z4,z6]),(0,[z28,z0,z1,z2,z3,z95,z4])],[(0,[z33,z0,z1,z2,z3,z4,z106]),(0,[z0,z1,z2,z3,z107,z39,z6])],[(0,[z0,z1,z2,z3,z4,z108,z6]),(0,[z109,z37,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z110,z3,z4]),(0,[z0,z1,z2,z3,z4,z111,z6]),(1,[z0,z1,z2,z3,z4,z112]),(0,[z0,z1,z2,z3,z113,z4,z6]),(0,[z0,z114,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z115,z6]),(0,[z116,z0,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z3,z4,z6])],[(0,[z59,z0,z1,z2,z3,z4,z118]),(1,[z119,z0,z1,z3,z4,z6]),(0,[z81,z52,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z18,z79]),(1,[z120,z0,z1,z2,z3,z4]),(0,[z0,z121,z1,z2,z3,z4,z6])],[(0,[z101,z1,z2,z122,z3,z4,z6]),(0,[z0,z1,z2,z123,z3,z4,z6]),(0,[z0,z124,z1,z2,z3,z4,z6]),(0,[z36,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z125])],[(0,[z33,z0,z1,z2,z3,z4,z25]),(0,[z0,z1,z2,z3,z126,z4,z6]),(0,[z0,z52,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z127,z6])],[(0,[z0,z128,z1,z2,z3,z4,z6]),(0,[z129,z0,z1,z2,z3,z130,z6]),(0,[z131,z1,z2,z3,z4,z6,z18]),(1,[z1,z2,z3,z4,z132,z6])],[(0,[z17,z0,z71,z2,z3,z4,z6]),(0,[z60,z1,z2,z122,z3,z4,z6]),(0,[z0,z1,z2,z3,z133,z4,z6]),(0,[z56,z0,z1,z2,z15,z3,z4])],[(0,[z134,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z135,z2,z3,z4,z136]),(0,[z137,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z138,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z139,z140]),(0,[z0,z1,z2,z3,z4,z141,z6]),(1,[z0,z1,z2,z3,z4,z142]),(0,[z0,z2,z3,z4,z20,z6,z18]),(0,[z143,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z71,z2,z3,z4,z20]),(0,[z144,z0,z1,z2,z3,z4,z20]),(0,[z145,z0,z1,z2,z3,z4,z6]),(1,[z89,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z132,z6])],[(0,[z37,z0,z1,z102,z2,z3,z4]),(0,[z0,z1,z2,z146,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z147,z6]),(0,[z148,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z149])],[(0,[z0,z1,z2,z15,z3,z4,z20]),(0,[z0,z150,z1,z2,z3,z4,z6]),(0,[z151,z0,z1,z2,z3,z4,z6]),(0,[z152,z0,z1,z2,z3,z4,z6])],[(1,[z153,z1,z154,z3,z4,z6]),(0,[z0,z1,z2,z122,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z155]),(0,[z156,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z157,z4,z6]),(0,[z56,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z158,z6])],[(0,[z159,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z160,z3,z4]),(0,[z161,z1,z135,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z162,z6])],[(0,[z0,z1,z2,z163,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z164,z20])],[(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z33,z0,z1,z2,z3,z69,z4]),(0,[z0,z165,z2,z110,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z104,z6])],[(0,[z0,z1,z2,z3,z4,z166,z6]),(0,[z0,z167,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z122,z3,z4,z168]),(0,[z169,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z170])],[(0,[z28,z17,z0,z1,z2,z3,z4]),(1,[z0,z1,z171,z3,z4,z6]),(0,[z172,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z6])],[(0,[z37,z93,z0,z1,z2,z3,z4]),(0,[z173,z0,z1,z2,z3,z4,z6])],[(0,[z87,z153,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z4,z31]),(0,[z0,z1,z2,z3,z174,z4,z6]),(0,[z0,z1,z2,z3,z95,z4,z175])],[(0,[z0,z1,z176,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z177,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z149]),(0,[z0,z1,z178,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z139,z6]),(0,[z37,z28,z0,z1,z2,z3,z4]),(0,[z179,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z118]),(0,[z0,z1,z2,z3,z4,z6,z180]),(0,[z0,z1,z2,z15,z3,z100,z4]),(0,[z37,z0,z1,z138,z2,z3,z4]),(0,[z0,z1,z2,z15,z3,z9,z4])]],
   [[(0,[z0,z1,z181,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z95,z4])],[(0,[z0,z1,z2,z3,z4,z182,z6]),(1,[z0,z1,z2,z15,z4,z16])],[(0,[z0,z183,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z168,z6]),(0,[z0,z1,z2,z3,z4,z184,z6]),(0,[z0,z1,z2,z3,z4,z185,z6]),(0,[z0,z1,z186,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z187])],[(0,[z59,z0,z71,z2,z3,z4,z6]),(0,[z188,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z189,z6]),(0,[z0,z1,z2,z34,z3,z12,z6])],[(0,[z0,z1,z2,z3,z4,z190,z6]),(0,[z0,z191,z1,z2,z15,z3,z4]),(0,[z192,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z193,z4,z6]),(0,[z0,z1,z2,z110,z15,z3,z4]),(0,[z194,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z122,z3,z4,z195]),(0,[z196,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z197,z2,z3,z4,z6])],[(0,[z0,z198,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z199,z4,z20]),(0,[z0,z1,z2,z200,z3,z4,z6])],[(0,[z17,z1,z2,z3,z130,z4,z6]),(1,[z101,z1,z2,z3,z140,z6]),(0,[z129,z0,z1,z2,z3,z140,z6]),(0,[z0,z201,z1,z110,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z182,z18]),(0,[z0,z1,z2,z3,z4,z175,z6])],[],[],[(0,[z24,z37,z0,z1,z2,z3,z4]),(0,[z38,z0,z167,z2,z3,z4,z6]),(0,[z0,z202,z1,z2,z3,z4,z6])],[(0,[z203,z0,z1,z2,z3,z4,z6]),(0,[z24,z0,z1,z2,z3,z4,z20])],[(0,[z204,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z205,z6]),(0,[z37,z0,z65,z1,z2,z3,z4]),(0,[z0,z1,z2,z15,z3,z4,z149])],[(0,[z206,z0,z1,z2,z3,z4,z6]),(0,[z101,z33,z0,z1,z2,z3,z4]),(0,[z207,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z208]),(0,[z0,z1,z2,z3,z4,z209,z6]),(0,[z56,z0,z1,z2,z3,z69,z4])],[(0,[z0,z1,z2,z3,z4,z210,z6]),(1,[z0,z1,z2,z3,z4,z211]),(1,[z131,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z31,z18]),(0,[z93,z0,z1,z2,z34,z4,z6]),(0,[z0,z212,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z213,z3,z4,z6]),(1,[z214,z1,z2,z3,z4,z6])],[(0,[z1,z2,z122,z3,z130,z4,z6]),(0,[z37,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z215,z6])],[(0,[z37,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z216,z6]),(0,[z28,z0,z150,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z217,z6])],[(0,[z101,z17,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z218,z6]),(0,[z219,z0,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z102,z2,z3,z4])],[(0,[z28,z153,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z220]),(0,[z221,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z222]),(0,[z0,z214,z1,z2,z3,z4,z6])],[(0,[z0,z65,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z34,z3,z4,z20])],[(0,[z223,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z224,z6]),(0,[z0,z1,z2,z95,z4,z12,z6]),(0,[z225,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z226,z49,z3,z4]),(0,[z0,z1,z2,z227,z3,z4,z6]),(0,[z228,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z229,z3,z4,z6]),(0,[z33,z0,z1,z2,z15,z3,z4]),(0,[z0,z201,z1,z2,z3,z4,z20])],[(0,[z230,z1,z2,z49,z3,z4,z6]),(0,[z231,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z232]),(1,[z233,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z234]),(1,[z1,z2,z3,z4,z235,z6])],[(0,[z0,z1,z2,z3,z4,z6,z236]),(0,[z38,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z102,z3,z9,z4,z6])],[(0,[z169,z17,z0,z1,z2,z3,z4])],[(0,[z88,z33,z0,z1,z2,z3,z4])],[(0,[z59,z33,z1,z2,z3,z4,z6]),(0,[z87,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z3,z100,z4]),(0,[z37,z0,z1,z2,z3,z4,z237]),(0,[z37,z0,z1,z2,z3,z9,z4])],[(0,[z33,z0,z1,z2,z238,z3,z4]),(0,[z37,z0,z1,z2,z3,z95,z4]),(0,[z239,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z235,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z240,z6]),(0,[z0,z1,z241,z2,z3,z4,z6]),(0,[z28,z0,z1,z165,z2,z3,z4])],[],[(0,[z0,z242,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z243]),(0,[z37,z1,z2,z3,z4,z64,z6]),(0,[z38,z0,z1,z2,z3,z4,z18]),(1,[z0,z1,z135,z2,z15,z4])],[(0,[z244,z0,z1,z2,z3,z4,z6]),(1,[z93,z0,z1,z2,z12,z6])],[(0,[z0,z1,z2,z245,z3,z4,z6])],[(0,[z0,z1,z2,z246,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z18,z220])],[(0,[z247,z0,z1,z2,z3,z4,z6]),(0,[z0,z65,z2,z45,z3,z4,z6]),(1,[z248,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z149,z6])],[(0,[z0,z1,z249,z2,z3,z4,z6]),(1,[z0,z1,z2,z250,z4,z6]),(1,[z0,z1,z2,z3,z4,z175]),(0,[z251,z0,z1,z2,z3,z4,z6]),(0,[z252,z0,z1,z2,z3,z4,z6])],[(0,[z36,z101,z0,z1,z2,z3,z6]),(0,[z0,z1,z135,z2,z15,z3,z4]),(0,[z93,z0,z1,z2,z3,z95,z6])],[(0,[z37,z0,z1,z253,z2,z3,z4])],[(0,[z87,z101,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z254,z3,z4,z6]),(1,[z148,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z3,z4,z255,z6]),(0,[z0,z1,z2,z3,z256,z4,z6])],[(0,[z37,z0,z1,z2,z3,z4,z149]),(0,[z0,z1,z2,z3,z257,z4,z6]),(0,[z233,z0,z1,z2,z3,z4,z20])],[(0,[z258,z0,z1,z2,z3,z4,z6]),(0,[z87,z144,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z45,z4,z12,z6]),(0,[z0,z1,z2,z3,z4,z149,z18])],[(0,[z0,z1,z2,z3,z4,z259,z6]),(1,[z0,z1,z2,z3,z4,z260]),(0,[z8,z33,z0,z1,z2,z3,z4]),(0,[z119,z0,z1,z3,z39,z4,z6]),(1,[z228,z0,z1,z2,z3,z4]),(0,[z261,z0,z1,z2,z3,z4,z6])],[(0,[z33,z0,z65,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z262,z6])]],
   [[(0,[z0,z201,z1,z50,z3,z4,z6]),(1,[z1,z263,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z75])],[(0,[z0,z1,z2,z3,z9,z4,z6])],[(1,[z264,z0,z1,z2,z3,z4]),(0,[z37,z88,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z18]),(0,[z0,z1,z2,z34,z95,z4,z6])],[(0,[z153,z0,z1,z49,z3,z4,z6]),(0,[z265,z0,z1,z2,z3,z4,z12]),(0,[z0,z1,z266,z2,z3,z4,z6])],[(0,[z37,z17,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z2,z3,z4,z20]),(0,[z8,z77,z0,z1,z3,z4,z6]),(0,[z88,z0,z165,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z267,z4,z6])],[(0,[z33,z0,z1,z2,z268,z3,z4]),(0,[z0,z1,z263,z2,z3,z4,z6])],[(0,[z37,z0,z1,z2,z3,z4,z67]),(0,[z0,z1,z2,z3,z78,z4,z6]),(0,[z0,z1,z269,z2,z3,z4,z6]),(0,[z0,z1,z135,z2,z4,z44,z6])],[(0,[z0,z1,z2,z3,z4,z270,z6])],[(0,[z153,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z135,z2,z39,z4,z6]),(0,[z0,z1,z2,z3,z9,z4,z18]),(1,[z0,z1,z2,z3,z4,z136]),(0,[z82,z0,z1,z2,z3,z4,z6])],[(0,[z77,z0,z2,z110,z3,z4,z6]),(0,[z88,z0,z1,z2,z15,z3,z4])],[(0,[z87,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z39,z4,z12,z6]),(0,[z0,z271,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z272,z3,z4,z6]),(0,[z273,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z39,z4,z20]),(0,[z93,z88,z0,z1,z2,z3,z6])],[(0,[z0,z1,z274,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z130,z4,z260]),(0,[z0,z1,z253,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z275,z6])],[(0,[z17,z1,z2,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z195])],[(0,[z0,z1,z2,z3,z100,z4,z20]),(0,[z276,z0,z1,z2,z3,z4,z6])],[(0,[z153,z0,z1,z2,z3,z4,z18]),(1,[z1,z2,z3,z4,z182,z6])]],
   [[(0,[z33,z0,z1,z2,z3,z100,z4]),(0,[z33,z0,z1,z2,z3,z9,z4]),(0,[z33,z0,z1,z2,z3,z4,z70]),(0,[z88,z28,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z135,z2,z3,z4])],[(0,[z87,z28,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z277]),(0,[z278,z0,z1,z2,z3,z4,z6]),(0,[z0,z201,z1,z2,z3,z4,z29]),(0,[z0,z1,z135,z2,z45,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z20]),(0,[z93,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z279,z6])],[(0,[z0,z1,z2,z171,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z18,z18]),(0,[z273,z0,z1,z2,z3,z4,z18]),(0,[z32,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z69,z4,z25])],[(0,[z0,z1,z280,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z281,z4,z6]),(0,[z28,z101,z0,z1,z2,z3,z4])],[(0,[z161,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z282,z2,z3,z4,z6])],[(0,[z28,z144,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z2,z3,z4,z16]),(1,[z1,z2,z3,z4,z182,z18]),(0,[z0,z1,z2,z3,z4,z283,z6])],[(0,[z284,z33,z0,z1,z2,z3,z4]),(0,[z37,z77,z0,z1,z2,z3,z4]),(0,[z0,z1,z74,z2,z3,z4,z75])],[(0,[z93,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z135,z2,z15,z4,z6]),(0,[z93,z0,z1,z2,z3,z12,z6])],[(0,[z56,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z285,z3,z4,z6]),(0,[z8,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z135,z2,z90,z4,z6]),(0,[z0,z1,z2,z3,z4,z286,z6])],[(0,[z88,z287,z0,z2,z3,z4,z6]),(0,[z56,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z31,z6])],[(0,[z33,z0,z1,z2,z110,z3,z4])],[(0,[z87,z0,z1,z2,z100,z4,z6]),(0,[z0,z1,z2,z3,z4,z288,z6]),(0,[z0,z1,z2,z3,z90,z4,z20])],[(0,[z33,z0,z1,z2,z3,z4,z149]),(0,[z0,z289,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z290,z6])],[(0,[z37,z153,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z291])]],
   [[(0,[z0,z1,z2,z160,z3,z4,z6]),(1,[z1,z2,z3,z4,z216,z6])],[(0,[z292,z0,z1,z2,z3,z4,z6]),(0,[z0,z293,z1,z2,z3,z4,z6]),(0,[z8,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z294,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z295,z6]),(0,[z0,z65,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z296,z6])],[(1,[z0,z201,z165,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z297,z6]),(1,[z0,z1,z2,z3,z298,z4]),(0,[z0,z1,z2,z299,z3,z4,z6])],[(0,[z0,z1,z2,z3,z69,z4,z70])],[(0,[z0,z1,z2,z300,z3,z4,z6])],[(0,[z0,z1,z2,z301,z3,z4,z6]),(1,[z33,z0,z1,z2,z3,z4]),(0,[z0,z167,z1,z2,z3,z4,z20])],[(0,[z302,z0,z1,z2,z3,z4,z6]),(0,[z303,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z304,z4])],[(0,[z305,z0,z1,z2,z3,z4,z6]),(0,[z306,z0,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z4,z67]),(0,[z8,z0,z1,z2,z4,z44,z6]),(0,[z36,z0,z1,z50,z3,z4,z6]),(0,[z248,z0,z1,z2,z3,z4,z6])],[(0,[z230,z153,z1,z2,z3,z4,z6])],[(0,[z37,z0,z1,z165,z2,z3,z4]),(0,[z8,z0,z1,z2,z39,z4,z6])],[(0,[z28,z0,z1,z2,z3,z3,z4])],[(0,[z93,z0,z1,z2,z3,z4,z20]),(0,[z28,z0,z1,z266,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z307,z6]),(0,[z0,z1,z2,z3,z4,z308,z6]),(0,[z0,z1,z2,z15,z3,z309,z4])],[(0,[z0,z1,z2,z310,z3,z4,z6]),(0,[z311,z0,z1,z2,z3,z4,z6])],[(0,[z305,z0,z1,z2,z3,z4,z18]),(1,[z0,z2,z3,z4,z312,z6]),(0,[z0,z1,z2,z3,z4,z313,z6]),(0,[z0,z1,z2,z15,z4,z6,z16]),(0,[z0,z1,z2,z3,z314,z4,z6])]],
   [[(0,[z0,z1,z315,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z64]),(0,[z287,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z316,z4,z6])],[(0,[z317,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z318,z39,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z164])],[(1,[z87,z1,z2,z100,z4,z6]),(0,[z129,z0,z1,z2,z3,z4,z6]),(0,[z319,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z320,z3,z4,z6]),(0,[z169,z0,z1,z2,z3,z4,z18])],[(0,[z0,z1,z2,z110,z3,z4,z20]),(0,[z8,z0,z1,z2,z45,z4,z6])],[(0,[z321,z0,z1,z2,z3,z4,z6]),(0,[z88,z0,z1,z2,z3,z4,z322]),(1,[z88,z0,z2,z3,z164,z6])],[(0,[z0,z1,z2,z3,z323,z4,z6]),(0,[z56,z0,z1,z2,z3,z4,z149])],[(0,[z324,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z325,z6]),(0,[z36,z326,z1,z2,z3,z4,z6]),(0,[z311,z1,z2,z3,z4,z6,z25])],[(1,[z59,z33,z1,z2,z3,z4]),(0,[z327,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z328,z4,z6]),(0,[z0,z1,z2,z3,z4,z329,z6]),(0,[z287,z0,z1,z2,z3,z4,z18]),(0,[z330,z0,z1,z2,z3,z4,z6]),(0,[z28,z331,z0,z1,z2,z3,z4])],[],[(0,[z332,z0,z1,z2,z3,z4,z6]),(0,[z129,z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z6,z333])],[],[(0,[z77,z17,z0,z2,z3,z4,z6]),(0,[z0,z1,z334,z2,z3,z4,z6]),(0,[z335,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z1,z2,z3,z4,z18]),(0,[z8,z0,z1,z2,z15,z4,z6])],[(0,[z336,z33,z0,z1,z2,z3,z4]),(0,[z8,z0,z1,z2,z90,z4,z6]),(0,[z337,z0,z1,z2,z3,z4,z6])],[(0,[z338,z0,z1,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z15,z3,z4])],[(0,[z28,z0,z1,z2,z3,z4,z140])],[(0,[z339,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z207,z0,z1,z2,z3,z4,z6]),(0,[z340,z0,z1,z2,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z341]),(0,[z0,z1,z2,z342,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z343,z6])],[(1,[z0,z2,z3,z4,z20,z18]),(1,[z0,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z344,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z345,z6]),(0,[z0,z1,z2,z3,z4,z6,z346])],[(0,[z0,z1,z2,z3,z4,z237,z6]),(0,[z56,z347,z1,z2,z3,z4,z6])],[(0,[z348,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z349])],[(0,[z0,z1,z2,z3,z350,z4,z6]),(0,[z0,z1,z2,z15,z3,z3,z4]),(0,[z0,z1,z2,z3,z4,z351,z6]),(0,[z0,z1,z2,z3,z69,z6,z25])],[],[(0,[z28,z287,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z352,z4,z6]),(0,[z120,z0,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z353,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z354,z6]),(0,[z0,z1,z355,z2,z15,z3,z4]),(1,[z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z356,z6]),(0,[z144,z0,z1,z357,z3,z4,z6]),(0,[z144,z0,z1,z135,z2,z4,z6]),(0,[z37,z0,z1,z135,z2,z3,z4]),(0,[z0,z1,z2,z3,z358,z4,z6])],[(0,[z230,z33,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z122,z3,z4]),(0,[z359,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z45,z3,z4,z6]),(0,[z0,z1,z360,z2,z3,z4,z20]),(0,[z0,z1,z2,z361,z3,z4,z6])],[(0,[z0,z1,z2,z3,z362,z4,z6]),(0,[z0,z1,z2,z3,z363,z4,z6]),(0,[z33,z0,z1,z165,z2,z3,z4]),(0,[z0,z2,z45,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z4,z44,z20]),(1,[z8,z0,z1,z2,z15,z4]),(0,[z0,z364,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z6])],[(0,[z37,z101,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z365,z3,z4,z6]),(0,[z0,z1,z2,z366,z45,z3,z4]),(0,[z0,z1,z2,z3,z4,z367,z6])],[(0,[z0,z201,z1,z2,z368,z4,z6]),(0,[z0,z1,z2,z369,z3,z4,z6]),(0,[z0,z1,z2,z34,z3,z4,z18])],[(0,[z0,z1,z2,z3,z370,z4,z6])]],
   [[(1,[z317,z0,z1,z2,z3,z4]),(0,[z371,z0,z1,z2,z3,z4,z6]),(0,[z37,z144,z0,z1,z2,z3,z4]),(0,[z0,z372,z1,z2,z3,z4,z6])],[(0,[z8,z0,z1,z3,z90,z4,z6])],[(0,[z83,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z67,z18]),(0,[z0,z1,z2,z45,z3,z4,z18]),(0,[z28,z0,z1,z373,z2,z3,z4])],[(0,[z28,z0,z1,z2,z3,z4,z18])],[(0,[z153,z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z374]),(0,[z33,z0,z1,z2,z3,z95,z4])],[(0,[z0,z1,z2,z3,z375,z4,z6]),(1,[z144,z1,z2,z122,z4,z6]),(0,[z0,z1,z2,z3,z4,z376,z6]),(0,[z0,z167,z2,z3,z4,z6,z18]),(0,[z0,z1,z2,z366,z15,z3,z4])],[(1,[z33,z1,z2,z49,z3,z4]),(1,[z0,z1,z2,z3,z4,z104]),(0,[z0,z1,z135,z2,z3,z4,z20])],[(0,[z230,z101,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z377,z49,z4,z6]),(0,[z1,z2,z3,z130,z4,z64,z6]),(0,[z0,z1,z2,z3,z4,z70,z6])],[(0,[z0,z1,z2,z3,z4,z378,z6]),(0,[z101,z0,z1,z2,z3,z4,z20]),(0,[z379,z33,z0,z1,z2,z3,z4])],[(0,[z317,z0,z1,z71,z2,z3,z4]),(0,[z0,z1,z2,z15,z3,z4,z140]),(0,[z28,z0,z1,z2,z3,z4,z164])],[(0,[z28,z0,z1,z2,z3,z130,z4]),(0,[z0,z1,z102,z2,z3,z9,z6])],[(0,[z101,z1,z71,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z380,z4,z6]),(0,[z381,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z112,z6]),(0,[z382,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z50,z3,z4,z20]),(0,[z0,z1,z2,z3,z69,z4,z20])],[(0,[z109,z0,z1,z2,z3,z4,z6])],[(0,[z0,z60,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z383,z6])],[(1,[z0,z1,z2,z268,z3,z4]),(0,[z0,z1,z2,z3,z4,z70,z18])],[(0,[z0,z52,z1,z2,z3,z4,z6]),(1,[z8,z0,z1,z90,z4,z6])]],
   [[(0,[z59,z1,z2,z122,z3,z4,z6]),(0,[z0,z1,z2,z3,z384,z4,z6]),(0,[z81,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z385,z20])],[(1,[z244,z0,z2,z3,z4,z6])],[],[(0,[z386,z28,z0,z1,z2,z3,z4])],[(0,[z0,z387,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z313]),(0,[z331,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z71,z2,z3,z4,z6]),(0,[z144,z0,z1,z2,z3,z4,z6]),(0,[z0,z52,z1,z2,z3,z96,z6])],[(0,[z0,z1,z2,z15,z122,z3,z4]),(0,[z0,z52,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z388,z4,z6]),(0,[z0,z1,z2,z3,z70,z6,z25])],[(0,[z230,z0,z1,z2,z15,z3,z4]),(1,[z0,z1,z2,z3,z4,z389]),(0,[z88,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z15,z3,z4,z6])],[(0,[z87,z0,z1,z2,z3,z4,z20]),(0,[z101,z1,z2,z3,z4,z64,z6]),(0,[z32,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z50,z3,z9,z4,z6]),(0,[z0,z1,z2,z4,z44,z6,z16])],[(0,[z390,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z391,z6]),(0,[z0,z392,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z393,z6]),(0,[z0,z1,z2,z3,z4,z164,z6]),(0,[z0,z1,z2,z394,z3,z4,z6]),(0,[z28,z0,z1,z2,z50,z3,z4])],[(0,[z395,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z146,z3,z4])],[(0,[z0,z1,z71,z2,z3,z4,z18]),(0,[z396,z0,z1,z2,z3,z4,z6]),(0,[z144,z0,z1,z2,z3,z4,z18]),(0,[z397,z33,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z135,z2,z3,z4]),(0,[z0,z1,z2,z3,z398,z4,z6])],[(1,[z0,z1,z2,z3,z4,z322]),(0,[z0,z1,z135,z50,z3,z4,z6]),(0,[z399,z0,z1,z2,z15,z3,z4])],[(0,[z169,z0,z1,z2,z3,z4,z6]),(0,[z17,z33,z0,z1,z2,z3,z4]),(0,[z230,z28,z0,z1,z2,z3,z4]),(0,[z400,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z165,z2,z15,z3,z4]),(0,[z0,z1,z2,z15,z3,z4,z18]),(1,[z0,z1,z3,z4,z401,z6]),(0,[z0,z1,z2,z402,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z388,z4]),(0,[z0,z1,z2,z3,z4,z403,z6])],[(0,[z153,z1,z2,z3,z4,z140,z6]),(0,[z0,z1,z404,z2,z3,z4,z6])]],
   [[(1,[z265,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z405,z3,z4,z6]),(1,[z0,z1,z2,z3,z133,z4]),(0,[z0,z1,z2,z3,z406,z4,z6]),(0,[z0,z1,z2,z3,z4,z164,z18]),(0,[z0,z1,z2,z394,z3,z4,z18]),(0,[z407,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z408,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z409,z6])],[(0,[z410,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z154,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z64,z6]),(0,[z0,z1,z135,z2,z95,z4,z6])],[(0,[z153,z1,z154,z2,z3,z4,z6]),(0,[z33,z0,z1,z411,z2,z3,z4]),(1,[z0,z1,z2,z3,z107,z6])],[(0,[z28,z0,z1,z71,z2,z3,z4]),(0,[z0,z1,z412,z2,z3,z4,z6]),(0,[z413,z0,z1,z2,z3,z4,z6])],[(0,[z87,z1,z2,z3,z100,z4,z6]),(0,[z0,z1,z2,z3,z4,z414,z6]),(0,[z0,z1,z2,z15,z3,z130,z4]),(0,[z0,z1,z2,z3,z95,z4,z20])],[(0,[z0,z1,z2,z3,z4,z6,z415]),(0,[z416,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z43,z0,z2,z3,z4,z12,z6])],[(0,[z0,z60,z1,z2,z3,z4,z20]),(0,[z37,z0,z1,z2,z3,z4,z140]),(0,[z8,z0,z1,z2,z3,z4,z20])],[(0,[z0,z1,z2,z245,z49,z3,z6]),(0,[z0,z1,z2,z3,z4,z64,z18])],[(0,[z0,z1,z2,z3,z417,z4,z6]),(0,[z8,z0,z1,z135,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z418,z6])],[(0,[z0,z1,z2,z3,z199,z4,z6])],[(0,[z419,z0,z1,z2,z3,z4,z6])],[],[(0,[z129,z1,z2,z3,z130,z4,z6])],[(0,[z0,z1,z2,z3,z4,z420,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z421,z6]),(0,[z24,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z20,z25])],[(0,[z258,z0,z1,z2,z49,z3,z6]),(0,[z37,z287,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z422,z4,z6]),(0,[z8,z93,z0,z1,z2,z4,z6]),(0,[z93,z0,z1,z2,z4,z12,z6])],[(0,[z0,z1,z2,z423,z3,z4,z6]),(0,[z0,z1,z2,z3,z424,z4,z6]),(0,[z153,z1,z2,z122,z3,z4,z6]),(0,[z1,z2,z3,z4,z64,z6,z67]),(0,[z0,z425,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z426,z6]),(0,[z28,z0,z1,z74,z2,z3,z4])],[(0,[z59,z33,z0,z1,z2,z3,z4]),(1,[z395,z0,z1,z2,z3,z4])],[(0,[z17,z0,z165,z2,z3,z4,z6]),(0,[z144,z0,z1,z2,z122,z4,z6]),(0,[z37,z0,z1,z2,z122,z3,z4]),(0,[z0,z1,z2,z15,z50,z3,z4]),(0,[z427,z0,z1,z2,z3,z4,z6])],[(0,[z101,z0,z1,z2,z3,z130,z6]),(0,[z37,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z428,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z420,z18]),(0,[z0,z1,z2,z429,z3,z4,z6]),(0,[z0,z1,z74,z3,z4,z6,z75]),(1,[z347,z1,z2,z3,z4,z6])],[(0,[z24,z0,z1,z2,z3,z4,z18])],[],[(0,[z0,z1,z2,z3,z4,z430,z6]),(0,[z144,z0,z1,z2,z3,z4,z291]),(0,[z28,z0,z1,z2,z3,z4,z44])],[(0,[z59,z17,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z431,z6]),(0,[z0,z1,z2,z3,z4,z426,z18]),(0,[z0,z1,z2,z3,z432,z4,z6]),(0,[z0,z1,z2,z34,z3,z4,z6])],[(0,[z433,z0,z1,z2,z3,z4,z6]),(0,[z77,z33,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z434,z6]),(0,[z435,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z436,z4,z6])],[(1,[z0,z1,z2,z3,z4,z437])],[(1,[z0,z1,z138,z2,z3,z4]),(0,[z37,z0,z1,z2,z3,z4,z18]),(0,[z0,z201,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z75])],[(0,[z0,z1,z438,z2,z3,z4,z6]),(1,[z372,z1,z2,z3,z4,z6]),(1,[z11,z0,z1,z3,z4,z6])],[(0,[z17,z153,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z245,z3,z6])]],
   [[(0,[z56,z0,z1,z74,z3,z4,z6])],[],[],[(0,[z37,z0,z1,z2,z3,z4,z164]),(0,[z28,z0,z1,z2,z3,z96,z4]),(0,[z0,z191,z1,z2,z3,z4,z6])],[(0,[z37,z0,z1,z2,z3,z130,z4]),(0,[z0,z201,z1,z2,z3,z4,z18]),(0,[z8,z0,z1,z2,z95,z4,z6])],[],[(0,[z0,z1,z2,z3,z439,z4,z6]),(0,[z0,z1,z2,z3,z440,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z211])],[(1,[z0,z1,z441,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z442,z6])],[(0,[z13,z0,z1,z2,z49,z4,z6]),(0,[z119,z0,z1,z2,z3,z4,z6]),(0,[z335,z0,z1,z2,z3,z39,z6]),(1,[z0,z1,z2,z366,z3,z4]),(0,[z30,z0,z1,z2,z3,z4,z6])],[(0,[z8,z0,z1,z154,z3,z4,z6]),(0,[z443,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z16])],[(0,[z302,z87,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z444,z6])],[(0,[z59,z0,z165,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z445,z6])],[(0,[z0,z1,z446,z2,z3,z4,z6]),(0,[z0,z1,z3,z447,z39,z4,z6]),(0,[z0,z1,z2,z448,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z449,z6])],[(0,[z0,z1,z450,z2,z3,z4,z6])],[(0,[z1,z2,z49,z3,z4,z140,z6]),(0,[z0,z65,z1,z2,z3,z4,z142]),(0,[z0,z1,z451,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z452,z4,z6]),(1,[z37,z0,z1,z2,z3,z4]),(0,[z30,z0,z1,z2,z3,z4,z18]),(0,[z225,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z0,z1,z2,z3,z4,z20]),(0,[z233,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z453]),(0,[z60,z1,z71,z2,z3,z4,z6]),(0,[z454,z28,z0,z1,z2,z3,z4])],[(0,[z1,z154,z2,z3,z130,z4,z6]),(0,[z101,z0,z1,z2,z3,z140,z6]),(0,[z248,z0,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z3,z4,z455,z6])],[(0,[z148,z0,z1,z2,z3,z4,z31])],[(0,[z37,z0,z1,z2,z50,z3,z4]),(1,[z196,z1,z2,z3,z4,z6]),(0,[z77,z0,z1,z165,z3,z4,z6]),(0,[z0,z1,z74,z2,z3,z69,z4]),(0,[z0,z1,z2,z15,z3,z4,z44])],[],[(1,[z0,z1,z2,z97,z4,z6])],[(0,[z33,z0,z1,z2,z122,z3,z4]),(0,[z77,z0,z1,z2,z15,z3,z4]),(0,[z28,z0,z1,z2,z3,z4,z456])],[(0,[z33,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z457,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z235,z31,z6])],[(0,[z458,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z459,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z20,z460])],[(0,[z0,z1,z2,z3,z4,z20,z67]),(0,[z287,z0,z2,z3,z39,z4,z6])],[(0,[z37,z0,z1,z154,z2,z3,z4])],[(0,[z28,z0,z60,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z44,z6])],[(0,[z37,z0,z1,z71,z2,z3,z4]),(0,[z60,z1,z2,z3,z4,z64,z6]),(1,[z129,z1,z2,z3,z130,z6]),(0,[z0,z1,z2,z3,z130,z4,z20]),(0,[z77,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z15,z3,z96,z4])],[(0,[z33,z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z39,z4,z6]),(0,[z1,z2,z3,z4,z182,z6,z18]),(0,[z0,z1,z2,z3,z4,z12,z20]),(0,[z461,z28,z0,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z462,z4,z6]),(0,[z0,z1,z2,z3,z4,z463,z6]),(1,[z464,z1,z2,z3,z4,z6])],[(0,[z464,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z154,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z100,z4,z6])],[(0,[z129,z1,z2,z49,z3,z4,z6]),(1,[z0,z1,z2,z226,z3,z4]),(0,[z0,z1,z465,z2,z3,z4,z6]),(0,[z0,z1,z2,z366,z3,z4,z20]),(0,[z0,z1,z2,z3,z466,z4,z6])],[(0,[z0,z1,z2,z3,z4,z44,z18])],[(0,[z0,z1,z2,z3,z4,z467,z6]),(0,[z0,z468,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z260]),(0,[z33,z0,z1,z2,z3,z4,z164]),(0,[z0,z1,z2,z3,z469,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z470,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z471,z6]),(0,[z33,z0,z1,z2,z3,z130,z4]),(0,[z0,z1,z2,z3,z39,z4,z18]),(0,[z0,z1,z2,z3,z4,z472,z6]),(0,[z0,z1,z2,z3,z4,z401,z6])],[(0,[z0,z1,z2,z3,z4,z473,z6]),(0,[z0,z1,z102,z2,z15,z3,z4]),(0,[z24,z0,z1,z74,z2,z3,z4]),(0,[z28,z0,z121,z1,z2,z3,z4])],[(0,[z474,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z475,z3,z4,z6]),(0,[z0,z476,z1,z2,z3,z4,z6]),(0,[z477,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z478,z6])],[(0,[z0,z1,z2,z3,z100,z4,z18]),(0,[z0,z1,z479,z2,z3,z4,z6])],[(0,[z0,z2,z405,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z142]),(0,[z0,z1,z2,z3,z480,z4,z6])],[(0,[z0,z165,z2,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z481,z4,z6]),(0,[z0,z1,z2,z3,z4,z482,z6])],[(0,[z483,z0,z1,z2,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z18])],[(0,[z484,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z485]),(0,[z37,z0,z1,z74,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z486,z6])],[(0,[z33,z60,z1,z2,z3,z4,z6]),(0,[z0,z487,z1,z2,z3,z4,z6]),(0,[z0,z1,z135,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z488,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z136]),(0,[z56,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z313,z12])]],
   [[(0,[z489,z0,z1,z2,z3,z4,z6]),(0,[z206,z33,z0,z1,z2,z3,z4]),(0,[z0,z490,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z491,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z492,z6])],[(0,[z0,z1,z2,z493,z3,z4,z6]),(0,[z0,z1,z2,z3,z480,z4,z18]),(0,[z0,z1,z2,z3,z90,z4,z6])],[(0,[z0,z1,z2,z3,z4,z494,z6]),(0,[z28,z129,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z368,z4,z6]),(1,[z0,z52,z2,z3,z96,z6]),(0,[z0,z1,z2,z3,z4,z495,z6]),(0,[z496,z0,z1,z2,z3,z4,z6])],[(0,[z37,z0,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z497,z3,z4,z6])],[(0,[z0,z1,z2,z498,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z499]),(0,[z0,z1,z2,z3,z4,z6,z500]),(0,[z0,z501,z1,z2,z3,z4,z6])],[(0,[z230,z0,z1,z2,z3,z4,z20]),(1,[z258,z0,z1,z2,z3,z6]),(1,[z38,z0,z2,z3,z4,z20]),(1,[z326,z1,z2,z3,z4,z6])],[(0,[z33,z0,z1,z2,z50,z3,z4]),(1,[z0,z65,z2,z45,z4,z6]),(0,[z88,z0,z52,z2,z3,z4,z6]),(0,[z56,z0,z1,z2,z3,z4,z18]),(0,[z28,z0,z1,z2,z3,z90,z4]),(0,[z36,z0,z1,z2,z3,z31,z6]),(0,[z0,z1,z74,z2,z15,z3,z4])],[(0,[z0,z1,z2,z97,z3,z4,z6]),(0,[z0,z1,z2,z3,z502,z4,z6])],[(0,[z0,z1,z2,z49,z15,z3,z4]),(1,[z0,z1,z2,z3,z4,z29]),(0,[z0,z65,z1,z2,z3,z4,z232]),(0,[z0,z1,z2,z3,z90,z4,z18])],[(1,[z302,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z140,z20]),(0,[z0,z1,z2,z3,z4,z503,z6])],[(1,[z0,z1,z2,z3,z4,z155]),(0,[z504,z0,z1,z2,z3,z4,z6]),(0,[z103,z1,z2,z3,z39,z4,z6]),(0,[z0,z167,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z20]),(1,[z0,z1,z2,z3,z4,z127])],[(0,[z505,z0,z1,z2,z3,z4,z6]),(1,[z37,z1,z2,z3,z4,z64]),(0,[z0,z1,z2,z3,z4,z6,z506]),(0,[z0,z201,z1,z2,z3,z4,z333]),(0,[z0,z1,z2,z3,z4,z232,z6])],[(1,[z0,z1,z411,z2,z3,z4]),(0,[z33,z0,z1,z2,z3,z55,z4]),(0,[z0,z1,z165,z2,z3,z4,z20])],[(0,[z507,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z508,z4,z6]),(0,[z0,z1,z357,z2,z3,z4,z6]),(1,[z33,z1,z2,z3,z4,z67]),(0,[z38,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z3,z96,z4]),(0,[z0,z2,z3,z96,z4,z164,z6]),(0,[z0,z1,z2,z3,z4,z509,z6])],[(0,[z33,z0,z1,z154,z2,z3,z4]),(0,[z0,z510,z1,z2,z3,z4,z6]),(0,[z88,z0,z1,z2,z3,z96,z6])],[(1,[z0,z1,z2,z3,z4,z341])]],
   [[(0,[z33,z0,z1,z71,z2,z3,z4]),(0,[z0,z1,z511,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z512,z4,z6]),(0,[z87,z0,z1,z2,z3,z4,z18]),(0,[z93,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z401,z12,z6])],[(0,[z0,z167,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z298,z4,z6])],[(0,[z0,z1,z2,z3,z513,z4,z6]),(0,[z0,z1,z2,z3,z4,z514,z6]),(0,[z37,z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z102,z2,z3,z4,z20]),(0,[z347,z0,z1,z2,z3,z4,z6])],[(1,[z37,z33,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z515,z6])],[(0,[z0,z1,z2,z516,z3,z4,z6]),(0,[z0,z517,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z518,z6]),(1,[z24,z0,z1,z2,z3,z70])],[(0,[z0,z1,z2,z3,z4,z519,z6])],[(0,[z0,z1,z154,z2,z3,z4,z389]),(0,[z0,z1,z2,z110,z3,z4,z6]),(0,[z93,z0,z1,z2,z3,z4,z18])],[(0,[z52,z1,z263,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z216,z12,z6]),(0,[z0,z1,z2,z3,z95,z4,z125])],[(1,[z0,z1,z2,z3,z4,z190]),(0,[z0,z1,z2,z3,z4,z520,z6]),(0,[z0,z1,z521,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z473]),(0,[z33,z1,z2,z3,z4,z6,z67]),(2,[z131,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z18,z506])],[(0,[z0,z1,z2,z3,z4,z453,z6]),(0,[z101,z129,z1,z2,z3,z4,z6]),(0,[z522,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z12])],[(0,[z33,z0,z1,z2,z3,z4,z140]),(0,[z523,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z460,z6]),(0,[z0,z1,z2,z15,z3,z4,z27])],[(0,[z0,z524,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z110,z3,z4,z18]),(0,[z287,z0,z65,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z75])],[(0,[z1,z71,z2,z3,z130,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z525]),(0,[z88,z0,z2,z45,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z127,z31])]],
   [[(0,[z144,z1,z2,z122,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z18]),(0,[z48,z0,z1,z2,z15,z3,z4])],[(0,[z526,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z90,z4]),(1,[z0,z1,z135,z50,z4,z6]),(1,[z0,z1,z266,z2,z3,z4])],[(0,[z0,z1,z2,z3,z133,z100,z4])],[(0,[z59,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z49,z3,z4,z20]),(0,[z527,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z147,z31,z6]),(0,[z0,z1,z2,z3,z4,z528,z6])],[(0,[z0,z1,z154,z50,z3,z4,z6]),(0,[z523,z0,z1,z2,z3,z4,z18])],[(0,[z0,z1,z529,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z4,z44]),(0,[z395,z0,z1,z2,z3,z4,z20])],[(1,[z169,z0,z1,z2,z3,z4]),(0,[z230,z0,z1,z154,z3,z4,z6]),(0,[z287,z0,z1,z2,z3,z4,z112]),(0,[z0,z530,z1,z2,z3,z4,z6]),(0,[z0,z531,z1,z2,z3,z4,z6])],[(0,[z37,z0,z60,z1,z2,z3,z4]),(0,[z37,z8,z0,z1,z2,z3,z4])],[(0,[z17,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z130,z4,z473]),(0,[z532,z0,z1,z2,z3,z4,z20])],[(0,[z85,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z21,z6]),(0,[z0,z1,z2,z3,z4,z70,z75]),(1,[z533,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z534,z6])],[(0,[z59,z28,z0,z1,z2,z3,z4]),(0,[z153,z33,z0,z1,z2,z3,z4]),(0,[z0,z535,z1,z2,z3,z4,z6]),(0,[z0,z1,z536,z2,z3,z4,z6]),(0,[z36,z129,z0,z1,z2,z3,z6]),(0,[z37,z36,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z3,z39,z4]),(1,[z28,z0,z1,z2,z4,z44])],[(0,[z144,z0,z1,z171,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z380,z4]),(0,[z0,z1,z2,z3,z4,z537,z6])],[(0,[z0,z1,z538,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z5,z20]),(1,[z331,z0,z1,z2,z3,z4])],[(0,[z0,z1,z539,z2,z3,z4,z6])],[(0,[z37,z0,z487,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z540,z4,z6]),(0,[z541,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z542,z6])],[(0,[z33,z0,z1,z2,z3,z96,z4]),(0,[z0,z1,z360,z2,z3,z4,z6]),(0,[z0,z543,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z544,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z106,z6]),(1,[z311,z1,z2,z3,z4,z6])],[(0,[z87,z0,z1,z135,z2,z4,z6]),(0,[z0,z1,z545,z2,z3,z4,z6]),(0,[z546,z0,z1,z2,z3,z4,z6])],[(0,[z87,z59,z1,z2,z3,z4,z6]),(0,[z284,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z547,z6]),(1,[z0,z1,z2,z3,z69,z25])],[(0,[z0,z1,z2,z3,z4,z548,z6]),(0,[z77,z372,z1,z2,z3,z4,z6]),(0,[z28,z0,z52,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z549,z4,z6])],[(0,[z0,z1,z2,z3,z550,z4,z6]),(0,[z33,z1,z2,z3,z130,z4,z6]),(0,[z37,z0,z1,z2,z3,z126,z4]),(0,[z77,z0,z1,z110,z3,z4,z6])],[(0,[z1,z2,z49,z122,z3,z4,z6]),(0,[z551,z0,z1,z2,z3,z4,z6]),(1,[z335,z0,z1,z2,z3,z6]),(0,[z552,z0,z1,z2,z3,z4,z6])],[],[(0,[z0,z1,z2,z15,z3,z4,z12])],[(1,[z0,z167,z2,z3,z4,z18]),(0,[z93,z0,z1,z135,z2,z4,z6])],[(0,[z37,z87,z0,z1,z2,z3,z4]),(0,[z382,z0,z1,z2,z3,z39,z4]),(0,[z0,z1,z2,z3,z4,z547,z18]),(0,[z0,z1,z2,z15,z3,z4,z75])],[(0,[z553,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z398,z4]),(0,[z0,z554,z1,z2,z3,z4,z6]),(0,[z555,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z135,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z556,z4,z6]),(0,[z557,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z74,z2,z3,z4,z149])],[(0,[z558,z0,z1,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z3,z4,z6]),(1,[z101,z33,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z139]),(0,[z37,z129,z0,z1,z2,z3,z4]),(0,[z0,z1,z559,z2,z3,z4,z6])],[(0,[z77,z0,z2,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z4,z560,z6])],[(0,[z59,z0,z1,z2,z3,z4,z20]),(0,[z88,z0,z2,z3,z4,z164,z6]),(1,[z0,z1,z102,z3,z9,z6])],[(0,[z0,z1,z2,z50,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z349]),(0,[z0,z1,z2,z3,z69,z4,z6])]],
   [[(1,[z0,z1,z2,z3,z4,z356]),(0,[z381,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z90,z4])],[(0,[z59,z1,z71,z2,z3,z4,z6]),(0,[z17,z0,z60,z2,z3,z4,z6]),(0,[z0,z1,z2,z561,z3,z4,z6])],[(0,[z0,z1,z2,z268,z3,z4,z6]),(0,[z0,z52,z1,z2,z3,z164,z6])],[(0,[z101,z0,z1,z2,z3,z4,z18]),(0,[z131,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z562,z4,z6]),(1,[z0,z1,z2,z3,z4,z125])],[(0,[z0,z1,z2,z3,z4,z385,z6]),(1,[z161,z1,z2,z3,z4,z6])],[(0,[z0,z1,z563,z2,z3,z4,z6]),(0,[z77,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z15,z3,z39,z4]),(0,[z0,z1,z2,z3,z564,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z153,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z565,z2,z3,z4,z6]),(0,[z566,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z50,z3,z4,z18]),(1,[z131,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z69,z4,z18]),(0,[z0,z1,z2,z3,z567,z4,z6])],[(0,[z395,z17,z0,z1,z2,z3,z4]),(0,[z8,z144,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z568,z6]),(0,[z37,z0,z1,z2,z160,z3,z4]),(0,[z0,z1,z569,z2,z3,z4,z6]),(0,[z0,z570,z1,z2,z3,z4,z6]),(0,[z120,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z355,z2,z3,z4,z6])],[(0,[z33,z0,z60,z1,z2,z3,z4]),(0,[z0,z571,z1,z2,z3,z4,z6]),(0,[z302,z33,z0,z1,z2,z3,z4]),(0,[z84,z37,z0,z1,z2,z3,z4]),(0,[z77,z196,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z149,z25]),(0,[z0,z1,z2,z272,z15,z3,z4]),(0,[z0,z1,z572,z2,z3,z4,z6])],[(0,[z305,z33,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z398,z39,z4]),(0,[z0,z1,z2,z3,z573,z4,z6]),(0,[z131,z0,z1,z2,z3,z4,z18]),(1,[z0,z1,z2,z3,z309,z4])],[(0,[z574,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z575,z4,z6]),(0,[z88,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z576,z2,z3,z4,z6])],[(0,[z0,z60,z1,z2,z3,z4,z236]),(0,[z87,z0,z1,z2,z3,z4,z6]),(0,[z0,z52,z1,z2,z34,z3,z6]),(0,[z0,z1,z2,z3,z4,z341,z6])],[(0,[z0,z1,z441,z2,z3,z4,z6]),(0,[z32,z0,z1,z2,z3,z4,z6]),(1,[z131,z1,z2,z3,z4,z18]),(0,[z533,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z299,z3,z4])],[(0,[z59,z1,z2,z3,z4,z64,z6]),(0,[z0,z1,z2,z3,z4,z6,z25])],[]],
   [[(0,[z0,z1,z154,z2,z3,z4,z20]),(0,[z24,z0,z1,z2,z3,z70,z6])],[(0,[z577,z0,z1,z2,z3,z4,z6]),(1,[z153,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z578,z4,z6])],[(0,[z28,z0,z1,z2,z49,z3,z4]),(0,[z287,z33,z0,z1,z2,z3,z4]),(0,[z88,z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z576,z2,z3,z4,z18]),(0,[z579,z0,z1,z2,z3,z4,z6]),(1,[z56,z0,z1,z3,z4,z149])],[(1,[z0,z1,z2,z3,z4,z195]),(0,[z0,z1,z2,z580,z3,z4,z6]),(0,[z0,z1,z2,z3,z581,z4,z6])],[(0,[z1,z71,z2,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z582]),(0,[z583,z0,z1,z2,z3,z4,z6]),(0,[z129,z33,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z584,z4,z6]),(0,[z87,z1,z2,z3,z130,z4,z6]),(0,[z1,z2,z3,z4,z132,z6,z25])],[(0,[z37,z0,z1,z2,z3,z4,z12]),(1,[z0,z1,z3,z447,z4,z6])],[(0,[z59,z0,z60,z2,z3,z4,z6]),(0,[z8,z0,z1,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z12,z18])],[(1,[z0,z1,z2,z3,z4,z118]),(0,[z0,z1,z2,z3,z585,z4,z6]),(1,[z0,z1,z2,z3,z4,z180]),(0,[z37,z0,z1,z2,z3,z4,z75]),(0,[z8,z0,z1,z2,z50,z4,z6])],[(0,[z0,z586,z1,z2,z3,z4,z6]),(0,[z587,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z95,z4,z6])],[(0,[z588,z0,z1,z2,z3,z4,z6]),(0,[z1,z154,z2,z49,z3,z4,z6]),(0,[z8,z36,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z224,z6])],[(0,[z0,z60,z1,z2,z3,z4,z356]),(0,[z0,z1,z2,z589,z3,z4,z6]),(0,[z386,z0,z1,z2,z3,z4,z6]),(0,[z24,z0,z1,z2,z3,z69,z6])],[(0,[z0,z60,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z590,z4,z6]),(0,[z37,z0,z0,z1,z2,z3,z4]),(0,[z77,z0,z1,z50,z3,z4,z6]),(0,[z28,z0,z201,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z141,z20]),(0,[z143,z0,z1,z2,z3,z4,z20]),(0,[z8,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z591,z3,z4,z6])],[(0,[z0,z1,z411,z2,z3,z4,z6]),(0,[z194,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z592,z3,z4,z6])],[(0,[z0,z1,z2,z3,z368,z4,z6]),(0,[z0,z593,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z122,z3,z4,z20]),(0,[z0,z65,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z95,z4,z18]),(0,[z0,z1,z2,z3,z4,z594,z6])],[(0,[z103,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z518,z6,z75])],[(0,[z87,z60,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z226,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z90,z4]),(0,[z33,z0,z1,z74,z2,z3,z4])],[(0,[z0,z60,z1,z2,z3,z4,z18]),(0,[z1,z135,z2,z595,z3,z4,z6]),(0,[z0,z596,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z300,z15,z3,z4])],[(0,[z0,z1,z2,z3,z597,z4,z6]),(0,[z0,z1,z2,z598,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z39,z4]),(0,[z0,z1,z2,z3,z4,z6,z322]),(0,[z0,z1,z2,z3,z4,z25,z18]),(0,[z0,z1,z74,z2,z3,z4,z20]),(0,[z203,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z389,z6]),(0,[z38,z0,z2,z3,z4,z20,z6])],[(0,[z230,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z16])],[(0,[z0,z1,z2,z3,z4,z599,z6]),(0,[z0,z1,z2,z3,z96,z4,z20]),(0,[z0,z1,z2,z15,z3,z600,z4])],[(0,[z0,z1,z2,z3,z4,z6,z601]),(0,[z28,z0,z167,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z602])],[(0,[z33,z1,z2,z49,z3,z4,z6]),(0,[z603,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z357,z3,z4,z6]),(0,[z0,z604,z1,z2,z3,z4,z6]),(0,[z0,z1,z605,z2,z3,z4,z6]),(0,[z56,z0,z1,z3,z4,z149,z6])],[(0,[z37,z230,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z75,z18])],[(0,[z606,z0,z1,z2,z3,z4,z6])],[(0,[z87,z0,z1,z2,z122,z4,z6]),(0,[z38,z0,z1,z2,z15,z3,z4])],[(0,[z0,z1,z607,z2,z3,z4,z6]),(0,[z230,z0,z1,z2,z3,z4,z18]),(0,[z159,z0,z1,z2,z3,z100,z4]),(0,[z129,z0,z1,z102,z2,z3,z6]),(0,[z37,z0,z52,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z3,z4,z31])],[(0,[z0,z1,z2,z3,z4,z608,z6]),(0,[z28,z33,z0,z1,z2,z3,z4])],[(0,[z0,z1,z609,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z312,z12,z6]),(0,[z0,z1,z2,z3,z304,z4,z6])]],
   [[(0,[z610,z0,z1,z2,z3,z4,z6]),(0,[z0,z65,z1,z2,z39,z4,z6]),(0,[z0,z1,z611,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z612,z4,z6]),(0,[z0,z1,z2,z3,z613,z4,z6])],[(0,[z144,z0,z1,z2,z3,z4,z277]),(0,[z0,z1,z2,z3,z4,z518,z6])],[(0,[z0,z1,z2,z614,z3,z4,z6]),(0,[z38,z28,z0,z1,z2,z3,z4]),(1,[z28,z0,z1,z2,z15,z4])],[(1,[z0,z1,z2,z3,z4,z236]),(1,[z77,z0,z110,z3,z4,z6]),(0,[z615,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z441,z71,z2,z3,z4]),(0,[z129,z153,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z616,z3,z4,z6]),(0,[z93,z0,z52,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z18,z16]),(0,[z89,z0,z1,z2,z3,z4,z6]),(0,[z36,z617,z1,z2,z3,z4,z6])],[],[(0,[z33,z0,z1,z2,z3,z4,z12]),(0,[z0,z1,z2,z3,z4,z6,z67]),(0,[z618,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z18,z601]),(0,[z0,z1,z3,z4,z149,z6,z75])],[(0,[z0,z1,z2,z619,z3,z4,z6]),(0,[z0,z65,z1,z2,z45,z4,z6]),(0,[z0,z1,z135,z2,z50,z4,z6]),(0,[z0,z1,z2,z3,z620,z4,z6])],[(0,[z33,z0,z1,z2,z3,z4,z75]),(0,[z28,z0,z1,z2,z34,z3,z4])],[(0,[z0,z1,z2,z3,z621,z4,z6]),(1,[z85,z0,z1,z2,z3,z4]),(0,[z0,z1,z622,z2,z3,z4,z6]),(0,[z0,z1,z373,z2,z3,z4,z6])],[],[(0,[z0,z52,z1,z2,z3,z4,z211])],[(0,[z0,z1,z2,z3,z623,z4,z6]),(1,[z0,z2,z405,z3,z4,z6]),(0,[z77,z0,z1,z2,z3,z4,z190])],[(0,[z219,z37,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z333])]],
   [[(0,[z0,z201,z1,z2,z250,z4,z6])],[(0,[z1,z2,z122,z3,z100,z4,z6]),(0,[z0,z1,z2,z3,z4,z624,z6]),(0,[z0,z1,z2,z625,z3,z4,z6])],[(0,[z59,z0,z1,z2,z3,z4,z453]),(0,[z0,z1,z2,z626,z3,z4,z6]),(1,[z382,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z45,z3,z4])],[(0,[z8,z0,z201,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z437]),(0,[z0,z1,z2,z3,z627,z4,z6])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z228,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z628,z4,z6]),(0,[z0,z1,z629,z2,z3,z4,z6]),(0,[z36,z0,z1,z3,z4,z31,z6]),(1,[z43,z0,z2,z3,z4,z6]),(0,[z0,z630,z1,z2,z3,z4,z6])],[(0,[z37,z59,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z631,z4,z6]),(0,[z0,z1,z2,z3,z4,z632,z6])],[(0,[z395,z0,z1,z2,z3,z4,z6]),(0,[z244,z0,z2,z49,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z39,z4]),(0,[z0,z1,z2,z3,z4,z633,z6])],[(0,[z0,z1,z2,z634,z3,z4,z6]),(0,[z144,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z3,z105,z4]),(0,[z38,z0,z1,z2,z3,z4,z20])],[(0,[z101,z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z635,z6]),(1,[z1,z2,z595,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z31]),(0,[z0,z1,z2,z3,z4,z636,z6])],[(1,[z0,z1,z2,z3,z4,z168]),(0,[z0,z1,z2,z45,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z637]),(0,[z264,z0,z1,z2,z3,z4,z140]),(0,[z28,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z638,z6])],[(1,[z0,z1,z2,z3,z4,z61]),(0,[z0,z1,z2,z3,z298,z90,z4]),(1,[z0,z1,z2,z3,z4,z349])],[(0,[z0,z639,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z49,z3,z4])],[(1,[z230,z1,z49,z3,z4,z6]),(0,[z640,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z595,z3,z4,z6])],[],[(0,[z0,z1,z2,z3,z4,z6,z641]),(0,[z33,z0,z52,z1,z2,z3,z4]),(0,[z0,z642,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z643]),(0,[z644,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z645,z6]),(0,[z0,z1,z2,z646,z3,z4,z6]),(0,[z647,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z309,z4,z6])],[(0,[z0,z1,z2,z238,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z64]),(0,[z56,z0,z1,z2,z3,z4,z75])],[(1,[z159,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z130,z4,z6]),(0,[z1,z2,z3,z130,z4,z140,z6]),(0,[z0,z1,z2,z3,z4,z149,z20]),(0,[z0,z1,z2,z3,z4,z648,z6])],[(0,[z0,z1,z2,z3,z4,z649,z6]),(1,[z36,z0,z1,z3,z31,z6]),(0,[z0,z1,z2,z3,z4,z12,z6]),(0,[z0,z1,z2,z3,z600,z4,z6])],[(0,[z0,z1,z2,z3,z4,z277,z6])],[(0,[z88,z0,z1,z2,z3,z4,z61]),(0,[z0,z1,z2,z15,z34,z3,z4])],[(0,[z37,z0,z201,z1,z2,z3,z4]),(1,[z1,z2,z3,z318,z4,z6]),(0,[z0,z1,z650,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z651])],[(0,[z652,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z653,z6]),(0,[z0,z1,z2,z366,z3,z4,z6]),(0,[z0,z2,z3,z4,z224,z31,z6])],[(0,[z654,z0,z1,z2,z3,z4,z6]),(0,[z264,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z655])],[(0,[z0,z1,z2,z3,z130,z4,z18]),(0,[z0,z1,z2,z3,z107,z4,z6]),(0,[z454,z0,z1,z2,z3,z4,z6])],[(0,[z336,z0,z1,z2,z3,z4,z6]),(0,[z656,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z45,z34,z4,z6]),(0,[z533,z1,z2,z3,z4,z12,z6])],[(1,[z59,z71,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z657,z4,z6]),(1,[z33,z1,z2,z3,z130,z4]),(0,[z0,z1,z2,z3,z318,z4,z6]),(0,[z0,z1,z2,z658,z3,z4,z6]),(0,[z56,z214,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z659,z3,z4,z6]),(0,[z0,z660,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z9,z4,z20]),(0,[z0,z1,z135,z2,z3,z4,z62])],[(1,[z17,z60,z2,z3,z4,z6]),(0,[z0,z1,z661,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z447,z4,z6])],[(0,[z28,z0,z1,z2,z3,z4,z25])]],
   [[(0,[z662,z0,z1,z2,z3,z4,z6])],[],[(0,[z24,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z167,z1,z2,z3,z4]),(0,[z663,z0,z1,z2,z3,z4,z6]),(1,[z287,z0,z2,z39,z4,z6]),(0,[z0,z1,z2,z3,z664,z4,z6]),(0,[z0,z1,z2,z665,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z312,z6])],[(0,[z144,z0,z1,z2,z15,z3,z4]),(0,[z101,z1,z2,z3,z4,z140,z6]),(0,[z0,z1,z666,z2,z3,z4,z6])],[(0,[z667,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z668]),(0,[z230,z0,z1,z49,z3,z4,z6]),(0,[z153,z0,z1,z2,z3,z4,z20])],[(0,[z0,z669,z1,z2,z3,z4,z6]),(1,[z82,z0,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z147,z6]),(0,[z0,z1,z2,z15,z15,z3,z4]),(0,[z0,z1,z2,z670,z3,z4,z6])],[(0,[z0,z1,z2,z250,z3,z4,z6])],[(0,[z153,z1,z71,z2,z3,z4,z6]),(0,[z101,z1,z154,z2,z3,z4,z6]),(0,[z461,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z4,z31])],[(1,[z0,z1,z2,z3,z4,z291]),(0,[z37,z33,z0,z1,z2,z3,z4]),(0,[z671,z0,z1,z2,z3,z4,z6]),(0,[z672,z0,z1,z2,z3,z4,z6]),(0,[z302,z0,z1,z2,z15,z3,z4])],[(0,[z305,z0,z1,z2,z15,z3,z4])],[(1,[z0,z1,z2,z123,z4,z6]),(0,[z673,z0,z1,z2,z3,z4,z6])],[(0,[z0,z674,z1,z2,z3,z4,z6]),(0,[z88,z0,z1,z2,z3,z164,z6]),(0,[z0,z1,z50,z3,z90,z4,z6]),(0,[z28,z0,z1,z2,z3,z69,z4])],[(0,[z675,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z64]),(0,[z0,z1,z2,z402,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z140,z6])],[(0,[z33,z0,z1,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z4,z20,z6]),(0,[z676,z0,z1,z2,z3,z4,z6])],[(0,[z399,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z677,z4,z6])]],
   [[(0,[z0,z1,z2,z377,z3,z4,z6]),(0,[z678,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z165,z2,z3,z4,z6]),(0,[z679,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z680,z3,z4,z6]),(0,[z88,z0,z1,z2,z78,z4,z6]),(0,[z305,z28,z0,z1,z2,z3,z4])],[(0,[z0,z1,z154,z2,z3,z4,z6]),(0,[z0,z1,z2,z681,z3,z4,z6]),(0,[z287,z0,z1,z2,z15,z3,z4]),(0,[z28,z0,z1,z2,z3,z4,z70])],[(0,[z230,z1,z2,z3,z130,z4,z6]),(0,[z77,z0,z1,z2,z3,z4,z155])],[(0,[z129,z0,z1,z2,z15,z3,z4]),(0,[z0,z2,z45,z3,z39,z4,z6]),(0,[z265,z0,z1,z2,z3,z4,z6])],[(0,[z153,z1,z2,z3,z4,z64,z6]),(0,[z0,z1,z2,z3,z4,z140,z18]),(0,[z37,z0,z1,z2,z34,z3,z4]),(0,[z88,z0,z1,z2,z123,z4,z6])],[(0,[z88,z0,z1,z2,z34,z3,z6]),(0,[z0,z1,z2,z3,z4,z20,z18])],[(0,[z144,z0,z1,z2,z100,z4,z6]),(0,[z379,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z102,z2,z3,z4,z6])],[(0,[z682,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z165,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z31,z20]),(0,[z28,z0,z1,z2,z3,z4,z16])],[(0,[z0,z1,z154,z2,z3,z4,z18]),(0,[z33,z0,z201,z1,z2,z3,z4]),(0,[z287,z0,z1,z2,z3,z4,z437])],[(0,[z0,z1,z2,z3,z4,z683,z6]),(0,[z28,z0,z1,z2,z3,z684,z4])],[(0,[z685,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z686,z6]),(0,[z326,z0,z1,z2,z3,z4,z6]),(0,[z419,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z15,z3,z4,z25])],[(0,[z0,z1,z2,z3,z4,z687,z6]),(1,[z0,z1,z2,z34,z95,z6])],[(0,[z77,z59,z0,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z45,z3,z4]),(0,[z0,z688,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z689,z6]),(0,[z28,z0,z1,z2,z110,z3,z4]),(0,[z0,z1,z102,z2,z3,z4,z18]),(0,[z690,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z377,z4,z6]),(0,[z33,z0,z1,z545,z2,z3,z4]),(0,[z0,z65,z1,z2,z3,z4,z20]),(0,[z24,z0,z1,z2,z15,z3,z4]),(0,[z0,z691,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z297,z20])]],
   [[(0,[z32,z87,z0,z1,z2,z3,z4]),(0,[z692,z0,z1,z2,z3,z4,z6]),(0,[z693,z0,z1,z2,z3,z4,z6])],[(0,[z33,z0,z0,z1,z2,z3,z4]),(0,[z287,z0,z1,z2,z39,z4,z6]),(1,[z0,z1,z2,z394,z3,z4]),(0,[z24,z56,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z20,z215]),(1,[z617,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z694,z6])],[(0,[z305,z37,z0,z1,z2,z3,z4]),(0,[z0,z1,z695,z2,z3,z4,z6]),(0,[z464,z1,z2,z3,z4,z31,z6])],[(0,[z33,z0,z167,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z696,z3,z4,z6]),(0,[z287,z0,z2,z3,z96,z4,z6]),(0,[z305,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z20,z486])],[(0,[z153,z0,z1,z154,z3,z4,z6]),(0,[z0,z1,z74,z2,z3,z4,z6]),(0,[z24,z28,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z697,z3,z4,z6])],[(0,[z0,z201,z165,z2,z3,z4,z6]),(0,[z0,z1,z2,z698,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z69,z4]),(0,[z0,z1,z2,z3,z4,z456,z6])],[(0,[z0,z1,z2,z49,z3,z4,z6]),(0,[z0,z617,z1,z2,z3,z4,z6]),(0,[z0,z1,z102,z2,z3,z31,z6])],[(0,[z0,z1,z154,z2,z3,z4,z180]),(0,[z0,z1,z2,z122,z3,z4,z18]),(0,[z0,z201,z1,z165,z3,z4,z6]),(0,[z0,z1,z2,z3,z96,z4,z6]),(0,[z28,z0,z1,z102,z2,z3,z4]),(0,[z0,z1,z2,z699,z3,z4,z6])],[(0,[z28,z0,z1,z2,z3,z4,z67]),(0,[z700,z0,z1,z2,z3,z4,z6])],[(0,[z397,z0,z1,z2,z3,z4,z6]),(0,[z33,z33,z0,z1,z2,z3,z4]),(0,[z287,z0,z1,z2,z45,z4,z6])],[(0,[z458,z33,z0,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z3,z4,z64]),(0,[z0,z201,z1,z2,z15,z3,z4]),(0,[z36,z0,z1,z102,z3,z4,z6])],[(0,[z17,z0,z1,z2,z3,z4,z6]),(0,[z701,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z702,z2,z3,z4,z6]),(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z287,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z74,z2,z3,z4,z18]),(0,[z532,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z70])],[(0,[z703,z0,z1,z2,z3,z4,z6]),(0,[z87,z1,z2,z49,z3,z4,z6]),(0,[z33,z0,z517,z1,z2,z3,z4]),(0,[z77,z0,z201,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z704,z4,z6]),(0,[z705,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z684,z4,z6])],[(0,[z0,z1,z2,z49,z3,z4,z18]),(0,[z129,z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z706,z3,z4,z6]),(0,[z30,z0,z1,z2,z45,z3,z4])],[(0,[z0,z1,z2,z3,z96,z4,z18])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z28,z0,z1,z357,z3,z4]),(0,[z0,z1,z2,z3,z4,z707]),(0,[z167,z2,z3,z4,z182,z18])],[(0,[z0,z1,z2,z3,z4,z708]),(0,[z0,z1,z2,z3,z4,z709]),(0,[z33,z214,z1,z2,z3,z4]),(1,[z0,z2,z3,z4,z710])],[(0,[z711,z0,z1,z2,z3,z6]),(0,[z129,z1,z2,z3,z130,z6]),(0,[z712,z0,z1,z2,z3,z4]),(0,[z93,z0,z1,z401,z12,z6])],[(0,[z144,z33,z1,z2,z122,z4]),(0,[z68,z33,z1,z2,z3,z4]),(0,[z11,z33,z0,z1,z3,z4]),(0,[z335,z119,z0,z1,z3,z6])],[(0,[z0,z1,z2,z713,z4,z6]),(0,[z37,z0,z2,z3,z4,z312]),(0,[z196,z1,z2,z3,z4,z155]),(0,[z0,z1,z2,z3,z4,z322])],[(0,[z230,z28,z1,z49,z3,z4]),(0,[z37,z0,z201,z165,z3,z4]),(0,[z714,z0,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z9,z4]),(0,[z43,z0,z3,z4,z401,z6])],[(0,[z153,z1,z181,z3,z4,z6]),(0,[z8,z0,z1,z561,z4,z6]),(0,[z33,z0,z1,z715,z3,z4]),(0,[z37,z0,z1,z2,z78,z4]),(0,[z0,z1,z2,z3,z4,z716]),(0,[z131,z1,z2,z3,z95,z4]),(0,[z0,z1,z2,z3,z4,z717])],[(0,[z1,z2,z3,z130,z4,z389]),(0,[z82,z33,z0,z2,z3,z4]),(0,[z103,z28,z1,z2,z3,z4]),(0,[z0,z501,z2,z45,z4,z6]),(0,[z0,z2,z718,z3,z4,z6])],[(0,[z0,z1,z2,z719,z3,z4]),(0,[z0,z1,z2,z3,z4,z720]),(0,[z33,z1,z2,z361,z3,z4]),(0,[z1,z2,z3,z721,z4,z6]),(0,[z722,z0,z1,z2,z3,z4]),(0,[z24,z347,z1,z2,z3,z4])],[(0,[z258,z129,z1,z2,z3,z6]),(0,[z0,z1,z2,z723,z3,z4]),(0,[z129,z1,z2,z3,z130,z18]),(0,[z0,z1,z3,z447,z4,z20]),(0,[z724,z1,z2,z3,z4,z6])],[(0,[z725,z0,z1,z2,z3,z4])],[(0,[z60,z1,z2,z268,z3,z4]),(0,[z331,z60,z1,z2,z3,z4]),(0,[z153,z1,z545,z3,z4,z6]),(0,[z0,z2,z45,z4,z560,z6]),(0,[z0,z1,z3,z4,z726,z6])],[(0,[z81,z33,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z123,z4]),(0,[z43,z533,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z132,z260])],[(0,[z0,z1,z2,z3,z4,z727]),(0,[z131,z1,z2,z3,z4,z547]),(0,[z0,z1,z2,z15,z4,z215])],[(0,[z59,z131,z1,z2,z3,z4]),(0,[z32,z0,z1,z2,z105,z4]),(0,[z0,z1,z2,z3,z69,z594]),(0,[z0,z1,z2,z3,z4,z728])]],
   [[(0,[z0,z1,z2,z729,z3,z4]),(0,[z144,z1,z2,z122,z4,z291]),(0,[z0,z1,z2,z3,z4,z730]),(0,[z287,z0,z2,z731,z4,z6]),(0,[z724,z1,z2,z3,z4,z18]),(0,[z8,z0,z1,z2,z4,z175])],[(0,[z33,z1,z2,z3,z4,z686]),(0,[z0,z1,z2,z4,z732,z6]),(0,[z0,z1,z2,z3,z4,z733])],[(0,[z33,z1,z2,z3,z417,z4])],[(0,[z28,z17,z60,z2,z3,z4]),(0,[z230,z33,z1,z49,z3,z4]),(0,[z0,z1,z2,z3,z4,z734]),(0,[z131,z1,z2,z3,z4,z149]),(0,[z248,z0,z1,z2,z15,z4])],[(0,[z258,z0,z1,z50,z3,z6]),(0,[z678,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z735]),(0,[z1,z2,z3,z130,z736,z6]),(0,[z0,z1,z2,z250,z15,z4]),(0,[z737,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z738,z20])],[(0,[z0,z1,z2,z3,z4,z739]),(0,[z0,z1,z2,z3,z4,z740]),(0,[z103,z33,z1,z2,z3,z4]),(0,[z741,z0,z1,z3,z4,z6]),(0,[z88,z0,z2,z3,z164,z61]),(0,[z0,z596,z2,z3,z4,z18]),(0,[z82,z0,z2,z3,z4,z20]),(0,[z0,z1,z2,z4,z147,z20]),(0,[z252,z0,z1,z3,z4,z149]),(0,[z0,z1,z2,z15,z76,z4])],[(0,[z8,z0,z1,z597,z4,z6]),(0,[z84,z33,z1,z2,z3,z4]),(0,[z742,z0,z1,z2,z3,z4]),(0,[z0,z52,z2,z3,z96,z6]),(0,[z0,z2,z3,z4,z743,z312])],[(0,[z36,z0,z1,z3,z635,z6]),(0,[z744,z0,z1,z2,z3,z4]),(0,[z617,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z745,z6]),(0,[z746,z0,z1,z2,z250,z4]),(0,[z747,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z34,z748,z6])],[(0,[z0,z1,z2,z3,z4,z749]),(0,[z0,z1,z2,z3,z4,z750]),(0,[z326,z1,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z575,z4]),(0,[z751,z0,z1,z2,z3,z4]),(0,[z0,z52,z2,z3,z309,z4]),(0,[z0,z1,z135,z4,z158,z6]),(1,[z0,z1,z3,z726,z6]),(0,[z0,z1,z197,z2,z15,z4])],[(0,[z0,z1,z2,z3,z4,z752]),(0,[z0,z165,z753,z3,z4,z6]),(0,[z1,z2,z15,z3,z4,z216]),(0,[z754,z1,z2,z3,z4,z6])],[(0,[z395,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z64,z118]),(0,[z755,z0,z1,z2,z3,z4]),(1,[z244,z33,z2,z3,z4]),(0,[z0,z756,z2,z3,z4,z6]),(0,[z0,z1,z2,z757,z3,z4]),(0,[z0,z487,z2,z3,z4,z18]),(0,[z1,z2,z3,z4,z758,z6]),(0,[z1,z2,z3,z759,z4,z6]),(0,[z0,z1,z2,z15,z4,z542])],[(0,[z0,z760,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z4,z290]),(0,[z0,z1,z2,z3,z4,z29]),(0,[z1,z2,z3,z318,z107,z6]),(0,[z761,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z748,z6]),(0,[z0,z3,z4,z312,z401,z6])],[(0,[z347,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z762,z6]),(0,[z0,z52,z2,z3,z96,z18]),(0,[z1,z2,z3,z4,z763,z6])],[(0,[z764,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z765,z4,z6]),(0,[z0,z1,z2,z3,z4,z127])],[(0,[z0,z411,z2,z3,z39,z4]),(0,[z37,z1,z2,z3,z4,z64]),(0,[z766,z1,z2,z3,z4,z6]),(0,[z767,z81,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z768,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z769]),(0,[z33,z1,z2,z3,z4,z460]),(0,[z0,z1,z2,z3,z770,z4]),(0,[z30,z0,z266,z2,z3,z4]),(0,[z326,z1,z2,z3,z4,z18])],[(0,[z258,z33,z0,z1,z2,z3]),(0,[z13,z0,z1,z2,z245,z6]),(0,[z0,z1,z2,z771,z3,z4]),(0,[z33,z1,z2,z3,z4,z67]),(0,[z8,z0,z1,z2,z394,z4]),(0,[z0,z1,z2,z3,z4,z772]),(0,[z28,z0,z1,z2,z697,z4])],[(0,[z302,z0,z773,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z774]),(0,[z101,z33,z1,z2,z3,z55]),(0,[z37,z335,z0,z1,z2,z3]),(0,[z775,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z135,z15,z4]),(0,[z0,z1,z2,z3,z4,z776])],[(0,[z8,z0,z1,z540,z4,z6])],[(0,[z59,z777,z2,z3,z4,z6]),(0,[z0,z1,z138,z2,z3,z4]),(0,[z778,z0,z1,z2,z3,z6]),(0,[z347,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z779]),(0,[z0,z1,z135,z2,z780,z4])],[(0,[z1,z781,z49,z3,z4,z6]),(0,[z8,z258,z0,z1,z3,z6]),(0,[z131,z1,z411,z2,z3,z4]),(0,[z782,z372,z1,z2,z3,z4]),(0,[z782,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z3,z4,z6])],[(0,[z0,z1,z2,z3,z783,z6]),(0,[z119,z103,z1,z3,z4,z6]),(0,[z28,z0,z1,z2,z34,z95])],[(0,[z33,z0,z2,z405,z3,z4]),(0,[z302,z87,z1,z2,z100,z4]),(0,[z37,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z784]),(0,[z0,z1,z2,z3,z4,z785])],[(0,[z0,z1,z2,z3,z4,z786]),(0,[z787,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z3,z4,z401]),(0,[z0,z1,z2,z4,z788,z16])],[(0,[z87,z0,z1,z2,z268,z4]),(0,[z789,z0,z1,z2,z3,z4]),(0,[z24,z0,z1,z2,z3,z70])],[(0,[z1,z2,z122,z4,z414,z6]),(0,[z0,z2,z3,z731,z4,z6]),(0,[z0,z1,z2,z123,z4,z322]),(0,[z0,z1,z2,z3,z480,z25]),(0,[z0,z1,z3,z4,z790,z6])],[(0,[z0,z1,z2,z3,z4,z791]),(0,[z679,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z34,z95,z20]),(0,[z0,z1,z2,z792,z3,z4])],[(0,[z207,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z793,z3,z4]),(0,[z244,z33,z2,z3,z4,z6]),(0,[z11,z0,z1,z3,z4,z18])],[(0,[z1,z2,z794,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z795]),(0,[z796,z1,z2,z3,z4,z6])],[(0,[z0,z1,z441,z2,z3,z4]),(0,[z682,z1,z49,z3,z4,z6]),(0,[z0,z1,z2,z377,z4,z20]),(0,[z0,z1,z2,z3,z4,z473]),(0,[z0,z1,z2,z3,z4,z797])],[(0,[z302,z59,z1,z2,z3,z4]),(0,[z798,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z366,z3,z4]),(0,[z287,z2,z318,z39,z4,z6]),(0,[z1,z2,z3,z4,z799,z6])]],
   [[(0,[z0,z1,z2,z3,z800,z6]),(0,[z88,z0,z2,z78,z164,z6]),(0,[z88,z66,z0,z2,z3,z6]),(0,[z131,z1,z2,z801,z3,z4])],[(0,[z0,z2,z405,z3,z4,z20]),(0,[z0,z2,z3,z4,z802,z6]),(0,[z37,z1,z2,z3,z4,z286])],[(0,[z33,z131,z1,z2,z3,z4]),(0,[z244,z0,z2,z377,z4,z6]),(0,[z0,z1,z2,z3,z803,z4]),(0,[z1,z263,z2,z3,z4,z211]),(0,[z0,z1,z2,z4,z147,z733])],[(0,[z33,z1,z804,z2,z3,z4]),(0,[z805,z1,z2,z3,z4,z6]),(0,[z806,z1,z2,z3,z4,z6])],[(0,[z88,z28,z0,z2,z3,z164])],[(0,[z0,z1,z2,z3,z4,z807]),(0,[z0,z1,z2,z3,z808,z4]),(0,[z0,z1,z2,z809,z3,z4]),(0,[z0,z1,z135,z50,z4,z6]),(0,[z8,z0,z1,z810,z4,z6])],[(0,[z59,z0,z411,z2,z3,z4]),(0,[z37,z1,z2,z3,z4,z10]),(0,[z0,z2,z753,z3,z4,z6]),(0,[z0,z1,z2,z4,z811,z6])],[(0,[z8,z302,z0,z1,z2,z4]),(0,[z144,z1,z2,z15,z122,z4]),(0,[z0,z1,z253,z3,z4,z75]),(0,[z0,z1,z2,z3,z812,z6]),(0,[z66,z0,z1,z2,z15,z4]),(0,[z131,z1,z2,z3,z813,z4]),(0,[z0,z1,z576,z3,z4,z506]),(0,[z43,z0,z2,z3,z4,z20])],[(0,[z33,z1,z2,z3,z4,z641]),(0,[z814,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z227,z4]),(0,[z161,z1,z135,z50,z4,z6])],[(0,[z0,z1,z2,z245,z377,z6]),(0,[z109,z0,z1,z146,z3,z4]),(0,[z37,z0,z1,z2,z34,z95]),(0,[z0,z1,z2,z15,z369,z4])],[(0,[z169,z0,z1,z2,z3,z4]),(0,[z0,z1,z815,z2,z3,z4]),(0,[z816,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z817]),(0,[z0,z1,z2,z810,z4,z6]),(0,[z0,z1,z2,z3,z4,z818])],[(0,[z196,z1,z2,z3,z4,z6]),(0,[z0,z1,z819,z3,z4,z6]),(0,[z30,z0,z65,z2,z45,z4]),(0,[z1,z2,z595,z3,z4,z20]),(0,[z83,z347,z1,z2,z3,z4])],[(0,[z244,z71,z2,z3,z4,z6]),(0,[z0,z1,z2,z820,z3,z4]),(0,[z0,z1,z135,z50,z4,z18]),(0,[z821,z0,z1,z2,z3,z4]),(0,[z82,z28,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z600,z70])],[(0,[z33,z347,z1,z2,z3,z4]),(0,[z533,z1,z2,z3,z4,z6]),(0,[z822,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z15,z380,z4]),(0,[z823,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z824,z6]),(0,[z0,z1,z2,z97,z4,z6]),(0,[z8,z0,z1,z298,z90,z4])],[(0,[z0,z777,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z585,z4]),(0,[z33,z1,z2,z3,z318,z4]),(0,[z1,z825,z2,z3,z4,z6]),(0,[z8,z36,z0,z1,z15,z4]),(0,[z1,z826,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z4,z44])],[(0,[z0,z1,z2,z3,z4,z827]),(0,[z0,z1,z2,z3,z4,z828]),(0,[z82,z0,z2,z3,z4,z127]),(0,[z0,z1,z2,z4,z147,z127])]],
   [[(0,[z230,z1,z49,z3,z4,z20]),(0,[z37,z0,z1,z2,z368,z4]),(0,[z0,z1,z2,z3,z4,z829]),(0,[z233,z0,z1,z2,z39,z4]),(0,[z81,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z743]),(0,[z830,z0,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z4,z482])],[(0,[z153,z1,z404,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z831]),(0,[z832,z0,z1,z2,z3,z4]),(0,[z287,z0,z2,z39,z4,z437])],[(0,[z88,z33,z0,z2,z3,z164]),(0,[z1,z2,z3,z833,z4,z6]),(0,[z0,z1,z2,z3,z4,z834])],[(0,[z59,z33,z165,z2,z3,z4]),(0,[z0,z1,z2,z835,z4,z6]),(0,[z395,z153,z1,z2,z3,z4]),(0,[z8,z0,z1,z49,z15,z4]),(0,[z335,z28,z0,z1,z2,z3]),(0,[z8,z0,z1,z2,z366,z4]),(0,[z0,z1,z2,z3,z4,z836]),(0,[z0,z1,z2,z3,z4,z837]),(0,[z0,z2,z3,z838,z4,z6]),(0,[z0,z1,z2,z3,z4,z839]),(0,[z0,z1,z2,z840,z4,z6]),(0,[z0,z841,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z788])],[(0,[z60,z1,z441,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z842]),(0,[z0,z2,z405,z226,z3,z4]),(0,[z101,z33,z1,z2,z3,z140]),(0,[z33,z425,z1,z2,z3,z4]),(0,[z843,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z844,z6]),(0,[z845,z1,z2,z3,z4,z6]),(0,[z533,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z824,z18]),(0,[z0,z1,z2,z97,z4,z18])],[(0,[z846,z0,z1,z2,z4,z6]),(0,[z847,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z9,z726,z6]),(1,[z848,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z849]),(0,[z1,z2,z3,z4,z64,z850]),(0,[z0,z1,z2,z3,z851,z6]),(0,[z36,z0,z1,z3,z31,z20]),(0,[z148,z1,z2,z3,z4,z235])],[(0,[z464,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z852,z4]),(0,[z0,z2,z3,z853,z164,z6]),(0,[z24,z311,z1,z2,z3,z4])],[(0,[z0,z1,z854,z3,z4,z6]),(0,[z0,z1,z2,z3,z855,z4]),(0,[z427,z33,z1,z2,z3,z4]),(0,[z856,z0,z1,z2,z3,z4])],[(0,[z59,z1,z411,z2,z3,z4]),(0,[z37,z0,z1,z2,z377,z4]),(0,[z244,z2,z3,z4,z64,z6]),(0,[z38,z0,z138,z2,z3,z4]),(0,[z103,z1,z2,z15,z3,z4]),(0,[z1,z2,z3,z318,z4,z20]),(0,[z30,z0,z1,z2,z4,z420]),(0,[z148,z36,z0,z1,z3,z31])],[(0,[z59,z331,z1,z2,z3,z4]),(0,[z0,z1,z2,z226,z3,z4]),(0,[z28,z0,z2,z405,z3,z4]),(0,[z0,z1,z2,z3,z857,z4]),(0,[z0,z1,z2,z3,z4,z858]),(0,[z0,z1,z2,z3,z859,z6])],[(0,[z395,z1,z2,z49,z3,z4]),(0,[z860,z1,z2,z3,z4,z6]),(0,[z131,z1,z2,z3,z4,z79]),(0,[z845,z1,z2,z3,z4,z18]),(0,[z273,z0,z1,z3,z4,z547]),(0,[z11,z1,z3,z4,z216,z6])],[(0,[z861,z0,z1,z2,z3,z4])],[(0,[z862,z1,z2,z3,z4,z6]),(0,[z863,z0,z1,z2,z3,z4])],[(0,[z59,z71,z2,z3,z4,z20]),(0,[z395,z17,z60,z2,z3,z4]),(0,[z0,z1,z2,z3,z398,z4]),(0,[z119,z0,z1,z15,z3,z4]),(0,[z0,z167,z2,z3,z309,z4]),(0,[z464,z1,z2,z3,z4,z18]),(0,[z36,z1,z3,z235,z31,z6])],[(0,[z59,z71,z2,z3,z4,z453]),(0,[z0,z1,z3,z810,z4,z6])]],
   [[(0,[z8,z372,z1,z3,z4,z6]),(0,[z287,z0,z2,z78,z4,z6])],[(0,[z864,z0,z1,z2,z3,z4]),(0,[z17,z60,z2,z3,z4,z20]),(0,[z0,z1,z2,z245,z15,z3]),(0,[z865,z0,z1,z2,z3,z4]),(0,[z335,z33,z0,z1,z2,z3]),(0,[z77,z0,z110,z3,z4,z155]),(0,[z866,z0,z1,z2,z3,z4]),(0,[z56,z131,z1,z2,z3,z4]),(0,[z28,z464,z1,z2,z3,z4])],[(0,[z230,z405,z49,z3,z4,z6]),(0,[z0,z2,z3,z4,z867,z6]),(0,[z37,z0,z1,z868,z3,z4]),(0,[z37,z1,z2,z3,z4,z182]),(0,[z335,z287,z0,z2,z39,z6]),(0,[z0,z2,z3,z96,z853,z6]),(0,[z0,z1,z102,z3,z9,z6])],[(0,[z0,z1,z781,z3,z4,z6]),(0,[z0,z1,z869,z3,z4,z6]),(0,[z28,z144,z1,z2,z122,z4]),(0,[z0,z167,z411,z2,z3,z4]),(0,[z0,z1,z2,z268,z4,z44])],[(0,[z60,z777,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z870]),(0,[z0,z1,z2,z3,z4,z871]),(0,[z8,z0,z1,z368,z4,z6]),(0,[z30,z0,z1,z2,z394,z4]),(0,[z81,z1,z2,z3,z4,z104]),(0,[z872,z1,z2,z3,z4,z6]),(0,[z873,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z684,z25])],[(0,[z0,z1,z2,z874,z3,z4]),(0,[z0,z1,z2,z3,z4,z875]),(0,[z0,z1,z2,z3,z4,z876]),(0,[z287,z0,z2,z39,z4,z20]),(0,[z877,z161,z1,z2,z3,z4])],[(0,[z37,z0,z1,z357,z3,z4]),(0,[z878,z1,z2,z3,z4,z20])],[(0,[z0,z1,z879,z3,z4,z6]),(1,[z777,z2,z3,z4,z6]),(0,[z59,z1,z441,z2,z3,z4]),(0,[z0,z1,z2,z880,z3,z4]),(0,[z0,z1,z2,z3,z4,z881])],[(0,[z882,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z883,z4]),(0,[z120,z0,z1,z135,z2,z4]),(0,[z1,z2,z4,z235,z147,z6]),(0,[z0,z1,z2,z3,z4,z884])],[(0,[z153,z1,z154,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z885]),(0,[z1,z171,z122,z3,z4,z6]),(0,[z131,z1,z2,z122,z3,z4]),(0,[z886,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z368,z4,z6]),(0,[z0,z1,z102,z3,z9,z18])],[(0,[z33,z0,z1,z2,z245,z3]),(0,[z206,z0,z1,z545,z3,z4]),(0,[z0,z165,z3,z4,z376,z6])],[(0,[z0,z1,z2,z3,z4,z887])],[(0,[z258,z0,z1,z2,z3,z6]),(0,[z38,z0,z2,z3,z4,z20]),(0,[z0,z2,z3,z4,z888,z224])],[(0,[z230,z244,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z889]),(0,[z0,z65,z2,z45,z4,z6]),(0,[z0,z1,z2,z123,z4,z20]),(0,[z131,z1,z2,z3,z4,z426]),(0,[z890,z0,z1,z2,z3,z4]),(0,[z36,z0,z3,z224,z31,z6])],[(0,[z0,z1,z2,z4,z891,z6]),(0,[z0,z1,z2,z3,z309,z4]),(0,[z892,z0,z1,z2,z3,z4]),(0,[z0,z893,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z894]),(0,[z0,z1,z171,z15,z3,z4]),(0,[z0,z895,z1,z2,z3,z4]),(0,[z93,z28,z0,z1,z2,z12])]],
   [[(0,[z302,z0,z1,z2,z3,z4]),(0,[z0,z896,z1,z2,z3,z4]),(0,[z77,z0,z110,z3,z4,z190]),(0,[z0,z1,z2,z368,z4,z18]),(0,[z0,z1,z2,z3,z4,z897]),(0,[z898,z0,z1,z2,z3,z4]),(0,[z28,z347,z1,z2,z3,z4])],[(0,[z230,z1,z781,z3,z4,z6]),(0,[z33,z555,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z155]),(0,[z28,z1,z2,z3,z318,z4]),(0,[z131,z1,z135,z2,z3,z4]),(0,[z38,z131,z1,z2,z3,z4])],[(0,[z0,z249,z2,z3,z4,z18]),(0,[z28,z0,z1,z2,z4,z184]),(0,[z899,z1,z2,z3,z4,z6]),(0,[z900,z1,z2,z3,z4,z6]),(0,[z901,z0,z1,z2,z3,z4]),(0,[z902,z1,z2,z3,z4,z6]),(0,[z903,z1,z2,z3,z4,z6])],[(0,[z0,z1,z411,z2,z3,z4]),(0,[z0,z1,z2,z4,z904,z6]),(0,[z258,z0,z1,z2,z3,z18]),(0,[z38,z0,z2,z3,z4,z710]),(0,[z326,z1,z2,z3,z4,z349])],[(0,[z1,z2,z3,z905,z4,z6]),(0,[z37,z464,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z906]),(0,[z0,z65,z2,z45,z4,z18]),(0,[z0,z1,z2,z394,z4,z16]),(0,[z0,z1,z2,z366,z4,z215]),(0,[z907,z0,z1,z2,z3,z4])],[(0,[z153,z33,z1,z2,z3,z4]),(0,[z87,z228,z1,z2,z3,z4]),(0,[z33,z0,z1,z2,z250,z4]),(0,[z0,z1,z2,z4,z891,z18]),(0,[z8,z0,z1,z355,z15,z4]),(0,[z28,z0,z1,z2,z549,z4]),(0,[z0,z1,z2,z3,z4,z908])],[(0,[z0,z1,z2,z3,z4,z341])],[(0,[z188,z33,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z164]),(0,[z0,z909,z2,z3,z4,z6]),(0,[z0,z2,z3,z910,z4,z6]),(0,[z28,z214,z1,z2,z3,z4])],[(0,[z131,z1,z2,z3,z130,z4]),(0,[z464,z1,z2,z4,z147,z6])],[(0,[z37,z17,z60,z2,z3,z4]),(0,[z33,z1,z2,z3,z4,z296]),(0,[z0,z1,z2,z78,z4,z322]),(0,[z911,z81,z1,z2,z3,z4])],[(0,[z59,z33,z411,z2,z3,z4]),(0,[z0,z912,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z913]),(0,[z0,z1,z2,z3,z914,z20]),(0,[z1,z2,z915,z15,z3,z4])],[(0,[z59,z372,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z916]),(0,[z0,z1,z2,z3,z4,z917]),(0,[z233,z0,z1,z2,z15,z4])],[(1,[z1,z781,z3,z4,z6]),(0,[z0,z918,z1,z2,z3,z4]),(0,[z24,z0,z1,z2,z3,z237]),(0,[z77,z196,z110,z3,z4,z6]),(0,[z0,z1,z2,z919,z4,z6]),(0,[z0,z1,z2,z4,z518,z6])],[(0,[z93,z33,z0,z1,z2,z12]),(0,[z0,z201,z165,z250,z4,z6])],[(0,[z0,z1,z2,z801,z3,z4]),(0,[z0,z2,z3,z4,z351,z18]),(0,[z0,z266,z2,z3,z4,z18])],[(0,[z258,z0,z1,z2,z377,z6]),(0,[z33,z0,z1,z920,z3,z4]),(0,[z8,z0,z1,z15,z90,z4]),(0,[z93,z0,z1,z2,z748,z6])]],
   [[(0,[z921,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z190]),(0,[z922,z0,z1,z3,z4,z6]),(0,[z36,z0,z1,z147,z31,z6]),(0,[z0,z1,z2,z3,z4,z923])],[(0,[z131,z1,z2,z3,z4,z118]),(0,[z0,z1,z2,z3,z4,z924]),(0,[z925,z1,z2,z3,z4,z6]),(0,[z805,z1,z2,z3,z4,z333]),(0,[z0,z1,z2,z15,z4,z209]),(0,[z0,z1,z74,z3,z4,z790])],[(0,[z0,z1,z2,z3,z4,z926]),(0,[z144,z1,z171,z122,z4,z6]),(0,[z28,z0,z1,z2,z160,z4]),(0,[z0,z52,z2,z15,z3,z96]),(0,[z927,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z928]),(0,[z302,z120,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z929]),(0,[z0,z1,z2,z4,z518,z18]),(0,[z930,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z931]),(0,[z33,z1,z2,z3,z439,z4]),(0,[z932,z0,z1,z2,z3,z4]),(0,[z933,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z934]),(0,[z935,z0,z1,z2,z3,z4]),(0,[z0,z2,z45,z3,z309,z4]),(0,[z617,z1,z2,z3,z4,z20]),(0,[z36,z0,z1,z3,z31,z341]),(0,[z214,z1,z2,z15,z3,z4]),(0,[z0,z1,z3,z4,z936,z6])],[(0,[z1,z2,z49,z268,z3,z4]),(0,[z0,z1,z937,z3,z4,z6]),(0,[z120,z1,z2,z122,z3,z4]),(0,[z0,z1,z938,z2,z3,z4]),(0,[z0,z1,z135,z2,z398,z4])],[(0,[z0,z1,z377,z171,z4,z6]),(0,[z458,z0,z1,z2,z268,z4]),(0,[z36,z0,z1,z15,z3,z31])],[(0,[z101,z1,z2,z15,z3,z140]),(0,[z0,z1,z266,z2,z3,z4]),(0,[z131,z1,z2,z50,z3,z4]),(0,[z0,z1,z2,z3,z4,z939]),(0,[z0,z2,z3,z4,z940,z6]),(0,[z311,z1,z2,z3,z69,z25])],[(0,[z60,z1,z411,z2,z3,z4]),(0,[z0,z941,z2,z3,z4,z6])],[(0,[z0,z1,z171,z3,z4,z20]),(0,[z0,z1,z942,z3,z4,z6]),(0,[z37,z214,z1,z2,z3,z4]),(0,[z103,z1,z2,z3,z107,z6]),(0,[z335,z0,z1,z2,z12,z6]),(0,[z741,z0,z1,z78,z4,z6]),(0,[z0,z1,z2,z943,z3,z4])],[(0,[z33,z1,z2,z246,z3,z4]),(0,[z129,z1,z2,z698,z3,z6])],[(0,[z0,z1,z2,z3,z4,z944]),(0,[z33,z311,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z20,z132]),(0,[z0,z1,z3,z726,z31,z6]),(0,[z194,z0,z1,z299,z3,z4])],[(0,[z0,z1,z357,z3,z4,z6]),(0,[z28,z0,z1,z2,z245,z3]),(0,[z397,z0,z411,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z945]),(0,[z946,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z947,z3,z4])],[(0,[z0,z1,z2,z3,z4,z948]),(0,[z153,z1,z154,z3,z4,z389]),(0,[z0,z1,z545,z3,z4,z149])],[(0,[z1,z2,z49,z3,z4,z389]),(0,[z949,z1,z2,z3,z4,z6]),(0,[z119,z0,z1,z3,z107,z6])]],
   [[(0,[z131,z1,z154,z2,z3,z4]),(0,[z950,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z492,z20]),(0,[z0,z1,z951,z2,z3,z4])],[(0,[z101,z1,z2,z3,z494,z6]),(0,[z952,z0,z1,z2,z3,z4]),(0,[z953,z0,z1,z2,z3,z4]),(0,[z954,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z216,z955]),(0,[z0,z1,z2,z95,z748,z6])],[(0,[z0,z1,z2,z956,z4,z6]),(0,[z848,z1,z2,z3,z309,z4])],[(0,[z331,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z957,z4]),(0,[z0,z1,z2,z4,z958,z6]),(1,[z0,z1,z810,z4,z6])],[(0,[z0,z1,z357,z3,z4,z18]),(0,[z0,z1,z2,z3,z69,z106]),(0,[z0,z1,z959,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z960]),(0,[z1,z2,z3,z4,z961,z6])],[(0,[z13,z0,z1,z2,z4,z20]),(0,[z0,z1,z2,z3,z4,z962]),(0,[z963,z0,z1,z2,z3,z4])],[(0,[z964,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z965]),(0,[z0,z1,z2,z3,z4,z966]),(0,[z0,z1,z135,z2,z309,z4])],[(0,[z0,z1,z2,z3,z4,z967]),(0,[z1,z2,z122,z905,z4,z6]),(0,[z311,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z2,z968,z4]),(0,[z8,z77,z0,z1,z15,z4]),(0,[z969,z0,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z220]),(0,[z82,z2,z3,z4,z235,z6]),(0,[z0,z1,z15,z3,z4,z401])],[(0,[z0,z1,z2,z3,z4,z236]),(0,[z302,z153,z1,z2,z3,z4]),(0,[z101,z1,z2,z3,z140,z20]),(0,[z77,z372,z110,z3,z4,z6]),(0,[z77,z0,z110,z3,z4,z6]),(0,[z28,z0,z1,z2,z250,z4]),(0,[z0,z1,z2,z15,z4,z632])],[(0,[z0,z1,z2,z3,z4,z970]),(0,[z1,z2,z3,z4,z736,z6]),(0,[z33,z0,z65,z2,z45,z4]),(0,[z0,z1,z971,z2,z3,z4]),(0,[z28,z0,z1,z2,z342,z4]),(0,[z0,z1,z2,z3,z69,z25])],[(0,[z28,z972,z1,z2,z3,z4])],[(0,[z1,z2,z3,z4,z973,z20])],[(0,[z59,z33,z60,z2,z3,z4]),(0,[z101,z395,z1,z2,z3,z4]),(0,[z0,z974,z2,z3,z4,z6]),(0,[z335,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z975,z4,z6]),(0,[z1,z135,z595,z50,z4,z6]),(0,[z617,z1,z50,z3,z4,z6])],[(0,[z0,z1,z2,z976,z4,z6]),(0,[z0,z1,z2,z3,z4,z977])],[(0,[z85,z258,z0,z1,z2,z3]),(0,[z8,z0,z1,z171,z4,z6]),(0,[z0,z1,z2,z3,z4,z978]),(0,[z311,z1,z2,z3,z4,z18]),(0,[z28,z0,z1,z3,z4,z401])],[(0,[z0,z71,z2,z3,z309,z4]),(0,[z0,z1,z2,z979,z3,z4]),(0,[z87,z1,z2,z595,z4,z6]),(0,[z131,z1,z2,z3,z4,z140]),(0,[z980,z0,z1,z2,z3,z4]),(0,[z37,z77,z0,z110,z3,z4]),(0,[z77,z0,z110,z3,z4,z18]),(0,[z0,z167,z2,z3,z4,z18]),(0,[z981,z0,z1,z2,z3,z20]),(0,[z982,z1,z2,z3,z4,z6])]],
   [[(0,[z302,z1,z2,z49,z3,z4]),(0,[z258,z33,z1,z2,z3,z6]),(0,[z8,z244,z0,z3,z4,z6])],[(0,[z85,z230,z1,z49,z3,z4]),(0,[z0,z2,z3,z4,z853,z6])],[(0,[z33,z617,z1,z2,z3,z4]),(0,[z983,z372,z1,z2,z3,z4]),(0,[z983,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z984]),(0,[z0,z1,z3,z4,z313,z401])],[(0,[z101,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z139]),(0,[z37,z93,z0,z1,z2,z12]),(0,[z0,z1,z2,z3,z4,z985]),(0,[z335,z0,z1,z2,z3,z18]),(0,[z8,z0,z1,z447,z4,z6]),(0,[z0,z1,z2,z975,z4,z18]),(0,[z1,z2,z3,z4,z235,z986]),(0,[z987,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z988,z4])],[(0,[z0,z1,z2,z3,z4,z989]),(0,[z131,z167,z2,z3,z4,z18]),(0,[z36,z82,z0,z3,z31,z6])],[(0,[z0,z1,z2,z3,z4,z990]),(0,[z0,z1,z991,z2,z3,z4]),(0,[z1,z263,z2,z15,z3,z4]),(0,[z93,z131,z1,z2,z3,z4]),(0,[z0,z992,z2,z3,z4,z6])],[(0,[z85,z13,z0,z1,z2,z4]),(0,[z101,z33,z1,z102,z2,z3]),(0,[z335,z0,z2,z45,z3,z6]),(0,[z382,z0,z1,z2,z3,z4]),(0,[z0,z1,z810,z90,z4,z6])],[(0,[z0,z1,z2,z3,z4,z356]),(0,[z0,z1,z2,z993,z4,z6]),(0,[z1,z2,z3,z4,z850,z6]),(0,[z0,z1,z2,z368,z4,z333]),(0,[z0,z1,z2,z3,z994,z4]),(0,[z995,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z207,z0,z138,z2,z3,z4]),(0,[z996,z0,z1,z2,z3,z4]),(0,[z43,z0,z2,z3,z4,z6]),(0,[z714,z1,z2,z3,z4,z322]),(0,[z28,z131,z1,z2,z3,z4]),(0,[z28,z997,z1,z2,z3,z4])],[(0,[z998,z0,z1,z2,z3,z4]),(0,[z0,z2,z405,z3,z4,z18]),(0,[z0,z1,z2,z377,z4,z894]),(0,[z0,z1,z2,z3,z4,z999]),(0,[z1000,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1001]),(0,[z169,z1,z2,z3,z4,z182])],[(0,[z0,z1,z2,z3,z4,z1002]),(0,[z1003,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1004]),(0,[z0,z1,z3,z4,z1005,z6]),(0,[z0,z1,z2,z3,z4,z125])],[(0,[z161,z1,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z4,z345]),(0,[z37,z0,z1,z2,z250,z4]),(0,[z1006,z0,z1,z2,z3,z4])],[(0,[z0,z1007,z2,z3,z4,z6]),(0,[z1008,z0,z1,z2,z3,z4]),(0,[z1009,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z78,z4,z20]),(0,[z1010,z0,z1,z2,z3,z4]),(0,[z1011,z1,z2,z3,z4,z6]),(0,[z43,z2,z3,z4,z216,z6])],[(0,[z131,z1,z2,z3,z4,z6]),(0,[z38,z0,z266,z2,z3,z4])],[(0,[z1,z154,z3,z4,z599,z6]),(0,[z264,z101,z1,z2,z3,z140]),(0,[z1012,z1,z2,z3,z4,z6]),(0,[z81,z1,z2,z3,z4,z20])],[(0,[z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z1013,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1014]),(0,[z1015,z0,z1,z2,z3,z4]),(0,[z382,z287,z0,z2,z39,z4]),(0,[z335,z0,z1,z2,z78,z6]),(0,[z43,z0,z2,z3,z4,z18]),(0,[z0,z1,z74,z2,z97,z4]),(0,[z28,z311,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z1016,z3,z4]),(0,[z37,z0,z2,z405,z3,z4]),(0,[z0,z1,z2,z3,z1017,z6]),(0,[z1018,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1019,z4,z6]),(0,[z0,z1,z74,z97,z4,z75]),(0,[z0,z1,z2,z3,z4,z790])],[(0,[z0,z1,z2,z3,z4,z1020]),(0,[z0,z1,z357,z3,z4,z291]),(0,[z37,z0,z1,z3,z4,z401]),(0,[z0,z1,z2,z3,z4,z1021]),(0,[z579,z0,z1,z2,z15,z4])],[(0,[z1,z2,z268,z3,z130,z4]),(0,[z0,z1,z2,z3,z4,z1022]),(0,[z0,z1,z2,z3,z1023,z4]),(0,[z88,z714,z1,z2,z3,z4]),(0,[z161,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z394,z95,z4])],[(0,[z33,z1,z2,z3,z4,z132]),(0,[z1024,z248,z0,z1,z2,z4])],[(0,[z321,z1,z49,z3,z4,z6]),(0,[z192,z33,z1,z2,z3,z4]),(0,[z33,z1,z2,z3,z304,z4]),(0,[z1025,z0,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z18]),(0,[z617,z1,z2,z3,z4,z341]),(0,[z0,z1,z2,z1026,z3,z4])],[(0,[z13,z230,z1,z49,z4,z6]),(0,[z87,z490,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1027]),(0,[z0,z1,z135,z15,z50,z4])],[(0,[z13,z33,z1,z2,z49,z4]),(0,[z159,z0,z1,z2,z3,z4]),(0,[z1028,z617,z1,z2,z3,z4]),(0,[z0,z1,z102,z3,z726,z6])],[(0,[z1029,z0,z1,z2,z3,z4]),(0,[z1030,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z250,z4,z20]),(0,[z103,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z1017,z18])],[(0,[z230,z1,z49,z3,z4,z18]),(0,[z0,z1031,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1032]),(0,[z0,z1,z1033,z2,z3,z4]),(0,[z0,z1,z2,z160,z4,z16]),(0,[z1034,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1035])],[(0,[z0,z1,z2,z3,z4,z1036]),(0,[z37,z144,z1,z2,z122,z4]),(0,[z647,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1037]),(0,[z8,z0,z1,z113,z4,z6]),(0,[z1,z263,z2,z3,z4,z104]),(0,[z0,z2,z3,z4,z534,z20]),(0,[z0,z1,z135,z4,z279,z6]),(0,[z56,z0,z1,z3,z4,z149])],[(0,[z33,z1,z2,z377,z49,z4]),(0,[z0,z1,z2,z3,z4,z195]),(0,[z1,z2,z3,z4,z1038,z6])],[(0,[z37,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z44,z136])],[(0,[z0,z1,z2,z377,z226,z4]),(0,[z0,z242,z2,z3,z4,z18]),(0,[z119,z1,z3,z318,z4,z6]),(0,[z119,z0,z1,z3,z4,z20])],[(0,[z1,z441,z2,z3,z130,z4]),(0,[z0,z1,z3,z4,z1039,z6]),(0,[z0,z1,z3,z447,z4,z6]),(0,[z0,z1040,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1041]),(0,[z0,z1,z2,z3,z4,z1042]),(0,[z33,z0,z1,z3,z447,z4]),(0,[z0,z1,z2,z3,z4,z1043]),(0,[z0,z1,z2,z3,z4,z1044]),(0,[z1045,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z118]),(0,[z0,z1,z2,z3,z4,z180]),(0,[z87,z1,z2,z377,z4,z6]),(0,[z101,z1,z2,z3,z106,z6]),(0,[z1,z2,z1046,z3,z4,z6]),(0,[z347,z1,z2,z3,z4,z75])]],
   [[(0,[z169,z17,z60,z2,z3,z4]),(0,[z33,z0,z1,z2,z3,z107]),(0,[z1047,z1,z2,z3,z4,z6]),(0,[z207,z131,z1,z2,z3,z4])],[(0,[z60,z2,z3,z328,z4,z6]),(0,[z1048,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1049]),(0,[z0,z1,z2,z1050,z3,z4]),(0,[z148,z0,z1,z2,z4,z147])],[(0,[z101,z1,z2,z3,z548,z6]),(0,[z258,z1,z2,z3,z64,z6]),(0,[z33,z0,z1,z2,z1051,z4]),(0,[z1052,z103,z1,z2,z3,z4])],[(0,[z1053,z0,z1,z2,z4,z6]),(0,[z331,z1,z2,z49,z3,z4]),(0,[z0,z1,z74,z3,z388,z4]),(0,[z43,z0,z2,z3,z4,z923])],[(0,[z0,z1,z2,z1054,z4,z6]),(0,[z0,z1,z2,z15,z268,z4]),(0,[z1055,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z447,z4,z18]),(0,[z8,z89,z0,z1,z90,z4])],[(0,[z153,z1,z2,z268,z3,z4]),(0,[z33,z1,z2,z3,z4,z235]),(0,[z0,z1,z2,z1056,z3,z4]),(0,[z1057,z1,z2,z3,z4,z18]),(0,[z28,z617,z1,z2,z3,z4]),(0,[z265,z0,z1,z3,z4,z401])],[(0,[z777,z71,z2,z3,z4,z6]),(0,[z59,z71,z2,z3,z4,z18]),(0,[z17,z0,z138,z2,z3,z4]),(0,[z101,z1,z2,z3,z736,z6]),(0,[z0,z1,z2,z1051,z4,z6]),(0,[z37,z347,z1,z2,z3,z4]),(0,[z0,z1,z2,z45,z394,z4]),(0,[z1058,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z267,z25])],[(0,[z0,z1,z2,z1059,z3,z6]),(0,[z153,z1,z154,z3,z4,z20]),(0,[z37,z1,z2,z3,z318,z4]),(0,[z0,z1,z2,z1060,z4,z6]),(0,[z0,z2,z731,z39,z4,z6]),(0,[z878,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1061,z4])],[(0,[z0,z201,z165,z15,z3,z4]),(0,[z0,z1,z2,z3,z1062,z4]),(0,[z0,z1,z3,z4,z738,z6]),(0,[z399,z0,z1,z3,z388,z4])],[(0,[z0,z1,z2,z3,z4,z1063]),(0,[z144,z1,z2,z122,z4,z277]),(0,[z82,z0,z2,z3,z4,z6]),(0,[z0,z1064,z1,z2,z3,z4]),(0,[z0,z52,z2,z3,z853,z6]),(0,[z0,z1,z2,z4,z147,z6])],[(0,[z244,z0,z2,z3,z4,z1065]),(0,[z0,z1,z2,z3,z1066,z6]),(0,[z36,z101,z33,z1,z2,z3]),(0,[z0,z1067,z1,z2,z3,z4]),(0,[z1068,z0,z1,z2,z3,z4]),(0,[z148,z248,z0,z1,z2,z4]),(0,[z0,z1,z2,z1069,z3,z4])],[(0,[z131,z60,z1,z2,z3,z4]),(0,[z0,z1,z377,z50,z4,z6]),(0,[z228,z1,z2,z122,z3,z4]),(0,[z129,z33,z1,z2,z3,z130]),(0,[z0,z1,z360,z3,z4,z486]),(0,[z93,z533,z1,z2,z12,z6])],[(0,[z1070,z0,z1,z2,z3,z6]),(0,[z17,z2,z680,z3,z4,z6]),(0,[z0,z2,z874,z405,z3,z4]),(0,[z0,z1,z2,z3,z4,z291]),(0,[z129,z1,z2,z3,z130,z260]),(0,[z1071,z1,z2,z3,z4,z6]),(0,[z1072,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z790,z75]),(0,[z848,z1,z2,z3,z4,z6])],[(0,[z1,z411,z2,z3,z130,z4]),(0,[z1,z2,z1073,z595,z3,z4]),(0,[z0,z1,z2,z3,z4,z1074]),(0,[z1075,z1,z2,z3,z4,z6])],[(0,[z153,z1,z2,z3,z4,z389]),(0,[z1,z2,z3,z4,z64,z260]),(0,[z0,z1,z2,z15,z4,z136])],[(0,[z1076,z0,z1,z2,z3,z4]),(0,[z1077,z1,z2,z3,z4,z6]),(0,[z32,z121,z1,z2,z3,z4])]],
   [[(0,[z1078,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z226,z4]),(0,[z0,z1,z2,z3,z4,z1079]),(0,[z81,z52,z2,z3,z96,z6]),(0,[z82,z0,z2,z3,z4,z18]),(0,[z0,z1,z2,z4,z147,z18])],[(0,[z1,z2,z3,z4,z1080,z6]),(0,[z1081,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z853,z6]),(0,[z395,z1,z2,z3,z4,z460])],[(0,[z0,z1,z102,z592,z3,z6]),(0,[z28,z0,z1,z2,z105,z4]),(0,[z0,z1,z2,z3,z4,z1082]),(0,[z0,z1,z74,z3,z4,z486])],[(0,[z0,z1,z2,z1083,z3,z4]),(0,[z1,z2,z3,z736,z140,z6]),(0,[z28,z129,z1,z2,z3,z130]),(0,[z2,z3,z4,z216,z312,z6])],[(0,[z302,z0,z1,z2,z380,z4]),(0,[z0,z1,z2,z3,z4,z1084]),(0,[z0,z1085,z2,z3,z4,z6]),(0,[z0,z1,z74,z3,z4,z528])],[(0,[z0,z1086,z1,z2,z3,z4]),(0,[z131,z1,z71,z2,z3,z4]),(0,[z153,z33,z1,z49,z3,z4]),(0,[z767,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1087]),(0,[z1088,z1,z263,z2,z3,z4]),(0,[z0,z1,z2,z1089,z3,z4]),(0,[z0,z773,z2,z15,z3,z4])],[(0,[z59,z71,z2,z3,z4,z118]),(0,[z59,z1,z2,z3,z4,z168]),(0,[z258,z0,z2,z405,z3,z6]),(0,[z84,z0,z1,z2,z3,z237]),(0,[z88,z0,z2,z589,z3,z6]),(0,[z0,z1,z2,z15,z573,z4]),(0,[z1090,z0,z1,z2,z3,z4]),(0,[z0,z1,z1091,z2,z3,z4]),(0,[z28,z1,z2,z3,z4,z132])],[(0,[z228,z17,z1,z2,z3,z4]),(0,[z407,z1,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1092]),(0,[z1093,z1,z2,z3,z4,z6]),(0,[z0,z1,z1094,z2,z3,z4])],[(0,[z87,z33,z1,z2,z100,z4]),(0,[z0,z1,z2,z3,z4,z1095]),(0,[z233,z0,z1,z2,z4,z141]),(0,[z0,z1,z2,z3,z4,z1096])],[(0,[z327,z33,z1,z2,z3,z4]),(0,[z33,z1,z2,z146,z3,z4]),(0,[z37,z103,z1,z2,z3,z4]),(0,[z1097,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1098]),(0,[z1099,z533,z1,z2,z3,z4])],[(0,[z1100,z0,z1,z2,z3,z4]),(0,[z258,z0,z1,z2,z15,z3]),(0,[z1101,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1102,z322]),(0,[z0,z1,z373,z3,z4,z75]),(0,[z28,z0,z1,z2,z15,z4])],[(0,[z0,z1,z2,z1103,z3,z4])],[(0,[z0,z1,z2,z15,z3,z107]),(0,[z88,z131,z1,z2,z3,z4]),(0,[z1104,z0,z1,z2,z3,z4])],[(0,[z8,z0,z1,z377,z4,z6]),(0,[z87,z0,z773,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1105]),(0,[z0,z2,z3,z309,z4,z20])],[(0,[z1,z92,z2,z3,z130,z6]),(0,[z1106,z0,z1,z2,z3,z4]),(0,[z17,z131,z1,z2,z3,z4]),(0,[z0,z65,z411,z2,z3,z4]),(0,[z954,z0,z1,z2,z368,z4]),(0,[z1107,z0,z1,z2,z3,z4])],[(0,[z85,z244,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1108]),(0,[z336,z0,z1,z2,z3,z55]),(0,[z0,z1,z74,z4,z518,z75]),(0,[z0,z1,z2,z34,z95,z6])]],
   [[(0,[z303,z101,z1,z2,z3,z6]),(0,[z8,z0,z1,z2,z398,z4]),(0,[z1,z2,z3,z4,z1109,z20])],[(0,[z0,z1,z2,z3,z4,z1110]),(0,[z258,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1111,z6]),(0,[z0,z1,z2,z1112,z3,z4]),(0,[z0,z1,z2,z15,z229,z4]),(0,[z877,z0,z1,z2,z3,z4]),(0,[z0,z1113,z1,z2,z3,z4]),(0,[z1114,z0,z1,z2,z3,z4]),(0,[z1115,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z34,z95,z125])],[(0,[z0,z1,z2,z377,z4,z6]),(0,[z85,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z869,z3,z4]),(0,[z1,z2,z3,z318,z4,z945])],[(0,[z37,z0,z1,z2,z245,z3]),(0,[z28,z0,z1,z2,z3,z107]),(0,[z395,z131,z1,z2,z3,z4]),(0,[z214,z1,z2,z3,z4,z20]),(0,[z93,z0,z1,z2,z15,z12])],[(0,[z0,z1,z2,z1116,z3,z4]),(0,[z33,z1,z2,z3,z4,z236]),(0,[z1117,z0,z1,z2,z3,z4]),(0,[z0,z2,z45,z731,z4,z6]),(0,[z131,z1,z74,z2,z3,z4])],[(0,[z0,z2,z405,z3,z4,z6]),(0,[z244,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1118]),(0,[z1119,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z394,z3,z4]),(0,[z0,z1,z2,z3,z4,z1120])],[(0,[z0,z1,z2,z3,z4,z1121]),(0,[z0,z1,z2,z3,z1122,z6]),(0,[z0,z1,z2,z3,z4,z333]),(0,[z0,z1,z2,z34,z95,z18])],[(0,[z1,z2,z3,z4,z216,z313])],[(0,[z0,z1,z2,z3,z4,z1123]),(0,[z172,z33,z1,z2,z3,z4]),(0,[z0,z1124,z1,z2,z3,z4]),(0,[z28,z1,z2,z3,z4,z235]),(0,[z1125,z0,z1,z3,z4,z6]),(0,[z0,z1126,z2,z15,z3,z4])],[(0,[z1,z2,z781,z3,z4,z6]),(0,[z0,z1,z2,z377,z4,z18]),(0,[z0,z1,z2,z3,z4,z1127]),(0,[z0,z1,z2,z3,z4,z1128]),(0,[z37,z1,z2,z3,z4,z132])],[(0,[z169,z0,z138,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1129]),(0,[z0,z1,z2,z3,z4,z850]),(0,[z131,z1,z2,z394,z3,z4]),(0,[z131,z1,z2,z3,z4,z44]),(0,[z0,z2,z3,z4,z224,z20]),(0,[z82,z0,z2,z4,z147,z6])],[(0,[z1130,z0,z1,z2,z3,z4]),(0,[z0,z1,z135,z50,z4,z62])],[(0,[z0,z1,z447,z368,z4,z6]),(0,[z88,z0,z2,z3,z687,z6]),(0,[z0,z1,z2,z3,z4,z1131])],[(0,[z33,z1,z2,z595,z3,z4]),(0,[z0,z411,z2,z3,z4,z20]),(0,[z119,z28,z0,z1,z3,z4]),(0,[z1,z2,z3,z4,z235,z20]),(0,[z0,z1,z2,z3,z4,z1132]),(0,[z43,z0,z2,z3,z4,z1133]),(0,[z0,z1,z2,z3,z4,z1133])],[(0,[z1134,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z888]),(0,[z0,z1,z2,z4,z147,z1074])],[(0,[z1,z2,z595,z3,z4,z6]),(0,[z1,z2,z3,z130,z4,z139]),(0,[z33,z0,z1,z2,z4,z518]),(0,[z0,z1,z2,z1135,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z168]),(0,[z337,z33,z1,z2,z3,z4]),(0,[z33,z0,z1126,z2,z3,z4]),(0,[z30,z1136,z1,z2,z3,z4]),(0,[z8,z0,z1,z2,z309,z4])],[(0,[z0,z1137,z1,z2,z3,z4]),(0,[z77,z131,z1,z2,z3,z4]),(0,[z248,z1,z2,z4,z235,z6])],[(0,[z87,z1,z2,z100,z4,z20]),(0,[z0,z1,z2,z1138,z4,z6]),(0,[z724,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z61]),(0,[z0,z1,z1139,z3,z4,z6]),(0,[z131,z1,z1140,z2,z3,z4]),(0,[z28,z326,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z349]),(0,[z1141,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z1142,z4,z6]),(0,[z13,z244,z0,z2,z4,z6]),(0,[z101,z1,z2,z268,z3,z4]),(0,[z0,z1143,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1144,z4]),(0,[z1145,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z95,z444,z6])],[(0,[z228,z1,z71,z2,z3,z4]),(0,[z230,z1,z49,z3,z4,z6]),(0,[z26,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z820,z250,z4]),(0,[z0,z1,z2,z3,z4,z1146]),(0,[z131,z1,z2,z3,z96,z4]),(0,[z131,z1,z2,z3,z1147,z4]),(0,[z84,z311,z1,z2,z3,z4])],[(0,[z17,z60,z2,z3,z4,z236]),(0,[z85,z0,z1,z2,z377,z4]),(0,[z28,z101,z1,z2,z3,z140]),(0,[z1148,z196,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1149])],[(0,[z13,z0,z1,z2,z4,z6]),(0,[z37,z331,z1,z2,z3,z4]),(0,[z0,z1,z2,z1150,z3,z4]),(0,[z1,z2,z595,z3,z4,z18]),(0,[z93,z0,z1,z2,z12,z20]),(0,[z935,z464,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z312,z313]),(0,[z30,z0,z150,z2,z3,z4])],[(0,[z1151,z0,z1,z2,z3,z4]),(0,[z56,z0,z1,z3,z4,z547])],[(0,[z0,z1,z2,z1152,z4,z6]),(0,[z1153,z0,z1,z2,z3,z4]),(0,[z523,z131,z1,z2,z3,z4])],[(0,[z153,z131,z1,z2,z3,z4]),(0,[z1154,z1,z2,z3,z4,z6]),(0,[z0,z1,z1139,z3,z4,z18]),(0,[z248,z0,z1,z2,z4,z20]),(0,[z143,z0,z1,z2,z3,z70]),(1,[z0,z1,z3,z4,z790]),(0,[z93,z43,z0,z2,z12,z6]),(0,[z0,z1,z2,z3,z4,z1155])],[(0,[z32,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1156,z4]),(0,[z0,z1,z2,z3,z4,z1157]),(0,[z131,z1,z2,z3,z4,z12]),(0,[z36,z0,z1,z3,z31,z6]),(0,[z0,z1158,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1159]),(0,[z119,z33,z0,z1,z3,z4]),(0,[z37,z1,z2,z3,z4,z235]),(0,[z359,z0,z1,z2,z15,z4]),(0,[z0,z1,z1160,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1161]),(0,[z101,z1,z2,z3,z4,z389]),(0,[z131,z1,z2,z1162,z3,z4])],[(0,[z1,z2,z3,z318,z4,z6]),(0,[z13,z0,z1,z2,z4,z18]),(0,[z0,z1,z3,z4,z1163,z6]),(0,[z0,z1,z2,z1164,z3,z4]),(0,[z1165,z0,z1,z2,z3,z4])],[(0,[z1166,z0,z1,z3,z4,z6]),(0,[z33,z0,z1,z171,z3,z4]),(0,[z552,z33,z1,z2,z3,z4]),(0,[z0,z1,z135,z2,z160,z4]),(0,[z1,z2,z15,z3,z4,z182])],[(0,[z0,z1,z2,z3,z4,z1167]),(0,[z129,z1,z2,z15,z3,z130]),(0,[z28,z0,z65,z2,z45,z4]),(0,[z0,z1,z2,z3,z4,z1168])]],
   [[(0,[z1,z2,z122,z621,z4,z6]),(0,[z0,z1,z2,z3,z1169,z4]),(0,[z1154,z1,z2,z3,z4,z18]),(0,[z48,z0,z1,z2,z3,z27])],[(0,[z0,z1,z2,z3,z4,z1170]),(0,[z0,z1,z2,z3,z4,z1171]),(0,[z1057,z1,z2,z3,z4,z6]),(0,[z1,z2,z394,z3,z4,z182]),(0,[z36,z0,z1,z3,z31,z18]),(0,[z1172,z0,z1,z2,z3,z4])],[(0,[z59,z71,z2,z3,z4,z6]),(0,[z169,z131,z1,z2,z3,z4]),(0,[z244,z33,z2,z49,z3,z4]),(0,[z0,z1,z2,z1173,z3,z4]),(0,[z33,z1,z2,z3,z130,z4]),(0,[z0,z2,z3,z4,z20,z710])],[(0,[z0,z1,z1174,z2,z3,z4]),(0,[z101,z617,z1,z2,z3,z6]),(0,[z88,z0,z411,z2,z3,z4]),(0,[z33,z490,z1,z2,z3,z4]),(1,[z1,z2,z3,z4,z850]),(0,[z1175,z1,z2,z3,z4,z6]),(0,[z1,z263,z2,z3,z4,z20]),(0,[z1,z2,z1176,z3,z4,z6]),(0,[z120,z1,z2,z272,z3,z4])],[(0,[z17,z60,z2,z3,z4,z356]),(0,[z32,z87,z1,z2,z100,z4]),(0,[z144,z0,z1,z2,z160,z4]),(0,[z0,z1,z920,z3,z4,z6]),(0,[z1,z2,z3,z318,z4,z18]),(0,[z88,z0,z2,z3,z164,z322]),(0,[z0,z52,z2,z3,z96,z211]),(0,[z1024,z0,z1,z2,z3,z4]),(0,[z0,z1,z1177,z2,z3,z4])],[(0,[z17,z60,z2,z3,z4,z6]),(0,[z17,z0,z411,z2,z3,z4]),(0,[z33,z0,z1,z102,z3,z9]),(0,[z37,z311,z1,z2,z3,z4]),(0,[z37,z326,z1,z2,z3,z4]),(0,[z0,z2,z3,z432,z4,z18]),(0,[z0,z14,z2,z3,z4,z18])],[(0,[z60,z1,z2,z3,z4,z168]),(0,[z244,z0,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z1178]),(0,[z0,z1,z2,z3,z1179,z4]),(0,[z1136,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1180]),(0,[z93,z0,z1,z2,z313,z12]),(0,[z1,z2,z3,z4,z216,z1181])],[(0,[z28,z81,z1,z2,z3,z4]),(0,[z305,z131,z1,z2,z3,z4])],[(0,[z1182,z0,z1,z2,z3,z4])],[(0,[z1183,z0,z1,z2,z3,z4]),(0,[z1184,z1,z2,z3,z4,z6]),(0,[z287,z0,z2,z39,z4,z6]),(0,[z0,z1,z2,z34,z462,z6]),(0,[z8,z0,z1,z157,z4,z6]),(0,[z0,z1,z135,z50,z4,z136])],[(0,[z395,z0,z411,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1185]),(0,[z244,z258,z0,z2,z3,z6]),(0,[z335,z0,z1,z2,z15,z3])],[(0,[z33,z1,z2,z3,z4,z118]),(0,[z87,z1,z171,z3,z4,z6]),(0,[z0,z2,z3,z4,z20,z57]),(0,[z0,z1,z2,z1186,z4,z6]),(0,[z0,z1,z74,z3,z4,z75]),(0,[z0,z1,z2,z15,z4,z518]),(0,[z93,z43,z0,z2,z3,z6])],[(0,[z59,z28,z71,z2,z3,z4]),(0,[z17,z60,z2,z3,z4,z18]),(0,[z87,z1,z2,z15,z100,z4])],[(0,[z77,z59,z33,z2,z3,z4]),(0,[z33,z1,z49,z50,z3,z4]),(0,[z13,z258,z0,z1,z2,z6]),(0,[z87,z28,z1,z2,z100,z4]),(0,[z144,z1,z2,z905,z4,z6]),(0,[z1136,z1,z2,z3,z4,z18]),(0,[z28,z0,z1,z2,z4,z420]),(0,[z0,z1,z3,z4,z1187,z6]),(0,[z419,z0,z2,z3,z309,z4]),(0,[z0,z1,z2,z4,z788,z6])],[(0,[z0,z1,z2,z3,z4,z1188]),(0,[z85,z1,z2,z3,z4,z64]),(0,[z1,z2,z3,z318,z4,z1037]),(0,[z0,z1,z2,z3,z853,z6]),(0,[z8,z145,z0,z1,z4,z6]),(0,[z8,z28,z0,z1,z90,z4]),(0,[z161,z1,z2,z3,z4,z62]),(0,[z0,z1,z2,z3,z4,z1189]),(0,[z0,z1,z1190,z2,z3,z4])],[(0,[z81,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1080,z333]),(0,[z0,z65,z2,z366,z45,z4]),(0,[z724,z1,z2,z45,z3,z4]),(0,[z0,z1,z2,z1150,z123,z4]),(0,[z464,z1,z102,z2,z3,z6])]],
   [[(0,[z0,z1,z2,z1191,z4,z6]),(0,[z0,z1,z2,z3,z4,z1192]),(0,[z1193,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z731,z4,z6]),(0,[z287,z0,z2,z39,z4,z18]),(0,[z28,z1,z2,z595,z3,z4]),(0,[z93,z11,z0,z1,z12,z6])],[(0,[z0,z1,z1194,z3,z4,z6]),(0,[z1,z154,z781,z3,z4,z6]),(0,[z0,z1,z2,z1195,z4,z6]),(0,[z0,z1,z2,z123,z4,z6]),(0,[z103,z1,z2,z3,z398,z4]),(0,[z131,z52,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z1196,z6]),(0,[z93,z0,z2,z312,z12,z6])],[(0,[z0,z1,z2,z3,z4,z1197]),(0,[z230,z1,z226,z49,z3,z4]),(0,[z37,z0,z65,z2,z45,z4]),(0,[z28,z0,z1,z2,z4,z518])],[(0,[z77,z0,z2,z3,z309,z4]),(0,[z805,z201,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z1198,z6]),(0,[z88,z0,z178,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1199]),(0,[z566,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1200]),(0,[z103,z382,z1,z2,z3,z4]),(0,[z1201,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z224,z127])],[(0,[z196,z33,z1,z2,z3,z4]),(0,[z618,z33,z1,z2,z3,z4]),(0,[z33,z1,z2,z3,z4,z216]),(0,[z0,z201,z753,z3,z4,z6]),(0,[z88,z0,z2,z45,z34,z6]),(0,[z93,z0,z1,z2,z394,z4]),(0,[z0,z1,z2,z748,z12,z6]),(0,[z11,z265,z0,z1,z3,z4])],[(0,[z13,z33,z0,z1,z2,z4]),(0,[z85,z33,z1,z2,z3,z4]),(1,[z0,z2,z731,z4,z6]),(0,[z119,z0,z1,z3,z398,z4]),(0,[z0,z1,z2,z3,z1202,z6]),(0,[z81,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z1203]),(0,[z36,z28,z0,z1,z3,z31])],[(0,[z33,z1,z2,z3,z613,z4]),(0,[z33,z0,z1,z2,z97,z4]),(0,[z24,z0,z1,z2,z3,z426]),(0,[z1,z2,z3,z4,z235,z127]),(0,[z93,z1,z2,z216,z12,z6])],[(0,[z1,z2,z905,z100,z4,z6]),(0,[z0,z1,z2,z123,z4,z18]),(0,[z0,z1,z2,z3,z480,z79]),(0,[z28,z0,z1,z2,z394,z4])],[(1,[z0,z773,z2,z3,z4]),(0,[z1204,z0,z1,z2,z3,z4]),(0,[z1205,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z748,z6])],[(0,[z59,z33,z71,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1206]),(0,[z37,z81,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z149,z790])],[(0,[z37,z617,z1,z2,z3,z4]),(0,[z663,z0,z1,z2,z15,z4]),(0,[z0,z1,z2,z3,z4,z1207]),(0,[z194,z0,z1,z2,z15,z4])],[(0,[z0,z1,z2,z3,z4,z1208]),(0,[z8,z33,z0,z1,z90,z4]),(0,[z33,z1,z2,z3,z481,z4]),(0,[z805,z0,z1,z2,z3,z4]),(0,[z0,z642,z2,z3,z4,z18])],[(0,[z120,z0,z1,z2,z3,z4]),(0,[z119,z0,z1,z3,z4,z6]),(0,[z335,z1,z2,z3,z318,z6]),(0,[z0,z1,z15,z3,z447,z4]),(0,[z0,z1,z2,z3,z1202,z18])],[(0,[z0,z1,z2,z3,z4,z1209]),(0,[z0,z1,z2,z3,z914,z6]),(0,[z233,z0,z1,z2,z366,z4])],[(0,[z230,z1,z246,z3,z4,z6]),(0,[z0,z2,z405,z377,z4,z6]),(0,[z0,z1,z2,z3,z4,z1210]),(0,[z911,z0,z1,z2,z3,z4])]],
   [[(0,[z1211,z0,z1,z2,z4,z6]),(0,[z1212,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1213])],[(0,[z17,z128,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1214]),(0,[z0,z1,z2,z1215,z3,z4]),(0,[z0,z2,z3,z4,z1216,z6]),(0,[z1,z2,z3,z130,z329,z6]),(0,[z0,z1,z3,z4,z1217,z6]),(0,[z464,z33,z1,z2,z3,z4]),(0,[z37,z0,z1,z2,z1054,z4]),(0,[z30,z724,z1,z2,z3,z4]),(0,[z1218,z0,z1,z2,z3,z4]),(0,[z28,z533,z1,z2,z3,z4])],[(0,[z0,z1,z2,z250,z4,z29])],[(0,[z1219,z0,z1,z2,z3,z4]),(0,[z0,z425,z2,z3,z4,z18]),(0,[z1,z2,z3,z4,z216,z20]),(0,[z248,z0,z1,z2,z4,z127]),(1,[z0,z1,z2,z4,z788]),(0,[z0,z1,z2,z3,z4,z859])],[(0,[z0,z1,z1220,z3,z4,z6]),(0,[z1,z2,z49,z3,z4,z139]),(0,[z1221,z0,z2,z3,z4,z6]),(0,[z36,z33,z0,z1,z3,z31]),(0,[z119,z0,z1,z3,z4,z18]),(0,[z28,z0,z1,z3,z447,z4]),(0,[z0,z2,z45,z78,z4,z6]),(0,[z1,z1222,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1223]),(0,[z59,z33,z517,z2,z3,z4]),(0,[z1224,z0,z1,z3,z4,z6]),(0,[z1,z2,z3,z4,z1225,z6]),(0,[z89,z0,z1,z2,z3,z4])],[(0,[z0,z1226,z1,z2,z3,z4]),(0,[z33,z1,z2,z680,z3,z4]),(0,[z0,z1,z2,z3,z4,z1227]),(0,[z0,z1,z2,z1228,z4,z6]),(0,[z0,z201,z165,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z1229]),(0,[z1,z2,z3,z1230,z4,z6]),(0,[z0,z1231,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1232]),(0,[z0,z1,z2,z3,z4,z1233]),(0,[z101,z131,z1,z2,z3,z4]),(0,[z1234,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1235,z3,z4]),(0,[z131,z1,z2,z3,z90,z4]),(0,[z0,z2,z3,z4,z544,z18]),(0,[z1236,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1237,z4]),(0,[z153,z1,z154,z3,z4,z6]),(0,[z56,z0,z1,z146,z3,z4]),(0,[z0,z1,z3,z9,z185,z6]),(0,[z1029,z464,z1,z2,z3,z4])],[(0,[z617,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z160,z3,z4]),(0,[z37,z129,z1,z2,z3,z130]),(0,[z0,z1,z1238,z3,z4,z6]),(0,[z0,z202,z2,z3,z4,z18]),(0,[z8,z120,z0,z1,z2,z4]),(0,[z311,z1,z2,z3,z4,z75]),(0,[z0,z1,z1239,z3,z4,z6])],[(0,[z144,z131,z1,z2,z3,z4]),(0,[z1088,z0,z1,z2,z3,z4]),(0,[z8,z0,z1,z15,z9,z4])],[(0,[z0,z1,z2,z3,z4,z1240]),(0,[z347,z1,z2,z15,z3,z4]),(0,[z0,z1241,z1,z2,z3,z4])],[(0,[z101,z1,z441,z2,z3,z4]),(0,[z1242,z0,z1,z2,z3,z4]),(0,[z1,z2,z377,z595,z4,z6]),(0,[z1243,z0,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z4,z421]),(0,[z1244,z0,z1,z2,z3,z4]),(0,[z0,z65,z2,z45,z4,z142]),(0,[z1,z2,z3,z4,z1225,z18]),(0,[z676,z0,z2,z3,z4,z20])],[(0,[z0,z1,z2,z1245,z3,z4]),(0,[z1246,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1247]),(0,[z1248,z0,z1,z2,z3,z4]),(0,[z101,z33,z1,z2,z3,z106]),(0,[z103,z1,z3,z447,z4,z6]),(0,[z1,z2,z3,z4,z1249,z6]),(0,[z1250,z0,z1,z2,z3,z4])],[(0,[z0,z1,z171,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1251])],[(0,[z153,z1,z154,z3,z4,z18]),(0,[z103,z287,z2,z39,z4,z6])]],
   [[(0,[z1252,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1253]),(0,[z33,z1,z2,z3,z4,z599]),(0,[z33,z0,z1,z2,z4,z147]),(0,[z0,z1,z1254,z3,z4,z6]),(0,[z617,z1,z2,z3,z4,z18]),(0,[z0,z470,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z1255])],[(0,[z0,z1,z753,z3,z4,z6]),(0,[z28,z161,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1256]),(0,[z1,z2,z377,z122,z4,z6]),(0,[z303,z1,z49,z3,z4,z6]),(0,[z1257,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z312,z20]),(0,[z1,z2,z3,z1258,z4,z6])],[(0,[z1242,z13,z0,z1,z2,z4]),(0,[z153,z1,z411,z2,z3,z4]),(0,[z1259,z0,z1,z2,z3,z4]),(0,[z372,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z394,z4,z220]),(0,[z11,z0,z1,z15,z3,z4])],[(0,[z153,z331,z1,z2,z3,z4]),(0,[z0,z1,z2,z1260,z3,z4])],[(0,[z1261,z0,z1,z2,z3,z4]),(0,[z0,z1,z171,z3,z4,z18]),(0,[z33,z1,z263,z2,z3,z4]),(0,[z37,z693,z1,z2,z3,z4]),(0,[z0,z1,z2,z1262,z3,z4]),(0,[z0,z1,z2,z1263,z3,z4]),(0,[z0,z1,z2,z15,z4,z16])],[(0,[z1264,z0,z1,z3,z4,z6]),(0,[z17,z777,z2,z3,z4,z6]),(0,[z326,z33,z1,z2,z3,z4]),(0,[z33,z1,z2,z3,z4,z850]),(0,[z0,z65,z2,z45,z15,z4]),(0,[z56,z0,z1,z2,z97,z4])],[(0,[z0,z1,z2,z1265,z4,z6]),(0,[z101,z1,z446,z2,z3,z6]),(0,[z37,z0,z1,z3,z447,z4]),(1,[z0,z753,z3,z4,z6]),(0,[z88,z0,z2,z3,z164,z20]),(0,[z0,z1,z2,z3,z4,z1266]),(0,[z0,z1,z1254,z3,z4,z18])],[(0,[z117,z33,z1,z2,z3,z4]),(0,[z33,z1,z2,z698,z3,z4]),(0,[z1267,z1,z2,z368,z4,z6]),(0,[z0,z1,z2,z3,z4,z1268]),(0,[z1269,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z20,z182,z18]),(0,[z28,z1,z2,z3,z4,z216])],[(0,[z1270,z0,z1,z3,z4,z6]),(0,[z37,z0,z1,z2,z3,z107]),(0,[z1271,z0,z1,z2,z3,z4]),(0,[z1272,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z1273,z4,z6]),(0,[z56,z347,z1,z3,z4,z149]),(0,[z1,z2,z915,z3,z4,z6])],[(0,[z17,z372,z2,z3,z4,z6]),(0,[z0,z2,z245,z405,z3,z6]),(0,[z331,z1,z2,z3,z4,z67]),(0,[z131,z201,z1,z2,z3,z4]),(0,[z1274,z0,z1,z2,z3,z4]),(0,[z82,z464,z2,z3,z4,z6])],[(0,[z1275,z0,z1,z2,z3,z4]),(0,[z1276,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z1258,z309,z4])],[(0,[z1,z2,z3,z130,z4,z168]),(0,[z101,z1,z2,z3,z140,z6]),(0,[z30,z0,z1,z2,z3,z4]),(0,[z1,z135,z2,z595,z15,z4]),(0,[z36,z464,z1,z2,z3,z6]),(0,[z1277,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z1278,z3,z4]),(0,[z33,z293,z1,z2,z3,z4]),(0,[z464,z2,z3,z4,z224,z6])],[(0,[z410,z33,z1,z2,z3,z4]),(0,[z1279,z0,z1,z2,z3,z4])],[(0,[z153,z1,z154,z3,z4,z180]),(0,[z131,z1,z2,z3,z4,z75]),(0,[z1,z2,z3,z4,z973,z6]),(0,[z1280,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1281,z4,z6])]],
   [[(0,[z103,z1,z135,z2,z4,z6]),(0,[z1250,z0,z1,z2,z78,z4]),(0,[z0,z1,z2,z4,z518,z136]),(0,[z1282,z0,z1,z2,z3,z4]),(0,[z56,z214,z1,z3,z4,z149])],[(0,[z153,z1,z441,z2,z3,z4]),(0,[z37,z36,z0,z1,z3,z31]),(0,[z0,z1,z2,z3,z4,z1283]),(0,[z0,z572,z2,z3,z4,z18]),(0,[z0,z2,z3,z4,z1284,z6]),(0,[z1285,z533,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1286,z6])],[(0,[z131,z0,z1,z2,z3,z4]),(0,[z153,z1,z315,z3,z4,z6]),(0,[z101,z1,z2,z3,z140,z18]),(0,[z981,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1287]),(0,[z1288,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z211]),(0,[z0,z1,z2,z3,z4,z1289])],[(0,[z1290,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z1291,z6]),(0,[z1292,z0,z1,z2,z3,z4]),(0,[z37,z705,z1,z2,z3,z4]),(0,[z37,z161,z1,z2,z3,z4]),(0,[z36,z0,z1,z3,z31,z349])],[(0,[z0,z1,z2,z968,z4,z6]),(0,[z33,z0,z1293,z2,z3,z4]),(0,[z898,z617,z1,z2,z3,z4])],[(0,[z87,z258,z1,z2,z3,z6]),(0,[z0,z2,z3,z4,z1294,z6]),(0,[z131,z167,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1295,z6]),(0,[z0,z1,z2,z3,z4,z1296]),(0,[z1,z2,z3,z4,z1297,z6]),(0,[z744,z1,z2,z595,z3,z4]),(0,[z248,z82,z0,z2,z4,z6]),(0,[z1298,z0,z1,z2,z3,z4])],[(0,[z244,z28,z0,z2,z3,z4]),(0,[z0,z1,z2,z1299,z3,z4]),(0,[z265,z533,z1,z2,z3,z4]),(0,[z454,z0,z1,z2,z3,z456])],[(0,[z0,z1,z2,z3,z4,z1300]),(0,[z196,z1,z2,z15,z3,z4]),(0,[z0,z2,z3,z96,z653,z6]),(0,[z0,z1,z2,z3,z4,z1301])],[(0,[z1302,z0,z1,z2,z3,z4]),(0,[z1303,z0,z1,z2,z4,z6])],[(0,[z13,z28,z0,z1,z2,z4]),(0,[z37,z101,z1,z2,z3,z140]),(0,[z131,z1,z2,z3,z39,z4]),(0,[z148,z82,z0,z2,z3,z4]),(0,[z56,z0,z1,z3,z4,z790])],[(0,[z1304,z0,z1,z2,z3,z4]),(0,[z101,z1,z2,z3,z689,z6]),(0,[z85,z0,z2,z405,z3,z4]),(0,[z0,z1,z1305,z3,z4,z6]),(0,[z33,z0,z773,z2,z3,z4]),(0,[z11,z0,z1,z45,z4,z6]),(0,[z0,z593,z2,z3,z4,z18]),(0,[z0,z1,z2,z15,z4,z147]),(0,[z347,z1,z2,z3,z69,z4]),(0,[z1306,z1,z2,z3,z4,z6]),(0,[z24,z0,z1,z2,z3,z859])],[(0,[z33,z1,z2,z3,z4,z374]),(0,[z1307,z0,z1,z2,z3,z4]),(0,[z1308,z0,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z625,z4]),(0,[z1,z3,z4,z216,z401,z6])],[(0,[z372,z1,z2,z3,z4,z20]),(0,[z0,z201,z165,z3,z4,z29]),(0,[z1,z2,z3,z4,z1297,z18]),(0,[z0,z1,z2,z3,z4,z62]),(0,[z0,z2,z3,z1309,z4,z6]),(0,[z0,z1,z2,z3,z4,z1310]),(1,[z0,z1,z2,z3,z859])],[(0,[z1311,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z245,z3,z20]),(0,[z1,z2,z3,z130,z295,z6]),(0,[z0,z1,z2,z3,z4,z1312]),(0,[z823,z326,z1,z2,z3,z4]),(0,[z28,z43,z0,z2,z3,z4])]],
   [[(0,[z1313,z0,z1,z2,z3,z4]),(0,[z33,z1,z2,z344,z3,z4]),(0,[z0,z1314,z1,z2,z3,z4]),(0,[z0,z1,z2,z78,z4,z6]),(0,[z335,z382,z0,z1,z2,z3]),(0,[z1,z2,z3,z4,z1315,z6]),(0,[z43,z0,z2,z78,z4,z6])],[(0,[z0,z1,z2,z1316,z4,z6]),(0,[z37,z59,z71,z2,z3,z4]),(0,[z120,z33,z1,z2,z3,z4])],[(0,[z0,z1,z171,z3,z4,z291]),(0,[z0,z1,z1317,z78,z4,z6]),(0,[z1318,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z199,z21]),(0,[z1,z2,z595,z3,z4,z62]),(0,[z1319,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1320,z4]),(0,[z244,z0,z2,z245,z3,z6]),(0,[z1321,z0,z1,z2,z3,z4]),(0,[z1322,z1,z2,z3,z4,z20]),(0,[z28,z0,z1,z2,z4,z147])],[(0,[z1148,z0,z1,z2,z3,z4]),(0,[z1,z2,z833,z368,z4,z6]),(0,[z1323,z1,z2,z3,z4,z6])],[(0,[z33,z60,z1,z2,z3,z4]),(0,[z33,z183,z1,z2,z3,z4]),(0,[z1205,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1324]),(0,[z0,z1,z2,z3,z1325,z4]),(0,[z0,z1,z2,z3,z4,z1326]),(0,[z464,z1,z2,z15,z3,z4]),(0,[z0,z841,z2,z3,z4,z6]),(0,[z43,z0,z2,z34,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1327]),(0,[z244,z33,z0,z2,z3,z4]),(0,[z153,z33,z1,z238,z3,z4]),(0,[z0,z1,z773,z2,z3,z4]),(0,[z379,z0,z1,z2,z3,z106]),(0,[z0,z65,z2,z45,z4,z232]),(0,[z131,z1,z1,z2,z3,z4]),(0,[z0,z1,z135,z2,z15,z4]),(0,[z0,z1,z2,z3,z4,z1328]),(0,[z152,z0,z1,z2,z15,z4])],[(0,[z0,z1,z2,z3,z4,z1329]),(0,[z0,z1,z2,z78,z4,z18]),(0,[z0,z1,z559,z3,z4,z75]),(0,[z1330,z0,z1,z2,z3,z4]),(0,[z302,z1,z2,z3,z304,z4])],[(0,[z0,z1,z2,z3,z4,z1331]),(0,[z144,z1,z2,z122,z4,z20]),(0,[z0,z1,z2,z3,z4,z1332]),(0,[z33,z0,z760,z2,z3,z4]),(0,[z28,z1,z263,z2,z3,z4]),(0,[z30,z1,z2,z3,z4,z182]),(0,[z0,z1,z2,z3,z4,z1333]),(0,[z28,z1306,z1,z2,z3,z4])],[(0,[z1334,z0,z1,z2,z3,z4]),(0,[z0,z1,z715,z3,z4,z6]),(0,[z161,z1,z135,z2,z15,z4])],[(0,[z0,z1,z357,z3,z4,z277]),(0,[z0,z1,z135,z2,z4,z277]),(0,[z0,z1335,z2,z3,z4,z6]),(0,[z533,z33,z1,z2,z3,z4]),(0,[z77,z0,z569,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1336])],[(0,[z103,z1,z2,z3,z4,z6]),(0,[z17,z33,z60,z2,z3,z4]),(0,[z0,z1,z2,z250,z4,z6]),(0,[z0,z1,z2,z123,z4,z61]),(0,[z0,z1,z2,z4,z1337,z6]),(0,[z28,z1075,z1,z2,z3,z4])],[(0,[z1338,z0,z1,z2,z3,z4]),(0,[z33,z487,z1,z2,z3,z4]),(0,[z1339,z1,z2,z3,z4,z6]),(0,[z287,z131,z1,z2,z3,z4]),(0,[z0,z2,z4,z224,z147,z6]),(0,[z148,z0,z2,z3,z4,z224]),(0,[z1340,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1341]),(0,[z0,z1,z2,z3,z4,z1342])],[(0,[z0,z1,z2,z3,z1343,z6]),(0,[z0,z1,z2,z1344,z3,z4]),(0,[z0,z1,z2,z3,z4,z112]),(0,[z93,z0,z1,z2,z12,z18]),(0,[z148,z0,z1,z2,z3,z4])],[(0,[z0,z1,z3,z1345,z4,z6]),(0,[z0,z1,z2,z3,z4,z1346]),(0,[z0,z1,z2,z3,z4,z1347]),(0,[z0,z1,z2,z3,z4,z1348]),(0,[z265,z1,z2,z3,z4,z216]),(0,[z0,z1,z2,z4,z44,z788])]],
   [[(0,[z395,z1,z2,z3,z130,z4]),(0,[z0,z1,z2,z97,z4,z25])],[(0,[z1151,z0,z2,z405,z3,z4]),(0,[z101,z1,z411,z2,z3,z4])],[(0,[z228,z0,z1,z2,z3,z4]),(0,[z244,z0,z2,z3,z4,z1349]),(0,[z1350,z0,z1,z2,z3,z4]),(0,[z8,z0,z1,z154,z15,z4]),(0,[z0,z1,z2,z3,z4,z260]),(0,[z101,z331,z1,z2,z3,z4]),(0,[z33,z1,z2,z3,z126,z4]),(0,[z0,z1,z2,z250,z4,z18]),(0,[z103,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z4,z1337,z18]),(0,[z8,z0,z1,z90,z4,z20]),(0,[z848,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1351,z6]),(0,[z1,z2,z3,z4,z132,z6]),(0,[z0,z1,z2,z3,z4,z1352]),(0,[z1,z2,z15,z3,z318,z4]),(0,[z997,z1,z2,z3,z4,z6])],[(0,[z244,z0,z2,z3,z4,z20]),(0,[z28,z0,z1,z171,z3,z4]),(0,[z287,z0,z2,z398,z39,z4]),(0,[z0,z1,z2,z4,z1353,z6]),(0,[z0,z1,z2,z3,z4,z1354]),(0,[z1355,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1356,z6]),(0,[z1357,z0,z1,z3,z4,z6]),(0,[z1099,z0,z1,z2,z3,z4]),(0,[z372,z1,z50,z3,z4,z6]),(0,[z0,z1,z3,z398,z447,z4]),(0,[z0,z114,z2,z3,z4,z20])],[(0,[z153,z1,z781,z3,z4,z6]),(0,[z264,z0,z1,z2,z3,z4]),(0,[z37,z1,z2,z595,z3,z4]),(0,[z0,z1,z2,z1358,z4,z6]),(0,[z11,z533,z1,z3,z4,z6])],[(0,[z0,z2,z3,z4,z1359,z6]),(0,[z0,z165,z2,z3,z309,z4]),(0,[z0,z1,z2,z3,z4,z142]),(0,[z8,z0,z1,z699,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1360]),(0,[z244,z2,z122,z3,z4,z6]),(0,[z33,z1,z2,z3,z512,z4]),(0,[z555,z1,z154,z3,z4,z6]),(0,[z37,z0,z1,z2,z4,z518]),(0,[z1,z2,z3,z398,z318,z4]),(0,[z0,z1,z2,z34,z78,z6]),(0,[z8,z0,z1,z388,z4,z6]),(0,[z0,z1,z2,z3,z4,z1361])],[(0,[z85,z214,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1362]),(0,[z1363,z0,z1,z2,z3,z4]),(0,[z1364,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1065]),(0,[z382,z1,z2,z3,z318,z4]),(0,[z1,z2,z3,z4,z132,z18]),(0,[z326,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z1365,z6]),(0,[z1366,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1367]),(0,[z1368,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1369]),(0,[z36,z464,z1,z3,z31,z6]),(0,[z28,z0,z1,z102,z3,z9]),(0,[z1,z2,z3,z69,z132,z25])],[(0,[z77,z0,z80,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z136]),(0,[z56,z0,z1,z670,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1370]),(0,[z0,z1,z2,z3,z55,z70]),(0,[z37,z392,z1,z2,z3,z4]),(0,[z843,z103,z1,z2,z3,z4]),(0,[z0,z266,z2,z45,z3,z4]),(0,[z131,z1,z2,z3,z480,z4]),(0,[z1371,z1,z2,z3,z4,z6])],[(0,[z1372,z0,z1,z2,z3,z4]),(0,[z0,z531,z2,z3,z4,z20]),(0,[z0,z1,z2,z15,z780,z4])],[(0,[z37,z248,z0,z1,z2,z4]),(0,[z131,z1,z2,z3,z4,z64]),(0,[z161,z1,z2,z3,z4,z136]),(0,[z0,z1,z2,z3,z1373,z4]),(0,[z22,z0,z1,z2,z15,z4]),(0,[z24,z0,z1,z2,z3,z456])]],
   [[(0,[z33,z1,z2,z245,z49,z3]),(0,[z1374,z0,z1,z3,z4,z6]),(0,[z0,z893,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z70,z859])],[(0,[z0,z1,z2,z1375,z3,z4]),(0,[z1,z2,z49,z3,z4,z168]),(0,[z33,z128,z1,z2,z3,z4]),(0,[z87,z120,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z401,z20])],[(0,[z0,z1,z2,z245,z226,z3]),(0,[z1376,z0,z1,z2,z4,z6]),(0,[z335,z103,z1,z2,z3,z6]),(0,[z0,z1,z2,z97,z4,z70]),(0,[z0,z1,z2,z15,z4,z788])],[(0,[z1,z2,z3,z4,z182,z6]),(0,[z131,z1,z2,z49,z3,z4]),(0,[z0,z1,z868,z3,z4,z6]),(0,[z1377,z0,z1,z2,z3,z4]),(0,[z617,z1,z2,z3,z4,z349])],[(0,[z37,z522,z1,z2,z3,z4]),(0,[z1378,z1,z2,z3,z4,z6])],[(0,[z1,z441,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z4,z277]),(0,[z161,z33,z1,z2,z3,z4]),(0,[z119,z287,z0,z39,z4,z6]),(0,[z0,z1379,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1380])],[(0,[z1381,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z107,z20]),(0,[z0,z2,z73,z3,z4,z20]),(0,[z0,z1,z2,z15,z97,z4]),(0,[z248,z0,z1,z9,z4,z6]),(0,[z265,z43,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1382])],[(0,[z59,z411,z2,z3,z4,z6]),(0,[z230,z258,z1,z2,z3,z6]),(0,[z244,z0,z2,z226,z3,z4]),(0,[z37,z0,z1,z171,z3,z4]),(0,[z0,z1383,z2,z3,z4,z6]),(0,[z37,z533,z1,z2,z3,z4]),(0,[z1267,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z1317,z4,z6])],[(0,[z302,z0,z1,z135,z2,z4]),(0,[z1384,z0,z1,z2,z3,z4]),(0,[z8,z617,z1,z3,z4,z6]),(0,[z1385,z1,z2,z3,z4,z6])],[(0,[z37,z11,z0,z1,z3,z4]),(0,[z0,z1,z2,z1386,z368,z4]),(0,[z1,z1387,z2,z3,z4,z6]),(0,[z1388,z0,z2,z3,z4,z224]),(0,[z28,z0,z1,z2,z4,z788])],[(0,[z33,z0,z1,z135,z50,z4]),(0,[z37,z119,z0,z1,z3,z4]),(0,[z0,z1,z2,z1389,z3,z4]),(0,[z1390,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z182,z18]),(0,[z0,z1,z2,z1391,z4,z6]),(0,[z386,z0,z1,z2,z3,z684])],[(0,[z244,z0,z50,z3,z4,z6]),(0,[z0,z52,z2,z3,z96,z104]),(0,[z1392,z131,z1,z2,z3,z4]),(0,[z1388,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1393]),(0,[z533,z2,z3,z4,z312,z6])],[(0,[z1,z777,z2,z3,z4,z6]),(0,[z0,z1394,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1395,z4]),(0,[z0,z1,z2,z1396,z4,z6])],[(0,[z244,z17,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1397,z4]),(0,[z1398,z196,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z506]),(0,[z1399,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z97,z4])],[(0,[z37,z0,z1,z102,z3,z9]),(0,[z287,z0,z2,z3,z309,z4])],[(0,[z37,z541,z1,z2,z3,z4]),(0,[z1400,z0,z1,z2,z3,z4]),(1,[z724,z1,z2,z3,z4]),(0,[z1093,z1,z2,z78,z4,z6]),(0,[z714,z1,z2,z3,z4,z6]),(0,[z93,z265,z0,z1,z2,z12])]],
   [[(0,[z746,z0,z1,z2,z3,z4]),(0,[z82,z0,z2,z3,z4,z1347]),(0,[z1401,z1,z2,z3,z4,z6])],[(0,[z1402,z1,z2,z3,z4,z6]),(0,[z1403,z1,z2,z3,z4,z6]),(0,[z972,z1,z2,z3,z4,z6])],[(0,[z59,z317,z71,z2,z3,z4]),(0,[z0,z1,z2,z15,z513,z4]),(0,[z0,z1,z2,z3,z1404,z4]),(0,[z0,z1405,z1,z2,z3,z4]),(0,[z1406,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z748,z6])],[(0,[z0,z1,z2,z3,z4,z1407]),(0,[z0,z1,z135,z2,z4,z175])],[(0,[z0,z2,z3,z1408,z4,z6]),(0,[z258,z617,z1,z2,z3,z6]),(0,[z1,z2,z3,z4,z216,z6]),(0,[z1,z2,z3,z4,z1109,z6]),(0,[z93,z11,z0,z1,z4,z6]),(0,[z927,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z1409,z6])],[(0,[z1,z2,z3,z1410,z4,z6]),(0,[z1,z411,z2,z49,z3,z4]),(0,[z1,z2,z3,z130,z378,z6]),(0,[z0,z1,z2,z3,z1411,z6]),(0,[z326,z1,z2,z3,z4,z20]),(0,[z11,z0,z3,z4,z312,z6])],[(0,[z37,z88,z0,z2,z3,z164]),(0,[z11,z0,z1,z39,z4,z6])],[(0,[z214,z1,z2,z3,z4,z6]),(0,[z1412,z0,z2,z3,z4,z6]),(0,[z28,z153,z1,z154,z3,z4]),(0,[z0,z1,z2,z3,z4,z1413]),(0,[z0,z1,z2,z3,z4,z1414]),(0,[z1076,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z298,z4])],[(0,[z0,z2,z3,z4,z645,z18]),(0,[z1403,z1,z2,z3,z4,z18]),(0,[z761,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z1415]),(0,[z225,z0,z1,z373,z3,z4])],[(0,[z87,z159,z1,z2,z100,z4]),(0,[z0,z1,z2,z3,z1386,z4]),(0,[z1,z2,z1416,z3,z4,z6]),(0,[z347,z1,z2,z3,z4,z20]),(0,[z82,z0,z2,z3,z4,z1361])],[(0,[z33,z0,z1,z2,z3,z4]),(0,[z33,z372,z1,z2,z3,z4]),(0,[z0,z201,z3,z432,z4,z6])],[(0,[z0,z1,z1417,z3,z4,z6]),(0,[z0,z165,z614,z3,z4,z6]),(0,[z0,z201,z165,z368,z4,z6]),(0,[z0,z1,z2,z3,z4,z1418]),(0,[z1,z2,z3,z4,z216,z18]),(0,[z532,z0,z1,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1419]),(0,[z32,z0,z1,z2,z160,z4]),(0,[z120,z1,z2,z3,z4,z64]),(0,[z0,z1,z2,z3,z4,z1420]),(0,[z287,z0,z447,z39,z4,z6]),(0,[z0,z1,z2,z3,z4,z1421])],[(0,[z0,z1,z2,z1389,z78,z4]),(0,[z0,z1,z2,z3,z4,z1422])],[(0,[z0,z1,z2,z1423,z3,z4]),(0,[z302,z0,z1,z2,z268,z4]),(0,[z37,z1,z2,z3,z4,z216]),(0,[z0,z2,z3,z4,z224,z6]),(0,[z0,z2,z3,z309,z4,z164]),(0,[z131,z1,z2,z3,z4,z31]),(0,[z214,z1,z2,z3,z4,z18]),(0,[z1424,z1,z2,z3,z4,z6]),(0,[z533,z1,z2,z15,z3,z4])],[(0,[z228,z395,z1,z2,z3,z4]),(0,[z0,z1,z2,z1425,z4,z6]),(0,[z101,z1,z2,z3,z139,z140]),(0,[z37,z554,z1,z2,z3,z4]),(0,[z1426,z0,z1,z2,z4,z6]),(0,[z93,z0,z1,z2,z635,z6]),(0,[z1,z2,z15,z3,z1258,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z1427]),(0,[z700,z1,z49,z3,z4,z6]),(0,[z144,z0,z1,z2,z268,z4]),(0,[z33,z0,z52,z2,z3,z96]),(0,[z37,z0,z1,z2,z97,z4]),(0,[z0,z1,z2,z3,z4,z1428]),(0,[z1429,z0,z1,z2,z3,z4]),(0,[z1430,z1,z2,z3,z4,z6])],[(0,[z1431,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1432]),(0,[z1,z2,z3,z4,z235,z6]),(0,[z101,z1,z2,z3,z4,z139]),(0,[z0,z1,z2,z3,z1433,z4]),(0,[z28,z196,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1434]),(0,[z0,z1,z2,z3,z4,z232]),(0,[z233,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z96,z46,z6]),(0,[z0,z2,z366,z3,z309,z4]),(0,[z11,z0,z1,z3,z4,z20])],[(0,[z258,z1,z2,z122,z3,z6]),(0,[z1376,z33,z0,z1,z2,z4]),(0,[z0,z1,z2,z1073,z3,z4]),(0,[z1435,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1436]),(0,[z1437,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z312,z6]),(0,[z0,z1,z2,z3,z4,z1438])],[(0,[z59,z395,z1,z2,z3,z4]),(0,[z129,z1,z2,z3,z439,z6]),(0,[z0,z773,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z398,z107]),(0,[z0,z1,z135,z2,z394,z4])],[(0,[z83,z0,z1,z253,z3,z4]),(0,[z52,z263,z2,z3,z96,z6]),(0,[z0,z2,z3,z4,z224,z18]),(0,[z0,z2,z15,z3,z4,z312]),(0,[z311,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1439]),(0,[z87,z1,z2,z100,z4,z6]),(0,[z1440,z0,z1,z2,z3,z4]),(0,[z228,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1441])],[(0,[z1442,z0,z1,z2,z3,z4]),(0,[z0,z1293,z2,z3,z4,z6]),(0,[z33,z1,z2,z3,z4,z115]),(0,[z1430,z1,z2,z3,z4,z18])],[(0,[z287,z0,z266,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1443]),(0,[z1,z2,z3,z4,z235,z18]),(0,[z11,z0,z1,z3,z4,z313]),(0,[z0,z1,z373,z2,z15,z4])],[(0,[z0,z1,z2,z1444,z3,z4]),(0,[z0,z1,z2,z250,z4,z333]),(0,[z0,z1,z2,z1445,z3,z4]),(0,[z1,z1446,z263,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1447]),(0,[z0,z1,z2,z4,z1448,z6]),(0,[z37,z153,z1,z154,z3,z4]),(0,[z0,z1,z2,z78,z4,z61]),(0,[z0,z1,z2,z3,z4,z1449]),(0,[z0,z2,z3,z4,z312,z18]),(0,[z93,z0,z1,z2,z12,z6])],[(0,[z59,z33,z1,z2,z3,z4]),(0,[z1450,z0,z1,z2,z3,z4]),(0,[z33,z0,z2,z3,z4,z312]),(0,[z8,z0,z1,z2,z160,z4]),(0,[z77,z28,z0,z110,z3,z4]),(0,[z131,z1,z2,z34,z3,z4])],[(0,[z33,z0,z201,z165,z3,z4]),(0,[z0,z1,z1451,z2,z3,z4]),(0,[z0,z124,z2,z39,z4,z6]),(0,[z0,z1,z3,z4,z1452,z6]),(0,[z0,z150,z2,z3,z4,z18])],[(0,[z8,z33,z1,z49,z3,z4]),(0,[z87,z1,z2,z100,z4,z18]),(0,[z33,z0,z1,z2,z78,z4]),(0,[z1,z2,z1453,z3,z4,z6]),(0,[z248,z0,z1,z2,z4,z6]),(0,[z28,z0,z1,z135,z50,z4]),(0,[z0,z1,z2,z3,z726,z6]),(0,[z24,z0,z1,z2,z3,z495])],[(0,[z33,z1,z2,z213,z3,z4]),(0,[z0,z1,z2,z4,z1454,z6]),(0,[z0,z1,z2,z3,z1455,z4]),(0,[z88,z0,z2,z3,z853,z6]),(0,[z1028,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z175])],[(0,[z131,z1,z576,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z1456]),(0,[z1,z2,z1457,z3,z4,z6]),(0,[z1,z2,z3,z4,z1458,z6])],[(0,[z77,z0,z213,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1459]),(0,[z0,z2,z3,z1460,z4,z6]),(0,[z0,z1,z135,z50,z4,z20])],[(0,[z0,z1,z2,z3,z4,z1461]),(0,[z1462,z0,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z182])],[(0,[z230,z1,z245,z49,z3,z6]),(0,[z13,z0,z2,z405,z4,z6]),(0,[z0,z1,z2,z3,z4,z1463]),(0,[z33,z0,z1,z2,z123,z4]),(0,[z335,z287,z0,z2,z3,z6]),(0,[z131,z1,z2,z45,z3,z4]),(0,[z1464,z1,z2,z3,z4,z6]),(0,[z347,z1,z2,z3,z4,z149]),(0,[z0,z992,z2,z15,z3,z4])],[(0,[z37,z196,z1,z2,z3,z4]),(0,[z1465,z0,z1,z2,z3,z4]),(0,[z335,z0,z1,z135,z2,z6]),(0,[z248,z0,z1,z2,z4,z18]),(0,[z0,z1,z2,z402,z3,z600]),(0,[z28,z1136,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1466,z3,z4]),(0,[z302,z1,z2,z3,z130,z4]),(0,[z37,z43,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z1467,z4]),(0,[z116,z0,z1,z2,z3,z70])],[(0,[z1,z2,z3,z4,z182,z236]),(0,[z153,z1,z2,z3,z4,z139]),(0,[z0,z1,z1468,z3,z4,z6]),(0,[z0,z2,z3,z4,z20,z18]),(0,[z1,z2,z3,z4,z1469,z6])],[(0,[z1,z263,z2,z3,z4,z6]),(0,[z0,z1,z1470,z2,z3,z4]),(0,[z1471,z0,z1,z2,z3,z4]),(0,[z1472,z0,z1,z2,z3,z4]),(0,[z196,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z1473])],[(0,[z0,z1,z135,z810,z4,z6])],[(0,[z33,z1,z2,z3,z4,z1341]),(0,[z1,z2,z3,z130,z4,z1341]),(0,[z77,z33,z0,z110,z3,z4]),(0,[z37,z0,z1,z2,z4,z147]),(0,[z131,z1,z2,z3,z4,z420]),(0,[z533,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z97,z4,z20]),(0,[z161,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1474])],[(0,[z17,z468,z2,z3,z4,z6]),(0,[z0,z1,z2,z377,z15,z4]),(0,[z0,z1,z2,z3,z1475,z6]),(0,[z0,z1,z2,z3,z4,z1476]),(0,[z0,z1,z2,z3,z4,z1477]),(0,[z0,z1,z2,z1478,z4,z6]),(0,[z131,z2,z3,z4,z20,z18]),(0,[z131,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z69,z21]),(0,[z0,z2,z3,z4,z1479,z6])],[(0,[z28,z258,z0,z1,z2,z3])],[(0,[z87,z0,z1,z2,z160,z4]),(0,[z0,z1,z1480,z3,z4,z6]),(0,[z0,z1,z2,z3,z1481,z4]),(0,[z28,z372,z1,z2,z3,z4]),(0,[z11,z0,z1,z95,z4,z6])],[(0,[z33,z1,z2,z3,z4,z260]),(0,[z37,z1,z263,z2,z3,z4]),(0,[z1,z263,z2,z3,z4,z18])],[(0,[z0,z1,z2,z3,z4,z1482]),(0,[z0,z1,z2,z3,z4,z1483]),(0,[z37,z1,z2,z3,z4,z850]),(0,[z0,z2,z3,z4,z710,z6]),(0,[z0,z1,z135,z2,z298,z4]),(0,[z0,z1,z2,z3,z1484,z4]),(0,[z248,z28,z0,z1,z2,z4])]],
   [[(0,[z0,z1,z2,z1485,z4,z6]),(0,[z153,z1,z2,z3,z4,z168]),(0,[z0,z1,z2,z3,z4,z1486]),(0,[z1487,z131,z1,z2,z3,z4]),(0,[z533,z1,z2,z3,z4,z313]),(0,[z0,z1,z2,z3,z859,z25])],[(0,[z293,z71,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1488,z4]),(0,[z0,z1,z2,z4,z1489,z6]),(0,[z129,z1,z2,z3,z130,z20]),(0,[z1,z2,z3,z4,z1102,z6])],[(0,[z284,z0,z1,z238,z3,z4]),(0,[z0,z691,z2,z3,z4,z18]),(0,[z28,z0,z1,z2,z658,z4])],[(0,[z395,z60,z1,z2,z3,z4]),(0,[z33,z1,z521,z2,z3,z4]),(0,[z233,z0,z1,z2,z45,z4]),(0,[z28,z0,z52,z2,z3,z96]),(0,[z464,z1,z2,z3,z4,z20]),(0,[z1,z2,z595,z3,z4,z136]),(0,[z903,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1490]),(0,[z0,z1,z2,z3,z4,z1491]),(0,[z8,z335,z0,z1,z2,z6])],[(0,[z0,z1,z2,z1492,z4,z6]),(0,[z395,z0,z517,z2,z3,z4]),(0,[z0,z1,z2,z1493,z4,z6]),(0,[z8,z0,z1,z466,z4,z6]),(0,[z0,z1,z2,z3,z4,z955])],[(0,[z0,z1,z2,z3,z4,z1494]),(0,[z33,z1,z2,z3,z4,z485]),(0,[z0,z622,z2,z3,z4,z18]),(0,[z87,z1,z2,z905,z4,z6]),(0,[z28,z287,z0,z2,z39,z4]),(0,[z0,z2,z3,z4,z710,z18]),(0,[z311,z1,z2,z3,z69,z4])],[(0,[z0,z1,z2,z3,z4,z1495]),(0,[z0,z1,z2,z3,z1496,z4]),(0,[z0,z1,z1497,z2,z3,z4])],[(0,[z129,z1,z2,z3,z736,z6]),(0,[z287,z0,z2,z15,z39,z4])],[(0,[z258,z1,z154,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1498]),(0,[z331,z1,z2,z122,z3,z4]),(0,[z1499,z0,z1,z2,z3,z4])],[(0,[z33,z1,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z4,z1500]),(0,[z0,z1,z3,z4,z1501,z6]),(0,[z0,z1,z2,z3,z4,z104]),(0,[z0,z2,z3,z4,z307,z20]),(0,[z477,z0,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z986]),(0,[z533,z1,z3,z4,z401,z6])],[(0,[z0,z1,z2,z1502,z3,z4]),(0,[z372,z1,z2,z3,z4,z155]),(0,[z28,z0,z1,z2,z314,z4])],[(0,[z1503,z13,z0,z1,z2,z4]),(0,[z83,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z1504,z4,z6])],[(0,[z60,z1,z1470,z2,z3,z4]),(0,[z258,z1,z2,z3,z140,z6]),(0,[z248,z33,z0,z1,z2,z4]),(0,[z0,z1,z50,z810,z4,z6])],[(0,[z0,z1,z2,z1505,z4,z6]),(0,[z0,z1,z2,z3,z1506,z4]),(0,[z0,z65,z2,z731,z4,z6]),(0,[z36,z0,z1,z3,z127,z31]),(0,[z194,z0,z1,z2,z97,z4]),(0,[z28,z0,z2,z3,z4,z312]),(0,[z0,z1,z2,z3,z69,z859])],[(0,[z0,z1,z2,z3,z4,z1507]),(0,[z1,z49,z619,z3,z4,z6]),(0,[z37,z258,z0,z1,z2,z3]),(0,[z13,z0,z1,z2,z15,z4]),(0,[z0,z1,z2,z3,z4,z1508]),(0,[z28,z0,z201,z165,z3,z4]),(0,[z287,z0,z2,z39,z4,z112]),(0,[z0,z1,z2,z3,z4,z1509]),(0,[z93,z0,z1,z2,z78,z6]),(0,[z0,z1,z2,z15,z123,z4]),(0,[z523,z0,z1,z2,z3,z426])]],
   [[(0,[z144,z1,z2,z122,z4,z18]),(0,[z0,z1,z74,z238,z3,z4]),(0,[z1510,z1,z2,z3,z4,z6]),(0,[z131,z1,z2,z3,z4,z25]),(0,[z0,z1,z2,z4,z732,z20]),(0,[z1511,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1512]),(0,[z1513,z0,z1,z2,z3,z4]),(0,[z169,z0,z487,z2,z3,z4]),(0,[z0,z1,z2,z3,z1514,z6]),(0,[z0,z1,z2,z3,z4,z1515]),(0,[z0,z1,z2,z1516,z4,z6]),(0,[z8,z131,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z1501,z18]),(0,[z0,z1,z2,z4,z1517,z6]),(0,[z0,z1,z2,z3,z4,z1518])],[(0,[z37,z230,z1,z49,z3,z4]),(0,[z85,z0,z1,z2,z245,z3]),(0,[z0,z1,z2,z268,z3,z4]),(0,[z0,z1,z2,z3,z4,z1519]),(0,[z1,z2,z3,z4,z20,z182]),(0,[z28,z0,z1,z2,z562,z4]),(0,[z0,z1,z2,z3,z4,z1520]),(0,[z0,z1,z50,z4,z636,z6])],[(0,[z1048,z326,z1,z2,z3,z4])],[(0,[z230,z1,z377,z49,z4,z6]),(0,[z335,z0,z1,z2,z34,z6]),(0,[z36,z131,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1521,z3,z4]),(0,[z244,z372,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1522]),(0,[z1523,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z368,z4,z20]),(0,[z1524,z1,z2,z3,z4,z6]),(0,[z0,z52,z2,z3,z96,z20]),(0,[z273,z131,z1,z2,z3,z4]),(0,[z0,z191,z2,z3,z4,z20]),(0,[z0,z2,z15,z3,z4,z224])],[(0,[z0,z1,z2,z3,z4,z1525]),(0,[z0,z524,z2,z3,z4,z18]),(0,[z1526,z0,z1,z2,z3,z4]),(0,[z37,z0,z52,z2,z3,z96]),(0,[z28,z0,z1,z2,z123,z4]),(0,[z0,z1,z2,z1527,z3,z4])],[(0,[z37,z13,z0,z1,z2,z4]),(0,[z0,z1,z2,z3,z4,z1528]),(0,[z0,z1,z2,z3,z4,z1529]),(0,[z0,z1,z2,z1530,z3,z4])],[(0,[z258,z0,z1,z2,z3,z20]),(0,[z0,z1,z2,z1531,z3,z4]),(0,[z0,z1,z2,z3,z4,z1532]),(0,[z331,z1,z2,z3,z130,z4]),(0,[z0,z1,z1533,z2,z3,z4]),(0,[z1,z2,z15,z3,z4,z132])],[(0,[z0,z1,z2,z3,z4,z1534]),(0,[z0,z65,z2,z45,z4,z20]),(0,[z0,z1,z2,z3,z4,z1535])],[(0,[z0,z1536,z1,z2,z3,z4]),(0,[z37,z87,z1,z2,z100,z4]),(0,[z372,z1,z2,z3,z4,z190]),(0,[z0,z201,z165,z3,z4,z6]),(0,[z8,z0,z1,z90,z4,z18]),(0,[z0,z1,z2,z3,z4,z1537])],[(0,[z0,z1,z2,z3,z1538,z4]),(0,[z0,z1,z1539,z3,z4,z6]),(0,[z0,z1,z1540,z2,z3,z4]),(0,[z33,z0,z2,z3,z4,z224]),(0,[z640,z0,z2,z3,z4,z20]),(0,[z0,z1,z2,z3,z4,z1541]),(0,[z1542,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1543,z4,z6]),(0,[z0,z1,z2,z3,z4,z1544]),(0,[z131,z1,z2,z3,z4,z1545]),(0,[z1524,z1,z2,z3,z4,z18]),(0,[z131,z1,z2,z3,z69,z4])],[(0,[z1285,z0,z1,z2,z3,z4]),(0,[z287,z0,z2,z107,z39,z6])],[(0,[z0,z1,z357,z15,z3,z4])],[(0,[z1546,z1,z2,z3,z4,z6]),(0,[z0,z52,z2,z3,z40,z6]),(0,[z36,z617,z1,z3,z31,z6]),(0,[z148,z464,z1,z2,z3,z4])]],
   [[(0,[z1547,z0,z1,z2,z4,z6]),(0,[z33,z0,z1,z2,z34,z95]),(0,[z335,z0,z1,z3,z447,z6]),(0,[z228,z1,z2,z3,z4,z385]),(0,[z0,z1,z2,z3,z4,z1548])],[(0,[z0,z1,z2,z3,z4,z1549]),(0,[z258,z33,z1,z2,z49,z3]),(0,[z1550,z0,z1,z2,z3,z4]),(0,[z228,z1,z2,z3,z4,z64]),(0,[z0,z201,z165,z3,z4,z18]),(0,[z1551,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1552])],[(0,[z59,z441,z71,z2,z3,z4]),(0,[z131,z1,z2,z3,z100,z4]),(0,[z131,z1,z2,z3,z4,z70]),(0,[z0,z1,z3,z4,z401,z6])],[(0,[z1553,z0,z1,z2,z3,z4]),(0,[z87,z131,z1,z2,z3,z4]),(0,[z1554,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1555])],[(0,[z0,z1,z2,z3,z4,z1556]),(0,[z0,z1,z1557,z2,z3,z4]),(0,[z1558,z0,z1,z2,z3,z4]),(0,[z265,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z133,z4]),(0,[z0,z1,z2,z34,z95,z175]),(0,[z28,z724,z1,z2,z3,z4])],[(0,[z302,z0,z1126,z2,z3,z4]),(0,[z129,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1559]),(0,[z77,z0,z753,z3,z4,z6]),(0,[z2,z3,z4,z235,z224,z6])],[(0,[z230,z258,z1,z49,z3,z6]),(0,[z153,z33,z1,z545,z3,z4]),(0,[z33,z0,z1,z2,z368,z4]),(0,[z0,z1,z2,z3,z1560,z4]),(0,[z0,z1,z2,z3,z107,z6]),(0,[z0,z1,z2,z3,z4,z1561]),(0,[z11,z43,z0,z3,z4,z6]),(0,[z1,z2,z15,z3,z4,z763])],[(0,[z59,z622,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1562]),(0,[z0,z1,z2,z3,z736,z6]),(0,[z0,z411,z2,z3,z96,z4]),(0,[z37,z121,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z4,z518,z20]),(0,[z0,z1,z2,z15,z4,z170])],[(0,[z0,z1,z2,z905,z4,z6]),(0,[z101,z33,z1,z2,z3,z130]),(0,[z77,z0,z110,z15,z3,z4]),(0,[z0,z1,z3,z4,z401,z18]),(0,[z0,z1,z2,z15,z4,z636])],[(0,[z0,z1,z2,z1563,z4,z6]),(0,[z0,z1,z2,z3,z4,z1564]),(0,[z382,z0,z1,z3,z447,z4]),(0,[z131,z1,z2,z3,z4,z601]),(0,[z1,z2,z15,z3,z4,z235])],[(0,[z88,z0,z2,z3,z164,z6]),(0,[z1565,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z4,z478])],[(0,[z1398,z0,z1,z2,z3,z4]),(0,[z0,z1,z50,z368,z4,z6]),(0,[z382,z0,z1,z2,z3,z107]),(0,[z922,z0,z1,z3,z4,z20]),(0,[z0,z1,z355,z3,z4,z149])],[(0,[z464,z1,z2,z3,z4,z127])],[(0,[z101,z1,z2,z3,z4,z168]),(0,[z0,z1,z2,z1566,z3,z4]),(0,[z131,z1,z2,z110,z3,z4]),(0,[z0,z1,z2,z3,z107,z18]),(0,[z0,z1,z2,z3,z4,z1567]),(0,[z36,z0,z1,z3,z726,z6]),(0,[z1568,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z235,z1149])],[(0,[z1569,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z665,z4])]],
   [[(0,[z33,z0,z1,z2,z377,z4]),(0,[z196,z1,z2,z3,z4,z190]),(0,[z0,z1,z2,z3,z4,z1570])],[(0,[z258,z17,z1,z2,z3,z6]),(0,[z33,z1,z2,z423,z3,z4]),(0,[z144,z1,z357,z122,z4,z6]),(0,[z1571,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1572]),(0,[z0,z753,z110,z3,z4,z6]),(0,[z0,z1,z2,z3,z1573,z4]),(0,[z88,z0,z2,z3,z164,z18])],[(0,[z0,z60,z2,z3,z309,z4]),(0,[z0,z2,z405,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z1574]),(0,[z1575,z0,z1,z2,z3,z4]),(0,[z1576,z0,z2,z3,z4,z6]),(0,[z1577,z1,z2,z3,z4,z6])],[(0,[z153,z33,z1,z154,z3,z4]),(0,[z1,z2,z3,z4,z850,z67]),(0,[z1578,z0,z1,z2,z3,z4])],[(0,[z33,z0,z1,z1480,z3,z4]),(1,[z714,z1,z2,z3,z4]),(0,[z265,z0,z2,z3,z4,z312])],[(0,[z0,z1,z2,z1579,z3,z4]),(0,[z553,z33,z1,z2,z3,z4]),(0,[z0,z1,z355,z300,z3,z4])],[(0,[z0,z1,z2,z1580,z3,z4]),(1,[z805,z1,z2,z3,z4]),(0,[z0,z1,z2,z394,z39,z4]),(0,[z0,z1,z2,z3,z4,z1181])],[(0,[z60,z2,z3,z4,z57,z6]),(0,[z1,z804,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z126,z25])],[(0,[z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z3,z4,z1581]),(0,[z0,z1,z357,z3,z4,z20]),(0,[z33,z1,z2,z3,z4,z182]),(0,[z1582,z0,z1,z2,z3,z4]),(0,[z131,z1,z102,z2,z3,z4]),(0,[z43,z0,z2,z15,z3,z4])],[(1,[z258,z33,z1,z2,z3]),(0,[z0,z1126,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1583]),(0,[z131,z1,z2,z3,z4,z67]),(0,[z219,z0,z1,z2,z160,z4]),(0,[z119,z382,z0,z1,z3,z4]),(0,[z0,z2,z3,z4,z383,z20])],[(0,[z59,z1,z2,z268,z3,z4]),(0,[z258,z0,z1,z2,z226,z3]),(0,[z129,z1,z2,z3,z130,z473]),(0,[z0,z1,z2,z1584,z4,z6]),(0,[z0,z1,z2,z1585,z3,z4]),(0,[z0,z1,z2,z3,z4,z1586])],[(0,[z0,z1,z2,z3,z1587,z4]),(0,[z1052,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z447,z107,z6]),(0,[z0,z1,z2,z3,z4,z1588]),(0,[z1589,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z34,z95])],[(0,[z0,z1,z2,z3,z4,z1590]),(0,[z32,z331,z1,z2,z3,z4]),(0,[z33,z0,z1,z357,z3,z4]),(0,[z0,z1,z2,z368,z4,z29]),(0,[z1591,z0,z1,z2,z3,z4]),(0,[z81,z1,z2,z3,z4,z211]),(0,[z1,z2,z595,z15,z3,z4])],[(0,[z722,z0,z1,z2,z123,z4]),(0,[z28,z0,z2,z3,z4,z224])],[(0,[z0,z1,z2,z3,z1592,z6]),(0,[z233,z0,z1,z2,z4,z44])]],
   [[(0,[z28,z0,z1,z2,z3,z4]),(0,[z37,z82,z0,z2,z3,z4]),(0,[z1,z2,z3,z4,z1593,z6]),(0,[z0,z1,z2,z3,z4,z437]),(0,[z0,z1594,z1,z2,z3,z4]),(0,[z1015,z161,z1,z2,z3,z4]),(0,[z933,z248,z0,z1,z2,z4])],[(1,[z1,z2,z3,z736,z6]),(0,[z8,z1,z595,z3,z4,z6])],[(0,[z372,z1,z2,z3,z4,z6]),(0,[z230,z1,z49,z15,z3,z4]),(1,[z1,z2,z905,z4,z6]),(0,[z0,z1,z2,z3,z4,z1595]),(0,[z1,z3,z318,z447,z4,z6]),(0,[z1,z2,z3,z4,z1596,z6])],[(0,[z33,z1,z1470,z2,z3,z4]),(0,[z0,z1,z2,z245,z3,z6]),(0,[z1,z280,z49,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1597]),(0,[z37,z0,z1,z135,z50,z4]),(0,[z0,z1,z2,z3,z4,z1598]),(0,[z0,z1,z2,z15,z368,z4]),(0,[z311,z1,z2,z3,z4,z20]),(0,[z8,z0,z1,z2,z15,z4])],[(0,[z0,z1,z2,z3,z4,z1599]),(0,[z1600,z0,z1,z2,z3,z4]),(0,[z77,z0,z110,z3,z4,z20]),(0,[z30,z131,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1601]),(0,[z1575,z0,z2,z3,z4,z312])],[(0,[z129,z617,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1602]),(0,[z1,z2,z3,z4,z1603,z6]),(0,[z461,z331,z1,z2,z3,z4])],[(0,[z1604,z0,z1,z2,z3,z6]),(0,[z144,z1,z2,z595,z4,z6]),(0,[z43,z33,z0,z2,z3,z4]),(0,[z1605,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1592,z18]),(0,[z1606,z0,z1,z2,z3,z4])],[(0,[z317,z0,z1,z2,z3,z4]),(0,[z33,z2,z405,z49,z3,z4]),(0,[z0,z1,z804,z2,z3,z4]),(0,[z8,z0,z1,z2,z4,z277]),(0,[z0,z2,z1607,z3,z4,z6]),(0,[z0,z138,z2,z3,z4,z18]),(0,[z1,z2,z3,z4,z1593,z18]),(0,[z1322,z1,z2,z3,z4,z6]),(0,[z326,z1,z2,z3,z4,z341]),(0,[z203,z0,z266,z2,z3,z4])],[(0,[z302,z60,z1,z2,z3,z4]),(0,[z1503,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z254,z15,z4]),(0,[z0,z1,z2,z3,z4,z1608]),(0,[z335,z0,z1,z2,z3,z20]),(0,[z248,z36,z0,z1,z4,z6])],[(0,[z87,z1,z2,z584,z4,z6]),(0,[z87,z1,z2,z513,z4,z6]),(0,[z221,z33,z1,z2,z3,z4]),(0,[z1609,z0,z1,z2,z3,z4]),(0,[z372,z1,z2,z3,z4,z18]),(0,[z43,z0,z2,z39,z4,z6]),(0,[z0,z1,z135,z2,z366,z4])],[(0,[z0,z1,z2,z245,z3,z18]),(0,[z0,z1,z2,z3,z4,z1610]),(0,[z28,z0,z1,z2,z368,z4]),(0,[z0,z1,z2,z15,z591,z4])],[(0,[z0,z1,z171,z3,z4,z277]),(0,[z33,z468,z1,z2,z3,z4]),(0,[z37,z8,z0,z1,z90,z4]),(0,[z0,z167,z2,z3,z4,z710]),(0,[z131,z131,z1,z2,z3,z4]),(0,[z982,z1,z2,z3,z4,z20]),(0,[z1611,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1612]),(0,[z0,z1,z2,z1613,z3,z4]),(0,[z144,z1,z2,z122,z4,z6]),(0,[z36,z0,z1,z246,z3,z6]),(0,[z88,z0,z2,z3,z434,z6]),(0,[z0,z1,z2,z15,z78,z4]),(0,[z36,z326,z1,z3,z31,z6]),(0,[z0,z1,z2,z3,z69,z27])],[(0,[z0,z517,z2,z3,z4,z20]),(0,[z0,z1,z2,z1614,z4,z6]),(0,[z0,z2,z3,z4,z694,z18]),(0,[z1,z2,z1615,z3,z4,z6])],[(0,[z258,z1,z71,z2,z3,z6]),(0,[z0,z1,z1616,z2,z3,z4]),(0,[z87,z244,z2,z3,z4,z6]),(0,[z0,z1,z2,z1617,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1618]),(0,[z0,z1,z2,z3,z4,z1619]),(0,[z1620,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z677,z4])]],
   [[(0,[z59,z71,z2,z15,z3,z4]),(0,[z37,z244,z0,z2,z3,z4]),(0,[z87,z1,z2,z590,z4,z6]),(0,[z8,z103,z1,z2,z4,z6]),(0,[z0,z570,z2,z45,z4,z6]),(0,[z0,z1,z1446,z2,z3,z4]),(0,[z0,z1,z1621,z2,z3,z4]),(0,[z0,z1,z2,z1622,z3,z4]),(0,[z0,z1,z102,z15,z3,z9]),(0,[z0,z1,z2,z3,z4,z1623]),(0,[z0,z191,z2,z366,z3,z4])],[(0,[z0,z1,z135,z171,z4,z6]),(0,[z144,z1,z2,z122,z4,z168]),(0,[z37,z0,z2,z3,z4,z224]),(0,[z88,z0,z2,z123,z164,z6]),(0,[z0,z1,z2,z34,z358,z6]),(0,[z0,z1,z102,z3,z9,z20])],[(0,[z558,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1349]),(0,[z0,z1,z2,z15,z4,z393]),(0,[z1624,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1625]),(0,[z43,z0,z2,z45,z4,z6]),(0,[z1,z2,z1453,z78,z4,z6]),(0,[z88,z0,z2,z15,z3,z164]),(0,[z0,z212,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z1626,z4])],[(0,[z37,z0,z1,z2,z3,z4]),(0,[z17,z60,z2,z15,z3,z4]),(0,[z28,z0,z1,z2,z377,z4]),(0,[z0,z1,z2,z1627,z3,z4]),(0,[z0,z1,z2,z3,z4,z1628]),(0,[z37,z372,z1,z2,z3,z4]),(0,[z28,z0,z1,z2,z78,z4])],[(0,[z0,z1,z2,z3,z4,z20]),(0,[z0,z1,z2,z1629,z4,z6]),(0,[z1,z2,z3,z4,z64,z236]),(0,[z230,z131,z1,z2,z3,z4]),(0,[z8,z0,z201,z1,z15,z4]),(0,[z131,z65,z1,z2,z3,z4]),(0,[z0,z1,z2,z1614,z4,z18]),(0,[z56,z0,z1,z299,z3,z4]),(0,[z0,z1,z2,z1630,z3,z4]),(0,[z0,z2,z15,z3,z838,z4])],[(0,[z0,z1,z2,z3,z4,z453]),(1,[z59,z411,z2,z3,z4]),(0,[z1631,z0,z1,z2,z3,z4]),(0,[z0,z178,z2,z3,z4,z18]),(0,[z11,z28,z0,z1,z3,z4])],[(0,[z0,z1632,z1,z2,z3,z4]),(0,[z0,z1,z135,z447,z4,z6]),(0,[z0,z1,z2,z3,z4,z1633]),(0,[z0,z1,z3,z4,z1634,z6]),(0,[z8,z0,z1,z90,z4,z6])],[(0,[z59,z0,z138,z2,z3,z4]),(0,[z302,z101,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1635,z4]),(0,[z381,z0,z1,z2,z3,z126]),(0,[z161,z1,z2,z3,z4,z20]),(0,[z532,z0,z1,z3,z4,z149])],[(0,[z244,z0,z2,z3,z4,z6]),(0,[z0,z1636,z2,z3,z4,z6]),(0,[z287,z33,z0,z2,z39,z4]),(0,[z0,z201,z165,z3,z4,z333])],[(0,[z87,z1,z2,z133,z100,z4]),(0,[z1637,z0,z1,z2,z3,z4]),(0,[z131,z1,z2,z3,z4,z20]),(0,[z0,z1,z576,z3,z4,z75]),(0,[z8,z0,z1,z2,z298,z4]),(0,[z0,z1,z2,z3,z4,z1638]),(0,[z248,z36,z0,z1,z31,z6]),(0,[z248,z0,z2,z4,z224,z6]),(0,[z0,z2,z3,z4,z1639,z6]),(0,[z0,z1,z2,z3,z4,z1640])],[(0,[z0,z1,z2,z3,z4,z1641]),(0,[z33,z1,z2,z3,z4,z638]),(0,[z0,z1,z2,z3,z4,z1642]),(0,[z82,z0,z2,z15,z3,z4])],[(0,[z8,z87,z1,z49,z4,z6]),(0,[z37,z0,z1,z1539,z3,z4]),(0,[z0,z1,z2,z3,z4,z710]),(0,[z143,z0,z1,z2,z3,z297]),(0,[z43,z0,z2,z3,z4,z313]),(0,[z0,z1,z2,z3,z4,z313])],[(0,[z37,z287,z0,z2,z39,z4]),(0,[z335,z0,z1,z2,z3,z398]),(0,[z28,z1,z2,z3,z4,z182]),(0,[z0,z1,z2,z1019,z4,z20]),(0,[z8,z0,z1,z15,z388,z4]),(0,[z0,z1,z2,z3,z780,z4]),(0,[z1,z595,z50,z3,z4,z6])],[(0,[z0,z1,z3,z4,z1634,z18]),(0,[z24,z131,z1,z2,z3,z4]),(0,[z339,z0,z2,z3,z4,z20]),(0,[z311,z1,z2,z3,z4,z149]),(0,[z848,z1,z2,z15,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1643]),(0,[z0,z1,z2,z3,z4,z389]),(0,[z0,z1,z2,z377,z4,z1556]),(0,[z87,z331,z1,z2,z3,z4]),(0,[z144,z1,z2,z122,z4,z195]),(0,[z131,z1,z165,z2,z3,z4]),(0,[z248,z464,z1,z2,z4,z6])],[(1,[z131,z1,z2,z3,z4]),(0,[z244,z0,z2,z3,z4,z18]),(0,[z196,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z1644,z3,z4]),(0,[z0,z1,z2,z3,z4,z1645]),(0,[z1646,z131,z1,z2,z3,z4])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 479) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 479).take 473) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 952).take 463) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1415).take 212) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1627)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [479, 473, 463, 212] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 82).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 82).take 83).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 165).take 79).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 244).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 317).take 86).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 403).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 491).take 21).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [82, 83, 79, 73, 86, 88, 21] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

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

end PEqualNP.Outside.L_meta_83553

theorem PEqualNP.Outside.L_meta_83553 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033216 * 2 ^ 32 + 3934314624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033216 * 2 ^ 32 + 3934314624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83553.solve