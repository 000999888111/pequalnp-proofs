import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92079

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
  Nat.testBit (4008241832 * 2 ^ 32 + 4007706624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x021615ad9c3c3e00#64 ++ 0x80085856b670f0f8#64 ++ 0x463e3fffbc7c7e36#64 ++ 0xbd18f8fffef1f1f8#64 : BitVec 256),
   (0x18cacc628d8d86d0#64 ++ 0x08632b318a36361b#64 ++ 0xb9cfcc63cf8f8fdb#64 ++ 0xfee73f318f3e3e3f#64 : BitVec 256),
   (0xc16170747006db48#64 ++ 0x170585c1d1c01b6d#64 ++ 0xc1f1f07c700fffdf#64 ++ 0xdf07c7c1f1c03fff#64 : BitVec 256),
   (0xec01be8076d00d84#64 ++ 0x23b006fa01db4036#64 ++ 0xfe01ff807ff00fe3#64 ++ 0xeff807fe01ffc03f#64 : BitVec 256),
   (0xf7be00006b6b6002#64 ++ 0x47def80001adad80#64 ++ 0xfffe00007ffff03c#64 ++ 0xf7fff80001ffffc0#64 : BitVec 256),
   (0xfffdeb5b00000001#64 ++ 0x7bfff7ad6c000000#64 ++ 0xffffffff80000000#64 ++ 0xfbfffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0214000000202000 0x0008500000008080 0x4630000030707024 0x0118c00000c1c1c0

def z1 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z2 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z3 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z4 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z5 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z6 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffff80000000 0xfbfffffffe000000

def z7 : W := mkw 0xe734000062626002 0x479cd00001898980 0xfe3000007ff07024 0xe7f8c00001ffc1c0

def z8 : W := mkw 0xc001200000000000 0x0300048000000000 0xc001f00000000000 0xcb0007c000000000

def z9 : W := mkw 0xee15ab0900000000 0x23b856ac24000000 0xfe3fffff80000000 0xfbf8fffffe000000

def z10 : W := mkw 0xee17bfadfefc3f84 0xa3b85efeb7fbf0fe 0xfe3ffffffffc7ff7 0xfff8fffffffff1ff

def z11 : W := mkw 0x000015ad94141e00 0x80000056b6505078 0x00003fff80000e02 0x080000fffe000038

def z12 : W := mkw 0xf5a8000063434002 0x47d6a000018d0d00 0xb9c0000043838008 0x42e70000010e0e00

def z13 : W := mkw 0xffffeb5b0b692003 0x7bffffad6c2da480 0xffffffff8ff00020 0xfbfffffffe3fc000

def z14 : W := mkw 0x0000102410041a00 0x0000004090401068 0x4030307c300c7e16 0x9d00c0c1f0c031f8

def z15 : W := mkw 0xc37775fdfc3eff48 0x970dddd7f7f0fbfd 0xc7fffffffc7fffff 0xff1ffffffff1ffff

def z16 : W := mkw 0xffffeb5b08282001 0x7bffffad6c20a080 0xffffffffbc7c7034 0xfffffffffef1f1c0

def z17 : W := mkw 0x016040740006d248 0x14058101d0001b49 0x01f0007c000ff01c 0x1007c001f0003fc0

def z18 : W := mkw 0x188a8c028d890490 0x08622a300a362412 0x380e0c038f800000 0x20e038300e3e0000

def z19 : W := mkw 0x108a00006b6b6002 0x0442280001adad80 0xb9ce00007ffff03c 0xf6e7380001ffffc0

def z20 : W := mkw 0x0000000000000000 0x0000000000000000 0x40300000300c7014 0x9500c00000c031c0

def z21 : W := mkw 0xfffecc62efefe6d2 0x4ffffb318bbfbf9b 0xffffcc63ffffffff 0xffffff318fffffff

def z22 : W := mkw 0x1bfdeb5b00000001 0x786ff7ad6c000000 0x01ffffff80000000 0x1807fffffe000000

def z23 : W := mkw 0x000214a4fc3eff48 0x8400085293f0fbfd 0x000000007c7fffff 0x0400000001f1ffff

def z24 : W := mkw 0x0214010900000000 0x0008500424000000 0x463e3fff80000000 0xb918f8fffe000000

def z25 : W := mkw 0x13fc415b00000001 0x584ff1056c000000 0x01fe007f80000000 0x1007f801fe000000

def z26 : W := mkw 0x0840cc62848486d0 0x082103318a12121b 0x0001cc6380000fc3 0x080007318e00003f

def z27 : W := mkw 0xe73737bd9c3c3e01 0xf39cdcdef670f0f8 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z28 : W := mkw 0xc375615900000000 0x130dd58564000000 0xc7ffffff80000000 0xfb1ffffffe000000

def z29 : W := mkw 0x08008c0284800490 0x082002300a120012 0x00000c0380000000 0x000000300e000000

def z30 : W := mkw 0xe734000062626002 0x479cd00001898980 0xc7f00000707ff03c 0xd71fc00001c1ffc0

def z31 : W := mkw 0x000014a414141e00 0x0000005290505078 0x46303ffc3c7c7e36 0xbd18c0fff0f1f1f8

def z32 : W := mkw 0x000214807ffb6d86 0x0400085201ffedb6 0x000000007fffffff 0x0400000001ffffff

def z33 : W := mkw 0xee17bf89fef82d84 0xa3b85efe27fbe0b6 0xfe0fff83fff00fe3 0xeff83ffe0fffc03f

def z34 : W := mkw 0xc21735adfc3c3f00 0x83085cd6b7f0f0fc 0xc63ffffffc7c7ff7 0xff18fffffff1f1ff

def z35 : W := mkw 0xc120000060024000 0x0704800001800900 0xc1f00000700ff01c 0xd707c00001c03fc0

def z36 : W := mkw 0x0841eb5b00000001 0x382107ad6c000000 0x0001ffff80000000 0x080007fffe000000

def z37 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x81c1c000700fffdf 0x4607070001c03fff

def z38 : W := mkw 0xd9ebfc76fd8fdfd8 0x1f67aff1dbf63f7f 0xf9fffc7fff8fffdf 0xffe7fff1fffe3fff

def z39 : W := mkw 0x11ea4076890fd258 0x1c47a901da243f49 0x01fe007f800ff01c 0x1007f801fe003fc0

def z40 : W := mkw 0xe56172f47256db4c 0x379585cbd1c95b6d 0xc7f1f3fc707fffff 0xdf1fc7cff1c1ffff

def z41 : W := mkw 0xfffdefdb06d00485 0x7bfff7bf6c1b4012 0xffffffff8ff00020 0xfbfffffffe3fc000

def z42 : W := mkw 0x000210247b6ffb4a 0x0400084091edbfed 0x000000007fffffff 0x0400000001ffffff

def z43 : W := mkw 0x188a8c228d8d0690 0x08622a308a36341a 0x380e0c638f8c0e12 0xbce038318e3e3038

def z44 : W := mkw 0xef35ab1900000001 0x73bcd6ac64000000 0xfe31ff9c00000000 0xebf8c7fe70000000

def z45 : W := mkw 0x10ca4062890d8250 0x084329018a243609 0x01ce0063800f8018 0x100738018e003e00

def z46 : W := mkw 0xe401328072500904 0x239004ca01c94024 0x4600338030700020 0x011800ce00c1c000

def z47 : W := mkw 0x0001300010000900 0x000004c000400024 0x0001f00000000fc3 0x080007c00000003f

def z48 : W := mkw 0x0041707410049b48 0x100105c1d040126d 0x0001f07c00000fc3 0x080007c1f000003f

def z49 : W := mkw 0x369e00000b692002 0x40da7800002da480 0x3e0e00000ff00020 0x20f83800003fc000

def z50 : W := mkw 0xf7be00000b692002 0x43def800002da480 0xfffe00000ff00020 0xf3fff800003fc000

def z51 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xbfcfcf8380000000 0x62ff3f3e0e000000

def z52 : W := mkw 0x00020020890d8250 0x0000080082243609 0x00000000000f8018 0x0000000000003e00

def z53 : W := mkw 0x10ca4062890d8250 0x084329018a243609 0x81cfc063c00f8fdb 0xde073f018f003e3f

def z54 : W := mkw 0x18c8cc62848486d0 0x086323318a12121b 0xb9cfcc6380000fc3 0xfae73f318e00003f

def z55 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xfff1f39c00000000 0x43ffc7ce70000000

def z56 : W := mkw 0xc375717d7006db48 0x170dd5c5f5c01b6d 0xc7fffffff00fffdf 0xff1fffffffc03fff

def z57 : W := mkw 0x108a000009090000 0x0042280000242400 0xb9ce00004f8f8018 0xf6e73800013e3e00

def z58 : W := mkw 0xf7bf23196b6b6003 0x77defc8c65adad80 0xfffe339c7ffff03c 0xf7fff8ce71ffffc0

def z59 : W := mkw 0xf7ff70747b6ffb4a 0x57dffdc1d1edbfed 0xfffff07c7fffffff 0xffffffc1f1ffffff

def z60 : W := mkw 0xfffffffffefc3f85 0xfbfffffffffbf0fe 0xfffffffffffc7ff7 0xfffffffffffff1ff

def z61 : W := mkw 0xf7be15ad9c3c3e00 0xc3def856b670f0f8 0xfffe3fffbc7c7e36 0xfffff8fffef1f1f8

def z62 : W := mkw 0x0000102410041a00 0x0000004090401068 0x0000307c00000e02 0x080000c1f0000038

def z63 : W := mkw 0xfde9ea5200000001 0x7bf7a7a948000000 0xb9c1c00000000000 0x42e7070000000000

def z64 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9c1c0004f8f8fdb 0x46e70700013e3e3f

def z65 : W := mkw 0x000214249c0c1e00 0x0000085092703078 0x403e3c7fbc0c7e16 0xbd00f8f1fef031f8

def z66 : W := mkw 0xffffef7befefe6d3 0x7fffffbdefbfbf9b 0xffffffffffffffff 0xffffffffffffffff

def z67 : W := mkw 0x00020420efefe6d2 0x0400081083bfbf9b 0x000000007fffffff 0x0400000001ffffff

def z68 : W := mkw 0x000200006b6b6002 0x0400080001adad80 0x000000007ffff03c 0x0400000001ffffc0

def z69 : W := mkw 0x0214018900302000 0x800850062400c080 0x0600038000700020 0x0018000e0001c000

def z70 : W := mkw 0x2e168f898ef82484 0xa0b85a3e263be092 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z71 : W := mkw 0x021605898c382400 0x800858162630e090 0x463e0f83bc7c7034 0xb518f83e0ef1f1c0

def z72 : W := mkw 0xfde9ea5263434003 0x7ff7a7a9498d0d00 0xb9c1c00043838008 0x42e70700010e0e00

def z73 : W := mkw 0x1a9e8d8b8db92490 0x886a7a362e36e492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z74 : W := mkw 0xf7bc000062626002 0x47def00001898980 0xfffe000030707024 0xf3fff80000c1c1c0

def z75 : W := mkw 0xd9ebec728d8d86d0 0x1b67afb1ca36361b 0xf9fffc7fcf8f8fdb 0xffe7fff1ff3e3e3f

def z76 : W := mkw 0x0040506410049a40 0x0001014190401269 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z77 : W := mkw 0x1adeddef9dbdbed0 0x886b7b77be76f6fb 0xffffffffffffffff 0xffffffffffffffff

def z78 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x000000003c7c7e36 0x0400000000f1f1f8

def z79 : W := mkw 0x0801be8014900d84 0x202006fa00524036 0x0001ff8000000fc3 0x080007fe0000003f

def z80 : W := mkw 0xf7bc000000000000 0x43def00000000000 0xfffe000000000000 0xf3fff80000000000

def z81 : W := mkw 0xe401220062400104 0x2390048801890004 0x0000000000000000 0x0000000000000000

def z82 : W := mkw 0x1088000001010000 0x0042200000040400 0xb9c0000043838008 0x42e70000010e0e00

def z83 : W := mkw 0x00000000018180d0 0x0000000000060603 0x00000000438381c9 0x00000000010e0e07

def z84 : W := mkw 0x016040740006d248 0x14058101d0001b49 0x81f1c07c400fffdf 0xde07c701f1003fff

def z85 : W := mkw 0xfde8c84263c3c0d2 0x4ff7a321098f0f03 0xb9c1c000438381c9 0x42e70700010e0e07

def z86 : W := mkw 0x0001231900000001 0x3000048c64000000 0x0000339c00000000 0x000000ce70000000

def z87 : W := mkw 0xe734000062626002 0x479cd00001898980 0x4630000030707024 0x0118c00000c1c1c0

def z88 : W := mkw 0x18c8c86200048240 0x0863232188001209 0xb9cfcc63c00f8fdb 0xfee73f318f003e3f

def z89 : W := mkw 0x0216010908282000 0x000858042420a080 0x463e3fffbc7c7034 0xbd18f8fffef1f1c0

def z90 : W := mkw 0xffffeb5b6b6b6003 0x7fffffad6dadad80 0xfffffffffffff03c 0xffffffffffffffc0

def z91 : W := mkw 0xc16160706006c348 0x17058581c1801b0d 0x81c1c060400f8fdb 0xde07070181003e3f

def z92 : W := mkw 0xf7be118d7b7b7802 0xc7def84635edede0 0xfffe339c7ffff03c 0xf7fff8ce71ffffc0

def z93 : W := mkw 0x2c009e8016d00c84 0x20b0027a005b4032 0x7e003f803ff00e22 0xadf800fe00ffc038

def z94 : W := mkw 0xc16174f476d6dfcc 0x170585d3d1db5b7f 0xc1f1f07c7fffffff 0xdf07c7c1f1ffffff

def z95 : W := mkw 0x016050741006da48 0x14058141d0401b69 0x41f0307c300ffe1e 0x9d07c0c1f0c03ff8

def z96 : W := mkw 0xe400000062400000 0x0390000001890000 0xb800000043800000 0x42e00000010e0000

def z97 : W := mkw 0x0842cc628c8c86d0 0x08210b318a32321b 0x000fcc638c0c0fd3 0xbc003f318e30303f

def z98 : W := mkw 0x0040406000048240 0x0001010180001209 0x81c1c060400f8fdb 0xde07070181003e3f

def z99 : W := mkw 0xed61fef476d6dfcc 0x37b587fbd1db5b7f 0xfff1fffc7fffffff 0xffffc7fff1ffffff

def z100 : W := mkw 0xc161605000000000 0x1305858140000000 0xc1f1f07c00000000 0xdb07c7c1f0000000

def z101 : W := mkw 0xec01aa0062c00184 0x23b006a8018b0006 0xfe01c0007ff001e1 0xe7f8070001ffc007

def z102 : W := mkw 0x0000000000000000 0x0000000000000000 0x81c00000400f8018 0xd607000001003e00

def z103 : W := mkw 0xc121201000000000 0x1304848040000000 0x4030301c00000000 0x0100c0c070000000

def z104 : W := mkw 0xfffffef47fffffce 0x77fffffbd1ffffff 0xfffffffc7fffffff 0xfffffffff1ffffff

def z105 : W := mkw 0xf7be14807f7b6c02 0x47def85201fdedb0 0xfffe3f807ffffe3e 0xfffff8fe01fffff8

def z106 : W := mkw 0x000214a4ff7f7e02 0x8400085293fdfdf8 0x000000007ffffe3e 0x0400000001fffff8

def z107 : W := mkw 0xf7be15adff7f7e02 0xc7def856b7fdfdf8 0xfffe3ffffffffe3e 0xfffff8fffffffff8

def z108 : W := mkw 0x1bfecd7b8d8d86d1 0x586ffb35ee36361b 0xb9ffcc7fcf8f8fdb 0xfee7ff31ff3e3e3f

def z109 : W := mkw 0x0216010988282000 0x800858042620a080 0x000e000380000000 0x000038000e000000

def z110 : W := mkw 0xfffdeb5b6002c149 0x7ffff7ad6d800b05 0xffffffffc00381c9 0xfbffffffff000e07

def z111 : W := mkw 0x0000000000000000 0x0000000000000000 0x46003f8000000000 0xa91800fe00000000

def z112 : W := mkw 0x0216000008282000 0x000858000020a080 0x463e00003c7c7034 0xb518f80000f1f1c0

def z113 : W := mkw 0x08008b0b00000001 0x2820022c2c000000 0x00000f8380000000 0x0000003e0e000000

def z114 : W := mkw 0x016170741006db48 0x140585c1d0401b6d 0x01f1f07c000fffdf 0x1807c7c1f0003fff

def z115 : W := mkw 0xe400000062400000 0x0390000001890000 0xfe0000007ff00020 0xe7f8000001ffc000

def z116 : W := mkw 0x12de416f892db250 0x884b7905be24b6c9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z117 : W := mkw 0xffffffff9c3c3e01 0xfbfffffffe70f0f8 0xffffffffbc7c7e36 0xfffffffffef1f1f8

def z118 : W := mkw 0x0841fc7694849fd8 0x182107f1da52127f 0x0001fc7f80000fc3 0x080007f1fe00003f

def z119 : W := mkw 0x000204208d8d86d0 0x000008108236361b 0x000000004f8f8fdb 0x04000000013e3e3f

def z120 : W := mkw 0xe735231900000001 0x739cd48c64000000 0x4630339c00000000 0x0118c0ce70000000

def z121 : W := mkw 0xfe9fbe807ff92d86 0x63fa7efa01ffe4b6 0xfe0fff807ff00fe3 0xeff83ffe01ffc03f

def z122 : W := mkw 0x2c008e8006d00484 0x20b0023a001b4012 0x3e000f800ff00020 0x20f8003e003fc000

def z123 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x060e3fff8c700e22 0x281838fffe31c038

def z124 : W := mkw 0xffffeb5b092b6003 0x7fffffad6c24ad80 0xffffffff800ff01c 0xfbfffffffe003fc0

def z125 : W := mkw 0xc001300070000900 0x030004c001c00024 0xc001f00070000fc3 0xcf0007c001c0003f

def z126 : W := mkw 0xec01aa0000000000 0x23b006a800000000 0xfe01ff8000000000 0xebf807fe00000000

def z127 : W := mkw 0x3edccb4b00000001 0x68fb732d2c000000 0xbfcfcfe380000000 0xfaff3f3f8e000000

def z128 : W := mkw 0xfffdeb5b62400001 0x7bfff7ad6d890000 0xfffffffffff00020 0xffffffffffffc000

def z129 : W := mkw 0x0801be8014900d84 0x202006fa00524036 0x4601ff803c700fe3 0xad1807fe00f1c03f

def z130 : W := mkw 0x08008c0004800480 0x0020023000120012 0x38000c000f800000 0x20e00030003e0000

def z131 : W := mkw 0x18c9eb5b00000001 0x386327ad6c000000 0xb9cfffff80000000 0xfae73ffffe000000

def z132 : W := mkw 0x0841fef414949fcc 0x302107fbd052527f 0x0001fffc00000fc3 0x080007fff000003f

def z133 : W := mkw 0x2c01be8016d00d84 0x20b006fa005b4036 0x3e01ff800ff00fe3 0x28f807fe003fc03f

def z134 : W := mkw 0x000215ad9c1c1e00 0x80000856b6707078 0x000e3fff8c0c0e12 0xbc0038fffe303038

def z135 : W := mkw 0x0041605000000000 0x1001058140000000 0x0001f07c00000000 0x080007c1f0000000

def z136 : W := mkw 0xec01aa0062c00184 0x23b006a8018b0006 0xb801c000438001c1 0x42e00700010e0007

def z137 : W := mkw 0xec03bea0fedc0f84 0x23b00efa83fb703e 0xfe0fffe3fffc0ff3 0xfff83fff8ffff03f

def z138 : W := mkw 0x0000108410303800 0x800000421040c0e0 0x0000000030707024 0x0000000000c1c1c0

def z139 : W := mkw 0x021605898c382400 0x800858162630e090 0x060e0f838c700020 0x2018383e0e31c000

def z140 : W := mkw 0xc16160506002c148 0x1705858141800b05 0x81c1c000400381c9 0x4207070001000e07

def z141 : W := mkw 0x0000148014100c00 0x0000005200504030 0x46003f803c700e22 0xad1800fe00f1c038

def z142 : W := mkw 0x3e9c8b0b00000001 0x68fa722c2c000000 0x3e0e0f8380000000 0x20f8383e0e000000

def z143 : W := mkw 0xe401300072400900 0x039004c001c90024 0xfe01f0007ff00fe3 0xeff807c001ffc03f

def z144 : W := mkw 0x0801bfad94941f84 0xa02006feb652507e 0x0001ffff80000fc3 0x080007fffe00003f

def z145 : W := mkw 0x1adeddef9c3c3e00 0x886b7b77be70f0f8 0xffffffffbc7c7e36 0xfffffffffef1f1f8

def z146 : W := mkw 0x025775fd9c3cbf48 0x90095dd7f670f2fd 0x463fffffbc7c7ff7 0xbd18fffffef1f1ff

def z147 : W := mkw 0xc16160740006d248 0x17058581d0001b49 0xc1f1f07c000ff01c 0xdb07c7c1f0003fc0

def z148 : W := mkw 0x369e05898f792402 0xc0da7816263de490 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z149 : W := mkw 0xec01bfadf6d41f84 0xa3b006feb7db507e 0xfe01fffffff00fe3 0xeff807ffffffc03f

def z150 : W := mkw 0xfccbfee2ffdd8fd4 0x2bf32ffb8bff763f 0xffcfffe3ffff8ffb 0xffff3fff8ffffe3f

def z151 : W := mkw 0xe61737adfe7c3f04 0xa3985cdeb7f9f0fc 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z152 : W := mkw 0x129c010b00000001 0x484a70042c000000 0x000e000380000000 0x000038000e000000

def z153 : W := mkw 0x10ca4060090d8240 0x0043290180243609 0xb9cfc0604f8f8fdb 0xfee73f01813e3e3f

def z154 : W := mkw 0xec41eb5b00000001 0x3bb107ad6c000000 0xfe01ffff80000000 0xebf807fffe000000

def z155 : W := mkw 0x1adecd6f8dadb6d0 0x886b7b35be36b6db 0xb9ffcc7fcf8fffdf 0xfee7ff31ff3e3fff

def z156 : W := mkw 0xc16160506002c148 0x1705858141800b05 0xc1f1c000700ff1dd 0xd707c70001c03fc7

def z157 : W := mkw 0x0214010900000000 0x0008500424000000 0x003e007f80000000 0x1000f801fe000000

def z158 : W := mkw 0xf7bd231900000001 0x73def48c64000000 0xfffe339c00000000 0xf3fff8ce70000000

def z159 : W := mkw 0xed61ea5000000000 0x33b587a940000000 0xfff1fffc00000000 0xfbffc7fff0000000

def z160 : W := mkw 0x0000048004100400 0x0000001200104010 0x06000f800c700020 0x2018003e0031c000

def z161 : W := mkw 0x18cac842098980d0 0x08632b2108262603 0xb9cfc0004f8f81d9 0xf6e73f00013e3e07

def z162 : W := mkw 0x0214118d10303800 0x800850463440c0e0 0x4630339c30707024 0x0118c0ce70c1c1c0

def z163 : W := mkw 0xc161705470025908 0x170585c151c00964 0xc1f1f07c30007004 0xdb07c7c1f0c001c0

def z164 : W := mkw 0xe73530147262790a 0x579cd4c051c989e4 0x4630301c30707024 0x0118c0c070c1c1c0

def z165 : W := mkw 0x000010247006db48 0x0400004091c01b6d 0x00000000700fffdf 0x0400000001c03fff

def z166 : W := mkw 0x0000148076d00d84 0x0000005201db4036 0x000000007ff00fe3 0x0400000001ffc03f

def z167 : W := mkw 0xc3360000682a6000 0x070cd80001a0a980 0xc7fe00007c7ff03c 0xf71ff80001f1ffc0

def z168 : W := mkw 0xed61ea5062c2c1cc 0x37b587a9418b0b07 0xb9c1c000438381c9 0x42e70700010e0e07

def z169 : W := mkw 0xc121301470025908 0x170484c051c00964 0x4030301c30007004 0x0100c0c070c001c0

def z170 : W := mkw 0x0000002000048240 0x0000000080001209 0x00000000400f8fdb 0x0400000001003e3f

def z171 : W := mkw 0x0000000000000000 0x0000000000000000 0xb80000004f800000 0xe6e00000013e0000

def z172 : W := mkw 0xf7fe40746b6ff24a 0x57dff901d1adbfc9 0xfffe007c7ffff03c 0xf7fff801f1ffffc0

def z173 : W := mkw 0x0000000060024000 0x0400000001800900 0x00000000700ff01c 0x0400000001c03fc0

def z174 : W := mkw 0xc37775fd9c3c3e00 0x930dddd7f670f0f8 0xc7ffffffbc7c7e36 0xff1ffffffef1f1f8

def z175 : W := mkw 0x0840ddef94949ed0 0x88210377be52527b 0x0001ffff80000fc3 0x080007fffe00003f

def z176 : W := mkw 0x12de55ef9d3dbe50 0x884b7957be74f6f9 0x47fe3fffbc7ffe3e 0xbd1ff8fffef1fff8

def z177 : W := mkw 0x3ccacee28fdd86d4 0x28f32b3b8a3f761b 0xbfcfcfe3cfff8ffb 0xfeff3f3f8f3ffe3f

def z178 : W := mkw 0x0216012d882c3200 0x80085804b620b0c8 0x003e007f800c7014 0x1000f801fe0031c0

def z179 : W := mkw 0x00020024882c3200 0x800008009220b0c8 0x00000000000c7014 0x00000000000031c0

def z180 : W := mkw 0x0002000008282000 0x000008000020a080 0x000000003c7c7034 0x0400000000f1f1c0

def z181 : W := mkw 0xf7bc010900000000 0x43def00424000000 0xfffe3fff80000000 0xfbfff8fffe000000

def z182 : W := mkw 0x13fe4062892fe252 0x4c4ff9018a24bf89 0x01fe0063800ff01c 0x1007f8018e003fc0

def z183 : W := mkw 0xe734000000000000 0x439cd00000000000 0x4630000000000000 0x0118c00000000000

def z184 : W := mkw 0xfffdfb7f7006db49 0x7ffff7edfdc01b6d 0xfffffffff00fffdf 0xffffffffffc03fff

def z185 : W := mkw 0x18c8c842018180d0 0x0863232108060603 0xb9c1c000438381c9 0x42e70700010e0e07

def z186 : W := mkw 0xffffef7b8d8d86d1 0x7bffffbdee36361b 0xffffffffcf8f8fdb 0xffffffffff3e3e3f

def z187 : W := mkw 0x0840cc62848486d0 0x082103318a12121b 0xb801cc63cf800fc3 0xeee007318f3e003f

def z188 : W := mkw 0xc041707470049b48 0x130105c1d1c0126d 0xc001f07c70000fc3 0xcf0007c1f1c0003f

def z189 : W := mkw 0xfffdffdb14100c01 0x7bfff7ff6c504030 0xffffffffbc700e22 0xfffffffffef1c038

def z190 : W := mkw 0xffbdab1b00000001 0x7bfef6ac6c000000 0x7e3e3f9f80000000 0x21f8f8fe7e000000

def z191 : W := mkw 0xfffffee2ffffefd6 0x6ffffffb8bffffbf 0xffffffe3ffffffff 0xffffffff8fffffff

def z192 : W := mkw 0x0841fb7f10049b49 0x382107edfc40126d 0x0001ffff80000fc3 0x080007fffe00003f

def z193 : W := mkw 0xe56170747246db48 0x179585c1d1c91b6d 0xfff1f07c7fffffff 0xffffc7c1f1ffffff

def z194 : W := mkw 0x0801aa0000000000 0x202006a800000000 0x0001ff8000000000 0x080007fe00000000

def z195 : W := mkw 0x000204008c080400 0x0000081002302010 0x000e0c038c000000 0x200038300e300000

def z196 : W := mkw 0x13fc415b00000001 0x584ff1056c000000 0x47fe3fff80000000 0xb91ff8fffe000000

def z197 : W := mkw 0xf48a00006b490000 0x03d2280001ad2400 0xffce00007fff8038 0xf7ff380001fffe00

def z198 : W := mkw 0xd9e9f8767006db48 0x1f67a7e1d9c01b6d 0xf9fffc7ff00fffdf 0xffe7fff1ffc03fff

def z199 : W := mkw 0x18c8c84200000000 0x0863232108000000 0xb9cfcc6380000000 0xfae73f318e000000

def z200 : W := mkw 0xf7ff60506b6be14a 0x57dffd8141adaf85 0xffffc0007ffff1fd 0xf7ffff0001ffffc7

def z201 : W := mkw 0xf69e00006b692002 0x43da780001ada480 0xfe0e00007ff00020 0xe7f8380001ffc000

def z202 : W := mkw 0xfffffb7f7b6ffb4b 0x7fffffedfdedbfed 0xffffffffffffffff 0xffffffffffffffff

def z203 : W := mkw 0x3e9e9faf9c3c3e01 0xe8fa7a7ebe70f0f8 0x7e3e3fffbc7c7e36 0xbdf8f8fffef1f1f8

def z204 : W := mkw 0xf7bc000062400000 0x43def00001890000 0xfffe00007ff00020 0xf7fff80001ffc000

def z205 : W := mkw 0xffbfbe807ffb6d86 0x67fefefa01ffedb6 0xffffff807fffffff 0xfffffffe01ffffff

def z206 : W := mkw 0x0040406000048240 0x0001010180001209 0x0001c06000000fc3 0x080007018000003f

def z207 : W := mkw 0x0214118d10303800 0x800850463440c0e0 0x463e3fffb0707024 0xb918f8fffec1c1c0

def z208 : W := mkw 0xc00130247006db48 0x070004c091c01b6d 0xc001f000700fffdf 0xcf0007c001c03fff

def z209 : W := mkw 0xee17be807ef82d84 0x23b85efa01fbe0b6 0xfe3fff807ffc7ff7 0xfff8fffe01fff1ff

def z210 : W := mkw 0xf7fe415b6b6b6003 0x5fdff9056dadad80 0xfffe007ffffff03c 0xf7fff801ffffffc0

def z211 : W := mkw 0x016040500002c048 0x1405810140000b01 0x01c0000000038008 0x0007000000000e00

def z212 : W := mkw 0x0000148014100c00 0x0000005200504030 0x000000003c700e22 0x0400000000f1c038

def z213 : W := mkw 0x000014a494141e00 0x8000005292505078 0x0000000000000e02 0x0000000000000038

def z214 : W := mkw 0xf7bf30147b6b790a 0x57defcc051edade4 0xfffe301c7ffff03c 0xf7fff8c071ffffc0

def z215 : W := mkw 0xc16040606006c240 0x0705810181801b09 0xc1f1c060700fffdf 0xdf07c70181c03fff

def z216 : W := mkw 0xfffdffdb76d00d85 0x7bfff7ff6ddb4036 0xfffffffffff00fe3 0xffffffffffffc03f

def z217 : W := mkw 0x0841ffdb14900d85 0x382107ff6c524036 0x0001ffff80000fc3 0x080007fffe00003f

def z218 : W := mkw 0xc120000060024000 0x0704800001800900 0x81c0000040038008 0x4207000001000e00

def z219 : W := mkw 0xf7bc000060024000 0x47def00001800900 0xfffe0000700ff01c 0xf7fff80001c03fc0

def z220 : W := mkw 0xe735231900000001 0x739cd48c64000000 0x463e3fff80000000 0xb918f8fffe000000

def z221 : W := mkw 0xc000000060000000 0x0300000001800000 0xc000000070000000 0xc700000001c00000

def z222 : W := mkw 0x000204208c0c0600 0x0000081082303018 0x000e0c638c0c0e12 0xbc0038318e303038

def z223 : W := mkw 0x129e000009292000 0x004a78000024a480 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z224 : W := mkw 0x000214a4fefc3f84 0x8000085293fbf0fe 0x000000007ffc7ff7 0x0400000001fff1ff

def z225 : W := mkw 0xc16170507002c948 0x170585c141c00b25 0xc1c1f00070038fcb 0xcf0707c001c00e3f

def z226 : W := mkw 0x0000100070000900 0x0000004001c00024 0x0000000070000fc3 0x0400000001c0003f

def z227 : W := mkw 0xfffdffff76d6dfcd 0x7ffff7fffddb5b7f 0xffffffffffffffff 0xffffffffffffffff

def z228 : W := mkw 0x021415ad94343e00 0x80085056b650d0f8 0x46303fffb0707e26 0x0918c0fffec1c1f8

def z229 : W := mkw 0xfffdeb5b018180d1 0x7bfff7ad6c060603 0xffffffffc38381c9 0xfbffffffff0e0e07

def z230 : W := mkw 0x3e9e8f8b8c382401 0xe8fa7a3e2e30e090 0x3e0e0f838c700020 0x20f8383e0e31c000

def z231 : W := mkw 0xfdebfef6ffdfdfdc 0x3ff7affbdbff7f7f 0xffffffffffffffff 0xffffffffffffffff

def z232 : W := mkw 0xec03bea4fefc3f84 0xa3b00efa93fbf0fe 0xfe01ff807ffc7ff7 0xeff807fe01fff1ff

def z233 : W := mkw 0x0216118d18383800 0x800858463460e0e0 0x463e339c3c7c7034 0xb518f8ce70f1f1c0

def z234 : W := mkw 0x369c000000000000 0x40da700000000000 0x3e0e000000000000 0x20f8380000000000

def z235 : W := mkw 0x0000000062400000 0x0000000001890000 0x000000007ff00020 0x0400000001ffc000

def z236 : W := mkw 0xfffcc84200000000 0x4bfff32108000000 0xffffcc6380000000 0xfbffff318e000000

def z237 : W := mkw 0x021615ad9dbdbed0 0x80085856b676f6fb 0x463e3fffffffffff 0xbd18f8ffffffffff

def z238 : W := mkw 0x000015ad94141e00 0x80000056b6505078 0x40303fffb00c7e16 0x9d00c0fffec031f8

def z239 : W := mkw 0x0216012d882c3200 0x80085804b620b0c8 0x463e3fff800c7014 0xb918f8fffe0031c0

def z240 : W := mkw 0xc16174f47416df48 0x170585d3d1d05b7d 0xc7f1fffc7c7fffff 0xff1fc7fff1f1ffff

def z241 : W := mkw 0xfccbee62efcd87d4 0x2bf32fb98bbf361f 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z242 : W := mkw 0xfdebee728d8d86d1 0x7bf7afb9ca36361b 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z243 : W := mkw 0xc121201060024108 0x1704848041800904 0x0000000000000000 0x0000000000000000

def z244 : W := mkw 0xfde9ea5200000001 0x7bf7a7a948000000 0xffc1ff8000000000 0xebff07fe00000000

def z245 : W := mkw 0x000204208c0c0600 0x0000081082303018 0x000000000c0c0e12 0x0400000000303038

def z246 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0x4601ff8030700fe3 0x091807fe00c1c03f

def z247 : W := mkw 0xd3be0000692b6002 0x474ef80001a4ad80 0xc1fe0000700ff01c 0xd707f80001c03fc0

def z248 : W := mkw 0xfccbee628d8d86d0 0x2bf32fb98a36361b 0xffcfffe3cf8f8fdb 0xffff3fff8f3e3e3f

def z249 : W := mkw 0xec01be8014100c00 0x23b006fa00504030 0xfe01ff803c700e22 0xeff807fe00f1c038

def z250 : W := mkw 0x0000000062626002 0x0400000001898980 0x0000000030707024 0x0000000000c1c1c0

def z251 : W := mkw 0xfe9dbf8b76d00d85 0x6bfa76fe2ddb4036 0xfe0fff83fff00fe3 0xeff83ffe0fffc03f

def z252 : W := mkw 0x3e9c8b0b00000001 0x68fa722c2c000000 0x7e3e3fff80000000 0xb9f8f8fffe000000

def z253 : W := mkw 0xfda9be8077d34d86 0x67f6a6fa01df4d36 0xffc1ff807ff38feb 0xefff07fe01ffce3f

def z254 : W := mkw 0x1adecd6b8d8d86d0 0x086b7b35ae36361b 0xffffffffcf8f8fdb 0xffffffffff3e3e3f

def z255 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x4630339c3c7c7e36 0x0518c0ce70f1f1f8

def z256 : W := mkw 0x13fe55ff9c3c3e01 0xd84ff957fe70f0f8 0x47fe3fffbc7c7e36 0xbd1ff8fffef1f1f8

def z257 : W := mkw 0x2c008e8006d00484 0x20b0023a001b4012 0xbe01cf804ff00fe3 0xeef8073e013fc03f

def z258 : W := mkw 0xe400000062400000 0x0390000001890000 0x4600000030700020 0x0118000000c1c000

def z259 : W := mkw 0xe735331d70025909 0x779cd4cc75c00964 0x4630339c30007004 0x0118c0ce70c001c0

def z260 : W := mkw 0xf7be10247b6ffb4a 0x47def84091edbfed 0xfffe00007fffffff 0xf7fff80001ffffff

def z261 : W := mkw 0x0a17bfad9cbc3f84 0xa0285efeb672f0fe 0x463fffffbc7c7ff7 0xbd18fffffef1f1ff

def z262 : W := mkw 0xffffeb5b09090001 0x7bffffad6c242400 0xffffffffcf8f8018 0xffffffffff3e3e00

def z263 : W := mkw 0x0840c84200000000 0x0821032108000000 0x0001cc6380000000 0x080007318e000000

def z264 : W := mkw 0x13be0000092b6002 0x444ef8000024ad80 0x01fe0000000ff01c 0x1007f80000003fc0

def z265 : W := mkw 0x08008c0004800480 0x0020023000120012 0xb801cc004f800fc3 0xeee00730013e003f

def z266 : W := mkw 0xc12130347006db48 0x170484c0d1c01b6d 0x4030301c700fffdf 0x0500c0c071c03fff

def z267 : W := mkw 0x021605ad8c3c3600 0x80085816b630f0d8 0x063e0fff8c7c7034 0x3018f83ffe31f1c0

def z268 : W := mkw 0x18cbfc769d8d9fd8 0x18632ff1da76367f 0xb9cffc7fcf8f8fdb 0xfee73ff1ff3e3e3f

def z269 : W := mkw 0x08009c8014900c80 0x0020027200524032 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z270 : W := mkw 0x0214010d00203000 0x80085004340080c0 0x0030001c00007004 0x0000c000700001c0

def z271 : W := mkw 0x0216000008282000 0x000858000020a080 0x003e0000000c7014 0x1000f800000031c0

def z272 : W := mkw 0xf5e970747347db4a 0x57d7a5c1d1cd1f6d 0xf9f1f07c738fffdf 0xdfe7c7c1f1ce3fff

def z273 : W := mkw 0xfedfffeffffdbfd4 0xabfb7fffbffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z274 : W := mkw 0xec01ae8006d00484 0x23b006ba001b4012 0xfe01ff800ff00020 0xebf807fe003fc000

def z275 : W := mkw 0x3e9e8f0b8d890491 0x68fa7a3c2e362412 0x3e0e0f838f800000 0x20f8383e0e3e0000

def z276 : W := mkw 0xec01bea476d41f84 0x23b006fa91db507e 0xfe31fffc7ffc7ff7 0xfff8c7fff1fff1ff

def z277 : W := mkw 0xed21be9476d25d8c 0x37b486fa51db4976 0xfe31ff9c7ff07fe7 0xeff8c7fe71ffc1ff

def z278 : W := mkw 0xf7fd605000000000 0x53dff58140000000 0xfffff07c00000000 0xfbffffc1f0000000

def z279 : W := mkw 0xec01bea476d6dfcc 0x27b006fa91db5b7f 0xfe01ff807fffffff 0xeff807fe01ffffff

def z280 : W := mkw 0x10ca4062890d8250 0x084329018a243609 0xb9ce0063cf8f8018 0xf6e738018f3e3e00

def z281 : W := mkw 0xf7be01096b6b6002 0x47def80425adad80 0xfffe3ffffffff03c 0xfffff8ffffffffc0

def z282 : W := mkw 0xc801bc0074800d80 0x032006f001d20036 0xf801fc007f800fc3 0xefe007f001fe003f

def z283 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x003e007fbc7c7e36 0x1400f801fef1f1f8

def z284 : W := mkw 0xfffdeb5b62626003 0x7ffff7ad6d898980 0xffffffffb0707024 0xfbfffffffec1c1c0

def z285 : W := mkw 0xffbe8e806ffb6486 0x67fefa3a01bfed92 0xfffe0f807ffff03c 0xf7fff83e01ffffc0

def z286 : W := mkw 0xec01aa0062c00184 0x23b006a8018b0006 0xfe01ff80438001c1 0xebf807fe010e0007

def z287 : W := mkw 0x2c009e8076d00d84 0x20b0027a01db4036 0x3e000f807ff00fe3 0x24f8003e01ffc03f

def z288 : W := mkw 0x00020020880c0200 0x0000080082203008 0x000e0063800c0010 0x100038018e003000

def z289 : W := mkw 0x0000012d80041200 0x80000004b6001048 0x0000007f80000000 0x00000001fe000000

def z290 : W := mkw 0x0a55eb5b00000001 0x382957ad6c000000 0x463fffff80000000 0xb918fffffe000000

def z291 : W := mkw 0xfffdffdb14900d85 0x7bfff7ff6c524036 0xffffffff80000fc3 0xfbfffffffe00003f

def z292 : W := mkw 0xffffff7ffd8fdfd9 0x7ffffffdfff63f7f 0xffffffffff8fffdf 0xfffffffffffe3fff

def z293 : W := mkw 0x0002000009090000 0x0000080000242400 0x000000004f8f8018 0x04000000013e3e00

def z294 : W := mkw 0x18c8c862018582d0 0x086323218806160b 0xb9c1c060438f8fdb 0xdee70701810e3e3f

def z295 : W := mkw 0xe401368076d00d84 0x239004da01db4036 0x460033807ff00fe3 0x051800ce01ffc03f

def z296 : W := mkw 0xe73600006a6a6002 0x479cd80001a9a980 0x463e00003c7c7034 0xb518f80000f1f1c0

def z297 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0x47fe0000307ff03c 0x111ff80000c1ffc0

def z298 : W := mkw 0xc16040746006d248 0x17058101d1801b49 0xc1f0007c700ff01c 0xd707c001f1c03fc0

def z299 : W := mkw 0xed61fa7472c6dbcc 0x37b587e9d1cb1b6f 0xf9f1f07c738fffdf 0xdfe7c7c1f1ce3fff

def z300 : W := mkw 0x10c8404201018050 0x0843210108040601 0x01c0000000038008 0x0007000000000e00

def z301 : W := mkw 0xd9e9e8526183c1d8 0x1f67a7a149860f07 0xb9c1c000438381c9 0x42e70700010e0e07

def z302 : W := mkw 0x2614030900000001 0x6098500c24000000 0x0600038000000000 0x0018000e00000000

def z303 : W := mkw 0x1bfcc95b00000001 0x586ff3256c000000 0xb9ffcc7f80000000 0xfae7ff31fe000000

def z304 : W := mkw 0x08008e8004900484 0x2020023a00124012 0x00000f8000000000 0x0000003e00000000

def z305 : W := mkw 0xd9eacc62ed8fc6d0 0x0f67ab318bb63f1b 0xf9ffcc63ff8fffdf 0xffe7ff318ffe3fff

def z306 : W := mkw 0xf7fd70747006db48 0x57dff5c1d1c01b6d 0xfffff07c700fffdf 0xffffffc1f1c03fff

def z307 : W := mkw 0x0000058984100400 0x8000001626104010 0x00000f8380000000 0x0000003e0e000000

def z308 : W := mkw 0x18cac862898d82d0 0x08632b218a26360b 0xb9cfc063c38f81d9 0x52e73f018f0e3e07

def z309 : W := mkw 0xfffdeb5b62c00185 0x7bfff7ad6d8b0006 0xffffffffc38001c1 0xfbffffffff0e0007

def z310 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xb801ff8043800fc3 0x4ae007fe010e003f

def z311 : W := mkw 0xe73600006b6b6002 0x479cd80001adad80 0x463000007ffff03c 0x0518c00001ffffc0

def z312 : W := mkw 0x000014a476d6dfcc 0x0400005291db5b7f 0x000000007fffffff 0x0400000001ffffff

def z313 : W := mkw 0x00020000092b6002 0x040008000024ad80 0x00000000000ff01c 0x0000000000003fc0

def z314 : W := mkw 0xc335319d70327908 0x970cd4c675c0c9e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z315 : W := mkw 0xc961fc747486dfc8 0x172587f1d1d21b7f 0xf9f1fc7c7f8fffdf 0xffe7c7f1f1fe3fff

def z316 : W := mkw 0xc16374f4fc3eff48 0x97058dd3d3f0fbfd 0xc1f1f07c7c7fffff 0xdf07c7c1f1f1ffff

def z317 : W := mkw 0x0000102410041a00 0x0000004090401068 0x00000000300c7e16 0x0400000000c031f8

def z318 : W := mkw 0x0000148014100c00 0x0000005200504030 0x00003f8000000e02 0x080000fe00000038

def z319 : W := mkw 0x0214010900000000 0x0008500424000000 0x4630339c00000000 0x0118c0ce70000000

def z320 : W := mkw 0xfffec8426b6b6002 0x4ffffb2109adad80 0xffffcc63fffff03c 0xffffff318fffffc0

def z321 : W := mkw 0xc16160746006d348 0x17058581d1801b4d 0x81f1c07c400ff1dd 0x5207c701f1003fc7

def z322 : W := mkw 0x0800880000000000 0x0020022000000000 0xb801cc0000000000 0xeae0073000000000

def z323 : W := mkw 0xe400148076d00d84 0x0390005201db4036 0xfe0000007ff00fe3 0xe7f8000001ffc03f

def z324 : W := mkw 0xfdeacc62efcfc6d2 0x4ff7ab318bbf3f1b 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z325 : W := mkw 0xfffdef5b04800481 0x7bfff7bd6c120012 0xffffffffcf800fc3 0xffffffffff3e003f

def z326 : W := mkw 0x18cbef7b8d8d86d1 0x38632fbdee36361b 0xb9cfffffcf8f8fdb 0xfee73fffff3e3e3f

def z327 : W := mkw 0x0040404000008040 0x0001010100000201 0x81c1c000400381c9 0x4207070001000e07

def z328 : W := mkw 0xf7be012deb6f7202 0xc7def804b7adbdc8 0xfffe007ffffff03c 0xf7fff801ffffffc0

def z329 : W := mkw 0x10ca44628d0d8650 0x084329118a343619 0x01ce0c638c0f8e1a 0xbc0738318e303e38

def z330 : W := mkw 0xc001300070000900 0x030004c001c00024 0x4000300030000000 0x010000c000c00000

def z331 : W := mkw 0xd3fd615b00000001 0x5b4ff5856c000000 0xc1fff07f80000000 0xdb07ffc1fe000000

def z332 : W := mkw 0x1adcc94b00000000 0x086b73252c000000 0xffffffff80000000 0xfbfffffffe000000

def z333 : W := mkw 0x0334011900000001 0x500cd00464000000 0x0030001c00000000 0x0000c00070000000

def z334 : W := mkw 0xd1eb7074790fdb48 0x1747adc1d1e43f6d 0xf9fff07c7f8fffdf 0xffe7ffc1f1fe3fff

def z335 : W := mkw 0xf7be0420ef6f6602 0x47def81083bdbd98 0xfffe0c63fffffe3e 0xfffff8318ffffff8

def z336 : W := mkw 0x0041707410049b48 0x100105c1d040126d 0x4031f07c300c7fd7 0x9d00c7c1f0c031ff

def z337 : W := mkw 0x0801be8076d00d84 0x202006fa01db4036 0x0001ff807ff00fe3 0x0c0007fe01ffc03f

def z338 : W := mkw 0x108a04208d0d0600 0x0042281082343418 0xb9ce0c63cf8f8e1a 0xfee738318f3e3e38

def z339 : W := mkw 0xffbc8b0b00000001 0x6bfef22c2c000000 0xfffe0f8380000000 0xf3fff83e0e000000

def z340 : W := mkw 0x0801be8014900d84 0x202006fa00524036 0xb801ff804f800fc3 0xeee007fe013e003f

def z341 : W := mkw 0xffbdbe8076d00d84 0x63fef6fa01db4036 0xffffff807ff00fe3 0xfffffffe01ffc03f

def z342 : W := mkw 0x021614a49c3c3e00 0x800858529270f0f8 0x463e00003c7c7e36 0xb518f80000f1f1f8

def z343 : W := mkw 0xdbfffdfffdbfffd8 0x9f6ffff7fff6ffff 0xffffffffffffffff 0xffffffffffffffff

def z344 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xb801c0007ff00fe3 0x46e0070001ffc03f

def z345 : W := mkw 0x000010247006db48 0x0400004091c01b6d 0x4030307c700fffdf 0x9d00c0c1f1c03fff

def z346 : W := mkw 0x188a8c028d890490 0x08622a300a362412 0xb9ce0c03cf8f8018 0xf6e738300f3e3e00

def z347 : W := mkw 0xfde9ea526002c149 0x7ff7a7a949800b05 0xb9c1c000400381c9 0x42e7070001000e07

def z348 : W := mkw 0xfda9aa0063c34186 0x67f6a6a8018f0d06 0xb9c1c000438381c9 0x42e70700010e0e07

def z349 : W := mkw 0x0000000063434002 0x04000000018d0d00 0x0000000043838008 0x00000000010e0e00

def z350 : W := mkw 0xef75eb5b00000001 0x7bbdd7ad6c000000 0x4631ffff80000000 0x0918c7fffe000000

def z351 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x060e0f83bc7c7e36 0x2418383e0ef1f1f8

def z352 : W := mkw 0xffffefdb8c382401 0xfbffffbf6e30e090 0xffffffff8c700020 0xfbfffffffe31c000

def z353 : W := mkw 0x000200000b692002 0x00000800002da480 0x000000000ff00020 0x00000000003fc000

def z354 : W := mkw 0xe61615adfe7c3e00 0x83985856b7f9f0f8 0xfe3e3ffffffc7e36 0xfff8f8fffffff1f8

def z355 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0x7e003f803ff00020 0x21f800fe00ffc000

def z356 : W := mkw 0x369e00000b692002 0x40da7800002da480 0xbfce00004fff8038 0xf6ff3800013ffe00

def z357 : W := mkw 0xfffdfbdb72500905 0x7bfff7ef6dc94024 0xffffffffb0700020 0xfbfffffffec1c000

def z358 : W := mkw 0x369e00006b6b6002 0x44da780001adad80 0x3e0e00007ffff03c 0x24f8380001ffffc0

def z359 : W := mkw 0xfffdfb7f10041a01 0x7bfff7edfc401068 0xffffffffb00c7e16 0xfffffffffec031f8

def z360 : W := mkw 0xfde9eb5b00000001 0x7bf7a7ad6c000000 0xb9c1ffff80000000 0x4ae707fffe000000

def z361 : W := mkw 0xffffef5b8d890491 0x7bffffbd6e362412 0xffffffff8f800000 0xfbfffffffe3e0000

def z362 : W := mkw 0xe77570747266fb4a 0x579dd5c1d1c99bed 0xc7f1f07c707fffff 0xdf1fc7c1f1c1ffff

def z363 : W := mkw 0xfffdeb5b60024001 0x7ffff7ad6d800900 0xfffffffff00ff01c 0xffffffffffc03fc0

def z364 : W := mkw 0x0214112d10041a00 0x00085044b4401068 0x463e3fffb00c7e16 0xbd18f8fffec031f8

def z365 : W := mkw 0x11e8405200000001 0x5847a10148000000 0x01c0000000000000 0x0007000000000000

def z366 : W := mkw 0x13be15ad9d3f7e02 0xc44ef856b674fdf8 0x47fe3fffbc7ffe3e 0xbd1ff8fffef1fff8

def z367 : W := mkw 0xf7ff75fdff7fff4a 0xd7dffdd7f7fdfffd 0xffffffffffffffff 0xffffffffffffffff

def z368 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x81c1f07c40038fcb 0x4a0707c1f1000e3f

def z369 : W := mkw 0x18cadce29d9d8ed0 0x08632b738a76763b 0xffcfffe3ffff8ffb 0xffff3fff8ffffe3f

def z370 : W := mkw 0xec41fee2f6d48fd4 0x2bb107fb8bdb523f 0xfe01ffe3fff00fe3 0xeff807ff8fffc03f

def z371 : W := mkw 0x0801aa0000800184 0x202006a800020006 0x0001c000000001c1 0x0000070000000007

def z372 : W := mkw 0x016050747006db48 0x14058141d1c01b6d 0x01f0007c700fffdf 0x1407c001f1c03fff

def z373 : W := mkw 0xfffec8426bebe0d2 0x4ffffb2109afaf83 0xffffc0007ffff1fd 0xf7ffff0001ffffc7

def z374 : W := mkw 0x0041707410049b48 0x100105c1d040126d 0x81c1f07c400f8fdb 0xde0707c1f1003e3f

def z375 : W := mkw 0xffbfaa006b6b6002 0x67fefea801adad80 0xffffff807ffff03c 0xfffffffe01ffffc0

def z376 : W := mkw 0x129e000009292002 0x404a78000024a480 0x000e000000000000 0x0000380000000000

def z377 : W := mkw 0xec01ae0004800480 0x23b006b800120012 0xfe01ff804f800fc3 0xeff807fe013e003f

def z378 : W := mkw 0x000204208d8d86d0 0x000008108236361b 0x000e0c63cf8f8fdb 0xbc0038318f3e3e3f

def z379 : W := mkw 0x3ffccb5b00000001 0x78fff32d6c000000 0x3ffe0fff80000000 0x30fff83ffe000000

def z380 : W := mkw 0xed61fed076d2cdcc 0x37b587fb41db4b37 0xffc1ff807ff38feb 0xefff07fe01ffce3f

def z381 : W := mkw 0xec41fee076d48fc4 0x23b107fb81db523f 0xffc1ffe07fff8ffb 0xffff07ff81fffe3f

def z382 : W := mkw 0xfcc9fec276d00d84 0x2bf327fb09db4036 0xffcfffe3fff00fe3 0xffff3fff8fffc03f

def z383 : W := mkw 0xed61fed076d00d84 0x33b587fb41db4036 0xfff1fffc7ff00fe3 0xffffc7fff1ffc03f

def z384 : W := mkw 0x2c008a0002c00084 0x20b00228000b0002 0x3800000003800000 0x00e00000000e0000

def z385 : W := mkw 0xc1637474fc0edf48 0x17058dd1d3f03b7d 0xc1fffc7ffc0fffdf 0xff07fff1fff03fff

def z386 : W := mkw 0xf5aa00006b6b6002 0x47d6a80001adad80 0xb9c000007ffff03c 0x46e7000001ffffc0

def z387 : W := mkw 0x0040406280048250 0x080101018a001209 0x0000006380000000 0x000000018e000000

def z388 : W := mkw 0x18cacc62efefe6d2 0x0c632b318bbfbf9b 0xb9cfcc63ffffffff 0xfee73f318fffffff

def z389 : W := mkw 0x13be012d892f7202 0xc44ef804b624bdc8 0x01fe007f800ff01c 0x1007f801fe003fc0

def z390 : W := mkw 0xf7be0589ef7b6402 0xc7def81627bded90 0xfffe0f83fffff03c 0xf7fff83e0fffffc0

def z391 : W := mkw 0xffbfaa006beb6186 0x67fefea801afad86 0xffffc0007ffff1fd 0xf7ffff0001ffffc7

def z392 : W := mkw 0x0216158d9c383c00 0x800858563670e0f0 0x463e3f9fbc707024 0x2118f8fe7ef1c1c0

def z393 : W := mkw 0xc33615adfc3e7e00 0x870cd856b7f0f9f8 0xc7fe3ffffc7ffe3e 0xff1ff8fffff1fff8

def z394 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x003e3fff800c7e16 0x1800f8fffe0031f8

def z395 : W := mkw 0xc16170547002d948 0x170585c151c00b65 0xc1f1f01c7003f1cd 0x4307c7c071c00fc7

def z396 : W := mkw 0x0041605000008148 0x1001058140000205 0x0001c000000001c1 0x0000070000000007

def z397 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x41f0307c300ff01c 0x1107c0c1f0c03fc0

def z398 : W := mkw 0x0000108010100800 0x0000004200404020 0x4600338030700020 0x011800ce00c1c000

def z399 : W := mkw 0x0000118d10101800 0x8000004634404060 0x0000339c00000000 0x000000ce70000000

def z400 : W := mkw 0x0000002400041200 0x0000000090001048 0x0030007c000c7014 0x1000c001f00031c0

def z401 : W := mkw 0x18c8cc62858586d0 0x086323318a16161b 0xb9c1cc63c3838fcb 0x4ae707318f0e0e3f

def z402 : W := mkw 0x0214000000000000 0x0008500000000000 0x463e000000000000 0xb118f80000000000

def z403 : W := mkw 0x18cadce69dbdbed0 0x88632b739a76f6fb 0xb9cfcc63ffffffff 0xfee73f318fffffff

def z404 : W := mkw 0x108a000289090010 0x084228000a242400 0x000e000380000000 0x000038000e000000

def z405 : W := mkw 0xe775635900000001 0x739dd58d64000000 0xc7f1f3fc00000000 0xdb1fc7cff0000000

def z406 : W := mkw 0x000214a0ffdd8fd4 0x0000085283ff763f 0x000000007fff8ffb 0x0400000001fffe3f

def z407 : W := mkw 0x188a8c000d890480 0x00622a3000362412 0xb9cfcc004f8f8fdb 0xfee73f30013e3e3f

def z408 : W := mkw 0x000000006002c148 0x0400000001800b05 0x00000000400381c9 0x0000000001000e07

def z409 : W := mkw 0x0040406000048240 0x0001010180001209 0x01c00060000f8018 0x1007000180003e00

def z410 : W := mkw 0x0214010900000000 0x0008500424000000 0x060e0f8380000000 0x2018383e0e000000

def z411 : W := mkw 0xf7be000008282000 0x43def8000020a080 0xfffe00003c7c7034 0xf7fff80000f1f1c0

def z412 : W := mkw 0xc001348076d00d84 0x030004d201db4036 0xc001f0007ff00fe3 0xcf0007c001ffc03f

def z413 : W := mkw 0x004170747006db48 0x140105c1d1c01b6d 0x0001f07c700fffdf 0x0c0007c1f1c03fff

def z414 : W := mkw 0x004050647006db48 0x0401014191c01b6d 0x81c1c060700fffdf 0xde07070181c03fff

def z415 : W := mkw 0x19eacc768d8fd6d8 0x1c67ab31da363f5b 0xb9ffcc7fcf8fffdf 0xfee7ff31ff3e3fff

def z416 : W := mkw 0x0040415b00000001 0x180101056c000000 0x0000007f80000000 0x00000001fe000000

def z417 : W := mkw 0x000214a49dbdbed0 0x800008529276f6fb 0x000000007fffffff 0x0400000001ffffff

def z418 : W := mkw 0x00021424fd8fdfd8 0x0400085093f63f7f 0x000000007f8fffdf 0x0400000001fe3fff

def z419 : W := mkw 0x1888880200000000 0x0862222008000000 0x380e0c0380000000 0x20e038300e000000

def z420 : W := mkw 0xe775737d7006db49 0x779dd5cdf5c01b6d 0xc7f1f3fc700fffdf 0xdf1fc7cff1c03fff

def z421 : W := mkw 0xc16160506002c148 0x1705858141800b05 0xc1f1f07c400381c9 0xdb07c7c1f1000e07

def z422 : W := mkw 0xe52132947252590c 0x379484ca51c94964 0x4630339c30707024 0x0118c0ce70c1c1c0

def z423 : W := mkw 0xe735328072726906 0x679cd4ca01c9c9a4 0x4630338030707024 0x0118c0ce00c1c1c0

def z424 : W := mkw 0x0000040004000400 0x0000001000100010 0x00000c000c000e02 0xac00003000300038

def z425 : W := mkw 0x0842cc628d8d86d0 0x08210b318a36361b 0x0001cc63cf8f8fdb 0x0c0007318f3e3e3f

def z426 : W := mkw 0xc161605060024000 0x1705858141800900 0xc1f1f07c700ff01c 0xdf07c7c1f1c03fc0

def z427 : W := mkw 0x3488000003410002 0x40d22000000d0400 0x3800000003800000 0x00e00000000e0000

def z428 : W := mkw 0x0000000000000000 0x0000000000000000 0x8001c00040000fc3 0xce0007000100003f

def z429 : W := mkw 0xffffffdb7ffb6d87 0x7fffffff6dffedb6 0xffffffffffffffff 0xffffffffffffffff

def z430 : W := mkw 0xc3777074782efb48 0x170dddc1d1e0bbed 0xc7fff07c7c7fffff 0xff1fffc1f1f1ffff

def z431 : W := mkw 0xc12200006b6b6002 0x0704880001adad80 0xc1f000007ffff03c 0xd707c00001ffffc0

def z432 : W := mkw 0x0000148076d00d84 0x0000005201db4036 0x46003f807ff00fe3 0xad1800fe01ffc03f

def z433 : W := mkw 0xfffdea5200000001 0x7bfff7a948000000 0xffffc00000000000 0xf3ffff0000000000

def z434 : W := mkw 0xfffdeb5b63434003 0x7ffff7ad6d8d0d00 0xffffffffc3838008 0xfbffffffff0e0e00

def z435 : W := mkw 0xe401368076500d04 0x239004da01d94034 0x46003f803c700e22 0xad1800fe00f1c038

def z436 : W := mkw 0xe735231962626003 0x779cd48c65898980 0x4630339c30707024 0x0118c0ce70c1c1c0

def z437 : W := mkw 0xc961eb5b00000001 0x3b2587ad6c000000 0xc1f1ffff80000000 0xdb07c7fffe000000

def z438 : W := mkw 0x369e00000b692002 0x40da7800002da480 0x7e3e00003ffc7034 0xb5f8f80000fff1c0

def z439 : W := mkw 0xe400148076500c00 0x0390005201d94030 0xfe003f807ff00e22 0xeff800fe01ffc038

def z440 : W := mkw 0xfc8bbe807fd90d84 0x23f22efa01ff6436 0xffcfff807fff8ffb 0xffff3ffe01fffe3f

def z441 : W := mkw 0xec01aa0062400000 0x23b006a801890000 0xfe01ff807ff00020 0xeff807fe01ffc000

def z442 : W := mkw 0x18c8cc42058184d0 0x0863233108160613 0xb9c1cc004f838fcb 0xeee70730013e0e3f

def z443 : W := mkw 0x10c8404200000000 0x0843210108000000 0x01ce006380000000 0x100738018e000000

def z444 : W := mkw 0x08009c8076d00d84 0x0020027201db4036 0xb801cc007ff00fe3 0xeee0073001ffc03f

def z445 : W := mkw 0x2c008a0000000000 0x20b0022800000000 0x3e000f8000000000 0x20f8003e00000000

def z446 : W := mkw 0xec01ae0066c00584 0x23b006b8019b0016 0xb801cc004f800fc3 0xeee00730013e003f

def z447 : W := mkw 0xee15bf8976d00d84 0x23b856fe25db4036 0xfe3ffffffff00fe3 0xfff8ffffffffc03f

def z448 : W := mkw 0x13fe417f882c3201 0xd84ff905fe20b0c8 0x01fe007f800c7014 0x1007f801fe0031c0

def z449 : W := mkw 0x0841fee294948fd4 0x282107fb8a52523f 0x0001ffe380000fc3 0x080007ff8e00003f

def z450 : W := mkw 0xfffffffffc3eff49 0xfffffffffff0fbfd 0xfffffffffc7fffff 0xfffffffffff1ffff

def z451 : W := mkw 0x021615adfc3eff48 0x84085856b7f0fbfd 0x463e3ffffc7fffff 0xbd18f8fffff1ffff

def z452 : W := mkw 0x108a000009090000 0x0042280000242400 0x380e00000f800000 0x20e03800003e0000

def z453 : W := mkw 0x3c8a8e828fd90494 0x28f22a3a0a3f6412 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z454 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x4031f07c30007fc7 0x0900c7c1f0c001ff

def z455 : W := mkw 0xc161707410049b48 0x130585c1d040126d 0xc1f1f07c00000fc3 0xdb07c7c1f000003f

def z456 : W := mkw 0x18cacc428d8984d0 0x08632b310a362613 0xb9cfcc03cf8381c9 0x62e73f300f3e0e07

def z457 : W := mkw 0xc161707410041a00 0x130585c1d0401068 0xc1f1f07c300c7e16 0xdf07c7c1f0c031f8

def z458 : W := mkw 0xffbe8c02efeb6492 0x4ffefa300bbfad92 0xfffe0c03fffff03c 0xf7fff8300fffffc0

def z459 : W := mkw 0xec01ae8066d00584 0x23b006ba019b4016 0xbe01cf804ff001e1 0x62f8073e013fc007

def z460 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z461 : W := mkw 0xffbe8c006feb6482 0x47fefa3001bfad92 0xffffcc007fffffff 0xffffff3001ffffff

def z462 : W := mkw 0xd9e9f8767187dbd8 0x1f67a7e1d9c61f6f 0xf9f1f07c738fffdf 0xdfe7c7c1f1ce3fff

def z463 : W := mkw 0x11a8000001034002 0x4446a00000040d00 0x01c0000000038008 0x0007000000000e00

def z464 : W := mkw 0x18cacc428d890490 0x08632b310a362412 0xb9cfcc638f800000 0xfae73f318e3e0000

def z465 : W := mkw 0xe520000062424002 0x4794800001890900 0x0000000000000000 0x0000000000000000

def z466 : W := mkw 0x18caddef9d9d9ed0 0x88632b77be76767b 0xb9cfffffcf8f8fdb 0xfee73fffff3e3e3f

def z467 : W := mkw 0xec03bea0ffdd8fd4 0x23b00efa83ff763f 0xfe01ff807fff8ffb 0xeff807fe01fffe3f

def z468 : W := mkw 0xc001348074100d00 0x030004d201d04034 0xc601ff807c700fe3 0xef1807fe01f1c03f

def z469 : W := mkw 0xd8cbfc62fd8d8fd0 0x0b632ff18bf6363f 0xf9cffc63ff8f8fdb 0xffe73ff18ffe3e3f

def z470 : W := mkw 0x0840cc62848486d0 0x082103318a12121b 0x81c1cc63c00f8fdb 0xde0707318f003e3f

def z471 : W := mkw 0xc37571fd7036fb48 0x970dd5c7f5c0dbed 0xc7f1f3fc707fffff 0xdf1fc7cff1c1ffff

def z472 : W := mkw 0x3c888a0200000001 0x68f2222808000000 0x3800000000000000 0x00e0000000000000

def z473 : W := mkw 0xc120000060024000 0x0704800001800900 0x4030000030007004 0x0100c00000c001c0

def z474 : W := mkw 0xc120000000000000 0x0304800000000000 0xc1f0000000000000 0xd307c00000000000

def z475 : W := mkw 0xd9ebec72ed8fc7d8 0x1f67afb1cbb63f1f 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z476 : W := mkw 0x2400028002500004 0x2090000a00094000 0x0600038000700020 0x0018000e0001c000

def z477 : W := mkw 0x021611ad983c3a00 0x80085846b660f0e8 0x463e33ffb07c7034 0x1118f8cffec1f1c0

def z478 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x4030307c3c7c7e36 0x9d00c0c1f0f1f1f8

def z479 : W := mkw 0xd3ff7074792ffb4a 0x574ffdc1d1e4bfed 0xc1fff07c700fffdf 0xdf07ffc1f1c03fff

def z480 : W := mkw 0x13bc000000000000 0x404ef00000000000 0x01fe000000000000 0x1007f80000000000

def z481 : W := mkw 0x08028c208d8d86d0 0x00200a308236361b 0xb801cc004f8f8fdb 0xeee00730013e3e3f

def z482 : W := mkw 0x18cac84209090000 0x08632b2108242400 0xb9cfcc63cf8f8018 0xfee73f318f3e3e00

def z483 : W := mkw 0xfffeddeffffffed2 0xcffffb77bffffffb 0xffffffffffffffff 0xffffffffffffffff

def z484 : W := mkw 0xc33735bdfc3e7f08 0x970cdcd6f7f0f9fc 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z485 : W := mkw 0x0001301410001908 0x100004c050400064 0x0000301c00000000 0x000000c070000000

def z486 : W := mkw 0x0a56ddef9cbcbed0 0x88295b77be72f2fb 0x463fffffbc7c7ff7 0xbd18fffffef1f1ff

def z487 : W := mkw 0x000215ad9c3c3e00 0x80000856b670f0f8 0x00003fffbc7c7e36 0x0c0000fffef1f1f8

def z488 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xbfce00004ff38028 0x62ff3800013fce00

def z489 : W := mkw 0xe734118d72727802 0xc79cd04635c9c9e0 0x4630339c30707024 0x0118c0ce70c1c1c0

def z490 : W := mkw 0xef35bf9976d00d85 0x73bcd6fe65db4036 0xfe31ff9c7ff00fe3 0xeff8c7fe71ffc03f

def z491 : W := mkw 0x0a169dad9cbc3e80 0x80285a76b672f0fa 0xfe3ffffffffc7ff7 0xfff8fffffffff1ff

def z492 : W := mkw 0x0334000000226002 0x440cd00000008980 0x0030000000007004 0x0000c000000001c0

def z493 : W := mkw 0x037655fd9c3efe48 0x940dd957f670fbf9 0x47fe3fffbc7ffe3e 0xbd1ff8fffef1fff8

def z494 : W := mkw 0x000000240006d248 0x0400000090001b49 0x00000000000ff01c 0x0000000000003fc0

def z495 : W := mkw 0xed21be8076d24d84 0x27b486fa01db4936 0xfff1ff807fffffff 0xffffc7fe01ffffff

def z496 : W := mkw 0xf5aa00006b4b4002 0x47d6a80001ad2d00 0xb9ce00004f8f8018 0xf6e73800013e3e00

def z497 : W := mkw 0xfde9ea5200000001 0x7bf7a7a948000000 0xf9f1f07c00000000 0xdbe7c7c1f0000000

def z498 : W := mkw 0x18cadc669d8d9ed0 0x08632b719a76367b 0xf9fffc7fff8fffdf 0xffe7fff1fffe3fff

def z499 : W := mkw 0xffffeb7f882c3201 0xfbffffadfe20b0c8 0xffffffff800c7014 0xfbfffffffe0031c0

def z500 : W := mkw 0x021615adff7f7e02 0x84085856b7fdfdf8 0x463e3ffffffffe3e 0xbd18f8fffffffff8

def z501 : W := mkw 0x1088000000000000 0x0042200000000000 0xb9ce000000000000 0xf2e7380000000000

def z502 : W := mkw 0x021604208c2c2600 0x000858108230b098 0x463e0c63bc7c7e36 0xbd18f8318ef1f1f8

def z503 : W := mkw 0xe73615adfe7e7e02 0xc79cd856b7f9f9f8 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z504 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0x39ce0c638f8f8018 0x30e738318e3e3e00

def z505 : W := mkw 0x021615899c382c00 0x800858562670e0b0 0x460e3f83bc700e22 0xad1838fe0ef1c038

def z506 : W := mkw 0x18c8c84200000000 0x0863232108000000 0xb9c1c00000000000 0x42e7070000000000

def z507 : W := mkw 0x18cadce2ffdd8fd4 0x08632b738bff763f 0xb9cfcc63ffff8ffb 0xfee73f318ffffe3f

def z508 : W := mkw 0xd3fd717f7006db49 0x5f4ff5c5fdc01b6d 0xc1fff07ff00fffdf 0xdf07ffc1ffc03fff

def z509 : W := mkw 0x0000002000040200 0x0000000080001008 0x00000060000c0e12 0x9c00000180003038

def z510 : W := mkw 0x0000000000000000 0x0000000000000000 0x460000003c700020 0xa518000000f1c000

def z511 : W := mkw 0x1adecdeb8dbda6d0 0x886b7b37ae36f69b 0xbfcfcfe3cfff8ffb 0xfeff3f3f8f3ffe3f

def z512 : W := mkw 0xc16370747b6ffb4a 0x17058dc1d1edbfed 0xc1f1f07c7fffffff 0xdf07c7c1f1ffffff

def z513 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0x01cfcc63800f8fdb 0x18073f318e003e3f

def z514 : W := mkw 0xc001302470041b00 0x030004c091c0106c 0xc031f07c700c7fd7 0xdf00c7c1f1c031ff

def z515 : W := mkw 0x0000148014900d84 0x0000005200524036 0x0000000000000fc3 0x000000000000003f

def z516 : W := mkw 0x004175fd94149f48 0x900105d7f650527d 0x0001ffff80000fc3 0x080007fffe00003f

def z517 : W := mkw 0x0840cc60048486c0 0x002103318012121b 0xb9c1cc604f8f8fdb 0xfee70731813e3e3f

def z518 : W := mkw 0x18cacc628c0c0600 0x08632b318a303018 0xb9cfcc638c0c0e12 0xfee73f318e303038

def z519 : W := mkw 0xffffffff9dbdbed1 0xfbfffffffe76f6fb 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x0000100470025908 0x0400004011c00964 0x0000000030007004 0x0000000000c001c0

def z521 : W := mkw 0x0000048006d00484 0x00000012001b4012 0x000000000ff00020 0x00000000003fc000

def z522 : W := mkw 0x0000102410049b48 0x000000409040126d 0x0000000000000fc3 0x000000000000003f

def z523 : W := mkw 0x004244608d8d86d0 0x000109118236361b 0x81c1c0604f8f8fdb 0xde070701813e3e3f

def z524 : W := mkw 0x0000100410001800 0x0000004010400060 0x4030301c30007004 0x0100c0c070c001c0

def z525 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0x7e3e00003ff07024 0x21f8f80000ffc1c0

def z526 : W := mkw 0x13fc417f0006d249 0x5c4ff105fc001b49 0x01fe007f800ff01c 0x1007f801fe003fc0

def z527 : W := mkw 0x18c8c842018180d0 0x0863232108060603 0xb9cfcc63c38381c9 0xfae73f318f0e0e07

def z528 : W := mkw 0xfffdeb7b00048241 0x7bfff7adec001209 0xffffffffc00f8fdb 0xffffffffff003e3f

def z529 : W := mkw 0x021605a98c3c2600 0x80085816a630f098 0x060e0fe38c7c0e32 0xbc18383f8e31f038

def z530 : W := mkw 0xf7be0420efefe6d2 0x47def81083bfbf9b 0xfffe00007fffffff 0xf7fff80001ffffff

def z531 : W := mkw 0xe401220000000000 0x2390048800000000 0x4600338000000000 0x011800ce00000000

def z532 : W := mkw 0x00000420848486d0 0x000000108212121b 0x0000000000000fc3 0x000000000000003f

def z533 : W := mkw 0x188a8c028d890490 0x08622a300a362412 0xb80fcc03cf800fc3 0xeee03f300f3e003f

def z534 : W := mkw 0xec41ffdb76d00d85 0x3bb107ff6ddb4036 0xfe01fffffff00fe3 0xeff807ffffffc03f

def z535 : W := mkw 0xffbfbfadffff7f86 0xe7fefefeb7fffdfe 0xffffffffffffffff 0xffffffffffffffff

def z536 : W := mkw 0x13be0000092b6002 0x444ef8000024ad80 0x47fe00003c7ff03c 0xb51ff80000f1ffc0

def z537 : W := mkw 0x0000000000000000 0x0000000000000000 0x4030307c00000000 0x9900c0c1f0000000

def z538 : W := mkw 0xf7be14a4ff7f7e02 0xc7def85293fdfdf8 0xfffe00007ffffe3e 0xf7fff80001fffff8

def z539 : W := mkw 0x000204808c382400 0x800008120230e090 0x000000000c700020 0x000000000031c000

def z540 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xb9ffc07f80000000 0x52e7ff01fe000000

def z541 : W := mkw 0xfffdfb5b70000901 0x7bfff7ed6dc00024 0xfffffffff0000fc3 0xffffffffffc0003f

def z542 : W := mkw 0xc121300070024900 0x070484c001c00924 0xc1f1f000700fffdf 0xdf07c7c001c03fff

def z543 : W := mkw 0x1bfecc628dafe6d2 0x4c6ffb318a36bf9b 0xb9ffcc63cf8fffdf 0xfee7ff318f3e3fff

def z544 : W := mkw 0xec01be8014900d84 0x23b006fa00524036 0xfe01ff8000000fc3 0xebf807fe0000003f

def z545 : W := mkw 0x0a57ffff9c3c3e01 0xb8295ffffe70f0f8 0x463fffffbc7c7e36 0xbd18fffffef1f1f8

def z546 : W := mkw 0x0000010900000000 0x0000000424000000 0x00003fff80000000 0x080000fffe000000

def z547 : W := mkw 0xf7bf32807b7b6906 0x67defcca01ededa4 0xfffe33807ffff03c 0xf7fff8ce01ffffc0

def z548 : W := mkw 0xec008c0066c00480 0x03b00230019b0012 0xfe01cc007ff00fe3 0xeff8073001ffc03f

def z549 : W := mkw 0x3edecc628feda6d2 0x48fb7b318a3fb69b 0xbfcfcc63cfff8ffb 0xfeff3f318f3ffe3f

def z550 : W := mkw 0xf7fd635b00000001 0x7bdff58d6c000000 0x47fe33ff80000000 0x111ff8cffe000000

def z551 : W := mkw 0xe401328072500904 0x239004ca01c94024 0xc601f38070700fe3 0xcf1807ce01c1c03f

def z552 : W := mkw 0xe400000000000000 0x0390000000000000 0xfe00000000000000 0xe3f8000000000000

def z553 : W := mkw 0xec03be807ffb6d86 0x27b00efa01ffedb6 0xfe01ff807fffffff 0xeff807fe01ffffff

def z554 : W := mkw 0xe735339d10303801 0xf39cd4ce7440c0e0 0x4630339c30707024 0x0118c0ce70c1c1c0

def z555 : W := mkw 0xf7bc000063434002 0x47def000018d0d00 0xfffe000043838008 0xf3fff800010e0e00

def z556 : W := mkw 0xef35be8076f26d86 0x67bcd6fa01dbc9b6 0xfe31ff807ff07fe7 0xeff8c7fe01ffc1ff

def z557 : W := mkw 0x1888880201810090 0x0862222008060402 0x3800000003800000 0x00e00000000e0000

def z558 : W := mkw 0xffffeb7b890d8251 0x7bffffadee243609 0xffffffff800f8018 0xfbfffffffe003e00

def z559 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x000e0c63bc7c7e36 0xbc0038318ef1f1f8

def z560 : W := mkw 0x0040407400049248 0x10010101d0001249 0x0000007c00000000 0x00000001f0000000

def z561 : W := mkw 0xe520000062424000 0x0794800001890900 0xfff000007ffff03c 0xf7ffc00001ffffc0

def z562 : W := mkw 0xec01aa0000000000 0x23b006a800000000 0xb801c00000000000 0x42e0070000000000

def z563 : W := mkw 0x2e169fad9efc3e84 0xa0b85a7eb67bf0fa 0x7e3e3fffbffc7e36 0xbdf8f8fffefff1f8

def z564 : W := mkw 0x188a8c228d8d86d0 0x08622a308a36361b 0x380e0c03cf8f8fdb 0x24e038300f3e3e3f

def z565 : W := mkw 0x1a9e9daf9dbd3e90 0x886a7a76be76f4fa 0x7e3e3fffbffc7e36 0xbdf8f8fffefff1f8

def z566 : W := mkw 0xec008e8066d00484 0x23b0023a019b4012 0xfe000f807ff00020 0xe7f8003e01ffc000

def z567 : W := mkw 0x021605898c382400 0x800858162630e090 0x463e3fff8c700020 0xb918f8fffe31c000

def z568 : W := mkw 0x18cadc66fd8fdfd8 0x0c632b719bf63f7f 0xb9cfcc63ff8fffdf 0xfee73f318ffe3fff

def z569 : W := mkw 0xfccacc62efcd86d0 0x0bf32b318bbf361b 0xffcfcc63ffff8ffb 0xffff3f318ffffe3f

def z570 : W := mkw 0x0216012d882c3200 0x80085804b620b0c8 0x463e007fbc7c7034 0xb518f801fef1f1c0

def z571 : W := mkw 0x18c8cc4204800480 0x0863233108120012 0xb9cfcc63cf800fc3 0xfee73f318f3e003f

def z572 : W := mkw 0xc12010247006db48 0x0704804091c01b6d 0xc1f00000700fffdf 0xd707c00001c03fff

def z573 : W := mkw 0xfde9fed276d00d85 0x7bf7a7fb49db4036 0xffc1ff807ff00fe3 0xefff07fe01ffc03f

def z574 : W := mkw 0x0160405000000000 0x1005810140000000 0x01f0007c00000000 0x1007c001f0000000

def z575 : W := mkw 0x0840c842008080d0 0x0821032108020203 0x0001c000000001c1 0x0000070000000007

def z576 : W := mkw 0xfffdffff94141e01 0xfbfff7fffe505078 0xffffffff80000e02 0xfbfffffffe000038

def z577 : W := mkw 0xfffffc76ffefffda 0x5ffffff1dbffbfff 0xfffffc7fffffffff 0xfffffff1ffffffff

def z578 : W := mkw 0xfffdeb7f0006d249 0x7ffff7adfc001b49 0xffffffff800ff01c 0xfbfffffffe003fc0

def z579 : W := mkw 0xee17bfad9c3c3e00 0xa3b85efeb670f0f8 0xfe3fffffbc7c7e36 0xfff8fffffef1f1f8

def z580 : W := mkw 0xc16175fdf416df48 0x970585d7f7d05b7d 0xc1f1fffff00fffdf 0xdf07c7ffffc03fff

def z581 : W := mkw 0x02161024182c3a00 0x000858409060b0e8 0x463e307c3c7c7e36 0xbd18f8c1f0f1f1f8

def z582 : W := mkw 0x13fe415b092b6003 0x5c4ff9056c24ad80 0x01fe007f800ff01c 0x1007f801fe003fc0

def z583 : W := mkw 0x0800880000800080 0x0020022000020002 0xb801c000438001c1 0x42e00700010e0007

def z584 : W := mkw 0xfcc9fec277d18dd4 0x2bf327fb09df4637 0xffc1ff807ff38feb 0xefff07fe01ffce3f

def z585 : W := mkw 0xf7be0000092b6002 0x47def8000024ad80 0xfffe0000000ff01c 0xf3fff80000003fc0

def z586 : W := mkw 0xfc8bbe82ffd90d94 0x2bf22efa0bff6436 0xfe0fff83fff00fe3 0xeff83ffe0fffc03f

def z587 : W := mkw 0xfffdfb5f70025909 0x7ffff7ed7dc00964 0xffffffffb0007004 0xfbfffffffec001c0

def z588 : W := mkw 0x37be00000b6b6002 0x44def800002dad80 0x3ffe00000ffff03c 0x30fff800003fffc0

def z589 : W := mkw 0x10ca44628d8d86d0 0x084329118a36361b 0x01ce0063cf8f8fdb 0x140738018f3e3e3f

def z590 : W := mkw 0xe61600006a682000 0x0398580001a9a080 0xfe3e00007ffc7034 0xf7f8f80001fff1c0

def z591 : W := mkw 0xffffea526b6b6003 0x7fffffa949adad80 0xffffc0007ffff03c 0xf7ffff0001ffffc0

def z592 : W := mkw 0x0214158d14303c00 0x800850563450c0f0 0x46303f9c3c707e26 0xad18c0fe70f1c1f8

def z593 : W := mkw 0x021614801c382c00 0x000858520070e0b0 0x463e3f803c7c7e36 0xbd18f8fe00f1f1f8

def z594 : W := mkw 0xffbdaa0000000000 0x63fef6a800000000 0xffffff8000000000 0xfbfffffe00000000

def z595 : W := mkw 0xec01ba8072500904 0x23b006ea01c94024 0xfe01ff8030700020 0xebf807fe00c1c000

def z596 : W := mkw 0xc961fb7f7006db49 0x3f2587edfdc01b6d 0xc1f1fffff00fffdf 0xdf07c7ffffc03fff

def z597 : W := mkw 0x08028c208c8c0680 0x00200a308232301a 0xb80fcc63cf8c0fd3 0xfee03f318f3e303f

def z598 : W := mkw 0xc377717df82efb48 0x970dddc5f7e0bbed 0xc1fff07ff00fffdf 0xdf07ffc1ffc03fff

def z599 : W := mkw 0xf5e960506343c14a 0x57d7a581418d0f05 0xb9c1c000438381c9 0x42e70700010e0e07

def z600 : W := mkw 0x369e15ad9f7d3e02 0xc0da7856b67df4f8 0x7e3e3fffbffc7e36 0xbdf8f8fffefff1f8

def z601 : W := mkw 0xf7fc415b00000001 0x5bdff1056c000000 0xfffe007f80000000 0xf3fff801fe000000

def z602 : W := mkw 0xc121301470025908 0x170484c051c00964 0xc1f0301c700ff01c 0xd707c0c071c03fc0

def z603 : W := mkw 0xec01ba0072c00984 0x23b006e801cb0026 0xf801f00073800fc3 0xcfe007c001ce003f

def z604 : W := mkw 0xfffdef7b848486d1 0x7bfff7bdee12121b 0xffffffff80000fc3 0xfbfffffffe00003f

def z605 : W := mkw 0xe615338d72703904 0xa39854ce35c9c0e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z606 : W := mkw 0x0841ffff94141e01 0xb82107fffe505078 0x0001ffff80000e02 0x080007fffe000038

def z607 : W := mkw 0x000214a09c1c0e00 0x0000085282707038 0x460e3fe3bc7c0e32 0xbd1838ff8ef1f038

def z608 : W := mkw 0x3eddeb5b00000001 0x78fb77ad6c000000 0x3e0fffff80000000 0x28f83ffffe000000

def z609 : W := mkw 0x000015ad94141e00 0x80000056b6505078 0x46003fffbc700e22 0xad1800fffef1c038

def z610 : W := mkw 0xec01ba8072d00984 0x23b006ea01cb4026 0xfe01f38073f001e1 0x43f807ce01cfc007

def z611 : W := mkw 0x0000100010000800 0x0000004000400020 0x4000300030000e02 0x8d0000c000c00038

def z612 : W := mkw 0x0000000000000000 0x0000000000000000 0x000e0c6380000000 0xb80038318e000000

def z613 : W := mkw 0x021600006b6b6002 0x0408580001adad80 0x463e00007ffff03c 0xb518f80001ffffc0

def z614 : W := mkw 0x0040404000000000 0x0001010100000000 0x81c1c06000000000 0xda07070180000000

def z615 : W := mkw 0xc161605000000000 0x1305858140000000 0x81c1c00000000000 0x4207070000000000

def z616 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xb9fe0000438ff01c 0x52e7f800010e3fc0

def z617 : W := mkw 0x000204008d890490 0x0000081002362412 0x000000000f800000 0x00000000003e0000

def z618 : W := mkw 0xf7be14807ffb6d86 0x47def85201ffedb6 0xfffe00007fffffff 0xf7fff80001ffffff

def z619 : W := mkw 0x3e9e8b0b0b692003 0x68fa7a2c2c2da480 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z620 : W := mkw 0xc1637474fd8fdfd8 0x17058dd1d3f63f7f 0xc1f1f07c7f8fffdf 0xdf07c7c1f1fe3fff

def z621 : W := mkw 0x08008c0004800480 0x0020023000120012 0x0001cc0000000fc3 0x080007300000003f

def z622 : W := mkw 0x3e9e8c028fe92492 0x48fa7a300a3fa492 0x3e0e0c038ff00020 0x20f838300e3fc000

def z623 : W := mkw 0x3edecf6b8d8d86d1 0x68fb7b3dae36361b 0xbfcfcfe3cf8f8fdb 0xfeff3f3f8f3e3e3f

def z624 : W := mkw 0xf5a8000000000000 0x43d6a00000000000 0xb9c0000000000000 0x42e7000000000000

def z625 : W := mkw 0x18cac862890d8250 0x08632b218a243609 0xb9cfcc63800f8018 0xfae73f318e003e00

def z626 : W := mkw 0xffffef7b8c0c0601 0x7bffffbdee303018 0xffffffff8c0c0e12 0xfffffffffe303038

def z627 : W := mkw 0xd9e9e85200000000 0x1b67a7a148000000 0xf9fffc7f80000000 0xfbe7fff1fe000000

def z628 : W := mkw 0x0841ef7b848486d1 0x382107bdee12121b 0x0001ffff80000fc3 0x080007fffe00003f

def z629 : W := mkw 0xef77fffdfefeffcc 0xb7bddffff7fbfbff 0xffffffffffffffff 0xffffffffffffffff

def z630 : W := mkw 0xfde9ea5200000001 0x7bf7a7a948000000 0xb9cfcc6380000000 0xfae73f318e000000

def z631 : W := mkw 0x0841ea5200000001 0x382107a948000000 0x0001c00000000000 0x0000070000000000

def z632 : W := mkw 0xfcc9ea4200000000 0x2bf327a908000000 0xffcfffe380000000 0xfbff3fff8e000000

def z633 : W := mkw 0x13fe417b890d8251 0x584ff905ee243609 0x01fe007f800f8018 0x1007f801fe003e00

def z634 : W := mkw 0xfffecc628d8d86d0 0x4bfffb318a36361b 0xffffcc63cf8f8fdb 0xffffff318f3e3e3f

def z635 : W := mkw 0xc120102470065a00 0x0704804091c01968 0xc1f0307c700ffe1e 0xdf07c0c1f1c03ff8

def z636 : W := mkw 0xf7ff60506b6b6002 0x57dffd8141adad80 0xfffff07c7ffff03c 0xffffffc1f1ffffc0

def z637 : W := mkw 0x3e9e8e800ff92486 0x60fa7a3a003fe492 0x3e0e0f800ff00020 0x20f8383e003fc000

def z638 : W := mkw 0xe735339972500905 0x739cd4ce65c94024 0x4630339c30700020 0x0118c0ce70c1c000

def z639 : W := mkw 0x108a04208d8d86d0 0x004228108236361b 0xb9ce00004f8f8fdb 0xf6e73800013e3e3f

def z640 : W := mkw 0x0216000008282000 0x000858000020a080 0x060e00000c700020 0x201838000031c000

def z641 : W := mkw 0x0216052d8c2c3600 0x80085814b630b0d8 0x003e0c7f8c0c7e16 0xbc00f831fe3031f8

def z642 : W := mkw 0x129e15ad9d3d3e00 0x804a7856b674f4f8 0xfffe3ffffffffe3e 0xfffff8fffffffff8

def z643 : W := mkw 0xc801be8074900d84 0x232006fa01d24036 0xc001ff8070000fc3 0xcf0007fe01c0003f

def z644 : W := mkw 0x0000042084040600 0x0000001082101018 0x00000c6380000e02 0x080000318e000038

def z645 : W := mkw 0xfffffffbffdd8fd5 0x7bffffffefff763f 0xffffffffffff8ffb 0xfffffffffffffe3f

def z646 : W := mkw 0x18cbfee29d9d8fd4 0x28632ffb8a76763f 0xb9cfffe3cf8f8fdb 0xfee73fff8f3e3e3f

def z647 : W := mkw 0xe40200006b6b6002 0x0790080001adad80 0xfe0000007ffff03c 0xe7f8000001ffffc0

def z648 : W := mkw 0xe401328072500904 0x239004ca01c94024 0xfe0033807ff00020 0xe7f800ce01ffc000

def z649 : W := mkw 0xf7be000009090000 0x43def80000242400 0xfffe00004f8f8018 0xf7fff800013e3e00

def z650 : W := mkw 0x0002000008080000 0x0000080000202000 0x000e00000c0c0010 0xb400380000303000

def z651 : W := mkw 0x2614000002602002 0x4098500000098080 0x0600000000700020 0x001800000001c000

def z652 : W := mkw 0xed61fa747006db48 0x37b587e9d1c01b6d 0xfff1fffc700fffdf 0xffffc7fff1c03fff

def z653 : W := mkw 0xfffdfbdf10303801 0xfbfff7ef7c40c0e0 0xffffffffb0707024 0xfbfffffffec1c1c0

def z654 : W := mkw 0x0120000000024000 0x0404800000000900 0x01f00000000ff01c 0x1007c00000003fc0

def z655 : W := mkw 0x0120001400025008 0x1404800050000940 0x0030001c00007004 0x0000c000700001c0

def z656 : W := mkw 0x0000108072500904 0x0000004201c94024 0x0000000030700020 0x0000000000c1c000

def z657 : W := mkw 0xc121301470025908 0x170484c051c00964 0xc031f01c70007fc7 0xcf00c7c071c001ff

def z658 : W := mkw 0xfde9ea5262c00185 0x7bf7a7a9498b0006 0xb9c1c000438001c1 0x42e70700010e0007

def z659 : W := mkw 0xc121303470065b08 0x170484c0d1c0196c 0x4030307c300c7e16 0x9d00c0c1f0c031f8

def z660 : W := mkw 0xee15bf8d76f03d84 0xa3b856fe35dbc0f6 0xfe31ff9c7ff07fe7 0xeff8c7fe71ffc1ff

def z661 : W := mkw 0xfde9fa767006db49 0x7ff7a7e9d9c01b6d 0xf9f1f07c700fffdf 0xdfe7c7c1f1c03fff

def z662 : W := mkw 0xc961fc76f486dfd8 0x1f2587f1dbd21b7f 0xc1f1fc7ff00fffdf 0xdf07c7f1ffc03fff

def z663 : W := mkw 0xc161607000048240 0x13058581c0001209 0xc1f1f07c400f8fdb 0xdf07c7c1f1003e3f

def z664 : W := mkw 0x0376417d882ef248 0x940dd905f620bbc9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z665 : W := mkw 0x025655ed9c3cbe40 0x80095957b670f2f9 0xc7fffffffc7fffff 0xff1ffffffff1ffff

def z666 : W := mkw 0xfe9dab0b00000001 0x6bfa76ac2c000000 0xfe0fff8380000000 0xebf83ffe0e000000

def z667 : W := mkw 0xfcc9ea4263c181d4 0x2bf327a9098f0607 0xb9c1c000438381c9 0x42e70700010e0e07

def z668 : W := mkw 0xfde9ea52018180d1 0x7bf7a7a948060603 0xb9c1c000438381c9 0x42e70700010e0e07

def z669 : W := mkw 0xc961fef47496dfcc 0x372587fbd1d25b7f 0xc1f1fffc700fffdf 0xdf07c7fff1c03fff

def z670 : W := mkw 0xc041706070048b40 0x030105c181c0122d 0xc1c1f060700f8fdb 0xdf0707c181c03e3f

def z671 : W := mkw 0xf7bc000063636002 0x47def000018d8d80 0xfff0000073f3f02c 0x43ffc00001cfcfc0

def z672 : W := mkw 0x021411ad10343a00 0x80085046b440d0e8 0x463033fc307c7e36 0x9d18c0cff0c1f1f8

def z673 : W := mkw 0xf7fe4062eb6fe252 0x4fdff9018badbf89 0xfffe0063fffff03c 0xf7fff8018fffffc0

def z674 : W := mkw 0xc161705070000900 0x130585c141c00024 0xc1f1f07c70000fc3 0xdf07c7c1f1c0003f

def z675 : W := mkw 0xf7fe40606b6fe242 0x47dff90181adbf89 0xffffc0607fffffff 0xffffff0181ffffff

def z676 : W := mkw 0xfffdfb7f10049b49 0x7bfff7edfc40126d 0xffffffff80000fc3 0xfbfffffffe00003f

def z677 : W := mkw 0xf5a8000063434002 0x47d6a000018d0d00 0xf9f00000738ff01c 0xd7e7c00001ce3fc0

def z678 : W := mkw 0x0000040004800480 0x0000001000120012 0x000000004f800fc3 0x04000000013e003f

def z679 : W := mkw 0xd1eb7076f90fdb58 0x1f47adc1dbe43f6d 0xc1fff07ff00fffdf 0xdf07ffc1ffc03fff

def z680 : W := mkw 0x0214158914100c00 0x0008505624504030 0x463e3fffbc700e22 0xbd18f8fffef1c038

def z681 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x46003f803c7c7e36 0xad1800fe00f1f1f8

def z682 : W := mkw 0x021415ad94141e00 0x80085056b6505078 0x463e3fff80000e02 0xb918f8fffe000038

def z683 : W := mkw 0xe521221000000001 0x7394848840000000 0x0000000000000000 0x0000000000000000

def z684 : W := mkw 0xc001200060000100 0x0300048001800004 0x8001c000400001c1 0x4200070001000007

def z685 : W := mkw 0x1adecc628dada6d0 0x086b7b318a36b69b 0xffffcc63ffffffff 0xffffff318fffffff

def z686 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0x380fcc638f800fc3 0x28e03f318e3e003f

def z687 : W := mkw 0x13be00006b6b6002 0x444ef80001adad80 0x01fe00007ffff03c 0x1407f80001ffffc0

def z688 : W := mkw 0xf7be10247b6f7a02 0x47def84091edbde8 0xfffe307c7ffffe3e 0xfffff8c1f1fffff8

def z689 : W := mkw 0x13be0000092b6002 0x444ef8000024ad80 0xb9fe00004f8ff01c 0xf6e7f800013e3fc0

def z690 : W := mkw 0x2400000002400000 0x0090000000090000 0x3e0000000ff00020 0x20f80000003fc000

def z691 : W := mkw 0xf5a8000063434002 0x47d6a000018d0d00 0xffc000007ff38028 0xe7ff000001ffce00

def z692 : W := mkw 0x0000000062c00184 0x00000000018b0006 0x00000000438001c1 0x00000000010e0007

def z693 : W := mkw 0xd1aa0000690b4000 0x0746a80001a42d00 0xf9fe00007f8ff01c 0xf7e7f80001fe3fc0

def z694 : W := mkw 0x0216112d982c3a00 0x80085844b660b0e8 0x403e307fb00c7e16 0x9d00f8c1fec031f8

def z695 : W := mkw 0xffbe8b0b6b6b6003 0x6ffefa2c2dadad80 0xfffe0f83fffff03c 0xf7fff83e0fffffc0

def z696 : W := mkw 0x004244608c0c8640 0x0001091182303219 0x81cfcc63cc0f8fdb 0xfe073f318f303e3f

def z697 : W := mkw 0xec01ba0070000900 0x23b006e801c00024 0xfe01ff8070000fc3 0xeff807fe01c0003f

def z698 : W := mkw 0x3e9c8f8b06d00485 0x68fa723e2c1b4012 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z699 : W := mkw 0x108a000009090000 0x0042280000242400 0x01ce0000000f8018 0x1007380000003e00

def z700 : W := mkw 0x0001328010100904 0x200004ca00404024 0x0000338000000000 0x000000ce00000000

def z701 : W := mkw 0x13fe4074092ff24a 0x544ff901d024bfc9 0x01fe007c000ff01c 0x1007f801f0003fc0

def z702 : W := mkw 0xffffffffff7f7e03 0xfffffffffffdfdf8 0xfffffffffffffe3e 0xfffffffffffffff8

def z703 : W := mkw 0x021605298c0c0600 0x00085814a6303018 0x463e3fff8c0c0e12 0xbd18f8fffe303038

def z704 : W := mkw 0xec41fef476d49fcc 0x33b107fbd1db527f 0xfe01fffc7ff00fe3 0xeff807fff1ffc03f

def z705 : W := mkw 0x021615adfefc3f84 0x80085856b7fbf0fe 0x463e3ffffffc7ff7 0xbd18f8fffffff1ff

def z706 : W := mkw 0xf7bf30007b6b6902 0x47defcc001edada4 0xfffff0007fffffff 0xffffffc001ffffff

def z707 : W := mkw 0xee17ab2deaec3384 0xa3b85eacb7abb0ce 0xb83fc07fc38c71d5 0x52e0ff01ff0e31c7

def z708 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xfe01f3807ff00fe3 0x47f807ce01ffc03f

def z709 : W := mkw 0x369e00006b6b6002 0x44da780001adad80 0xbfce00007ffff03c 0xf6ff380001ffffc0

def z710 : W := mkw 0x016040740006d248 0x14058101d0001b49 0x01f1c07c000fffdf 0x1807c701f0003fff

def z711 : W := mkw 0xf5a815adf7575e02 0xc7d6a056b7dd5d78 0xb9c03fffc3838e0a 0x4ae700ffff0e0e38

def z712 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffffc00f8018 0xffffffffff003e00

def z713 : W := mkw 0x021615891c382c00 0x000858562470e0b0 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z714 : W := mkw 0x18c8cc62048486c0 0x086323318812121b 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z715 : W := mkw 0x000214a49c3cbf48 0x800008529270f2fd 0x000000003c7c7ff7 0x0400000000f1f1ff

def z716 : W := mkw 0xe56172747006db49 0x779585c9d1c01b6d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z717 : W := mkw 0xec01be8476d01d84 0x23b006fa11db4076 0xfe31ff9c7ff07fe7 0xeff8c7fe71ffc1ff

def z718 : W := mkw 0x0334011900000001 0x500cd00464000000 0x463e3fff80000000 0xb918f8fffe000000

def z719 : W := mkw 0xfffdeb5b62400001 0x7bfff7ad6d890000 0xffffffffb0700020 0xfbfffffffec1c000

def z720 : W := mkw 0xc37765d9ec3ae548 0x970ddd9767b0eb95 0x87cfcf83cc7381e9 0x621f3f3e0f31ce07

def z721 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x463e3fffbc7c7034 0x3118f8fffef1f1c0

def z722 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x81f1c07c700fffdf 0x5607c701f1c03fff

def z723 : W := mkw 0x1bfdeb5b00000001 0x786ff7ad6c000000 0x47ffffff80000000 0xb91ffffffe000000

def z724 : W := mkw 0x1adcd9cf11b1b8d0 0x886b73673c46c6e3 0xfff1f39c73f3f1ed 0x43ffc7ce71cfcfc7

def z725 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xf9fffc7fcf8f8fdb 0xffe7fff1ff3e3e3f

def z726 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffffc0000fc3 0xffffffffff00003f

def z727 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xfe0fffe3fff00fe3 0xfff83fff8fffc03f

def z728 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9cfcc63cf838fcb 0x6ae73f318f3e0e3f

def z729 : W := mkw 0xcb75eb5b00000001 0x3b2dd7ad6c000000 0xc7ffffff80000000 0xfb1ffffffe000000

def z730 : W := mkw 0x0214010900000000 0x0008500424000000 0x060e3fff80000000 0x281838fffe000000

def z731 : W := mkw 0xfffdeb5b00024001 0x7ffff7ad6c000900 0xffffffff800ff01c 0xfbfffffffe003fc0

def z732 : W := mkw 0x18cacce28dbda6d0 0x88632b338a36f69b 0xb9cfcc63cfff8ffb 0xfee73f318f3ffe3f

def z733 : W := mkw 0xd9abbc16fd8b5d98 0x1f66aef05bf62d76 0x783e3c1fbf807004 0x21e0f8f07efe01c0

def z734 : W := mkw 0xfde9ea5262c2c1cd 0x7ff7a7a9498b0b07 0xb9c1c000438381c9 0x42e70700010e0e07

def z735 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xffffc0007fffffff 0xffffff0001ffffff

def z736 : W := mkw 0x108a00006b6b6002 0x0442280001adad80 0xb9c000007ffff03c 0x46e7000001ffffc0

def z737 : W := mkw 0xc121301470025908 0x170484c051c00964 0xc1f1f01c700fffdf 0xdf07c7c071c03fff

def z738 : W := mkw 0x000214a49cbc3f84 0x800008529272f0fe 0x000000003c7c7ff7 0x0400000000f1f1ff

def z739 : W := mkw 0x000214a4ffdfdfdc 0x0400085293ff7f7f 0x000000007fffffff 0x0400000001ffffff

def z740 : W := mkw 0x1addeb5b00000001 0x786b77ad6c000000 0x000fffff80000000 0x08003ffffe000000

def z741 : W := mkw 0xf7be010b6b6b6003 0x4fdef8042dadad80 0xfffe0003fffff03c 0xf7fff8000fffffc0

def z742 : W := mkw 0x3eddeb5b00000001 0x78fb77ad6c000000 0x7e3fffff80000000 0xb9f8fffffe000000

def z743 : W := mkw 0x0a148b0b00000001 0x2828522c2c000000 0x463e3fff80000000 0xb918f8fffe000000

def z744 : W := mkw 0x3e9c9b2f7006db49 0x6cfa726cbdc01b6d 0x3e0e0f83f00fffdf 0x24f8383e0fc03fff

def z745 : W := mkw 0x13bc010900000000 0x404ef00424000000 0x47fe3fff80000000 0xb91ff8fffe000000

def z746 : W := mkw 0xef35ab1900000001 0x73bcd6ac64000000 0xfe3fffff80000000 0xfbf8fffffe000000

def z747 : W := mkw 0x2c01be8076d00d84 0x20b006fa01db4036 0x3e01ff807ff00fe3 0x2cf807fe01ffc03f

def z748 : W := mkw 0xc16170f47016db48 0x170585c3d1c05b6d 0xc7f1f3fc707fffff 0xdf1fc7cff1c1ffff

def z749 : W := mkw 0xc121302470065b00 0x070484c091c0196c 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z750 : W := mkw 0xfde9ea5262424003 0x7ff7a7a949890900 0xb9c1c00000000000 0x42e7070000000000

def z751 : W := mkw 0x2d60cef406d6d6cc 0x34b5833bd01b5b5b 0x3ff00ffc0ffff03c 0x30ffc03ff03fffc0

def z752 : W := mkw 0xec01ae8006d00484 0x23b006ba001b4012 0xfe01ff804ff00fe3 0xeff807fe013fc03f

def z753 : W := mkw 0xe73727398d8d86d1 0x739cdc9ce636361b 0x4630339c4f8f8fdb 0x0518c0ce713e3e3f

def z754 : W := mkw 0x000214a49f7d3e02 0x80000852927df4f8 0x000000003ffc7e36 0x0400000000fff1f8

def z755 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xfe31fffc7ff00fe3 0xfff8c7fff1ffc03f

def z756 : W := mkw 0xf4cb72e2fb5d8b54 0x2bd32dcb8bed762d 0x47ce33e3b07f8038 0x111f38cf8ec1fe00

def z757 : W := mkw 0xe56170747246db4a 0x579585c1d1c91b6d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z758 : W := mkw 0xf5aa00006b4b4000 0x07d6a80001ad2d00 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z759 : W := mkw 0x0254415b00000001 0x180951056c000000 0x463e3fff80000000 0xb918f8fffe000000

def z760 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0xc7fe3ffffc7ffe3e 0xff1ff8fffff1fff8

def z761 : W := mkw 0x0a14890900000000 0x0028522424000000 0xfe3fffff80000000 0xfbf8fffffe000000

def z762 : W := mkw 0x129c010900000000 0x004a700424000000 0xfffe3fff80000000 0xfbfff8fffe000000

def z763 : W := mkw 0x021614a49c3c3e00 0x800858529270f0f8 0x463000003c7c7e36 0x0518c00000f1f1f8

def z764 : W := mkw 0x0841ffff14949fcd 0x382107fffc52527f 0x0001ffff80000fc3 0x080007fffe00003f

def z765 : W := mkw 0x021615ad9dbd3e90 0x80085856b676f4fa 0x463e3fffbffc7e36 0xbd18f8fffefff1f8

def z766 : W := mkw 0xfffdeb5b63c181d5 0x7bfff7ad6d8f0607 0xffffffffc38381c9 0xfbffffffff0e0e07

def z767 : W := mkw 0x1bbfbe801dbb6d86 0x646efefa0076edb6 0x01ffff80000fffdf 0x1807fffe00003fff

def z768 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0x7e01ff803ff00fe3 0x29f807fe00ffc03f

def z769 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x00000000000c7e16 0x00000000000031f8

def z770 : W := mkw 0xfffdeb5b6183c1d9 0x7ffff7ad6d860f07 0xffffffffc38381c9 0xfbffffffff0e0e07

def z771 : W := mkw 0xfffdeb5b63434003 0x7ffff7ad6d8d0d00 0xfffffffff38ff01c 0xffffffffffce3fc0

def z772 : W := mkw 0xfffdeb5b0002c049 0x7ffff7ad6c000b01 0xffffffff80038008 0xfbfffffffe000e00

def z773 : W := mkw 0xd3be0000692b6000 0x074ef80001a4ad80 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z774 : W := mkw 0x000214a49c3cbe40 0x800008529270f2f9 0x000000007c7fffff 0x0400000001f1ffff

def z775 : W := mkw 0xfffdeb5b62626003 0x7ffff7ad6d898980 0xfffffffff07ff03c 0xffffffffffc1ffc0

def z776 : W := mkw 0xfde9ea5263c3c0d3 0x7ff7a7a9498f0f03 0xb9c1c000438381c9 0x42e70700010e0e07

def z777 : W := mkw 0xe56172747246db4c 0x379585c9d1c91b6d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z778 : W := mkw 0xfde9ea5263c3c1dc 0x3ff7a7a9498f0f07 0xb9c1c000438381c9 0x42e70700010e0e07

def z779 : W := mkw 0x000214a49dbd3e90 0x800008529276f4fa 0x000000003ffc7e36 0x0400000000fff1f8

def z780 : W := mkw 0xec01ae8066d00584 0x23b006ba019b4016 0xbe01cf804ff00fe3 0xeef8073e013fc03f

def z781 : W := mkw 0x18c8cc42058184d0 0x0863233108160613 0xb9cfcc63cf838fcb 0xfee73f318f3e0e3f

def z782 : W := mkw 0x36df70741b6dbb4a 0x50db7dc1d06db6ed 0x3e0ff07c0ff00fe3 0x28f83fc1f03fc03f

def z783 : W := mkw 0x2c009e8016d00c84 0x20b0027a005b4032 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z784 : W := mkw 0x129e00006b6b6002 0x044a780001adad80 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z785 : W := mkw 0xe735339d7252590d 0x779cd4ce75c94964 0x4630339c30707024 0x0118c0ce70c1c1c0

def z786 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xfffe3f807ffff03c 0xfffff8fe01ffffc0

def z787 : W := mkw 0x18c9eb5b00000001 0x386327ad6c000000 0x01cfffff80000000 0x18073ffffe000000

def z788 : W := mkw 0x12dc414b00000000 0x084b71052c000000 0x47fe3fff80000000 0xb91ff8fffe000000

def z789 : W := mkw 0x0a54c94b00000000 0x082953252c000000 0x463fffff80000000 0xb918fffffe000000

def z790 : W := mkw 0x108a000009292000 0x004228000024a480 0xb9ce00007ffff03c 0xf6e7380001ffffc0

def z791 : W := mkw 0x0255615900000000 0x1009558564000000 0x463fffff80000000 0xb918fffffe000000

def z792 : W := mkw 0x000214a4fe7c3e00 0x8000085293f9f0f8 0x000000007ffc7e36 0x0400000001fff1f8

def z793 : W := mkw 0x13fc55db76d00d85 0x584ff1576ddb4036 0x01fe007ffff00fe3 0x1407f801ffffc03f

def z794 : W := mkw 0x000214a4ffff7f86 0x8400085293fffdfe 0x000000007fffffff 0x0400000001ffffff

def z795 : W := mkw 0x000214a49efc3e84 0x80000852927bf0fa 0x000000003ffc7e36 0x0400000000fff1f8

def z796 : W := mkw 0xfde9ea526343c14b 0x7ff7a7a9498d0f05 0xb9c1c000438381c9 0x42e70700010e0e07

def z797 : W := mkw 0xf5aa00006b6b6002 0x47d6a80001adad80 0xf9f000007ffff03c 0xd7e7c00001ffffc0

def z798 : W := mkw 0xef74cc62e6e6e6d2 0x4fbdd3318b9b9b9b 0x4631cc63b0707fe7 0x0918c7318ec1c1ff

def z799 : W := mkw 0xfffdeb5b63434003 0x7ffff7ad6d8d0d00 0xfffffffffff38028 0xffffffffffffce00

def z800 : W := mkw 0x2614030900000001 0x6098500c24000000 0x463e3fff80000000 0xb918f8fffe000000

def z801 : W := mkw 0x021605298c2c2600 0x00085814a630b098 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z802 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0xfe3e3ffffffc7e36 0xfff8f8fffffff1f8

def z803 : W := mkw 0x10ca4062890d8250 0x084329018a243609 0xb9cfc063cf8f8fdb 0xfee73f018f3e3e3f

def z804 : W := mkw 0x0843eb5b6b6b6003 0x3c210fad6dadad80 0x0001fffffffff03c 0x0c0007ffffffffc0

def z805 : W := mkw 0xd1aa00006b6b6002 0x0746a80001adad80 0xf9fe00007ffff03c 0xf7e7f80001ffffc0

def z806 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xbe01cf807ff00fe3 0x66f8073e01ffc03f

def z807 : W := mkw 0xe401348076500d00 0x039004d201d94034 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z808 : W := mkw 0x18cacc628dada6d0 0x08632b318a36b69b 0xb9cfcc63ffffffff 0xfee73f318fffffff

def z809 : W := mkw 0x0841eb5b00000001 0x382107ad6c000000 0x000fffff80000000 0xb8003ffffe000000

def z810 : W := mkw 0xee55eb5b00000001 0x3bb957ad6c000000 0xfe3fffff80000000 0xfbf8fffffe000000

def z811 : W := mkw 0xfcc9eb5b00000001 0x3bf327ad6c000000 0xffcfffff80000000 0xfbff3ffffe000000

def z812 : W := mkw 0xd9e9eb5b00000001 0x3b67a7ad6c000000 0xf9ffffff80000000 0xfbe7fffffe000000

def z813 : W := mkw 0xf7bf23196b6b6003 0x77defc8c65adad80 0xfffe3ffffffff03c 0xfffff8ffffffffc0

def z814 : W := mkw 0x1a9e8d0b8da92490 0x886a7a342e36a492 0x380e0c038f800000 0x20e038300e3e0000

def z815 : W := mkw 0x3e9e8d8b8ff92492 0xc8fa7a362e3fe492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z816 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xfffe0c63fffff03c 0xfffff8318fffffc0

def z817 : W := mkw 0x369e00000b692002 0x40da7800002da480 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z818 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xffcfcc63ffff8ffb 0xffff3f318ffffe3f

def z819 : W := mkw 0x0216158d9c383c00 0x800858563670e0f0 0x463e3fffbc707024 0xb918f8fffef1c1c0

def z820 : W := mkw 0x13fe417f092ff24b 0x5c4ff905fc24bfc9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z821 : W := mkw 0xfdebfef69c3c3e01 0xfbf7affbda70f0f8 0xb9c1c0003c7c7e36 0x46e7070000f1f1f8

def z822 : W := mkw 0xfffdeb5b62c00185 0x7bfff7ad6d8b0006 0xfffffffffff001e1 0xffffffffffffc007

def z823 : W := mkw 0xec01be82f6d00d94 0x2bb006fa0bdb4036 0xfe01ff83fff00fe3 0xeff807fe0fffc03f

def z824 : W := mkw 0xf7bd231900000001 0x73def48c64000000 0xfffe3fff80000000 0xfbfff8fffe000000

def z825 : W := mkw 0xf7fc415b00000001 0x5bdff1056c000000 0xfffe3fff80000000 0xfbfff8fffe000000

def z826 : W := mkw 0x021415ad94343e00 0x80085056b650d0f8 0x463e3fffb0707e26 0xb918f8fffec1c1f8

def z827 : W := mkw 0xc16170741006db48 0x170585c1d0401b6d 0xc1f1f07c000fffdf 0xdb07c7c1f0003fff

def z828 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9cfcc63c38f8fdb 0x5ae73f318f0e3e3f

def z829 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9cfc063cf8f8fdb 0x56e73f018f3e3e3f

def z830 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xffc1ff807fff8ffb 0xffff07fe01fffe3f

def z831 : W := mkw 0xf7be0109eb6b6002 0xc7def80427adad80 0xfffe0003fffff03c 0xf7fff8000fffffc0

def z832 : W := mkw 0xf7bf20106b6b6002 0x57defc8041adad80 0xfffe301c7ffff03c 0xf7fff8c071ffffc0

def z833 : W := mkw 0xe734010900000000 0x439cd00424000000 0x463e3fff80000000 0xb918f8fffe000000

def z834 : W := mkw 0xfffdeb5b00800081 0x7bfff7ad6c020002 0xffffffffc38001c1 0xfbffffffff0e0007

def z835 : W := mkw 0xf7fd635b00000001 0x7bdff58d6c000000 0x47fe3fff80000000 0xb91ff8fffe000000

def z836 : W := mkw 0x18cac862898d82d0 0x08632b218a26360b 0xb9cfc063c38f8fdb 0xdee73f018f0e3e3f

def z837 : W := mkw 0xc161705070024900 0x170585c141c00924 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z838 : W := mkw 0x021615ad9cbcbed0 0x80085856b672f2fb 0x463e3fffbc7c7ff7 0xbd18f8fffef1f1ff

def z839 : W := mkw 0xe40214a4fe7c3e00 0x8390085293f9f0f8 0xfe0000007ffc7e36 0xe7f8000001fff1f8

def z840 : W := mkw 0x2c01be8016d00d84 0x20b006fa005b4036 0xbe01ff804ff00fe3 0xeef807fe013fc03f

def z841 : W := mkw 0xc215210900000000 0x0308548424000000 0xc63fffff80000000 0xfb18fffffe000000

def z842 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xc1f1f01c700fffdf 0x4707c7c071c03fff

def z843 : W := mkw 0xfeddeb4b00000000 0x2bfb77ad2c000000 0xffffffff80000000 0xfbfffffffe000000

def z844 : W := mkw 0xfffdeb5b00008149 0x7bfff7ad6c000205 0xffffffff800001c1 0xfbfffffffe000007

def z845 : W := mkw 0x000214a49cbcbed0 0x800008529272f2fb 0x000000003c7c7ff7 0x0400000000f1f1ff

def z846 : W := mkw 0x0041707410049b48 0x100105c1d040126d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z847 : W := mkw 0x18c8cc62858586d0 0x086323318a16161b 0xb9cfcc63c3838fcb 0xfae73f318f0e0e3f

def z848 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x41f1f07c300fffdf 0x1907c7c1f0c03fff

def z849 : W := mkw 0xfffdeb5b62400105 0x7bfff7ad6d890004 0xffffffff80000000 0xfbfffffffe000000

def z850 : W := mkw 0xf7bf22106b6b6003 0x77defc8841adad80 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z851 : W := mkw 0x0214010900000000 0x0008500424000000 0x463e3fffbc700020 0xbd18f8fffef1c000

def z852 : W := mkw 0xfffdeb5b63c34187 0x7ffff7ad6d8f0d06 0xffffffffc38381c9 0xfbffffffff0e0e07

def z853 : W := mkw 0xfffdeb5b62424001 0x7ffff7ad6d890900 0xfffffffffffff03c 0xffffffffffffffc0

def z854 : W := mkw 0xfffdeb5b60024109 0x7ffff7ad6d800904 0xffffffff80000000 0xfbfffffffe000000

def z855 : W := mkw 0x0841fef694949fdc 0x382107fbda52527f 0x0001ffff80000fc3 0x080007fffe00003f

def z856 : W := mkw 0x0a55eb5b00000001 0x382957ad6c000000 0x060fffff80000000 0x28183ffffe000000

def z857 : W := mkw 0x18cacc668dadb6d0 0x88632b319a36b6db 0xb9cfcc63cf8fffdf 0xfee73f318f3e3fff

def z858 : W := mkw 0x0000010900000000 0x0000000424000000 0x000e3fff80000000 0xb80038fffe000000

def z859 : W := mkw 0x13fc415b00000001 0x584ff1056c000000 0x01fe3fff80000000 0x1807f8fffe000000

def z860 : W := mkw 0xee15ab0962c00184 0x23b856ac258b0006 0xfe3fffffc38001c1 0xfbf8ffffff0e0007

def z861 : W := mkw 0xf5aa14a4ff7f7e02 0xc7d6a85293fdfdf8 0xb9c000007ffffe3e 0x46e7000001fffff8

def z862 : W := mkw 0xf7be01096b6b6002 0x47def80425adad80 0xfffe0f83fffff03c 0xf7fff83e0fffffc0

def z863 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xfffe307c7ffff03c 0xfffff8c1f1ffffc0

def z864 : W := mkw 0x3ffccb5b00000001 0x78fff32d6c000000 0x7ffe3fff80000000 0xb9fff8fffe000000

def z865 : W := mkw 0xe401328072500904 0x239004ca01c94024 0xfe01f3807ff00fe3 0xeff807ce01ffc03f

def z866 : W := mkw 0xc16170747246db48 0x170585c1d1c91b6d 0xc1f1f07c7fffffff 0xdf07c7c1f1ffffff

def z867 : W := mkw 0x12de416b892da250 0x884b7905ae24b689 0x01ce0063800f8018 0x100738018e003e00

def z868 : W := mkw 0x1bfdeb5b00000001 0x786ff7ad6c000000 0xb9ffffff80000000 0xfae7fffffe000000

def z869 : W := mkw 0xc16170f47256db4c 0x170585c3d1c95b6d 0xc1f1f07c707fffff 0xdf07c7c1f1c1ffff

def z870 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xc7f1fffc700fffdf 0xff1fc7fff1c03fff

def z871 : W := mkw 0x0215231900000001 0x3008548c64000000 0x463e3fff80000000 0xb918f8fffe000000

def z872 : W := mkw 0xc16050647006da40 0x0705814191c01b69 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z873 : W := mkw 0xc16374f4fc3eff48 0x97058dd3d3f0fbfd 0x81c1c0007c7fffff 0x4607070001f1ffff

def z874 : W := mkw 0x13fe416f892ff252 0xcc4ff905be24bfc9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z875 : W := mkw 0xed21be9076d24d8c 0x37b486fa41db4936 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z876 : W := mkw 0x000214a4fe7c3f04 0x8000085293f9f0fc 0x000000003c7c7e36 0x0400000000f1f1f8

def z877 : W := mkw 0x000214a4ff7fff4a 0x8400085293fdfffd 0x000000007fffffff 0x0400000001ffffff

def z878 : W := mkw 0x18cacee28d9d86d4 0x28632b3b8a36761b 0xb9cfcfe3cf8f8fdb 0xfee73f3f8f3e3e3f

def z879 : W := mkw 0x18c8c862018582d0 0x086323218806160b 0xb9cfcc63c38f8fdb 0xfee73f318f0e3e3f

def z880 : W := mkw 0xf69e00006b692000 0x03da780001ada480 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z881 : W := mkw 0xf48a00006b6b6002 0x07d2280001adad80 0xffce00007ffff03c 0xf7ff380001ffffc0

def z882 : W := mkw 0x021615ad9d3dbe50 0x80085856b674f6f9 0x463e3fffbc7ffe3e 0xbd18f8fffef1fff8

def z883 : W := mkw 0xed21be8076d00d84 0x23b486fa01db4036 0xfff1ff807ff00fe3 0xffffc7fe01ffc03f

def z884 : W := mkw 0xffbc8b0b00000001 0x6bfef22c2c000000 0xfffe3fff80000000 0xfbfff8fffe000000

def z885 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x463e3fffb07c7e36 0x1918f8fffec1f1f8

def z886 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x403000003c7c7e36 0x9500c00000f1f1f8

def z887 : W := mkw 0xed21be8076d24d84 0x27b486fa01db4936 0xffc1ff807ff38feb 0xefff07fe01ffce3f

def z888 : W := mkw 0x0a15ab0900000000 0x202856ac24000000 0x463fffff80000000 0xb918fffffe000000

def z889 : W := mkw 0x0841fffd94949fcc 0xb02107fff652527f 0x0001ffff80000fc3 0x080007fffe00003f

def z890 : W := mkw 0xf7be01196b6b6003 0x57def80465adad80 0xfffe001c7ffff03c 0xf7fff80071ffffc0

def z891 : W := mkw 0x13fe417f892ff258 0x9c4ff905fe24bfc9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z892 : W := mkw 0x18cacc428d8984d0 0x08632b310a362613 0xb9cfcc03cf838fcb 0xeee73f300f3e0e3f

def z893 : W := mkw 0x37be00000b6b6002 0x44def800002dad80 0x7ffe00003ffff03c 0xb5fff80000ffffc0

def z894 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0x7ffe3fff80000000 0x31fff8fffe000000

def z895 : W := mkw 0xf7be01096b6b6002 0x47def80425adad80 0xfffe007ffffff03c 0xf7fff801ffffffc0

def z896 : W := mkw 0x000214a49d3dbe50 0x800008529274f6f9 0x000000003c7ffe3e 0x0400000000f1fff8

def z897 : W := mkw 0x016170747006db48 0x140585c1d1c01b6d 0x01f1f07c700fffdf 0x1c07c7c1f1c03fff

def z898 : W := mkw 0xc16040746006d248 0x17058101d1801b49 0xc1f1c07c700fffdf 0xdf07c701f1c03fff

def z899 : W := mkw 0x000214a4fdbfffd8 0x8400085293f6ffff 0x000000007fffffff 0x0400000001ffffff

def z900 : W := mkw 0x129c010b00000001 0x484a70042c000000 0x463e3fff80000000 0xb918f8fffe000000

def z901 : W := mkw 0xec01be8014900c80 0x23b006fa00524032 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z902 : W := mkw 0xd3fd615b00000001 0x5b4ff5856c000000 0xc7ffffff80000000 0xfb1ffffffe000000

def z903 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffffcf800000 0xffffffffff3e0000

def z904 : W := mkw 0x0216118d18383800 0x800858463460e0e0 0x463e3fffbc7c7034 0xbd18f8fffef1f1c0

def z905 : W := mkw 0xf5a8000063434002 0x47d6a000018d0d00 0xfff000007ffff03c 0xf7ffc00001ffffc0

def z906 : W := mkw 0x13be00006b6b6002 0x444ef80001adad80 0xb9fe00007ffff03c 0xf6e7f80001ffffc0

def z907 : W := mkw 0xe56170747246db48 0x179585c1d1c91b6d 0xc7f1f07c707fffff 0xdf1fc7c1f1c1ffff

def z908 : W := mkw 0x0214010900202000 0x0008500424008080 0x463e3fffb0707024 0xb918f8fffec1c1c0

def z909 : W := mkw 0xfeddeb5b00000001 0x7bfb77ad6c000000 0xfe0fffff80000000 0xebf83ffffe000000

def z910 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xfff000007ffff03c 0x47ffc00001ffffc0

def z911 : W := mkw 0xfffcc94b00000000 0x4bfff3252c000000 0xffffffff80000000 0xfbfffffffe000000

def z912 : W := mkw 0xfffdeb5b01810091 0x7bfff7ad6c060402 0xffffffff83800000 0xfbfffffffe0e0000

def z913 : W := mkw 0x188a8c028d890490 0x08622a300a362412 0xb9cfcc03cf8f8fdb 0xfee73f300f3e3e3f

def z914 : W := mkw 0x000214a4fefeffcc 0x8400085293fbfbff 0x000000007fffffff 0x0400000001ffffff

def z915 : W := mkw 0xe734010962626002 0x479cd00425898980 0x463e3fffb0707024 0xb918f8fffec1c1c0

def z916 : W := mkw 0x000214a49d9d9ed0 0x800008529276767b 0x000000004f8f8fdb 0x04000000013e3e3f

def z917 : W := mkw 0x021411ad10343a00 0x80085046b440d0e8 0x463e3fffb07c7e36 0xbd18f8fffec1f1f8

def z918 : W := mkw 0x18cacc668d8d96d0 0x08632b319a36365b 0xb9ffcc7fcf8fffdf 0xfee7ff31ff3e3fff

def z919 : W := mkw 0xf7be01096b6b6002 0x47def80425adad80 0xfffe339c7ffff03c 0xf7fff8ce71ffffc0

def z920 : W := mkw 0x3e9e8f8b0ff92487 0x68fa7a3e2c3fe492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z921 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xb9cfcc03cf8f8fdb 0x66e73f300f3e3e3f

def z922 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xbe01ff804ff00fe3 0x6af807fe013fc03f

def z923 : W := mkw 0xed21be9476d25d8c 0x37b486fa51db4976 0xfff1ff9c7fffffff 0xffffc7fe71ffffff

def z924 : W := mkw 0x18cadce69dbdbed0 0x88632b739a76f6fb 0xb9c1c0007fffffff 0x46e7070001ffffff

def z925 : W := mkw 0xc335211900000000 0x130cd48464000000 0x463e3fff80000000 0xb918f8fffe000000

def z926 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xbfce00007ffff03c 0x66ff380001ffffc0

def z927 : W := mkw 0xc1617076f006db58 0x1f0585c1dbc01b6d 0xc1f1f07ff00fffdf 0xdf07c7c1ffc03fff

def z928 : W := mkw 0xfffdeb5b60000001 0x7bfff7ad6d800000 0xfffffffff0000000 0xffffffffffc00000

def z929 : W := mkw 0x188a8c208d8d0680 0x00622a308236341a 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z930 : W := mkw 0xf7bc000062424000 0x47def00001890900 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z931 : W := mkw 0xec008e8066d00484 0x23b0023a019b4012 0xfe01cf807ff00fe3 0xeff8073e01ffc03f

def z932 : W := mkw 0xef75eb5b00000001 0x7bbdd7ad6c000000 0x463fffff80000000 0xb918fffffe000000

def z933 : W := mkw 0x13fe417d892ff24a 0xd44ff905f624bfc9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z934 : W := mkw 0x0214010900000000 0x0008500424000000 0x003e3fff80000000 0x1800f8fffe000000

def z935 : W := mkw 0x0801be8014900d84 0x202006fa00524036 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z936 : W := mkw 0xe734000062626002 0x479cd00001898980 0xfff000007ffff03c 0xf7ffc00001ffffc0

def z937 : W := mkw 0xfffdeb5b60024001 0x7ffff7ad6d800900 0xffffffffb0007004 0xfbfffffffec001c0

def z938 : W := mkw 0xfffdeb5b00226003 0x7ffff7ad6c008980 0xffffffff80007004 0xfbfffffffe0001c0

def z939 : W := mkw 0xfffdeb5b62c2c1cd 0x7ffff7ad6d8b0b07 0xffffffffc38381c9 0xfbffffffff0e0e07

def z940 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xbfcfffff80000000 0x6aff3ffffe000000

def z941 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xc1fffc7ff00fffdf 0xff07fff1ffc03fff

def z942 : W := mkw 0x016050741006da48 0x14058141d0401b69 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z943 : W := mkw 0x0842cc608c8c86c0 0x00210b318232321b 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z944 : W := mkw 0xec01be9476d01d8c 0x33b006fa51db4076 0xfe01ff9c7ff00fe3 0xeff807fe71ffc03f

def z945 : W := mkw 0x016170741006db48 0x140585c1d0401b6d 0x81f1f07c400fffdf 0xde07c7c1f1003fff

def z946 : W := mkw 0x021615ad9cbc3e80 0x80085856b672f0fa 0x463e3ffffffc7ff7 0xbd18f8fffffff1ff

def z947 : W := mkw 0xfffdeb5b62626003 0x7ffff7ad6d898980 0xfffffffffff07024 0xffffffffffffc1c0

def z948 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xc7f1f07c7c7fffff 0xff1fc7c1f1f1ffff

def z949 : W := mkw 0xc16160746006d348 0x17058581d1801b4d 0x81f1c07c400fffdf 0xde07c701f1003fff

def z950 : W := mkw 0x1addeb5b00000001 0x386b77ad6c000000 0xffffffff80000000 0xfbfffffffe000000

def z951 : W := mkw 0xf5aa00006b6b6002 0x47d6a80001adad80 0xffc000007ffff03c 0xe7ff000001ffffc0

def z952 : W := mkw 0xe614010900000000 0x0398500424000000 0xfe3e3fff80000000 0xfbf8f8fffe000000

def z953 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0xb9fe00007ffff03c 0x56e7f80001ffffc0

def z954 : W := mkw 0xc16160706006c240 0x17058581c1801b09 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z955 : W := mkw 0xfffdeb5b008080d1 0x7bfff7ad6c020203 0xffffffff800001c1 0xfbfffffffe000007

def z956 : W := mkw 0xe56172747006db48 0x379585c9d1c01b6d 0xc7f1f3fc700fffdf 0xdf1fc7cff1c03fff

def z957 : W := mkw 0x021415ad14141e00 0x00085056b4505078 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z958 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xb9ffffff80000000 0x5ae7fffffe000000

def z959 : W := mkw 0xdbfde95b00000000 0x1b6ff7a56c000000 0xffffffff80000000 0xfbfffffffe000000

def z960 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0x463e3fffbc707e26 0x2918f8fffef1c1f8

def z961 : W := mkw 0x0216012d882c3200 0x80085804b620b0c8 0x463e3fffbc7c7034 0xbd18f8fffef1f1c0

def z962 : W := mkw 0xfffdeb5b02c00085 0x7bfff7ad6c0b0002 0xffffffff83800000 0xfbfffffffe0e0000

def z963 : W := mkw 0xe614010962400000 0x0398500425890000 0xfe3e3ffffff00020 0xfff8f8ffffffc000

def z964 : W := mkw 0x3ffdeb5b00000001 0x78fff7ad6c000000 0x3fffffff80000000 0x38fffffffe000000

def z965 : W := mkw 0xfffdeb5b01010001 0x7bfff7ad6c040400 0xffffffffc3838008 0xfbffffffff0e0e00

def z966 : W := mkw 0xfffdeb5b62400001 0x7bfff7ad6d890000 0xffffffffc3800000 0xfbffffffff0e0000

def z967 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x460000003c7c7e36 0xa518000000f1f1f8

def z968 : W := mkw 0xfffdeb5b00202001 0x7bfff7ad6c008080 0xffffffffb0707024 0xfbfffffffec1c1c0

def z969 : W := mkw 0x18c9eb5b00000001 0x386327ad6c000000 0x380fffff80000000 0x28e03ffffe000000

def z970 : W := mkw 0xec01be8016d00d84 0x23b006fa005b4036 0xfe01ff800ff00fe3 0xebf807fe003fc03f

def z971 : W := mkw 0x000214a4fc3e7f08 0x8400085293f0f9fc 0x000000003c7c7e36 0x0400000000f1f1f8

def z972 : W := mkw 0xe52200006b6b6002 0x0794880001adad80 0xfff000007ffff03c 0xf7ffc00001ffffc0

def z973 : W := mkw 0x004050647006db48 0x0401014191c01b6d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z974 : W := mkw 0x2e148b0900000000 0x20b8522c24000000 0x7e3e3fff80000000 0xb9f8f8fffe000000

def z975 : W := mkw 0xfe9dab0b00000001 0x6bfa76ac2c000000 0xfe3fffff80000000 0xfbf8fffffe000000

def z976 : W := mkw 0x13fe417b892fe253 0x5c4ff905ee24bf89 0x01fe007f800ff01c 0x1007f801fe003fc0

def z977 : W := mkw 0x0a55eb5b00000001 0x382957ad6c000000 0x003fffff80000000 0x1800fffffe000000

def z978 : W := mkw 0xec01ae0066c00480 0x23b006b8019b0012 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z979 : W := mkw 0xed21be9076d00d84 0x33b486fa41db4036 0xfe31ff9c7ff00fe3 0xeff8c7fe71ffc03f

def z980 : W := mkw 0x021615ad9d3d3e00 0x80085856b674f4f8 0x463e3ffffffffe3e 0xbd18f8fffffffff8

def z981 : W := mkw 0xe735331d7262790b 0x779cd4cc75c989e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z982 : W := mkw 0x3edccb4b00000001 0x68fb732d2c000000 0xffffffff80000000 0xfbfffffffe000000

def z983 : W := mkw 0x0254414900000000 0x0009510524000000 0xc7ffffff80000000 0xfb1ffffffe000000

def z984 : W := mkw 0xfffdeb5b6343c14b 0x7ffff7ad6d8d0f05 0xffffffffc38381c9 0xfbffffffff0e0e07

def z985 : W := mkw 0x000214a4fffffed2 0x8400085293fffffb 0x000000007fffffff 0x0400000001ffffff

def z986 : W := mkw 0xfffdeb5b6002c149 0x7ffff7ad6d800b05 0xfffffffff00ff1dd 0xffffffffffc03fc7

def z987 : W := mkw 0xe56172f47256db4c 0x379585cbd1c95b6d 0xfff1f3fc7fffffff 0xffffc7cff1ffffff

def z988 : W := mkw 0x000214a49d3f7e02 0x840008529274fdf8 0x000000003c7ffe3e 0x0400000000f1fff8

def z989 : W := mkw 0xfffdeb5b63c3c0d3 0x7ffff7ad6d8f0f03 0xffffffffc38381c9 0xfbffffffff0e0e07

def z990 : W := mkw 0xf7bf20006b6b6102 0x47defc8001adad84 0xffffc0007ffff1fd 0xf7ffff0001ffffc7

def z991 : W := mkw 0xec01be8076d24d84 0x27b006fa01db4936 0xfe01ff807fffffff 0xeff807fe01ffffff

def z992 : W := mkw 0x0214158d14303c00 0x800850563450c0f0 0x463e3fffbc707e26 0xbd18f8fffef1c1f8

def z993 : W := mkw 0xf5aa00006b6b6002 0x47d6a80001adad80 0xb9ce00007ffff03c 0xf6e7380001ffffc0

def z994 : W := mkw 0x000214a49c3c3e00 0x800008529270f0f8 0x000000000c700e22 0x000000000031c038

def z995 : W := mkw 0xec01be8476d25d8c 0x27b006fa11db4976 0xfe01ff807ff07fe7 0xeff807fe01ffc1ff

def z996 : W := mkw 0xfde9ea5263c34187 0x7ff7a7a9498f0d06 0xb9c1c000438381c9 0x42e70700010e0e07

def z997 : W := mkw 0xf7be000009292000 0x43def8000024a480 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z998 : W := mkw 0x0214010900000000 0x0008500424000000 0x463e3fffb00c7014 0xbd18f8fffec031c0

def z999 : W := mkw 0xc334010900000000 0x030cd00424000000 0xc7fe3fff80000000 0xfb1ff8fffe000000

def z1000 : W := mkw 0xf7bc010963434002 0x47def004258d0d00 0xfffe3fffc3838008 0xfbfff8ffff0e0e00

def z1001 : W := mkw 0x18cacc768d8d96d8 0x18632b31da36365b 0xb9cfcc7fcf8f8fdb 0xfee73f31ff3e3e3f

def z1002 : W := mkw 0xfde9eb5b00000001 0x7bf7a7ad6c000000 0xb9cfffff80000000 0xfae73ffffe000000

def z1003 : W := mkw 0x000214a49c1c1e00 0x0000085292707078 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z1004 : W := mkw 0x0374415900000000 0x100dd10564000000 0x47fe3fff80000000 0xb91ff8fffe000000

def z1005 : W := mkw 0xe735339d7272790c 0xb79cd4ce75c9c9e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z1006 : W := mkw 0xfffdeb5b03410003 0x7bfff7ad6c0d0400 0xffffffff83800000 0xfbfffffffe0e0000

def z1007 : W := mkw 0x0040406400049240 0x0001010190001249 0x81f1c07c400fffdf 0xde07c701f1003fff

def z1008 : W := mkw 0xfffdeb5b63636003 0x7ffff7ad6d8d8d80 0xfffffffff3f3f02c 0xfbffffffffcfcfc0

def z1009 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffffb00c7014 0xfffffffffec031c0

def z1010 : W := mkw 0x18cacc420d890480 0x08632b3108362412 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z1011 : W := mkw 0xfffdeb5b02602003 0x7bfff7ad6c098080 0xffffffff80700020 0xfbfffffffe01c000

def z1012 : W := mkw 0xed21be9076d00d85 0x73b486fa41db4036 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1013 : W := mkw 0x0216112d182c3a00 0x00085844b460b0e8 0x463e3fffbc7c7e36 0xbd18f8fffef1f1f8

def z1014 : W := mkw 0xfffdeb5b00008041 0x7bfff7ad6c000201 0xffffffffc00381c9 0xfbffffffff000e07

def z1015 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xffcfffe3cf8f8fdb 0xffff3fff8f3e3e3f

def z1016 : W := mkw 0x021615ad9cbc3f84 0x80085856b672f0fe 0x463e3fffbc7c7ff7 0xbd18f8fffef1f1ff

def z1017 : W := mkw 0xe73614a4fe7e7e02 0xc79cd85293f9f9f8 0x463000003c7c7e36 0x0518c00000f1f1f8

def z1018 : W := mkw 0xc16172f47016db4c 0x370585cbd1c05b6d 0xc1f1f3fc700fffdf 0xdf07c7cff1c03fff

def z1019 : W := mkw 0x000214a4fc3e7e00 0x8400085293f0f9f8 0x000000007c7ffe3e 0x0400000001f1fff8

def z1020 : W := mkw 0xf7fd615900000000 0x53dff58564000000 0xffffffff80000000 0xfbfffffffe000000

def z1021 : W := mkw 0xe56170747246db48 0x179585c1d1c91b6d 0xf9f1f07c738fffdf 0xdfe7c7c1f1ce3fff

def z1022 : W := mkw 0xf7bf20006b6b6002 0x47defc8001adad80 0xfffff0007ffff03c 0xffffffc001ffffc0

def z1023 : W := mkw 0x18cac862090d8240 0x08632b2188243609 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z1024 : W := mkw 0x1adcc94b018180d0 0x086b73252c060603 0xffffffffc38381c9 0xfbffffffff0e0e07

def z1025 : W := mkw 0x0841fdff94949fd8 0x982107f7fe52527f 0x0001ffff80000fc3 0x080007fffe00003f

def z1026 : W := mkw 0x2c01be8016d00d84 0x20b006fa005b4036 0x7e01ff803ff00fe3 0xadf807fe00ffc03f

def z1027 : W := mkw 0xf7be0002eb6b6012 0x4fdef8000badad80 0xfffe0003fffff03c 0xf7fff8000fffffc0

def z1028 : W := mkw 0xec009c8076d00c80 0x03b0027201db4032 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1029 : W := mkw 0xfffdeb5b60024001 0x7ffff7ad6d800900 0xffffffffc0038008 0xfbffffffff000e00

def z1030 : W := mkw 0xc334010960024000 0x070cd00425800900 0xc7fe3ffff00ff01c 0xff1ff8ffffc03fc0

def z1031 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0x7e3fffff80000000 0x29f8fffffe000000

def z1032 : W := mkw 0x000214a4fc3c3f00 0x8000085293f0f0fc 0x000000007c7c7ff7 0x0400000001f1f1ff

def z1033 : W := mkw 0xfde9ea5200000000 0x3bf7a7a948000000 0xffffffff80000000 0xfbfffffffe000000

def z1034 : W := mkw 0x13be0000092b6002 0x444ef8000024ad80 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z1035 : W := mkw 0x016170741006db48 0x140585c1d0401b6d 0x41f1f07c300fffdf 0x9d07c7c1f0c03fff

def z1036 : W := mkw 0x0840dce694949ed0 0x882103739a52527b 0x0001cc6380000fc3 0x080007318e00003f

def z1037 : W := mkw 0xe775635900000001 0x739dd58d64000000 0xc7ffffff80000000 0xfb1ffffffe000000

def z1038 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0xffffffffbc700020 0xfffffffffef1c000

def z1039 : W := mkw 0xc801bc8074900d80 0x032006f201d24036 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1040 : W := mkw 0xc041706470049b40 0x030105c191c0126d 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z1041 : W := mkw 0x08009c8076d00d84 0x0020027201db4036 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1042 : W := mkw 0x3e9e8f898ff92486 0xe0fa7a3e263fe492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z1043 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0x81f1f07c400fffdf 0x5a07c7c1f1003fff

def z1044 : W := mkw 0xf7be00006b6b6002 0x47def80001adad80 0x7ffe00003ffff03c 0x31fff80000ffffc0

def z1045 : W := mkw 0xc161707410049a40 0x130585c1d0401269 0xc1f1f07c700fffdf 0xdf07c7c1f1c03fff

def z1046 : W := mkw 0xed21be8076d24d84 0x27b486fa01db4936 0xfe31ff807ff07fe7 0xeff8c7fe01ffc1ff

def z1047 : W := mkw 0x021615ad9c3c3e00 0x80085856b670f0f8 0xc63ffffffc7c7ff7 0xff18fffffff1f1ff

def z1048 : W := mkw 0x021615ad9c3cbe40 0x80085856b670f2f9 0x463e3ffffc7fffff 0xbd18f8fffff1ffff

def z1049 : W := mkw 0xc12214a4fc3e7e00 0x8704885293f0f9f8 0xc1f000007c7ffe3e 0xd707c00001f1fff8

def z1050 : W := mkw 0xdbfdeb5b00000001 0x7b6ff7ad6c000000 0xc1ffffff80000000 0xdb07fffffe000000

def z1051 : W := mkw 0x000214a49cbc3e80 0x800008529272f0fa 0x000000007ffc7ff7 0x0400000001fff1ff

def z1052 : W := mkw 0xe73600006a6a6000 0x079cd80001a9a980 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z1053 : W := mkw 0x08008c8004900480 0x0020023200124012 0xbe01cf804ff00fe3 0xeef8073e013fc03f

def z1054 : W := mkw 0xf7be03096b6b6003 0x67def80c25adad80 0xfffe03807ffff03c 0xf7fff80e01ffffc0

def z1055 : W := mkw 0x021605898c382400 0x800858162630e090 0x463e3fffbc7c7034 0xbd18f8fffef1f1c0

def z1056 : W := mkw 0xed21be8076d24d86 0x67b486fa01db4936 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1057 : W := mkw 0x2c008e8006d00484 0x20b0023a001b4012 0x3e01cf800ff00fe3 0x28f8073e003fc03f

def z1058 : W := mkw 0x10ca44608d0d8640 0x0043291182343619 0xb9cfcc63cf8f8fdb 0xfee73f318f3e3e3f

def z1059 : W := mkw 0x3e9e8f8b8db92491 0xe8fa7a3e2e36e492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z1060 : W := mkw 0x18cacc628d8d86d0 0x08632b318a36361b 0xf9ffcc63ff8fffdf 0xffe7ff318ffe3fff

def z1061 : W := mkw 0xec03bea4fefc3f84 0xa3b00efa93fbf0fe 0xb801c0007ffc7ff7 0x46e0070001fff1ff

def z1062 : W := mkw 0x016050747006db48 0x14058141d1c01b6d 0x81f1c07c700fffdf 0xde07c701f1c03fff

def z1063 : W := mkw 0x000214a4fffdbfd4 0x8000085293fff6ff 0x000000007fffffff 0x0400000001ffffff

def z1064 : W := mkw 0x0841ffff94949ed1 0xb82107fffe52527b 0x0001ffff80000fc3 0x080007fffe00003f

def z1065 : W := mkw 0xef75eb5900000000 0x33bdd7ad64000000 0xffffffff80000000 0xfbfffffffe000000

def z1066 : W := mkw 0x3e9c8b0b00000001 0x68fa722c2c000000 0x3e0e3fff80000000 0x28f838fffe000000

def z1067 : W := mkw 0xfffdeb5b01034003 0x7ffff7ad6c040d00 0xffffffff80038008 0xfbfffffffe000e00

def z1068 : W := mkw 0xc16170747006db48 0x170585c1d1c01b6d 0xf9f1f07c7f8fffdf 0xffe7c7c1f1fe3fff

def z1069 : W := mkw 0xe735338d72727906 0xe79cd4ce35c9c9e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z1070 : W := mkw 0xe615230900000000 0x2398548c24000000 0x463e3fff80000000 0xb918f8fffe000000

def z1071 : W := mkw 0x000214a4fe7e7e02 0x8400085293f9f9f8 0x000000003c7c7e36 0x0400000000f1f1f8

def z1072 : W := mkw 0x1bfcc95b00000001 0x586ff3256c000000 0xffffffff80000000 0xfbfffffffe000000

def z1073 : W := mkw 0xfffdeb5b62424003 0x7ffff7ad6d890900 0xffffffff80000000 0xfbfffffffe000000

def z1074 : W := mkw 0x3eddeb5b00000001 0x78fb77ad6c000000 0xbfcfffff80000000 0xfaff3ffffe000000

def z1075 : W := mkw 0xe735339972726907 0x779cd4ce65c9c9a4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z1076 : W := mkw 0xf7bf22006b6b6106 0x67defc8801adad84 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z1077 : W := mkw 0xc37561596002c148 0x170dd58565800b05 0xc7ffffffc00381c9 0xfb1fffffff000e07

def z1078 : W := mkw 0x3e9e8f0b8fe92493 0x68fa7a3c2e3fa492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

def z1079 : W := mkw 0xffbdab1b00000001 0x7bfef6ac6c000000 0x7e3e3fff80000000 0xb9f8f8fffe000000

def z1080 : W := mkw 0xffbdab0900000000 0x63fef6ac24000000 0xffffffff80000000 0xfbfffffffe000000

def z1081 : W := mkw 0xec01ba0072400900 0x23b006e801c90024 0xfe01ff807ff00fe3 0xeff807fe01ffc03f

def z1082 : W := mkw 0x13fe417f892db251 0xd84ff905fe24b6c9 0x01fe007f800ff01c 0x1007f801fe003fc0

def z1083 : W := mkw 0xfffdeb5b01018051 0x7bfff7ad6c040601 0xffffffff80038008 0xfbfffffffe000e00

def z1084 : W := mkw 0x000214a49c1c1e00 0x8000085292707078 0x000000000c0c0e12 0x0400000000303038

def z1085 : W := mkw 0xfffdeb5b00800185 0x7bfff7ad6c020006 0xffffffff800001c1 0xfbfffffffe000007

def z1086 : W := mkw 0xfffdeb5b02400001 0x7bfff7ad6c090000 0xffffffff8ff00020 0xfbfffffffe3fc000

def z1087 : W := mkw 0x1a9c890b00000000 0x086a72242c000000 0x7e3e3fff80000000 0xb9f8f8fffe000000

def z1088 : W := mkw 0x000214a49d3d3e00 0x800008529274f4f8 0x000000007ffffe3e 0x0400000001fffff8

def z1089 : W := mkw 0xec01be8076d00d84 0x23b006fa01db4036 0xfe31ff807ffc7ff7 0xfff8c7fe01fff1ff

def z1090 : W := mkw 0x18c8c94b00000000 0x086323252c000000 0xb9cfffff80000000 0xfae73ffffe000000

def z1091 : W := mkw 0xf7bf20106b6b610a 0x57defc8041adad84 0xfffe00007ffff03c 0xf7fff80001ffffc0

def z1092 : W := mkw 0xe735319d7272790a 0xd79cd4c675c9c9e4 0x4630339c30707024 0x0118c0ce70c1c1c0

def z1093 : W := mkw 0x37be00006b6b6002 0x44def80001adad80 0x3ffe00007ffff03c 0x34fff80001ffffc0

def z1094 : W := mkw 0xfffdeb5b60000101 0x7bfff7ad6d800004 0xffffffffc00001c1 0xfbffffffff000007

def z1095 : W := mkw 0x2c009e8076d00d84 0x20b0027a01db4036 0xbe01cf807ff00fe3 0xeef8073e01ffc03f

def z1096 : W := mkw 0x021611ad983c3a00 0x80085846b660f0e8 0x463e3fffb07c7034 0xb918f8fffec1f1c0

def z1097 : W := mkw 0xf7bf22006b6b6002 0x67defc8801adad80 0xfffe33807ffff03c 0xf7fff8ce01ffffc0

def z1098 : W := mkw 0x021615ad9c3cbf48 0x80085856b670f2fd 0x463e3fffbc7c7ff7 0xbd18f8fffef1f1ff

def z1099 : W := mkw 0x369c010900000000 0x40da700424000000 0x7e3e3fff80000000 0xb9f8f8fffe000000

def z1100 : W := mkw 0x0841ffef94949fd4 0xa82107ffbe52527f 0x0001ffff80000fc3 0x080007fffe00003f

def z1101 : W := mkw 0x000214a49c3efe48 0x840008529270fbf9 0x000000003c7ffe3e 0x0400000000f1fff8

def z1102 : W := mkw 0xe56170747006db48 0x179585c1d1c01b6d 0xfff1f07c700fffdf 0xffffc7c1f1c03fff

def z1103 : W := mkw 0x18cacce28d9d86d0 0x08632b338a36761b 0xbfcfcfe3cfff8ffb 0xfeff3f3f8f3ffe3f

def z1104 : W := mkw 0xfffdeb5b00000001 0x7bfff7ad6c000000 0x47ffffff80000000 0x191ffffffe000000

def z1105 : W := mkw 0xc16160740006d248 0x17058581d0001b49 0xc1f1f07c400fffdf 0xdf07c7c1f1003fff

def z1106 : W := mkw 0x3e9e8f8b8ff92494 0xa8fa7a3e2e3fe492 0x3e0e0f838ff00020 0x20f8383e0e3fc000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z4,z5,z6]),(0,[z1,z2,z8,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z9,z10,z5]),(0,[z11,z2,z3,z4,z12,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z13])],[(0,[z14,z2,z3,z15,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z16]),(0,[z17,z1,z18,z2,z4,z5,z6]),(1,[z1,z19,z2,z3,z4,z6])],[(0,[z20,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z21]),(0,[z1,z2,z22,z3,z4,z5,z6])],[(1,[z23,z1,z2,z3,z4,z5]),(0,[z24,z1,z25,z2,z3,z4,z5]),(0,[z1,z26,z2,z3,z4,z6,z21]),(0,[z1,z2,z3,z27,z4,z5,z6])],[(0,[z1,z2,z3,z28,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z30,z4,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z33,z5,z6]),(0,[z1,z2,z3,z34,z4,z5,z6])],[(0,[z1,z2,z35,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z37,z3,z4,z5,z6]),(0,[z1,z2,z3,z38,z4,z5,z6]),(0,[z1,z39,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z40,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z41]),(0,[z42,z1,z2,z3,z4,z5,z6])],[(0,[z1,z43,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(1,[z1,z45,z3,z46,z5,z6]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z48,z1,z2,z49,z3,z4,z6]),(0,[z1,z2,z3,z4,z50,z5,z6])],[(0,[z1,z2,z3,z4,z5,z51,z6]),(1,[z1,z2,z3,z4,z9,z5]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z1,z53,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z55,z6]),(0,[z1,z2,z3,z56,z4,z5,z6]),(0,[z1,z57,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z58,z6]),(0,[z1,z2,z3,z4,z5,z59,z6])],[(0,[z1,z2,z3,z4,z5,z6,z60]),(0,[z1,z2,z3,z4,z5,z61,z6])],[(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z15,z4,z5,z6]),(0,[z2,z3,z4,z12,z5,z63,z6]),(0,[z24,z1,z64,z2,z3,z4,z5]),(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z66]),(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z68,z1,z36,z2,z3,z4,z5])],[(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z70,z3,z4,z5,z6]),(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z72,z6])],[(0,[z1,z2,z73,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z74,z5,z6]),(0,[z1,z2,z3,z75,z4,z5,z6])]],
   [[(0,[z76,z1,z2,z77,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z78,z1,z79,z2,z3,z4,z5]),(0,[z1,z36,z2,z3,z4,z80,z5])],[(0,[z1,z2,z3,z81,z4,z5,z6]),(0,[z1,z82,z2,z3,z4,z5,z6]),(0,[z83,z1,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z56,z4,z5]),(0,[z24,z1,z2,z3,z4,z5,z59]),(0,[z84,z1,z2,z46,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z85,z6]),(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z1,z26,z3,z87,z4,z5,z6]),(0,[z1,z88,z2,z3,z4,z5,z6]),(0,[z89,z2,z3,z4,z5,z6,z90])],[(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z6]),(1,[z1,z2,z3,z28,z4,z5]),(0,[z1,z2,z93,z3,z4,z5,z6]),(0,[z1,z2,z3,z94,z4,z5,z6])],[(0,[z95,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z96,z4,z5,z6]),(0,[z11,z78,z1,z2,z3,z4,z5]),(0,[z1,z97,z2,z3,z4,z5,z6]),(0,[z98,z1,z2,z4,z99,z5,z6]),(0,[z1,z2,z100,z3,z4,z5,z6])],[(0,[z1,z2,z3,z101,z4,z5,z6]),(0,[z24,z1,z18,z2,z3,z4,z5]),(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z103,z3,z4,z5,z6]),(0,[z1,z45,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z104])],[(0,[z1,z2,z3,z4,z5,z105,z6]),(0,[z106,z1,z2,z3,z4,z5,z107]),(0,[z78,z1,z2,z3,z4,z99,z5]),(0,[z1,z2,z108,z3,z4,z5,z6])],[(0,[z109,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z110]),(0,[z111,z1,z2,z3,z4,z5,z6]),(0,[z11,z112,z2,z3,z4,z5,z6]),(0,[z78,z1,z25,z2,z3,z4,z5]),(0,[z68,z1,z26,z2,z3,z4,z6]),(0,[z1,z113,z2,z3,z4,z5,z6]),(0,[z114,z1,z2,z115,z4,z5,z6])],[(1,[z1,z116,z2,z3,z5,z6]),(1,[z24,z2,z3,z4,z5,z117]),(0,[z1,z118,z2,z3,z4,z5,z6]),(1,[z119,z1,z3,z120,z4,z5]),(0,[z1,z2,z3,z4,z5,z121,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z5,z6]),(1,[z106,z1,z2,z3,z4,z5]),(0,[z1,z45,z3,z46,z4,z5,z6]),(0,[z1,z45,z2,z122,z3,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z124])],[(0,[z11,z1,z57,z2,z3,z4,z6]),(0,[z24,z1,z2,z125,z3,z4,z5]),(0,[z78,z1,z2,z3,z126,z4,z5]),(0,[z1,z2,z127,z3,z4,z5,z6]),(0,[z1,z26,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z128])],[(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z1,z130,z2,z3,z4,z5,z6]),(0,[z1,z131,z2,z3,z87,z4,z5]),(0,[z1,z132,z2,z3,z4,z99,z6]),(0,[z1,z2,z133,z3,z4,z5,z6])],[(0,[z134,z1,z2,z3,z4,z5,z6]),(1,[z1,z131,z2,z3,z4,z5]),(0,[z135,z1,z2,z3,z4,z5,z6])],[(0,[z78,z1,z2,z3,z136,z4,z5])],[(0,[z1,z2,z3,z4,z137,z5,z6]),(0,[z138,z1,z2,z3,z4,z5,z6]),(0,[z139,z1,z2,z140,z4,z5,z6]),(0,[z141,z2,z3,z4,z10,z5,z6]),(0,[z141,z1,z45,z2,z3,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z117]),(0,[z78,z1,z2,z142,z3,z4,z5]),(0,[z1,z2,z3,z143,z4,z5,z6])],[(0,[z1,z144,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z100,z3,z4,z5]),(0,[z1,z2,z145,z3,z4,z5,z6]),(0,[z1,z146,z2,z3,z4,z5,z6]),(0,[z1,z2,z147,z3,z4,z5,z6])],[(0,[z1,z2,z148,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z63]),(0,[z78,z1,z2,z3,z4,z5,z150]),(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z1,z152,z2,z3,z4,z5,z6]),(0,[z1,z153,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z154,z5,z6])]],
   [[(0,[z1,z2,z155,z3,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z157,z24,z1,z2,z3,z4,z5]),(0,[z119,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z158,z5,z6]),(0,[z1,z2,z3,z4,z159,z5,z6])],[(0,[z160,z1,z2,z3,z4,z5,z6]),(0,[z1,z161,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z80,z5,z6])],[(0,[z162,z2,z3,z4,z5,z63,z6]),(0,[z1,z2,z163,z3,z4,z5,z6]),(0,[z1,z2,z3,z164,z4,z5,z6]),(0,[z165,z1,z2,z142,z4,z5,z6]),(1,[z166,z1,z25,z2,z3,z5])],[(0,[z1,z2,z3,z167,z4,z5,z6]),(0,[z112,z2,z3,z4,z5,z107,z6]),(0,[z24,z1,z2,z49,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z59]),(0,[z1,z2,z3,z4,z168,z5,z6])],[(0,[z98,z1,z2,z169,z4,z5,z6]),(0,[z170,z1,z2,z3,z4,z5,z6]),(0,[z171,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z172,z6]),(0,[z173,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z174,z4,z5,z6]),(1,[z165,z1,z2,z142,z4,z5])],[(0,[z1,z175,z2,z77,z3,z4,z6]),(0,[z1,z176,z2,z3,z4,z5,z6]),(0,[z1,z2,z177,z3,z4,z5,z6]),(0,[z48,z1,z2,z3,z4,z59,z6])],[(0,[z178,z1,z2,z3,z10,z5,z6]),(0,[z78,z1,z2,z3,z4,z10,z5]),(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z180,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z181,z5,z6]),(0,[z78,z1,z18,z2,z3,z4,z5]),(1,[z78,z2,z3,z4,z5,z63]),(0,[z1,z182,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z183,z4,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z100,z4,z5,z6,z184])],[(0,[z1,z185,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z186]),(0,[z1,z187,z2,z3,z4,z5,z6]),(0,[z1,z2,z188,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z189]),(0,[z1,z2,z3,z4,z5,z190,z6]),(0,[z1,z2,z3,z4,z5,z6,z191]),(0,[z1,z192,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z193,z4,z5,z6]),(0,[z1,z194,z2,z3,z4,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z90])],[(0,[z195,z1,z2,z3,z4,z5,z6]),(0,[z1,z196,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z197,z5,z6]),(0,[z1,z2,z3,z198,z4,z5,z6]),(0,[z1,z2,z122,z3,z4,z5,z6])],[(0,[z24,z1,z199,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z200,z6]),(0,[z1,z45,z2,z3,z46,z5,z6]),(0,[z1,z79,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z4,z201,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z202]),(0,[z1,z2,z203,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z204,z5,z6])],[(0,[z1,z2,z3,z115,z4,z205,z6])],[(0,[z206,z1,z2,z3,z4,z5,z6]),(0,[z207,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z208,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z209,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z128]),(0,[z1,z2,z3,z4,z5,z210,z6])],[(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z68,z1,z2,z3,z4,z107,z6]),(0,[z212,z78,z1,z2,z3,z4,z5]),(0,[z213,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z214,z6]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z216]),(0,[z1,z217,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z218,z3,z4,z5,z6]),(1,[z24,z2,z3,z4,z12,z5]),(0,[z98,z1,z2,z38,z4,z5,z6]),(0,[z1,z2,z3,z4,z219,z5,z6])],[(1,[z1,z2,z3,z220,z4,z5]),(0,[z1,z199,z2,z3,z4,z5,z6]),(0,[z1,z2,z221,z3,z4,z5,z6]),(0,[z48,z1,z2,z49,z4,z5,z6])],[(0,[z222,z24,z1,z2,z3,z4,z5]),(0,[z1,z223,z2,z3,z4,z5,z6]),(1,[z224,z1,z2,z3,z4,z5]),(0,[z1,z2,z225,z3,z4,z5,z6]),(0,[z226,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z227])],[(0,[z1,z116,z2,z3,z4,z5,z6]),(0,[z228,z1,z2,z3,z4,z5,z6])],[(0,[z1,z185,z2,z3,z4,z5,z229]),(0,[z1,z2,z230,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z231,z6]),(0,[z1,z2,z3,z115,z5,z205,z6])],[(0,[z78,z162,z1,z2,z3,z4,z5]),(0,[z165,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z232,z5]),(0,[z78,z1,z2,z49,z3,z4,z5]),(0,[z233,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z234,z3,z4,z5,z6]),(0,[z165,z1,z2,z100,z4,z5,z6]),(0,[z235,z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z229]),(0,[z1,z2,z140,z3,z4,z5,z110]),(0,[z24,z1,z2,z3,z4,z12,z5]),(0,[z1,z2,z3,z4,z5,z236,z6]),(1,[z237,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z120,z4,z58,z6]),(0,[z238,z1,z2,z3,z4,z5,z6]),(0,[z239,z1,z2,z3,z4,z5,z6]),(0,[z89,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z1,z2,z3,z4,z5,z242,z6])]],
   [[(0,[z222,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z243,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z245,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z246,z4,z5,z6]),(0,[z48,z17,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z247,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z248,z6])],[(0,[z14,z1,z2,z140,z4,z5,z6]),(0,[z1,z2,z3,z249,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z186]),(0,[z1,z45,z2,z3,z4,z5,z6])],[(0,[z250,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z251,z6])],[(1,[z1,z2,z252,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z253,z6]),(0,[z24,z1,z2,z254,z3,z4,z5]),(0,[z68,z78,z1,z2,z3,z4,z5]),(0,[z255,z1,z2,z3,z4,z5,z6]),(0,[z165,z1,z2,z3,z4,z5,z6]),(0,[z1,z256,z2,z3,z4,z5,z6])],[(0,[z112,z1,z2,z3,z4,z12,z6]),(0,[z78,z17,z1,z2,z3,z4,z5]),(1,[z1,z2,z257,z3,z5,z6]),(0,[z1,z2,z3,z258,z4,z5,z6]),(0,[z1,z2,z3,z259,z4,z5,z6])],[(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z5,z6]),(1,[z112,z2,z3,z4,z107,z6]),(0,[z1,z2,z100,z3,z4,z5,z184])],[(0,[z78,z98,z1,z2,z3,z4,z5])],[(0,[z222,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z260,z6]),(0,[z1,z261,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z26,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z262]),(0,[z1,z263,z2,z3,z4,z5,z6]),(0,[z1,z264,z2,z3,z115,z4,z6])],[(0,[z141,z1,z265,z2,z3,z5,z6]),(0,[z24,z1,z79,z2,z3,z4,z5]),(0,[z68,z1,z57,z2,z3,z4,z6]),(0,[z1,z2,z266,z3,z4,z5,z6]),(0,[z267,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z268,z3,z4,z5,z6])],[(1,[z1,z269,z2,z3,z5,z6]),(1,[z1,z223,z2,z3,z4,z6]),(0,[z119,z1,z36,z2,z3,z4,z5]),(0,[z114,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z22,z3,z115,z4,z5])],[(0,[z270,z1,z2,z3,z4,z5,z6]),(0,[z271,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z272,z5,z6]),(0,[z24,z1,z2,z37,z3,z4,z5]),(0,[z166,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z120,z4,z5,z6])],[(0,[z162,z1,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z273,z6]),(1,[z1,z2,z35,z4,z59,z6])],[(0,[z48,z1,z2,z3,z115,z4,z6]),(0,[z1,z2,z3,z274,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z99,z5]),(0,[z1,z2,z275,z3,z4,z5,z6]),(1,[z1,z2,z3,z126,z5,z216])],[(0,[z1,z2,z3,z4,z276,z5,z6]),(0,[z224,z1,z2,z3,z4,z10,z5]),(0,[z1,z2,z3,z4,z277,z5,z6]),(0,[z1,z2,z3,z4,z5,z278,z6]),(0,[z1,z2,z3,z4,z279,z5,z6]),(0,[z1,z280,z2,z3,z4,z5,z6])]],
   [[(0,[z78,z1,z2,z3,z4,z12,z5]),(0,[z24,z1,z2,z3,z4,z281,z6]),(0,[z1,z2,z3,z282,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z5,z6])],[(0,[z222,z1,z185,z3,z4,z5,z6]),(0,[z1,z2,z140,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z284]),(0,[z1,z2,z3,z4,z5,z285,z6]),(0,[z166,z1,z2,z3,z4,z5,z6])],[(1,[z139,z2,z140,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z107,z6]),(0,[z78,z1,z2,z3,z4,z5,z107]),(0,[z24,z1,z2,z3,z126,z4,z5]),(0,[z1,z2,z3,z286,z4,z5,z6])],[(1,[z1,z57,z3,z4,z6,z21]),(0,[z1,z2,z287,z3,z4,z5,z6])],[(0,[z288,z1,z2,z3,z4,z5,z6]),(0,[z1,z116,z2,z77,z3,z5,z6]),(0,[z289,z1,z2,z3,z4,z5,z6]),(1,[z1,z290,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z286,z4,z5]),(0,[z1,z237,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z291]),(1,[z1,z2,z3,z4,z80,z90])],[(0,[z24,z1,z2,z3,z136,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z292]),(0,[z293,z1,z2,z3,z4,z5,z6]),(0,[z1,z264,z2,z3,z5,z205,z6])],[(0,[z1,z294,z2,z3,z4,z5,z6]),(0,[z2,z3,z136,z4,z10,z5,z6]),(0,[z24,z1,z2,z142,z3,z4,z5]),(0,[z1,z2,z3,z295,z4,z5,z6])],[(0,[z1,z2,z3,z296,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z21]),(0,[z1,z2,z3,z4,z297,z5,z6]),(0,[z1,z2,z298,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z6,z90])]],
   [[(0,[z1,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z299,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z150]),(0,[z166,z78,z1,z2,z3,z4,z5]),(0,[z1,z79,z2,z3,z4,z5,z6])],[(0,[z1,z300,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z301,z4,z5,z6]),(0,[z1,z2,z302,z3,z4,z5,z6]),(0,[z1,z2,z303,z3,z4,z5,z6]),(0,[z1,z304,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z305,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z306,z6])],[(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z1,z308,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z309]),(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z310,z4,z5,z6]),(0,[z1,z2,z3,z46,z4,z5,z6]),(0,[z1,z2,z3,z311,z4,z5,z6]),(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z313,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z314,z4,z5,z6]),(0,[z1,z2,z3,z315,z4,z5,z6]),(0,[z1,z57,z2,z3,z4,z6,z90]),(0,[z1,z2,z3,z4,z5,z6,z184])],[(1,[z1,z2,z3,z4,z281,z6]),(0,[z78,z1,z2,z3,z316,z4,z5]),(1,[z1,z2,z22,z3,z4,z5]),(0,[z68,z1,z2,z3,z4,z80,z6])],[],[(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z107,z6]),(0,[z319,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z320])],[(0,[z1,z2,z321,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z4,z10,z5]),(0,[z1,z322,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z115,z5,z6]),(0,[z1,z2,z3,z323,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z324,z6]),(0,[z1,z2,z3,z4,z5,z6,z325]),(0,[z1,z57,z3,z4,z5,z6,z21]),(0,[z1,z2,z3,z4,z80,z5,z90]),(0,[z1,z2,z326,z3,z4,z5,z6])],[(0,[z327,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z328,z6]),(0,[z2,z3,z4,z5,z72,z6,z90])],[(0,[z24,z162,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z78,z139,z1,z2,z3,z4,z5]),(0,[z1,z329,z2,z3,z4,z5,z6]),(0,[z1,z2,z330,z3,z4,z5,z6]),(0,[z1,z2,z3,z331,z4,z5,z6])],[(1,[z1,z2,z332,z3,z4,z5]),(0,[z1,z333,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z334,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z335,z6]),(0,[z319,z1,z2,z3,z4,z5,z6]),(0,[z336,z1,z2,z3,z4,z5,z6]),(0,[z1,z337,z2,z3,z4,z5,z6])],[(0,[z1,z338,z2,z3,z4,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z90]),(0,[z1,z2,z35,z3,z115,z4,z6]),(0,[z1,z2,z3,z4,z5,z339,z6]),(0,[z1,z2,z142,z3,z4,z5,z6])],[(0,[z1,z340,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z341,z6]),(0,[z342,z1,z2,z3,z4,z5,z6])],[(0,[z185,z2,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z343,z4,z5,z6]),(0,[z141,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z344,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z1,z346,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z347,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z348,z6]),(0,[z1,z2,z3,z4,z5,z6,z90])],[(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z1,z26,z2,z3,z4,z6,z90]),(0,[z351,z1,z2,z3,z4,z5,z6])],[(0,[z98,z24,z1,z2,z3,z4,z5]),(0,[z119,z1,z199,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z352]),(1,[z24,z112,z2,z3,z4,z5]),(0,[z78,z24,z2,z3,z4,z5,z6]),(0,[z1,z132,z2,z3,z4,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z150,z6]),(0,[z1,z199,z2,z3,z120,z4,z5]),(0,[z1,z2,z3,z354,z4,z5,z6])],[(0,[z139,z2,z140,z3,z4,z5,z6]),(0,[z141,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z45,z2,z3,z4,z5]),(0,[z1,z2,z3,z355,z4,z5,z6]),(0,[z1,z2,z356,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z357]),(0,[z1,z2,z358,z3,z4,z5,z6]),(0,[z165,z1,z2,z3,z4,z5,z184]),(0,[z1,z36,z25,z2,z3,z4,z5])],[(0,[z24,z162,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z359]),(0,[z1,z2,z3,z4,z5,z360,z6]),(1,[z78,z24,z2,z3,z4,z5]),(0,[z1,z2,z169,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z361]),(0,[z1,z2,z3,z362,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z5,z363]),(0,[z364,z1,z2,z3,z4,z5,z6])],[(0,[z1,z365,z2,z3,z4,z5,z6]),(0,[z138,z78,z1,z2,z3,z4,z5]),(0,[z1,z366,z2,z3,z4,z5,z6]),(0,[z68,z1,z36,z2,z3,z4,z6])]],
   [[(0,[z178,z1,z2,z3,z136,z5,z6]),(0,[z98,z1,z2,z3,z4,z5,z6]),(0,[z1,z199,z3,z4,z5,z6,z186]),(0,[z1,z199,z2,z3,z4,z5,z90]),(0,[z17,z1,z2,z122,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z367,z6]),(0,[z23,z1,z2,z3,z15,z4,z5]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z368,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z232,z5,z6]),(0,[z1,z2,z3,z4,z80,z6,z90])],[(0,[z1,z2,z369,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z370,z5,z6]),(0,[z1,z2,z3,z4,z5,z184,z90])],[(0,[z1,z371,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z344,z4,z5]),(0,[z78,z1,z57,z2,z3,z4,z5]),(0,[z1,z2,z3,z87,z4,z5,z6]),(0,[z372,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z141,z78,z1,z2,z3,z4,z5]),(0,[z1,z36,z2,z142,z3,z4,z5]),(0,[z1,z25,z2,z3,z4,z5,z90])],[(0,[z374,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z49,z35,z3,z4,z6]),(0,[z1,z2,z115,z193,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z375,z6])],[(0,[z139,z1,z2,z15,z4,z5,z6]),(0,[z98,z17,z1,z2,z4,z5,z6]),(0,[z1,z376,z2,z3,z4,z5,z6])],[(0,[z78,z24,z1,z2,z3,z4,z5]),(1,[z1,z199,z3,z4,z5,z186]),(0,[z1,z2,z3,z377,z4,z5,z6])]],
   [[(0,[z179,z78,z1,z2,z3,z4,z5]),(0,[z180,z78,z1,z2,z3,z4,z5]),(0,[z119,z78,z1,z2,z3,z4,z5]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z379,z3,z4,z5,z6]),(0,[z1,z2,z142,z4,z5,z6,z184])],[(0,[z1,z2,z3,z4,z380,z5,z6]),(0,[z24,z1,z26,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z381,z5,z6]),(0,[z1,z2,z3,z4,z5,z382,z6]),(0,[z1,z2,z3,z4,z383,z5,z6]),(0,[z166,z1,z2,z3,z4,z5,z216])],[(0,[z24,z1,z2,z3,z15,z4,z5]),(0,[z1,z2,z384,z3,z4,z5,z6]),(1,[z178,z2,z3,z136,z5,z6]),(1,[z17,z1,z2,z122,z5,z6]),(0,[z1,z79,z2,z122,z3,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z385,z4,z5,z6]),(0,[z2,z140,z3,z15,z4,z5,z6]),(0,[z141,z178,z2,z3,z4,z5,z6]),(1,[z24,z1,z2,z3,z4,z386]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z205,z6]),(0,[z1,z2,z3,z126,z4,z5,z6]),(0,[z1,z2,z388,z3,z4,z5,z6])],[(0,[z14,z24,z1,z2,z3,z4,z5])],[(0,[z1,z389,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z390,z6]),(0,[z1,z2,z3,z4,z5,z391,z6]),(0,[z392,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z393,z4,z5,z6]),(0,[z394,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z395,z3,z4,z5,z6]),(1,[z162,z185,z3,z4,z5,z6]),(0,[z112,z1,z26,z2,z3,z4,z6]),(0,[z1,z290,z2,z3,z4,z12,z5]),(0,[z24,z1,z265,z2,z3,z4,z5])]],
   [[(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z5,z6])],[(0,[z2,z77,z3,z4,z5,z63,z6]),(0,[z1,z269,z2,z3,z4,z5,z6]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z399,z1,z2,z3,z4,z5,z6]),(0,[z400,z1,z2,z3,z4,z5,z6]),(0,[z1,z401,z2,z3,z4,z5,z6]),(0,[z402,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z403,z3,z4,z5]),(0,[z1,z404,z2,z3,z4,z5,z6])],[(0,[z1,z175,z2,z3,z4,z5,z6]),(1,[z24,z162,z2,z3,z4,z5]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z12,z5,z6]),(0,[z1,z2,z3,z405,z4,z5,z6]),(0,[z406,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z40,z4,z5,z6]),(0,[z1,z407,z2,z3,z4,z5,z6])],[(0,[z408,z1,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z107]),(1,[z11,z2,z3,z4,z12,z6]),(0,[z409,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z229]),(0,[z410,z24,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z411,z5,z6]),(0,[z1,z2,z4,z99,z5,z59,z6]),(0,[z1,z2,z412,z3,z4,z5,z6]),(0,[z413,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z99,z5,z205,z6])],[(0,[z414,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z416,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z417,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z107,z6,z90]),(0,[z24,z1,z2,z3,z4,z5,z21]),(0,[z418,z1,z2,z3,z4,z5,z6]),(0,[z1,z419,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z420,z4,z5,z6])],[(0,[z78,z1,z1,z2,z3,z4,z5]),(0,[z1,z2,z421,z3,z4,z5,z6]),(0,[z1,z2,z3,z422,z4,z5,z6]),(0,[z1,z2,z3,z423,z4,z5,z6])],[(0,[z424,z1,z2,z3,z4,z5,z6]),(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z1,z265,z2,z3,z5,z150,z6]),(1,[z1,z2,z125,z99,z5,z6]),(0,[z1,z425,z2,z3,z4,z5,z6]),(0,[z1,z2,z426,z3,z4,z5,z6])],[(0,[z1,z2,z427,z3,z4,z5,z6]),(0,[z428,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z429])],[(0,[z78,z1,z2,z3,z15,z4,z5]),(0,[z1,z2,z3,z430,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z165,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z431,z3,z4,z5,z6])],[(0,[z432,z1,z2,z3,z4,z5,z6])],[(0,[z222,z2,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z4,z5,z6,z434]),(0,[z1,z57,z2,z3,z87,z4,z6])]],
   [[(0,[z1,z2,z3,z435,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z363]),(0,[z1,z2,z3,z436,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z386,z5]),(0,[z78,z1,z265,z2,z3,z4,z5]),(1,[z84,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z437,z4,z5,z6])],[(0,[z14,z1,z2,z15,z4,z5,z6]),(0,[z1,z2,z438,z3,z4,z5,z6]),(0,[z1,z2,z3,z439,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z440,z6]),(0,[z1,z2,z125,z4,z99,z5,z6]),(0,[z1,z2,z3,z441,z4,z5,z6])],[(1,[z222,z77,z3,z4,z5,z6]),(0,[z24,z139,z1,z2,z3,z4,z5]),(0,[z1,z442,z2,z3,z4,z5,z6]),(0,[z1,z443,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z87,z4,z5,z284]),(0,[z1,z36,z199,z2,z3,z4,z5]),(0,[z1,z444,z2,z3,z4,z5,z6]),(0,[z1,z2,z445,z3,z4,z5,z6])],[(0,[z1,z2,z3,z446,z4,z5,z6]),(0,[z24,z1,z2,z3,z4,z447,z5]),(0,[z1,z448,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z122,z3,z4,z5]),(0,[z1,z449,z2,z3,z4,z5,z6]),(0,[z1,z19,z2,z3,z120,z4,z6]),(0,[z1,z2,z122,z3,z5,z205,z6])],[(0,[z1,z2,z3,z4,z5,z6,z450]),(0,[z24,z1,z2,z3,z46,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z205]),(0,[z1,z18,z2,z4,z99,z5,z6]),(0,[z1,z451,z2,z3,z4,z5,z6])],[(0,[z98,z1,z18,z3,z4,z5,z6]),(0,[z1,z452,z2,z3,z4,z5,z6]),(0,[z1,z2,z453,z3,z4,z5,z6]),(0,[z1,z2,z454,z3,z4,z5,z6]),(0,[z48,z1,z2,z35,z4,z5,z6]),(0,[z1,z2,z455,z3,z4,z5,z6])],[(1,[z1,z2,z73,z4,z5,z6]),(0,[z1,z456,z2,z3,z4,z5,z6]),(0,[z1,z2,z254,z3,z4,z5,z6]),(0,[z1,z2,z457,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z458,z6])]],
   [[(0,[z1,z2,z3,z459,z4,z5,z6]),(0,[z112,z1,z2,z3,z4,z107,z6]),(0,[z460,z24,z1,z2,z3,z4,z5])],[(0,[z139,z1,z18,z2,z4,z5,z6]),(0,[z112,z2,z3,z4,z5,z63,z6]),(0,[z78,z1,z36,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z461,z6])],[(0,[z1,z269,z2,z77,z3,z5,z6]),(0,[z1,z2,z3,z462,z4,z5,z6]),(0,[z141,z1,z2,z3,z10,z5,z6]),(0,[z178,z1,z265,z2,z3,z5,z6]),(0,[z78,z1,z2,z35,z3,z4,z5])],[(0,[z1,z463,z2,z3,z4,z5,z6]),(0,[z1,z265,z45,z3,z4,z5,z6]),(1,[z1,z2,z100,z4,z5,z184]),(0,[z1,z464,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z465,z4,z5,z6]),(0,[z1,z2,z466,z3,z4,z5,z6]),(1,[z1,z18,z169,z4,z5,z6]),(0,[z1,z2,z142,z3,z4,z5,z90]),(0,[z1,z2,z3,z4,z5,z6,z216])],[(0,[z1,z2,z252,z3,z4,z5,z6]),(0,[z1,z26,z2,z3,z87,z4,z6]),(0,[z1,z2,z3,z4,z467,z5,z6])],[(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z14,z139,z2,z3,z4,z5,z6]),(0,[z1,z2,z468,z3,z4,z5,z6]),(0,[z24,z1,z45,z2,z3,z4,z5]),(0,[z1,z2,z3,z469,z4,z5,z6]),(0,[z1,z470,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z471,z4,z5,z6])]],
   [[(0,[z1,z2,z472,z3,z4,z5,z6]),(0,[z1,z2,z473,z3,z4,z5,z6]),(0,[z1,z2,z474,z3,z4,z5,z6])],[(0,[z222,z1,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z475,z4,z5,z6]),(0,[z1,z2,z3,z136,z4,z5,z6]),(0,[z1,z2,z476,z3,z4,z5,z6]),(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z478,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z479,z4,z5,z6]),(0,[z1,z480,z2,z3,z4,z5,z6]),(0,[z1,z481,z2,z3,z4,z5,z6])],[(0,[z1,z223,z2,z77,z3,z4,z6]),(0,[z48,z1,z2,z4,z99,z5,z6]),(1,[z1,z2,z193,z4,z5,z6]),(0,[z1,z482,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z483]),(0,[z24,z2,z3,z4,z12,z5,z6]),(0,[z1,z2,z3,z484,z4,z5,z6]),(0,[z485,z1,z2,z3,z4,z5,z6]),(0,[z1,z486,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z5,z216])],[(0,[z24,z1,z57,z2,z3,z4,z5]),(0,[z119,z1,z2,z3,z120,z4,z5]),(0,[z487,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z488,z5,z6]),(0,[z1,z2,z3,z489,z4,z5,z6]),(0,[z1,z2,z169,z3,z277,z5,z6]),(0,[z1,z2,z3,z4,z490,z5,z6])],[(0,[z1,z18,z2,z169,z4,z5,z6]),(0,[z1,z491,z2,z3,z4,z5,z6]),(0,[z1,z492,z2,z3,z4,z5,z6]),(0,[z1,z493,z2,z3,z4,z5,z6])],[(0,[z1,z2,z73,z77,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z110]),(0,[z78,z1,z2,z3,z46,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z184]),(0,[z494,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z495,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z496,z5,z6]),(0,[z1,z2,z3,z4,z5,z497,z6]),(1,[z1,z2,z3,z4,z181,z5]),(0,[z24,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z117]),(0,[z317,z78,z1,z2,z3,z4,z5])],[(0,[z139,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z498,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z499]),(0,[z1,z500,z2,z3,z4,z5,z6])],[(0,[z112,z1,z57,z2,z3,z4,z6]),(0,[z24,z1,z2,z3,z115,z4,z5]),(0,[z1,z501,z2,z3,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z503,z4,z5,z6]),(0,[z1,z504,z2,z3,z4,z5,z6]),(0,[z505,z1,z2,z3,z4,z5,z6])],[(0,[z1,z506,z2,z3,z4,z5,z6]),(0,[z1,z2,z507,z3,z4,z5,z6]),(0,[z1,z2,z3,z508,z4,z5,z6])],[],[(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z510,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z58,z6])],[(0,[z1,z2,z511,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z122,z125,z3,z5,z6]),(0,[z166,z1,z25,z2,z3,z4,z5]),(0,[z1,z2,z3,z512,z4,z5,z6])]],
   [[(0,[z1,z513,z2,z3,z4,z5,z6]),(0,[z1,z79,z264,z2,z3,z5,z6])],[],[(0,[z1,z2,z514,z3,z4,z5,z6]),(0,[z1,z18,z2,z38,z4,z5,z6]),(0,[z17,z1,z2,z3,z99,z5,z6]),(0,[z515,z1,z2,z3,z4,z5,z6])],[(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z119,z207,z2,z3,z4,z5,z6]),(0,[z1,z517,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z205,z6]),(0,[z1,z2,z3,z4,z5,z216,z90])],[(1,[z24,z1,z2,z3,z4,z5]),(0,[z1,z518,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z90]),(1,[z1,z132,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z6,z519]),(0,[z14,z1,z18,z2,z4,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z522,z1,z2,z3,z4,z5,z6]),(0,[z523,z1,z2,z3,z4,z5,z6])],[(0,[z524,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z525,z5,z6]),(0,[z1,z526,z2,z3,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z80,z5]),(0,[z78,z1,z527,z2,z3,z4,z5]),(0,[z78,z1,z2,z169,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z529,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z530,z6])],[(0,[z178,z1,z45,z2,z3,z5,z6]),(0,[z1,z2,z3,z531,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z140,z3,z4,z5]),(0,[z24,z1,z1,z2,z3,z4,z5]),(0,[z532,z1,z2,z3,z4,z5,z6]),(0,[z166,z1,z25,z2,z3,z5,z6])],[(0,[z1,z533,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z534,z5,z6])],[(0,[z1,z2,z3,z4,z5,z535,z6]),(0,[z1,z536,z2,z3,z4,z5,z6]),(0,[z537,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z115,z4,z5]),(0,[z1,z2,z3,z4,z5,z538,z6]),(0,[z78,z2,z3,z4,z5,z63,z6])],[(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z540,z6]),(0,[z1,z2,z3,z4,z5,z6,z541]),(0,[z1,z2,z542,z3,z4,z5,z6]),(0,[z166,z1,z2,z3,z126,z5,z6])],[(0,[z178,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z543,z3,z4,z5,z6]),(0,[z1,z2,z3,z544,z4,z5,z6]),(0,[z1,z545,z2,z3,z4,z5,z6])],[(0,[z546,z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z547,z6]),(0,[z1,z2,z3,z548,z4,z5,z6]),(0,[z1,z2,z549,z3,z4,z5,z6]),(1,[z114,z1,z2,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z128])]],
   [[(0,[z1,z2,z3,z4,z181,z5,z107]),(1,[z98,z1,z38,z4,z5,z6])],[(1,[z78,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z538]),(0,[z1,z2,z3,z4,z5,z550,z6]),(0,[z1,z25,z2,z3,z5,z6,z216])],[(0,[z537,z1,z2,z3,z4,z5,z6]),(1,[z141,z2,z3,z10,z5,z6]),(0,[z1,z2,z3,z4,z5,z281,z6]),(0,[z98,z1,z3,z38,z4,z5,z6]),(0,[z1,z2,z3,z551,z4,z5,z6]),(0,[z1,z2,z125,z3,z99,z5,z6]),(0,[z1,z2,z3,z552,z4,z5,z6]),(0,[z1,z2,z3,z4,z553,z5,z6])],[],[(0,[z1,z2,z3,z554,z4,z5,z6]),(0,[z1,z2,z3,z4,z555,z5,z6]),(0,[z84,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z556,z5,z6])],[(0,[z1,z557,z2,z3,z4,z5,z6]),(0,[z546,z1,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z122,z3,z4,z5])],[(0,[z24,z1,z2,z3,z4,z5,z205]),(0,[z1,z2,z3,z4,z5,z6,z558])],[(0,[z78,z78,z1,z2,z3,z4,z5]),(0,[z78,z48,z1,z2,z3,z4,z5]),(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z560,z1,z2,z3,z4,z5,z6]),(1,[z48,z1,z2,z49,z4,z6])]],
   [[(0,[z24,z178,z1,z2,z3,z4,z5])],[(0,[z24,z2,z3,z4,z5,z6,z117]),(0,[z78,z1,z2,z3,z4,z80,z5]),(0,[z1,z2,z3,z561,z4,z99,z6]),(0,[z1,z2,z49,z4,z5,z59,z6])],[(0,[z1,z2,z3,z562,z4,z5,z6]),(0,[z1,z2,z3,z136,z4,z5,z309]),(0,[z402,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z12,z6,z90]),(0,[z24,z1,z36,z2,z3,z4,z5]),(0,[z78,z1,z264,z2,z3,z4,z5]),(0,[z1,z2,z563,z3,z4,z5,z6]),(0,[z1,z564,z2,z3,z4,z5,z6])],[(0,[z11,z24,z1,z2,z3,z4,z5]),(0,[z24,z1,z2,z35,z3,z4,z5]),(0,[z1,z2,z565,z3,z4,z5,z6])],[(0,[z14,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z17,z1,z2,z125,z4,z5,z6]),(0,[z1,z2,z3,z566,z4,z5,z6])],[(0,[z14,z98,z1,z2,z4,z5,z6]),(0,[z567,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z568,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z569,z6]),(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z1,z571,z2,z3,z4,z5,z6]),(0,[z1,z2,z572,z3,z4,z5,z6])],[(0,[z78,z1,z2,z77,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z573,z6]),(0,[z1,z265,z2,z3,z99,z5,z6]),(0,[z574,z1,z2,z3,z4,z5,z6])],[(0,[z1,z575,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z576]),(0,[z1,z2,z3,z4,z5,z6,z577]),(0,[z1,z26,z57,z3,z4,z5,z6]),(0,[z1,z2,z3,z561,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z578]),(0,[z1,z79,z2,z35,z3,z4,z6]),(1,[z1,z79,z264,z2,z3,z6]),(0,[z1,z2,z3,z4,z579,z5,z6])]],
   [[(0,[z162,z185,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z87,z4,z5]),(0,[z78,z1,z2,z3,z4,z555,z5])],[(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6]),(0,[z17,z24,z1,z2,z3,z4,z5]),(0,[z581,z1,z2,z3,z4,z5,z6]),(0,[z1,z582,z2,z3,z4,z5,z6])],[(0,[z1,z583,z2,z3,z4,z5,z6]),(0,[z178,z2,z3,z136,z4,z5,z6]),(0,[z1,z265,z2,z122,z3,z5,z6])],[(0,[z1,z2,z332,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z584,z6]),(0,[z1,z2,z3,z4,z585,z5,z6])],[(0,[z1,z2,z3,z4,z5,z586,z6]),(0,[z1,z2,z3,z4,z5,z6,z587]),(0,[z1,z2,z588,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z434]),(0,[z111,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z38,z4,z5]),(0,[z1,z589,z2,z3,z4,z5,z6])],[(0,[z78,z1,z185,z2,z3,z4,z5]),(0,[z1,z2,z3,z590,z4,z5,z6]),(0,[z78,z112,z1,z2,z3,z4,z5]),(0,[z24,z1,z2,z3,z4,z5,z216]),(0,[z1,z3,z120,z4,z5,z6,z186]),(1,[z1,z2,z3,z4,z5,z363])],[(0,[z98,z139,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z591]),(0,[z592,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z3,z4,z5,z6]),(0,[z593,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z196,z2,z3,z136,z4,z5]),(0,[z24,z1,z2,z3,z4,z5,z184]),(0,[z1,z45,z2,z3,z5,z150,z6]),(0,[z1,z2,z3,z4,z5,z594,z6])],[(0,[z1,z2,z3,z28,z15,z4,z5]),(0,[z1,z2,z3,z595,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z6]),(1,[z1,z2,z3,z115,z205,z6])],[(1,[z14,z2,z15,z4,z5,z6]),(0,[z1,z2,z252,z140,z3,z4,z5]),(0,[z78,z178,z1,z2,z3,z4,z5]),(1,[z1,z265,z3,z5,z150,z6]),(1,[z1,z2,z3,z4,z5,z284]),(0,[z1,z2,z35,z4,z5,z59,z6]),(0,[z1,z2,z3,z596,z4,z5,z6])],[(0,[z1,z597,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z598,z4,z5,z6]),(0,[z1,z3,z46,z4,z5,z150,z6]),(0,[z1,z2,z3,z4,z599,z5,z6]),(0,[z1,z2,z600,z3,z4,z5,z6])],[(0,[z1,z2,z77,z3,z4,z5,z6]),(0,[z141,z1,z2,z3,z136,z5,z6]),(0,[z1,z2,z46,z40,z4,z5,z6]),(0,[z1,z2,z122,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z601,z6])],[(0,[z1,z18,z169,z3,z4,z5,z6]),(0,[z1,z2,z602,z3,z4,z5,z6]),(0,[z1,z2,z142,z100,z3,z4,z5])],[(0,[z1,z2,z3,z603,z4,z5,z6]),(0,[z1,z2,z3,z4,z386,z5,z6]),(0,[z78,z1,z2,z421,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z604])],[(0,[z1,z2,z3,z605,z4,z5,z6]),(0,[z1,z169,z3,z38,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z12,z5,z434]),(0,[z1,z606,z2,z3,z4,z5,z6]),(0,[z607,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z608,z3,z4,z5,z6]),(0,[z609,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z332,z77,z3,z4,z5]),(0,[z224,z1,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z3,z120,z4,z5]),(0,[z1,z25,z2,z3,z126,z4,z5])],[(0,[z1,z2,z3,z610,z4,z5,z6]),(0,[z611,z1,z2,z3,z4,z5,z6]),(0,[z612,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z87,z4,z5]),(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z615,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z616,z5,z6]),(1,[z1,z2,z3,z4,z5,z309]),(0,[z68,z1,z2,z3,z4,z12,z6]),(0,[z617,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z618,z6]),(0,[z1,z2,z619,z3,z4,z5,z6])],[(0,[z1,z265,z3,z4,z5,z150,z6]),(0,[z1,z2,z3,z620,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z5,z281]),(0,[z24,z1,z2,z3,z4,z5,z90]),(0,[z1,z265,z2,z3,z46,z5,z6]),(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z1,z2,z622,z3,z4,z5,z6]),(0,[z17,z1,z2,z4,z5,z59,z6]),(1,[z1,z2,z133,z3,z5,z6]),(0,[z1,z2,z623,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z624,z5,z6]),(0,[z1,z2,z125,z3,z4,z5,z6]),(0,[z1,z625,z2,z3,z4,z5,z6])]],
   [[(0,[z612,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z24,z1,z2,z169,z3,z4,z5]),(0,[z460,z78,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z4,z5,z216]),(0,[z1,z2,z3,z627,z4,z5,z6]),(0,[z1,z628,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z629,z5,z6]),(1,[z89,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z630,z6]),(0,[z2,z3,z4,z12,z5,z107,z6]),(0,[z1,z631,z2,z3,z4,z5,z6]),(0,[z1,z18,z2,z3,z4,z5,z6])],[(0,[z162,z1,z2,z3,z4,z5,z6]),(0,[z24,z1,z2,z140,z3,z4,z5]),(0,[z24,z1,z2,z3,z4,z386,z6]),(0,[z1,z2,z3,z4,z5,z632,z6]),(0,[z1,z633,z2,z3,z4,z5,z6]),(0,[z165,z1,z2,z142,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z634]),(1,[z68,z1,z36,z2,z3,z4])],[(0,[z1,z2,z635,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z48,z1,z79,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z636,z6]),(0,[z1,z2,z637,z3,z4,z5,z6]),(0,[z1,z2,z3,z638,z4,z5,z6]),(0,[z1,z639,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z220,z4,z5,z6]),(0,[z640,z1,z2,z3,z4,z5,z6]),(0,[z212,z1,z2,z3,z4,z5,z6]),(0,[z213,z1,z2,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z5,z6]),(0,[z641,z1,z2,z3,z4,z5,z6]),(0,[z1,z642,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z643,z4,z5,z6])],[(0,[z644,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z645]),(0,[z1,z2,z646,z3,z4,z5,z6]),(0,[z1,z2,z3,z647,z4,z5,z6])],[(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z648,z4,z5,z6]),(0,[z1,z2,z3,z4,z649,z5,z6])]],
   [[(0,[z650,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z125,z3,z4,z5]),(0,[z1,z2,z651,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z652,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z653]),(0,[z1,z185,z2,z3,z220,z4,z5]),(0,[z48,z24,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z277,z5,z6]),(0,[z654,z1,z2,z3,z4,z5,z6])],[(0,[z655,z1,z2,z3,z4,z5,z6]),(0,[z656,z1,z2,z3,z4,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z186]),(0,[z1,z264,z2,z3,z4,z5,z6])],[(0,[z68,z24,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z120,z4,z5]),(0,[z1,z265,z2,z3,z4,z5,z6]),(0,[z1,z2,z657,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z658,z6])],[(0,[z222,z162,z2,z3,z4,z5,z6]),(0,[z1,z2,z659,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z117])],[(0,[z1,z2,z3,z4,z660,z5,z6]),(0,[z78,z1,z2,z100,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z661,z6]),(0,[z1,z2,z3,z662,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z186]),(0,[z119,z237,z2,z3,z4,z5,z6])],[(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z26,z2,z3,z4,z6]),(0,[z78,z1,z2,z3,z4,z5,z63]),(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z184])],[(0,[z1,z664,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z386,z6]),(0,[z1,z665,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z666,z6]),(0,[z48,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z417,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z667,z6]),(0,[z1,z2,z3,z4,z5,z668,z6]),(0,[z1,z2,z3,z669,z4,z5,z6])],[(1,[z24,z2,z77,z3,z4,z5]),(0,[z1,z2,z257,z3,z4,z5,z6]),(0,[z1,z2,z670,z3,z4,z5,z6]),(0,[z17,z1,z2,z122,z3,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z671,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z673,z6]),(0,[z1,z2,z674,z3,z4,z5,z6])],[(0,[z24,z112,z2,z3,z4,z5,z6]),(0,[z24,z1,z264,z2,z3,z4,z5]),(0,[z1,z2,z257,z169,z3,z5,z6])],[(0,[z162,z1,z185,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z675,z6]),(1,[z207,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z495,z5,z6]),(1,[z1,z2,z608,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z676])],[(0,[z24,z2,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z677,z5,z6]),(0,[z678,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z679,z4,z5,z6]),(0,[z1,z199,z2,z3,z4,z5,z186]),(1,[z1,z2,z3,z561,z4,z6]),(0,[z1,z2,z608,z35,z3,z4,z5]),(0,[z680,z1,z2,z3,z4,z5,z6]),(0,[z681,z1,z2,z3,z4,z5,z6]),(0,[z682,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z683,z4,z5,z6]),(0,[z1,z2,z684,z3,z4,z5,z6]),(0,[z1,z2,z685,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z12,z6]),(0,[z1,z57,z2,z3,z4,z6,z21]),(0,[z119,z1,z3,z120,z4,z5,z6]),(0,[z1,z686,z2,z3,z4,z5,z6]),(0,[z1,z2,z49,z3,z4,z5,z6]),(0,[z1,z687,z2,z3,z4,z5,z6])],[(0,[z24,z1,z2,z77,z3,z4,z5]),(0,[z1,z79,z264,z2,z3,z4,z6]),(0,[z1,z2,z3,z126,z5,z6,z216])]],
   [[(1,[z1,z175,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z688,z6]),(0,[z1,z527,z2,z3,z4,z5,z6]),(0,[z1,z689,z2,z3,z4,z5,z6]),(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z1,z2,z690,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z72,z6])],[(1,[z1,z196,z2,z3,z4,z5]),(0,[z78,z1,z199,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z691,z5,z6]),(0,[z692,z1,z2,z3,z4,z5,z6]),(1,[z24,z1,z2,z3,z4,z281]),(0,[z1,z2,z3,z693,z4,z5,z6]),(0,[z694,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z59,z6]),(0,[z1,z2,z3,z4,z5,z695,z6])],[(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z403,z3,z4,z5,z6]),(0,[z1,z2,z3,z697,z4,z5,z6]),(0,[z1,z2,z698,z3,z4,z5,z6])],[],[(1,[z76,z1,z2,z4,z5,z6]),(0,[z1,z699,z2,z3,z4,z5,z6]),(0,[z700,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z495,z5,z6]),(0,[z1,z701,z2,z3,z4,z5,z6])],[(0,[z417,z1,z2,z77,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z702]),(0,[z24,z1,z2,z3,z38,z4,z5]),(0,[z2,z3,z4,z5,z63,z6,z117]),(0,[z703,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z704,z5,z6]),(0,[z1,z705,z2,z3,z4,z5,z6])],[(0,[z24,z1,z185,z2,z3,z4,z5]),(0,[z24,z112,z1,z2,z3,z4,z5]),(0,[z539,z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z316,z4,z5,z6]),(0,[z1,z3,z87,z4,z5,z6,z21]),(0,[z1,z19,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z706,z6]),(0,[z1,z2,z133,z35,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z3,z4,z707,z5,z6]),(0,[z24,z1,z2,z3,z708,z5]),(0,[z1,z18,z2,z277,z5,z6]),(0,[z1,z2,z709,z3,z4,z6]),(0,[z710,z1,z2,z4,z5,z6]),(0,[z1,z36,z2,z3,z311,z4])],[(0,[z1,z2,z3,z4,z711,z6]),(0,[z78,z680,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z712]),(0,[z713,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z309]),(0,[z141,z224,z2,z3,z10,z5]),(0,[z1,z714,z3,z4,z5,z6]),(0,[z715,z1,z2,z3,z4,z5])],[(0,[z1,z2,z716,z4,z5,z6]),(0,[z1,z2,z3,z717,z5,z6]),(0,[z78,z98,z1,z38,z4,z5])],[(0,[z1,z718,z2,z3,z4,z5])],[(0,[z11,z486,z2,z3,z4,z6]),(0,[z245,z1,z403,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z719]),(0,[z119,z1,z3,z120,z4,z58])],[(0,[z1,z175,z116,z2,z3,z6]),(0,[z2,z720,z15,z4,z5,z6]),(0,[z24,z1,z2,z193,z4,z5]),(0,[z721,z2,z3,z4,z5,z6]),(0,[z1,z57,z2,z3,z4,z284])],[(0,[z1,z2,z722,z4,z5,z6]),(0,[z1,z2,z723,z3,z4,z5])]],
   [[(0,[z1,z724,z3,z4,z5,z6]),(0,[z24,z2,z3,z4,z5,z519]),(0,[z165,z1,z2,z142,z4,z5])],[],[(0,[z78,z1,z116,z2,z3,z5]),(0,[z24,z1,z725,z3,z4,z5]),(0,[z1,z2,z3,z4,z386,z281]),(0,[z24,z392,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z386,z90]),(0,[z1,z2,z3,z4,z5,z726])],[(0,[z1,z2,z3,z727,z5,z6]),(0,[z1,z728,z3,z4,z5,z6]),(0,[z1,z2,z3,z729,z4,z5]),(0,[z730,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z731])],[(0,[z162,z2,z3,z220,z4,z5]),(0,[z1,z732,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z447,z281]),(0,[z1,z169,z733,z4,z5,z6]),(0,[z2,z3,z4,z5,z734,z6])],[(0,[z24,z2,z3,z4,z579,z5]),(0,[z1,z2,z3,z4,z735,z6])],[(0,[z1,z736,z2,z3,z220,z4]),(0,[z24,z2,z3,z4,z5,z348]),(0,[z1,z2,z737,z4,z5,z6]),(0,[z738,z1,z2,z3,z4,z5])]],
   [[(0,[z76,z1,z116,z2,z5,z6]),(0,[z98,z1,z415,z4,z5,z6])],[(0,[z417,z24,z2,z3,z4,z5]),(0,[z78,z24,z2,z3,z4,z386]),(0,[z24,z1,z132,z2,z3,z4]),(0,[z739,z1,z2,z3,z4,z5]),(0,[z1,z2,z740,z3,z561,z4]),(0,[z1,z2,z3,z4,z741,z6]),(0,[z89,z2,z3,z4,z80,z5])],[(0,[z1,z2,z742,z3,z4,z5]),(1,[z1,z733,z4,z5,z6]),(0,[z1,z743,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z219,z90]),(0,[z165,z1,z2,z744,z4,z5]),(0,[z1,z745,z2,z3,z4,z5])],[(0,[z417,z2,z3,z4,z5,z63]),(0,[z417,z1,z2,z73,z4,z5]),(0,[z1,z2,z3,z4,z746,z5]),(0,[z24,z89,z2,z3,z4,z281]),(0,[z78,z682,z2,z3,z4,z5]),(0,[z138,z207,z2,z3,z4,z5]),(0,[z1,z2,z747,z3,z5,z6])],[(0,[z1,z2,z748,z4,z5,z6]),(0,[z1,z2,z749,z4,z5,z6]),(0,[z24,z178,z2,z3,z136,z5]),(0,[z1,z2,z3,z4,z181,z90]),(0,[z1,z2,z3,z4,z181,z281]),(0,[z89,z57,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z750,z284]),(0,[z1,z2,z751,z99,z5,z6])],[(0,[z1,z45,z155,z3,z5,z6]),(0,[z1,z2,z3,z4,z386,z6]),(0,[z78,z89,z2,z3,z4,z5]),(0,[z1,z2,z3,z752,z5,z6]),(0,[z1,z3,z753,z4,z5,z186]),(0,[z48,z1,z2,z669,z4,z6]),(0,[z754,z1,z2,z3,z4,z5])],[(0,[z24,z116,z2,z77,z3,z5]),(0,[z24,z1,z2,z3,z755,z5]),(0,[z78,z1,z2,z257,z3,z5]),(0,[z78,z2,z3,z4,z5,z668]),(0,[z1,z3,z4,z756,z5,z6])]],
   [[(0,[z76,z1,z223,z2,z4,z6]),(0,[z1,z2,z757,z4,z5,z6]),(0,[z98,z1,z2,z277,z5,z6]),(0,[z1,z2,z3,z4,z758,z6])],[(0,[z1,z759,z2,z3,z4,z5])],[(0,[z222,z175,z77,z3,z4,z6]),(0,[z417,z237,z2,z3,z4,z5]),(0,[z17,z1,z2,z355,z5,z6]),(0,[z760,z2,z3,z4,z5,z6]),(0,[z1,z2,z733,z4,z5,z6]),(0,[z1,z761,z2,z3,z4,z5]),(0,[z1,z762,z2,z3,z4,z5]),(0,[z763,z1,z2,z3,z4,z5]),(0,[z119,z1,z2,z3,z4,z58]),(0,[z1,z764,z2,z3,z4,z6])],[(0,[z207,z2,z3,z4,z5,z6]),(0,[z139,z2,z140,z4,z5,z110])],[(0,[z11,z24,z2,z3,z4,z12]),(0,[z765,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z766]),(0,[z1,z2,z767,z3,z115,z6])],[(0,[z24,z1,z2,z125,z99,z5]),(0,[z1,z2,z3,z768,z5,z6])],[(0,[z24,z2,z3,z4,z12,z386]),(0,[z24,z1,z2,z3,z727,z5]),(0,[z769,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z770])],[(0,[z1,z2,z252,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z771]),(0,[z1,z2,z3,z4,z5,z772]),(0,[z2,z3,z4,z5,z72,z6])]],
   [[(0,[z1,z18,z511,z4,z5,z6]),(0,[z1,z196,z2,z3,z4,z5]),(0,[z1,z2,z257,z3,z5,z6]),(0,[z1,z18,z257,z169,z5,z6]),(0,[z1,z2,z133,z3,z5,z363])],[(0,[z1,z2,z3,z773,z4,z6]),(0,[z24,z1,z2,z3,z4,z281]),(0,[z78,z567,z2,z3,z4,z5]),(0,[z774,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z775]),(0,[z2,z3,z4,z5,z776,z6])],[(0,[z1,z2,z777,z4,z5,z6]),(0,[z1,z2,z720,z4,z5,z6]),(0,[z410,z1,z2,z3,z4,z281]),(0,[z1,z45,z3,z756,z5,z6]),(0,[z1,z425,z2,z3,z4,z90])],[(0,[z24,z2,z3,z4,z411,z5]),(0,[z2,z3,z4,z5,z778,z6]),(0,[z779,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z158,z90])],[(0,[z1,z2,z3,z780,z5,z6]),(0,[z78,z1,z781,z3,z4,z5]),(0,[z1,z199,z2,z3,z4,z58]),(0,[z1,z2,z49,z782,z4,z6]),(0,[z1,z2,z193,z5,z205,z6])],[(0,[z1,z2,z783,z3,z5,z6]),(0,[z1,z784,z2,z3,z4,z6]),(0,[z1,z3,z785,z4,z5,z6])],[(0,[z222,z78,z77,z3,z4,z5]),(0,[z1,z2,z3,z4,z786,z6])],[(0,[z24,z672,z2,z3,z4,z5]),(0,[z1,z2,z142,z37,z4,z5]),(0,[z1,z787,z2,z3,z4,z5])]],
   [[(0,[z157,z1,z2,z3,z344,z5]),(0,[z1,z788,z2,z3,z4,z5]),(0,[z1,z789,z2,z3,z4,z5]),(0,[z1,z2,z767,z3,z5,z6])],[(0,[z2,z140,z720,z4,z5,z6]),(0,[z78,z239,z2,z3,z4,z5])],[(0,[z24,z1,z57,z3,z4,z21]),(0,[z1,z790,z2,z3,z4,z6]),(0,[z47,z1,z2,z99,z5,z6]),(0,[z1,z791,z2,z3,z4,z5]),(0,[z792,z1,z2,z3,z4,z5]),(0,[z1,z793,z2,z3,z5,z216])],[(0,[z794,z1,z2,z3,z4,z5]),(0,[z1,z64,z3,z120,z4,z5]),(0,[z1,z2,z3,z126,z447,z5]),(0,[z1,z57,z388,z3,z4,z6]),(0,[z795,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z796,z6])],[(0,[z2,z3,z4,z711,z107,z6]),(0,[z487,z24,z2,z3,z4,z5]),(0,[z119,z1,z3,z436,z4,z5]),(0,[z1,z2,z782,z4,z59,z6]),(0,[z1,z36,z2,z431,z3,z4])],[(0,[z1,z2,z3,z4,z797,z6]),(0,[z24,z1,z2,z722,z4,z5]),(0,[z157,z1,z2,z3,z4,z281]),(0,[z1,z3,z4,z798,z6,z21])],[(0,[z139,z2,z140,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z799]),(0,[z78,z1,z2,z3,z4,z281]),(0,[z1,z2,z800,z3,z4,z5]),(0,[z1,z2,z551,z99,z5,z6])],[(0,[z1,z57,z3,z4,z6,z21]),(0,[z801,z2,z3,z4,z5,z6]),(0,[z1,z2,z142,z572,z4,z5])]],
   [[(0,[z1,z290,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z80,z281]),(0,[z1,z45,z3,z46,z5,z6]),(0,[z802,z2,z3,z4,z5,z6]),(0,[z1,z501,z2,z3,z4,z90]),(0,[z1,z803,z3,z4,z5,z6]),(0,[z89,z2,z3,z4,z5,z216]),(0,[z1,z2,z3,z4,z80,z90]),(0,[z1,z804,z2,z3,z4,z90])],[(0,[z1,z2,z3,z4,z9,z5])],[(0,[z1,z2,z3,z805,z4,z6])],[(0,[z1,z2,z3,z806,z5,z6]),(0,[z1,z2,z3,z807,z5,z6]),(0,[z2,z3,z4,z5,z63,z434]),(0,[z78,z1,z808,z3,z4,z5]),(0,[z78,z1,z18,z169,z4,z5])],[(0,[z1,z809,z2,z3,z4,z5]),(0,[z24,z593,z2,z3,z4,z5]),(0,[z1,z2,z608,z3,z495,z5])],[(0,[z1,z2,z3,z4,z810,z5]),(1,[z2,z3,z4,z711,z6]),(0,[z1,z2,z3,z4,z5,z811])],[(0,[z78,z76,z1,z2,z4,z5]),(0,[z378,z77,z3,z4,z5,z6]),(0,[z1,z2,z73,z332,z4,z5]),(0,[z1,z2,z3,z812,z4,z5]),(0,[z1,z2,z125,z561,z99,z6])],[(0,[z1,z2,z3,z4,z813,z6]),(0,[z1,z2,z814,z4,z5,z6]),(0,[z1,z199,z326,z3,z4,z5]),(0,[z207,z36,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z815,z4,z5,z6])],[(0,[z222,z116,z77,z3,z5,z6]),(0,[z1,z2,z3,z28,z4,z5]),(0,[z24,z1,z2,z3,z4,z816])],[(0,[z222,z73,z77,z4,z5,z6]),(0,[z1,z2,z817,z3,z4,z6]),(0,[z1,z818,z3,z4,z5,z6]),(0,[z1,z290,z2,z3,z4,z386]),(0,[z78,z2,z3,z4,z5,z347]),(0,[z819,z2,z3,z4,z5,z6]),(0,[z1,z265,z177,z3,z5,z6]),(0,[z1,z2,z751,z4,z5,z6]),(0,[z1,z820,z2,z3,z5,z6])],[(0,[z24,z1,z2,z3,z806,z5]),(0,[z2,z3,z4,z5,z821,z117])],[(1,[z724,z3,z4,z5,z6]),(0,[z141,z78,z2,z3,z10,z5]),(0,[z1,z2,z3,z4,z5,z822]),(0,[z78,z1,z2,z3,z495,z5])],[(0,[z78,z1,z2,z3,z561,z4]),(0,[z1,z2,z3,z823,z5,z6])],[(0,[z681,z24,z2,z3,z4,z5])],[(0,[z1,z2,z332,z3,z4,z5]),(0,[z402,z1,z2,z3,z4,z281]),(0,[z24,z491,z2,z3,z4,z5])]],
   [[(0,[z24,z1,z2,z73,z4,z5]),(0,[z1,z2,z3,z4,z824,z5]),(0,[z1,z2,z3,z4,z5,z825]),(0,[z11,z290,z2,z3,z4,z12]),(0,[z180,z24,z2,z3,z4,z386]),(0,[z1,z18,z733,z4,z5,z6]),(0,[z1,z18,z422,z4,z5,z6])],[],[(0,[z826,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z798,z5,z6])],[(0,[z1,z2,z827,z4,z5,z6])],[(0,[z1,z2,z3,z4,z816,z6]),(0,[z24,z2,z3,z4,z5,z653]),(0,[z1,z828,z3,z4,z5,z6]),(0,[z24,z1,z829,z3,z4,z5]),(0,[z78,z500,z2,z3,z4,z5]),(0,[z1,z2,z3,z830,z5,z6]),(0,[z1,z2,z744,z3,z4,z5])],[(0,[z1,z2,z3,z4,z831,z6]),(0,[z1,z2,z3,z4,z832,z6]),(0,[z1,z2,z3,z833,z4,z5]),(0,[z180,z89,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z834]),(0,[z1,z2,z3,z4,z5,z835]),(0,[z14,z78,z2,z15,z4,z5]),(0,[z89,z2,z3,z4,z107,z6]),(0,[z24,z1,z2,z3,z4,z786]),(0,[z24,z642,z2,z3,z4,z5]),(0,[z24,z237,z2,z3,z4,z5]),(0,[z1,z733,z38,z4,z5,z6]),(0,[z1,z265,z3,z756,z5,z6]),(0,[z119,z89,z2,z3,z4,z5]),(0,[z1,z79,z2,z3,z247,z6])],[(0,[z1,z836,z3,z4,z5,z6]),(0,[z1,z2,z837,z4,z5,z6])]],
   [[(0,[z838,z2,z3,z4,z5,z6])],[(0,[z1,z175,z2,z73,z4,z6]),(0,[z478,z24,z2,z3,z4,z5]),(0,[z1,z2,z3,z839,z4,z5]),(0,[z1,z2,z840,z3,z5,z6]),(0,[z89,z199,z2,z3,z4,z5]),(0,[z1,z2,z3,z841,z4,z5]),(0,[z166,z1,z25,z2,z3,z5])],[(0,[z222,z24,z77,z3,z4,z5]),(0,[z1,z2,z3,z755,z5,z6]),(0,[z78,z24,z2,z3,z4,z5]),(0,[z24,z592,z2,z3,z4,z5]),(0,[z24,z1,z2,z35,z4,z59]),(0,[z78,z1,z19,z2,z3,z4])],[(0,[z24,z1,z2,z842,z4,z5])],[(0,[z24,z2,z145,z3,z4,z5]),(0,[z1,z527,z3,z4,z5,z186])],[(0,[z78,z1,z2,z73,z4,z5]),(0,[z1,z2,z3,z4,z5,z843]),(0,[z78,z2,z3,z4,z5,z63])],[(0,[z112,z2,z3,z4,z711,z6]),(0,[z78,z451,z2,z3,z4,z5]),(0,[z207,z2,z3,z120,z4,z5])],[(0,[z24,z223,z2,z77,z3,z4]),(0,[z1,z2,z3,z4,z5,z844]),(0,[z845,z1,z2,z3,z4,z5]),(0,[z48,z1,z2,z495,z5,z6]),(0,[z1,z2,z22,z3,z115,z205])]],
   [[(0,[z98,z1,z498,z4,z5,z6]),(0,[z141,z2,z3,z707,z5,z6])],[(0,[z846,z1,z2,z4,z5,z6]),(0,[z1,z847,z3,z4,z5,z6]),(0,[z24,z112,z2,z3,z4,z386]),(0,[z24,z112,z26,z2,z3,z4]),(0,[z1,z2,z848,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z849]),(0,[z1,z2,z3,z4,z850,z6]),(0,[z78,z1,z847,z3,z4,z5]),(0,[z207,z2,z3,z4,z5,z90]),(0,[z851,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z852])],[(0,[z178,z196,z2,z3,z136,z5]),(0,[z1,z2,z3,z4,z74,z90]),(0,[z1,z2,z561,z4,z59,z6]),(0,[z1,z2,z3,z4,z5,z853]),(0,[z1,z2,z133,z608,z3,z5]),(0,[z1,z2,z142,z744,z4,z5])],[(0,[z1,z2,z3,z4,z5,z854]),(0,[z24,z342,z2,z3,z4,z5]),(0,[z212,z1,z2,z3,z232,z5]),(0,[z1,z855,z2,z3,z4,z6])],[(0,[z1,z269,z175,z2,z3,z6]),(0,[z1,z856,z2,z3,z4,z5])],[(1,[z2,z720,z4,z5,z6]),(0,[z178,z2,z3,z136,z5,z6]),(0,[z1,z857,z3,z4,z5,z6]),(0,[z858,z1,z2,z3,z4,z5]),(0,[z48,z24,z1,z2,z49,z4]),(0,[z78,z1,z2,z193,z4,z5])],[(0,[z24,z223,z2,z3,z4,z6]),(0,[z24,z2,z3,z4,z12,z5]),(0,[z1,z859,z2,z3,z4,z5]),(0,[z317,z1,z2,z316,z4,z5]),(0,[z78,z84,z1,z2,z4,z5]),(0,[z1,z45,z2,z40,z5,z6])]],
   [[(0,[z1,z2,z3,z220,z4,z5]),(0,[z1,z2,z3,z4,z860,z5]),(0,[z1,z2,z3,z4,z861,z5]),(0,[z24,z351,z2,z3,z4,z5]),(0,[z24,z1,z2,z3,z4,z862]),(0,[z78,z1,z790,z2,z3,z4]),(0,[z78,z703,z2,z3,z4,z5]),(0,[z98,z1,z733,z4,z5,z6]),(0,[z1,z2,z122,z298,z5,z6]),(0,[z1,z2,z35,z495,z59,z6])],[(0,[z24,z162,z185,z3,z4,z5]),(0,[z224,z1,z2,z3,z4,z5]),(0,[z24,z1,z2,z3,z4,z863]),(0,[z1,z3,z46,z756,z5,z6])],[(0,[z24,z2,z3,z4,z496,z5]),(0,[z1,z2,z864,z3,z4,z5]),(0,[z1,z2,z3,z865,z5,z6]),(0,[z1,z2,z866,z4,z5,z6])],[(0,[z162,z185,z3,z4,z5,z6]),(0,[z24,z2,z3,z4,z5,z72])],[(0,[z1,z867,z2,z3,z5,z6]),(0,[z1,z2,z868,z3,z4,z5]),(0,[z1,z2,z869,z4,z5,z6]),(0,[z1,z2,z542,z99,z5,z6])],[(0,[z237,z2,z3,z4,z5,z6]),(0,[z417,z1,z175,z2,z3,z4]),(0,[z24,z1,z2,z870,z4,z5]),(0,[z31,z24,z2,z3,z4,z5]),(0,[z871,z1,z2,z3,z4,z5])],[(0,[z1,z2,z872,z4,z5,z6]),(0,[z1,z2,z3,z873,z4,z5]),(0,[z1,z2,z40,z4,z5,z6])],[(0,[z1,z874,z2,z3,z5,z6]),(0,[z0,z24,z2,z3,z4,z5]),(0,[z11,z2,z3,z4,z12,z6]),(0,[z539,z1,z2,z421,z4,z5]),(0,[z165,z1,z2,z316,z4,z5]),(0,[z89,z2,z3,z4,z80,z90]),(0,[z2,z3,z4,z80,z72,z90])]],
   [[(0,[z1,z2,z3,z875,z5,z6]),(0,[z319,z1,z64,z3,z4,z5]),(0,[z24,z1,z2,z3,z277,z5]),(0,[z1,z2,z421,z4,z5,z184]),(0,[z876,z1,z2,z3,z4,z5]),(0,[z1,z132,z2,z125,z99,z6])],[(0,[z877,z1,z2,z3,z4,z5]),(0,[z78,z1,z132,z2,z3,z4]),(0,[z1,z878,z3,z4,z5,z6]),(0,[z68,z89,z2,z3,z4,z5])],[(0,[z24,z1,z2,z133,z3,z5]),(0,[z78,z1,z879,z3,z4,z5])],[(0,[z1,z2,z3,z4,z880,z6]),(0,[z24,z2,z565,z3,z4,z5])],[(0,[z724,z77,z3,z4,z5,z6]),(0,[z417,z1,z2,z3,z4,z5]),(0,[z1,z175,z2,z332,z3,z4]),(0,[z1,z736,z2,z3,z4,z6]),(0,[z112,z2,z3,z4,z107,z6]),(0,[z78,z1,z732,z3,z4,z5]),(0,[z1,z2,z3,z4,z881,z6]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z883,z5,z6])],[(0,[z1,z2,z3,z4,z5,z884]),(0,[z78,z178,z2,z3,z136,z5]),(0,[z78,z17,z1,z2,z122,z5]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z886,z1,z2,z3,z4,z5])],[(0,[z24,z2,z77,z3,z4,z281]),(0,[z1,z2,z3,z887,z5,z6]),(0,[z1,z2,z125,z99,z5,z6]),(0,[z1,z888,z2,z3,z4,z5]),(0,[z89,z25,z2,z3,z4,z5])],[(0,[z24,z162,z77,z3,z4,z5]),(0,[z1,z889,z2,z3,z4,z6]),(0,[z24,z581,z2,z3,z4,z5]),(0,[z1,z199,z254,z3,z4,z5]),(0,[z1,z2,z3,z4,z890,z6]),(0,[z1,z45,z3,z422,z5,z6])]],
   [[(0,[z1,z891,z2,z3,z5,z6]),(0,[z1,z116,z2,z73,z5,z6]),(0,[z162,z185,z3,z4,z5,z229]),(0,[z24,z162,z2,z3,z4,z386]),(0,[z24,z233,z2,z3,z4,z5])],[(0,[z1,z269,z2,z3,z5,z6]),(0,[z1,z223,z2,z3,z4,z6]),(0,[z162,z64,z3,z4,z5,z6]),(0,[z1,z793,z2,z3,z126,z5])],[(0,[z1,z892,z3,z4,z5,z6]),(0,[z1,z2,z893,z3,z4,z6]),(0,[z24,z2,z3,z4,z599,z5]),(0,[z1,z2,z3,z4,z5,z894]),(0,[z68,z1,z2,z3,z4,z350])],[(0,[z24,z1,z2,z3,z4,z895]),(0,[z896,z1,z2,z3,z4,z5]),(0,[z1,z2,z35,z4,z59,z6])],[(0,[z24,z139,z2,z140,z4,z5]),(0,[z897,z1,z2,z4,z5,z6])],[(0,[z78,z1,z2,z3,z277,z5]),(0,[z78,z1,z2,z125,z99,z5]),(0,[z1,z2,z898,z4,z5,z6]),(0,[z89,z2,z142,z3,z4,z5]),(0,[z1,z2,z3,z126,z5,z216])],[(0,[z899,z1,z2,z3,z4,z5]),(0,[z1,z900,z2,z3,z4,z5])],[(0,[z222,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z901,z5,z6]),(0,[z1,z2,z3,z902,z4,z5]),(0,[z24,z502,z2,z3,z4,z5]),(0,[z24,z2,z203,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z903]),(0,[z904,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z905,z6]),(0,[z2,z3,z4,z12,z281,z6]),(0,[z1,z906,z2,z3,z4,z6])],[(0,[z24,z2,z3,z465,z4,z5]),(0,[z1,z2,z907,z4,z5,z6]),(0,[z908,z2,z3,z4,z5,z6]),(0,[z1,z3,z120,z753,z4,z5]),(0,[z48,z1,z79,z2,z99,z6])],[(1,[z1,z3,z756,z5,z6]),(0,[z1,z2,z3,z4,z5,z909])],[(0,[z1,z2,z73,z4,z5,z6]),(0,[z1,z2,z3,z4,z862,z6]),(0,[z24,z1,z2,z3,z4,z910])],[(0,[z222,z332,z77,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z911]),(0,[z1,z2,z3,z4,z5,z912]),(0,[z24,z2,z3,z4,z5,z821]),(0,[z1,z913,z3,z4,z5,z6]),(0,[z17,z1,z2,z751,z5,z6])],[(0,[z14,z2,z720,z4,z5,z6]),(0,[z1,z2,z3,z707,z5,z6]),(0,[z24,z2,z3,z4,z5,z324])],[(0,[z914,z1,z2,z3,z4,z5]),(0,[z24,z112,z2,z3,z4,z107]),(0,[z1,z2,z3,z915,z4,z5]),(0,[z78,z2,z3,z4,z5,z658])],[(0,[z916,z1,z2,z3,z4,z5]),(0,[z546,z1,z2,z3,z4,z386]),(0,[z917,z2,z3,z4,z5,z6]),(0,[z1,z2,z767,z3,z4,z6]),(0,[z1,z2,z3,z441,z5,z216])]],
   [[(0,[z1,z918,z3,z4,z5,z6]),(0,[z24,z112,z2,z3,z4,z12]),(0,[z24,z1,z2,z3,z4,z919]),(0,[z1,z18,z169,z4,z5,z6]),(0,[z1,z2,z3,z561,z495,z6]),(0,[z1,z2,z920,z4,z5,z6])],[(0,[z180,z24,z2,z3,z4,z5]),(0,[z2,z3,z4,z12,z181,z5]),(0,[z84,z24,z1,z2,z4,z5])],[(0,[z1,z921,z3,z4,z5,z6]),(0,[z14,z2,z28,z15,z4,z5]),(0,[z410,z1,z2,z37,z4,z5]),(0,[z78,z1,z57,z3,z4,z21]),(0,[z1,z2,z3,z4,z555,z90]),(0,[z1,z2,z3,z756,z5,z6]),(0,[z1,z36,z804,z2,z3,z4])],[(0,[z1,z2,z3,z922,z5,z6]),(0,[z1,z2,z3,z4,z281,z6]),(0,[z24,z2,z3,z4,z386,z117]),(0,[z1,z265,z2,z40,z5,z6]),(0,[z1,z2,z3,z923,z5,z6]),(0,[z1,z2,z22,z3,z4,z5])],[(0,[z2,z924,z77,z3,z4,z5]),(0,[z138,z1,z527,z3,z4,z5]),(0,[z1,z2,z744,z100,z4,z5])],[(0,[z2,z3,z4,z5,z72,z434]),(0,[z78,z1,z857,z3,z4,z5]),(0,[z908,z1,z2,z3,z4,z5])],[(0,[z76,z24,z2,z77,z4,z5]),(0,[z17,z24,z1,z2,z122,z5]),(0,[z1,z2,z3,z925,z4,z5])],[(1,[z24,z223,z2,z3,z4]),(0,[z1,z2,z3,z4,z926,z6]),(0,[z17,z1,z2,z566,z5,z6])]],
   [[(0,[z222,z724,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z344,z5]),(0,[z78,z114,z1,z2,z4,z5]),(0,[z1,z2,z927,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z928])],[(0,[z1,z929,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z930,z6])],[(0,[z24,z207,z2,z3,z4,z5]),(0,[z682,z2,z3,z4,z12,z6]),(0,[z1,z2,z3,z931,z5,z6])],[(0,[z1,z2,z3,z4,z5,z110]),(0,[z1,z2,z3,z495,z5,z6]),(0,[z1,z2,z767,z3,z205,z6])],[(0,[z1,z2,z3,z4,z932,z5]),(0,[z1,z2,z3,z4,z181,z5]),(1,[z908,z2,z3,z4,z5])],[(0,[z24,z269,z2,z77,z3,z5]),(0,[z68,z1,z2,z3,z4,z181]),(0,[z2,z3,z4,z12,z6,z591]),(0,[z1,z25,z2,z3,z4,z281])],[(0,[z24,z1,z45,z3,z46,z5]),(0,[z1,z2,z3,z4,z5,z821])],[(0,[z1,z933,z2,z3,z5,z6]),(0,[z24,z1,z2,z3,z4,z926]),(0,[z1,z2,z35,z4,z59,z363])]],
   [[(0,[z14,z665,z2,z4,z5,z6]),(0,[z24,z2,z403,z3,z4,z5]),(0,[z934,z1,z2,z3,z4,z5])],[(0,[z24,z1,z175,z2,z3,z4]),(0,[z1,z935,z2,z3,z5,z6]),(0,[z2,z3,z136,z707,z5,z6]),(0,[z1,z2,z3,z936,z4,z6]),(0,[z1,z2,z3,z4,z58,z6])],[(0,[z24,z112,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z937]),(0,[z1,z2,z3,z4,z5,z938])],[(0,[z1,z2,z3,z4,z5,z939]),(0,[z1,z2,z3,z115,z495,z6])],[(0,[z24,z1,z223,z2,z3,z4]),(0,[z1,z2,z142,z3,z4,z281]),(0,[z1,z79,z2,z3,z561,z6])],[(0,[z1,z2,z3,z4,z5,z940]),(1,[z1,z2,z767,z3,z6])],[(0,[z1,z2,z941,z4,z5,z6]),(0,[z942,z1,z2,z4,z5,z6]),(0,[z1,z943,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z281]),(0,[z1,z2,z3,z944,z5,z6]),(0,[z945,z1,z2,z4,z5,z6])],[(0,[z946,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z947])]],
   [[(0,[z24,z1,z2,z3,z4,z5]),(0,[z1,z2,z948,z4,z5,z6])],[(0,[z1,z2,z949,z4,z5,z6]),(0,[z908,z2,z3,z4,z5,z284]),(0,[z1,z2,z143,z99,z5,z6])],[(0,[z1,z2,z3,z56,z4,z281]),(0,[z78,z48,z1,z2,z49,z4]),(0,[z1,z2,z608,z35,z4,z59])],[(0,[z1,z223,z116,z2,z3,z6]),(0,[z1,z2,z950,z3,z4,z5]),(0,[z78,z1,z45,z3,z46,z5])],[(0,[z24,z2,z73,z77,z4,z5]),(0,[z24,z1,z2,z3,z4,z951])],[(0,[z1,z2,z657,z99,z5,z6]),(0,[z1,z3,z753,z4,z5,z6]),(0,[z1,z2,z3,z952,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z175,z2,z3,z4]),(0,[z24,z1,z2,z3,z4,z953]),(0,[z78,z237,z2,z3,z4,z5]),(0,[z1,z2,z954,z4,z5,z6]),(0,[z1,z199,z3,z4,z5,z186]),(0,[z1,z2,z3,z561,z4,z853])],[(0,[z349,z24,z2,z3,z4,z5]),(0,[z24,z1,z2,z941,z4,z5]),(0,[z1,z79,z2,z3,z704,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z955]),(0,[z1,z2,z956,z4,z5,z6])],[(0,[z222,z417,z77,z3,z4,z5]),(0,[z24,z1,z2,z40,z4,z5]),(1,[z1,z3,z753,z4,z5]),(0,[z17,z1,z2,z122,z5,z6])],[(0,[z24,z1,z2,z3,z4,z386]),(0,[z24,z1,z2,z3,z4,z58]),(0,[z78,z1,z2,z35,z4,z59]),(0,[z1,z2,z495,z5,z59,z6]),(0,[z1,z264,z2,z767,z3,z6])],[(0,[z1,z269,z223,z2,z3,z6]),(0,[z957,z2,z3,z4,z5,z6])],[(0,[z24,z2,z77,z3,z4,z386]),(0,[z1,z2,z3,z4,z5,z958]),(0,[z207,z2,z3,z4,z5,z186])],[(0,[z1,z2,z3,z959,z4,z5]),(0,[z960,z2,z3,z4,z5,z6]),(0,[z1,z3,z756,z5,z150,z6]),(0,[z961,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z863,z6]),(0,[z1,z2,z3,z4,z5,z962]),(1,[z1,z804,z2,z3,z4])],[(0,[z1,z2,z3,z963,z4,z5]),(0,[z1,z2,z964,z3,z4,z5]),(0,[z1,z25,z2,z3,z323,z5])]],
   [[(0,[z24,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z286,z5,z216])],[(0,[z24,z162,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z965]),(0,[z24,z665,z2,z3,z4,z5]),(0,[z119,z1,z2,z3,z4,z281]),(0,[z1,z57,z3,z4,z798,z6]),(0,[z1,z2,z3,z753,z4,z5])],[(0,[z119,z1,z19,z3,z120,z4])],[(0,[z1,z2,z3,z4,z5,z229]),(0,[z24,z1,z269,z2,z3,z5]),(0,[z417,z1,z223,z2,z3,z4]),(0,[z141,z24,z2,z3,z10,z5]),(0,[z24,z1,z2,z3,z4,z797]),(0,[z1,z2,z3,z4,z281,z216]),(0,[z1,z2,z99,z5,z706,z6]),(0,[z48,z1,z2,z49,z4,z6])],[(0,[z76,z1,z2,z332,z4,z5]),(0,[z1,z2,z3,z4,z5,z966]),(0,[z24,z256,z2,z3,z4,z5]),(0,[z1,z3,z733,z4,z5,z6])],[(0,[z141,z2,z3,z9,z10,z5]),(0,[z24,z2,z3,z4,z12,z281]),(0,[z24,z2,z3,z4,z12,z90]),(0,[z98,z24,z1,z38,z4,z5]),(0,[z24,z2,z3,z4,z168,z5]),(0,[z1,z2,z3,z4,z281,z184]),(0,[z48,z1,z2,z561,z4,z6]),(0,[z967,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z968]),(0,[z78,z705,z2,z3,z4,z5]),(0,[z1,z969,z2,z3,z4,z5]),(0,[z1,z2,z3,z970,z5,z6])],[(0,[z222,z269,z77,z3,z5,z6]),(0,[z222,z223,z77,z3,z4,z6]),(0,[z2,z77,z3,z220,z4,z5]),(0,[z78,z1,z2,z3,z4,z386]),(0,[z24,z283,z2,z3,z4,z5]),(0,[z114,z24,z1,z2,z4,z5]),(0,[z24,z1,z2,z3,z115,z205]),(0,[z971,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z972,z4,z6])]],
   [[(0,[z973,z1,z2,z4,z5,z6]),(0,[z1,z2,z974,z3,z4,z5])],[(0,[z78,z162,z185,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z975]),(1,[z2,z3,z707,z5,z6]),(0,[z612,z1,z254,z3,z4,z5]),(0,[z24,z146,z2,z3,z4,z5]),(0,[z1,z976,z2,z3,z5,z6])],[(0,[z1,z977,z2,z3,z4,z5]),(0,[z89,z2,z3,z4,z281,z6]),(0,[z1,z2,z3,z978,z5,z6])],[(0,[z1,z199,z2,z3,z4,z281]),(0,[z78,z2,z3,z4,z5,z72]),(0,[z1,z2,z3,z979,z5,z6]),(0,[z980,z2,z3,z4,z5,z6]),(0,[z1,z3,z981,z4,z5,z6]),(0,[z1,z804,z2,z3,z4,z80])],[(0,[z1,z2,z982,z3,z4,z5]),(0,[z1,z983,z2,z3,z4,z5])],[(0,[z14,z24,z2,z15,z4,z5]),(0,[z180,z1,z2,z3,z4,z538]),(0,[z1,z2,z3,z4,z5,z984])],[(0,[z985,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z986]),(0,[z1,z2,z987,z4,z5,z6]),(0,[z1,z2,z561,z193,z4,z6]),(0,[z48,z1,z2,z782,z4,z6])],[(0,[z24,z112,z57,z2,z3,z4]),(0,[z89,z2,z3,z4,z12,z6]),(0,[z24,z255,z2,z3,z4,z5]),(0,[z1,z18,z169,z277,z5,z6])]],
   [[(0,[z84,z1,z2,z4,z5,z6]),(0,[z48,z1,z2,z193,z4,z6])],[(0,[z2,z3,z707,z10,z5,z6]),(0,[z119,z237,z3,z120,z4,z5])],[(0,[z1,z725,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z953,z6]),(0,[z78,z1,z2,z133,z3,z5]),(0,[z1,z79,z2,z193,z5,z6]),(0,[z988,z1,z2,z3,z4,z5])],[(0,[z1,z265,z369,z3,z5,z6]),(0,[z111,z1,z2,z3,z447,z5]),(0,[z24,z71,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z989])],[(0,[z24,z1,z265,z3,z5,z150]),(0,[z24,z545,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z115,z205]),(0,[z1,z2,z740,z3,z4,z5])],[(0,[z1,z2,z3,z4,z990,z6]),(0,[z11,z78,z2,z3,z4,z12]),(0,[z1,z2,z3,z991,z5,z6])],[(0,[z14,z2,z15,z4,z5,z6]),(0,[z1,z265,z3,z5,z150,z6]),(0,[z992,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z284]),(0,[z1,z504,z2,z99,z5,z6])],[(0,[z24,z1,z2,z3,z4,z993]),(0,[z994,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z870,z4,z5,z6]),(0,[z1,z2,z3,z995,z5,z6]),(0,[z2,z3,z4,z5,z996,z6]),(0,[z1,z2,z3,z4,z204,z90])],[(0,[z1,z116,z2,z332,z3,z5]),(0,[z1,z2,z3,z4,z997,z6]),(0,[z998,z1,z2,z3,z4,z5])],[(0,[z24,z1,z116,z2,z3,z5]),(0,[z417,z1,z269,z2,z3,z5]),(0,[z1,z781,z3,z4,z5,z6]),(0,[z537,z1,z2,z56,z4,z5]),(0,[z24,z486,z2,z3,z4,z5]),(0,[z1,z2,z100,z4,z5,z184]),(1,[z1,z793,z2,z3,z5])],[(0,[z1,z2,z3,z999,z4,z5])],[(0,[z162,z724,z3,z4,z5,z6]),(0,[z78,z139,z2,z140,z4,z5]),(0,[z112,z642,z2,z3,z4,z6]),(0,[z24,z2,z3,z4,z1000,z5]),(0,[z68,z1,z2,z3,z4,z281]),(0,[z1,z36,z2,z3,z4,z386]),(0,[z1,z1001,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1002]),(0,[z1,z57,z685,z3,z4,z6]),(0,[z112,z2,z3,z4,z181,z107]),(0,[z11,z2,z3,z4,z12,z434]),(0,[z24,z2,z3,z27,z4,z5])],[(0,[z179,z1,z2,z3,z286,z5]),(0,[z1003,z2,z3,z4,z5,z6]),(0,[z1,z1004,z2,z3,z4,z5])],[(0,[z1,z2,z3,z708,z5,z6]),(0,[z1,z3,z1005,z4,z5,z6]),(0,[z1,z793,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1006]),(0,[z1007,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1008]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1,z290,z2,z3,z4,z90]),(0,[z24,z176,z2,z3,z4,z5]),(0,[z78,z1,z265,z3,z5,z150]),(0,[z1,z2,z133,z3,z5,z6]),(0,[z1,z2,z193,z4,z5,z6]),(0,[z1,z1010,z3,z4,z5,z6])],[(0,[z24,z175,z2,z77,z3,z4]),(0,[z178,z2,z3,z136,z5,z309]),(0,[z1,z2,z3,z4,z5,z1011])],[(0,[z2,z3,z4,z12,z1000,z5]),(0,[z1,z2,z751,z3,z5,z6]),(0,[z48,z1,z2,z4,z201,z6]),(0,[z1,z2,z782,z35,z4,z6])],[(0,[z1,z2,z3,z1012,z5,z6]),(0,[z2,z3,z4,z5,z821,z6]),(0,[z78,z2,z3,z4,z5,z821]),(0,[z1,z2,z122,z751,z5,z6]),(0,[z1013,z2,z3,z4,z5,z6]),(0,[z1,z2,z115,z193,z205,z6])],[(0,[z1,z2,z3,z4,z5,z1014]),(0,[z1,z1015,z3,z4,z5,z6]),(0,[z89,z2,z3,z4,z5,z6]),(0,[z24,z261,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z63,z821]),(0,[z1016,z2,z3,z4,z5,z6])],[(0,[z178,z2,z3,z707,z5,z6]),(0,[z78,z112,z2,z3,z4,z107]),(0,[z24,z89,z2,z3,z4,z5]),(0,[z68,z24,z2,z3,z4,z12]),(0,[z78,z364,z2,z3,z4,z5]),(0,[z213,z1,z2,z3,z4,z555]),(0,[z1,z2,z3,z1017,z4,z5]),(0,[z1,z2,z1018,z4,z5,z6]),(0,[z1019,z1,z2,z3,z4,z5]),(0,[z1,z2,z35,z193,z4,z6]),(0,[z1,z2,z744,z4,z5,z6]),(0,[z1,z2,z193,z4,z5,z128])],[(0,[z1,z2,z3,z4,z5,z1020]),(0,[z1,z2,z1021,z4,z5,z6]),(0,[z24,z1,z2,z257,z3,z5]),(0,[z1,z2,z3,z4,z1022,z6]),(0,[z1,z1023,z3,z4,z5,z6]),(0,[z68,z1,z36,z2,z3,z4])]],
   [[(0,[z1,z2,z1024,z3,z4,z5]),(0,[z1,z1025,z2,z3,z4,z6]),(0,[z1,z2,z3,z220,z4,z813]),(0,[z1,z2,z1026,z3,z5,z6]),(0,[z112,z2,z3,z4,z281,z6]),(0,[z1,z36,z2,z3,z647,z4])],[(0,[z1,z2,z3,z4,z993,z6]),(0,[z24,z228,z2,z3,z4,z5]),(0,[z68,z1,z2,z3,z4,z538]),(0,[z1,z2,z3,z4,z1027,z6])],[(0,[z1,z2,z3,z1028,z5,z6]),(0,[z1,z2,z3,z4,z5,z1029]),(0,[z1,z2,z3,z1030,z4,z5]),(0,[z1,z2,z3,z4,z5,z1031])],[(0,[z139,z2,z252,z140,z4,z5]),(0,[z1032,z1,z2,z3,z4,z5])],[(0,[z119,z1,z403,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1033])],[(0,[z1,z1034,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z919,z6]),(0,[z1035,z1,z2,z4,z5,z6]),(0,[z78,z1,z1036,z2,z3,z4]),(0,[z166,z1,z2,z3,z232,z5]),(0,[z1,z2,z3,z277,z5,z6])],[(0,[z1,z2,z3,z4,z1000,z5]),(0,[z1,z2,z782,z3,z4,z6])],[(0,[z138,z24,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z1037,z4,z5]),(0,[z139,z2,z565,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1038])],[(0,[z1,z2,z3,z1039,z5,z6]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z417,z1,z116,z2,z3,z5]),(0,[z1,z1041,z2,z3,z5,z6]),(0,[z1,z2,z1042,z4,z5,z6]),(0,[z112,z2,z3,z4,z181,z5])],[(0,[z76,z1,z175,z2,z4,z6]),(0,[z1,z2,z1043,z4,z5,z6]),(0,[z78,z207,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1044,z6])],[(0,[z119,z1,z3,z753,z4,z5]),(0,[z1,z132,z2,z3,z4,z6])],[],[(0,[z24,z2,z77,z3,z4,z5]),(0,[z1,z2,z1045,z4,z5,z6]),(0,[z24,z2,z3,z554,z4,z5]),(0,[z1,z2,z3,z1046,z5,z6])],[(0,[z1,z269,z2,z73,z5,z6]),(0,[z1,z223,z2,z73,z4,z6]),(0,[z908,z2,z3,z87,z4,z5])],[(0,[z222,z76,z77,z4,z5,z6]),(0,[z24,z2,z3,z4,z555,z5]),(0,[z1047,z2,z3,z4,z5,z6]),(0,[z1048,z2,z3,z4,z5,z6])]],
   [[(0,[z24,z112,z2,z3,z4,z281]),(0,[z559,z24,z2,z3,z4,z5]),(0,[z1,z2,z1049,z3,z4,z5]),(0,[z1,z2,z3,z1050,z4,z5]),(0,[z1,z2,z608,z3,z4,z5]),(0,[z1,z25,z793,z2,z3,z5])],[(0,[z1051,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z561,z4,z6])],[(0,[z162,z185,z3,z220,z4,z5]),(0,[z1,z2,z3,z1052,z4,z6]),(0,[z1,z1053,z2,z3,z5,z6]),(0,[z1,z808,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1054,z6]),(0,[z1055,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1056,z5,z6]),(0,[z78,z24,z2,z3,z4,z281]),(0,[z1,z2,z1057,z3,z5,z6]),(0,[z1,z26,z2,z3,z4,z284])],[(0,[z1,z175,z2,z3,z4,z6]),(0,[z78,z1,z223,z2,z3,z4]),(0,[z1,z1058,z3,z4,z5,z6]),(0,[z1,z829,z3,z4,z5,z6])],[(0,[z2,z3,z720,z4,z5,z6]),(0,[z1,z199,z3,z753,z4,z5])],[(0,[z114,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z128])],[(0,[z98,z1,z38,z4,z5,z6])]],
   [[(0,[z78,z1,z2,z3,z4,z5]),(0,[z1,z2,z1059,z4,z5,z6]),(0,[z11,z2,z3,z4,z711,z6]),(0,[z24,z2,z3,z4,z281,z117])],[(0,[z76,z1,z2,z4,z5,z6]),(0,[z141,z2,z3,z10,z5,z6]),(0,[z24,z2,z3,z174,z4,z5])],[(0,[z1,z1060,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1061,z5]),(0,[z106,z112,z2,z3,z4,z107]),(0,[z24,z2,z3,z4,z5,z434]),(0,[z1,z45,z46,z40,z5,z6]),(0,[z1062,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z495,z5,z363]),(0,[z1,z804,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z910,z6]),(0,[z24,z1,z18,z169,z4,z5]),(0,[z114,z1,z2,z4,z5,z128])],[(0,[z1,z269,z2,z332,z3,z5]),(0,[z1063,z1,z2,z3,z4,z5]),(0,[z1,z1064,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1065,z5]),(0,[z68,z1,z290,z2,z3,z4]),(0,[z84,z1,z45,z46,z5,z6])],[(0,[z1,z2,z1066,z3,z4,z5]),(0,[z1,z2,z3,z561,z205,z6])],[(0,[z24,z2,z924,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1067]),(0,[z24,z2,z685,z3,z4,z5]),(0,[z24,z1,z921,z3,z4,z5]),(0,[z24,z570,z2,z3,z4,z5]),(0,[z1,z2,z1068,z4,z5,z6]),(0,[z1,z19,z2,z3,z4,z6]),(0,[z166,z1,z793,z2,z3,z5])],[(0,[z1,z3,z1069,z4,z5,z6]),(0,[z24,z477,z2,z3,z4,z5]),(0,[z1,z2,z3,z1070,z4,z5]),(0,[z1071,z1,z2,z3,z4,z5]),(0,[z1,z79,z2,z3,z495,z6]),(1,[z1,z2,z782,z4,z6]),(0,[z114,z1,z2,z22,z4,z5])]],
   [[(0,[z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z751,z125,z5,z6]),(0,[z1,z79,z2,z767,z3,z6])],[(0,[z1,z2,z1072,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1073]),(0,[z78,z1,z2,z40,z4,z5]),(0,[z1,z2,z1074,z3,z4,z5]),(0,[z1,z3,z1075,z4,z5,z6])],[(0,[z78,z1,z2,z3,z4,z58]),(0,[z89,z26,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1076,z6]),(0,[z1,z2,z3,z1077,z4,z5]),(0,[z1,z2,z3,z4,z895,z6]),(0,[z1,z2,z1078,z4,z5,z6]),(1,[z1,z2,z744,z4,z5])],[(0,[z1,z2,z842,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1079]),(0,[z1,z2,z3,z4,z5,z1080]),(0,[z178,z176,z2,z3,z5,z6]),(0,[z24,z1,z2,z3,z495,z5]),(0,[z1,z2,z133,z35,z59,z6])],[(0,[z76,z24,z1,z2,z4,z5]),(0,[z185,z724,z3,z4,z5,z6]),(0,[z1,z26,z466,z3,z4,z6]),(0,[z612,z1,z2,z3,z4,z281]),(0,[z24,z1,z2,z3,z561,z4]),(0,[z119,z207,z3,z120,z4,z5]),(1,[z1,z2,z751,z5,z6])],[(0,[z24,z162,z254,z3,z4,z5]),(0,[z2,z3,z4,z711,z5,z6]),(0,[z1,z79,z264,z2,z3,z6])],[(0,[z223,z2,z3,z4,z63,z6]),(0,[z24,z162,z2,z3,z4,z281]),(0,[z89,z2,z3,z4,z5,z184])]],
   [[(0,[z1,z2,z3,z1081,z5,z6]),(0,[z1,z2,z744,z4,z5,z184])],[(0,[z1,z223,z2,z332,z3,z4]),(0,[z24,z1,z79,z264,z2,z3]),(0,[z1,z2,z22,z193,z4,z5])],[(0,[z1,z879,z3,z4,z5,z6])],[(0,[z78,z1,z269,z2,z3,z5]),(0,[z1,z1082,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1083]),(0,[z1084,z1,z2,z3,z4,z5]),(0,[z1,z2,z122,z397,z5,z6]),(0,[z1,z2,z3,z4,z798,z6]),(0,[z68,z1,z804,z2,z3,z4])],[(0,[z141,z491,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1085]),(0,[z1,z2,z3,z4,z5,z434]),(0,[z1,z2,z3,z4,z5,z1086])],[(0,[z24,z1,z1015,z3,z4,z5]),(0,[z1,z2,z1087,z3,z4,z5]),(0,[z1088,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z750,z6]),(0,[z1,z2,z3,z4,z5,z363])],[(0,[z2,z724,z3,z4,z5,z6]),(0,[z1,z2,z3,z1089,z5,z6]),(0,[z2,z3,z4,z12,z711,z6]),(0,[z1,z2,z782,z4,z5,z6])],[(0,[z14,z23,z2,z15,z4,z5]),(0,[z1,z1090,z2,z3,z4,z5]),(0,[z1,z793,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z924,z3,z4,z5]),(0,[z1,z2,z3,z4,z1091,z6]),(0,[z1,z3,z1092,z4,z5,z6]),(0,[z24,z2,z3,z4,z5,z85]),(0,[z1,z2,z3,z115,z205,z6])],[(0,[z76,z1,z269,z2,z5,z6]),(0,[z1,z2,z1093,z3,z4,z6]),(0,[z1,z2,z426,z4,z5,z184]),(0,[z1,z804,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z1094]),(0,[z1,z2,z3,z4,z951,z6]),(0,[z24,z1,z19,z2,z3,z4])],[(0,[z1,z116,z2,z3,z5,z6]),(0,[z139,z2,z720,z4,z5,z6]),(0,[z24,z2,z3,z4,z5,z117]),(0,[z1,z2,z100,z56,z4,z5]),(0,[z24,z2,z3,z4,z5,z61]),(0,[z1,z2,z1095,z3,z5,z6]),(0,[z1096,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1097,z6]),(0,[z119,z1,z3,z120,z4,z5]),(0,[z1098,z2,z3,z4,z5,z6]),(0,[z1,z2,z1099,z3,z4,z5])],[(0,[z1,z1100,z2,z3,z4,z6]),(0,[z106,z1,z2,z3,z4,z5]),(0,[z428,z1,z2,z99,z5,z6])],[(0,[z24,z223,z2,z3,z4,z5]),(0,[z417,z76,z1,z2,z4,z5]),(1,[z2,z3,z4,z5,z821]),(0,[z1101,z1,z2,z3,z4,z5]),(0,[z114,z1,z2,z115,z205,z6]),(0,[z1,z2,z1102,z4,z5,z6]),(0,[z1,z2,z3,z115,z205,z128])],[(0,[z1,z1103,z3,z4,z5,z6]),(0,[z78,z1,z79,z264,z2,z3]),(0,[z1,z2,z3,z4,z5,z1104]),(0,[z1,z2,z1105,z4,z5,z6])],[(0,[z1,z2,z1106,z4,z5,z6]),(0,[z24,z162,z64,z3,z4,z5]),(0,[z1,z1036,z2,z3,z4,z6]),(0,[z1,z131,z2,z3,z4,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 538) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 538).take 529) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1067).take 102) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1169)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [538, 529, 102] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 124).take 129).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 253).take 3).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [124, 129, 3] = true :=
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

end PEqualNP.Outside.L_meta_92079

theorem PEqualNP.Outside.L_meta_92079 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4007706624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4007706624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92079.solve