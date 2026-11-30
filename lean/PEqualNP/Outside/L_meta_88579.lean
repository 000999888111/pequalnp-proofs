import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88579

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
  Nat.testBit (3937069224 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00024c366c35af0d#64 ++ 0x0000930d9b0d6bc3#64 ++ 0xf71ffc7ffc7fff1f#64 ++ 0xbdc7ff1fff1fffc7#64 : BitVec 256),
   (0x0569218b158c5574#64 ++ 0x815a4862c563155d#64 ++ 0x5fe9238f1f8c7ffd#64 ++ 0xd7fa48e3c7e31fff#64 : BitVec 256),
   (0x22b1c2d1a2f062b8#64 ++ 0x48ac70b468bc18ae#64 ++ 0x8ff1c3f1e3f063fe#64 ++ 0xe3fc70fc78fc18ff#64 : BitVec 256),
   (0x8bde037e035e83c0#64 ++ 0x22f780df80d7a0f0#64 ++ 0xeffe03fe03ff83e0#64 ++ 0xfbff80ff80ffe0f8#64 : BitVec 256),
   (0x64fdf40003eb7800#64 ++ 0x193f7d0000fade00#64 ++ 0xf5fffc0003fffc00#64 ++ 0xfd7fff0000ffff00#64 : BitVec 256),
   (0x18ffbbedd8000000#64 ++ 0x063feefb76000000#64 ++ 0x06fffffffc000003#64 ++ 0x01bfffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z1 : W := mkw 0x0569218911885070 0x815a48624462141c 0x08e00380038000e0 0x423800e000e00038

def z2 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z3 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x06fffffffc000003 0x01bfffffff000000

def z4 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z5 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z6 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z7 : W := mkw 0x0002082448000000 0x0000820912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z8 : W := mkw 0x6400440003eb7800 0x1900110000fade00 0xf100000003fffc00 0xfc40000000ffff00

def z9 : W := mkw 0x2021cc81eca16c3d 0x480873207b285b0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z10 : W := mkw 0x22b3cef7eef5efbd 0x48acf3bdfbbd7bef 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x0002003600148300 0x0000800d800520c0 0xe71e007e007f8300 0xb9c7801f801fe0c0

def z12 : W := mkw 0x0290025002500280 0x00a40094009400a0 0x8ff003f003f003e0 0xe3fc00fc00fc00f8

def z13 : W := mkw 0x1dffbbefdd8c5574 0x877feefbf763155d 0x5fffffffff8c7fff 0xd7ffffffffe31fff

def z14 : W := mkw 0x3afffbfdfaf062b8 0x4ebffeff7ebc18ae 0x8ffffffffff063ff 0xe3fffffffffc18ff

def z15 : W := mkw 0x6421f48114a17c34 0x99087d2045285f0d 0x1001fc011c007c1d 0x04007f0047001f07

def z16 : W := mkw 0x0000000204040504 0x0000000081010141 0x5709200f1c0c7f1d 0x95c24803c7031fc7

def z17 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z18 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf1000000007fff1c 0xbc400000001fffc7

def z19 : W := mkw 0x0569659b35bdff7d 0x815a5966cd6f7fdf 0xffe9238f1ffffffd 0xfffa48e3c7ffffff

def z20 : W := mkw 0x00004c006c212c0d 0x000013001b084b03 0x1001fc01fc007c1f 0x04007f007f001f07

def z21 : W := mkw 0x8bde4f7e6f7fafcd 0x22f793df9bdfebf3 0xffffffffffffffff 0xffffffffffffffff

def z22 : W := mkw 0x08de0b6c48000000 0x023782db12000000 0x06fffffffc000003 0x01bfffffff000000

def z23 : W := mkw 0x0290025002500280 0x00a40094009400a0 0x8010007000700000 0x2004001c001c0000

def z24 : W := mkw 0x6421f481a0a17838 0x59087d2068285e0e 0x1001fc01e0007c1e 0x04007f0078001f07

def z25 : W := mkw 0x0469200001885000 0x011a480000621400 0x55e92000038c7c00 0xd57a480000e31f00

def z26 : W := mkw 0x65fdf58b17ef7d74 0x997f7d62c5fbdf5d 0xffffff8f1ffffffd 0xffffffe3c7ffffff

def z27 : W := mkw 0x6500440207ef7d74 0x9940110081fbdf5d 0xf900000003fffffc 0xfe40000000ffffff

def z28 : W := mkw 0x056b6dbf7dbdff7d 0x815adb6fdf6f7fdf 0xffffffffffffffff 0xffffffffffffffff

def z29 : W := mkw 0x8a96027402528280 0x22a5809d0094a0a0 0xa016007000738000 0x2805801c001ce000

def z30 : W := mkw 0x9bffffffff7fafcd 0x26ffffffffdfebf3 0xffffffffffffffff 0xffffffffffffffff

def z31 : W := mkw 0x64fdb00003ca5000 0x193f6c0000f29400 0x00e0000003800000 0x4038000000e00000

def z32 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0200007ffc00031f 0x0080001fff0000c7

def z33 : W := mkw 0x64fffc366fffff0d 0x193fff0d9bffffc3 0xf7fffc7fffffff1f 0xfdffff1fffffffc7

def z34 : W := mkw 0x0421208114805434 0x810848204520150d 0x100120011c007c1d 0x0400480047001f07

def z35 : W := mkw 0x8bdc0348034a00c0 0x22f700d200d28030 0x08e00380038000e0 0x423800e000e00038

def z36 : W := mkw 0x0148010a010c0140 0x0052004280430050 0x4fe8038e038c03e0 0xd3fa00e380e300f8

def z37 : W := mkw 0x8fff23ff17ded7f4 0xa3ffc8ffc5f7b5fd 0xffff23ff1ffffffd 0xffffc8ffc7ffffff

def z38 : W := mkw 0x4400340000011800 0x11000d0000004600 0x10003c0000001c00 0x04000f0000000700

def z39 : W := mkw 0x00020c364c158f05 0x0000830d930563c1 0xf71e3c7e1c7f9f01 0xbdc78f1f871fe7c0

def z40 : W := mkw 0x0000000000000000 0x0000000000000000 0x041ffc0000000000 0x0107ff0000000000

def z41 : W := mkw 0x18969a64c8000000 0x0625a69932000000 0x0016dc70e0000002 0x0005b71c38000000

def z42 : W := mkw 0x00b182c180000000 0x002c60b060000000 0x06f1c3f1e0000002 0x01bc70fc78000000

def z43 : W := mkw 0x1021b08190000000 0x04086c2064000000 0x0000000000000000 0x0000000000000000

def z44 : W := mkw 0x18ffbfefdc058d05 0x063feffbf7016341 0x76fffffffc0f9c03 0x1dbfffffff03e700

def z45 : W := mkw 0x0100018b14040574 0x80400062c501015d 0x0a00038f1c0003fd 0x028000e3c70000ff

def z46 : W := mkw 0x0469640001a97800 0x011a5900006a5e00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z47 : W := mkw 0x18fffffffc35af0d 0x063fffffff0d6bc3 0xf7fffffffc7fff1f 0xbdffffffff1fffc7

def z48 : W := mkw 0x00020c264c058d05 0x0000830993016341 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z49 : W := mkw 0x22b182c182c040b0 0x48ac60b060b0102c 0x08e00380038000e0 0x423800e000e00038

def z50 : W := mkw 0x8bde0b7e6f5e87cd 0x22f782df9bd7a1f3 0xeffe03ffffff83ff 0xfbff80ffffffe0ff

def z51 : W := mkw 0x0421200000805000 0x0108480000201400 0x1001200000007c00 0x0400480000001f00

def z52 : W := mkw 0x7421fc81d8a17800 0x1d087f2076285e00 0x1001fc01fc007c03 0x04007f007f001f00

def z53 : W := mkw 0x9bde0bffdb5e83c0 0x26f782fff6d7a0f0 0xeffe03ffffff83e3 0xfbff80ffffffe0f8

def z54 : W := mkw 0x1021b881d8000000 0x04086e2076000000 0x0001fc01fc000003 0x00007f007f000000

def z55 : W := mkw 0x83000012035e83c0 0x20c0000480d7a0f0 0xe900000003ff83e0 0xfa40000000ffe0f8

def z56 : W := mkw 0x44dc3400034b1800 0x11370d0000d2c600 0xf5fe3c0003ff9c00 0xfd7f8f0000ffe700

def z57 : W := mkw 0x184e392c58000000 0x06138e4b16000000 0x000e3c0e1c000001 0x00038f0387000000

def z58 : W := mkw 0x22b1c01022f062b8 0x48ac700408bc18ae 0x8df1c00003f063fc 0xe37c700000fc18ff

def z59 : W := mkw 0x00dc0000034a0000 0x0037000000d28000 0xe5fe000003ff8000 0xf97f800000ffe000

def z60 : W := mkw 0x2021c081a0a06038 0x480870206828180e 0x0001c001e000601e 0x0000700078001807

def z61 : W := mkw 0x6423fc366cb5ff0d 0x1908ff0d9b2d7fc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z62 : W := mkw 0x0002083468108209 0x0000820d1a042082 0x00000070e0000002 0x0000001c38000000

def z63 : W := mkw 0x8b000348000000c0 0x22c000d200000030 0x08000380000000e0 0x020000e000000038

def z64 : W := mkw 0x04fd200003ca5000 0x013f480000f29400 0xf5ff200003fffc00 0xfd7fc80000ffff00

def z65 : W := mkw 0x20b1c00002e06000 0x082c700000b81800 0x85f1c00003f06000 0xe17c700000fc1800

def z66 : W := mkw 0x444c3400010b1800 0x11130d000042c600 0x700e3c00000f9c00 0x1c038f000003e700

def z67 : W := mkw 0x1823bbedd8000000 0x0608eefb76000000 0x0201fffffc000003 0x00807fffff000000

def z68 : W := mkw 0x000244360035ab00 0x0000910d800d6ac0 0xf71ffc7e007fff00 0xbdc7ff1f801fffc0

def z69 : W := mkw 0x8f6b23ff159cd7f4 0xa3dac8ffc56735fd 0x5fe923ff1f8c7ffd 0xd7fa48ffc7e31fff

def z70 : W := mkw 0x8bde037c035a82c0 0x22f780df00d6a0b0 0xa8f603f003f380e0 0x6a3d80fc00fce038

def z71 : W := mkw 0x020002d1a01002b8 0x408000b4680400ae 0x0a0003f1e00003fe 0x028000fc780000ff

def z72 : W := mkw 0x2221409122f062b8 0x4888502448bc18ae 0x8fe1038103f063fc 0xe3f840e040fc18ff

def z73 : W := mkw 0x0000000000000000 0x0000000000000000 0x55092000000c7c00 0x9542480000031f00

def z74 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z75 : W := mkw 0x38fffbeddae06000 0x0e3ffefb76b81800 0x87fffffffff06003 0xe1fffffffffc1800

def z76 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0x0ae003fe038003e0 0x42b800ff80e000f8

def z77 : W := mkw 0x83dc0012035e83c0 0x20f7000480d7a0f0 0xedfe000003ff83e0 0xfb7f800000ffe0f8

def z78 : W := mkw 0x8bde036c034a00c0 0x22f780db00d28030 0x0efe03fe038000e0 0x43bf80ff80e00038

def z79 : W := mkw 0x2292ce74ea71aa89 0x48a4b39d3a9c6aa2 0xa016dc70e0738002 0x2805b71c381ce000

def z80 : W := mkw 0x22b182d1a2d042b8 0x48ac60b468b410ae 0x0ae003f1e38003fe 0x42b800fc78e000ff

def z81 : W := mkw 0x7cffffedd8a17800 0x1f3ffffb76285e00 0x16fffffffc007c03 0x05bfffffff001f00

def z82 : W := mkw 0x22b1c6d1a2f16ab8 0x48ac71b468bc5aae 0xfffffff1e3fffffe 0xfffffffc78ffffff

def z83 : W := mkw 0x66fdf6d1a3fb7ab8 0x59bf7db468fedeae 0xfffffff1e3fffffe 0xfffffffc78ffffff

def z84 : W := mkw 0x7cffffeddbeb7800 0x1f3ffffb76fade00 0xf7fffffffffffc03 0xfdffffffffffff00

def z85 : W := mkw 0x076923dbb59c57fc 0xc1da48f6ed6715ff 0x5fe923ffff8c7fff 0xd7fa48ffffe31fff

def z86 : W := mkw 0x66fdf650a3fb7a88 0x59bf7d9428fedea2 0xf5fffc70e3fffc02 0xfd7fff1c38ffff00

def z87 : W := mkw 0x05210083058c5574 0x81484020c163155d 0x5fe10381038c7ffc 0xd7f840e040e31fff

def z88 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x02e003fffc000003 0x00b800ffff000000

def z89 : W := mkw 0x27f9e3dbb7fc77fc 0xc9fe78f6edff1dff 0xdff9e3fffffc7fff 0xf7fe78ffffff1fff

def z90 : W := mkw 0x18fdb3c990000000 0x063f6cf264000000 0x04ffff8000000000 0x013fffe000000000

def z91 : W := mkw 0x18b7bae5d8000000 0x062deeb976000000 0x0017fc71fc000003 0x0005ff1c7f000000

def z92 : W := mkw 0x894e012e010e8140 0x2253804b8043a050 0x600e000e000f8000 0x180380038003e000

def z93 : W := mkw 0xabb3c3ffa2f4e3f8 0x6aecf0ffe8bd38fe 0x8ff1c3ffe3f063fe 0xe3fc70fff8fc18ff

def z94 : W := mkw 0x18fdb3c990000000 0x063f6cf264000000 0x06e9238f1c000001 0x01ba48e3c7000000

def z95 : W := mkw 0x0021008100804030 0x000840204020100c 0x0fe10381038063fc 0xc3f840e040e018ff

def z96 : W := mkw 0x1dfdb3cb958c5574 0x877f6cf2e563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z97 : W := mkw 0x0469218914805434 0x811a48624520150d 0x16e9238f1c007c1d 0x05ba48e3c7001f07

def z98 : W := mkw 0x02024ef7ec35afbd 0x408093bdfb0d6bef 0xff1ffffffc7fffff 0xbfc7ffffff1fffff

def z99 : W := mkw 0x8bde4f7e6b7fabc9 0x22f793df9adfeaf2 0xeffedffee3ff83e2 0xfbffb7ffb8ffe0f8

def z100 : W := mkw 0x0100018910000070 0x804000624400001c 0x08000380000000e0 0x020000e000000038

def z101 : W := mkw 0x00fdb00000000000 0x003f6c0000000000 0x04fffc0000000000 0x013fff0000000000

def z102 : W := mkw 0x8a964e746a73aa89 0x22a5939d1a9ceaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z103 : W := mkw 0x18020bedd8000000 0x060082fb76000000 0x061ffffffc000003 0x0187ffffff000000

def z104 : W := mkw 0x00b182c180804030 0x002c60b06020100c 0x0ff1c3f1e38063fe 0xc3fc70fc78e018ff

def z105 : W := mkw 0x0400000001885000 0x0100000000621400 0x51000000038c7c00 0xd440000000e31f00

def z106 : W := mkw 0x9bde9b7ecb5e83c0 0x26f7a6dfb2d7a0f0 0xeffedffee3ff83e2 0xfbffb7ffb8ffe0f8

def z107 : W := mkw 0x0000440000212800 0x0000110000084a00 0xa016dc0000738000 0x2805b700001ce000

def z108 : W := mkw 0x2200401022702288 0x48801004089c08a2 0x8000000000700000 0x20000000001c0000

def z109 : W := mkw 0x6094d40002632800 0x182535000098ca00 0xa016dc0000738000 0x2805b700001ce000

def z110 : W := mkw 0x64fffc244beb7800 0x193fff0912fade00 0xf7fffc7ffffffc03 0xfdffff1fffffff00

def z111 : W := mkw 0x66b1f6d1a2f17ab8 0x59ac7db468bc5eae 0x9ff1fff1e3f07ffe 0xe7fc7ffc78fc1fff

def z112 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xa216dc7ffc73831f 0x2885b71fff1ce0c7

def z113 : W := mkw 0x0021008100804030 0x000840204020100c 0x08e00380038000e0 0x423800e000e00038

def z114 : W := mkw 0x2200401022f062b8 0x4880100408bc18ae 0x8900000003f063fc 0xe240000000fc18ff

def z115 : W := mkw 0x00b38ae5c8000000 0x002ce2b972000000 0x06fffffffc000003 0x01bfffffff000000

def z116 : W := mkw 0x1802092c58000000 0x0600824b16000000 0x0000000e1c000001 0x0000000387000000

def z117 : W := mkw 0x18ffbbeddb4a0000 0x063feefb76d28000 0xe7ffffffffff8003 0xf9ffffffffffe000

def z118 : W := mkw 0x000008006c00040d 0x000002001b000103 0x00000001fc00001f 0x000000007f000007

def z119 : W := mkw 0x0548210a150c1544 0x8152084285430551 0x5008200e1c0c1c01 0x1402080387030700

def z120 : W := mkw 0x0000440204252d04 0x0000110081094b41 0xf71ffc0f1c7fff1d 0xbdc7ff03c71fffc7

def z121 : W := mkw 0x022102d1a09042b8 0x408840b4682410ae 0x0fe103f1e38063fe 0xc3f840fc78e018ff

def z122 : W := mkw 0x64fdf40207ef7d04 0x193f7d0081fbdf41 0xf7fffc0f1fffff1d 0xfdffff03c7ffffc7

def z123 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf1000000007ffc00 0xbc400000001fff00

def z124 : W := mkw 0x9bffbbffdb5e83c0 0x26ffeefff6d7a0f0 0xefffffffffff83e3 0xfbffffffffffe0f8

def z125 : W := mkw 0x444e3c264d0f9d05 0x11138f099343e741 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z126 : W := mkw 0x0094900000000000 0x0025240000000000 0x0016dc0000000000 0x0005b70000000000

def z127 : W := mkw 0x65fdb18b17ce5574 0x997f6c62c5f3955d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z128 : W := mkw 0x8bff83ff835e83c0 0x22ffe0ffe0d7a0f0 0xefffc3ffe3ff83e2 0xfbfff0fff8ffe0f8

def z129 : W := mkw 0x18020bedd8000000 0x060082fb76000000 0x020003fffc000003 0x008000ffff000000

def z130 : W := mkw 0x04216c817ca17c3d 0x81085b205f285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z131 : W := mkw 0x18969a64c8000000 0x0625a69932000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z132 : W := mkw 0x20b1c01022f06208 0x082c700408bc1882 0x87f1c071e3f0631e 0xe1fc701c78fc18c7

def z133 : W := mkw 0x8b020b7e6c1487cd 0x22c082df9b0521f3 0x0a0003fffc0003ff 0x028000ffff0000ff

def z134 : W := mkw 0x2290c2d1a27022b8 0x48a430b4689c08ae 0x8a10c3f1e07003fe 0x228430fc781c00ff

def z135 : W := mkw 0xebded77e037fabc0 0x3af7b5df80dfeaf0 0xeffedffe03ff83e0 0xfbffb7ff80ffe0f8

def z136 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf300007ffc7fff1f 0xbcc0001fff1fffc7

def z137 : W := mkw 0xabffc3ffa3fee3f8 0x6afff0ffe8ffb8fe 0xefffc3ffe3ffe3fe 0xfbfff0fff8fff8ff

def z138 : W := mkw 0x99ffbbefd90e8140 0x267feefbf643a050 0x66fffffffc0f8003 0x19bfffffff03e000

def z139 : W := mkw 0x08de036c00000000 0x023780db00000000 0x06fe03fe00000000 0x01bf80ff80000000

def z140 : W := mkw 0x6421f40000a17800 0x19087d0000285e00 0x1001fc0000007c00 0x04007f0000001f00

def z141 : W := mkw 0x83004412277fafcd 0x20c0110489dfebf3 0xf900000003fffffc 0xfe40000000ffffff

def z142 : W := mkw 0x02dc0250035a0280 0x00b7009400d680a0 0xeffe03f003ff83e0 0xfbff80fc00ffe0f8

def z143 : W := mkw 0xabfd83c983ca40f0 0x6aff60f260f2903c 0x08e00380038000e0 0x423800e000e00038

def z144 : W := mkw 0x00024c346831aa09 0x0000930d1a0c6a82 0xa016dc70e0738002 0x2805b71c381ce000

def z145 : W := mkw 0x0290024002400080 0x00a4009000900020 0x08e00380038000e0 0x423800e000e00038

def z146 : W := mkw 0x00fdb2c180000000 0x003f6cb060000000 0x06fffff1e0000002 0x01bffffc78000000

def z147 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf1e0000003fffc00 0xfc78000000ffff00

def z148 : W := mkw 0x22b1c2c182e060b0 0x48ac70b060b8182c 0x8df1c38003f060e0 0xe37c70e000fc1838

def z149 : W := mkw 0x7cffbbeddbca5000 0x1f3feefb76f29400 0x06ffffffff800003 0x41bfffffffe00000

def z150 : W := mkw 0x6000440002632800 0x180011000098ca00 0xa000000000738000 0x28000000001ce000

def z151 : W := mkw 0x01024dbf7c35af7d 0x8040936fdf0d6bdf 0xff1ffffffc7fffff 0xbfc7ffffff1fffff

def z152 : W := mkw 0x2769619b37fc77fc 0xc9da5866cdff1dff 0xdfe9238f1ffc7ffd 0xf7fa48e3c7ff1fff

def z153 : W := mkw 0x0148010801080040 0x0052004200420010 0x08e00380038000e0 0x423800e000e00038

def z154 : W := mkw 0x05000002058c5574 0x814000008163155d 0x59000000038c7ffc 0xd640000000e31fff

def z155 : W := mkw 0x8bde0f7e4f5f8fc5 0x22f783df93d7e3f1 0xfffe3ffe1fff9fe1 0xffff8fff87ffe7f8

def z156 : W := mkw 0x1dffbbefdd0c1544 0x877feefbf7430551 0x56fffffffc0c1c03 0x15bfffffff030700

def z157 : W := mkw 0x0469208115885434 0x811a48204562150d 0x55e920011f8c7c1d 0xd57a480047e31f07

def z158 : W := mkw 0x18020bfffc14870d 0x060082ffff0521c3 0x020003fffc00031f 0x008000ffff0000c7

def z159 : W := mkw 0x1421b881dc805434 0x85086e207720150d 0x1001fc01fc007c1f 0x04007f007f001f07

def z160 : W := mkw 0x010209bf7c14877d 0x8040826fdf0521df 0x0a0003fffc0003ff 0x028000ffff0000ff

def z161 : W := mkw 0x2290c250a2702288 0x48a43094289c08a2 0x8010c070e0700002 0x2004301c381c0000

def z162 : W := mkw 0x0000080048000000 0x0000020012000000 0x0001fc01fc000003 0x00007f007f000000

def z163 : W := mkw 0x9bde3b7e5b5e83c0 0x26f78edf96d7a0f0 0xeffe3ffe1fff83e1 0xfbff8fff87ffe0f8

def z164 : W := mkw 0x64fdf481a3eb7838 0x593f7d2068fade0e 0xf5fffc01e3fffc1e 0xfd7fff0078ffff07

def z165 : W := mkw 0x18fffffdf831aa09 0x063fffff7e0c6a82 0xa6fffffffc738003 0x29bfffffff1ce000

def z166 : W := mkw 0x22b3caf7eef4e7bd 0x48acf2bdfbbd39ef 0x8ff1c3fffff063ff 0xe3fc70fffffc18ff

def z167 : W := mkw 0x8b02037e001483c0 0x22c080df800520f0 0x0a0003fe000003e0 0x028000ff800000f8

def z168 : W := mkw 0x00234cb76cb5ef3d 0x0008d32ddb2d7bcf 0xffffffffffffffff 0xffffffffffffffff

def z169 : W := mkw 0x00024c346831aa09 0x0000930d1a0c6a82 0xf51ffc70e07ffc02 0xbd47ff1c381fff00

def z170 : W := mkw 0x6469f40001a97800 0x191a7d00006a5e00 0x55e9fc00038c7c00 0xd57a7f0000e31f00

def z171 : W := mkw 0x000248366c34a70d 0x0000920d9b0d29c3 0x8711c07ffc70631f 0xa1c4701fff1c18c7

def z172 : W := mkw 0x0100000204040574 0x804000008101015d 0x08000000000003fc 0x02000000000000ff

def z173 : W := mkw 0x60b5d40002e36800 0x182d750000b8da00 0xa5f7dc0003f3e000 0xe97df70000fcf800

def z174 : W := mkw 0x66fdf6c183eb78b0 0x59bf7db060fade2c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z175 : W := mkw 0x20b1c08102e06030 0x082c702040b8180c 0x8ff1c38103f063fc 0xe3fc70e040fc18ff

def z176 : W := mkw 0x2290c250a2702288 0x48a43094289c08a2 0x8ff0c3f0e3f003e2 0xe3fc30fc38fc00f8

def z177 : W := mkw 0x0169018b018c4170 0x005a4062c063105c 0x4fe9038f038c63fc 0xd3fa40e3c0e318ff

def z178 : W := mkw 0x014a013e011c8340 0x0052804f804720d0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z179 : W := mkw 0x00b182c180000000 0x002c60b060000000 0x00e0038000000000 0x003800e000000000

def z180 : W := mkw 0x8fde237e175e97c4 0xa3f788df85d7a5f1 0xfffe23fe1fff9fe1 0xffff88ff87ffe7f8

def z181 : W := mkw 0x60dcd400036b2800 0x1837350000daca00 0xe5fedc0003ff8000 0xf97fb70000ffe000

def z182 : W := mkw 0x8bde477e277fafcd 0x22f791df89dfebf3 0xfffe03fe03fffffc 0xffff80ff80ffffff

def z183 : W := mkw 0x0069218910000000 0x001a486244000000 0x06e9238f1c000001 0x01ba48e3c7000000

def z184 : W := mkw 0x05696d8b7dad7d7d 0x815a5b62df6b5f5f 0x5fe9ff8fff8c7fff 0xd7fa7fe3ffe31fff

def z185 : W := mkw 0x05f9a3cb958c5574 0x817e68f2e563155d 0x5ff9e3ffff8c7fff 0xd7fe78ffffe31fff

def z186 : W := mkw 0x7efffffdfbfb7ab8 0x5fbfffff7efedeae 0xffffffffffffffff 0xffffffffffffffff

def z187 : W := mkw 0x8bff23ff135e83c0 0x22ffc8ffc4d7a0f0 0xefff23ff1fff83e1 0xfbffc8ffc7ffe0f8

def z188 : W := mkw 0x18024ffffc35af0d 0x060093ffff0d6bc3 0xf71ffffffc7fff1f 0xbdc7ffffff1fffc7

def z189 : W := mkw 0x10b1bac1d8000000 0x042c6eb076000000 0x06f1fff1fc000003 0x01bc7ffc7f000000

def z190 : W := mkw 0x19ffbbefdc040574 0x867feefbf701015d 0x0efffffffc0003ff 0x03bfffffff0000ff

def z191 : W := mkw 0x0002082448000000 0x0000820912000000 0x0016dc70e0000002 0x0005b71c38000000

def z192 : W := mkw 0x0000001200148300 0x00000004800520c0 0xe1000000007f8300 0xb8400000001fe0c0

def z193 : W := mkw 0x0000401020302208 0x00001004080c0882 0x8711c071e070631e 0xa1c4701c781c18c7

def z194 : W := mkw 0x18ffffedd8212800 0x063ffffb76084a00 0xf7fffffffc7ffc03 0xbdffffffff1fff00

def z195 : W := mkw 0x0000000000000000 0x0000000000000000 0xe51e0000007f8000 0xb9478000001fe000

def z196 : W := mkw 0x0021000000804000 0x0008400000201000 0x05e1000003806000 0xc178400000e01800

def z197 : W := mkw 0x0100010a14040544 0x8040004285010151 0x0000000e1c000001 0x0000000387000000

def z198 : W := mkw 0x0548218b150c1574 0x81520862c543055d 0x5a08238f1c0c1ffd 0x168208e3c70307ff

def z199 : W := mkw 0x02924e766e75af8d 0x00a4939d9b9d6be3 0xffffffffffffffff 0xffffffffffffffff

def z200 : W := mkw 0x8bdc035a035e83c0 0x22f700d680d7a0f0 0xe9e0038003ff83e0 0xfa7800e000ffe0f8

def z201 : W := mkw 0x6400440003eb7800 0x1900110000fade00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z202 : W := mkw 0x64fdf48103eb7830 0x193f7d2040fade0c 0xffffff8103fffffc 0xffffffe040ffffff

def z203 : W := mkw 0x0500000001885070 0x814000000062141c 0x08000000038000e0 0x4200000000e00038

def z204 : W := mkw 0x27b1c2d3a7fc77fc 0xc9ec70b4e9ff1dff 0xdff1c3f1e3fc7ffe 0xf7fc70fc78ff1fff

def z205 : W := mkw 0x014a4d3e6d3daf4d 0x0052934f9b4f6bd3 0xffffffffffffffff 0xffffffffffffffff

def z206 : W := mkw 0x1569b98bdd8c5574 0x855a6e62f763155d 0x5fe9ff8fff8c7fff 0xd7fa7fe3ffe31fff

def z207 : W := mkw 0x24f9e00003e87000 0x093e780000fa1c00 0xd5f9e00003fc7c00 0xf57e780000ff1f00

def z208 : W := mkw 0x8b96037e025683c0 0x22e580df8095a0f0 0xaa1603fe007383e0 0x2a8580ff801ce0f8

def z209 : W := mkw 0x23b1c3dbb6f467fc 0xc8ec70f6edbd19ff 0x8ff1c3fffff063ff 0xe3fc70fffffc18ff

def z210 : W := mkw 0x0000440024212c0d 0x0000110009084b03 0x1000000000007c1c 0x0400000000001f07

def z211 : W := mkw 0x184e3d2e5c058d05 0x06138f4b97016341 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z212 : W := mkw 0x2090c00002602000 0x0824300000980800 0x8010c00000700000 0x20043000001c0000

def z213 : W := mkw 0x18969bedd8000000 0x0625a6fb76000000 0x0216dffffc000003 0x0085b7ffff000000

def z214 : W := mkw 0xabffc37e03fee3c0 0x2afff0df80ffb8f0 0xefffc3fe03ffe3e0 0xfbfff0ff80fff8f8

def z215 : W := mkw 0x0002002400000000 0x0000800900000000 0x061e007e00000000 0x0187801f80000000

def z216 : W := mkw 0x9bffbbeddb4a00c0 0x26ffeefb76d28030 0x0effffffff8000e3 0x43bfffffffe00038

def z217 : W := mkw 0x62b5d6d1a2f36ab8 0x58ad75b468bcdaae 0xaff7dff1e3f3e3fe 0xebfdf7fc78fcf8ff

def z218 : W := mkw 0x00b3cef7ec35af0d 0x002cf3bdfb0d6bc3 0xf7fffffffc7fff1f 0xbdffffffff1fffc7

def z219 : W := mkw 0x3afffffffef5efbd 0x4ebfffffffbd7bef 0xffffffffffffffff 0xffffffffffffffff

def z220 : W := mkw 0x20b1c2c1a0a06038 0x482c70b06828180e 0x06f1c3f1e000601e 0x01bc70fc78001807

def z221 : W := mkw 0x8b0203ffa01483f8 0x62c080ffe80520fe 0x0a0003ffe00003fe 0x028000fff80000ff

def z222 : W := mkw 0x00004c006c212c0d 0x000013001b084b03 0xf51ffc01fc7ffc1f 0xbd47ff007f1fff07

def z223 : W := mkw 0x0002003400108200 0x0000800d00042080 0xa016007000738000 0x2805801c001ce000

def z224 : W := mkw 0x65fdf58913eb7870 0x997f7d6244fade1c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z225 : W := mkw 0x0569658b15ad7d74 0x815a5962c56b5f5d 0xffffff8f1ffffffd 0xffffffe3c7ffffff

def z226 : W := mkw 0x22b1ced1eef16ebd 0x48ac73b47bbc5baf 0x9ff1fff1fff07fff 0xe7fc7ffc7ffc1fff

def z227 : W := mkw 0x0569218b150c1544 0x815a4862c5430551 0x56e9238f1c0c1c01 0x15ba48e3c7030700

def z228 : W := mkw 0x8bde0b7e4b5e83c0 0x22f782df92d7a0f0 0xefffffffffff83e3 0xfbffffffffffe0f8

def z229 : W := mkw 0x00004c126c35af0d 0x000013049b0d6bc3 0xf101fc01fc7fff1f 0xbc407f007f1fffc7

def z230 : W := mkw 0x64fdf40000a17800 0x193f7d0000285e00 0x14fffc0000007c00 0x053fff0000001f00

def z231 : W := mkw 0x27f9a3cb97cc55f4 0xc9fe68f2e5f3157d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z232 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf01efc7efc7f9c03 0x3c07bf1fbf1fe700

def z233 : W := mkw 0x6cfff76c03eb7800 0x1b3ffddb00fade00 0xf7fffffe03fffc00 0xfdffffff80ffff00

def z234 : W := mkw 0x056b29af5d8c5574 0x815aca6bd763155d 0x5fffffffff8c7fff 0xd7ffffffffe31fff

def z235 : W := mkw 0x05024c366dbdff7d 0x8140930d9b6f7fdf 0xff1ffc7fffffffff 0xffc7ff1fffffffff

def z236 : W := mkw 0x3afdb3c992c040b0 0x4ebf6cf264b0102c 0x08e00380038000e0 0x423800e000e00038

def z237 : W := mkw 0x0000440000212800 0x0000110000084a00 0x1001fc0000007c00 0x04007f0000001f00

def z238 : W := mkw 0xa3b1c2d3a3fee3f8 0x68ec70b4e8ffb8fe 0xeff1c3f1e3ffe3fe 0xfbfc70fc78fff8ff

def z239 : W := mkw 0x7cfffd2c5beb7800 0x1f3fff4b16fade00 0xf5fffc0e1ffffc01 0xfd7fff0387ffff00

def z240 : W := mkw 0x0569218911885070 0x815a48624462141c 0x0ee9238f1f8000e1 0x43ba48e3c7e00038

def z241 : W := mkw 0x444c7400012b3800 0x11131d00004ace00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z242 : W := mkw 0x8b02037e001483c0 0x22c080df800520f0 0xef1e03fe007f83e0 0xbbc780ff801fe0f8

def z243 : W := mkw 0x22f9e3d9b2f062b8 0x48be78f66cbc18ae 0x8ff9e3fffff063ff 0xe3fe78fffffc18ff

def z244 : W := mkw 0x0521218b14845574 0x81484862c521155d 0x1a01238f1c007ffd 0x068048e3c7001fff

def z245 : W := mkw 0x03d8035a035c03c0 0x00f600d680d700f0 0xcff803fe03fc03e0 0xf3fe00ff80ff00f8

def z246 : W := mkw 0x08ff23ed10000000 0x023fc8fb44000000 0x06ff23ff1c000001 0x01bfc8ffc7000000

def z247 : W := mkw 0x000000122414870d 0x00000004890521c3 0x000000000000031c 0x00000000000000c7

def z248 : W := mkw 0x000208264c048505 0x0000820993012141 0x0000000e1c000001 0x0000000387000000

def z249 : W := mkw 0x0548210a150c1544 0x8152084285430551 0x5709200f1c0c7f1d 0x95c24803c7031fc7

def z250 : W := mkw 0x00ffb82448000000 0x003fee0912000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z251 : W := mkw 0x64024c366fffff0d 0x1900930d9bffffc3 0xf71ffc7fffffff1f 0xfdc7ff1fffffffc7

def z252 : W := mkw 0xeffdf74803eb78c0 0x3bff7dd200fade30 0xfdffff8003fffce0 0xff7fffe000ffff38

def z253 : W := mkw 0x00024c346c31ae0d 0x0000930d1b0c6b83 0xb017fc71fc73fc1f 0x2c05ff1c7f1cff07

def z254 : W := mkw 0x1dffbbedd9885070 0x877feefb7662141c 0x0effffffff8000e3 0x43bfffffffe00038

def z255 : W := mkw 0x2290c250a2f062b8 0x48a4309428bc18ae 0x8910c070e3f063fe 0xe244301c38fc18ff

def z256 : W := mkw 0x8bde037e075e87c4 0x22f780df81d7a1f1 0xffff23ff1ffffffd 0xffffc8ffc7ffffff

def z257 : W := mkw 0x2021808180804030 0x480860206020100c 0x0000000000000000 0x0000000000000000

def z258 : W := mkw 0xeffff77e03fffbc0 0x3bfffddf80fffef0 0xfffffffe03ffffe0 0xffffffff80fffff8

def z259 : W := mkw 0x186f39ad58000000 0x061bce6b56000000 0x06ef3f8f1c000001 0x01bbcfe3c7000000

def z260 : W := mkw 0x83900252035e83c0 0x20e4009480d7a0f0 0xeff003f003ff83e0 0xfbfc00fc00ffe0f8

def z261 : W := mkw 0x6400000003ca5000 0x1900000000f29400 0x0000000003800000 0x4000000000e00000

def z262 : W := mkw 0x0290425022702288 0x00a41094089c08a2 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z263 : W := mkw 0x220042d1a2f062b8 0x488010b468bc18ae 0x8b0003f1e3f063fe 0xe2c000fc78fc18ff

def z264 : W := mkw 0x994e392e590e8140 0x26538e4b9643a050 0x600e3c0e1c0f8001 0x18038f038703e000

def z265 : W := mkw 0x0500441225bdff7d 0x81401104896f7fdf 0xf900000003fffffc 0xfe40000000ffffff

def z266 : W := mkw 0x894e0d2e4d0f8d45 0x2253834b9343e351 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z267 : W := mkw 0x1d4e392e5d0c1544 0x87538e4b97430551 0x500e3c0e1c0c1c01 0x14038f0387030700

def z268 : W := mkw 0x18ffba64c8000000 0x063fee9932000000 0x04fffc70e0000002 0x013fff1c38000000

def z269 : W := mkw 0x18fdb3c990000000 0x063f6cf264000000 0x00e0038000000000 0x003800e000000000

def z270 : W := mkw 0x02020af7ec1487bd 0x408082bdfb0521ef 0x0a0003fffc0003ff 0x028000ffff0000ff

def z271 : W := mkw 0x000040122434270c 0x00001004890d09c3 0xd719e07ffc7c7f1f 0xb5c6781fff1f1fc7

def z272 : W := mkw 0xeffff7ff17fffff4 0xbbfffdffc5fffffd 0xffffffff1ffffffd 0xffffffffc7ffffff

def z273 : W := mkw 0x8bdc0348034a00c0 0x22f700d200d28030 0xedfe038003ff80e0 0xfb7f80e000ffe038

def z274 : W := mkw 0x894e4d3e6d3faf4d 0x2253934f9b4febd3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z275 : W := mkw 0x10fdb881d8000000 0x043f6e2076000000 0x04fffc01fc000003 0x013fff007f000000

def z276 : W := mkw 0x83000000034a00c0 0x20c0000000d28030 0x08000000038000e0 0x4200000000e00038

def z277 : W := mkw 0x8fff23ff13ded3f0 0xa3ffc8ffc4f7b4fc 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z278 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x00ee3f8e1c000001 0x003b8fe387000000

def z279 : W := mkw 0x8d4e212e150e9544 0xa353884b8543a551 0x700e200e1c0f9c01 0x1c0388038703e700

def z280 : W := mkw 0x00020c264c058d05 0x0000830993016341 0x761ffc7ffc0f9c03 0x1d87ff1fff03e700

def z281 : W := mkw 0x8902012e00048140 0x2240804b80012050 0x0000000e00000000 0x0000000380000000

def z282 : W := mkw 0x054a2d2e5d0d9d45 0x81528b4b97436751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z283 : W := mkw 0x1894924080000000 0x0625249020000000 0x0000000000000000 0x0000000000000000

def z284 : W := mkw 0x0021409120b06238 0x00085024482c188e 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z285 : W := mkw 0x0500018b158c5574 0x81400062c563155d 0x5b00038f1f8c7ffd 0xd6c000e3c7e31fff

def z286 : W := mkw 0xabffcfffefffeffd 0x6afff3fffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z287 : W := mkw 0x05212083158c5574 0x81484820c563155d 0x590120011f8c7ffd 0xd640480047e31fff

def z288 : W := mkw 0x0048010800000000 0x0012004200000000 0x06e8038e00000000 0x01ba00e380000000

def z289 : W := mkw 0x1a020bfdf81002b8 0x468082ff7e0400ae 0x0a0003fffc0003ff 0x028000ffff0000ff

def z290 : W := mkw 0x0069200000000000 0x001a480000000000 0x04e9200000000000 0x013a480000000000

def z291 : W := mkw 0xbbfffbfffbfee3f8 0x6efffefffeffb8fe 0xefffffffffffe3ff 0xfbfffffffffff8ff

def z292 : W := mkw 0x7cfdb3c993ca5000 0x1f3f6cf264f29400 0x00e0038003800000 0x403800e000e00000

def z293 : W := mkw 0xefde477e03fffbc0 0x3bf791df80fffef0 0xfffe03fe03ffffe0 0xffff80ff80fffff8

def z294 : W := mkw 0x2290425022f062b8 0x48a4109408bc18ae 0x8ff003f003f063fc 0xe3fc00fc00fc18ff

def z295 : W := mkw 0x184e3bedd8000000 0x06138efb76000000 0x020e3ffffc000003 0x00838fffff000000

def z296 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xa0f6dc0003f38000 0x683db70000fce000

def z297 : W := mkw 0x0002082448000000 0x0000820912000000 0x0200007ffc000003 0x0080001fff000000

def z298 : W := mkw 0x18ffbbffd8148300 0x063feefff60520c0 0xe7fffffffc7f8303 0xb9ffffffff1fe0c0

def z299 : W := mkw 0x08ffb36c00000000 0x023fecdb00000000 0x06fffffe00000000 0x01bfffff80000000

def z300 : W := mkw 0x9bffb3ff935e83c0 0x26ffecffe4d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z301 : W := mkw 0x6400441227ffff0d 0x1900110489ffffc3 0xf100000003ffff1c 0xfc40000000ffffc7

def z302 : W := mkw 0xaab7c2f5a2f2e2b8 0x6aadf0bd68bcb8ae 0xaff7c3f1e3f3e3fe 0xebfdf0fc78fcf8ff

def z303 : W := mkw 0x2023ccb7ecb5ef3d 0x4808f32dfb2d7bcf 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z304 : W := mkw 0x029002d1a25002b8 0x40a400b4689400ae 0x8ff003f1e3f003fe 0xe3fc00fc78fc00ff

def z305 : W := mkw 0xafffe3ffb7fef7fc 0xebfff8ffedffbdff 0xffffe3ffffffffff 0xfffff8ffffffffff

def z306 : W := mkw 0x0002483468302208 0x0000920d1a0c0882 0x871ffc7ffc70631f 0xa1c7ff1fff1c18c7

def z307 : W := mkw 0x0090000002400000 0x0024000000900000 0x85f0000003f00000 0xe17c000000fc0000

def z308 : W := mkw 0x64fdb00003ca5000 0x193f6c0000f29400 0x04fffc0003800000 0x413fff0000e00000

def z309 : W := mkw 0x0000001000100200 0x0000000400040080 0x8710007000700300 0xa1c4001c001c00c0

def z310 : W := mkw 0x64fdf00003ea7000 0x193f7c0000fa9c00 0x85f1c00003f06000 0xe17c700000fc1800

def z311 : W := mkw 0xcfde377e035f9bc0 0x33f78ddf80d7e6f0 0xfffe3ffe03ff9fe0 0xffff8fff80ffe7f8

def z312 : W := mkw 0x18de0bedd8000000 0x063782fb76000000 0x06fe03fffc000003 0x01bf80ffff000000

def z313 : W := mkw 0x0021008304844534 0x00084020c121114d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z314 : W := mkw 0x20b1c40002e16800 0x082c710000b85a00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z315 : W := mkw 0x0000000000000000 0x0000000000000000 0x0611c071e0000002 0x0184701c78000000

def z316 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0x10e1fc0003807c00 0x44387f0000e01f00

def z317 : W := mkw 0x0000000000804030 0x000000000020100c 0x09000000038063fc 0xc240000000e018ff

def z318 : W := mkw 0x2200000002c040b0 0x4880000000b0102c 0x08000000038000e0 0x4200000000e00038

def z319 : W := mkw 0x8a964e766e77af8d 0x22a5939d9b9debe3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z320 : W := mkw 0x1affbbfdda500280 0x06bfeeff769400a0 0x8ffffffffff003e3 0xe3fffffffffc00f8

def z321 : W := mkw 0x7cfdf7c993eb7800 0x1f3f7df264fade00 0xf5ffff8003fffc00 0xfd7fffe000ffff00

def z322 : W := mkw 0x66fdf65003fb7a80 0x19bf7d9400fedea0 0xfffffff003ffffe0 0xfffffffc00fffff8

def z323 : W := mkw 0x1cffbbedd9885000 0x073feefb76621400 0x57ffffffff8c7c03 0xd5ffffffffe31f00

def z324 : W := mkw 0x8700001207ded7f4 0xa1c0000481f7b5fd 0xf900000003fffffc 0xfe40000000ffffff

def z325 : W := mkw 0x2000400002e06000 0x0800100000b81800 0x8100000003f06000 0xe040000000fc1800

def z326 : W := mkw 0x8b92037e025483c0 0x22e480df809520f0 0x8ff003fe03f003e0 0xe3fc00ff80fc00f8

def z327 : W := mkw 0x6096dc346a73aa09 0x1825b70d1a9cea82 0xa016dc70e0738002 0x2805b71c381ce000

def z328 : W := mkw 0x65fdf40207ef7d74 0x997f7d0081fbdf5d 0xfdfffc0003fffffc 0xff7fff0000ffffff

def z329 : W := mkw 0x0048000001080000 0x0012000000420000 0x45e80000038c0000 0xd17a000000e30000

def z330 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf51ffc00007fff1c 0xbd47ff00001fffc7

def z331 : W := mkw 0x00024c264c25ad05 0x0000930993096b41 0xf51ffc0e1c7ffc01 0xbd47ff03871fff00

def z332 : W := mkw 0x2290c250a2702288 0x48a43094289c08a2 0x8711c071e070631e 0xa1c4701c781c18c7

def z333 : W := mkw 0x6494d40003eb7800 0x1925350000fade00 0xf116dc0003fffc00 0xfc45b70000ffff00

def z334 : W := mkw 0x22b3caf5eaf062b8 0x48acf2bd7abc18ae 0x8ffffffffff063ff 0xe3fffffffffc18ff

def z335 : W := mkw 0x056b29bf7d9cd77d 0x815aca6fdf6735df 0x5fe923ffff8c7fff 0xd7fa48ffffe31fff

def z336 : W := mkw 0x0021808180000000 0x0008602060000000 0x0001c001e0000002 0x0000700078000000

def z337 : W := mkw 0x0200001002500280 0x00800004009400a0 0x8900000003f003e0 0xe240000000fc00f8

def z338 : W := mkw 0x00004c106c312e0d 0x000013041b0c4b83 0x9711fc71fc707f1f 0xa5c47f1c7f1c1fc7

def z339 : W := mkw 0x8ffd23cb17ce55f4 0xa3ff48f2c5f3957d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z340 : W := mkw 0x08de036c034a0000 0x023780db00d28000 0xe7fe03fe03ff8000 0xf9ff80ff80ffe000

def z341 : W := mkw 0x0000000204040504 0x0000000081010141 0x5008200e1c0c1c01 0x1402080387030700

def z342 : W := mkw 0x08dc034800000000 0x023700d200000000 0x00e0038000000000 0x003800e000000000

def z343 : W := mkw 0x6421f40000a17800 0x19087d0000285e00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z344 : W := mkw 0x23f9c3dba3fc63f8 0x48fe70f6e8ff18fe 0xcff9c3ffe3fc63fe 0xf3fe70fff8ff18ff

def z345 : W := mkw 0x64fdb40003cb5800 0x193f6d0000f2d600 0x70ee3c00038f9c00 0x5c3b8f0000e3e700

def z346 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xe01e007e007f8000 0x3807801f801fe000

def z347 : W := mkw 0x9a969a74ca528280 0x26a5a69d3294a0a0 0xa016dc70e0738002 0x2805b71c381ce000

def z348 : W := mkw 0x18de3b6c58000000 0x06378edb16000000 0x06fe3ffe1c000001 0x01bf8fff87000000

def z349 : W := mkw 0x8fde037e07ded7f4 0xa3f780df81f7b5fd 0xfffe03fe03fffffc 0xffff80ff80ffffff

def z350 : W := mkw 0x8bde03ff175e87f4 0xa2f780ffc5d7a1fd 0xeffe03ff1fff83fd 0xfbff80ffc7ffe0ff

def z351 : W := mkw 0x5cffbfedd90b1800 0x173feffb7642c600 0x76fffffffc0f9c03 0x1dbfffffff03e700

def z352 : W := mkw 0x2200441226f5efbd 0x4880110489bd7bef 0xf900000003fffffc 0xfe40000000ffffff

def z353 : W := mkw 0x01dc010a034e0140 0x0077004280d38050 0xeffe038e03ff83e0 0xfbff80e380ffe0f8

def z354 : W := mkw 0xa300401223fee3f8 0x68c0100488ffb8fe 0xe900000003ffe3fc 0xfa40000000fff8ff

def z355 : W := mkw 0x0000400000202000 0x0000100000080800 0x8511c00000706000 0xa1447000001c1800

def z356 : W := mkw 0x18ffbbedd8804030 0x063feefb7620100c 0x0fffffffff8063ff 0xc3ffffffffe018ff

def z357 : W := mkw 0x8bff03ff03dec3f0 0x22ffc0ffc0f7b0fc 0xefff03ff03ffe3fc 0xfbffc0ffc0fff8ff

def z358 : W := mkw 0x64fdb00003ca5000 0x193f6c0000f29400 0x55e92000038c7c00 0xd57a480000e31f00

def z359 : W := mkw 0x0000000204040504 0x0000000081010141 0x51000000000c7f1c 0x9440000000031fc7

def z360 : W := mkw 0x44000400010b1800 0x110001000042c600 0x70000000000f9c00 0x1c0000000003e700

def z361 : W := mkw 0x0000000004000404 0x0000000001000101 0x100120011c007c1d 0x0400480047001f07

def z362 : W := mkw 0x6094d40002632800 0x182535000098ca00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z363 : W := mkw 0x0569619b35bc777c 0x815a5866cd6f1ddf 0xdff9e3fffffc7fff 0xf7fe78ffffff1fff

def z364 : W := mkw 0x056b2daf5d8ddd75 0x815acb6bd763775d 0x7fef3f8f1f8ffffd 0xdffbcfe3c7e3ffff

def z365 : W := mkw 0x3ab7daf5eaf062b8 0x4eadf6bd7abc18ae 0x8ff7dff1e3f063fe 0xe3fdf7fc78fc18ff

def z366 : W := mkw 0x22024c366ef5efbd 0x4880930d9bbd7bef 0xff1ffc7fffffffff 0xffc7ff1fffffffff

def z367 : W := mkw 0x2021c081a0a06038 0x480870206828180e 0x0fe1c381e38063fe 0xc3f870e078e018ff

def z368 : W := mkw 0x3a96da74ea702288 0x4ea5b69d3a9c08a2 0x8016dc70e0700002 0x2005b71c381c0000

def z369 : W := mkw 0x0292027602548380 0x00a4809d809520e0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z370 : W := mkw 0x83000012001483c0 0x20c00004800520f0 0x08000000000003e0 0x02000000000000f8

def z371 : W := mkw 0xea96d6740273aa80 0x3aa5b59d009ceaa0 0xa016dc7000738000 0x2805b71c001ce000

def z372 : W := mkw 0xabdec37ea37ea3c8 0x6af7b0dfa8dfa8f2 0xeffec3fee3ff83e2 0xfbffb0ffb8ffe0f8

def z373 : W := mkw 0x0069218b14040504 0x001a4862c5010141 0x57e9238f1c0c7f1d 0x95fa48e3c7031fc7

def z374 : W := mkw 0x8fff237e03ded3c0 0x23ffc8df80f7b4f0 0xffff23fe03ffffe0 0xffffc8ff80fffff8

def z375 : W := mkw 0x18b38bedd8000000 0x062ce2fb76000000 0x06f1c3fffc000003 0x01bc70ffff000000

def z376 : W := mkw 0x66fffef7efffffbd 0x59bfffbdfbffffef 0xffffffffffffffff 0xffffffffffffffff

def z377 : W := mkw 0x1cffbbeddc805434 0x873feefb7720150d 0x16fffffffc007c1f 0x05bfffffff001f07

def z378 : W := mkw 0x22b1c2c1a2e060b8 0x48ac70b068b8182e 0x08e1c381e38060fe 0x423870e078e0183f

def z379 : W := mkw 0x0469208101885030 0x011a48204062140c 0x5fe92381038c7ffc 0xd7fa48e040e31fff

def z380 : W := mkw 0x0002082448000000 0x0000820912000000 0x000e3c0e1c000001 0x00038f0387000000

def z381 : W := mkw 0x22fdf2d1a2f062b8 0x48bf7cb468bc18ae 0x8ffffff1e3f063fe 0xe3fffffc78fc18ff

def z382 : W := mkw 0x00000000034a0000 0x0000000000d28000 0xe100000003ff8000 0xf840000000ffe000

def z383 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x5009200f1c0c7c1d 0x14024803c7031f07

def z384 : W := mkw 0x22b1c6d3a6f5efbd 0x48ac71b4e9bd7bef 0xfff1c3f1e3fffffe 0xfffc70fc78ffffff

def z385 : W := mkw 0x1d6b2befdd8c5574 0x875acafbf763155d 0x5fe923ffff8c7fff 0xd7fa48ffffe31fff

def z386 : W := mkw 0x8bde037e001483c0 0x22f780df800520f0 0x0efe03fe000003e0 0x03bf80ff800000f8

def z387 : W := mkw 0x18debb6cd8000000 0x0637aedb36000000 0x001efc7efc000003 0x0007bf1fbf000000

def z388 : W := mkw 0x446d3400018b5800 0x111b4d000062d600 0x75ef3c00038ffc00 0xdd7bcf0000e3ff00

def z389 : W := mkw 0x00020c366c158f0d 0x0000830d9b0563c3 0x720e3c7ffc0f9f1f 0x1c838f1fff03e7c7

def z390 : W := mkw 0x184e392c58000000 0x06138e4b16000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z391 : W := mkw 0x60fdf40002632800 0x183f7d000098ca00 0xa4fffc0000738000 0x293fff00001ce000

def z392 : W := mkw 0x0400200014001404 0x8100080005000501 0x100020001c001c01 0x0400080007000700

def z393 : W := mkw 0x8a96027402528280 0x22a5809d0094a0a0 0xaff603f003f383e0 0xebfd80fc00fce0f8

def z394 : W := mkw 0x894e012e010e8140 0x2253804b8043a050 0x6fee038e038f83e0 0xdbfb80e380e3e0f8

def z395 : W := mkw 0x27f9e3d9b3f872f8 0xc9fe78f66cfe1cbe 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z396 : W := mkw 0x00024c346831aa09 0x0000930d1a0c6a82 0xa61ffc7ffc738003 0x2987ff1fff1ce000

def z397 : W := mkw 0x0469218911885000 0x011a486244621400 0x57e9238f1f8c7c01 0xd5fa48e3c7e31f00

def z398 : W := mkw 0x00fdf40000212800 0x003f7d0000084a00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z399 : W := mkw 0x2000c000a0202008 0x4800300028080802 0x0000c000e0000002 0x0000300038000000

def z400 : W := mkw 0x0000001020100208 0x0000000408040082 0x02000071e000031e 0x0080001c780000c7

def z401 : W := mkw 0xeffdb34803ca50c0 0x3bff6cd200f29430 0x08e00380038000e0 0x423800e000e00038

def z402 : W := mkw 0x6294d650a2732a88 0x58a53594289ccaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z403 : W := mkw 0xcd4e352e010f9940 0x33538d4b8043e650 0x700e3c0e000f9c00 0x1c038f038003e700

def z404 : W := mkw 0x8bde437e237ea3c8 0x22f790df88dfa8f2 0xefffc3ffe3ffe3fe 0xfbfff0fff8fff8ff

def z405 : W := mkw 0x0421208314845534 0x81084820c521154d 0x5709200f1c0c7f1d 0x95c24803c7031fc7

def z406 : W := mkw 0x0896026400000000 0x0225809900000000 0x0016007000000000 0x0005801c00000000

def z407 : W := mkw 0x0100010a00040140 0x0040004280010050 0x0a00038e000003e0 0x028000e3800000f8

def z408 : W := mkw 0x00000c004c010c05 0x0000030013004301 0x10003c001c001c01 0x04000f0007000700

def z409 : W := mkw 0x00fdb18910000000 0x003f6c6244000000 0x06ffff8f1c000001 0x01bfffe3c7000000

def z410 : W := mkw 0x8bffb37e035e83c0 0x22ffecdf80d7a0f0 0xeffffffe03ff83e0 0xfbffffff80ffe0f8

def z411 : W := mkw 0x646df40001ab7800 0x191b7d00006ade00 0x700ffc00000ffc00 0x1c03ff000003ff00

def z412 : W := mkw 0x2221c2d1a0b062b8 0x488870b4682c18ae 0x0a01c3f1e00063fe 0x028070fc780018ff

def z413 : W := mkw 0x00de0036035e8300 0x0037800d80d7a0c0 0xe7fe007e03ff8300 0xf9ff801f80ffe0c0

def z414 : W := mkw 0x0090824080000000 0x0024209020000000 0x0010c070e0000002 0x0004301c38000000

def z415 : W := mkw 0x64dc440003eb7800 0x1937110000fade00 0xf5fe000003fffc00 0xfd7f800000ffff00

def z416 : W := mkw 0x22b3cef5eaf1eab9 0x48acf3bd7abc7aae 0xaff7dff1e3f3e3fe 0xebfdf7fc78fcf8ff

def z417 : W := mkw 0x02b102d102d042b0 0x00ac40b440b410ac 0x8ff103f103f063fc 0xe3fc40fc40fc18ff

def z418 : W := mkw 0x65fffdbf7fffff7d 0x997fff6fdfffffdf 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0x83020036035e83c0 0x20c0800d80d7a0f0 0xef1e007e03ff83e0 0xfbc7801f80ffe0f8

def z420 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x0ae0038f1f8003fd 0x42b800e3c7e000ff

def z421 : W := mkw 0x2021c091a0b06238 0x48087024682c188e 0x8711c071e070631e 0xa1c4701c781c18c7

def z422 : W := mkw 0x1806182448000000 0x0601860912000000 0x00061c0000000000 0x0001870000000000

def z423 : W := mkw 0x8806002400028000 0x220180090000a000 0x2006000000038000 0x080180000000e000

def z424 : W := mkw 0x1d6f39af5d8c5574 0x875bce6bd763155d 0x5fef3f8f1f8c7ffd 0xd7fbcfe3c7e31fff

def z425 : W := mkw 0x1896de74e831aa09 0x0625b79d3a0c6a82 0xa016dc70e0738002 0x2805b71c381ce000

def z426 : W := mkw 0x64fffc264feffd05 0x193fff0993fbff41 0xf5fffc0e1ffffc01 0xfd7fff0387ffff00

def z427 : W := mkw 0x8ade0274035a8280 0x22b7809d00d6a0a0 0xe5fe007003ff8000 0xf97f801c00ffe000

def z428 : W := mkw 0x0094000002420000 0x0025000000908000 0xa016000000738000 0x28058000001ce000

def z429 : W := mkw 0xeffff7ffa3fffbf8 0x7bfffdffe8fffefe 0xffffffffe3fffffe 0xfffffffff8ffffff

def z430 : W := mkw 0x006b29ad58000000 0x001aca6b56000000 0x06fffffffc000003 0x01bfffffff000000

def z431 : W := mkw 0x18fdb3c990000000 0x063f6cf264000000 0x06f1c3f1e0000002 0x01bc70fc78000000

def z432 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf116dc70e07fff1e 0xbc45b71c381fffc7

def z433 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf10e3c0e1c7fff1d 0xbc438f03871fffc7

def z434 : W := mkw 0x8bde477e037fabc0 0x22f791df80dfeaf0 0xfffffffe03ffffe0 0xffffffff80fffff8

def z435 : W := mkw 0x09de036e010c0140 0x027780db80430050 0x4ffe03fe038c03e0 0xd3ff80ff80e300f8

def z436 : W := mkw 0x184e7d3e7c35af0d 0x06139f4f9f0d6bc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z437 : W := mkw 0x186fb9add8000000 0x061bee6b76000000 0x000ffc0ffc000003 0x0003ff03ff000000

def z438 : W := mkw 0x22b1c25002f06280 0x08ac709400bc18a0 0x8ff1c3f003f063e0 0xe3fc70fc00fc18f8

def z439 : W := mkw 0x1021fc81fc212c0d 0x04087f207f084b03 0x1001fc01fc007c1f 0x04007f007f001f07

def z440 : W := mkw 0x0000040204058d05 0x0000010081016341 0x70000000000f9c00 0x1c0000000003e700

def z441 : W := mkw 0x0169218b14040574 0x805a4862c501015d 0x0ee9238f1c0003fd 0x03ba48e3c70000ff

def z442 : W := mkw 0x02b182d1a01002b8 0x40ac60b4680400ae 0x0ef1c3f1e00003fe 0x03bc70fc780000ff

def z443 : W := mkw 0x2569e18bb5ac757c 0xc95a7862ed6b1d5f 0x5fe9e38fff8c7fff 0xd7fa78e3ffe31fff

def z444 : W := mkw 0x04692002058c5504 0x011a480081631541 0x57e9200f1f8c7f1d 0xd5fa4803c7e31fc7

def z445 : W := mkw 0x08ff83ed80000000 0x023fe0fb60000000 0x06ffc3ffe0000002 0x01bff0fff8000000

def z446 : W := mkw 0x01000002010c0140 0x0040000080430050 0x49000000038c03e0 0xd240000000e300f8

def z447 : W := mkw 0x6569658b17ef7d74 0x995a5962c5fbdf5d 0xffe9238f1ffffffd 0xfffa48e3c7ffffff

def z448 : W := mkw 0x004c0000010a0000 0x0013000000428000 0x600e0000000f8000 0x180380000003e000

def z449 : W := mkw 0x186b2bedd8000000 0x061acafb76000000 0x06e923fffc000003 0x01ba48ffff000000

def z450 : W := mkw 0x0000401020302208 0x00001004080c0882 0x8010c070e0700002 0x2004301c381c0000

def z451 : W := mkw 0x0048210810000000 0x0012084204000000 0x0008200e1c000001 0x0002080387000000

def z452 : W := mkw 0x64fdfc006feb7c0d 0x193f7f001bfadf03 0xf5fffc01fffffc1f 0xfd7fff007fffff07

def z453 : W := mkw 0x00fdb00000000000 0x003f6c0000000000 0x00e0000000000000 0x0038000000000000

def z454 : W := mkw 0x8348011a035e83c0 0x20d2004680d7a0f0 0xefe8038e03ff83e0 0xfbfa00e380ffe0f8

def z455 : W := mkw 0x64b1f40002e17800 0x192c7d0000b85e00 0x95f1fc0003f07c00 0xe57c7f0000fc1f00

def z456 : W := mkw 0x180003c990000000 0x060000f264000000 0x0000038000000000 0x000000e000000000

def z457 : W := mkw 0x6600441023fb7ab8 0x5980110408fedeae 0xf900000003fffffc 0xfe40000000ffffff

def z458 : W := mkw 0x0000000000000000 0x0000000000000000 0x0fe00380038003e0 0xc3f800e000e000f8

def z459 : W := mkw 0x6000d40000212800 0x1800350000084a00 0x0000dc0000000000 0x0000370000000000

def z460 : W := mkw 0x64fdf6c183eb7800 0x193f7db060fade00 0xf7fffff1e3fffc02 0xfdfffffc78ffff00

def z461 : W := mkw 0x0000401020302208 0x00001004080c0882 0x810000000070631c 0xa0400000001c18c7

def z462 : W := mkw 0x8b0203ff141487f4 0xa2c080ffc50521fd 0x0a0003ff1c0003fd 0x028000ffc70000ff

def z463 : W := mkw 0x1000380058000000 0x04000e0016000000 0x00003c001c000001 0x00000f0007000000

def z464 : W := mkw 0x05000002050c1544 0x8140000081430551 0x50000000000c1c00 0x1400000000030700

def z465 : W := mkw 0x2200401022f062b8 0x4880100408bc18ae 0x8f11c071e3f063fe 0xe3c4701c78fc18ff

def z466 : W := mkw 0x00020c264c058d05 0x0000830993016341 0x770f3c0f1c0fff1d 0x9dc3cf03c703ffc7

def z467 : W := mkw 0x0148018b150c0574 0x80520062c543015d 0x4fe8038f1f8c03fd 0xd3fa00e3c7e300ff

def z468 : W := mkw 0x894e013e011e8340 0x2253804f8047a0d0 0xe71e007e007f8300 0xb9c7801f801fe0c0

def z469 : W := mkw 0x18ffffedfc212c0d 0x063ffffb7f084b03 0x16fffffffc007c1f 0x05bfffffff001f07

def z470 : W := mkw 0x000002c180000000 0x000000b060000000 0x020003f1e0000002 0x008000fc78000000

def z471 : W := mkw 0x020042d1a03022b8 0x408010b4680c08ae 0x8f11c3f1e07063fe 0xa3c470fc781c18ff

def z472 : W := mkw 0x19ffbbefd90c0140 0x067feefbf6430050 0x4fffffffff8c03e3 0xd3ffffffffe300f8

def z473 : W := mkw 0x0021b00000000000 0x00086c0000000000 0x0001fc0000000000 0x00007f0000000000

def z474 : W := mkw 0x18ffb92c58000000 0x063fee4b16000000 0x04fffc0e1c000001 0x013fff0387000000

def z475 : W := mkw 0x0569218911885070 0x815a48624462141c 0x5de92380038c7ce0 0xd77a48e000e31f38

def z476 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x89e0038003f063fc 0xe27800e000fc18ff

def z477 : W := mkw 0x1dfdb3c991885070 0x877f6cf26462141c 0x08e00380038000e0 0x423800e000e00038

def z478 : W := mkw 0xeefff67403fbfa80 0x3bbffd9d00fefea0 0xf5fffc7003fffc00 0xfd7fff1c00ffff00

def z479 : W := mkw 0x00b1800000000000 0x002c600000000000 0x04f1c00000000000 0x013c700000000000

def z480 : W := mkw 0x00fdb000034a0000 0x003f6c0000d28000 0xe5fffc0003ff8000 0xf97fff0000ffe000

def z481 : W := mkw 0x4004140000030800 0x100105000000c200 0x20061c0000038000 0x080187000000e000

def z482 : W := mkw 0xabff83ff83dec3f0 0x6affe0ffe0f7b0fc 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z483 : W := mkw 0x00dc4400036b2800 0x0037110000daca00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z484 : W := mkw 0x7dffffefdfef7d74 0x9f7ffffbf7fbdf5d 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x00fffc366c35af0d 0x003fff0d9b0d6bc3 0xf7fffc7ffc7fff1f 0xbdffff1fff1fffc7

def z486 : W := mkw 0x0000000000000000 0x0000000000000000 0x0609200f1c000001 0x01824803c7000000

def z487 : W := mkw 0x0000000200040100 0x0000000080010040 0x4708000e000c0300 0x91c20003800300c0

def z488 : W := mkw 0x64fff43603fffb00 0x193ffd0d80fffec0 0xf7fffc7e03ffff00 0xfdffff1f80ffffc0

def z489 : W := mkw 0x644c740003eb7800 0x19131d0000fade00 0xf10e3c0003fffc00 0xfc438f0000ffff00

def z490 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x58e8238e1f8c1ce1 0x563a08e387e30738

def z491 : W := mkw 0x20b1800002c04000 0x082c600000b01000 0x00e0000003800000 0x4038000000e00000

def z492 : W := mkw 0x0002003600148300 0x0000800d800520c0 0x0200007e00000300 0x0080001f800000c0

def z493 : W := mkw 0x02000250a0100288 0x40800094280400a2 0x00000070e0000002 0x0000001c38000000

def z494 : W := mkw 0x25f9e18b17ec7574 0x897e7862c5fb1d5d 0xdff9e38f1ffc7ffd 0xf7fe78e3c7ff1fff

def z495 : W := mkw 0x1affbbfdf81002b8 0x46bfeeff7e0400ae 0x0efffffffc0003ff 0x03bfffffff0000ff

def z496 : W := mkw 0x1023fcb7fc35af0d 0x0408ff2dff0d6bc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z497 : W := mkw 0x8769219b17ded7f4 0xa1da4866c5f7b5fd 0xffe9238f1ffffffd 0xfffa48e3c7ffffff

def z498 : W := mkw 0x8bde03ffa35e83f8 0x62f780ffe8d7a0fe 0xeffe03ffe3ff83fe 0xfbff80fff8ffe0ff

def z499 : W := mkw 0x0069218910000000 0x001a486244000000 0x00e0038000000000 0x003800e000000000

def z500 : W := mkw 0x04fdb00001885000 0x013f6c0000621400 0x55fffc00038c7c00 0xd57fff0000e31f00

def z501 : W := mkw 0x1069b989d8000000 0x041a6e6276000000 0x06e9ff8ffc000003 0x01ba7fe3ff000000

def z502 : W := mkw 0x2000400020a06038 0x480010000828180e 0x000000000000601c 0x0000000000001807

def z503 : W := mkw 0x64fdf58913eb7800 0x193f7d6244fade00 0xf7ffff8f1ffffc01 0xfdffffe3c7ffff00

def z504 : W := mkw 0x894c0108010a0040 0x2253004200428010 0x0000000000000000 0x0000000000000000

def z505 : W := mkw 0x64fdb00003ca5000 0x193f6c0000f29400 0xe5fe000003ff8000 0xf97f800000ffe000

def z506 : W := mkw 0x0148010a050c0544 0x0052004281430151 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z507 : W := mkw 0x66b1c6d1a3fb7ab8 0x59ac71b468fedeae 0xfff1c3f1e3fffffe 0xfffc70fc78ffffff

def z508 : W := mkw 0xefffff7e6fffffcd 0x3bffffdf9bfffff3 0xffffffffffffffff 0xffffffffffffffff

def z509 : W := mkw 0x74fdfc81dbeb7800 0x1d3f7f2076fade00 0xf5fffc01fffffc03 0xfd7fff007fffff00

def z510 : W := mkw 0x000240362034a308 0x0000900d880d28c2 0xe71fc07fe07fe31e 0xb9c7f01ff81ff8c7

def z511 : W := mkw 0x0121018b14844574 0x80484062c521115d 0x0fe1038f1f8063fd 0xc3f840e3c7e018ff

def z512 : W := mkw 0x8a96027602568380 0x22a5809d8095a0e0 0xe71e007e007f8300 0xb9c7801f801fe0c0

def z513 : W := mkw 0x1dfffffffdbdff7d 0x877fffffff6f7fdf 0xffffffffffffffff 0xffffffffffffffff

def z514 : W := mkw 0x64fdf41023fb7a08 0x193f7d0408fede82 0xf7fffc71e3ffff1e 0xfdffff1c78ffffc7

def z515 : W := mkw 0x3affbbeddac040b0 0x4ebfeefb76b0102c 0x0effffffff8000e3 0x43bfffffffe00038

def z516 : W := mkw 0x056b21bf159cd774 0x815ac86fc56735dd 0xffff23ff1ffffffd 0xffffc8ffc7ffffff

def z517 : W := mkw 0x8bdc034a034e01c0 0x22f700d280d38070 0x4fe8038e038c03e0 0xd3fa00e380e300f8

def z518 : W := mkw 0x81000002010e8140 0x204000008043a050 0x60000000000f8000 0x180000000003e000

def z519 : W := mkw 0x8b4e037e011e83c0 0x22d380df8047a0f0 0x6a0e03fe000f83e0 0x1a8380ff8003e0f8

def z520 : W := mkw 0x22b1c2d1a2702288 0x48ac70b4689c08a2 0x86f1c3f1e0700002 0x21bc70fc781c0000

def z521 : W := mkw 0x0548010a058c5574 0x815200428163155d 0x5fe8038e038c7ffc 0xd7fa00e380e31fff

def z522 : W := mkw 0x0148010a010c0140 0x0052004280430050 0x4008000e000c0000 0x1002000380030000

def z523 : W := mkw 0x18de9b6cc8000000 0x0637a6db32000000 0x06fedffee0000002 0x01bfb7ffb8000000

def z524 : W := mkw 0x20fdf00002e06000 0x083f7c0000b81800 0x85fffc0003f06000 0xe17fff0000fc1800

def z525 : W := mkw 0x05692002058c5574 0x815a48008163155d 0x5de92000038c7ffc 0xd77a480000e31fff

def z526 : W := mkw 0x0002083648148300 0x0000820d920520c0 0xe71ffc7ffc7f8303 0xb9c7ff1fff1fe0c0

def z527 : W := mkw 0x0421208110805030 0x810848204420140c 0x0000000000000000 0x0000000000000000

def z528 : W := mkw 0x22b182c182c040b0 0x48ac60b060b0102c 0x0ef1c3f1e38000e2 0x43bc70fc78e00038

def z529 : W := mkw 0x006b6dbf7c35af0d 0x001adb6fdf0d6bc3 0xf7fffffffc7fff1f 0xbdffffffff1fffc7

def z530 : W := mkw 0x64dcf400036b3800 0x19373d0000dace00 0xf01efc00007f9c00 0x3c07bf00001fe700

def z531 : W := mkw 0xe7fdf41203fffbc0 0x39ff7d0480fffef0 0xfdfffc0003ffffe0 0xff7fff0000fffff8

def z532 : W := mkw 0x20b3cc366ef5ef0d 0x082cf30d9bbd7bc3 0xf7fffc7fffffff1f 0xfdffff1fffffffc7

def z533 : W := mkw 0x8b024f7e6c35afcd 0x22c093df9b0d6bf3 0xff1ffffffc7fffff 0xbfc7ffffff1fffff

def z534 : W := mkw 0xabfdc3d9a3fa62f8 0x6aff70f668fe98be 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z535 : W := mkw 0x0000000204040504 0x0000000081010141 0x0200000f1c00031d 0x00800003c70000c7

def z536 : W := mkw 0x9bffbbffd81483c0 0x26ffeefff60520f0 0x0efffffffc0003e3 0x03bfffffff0000f8

def z537 : W := mkw 0x3ffffbfffffc77fc 0xcffffeffffff1dff 0xdffffffffffc7fff 0xf7ffffffffff1fff

def z538 : W := mkw 0x89de036e010e8140 0x227780db8043a050 0x66fe03fe000f8000 0x19bf80ff8003e000

def z539 : W := mkw 0x00024c246c212c0d 0x000093091b084b03 0x161ffc7ffc007c1f 0x0587ff1fff001f07

def z540 : W := mkw 0x0021008100000000 0x0008402040000000 0x06e1038100000000 0x01b840e040000000

def z541 : W := mkw 0x0400000004805434 0x810000000120150d 0x1000000000007c1c 0x0400000000001f07

def z542 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf711c071e07fff1e 0xbdc4701c781fffc7

def z543 : W := mkw 0x0548210a150c1544 0x8152084285430551 0x5fe8238e1f8c1fe1 0xd7fa08e387e307f8

def z544 : W := mkw 0x000044102031aa09 0x00001104080c6a82 0xa000000000738000 0x28000000001ce000

def z545 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf709200f1c7fff1d 0xbdc24803c71fffc7

def z546 : W := mkw 0x0569210a158c5544 0x815a484285631551 0x55e9200e1f8c7c01 0xd57a480387e31f00

def z547 : W := mkw 0x0000040000010800 0x0000010000004200 0x700e3c00000f9c00 0x1c038f000003e700

def z548 : W := mkw 0x3021f881f8a06038 0x4c087e207e28180e 0x0001fc01fc00601f 0x00007f007f001807

def z549 : W := mkw 0x22b1c2d3a6f467bc 0x48ac70b4e9bd19ef 0xdff9e3fffffc7fff 0xf7fe78ffffff1fff

def z550 : W := mkw 0x6469640003eb7800 0x191a590000fade00 0xf5e9200003fffc00 0xfd7a480000ffff00

def z551 : W := mkw 0x2700401227fc77fc 0xc9c0100489ff1dff 0xd900000003fc7ffc 0xf640000000ff1fff

def z552 : W := mkw 0x8a94024002420080 0x22a5009000908020 0x0000000000000000 0x0000000000000000

def z553 : W := mkw 0x64fdf41227ffff0d 0x193f7d0489ffffc3 0xf5fffc0003ffff1c 0xfd7fff0000ffffc7

def z554 : W := mkw 0x8bdc0358035a02c0 0x22f700d600d680b0 0x8ff003f003f003e0 0xe3fc00fc00fc00f8

def z555 : W := mkw 0x0548210811081040 0x8152084204420410 0x0000000000000000 0x0000000000000000

def z556 : W := mkw 0x20b1c081a2e06038 0x482c702068b8180e 0x85f1c001e3f0601e 0xe17c700078fc1807

def z557 : W := mkw 0xabde437e23fee3f8 0x6af790df88ffb8fe 0xeffe03fe03ffe3fc 0xfbff80ff80fff8ff

def z558 : W := mkw 0x1023b8a5d8000000 0x0408ee2976000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z559 : W := mkw 0x00024c366835ab09 0x0000930d9a0d6ac2 0xe71edc7ee07f8302 0xb9c7b71fb81fe0c0

def z560 : W := mkw 0x04236cb77cb5ff3d 0x8108db2ddf2d7fcf 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z561 : W := mkw 0x7896de64ca632800 0x1e25b7993298ca00 0xa016dc70e0738002 0x2805b71c381ce000

def z562 : W := mkw 0x0469200001885000 0x011a480000621400 0x00e0000003800000 0x4038000000e00000

def z563 : W := mkw 0x0000018910000000 0x0000006244000000 0x0200038f1c000001 0x008000e3c7000000

def z564 : W := mkw 0xaa96c274a272a288 0x6aa5b09d289ca8a2 0xa016c070e0738002 0x2805b01c381ce000

def z565 : W := mkw 0x44fdb400010b1800 0x113f6d000042c600 0x74fffc00000f9c00 0x1d3fff000003e700

def z566 : W := mkw 0x38fffbedf8a06038 0x4e3ffefb7e28180e 0x06fffffffc00601f 0x01bfffffff001807

def z567 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x00f6dff0e0000002 0x003db7fc38000000

def z568 : W := mkw 0x08de037e00148300 0x023780df800520c0 0xe7fe03fe007f8300 0xb9ff80ff801fe0c0

def z569 : W := mkw 0x8200001002528280 0x208000040094a0a0 0xa000000000738000 0x28000000001ce000

def z570 : W := mkw 0x0000008100000030 0x000000204000000c 0x0a000381000003fc 0x028000e0400000ff

def z571 : W := mkw 0x67fdf7dbb7ff7ffc 0xd9ff7df6edffdfff 0xffffffffffffffff 0xffffffffffffffff

def z572 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x061ffc7ffc00031f 0x0187ff1fff0000c7

def z573 : W := mkw 0x9b020bffd81483c0 0x26c082fff60520f0 0x0a0003fffc0003e3 0x028000ffff0000f8

def z574 : W := mkw 0x18ffbbfffc14870d 0x063feeffff0521c3 0x06fffffffc00031f 0x01bfffffff0000c7

def z575 : W := mkw 0x00024c346831aa09 0x0000930d1a0c6a82 0xa717dc71e073e31e 0xa9c5f71c781cf8c7

def z576 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x59e00380038c7ffc 0xd67800e000e31fff

def z577 : W := mkw 0x0002002600048100 0x0000800980012040 0x600e000e000f8000 0x180380038003e000

def z578 : W := mkw 0x9affbbfdda528280 0x26bfeeff7694a0a0 0xa6fffffffc738003 0x29bfffffff1ce000

def z579 : W := mkw 0x05fd218b17ce5574 0x817f4862c5f3955d 0xffff238f1ffffffd 0xffffc8e3c7ffffff

def z580 : W := mkw 0x020002c1800000b0 0x408000b06000002c 0x08000380000000e0 0x020000e000000038

def z581 : W := mkw 0x8ade037c02528280 0x22b780df0094a0a0 0xa6fe03fe00738000 0x29bf80ff801ce000

def z582 : W := mkw 0x054a6d3e7d3dbf4d 0x81529b4f9f4f6fd3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z583 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x5709207ffc0c7f1f 0x95c2481fff031fc7

def z584 : W := mkw 0x65fdf50a03ef7940 0x197f7d4280fbde50 0xffffff8e03ffffe0 0xffffffe380fffff8

def z585 : W := mkw 0x18ffbbefdc040504 0x063feefbf7010141 0x57fffffffc0c7f1f 0x95ffffffff031fc7

def z586 : W := mkw 0x27fbeffffffdfffd 0xc9fefbffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z587 : W := mkw 0x0069218910804030 0x001a48624420100c 0x0fe9238f1f8063fd 0xc3fa48e3c7e018ff

def z588 : W := mkw 0x18020a64c8000000 0x0600829932000000 0x00000070e0000002 0x0000001c38000000

def z589 : W := mkw 0x0000008114000434 0x800000204500010d 0x000000011c00001d 0x0000000047000007

def z590 : W := mkw 0x444e7c366d3fbf0d 0x11139f0d9b4fefc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z591 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8011c071e070601e 0x2004701c781c1807

def z592 : W := mkw 0x26b1e2d1b6f076bc 0xc9ac78b46dbc1daf 0x9ff1e3f1fff07fff 0xe7fc78fc7ffc1fff

def z593 : W := mkw 0x046b6c366dbdff0d 0x011adb0d9b6f7fc3 0xf7fffc7fffffff1f 0xfdffff1fffffffc7

def z594 : W := mkw 0x10000881d8000000 0x0400022076000000 0x00000001fc000003 0x000000007f000000

def z595 : W := mkw 0x6421b00000805000 0x19086c0000201400 0x0000000000000000 0x0000000000000000

def z596 : W := mkw 0x27f9a3c993c850f0 0xc9fe68f264f2143c 0x08e00380038000e0 0x423800e000e00038

def z597 : W := mkw 0x32b1fad1faf062b8 0x4cac7eb47ebc18ae 0x8ff1fff1fff063ff 0xe3fc7ffc7ffc18ff

def z598 : W := mkw 0x66fdb2c183ca50b0 0x59bf6cb060f2942c 0x08e00380038000e0 0x423800e000e00038

def z599 : W := mkw 0x444c3000010a1000 0x11130c0000428400 0x0000000000000000 0x0000000000000000

def z600 : W := mkw 0x66fdf2d1a3fa72b8 0x59bf7cb468fe9cae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z601 : W := mkw 0x00024c266c25ad0d 0x000093099b096b43 0x700ffc0ffc0ffc1f 0x1c03ff03ff03ff07

def z602 : W := mkw 0x8ffd23c913ca50f0 0xa3ff48f244f2943c 0x08e00380038000e0 0x423800e000e00038

def z603 : W := mkw 0x0090024000000000 0x0024009000000000 0x06f003f000000000 0x01bc00fc00000000

def z604 : W := mkw 0x0dff23ef158c5574 0x837fc8fbc563155d 0x5fff23ff1f8c7ffd 0xd7ffc8ffc7e31fff

def z605 : W := mkw 0x64fffc346bfbfa09 0x193fff0d1afefe82 0xf5fffc70e3fffc02 0xfd7fff1c38ffff00

def z606 : W := mkw 0x6096dc366e77af0d 0x1825b70d9b9debc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z607 : W := mkw 0x004c300000000000 0x00130c0000000000 0x000e3c0000000000 0x00038f0000000000

def z608 : W := mkw 0x64fdf48117eb7c34 0x993f7d2045fadf0d 0xf5fffc011ffffc1d 0xfd7fff0047ffff07

def z609 : W := mkw 0x00dc000000000000 0x0037000000000000 0x04fe000000000000 0x013f800000000000

def z610 : W := mkw 0x6421f40003eb7800 0x19087d0000fade00 0xf101fc0003fffc00 0xfc407f0000ffff00

def z611 : W := mkw 0x65fdf50a17ef7d44 0x997f7d4285fbdf51 0xf5fffc0e1ffffc01 0xfd7fff0387ffff00

def z612 : W := mkw 0x22b1c250a2f06288 0x48ac709428bc18a2 0x85f1c070e3f06002 0xe17c701c38fc1800

def z613 : W := mkw 0x0802036c00000000 0x020080db00000000 0x020003fe00000000 0x008000ff80000000

def z614 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x88f0c3f0e3f000e2 0x623c30fc38fc0038

def z615 : W := mkw 0x6094900002420000 0x1825240000908000 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0x22b182c182c040b0 0x48ac60b060b0102c 0x0fe10381038063fc 0xc3f840e040e018ff

def z617 : W := mkw 0x18b79ae5c8000000 0x062de6b972000000 0x06f7dff1e0000002 0x01bdf7fc78000000

def z618 : W := mkw 0x22fdc2d1a3fa62b8 0x48bf70b468fe98ae 0xefffc3f1e3ffe3fe 0xfbfff0fc78fff8ff

def z619 : W := mkw 0x9bfdb3c9934a00c0 0x26ff6cf264d28030 0x08e00380038000e0 0x423800e000e00038

def z620 : W := mkw 0x2021c00000a06000 0x0808700000281800 0x0001c00000006000 0x0000700000001800

def z621 : W := mkw 0x18ffb3ed90000000 0x063fecfb64000000 0x06fe03fe00000000 0x01bf80ff80000000

def z622 : W := mkw 0x030003dbb41407fc 0xc0c000f6ed0501ff 0x0a0003fffc0003ff 0x028000ffff0000ff

def z623 : W := mkw 0x3afffbfdfa702288 0x4ebffeff7e9c08a2 0x86fffffffc700003 0x21bfffffff1c0000

def z624 : W := mkw 0x8b4a037e011c83c0 0x22d280df804720f0 0x4fe803fe038c03e0 0xd3fa00ff80e300f8

def z625 : W := mkw 0x8b02037e035e83c0 0x22c080df80d7a0f0 0xeb0003fe03ff83e0 0xfac000ff80ffe0f8

def z626 : W := mkw 0x0200025000100280 0x00800094000400a0 0x0a0003f0000003e0 0x028000fc000000f8

def z627 : W := mkw 0x65fdb18913ca5070 0x997f6c6244f2941c 0x08e00380038000e0 0x423800e000e00038

def z628 : W := mkw 0x00020c2448018801 0x0000830912006200 0x20061c0000038000 0x080187000000e000

def z629 : W := mkw 0x0000400020202008 0x0000100008080802 0x0001c001e000601e 0x0000700078001807

def z630 : W := mkw 0x19020befdc040574 0x864082fbf701015d 0x0a0003fffc0003ff 0x028000ffff0000ff

def z631 : W := mkw 0x10009800c8000000 0x0400260032000000 0x0000dc00e0000002 0x0000370038000000

def z632 : W := mkw 0x00f9a3c990000000 0x003e68f264000000 0x06f9e3fffc000003 0x01be78ffff000000

def z633 : W := mkw 0x00dc0000034a0000 0x0037000000d28000 0x00e0000003800000 0x4038000000e00000

def z634 : W := mkw 0x2affc3fda2f062b8 0x4abff0ff68bc18ae 0x8fffc3ffe3f063fe 0xe3fff0fff8fc18ff

def z635 : W := mkw 0x2290824082400080 0x48a4209020900020 0x0000000000000000 0x0000000000000000

def z636 : W := mkw 0x0100018b14040574 0x80400062c501015d 0x5f09238f1c0c7ffd 0x97c248e3c7031fff

def z637 : W := mkw 0x00024c2448212800 0x0000930912084a00 0xf71ffc7ffc7ffc03 0xbdc7ff1fff1fff00

def z638 : W := mkw 0x0000441020312a08 0x00001104080c4a82 0xf71ffc71e07fff1e 0xbdc7ff1c781fffc7

def z639 : W := mkw 0x456d358b158f5d74 0x915b4d62c563d75d 0x7fef3f8f1f8ffffd 0xdffbcfe3c7e3ffff

def z640 : W := mkw 0x454c350a150f1d44 0x91530d428543c751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z641 : W := mkw 0x8a02027400108280 0x2280809d000420a0 0x0000007000000000 0x0000001c00000000

def z642 : W := mkw 0x05fdb18b158c5574 0x817f6c62c563155d 0x5fffff8f1f8c7ffd 0xd7ffffe3c7e31fff

def z643 : W := mkw 0x8d6f21af158ed574 0xa35bc86bc563b55d 0x7fef238f1f8ffffd 0xdffbc8e3c7e3ffff

def z644 : W := mkw 0x18fffbfdf8302208 0x063ffeff7e0c0882 0x87fffffffc70631f 0xa1ffffffff1c18c7

def z645 : W := mkw 0x00000081a0000038 0x400000206800000e 0x00000001e000001e 0x0000000078000007

def z646 : W := mkw 0x6569f58b15ad7d74 0x995a7d62c56b5f5d 0x5fe9ff8f1f8c7ffd 0xd7fa7fe3c7e31fff

def z647 : W := mkw 0x8b4e013e035e83c0 0x22d3804f80d7a0f0 0xe90e000e03ff83e0 0xfa43800380ffe0f8

def z648 : W := mkw 0x07f923db17dc57f4 0x81fe48f6c5f715fd 0xdff923ff1ffc7ffd 0xf7fe48ffc7ff1fff

def z649 : W := mkw 0x0569218915885474 0x815a48624562151d 0x18e123811f807cfd 0x463848e047e01f3f

def z650 : W := mkw 0x64b5f40002e37800 0x192d7d0000b8de00 0xb017fc000073fc00 0x2c05ff00001cff00

def z651 : W := mkw 0x0ade037c02500280 0x02b780df009400a0 0x8ffe03fe03f003e0 0xe3ff80ff80fc00f8

def z652 : W := mkw 0x6400440000a17800 0x1900110000285e00 0x1000000000007c00 0x0400000000001f00

def z653 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0xe71e007ffc7f831f 0xb9c7801fff1fe0c7

def z654 : W := mkw 0x1896de76ec35af0d 0x0625b79dbb0d6bc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z655 : W := mkw 0x0000000000000000 0x0000000000000000 0x070100010000631c 0x81c04000400018c7

def z656 : W := mkw 0x3afdf3d9b2f062b8 0x4ebf7cf66cbc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z657 : W := mkw 0x000208264c040504 0x0000820993010141 0x571ffc7ffc0c7f1f 0x95c7ff1fff031fc7

def z658 : W := mkw 0xffffffffdbfffbc0 0x3ffffffff6fffef0 0xffffffffffffffe3 0xfffffffffffffff8

def z659 : W := mkw 0x0569218b118c5170 0x815a4862c463145c 0x4fe8038e038c03e0 0xd3fa00e380e300f8

def z660 : W := mkw 0x0021008100804030 0x000840204020100c 0x000100010000601c 0x0000400040001807

def z661 : W := mkw 0x00004c026c252d0d 0x000013009b094b43 0x5709fc0ffc0c7f1f 0x95c27f03ff031fc7

def z662 : W := mkw 0x0548210a158c5574 0x815208428563155d 0x5908200e1f8c7ffd 0xd642080387e31fff

def z663 : W := mkw 0x66fdf41023fb7ab8 0x59bf7d0408fedeae 0xfdfffc0003fffffc 0xff7fff0000ffffff

def z664 : W := mkw 0x5c4e3d2c590b1800 0x17138f4b1642c600 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z665 : W := mkw 0x0169218b110c0140 0x005a4862c4430050 0x4fe9238f1f8c03e1 0xd3fa48e3c7e300f8

def z666 : W := mkw 0x89de012e034e8140 0x2277804b80d3a050 0xe5fe000e03ff8000 0xf97f800380ffe000

def z667 : W := mkw 0x00de4c366f7faf0d 0x0037930d9bdfebc3 0xf7fffc7fffffff1f 0xfdffff1fffffffc7

def z668 : W := mkw 0x00004c0068212809 0x000013001a084a02 0x0000dc00e0000002 0x0000370038000000

def z669 : W := mkw 0x184c310810000000 0x06130c4204000000 0x0000000000000000 0x0000000000000000

def z670 : W := mkw 0x7cfffe64cbeb7800 0x1f3fff9932fade00 0xf5fffc70e3fffc02 0xfd7fff1c38ffff00

def z671 : W := mkw 0x0569218911885070 0x815a48624462141c 0x0fe10381038063fc 0xc3f840e040e018ff

def z672 : W := mkw 0x8b960276035e83c0 0x22e5809d80d7a0f0 0xe916007003ff83e0 0xfa45801c00ffe0f8

def z673 : W := mkw 0x83024c366f7fafcd 0x20c0930d9bdfebf3 0xff1ffc7fffffffff 0xffc7ff1fffffffff

def z674 : W := mkw 0xedfff52e03eff940 0x3b7ffd4b80fbfe50 0xf5fffc0e03fffc00 0xfd7fff0380ffff00

def z675 : W := mkw 0x2292ce76ee75af8d 0x48a4b39dbb9d6be3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z676 : W := mkw 0x0421208114805434 0x810848204520150d 0x1fe123811f807ffd 0xc7f848e047e01fff

def z677 : W := mkw 0x6421fc006ca17c0d 0x19087f001b285f03 0x1001fc01fc007c1f 0x04007f007f001f07

def z678 : W := mkw 0x0021208110000000 0x0008482044000000 0x000120011c000001 0x0000480047000000

def z679 : W := mkw 0x084e012c00000000 0x0213804b00000000 0x000e000e00000000 0x0003800380000000

def z680 : W := mkw 0x0002003604148704 0x0000800d810521c1 0xf71f207f1c7fff1d 0xbdc7c81fc71fffc7

def z681 : W := mkw 0x20b1c2c182e06000 0x082c70b060b81800 0x87f1c3f1e3f06002 0xe1fc70fc78fc1800

def z682 : W := mkw 0x64b1c40003eb7800 0x192c710000fade00 0xf5f1c00003fffc00 0xfd7c700000ffff00

def z683 : W := mkw 0x02b182d182500280 0x00ac60b4609400a0 0x8ff1c3f1e3f003e2 0xe3fc70fc78fc00f8

def z684 : W := mkw 0x20fdc00003ea6000 0x083f700000fa9800 0xe5ffc00003ffe000 0xf97ff00000fff800

def z685 : W := mkw 0x7cffffffffffff0d 0x1f3fffffffffffc3 0xf7ffffffffffff1f 0xfdffffffffffffc7

def z686 : W := mkw 0x2421e081b4a0743c 0xc90878206d281d0f 0x1001e001fc007c1f 0x040078007f001f07

def z687 : W := mkw 0x0448200001081000 0x0112080000420400 0x50082000000c1c00 0x1402080000030700

def z688 : W := mkw 0x02000010201002b8 0x40800004080400ae 0x08000000000003fc 0x02000000000000ff

def z689 : W := mkw 0x3ab3cbfdfaf062b8 0x4eacf2ff7ebc18ae 0x8ff1c3fffff063ff 0xe3fc70fffffc18ff

def z690 : W := mkw 0xefffb37e03ded3c0 0x3bffecdf80f7b4f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z691 : W := mkw 0x22b182d182d042b0 0x48ac60b460b410ac 0x8ff003f003f003e0 0xe3fc00fc00fc00f8

def z692 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0x1201fc7ffc007f1f 0x04807f1fff001fc7

def z693 : W := mkw 0x18fdbbc9d8000000 0x063f6ef276000000 0x00e1ff81fc000003 0x00387fe07f000000

def z694 : W := mkw 0x22b3c2f7a2f4e3b8 0x48acf0bde8bd38ee 0xefffc3ffe3ffe3fe 0xfbfff0fff8fff8ff

def z695 : W := mkw 0x26f9e2d1a3f872b8 0x49be78b468fe1cae 0xdff9e3f1e3fc7ffe 0xf7fe78fc78ff1fff

def z696 : W := mkw 0x8fff6fff7ffffffd 0xa3ffdbffdfffffff 0xffffffffffffffff 0xffffffffffffffff

def z697 : W := mkw 0x05000002058c5574 0x814000008163155d 0x5f09200f1f8c7ffd 0xd7c24803c7e31fff

def z698 : W := mkw 0x2221c091a2f062b8 0x4888702468bc18ae 0x8901c001e3f063fe 0xe240700078fc18ff

def z699 : W := mkw 0x9fffbbffdfded7f4 0xa7ffeefff7f7b5fd 0xffffffffffffffff 0xffffffffffffffff

def z700 : W := mkw 0x08de4f7e6c35af0d 0x023793df9b0d6bc3 0xf7fffffffc7fff1f 0xbdffffffff1fffc7

def z701 : W := mkw 0x78ffffedda632800 0x1e3ffffb7698ca00 0xa6fffffffc738003 0x29bfffffff1ce000

def z702 : W := mkw 0x00b1c2d1a0302208 0x002c70b4680c0882 0x87f1c3f1e070631e 0xa1fc70fc781c18c7

def z703 : W := mkw 0x8bde036e034e81c0 0x22f780db80d3a070 0x68ee038e038f80e0 0x5a3b80e380e3e038

def z704 : W := mkw 0x000244362435af0d 0x0000910d890d6bc3 0xf71e007e007fff1c 0xbdc7801f801fffc7

def z705 : W := mkw 0xe700441203fffbc0 0x39c0110480fffef0 0xf900000003ffffe0 0xfe40000000fffff8

def z706 : W := mkw 0x0569210a018c5140 0x015a484280631450 0x5fe9238e038c7fe0 0xd7fa48e380e31ff8

def z707 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x5fffff8f1f8c7ffd 0xd7ffffe3c7e31fff

def z708 : W := mkw 0x18ffb92c58000000 0x063fee4b16000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z709 : W := mkw 0x2021c481a4a16c3d 0x4808712069285b0f 0x1001c001e0007c1e 0x0400700078001f07

def z710 : W := mkw 0x8eb722f516d2d6b4 0xa3adc8bd45b4b5ad 0xb01720711c73fc1d 0x2c05c81c471cff07

def z711 : W := mkw 0x9bde937e835e83c0 0x26f7a4dfa0d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z712 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x1ae1238f1f807ffd 0x46b848e3c7e01fff

def z713 : W := mkw 0x1802093e7c14870d 0x0600824f9f0521c3 0x0200007ffc00031f 0x0080001fff0000c7

def z714 : W := mkw 0x83dc011a035e83c0 0x20f7004680d7a0f0 0xeffe038e03ff83e0 0xfbff80e380ffe0f8

def z715 : W := mkw 0x08960a6448000000 0x0225829912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z716 : W := mkw 0x0148010a034e0140 0x0052004280d38050 0xefe8038e03ff83e0 0xfbfa00e380ffe0f8

def z717 : W := mkw 0x8bdc035a035e83c0 0x22f700d680d7a0f0 0xefe8038e03ff83e0 0xfbfa00e380ffe0f8

def z718 : W := mkw 0x0548010a058c5574 0x815200428163155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z719 : W := mkw 0x0469218911885030 0x011a48624462140c 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z720 : W := mkw 0x464c36d1a11b1ab8 0x51930db46846c6ae 0x7a0e3ff1e00f9ffe 0x1e838ffc7803e7ff

def z721 : W := mkw 0x64ffb8366fded70d 0x193fee0d9bf7b5c3 0x02e0007fff80031f 0x40b8001fffe000c7

def z722 : W := mkw 0x220044122675af8d 0x48801104899d6be3 0xf1000000007fff1c 0xbc400000001fffc7

def z723 : W := mkw 0x08ff2bed58000000 0x023fcafb56000000 0x06fffffffc000003 0x01bfffffff000000

def z724 : W := mkw 0x444c7400012b3800 0x11131d00004ace00 0xf01efc00007f9c00 0x3c07bf00001fe700

def z725 : W := mkw 0x22b1c6d1a2f16ab8 0x48ac71b468bc5aae 0xaff7dff1e3f3e3fe 0xebfdf7fc78fcf8ff

def z726 : W := mkw 0x0002082448000000 0x0000820912000000 0x0201fc7ffc000003 0x00807f1fff000000

def z727 : W := mkw 0x8bdc4f486f6b2ccd 0x22f713d21bdacb33 0x18e1ff81ff807cff 0x46387fe07fe01f3f

def z728 : W := mkw 0x3a4e793c7af062b8 0x4e939e4f1ebc18ae 0x890e3c0e1ff063fd 0xe2438f0387fc18ff

def z729 : W := mkw 0x18969a64c8000000 0x0625a69932000000 0x001efc7efc000003 0x0007bf1fbf000000

def z730 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xffffffffffffffff 0xffffffffffffffff

def z731 : W := mkw 0x6021d481a0a16838 0x5808752068285a0e 0x0001dc01e000601e 0x0000770078001807

def z732 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0xe7fffffffc7f8003 0xb9ffffffff1fe000

def z733 : W := mkw 0x644c740003eb7800 0x19131d0000fade00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z734 : W := mkw 0x83900252035e83c0 0x20e4009480d7a0f0 0xe9e0038003ff83e0 0xfa7800e000ffe0f8

def z735 : W := mkw 0x2221c2d1a0b062b8 0x488870b4682c18ae 0x0fe1c3f1e38063fe 0xc3f870fc78e018ff

def z736 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf01efc00007f9c00 0x3c07bf00001fe700

def z737 : W := mkw 0x002388a5c8000000 0x0008e22972000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z738 : W := mkw 0x894e013e011e8340 0x2253804f8047a0d0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z739 : W := mkw 0x0292027402508280 0x00a4809d009420a0 0xaff603f003f383e0 0xebfd80fc00fce0f8

def z740 : W := mkw 0x8a96027402528280 0x22a5809d0094a0a0 0xa8f603f003f380e0 0x6a3d80fc00fce038

def z741 : W := mkw 0x002102c180804030 0x000840b06020100c 0x0fe103f1e38063fe 0xc3f840fc78e018ff

def z742 : W := mkw 0x0000000204040504 0x0000000081010141 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z743 : W := mkw 0x62b5d6d1a2f36ab8 0x58ad75b468bcdaae 0xfffffff1e3fffffe 0xfffffffc78ffffff

def z744 : W := mkw 0x1dffbbedd9885070 0x877feefb7662141c 0x0fffffffff8063ff 0xc3ffffffffe018ff

def z745 : W := mkw 0x27d8e35ab77c37cc 0xc9f638d6addf0df3 0xd018e07efc7c1c03 0x3406381fbf1f0700

def z746 : W := mkw 0x9321b893db5e83c0 0x24c86e24f6d7a0f0 0xe901fc01ffff83e3 0xfa407f007fffe0f8

def z747 : W := mkw 0x19020bfffc14877d 0x864082ffff0521df 0x0a0003fffc0003ff 0x028000ffff0000ff

def z748 : W := mkw 0x0069658910212800 0x001a596244084a00 0xf7ffff8f1c7ffc01 0xbdffffe3c71fff00

def z749 : W := mkw 0x8bde0b7e4b5e83c0 0x22f782df92d7a0f0 0xeffedffee3ff83e2 0xfbffb7ffb8ffe0f8

def z750 : W := mkw 0x8bde0b7e4b5e83c0 0x22f782df92d7a0f0 0xeffe3ffe1fff83e1 0xfbff8fff87ffe0f8

def z751 : W := mkw 0x020044122435afbd 0x40801104890d6bef 0xf9000000007ffffc 0xbe400000001fffff

def z752 : W := mkw 0x8b92037e035e83c0 0x22e480df80d7a0f0 0xeff003fe03ff83e0 0xfbfc00ff80ffe0f8

def z753 : W := mkw 0x22b38af7eed4c7bd 0x48ace2bdfbb531ef 0x0ae003ffff8003ff 0x42b800ffffe000ff

def z754 : W := mkw 0x056b6dbd79b9fa79 0x815adb6f5e6e7e9e 0xa8f6dff0e3f380e2 0x6a3db7fc38fce038

def z755 : W := mkw 0x8bdc475a277fafcd 0x22f711d689dfebf3 0xf9e0038003fffffc 0xfe7800e000ffffff

def z756 : W := mkw 0x6cfdf74803eb7800 0x1b3f7dd200fade00 0xf5ffff8003fffc00 0xfd7fffe000ffff00

def z757 : W := mkw 0x7dfdb3c993ca5070 0x9f7f6cf264f2941c 0x08e00380038000e0 0x423800e000e00038

def z758 : W := mkw 0x2290c250a2f062b8 0x48a4309428bc18ae 0x8ff0c3f0e3f063fe 0xe3fc30fc38fc18ff

def z759 : W := mkw 0x64fdf64083eb7800 0x193f7d9020fade00 0xf5fffc70e3fffc02 0xfd7fff1c38ffff00

def z760 : W := mkw 0x64fdf6c183eb7830 0x193f7db060fade0c 0xfffffff1e3fffffe 0xfffffffc78ffffff

def z761 : W := mkw 0x2090c40002612800 0x0824310000984a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z762 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x001ffc7ffc000003 0x0007ff1fff000000

def z763 : W := mkw 0x22b1c6d1a2f1eab9 0x48ac71b468bc7aae 0xaff1c3f1e3f3e3fe 0xebfc70fc78fcf8ff

def z764 : W := mkw 0x0400441224b5ff3d 0x81001104892d7fcf 0xf1000000007fff1c 0xbc400000001fffc7

def z765 : W := mkw 0x01dc0108034a0040 0x0077004200d28010 0xedfe038003ff80e0 0xfb7f80e000ffe038

def z766 : W := mkw 0x7dfdf7c993eb7870 0x9f7f7df264fade1c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z767 : W := mkw 0x64fdf48103eb7830 0x193f7d2040fade0c 0xf5fffc0103fffc1c 0xfd7fff0040ffff07

def z768 : W := mkw 0x18ffbbedd9080000 0x063feefb76420000 0x47ffffffff8c0003 0xd1ffffffffe30000

def z769 : W := mkw 0x0169218b150c0544 0x005a4862c5430151 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z770 : W := mkw 0x22b1c6d1a2f16ab8 0x48ac71b468bc5aae 0xfff1c3f1e3fffffe 0xfffc70fc78ffffff

def z771 : W := mkw 0x0569a18b958c5574 0x815a6862e563155d 0x5fe9e38fff8c7fff 0xd7fa78e3ffe31fff

def z772 : W := mkw 0x7c024feddbeb7800 0x1f0093fb76fade00 0xf30003fffffffc03 0xfcc000ffffffff00

def z773 : W := mkw 0x65fdf58913eb7870 0x997f7d6244fade1c 0xffffff8f1ffffce1 0xffffffe3c7ffff38

def z774 : W := mkw 0x64fdf48183eb7830 0x593f7d2060fade0c 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z775 : W := mkw 0x010208366c14877d 0x8040820d9b0521df 0x0a00007ffc0003ff 0x0280001fff0000ff

def z776 : W := mkw 0x6421f481b4a17c3c 0xd9087d206d285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z777 : W := mkw 0x054a292e5d0c1544 0x81528a4b97430551 0x500e3c0e1c0c1c01 0x14038f0387030700

def z778 : W := mkw 0x8ade037c02528280 0x22b780df0094a0a0 0xaffe03fe03f383e0 0xebff80ff80fce0f8

def z779 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf1ee3c0003fffc00 0xfc7b8f0000ffff00

def z780 : W := mkw 0x83000012035e83c0 0x20c0000480d7a0f0 0xefe0038003ff83e0 0xfbf800e000ffe0f8

def z781 : W := mkw 0x1affbbedda400080 0x06bfeefb76900020 0x0effffffff8000e3 0x43bfffffffe00038

def z782 : W := mkw 0x9fde3b7e5f5e97c4 0xa7f78edf97d7a5f1 0xfffe3ffe1fff9fe1 0xffff8fff87ffe7f8

def z783 : W := mkw 0x6194d58b16672d74 0x98653562c599cb5d 0xaa16df8f1c7383fd 0x2a85b7e3c71ce0ff

def z784 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xffff23fe03ffffe0 0xffffc8ff80fffff8

def z785 : W := mkw 0x184e3bedd8000000 0x06138efb76000000 0x061ffffffc000003 0x0187ffffff000000

def z786 : W := mkw 0xfffdf7c993eb78c0 0x3fff7df264fade30 0xfdffff8003fffce0 0xff7fffe000ffff38

def z787 : W := mkw 0xaa96ce74ea73aa89 0x6aa5b39d3a9ceaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z788 : W := mkw 0x1d969a66cd8c5574 0x8765a699b363155d 0x5916dc70e38c7ffe 0xd645b71c38e31fff

def z789 : W := mkw 0x8b4a037e011c83c0 0x22d280df804720f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z790 : W := mkw 0x8bdc0358035a02c0 0x22f700d600d680b0 0xeffe03f003ff83e0 0xfbff80fc00ffe0f8

def z791 : W := mkw 0x64fdf40000a17800 0x193f7d0000285e00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z792 : W := mkw 0x1dffbbedd9885070 0x877feefb7662141c 0x5fffffffff8c7ce3 0xd7ffffffffe31f38

def z793 : W := mkw 0x646d740003eb7800 0x191b5d0000fade00 0xf5ef3c0003fffc00 0xfd7bcf0000ffff00

def z794 : W := mkw 0xa96fc1afa1aee178 0x6a5bf06be86bb85e 0x600fc00fe00fe01e 0x1803f003f803f807

def z795 : W := mkw 0x19ffbbedd8000070 0x867feefb7600001c 0x0efffffffc0000e3 0x03bfffffff000038

def z796 : W := mkw 0x0290025202548380 0x00a40094809520e0 0xeff003f003ff83e0 0xfbfc00fc00ffe0f8

def z797 : W := mkw 0x0000440020212808 0x0000110008084a02 0xf51ffc01e07ffc1e 0xbd47ff00781fff07

def z798 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xe9f603f003ff83e0 0xfa7d80fc00ffe0f8

def z799 : W := mkw 0x64fdf481a3eb7838 0x593f7d2068fade0e 0xffffff81e3fffffe 0xffffffe078ffffff

def z800 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8af0c3f1e3f003fe 0x62bc30fc78fc00ff

def z801 : W := mkw 0x60fdf40002632800 0x183f7d000098ca00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z802 : W := mkw 0x20fdc40003eb6800 0x083f710000fada00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z803 : W := mkw 0x8bde037e235e83c8 0x22f780df88d7a0f2 0xeffe03ffe3ff83fe 0xfbff80fff8ffe0ff

def z804 : W := mkw 0x022102d1a09042b8 0x408840b4682410ae 0x0ae003f1e38003fe 0x42b800fc78e000ff

def z805 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf71ffc01007fff1c 0xbdc7ff00401fffc7

def z806 : W := mkw 0x0002082448000000 0x0000820912000000 0xe71ffc7ffc7f8003 0xb9c7ff1fff1fe000

def z807 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf0fefc0003ff9c00 0x7c3fbf0000ffe700

def z808 : W := mkw 0x18fdf7dbb435af0d 0x063f7df6ed0d6bc3 0xf1e00380007fff1c 0xbc7800e0001fffc7

def z809 : W := mkw 0x9bde3b7e5b5e83c0 0x26f78edf96d7a0f0 0xefffffffffff83e3 0xfbffffffffffe0f8

def z810 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xeffffffe03ff83e0 0xfbffffff80ffe0f8

def z811 : W := mkw 0x02924e746a71aa89 0x00a4939d1a9c6aa2 0xa016dc70e0738002 0x2805b71c381ce000

def z812 : W := mkw 0x2290c250a2702288 0x48a43094289c08a2 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z813 : W := mkw 0x6600441227ffffbd 0x5980110489ffffef 0xf900000003fffffc 0xfe40000000ffffff

def z814 : W := mkw 0x0421208314845534 0x81084820c521154d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z815 : W := mkw 0x894e092e4d0e8545 0x2253824b9343a151 0x600e000e1c0f8001 0x180380038703e000

def z816 : W := mkw 0x054a292e5d0c9545 0x81528a4b97432551 0x5008200e1c0c1c01 0x1402080387030700

def z817 : W := mkw 0x66b1f6d1a2f17ab8 0x59ac7db468bc5eae 0xfffffff1e3fffffe 0xfffffffc78ffffff

def z818 : W := mkw 0x0521018b158c5574 0x81484062c563155d 0x5fe1038f1f8c7ffd 0xd7f840e3c7e31fff

def z819 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8ffffff1e3f063fe 0xe3fffffc78fc18ff

def z820 : W := mkw 0x9bde0b7e5b5e83c0 0x26f782df96d7a0f0 0xeffe03fe1fff83e1 0xfbff80ff87ffe0f8

def z821 : W := mkw 0x004c4400012b2800 0x00131100004aca00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z822 : W := mkw 0x22b1c6d1a2f16ab8 0x48ac71b468bc5aae 0x9ff1fff1e3f07ffe 0xe7fc7ffc78fc1fff

def z823 : W := mkw 0x83024c366c35afcd 0x20c0930d9b0d6bf3 0xff1ffc7ffc7fffff 0xbfc7ff1fff1fffff

def z824 : W := mkw 0xa300441227ffeffd 0x68c0110489fffbff 0xf900000003fffffc 0xfe40000000ffffff

def z825 : W := mkw 0x18ffbb6cd8000000 0x063feedb36000000 0x04fffc7efc000003 0x013fff1fbf000000

def z826 : W := mkw 0x8bde037c035a82c0 0x22f780df00d6a0b0 0xedfe03f003ff80e0 0xfb7f80fc00ffe038

def z827 : W := mkw 0x64ffb8244bca5000 0x193fee0912f29400 0x06fffc7fff800003 0x41bfff1fffe00000

def z828 : W := mkw 0x22b182d1a2d042b8 0x48ac60b468b410ae 0x0ef1c3f1e38003fe 0x43bc70fc78e000ff

def z829 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf7fffc71e3fffc02 0xfdffff1c78ffff00

def z830 : W := mkw 0x0048440001292800 0x00121100004a4a00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z831 : W := mkw 0x66b5f6d1a2f37ab8 0x59ad7db468bcdeae 0xbff7fff1e3f3fffe 0xeffdfffc78fcffff

def z832 : W := mkw 0x22b1f2d1a2f062b8 0x48ac7cb468bc18ae 0x8ff1fff1e3f063fe 0xe3fc7ffc78fc18ff

def z833 : W := mkw 0x02b142d122f062b8 0x00ac50b448bc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z834 : W := mkw 0x0148010a010c0140 0x0052004280430050 0xeffe038e03ff83e0 0xfbff80e380ffe0f8

def z835 : W := mkw 0x0102093e7c14874d 0x8040824f9f0521d3 0x0200007ffc00031f 0x0080001fff0000c7

def z836 : W := mkw 0x18b38bedd8000000 0x062ce2fb76000000 0x06fffffffc000003 0x01bfffffff000000

def z837 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x00fefffefc000003 0x003fbfffbf000000

def z838 : W := mkw 0x0421648134a17c3d 0x810859204d285f0f 0x100120011c007c1d 0x0400480047001f07

def z839 : W := mkw 0x8bde037e075e87c4 0x22f780df81d7a1f1 0xfffe23fe1fff9fe1 0xffff88ff87ffe7f8

def z840 : W := mkw 0x6421f48100a17830 0x19087d2040285e0c 0x1001fc0100007c1c 0x04007f0040001f07

def z841 : W := mkw 0x89de012e034e8140 0x2277804b80d3a050 0xeffe038e03ff83e0 0xfbff80e380ffe0f8

def z842 : W := mkw 0x64dcf400036b3800 0x19373d0000dace00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z843 : W := mkw 0x64fdf48113eb7800 0x193f7d2044fade00 0xf5fffc011ffffc01 0xfd7fff0047ffff00

def z844 : W := mkw 0x9bdebb7edb5e83c0 0x26f7aedfb6d7a0f0 0xeffefffeffff83e3 0xfbffbfffbfffe0f8

def z845 : W := mkw 0x8bdc0348034a00c0 0x22f700d200d28030 0xe9e0038003ff80e0 0xfa7800e000ffe038

def z846 : W := mkw 0x0569659b35bdff7d 0x815a5966cd6f7fdf 0xf9e0038003fffffc 0xfe7800e000ffffff

def z847 : W := mkw 0x000209ad58000000 0x0000826b56000000 0x061ffffffc000003 0x0187ffffff000000

def z848 : W := mkw 0x229042d1a2f062b8 0x48a410b468bc18ae 0x8ff003f1e3f063fe 0xe3fc00fc78fc18ff

def z849 : W := mkw 0x0021008100804030 0x000840204020100c 0x0ff1c3f1e38063fe 0xc3fc70fc78e018ff

def z850 : W := mkw 0x0421648114a17c34 0x8108592045285f0d 0x1001fc011c007c1d 0x04007f0047001f07

def z851 : W := mkw 0x7421fc81dca17c34 0x9d087f2077285f0d 0x1001fc01fc007c1f 0x04007f007f001f07

def z852 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0xdff9e3f1e3fc7ffe 0xf7fe78fc78ff1fff

def z853 : W := mkw 0x60b5d40002e36800 0x182d750000b8da00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z854 : W := mkw 0x1806182448000000 0x0601860912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z855 : W := mkw 0x1cffbbedd9081000 0x073feefb76420400 0x56fffffffc0c1c03 0x15bfffffff030700

def z856 : W := mkw 0x0090440002612800 0x0024110000984a00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z857 : W := mkw 0x04fd640003eb7800 0x013f590000fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z858 : W := mkw 0x09de036e034e0140 0x027780db80d38050 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z859 : W := mkw 0x000208b7ec14873d 0x4000822dfb0521cf 0x0200007ffc00031f 0x0080001fff0000c7

def z860 : W := mkw 0x2000440002e16800 0x0800110000b85a00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z861 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x89f0c3f0e3f063fe 0xe27c30fc38fc18ff

def z862 : W := mkw 0x8bde037e275e87cd 0x22f780df89d7a1f3 0xeffe03fe03ff83fc 0xfbff80ff80ffe0ff

def z863 : W := mkw 0x8bde0b7e6b5e83c9 0x22f782df9ad7a0f2 0xeffe03fee3ff83e2 0xfbff80ffb8ffe0f8

def z864 : W := mkw 0x64fdf400036b3800 0x193f7d0000dace00 0xf4fffc00007f9c00 0x3d3fff00001fe700

def z865 : W := mkw 0x00214c816ca16c3d 0x000853205b285b0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z866 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8ff9e3fffff063ff 0xe3fe78fffffc18ff

def z867 : W := mkw 0x8bde0b7e4b5e83c0 0x22f782df92d7a0f0 0xeffe03ffffff83e3 0xfbff80ffffffe0f8

def z868 : W := mkw 0x444c7400012b3800 0x11131d00004ace00 0xf10e3c00007ffc00 0xbc438f00001fff00

def z869 : W := mkw 0x26b1e2d1b2f072b8 0xc9ac78b46cbc1cae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z870 : W := mkw 0x9bffbbeddb4a00c0 0x26ffeefb76d28030 0xefffffffffff80e3 0xfbffffffffffe038

def z871 : W := mkw 0x02020a766c14878d 0x0080829d9b0521e3 0x0a0003fffc0003ff 0x028000ffff0000ff

def z872 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xefff23ff1fff83e1 0xfbffc8ffc7ffe0f8

def z873 : W := mkw 0x64fdf50813eb7800 0x193f7d4204fade00 0xf5fffc0e1ffffc01 0xfd7fff0387ffff00

def z874 : W := mkw 0x0521218b14845574 0x81484862c521155d 0x1fe1238f1f807ffd 0xc7f848e3c7e01fff

def z875 : W := mkw 0x2023c8b7ecb4e73d 0x4808f22dfb2d39cf 0x0201c07ffc00631f 0x0080701fff0018c7

def z876 : W := mkw 0x0400441225bdff0d 0x01001104896f7fc3 0xf100000003ffff1c 0xfc40000000ffffc7

def z877 : W := mkw 0x64fdf48103eb7830 0x193f7d2040fade0c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z878 : W := mkw 0xbbffbbeddbca40f0 0x6effeefb76f2903c 0x0effffffff8000e3 0x43bfffffffe00038

def z879 : W := mkw 0xef23f77e00b5fbc0 0x3bc8fddf802d7ef0 0x1a01fffe00007fe0 0x06807fff80001ff8

def z880 : W := mkw 0x66fdf6c183eb78b0 0x59bf7db060fade2c 0xfffffff1e3fffce2 0xfffffffc78ffff38

def z881 : W := mkw 0x22b1c6c182e168b0 0x48ac71b060b85a2c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z882 : W := mkw 0x00ffbae5c8000000 0x003feeb972000000 0x06fffffffc000003 0x01bfffffff000000

def z883 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x0ae1c3f1e38063fe 0x42b870fc78e018ff

def z884 : W := mkw 0x1023b8a5d8000000 0x0408ee2976000000 0x0201fc7ffc000003 0x00807f1fff000000

def z885 : W := mkw 0x004e382448000000 0x00138e0912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z886 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x5be0038f1f8c7ffd 0xd6f800e3c7e31fff

def z887 : W := mkw 0x056d318b158c5574 0x815b4c62c563155d 0x5fef3f8f1f8c7ffd 0xd7fbcfe3c7e31fff

def z888 : W := mkw 0x8bdc035a035e83c0 0x22f700d680d7a0f0 0xedfe038003ff83e0 0xfb7f80e000ffe0f8

def z889 : W := mkw 0x08ffbb6c48000000 0x023feedb12000000 0x06fffffffc000003 0x01bfffffff000000

def z890 : W := mkw 0x64dcf40003eb7800 0x19373d0000fade00 0xf11efc0003fffc00 0xfc47bf0000ffff00

def z891 : W := mkw 0x8b960276035e83c0 0x22e5809d80d7a0f0 0xeff603f003ff83e0 0xfbfd80fc00ffe0f8

def z892 : W := mkw 0x6494d40003eb7800 0x1925350000fade00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z893 : W := mkw 0x6094d40002632800 0x182535000098ca00 0xf116dc00007ffc00 0xbc45b700001fff00

def z894 : W := mkw 0x006b29bf7c14870d 0x001aca6fdf0521c3 0x06e923fffc00031f 0x01ba48ffff0000c7

def z895 : W := mkw 0x64fdf50803eb7800 0x193f7d4200fade00 0xf7ffff8e03fffc00 0xfdffffe380ffff00

def z896 : W := mkw 0x00024c3468312a08 0x0000930d1a0c4a82 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z897 : W := mkw 0x2700441227fdfffd 0xc9c0110489ff7fff 0xf900000003fffffc 0xfe40000000ffffff

def z898 : W := mkw 0x22b1c6d3a6f5efbd 0x48ac71b4e9bd7bef 0xf9e0038003fffffc 0xfe7800e000ffffff

def z899 : W := mkw 0x44004400012b3800 0x11001100004ace00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z900 : W := mkw 0x64dc440003eb7800 0x1937110000fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z901 : W := mkw 0x00020af7ec14870d 0x000082bdfb0521c3 0x020003fffc00031f 0x008000ffff0000c7

def z902 : W := mkw 0x100208a5d8000000 0x0400822976000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z903 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0x8be003f1e3f063fe 0xe2f800fc78fc18ff

def z904 : W := mkw 0x9b020bffdc1487f4 0xa6c082fff70521fd 0x0a0003fffc0003ff 0x028000ffff0000ff

def z905 : W := mkw 0x7effbbeddbca50b0 0x5fbfeefb76f2942c 0x0effffffff8000e3 0x43bfffffffe00038

def z906 : W := mkw 0x6421f40003eb7800 0x19087d0000fade00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z907 : W := mkw 0x8bde037e075e87c4 0x22f780df81d7a1f1 0xeffe03ff1fff83fd 0xfbff80ffc7ffe0ff

def z908 : W := mkw 0x444c3400010b1800 0x11130d000042c600 0xf51e3c00007f9c00 0xbd478f00001fe700

def z909 : W := mkw 0x0169018b058c4574 0x005a4062c163115d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z910 : W := mkw 0x6469640003eb7800 0x191a590000fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z911 : W := mkw 0x8fde237e035e93c0 0x23f788df80d7a4f0 0xfffe23fe03ff9fe0 0xffff88ff80ffe7f8

def z912 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf51e0000007fff1c 0xbd478000001fffc7

def z913 : W := mkw 0x8700441227fffffd 0xa1c0110489ffffff 0xf900000003fffffc 0xfe40000000ffffff

def z914 : W := mkw 0x2021c091a0b06238 0x48087024682c188e 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z915 : W := mkw 0x10ffb8a5d8000000 0x043fee2976000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z916 : W := mkw 0x3affbbeddac040b0 0x4ebfeefb76b0102c 0x0fffffffff8063ff 0xc3ffffffffe018ff

def z917 : W := mkw 0x8bdc034a034e01c0 0x22f700d280d38070 0xeffe038e03ff83e0 0xfbff80e380ffe0f8

def z918 : W := mkw 0x100208b7fc14870d 0x0400822dff0521c3 0x0200007ffc00031f 0x0080001fff0000c7

def z919 : W := mkw 0x38ffbbedd8804030 0x4e3feefb7620100c 0x06fffffffc000003 0x01bfffffff000000

def z920 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x02e1fffffc000003 0x00b87fffff000000

def z921 : W := mkw 0x8bde0b7e6f5e87cd 0x22f782df9bd7a1f3 0x0ae003ffff8003ff 0x42b800ffffe000ff

def z922 : W := mkw 0x02b102d1a2d042b8 0x40ac40b468b410ae 0x8ff103f1e3f063fe 0xe3fc40fc78fc18ff

def z923 : W := mkw 0x66fdf64083eb7880 0x59bf7d9020fade20 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z924 : W := mkw 0x8902093e6c14874d 0x2240824f9b0521d3 0x0200007ffc00031f 0x0080001fff0000c7

def z925 : W := mkw 0x0021009120904238 0x000840244824108e 0x0fe103f1e38063fe 0xc3f840fc78e018ff

def z926 : W := mkw 0x02020a76ec14878d 0x4080829dbb0521e3 0x0200007ffc00031f 0x0080001fff0000c7

def z927 : W := mkw 0x00004400036b2800 0x0000110000daca00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z928 : W := mkw 0x64b5f40003eb7800 0x192d7d0000fade00 0xf117fc0003fffc00 0xfc45ff0000ffff00

def z929 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xaaf603fe03f383e0 0x6abd80ff80fce0f8

def z930 : W := mkw 0x22b1e2d1b2f062b8 0x48ac78b46cbc18ae 0x8ff1e3f1fff063ff 0xe3fc78fc7ffc18ff

def z931 : W := mkw 0x6421fc817ca17c3d 0x99087f205f285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z932 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0x1000000000007f1c 0x0400000000001fc7

def z933 : W := mkw 0x0094440002632800 0x002511000098ca00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z934 : W := mkw 0x00024c264c252d04 0x0000930993094b41 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z935 : W := mkw 0x18029bedd8000000 0x0600a6fb76000000 0x0200dffffc000003 0x008037ffff000000

def z936 : W := mkw 0x2421ec81fca17c3d 0xc9087b207f285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z937 : W := mkw 0x646df40001ab7800 0x191b7d00006ade00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z938 : W := mkw 0x64fdf7c993eb7800 0x193f7df264fade00 0xf7fffffffffffc03 0xfdffffffffffff00

def z939 : W := mkw 0x18b79bedd8000000 0x062de6fb76000000 0x06f7dffffc000003 0x01bdf7ffff000000

def z940 : W := mkw 0x2221409122f062b8 0x4888502448bc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z941 : W := mkw 0xabde837e835e83c0 0x6af7a0dfa0d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z942 : W := mkw 0xeffdf7c983eb78f0 0x7bff7df260fade3c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z943 : W := mkw 0x18020bedd8000000 0x060082fb76000000 0x0201fffffc000003 0x00807fffff000000

def z944 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf1f6dc0003fffc00 0xfc7db70000ffff00

def z945 : W := mkw 0x65fdf50813eb7840 0x997f7d4204fade10 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z946 : W := mkw 0x8bde036c034a00c0 0x22f780db00d28030 0xeffe03fe03ff80e0 0xfbff80ff80ffe038

def z947 : W := mkw 0x00b38af7ec14870d 0x002ce2bdfb0521c3 0x06f1c3fffc00031f 0x01bc70ffff0000c7

def z948 : W := mkw 0x6500441227ffff7d 0x9940110489ffffdf 0xf900000003fffffc 0xfe40000000ffffff

def z949 : W := mkw 0x8bde036e034e81c0 0x22f780db80d3a070 0xedfe038e03ff80e0 0xfb7f80e380ffe038

def z950 : W := mkw 0x64fdf48103eb7800 0x193f7d2040fade00 0xf7ffff8103fffc00 0xfdffffe040ffff00

def z951 : W := mkw 0x1cffbbedd9885030 0x073feefb7662140c 0x5fffffffff8c7fff 0xd7ffffffffe31fff

def z952 : W := mkw 0x186f39ad58000000 0x061bce6b56000000 0x06fffffffc000003 0x01bfffffff000000

def z953 : W := mkw 0x24f9e40003e97800 0x093e790000fa5e00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z954 : W := mkw 0x8bde0b7e4f5e87c5 0x22f782df93d7a1f1 0xeffe03fe1fff83e1 0xfbff80ff87ffe0f8

def z955 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0701007ffc00631f 0x81c0401fff0018c7

def z956 : W := mkw 0x3fffbbeddbc850f0 0xcfffeefb76f2143c 0x0effffffff8000e3 0x43bfffffffe00038

def z957 : W := mkw 0x00fdb3c990000000 0x003f6cf264000000 0x06fffffffc000003 0x01bfffffff000000

def z958 : W := mkw 0x0290025022500288 0x00a40094089400a2 0x8ff003f1e3f003fe 0xe3fc00fc78fc00ff

def z959 : W := mkw 0x6400440000a17800 0x1900110000285e00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z960 : W := mkw 0x18ffbbedda400000 0x063feefb76900000 0x87fffffffff00003 0xe1fffffffffc0000

def z961 : W := mkw 0x6094d40002632800 0x182535000098ca00 0xf01efc00007f9c00 0x3c07bf00001fe700

def z962 : W := mkw 0x0569658911a97870 0x815a5962446a5e1c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z963 : W := mkw 0x04fdf40001a97800 0x013f7d00006a5e00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z964 : W := mkw 0x03dc035a035e03c0 0x00f700d680d780f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z965 : W := mkw 0x08020b6c48000000 0x020082db12000000 0x061ffffffc000003 0x0187ffffff000000

def z966 : W := mkw 0x9b020bfffc1487cd 0x26c082ffff0521f3 0x0a0003fffc0003ff 0x028000ffff0000ff

def z967 : W := mkw 0x99ffbbedd90a0040 0x267feefb76428010 0x06fffffffc000003 0x01bfffffff000000

def z968 : W := mkw 0x1cffbbeddbca5000 0x073feefb76f29400 0xf7fffffffffffc03 0xfdffffffffffff00

def z969 : W := mkw 0x74fdf48193eb7800 0x1d3f7d2064fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z970 : W := mkw 0x66b1f2d1a2f072b8 0x59ac7cb468bc1cae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z971 : W := mkw 0x64fdf64003eb7800 0x193f7d9000fade00 0xf7fffff003fffc00 0xfdfffffc00ffff00

def z972 : W := mkw 0x6421f48180a17830 0x59087d2060285e0c 0x1001fc0000007c00 0x04007f0000001f00

def z973 : W := mkw 0x22b182d1a2d042b8 0x48ac60b468b410ae 0x8ff003f1e3f003fe 0xe3fc00fc78fc00ff

def z974 : W := mkw 0x0021440000a16800 0x0008510000285a00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z975 : W := mkw 0x18de9bedd8000000 0x0637a6fb76000000 0x06fedffffc000003 0x01bfb7ffff000000

def z976 : W := mkw 0x0021f40000212800 0x00087d0000084a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z977 : W := mkw 0x8bde937e035e83c0 0x22f7a4df80d7a0f0 0xeffedffe03ff83e0 0xfbffb7ff80ffe0f8

def z978 : W := mkw 0x0002003600148300 0x0000800d800520c0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z979 : W := mkw 0x18de0bedd8000000 0x063782fb76000000 0x06fffffffc000003 0x01bfffffff000000

def z980 : W := mkw 0x004a292c58000000 0x00128a4b16000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z981 : W := mkw 0x22b182c182c040b0 0x48ac60b060b0102c 0x0ff1c3f1e38063fe 0xc3fc70fc78e018ff

def z982 : W := mkw 0x002308b76c94c73d 0x0008c22ddb2531cf 0x0fe103ffff8063ff 0xc3f840ffffe018ff

def z983 : W := mkw 0x6296de74ea73aa89 0x58a5b79d3a9ceaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z984 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0000007efc000003 0x0000001fbf000000

def z985 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0000000e1c00031d 0x00000003870000c7

def z986 : W := mkw 0x18b79ae5c8000000 0x062de6b972000000 0x06fffffffc000003 0x01bfffffff000000

def z987 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xe9ee038e03ff83e0 0xfa7b80e380ffe0f8

def z988 : W := mkw 0x08020b7e6c14870d 0x020082df9b0521c3 0x020003fffc00031f 0x008000ffff0000c7

def z989 : W := mkw 0x8b020bff7c1487fd 0xa2c082ffdf0521ff 0x0a0003fffc0003ff 0x028000ffff0000ff

def z990 : W := mkw 0x0069640000212800 0x001a590000084a00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z991 : W := mkw 0x002308a548000000 0x0008c22952000000 0x06fffffffc000003 0x01bfffffff000000

def z992 : W := mkw 0x00b3882448000000 0x002ce20912000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z993 : W := mkw 0x8fde237e175e97c4 0xa3f788df85d7a5f1 0xffff23ff1ffffffd 0xffffc8ffc7ffffff

def z994 : W := mkw 0x8ade0274035a8280 0x22b7809d00d6a0a0 0xeffe03f003ff83e0 0xfbff80fc00ffe0f8

def z995 : W := mkw 0x6421f48110a17830 0x99087d2044285e0c 0x1001fc0000007c00 0x04007f0000001f00

def z996 : W := mkw 0x22b38ee7cec5cdb5 0x48ace3b9f3b1736d 0x78ee3f8e1f8f9ce1 0x5e3b8fe387e3e738

def z997 : W := mkw 0x2021c40000a16800 0x0808710000285a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z998 : W := mkw 0x18969a64c8000000 0x0625a69932000000 0x0216dc7ffc000003 0x0085b71fff000000

def z999 : W := mkw 0x000208364c148705 0x0000820d930521c1 0x0200007e1c000301 0x0080001f870000c0

def z1000 : W := mkw 0x644c7400036b3800 0x19131d0000dace00 0xf00e3c00007f9c00 0x3c038f00001fe700

def z1001 : W := mkw 0x8bde237e135e83c0 0x22f788df84d7a0f0 0xeffe23fe1fff83e1 0xfbff88ff87ffe0f8

def z1002 : W := mkw 0x0569210a058c5544 0x015a484281631551 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1003 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0xffff238f1ffffffd 0xffffc8e3c7ffffff

def z1004 : W := mkw 0x62b5d2d1a2f262b8 0x58ad74b468bc98ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1005 : W := mkw 0x7cfdf50813eb7800 0x1f3f7d4204fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1006 : W := mkw 0x22b5d2d1a2f062b8 0x48ad74b468bc18ae 0x8ff7dff1e3f063fe 0xe3fdf7fc78fc18ff

def z1007 : W := mkw 0x0469218914805434 0x811a48624520150d 0x1fe9238f1f807ffd 0xc7fa48e3c7e01fff

def z1008 : W := mkw 0x2021cc81e8a16839 0x480873207a285a0e 0x0001dc01e000601e 0x0000770078001807

def z1009 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x57fffffffc0c7c03 0x95ffffffff031f00

def z1010 : W := mkw 0x22b1c2d1a2f062b8 0x48ac70b468bc18ae 0xefffc3f1e3ffe3fe 0xfbfff0fc78fff8ff

def z1011 : W := mkw 0x7cffbbeddbca5000 0x1f3feefb76f29400 0xe7ffffffffff8003 0xf9ffffffffffe000

def z1012 : W := mkw 0x05004412253dbf4d 0x81401104894f6fd3 0xf1000000007fff1c 0xbc400000001fffc7

def z1013 : W := mkw 0x9bde9b7ecb5e83c0 0x26f7a6dfb2d7a0f0 0xefffffffffff83e3 0xfbffffffffffe0f8

def z1014 : W := mkw 0x22b38ae5cac040b0 0x48ace2b972b0102c 0x0effffffff8000e3 0x43bfffffffe00038

def z1015 : W := mkw 0x1569b18b958c5574 0x855a6c62e563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1016 : W := mkw 0x18fdf7c990212800 0x063f7df264084a00 0xf5ffff80007ffc00 0xbd7fffe0001fff00

def z1017 : W := mkw 0x8b92037e025483c0 0x22e480df809520f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1018 : W := mkw 0x9bde1b7e4b5e83c0 0x26f786df92d7a0f0 0xeffe1ffe03ff83e0 0xfbff87ff80ffe0f8

def z1019 : W := mkw 0x09de037e011c8340 0x027780df804720d0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1020 : W := mkw 0x66fdf64003eb7880 0x19bf7d9000fade20 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1021 : W := mkw 0x056b29ad59885070 0x815aca6b5662141c 0x0effffffff8000e3 0x43bfffffffe00038

def z1022 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xefffc3ffe3ff83e2 0xfbfff0fff8ffe0f8

def z1023 : W := mkw 0x8fde037e075e97c4 0xa3f780df81d7a5f1 0xfffe03fe03ff9fe0 0xffff80ff80ffe7f8

def z1024 : W := mkw 0x8bde037e075e87c4 0x22f780df81d7a1f1 0xfffe03fe03fffffc 0xffff80ff80ffffff

def z1025 : W := mkw 0x02de0276035e8380 0x00b7809d80d7a0e0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1026 : W := mkw 0x18b7bae5d8000000 0x062deeb976000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1027 : W := mkw 0x0000040000010800 0x0000010000004200 0xf51e3c00007f9c00 0xbd478f00001fe700

def z1028 : W := mkw 0x0094d40000212800 0x0025350000084a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1029 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf7fffc0103ffff1c 0xfdffff0040ffffc7

def z1030 : W := mkw 0x056b29bf7d9cd77d 0x815aca6fdf6735df 0x0ae003ffff8003ff 0x42b800ffffe000ff

def z1031 : W := mkw 0x0548210a158c5574 0x815208428563155d 0x5fe8238e1f8c7ffd 0xd7fa08e387e31fff

def z1032 : W := mkw 0x64dc740003eb7800 0x19371d0000fade00 0xf5fe3c0003fffc00 0xfd7f8f0000ffff00

def z1033 : W := mkw 0x6400441224b5ff0d 0x19001104892d7fc3 0xf1000000007fff1c 0xbc400000001fffc7

def z1034 : W := mkw 0x18969bedd8000000 0x0625a6fb76000000 0x061ffffffc000003 0x0187ffffff000000

def z1035 : W := mkw 0x0102093e6c14874d 0x0040824f9b0521d3 0x0a0003fffc0003ff 0x028000ffff0000ff

def z1036 : W := mkw 0x18ffbbedd90a0000 0x063feefb76428000 0x66fffffffc0f8003 0x19bfffffff03e000

def z1037 : W := mkw 0x8bde037c035a82c0 0x22f780df00d6a0b0 0xaefe03fe03f380e0 0x6bbf80ff80fce038

def z1038 : W := mkw 0x3affbbedda400080 0x4ebfeefb76900020 0x06fffffffc000003 0x01bfffffff000000

def z1039 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf7fffc0f1ffffc01 0xfdffff03c7ffff00

def z1040 : W := mkw 0x8b4e013e035e83c0 0x22d3804f80d7a0f0 0xefee038e03ff83e0 0xfbfb80e380ffe0f8

def z1041 : W := mkw 0x00dc440000212800 0x0037110000084a00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z1042 : W := mkw 0x6000440002632800 0x180011000098ca00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1043 : W := mkw 0xedfdf50803eb7840 0x3b7f7d4200fade10 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1044 : W := mkw 0x64b1c40003eb7800 0x192c710000fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1045 : W := mkw 0x000208364c148704 0x0000820d930521c1 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z1046 : W := mkw 0x046b282449885000 0x011aca0912621400 0x57fffc7fff8c7c03 0xd5ffff1fffe31f00

def z1047 : W := mkw 0x186bbbedd8000000 0x061aeefb76000000 0x06e9fffffc000003 0x01ba7fffff000000

def z1048 : W := mkw 0x64dcd40003eb7800 0x1937350000fade00 0xf5fedc0003fffc00 0xfd7fb70000ffff00

def z1049 : W := mkw 0x64fdf40003eb7830 0x193f7d0000fade0c 0xfdfffc0003fffffc 0xff7fff0000ffffff

def z1050 : W := mkw 0x00fbabedd8000000 0x003eeafb76000000 0x06fffffffc000003 0x01bfffffff000000

def z1051 : W := mkw 0x18020bedd8000000 0x060082fb76000000 0x0216dffffc000003 0x0085b7ffff000000

def z1052 : W := mkw 0x64fdb40003cb5800 0x193f6d0000f2d600 0xf5fe3c0003ff9c00 0xfd7f8f0000ffe700

def z1053 : W := mkw 0x04692083058c5534 0x011a4820c163154d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1054 : W := mkw 0x7a96de74ea732a88 0x5ea5b79d3a9ccaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z1055 : W := mkw 0x1002382458000000 0x04008e0916000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1056 : W := mkw 0x1cffbbedd9885000 0x073feefb76621400 0x06ffffffff800003 0x41bfffffffe00000

def z1057 : W := mkw 0x2000441224b5ef3d 0x48001104892d7bcf 0xf1000000007fff1c 0xbc400000001fffc7

def z1058 : W := mkw 0x6569b18b158c5574 0x995a6c62c563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1059 : W := mkw 0x0000441224b5ef3d 0x00001104892d7bcf 0xf900000003fffffc 0xfe40000000ffffff

def z1060 : W := mkw 0x186fb9add8000000 0x061bee6b76000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1061 : W := mkw 0x600044122677af0d 0x18001104899debc3 0xf1000000007fff1c 0xbc400000001fffc7

def z1062 : W := mkw 0x454e3d2e5d0f9d45 0x91538f4b9743e751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1063 : W := mkw 0x22b182d1a2d042b8 0x48ac60b468b410ae 0x0fe103f1e38063fe 0xc3f840fc78e018ff

def z1064 : W := mkw 0x0021448100a16830 0x0008512040285a0c 0xffffff8103fffffc 0xffffffe040ffffff

def z1065 : W := mkw 0x3a96de74ea71aa89 0x4ea5b79d3a9c6aa2 0xa016dc70e0738002 0x2805b71c381ce000

def z1066 : W := mkw 0x18b3bbedd8000000 0x062ceefb76000000 0x06f1fffffc000003 0x01bc7fffff000000

def z1067 : W := mkw 0x0290025002500280 0x00a40094009400a0 0xeffe03f003ff83e0 0xfbff80fc00ffe0f8

def z1068 : W := mkw 0x7421fc81f8a17838 0x5d087f207e285e0e 0x1001fc01fc007c1f 0x04007f007f001f07

def z1069 : W := mkw 0x02b182d1a09042b8 0x40ac60b4682410ae 0x0ff1c3f1e38063fe 0xc3fc70fc78e018ff

def z1070 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x02f6dffffc000003 0x00bdb7ffff000000

def z1071 : W := mkw 0x64b5f40002e37800 0x192d7d0000b8de00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1072 : W := mkw 0x00dc4412277faf0d 0x0037110489dfebc3 0xf5fe000003ffff1c 0xfd7f800000ffffc7

def z1073 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf10e3c00007ffc00 0xbc438f00001fff00

def z1074 : W := mkw 0x020002d1a01002b8 0x408000b4680400ae 0x0fe003f1e38003fe 0xc3f800fc78e000ff

def z1075 : W := mkw 0x222142d1a2f062b8 0x488850b468bc18ae 0x8fe103f1e3f063fe 0xe3f840fc78fc18ff

def z1076 : W := mkw 0x02900250035a0280 0x00a4009400d680a0 0xeff003f003ff83e0 0xfbfc00fc00ffe0f8

def z1077 : W := mkw 0x3ab5d2d1a2f062b8 0x4ead74b468bc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1078 : W := mkw 0x01484d0a6d2d2d4d 0x005213429b4b4b53 0x5fe9ff8fff8c7fff 0xd7fa7fe3ffe31fff

def z1079 : W := mkw 0x83d8035a035e83c0 0x20f600d680d7a0f0 0xeff803fe03ff83e0 0xfbfe00ff80ffe0f8

def z1080 : W := mkw 0x64dcf400036b3800 0x19373d0000dace00 0xf5fefc0003ff9c00 0xfd7fbf0000ffe700

def z1081 : W := mkw 0x64b5d40003eb7800 0x192d750000fade00 0xf5f7dc0003fffc00 0xfd7df70000ffff00

def z1082 : W := mkw 0x05210083058c5574 0x81484020c163155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1083 : W := mkw 0x8bde037e175e87c4 0xa2f780df85d7a1f1 0xeffe03fe1fff83e1 0xfbff80ff87ffe0f8

def z1084 : W := mkw 0x00928a64c8000000 0x0024a29932000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1085 : W := mkw 0x00020ae5c8000000 0x000082b972000000 0x061ffffffc000003 0x0187ffffff000000

def z1086 : W := mkw 0x22b5c2d1a2f262b8 0x48ad70b468bc98ae 0xaff7c3f1e3f3e3fe 0xebfdf0fc78fcf8ff

def z1087 : W := mkw 0x18ffba64c8000000 0x063fee9932000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z1088 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x5ff9e3ffff8c7fff 0xd7fe78ffffe31fff

def z1089 : W := mkw 0x010044122435af7d 0x80401104890d6bdf 0xf9000000007ffffc 0xbe400000001fffff

def z1090 : W := mkw 0x18ffbbfffc14870d 0x063feeffff0521c3 0x02e003fffc00031f 0x00b800ffff0000c7

def z1091 : W := mkw 0x00b1c6c180212800 0x002c71b060084a00 0xf7fffff1e07ffc02 0xbdfffffc781fff00

def z1092 : W := mkw 0x44fd340003cb5800 0x113f4d0000f2d600 0xf5ff3c0003fffc00 0xfd7fcf0000ffff00

def z1093 : W := mkw 0x020208366c1487bd 0x4080820d9b0521ef 0x0a00007ffc0003ff 0x0280001fff0000ff

def z1094 : W := mkw 0x18ffbbedd8804030 0x063feefb7620100c 0x0effffffff8000e3 0x43bfffffffe00038

def z1095 : W := mkw 0x8bde0b7e6f5e87cd 0x22f782df9bd7a1f3 0xffff23ffffffffff 0xffffc8ffffffffff

def z1096 : W := mkw 0x6421fc81eca17c3d 0x59087f207b285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z1097 : W := mkw 0x10f9bbc9d8000000 0x043e6ef276000000 0x06f9fffffc000003 0x01be7fffff000000

def z1098 : W := mkw 0x820044122677af8d 0x20801104899debe3 0xf1000000007fff1c 0xbc400000001fffc7

def z1099 : W := mkw 0x01de013e035e8340 0x0077804f80d7a0d0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1100 : W := mkw 0x18de9b6cc8000000 0x0637a6db32000000 0x06fffffffc000003 0x01bfffffff000000

def z1101 : W := mkw 0x042320b71494d734 0x8108c82dc52535cd 0xf71f207f1c7fff1d 0xbdc7c81fc71fffc7

def z1102 : W := mkw 0x7dffbbeddbca5070 0x9f7feefb76f2941c 0x0effffffff8000e3 0x43bfffffffe00038

def z1103 : W := mkw 0x020044122675af8d 0x00801104899d6be3 0xf900000003fffffc 0xfe40000000ffffff

def z1104 : W := mkw 0x01004412253daf4d 0x00401104894f6bd3 0xf900000003fffffc 0xfe40000000ffffff

def z1105 : W := mkw 0x64fdf40023eb7808 0x193f7d0008fade02 0xf5fffc01e3fffc1e 0xfd7fff0078ffff07

def z1106 : W := mkw 0xe7fdf40003eb78c0 0x39ff7d0000fade30 0xfdfffc0003fffce0 0xff7fff0000ffff38

def z1107 : W := mkw 0x18ffbbedd8804000 0x063feefb76201000 0x07ffffffff806003 0xc1ffffffffe01800

def z1108 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0609207ffc00031f 0x0182481fff0000c7

def z1109 : W := mkw 0x64fdf400a3eb7808 0x593f7d0028fade02 0xf5fffc00e3fffc02 0xfd7fff0038ffff00

def z1110 : W := mkw 0x7cffbbeddbca5000 0x1f3feefb76f29400 0x57ffffffff8c7c03 0xd5ffffffffe31f00

def z1111 : W := mkw 0x10029824c8000000 0x0400a60932000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1112 : W := mkw 0x106bb9add8000000 0x041aee6b76000000 0x06fffffffc000003 0x01bfffffff000000

def z1113 : W := mkw 0x65fdf50803eb7840 0x197f7d4200fade10 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1114 : W := mkw 0x186fbbedd8000000 0x061beefb76000000 0x020ffffffc000003 0x0083ffffff000000

def z1115 : W := mkw 0x19ffbbedd9080040 0x067feefb76420010 0x0effffffff8000e3 0x43bfffffffe00038

def z1116 : W := mkw 0x1a020bfffc1487bd 0x468082ffff0521ef 0x0a0003fffc0003ff 0x028000ffff0000ff

def z1117 : W := mkw 0x18de3b6c58000000 0x06378edb16000000 0x06fffffffc000003 0x01bfffffff000000

def z1118 : W := mkw 0x6421648114a17c34 0x9908592045285f0d 0x100120011c007c1d 0x0400480047001f07

def z1119 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf5092000007fff1c 0xbd424800001fffc7

def z1120 : W := mkw 0x8a96027602568380 0x22a5809d8095a0e0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1121 : W := mkw 0x44dc7400036b3800 0x11371d0000dace00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1122 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xffffff8003ffffe0 0xffffffe000fffff8

def z1123 : W := mkw 0x2290c2d1a27022b8 0x48a430b4689c08ae 0x8ff0c3f1e3f003fe 0xe3fc30fc78fc00ff

def z1124 : W := mkw 0x20b1c2c1a0a06038 0x482c70b06828180e 0x0ff1c3f1e38063fe 0xc3fc70fc78e018ff

def z1125 : W := mkw 0x0002082448000000 0x0000820912000000 0x571ffc7ffc0c7c03 0x95c7ff1fff031f00

def z1126 : W := mkw 0x66b1c6d1a2f17ab8 0x59ac71b468bc5eae 0x9ff1c3f1e3f07ffe 0xe7fc70fc78fc1fff

def z1127 : W := mkw 0x7cfdf7c993eb7800 0x1f3f7df264fade00 0xf7fffff1e3fffc02 0xfdfffffc78ffff00

def z1128 : W := mkw 0x0294025002520280 0x00a50094009480a0 0xaff603f003f383e0 0xebfd80fc00fce0f8

def z1129 : W := mkw 0x18b7bbedd8000000 0x062deefb76000000 0x0217fffffc000003 0x0085ffffff000000

def z1130 : W := mkw 0x00dc0000034a0000 0x0037000000d28000 0xeffe038003ff83e0 0xfbff80e000ffe0f8

def z1131 : W := mkw 0x0002082448000000 0x0000820912000000 0x001efc7efc000003 0x0007bf1fbf000000

def z1132 : W := mkw 0x66fdf40003eb78b0 0x59bf7d0000fade2c 0xfdfffc0003fffce0 0xff7fff0000ffff38

def z1133 : W := mkw 0x18ffbbeddb4a0000 0x063feefb76d28000 0x06ffffffff800003 0x41bfffffffe00000

def z1134 : W := mkw 0x8b020bffec1487fd 0x62c082fffb0521ff 0x0a0003fffc0003ff 0x028000ffff0000ff

def z1135 : W := mkw 0x18ffbbedd8804030 0x063feefb7620100c 0x06fffffffc00601f 0x01bfffffff001807

def z1136 : W := mkw 0x44fdb400034b1800 0x113f6d0000d2c600 0xf5fffc0003ff9c00 0xfd7fff0000ffe700

def z1137 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x0fffffffff8003e3 0xc3ffffffffe000f8

def z1138 : W := mkw 0x8fde237e135e93c0 0xa3f788df84d7a4f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1139 : W := mkw 0xea96de746a73aa89 0x3aa5b79d1a9ceaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z1140 : W := mkw 0x18020a64c8000000 0x0600829932000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1141 : W := mkw 0x0400440001a97800 0x01001100006a5e00 0xf51ffc0003fffc00 0xfd47ff0000ffff00

def z1142 : W := mkw 0x00fdf400036b2800 0x003f7d0000daca00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1143 : W := mkw 0x6400440003eb7800 0x1900110000fade00 0xf10e3c0003fffc00 0xfc438f0000ffff00

def z1144 : W := mkw 0x830208366c1487cd 0x20c0820d9b0521f3 0x0a00007ffc0003ff 0x0280001fff0000ff

def z1145 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf7010001007fff1c 0xbdc04000401fffc7

def z1146 : W := mkw 0x186b2bedd8000000 0x061acafb76000000 0x06fffffffc000003 0x01bfffffff000000

def z1147 : W := mkw 0x18debbedd8000000 0x0637aefb76000000 0x021efffffc000003 0x0087bfffff000000

def z1148 : W := mkw 0x0548018b158c5574 0x81520062c563155d 0x5fe8038f1f8c7ffd 0xd7fa00e3c7e31fff

def z1149 : W := mkw 0x8bdc0358035a82c0 0x22f700d600d6a0b0 0xa8e0038003f380e0 0x6a3800e000fce038

def z1150 : W := mkw 0x67fdf7c993eb78f0 0xd9ff7df264fade3c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1151 : W := mkw 0x8bdc035a035e83c0 0x22f700d680d7a0f0 0xeff003f003ff83e0 0xfbfc00fc00ffe0f8

def z1152 : W := mkw 0x10b3bae5d8000000 0x042ceeb976000000 0x06fffffffc000003 0x01bfffffff000000

def z1153 : W := mkw 0x8bde337e035e83c0 0x22f78cdf80d7a0f0 0xeffe3ffe03ff83e0 0xfbff8fff80ffe0f8

def z1154 : W := mkw 0x0023b82448000000 0x0008ee0912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1155 : W := mkw 0x1421fc81fca17c3d 0x85087f207f285f0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z1156 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xebe003fe03ff83e0 0xfaf800ff80ffe0f8

def z1157 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf71ffc0f1c7ffc01 0xbdc7ff03c71fff00

def z1158 : W := mkw 0x02b182d1a25002b8 0x40ac60b4689400ae 0x8ff1c3f1e3f003fe 0xe3fc70fc78fc00ff

def z1159 : W := mkw 0x8d4e2d2e5d0f9d45 0xa3538b4b9743e751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1160 : W := mkw 0x0448640001293800 0x01121900004a4e00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1161 : W := mkw 0x8569218b158ed574 0xa15a4862c563b55d 0x7fe9238f1f8ffffd 0xdffa48e3c7e3ffff

def z1162 : W := mkw 0x7cfdf64083eb7800 0x1f3f7d9020fade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1163 : W := mkw 0x18020a76ec14870d 0x0600829dbb0521c3 0x0200007ffc00031f 0x0080001fff0000c7

def z1164 : W := mkw 0x0002082448000000 0x0000820912000000 0x0216dc7ffc000003 0x0085b71fff000000

def z1165 : W := mkw 0x006b282448000000 0x001aca0912000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z1166 : W := mkw 0x98ffbbedd8028000 0x263feefb7600a000 0x26fffffffc038003 0x09bfffffff00e000

def z1167 : W := mkw 0x20fdf40002e16800 0x083f7d0000b85a00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1168 : W := mkw 0x2021c481a0a16838 0x4808712068285a0e 0x1001fc01e0007c1e 0x04007f0078001f07

def z1169 : W := mkw 0x20b1c09122f06238 0x082c702448bc188e 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1170 : W := mkw 0x02dc0240034a0080 0x00b7009000d28020 0xedfe038003ff80e0 0xfb7f80e000ffe038

def z1171 : W := mkw 0x8290025002528280 0x20a400940094a0a0 0xaff003f003f383e0 0xebfc00fc00fce0f8

def z1172 : W := mkw 0x1cffbbedd8805000 0x073feefb76201400 0x16fffffffc007c03 0x05bfffffff001f00

def z1173 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xf0000000007f9c00 0x3c000000001fe700

def z1174 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xefff03ff03ffe3fc 0xfbffc0ffc0fff8ff

def z1175 : W := mkw 0x0148018b150c0574 0x80520062c543015d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1176 : W := mkw 0x18ffbbedd8000030 0x063feefb7600000c 0x0efffffffc0003ff 0x03bfffffff0000ff

def z1177 : W := mkw 0x8bdc0348034a00c0 0x22f700d200d28030 0xa8f6038003f380e0 0x6a3d80e000fce038

def z1178 : W := mkw 0x8bde037c035a82c0 0x22f780df00d6a0b0 0xaff603f003f383e0 0xebfd80fc00fce0f8

def z1179 : W := mkw 0x8bde0b6c4b4a00c0 0x22f782db12d28030 0x0effffffff8000e3 0x43bfffffffe00038

def z1180 : W := mkw 0xcfde337e035e93c0 0x33f78cdf80d7a4f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1181 : W := mkw 0x64fdf58913eb7800 0x193f7d6244fade00 0xf5ffff8003fffc00 0xfd7fffe000ffff00

def z1182 : W := mkw 0x6469f40001a97800 0x191a7d00006a5e00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1183 : W := mkw 0x00ffb9ad58000000 0x003fee6b56000000 0x06fffffffc000003 0x01bfffffff000000

def z1184 : W := mkw 0x0069218b14844534 0x001a4862c521114d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1185 : W := mkw 0x18ffbbedd8000000 0x063feefb76000000 0x07fffffffc00631f 0x81ffffffff0018c7

def z1186 : W := mkw 0x029042d1a27022b8 0x40a410b4689c08ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1187 : W := mkw 0x0002082448000000 0x0000820912000000 0x071ffc7ffc00631f 0x81c7ff1fff0018c7

def z1188 : W := mkw 0x83dc0252035e83c0 0x20f7009480d7a0f0 0xeffe03f003ff83e0 0xfbff80fc00ffe0f8

def z1189 : W := mkw 0x7cffbbedd8805000 0x1f3feefb76201400 0x06fffffffc000003 0x01bfffffff000000

def z1190 : W := mkw 0x18ffbbedda420000 0x063feefb76908000 0xa6fffffffc738003 0x29bfffffff1ce000

def z1191 : W := mkw 0xa2b1c2d1a2f2e2b8 0x68ac70b468bcb8ae 0xaff1c3f1e3f3e3fe 0xebfc70fc78fcf8ff

def z1192 : W := mkw 0x6700441227ff7ffc 0xd9c0110489ffdfff 0xf900000003fffffc 0xfe40000000ffffff

def z1193 : W := mkw 0x81004412253faf4d 0x20401104894febd3 0xf1000000007fff1c 0xbc400000001fffc7

def z1194 : W := mkw 0x62b1d6d1a2f16ab8 0x58ac75b468bc5aae 0x8ff1dff1e3f063fe 0xe3fc77fc78fc18ff

def z1195 : W := mkw 0x03020bfffc1487fd 0xc0c082ffff0521ff 0x0a0003fffc0003ff 0x028000ffff0000ff

def z1196 : W := mkw 0x64fdf58913eb7830 0x193f7d6244fade0c 0xffffff8f1ffffffd 0xffffffe3c7ffffff

def z1197 : W := mkw 0xcd4e3d2e4d0f9d45 0x33538f4b9343e751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1198 : W := mkw 0x8bde0b7e6f5e87cd 0x22f782df9bd7a1f3 0xefffffffffff83ff 0xfbffffffffffe0ff

def z1199 : W := mkw 0x000209bf7c14870d 0x0000826fdf0521c3 0x020003fffc00031f 0x008000ffff0000c7

def z1200 : W := mkw 0x446d740001ab7800 0x111b5d00006ade00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1201 : W := mkw 0x18debb6cd8000000 0x0637aedb36000000 0x06fefffefc000003 0x01bfbfffbf000000

def z1202 : W := mkw 0x7efdf7c993eb78b0 0x5fbf7df264fade2c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1203 : W := mkw 0x44004412253fbf0d 0x11001104894fefc3 0xf1000000007fff1c 0xbc400000001fffc7

def z1204 : W := mkw 0xe700441227ffffcd 0x39c0110489fffff3 0xf900000003fffffc 0xfe40000000ffffff

def z1205 : W := mkw 0x03da037e035c83c0 0x00f680df80d720f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1206 : W := mkw 0x26b1e2d1a2f072b8 0x49ac78b468bc1cae 0x9ff1e3f1e3f07ffe 0xe7fc78fc78fc1fff

def z1207 : W := mkw 0x64fdf40023eb7838 0x593f7d0008fade0e 0xf5fffc0003fffc1c 0xfd7fff0000ffff07

def z1208 : W := mkw 0x029002d1a25002b8 0x40a400b4689400ae 0x0ae003f1e38003fe 0x42b800fc78e000ff

def z1209 : W := mkw 0x9bde337e135e83c0 0x26f78cdf84d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1210 : W := mkw 0x834a013e035e83c0 0x20d2804f80d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1211 : W := mkw 0x00b1c2d1a0b06238 0x002c70b4682c188e 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1212 : W := mkw 0x0148011a011c8340 0x00520046804720d0 0xefe8038e03ff83e0 0xfbfa00e380ffe0f8

def z1213 : W := mkw 0x0000441224352f0c 0x00001104890d4bc3 0xf71ffc7ffc7fff1f 0xbdc7ff1fff1fffc7

def z1214 : W := mkw 0x1823bbedd8000000 0x0608eefb76000000 0x061ffffffc000003 0x0187ffffff000000

def z1215 : W := mkw 0x00dc0400034b0800 0x0037010000d2c200 0xf5fe3c0003ff9c00 0xfd7f8f0000ffe700

def z1216 : W := mkw 0x20b1c2c182e06030 0x082c70b060b8180c 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1217 : W := mkw 0x1d4e3d2e5d0d9d45 0x87538f4b97436751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1218 : W := mkw 0x0096982448000000 0x0025a60912000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1219 : W := mkw 0x18debb6cd8000000 0x0637aedb36000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1220 : W := mkw 0x04fdb00003ca5000 0x013f6c0000f29400 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1221 : W := mkw 0x64fdf41227ffff0d 0x193f7d0489ffffc3 0xf1e0000003ffff1c 0xfc78000000ffffc7

def z1222 : W := mkw 0x67fdb3c993ca50f0 0xd9ff6cf264f2943c 0x08e00380038000e0 0x423800e000e00038

def z1223 : W := mkw 0x000208b76c14873d 0x0000822ddb0521cf 0x0a0003fffc0003ff 0x028000ffff0000ff

def z1224 : W := mkw 0x994e3d2e5d0f8d45 0x26538f4b9743e351 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1225 : W := mkw 0x8bde037ea35e83c8 0x62f780dfa8d7a0f2 0xeffe03fee3ff83e2 0xfbff80ffb8ffe0f8

def z1226 : W := mkw 0x456d318b158e5574 0x915b4c62c563955d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1227 : W := mkw 0x2000441226f5ef0d 0x0800110489bd7bc3 0xf100000003ffff1c 0xfc40000000ffffc7

def z1228 : W := mkw 0x00004412277faf0d 0x0000110489dfebc3 0xf100000003ffff1c 0xfc40000000ffffc7

def z1229 : W := mkw 0x9a96de74ea73aa89 0x26a5b79d3a9ceaa2 0xa016dc70e0738002 0x2805b71c381ce000

def z1230 : W := mkw 0x9affbbedda420080 0x26bfeefb76908020 0x06fffffffc000003 0x01bfffffff000000

def z1231 : W := mkw 0x000044122435af0d 0x00001104890d6bc3 0xa00000000073831c 0x28000000001ce0c7

def z1232 : W := mkw 0x0ade037c035a0280 0x02b780df00d680a0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1233 : W := mkw 0x0569b18b158c5574 0x815a6c62c563155d 0x5fe9ff8f1f8c7ffd 0xd7fa7fe3c7e31fff

def z1234 : W := mkw 0x66fdf6c183eb78b0 0x59bf7db060fade2c 0xffffff8103fffffc 0xffffffe040ffffff

def z1235 : W := mkw 0x0569218b158c5574 0x815a4862c563155d 0x59e8238e1f8c7ffd 0xd67a08e387e31fff

def z1236 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x00000070e000031e 0x0000001c380000c7

def z1237 : W := mkw 0x9fffbbeddbca50f0 0xa7ffeefb76f2943c 0x0effffffff8000e3 0x43bfffffffe00038

def z1238 : W := mkw 0x32b1f2d1b2f062b8 0x4cac7cb46cbc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1239 : W := mkw 0x0000401020302208 0x00001004080c0882 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1240 : W := mkw 0x6494d400036b3800 0x1925350000dace00 0xf016dc00007f9c00 0x3c05b700001fe700

def z1241 : W := mkw 0x4400740000213800 0x11001d0000084e00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1242 : W := mkw 0x65fdf40003eb7870 0x997f7d0000fade1c 0xfdfffc0003fffce0 0xff7fff0000ffff38

def z1243 : W := mkw 0x002308a548804030 0x0008c2295220100c 0x0fffffffff8063ff 0xc3ffffffffe018ff

def z1244 : W := mkw 0x8d6d218b158e5574 0xa35b4862c563955d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1245 : W := mkw 0x0548210a150c1544 0x8152084285430551 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1246 : W := mkw 0x1d4a292e5d0c1544 0x87528a4b97430551 0x5008200e1c0c1c01 0x1402080387030700

def z1247 : W := mkw 0x5cffbbedd90a1000 0x173feefb76428400 0x06fffffffc000003 0x01bfffffff000000

def z1248 : W := mkw 0x44dc3400034b1800 0x11370d0000d2c600 0xf01e3c00007f9c00 0x3c078f00001fe700

def z1249 : W := mkw 0x60dcd400036b2800 0x1837350000daca00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1250 : W := mkw 0x2021c481a0a16838 0x4808712068285a0e 0xf51ffc01e07ffc1e 0xbd47ff00781fff07

def z1251 : W := mkw 0x65fdf58913eb7870 0x997f7d6244fade1c 0xffffff8103fffffc 0xffffffe040ffffff

def z1252 : W := mkw 0x00024c366c35af0d 0x0000930d9b0d6bc3 0xf01ffc7ffc7ffc1f 0x3c07ff1fff1fff07

def z1253 : W := mkw 0x004a092c48000000 0x0012824b12000000 0x06fffffffc000003 0x01bfffffff000000

def z1254 : W := mkw 0x0021449324b5ef3d 0x00085124c92d7bcf 0xffe1038103fffffc 0xfff840e040ffffff

def z1255 : W := mkw 0x830044122435afcd 0x20c01104890d6bf3 0xf9000000007ffffc 0xbe400000001fffff

def z1256 : W := mkw 0x8bde837e835e83c0 0x22f7a0dfa0d7a0f0 0xeffec3fee3ff83e2 0xfbffb0ffb8ffe0f8

def z1257 : W := mkw 0x64fdf6c1a3eb7838 0x593f7db068fade0e 0xf7fffff1e3fffc1e 0xfdfffffc78ffff07

def z1258 : W := mkw 0xeefdf64003eb7880 0x3bbf7d9000fade20 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1259 : W := mkw 0x38ffbbeddac04000 0x0e3feefb76b01000 0x06ffffffff800003 0x41bfffffffe00000

def z1260 : W := mkw 0x6404540003eb7800 0x1901150000fade00 0xf1061c0003fffc00 0xfc41870000ffff00

def z1261 : W := mkw 0xebde937e035e83c0 0x3af7a4df80d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1262 : W := mkw 0x7efdb3c993ca50b0 0x5fbf6cf264f2942c 0x08e00380038000e0 0x423800e000e00038

def z1263 : W := mkw 0x22b1c25022f06288 0x08ac709408bc18a2 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1264 : W := mkw 0x9bffbbedd80000c0 0x26ffeefb76000030 0x0efffffffc0000e3 0x03bfffffff000038

def z1265 : W := mkw 0x78ffbbedda420000 0x1e3feefb76908000 0x06fffffffc000003 0x01bfffffff000000

def z1266 : W := mkw 0x1cffbbedd8805030 0x873feefb7620140c 0x06fffffffc000003 0x01bfffffff000000

def z1267 : W := mkw 0x8bde037e035e83c0 0x22f780df80d7a0f0 0xe8fe03fe03ff80e0 0x7a3f80ff80ffe038

def z1268 : W := mkw 0x64fdf6c183eb7800 0x193f7db060fade00 0xf5ffff8003fffc00 0xfd7fffe000ffff00

def z1269 : W := mkw 0x83920276035e83c0 0x20e4809d80d7a0f0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1270 : W := mkw 0x0421640000a17800 0x0108590000285e00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1271 : W := mkw 0x00024c246c212c0d 0x000093091b084b03 0xf71ffc7ffc7ffc1f 0xbdc7ff1fff1fff07

def z1272 : W := mkw 0x646df40003eb7800 0x191b7d0000fade00 0xf10ffc0003fffc00 0xfc43ff0000ffff00

def z1273 : W := mkw 0x014a0d2e4d0d8d45 0x0052834b93436351 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1274 : W := mkw 0x00920a6448000000 0x0024829912000000 0x06fffffffc000003 0x01bfffffff000000

def z1275 : W := mkw 0x002328a558000000 0x0008ca2956000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1276 : W := mkw 0x022142d1a0b062b8 0x408850b4682c18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1277 : W := mkw 0x44fdf400012b3800 0x113f7d00004ace00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z1278 : W := mkw 0x62b1c6d1a2f36ab8 0x58ac71b468bcdaae 0xaff1c3f1e3f3e3fe 0xebfc70fc78fcf8ff

def z1279 : W := mkw 0x64fdf40003eb7800 0x193f7d0000fade00 0xf01ffc00007ffc00 0x3c07ff00001fff00

def z1280 : W := mkw 0x000208b77c14873d 0x8000822ddf0521cf 0x0200007ffc00031f 0x0080001fff0000c7

def z1281 : W := mkw 0x6400440003eb7800 0x1900110000fade00 0xf116dc0003fffc00 0xfc45b70000ffff00

def z1282 : W := mkw 0x056d218b158e5574 0x815b4862c563955d 0x7fef238f1f8ffffd 0xdffbc8e3c7e3ffff

def z1283 : W := mkw 0x0121018b14844574 0x80484062c521115d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1284 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf116dc00007ffc00 0xbc45b700001fff00

def z1285 : W := mkw 0x64fdf48183eb7800 0x193f7d2060fade00 0xf5fffc01e3fffc02 0xfd7fff0078ffff00

def z1286 : W := mkw 0x1dffbbedd9081040 0x877feefb76420410 0x06fffffffc000003 0x01bfffffff000000

def z1287 : W := mkw 0x004c740000212800 0x00131d0000084a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1288 : W := mkw 0x8bdc4748036b28c0 0x22f711d200daca30 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1289 : W := mkw 0x000248366c34a70d 0x0000920d9b0d29c3 0x0201c07ffc00631f 0x0080701fff0018c7

def z1290 : W := mkw 0x02b182d182d042b0 0x00ac60b460b410ac 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1291 : W := mkw 0x00b1c40000212800 0x002c710000084a00 0xf5fffc00007ffc00 0xbd7fff00001fff00

def z1292 : W := mkw 0x6000d40000212800 0x1800350000084a00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1293 : W := mkw 0x0ade037e02548380 0x02b780df809520e0 0xeffe03fe03ff83e0 0xfbff80ff80ffe0f8

def z1294 : W := mkw 0x64b1f40002e17800 0x192c7d0000b85e00 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1295 : W := mkw 0x9bde0b7ecb5e83c0 0x26f782dfb2d7a0f0 0xeffe03fee3ff83e2 0xfbff80ffb8ffe0f8

def z1296 : W := mkw 0x1affbbedd80000b0 0x46bfeefb7600002c 0x0efffffffc0000e3 0x03bfffffff000038

def z1297 : W := mkw 0x00de082448000000 0x0037820912000000 0x06fffc7ffc000003 0x01bfff1fff000000

def z1298 : W := mkw 0x0469641225bdff0d 0x011a5904896f7fc3 0xf5e9200003ffff1c 0xfd7a480000ffffc7

def z1299 : W := mkw 0xeffdf7c913eb78f0 0xbbff7df244fade3c 0xfdffff8003fffce0 0xff7fffe000ffff38

def z1300 : W := mkw 0x66fdf6c1a3eb78b8 0x59bf7db068fade2e 0xfdffff81e3fffcfe 0xff7fffe078ffff3f

def z1301 : W := mkw 0x7cfdf7c993eb7800 0x1f3f7df264fade00 0xf7ffff8f1ffffc01 0xfdffffe3c7ffff00

def z1302 : W := mkw 0x64fdf48113eb7830 0x993f7d2044fade0c 0xf5fffc0003fffc00 0xfd7fff0000ffff00

def z1303 : W := mkw 0x084e092c48000000 0x0213824b12000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1304 : W := mkw 0x8b96037e025683c0 0x22e580df8095a0f0 0xaff603fe03f383e0 0xebfd80ff80fce0f8

def z1305 : W := mkw 0x6421c481a0a17838 0x5908712068285e0e 0x1001c001e0007c1e 0x0400700078001f07

def z1306 : W := mkw 0x4004540000232800 0x100115000008ca00 0xf51ffc00007ffc00 0xbd47ff00001fff00

def z1307 : W := mkw 0x1d6d318b158c5574 0x875b4c62c563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1308 : W := mkw 0x8348011a035e83c0 0x20d2004680d7a0f0 0xe9e0038003ff83e0 0xfa7800e000ffe0f8

def z1309 : W := mkw 0x444c3400034b1800 0x11130d0000d2c600 0xf10e3c0003ff9c00 0xfc438f0000ffe700

def z1310 : W := mkw 0xffffbbeddbca50c0 0x3fffeefb76f29430 0x0effffffff8000e3 0x43bfffffffe00038

def z1311 : W := mkw 0x5d4e3d2e5d0f1d44 0x97538f4b9743c751 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1312 : W := mkw 0x00de08244b4a0000 0x0037820912d28000 0xe7fffc7fffff8003 0xf9ffff1fffffe000

def z1313 : W := mkw 0x9d4e392e5d0e9544 0xa7538e4b9743a551 0x700e3c0e1c0f9c01 0x1c038f038703e700

def z1314 : W := mkw 0x18969b6cd8000000 0x0625a6db36000000 0x0016dc7efc000003 0x0005b71fbf000000

def z1315 : W := mkw 0x3021fc81fca16c3d 0x4c087f207f285b0f 0x1001fc01fc007c1f 0x04007f007f001f07

def z1316 : W := mkw 0x000208366c14870d 0x0000820d9b0521c3 0x0611c07ffc00031f 0x0184701fff0000c7

def z1317 : W := mkw 0xaab5c2d1a2f262b8 0x6aad70b468bc98ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1318 : W := mkw 0x2290425022f062b8 0x48a4109408bc18ae 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1319 : W := mkw 0x02b1c2d1a2702288 0x00ac70b4689c08a2 0x8ff1c3f1e3f063fe 0xe3fc70fc78fc18ff

def z1320 : W := mkw 0x9ffdb3c993ca50f0 0xa7ff6cf264f2943c 0x08e00380038000e0 0x423800e000e00038

def z1321 : W := mkw 0x1802092c58000000 0x0600824b16000000 0x061ffc7ffc000003 0x0187ff1fff000000

def z1322 : W := mkw 0x184e392c58000000 0x06138e4b16000000 0x001efc7efc000003 0x0007bf1fbf000000

def z1323 : W := mkw 0x2569a18b958c5574 0xc95a6862e563155d 0x5fe9238f1f8c7ffd 0xd7fa48e3c7e31fff

def z1324 : W := mkw 0x8a020a766c14878d 0x2280829d9b0521e3 0x0200007ffc00031f 0x0080001fff0000c7

def z1325 : W := mkw 0x8bde0b7e4f5e87c4 0x22f782df93d7a1f1 0xffffffffffffffff 0xffffffffffffffff

def z1326 : W := mkw 0x08ff8bedc8000000 0x023fe2fb72000000 0x06fffffffc000003 0x01bfffffff000000

def z1327 : W := mkw 0x8b4a037e035e83c0 0x22d280df80d7a0f0 0xefe803fe03ff83e0 0xfbfa00ff80ffe0f8

def z1328 : W := mkw 0x0000440000212800 0x0000110000084a00 0xf71ffc71e07ffc02 0xbdc7ff1c781fff00

def z1329 : W := mkw 0x8b020b7e4c1487c5 0x22c082df930521f1 0x0a0003fe1c0003e1 0x028000ff870000f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z8,z5,z6]),(0,[z0,z2,z3,z9,z4,z10,z5]),(0,[z11,z0,z12,z2,z3,z4,z5]),(0,[z0,z2,z13,z4,z14,z5,z6]),(0,[z0,z2,z3,z4,z15,z5,z6])],[(0,[z16,z0,z2,z3,z4,z5,z6]),(0,[z17,z18,z0,z2,z4,z5,z6]),(0,[z18,z0,z2,z19,z4,z5,z6]),(0,[z20,z0,z2,z3,z4,z5,z21]),(1,[z0,z2,z22,z4,z5,z6]),(0,[z0,z23,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z24,z5])],[(0,[z0,z25,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z5,z27,z6])],[(0,[z0,z2,z28,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z29,z6]),(0,[z0,z2,z3,z4,z5,z6,z30]),(0,[z18,z0,z2,z4,z31,z5,z6]),(0,[z32,z0,z2,z3,z4,z33,z6]),(0,[z20,z32,z0,z2,z3,z4,z6]),(0,[z32,z0,z34,z2,z3,z4,z6]),(1,[z20,z2,z3,z4,z5,z35]),(1,[z0,z36,z3,z4,z5,z37]),(0,[z0,z2,z3,z4,z38,z5,z6]),(0,[z39,z0,z2,z3,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z26,z6]),(0,[z40,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z41,z4,z5,z6]),(0,[z18,z0,z42,z2,z4,z5,z6]),(0,[z0,z2,z43,z3,z4,z5,z6]),(0,[z0,z2,z3,z44,z4,z5,z6]),(0,[z0,z45,z2,z3,z4,z5,z6])],[(1,[z0,z46,z2,z3,z4,z6]),(0,[z0,z2,z3,z47,z4,z5,z6]),(0,[z48,z0,z2,z3,z49,z5,z6]),(1,[z32,z0,z2,z3,z4,z50]),(0,[z0,z51,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z52,z6]),(0,[z0,z2,z3,z4,z5,z6,z53]),(1,[z0,z2,z54,z4,z5,z55]),(1,[z0,z2,z3,z4,z56,z6])],[(0,[z18,z0,z0,z2,z4,z5,z6]),(0,[z32,z48,z0,z2,z3,z4,z6]),(0,[z0,z2,z57,z3,z4,z5,z6]),(0,[z0,z2,z3,z58,z4,z5,z6]),(0,[z0,z59,z2,z3,z60,z4,z5]),(0,[z0,z2,z3,z4,z61,z5,z6])],[(0,[z62,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z63,z6]),(0,[z11,z0,z2,z3,z60,z4,z5]),(0,[z0,z64,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z65,z4,z5,z6]),(0,[z0,z2,z3,z65,z4,z66,z6]),(1,[z0,z2,z67,z4,z5,z6]),(0,[z68,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z69])]],
   [[(0,[z0,z2,z3,z4,z5,z70,z6]),(0,[z0,z71,z2,z3,z10,z5,z6]),(0,[z0,z2,z3,z72,z4,z5,z6])],[(0,[z73,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z8,z6]),(0,[z0,z36,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z75,z5,z6])],[(0,[z0,z2,z3,z4,z5,z76,z6]),(0,[z0,z2,z3,z4,z5,z77,z6])],[(0,[z18,z0,z2,z4,z5,z78,z6]),(1,[z0,z3,z79,z4,z5,z6]),(1,[z74,z0,z2,z3,z80,z6]),(0,[z32,z0,z36,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z81,z6])],[(0,[z0,z2,z3,z4,z82,z5,z6]),(0,[z74,z0,z2,z3,z4,z83,z6]),(0,[z0,z2,z4,z8,z5,z84,z6]),(0,[z0,z2,z85,z3,z4,z5,z6])],[(0,[z74,z18,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z86,z6]),(0,[z0,z87,z2,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z4,z5,z55])],[(0,[z74,z0,z2,z88,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z89,z6])],[(0,[z7,z7,z0,z2,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z14,z6]),(0,[z0,z2,z90,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z50]),(0,[z0,z2,z91,z3,z4,z5,z6]),(0,[z0,z2,z3,z66,z5,z83,z6]),(0,[z0,z2,z3,z60,z5,z92,z6]),(0,[z0,z2,z3,z4,z5,z6,z93])]],
   [[(0,[z0,z2,z94,z3,z4,z5,z6]),(1,[z0,z2,z3,z80,z5,z6]),(0,[z0,z95,z42,z2,z3,z5,z6])],[(0,[z16,z0,z3,z4,z5,z29,z6]),(0,[z0,z2,z3,z96,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z6,z21]),(0,[z0,z97,z2,z3,z4,z5,z6]),(0,[z0,z98,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z99]),(0,[z0,z100,z2,z3,z4,z5,z6]),(0,[z7,z0,z101,z2,z4,z5,z6]),(0,[z0,z3,z4,z5,z102,z6,z21])],[(1,[z0,z2,z103,z4,z5,z6]),(0,[z20,z2,z3,z4,z5,z35,z6]),(1,[z0,z104,z2,z3,z5,z6]),(0,[z0,z105,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z106])],[(0,[z107,z74,z0,z2,z3,z4,z6]),(0,[z0,z2,z22,z3,z4,z5,z6]),(0,[z0,z2,z3,z108,z4,z5,z6]),(0,[z0,z95,z2,z57,z3,z5,z6]),(0,[z0,z45,z3,z4,z109,z5,z6])],[(1,[z16,z28,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z110,z6]),(0,[z74,z0,z12,z2,z3,z4,z6]),(1,[z0,z2,z3,z5,z111,z6])],[(0,[z18,z18,z0,z2,z4,z5,z6]),(0,[z74,z32,z0,z2,z3,z4,z6]),(0,[z112,z0,z2,z3,z4,z5,z6])],[(0,[z0,z113,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z114,z4,z5,z6]),(0,[z0,z115,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z55,z6]),(0,[z0,z2,z116,z3,z4,z5,z6]),(0,[z0,z59,z2,z117,z4,z5,z6])]],
   [[(0,[z118,z0,z2,z3,z4,z5,z6]),(0,[z0,z71,z119,z2,z3,z5,z6]),(0,[z120,z0,z2,z3,z4,z5,z6]),(0,[z0,z121,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z122,z6]),(0,[z123,z74,z0,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z6,z124]),(0,[z0,z2,z3,z4,z125,z5,z6]),(0,[z0,z126,z2,z3,z4,z5,z6])],[(0,[z7,z0,z2,z4,z89,z5,z6]),(0,[z18,z0,z2,z4,z5,z83,z6]),(0,[z48,z0,z12,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z127,z6]),(0,[z0,z2,z41,z3,z4,z5,z106]),(1,[z0,z2,z3,z4,z15,z5]),(0,[z0,z2,z3,z4,z5,z6,z128]),(0,[z0,z2,z129,z3,z4,z84,z6])],[(0,[z0,z130,z2,z3,z4,z5,z6]),(1,[z0,z2,z131,z4,z5,z6]),(0,[z0,z2,z3,z132,z4,z5,z6]),(0,[z0,z2,z3,z4,z133,z6,z21]),(0,[z0,z2,z3,z134,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z135]),(0,[z136,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z92,z6,z137]),(0,[z0,z2,z3,z4,z5,z6,z138])],[(0,[z74,z0,z2,z139,z3,z4,z6]),(0,[z74,z0,z2,z3,z60,z4,z6]),(0,[z32,z0,z2,z3,z4,z140,z6]),(0,[z0,z2,z3,z4,z5,z141,z6]),(0,[z0,z142,z2,z3,z4,z5,z6])],[(0,[z123,z18,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z143])],[(0,[z144,z0,z2,z3,z4,z5,z6]),(0,[z74,z18,z0,z2,z4,z5,z6]),(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z0,z2,z129,z3,z4,z5,z6]),(0,[z0,z146,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z60,z4,z5,z92])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z147,z5,z6]),(0,[z18,z32,z0,z2,z4,z5,z6]),(0,[z74,z0,z25,z2,z3,z4,z6]),(0,[z0,z2,z3,z148,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z149,z6]),(0,[z0,z2,z3,z4,z150,z5,z6]),(0,[z0,z119,z2,z57,z3,z5,z6]),(0,[z0,z151,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z152,z5,z6])]],
   [[(0,[z0,z153,z2,z3,z4,z5,z6]),(0,[z7,z0,z154,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z155]),(0,[z74,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z66,z6]),(0,[z0,z2,z3,z156,z4,z5,z6]),(0,[z0,z25,z2,z3,z4,z109,z6]),(1,[z0,z71,z2,z3,z66,z6]),(0,[z0,z157,z2,z3,z4,z5,z6])],[(0,[z7,z0,z59,z2,z4,z5,z6]),(1,[z0,z2,z158,z3,z4,z6]),(0,[z0,z2,z159,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z26,z6])],[(0,[z0,z160,z2,z28,z3,z4,z6]),(0,[z7,z0,z2,z4,z10,z5,z6]),(0,[z7,z0,z2,z161,z4,z5,z6]),(0,[z7,z0,z2,z60,z4,z5,z6]),(0,[z162,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z47,z4,z6]),(0,[z0,z95,z119,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z163]),(1,[z0,z2,z3,z4,z164,z6])],[(0,[z0,z2,z3,z165,z4,z5,z6]),(0,[z18,z0,z2,z13,z4,z5,z6]),(0,[z74,z0,z2,z3,z80,z4,z6]),(0,[z0,z2,z3,z4,z166,z5,z6])],[(0,[z7,z0,z2,z4,z5,z6,z137]),(0,[z74,z0,z2,z3,z4,z167,z6]),(0,[z32,z0,z95,z2,z3,z4,z6]),(0,[z0,z168,z2,z3,z4,z5,z6]),(0,[z169,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z170,z5,z6]),(0,[z171,z0,z2,z3,z4,z5,z6])],[(0,[z18,z0,z2,z139,z4,z5,z6]),(0,[z0,z172,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z173,z5,z6]),(0,[z0,z2,z3,z60,z4,z56,z6]),(1,[z0,z2,z117,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z174,z6]),(0,[z32,z0,z2,z54,z3,z4,z6]),(0,[z0,z2,z3,z175,z4,z5,z6]),(0,[z0,z2,z3,z176,z4,z5,z6]),(0,[z0,z177,z2,z3,z4,z5,z6])],[(0,[z0,z178,z2,z28,z3,z4,z5]),(0,[z18,z0,z2,z4,z5,z6,z124]),(0,[z0,z179,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z49,z4,z174,z6]),(0,[z0,z2,z3,z4,z5,z6,z180]),(0,[z0,z2,z3,z60,z4,z5,z37]),(0,[z0,z2,z3,z4,z181,z5,z6]),(0,[z0,z2,z4,z5,z55,z6,z124])]],
   [[(0,[z18,z0,z2,z4,z5,z6,z182]),(0,[z74,z0,z183,z2,z3,z4,z6]),(0,[z0,z2,z184,z3,z4,z5,z6]),(0,[z0,z34,z2,z3,z4,z5,z124]),(0,[z0,z2,z185,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z186,z6])],[(0,[z32,z2,z3,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z187]),(0,[z0,z2,z188,z3,z4,z5,z6]),(0,[z0,z2,z189,z3,z4,z5,z6])],[(0,[z7,z0,z2,z41,z4,z5,z6]),(0,[z7,z0,z42,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z84,z6]),(0,[z32,z0,z2,z3,z4,z35,z6]),(0,[z0,z2,z3,z190,z4,z5,z6])],[(0,[z16,z2,z28,z3,z4,z5,z6]),(0,[z191,z0,z2,z3,z4,z5,z6]),(0,[z192,z18,z0,z2,z4,z5,z6]),(0,[z193,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z194,z4,z6]),(0,[z195,z0,z2,z3,z4,z5,z6]),(0,[z0,z196,z2,z3,z4,z5,z6]),(0,[z0,z197,z2,z3,z4,z5,z6]),(0,[z0,z198,z2,z3,z4,z5,z6]),(0,[z0,z199,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z60,z5,z92])],[(0,[z7,z0,z2,z3,z4,z5,z200]),(0,[z0,z2,z3,z4,z201,z5,z6]),(0,[z74,z0,z2,z3,z13,z4,z6]),(1,[z0,z2,z3,z4,z202,z6]),(0,[z0,z2,z3,z4,z15,z5,z26]),(0,[z0,z34,z2,z3,z4,z140,z5])],[(0,[z0,z203,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z65,z4,z5,z6]),(0,[z192,z0,z2,z3,z4,z5,z6]),(0,[z0,z183,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z204,z5,z6]),(0,[z0,z205,z2,z3,z4,z5,z6]),(0,[z0,z2,z206,z3,z4,z5,z6])],[(0,[z7,z0,z2,z57,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z10,z6]),(0,[z0,z2,z3,z4,z207,z5,z6]),(0,[z0,z2,z3,z4,z5,z208,z6]),(0,[z0,z2,z3,z4,z209,z5,z6]),(0,[z0,z59,z2,z3,z4,z140,z6])],[(0,[z210,z18,z0,z2,z4,z5,z6]),(0,[z18,z0,z2,z49,z4,z5,z6]),(0,[z18,z0,z2,z4,z14,z5,z6])]],
   [[(0,[z16,z0,z3,z161,z4,z5,z6]),(0,[z74,z144,z0,z2,z3,z4,z6]),(0,[z0,z2,z211,z3,z4,z5,z6])],[(0,[z210,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z183,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z110,z6]),(0,[z0,z2,z3,z212,z4,z5,z6]),(0,[z0,z2,z213,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z214]),(0,[z0,z2,z3,z4,z5,z167,z6])],[(0,[z215,z7,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z3,z161,z4,z6]),(0,[z74,z0,z71,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z35,z6,z216]),(0,[z0,z2,z3,z4,z217,z5,z6]),(0,[z0,z42,z2,z4,z14,z5,z6])],[(0,[z16,z144,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z35,z124]),(0,[z0,z218,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z219,z5,z6]),(0,[z0,z2,z3,z220,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z221,z6]),(0,[z222,z0,z2,z3,z4,z5,z6])],[(0,[z223,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z224,z6]),(0,[z74,z0,z2,z225,z3,z4,z6]),(0,[z0,z2,z3,z4,z226,z5,z6]),(0,[z0,z227,z2,z3,z4,z5,z6])],[(0,[z16,z0,z28,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z228]),(0,[z0,z2,z3,z4,z89,z5,z6]),(0,[z229,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z140,z167])]],
   [[(0,[z0,z160,z2,z3,z4,z5,z6]),(1,[z0,z95,z3,z89,z5,z6]),(0,[z0,z2,z3,z4,z230,z5,z6])],[(0,[z0,z2,z3,z4,z231,z5,z6]),(0,[z74,z32,z2,z3,z4,z5,z6]),(0,[z232,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z233,z6])],[(0,[z7,z0,z2,z234,z4,z5,z6]),(0,[z0,z235,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z236,z5,z6])],[(1,[z0,z2,z3,z82,z5,z6]),(0,[z237,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z238])],[(0,[z18,z0,z71,z2,z4,z5,z6]),(0,[z193,z0,z2,z3,z49,z5,z6]),(0,[z74,z0,z2,z3,z82,z5,z6]),(0,[z0,z2,z3,z4,z5,z239,z6])],[(0,[z7,z0,z2,z114,z4,z5,z6]),(0,[z18,z0,z240,z2,z4,z5,z6]),(0,[z0,z2,z3,z49,z4,z241,z6]),(0,[z0,z2,z3,z4,z5,z242,z6]),(0,[z0,z2,z3,z4,z243,z5,z6]),(0,[z0,z244,z2,z3,z4,z5,z6])],[(0,[z18,z7,z2,z3,z4,z5,z6]),(0,[z0,z245,z2,z3,z4,z5,z6]),(1,[z0,z119,z3,z161,z5,z6]),(0,[z0,z2,z246,z3,z4,z5,z6]),(0,[z0,z34,z2,z3,z4,z5,z55])],[(0,[z247,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z10,z5,z6]),(0,[z248,z0,z2,z3,z4,z5,z6]),(0,[z0,z249,z2,z3,z4,z5,z6]),(1,[z0,z250,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z251,z5,z6]),(0,[z0,z2,z3,z60,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z83,z6]),(0,[z18,z0,z2,z4,z5,z6,z21]),(1,[z74,z2,z3,z4,z33,z6]),(0,[z0,z2,z3,z4,z5,z6,z252]),(0,[z253,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z83,z167,z6])],[(0,[z0,z130,z2,z28,z3,z4,z5]),(0,[z0,z2,z3,z254,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z216]),(0,[z0,z101,z2,z3,z4,z8,z6])],[(0,[z0,z2,z103,z3,z4,z5,z6]),(0,[z0,z2,z3,z255,z4,z5,z6]),(0,[z0,z59,z12,z2,z3,z4,z5]),(0,[z0,z2,z3,z60,z4,z164,z6])],[(0,[z0,z2,z3,z4,z5,z6,z256]),(0,[z48,z0,z2,z3,z10,z5,z6]),(0,[z74,z0,z2,z3,z49,z4,z6]),(0,[z0,z2,z3,z257,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z6,z258]),(0,[z0,z2,z3,z4,z35,z6,z252]),(0,[z0,z2,z259,z3,z4,z5,z6]),(0,[z0,z2,z57,z3,z4,z5,z260])],[(0,[z0,z2,z3,z4,z261,z5,z6]),(0,[z0,z262,z2,z3,z5,z6,z21]),(0,[z0,z2,z3,z263,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z264])],[(0,[z0,z265,z2,z28,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z147,z5,z6]),(0,[z7,z32,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z129,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z266,z6]),(0,[z20,z0,z2,z3,z60,z4,z5]),(1,[z0,z2,z3,z267,z5,z6]),(0,[z0,z2,z268,z3,z4,z5,z6])],[(0,[z17,z0,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z200,z6]),(0,[z32,z0,z2,z269,z3,z4,z6]),(1,[z0,z270,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z31,z5,z6]),(0,[z271,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z272])],[(0,[z32,z0,z2,z90,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z5,z273]),(0,[z0,z95,z2,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z4,z5,z37]),(0,[z0,z2,z3,z4,z5,z274,z6]),(0,[z0,z2,z275,z3,z4,z5,z6])]],
   [[(1,[z0,z160,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z276,z6]),(0,[z32,z0,z2,z3,z4,z6,z37]),(0,[z0,z95,z2,z3,z161,z5,z6]),(0,[z0,z95,z71,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z277]),(0,[z7,z0,z2,z13,z4,z5,z6]),(0,[z0,z2,z278,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z279]),(0,[z280,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z281,z6])],[(0,[z0,z265,z2,z3,z4,z5,z6]),(0,[z0,z282,z2,z28,z3,z5,z6]),(0,[z48,z0,z95,z2,z3,z5,z6]),(0,[z32,z0,z154,z2,z3,z4,z6]),(1,[z0,z42,z2,z14,z5,z6])],[(0,[z0,z2,z283,z3,z4,z5,z6]),(0,[z0,z284,z2,z28,z3,z5,z6]),(0,[z7,z0,z2,z139,z4,z5,z6]),(0,[z32,z0,z59,z2,z3,z4,z6]),(0,[z0,z285,z2,z3,z4,z5,z6]),(0,[z0,z101,z2,z129,z4,z5,z6]),(0,[z0,z2,z139,z3,z4,z5,z6])],[(0,[z16,z7,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z286]),(0,[z0,z287,z2,z3,z4,z5,z6])],[(0,[z74,z0,z2,z28,z3,z4,z6]),(0,[z7,z0,z2,z4,z5,z6,z124]),(0,[z0,z2,z158,z3,z4,z5,z6]),(0,[z0,z3,z79,z4,z10,z5,z6]),(0,[z0,z288,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z289,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z78,z6]),(0,[z18,z0,z2,z129,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z92,z6]),(0,[z0,z2,z3,z4,z5,z133,z6]),(0,[z0,z2,z3,z4,z5,z55,z35]),(0,[z0,z290,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z291]),(0,[z0,z2,z3,z4,z5,z292,z6])],[(0,[z0,z2,z158,z3,z47,z4,z6])]],
   [[(0,[z32,z0,z2,z3,z4,z6,z50]),(0,[z20,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z293]),(0,[z0,z2,z3,z294,z4,z5,z6]),(0,[z0,z2,z295,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z296,z5,z6]),(0,[z297,z7,z0,z2,z4,z5,z6]),(0,[z18,z32,z0,z2,z3,z4,z6]),(0,[z193,z0,z12,z2,z3,z5,z6]),(0,[z0,z2,z3,z298,z4,z5,z6]),(0,[z11,z0,z2,z3,z4,z5,z35]),(0,[z0,z2,z299,z3,z4,z5,z6])],[(0,[z74,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z300]),(0,[z0,z2,z3,z9,z4,z5,z6]),(1,[z0,z2,z4,z301,z5,z6]),(0,[z11,z0,z34,z2,z3,z4,z5]),(0,[z0,z119,z2,z3,z4,z5,z6]),(0,[z0,z25,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z302]),(1,[z0,z2,z57,z114,z5,z6]),(0,[z0,z2,z3,z303,z4,z5,z6]),(1,[z0,z304,z2,z3,z5,z6])],[(1,[z0,z284,z2,z3,z5,z6]),(0,[z48,z0,z119,z2,z3,z5,z6]),(0,[z32,z0,z45,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z305]),(0,[z0,z119,z2,z3,z161,z5,z6]),(0,[z0,z2,z3,z4,z66,z26,z6])],[(0,[z74,z0,z2,z3,z80,z5,z6]),(0,[z32,z0,z2,z41,z3,z4,z6]),(0,[z32,z0,z42,z2,z3,z4,z6]),(0,[z32,z0,z2,z3,z114,z4,z6]),(0,[z0,z95,z2,z3,z4,z202,z6]),(0,[z306,z0,z2,z3,z4,z5,z6]),(0,[z0,z307,z2,z3,z4,z5,z6])],[(0,[z18,z0,z2,z4,z308,z5,z6]),(0,[z309,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z310,z5,z6]),(0,[z0,z250,z2,z4,z5,z33,z6]),(0,[z0,z2,z3,z4,z5,z6,z311]),(0,[z0,z59,z2,z3,z4,z6,z258]),(0,[z0,z2,z312,z3,z4,z5,z6])],[(0,[z18,z0,z2,z28,z4,z5,z6]),(0,[z0,z313,z3,z4,z10,z5,z6]),(0,[z0,z2,z57,z3,z4,z5,z163])],[(0,[z7,z0,z183,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z109,z5,z6]),(0,[z0,z2,z3,z314,z4,z10,z6])]],
   [[(1,[z7,z0,z2,z4,z5,z200]),(0,[z7,z0,z2,z4,z5,z167,z6]),(0,[z315,z0,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z57,z3,z4,z6]),(0,[z0,z2,z3,z4,z316,z5,z6]),(0,[z317,z0,z2,z3,z4,z5,z6]),(0,[z0,z36,z2,z3,z4,z5,z29])],[(0,[z0,z2,z3,z318,z4,z5,z6]),(0,[z0,z270,z2,z3,z4,z10,z6]),(1,[z0,z183,z13,z4,z5,z6]),(0,[z0,z59,z36,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z319,z6]),(0,[z0,z2,z3,z320,z4,z5,z6])],[(1,[z0,z2,z3,z4,z321,z6]),(1,[z0,z2,z3,z9,z4,z5]),(0,[z11,z0,z36,z2,z3,z4,z5]),(0,[z0,z2,z3,z114,z4,z5,z6]),(0,[z0,z2,z129,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z5,z322,z6])],[(0,[z18,z0,z1,z2,z4,z5,z6]),(0,[z18,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z234,z3,z4,z5,z6]),(1,[z0,z2,z323,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z324,z6]),(0,[z0,z2,z3,z325,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z326,z6])],[(1,[z0,z282,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z327,z5,z6]),(0,[z0,z2,z3,z4,z140,z5,z35]),(0,[z0,z2,z3,z4,z5,z328,z6]),(0,[z0,z329,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z260]),(0,[z330,z0,z2,z3,z4,z5,z6]),(0,[z331,z0,z2,z3,z4,z5,z6])],[(0,[z107,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z332,z4,z5,z6]),(0,[z11,z7,z0,z2,z4,z5,z6]),(1,[z74,z18,z0,z2,z4,z6]),(1,[z32,z0,z2,z3,z4,z273]),(0,[z0,z2,z3,z4,z5,z83,z6])],[(0,[z32,z0,z2,z3,z4,z31,z6]),(1,[z0,z2,z3,z4,z333,z6]),(0,[z0,z36,z2,z3,z4,z5,z124])],[(0,[z7,z0,z2,z4,z334,z5,z6]),(0,[z74,z20,z0,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z84,z6]),(0,[z0,z2,z335,z3,z4,z5,z6]),(0,[z0,z42,z2,z3,z4,z5,z6]),(0,[z0,z336,z2,z3,z4,z5,z6]),(0,[z0,z337,z2,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z4,z5,z6]),(0,[z338,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z339]),(1,[z0,z2,z3,z4,z5,z106]),(0,[z0,z2,z340,z3,z4,z5,z6])],[(0,[z341,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z12,z2,z4,z5,z6]),(0,[z0,z2,z342,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z343,z35,z6]),(0,[z0,z2,z3,z4,z344,z5,z6])],[(0,[z7,z0,z71,z2,z4,z5,z6]),(0,[z123,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z345,z5,z6]),(0,[z32,z0,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z4,z5,z346,z6]),(1,[z0,z2,z3,z217,z5,z6]),(1,[z0,z34,z3,z4,z5,z29]),(0,[z0,z2,z3,z4,z5,z6,z347]),(0,[z0,z2,z348,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z200,z6]),(0,[z0,z2,z3,z4,z5,z6,z349]),(0,[z0,z2,z3,z4,z5,z6,z350]),(0,[z0,z2,z3,z4,z351,z5,z6])],[(0,[z0,z2,z352,z4,z10,z5,z6]),(0,[z0,z353,z2,z3,z4,z5,z26]),(0,[z0,z2,z3,z4,z5,z6,z354])],[(0,[z355,z74,z0,z2,z3,z4,z6]),(1,[z0,z2,z356,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z357]),(0,[z0,z2,z54,z3,z4,z5,z124])],[(1,[z0,z265,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z358,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z21]),(0,[z359,z18,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z13,z4,z5,z6])],[(0,[z74,z0,z34,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z33,z6]),(0,[z0,z2,z3,z4,z360,z5,z6]),(0,[z0,z2,z67,z3,z4,z5,z6])]],
   [[(0,[z361,z0,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z4,z362,z6]),(0,[z18,z20,z0,z2,z4,z5,z6]),(0,[z0,z2,z363,z3,z4,z5,z6]),(0,[z0,z2,z364,z3,z4,z5,z6]),(0,[z0,z183,z154,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z365,z5,z6]),(0,[z0,z2,z3,z366,z4,z5,z6])],[(1,[z7,z2,z47,z4,z5,z6]),(0,[z0,z2,z269,z3,z4,z321,z6]),(1,[z74,z0,z2,z3,z82,z6]),(0,[z32,z0,z2,z335,z3,z4,z6]),(1,[z0,z3,z4,z5,z102,z6]),(0,[z0,z2,z3,z367,z4,z5,z6]),(0,[z0,z2,z3,z4,z368,z5,z6])],[(1,[z18,z32,z0,z2,z4,z6]),(0,[z0,z369,z2,z3,z4,z10,z5]),(0,[z74,z48,z0,z2,z3,z4,z6]),(0,[z0,z101,z2,z4,z5,z84,z6]),(0,[z0,z2,z3,z4,z5,z370,z6]),(0,[z0,z2,z3,z4,z5,z6,z124]),(0,[z0,z2,z3,z4,z5,z6,z371])],[(0,[z18,z0,z25,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z182]),(0,[z32,z0,z2,z3,z4,z29,z6]),(0,[z0,z2,z3,z4,z5,z6,z372]),(0,[z0,z2,z3,z60,z4,z5,z137])],[(0,[z7,z0,z2,z4,z31,z5,z6]),(0,[z0,z373,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z5,z21,z37]),(0,[z0,z154,z2,z3,z4,z5,z6]),(0,[z0,z183,z2,z3,z4,z333,z6]),(0,[z0,z2,z3,z4,z5,z6,z374]),(0,[z0,z71,z2,z3,z66,z5,z6]),(0,[z0,z2,z375,z3,z4,z5,z6])],[(0,[z18,z2,z269,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z376,z6]),(0,[z0,z2,z3,z377,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z84,z6]),(0,[z0,z12,z2,z3,z5,z6,z137])],[(0,[z0,z2,z3,z378,z4,z5,z6]),(0,[z0,z379,z2,z3,z4,z5,z6])],[(0,[z7,z0,z0,z2,z4,z5,z6]),(0,[z380,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z36,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z5,z163]),(0,[z0,z2,z3,z4,z381,z5,z6]),(0,[z382,z0,z2,z3,z4,z5,z6]),(0,[z0,z383,z2,z3,z4,z5,z6])]],
   [[(0,[z18,z0,z2,z4,z384,z5,z6]),(0,[z0,z2,z3,z385,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z386,z6])],[(0,[z144,z0,z3,z4,z5,z29,z6]),(0,[z0,z2,z225,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(1,[z0,z2,z387,z4,z5,z6]),(0,[z0,z2,z3,z4,z388,z5,z6]),(0,[z389,z0,z2,z3,z4,z5,z6]),(1,[z0,z12,z2,z3,z5,z137])],[(0,[z16,z0,z2,z3,z4,z5,z256]),(0,[z18,z0,z2,z4,z5,z6,z258]),(0,[z0,z2,z3,z49,z4,z5,z6]),(0,[z0,z2,z390,z49,z4,z5,z6]),(0,[z0,z2,z3,z4,z14,z5,z6])],[(0,[z18,z48,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z14,z6]),(0,[z0,z2,z3,z4,z391,z5,z6]),(0,[z0,z392,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z393]),(0,[z0,z2,z3,z4,z5,z394,z6])],[(0,[z0,z2,z3,z4,z395,z5,z6]),(0,[z7,z0,z2,z129,z4,z5,z6]),(1,[z0,z2,z3,z5,z266,z6]),(0,[z396,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z180]),(0,[z0,z36,z2,z3,z4,z5,z55]),(0,[z0,z397,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z65,z5,z83,z6]),(0,[z0,z2,z3,z4,z5,z164,z6])],[(0,[z0,z398,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z33,z6]),(0,[z0,z2,z19,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z6,z21]),(0,[z0,z2,z3,z399,z4,z5,z6])],[(0,[z2,z269,z3,z47,z4,z5,z6]),(0,[z297,z32,z0,z2,z3,z4,z6]),(0,[z400,z32,z0,z2,z3,z4,z6]),(0,[z0,z71,z2,z3,z4,z66,z6]),(0,[z0,z2,z3,z4,z5,z6,z401])],[(0,[z7,z32,z0,z2,z3,z4,z6]),(0,[z0,z398,z2,z3,z47,z4,z6]),(0,[z18,z0,z2,z4,z5,z6,z37]),(0,[z0,z2,z4,z301,z5,z33,z6]),(0,[z0,z2,z3,z4,z402,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z403])]],
   [[(0,[z18,z0,z36,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z404]),(0,[z0,z154,z41,z3,z4,z5,z6]),(0,[z0,z34,z2,z3,z4,z5,z37])],[(0,[z32,z0,z2,z3,z4,z66,z6]),(0,[z11,z2,z3,z4,z5,z6,z21]),(0,[z0,z405,z2,z3,z4,z5,z6]),(0,[z0,z2,z406,z3,z4,z5,z6]),(0,[z0,z407,z2,z3,z4,z5,z6])],[(0,[z193,z0,z2,z3,z10,z5,z6]),(0,[z408,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z88,z3,z4,z5,z6]),(0,[z0,z409,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z410]),(0,[z0,z2,z3,z4,z411,z5,z6]),(0,[z0,z2,z3,z412,z4,z5,z6])],[(0,[z0,z413,z2,z3,z4,z5,z6]),(0,[z0,z414,z2,z3,z4,z5,z6]),(1,[z0,z25,z3,z4,z26,z6]),(0,[z0,z353,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z83,z84,z6]),(0,[z0,z2,z3,z4,z415,z5,z6]),(0,[z0,z2,z54,z3,z4,z5,z55])],[(0,[z7,z0,z2,z28,z4,z5,z6]),(0,[z0,z2,z3,z4,z416,z5,z6]),(0,[z18,z144,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z334,z5,z6]),(0,[z0,z417,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z418,z6]),(0,[z18,z0,z2,z4,z5,z92,z6]),(0,[z2,z3,z4,z31,z5,z33,z6]),(0,[z32,z0,z2,z3,z65,z4,z6]),(0,[z0,z2,z3,z4,z5,z55,z21])],[(0,[z0,z2,z3,z4,z5,z419,z6]),(0,[z74,z0,z420,z2,z3,z4,z6]),(0,[z0,z250,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z421,z4,z5,z6]),(0,[z0,z2,z422,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z202,z6]),(0,[z0,z2,z3,z4,z5,z423,z6]),(0,[z0,z2,z3,z424,z4,z5,z6])],[(0,[z32,z0,z101,z2,z3,z4,z6]),(0,[z0,z59,z2,z3,z4,z5,z21])]],
   [[(0,[z74,z0,z2,z3,z4,z140,z6]),(0,[z11,z0,z2,z3,z4,z5,z21])],[(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z425,z3,z4,z5,z6]),(0,[z193,z0,z95,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z426,z6]),(0,[z20,z0,z12,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z427,z6]),(0,[z0,z428,z2,z3,z4,z5,z6]),(1,[z0,z2,z139,z4,z5,z124]),(0,[z0,z2,z3,z4,z5,z6,z429]),(0,[z0,z12,z2,z3,z4,z5,z92])],[(0,[z74,z0,z2,z3,z4,z82,z6]),(0,[z11,z32,z0,z2,z3,z4,z6])],[(1,[z0,z430,z2,z4,z5,z6]),(0,[z0,z2,z431,z3,z4,z5,z6]),(0,[z0,z2,z4,z31,z5,z149,z6]),(0,[z0,z2,z3,z4,z5,z6,z21]),(0,[z432,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z109,z8,z6]),(0,[z0,z2,z139,z54,z4,z5,z6])],[(0,[z0,z2,z129,z41,z4,z5,z6]),(0,[z433,z0,z2,z3,z4,z5,z6])],[(1,[z0,z178,z2,z3,z4,z5]),(0,[z74,z0,z2,z3,z4,z6,z434]),(0,[z0,z2,z435,z3,z4,z5,z6]),(0,[z0,z2,z436,z3,z4,z5,z6]),(0,[z0,z2,z437,z3,z4,z5,z6]),(0,[z0,z2,z3,z438,z4,z5,z6])],[(0,[z0,z2,z439,z3,z4,z5,z6]),(0,[z440,z18,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z80,z4,z5,z6]),(0,[z0,z2,z3,z4,z109,z83,z6]),(0,[z0,z441,z2,z3,z4,z5,z6]),(0,[z0,z442,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z443,z5,z6])],[(1,[z0,z2,z3,z4,z362,z6]),(0,[z7,z0,z12,z2,z4,z5,z6]),(1,[z18,z2,z269,z4,z5,z6]),(0,[z0,z444,z2,z3,z4,z5,z6]),(0,[z0,z2,z445,z3,z4,z5,z6])]],
   [[(0,[z74,z0,z95,z2,z3,z4,z6]),(0,[z0,z446,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z447,z6])],[(0,[z18,z0,z2,z4,z5,z55,z6]),(0,[z0,z71,z2,z3,z5,z92,z6]),(0,[z0,z448,z2,z3,z4,z5,z6])],[(0,[z0,z430,z2,z28,z4,z5,z6]),(0,[z193,z0,z119,z2,z3,z5,z6]),(0,[z74,z0,z2,z54,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z109,z6]),(1,[z0,z2,z3,z4,z343,z6]),(0,[z0,z2,z3,z267,z4,z5,z6]),(0,[z0,z2,z3,z4,z8,z26,z6]),(0,[z0,z2,z449,z3,z4,z5,z6])],[(0,[z450,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z5,z21]),(0,[z0,z12,z2,z3,z4,z5,z137])],[(0,[z32,z0,z2,z3,z4,z6,z137]),(0,[z0,z451,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z66,z8,z6]),(0,[z0,z12,z2,z3,z60,z5,z6])],[(0,[z48,z2,z3,z49,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z452,z6]),(0,[z0,z95,z2,z356,z4,z5,z6])],[(0,[z0,z240,z2,z3,z4,z5,z6]),(0,[z0,z453,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z35,z6]),(0,[z0,z2,z3,z4,z5,z29,z21]),(0,[z0,z2,z41,z3,z4,z5,z454]),(0,[z0,z95,z2,z3,z89,z5,z6]),(0,[z0,z2,z3,z60,z4,z5,z29]),(0,[z0,z2,z3,z4,z455,z5,z6])],[(0,[z0,z430,z2,z3,z4,z5,z6]),(0,[z0,z2,z456,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z457,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z256]),(0,[z144,z0,z3,z161,z4,z5,z6]),(0,[z458,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z393,z6]),(0,[z0,z2,z3,z4,z459,z5,z6]),(0,[z0,z34,z2,z3,z4,z5,z6]),(0,[z0,z42,z2,z3,z4,z460,z6])],[(0,[z17,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z25,z2,z4,z5,z6]),(0,[z461,z18,z0,z2,z4,z5,z6]),(0,[z18,z0,z95,z2,z4,z5,z6]),(0,[z193,z2,z3,z4,z10,z5,z6]),(0,[z74,z0,z119,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z462,z6]),(0,[z0,z2,z463,z3,z4,z5,z6]),(1,[z0,z59,z2,z3,z4,z258])],[(0,[z40,z7,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z10,z6]),(0,[z0,z464,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z5,z167])],[(0,[z7,z0,z2,z4,z5,z84,z6]),(0,[z0,z2,z3,z4,z5,z6,z434]),(0,[z0,z59,z2,z3,z4,z5,z35]),(1,[z0,z2,z3,z4,z460,z6])],[(0,[z0,z2,z3,z465,z4,z5,z6]),(0,[z466,z0,z2,z3,z4,z5,z6]),(0,[z0,z59,z34,z2,z3,z4,z5]),(0,[z0,z467,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z468,z6]),(0,[z0,z2,z3,z469,z4,z5,z6])],[(0,[z470,z0,z2,z3,z4,z5,z6])],[(0,[z144,z0,z28,z3,z4,z5,z6]),(0,[z18,z0,z2,z4,z140,z5,z6]),(1,[z0,z369,z2,z3,z4,z5]),(0,[z0,z471,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z472,z4,z5,z6]),(0,[z0,z473,z2,z3,z4,z5,z6]),(0,[z0,z101,z2,z3,z4,z84,z6]),(0,[z0,z2,z474,z3,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z49,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z258]),(0,[z7,z0,z2,z4,z14,z5,z6]),(0,[z0,z2,z3,z4,z308,z5,z6]),(0,[z193,z48,z2,z3,z4,z5,z6]),(0,[z0,z475,z2,z3,z4,z5,z6]),(0,[z20,z0,z36,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z333,z5,z6])],[(0,[z7,z0,z2,z476,z4,z5,z6]),(0,[z7,z48,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5,z228]),(0,[z32,z0,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z477,z4,z5,z6]),(0,[z0,z95,z2,z387,z4,z5,z6]),(0,[z0,z119,z2,z3,z89,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z478]),(0,[z0,z479,z2,z3,z4,z5,z6]),(0,[z0,z480,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z24,z5,z83])],[(1,[z0,z398,z2,z3,z4,z6]),(0,[z18,z0,z119,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z29,z6]),(0,[z0,z2,z3,z4,z481,z5,z6]),(0,[z0,z2,z3,z4,z109,z5,z6]),(0,[z0,z2,z3,z4,z56,z5,z6])],[(0,[z7,z0,z2,z4,z5,z33,z6]),(1,[z0,z313,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z482]),(0,[z32,z0,z2,z3,z4,z166,z6]),(1,[z0,z483,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z484,z6]),(0,[z0,z485,z2,z3,z4,z5,z6]),(0,[z0,z101,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z167,z6])],[(0,[z486,z0,z2,z3,z4,z5,z6]),(0,[z487,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z35,z6]),(0,[z0,z2,z3,z4,z5,z488,z6]),(0,[z0,z2,z3,z4,z489,z5,z6])],[(0,[z16,z0,z1,z3,z4,z5,z6]),(0,[z0,z490,z2,z3,z4,z5,z6]),(1,[z48,z2,z3,z49,z5,z6]),(0,[z0,z2,z3,z491,z4,z5,z6]),(0,[z492,z32,z0,z2,z3,z4,z6]),(1,[z0,z2,z4,z5,z141,z6]),(0,[z0,z493,z2,z3,z4,z5,z6]),(1,[z0,z353,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z494,z5,z6]),(0,[z0,z2,z3,z495,z4,z5,z6])],[(0,[z7,z0,z36,z2,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z0,z2,z390,z3,z4,z5,z6]),(0,[z32,z0,z2,z129,z3,z4,z6]),(0,[z0,z2,z496,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z497,z6]),(0,[z0,z2,z3,z4,z5,z6,z498]),(0,[z0,z2,z3,z140,z5,z111,z6])],[(0,[z0,z499,z2,z3,z4,z5,z6]),(0,[z0,z500,z2,z3,z4,z5,z6]),(0,[z0,z2,z501,z3,z4,z5,z6]),(0,[z0,z2,z3,z502,z4,z5,z6])]],
   [[(1,[z0,z2,z4,z5,z149,z6]),(0,[z0,z2,z139,z3,z4,z5,z124])],[(0,[z0,z46,z2,z3,z4,z5,z6]),(0,[z0,z2,z269,z3,z4,z201,z6]),(1,[z0,z2,z3,z4,z503,z6])],[(0,[z7,z144,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z504,z6]),(0,[z0,z2,z3,z4,z505,z5,z6]),(0,[z0,z2,z3,z4,z5,z29,z35]),(0,[z0,z2,z3,z4,z5,z460,z6])],[(0,[z0,z1,z2,z254,z4,z5,z6]),(0,[z18,z0,z2,z4,z66,z5,z6]),(0,[z0,z506,z3,z4,z5,z6,z21])],[(1,[z11,z2,z3,z4,z5,z21]),(0,[z0,z2,z387,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z507,z6])],[(0,[z215,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z508]),(0,[z0,z36,z2,z3,z4,z140,z5]),(0,[z0,z2,z3,z4,z5,z509,z6]),(0,[z0,z71,z2,z3,z4,z83,z6]),(0,[z510,z0,z2,z3,z4,z5,z6])],[(0,[z0,z119,z2,z3,z4,z5,z393]),(0,[z0,z25,z3,z4,z5,z26,z6]),(0,[z0,z511,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z512,z6]),(1,[z0,z2,z3,z4,z241,z6]),(0,[z74,z0,z2,z3,z4,z6,z258]),(0,[z0,z2,z3,z4,z5,z273,z6]),(0,[z0,z119,z2,z3,z4,z5,z180]),(0,[z0,z2,z3,z4,z66,z167,z6])]],
   [[(0,[z0,z2,z3,z513,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z514,z6]),(0,[z0,z2,z3,z4,z515,z5,z6]),(0,[z32,z0,z2,z3,z4,z83,z6]),(0,[z0,z2,z516,z3,z4,z5,z6]),(0,[z0,z2,z41,z4,z5,z84,z6])],[(0,[z0,z2,z3,z4,z5,z517,z6]),(0,[z0,z2,z3,z4,z5,z518,z6]),(0,[z0,z2,z3,z4,z5,z519,z6])],[(0,[z74,z0,z2,z269,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z89,z6]),(1,[z0,z2,z3,z4,z5,z273]),(0,[z0,z2,z3,z520,z4,z5,z6]),(0,[z0,z3,z161,z4,z89,z5,z6]),(0,[z0,z521,z2,z3,z4,z5,z6])],[(0,[z359,z0,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z148,z4,z6]),(0,[z0,z522,z2,z3,z4,z5,z6]),(0,[z0,z2,z523,z3,z4,z5,z6]),(0,[z0,z2,z3,z524,z4,z5,z6]),(0,[z0,z525,z2,z3,z4,z5,z6]),(0,[z526,z0,z2,z3,z4,z5,z6]),(0,[z0,z71,z2,z3,z65,z5,z6])],[(0,[z0,z527,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z528,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z321,z6]),(0,[z74,z0,z2,z3,z4,z6,z37]),(0,[z32,z0,z2,z3,z4,z5,z50]),(0,[z0,z529,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z530,z6]),(1,[z0,z101,z2,z4,z84,z6]),(0,[z0,z2,z3,z4,z5,z6,z531]),(0,[z0,z2,z3,z532,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z533,z6])],[(1,[z7,z0,z2,z4,z5,z6]),(0,[z7,z2,z3,z47,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z534]),(0,[z0,z2,z41,z4,z14,z5,z6]),(1,[z0,z142,z2,z3,z4,z5])],[(0,[z74,z7,z0,z2,z4,z5,z6]),(0,[z355,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z154,z2,z3,z4,z6]),(0,[z535,z32,z0,z2,z3,z4,z6]),(0,[z0,z12,z2,z3,z4,z5,z29]),(0,[z0,z2,z3,z4,z5,z6,z536])],[(0,[z7,z0,z2,z4,z5,z55,z6]),(0,[z0,z183,z2,z3,z4,z503,z6]),(0,[z0,z2,z3,z4,z537,z5,z6]),(0,[z0,z2,z57,z41,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z538,z6]),(0,[z539,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z162,z7,z0,z2,z4,z5,z6]),(0,[z0,z540,z2,z3,z4,z5,z6]),(0,[z0,z541,z2,z3,z4,z5,z6]),(0,[z0,z45,z25,z3,z4,z5,z6]),(0,[z542,z0,z2,z3,z4,z5,z6]),(0,[z0,z543,z2,z3,z4,z5,z6])],[(0,[z544,z18,z0,z2,z4,z5,z6]),(0,[z32,z0,z12,z2,z3,z4,z6]),(0,[z0,z262,z2,z3,z4,z5,z6]),(0,[z545,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z454,z6]),(0,[z0,z95,z3,z4,z89,z5,z6]),(0,[z0,z546,z2,z3,z4,z5,z6]),(0,[z0,z59,z2,z3,z4,z5,z258])],[(0,[z0,z2,z3,z4,z241,z5,z6]),(0,[z547,z74,z0,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z92,z6]),(0,[z32,z32,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z548,z5,z6])],[(0,[z0,z2,z3,z4,z549,z5,z6]),(0,[z18,z0,z34,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z384,z5,z6]),(0,[z18,z0,z2,z269,z4,z5,z6]),(0,[z0,z2,z3,z4,z550,z5,z6]),(0,[z0,z2,z3,z4,z551,z5,z6])],[(0,[z16,z32,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z552,z6]),(0,[z18,z0,z2,z4,z5,z553,z6]),(0,[z0,z2,z3,z4,z5,z554,z6]),(0,[z0,z95,z2,z3,z5,z83,z6]),(0,[z0,z45,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z66,z109,z6])],[(0,[z0,z555,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z6,z124]),(0,[z0,z2,z3,z4,z5,z6,z258]),(0,[z0,z2,z3,z556,z4,z5,z6])],[(0,[z0,z2,z3,z476,z4,z5,z6]),(0,[z0,z2,z3,z109,z217,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z557]),(0,[z0,z2,z139,z3,z4,z5,z55]),(0,[z0,z59,z2,z67,z4,z5,z6])],[(0,[z7,z0,z95,z2,z4,z5,z6]),(0,[z74,z0,z45,z2,z3,z4,z6]),(0,[z0,z2,z558,z3,z4,z5,z6]),(0,[z559,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z16,z74,z0,z2,z3,z4,z6]),(0,[z0,z115,z2,z4,z10,z5,z6]),(0,[z547,z0,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z41,z3,z4,z6]),(0,[z74,z0,z42,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z114,z4,z6]),(0,[z0,z2,z3,z4,z5,z33,z6]),(0,[z32,z0,z2,z139,z3,z4,z6]),(0,[z32,z0,z2,z3,z60,z4,z6]),(1,[z0,z2,z129,z4,z8,z6])],[(0,[z0,z1,z2,z131,z4,z5,z6]),(0,[z191,z7,z0,z2,z4,z5,z6]),(0,[z193,z7,z0,z2,z4,z5,z6]),(0,[z18,z0,z2,z161,z4,z5,z6]),(0,[z0,z2,z3,z79,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z76,z6]),(0,[z0,z560,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z561,z6]),(0,[z0,z71,z2,z3,z4,z5,z6])],[(0,[z16,z0,z36,z3,z4,z5,z6]),(0,[z144,z0,z1,z3,z4,z5,z6]),(0,[z0,z562,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z362,z5,z6]),(0,[z380,z7,z0,z2,z4,z5,z6]),(0,[z62,z32,z0,z2,z3,z4,z6]),(0,[z563,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z37]),(0,[z0,z59,z2,z3,z4,z83,z6]),(0,[z0,z2,z3,z4,z5,z6,z564])],[(0,[z18,z0,z2,z4,z5,z6,z137]),(0,[z40,z74,z0,z2,z3,z4,z6]),(0,[z32,z0,z25,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z260,z6]),(0,[z0,z2,z3,z4,z565,z5,z6]),(0,[z0,z2,z3,z4,z566,z5,z6])],[(0,[z0,z2,z567,z3,z4,z5,z6]),(0,[z16,z18,z0,z2,z4,z5,z6]),(0,[z0,z2,z568,z3,z4,z5,z6]),(0,[z0,z369,z2,z3,z4,z5,z6]),(0,[z74,z0,z2,z57,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z569,z6])],[(0,[z7,z0,z2,z4,z140,z5,z6]),(0,[z570,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z571,z6]),(0,[z572,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z573]),(0,[z0,z2,z3,z4,z140,z5,z258])],[(0,[z0,z178,z2,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z47,z4,z6]),(0,[z74,z0,z2,z3,z4,z55,z6]),(0,[z0,z2,z3,z574,z4,z5,z6]),(0,[z575,z0,z2,z3,z4,z5,z6]),(0,[z0,z42,z119,z2,z3,z5,z6]),(0,[z0,z42,z2,z3,z4,z489,z6]),(0,[z0,z2,z4,z5,z84,z6,z124])],[(0,[z0,z119,z2,z3,z5,z83,z6])]],
   [[(0,[z7,z0,z576,z2,z4,z5,z6]),(0,[z7,z0,z119,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z109,z5,z6]),(0,[z18,z0,z45,z2,z4,z5,z6]),(0,[z0,z2,z3,z352,z4,z5,z6]),(0,[z577,z0,z2,z3,z4,z5,z6]),(0,[z73,z74,z0,z2,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z167,z6]),(0,[z0,z2,z3,z4,z5,z6,z578]),(0,[z0,z2,z54,z129,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z92,z6]),(0,[z0,z2,z579,z3,z4,z5,z6])],[(0,[z0,z580,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z489,z6])],[(1,[z0,z2,z254,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z35,z6]),(0,[z18,z0,z2,z47,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z31,z6]),(0,[z0,z2,z3,z4,z5,z6,z50]),(1,[z0,z2,z4,z5,z6,z216]),(0,[z0,z2,z3,z4,z5,z581,z6]),(0,[z0,z582,z2,z3,z4,z5,z6]),(0,[z583,z0,z2,z3,z4,z5,z6]),(0,[z0,z121,z2,z3,z109,z5,z6]),(0,[z0,z2,z3,z4,z5,z584,z6]),(0,[z0,z2,z57,z114,z4,z5,z6])],[(0,[z0,z2,z3,z585,z4,z5,z6]),(0,[z0,z2,z3,z4,z586,z5,z6]),(0,[z297,z0,z2,z3,z4,z5,z6]),(0,[z400,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z390,z4,z5,z6])],[(0,[z18,z0,z2,z65,z4,z5,z6]),(0,[z48,z0,z2,z3,z5,z92,z6]),(0,[z32,z0,z183,z2,z3,z4,z6]),(0,[z0,z483,z2,z3,z4,z5,z6]),(0,[z0,z119,z3,z161,z4,z5,z6]),(0,[z0,z587,z2,z3,z4,z5,z6]),(0,[z0,z2,z129,z3,z4,z8,z6])],[(0,[z0,z1,z2,z3,z4,z224,z6]),(1,[z7,z0,z2,z4,z5,z228]),(0,[z18,z0,z2,z57,z4,z5,z6]),(0,[z0,z2,z588,z3,z4,z5,z6]),(1,[z0,z2,z213,z4,z5,z6]),(0,[z589,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z590,z5,z6])],[(0,[z0,z183,z3,z13,z4,z5,z6]),(0,[z0,z2,z3,z591,z4,z5,z6]),(0,[z0,z2,z3,z4,z592,z5,z6]),(0,[z0,z2,z3,z4,z8,z83,z6])],[(0,[z0,z2,z3,z4,z5,z35,z37]),(0,[z0,z41,z3,z13,z4,z5,z6]),(0,[z0,z2,z3,z267,z13,z5,z6]),(0,[z0,z593,z2,z3,z4,z5,z6]),(0,[z0,z2,z594,z3,z4,z5,z6])]],
   [[(0,[z32,z0,z2,z3,z13,z4,z6]),(0,[z0,z2,z3,z4,z595,z5,z6]),(0,[z0,z2,z3,z4,z596,z5,z6]),(0,[z0,z2,z3,z4,z597,z5,z6]),(0,[z0,z2,z3,z4,z5,z598,z6])],[(0,[z7,z0,z2,z4,z66,z5,z6]),(1,[z0,z262,z2,z3,z5,z6]),(0,[z0,z42,z2,z57,z4,z5,z6]),(0,[z0,z2,z3,z4,z24,z5,z6]),(0,[z0,z59,z2,z3,z4,z5,z167])],[(1,[z0,z2,z3,z4,z5,z200]),(0,[z0,z2,z3,z4,z599,z5,z6]),(0,[z0,z71,z2,z3,z49,z5,z6]),(0,[z0,z2,z3,z4,z5,z600,z6]),(0,[z601,z0,z2,z3,z4,z5,z6])],[(0,[z440,z0,z2,z3,z4,z5,z6]),(0,[z118,z32,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z602]),(0,[z0,z2,z57,z3,z14,z5,z6])],[(0,[z32,z144,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z26,z83,z6]),(0,[z0,z603,z2,z3,z4,z5,z6]),(0,[z0,z2,z604,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z55,z6]),(0,[z0,z12,z2,z3,z5,z83,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z605,z6]),(0,[z7,z0,z2,z4,z5,z6,z228]),(0,[z0,z2,z3,z4,z606,z5,z6]),(0,[z0,z2,z54,z3,z4,z5,z6])],[(0,[z0,z46,z2,z28,z3,z4,z6]),(0,[z0,z2,z57,z13,z4,z5,z6]),(0,[z0,z607,z2,z3,z4,z5,z6]),(0,[z0,z59,z2,z3,z4,z66,z6]),(0,[z0,z59,z2,z3,z4,z5,z6])],[(0,[z74,z0,z2,z3,z4,z29,z6]),(0,[z32,z0,z2,z3,z161,z4,z6]),(0,[z32,z0,z71,z2,z3,z4,z6]),(0,[z11,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z57,z3,z114,z5,z6])]],
   [[(0,[z74,z0,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z4,z5,z608,z6]),(0,[z0,z609,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z610,z5,z6])],[(0,[z74,z11,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z301,z5,z6]),(0,[z0,z2,z3,z4,z5,z611,z6]),(0,[z0,z25,z2,z323,z4,z5,z6]),(0,[z0,z2,z3,z612,z4,z5,z6]),(0,[z0,z2,z613,z3,z4,z5,z6])],[(0,[z0,z2,z3,z614,z4,z5,z6]),(0,[z0,z2,z3,z4,z615,z5,z6]),(1,[z32,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z20,z0,z2,z3,z4,z5,z35]),(0,[z0,z154,z2,z41,z4,z5,z6]),(0,[z0,z45,z2,z3,z4,z109,z6])],[(0,[z16,z0,z95,z3,z4,z5,z6]),(0,[z0,z2,z3,z616,z4,z5,z6]),(0,[z20,z0,z34,z2,z3,z4,z5]),(0,[z0,z2,z617,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z618,z5,z6])],[(1,[z0,z2,z3,z4,z174,z6]),(0,[z0,z2,z3,z4,z5,z102,z6]),(1,[z0,z2,z3,z4,z5,z454]),(0,[z0,z95,z2,z3,z4,z530,z6]),(0,[z0,z2,z139,z4,z5,z6,z124]),(0,[z0,z2,z3,z4,z5,z6,z619]),(0,[z0,z2,z3,z620,z4,z5,z6])],[(1,[z0,z2,z3,z4,z201,z6]),(0,[z0,z2,z621,z3,z4,z5,z6]),(0,[z0,z622,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z623,z5,z6])],[(0,[z461,z0,z2,z3,z4,z5,z6]),(0,[z18,z0,z2,z54,z4,z5,z6]),(1,[z74,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z35,z6,z21]),(0,[z0,z483,z2,z3,z4,z6,z21]),(0,[z0,z183,z2,z41,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z624,z6])],[(0,[z144,z0,z36,z3,z4,z5,z6]),(0,[z74,z74,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z625,z6]),(0,[z0,z2,z3,z60,z4,z5,z124]),(0,[z0,z626,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z627,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z628,z0,z2,z3,z4,z5,z6]),(0,[z7,z0,z34,z2,z4,z5,z6]),(0,[z7,z0,z2,z269,z4,z5,z6]),(0,[z629,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z21,z124]),(0,[z0,z2,z41,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z109,z84,z6])],[(1,[z18,z0,z2,z4,z5,z6]),(0,[z18,z11,z0,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z8,z5,z6]),(1,[z32,z2,z3,z4,z31,z6]),(0,[z0,z2,z3,z630,z4,z5,z6]),(0,[z0,z2,z631,z3,z4,z5,z6]),(0,[z0,z2,z3,z323,z4,z5,z6]),(0,[z0,z2,z3,z4,z8,z5,z6]),(0,[z0,z2,z3,z4,z140,z5,z6])],[(0,[z0,z2,z3,z60,z4,z140,z5])],[(0,[z0,z632,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z26,z84,z6])],[(0,[z16,z0,z2,z3,z4,z5,z70]),(0,[z0,z633,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z141,z6,z21]),(0,[z0,z2,z3,z4,z5,z29,z6]),(0,[z0,z2,z3,z4,z634,z5,z6])],[(0,[z20,z7,z0,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z26,z6]),(0,[z193,z32,z0,z2,z3,z4,z6]),(0,[z2,z3,z49,z4,z10,z5,z6])],[(0,[z0,z2,z3,z635,z4,z5,z6]),(0,[z32,z0,z2,z3,z49,z4,z6]),(0,[z0,z2,z3,z49,z5,z83,z6]),(0,[z0,z636,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z35,z6]),(0,[z0,z34,z2,z3,z4,z5,z29]),(0,[z0,z2,z54,z4,z5,z84,z6]),(0,[z0,z71,z12,z2,z3,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z6,z37]),(0,[z74,z7,z0,z2,z3,z4,z6]),(0,[z637,z0,z2,z3,z4,z5,z6]),(0,[z638,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z639,z5,z6])],[(0,[z74,z0,z2,z3,z65,z4,z6]),(0,[z20,z11,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z640,z5,z6]),(0,[z0,z2,z3,z4,z5,z641,z6]),(0,[z0,z42,z2,z3,z14,z5,z6]),(0,[z0,z2,z642,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z643])],[(0,[z0,z2,z3,z644,z4,z5,z6]),(0,[z193,z74,z0,z2,z3,z4,z6]),(0,[z195,z74,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z66,z84,z6]),(0,[z645,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z646,z6])],[(1,[z0,z115,z2,z4,z5,z6]),(0,[z74,z0,z101,z2,z3,z4,z6]),(0,[z32,z0,z475,z2,z3,z4,z6]),(0,[z0,z34,z3,z4,z5,z29,z6]),(0,[z0,z2,z3,z4,z5,z647,z6]),(0,[z0,z2,z648,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z224,z6]),(0,[z0,z313,z2,z3,z4,z5,z6]),(0,[z0,z649,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z356,z4,z5,z6]),(0,[z0,z2,z3,z4,z650,z5,z6]),(0,[z0,z2,z651,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z652,z5,z6]),(0,[z653,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z314,z4,z5,z6]),(0,[z0,z2,z3,z194,z4,z5,z6]),(0,[z32,z0,z2,z3,z574,z4,z6]),(0,[z0,z2,z654,z3,z4,z5,z6]),(0,[z0,z42,z2,z3,z114,z5,z6])],[(0,[z655,z0,z2,z3,z4,z5,z6]),(0,[z315,z7,z0,z2,z4,z5,z6]),(1,[z74,z7,z0,z2,z4,z6]),(0,[z7,z0,z45,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z92,z6]),(0,[z193,z18,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z656,z5,z6]),(1,[z0,z2,z4,z515,z5,z6]),(0,[z0,z2,z49,z4,z515,z5,z6]),(0,[z0,z2,z3,z5,z266,z6,z21]),(0,[z657,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z129,z13,z4,z5,z6]),(0,[z0,z2,z3,z4,z530,z5,z6]),(0,[z0,z2,z3,z4,z66,z5,z6]),(0,[z0,z2,z3,z4,z5,z111,z6])],[(0,[z1,z2,z28,z3,z4,z5,z6]),(0,[z486,z7,z0,z2,z4,z5,z6]),(0,[z0,z270,z2,z3,z4,z5,z6]),(1,[z0,z2,z558,z4,z5,z6]),(0,[z0,z2,z3,z5,z83,z92,z6]),(0,[z0,z2,z3,z117,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z47,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z658]),(0,[z0,z304,z2,z3,z140,z5,z6])],[(0,[z32,z0,z2,z28,z3,z4,z6]),(0,[z18,z7,z0,z2,z4,z5,z6]),(0,[z0,z659,z2,z3,z4,z5,z6]),(0,[z0,z660,z2,z3,z4,z5,z6]),(0,[z661,z0,z2,z3,z4,z5,z6]),(0,[z0,z662,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z663,z6]),(0,[z0,z2,z3,z4,z664,z5,z6]),(0,[z0,z665,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z666,z6])],[(0,[z0,z2,z3,z4,z5,z6,z228]),(0,[z32,z0,z119,z2,z3,z4,z6]),(0,[z492,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z103,z4,z31,z5,z6]),(0,[z0,z2,z129,z4,z5,z6,z124]),(0,[z0,z667,z2,z3,z4,z5,z6])],[(0,[z668,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z269,z3,z4,z5,z6]),(0,[z0,z2,z669,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z670,z6])],[(0,[z0,z282,z2,z3,z4,z5,z6]),(0,[z18,z0,z101,z2,z4,z5,z6]),(0,[z0,z142,z2,z3,z4,z5,z83])],[(0,[z0,z284,z2,z3,z4,z5,z6]),(0,[z0,z671,z2,z3,z4,z5,z6]),(0,[z0,z506,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z672,z6]),(0,[z0,z2,z3,z4,z5,z673,z6]),(0,[z0,z2,z3,z60,z4,z5,z55]),(0,[z0,z2,z3,z4,z5,z6,z674])],[(1,[z144,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z10,z5,z83,z6]),(0,[z74,z0,z2,z3,z4,z109,z6]),(1,[z0,z2,z3,z4,z6,z252]),(0,[z0,z2,z3,z675,z4,z5,z6]),(1,[z0,z45,z3,z4,z109,z6]),(0,[z0,z676,z2,z3,z4,z5,z6])],[(0,[z18,z0,z2,z4,z5,z167,z6]),(0,[z0,z2,z3,z528,z4,z5,z6]),(0,[z0,z2,z3,z4,z677,z5,z6]),(0,[z0,z678,z2,z3,z4,z5,z6]),(0,[z0,z2,z679,z3,z4,z5,z6])]],
   [[(0,[z144,z0,z95,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z74,z0,z2,z3,z4,z6,z137]),(0,[z0,z104,z2,z3,z13,z5,z6])],[(0,[z0,z154,z2,z13,z4,z5,z6]),(0,[z0,z36,z2,z3,z4,z5,z37]),(0,[z680,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z681,z4,z5,z6])],[(0,[z237,z74,z0,z2,z3,z4,z6]),(0,[z0,z420,z2,z3,z4,z5,z6]),(0,[z74,z0,z59,z2,z3,z4,z6]),(0,[z247,z32,z0,z2,z3,z4,z6]),(0,[z248,z32,z0,z2,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z273,z6]),(0,[z0,z3,z4,z5,z29,z6,z37]),(0,[z0,z2,z3,z4,z682,z5,z6]),(0,[z0,z683,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z684,z4,z5,z6])],[(1,[z18,z7,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z685,z6]),(0,[z0,z2,z3,z4,z343,z5,z6]),(0,[z0,z2,z3,z4,z5,z503,z6]),(0,[z0,z2,z3,z4,z686,z5,z6]),(0,[z0,z687,z2,z3,z4,z5,z6]),(0,[z0,z2,z114,z4,z14,z5,z6]),(0,[z0,z688,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z689,z5,z6]),(0,[z0,z2,z3,z65,z4,z83,z6])],[(0,[z18,z0,z2,z4,z89,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z6]),(1,[z193,z2,z3,z10,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z690]),(0,[z0,z2,z3,z691,z4,z5,z6]),(0,[z692,z0,z2,z3,z4,z5,z6])],[(0,[z0,z183,z2,z13,z4,z5,z6]),(0,[z0,z2,z3,z4,z167,z6,z258])],[(0,[z544,z0,z2,z3,z4,z5,z6]),(0,[z0,z104,z2,z3,z4,z5,z6]),(0,[z0,z36,z3,z4,z5,z6,z37])],[(0,[z0,z2,z3,z4,z5,z553,z6]),(0,[z0,z2,z693,z3,z4,z5,z6]),(1,[z0,z121,z2,z3,z5,z6]),(0,[z0,z12,z2,z3,z4,z5,z124])]],
   [[(0,[z0,z2,z558,z4,z5,z35,z6]),(0,[z0,z25,z2,z213,z4,z5,z6])],[(0,[z17,z32,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z694,z5,z6]),(0,[z0,z2,z22,z4,z5,z6,z21]),(0,[z0,z2,z3,z4,z695,z5,z6]),(0,[z0,z3,z4,z109,z5,z26,z6])],[(0,[z0,z2,z3,z4,z5,z6,z696]),(1,[z7,z32,z0,z2,z4,z6]),(0,[z247,z18,z0,z2,z4,z5,z6]),(0,[z18,z0,z154,z2,z4,z5,z6]),(0,[z0,z697,z2,z3,z4,z5,z6]),(1,[z74,z32,z2,z3,z4,z6]),(0,[z0,z2,z3,z698,z4,z5,z6])],[(0,[z535,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z70]),(0,[z18,z0,z59,z2,z4,z5,z6]),(0,[z193,z0,z2,z3,z5,z92,z6]),(0,[z32,z0,z2,z3,z4,z84,z6]),(0,[z0,z2,z13,z4,z5,z84,z6]),(0,[z0,z2,z3,z4,z5,z6,z699]),(0,[z0,z2,z700,z3,z4,z5,z6]),(0,[z0,z2,z54,z4,z5,z55,z6]),(0,[z0,z12,z2,z3,z4,z140,z5])],[(0,[z0,z576,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z54,z4,z5,z6]),(0,[z18,z0,z2,z4,z10,z5,z6]),(0,[z18,z0,z2,z60,z4,z5,z6]),(1,[z0,z2,z3,z314,z4,z6]),(1,[z0,z2,z3,z4,z133,z6]),(0,[z0,z2,z3,z161,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z701,z6])],[(1,[z0,z130,z2,z3,z4,z5]),(0,[z0,z702,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z703,z6]),(0,[z74,z0,z0,z2,z3,z4,z6]),(0,[z17,z74,z0,z2,z3,z4,z6]),(0,[z0,z36,z34,z3,z4,z5,z6]),(0,[z704,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z65,z83,z6])],[(0,[z0,z2,z131,z3,z4,z5,z6]),(1,[z0,z2,z352,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z137]),(0,[z0,z2,z3,z4,z5,z6,z705]),(0,[z0,z304,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z33,z6]),(1,[z0,z506,z3,z4,z5,z6]),(0,[z0,z706,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z18,z0,z130,z2,z4,z5]),(0,[z74,z0,z707,z3,z4,z6])],[(0,[z18,z0,z2,z4,z5,z6]),(0,[z16,z430,z28,z4,z5,z6]),(0,[z0,z2,z708,z4,z5,z6]),(0,[z653,z2,z3,z4,z5,z21])],[(0,[z0,z2,z3,z709,z4,z5]),(0,[z193,z168,z2,z3,z5,z6]),(0,[z32,z0,z3,z79,z4,z6]),(0,[z74,z572,z2,z3,z4,z6]),(0,[z0,z183,z13,z4,z503,z6]),(1,[z0,z3,z4,z5,z710])],[(0,[z16,z178,z28,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z711]),(0,[z74,z0,z712,z3,z4,z6]),(0,[z0,z506,z3,z4,z133,z6]),(0,[z0,z119,z3,z424,z5,z6]),(0,[z0,z2,z713,z3,z4,z6])],[(0,[z7,z0,z46,z2,z4,z6])],[(0,[z0,z2,z3,z4,z5,z714]),(0,[z0,z25,z213,z4,z26,z6]),(0,[z0,z2,z3,z164,z92,z6])],[(0,[z0,z2,z715,z4,z5,z6]),(0,[z0,z716,z2,z3,z4,z5])],[(0,[z7,z0,z282,z2,z5,z6]),(0,[z7,z0,z2,z4,z5,z717]),(0,[z0,z718,z3,z4,z5,z6]),(0,[z193,z3,z79,z10,z5,z6]),(0,[z0,z2,z3,z5,z83,z393]),(0,[z0,z719,z3,z4,z5,z6]),(0,[z0,z2,z3,z720,z5,z6])],[(0,[z0,z2,z3,z82,z8,z6]),(0,[z0,z506,z22,z4,z5,z6])],[(0,[z74,z2,z3,z4,z721,z6]),(0,[z32,z0,z3,z4,z102,z6]),(0,[z32,z0,z36,z3,z4,z37]),(0,[z32,z0,z2,z3,z60,z92]),(0,[z32,z0,z121,z2,z3,z6]),(0,[z271,z0,z95,z3,z5,z6]),(0,[z0,z2,z722,z4,z5,z6]),(0,[z0,z2,z117,z4,z66,z6])],[(0,[z0,z2,z723,z4,z5,z6]),(0,[z0,z2,z3,z4,z724,z6]),(0,[z0,z2,z3,z725,z5,z6]),(0,[z726,z0,z2,z4,z5,z6]),(0,[z18,z0,z121,z2,z5,z6]),(0,[z11,z2,z3,z4,z5,z727]),(0,[z0,z2,z114,z728,z5,z6])],[(0,[z0,z2,z3,z4,z224,z6]),(0,[z0,z2,z729,z4,z5,z6]),(0,[z730,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z731,z217,z5])],[(0,[z0,z2,z732,z4,z5,z6]),(0,[z0,z2,z3,z412,z66,z6])],[(0,[z74,z7,z0,z2,z4,z6]),(0,[z18,z0,z2,z60,z5,z92]),(0,[z0,z2,z3,z4,z733,z6]),(0,[z0,z2,z390,z4,z5,z734]),(0,[z2,z3,z4,z721,z33,z6]),(0,[z0,z262,z3,z5,z102,z6]),(0,[z0,z2,z3,z735,z5,z6])],[(0,[z736,z0,z2,z3,z4,z6]),(0,[z0,z506,z3,z4,z5,z37])],[(0,[z542,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z9,z4,z5]),(0,[z74,z0,z183,z13,z4,z6]),(0,[z0,z737,z2,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z738]),(0,[z0,z739,z2,z3,z4,z5]),(0,[z7,z2,z4,z5,z598,z6]),(0,[z0,z2,z3,z4,z5,z740]),(0,[z0,z59,z262,z2,z3,z5]),(0,[z0,z95,z2,z3,z460,z6])],[(0,[z144,z1,z131,z4,z5,z6]),(0,[z7,z32,z0,z2,z4,z50]),(0,[z18,z0,z36,z4,z5,z37]),(0,[z74,z32,z2,z3,z4,z50]),(0,[z0,z741,z2,z3,z5,z6]),(0,[z0,z2,z3,z60,z5,z111])],[(0,[z742,z0,z3,z4,z5,z6])],[(0,[z0,z2,z3,z362,z743,z6]),(0,[z0,z2,z744,z4,z5,z6]),(0,[z120,z32,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z84,z106]),(1,[z0,z3,z745,z5,z6]),(0,[z0,z2,z139,z4,z5,z746])],[(0,[z0,z2,z3,z747,z4,z6]),(0,[z0,z748,z2,z3,z4,z6])],[(0,[z144,z1,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z749]),(0,[z0,z2,z3,z4,z5,z750]),(0,[z74,z0,z2,z3,z4,z228]),(0,[z20,z2,z4,z5,z35,z216]),(0,[z0,z45,z3,z4,z109,z6]),(0,[z0,z751,z2,z4,z5,z6])],[(0,[z74,z583,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z752])],[(0,[z0,z2,z3,z4,z753,z6])],[(0,[z0,z754,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z755,z6]),(0,[z0,z2,z3,z4,z756,z6]),(0,[z2,z3,z4,z5,z757,z6])],[(0,[z74,z0,z2,z3,z267,z6])],[(0,[z222,z7,z2,z4,z5,z6]),(0,[z18,z306,z2,z4,z5,z6]),(0,[z0,z2,z3,z758,z5,z6]),(0,[z0,z2,z3,z4,z759,z6])],[(0,[z0,z2,z3,z4,z5,z228]),(0,[z0,z104,z2,z3,z760,z6])],[(0,[z16,z205,z3,z4,z5,z6])],[(0,[z0,z430,z46,z2,z4,z6]),(0,[z32,z144,z1,z3,z4,z6]),(0,[z74,z18,z7,z2,z4,z6]),(0,[z18,z0,z2,z82,z5,z6]),(0,[z74,z2,z3,z4,z251,z6]),(0,[z0,z2,z3,z761,z4,z6])],[(0,[z16,z7,z28,z4,z5,z6]),(0,[z0,z46,z265,z2,z4,z6]),(0,[z0,z2,z762,z4,z5,z6])],[(0,[z18,z0,z2,z763,z5,z6]),(0,[z74,z0,z369,z2,z3,z4]),(0,[z0,z119,z364,z3,z5,z6]),(0,[z0,z764,z2,z4,z5,z6])]],
   [[(0,[z0,z765,z2,z3,z4,z224]),(0,[z7,z2,z4,z5,z627,z6]),(0,[z0,z2,z91,z4,z5,z55])],[(0,[z330,z32,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z766,z6]),(0,[z0,z2,z3,z4,z767,z6]),(0,[z0,z2,z768,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z70]),(0,[z0,z769,z3,z4,z5,z6]),(0,[z0,z2,z3,z770,z5,z6]),(0,[z32,z0,z2,z352,z4,z6]),(0,[z0,z119,z3,z161,z5,z6])],[(0,[z0,z2,z3,z82,z167,z6]),(0,[z0,z2,z3,z80,z83,z6]),(0,[z0,z2,z3,z4,z133,z6])],[(0,[z638,z2,z3,z10,z5,z6]),(0,[z74,z20,z2,z3,z4,z35]),(0,[z74,z0,z2,z213,z4,z6]),(0,[z0,z771,z3,z4,z5,z6]),(0,[z0,z2,z4,z8,z772,z6]),(0,[z0,z2,z3,z65,z83,z6])],[(0,[z0,z2,z352,z4,z5,z6]),(0,[z0,z2,z3,z4,z773,z6]),(0,[z0,z2,z3,z4,z774,z6]),(0,[z0,z775,z2,z3,z4,z6])],[(0,[z0,z71,z2,z3,z166,z6]),(0,[z0,z2,z3,z4,z776,z5]),(0,[z0,z2,z4,z772,z84,z6])],[(0,[z0,z777,z2,z3,z5,z6]),(0,[z18,z0,z2,z267,z5,z6]),(0,[z32,z0,z104,z2,z3,z6]),(0,[z0,z2,z3,z4,z5,z778])],[(0,[z0,z2,z22,z4,z5,z6]),(0,[z18,z0,z104,z2,z5,z6]),(0,[z32,z0,z12,z2,z3,z137]),(0,[z0,z483,z506,z3,z4,z6])],[(0,[z7,z0,z2,z4,z779,z6]),(0,[z7,z0,z2,z5,z266,z6]),(0,[z7,z0,z2,z4,z5,z180]),(0,[z0,z2,z54,z4,z5,z200]),(0,[z18,z0,z2,z4,z343,z6]),(0,[z18,z0,z12,z2,z5,z137])],[],[(0,[z0,z2,z3,z4,z5,z780])],[(0,[z0,z409,z2,z4,z84,z6])],[(0,[z0,z2,z781,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z782]),(0,[z0,z25,z3,z4,z783,z6])],[(0,[z32,z0,z265,z2,z4,z6]),(0,[z0,z183,z234,z4,z5,z6]),(0,[z32,z0,z2,z3,z80,z6]),(0,[z0,z2,z41,z4,z503,z6])],[(0,[z0,z2,z3,z4,z5,z784]),(0,[z0,z2,z785,z4,z5,z6]),(0,[z0,z2,z3,z217,z8,z6])]],
   [[(0,[z7,z0,z284,z2,z5,z6]),(0,[z7,z485,z2,z4,z5,z6]),(0,[z18,z11,z2,z4,z5,z21]),(0,[z74,z2,z3,z4,z596,z6]),(0,[z0,z2,z3,z4,z6,z786])],[(0,[z0,z3,z4,z5,z6,z787]),(0,[z0,z2,z3,z4,z140,z273]),(0,[z0,z2,z788,z4,z5,z6])],[(0,[z0,z3,z79,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z789]),(0,[z18,z0,z2,z4,z460,z6]),(0,[z0,z2,z3,z4,z5,z790]),(0,[z0,z3,z4,z783,z26,z6])],[(0,[z0,z2,z3,z4,z791,z6]),(0,[z32,z0,z2,z792,z4,z6]),(0,[z0,z2,z3,z4,z793,z6]),(0,[z0,z2,z3,z5,z6,z794])],[(0,[z0,z2,z795,z4,z5,z6]),(0,[z7,z2,z436,z4,z5,z6])],[(0,[z0,z796,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z50]),(0,[z0,z36,z3,z4,z5,z710]),(0,[z0,z2,z57,z114,z5,z6]),(0,[z797,z0,z2,z3,z4,z6])],[(0,[z74,z0,z282,z2,z3,z6]),(0,[z0,z2,z3,z80,z5,z6]),(0,[z0,z2,z129,z4,z5,z106]),(1,[z0,z2,z728,z5,z6])],[(0,[z0,z2,z3,z4,z5,z798]),(0,[z0,z2,z3,z4,z799,z6]),(0,[z0,z2,z117,z4,z83,z6])],[(0,[z7,z32,z0,z2,z4,z228]),(0,[z18,z0,z45,z4,z109,z6]),(0,[z74,z0,z2,z3,z800,z6])],[(0,[z0,z2,z3,z4,z801,z6]),(0,[z74,z0,z2,z3,z4,z260]),(0,[z0,z104,z2,z3,z5,z6])],[(0,[z7,z0,z304,z2,z5,z6]),(0,[z0,z2,z3,z802,z4,z6])],[(0,[z16,z28,z3,z4,z5,z6]),(0,[z0,z2,z4,z308,z84,z6]),(0,[z18,z0,z2,z4,z321,z6]),(0,[z32,z2,z3,z4,z292,z6])],[(0,[z32,z0,z2,z3,z4,z803])],[(0,[z0,z804,z2,z3,z362,z6]),(0,[z0,z270,z2,z3,z9,z4]),(0,[z805,z0,z2,z3,z4,z6]),(0,[z806,z0,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z807,z6]),(0,[z1,z754,z3,z4,z5,z6]),(0,[z2,z808,z3,z4,z5,z6]),(0,[z74,z0,z2,z4,z515,z6])]],
   [[(0,[z0,z282,z2,z3,z5,z6]),(0,[z0,z2,z3,z314,z83,z6]),(0,[z0,z369,z2,z3,z5,z83]),(0,[z0,z2,z390,z4,z5,z809]),(0,[z74,z0,z2,z3,z4,z810]),(0,[z0,z811,z3,z4,z5,z6])],[(0,[z0,z2,z3,z812,z5,z6]),(0,[z74,z18,z0,z2,z4,z6]),(0,[z7,z2,z188,z4,z5,z6]),(0,[z0,z2,z4,z5,z813,z6]),(0,[z0,z814,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z815,z50]),(0,[z0,z2,z3,z4,z15,z5])],[(0,[z74,z7,z0,z2,z80,z6]),(0,[z7,z0,z398,z2,z4,z6]),(0,[z0,z816,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z817,z6]),(0,[z0,z818,z3,z4,z5,z6])],[(0,[z0,z2,z3,z819,z5,z6]),(0,[z0,z59,z2,z3,z4,z252]),(0,[z0,z2,z3,z4,z5,z820])],[(0,[z123,z0,z2,z4,z553,z6]),(0,[z18,z0,z2,z217,z5,z6]),(0,[z0,z369,z2,z3,z314,z4]),(0,[z0,z821,z2,z3,z4,z6])],[(0,[z7,z0,z2,z4,z5,z256]),(0,[z0,z115,z2,z9,z4,z5]),(0,[z48,z582,z2,z3,z5,z6]),(0,[z271,z74,z2,z3,z4,z6]),(0,[z0,z262,z2,z3,z5,z124]),(0,[z0,z3,z788,z4,z5,z6]),(0,[z510,z0,z12,z2,z3,z5])],[(0,[z0,z2,z3,z4,z5,z810]),(0,[z7,z0,z2,z4,z5,z454]),(0,[z0,z34,z3,z4,z5,z29])],[(0,[z74,z0,z2,z3,z822,z6]),(0,[z2,z3,z4,z5,z823,z6])],[(0,[z18,z526,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z824]),(0,[z0,z2,z825,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z826]),(0,[z0,z2,z4,z5,z827,z6]),(0,[z7,z2,z654,z4,z5,z6]),(0,[z0,z2,z3,z828,z5,z6]),(0,[z74,z0,z142,z2,z3,z4]),(0,[z32,z2,z3,z4,z31,z273]),(0,[z0,z2,z3,z4,z5,z746]),(0,[z0,z2,z3,z4,z164,z6])],[(0,[z0,z265,z2,z4,z5,z6]),(0,[z0,z2,z3,z9,z314,z4])],[],[(0,[z7,z0,z2,z4,z829,z6]),(0,[z193,z2,z3,z314,z10,z6]),(0,[z0,z270,z369,z2,z3,z4]),(0,[z48,z2,z3,z49,z241,z6]),(0,[z0,z2,z117,z4,z5,z6])],[(0,[z0,z3,z4,z5,z102,z6]),(0,[z7,z48,z2,z49,z5,z6]),(0,[z7,z2,z47,z4,z5,z6]),(0,[z48,z0,z369,z2,z3,z5]),(0,[z74,z0,z2,z3,z4,z163]),(0,[z32,z0,z2,z22,z4,z6]),(0,[z32,z0,z2,z3,z4,z393]),(0,[z0,z2,z13,z4,z503,z6]),(0,[z0,z830,z2,z3,z4,z6]),(0,[z0,z2,z3,z5,z831,z6]),(0,[z0,z2,z3,z832,z5,z6])],[(0,[z0,z833,z2,z3,z5,z6]),(0,[z18,z32,z0,z2,z4,z6]),(0,[z247,z0,z101,z2,z4,z6])],[(0,[z0,z313,z270,z3,z4,z6]),(0,[z0,z834,z2,z3,z4,z5])]],
   [[(0,[z0,z835,z2,z3,z4,z6]),(0,[z0,z2,z323,z4,z109,z6])],[(0,[z0,z2,z254,z4,z362,z6]),(0,[z0,z2,z836,z4,z5,z6])],[(0,[z0,z2,z837,z4,z5,z6]),(0,[z0,z838,z2,z3,z4,z5]),(0,[z74,z0,z2,z3,z4,z180]),(0,[z0,z2,z3,z148,z83,z6])],[(0,[z0,z2,z3,z4,z5,z839]),(0,[z0,z2,z3,z267,z5,z782]),(0,[z0,z2,z3,z4,z202,z6]),(0,[z0,z2,z3,z4,z840,z202]),(0,[z0,z2,z3,z4,z5,z841])],[(0,[z0,z2,z3,z4,z842,z6]),(0,[z547,z0,z2,z3,z80,z6]),(0,[z0,z2,z3,z4,z843,z6]),(0,[z0,z2,z387,z4,z5,z844])],[(0,[z0,z101,z2,z4,z110,z6]),(0,[z18,z0,z2,z4,z5,z393]),(0,[z0,z2,z3,z4,z5,z845]),(0,[z0,z2,z3,z60,z164,z92])],[(1,[z754,z3,z4,z5,z6]),(0,[z0,z2,z846,z4,z5,z6]),(0,[z74,z0,z130,z2,z3,z4]),(0,[z440,z0,z2,z528,z5,z6])],[(0,[z0,z352,z79,z4,z5,z6]),(0,[z32,z0,z2,z3,z217,z6]),(0,[z847,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z848,z5,z6])],[(0,[z7,z2,z496,z4,z5,z6]),(0,[z74,z2,z3,z80,z33,z6]),(0,[z0,z59,z2,z3,z4,z311])],[(0,[z7,z0,z849,z2,z5,z6]),(0,[z18,z657,z2,z4,z5,z6]),(0,[z123,z0,z2,z129,z4,z6]),(0,[z74,z485,z2,z3,z4,z6]),(0,[z0,z104,z2,z14,z5,z6]),(0,[z0,z2,z642,z4,z84,z6])],[(0,[z74,z0,z850,z2,z3,z4]),(0,[z0,z2,z3,z4,z5,z851])],[(0,[z0,z2,z3,z852,z5,z6]),(0,[z0,z262,z2,z3,z5,z55])],[(0,[z7,z0,z2,z4,z241,z6]),(0,[z74,z0,z2,z67,z4,z6])],[(0,[z0,z2,z3,z4,z853,z6]),(0,[z0,z2,z854,z4,z5,z6]),(0,[z0,z2,z855,z4,z5,z6]),(0,[z0,z856,z2,z3,z4,z6])],[(0,[z0,z130,z282,z2,z3,z5]),(0,[z0,z857,z2,z3,z4,z6]),(0,[z0,z313,z352,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z167])],[(0,[z0,z2,z858,z3,z4,z5]),(0,[z0,z25,z3,z4,z26,z6]),(0,[z859,z0,z2,z3,z4,z6])]],
   [[(0,[z74,z0,z284,z2,z3,z6]),(0,[z18,z0,z2,z4,z489,z6]),(0,[z0,z95,z3,z745,z5,z6]),(0,[z0,z2,z3,z860,z4,z6])],[(0,[z7,z0,z2,z861,z5,z6]),(0,[z0,z2,z3,z4,z5,z862]),(0,[z0,z313,z369,z3,z4,z5]),(0,[z32,z0,z2,z390,z4,z6]),(0,[z32,z0,z2,z3,z4,z863]),(0,[z0,z2,z4,z141,z133,z6]),(0,[z0,z2,z3,z4,z864,z6])],[(0,[z74,z0,z2,z3,z819,z6]),(0,[z0,z865,z2,z3,z4,z5])],[(0,[z74,z0,z506,z3,z4,z6])],[(0,[z0,z2,z3,z866,z5,z6])],[(0,[z11,z2,z3,z4,z133,z21]),(0,[z0,z119,z3,z402,z5,z6]),(0,[z0,z2,z139,z4,z5,z124])],[(0,[z0,z160,z282,z2,z3,z6]),(0,[z7,z0,z2,z4,z5,z867]),(0,[z0,z250,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z868,z6]),(0,[z0,z500,z2,z4,z84,z6]),(0,[z0,z95,z85,z3,z5,z6])],[(0,[z0,z2,z3,z869,z5,z6]),(0,[z32,z0,z2,z4,z6,z870]),(0,[z0,z2,z3,z173,z83,z6]),(0,[z0,z871,z2,z3,z4,z6])],[(0,[z7,z0,z2,z4,z5,z872]),(0,[z48,z2,z390,z49,z5,z6]),(0,[z0,z59,z2,z3,z82,z6]),(0,[z0,z587,z13,z4,z5,z6])],[(0,[z18,z0,z2,z4,z362,z6]),(0,[z18,z0,z2,z4,z5,z200]),(0,[z0,z2,z3,z4,z5,z734])],[(0,[z11,z2,z22,z4,z5,z21])],[(0,[z18,z2,z269,z4,z5,z6]),(0,[z74,z0,z304,z2,z3,z6]),(0,[z0,z2,z4,z343,z6,z216]),(0,[z0,z2,z3,z4,z873,z6]),(0,[z0,z2,z3,z65,z24,z83]),(0,[z0,z874,z3,z4,z5,z6])],[(0,[z0,z2,z3,z875,z4,z6]),(0,[z2,z3,z4,z5,z727,z21]),(0,[z0,z95,z3,z89,z202,z6]),(0,[z0,z876,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z166,z273])],[(0,[z74,z0,z2,z3,z4,z256]),(0,[z0,z2,z3,z4,z877,z6]),(0,[z7,z0,z2,z314,z4,z6]),(0,[z32,z0,z353,z2,z3,z4])],[(0,[z40,z0,z2,z4,z110,z6]),(0,[z0,z12,z2,z3,z164,z6])]],
   [[(0,[z492,z0,z2,z3,z4,z50]),(0,[z0,z34,z3,z4,z5,z646]),(0,[z0,z2,z4,z5,z6,z878]),(0,[z0,z59,z2,z3,z4,z879])],[(0,[z18,z0,z2,z4,z880,z6]),(0,[z0,z2,z3,z4,z881,z6])],[(0,[z0,z882,z2,z4,z5,z6]),(0,[z0,z2,z390,z4,z241,z6]),(0,[z0,z2,z3,z883,z5,z6]),(0,[z0,z2,z884,z4,z5,z6]),(0,[z0,z885,z2,z4,z5,z6])],[(0,[z628,z0,z95,z3,z5,z6]),(0,[z7,z0,z2,z4,z24,z5]),(0,[z0,z886,z3,z4,z5,z6]),(0,[z32,z2,z3,z4,z598,z6])],[(0,[z7,z529,z2,z4,z5,z6]),(1,[z2,z3,z4,z5,z727]),(0,[z0,z887,z3,z4,z5,z6])],[(0,[z16,z168,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z888]),(0,[z0,z2,z889,z4,z5,z6]),(0,[z32,z0,z2,z4,z149,z6]),(0,[z0,z506,z3,z4,z5,z29]),(0,[z0,z2,z3,z4,z890,z6])],[(0,[z74,z18,z0,z2,z80,z6]),(0,[z0,z2,z4,z5,z6,z870]),(0,[z0,z2,z3,z4,z5,z891]),(0,[z0,z119,z3,z161,z5,z393])],[(0,[z0,z2,z3,z4,z892,z6]),(0,[z18,z0,z2,z4,z893,z6]),(0,[z0,z894,z2,z3,z4,z6]),(0,[z0,z59,z506,z3,z4,z5]),(0,[z0,z2,z3,z4,z895,z6]),(0,[z896,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z4,z897,z5,z6]),(0,[z0,z2,z3,z4,z5,z717]),(0,[z0,z2,z4,z898,z5,z6]),(0,[z0,z2,z4,z301,z5,z6]),(0,[z0,z2,z3,z4,z5,z727]),(0,[z0,z304,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z899,z6])],[(0,[z16,z130,z28,z3,z4,z5]),(0,[z0,z369,z2,z3,z4,z5]),(0,[z0,z506,z3,z4,z5,z124]),(0,[z0,z506,z3,z5,z266,z6]),(0,[z0,z59,z2,z3,z111,z6])],[(0,[z0,z183,z13,z4,z333,z6]),(0,[z0,z142,z2,z3,z65,z83])],[(0,[z144,z1,z3,z4,z362,z6]),(0,[z20,z0,z262,z2,z3,z5]),(0,[z0,z59,z2,z3,z4,z133])],[(0,[z0,z2,z3,z800,z5,z6]),(0,[z0,z2,z3,z4,z900,z6]),(0,[z32,z0,z2,z3,z4,z15]),(0,[z901,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z60,z5,z794]),(0,[z0,z2,z902,z4,z5,z6])],[(0,[z7,z0,z2,z903,z5,z6]),(0,[z680,z7,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z904])]],
   [[(0,[z0,z2,z4,z5,z905,z6])],[(0,[z0,z2,z3,z4,z906,z6]),(0,[z0,z2,z3,z9,z4,z5]),(0,[z32,z0,z2,z3,z4,z907]),(0,[z0,z2,z3,z4,z783,z6]),(0,[z0,z2,z54,z4,z5,z746])],[(0,[z0,z2,z3,z4,z908,z6]),(0,[z0,z2,z323,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z710])],[(0,[z16,z160,z28,z3,z4,z6]),(0,[z18,z0,z2,z4,z503,z6]),(0,[z123,z0,z2,z3,z82,z6]),(0,[z32,z2,z3,z4,z627,z6]),(0,[z0,z2,z3,z4,z5,z260])],[(0,[z0,z2,z4,z5,z149,z6]),(0,[z0,z369,z3,z79,z4,z5]),(0,[z0,z909,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z273]),(0,[z2,z3,z4,z5,z721,z6]),(0,[z0,z95,z185,z3,z5,z6]),(0,[z0,z2,z117,z60,z4,z5])],[(0,[z0,z160,z130,z2,z3,z4]),(0,[z0,z313,z115,z4,z5,z6]),(0,[z32,z0,z119,z3,z161,z6]),(0,[z0,z2,z3,z4,z333,z6])],[(0,[z0,z2,z3,z681,z83,z6])],[(0,[z0,z2,z3,z4,z5,z749]),(0,[z74,z250,z2,z4,z33,z6]),(0,[z0,z34,z3,z4,z5,z347])],[(0,[z0,z2,z3,z4,z910,z6]),(0,[z0,z2,z3,z4,z5,z911]),(0,[z912,z0,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z913,z6]),(0,[z11,z32,z2,z3,z4,z21])],[(0,[z0,z2,z3,z914,z5,z6]),(0,[z7,z0,z270,z2,z4,z6]),(0,[z0,z2,z915,z4,z5,z6])],[(0,[z0,z2,z4,z916,z5,z6]),(0,[z0,z2,z3,z4,z5,z917]),(0,[z0,z2,z4,z6,z216,z252])],[(0,[z18,z0,z2,z4,z5,z273]),(0,[z0,z240,z13,z4,z5,z6]),(0,[z0,z2,z918,z3,z4,z6])],[(0,[z0,z2,z4,z919,z5,z6]),(0,[z74,z0,z2,z920,z4,z6]),(0,[z0,z3,z4,z5,z29,z710])],[(0,[z18,z0,z2,z4,z530,z6]),(0,[z0,z2,z3,z4,z6,z921]),(0,[z11,z199,z2,z3,z4,z5])],[(0,[z0,z922,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z923,z6]),(0,[z18,z539,z2,z4,z5,z6]),(0,[z74,z0,z2,z3,z82,z6]),(0,[z74,z0,z2,z3,z852,z6]),(0,[z0,z2,z3,z4,z924,z6])],[(0,[z7,z0,z2,z4,z5,z6]),(0,[z0,z925,z2,z3,z5,z6]),(0,[z0,z506,z3,z4,z5,z55]),(0,[z0,z926,z2,z3,z4,z6]),(0,[z0,z3,z4,z109,z783,z6]),(0,[z927,z0,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z928,z6])],[(0,[z7,z0,z886,z4,z5,z6]),(0,[z18,z0,z2,z158,z4,z6]),(0,[z74,z0,z2,z3,z4,z929])],[(0,[z0,z2,z3,z930,z5,z6])],[(0,[z16,z18,z28,z4,z5,z6]),(0,[z0,z2,z4,z515,z241,z6]),(0,[z74,z0,z2,z3,z903,z6]),(0,[z0,z12,z2,z3,z694,z5]),(0,[z0,z307,z2,z3,z83,z6])],[(0,[z0,z2,z3,z4,z931,z5]),(0,[z247,z0,z2,z4,z308,z6]),(0,[z193,z270,z2,z3,z10,z6]),(0,[z0,z59,z2,z3,z4,z434]),(0,[z0,z2,z3,z4,z5,z163])],[(0,[z0,z506,z3,z4,z5,z256]),(0,[z932,z0,z2,z4,z5,z6]),(0,[z32,z0,z2,z387,z4,z6]),(0,[z0,z36,z516,z3,z4,z5]),(0,[z0,z933,z2,z3,z4,z6])],[(0,[z0,z2,z387,z4,z5,z6]),(0,[z0,z12,z2,z3,z5,z137])],[(0,[z7,z0,z34,z4,z5,z29]),(0,[z0,z2,z3,z80,z82,z6]),(0,[z74,z0,z250,z2,z4,z6]),(0,[z934,z2,z3,z4,z5,z6]),(0,[z0,z2,z356,z4,z202,z6]),(0,[z0,z2,z935,z4,z5,z6])],[(0,[z144,z3,z675,z4,z5,z6]),(0,[z195,z0,z2,z3,z82,z6]),(0,[z74,z0,z2,z356,z4,z6]),(0,[z0,z2,z3,z65,z82,z6]),(0,[z74,z2,z4,z301,z33,z6])],[(0,[z0,z2,z3,z4,z936,z5]),(0,[z0,z2,z3,z5,z266,z6]),(0,[z74,z2,z3,z477,z4,z6]),(0,[z0,z2,z3,z4,z5,z180])],[(0,[z7,z0,z369,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z809]),(0,[z0,z2,z3,z4,z937,z6]),(0,[z74,z2,z3,z4,z673,z6]),(0,[z0,z2,z3,z4,z938,z6]),(0,[z0,z2,z939,z4,z5,z6]),(0,[z0,z36,z3,z4,z5,z497]),(0,[z0,z2,z129,z4,z8,z6])],[(0,[z0,z2,z3,z940,z5,z6]),(0,[z0,z2,z3,z4,z5,z941]),(0,[z0,z2,z3,z4,z6,z942])],[(0,[z0,z178,z265,z2,z4,z5]),(0,[z32,z0,z2,z139,z4,z124]),(0,[z0,z2,z943,z4,z5,z6]),(0,[z0,z183,z267,z13,z5,z6])],[(0,[z7,z0,z2,z4,z944,z6]),(0,[z0,z101,z2,z194,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z945,z6]),(0,[z32,z0,z2,z3,z4,z946])],[(0,[z0,z2,z3,z194,z82,z6]),(0,[z0,z947,z2,z3,z4,z6])],[(0,[z0,z2,z4,z5,z948,z6]),(0,[z0,z2,z3,z4,z5,z949]),(0,[z74,z0,z2,z54,z4,z55]),(0,[z0,z2,z3,z60,z5,z264]),(0,[z0,z2,z3,z66,z720,z6])],[(0,[z7,z0,z2,z4,z6,z252]),(0,[z74,z7,z2,z47,z4,z6]),(0,[z74,z0,z2,z3,z111,z6]),(0,[z0,z2,z3,z4,z950,z6]),(0,[z0,z2,z951,z4,z5,z6])],[(0,[z0,z2,z952,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z200]),(0,[z0,z115,z2,z314,z4,z6]),(0,[z0,z369,z2,z352,z4,z5]),(0,[z0,z506,z4,z5,z141,z6])],[(0,[z0,z2,z3,z4,z953,z6]),(0,[z18,z2,z4,z5,z673,z6]),(0,[z0,z2,z314,z352,z4,z6]),(0,[z32,z0,z2,z3,z4,z954]),(0,[z955,z0,z2,z3,z4,z6]),(0,[z0,z2,z4,z956,z5,z6]),(0,[z0,z957,z2,z4,z5,z6]),(0,[z0,z543,z3,z4,z5,z37])],[(0,[z2,z808,z47,z4,z5,z6]),(0,[z74,z0,z2,z732,z4,z6]),(0,[z0,z958,z2,z3,z5,z50]),(0,[z0,z2,z558,z4,z5,z124]),(0,[z0,z2,z3,z4,z959,z6]),(0,[z0,z2,z960,z4,z5,z6])],[(0,[z18,z0,z178,z2,z4,z5]),(0,[z0,z2,z3,z4,z961,z6]),(0,[z0,z4,z5,z141,z102,z6]),(0,[z0,z2,z3,z60,z5,z279])],[(0,[z545,z7,z2,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z946]),(0,[z0,z2,z88,z4,z8,z6]),(0,[z0,z59,z12,z2,z3,z83])],[(0,[z0,z430,z130,z2,z4,z5]),(0,[z193,z0,z369,z2,z3,z5])],[(0,[z0,z430,z2,z4,z5,z6]),(0,[z0,z2,z920,z4,z5,z6]),(0,[z0,z2,z3,z4,z879,z258])],[(0,[z20,z7,z2,z4,z5,z35]),(0,[z0,z2,z3,z266,z133,z6])],[(0,[z0,z178,z2,z3,z4,z5]),(0,[z0,z2,z962,z3,z4,z6]),(0,[z0,z963,z2,z3,z4,z6]),(0,[z0,z42,z2,z356,z5,z6]),(0,[z0,z964,z2,z3,z4,z5]),(0,[z0,z2,z965,z4,z5,z6])],[(0,[z7,z0,z2,z82,z5,z6]),(0,[z7,z0,z95,z89,z5,z6]),(0,[z0,z2,z3,z4,z6,z966]),(0,[z0,z262,z2,z3,z5,z6]),(0,[z0,z2,z4,z5,z6,z967]),(0,[z32,z0,z2,z57,z114,z6]),(0,[z0,z2,z968,z4,z5,z6])],[(0,[z0,z2,z254,z4,z224,z6]),(0,[z74,z0,z95,z3,z89,z6]),(0,[z32,z2,z3,z4,z31,z50]),(0,[z0,z59,z2,z117,z4,z258])],[(0,[z0,z2,z4,z5,z110,z228]),(0,[z0,z2,z3,z4,z969,z6]),(0,[z0,z2,z3,z5,z970,z6]),(0,[z0,z2,z3,z4,z971,z6])]],
   [[(0,[z0,z2,z3,z4,z972,z174]),(0,[z0,z2,z57,z356,z5,z6])],[(0,[z0,z284,z46,z2,z3,z6]),(0,[z74,z0,z2,z3,z973,z6]),(0,[z0,z974,z2,z3,z4,z6]),(0,[z0,z95,z387,z89,z5,z6]),(0,[z0,z2,z975,z4,z5,z6]),(0,[z0,z976,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z24,z164])],[(0,[z74,z0,z2,z3,z4,z454])],[(0,[z0,z2,z3,z111,z167,z6])],[(0,[z74,z0,z2,z254,z4,z6]),(0,[z74,z32,z2,z3,z82,z6]),(0,[z32,z0,z2,z3,z815,z6]),(0,[z32,z0,z2,z103,z4,z6]),(0,[z330,z0,z2,z4,z8,z6])],[(0,[z32,z0,z2,z4,z141,z6]),(0,[z0,z2,z3,z4,z5,z977]),(0,[z978,z0,z2,z3,z4,z5])],[(0,[z18,z0,z2,z4,z174,z6]),(0,[z0,z2,z3,z314,z82,z6]),(0,[z0,z2,z979,z4,z5,z6]),(0,[z0,z980,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z256]),(0,[z0,z2,z3,z981,z5,z6]),(0,[z297,z0,z2,z4,z147,z6]),(0,[z7,z0,z2,z267,z5,z6]),(0,[z18,z0,z2,z4,z201,z6]),(0,[z0,z982,z2,z3,z4,z6]),(0,[z20,z2,z3,z303,z4,z5])],[(0,[z144,z1,z254,z4,z5,z6]),(0,[z18,z7,z32,z2,z4,z6]),(0,[z74,z7,z0,z2,z4,z200]),(0,[z7,z0,z104,z2,z5,z6]),(0,[z18,z0,z79,z4,z5,z6]),(0,[z0,z3,z4,z983,z5,z6]),(0,[z984,z0,z2,z3,z4,z6]),(0,[z985,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z454])],[(0,[z0,z2,z986,z4,z5,z6]),(0,[z40,z0,z2,z194,z4,z6]),(0,[z0,z262,z2,z5,z141,z6])],[(0,[z7,z0,z2,z4,z5,z987]),(0,[z7,z0,z2,z4,z56,z6]),(0,[z0,z313,z3,z9,z4,z5]),(0,[z74,z0,z2,z3,z725,z6]),(0,[z0,z2,z988,z3,z4,z6])],[(0,[z18,z0,z160,z2,z4,z6]),(0,[z0,z2,z3,z4,z989,z6]),(0,[z0,z990,z2,z3,z4,z6]),(0,[z0,z991,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z772,z6]),(0,[z0,z2,z437,z4,z5,z55]),(0,[z0,z992,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z993]),(0,[z74,z0,z886,z3,z4,z6]),(0,[z0,z2,z558,z4,z5,z55]),(0,[z0,z2,z3,z4,z5,z994])],[(0,[z0,z2,z3,z4,z995,z5]),(1,[z2,z808,z4,z5,z6]),(0,[z18,z0,z2,z709,z4,z5]),(0,[z2,z3,z4,z996,z5,z6]),(0,[z0,z2,z3,z24,z5,z111]),(0,[z0,z2,z3,z997,z4,z6])],[(0,[z0,z2,z3,z4,z829,z6]),(0,[z0,z2,z998,z4,z5,z6])],[(0,[z2,z3,z996,z10,z5,z6]),(0,[z11,z205,z2,z3,z4,z5])]],
   [[(0,[z0,z115,z270,z2,z4,z6]),(0,[z237,z0,z2,z3,z4,z76]),(0,[z999,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z60,z226,z5]),(0,[z0,z104,z2,z57,z5,z6]),(0,[z0,z2,z3,z4,z1000,z6])],[(0,[z0,z2,z3,z4,z5,z1001])],[(0,[z668,z0,z36,z3,z4,z5]),(0,[z0,z2,z808,z4,z5,z6]),(0,[z18,z396,z2,z4,z5,z6]),(0,[z0,z483,z2,z3,z4,z6]),(0,[z0,z1002,z3,z4,z5,z6])],[(0,[z144,z0,z178,z3,z4,z5])],[(0,[z74,z7,z2,z49,z4,z6]),(0,[z0,z2,z4,z5,z141,z6]),(0,[z48,z2,z3,z49,z5,z6]),(0,[z0,z1003,z3,z4,z5,z6]),(0,[z74,z593,z2,z3,z4,z6]),(0,[z0,z2,z3,z343,z817,z6]),(0,[z0,z353,z2,z3,z4,z5])],[(0,[z0,z2,z3,z1004,z5,z6]),(0,[z7,z0,z71,z2,z66,z6]),(0,[z0,z2,z114,z384,z5,z6]),(0,[z0,z3,z4,z783,z5,z6])],[(0,[z18,z0,z2,z4,z224,z6]),(0,[z7,z0,z142,z2,z4,z5])],[(0,[z18,z32,z2,z4,z31,z6]),(0,[z48,z2,z3,z5,z274,z6]),(0,[z0,z483,z2,z3,z266,z6])],[(0,[z0,z2,z3,z4,z1005,z6]),(0,[z195,z0,z2,z3,z4,z434]),(0,[z0,z2,z3,z973,z5,z6]),(0,[z0,z2,z3,z1006,z5,z6])],[(0,[z7,z0,z45,z4,z109,z6]),(0,[z0,z1007,z3,z4,z5,z6])],[(0,[z32,z0,z2,z3,z9,z4]),(0,[z74,z0,z2,z3,z60,z92]),(0,[z74,z0,z121,z2,z3,z6])],[],[(0,[z0,z2,z3,z1008,z4,z5])],[(0,[z0,z2,z1009,z4,z5,z6]),(0,[z0,z313,z71,z3,z5,z6]),(0,[z32,z169,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z241,z6]),(0,[z0,z2,z3,z1010,z5,z6]),(0,[z0,z2,z117,z4,z5,z35])],[(0,[z0,z71,z2,z3,z241,z6]),(0,[z0,z2,z3,z82,z26,z6]),(0,[z248,z0,z2,z3,z4,z273])]],
   [[(0,[z0,z397,z13,z4,z5,z6]),(0,[z0,z2,z3,z455,z83,z6])],[(0,[z16,z284,z28,z3,z5,z6]),(1,[z0,z2,z4,z772,z6])],[(0,[z7,z0,z2,z4,z5,z106]),(0,[z18,z2,z808,z4,z5,z6]),(0,[z0,z115,z369,z2,z4,z5]),(0,[z48,z0,z2,z3,z5,z393]),(0,[z11,z3,z4,z5,z102,z21]),(0,[z0,z483,z3,z4,z102,z6])],[(0,[z0,z2,z3,z861,z5,z6]),(0,[z7,z0,z130,z2,z4,z5]),(0,[z18,z0,z4,z5,z102,z6]),(0,[z0,z2,z4,z5,z1011,z6]),(0,[z0,z1012,z2,z4,z5,z6]),(0,[z0,z101,z2,z4,z84,z6])],[(0,[z74,z0,z430,z2,z4,z6]),(0,[z0,z2,z131,z4,z5,z1013]),(0,[z0,z2,z4,z1014,z5,z6]),(0,[z7,z218,z2,z4,z5,z6]),(0,[z2,z269,z808,z4,z5,z6]),(0,[z0,z1015,z3,z4,z5,z6])],[(0,[z32,z0,z2,z3,z4,z70]),(0,[z0,z2,z1016,z3,z4,z6]),(0,[z0,z712,z3,z4,z5,z6])],[(0,[z120,z7,z2,z4,z5,z6]),(0,[z0,z2,z528,z14,z5,z6]),(0,[z638,z32,z2,z3,z4,z6]),(0,[z539,z2,z3,z4,z5,z35]),(0,[z0,z119,z2,z3,z460,z6])],[(0,[z18,z7,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1017])],[(0,[z229,z7,z2,z4,z5,z6]),(0,[z74,z0,z2,z558,z4,z6]),(0,[z0,z2,z3,z4,z5,z1018])],[(0,[z0,z2,z1019,z3,z4,z5]),(0,[z18,z32,z0,z2,z4,z273]),(0,[z0,z2,z3,z4,z1020,z6])],[(0,[z0,z2,z3,z4,z5,z872]),(0,[z0,z2,z1021,z4,z5,z6]),(0,[z144,z1,z3,z4,z224,z6]),(0,[z7,z0,z2,z4,z5,z1022]),(0,[z0,z2,z129,z4,z415,z6])],[(0,[z32,z0,z2,z131,z4,z6]),(0,[z32,z0,z925,z2,z3,z6]),(0,[z400,z0,z2,z3,z166,z6]),(0,[z0,z121,z2,z3,z66,z6]),(0,[z0,z2,z129,z4,z772,z6])],[(0,[z0,z2,z3,z4,z5,z929]),(0,[z74,z18,z2,z269,z4,z6])],[(0,[z18,z0,z2,z4,z5,z70]),(0,[z7,z0,z121,z2,z5,z6]),(0,[z18,z2,z366,z4,z5,z6]),(0,[z11,z2,z3,z5,z266,z21]),(0,[z0,z2,z558,z4,z6,z252]),(0,[z0,z2,z3,z4,z5,z1023]),(0,[z0,z59,z2,z3,z4,z164])],[(0,[z0,z2,z3,z4,z779,z6]),(0,[z18,z0,z2,z4,z133,z6]),(0,[z74,z0,z2,z4,z6,z216])],[(0,[z193,z7,z2,z10,z5,z6]),(0,[z18,z0,z2,z65,z83,z6]),(0,[z193,z115,z2,z10,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z1024]),(0,[z0,z2,z4,z5,z200,z228]),(0,[z7,z0,z2,z60,z5,z92]),(0,[z544,z0,z240,z4,z5,z6]),(0,[z0,z2,z3,z314,z4,z6]),(0,[z0,z1025,z2,z3,z4,z5])],[(0,[z0,z2,z3,z743,z5,z6]),(0,[z0,z2,z1026,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z879])],[(0,[z0,z2,z387,z4,z530,z6])],[(0,[z754,z28,z3,z4,z5,z6]),(0,[z74,z0,z2,z352,z4,z6])],[(0,[z330,z7,z2,z4,z5,z6]),(0,[z7,z0,z36,z4,z5,z37]),(0,[z1027,z0,z2,z3,z4,z6]),(0,[z20,z0,z506,z3,z4,z5])],[(0,[z0,z2,z3,z4,z995,z224]),(0,[z32,z0,z313,z3,z4,z6]),(0,[z0,z1028,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z24,z5])],[],[(0,[z0,z2,z3,z4,z5,z888]),(0,[z20,z2,z3,z4,z5,z35]),(0,[z0,z36,z3,z4,z5,z37])],[(0,[z0,z2,z3,z4,z1029,z6]),(0,[z0,z2,z1030,z3,z4,z6]),(0,[z74,z0,z2,z3,z770,z6]),(0,[z74,z0,z104,z2,z3,z6]),(0,[z0,z1031,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1032,z6]),(0,[z0,z480,z2,z4,z84,z6])],[(0,[z18,z2,z269,z4,z321,z6]),(0,[z18,z32,z2,z269,z4,z6]),(0,[z74,z0,z115,z2,z4,z6]),(0,[z32,z0,z2,z3,z4,z50]),(0,[z0,z2,z4,z1033,z5,z6])],[(0,[z0,z2,z1034,z4,z5,z6]),(0,[z0,z2,z390,z4,z5,z6])],[(0,[z0,z1035,z2,z3,z4,z6]),(0,[z0,z2,z67,z4,z5,z6])],[(0,[z0,z2,z3,z4,z721,z6]),(0,[z0,z2,z213,z4,z5,z6]),(0,[z0,z12,z2,z3,z5,z302]),(0,[z0,z2,z1036,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1037]),(0,[z40,z0,z2,z4,z84,z6]),(0,[z18,z0,z313,z4,z5,z6]),(0,[z0,z2,z3,z82,z109,z6])],[(0,[z0,z2,z4,z1038,z5,z6]),(0,[z7,z0,z2,z4,z1039,z6]),(0,[z32,z0,z958,z2,z3,z50]),(0,[z0,z2,z3,z4,z5,z1040])],[(0,[z74,z0,z265,z2,z4,z6]),(0,[z0,z850,z2,z3,z4,z5]),(0,[z74,z2,z3,z4,z590,z6]),(0,[z11,z0,z262,z2,z3,z5]),(0,[z0,z1041,z2,z3,z4,z6]),(1,[z0,z2,z4,z5,z746]),(0,[z0,z2,z3,z4,z720,z6])]],
   [[(0,[z0,z2,z3,z4,z1042,z6]),(0,[z0,z379,z3,z4,z26,z6]),(0,[z0,z71,z2,z3,z720,z6])],[(0,[z0,z2,z3,z903,z5,z6]),(0,[z18,z0,z2,z4,z5,z50]),(0,[z0,z2,z3,z4,z6,z1043]),(0,[z32,z0,z816,z2,z3,z6])],[(0,[z18,z0,z2,z80,z5,z6]),(0,[z0,z2,z3,z4,z1044,z6]),(0,[z20,z2,z558,z4,z5,z35]),(0,[z1045,z2,z3,z4,z5,z6])],[(0,[z0,z1046,z2,z4,z5,z6]),(0,[z0,z2,z1047,z4,z5,z6])],[(0,[z7,z2,z4,z5,z533,z6])],[],[(0,[z74,z7,z2,z4,z6,z21]),(0,[z0,z2,z3,z4,z1048,z6]),(0,[z0,z2,z3,z4,z1049,z6]),(0,[z0,z2,z449,z4,z8,z6])],[(0,[z18,z0,z2,z5,z111,z6]),(0,[z74,z0,z2,z4,z301,z6]),(0,[z0,z2,z3,z4,z167,z50])],[(0,[z7,z144,z1,z4,z5,z6]),(0,[z7,z2,z47,z4,z5,z200]),(0,[z107,z0,z2,z3,z82,z6]),(0,[z32,z0,z262,z2,z3,z6]),(1,[z0,z2,z3,z720,z6])],[(0,[z0,z1050,z2,z4,z5,z6]),(0,[z0,z2,z1051,z4,z5,z6]),(0,[z7,z0,z2,z4,z362,z6]),(0,[z18,z0,z262,z2,z5,z6])],[(0,[z0,z2,z3,z4,z1052,z6]),(0,[z0,z1053,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z1054,z6]),(0,[z0,z2,z1055,z4,z5,z6])],[(0,[z0,z2,z1056,z4,z5,z6]),(0,[z7,z2,z158,z47,z4,z6]),(0,[z74,z0,z2,z3,z4,z106]),(0,[z74,z0,z2,z323,z4,z6]),(0,[z0,z2,z1057,z4,z5,z6])],[(0,[z7,z0,z2,z4,z343,z6]),(0,[z7,z0,z12,z2,z5,z137]),(0,[z18,z0,z2,z4,z15,z5]),(0,[z48,z2,z49,z515,z5,z6]),(0,[z32,z0,z2,z3,z4,z24]),(0,[z0,z3,z4,z5,z1058,z6]),(0,[z1059,z0,z2,z4,z5,z6]),(0,[z680,z0,z36,z3,z4,z5])],[(0,[z74,z0,z2,z3,z4,z6]),(0,[z74,z0,z178,z2,z3,z4]),(0,[z0,z3,z314,z79,z4,z6]),(0,[z0,z2,z884,z4,z5,z273]),(0,[z0,z2,z117,z4,z5,z21])],[(0,[z0,z2,z1060,z4,z5,z6]),(0,[z0,z2,z4,z1061,z5,z6])],[(0,[z0,z2,z131,z4,z5,z6]),(0,[z0,z2,z3,z1062,z5,z6]),(0,[z0,z2,z3,z1063,z5,z6]),(0,[z0,z1064,z2,z3,z4,z6]),(0,[z74,z0,z42,z2,z14,z6])]],
   [[(0,[z0,z3,z4,z1065,z5,z6]),(0,[z0,z2,z3,z4,z840,z5]),(0,[z0,z3,z161,z745,z5,z6])],[(0,[z0,z3,z161,z416,z5,z6]),(0,[z18,z280,z2,z4,z5,z6]),(0,[z0,z2,z1066,z4,z5,z6])],[(0,[z74,z0,z2,z3,z266,z6]),(0,[z0,z1067,z2,z3,z82,z5]),(0,[z0,z2,z3,z4,z5,z844]),(0,[z0,z34,z2,z117,z4,z5])],[(0,[z74,z0,z2,z3,z1010,z6]),(0,[z0,z2,z3,z4,z5,z1068])],[(0,[z18,z0,z2,z4,z164,z6]),(0,[z0,z2,z3,z4,z972,z5]),(0,[z11,z483,z2,z3,z4,z21]),(0,[z0,z1069,z2,z3,z5,z6]),(0,[z0,z71,z2,z3,z66,z6])],[(0,[z0,z2,z1070,z4,z5,z6]),(0,[z144,z3,z4,z5,z319,z6]),(0,[z0,z2,z3,z4,z1071,z6]),(0,[z7,z0,z2,z4,z460,z6]),(0,[z0,z1072,z2,z4,z5,z6]),(0,[z32,z2,z3,z4,z721,z6]),(0,[z0,z2,z22,z4,z133,z6])],[(0,[z18,z2,z4,z5,z292,z6]),(0,[z74,z0,z3,z79,z4,z6]),(0,[z1073,z0,z2,z3,z4,z6]),(0,[z11,z2,z4,z5,z141,z21]),(1,[z0,z3,z4,z783,z6])],[],[(0,[z0,z2,z4,z8,z553,z6]),(0,[z0,z1074,z2,z3,z5,z6])],[],[(0,[z0,z115,z2,z4,z5,z6]),(0,[z0,z2,z3,z1075,z5,z6]),(0,[z0,z121,z2,z3,z83,z6])],[(0,[z32,z0,z183,z13,z4,z6]),(0,[z0,z353,z2,z3,z4,z66]),(0,[z0,z1076,z2,z3,z4,z5]),(0,[z0,z12,z2,z3,z24,z5])],[(0,[z2,z754,z3,z4,z5,z6]),(0,[z0,z36,z579,z3,z4,z5])],[(0,[z16,z0,z178,z3,z4,z5]),(0,[z0,z2,z3,z1077,z5,z6]),(0,[z0,z2,z4,z515,z5,z6]),(0,[z18,z235,z2,z4,z5,z6]),(0,[z74,z0,z3,z4,z102,z6]),(0,[z74,z0,z36,z3,z4,z37]),(0,[z248,z0,z2,z3,z148,z6]),(0,[z0,z2,z57,z156,z5,z6]),(0,[z0,z2,z3,z83,z519,z6])],[(0,[z0,z2,z129,z4,z5,z228]),(0,[z0,z2,z558,z4,z5,z6]),(0,[z18,z0,z2,z4,z202,z6]),(0,[z74,z692,z2,z3,z4,z6]),(0,[z0,z2,z3,z5,z815,z6])],[(0,[z7,z0,z2,z4,z321,z6]),(0,[z74,z389,z2,z3,z4,z6]),(0,[z74,z171,z2,z3,z4,z6])]],
   [[(0,[z74,z653,z2,z3,z4,z6]),(0,[z74,z2,z3,z532,z4,z6]),(0,[z0,z1078,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1079])],[(0,[z0,z2,z3,z4,z944,z6]),(0,[z32,z0,z2,z3,z4,z228]),(0,[z0,z2,z3,z4,z1080,z6])],[],[(0,[z193,z18,z2,z10,z5,z6]),(0,[z48,z2,z3,z996,z5,z6]),(0,[z0,z2,z3,z4,z133,z50]),(0,[z0,z2,z3,z4,z1081,z6]),(0,[z0,z2,z3,z556,z83,z6])],[(0,[z0,z1082,z3,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z862]),(0,[z0,z2,z3,z4,z140,z252])],[(0,[z0,z2,z3,z4,z6,z252])],[(0,[z0,z71,z369,z2,z3,z5]),(0,[z74,z306,z2,z3,z4,z6]),(0,[z0,z483,z2,z22,z4,z6]),(0,[z0,z2,z3,z4,z5,z1083]),(0,[z0,z1084,z2,z4,z5,z6]),(0,[z1085,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z217,z5,z6]),(0,[z0,z2,z3,z1086,z5,z6]),(0,[z0,z59,z2,z67,z4,z258])],[(0,[z16,z28,z3,z4,z5,z70]),(0,[z0,z2,z1087,z4,z5,z6]),(0,[z637,z0,z101,z2,z4,z6])],[(0,[z18,z0,z2,z4,z5,z228]),(0,[z18,z0,z2,z4,z140,z167]),(0,[z0,z2,z4,z5,z746,z124])],[(0,[z7,z0,z1088,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1013]),(0,[z0,z2,z3,z4,z5,z867]),(0,[z193,z2,z3,z10,z5,z6]),(0,[z32,z0,z369,z2,z3,z4])],[(0,[z7,z0,z2,z4,z5,z273]),(0,[z18,z0,z2,z4,z5,z862]),(0,[z0,z1089,z2,z4,z5,z6])],[(0,[z0,z2,z3,z1090,z4,z6]),(0,[z0,z1091,z2,z3,z4,z6])],[(0,[z7,z0,z2,z4,z530,z6]),(0,[z0,z121,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z1092,z6]),(0,[z0,z45,z3,z109,z217,z6]),(0,[z0,z1093,z2,z3,z4,z6]),(0,[z0,z71,z2,z3,z411,z6])],[(0,[z0,z2,z1094,z4,z5,z6]),(0,[z18,z0,z483,z2,z4,z6]),(0,[z535,z0,z335,z3,z4,z6]),(0,[z0,z2,z129,z574,z4,z6]),(0,[z32,z98,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z1095])]],
   [[(0,[z18,z0,z2,z770,z5,z6]),(0,[z0,z2,z3,z4,z1096,z5]),(0,[z32,z0,z2,z213,z4,z6]),(0,[z0,z2,z1097,z4,z5,z6]),(0,[z0,z2,z4,z5,z1098,z6])],[(0,[z0,z1099,z2,z3,z4,z5]),(0,[z74,z144,z1,z3,z4,z6]),(0,[z0,z2,z1100,z4,z5,z6]),(0,[z7,z32,z0,z2,z4,z6]),(0,[z18,z0,z2,z4,z868,z6]),(0,[z18,z2,z269,z4,z201,z6]),(0,[z74,z32,z2,z3,z4,z6]),(0,[z32,z151,z2,z3,z4,z6])],[],[(0,[z0,z46,z282,z2,z3,z6]),(0,[z18,z0,z2,z4,z773,z6])],[(0,[z0,z130,z2,z3,z4,z5]),(0,[z0,z1101,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z1102,z6]),(0,[z0,z1103,z2,z4,z5,z6])],[(0,[z74,z7,z0,z2,z4,z228])],[(0,[z0,z506,z3,z4,z5,z6]),(0,[z0,z1104,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1105,z6]),(0,[z0,z2,z3,z4,z760,z6])],[(0,[z7,z0,z2,z4,z5,z393]),(0,[z0,z2,z3,z4,z6,z1106]),(0,[z18,z20,z2,z4,z5,z35]),(0,[z18,z0,z25,z4,z26,z6]),(0,[z32,z0,z2,z3,z4,z790]),(0,[z0,z2,z1107,z4,z5,z6])],[(0,[z210,z0,z2,z4,z5,z78])],[(1,[z2,z3,z4,z721,z6]),(0,[z0,z3,z745,z89,z5,z6])],[(0,[z74,z7,z2,z4,z33,z6]),(0,[z1108,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1109,z6])],[(0,[z0,z160,z2,z3,z4,z6]),(0,[z0,z160,z178,z2,z3,z4]),(0,[z0,z2,z4,z5,z1110,z6]),(0,[z0,z2,z3,z4,z5,z987]),(0,[z192,z0,z2,z4,z5,z182]),(0,[z193,z2,z3,z996,z5,z6]),(0,[z74,z11,z2,z3,z4,z21]),(0,[z74,z0,z12,z2,z3,z137]),(0,[z0,z2,z1111,z4,z5,z6]),(0,[z0,z2,z54,z4,z5,z55]),(0,[z0,z2,z3,z4,z56,z6])],[(0,[z0,z2,z4,z5,z84,z228]),(0,[z0,z59,z2,z3,z4,z584])],[(0,[z193,z0,z2,z3,z5,z393]),(0,[z73,z0,z225,z3,z4,z6]),(0,[z0,z42,z2,z14,z5,z6])],[(0,[z7,z2,z700,z4,z5,z6])]],
   [[(0,[z0,z2,z1112,z4,z5,z6]),(0,[z0,z2,z3,z4,z1113,z6]),(0,[z0,z2,z3,z4,z140,z608]),(0,[z0,z2,z1114,z4,z5,z6])],[(0,[z0,z2,z1115,z4,z5,z6]),(0,[z7,z398,z2,z47,z4,z6]),(0,[z0,z2,z3,z1116,z4,z6])],[(0,[z0,z2,z1117,z4,z5,z6]),(0,[z74,z0,z2,z3,z80,z6]),(0,[z32,z0,z2,z117,z4,z6]),(0,[z11,z262,z2,z3,z5,z21]),(0,[z0,z2,z3,z4,z1118,z5])],[(0,[z32,z0,z282,z2,z3,z6]),(0,[z7,z0,z2,z4,z489,z6]),(0,[z1119,z0,z2,z4,z5,z6])],[(0,[z18,z0,z282,z2,z5,z6]),(0,[z0,z2,z3,z4,z5,z1120])],[(0,[z0,z2,z3,z4,z1121,z6]),(0,[z0,z2,z3,z4,z1122,z6])],[(0,[z144,z0,z284,z3,z5,z6]),(0,[z0,z178,z46,z2,z3,z4]),(0,[z32,z0,z2,z3,z4,z260]),(0,[z0,z2,z558,z4,z343,z6]),(0,[z0,z2,z3,z1123,z5,z6])],[(0,[z0,z284,z2,z3,z5,z6])],[(0,[z0,z42,z2,z334,z5,z6]),(0,[z0,z506,z262,z3,z5,z6]),(0,[z0,z2,z3,z1124,z5,z6]),(0,[z0,z45,z121,z3,z109,z6]),(0,[z0,z12,z2,z3,z5,z498]),(0,[z0,z2,z3,z60,z56,z92])],[],[(0,[z0,z2,z103,z4,z5,z6]),(0,[z1125,z0,z2,z4,z5,z6])],[(0,[z32,z0,z2,z4,z515,z6]),(0,[z74,z0,z2,z3,z883,z6]),(0,[z0,z2,z3,z5,z1126,z6])],[(0,[z7,z0,z2,z4,z5,z200]),(0,[z7,z433,z2,z4,z5,z6]),(0,[z18,z0,z2,z9,z4,z5]),(0,[z0,z2,z3,z4,z1127,z6]),(0,[z32,z0,z2,z4,z273,z870]),(0,[z2,z3,z4,z5,z35,z727]),(0,[z0,z1128,z2,z3,z4,z5])],[(0,[z0,z284,z130,z2,z3,z5]),(0,[z0,z183,z13,z4,z5,z6])],[(0,[z18,z32,z0,z2,z4,z50]),(0,[z18,z0,z2,z4,z5,z260]),(0,[z32,z0,z2,z3,z4,z917]),(0,[z0,z2,z1129,z4,z5,z6]),(0,[z0,z2,z348,z4,z5,z124])],[(0,[z2,z3,z49,z996,z5,z6]),(0,[z32,z0,z2,z3,z4,z826]),(0,[z0,z1130,z2,z3,z4,z202])]],
   [[(0,[z16,z46,z28,z3,z4,z6]),(0,[z1131,z0,z2,z4,z5,z6]),(0,[z0,z2,z22,z4,z5,z228]),(0,[z18,z0,z2,z4,z333,z6])],[(0,[z20,z2,z3,z4,z35,z252]),(0,[z0,z2,z3,z4,z140,z879])],[(0,[z0,z2,z3,z4,z1132,z6]),(0,[z0,z2,z3,z4,z6,z879])],[(0,[z0,z2,z1133,z4,z5,z6])],[(0,[z355,z0,z2,z3,z82,z6]),(0,[z0,z262,z2,z22,z5,z6]),(0,[z0,z2,z3,z4,z5,z106])],[(0,[z461,z0,z2,z384,z5,z6]),(0,[z0,z2,z3,z4,z1134,z6]),(0,[z32,z0,z142,z2,z3,z4])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z174,z6]),(0,[z74,z0,z119,z3,z161,z6])],[(0,[z7,z0,z2,z4,z201,z6]),(0,[z18,z0,z2,z828,z5,z6]),(0,[z0,z2,z3,z4,z5,z803]),(0,[z0,z2,z1135,z4,z5,z6]),(0,[z0,z2,z3,z4,z1136,z6])],[(0,[z7,z0,z79,z4,z5,z6]),(0,[z0,z2,z158,z3,z4,z6]),(0,[z0,z2,z1137,z4,z5,z6]),(0,[z0,z2,z375,z4,z8,z6])],[(0,[z0,z2,z4,z5,z55,z228]),(0,[z18,z572,z2,z4,z5,z6]),(0,[z32,z0,z2,z3,z4,z163]),(0,[z0,z2,z356,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z5,z1138]),(0,[z0,z2,z4,z5,z78,z124]),(0,[z193,z74,z2,z3,z10,z6]),(0,[z0,z3,z4,z5,z6,z1139]),(0,[z0,z2,z4,z5,z273,z870])],[(0,[z11,z7,z2,z4,z5,z21]),(0,[z0,z2,z3,z4,z5,z1022])],[(0,[z162,z0,z2,z4,z5,z200]),(0,[z0,z12,z2,z3,z5,z111])],[(0,[z0,z2,z9,z352,z4,z5]),(0,[z32,z0,z2,z3,z4,z180]),(0,[z0,z2,z3,z4,z140,z133])],[(0,[z32,z331,z2,z3,z4,z6]),(0,[z0,z2,z1140,z4,z5,z6])]],
   [[(0,[z0,z430,z178,z2,z4,z5]),(0,[z74,z0,z1067,z2,z3,z4]),(0,[z0,z1141,z2,z3,z4,z6])],[(0,[z0,z284,z430,z2,z5,z6]),(0,[z0,z1142,z2,z3,z4,z6]),(0,[z18,z2,z477,z4,z5,z6]),(0,[z18,z0,z2,z4,z5,z163]),(0,[z0,z2,z3,z4,z1143,z6]),(0,[z74,z0,z2,z22,z4,z6]),(0,[z74,z0,z2,z3,z4,z393]),(0,[z0,z2,z3,z4,z1144,z6]),(0,[z0,z2,z3,z4,z5,z794])],[(0,[z32,z0,z130,z2,z3,z4]),(0,[z0,z1088,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z343,z35]),(0,[z1145,z0,z2,z4,z5,z6]),(0,[z0,z442,z2,z3,z66,z6]),(0,[z0,z2,z3,z60,z5,z92])],[(0,[z0,z2,z1146,z4,z5,z6]),(0,[z0,z270,z2,z352,z4,z6]),(0,[z0,z2,z1147,z4,z5,z6]),(0,[z0,z1148,z3,z4,z5,z6])],[(0,[z193,z313,z3,z10,z5,z6])],[(0,[z74,z657,z2,z3,z4,z6]),(0,[z32,z0,z2,z3,z4,z949]),(0,[z0,z2,z3,z4,z5,z1149]),(0,[z0,z2,z3,z4,z1150,z6]),(0,[z0,z2,z3,z175,z83,z6])],[(0,[z7,z0,z2,z4,z224,z6]),(0,[z7,z0,z2,z4,z5,z1151]),(0,[z7,z2,z4,z5,z6,z602]),(0,[z7,z0,z2,z4,z503,z6]),(0,[z18,z0,z2,z5,z266,z6]),(0,[z18,z0,z2,z4,z5,z180]),(0,[z0,z2,z1152,z4,z5,z6]),(0,[z74,z32,z2,z3,z80,z6]),(0,[z11,z0,z506,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1153]),(0,[z0,z1154,z2,z4,z5,z6])],[(0,[z7,z32,z2,z4,z31,z6]),(0,[z62,z0,z475,z3,z4,z6]),(0,[z222,z32,z2,z3,z4,z6]),(0,[z32,z2,z3,z4,z533,z6]),(0,[z0,z25,z3,z4,z15,z26])],[(0,[z0,z2,z1155,z3,z4,z5]),(0,[z7,z0,z2,z4,z5,z1156]),(0,[z32,z0,z2,z3,z267,z6]),(0,[z32,z0,z2,z67,z4,z6]),(0,[z0,z353,z2,z3,z4,z83])],[(0,[z0,z130,z265,z2,z4,z5]),(0,[z7,z0,z777,z2,z5,z6]),(0,[z1157,z0,z2,z3,z4,z6]),(0,[z0,z1158,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1159]),(0,[z107,z0,z420,z3,z4,z6]),(0,[z74,z667,z2,z3,z4,z6]),(0,[z0,z1160,z2,z3,z4,z6]),(1,[z0,z2,z3,z5,z794])],[(0,[z16,z32,z28,z3,z4,z6]),(0,[z74,z0,z2,z3,z217,z6]),(0,[z0,z3,z4,z5,z1161,z6])],[(0,[z32,z0,z284,z2,z3,z6]),(0,[z0,z2,z3,z4,z1162,z6]),(0,[z0,z313,z3,z314,z4,z6])],[(0,[z18,z0,z284,z2,z5,z6]),(0,[z0,z2,z1163,z3,z4,z6]),(0,[z0,z2,z129,z4,z550,z6]),(0,[z0,z2,z3,z140,z111,z167])],[(0,[z0,z2,z3,z82,z84,z6])],[(0,[z1164,z0,z2,z4,z5,z6]),(0,[z74,z18,z2,z4,z33,z6]),(0,[z18,z0,z353,z2,z4,z5]),(0,[z18,z0,z59,z2,z4,z258]),(0,[z74,z0,z2,z139,z4,z124]),(0,[z32,z0,z506,z3,z4,z6]),(0,[z0,z2,z3,z4,z273,z258]),(0,[z0,z95,z3,z89,z5,z6]),(0,[z0,z2,z3,z5,z794,z137])]],
   [[(0,[z0,z2,z3,z4,z1039,z6]),(0,[z0,z2,z4,z5,z200,z124]),(0,[z74,z0,z2,z1070,z4,z6]),(0,[z0,z1165,z2,z4,z5,z6])],[(0,[z0,z160,z265,z2,z4,z6]),(0,[z0,z2,z4,z5,z6,z1166]),(0,[z0,z2,z3,z4,z24,z167])],[(0,[z0,z2,z3,z1167,z4,z6]),(0,[z0,z2,z3,z82,z5,z6]),(0,[z0,z2,z3,z1168,z82,z5])],[(0,[z0,z2,z3,z1169,z5,z6]),(0,[z0,z3,z9,z79,z4,z5]),(0,[z74,z48,z2,z3,z49,z6]),(0,[z0,z1170,z2,z3,z4,z174])],[(0,[z0,z430,z160,z2,z4,z6]),(0,[z0,z2,z3,z763,z5,z6]),(0,[z0,z2,z3,z5,z92,z155]),(0,[z32,z68,z2,z3,z4,z6]),(0,[z32,z0,z2,z884,z4,z6]),(0,[z32,z2,z3,z4,z6,z401]),(0,[z0,z2,z3,z4,z5,z1171]),(0,[z0,z2,z1172,z4,z5,z6]),(0,[z0,z2,z3,z5,z92,z794])],[(0,[z315,z0,z2,z334,z5,z6]),(0,[z7,z2,z47,z4,z5,z228]),(0,[z74,z0,z2,z3,z4,z200]),(0,[z1173,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z390,z4,z6]),(0,[z0,z788,z13,z4,z5,z6])],[(0,[z7,z0,z2,z158,z4,z6])],[(0,[z0,z2,z3,z4,z5,z1174]),(0,[z0,z2,z131,z4,z362,z6]),(0,[z18,z0,z506,z4,z5,z6]),(0,[z74,z2,z3,z4,z33,z6]),(0,[z32,z0,z304,z2,z3,z6]),(0,[z0,z1175,z3,z4,z5,z6]),(0,[z0,z126,z2,z4,z84,z6]),(0,[z0,z2,z1176,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1177])],[(0,[z11,z506,z3,z4,z5,z21]),(0,[z0,z121,z2,z3,z530,z6])],[(0,[z0,z2,z3,z4,z5,z1178]),(0,[z0,z2,z4,z5,z6,z1179]),(0,[z0,z119,z3,z745,z5,z6])],[(0,[z32,z0,z2,z3,z4,z256]),(0,[z48,z0,z313,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z1180])],[(0,[z0,z2,z3,z4,z362,z6]),(0,[z0,z2,z3,z4,z1181,z6])],[(0,[z0,z284,z265,z2,z5,z6]),(0,[z0,z2,z3,z4,z1182,z6]),(0,[z0,z2,z3,z4,z273,z50]),(0,[z680,z2,z3,z4,z5,z21]),(0,[z0,z2,z3,z267,z5,z6])],[(0,[z0,z1183,z2,z4,z5,z6]),(0,[z297,z0,z2,z4,z8,z6]),(0,[z0,z270,z2,z3,z4,z6])],[(0,[z0,z1184,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z343,z6]),(0,[z0,z3,z4,z5,z710,z37])],[(0,[z7,z0,z2,z65,z83,z6]),(0,[z18,z0,z398,z2,z4,z6]),(0,[z0,z1067,z2,z3,z4,z5]),(0,[z572,z0,z2,z129,z4,z6])]],
   [[(0,[z0,z2,z1185,z4,z5,z6]),(0,[z0,z36,z3,z4,z5,z256]),(0,[z193,z32,z2,z3,z10,z6]),(0,[z0,z2,z792,z4,z5,z6]),(0,[z0,z1186,z2,z3,z5,z6]),(0,[z1187,z0,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1188])],[(0,[z0,z2,z4,z5,z1189,z6]),(0,[z0,z2,z5,z141,z266,z6]),(0,[z0,z2,z1190,z4,z5,z6]),(0,[z0,z34,z3,z4,z5,z710])],[(0,[z18,z0,z2,z4,z5,z256]),(0,[z18,z0,z2,z981,z5,z6]),(0,[z408,z0,z12,z2,z3,z5]),(0,[z74,z0,z1067,z2,z3,z82]),(0,[z74,z0,z353,z2,z3,z4]),(0,[z32,z2,z4,z31,z149,z6]),(0,[z0,z2,z3,z5,z6,z1191]),(0,[z0,z2,z4,z5,z1192,z6])],[(0,[z0,z2,z3,z4,z880,z6]),(0,[z0,z2,z57,z114,z5,z260])],[(0,[z18,z0,z46,z2,z4,z6]),(0,[z0,z1170,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z1193,z6])],[(0,[z74,z20,z7,z2,z4,z6]),(0,[z0,z2,z3,z1194,z5,z6]),(0,[z0,z2,z54,z4,z5,z77])],[(0,[z0,z1195,z2,z3,z4,z6]),(0,[z0,z270,z3,z79,z4,z6])],[(0,[z0,z119,z3,z161,z5,z180]),(0,[z0,z2,z3,z4,z460,z6]),(0,[z0,z2,z4,z5,z55,z746]),(0,[z0,z12,z2,z3,z5,z794])],[(0,[z193,z199,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z1196,z6])],[(0,[z16,z74,z28,z3,z4,z6]),(0,[z0,z2,z3,z4,z893,z6]),(0,[z48,z2,z3,z49,z174,z6]),(0,[z74,z0,z2,z4,z149,z6]),(0,[z0,z2,z3,z5,z6,z1197]),(0,[z0,z101,z2,z4,z772,z6]),(0,[z0,z2,z3,z4,z5,z1198])],[(0,[z7,z0,z178,z2,z4,z5]),(0,[z0,z2,z3,z4,z83,z273])],[(0,[z193,z74,z7,z2,z4,z6])],[(0,[z1199,z0,z2,z3,z4,z6])],[(0,[z0,z265,z282,z2,z5,z6]),(0,[z0,z2,z3,z4,z1200,z6]),(0,[z7,z0,z313,z4,z5,z6]),(0,[z0,z2,z22,z5,z266,z6]),(0,[z0,z2,z1201,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z710]),(0,[z0,z2,z3,z4,z1202,z6]),(0,[z0,z2,z4,z5,z6,z746]),(0,[z0,z2,z4,z1203,z5,z6])],[(0,[z0,z398,z2,z3,z4,z6]),(0,[z0,z115,z79,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1204]),(0,[z0,z483,z2,z4,z141,z6])],[(0,[z0,z313,z3,z4,z5,z6])]],
   [[(0,[z0,z1205,z2,z3,z4,z5]),(0,[z74,z0,z2,z1009,z4,z6]),(0,[z0,z2,z3,z1206,z5,z6])],[(0,[z0,z2,z3,z4,z321,z6]),(0,[z74,z0,z2,z3,z4,z1156]),(0,[z32,z0,z2,z998,z4,z6]),(0,[z0,z441,z3,z4,z109,z6]),(0,[z0,z2,z3,z4,z1207,z6])],[(0,[z18,z7,z2,z4,z5,z200]),(0,[z74,z0,z2,z3,z4,z15]),(0,[z0,z1208,z2,z3,z5,z6]),(0,[z0,z45,z3,z4,z783,z6])],[(0,[z193,z0,z313,z3,z5,z6]),(0,[z74,z2,z3,z82,z33,z6]),(0,[z0,z405,z3,z4,z5,z29])],[(0,[z0,z2,z3,z4,z5,z1209])],[(0,[z0,z2,z3,z4,z5,z1210]),(0,[z0,z2,z3,z217,z84,z6])],[(0,[z0,z1211,z2,z3,z5,z6]),(0,[z18,z0,z1212,z2,z4,z5]),(0,[z1213,z2,z3,z4,z5,z6]),(0,[z0,z2,z57,z114,z5,z163])],[(0,[z7,z0,z2,z5,z111,z6]),(0,[z0,z475,z3,z4,z26,z6]),(0,[z0,z2,z1214,z4,z5,z6])],[(0,[z0,z1215,z2,z3,z4,z6]),(0,[z74,z0,z2,z3,z4,z273]),(0,[z11,z2,z3,z4,z5,z21]),(0,[z0,z2,z3,z1216,z5,z6])],[(0,[z7,z32,z0,z2,z4,z200]),(0,[z18,z0,z2,z4,z241,z6]),(0,[z526,z2,z3,z4,z5,z21]),(0,[z0,z2,z3,z217,z5,z6])],[(0,[z0,z2,z3,z1217,z5,z6]),(0,[z0,z2,z3,z267,z5,z1171]),(0,[z0,z1218,z2,z4,z5,z6])],[],[(0,[z0,z2,z1219,z4,z5,z6]),(0,[z18,z2,z4,z5,z6,z619]),(0,[z32,z0,z2,z3,z82,z6]),(0,[z74,z539,z2,z3,z4,z6]),(0,[z0,z262,z2,z3,z140,z5]),(0,[z0,z2,z3,z4,z731,z5])],[],[(0,[z7,z0,z160,z2,z4,z6]),(0,[z144,z754,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z66,z273]),(0,[z0,z1220,z2,z3,z4,z6]),(0,[z0,z2,z3,z745,z5,z6])],[(0,[z0,z2,z4,z5,z1221,z6]),(0,[z74,z2,z3,z4,z61,z6]),(0,[z2,z3,z4,z5,z1222,z6])]],
   [[(0,[z0,z183,z104,z13,z5,z6]),(0,[z0,z2,z3,z4,z530,z6])],[(0,[z1223,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z728,z5,z6]),(0,[z0,z304,z2,z3,z140,z167])],[],[(0,[z0,z2,z3,z5,z6,z1224]),(0,[z74,z0,z2,z3,z1168,z4])],[(0,[z7,z0,z707,z4,z5,z6]),(0,[z692,z2,z3,z4,z5,z35]),(0,[z0,z2,z3,z4,z5,z1225])],[(0,[z0,z3,z4,z1226,z5,z6]),(0,[z0,z2,z1227,z4,z5,z6]),(0,[z0,z59,z2,z3,z4,z24]),(0,[z1228,z0,z2,z4,z5,z6])],[(0,[z0,z3,z4,z5,z29,z99]),(0,[z32,z0,z2,z356,z4,z6])],[(0,[z16,z282,z28,z3,z5,z6]),(0,[z0,z707,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z1229])],[(0,[z0,z2,z4,z5,z6,z1230]),(0,[z20,z2,z3,z4,z5,z727]),(0,[z0,z2,z57,z72,z5,z6])],[(0,[z638,z7,z2,z4,z5,z6])],[(0,[z74,z0,z2,z3,z828,z6]),(0,[z0,z34,z184,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z393]),(0,[z0,z1128,z2,z3,z217,z5])],[(0,[z18,z0,z2,z4,z5,z1024]),(0,[z1231,z0,z2,z4,z5,z6]),(0,[z74,z0,z2,z387,z4,z6]),(0,[z0,z2,z90,z4,z84,z6]),(0,[z0,z71,z2,z3,z5,z393]),(0,[z0,z25,z323,z4,z26,z6])],[(0,[z2,z3,z4,z31,z721,z6]),(0,[z0,z2,z1232,z3,z4,z5]),(0,[z0,z1233,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1234,z6]),(0,[z7,z0,z1235,z4,z5,z6]),(0,[z0,z2,z3,z4,z140,z76]),(0,[z1236,z0,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z6,z1237])],[(0,[z123,z0,z2,z88,z4,z6]),(0,[z32,z0,z2,z54,z4,z55]),(0,[z20,z560,z2,z3,z4,z5])],[(0,[z0,z2,z3,z1238,z5,z6]),(0,[z0,z2,z390,z4,z174,z6]),(0,[z74,z0,z834,z2,z3,z4]),(0,[z32,z0,z2,z3,z111,z6]),(0,[z1239,z0,z2,z3,z5,z6])]],
   [[(0,[z74,z7,z0,z2,z82,z6]),(0,[z18,z0,z2,z4,z24,z5]),(0,[z0,z2,z4,z728,z5,z6]),(0,[z0,z2,z3,z4,z1240,z6]),(0,[z0,z2,z3,z4,z1241,z6])],[(0,[z16,z265,z28,z4,z5,z6])],[(0,[z331,z2,z3,z49,z5,z6]),(0,[z0,z42,z2,z14,z460,z6]),(0,[z0,z2,z3,z4,z167,z879])],[(0,[z0,z2,z3,z4,z1242,z6]),(0,[z7,z0,z2,z4,z5,z750]),(0,[z0,z1243,z2,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z1244])],[(0,[z32,z0,z2,z3,z815,z50])],[(0,[z74,z7,z1,z2,z4,z6]),(0,[z7,z2,z808,z4,z5,z6]),(0,[z0,z1245,z3,z4,z5,z6]),(0,[z0,z3,z4,z102,z133,z6]),(0,[z0,z95,z356,z89,z5,z6]),(0,[z0,z2,z387,z4,z202,z6]),(0,[z0,z2,z3,z4,z489,z6])],[(0,[z7,z0,z4,z5,z102,z6]),(0,[z0,z2,z3,z996,z5,z6]),(0,[z74,z0,z313,z3,z4,z6])],[(0,[z0,z2,z3,z1246,z5,z6])],[(0,[z215,z0,z2,z4,z5,z228]),(0,[z18,z0,z2,z4,z5,z1037]),(0,[z74,z0,z1003,z3,z4,z6])],[(0,[z7,z0,z2,z4,z5,z228]),(0,[z0,z2,z4,z1247,z5,z6]),(0,[z0,z71,z2,z3,z82,z6]),(0,[z32,z2,z188,z3,z4,z6]),(0,[z0,z511,z3,z4,z109,z6])],[(0,[z193,z2,z3,z9,z10,z5]),(0,[z32,z0,z95,z3,z89,z6])],[(0,[z18,z0,z304,z2,z5,z6]),(0,[z0,z2,z3,z4,z1248,z6])],[(0,[z0,z2,z3,z4,z1249,z6]),(0,[z7,z32,z0,z2,z4,z273]),(0,[z74,z32,z2,z3,z4,z273]),(0,[z0,z2,z225,z3,z82,z6]),(0,[z0,z2,z3,z1250,z4,z6])],[(0,[z16,z28,z3,z4,z5,z256]),(0,[z0,z1212,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1251,z6]),(0,[z297,z0,z2,z574,z4,z6]),(0,[z1252,z2,z3,z4,z5,z6])],[(0,[z0,z130,z46,z2,z3,z4]),(0,[z0,z2,z3,z4,z5,z863]),(0,[z0,z2,z3,z4,z5,z200]),(0,[z32,z0,z2,z3,z4,z454]),(0,[z0,z1253,z2,z4,z5,z6]),(0,[z0,z2,z340,z4,z5,z124]),(0,[z0,z2,z3,z4,z140,z164])],[(0,[z7,z432,z2,z4,z5,z6]),(0,[z7,z0,z2,z866,z5,z6]),(0,[z0,z1254,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z70]),(0,[z32,z0,z2,z254,z4,z6]),(0,[z7,z136,z2,z4,z5,z6]),(0,[z0,z3,z5,z266,z102,z6]),(0,[z0,z12,z2,z117,z4,z5])],[(0,[z7,z0,z2,z4,z133,z6]),(0,[z74,z0,z2,z57,z114,z6]),(0,[z0,z45,z335,z3,z4,z6]),(0,[z0,z2,z4,z5,z1255,z6])],[(0,[z32,z2,z103,z4,z31,z6]),(0,[z0,z2,z3,z4,z5,z1256]),(0,[z0,z2,z3,z4,z1257,z6])],[(0,[z0,z2,z3,z4,z6,z1258])],[(0,[z0,z2,z4,z1259,z5,z6]),(0,[z0,z104,z2,z3,z1000,z6])],[(0,[z16,z74,z7,z2,z4,z6]),(0,[z0,z765,z2,z3,z4,z5]),(0,[z74,z0,z2,z3,z1168,z82]),(0,[z0,z2,z3,z4,z1260,z6])],[(0,[z18,z0,z2,z4,z5,z454]),(0,[z0,z958,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1261]),(0,[z7,z32,z2,z47,z4,z6]),(0,[z18,z0,z270,z2,z4,z6]),(0,[z2,z3,z4,z5,z1262,z6])],[(0,[z7,z0,z25,z4,z26,z6]),(0,[z0,z2,z3,z82,z76,z6]),(0,[z74,z0,z2,z103,z4,z6]),(0,[z0,z397,z3,z4,z26,z6]),(0,[z0,z59,z2,z3,z4,z258])],[(0,[z0,z2,z3,z4,z201,z6]),(0,[z0,z2,z558,z4,z5,z200]),(0,[z0,z95,z363,z3,z5,z6]),(0,[z74,z0,z2,z4,z141,z6]),(1,[z0,z2,z3,z4,z879])],[(0,[z380,z0,z2,z476,z5,z6]),(0,[z0,z2,z3,z1263,z5,z6]),(0,[z0,z2,z4,z5,z6,z1264])],[(0,[z0,z2,z4,z5,z1265,z6]),(0,[z0,z2,z1266,z4,z5,z6]),(0,[z2,z3,z4,z5,z727,z6])],[(0,[z0,z2,z3,z4,z5,z1267]),(0,[z0,z2,z3,z4,z1268,z6])],[(0,[z0,z71,z2,z3,z314,z6]),(0,[z74,z0,z2,z3,z4,z24])],[(0,[z0,z2,z3,z4,z5,z1269]),(0,[z32,z2,z3,z4,z31,z6]),(0,[z0,z1270,z2,z3,z4,z6]),(0,[z1271,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z80,z241,z6])]],
   [[(0,[z0,z2,z22,z4,z5,z124]),(0,[z0,z2,z387,z4,z5,z780]),(0,[z0,z2,z3,z4,z1272,z6])],[(0,[z0,z483,z262,z2,z3,z6]),(0,[z0,z1273,z2,z3,z5,z6])],[(0,[z0,z2,z4,z515,z174,z6]),(0,[z0,z506,z3,z4,z140,z5]),(0,[z0,z1274,z2,z4,z5,z6])],[(0,[z16,z0,z284,z3,z5,z6]),(0,[z74,z2,z3,z4,z236,z6]),(0,[z0,z22,z4,z5,z102,z6]),(0,[z0,z1275,z2,z4,z5,z6])],[(0,[z0,z1276,z2,z3,z5,z6]),(0,[z0,z2,z131,z4,z224,z6]),(0,[z7,z0,z2,z4,z5,z50]),(0,[z0,z2,z3,z4,z1277,z6]),(0,[z0,z2,z3,z1278,z5,z6])],[(0,[z74,z7,z32,z2,z4,z6]),(0,[z7,z0,z2,z80,z5,z6]),(0,[z74,z112,z2,z3,z4,z6]),(0,[z0,z25,z225,z3,z4,z6]),(0,[z0,z59,z2,z3,z4,z50]),(0,[z0,z2,z3,z4,z1279,z6]),(0,[z1280,z0,z2,z3,z4,z6])],[(0,[z7,z0,z2,z4,z5,z798]),(0,[z18,z0,z34,z4,z5,z29])],[(0,[z0,z3,z4,z5,z29,z256]),(0,[z0,z2,z3,z4,z1281,z6]),(0,[z486,z0,z234,z4,z5,z6]),(0,[z0,z36,z2,z117,z4,z5])],[(0,[z7,z704,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1151]),(0,[z0,z2,z3,z4,z503,z6]),(0,[z0,z1282,z3,z4,z5,z6])],[(0,[z18,z0,z369,z2,z4,z5])],[(0,[z0,z2,z3,z4,z5,z1156]),(0,[z0,z2,z4,z5,z55,z182]),(0,[z32,z637,z2,z3,z4,z6])],[(0,[z0,z1283,z3,z4,z5,z6]),(0,[z1284,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1285,z6])],[(0,[z7,z0,z262,z2,z5,z6]),(0,[z18,z0,z838,z2,z4,z5])],[(0,[z0,z2,z1286,z4,z5,z6]),(0,[z0,z262,z2,z3,z133,z6]),(0,[z0,z1287,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z5,z907]),(0,[z0,z2,z57,z476,z5,z6]),(0,[z7,z0,z2,z4,z5,z260]),(0,[z74,z0,z2,z3,z9,z4]),(0,[z32,z0,z2,z3,z4,z867])],[(0,[z7,z0,z2,z4,z15,z5]),(0,[z0,z12,z2,z3,z5,z404]),(0,[z0,z2,z3,z4,z1288,z6]),(0,[z0,z2,z3,z1168,z4,z5]),(0,[z74,z2,z3,z4,z606,z6]),(0,[z1289,z0,z2,z3,z4,z6])]],
   [[(0,[z32,z0,z430,z2,z4,z6]),(0,[z7,z0,z2,z4,z333,z6]),(0,[z18,z0,z2,z4,z6,z252]),(0,[z661,z2,z3,z4,z5,z35]),(0,[z0,z42,z2,z14,z489,z6])],[(0,[z7,z0,z2,z819,z5,z6]),(0,[z0,z2,z3,z4,z5,z273])],[(0,[z18,z637,z2,z4,z5,z6])],[(0,[z0,z1290,z2,z3,z5,z6]),(0,[z0,z1291,z2,z3,z4,z6])],[(0,[z7,z0,z2,z4,z5,z810]),(0,[z74,z18,z0,z2,z82,z6]),(0,[z32,z0,z2,z558,z4,z6]),(0,[z0,z71,z2,z3,z530,z6]),(0,[z0,z2,z3,z4,z1292,z6]),(0,[z0,z142,z2,z3,z4,z5])],[(0,[z0,z2,z1293,z3,z4,z5]),(0,[z0,z2,z3,z4,z1294,z6]),(0,[z0,z2,z3,z4,z5,z1295]),(0,[z0,z2,z523,z4,z5,z124]),(0,[z0,z12,z2,z3,z5,z238])],[(0,[z0,z804,z2,z3,z5,z6]),(0,[z0,z2,z1296,z4,z5,z6]),(0,[z0,z2,z22,z4,z5,z55]),(0,[z0,z2,z356,z4,z530,z6])],[(0,[z7,z0,z2,z4,z164,z6]),(0,[z118,z0,z2,z3,z4,z273]),(0,[z0,z104,z2,z356,z5,z6]),(0,[z0,z1297,z2,z4,z5,z6])],[(0,[z16,z754,z3,z4,z5,z6]),(0,[z0,z1298,z2,z4,z5,z6]),(0,[z32,z0,z250,z2,z4,z6]),(0,[z0,z262,z2,z3,z5,z37])],[(0,[z74,z0,z2,z3,z4,z70]),(0,[z74,z136,z2,z3,z4,z6]),(0,[z0,z59,z2,z3,z4,z322])],[(0,[z18,z0,z95,z89,z5,z6]),(0,[z0,z2,z3,z822,z5,z6]),(0,[z32,z0,z2,z4,z6,z216]),(0,[z0,z146,z2,z4,z84,z6])],[(0,[z0,z95,z3,z549,z5,z6]),(0,[z0,z2,z3,z4,z6,z1299])],[(0,[z0,z420,z3,z4,z109,z6]),(0,[z0,z2,z3,z4,z1300,z6])],[(0,[z0,z430,z282,z2,z5,z6]),(0,[z32,z0,z2,z3,z4,z888])],[(0,[z0,z2,z3,z4,z1301,z6]),(0,[z0,z2,z3,z4,z1302,z6]),(0,[z18,z0,z2,z314,z4,z6])],[(0,[z74,z0,z2,z131,z4,z6]),(0,[z297,z0,z2,z4,z5,z228])]],
   [[(0,[z136,z0,z2,z4,z84,z6]),(0,[z0,z2,z1303,z4,z5,z6])],[(0,[z7,z0,z2,z4,z202,z6]),(0,[z7,z0,z2,z4,z5,z163]),(0,[z0,z2,z3,z4,z5,z1304]),(0,[z0,z2,z3,z65,z720,z6])],[],[],[(0,[z0,z284,z178,z2,z3,z5]),(1,[z2,z3,z996,z5,z6]),(0,[z0,z2,z3,z4,z1305,z5])],[(0,[z0,z2,z139,z4,z5,z228]),(0,[z32,z0,z115,z2,z4,z6]),(0,[z0,z2,z3,z530,z83,z6]),(0,[z0,z2,z3,z4,z1306,z6])],[(0,[z0,z178,z282,z2,z3,z5]),(0,[z0,z2,z129,z4,z147,z6]),(0,[z74,z0,z2,z3,z4,z784]),(0,[z0,z183,z788,z4,z5,z6])],[(0,[z18,z0,z796,z2,z4,z5]),(0,[z18,z0,z2,z4,z56,z6]),(0,[z193,z369,z2,z3,z10,z5])],[(0,[z0,z3,z1307,z4,z5,z6]),(0,[z20,z32,z2,z3,z4,z35]),(0,[z0,z353,z25,z3,z4,z26]),(0,[z0,z2,z3,z4,z772,z6])],[(0,[z0,z2,z254,z4,z5,z6]),(0,[z0,z46,z2,z3,z4,z6]),(0,[z0,z2,z131,z4,z5,z1308]),(0,[z0,z2,z4,z5,z6,z216]),(0,[z0,z2,z3,z4,z1309,z6]),(0,[z0,z2,z4,z5,z6,z1310])],[(0,[z0,z2,z3,z4,z273,z252]),(0,[z0,z2,z3,z1311,z5,z6])],[(0,[z0,z849,z2,z3,z5,z6])],[(0,[z0,z1312,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z140,z167]),(0,[z0,z313,z3,z5,z83,z6]),(0,[z0,z1130,z2,z3,z4,z5]),(0,[z0,z95,z3,z89,z530,z6]),(0,[z0,z2,z728,z14,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1308]),(0,[z0,z2,z3,z4,z5,z946]),(0,[z74,z0,z2,z3,z4,z50]),(0,[z0,z1208,z2,z3,z343,z6])],[(0,[z0,z2,z3,z5,z6,z1313]),(0,[z0,z2,z1314,z4,z5,z6]),(0,[z0,z12,z2,z3,z618,z5])],[(0,[z18,z7,z2,z4,z5,z228]),(0,[z7,z0,z353,z2,z4,z5]),(0,[z7,z0,z59,z2,z4,z258]),(0,[z32,z0,z2,z884,z4,z273]),(0,[z0,z2,z323,z4,z26,z6])]],
   [[(0,[z0,z2,z3,z4,z1315,z5]),(0,[z1316,z0,z2,z3,z4,z6])],[(0,[z0,z2,z3,z5,z6,z1317])],[(0,[z7,z0,z483,z2,z4,z6]),(0,[z18,z0,z71,z2,z66,z6]),(0,[z18,z2,z4,z236,z5,z6]),(0,[z0,z2,z3,z4,z5,z954])],[(0,[z18,z0,z142,z2,z4,z5]),(0,[z0,z2,z3,z1318,z5,z6]),(0,[z74,z0,z2,z117,z4,z6]),(0,[z32,z0,z2,z4,z301,z6]),(0,[z0,z2,z3,z720,z83,z6])],[(0,[z0,z2,z3,z241,z83,z6]),(0,[z0,z2,z3,z80,z66,z6]),(0,[z0,z3,z4,z745,z5,z6])],[(0,[z0,z1319,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1320]),(0,[z0,z2,z1321,z4,z5,z6])],[(0,[z0,z2,z1322,z4,z5,z6]),(0,[z0,z3,z4,z1323,z5,z6]),(0,[z74,z0,z2,z3,z1063,z6]),(0,[z0,z2,z3,z4,z1324,z6])],[(0,[z7,z0,z506,z4,z5,z6]),(0,[z18,z2,z4,z251,z5,z6]),(0,[z32,z0,z2,z3,z4,z106]),(0,[z32,z0,z2,z323,z4,z6]),(0,[z0,z42,z2,z728,z5,z6])],[(0,[z0,z284,z160,z2,z3,z6]),(0,[z0,z2,z3,z4,z5,z1325])],[(0,[z32,z0,z2,z3,z4,z6]),(0,[z32,z0,z178,z2,z3,z4]),(0,[z74,z18,z32,z2,z4,z6]),(0,[z0,z2,z1326,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1327]),(0,[z0,z383,z3,z4,z5,z29]),(0,[z0,z2,z3,z5,z111,z6])],[(0,[z193,z2,z352,z10,z5,z6]),(0,[z247,z0,z2,z90,z4,z6])],[(0,[z0,z2,z3,z4,z174,z6]),(0,[z32,z0,z42,z2,z14,z6]),(0,[z1328,z0,z2,z3,z4,z6]),(0,[z0,z2,z57,z728,z5,z6])],[(0,[z74,z0,z262,z2,z3,z6]),(0,[z0,z262,z2,z3,z5,z29])],[(0,[z0,z1235,z3,z4,z5,z6])],[(0,[z32,z0,z958,z2,z3,z6]),(0,[z32,z0,z2,z3,z266,z6]),(0,[z0,z2,z3,z24,z5,z92])],[(0,[z18,z0,z2,z4,z5,z106]),(0,[z0,z2,z3,z4,z1329,z6])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 496).take 509) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1005).take 434) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1439)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [496, 509, 434] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 153).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 153).take 147).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 300).take 154).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 454).take 58).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [153, 147, 154, 58] = true :=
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

end PEqualNP.Outside.L_meta_88579

theorem PEqualNP.Outside.L_meta_88579 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937069224 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937069224 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88579.solve