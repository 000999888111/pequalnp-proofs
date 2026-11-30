import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88631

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
  Nat.testBit (3939033280 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x1215e1c7e03b6f84#64 ++ 0xa1215e1c7e03b6f8#64 ++ 0xdf3fe3cfe07fff85#64 ++ 0xfdf3fe3cfe07fff8#64 : BitVec 256),
   (0x004c0ed06d85b5b2#64 ++ 0x0004c0ed06d85b5b#64 ++ 0x7fcc3ff0ff87fffe#64 ++ 0xb7fcc3ff0ff87fff#64 : BitVec 256),
   (0x81b0342bb6d8e2d1#64 ++ 0x881b0342bb6d8e2d#64 ++ 0xf7f03c7ffff8e3ff#64 ++ 0x2f7f03c7ffff8e3f#64 : BitVec 256),
   (0x4beec07d036f0360#64 ++ 0x64beec07d036f036#64 ++ 0x9bffc07f03ff03ff#64 ++ 0xc9bffc07f03ff03f#64 : BitVec 256),
   (0xc5fb7f0003f6d800#64 ++ 0x1c5fb7f0003f6d80#64 ++ 0x1fffff8003fffc07#64 ++ 0xf1fffff8003fffc0#64 : BitVec 256),
   (0x3effbbfed8000000#64 ++ 0x03effbbfed800000#64 ++ 0xe2fffffffc000007#64 ++ 0xfe2fffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x004c0ed06d85b5b2 0x0004c0ed06d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1 : W := mkw 0x0aee807d00090360 0x60aee807d0009036 0x82ffc07f000003ff 0xc82ffc07f000003f

def z2 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z3 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z4 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z5 : W := mkw 0x81b0342bb6d8e2d1 0x881b0342bb6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z6 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z7 : W := mkw 0x01a0002902480240 0x001a000290248024 0x93f0007f03f803ff 0x093f0007f03f803f

def z8 : W := mkw 0x80103402b490e091 0x880103402b490e09 0x64003c00fc00e000 0x264003c00fc00e00

def z9 : W := mkw 0xc5fb7b0002724800 0x1c5fb7b000272480 0x02ffff8000780007 0xf02ffff800078000

def z10 : W := mkw 0xc1484e0003f6d800 0x1c1484e0003f6d80 0x1fcc3f8003fffc06 0xb1fcc3f8003fffc0

def z11 : W := mkw 0x0000000120186280 0x8000000012018628 0x150000000078e380 0x0150000000078e38

def z12 : W := mkw 0x0204c045002b0300 0x20204c045002b030 0x9b3fc04f007f0385 0xc9b3fc04f007f038

def z13 : W := mkw 0x10112182e0106c84 0x810112182e0106c8 0x44002380e000fc00 0x344002380e000fc0

def z14 : W := mkw 0x49ea003803440060 0x449ea00380344006 0x00c000300380007a 0x000c000300380007

def z15 : W := mkw 0xcdfb7f3803f6d860 0x5cdfb7f3803f6d86 0x1fffffb003fffc7f 0xf1fffffb003fffc7

def z16 : W := mkw 0x04fb3f0001849000 0x004fb3f000184900 0x1fffff800387fc07 0xf1fffff800387fc0

def z17 : W := mkw 0x3a0480fff8092784 0xa3a0480fff809278 0xe000007ffc000380 0x0e000007ffc00038

def z18 : W := mkw 0x3efffbfff83b6f84 0xa3efffbfff83b6f8 0xfffffffffc7fff87 0xffffffffffc7fff8

def z19 : W := mkw 0x49ea0039034c0260 0x449ea0039034c026 0x93f0007f03f803ff 0x093f0007f03f803f

def z20 : W := mkw 0x13b5e1efe27b6fc4 0xa13b5e1efe27b6fc 0xdfffe3ffe3ffffff 0xfdfffe3ffe3fffff

def z21 : W := mkw 0x004c0efbfd8db7f3 0x8004c0efbfd8db7f 0xffcc3fffff87fffe 0xbffcc3fffff87fff

def z22 : W := mkw 0x3a4c8afed8000000 0x03a4c8afed800000 0xe2cc3ffffc000006 0xbe2cc3ffffc00000

def z23 : W := mkw 0x41004001036f0360 0x641004001036f036 0x1900000003ff03f8 0x01900000003ff03f

def z24 : W := mkw 0x000404c06481a590 0x0000404c06481a59 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z25 : W := mkw 0xc100440003f6d800 0x1c100440003f6d80 0x1d00000003fffc00 0x01d00000003fffc0

def z26 : W := mkw 0xc5fb7f2bb7fefad1 0x9c5fb7f2bb7fefad 0xffffffffffffffff 0xffffffffffffffff

def z27 : W := mkw 0x0011610000324800 0x0001161000032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z28 : W := mkw 0x125defd7edbfffb6 0xa125defd7edbfffb 0xffffffffffffffff 0xffffffffffffffff

def z29 : W := mkw 0x12b5b1eed0000000 0x012b5b1eed000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z30 : W := mkw 0x1205c1c440230d04 0x21205c1c440230d0 0x080fc38000071c00 0xd080fc38000071c0

def z31 : W := mkw 0x81a0142816c08051 0x081a0142816c0805 0x20c01c301f80007a 0x020c01c301f80007

def z32 : W := mkw 0x3eee9afed8000000 0x03eee9afed800000 0xe0c01c7ffc000002 0x0e0c01c7ffc00000

def z33 : W := mkw 0xc5fb7f0027f7fdb2 0x1c5fb7f0027f7fdb 0x1fffff8003ffffff 0xf1fffff8003fffff

def z34 : W := mkw 0x8100040127ddf7f3 0x88100040127ddf7f 0x1d00000003fffff8 0x01d00000003fffff

def z35 : W := mkw 0x1215a1c6c0000000 0x01215a1c6c000000 0xc23fe3cfe0000005 0xfc23fe3cfe000000

def z36 : W := mkw 0x8100040126d8e2d1 0x88100040126d8e2d 0x1500000003f8e3f8 0x01500000003f8e3f

def z37 : W := mkw 0x2800003818000000 0x0280000381800000 0x200000301c000000 0x0200000301c00000

def z38 : W := mkw 0xc5fb7f2a93f6d800 0x1c5fb7f2a93f6d80 0xfffffffffffffc07 0xffffffffffffffc0

def z39 : W := mkw 0xc5fb7f2903feda40 0x1c5fb7f2903feda4 0x9fffffff03ffffff 0xf9fffffff03fffff

def z40 : W := mkw 0x00102403a498e290 0x800102403a498e29 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z41 : W := mkw 0x0aee8afc48000000 0x00aee8afc4800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z42 : W := mkw 0x00480e0001849000 0x000480e000184900 0x1fcc3f800387fc06 0xb1fcc3f800387fc0

def z43 : W := mkw 0x444b4b0001261800 0x1444b4b000126180 0x080fc38000071c00 0xd080fc38000071c0

def z44 : W := mkw 0x81b0340002d0c000 0x081b0340002d0c00 0x17f03c0003f8e007 0x217f03c0003f8e00

def z45 : W := mkw 0x000400c060012580 0x0000400c06001258 0x40000040e0000380 0x040000040e000038

def z46 : W := mkw 0x124dcbd449271d26 0x2124dcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z47 : W := mkw 0x81b0342bb6d8e2d1 0x881b0342bb6d8e2d 0x9530000f03f8e3f9 0x09530000f03f8e3f

def z48 : W := mkw 0x000004002480b492 0x0000004002480b49 0x040000000000fc00 0x0040000000000fc0

def z49 : W := mkw 0x000004002480a090 0x0000004002480a09 0x77c03c70ff80e3fe 0x277c03c70ff80e3f

def z50 : W := mkw 0x120480c7e0092784 0xa120480c7e009278 0xc000004fe0000380 0x0c000004fe000038

def z51 : W := mkw 0x3eb3b12e90000000 0x03eb3b12e9000000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z52 : W := mkw 0x2cea1a3818000000 0x02cea1a381800000 0x20c01c301c000002 0x020c01c301c00000

def z53 : W := mkw 0x4304c045036f0360 0x64304c045036f036 0x9b3fc04f03ff03fd 0xc9b3fc04f03ff03f

def z54 : W := mkw 0x10116183e03b6f84 0xa10116183e03b6f8 0x5d002380e07fff80 0x35d002380e07fff8

def z55 : W := mkw 0x805c3ed2fd95f5b3 0x8805c3ed2fd95f5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z56 : W := mkw 0x4beecefd6fefb7f2 0x64beecefd6fefb7f 0xffffffffffffffff 0xffffffffffffffff

def z57 : W := mkw 0x0000040000808000 0x0000004000080800 0x17c03c000380e006 0x217c03c000380e00

def z58 : W := mkw 0x4beec0fd6f6f27f2 0x64beec0fd6f6f27f 0xfbffc07fffff03ff 0xcfbffc07fffff03f

def z59 : W := mkw 0x2cfa3a3a98000000 0x02cfa3a3a9800000 0xe2f03c7ffc000007 0x2e2f03c7ffc00000

def z60 : W := mkw 0x004c0e5001859120 0x0004c0e500185912 0x1fcc3ff00387fffe 0xb1fcc3ff00387fff

def z61 : W := mkw 0x0000002814000051 0x0000000281400005 0x200000301c000078 0x0200000301c00007

def z62 : W := mkw 0x81b0342a92d0c000 0x081b0342a92d0c00 0xf7f03c7ffff8e007 0x2f7f03c7ffff8e00

def z63 : W := mkw 0x000000806c002492 0x0000000806c00249 0x60000000fc000000 0x060000000fc00000

def z64 : W := mkw 0xc5b3752bb6faead1 0x9c5b3752bb6faead 0xf7f3fc7ffff8e3ff 0x6f7f3fc7ffff8e3f

def z65 : W := mkw 0xd7ffffc7e3ffff84 0xbd7ffffc7e3ffff8 0xdfffffcfe3ffff87 0xfdfffffcfe3ffff8

def z66 : W := mkw 0x0a04805400010120 0x60a0480540001012 0x0000000000000000 0x0000000000000000

def z67 : W := mkw 0x49ee0ef86fc5b5f2 0x449ee0ef86fc5b5f 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z68 : W := mkw 0x00480e100d849032 0x000480e100d84903 0x3fcc3fb01f87fc7e 0xb3fcc3fb01f87fc7

def z69 : W := mkw 0x00000e806d85b5b2 0x000000e806d85b5b 0x7d003f80ff87fff8 0x37d003f80ff87fff

def z70 : W := mkw 0x004c0ad049050120 0x0004c0ad04905012 0x7bcc3ff0ff8703fe 0xb7bcc3ff0ff8703f

def z71 : W := mkw 0x345d3fd2fd85b5b2 0x0345d3fd2fd85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z72 : W := mkw 0x00b0302bb40822d1 0x800b0302bb40822d 0xe2f03c7ffc0003ff 0x2e2f03c7ffc0003f

def z73 : W := mkw 0x84113f000090d800 0x184113f000090d80 0x04003f800000fc00 0x304003f800000fc0

def z74 : W := mkw 0xd7ffffeff7ffffd5 0xbd7ffffeff7ffffd 0xffffffffffffffff 0xffffffffffffffff

def z75 : W := mkw 0x34113b82d8000000 0x034113b82d800000 0x60003f80fc000000 0x360003f80fc00000

def z76 : W := mkw 0x4ba2c02d036f0360 0x64ba2c02d036f036 0x9933c00f03ff03f9 0x49933c00f03ff03f

def z77 : W := mkw 0x004c0ad048000000 0x0004c0ad04800000 0x62cc3ff0fc000006 0xb62cc3ff0fc00000

def z78 : W := mkw 0x93b5f1eff27b6fc5 0xa93b5f1eff27b6fc 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z79 : W := mkw 0x00b0302a90000000 0x000b0302a9000000 0xe2f03c7ffc000007 0x2e2f03c7ffc00000

def z80 : W := mkw 0x0aee807c00000000 0x00aee807c0000000 0x82ffc07f00000007 0xc82ffc07f0000000

def z81 : W := mkw 0x85b13f0002d0d800 0x185b13f0002d0d80 0x17f03f8003f8fc07 0x317f03f8003f8fc0

def z82 : W := mkw 0x81f83e2bb7dcf2d1 0x881f83e2bb7dcf2d 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z83 : W := mkw 0x04fb7b0000324800 0x004fb7b000032480 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z84 : W := mkw 0x00116103a03a6a80 0x800116103a03a6a8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z85 : W := mkw 0x5bffe1ffe37f6fe4 0xe5bffe1ffe37f6fe 0xdfffe3ffe3ffffff 0xfdfffe3ffe3fffff

def z86 : W := mkw 0xf5fb7f82dbf6d800 0x1f5fb7f82dbf6d80 0x7fffff80fffffc07 0xf7fffff80fffffc0

def z87 : W := mkw 0x00480e100d849032 0x000480e100d84903 0x20c01c301f80007a 0x020c01c301f80007

def z88 : W := mkw 0x1211e107803a4a04 0xa1211e107803a4a0 0x8033c00f00780001 0x48033c00f0078000

def z89 : W := mkw 0x00102002a0106080 0x800102002a010608 0x44002000e000e000 0x244002000e000e00

def z90 : W := mkw 0x8bfeb47fb6d8e2d1 0x88bfeb47fb6d8e2d 0xf7fffc7ffff8e3ff 0xef7fffc7ffff8e3f

def z91 : W := mkw 0xc100440127fefad1 0x9c100440127fefad 0x1d00000003fffff8 0x01d00000003fffff

def z92 : W := mkw 0x3effbffefc80a090 0x03effbffefc80a09 0xf7ffffffff80e3ff 0xff7ffffffff80e3f

def z93 : W := mkw 0xcfffff5403f7d920 0x7cfffff5403f7d92 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z94 : W := mkw 0xc5b3710002724800 0x1c5b371000272480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z95 : W := mkw 0x4beecafd4b6f0360 0x64beecafd4b6f036 0xfbffffffffff03ff 0xffbffffffffff03f

def z96 : W := mkw 0x7e4fcbd449270120 0x67e4fcbd44927012 0x080fc38000070000 0xd080fc3800007000

def z97 : W := mkw 0x3e4f8bd448000000 0x03e4f8bd44800000 0x000fc38000000000 0xd000fc3800000000

def z98 : W := mkw 0xcbfef47fb7ffe3f1 0xecbfef47fb7ffe3f 0xfffffc7fffffe3ff 0xefffffc7fffffe3f

def z99 : W := mkw 0x0afeb07e90000000 0x00afeb07e9000000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z100 : W := mkw 0x41ea400003660000 0x041ea40000366000 0x1bffc00003ff0007 0xc1bffc00003ff000

def z101 : W := mkw 0xcfffff7d03ffdb60 0x7cfffff7d03ffdb6 0x9fffffff03ffffff 0xf9fffffff03fffff

def z102 : W := mkw 0x3eb3bbaed8000000 0x03eb3bbaed800000 0xe033ff8ffc000001 0x7e033ff8ffc00000

def z103 : W := mkw 0x81b0302b92584241 0x881b0302b9258424 0x8030000f00780001 0x08030000f0078000

def z104 : W := mkw 0xc5b3710002724800 0x1c5b371000272480 0x0033c00000780001 0x40033c0000078000

def z105 : W := mkw 0x3eb3f12f903a4a04 0xa3eb3f12f903a4a0 0x8033c00f00780001 0x48033c00f0078000

def z106 : W := mkw 0x000004002585b5b2 0x0000004002585b5b 0x1d0000000387fff8 0x01d0000000387fff

def z107 : W := mkw 0x2cfb3b3818000000 0x02cfb3b381800000 0x22ffffb01c000007 0xf22ffffb01c00000

def z108 : W := mkw 0x00480a0001041000 0x000480a000104100 0x080c038000071c00 0x9080c038000071c0

def z109 : W := mkw 0x004c0ed04d849032 0x0004c0ed04d84903 0x62cc3ff0ff80007e 0xb62cc3ff0ff80007

def z110 : W := mkw 0x83b4f46fb6fbe3d1 0xa83b4f46fb6fbe3d 0xfffffc7fffffe3ff 0xefffffc7fffffe3f

def z111 : W := mkw 0xbfffbffffed8e2d1 0x8bfffbffffed8e2d 0xf7fffffffff8e3ff 0xff7fffffffff8e3f

def z112 : W := mkw 0x00004001203b6f84 0xa00004001203b6f8 0x1d000000007fff80 0x01d000000007fff8

def z113 : W := mkw 0x93b4b4eff6d9e7d5 0xa93b4b4eff6d9e7d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z114 : W := mkw 0x7ffffbffdb6f0360 0x67ffffbffdb6f036 0xfbffffffffff03ff 0xffbffffffffff03f

def z115 : W := mkw 0x0ba4807d02490360 0x60ba4807d0249036 0x93f0007f03f803ff 0x093f0007f03f803f

def z116 : W := mkw 0x84593f000194d800 0x184593f000194d80 0x1fcc3f800387fc06 0xb1fcc3f800387fc0

def z117 : W := mkw 0x81a0140002c08000 0x081a0140002c0800 0x00c01c0003800002 0x000c01c000380000

def z118 : W := mkw 0x4bee807d034d0360 0x64bee807d034d036 0x80c0007f038003fa 0x080c0007f038003f

def z119 : W := mkw 0x004c005001050120 0x0004c00500105012 0x1bcc0070038703fe 0x81bcc0070038703f

def z120 : W := mkw 0x41ea4e0003e69000 0x041ea4e0003e6900 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z121 : W := mkw 0x00a0002800000000 0x000a000280000000 0x82f0007f00000007 0x082f0007f0000000

def z122 : W := mkw 0xc5ff7fd04bf7dd22 0x1c5ff7fd04bf7dd2 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z123 : W := mkw 0xc1b0742bb7ffe3f1 0xec1b0742bb7ffe3f 0xfff03c7fffffe3ff 0x2fff03c7fffffe3f

def z124 : W := mkw 0x0a0480fd6c0927f2 0x60a0480fd6c0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z125 : W := mkw 0x81a0142bb6c8a2d1 0x881a0142bb6c8a2d 0xe0c01c7fff8003fa 0x0e0c01c7fff8003f

def z126 : W := mkw 0x4beecafd4b6f1762 0x64beecafd4b6f176 0x9bffc3ff03ff1fff 0xd9bffc3ff03ff1ff

def z127 : W := mkw 0x0a04807fb40923f1 0xe0a04807fb40923f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z128 : W := mkw 0x0000002bb40822d1 0x80000002bb40822d 0xe000007ffc0003f8 0x0e000007ffc0003f

def z129 : W := mkw 0x1211e187e03a6e84 0xa1211e187e03a6e8 0xc433e38fe078fc01 0x7c433e38fe078fc0

def z130 : W := mkw 0xfffffbfeda724800 0x1fffffbfeda72480 0xe2fffffffc780007 0xfe2fffffffc78000

def z131 : W := mkw 0xc5ea1e2817c49051 0x1c5ea1e2817c4905 0x20c01c301f80007a 0x020c01c301f80007

def z132 : W := mkw 0x000400c060012580 0x0000400c06001258 0x5f0c23c0e007ff84 0xb5f0c23c0e007ff8

def z133 : W := mkw 0x10112f82ec90fc96 0x810112f82ec90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z134 : W := mkw 0x0aee807c01050120 0x00aee807c0105012 0x9bffc07f038703ff 0xc9bffc07f038703f

def z135 : W := mkw 0x04b3310000000000 0x004b331000000000 0x0033c00000000001 0x40033c0000000000

def z136 : W := mkw 0x004c0ad049051522 0x0004c0ad04905152 0x080c038000071c00 0x9080c038000071c0

def z137 : W := mkw 0xbffffffffefbefd5 0xabffffffffefbefd 0xffffffffffffffff 0xffffffffffffffff

def z138 : W := mkw 0xb4113f82d890d800 0x1b4113f82d890d80 0x64003f80fc00fc00 0x364003f80fc00fc0

def z139 : W := mkw 0x34fb3b82d8000000 0x034fb3b82d800000 0x62ffff80fc000007 0xf62ffff80fc00000

def z140 : W := mkw 0x1211e107a03a6a84 0xa1211e107a03a6a8 0xd733e04fe078e385 0x6d733e04fe078e38

def z141 : W := mkw 0xc14c4ed06ff7fdb2 0x1c14c4ed06ff7fdb 0x7fcc3ff0fffffffe 0xb7fcc3ff0fffffff

def z142 : W := mkw 0x4a4ec05401270120 0x64a4ec0540127012 0x080fc00000070000 0xc080fc0000007000

def z143 : W := mkw 0x004c04502585a1b0 0x0004c04502585a1b 0x7fcc3c70ff87e3fe 0xa7fcc3c70ff87e3f

def z144 : W := mkw 0x7ffffbfedb660000 0x07ffffbfedb66000 0xfbffffffffff0007 0xffbffffffffff000

def z145 : W := mkw 0x1211e107a03b6f84 0xa1211e107a03b6f8 0x9d33c00f007fff81 0x49d33c00f007fff8

def z146 : W := mkw 0x3effbbfed9051522 0x03effbbfed905152 0xeafffffffc071c07 0xfeafffffffc071c0

def z147 : W := mkw 0x000400d06c0125b2 0x0000400d06c0125b 0x60000070fc0003f8 0x060000070fc0003f

def z148 : W := mkw 0x81b1752bb6faead1 0x881b1752bb6faead 0xffffffffffffffff 0xffffffffffffffff

def z149 : W := mkw 0x1201c10400220804 0x21201c1040022080 0x0003c00000000000 0x40003c0000000000

def z150 : W := mkw 0x34113b82f8106c84 0x834113b82f8106c8 0x64003f80fc00fc00 0x364003f80fc00fc0

def z151 : W := mkw 0x81ec1ef87fc5b5f3 0x081ec1ef87fc5b5f 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z152 : W := mkw 0xbfb3b12f92584241 0x8bfb3b12f9258424 0x8033c00f00780001 0x48033c00f0078000

def z153 : W := mkw 0xc100440127ffe3f1 0xec100440127ffe3f 0x1d00000003ffe3f8 0x01d00000003ffe3f

def z154 : W := mkw 0x93fdfffffffffff7 0xa93fdfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z155 : W := mkw 0xfffffffedbf6d800 0x1fffffffedbf6d80 0xfffffffffffffc07 0xffffffffffffffc0

def z156 : W := mkw 0x000404d06d85b5b2 0x0000404d06d85b5b 0x7d000070ff87fff8 0x07d000070ff87fff

def z157 : W := mkw 0x8bb4b47fb6d9e3f1 0xe8bb4b47fb6d9e3f 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z158 : W := mkw 0x1215e1eff43b6fd5 0xa1215e1eff43b6fd 0xff3fe3fffc7ffffd 0xfff3fe3fffc7ffff

def z159 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z160 : W := mkw 0x004c0ad049051522 0x0004c0ad04905152 0x6acc3ff0fc071c06 0xb6acc3ff0fc071c0

def z161 : W := mkw 0x3fffbbffda480240 0x03fffbbffda48024 0xf3fffffffff803ff 0xff3fffffffff803f

def z162 : W := mkw 0x3a0480d448000000 0x03a0480d44800000 0x0000000000000000 0x0000000000000000

def z163 : W := mkw 0x004c0ad06c0125b2 0x0004c0ad06c0125b 0x62cc3ff0fc0003fe 0xb62cc3ff0fc0003f

def z164 : W := mkw 0x4e4fcb5401271920 0x74e4fcb540127192 0x080fc38000071c00 0xd080fc38000071c0

def z165 : W := mkw 0x345d3bd2d8000000 0x0345d3bd2d800000 0x62cc3ff0fc000006 0xb62cc3ff0fc00000

def z166 : W := mkw 0x3e4f8bd448000000 0x03e4f8bd44800000 0x62cffff0fc000006 0xf62cffff0fc00000

def z167 : W := mkw 0xbfffbffedec08051 0x0bfffbffedec0805 0xe2ffffffff80007f 0xfe2ffffffff80007

def z168 : W := mkw 0x004c0ed06c80a090 0x0004c0ed06c80a09 0x77cc3ff0ff80e3fe 0xb77cc3ff0ff80e3f

def z169 : W := mkw 0x4beec47d27efb7f2 0x64beec47d27efb7f 0x9fffc07f03ffffff 0xc9fffc07f03fffff

def z170 : W := mkw 0x101521c2e0116d84 0x8101521c2e0116d8 0x5f0c23c0e007ff84 0xb5f0c23c0e007ff8

def z171 : W := mkw 0x81b0342b92d8c241 0x881b0342b92d8c24 0x97f03c0f03f8e007 0x297f03c0f03f8e00

def z172 : W := mkw 0x0000000120092784 0xa000000012009278 0x0000000000000380 0x0000000000000038

def z173 : W := mkw 0x3eef9bfc58000000 0x03eef9bfc5800000 0x20cfdfb01c000002 0xd20cfdfb01c00000

def z174 : W := mkw 0x124c8ed7ed8db7b6 0xa124c8ed7ed8db7b 0xffcc3fffff87fffe 0xbffcc3fffff87fff

def z175 : W := mkw 0x0a4c8efd6d8db7f2 0x60a4c8efd6d8db7f 0xffcc3fffff87fffe 0xbffcc3fffff87fff

def z176 : W := mkw 0x7efffbfed9270120 0x67efffbfed927012 0xeafffffffc070007 0xfeafffffffc07000

def z177 : W := mkw 0x0a04807d00090360 0x60a04807d0009036 0x8000007f000003f8 0x08000007f000003f

def z178 : W := mkw 0xc5ea5e0003e69000 0x1c5ea5e0003e6900 0x1bffdc0003ff0007 0xc1bffdc0003ff000

def z179 : W := mkw 0x3effbbfff8092784 0xa3effbbfff809278 0xe2fffffffc000387 0xfe2fffffffc00038

def z180 : W := mkw 0x84117f0000b2d800 0x184117f0000b2d80 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z181 : W := mkw 0x4000400001270120 0x6400040000127012 0x0800000000070000 0x0080000000007000

def z182 : W := mkw 0xc5ff7ffbfffffff3 0x9c5ff7ffbfffffff 0xffffffffffffffff 0xffffffffffffffff

def z183 : W := mkw 0xc100440027f7fdb2 0x1c100440027f7fdb 0x1d00000003fffff8 0x01d00000003fffff

def z184 : W := mkw 0x1204c0c7e03b6f84 0xa1204c0c7e03b6f8 0xdd00004fe07fff80 0x0dd00004fe07fff8

def z185 : W := mkw 0x0000040001849000 0x0000004000184900 0x1d0000000387fc00 0x01d0000000387fc0

def z186 : W := mkw 0x8010300290104001 0x8801030029010400 0x0000000000000000 0x0000000000000000

def z187 : W := mkw 0x4ba2c02d026a0240 0x64ba2c02d026a024 0x8033c00f00780001 0x48033c00f0078000

def z188 : W := mkw 0x005d6fd06db7fdb2 0x0005d6fd06db7fdb 0x7ffffff0ffffffff 0xf7ffffff0fffffff

def z189 : W := mkw 0x0000000000000000 0x0000000000000000 0x13c00070038003fe 0x013c00070038003f

def z190 : W := mkw 0xcfeede7d03ef9360 0x7cfeede7d03ef936 0x9bffdc7f03ff03ff 0xc9bffdc7f03ff03f

def z191 : W := mkw 0xcffff17d037f4b60 0x7cffff17d037f4b6 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z192 : W := mkw 0x45fb7b0003660000 0x045fb7b000366000 0x1bffff8003ff0007 0xf1bffff8003ff000

def z193 : W := mkw 0x3efbbb2e90000000 0x03efbbb2e9000000 0x82ffff8f00000007 0xf82ffff8f0000000

def z194 : W := mkw 0x1affe1ffe03b6f84 0xa1affe1ffe03b6f8 0xdfffe3ffe07fff87 0xfdfffe3ffe07fff8

def z195 : W := mkw 0x1215e1c6c0324800 0x01215e1c6c032480 0xdf3fe3cfe07ffc05 0xfdf3fe3cfe07ffc0

def z196 : W := mkw 0x81fc3efbffddf7f3 0x881fc3efbffddf7f 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z197 : W := mkw 0x484a001001040020 0x4484a00100104002 0x0000000000000000 0x0000000000000000

def z198 : W := mkw 0x00102003a0186280 0x800102003a018628 0xd730204fe078e385 0x2d730204fe078e38

def z199 : W := mkw 0x93b5f5eff6fbefd5 0xa93b5f5eff6fbefd 0xffffffffffffffff 0xffffffffffffffff

def z200 : W := mkw 0xedea1e381bc49000 0x1edea1e381bc4900 0x20c01c301f800002 0x020c01c301f80000

def z201 : W := mkw 0x00480a1008000000 0x000480a100800000 0x20c01c301c000002 0x020c01c301c00000

def z202 : W := mkw 0x1001018040000c04 0x01001018040000c0 0x0000038000001c00 0x10000038000001c0

def z203 : W := mkw 0x7fffbbfedb440060 0x47fffbbfedb44006 0xe2ffffffff80007f 0xfe2ffffffff80007

def z204 : W := mkw 0x845d3fd06d95fdb2 0x1845d3fd06d95fdb 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z205 : W := mkw 0x004c0ad068012580 0x0004c0ad06801258 0x7fcc3ff0fc07ff86 0xb7fcc3ff0fc07ff8

def z206 : W := mkw 0x1200800780080204 0xa120080078008020 0x8000000f00000000 0x08000000f0000000

def z207 : W := mkw 0x0010202bb41862d1 0x80010202bb41862d 0xf730207ffc78e3fd 0x2f730207ffc78e3f

def z208 : W := mkw 0x044b0b0000000000 0x0044b0b000000000 0x000fc38000000000 0xd000fc3800000000

def z209 : W := mkw 0xffb3f12e92724800 0x1ffb3f12e9272480 0x8033c00f00780001 0x48033c00f0078000

def z210 : W := mkw 0x1211e107803a4a04 0xa1211e107803a4a0 0x9f3fe38f007ffc05 0xf9f3fe38f007ffc0

def z211 : W := mkw 0x00000003a0082280 0x800000003a008228 0xc000004fe0000380 0x0c000004fe000038

def z212 : W := mkw 0x4b4ec055036f0360 0x64b4ec055036f036 0x190fc00003ff03f8 0xc190fc00003ff03f

def z213 : W := mkw 0x4a4eced46da7b5b2 0x64a4eced46da7b5b 0x7fcffff0ff87fffe 0xf7fcffff0ff87fff

def z214 : W := mkw 0x4ba2c02d026a0240 0x64ba2c02d026a024 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z215 : W := mkw 0x41fb610003764800 0x041fb61000376480 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z216 : W := mkw 0x8100042bb6d8e2d1 0x88100042bb6d8e2d 0xf500007ffff8e3f8 0x0f500007ffff8e3f

def z217 : W := mkw 0x125defc7e1bfff84 0xa125defc7e1bfff8 0xdfffffcfe3ffff87 0xfdfffffcfe3ffff8

def z218 : W := mkw 0x1affa1fec0000000 0x01affa1fec000000 0xc2ffe3ffe0000007 0xfc2ffe3ffe000000

def z219 : W := mkw 0x4fefcb7d036f1b60 0x74fefcb7d036f1b6 0x9bffc3ff03ff1fff 0xd9bffc3ff03ff1ff

def z220 : W := mkw 0x3efffffffdbfffb6 0xa3efffffffdbfffb 0xffffffffffffffff 0xffffffffffffffff

def z221 : W := mkw 0xc5fb7f2817f6d851 0x1c5fb7f2817f6d85 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z222 : W := mkw 0xc5fb7b0003765800 0x1c5fb7b000376580 0x083fc380007f1c01 0xd083fc380007f1c0

def z223 : W := mkw 0xadfa3e3bbed8e2d1 0x8adfa3e3bbed8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z224 : W := mkw 0x01ec0ef96fcdb7f2 0x001ec0ef96fcdb7f 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z225 : W := mkw 0x9215f5c7f4bbef95 0xa9215f5c7f4bbef9 0xff3fffcffc7fff85 0xfff3fffcffc7fff8

def z226 : W := mkw 0x0000440125bfffb6 0xa0000440125bfffb 0x1d00000003fffff8 0x01d00000003fffff

def z227 : W := mkw 0x84113f02b490f891 0x984113f02b490f89 0x64003f80fc00fc00 0x364003f80fc00fc0

def z228 : W := mkw 0x0010200000104000 0x0001020000010400 0x173020000078e005 0x2173020000078e00

def z229 : W := mkw 0x3a0480fed8000000 0x03a0480fed800000 0xe000007ffc000000 0x0e000007ffc00000

def z230 : W := mkw 0xc5b3750003f6d800 0x1c5b3750003f6d80 0x1d33c00003fffc01 0x41d33c00003fffc0

def z231 : W := mkw 0x004c0ed06c80b492 0x0004c0ed06c80b49 0x66cc3ff0fc00fc06 0xb66cc3ff0fc00fc0

def z232 : W := mkw 0x1215a1c7e0186280 0x81215a1c7e018628 0xd73fe3cfe078e385 0xfd73fe3cfe078e38

def z233 : W := mkw 0x4000400001261800 0x1400040000126180 0x0800000000071c00 0x00800000000071c0

def z234 : W := mkw 0x4100440127efb7f2 0x64100440127efb7f 0x1d00000003fffff8 0x01d00000003fffff

def z235 : W := mkw 0x004c0ed04d859532 0x0004c0ed04d85953 0x28cc1fb01f871c7a 0x928cc1fb01f871c7

def z236 : W := mkw 0x90113582f490ec95 0x890113582f490ec9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z237 : W := mkw 0x120480c440010504 0x2120480c44001050 0x0000000000000000 0x0000000000000000

def z238 : W := mkw 0x5bffefffeffffff6 0xe5bffefffeffffff 0xffffffffffffffff 0xffffffffffffffff

def z239 : W := mkw 0x81f83e3bbfdcf2f3 0x881f83e3bbfdcf2f 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z240 : W := mkw 0x105d2fd2ed95fdb6 0x8105d2fd2ed95fdb 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z241 : W := mkw 0x1215e1c7c02b0300 0x21215e1c7c02b030 0xdb3fe3cfe07f0385 0xfdb3fe3cfe07f038

def z242 : W := mkw 0xc54b4f0003f6d800 0x1c54b4f0003f6d80 0x1d0fc38003fffc00 0xd1d0fc38003fffc0

def z243 : W := mkw 0x1215e1c440334d04 0x21215e1c440334d0 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z244 : W := mkw 0x3efffbffd83a4a04 0xa3efffbffd83a4a0 0xe2fffffffc780007 0xfe2fffffffc78000

def z245 : W := mkw 0x7fffffffffefb7f2 0x67fffffffffefb7f 0xffffffffffffffff 0xffffffffffffffff

def z246 : W := mkw 0x81b0302b92584241 0x881b0302b9258424 0x93f0007f03f803ff 0x093f0007f03f803f

def z247 : W := mkw 0x01b0302b92480240 0x001b0302b9248024 0xf3f03c7ffff803ff 0x2f3f03c7ffff803f

def z248 : W := mkw 0xcfb3f12d027a4a40 0x7cfb3f12d027a4a4 0x8033c00f00780001 0x48033c00f0078000

def z249 : W := mkw 0x0000000000000000 0x0000000000000000 0x1f0c23800007fc04 0xb1f0c23800007fc0

def z250 : W := mkw 0x120581c440000000 0x0120581c44000000 0x000fc38000000000 0xd000fc3800000000

def z251 : W := mkw 0x0000400000220000 0x0000040000022000 0x1b3fc000007f0005 0xc1b3fc000007f000

def z252 : W := mkw 0x80103402b490e091 0x880103402b490e09 0x77c03c70ff80e3fe 0x277c03c70ff80e3f

def z253 : W := mkw 0x81b0342816d0c051 0x081b0342816d0c05 0x37f03c301ff8e07f 0x237f03c301ff8e07

def z254 : W := mkw 0xc5ea1e0003c49000 0x1c5ea1e0003c4900 0x00c01c0003800002 0x000c01c000380000

def z255 : W := mkw 0x0a4e805400000000 0x00a4e80540000000 0x000fc00000000000 0xc000fc0000000000

def z256 : W := mkw 0x4b04c07d036f0360 0x64b04c07d036f036 0x9900007f03ff03f8 0x09900007f03ff03f

def z257 : W := mkw 0x3eb3b12e90000000 0x03eb3b12e9000000 0x8033c00f00000001 0x48033c00f0000000

def z258 : W := mkw 0xc5b37f0002f2d800 0x1c5b37f0002f2d80 0x0433ff800078fc01 0x70433ff800078fc0

def z259 : W := mkw 0x564fcbc441271d04 0x3564fcbc441271d0 0x080fc38000071c00 0xd080fc38000071c0

def z260 : W := mkw 0x125debd7e83b6f84 0xa125debd7e83b6f8 0xfffffffffc7fff87 0xffffffffffc7fff8

def z261 : W := mkw 0x00b0302a90000000 0x000b0302a9000000 0x8030000f00000001 0x08030000f0000000

def z262 : W := mkw 0xc5b3750002f2c800 0x1c5b3750002f2c80 0x17f3fc0003f8e007 0x617f3fc0003f8e00

def z263 : W := mkw 0x444f4fd06da7bdb2 0x1444f4fd06da7bdb 0x7fcffff0ff87fffe 0xf7fcffff0ff87fff

def z264 : W := mkw 0x4bffe17d037f4b60 0x64bffe17d037f4b6 0x9fffe3ff03ffffff 0xf9fffe3ff03fffff

def z265 : W := mkw 0x43eec045036f0300 0x243eec045036f030 0x9bffc04f03ff0387 0xc9bffc04f03ff038

def z266 : W := mkw 0xc1fa742bb7fee2d1 0x8c1fa742bb7fee2d 0xfffffc7fffffe3ff 0xefffffc7fffffe3f

def z267 : W := mkw 0x004c005000000000 0x0004c00500000000 0x02cc007000000006 0x802cc00700000000

def z268 : W := mkw 0xc5fb3f0003d4d800 0x1c5fb3f0003d4d80 0x04c03f800380fc02 0x304c03f800380fc0

def z269 : W := mkw 0x10000082e0002484 0x810000082e000248 0x40000000e0000000 0x040000000e000000

def z270 : W := mkw 0x1205c1c7e02b2f84 0xa1205c1c7e02b2f8 0xc80fc3cfe0071f80 0xdc80fc3cfe0071f8

def z271 : W := mkw 0x120480c6c0000000 0x0120480c6c000000 0xc000004fe0000000 0x0c000004fe000000

def z272 : W := mkw 0xffffffd44bf6d800 0x1ffffffd44bf6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z273 : W := mkw 0x3a15e1fff83b6f84 0xa3a15e1fff83b6f8 0xff3fe3fffc7fff85 0xfff3fe3fffc7fff8

def z274 : W := mkw 0xcbb2f02f927a4241 0xecbb2f02f927a424 0x8033c00f00780001 0x48033c00f0078000

def z275 : W := mkw 0xc5fb7f806ff6fc92 0x1c5fb7f806ff6fc9 0x7fffff80fffffc07 0xf7fffff80fffffc0

def z276 : W := mkw 0x81f83e0003d4d000 0x081f83e0003d4d00 0x1ffc3f8003fffc07 0xb1ffc3f8003fffc0

def z277 : W := mkw 0xb5b13fabfed8e2d1 0x8b5b13fabfed8e2d 0xf7f03ffffff8e3ff 0x3f7f03ffffff8e3f

def z278 : W := mkw 0x00480e002584b090 0x000480e002584b09 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z279 : W := mkw 0x3615bbc6d8000000 0x03615bbc6d800000 0xe23fffcffc000005 0xfe23fffcffc00000

def z280 : W := mkw 0x004c0ad06d0535b2 0x0004c0ad06d0535b 0x680c03f0fc071ff8 0x9680c03f0fc071ff

def z281 : W := mkw 0x41ea4029036e0240 0x041ea4029036e024 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z282 : W := mkw 0x000400c040000000 0x0000400c04000000 0x420c23c0e0000004 0xb420c23c0e000000

def z283 : W := mkw 0x444b4f0001a69800 0x1444b4f0001a6980 0x1fcfff800387fc06 0xf1fcfff800387fc0

def z284 : W := mkw 0x3effbbfff8186280 0x83effbbfff818628 0xf7fffffffc78e387 0xff7fffffffc78e38

def z285 : W := mkw 0x125dabd6c8000000 0x0125dabd6c800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z286 : W := mkw 0x000004002480a090 0x0000004002480a09 0x64003c00fc00e000 0x264003c00fc00e00

def z287 : W := mkw 0x0effbb7c00000000 0x00effbb7c0000000 0x82ffffff00000007 0xf82ffffff0000000

def z288 : W := mkw 0x9615ffc7e0bbff84 0xb9615ffc7e0bbff8 0xdf3fffcfe07fff85 0xfdf3fffcfe07fff8

def z289 : W := mkw 0x4beece7d0fef9372 0x64beece7d0fef937 0xbbffdc7f1fff03ff 0xcbbffdc7f1fff03f

def z290 : W := mkw 0xc45b7f0001b6d800 0x1c45b7f0001b6d80 0x0c0fff800007fc00 0xf0c0fff800007fc0

def z291 : W := mkw 0x49ea0e380fc49072 0x449ea0e380fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z292 : W := mkw 0x0bee807d02480240 0x00bee807d0248024 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z293 : W := mkw 0x7ffffbffda6a0240 0x67ffffbffda6a024 0xe2fffffffc780007 0xfe2fffffffc78000

def z294 : W := mkw 0x124dcfd46da7bdb6 0x2124dcfd46da7bdb 0x7fcffff0ff87fffe 0xf7fcffff0ff87fff

def z295 : W := mkw 0x3a15a1fed8000000 0x03a15a1fed800000 0xe23fe3fffc000005 0xfe23fe3fffc00000

def z296 : W := mkw 0x3a0480ffd8090360 0x63a0480ffd809036 0xe000007ffc0003f8 0x0e000007ffc0003f

def z297 : W := mkw 0x801034000090c000 0x0801034000090c00 0x04003c000000e000 0x204003c000000e00

def z298 : W := mkw 0x3ab4b0fed8000000 0x03ab4b0fed800000 0xe2f03c7ffc000007 0x2e2f03c7ffc00000

def z299 : W := mkw 0x3efbbb3e98000000 0x03efbbb3e9800000 0xa0f3dc3f1c000003 0x4a0f3dc3f1c00000

def z300 : W := mkw 0x4beec07d237f6fe4 0xe4beec07d237f6fe 0x9fffc07f03ffffff 0xc9fffc07f03fffff

def z301 : W := mkw 0xcbeed47d17ef8371 0x6cbeed47d17ef837 0xbbffdc7f1fff03ff 0xcbbffdc7f1fff03f

def z302 : W := mkw 0x94113f82e090fc84 0x994113f82e090fc8 0x44003f80e000fc00 0x344003f80e000fc0

def z303 : W := mkw 0x81b0302bb25862c1 0x881b0302bb25862c 0xd730204fe078e385 0x2d730204fe078e38

def z304 : W := mkw 0x4a4ecad449271522 0x64a4ecad44927152 0x080fc38000071c00 0xd080fc38000071c0

def z305 : W := mkw 0x04fb3b0000000000 0x004fb3b000000000 0x02ffff8000000007 0xf02ffff800000000

def z306 : W := mkw 0x004c0ed049859522 0x0004c0ed04985952 0x1fcc3f800387fc06 0xb1fcc3f800387fc0

def z307 : W := mkw 0x3effbffefd85b5b2 0x03effbffefd85b5b 0xffffffffff87ffff 0xfffffffffff87fff

def z308 : W := mkw 0x4beec07d026a0240 0x64beec07d026a024 0x82ffc07f00780007 0xc82ffc07f0078000

def z309 : W := mkw 0x4100000003440060 0x4410000000344006 0x0000000003800078 0x0000000000380007

def z310 : W := mkw 0x80103403b498e291 0x880103403b498e29 0xf7303c4ffc78e385 0x2f7303c4ffc78e38

def z311 : W := mkw 0x81b03402b6d0e091 0x881b03402b6d0e09 0x77f03c00fff8e007 0x277f03c00fff8e00

def z312 : W := mkw 0x4beec05403670120 0x64beec0540367012 0x1bffc00003ff0007 0xc1bffc00003ff000

def z313 : W := mkw 0x0011210000104800 0x0001121000010480 0x040023800000fc00 0x3040023800000fc0

def z314 : W := mkw 0x1215e1d7ec3b6fb6 0xa1215e1d7ec3b6fb 0xff3fe3fffc7ffffd 0xfff3fe3fffc7ffff

def z315 : W := mkw 0x0048001001040020 0x0004800100104002 0x00c000300380007a 0x000c000300380007

def z316 : W := mkw 0x001561c060336d80 0x0001561c060336d8 0x5f3fe3c0e07fff85 0xf5f3fe3c0e07fff8

def z317 : W := mkw 0x0011210000000000 0x0001121000000000 0x023fe38000000005 0xf023fe3800000000

def z318 : W := mkw 0xc7ffff4503ffdb00 0x3c7ffff4503ffdb0 0x9fffffcf03ffff87 0xf9fffffcf03ffff8

def z319 : W := mkw 0x4bfee07fa37f63e0 0xe4bfee07fa37f63e 0xdfffe07fe3ffe3ff 0xedfffe07fe3ffe3f

def z320 : W := mkw 0x49a2002802400040 0x449a200280240004 0x0000000000000000 0x0000000000000000

def z321 : W := mkw 0xd5fb7f82e3f6fc84 0x9d5fb7f82e3f6fc8 0x5fffff80e3fffc07 0xf5fffff80e3fffc0

def z322 : W := mkw 0x01a0042926c8a2d0 0x001a0042926c8a2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z323 : W := mkw 0x0a4c807d010d0360 0x60a4c807d010d036 0x9bcc007f038703fe 0x89bcc007f038703f

def z324 : W := mkw 0x004c00d0610525a0 0x0004c00d0610525a 0x5fcc23f0e387fffe 0xb5fcc23f0e387fff

def z325 : W := mkw 0x30000082d8000000 0x030000082d800000 0x60000000fc000000 0x060000000fc00000

def z326 : W := mkw 0x00480a1009041022 0x000480a100904102 0x0000000000000000 0x0000000000000000

def z327 : W := mkw 0x00000e806c80b492 0x000000e806c80b49 0x64003f80fc00fc00 0x364003f80fc00fc0

def z328 : W := mkw 0xfffffffffffefad1 0x9fffffffffffefad 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0x3e15bbfed8000000 0x03e15bbfed800000 0xe0003ffffc000000 0x3e0003ffffc00000

def z330 : W := mkw 0x3aee80fed8000000 0x03aee80fed800000 0xe2ffc07ffc000007 0xce2ffc07ffc00000

def z331 : W := mkw 0x1215efc7ecbbff96 0xa1215efc7ecbbff9 0xff3fffcffc7fff85 0xfff3fffcffc7fff8

def z332 : W := mkw 0x120480c7e0092784 0xa120480c7e009278 0xdf0c23cfe007ff84 0xbdf0c23cfe007ff8

def z333 : W := mkw 0x3effbbffd8090360 0x63effbbffd809036 0xe2fffffffc0003ff 0xfe2fffffffc0003f

def z334 : W := mkw 0xc5ff7fd06ff7fdb2 0x1c5ff7fd06ff7fdb 0x7ffffff0ffffffff 0xf7ffffff0fffffff

def z335 : W := mkw 0x004c0ad0690535a2 0x0004c0ad0690535a 0x5f0c23c0e007ff84 0xb5f0c23c0e007ff8

def z336 : W := mkw 0x93b1f52fb6faead5 0xa93b1f52fb6faead 0xf7f3fc7ffff8e3ff 0x6f7f3fc7ffff8e3f

def z337 : W := mkw 0x93b5b5eff6d8e2d1 0x893b5b5eff6d8e2d 0xf7fffffffff8e3ff 0xff7fffffffff8e3f

def z338 : W := mkw 0xbfffbfffffddf7f3 0x8bfffbfffffddf7f 0xffffffffffffffff 0xffffffffffffffff

def z339 : W := mkw 0x4bee807c03440060 0x44bee807c0344006 0x82ffc07f0380007f 0xc82ffc07f0380007

def z340 : W := mkw 0xcdea1e3803c49060 0x5cdea1e3803c4906 0x00c01c300380007a 0x000c01c300380007

def z341 : W := mkw 0x81a0142936d8e2d1 0x881a0142936d8e2d 0x35c01c301ff8e3fa 0x035c01c301ff8e3f

def z342 : W := mkw 0x000004002585b5b2 0x0000004002585b5b 0x7fc03c70ff87fffe 0x27fc03c70ff87fff

def z343 : W := mkw 0x3effbbfefc0125b2 0x03effbbfefc0125b 0xe2fffffffc0003ff 0xfe2fffffffc0003f

def z344 : W := mkw 0x5a5fe1d7e13f6fa4 0xe5a5fe1d7e13f6fa 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z345 : W := mkw 0x4beec0fd636f27e0 0x64beec0fd636f27e 0xdfffe3ffe3ffffff 0xfdfffe3ffe3fffff

def z346 : W := mkw 0x001420c3e0196780 0x8001420c3e019678 0xdf3c23cfe07fff85 0xbdf3c23cfe07fff8

def z347 : W := mkw 0x3efffbfed8230d04 0x23efffbfed8230d0 0xeafffffffc071c07 0xfeafffffffc071c0

def z348 : W := mkw 0xffffffffffffe3f1 0xeffffffffffffe3f 0xffffffffffffe3ff 0xfffffffffffffe3f

def z349 : W := mkw 0x00596f0001b6d800 0x000596f0001b6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z350 : W := mkw 0x1215a1c6e0012580 0x01215a1c6e001258 0xdf3fe3cfe007ff85 0xfdf3fe3cfe007ff8

def z351 : W := mkw 0x024cced56dafb7b2 0x2024cced56dafb7b 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x0000000100080200 0x0000000010008020 0x9330004f00780385 0x09330004f0078038

def z353 : W := mkw 0x81b0342902d8c240 0x081b0342902d8c24 0x97f03c7f03f8e3ff 0x297f03c7f03f8e3f

def z354 : W := mkw 0xfffbff2e93f6d800 0x1fffbff2e93f6d80 0x9fffff8f03fffc07 0xf9fffff8f03fffc0

def z355 : W := mkw 0x84113f806c90fc92 0x184113f806c90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z356 : W := mkw 0x004c0ed049849000 0x0004c0ed04984900 0x7fcc3ff0ff87fc06 0xb7fcc3ff0ff87fc0

def z357 : W := mkw 0xc5ea5e0003f6d800 0x1c5ea5e0003f6d80 0x1dc01c0003fffc02 0x01dc01c0003fffc0

def z358 : W := mkw 0x7fefcbfd4b6f0360 0x67fefcbfd4b6f036 0x9bffc3ff03ff03ff 0xd9bffc3ff03ff03f

def z359 : W := mkw 0x004c4ed16dbfffb6 0xa004c4ed16dbfffb 0x7fcc3ff0fffffffe 0xb7fcc3ff0fffffff

def z360 : W := mkw 0xedfb7f381bf6d800 0x1edfb7f381bf6d80 0x3fffffb01ffffc07 0xf3fffffb01ffffc0

def z361 : W := mkw 0x5bb3e12f827a4a44 0xe5bb3e12f827a4a4 0x8033c00f00780001 0x48033c00f0078000

def z362 : W := mkw 0x0204c045203b6f84 0xa0204c045203b6f8 0x9f3fc04f007fff85 0xc9f3fc04f007fff8

def z363 : W := mkw 0x00000e806c80b492 0x000000e806c80b49 0x77c03ff0ff80fffe 0x377c03ff0ff80fff

def z364 : W := mkw 0x81fc3ed06fd5f5b2 0x081fc3ed06fd5f5b 0x7ffc3ff0ffffffff 0xb7ffc3ff0fffffff

def z365 : W := mkw 0x3e4f8bfed8000000 0x03e4f8bfed800000 0xe00fc3fffc000000 0xde00fc3fffc00000

def z366 : W := mkw 0xfffffffefff7fdb2 0x1fffffffefff7fdb 0xffffffffffffffff 0xffffffffffffffff

def z367 : W := mkw 0x7fb3f12f926a0240 0x67fb3f12f926a024 0x8033c00f00780001 0x48033c00f0078000

def z368 : W := mkw 0xbeffbffefc90e091 0x8beffbffefc90e09 0xe6fffffffc00e007 0xfe6fffffffc00e00

def z369 : W := mkw 0x3effbffefc80b492 0x03effbffefc80b49 0xe6fffffffc00fc07 0xfe6fffffffc00fc0

def z370 : W := mkw 0xc111650003f6d800 0x1c111650003f6d80 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z371 : W := mkw 0x00040ed06c81b5b2 0x000040ed06c81b5b 0x64003ff0fc00fff8 0x364003ff0fc00fff

def z372 : W := mkw 0x000440c1603b6f84 0xa000440c1603b6f8 0x5f0c23c0e07fff84 0xb5f0c23c0e07fff8

def z373 : W := mkw 0x7ffffbfffb7f6fe4 0xe7ffffbfffb7f6fe 0xffffffffffffffff 0xffffffffffffffff

def z374 : W := mkw 0x3e4fcbd448230d04 0x23e4fcbd448230d0 0x080fc38000071c00 0xd080fc38000071c0

def z375 : W := mkw 0xc5a2100002400000 0x1c5a210000240000 0x0000000000000000 0x0000000000000000

def z376 : W := mkw 0x3effbbfef8012580 0x03effbbfef801258 0xfffffffffc07ff87 0xffffffffffc07ff8

def z377 : W := mkw 0xc5fa3e2bb7dcf2d1 0x9c5fa3e2bb7dcf2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z378 : W := mkw 0x01ec0079034d0360 0x001ec0079034d036 0x9bfc007f03ff03ff 0x89bfc007f03ff03f

def z379 : W := mkw 0x0204804500090300 0x2020480450009030 0x8000004f00000380 0x08000004f0000038

def z380 : W := mkw 0x34113f82fc80b492 0x034113f82fc80b49 0x64003f80fc00fc00 0x364003f80fc00fc0

def z381 : W := mkw 0x00b0342ab480a090 0x000b0342ab480a09 0xf7f03c7fff80e3ff 0x2f7f03c7fff80e3f

def z382 : W := mkw 0x125debd7e93f7fa6 0xa125debd7e93f7fa 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z383 : W := mkw 0x10112183e0186e84 0x810112183e0186e8 0xd73023cfe078ff85 0x3d73023cfe078ff8

def z384 : W := mkw 0x00000002b4002091 0x800000002b400209 0x60000000fc000000 0x060000000fc00000

def z385 : W := mkw 0xcffbff2d03feda40 0x7cffbff2d03feda4 0x9fffff8f03fffc07 0xf9fffff8f03fffc0

def z386 : W := mkw 0x04ff3bd048000000 0x004ff3bd04800000 0x62fffff0fc000007 0xf62fffff0fc00000

def z387 : W := mkw 0x01b0202ba25862c0 0x801b0202ba25862c 0xd7f0207fe3f8e3ff 0x2d7f0207fe3f8e3f

def z388 : W := mkw 0x1a0480ffe00927e4 0xe1a0480ffe00927e 0xc000007fe00003f8 0x0c000007fe00003f

def z389 : W := mkw 0x3a0480fffc0822d1 0x83a0480fffc0822d 0xe000007ffc0003f8 0x0e000007ffc0003f

def z390 : W := mkw 0x0010200280000000 0x0001020028000000 0xc230204fe0000005 0x2c230204fe000000

def z391 : W := mkw 0x4a4ec055012f0320 0x64a4ec055012f032 0x9b3fc04f007f0385 0xc9b3fc04f007f038

def z392 : W := mkw 0x04fb3b2a90000000 0x004fb3b2a9000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z393 : W := mkw 0x0004005000010120 0x0000400500001012 0x00000070000003f8 0x000000070000003f

def z394 : W := mkw 0xc1b0742bb7fefad1 0x9c1b0742bb7fefad 0xfff03c7fffffffff 0x2fff03c7ffffffff

def z395 : W := mkw 0x4beec07fb76f23f1 0xe4beec07fb76f23f 0xfbffc07fffff03ff 0xcfbffc07fffff03f

def z396 : W := mkw 0x024cc055012f0320 0x2024cc055012f032 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z397 : W := mkw 0x81b03403a2d8e280 0x881b03403a2d8e28 0xd7f03c4fe3f8e387 0x2d7f03c4fe3f8e38

def z398 : W := mkw 0x00ea000000000000 0x000ea00000000000 0x02ffc00000000007 0xc02ffc0000000000

def z399 : W := mkw 0x7beec0ffdb6f0360 0x67beec0ffdb6f036 0xfbffc07fffff03ff 0xcfbffc07fffff03f

def z400 : W := mkw 0x00000e0000809000 0x000000e000080900 0x04003f800000fc00 0x304003f800000fc0

def z401 : W := mkw 0x04ea1a0000000000 0x004ea1a000000000 0x00c01c0000000002 0x000c01c000000000

def z402 : W := mkw 0x01a0002802400040 0x001a000280240004 0x00c000300380007a 0x000c000300380007

def z403 : W := mkw 0x000000100c000032 0x0000000100c00003 0x200000301c000078 0x0200000301c00007

def z404 : W := mkw 0x3a0480fefc0125b2 0x03a0480fefc0125b 0xe000007ffc0003f8 0x0e000007ffc0003f

def z405 : W := mkw 0x000400c040010500 0x0000400c04001050 0x080c038000071c00 0x9080c038000071c0

def z406 : W := mkw 0x3e4f8bd449051522 0x03e4f8bd44905152 0x080fc38000071c00 0xd080fc38000071c0

def z407 : W := mkw 0x3effbbfed9050120 0x03effbbfed905012 0xfbffffffff8703ff 0xffbffffffff8703f

def z408 : W := mkw 0x0a00802d00080240 0x60a00802d0008024 0x8000000f00000000 0x08000000f0000000

def z409 : W := mkw 0x00480e002585b5b2 0x000480e002585b5b 0x1fcc3f800387fffe 0xb1fcc3f800387fff

def z410 : W := mkw 0x00000a8048000000 0x000000a804800000 0x60003f80fc000000 0x360003f80fc00000

def z411 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0xc033c04fe0780381 0x4c033c04fe078038

def z412 : W := mkw 0x2cee1ef87d85b5b2 0x02cee1ef87d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z413 : W := mkw 0x000400d06c0125b2 0x0000400d06c0125b 0x7f0c23f0fc07fffc 0xb7f0c23f0fc07fff

def z414 : W := mkw 0x00116101203b6f84 0xa00116101203b6f8 0x1f3fe380007fff85 0xf1f3fe380007fff8

def z415 : W := mkw 0x6feeda7d1b6f0360 0x66feeda7d1b6f036 0xbbffdc7f1fff03ff 0xcbbffdc7f1fff03f

def z416 : W := mkw 0xc5fb7f03a3fefa80 0x9c5fb7f03a3fefa8 0xdfffffcfe3ffff87 0xfdfffffcfe3ffff8

def z417 : W := mkw 0x004c0ed06d85b5b2 0x0004c0ed06d85b5b 0x1d0c03800387fff8 0x91d0c03800387fff

def z418 : W := mkw 0xffffffffdbffdb60 0x7ffffffffdbffdb6 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0xcbfefefffffff7f3 0xecbfefefffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z420 : W := mkw 0x81b0300002504000 0x081b030000250400 0x0030000000780001 0x0003000000078000

def z421 : W := mkw 0x08ea003800000000 0x008ea00380000000 0x00c0003000000002 0x000c000300000000

def z422 : W := mkw 0x44fb7b0001261800 0x144fb7b000126180 0x0affff8000071c07 0xf0affff8000071c0

def z423 : W := mkw 0xcbb2f42fb6fae2d1 0xecbb2f42fb6fae2d 0xf7f3fc7ffff8e3ff 0x6f7f3fc7ffff8e3f

def z424 : W := mkw 0x03a4c06d026b0340 0x203a4c06d026b034 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z425 : W := mkw 0x3e5fbbd6d8000000 0x03e5fbbd6d800000 0x600fff80fc000000 0xf600fff80fc00000

def z426 : W := mkw 0xd7ffffc6c3f6d800 0x1d7ffffc6c3f6d80 0xdfffffcfe3fffc07 0xfdfffffcfe3fffc0

def z427 : W := mkw 0x404a400001260000 0x0404a40000126000 0x080fc00000070000 0xc080fc0000007000

def z428 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0x883fc00f007f0001 0xc883fc00f007f000

def z429 : W := mkw 0x81b434ebf6d9e7d1 0x881b434ebf6d9e7d 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z430 : W := mkw 0x0204c0c5602b2780 0x20204c0c5602b278 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z431 : W := mkw 0x0000002b90080241 0x80000002b9008024 0x8000000f00000000 0x08000000f0000000

def z432 : W := mkw 0x81b0742bb6fbefd5 0xa81b0742bb6fbefd 0xfff03c7fffffffff 0x2fff03c7ffffffff

def z433 : W := mkw 0x004c0e500d859132 0x0004c0e500d85913 0x3bcc1c701f8703fe 0x83bcc1c701f8703f

def z434 : W := mkw 0x445b6b0001365800 0x1445b6b000136580 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z435 : W := mkw 0x0000400000324800 0x0000040000032480 0x1d000000007ffc00 0x01d000000007ffc0

def z436 : W := mkw 0xc1fa740003f6c000 0x0c1fa740003f6c00 0x1ffffc0003ffe007 0xe1ffffc0003ffe00

def z437 : W := mkw 0x04010b0000001800 0x104010b000000180 0x0000038000001c00 0x10000038000001c0

def z438 : W := mkw 0x5bffe17f837f4b64 0xe5bffe17f837f4b6 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z439 : W := mkw 0xc5ea1e100fc49032 0x1c5ea1e100fc4903 0x20c01c301f80007a 0x020c01c301f80007

def z440 : W := mkw 0x7ffff17f936f0360 0x67ffff17f936f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z441 : W := mkw 0x4a02c00400220000 0x64a02c0040022000 0x0003c00000000000 0x40003c0000000000

def z442 : W := mkw 0x81102403a6d8e2d1 0x881102403a6d8e2d 0xd730204fe3f8e3fd 0x2d730204fe3f8e3f

def z443 : W := mkw 0xdfffffffe3ffffe4 0xfdfffffffe3ffffe 0xdfffffffe3ffffff 0xfdfffffffe3fffff

def z444 : W := mkw 0x3cfb3bbad8000000 0x03cfb3bbad800000 0x60c03fb0fc000002 0x360c03fb0fc00000

def z445 : W := mkw 0x3efffbfed8324800 0x03efffbfed832480 0xfffffffffc7ffc07 0xffffffffffc7ffc0

def z446 : W := mkw 0x34010b8048000000 0x034010b804800000 0x0000038000000000 0x1000003800000000

def z447 : W := mkw 0x41a2400002620000 0x041a240000262000 0x0033c00000780001 0x40033c0000078000

def z448 : W := mkw 0x49ea403803660060 0x449ea40380366006 0x1bffc03003ff007f 0xc1bffc03003ff007

def z449 : W := mkw 0x3eef8bfc48000000 0x03eef8bfc4800000 0x82ffc3ff00000007 0xd82ffc3ff0000000

def z450 : W := mkw 0xc5b3712b927a4a41 0x9c5b3712b927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z451 : W := mkw 0x0000008060002480 0x0000000806000248 0x44002380e000fc00 0x344002380e000fc0

def z452 : W := mkw 0x41004001026a0240 0x641004001026a024 0x0000000000780000 0x0000000000078000

def z453 : W := mkw 0xffffbffedbc49000 0x1ffffbffedbc4900 0xe2ffffffff800007 0xfe2ffffffff80000

def z454 : W := mkw 0x1204c0c7e02b2784 0xa1204c0c7e02b278 0xdb3fc04fe07f0385 0xcdb3fc04fe07f038

def z455 : W := mkw 0x2ca2102810000000 0x02ca210281000000 0x0000000000000000 0x0000000000000000

def z456 : W := mkw 0xc5fb7f0027f6f890 0x1c5fb7f0027f6f89 0x7ffffff0ffffffff 0xf7ffffff0fffffff

def z457 : W := mkw 0x41004001237f6fe4 0xe41004001237f6fe 0x1d00000003fffff8 0x01d00000003fffff

def z458 : W := mkw 0x91b135abf6d8eed5 0x891b135abf6d8eed 0xf7f03ffffff8ffff 0x3f7f03ffffff8fff

def z459 : W := mkw 0x16fffbc7e03b6f84 0xa16fffbc7e03b6f8 0xdfffffcfe07fff87 0xfdfffffcfe07fff8

def z460 : W := mkw 0x1205c1c5603b6f84 0xa1205c1c5603b6f8 0x1d0fc380007fff80 0xd1d0fc380007fff8

def z461 : W := mkw 0x01a0002902480240 0x001a000290248024 0x8030000f00780001 0x08030000f0078000

def z462 : W := mkw 0x3eb7f1eff03b6f84 0xa3eb7f1eff03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z463 : W := mkw 0x81b1750002f2c800 0x081b1750002f2c80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z464 : W := mkw 0x1215a1c7e0196f84 0xa1215a1c7e0196f8 0xc40023cfe000ff80 0x3c40023cfe000ff8

def z465 : W := mkw 0x9315e5c7e6fbefd5 0xa9315e5c7e6fbefd 0xdf3fe3cfe3fffffd 0xfdf3fe3cfe3fffff

def z466 : W := mkw 0x0800003800000060 0x4080000380000006 0x0000003000000078 0x0000000300000007

def z467 : W := mkw 0x000400d048000000 0x0000400d04800000 0x60000070fc000000 0x060000070fc00000

def z468 : W := mkw 0x1215e1c7c03b4f04 0xa1215e1c7c03b4f0 0x883fc38f007f1c01 0xd883fc38f007f1c0

def z469 : W := mkw 0x00480e906d84b4b2 0x000480e906d84b4b 0x64c03fb0ff80fc7a 0x364c03fb0ff80fc7

def z470 : W := mkw 0x120480d7ec0927b6 0xa120480d7ec0927b 0xe000007ffc0003f8 0x0e000007ffc0003f

def z471 : W := mkw 0x1011210280104804 0x8101121028010480 0x0000000000000000 0x0000000000000000

def z472 : W := mkw 0x3e03810400000000 0x03e0381040000000 0x0003c00000000000 0x40003c0000000000

def z473 : W := mkw 0x81b0340026d0e090 0x081b0340026d0e09 0x77f03c70fff8e3ff 0x277f03c70fff8e3f

def z474 : W := mkw 0xc9fa343bb7dce2f1 0xcc9fa343bb7dce2f 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z475 : W := mkw 0x8100440126fbefd5 0xa8100440126fbefd 0x1d00000003fffff8 0x01d00000003fffff

def z476 : W := mkw 0x004c0ec06185b580 0x0004c0ec06185b58 0x5fcc3fc0e387ff86 0xb5fcc3fc0e387ff8

def z477 : W := mkw 0x16ffbbc6c0000000 0x016ffbbc6c000000 0xc2ffffcfe0000007 0xfc2ffffcfe000000

def z478 : W := mkw 0x125de1d7e13f6fa4 0xa125de1d7e13f6fa 0xdfffe3ffe3ffffff 0xfdfffe3ffe3fffff

def z479 : W := mkw 0x2c4a0a1008000000 0x02c4a0a100800000 0x0000000000000000 0x0000000000000000

def z480 : W := mkw 0x3effbbfffc0822d1 0x83effbbfffc0822d 0xe2fffffffc0003ff 0xfe2fffffffc0003f

def z481 : W := mkw 0x49ea4039036f0360 0x649ea4039036f036 0x19c0003003ff03fa 0x019c0003003ff03f

def z482 : W := mkw 0x0215e145003b4b00 0x20215e145003b4b0 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z483 : W := mkw 0x81b0342b96d8c251 0x881b0342b96d8c25 0xa0f01c3f1ff8007b 0x0a0f01c3f1ff8007

def z484 : W := mkw 0x3eb7b1eed0000000 0x03eb7b1eed000000 0xc23fe3cfe0000005 0xfc23fe3cfe000000

def z485 : W := mkw 0x81b0342ab6d0e0d1 0x881b0342ab6d0e0d 0x64c03c30ff80e07a 0x264c03c30ff80e07

def z486 : W := mkw 0xd7b3f107827a4a04 0xbd7b3f107827a4a0 0x8033c00f00780001 0x48033c00f0078000

def z487 : W := mkw 0x8010342bb498e2d1 0x88010342bb498e2d 0xe4003c7ffc00e3f8 0x2e4003c7ffc00e3f

def z488 : W := mkw 0x00480e806d84b492 0x000480e806d84b49 0x7fcc3f80ff87fc06 0xb7fcc3f80ff87fc0

def z489 : W := mkw 0x5bffe1ffc36f0360 0x65bffe1ffc36f036 0xdbffe3ffe3ff03ff 0xfdbffe3ffe3ff03f

def z490 : W := mkw 0x0011610000324800 0x0001161000032480 0x0033c00000780001 0x40033c0000078000

def z491 : W := mkw 0xfffffffffbffff84 0xbfffffffffbffff8 0xffffffffffffff87 0xfffffffffffffff8

def z492 : W := mkw 0x93b1f12f927a4a45 0xa93b1f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z493 : W := mkw 0xc100440123ffff84 0xbc100440123ffff8 0x1d00000003ffff80 0x01d00000003ffff8

def z494 : W := mkw 0x0000002a90000000 0x00000002a9000000 0xe000007ffc000000 0x0e000007ffc00000

def z495 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x00f3dc0003f80003 0x400f3dc0003f8000

def z496 : W := mkw 0x81fc347bb7dde3f1 0x881fc347bb7dde3f 0xfffc3c7fffffe3ff 0xafffc3c7fffffe3f

def z497 : W := mkw 0xc5ff7f5003f7d920 0x1c5ff7f5003f7d92 0x1ffffff003ffffff 0xf1ffffff003fffff

def z498 : W := mkw 0x00fc3afad8000000 0x000fc3afad800000 0xe2fc3ffffc000007 0xbe2fc3ffffc00000

def z499 : W := mkw 0x85fb3f2bb6d8e2d1 0x885fb3f2bb6d8e2d 0xf7fffffffff8e3ff 0xff7fffffffff8e3f

def z500 : W := mkw 0xbfb3b52fb6d8e2d1 0x8bfb3b52fb6d8e2d 0xf7f3fc7ffff8e3ff 0x6f7f3fc7ffff8e3f

def z501 : W := mkw 0xd315e5c7e3ffff84 0xbd315e5c7e3ffff8 0xdf3fe3cfe3ffff85 0xfdf3fe3cfe3ffff8

def z502 : W := mkw 0x0001410000220800 0x0000141000022080 0x080fc38000071c00 0xd080fc38000071c0

def z503 : W := mkw 0x00000001240822d1 0x800000001240822d 0x00000000000003f8 0x000000000000003f

def z504 : W := mkw 0x0048000001040000 0x0004800000104000 0x1bcc000003870006 0x81bcc00000387000

def z505 : W := mkw 0x24001a0018000000 0x024001a001800000 0x20001c001c000000 0x020001c001c00000

def z506 : W := mkw 0x3a4c8efefd85b5b2 0x03a4c8efefd85b5b 0xffcc3fffff87fffe 0xbffcc3fffff87fff

def z507 : W := mkw 0x2eee9a7c18000000 0x02eee9a7c1800000 0xa2ffdc7f1c000007 0xca2ffdc7f1c00000

def z508 : W := mkw 0x0aee8efc6d85b5b2 0x00aee8efc6d85b5b 0xffffffffff87ffff 0xfffffffffff87fff

def z509 : W := mkw 0xc100040003c49000 0x1c100040003c4900 0x0000000003800000 0x0000000000380000

def z510 : W := mkw 0x3615fbc7f83b6f84 0xa3615fbc7f83b6f8 0xff3fffcffc7fff85 0xfff3fffcffc7fff8

def z511 : W := mkw 0x0010200380184200 0x8001020038018420 0x8030000f00780001 0x08030000f0078000

def z512 : W := mkw 0x004c0ed06d85b5b2 0x0004c0ed06d85b5b 0x60c01c70ff8003fa 0x060c01c70ff8003f

def z513 : W := mkw 0x5bb7e1efe27b6fc4 0xe5bb7e1efe27b6fc 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z514 : W := mkw 0x81b0342bb6d8e2d1 0x881b0342bb6d8e2d 0xe4303c0ffc78e001 0x2e4303c0ffc78e00

def z515 : W := mkw 0x6dea1a381b440060 0x46dea1a381b44006 0x20c01c301f80007a 0x020c01c301f80007

def z516 : W := mkw 0x800004000090d800 0x1800004000090d80 0x040000000000fc00 0x0040000000000fc0

def z517 : W := mkw 0xcbeec47d27ffe3f1 0xecbeec47d27ffe3f 0x9fffc07f03ffe3ff 0xc9fffc07f03ffe3f

def z518 : W := mkw 0x0000400000230d04 0x20000400000230d0 0x0800000000071c00 0x00800000000071c0

def z519 : W := mkw 0xdbfff5fff7ffeff5 0xedbfff5fff7ffeff 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x414c4051036f0360 0x6414c4051036f036 0x1bcc007003ff03fe 0x81bcc007003ff03f

def z521 : W := mkw 0x0214e047a03b6380 0xa0214e047a03b638 0xdf3fe04fe07fe385 0xedf3fe04fe07fe38

def z522 : W := mkw 0x1215a1c7e0092784 0xa1215a1c7e009278 0xc23fe3cfe0000385 0xfc23fe3cfe000038

def z523 : W := mkw 0x1215e5c7e5bfffb6 0xa1215e5c7e5bfffb 0xdf3fe3cfe3fffffd 0xfdf3fe3cfe3fffff

def z524 : W := mkw 0xc5fa3e0003d4d000 0x1c5fa3e0003d4d00 0x17f03c0003f8e007 0x217f03c0003f8e00

def z525 : W := mkw 0x00004001003a4a04 0xa00004001003a4a0 0x0000000000780000 0x0000000000078000

def z526 : W := mkw 0xadea1e381ec08051 0x0adea1e381ec0805 0x20c01c301f80007a 0x020c01c301f80007

def z527 : W := mkw 0x0204c04400230100 0x20204c0440023010 0x080fc00000070000 0xc080fc0000007000

def z528 : W := mkw 0x8000140014808011 0x0800014001480801 0x20001c001c000000 0x020001c001c00000

def z529 : W := mkw 0xc5117f0003f6d800 0x1c5117f0003f6d80 0x1d003f8003fffc00 0x31d003f8003fffc0

def z530 : W := mkw 0x10116182e0326c84 0x810116182e0326c8 0x5f3fe380e07ffc05 0xf5f3fe380e07ffc0

def z531 : W := mkw 0x1205c1c460232d84 0x21205c1c460232d8 0x5f0fe3c0e007ff84 0xf5f0fe3c0e007ff8

def z532 : W := mkw 0x00b0302bb0186280 0x800b0302bb018628 0xf7f03c7ffc78e387 0x2f7f03c7ffc78e38

def z533 : W := mkw 0x0000000100090360 0x6000000010009036 0x00000000000003f8 0x000000000000003f

def z534 : W := mkw 0xc5fb7f0127fefad1 0x9c5fb7f0127fefad 0x1fffff8003ffffff 0xf1fffff8003fffff

def z535 : W := mkw 0xc5fb7f02b7f6f891 0x9c5fb7f02b7f6f89 0x7fffff80fffffc07 0xf7fffff80fffffc0

def z536 : W := mkw 0x3a00802e90000000 0x03a00802e9000000 0x8000000f00000000 0x08000000f0000000

def z537 : W := mkw 0x00040ec06c81b592 0x000040ec06c81b59 0x7f0c3fc0fc07ff84 0xb7f0c3fc0fc07ff8

def z538 : W := mkw 0xc1b0740003f6d800 0x1c1b0740003f6d80 0x1ff03c0003fffc07 0x21ff03c0003fffc0

def z539 : W := mkw 0x81b0340126d8e2d1 0x881b0340126d8e2d 0x17f03c0003f8e3ff 0x217f03c0003f8e3f

def z540 : W := mkw 0x81e81e381fc49073 0x081e81e381fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z541 : W := mkw 0x04113b0000000000 0x004113b000000000 0x00003f8000000000 0x300003f800000000

def z542 : W := mkw 0x4beec07c03670160 0x64beec07c0367016 0x08cfc0300387007a 0xc08cfc0300387007

def z543 : W := mkw 0x00a0102810000000 0x000a010281000000 0x20c01c301c000002 0x020c01c301c00000

def z544 : W := mkw 0x0100000102480240 0x0010000010248024 0x1100000003f803f8 0x01100000003f803f

def z545 : W := mkw 0x81b434fbfed9e7f3 0x881b434fbfed9e7f 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z546 : W := mkw 0x3eb7b1fed8000000 0x03eb7b1fed800000 0xe033c07ffc000001 0x4e033c07ffc00000

def z547 : W := mkw 0x3effbbfef8106c84 0x83effbbfef8106c8 0xe6fffffffc00fc07 0xfe6fffffffc00fc0

def z548 : W := mkw 0xcffffffd6ffffff2 0x7cffffffd6ffffff 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x0000000024002090 0x0000000002400209 0x60000070fc0003f8 0x060000070fc0003f

def z550 : W := mkw 0x0000042bb488a2d1 0x80000042bb488a2d 0xf7c03c7fff80e3fe 0x2f7c03c7fff80e3f

def z551 : W := mkw 0x10112182c0000000 0x010112182c000000 0x40002380e0000000 0x340002380e000000

def z552 : W := mkw 0x000400fbfc0927f3 0x8000400fbfc0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z553 : W := mkw 0x444a0a0001041000 0x1444a0a000104100 0x0000000000000000 0x0000000000000000

def z554 : W := mkw 0x1205c1c5402b0f04 0x21205c1c5402b0f0 0x9b3fc3cf007f1f85 0xd9b3fc3cf007f1f8

def z555 : W := mkw 0x81103403b6d8e2d1 0x881103403b6d8e2d 0x75003c00fff8e3f8 0x275003c00fff8e3f

def z556 : W := mkw 0xbfffbffedad0c000 0x0bfffbffedad0c00 0xf7fffffffff8e007 0xff7fffffffff8e00

def z557 : W := mkw 0x0004004000010100 0x0000400400001010 0x1b0c004000070384 0x81b0c00400007038

def z558 : W := mkw 0x3effbffedd849032 0x03effbffedd84903 0xe2ffffffff80007f 0xfe2ffffffff80007

def z559 : W := mkw 0x49ee007803450160 0x449ee00780345016 0x1bcc0070038703fe 0x81bcc0070038703f

def z560 : W := mkw 0x5a4fc1d441270d24 0x65a4fc1d441270d2 0x080fc38000071c00 0xd080fc38000071c0

def z561 : W := mkw 0x004c0ad049051522 0x0004c0ad04905152 0x1bcc03f003871ffe 0x91bcc03f003871ff

def z562 : W := mkw 0x00480e102d85b5b2 0x000480e102d85b5b 0x3dc01c301f87fffa 0x03dc01c301f87fff

def z563 : W := mkw 0x41ea000003440000 0x041ea00000344000 0x00c0000003800002 0x000c000000380000

def z564 : W := mkw 0x7e4fcbd449261800 0x17e4fcbd44926180 0x080fc38000071c00 0xd080fc38000071c0

def z565 : W := mkw 0xcbeec47d03ffdb60 0x7cbeec47d03ffdb6 0x9fffc07f03ffffff 0xc9fffc07f03fffff

def z566 : W := mkw 0x0aeec07d002b0300 0x20aeec07d002b030 0x9bffc07f007f0387 0xc9bffc07f007f038

def z567 : W := mkw 0xc5eb5f0003e69800 0x1c5eb5f0003e6980 0x08cfdf8003871c02 0xd08cfdf8003871c0

def z568 : W := mkw 0x1215e5c7e4bbef94 0xa1215e5c7e4bbef9 0xffffffffffffffff 0xffffffffffffffff

def z569 : W := mkw 0x000400d048010522 0x0000400d04801052 0x0000000000000000 0x0000000000000000

def z570 : W := mkw 0x81a0142836c0a0d1 0x081a0142836c0a0d 0x77c03c70ff80e3fe 0x277c03c70ff80e3f

def z571 : W := mkw 0x81b0302bb65862d1 0x881b0302bb65862d 0xe030007ffc7803f9 0x0e030007ffc7803f

def z572 : W := mkw 0x81a0142916c88251 0x081a0142916c8825 0xb3f01c7f1ff803ff 0x0b3f01c7f1ff803f

def z573 : W := mkw 0xc5fb3f0003c49000 0x1c5fb3f0003c4900 0x02ffff8003800007 0xf02ffff800380000

def z574 : W := mkw 0xb4113f82fc90e091 0x8b4113f82fc90e09 0x64003f80fc00e000 0x364003f80fc00e00

def z575 : W := mkw 0x3e4f8fd46d85b5b2 0x03e4f8fd46d85b5b 0x7fcffff0ff87fffe 0xf7fcffff0ff87fff

def z576 : W := mkw 0x53ffe1c7e37f6f84 0xa53ffe1c7e37f6f8 0xdfffe3cfe3ffff87 0xfdfffe3cfe3ffff8

def z577 : W := mkw 0x81b0342bb7ddf7f3 0x881b0342bb7ddf7f 0xfff03c7fffffffff 0x2fff03c7ffffffff

def z578 : W := mkw 0x04ff3fd06d85b5b2 0x004ff3fd06d85b5b 0x7ffffff0ff87ffff 0xf7ffffff0ff87fff

def z579 : W := mkw 0xd7fbff0783feda04 0xbd7fbff0783feda0 0x9fffff8f03fffc07 0xf9fffff8f03fffc0

def z580 : W := mkw 0x00004001002b0300 0x200004001002b030 0x19000000007f0380 0x019000000007f038

def z581 : W := mkw 0x0000002900080240 0x0000000290008024 0x8000007f000003f8 0x08000007f000003f

def z582 : W := mkw 0x3effbffed9849000 0x03effbffed984900 0xffffffffff87fc07 0xfffffffffff87fc0

def z583 : W := mkw 0xbeffbffed890d800 0x1beffbffed890d80 0xe6fffffffc00fc07 0xfe6fffffffc00fc0

def z584 : W := mkw 0xd7ffffd7efffffb6 0xbd7ffffd7efffffb 0xffffffffffffffff 0xffffffffffffffff

def z585 : W := mkw 0x85b13f2bb6d8fad1 0x985b13f2bb6d8fad 0xf7f03ffffff8ffff 0x3f7f03ffffff8fff

def z586 : W := mkw 0x0000000020002080 0x0000000002000208 0x57002040e000e384 0x257002040e000e38

def z587 : W := mkw 0x1215e1c6e0336d84 0xa1215e1c6e0336d8 0x4c0fe380e007fc00 0xf4c0fe380e007fc0

def z588 : W := mkw 0x8100000102584241 0x8810000010258424 0x0000000000780000 0x0000000000078000

def z589 : W := mkw 0x0000000001050120 0x0000000000105012 0x19000000038703f8 0x019000000038703f

def z590 : W := mkw 0xc100440103ffdb60 0x7c100440103ffdb6 0x1d00000003fffff8 0x01d00000003fffff

def z591 : W := mkw 0xbfffbbffda584241 0x8bfffbbffda58424 0xe2fffffffc780007 0xfe2fffffffc78000

def z592 : W := mkw 0xc1ea440003f6d800 0x1c1ea440003f6d80 0x1fffc00003fffc07 0xc1fffc00003fffc0

def z593 : W := mkw 0x01a0000002400000 0x001a000000240000 0x13f0000003f80007 0x013f0000003f8000

def z594 : W := mkw 0xc5ea1e0003c49000 0x1c5ea1e0003c4900 0x1fcc3f800387fc06 0xb1fcc3f800387fc0

def z595 : W := mkw 0xc5fb7f0103ffdb60 0x7c5fb7f0103ffdb6 0x1fffff8003ffffff 0xf1fffff8003fffff

def z596 : W := mkw 0x1215e1c7c03a4a04 0xa1215e1c7c03a4a0 0xc23fe3cfe0780005 0xfc23fe3cfe078000

def z597 : W := mkw 0x5befc1fd436f0f64 0x65befc1fd436f0f6 0x9bffc3ff03ff1fff 0xd9bffc3ff03ff1ff

def z598 : W := mkw 0x1214a0c7e0196784 0xa1214a0c7e019678 0xd730204fe078e385 0x2d730204fe078e38

def z599 : W := mkw 0x1211a10680000000 0x01211a1068000000 0x8033c00f00000001 0x48033c00f0000000

def z600 : W := mkw 0x0000000000000000 0x0000000000000000 0x62c03c70fc000006 0x262c03c70fc00000

def z601 : W := mkw 0x4a4ec07d012f0360 0x64a4ec07d012f036 0x880fc07f000703f8 0xc880fc07f000703f

def z602 : W := mkw 0x00480e0001849000 0x000480e000184900 0x00c01c0003800002 0x000c01c000380000

def z603 : W := mkw 0x004c04502585b5b2 0x0004c04502585b5b 0x1fcc00700387fffe 0x81fcc00700387fff

def z604 : W := mkw 0x00480e102d84b0b2 0x000480e102d84b0b 0x77c03c70ff80e3fe 0x277c03c70ff80e3f

def z605 : W := mkw 0x0a04c07d002b0360 0x60a04c07d002b036 0x9b3fc07f007f03fd 0xc9b3fc07f007f03f

def z606 : W := mkw 0x800004002490e091 0x8800004002490e09 0x040000000000e000 0x0040000000000e00

def z607 : W := mkw 0xc5fb7f100ff6d832 0x1c5fb7f100ff6d83 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z608 : W := mkw 0x3411310290000000 0x0341131029000000 0x0000000000000000 0x0000000000000000

def z609 : W := mkw 0x45eb4b0003661800 0x145eb4b000366180 0x1bffc38003ff1c07 0xd1bffc38003ff1c0

def z610 : W := mkw 0x7efffbfed9261800 0x17efffbfed926180 0xeafffffffc071c07 0xfeafffffffc071c0

def z611 : W := mkw 0x0000040005849032 0x0000004000584903 0x0000000003800078 0x0000000000380007

def z612 : W := mkw 0x1215e147803b4b04 0xa1215e147803b4b0 0x9b3fc04f007f0385 0xc9b3fc04f007f038

def z613 : W := mkw 0x3effb17e90000000 0x03effb17e9000000 0x82ffc07f00000007 0xc82ffc07f0000000

def z614 : W := mkw 0x00106003a03b6f84 0xa00106003a03b6f8 0xdf30204fe07fff85 0x2df30204fe07fff8

def z615 : W := mkw 0x004c00d06d0525b2 0x0004c00d06d0525b 0x7bcc0070ff8703fe 0x87bcc0070ff8703f

def z616 : W := mkw 0x2cee1af858000000 0x02cee1af85800000 0x62cc3ff0fc000006 0xb62cc3ff0fc00000

def z617 : W := mkw 0x005c2ed3ed9df7b2 0x8005c2ed3ed9df7b 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z618 : W := mkw 0x4403410000220800 0x1440341000022080 0x0003c00000000000 0x40003c0000000000

def z619 : W := mkw 0x0204804400000000 0x0020480440000000 0x823fc04f00000005 0xc823fc04f0000000

def z620 : W := mkw 0x000404c06585b5b2 0x0000404c06585b5b 0x5f0c23c0e387fffc 0xb5f0c23c0e387fff

def z621 : W := mkw 0x93b5f5c7e2fbef84 0xa93b5f5c7e2fbef8 0xdfffffcfe3ffff87 0xfdfffffcfe3ffff8

def z622 : W := mkw 0x85fb3f0002d0c000 0x085fb3f0002d0c00 0x17ffff8003f8e007 0xf17ffff8003f8e00

def z623 : W := mkw 0x3e5febd7e83b6f84 0xa3e5febd7e83b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z624 : W := mkw 0x4beec47d27efa3f0 0x64beec47d27efa3f 0xfffffc7fffffe3ff 0xefffffc7fffffe3f

def z625 : W := mkw 0x5beec0ffe36f27e4 0xe5beec0ffe36f27e 0xdbffc07fe3ff03ff 0xcdbffc07fe3ff03f

def z626 : W := mkw 0xc100400002724800 0x1c10040000272480 0x0000000000780000 0x0000000000078000

def z627 : W := mkw 0x4ba6c07d026b0360 0x64ba6c07d026b036 0x8033c07f007803f9 0x48033c07f007803f

def z628 : W := mkw 0x004c0ed06d85b5b2 0x0004c0ed06d85b5b 0x6c0c3f80fc07fc00 0xb6c0c3f80fc07fc0

def z629 : W := mkw 0x0000000020106c84 0x80000000020106c8 0x040000000000fc00 0x0040000000000fc0

def z630 : W := mkw 0xcfffff7fb7fffbf1 0xfcfffff7fb7fffbf 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x4ba6c06d026b0340 0x64ba6c06d026b034 0x9b3fc04f007f0385 0xc9b3fc04f007f038

def z632 : W := mkw 0x84001e0000809000 0x184001e000080900 0x00001c0000000000 0x000001c000000000

def z633 : W := mkw 0x4ffffb7d036f0360 0x64ffffb7d036f036 0x9bffffff03ff03ff 0xf9bffffff03ff03f

def z634 : W := mkw 0x01a0002bb64822d1 0x801a0002bb64822d 0xf3f0007ffff803ff 0x0f3f0007ffff803f

def z635 : W := mkw 0x81b03eabfed8f6d3 0x881b03eabfed8f6d 0xf7f03ffffff8ffff 0x3f7f03ffffff8fff

def z636 : W := mkw 0x8100040006c08051 0x08100040006c0805 0x0000000003800078 0x0000000000380007

def z637 : W := mkw 0x0a04807c00000000 0x00a04807c0000000 0x8000007f00000000 0x08000007f0000000

def z638 : W := mkw 0x5315e1c7e37f6fe4 0xe5315e1c7e37f6fe 0xdf3fe3cfe3fffffd 0xfdf3fe3cfe3fffff

def z639 : W := mkw 0x444f4bd049271d22 0x1444f4bd049271d2 0x080fc38000071c00 0xd080fc38000071c0

def z640 : W := mkw 0x3e5fabd6c8000000 0x03e5fabd6c800000 0xc23fe3cfe0000005 0xfc23fe3cfe000000

def z641 : W := mkw 0x3effbbd448000000 0x03effbbd44800000 0x02ffff8000000007 0xf02ffff800000000

def z642 : W := mkw 0xc5ff7fd04bf6d800 0x1c5ff7fd04bf6d80 0x7ffffff0fffffc07 0xf7ffffff0fffffc0

def z643 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0x803fc38f00000001 0xd803fc38f0000000

def z644 : W := mkw 0x120480eff40927d5 0xa120480eff40927d 0xe000007ffc0003f8 0x0e000007ffc0003f

def z645 : W := mkw 0x81b0302b92584241 0x881b0302b9258424 0xe2f03c7ffc780007 0x2e2f03c7ffc78000

def z646 : W := mkw 0x8100040126d8e2d1 0x88100040126d8e2d 0x77c03c70fff8e3fe 0x277c03c70fff8e3f

def z647 : W := mkw 0xc5fb7f2b93feda41 0x9c5fb7f2b93feda4 0x9fffff8f03fffc07 0xf9fffff8f03fffc0

def z648 : W := mkw 0xc9ea143817c48071 0x4c9ea143817c4807 0x20c01c301f80007a 0x020c01c301f80007

def z649 : W := mkw 0x004c005001050120 0x0004c00500105012 0x080c000000070000 0x8080c00000007000

def z650 : W := mkw 0x80103e82fc90f493 0x880103e82fc90f49 0x64003f80fc00fc00 0x364003f80fc00fc0

def z651 : W := mkw 0x0010300290000000 0x0001030029000000 0x60003c00fc000000 0x260003c00fc00000

def z652 : W := mkw 0x0000000001051522 0x0000000000105152 0x0800000000071c00 0x00800000000071c0

def z653 : W := mkw 0x00000000240125b2 0x000000000240125b 0x00000000000003f8 0x000000000000003f

def z654 : W := mkw 0x814c0ed16fddf7f3 0x8814c0ed16fddf7f 0x7fcc3ff0fffffffe 0xb7fcc3ff0fffffff

def z655 : W := mkw 0x565febc7e13f7f84 0xb565febc7e13f7f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z656 : W := mkw 0xc5ff7fc063f7fd80 0x1c5ff7fc063f7fd8 0x5fffffc0e3ffff87 0xf5fffffc0e3ffff8

def z657 : W := mkw 0x000004002480a090 0x0000004002480a09 0x150000000380e3f8 0x0150000000380e3f

def z658 : W := mkw 0x41ea4001036f0360 0x641ea4001036f036 0x1bffc00003ff03ff 0xc1bffc00003ff03f

def z659 : W := mkw 0x00480a0000000000 0x000480a000000000 0x02cc3f8000000006 0xb02cc3f800000000

def z660 : W := mkw 0x4a4ec05401270120 0x64a4ec0540127012 0x1bcfc070038703fe 0xc1bcfc070038703f

def z661 : W := mkw 0x81a0042926d8e2d1 0x881a0042926d8e2d 0x97f0007f03f8e3ff 0x097f0007f03f8e3f

def z662 : W := mkw 0x84fb3f000090d800 0x184fb3f000090d80 0x06ffff800000fc07 0xf06ffff800000fc0

def z663 : W := mkw 0x004c0ad048000000 0x0004c0ad04800000 0x000c038000000000 0x9000c03800000000

def z664 : W := mkw 0x41ee405003670120 0x041ee40500367012 0x1bffc07003ff03ff 0xc1bffc07003ff03f

def z665 : W := mkw 0x80b0342ab490e091 0x880b0342ab490e09 0xe6f03c7ffc00e007 0x2e6f03c7ffc00e00

def z666 : W := mkw 0x00000a8048001402 0x000000a804800140 0x0000038000001c00 0x10000038000001c0

def z667 : W := mkw 0x125dafd6ed85b5b2 0x0125dafd6ed85b5b 0xffffffffff87ffff 0xfffffffffff87fff

def z668 : W := mkw 0x4100400003660000 0x0410040000366000 0x1900000003ff0000 0x01900000003ff000

def z669 : W := mkw 0x4bfef07f936f0360 0x64bfef07f936f036 0xfbfffc7fffff03ff 0xefbfffc7fffff03f

def z670 : W := mkw 0x8100040002d0c000 0x08100040002d0c00 0x1500000003f8e000 0x01500000003f8e00

def z671 : W := mkw 0x81a0102812400041 0x081a010281240004 0x0000000000000000 0x0000000000000000

def z672 : W := mkw 0x4beece7d03ef9360 0x64beece7d03ef936 0x9fffffff03ffffff 0xf9fffffff03fffff

def z673 : W := mkw 0xc5fb7f0123ffff84 0xbc5fb7f0123ffff8 0x1fffff8003ffff87 0xf1fffff8003ffff8

def z674 : W := mkw 0x0000040004808010 0x0000004000480801 0x20c01c301f80007a 0x020c01c301f80007

def z675 : W := mkw 0xd7b7f1c7e27b6f84 0xbd7b7f1c7e27b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z676 : W := mkw 0xc5ee1ed06fc5b5b2 0x1c5ee1ed06fc5b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z677 : W := mkw 0x00fc3efafd85b5b2 0x000fc3efafd85b5b 0xfffc3fffff87ffff 0xbfffc3fffff87fff

def z678 : W := mkw 0x8411310000104800 0x1841131000010480 0x0000000000000000 0x0000000000000000

def z679 : W := mkw 0xcbfef07f937f4361 0xecbfef07f937f436 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z680 : W := mkw 0x00000e000c809012 0x000000e000c80901 0x20001c001c000000 0x020001c001c00000

def z681 : W := mkw 0x4aeec07c01270120 0x64aeec07c0127012 0x8affc07f00070007 0xc8affc07f0007000

def z682 : W := mkw 0x41ee4ed06fe7b5b2 0x041ee4ed06fe7b5b 0x7ffffff0ffffffff 0xf7ffffff0fffffff

def z683 : W := mkw 0xd7ffffc443f7dd04 0x3d7ffffc443f7dd0 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z684 : W := mkw 0x414c4ed16fefb7f2 0x6414c4ed16fefb7f 0x7fcc3ff0fffffffe 0xb7fcc3ff0fffffff

def z685 : W := mkw 0xcbfef47d03ffc360 0x6cbfef47d03ffc36 0x9ffffc7f03ffe3ff 0xe9ffffc7f03ffe3f

def z686 : W := mkw 0x4beac03d036e0260 0x64beac03d036e026 0x80f3c03f03f8007b 0x480f3c03f03f8007

def z687 : W := mkw 0x0aa2802c00000000 0x00aa2802c0000000 0x8033c00f00000001 0x48033c00f0000000

def z688 : W := mkw 0x00b0300000000000 0x000b030000000000 0x02f03c0000000007 0x202f03c000000000

def z689 : W := mkw 0xc5fb710003764800 0x1c5fb71000376480 0x1bffc00003ff0007 0xc1bffc00003ff000

def z690 : W := mkw 0x3efffbffd82b0300 0x23efffbffd82b030 0xfbfffffffc7f0387 0xffbfffffffc7f038

def z691 : W := mkw 0x1215a1c6e0106c84 0x81215a1c6e0106c8 0xc63fe3cfe000fc05 0xfc63fe3cfe000fc0

def z692 : W := mkw 0x41a04029036f0360 0x641a04029036f036 0x9bf0007f03ff03ff 0x09bf0007f03ff03f

def z693 : W := mkw 0x34b13baad8000000 0x034b13baad800000 0xe2f03ffffc000007 0x3e2f03ffffc00000

def z694 : W := mkw 0x1a15e1ffe03b6fe4 0xe1a15e1ffe03b6fe 0xdf3fe3ffe07ffffd 0xfdf3fe3ffe07ffff

def z695 : W := mkw 0x4beac02d036e0240 0x64beac02d036e024 0x9bffc00f03ff0007 0xc9bffc00f03ff000

def z696 : W := mkw 0x81b0342a96c08051 0x081b0342a96c0805 0xe2f03c7fff80007f 0x2e2f03c7fff80007

def z697 : W := mkw 0x12b5f1eff03b6f84 0xa12b5f1eff03b6f8 0xfffffffffc7fff87 0xffffffffffc7fff8

def z698 : W := mkw 0x0000000020012580 0x0000000002001258 0x1d0000000007ff80 0x01d0000000007ff8

def z699 : W := mkw 0x1215e1c6c0230d04 0x21215e1c6c0230d0 0xca3fe3cfe0071c05 0xfca3fe3cfe0071c0

def z700 : W := mkw 0x000404d06c81a5b2 0x0000404d06c81a5b 0x77c03c70ff80e3fe 0x277c03c70ff80e3f

def z701 : W := mkw 0x81fc3efbfed8e2d1 0x881fc3efbfed8e2d 0xf7fc3ffffff8e3ff 0xbf7fc3ffffff8e3f

def z702 : W := mkw 0x2cea1e381d849032 0x02cea1e381d84903 0x20c01c301f80007a 0x020c01c301f80007

def z703 : W := mkw 0xcfffff7c03f6d800 0x1cfffff7c03f6d80 0x9fffffff03fffc07 0xf9fffffff03fffc0

def z704 : W := mkw 0x0200c005002a0200 0x20200c005002a020 0x8033c00f00780001 0x48033c00f0078000

def z705 : W := mkw 0x4beec07c03660000 0x04beec07c0366000 0x9bffc07f03ff0007 0xc9bffc07f03ff000

def z706 : W := mkw 0xbbb4b4fffed8e2d1 0x8bbb4b4fffed8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z707 : W := mkw 0xedea1e2813c49000 0x1edea1e2813c4900 0x00c01c0003800002 0x000c01c000380000

def z708 : W := mkw 0x1215e1d7e83b6f84 0xa1215e1d7e83b6f8 0xff3fe3fffc7fff85 0xfff3fe3fffc7fff8

def z709 : W := mkw 0xcdea1e2803c49040 0x5cdea1e2803c4904 0x00c01c0003800002 0x000c01c000380000

def z710 : W := mkw 0xc1b1750003f6d800 0x1c1b1750003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z711 : W := mkw 0x1a0480fff40927f5 0xe1a0480fff40927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z712 : W := mkw 0xc5ea1e2803c49040 0x1c5ea1e2803c4904 0x00c01c300380007a 0x000c01c300380007

def z713 : W := mkw 0x1a0480d7e00927a4 0xe1a0480d7e00927a 0xc000004fe0000380 0x0c000004fe000038

def z714 : W := mkw 0x120480fffc0927f7 0xa120480fffc0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z715 : W := mkw 0x91b1352bb6d8ead5 0x891b1352bb6d8ead 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z716 : W := mkw 0x3eb7b1fed8000000 0x03eb7b1fed800000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z717 : W := mkw 0xbf4f8fd56ed8e2d1 0x8bf4f8fd56ed8e2d 0x150fc38003f8e3f8 0xd150fc38003f8e3f

def z718 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x0c3fff80007ffc01 0xf0c3fff80007ffc0

def z719 : W := mkw 0x93a5d5ec56e38d55 0x293a5d5ec56e38d5 0x28cfdfb01f871c7a 0xd28cfdfb01f871c7

def z720 : W := mkw 0xedea1e381bc49060 0x5edea1e381bc4906 0x20c01c301f80007a 0x020c01c301f80007

def z721 : W := mkw 0x03a0c02d026a0240 0x203a0c02d026a024 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z722 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0xe0f3dc7ffc000003 0x4e0f3dc7ffc00000

def z723 : W := mkw 0x3eb7b1eed0000000 0x03eb7b1eed000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z724 : W := mkw 0x2cea5a39383b6f84 0xa2cea5a39383b6f8 0x3dc01c301c7fff82 0x03dc01c301c7fff8

def z725 : W := mkw 0x90112582e490ec95 0x890112582e490ec9 0x44002380e000fc00 0x344002380e000fc0

def z726 : W := mkw 0x5beec0fd436f0764 0x65beec0fd436f076 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z727 : W := mkw 0x4beeca7d0b6f1362 0x64beeca7d0b6f136 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z728 : W := mkw 0x01a0002902480240 0x001a000290248024 0xf3f03c7ffff803ff 0x2f3f03c7ffff803f

def z729 : W := mkw 0x4beec07d026a0240 0x64beec07d026a024 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z730 : W := mkw 0xc55b6f0003f6d800 0x1c55b6f0003f6d80 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z731 : W := mkw 0x81b0342bb6d8e2d1 0x881b0342bb6d8e2d 0xfffc3fffffffffff 0xbfffc3ffffffffff

def z732 : W := mkw 0x3efbbbbed8000000 0x03efbbbbed800000 0xe0f3ffbffc000003 0x7e0f3ffbffc00000

def z733 : W := mkw 0x2cfb3b3a98000000 0x02cfb3b3a9800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z734 : W := mkw 0x120480c7f4092795 0xa120480c7f409279 0xe000004ffc000380 0x0e000004ffc00038

def z735 : W := mkw 0xc100440126faead1 0x9c100440126faead 0x1500000003f8e3f8 0x01500000003f8e3f

def z736 : W := mkw 0x80113502b490e891 0x880113502b490e89 0x64003f80fc00fc00 0x364003f80fc00fc0

def z737 : W := mkw 0x1215e1c7e03a6a80 0x81215e1c7e03a6a8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z738 : W := mkw 0xca5ef456b5b7e1b1 0xeca5ef456b5b7e1b 0x6c0ffc00fc07e000 0xe6c0ffc00fc07e00

def z739 : W := mkw 0x0204c045012f0320 0x20204c045012f032 0x9b3fc04f03ff03fd 0xc9b3fc04f03ff03f

def z740 : W := mkw 0x81b1352bb6d8ead1 0x881b1352bb6d8ead 0xf7f03ffffff8ffff 0x3f7f03ffffff8fff

def z741 : W := mkw 0x41ea400003660000 0x041ea40000366000 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z742 : W := mkw 0x10112582e490fc96 0x810112582e490fc9 0x44002380e000fc00 0x344002380e000fc0

def z743 : W := mkw 0x3e15bbfed8000000 0x03e15bbfed800000 0xe23ffffffc000005 0xfe23ffffffc00000

def z744 : W := mkw 0x6feed07d136f0360 0x66feed07d136f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z745 : W := mkw 0x41fb6f0003f6d800 0x041fb6f0003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z746 : W := mkw 0x1215e1c7e02b2780 0x21215e1c7e02b278 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z747 : W := mkw 0x4beec07c03670120 0x04beec07c0367012 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z748 : W := mkw 0x3eb3b52eb585b5b2 0x03eb3b52eb585b5b 0x9d33c00f0387fff9 0x49d33c00f0387fff

def z749 : W := mkw 0x1011610280324804 0x8101161028032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z750 : W := mkw 0x024c8ed46d85b5b2 0x0024c8ed46d85b5b 0xffffffffff87ffff 0xfffffffffff87fff

def z751 : W := mkw 0xc5fb7f381ff6d873 0x1c5fb7f381ff6d87 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z752 : W := mkw 0xc1fa7e0003f6d000 0x0c1fa7e0003f6d00 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z753 : W := mkw 0x001561c3e03b6f80 0x8001561c3e03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z754 : W := mkw 0xd7b3f12f927a4a45 0xbd7b3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z755 : W := mkw 0x04117b0000324800 0x004117b000032480 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z756 : W := mkw 0x34fb3baad8000000 0x034fb3baad800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z757 : W := mkw 0x8e15bf7d0099db60 0x78e15bf7d0099db6 0x84003fff0000fff8 0x384003fff0000fff

def z758 : W := mkw 0x4beeca7d036f0360 0x64beeca7d036f036 0x9bffffff03ff03ff 0xf9bffffff03ff03f

def z759 : W := mkw 0x0ba2802d02480240 0x00ba2802d0248024 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z760 : W := mkw 0x120480d7e00927a4 0xa120480d7e00927a 0xc000007fe00003f8 0x0c000007fe00003f

def z761 : W := mkw 0x1259ef178dbeda36 0xa1259ef178dbeda3 0xa0f3dc3f1ff8007b 0x4a0f3dc3f1ff8007

def z762 : W := mkw 0x00b0342bb498e290 0x800b0342bb498e29 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z763 : W := mkw 0x3615f1c7f03b6f84 0xa3615f1c7f03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z764 : W := mkw 0x0a0480fffc0927f3 0xe0a0480fffc0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z765 : W := mkw 0x3aee8afed8000000 0x03aee8afed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z766 : W := mkw 0x8111650002f2c800 0x08111650002f2c80 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z767 : W := mkw 0xb4113f82fc90f493 0x8b4113f82fc90f49 0x64003f80fc00fc00 0x364003f80fc00fc0

def z768 : W := mkw 0x1211e187e03a6e84 0xa1211e187e03a6e8 0xdf3fe38fe07ffc05 0xfdf3fe38fe07ffc0

def z769 : W := mkw 0x3effbbfed8001402 0x03effbbfed800140 0xe2fffffffc001c07 0xfe2fffffffc001c0

def z770 : W := mkw 0x024ccad449271522 0x2024ccad44927152 0x080fc38000071c00 0xd080fc38000071c0

def z771 : W := mkw 0x81102403a6d8e2d1 0x881102403a6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z772 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x1ffffff003ffffff 0xf1ffffff003fffff

def z773 : W := mkw 0x81b1752816f2c851 0x081b1752816f2c85 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z774 : W := mkw 0x84113502b490e891 0x984113502b490e89 0x64003c00fc00e000 0x264003c00fc00e00

def z775 : W := mkw 0x81f97f0003f6d800 0x081f97f0003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z776 : W := mkw 0x3effbbfed9040000 0x03effbbfed904000 0xfbffffffff870007 0xffbffffffff87000

def z777 : W := mkw 0x0215e1c5603b6f80 0x20215e1c5603b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z778 : W := mkw 0x0ba4c07d026b0360 0x60ba4c07d026b036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z779 : W := mkw 0x0011610280324800 0x0001161028032480 0xdf3fe3cfe07ffc05 0xfdf3fe3cfe07ffc0

def z780 : W := mkw 0x7e4fcbd449270d24 0x67e4fcbd449270d2 0x080fc38000071c00 0xd080fc38000071c0

def z781 : W := mkw 0xc100440127ffffd5 0xbc100440127ffffd 0x1d00000003fffff8 0x01d00000003fffff

def z782 : W := mkw 0xffb3f12f927a4a40 0x7ffb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z783 : W := mkw 0x3efbbb3e98000000 0x03efbbb3e9800000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z784 : W := mkw 0xc5fb7f2a97f6d851 0x1c5fb7f2a97f6d85 0xfffffffffffffc7f 0xffffffffffffffc7

def z785 : W := mkw 0x3215e1c7f83b6f84 0xa3215e1c7f83b6f8 0xff3fe3cffc7fff85 0xfff3fe3cffc7fff8

def z786 : W := mkw 0x4ba6c06d026b0340 0x64ba6c06d026b034 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z787 : W := mkw 0x4ba2cead6eeab6d2 0x64ba2cead6eeab6d 0xe433ff8ffc78fc01 0x7e433ff8ffc78fc0

def z788 : W := mkw 0x10116183e03a6e84 0x810116183e03a6e8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z789 : W := mkw 0x3effbbfed8010500 0x03effbbfed801050 0xeafffffffc071c07 0xfeafffffffc071c0

def z790 : W := mkw 0x3a0480fffc0927b6 0xa3a0480fffc0927b 0xe000007ffc0003f8 0x0e000007ffc0003f

def z791 : W := mkw 0x1215a1c7e0196780 0x81215a1c7e019678 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z792 : W := mkw 0x120480c7ec092796 0xa120480c7ec09279 0xe000004ffc000380 0x0e000004ffc00038

def z793 : W := mkw 0x85fb7f0002f2c800 0x085fb7f0002f2c80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z794 : W := mkw 0x75117b83db6f0360 0x675117b83db6f036 0x79003f80ffff03f8 0x379003f80ffff03f

def z795 : W := mkw 0x4beec0fd436f0360 0x64beec0fd436f036 0xdbffe3ffe3ff03ff 0xfdbffe3ffe3ff03f

def z796 : W := mkw 0x3efbbb2e90000000 0x03efbbb2e9000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z797 : W := mkw 0x4ba6c07d026b0360 0x64ba6c07d026b036 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z798 : W := mkw 0xc1fb650003f6d800 0x1c1fb650003f6d80 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z799 : W := mkw 0x00484e0001a69000 0x000484e0001a6900 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z800 : W := mkw 0x00b1710000324800 0x000b171000032480 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z801 : W := mkw 0x3effbbfed9040020 0x03effbbfed904002 0xe2ffffffff80007f 0xfe2ffffffff80007

def z802 : W := mkw 0x484e0ed06d85b5b2 0x4484e0ed06d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z803 : W := mkw 0x8411710000324800 0x1841171000032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z804 : W := mkw 0x1205c1c5602b2f84 0x21205c1c5602b2f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z805 : W := mkw 0x0aee847c2585b5b2 0x00aee847c2585b5b 0x9fffc07f0387ffff 0xc9fffc07f0387fff

def z806 : W := mkw 0x0ab2b02e90000000 0x00ab2b02e9000000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z807 : W := mkw 0x4feeca7d036f1360 0x74feeca7d036f136 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z808 : W := mkw 0x0204c045002b0300 0x20204c045002b030 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z809 : W := mkw 0x124c8ed46d85b5b6 0x2124c8ed46d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z810 : W := mkw 0x1205c1c5603b6f84 0xa1205c1c5603b6f8 0x9f3fc3cf007fff85 0xd9f3fc3cf007fff8

def z811 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0x80f3c07f03f803fb 0x480f3c07f03f803f

def z812 : W := mkw 0x04b3710000324800 0x004b371000032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z813 : W := mkw 0x4beec07d036e0240 0x04beec07d036e024 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z814 : W := mkw 0x1211e10680324800 0x01211e1068032480 0x9f3fe38f007ffc05 0xf9f3fe38f007ffc0

def z815 : W := mkw 0xc111610002724800 0x1c11161000272480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z816 : W := mkw 0x4413610000324800 0x1441361000032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z817 : W := mkw 0xbeffbbfed8104800 0x1beffbbfed810480 0xe2fffffffc000007 0xfe2fffffffc00000

def z818 : W := mkw 0x4011610001365800 0x1401161000136580 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z819 : W := mkw 0x00116103a03b6f84 0xa00116103a03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z820 : W := mkw 0x0a4cc07d012f0360 0x60a4cc07d012f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z821 : W := mkw 0x41ea4029036f0360 0x641ea4029036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z822 : W := mkw 0x41a24029026a0240 0x041a24029026a024 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z823 : W := mkw 0xc45b7f0001b6d800 0x1c45b7f0001b6d80 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z824 : W := mkw 0x00480e102d84b0b2 0x000480e102d84b0b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z825 : W := mkw 0x00fa302a90000000 0x000fa302a9000000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z826 : W := mkw 0x1215e1c5403b4f04 0x21215e1c5403b4f0 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z827 : W := mkw 0x564fcbd449271d26 0x3564fcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z828 : W := mkw 0xc1fb750003f6c800 0x0c1fb750003f6c80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z829 : W := mkw 0x10112582e490ec94 0x810112582e490ec9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z830 : W := mkw 0x81b0342b92d8c240 0x081b0342b92d8c24 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z831 : W := mkw 0x84113f02b490e091 0x884113f02b490e09 0x64003f80fc00e000 0x364003f80fc00e00

def z832 : W := mkw 0xcdfb7f380ff6d872 0x5cdfb7f380ff6d87 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z833 : W := mkw 0x1a0480efe00927c4 0xe1a0480efe00927c 0xc000004fe0000380 0x0c000004fe000038

def z834 : W := mkw 0xc5fb7f0283f6d800 0x1c5fb7f0283f6d80 0xdfffffcfe3fffc07 0xfdfffffcfe3fffc0

def z835 : W := mkw 0xc101450003f6d800 0x1c101450003f6d80 0x1d0fc38003fffc00 0xd1d0fc38003fffc0

def z836 : W := mkw 0xb4113502b490e091 0x8b4113502b490e09 0x64003c00fc00e000 0x264003c00fc00e00

def z837 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0xdfffe3ffe3ffffff 0xfdfffe3ffe3fffff

def z838 : W := mkw 0x120480c7e00927e4 0xe120480c7e00927e 0xc000004fe00003f8 0x0c000004fe00003f

def z839 : W := mkw 0x90113f82fc90fc97 0x890113f82fc90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z840 : W := mkw 0x41ee4079036f0360 0x041ee4079036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z841 : W := mkw 0xbfb3f12f927a4a45 0xabfb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z842 : W := mkw 0x3effbbfed8104804 0x83effbbfed810480 0xe2fffffffc000007 0xfe2fffffffc00000

def z843 : W := mkw 0x1211e107a03b6f84 0xa1211e107a03b6f8 0x9f3fe38f007fff85 0xf9f3fe38f007fff8

def z844 : W := mkw 0x80103403b498e291 0x880103403b498e29 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z845 : W := mkw 0x81b0342bb6d8f6d3 0x881b0342bb6d8f6d 0xf7f03c7ffff8ffff 0x2f7f03c7ffff8fff

def z846 : W := mkw 0xc5b771d06e736db2 0x1c5b771d06e736db 0x6033c070fc7803f9 0x46033c070fc7803f

def z847 : W := mkw 0x4beed07d136f0360 0x64beed07d136f036 0xbbffdc7f1fff03ff 0xcbbffdc7f1fff03f

def z848 : W := mkw 0x59fb21bae3546ce4 0xc59fb21bae3546ce 0x44c023b0e380fc7a 0x344c023b0e380fc7

def z849 : W := mkw 0xbfffbbfeda504000 0x0bfffbbfeda50400 0xe2fffffffc780007 0xfe2fffffffc78000

def z850 : W := mkw 0x3eee9afed8000000 0x03eee9afed800000 0xe2ffdc7ffc000007 0xce2ffdc7ffc00000

def z851 : W := mkw 0x81b0342bb6d8e2d1 0x881b0342bb6d8e2d 0xe0f01c7ffff803fb 0x0e0f01c7ffff803f

def z852 : W := mkw 0xd7ee9ec7e3cdb784 0xbd7ee9ec7e3cdb78 0xc0c01c4fe3800382 0x0c0c01c4fe380038

def z853 : W := mkw 0x00480e002585b5b2 0x000480e002585b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z854 : W := mkw 0xffffbbfeda400000 0x1ffffbbfeda40000 0xe2fffffffc000007 0xfe2fffffffc00000

def z855 : W := mkw 0xc5ea1e2813c49000 0x1c5ea1e2813c4900 0x20c01c301f800002 0x020c01c301f80000

def z856 : W := mkw 0x3a0480fff80927e4 0xe3a0480fff80927e 0xe000007ffc0003f8 0x0e000007ffc0003f

def z857 : W := mkw 0x00000e806d85b5b2 0x000000e806d85b5b 0x7fc03ff0ff87fffe 0x37fc03ff0ff87fff

def z858 : W := mkw 0xc5fb7f0293f6d801 0x9c5fb7f0293f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z859 : W := mkw 0x00116f0000b2d800 0x000116f0000b2d80 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z860 : W := mkw 0x84113f82fc90fc93 0x984113f82fc90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z861 : W := mkw 0x3e5fbbd6d8000000 0x03e5fbbd6d800000 0xe23fffcffc000005 0xfe23fffcffc00000

def z862 : W := mkw 0x020480c560092780 0x2020480c56009278 0xc000004fe0000380 0x0c000004fe000038

def z863 : W := mkw 0xedfb7f2813f6d800 0x1edfb7f2813f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z864 : W := mkw 0x3effbbfed8104000 0x03effbbfed810400 0xf7fffffffc78e007 0xff7fffffffc78e00

def z865 : W := mkw 0x0a4e8ed46d85b5b2 0x00a4e8ed46d85b5b 0x7fcffff0ff87fffe 0xf7fcffff0ff87fff

def z866 : W := mkw 0xfb04c4fedbf6d800 0x1fb04c4fedbf6d80 0xfd00007ffffffc00 0x0fd00007ffffffc0

def z867 : W := mkw 0x1215b1c6d0000000 0x01215b1c6d000000 0xe23fffcffc000005 0xfe23fffcffc00000

def z868 : W := mkw 0xedfb7f381bf6d860 0x5edfb7f381bf6d86 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z869 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0x9fffe3ff03ffffff 0xf9fffe3ff03fffff

def z870 : W := mkw 0x7fb3f12f927a4a44 0xe7fb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z871 : W := mkw 0x1215e1c7e43b6f94 0xa1215e1c7e43b6f9 0xff3fe3fffc7ffffd 0xfff3fe3fffc7ffff

def z872 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0xfffffffffc7fff87 0xffffffffffc7fff8

def z873 : W := mkw 0x4beeca7d036f1360 0x64beeca7d036f136 0x9bffc3ff03ff1fff 0xd9bffc3ff03ff1ff

def z874 : W := mkw 0x81b0342b96c88251 0x081b0342b96c8825 0xf3f03c7ffff803ff 0x2f3f03c7ffff803f

def z875 : W := mkw 0xc5fb7f0293f6d800 0x1c5fb7f0293f6d80 0x7fffff80fffffc07 0xf7fffff80fffffc0

def z876 : W := mkw 0x8100042bb6d8e2d1 0x88100042bb6d8e2d 0xf7c03c7ffff8e3fe 0x2f7c03c7ffff8e3f

def z877 : W := mkw 0x3effbbfed9041022 0x03effbbfed904102 0xe2fffffffc000007 0xfe2fffffffc00000

def z878 : W := mkw 0x04b3312a90000000 0x004b3312a9000000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z879 : W := mkw 0x81a0142bb6c8a2d1 0x881a0142bb6c8a2d 0xf3f01c7ffff803ff 0x0f3f01c7ffff803f

def z880 : W := mkw 0x4beac03d036f0360 0x64beac03d036f036 0x99f3c03f03ff03fb 0x499f3c03f03ff03f

def z881 : W := mkw 0x01b0302bb25862c0 0x801b0302bb25862c 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z882 : W := mkw 0x81b1712b927a4a41 0x881b1712b927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z883 : W := mkw 0x0215e14400324800 0x00215e1440032480 0x9f3fe3cf007ffc05 0xf9f3fe3cf007ffc0

def z884 : W := mkw 0x84597f0001b6d800 0x184597f0001b6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z885 : W := mkw 0xadea1e381fc49073 0x0adea1e381fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z886 : W := mkw 0x000404d06c81a5b2 0x0000404d06c81a5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z887 : W := mkw 0x7effbbfed9041000 0x17effbbfed904100 0xe2fffffffc000007 0xfe2fffffffc00000

def z888 : W := mkw 0x90113502b490e895 0x890113502b490e89 0x64003c00fc00e000 0x264003c00fc00e00

def z889 : W := mkw 0x16ffbbeed0000000 0x016ffbbeed000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z890 : W := mkw 0x3effbbfed9050120 0x03effbbfed905012 0xeafffffffc070007 0xfeafffffffc07000

def z891 : W := mkw 0xc5fb7b0003765800 0x1c5fb7b000376580 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z892 : W := mkw 0xb4113f82fc90f891 0x9b4113f82fc90f89 0x64003f80fc00fc00 0x364003f80fc00fc0

def z893 : W := mkw 0xc1596f0003f6d800 0x1c1596f0003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z894 : W := mkw 0x8100440126faead1 0x88100440126faead 0x1d00000003fffff8 0x01d00000003fffff

def z895 : W := mkw 0x1215e1d7e83b6fa6 0xa1215e1d7e83b6fa 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z896 : W := mkw 0x3eef9bfed8000000 0x03eef9bfed800000 0xe0cfdffffc000002 0xde0cfdffffc00000

def z897 : W := mkw 0x3e5fbbfed8000000 0x03e5fbbfed800000 0xe00ffffffc000000 0xfe00ffffffc00000

def z898 : W := mkw 0x004c0ed049859120 0x0004c0ed04985912 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z899 : W := mkw 0x4bee8efd6fcdb7f2 0x64bee8efd6fcdb7f 0xe0c01c7fff8003fa 0x0e0c01c7fff8003f

def z900 : W := mkw 0x0afebafed8000000 0x00afebafed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z901 : W := mkw 0xedea1e381fc49051 0x1edea1e381fc4905 0x20c01c301f80007a 0x020c01c301f80007

def z902 : W := mkw 0x01ea002902480240 0x001ea00290248024 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z903 : W := mkw 0xcdea1e3817c49071 0x5cdea1e3817c4907 0x20c01c301f80007a 0x020c01c301f80007

def z904 : W := mkw 0x9215f1c7f03b6f85 0xa9215f1c7f03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z905 : W := mkw 0x0215e145203b6f84 0xa0215e145203b6f8 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z906 : W := mkw 0x3a0480fffc0927f2 0x63a0480fffc0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z907 : W := mkw 0x4beec07d036f0f64 0x64beec07d036f0f6 0x9bffc07f03ff1fff 0xc9bffc07f03ff1ff

def z908 : W := mkw 0x1affb1fed0000000 0x01affb1fed000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z909 : W := mkw 0x45fb6b0003765800 0x145fb6b000376580 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z910 : W := mkw 0x01b1610002724800 0x001b161000272480 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z911 : W := mkw 0x3fffbbfeda400000 0x03fffbbfeda40000 0xf3fffffffff80007 0xff3fffffffff8000

def z912 : W := mkw 0x124c8ed7ed8db7b6 0xa124c8ed7ed8db7b 0xe0c01c7fff8003fa 0x0e0c01c7fff8003f

def z913 : W := mkw 0x365dbbd6d8000000 0x0365dbbd6d800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z914 : W := mkw 0x1215e1c7e43b6fb6 0xa1215e1c7e43b6fb 0xdf3fe3cfe07ffffd 0xfdf3fe3cfe07ffff

def z915 : W := mkw 0x4beac02d036e0240 0x64beac02d036e024 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z916 : W := mkw 0xc5fb7f2813f6d841 0x1c5fb7f2813f6d84 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z917 : W := mkw 0x6dea1e381fc49072 0x46dea1e381fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z918 : W := mkw 0xc9b2342bb6d8e2d1 0xcc9b2342bb6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z919 : W := mkw 0x0000400000220000 0x0000040000022000 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z920 : W := mkw 0x0effbb7e90000000 0x00effbb7e9000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z921 : W := mkw 0x4beac03d036e0260 0x64beac03d036e026 0x93f3c07f03f803ff 0x493f3c07f03f803f

def z922 : W := mkw 0x4beecafd4b6f0360 0x64beecafd4b6f036 0x9bffc3ff03ff03ff 0xd9bffc3ff03ff03f

def z923 : W := mkw 0x01b0342bb6c8a2d0 0x001b0342bb6c8a2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z924 : W := mkw 0x0011650000b2c800 0x00011650000b2c80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z925 : W := mkw 0x4300c005036f0360 0x64300c005036f036 0x9933c00f03ff03f9 0x49933c00f03ff03f

def z926 : W := mkw 0x1215e1c7c03a4a04 0xa1215e1c7c03a4a0 0xdf3fe3cfe07ffc05 0xfdf3fe3cfe07ffc0

def z927 : W := mkw 0xc100440127ffeff5 0xec100440127ffeff 0x1d00000003fffff8 0x01d00000003fffff

def z928 : W := mkw 0xc5ea1e381fc49073 0x1c5ea1e381fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z929 : W := mkw 0x320480c7f8092784 0xa320480c7f809278 0xe000004ffc000380 0x0e000004ffc00038

def z930 : W := mkw 0x43eec055036f0320 0x243eec055036f032 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z931 : W := mkw 0x120480d7e8092784 0xa120480d7e809278 0xe000007ffc000380 0x0e000007ffc00038

def z932 : W := mkw 0xc100440127fffff2 0x7c100440127fffff 0x1d00000003fffff8 0x01d00000003fffff

def z933 : W := mkw 0x81fc3afbdb5d5763 0x881fc3afbdb5d576 0x883c038f007f1c01 0x9883c038f007f1c0

def z934 : W := mkw 0xc5fb7f100bf6d822 0x1c5fb7f100bf6d82 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z935 : W := mkw 0x1215e1c7e43b6fd5 0xa1215e1c7e43b6fd 0xdf3fe3cfe07ffffd 0xfdf3fe3cfe07ffff

def z936 : W := mkw 0xc5fb7f1003f6d820 0x1c5fb7f1003f6d82 0x1fffffb003fffc7f 0xf1fffffb003fffc7

def z937 : W := mkw 0xc5fb7f0007f6d851 0x1c5fb7f0007f6d85 0x1fffff8003fffc7f 0xf1fffff8003fffc7

def z938 : W := mkw 0x0a4c8ed46d85b5b2 0x60a4c8ed46d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z939 : W := mkw 0x81b1352bb6d8e2d1 0x881b1352bb6d8e2d 0xf7fffffffff8e3ff 0xff7fffffffff8e3f

def z940 : W := mkw 0xc5b3750003f6d800 0x1c5b3750003f6d80 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z941 : W := mkw 0x3effbbfed8104800 0x03effbbfed810480 0xe6fffffffc00fc07 0xfe6fffffffc00fc0

def z942 : W := mkw 0xc5fb7f2a93f6d800 0x1c5fb7f2a93f6d80 0x9fffff8f03fffc07 0xf9fffff8f03fffc0

def z943 : W := mkw 0x000004012488a290 0x0000004012488a29 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z944 : W := mkw 0x120480c560092784 0xa120480c56009278 0x0000000000000380 0x0000000000000038

def z945 : W := mkw 0x0211e105003a4a00 0x20211e105003a4a0 0x9f3fe38f007ffc05 0xf9f3fe38f007ffc0

def z946 : W := mkw 0x0beec07d026b0340 0x20beec07d026b034 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z947 : W := mkw 0x12b4b0eff0092784 0xa12b4b0eff009278 0xe2f03c7ffc000387 0x2e2f03c7ffc00038

def z948 : W := mkw 0xcbeed07d136f0361 0x6cbeed07d136f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z949 : W := mkw 0x00480e906d85b5b2 0x000480e906d85b5b 0x7dc03fb0ff87fffa 0x37dc03fb0ff87fff

def z950 : W := mkw 0x4bee807d034c0260 0x44bee807d034c026 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z951 : W := mkw 0x1215e1c6c0334d04 0x21215e1c6c0334d0 0xdf3fe3cfe07ffc05 0xfdf3fe3cfe07ffc0

def z952 : W := mkw 0x0010242bb498e2d1 0x80010242bb498e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z953 : W := mkw 0x0059610001364800 0x0005961000136480 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z954 : W := mkw 0x44fb7b0001365800 0x144fb7b000136580 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z955 : W := mkw 0x4ba6c07d036f0360 0x64ba6c07d036f036 0x9933c07f03ff03f9 0x49933c07f03ff03f

def z956 : W := mkw 0x3effbbfed8010522 0x03effbbfed801052 0xe2fffffffc000007 0xfe2fffffffc00000

def z957 : W := mkw 0x4100440127efa3f0 0x64100440127efa3f 0x1d00000003ffe3f8 0x01d00000003ffe3f

def z958 : W := mkw 0x3effbbfed8010504 0x23effbbfed801050 0xe2fffffffc000007 0xfe2fffffffc00000

def z959 : W := mkw 0x0bee807d02490360 0x60bee807d0249036 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z960 : W := mkw 0x90113582f490e091 0x890113582f490e09 0x64003f80fc00e000 0x364003f80fc00e00

def z961 : W := mkw 0x04116b0000325800 0x104116b000032580 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z962 : W := mkw 0x2cfb7b3818324800 0x02cfb7b381832480 0x3fffffb01c7ffc07 0xf3fffffb01c7ffc0

def z963 : W := mkw 0x8000440124bbef95 0xa8000440124bbef9 0x1d000000007fff80 0x01d000000007fff8

def z964 : W := mkw 0x81b0342bb6d8fad1 0x981b0342bb6d8fad 0xf7f03c7ffff8ffff 0x2f7f03c7ffff8fff

def z965 : W := mkw 0x1a15e1d7e03b6fa4 0xe1a15e1d7e03b6fa 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z966 : W := mkw 0x4ba2c02d036f0360 0x64ba2c02d036f036 0x9bf3c07f03ff03ff 0x49bf3c07f03ff03f

def z967 : W := mkw 0xc9ea1e381fc49073 0x4c9ea1e381fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z968 : W := mkw 0x03a4806d02480240 0x003a4806d0248024 0x93ffc07f03f803ff 0xc93ffc07f03f803f

def z969 : W := mkw 0x00b1712a90324800 0x000b1712a9032480 0xfffffffffc7ffc07 0xffffffffffc7ffc0

def z970 : W := mkw 0x4100440127fffff6 0xe4100440127fffff 0x1d00000003fffff8 0x01d00000003fffff

def z971 : W := mkw 0x4a4ecad449270120 0x64a4ecad44927012 0x080fc38000070000 0xd080fc3800007000

def z972 : W := mkw 0x93a494eff6c9a7d5 0xa93a494eff6c9a7d 0xe0c01c7fff8003fa 0x0e0c01c7fff8003f

def z973 : W := mkw 0x4beec0fd436f0760 0x64beec0fd436f076 0x9bffc3ff03ff1fff 0xd9bffc3ff03ff1ff

def z974 : W := mkw 0x6feedafd5b6f0360 0x66feedafd5b6f036 0xfbffffffffff03ff 0xffbffffffffff03f

def z975 : W := mkw 0xc5fb7f0017f6d811 0x1c5fb7f0017f6d81 0x3fffff801ffffc07 0xf3fffff801ffffc0

def z976 : W := mkw 0xc5fb7f100bf6d800 0x1c5fb7f100bf6d80 0x3fffffb01ffffc07 0xf3fffffb01ffffc0

def z977 : W := mkw 0x0aee807c00000000 0x00aee807c0000000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z978 : W := mkw 0xc1ea4e0003f6d800 0x1c1ea4e0003f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z979 : W := mkw 0x405b610001364800 0x0405b61000136480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z980 : W := mkw 0xadb2342bb6d8e2d1 0x8adb2342bb6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z981 : W := mkw 0x2c4e0ed06d85b5b2 0x02c4e0ed06d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z982 : W := mkw 0x81a0142bb6d8e2d1 0x881a0142bb6d8e2d 0xf5c01c7ffff8e3fa 0x0f5c01c7ffff8e3f

def z983 : W := mkw 0x004c0ed06c81a590 0x0004c0ed06c81a59 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z984 : W := mkw 0x8100440126fbe3d1 0xa8100440126fbe3d 0x1d00000003ffe3f8 0x01d00000003ffe3f

def z985 : W := mkw 0x36b5bbeed8000000 0x036b5bbeed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z986 : W := mkw 0x1affabfec8000000 0x01affabfec800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z987 : W := mkw 0x3611bb86d8000000 0x03611bb86d800000 0xe033ff8ffc000001 0x7e033ff8ffc00000

def z988 : W := mkw 0x81b0302b92584241 0x881b0302b9258424 0xf3f03c7ffff803ff 0x2f3f03c7ffff803f

def z989 : W := mkw 0x1215e1c7c03b4b00 0x21215e1c7c03b4b0 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z990 : W := mkw 0x004c0ed06d84b090 0x0004c0ed06d84b09 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z991 : W := mkw 0x1215e147803b4b04 0xa1215e147803b4b0 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z992 : W := mkw 0x41b3610002724800 0x041b361000272480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z993 : W := mkw 0x5bee80ffe34d27e4 0xe5bee80ffe34d27e 0xc0c0007fe38003fa 0x0c0c0007fe38003f

def z994 : W := mkw 0x1214a0c7e0092784 0xa1214a0c7e009278 0xc230204fe0000385 0x2c230204fe000038

def z995 : W := mkw 0xcdfb7f2803f6d840 0x5cdfb7f2803f6d84 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z996 : W := mkw 0xc5b37f0002f2d800 0x1c5b37f0002f2d80 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z997 : W := mkw 0x04ff3bfad8000000 0x004ff3bfad800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z998 : W := mkw 0x7e4fcbd449271d22 0x17e4fcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z999 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0xcc3fe38fe07ffc01 0xfcc3fe38fe07ffc0

def z1000 : W := mkw 0x49ea4e380fe69072 0x449ea4e380fe6907 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1001 : W := mkw 0x000004002480a090 0x0000004002480a09 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1002 : W := mkw 0x3e4fcbd449271d26 0x23e4fcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z1003 : W := mkw 0x4e4fcbd449271d22 0x74e4fcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z1004 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x7ffffff0fffffc07 0xf7ffffff0fffffc0

def z1005 : W := mkw 0xc54b4f0003f6d800 0x1c54b4f0003f6d80 0x1fcfff8003fffc06 0xf1fcfff8003fffc0

def z1006 : W := mkw 0x3eb3bbaed8000000 0x03eb3bbaed800000 0xe2f3fffffc000007 0x7e2f3fffffc00000

def z1007 : W := mkw 0x02b4b06e90000000 0x002b4b06e9000000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z1008 : W := mkw 0x0effbbfc48000000 0x00effbbfc4800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1009 : W := mkw 0x120480efe00927c4 0xa120480efe00927c 0xc000007fe00003f8 0x0c000007fe00003f

def z1010 : W := mkw 0x2efeba7e98000000 0x02efeba7e9800000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z1011 : W := mkw 0x3a15e1d7e83b6f84 0xa3a15e1d7e83b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1012 : W := mkw 0x1a0480ffec0927f6 0xe1a0480ffec0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z1013 : W := mkw 0xc5ea5e0003e69000 0x1c5ea5e0003e6900 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1014 : W := mkw 0x444b4b2bb52e3ad1 0x9444b4b2bb52e3ad 0xe80fc3fffc071ff8 0xde80fc3fffc071ff

def z1015 : W := mkw 0xc5fb710003764800 0x1c5fb71000376480 0x1fffe38003fffc07 0xf1fffe38003fffc0

def z1016 : W := mkw 0x4beecafd4b6f1762 0x64beecafd4b6f176 0xfbffffffffff1fff 0xffbffffffffff1ff

def z1017 : W := mkw 0x8100440127fffff7 0xa8100440127fffff 0x1d00000003fffff8 0x01d00000003fffff

def z1018 : W := mkw 0x3a0480fffc0927f3 0x83a0480fffc0927f 0xe000007ffc0003f8 0x0e000007ffc0003f

def z1019 : W := mkw 0x3effb17e90000000 0x03effb17e9000000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z1020 : W := mkw 0x49fb613803764860 0x449fb61380376486 0x1fffe3b003fffc7f 0xf1fffe3b003fffc7

def z1021 : W := mkw 0x81b0342926d8e2d0 0x081b0342926d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1022 : W := mkw 0x3a0480fffc0927d5 0xa3a0480fffc0927d 0xe000007ffc0003f8 0x0e000007ffc0003f

def z1023 : W := mkw 0x3a0480d7e8092784 0xa3a0480d7e809278 0xc000004fe0000380 0x0c000004fe000038

def z1024 : W := mkw 0xc5b2342bb6d8e2d1 0x9c5b2342bb6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1025 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0xfbfffc7fffff03ff 0xefbfffc7fffff03f

def z1026 : W := mkw 0xcfb3f12f927a4a41 0xfcfb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z1027 : W := mkw 0x4a4ec055012f0320 0x64a4ec055012f032 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1028 : W := mkw 0x1215f1c7f03b6f84 0xa1215f1c7f03b6f8 0xff3fffcffc7fff85 0xfff3fffcffc7fff8

def z1029 : W := mkw 0x01a0042bb6c8a2d1 0x801a0042bb6c8a2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1030 : W := mkw 0x434cc055036f0360 0x6434cc055036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1031 : W := mkw 0xd5fb7f0283f6d804 0x9d5fb7f0283f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1032 : W := mkw 0x4beec07d036f0360 0x64beec07d036f036 0x993fc00f03ff03f9 0xc993fc00f03ff03f

def z1033 : W := mkw 0x85fb3f0003d4d000 0x085fb3f0003d4d00 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1034 : W := mkw 0x3eee9afff8092784 0xa3eee9afff809278 0xe0c01c7ffc000382 0x0e0c01c7ffc00038

def z1035 : W := mkw 0x49ea0e3803c49060 0x449ea0e3803c4906 0x00c01c300380007a 0x000c01c300380007

def z1036 : W := mkw 0x0aeec07d012f0320 0x20aeec07d012f032 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1037 : W := mkw 0x3effbbfed8010120 0x63effbbfed801012 0xe2fffffffc000007 0xfe2fffffffc00000

def z1038 : W := mkw 0x020480d56c0927b2 0x2020480d56c0927b 0xe000007ffc0003f8 0x0e000007ffc0003f

def z1039 : W := mkw 0xcdea1e3803c49000 0x1cdea1e3803c4900 0x00c01c3003800002 0x000c01c300380000

def z1040 : W := mkw 0x4111610003764800 0x0411161000376480 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z1041 : W := mkw 0x3effbbfed9051522 0x03effbbfed905152 0xfbffffffff871fff 0xffbffffffff871ff

def z1042 : W := mkw 0x4beac02d036f0360 0x64beac02d036f036 0x9bffc00f03ff03ff 0xc9bffc00f03ff03f

def z1043 : W := mkw 0x43a4c06d036f0360 0x643a4c06d036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1044 : W := mkw 0x7effbbfed9040020 0x47effbbfed904002 0xe2fffffffc000007 0xfe2fffffffc00000

def z1045 : W := mkw 0x85b3352bb6d8e2d1 0x885b3352bb6d8e2d 0xf7f3fc7ffff8e3ff 0x6f7f3fc7ffff8e3f

def z1046 : W := mkw 0x00040ec06c81b592 0x000040ec06c81b59 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1047 : W := mkw 0xc100440127fee2d1 0x8c100440127fee2d 0x1d00000003ffe3f8 0x01d00000003ffe3f

def z1048 : W := mkw 0x1215abc6c8000000 0x01215abc6c800000 0xe23fffcffc000005 0xfe23fffcffc00000

def z1049 : W := mkw 0x7e4fcbd449271920 0x77e4fcbd44927192 0x080fc38000071c00 0xd080fc38000071c0

def z1050 : W := mkw 0x3afeb0fed8000000 0x03afeb0fed800000 0xe2fffc7ffc000007 0xee2fffc7ffc00000

def z1051 : W := mkw 0x00480e806d84b492 0x000480e806d84b49 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1052 : W := mkw 0x1215e1c7f43b6f95 0xa1215e1c7f43b6f9 0xff3fe3cffc7fff85 0xfff3fe3cffc7fff8

def z1053 : W := mkw 0xcfeed07d036f0360 0x7cfeed07d036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1054 : W := mkw 0x3eb7bbeed8000000 0x03eb7bbeed800000 0xe23fffcffc000005 0xfe23fffcffc00000

def z1055 : W := mkw 0x7e4fcbd449271522 0x67e4fcbd44927152 0x080fc38000071c00 0xd080fc38000071c0

def z1056 : W := mkw 0x3a4c8ed46d85b5b2 0x03a4c8ed46d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1057 : W := mkw 0x00116103803a4a00 0x800116103803a4a0 0x9f3fe38f007ffc05 0xf9f3fe38f007ffc0

def z1058 : W := mkw 0x0001410000324800 0x0000141000032480 0x1d0fc380007ffc00 0xd1d0fc380007ffc0

def z1059 : W := mkw 0x4b04c07d036f0360 0x64b04c07d036f036 0x9b3fc07f03ff03fd 0xc9b3fc07f03ff03f

def z1060 : W := mkw 0x81b0342ab6d0e090 0x081b0342ab6d0e09 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1061 : W := mkw 0x43eec06d036f0340 0x243eec06d036f034 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1062 : W := mkw 0x444b4b0001365800 0x1444b4b000136580 0x1d0fc380007ffc00 0xd1d0fc380007ffc0

def z1063 : W := mkw 0xc100440127fffbf1 0xfc100440127fffbf 0x1d00000003fffff8 0x01d00000003fffff

def z1064 : W := mkw 0x03ecc07d036f0360 0x203ecc07d036f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1065 : W := mkw 0xedea1e381fc49032 0x1edea1e381fc4903 0x20c01c301f80007a 0x020c01c301f80007

def z1066 : W := mkw 0x1215e1d7e03b6fa4 0xa1215e1d7e03b6fa 0xdf3fe3ffe07ffffd 0xfdf3fe3ffe07ffff

def z1067 : W := mkw 0xc100440127fff7f3 0xec100440127fff7f 0x1d00000003fffff8 0x01d00000003fffff

def z1068 : W := mkw 0x01b0242ba6d8e2d0 0x801b0242ba6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1069 : W := mkw 0xc5fb7b0002724800 0x1c5fb7b000272480 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z1070 : W := mkw 0x85b17f0002f2d800 0x185b17f0002f2d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1071 : W := mkw 0x004c04d06585a5b0 0x0004c04d06585a5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1072 : W := mkw 0x49ea4039036e0260 0x449ea4039036e026 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1073 : W := mkw 0xc5fb7f2803f6d800 0x1c5fb7f2803f6d80 0x9fffffff03fffc07 0xf9fffffff03fffc0

def z1074 : W := mkw 0x414c4ad14b6f0360 0x6414c4ad14b6f036 0x7bcc3ff0ffff03fe 0xb7bcc3ff0ffff03f

def z1075 : W := mkw 0x0000440124bbff96 0xa0000440124bbff9 0x1d000000007fff80 0x01d000000007fff8

def z1076 : W := mkw 0xedfb7f3a9bf6d800 0x1edfb7f3a9bf6d80 0xfffffffffffffc07 0xffffffffffffffc0

def z1077 : W := mkw 0x45eb4f0003e69800 0x145eb4f0003e6980 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1078 : W := mkw 0x3effbbfed8001800 0x13effbbfed800180 0xe2fffffffc001c07 0xfe2fffffffc001c0

def z1079 : W := mkw 0xbeffbbfed8104001 0x8beffbbfed810400 0xe2fffffffc000007 0xfe2fffffffc00000

def z1080 : W := mkw 0x6feeca7d0b6f0360 0x66feeca7d0b6f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1081 : W := mkw 0x2eee9afc58000000 0x02eee9afc5800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1082 : W := mkw 0x120480c7e4092794 0xa120480c7e409279 0xe000007ffc0003f8 0x0e000007ffc0003f

def z1083 : W := mkw 0x445b6f0001b6d800 0x1445b6f0001b6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1084 : W := mkw 0xc5fb7f2803f6d840 0x1c5fb7f2803f6d84 0x1fffffb003fffc7f 0xf1fffffb003fffc7

def z1085 : W := mkw 0x0011650001b6d800 0x00011650001b6d80 0x1f3fe38003fffc05 0xf1f3fe38003fffc0

def z1086 : W := mkw 0x0215e147a03b6b80 0xa0215e147a03b6b8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1087 : W := mkw 0x1215a1c6c0000000 0x01215a1c6c000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1088 : W := mkw 0x3effbbfed9041000 0x03effbbfed904100 0xeafffffffc071c07 0xfeafffffffc071c0

def z1089 : W := mkw 0xc5eb5f0003f6d800 0x1c5eb5f0003f6d80 0x1dcfdf8003fffc02 0xd1dcfdf8003fffc0

def z1090 : W := mkw 0x3eb3b12e90000000 0x03eb3b12e9000000 0xe033fc0ffc000001 0x6e033fc0ffc00000

def z1091 : W := mkw 0x00596f100db6d832 0x000596f100db6d83 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1092 : W := mkw 0x1215e1c7ec3b6f96 0xa1215e1c7ec3b6f9 0xff3fe3cffc7fff85 0xfff3fe3cffc7fff8

def z1093 : W := mkw 0x444e0ed06d85b5b2 0x1444e0ed06d85b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1094 : W := mkw 0xc5fb7f0007f6d832 0x1c5fb7f0007f6d83 0x1fffff8003fffc7f 0xf1fffff8003fffc7

def z1095 : W := mkw 0x12b1b12e90000000 0x012b1b12e9000000 0xe2f3fc7ffc000007 0x6e2f3fc7ffc00000

def z1096 : W := mkw 0x43eec045036f0360 0x643eec045036f036 0x9bffc04f03ff03ff 0xc9bffc04f03ff03f

def z1097 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0xf3ffffffff8003ff 0xff3ffffffff8003f

def z1098 : W := mkw 0x0204c045002b0300 0x20204c045002b030 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1099 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0xfffffffffc07fc07 0xffffffffffc07fc0

def z1100 : W := mkw 0x8100440126faead5 0xa8100440126faead 0x1500000003f8e3f8 0x01500000003f8e3f

def z1101 : W := mkw 0x00b1312a90000000 0x000b1312a9000000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1102 : W := mkw 0x7beec0fd4b6f0360 0x67beec0fd4b6f036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1103 : W := mkw 0xbfffbbfeda400041 0x0bfffbbfeda40004 0xe2fffffffc000007 0xfe2fffffffc00000

def z1104 : W := mkw 0x3a5dabfed8000000 0x03a5dabfed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1105 : W := mkw 0xc5ea1e2813c49041 0x1c5ea1e2813c4904 0x00c01c0003800002 0x000c01c000380000

def z1106 : W := mkw 0x4b4ec055036f0360 0x64b4ec055036f036 0x9b3fc04f03ff03fd 0xc9b3fc04f03ff03f

def z1107 : W := mkw 0x94113f82f490fc95 0x994113f82f490fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z1108 : W := mkw 0x04fb7f0001b6d800 0x004fb7f0001b6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1109 : W := mkw 0xdbb3f12f927a4a45 0xedbb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

def z1110 : W := mkw 0x01a04029026a0240 0x001a04029026a024 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1111 : W := mkw 0xc5b3750002f2c800 0x1c5b3750002f2c80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1112 : W := mkw 0x3a0480eff0092784 0xa3a0480eff009278 0xc000004fe0000380 0x0c000004fe000038

def z1113 : W := mkw 0x5a4fcbd449271d26 0x65a4fcbd449271d2 0x080fc38000071c00 0xd080fc38000071c0

def z1114 : W := mkw 0x94113f82ec90fc96 0x994113f82ec90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z1115 : W := mkw 0x120480d7e80927a6 0xa120480d7e80927a 0xc000004fe0000380 0x0c000004fe000038

def z1116 : W := mkw 0x4ba6c06d036f0360 0x64ba6c06d036f036 0x9b3fc04f03ff03fd 0xc9b3fc04f03ff03f

def z1117 : W := mkw 0x3e5fabd6c8000000 0x03e5fabd6c800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1118 : W := mkw 0xf5fb7f0293f6d800 0x1f5fb7f0293f6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1119 : W := mkw 0x0214e0c7e03b6780 0xa0214e0c7e03b678 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1120 : W := mkw 0x7fffbbfedb440000 0x07fffbbfedb44000 0xe2ffffffff800007 0xfe2ffffffff80000

def z1121 : W := mkw 0x81b03403a6d8e290 0x881b03403a6d8e29 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1122 : W := mkw 0xc5fb7f2813f6d800 0x1c5fb7f2813f6d80 0x3fffffb01ffffc07 0xf3fffffb01ffffc0

def z1123 : W := mkw 0x7fffbbfedb450160 0x47fffbbfedb45016 0xfbffffffff8703ff 0xffbffffffff8703f

def z1124 : W := mkw 0x85b1352bb6d8ead1 0x985b1352bb6d8ead 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1125 : W := mkw 0x8011650000b2d800 0x18011650000b2d80 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z1126 : W := mkw 0x120480eff0092784 0xa120480eff009278 0xe000007ffc000380 0x0e000007ffc00038

def z1127 : W := mkw 0x120480c7e40927b6 0xa120480c7e40927b 0xc000004fe00003f8 0x0c000004fe00003f

def z1128 : W := mkw 0x81a0042926d8e2d1 0x881a0042926d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1129 : W := mkw 0x004c0ad0690525a0 0x0004c0ad0690525a 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1130 : W := mkw 0x000404c06585b5b2 0x0000404c06585b5b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1131 : W := mkw 0x00116101003a4a00 0x000116101003a4a0 0x9f3fe3cf007fff85 0xf9f3fe3cf007fff8

def z1132 : W := mkw 0xc5fb7f000ff6d812 0x1c5fb7f000ff6d81 0x3fffff801ffffc07 0xf3fffff801ffffc0

def z1133 : W := mkw 0x1211e107a03a6a84 0xa1211e107a03a6a8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1134 : W := mkw 0xc5fb7f0003f6d860 0x5c5fb7f0003f6d86 0x1fffff8003fffc7f 0xf1fffff8003fffc7

def z1135 : W := mkw 0x1215e1c7e03b6fe4 0xe1215e1c7e03b6fe 0xdf3fe3cfe07ffffd 0xfdf3fe3cfe07ffff

def z1136 : W := mkw 0xc5fb7f0007f6d810 0x1c5fb7f0007f6d81 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1137 : W := mkw 0x00596b0000324800 0x000596b000032480 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z1138 : W := mkw 0x1204c0c7e02b2784 0xa1204c0c7e02b278 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1139 : W := mkw 0x3effbbfed8000060 0x43effbbfed800006 0xe2fffffffc00007f 0xfe2fffffffc00007

def z1140 : W := mkw 0x1215e1c7c03b4f04 0xa1215e1c7c03b4f0 0x9f3fe38f007ffc05 0xf9f3fe38f007ffc0

def z1141 : W := mkw 0x4beec07d036f1b60 0x74beec07d036f1b6 0x9bffc07f03ff1fff 0xc9bffc07f03ff1ff

def z1142 : W := mkw 0x120480c7e40927d5 0xa120480c7e40927d 0xc000004fe00003f8 0x0c000004fe00003f

def z1143 : W := mkw 0x3efbbbaed8000000 0x03efbbbaed800000 0xe2ffff8ffc000007 0xfe2ffff8ffc00000

def z1144 : W := mkw 0xc100440127fffff3 0x9c100440127fffff 0x1d00000003fffff8 0x01d00000003fffff

def z1145 : W := mkw 0xb4113f82fc90ec95 0x8b4113f82fc90ec9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z1146 : W := mkw 0x3ab5b1fed8000000 0x03ab5b1fed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1147 : W := mkw 0x1215e1c6e0336d80 0x01215e1c6e0336d8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1148 : W := mkw 0xb4113f82fc90fc92 0x1b4113f82fc90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z1149 : W := mkw 0x045b6b0000324800 0x0045b6b000032480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z1150 : W := mkw 0x45fb7f0003e69000 0x045fb7f0003e6900 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1151 : W := mkw 0x4ba2c02d026a0240 0x64ba2c02d026a024 0x9133c00f03f803f9 0x49133c00f03f803f

def z1152 : W := mkw 0x3eef8bfc48000000 0x03eef8bfc4800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1153 : W := mkw 0x0a0480fd600927e0 0x60a0480fd600927e 0xc000007fe00003f8 0x0c000007fe00003f

def z1154 : W := mkw 0x4beeca7d0b6f0360 0x64beeca7d0b6f036 0xbbffdc7f1fff03ff 0xcbbffdc7f1fff03f

def z1155 : W := mkw 0x3eb7bbfed8000000 0x03eb7bbfed800000 0xe033fffffc000001 0x7e033fffffc00000

def z1156 : W := mkw 0x004c0e502585b1b0 0x0004c0e502585b1b 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1157 : W := mkw 0x0204c0c5603b6f84 0xa0204c0c5603b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1158 : W := mkw 0x3effbbfed8000000 0x03effbbfed800000 0xe03fff8ffc000001 0xfe03fff8ffc00000

def z1159 : W := mkw 0x7fffbbfeda400040 0x47fffbbfeda40004 0xe2fffffffc000007 0xfe2fffffffc00000

def z1160 : W := mkw 0x12fdbbfed8000000 0x012fdbbfed800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1161 : W := mkw 0xc55b7f0003f6d800 0x1c55b7f0003f6d80 0x1d0fff8003fffc00 0xf1d0fff8003fffc0

def z1162 : W := mkw 0x4beec07d036f1762 0x64beec07d036f176 0x9bffc07f03ff1fff 0xc9bffc07f03ff1ff

def z1163 : W := mkw 0xe5fb7f001bf6d800 0x1e5fb7f001bf6d80 0x3fffff801ffffc07 0xf3fffff801ffffc0

def z1164 : W := mkw 0x0304c045026b0340 0x20304c045026b034 0x9b3fc04f03ff03fd 0xc9b3fc04f03ff03f

def z1165 : W := mkw 0x1215a1c7e0196f84 0xa1215a1c7e0196f8 0xc000004fe0000380 0x0c000004fe000038

def z1166 : W := mkw 0xc5eb4f0003f6d800 0x1c5eb4f0003f6d80 0x1fffc38003fffc07 0xd1fffc38003fffc0

def z1167 : W := mkw 0xb5b1352bb6d8e2d1 0x8b5b1352bb6d8e2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1168 : W := mkw 0xcdfb7f3803f6d800 0x1cdfb7f3803f6d80 0x1fffffb003fffc07 0xf1fffffb003fffc0

def z1169 : W := mkw 0x00596b0001365800 0x000596b000136580 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z1170 : W := mkw 0xc100440126fae2d1 0xec100440126fae2d 0x1500000003f8e3f8 0x01500000003f8e3f

def z1171 : W := mkw 0x16ffbbd6c8000000 0x016ffbbd6c800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1172 : W := mkw 0x45fb7b0003764800 0x045fb7b000376480 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1173 : W := mkw 0xedfb7f381ff6d851 0x1edfb7f381ff6d85 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1174 : W := mkw 0xcdfb7f3817f6d871 0x5cdfb7f3817f6d87 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1175 : W := mkw 0x00fb610000324800 0x000fb61000032480 0x1fffe380007ffc07 0xf1fffe380007ffc0

def z1176 : W := mkw 0x120480eff00927c5 0xa120480eff00927c 0xc000004fe0000380 0x0c000004fe000038

def z1177 : W := mkw 0xc5117f0003f6d800 0x1c5117f0003f6d80 0x1f3fff8003fffc05 0xf1f3fff8003fffc0

def z1178 : W := mkw 0x3fffbbfeda400040 0x03fffbbfeda40004 0xe2ffffffff80007f 0xfe2ffffffff80007

def z1179 : W := mkw 0x4beec0fd4b6f0360 0x64beec0fd4b6f036 0xfbffc07fffff03ff 0xcfbffc07fffff03f

def z1180 : W := mkw 0x9615f1c7e03b6f84 0xb9615f1c7e03b6f8 0xdf3fe3cfe07fff85 0xfdf3fe3cfe07fff8

def z1181 : W := mkw 0x81b1710002724800 0x081b171000272480 0x1f3fe380007ffc05 0xf1f3fe380007ffc0

def z1182 : W := mkw 0x024c8ad448000000 0x0024c8ad44800000 0xe2fffffffc000007 0xfe2fffffffc00000

def z1183 : W := mkw 0x4feeda7d036f0360 0x64feeda7d036f036 0x9bffdc7f03ff03ff 0xc9bffdc7f03ff03f

def z1184 : W := mkw 0x3effbbfed8010100 0x03effbbfed801010 0xfbfffffffc070387 0xffbfffffffc07038

def z1185 : W := mkw 0x0000440125afb7b2 0x20000440125afb7b 0x1d00000003fffff8 0x01d00000003fffff

def z1186 : W := mkw 0xedfb7f381ff6d832 0x1edfb7f381ff6d83 0x3fffffb01ffffc7f 0xf3fffffb01ffffc7

def z1187 : W := mkw 0xcdea1e380fc49072 0x5cdea1e380fc4907 0x20c01c301f80007a 0x020c01c301f80007

def z1188 : W := mkw 0xc5fb7f0003f6d800 0x1c5fb7f0003f6d80 0x1d3fc38003fffc01 0xd1d3fc38003fffc0

def z1189 : W := mkw 0x1a0480ffe0092784 0xa1a0480ffe009278 0xc000007fe0000380 0x0c000007fe000038

def z1190 : W := mkw 0x01b0302bb64822d1 0x801b0302bb64822d 0xf3f03c7ffff803ff 0x2f3f03c7ffff803f

def z1191 : W := mkw 0x1215e1c7e03b6f84 0xa1215e1c7e03b6f8 0x9d3fc38f007fff81 0xd9d3fc38f007fff8

def z1192 : W := mkw 0x84fb7f0000b2d800 0x184fb7f0000b2d80 0x1fffff80007ffc07 0xf1fffff80007ffc0

def z1193 : W := mkw 0x81b0342bb6d8eed5 0x881b0342bb6d8eed 0xf7f03c7ffff8ffff 0x2f7f03c7ffff8fff

def z1194 : W := mkw 0x8011750000b2c800 0x08011750000b2c80 0x1f3fff80007ffc05 0xf1f3fff80007ffc0

def z1195 : W := mkw 0x3effbbfed8000c04 0x03effbbfed8000c0 0xe2fffffffc001c07 0xfe2fffffffc001c0

def z1196 : W := mkw 0x81a0142936c8a2d1 0x081a0142936c8a2d 0xf7f03c7ffff8e3ff 0x2f7f03c7ffff8e3f

def z1197 : W := mkw 0x3effbbfed8010120 0x03effbbfed801012 0xe2fffffffc0003ff 0xfe2fffffffc0003f

def z1198 : W := mkw 0x3e4f8bfed8000000 0x03e4f8bfed800000 0xe2cffffffc000006 0xfe2cffffffc00000

def z1199 : W := mkw 0x0000440124bbef94 0xa0000440124bbef9 0x1d00000003fffff8 0x01d00000003fffff

def z1200 : W := mkw 0x36ffbbc6d8000000 0x036ffbbc6d800000 0xe2ffffcffc000007 0xfe2ffffcffc00000

def z1201 : W := mkw 0x4beec0fd4b6f0762 0x64beec0fd4b6f076 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1202 : W := mkw 0x1215e1c6e0326c84 0x81215e1c6e0326c8 0xdf3fe3cfe07ffc05 0xfdf3fe3cfe07ffc0

def z1203 : W := mkw 0x004c0ec06585b590 0x0004c0ec06585b59 0x7fcc3ff0ff87fffe 0xb7fcc3ff0ff87fff

def z1204 : W := mkw 0x34113f82fc90fc96 0x834113f82fc90fc9 0x64003f80fc00fc00 0x364003f80fc00fc0

def z1205 : W := mkw 0xc100440127ffffb6 0xbc100440127ffffb 0x1d00000003fffff8 0x01d00000003fffff

def z1206 : W := mkw 0x0bee807d034d0360 0x00bee807d034d036 0x9bffc07f03ff03ff 0xc9bffc07f03ff03f

def z1207 : W := mkw 0xedfb7f100bf6d800 0x1edfb7f100bf6d80 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1208 : W := mkw 0x6beec07d1b6f0360 0x66beec07d1b6f036 0xbbffc07f1fff03ff 0xcbbffc07f1fff03f

def z1209 : W := mkw 0xcdfb7f1003f6d820 0x5cdfb7f1003f6d82 0x1fffff8003fffc07 0xf1fffff8003fffc0

def z1210 : W := mkw 0xffb3f12f927a4a41 0x9ffb3f12f927a4a4 0x8033c00f00780001 0x48033c00f0078000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z8,z6])],[(0,[z0,z2,z3,z4,z5,z9,z6]),(0,[z0,z2,z3,z4,z5,z10,z6]),(0,[z11,z0,z2,z3,z4,z5,z6]),(0,[z0,z12,z13,z3,z4,z5,z6]),(0,[z0,z2,z3,z14,z4,z5,z15])],[(0,[z0,z16,z2,z3,z4,z5,z6]),(0,[z0,z2,z17,z3,z18,z4,z5]),(0,[z0,z2,z3,z19,z4,z5,z6]),(0,[z0,z2,z20,z3,z4,z5,z6]),(0,[z0,z21,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z0,z2,z22,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z23,z5,z6]),(1,[z24,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z25,z26])],[(1,[z27,z0,z28,z3,z4,z5]),(0,[z0,z2,z29,z3,z4,z5,z6]),(1,[z0,z30,z3,z4,z31,z6]),(0,[z27,z0,z2,z32,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z6,z33]),(0,[z0,z2,z3,z4,z34,z5,z6]),(0,[z0,z35,z2,z4,z36,z5,z6]),(0,[z0,z2,z37,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z38]),(0,[z0,z2,z3,z4,z5,z6,z39])],[(0,[z40,z0,z2,z28,z3,z4,z6]),(1,[z0,z41,z2,z4,z5,z6]),(0,[z27,z42,z0,z2,z3,z4,z5]),(0,[z27,z0,z2,z3,z4,z36,z5]),(0,[z0,z2,z3,z43,z4,z44,z5])],[(0,[z45,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z46,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z47,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z6]),(0,[z49,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z51,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z53,z5,z6]),(0,[z0,z54,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z55,z5,z6])]],
   [[(0,[z0,z7,z2,z3,z56,z5,z6]),(0,[z57,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z58,z5,z6]),(0,[z0,z2,z59,z3,z4,z5,z6]),(0,[z60,z0,z2,z3,z4,z5,z6])],[(0,[z61,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z62,z5,z6])],[(0,[z63,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z64,z6]),(0,[z0,z50,z2,z3,z4,z5,z65]),(0,[z0,z66,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z67,z4,z5,z6]),(0,[z27,z0,z2,z3,z14,z4,z5]),(0,[z68,z0,z2,z3,z4,z5,z6]),(0,[z69,z0,z2,z3,z4,z5,z6]),(0,[z70,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z71,z3,z4,z5,z6]),(0,[z0,z72,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z73,z6])],[(0,[z0,z2,z3,z4,z5,z6,z74]),(0,[z0,z2,z75,z3,z8,z5,z6])],[(1,[z0,z2,z3,z76,z5,z6]),(0,[z77,z0,z35,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z78,z6]),(0,[z27,z0,z79,z2,z3,z4,z5]),(0,[z0,z7,z80,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z81,z6])],[(0,[z0,z2,z3,z4,z5,z82,z6]),(1,[z0,z83,z2,z3,z4,z5]),(0,[z84,z0,z3,z4,z5,z6,z26])],[(0,[z0,z50,z2,z3,z4,z85,z5]),(0,[z0,z2,z3,z4,z5,z6,z86]),(0,[z0,z79,z2,z3,z4,z5,z6])]],
   [[(0,[z87,z88,z2,z3,z4,z5,z6]),(0,[z89,z0,z2,z3,z4,z5,z6]),(0,[z0,z80,z2,z75,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z90,z6]),(0,[z0,z2,z3,z4,z5,z91,z6])],[(0,[z0,z2,z3,z92,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z93])],[(0,[z0,z88,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z94]),(0,[z77,z0,z2,z3,z95,z5,z6]),(0,[z0,z2,z3,z4,z85,z5,z6]),(0,[z0,z2,z3,z4,z96,z5,z6]),(0,[z0,z2,z75,z23,z4,z5,z6]),(0,[z0,z2,z97,z3,z4,z5,z6]),(1,[z0,z7,z2,z3,z6,z98]),(1,[z0,z99,z2,z4,z5,z6]),(1,[z0,z2,z3,z100,z5,z101])],[(0,[z0,z2,z102,z3,z4,z5,z6]),(0,[z2,z3,z4,z103,z5,z104,z6]),(0,[z0,z2,z105,z3,z4,z5,z6]),(0,[z0,z2,z3,z23,z4,z5,z6])],[(0,[z106,z0,z80,z2,z4,z5,z6]),(1,[z0,z2,z3,z53,z5,z6]),(0,[z0,z50,z2,z107,z3,z4,z5]),(0,[z0,z99,z2,z3,z4,z5,z6])],[(0,[z108,z0,z2,z3,z4,z5,z6]),(0,[z109,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z110,z6]),(0,[z0,z2,z4,z36,z5,z111,z6])],[(0,[z112,z0,z79,z2,z4,z5,z6]),(0,[z0,z50,z2,z3,z4,z5,z113]),(0,[z0,z2,z3,z4,z96,z114,z6]),(0,[z0,z115,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z116,z6]),(0,[z0,z2,z3,z4,z117,z5,z6]),(0,[z0,z2,z3,z118,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z98])]],
   [[(0,[z119,z0,z2,z102,z4,z5,z6]),(0,[z0,z2,z3,z120,z4,z56,z5]),(0,[z0,z121,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z5,z6,z122]),(0,[z0,z80,z2,z4,z114,z5,z6]),(0,[z0,z2,z3,z4,z5,z123,z6])],[(0,[z106,z0,z50,z2,z3,z4,z5]),(0,[z0,z124,z2,z3,z4,z56,z5]),(0,[z27,z0,z2,z52,z3,z4,z5]),(0,[z0,z30,z2,z3,z4,z31,z6]),(0,[z0,z2,z3,z4,z125,z5,z6])],[(0,[z0,z2,z3,z4,z126,z5,z6]),(0,[z27,z0,z13,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z23,z4,z5]),(1,[z0,z2,z97,z4,z36,z6]),(0,[z0,z127,z2,z3,z4,z5,z6]),(0,[z128,z0,z2,z3,z4,z5,z6])],[(0,[z0,z129,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z130]),(0,[z27,z0,z2,z3,z118,z4,z5]),(0,[z0,z80,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z131,z6,z26])],[(0,[z132,z0,z3,z14,z4,z5,z6]),(0,[z0,z133,z2,z3,z4,z5,z6]),(0,[z0,z134,z2,z3,z4,z5,z6]),(0,[z0,z135,z2,z3,z4,z5,z6]),(0,[z136,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z137,z6]),(0,[z0,z2,z3,z4,z5,z138,z6]),(0,[z0,z2,z139,z3,z4,z5,z6])],[(0,[z0,z140,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z49,z0,z30,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z141,z6]),(0,[z0,z2,z3,z142,z8,z5,z6]),(0,[z0,z2,z3,z4,z44,z6,z26])],[(0,[z27,z0,z2,z3,z4,z8,z5]),(0,[z143,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z144,z5,z6])],[(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z146,z4,z5,z6]),(0,[z147,z0,z2,z3,z100,z4,z5]),(0,[z27,z0,z2,z3,z4,z5,z148])],[(0,[z0,z149,z2,z3,z4,z5,z6]),(0,[z0,z2,z150,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z151,z6]),(0,[z0,z2,z3,z4,z5,z6,z65]),(0,[z0,z2,z3,z4,z5,z152,z6]),(0,[z0,z2,z4,z5,z153,z6,z98])],[(0,[z0,z2,z3,z4,z5,z154,z6]),(1,[z0,z2,z146,z4,z5,z6]),(0,[z112,z0,z2,z52,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z155]),(0,[z156,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z157,z6]),(0,[z0,z2,z158,z3,z4,z5,z6])],[(0,[z159,z0,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z31,z5]),(0,[z27,z0,z50,z2,z3,z4,z5]),(0,[z160,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z161,z4,z5,z6]),(0,[z0,z2,z3,z5,z73,z6,z101])],[(0,[z132,z2,z3,z4,z103,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z111]),(0,[z0,z2,z162,z3,z4,z5,z6]),(0,[z163,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z164,z5,z6])],[(0,[z132,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z165,z3,z4,z5,z6]),(0,[z0,z2,z166,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z167,z6]),(0,[z0,z79,z2,z3,z142,z4,z6]),(0,[z168,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z169,z5,z6]),(0,[z0,z170,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z171,z5,z6]),(0,[z172,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z173,z3,z4,z5,z6]),(0,[z0,z2,z174,z3,z4,z5,z6]),(0,[z0,z175,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z176,z5,z6]),(0,[z0,z177,z2,z3,z100,z5,z6])],[(0,[z0,z2,z23,z4,z36,z5,z6]),(0,[z0,z2,z97,z3,z142,z4,z6])],[(0,[z77,z0,z2,z3,z76,z5,z6]),(1,[z147,z2,z3,z4,z5,z104]),(0,[z147,z0,z2,z3,z4,z5,z104]),(0,[z0,z2,z3,z4,z5,z178,z6]),(0,[z0,z2,z3,z179,z4,z5,z6])],[(0,[z27,z0,z28,z3,z4,z5,z6]),(0,[z0,z35,z3,z18,z4,z5,z6]),(0,[z0,z2,z3,z14,z4,z5,z180])],[(0,[z0,z13,z2,z3,z8,z5,z6]),(0,[z128,z27,z0,z2,z3,z4,z5]),(0,[z0,z79,z80,z2,z4,z5,z6]),(0,[z0,z2,z3,z181,z4,z5,z6])],[(0,[z87,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z182]),(0,[z0,z2,z3,z4,z5,z183,z6]),(0,[z0,z184,z2,z3,z4,z5,z6])],[(0,[z185,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z186,z5,z6]),(1,[z128,z0,z2,z3,z43,z4])]],
   [[(0,[z0,z7,z2,z3,z187,z5,z6]),(0,[z0,z12,z50,z2,z3,z4,z5]),(0,[z0,z188,z2,z3,z4,z5,z6]),(0,[z0,z177,z50,z2,z3,z4,z5])],[(0,[z189,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z190])],[(1,[z119,z2,z3,z56,z5,z6]),(0,[z0,z2,z3,z4,z5,z104,z6]),(0,[z147,z0,z177,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z191]),(0,[z27,z0,z2,z3,z18,z4,z5]),(0,[z0,z2,z3,z192,z4,z5,z6])],[(0,[z77,z0,z2,z23,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z103,z5]),(0,[z0,z2,z193,z3,z4,z5,z6]),(0,[z0,z50,z2,z75,z3,z4,z5]),(0,[z0,z2,z194,z3,z4,z5,z6]),(1,[z0,z195,z3,z4,z5,z6])],[(0,[z119,z0,z13,z2,z3,z5,z6]),(0,[z49,z2,z3,z4,z5,z196,z6]),(0,[z0,z2,z3,z197,z4,z5,z6]),(0,[z198,z0,z2,z3,z4,z199,z6]),(0,[z27,z0,z2,z3,z43,z4,z5]),(0,[z0,z50,z2,z3,z4,z5,z25]),(1,[z0,z3,z4,z5,z6,z200]),(0,[z0,z2,z3,z8,z5,z73,z6])],[(0,[z201,z0,z2,z3,z4,z5,z6]),(0,[z27,z0,z3,z4,z31,z5,z6])],[(0,[z0,z35,z2,z52,z4,z5,z6]),(0,[z112,z0,z2,z4,z36,z5,z6]),(0,[z0,z202,z2,z3,z4,z5,z6]),(0,[z0,z2,z14,z4,z203,z5,z6]),(0,[z159,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z204,z6])],[(0,[z205,z0,z2,z3,z4,z5,z6]),(0,[z0,z206,z50,z2,z3,z4,z5]),(0,[z207,z0,z2,z3,z4,z5,z6]),(0,[z0,z208,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z209])]],
   [[(0,[z132,z27,z0,z2,z3,z4,z5]),(0,[z136,z0,z2,z3,z4,z103,z6]),(0,[z0,z210,z2,z3,z4,z5,z6]),(0,[z211,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z212,z4,z5,z6]),(0,[z0,z7,z2,z3,z142,z5,z6]),(0,[z0,z2,z3,z213,z4,z5,z6])],[(1,[z0,z2,z3,z214,z5,z6]),(1,[z0,z2,z3,z215,z4,z5]),(0,[z0,z80,z2,z3,z114,z5,z6]),(0,[z0,z2,z3,z4,z216,z5,z6])],[(0,[z0,z50,z2,z3,z4,z5,z6])],[(0,[z0,z2,z217,z3,z4,z5,z6]),(0,[z0,z2,z218,z3,z4,z5,z6]),(0,[z0,z2,z3,z43,z4,z5,z155]),(0,[z0,z2,z3,z4,z219,z5,z6])],[(0,[z0,z2,z3,z220,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z221]),(0,[z0,z2,z3,z4,z114,z5,z6])],[(0,[z27,z87,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z222,z6]),(1,[z0,z2,z3,z126,z5,z6]),(0,[z0,z2,z3,z4,z5,z223,z6]),(0,[z0,z224,z2,z3,z4,z5,z6])],[(0,[z88,z2,z28,z3,z4,z5,z6]),(0,[z27,z0,z12,z3,z4,z5,z6]),(0,[z198,z27,z0,z3,z4,z5,z6]),(0,[z0,z2,z75,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z225,z6])],[(0,[z226,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z200,z155]),(0,[z0,z2,z3,z4,z5,z227,z6])]],
   [[(0,[z228,z0,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z229,z3,z4,z5]),(0,[z0,z2,z3,z8,z5,z6,z98])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z230,z6]),(1,[z49,z2,z3,z4,z196,z6]),(0,[z0,z2,z3,z4,z5,z113,z6]),(0,[z231,z0,z2,z3,z4,z5,z6]),(0,[z0,z232,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z233,z4,z5,z6]),(1,[z0,z3,z4,z5,z131,z6])],[(0,[z0,z2,z3,z76,z4,z5,z6]),(0,[z0,z2,z3,z234,z4,z5,z6]),(0,[z235,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z236,z6]),(0,[z0,z237,z50,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z100,z4,z5])],[(0,[z0,z2,z3,z4,z238,z5,z6]),(0,[z0,z2,z3,z4,z5,z239,z6]),(0,[z0,z240,z2,z3,z4,z5,z6]),(0,[z0,z241,z2,z3,z4,z5,z6]),(0,[z0,z79,z2,z3,z4,z5,z242]),(0,[z0,z243,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z244,z4,z5,z6]),(0,[z0,z2,z3,z4,z245,z5,z6]),(1,[z0,z2,z234,z4,z5,z6]),(0,[z0,z124,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z246,z5,z6]),(0,[z0,z247,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z248])],[(0,[z249,z0,z2,z3,z4,z5,z6]),(0,[z0,z250,z2,z3,z4,z5,z6]),(0,[z251,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z252,z5,z6]),(0,[z0,z2,z3,z4,z253,z5,z6]),(0,[z0,z50,z2,z3,z4,z5,z254]),(0,[z0,z255,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z256,z4,z5,z6])],[(0,[z0,z50,z2,z257,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z258,z6]),(0,[z27,z119,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z31,z5,z221]),(0,[z0,z2,z3,z4,z259,z5,z6])]],
   [[(0,[z0,z2,z260,z3,z4,z5,z6]),(0,[z0,z261,z2,z3,z4,z5,z6]),(1,[z0,z124,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z262,z6]),(0,[z0,z247,z2,z3,z4,z114,z6]),(0,[z0,z2,z3,z263,z4,z5,z6])],[(0,[z27,z0,z2,z3,z4,z264,z5]),(0,[z0,z2,z3,z265,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z266,z6])],[(0,[z267,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z268,z6]),(0,[z0,z269,z2,z3,z4,z5,z6]),(0,[z0,z270,z2,z3,z4,z5,z6])],[(0,[z0,z50,z2,z3,z4,z5,z104]),(0,[z0,z271,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z272]),(0,[z0,z2,z273,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z274])],[(0,[z0,z2,z3,z4,z5,z6,z275]),(0,[z0,z2,z3,z4,z5,z276,z6]),(0,[z0,z2,z3,z4,z5,z277,z6]),(0,[z278,z0,z2,z3,z4,z5,z6])],[(0,[z136,z0,z2,z51,z4,z5,z6]),(0,[z0,z2,z279,z14,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z280,z0,z2,z3,z4,z5,z6])],[(0,[z0,z88,z3,z4,z5,z254,z6]),(0,[z0,z50,z2,z3,z4,z5,z26]),(1,[z0,z2,z3,z281,z5,z6])],[(0,[z282,z0,z2,z3,z4,z5,z6]),(0,[z49,z198,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z283,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z85,z5]),(0,[z0,z2,z3,z284,z4,z5,z6])]],
   [[(0,[z0,z2,z285,z3,z4,z5,z6]),(0,[z0,z2,z234,z4,z56,z5,z6]),(0,[z286,z0,z2,z3,z4,z5,z6]),(0,[z0,z287,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z288,z6]),(1,[z0,z2,z3,z4,z44,z26])],[(0,[z0,z2,z3,z4,z289,z5,z6]),(0,[z0,z41,z2,z3,z4,z5,z6]),(0,[z0,z13,z2,z3,z85,z5,z6]),(0,[z198,z0,z3,z4,z5,z199,z6]),(0,[z228,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z290,z6]),(0,[z0,z2,z3,z281,z4,z5,z6])],[(0,[z0,z2,z3,z291,z4,z5,z6]),(1,[z27,z0,z2,z3,z4,z5]),(0,[z0,z79,z2,z97,z4,z5,z6]),(0,[z0,z292,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z142,z4,z5,z6])],[(0,[z132,z87,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z293,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(1,[z0,z210,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z8,z5,z6]),(0,[z198,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z294,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z264,z5,z6]),(0,[z0,z2,z295,z3,z4,z5,z6]),(0,[z0,z2,z296,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z297,z5,z6]),(0,[z0,z2,z298,z3,z4,z5,z6])],[(0,[z0,z2,z299,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z4,z56,z5]),(0,[z0,z2,z3,z4,z300,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z301]),(0,[z0,z2,z3,z4,z5,z302,z6])],[(0,[z0,z2,z28,z3,z4,z5,z6]),(0,[z0,z50,z2,z28,z3,z4,z5]),(0,[z0,z2,z3,z4,z303,z5,z6]),(1,[z0,z2,z3,z304,z4,z6]),(0,[z0,z35,z2,z4,z114,z5,z6])],[(0,[z0,z13,z3,z14,z4,z5,z6]),(0,[z249,z27,z0,z2,z3,z4,z5]),(0,[z0,z305,z2,z3,z4,z5,z155]),(0,[z306,z0,z2,z3,z4,z5,z6])],[(0,[z77,z0,z2,z307,z4,z5,z6]),(0,[z0,z2,z3,z308,z4,z5,z6]),(0,[z0,z2,z3,z309,z4,z5,z6]),(0,[z0,z2,z3,z4,z310,z5,z6]),(0,[z0,z2,z3,z4,z5,z180,z6]),(0,[z0,z305,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z311,z5,z6])]],
   [[(0,[z0,z2,z3,z214,z4,z5,z6]),(0,[z0,z35,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z312,z4,z5,z6])],[(0,[z0,z79,z2,z257,z4,z5,z6])],[(0,[z313,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z75,z3,z114,z5,z6]),(0,[z128,z0,z2,z3,z4,z44,z6])],[(1,[z0,z314,z3,z4,z5,z6])],[(0,[z315,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z257,z4,z36,z5,z6]),(0,[z316,z0,z2,z3,z4,z5,z6]),(0,[z317,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z318]),(0,[z0,z2,z3,z4,z319,z5,z6]),(0,[z27,z0,z2,z3,z23,z4,z5])],[(0,[z0,z2,z3,z320,z4,z5,z6]),(0,[z147,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z321]),(0,[z27,z0,z305,z2,z3,z4,z5])],[(0,[z119,z0,z50,z2,z3,z4,z5]),(0,[z0,z322,z2,z3,z4,z56,z6]),(0,[z0,z323,z2,z3,z4,z5,z6]),(0,[z324,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z31,z5,z6]),(0,[z0,z2,z325,z3,z4,z5,z6])],[(0,[z326,z0,z2,z3,z4,z5,z6]),(0,[z77,z0,z2,z3,z4,z5,z6]),(0,[z106,z77,z2,z3,z4,z5,z6]),(0,[z327,z0,z2,z3,z4,z5,z6]),(0,[z147,z2,z3,z4,z5,z104,z6]),(0,[z0,z13,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z328]),(0,[z0,z2,z329,z3,z4,z5,z6]),(0,[z0,z2,z330,z3,z4,z5,z6])]],
   [[(1,[z0,z2,z46,z3,z4,z6]),(0,[z0,z2,z331,z3,z4,z5,z6]),(0,[z42,z0,z50,z2,z3,z4,z5]),(0,[z0,z332,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z215,z4,z85,z5]),(0,[z0,z2,z3,z333,z4,z5,z6]),(1,[z0,z2,z3,z5,z227,z6])],[(0,[z106,z0,z35,z2,z4,z5,z6]),(0,[z49,z0,z2,z3,z4,z196,z6]),(0,[z42,z2,z3,z4,z5,z6,z334]),(0,[z335,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z336,z6]),(0,[z0,z2,z3,z4,z5,z337,z6]),(0,[z0,z30,z3,z4,z31,z5,z6])],[(0,[z0,z2,z3,z4,z5,z338,z6]),(1,[z0,z2,z102,z4,z5,z6]),(1,[z0,z2,z3,z5,z236,z6])],[(0,[z27,z0,z88,z2,z3,z4,z5]),(0,[z0,z2,z3,z339,z4,z5,z6]),(0,[z27,z0,z12,z2,z3,z4,z5]),(1,[z0,z13,z3,z14,z5,z6]),(0,[z198,z27,z0,z2,z3,z4,z5]),(0,[z0,z79,z2,z3,z4,z36,z6]),(1,[z0,z3,z4,z5,z6,z340]),(0,[z0,z2,z3,z5,z227,z6,z26])],[(0,[z132,z0,z88,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z341,z5,z6]),(0,[z342,z0,z2,z3,z4,z5,z6])],[(0,[z77,z2,z3,z307,z4,z5,z6]),(0,[z0,z2,z3,z343,z4,z5,z6]),(0,[z0,z2,z3,z142,z4,z6,z98]),(0,[z0,z2,z3,z4,z344,z5,z6])],[(0,[z0,z2,z3,z4,z345,z5,z6]),(0,[z346,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z347,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z348]),(1,[z0,z79,z2,z4,z111,z6]),(0,[z0,z2,z97,z3,z4,z36,z6]),(0,[z0,z2,z3,z4,z5,z6,z26])]],
   [[(0,[z0,z349,z2,z3,z4,z5,z6]),(0,[z0,z350,z2,z3,z4,z5,z6]),(0,[z0,z351,z2,z3,z4,z5,z6]),(0,[z352,z0,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z174,z3,z4,z5]),(0,[z0,z2,z3,z4,z353,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z354]),(0,[z0,z2,z3,z4,z5,z355,z6]),(0,[z356,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z357,z6]),(0,[z0,z50,z2,z3,z4,z5,z73]),(1,[z0,z2,z3,z4,z96,z6]),(0,[z0,z2,z3,z4,z358,z5,z6])],[(0,[z0,z359,z2,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z5,z360]),(0,[z0,z2,z3,z4,z361,z5,z6]),(0,[z0,z2,z32,z3,z4,z5,z6]),(0,[z0,z362,z2,z3,z4,z5,z6]),(0,[z363,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z364,z6]),(0,[z0,z2,z365,z3,z4,z5,z6])],[(0,[z87,z0,z88,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z366]),(0,[z0,z2,z3,z4,z367,z5,z6]),(0,[z0,z79,z2,z4,z5,z111,z6]),(0,[z0,z2,z3,z4,z5,z368,z6])],[(0,[z317,z27,z0,z2,z3,z4,z5])],[(0,[z0,z2,z3,z369,z4,z5,z6]),(0,[z147,z27,z0,z2,z3,z4,z5])],[(0,[z0,z50,z2,z3,z4,z5,z196]),(0,[z147,z0,z210,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z5,z370]),(0,[z45,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z153,z6]),(0,[z371,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z100,z5,z6,z101])]],
   [[(0,[z372,z0,z2,z3,z4,z5,z6]),(0,[z327,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z373,z5,z6]),(0,[z0,z2,z374,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z375,z6]),(0,[z27,z0,z2,z3,z307,z4,z5]),(0,[z27,z0,z3,z14,z4,z5,z6]),(1,[z0,z2,z4,z5,z153,z6])],[(0,[z0,z2,z3,z376,z4,z5,z6]),(0,[z49,z136,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z377,z6]),(0,[z0,z2,z229,z4,z5,z25,z6])],[(0,[z0,z378,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z75,z3,z4,z5]),(0,[z0,z50,z2,z3,z4,z253,z5])],[(0,[z0,z379,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z25])],[(0,[z0,z2,z380,z3,z4,z5,z6]),(0,[z0,z381,z2,z3,z4,z5,z6]),(0,[z106,z2,z257,z3,z4,z5,z6]),(0,[z0,z2,z382,z3,z4,z5,z6]),(0,[z27,z0,z30,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z4,z114,z5]),(1,[z0,z2,z3,z4,z5,z242]),(0,[z0,z383,z2,z3,z4,z5,z6]),(0,[z384,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z385]),(0,[z0,z386,z2,z3,z4,z5,z6]),(0,[z0,z387,z2,z3,z4,z5,z6]),(1,[z0,z2,z388,z3,z4,z5]),(0,[z0,z50,z3,z4,z5,z254,z6]),(0,[z0,z2,z389,z3,z4,z5,z6]),(1,[z278,z2,z3,z4,z5,z6])],[(1,[z0,z349,z2,z3,z4,z5]),(0,[z147,z0,z314,z3,z4,z5,z6]),(0,[z390,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z18,z4,z5,z6]),(0,[z0,z2,z3,z391,z4,z5,z6]),(0,[z0,z79,z50,z2,z3,z4,z5]),(1,[z0,z392,z2,z4,z5,z6])]],
   [[(0,[z393,z0,z2,z3,z4,z5,z6]),(0,[z136,z0,z2,z3,z4,z196,z6]),(1,[z0,z2,z3,z4,z5,z360]),(0,[z0,z50,z2,z3,z179,z4,z5]),(0,[z0,z2,z3,z4,z5,z394,z6]),(0,[z0,z2,z3,z4,z395,z5,z6])],[(1,[z0,z396,z2,z3,z5,z6]),(0,[z0,z3,z14,z4,z5,z254,z6]),(0,[z0,z2,z3,z4,z397,z5,z6]),(0,[z0,z398,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z399,z5,z6]),(0,[z0,z2,z229,z3,z4,z5,z25])],[(0,[z400,z0,z2,z3,z4,z5,z6]),(0,[z136,z0,z30,z2,z3,z4,z6]),(0,[z0,z79,z35,z2,z4,z5,z6]),(0,[z0,z401,z2,z3,z4,z5,z6]),(1,[z27,z0,z3,z14,z4,z5]),(0,[z0,z402,z2,z3,z4,z5,z6]),(0,[z0,z2,z23,z4,z114,z5,z6])],[(0,[z403,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z404,z3,z4,z5,z6]),(0,[z0,z322,z2,z3,z4,z5,z6]),(0,[z0,z13,z2,z3,z114,z5,z6]),(1,[z0,z80,z2,z114,z5,z6]),(0,[z0,z7,z2,z3,z5,z73,z6])],[(0,[z405,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z406,z3,z4,z5,z6]),(0,[z119,z0,z2,z407,z4,z5,z6]),(0,[z119,z0,z12,z2,z3,z5,z6]),(0,[z0,z408,z2,z3,z4,z5,z6]),(1,[z42,z2,z3,z4,z5,z334]),(0,[z112,z0,z2,z75,z4,z5,z6]),(0,[z0,z2,z3,z5,z236,z199,z6]),(0,[z409,z0,z2,z3,z4,z5,z6])],[(0,[z410,z0,z2,z3,z4,z5,z6]),(0,[z0,z411,z2,z3,z4,z5,z6]),(0,[z0,z2,z412,z3,z4,z5,z6]),(0,[z413,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z25,z6,z155]),(0,[z414,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z415,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z416]),(0,[z417,z0,z2,z3,z4,z5,z6]),(0,[z0,z79,z2,z3,z4,z5,z38])],[(0,[z0,z2,z3,z4,z5,z6,z418]),(0,[z0,z2,z229,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z419]),(0,[z0,z2,z3,z4,z420,z5,z6]),(0,[z0,z50,z2,z3,z4,z5,z334])],[(0,[z49,z88,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z187,z4,z5]),(0,[z2,z3,z4,z5,z104,z6,z334]),(1,[z0,z35,z18,z4,z5,z6]),(0,[z0,z421,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z98]),(0,[z0,z2,z3,z422,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z423]),(0,[z0,z52,z3,z18,z4,z5,z6]),(0,[z0,z424,z2,z3,z5,z199,z6]),(0,[z27,z0,z2,z3,z100,z4,z5]),(0,[z0,z2,z425,z3,z4,z5,z6])],[(0,[z0,z349,z2,z28,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z426]),(1,[z198,z27,z0,z3,z4,z5]),(0,[z0,z50,z2,z97,z3,z4,z5]),(0,[z0,z2,z3,z427,z4,z5,z6])],[(0,[z49,z132,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z428,z4,z5,z6]),(0,[z128,z0,z50,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z429,z6]),(0,[z0,z430,z3,z4,z56,z5,z6]),(0,[z431,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z432,z6]),(0,[z433,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z434,z4,z5,z6]),(0,[z0,z80,z50,z2,z3,z4,z5]),(0,[z0,z177,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z56,z114,z5,z6]),(0,[z198,z136,z0,z2,z3,z4,z6]),(0,[z435,z0,z2,z3,z4,z5,z6]),(0,[z112,z0,z2,z4,z114,z5,z6])],[(0,[z106,z0,z2,z23,z4,z5,z6]),(0,[z0,z50,z2,z3,z4,z5,z199]),(0,[z0,z7,z2,z3,z5,z6,z98]),(0,[z0,z2,z3,z4,z5,z436,z6]),(0,[z0,z437,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z438,z5,z6]),(0,[z0,z2,z75,z257,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z439,z6]),(0,[z0,z50,z2,z3,z14,z4,z5]),(0,[z0,z30,z2,z3,z4,z199,z6])],[(0,[z0,z2,z3,z4,z440,z5,z6]),(0,[z49,z0,z7,z2,z3,z4,z6]),(0,[z112,z0,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z142,z4,z5])],[(0,[z0,z2,z3,z441,z4,z5,z6]),(0,[z0,z2,z3,z187,z8,z5,z6]),(1,[z27,z0,z52,z3,z4,z5]),(0,[z0,z2,z3,z4,z442,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z443]),(1,[z27,z0,z50,z3,z4,z5])],[(0,[z27,z0,z2,z3,z4,z5,z104]),(0,[z0,z2,z444,z3,z4,z5,z6]),(0,[z0,z2,z3,z215,z4,z5,z6]),(0,[z0,z7,z13,z2,z3,z5,z6]),(0,[z0,z2,z3,z445,z4,z5,z6]),(0,[z0,z2,z446,z3,z4,z5,z6]),(0,[z0,z2,z3,z43,z4,z5,z25])],[(0,[z0,z2,z3,z447,z4,z5,z6]),(0,[z0,z13,z2,z3,z14,z5,z6]),(0,[z0,z50,z2,z3,z448,z4,z5]),(0,[z0,z2,z3,z4,z5,z242,z6]),(0,[z0,z2,z449,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z450,z6]),(1,[z84,z0,z3,z4,z5,z6])],[(0,[z451,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z307,z4,z36,z5,z6]),(0,[z0,z2,z3,z452,z4,z5,z6]),(0,[z0,z2,z17,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z65]),(0,[z159,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z453]),(0,[z84,z0,z2,z3,z4,z5,z6])],[(0,[z0,z35,z2,z75,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z26]),(0,[z0,z454,z2,z3,z4,z5,z6])],[(0,[z132,z2,z28,z3,z4,z5,z6]),(0,[z132,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z455,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z456]),(0,[z0,z2,z3,z457,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z458,z6]),(0,[z198,z0,z3,z4,z5,z254,z6]),(1,[z0,z50,z3,z4,z5,z254]),(0,[z0,z2,z459,z3,z4,z5,z6]),(0,[z0,z195,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z430,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z180]),(0,[z172,z0,z50,z2,z3,z4,z5]),(0,[z0,z460,z2,z3,z4,z5,z6])],[(0,[z2,z3,z187,z4,z56,z5,z6]),(0,[z0,z461,z2,z3,z4,z5,z6]),(0,[z112,z0,z35,z3,z4,z5,z6]),(0,[z0,z2,z3,z43,z4,z5,z6])],[(0,[z0,z2,z462,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z415,z5,z6]),(1,[z0,z2,z3,z4,z5,z463]),(0,[z27,z0,z177,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z254,z6,z65]),(0,[z0,z464,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z465,z6]),(0,[z128,z0,z2,z3,z43,z4,z5])],[(0,[z27,z0,z2,z3,z4,z56,z5]),(0,[z0,z35,z3,z4,z5,z254,z6]),(0,[z112,z0,z52,z3,z4,z5,z6]),(1,[z27,z0,z3,z4,z31,z5])],[(0,[z327,z119,z2,z3,z4,z5,z6]),(0,[z147,z42,z2,z3,z4,z5,z6]),(0,[z0,z466,z2,z3,z4,z5,z6])],[(0,[z132,z0,z28,z3,z4,z5,z6]),(0,[z87,z0,z50,z2,z3,z4,z5]),(0,[z467,z0,z2,z3,z4,z5,z6]),(0,[z119,z0,z2,z3,z187,z5,z6]),(0,[z0,z468,z2,z3,z4,z5,z6]),(0,[z469,z0,z2,z3,z4,z5,z6])],[(0,[z226,z0,z2,z28,z4,z5,z6]),(0,[z0,z470,z2,z3,z4,z5,z6]),(0,[z0,z471,z2,z3,z4,z5,z6]),(0,[z0,z2,z472,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z473,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z474]),(0,[z0,z2,z3,z4,z475,z5,z6]),(0,[z435,z27,z0,z2,z3,z4,z5]),(0,[z476,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z477,z3,z4,z5,z6])]],
   [[(0,[z0,z396,z2,z28,z3,z5,z6]),(0,[z0,z2,z478,z3,z4,z5,z6]),(0,[z0,z2,z479,z3,z4,z5,z6]),(0,[z0,z2,z3,z281,z5,z6,z26]),(0,[z0,z2,z3,z480,z4,z5,z6])],[(1,[z27,z0,z88,z3,z4,z5]),(0,[z136,z0,z2,z146,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z334]),(0,[z0,z2,z3,z481,z4,z5,z6]),(1,[z0,z2,z4,z475,z5,z6]),(0,[z251,z27,z0,z2,z3,z4,z5]),(1,[z0,z482,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z483,z5,z6]),(0,[z0,z2,z484,z3,z4,z5,z6]),(0,[z112,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z53,z4,z5,z6]),(0,[z0,z2,z3,z14,z4,z5,z6]),(0,[z0,z2,z3,z4,z485,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z486]),(0,[z0,z2,z3,z100,z8,z5,z6]),(0,[z0,z2,z3,z4,z487,z5,z6]),(0,[z488,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z489,z5,z6]),(0,[z0,z83,z2,z3,z18,z4,z5]),(0,[z27,z0,z7,z2,z3,z4,z5]),(0,[z0,z80,z2,z3,z23,z5,z6]),(1,[z0,z247,z2,z3,z4,z6])],[(1,[z0,z2,z285,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z111,z6]),(0,[z0,z305,z2,z4,z36,z5,z6]),(1,[z0,z2,z3,z142,z8,z6])],[(0,[z87,z0,z28,z3,z4,z5,z6]),(0,[z490,z0,z2,z3,z4,z5,z6]),(0,[z327,z0,z13,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z491]),(0,[z2,z3,z4,z5,z492,z199,z6]),(1,[z2,z3,z4,z5,z450,z6])],[(0,[z27,z0,z80,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z493,z6])],[(0,[z49,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z415,z5,z6]),(0,[z494,z0,z2,z3,z4,z5,z6]),(0,[z128,z0,z2,z3,z43,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z495,z6]),(0,[z0,z2,z3,z4,z5,z496,z6]),(0,[z0,z2,z3,z4,z5,z6,z497]),(0,[z0,z498,z2,z3,z4,z5,z6]),(0,[z136,z0,z7,z2,z3,z4,z6]),(1,[z198,z0,z3,z4,z199,z6]),(1,[z0,z2,z3,z434,z4,z5]),(0,[z211,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z499,z6])],[(0,[z0,z2,z3,z4,z5,z500,z6]),(0,[z119,z2,z3,z4,z56,z5,z6]),(0,[z49,z2,z3,z4,z5,z104,z6]),(0,[z0,z2,z3,z4,z5,z6,z501])],[(0,[z327,z0,z12,z2,z3,z5,z6]),(0,[z198,z0,z30,z3,z4,z5,z6]),(0,[z502,z0,z2,z3,z4,z5,z6]),(0,[z0,z50,z50,z2,z3,z4,z5]),(0,[z0,z7,z2,z97,z3,z4,z6]),(0,[z503,z0,z2,z3,z4,z5,z6])],[(0,[z504,z0,z2,z3,z4,z5,z6]),(0,[z147,z0,z2,z3,z4,z5,z334]),(0,[z0,z50,z2,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z4,z5,z111]),(0,[z0,z2,z3,z448,z4,z5,z6])],[(0,[z0,z2,z505,z3,z4,z5,z6]),(0,[z0,z2,z506,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z6,z98])],[(0,[z0,z2,z507,z3,z4,z5,z6]),(0,[z0,z508,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z103,z5,z196,z6]),(0,[z0,z2,z3,z4,z5,z148,z6]),(0,[z0,z305,z2,z3,z4,z5,z25]),(0,[z0,z195,z3,z4,z5,z6,z155])],[(0,[z0,z2,z3,z4,z5,z509,z6]),(0,[z0,z30,z2,z3,z4,z5,z6]),(0,[z0,z2,z510,z3,z4,z5,z6])]],
   [[(0,[z132,z0,z12,z3,z4,z5,z6]),(0,[z0,z2,z285,z28,z4,z5,z6]),(0,[z511,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z15]),(0,[z27,z512,z0,z2,z3,z4,z5]),(0,[z0,z79,z2,z3,z4,z111,z6])],[(0,[z77,z0,z2,z257,z4,z5,z6]),(0,[z2,z257,z3,z307,z4,z5,z6]),(1,[z112,z0,z52,z4,z5,z6]),(1,[z0,z50,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z513,z5,z6]),(0,[z24,z2,z3,z4,z5,z199,z6]),(0,[z27,z0,z2,z3,z4,z5,z73]),(0,[z0,z50,z2,z3,z4,z5,z101])],[(0,[z106,z0,z2,z307,z4,z5,z6]),(0,[z0,z2,z3,z4,z514,z5,z6]),(0,[z0,z50,z35,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z515,z5,z6]),(0,[z0,z2,z3,z4,z516,z5,z6]),(0,[z0,z2,z97,z3,z4,z111,z6]),(0,[z0,z2,z4,z36,z5,z25,z6]),(0,[z0,z2,z3,z4,z5,z6,z517])],[(0,[z0,z2,z257,z4,z114,z5,z6]),(0,[z0,z3,z14,z4,z85,z5,z6])],[(1,[z0,z3,z291,z4,z5,z6]),(0,[z518,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z519]),(0,[z0,z305,z2,z4,z5,z6,z155])],[(0,[z0,z2,z3,z520,z4,z5,z6]),(0,[z136,z0,z2,z3,z214,z5,z6]),(0,[z490,z27,z0,z2,z3,z4,z5]),(0,[z313,z27,z0,z2,z3,z4,z5]),(0,[z0,z521,z2,z3,z4,z5,z6])],[(0,[z87,z0,z12,z3,z4,z5,z6]),(0,[z0,z2,z257,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z196]),(0,[z0,z2,z279,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z4,z44,z5]),(0,[z0,z305,z2,z229,z4,z5,z6]),(0,[z0,z522,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z523,z3,z4,z5,z6]),(0,[z49,z27,z0,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z4,z103,z5]),(1,[z0,z2,z17,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z524,z6]),(1,[z0,z2,z3,z4,z5,z38])],[(0,[z525,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z95,z5,z6]),(0,[z119,z0,z2,z3,z56,z5,z6]),(0,[z0,z50,z2,z3,z43,z4,z5]),(0,[z0,z2,z3,z4,z5,z526,z6]),(0,[z0,z3,z4,z5,z6,z340,z101])],[(0,[z0,z470,z2,z28,z3,z4,z5]),(0,[z136,z0,z2,z3,z126,z5,z6]),(0,[z0,z12,z2,z3,z14,z5,z6]),(0,[z0,z527,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z528,z5,z6]),(0,[z0,z269,z50,z2,z3,z4,z5]),(1,[z0,z2,z75,z23,z5,z6])],[(0,[z106,z0,z2,z3,z4,z5,z6]),(0,[z24,z0,z2,z3,z4,z5,z6]),(0,[z502,z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z529,z6]),(0,[z0,z530,z2,z3,z4,z5,z6]),(0,[z0,z177,z2,z3,z5,z73,z6])],[(0,[z42,z2,z3,z4,z103,z5,z6]),(0,[z0,z531,z2,z3,z4,z5,z6]),(1,[z0,z12,z3,z85,z5,z6])],[(1,[z226,z0,z2,z4,z5,z6]),(0,[z136,z2,z3,z4,z103,z5,z6]),(0,[z42,z0,z2,z3,z4,z5,z6]),(0,[z0,z532,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z114,z5]),(0,[z533,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z534]),(0,[z0,z2,z3,z4,z5,z6,z535]),(0,[z0,z177,z2,z3,z4,z5,z73])],[(0,[z0,z2,z536,z3,z4,z5,z6]),(0,[z136,z0,z2,z3,z4,z5,z6]),(0,[z537,z0,z2,z3,z4,z5,z6]),(0,[z68,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z538,z6]),(0,[z0,z2,z3,z4,z539,z5,z6])],[(0,[z49,z0,z2,z3,z142,z4,z6]),(0,[z0,z2,z3,z4,z5,z540,z6]),(0,[z0,z541,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z542,z4,z5,z6]),(1,[z0,z2,z229,z4,z5,z25])],[(0,[z0,z2,z3,z304,z4,z56,z6]),(0,[z0,z543,z2,z3,z4,z5,z6]),(1,[z27,z0,z3,z4,z5,z65]),(0,[z0,z544,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z545,z6]),(0,[z0,z12,z2,z3,z85,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z15]),(0,[z0,z482,z3,z4,z5,z6,z101])],[(0,[z0,z2,z546,z3,z4,z5,z6]),(0,[z0,z2,z3,z547,z4,z5,z6]),(1,[z0,z2,z279,z4,z5,z6]),(0,[z198,z0,z50,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z450,z6,z26])],[(0,[z0,z2,z3,z187,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z548]),(0,[z549,z0,z2,z3,z4,z5,z6]),(0,[z550,z0,z2,z3,z4,z5,z6]),(0,[z0,z551,z2,z3,z4,z5,z6]),(0,[z27,z0,z50,z3,z4,z5,z6]),(0,[z0,z2,z75,z3,z23,z5,z6]),(0,[z0,z2,z3,z4,z44,z5,z6])],[(0,[z27,z77,z0,z2,z3,z4,z5]),(0,[z552,z0,z2,z3,z4,z5,z6]),(0,[z42,z0,z2,z3,z100,z4,z5]),(0,[z0,z2,z314,z3,z4,z5,z6]),(0,[z0,z2,z3,z553,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z229,z3,z4,z5]),(0,[z0,z554,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z203,z5,z6]),(0,[z0,z424,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z555,z5,z6]),(0,[z0,z2,z3,z4,z5,z556,z6])],[(0,[z557,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z370]),(0,[z0,z79,z2,z4,z5,z25,z6]),(0,[z0,z2,z97,z4,z36,z5,z6]),(0,[z0,z2,z3,z4,z5,z26,z155])]],
   [[(0,[z77,z0,z80,z2,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z5,z334]),(1,[z0,z2,z4,z203,z5,z6])],[(0,[z0,z2,z3,z558,z4,z5,z6]),(0,[z0,z2,z3,z559,z4,z5,z6]),(0,[z27,z0,z2,z3,z187,z4,z5]),(0,[z112,z0,z2,z18,z4,z5,z6]),(0,[z0,z12,z3,z4,z5,z254,z6]),(0,[z0,z2,z3,z4,z560,z5,z6])],[(0,[z0,z2,z3,z142,z4,z8,z6]),(0,[z561,z0,z2,z3,z4,z5,z6]),(0,[z0,z392,z2,z3,z4,z5,z6])],[(1,[z0,z470,z2,z3,z4,z5]),(0,[z562,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z563,z4,z5,z6]),(0,[z27,z0,z2,z97,z3,z4,z5]),(0,[z0,z2,z3,z4,z564,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z565]),(0,[z0,z2,z3,z4,z5,z6,z101])],[(0,[z0,z79,z2,z307,z4,z5,z6]),(0,[z106,z27,z0,z2,z3,z4,z5])],[(0,[z0,z2,z3,z407,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z196,z6]),(0,[z147,z0,z50,z2,z3,z4,z5]),(0,[z27,z0,z35,z3,z4,z5,z6]),(0,[z0,z566,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z567,z6]),(0,[z0,z2,z107,z3,z4,z5,z6])],[(0,[z112,z77,z0,z2,z4,z5,z6]),(0,[z0,z2,z568,z3,z4,z5,z6]),(0,[z569,z0,z2,z3,z4,z5,z6]),(0,[z42,z0,z2,z3,z4,z5,z104]),(0,[z0,z50,z2,z3,z4,z36,z5]),(0,[z0,z2,z3,z4,z5,z6,z340]),(0,[z278,z2,z3,z4,z5,z6,z26])],[(0,[z0,z2,z3,z4,z570,z5,z6]),(0,[z77,z0,z50,z2,z3,z4,z5]),(1,[z0,z2,z407,z4,z5,z6]),(0,[z327,z0,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z571,z5,z6]),(0,[z0,z2,z3,z4,z572,z5,z6]),(0,[z0,z13,z50,z2,z3,z4,z5]),(0,[z198,z0,z2,z3,z4,z31,z6]),(0,[z27,z0,z2,z3,z4,z5,z199])]],
   [[(0,[z0,z2,z3,z4,z5,z573,z6]),(0,[z27,z0,z52,z3,z4,z5,z6]),(0,[z0,z12,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z475,z5,z199,z6]),(0,[z0,z2,z3,z5,z574,z111,z6]),(0,[z0,z2,z575,z3,z4,z5,z6]),(1,[z0,z305,z2,z4,z5,z155]),(0,[z0,z2,z3,z4,z576,z5,z6])],[(0,[z27,z0,z2,z3,z142,z4,z5]),(0,[z27,z0,z2,z3,z4,z5,z254])],[(0,[z0,z2,z3,z4,z5,z577,z6]),(0,[z27,z0,z2,z257,z3,z4,z5]),(1,[z0,z322,z2,z3,z4,z6]),(0,[z0,z80,z2,z4,z36,z5,z6]),(0,[z0,z578,z2,z3,z4,z5,z6])],[],[(0,[z0,z2,z3,z4,z5,z6,z579]),(0,[z580,z0,z2,z3,z4,z5,z6]),(0,[z581,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z100,z4,z5,z6])],[(0,[z0,z2,z3,z582,z4,z5,z6]),(0,[z42,z0,z177,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z360]),(0,[z512,z0,z2,z3,z4,z5,z6])],[(1,[z40,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z23,z56,z5,z6]),(0,[z136,z0,z2,z3,z142,z4,z6]),(0,[z27,z27,z0,z2,z3,z4,z5]),(0,[z0,z292,z2,z3,z5,z111,z6]),(0,[z0,z2,z3,z4,z5,z583,z6])],[(0,[z0,z2,z3,z4,z5,z6,z584]),(0,[z0,z206,z2,z3,z4,z5,z6]),(0,[z0,z2,z388,z3,z4,z85,z5]),(0,[z0,z2,z3,z4,z5,z585,z6]),(1,[z0,z2,z4,z5,z91,z6])]],
   [[(0,[z586,z0,z2,z3,z4,z5,z6]),(0,[z0,z587,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z44,z5,z26])],[(0,[z0,z2,z3,z4,z588,z5,z6]),(0,[z589,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z590,z6])],[(0,[z0,z2,z3,z4,z5,z591,z6]),(0,[z0,z2,z3,z4,z5,z592,z6]),(0,[z0,z593,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z95,z5,z6]),(0,[z0,z35,z2,z18,z4,z5,z6]),(0,[z0,z7,z12,z2,z3,z5,z6])],[],[(0,[z0,z133,z2,z28,z3,z5,z6]),(0,[z88,z2,z3,z4,z103,z5,z6]),(0,[z0,z2,z3,z4,z5,z594,z6]),(0,[z0,z2,z3,z4,z5,z6,z595])],[(0,[z0,z596,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z304,z4,z5,z6]),(0,[z0,z2,z3,z4,z597,z5,z6]),(0,[z0,z598,z2,z3,z4,z5,z6])],[(0,[z0,z599,z2,z3,z4,z5,z6]),(0,[z600,z0,z2,z3,z4,z5,z6]),(0,[z327,z0,z2,z3,z56,z5,z6]),(0,[z49,z42,z2,z3,z4,z5,z6]),(1,[z27,z0,z35,z3,z4,z5]),(0,[z0,z2,z3,z601,z4,z5,z6])]],
   [[(1,[z132,z28,z3,z4,z5,z6]),(0,[z27,z0,z2,z28,z3,z4,z5]),(0,[z602,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z187,z114,z5,z6]),(1,[z0,z2,z51,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z370,z6]),(0,[z603,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z120,z4,z5]),(0,[z604,z0,z2,z3,z4,z5,z6]),(0,[z0,z605,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z606,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z200])],[(0,[z87,z0,z2,z3,z4,z5,z607]),(0,[z0,z2,z608,z3,z4,z5,z6]),(0,[z0,z237,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z31,z5,z254,z6]),(0,[z0,z2,z3,z609,z4,z5,z6]),(0,[z0,z2,z3,z4,z610,z5,z6])],[(0,[z611,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z56,z5,z6]),(0,[z0,z612,z2,z3,z4,z5,z6]),(0,[z0,z2,z613,z3,z4,z5,z6]),(0,[z0,z50,z2,z52,z3,z4,z5]),(0,[z614,z0,z2,z3,z4,z5,z6]),(0,[z615,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z616,z3,z4,z5,z6]),(0,[z0,z617,z2,z3,z4,z5,z6]),(1,[z0,z2,z29,z4,z5,z6]),(0,[z0,z379,z50,z2,z3,z4,z5])],[(0,[z0,z2,z307,z4,z114,z5,z6]),(0,[z0,z2,z3,z618,z4,z5,z6]),(0,[z0,z619,z2,z3,z4,z5,z6]),(0,[z620,z0,z2,z3,z4,z5,z6]),(0,[z0,z13,z2,z3,z23,z5,z6]),(1,[z0,z2,z3,z5,z574,z6]),(0,[z0,z482,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z621,z6])],[(0,[z49,z0,z2,z3,z4,z103,z6]),(0,[z0,z2,z3,z4,z5,z622,z6]),(0,[z0,z2,z623,z3,z4,z5,z6])],[(0,[z40,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z624,z5,z6]),(0,[z0,z3,z4,z31,z5,z199,z6]),(0,[z0,z2,z3,z4,z5,z254,z6]),(0,[z0,z2,z3,z4,z625,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z626,z6]),(0,[z0,z2,z3,z627,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z125,z5])],[(0,[z0,z396,z2,z3,z4,z5,z6]),(0,[z0,z50,z88,z2,z3,z4,z5]),(0,[z0,z50,z2,z3,z4,z8,z5]),(0,[z628,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z91,z6,z26])],[(0,[z87,z0,z3,z14,z4,z5,z6]),(0,[z629,z0,z2,z3,z4,z5,z6]),(0,[z0,z7,z2,z75,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z630]),(1,[z0,z177,z2,z3,z5,z73])],[(0,[z0,z2,z3,z631,z4,z5,z6]),(0,[z106,z112,z0,z2,z4,z5,z6]),(1,[z0,z430,z3,z4,z5,z6]),(0,[z0,z271,z2,z3,z4,z5,z6]),(0,[z0,z83,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z632,z6]),(1,[z0,z424,z2,z3,z5,z6]),(0,[z27,z0,z2,z2,z3,z4,z5]),(0,[z0,z79,z2,z23,z4,z5,z6]),(0,[z0,z2,z3,z4,z633,z5,z6])],[(0,[z27,z136,z0,z2,z3,z4,z5]),(0,[z0,z12,z2,z3,z114,z5,z6]),(0,[z0,z2,z3,z4,z5,z492,z6]),(0,[z0,z2,z3,z4,z5,z199,z6]),(0,[z0,z2,z3,z4,z5,z463,z6]),(0,[z0,z50,z2,z3,z4,z5,z155]),(0,[z0,z634,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z94,z6]),(1,[z77,z2,z307,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z635,z6]),(0,[z0,z2,z3,z4,z636,z5,z6]),(0,[z0,z50,z2,z3,z4,z31,z5]),(0,[z0,z637,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z638,z5,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z639,z4,z5,z6]),(0,[z0,z2,z640,z3,z4,z5,z6]),(0,[z0,z2,z229,z3,z4,z5,z155]),(0,[z0,z2,z3,z4,z5,z131,z6]),(0,[z0,z2,z641,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z642]),(0,[z0,z2,z643,z3,z4,z5,z6]),(1,[z0,z644,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z5,z221]),(0,[z0,z50,z2,z3,z4,z625,z5])]],
   [[(0,[z0,z2,z3,z4,z645,z5,z6]),(0,[z0,z2,z3,z4,z646,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z647])],[(0,[z0,z2,z3,z4,z5,z6,z648])],[(0,[z649,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z650,z5,z6]),(0,[z0,z52,z3,z4,z5,z254,z6]),(0,[z27,z0,z2,z3,z4,z5,z101]),(0,[z651,z0,z2,z3,z4,z5,z6]),(0,[z0,z392,z2,z4,z5,z6,z26])],[(0,[z0,z2,z46,z28,z3,z4,z6]),(0,[z652,z0,z2,z3,z4,z5,z6]),(0,[z327,z2,z3,z187,z4,z5,z6]),(0,[z27,z0,z35,z2,z3,z4,z5]),(0,[z0,z80,z2,z3,z8,z5,z6])],[(0,[z653,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z103,z5,z6]),(0,[z0,z2,z29,z4,z5,z199,z6]),(0,[z0,z644,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z36,z5,z6]),(0,[z0,z79,z305,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z654,z5,z6]),(0,[z0,z99,z2,z4,z5,z6,z98]),(0,[z0,z2,z3,z4,z655,z5,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z656]),(1,[z0,z2,z3,z4,z5,z607]),(0,[z657,z0,z2,z3,z4,z5,z6]),(0,[z0,z41,z2,z4,z56,z5,z6]),(0,[z0,z2,z3,z434,z4,z31,z5]),(0,[z0,z2,z3,z658,z4,z5,z6]),(0,[z128,z0,z2,z3,z4,z5,z26])],[(0,[z659,z0,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z307,z4,z5]),(0,[z0,z2,z3,z660,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z463,z199]),(0,[z0,z2,z3,z4,z661,z5,z6]),(0,[z0,z2,z3,z4,z5,z662,z6]),(0,[z0,z2,z3,z4,z8,z5,z6])],[(0,[z0,z3,z291,z4,z56,z5,z6]),(0,[z27,z0,z2,z3,z4,z44,z5]),(0,[z0,z305,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z25,z6])]],
   [[(0,[z663,z0,z2,z3,z4,z5,z6]),(1,[z106,z2,z257,z4,z5,z6]),(0,[z0,z2,z3,z664,z4,z5,z6]),(0,[z0,z2,z3,z4,z665,z5,z6])],[(0,[z666,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z667,z3,z4,z5,z6]),(0,[z0,z2,z52,z3,z4,z5,z6]),(0,[z112,z0,z50,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z100,z5,z6])],[(0,[z0,z50,z2,z3,z18,z4,z5]),(0,[z0,z50,z30,z2,z3,z4,z5]),(0,[z0,z2,z3,z668,z4,z5,z6]),(0,[z0,z2,z3,z4,z669,z5,z6]),(0,[z0,z2,z3,z4,z670,z5,z6])],[(0,[z0,z2,z3,z4,z671,z5,z6]),(0,[z0,z2,z75,z307,z4,z5,z6]),(0,[z0,z2,z3,z4,z672,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z673])],[(0,[z674,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z307,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z675]),(0,[z0,z12,z3,z4,z85,z5,z6]),(0,[z0,z2,z3,z4,z5,z676,z6]),(0,[z0,z677,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z56,z8,z5,z6]),(1,[z2,z3,z4,z5,z492,z6]),(0,[z0,z177,z2,z3,z4,z5,z101]),(0,[z0,z2,z3,z43,z4,z6,z26])],[(0,[z119,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z678,z6]),(0,[z0,z2,z3,z23,z187,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z679]),(0,[z0,z644,z2,z3,z4,z5,z199])],[(0,[z680,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z681,z4,z5,z6]),(0,[z0,z2,z3,z682,z4,z5,z6])]],
   [[(1,[z27,z0,z12,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z683]),(0,[z0,z7,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z684,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z685])],[(0,[z0,z2,z3,z686,z4,z5,z6]),(1,[z0,z133,z2,z3,z5,z6]),(0,[z0,z687,z2,z3,z4,z5,z6]),(0,[z0,z688,z2,z3,z4,z5,z6]),(0,[z0,z79,z7,z2,z3,z4,z6]),(0,[z0,z2,z3,z100,z4,z5,z101])],[(0,[z0,z28,z3,z4,z5,z254,z6]),(0,[z0,z2,z388,z3,z4,z5,z6]),(0,[z27,z0,z2,z3,z445,z4,z5]),(0,[z27,z0,z3,z4,z5,z6,z65])],[(0,[z27,z0,z88,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z689,z6]),(0,[z42,z0,z2,z3,z4,z5,z334]),(0,[z0,z2,z3,z690,z4,z5,z6]),(0,[z27,z0,z188,z2,z3,z4,z5]),(0,[z0,z691,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z692,z4,z5,z6]),(0,[z0,z2,z693,z3,z4,z5,z6]),(0,[z0,z2,z694,z3,z4,z5,z6])],[(0,[z0,z2,z3,z695,z4,z5,z6]),(0,[z0,z2,z3,z4,z696,z5,z6]),(0,[z0,z2,z697,z3,z4,z5,z6]),(0,[z0,z2,z3,z100,z4,z5,z73])],[(0,[z698,z0,z2,z3,z4,z5,z6]),(0,[z106,z0,z2,z257,z4,z5,z6]),(0,[z0,z699,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z155]),(0,[z700,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z701,z6]),(0,[z0,z2,z702,z3,z4,z5,z6]),(0,[z0,z2,z3,z120,z4,z5,z6]),(0,[z0,z50,z2,z3,z4,z5,z98]),(0,[z0,z2,z3,z4,z5,z6,z703])],[(0,[z0,z2,z3,z4,z5,z6,z607]),(0,[z87,z0,z2,z3,z4,z5,z94]),(0,[z0,z704,z2,z3,z4,z5,z6]),(1,[z327,z2,z3,z187,z5,z6]),(0,[z327,z0,z2,z3,z187,z5,z6]),(1,[z0,z292,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z574,z6]),(0,[z0,z2,z3,z705,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z3,z4,z5,z6,z707]),(0,[z0,z2,z3,z120,z8,z5]),(0,[z0,z2,z97,z4,z36,z6])],[(0,[z0,z708,z3,z4,z5,z6]),(0,[z0,z2,z23,z169,z5,z6]),(0,[z0,z3,z4,z5,z6,z709]),(0,[z0,z2,z3,z4,z5,z710]),(0,[z0,z2,z711,z3,z4,z5]),(0,[z0,z3,z4,z5,z712,z6]),(0,[z0,z2,z713,z3,z4,z5])],[(0,[z0,z714,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z715,z6]),(0,[z27,z0,z2,z102,z4,z5]),(0,[z0,z79,z2,z4,z90,z6]),(0,[z0,z2,z3,z8,z585,z6])],[(0,[z0,z35,z260,z4,z5,z6]),(0,[z27,z0,z596,z3,z4,z5]),(0,[z0,z2,z716,z4,z5,z6]),(0,[z0,z13,z50,z3,z14,z5]),(0,[z0,z2,z3,z5,z463,z236]),(0,[z0,z2,z4,z36,z717,z6])],[(0,[z0,z2,z3,z4,z5,z718]),(0,[z0,z206,z210,z3,z4,z5]),(1,[z0,z3,z4,z719,z6]),(0,[z0,z2,z3,z5,z574,z6]),(0,[z0,z3,z4,z5,z6,z720])],[(0,[z27,z0,z2,z285,z4,z5]),(0,[z0,z721,z2,z3,z5,z6]),(0,[z0,z13,z279,z14,z5,z6]),(0,[z27,z0,z2,z722,z4,z5]),(0,[z27,z0,z3,z4,z5,z131]),(0,[z0,z392,z2,z4,z5,z155])],[(0,[z0,z2,z723,z4,z5,z6]),(0,[z0,z41,z2,z114,z5,z6])],[(0,[z0,z322,z3,z291,z4,z6]),(0,[z231,z2,z3,z187,z5,z6]),(0,[z0,z50,z35,z18,z4,z5]),(0,[z112,z0,z52,z4,z5,z360]),(0,[z0,z3,z4,z5,z254,z221])]],
   [[(0,[z112,z0,z2,z95,z5,z6]),(0,[z112,z0,z724,z4,z5,z6]),(0,[z0,z7,z2,z446,z3,z6]),(0,[z0,z2,z3,z5,z725,z6])],[(0,[z119,z0,z430,z3,z5,z6]),(0,[z628,z2,z3,z187,z5,z6]),(0,[z0,z50,z2,z3,z726,z5]),(0,[z0,z177,z2,z3,z5,z73])],[(0,[z0,z2,z3,z727,z5,z6]),(0,[z0,z728,z2,z3,z4,z6]),(0,[z0,z2,z3,z729,z5,z6]),(0,[z0,z2,z3,z4,z5,z730]),(0,[z27,z0,z2,z3,z4,z731])],[(0,[z0,z2,z732,z4,z5,z6]),(0,[z112,z0,z52,z4,z5,z370]),(0,[z0,z2,z4,z203,z5,z15]),(0,[z27,z0,z3,z542,z4,z5]),(0,[z24,z27,z2,z3,z4,z5]),(0,[z0,z2,z733,z4,z5,z6]),(0,[z0,z734,z2,z3,z4,z5])],[(0,[z0,z728,z2,z3,z95,z6]),(0,[z0,z134,z2,z114,z5,z6]),(0,[z49,z50,z2,z3,z4,z196]),(0,[z0,z2,z4,z5,z735,z6]),(0,[z0,z30,z3,z4,z719,z6]),(0,[z614,z27,z0,z3,z4,z5]),(0,[z0,z2,z3,z736,z5,z6]),(0,[z0,z737,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z738])],[(0,[z0,z739,z2,z3,z5,z6]),(0,[z0,z430,z234,z4,z5,z6]),(0,[z27,z0,z2,z3,z4,z740]),(0,[z0,z392,z2,z4,z5,z38]),(0,[z0,z7,z2,z153,z6,z98])],[(0,[z0,z2,z3,z741,z4,z5]),(0,[z0,z742,z2,z3,z5,z6]),(0,[z0,z2,z743,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z221]),(0,[z211,z27,z0,z3,z4,z5]),(0,[z0,z644,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z131,z221]),(0,[z27,z0,z232,z3,z4,z5])],[(0,[z132,z285,z28,z4,z5,z6]),(0,[z0,z2,z3,z744,z5,z6]),(0,[z0,z2,z3,z745,z4,z5]),(0,[z0,z746,z3,z4,z5,z6]),(0,[z0,z2,z3,z747,z5,z6]),(0,[z106,z2,z748,z4,z5,z6]),(0,[z0,z749,z2,z3,z4,z5]),(0,[z750,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z751]),(0,[z27,z0,z217,z3,z4,z5]),(0,[z512,z2,z3,z4,z5,z104]),(0,[z27,z0,z392,z2,z4,z5])],[(0,[z680,z0,z12,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z752]),(0,[z753,z0,z3,z4,z5,z6]),(0,[z0,z79,z2,z4,z337,z6]),(0,[z2,z3,z4,z5,z6,z754]),(0,[z84,z0,z50,z3,z4,z5]),(0,[z0,z755,z2,z3,z4,z5]),(0,[z0,z2,z756,z4,z5,z6]),(1,[z0,z2,z3,z5,z757])],[(0,[z0,z2,z3,z758,z5,z6]),(0,[z0,z619,z2,z114,z5,z6])],[(0,[z27,z0,z396,z2,z3,z5]),(0,[z0,z2,z46,z285,z4,z6]),(0,[z77,z2,z748,z4,z5,z6]),(0,[z24,z644,z2,z3,z4,z5]),(0,[z128,z0,z2,z3,z43,z4])],[(0,[z0,z759,z2,z3,z5,z6]),(0,[z0,z760,z2,z3,z4,z5]),(0,[z27,z0,z14,z4,z203,z5]),(0,[z27,z0,z521,z3,z4,z5])],[(0,[z0,z761,z3,z4,z5,z6]),(0,[z211,z0,z2,z3,z4,z113])],[(0,[z27,z0,z379,z3,z4,z5])],[(0,[z0,z762,z2,z3,z4,z6]),(0,[z106,z2,z257,z4,z5,z6]),(0,[z0,z763,z3,z4,z5,z6]),(0,[z0,z764,z2,z3,z4,z5]),(0,[z0,z2,z765,z4,z5,z6]),(0,[z0,z2,z51,z142,z4,z6]),(0,[z0,z195,z3,z4,z5,z6]),(0,[z198,z0,z644,z3,z4,z199]),(0,[z198,z0,z50,z3,z4,z199]),(0,[z0,z2,z3,z4,z766,z5])]],
   [[(0,[z226,z0,z2,z46,z4,z6]),(0,[z0,z2,z3,z5,z767,z6]),(0,[z0,z3,z4,z5,z6,z200]),(0,[z27,z0,z383,z3,z4,z5]),(0,[z50,z2,z3,z4,z5,z450]),(0,[z0,z2,z3,z4,z62,z26])],[(0,[z413,z28,z3,z4,z5,z6]),(0,[z226,z0,z470,z2,z4,z5]),(0,[z0,z768,z3,z4,z5,z6]),(0,[z0,z2,z769,z4,z5,z6]),(0,[z0,z770,z2,z3,z4,z6]),(0,[z0,z50,z3,z4,z5,z131])],[(0,[z0,z2,z3,z4,z771,z6]),(0,[z0,z2,z3,z4,z5,z772]),(0,[z0,z424,z50,z2,z3,z5]),(0,[z0,z3,z4,z31,z5,z773]),(0,[z84,z0,z3,z4,z5,z155])],[(0,[z27,z77,z0,z35,z4,z5]),(0,[z0,z2,z3,z5,z774,z6]),(0,[z27,z0,z279,z14,z4,z5]),(0,[z198,z27,z0,z3,z4,z148])],[(0,[z2,z3,z4,z5,z492,z6]),(0,[z0,z2,z3,z4,z5,z775]),(0,[z0,z2,z776,z4,z5,z6]),(0,[z0,z777,z3,z4,z5,z6]),(0,[z316,z0,z50,z3,z4,z5]),(0,[z0,z177,z210,z3,z4,z5]),(0,[z0,z2,z444,z23,z5,z6]),(0,[z27,z0,z2,z4,z203,z5]),(0,[z0,z778,z2,z3,z5,z6]),(0,[z779,z0,z79,z3,z4,z5]),(0,[z0,z305,z195,z3,z4,z5])],[(0,[z0,z2,z3,z4,z780,z6]),(0,[z0,z2,z4,z5,z781,z6]),(0,[z61,z27,z0,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z782])],[(0,[z0,z2,z783,z4,z5,z6]),(0,[z0,z430,z3,z304,z4,z6]),(0,[z0,z2,z3,z4,z5,z784]),(0,[z0,z482,z50,z3,z4,z5]),(0,[z0,z785,z3,z4,z5,z6])],[(0,[z27,z0,z133,z2,z3,z5]),(0,[z0,z2,z3,z786,z5,z6]),(1,[z2,z3,z787,z5,z6]),(0,[z0,z50,z3,z4,z5,z439]),(0,[z27,z0,z421,z3,z4,z5]),(0,[z27,z0,z12,z3,z4,z5]),(0,[z0,z247,z12,z2,z3,z6]),(0,[z198,z0,z29,z4,z199,z6]),(0,[z198,z0,z4,z475,z199,z6]),(0,[z0,z788,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z789,z4,z5,z6]),(0,[z132,z0,z396,z3,z5,z6]),(0,[z0,z133,z2,z3,z5,z6]),(0,[z0,z2,z790,z3,z4,z5]),(0,[z0,z791,z3,z4,z5,z6]),(0,[z0,z792,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z793]),(0,[z249,z188,z2,z3,z4,z5]),(0,[z0,z80,z2,z794,z5,z6])],[(0,[z0,z2,z3,z795,z5,z6]),(0,[z0,z2,z3,z126,z5,z6]),(0,[z0,z2,z796,z4,z5,z6])],[(0,[z0,z2,z257,z95,z5,z6]),(0,[z0,z2,z3,z797,z5,z6]),(0,[z0,z35,z510,z4,z5,z6]),(0,[z0,z424,z2,z475,z5,z6])],[(0,[z0,z2,z3,z4,z5,z798]),(0,[z799,z0,z2,z3,z4,z5]),(0,[z27,z0,z12,z3,z14,z5]),(0,[z0,z2,z229,z179,z4,z5]),(0,[z0,z800,z2,z3,z4,z5])],[(0,[z0,z2,z801,z4,z5,z6]),(0,[z77,z2,z667,z4,z5,z6]),(0,[z0,z7,z2,z51,z4,z6]),(0,[z2,z3,z802,z4,z5,z6]),(0,[z0,z3,z4,z719,z199,z6]),(0,[z0,z50,z243,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z803]),(0,[z84,z278,z3,z4,z5,z6])],[(0,[z0,z2,z406,z4,z36,z6]),(0,[z0,z804,z3,z4,z5,z6]),(0,[z27,z0,z667,z3,z4,z5]),(0,[z27,z0,z699,z3,z4,z5]),(0,[z0,z50,z2,z4,z5,z91]),(0,[z0,z292,z2,z3,z5,z6]),(0,[z0,z2,z3,z100,z5,z757])],[(0,[z0,z805,z2,z4,z5,z6]),(0,[z0,z806,z2,z4,z5,z6]),(0,[z198,z27,z0,z3,z4,z125]),(0,[z0,z2,z3,z807,z5,z6]),(0,[z27,z0,z2,z97,z4,z36])]],
   [[(0,[z49,z2,z3,z4,z429,z6]),(0,[z0,z2,z234,z4,z5,z6]),(0,[z0,z2,z3,z120,z304,z4]),(0,[z0,z808,z3,z4,z5,z6]),(0,[z2,z809,z3,z4,z5,z6]),(0,[z0,z810,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z266,z6])],[(0,[z0,z2,z3,z811,z5,z6]),(0,[z2,z257,z748,z4,z5,z6]),(0,[z0,z812,z2,z3,z4,z5]),(0,[z27,z0,z3,z4,z576,z5]),(0,[z0,z2,z3,z813,z5,z6])],[(0,[z24,z2,z3,z4,z5,z6]),(0,[z0,z349,z2,z285,z4,z5]),(0,[z0,z814,z3,z4,z5,z6]),(0,[z0,z83,z52,z3,z4,z5])],[(0,[z27,z0,z28,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z815]),(0,[z0,z2,z3,z816,z4,z5]),(0,[z2,z3,z4,z103,z64,z6]),(0,[z0,z30,z3,z4,z31,z6]),(0,[z0,z195,z3,z4,z5,z26]),(0,[z278,z2,z4,z5,z91,z6]),(0,[z84,z3,z4,z5,z450,z6])],[(0,[z0,z396,z2,z285,z5,z6]),(0,[z0,z124,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z817,z6]),(0,[z27,z0,z7,z12,z3,z5]),(0,[z0,z2,z4,z36,z123,z6])],[(0,[z132,z568,z3,z4,z5,z6]),(0,[z0,z3,z14,z5,z6,z190]),(0,[z0,z2,z3,z818,z4,z5]),(0,[z819,z0,z3,z4,z5,z6])],[(0,[z27,z0,z285,z3,z4,z5]),(0,[z0,z820,z2,z3,z5,z6]),(0,[z27,z119,z0,z12,z3,z5]),(0,[z112,z0,z52,z415,z5,z6]),(0,[z0,z379,z2,z3,z625,z5]),(0,[z0,z50,z2,z4,z5,z153]),(0,[z0,z2,z3,z821,z5,z6])],[(0,[z0,z2,z3,z822,z5,z6]),(0,[z0,z2,z3,z4,z5,z823]),(0,[z27,z0,z2,z3,z5,z236]),(0,[z824,z50,z2,z3,z4,z5]),(0,[z0,z825,z2,z4,z5,z6]),(0,[z0,z2,z3,z5,z757,z101])]],
   [[(0,[z0,z12,z3,z345,z5,z6]),(0,[z0,z133,z50,z2,z3,z5]),(0,[z0,z826,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z827,z6]),(0,[z27,z0,z350,z3,z4,z5]),(0,[z0,z35,z2,z415,z5,z6]),(0,[z0,z2,z3,z4,z5,z828]),(0,[z0,z2,z279,z4,z5,z180]),(0,[z0,z3,z4,z31,z5,z463])],[(0,[z0,z829,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z830,z6]),(0,[z0,z2,z3,z5,z831,z6])],[(0,[z0,z2,z3,z4,z731,z6]),(0,[z27,z0,z702,z3,z4,z5]),(0,[z0,z30,z382,z3,z4,z6]),(0,[z27,z0,z35,z4,z114,z5]),(0,[z0,z54,z2,z114,z5,z6])],[(0,[z106,z27,z0,z35,z4,z5]),(0,[z0,z2,z3,z4,z5,z832]),(0,[z0,z2,z833,z3,z4,z5]),(0,[z27,z0,z140,z3,z4,z5]),(0,[z68,z206,z2,z3,z4,z5])],[(0,[z0,z247,z2,z3,z56,z6]),(0,[z0,z2,z3,z4,z5,z834]),(0,[z0,z2,z3,z4,z5,z835]),(0,[z0,z3,z4,z31,z719,z6]),(0,[z0,z2,z4,z717,z111,z6]),(0,[z0,z3,z4,z44,z131,z26])],[(0,[z27,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z5,z836,z6]),(0,[z0,z837,z3,z4,z5,z6]),(0,[z0,z2,z4,z203,z5,z180]),(0,[z0,z292,z50,z2,z3,z5]),(0,[z0,z838,z2,z3,z4,z5]),(0,[z0,z177,z2,z3,z5,z757])],[(0,[z0,z2,z3,z5,z839,z6]),(0,[z0,z2,z3,z840,z5,z6]),(0,[z2,z3,z4,z5,z841,z6]),(0,[z198,z0,z3,z4,z5,z463])]],
   [[(0,[z0,z349,z396,z2,z3,z5]),(0,[z40,z0,z349,z2,z3,z4]),(0,[z0,z2,z842,z4,z5,z6]),(0,[z27,z0,z2,z3,z95,z5]),(0,[z0,z843,z3,z4,z5,z6]),(0,[z0,z247,z50,z2,z3,z4])],[(0,[z0,z2,z3,z4,z844,z6]),(0,[z0,z80,z2,z95,z5,z6]),(0,[z0,z2,z3,z4,z845,z6]),(0,[z0,z2,z3,z4,z5,z846]),(0,[z0,z2,z3,z847,z5,z6]),(0,[z0,z3,z100,z5,z340,z101])],[],[(0,[z603,z2,z257,z4,z5,z6]),(0,[z0,z2,z3,z53,z5,z6]),(0,[z0,z2,z724,z4,z5,z6]),(0,[z0,z3,z14,z848,z5,z6]),(0,[z27,z0,z3,z4,z5,z416]),(0,[z198,z0,z3,z4,z719,z6]),(0,[z0,z50,z2,z97,z4,z36]),(0,[z0,z2,z3,z4,z253,z26])],[(0,[z0,z2,z4,z5,z849,z6]),(0,[z27,z0,z424,z2,z3,z5]),(0,[z490,z512,z2,z3,z4,z5]),(0,[z27,z0,z2,z850,z4,z5]),(0,[z0,z305,z4,z5,z200,z155])],[(0,[z0,z2,z3,z4,z851,z6]),(0,[z132,z761,z3,z4,z5,z6]),(0,[z27,z0,z459,z3,z4,z5]),(0,[z0,z3,z4,z5,z254,z852]),(0,[z853,z2,z3,z4,z5,z6])],[(0,[z27,z0,z455,z3,z4,z5]),(0,[z0,z2,z4,z5,z6,z854]),(0,[z2,z3,z787,z4,z5,z6]),(0,[z27,z0,z174,z3,z4,z5]),(0,[z0,z3,z4,z5,z855,z38]),(0,[z2,z4,z5,z91,z450,z6])],[(0,[z0,z314,z3,z4,z5,z6]),(0,[z0,z210,z3,z100,z4,z5]),(0,[z0,z2,z856,z3,z4,z5]),(0,[z324,z0,z12,z3,z5,z6]),(0,[z27,z0,z3,z4,z344,z5]),(0,[z857,z2,z3,z4,z5,z6]),(0,[z0,z80,z2,z606,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z858]),(0,[z859,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z5,z860,z6]),(0,[z27,z0,z3,z4,z5,z426]),(0,[z0,z2,z861,z4,z5,z6]),(0,[z0,z50,z2,z3,z5,z574])],[(0,[z0,z41,z2,z304,z4,z6]),(0,[z27,z0,z35,z32,z4,z5]),(0,[z27,z0,z554,z3,z4,z5]),(0,[z0,z79,z292,z2,z4,z6]),(0,[z84,z0,z4,z5,z91,z6])],[(1,[z27,z0,z285,z4,z5]),(0,[z0,z862,z430,z3,z4,z5]),(0,[z0,z2,z3,z100,z672,z5]),(0,[z27,z0,z402,z3,z4,z5]),(0,[z0,z2,z794,z114,z5,z6])],[(0,[z0,z35,z2,z95,z5,z6]),(0,[z0,z2,z146,z214,z5,z6]),(0,[z0,z35,z724,z4,z5,z6]),(0,[z0,z35,z697,z4,z5,z6]),(0,[z27,z0,z3,z4,z515,z5]),(0,[z27,z0,z292,z2,z3,z5]),(0,[z0,z50,z2,z3,z4,z96]),(0,[z0,z177,z2,z3,z625,z5]),(0,[z0,z50,z3,z4,z5,z852]),(1,[z0,z2,z4,z717,z6])],[(0,[z0,z2,z46,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z863]),(0,[z0,z349,z133,z2,z3,z5]),(0,[z27,z0,z2,z3,z415,z5]),(0,[z0,z2,z3,z415,z5,z370]),(0,[z0,z2,z3,z848,z5,z6]),(0,[z27,z0,z2,z864,z4,z5]),(0,[z0,z2,z3,z4,z5,z852]),(0,[z865,z2,z3,z4,z5,z6])],[(0,[z226,z0,z396,z2,z5,z6]),(0,[z0,z430,z3,z23,z5,z6]),(0,[z779,z0,z3,z4,z5,z38])],[(0,[z27,z0,z3,z4,z5,z579]),(0,[z27,z0,z2,z3,z76,z5]),(0,[z2,z3,z4,z5,z846,z6]),(0,[z112,z0,z4,z5,z465,z6]),(0,[z198,z0,z3,z4,z148,z6]),(0,[z0,z2,z229,z4,z5,z866]),(0,[z0,z867,z2,z4,z5,z6])],[(0,[z0,z2,z146,z126,z5,z6]),(0,[z27,z0,z3,z53,z4,z5]),(0,[z27,z0,z3,z4,z5,z360]),(0,[z27,z0,z12,z3,z264,z5]),(0,[z0,z2,z3,z5,z236,z6]),(0,[z435,z0,z2,z32,z4,z5]),(0,[z27,z0,z2,z75,z23,z5]),(0,[z392,z2,z4,z5,z450,z6])]],
   [[(0,[z40,z88,z2,z3,z4,z6]),(0,[z0,z210,z3,z4,z5,z104]),(0,[z0,z3,z4,z5,z6,z340]),(0,[z0,z2,z3,z4,z5,z868])],[(0,[z0,z2,z3,z869,z5,z6]),(0,[z27,z0,z46,z28,z3,z4]),(0,[z0,z234,z291,z4,z5,z6]),(0,[z0,z2,z279,z4,z5,z15]),(0,[z27,z0,z3,z4,z253,z5]),(0,[z251,z0,z2,z3,z264,z5]),(0,[z0,z79,z50,z2,z4,z111])],[(0,[z0,z133,z2,z46,z3,z6]),(0,[z2,z3,z4,z870,z5,z6]),(0,[z27,z0,z3,z4,z5,z773]),(0,[z27,z0,z2,z3,z4,z851]),(0,[z0,z247,z2,z75,z3,z6])],[(0,[z0,z133,z470,z2,z3,z5]),(0,[z0,z2,z146,z4,z5,z6]),(0,[z0,z871,z3,z4,z5,z6]),(0,[z198,z0,z3,z236,z199,z6]),(0,[z0,z79,z2,z4,z111,z6])],[(0,[z27,z0,z2,z46,z3,z4]),(0,[z0,z872,z3,z4,z5,z6]),(0,[z0,z13,z2,z407,z5,z6]),(0,[z0,z2,z3,z873,z5,z6]),(0,[z0,z2,z3,z4,z874,z6]),(0,[z27,z0,z543,z3,z4,z5]),(0,[z27,z0,z444,z3,z4,z5]),(0,[z27,z0,z2,z279,z4,z5]),(0,[z24,z2,z3,z5,z236,z6]),(0,[z128,z84,z0,z3,z4,z5])],[(0,[z0,z3,z14,z289,z5,z6]),(0,[z27,z0,z279,z3,z4,z5])],[(0,[z106,z50,z2,z257,z4,z5]),(0,[z327,z240,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z96,z6]),(0,[z0,z2,z3,z4,z5,z875]),(0,[z0,z7,z99,z2,z5,z6]),(0,[z0,z482,z3,z100,z5,z101])],[(0,[z0,z2,z3,z4,z876,z6]),(0,[z0,z41,z50,z2,z4,z5]),(0,[z2,z3,z187,z787,z5,z6]),(0,[z27,z0,z2,z146,z4,z5]),(0,[z0,z3,z4,z31,z377,z6]),(0,[z0,z79,z7,z80,z2,z6]),(0,[z0,z79,z2,z4,z499,z6])]],
   [[(0,[z40,z27,z0,z3,z4,z6]),(0,[z0,z2,z877,z4,z5,z6]),(0,[z0,z79,z2,z4,z500,z6]),(0,[z0,z878,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z879,z6]),(0,[z0,z292,z2,z36,z5,z6])],[(0,[z0,z2,z3,z880,z5,z6]),(0,[z27,z119,z2,z3,z56,z5]),(0,[z0,z881,z2,z3,z4,z6]),(0,[z112,z0,z247,z2,z4,z6]),(0,[z0,z2,z3,z118,z5,z73]),(0,[z0,z99,z2,z142,z4,z6])],[(0,[z132,z46,z28,z3,z4,z6]),(0,[z27,z0,z129,z3,z4,z5]),(0,[z147,z2,z3,z4,z5,z104]),(0,[z0,z12,z3,z215,z85,z5]),(0,[z27,z0,z3,z4,z5,z225]),(0,[z2,z3,z4,z5,z882,z6]),(0,[z0,z883,z3,z4,z5,z6])],[(0,[z0,z124,z2,z234,z4,z5])],[(0,[z0,z2,z3,z4,z5,z884]),(0,[z0,z3,z4,z5,z885,z6]),(0,[z0,z12,z20,z3,z5,z6]),(0,[z0,z2,z29,z4,z5,z463]),(0,[z0,z2,z4,z475,z5,z463]),(0,[z886,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z887,z5,z6]),(0,[z0,z2,z3,z44,z227,z26])],[(0,[z0,z2,z3,z5,z888,z6]),(0,[z147,z2,z3,z4,z5,z846]),(0,[z0,z2,z889,z4,z5,z6]),(0,[z0,z2,z3,z100,z264,z5]),(0,[z45,z2,z174,z3,z4,z5]),(0,[z0,z392,z2,z4,z5,z25])],[(0,[z27,z0,z3,z559,z4,z5]),(0,[z49,z346,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z717,z6])],[(0,[z49,z149,z2,z3,z4,z6]),(0,[z0,z2,z890,z4,z5,z6]),(0,[z0,z41,z291,z4,z5,z6]),(0,[z327,z27,z2,z3,z187,z5]),(0,[z27,z0,z3,z4,z5,z486])]],
   [[(0,[z27,z0,z210,z3,z4,z5]),(0,[z0,z50,z2,z3,z415,z5]),(0,[z27,z0,z3,z4,z5,z151]),(0,[z27,z0,z2,z3,z281,z5]),(0,[z0,z80,z2,z669,z5,z6]),(1,[z0,z2,z3,z6,z738])],[(0,[z0,z2,z3,z4,z5,z891]),(0,[z119,z2,z3,z56,z5,z6]),(0,[z0,z50,z2,z102,z4,z5]),(0,[z0,z644,z2,z4,z475,z5]),(0,[z0,z247,z80,z2,z4,z6]),(0,[z0,z2,z3,z5,z892,z6])],[(0,[z0,z2,z3,z4,z5,z893]),(0,[z511,z27,z0,z3,z4,z5]),(0,[z278,z2,z3,z4,z5,z6]),(0,[z27,z0,z2,z4,z894,z5]),(0,[z502,z0,z2,z3,z4,z125]),(0,[z0,z7,z2,z3,z669,z6])],[(0,[z119,z124,z2,z3,z56,z5]),(0,[z27,z0,z2,z3,z126,z5]),(0,[z27,z0,z411,z3,z4,z5]),(0,[z0,z3,z215,z14,z4,z5]),(0,[z0,z424,z2,z3,z5,z463]),(0,[z0,z99,z50,z2,z4,z5])],[(0,[z27,z0,z396,z3,z4,z5]),(0,[z0,z50,z2,z285,z4,z5]),(0,[z119,z2,z234,z56,z5,z6]),(0,[z0,z895,z3,z4,z5,z6]),(0,[z27,z0,z2,z896,z4,z5]),(0,[z0,z2,z3,z43,z4,z125]),(0,[z0,z2,z897,z4,z5,z6])],[(0,[z0,z7,z430,z3,z5,z6]),(0,[z27,z0,z2,z234,z4,z5]),(0,[z27,z0,z3,z4,z485,z5]),(0,[z27,z0,z3,z4,z5,z465]),(0,[z898,z2,z3,z4,z5,z6])],[(0,[z132,z351,z3,z4,z5,z6]),(0,[z0,z2,z3,z304,z126,z6]),(0,[z112,z0,z4,z515,z5,z6]),(0,[z27,z0,z3,z14,z4,z5]),(0,[z27,z0,z3,z4,z310,z5]),(0,[z27,z0,z3,z4,z5,z501])],[(0,[z0,z430,z3,z120,z4,z5]),(0,[z0,z2,z3,z899,z4,z5]),(0,[z0,z900,z2,z4,z5,z6]),(0,[z27,z2,z3,z4,z5,z492]),(0,[z0,z2,z3,z4,z5,z773]),(0,[z0,z3,z4,z5,z6,z901]),(0,[z0,z902,z2,z3,z5,z6]),(0,[z0,z2,z4,z5,z866,z155]),(0,[z0,z3,z4,z5,z6,z903])]],
   [[(0,[z0,z2,z3,z214,z5,z6]),(0,[z0,z322,z41,z2,z4,z6]),(0,[z0,z3,z4,z5,z904,z6]),(0,[z0,z2,z3,z215,z4,z5]),(0,[z0,z905,z3,z4,z5,z6])],[(0,[z0,z2,z906,z3,z4,z5]),(0,[z0,z7,z2,z3,z6,z423]),(0,[z0,z2,z3,z907,z5,z6]),(0,[z0,z2,z908,z4,z5,z6])],[(0,[z27,z0,z3,z4,z570,z5]),(0,[z27,z0,z2,z407,z4,z5]),(0,[z0,z2,z3,z142,z126,z6]),(0,[z27,z0,z12,z3,z8,z5]),(0,[z0,z2,z3,z909,z4,z5]),(0,[z27,z0,z3,z448,z4,z5]),(0,[z27,z0,z598,z3,z4,z5]),(0,[z50,z2,z809,z3,z4,z5]),(0,[z0,z910,z2,z3,z4,z5]),(0,[z0,z2,z911,z4,z5,z6]),(0,[z0,z7,z99,z2,z6,z98])],[(0,[z27,z0,z912,z3,z4,z5]),(0,[z0,z2,z913,z4,z5,z6]),(0,[z0,z914,z3,z4,z5,z6]),(0,[z0,z2,z3,z915,z5,z6]),(0,[z27,z0,z619,z3,z4,z5]),(0,[z27,z0,z640,z3,z4,z5]),(0,[z0,z79,z2,z574,z111,z6])],[(0,[z226,z27,z0,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z916]),(0,[z0,z3,z4,z917,z5,z6]),(0,[z0,z322,z2,z3,z120,z4]),(0,[z147,z210,z3,z4,z5,z104]),(0,[z27,z0,z2,z3,z5,z227]),(0,[z0,z50,z694,z3,z4,z5]),(0,[z0,z2,z75,z5,z368,z6])],[(0,[z0,z2,z3,z4,z6,z918]),(0,[z919,z0,z2,z3,z4,z5]),(0,[z0,z920,z2,z4,z5,z6]),(0,[z0,z3,z5,z227,z131,z6])],[(0,[z0,z2,z3,z921,z5,z6]),(0,[z0,z2,z3,z922,z5,z6]),(0,[z0,z923,z2,z3,z4,z6]),(0,[z0,z2,z407,z56,z5,z6]),(0,[z924,z0,z2,z3,z4,z5]),(0,[z136,z2,z3,z213,z4,z6]),(0,[z0,z2,z339,z114,z5,z6])],[(0,[z132,z50,z28,z3,z4,z5]),(0,[z87,z0,z396,z3,z5,z6]),(0,[z0,z2,z3,z925,z5,z6]),(0,[z0,z2,z748,z4,z5,z6]),(0,[z0,z926,z3,z4,z5,z6]),(0,[z0,z322,z50,z2,z3,z4]),(0,[z42,z2,z3,z682,z4,z5]),(0,[z0,z2,z4,z5,z927,z6]),(0,[z27,z0,z2,z29,z4,z5]),(0,[z278,z2,z3,z281,z5,z6])]],
   [[(0,[z119,z2,z3,z304,z56,z6]),(0,[z0,z430,z50,z3,z4,z5]),(0,[z0,z41,z2,z23,z5,z6]),(0,[z49,z2,z3,z4,z196,z6]),(0,[z0,z3,z4,z5,z928,z6]),(0,[z0,z3,z848,z85,z5,z6]),(0,[z0,z3,z4,z5,z131,z6]),(0,[z0,z30,z3,z434,z4,z31]),(0,[z0,z2,z929,z3,z4,z5])],[(0,[z27,z0,z396,z28,z3,z5]),(0,[z0,z2,z3,z930,z5,z6]),(0,[z0,z931,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z932,z6]),(0,[z0,z2,z3,z4,z933,z6])],[(0,[z40,z27,z0,z28,z3,z4]),(0,[z0,z2,z3,z4,z5,z934]),(0,[z0,z79,z292,z2,z111,z6]),(0,[z0,z935,z3,z4,z5,z6]),(0,[z84,z0,z3,z4,z5,z25]),(0,[z0,z2,z281,z5,z91,z6])],[(0,[z27,z0,z285,z4,z5,z6]),(0,[z40,z0,z50,z2,z3,z4]),(0,[z0,z724,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z936]),(0,[z0,z322,z430,z3,z4,z6]),(0,[z147,z314,z3,z4,z5,z104]),(0,[z0,z83,z35,z18,z4,z5]),(0,[z0,z2,z3,z4,z5,z937]),(0,[z0,z2,z850,z4,z5,z6]),(0,[z0,z50,z2,z3,z281,z5]),(0,[z938,z2,z3,z4,z5,z6])],[(0,[z77,z50,z2,z307,z4,z5]),(0,[z0,z2,z3,z4,z939,z6]),(0,[z0,z3,z4,z5,z852,z65])],[(0,[z0,z2,z3,z4,z5,z940]),(0,[z0,z247,z35,z2,z4,z6]),(0,[z0,z2,z941,z4,z5,z6]),(0,[z27,z0,z30,z3,z4,z31]),(0,[z27,z0,z50,z3,z4,z5]),(1,[z0,z79,z292,z2,z6])],[(0,[z0,z2,z3,z4,z5,z942]),(0,[z147,z2,z174,z3,z4,z5]),(0,[z943,z0,z2,z3,z4,z6]),(0,[z198,z3,z4,z492,z199,z6]),(0,[z27,z0,z2,z941,z4,z5])]],
   [[(0,[z84,z0,z3,z4,z5,z6]),(0,[z27,z0,z464,z3,z4,z5]),(0,[z0,z944,z2,z3,z4,z5])],[(0,[z0,z349,z2,z46,z3,z4]),(0,[z0,z945,z3,z4,z5,z6]),(0,[z42,z2,z3,z4,z5,z846]),(0,[z0,z946,z2,z3,z5,z6]),(0,[z0,z2,z947,z3,z4,z5])],[(0,[z0,z285,z4,z5,z254,z6]),(0,[z0,z2,z3,z53,z5,z360]),(0,[z27,z0,z3,z4,z5,z288]),(0,[z0,z2,z3,z5,z73,z535])],[(0,[z0,z2,z3,z5,z6,z948]),(0,[z949,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z950,z5,z6]),(0,[z0,z50,z2,z4,z203,z5]),(0,[z0,z50,z3,z4,z5,z254]),(0,[z0,z951,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z866])],[(0,[z952,z0,z2,z3,z4,z6]),(0,[z0,z953,z2,z3,z4,z5]),(0,[z0,z2,z165,z23,z5,z6]),(0,[z0,z2,z3,z954,z4,z5]),(0,[z27,z0,z3,z4,z5,z621])],[(0,[z0,z2,z3,z281,z5,z6])],[(0,[z0,z470,z2,z285,z4,z5]),(0,[z0,z2,z3,z955,z5,z6]),(0,[z0,z687,z2,z114,z5,z6]),(0,[z0,z2,z956,z4,z5,z6]),(0,[z27,z0,z2,z3,z53,z5]),(0,[z24,z198,z3,z4,z199,z6])],[(0,[z0,z88,z3,z4,z5,z94]),(0,[z0,z12,z3,z4,z5,z94]),(0,[z0,z2,z957,z4,z5,z6]),(0,[z27,z0,z3,z4,z5,z15]),(0,[z0,z2,z958,z4,z5,z6]),(0,[z27,z0,z454,z3,z4,z5]),(0,[z0,z959,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z44,z26])]],
   [[(0,[z132,z349,z28,z3,z4,z5]),(0,[z0,z2,z912,z3,z4,z5]),(0,[z27,z0,z599,z3,z4,z5]),(0,[z0,z2,z3,z5,z960,z6]),(0,[z27,z0,z35,z445,z4,z5]),(0,[z0,z2,z3,z4,z740,z6]),(0,[z27,z0,z3,z4,z31,z5]),(0,[z0,z961,z2,z3,z4,z5])],[(0,[z27,z0,z962,z3,z4,z5]),(0,[z27,z0,z2,z3,z142,z8]),(0,[z0,z2,z4,z5,z25,z866]),(0,[z0,z2,z4,z963,z5,z6])],[(0,[z0,z210,z3,z4,z5,z6]),(0,[z132,z396,z28,z3,z5,z6]),(0,[z0,z470,z2,z46,z3,z4]),(0,[z77,z508,z2,z4,z5,z6]),(0,[z27,z0,z691,z3,z4,z5]),(0,[z0,z2,z3,z4,z964,z6]),(0,[z0,z2,z4,z5,z25,z534]),(0,[z0,z965,z3,z4,z5,z6])],[(0,[z0,z2,z3,z966,z5,z6]),(0,[z119,z2,z102,z56,z5,z6]),(0,[z0,z50,z2,z29,z4,z5]),(0,[z27,z0,z2,z3,z4,z879]),(0,[z0,z2,z3,z100,z5,z39]),(0,[z0,z7,z99,z2,z4,z6])],[(0,[z132,z40,z28,z3,z4,z6]),(0,[z77,z2,z307,z95,z5,z6]),(0,[z0,z2,z3,z304,z4,z6]),(0,[z0,z2,z3,z304,z8,z6]),(0,[z0,z3,z4,z5,z6,z967]),(0,[z0,z968,z2,z3,z5,z6]),(0,[z27,z0,z35,z75,z4,z5]),(0,[z27,z0,z52,z3,z415,z5]),(0,[z0,z969,z2,z3,z4,z5]),(0,[z0,z80,z2,z96,z114,z6])],[(0,[z27,z0,z88,z3,z4,z5]),(0,[z0,z210,z3,z4,z5,z334]),(0,[z0,z482,z3,z4,z5,z6]),(0,[z0,z13,z3,z848,z5,z6])],[(0,[z27,z88,z28,z3,z4,z5]),(0,[z0,z2,z970,z4,z5,z6]),(0,[z0,z2,z3,z971,z4,z6]),(0,[z2,z3,z4,z5,z104,z846]),(0,[z0,z3,z4,z848,z5,z6]),(0,[z0,z2,z3,z4,z5,z972])],[(0,[z0,z2,z3,z973,z5,z6]),(0,[z0,z2,z3,z974,z5,z6]),(0,[z106,z359,z2,z4,z5,z6]),(0,[z0,z2,z234,z304,z4,z6]),(0,[z27,z0,z468,z3,z4,z5]),(0,[z2,z3,z4,z5,z933,z6]),(0,[z0,z2,z3,z4,z5,z975]),(0,[z27,z2,z3,z4,z5,z882]),(0,[z0,z80,z50,z2,z114,z5]),(0,[z0,z247,z2,z3,z4,z6]),(0,[z0,z2,z3,z8,z277,z6]),(0,[z0,z2,z97,z4,z176,z6])]],
   [[(0,[z0,z2,z285,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z976]),(0,[z0,z2,z3,z971,z95,z6]),(0,[z2,z748,z307,z4,z5,z6]),(0,[z198,z0,z568,z3,z4,z6]),(0,[z27,z0,z382,z3,z4,z5]),(0,[z0,z2,z3,z142,z8,z6])],[(0,[z132,z470,z28,z3,z4,z5]),(0,[z40,z0,z2,z285,z4,z6]),(0,[z0,z977,z2,z4,z5,z6]),(0,[z352,z27,z0,z3,z4,z5]),(0,[z0,z2,z4,z894,z5,z6]),(1,[z0,z7,z99,z2,z6])],[(0,[z0,z2,z3,z4,z5,z978]),(0,[z0,z41,z2,z120,z4,z5]),(0,[z27,z0,z271,z3,z4,z5]),(0,[z0,z305,z2,z445,z4,z5]),(0,[z0,z2,z3,z979,z4,z5])],[(0,[z0,z2,z3,z4,z980,z6]),(0,[z2,z3,z4,z103,z336,z6]),(0,[z2,z981,z3,z4,z5,z6]),(0,[z27,z0,z3,z4,z5,z340]),(0,[z0,z2,z3,z448,z5,z101])],[(0,[z0,z2,z3,z4,z982,z6]),(0,[z27,z0,z35,z4,z36,z5]),(0,[z983,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z984,z5,z6]),(0,[z0,z2,z985,z4,z5,z6]),(0,[z0,z3,z4,z5,z340,z15]),(0,[z198,z0,z3,z4,z199,z6]),(0,[z0,z2,z3,z434,z4,z5]),(0,[z128,z0,z2,z3,z4,z113]),(1,[z0,z247,z80,z2,z6]),(0,[z0,z2,z3,z281,z44,z26])],[(0,[z0,z2,z986,z4,z5,z6]),(0,[z0,z2,z987,z4,z5,z6]),(0,[z0,z2,z3,z4,z988,z6]),(0,[z0,z124,z3,z291,z4,z5]),(0,[z49,z27,z2,z3,z4,z196]),(0,[z27,z0,z3,z391,z4,z5]),(0,[z27,z0,z270,z3,z4,z5]),(0,[z0,z989,z3,z4,z5,z6]),(0,[z990,z2,z3,z4,z5,z6]),(0,[z0,z482,z3,z100,z4,z5])],[(0,[z40,z0,z470,z2,z3,z4]),(0,[z27,z77,z2,z307,z4,z5]),(0,[z106,z2,z684,z4,z5,z6]),(0,[z0,z991,z3,z4,z5,z6]),(0,[z0,z2,z3,z992,z4,z5]),(0,[z0,z2,z3,z4,z993,z5]),(0,[z0,z50,z2,z3,z5,z236]),(0,[z0,z2,z3,z4,z5,z866]),(0,[z0,z7,z2,z3,z6,z738]),(0,[z84,z0,z392,z4,z5,z6])],[(0,[z40,z27,z0,z3,z4,z5]),(0,[z0,z2,z4,z5,z25,z38]),(0,[z0,z994,z2,z3,z4,z5]),(0,[z0,z2,z3,z5,z227,z6]),(0,[z3,z4,z5,z450,z131,z6])]],
   [[(0,[z226,z0,z349,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z995]),(0,[z0,z2,z3,z4,z5,z996]),(0,[z2,z748,z3,z4,z5,z6]),(0,[z0,z997,z2,z4,z5,z6]),(0,[z27,z2,z3,z4,z5,z450])],[(0,[z0,z2,z3,z4,z998,z6]),(0,[z0,z999,z3,z4,z5,z6]),(0,[z0,z2,z3,z1000,z4,z5]),(0,[z0,z52,z724,z4,z5,z6]),(1,[z27,z0,z279,z4,z5]),(0,[z1001,z2,z3,z4,z5,z6]),(0,[z0,z292,z2,z97,z3,z6])],[(0,[z0,z2,z1002,z3,z4,z6]),(0,[z0,z2,z102,z4,z5,z6]),(0,[z0,z2,z3,z4,z1003,z6]),(0,[z27,z0,z279,z4,z5,z6]),(0,[z0,z2,z4,z36,z394,z6])],[(0,[z0,z13,z3,z14,z5,z6]),(1,[z0,z3,z848,z5,z6]),(1,[z0,z3,z4,z5,z852]),(0,[z172,z0,z2,z107,z4,z5])],[(0,[z27,z0,z3,z4,z5,z584]),(0,[z2,z3,z4,z5,z846,z334]),(0,[z27,z0,z332,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z15]),(0,[z0,z2,z298,z4,z5,z25])],[(0,[z0,z50,z2,z3,z4,z5]),(0,[z0,z470,z3,z4,z5,z254]),(0,[z0,z2,z3,z4,z5,z1004]),(0,[z0,z2,z3,z4,z5,z1005]),(0,[z70,z2,z3,z56,z5,z6]),(0,[z112,z0,z52,z4,z5,z6]),(0,[z27,z0,z195,z3,z4,z5]),(0,[z0,z50,z158,z3,z4,z5]),(0,[z0,z79,z2,z181,z4,z6])],[(0,[z0,z2,z407,z187,z5,z6]),(0,[z27,z0,z2,z51,z4,z5]),(0,[z0,z2,z962,z3,z4,z5]),(0,[z198,z0,z3,z4,z463,z199]),(0,[z0,z79,z292,z2,z3,z6])],[(0,[z40,z0,z396,z2,z3,z6]),(0,[z0,z50,z2,z3,z95,z5]),(0,[z0,z2,z1006,z4,z5,z6]),(0,[z27,z0,z3,z291,z4,z5]),(0,[z0,z1007,z2,z4,z5,z6]),(0,[z0,z12,z388,z3,z85,z5]),(0,[z27,z0,z2,z3,z4,z939])]],
   [[(0,[z27,z0,z206,z3,z4,z5]),(0,[z0,z1008,z2,z4,z5,z6]),(0,[z27,z0,z12,z3,z85,z5]),(0,[z0,z1009,z2,z3,z4,z5])],[(0,[z0,z3,z291,z4,z5,z6]),(0,[z0,z3,z291,z4,z5,z803]),(0,[z0,z35,z17,z18,z4,z5]),(0,[z0,z2,z1010,z4,z5,z6]),(0,[z0,z1011,z3,z4,z5,z6]),(0,[z2,z3,z4,z44,z450,z26])],[(0,[z0,z2,z1012,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1013]),(0,[z24,z50,z2,z3,z4,z5]),(0,[z0,z2,z3,z43,z1014,z4])],[(0,[z0,z2,z3,z4,z5,z1015]),(0,[z0,z237,z2,z3,z4,z253]),(0,[z0,z2,z23,z794,z5,z6]),(0,[z0,z2,z3,z1016,z5,z6])],[(0,[z226,z0,z133,z2,z5,z6]),(0,[z0,z2,z4,z1017,z5,z6]),(0,[z0,z12,z2,z407,z5,z6]),(0,[z0,z7,z41,z2,z5,z6]),(0,[z27,z0,z314,z3,z4,z5]),(0,[z0,z2,z17,z3,z4,z5]),(0,[z0,z79,z2,z161,z4,z6])],[(0,[z77,z2,z307,z76,z5,z6]),(0,[z0,z2,z1018,z3,z4,z5]),(0,[z0,z430,z3,z8,z5,z6]),(0,[z0,z2,z1019,z4,z5,z6]),(0,[z27,z0,z3,z1020,z4,z5]),(0,[z27,z0,z3,z4,z5,z526])],[(0,[z0,z2,z3,z4,z1021,z6]),(0,[z0,z2,z1022,z3,z4,z5]),(0,[z27,z0,z3,z4,z5,z200]),(0,[z0,z2,z75,z23,z5,z6]),(0,[z0,z2,z1023,z3,z4,z5])],[(0,[z0,z2,z3,z4,z1024,z6]),(0,[z0,z2,z3,z1025,z5,z6]),(0,[z0,z124,z2,z3,z304,z4]),(0,[z27,z346,z0,z3,z4,z5]),(0,[z0,z2,z4,z36,z432,z6]),(0,[z2,z3,z4,z5,z6,z1026])]],
   [[(0,[z0,z2,z3,z1027,z5,z6]),(0,[z0,z3,z4,z5,z254,z360]),(0,[z0,z12,z3,z85,z5,z6]),(0,[z0,z2,z4,z5,z153,z6]),(0,[z0,z1028,z3,z4,z5,z6])],[(0,[z226,z0,z2,z4,z5,z6]),(0,[z0,z1029,z2,z3,z4,z6]),(0,[z27,z0,z2,z3,z214,z5]),(0,[z0,z52,z962,z3,z4,z5]),(0,[z2,z3,z4,z5,z463,z492]),(0,[z0,z2,z97,z4,z717,z6]),(0,[z0,z3,z281,z5,z131,z6])],[(0,[z0,z13,z14,z203,z5,z6]),(0,[z0,z2,z4,z5,z6,z866])],[(0,[z0,z2,z3,z1030,z5,z6]),(0,[z40,z0,z133,z2,z3,z6]),(0,[z0,z2,z3,z4,z5,z1031]),(0,[z0,z2,z3,z1032,z5,z6]),(0,[z0,z2,z3,z4,z5,z1033]),(0,[z42,z188,z2,z3,z4,z5]),(0,[z0,z177,z2,z3,z58,z5]),(0,[z0,z2,z1034,z3,z4,z5]),(0,[z0,z2,z864,z4,z5,z6]),(0,[z27,z0,z362,z3,z4,z5]),(0,[z27,z0,z623,z3,z4,z5])],[(0,[z0,z3,z1035,z4,z5,z6]),(0,[z27,z0,z3,z4,z655,z5]),(0,[z0,z2,z3,z4,z5,z242])],[(0,[z0,z396,z3,z5,z254,z6]),(0,[z0,z1036,z2,z3,z5,z6]),(0,[z0,z41,z2,z95,z5,z6]),(0,[z0,z50,z2,z3,z76,z5]),(0,[z0,z2,z388,z3,z4,z5]),(0,[z0,z2,z1037,z4,z5,z6]),(0,[z0,z482,z177,z3,z4,z5]),(0,[z278,z3,z4,z5,z131,z6])],[(0,[z0,z349,z2,z3,z4,z5]),(0,[z327,z2,z3,z787,z5,z6]),(0,[z0,z1038,z2,z3,z4,z5]),(0,[z0,z50,z2,z75,z23,z5]),(0,[z0,z50,z273,z3,z4,z5]),(0,[z0,z247,z2,z23,z4,z6]),(0,[z0,z392,z2,z4,z5,z6])],[(0,[z40,z0,z3,z4,z254,z6]),(0,[z0,z2,z3,z4,z5,z360]),(0,[z0,z3,z4,z5,z6,z1039]),(0,[z0,z2,z3,z1040,z4,z5]),(0,[z0,z2,z1041,z4,z5,z6])]],
   [[(0,[z0,z396,z2,z3,z5,z6]),(1,[z27,z0,z396,z3,z5]),(0,[z0,z2,z3,z1042,z5,z6]),(0,[z0,z3,z291,z4,z5,z832]),(0,[z0,z2,z3,z1043,z5,z6]),(0,[z0,z2,z4,z1044,z5,z6]),(0,[z0,z2,z4,z794,z5,z6]),(0,[z0,z79,z2,z4,z717,z6]),(0,[z0,z72,z2,z3,z43,z4])],[(0,[z0,z2,z3,z4,z1045,z6]),(0,[z27,z0,z2,z3,z304,z4]),(0,[z0,z3,z14,z1020,z4,z5]),(0,[z1046,z2,z3,z4,z5,z6]),(0,[z644,z2,z3,z4,z5,z492]),(0,[z0,z50,z195,z3,z4,z5]),(0,[z0,z2,z4,z5,z1047,z6])],[(0,[z0,z1048,z2,z4,z5,z6]),(0,[z0,z50,z2,z51,z4,z5]),(0,[z0,z13,z2,z203,z5,z6]),(0,[z27,z0,z99,z2,z4,z5]),(0,[z0,z80,z2,z114,z5,z6])],[(0,[z0,z50,z2,z46,z3,z4]),(0,[z42,z2,z3,z4,z5,z334]),(0,[z0,z2,z3,z4,z5,z370]),(0,[z0,z724,z18,z4,z5,z6]),(0,[z112,z0,z52,z53,z5,z6]),(0,[z112,z27,z0,z52,z4,z5]),(0,[z0,z50,z2,z279,z4,z5]),(0,[z0,z2,z32,z4,z5,z25]),(0,[z0,z2,z3,z4,z1049,z6]),(0,[z0,z2,z1050,z4,z5,z6]),(0,[z1051,z2,z3,z4,z5,z6]),(0,[z0,z1052,z3,z4,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1053]),(0,[z0,z2,z1054,z4,z5,z6]),(0,[z0,z7,z2,z3,z304,z6]),(0,[z27,z0,z612,z3,z4,z5]),(0,[z0,z2,z4,z203,z5,z6]),(0,[z27,z0,z80,z2,z114,z5])],[(0,[z0,z2,z3,z4,z1055,z6]),(0,[z198,z27,z136,z0,z3,z4]),(0,[z2,z1056,z3,z4,z5,z6])],[(0,[z0,z50,z2,z146,z4,z5]),(0,[z1057,z0,z3,z4,z5,z6]),(0,[z27,z0,z351,z3,z4,z5]),(0,[z0,z2,z507,z114,z5,z6]),(0,[z1058,z0,z2,z3,z4,z5]),(0,[z27,z0,z3,z4,z5,z648]),(0,[z0,z247,z80,z2,z3,z6]),(0,[z0,z305,z2,z4,z5,z866])],[(0,[z0,z470,z2,z3,z4,z5]),(0,[z0,z2,z3,z1059,z5,z6]),(0,[z0,z508,z2,z114,z5,z6])]],
   [[(0,[z0,z28,z3,z4,z5,z94]),(0,[z0,z35,z18,z4,z5,z6])],[(0,[z27,z512,z88,z3,z4,z5]),(0,[z27,z0,z260,z3,z4,z5]),(0,[z0,z2,z3,z4,z1060,z6]),(0,[z0,z2,z3,z1061,z5,z6]),(0,[z27,z0,z2,z3,z869,z5])],[(0,[z27,z188,z88,z3,z4,z5]),(0,[z0,z2,z3,z1062,z4,z5]),(0,[z27,z0,z37,z3,z4,z5]),(0,[z0,z2,z3,z1020,z4,z5]),(0,[z198,z27,z0,z3,z4,z5]),(0,[z0,z50,z3,z4,z5,z200]),(0,[z0,z2,z4,z5,z1063,z6])],[(0,[z0,z1064,z2,z3,z5,z6]),(0,[z0,z392,z2,z281,z5,z6])],[(0,[z0,z133,z2,z285,z5,z6]),(0,[z0,z2,z23,z95,z5,z6]),(0,[z0,z3,z4,z5,z6,z1065]),(0,[z0,z1066,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z120,z5]),(0,[z0,z2,z4,z5,z1067,z6]),(1,[z0,z2,z794,z5,z6]),(0,[z0,z305,z2,z4,z5,z155]),(0,[z278,z2,z3,z4,z44,z26])],[(0,[z0,z1068,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z1069]),(0,[z0,z2,z3,z4,z5,z1070]),(0,[z1001,z27,z2,z3,z4,z5]),(0,[z0,z392,z2,z4,z44,z26])],[(0,[z327,z0,z430,z3,z5,z6]),(0,[z27,z0,z52,z3,z53,z5]),(0,[z0,z12,z3,z638,z5,z6]),(0,[z1071,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1072,z5,z6]),(0,[z0,z2,z3,z4,z5,z1073])],[(0,[z0,z2,z1074,z4,z5,z6]),(0,[z1075,z0,z2,z4,z5,z6]),(0,[z0,z50,z210,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1076])]],
   [[(0,[z0,z396,z50,z2,z3,z5]),(0,[z27,z0,z35,z18,z4,z5]),(0,[z0,z2,z3,z5,z73,z757])],[(0,[z27,z0,z430,z3,z4,z5]),(0,[z0,z2,z3,z1077,z4,z5]),(0,[z49,z2,z3,z4,z82,z6]),(0,[z27,z0,z3,z4,z5,z675]),(0,[z27,z0,z52,z3,z4,z5]),(0,[z0,z3,z4,z5,z6,z852]),(0,[z0,z2,z1078,z4,z5,z6])],[(0,[z40,z0,z2,z3,z4,z6]),(0,[z561,z2,z3,z56,z5,z6]),(0,[z0,z2,z4,z5,z1079,z6]),(0,[z0,z50,z2,z3,z126,z5]),(0,[z0,z2,z3,z1080,z5,z6]),(0,[z27,z0,z12,z3,z23,z5]),(0,[z0,z2,z75,z794,z5,z6])],[(0,[z0,z2,z1081,z4,z5,z6]),(0,[z0,z247,z2,z307,z4,z6]),(0,[z0,z1082,z2,z3,z4,z5]),(1,[z27,z0,z3,z53,z5]),(0,[z27,z0,z3,z4,z442,z5]),(0,[z27,z0,z12,z3,z114,z5]),(0,[z27,z0,z466,z3,z4,z5])],[(0,[z0,z2,z3,z1083,z4,z5]),(0,[z119,z351,z2,z3,z5,z6]),(0,[z0,z50,z2,z234,z4,z5]),(0,[z147,z175,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1084]),(0,[z2,z3,z5,z236,z492,z6]),(0,[z0,z305,z2,z4,z5,z38])],[(0,[z1085,z0,z2,z3,z4,z5]),(0,[z0,z430,z41,z4,z5,z6]),(0,[z0,z424,z2,z29,z5,z6]),(0,[z0,z1086,z3,z4,z5,z6])],[(0,[z27,z0,z478,z3,z4,z5]),(0,[z2,z3,z787,z56,z5,z6]),(0,[z27,z0,z3,z4,z5,z221])],[(0,[z160,z2,z307,z4,z5,z6]),(0,[z327,z27,z0,z12,z3,z5]),(0,[z0,z1087,z2,z4,z5,z6]),(0,[z0,z2,z1088,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1089]),(0,[z0,z2,z3,z4,z5,z180]),(0,[z0,z2,z1090,z4,z5,z6])]],
   [[(0,[z27,z0,z133,z28,z3,z5]),(0,[z0,z1091,z2,z3,z4,z5]),(0,[z0,z41,z2,z8,z5,z6]),(0,[z0,z1092,z3,z4,z5,z6]),(0,[z0,z12,z50,z3,z85,z5]),(0,[z2,z3,z1093,z4,z5,z6]),(0,[z0,z50,z2,z733,z4,z5])],[(0,[z0,z2,z3,z4,z5,z1094]),(0,[z0,z2,z1095,z4,z5,z6]),(0,[z0,z50,z2,z407,z4,z5]),(0,[z0,z2,z3,z53,z5,z370]),(0,[z0,z2,z3,z1096,z5,z6]),(0,[z0,z2,z3,z4,z5,z463])],[(0,[z27,z0,z322,z2,z3,z4]),(0,[z0,z83,z35,z3,z4,z5]),(0,[z424,z2,z3,z5,z492,z6]),(0,[z27,z0,z241,z3,z4,z5])],[(0,[z0,z50,z2,z3,z5,z227])],[(0,[z132,z28,z3,z4,z5,z6]),(0,[z0,z2,z1097,z4,z5,z6]),(0,[z119,z50,z2,z3,z56,z5]),(0,[z0,z430,z124,z3,z4,z5]),(0,[z0,z1098,z2,z3,z5,z6]),(0,[z136,z2,z294,z3,z4,z6]),(0,[z0,z35,z445,z4,z5,z6]),(0,[z317,z0,z2,z445,z4,z5]),(0,[z278,z2,z3,z5,z227,z6])],[(0,[z0,z2,z1099,z4,z5,z6]),(1,[z40,z27,z0,z3,z4]),(0,[z226,z40,z0,z2,z4,z6]),(0,[z0,z2,z3,z120,z4,z5]),(0,[z68,z2,z3,z4,z5,z334]),(0,[z0,z2,z3,z4,z719,z6]),(0,[z2,z4,z475,z5,z492,z6]),(0,[z0,z392,z2,z5,z227,z6])],[(0,[z0,z2,z4,z1100,z5,z6]),(0,[z24,z2,z3,z4,z5,z463]),(0,[z27,z0,z1101,z2,z4,z5]),(0,[z0,z2,z3,z1102,z5,z6])],[(0,[z0,z2,z4,z5,z1103,z6]),(0,[z0,z2,z1104,z4,z5,z6]),(0,[z49,z198,z27,z0,z3,z4]),(0,[z0,z3,z4,z5,z1105,z6]),(0,[z0,z13,z3,z5,z225,z6]),(0,[z0,z2,z3,z794,z5,z6]),(0,[z0,z2,z3,z5,z757,z6])]],
   [[(0,[z0,z2,z234,z120,z4,z5]),(0,[z0,z2,z29,z4,z5,z6]),(0,[z0,z2,z4,z475,z5,z6]),(0,[z0,z2,z3,z1106,z5,z6]),(0,[z198,z27,z0,z3,z4,z199]),(0,[z0,z2,z3,z5,z1107,z6]),(0,[z0,z392,z50,z2,z4,z5]),(0,[z0,z305,z195,z4,z5,z155]),(0,[z0,z2,z3,z1014,z4,z26]),(0,[z84,z0,z3,z281,z5,z6])],[(0,[z0,z1108,z2,z3,z4,z5]),(0,[z390,z27,z0,z3,z4,z5]),(0,[z0,z52,z4,z5,z6,z453]),(0,[z2,z3,z4,z5,z6,z1109]),(0,[z0,z1110,z2,z3,z5,z6]),(0,[z2,z3,z5,z227,z450,z6])],[(0,[z0,z470,z314,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1111]),(0,[z0,z2,z1112,z3,z4,z5]),(0,[z0,z2,z3,z8,z458,z6]),(0,[z0,z2,z3,z726,z5,z6]),(0,[z27,z0,z477,z3,z4,z5]),(0,[z0,z7,z50,z2,z3,z98]),(0,[z278,z50,z2,z3,z4,z5]),(0,[z0,z79,z2,z4,z111,z242]),(0,[z84,z0,z3,z4,z44,z26])],[(1,[z2,z748,z4,z5,z6]),(0,[z0,z2,z3,z787,z5,z6]),(0,[z0,z2,z75,z481,z5,z6]),(0,[z0,z2,z4,z44,z91,z26])],[(0,[z0,z2,z3,z4,z1113,z6]),(0,[z0,z2,z3,z5,z1114,z6]),(0,[z2,z3,z4,z5,z450,z6]),(0,[z0,z1115,z2,z3,z4,z5]),(0,[z27,z0,z2,z4,z475,z5]),(0,[z0,z644,z2,z3,z5,z236]),(0,[z0,z99,z2,z8,z5,z6])],[(0,[z0,z2,z3,z1116,z5,z6]),(0,[z119,z3,z291,z56,z5,z6]),(0,[z49,z617,z2,z3,z4,z6]),(1,[z0,z724,z4,z5,z6]),(0,[z0,z12,z3,z848,z5,z6]),(0,[z24,z2,z29,z4,z5,z6]),(0,[z24,z2,z4,z475,z5,z6]),(0,[z0,z50,z30,z3,z4,z31]),(0,[z414,z0,z50,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z757])],[(0,[z0,z2,z1117,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1118]),(0,[z0,z1119,z3,z4,z5,z6]),(0,[z0,z2,z3,z415,z5,z6]),(0,[z0,z2,z4,z1120,z5,z6])],[(0,[z0,z430,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z1121,z6]),(0,[z106,z27,z2,z257,z4,z5]),(0,[z0,z862,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1122]),(0,[z0,z424,z2,z3,z5,z6]),(0,[z24,z198,z2,z3,z4,z6]),(0,[z824,z2,z3,z4,z5,z6]),(0,[z0,z2,z23,z5,z6,z517])]],
   [[(0,[z0,z2,z4,z1123,z5,z6]),(0,[z0,z2,z3,z4,z1124,z6]),(0,[z0,z3,z4,z5,z254,z15]),(0,[z27,z0,z2,z3,z4,z982]),(0,[z27,z0,z510,z3,z4,z5]),(0,[z0,z2,z3,z4,z44,z148]),(0,[z0,z2,z3,z4,z1125,z5]),(0,[z0,z7,z99,z2,z3,z6])],[(0,[z77,z2,z307,z4,z5,z6]),(0,[z27,z0,z173,z3,z4,z5]),(0,[z27,z0,z247,z2,z3,z4]),(0,[z0,z1126,z2,z3,z4,z5]),(0,[z0,z2,z3,z142,z358,z6])],[(0,[z132,z40,z2,z3,z4,z6]),(0,[z0,z396,z2,z46,z3,z6]),(0,[z70,z2,z307,z4,z5,z6]),(0,[z0,z2,z75,z520,z5,z6])],[(0,[z2,z761,z3,z4,z5,z6]),(0,[z0,z396,z470,z2,z3,z5]),(0,[z0,z1127,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1128,z6]),(0,[z27,z0,z79,z35,z4,z5]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z1130,z2,z3,z4,z5,z6]),(0,[z0,z50,z2,z3,z1072,z5]),(1,[z0,z2,z3,z1014,z4])],[(0,[z27,z0,z470,z3,z4,z5]),(0,[z24,z424,z2,z3,z5,z6]),(0,[z27,z0,z2,z3,z736,z5]),(0,[z0,z50,z2,z958,z4,z5]),(0,[z1131,z0,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1132]),(0,[z0,z50,z2,z3,z53,z5]),(0,[z0,z2,z475,z5,z236,z6])],[(0,[z49,z27,z88,z3,z4,z5]),(0,[z0,z1133,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1134]),(0,[z27,z0,z3,z67,z4,z5]),(0,[z0,z1135,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1136]),(0,[z0,z1137,z2,z3,z4,z5]),(0,[z0,z1101,z2,z4,z5,z6]),(0,[z27,z0,z2,z4,z5,z91]),(0,[z0,z3,z4,z5,z855,z6]),(0,[z0,z2,z3,z1014,z4,z44])]],
   [[(0,[z0,z2,z307,z95,z5,z6]),(0,[z0,z1138,z3,z4,z5,z6]),(0,[z0,z2,z1139,z4,z5,z6]),(0,[z0,z50,z2,z3,z142,z8]),(0,[z0,z379,z482,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z607]),(0,[z40,z27,z0,z2,z3,z4]),(0,[z0,z1140,z3,z4,z5,z6]),(0,[z49,z224,z2,z3,z4,z6]),(0,[z0,z279,z4,z5,z254,z6]),(0,[z0,z30,z3,z4,z31,z221]),(0,[z0,z79,z292,z2,z5,z6]),(0,[z0,z195,z3,z43,z4,z5])],[(0,[z0,z2,z3,z1141,z5,z6]),(0,[z0,z1142,z2,z3,z4,z5]),(0,[z84,z0,z3,z5,z227,z6])],[(0,[z0,z2,z1143,z4,z5,z6]),(0,[z0,z2,z4,z5,z1144,z6]),(0,[z0,z2,z3,z5,z1145,z6]),(0,[z27,z0,z12,z3,z118,z5]),(0,[z0,z2,z1146,z4,z5,z6]),(1,[z779,z0,z3,z4,z5]),(0,[z278,z392,z2,z4,z5,z6])],[(0,[z761,z28,z3,z4,z5,z6])],[(0,[z0,z1147,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z1148,z6]),(0,[z0,z322,z2,z234,z4,z6]),(0,[z0,z1149,z2,z3,z4,z5]),(0,[z128,z0,z2,z3,z1014,z4])],[(0,[z0,z2,z3,z1150,z4,z5]),(0,[z27,z0,z3,z4,z5,z318]),(0,[z779,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z1151,z5,z6]),(0,[z0,z271,z195,z3,z4,z5])],[(0,[z112,z0,z523,z4,z5,z6]),(0,[z0,z424,z644,z2,z3,z5]),(0,[z27,z0,z2,z4,z5,z153]),(0,[z0,z2,z3,z4,z5,z38]),(0,[z0,z2,z4,z5,z717,z6])]],
   [[(0,[z0,z2,z3,z95,z5,z6]),(0,[z0,z13,z331,z3,z5,z6]),(1,[z2,z3,z4,z5,z846]),(0,[z198,z0,z424,z3,z199,z6]),(0,[z0,z50,z2,z4,z475,z5])],[(0,[z27,z88,z3,z4,z103,z5]),(0,[z0,z12,z3,z264,z5,z6]),(0,[z313,z0,z2,z3,z118,z5])],[(0,[z0,z13,z3,z14,z5,z180]),(0,[z0,z3,z4,z5,z719,z6]),(0,[z228,z0,z2,z3,z4,z148]),(0,[z0,z50,z3,z4,z5,z340]),(0,[z0,z2,z3,z8,z6,z738])],[(0,[z0,z247,z2,z257,z4,z6]),(0,[z119,z41,z2,z56,z5,z6]),(0,[z0,z2,z1152,z4,z5,z6]),(0,[z0,z3,z53,z5,z254,z6])],[(0,[z0,z1153,z2,z3,z4,z5]),(0,[z226,z132,z28,z4,z5,z6]),(0,[z0,z2,z3,z1154,z5,z6]),(0,[z0,z2,z1155,z4,z5,z6]),(0,[z42,z2,z3,z4,z5,z456]),(0,[z27,z0,z3,z481,z4,z5]),(0,[z1156,z2,z3,z4,z5,z6])],[(0,[z0,z1157,z3,z4,z5,z6]),(0,[z0,z2,z1158,z4,z5,z6]),(0,[z119,z322,z2,z3,z56,z6]),(0,[z0,z195,z229,z3,z4,z5]),(0,[z211,z84,z0,z3,z4,z5])],[(0,[z0,z124,z41,z2,z4,z5]),(0,[z327,z50,z2,z3,z187,z5]),(0,[z27,z0,z482,z3,z4,z5])],[(0,[z0,z2,z4,z1159,z5,z6]),(0,[z0,z2,z1160,z4,z5,z6]),(0,[z119,z2,z407,z56,z5,z6]),(0,[z0,z2,z3,z4,z5,z1161]),(0,[z0,z2,z229,z4,z5,z25])]],
   [[(0,[z132,z27,z28,z3,z4,z5]),(0,[z0,z2,z3,z1162,z5,z6]),(0,[z919,z0,z430,z3,z4,z5]),(0,[z27,z0,z3,z4,z5,z65])],[(0,[z27,z0,z568,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1163]),(0,[z0,z12,z3,z215,z4,z5]),(0,[z2,z29,z4,z5,z492,z6]),(0,[z0,z1164,z2,z3,z5,z6])],[(0,[z0,z2,z722,z4,z5,z6]),(0,[z0,z1165,z2,z3,z4,z5]),(0,[z0,z2,z279,z4,z5,z6]),(0,[z0,z2,z29,z5,z236,z6]),(0,[z27,z0,z2,z1099,z4,z5]),(0,[z27,z0,z3,z4,z638,z5]),(0,[z0,z2,z3,z4,z5,z1166]),(0,[z0,z392,z4,z5,z131,z6]),(0,[z0,z4,z5,z91,z131,z6])],[(0,[z0,z2,z3,z4,z1167,z6]),(0,[z327,z2,z3,z187,z5,z6]),(0,[z0,z430,z3,z114,z5,z6]),(0,[z0,z7,z2,z3,z624,z6]),(0,[z27,z0,z3,z53,z5,z6]),(0,[z0,z2,z3,z4,z5,z1168]),(0,[z0,z2,z3,z1014,z4,z5])],[(0,[z27,z0,z3,z4,z671,z5]),(0,[z0,z1169,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z1170,z6]),(0,[z84,z0,z3,z4,z44,z5])],[(0,[z0,z2,z1171,z4,z5,z6]),(0,[z0,z50,z3,z291,z4,z5]),(0,[z0,z2,z3,z1172,z4,z5]),(0,[z27,z84,z0,z3,z4,z5]),(0,[z0,z530,z50,z3,z4,z5]),(0,[z0,z2,z107,z4,z5,z155]),(0,[z0,z2,z3,z4,z5,z1173]),(0,[z0,z2,z3,z4,z5,z1174])],[(0,[z27,z0,z3,z265,z4,z5]),(0,[z0,z1175,z2,z3,z4,z5])]],
   [[(0,[z0,z12,z478,z3,z5,z6]),(0,[z0,z3,z291,z304,z4,z6]),(0,[z27,z0,z41,z2,z4,z5]),(0,[z0,z1176,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1177])],[(0,[z0,z13,z3,z515,z5,z6]),(0,[z0,z2,z1178,z4,z5,z6]),(0,[z27,z0,z2,z3,z5,z574]),(0,[z0,z247,z80,z2,z5,z6])],[(0,[z0,z41,z2,z4,z5,z6]),(0,[z49,z2,z3,z4,z933,z6]),(0,[z2,z3,z4,z933,z196,z6]),(0,[z0,z12,z2,z203,z5,z6]),(0,[z0,z2,z896,z4,z5,z6]),(0,[z27,z0,z107,z3,z4,z5]),(0,[z27,z0,z522,z3,z4,z5])],[(0,[z0,z2,z3,z1179,z5,z6]),(0,[z417,z2,z257,z4,z5,z6]),(0,[z0,z50,z314,z3,z4,z5]),(0,[z27,z0,z35,z52,z4,z5]),(0,[z0,z3,z4,z5,z200,z360]),(0,[z27,z0,z1110,z2,z3,z5]),(0,[z27,z278,z2,z3,z4,z5])],[(0,[z119,z2,z3,z120,z56,z5]),(0,[z27,z0,z412,z3,z4,z5]),(0,[z27,z0,z2,z3,z4,z96]),(0,[z27,z0,z3,z4,z5,z852])],[(0,[z0,z3,z14,z4,z5,z94]),(0,[z0,z3,z4,z5,z1180,z6]),(0,[z0,z2,z3,z4,z5,z1181]),(0,[z27,z0,z3,z4,z341,z5]),(0,[z0,z1182,z2,z4,z5,z6]),(0,[z27,z0,z617,z3,z4,z5]),(0,[z0,z247,z80,z2,z114,z6])],[(0,[z27,z0,z285,z28,z4,z5]),(0,[z0,z2,z407,z4,z5,z6]),(0,[z27,z0,z331,z3,z4,z5]),(0,[z0,z2,z3,z1183,z5,z6]),(0,[z24,z30,z2,z3,z4,z6]),(0,[z27,z0,z7,z2,z3,z98])],[(0,[z0,z2,z1184,z4,z5,z6]),(0,[z1185,z0,z2,z4,z5,z6]),(0,[z50,z2,z3,z4,z5,z492]),(0,[z0,z7,z2,z3,z90,z6]),(0,[z0,z2,z3,z5,z6,z738]),(0,[z0,z2,z3,z1014,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z1186]),(0,[z0,z3,z4,z5,z6,z1187]),(0,[z0,z50,z2,z3,z214,z5])],[(0,[z0,z912,z28,z3,z4,z5]),(0,[z0,z2,z3,z76,z5,z6]),(0,[z0,z2,z3,z4,z5,z1188]),(0,[z0,z322,z2,z3,z4,z6]),(0,[z0,z7,z2,z3,z126,z6]),(0,[z0,z2,z3,z6,z738,z98])],[(0,[z0,z83,z2,z3,z4,z5]),(0,[z0,z13,z3,z14,z5,z15]),(0,[z27,z0,z79,z2,z4,z111]),(0,[z0,z2,z1189,z3,z4,z5])],[(0,[z27,z0,z145,z3,z4,z5]),(0,[z0,z247,z13,z2,z3,z6]),(0,[z0,z1190,z2,z3,z4,z6]),(0,[z0,z2,z5,z227,z91,z6])],[(0,[z27,z0,z616,z3,z4,z5]),(0,[z0,z1191,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1192]),(0,[z0,z2,z3,z4,z1193,z6]),(0,[z0,z7,z2,z3,z110,z6]),(0,[z0,z2,z3,z4,z1194,z5])],[(0,[z0,z247,z2,z3,z187,z6]),(0,[z2,z3,z281,z5,z450,z6])],[(0,[z0,z2,z3,z4,z5,z94]),(0,[z27,z0,z3,z320,z4,z5]),(0,[z112,z0,z2,z415,z5,z6]),(0,[z0,z2,z1195,z4,z5,z6]),(0,[z27,z0,z2,z3,z811,z5]),(0,[z0,z99,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z91,z6]),(0,[z0,z7,z2,z3,z6,z98]),(0,[z0,z2,z3,z100,z5,z101])],[(0,[z0,z2,z3,z4,z1196,z6]),(0,[z0,z2,z1197,z4,z5,z6]),(0,[z0,z2,z51,z214,z5,z6]),(0,[z0,z2,z1198,z4,z5,z6]),(0,[z27,z0,z13,z3,z14,z5]),(0,[z0,z2,z3,z142,z6,z738])]],
   [[(0,[z27,z0,z396,z3,z5,z6]),(0,[z27,z0,z704,z3,z4,z5]),(0,[z0,z50,z2,z3,z304,z4]),(0,[z1199,z0,z2,z4,z5,z6]),(0,[z0,z80,z2,z161,z5,z6])],[(0,[z119,z2,z3,z787,z5,z6]),(0,[z0,z2,z1200,z4,z5,z6])],[(0,[z132,z133,z28,z3,z5,z6]),(0,[z0,z2,z3,z1201,z5,z6]),(0,[z0,z271,z2,z179,z4,z5]),(0,[z0,z1202,z3,z4,z5,z6])],[(0,[z27,z0,z523,z3,z4,z5]),(0,[z119,z430,z3,z56,z5,z6]),(0,[z0,z2,z51,z126,z5,z6]),(0,[z1203,z2,z3,z4,z5,z6])],[(0,[z0,z2,z1204,z3,z5,z6]),(0,[z198,z27,z0,z3,z4,z31]),(0,[z0,z644,z2,z29,z4,z5]),(0,[z779,z0,z2,z3,z4,z5])],[(0,[z226,z27,z0,z28,z4,z5]),(0,[z0,z2,z4,z5,z1205,z6]),(0,[z0,z1206,z2,z3,z5,z6]),(0,[z0,z2,z3,z415,z5,z360]),(0,[z0,z2,z3,z4,z5,z1207]),(0,[z0,z2,z3,z1208,z5,z6]),(0,[z0,z2,z3,z4,z5,z1209]),(0,[z27,z0,z184,z3,z4,z5]),(0,[z27,z0,z3,z4,z397,z5]),(0,[z0,z269,z2,z3,z448,z5]),(0,[z0,z79,z2,z4,z111,z38]),(0,[z2,z3,z4,z5,z6,z1210])],[(0,[z226,z0,z50,z2,z4,z5]),(0,[z27,z87,z88,z3,z4,z5]),(0,[z0,z322,z124,z2,z3,z4]),(0,[z27,z0,z3,z4,z5,z540]),(0,[z27,z0,z35,z3,z4,z5])],[(0,[z0,z2,z51,z4,z5,z6]),(0,[z0,z3,z120,z291,z4,z5]),(0,[z2,z3,z4,z5,z104,z647])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 518) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 518).take 508) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1026).take 240) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1266)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [518, 508, 240] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 79).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 79).take 74).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 153).take 82).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 235).take 21).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [79, 74, 82, 21] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_88631

theorem PEqualNP.Outside.L_meta_88631 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033280 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88631.solve