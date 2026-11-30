import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85505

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
  Nat.testBit (4008241320 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00c2c2ad90f0e1b0#64 ++ 0x200c2c2ad90f0e1b#64 ++ 0xd1c7c7ffb1f1e3fb#64 ++ 0xbd1c7c7ffb1f1e3f#64 : BitVec 256),
   (0x0619596296362c50#64 ++ 0x40619596296362c5#64 ++ 0xee39f9e3de3e3c7d#64 ++ 0xfee39f9e3de3e3c7#64 : BitVec 256),
   (0x702c2c74601b7680#64 ++ 0x8702c2c74601b768#64 ++ 0xf03e3e7c603fff8e#64 ++ 0xef03e3e7c603fff8#64 : BitVec 256),
   (0x3b4037806b401b64#64 ++ 0x13b4037806b401b6#64 ++ 0x7fc03f807fc03fff#64 ++ 0xf7fc03f807fc03ff#64 : BitVec 256),
   (0xbdb7c0007dad8002#64 ++ 0x0bdb7c0007dad800#64 ++ 0xbfffc0007fffc000#64 ++ 0xfbfffc0007fffc00#64 : BitVec 256),
   (0xffffbfdb00000001#64 ++ 0x1ffffbfdb0000000#64 ++ 0xffffffff80000000#64 ++ 0xdffffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [8, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z1 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z2 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z3 : W := mkw 0x7024241060091200 0x8702424106009120 0x0000000000000000 0x0000000000000000

def z4 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z5 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z6 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffff80000000 0xdffffffff8000000

def z7 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x0000000031f1e3fb 0x20000000031f1e3f

def z8 : W := mkw 0x3b4037806b001a44 0x13b4037806b001a4 0x7fc03f804e001c04 0xd7fc03f804e001c0

def z9 : W := mkw 0x0208196282122c50 0x40208196282122c5 0x400039e380003c7d 0x0400039e380003c7

def z10 : W := mkw 0x402c0874001b6480 0x8402c0874001b648 0x803e007c003fc000 0x0803e007c003fc00

def z11 : W := mkw 0x40082c7400127680 0x840082c740012768 0x40003e7c00003f8e 0x040003e7c00003f8

def z12 : W := mkw 0x8d93c0001da48002 0x08d93c0001da4800 0x0fc1c0001fc00000 0x10fc1c0001fc0000

def z13 : W := mkw 0x00c2c2adfdfde1b2 0x200c2c2adfdfde1b 0xd1c7c7ffffffe3fb 0xbd1c7c7ffffffe3f

def z14 : W := mkw 0x0082c00010a08000 0x00082c00010a0800 0x91c7c00031f1c000 0xb91c7c00031f1c00

def z15 : W := mkw 0xbdf7c2adfdfde1b2 0x2bdf7c2adfdfde1b 0xffffc7ffffffe3fb 0xfffffc7ffffffe3f

def z16 : W := mkw 0xbfb7d1007fad8842 0x0bfb7d1007fad884 0xfffff9807ffffc7d 0xffffff9807ffffc7

def z17 : W := mkw 0x0619194200000000 0x0061919420000000 0xee39f9e380000000 0xdee39f9e38000000

def z18 : W := mkw 0xf9e6a69900000001 0x1f9e6a6990000000 0x11c6061c00000000 0x011c6061c0000000

def z19 : W := mkw 0x0000000069000000 0x0000000006900000 0x000000007fc00000 0x2000000007fc0000

def z20 : W := mkw 0x8fd3d3801fe48966 0x18fd3d3801fe4896 0x0fc1c1801fc00071 0x10fc1c1801fc0007

def z21 : W := mkw 0x00c2828d00c0c1a0 0x200c2828d00c0c1a 0x51c6079c31c1e3fb 0xb51c6079c31c1e3f

def z22 : W := mkw 0xbfbfd962ffbfac52 0x4bfbfd962ffbfac5 0xfffff9e3fffffc7d 0xffffff9e3fffffc7

def z23 : W := mkw 0x0000402096362c50 0x40000402096362c5 0x000000005e3e3c7d 0x2000000005e3e3c7

def z24 : W := mkw 0x3900000069000000 0x0390000006900000 0x3fc000007fc00000 0xf3fc000007fc0000

def z25 : W := mkw 0xbff7f7807fed9b66 0x1bff7f7807fed9b6 0xffffff807fffffff 0xfffffff807ffffff

def z26 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0x803fc07f80000000 0x0803fc07f8000000

def z27 : W := mkw 0x702c2c5000000000 0x0702c2c500000000 0xf03e3e7c00000000 0xcf03e3e7c0000000

def z28 : W := mkw 0xffffbfff601b7681 0x9ffffbfff601b768 0xffffffffe03fff8e 0xfffffffffe03fff8

def z29 : W := mkw 0x00c2828900000000 0x000c282890000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z30 : W := mkw 0xffffffff90f0e1b1 0x3ffffffff90f0e1b 0xffffffffb1f1e3fb 0xfffffffffb1f1e3f

def z31 : W := mkw 0xf9eeaed900000001 0x1f9eeaed90000000 0xf1fe3e7c00000000 0xcf1fe3e7c0000000

def z32 : W := mkw 0x42483fdb02401b65 0x142483fdb02401b6 0x40003fff80003fff 0x040003fff80003ff

def z33 : W := mkw 0x3b40378060001200 0x13b4037806000120 0x7fc03f8060003f8e 0xf7fc03f8060003f8

def z34 : W := mkw 0x3bc2b78900000000 0x13bc2b7890000000 0xffc7ffff80000000 0xdffc7ffff8000000

def z35 : W := mkw 0x70eeaed900000000 0x070eeaed90000000 0xf1ffffff80000000 0xdf1ffffff8000000

def z36 : W := mkw 0x70eeeefdf0fbf7b0 0xa70eeeefdf0fbf7b 0xf1fffffff1ffffff 0xff1fffffff1fffff

def z37 : W := mkw 0x00000024601b7680 0x800000024601b768 0x00000000603fff8e 0x200000000603fff8

def z38 : W := mkw 0xbf3535006f0d1a46 0x1bf3535006f0d1a4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z39 : W := mkw 0x00c2c28990e08130 0x200c2c28990e0813 0x91c7c183b1f1c071 0xb91c7c183b1f1c07

def z40 : W := mkw 0x7b483fdb6b401b65 0x17b483fdb6b401b6 0x7fc03fffffc03fff 0xf7fc03fffffc03ff

def z41 : W := mkw 0x70aeec7470bbf680 0x870aeec7470bbf68 0xf1fffe7c71ffff8e 0xff1fffe7c71ffff8

def z42 : W := mkw 0x3f597fe2ff763f74 0x53f597fe2ff763f7 0xfff9ffe3fffe3fff 0xffff9ffe3fffe3ff

def z43 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffffc03fff 0xfffffffffffc03ff

def z44 : W := mkw 0x7b6c3ff46b5b7fe4 0x97b6c3ff46b5b7fe 0xfffe3ffc7fffffff 0xffffe3ffc7ffffff

def z45 : W := mkw 0x0f595be29f762d74 0x50f595be29f762d7 0xeff9f9e3dffe3c7d 0xfeff9f9e3dffe3c7

def z46 : W := mkw 0xbdb7c00014ad8002 0x0bdb7c00014ad800 0xbfffc000003fc000 0xdbfffc000003fc00

def z47 : W := mkw 0x06dbdbef96f6edf0 0x606dbdbef96f6edf 0xffffffffffffffff 0xffffffffffffffff

def z48 : W := mkw 0x0000002400106080 0x0000000240010608 0xd006067c2031e38a 0xad006067c2031e38

def z49 : W := mkw 0x0611510296240850 0x4061151029624085 0x0e01c1839e000071 0x10e01c1839e00007

def z50 : W := mkw 0x00c2c28990e08130 0x200c2c28990e0813 0x01c1c18391c00071 0x101c1c18391c0007

def z51 : W := mkw 0x3b40378000400120 0x13b4037800040012 0x7fc03f8031c023fb 0xf7fc03f8031c023f

def z52 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x91c7c67fa1f1c382 0x091c7c67fa1f1c38

def z53 : W := mkw 0xbdb7c00014240000 0x0bdb7c0001424000 0xbfffc0005e3e0000 0xfbfffc0005e3e000

def z54 : W := mkw 0x42483ffb82122c51 0x542483ffb82122c5 0x40003fff80003c7d 0x040003fff80003c7

def z55 : W := mkw 0x0419486294362410 0x4041948629436241 0xae39c063de3e0000 0xfae39c063de3e000

def z56 : W := mkw 0x0008086400126480 0x0000808640012648 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z57 : W := mkw 0x06dbdbeb96362c50 0x406dbdbeb96362c5 0xffffffffde3e3c7d 0xfffffffffde3e3c7

def z58 : W := mkw 0x3b4077a4fbf0fbf4 0x33b4077a4fbf0fbf 0x7fc03f807ff1ffff 0xf7fc03f807ff1fff

def z59 : W := mkw 0x3bc2f7adfbf0fbf4 0x33bc2f7adfbf0fbf 0xffc7fffffff1ffff 0xfffc7fffffff1fff

def z60 : W := mkw 0x8d1100000d040002 0x08d1100000d04000 0x0e0000000e000000 0x00e0000000e00000

def z61 : W := mkw 0x0419486294362410 0x4041948629436241 0x8039c063803e0000 0x08039c063803e000

def z62 : W := mkw 0x86bfd96296bfac52 0x486bfd96296bfac5 0xee3ff9e3de3ffc7d 0xfee3ff9e3de3ffc7

def z63 : W := mkw 0x726c3fff601b7681 0x9726c3fff601b768 0xf03e3fffe03fff8e 0xef03e3fffe03fff8

def z64 : W := mkw 0xfffffffffbf0fbf5 0x3fffffffffbf0fbf 0xfffffffffff1ffff 0xffffffffffff1fff

def z65 : W := mkw 0xbdb780006d0d0002 0x0bdb780006d0d000 0xbfffc0004e0e0000 0xdbfffc0004e0e000

def z66 : W := mkw 0x40082c7400127680 0x840082c740012768 0xe0383e7c403e3f8e 0xee0383e7c403e3f8

def z67 : W := mkw 0x0619596296362c50 0x40619596296362c5 0x8e39c1e39e3e0071 0x18e39c1e39e3e007

def z68 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x3fc03e006fc01f86 0x43fc03e006fc01f8

def z69 : W := mkw 0x0411400294240010 0x4041140029424001 0x0001c00380000000 0x00001c0038000000

def z70 : W := mkw 0x3024000060090000 0x0302400006009000 0xb03e0000603fc000 0xeb03e0000603fc00

def z71 : W := mkw 0xffffbfdb60090001 0x1ffffbfdb6009000 0xffffffffe03fc000 0xfffffffffe03fc00

def z72 : W := mkw 0x3900240069001200 0x0390024006900120 0x7fc03e007fc03f8e 0xf7fc03e007fc03f8

def z73 : W := mkw 0x0000402090302010 0x0000040209030201 0xc001c1e390302079 0xbc001c1e39030207

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x900600002031c000 0xa900600002031c00

def z75 : W := mkw 0xbd3540007d2d0002 0x0bd3540007d2d000 0xae39c0005e3e0000 0xfae39c0005e3e000

def z76 : W := mkw 0x0082c00990a08010 0x20082c00990a0801 0x0001c00380000000 0x00001c0038000000

def z77 : W := mkw 0x0000002d80106090 0x20000002d8010609 0x0000007f80000000 0x00000007f8000000

def z78 : W := mkw 0x702c2c50600b1600 0x8702c2c50600b160 0xf03e3e7c400e1c04 0xcf03e3e7c400e1c0

def z79 : W := mkw 0x8fd3938b00000001 0x18fd3938b0000000 0x0fc1c18380000000 0x10fc1c1838000000

def z80 : W := mkw 0x3900000000000000 0x0390000000000000 0x3fc0000000000000 0xd3fc000000000000

def z81 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z82 : W := mkw 0xbdb7c0247dbff682 0x8bdb7c0247dbff68 0xbfffc0007fffff8e 0xfbfffc0007fffff8

def z83 : W := mkw 0x0000400010a08000 0x00000400010a0800 0x0000000031f1c000 0x20000000031f1c00

def z84 : W := mkw 0x3b40378069401324 0x13b4037806940132 0x7fc03f8021c00382 0xd7fc03f8021c0038

def z85 : W := mkw 0x0619194202000840 0x0061919420200084 0xee39f9e3de003c7d 0xfee39f9e3de003c7

def z86 : W := mkw 0xffffbfdf00c0c1a1 0x3ffffbfdf00c0c1a 0xffffffffa1c1c382 0xdffffffffa1c1c38

def z87 : W := mkw 0x3b4037adeb507bf4 0x33b4037adeb507bf 0x7fc03fffffc03fff 0xf7fc03fffffc03ff

def z88 : W := mkw 0x763d7d76f63f7ed0 0xc763d7d76f63f7ed 0xfe3ffffffe3fffff 0xffe3ffffffe3ffff

def z89 : W := mkw 0x3000240060001200 0x0300024006000120 0x70003e0060003f8e 0xe70003e0060003f8

def z90 : W := mkw 0x00c282ad00d0e1a0 0x200c282ad00d0e1a 0xd1c6067c21f1e38a 0xad1c6067c21f1e38

def z91 : W := mkw 0x0619596296362c50 0x40619596296362c5 0x4e01f9e39e003c7d 0x14e01f9e39e003c7

def z92 : W := mkw 0x0040028000400120 0x0004002800040012 0x51c0078031c023fb 0xb51c0078031c023f

def z93 : W := mkw 0x8dd3c2899de48132 0x28dd3c2899de4813 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z94 : W := mkw 0xbd3540007dad8002 0x0bd3540007dad800 0x2e3800007fffc000 0x62e3800007fffc00

def z95 : W := mkw 0xb9a6800069898002 0x0b9a680006989800 0x11c6000021c1c000 0x011c6000021c1c00

def z96 : W := mkw 0x8d93800000000000 0x08d9380000000000 0x0fc1c00000000000 0x10fc1c0000000000

def z97 : W := mkw 0xffffbfdb06060c41 0x5ffffbfdb06060c4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z98 : W := mkw 0x84b7c00014ad8002 0x084b7c00014ad800 0xae3fc0005e3fc000 0xfae3fc0005e3fc00

def z99 : W := mkw 0x40082c74601b7680 0x840082c74601b768 0x40003e7c603fff8e 0x240003e7c603fff8

def z100 : W := mkw 0x0619194206060c40 0x40619194206060c4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z101 : W := mkw 0x0008086000122400 0x0000808600012240 0xe0383860403e3c0c 0xee0383860403e3c0

def z102 : W := mkw 0x42083d7682127ed0 0xc42083d7682127ed 0x40003fff80003fff 0x040003fff80003ff

def z103 : W := mkw 0x30002424601b7680 0x830002424601b768 0x70003e00603fff8e 0xe70003e00603fff8

def z104 : W := mkw 0xbdf7828900000000 0x0bdf782890000000 0xffffc7ff80000000 0xdffffc7ff8000000

def z105 : W := mkw 0x0419486294362410 0x4041948629436241 0xe039f863c03e3c0c 0xee039f863c03e3c0

def z106 : W := mkw 0x0240378000000000 0x1024037800000000 0x40003f8000000000 0x040003f800000000

def z107 : W := mkw 0x302440007dad8002 0x0302440007dad800 0xb03e00007fffc000 0xeb03e00007fffc00

def z108 : W := mkw 0x84b7800000000000 0x084b780000000000 0x803fc00000000000 0x0803fc0000000000

def z109 : W := mkw 0x00c2828d00c0c1a0 0x200c2828d00c0c1a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z110 : W := mkw 0x3b0035006b001a44 0x13b0035006b001a4 0x3fc038007fc01c04 0xf3fc038007fc01c0

def z111 : W := mkw 0x0082800000000000 0x0008280000000000 0x91c7c00000000000 0x991c7c0000000000

def z112 : W := mkw 0x00c2828900c08120 0x200c2828900c0812 0x01c0000001c00000 0x001c0000001c0000

def z113 : W := mkw 0x0411400014240000 0x0041140001424000 0xae39c0005e3e0000 0xfae39c0005e3e000

def z114 : W := mkw 0x0b4013800b400964 0x10b4013800b40096 0x0fc001801fc00071 0x10fc001801fc0007

def z115 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xc039f9e3803e3c7d 0x0c039f9e3803e3c7

def z116 : W := mkw 0x84b7c00014ad8002 0x084b7c00014ad800 0x803fc000003fc000 0x0803fc000003fc00

def z117 : W := mkw 0xf4bfec7474bff682 0x8f4bfec7474bff68 0xf03ffe7c603fff8e 0xef03ffe7c603fff8

def z118 : W := mkw 0x70eeeefd90f0e1b0 0x270eeeefd90f0e1b 0xf1ffffffb1f1e3fb 0xff1ffffffb1f1e3f

def z119 : W := mkw 0x0000000000000000 0x0000000000000000 0xc001c1e380000000 0x9c001c1e38000000

def z120 : W := mkw 0x702c2c50600b1600 0x8702c2c50600b160 0x20383800400e1c04 0x420383800400e1c0

def z121 : W := mkw 0x0619196286162c50 0x40619196286162c5 0x6e3839e3ce0e3c7d 0x46e3839e3ce0e3c7

def z122 : W := mkw 0x3f597fe296362c50 0x53f597fe296362c5 0xfff9ffe3de3e3c7d 0xffff9ffe3de3e3c7

def z123 : W := mkw 0x000040007dad8002 0x0000040007dad800 0x000000007fffc000 0x2000000007fffc00

def z124 : W := mkw 0x0000400010200000 0x0000040001020000 0x8001c00010300000 0xb8001c0001030000

def z125 : W := mkw 0x02481bef82526df0 0x602481bef82526df 0x40003fff80003fff 0x040003fff80003ff

def z126 : W := mkw 0xffffffdb7dad8003 0x1ffffffdb7dad800 0xffffffffffffc000 0xfffffffffffffc00

def z127 : W := mkw 0xffffbfdb00400121 0x1ffffbfdb0040012 0xffffffffb1c023fb 0xfffffffffb1c023f

def z128 : W := mkw 0x0411402094342010 0x0041140209434201 0xee39c1e3de3e2079 0xfee39c1e3de3e207

def z129 : W := mkw 0x0000402090302010 0x0000040209030201 0x0000000010302079 0x2000000001030207

def z130 : W := mkw 0x004002806b401b64 0x0004002806b401b6 0x51c007807fc03fff 0xb51c007807fc03ff

def z131 : W := mkw 0xbdb7c0247dbde082 0x0bdb7c0247dbde08 0xffffc67c7fffe38a 0xfffffc67c7fffe38

def z132 : W := mkw 0x004002ad805061b0 0x2004002ad805061b 0x400007ff800023fb 0x0400007ff800023f

def z133 : W := mkw 0xbd3500006d0d0002 0x0bd3500006d0d000 0x2e3800004e0e0000 0x42e3800004e0e000

def z134 : W := mkw 0xfffffff47fffffe6 0x9fffffff47fffffe 0xfffffffc7fffffff 0xffffffffc7ffffff

def z135 : W := mkw 0x0b4037800b401b64 0x10b4037800b401b6 0x4fc03f801fc03fff 0x14fc03f801fc03ff

def z136 : W := mkw 0xfdbfec747dbff682 0x8fdbfec747dbff68 0xfffffe7c7fffff8e 0xffffffe7c7fffff8

def z137 : W := mkw 0x3bc2b7896b401b64 0x13bc2b7896b401b6 0xffc7ffffffc03fff 0xfffc7ffffffc03ff

def z138 : W := mkw 0xff3d3d5200000001 0x1ff3d3d520000000 0x2e38380000000000 0x42e3838000000000

def z139 : W := mkw 0x7024241460095280 0x8702424146009528 0x1006061c2001c382 0x01006061c2001c38

def z140 : W := mkw 0xbdb7800000000000 0x0bdb780000000000 0xbfffc00000000000 0xdbfffc0000000000

def z141 : W := mkw 0xc6bf995b00000001 0x0c6bf995b0000000 0xee3ff9ff80000000 0xdee3ff9ff8000000

def z142 : W := mkw 0x443d4876943f6490 0xc443d4876943f649 0x803fc07f803fc000 0x0803fc07f803fc00

def z143 : W := mkw 0x40eecafd90fbe5b0 0xa40eecafd90fbe5b 0xd1ffc7ffb1ffe3fb 0xbd1ffc7ffb1ffe3f

def z144 : W := mkw 0xf9e6a69969401325 0x1f9e6a6996940132 0x11c6061c21c00382 0x011c6061c21c0038

def z145 : W := mkw 0x0200512096362c50 0x40200512096362c5 0x6e0039805e3e3c7d 0xf6e0039805e3e3c7

def z146 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x2fc039805fc01c75 0x52fc039805fc01c7

def z147 : W := mkw 0xc4bfc87f90b0e091 0x2c4bfc87f90b0e09 0x803fc07f8031c000 0x0803fc07f8031c00

def z148 : W := mkw 0x00c2c28910a08000 0x000c2c28910a0800 0xd1c7c7ffb1f1c000 0xbd1c7c7ffb1f1c00

def z149 : W := mkw 0x42cabfdb00000001 0x142cabfdb0000000 0xd1c7ffff80000000 0x9d1c7ffff8000000

def z150 : W := mkw 0x70eeaefd601b7680 0x870eeaefd601b768 0xf1ffffffe03fff8e 0xff1ffffffe03fff8

def z151 : W := mkw 0xffffbfdb0b400965 0x1ffffbfdb0b40096 0xffffffff9fc00071 0xdffffffff9fc0007

def z152 : W := mkw 0x0082800900000000 0x0008280090000000 0x8007c07f80000000 0x08007c07f8000000

def z153 : W := mkw 0xbfbfd9427faf8c42 0x4bfbfd9427faf8c4 0xbffff8007fffdc04 0xfbffff8007fffdc0

def z154 : W := mkw 0x00c2828900000000 0x000c282890000000 0x01c1c18380000000 0x101c1c1838000000

def z155 : W := mkw 0x0200110002000840 0x0020011000200084 0x6e0039805e003c7d 0xf6e0039805e003c7

def z156 : W := mkw 0x0000400014240000 0x0000040001424000 0x000000005e3e0000 0x2000000005e3e000

def z157 : W := mkw 0x0082c02490f0e1b0 0x20082c02490f0e1b 0x91c7c00031f1e3fb 0xb91c7c00031f1e3f

def z158 : W := mkw 0x06d3d38b96e48970 0x606d3d38b96e4897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z159 : W := mkw 0x0040028980400130 0x2004002898040013 0x0000018380000071 0x0000001838000007

def z160 : W := mkw 0x702c2c5460095280 0x8702c2c546009528 0xf03e3e7c2001c382 0xcf03e3e7c2001c38

def z161 : W := mkw 0x7b2c3d506b0b1e44 0x97b2c3d506b0b1e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z162 : W := mkw 0x0493c00014a48000 0x00493c00014a4800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z163 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0x2ff9f98380000000 0x52ff9f9838000000

def z164 : W := mkw 0xbdbfc862fdbfa412 0x4bdbfc862fdbfa41 0xbfffc063ffffc000 0xfbfffc063ffffc00

def z165 : W := mkw 0x0008084000000000 0x0000808400000000 0xe038386000000000 0xce03838600000000

def z166 : W := mkw 0x42083d5200000001 0x142083d520000000 0x0000380000000000 0x0000038000000000

def z167 : W := mkw 0x0000402094362410 0x4000040209436241 0x00000000003e0000 0x000000000003e000

def z168 : W := mkw 0x30a6c00070a98000 0x030a6c00070a9800 0xb1ffc00071ffc000 0xfb1ffc00071ffc00

def z169 : W := mkw 0x041140007dad8002 0x0041140007dad800 0xae39c0007fffc000 0xfae39c0007fffc00

def z170 : W := mkw 0xffffbfdb69000001 0x1ffffbfdb6900000 0xffffffffffc00000 0xfffffffffffc0000

def z171 : W := mkw 0xffffbfff00127681 0x9ffffbfff0012768 0xffffffff80003f8e 0xdffffffff80003f8

def z172 : W := mkw 0x3f195962ff362c50 0x43f195962ff362c5 0xfff9f9e3fffe3c7d 0xffff9f9e3fffe3c7

def z173 : W := mkw 0xff3d3d52600b1601 0x9ff3d3d52600b160 0x2e383800400e1c04 0x42e383800400e1c0

def z174 : W := mkw 0x42483fdb00000001 0x142483fdb0000000 0x40003fff80000000 0x040003fff8000000

def z175 : W := mkw 0x0040268000401324 0x1004026800040132 0x0000060000000382 0x0000006000000038

def z176 : W := mkw 0xc6ffbfdb00000001 0x1c6ffbfdb0000000 0xc03fffff80000000 0x0c03fffff8000000

def z177 : W := mkw 0x0040028000000000 0x0004002800000000 0x51c0078000000000 0x951c007800000000

def z178 : W := mkw 0x0000402490b0e090 0x20000402490b0e09 0x000000000031c000 0x0000000000031c00

def z179 : W := mkw 0xcfff9bdb00000001 0x1cfff9bdb0000000 0x8fffc1ff80000000 0x18fffc1ff8000000

def z180 : W := mkw 0xffffbfff001b6481 0x9ffffbfff001b648 0xffffffff803fc000 0xdffffffff803fc00

def z181 : W := mkw 0x00004024fbf0fbf4 0x200004024fbf0fbf 0x000000007ff1ffff 0x2000000007ff1fff

def z182 : W := mkw 0xbdf7e6807ded9326 0x1bdf7e6807ded932 0xbfffc6007fffc382 0xfbfffc6007fffc38

def z183 : W := mkw 0xffbffd76ffbffed2 0xcffbffd76ffbffed 0xffffffffffffffff 0xffffffffffffffff

def z184 : W := mkw 0x726c3fdb00000001 0x1726c3fdb0000000 0xf03e3fff80000000 0xcf03e3fff8000000

def z185 : W := mkw 0x02c2f7ad92f0fbf4 0x302c2f7ad92f0fbf 0xd1c7ffffb1f1ffff 0xbd1c7ffffb1f1fff

def z186 : W := mkw 0x00c2828900400120 0x000c282890040012 0xd1c7c7ffb1c023fb 0xbd1c7c7ffb1c023f

def z187 : W := mkw 0x0611512296362c50 0x40611512296362c5 0x0e01c183de3e3c7d 0x30e01c183de3e3c7

def z188 : W := mkw 0x00c2c28990e08130 0x200c2c28990e0813 0xd1c7c7ff91c00071 0x9d1c7c7ff91c0007

def z189 : W := mkw 0x0082c02d90b0e090 0x20082c02d90b0e09 0x8007c07f8031c000 0x08007c07f8031c00

def z190 : W := mkw 0x0240378002401b64 0x10240378002401b6 0x51c03f8031c03fff 0xb51c03f8031c03ff

def z191 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x01c1c183b1f1e3fb 0x301c1c183b1f1e3f

def z192 : W := mkw 0x300024006b401b64 0x0300024006b401b6 0x70003e007fc03fff 0xe70003e007fc03ff

def z193 : W := mkw 0x3b0035006b001a44 0x13b0035006b001a4 0x2e0038004e001c04 0x42e0038004e001c0

def z194 : W := mkw 0x0b4013800b400964 0x10b4013800b40096 0x5fc007803fc023fb 0xb5fc007803fc023f

def z195 : W := mkw 0xbdf7c2897dad8002 0x0bdf7c2897dad800 0xffffc7ffffffc000 0xfffffc7ffffffc00

def z196 : W := mkw 0x0240378002401b64 0x10240378002401b6 0x40003f8000003fff 0x040003f8000003ff

def z197 : W := mkw 0xffffbfdb02401b65 0x1ffffbfdb02401b6 0xffffffff80003fff 0xdffffffff80003ff

def z198 : W := mkw 0x0200350002001a44 0x10200350002001a4 0x0000380000001c04 0x00000380000001c0

def z199 : W := mkw 0x70e6e6bdf0f9f3b0 0xa70e6e6bdf0f9f3b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z200 : W := mkw 0x402c085000000000 0x0402c08500000000 0x803e007c00000000 0x0803e007c0000000

def z201 : W := mkw 0xfdbfc85b7dad8003 0x0fdbfc85b7dad800 0xbfffc07fffffc000 0xfbfffc07fffffc00

def z202 : W := mkw 0xfdbfac5000000000 0x0fdbfac500000000 0xfffffe7c00000000 0xdfffffe7c0000000

def z203 : W := mkw 0xbdf7c28d7dedc1a2 0x2bdf7c28d7dedc1a 0xbfffc61c7fffc382 0xfbfffc61c7fffc38

def z204 : W := mkw 0x402c2c74001b7680 0x8402c2c74001b768 0xc03e3e7c003fff8e 0x0c03e3e7c003fff8

def z205 : W := mkw 0x3024000060090000 0x0302400006009000 0x100600002001c000 0x0100600002001c00

def z206 : W := mkw 0xfffffffb96362c51 0x5fffffffb96362c5 0xffffffffde3e3c7d 0xfffffffffde3e3c7

def z207 : W := mkw 0x0240138b00000001 0x10240138b0000000 0x0000018380000000 0x0000001838000000

def z208 : W := mkw 0x3900000069000000 0x0390000006900000 0x2e0000004e000000 0x42e0000004e00000

def z209 : W := mkw 0x0000000000000000 0x0000000000000000 0xd006067c00000000 0x8d006067c0000000

def z210 : W := mkw 0xff3d3d76601b7681 0x9ff3d3d76601b768 0xfe3e3e7c603fff8e 0xefe3e3e7c603fff8

def z211 : W := mkw 0x00000024001b6480 0x800000024001b648 0x00000000003fc000 0x000000000003fc00

def z212 : W := mkw 0xbfbfd96296362c50 0x4bfbfd96296362c5 0xfffff9e3de3e3c7d 0xffffff9e3de3e3c7

def z213 : W := mkw 0xb9a6c00079a98002 0x0b9a6c00079a9800 0x91c7c00031f1c000 0xb91c7c00031f1c00

def z214 : W := mkw 0x0000002400106080 0x0000000240010608 0x000000002031e38a 0x2000000002031e38

def z215 : W := mkw 0xb9a6c0007dad8002 0x0b9a6c0007dad800 0x11c600007fffc000 0x211c600007fffc00

def z216 : W := mkw 0x004042a490f0e1b0 0x2004042a490f0e1b 0x51c0078031f1e3fb 0xb51c0078031f1e3f

def z217 : W := mkw 0x00004024f0fbf7b0 0xa00004024f0fbf7b 0x0000000071ffffff 0x20000000071fffff

def z218 : W := mkw 0xbff7b78000000000 0x1bff7b7800000000 0xffffff8000000000 0xdffffff800000000

def z219 : W := mkw 0xbff7d38b7dad8003 0x1bff7d38b7dad800 0xbfffc183ffffc000 0xfbfffc183ffffc00

def z220 : W := mkw 0x3bc2f789fbe09b74 0x33bc2f789fbe09b7 0x7fc1ff83ffc03fff 0xf7fc1ff83ffc03ff

def z221 : W := mkw 0xffbfbd5200000001 0x1ffbfbd520000000 0xbffff80000000000 0xdbffff8000000000

def z222 : W := mkw 0x8db7c0001dad8002 0x08db7c0001dad800 0x8fffc0001fffc000 0x18fffc0001fffc00

def z223 : W := mkw 0x763d3d5200000000 0x0763d3d520000000 0xfe3fffff80000000 0xdfe3fffff8000000

def z224 : W := mkw 0x0bc2d3ad9bf0e9f4 0x30bc2d3ad9bf0e9f 0xdfc7c7ffbff1e3fb 0xbdfc7c7ffbff1e3f

def z225 : W := mkw 0x3fdbffeffff6fff4 0x73fdbffeffff6fff 0xffffffffffffffff 0xffffffffffffffff

def z226 : W := mkw 0xb9a6800069898002 0x0b9a680006989800 0x3fc600007fc1c000 0xf3fc600007fc1c00

def z227 : W := mkw 0x8fd3938b0b400965 0x18fd3938b0b40096 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z228 : W := mkw 0x40082c7400127680 0x840082c740012768 0xd0063e7c2031ff8e 0xad0063e7c2031ff8

def z229 : W := mkw 0x0240138002400964 0x1024013800240096 0x0000018000000071 0x0000001800000007

def z230 : W := mkw 0x00c2828900000000 0x000c282890000000 0x11c6061c00000000 0x011c6061c0000000

def z231 : W := mkw 0x0411400014240000 0x0041140001424000 0x0e01c0001e000000 0x10e01c0001e00000

def z232 : W := mkw 0x0000400096240850 0x4000040009624085 0x000000001e000071 0x0000000001e00007

def z233 : W := mkw 0x0040028900000000 0x0004002890000000 0x400007ff80000000 0x0400007ff8000000

def z234 : W := mkw 0x3b40378000000000 0x13b4037800000000 0x7fc03f8000000000 0xd7fc03f800000000

def z235 : W := mkw 0x3f593fc26b401b64 0x13f593fc26b401b6 0xfff9ffe3ffc03fff 0xffff9ffe3ffc03ff

def z236 : W := mkw 0x0200512092302850 0x0020051209230285 0xee01f9e3de303c7d 0xfee01f9e3de303c7

def z237 : W := mkw 0x40082c5000021600 0x840082c500002160 0x0000380000001c04 0x00000380000001c0

def z238 : W := mkw 0x3940268069401324 0x1394026806940132 0x11c0060021c00382 0x011c0060021c0038

def z239 : W := mkw 0xffbfbd5b00000001 0x1ffbfbd5b0000000 0xae3ff87f80000000 0x4ae3ff87f8000000

def z240 : W := mkw 0x00000024805061b0 0x200000024805061b 0x00000000000023fb 0x000000000000023f

def z241 : W := mkw 0x0000000069401324 0x0000000006940132 0x0000000021c00382 0x00000000021c0038

def z242 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x1fc7c0003fc1c000 0x11fc7c0003fc1c00

def z243 : W := mkw 0xb9e6c2adf9f9e1b2 0x2b9e6c2adf9f9e1b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z244 : W := mkw 0x39c2a68d69c0d3a4 0x339c2a68d69c0d3a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z245 : W := mkw 0x702c6c74f0fbf7b0 0xa702c6c74f0fbf7b 0xf03e3e7c71ffffff 0xef03e3e7c71fffff

def z246 : W := mkw 0x04d3c2ad94f4e1b0 0x204d3c2ad94f4e1b 0xffffc7ffffffe3fb 0xfffffc7ffffffe3f

def z247 : W := mkw 0x390040007dad8002 0x0390040007dad800 0x3fc000007fffc000 0xf3fc000007fffc00

def z248 : W := mkw 0x0619594296260c50 0x40619594296260c5 0x2e39f983de0e1c75 0x52e39f983de0e1c7

def z249 : W := mkw 0x0411400014240000 0x0041140001424000 0x8039c000003e0000 0x08039c000003e000

def z250 : W := mkw 0x70eeaefd60dbf7a0 0xa70eeaefd60dbf7a 0xf1fe3e7c61ffff8e 0xef1fe3e7c61ffff8

def z251 : W := mkw 0x0411000004040000 0x0041100000404000 0x2e3800004e0e0000 0x42e3800004e0e000

def z252 : W := mkw 0x70242434601b7680 0x870242434601b768 0x1006061c603fff8e 0x21006061c603fff8

def z253 : W := mkw 0x42483ff402527fe4 0x942483ff402527fe 0x40003ffc00003fff 0x040003ffc00003ff

def z254 : W := mkw 0xffffffdb7fed9b67 0x1ffffffdb7fed9b6 0xffffffffffffffff 0xffffffffffffffff

def z255 : W := mkw 0xc4bf887f001b6481 0x8c4bf887f001b648 0x803fc07f803fc000 0x0803fc07f803fc00

def z256 : W := mkw 0xfdbfac74601b7680 0x8fdbfac74601b768 0xfffffe7c603fff8e 0xffffffe7c603fff8

def z257 : W := mkw 0x0000002400106080 0x0000000240010608 0x8006007c0031c000 0x08006007c0031c00

def z258 : W := mkw 0x8982800009808002 0x0898280000980800 0x01c0000001c00000 0x001c0000001c0000

def z259 : W := mkw 0x00c282ad80d0e1b0 0x200c282ad80d0e1b 0x51c607ffa1c1e3fb 0x051c607ffa1c1e3f

def z260 : W := mkw 0x0419486014362400 0x0041948601436240 0xee39f8605e3e3c0c 0xfee39f8605e3e3c0

def z261 : W := mkw 0xffffbfdb6d0d0003 0x1ffffbfdb6d0d000 0xffffffffce0e0000 0xdffffffffce0e000

def z262 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x11c6061c31f1e3fb 0x211c6061c31f1e3f

def z263 : W := mkw 0xbdb7c0001da48002 0x0bdb7c0001da4800 0xbfffc0001fc00000 0xdbfffc0001fc0000

def z264 : W := mkw 0x06195962ffbfac52 0x406195962ffbfac5 0xee39f9e3fffffc7d 0xfee39f9e3fffffc7

def z265 : W := mkw 0x0000402490306090 0x0000040249030609 0xd007c7ffb031e3fb 0xbd007c7ffb031e3f

def z266 : W := mkw 0x020011006b401b64 0x0020011006b401b6 0x6e0039807fc03fff 0xf6e0039807fc03ff

def z267 : W := mkw 0x0000000400004080 0x0000000040000408 0x1006061c2001c382 0x01006061c2001c38

def z268 : W := mkw 0xffffbfff805061b1 0x3ffffbfff805061b 0xffffffff800023fb 0xdffffffff800023f

def z269 : W := mkw 0xfffffffbff763f75 0x5fffffffbff763f7 0xfffffffffffe3fff 0xffffffffffffe3ff

def z270 : W := mkw 0xbff7b7806b401b64 0x1bff7b7806b401b6 0xffffff807fc03fff 0xfffffff807fc03ff

def z271 : W := mkw 0xff7d3fd200000001 0x1ff7d3fd20000000 0x7ff83f8000000000 0xd7ff83f800000000

def z272 : W := mkw 0xbd3500006d0d0002 0x0bd3500006d0d000 0xbe3e00006e3fc000 0xebe3e00006e3fc00

def z273 : W := mkw 0x000000006b401b64 0x0000000006b401b6 0x000000007fc03fff 0x2000000007fc03ff

def z274 : W := mkw 0x0000402096362c50 0x40000402096362c5 0xc001c1e3de3e3c7d 0xbc001c1e3de3e3c7

def z275 : W := mkw 0x3924000069090000 0x0392400006909000 0xbffe00007fffc000 0xfbffe00007fffc00

def z276 : W := mkw 0x0000000006060c40 0x40000000006060c4 0x000000004e0e1c04 0x0000000004e0e1c0

def z277 : W := mkw 0x00004024fdfde1b2 0x200004024fdfde1b 0x000000007fffe3fb 0x2000000007fffe3f

def z278 : W := mkw 0x8fd3d38b90e08131 0x38fd3d38b90e0813 0x0fc1c18391c00071 0x10fc1c18391c0007

def z279 : W := mkw 0xfdb7e4147dadd282 0x8fdb7e4147dadd28 0xbfffc61c7fffc382 0xfbfffc61c7fffc38

def z280 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x51c03f8021c03fff 0x051c03f8021c03ff

def z281 : W := mkw 0xbfd3f7807fe49b66 0x1bfd3f7807fe49b6 0x7fc1ff807fc03fff 0xf7fc1ff807fc03ff

def z282 : W := mkw 0x024037ad82507bf4 0x3024037ad82507bf 0x40003fff80003fff 0x040003fff80003ff

def z283 : W := mkw 0x46593fdb00000001 0x146593fdb0000000 0xee39ffff80000000 0xdee39ffff8000000

def z284 : W := mkw 0x0419486296362c50 0x40419486296362c5 0x8039c063de3e3c7d 0x28039c063de3e3c7

def z285 : W := mkw 0x0000000060090000 0x0000000006009000 0x00000000603fc000 0x200000000603fc00

def z286 : W := mkw 0xc4ff8adb00000001 0x0c4ff8adb0000000 0xd1ffc7ff80000000 0x9d1ffc7ff8000000

def z287 : W := mkw 0xc0a6801900000001 0x0c0a680190000000 0x0006001c00000000 0x00006001c0000000

def z288 : W := mkw 0x00c2c2ad96f6edf0 0x600c2c2ad96f6edf 0xd1c7c7ffffffffff 0xbd1c7c7fffffffff

def z289 : W := mkw 0x0000000460095280 0x8000000046009528 0x000000002001c382 0x0000000002001c38

def z290 : W := mkw 0xffffbfdb69898003 0x1ffffbfdb6989800 0xffffffffa1c1c000 0xdffffffffa1c1c00

def z291 : W := mkw 0x0000400014ad8002 0x00000400014ad800 0x00000000003fc000 0x000000000003fc00

def z292 : W := mkw 0xffffbfdb60001201 0x1ffffbfdb6000120 0xffffffffe0003f8e 0xfffffffffe0003f8

def z293 : W := mkw 0x00c2c28010e08120 0x000c2c28010e0812 0xd1c7c78031f1e3fb 0xbd1c7c78031f1e3f

def z294 : W := mkw 0x0619596696366cd0 0x40619596696366cd 0xfe3ffffffe3fffff 0xffe3ffffffe3ffff

def z295 : W := mkw 0xff7d3fdb00000001 0x1ff7d3fdb0000000 0x6e383fff80000000 0x46e383fff8000000

def z296 : W := mkw 0xffffbffb82122c51 0x5ffffbffb82122c5 0xffffffff80003c7d 0xdffffffff80003c7

def z297 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x41c1c7ff91c023fb 0x141c1c7ff91c023f

def z298 : W := mkw 0x0240138002400960 0x0024013800240096 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z299 : W := mkw 0x0000402496f6edf0 0x60000402496f6edf 0x000000007fffffff 0x2000000007ffffff

def z300 : W := mkw 0xffffffdb96240851 0x5ffffffdb9624085 0xffffffff9e000071 0xdffffffff9e00007

def z301 : W := mkw 0x702c2c74001b6480 0x8702c2c74001b648 0xf03e3e7c003fc000 0xcf03e3e7c003fc00

def z302 : W := mkw 0x0008486096362c50 0x40008486096362c5 0xe03838605e3e3c7d 0xee03838605e3e3c7

def z303 : W := mkw 0xcfdbbfdb00000001 0x1cfdbbfdb0000000 0x4fc1ffff80000000 0x14fc1ffff8000000

def z304 : W := mkw 0xfdf7e6997dad8003 0x1fdf7e6997dad800 0xbfffc61c7fffc000 0xfbfffc61c7fffc00

def z305 : W := mkw 0x0619594214240000 0x0061959421424000 0xee39f9e3de3e0000 0xfee39f9e3de3e000

def z306 : W := mkw 0x0000000000000000 0x0000000000000000 0x4000018010002079 0xb400001801000207

def z307 : W := mkw 0x402c0874001b6480 0x8402c0874001b648 0xe03e387c403ffc0c 0xee03e387c403ffc0

def z308 : W := mkw 0x3b483fe06b523f64 0x13b483fe06b523f6 0xfff83fe07ffe3fff 0xffff83fe07ffe3ff

def z309 : W := mkw 0x4008087400126480 0x8400808740012648 0x0000007c00000000 0x00000007c0000000

def z310 : W := mkw 0x7b6437946b495be4 0x97b6437946b495be 0x7fc63f9c7fc1ffff 0xf7fc63f9c7fc1fff

def z311 : W := mkw 0x0008086280122410 0x4000808628012241 0x0000006380000000 0x0000000638000000

def z312 : W := mkw 0xbdbfc8607dbfa402 0x0bdbfc8607dbfa40 0xfffff8607ffffc0c 0xffffff8607ffffc0

def z313 : W := mkw 0xff7d3fd26b401b65 0x1ff7d3fd26b401b6 0x7ff83f807fc03fff 0xf7ff83f807fc03ff

def z314 : W := mkw 0x3f5177807f641b64 0x13f5177807f641b6 0xfff9ff807ffe3fff 0xffff9ff807ffe3ff

def z315 : W := mkw 0x7b6c3ff4601b7680 0x97b6c3ff4601b768 0xfffe3ffc603fff8e 0xffffe3ffc603fff8

def z316 : W := mkw 0x3200350062001a40 0x03200350062001a4 0x7e003f807e003fff 0xf7e003f807e003ff

def z317 : W := mkw 0xffffbfdb02000841 0x1ffffbfdb0200084 0xffffffffde003c7d 0xfffffffffde003c7

def z318 : W := mkw 0x00c2c2a990f0a130 0x200c2c2a990f0a13 0xc1c1c1e391f02079 0xbc1c1c1e391f0207

def z319 : W := mkw 0x06dbdbef90f0e1b0 0x206dbdbef90f0e1b 0xffffffffb1f1e3fb 0xfffffffffb1f1e3f

def z320 : W := mkw 0x0619194206060c40 0x40619194206060c4 0x6e3839805e0e3c7d 0xf6e3839805e0e3c7

def z321 : W := mkw 0xc4ffcaff90f0e1b1 0x2c4ffcaff90f0e1b 0xd1ffc7ffb1f1e3fb 0xbd1ffc7ffb1f1e3f

def z322 : W := mkw 0x722c3d76e21b7ed0 0xc722c3d76e21b7ed 0xf03e3fffe03fffff 0xef03e3fffe03ffff

def z323 : W := mkw 0x394026806b401b64 0x1394026806b401b6 0x11c006007fc03fff 0x211c006007fc03ff

def z324 : W := mkw 0x00c2c28990e08130 0x200c2c28990e0813 0x51c1c783b1c023fb 0xb51c1c783b1c023f

def z325 : W := mkw 0x004002ad805061b0 0x2004002ad805061b 0x51c007ffb1c023fb 0xb51c007ffb1c023f

def z326 : W := mkw 0x763d3d52660f1e40 0xc763d3d52660f1e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z327 : W := mkw 0xffffffdb1da48003 0x1ffffffdb1da4800 0xffffffff9fc00000 0xdffffffff9fc0000

def z328 : W := mkw 0x3024002460196080 0x0302400246019608 0xf03e067c603fe38a 0xef03e067c603fe38

def z329 : W := mkw 0xbd35000000000000 0x0bd3500000000000 0x2e38000000000000 0x42e3800000000000

def z330 : W := mkw 0x02c2d3ad92f0e9f0 0x202c2d3ad92f0e9f 0xffc7fffffff1ffff 0xfffc7fffffff1fff

def z331 : W := mkw 0x743d6c76f43f7690 0xc743d6c76f43f769 0xf03ffe7fe03fff8e 0xef03ffe7fe03fff8

def z332 : W := mkw 0xfff7b79b00000001 0x1fff7b79b0000000 0x1fc7c79f80000000 0x11fc7c79f8000000

def z333 : W := mkw 0x702c6c74f03b7690 0x8702c6c74f03b769 0xf03ffffff03fffff 0xff03ffffff03ffff

def z334 : W := mkw 0x3940268069401324 0x1394026806940132 0x51c0078031c023fb 0xb51c0078031c023f

def z335 : W := mkw 0xff3d3d5200000001 0x1ff3d3d520000000 0xfe3e3e7c00000000 0xcfe3e3e7c0000000

def z336 : W := mkw 0x0000400090e08130 0x20000400090e0813 0x0000000011c00071 0x00000000011c0007

def z337 : W := mkw 0x0000002000102000 0x0000000200010200 0xc000006000302008 0xac00000600030200

def z338 : W := mkw 0x4024001400094080 0x8402400140009408 0x0006001c0001c000 0x00006001c0001c00

def z339 : W := mkw 0x00080864601b7680 0x800080864601b768 0xe0383860603fff8e 0xee0383860603fff8

def z340 : W := mkw 0x3b6437806b491b64 0x13b6437806b491b6 0xfffe3f807fffffff 0xffffe3f807ffffff

def z341 : W := mkw 0x0200110002000840 0x0020011000200084 0x2e0038004e001c04 0x42e0038004e001c0

def z342 : W := mkw 0x0bc2d3899be08974 0x30bc2d3899be0897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z343 : W := mkw 0xbbe6b7806bc99b66 0x1bbe6b7806bc99b6 0x7fc63f807fc1ffff 0xf7fc63f807fc1fff

def z344 : W := mkw 0x7b6c3fd06b401b64 0x17b6c3fd06b401b6 0xfffe3ffc7fc03fff 0xffffe3ffc7fc03ff

def z345 : W := mkw 0x0619194206060c40 0x40619194206060c4 0xee39f9e3ce0e1c04 0xdee39f9e3ce0e1c0

def z346 : W := mkw 0x46597ffb96362c51 0x546597ffb96362c5 0xee39ffffde3e3c7d 0xfee39ffffde3e3c7

def z347 : W := mkw 0x0000000000000000 0x0000000000000000 0x500006002000238a 0xa500006002000238

def z348 : W := mkw 0xbdb7800069000000 0x0bdb780006900000 0xbfffc0007fc00000 0xfbfffc0007fc0000

def z349 : W := mkw 0x702c2c54600b5680 0x8702c2c54600b568 0x303e3e1c600fdf86 0x4303e3e1c600fdf8

def z350 : W := mkw 0x8fd3d38b96240851 0x58fd3d38b9624085 0x0fc1c1839e000071 0x10fc1c1839e00007

def z351 : W := mkw 0x3b4077807fed9b66 0x13b4077807fed9b6 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z352 : W := mkw 0xbd3500006d0d0002 0x0bd3500006d0d000 0x3ff800007fce0000 0xf3ff800007fce000

def z353 : W := mkw 0x84b7c00014ad8002 0x084b7c00014ad800 0x91ffc00031ffc000 0xb91ffc00031ffc00

def z354 : W := mkw 0x796c2ef4695b77a4 0x9796c2ef4695b77a 0xf1fe3e7c61ffff8e 0xef1fe3e7c61ffff8

def z355 : W := mkw 0x3b40378002000840 0x13b4037800200084 0x7fc03f805e003c7d 0xf7fc03f805e003c7

def z356 : W := mkw 0xf4bfac7f601b7681 0x8f4bfac7f601b768 0xf03ffe7fe03fff8e 0xef03ffe7fe03fff8

def z357 : W := mkw 0x3240378062401b64 0x13240378062401b6 0x70003f8060003fff 0xe70003f8060003ff

def z358 : W := mkw 0x0619596696f6edf0 0x60619596696f6edf 0xee39f9e3ffffffff 0xfee39f9e3fffffff

def z359 : W := mkw 0x39c2e6adf9f0f3b4 0x339c2e6adf9f0f3b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z360 : W := mkw 0x3b4077a0fb703b74 0x13b4077a0fb703b7 0xffc1ffe3fff03fff 0xfffc1ffe3fff03ff

def z361 : W := mkw 0x0040028000400120 0x0004002800040012 0x40000780000023fb 0x040000780000023f

def z362 : W := mkw 0x0000000000400120 0x0000000000040012 0x0000000031c023fb 0x20000000031c023f

def z363 : W := mkw 0xfffffffff0fbf7b1 0xbfffffffff0fbf7b 0xfffffffff1ffffff 0xffffffffff1fffff

def z364 : W := mkw 0xbdb7e4007dad9202 0x0bdb7e4007dad920 0xfffffe007fffff8e 0xffffffe007fffff8

def z365 : W := mkw 0x8493c00014a48002 0x08493c00014a4800 0x0001c00000000000 0x00001c0000000000

def z366 : W := mkw 0xf9e6a69900000001 0x1f9e6a6990000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z367 : W := mkw 0x3940268000000000 0x1394026800000000 0x11c0060000000000 0x011c006000000000

def z368 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xa03e387c403fdc04 0x4a03e387c403fdc0

def z369 : W := mkw 0x069bd96296b6ac50 0x4069bd96296b6ac5 0xfffff9e3fffffc7d 0xffffff9e3fffffc7

def z370 : W := mkw 0x06db9bcb00000000 0x006db9bcb0000000 0xffffffff80000000 0xdffffffff8000000

def z371 : W := mkw 0xffffbfdb6b001a45 0x1ffffbfdb6b001a4 0xffffffffce001c04 0xdffffffffce001c0

def z372 : W := mkw 0xbfbfd9427dad8002 0x0bfbfd9427dad800 0xfffff9e3ffffc000 0xffffff9e3ffffc00

def z373 : W := mkw 0xc43d085200000001 0x0c43d08520000000 0x0038000000000000 0x0003800000000000

def z374 : W := mkw 0x46197d7696367ed0 0xc46197d7696367ed 0xee39ffffde3e3fff 0xfee39ffffde3e3ff

def z375 : W := mkw 0x3040268060401320 0x0304026806040132 0x71c03f8071c03fff 0xf71c03f8071c03ff

def z376 : W := mkw 0x84bfc86294bfa412 0x484bfc86294bfa41 0x803fc063803fc000 0x0803fc063803fc00

def z377 : W := mkw 0xfdffeefdfdfff7b2 0xafdffeefdfdfff7b 0xffffffffffffffff 0xffffffffffffffff

def z378 : W := mkw 0xffffffdb90e08131 0x3ffffffdb90e0813 0xffffffff91c00071 0xdffffffff91c0007

def z379 : W := mkw 0x3b0035006b401b64 0x13b0035006b401b6 0x2e0038007fc03fff 0x62e0038007fc03ff

def z380 : W := mkw 0x3b4037800b400964 0x13b4037800b40096 0x7fc03f801fc00071 0xd7fc03f801fc0007

def z381 : W := mkw 0x0411402096362c50 0x40411402096362c5 0xae39c0005e3e3c7d 0xfae39c0005e3e3c7

def z382 : W := mkw 0x30240024601b7680 0x830240024601b768 0xb03e0000603fff8e 0xeb03e0000603fff8

def z383 : W := mkw 0xfbeebfdb00000001 0x1fbeebfdb0000000 0x51c63fff80000000 0x051c63fff8000000

def z384 : W := mkw 0x702c2c5060090000 0x0702c2c506009000 0xf03e3e7c603fc000 0xef03e3e7c603fc00

def z385 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xae3fc0004e3fc000 0x4ae3fc0004e3fc00

def z386 : W := mkw 0xffffffff90b0e091 0x3ffffffff90b0e09 0xffffffff8031c000 0xdffffffff8031c00

def z387 : W := mkw 0x8d93c0001da48002 0x08d93c0001da4800 0x9fc7c0003ff1c000 0xb9fc7c0003ff1c00

def z388 : W := mkw 0x069bd96f96b6ecd0 0x6069bd96f96b6ecd 0xee3ff9ffde3ffc7d 0xfee3ff9ffde3ffc7

def z389 : W := mkw 0x0419486294362410 0x4041948629436241 0xc039c1e3903e2079 0xbc039c1e3903e207

def z390 : W := mkw 0x3940028069400120 0x0394002806940012 0x7fc007807fc023fb 0xf7fc007807fc023f

def z391 : W := mkw 0x3f593fc26f461f64 0x53f593fc26f461f6 0x7ff83f807fce3fff 0xf7ff83f807fce3ff

def z392 : W := mkw 0xbf7537806f4d1b66 0x1bf7537806f4d1b6 0x7ff83f807fce3fff 0xf7ff83f807fce3ff

def z393 : W := mkw 0x0f5153829f640974 0x50f5153829f64097 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z394 : W := mkw 0xffffbfdb69401325 0x1ffffbfdb6940132 0xffffffffa1c00382 0xdffffffffa1c0038

def z395 : W := mkw 0x0240378002401b64 0x10240378002401b6 0x6e003f805e003fff 0xf6e003f805e003ff

def z396 : W := mkw 0x7b483ff46b527fe4 0x97b483ff46b527fe 0x7fc03ffc7fc03fff 0xf7fc03ffc7fc03ff

def z397 : W := mkw 0x0082800000808000 0x0008280000080800 0x11c6000021c1c000 0x011c6000021c1c00

def z398 : W := mkw 0x0000000400c0c1a0 0x20000000400c0c1a 0x0000000021c1c382 0x00000000021c1c38

def z399 : W := mkw 0x00004024f63f7ed0 0xc00004024f63f7ed 0x000000007e3fffff 0x2000000007e3ffff

def z400 : W := mkw 0x7b6c3fd000000000 0x17b6c3fd00000000 0xfffe3ffc00000000 0xdfffe3ffc0000000

def z401 : W := mkw 0x8493800b00000001 0x08493800b0000000 0x0001c00380000000 0x00001c0038000000

def z402 : W := mkw 0x30c2e6adf0f0f3b0 0x230c2e6adf0f0f3b 0xf1c7fffff1f1ffff 0xff1c7fffff1f1fff

def z403 : W := mkw 0xc4bfc85b14ad8003 0x0c4bfc85b14ad800 0x803fc07f803fc000 0x0803fc07f803fc00

def z404 : W := mkw 0x363d5962f63f2c50 0x4363d5962f63f2c5 0xfe3ff9e3fe3ffc7d 0xffe3ff9e3fe3ffc7

def z405 : W := mkw 0x70082c7460127680 0x870082c746012768 0x70003e7c60003f8e 0xe70003e7c60003f8

def z406 : W := mkw 0x702c2c5060001200 0x0702c2c506000120 0xf03e3e7c60003f8e 0xef03e3e7c60003f8

def z407 : W := mkw 0x0082c02410b0e080 0x00082c02410b0e08 0xd1c7c67c31f1e38a 0xbd1c7c67c31f1e38

def z408 : W := mkw 0xb9a6800069898002 0x0b9a680006989800 0xb1fe000061ffc000 0xeb1fe000061ffc00

def z409 : W := mkw 0x3000240000000000 0x0300024000000000 0x70003e0000000000 0xc70003e000000000

def z410 : W := mkw 0x39c2c2adf9f0e1b0 0x239c2c2adf9f0e1b 0xffc7c7fffff1e3fb 0xfffc7c7fffff1e3f

def z411 : W := mkw 0x00cacaed90f2e5b0 0x200cacaed90f2e5b 0xf1fffffff1ffffff 0xff1fffffff1fffff

def z412 : W := mkw 0xff3d3d526b001a45 0x1ff3d3d526b001a4 0x2e3838004e001c04 0x42e3838004e001c0

def z413 : W := mkw 0x8dd3c2ad9df4e1b2 0x28dd3c2ad9df4e1b 0xdfc7c7ffbff1e3fb 0xbdfc7c7ffbff1e3f

def z414 : W := mkw 0x8f9bd9629fb6ac52 0x48f9bd9629fb6ac5 0xeff9f9e3dffe3c7d 0xfeff9f9e3dffe3c7

def z415 : W := mkw 0x3b00350000000000 0x13b0035000000000 0x2e00380000000000 0x42e0038000000000

def z416 : W := mkw 0xfdbf885b00000001 0x0fdbf885b0000000 0xbfffc07f80000000 0xdbfffc07f8000000

def z417 : W := mkw 0x00c2c2adf0fbf7b0 0xa00c2c2adf0fbf7b 0xd1c7c7fff1ffffff 0xbd1c7c7fff1fffff

def z418 : W := mkw 0x40aec87d90bbe490 0xa40aec87d90bbe49 0x803fc07f803fc000 0x0803fc07f803fc00

def z419 : W := mkw 0x0619596296362c50 0x40619596296362c5 0x2e3838005e3e3c7d 0x62e3838005e3e3c7

def z420 : W := mkw 0x0082c00010a08000 0x00082c00010a0800 0x01c1c00011c00000 0x101c1c00011c0000

def z421 : W := mkw 0xbfd3b78b00000001 0x1bfd3b78b0000000 0x7fc1ff8380000000 0xd7fc1ff838000000

def z422 : W := mkw 0x00c282ad00106080 0x000c282ad0010608 0xd1c7c7ffa031e38a 0xbd1c7c7ffa031e38

def z423 : W := mkw 0xc6bfd97b96362c51 0x4c6bfd97b96362c5 0xee3ff9ffde3e3c7d 0xfee3ff9ffde3e3c7

def z424 : W := mkw 0x8d93c0001da48002 0x08d93c0001da4800 0xaff9c0005ffe0000 0xfaff9c0005ffe000

def z425 : W := mkw 0x3b483fe2eb523f74 0x53b483fe2eb523f7 0x7fc03fe3ffc03fff 0xf7fc03fe3ffc03ff

def z426 : W := mkw 0x000000006b001a44 0x0000000006b001a4 0x000000004e001c04 0x0000000004e001c0

def z427 : W := mkw 0xbdb7800069898002 0x0bdb780006989800 0xbfffc00021c1c000 0xdbfffc00021c1c00

def z428 : W := mkw 0xf9e6e6bd90f0e1b1 0x3f9e6e6bd90f0e1b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z429 : W := mkw 0x0611510296240850 0x4061151029624085 0x6e01f983de003c7d 0xf6e01f983de003c7

def z430 : W := mkw 0x049bc86f94b6e490 0x6049bc86f94b6e49 0x803fc07f803fc000 0x0803fc07f803fc00

def z431 : W := mkw 0x7024241460095280 0x8702424146009528 0x70063e1c6001ff8e 0xe70063e1c6001ff8

def z432 : W := mkw 0x4008085b00000001 0x04008085b0000000 0x0000007f80000000 0x00000007f8000000

def z433 : W := mkw 0x726c3ff4625b7fe4 0x9726c3ff4625b7fe 0xf03e3ffc603fffff 0xef03e3ffc603ffff

def z434 : W := mkw 0x3024000060090000 0x0302400006009000 0x20380000400e0000 0x420380000400e000

def z435 : W := mkw 0xfffffffff63f7ed1 0xdfffffffff63f7ed 0xfffffffffe3fffff 0xffffffffffe3ffff

def z436 : W := mkw 0xbfb7d102ffad8852 0x4bfb7d102ffad885 0xbfffc183ffffc071 0xfbfffc183ffffc07

def z437 : W := mkw 0x763d3d76601b7680 0x8763d3d76601b768 0xfe3fffffe03fff8e 0xffe3fffffe03fff8

def z438 : W := mkw 0x06595be296762d70 0x406595be296762d7 0xfff9ffe3fffe3fff 0xffff9ffe3fffe3ff

def z439 : W := mkw 0x0000400090200010 0x0000040009020001 0x0001c18390000071 0x10001c1839000007

def z440 : W := mkw 0xbff7938b00000001 0x1bff7938b0000000 0xbfffc18380000000 0xdbfffc1838000000

def z441 : W := mkw 0x7b2c3d746b1b7ec4 0x97b2c3d746b1b7ec 0xfe3e3e7c6e3fff8e 0xefe3e3e7c6e3fff8

def z442 : W := mkw 0x702c2c5000000000 0x0702c2c500000000 0x2038380000000000 0x4203838000000000

def z443 : W := mkw 0x0200110000000000 0x0020011000000000 0x6e00398000000000 0xd6e0039800000000

def z444 : W := mkw 0x00c282ad805061b0 0x200c282ad805061b 0xd1c7c7ff800023fb 0x9d1c7c7ff800023f

def z445 : W := mkw 0xfbe6b79900000001 0x1fbe6b7990000000 0x7fc63f9c00000000 0xd7fc63f9c0000000

def z446 : W := mkw 0xfdffaedb00000001 0x1fdffaedb0000000 0x91ffc67f80000000 0x091ffc67f8000000

def z447 : W := mkw 0x004002a4005061a0 0x0004002a4005061a 0xd1c607fc31f1e3fb 0xbd1c607fc31f1e3f

def z448 : W := mkw 0xbd93c0007da48002 0x0bd93c0007da4800 0x3fc1c0007fc00000 0xf3fc1c0007fc0000

def z449 : W := mkw 0xbdb7800060090000 0x0bdb780006009000 0xbfffc000603fc000 0xfbfffc000603fc00

def z450 : W := mkw 0x0000000000000000 0x0000000000000000 0x11c0000031c00000 0xb11c0000031c0000

def z451 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x2ff9c0005fce0000 0x52ff9c0005fce000

def z452 : W := mkw 0x06595bef96766df0 0x606595bef96766df 0xee39ffffde3e3fff 0xfee39ffffde3e3ff

def z453 : W := mkw 0x0000000060001200 0x0000000006000120 0x0000000060003f8e 0x20000000060003f8

def z454 : W := mkw 0xffffbfff00106081 0x1ffffbfff0010608 0xffffffffa031e38a 0xfffffffffa031e38

def z455 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x1fc007803fc003f3 0x11fc007803fc003f

def z456 : W := mkw 0xbff7f7807dad8002 0x1bff7f7807dad800 0xffffff807fffc000 0xfffffff807fffc00

def z457 : W := mkw 0xbff7f7adfffdfbf6 0x3bff7f7adfffdfbf 0xffffffffffffffff 0xffffffffffffffff

def z458 : W := mkw 0x0208596292322c50 0x40208596292322c5 0xc001f9e390303c7d 0xbc001f9e390303c7

def z459 : W := mkw 0xffbffd527dad8003 0x1ffbffd527dad800 0xbffff8007fffc000 0xfbffff8007fffc00

def z460 : W := mkw 0x0000000069898002 0x0000000006989800 0x0000000021c1c000 0x00000000021c1c00

def z461 : W := mkw 0xff3d3d5206060c41 0x5ff3d3d5206060c4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z462 : W := mkw 0xf4bfac5b00000001 0x0f4bfac5b0000000 0xf03ffe7f80000000 0xcf03ffe7f8000000

def z463 : W := mkw 0xbfd3b78b6b401b65 0x1bfd3b78b6b401b6 0x7fc1ff83ffc03fff 0xf7fc1ff83ffc03ff

def z464 : W := mkw 0xbdb7c0007fed9b66 0x0bdb7c0007fed9b6 0xbfffc0007fffffff 0xfbfffc0007ffffff

def z465 : W := mkw 0x0040028000400120 0x0004002800040012 0x01c0018011c00071 0x101c0018011c0007

def z466 : W := mkw 0x0611512296342850 0x4061151229634285 0xce01c1e39e302079 0xbce01c1e39e30207

def z467 : W := mkw 0x8fd3938b00000001 0x18fd3938b0000000 0xdfc7c7ff80000000 0x9dfc7c7ff8000000

def z468 : W := mkw 0x7024241460095280 0x8702424146009528 0xb03e061c603fc382 0xeb03e061c603fc38

def z469 : W := mkw 0x792c2c74691b7680 0x8792c2c74691b768 0xfffe3e7c7fffff8e 0xffffe3e7c7fffff8

def z470 : W := mkw 0x0000002400106080 0x0000000240010608 0x4000067c0000238a 0x04000067c0000238

def z471 : W := mkw 0xbf3d5962ff3f2c52 0x4bf3d5962ff3f2c5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z472 : W := mkw 0x00c2c2adfbf0fbf4 0x200c2c2adfbf0fbf 0xd1c7c7fffff1ffff 0xbd1c7c7fffff1fff

def z473 : W := mkw 0x706c2efde05b77b0 0xa706c2efde05b77b 0xf03e3fffe03fffff 0xef03e3fffe03ffff

def z474 : W := mkw 0xffffffff7dbff683 0x9ffffffff7dbff68 0xffffffffffffff8e 0xfffffffffffffff8

def z475 : W := mkw 0x0000402090302010 0x0000040209030201 0x8001c06380300000 0x08001c0638030000

def z476 : W := mkw 0x0419084204060400 0x4041908420406040 0x00380000000e0000 0x000380000000e000

def z477 : W := mkw 0x0611110200000000 0x0061111020000000 0x0e01c18380000000 0x10e01c1838000000

def z478 : W := mkw 0x0000240000001200 0x0000024000000120 0x40003e0000003f8e 0x040003e0000003f8

def z479 : W := mkw 0xffffffff96f6edf1 0x7ffffffff96f6edf 0xffffffffffffffff 0xffffffffffffffff

def z480 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0x60383e7c400e3f8e 0x460383e7c400e3f8

def z481 : W := mkw 0xf9aeac74699bf682 0x8f9aeac74699bf68 0xf1fe3e7c61ffff8e 0xef1fe3e7c61ffff8

def z482 : W := mkw 0xfd3d2c506d0f1602 0x8fd3d2c506d0f160 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z483 : W := mkw 0x702c6c74f63f7ed0 0xc702c6c74f63f7ed 0xf03e3e7c7e3fffff 0xef03e3e7c7e3ffff

def z484 : W := mkw 0x3f593fc200000000 0x13f593fc20000000 0xfff9ffe380000000 0xdfff9ffe38000000

def z485 : W := mkw 0x3000240060001200 0x0300024006000120 0x1000060020000382 0x0100006002000038

def z486 : W := mkw 0xfbe6b7996b401b65 0x1fbe6b7996b401b6 0x7fc63f9c7fc03fff 0xf7fc63f9c7fc03ff

def z487 : W := mkw 0x000000000b400964 0x0000000000b40096 0x000000001fc00071 0x0000000001fc0007

def z488 : W := mkw 0x706c2ef4605b77a0 0x8706c2ef4605b77a 0xf1fe3ffc71ffffff 0xff1fe3ffc71fffff

def z489 : W := mkw 0x0619196200122400 0x0061919620012240 0xee39f9e3c03e3c0c 0xfee39f9e3c03e3c0

def z490 : W := mkw 0xbdf7c2ad90f0e1b0 0x2bdf7c2ad90f0e1b 0xffffc7ffb1f1e3fb 0xfffffc7ffb1f1e3f

def z491 : W := mkw 0x0008486090322410 0x0000848609032241 0xe039f9e3d03e3c7d 0xfe039f9e3d03e3c7

def z492 : W := mkw 0x0008084000020400 0x0000808400002040 0x20383800400e1c04 0x420383800400e1c0

def z493 : W := mkw 0xb4b7c00074ad8002 0x0b4b7c00074ad800 0xb03fc000603fc000 0xeb03fc000603fc00

def z494 : W := mkw 0xfdbfc8747dbfe482 0x8fdbfc8747dbfe48 0xbfffc07c7fffc000 0xfbfffc07c7fffc00

def z495 : W := mkw 0x3b40378002401b64 0x13b40378002401b6 0x7fc03f8000003fff 0xd7fc03f8000003ff

def z496 : W := mkw 0x000000006d0d0002 0x0000000006d0d000 0x000000004e0e0000 0x0000000004e0e000

def z497 : W := mkw 0x3024240060091200 0x0302424006009120 0xf03e3e00603fff8e 0xef03e3e00603fff8

def z498 : W := mkw 0x0040028000400120 0x0004002800040012 0x11c0060021c00382 0x011c0060021c0038

def z499 : W := mkw 0x0208194200000000 0x0020819420000000 0x400039e380000000 0x0400039e38000000

def z500 : W := mkw 0x42483fff805061b1 0x342483fff805061b 0x40003fff800023fb 0x040003fff800023f

def z501 : W := mkw 0x36197d62f6363e50 0x436197d62f6363e5 0xfe39ffe3fe3e3fff 0xffe39ffe3fe3e3ff

def z502 : W := mkw 0xffffffdb14ad8003 0x1ffffffdb14ad800 0xffffffff803fc000 0xdffffffff803fc00

def z503 : W := mkw 0xf9a6a4146989d282 0x8f9a6a4146989d28 0x11c6061c21c1c382 0x011c6061c21c1c38

def z504 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xae39f863ce3e1c04 0x4ae39f863ce3e1c0

def z505 : W := mkw 0x3bc2f7ad90f0e1b0 0x33bc2f7ad90f0e1b 0xffc7ffffb1f1e3fb 0xfffc7ffffb1f1e3f

def z506 : W := mkw 0x00004020ff763f74 0x400004020ff763f7 0x000000007ffe3fff 0x2000000007ffe3ff

def z507 : W := mkw 0x0619594296240850 0x4061959429624085 0xee39f9e39e000071 0xdee39f9e39e00007

def z508 : W := mkw 0xfffffffb94362411 0x5fffffffb9436241 0xffffffff803e0000 0xdffffffff803e000

def z509 : W := mkw 0x34354000742d0000 0x034354000742d000 0xbe3fc0007e3fc000 0xfbe3fc0007e3fc00

def z510 : W := mkw 0x8fdb9bcb00000001 0x18fdb9bcb0000000 0xeff9f9e380000000 0xdeff9f9e38000000

def z511 : W := mkw 0x0419084200000000 0x0041908420000000 0x8039c06380000000 0x08039c0638000000

def z512 : W := mkw 0x40082c5000000000 0x040082c500000000 0x40003e7c00000000 0x040003e7c0000000

def z513 : W := mkw 0x84b7c02d94bde092 0x284b7c02d94bde09 0x803fc07f803fc000 0x0803fc07f803fc00

def z514 : W := mkw 0x763d7d72f63f3e50 0xc763d7d72f63f3e5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z515 : W := mkw 0x00000024601b7680 0x800000024601b768 0xd006067c603fff8e 0xad006067c603fff8

def z516 : W := mkw 0x000040001da48002 0x0000040001da4800 0x000000001fc00000 0x0000000001fc0000

def z517 : W := mkw 0xff3d3d526d0d0003 0x1ff3d3d526d0d000 0x2e3838004e0e0000 0x42e3838004e0e000

def z518 : W := mkw 0x06dbdbeb96f6ad70 0x606dbdbeb96f6ad7 0xeff9f9e3dffe3c7d 0xfeff9f9e3dffe3c7

def z519 : W := mkw 0x0082c02d90b0e090 0x20082c02d90b0e09 0xc007c1ff9031e079 0xbc007c1ff9031e07

def z520 : W := mkw 0x84f7c2ad94fde1b2 0x284f7c2ad94fde1b 0xd1ffc7ffb1ffe3fb 0xbd1ffc7ffb1ffe3f

def z521 : W := mkw 0x8fd3d3af90f0e1b1 0x38fd3d3af90f0e1b 0xdfc7c7ffb1f1e3fb 0xbdfc7c7ffb1f1e3f

def z522 : W := mkw 0x0082800d0080c080 0x20082800d0080c08 0x0006001c0001c000 0x00006001c0001c00

def z523 : W := mkw 0xf924241000000001 0x1f92424100000000 0x0000000000000000 0x0000000000000000

def z524 : W := mkw 0x0000000002000840 0x0000000000200084 0x000000005e003c7d 0x2000000005e003c7

def z525 : W := mkw 0x0b4013800b400964 0x10b4013800b40096 0x6fc039805fc03c7d 0xf6fc039805fc03c7

def z526 : W := mkw 0x06597fe296763f74 0x506597fe296763f7 0xee39ffe3de3e3fff 0xfee39ffe3de3e3ff

def z527 : W := mkw 0xf9e6a69969898003 0x1f9e6a6996989800 0x11c6061c21c1c000 0x011c6061c21c1c00

def z528 : W := mkw 0xbdb7c020ffbfac52 0x4bdb7c020ffbfac5 0xbfffc0007ffffc7d 0xfbfffc0007ffffc7

def z529 : W := mkw 0xffffbffb00122401 0x1ffffbffb0012240 0xffffffffc03e3c0c 0xfffffffffc03e3c0

def z530 : W := mkw 0x42483fff00127681 0x942483fff0012768 0x40003fff80003f8e 0x040003fff80003f8

def z531 : W := mkw 0x00000000600b1600 0x800000000600b160 0x00000000400e1c04 0x000000000400e1c0

def z532 : W := mkw 0xffffffdb14240001 0x1ffffffdb1424000 0xffffffffde3e0000 0xfffffffffde3e000

def z533 : W := mkw 0x0082c02090b0a010 0x00082c02090b0a01 0xd1c7c1e3b1f1e079 0xbd1c7c1e3b1f1e07

def z534 : W := mkw 0x0000002082122c50 0x40000002082122c5 0x0000000000003c7d 0x00000000000003c7

def z535 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0xc001c1e3b1f1e3fb 0xbc001c1e3b1f1e3f

def z536 : W := mkw 0xfffffffffdfde1b3 0x3fffffffffdfde1b 0xffffffffffffe3fb 0xfffffffffffffe3f

def z537 : W := mkw 0x79642694694953a4 0x979642694694953a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z538 : W := mkw 0x0619196282122c50 0x40619196282122c5 0xee39f9e380003c7d 0xdee39f9e380003c7

def z539 : W := mkw 0x3bc2b78d6bc0dbe4 0x33bc2b78d6bc0dbe 0x7fc63f9c7fc1ffff 0xf7fc63f9c7fc1fff

def z540 : W := mkw 0x702c2c50600b1600 0x8702c2c50600b160 0xb03e3800603fdc04 0xeb03e3800603fdc0

def z541 : W := mkw 0x0940028009400124 0x1094002800940012 0x01c0000001c00000 0x001c0000001c0000

def z542 : W := mkw 0x702c6c747dbff682 0x8702c6c747dbff68 0xf03e3e7c7fffff8e 0xef03e3e7c7fffff8

def z543 : W := mkw 0xffffbfdf60095281 0x9ffffbfdf6009528 0xffffffffa001c382 0xdffffffffa001c38

def z544 : W := mkw 0x0611510016240840 0x0061151001624084 0xee39f9805e3e3c7d 0xfee39f9805e3e3c7

def z545 : W := mkw 0x0611110206040840 0x4061111020604084 0x0e0000000e000000 0x00e0000000e00000

def z546 : W := mkw 0x402c0874001b6480 0x8402c0874001b648 0xd03e067c203fe38a 0xad03e067c203fe38

def z547 : W := mkw 0x0000000000000000 0x0000000000000000 0x2e0000005e000000 0xf2e0000005e00000

def z548 : W := mkw 0xffffbfff6b5b7fe5 0x9ffffbfff6b5b7fe 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x3b0035006b001a44 0x13b0035006b001a4 0x7e003e006e003f8e 0xe7e003e006e003f8

def z550 : W := mkw 0x302c0860601b2400 0x0302c0860601b240 0xf03e3860603ffc0c 0xef03e3860603ffc0

def z551 : W := mkw 0x40482efd805277b0 0xa40482efd805277b 0x40003fff80003fff 0x040003fff80003ff

def z552 : W := mkw 0xffffffdb10a08001 0x1ffffffdb10a0800 0xffffffffb1f1c000 0xfffffffffb1f1c00

def z553 : W := mkw 0xbdb7c020fdbda012 0x0bdb7c020fdbda01 0xffffc1e3ffffe079 0xfffffc1e3ffffe07

def z554 : W := mkw 0x0200110002000840 0x0020011000200084 0x0e0001801e000071 0x10e0001801e00007

def z555 : W := mkw 0xb9a6800000000000 0x0b9a680000000000 0x11c6000000000000 0x011c600000000000

def z556 : W := mkw 0x42caffff90f0e1b1 0x342caffff90f0e1b 0xd1c7ffffb1f1e3fb 0xbd1c7ffffb1f1e3f

def z557 : W := mkw 0x402c0850000b0400 0x8402c0850000b040 0x00380000000e0000 0x000380000000e000

def z558 : W := mkw 0x00004020ffbfac52 0x400004020ffbfac5 0x000000007ffffc7d 0x2000000007ffffc7

def z559 : W := mkw 0x3b4013806b400964 0x13b4013806b40096 0x3fc001807fc00071 0xf3fc001807fc0007

def z560 : W := mkw 0x702c2c7400127680 0x8702c2c740012768 0xf03e3e7c00003f8e 0xcf03e3e7c00003f8

def z561 : W := mkw 0xbdb7c024fdfde1b2 0x2bdb7c024fdfde1b 0xbfffc0007fffe3fb 0xfbfffc0007fffe3f

def z562 : W := mkw 0xfffffffbffbfac53 0x5fffffffbffbfac5 0xfffffffffffffc7d 0xffffffffffffffc7

def z563 : W := mkw 0x0082c02d90b0e090 0x20082c02d90b0e09 0xd007c67fa031e38a 0xad007c67fa031e38

def z564 : W := mkw 0xfdbfec507daf9602 0x8fdbfec507daf960 0xbffff8007fffdc04 0xfbffff8007fffdc0

def z565 : W := mkw 0x8d93c0007dad8002 0x08d93c0007dad800 0x0fc1c0007fffc000 0x30fc1c0007fffc00

def z566 : W := mkw 0x8fd3d38b1da48003 0x18fd3d38b1da4800 0x0fc1c1839fc00000 0x10fc1c1839fc0000

def z567 : W := mkw 0x0611510296240850 0x4061151029624085 0xae39c183de3e0071 0xfae39c183de3e007

def z568 : W := mkw 0x0619196206162c40 0x40619196206162c4 0xee3838604e3e3c0c 0xeee3838604e3e3c0

def z569 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x91ffc00021ffc000 0x091ffc00021ffc00

def z570 : W := mkw 0xb924000069090002 0x0b92400006909000 0x0000000000000000 0x0000000000000000

def z571 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x6e003f804e003fff 0x46e003f804e003ff

def z572 : W := mkw 0xbfffffe2ffffbf76 0x5bfffffe2ffffbf7 0xffffffe3ffffffff 0xfffffffe3fffffff

def z573 : W := mkw 0xb9e6a68069c99326 0x1b9e6a68069c9932 0x11c6060021c1c382 0x011c6060021c1c38

def z574 : W := mkw 0xbdb7c00010a08000 0x0bdb7c00010a0800 0xbfffc00031f1c000 0xfbfffc00031f1c00

def z575 : W := mkw 0x4040269900000001 0x1404026990000000 0x0000061c00000000 0x00000061c0000000

def z576 : W := mkw 0x00c2828d00c0c1a0 0x200c2828d00c0c1a 0xd1c7c7ffa1c1c382 0x9d1c7c7ffa1c1c38

def z577 : W := mkw 0x763d7d7296362c50 0x4763d7d7296362c5 0xfe3fffffde3e3c7d 0xffe3fffffde3e3c7

def z578 : W := mkw 0x3982c00079a08000 0x03982c00079a0800 0xbfc7c0007ff1c000 0xfbfc7c0007ff1c00

def z579 : W := mkw 0xbfbf994200000000 0x0bfbf99420000000 0xfffff9e380000000 0xdfffff9e38000000

def z580 : W := mkw 0x00c2c28d10e0c1a0 0x200c2c28d10e0c1a 0x91c7c61c31f1c382 0xb91c7c61c31f1c38

def z581 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xc007c7ff8031e3fb 0x0c007c7ff8031e3f

def z582 : W := mkw 0x0082c02d90f0e1b0 0x20082c02d90f0e1b 0x8007c07fb1f1e3fb 0x28007c07fb1f1e3f

def z583 : W := mkw 0x06195966f63f7ed0 0xc06195966f63f7ed 0xee39f9e3fe3fffff 0xfee39f9e3fe3ffff

def z584 : W := mkw 0x024037806b401b64 0x1024037806b401b6 0x40003f807fc03fff 0x240003f807fc03ff

def z585 : W := mkw 0x763d3d76661f7ec0 0xc763d3d76661f7ec 0xfe3e3e7c6e3fff8e 0xefe3e3e7c6e3fff8

def z586 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0x50063e7c2001ff8e 0x050063e7c2001ff8

def z587 : W := mkw 0x0208196002122c40 0x00208196002122c4 0xee3839e05e3e3c7d 0xfee3839e05e3e3c7

def z588 : W := mkw 0xbdb780006d8d8002 0x0bdb780006d8d800 0x3ffe00006fcfc000 0x43ffe00006fcfc00

def z589 : W := mkw 0x722c3d74621b7ec0 0x8722c3d74621b7ec 0xfe3e3ffc7e3fffff 0xffe3e3ffc7e3ffff

def z590 : W := mkw 0xbfffdbefffffedf2 0x6bfffdbefffffedf 0xffffffffffffffff 0xffffffffffffffff

def z591 : W := mkw 0x80a6800000898002 0x080a680000089800 0x000600000001c000 0x0000600000001c00

def z592 : W := mkw 0x0008086000122400 0x0000808600012240 0x80380060003e0000 0x080380060003e000

def z593 : W := mkw 0x8fdbdbeb96362c51 0x58fdbdbeb96362c5 0xeff9f9e3de3e3c7d 0xfeff9f9e3de3e3c7

def z594 : W := mkw 0xff3d3d5200000001 0x1ff3d3d520000000 0xee39f9e380000000 0xdee39f9e38000000

def z595 : W := mkw 0x0619596290302010 0x0061959629030201 0xee39f9e390302079 0xfee39f9e39030207

def z596 : W := mkw 0x702c2c7400106080 0x0702c2c740010608 0xf03e3e7c2031e38a 0xef03e3e7c2031e38

def z597 : W := mkw 0x0082c0007dad8002 0x00082c0007dad800 0x91c7c0007fffc000 0xb91c7c0007fffc00

def z598 : W := mkw 0x0200110002000840 0x0020011000200084 0x4000398000003c7d 0x04000398000003c7

def z599 : W := mkw 0x3f517782ff641b74 0x53f517782ff641b7 0x7fc1ff83ffc03fff 0xf7fc1ff83ffc03ff

def z600 : W := mkw 0x743d6c74743f7680 0x8743d6c74743f768 0xfe3ffe7c7e3fff8e 0xffe3ffe7c7e3fff8

def z601 : W := mkw 0x3000000060000000 0x0300000006000000 0x3000000060000000 0xe300000006000000

def z602 : W := mkw 0x3b40378069000000 0x13b4037806900000 0x7fc03f807fc00000 0xf7fc03f807fc0000

def z603 : W := mkw 0xffffbfdb600b1601 0x9ffffbfdb600b160 0xffffffffc00e1c04 0xdffffffffc00e1c0

def z604 : W := mkw 0x02483fe282523f74 0x502483fe282523f7 0x40003fe380003fff 0x040003fe380003ff

def z605 : W := mkw 0x0008086000122400 0x0000808600012240 0x4000386000003c0c 0x04000386000003c0

def z606 : W := mkw 0x702c2c7000122400 0x0702c2c700012240 0xf03e3e7c403e3c0c 0xef03e3e7c403e3c0

def z607 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0xd006067c31f1e3fb 0xad006067c31f1e3f

def z608 : W := mkw 0x3bc2f7807be09b64 0x13bc2f7807be09b6 0xffc7ff807ff1ffff 0xfffc7ff807ff1fff

def z609 : W := mkw 0xfdbfec507dad8002 0x0fdbfec507dad800 0xfffffe7c7fffc000 0xffffffe7c7fffc00

def z610 : W := mkw 0x76fffffff6fffff0 0xe76fffffff6fffff 0xffffffffffffffff 0xffffffffffffffff

def z611 : W := mkw 0x3b0035006b001a44 0x13b0035006b001a4 0x6e0039805e003c7d 0xf6e0039805e003c7

def z612 : W := mkw 0x89c2828900000001 0x189c282890000000 0x01c0000000000000 0x001c000000000000

def z613 : W := mkw 0x84b7c0007dad8002 0x084b7c0007dad800 0x803fc0007fffc000 0x2803fc0007fffc00

def z614 : W := mkw 0xbdf7c289fded8132 0x2bdf7c289fded813 0xbfffc183ffffc071 0xfbfffc183ffffc07

def z615 : W := mkw 0x8f93d1029fa48852 0x48f93d1029fa4885 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z616 : W := mkw 0x702c0874601b6480 0x8702c0874601b648 0xb03e007c603fc000 0xeb03e007c603fc00

def z617 : W := mkw 0x0000002080102010 0x0000000208010201 0x400001e380002079 0x0400001e38000207

def z618 : W := mkw 0x4000241400005280 0x8400024140000528 0x0000061c00000382 0x00000061c0000038

def z619 : W := mkw 0xf9eeaefd601b7681 0x9f9eeaefd601b768 0xf1fe3e7c603fff8e 0xef1fe3e7c603fff8

def z620 : W := mkw 0x3940268069401324 0x1394026806940132 0x71c03e0061c03f8e 0xe71c03e0061c03f8

def z621 : W := mkw 0x0200110282000850 0x4020011028200085 0x0000018380000071 0x0000001838000007

def z622 : W := mkw 0x7b483fdb00000001 0x17b483fdb0000000 0x7fc03fff80000000 0xd7fc03fff8000000

def z623 : W := mkw 0x0619596294362410 0x4061959629436241 0xee39f9e3803e0000 0xdee39f9e3803e000

def z624 : W := mkw 0x004002ad805061b0 0x2004002ad805061b 0xd00607ffa031e3fb 0xad00607ffa031e3f

def z625 : W := mkw 0x3900240069001204 0x1390024006900120 0x0000000000000000 0x0000000000000000

def z626 : W := mkw 0x70e6a69d60c9d3a0 0xa70e6a69d60c9d3a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z627 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0x903e067c203fc382 0x0903e067c203fc38

def z628 : W := mkw 0x30e6c2adf0f9e1b0 0x230e6c2adf0f9e1b 0xf1ffc7fff1ffe3fb 0xff1ffc7fff1ffe3f

def z629 : W := mkw 0x7beefffdfbfbfff4 0xb7beefffdfbfbfff 0xffffffffffffffff 0xffffffffffffffff

def z630 : W := mkw 0x0208196282122c50 0x40208196282122c5 0x6e0039e3de003c7d 0xf6e0039e3de003c7

def z631 : W := mkw 0x702c2c746b5b7fe4 0x8702c2c746b5b7fe 0xf03e3e7c7fffffff 0xef03e3e7c7ffffff

def z632 : W := mkw 0x40caeefd90f2f7b0 0xa40caeefd90f2f7b 0xd1c7ffffb1f1ffff 0xbd1c7ffffb1f1fff

def z633 : W := mkw 0x0b4013806b401b64 0x10b4013806b401b6 0x0fc001807fc03fff 0x30fc001807fc03ff

def z634 : W := mkw 0x3f193d426f061e44 0x53f193d426f061e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z635 : W := mkw 0x04dbcaef94f6e5b0 0x604dbcaef94f6e5b 0xd1ffc7ffb1ffe3fb 0xbd1ffc7ffb1ffe3f

def z636 : W := mkw 0x004042ad90f0e1b0 0x2004042ad90f0e1b 0x400007ffb1f1e3fb 0x2400007ffb1f1e3f

def z637 : W := mkw 0x3024000000000000 0x0302400000000000 0xb03e000000000000 0xcb03e00000000000

def z638 : W := mkw 0x0024000000090000 0x0002400000009000 0x803e0000003fc000 0x0803e0000003fc00

def z639 : W := mkw 0x402c0874601b7680 0x8402c0874601b768 0x803e007c603fff8e 0x2803e007c603fff8

def z640 : W := mkw 0x7024241000000000 0x0702424100000000 0x1006061c00000000 0x01006061c0000000

def z641 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0x20383800603fff8e 0x620383800603fff8

def z642 : W := mkw 0x000000246b5b7fe4 0x8000000246b5b7fe 0x000000007fffffff 0x2000000007ffffff

def z643 : W := mkw 0x0208196282122c50 0x40208196282122c5 0xe03839e3c03e3c7d 0xee03839e3c03e3c7

def z644 : W := mkw 0x7b6c3fd06b4b1f64 0x97b6c3fd06b4b1f6 0x7ff83f807fce3fff 0xf7ff83f807fce3ff

def z645 : W := mkw 0x3940268069401324 0x1394026806940132 0x3fc006007fc00382 0xf3fc006007fc0038

def z646 : W := mkw 0xf9e6a69d60095281 0x9f9e6a69d6009528 0x11c6061c2001c382 0x011c6061c2001c38

def z647 : W := mkw 0x0411000000000000 0x0041100000000000 0xae39c00000000000 0xdae39c0000000000

def z648 : W := mkw 0x0000002000122400 0x0000000200012240 0x00000000403e3c0c 0x200000000403e3c0

def z649 : W := mkw 0x004042ad907061b0 0x2004042ad907061b 0xc001c7ff903023fb 0xbc001c7ff903023f

def z650 : W := mkw 0x00c2c2a990302010 0x000c2c2a99030201 0xd1c7c7ff90302079 0xbd1c7c7ff9030207

def z651 : W := mkw 0x0040028d004041a0 0x20040028d004041a 0x0000061c00000382 0x00000061c0000038

def z652 : W := mkw 0x0000002400127680 0x8000000240012768 0x0000000000003f8e 0x00000000000003f8

def z653 : W := mkw 0x3d1140007d240000 0x03d1140007d24000 0xbff9c0007ffe0000 0xfbff9c0007ffe000

def z654 : W := mkw 0x0b0011000b000844 0x10b0011000b00084 0x0e0000000e000000 0x00e0000000e00000

def z655 : W := mkw 0x3b4077a0ff763f74 0x53b4077a0ff763f7 0x7fc03f807ffe3fff 0xf7fc03f807ffe3ff

def z656 : W := mkw 0x3000240060001200 0x0300024006000120 0x2000380040001c04 0x42000380040001c0

def z657 : W := mkw 0xb9e6828d69c9c1a2 0x2b9e6828d69c9c1a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z658 : W := mkw 0xbfb7f5007fad9a46 0x1bfb7f5007fad9a4 0xbffff8007fffdc04 0xfbffff8007fffdc0

def z659 : W := mkw 0xf9e6a69d00c0c1a1 0x3f9e6a69d00c0c1a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z660 : W := mkw 0x004042a090702130 0x0004042a09070213 0xd1c1c7e3b1f023fb 0xbd1c1c7e3b1f023f

def z661 : W := mkw 0x0b40138000000000 0x10b4013800000000 0x0fc0018000000000 0x10fc001800000000

def z662 : W := mkw 0x702c2c50600b1600 0x8702c2c50600b160 0x70383e00600e3f8e 0xe70383e00600e3f8

def z663 : W := mkw 0xfd3d2c746d1f7682 0x8fd3d2c746d1f768 0xfe3e3e7c6e3fff8e 0xefe3e3e7c6e3fff8

def z664 : W := mkw 0x0619594216260c40 0x40619594216260c4 0xae39f8005e3e1c04 0xfae39f8005e3e1c0

def z665 : W := mkw 0x3b0011006b000840 0x03b0011006b00084 0x7fc039807fc03c7d 0xf7fc039807fc03c7

def z666 : W := mkw 0x30082c6060123600 0x030082c606012360 0xf0383e60603e3f8e 0xef0383e60603e3f8

def z667 : W := mkw 0x0000000002401b64 0x00000000002401b6 0x0000000000003fff 0x00000000000003ff

def z668 : W := mkw 0x000040247dbff682 0x8000040247dbff68 0x000000007fffff8e 0x2000000007fffff8

def z669 : W := mkw 0xbdb7c02dfdbde092 0x2bdb7c02dfdbde09 0xbfffc07fffffc000 0xfbfffc07fffffc00

def z670 : W := mkw 0xfdf7a69900000001 0x1fdf7a6990000000 0xbfffc61c00000000 0xdbfffc61c0000000

def z671 : W := mkw 0x0900000009000000 0x0090000000900000 0x0fc000001fc00000 0x10fc000001fc0000

def z672 : W := mkw 0xbff7d3807fed8966 0x1bff7d3807fed896 0xbfffc1807fffc071 0xfbfffc1807fffc07

def z673 : W := mkw 0x3b4037a46b507be4 0x13b4037a46b507be 0xffc63ffc7ff1ffff 0xfffc63ffc7ff1fff

def z674 : W := mkw 0xff3d7d7296362c51 0x5ff3d7d7296362c5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z675 : W := mkw 0x0082c02d90b0e090 0x20082c02d90b0e09 0x91c7c07fb1f1c000 0xb91c7c07fb1f1c00

def z676 : W := mkw 0x00c2c2ad90b0e090 0x200c2c2ad90b0e09 0xd1c7c7ff8031c000 0x9d1c7c7ff8031c00

def z677 : W := mkw 0xc4bfc87414bfe482 0x8c4bfc87414bfe48 0x803fc07c003fc000 0x0803fc07c003fc00

def z678 : W := mkw 0x3900000069000000 0x0390000006900000 0x11c0000021c00000 0x011c0000021c0000

def z679 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0380000403e0000 0xea0380000403e000

def z680 : W := mkw 0x0619194200000000 0x0061919420000000 0x2e38380000000000 0x42e3838000000000

def z681 : W := mkw 0x3f197d62ff363e54 0x53f197d62ff363e5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z682 : W := mkw 0x0208596296362c50 0x40208596296362c5 0x400039e3de3e3c7d 0x2400039e3de3e3c7

def z683 : W := mkw 0xfffffffb90302011 0x1fffffffb9030201 0xffffffff90302079 0xfffffffff9030207

def z684 : W := mkw 0x702c2c70601b3600 0x8702c2c70601b360 0xe0383860403e3c0c 0xee0383860403e3c0

def z685 : W := mkw 0x06d3d3af96f4e9f0 0x606d3d3af96f4e9f 0xdfc7c7ffbff1e3fb 0xbdfc7c7ffbff1e3f

def z686 : W := mkw 0x0000000000000000 0x0000000000000000 0x6000380040003c0c 0xe6000380040003c0

def z687 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0x3ffe3e1c00000000 0x43ffe3e1c0000000

def z688 : W := mkw 0x7f7d7ff6ff7f7ff4 0xd7f7d7ff6ff7f7ff 0xffffffffffffffff 0xffffffffffffffff

def z689 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x81c7c1ff91f1c071 0x181c7c1ff91f1c07

def z690 : W := mkw 0x3b4037a46b5b7fe4 0x93b4037a46b5b7fe 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z691 : W := mkw 0xbf3d19426f0f0c42 0x4bf3d19426f0f0c4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z692 : W := mkw 0x000040007fed9b66 0x0000040007fed9b6 0x000000007fffffff 0x2000000007ffffff

def z693 : W := mkw 0x06195962ff763f74 0x406195962ff763f7 0xee39f9e3fffe3fff 0xfee39f9e3fffe3ff

def z694 : W := mkw 0x00c2c28d90e0c1b0 0x200c2c28d90e0c1b 0x11c7c79fb1c1c3f3 0x111c7c79fb1c1c3f

def z695 : W := mkw 0x463d5976963f6cd0 0xc463d5976963f6cd 0xee3ff9ffde3ffc7d 0xfee3ff9ffde3ffc7

def z696 : W := mkw 0x84350000040d0002 0x084350000040d000 0x00380000000e0000 0x000380000000e000

def z697 : W := mkw 0x8f11110200000001 0x18f1111020000000 0x0e00000000000000 0x00e0000000000000

def z698 : W := mkw 0x02cadbef92f2edf0 0x602cadbef92f2edf 0xd1c7ffffb1f1ffff 0xbd1c7ffffb1f1fff

def z699 : W := mkw 0x7024243460197280 0x8702424346019728 0xd006067c2031e38a 0xad006067c2031e38

def z700 : W := mkw 0x70aeec7df0bbf690 0xa70aeec7df0bbf69 0xf03ffe7fe03fff8e 0xef03ffe7fe03fff8

def z701 : W := mkw 0x0208194202020c40 0x40208194202020c4 0x0000380000001c04 0x00000380000001c0

def z702 : W := mkw 0xbdf7c2807ded8122 0x0bdf7c2807ded812 0xffffc7807fffe3fb 0xfffffc7807fffe3f

def z703 : W := mkw 0x3000242460107280 0x0300024246010728 0xf0063e7c6031ff8e 0xef0063e7c6031ff8

def z704 : W := mkw 0x0082c00010a08000 0x00082c00010a0800 0x8007c0000031c000 0x08007c0000031c00

def z705 : W := mkw 0x390000006b401b64 0x0390000006b401b6 0x3fc000007fc03fff 0xf3fc000007fc03ff

def z706 : W := mkw 0xc4bfc87b94362411 0x4c4bfc87b9436241 0x803fc07f803e0000 0x0803fc07f803e000

def z707 : W := mkw 0xcd9bec741db6f682 0x8cd9bec741db6f68 0x4fc1fe7c1fc03f8e 0x14fc1fe7c1fc03f8

def z708 : W := mkw 0x3b4037896b401b64 0x13b4037896b401b6 0x7fc03fffffc03fff 0xf7fc03fffffc03ff

def z709 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xfe3e3e7c7e3fff8e 0xffe3e3e7c7e3fff8

def z710 : W := mkw 0xff3d3d526f0d1a47 0x1ff3d3d526f0d1a4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z711 : W := mkw 0x44bfc87f94bfe490 0xe44bfc87f94bfe49 0x803fc07f803fc000 0x0803fc07f803fc00

def z712 : W := mkw 0x42487fdb7dad8003 0x142487fdb7dad800 0x40003fffffffc000 0x240003fffffffc00

def z713 : W := mkw 0x70aeac5900000000 0x070aeac590000000 0xf03ffe7f80000000 0xcf03ffe7f8000000

def z714 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x3ffe00007fffc000 0x63ffe00007fffc00

def z715 : W := mkw 0xffffbfdb00401325 0x1ffffbfdb0040132 0xffffffff80000382 0xdffffffff8000038

def z716 : W := mkw 0xffffbfdb6d8d8003 0x1ffffbfdb6d8d800 0xffffffffefcfc000 0xdffffffffefcfc00

def z717 : W := mkw 0x0fd3d38b9fe48974 0x70fd3d38b9fe4897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z718 : W := mkw 0xff3d3d5200000001 0x1ff3d3d520000000 0xfe3fffff80000000 0xdfe3fffff8000000

def z719 : W := mkw 0xffffbfdb00001201 0x1ffffbfdb0000120 0xffffffff80003f8e 0xdffffffff80003f8

def z720 : W := mkw 0x8fd393af601b7681 0x98fd393af601b768 0x0fc1c183e03fff8e 0x30fc1c183e03fff8

def z721 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xfe39ffe3fe3e3fff 0xffe39ffe3fe3e3ff

def z722 : W := mkw 0xffbfbd5b00000001 0x1ffbfbd5b0000000 0xfe3ffe7f80000000 0xcfe3ffe7f8000000

def z723 : W := mkw 0x42cabfdb00000001 0x142cabfdb0000000 0xc007ffff80000000 0x0c007ffff8000000

def z724 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0xffc63f807ff1ffff 0xfffc63f807ff1fff

def z725 : W := mkw 0x3d596ee2fd763734 0x53d596ee2fd76373 0x91f9c663a1fe0382 0x091f9c663a1fe038

def z726 : W := mkw 0x39a6c00079a98000 0x039a6c00079a9800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z727 : W := mkw 0xbd7502aded5d61b2 0x2bd7502aded5d61b 0x6e3807ffce0e23fb 0x46e3807ffce0e23f

def z728 : W := mkw 0x39004024f9f0e1b0 0x239004024f9f0e1b 0x3fc000007ff1e3fb 0xf3fc000007ff1e3f

def z729 : W := mkw 0x0619594296260c50 0x40619594296260c5 0x6e39f983de0e3c7d 0xf6e39f983de0e3c7

def z730 : W := mkw 0x0619196286162c50 0x40619196286162c5 0xee39f9e3ce0e3c7d 0xdee39f9e3ce0e3c7

def z731 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x0000000011f1c071 0x00000000011f1c07

def z732 : W := mkw 0xffffbfdb00090001 0x1ffffbfdb0009000 0xffffffff803fc000 0xdffffffff803fc00

def z733 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xfe3fffffde3e3c7d 0xffe3fffffde3e3c7

def z734 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0xffc63ffc7fc03fff 0xfffc63ffc7fc03ff

def z735 : W := mkw 0xb9e6828900000000 0x0b9e682890000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z736 : W := mkw 0x0619596296362c50 0x40619596296362c5 0x2e39f983de3e3c7d 0x72e39f983de3e3c7

def z737 : W := mkw 0xffffbfdb69898003 0x1ffffbfdb6989800 0xffffffffe1ffc000 0xfffffffffe1ffc00

def z738 : W := mkw 0x02ca9bcb00000000 0x002ca9bcb0000000 0xd1c7ffff80000000 0x9d1c7ffff8000000

def z739 : W := mkw 0xffffbfdb000b0401 0x9ffffbfdb000b040 0xffffffff800e0000 0xdffffffff800e000

def z740 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xffffc67c7fffc000 0xfffffc67c7fffc00

def z741 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xbfffc0006fffc000 0x4bfffc0006fffc00

def z742 : W := mkw 0xffbfbd5b00000001 0x1ffbfbd5b0000000 0xbffff87f80000000 0xdbffff87f8000000

def z743 : W := mkw 0xc4bf885b040d0003 0x0c4bf885b040d000 0x803fc07f800e0000 0x0803fc07f800e000

def z744 : W := mkw 0xffffbfdb69401325 0x1ffffbfdb6940132 0xffffffffffc00382 0xfffffffffffc0038

def z745 : W := mkw 0x463d195200000000 0x0463d19520000000 0xee3ff9ff80000000 0xdee3ff9ff8000000

def z746 : W := mkw 0x76ffbfdb00000000 0x076ffbfdb0000000 0xffffffff80000000 0xdffffffff8000000

def z747 : W := mkw 0xffffbfdb69001201 0x1ffffbfdb6900120 0xffffffffffc03f8e 0xfffffffffffc03f8

def z748 : W := mkw 0xfdffaedb00000001 0x1fdffaedb0000000 0xd1ffc7ff80000000 0x9d1ffc7ff8000000

def z749 : W := mkw 0xf4bf885b60090001 0x0f4bf885b6009000 0xb03fc07fe03fc000 0xeb03fc07fe03fc00

def z750 : W := mkw 0x0000402496367ed0 0xc0000402496367ed 0x000000005e3e3fff 0x2000000005e3e3ff

def z751 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffc03e0000 0xfffffffffc03e000

def z752 : W := mkw 0xffffbfdb69090001 0x1ffffbfdb6909000 0xffffffffffffc000 0xfffffffffffffc00

def z753 : W := mkw 0x70eeeed9f0eb9730 0xa70eeeed9f0eb973 0x21f9f983d1ce1c75 0x521f9f983d1ce1c7

def z754 : W := mkw 0x394042a4fdfde1b2 0x2394042a4fdfde1b 0x7fc007807fffe3fb 0xf7fc007807fffe3f

def z755 : W := mkw 0x0000402490b0e090 0x20000402490b0e09 0x000000001031e079 0x2000000001031e07

def z756 : W := mkw 0x4b6c1bf40b5b6de4 0x94b6c1bf40b5b6de 0x8ffe01fc1fffc071 0x18ffe01fc1fffc07

def z757 : W := mkw 0x8fd3d38b1fe48967 0x18fd3d38b1fe4896 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z758 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xfe3ff9e3fe3ffc7d 0xffe3ff9e3fe3ffc7

def z759 : W := mkw 0x00004024fff6fff4 0x600004024fff6fff 0x000000007fffffff 0x2000000007ffffff

def z760 : W := mkw 0x02c2938b00000001 0x102c2938b0000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z761 : W := mkw 0xffffbfdb06060c41 0x5ffffbfdb06060c4 0xffffffffde0e3c7d 0xfffffffffde0e3c7

def z762 : W := mkw 0xcfff9bdb00000001 0x1cfff9bdb0000000 0xeffff9ff80000000 0xdeffff9ff8000000

def z763 : W := mkw 0x402c2c74001b7680 0x8402c2c74001b768 0xe03e3e7c403fff8e 0xee03e3e7c403fff8

def z764 : W := mkw 0xffffbfdb02400961 0x1ffffbfdb0240096 0xffffffffffc03fff 0xfffffffffffc03ff

def z765 : W := mkw 0x3b82f52dfbb0fad4 0x33b82f52dfbb0fad 0xae07f87fce31dc04 0x4ae07f87fce31dc0

def z766 : W := mkw 0x0619594296260c50 0x40619594296260c5 0xee39f9e3de0e1c75 0xdee39f9e3de0e1c7

def z767 : W := mkw 0x46593fdb00000001 0x146593fdb0000000 0xc039ffff80000000 0x0c039ffff8000000

def z768 : W := mkw 0xbbae9962eb9bac52 0x4bbae9962eb9bac5 0x51c639e3a1c1fc7d 0x051c639e3a1c1fc7

def z769 : W := mkw 0xffffbfdb60091201 0x1ffffbfdb6009120 0xffffffffe03fff8e 0xfffffffffe03fff8

def z770 : W := mkw 0x3d1140007dad8002 0x03d1140007dad800 0xbff9c0007fffc000 0xfbff9c0007fffc00

def z771 : W := mkw 0xbdf7828969400120 0x0bdf782896940012 0xffffc7ffffc023fb 0xfffffc7ffffc023f

def z772 : W := mkw 0x3b6437806b401b64 0x13b6437806b401b6 0xfffe3f807fc03fff 0xffffe3f807fc03ff

def z773 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xfffff8007ffffc0c 0xffffff8007ffffc0

def z774 : W := mkw 0xffffbfdb600b1601 0x9ffffbfdb600b160 0xffffffffe00e3f8e 0xfffffffffe00e3f8

def z775 : W := mkw 0x00c2c2ad94f6e5b0 0x600c2c2ad94f6e5b 0xd1c7c7ffb1ffe3fb 0xbd1c7c7ffb1ffe3f

def z776 : W := mkw 0xffffbfdb6bc99b67 0x1ffffbfdb6bc99b6 0xffffffffffc1ffff 0xfffffffffffc1fff

def z777 : W := mkw 0x702c2c74001b7680 0x8702c2c74001b768 0xf03e3e7c003fff8e 0xcf03e3e7c003fff8

def z778 : W := mkw 0x0000402494b6e490 0x60000402494b6e49 0x00000000003fc000 0x000000000003fc00

def z779 : W := mkw 0x0082800900000000 0x0008280090000000 0xd007c67f80000000 0x8d007c67f8000000

def z780 : W := mkw 0x392440007dad8002 0x0392440007dad800 0xbffe00007fffc000 0xfbffe00007fffc00

def z781 : W := mkw 0x3b4037800b401b64 0x13b4037800b401b6 0x7fc03f801fc03fff 0xd7fc03f801fc03ff

def z782 : W := mkw 0x8d93c0001da48002 0x08d93c0001da4800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z783 : W := mkw 0x743d2c5200000000 0x0743d2c520000000 0xf03ffe7f80000000 0xcf03ffe7f8000000

def z784 : W := mkw 0x72eebfdb00000001 0x172eebfdb0000000 0xf1ffffff80000000 0xdf1ffffff8000000

def z785 : W := mkw 0x0000402494f4e1b0 0x20000402494f4e1b 0x000000007fffe3fb 0x2000000007fffe3f

def z786 : W := mkw 0x049b884b00000000 0x0049b884b0000000 0x803fc07f80000000 0x0803fc07f8000000

def z787 : W := mkw 0xffffbfdb02401b65 0x1ffffbfdb02401b6 0xffffffffde003fff 0xfffffffffde003ff

def z788 : W := mkw 0x40ca8adb00000001 0x040ca8adb0000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z789 : W := mkw 0xbdb7c0097dad8002 0x0bdb7c0097dad800 0xbfffc07fffffc000 0xfbfffc07fffffc00

def z790 : W := mkw 0x70eeaed9600b1600 0x870eeaed9600b160 0xf1ffffffc00e1c04 0xdf1ffffffc00e1c0

def z791 : W := mkw 0xc4bf885b6b401b65 0x0c4bf885b6b401b6 0x803fc07fffc03fff 0x2803fc07fffc03ff

def z792 : W := mkw 0xffffbfdb69000001 0x1ffffbfdb6900000 0xffffffffa1c00000 0xdffffffffa1c0000

def z793 : W := mkw 0xfbe6b79900000001 0x1fbe6b7990000000 0xffc7ffff80000000 0xdffc7ffff8000000

def z794 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0xd03fc67f80000000 0x8d03fc67f8000000

def z795 : W := mkw 0xbd354024fdfde1b2 0x2bd354024fdfde1b 0x2e3800007fffe3fb 0x62e3800007fffe3f

def z796 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x0000000021f1c382 0x00000000021f1c38

def z797 : W := mkw 0xbdb7c0007dad9202 0x0bdb7c0007dad920 0xbfffc0007fffff8e 0xfbfffc0007fffff8

def z798 : W := mkw 0x86f7f78016ed9b66 0x186f7f78016ed9b6 0xc03fff80003fffff 0x0c03fff80003ffff

def z799 : W := mkw 0xc6bf995b06060c41 0x4c6bf995b06060c4 0xae3ff87fce0e1c04 0x4ae3ff87fce0e1c0

def z800 : W := mkw 0xc4bfc87694bfe492 0xcc4bfc87694bfe49 0x803fc07f803fc000 0x0803fc07f803fc00

def z801 : W := mkw 0xffffbfdb6f0f0c43 0x5ffffbfdb6f0f0c4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z802 : W := mkw 0xcfff9bdb0b400965 0x1cfff9bdb0b40096 0x8fffc1ff9fc00071 0x18fffc1ff9fc0007

def z803 : W := mkw 0xffffbfdb69001205 0x1ffffbfdb6900120 0xffffffff80000000 0xdffffffff8000000

def z804 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xfff9f9e3fffe3c7d 0xffff9f9e3fffe3c7

def z805 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0x6ff9ffff80000000 0x56ff9ffff8000000

def z806 : W := mkw 0x792c2c74691b7680 0x8792c2c74691b768 0xf1fe3e7c61ffff8e 0xef1fe3e7c61ffff8

def z807 : W := mkw 0x390024006b401b64 0x0390024006b401b6 0x7fc03e007fc03fff 0xf7fc03e007fc03ff

def z808 : W := mkw 0x0619596696f6edf0 0x60619596696f6edf 0x2e3838007fffffff 0x62e3838007ffffff

def z809 : W := mkw 0x06db9bcb02400960 0x006db9bcb0240096 0xffffffffffc03fff 0xfffffffffffc03ff

def z810 : W := mkw 0xf4bfac5b600b1601 0x8f4bfac5b600b160 0xa03ff87fc00e1c04 0x4a03ff87fc00e1c0

def z811 : W := mkw 0x00004024907061b0 0x200004024907061b 0x00000000103023fb 0x200000000103023f

def z812 : W := mkw 0xbd3540007dad8002 0x0bd3540007dad800 0x3ff800007fffc000 0xf3ff800007fffc00

def z813 : W := mkw 0x00004024f6fffff0 0xe00004024f6fffff 0x000000007fffffff 0x2000000007ffffff

def z814 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0x91ffc07f80000000 0x991ffc07f8000000

def z815 : W := mkw 0x0b4053a49bf0e9f4 0x30b4053a49bf0e9f 0x0fc001803ff1e3fb 0x30fc001803ff1e3f

def z816 : W := mkw 0x40c2a69900000001 0x140c2a6990000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z817 : W := mkw 0x702c2c74e01b7690 0x8702c2c74e01b769 0xf03e3fffe03fffff 0xef03e3fffe03ffff

def z818 : W := mkw 0x0b4037800b401b64 0x10b4037800b401b6 0x6fc03f805fc03fff 0xf6fc03f805fc03ff

def z819 : W := mkw 0xf4bf885b00000001 0x0f4bf885b0000000 0xb03fc07f80000000 0xcb03fc07f8000000

def z820 : W := mkw 0x702c2c54600b5680 0x8702c2c54600b568 0xb03e3e1c603fdf86 0xeb03e3e1c603fdf8

def z821 : W := mkw 0xffdbbfdb00000001 0x1ffdbbfdb0000000 0x7fc1ffff80000000 0xd7fc1ffff8000000

def z822 : W := mkw 0x8dd3828900000000 0x08dd382890000000 0xdfc7c7ff80000000 0x9dfc7c7ff8000000

def z823 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xbffffe7f80000000 0x4bffffe7f8000000

def z824 : W := mkw 0x702c2c5000000000 0x0702c2c500000000 0xf03fffff80000000 0xdf03fffff8000000

def z825 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xae39f9e3de3e1c75 0x5ae39f9e3de3e1c7

def z826 : W := mkw 0x702c2c5060091200 0x0702c2c506009120 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z827 : W := mkw 0x79e6a69d69c9d3a4 0xb79e6a69d69c9d3a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z828 : W := mkw 0x00c2828900c08120 0x200c2828900c0812 0xd1c7c7ff81c00000 0x9d1c7c7ff81c0000

def z829 : W := mkw 0x0b4013800b400964 0x10b4013800b40096 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z830 : W := mkw 0xb9a6c024f9f9e1b2 0x2b9a6c024f9f9e1b 0x11c6000031f1e3fb 0x211c6000031f1e3f

def z831 : W := mkw 0x00c2828900000000 0x000c282890000000 0xd1c7c7ffb1c00000 0xbd1c7c7ffb1c0000

def z832 : W := mkw 0x3b40378b6b401b65 0x13b40378b6b401b6 0x7fc03f83ffc03fff 0xf7fc03f83ffc03ff

def z833 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x2ff9c0007fffc000 0x72ff9c0007fffc00

def z834 : W := mkw 0x3d3540007d2d0000 0x03d3540007d2d000 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z835 : W := mkw 0x0082c02490f0e1b0 0x20082c02490f0e1b 0x11c6000031f1e3fb 0x211c6000031f1e3f

def z836 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xee3fffff80000000 0x4ee3fffff8000000

def z837 : W := mkw 0x0000402496b6ecd0 0x60000402496b6ecd 0x000000005e3ffc7d 0x2000000005e3ffc7

def z838 : W := mkw 0x0619196202122c40 0x00619196202122c4 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z839 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xf03fffffe03fff8e 0xff03fffffe03fff8

def z840 : W := mkw 0xffffbfdb02000841 0x1ffffbfdb0200084 0xffffffff80003c7d 0xdffffffff80003c7

def z841 : W := mkw 0xc6ff9bdb00000001 0x1c6ff9bdb0000000 0x803fc1ff80000000 0x0803fc1ff8000000

def z842 : W := mkw 0xc4bf885b00898003 0x0c4bf885b0089800 0x803fc07f8001c000 0x0803fc07f8001c00

def z843 : W := mkw 0x702c2c74691b7680 0x8702c2c74691b768 0xf03e3e7c7fffff8e 0xef03e3e7c7fffff8

def z844 : W := mkw 0xf9e6a69969c99327 0x1f9e6a69969c9932 0x11c6061c21c1c382 0x011c6061c21c1c38

def z845 : W := mkw 0x024053a496f6edf0 0x6024053a496f6edf 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z846 : W := mkw 0xbff7b7896b401b64 0x1bff7b7896b401b6 0xffffffffffc03fff 0xfffffffffffc03ff

def z847 : W := mkw 0xf9e6e6b996362c51 0x5f9e6e6b996362c5 0x11c6061c5e3e3c7d 0x211c6061c5e3e3c7

def z848 : W := mkw 0x0619596296362c50 0x40619596296362c5 0xee39f9e3ce3e3c7d 0x4ee39f9e3ce3e3c7

def z849 : W := mkw 0x0619596696366cd0 0x40619596696366cd 0xee39ffffde3e3fff 0xfee39ffffde3e3ff

def z850 : W := mkw 0x00c2828d00c0c1a0 0x200c2828d00c0c1a 0xd1c7c7ffb1c1e3fb 0xbd1c7c7ffb1c1e3f

def z851 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xaffff9ff80000000 0x5affff9ff8000000

def z852 : W := mkw 0x0000402492f0e9f0 0x20000402492f0e9f 0x000000007ff1ffff 0x2000000007ff1fff

def z853 : W := mkw 0xff3d7d7690f0e1b1 0x3ff3d7d7690f0e1b 0x2e38380031f1e3fb 0x62e38380031f1e3f

def z854 : W := mkw 0xff3d3d526b0b1e45 0x9ff3d3d526b0b1e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z855 : W := mkw 0x00004024f0f0f3b0 0x200004024f0f0f3b 0x0000000071f1ffff 0x20000000071f1fff

def z856 : W := mkw 0x06db9bcb06060c40 0x406db9bcb06060c4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z857 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x91c7c7ffb1f1c3f3 0x191c7c7ffb1f1c3f

def z858 : W := mkw 0x8fd3d3899fe48976 0x38fd3d3899fe4897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z859 : W := mkw 0x7b6437906b401b64 0x17b6437906b401b6 0x7fc63f9c7fc03fff 0xf7fc63f9c7fc03ff

def z860 : W := mkw 0xbdb7c00b7dad8003 0x0bdb7c00b7dad800 0xbfffc003ffffc000 0xfbfffc003ffffc00

def z861 : W := mkw 0x3264378062491b64 0x13264378062491b6 0xf03e3f80603fffff 0xef03e3f80603ffff

def z862 : W := mkw 0x0619596696b6ecd0 0x60619596696b6ecd 0xee39f9e3de3ffc7d 0xfee39f9e3de3ffc7

def z863 : W := mkw 0x8fd3938b0b400965 0x18fd3938b0b40096 0xdfc7c7ffbfc023fb 0xbdfc7c7ffbfc023f

def z864 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0x9fffc7ff80000000 0x19fffc7ff8000000

def z865 : W := mkw 0xc0e6829900000001 0x0c0e682990000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z866 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffff90002079 0xfffffffff9000207

def z867 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x3fc03e007fc03fff 0x63fc03e007fc03ff

def z868 : W := mkw 0x0200512492f0e9f0 0x20200512492f0e9f 0x6e0039807ff1ffff 0xf6e0039807ff1fff

def z869 : W := mkw 0xfdffaedb69401325 0x1fdffaedb6940132 0x91ffc67fa1c00382 0x091ffc67fa1c0038

def z870 : W := mkw 0xffffbfdb60001201 0x1ffffbfdb6000120 0xffffffffc0001c04 0xdffffffffc0001c0

def z871 : W := mkw 0xffffbfdb02401b65 0x1ffffbfdb02401b6 0xffffffffb1c03fff 0xfffffffffb1c03ff

def z872 : W := mkw 0x02c2938902000840 0x002c293890200084 0xffc7ffffde003c7d 0xfffc7ffffde003c7

def z873 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x01c0000031f1e3fb 0x201c0000031f1e3f

def z874 : W := mkw 0xc4ffaedb00000001 0x1c4ffaedb0000000 0x803fc67f80000000 0x0803fc67f8000000

def z875 : W := mkw 0x46593fdb02401b65 0x146593fdb02401b6 0xee39ffffde003fff 0xfee39ffffde003ff

def z876 : W := mkw 0xf9e6a69969401325 0x1f9e6a6996940132 0xd1c7c7ffb1c023fb 0xbd1c7c7ffb1c023f

def z877 : W := mkw 0xffffbfdb69000001 0x1ffffbfdb6900000 0xffffffffce000000 0xdffffffffce00000

def z878 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffefc01f86 0xdffffffffefc01f8

def z879 : W := mkw 0x0619596696366cd0 0x40619596696366cd 0xee39f9e3fe3fffff 0xfee39f9e3fe3ffff

def z880 : W := mkw 0x0000000000000000 0x0000000000000000 0xd007c7ff80000000 0x9d007c7ff8000000

def z881 : W := mkw 0xffbfbd5200000000 0x0ffbfbd520000000 0xffffffff80000000 0xdffffffff8000000

def z882 : W := mkw 0x00004024fffdfbf6 0x200004024fffdfbf 0x000000007fffffff 0x2000000007ffffff

def z883 : W := mkw 0x702c6c74f0fbf7b0 0xa702c6c74f0fbf7b 0x2038380071ffffff 0x62038380071fffff

def z884 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0xffc1ffe3ffc03fff 0xfffc1ffe3ffc03ff

def z885 : W := mkw 0x8fd3938b00000001 0x18fd3938b0000000 0x8fc7c1ff80000000 0x18fc7c1ff8000000

def z886 : W := mkw 0xfdb7c0197dad8003 0x0fdb7c0197dad800 0xbfffc01c7fffc000 0xfbfffc01c7fffc00

def z887 : W := mkw 0x0619596696366cd0 0x40619596696366cd 0xee3ff9ffde3ffc7d 0xfee3ff9ffde3ffc7

def z888 : W := mkw 0x0619594216240840 0x0061959421624084 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z889 : W := mkw 0x0240378002401b64 0x10240378002401b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z890 : W := mkw 0x30006424f0f0f3b0 0x230006424f0f0f3b 0x70003e0071f1ffff 0xe70003e0071f1fff

def z891 : W := mkw 0x024077a492f0fbf4 0x3024077a492f0fbf 0x40003f8031f1ffff 0x240003f8031f1fff

def z892 : W := mkw 0x3b4077a4fffdfbf6 0x33b4077a4fffdfbf 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z893 : W := mkw 0x00004024fbfbfff4 0xa00004024fbfbfff 0x000000007fffffff 0x2000000007ffffff

def z894 : W := mkw 0xffffbfdb0d040003 0x1ffffbfdb0d04000 0xffffffff8e000000 0xdffffffff8e00000

def z895 : W := mkw 0x0000402496766df0 0x60000402496766df 0x000000005e3e3fff 0x2000000005e3e3ff

def z896 : W := mkw 0x00004024f0f9f3b0 0xa00004024f0f9f3b 0x0000000031f1e3fb 0x20000000031f1e3f

def z897 : W := mkw 0xffffbfdb0b401b65 0x1ffffbfdb0b401b6 0xffffffff9fc03fff 0xdffffffff9fc03ff

def z898 : W := mkw 0x06db9bcf06c6cde0 0x606db9bcf06c6cde 0x3ffe3e1c6fcfdf86 0x43ffe3e1c6fcfdf8

def z899 : W := mkw 0xc4ff8adb00000001 0x0c4ff8adb0000000 0x91ffc67f80000000 0x091ffc67f8000000

def z900 : W := mkw 0x3b6437806b491b64 0x13b6437806b491b6 0x7fc63f807fc1ffff 0xf7fc63f807fc1fff

def z901 : W := mkw 0x00004024f0f9e1b0 0x200004024f0f9e1b 0x0000000071ffe3fb 0x20000000071ffe3f

def z902 : W := mkw 0x000040249df4e1b2 0x2000040249df4e1b 0x000000003ff1e3fb 0x2000000003ff1e3f

def z903 : W := mkw 0xffffbfdb6b491b65 0x1ffffbfdb6b491b6 0xffffffffffffffff 0xffffffffffffffff

def z904 : W := mkw 0xffffbfdb6f461f65 0x5ffffbfdb6f461f6 0xffffffffffce3fff 0xfffffffffffce3ff

def z905 : W := mkw 0xffffbfdb04040001 0x1ffffbfdb0404000 0xffffffffce0e0000 0xdffffffffce0e000

def z906 : W := mkw 0x42483ffd82527ff4 0xb42483ffd82527ff 0x40003fff80003fff 0x040003fff80003ff

def z907 : W := mkw 0xffffbfdb6b0b1e45 0x9ffffbfdb6b0b1e4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z908 : W := mkw 0xffffbfdb69090003 0x1ffffbfdb6909000 0xffffffff80000000 0xdffffffff8000000

def z909 : W := mkw 0xc6bf995b00000001 0x0c6bf995b0000000 0xae3ff87f80000000 0x4ae3ff87f8000000

def z910 : W := mkw 0xffffbfdb600b1601 0x9ffffbfdb600b160 0xffffffffe03fdc04 0xfffffffffe03fdc0

def z911 : W := mkw 0xffbfbd5b6b001a45 0x1ffbfbd5b6b001a4 0xae3ff87fce001c04 0x4ae3ff87fce001c0

def z912 : W := mkw 0xcfdbbfdb00000001 0x1cfdbbfdb0000000 0xeff9ffff80000000 0xdeff9ffff8000000

def z913 : W := mkw 0xfdb7e4107dad8002 0x0fdb7e4107dad800 0xbfffc61c7fffc000 0xfbfffc61c7fffc00

def z914 : W := mkw 0xf9e6a69d694953a5 0x9f9e6a69d694953a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z915 : W := mkw 0xfbeebfdb00000001 0x1fbeebfdb0000000 0xd1c7ffff80000000 0x9d1c7ffff8000000

def z916 : W := mkw 0xc4bfc87d94bfe492 0xac4bfc87d94bfe49 0x803fc07f803fc000 0x0803fc07f803fc00

def z917 : W := mkw 0xc4ff8adb00000001 0x0c4ff8adb0000000 0xc03fc7ff80000000 0x0c03fc7ff8000000

def z918 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0xfff83f807ffe3fff 0xffff83f807ffe3ff

def z919 : W := mkw 0x004042a490f0e1b0 0x2004042a490f0e1b 0x4000078031f1e3fb 0x24000078031f1e3f

def z920 : W := mkw 0x40082c7400127680 0x840082c740012768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z921 : W := mkw 0xffffbfdb60090001 0x1ffffbfdb6009000 0xffffffffc00e0000 0xdffffffffc00e000

def z922 : W := mkw 0x0040028900000000 0x0004002890000000 0xc001c7ff80000000 0x9c001c7ff8000000

def z923 : W := mkw 0x30e6828900000000 0x030e682890000000 0xf1ffc7ff80000000 0xdf1ffc7ff8000000

def z924 : W := mkw 0x42483fff82526df1 0x742483fff82526df 0x40003fff80003fff 0x040003fff80003ff

def z925 : W := mkw 0xffbfbd5b00000001 0x1ffbfbd5b0000000 0xee3ff9ff80000000 0xdee3ff9ff8000000

def z926 : W := mkw 0xffffbfdb00808001 0x1ffffbfdb0080800 0xffffffffa1c1c000 0xdffffffffa1c1c00

def z927 : W := mkw 0xfdbf885b6d0d0003 0x0fdbf885b6d0d000 0xae3fc07fce0e0000 0x4ae3fc07fce0e000

def z928 : W := mkw 0x0000402490306090 0x0000040249030609 0x000000003031e3fb 0x2000000003031e3f

def z929 : W := mkw 0x0082c02490b0e090 0x00082c02490b0e09 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z930 : W := mkw 0xc4ff8adb00000001 0x0c4ff8adb0000000 0x81ffc1ff80000000 0x181ffc1ff8000000

def z931 : W := mkw 0x0619194200000000 0x0061919420000000 0xfe3fffff80000000 0xdfe3fffff8000000

def z932 : W := mkw 0x00c2828900400120 0x000c282890040012 0xd1c7c7ff91c00071 0x9d1c7c7ff91c0007

def z933 : W := mkw 0xffffbfdb040d0003 0x1ffffbfdb040d000 0xffffffff800e0000 0xdffffffff800e000

def z934 : W := mkw 0xffffbfdb6d0d0003 0x1ffffbfdb6d0d000 0xffffffffee3fc000 0xfffffffffee3fc00

def z935 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffc0003c0c 0xfffffffffc0003c0

def z936 : W := mkw 0x84d3828b00000001 0x084d3828b0000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z937 : W := mkw 0xb9e6a68d69c9d3a6 0x3b9e6a68d69c9d3a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z938 : W := mkw 0xff3d3d526f0f1e42 0xcff3d3d526f0f1e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z939 : W := mkw 0xffbf995b00000001 0x0ffbf995b0000000 0xfffff9ff80000000 0xdfffff9ff8000000

def z940 : W := mkw 0x00004024ffbffed2 0xc00004024ffbffed 0x000000007fffffff 0x2000000007ffffff

def z941 : W := mkw 0x00c2828900000000 0x000c282890000000 0x91c7c67f80000000 0x091c7c67f8000000

def z942 : W := mkw 0x04db8acb00000000 0x004db8acb0000000 0xd1ffc7ff80000000 0x9d1ffc7ff8000000

def z943 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0xe03ff87f80000000 0xce03ff87f8000000

def z944 : W := mkw 0xc6bf995b00000001 0x0c6bf995b0000000 0x8e3fc1ff80000000 0x18e3fc1ff8000000

def z945 : W := mkw 0x79082c7469127680 0x879082c746912768 0x7fc03e7c7fc03f8e 0xf7fc03e7c7fc03f8

def z946 : W := mkw 0xbdb7c00014a48000 0x0bdb7c00014a4800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z947 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x2fc039807fc03fff 0x72fc039807fc03ff

def z948 : W := mkw 0xfb6437906b401b65 0x1fb6437906b401b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z949 : W := mkw 0xffffbfdb6d0d0003 0x1ffffbfdb6d0d000 0xffffffffffce0000 0xfffffffffffce000

def z950 : W := mkw 0x00c2828900000000 0x000c282890000000 0xd1c7c7ff90002079 0xbd1c7c7ff9000207

def z951 : W := mkw 0xfdbf885b00000001 0x0fdbf885b0000000 0xae3fc07f80000000 0x4ae3fc07f8000000

def z952 : W := mkw 0x0b4013806b401b64 0x10b4013806b401b6 0x6fc039807fc03fff 0xf6fc039807fc03ff

def z953 : W := mkw 0x42483fff02527fe5 0x942483fff02527fe 0x40003fff80003fff 0x040003fff80003ff

def z954 : W := mkw 0xcdff8adb00000001 0x1cdff8adb0000000 0x81ffc07f80000000 0x081ffc07f8000000

def z955 : W := mkw 0xbfd3b78b6b401b65 0x1bfd3b78b6b401b6 0xffc7ffffffc03fff 0xfffc7ffffffc03ff

def z956 : W := mkw 0x0bc2938900000000 0x10bc293890000000 0xdfc7c7ff80000000 0x9dfc7c7ff8000000

def z957 : W := mkw 0x00c282ad005061a0 0x000c282ad005061a 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z958 : W := mkw 0x3d93c0007da48000 0x03d93c0007da4800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z959 : W := mkw 0x408a885b00000001 0x0408a885b0000000 0x8007c07f80000000 0x08007c07f8000000

def z960 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x4000018031f1e3fb 0xb4000018031f1e3f

def z961 : W := mkw 0xbdb7e4007dad9202 0x0bdb7e4007dad920 0xbfffc6007fffc382 0xfbfffc6007fffc38

def z962 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xb03e3e7c603fdf86 0x4b03e3e7c603fdf8

def z963 : W := mkw 0x069b994b00000000 0x0069b994b0000000 0xee3ff9ff80000000 0xdee3ff9ff8000000

def z964 : W := mkw 0xc4bf885b04060401 0x4c4bf885b0406040 0x803fc07f800e0000 0x0803fc07f800e000

def z965 : W := mkw 0x0000402492f0fbf4 0x20000402492f0fbf 0x0000000031f1ffff 0x20000000031f1fff

def z966 : W := mkw 0x42483fdb00000001 0x142483fdb0000000 0xc001ffff80000000 0x9c001ffff8000000

def z967 : W := mkw 0x4619597696366cd0 0xc4619597696366cd 0xee39f9ffde3e3c7d 0xfee39f9ffde3e3c7

def z968 : W := mkw 0x8fd3d38b96e48971 0x78fd3d38b96e4897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z969 : W := mkw 0xfdbfac5b00000001 0x0fdbfac5b0000000 0xfffffe7f80000000 0xdfffffe7f8000000

def z970 : W := mkw 0xcfbf995b00000001 0x1cfbf995b0000000 0x8e3fc07f80000000 0x08e3fc07f8000000

def z971 : W := mkw 0xffff9bdb00000001 0x1ffff9bdb0000000 0xbfffc1ff80000000 0xdbfffc1ff8000000

def z972 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xf1fe3e7c71ffff8e 0xff1fe3e7c71ffff8

def z973 : W := mkw 0x0619194206060c40 0x40619194206060c4 0xee39f9e3de0e3c7d 0xfee39f9e3de0e3c7

def z974 : W := mkw 0x0000402490b0e090 0x20000402490b0e09 0x000000002031e38a 0x2000000002031e38

def z975 : W := mkw 0x00004024ff7f7ff4 0xc00004024ff7f7ff 0x000000007fffffff 0x2000000007ffffff

def z976 : W := mkw 0xcfdbbfdb0b401b65 0x1cfdbbfdb0b401b6 0x4fc1ffff9fc03fff 0x14fc1ffff9fc03ff

def z977 : W := mkw 0xbdb7c000fdad8012 0x0bdb7c000fdad801 0xbfffc183ffffc071 0xfbfffc183ffffc07

def z978 : W := mkw 0x00080864601b7680 0x800080864601b768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z979 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xffc7c7fffff1e3fb 0xfffc7c7fffff1e3f

def z980 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0xc03fc1ff80000000 0x9c03fc1ff8000000

def z981 : W := mkw 0xffffbfdb660f1e41 0xdffffbfdb660f1e4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z982 : W := mkw 0xfdffaed900000000 0x0fdffaed90000000 0xffffffff80000000 0xdffffffff8000000

def z983 : W := mkw 0x00c2828900400120 0x000c282890040012 0xd1c7c7ffa1c00382 0x9d1c7c7ffa1c0038

def z984 : W := mkw 0x3b4013806b400960 0x03b4013806b40096 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z985 : W := mkw 0xbb6437806b491b66 0x1bb6437806b491b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z986 : W := mkw 0xffffbfdb02020c41 0x5ffffbfdb02020c4 0xffffffff80001c04 0xdffffffff80001c0

def z987 : W := mkw 0x40ee8ad900000000 0x040ee8ad90000000 0xd1ffc7ff80000000 0x9d1ffc7ff8000000

def z988 : W := mkw 0x40caaed900000000 0x040caaed90000000 0xd1c7ffff80000000 0x9d1c7ffff8000000

def z989 : W := mkw 0x304066a4f0fbf7b0 0xa304066a4f0fbf7b 0x71c03f8071ffffff 0xf71c03f8071fffff

def z990 : W := mkw 0x3b0035006b401b64 0x13b0035006b401b6 0x3fc038007fc03fff 0xf3fc038007fc03ff

def z991 : W := mkw 0x06d3938b00000000 0x006d3938b0000000 0xdfc7c7ff80000000 0x9dfc7c7ff8000000

def z992 : W := mkw 0x0082800900000000 0x0008280090000000 0x91c7c07f80000000 0x991c7c07f8000000

def z993 : W := mkw 0xffffbfdb02400965 0x1ffffbfdb0240096 0xffffffff80000071 0xdffffffff8000007

def z994 : W := mkw 0x46193d5200000000 0x046193d520000000 0xee39ffff80000000 0xdee39ffff8000000

def z995 : W := mkw 0x0493c0007dad8002 0x00493c0007dad800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z996 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffa000238a 0xfffffffffa000238

def z997 : W := mkw 0x0000402496366cd0 0x40000402496366cd 0x000000007e3fffff 0x2000000007e3ffff

def z998 : W := mkw 0x00004024f9f9e1b2 0x200004024f9f9e1b 0x0000000031f1e3fb 0x20000000031f1e3f

def z999 : W := mkw 0xf92c2c74691b7682 0x8f92c2c74691b768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1000 : W := mkw 0xffffbfdb69401325 0x1ffffbfdb6940132 0xffffffffb1c023fb 0xfffffffffb1c023f

def z1001 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x6fc03f805fc03fff 0x56fc03f805fc03ff

def z1002 : W := mkw 0x30c2a68960001200 0x030c2a6896000120 0xf1c7ffffe0003f8e 0xff1c7ffffe0003f8

def z1003 : W := mkw 0x42483ff682527ff4 0xd42483ff682527ff 0x40003fff80003fff 0x040003fff80003ff

def z1004 : W := mkw 0x00c2c28910e08120 0x000c2c28910e0812 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z1005 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xffffc1e3ffffc000 0xfffffc1e3ffffc00

def z1006 : W := mkw 0x06591bcb00000000 0x006591bcb0000000 0xee39ffff80000000 0xdee39ffff8000000

def z1007 : W := mkw 0x763d7d76f63f7ed0 0xc763d7d76f63f7ed 0x2e3838007e3fffff 0x62e3838007e3ffff

def z1008 : W := mkw 0x0000402492f2edf0 0x60000402492f2edf 0x0000000031f1ffff 0x20000000031f1fff

def z1009 : W := mkw 0x302c0864601b6480 0x0302c0864601b648 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1010 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xd1ffffff80000000 0x0d1ffffff8000000

def z1011 : W := mkw 0x70e6a69900000000 0x070e6a6990000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z1012 : W := mkw 0x46dbbfdb00000001 0x146dbbfdb0000000 0xffffffff80000000 0xdffffffff8000000

def z1013 : W := mkw 0x3b4077a4fbfbfff4 0xb3b4077a4fbfbfff 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z1014 : W := mkw 0xffffbfdb6b400965 0x1ffffbfdb6b40096 0xffffffffffc00071 0xfffffffffffc0007

def z1015 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0x5fc7ffff80000000 0x15fc7ffff8000000

def z1016 : W := mkw 0xffffbfdb6b000841 0x1ffffbfdb6b00084 0xffffffffffc03c7d 0xfffffffffffc03c7

def z1017 : W := mkw 0x3b40378002400960 0x13b4037800240096 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1018 : W := mkw 0xffffbfdb00898003 0x1ffffbfdb0089800 0xffffffff8001c000 0xdffffffff8001c00

def z1019 : W := mkw 0x32007524f63f7ed0 0xc32007524f63f7ed 0x7e003f807e3fffff 0xf7e003f807e3ffff

def z1020 : W := mkw 0xffffbfdb6b001a45 0x1ffffbfdb6b001a4 0xffffffffde003c7d 0xfffffffffde003c7

def z1021 : W := mkw 0x8fd3938b00000001 0x18fd3938b0000000 0x4fc1c7ff80000000 0x14fc1c7ff8000000

def z1022 : W := mkw 0x42cabfdb02401b65 0x142cabfdb02401b6 0xd1c7ffffb1c03fff 0xbd1c7ffffb1c03ff

def z1023 : W := mkw 0x3b4037806b491b64 0x13b4037806b491b6 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z1024 : W := mkw 0xffffbfdb09400125 0x1ffffbfdb0940012 0xffffffff81c00000 0xdffffffff81c0000

def z1025 : W := mkw 0xf4bfac5b00000001 0x0f4bfac5b0000000 0xa03ff87f80000000 0x4a03ff87f8000000

def z1026 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xf1ffc7fff1ffe3fb 0xff1ffc7fff1ffe3f

def z1027 : W := mkw 0x00c2c2ad90f2e5b0 0x200c2c2ad90f2e5b 0xd1c7c7fff1ffffff 0xbd1c7c7fff1fffff

def z1028 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x5000060031f1e3fb 0xa5000060031f1e3f

def z1029 : W := mkw 0xffffbfdb62401b65 0x1ffffbfdb62401b6 0xffffffffe0003fff 0xfffffffffe0003ff

def z1030 : W := mkw 0x3fdbbfcb00000000 0x13fdbbfcb0000000 0xffffffff80000000 0xdffffffff8000000

def z1031 : W := mkw 0xffffbfdb00400121 0x1ffffbfdb0040012 0xffffffff91c00071 0xdffffffff91c0007

def z1032 : W := mkw 0xbdb7e4007dad9202 0x0bdb7e4007dad920 0xbffff8007fffdc04 0xfbffff8007fffdc0

def z1033 : W := mkw 0x0000402490f2f7b0 0xa0000402490f2f7b 0x0000000031f1ffff 0x20000000031f1fff

def z1034 : W := mkw 0xc6ffbfdb02401b65 0x1c6ffbfdb02401b6 0xc03fffff80003fff 0x0c03fffff80003ff

def z1035 : W := mkw 0x792c2c74691b7684 0x9792c2c74691b768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1036 : W := mkw 0xfdb7e4107dad9202 0x8fdb7e4107dad920 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1037 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0x303e3e1c603fff8e 0x6303e3e1c603fff8

def z1038 : W := mkw 0x7b6437906b491b64 0x97b6437906b491b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1039 : W := mkw 0xf4bfac5b00000001 0x0f4bfac5b0000000 0x903fc67f80000000 0x0903fc67f8000000

def z1040 : W := mkw 0xffffbfdb69898003 0x1ffffbfdb6989800 0xffffffffffc1c000 0xfffffffffffc1c00

def z1041 : W := mkw 0xbfff9bcb00000000 0x0bfff9bcb0000000 0xffffffff80000000 0xdffffffff8000000

def z1042 : W := mkw 0xffffbfdb00400121 0x1ffffbfdb0040012 0xffffffff800023fb 0xdffffffff800023f

def z1043 : W := mkw 0x0619596296b6ac50 0x40619596296b6ac5 0xee39f9e3fffffc7d 0xfee39f9e3fffffc7

def z1044 : W := mkw 0x34b7c00074ad8000 0x034b7c00074ad800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1045 : W := mkw 0x702c2c7400126480 0x0702c2c740012648 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1046 : W := mkw 0xc6bfbd5b00000001 0x1c6bfbd5b0000000 0x803ff87f80000000 0x0803ff87f8000000

def z1047 : W := mkw 0x0000402494bde092 0x20000402494bde09 0x00000000003fc000 0x000000000003fc00

def z1048 : W := mkw 0x00004024963f6cd0 0xc00004024963f6cd 0x000000005e3ffc7d 0x2000000005e3ffc7

def z1049 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffde000000 0xfffffffffde00000

def z1050 : W := mkw 0x702c2c76e01b7690 0xc702c2c76e01b769 0xf03e3e7fe03fff8e 0xef03e3e7fe03fff8

def z1051 : W := mkw 0xffffbfdb69401325 0x1ffffbfdb6940132 0xffffffffe1c03f8e 0xfffffffffe1c03f8

def z1052 : W := mkw 0x0000402490bbe490 0xa0000402490bbe49 0x00000000003fc000 0x000000000003fc00

def z1053 : W := mkw 0x394066a4f9f0f3b4 0x3394066a4f9f0f3b 0x11c0060031f1e3fb 0x211c0060031f1e3f

def z1054 : W := mkw 0xcfdb9bdb00000001 0x1cfdb9bdb0000000 0x0fc1c1ff80000000 0x10fc1c1ff8000000

def z1055 : W := mkw 0xbdb7800069090000 0x0bdb780006909000 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1056 : W := mkw 0xffffbfdb60401321 0x1ffffbfdb6040132 0xfffffffff1c03fff 0xffffffffff1c03ff

def z1057 : W := mkw 0x3b6437806b491b64 0x13b6437806b491b6 0x7ff83f807fce3fff 0xf7ff83f807fce3ff

def z1058 : W := mkw 0xffffbfdb69400121 0x1ffffbfdb6940012 0xffffffffffc023fb 0xfffffffffffc023f

def z1059 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x000000000031e3fb 0x0000000000031e3f

def z1060 : W := mkw 0x8fd3d38b9fe48972 0x68fd3d38b9fe4897 0x0fc1c1839fc00071 0x10fc1c1839fc0007

def z1061 : W := mkw 0x763d3d52660f1e40 0xc763d3d52660f1e4 0xfe3fffffce0e1c04 0xdfe3fffffce0e1c0

def z1062 : W := mkw 0xb9a6800069898002 0x0b9a680006989800 0xbffe00007fffc000 0xfbffe00007fffc00

def z1063 : W := mkw 0x00004024ffffedf2 0x600004024ffffedf 0x000000007fffffff 0x2000000007ffffff

def z1064 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xd1c7c7ffa1f1e3fb 0x0d1c7c7ffa1f1e3f

def z1065 : W := mkw 0x00c2828900000000 0x000c282890000000 0xd1c7c7ffa031c000 0xbd1c7c7ffa031c00

def z1066 : W := mkw 0x0611512096342850 0x0061151209634285 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z1067 : W := mkw 0x0419486094362410 0x0041948609436241 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z1068 : W := mkw 0xffffbfdb6f0d1a47 0x1ffffbfdb6f0d1a4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z1069 : W := mkw 0x02c2b78900000000 0x102c2b7890000000 0xd1c7ffff80000000 0x9d1c7ffff8000000

def z1070 : W := mkw 0xffffbfdb60091201 0x9ffffbfdb6009120 0xffffffff80000000 0xdffffffff8000000

def z1071 : W := mkw 0x8493800b00000001 0x08493800b0000000 0x8007c07f80000000 0x08007c07f8000000

def z1072 : W := mkw 0x30c2a68900000000 0x030c2a6890000000 0xf1c7ffff80000000 0xdf1c7ffff8000000

def z1073 : W := mkw 0x02c2938900000000 0x002c293890000000 0xffc7ffff80000000 0xdffc7ffff8000000

def z1074 : W := mkw 0x7bcabfdb00000001 0x17bcabfdb0000000 0xffc7ffff80000000 0xdffc7ffff8000000

def z1075 : W := mkw 0x30244024f0f9e1b0 0x230244024f0f9e1b 0xb03e000071ffe3fb 0xeb03e000071ffe3f

def z1076 : W := mkw 0x763d3d5262001a40 0x0763d3d5262001a4 0xfe3ffffffe003fff 0xffe3ffffffe003ff

def z1077 : W := mkw 0xbff7b78900000000 0x1bff7b7890000000 0xffffffff80000000 0xdffffffff8000000

def z1078 : W := mkw 0xffffbfdb60001201 0x1ffffbfdb6000120 0xffffffffa0000382 0xdffffffffa000038

def z1079 : W := mkw 0x76357516f62d5ad0 0xc76357516f62d5ad 0x1e07c79fbe01c3f3 0x11e07c79fbe01c3f

def z1080 : W := mkw 0x00c2828900808000 0x000c282890080800 0xd1c7c7ffa1c1c000 0x9d1c7c7ffa1c1c00

def z1081 : W := mkw 0xbdb7e4007dad8002 0x0bdb7e4007dad800 0xfffffe007fffc000 0xffffffe007fffc00

def z1082 : W := mkw 0x0611510296240850 0x4061151029624085 0xee39f983de3e3c7d 0xfee39f983de3e3c7

def z1083 : W := mkw 0xffffbfdb6b4b1f65 0x9ffffbfdb6b4b1f6 0xffffffffffce3fff 0xfffffffffffce3ff

def z1084 : W := mkw 0x0000402494f6e5b0 0x60000402494f6e5b 0x0000000031ffe3fb 0x20000000031ffe3f

def z1085 : W := mkw 0x0b4037800b401b64 0x10b4037800b401b6 0x5fc03f803fc03fff 0xb5fc03f803fc03ff

def z1086 : W := mkw 0x46593fdb00000001 0x146593fdb0000000 0x4e01ffff80000000 0x14e01ffff8000000

def z1087 : W := mkw 0x00c282ad80d0e1b0 0x200c282ad80d0e1b 0xd1c7c7ffa1c1e3fb 0x9d1c7c7ffa1c1e3f

def z1088 : W := mkw 0xcfffbfdb00000001 0x1cfffbfdb0000000 0xcfffffff80000000 0x1cfffffff8000000

def z1089 : W := mkw 0x0619596296362c50 0x40619596296362c5 0x6e39f9e3de0e3c7d 0x56e39f9e3de0e3c7

def z1090 : W := mkw 0x00004024fdfff7b2 0xa00004024fdfff7b 0x000000007fffffff 0x2000000007ffffff

def z1091 : W := mkw 0x00c2828900000000 0x000c282890000000 0xc007c7ff80000000 0x0c007c7ff8000000

def z1092 : W := mkw 0x42483fff82527ff0 0xe42483fff82527ff 0x40003fff80003fff 0x040003fff80003ff

def z1093 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xd03e3e7c203fff8e 0x0d03e3e7c203fff8

def z1094 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0x51c7c7ffb1c1e3fb 0x151c7c7ffb1c1e3f

def z1095 : W := mkw 0xf9eeaed900000001 0x1f9eeaed90000000 0xf1ffffff80000000 0xdf1ffffff8000000

def z1096 : W := mkw 0xfdbf885b69898003 0x0fdbf885b6989800 0x91ffc07fa1c1c000 0x091ffc07fa1c1c00

def z1097 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xffffc1807fffe079 0xfffffc1807fffe07

def z1098 : W := mkw 0x84b7800900000000 0x084b780090000000 0x803fc07f80000000 0x0803fc07f8000000

def z1099 : W := mkw 0x84f7828900000000 0x084f782890000000 0xd1ffc7ff80000000 0x9d1ffc7ff8000000

def z1100 : W := mkw 0x7beebfd900000000 0x17beebfd90000000 0xffffffff80000000 0xdffffffff8000000

def z1101 : W := mkw 0xffffbfdb0b000845 0x1ffffbfdb0b00084 0xffffffff8e000000 0xdffffffff8e00000

def z1102 : W := mkw 0xcfdbbfdb00000001 0x1cfdbbfdb0000000 0xdfc7ffff80000000 0x9dfc7ffff8000000

def z1103 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffa031c000 0xfffffffffa031c00

def z1104 : W := mkw 0x004042a490f0e1b0 0x2004042a490f0e1b 0x01c0018031f1e3fb 0x301c0018031f1e3f

def z1105 : W := mkw 0x0208596092322c50 0x00208596092322c5 0xee39f9e3de3e3c7d 0xfee39f9e3de3e3c7

def z1106 : W := mkw 0xffffbfdb02000841 0x1ffffbfdb0200084 0xffffffff9e000071 0xdffffffff9e00007

def z1107 : W := mkw 0xfdbf885b00000001 0x0fdbf885b0000000 0x91ffc07f80000000 0x091ffc07f8000000

def z1108 : W := mkw 0xf92c2c74601b7681 0x9f92c2c74601b768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1109 : W := mkw 0xffffbfdb00c08121 0x3ffffbfdb00c0812 0xffffffff81c00000 0xdffffffff81c0000

def z1110 : W := mkw 0xc6ffbfdb00000001 0x1c6ffbfdb0000000 0xee3fffff80000000 0xdee3fffff8000000

def z1111 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffa1c03fff 0xdffffffffa1c03ff

def z1112 : W := mkw 0xc6dbbfdb00000001 0x1c6dbbfdb0000000 0x4001ffff80000000 0x04001ffff8000000

def z1113 : W := mkw 0xfdbf885b69000001 0x0fdbf885b6900000 0xbfffc07fffc00000 0xfbfffc07fffc0000

def z1114 : W := mkw 0x7bcabfdb6b401b65 0x17bcabfdb6b401b6 0xffc7ffffffc03fff 0xfffc7ffffffc03ff

def z1115 : W := mkw 0xffffbfdb00000001 0x1ffffbfdb0000000 0xffffffffb1c00000 0xfffffffffb1c0000

def z1116 : W := mkw 0x00ca8ac900000000 0x000ca8ac90000000 0xf1ffffff80000000 0xdf1ffffff8000000

def z1117 : W := mkw 0x3fdbbfcb6b401b64 0x13fdbbfcb6b401b6 0xffffffffffc03fff 0xfffffffffffc03ff

def z1118 : W := mkw 0xf9e6a69900000001 0x1f9e6a6990000000 0x91c7c67f80000000 0x091c7c67f8000000

def z1119 : W := mkw 0xffffbfdb09808003 0x1ffffbfdb0980800 0xffffffff81c00000 0xdffffffff81c0000

def z1120 : W := mkw 0x30082c6460127680 0x030082c646012768 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1121 : W := mkw 0xffffbfdb04060401 0x5ffffbfdb0406040 0xffffffff800e0000 0xdffffffff800e000

def z1122 : W := mkw 0x792c2c74691b7680 0x8792c2c74691b768 0xfe3e3e7c6e3fff8e 0xefe3e3e7c6e3fff8

def z1123 : W := mkw 0xbff7938b00000001 0x1bff7938b0000000 0xffffc7ff80000000 0xdffffc7ff8000000

def z1124 : W := mkw 0x3b0035006b001a40 0x03b0035006b001a4 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1125 : W := mkw 0xc6ff9bdb00000001 0x0c6ff9bdb0000000 0xffffffff80000000 0xdffffffff8000000

def z1126 : W := mkw 0xfbe6b7996b401b65 0x1fbe6b7996b401b6 0xffc7ffffffc03fff 0xfffc7ffffffc03ff

def z1127 : W := mkw 0xffffbfdb6b001a45 0x1ffffbfdb6b001a4 0xffffffffee003f8e 0xfffffffffee003f8

def z1128 : W := mkw 0x0082800900000000 0x0008280090000000 0xc007c1ff80000000 0x9c007c1ff8000000

def z1129 : W := mkw 0x00004024943f6490 0xc00004024943f649 0x00000000003fc000 0x000000000003fc00

def z1130 : W := mkw 0xffffbfdb69c99327 0x1ffffbfdb69c9932 0xffffffffa1c1c382 0xdffffffffa1c1c38

def z1131 : W := mkw 0xc4bf885b00090001 0x0c4bf885b0009000 0x803fc07f803fc000 0x0803fc07f803fc00

def z1132 : W := mkw 0x00004024fdbde092 0x200004024fdbde09 0x000000007fffc000 0x2000000007fffc00

def z1133 : W := mkw 0x30e6828960090000 0x030e682896009000 0xf1ffc7ffe03fc000 0xff1ffc7ffe03fc00

def z1134 : W := mkw 0x004042a4907061b0 0x0004042a4907061b 0xd1c7c7ffb1f1e3fb 0xbd1c7c7ffb1f1e3f

def z1135 : W := mkw 0x4419085b00000001 0x04419085b0000000 0x8039c07f80000000 0x08039c07f8000000

def z1136 : W := mkw 0xffffbfdb09000001 0x1ffffbfdb0900000 0xffffffff9fc00000 0xdffffffff9fc0000

def z1137 : W := mkw 0xffffbfdb62001a41 0x1ffffbfdb62001a4 0xfffffffffe003fff 0xffffffffffe003ff

def z1138 : W := mkw 0xffffbfdb00400121 0x1ffffbfdb0040012 0xffffffffa1c00382 0xdffffffffa1c0038

def z1139 : W := mkw 0x7beebfd96b401b64 0x17beebfd96b401b6 0xffffffffffc03fff 0xfffffffffffc03ff

def z1140 : W := mkw 0xc4bf885b000b0401 0x8c4bf885b000b040 0x803fc07f800e0000 0x0803fc07f800e000

def z1141 : W := mkw 0xfdffaedb00000001 0x1fdffaedb0000000 0xbfffc67f80000000 0xdbfffc67f8000000

def z1142 : W := mkw 0x8db7c0007dad8002 0x08db7c0007dad800 0x8fffc0007fffc000 0x38fffc0007fffc00

def z1143 : W := mkw 0xbdb7800900000000 0x0bdb780090000000 0xbfffc07f80000000 0xdbfffc07f8000000

def z1144 : W := mkw 0x7f3d3d526f0f1e44 0xd7f3d3d526f0f1e4 0x2e3838004e0e1c04 0x42e3838004e0e1c0

def z1145 : W := mkw 0x00c2828900000000 0x000c282890000000 0xd1c7c7ffa000238a 0xbd1c7c7ffa000238

def z1146 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xe03e3e7c403fff8e 0x4e03e3e7c403fff8

def z1147 : W := mkw 0x00c282896b401b64 0x000c282896b401b6 0xd1c7c7ffffc03fff 0xbd1c7c7ffffc03ff

def z1148 : W := mkw 0x4619195b00000001 0x04619195b0000000 0xee39f9ff80000000 0xdee39f9ff8000000

def z1149 : W := mkw 0x02c2b78902401b64 0x102c2b78902401b6 0xd1c7ffff80003fff 0x9d1c7ffff80003ff

def z1150 : W := mkw 0x00004024f9f0e1b0 0x200004024f9f0e1b 0x000000007ff1e3fb 0x2000000007ff1e3f

def z1151 : W := mkw 0x443d085200000000 0x0443d08520000000 0x803fc07f80000000 0x0803fc07f8000000

def z1152 : W := mkw 0xffdbbfdb6b401b65 0x1ffdbbfdb6b401b6 0x7fc1ffffffc03fff 0xf7fc1ffffffc03ff

def z1153 : W := mkw 0xff7d3fdb00000001 0x1ff7d3fdb0000000 0xee39ffff80000000 0xdee39ffff8000000

def z1154 : W := mkw 0x3940268069401320 0x0394026806940132 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1155 : W := mkw 0x7f7d3fd200000000 0x17f7d3fd20000000 0xffffffff80000000 0xdffffffff8000000

def z1156 : W := mkw 0x702c2c74601b7680 0x8702c2c74601b768 0xf03e3ffc703fffff 0xff03e3ffc703ffff

def z1157 : W := mkw 0xffffbfdb02000841 0x1ffffbfdb0200084 0xffffffffce001c04 0xdffffffffce001c0

def z1158 : W := mkw 0x00004024f0bbf690 0xa00004024f0bbf69 0x00000000603fff8e 0x200000000603fff8

def z1159 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffdfc01c75 0xdffffffffdfc01c7

def z1160 : W := mkw 0x8db7c0001dad8002 0x08db7c0001dad800 0xafffc0005fffc000 0xfafffc0005fffc00

def z1161 : W := mkw 0x004042a490f0e1b0 0x2004042a490f0e1b 0x11c0060031f1e3fb 0x211c0060031f1e3f

def z1162 : W := mkw 0x0000402490f2e5b0 0x20000402490f2e5b 0x0000000071ffffff 0x20000000071fffff

def z1163 : W := mkw 0x3b0011006b401b64 0x03b0011006b401b6 0x7fc039807fc03fff 0xf7fc039807fc03ff

def z1164 : W := mkw 0x8fdb9bcb00000001 0x18fdb9bcb0000000 0xffffffff80000000 0xdffffffff8000000

def z1165 : W := mkw 0x3bc2b7896b001a44 0x13bc2b7896b001a4 0xffc7ffffce001c04 0xdffc7ffffce001c0

def z1166 : W := mkw 0xfff7b79b00000001 0x1fff7b79b0000000 0xdfc7c7ff80000000 0x9dfc7c7ff8000000

def z1167 : W := mkw 0x7f593fdb00000001 0x17f593fdb0000000 0xfff9ffff80000000 0xdfff9ffff8000000

def z1168 : W := mkw 0xf6ffbfdb00000001 0x1f6ffbfdb0000000 0xf03fffff80000000 0xcf03fffff8000000

def z1169 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xafffc0005fffc000 0x5afffc0005fffc00

def z1170 : W := mkw 0xfdff8adb00000001 0x0fdff8adb0000000 0xffffc7ff80000000 0xdffffc7ff8000000

def z1171 : W := mkw 0x00c2828900000000 0x000c282890000000 0x41c1c7ff80000000 0x141c1c7ff8000000

def z1172 : W := mkw 0xbfd3b78b00000001 0x1bfd3b78b0000000 0xffc7ffff80000000 0xdffc7ffff8000000

def z1173 : W := mkw 0x3024242460197280 0x0302424246019728 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1174 : W := mkw 0xbdb7c009fdad8012 0x2bdb7c009fdad801 0xbfffc003ffffc000 0xfbfffc003ffffc00

def z1175 : W := mkw 0x70eeaed960401320 0x070eeaed96040132 0xf1fffffff1c03fff 0xff1fffffff1c03ff

def z1176 : W := mkw 0x0000402496f4e9f0 0x60000402496f4e9f 0x000000003ff1e3fb 0x2000000003ff1e3f

def z1177 : W := mkw 0x3b4077a4fff6fff4 0x73b4077a4fff6fff 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z1178 : W := mkw 0x8db7c0001dad8002 0x08db7c0001dad800 0x9fffc0003fffc000 0xb9fffc0003fffc00

def z1179 : W := mkw 0x39c2828900000000 0x039c282890000000 0xffc7c7ff80000000 0xdffc7c7ff8000000

def z1180 : W := mkw 0xffffbfdb06040841 0x5ffffbfdb0604084 0xffffffff8e000000 0xdffffffff8e00000

def z1181 : W := mkw 0xbd3500006d0d0002 0x0bd3500006d0d000 0xbffe00007fffc000 0xfbffe00007fffc00

def z1182 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffce003fff 0xdffffffffce003ff

def z1183 : W := mkw 0xf4bfac5b60001201 0x0f4bfac5b6000120 0xf03ffe7fe0003f8e 0xef03ffe7fe0003f8

def z1184 : W := mkw 0xc49b885b00000001 0x0c49b885b0000000 0x0001c07f80000000 0x00001c07f8000000

def z1185 : W := mkw 0xbdb780006d8d8002 0x0bdb780006d8d800 0xbffe00006fffc000 0xebffe00006fffc00

def z1186 : W := mkw 0x84b7c00014ad8002 0x084b7c00014ad800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1187 : W := mkw 0xbdb7e4007dad9206 0x1bdb7e4007dad920 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1188 : W := mkw 0x0000402494fde1b2 0x20000402494fde1b 0x0000000031ffe3fb 0x20000000031ffe3f

def z1189 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0x9fffc0003fffc000 0x19fffc0003fffc00

def z1190 : W := mkw 0xcdbf885b00000001 0x0cdbf885b0000000 0x8fffc07f80000000 0x18fffc07f8000000

def z1191 : W := mkw 0x0619594296260c50 0x40619594296260c5 0xae39f983de3e1c75 0xfae39f983de3e1c7

def z1192 : W := mkw 0xc0a6801900000001 0x0c0a680190000000 0x8007c07f80000000 0x08007c07f8000000

def z1193 : W := mkw 0x8d93c0007dad8002 0x08d93c0007dad800 0xaff9c0007fffc000 0xfaff9c0007fffc00

def z1194 : W := mkw 0x7f7d3fd26b401b64 0x17f7d3fd26b401b6 0xffffffffffc03fff 0xfffffffffffc03ff

def z1195 : W := mkw 0xcfff9bdb00000001 0x1cfff9bdb0000000 0xdfffc7ff80000000 0x9dfffc7ff8000000

def z1196 : W := mkw 0x0000402490fbe5b0 0xa0000402490fbe5b 0x0000000031ffe3fb 0x20000000031ffe3f

def z1197 : W := mkw 0x024013806b401b64 0x0024013806b401b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1198 : W := mkw 0x00c2c2ad94f4e1b0 0x200c2c2ad94f4e1b 0xd1c7c7ffffffe3fb 0xbd1c7c7ffffffe3f

def z1199 : W := mkw 0x7024241460095280 0x8702424146009528 0xf03e3e1c603fff8e 0xef03e3e1c603fff8

def z1200 : W := mkw 0x3b4077a4ff7f7ff4 0xd3b4077a4ff7f7ff 0x7fc03f807fffffff 0xf7fc03f807ffffff

def z1201 : W := mkw 0xb9e6828969898002 0x0b9e682896989800 0xd1c7c7ffa1c1c000 0x9d1c7c7ffa1c1c00

def z1202 : W := mkw 0x39c2828969000000 0x039c282896900000 0xffc7c7ffffc00000 0xfffc7c7ffffc0000

def z1203 : W := mkw 0x3b4077a490f0e1b0 0x33b4077a490f0e1b 0x7fc03f8031f1e3fb 0xf7fc03f8031f1e3f

def z1204 : W := mkw 0xc4bfc87f94b6e491 0x6c4bfc87f94b6e49 0x803fc07f803fc000 0x0803fc07f803fc00

def z1205 : W := mkw 0x42cabfdb00000001 0x142cabfdb0000000 0x41c1ffff80000000 0x141c1ffff8000000

def z1206 : W := mkw 0x7f593fdb6b401b65 0x17f593fdb6b401b6 0xfff9ffffffc03fff 0xffff9ffffffc03ff

def z1207 : W := mkw 0xbdb7c0001dad8002 0x0bdb7c0001dad800 0xbfffc0001fffc000 0xdbfffc0001fffc00

def z1208 : W := mkw 0x00c2c2ad90f0e1b0 0x200c2c2ad90f0e1b 0xf1c7fffff1f1ffff 0xff1c7fffff1f1fff

def z1209 : W := mkw 0xc4bf885b00000001 0x0c4bf885b0000000 0xae3fc07f80000000 0xdae3fc07f8000000

def z1210 : W := mkw 0xfdf7a69900000001 0x1fdf7a6990000000 0xffffc7ff80000000 0xdffffc7ff8000000

def z1211 : W := mkw 0x0bc293890b400964 0x10bc293890b40096 0xdfc7c7ff9fc00071 0x9dfc7c7ff9fc0007

def z1212 : W := mkw 0x0000402490b0e090 0x20000402490b0e09 0x0000000031f1c000 0x20000000031f1c00

def z1213 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x11c0000031f1e3fb 0xb11c0000031f1e3f

def z1214 : W := mkw 0xfdbfac5b00000001 0x1fdbfac5b0000000 0x803fc07f80000000 0x0803fc07f8000000

def z1215 : W := mkw 0x39c2a68900000000 0x139c2a6890000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z1216 : W := mkw 0xc6bf995b00000001 0x0c6bf995b0000000 0xc03ff9ff80000000 0x0c03ff9ff8000000

def z1217 : W := mkw 0x02483fef82527ff4 0x702483fef82527ff 0x40003fff80003fff 0x040003fff80003ff

def z1218 : W := mkw 0xffffbfdb0b400965 0x1ffffbfdb0b40096 0xffffffffdfc03c7d 0xfffffffffdfc03c7

def z1219 : W := mkw 0xfdb7e4107dad8003 0x1fdb7e4107dad800 0xbfffc0007fffc000 0xfbfffc0007fffc00

def z1220 : W := mkw 0xbdb7c002fdad8012 0x4bdb7c002fdad801 0xbfffc003ffffc000 0xfbfffc003ffffc00

def z1221 : W := mkw 0x402c2c74601b7680 0x8402c2c74601b768 0xc03e3e7c603fff8e 0x2c03e3e7c603fff8

def z1222 : W := mkw 0xffffbfdb6b401b65 0x1ffffbfdb6b401b6 0xffffffffbfc003f3 0xdffffffffbfc003f

def z1223 : W := mkw 0x3240378062401b60 0x03240378062401b6 0x7fc03f807fc03fff 0xf7fc03f807fc03ff

def z1224 : W := mkw 0xc4ff8adb00400121 0x0c4ff8adb0040012 0xd1ffc7ffb1c023fb 0xbd1ffc7ffb1c023f

def z1225 : W := mkw 0xf9e6a69d69c9d3a2 0xaf9e6a69d69c9d3a 0x11c6061c21c1c382 0x011c6061c21c1c38

def z1226 : W := mkw 0x00c2828900400120 0x000c282890040012 0xd1c7c7ff800023fb 0x9d1c7c7ff800023f

def z1227 : W := mkw 0xbdf782896d0d0002 0x0bdf782896d0d000 0xffffc7ffce0e0000 0xdffffc7ffce0e000

def z1228 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x0000000011c023fb 0x00000000011c023f

def z1229 : W := mkw 0xffffbfdb6d0f1603 0x9ffffbfdb6d0f160 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z1230 : W := mkw 0xffffbfdb02001a45 0x1ffffbfdb02001a4 0xffffffff80001c04 0xdffffffff80001c0

def z1231 : W := mkw 0xc4bfac5b00000001 0x0c4bfac5b0000000 0xc03ffe7f80000000 0x0c03ffe7f8000000

def z1232 : W := mkw 0xf4ffaedb00000001 0x0f4ffaedb0000000 0xf1ffffff80000000 0xdf1ffffff8000000

def z1233 : W := mkw 0x00004024f43f7690 0xc00004024f43f769 0x00000000603fff8e 0x200000000603fff8

def z1234 : W := mkw 0xffffbfdb60090001 0x1ffffbfdb6009000 0xffffffffa001c000 0xdffffffffa001c00

def z1235 : W := mkw 0x000040249bf0e9f4 0x2000040249bf0e9f 0x000000003ff1e3fb 0x2000000003ff1e3f

def z1236 : W := mkw 0x402c0874001b6480 0x8402c0874001b648 0xf03e3e7c603fff8e 0xef03e3e7c603fff8

def z1237 : W := mkw 0xffffbfdb6f4d1b67 0x1ffffbfdb6f4d1b6 0xffffffffffce3fff 0xfffffffffffce3ff

def z1238 : W := mkw 0x3b4037806b401b64 0x13b4037806b401b6 0x5fc03f803fc03fff 0x15fc03f803fc03ff

def z1239 : W := mkw 0x792c2c74601b7680 0x8792c2c74601b768 0xfffe3e7c603fff8e 0xffffe3e7c603fff8

def z1240 : W := mkw 0xffffbfdb00020401 0x1ffffbfdb0002040 0xffffffffc00e1c04 0xdffffffffc00e1c0

def z1241 : W := mkw 0x00004024f9f0f3b4 0x200004024f9f0f3b 0x0000000031f1e3fb 0x20000000031f1e3f

def z1242 : W := mkw 0x00004024f03b7690 0x800004024f03b769 0x00000000703fffff 0x200000000703ffff

def z1243 : W := mkw 0x767d3fdb00000001 0x1767d3fdb0000000 0xfe3fffff80000000 0xdfe3fffff8000000

def z1244 : W := mkw 0x7b4037996b401b65 0x17b4037996b401b6 0x7fc03f9c7fc03fff 0xf7fc03f9c7fc03ff

def z1245 : W := mkw 0x39c2a68969401324 0x139c2a6896940132 0xd1c7c7ffa1c00382 0x9d1c7c7ffa1c0038

def z1246 : W := mkw 0x04d3828900000000 0x004d382890000000 0xffffc7ff80000000 0xdffffc7ff8000000

def z1247 : W := mkw 0x3b007524fbf0fbf4 0x33b007524fbf0fbf 0x2e0038007ff1ffff 0x62e0038007ff1fff

def z1248 : W := mkw 0xffffbfdb6b001a45 0x1ffffbfdb6b001a4 0xffffffffffc01c04 0xfffffffffffc01c0

def z1249 : W := mkw 0xc6bf995b02000841 0x0c6bf995b0200084 0xee3ff9ffde003c7d 0xfee3ff9ffde003c7

def z1250 : W := mkw 0xffffbfdb60000001 0x1ffffbfdb6000000 0xffffffffe0000000 0xfffffffffe000000

def z1251 : W := mkw 0xf6bfbd5b00000001 0x0f6bfbd5b0000000 0xfe3fffff80000000 0xdfe3fffff8000000

def z1252 : W := mkw 0xbdb7c0007dad8002 0x0bdb7c0007dad800 0xffffc6007fffe38a 0xfffffc6007fffe38

def z1253 : W := mkw 0xc6ffbfdb00000001 0x1c6ffbfdb0000000 0xd1ffffff80000000 0x9d1ffffff8000000

def z1254 : W := mkw 0xffffbfdb00021601 0x9ffffbfdb0002160 0xffffffff80001c04 0xdffffffff80001c0

def z1255 : W := mkw 0xffffbfdb6f061e45 0x5ffffbfdb6f061e4 0xffffffffce0e1c04 0xdffffffffce0e1c0

def z1256 : W := mkw 0x89c2828900000001 0x189c282890000000 0xd1c7c7ff80000000 0x9d1c7c7ff8000000

def z1257 : W := mkw 0x402c2c74001b7680 0x8402c2c74001b768 0xd03e3e7c203fff8e 0xad03e3e7c203fff8

def z1258 : W := mkw 0x0000402490f0e1b0 0x20000402490f0e1b 0x9006000031f1e3fb 0xa9006000031f1e3f

def z1259 : W := mkw 0xfdffaedb00000001 0x1fdffaedb0000000 0xf1fffe7f80000000 0xcf1fffe7f8000000

def z1260 : W := mkw 0x84bfc86f94bfe492 0x684bfc86f94bfe49 0x803fc07f803fc000 0x0803fc07f803fc00

def z1261 : W := mkw 0x40ae885900000000 0x040ae88590000000 0x803fc07f80000000 0x0803fc07f8000000

def z1262 : W := mkw 0xffffbfdb0b400965 0x1ffffbfdb0b40096 0xffffffffbfc023fb 0xfffffffffbfc023f

def z1263 : W := mkw 0x00c2828900000000 0x000c282890000000 0x81c7c1ff80000000 0x181c7c1ff8000000

def z1264 : W := mkw 0x00c2c28d90e0c1b0 0x200c2c28d90e0c1b 0xd1c7c7ffb1c1c3f3 0x9d1c7c7ffb1c1c3f

def z1265 : W := mkw 0x0b4037806b401b64 0x10b4037806b401b6 0x4fc03f807fc03fff 0x34fc03f807fc03ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z8,z2,z4,z5]),(0,[z0,z9,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z10,z4,z5,z6]),(1,[z0,z1,z2,z11,z12,z6]),(0,[z0,z13,z1,z2,z4,z5,z6])],[(0,[z14,z1,z2,z4,z5,z15,z6]),(0,[z0,z1,z2,z4,z5,z16,z6]),(0,[z0,z17,z1,z2,z4,z5,z18]),(0,[z19,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z20,z5,z6])],[(0,[z21,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z22,z6]),(0,[z23,z0,z1,z2,z4,z5,z18]),(0,[z0,z1,z24,z2,z4,z25,z6]),(1,[z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z27,z4,z5,z28])],[(1,[z29,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z4,z5,z31,z6]),(0,[z0,z1,z2,z32,z4,z5,z6]),(0,[z0,z1,z33,z2,z4,z5,z6])],[(1,[z0,z1,z2,z34,z4,z5]),(0,[z0,z1,z2,z4,z35,z36,z5]),(0,[z37,z0,z17,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z38,z6]),(0,[z39,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z40,z5,z6])],[(0,[z0,z1,z2,z4,z41,z5,z6]),(0,[z0,z1,z2,z42,z4,z5,z43]),(0,[z0,z1,z2,z4,z44,z5,z6]),(0,[z0,z1,z45,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z46,z5,z6])],[(0,[z0,z1,z47,z2,z4,z5,z26]),(0,[z48,z0,z49,z1,z2,z5,z6]),(0,[z50,z0,z49,z1,z2,z5,z6]),(0,[z14,z0,z1,z2,z4,z15,z6]),(0,[z0,z1,z51,z2,z4,z5,z6]),(0,[z52,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z53,z5,z6]),(0,[z0,z1,z2,z54,z4,z5,z6]),(0,[z0,z55,z1,z2,z4,z5,z6])],[(0,[z56,z0,z1,z47,z2,z5,z6]),(0,[z29,z0,z1,z57,z2,z4,z5]),(0,[z0,z1,z2,z58,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z59,z4,z5,z43]),(0,[z0,z1,z2,z4,z60,z5,z6]),(0,[z0,z61,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z25,z6]),(0,[z0,z1,z2,z4,z62,z5,z6]),(0,[z0,z1,z2,z4,z63,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z64]),(0,[z29,z50,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z65,z5,z6]),(0,[z0,z1,z2,z66,z4,z5,z6]),(0,[z0,z67,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z27,z4,z5,z6])],[(0,[z0,z1,z68,z2,z4,z5,z6]),(0,[z0,z69,z1,z2,z4,z5,z6]),(0,[z0,z1,z70,z2,z4,z5,z71]),(0,[z0,z1,z72,z2,z4,z5,z6])],[(0,[z73,z29,z0,z1,z2,z4,z5]),(0,[z74,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z36,z5,z43])],[(0,[z73,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z75,z5,z6]),(0,[z76,z0,z1,z2,z4,z5,z6]),(0,[z77,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z78,z4,z5]),(1,[z37,z0,z1,z2,z79,z5])],[(0,[z14,z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z80,z2,z4,z5,z6]),(0,[z81,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z82,z6])],[(0,[z83,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z84,z2,z4,z5,z6]),(0,[z0,z85,z1,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z6,z86]),(0,[z0,z1,z2,z87,z4,z5,z6]),(0,[z29,z0,z1,z2,z4,z88,z5]),(0,[z7,z0,z1,z89,z2,z4,z5]),(0,[z7,z0,z1,z2,z4,z5,z28]),(0,[z90,z0,z1,z2,z4,z5,z6]),(0,[z0,z91,z1,z2,z4,z5,z6])]],
   [[(1,[z92,z1,z59,z4,z5,z6]),(0,[z0,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z94,z5,z6]),(0,[z0,z2,z4,z95,z5,z22,z6]),(0,[z0,z1,z2,z4,z96,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z97]),(0,[z92,z1,z2,z59,z4,z5,z6]),(0,[z0,z1,z2,z4,z98,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z18]),(0,[z0,z1,z2,z99,z4,z5,z6])],[(0,[z7,z0,z100,z1,z2,z4,z5]),(0,[z101,z50,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z102,z4,z5,z6]),(0,[z0,z17,z1,z2,z4,z5,z26]),(0,[z0,z1,z89,z4,z44,z5,z6]),(0,[z0,z1,z103,z2,z4,z5,z6])],[(0,[z7,z0,z1,z2,z4,z5,z15]),(1,[z0,z1,z2,z4,z5,z104]),(0,[z0,z105,z1,z2,z4,z5,z6]),(0,[z0,z106,z1,z2,z4,z5,z6]),(0,[z0,z1,z107,z2,z4,z5,z6])],[(0,[z0,z100,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z108,z5,z26])],[(0,[z109,z100,z1,z2,z4,z5,z6]),(0,[z0,z1,z110,z2,z4,z5,z6]),(0,[z111,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z27,z5,z6,z28])],[(0,[z112,z0,z1,z2,z4,z5,z6]),(0,[z0,z113,z1,z2,z4,z5,z6]),(0,[z0,z1,z114,z89,z4,z5,z6]),(0,[z0,z115,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z116,z5,z25,z6]),(0,[z0,z1,z2,z4,z5,z117,z6]),(0,[z0,z1,z2,z4,z118,z5,z6])],[(0,[z119,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z120,z4,z5]),(0,[z0,z121,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z122,z4,z5,z6]),(0,[z123,z0,z1,z2,z4,z5,z43])]],
   [[(0,[z124,z0,z1,z2,z4,z5,z6]),(0,[z0,z125,z1,z2,z4,z5,z6]),(0,[z92,z29,z0,z1,z2,z4,z5]),(0,[z29,z0,z1,z114,z2,z4,z5]),(0,[z29,z0,z17,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z4,z116,z5]),(0,[z23,z0,z1,z2,z4,z5,z126])],[(0,[z92,z0,z1,z2,z4,z5,z127]),(0,[z0,z128,z1,z2,z4,z5,z6]),(0,[z129,z7,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z10,z4,z5]),(0,[z130,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z131,z6]),(0,[z132,z0,z1,z2,z4,z133,z6]),(0,[z0,z1,z2,z4,z5,z6,z134]),(0,[z0,z1,z24,z2,z4,z5,z6]),(0,[z0,z1,z135,z70,z4,z5,z6]),(0,[z0,z1,z2,z12,z5,z136,z6])],[(0,[z29,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z137,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z138]),(0,[z0,z1,z2,z4,z5,z43,z64])],[(0,[z29,z0,z1,z2,z139,z4,z5]),(0,[z29,z0,z1,z2,z4,z5,z43]),(0,[z29,z0,z1,z2,z4,z140,z5]),(0,[z0,z1,z2,z4,z5,z141,z6]),(0,[z0,z1,z2,z142,z4,z5,z6]),(0,[z0,z1,z2,z143,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z144,z6]),(0,[z0,z145,z1,z2,z4,z5,z6])],[(0,[z0,z1,z146,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z147,z6]),(0,[z7,z0,z1,z2,z58,z4,z5]),(0,[z0,z1,z2,z4,z5,z138,z43]),(0,[z148,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z149,z4,z5,z6]),(0,[z0,z1,z2,z4,z150,z5,z6]),(0,[z7,z0,z1,z24,z2,z4,z5]),(0,[z0,z1,z114,z2,z4,z5,z151]),(0,[z152,z0,z1,z2,z4,z5,z26])],[(0,[z0,z1,z2,z4,z5,z153,z6]),(0,[z154,z29,z0,z1,z2,z4,z5]),(0,[z0,z155,z1,z42,z4,z5,z6]),(0,[z156,z0,z1,z2,z4,z5,z6]),(0,[z157,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z158,z2,z4,z5,z6]),(0,[z159,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z1,z2,z160,z4,z5,z6]),(0,[z0,z1,z2,z4,z161,z5,z6])],[(0,[z0,z47,z2,z4,z88,z5,z6]),(0,[z0,z162,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z163,z6]),(0,[z0,z1,z2,z42,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z164,z6]),(0,[z165,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z11,z12,z5,z6])],[(0,[z92,z0,z155,z1,z4,z5,z6]),(0,[z0,z1,z2,z166,z4,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z6]),(1,[z0,z113,z2,z4,z22,z6])],[(0,[z0,z1,z168,z2,z4,z5,z6]),(0,[z101,z29,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z70,z2,z4,z5]),(0,[z0,z169,z1,z2,z4,z5,z6]),(0,[z0,z1,z24,z2,z4,z5,z170]),(0,[z0,z1,z2,z4,z5,z6,z171])],[(1,[z0,z1,z2,z4,z5,z97]),(0,[z0,z100,z2,z4,z88,z5,z6]),(0,[z0,z1,z2,z59,z4,z5,z26]),(0,[z7,z14,z0,z1,z2,z4,z5]),(0,[z0,z61,z1,z2,z4,z5,z26]),(0,[z101,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z18,z6]),(0,[z0,z1,z2,z172,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z173,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z174,z4,z5]),(0,[z175,z0,z1,z2,z4,z5,z6]),(0,[z101,z0,z1,z2,z139,z5,z6]),(0,[z0,z1,z2,z4,z5,z176,z6])],[(0,[z132,z14,z1,z2,z4,z5,z6]),(0,[z177,z29,z0,z1,z2,z4,z5]),(0,[z178,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z89,z2,z4,z5,z179]),(0,[z0,z1,z2,z4,z5,z6,z180])],[(0,[z181,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z36,z5,z26]),(0,[z29,z0,z1,z2,z4,z5,z18]),(0,[z0,z1,z2,z4,z5,z182,z6]),(0,[z0,z1,z2,z4,z5,z183,z6]),(0,[z0,z1,z2,z4,z5,z26,z126]),(0,[z0,z1,z2,z4,z184,z5,z6])]],
   [[(0,[z73,z0,z1,z2,z4,z5,z26]),(1,[z0,z125,z1,z2,z4,z6]),(0,[z0,z185,z1,z2,z4,z5,z6]),(1,[z186,z0,z1,z2,z4,z5]),(0,[z0,z187,z1,z2,z4,z5,z6]),(0,[z188,z0,z1,z2,z4,z5,z6])],[(0,[z189,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z190,z1,z2,z4,z5,z6]),(0,[z81,z0,z1,z2,z4,z5,z26]),(0,[z191,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z192,z2,z4,z5,z6])],[(0,[z0,z1,z193,z2,z4,z5,z6]),(0,[z0,z1,z194,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z195,z6]),(0,[z7,z0,z1,z2,z4,z5,z25]),(1,[z0,z1,z114,z10,z5,z6]),(0,[z0,z196,z1,z2,z4,z5,z197])],[(0,[z0,z198,z1,z2,z4,z5,z6]),(0,[z23,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z199,z5,z6]),(0,[z0,z1,z2,z200,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z201,z6]),(0,[z0,z1,z2,z4,z5,z202,z6])],[(0,[z0,z1,z2,z4,z5,z203,z6]),(0,[z48,z0,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z24,z2,z204,z5,z6])],[(0,[z0,z1,z2,z120,z4,z5,z6]),(0,[z0,z49,z2,z139,z4,z5,z6]),(0,[z0,z1,z205,z2,z4,z5,z6]),(0,[z0,z1,z114,z2,z4,z5,z43]),(0,[z37,z0,z1,z2,z4,z79,z5])],[(0,[z7,z0,z113,z1,z2,z4,z5]),(0,[z0,z17,z1,z2,z4,z5,z206]),(0,[z0,z207,z1,z2,z4,z5,z6])],[(1,[z0,z162,z1,z2,z4,z6]),(0,[z0,z1,z208,z2,z4,z5,z6]),(0,[z209,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z95,z5]),(0,[z0,z1,z2,z4,z5,z210,z6]),(0,[z23,z0,z1,z2,z4,z5,z206]),(0,[z211,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z212,z6])]],
   [[(0,[z0,z1,z2,z4,z213,z5,z6]),(0,[z1,z193,z2,z59,z4,z5,z6]),(0,[z214,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z215,z5,z6]),(0,[z216,z0,z1,z2,z4,z5,z6])],[(0,[z29,z0,z1,z47,z2,z4,z5]),(1,[z217,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z218,z6]),(0,[z0,z1,z2,z4,z5,z219,z6])],[(0,[z0,z1,z2,z220,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z221,z6]),(1,[z0,z1,z2,z137,z4,z5]),(0,[z7,z0,z1,z2,z42,z4,z5]),(1,[z101,z0,z2,z88,z5,z6]),(0,[z0,z1,z2,z4,z222,z5,z6])],[(0,[z14,z0,z1,z2,z4,z133,z6]),(0,[z132,z0,z9,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z223,z88,z5]),(0,[z0,z1,z224,z2,z4,z5,z6]),(0,[z0,z196,z1,z2,z4,z5,z43]),(0,[z123,z0,z1,z2,z4,z5,z26])],[(0,[z0,z1,z2,z225,z4,z5,z6]),(0,[z50,z1,z2,z120,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z138,z6])],[(0,[z0,z1,z2,z4,z226,z5,z6]),(0,[z0,z1,z2,z4,z227,z5,z43]),(0,[z0,z1,z2,z4,z5,z6,z28])],[(0,[z0,z1,z2,z34,z59,z4,z5]),(0,[z0,z1,z2,z228,z4,z5,z6]),(0,[z0,z1,z2,z139,z4,z5,z6]),(0,[z0,z113,z1,z2,z4,z95,z6]),(0,[z0,z229,z1,z2,z4,z5,z6])],[(0,[z230,z29,z0,z1,z2,z4,z5]),(0,[z0,z231,z1,z2,z4,z5,z6]),(0,[z232,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z29,z0,z1,z2,z4,z5,z26])],[(0,[z233,z0,z1,z2,z4,z5,z6]),(0,[z23,z29,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z234,z2,z4,z5]),(0,[z0,z1,z2,z235,z4,z5,z6])],[(0,[z0,z236,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z237,z4,z5,z6]),(0,[z0,z61,z238,z2,z4,z5,z6]),(0,[z0,z49,z1,z2,z139,z5,z6]),(0,[z23,z0,z1,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z239,z6]),(0,[z240,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z196,z1,z2,z4,z5]),(0,[z241,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z242,z5,z6]),(0,[z0,z1,z2,z4,z243,z5,z6])],[(0,[z0,z1,z244,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z1,z2,z4,z5,z26,z30]),(0,[z0,z1,z2,z4,z245,z5,z6]),(0,[z37,z7,z0,z1,z2,z4,z5]),(0,[z0,z155,z1,z2,z4,z5,z43]),(0,[z0,z246,z1,z2,z4,z5,z6]),(0,[z0,z1,z247,z2,z4,z5,z26])],[(0,[z0,z248,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z5,z6]),(0,[z0,z1,z2,z44,z5,z136,z6]),(1,[z0,z1,z70,z2,z136,z6])],[(0,[z0,z249,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z206])],[(0,[z0,z1,z2,z4,z250,z5,z6]),(0,[z0,z251,z1,z2,z4,z5,z6]),(0,[z7,z0,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z252,z4,z5,z6]),(0,[z0,z1,z2,z253,z4,z44,z6]),(0,[z0,z1,z2,z4,z5,z6,z254]),(0,[z0,z1,z2,z4,z5,z255,z6]),(0,[z0,z1,z2,z4,z5,z256,z6])]],
   [[(0,[z7,z92,z0,z1,z2,z4,z5]),(0,[z257,z0,z1,z2,z4,z5,z6]),(1,[z7,z29,z1,z2,z4,z5]),(0,[z101,z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z258,z5,z6]),(0,[z259,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z11,z4,z5,z43]),(0,[z0,z260,z1,z2,z4,z5,z6])],[(0,[z132,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z261]),(0,[z262,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z263,z5,z6]),(0,[z0,z1,z264,z2,z4,z5,z6])],[(0,[z265,z0,z1,z2,z4,z5,z6]),(0,[z0,z266,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z222,z6])],[(0,[z267,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z268]),(0,[z7,z0,z61,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z269]),(0,[z23,z0,z1,z2,z174,z4,z5]),(0,[z0,z1,z2,z4,z5,z270,z6])],[(0,[z7,z0,z1,z2,z59,z4,z5]),(0,[z0,z1,z2,z4,z5,z271,z6]),(0,[z48,z50,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z272,z5,z6]),(0,[z29,z0,z1,z2,z4,z5,z22]),(0,[z273,z7,z0,z1,z2,z4,z5]),(0,[z274,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z275,z2,z4,z5,z6])],[(0,[z276,z0,z1,z2,z4,z5,z6]),(0,[z277,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z278,z5,z6]),(0,[z0,z1,z2,z4,z5,z279,z6]),(0,[z0,z1,z280,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z170]),(0,[z0,z1,z2,z4,z5,z281,z6])],[(0,[z0,z282,z1,z2,z4,z5,z6]),(1,[z132,z1,z2,z4,z133,z6]),(0,[z0,z1,z2,z283,z4,z95,z5]),(0,[z0,z284,z1,z2,z4,z5,z6]),(0,[z285,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z11,z4,z136,z6])],[(0,[z189,z0,z61,z1,z4,z5,z6]),(0,[z0,z1,z193,z2,z4,z5,z286]),(0,[z0,z1,z2,z4,z5,z287,z6]),(1,[z0,z17,z2,z4,z5,z206]),(0,[z0,z288,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z43,z28]),(0,[z0,z1,z2,z4,z140,z5,z43]),(0,[z0,z1,z2,z79,z5,z6,z28])]],
   [[(0,[z109,z0,z47,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z11,z4,z5]),(0,[z7,z0,z1,z2,z4,z5,z126]),(0,[z289,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z2,z4,z5,z43])],[(1,[z181,z0,z1,z2,z4,z5]),(1,[z0,z1,z2,z4,z5,z290]),(0,[z0,z1,z114,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z26,z43]),(0,[z291,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z70,z2,z5,z136,z6])],[(0,[z0,z49,z47,z2,z4,z5,z6]),(0,[z37,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z70,z24,z2,z4,z6])],[(0,[z7,z101,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z292]),(0,[z37,z0,z1,z2,z4,z5,z43])],[(0,[z29,z0,z1,z2,z4,z36,z5]),(0,[z14,z0,z9,z1,z2,z4,z6]),(0,[z7,z0,z1,z2,z4,z79,z5]),(0,[z293,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z174,z4,z6,z126])],[(0,[z0,z1,z294,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z295,z6]),(0,[z0,z1,z2,z4,z133,z5,z43]),(0,[z0,z1,z2,z4,z5,z6,z296]),(0,[z0,z1,z2,z4,z116,z5,z43]),(0,[z297,z0,z1,z2,z4,z5,z6])],[(1,[z73,z47,z2,z4,z5,z6]),(0,[z0,z298,z1,z47,z4,z5,z6]),(0,[z299,z0,z1,z47,z2,z4,z5]),(0,[z0,z1,z238,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z6,z300]),(0,[z0,z1,z2,z301,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z71]),(0,[z302,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z178,z189,z0,z1,z2,z4,z5]),(0,[z0,z196,z1,z2,z4,z5,z26]),(1,[z216,z0,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z5,z303,z6])],[(0,[z0,z1,z2,z4,z5,z304,z6]),(0,[z0,z1,z2,z10,z5,z136,z6]),(0,[z186,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z43,z254]),(0,[z0,z305,z1,z2,z4,z5,z6])],[(0,[z306,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z4,z5,z30]),(0,[z273,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z307,z4,z5,z6]),(0,[z0,z1,z2,z308,z4,z5,z6]),(0,[z0,z1,z2,z309,z4,z5,z6]),(0,[z0,z1,z70,z2,z4,z136,z6]),(0,[z0,z1,z2,z174,z4,z140,z5])],[(0,[z0,z1,z47,z2,z4,z5,z6]),(0,[z83,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z310,z5,z6]),(0,[z0,z1,z2,z4,z116,z136,z6]),(0,[z273,z0,z1,z2,z4,z5,z43])],[(0,[z29,z0,z1,z2,z4,z5,z206]),(0,[z311,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z136,z43])],[(0,[z0,z1,z2,z4,z5,z312,z6]),(0,[z0,z1,z89,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z43,z269])],[(0,[z0,z1,z2,z4,z5,z313,z6]),(0,[z0,z1,z2,z314,z4,z5,z6]),(0,[z23,z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z315,z5,z6])],[(0,[z217,z0,z1,z2,z4,z5,z6]),(0,[z7,z50,z0,z1,z2,z4,z5]),(0,[z29,z0,z1,z2,z4,z133,z5]),(0,[z0,z1,z316,z2,z4,z5,z6]),(0,[z0,z1,z89,z2,z44,z5,z6]),(0,[z0,z1,z2,z204,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z201])]],
   [[(0,[z29,z0,z1,z2,z4,z5,z136]),(0,[z0,z1,z2,z4,z5,z6,z317]),(0,[z0,z155,z1,z2,z4,z5,z26]),(0,[z318,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z319,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z170]),(0,[z0,z1,z234,z2,z4,z5,z43])],[(0,[z0,z320,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z321])],[(0,[z56,z0,z1,z2,z4,z5,z6]),(0,[z29,z109,z0,z1,z2,z4,z5]),(0,[z14,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z322,z5,z6]),(0,[z0,z1,z323,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z179,z6])],[(0,[z92,z0,z1,z2,z4,z5,z239]),(1,[z0,z1,z2,z4,z35,z5]),(0,[z7,z7,z0,z1,z2,z4,z5]),(0,[z324,z0,z1,z2,z4,z5,z6]),(0,[z325,z0,z1,z2,z4,z5,z6])],[(0,[z92,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z326,z5,z6]),(0,[z0,z1,z2,z11,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z6,z327])],[(0,[z0,z1,z328,z2,z4,z5,z6]),(0,[z7,z132,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z329,z5,z6]),(0,[z7,z0,z1,z2,z4,z88,z5]),(0,[z0,z330,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z331,z5,z6]),(0,[z0,z1,z2,z4,z5,z332,z6])],[(0,[z0,z1,z2,z4,z333,z5,z6]),(0,[z0,z298,z1,z2,z4,z5,z6]),(0,[z0,z1,z334,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z335,z6]),(0,[z29,z0,z49,z1,z2,z4,z5]),(0,[z336,z7,z0,z1,z2,z4,z5]),(0,[z0,z2,z4,z5,z18,z6,z206])],[(0,[z337,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z338,z4,z5,z6]),(0,[z0,z17,z1,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z340,z4,z5,z6])]],
   [[(0,[z0,z341,z1,z2,z4,z5,z6]),(0,[z0,z1,z342,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z343,z5,z6]),(0,[z0,z1,z2,z4,z344,z5,z6])],[(0,[z7,z0,z345,z1,z2,z4,z5]),(1,[z0,z1,z2,z204,z5,z6]),(0,[z0,z1,z2,z4,z108,z5,z6]),(1,[z123,z0,z1,z2,z174,z4]),(0,[z0,z1,z2,z346,z4,z5,z6])],[(0,[z347,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z4,z150,z5]),(0,[z101,z0,z1,z2,z88,z5,z6]),(0,[z0,z1,z2,z4,z348,z5,z43]),(1,[z0,z1,z2,z4,z140,z126])],[(0,[z0,z1,z2,z349,z4,z5,z6]),(0,[z29,z0,z1,z193,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z15,z43]),(0,[z0,z9,z1,z2,z4,z95,z6]),(0,[z0,z1,z2,z4,z350,z5,z6]),(0,[z0,z1,z2,z4,z140,z5,z26]),(0,[z0,z1,z2,z351,z4,z5,z6])],[(0,[z0,z1,z2,z4,z352,z5,z6]),(0,[z0,z1,z2,z4,z353,z5,z6]),(0,[z29,z0,z1,z238,z2,z4,z5]),(0,[z0,z1,z2,z4,z354,z5,z6]),(0,[z0,z1,z355,z2,z4,z5,z6]),(0,[z0,z1,z2,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z79,z5,z126])],[(0,[z7,z0,z1,z2,z120,z4,z5]),(0,[z0,z1,z2,z4,z5,z26,z26]),(0,[z0,z1,z2,z4,z5,z356,z6]),(0,[z0,z1,z357,z2,z4,z5,z6])],[(0,[z7,z0,z1,z114,z2,z4,z5]),(0,[z0,z1,z358,z2,z4,z5,z6]),(0,[z0,z1,z2,z78,z4,z5,z6]),(0,[z7,z0,z17,z1,z2,z4,z5]),(0,[z0,z1,z24,z2,z4,z116,z6]),(0,[z0,z196,z1,z2,z11,z4,z6]),(0,[z273,z0,z1,z234,z4,z5,z6])],[(0,[z7,z0,z1,z358,z2,z4,z5]),(0,[z0,z1,z359,z2,z4,z5,z6]),(0,[z37,z0,z1,z2,z4,z5,z26]),(1,[z0,z1,z2,z27,z5,z28])]],
   [[(0,[z0,z1,z2,z360,z4,z5,z6]),(0,[z361,z0,z1,z2,z4,z5,z6]),(0,[z362,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z363]),(0,[z29,z0,z1,z2,z137,z4,z5]),(1,[z0,z1,z2,z4,z364,z6]),(1,[z0,z1,z89,z44,z5,z6]),(0,[z0,z1,z2,z4,z365,z5,z6])],[(0,[z0,z1,z2,z4,z133,z5,z26]),(0,[z7,z29,z0,z1,z2,z4,z5]),(0,[z29,z1,z2,z4,z5,z6,z30]),(0,[z0,z1,z2,z4,z116,z5,z26])],[(0,[z0,z1,z2,z4,z5,z366,z6]),(0,[z7,z0,z1,z2,z139,z4,z5]),(0,[z7,z0,z1,z2,z4,z5,z43]),(0,[z7,z0,z1,z2,z4,z140,z5]),(0,[z0,z1,z367,z2,z4,z5,z6]),(0,[z0,z1,z238,z2,z4,z5,z26])],[(0,[z152,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z368,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z286]),(0,[z0,z1,z369,z2,z4,z5,z6]),(0,[z0,z1,z8,z2,z4,z5,z6])],[(0,[z0,z1,z370,z47,z2,z4,z5]),(1,[z152,z0,z1,z2,z4,z5]),(0,[z189,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z193,z2,z4,z5,z371]),(0,[z0,z1,z2,z4,z5,z372,z6]),(0,[z0,z1,z2,z4,z5,z373,z26]),(0,[z0,z1,z2,z374,z4,z5,z6])],[(0,[z0,z1,z375,z2,z4,z5,z6]),(0,[z0,z1,z2,z42,z4,z5,z6]),(0,[z0,z1,z2,z4,z376,z5,z6]),(0,[z0,z1,z89,z2,z4,z222,z6]),(0,[z0,z196,z1,z24,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z377,z6]),(0,[z0,z1,z2,z4,z5,z6,z378]),(0,[z0,z1,z379,z2,z4,z5,z6]),(0,[z273,z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z380,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z286,z6]),(0,[z29,z0,z9,z1,z2,z4,z5]),(0,[z0,z381,z1,z2,z4,z5,z6]),(0,[z0,z1,z382,z2,z4,z5,z6])],[(0,[z0,z1,z2,z59,z4,z5,z6]),(0,[z0,z61,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z383,z6]),(0,[z0,z1,z2,z4,z95,z5,z43]),(0,[z0,z1,z89,z2,z4,z5,z26]),(0,[z0,z1,z24,z4,z5,z25,z6]),(0,[z0,z1,z2,z384,z4,z5,z6])],[(0,[z0,z1,z2,z4,z385,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z386]),(0,[z0,z1,z2,z4,z387,z5,z6]),(0,[z0,z1,z114,z2,z44,z5,z6])],[(0,[z0,z1,z388,z2,z4,z5,z6]),(0,[z0,z389,z1,z2,z4,z5,z6]),(0,[z0,z1,z390,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z174,z4,z5]),(0,[z0,z196,z1,z114,z4,z5,z6])],[(0,[z0,z1,z2,z391,z4,z5,z6]),(0,[z0,z1,z2,z4,z36,z5,z6]),(0,[z0,z1,z2,z4,z5,z392,z6]),(0,[z0,z1,z393,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z394]),(0,[z0,z395,z1,z2,z4,z5,z6]),(0,[z0,z1,z234,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z396,z5,z6])],[(0,[z73,z0,z1,z2,z4,z5,z6]),(0,[z397,z0,z1,z2,z4,z5,z6]),(0,[z398,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z18]),(0,[z399,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z400,z5,z6]),(0,[z0,z1,z2,z4,z401,z5,z26]),(1,[z0,z1,z2,z4,z5,z303])],[(0,[z81,z0,z1,z2,z4,z5,z6]),(1,[z0,z9,z2,z4,z95,z6])],[(0,[z48,z0,z1,z2,z36,z5,z6]),(0,[z50,z0,z1,z2,z36,z5,z6]),(0,[z0,z49,z1,z2,z88,z5,z6]),(0,[z0,z1,z402,z2,z4,z5,z6]),(0,[z0,z1,z4,z44,z5,z25,z6]),(0,[z0,z85,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z174,z4,z79,z5]),(0,[z0,z1,z2,z4,z5,z403,z6])]],
   [[(0,[z92,z0,z1,z2,z4,z5,z26]),(1,[z0,z61,z238,z4,z5,z6]),(0,[z0,z1,z2,z200,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z404,z2,z4,z5,z6])],[(0,[z92,z0,z61,z1,z4,z5,z6]),(0,[z1,z2,z4,z5,z138,z6,z30]),(1,[z0,z1,z2,z253,z4,z6]),(0,[z0,z1,z70,z2,z11,z5,z6])],[(0,[z109,z0,z1,z2,z4,z5,z43]),(0,[z37,z0,z1,z2,z79,z5,z6])],[(0,[z48,z1,z2,z4,z36,z5,z6]),(0,[z29,z0,z1,z2,z4,z5,z195]),(0,[z0,z1,z2,z405,z4,z5,z6]),(0,[z0,z1,z2,z4,z12,z5,z43]),(0,[z0,z1,z2,z406,z4,z5,z43]),(0,[z407,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z408,z5,z6]),(0,[z0,z49,z1,z2,z4,z5,z43]),(0,[z0,z17,z2,z4,z5,z6,z206]),(0,[z0,z1,z409,z2,z4,z5,z6]),(0,[z0,z1,z410,z2,z4,z5,z6])],[(0,[z0,z411,z1,z2,z4,z5,z6]),(0,[z0,z17,z1,z2,z27,z4,z5]),(0,[z0,z1,z2,z4,z5,z412,z43]),(1,[z0,z1,z135,z4,z5,z6]),(0,[z0,z1,z2,z4,z413,z5,z6]),(0,[z0,z1,z2,z4,z414,z5,z6])],[(0,[z29,z0,z1,z89,z2,z4,z5])],[(0,[z7,z0,z1,z47,z2,z4,z5]),(0,[z0,z1,z415,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z371]),(0,[z0,z1,z2,z4,z5,z15,z26]),(1,[z0,z1,z2,z4,z5,z416]),(0,[z0,z417,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z253,z4,z5,z6]),(0,[z123,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z418,z4,z5,z6]),(0,[z0,z419,z1,z2,z4,z5,z6]),(0,[z0,z345,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z151])],[(0,[z420,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z421,z6]),(0,[z0,z1,z2,z27,z4,z79,z5]),(0,[z422,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z28,z126])],[(0,[z0,z1,z2,z4,z5,z423,z6])],[(0,[z7,z189,z0,z1,z2,z4,z5]),(0,[z0,z196,z1,z2,z4,z25,z6])],[(0,[z92,z0,z1,z59,z4,z5,z6]),(1,[z48,z1,z2,z36,z5,z6]),(0,[z0,z1,z2,z4,z5,z104,z6]),(0,[z277,z0,z1,z2,z4,z5,z15]),(0,[z29,z0,z1,z2,z4,z5,z6]),(1,[z23,z0,z2,z4,z5,z18]),(0,[z0,z1,z2,z11,z44,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z136])],[(0,[z0,z1,z2,z4,z5,z138,z6]),(0,[z7,z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z424,z5,z6]),(0,[z0,z1,z2,z425,z4,z5,z6]),(0,[z0,z1,z135,z2,z4,z5,z6])],[(0,[z426,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z427,z5,z6]),(0,[z0,z1,z2,z4,z5,z428,z6]),(0,[z0,z429,z1,z2,z4,z5,z6])]],
   [[(1,[z0,z430,z1,z4,z5,z6]),(0,[z0,z1,z2,z431,z4,z5,z6]),(0,[z0,z1,z2,z432,z4,z5,z26])],[(0,[z189,z0,z1,z2,z4,z5,z26]),(0,[z154,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z196,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z12,z25,z6]),(0,[z0,z1,z2,z4,z433,z5,z6]),(0,[z0,z1,z247,z2,z4,z5,z6])],[(0,[z0,z1,z434,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z435]),(0,[z0,z1,z2,z4,z5,z436,z6]),(0,[z0,z1,z2,z4,z437,z5,z6])],[(0,[z0,z1,z438,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z44,z5])],[(0,[z439,z0,z1,z2,z4,z5,z6]),(1,[z0,z298,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z440,z6])],[(0,[z73,z0,z100,z2,z4,z5,z6]),(1,[z109,z100,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z441,z5,z6]),(0,[z0,z1,z2,z442,z4,z5,z6]),(0,[z0,z443,z1,z2,z4,z5,z6]),(0,[z101,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z95,z5,z26]),(0,[z0,z1,z2,z4,z5,z321,z6]),(0,[z444,z0,z1,z2,z4,z5,z6])],[(0,[z0,z238,z2,z42,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z445,z6])],[(0,[z29,z0,z1,z2,z4,z94,z5]),(0,[z0,z1,z2,z4,z5,z446,z6]),(0,[z447,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z448,z5,z6]),(0,[z0,z1,z70,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z449,z5,z6])]],
   [[(1,[z0,z1,z158,z2,z5,z6]),(0,[z450,z0,z1,z2,z4,z5,z6]),(0,[z177,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z127]),(1,[z0,z1,z234,z4,z5,z43]),(0,[z37,z0,z1,z2,z27,z5,z6])],[(0,[z0,z1,z2,z4,z95,z5,z290])],[(1,[z0,z1,z2,z4,z5,z371]),(0,[z0,z1,z2,z4,z451,z5,z6]),(0,[z0,z1,z452,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z22]),(0,[z453,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z275,z2,z4,z6]),(0,[z0,z1,z2,z432,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z454]),(0,[z0,z1,z455,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z456,z6])],[(0,[z0,z1,z2,z4,z5,z457,z6]),(1,[z178,z0,z1,z2,z4,z5]),(0,[z132,z29,z0,z1,z2,z4,z5]),(0,[z0,z458,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z65,z5]),(0,[z0,z1,z2,z4,z5,z459,z6]),(0,[z0,z61,z1,z238,z4,z5,z6]),(0,[z460,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z461,z6]),(0,[z0,z1,z89,z2,z4,z364,z6]),(0,[z0,z1,z2,z4,z5,z462,z6]),(0,[z0,z1,z2,z4,z5,z463,z6])],[(0,[z0,z1,z2,z4,z88,z5,z43]),(1,[z0,z196,z1,z4,z116,z6]),(0,[z0,z1,z2,z174,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z464,z6])],[(0,[z109,z0,z1,z2,z4,z5,z26]),(0,[z465,z0,z1,z2,z4,z5,z6]),(0,[z189,z0,z1,z59,z4,z5,z6]),(0,[z0,z466,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z467,z5,z6]),(0,[z7,z0,z1,z2,z11,z4,z5]),(0,[z0,z1,z2,z468,z4,z5,z6]),(0,[z0,z1,z114,z2,z4,z5,z6]),(0,[z0,z1,z24,z2,z469,z5,z6])],[(0,[z470,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z471,z6]),(0,[z0,z9,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z10,z4,z5,z43]),(0,[z0,z472,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z12,z5,z26])]],
   [[(0,[z181,z0,z1,z2,z59,z4,z5]),(0,[z0,z1,z2,z4,z473,z5,z6]),(0,[z0,z1,z57,z2,z4,z5,z6]),(0,[z0,z49,z1,z2,z4,z5,z26]),(0,[z211,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z474])],[(0,[z475,z0,z1,z2,z4,z5,z6]),(0,[z0,z476,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z58,z4,z5]),(0,[z0,z477,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z22,z43]),(0,[z478,z0,z1,z2,z4,z5,z6])],[(0,[z7,z0,z1,z2,z4,z36,z5]),(1,[z0,z1,z2,z4,z5,z462]),(0,[z0,z1,z114,z2,z10,z5,z6]),(0,[z0,z1,z2,z32,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z6,z479]),(0,[z0,z100,z1,z2,z4,z5,z366])],[(0,[z0,z1,z2,z480,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z481,z6]),(1,[z0,z1,z2,z283,z4,z5]),(0,[z0,z1,z2,z4,z44,z5,z43]),(0,[z0,z196,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z482,z6])],[(1,[z0,z1,z370,z2,z4,z5]),(0,[z101,z0,z2,z4,z88,z5,z6]),(0,[z0,z1,z2,z4,z483,z5,z6]),(0,[z0,z1,z24,z2,z4,z5,z176])],[(0,[z29,z0,z155,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z227,z5,z6])],[(0,[z0,z9,z1,z2,z4,z22,z6]),(0,[z0,z1,z2,z4,z5,z25,z43])]],
   [[(0,[z29,z0,z419,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z484,z4,z5,z6]),(0,[z0,z1,z485,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z486,z6]),(0,[z487,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z27,z4,z5,z43])],[(0,[z0,z1,z2,z4,z488,z5,z6]),(1,[z0,z1,z2,z4,z5,z292]),(0,[z0,z1,z2,z4,z12,z5,z6])],[(0,[z299,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z206]),(0,[z0,z1,z2,z4,z5,z26,z423]),(0,[z0,z489,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z490,z6])],[(0,[z73,z1,z47,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z127]),(0,[z491,z0,z1,z2,z4,z5,z6]),(0,[z132,z0,z113,z1,z2,z4,z6]),(0,[z29,z0,z1,z2,z27,z4,z5]),(0,[z23,z0,z1,z2,z4,z5,z6])],[(0,[z492,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z493,z5,z6]),(0,[z0,z1,z2,z4,z5,z494,z6]),(1,[z0,z1,z2,z4,z5,z71]),(0,[z0,z1,z495,z2,z4,z5,z6])],[(0,[z48,z101,z0,z1,z2,z5,z6]),(0,[z7,z0,z1,z2,z4,z133,z5]),(0,[z496,z0,z1,z2,z4,z5,z6]),(0,[z0,z155,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z469,z5,z6]),(0,[z0,z1,z497,z2,z4,z5,z6])],[(0,[z498,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z136]),(0,[z0,z499,z1,z2,z4,z5,z6]),(0,[z0,z1,z70,z340,z4,z5,z6])],[(0,[z0,z1,z2,z500,z4,z5,z6])]],
   [[(0,[z7,z109,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z133,z5,z261]),(0,[z0,z1,z501,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z502]),(0,[z0,z1,z2,z4,z5,z503,z6])],[(0,[z0,z504,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z223,z5,z6]),(0,[z0,z1,z2,z11,z4,z5,z6])],[(0,[z0,z1,z2,z505,z4,z5,z6])],[(0,[z0,z100,z1,z2,z4,z5,z43]),(0,[z0,z155,z61,z2,z4,z5,z6]),(0,[z506,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z70,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z26,z28]),(0,[z0,z507,z1,z2,z4,z5,z6])],[(0,[z7,z0,z49,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z508]),(0,[z0,z1,z509,z2,z4,z5,z6])],[(0,[z14,z29,z0,z1,z2,z4,z5]),(0,[z119,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z510,z5,z6]),(0,[z0,z113,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z11,z10,z5,z6]),(1,[z273,z0,z1,z4,z5,z26]),(0,[z0,z511,z1,z2,z4,z5,z26]),(0,[z37,z0,z1,z2,z4,z5,z28])],[(0,[z29,z0,z1,z2,z4,z12,z5]),(1,[z0,z1,z2,z4,z5,z317]),(0,[z0,z1,z2,z512,z4,z5,z6])],[(0,[z0,z1,z2,z4,z513,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z514,z5,z6]),(0,[z515,z0,z1,z2,z4,z5,z6]),(0,[z516,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z140,z5,z6]),(0,[z0,z1,z2,z4,z5,z517,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z7,z0,z1,z193,z2,z4,z5]),(0,[z0,z1,z518,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z88,z5,z26]),(0,[z0,z1,z24,z2,z4,z5,z43]),(0,[z0,z1,z2,z174,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z6,z126])],[(1,[z277,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z238,z2,z4,z5]),(0,[z519,z0,z1,z2,z4,z5,z6]),(0,[z37,z23,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z520,z5,z6]),(0,[z291,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z6]),(0,[z0,z1,z2,z4,z521,z5,z6]),(0,[z123,z0,z1,z2,z4,z5,z126])],[(0,[z522,z0,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z138]),(1,[z0,z1,z2,z4,z5,z141]),(0,[z0,z9,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z10,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z144,z43])],[(0,[z0,z1,z2,z4,z5,z523,z6]),(0,[z48,z7,z0,z1,z2,z4,z5]),(0,[z524,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z525,z2,z4,z5,z6]),(0,[z0,z1,z526,z2,z4,z5,z6]),(0,[z37,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z527,z6])],[(0,[z0,z113,z1,z2,z4,z22,z6]),(0,[z0,z1,z2,z4,z5,z22,z26]),(0,[z0,z1,z2,z4,z5,z528,z6]),(0,[z0,z1,z70,z2,z4,z5,z6])],[(1,[z189,z1,z193,z4,z5,z6]),(0,[z0,z1,z2,z4,z133,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z529]),(1,[z0,z1,z2,z4,z223,z5]),(0,[z0,z1,z2,z4,z116,z5,z6]),(0,[z0,z1,z2,z530,z4,z5,z6])],[(0,[z531,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z238,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z532]),(0,[z533,z0,z1,z2,z4,z5,z6]),(0,[z534,z0,z1,z2,z4,z5,z6]),(0,[z535,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z179])]],
   [[(0,[z109,z0,z100,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z536]),(0,[z214,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z44,z5,z26])],[(0,[z0,z1,z2,z4,z537,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z43]),(0,[z0,z538,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z539,z4,z5,z6]),(0,[z0,z49,z100,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z373,z6]),(0,[z0,z1,z2,z540,z4,z5,z6]),(0,[z0,z1,z541,z2,z4,z5,z6]),(0,[z186,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z542,z5,z6])],[(0,[z81,z7,z0,z1,z2,z4,z5]),(1,[z0,z155,z42,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z543]),(0,[z0,z1,z2,z4,z5,z18,z43]),(0,[z0,z544,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z25,z26]),(0,[z0,z1,z4,z5,z26,z6,z43]),(0,[z0,z1,z2,z174,z4,z5,z6])],[(0,[z0,z545,z1,z2,z4,z5,z6]),(0,[z14,z0,z113,z1,z2,z4,z6]),(0,[z7,z0,z1,z2,z4,z245,z5]),(0,[z273,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z27,z4,z5,z26])],[(0,[z0,z1,z2,z546,z4,z5,z6]),(0,[z547,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z548]),(0,[z273,z0,z1,z4,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z136,z6])],[(0,[z0,z1,z549,z2,z4,z5,z6]),(0,[z152,z29,z0,z1,z2,z4,z5]),(0,[z7,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z550,z2,z4,z5,z6]),(0,[z0,z1,z89,z2,z4,z5,z6])],[(0,[z48,z0,z1,z2,z120,z5,z6]),(0,[z0,z1,z2,z551,z4,z5,z6]),(0,[z50,z0,z1,z2,z120,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z552])]],
   [[(0,[z0,z1,z2,z4,z5,z553,z6]),(0,[z0,z554,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z555,z5,z6]),(0,[z0,z1,z275,z2,z4,z44,z6]),(0,[z0,z1,z2,z556,z4,z5,z6])],[(0,[z0,z1,z370,z2,z4,z5,z6]),(0,[z0,z1,z2,z557,z4,z5,z6]),(0,[z0,z1,z193,z2,z4,z5,z43]),(0,[z0,z1,z2,z120,z4,z467,z5]),(0,[z29,z0,z1,z2,z4,z5,z28]),(0,[z0,z155,z1,z2,z4,z5,z317]),(0,[z558,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z27,z4,z5]),(0,[z0,z1,z234,z2,z4,z5,z6]),(0,[z0,z1,z559,z2,z4,z5,z6]),(0,[z0,z1,z2,z560,z4,z5,z6])],[(0,[z48,z29,z0,z1,z2,z4,z5]),(0,[z111,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z561,z6]),(0,[z0,z1,z2,z4,z5,z6,z562]),(0,[z0,z1,z89,z2,z10,z5,z6]),(0,[z0,z1,z2,z4,z401,z5,z6]),(0,[z563,z0,z1,z2,z4,z5,z6])],[(0,[z48,z0,z1,z2,z4,z5,z43]),(0,[z50,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z564,z6]),(0,[z240,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z43,z126]),(0,[z0,z1,z2,z4,z565,z5,z6]),(0,[z0,z1,z2,z4,z566,z5,z6])],[(0,[z29,z0,z100,z1,z2,z4,z5]),(0,[z0,z1,z2,z120,z4,z5,z43]),(0,[z0,z567,z1,z2,z4,z5,z6])],[(0,[z92,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z5,z6]),(0,[z0,z568,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z4,z5,z15]),(0,[z0,z1,z2,z4,z5,z104,z15]),(0,[z209,z29,z0,z1,z2,z4,z5]),(0,[z123,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z569,z5,z6]),(0,[z0,z1,z103,z2,z4,z5,z26])],[(0,[z0,z1,z2,z4,z570,z5,z6]),(0,[z0,z1,z571,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z30]),(0,[z0,z1,z2,z4,z5,z572,z6]),(1,[z0,z1,z24,z4,z25,z6]),(0,[z0,z1,z2,z4,z573,z5,z6])],[(0,[z0,z100,z1,z2,z4,z5,z26]),(0,[z92,z189,z1,z2,z4,z5,z6]),(0,[z1,z2,z120,z4,z36,z5,z6]),(0,[z0,z1,z2,z4,z574,z5,z6]),(0,[z0,z1,z2,z575,z4,z5,z6]),(0,[z576,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z577,z5,z6])]],
   [[(0,[z0,z1,z578,z2,z4,z5,z6]),(0,[z0,z155,z1,z238,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z579,z6]),(0,[z580,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z206]),(0,[z581,z0,z1,z2,z4,z5,z6]),(0,[z582,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z583,z2,z4,z5,z6]),(0,[z0,z584,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z585,z5,z6]),(0,[z81,z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z586,z4,z5,z6]),(0,[z0,z113,z1,z2,z4,z5,z26]),(0,[z0,z587,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z416,z6]),(0,[z0,z1,z2,z4,z79,z5,z43])],[(0,[z0,z1,z2,z4,z588,z5,z6]),(0,[z29,z0,z1,z2,z4,z116,z5]),(0,[z0,z1,z2,z4,z589,z5,z6]),(1,[z0,z1,z2,z4,z5,z394]),(0,[z0,z1,z2,z4,z5,z6,z197])],[(0,[z0,z430,z1,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z590,z6]),(0,[z0,z125,z1,z47,z2,z4,z6]),(0,[z29,z0,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z4,z591,z5,z6]),(0,[z592,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z469,z5,z6]),(0,[z0,z1,z2,z4,z348,z5,z6]),(0,[z0,z1,z2,z4,z593,z5,z6])],[(0,[z0,z1,z2,z4,z5,z594,z6]),(0,[z0,z1,z2,z4,z5,z15,z6]),(0,[z0,z595,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z596,z4,z5,z6]),(0,[z597,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z17,z2,z4,z5,z6]),(0,[z0,z196,z1,z2,z4,z5,z416])],[(0,[z0,z1,z158,z47,z2,z5,z6]),(0,[z29,z0,z1,z2,z4,z5,z138]),(0,[z0,z598,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z599,z4,z5,z6]),(0,[z0,z1,z2,z139,z4,z5,z43]),(0,[z0,z1,z2,z4,z600,z5,z6]),(0,[z0,z1,z89,z2,z4,z5,z292]),(0,[z0,z1,z24,z2,z4,z5,z26])],[(0,[z48,z0,z294,z2,z4,z5,z6]),(0,[z0,z1,z601,z2,z4,z5,z6]),(0,[z0,z1,z602,z2,z4,z5,z6])],[(0,[z0,z1,z2,z120,z4,z5,z603]),(0,[z233,z29,z0,z1,z2,z4,z5]),(0,[z0,z604,z1,z2,z4,z5,z6]),(0,[z605,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z606,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z43,z548]),(0,[z0,z145,z1,z2,z4,z5,z26]),(0,[z607,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z608,z4,z5,z6]),(0,[z29,z0,z1,z24,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z609,z6])],[(0,[z0,z1,z2,z4,z610,z5,z6]),(0,[z0,z1,z611,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z612,z5,z6]),(0,[z0,z1,z2,z4,z613,z5,z6])],[(0,[z0,z1,z2,z4,z5,z614,z6]),(0,[z132,z1,z2,z4,z133,z5,z6]),(0,[z0,z1,z2,z4,z615,z5,z6]),(1,[z0,z1,z2,z4,z5,z176]),(0,[z0,z1,z2,z616,z4,z5,z6])],[(0,[z617,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z123,z29,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z4,z5,z561]),(0,[z0,z1,z2,z618,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z43])],[(0,[z129,z0,z1,z2,z4,z5,z6]),(0,[z0,z162,z1,z47,z2,z4,z6]),(0,[z0,z17,z1,z2,z4,z5,z126]),(0,[z0,z1,z2,z4,z5,z619,z6])],[(0,[z29,z0,z1,z70,z2,z4,z5]),(0,[z0,z1,z620,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z366]),(0,[z189,z0,z1,z2,z4,z5,z6]),(0,[z336,z0,z1,z2,z4,z5,z6]),(0,[z0,z621,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z622,z5,z6]),(0,[z0,z623,z1,z2,z4,z5,z6]),(0,[z624,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z625,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z626,z5,z6]),(1,[z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z627,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z151]),(0,[z0,z1,z628,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z629,z5,z6]),(0,[z132,z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z43,z30]),(0,[z0,z1,z238,z2,z4,z5,z141]),(0,[z0,z630,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z631,z5,z6]),(0,[z0,z1,z2,z632,z4,z5,z6]),(0,[z0,z1,z633,z2,z4,z5,z6])],[(0,[z152,z189,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z634,z4,z5,z6]),(0,[z0,z635,z1,z2,z4,z5,z6]),(0,[z23,z0,z2,z4,z5,z18,z6]),(0,[z0,z1,z10,z4,z44,z5,z6]),(0,[z0,z1,z2,z11,z4,z12,z6]),(0,[z636,z0,z1,z2,z4,z5,z6])],[(0,[z73,z0,z47,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z95,z5,z6]),(0,[z0,z1,z2,z4,z5,z43,z206]),(0,[z0,z1,z637,z2,z4,z5,z6])],[(0,[z0,z430,z1,z2,z4,z5,z6]),(0,[z189,z1,z193,z2,z4,z5,z6]),(1,[z0,z248,z2,z4,z5,z6]),(0,[z217,z0,z1,z2,z4,z36,z5]),(0,[z638,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z639,z4,z5,z6]),(0,[z0,z1,z70,z2,z4,z5,z303]),(0,[z123,z0,z1,z2,z4,z140,z6])],[(0,[z29,z0,z1,z2,z4,z5,z25]),(0,[z0,z1,z2,z640,z4,z5,z6])],[(0,[z0,z1,z193,z2,z4,z5,z26]),(0,[z29,z0,z1,z2,z641,z4,z5]),(1,[z0,z1,z2,z4,z5,z197]),(0,[z123,z0,z1,z2,z174,z4,z5])],[(0,[z73,z109,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z603]),(1,[z399,z0,z1,z2,z4,z5]),(0,[z642,z0,z1,z2,z4,z5,z6])],[(0,[z48,z0,z1,z2,z4,z5,z26]),(0,[z50,z0,z1,z2,z4,z5,z26]),(0,[z0,z643,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z644,z5,z6]),(0,[z0,z1,z2,z120,z4,z5,z26]),(1,[z14,z1,z2,z4,z15,z6]),(0,[z29,z0,z113,z1,z2,z4,z5]),(0,[z0,z1,z645,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z646,z6])],[(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z4,z95,z5]),(1,[z0,z1,z2,z4,z5,z446]),(0,[z0,z647,z1,z2,z4,z5,z6]),(0,[z0,z1,z114,z2,z4,z5,z462])],[(0,[z0,z155,z2,z42,z4,z5,z6]),(0,[z648,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z140,z5,z126])],[(0,[z109,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z467,z5]),(0,[z649,z0,z1,z2,z4,z5,z6]),(0,[z650,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z234,z4,z5,z6,z43]),(0,[z216,z0,z1,z2,z4,z5,z26])],[(0,[z651,z0,z1,z2,z4,z5,z6]),(0,[z230,z0,z1,z2,z4,z5,z6]),(0,[z29,z0,z1,z2,z42,z4,z5]),(0,[z0,z1,z24,z2,z11,z4,z6]),(0,[z0,z196,z1,z4,z116,z5,z6]),(0,[z0,z1,z2,z406,z4,z5,z6]),(0,[z652,z0,z1,z2,z4,z5,z6]),(0,[z123,z0,z1,z2,z174,z4,z6])],[(1,[z0,z1,z2,z4,z5,z239]),(1,[z29,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z653,z4,z5,z6]),(0,[z0,z49,z1,z2,z4,z5,z6]),(0,[z0,z1,z114,z10,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z43,z43]),(0,[z0,z1,z2,z4,z79,z5,z26]),(0,[z0,z1,z70,z2,z4,z12,z6])],[(0,[z0,z1,z654,z2,z4,z5,z6]),(0,[z0,z1,z2,z655,z4,z5,z6]),(0,[z0,z1,z2,z4,z116,z12,z6]),(1,[z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z412,z6])],[(0,[z92,z0,z1,z193,z4,z5,z6]),(0,[z0,z1,z656,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z657,z5,z6]),(0,[z0,z113,z2,z4,z5,z22,z6]),(1,[z0,z1,z4,z5,z26,z43])]],
   [[(0,[z0,z1,z2,z4,z5,z658,z6]),(0,[z0,z1,z2,z4,z5,z659,z6]),(0,[z660,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z661,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z25,z136,z6]),(0,[z0,z196,z1,z2,z4,z116,z6])],[(0,[z0,z100,z1,z2,z4,z5,z97]),(0,[z0,z1,z2,z139,z4,z5,z26])],[(0,[z0,z1,z47,z2,z4,z5,z43]),(0,[z0,z1,z2,z662,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z663,z6]),(0,[z0,z1,z2,z283,z4,z5,z6])],[(0,[z0,z664,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z261]),(0,[z29,z0,z1,z234,z2,z4,z5]),(0,[z0,z61,z1,z42,z4,z5,z6]),(0,[z0,z1,z665,z2,z4,z5,z6])],[(0,[z7,z0,z155,z1,z2,z4,z5]),(0,[z0,z9,z2,z4,z95,z5,z6])],[(0,[z132,z0,z1,z2,z4,z15,z6]),(0,[z0,z1,z114,z4,z5,z25,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z100,z1,z47,z2,z4,z5,z6]),(0,[z0,z1,z666,z2,z4,z5,z6]),(0,[z667,z0,z1,z2,z4,z5,z6]),(0,[z668,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z669,z6]),(0,[z0,z1,z238,z2,z4,z5,z394]),(0,[z0,z1,z2,z4,z5,z670,z6]),(0,[z0,z1,z671,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z672,z6]),(0,[z0,z1,z2,z4,z79,z5,z6])]],
   [[(0,[z189,z0,z155,z1,z4,z5,z6]),(0,[z0,z1,z2,z673,z4,z5,z6]),(0,[z0,z1,z2,z149,z4,z133,z5]),(0,[z0,z1,z2,z641,z4,z5,z6]),(0,[z362,z7,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z674,z6]),(0,[z0,z196,z1,z4,z44,z5,z6]),(0,[z675,z0,z1,z2,z4,z5,z6]),(0,[z676,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z677,z6])],[(1,[z0,z294,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z603]),(0,[z14,z0,z1,z2,z4,z5,z43]),(0,[z29,z0,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z27,z4,z5]),(0,[z0,z1,z678,z2,z4,z5,z6]),(0,[z679,z0,z1,z2,z4,z5,z6]),(0,[z0,z9,z113,z2,z4,z5,z6])],[(0,[z0,z680,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z681,z4,z5,z6]),(0,[z29,z0,z1,z379,z2,z4,z5]),(0,[z0,z682,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z683]),(0,[z0,z1,z2,z684,z4,z5,z6]),(0,[z0,z1,z685,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z290]),(0,[z0,z196,z1,z70,z2,z4,z6])],[(0,[z132,z0,z1,z2,z4,z5,z26]),(0,[z0,z155,z1,z2,z4,z5,z446])],[(0,[z29,z0,z61,z1,z2,z4,z5]),(0,[z686,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z687,z6]),(0,[z29,z0,z1,z2,z59,z4,z5]),(0,[z0,z1,z2,z4,z688,z5,z6]),(0,[z0,z17,z1,z2,z4,z5,z43]),(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z364,z6]),(0,[z0,z1,z2,z4,z5,z26,z356]),(0,[z0,z1,z2,z690,z4,z5,z6])],[(0,[z0,z1,z2,z174,z4,z5,z28])]],
   [[(0,[z189,z0,z1,z193,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z691,z6]),(0,[z692,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z693,z2,z4,z5,z6])],[(1,[z299,z0,z1,z2,z4,z5]),(0,[z1,z2,z4,z133,z5,z15,z6]),(0,[z694,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z139,z4,z88,z5,z6]),(0,[z0,z1,z2,z695,z4,z5,z6])],[(0,[z0,z1,z2,z4,z696,z5,z6]),(0,[z0,z1,z2,z4,z697,z5,z6]),(1,[z50,z1,z2,z120,z5,z6]),(0,[z29,z0,z1,z2,z4,z44,z5]),(0,[z29,z0,z1,z2,z4,z5,z126]),(0,[z0,z1,z2,z4,z5,z26,z138]),(0,[z0,z511,z1,z2,z4,z5,z6]),(0,[z0,z698,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z287,z26])],[(0,[z48,z0,z248,z2,z4,z5,z6])],[(0,[z0,z1,z2,z699,z4,z5,z6]),(0,[z0,z1,z2,z4,z700,z5,z6]),(0,[z7,z0,z1,z2,z4,z12,z5]),(0,[z101,z0,z49,z2,z4,z5,z6])],[(0,[z73,z7,z0,z1,z2,z4,z5]),(0,[z0,z701,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z702,z6]),(0,[z0,z1,z703,z2,z4,z5,z6]),(0,[z704,z0,z1,z2,z4,z5,z6]),(0,[z7,z29,z1,z2,z4,z5,z6]),(0,[z398,z7,z0,z1,z2,z4,z5]),(1,[z0,z1,z340,z4,z5,z6]),(0,[z0,z1,z705,z2,z4,z5,z6])],[(0,[z29,z0,z1,z2,z4,z79,z5]),(0,[z0,z1,z2,z4,z88,z5,z6]),(0,[z0,z1,z2,z4,z140,z6,z126])],[(1,[z56,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z149,z4,z5]),(0,[z399,z0,z1,z2,z4,z88,z5]),(0,[z0,z17,z1,z2,z174,z4,z5]),(0,[z0,z1,z2,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z48,z1,z2,z36,z5,z43]),(0,[z0,z1,z705,z4,z5,z26]),(0,[z0,z1,z2,z4,z707,z6])],[(0,[z299,z0,z298,z1,z4,z5]),(0,[z92,z29,z1,z59,z4,z5]),(0,[z29,z0,z1,z708,z4,z5]),(0,[z0,z1,z2,z709,z5,z6]),(0,[z1,z2,z4,z5,z710,z43]),(0,[z37,z0,z1,z2,z227,z5])],[(0,[z0,z248,z2,z4,z5,z6]),(0,[z0,z1,z711,z4,z5,z6]),(0,[z0,z125,z1,z2,z4,z26]),(0,[z0,z1,z2,z712,z4,z126])],[(0,[z73,z299,z47,z2,z4,z5]),(0,[z0,z1,z2,z4,z713,z5]),(0,[z29,z0,z248,z2,z4,z5]),(0,[z29,z0,z1,z2,z4,z714]),(0,[z0,z1,z2,z4,z5,z715])],[(0,[z0,z1,z2,z4,z5,z716]),(0,[z0,z1,z717,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z718]),(0,[z132,z1,z2,z4,z133,z43]),(0,[z29,z1,z2,z4,z5,z321]),(0,[z0,z1,z2,z4,z5,z719]),(0,[z0,z1,z114,z10,z5,z26]),(0,[z0,z1,z2,z4,z5,z197]),(0,[z37,z0,z1,z2,z720,z5])],[(0,[z0,z721,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z722]),(0,[z0,z1,z2,z723,z4,z5]),(0,[z0,z1,z724,z4,z5,z6]),(0,[z0,z155,z725,z4,z5,z6])],[(0,[z0,z1,z726,z2,z4,z6]),(0,[z178,z0,z1,z58,z4,z5]),(1,[z1,z2,z4,z727,z6]),(0,[z132,z1,z2,z149,z4,z133]),(0,[z132,z698,z1,z2,z4,z6]),(0,[z0,z1,z728,z2,z4,z5])],[(0,[z0,z298,z1,z4,z5,z43]),(0,[z0,z729,z2,z4,z5,z6]),(0,[z0,z730,z2,z4,z5,z6]),(0,[z29,z0,z9,z2,z4,z95]),(0,[z731,z0,z1,z2,z4,z5]),(0,[z0,z1,z275,z340,z4,z6]),(0,[z0,z1,z2,z4,z5,z732]),(0,[z0,z196,z1,z4,z116,z197])]],
   [[(0,[z73,z7,z47,z2,z4,z5]),(0,[z109,z100,z2,z4,z5,z43]),(0,[z0,z733,z2,z4,z5,z6]),(0,[z29,z0,z1,z734,z4,z5]),(0,[z7,z148,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z735,z5])],[(0,[z0,z162,z1,z2,z4,z26]),(0,[z0,z736,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z737]),(0,[z0,z738,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z739]),(0,[z152,z189,z1,z193,z4,z5]),(0,[z0,z1,z2,z4,z740,z6]),(0,[z0,z1,z2,z4,z140,z195]),(0,[z7,z0,z1,z2,z253,z4]),(0,[z0,z725,z42,z4,z5,z6]),(0,[z0,z17,z2,z346,z4,z5])],[(0,[z29,z0,z1,z158,z2,z5]),(0,[z189,z0,z1,z137,z4,z5]),(0,[z48,z294,z2,z36,z5,z6]),(0,[z37,z0,z1,z2,z483,z5]),(0,[z0,z1,z2,z204,z5,z176])],[(0,[z0,z1,z2,z4,z741,z6]),(0,[z73,z47,z2,z4,z5,z43]),(0,[z0,z125,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z239]),(0,[z0,z155,z438,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z742]),(0,[z0,z1,z2,z4,z5,z743]),(0,[z101,z0,z2,z88,z5,z26]),(0,[z0,z1,z2,z4,z5,z744]),(0,[z0,z1,z2,z745,z4,z5]),(0,[z0,z1,z4,z5,z463,z26])],[(0,[z0,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z746,z5]),(0,[z29,z191,z1,z2,z4,z5]),(0,[z0,z9,z2,z4,z95,z26]),(0,[z0,z1,z275,z2,z4,z43]),(0,[z0,z1,z2,z406,z5,z28]),(0,[z0,z1,z2,z4,z5,z747])],[(0,[z0,z1,z2,z4,z5,z748]),(0,[z7,z0,z1,z2,z4,z364]),(0,[z0,z1,z4,z5,z26,z43]),(0,[z0,z1,z2,z4,z5,z749]),(0,[z750,z0,z1,z2,z4,z5])],[(0,[z216,z1,z2,z4,z5,z138]),(0,[z0,z1,z2,z4,z5,z751]),(0,[z0,z1,z89,z275,z44,z6]),(0,[z0,z1,z4,z469,z25,z6])]],
   [[(0,[z56,z0,z125,z1,z2,z6]),(0,[z83,z0,z1,z2,z4,z561]),(0,[z0,z1,z2,z253,z4,z26]),(0,[z0,z1,z275,z2,z4,z752]),(0,[z0,z1,z2,z4,z5,z752]),(0,[z0,z196,z1,z4,z116,z43])],[(0,[z299,z0,z125,z1,z2,z4]),(0,[z186,z1,z2,z59,z4,z5]),(0,[z0,z1,z2,z753,z5,z6]),(0,[z0,z1,z754,z2,z4,z5]),(0,[z755,z0,z1,z2,z4,z5]),(1,[z0,z1,z756,z5,z6]),(0,[z0,z1,z2,z757,z5,z43]),(0,[z0,z1,z2,z712,z4,z140])],[(0,[z0,z758,z2,z4,z5,z6]),(0,[z1,z2,z4,z727,z5,z6])],[(0,[z759,z0,z1,z2,z4,z5]),(0,[z0,z196,z1,z275,z4,z6])],[(0,[z0,z760,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z761]),(0,[z1,z2,z4,z753,z5,z6]),(0,[z0,z1,z2,z4,z5,z762]),(0,[z0,z1,z2,z763,z5,z6]),(0,[z0,z1,z2,z405,z12,z6])],[(0,[z0,z298,z1,z4,z5,z764]),(0,[z92,z1,z765,z4,z5,z6]),(0,[z0,z1,z2,z137,z4,z5]),(0,[z7,z0,z766,z2,z4,z5]),(0,[z0,z1,z2,z767,z4,z5]),(0,[z0,z2,z4,z768,z5,z6]),(0,[z0,z1,z24,z340,z4,z6]),(0,[z0,z1,z2,z4,z5,z769]),(0,[z0,z1,z2,z770,z4,z26])],[(0,[z0,z1,z2,z4,z5,z771]),(0,[z0,z1,z772,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z603]),(0,[z29,z0,z1,z2,z253,z4]),(0,[z0,z1,z2,z4,z773,z6])],[(0,[z0,z1,z2,z4,z5,z774]),(0,[z0,z49,z518,z2,z5,z6]),(0,[z1,z2,z120,z753,z5,z6]),(0,[z132,z1,z2,z4,z727,z6]),(0,[z0,z2,z725,z4,z5,z6]),(0,[z775,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z776]),(0,[z0,z1,z2,z4,z427,z126])],[(0,[z0,z1,z708,z4,z5,z6]),(0,[z0,z1,z2,z777,z5,z6])],[(0,[z778,z0,z1,z2,z4,z5]),(0,[z48,z217,z1,z2,z36,z5]),(0,[z779,z0,z1,z2,z4,z5]),(0,[z0,z1,z780,z2,z4,z6]),(0,[z0,z1,z781,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z764]),(0,[z0,z1,z2,z4,z782,z6]),(0,[z181,z92,z1,z59,z4,z5]),(1,[z1,z2,z753,z5,z6]),(0,[z48,z1,z2,z36,z5,z26]),(0,[z132,z1,z2,z4,z133,z261]),(0,[z29,z0,z1,z2,z4,z364]),(0,[z0,z1,z2,z4,z783,z5])],[(0,[z0,z1,z2,z4,z784,z5]),(0,[z785,z0,z1,z2,z4,z5]),(0,[z0,z1,z275,z2,z469,z6]),(0,[z0,z1,z2,z720,z5,z6])],[(0,[z0,z786,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z26,z486]),(0,[z0,z1,z2,z340,z136,z6])],[(0,[z299,z0,z1,z158,z2,z5]),(0,[z0,z238,z725,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z787]),(0,[z0,z1,z2,z204,z5,z43]),(0,[z0,z1,z2,z788,z4,z5]),(0,[z0,z1,z2,z4,z789,z26])]],
   [[(0,[z189,z1,z193,z4,z5,z371]),(0,[z0,z1,z2,z4,z790,z5]),(0,[z132,z1,z2,z4,z133,z26]),(0,[z0,z1,z58,z4,z5,z43]),(0,[z0,z1,z4,z5,z791,z43])],[(0,[z0,z17,z57,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z792]),(0,[z0,z1,z756,z44,z5,z6]),(0,[z0,z1,z70,z2,z136,z6])],[(0,[z7,z0,z298,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z793]),(0,[z90,z100,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z794]),(0,[z0,z1,z2,z4,z795,z5]),(0,[z796,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z797,z6]),(1,[z0,z1,z4,z798,z6])],[(0,[z0,z298,z1,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z799]),(0,[z0,z1,z4,z5,z800,z6]),(0,[z0,z1,z2,z4,z5,z801]),(0,[z0,z1,z114,z4,z364,z6]),(0,[z0,z1,z2,z4,z5,z802]),(0,[z0,z1,z559,z10,z5,z6])],[(0,[z0,z1,z2,z4,z5,z803]),(0,[z109,z100,z2,z4,z5,z26]),(0,[z186,z109,z1,z2,z4,z5]),(0,[z0,z804,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z805]),(0,[z29,z0,z733,z2,z4,z5]),(0,[z0,z1,z2,z806,z5,z6]),(0,[z0,z1,z340,z4,z5,z6]),(0,[z0,z1,z807,z4,z5,z6])],[(0,[z101,z0,z294,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z261]),(0,[z0,z1,z137,z4,z116,z5])],[(0,[z56,z0,z1,z2,z5,z6]),(0,[z0,z1,z808,z2,z4,z5]),(0,[z0,z1,z809,z2,z4,z5]),(0,[z178,z186,z1,z2,z4,z5]),(0,[z0,z1,z2,z149,z4,z5]),(0,[z0,z345,z2,z4,z5,z206]),(0,[z0,z1,z2,z4,z222,z6]),(0,[z0,z1,z89,z44,z5,z43]),(0,[z0,z1,z24,z469,z25,z6]),(0,[z0,z1,z2,z4,z348,z126])],[(0,[z152,z0,z1,z2,z4,z789]),(0,[z0,z1,z2,z4,z5,z810]),(0,[z811,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z812,z26]),(0,[z0,z1,z2,z11,z12,z6])]],
   [[(0,[z73,z47,z2,z4,z5,z26]),(0,[z813,z0,z1,z2,z4,z5]),(0,[z1,z2,z753,z36,z5,z6]),(0,[z273,z0,z1,z58,z4,z5]),(0,[z0,z1,z2,z44,z364,z6]),(0,[z273,z0,z1,z4,z5,z791])],[(0,[z0,z1,z2,z4,z5,z26]),(0,[z0,z1,z2,z4,z789,z6]),(0,[z50,z1,z2,z753,z5,z6]),(0,[z0,z1,z2,z4,z5,z814]),(0,[z277,z14,z1,z2,z4,z15]),(0,[z0,z1,z110,z4,z5,z43]),(0,[z29,z411,z1,z2,z4,z5]),(0,[z29,z1,z2,z556,z4,z5]),(0,[z0,z1,z815,z2,z4,z5]),(0,[z0,z1,z2,z816,z4,z5]),(0,[z0,z1,z275,z2,z4,z26]),(0,[z0,z196,z1,z4,z396,z6])],[(0,[z0,z1,z2,z817,z5,z6]),(0,[z0,z1,z818,z4,z5,z6]),(0,[z0,z17,z2,z4,z577,z5]),(0,[z0,z1,z135,z4,z5,z819]),(0,[z0,z1,z2,z4,z449,z126])],[(0,[z73,z125,z47,z2,z4,z6]),(0,[z0,z162,z1,z370,z2,z4]),(0,[z0,z1,z2,z34,z4,z5]),(0,[z0,z17,z2,z4,z5,z206])],[(0,[z0,z1,z2,z820,z5,z6]),(0,[z0,z766,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z821]),(0,[z0,z196,z1,z4,z116,z26]),(0,[z216,z1,z2,z4,z5,z373]),(0,[z0,z1,z2,z4,z822,z5])],[(0,[z0,z1,z2,z4,z5,z823]),(0,[z181,z0,z1,z2,z4,z5]),(0,[z29,z246,z1,z2,z4,z5]),(0,[z178,z0,z1,z8,z4,z5]),(0,[z0,z1,z2,z4,z5,z290])],[(0,[z0,z1,z2,z824,z4,z5]),(0,[z0,z825,z2,z4,z5,z6]),(0,[z29,z1,z2,z505,z4,z5]),(0,[z123,z0,z1,z2,z4,z561]),(0,[z0,z1,z2,z826,z5,z43])],[(0,[z0,z2,z4,z827,z5,z6]),(0,[z0,z1,z2,z27,z150,z5]),(0,[z828,z0,z1,z2,z4,z5])]],
   [[(0,[z29,z0,z298,z1,z4,z5]),(0,[z0,z1,z829,z4,z5,z6])],[(0,[z178,z189,z1,z193,z4,z5]),(0,[z209,z0,z1,z2,z150,z5]),(0,[z0,z1,z2,z4,z830,z5]),(0,[z0,z155,z42,z4,z5,z446]),(0,[z831,z0,z1,z2,z4,z5]),(0,[z0,z1,z832,z4,z5,z6])],[(0,[z0,z1,z2,z4,z833,z6]),(0,[z186,z1,z2,z120,z4,z5]),(0,[z0,z1,z2,z834,z4,z6]),(0,[z835,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z469,z5,z176]),(0,[z0,z1,z380,z4,z5,z43])],[(0,[z56,z0,z49,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z836]),(0,[z837,z0,z1,z2,z4,z5]),(0,[z0,z838,z2,z4,z5,z43]),(0,[z37,z0,z1,z2,z79,z5])],[(0,[z0,z1,z2,z4,z714,z6]),(0,[z7,z0,z294,z2,z4,z5]),(0,[z29,z0,z1,z2,z839,z5]),(0,[z0,z1,z2,z4,z5,z840]),(0,[z0,z1,z2,z11,z448,z6]),(0,[z0,z1,z2,z4,z5,z841])],[(0,[z0,z1,z2,z4,z5,z842]),(0,[z0,z1,z2,z843,z5,z6]),(0,[z0,z2,z4,z5,z844,z43])],[(0,[z0,z845,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z147,z43]),(0,[z0,z61,z238,z4,z5,z43]),(0,[z0,z1,z525,z4,z5,z43]),(0,[z0,z1,z340,z4,z5,z71])],[(0,[z92,z330,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z846])]],
   [[(0,[z216,z1,z2,z59,z4,z5]),(0,[z189,z635,z1,z4,z5,z6]),(0,[z48,z248,z2,z36,z5,z6]),(0,[z29,z1,z2,z4,z5,z38]),(0,[z23,z0,z2,z4,z5,z847]),(0,[z0,z1,z72,z44,z5,z6]),(0,[z0,z511,z2,z4,z5,z423]),(1,[z0,z1,z2,z720,z5])],[(0,[z7,z56,z0,z1,z2,z5]),(0,[z0,z848,z2,z4,z5,z6]),(0,[z0,z849,z2,z4,z5,z6]),(0,[z0,z1,z238,z137,z4,z5]),(0,[z129,z0,z358,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z173]),(0,[z850,z1,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z851]),(0,[z852,z0,z1,z2,z4,z5])],[(0,[z109,z100,z2,z4,z5,z366]),(0,[z1,z2,z4,z5,z853,z30]),(0,[z1,z2,z4,z5,z854,z6]),(0,[z0,z1,z2,z204,z5,z26]),(0,[z0,z1,z135,z4,z5,z43])],[(0,[z0,z430,z1,z158,z5,z6]),(0,[z0,z9,z2,z4,z768,z6]),(0,[z855,z0,z1,z2,z4,z5])],[(0,[z0,z1,z856,z2,z4,z5]),(0,[z857,z1,z2,z4,z5,z6]),(0,[z0,z1,z497,z44,z5,z6])],[(0,[z0,z1,z2,z858,z5,z6]),(0,[z0,z1,z4,z859,z5,z6]),(0,[z0,z1,z2,z4,z860,z6]),(0,[z0,z1,z861,z2,z4,z6])],[(0,[z178,z0,z862,z2,z4,z5]),(0,[z0,z1,z2,z4,z35,z5]),(0,[z0,z1,z2,z4,z863,z5]),(0,[z0,z1,z137,z42,z4,z5]),(0,[z0,z1,z2,z4,z5,z864]),(0,[z0,z1,z2,z4,z5,z865]),(0,[z0,z1,z89,z44,z222,z6]),(0,[z0,z1,z114,z616,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z866]),(0,[z0,z1,z867,z4,z5,z6]),(0,[z0,z298,z1,z158,z5,z6]),(0,[z29,z0,z1,z2,z4,z740]),(0,[z154,z0,z1,z2,z641,z5]),(0,[z0,z868,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z869])],[(0,[z0,z1,z2,z4,z5,z870]),(0,[z0,z1,z2,z4,z5,z871]),(0,[z0,z872,z1,z2,z4,z5]),(0,[z873,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z874]),(0,[z0,z1,z2,z875,z4,z5])],[(0,[z0,z1,z158,z370,z2,z5]),(0,[z0,z1,z2,z4,z5,z876]),(0,[z0,z1,z2,z4,z5,z877]),(0,[z29,z0,z294,z2,z4,z5]),(0,[z7,z0,z113,z2,z4,z22]),(0,[z0,z1,z655,z4,z5,z43]),(0,[z0,z1,z89,z44,z5,z26])],[(0,[z0,z1,z2,z4,z5,z878]),(0,[z0,z49,z294,z2,z5,z6]),(0,[z0,z879,z2,z4,z5,z6]),(0,[z880,z0,z1,z2,z4,z5]),(0,[z29,z1,z2,z4,z118,z5]),(0,[z7,z650,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z881])],[(0,[z1,z765,z59,z4,z5,z6]),(0,[z882,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z883,z5]),(0,[z29,z0,z1,z884,z4,z5]),(0,[z7,z0,z61,z238,z4,z5]),(0,[z0,z1,z72,z4,z25,z6])],[(0,[z0,z1,z2,z4,z885,z5]),(0,[z0,z1,z2,z4,z886,z6]),(0,[z0,z1,z756,z4,z5,z6])],[(0,[z0,z430,z1,z4,z5,z43]),(0,[z109,z100,z2,z4,z5,z97]),(0,[z0,z887,z2,z4,z5,z6]),(0,[z0,z1,z51,z4,z5,z43]),(0,[z0,z1,z2,z469,z5,z43]),(0,[z0,z888,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z140,z126])],[(0,[z0,z889,z1,z4,z5,z6]),(0,[z0,z1,z890,z2,z4,z5]),(0,[z0,z891,z1,z2,z4,z5])]],
   [[(0,[z92,z1,z59,z4,z5,z127]),(0,[z0,z1,z2,z892,z4,z5]),(0,[z0,z1,z2,z641,z79,z5]),(0,[z0,z1,z2,z4,z5,z853])],[(0,[z893,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z894]),(0,[z895,z0,z1,z2,z4,z5]),(0,[z214,z0,z1,z2,z245,z5]),(0,[z896,z0,z1,z2,z4,z5]),(0,[z0,z113,z2,z4,z22,z6]),(0,[z0,z85,z2,z4,z5,z269]),(0,[z0,z1,z2,z4,z5,z897])],[(0,[z73,z898,z2,z4,z5,z6]),(0,[z56,z0,z298,z1,z5,z6]),(0,[z0,z1,z2,z4,z5,z899]),(0,[z0,z1,z900,z4,z5,z6]),(0,[z901,z0,z1,z2,z4,z5]),(0,[z0,z1,z340,z4,z5,z303]),(0,[z902,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z97])],[(0,[z186,z1,z47,z2,z4,z5]),(0,[z0,z862,z2,z4,z5,z6]),(0,[z0,z1,z673,z4,z5,z43]),(0,[z7,z0,z1,z340,z4,z5]),(0,[z130,z0,z1,z4,z5,z26]),(0,[z0,z1,z2,z4,z364,z6]),(0,[z0,z1,z4,z5,z677,z43]),(0,[z0,z1,z340,z4,z5,z903])],[(0,[z0,z1,z2,z4,z5,z904]),(0,[z0,z1,z2,z4,z5,z905]),(0,[z0,z1,z2,z906,z4,z6]),(0,[z29,z1,z319,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z907])],[(0,[z0,z1,z158,z2,z5,z43]),(0,[z0,z1,z2,z4,z5,z908]),(0,[z0,z1,z2,z4,z5,z909]),(0,[z7,z14,z1,z2,z4,z15]),(0,[z0,z1,z2,z4,z5,z910])],[(0,[z186,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z911]),(0,[z0,z1,z2,z4,z5,z912]),(0,[z0,z1,z2,z4,z913,z6]),(0,[z0,z2,z4,z5,z914,z43])]],
   [[(0,[z0,z1,z2,z4,z5,z915]),(0,[z0,z1,z2,z4,z5,z286]),(0,[z0,z1,z146,z4,z5,z43]),(0,[z0,z1,z4,z5,z916,z6]),(0,[z0,z1,z2,z4,z5,z917]),(0,[z29,z0,z113,z2,z4,z22]),(0,[z0,z1,z918,z4,z5,z6]),(0,[z0,z1,z2,z10,z364,z6])],[(0,[z152,z0,z1,z2,z4,z5]),(0,[z29,z0,z1,z2,z4,z812]),(0,[z336,z0,z1,z2,z78,z5]),(0,[z0,z1,z114,z10,z5,z6]),(0,[z919,z0,z1,z2,z4,z5]),(0,[z0,z1,z70,z2,z707,z6])],[(0,[z0,z1,z2,z920,z5,z6]),(0,[z0,z1,z2,z4,z5,z921]),(0,[z29,z0,z61,z238,z4,z5]),(0,[z922,z0,z1,z2,z4,z5]),(0,[z0,z61,z238,z4,z5,z26]),(0,[z0,z1,z2,z406,z5,z548]),(0,[z0,z1,z690,z4,z5,z43])],[(0,[z0,z1,z2,z839,z5,z6]),(1,[z1,z2,z4,z5,z853]),(0,[z0,z1,z89,z253,z44,z6]),(0,[z0,z1,z923,z2,z4,z5])],[(0,[z0,z9,z2,z4,z95,z290]),(0,[z0,z1,z340,z4,z12,z6])],[(0,[z0,z1,z2,z924,z4,z6]),(0,[z0,z1,z2,z4,z5,z925]),(0,[z0,z1,z2,z4,z5,z926]),(0,[z0,z1,z2,z4,z5,z927]),(0,[z0,z1,z137,z4,z44,z5]),(0,[z928,z0,z1,z2,z4,z5])],[(0,[z0,z162,z1,z2,z4,z6]),(0,[z0,z1,z725,z4,z5,z6]),(0,[z929,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z756,z5,z6])],[(0,[z0,z1,z2,z4,z5,z930]),(0,[z0,z1,z135,z4,z5,z26])]],
   [[(0,[z0,z1,z765,z4,z5,z6]),(0,[z0,z931,z1,z2,z4,z5]),(0,[z217,z0,z1,z2,z4,z5]),(0,[z932,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z933]),(0,[z101,z0,z2,z88,z5,z6]),(0,[z0,z1,z2,z720,z5,z28])],[(0,[z29,z0,z1,z340,z4,z5]),(0,[z0,z9,z2,z4,z95,z6])],[(0,[z299,z56,z0,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z934]),(0,[z0,z1,z2,z174,z4,z94]),(0,[z23,z0,z358,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z935]),(0,[z0,z1,z4,z5,z706,z43]),(0,[z0,z1,z2,z4,z936,z5])],[(0,[z56,z0,z294,z2,z5,z6]),(0,[z0,z2,z4,z937,z5,z6]),(0,[z0,z61,z725,z4,z5,z6]),(0,[z1,z2,z4,z5,z938,z6]),(0,[z0,z1,z2,z200,z5,z356])],[(0,[z1,z193,z765,z4,z5,z6]),(0,[z7,z444,z1,z2,z4,z5]),(0,[z7,z0,z1,z275,z2,z4]),(0,[z0,z1,z2,z253,z4,z6])],[(0,[z0,z1,z2,z4,z5,z939]),(0,[z940,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z108,z201])]],
   [[(0,[z941,z0,z1,z2,z4,z5]),(0,[z0,z942,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z943]),(0,[z0,z1,z2,z4,z5,z944]),(0,[z0,z1,z2,z4,z945,z6])],[(0,[z0,z1,z2,z4,z946,z6]),(0,[z29,z0,z1,z947,z4,z5]),(0,[z0,z196,z1,z4,z798,z6]),(0,[z0,z1,z247,z2,z432,z4])],[(0,[z0,z430,z1,z4,z5,z26]),(0,[z0,z1,z4,z5,z948,z6]),(0,[z0,z1,z2,z4,z5,z949]),(0,[z7,z0,z1,z2,z469,z5]),(0,[z950,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z469,z5,z26]),(0,[z0,z1,z135,z70,z136,z6])],[(1,[z1,z765,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z951]),(1,[z0,z725,z4,z5,z6]),(0,[z0,z1,z2,z770,z4,z6]),(0,[z0,z1,z952,z4,z5,z6]),(0,[z23,z0,z2,z4,z5,z527]),(0,[z0,z1,z2,z953,z4,z43])],[(0,[z7,z1,z2,z4,z5,z853]),(0,[z0,z1,z2,z4,z5,z954]),(0,[z0,z2,z4,z95,z768,z6])],[(0,[z0,z1,z2,z4,z5,z955]),(0,[z0,z1,z89,z44,z364,z6]),(0,[z0,z1,z956,z2,z4,z5])],[(0,[z7,z472,z1,z2,z4,z5]),(0,[z957,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z958,z4,z6]),(0,[z0,z1,z2,z959,z4,z5]),(0,[z7,z29,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z4,z222]),(0,[z960,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z961,z6]),(0,[z0,z1,z2,z4,z798,z6])]],
   [[(0,[z0,z1,z2,z962,z5,z6]),(0,[z0,z1,z963,z2,z4,z5])],[(0,[z56,z29,z0,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z964]),(0,[z48,z1,z2,z36,z5,z6]),(0,[z23,z0,z2,z4,z5,z18]),(0,[z638,z0,z1,z2,z136,z6]),(0,[z965,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z966,z4,z5]),(0,[z73,z29,z47,z2,z4,z5]),(0,[z0,z1,z158,z2,z5,z26]),(0,[z119,z0,z57,z2,z4,z5]),(0,[z0,z2,z967,z4,z5,z6]),(0,[z1,z2,z4,z5,z710,z6]),(0,[z0,z1,z234,z4,z5,z791])],[(0,[z0,z1,z2,z968,z5,z6]),(0,[z0,z1,z87,z4,z5,z43]),(0,[z29,z0,z1,z275,z2,z4]),(0,[z478,z0,z1,z44,z5,z6]),(0,[z0,z1,z2,z4,z5,z969])],[(0,[z0,z294,z2,z4,z5,z43]),(0,[z7,z1,z2,z4,z5,z461]),(0,[z0,z1,z4,z116,z798,z6])],[(0,[z0,z1,z2,z4,z5,z970]),(0,[z132,z1,z2,z4,z133,z6]),(0,[z186,z1,z2,z4,z5,z30]),(0,[z0,z196,z1,z11,z44,z6]),(0,[z0,z1,z2,z384,z5,z28])],[(0,[z132,z29,z1,z2,z4,z133]),(0,[z0,z1,z235,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z971])],[(0,[z0,z1,z2,z972,z5,z6]),(0,[z7,z0,z973,z2,z4,z5]),(0,[z974,z0,z1,z2,z4,z5]),(0,[z975,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z976])]],
   [[(0,[z0,z298,z1,z4,z5,z6]),(0,[z29,z0,z1,z2,z469,z5]),(0,[z0,z1,z2,z4,z65,z126]),(0,[z0,z1,z44,z25,z136,z6]),(0,[z0,z1,z24,z4,z25,z176])],[(0,[z109,z100,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z977,z6]),(0,[z978,z0,z1,z2,z5,z6]),(0,[z92,z0,z1,z58,z4,z5]),(0,[z979,z1,z2,z4,z5,z6]),(0,[z0,z1,z103,z2,z79,z5])],[(0,[z0,z1,z2,z4,z5,z980]),(0,[z50,z1,z2,z120,z467,z5]),(0,[z186,z1,z2,z4,z133,z5]),(0,[z29,z1,z2,z4,z5,z853]),(0,[z0,z1,z2,z4,z5,z981])],[(0,[z0,z1,z2,z4,z5,z982]),(0,[z983,z0,z1,z2,z4,z5])],[(0,[z0,z1,z984,z4,z5,z6]),(0,[z0,z1,z4,z985,z5,z6]),(0,[z0,z1,z2,z4,z5,z986]),(0,[z0,z1,z2,z4,z812,z6]),(0,[z7,z189,z1,z193,z4,z5]),(0,[z189,z1,z193,z4,z5,z43]),(0,[z0,z1,z2,z987,z4,z5]),(0,[z0,z1,z70,z2,z469,z6]),(0,[z0,z1,z2,z988,z4,z5])],[(0,[z73,z47,z2,z4,z5,z6]),(0,[z73,z162,z47,z2,z4,z6]),(0,[z0,z1,z989,z2,z4,z5]),(0,[z50,z1,z2,z120,z5,z43]),(0,[z14,z186,z1,z2,z4,z5]),(0,[z29,z0,z1,z990,z4,z5]),(0,[z29,z0,z1,z2,z4,z222]),(0,[z0,z1,z991,z2,z4,z5]),(0,[z0,z1,z340,z5,z136,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z298,z162,z1,z4,z6]),(0,[z216,z0,z1,z2,z4,z5]),(0,[z992,z0,z1,z2,z4,z5]),(0,[z0,z1,z275,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z993]),(0,[z0,z1,z469,z5,z25,z6]),(0,[z0,z1,z2,z4,z140,z201]),(0,[z0,z1,z70,z2,z136,z71]),(0,[z0,z1,z2,z994,z4,z5])],[(0,[z0,z995,z1,z2,z4,z6]),(0,[z7,z109,z100,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z996]),(0,[z997,z0,z1,z2,z4,z5]),(0,[z14,z29,z1,z2,z4,z15]),(0,[z998,z0,z1,z2,z4,z5]),(0,[z0,z1,z135,z4,z5,z897])]],
   [[(0,[z0,z1,z2,z5,z999,z6]),(0,[z0,z1,z2,z4,z5,z1000]),(0,[z178,z0,z1,z2,z4,z5]),(0,[z152,z0,z1,z137,z4,z5]),(0,[z0,z1,z1001,z4,z5,z6]),(0,[z0,z1,z1002,z2,z4,z5]),(0,[z0,z1,z2,z1003,z4,z6]),(0,[z0,z1,z2,z4,z768,z6]),(0,[z0,z1,z2,z4,z222,z292]),(1,[z0,z1,z2,z707,z6]),(0,[z0,z1,z2,z12,z707,z6])],[(0,[z1,z898,z2,z4,z5,z6]),(0,[z0,z155,z42,z4,z5,z43]),(0,[z0,z196,z1,z4,z116,z6]),(0,[z1004,z1,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z1005,z6]),(0,[z0,z1,z1006,z2,z4,z5]),(0,[z0,z1,z2,z4,z1007,z5]),(0,[z0,z1,z2,z757,z5,z6])],[(0,[z48,z186,z1,z2,z4,z5]),(0,[z1008,z0,z1,z2,z4,z5]),(1,[z0,z1,z4,z5,z791])],[(0,[z0,z1,z4,z40,z5,z26])],[(0,[z7,z0,z162,z1,z2,z4]),(0,[z0,z1,z1009,z2,z5,z6]),(0,[z7,z417,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1010])],[(0,[z7,z422,z1,z2,z4,z5]),(0,[z0,z1,z8,z4,z5,z43]),(0,[z0,z1,z2,z4,z1011,z5]),(0,[z0,z1,z44,z5,z364,z6]),(0,[z0,z1,z340,z4,z136,z6])],[(0,[z0,z1,z2,z1012,z4,z5]),(0,[z0,z1,z2,z1013,z4,z5]),(0,[z0,z1,z2,z4,z5,z170]),(0,[z0,z1,z2,z4,z5,z1014]),(0,[z0,z1,z107,z2,z174,z4])]],
   [[(0,[z50,z1,z2,z120,z5,z603]),(0,[z0,z1,z2,z4,z5,z1015]),(0,[z0,z1,z2,z4,z5,z1016])],[(0,[z0,z1,z370,z2,z4,z5]),(0,[z0,z1,z990,z4,z5,z6]),(0,[z0,z196,z1,z340,z4,z6]),(0,[z0,z1,z2,z11,z707,z6])],[(0,[z0,z1,z1017,z4,z5,z6]),(0,[z7,z0,z862,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1018]),(0,[z0,z1,z1019,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z1020]),(0,[z0,z1,z2,z4,z1021,z5]),(0,[z0,z1,z2,z1022,z4,z5]),(0,[z29,z1,z2,z4,z161,z5]),(0,[z0,z1,z1023,z4,z5,z6])],[(0,[z177,z0,z1,z137,z4,z5]),(0,[z0,z1,z2,z4,z5,z1024]),(0,[z0,z1,z24,z4,z25,z43])],[(0,[z29,z109,z100,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1025]),(0,[z1026,z1,z2,z4,z5,z6]),(0,[z1027,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z292]),(0,[z1028,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1029])],[(0,[z0,z1,z2,z1030,z4,z5]),(0,[z0,z1,z2,z4,z5,z1031]),(0,[z0,z1,z2,z4,z1032,z6]),(0,[z0,z419,z2,z4,z5,z18]),(0,[z0,z196,z1,z4,z493,z6]),(0,[z0,z1,z103,z2,z401,z5]),(0,[z1033,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z79,z720,z5]),(0,[z0,z1,z2,z712,z4,z5])],[(0,[z0,z1,z2,z4,z5,z1034]),(0,[z0,z1,z70,z2,z303,z136])]],
   [[(0,[z0,z294,z2,z4,z5,z26]),(0,[z29,z21,z1,z2,z4,z5]),(0,[z0,z1,z2,z204,z5,z6]),(0,[z0,z1,z2,z4,z5,z71]),(0,[z123,z0,z1,z2,z174,z4])],[(0,[z0,z298,z1,z370,z4,z5]),(0,[z0,z1,z2,z1035,z5,z6]),(0,[z0,z1,z2,z4,z1036,z6]),(0,[z7,z1,z2,z4,z5,z517]),(0,[z0,z1,z2,z953,z4,z6]),(0,[z0,z1,z4,z5,z791,z6])],[(0,[z0,z1,z2,z1037,z5,z6]),(0,[z0,z1,z4,z1038,z5,z6]),(0,[z92,z1,z59,z4,z5,z239]),(0,[z0,z1,z2,z4,z5,z1039]),(0,[z0,z1,z2,z27,z437,z5])],[(0,[z29,z0,z162,z1,z2,z4]),(0,[z92,z1,z59,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z1040]),(0,[z23,z0,z583,z2,z4,z5])],[(0,[z1,z2,z4,z133,z727,z6]),(0,[z152,z1,z2,z4,z5,z321])],[(0,[z0,z1,z2,z4,z5,z1041]),(0,[z0,z1,z2,z4,z5,z1042]),(0,[z0,z1,z2,z712,z4,z6])],[(0,[z0,z931,z294,z2,z4,z5]),(0,[z7,z0,z1043,z2,z4,z5]),(0,[z7,z101,z0,z2,z88,z5]),(0,[z101,z0,z2,z223,z88,z5]),(0,[z0,z1,z323,z4,z5,z26]),(0,[z0,z1,z2,z4,z222,z179]),(0,[z0,z1,z4,z798,z25,z6]),(0,[z291,z0,z1,z2,z32,z4]),(0,[z0,z1,z2,z27,z5,z28])],[(0,[z73,z298,z47,z4,z5,z6]),(0,[z73,z370,z47,z2,z4,z5]),(0,[z7,z0,z430,z1,z4,z5]),(0,[z0,z1,z1044,z2,z4,z6]),(0,[z0,z1,z2,z1045,z5,z6]),(0,[z0,z1,z2,z4,z5,z1046]),(0,[z1047,z0,z1,z2,z4,z5]),(0,[z0,z17,z2,z4,z5,z423]),(0,[z0,z1,z89,z44,z5,z6]),(0,[z1048,z0,z1,z2,z4,z5])]],
   [[(0,[z56,z0,z2,z88,z5,z6]),(0,[z189,z1,z193,z4,z5,z26]),(0,[z0,z266,z1,z4,z5,z26])],[(0,[z0,z125,z1,z158,z2,z6]),(0,[z50,z1,z2,z120,z5,z26]),(0,[z0,z1,z2,z4,z5,z1049]),(0,[z0,z1,z2,z1050,z5,z6]),(0,[z0,z1,z2,z204,z5,z170]),(0,[z273,z0,z1,z4,z5,z26]),(0,[z0,z973,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z317]),(0,[z0,z1,z33,z4,z5,z43])],[(0,[z233,z0,z1,z2,z4,z94]),(0,[z0,z1,z137,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z1051]),(0,[z0,z1,z89,z756,z5,z6])],[(0,[z1052,z0,z1,z2,z4,z5]),(0,[z0,z1,z1053,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1054]),(0,[z0,z1,z2,z4,z1055,z43])],[(0,[z0,z1,z2,z4,z5,z1056]),(0,[z0,z1,z1057,z4,z5,z6]),(0,[z7,z0,z730,z2,z4,z5]),(0,[z0,z155,z42,z4,z5,z26]),(0,[z399,z101,z0,z2,z88,z5]),(1,[z0,z1,z469,z25,z6])],[(0,[z0,z1,z2,z4,z5,z1058]),(0,[z1059,z0,z1,z2,z4,z5]),(0,[z7,z13,z1,z2,z4,z5]),(0,[z0,z1,z114,z10,z5,z151]),(0,[z0,z1,z2,z174,z712,z4])],[(0,[z0,z1,z2,z1060,z5,z6]),(0,[z7,z1,z2,z4,z5,z138]),(0,[z0,z1,z2,z4,z5,z141]),(0,[z0,z1,z2,z469,z25,z6]),(0,[z0,z1,z2,z826,z5,z6]),(0,[z178,z1,z2,z4,z5,z412])]],
   [[(0,[z0,z162,z1,z158,z2,z6]),(0,[z29,z694,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1061,z5]),(0,[z7,z0,z1,z89,z44,z5]),(0,[z0,z1,z2,z4,z1062,z6]),(0,[z0,z1,z633,z4,z5,z26])],[(0,[z1063,z0,z1,z2,z4,z5]),(0,[z0,z248,z2,z4,z5,z43]),(0,[z1064,z1,z2,z4,z5,z6]),(0,[z1065,z0,z1,z2,z4,z5])],[(0,[z189,z1,z193,z4,z5,z6])],[(0,[z0,z1066,z2,z4,z5,z6]),(0,[z0,z1067,z2,z4,z5,z6]),(0,[z0,z1,z275,z4,z25,z6]),(0,[z0,z1,z4,z5,z255,z43])],[(0,[z48,z7,z1,z2,z36,z5]),(0,[z0,z838,z2,z4,z5,z6]),(0,[z0,z1,z114,z10,z5,z462]),(0,[z0,z1,z2,z4,z5,z1068]),(0,[z0,z1069,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z303])],[(0,[z29,z0,z430,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z1070]),(0,[z216,z152,z1,z2,z4,z5]),(0,[z189,z1,z765,z4,z5,z6]),(0,[z0,z1,z2,z4,z1071,z5]),(0,[z0,z1,z1072,z2,z4,z5])],[(0,[z0,z1,z884,z4,z5,z6]),(0,[z56,z0,z162,z1,z2,z6]),(0,[z14,z1,z2,z4,z15,z43]),(0,[z0,z1073,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z364,z292]),(0,[z0,z1,z89,z44,z5,z292]),(0,[z0,z2,z4,z5,z844,z6]),(0,[z0,z1,z2,z4,z5,z903])],[(0,[z299,z0,z162,z1,z2,z4]),(0,[z100,z898,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1074,z5]),(0,[z29,z0,z1,z2,z4,z789]),(0,[z0,z1,z1075,z2,z4,z5]),(0,[z0,z61,z238,z4,z5,z6]),(0,[z0,z1,z2,z4,z1076,z5]),(0,[z0,z2,z4,z5,z847,z206]),(0,[z1004,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z1077]),(0,[z111,z0,z1,z2,z4,z195]),(0,[z0,z1,z2,z4,z5,z1078]),(0,[z0,z1,z2,z1079,z5,z6]),(0,[z1080,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z44,z364,z6]),(0,[z0,z1,z2,z4,z1081,z6]),(0,[z0,z1082,z2,z4,z5,z6]),(0,[z0,z1,z24,z4,z25,z26])],[(0,[z0,z1,z2,z4,z5,z1083]),(0,[z7,z0,z155,z42,z4,z5]),(0,[z1084,z0,z1,z2,z4,z5])],[(0,[z0,z1,z1085,z4,z5,z6]),(0,[z850,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1086,z4,z5])],[(0,[z37,z0,z1,z2,z245,z5]),(0,[z1087,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1088])],[(0,[z0,z1089,z2,z4,z5,z6]),(0,[z1090,z0,z1,z2,z4,z5]),(0,[z1091,z0,z1,z2,z4,z5]),(0,[z7,z188,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z847]),(0,[z0,z1,z135,z4,z5,z6]),(0,[z0,z1,z2,z11,z469,z6])],[(0,[z73,z56,z47,z2,z5,z6]),(0,[z0,z1,z10,z756,z5,z6]),(0,[z0,z1,z340,z11,z5,z6])],[(0,[z0,z1,z2,z1092,z4,z6]),(0,[z29,z0,z1,z89,z44,z5]),(0,[z0,z1,z2,z1093,z5,z6]),(0,[z1094,z1,z2,z4,z5,z6]),(0,[z0,z1,z275,z2,z11,z6]),(0,[z0,z1,z2,z4,z5,z416])],[(0,[z0,z1,z2,z4,z5,z1095]),(0,[z92,z1,z59,z4,z5,z26]),(0,[z0,z1,z2,z4,z5,z1096])]],
   [[(0,[z0,z1,z2,z4,z1097,z6]),(0,[z0,z1043,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1098,z5]),(0,[z0,z1,z2,z78,z5,z28]),(0,[z1,z2,z4,z5,z138,z853]),(0,[z0,z196,z1,z469,z5,z6]),(0,[z0,z196,z1,z4,z116,z416])],[(0,[z7,z92,z1,z59,z4,z5]),(0,[z0,z1,z24,z4,z25,z6]),(0,[z0,z1,z2,z4,z1099,z5])],[(0,[z0,z1,z68,z4,z5,z43]),(0,[z0,z1,z2,z4,z1100,z5]),(0,[z0,z1,z2,z4,z5,z1101]),(0,[z0,z1,z2,z4,z5,z1102]),(0,[z29,z1,z2,z4,z5,z490])],[(0,[z265,z47,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1103]),(0,[z7,z186,z1,z2,z4,z5]),(0,[z0,z113,z2,z4,z768,z6]),(0,[z1104,z0,z1,z2,z4,z5])],[(0,[z0,z1105,z2,z4,z5,z6]),(0,[z997,z0,z294,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1106]),(0,[z0,z1,z2,z4,z5,z1107])],[(0,[z0,z1,z2,z5,z1108,z6]),(0,[z0,z1,z2,z4,z5,z1109]),(0,[z29,z259,z1,z2,z4,z5]),(0,[z7,z0,z1,z2,z204,z5]),(0,[z7,z0,z1,z70,z2,z136]),(0,[z0,z1,z2,z4,z5,z394]),(0,[z101,z0,z2,z1079,z5,z6])],[(0,[z0,z430,z1,z4,z5,z6]),(0,[z29,z0,z155,z42,z4,z5]),(0,[z0,z1,z2,z4,z5,z1110]),(0,[z0,z1,z4,z310,z5,z43]),(0,[z0,z1,z2,z4,z5,z1111]),(0,[z0,z1,z2,z469,z5,z6]),(0,[z0,z1,z2,z4,z5,z1112]),(0,[z0,z1,z2,z4,z5,z1113])]],
   [[(0,[z0,z898,z2,z4,z5,z6]),(0,[z186,z1,z2,z4,z5,z64]),(0,[z775,z1,z2,z4,z5,z43]),(0,[z0,z1,z2,z4,z26,z886]),(1,[z0,z1,z2,z712,z4])],[(0,[z299,z0,z430,z1,z4,z5]),(0,[z56,z0,z1,z370,z2,z5]),(0,[z0,z1,z2,z4,z1114,z5]),(0,[z29,z293,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z853,z6]),(0,[z29,z1,z2,z4,z5,z428]),(1,[z0,z2,z4,z5,z847])],[(0,[z0,z113,z369,z2,z4,z6]),(0,[z0,z1,z70,z340,z136,z6])],[(0,[z0,z1,z2,z4,z5,z1115]),(0,[z0,z1116,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1117,z4,z5]),(0,[z0,z1,z2,z4,z5,z1118]),(0,[z7,z0,z196,z1,z4,z116]),(0,[z0,z1,z2,z4,z5,z1119]),(0,[z0,z1,z2,z4,z364,z179]),(0,[z0,z1,z2,z4,z348,z254])],[(0,[z189,z0,z1,z58,z4,z5]),(0,[z0,z248,z2,z4,z5,z26])],[(0,[z0,z1,z1120,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z1121]),(0,[z0,z1,z2,z1122,z5,z6]),(0,[z447,z29,z1,z2,z4,z5]),(0,[z362,z0,z1,z58,z4,z5]),(0,[z7,z288,z1,z2,z4,z5]),(0,[z0,z1,z355,z4,z5,z43]),(0,[z0,z1,z135,z4,z5,z71])],[(0,[z0,z1,z158,z2,z5,z6]),(0,[z56,z0,z430,z1,z5,z6]),(0,[z189,z1,z193,z4,z5,z286]),(0,[z0,z1,z2,z4,z5,z1123]),(0,[z0,z1,z1124,z4,z5,z6]),(0,[z0,z1,z234,z4,z5,z43])]],
   [[(0,[z0,z1,z2,z4,z5,z1125]),(0,[z0,z145,z2,z4,z5,z18]),(0,[z0,z2,z4,z5,z914,z6]),(0,[z0,z1,z2,z469,z5,z170]),(0,[z0,z1,z70,z2,z136,z43])],[(0,[z0,z1,z2,z4,z5,z1126]),(0,[z0,z1,z2,z4,z5,z371]),(0,[z92,z1,z34,z59,z4,z5]),(0,[z7,z676,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z819])],[(0,[z0,z1,z2,z4,z5,z1127]),(0,[z14,z1,z2,z4,z15,z26]),(0,[z29,z0,z1,z2,z4,z833]),(0,[z1128,z0,z1,z2,z4,z5]),(0,[z1129,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1130]),(0,[z123,z0,z1,z2,z32,z4]),(0,[z0,z1,z2,z4,z5,z1131])],[(0,[z7,z0,z1,z2,z4,z5]),(1,[z898,z2,z4,z5,z6]),(0,[z1132,z0,z1,z2,z4,z5]),(0,[z0,z1,z1133,z2,z4,z5]),(0,[z1134,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1135,z4,z5]),(0,[z0,z1,z2,z4,z5,z151]),(0,[z0,z1,z2,z4,z5,z1136]),(0,[z0,z1,z497,z2,z136,z6]),(0,[z0,z1,z340,z4,z5,z43]),(0,[z0,z1,z4,z5,z270,z26])],[(0,[z29,z0,z1,z2,z204,z5]),(0,[z29,z0,z1,z70,z2,z136]),(0,[z7,z0,z1,z2,z11,z12]),(0,[z0,z1,z2,z4,z5,z1137]),(0,[z0,z1,z24,z204,z25,z6]),(0,[z0,z1,z495,z4,z5,z43])],[(0,[z56,z0,z1,z2,z5,z43]),(0,[z0,z1,z2,z4,z5,z1138]),(0,[z0,z1,z2,z4,z1139,z5]),(0,[z0,z1,z2,z4,z5,z1140]),(0,[z14,z1,z2,z4,z104,z15]),(0,[z29,z262,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z222,z43])],[(0,[z1,z2,z4,z727,z15,z6]),(0,[z29,z0,z1,z867,z4,z5]),(0,[z0,z1,z2,z4,z5,z1141]),(0,[z0,z1,z2,z4,z1142,z6]),(0,[z0,z1,z2,z11,z12,z43])],[(0,[z0,z1,z351,z4,z5,z43])]],
   [[(0,[z0,z1,z2,z58,z4,z5]),(0,[z0,z1,z2,z4,z1143,z5]),(0,[z0,z1,z234,z137,z4,z5]),(0,[z0,z1,z4,z5,z26,z313]),(0,[z1,z2,z4,z1144,z5,z6]),(0,[z0,z61,z238,z4,z5,z141]),(0,[z1145,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z791]),(0,[z0,z1,z2,z4,z720,z5])],[(0,[z0,z1,z2,z1146,z5,z6]),(0,[z1147,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z462]),(0,[z0,z1,z2,z1148,z4,z5]),(0,[z0,z1,z4,z5,z26,z791])],[(0,[z0,z1149,z1,z2,z4,z5]),(0,[z29,z0,z196,z1,z4,z116]),(0,[z399,z0,z1,z2,z4,z5]),(0,[z1150,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1151,z4,z5]),(0,[z0,z1,z2,z283,z4,z5]),(0,[z0,z1,z665,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z1152])],[(0,[z0,z1,z360,z4,z5,z43]),(0,[z0,z1,z2,z4,z5,z1153]),(0,[z0,z1,z1154,z4,z5,z6]),(0,[z14,z1,z2,z4,z15,z6]),(0,[z0,z1,z2,z4,z1155,z5])],[(0,[z0,z1,z2,z4,z5,z446]),(0,[z0,z1,z602,z4,z5,z43])],[(0,[z0,z1,z2,z1156,z5,z6]),(0,[z0,z1,z947,z4,z5,z6])],[(0,[z92,z0,z1,z137,z4,z5]),(0,[z0,z1,z2,z4,z467,z5])]],
   [[(0,[z0,z430,z1,z370,z4,z5]),(0,[z0,z1,z2,z4,z5,z1157]),(1,[z0,z2,z4,z768,z6])],[(0,[z29,z0,z1,z2,z4,z5]),(0,[z1158,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1159]),(0,[z0,z1,z2,z4,z1160,z6])],[(0,[z0,z1,z2,z4,z5,z127]),(0,[z29,z0,z1,z2,z11,z12]),(0,[z1161,z0,z1,z2,z4,z5]),(0,[z1162,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z376,z5,z43]),(0,[z0,z1,z1163,z4,z5,z6]),(0,[z0,z1,z275,z2,z136,z6]),(0,[z0,z1,z135,z4,z5,z303])],[(0,[z0,z1,z2,z4,z1164,z5]),(0,[z0,z1,z2,z1165,z4,z5]),(0,[z50,z1,z685,z2,z5,z6]),(0,[z29,z1,z2,z4,z521,z5]),(0,[z0,z1,z84,z4,z5,z43])],[(0,[z0,z1,z2,z4,z5,z1166]),(0,[z0,z1,z2,z4,z1167,z5]),(0,[z0,z1,z2,z4,z5,z1168]),(0,[z0,z1,z2,z11,z433,z6]),(0,[z167,z0,z2,z4,z5,z144]),(0,[z211,z0,z1,z2,z227,z5])],[(0,[z0,z1,z2,z4,z1169,z6]),(0,[z0,z1,z2,z4,z5,z1170]),(0,[z1171,z0,z1,z2,z4,z5]),(0,[z7,z0,z1,z135,z4,z5]),(0,[z0,z17,z2,z4,z5,z847])],[(0,[z73,z430,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1172]),(0,[z0,z1,z1173,z2,z5,z6]),(0,[z0,z1,z2,z4,z1174,z6]),(0,[z0,z1,z2,z4,z1175,z5]),(0,[z1176,z0,z1,z2,z4,z5]),(0,[z0,z85,z2,z4,z5,z206]),(0,[z0,z1,z780,z2,z4,z26])],[(0,[z0,z1,z2,z1177,z4,z5]),(0,[z0,z1,z2,z4,z1178,z6]),(0,[z0,z1,z1179,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z5,z1180]),(0,[z0,z1,z2,z4,z1181,z6]),(0,[z189,z29,z1,z193,z4,z5]),(0,[z0,z1,z2,z4,z5,z1182]),(0,[z0,z9,z452,z2,z4,z6]),(0,[z636,z29,z1,z2,z4,z5]),(0,[z0,z2,z4,z5,z847,z6]),(0,[z0,z1,z2,z4,z5,z1183]),(0,[z0,z1,z340,z4,z5,z1184])],[(0,[z0,z1,z2,z4,z1185,z6]),(0,[z0,z1,z2,z4,z1186,z6]),(0,[z240,z0,z1,z2,z4,z65])],[(0,[z0,z1,z2,z4,z1187,z6]),(0,[z1188,z0,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z854,z43])],[(0,[z582,z29,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1189,z6]),(0,[z0,z1,z4,z5,z403,z43]),(0,[z0,z1,z2,z4,z5,z1190])],[(0,[z0,z1191,z2,z4,z5,z6]),(0,[z535,z29,z1,z2,z4,z5]),(0,[z0,z1,z247,z2,z174,z4])],[(0,[z0,z294,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1192]),(0,[z189,z186,z1,z2,z4,z5]),(0,[z607,z29,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1193,z6])],[(0,[z109,z898,z2,z4,z5,z6]),(0,[z398,z0,z345,z2,z4,z5]),(0,[z0,z1,z2,z4,z1194,z5]),(0,[z0,z1,z357,z4,z116,z6])],[(0,[z0,z1,z2,z4,z5,z1195]),(0,[z0,z61,z238,z4,z5,z394]),(0,[z1196,z0,z1,z2,z4,z5]),(0,[z0,z1,z340,z4,z5,z26])]],
   [[(0,[z0,z1197,z1,z4,z5,z6]),(0,[z1198,z1,z2,z4,z5,z6]),(0,[z0,z1,z671,z4,z25,z6]),(0,[z0,z1,z4,z344,z5,z26])],[(0,[z56,z0,z1,z2,z5,z26]),(0,[z152,z0,z1,z2,z4,z812]),(0,[z277,z0,z1,z2,z4,z5]),(0,[z29,z635,z1,z2,z4,z5]),(0,[z7,z0,z879,z2,z4,z5]),(0,[z0,z1,z2,z1199,z5,z6]),(0,[z0,z1,z2,z1200,z4,z5]),(0,[z0,z1,z2,z4,z222,z26]),(0,[z0,z145,z2,z4,z5,z287]),(0,[z0,z1,z2,z27,z5,z356]),(1,[z0,z1,z340,z136,z6])],[(0,[z0,z1,z379,z4,z5,z26]),(0,[z7,z1,z2,z4,z5,z412]),(0,[z0,z2,z4,z5,z18,z847]),(0,[z0,z1,z2,z11,z12,z26])],[(0,[z0,z1,z2,z4,z1201,z5]),(0,[z29,z0,z1,z135,z4,z5]),(0,[z0,z2,z4,z1079,z5,z6])],[(0,[z152,z0,z1,z379,z4,z5]),(0,[z7,z0,z1,z114,z10,z5])],[(0,[z299,z0,z1,z2,z4,z5]),(0,[z7,z50,z1,z2,z120,z5]),(0,[z0,z1,z1202,z2,z4,z5]),(0,[z0,z1,z2,z1203,z4,z5]),(0,[z0,z1,z2,z4,z223,z5]),(0,[z0,z9,z2,z283,z4,z95]),(0,[z0,z888,z2,z4,z5,z43])],[(0,[z0,z1,z4,z5,z1204,z6]),(0,[z50,z1,z2,z120,z5,z6]),(0,[z0,z1,z2,z1205,z4,z5]),(0,[z0,z1,z2,z4,z1206,z5]),(0,[z0,z1,z2,z4,z5,z179]),(0,[z0,z1,z2,z4,z1207,z6])],[(0,[z216,z29,z1,z2,z4,z5]),(0,[z7,z576,z1,z2,z4,z5]),(0,[z1208,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1209]),(0,[z0,z1,z2,z4,z5,z1184]),(0,[z0,z1,z2,z27,z720,z5])]],
   [[(0,[z0,z125,z430,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z1210]),(0,[z14,z1,z2,z4,z727,z6]),(0,[z0,z1,z1211,z2,z4,z5]),(0,[z1212,z0,z1,z2,z4,z5]),(0,[z0,z113,z2,z4,z22,z43]),(0,[z1213,z0,z1,z2,z4,z5])],[(0,[z0,z298,z1,z4,z5,z1214]),(0,[z0,z125,z1,z370,z2,z4]),(0,[z0,z1,z1215,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1216]),(0,[z0,z1,z192,z4,z5,z26])],[(0,[z157,z29,z1,z2,z4,z5]),(0,[z0,z155,z42,z4,z5,z6])],[(0,[z0,z1217,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z1218]),(1,[z0,z1,z44,z364,z6]),(0,[z0,z1,z2,z4,z364,z43]),(0,[z0,z862,z2,z4,z5,z43])],[(0,[z0,z1,z2,z4,z1219,z6]),(0,[z1,z2,z765,z4,z5,z6]),(0,[z7,z132,z1,z2,z4,z133]),(0,[z0,z1,z2,z4,z1220,z6]),(0,[z23,z0,z2,z4,z5,z144]),(0,[z0,z1,z2,z1221,z5,z6]),(0,[z0,z1,z2,z707,z136,z6])],[(0,[z0,z1,z2,z4,z5,z1222])],[(0,[z0,z1,z1223,z4,z5,z6]),(0,[z0,z125,z1,z2,z4,z43]),(0,[z101,z29,z0,z2,z88,z5])],[(0,[z0,z1,z2,z4,z5,z1214]),(0,[z0,z162,z430,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z1224]),(0,[z0,z2,z4,z5,z1225,z6]),(0,[z29,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z174,z4,z215]),(0,[z1226,z0,z1,z2,z4,z5])]],
   [[(0,[z0,z298,z125,z1,z4,z6]),(0,[z29,z0,z1,z2,z4,z1005]),(0,[z0,z1,z24,z137,z4,z5]),(0,[z0,z1,z114,z10,z5,z43])],[(0,[z178,z0,z973,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1227]),(0,[z0,z1,z4,z798,z5,z6]),(0,[z0,z1,z70,z2,z26,z136])],[(0,[z29,z0,z1,z114,z10,z5]),(0,[z0,z1,z114,z756,z5,z6]),(0,[z123,z0,z1,z2,z712,z4])],[(0,[z48,z411,z1,z2,z5,z6]),(0,[z29,z50,z1,z2,z120,z5]),(0,[z29,z0,z736,z2,z4,z5]),(0,[z1228,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1229])],[],[(0,[z898,z47,z2,z4,z5,z6]),(0,[z0,z162,z1,z2,z4,z43]),(0,[z0,z1,z2,z4,z5,z1230]),(0,[z0,z1,z114,z137,z4,z5]),(0,[z0,z584,z1,z4,z5,z26])],[(0,[z29,z0,z1,z2,z1037,z5]),(0,[z7,z0,z1,z24,z4,z25]),(0,[z0,z1,z2,z4,z5,z1231])],[(0,[z73,z158,z47,z2,z5,z6]),(0,[z7,z0,z125,z1,z2,z4]),(0,[z778,z0,z430,z1,z4,z5]),(0,[z216,z189,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1232]),(0,[z14,z246,z1,z2,z4,z6]),(0,[z1233,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1234]),(0,[z1235,z0,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z1236,z5,z6]),(0,[z0,z61,z388,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1237]),(0,[z0,z1,z1238,z4,z5,z6]),(0,[z101,z0,z2,z88,z5,z43]),(0,[z0,z1,z2,z1239,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1240]),(0,[z1241,z0,z1,z2,z4,z5]),(0,[z0,z9,z2,z4,z95,z43]),(0,[z0,z1,z2,z4,z860,z26])],[(0,[z1242,z0,z1,z2,z4,z5]),(0,[z0,z786,z430,z1,z4,z5]),(0,[z0,z1,z2,z4,z1243,z5]),(0,[z0,z1,z275,z2,z4,z1112])],[(0,[z0,z1,z4,z1244,z5,z6]),(0,[z0,z1,z72,z4,z5,z43])],[(0,[z92,z1,z59,z4,z5,z6]),(0,[z0,z1,z2,z253,z4,z43])],[(0,[z7,z0,z248,z2,z4,z5]),(0,[z0,z1,z1245,z2,z4,z5]),(0,[z0,z1246,z1,z2,z4,z5])],[(0,[z0,z1,z1247,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1248]),(0,[z0,z1,z2,z4,z5,z1249]),(0,[z0,z1,z24,z4,z25,z170]),(0,[z0,z1,z24,z4,z798,z6])],[(0,[z0,z1,z2,z4,z5,z104]),(0,[z0,z2,z1079,z88,z5,z6]),(0,[z0,z1,z2,z4,z5,z1250]),(0,[z0,z1,z89,z44,z5,z179]),(0,[z0,z1,z2,z5,z707,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z1251]),(0,[z0,z2,z4,z768,z22,z6]),(0,[z0,z1,z382,z2,z79,z5])],[(0,[z0,z1,z2,z4,z1252,z6]),(0,[z0,z1,z2,z4,z5,z1253]),(0,[z48,z1,z2,z35,z36,z5]),(0,[z0,z1,z2,z4,z5,z1254]),(0,[z7,z0,z9,z2,z4,z95]),(0,[z0,z1,z2,z4,z5,z1255]),(0,[z0,z1,z2,z4,z1256,z5]),(0,[z0,z1,z2,z4,z5,z176])],[(0,[z0,z973,z2,z4,z5,z6]),(0,[z0,z1,z2,z1257,z5,z6]),(0,[z1258,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z727,z6]),(0,[z0,z1,z2,z469,z116,z6])],[(0,[z48,z1,z2,z753,z5,z6]),(0,[z29,z0,z1,z24,z4,z25]),(0,[z0,z1,z2,z4,z5,z1259]),(0,[z0,z113,z2,z4,z22,z26])],[(0,[z0,z1,z2,z4,z5,z366]),(0,[z29,z0,z125,z1,z2,z4]),(0,[z7,z0,z1,z158,z2,z5]),(0,[z0,z1,z2,z4,z1055,z6]),(0,[z957,z1,z2,z4,z5,z43])],[(0,[z0,z1,z4,z1260,z5,z6]),(0,[z48,z29,z1,z2,z36,z5]),(0,[z230,z0,z419,z2,z4,z5]),(0,[z0,z155,z42,z4,z5,z317])],[(0,[z0,z1,z734,z4,z5,z6]),(0,[z0,z1,z2,z1261,z4,z5]),(0,[z0,z1,z2,z4,z5,z1262]),(0,[z1263,z0,z1,z2,z4,z5]),(0,[z1264,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z364,z26]),(0,[z0,z1,z1265,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 522) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 522).take 523) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1045).take 272) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1317)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [522, 523, 272] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 98).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 98).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 195).take 61).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [98, 97, 61] = true :=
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

end PEqualNP.Outside.L_meta_85505

theorem PEqualNP.Outside.L_meta_85505 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 4007716864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85505.solve