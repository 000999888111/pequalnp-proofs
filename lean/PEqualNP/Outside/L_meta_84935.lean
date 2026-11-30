import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84935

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x40c3b1de0335c368#64 ++ 0x02061d8ef019ae1b#64 ++ 0xe7c7f3fe07ffc7eb#64 ++ 0xff3e3f9ff03ffe3f#64 : BitVec 256),
   (0x8a18542ad88a9da4#64 ++ 0x0450c2a156c454ed#64 ++ 0xfa387c3ff88ffffd#64 ++ 0x7fd1c3e1ffc47fff#64 : BitVec 256),
   (0x342d8ac56f0c68c2#64 ++ 0x09a16c562b786346#64 ++ 0xfc3f8fc7ff0c78fe#64 ++ 0x1fe1fc7e3ff863c7#64 : BitVec 256),
   (0x3f400f7035d07601#64 ++ 0x21fa007b81ae83b0#64 ++ 0x7fc00ff83ff07f0f#64 ++ 0xabfe007fc1ff83f8#64 : BitVec 256),
   (0x9fbee0003eef0000#64 ++ 0x9cfdf70001f77800#64 ++ 0xbffff0003fff800f#64 ++ 0xcdffff8001fffc00#64 : BitVec 256),
   (0x5ff77fbf80000000#64 ++ 0x72ffbbfdfc000000#64 ++ 0xdfffffffc0000010#64 ++ 0x0efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x342c0a016c082882 0x09a160500b604144 0x18380c01f8003814 0x00c1c0600fc001c0

def z1 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z2 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z3 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z4 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z5 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z6 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z7 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x983ff000380f8004 0x44c1ff8001c07c00

def z8 : W := mkw 0xbffeeb503fff6201 0xbdfff75a81fffb10 0xbffff3c03fff800f 0xcdffff9e01fffc00

def z9 : W := mkw 0x404191de0335c368 0x02020c8ef019ae1b 0x600003fe07ffc7eb 0xf300001ff03ffe3f

def z10 : W := mkw 0x8a184000588a9da4 0x0450c20002c454ed 0xba387000388fffed 0x7dd1c38001c47fff

def z11 : W := mkw 0x8a184420d88a1c84 0x0450c22106c450e4 0xf8380c07f80c78fc 0x1fc1c0603fc063c7

def z12 : W := mkw 0x14250a8500000000 0x00a1285428000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z13 : W := mkw 0x800880003eef0000 0x8c00440001f77800 0x200000003fff800f 0xc100000001fffc00

def z14 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0x200000003f0c78ee 0x1100000001f863c7

def z15 : W := mkw 0xbffeef703fff7601 0xbdfff77b81fffbb0 0xfffffff83fffff0f 0xefffffffc1fffff8

def z16 : W := mkw 0x142d0a8548080880 0x00a168542a404044 0xfc3f8fc7f80c78fc 0x1fe1fc7e3fc063c7

def z17 : W := mkw 0x3fbfeac56f0c68c2 0x19fdff562b786346 0xffffffc7ff0c78fe 0x1ffffffe3ff863c7

def z18 : W := mkw 0x1f00000034c00000 0x00f8000001a60000 0x3fc000003ff0000f 0x89fe000001ff8000

def z19 : W := mkw 0x74e7bbdf2735e36a 0x0ba73ddef939af1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z20 : W := mkw 0xcad3f5fe93b7d76c 0x06569faff49dbebb 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z21 : W := mkw 0x0000000034c00000 0x0000000001a60000 0x200000003ff0000f 0x8100000001ff8000

def z22 : W := mkw 0x40b7708f80000000 0x5205bb847c000000 0x803ff007c0000010 0x0401ff803e000000

def z23 : W := mkw 0x55e72b9500000000 0x72af395ca8000000 0x05c783c000000000 0x002e3c1e00000000

def z24 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0x67c003fe07f047eb 0xbb3e001ff03f823f

def z25 : W := mkw 0x9f3c40003cca0000 0x9cf9e20001e65000 0x1838000038000004 0x00c1c00001c00000

def z26 : W := mkw 0xdffff1de3fffc368 0x9effff8ef1fffe1b 0xfffff3fe3fffc7ef 0xffffff9ff1fffe3f

def z27 : W := mkw 0x3f400f3034d03601 0x21fa007981a681b0 0x1bc00c3838f03f05 0xa0de0061c1c781f8

def z28 : W := mkw 0x0000000000000000 0x0000000000000000 0xd8380c07c0000010 0x0ec1c0603e000000

def z29 : W := mkw 0x20010ac5410068c2 0x010008562a080346 0x40000fc7c00078f0 0x1200007e3e0003c7

def z30 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0x400003fe000047e0 0x3200001ff000023f

def z31 : W := mkw 0x0008000048080880 0x0000400002404044 0xf8380c07f80c78fc 0x1fc1c0603fc063c7

def z32 : W := mkw 0x4bd2753a80000000 0x725e93a9d4000000 0x03c0703800000000 0x001e0381c0000000

def z33 : W := mkw 0x9ffee1503fff4200 0x9cfff70a81fffa10 0xfffff3f83fffc70f 0xefffff9fc1fffe38

def z34 : W := mkw 0x5ff77fff8110c368 0x72ffbbfffc08861b 0xdfffffffc00047f0 0x3efffffffe00023f

def z35 : W := mkw 0x74e7abd52735624a 0x0ba73d5ea939ab12 0x05c783c007700002 0x802e3c1e003b8000

def z36 : W := mkw 0x8a10542a90829524 0x045082a1548414a9 0x0200703800838701 0x60100381c0041c38

def z37 : W := mkw 0xcad2753a90b3972c 0x065693a9d4859cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z38 : W := mkw 0xcadbf5fedbbfdfec 0x0656dfaff6ddfeff 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x80bef00aca2f89a4 0x9c05f78056517c4d 0x803ff007c00f80f0 0x5401ff803e007c07

def z40 : W := mkw 0x4bd375be80000000 0x725e9badf4000000 0xc7c7f3fe00000000 0x0e3e3f9ff0000000

def z41 : W := mkw 0x142c80002e0c0000 0x08a1640001706000 0xbc3f80003f0c000e 0x0de1fc0001f86000

def z42 : W := mkw 0x0a00042000000000 0x0050002100000000 0x5a000c3800000000 0x0ad00061c0000000

def z43 : W := mkw 0x3fc2af7037f57601 0x21fe157b81bfabb0 0xffc7fff83fffff0f 0xeffe3fffc1fffff8

def z44 : W := mkw 0x8a18500a188a8120 0x0450c28050c45409 0xfa38703e388fc7ed 0x7fd1c381f1c47e3f

def z45 : W := mkw 0xbfbeea403fef6000 0x9dfdf75201ff7b00 0xffffffc03ffff80f 0xcffffffe01ffffc0

def z46 : W := mkw 0x346d8ff56f1c7ec3 0x29a36c7fab78e3f6 0xfc3f8fffff0c7ffe 0x3fe1fc7ffff863ff

def z47 : W := mkw 0x55e7ab9526650000 0xfaaf3d5ca9332800 0x05c783c007700002 0x802e3c1e003b8000

def z48 : W := mkw 0x0082a0400335c368 0x000415020019ae1b 0xa7c7f00007ffc7eb 0xfd3e3f80003ffe3f

def z49 : W := mkw 0x5ff7ffff8335c368 0x72ffbffffc19ae1b 0xffffffffc7ffc7fb 0xfffffffffe3ffe3f

def z50 : W := mkw 0xbfbffeefffeffde6 0x9dfdfff77fff7fef 0xffffffffffffffff 0xffffffffffffffff

def z51 : W := mkw 0x1f82a00036e50000 0x00fc150001b72800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z52 : W := mkw 0x20401f7ac110ffa5 0x210200fbd60887fd 0x40000fffc0007ff0 0x3200007ffe0003ff

def z53 : W := mkw 0x40c3319e00000000 0x0206198cf0000000 0xc7c7f3fe00000000 0x0e3e3f9ff0000000

def z54 : W := mkw 0x40c3a1d403354248 0x02061d0ea019aa12 0x05c783c007700002 0x802e3c1e003b8000

def z55 : W := mkw 0x342c80406f0c68c2 0x09a1640203786346 0xbc3f80003f0c78ee 0x1de1fc0001f863c7

def z56 : W := mkw 0x14aea0002e2d0000 0x08a5750001716800 0xbffff0003fff800f 0xcdffff8001fffc00

def z57 : W := mkw 0xa00880407fef68c2 0x8d00440203ff7b46 0x200000003ffff8ef 0xd100000001ffffc7

def z58 : W := mkw 0x3f000e2034c03401 0x21f8007101a601a0 0x18000c0038003804 0x00c0006001c001c0

def z59 : W := mkw 0x80bee0000a2f0000 0x9c05f70000517800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z60 : W := mkw 0xdfffffbfbeef0000 0xfefffffdfdf77800 0xffffffffffff801f 0xcffffffffffffc00

def z61 : W := mkw 0x20400f7001107601 0x2102007b800883b0 0x40000ff800007f00 0x2200007fc00003f8

def z62 : W := mkw 0x80bee0000a2f0000 0x9c05f70000517800 0x803ff000000f8000 0x4401ff8000007c00

def z63 : W := mkw 0x34010ac5650068c2 0x01a008562b280346 0x7c000fc7ff0078fe 0x1be0007e3ff803c7

def z64 : W := mkw 0x2a400f7011907601 0x2152007b808c83b0 0x7a000ff838807f0d 0x2bd0007fc1c403f8

def z65 : W := mkw 0x200880407fdc7ec3 0x0900440203fee3f6 0x200000003ffc7fef 0xb100000001ffe3ff

def z66 : W := mkw 0x4083b0ce0325c168 0x02041d8670192e0b 0xe407f3c6070fc0ea 0x5f203f9e30387e07

def z67 : W := mkw 0x8000000010e30000 0x8400000000871800 0x0000000000f38001 0xc000000000079c00

def z68 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x07c003f807f00703 0xa03e001fc03f8038

def z69 : W := mkw 0x8b92600010e30000 0x945c930000871800 0x03c0700000f38001 0xc01e038000079c00

def z70 : W := mkw 0xffdbfffeffffffed 0x27fedffff7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z71 : W := mkw 0x4bd2753a80318328 0x725e93a9d4018c19 0x03c0703800f38701 0xe01e0381c0079c38

def z72 : W := mkw 0x8a9ae0001aaf0000 0x0454d70000d57800 0xbffff0003fff800f 0xcdffff8001fffc00

def z73 : W := mkw 0x342c8a016e0c2882 0x09a164500b706144 0xbc3f8c01ff0c381e 0x0de1fc600ff861c0

def z74 : W := mkw 0x8a184420d88a1c84 0x0450c22106c450e4 0xba387c01f88fb81d 0x4dd1c3e00fc47dc0

def z75 : W := mkw 0x8a18c0003eef0000 0x8c50c60001f77800 0xba3870003fff800f 0xcdd1c38001fffc00

def z76 : W := mkw 0x000180c403044040 0x00000c0620182202 0x040783c007000002 0x00203c1e00380000

def z77 : W := mkw 0x000190ce0304c160 0x00000c867018260b 0xe607f3fe078fc7eb 0x7f303f9ff03c7e3f

def z78 : W := mkw 0x0b40053010d01601 0x205a0029808680b0 0x7bc00c3838f07f0d 0xabde0061c1c783f8

def z79 : W := mkw 0x2000804037f5f769 0x0100040201bfafbb 0x200000003fffffef 0xf100000001ffffff

def z80 : W := mkw 0x0082a00002250000 0x0004150000112800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z81 : W := mkw 0x80080000588a9da4 0x0400400002c454ed 0x20000000388fffed 0x7100000001c47fff

def z82 : W := mkw 0x1fb6600000000000 0x10fdb30000000000 0x9ffff00000000000 0x0cffff8000000000

def z83 : W := mkw 0x54b77a8f80000000 0x52a5bbd47c000000 0xdc3fffc7c0000010 0x0ee1fffe3e000000

def z84 : W := mkw 0x1ff66f3000000000 0x30ffb37980000000 0xdffffff800000000 0x0effffffc0000000

def z85 : W := mkw 0x0140011000500201 0x200a000880028010 0x01c0000000700000 0x800e000000038000

def z86 : W := mkw 0x75c3bbde2775e369 0x23ae1ddef13baf1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z87 : W := mkw 0xbf184e20fcca3c85 0x25f8c27107e651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z88 : W := mkw 0x5ff77fbf80008120 0x72ffbbfdfc000409 0xffffffffc08fc7f9 0x7ffffffffe047e3f

def z89 : W := mkw 0x0a40057011905600 0x0052002b808c82b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z90 : W := mkw 0x74efbbdf6f3debea 0x0ba77ddefb79ef5f 0xffffffffffffffff 0xffffffffffffffff

def z91 : W := mkw 0x20098ac56f0c68c2 0x09004c562b786346 0x60000fc7ff0c78fe 0x1300007e3ff863c7

def z92 : W := mkw 0x40411fbf80000000 0x620208fdfc000000 0x40000fffc0000010 0x0200007ffe000000

def z93 : W := mkw 0x40c3a1d403354248 0x02061d0ea019aa12 0xe5c783c6077c40ea 0x9f2e3c1e303be207

def z94 : W := mkw 0x40f7719f80000000 0x5207bb8cfc000000 0xc7fff3ffc0000010 0x0e3fff9ffe000000

def z95 : W := mkw 0x7ff77fffb5d07601 0x73ffbbfffdae83b0 0xfffffffffff07f1f 0xafffffffffff83f8

def z96 : W := mkw 0x2000004035d07601 0x0100000201ae83b0 0x200000003ff07f0f 0xa100000001ff83f8

def z97 : W := mkw 0x0a00042010801400 0x00500021008400a0 0x7a000c3838807f0d 0x2bd00061c1c403f8

def z98 : W := mkw 0x35400b5025506201 0x21aa005a812a8310 0x05c003c007700002 0x802e001e003b8000

def z99 : W := mkw 0x142d80856e0c08c2 0x08a16c042b706046 0xbc3f8007ff0c00fe 0x1de1fc003ff86007

def z100 : W := mkw 0xc0fff1de0b3fc368 0x9e07ff8ef059fe1b 0xe7fff3fe07ffc7eb 0xff3fff9ff03ffe3f

def z101 : W := mkw 0x8a18542a988a0000 0x0450c2a154c45000 0xfa387c3ff88f801d 0x4fd1c3e1ffc47c00

def z102 : W := mkw 0x342d9eefef0cfde6 0x09a16cf77f7867ef 0xfc3f8fffff0c7ffe 0x3fe1fc7ffff863ff

def z103 : W := mkw 0x40c2311a00318328 0x02061188d0018c19 0x03c0703800f38701 0xe01e0381c0079c38

def z104 : W := mkw 0x34258ac527046042 0x09a12c5629382302 0x040783c007000002 0x00203c1e00380000

def z105 : W := mkw 0x0000100a00008120 0x0000008050000409 0xe200703e008fc7e9 0x7f100381f0047e3f

def z106 : W := mkw 0x8a184420d88a1c84 0x0450c22106c450e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z107 : W := mkw 0x0000142ac0009da4 0x000000a1560004ed 0x40000c3fc0007ff0 0x32000061fe0003ff

def z108 : W := mkw 0x15a6a00026650000 0x98ad350001332800 0x05c7800007700002 0x802e3c00003b8000

def z109 : W := mkw 0x8a184000188a0000 0x0450c20000c45000 0xba387000388f800d 0x4dd1c38001c47c00

def z110 : W := mkw 0x8008100a588a9da4 0x0400408052c454ed 0xe200703e388fffed 0x7f100381f1c47fff

def z111 : W := mkw 0x0082200000210000 0x0004110000010800 0x03c0700000f38001 0xc01e038000079c00

def z112 : W := mkw 0x14000a0000000000 0x00a0005000000000 0x5c000fc000000000 0x0ae0007e00000000

def z113 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0x8238703fc08f87f1 0x7411c381fe047c3f

def z114 : W := mkw 0x34000a4025006000 0x01a0005201280300 0x7c000fc03f00780e 0x0be0007e01f803c0

def z115 : W := mkw 0x3f6d8ff57fdc7ec3 0x29fb6c7fabfee3f6 0xffff8ffffffc7fff 0xbffffc7fffffe3ff

def z116 : W := mkw 0xbf585f7afddaffa5 0x25fac2fbd7eed7fd 0xfff87fffffffffff 0xffffc3ffffffffff

def z117 : W := mkw 0x1f344e2180000000 0x70f9a2710c000000 0x18380c01c0000010 0x00c1c0600e000000

def z118 : W := mkw 0x002d80854a0c08c2 0x08016c042a506046 0x803f8007c00c00f0 0x1401fc003e006007

def z119 : W := mkw 0x4083b08e02258168 0x02041d8470112c0b 0x8007f006000f80e0 0x54003f8030007c07

def z120 : W := mkw 0x8018500ac80a89a4 0x0400c2805640544d 0x80387007c00f80f0 0x5401c3803e007c07

def z121 : W := mkw 0x1f400f3000000000 0x20fa007980000000 0x5fc00ff800000000 0x0afe007fc0000000

def z122 : W := mkw 0x94bee0002e2f0000 0x9ca5f70001717800 0xbc3ff0003f0f800e 0x4de1ff8001f87c00

def z123 : W := mkw 0x0000000000318328 0x0000000000018c19 0x0000000000f38701 0xe000000000079c38

def z124 : W := mkw 0x60cbb1de6f3debea 0x0b065d8ef379ef5f 0xe7c7f3fe3fffffef 0xff3e3f9ff1ffffff

def z125 : W := mkw 0xbfbeee203eef3401 0xbdfdf77101f779a0 0xbffffc003fffb80f 0xcdffffe001fffdc0

def z126 : W := mkw 0x5f755fbf80000000 0x72fbaafdfc000000 0x58380fffc0000010 0x02c1c07ffe000000

def z127 : W := mkw 0x3f650ff535d07601 0x21fb287fa9ae83b0 0xffff8ffffff07f1f 0xaffffc7fffff83f8

def z128 : W := mkw 0x1424000000000000 0x00a1200000000000 0x9c3f800000000000 0x0ce1fc0000000000

def z129 : W := mkw 0x4083b08e02258168 0x02041d8470112c0b 0xe207f03e008fc7e9 0x7f103f81f0047e3f

def z130 : W := mkw 0x9fbef42afeef9da4 0x9cfdf7a157f77ced 0xfffffc3fffffffff 0xffffffe1ffffffff

def z131 : W := mkw 0x55e7bbdf0335c368 0x72af3ddef819ae1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z132 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0xe20073fe008fc7e9 0x7f10039ff0047e3f

def z133 : W := mkw 0x8b92e00012e70000 0x945c970000973800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z134 : W := mkw 0x5ff77fbf80318328 0x72ffbbfdfc018c19 0xdfffffffc0f38711 0xeefffffffe079c38

def z135 : W := mkw 0xbe3ddeefff8efde6 0x0df1eef77ffc77ef 0xfe3fffffff8fffff 0x7ff1fffffffc7fff

def z136 : W := mkw 0x3f658ff537d47643 0x29fb2c7fa9bea3b2 0x7fc78ff83ff07f0f 0xabfe3c7fc1ff83f8

def z137 : W := mkw 0x5ff7ffbf82258168 0x72ffbffdfc112c0b 0xdfffffffc00f80f0 0x5efffffffe007c07

def z138 : W := mkw 0x404115fec110dfec 0x020208aff60886ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z139 : W := mkw 0x7fc3bffe37f5f769 0x23fe1dfff1bfafbb 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z140 : W := mkw 0x9fbee4203eef1400 0x9cfdf72101f778a0 0xfffffc383fffff0f 0xefffffe1c1fffff8

def z141 : W := mkw 0x000180c403044040 0x00000c0620182202 0xe40783c6070c40ea 0x1f203c1e30386207

def z142 : W := mkw 0x1fb76a8500000000 0x10fdbb5428000000 0xdfffffc7c0000010 0x0efffffe3e000000

def z143 : W := mkw 0xbfbfeac57fef68c2 0x9dfdff562bff7b46 0xffffffc7fffff8ff 0xdffffffe3fffffc7

def z144 : W := mkw 0x0082a00002250000 0x0004150000112800 0x05c7800007700002 0x802e3c00003b8000

def z145 : W := mkw 0xdfffffbffeef9da4 0xfefffffdfff77ced 0xffffffffffffffff 0xffffffffffffffff

def z146 : W := mkw 0x1f650fb500000000 0x20fb287da8000000 0xdfff8fffc0000010 0x0efffc7ffe000000

def z147 : W := mkw 0x3f488f707fdc7ec3 0x29fa447b83fee3f6 0x7fc00ff83ffc7fef 0xbbfe007fc1ffe3ff

def z148 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1fc0000000000000 0x08fe000000000000

def z149 : W := mkw 0x34080a406d086880 0x01a0405203684344 0xfc380fc7ff0c78fe 0x1fe1c07e3ff863c7

def z150 : W := mkw 0x0000800002250000 0x0000040000112800 0x2000000007ff800b 0xc1000000003ffc00

def z151 : W := mkw 0x8018500ac80a89a4 0x0400c2805640544d 0xe238703fc08fc7f9 0x7f11c381fe047e3f

def z152 : W := mkw 0x4001108e00008168 0x020008847000040b 0x00000006000000e0 0x1000000030000007

def z153 : W := mkw 0x9f0880003eef0000 0x8cf8440001f77800 0x3fc000003fff800f 0xc9fe000001fffc00

def z154 : W := mkw 0x4041119e00000000 0x0202088cf0000000 0x400003fe00000000 0x0200001ff0000000

def z155 : W := mkw 0x0a10542a80000000 0x005082a154000000 0xda387c3fc0000010 0x0ed1c3e1fe000000

def z156 : W := mkw 0xbfbeea017eef2882 0x9dfdf7500bf77944 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z157 : W := mkw 0x0034400180000000 0x5001a2000c000000 0x00380001c0000010 0x0001c0000e000000

def z158 : W := mkw 0x000080400335c368 0x000004020019ae1b 0x2000000007ffc7eb 0xf1000000003ffe3f

def z159 : W := mkw 0x3f400f3034c03401 0x21fa007981a601a0 0x5fc00ff838003804 0x0afe007fc1c001c0

def z160 : W := mkw 0x0a10400000000000 0x0050820000000000 0x9a38700000000000 0x0cd1c38000000000

def z161 : W := mkw 0x00010a8500000000 0x0000085428000000 0x40000fc7c0000010 0x0200007e3e000000

def z162 : W := mkw 0x9fbee420feef1c84 0x9cfdf72107f778e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z163 : W := mkw 0x8b58553ad8da9fa5 0x245ac2a9d6c6d4fd 0xfbf87c3ff8fffffd 0xffdfc3e1ffc7ffff

def z164 : W := mkw 0x60411bdf4110ebea 0x030208defa08875f 0x40000fffc0007ff0 0x3200007ffe0003ff

def z165 : W := mkw 0x7fffffffef0c68c2 0x7bffffffff786346 0xffffffffff0c78fe 0x1ffffffffff863c7

def z166 : W := mkw 0xb43ddacfef0ee9e6 0x0da1eed67f78774f 0xfc3fffc7ff0ff8fe 0x5fe1fffe3ff87fc7

def z167 : W := mkw 0x40f77fbf80000000 0x7207bbfdfc000000 0xc03fffffc0000010 0x0601fffffe000000

def z168 : W := mkw 0x8092600000230000 0x9404930000011800 0x0000700000038000 0x4000038000001c00

def z169 : W := mkw 0x002d80854a0c08c2 0x08016c042a506046 0xf83f8c07f80c78fc 0x1fc1fc603fc063c7

def z170 : W := mkw 0x8a18d46adbbfdfec 0x0450c6a356ddfeff 0xfa387c3fffffffff 0xffd1c3e1ffffffff

def z171 : W := mkw 0x9fbee0007eef9da4 0x9cfdf70003f77ced 0xbffff0003fffffef 0xfdffff8001ffffff

def z172 : W := mkw 0x0a00042010801400 0x00500021008400a0 0x0200003800800701 0x20100001c0040038

def z173 : W := mkw 0x40c2311a00318328 0x02061188d0018c19 0xe3c0703e00ffc7e9 0xff1e0381f007fe3f

def z174 : W := mkw 0x2000004025506201 0x01000002012a8310 0x0000000007700002 0x80000000003b8000

def z175 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0x240783c03f0c78ee 0x11203c1e01f863c7

def z176 : W := mkw 0x9fbfe0c43fef4040 0x9cfdff0621ff7a02 0xfffff3c63fffc0ef 0xdfffff9e31fffe07

def z177 : W := mkw 0x2000004025006000 0x0100000201280300 0x200000003f00780e 0x0100000001f803c0

def z178 : W := mkw 0x342c8a402f0c6000 0x09a1645201786300 0xfc3f8fc03f0c780e 0x0fe1fc7e01f863c0

def z179 : W := mkw 0x0a10542a80008120 0x005082a154000409 0xfa387c3fc08fc7f9 0x7fd1c3e1fe047e3f

def z180 : W := mkw 0x0a10442080000000 0x0050822104000000 0x18380c01c0000010 0x00c1c0600e000000

def z181 : W := mkw 0x1fb6e00026650000 0x98fdb70001332800 0x9ffff00007700002 0x8cffff80003b8000

def z182 : W := mkw 0x3f3c4e21ec082882 0x79f9e2710f604144 0x18380c01f8003814 0x00c1c0600fc001c0

def z183 : W := mkw 0x8a18542a988a9524 0x0450c2a154c454a9 0xba387038388f870d 0x6dd1c381c1c47c38

def z184 : W := mkw 0x40c3b19e02258168 0x02061d8cf0112c0b 0xc7c7f3fe000f80e0 0x5e3e3f9ff0007c07

def z185 : W := mkw 0x1fb6600034c00000 0x10fdb30001a60000 0xbffff0003ff0000f 0x8dffff8001ff8000

def z186 : W := mkw 0x8a184420d88a9da4 0x0450c22106c454ed 0x38380c01f88ffffd 0x71c1c0600fc47fff

def z187 : W := mkw 0x800880007eef9da4 0x8c00440003f77ced 0x200000003fffffef 0xf100000001ffffff

def z188 : W := mkw 0xdfbff08fbeef0000 0xdefdff847df77800 0xbffff007ffff801f 0xcdffff803ffffc00

def z189 : W := mkw 0x800800003cca0000 0x8c00400001e65000 0x0000000038000004 0x0000000001c00000

def z190 : W := mkw 0x4bc3b5fe13f5d769 0x225e1daff09faebb 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z191 : W := mkw 0x0040015001104200 0x0002000a80088210 0x67c003f807f0470b 0xab3e001fc03f8238

def z192 : W := mkw 0x1f400f3034c00000 0x20fa007981a60000 0x7fc00ff83ff0000f 0x8bfe007fc1ff8000

def z193 : W := mkw 0x3f000a4035c06000 0x01f8005201ae0300 0x7fc00fc03ff0780f 0x8bfe007e01ff83c0

def z194 : W := mkw 0x15a6200000000000 0x10ad310000000000 0x05c7800000000000 0x002e3c0000000000

def z195 : W := mkw 0x40afb08f4a2d89ea 0x0a057d847a516c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z196 : W := mkw 0x34258ac527046042 0x09a12c5629382302 0xe40783c6070c40ea 0x1f203c1e30386207

def z197 : W := mkw 0x142d80c42f0c4040 0x08a16c0621786202 0xfc3f83c63f0c40ee 0x1fe1fc1e31f86207

def z198 : W := mkw 0x0001808402040040 0x00000c0420102002 0x80078006000c00e0 0x14003c0030006007

def z199 : W := mkw 0x0b40053010d01601 0x205a0029808680b0 0x03c0003800f00701 0xa01e0001c0078038

def z200 : W := mkw 0x0a18542ac8080880 0x0050c2a156404044 0xfa387c3ff80c78fc 0x1fd1c3e1ffc063c7

def z201 : W := mkw 0x00b6600000000000 0x1005b30000000000 0x803ff00000000000 0x0401ff8000000000

def z202 : W := mkw 0x9fbef00afeef89a4 0x9cfdf78057f77c4d 0xbffff007ffff80ff 0xddffff803ffffc07

def z203 : W := mkw 0x4ad375be80000000 0x02569badf4000000 0xdfffffffc0000010 0x0efffffffe000000

def z204 : W := mkw 0x342d0ac56d0868c2 0x09a168562b684346 0x58380fc7f80078f4 0x12c1c07e3fc003c7

def z205 : W := mkw 0x142d8a852e0c0000 0x08a16c5429706000 0xfc3f8fc7ff0c001e 0x0fe1fc7e3ff86000

def z206 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0x1a387c39f883bf15 0x60d1c3e1cfc41df8

def z207 : W := mkw 0x55e72b9500000000 0x72af395ca8000000 0xddff8fc7c0000010 0x0eeffc7e3e000000

def z208 : W := mkw 0x00400f3000000000 0x2002007980000000 0x40000ff800000000 0x0200007fc0000000

def z209 : W := mkw 0x3e2d8ee57f8c7cc2 0x09f16c772bfc63e6 0xfe3f8fffff8c7fff 0x3ff1fc7ffffc63ff

def z210 : W := mkw 0x7ff77fffa5506201 0x73ffbbfffd2a8310 0xdfffffffc7700012 0x8efffffffe3b8000

def z211 : W := mkw 0x34000a4035d07601 0x01a0005201ae83b0 0x7c000fc03ff07f0f 0xabe0007e01ff83f8

def z212 : W := mkw 0x54651fbf80000000 0x62a328fdfc000000 0xdc3f8fffc0000010 0x0ee1fc7ffe000000

def z213 : W := mkw 0x2b400f7011d07601 0x215a007b808e83b0 0x43c00ff800f07f01 0xa21e007fc00783f8

def z214 : W := mkw 0x4bd37fbf80000000 0x725e9bfdfc000000 0x43c07fffc0000010 0x021e03fffe000000

def z215 : W := mkw 0x40c3319e00318328 0x0206198cf0018c19 0xc7c7f3fe00f38701 0xee3e3f9ff0079c38

def z216 : W := mkw 0x54efb1de2f3dc368 0x0aa77d8ef179ee1b 0xfffff3fe3fffc7ef 0xffffff9ff1fffe3f

def z217 : W := mkw 0x0000100a00008120 0x0000008050000409 0x4000003e000047e0 0x32000001f000023f

def z218 : W := mkw 0x40c3b1de03354248 0x02061d8ef019aa12 0xc7c7f3fe07700002 0x8e3e3f9ff03b8000

def z219 : W := mkw 0x14250a8500000000 0x00a1285428000000 0x040783c000000000 0x00203c1e00000000

def z220 : W := mkw 0x9e3cd42afe8e9da4 0x0cf1e6a157f474ed 0xfe3ffc3fff8fffff 0x7ff1ffe1fffc7fff

def z221 : W := mkw 0x40c33fbf80000000 0x620619fdfc000000 0xc7c7ffffc0000010 0x0e3e3ffffe000000

def z222 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z223 : W := mkw 0xdff77fbf90e30000 0xf6ffbbfdfc871800 0xdfffffffc0f38011 0xcefffffffe079c00

def z224 : W := mkw 0x346d8bd56f1c6ac2 0x09a36c5eab78e356 0xffff8ffffffc7fff 0xbffffc7fffffe3ff

def z225 : W := mkw 0x60411fff81107601 0x630208fffc0883b0 0x40000fffc0007f10 0x2200007ffe0003f8

def z226 : W := mkw 0x0000142ac0009da4 0x000000a1560004ed 0xe2007c3fc08ffff9 0x7f1003e1fe047fff

def z227 : W := mkw 0x0b40053000000000 0x205a002980000000 0x03c0003800000000 0x001e0001c0000000

def z228 : W := mkw 0x34250ac525006000 0x01a1285629280300 0xfc3f8fc7ff00781e 0x0fe1fc7e3ff803c0

def z229 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0x843f83c7c70c00f2 0x1421fc1e3e386007

def z230 : W := mkw 0x9fbeee21beef0000 0xfcfdf7710df77800 0xbffffc01ffff801f 0xcdffffe00ffffc00

def z231 : W := mkw 0xbe185e6afd8afda4 0x05f0c2f357ec57ed 0xfe387fffff8fffff 0x7ff1c3fffffc7fff

def z232 : W := mkw 0xcbda753ad88a9da4 0x765ed3a9d6c454ed 0xfbf87c3ff88ffffd 0x7fdfc3e1ffc47fff

def z233 : W := mkw 0x40410b9500000000 0x6202085ca8000000 0x000003c000000000 0x0000001e00000000

def z234 : W := mkw 0x60c3bbdf4335ebea 0x03061ddefa19af5f 0xe7c7ffffc7fffffb 0xff3e3ffffe3fffff

def z235 : W := mkw 0xdfff7fbfd88a9da4 0x76fffbfdfec454ed 0xfffffffff88ffffd 0x7fffffffffc47fff

def z236 : W := mkw 0x8008142ad88a9da4 0x040040a156c454ed 0x60000c3ff88ffffd 0x73000061ffc47fff

def z237 : W := mkw 0x8a19d4eedb8edde4 0x0450cea776dc76ef 0xfe3fffffff8fffff 0x7ff1fffffffc7fff

def z238 : W := mkw 0x35a7aac527656042 0x99ad3d56293b2b02 0x05c783c007700002 0x802e3c1e003b8000

def z239 : W := mkw 0x54e7bbdf0335c368 0x02a73ddef819ae1b 0xffffffffc7ffc7fb 0xfffffffffe3ffe3f

def z240 : W := mkw 0x95bee0002e6f0000 0x9cadf70001737800 0x85fff000077f8002 0xc42fff80003bfc00

def z241 : W := mkw 0x74efabd56f3d6aca 0x0ba77d5eab79eb56 0xfdff8fc7ff7c78fe 0x9feffc7e3ffbe3c7

def z242 : W := mkw 0x1fb66e2180000000 0x70fdb3710c000000 0x9ffffc01c0000010 0x0cffffe00e000000

def z243 : W := mkw 0x1f400f3010d01601 0x20fa0079808680b0 0x5fc00ff800f00701 0xaafe007fc0078038

def z244 : W := mkw 0x3f2c0e217cc83c83 0x29f960710be641e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z245 : W := mkw 0x15a6a00026650000 0x98ad350001332800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z246 : W := mkw 0x75e7abd527046042 0x7baf3d5ea9382302 0x05c783c007000002 0x002e3c1e00380000

def z247 : W := mkw 0x40cbb1de4b3dcbe8 0x02065d8ef259ee5f 0xffffffffffffffff 0xffffffffffffffff

def z248 : W := mkw 0x14258ac503044040 0x00a12c5628182202 0xfc3f8fc7c70c40fa 0x1fe1fc7e3e386207

def z249 : W := mkw 0x9e3cc0003e8e0000 0x0cf1e60001f47000 0xbe3ff0003f8f800f 0x4df1ff8001fc7c00

def z250 : W := mkw 0xdfff7fbfc80a89a4 0x76fffbfdfe40544d 0xdfffffffc00f80f0 0x5efffffffe007c07

def z251 : W := mkw 0x1f400f3010801400 0x20fa0079808400a0 0x7fc00ff838807f0d 0x2bfe007fc1c403f8

def z252 : W := mkw 0x1f40053034d01601 0x20fa002981a680b0 0x3fc000383ff0070f 0xa9fe0001c1ff8038

def z253 : W := mkw 0x3f000e6035c07401 0x21f8007301ae03a0 0x7c000fc03f00780e 0x0be0007e01f803c0

def z254 : W := mkw 0x15400b1000000000 0x20aa005880000000 0x05c003c000000000 0x002e001e00000000

def z255 : W := mkw 0x9f3c5e2bd88a9da4 0x74f9e2f15ec454ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z256 : W := mkw 0x0000000000000000 0x0000000000000000 0x78000c003800780c 0x0bc0006001c003c0

def z257 : W := mkw 0x000880004a0c08c2 0x0800440002506046 0x00000000000c00e0 0x1000000000006007

def z258 : W := mkw 0x8a10400010820000 0x0450820000841000 0x0200700000838001 0x4010038000041c00

def z259 : W := mkw 0x5ff7ffbf82250000 0x72ffbffdfc112800 0xffffffffc7ff801b 0xcffffffffe3ffc00

def z260 : W := mkw 0x9fbfea853eef0000 0x9cfdff5429f77800 0xffffffc7ffff801f 0xcffffffe3ffffc00

def z261 : W := mkw 0x0000800026650000 0x8800040001332800 0x0000000007700002 0x80000000003b8000

def z262 : W := mkw 0x0040053000101601 0x20020029800080b0 0x0000003800000700 0x20000001c0000038

def z263 : W := mkw 0x5ff6753a80000000 0x72ffb3a9d4000000 0x9ffff03800000000 0x0cffff81c0000000

def z264 : W := mkw 0x3f344e21b4c03401 0x71f9a2710da601a0 0x18380c01f8003814 0x00c1c0600fc001c0

def z265 : W := mkw 0xc0bf708fc80a89a4 0x5605fb847e40544d 0x803ff007c00f80f0 0x5401ff803e007c07

def z266 : W := mkw 0x40c3b19e02358368 0x02061d8cf011ac1b 0x83c7f03e00ff87e1 0xf41e3f81f007fc3f

def z267 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0x22007038388fffed 0x71100381c1c47fff

def z268 : W := mkw 0xaa195eefd98afde6 0x0550caf77ecc57ef 0xfa387ffff88ffffd 0x7fd1c3ffffc47fff

def z269 : W := mkw 0xc0dbf1decb3fcbec 0x0606df8ef659fe5f 0xe7fff3ffc7ffc7fb 0xff3fff9ffe3ffe3f

def z270 : W := mkw 0x0b40057011d05601 0x205a002b808e82b0 0x67c003f807f0470b 0xab3e001fc03f8238

def z271 : W := mkw 0x35400b5025506201 0x21aa005a812a8310 0x7dc00fc03f70780e 0x8bee007e01fb83c0

def z272 : W := mkw 0x1f345e2b80000000 0x70f9a2f15c000000 0xda387c3fc0000010 0x0ed1c3e1fe000000

def z273 : W := mkw 0xaa18546afddaffa5 0x0550c2a357eed7fd 0xfa387c3fffffffff 0xffd1c3e1ffffffff

def z274 : W := mkw 0x60c3bffe0335f769 0x23061dfff019afbb 0xe7c7fffe07ffffeb 0xff3e3ffff03fffff

def z275 : W := mkw 0x800880405bbfdfec 0x0400440202ddfeff 0x200000003fffffef 0xf100000001ffffff

def z276 : W := mkw 0x7fd27f7ab5d07601 0x73fe93fbd5ae83b0 0x7fc07ff83ff07f0f 0xabfe03ffc1ff83f8

def z277 : W := mkw 0x15aea0002e6d0000 0x98ad750001736800 0xbdff80003f7c000e 0x8deffc0001fbe000

def z278 : W := mkw 0xcbd2753a90e30000 0xf65e93a9d4871800 0x03c0703800f38001 0xc01e0381c0079c00

def z279 : W := mkw 0x342c0a416d086882 0x09a160520b684344 0x7c380fc1ff00781e 0x0be1c07e0ff803c0

def z280 : W := mkw 0x7ff77fff81107601 0x73ffbbfffc0883b0 0xdfffffffc0007f10 0x2efffffffe0003f8

def z281 : W := mkw 0x40efb1df4b3dcbea 0x0a077d8efa59ee5f 0xe7fff3ffc7ffc7fb 0xff3fff9ffe3ffe3f

def z282 : W := mkw 0x0008100a480889a0 0x000040805240444d 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z283 : W := mkw 0x20000a0140002882 0x010000500a000144 0x00000c01c0003810 0x000000600e0001c0

def z284 : W := mkw 0x3f400f7025006000 0x21fa007b81280300 0x7fc00ff83f00780e 0x0bfe007fc1f803c0

def z285 : W := mkw 0x0040011000000000 0x0002000880000000 0x47c003f800000000 0x0a3e001fc0000000

def z286 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0x98387c07f80fb8f4 0x54c1c3e03fc07dc7

def z287 : W := mkw 0x9f585f3ad88a9da4 0x24fac2f9d6c454ed 0xfff87ffff88ffffd 0x7fffc3ffffc47fff

def z288 : W := mkw 0xb42d8ac57fef68c2 0x8da16c562bff7b46 0xfc3f8fc7fffff8ff 0xdfe1fc7e3fffffc7

def z289 : W := mkw 0xa00880407f8efde6 0x0d00440203fc77ef 0x200000003f8fffef 0x7100000001fc7fff

def z290 : W := mkw 0x3f408f7037f5f769 0x21fa047b81bfafbb 0x7fc00ff83fffffef 0xfbfe007fc1ffffff

def z291 : W := mkw 0x4040111a00108328 0x02020088d0008419 0x0000003800000700 0x20000001c0000038

def z292 : W := mkw 0xbf7c4f703dda7601 0xbdfbe27b81eed3b0 0x7ff80ff83ff07f0f 0xabffc07fc1ff83f8

def z293 : W := mkw 0xc0cbb1de3fffc368 0x8e065d8ef1fffe1b 0xe7c7f3fe3fffc7ef 0xff3e3f9ff1fffe3f

def z294 : W := mkw 0x4082300a00218128 0x0204118050010c09 0x0000700000038000 0x4000038000001c00

def z295 : W := mkw 0x3f6c0f717dd87e83 0x29fb607b8beec3f4 0x7ff80ff9fff07f1f 0xabffc07fcfff83f8

def z296 : W := mkw 0x9fbee0007eef0880 0x9cfdf70003f77844 0xfffffc07fffff8ff 0xdfffffe03fffffc7

def z297 : W := mkw 0x0082a00002250000 0x0004150000112800 0x8007f000000f8000 0x44003f8000007c00

def z298 : W := mkw 0x3e3ddeefef0c68c2 0x09f1eef77f786346 0xfe3fffffff0c78fe 0x1ff1fffffff863c7

def z299 : W := mkw 0x00010085400008c2 0x000008042a000046 0x00000007c00000f0 0x100000003e000007

def z300 : W := mkw 0x20011eefc100fde6 0x010008f77e0807ef 0x40000fffc0007ff0 0x3200007ffe0003ff

def z301 : W := mkw 0x3f401f7a35d0f721 0x21fa00fbd1ae87b9 0xffc07ffe3fffffef 0xfffe03fff1ffffff

def z302 : W := mkw 0x8018500ac80a89a4 0x0400c2805640544d 0xf8387c07f80ff8fc 0x5fc1c3e03fc07fc7

def z303 : W := mkw 0x1e355eaf80000000 0x00f1aaf57c000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z304 : W := mkw 0x0040015001104200 0x0002000a80088210 0x05c003c007700002 0x802e001e003b8000

def z305 : W := mkw 0x0040115a0110c320 0x0002008ad0088619 0xe7c073fe07ffc7eb 0xff3e039ff03ffe3f

def z306 : W := mkw 0x55e7a1d427754248 0x9aaf3d0ea13baa12 0x05c783c007700002 0x802e3c1e003b8000

def z307 : W := mkw 0x40c2b15a0335c368 0x0206158ad019ae1b 0x23c0703807ffc7eb 0xf11e0381c03ffe3f

def z308 : W := mkw 0x34000a4025006000 0x01a0005201280300 0x040003c007000002 0x0020001e00380000

def z309 : W := mkw 0x8a10442090821404 0x04508221048410a0 0x0000000000000000 0x0000000000000000

def z310 : W := mkw 0xdffff19e3eef0000 0x9effff8cf1f77800 0xfffff3fe3fff800f 0xcfffff9ff1fffc00

def z311 : W := mkw 0x3f00004035d07601 0x01f8000201ae83b0 0x3fc000003ff07f0f 0xa9fe000001ff83f8

def z312 : W := mkw 0xca595fbfd88a9da4 0x6652cafdfec454ed 0xfa387ffff88ffffd 0x7fd1c3ffffc47fff

def z313 : W := mkw 0x000180c40335c368 0x00000c062019ae1b 0xe40783c607ffc7eb 0xff203c1e303ffe3f

def z314 : W := mkw 0x9f3c40003cca0000 0x9cf9e20001e65000 0x3ff800003ff0000f 0x89ffc00001ff8000

def z315 : W := mkw 0xc0bff08e0a2f8168 0x9e05ff8470517c0b 0x803ff006000f80e0 0x5401ff8030007c07

def z316 : W := mkw 0x7fc23f7a35f1f729 0x23fe11fbd1af8fb9 0x7fc07ff83ff3ff0f 0xebfe03ffc1ff9ff8

def z317 : W := mkw 0xbf185e2afccabda5 0x25f8c2f157e655ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z318 : W := mkw 0x80184000080a0000 0x0400c20000405000 0x80387000000f8000 0x4401c38000007c00

def z319 : W := mkw 0x35e6ab5027756201 0xb9af355a813bab10 0x05c783c007700002 0x802e3c1e003b8000

def z320 : W := mkw 0x00000e2180000000 0x600000710c000000 0x00000c01c0000010 0x000000600e000000

def z321 : W := mkw 0xbf488f703fff7601 0xadfa447b81fffbb0 0x7fc00ff83fffff0f 0xebfe007fc1fffff8

def z322 : W := mkw 0x0025808502040042 0x08012c0428102002 0x0007800000000000 0x00003c0000000000

def z323 : W := mkw 0x002d80c54b0c48c2 0x08016c062a586246 0xe43f83c7c70c40fa 0x1f21fc1e3e386207

def z324 : W := mkw 0x3f410ff575d07ec3 0x21fa087fabae83f6 0x7fc00ffffff07fff 0xbbfe007fffff83ff

def z325 : W := mkw 0x80080000588a1c84 0x0400400002c450e4 0x0000000038003804 0x0000000001c001c0

def z326 : W := mkw 0x0000000010801400 0x00000000008400a0 0x2000000038807f0d 0x2100000001c403f8

def z327 : W := mkw 0x746d9fffef0c68c2 0x6ba36cffff786346 0xfc3f8fffff0c78fe 0x1fe1fc7ffff863c7

def z328 : W := mkw 0x0a10542ac0009da4 0x005082a1560004ed 0xda387c3fc0007ff0 0x3ed1c3e1fe0003ff

def z329 : W := mkw 0x34000a0024002000 0x01a0005001200100 0x18000c0038003804 0x00c0006001c001c0

def z330 : W := mkw 0x0000000000000000 0x0000000000000000 0xa2007000008f8009 0x4d10038000047c00

def z331 : W := mkw 0x35afaac56f6d68c2 0x99ad7d562b7b6b46 0xfdff8fc7ff7c78fe 0x9feffc7e3ffbe3c7

def z332 : W := mkw 0xdfffffffdbbfdfec 0x76fffffffeddfeff 0xffffffffffffffff 0xffffffffffffffff

def z333 : W := mkw 0xdfff7fbfbcca0000 0xfefffbfdfde65000 0xdffffffff8000014 0x0effffffffc00000

def z334 : W := mkw 0x0b10442080000000 0x7058822104000000 0x0000000000000000 0x0000000000000000

def z335 : W := mkw 0xa00880403fff7601 0x8d00440201fffbb0 0x200000003fffff0f 0xe100000001fffff8

def z336 : W := mkw 0x40c3b19e02250000 0x02061d8cf0112800 0xe7c7f3fe07ff800b 0xcf3e3f9ff03ffc00

def z337 : W := mkw 0x7fffffffef3debea 0x7bffffffff79ef5f 0xffffffffffffffff 0xffffffffffffffff

def z338 : W := mkw 0x55f77b9f80000000 0x72afbbdcfc000000 0x85fff3c7c0000010 0x042fff9e3e000000

def z339 : W := mkw 0xbe3c4e21fc8a3c86 0x0df1e2710fe451e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z340 : W := mkw 0x202d80c56f0c68c2 0x09016c062b786346 0xa03f8007ff0c78fe 0x1501fc003ff863c7

def z341 : W := mkw 0x4ac3b5fe13b5d768 0x02561daff09daebb 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z342 : W := mkw 0x9f3c4e21d88a1c84 0x74f9e2710ec450e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z343 : W := mkw 0x5ff77fbf90d01601 0x72ffbbfdfc8680b0 0xdfffffffc0f00711 0xaefffffffe078038

def z344 : W := mkw 0x7ff77fbfb4c03401 0x73ffbbfdfda601a0 0xdffffffff8003814 0x0effffffffc001c0

def z345 : W := mkw 0x2a00046035d07601 0x0150002301ae83b0 0x7a000c383ff07f0f 0xabd00061c1ff83f8

def z346 : W := mkw 0x20000a4001006000 0x0100005200080300 0x40000fc000007800 0x0200007e000003c0

def z347 : W := mkw 0xffffffffff8efde6 0x7ffffffffffc77ef 0xffffffffff8fffff 0x7ffffffffffc7fff

def z348 : W := mkw 0x0000800002040000 0x0000040000102000 0xa4078000070c000a 0x0d203c0000386000

def z349 : W := mkw 0x1f40015035d04200 0x00fa000a81ae8210 0x7fc003f83ff0470f 0xabfe001fc1ff8238

def z350 : W := mkw 0x0a10542a80000000 0x005082a154000000 0x0200703800000000 0x00100381c0000000

def z351 : W := mkw 0x2040015035d07601 0x0102000a81ae83b0 0x67c003f83ff07f0f 0xab3e001fc1ff83f8

def z352 : W := mkw 0x5ff76fb580000000 0x72ffbb7dac000000 0x1dff8fc1c0000010 0x00effc7e0e000000

def z353 : W := mkw 0x1f2c80003ecc0000 0x08f9640001f66000 0xbfff80003ffc000f 0x8dfffc0001ffe000

def z354 : W := mkw 0xcabf74afd88a9da4 0x5655fba57ec454ed 0xfa3ffc3ff88ffffd 0x7fd1ffe1ffc47fff

def z355 : W := mkw 0x14240a0100000000 0x00a1205008000000 0x18380c01c0000010 0x00c1c0600e000000

def z356 : W := mkw 0x342c0a016c082882 0x09a160500b604144 0xf8380c07f80c78fc 0x1fc1c0603fc063c7

def z357 : W := mkw 0x60411ffe0110f769 0x230208fff00887bb 0x40000ffe00007fe0 0x3200007ff00003ff

def z358 : W := mkw 0x3f000e6035d07601 0x21f8007301ae83b0 0x38000c003ff07f0f 0xa1c0006001ff83f8

def z359 : W := mkw 0xdffff5feffffdfec 0x9effffaff7fffeff 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x0b00042010c01401 0x20580021008600a0 0x0000000000000000 0x0000000000000000

def z361 : W := mkw 0xffffffffbfff7601 0xfffffffffdfffbb0 0xffffffffffffff1f 0xeffffffffffffff8

def z362 : W := mkw 0x746d9bdf6f1cebea 0x0ba36cdefb78e75f 0xfc3f8fffff0c7ffe 0x3fe1fc7ffff863ff

def z363 : W := mkw 0x5ff67f3b80000000 0x72ffb3f9dc000000 0x1bf87c39c0000010 0x00dfc3e1ce000000

def z364 : W := mkw 0xbfd26f7035f37601 0xb5fe937b81af9bb0 0x7fc07ff83ff3ff0f 0xebfe03ffc1ff9ff8

def z365 : W := mkw 0x55e7abd503354248 0x72af3d5ea819aa12 0x05c783c007700002 0x802e3c1e003b8000

def z366 : W := mkw 0x80080000588a9da4 0x0400400002c454ed 0xf8380c07f88ffffd 0x7fc1c0603fc47fff

def z367 : W := mkw 0x5ff7719e00000000 0x12ffbb8cf0000000 0xdffff3fe00000000 0x0effff9ff0000000

def z368 : W := mkw 0x1f354ea580000000 0x70f9aa752c000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z369 : W := mkw 0x5fc33fbe00000000 0x22fe19fdf0000000 0xdfc7fffe00000000 0x0efe3ffff0000000

def z370 : W := mkw 0x74bffacfef0c68c2 0x5ba5ffd67f786346 0xfc3fffc7ff0c78fe 0x1fe1fffe3ff863c7

def z371 : W := mkw 0x0025008500000000 0x0001280428000000 0x803f8007c0000010 0x0401fc003e000000

def z372 : W := mkw 0x8b50553a90d29725 0x245a82a9d48694b9 0x03c0703800f38701 0xe01e0381c0079c38

def z373 : W := mkw 0xcada753ad8bb9fac 0x0656d3a9d6c5dcfd 0xfbf87c3ff8fffffd 0xffdfc3e1ffc7ffff

def z374 : W := mkw 0xdffef11a3eff8328 0x9efff788d1f7fc19 0xbffff0383fff870f 0xedffff81c1fffc38

def z375 : W := mkw 0x8b9ae0003eef0000 0x9c5cd70001f77800 0x23c070003fff800f 0xc11e038001fffc00

def z376 : W := mkw 0xbffeff7affffffa5 0xbdfff7fbd7fffffd 0xffffffffffffffff 0xffffffffffffffff

def z377 : W := mkw 0x4ab774af80000000 0x5255bba57c000000 0xda3ffc3fc0000010 0x0ed1ffe1fe000000

def z378 : W := mkw 0xbfbee0403fff7601 0x9dfdf70201fffbb0 0xbffff0003fffff0f 0xedffff8001fffff8

def z379 : W := mkw 0x4ad3f5fe8335c368 0x02569faff419ae1b 0xffffffffc7ffc7fb 0xfffffffffe3ffe3f

def z380 : W := mkw 0x2000804027046042 0x0900040201382302 0x0000000007000002 0x0000000000380000

def z381 : W := mkw 0x9f92600034e30000 0x94fc930001a71800 0x3fc070003ff3800f 0xc9fe038001ff9c00

def z382 : W := mkw 0x1400000024000000 0x00a0000001200000 0x3c0000003f00000e 0x09e0000001f80000

def z383 : W := mkw 0x3f3dcee5ef0c68c2 0x79f9ee772f786346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z384 : W := mkw 0x00000420c0001c84 0x00000021060000e4 0x00000c01c0003810 0x000000600e0001c0

def z385 : W := mkw 0x34258ac5670468c2 0x09a12c562b382346 0x44078fc7c70078f2 0x12203c7e3e3803c7

def z386 : W := mkw 0x40c2311a00000000 0x02061188d0000000 0x03c0703800000000 0x001e0381c0000000

def z387 : W := mkw 0x0a00142a10809520 0x005000a1508404a9 0xfa007c3e388fffed 0x7fd003e1f1c47fff

def z388 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x1dff80003f700006 0x80effc0001fb8000

def z389 : W := mkw 0x0000100a00008120 0x0000008050000409 0x80007006000f80e0 0x5400038030007c07

def z390 : W := mkw 0x40c2315a0131c328 0x0206118ad0098e19 0x67c073f807f3c70b 0xeb3e039fc03f9e38

def z391 : W := mkw 0x9e3d5eafd88a9da4 0x04f1eaf57ec454ed 0xfe3ffffff88ffffd 0x7ff1ffffffc47fff

def z392 : W := mkw 0x200800006c082882 0x0900400003604144 0x0000000038003804 0x0000000001c001c0

def z393 : W := mkw 0x0000004001004000 0x0000000200080200 0x640003c00700400a 0x0b20001e00380200

def z394 : W := mkw 0x4040153a80000000 0x620200a9d4000000 0x0000003800000000 0x00000001c0000000

def z395 : W := mkw 0x8b9a742ad8eb9da4 0x945cd3a156c75ced 0xfbf87c3ff8fffffd 0xffdfc3e1ffc7ffff

def z396 : W := mkw 0x2000004001107601 0x01000002000883b0 0x0000000000007f00 0x20000000000003f8

def z397 : W := mkw 0x8a18500ad88a89a4 0x0450c28056c4544d 0xba387007f88f80fd 0x5dd1c3803fc47c07

def z398 : W := mkw 0x3f744f71b5d07601 0x71fba27b8dae83b0 0x7ff80ff9fff07f1f 0xabffc07fcfff83f8

def z399 : W := mkw 0x8018500ad88a9da4 0x0400c28056c454ed 0xa0387007f88ffffd 0x7501c3803fc47fff

def z400 : W := mkw 0x74afbacf6f2de9ea 0x0ba57dd67b796f4f 0xfc3fffc7ff0ff8fe 0x5fe1fffe3ff87fc7

def z401 : W := mkw 0x8000000010829524 0x04000000008414a9 0x0000000000838701 0x6000000000041c38

def z402 : W := mkw 0x80080000480a89a4 0x040040000240544d 0x00000000000f80e0 0x5000000000007c07

def z403 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0xc007f3fe000fc7e0 0x76003f9ff0007e3f

def z404 : W := mkw 0xcbd2753a90829524 0x765e93a9d48414a9 0x03c0703800838701 0x601e0381c0041c38

def z405 : W := mkw 0x55e73fbf80000000 0x72af39fdfc000000 0x45c78fffc0000010 0x022e3c7ffe000000

def z406 : W := mkw 0x0040011000100200 0x0002000880008010 0x03c0003800f00701 0xa01e0001c0078038

def z407 : W := mkw 0x5f411fbf80000000 0x62fa08fdfc000000 0x5fc00fffc0000010 0x0afe007ffe000000

def z408 : W := mkw 0x808aa0003eef0000 0x8c04550001f77800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z409 : W := mkw 0xb42d8ac57f8efde6 0x0da16c562bfc77ef 0xfc3f8fc7ff8fffff 0x7fe1fc7e3ffc7fff

def z410 : W := mkw 0x0008142ac8089da4 0x000040a1564044ed 0xf8380c3ff80c7ffc 0x3fc1c061ffc063ff

def z411 : W := mkw 0x0a00000010800000 0x0050000000840000 0x3a0000003880000d 0x09d0000001c40000

def z412 : W := mkw 0x3f6c8f703fdc7601 0x29fb647b81fee3b0 0xffff8ff83ffc7f0f 0xaffffc7fc1ffe3f8

def z413 : W := mkw 0xbf584f70fdda7e85 0x25fac27b87eed3f4 0x7ff80ff9fff07f1f 0xabffc07fcfff83f8

def z414 : W := mkw 0x35400b5025506201 0x21aa005a812a8310 0x67c003f807f0470b 0xab3e001fc03f8238

def z415 : W := mkw 0xbf7ddfffffdeffe7 0x2dfbeefffffef7ff 0xffffffffffffffff 0xffffffffffffffff

def z416 : W := mkw 0x40411fff8110c368 0x620208fffc08861b 0x40000fffc00047f0 0x3200007ffe00023f

def z417 : W := mkw 0x0082200000000000 0x0004110000000000 0x87c7f00000000000 0x0c3e3f8000000000

def z418 : W := mkw 0xcadbf1de1bbfc368 0x0656df8ef0ddfe1b 0xfffff3fe3fffc7ef 0xffffff9ff1fffe3f

def z419 : W := mkw 0x40b7f08f82258168 0x5205bf847c112c0b 0x803ff007c00f80f0 0x5401ff803e007c07

def z420 : W := mkw 0x000000400110c368 0x000000020008861b 0x00000000000047e0 0x300000000000023f

def z421 : W := mkw 0xca5955fed99adfec 0x0652caaff6ccd6ff 0xfa387ffff88ffffd 0x7fd1c3ffffc47fff

def z422 : W := mkw 0x20400f7035d07601 0x2102007b81ae83b0 0x60000ff83ff07f0f 0xa300007fc1ff83f8

def z423 : W := mkw 0x9fb6e00036e70000 0x9cfdb70001b73800 0x07c7f00007f38003 0xc03e3f80003f9c00

def z424 : W := mkw 0x0182200000610000 0x900c110000030800 0x01c0000000700000 0x800e000000038000

def z425 : W := mkw 0x8b9a600018eb0000 0x945cd30000c75800 0xbbf8700038ff800d 0xcddfc38001c7fc00

def z426 : W := mkw 0x342d8ac56f3debea 0x09a16c562b79ef5f 0xfc3f8fc7ffffffff 0xffe1fc7e3fffffff

def z427 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x1dc00fc03f703806 0x80ee007e01fb81c0

def z428 : W := mkw 0x7ff77fffa5006000 0x73ffbbfffd280300 0xffffffffff00781e 0x0ffffffffff803c0

def z429 : W := mkw 0x20000040410068c2 0x0100000202080346 0x00000000000078e0 0x10000000000003c7

def z430 : W := mkw 0x3f2d8ee57fcc7cc3 0x29f96c772bfe63e6 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z431 : W := mkw 0x8bd2653010f31601 0xb45e9329808798b0 0x03c0703800f38701 0xe01e0381c0079c38

def z432 : W := mkw 0x404101d401104248 0x0202080ea0088212 0x000003c000000000 0x0000001e00000000

def z433 : W := mkw 0x4083b08e02258168 0x02041d8470112c0b 0xa7c7f00607ff80eb 0xdd3e3f80303ffc07

def z434 : W := mkw 0xc09bf08eca2f89ec 0x0604df8476517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z435 : W := mkw 0x20018ac5430468c2 0x01000c562a182346 0xe4078fc7c70c78fa 0x1f203c7e3e3863c7

def z436 : W := mkw 0x342d8ac52f0c6042 0x09a16c5629786302 0xbc3f83c03f0c000e 0x0de1fc1e01f86000

def z437 : W := mkw 0x0008000048080880 0x0000400002404044 0x18380c01f8003814 0x00c1c0600fc001c0

def z438 : W := mkw 0x40f7f1df8335c368 0x5207bf8efc19ae1b 0xe7fff3ffc7ffc7fb 0xff3fff9ffe3ffe3f

def z439 : W := mkw 0x3f418ff437d47641 0x21fa0c7fa1bea3b2 0xffc78ffe3ffc7fef 0xbffe3c7ff1ffe3ff

def z440 : W := mkw 0x8a10542ad0829da4 0x045082a1568414ed 0x42007c3fc083fff1 0x721003e1fe041fff

def z441 : W := mkw 0x800880403fffc368 0x8c00440201fffe1b 0x200000003fffc7ef 0xf100000001fffe3f

def z442 : W := mkw 0x2b40057035d07601 0x215a002b81ae83b0 0x23c000383ff07f0f 0xa11e0001c1ff83f8

def z443 : W := mkw 0xdfbff08e3eef8168 0x9efdff8471f77c0b 0xbffff0063fff80ef 0xddffff8031fffc07

def z444 : W := mkw 0x3f000e2034c03401 0x21f8007101a601a0 0x3fc00c003ff0380f 0x89fe006001ff81c0

def z445 : W := mkw 0x80bee0003eef0000 0x9c05f70001f77800 0xa03ff0003fff800f 0xc501ff8001fffc00

def z446 : W := mkw 0x7fc3aff437f57649 0x23fe1d7fa1bfabb2 0x7fc78ff83ff07f0f 0xabfe3c7fc1ff83f8

def z447 : W := mkw 0x4bd3f5fe8335c368 0x725e9faff419ae1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z448 : W := mkw 0x356d8bd56f5c6ac3 0x29ab6c5eab7ae356 0xfdff8fc7ff7c78fe 0x9feffc7e3ffbe3c7

def z449 : W := mkw 0x5ff77fbfb4c00000 0x72ffbbfdfda60000 0xfffffffffff0001f 0x8fffffffffff8000

def z450 : W := mkw 0x8a184000188a0000 0x0450c20000c45000 0x1838000038000004 0x00c1c00001c00000

def z451 : W := mkw 0x0000000000000000 0x0000000000000000 0x27c0000007f0000b 0x893e0000003f8000

def z452 : W := mkw 0x1f505f3a80000000 0x20fa82f9d4000000 0xdff87fffc0000010 0x0effc3fffe000000

def z453 : W := mkw 0x20090ac5490868c2 0x010048562a484346 0xf8380fc7f80c78fc 0x1fc1c07e3fc063c7

def z454 : W := mkw 0x0008000048080880 0x0000400002404044 0x20000000380c78ec 0x1100000001c063c7

def z455 : W := mkw 0x8a184420188a1400 0x0450c22100c450a0 0xfa387c38388fff0d 0x6fd1c3e1c1c47ff8

def z456 : W := mkw 0x0000100a00000000 0x0000008050000000 0xc200703e00000000 0x0e100381f0000000

def z457 : W := mkw 0x3f505f7ab5d07601 0x21fa82fbd5ae83b0 0xfff87ffffff07f1f 0xafffc3ffffff83f8

def z458 : W := mkw 0x60411fffc10068c2 0x630208fffe080346 0x40000fffc00078f0 0x1200007ffe0003c7

def z459 : W := mkw 0xdfff7fbf988a0000 0x76fffbfdfcc45000 0xfffffffff88f801d 0x4fffffffffc47c00

def z460 : W := mkw 0x40c2211000310208 0x0206110880018810 0x01c0000000700000 0x800e000000038000

def z461 : W := mkw 0xbfbfeac53fef6042 0x9dfdff5629ff7b02 0xbffff3c03fff800f 0xcdffff9e01fffc00

def z462 : W := mkw 0x1f00042034c01400 0x00f8002101a600a0 0x7fc00c383ff07f0f 0xabfe0061c1ff83f8

def z463 : W := mkw 0xfffffbdf7fffebea 0x9fffffdefbffff5f 0xffffffffffffffff 0xffffffffffffffff

def z464 : W := mkw 0x40bff08fca0c08c2 0x5a05ff847e506046 0x803ff007c00c00f0 0x1401ff803e006007

def z465 : W := mkw 0x75c3abd427756249 0x23ae1d5ea13bab12 0x05c783c007700002 0x802e3c1e003b8000

def z466 : W := mkw 0x9fbef00a3eef8120 0x9cfdf78051f77c09 0xfffff03e3fffc7ef 0xffffff81f1fffe3f

def z467 : W := mkw 0x8a3dd4afda8e9de6 0x0c51eea57ed474ef 0xfa3ffc3ff88ffffd 0x7fd1ffe1ffc47fff

def z468 : W := mkw 0x5ff7ffff83044040 0x72ffbffffc182202 0xffffffffc70c40fa 0x1ffffffffe386207

def z469 : W := mkw 0x5ff77fff81104200 0x72ffbbfffc088210 0xffffffffc7f0471b 0xaffffffffe3f8238

def z470 : W := mkw 0x1500000024400000 0x00a8000001220000 0x05c0000007700002 0x802e0000003b8000

def z471 : W := mkw 0x8a9af42adaaf9da4 0x0454d7a156d57ced 0xfffffc3fffffffff 0xffffffe1ffffffff

def z472 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0000006000c40e8 0x1f00000030006207

def z473 : W := mkw 0x4bd2753a80000000 0x725e93a9d4000000 0xdbf87c3fc0000010 0x0edfc3e1fe000000

def z474 : W := mkw 0x0000142a80000000 0x000000a154000000 0x40000c3fc0000010 0x02000061fe000000

def z475 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0x07c7f3f807f38703 0xe03e3f9fc03f9c38

def z476 : W := mkw 0x9fbef42abeef9524 0x9cfdf7a155f77ca9 0xbffff0383fff870f 0xedffff81c1fffc38

def z477 : W := mkw 0x3f400f7025506201 0x21fa007b812a8310 0x5fc00ff807700002 0x8afe007fc03b8000

def z478 : W := mkw 0x3e000e6035807400 0x01f0007301ac03a0 0x7e000ff83f807f0f 0x2bf0007fc1fc03f8

def z479 : W := mkw 0xbf3c4a017cca2882 0x9df9e2500be65144 0x18380c01f8003814 0x00c1c0600fc001c0

def z480 : W := mkw 0x9f3cc0003ece0000 0x9cf9e60001f67000 0xbc3f80003f0c000e 0x0de1fc0001f86000

def z481 : W := mkw 0x1fbee0002e0c0000 0x18fdf70001706000 0xbffff0003f0c000e 0x0dffff8001f86000

def z482 : W := mkw 0x342c8a416f0c68c2 0x09a164520b786346 0x38380c01ff0c78fe 0x11c1c0600ff863c7

def z483 : W := mkw 0x3ff66f7035d07601 0x31ffb37b81ae83b0 0xfffffff83ff07f0f 0xafffffffc1ff83f8

def z484 : W := mkw 0x34018ac427046040 0x01a00c5621382302 0xfc078fc63f0c78ee 0x1fe03c7e31f863c7

def z485 : W := mkw 0x4bc2353a10f19729 0x225e11a9d0878cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z486 : W := mkw 0x8bbee0001aef0000 0x9c5df70000d77800 0x83fff00000ff8001 0xc41fff800007fc00

def z487 : W := mkw 0x8a10542a90829524 0x045082a1548414a9 0x7a007c383883ff0d 0x6bd003e1c1c41ff8

def z488 : W := mkw 0xfeffffffffbfffee 0x0ff7fffffffdffff 0xffffffffffffffff 0xffffffffffffffff

def z489 : W := mkw 0x5fffffbfae0c0000 0x7afffffdfd706000 0xffffffffff0c001e 0x0ffffffffff86000

def z490 : W := mkw 0x3f400b5035d06201 0x21fa005a81ae8310 0x3fc003c03ff0000f 0x89fe001e01ff8000

def z491 : W := mkw 0xbf3dcac57fce68c2 0x9df9ee562bfe7346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z492 : W := mkw 0x0a08042058881c80 0x0050402102c440e4 0xfa380c3ff88c7ffd 0x3fd1c061ffc463ff

def z493 : W := mkw 0x34400b5025106200 0x01a2005a81288310 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z494 : W := mkw 0x5ff7ffff83354248 0x72ffbffffc19aa12 0xdfffffffc7700012 0x8efffffffe3b8000

def z495 : W := mkw 0x34240a0124002002 0x09a1205009200100 0x0000000000000000 0x0000000000000000

def z496 : W := mkw 0x5ff76b9500000000 0x72ffbb5ca8000000 0x9ffff3c000000000 0x0cffff9e00000000

def z497 : W := mkw 0x0008000048080880 0x0000400002404044 0x80380007c00c00f0 0x1401c0003e006007

def z498 : W := mkw 0x3f6d8ff56f0c68c2 0x29fb6c7fab786346 0xffff8fffff0c78fe 0x1ffffc7ffff863c7

def z499 : W := mkw 0x9f3cc0003eef0000 0x9cf9e60001f77800 0x383800003fff800f 0xc1c1c00001fffc00

def z500 : W := mkw 0x9ffeef303eef0000 0xbcfff77981f77800 0xfffffff83fff800f 0xcfffffffc1fffc00

def z501 : W := mkw 0x60c3b1de37f5f769 0x03061d8ef1bfafbb 0xe7c7f3fe3fffffef 0xff3e3f9ff1ffffff

def z502 : W := mkw 0x80080000188a0000 0x0400400000c45000 0x20000000388f800d 0x4100000001c47c00

def z503 : W := mkw 0x3f400f7001107601 0x21fa007b800883b0 0x5fc00ff800007f00 0x2afe007fc00003f8

def z504 : W := mkw 0x142c80006e0c0880 0x08a1640003706044 0xfc3f8c07ff0c78fe 0x1fe1fc603ff863c7

def z505 : W := mkw 0x0b00000010c00000 0x0058000000860000 0x03c0000000f00001 0x801e000000078000

def z506 : W := mkw 0x7ff7ffffa7046042 0x7bffbffffd382302 0xdfffffffc7000012 0x0efffffffe380000

def z507 : W := mkw 0x80184000c80a0884 0x0400c20006405044 0x00380001c0000010 0x0001c0000e000000

def z508 : W := mkw 0x8010500a80028124 0x0400828054001409 0x0000700000038000 0x4000038000001c00

def z509 : W := mkw 0xdff77fbf90829524 0x76ffbbfdfc8414a9 0xdfffffffc0838711 0x6efffffffe041c38

def z510 : W := mkw 0xbe3dcee5ff8e7cc6 0x0df1ee772ffc73e6 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z511 : W := mkw 0x0000000000000000 0x0000000000000000 0x6200003800804709 0x2b100001c0040238

def z512 : W := mkw 0xdfffeb953eef0000 0xfeffff5ca9f77800 0xbffff3c03fff800f 0xcdffff9e01fffc00

def z513 : W := mkw 0x80bfe0854a2f08c2 0x9c05ff042a517846 0x803ff007c00f80f0 0x5401ff803e007c07

def z514 : W := mkw 0xbe3c5e2bfc8abda6 0x0df1e2f15fe455ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z515 : W := mkw 0x0040015001104200 0x0002000a80088210 0x400003f800004700 0x2200001fc0000238

def z516 : W := mkw 0x1fb6e00002250000 0x10fdb70000112800 0xbffff00007ff800b 0xcdffff80003ffc00

def z517 : W := mkw 0x5fd27f3a80000000 0x72fe93f9d4000000 0x5fc07ff800000000 0x0afe03ffc0000000

def z518 : W := mkw 0x000100c401004040 0x0000080620080202 0x400003c6000040e0 0x1200001e30000207

def z519 : W := mkw 0x54e73b9f00000000 0x02a739dcf8000000 0xdfffffffc0000010 0x0efffffffe000000

def z520 : W := mkw 0xaa585f7ad99affa5 0x2552c2fbd6ccd7fd 0xfa387ffff88ffffd 0x7fd1c3ffffc47fff

def z521 : W := mkw 0x40c3219400000000 0x0206190ca0000000 0x05c783c000000000 0x002e3c1e00000000

def z522 : W := mkw 0x002c80000a0c0000 0x0801640000506000 0x803f8000000c0000 0x0401fc0000006000

def z523 : W := mkw 0x142d8a854a0c08c2 0x08a16c542a506046 0xdc3f8fc7c00c00f0 0x1ee1fc7e3e006007

def z524 : W := mkw 0x7fc33ffe35d07601 0x23fe19fff1ae83b0 0xffc7fffe3ff07f0f 0xaffe3ffff1ff83f8

def z525 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0x45c783fe077047e2 0xb22e3c1ff03b823f

def z526 : W := mkw 0x0082b00a02258120 0x0004158050112c09 0xe7c7f03e07ffc7eb 0xff3e3f81f03ffe3f

def z527 : W := mkw 0xca9bf4aedaaf9dec 0x0654dfa576d57cef 0xfa3ffc3ff88ffffd 0x7fd1ffe1ffc47fff

def z528 : W := mkw 0x0a10542a90801400 0x005082a1548400a0 0xfa387c3ff8807f1d 0x2fd1c3e1ffc403f8

def z529 : W := mkw 0xbf480f707ddaffa5 0x25fa407b83eed7fd 0x7fc00ff83fffffef 0xfbfe007fc1ffffff

def z530 : W := mkw 0x5ff7f1de0335c368 0x12ffbf8ef019ae1b 0xfffff3fe07ffc7eb 0xffffff9ff03ffe3f

def z531 : W := mkw 0x35658bd527546243 0x29ab2c5ea93aa312 0x05c783c007700002 0x802e3c1e003b8000

def z532 : W := mkw 0x200880406f3debea 0x090044020379ef5f 0x200000003fffffef 0xf100000001ffffff

def z533 : W := mkw 0x9fbe742ad88a9da4 0x14fdf3a156c454ed 0xfffffc3ff88ffffd 0x7fffffe1ffc47fff

def z534 : W := mkw 0xbf584f703dda7601 0x25fac27b81eed3b0 0xfff87ff83fffff0f 0xefffc3ffc1fffff8

def z535 : W := mkw 0x35400f7025507601 0x21aa007b812a83b0 0x45c00ff807707f02 0xa22e007fc03b83f8

def z536 : W := mkw 0x0000004001104200 0x0000000200088210 0x2000000007f0470b 0xa1000000003f8238

def z537 : W := mkw 0x0010500a80000000 0x0000828054000000 0x80387007c0000010 0x0401c3803e000000

def z538 : W := mkw 0x15240a0100000000 0x70a9205008000000 0x0000000000000000 0x0000000000000000

def z539 : W := mkw 0x9fbfe0857eef08c2 0x9cfdff042bf77846 0xbffff007ffff80ff 0xddffff803ffffc07

def z540 : W := mkw 0x9fbe60003cca0000 0x9cfdf30001e65000 0x9ffff00038000004 0x0cffff8001c00000

def z541 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x58000ff838007f04 0x22c0007fc1c003f8

def z542 : W := mkw 0x000980c44b0c48c0 0x00004c0622586246 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z543 : W := mkw 0xcbd2711a10f38328 0x965e9388d0879c19 0x03c0703800f38701 0xe01e0381c0079c38

def z544 : W := mkw 0x35400b5035d07601 0x21aa005a81ae83b0 0x25c003c03ff07f0f 0xa12e001e01ff83f8

def z545 : W := mkw 0xa00800407ddaffa5 0x0500400203eed7fd 0x200000003fffffef 0xf100000001ffffff

def z546 : W := mkw 0x34088a406f0c68c2 0x09a0445203786346 0x7c000fc03f0c78ee 0x1be0007e01f863c7

def z547 : W := mkw 0x40c3a1d403354248 0x02061d0ea019aa12 0x67c783f807f0470b 0xab3e3c1fc03f8238

def z548 : W := mkw 0xcadb75bed88a9da4 0x0656dbadf6c454ed 0xfffffffff88ffffd 0x7fffffffffc47fff

def z549 : W := mkw 0x3f2d8ac57fcc68c2 0x09f96c562bfe6346 0xffff8fc7fffc78ff 0x9ffffc7e3fffe3c7

def z550 : W := mkw 0x0000000010d01601 0x00000000008680b0 0x0000000000f00701 0xa000000000078038

def z551 : W := mkw 0x41c2211000000000 0x720e110880000000 0x01c0000000000000 0x000e000000000000

def z552 : W := mkw 0x0a00042010801400 0x00500021008400a0 0x18000c0038003804 0x00c0006001c001c0

def z553 : W := mkw 0x3f000e2034c03401 0x21f8007101a601a0 0x7a000c3838807f0d 0x2bd00061c1c403f8

def z554 : W := mkw 0xc0cbb1de5bbfdfec 0x06065d8ef2ddfeff 0xe7c7f3fe3fffffef 0xff3e3f9ff1ffffff

def z555 : W := mkw 0x8a080420588a9da4 0x0450402102c454ed 0x7a000c38388fffed 0x7bd00061c1c47fff

def z556 : W := mkw 0x34400f7025107601 0x21a2007b812883b0 0x7c000ff83f007f0e 0x2be0007fc1f803f8

def z557 : W := mkw 0x4001108f80000000 0x420008847c000000 0x00000007c0000010 0x000000003e000000

def z558 : W := mkw 0x200980c46f0c68c2 0x09004c0623786346 0xe40783c63f0c78ee 0x1f203c1e31f863c7

def z559 : W := mkw 0x0000142a80009524 0x000000a1540004a9 0x0000003800000700 0x20000001c0000038

def z560 : W := mkw 0x1524000024400000 0x98a9200001220000 0x0000000000000000 0x0000000000000000

def z561 : W := mkw 0x000880002e0c0000 0x0800440001706000 0x200000003f0c000e 0x0100000001f86000

def z562 : W := mkw 0x1f34400000000000 0x10f9a20000000000 0x1838000000000000 0x00c1c00000000000

def z563 : W := mkw 0x9fbe6000188a0000 0x14fdf30000c45000 0xbffff000388f800d 0x4dffff8001c47c00

def z564 : W := mkw 0x1fb6742a80000000 0x10fdb3a154000000 0xdffffc3fc0000010 0x0effffe1fe000000

def z565 : W := mkw 0x40c2b11a02358328 0x02061588d011ac19 0xa7c7f03807ff870b 0xed3e3f81c03ffc38

def z566 : W := mkw 0x8abef42adaaf9da4 0x9c55f7a156d57ced 0xfa3ffc3ff88ffffd 0x7fd1ffe1ffc47fff

def z567 : W := mkw 0x40c3a1d40335c368 0x02061d0ea019ae1b 0x25c783c007ffc7eb 0xf12e3c1e003ffe3f

def z568 : W := mkw 0xffff7ffffddaffa5 0x77fffbffffeed7fd 0xffffffffffffffff 0xffffffffffffffff

def z569 : W := mkw 0x5ff7ffbfa6650000 0xfaffbffdfd332800 0xdfffffffc7700012 0x8efffffffe3b8000

def z570 : W := mkw 0x004181d403144240 0x00020c0ea018a212 0xe7c783fe07fc47eb 0xbf3e3c1ff03fe23f

def z571 : W := mkw 0xdffef53abeef0000 0xfefff7a9d5f77800 0xbffff0383fff800f 0xcdffff81c1fffc00

def z572 : W := mkw 0x75e72bd525506201 0x73af395ea92a8310 0x05c783c007700002 0x802e3c1e003b8000

def z573 : W := mkw 0x0a00142ad0809da4 0x005000a1568404ed 0x7a000c3ff8807ffd 0x3bd00061ffc403ff

def z574 : W := mkw 0x5fffffbfca0c08c2 0x7afffffdfe506046 0xdfffffffc00c00f0 0x1efffffffe006007

def z575 : W := mkw 0x5fe72fb500000000 0x72ff397da8000000 0x5fc78ff800000000 0x0afe3c7fc0000000

def z576 : W := mkw 0x3f401f7af5d0ffa5 0x21fa00fbd7ae87fd 0x7fc00ffffff07fff 0xbbfe007fffff83ff

def z577 : W := mkw 0x5ff77fbfc0009da4 0x72ffbbfdfe0004ed 0xdfffffffc0007ff0 0x3efffffffe0003ff

def z578 : W := mkw 0x0000100ac00089a4 0x000000805600044d 0x00000007c00000f0 0x100000003e000007

def z579 : W := mkw 0x40c331de0110c368 0x0206198ef008861b 0xc7c7f3fe000047e0 0x3e3e3f9ff000023f

def z580 : W := mkw 0x4bf775bf80000000 0x725fbbadfc000000 0x83fff03fc0000010 0x041fff81fe000000

def z581 : W := mkw 0x40a7208500000000 0x5205390428000000 0x0007800000000000 0x00003c0000000000

def z582 : W := mkw 0x8a18542ad88a1c84 0x0450c2a156c450e4 0xda387c3ff8003814 0x0ed1c3e1ffc001c0

def z583 : W := mkw 0x404191de0314c368 0x02020c8ef018a61b 0xe40783fe070c47ea 0x3f203c1ff038623f

def z584 : W := mkw 0x0000000040009da4 0x00000000020004ed 0x0000000000007fe0 0x30000000000003ff

def z585 : W := mkw 0x3f480f707dd87e81 0x21fa407b83eec3f4 0xfff80ffffffc7fff 0xbfffc07fffffe3ff

def z586 : W := mkw 0x4bd2753a90d01601 0x725e93a9d48680b0 0x03c0703800f00701 0xa01e0381c0078038

def z587 : W := mkw 0x20400b5001106201 0x2102005a80088310 0x000003c000000000 0x0000001e00000000

def z588 : W := mkw 0x0000100a00008120 0x0000008050000409 0x0200703800838701 0x60100381c0041c38

def z589 : W := mkw 0xdfff7fbfd88a1c84 0x76fffbfdfec450e4 0xdffffffff8003814 0x0effffffffc001c0

def z590 : W := mkw 0x8a10542a90829524 0x045082a1548414a9 0xe200703e008fc7e9 0x7f100381f0047e3f

def z591 : W := mkw 0x0001008400000000 0x0000080420000000 0xc40783c600000000 0x0e203c1e30000000

def z592 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0x58380c3ff8007ff4 0x32c1c061ffc003ff

def z593 : W := mkw 0x95aea0003eef0000 0x9cad750001f77800 0x25c780003fff800f 0xc12e3c0001fffc00

def z594 : W := mkw 0x1f00000034c00000 0x00f8000001a60000 0x1800000038000004 0x00c0000001c00000

def z595 : W := mkw 0x004081500335c368 0x0002040a8019ae1b 0x67c003f807ffc7eb 0xfb3e001fc03ffe3f

def z596 : W := mkw 0x1fa6a00036e50000 0x98fd350001b72800 0x3fc780003ff0000f 0x89fe3c0001ff8000

def z597 : W := mkw 0x2000000034c03401 0x0100000001a601a0 0x0000000038003804 0x0000000001c001c0

def z598 : W := mkw 0x55e73b9f00000000 0x72af39dcf8000000 0xc7c7f3fe00000000 0x0e3e3f9ff0000000

def z599 : W := mkw 0x8b92742a90e39524 0x945c93a154871ca9 0x03c0703800f38701 0xe01e0381c0079c38

def z600 : W := mkw 0x9ffee5303eff1601 0xbcfff72981f7f8b0 0xbffff0383fff870f 0xedffff81c1fffc38

def z601 : W := mkw 0x20010ac501006042 0x0100085628080302 0x000003c000000000 0x0000001e00000000

def z602 : W := mkw 0x8abee0001aaf0000 0x9c55f70000d57800 0xba3ff000388f800d 0x4dd1ff8001c47c00

def z603 : W := mkw 0x5fb77eaf80000000 0x72fdbbf57c000000 0x983ffc07c0000010 0x04c1ffe03e000000

def z604 : W := mkw 0x4083a08402250048 0x02041d0420112802 0x0007800000000000 0x00003c0000000000

def z605 : W := mkw 0x34258ac527046042 0x09a12c5629382302 0x7c078fc03f00780e 0x0be03c7e01f803c0

def z606 : W := mkw 0x0000804003044040 0x0000040200182202 0x20000000070c40ea 0x1100000000386207

def z607 : W := mkw 0x9fb6600010e30000 0x94fdb30000871800 0x9ffff00000f38001 0xccffff8000079c00

def z608 : W := mkw 0x0000000000008120 0x0000000000000409 0x20000000008fc7e9 0x7100000000047e3f

def z609 : W := mkw 0x34afaac56f2d68c2 0x09a57d562b796b46 0xffffffc7fffff8ff 0xdffffffe3fffffc7

def z610 : W := mkw 0x5ff77fbf90801400 0x72ffbbfdfc8400a0 0xfffffffff8807f1d 0x2fffffffffc403f8

def z611 : W := mkw 0x00a6a00002250000 0x9805350000112800 0x0007800000000000 0x00003c0000000000

def z612 : W := mkw 0xbe3dcac57f8e68c2 0x0df1ee562bfc7346 0xfe3fffc7ff8ff8ff 0x5ff1fffe3ffc7fc7

def z613 : W := mkw 0x0000804003354248 0x000004020019aa12 0x0000000007700002 0x80000000003b8000

def z614 : W := mkw 0x0000904a0335c368 0x000004825019ae1b 0xe200703e07ffc7eb 0xff100381f03ffe3f

def z615 : W := mkw 0x40c3bfff8335c368 0x62061dfffc19ae1b 0xe7c7ffffc7ffc7fb 0xff3e3ffffe3ffe3f

def z616 : W := mkw 0x9f3c542afcca9da4 0x9cf9e2a157e654ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z617 : W := mkw 0x7fffffffffdc7ec3 0x7bfffffffffee3f6 0xfffffffffffc7fff 0xbfffffffffffe3ff

def z618 : W := mkw 0xb4bfeac56f2f68c2 0x9da5ff562b797b46 0xfc3fffc7ff0ff8fe 0x5fe1fffe3ff87fc7

def z619 : W := mkw 0x002c000148080882 0x080160000a404044 0x00380001c0000010 0x0001c0000e000000

def z620 : W := mkw 0xfffffffe3ffff769 0xbffffffff1ffffbb 0xfffffffe3fffffef 0xfffffffff1ffffff

def z621 : W := mkw 0x4083308e00000000 0x0204198470000000 0x8007f00600000000 0x04003f8030000000

def z622 : W := mkw 0x1f400f7001104200 0x20fa007b80088210 0x7fc00ff807f0470b 0xabfe007fc03f8238

def z623 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0x07c7f3f800000000 0x003e3f9fc0000000

def z624 : W := mkw 0x20400f7001107601 0x2102007b800883b0 0x67c00ff807f07f0b 0xab3e007fc03f83f8

def z625 : W := mkw 0x4092700a80000000 0x5204938054000000 0x0000700000000000 0x0000038000000000

def z626 : W := mkw 0x20410ff541107ec3 0x2102087faa0883f6 0x40000fffc0007ff0 0x3200007ffe0003ff

def z627 : W := mkw 0x40411fbfc0009da4 0x620208fdfe0004ed 0x40000fffc0007ff0 0x3200007ffe0003ff

def z628 : W := mkw 0xbf3c4e203cca3401 0xbdf9e27101e651a0 0x18380c0038003804 0x00c1c06001c001c0

def z629 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0x1c3f8fc1ff003816 0x00e1fc7e0ff801c0

def z630 : W := mkw 0x3fe6af7037f57601 0xb9ff357b81bfabb0 0x7fc78ff83ff07f0f 0xabfe3c7fc1ff83f8

def z631 : W := mkw 0x4a515fbf80000000 0x62528afdfc000000 0xda387fffc0000010 0x0ed1c3fffe000000

def z632 : W := mkw 0x8a10542a90829524 0x045082a1548414a9 0xda387c3fc0838711 0x6ed1c3e1fe041c38

def z633 : W := mkw 0x800880000a2f0000 0x8c00440000517800 0x00000000000f8000 0x4000000000007c00

def z634 : W := mkw 0x8b10400010c20000 0x9458820000861000 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0xaa18d46aff8efde6 0x0d50c6a357fc77ef 0xfa387c3fff8fffff 0x7fd1c3e1fffc7fff

def z636 : W := mkw 0x0b92600000000000 0x105c930000000000 0x03c0700000000000 0x001e038000000000

def z637 : W := mkw 0x942c80003eef0000 0x8ca1640001f77800 0xbc3f80003fff800f 0xcde1fc0001fffc00

def z638 : W := mkw 0x0000042000001400 0x00000021000000a0 0x40000c3800007f00 0x22000061c00003f8

def z639 : W := mkw 0x9fbef42abeef0000 0x9cfdf7a155f77800 0xfffffc3fffff801f 0xcfffffe1fffffc00

def z640 : W := mkw 0x34258ac527046042 0x09a12c5629382302 0xdc3f8fc7c7000012 0x0ee1fc7e3e380000

def z641 : W := mkw 0x1424800026040000 0x08a1240001302000 0x0407800007000002 0x00203c0000380000

def z642 : W := mkw 0x342d9acf6f0ce9e2 0x09a16cd67b78674f 0xfe3fffffff8fffff 0x7ff1fffffffc7fff

def z643 : W := mkw 0x9f3c40003cca0000 0x9cf9e20001e65000 0xba387000388f800d 0x4dd1c38001c47c00

def z644 : W := mkw 0x8a184420d88a1c84 0x0450c22106c450e4 0x7a380c39f8807f1d 0x2bd1c061cfc403f8

def z645 : W := mkw 0x7f411ffe35d0f769 0x23fa08fff1ae87bb 0x7fc00ffe3ff07fef 0xbbfe007ff1ff83ff

def z646 : W := mkw 0x7fefbfff7ffdffeb 0x2bff7dfffbffefff 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0x342d8ac57fdc7ec3 0x09a16c562bfee3f6 0xfc3f8fc7fffc7fff 0xbfe1fc7e3fffe3ff

def z648 : W := mkw 0x7ff7ffffb7f5f769 0x73ffbffffdbfafbb 0xffffffffffffffff 0xffffffffffffffff

def z649 : W := mkw 0xbfbee0407fef68c2 0x9dfdf70203ff7b46 0xbffff0003ffff8ef 0xddffff8001ffffc7

def z650 : W := mkw 0x74c3bbde2735e368 0x03a61ddef139af1b 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z651 : W := mkw 0x142c00002c080000 0x08a1600001604000 0x1838000038000004 0x00c1c00001c00000

def z652 : W := mkw 0x0000000040000880 0x0000000002000044 0x40000c07c00078f0 0x120000603e0003c7

def z653 : W := mkw 0x342d0a856c082882 0x09a168542b604144 0xdc3f8fc7f8003814 0x0ee1fc7e3fc001c0

def z654 : W := mkw 0x7f411fffb5d07601 0x63fa08fffdae83b0 0x7fc00ffffff07f1f 0xabfe007fffff83f8

def z655 : W := mkw 0x4083b0ce0335c368 0x02041d867019ae1b 0xa007f00607ffc7eb 0xf5003f80303ffe3f

def z656 : W := mkw 0x00c2a15003354200 0x0006150a8019aa10 0xe7c7f3f807ffc70b 0xef3e3f9fc03ffe38

def z657 : W := mkw 0xdfffffbf8a2f0000 0xfefffffdfc517800 0xdfffffffc00f8010 0x4efffffffe007c00

def z658 : W := mkw 0x75efabd56f0c68c2 0x7baf7d5eab786346 0xfdff8fc7ff0c78fe 0x1feffc7e3ff863c7

def z659 : W := mkw 0x0083a0c403254040 0x00041d0620192a02 0xe7c7f3c607ffc0eb 0xdf3e3f9e303ffe07

def z660 : W := mkw 0x8a18542ac80a89a4 0x0450c2a15640544d 0xda387c3fc00f80f0 0x5ed1c3e1fe007c07

def z661 : W := mkw 0x5fff7fbfc8080880 0x72fffbfdfe404044 0xfffffffff80c78fc 0x1fffffffffc063c7

def z662 : W := mkw 0x8018542ac80a9da4 0x0400c2a1564054ed 0xc0387c3fc00ffff0 0x7601c3e1fe007fff

def z663 : W := mkw 0xffffffffffef68c2 0xffffffffffff7b46 0xfffffffffffff8ff 0xdfffffffffffffc7

def z664 : W := mkw 0x803c4000080a0000 0x9c01e20000405000 0x0038000000000000 0x0001c00000000000

def z665 : W := mkw 0x8a184000588a0880 0x0450c20002c45044 0xfa387c07f88ff8fd 0x5fd1c3e03fc47fc7

def z666 : W := mkw 0x35000a0024402001 0x21a8005001220100 0x0000000000000000 0x0000000000000000

def z667 : W := mkw 0x9f18542afcca9da4 0x04f8c2a157e654ed 0xfff87c3fffffffff 0xffffc3e1ffffffff

def z668 : W := mkw 0x40c3b1de03044040 0x02061d8ef0182202 0xe7c7f3fe070c40ea 0x1f3e3f9ff0386207

def z669 : W := mkw 0xc0bff08f8a2f0000 0xde05ff847c517800 0x803ff007c00f8010 0x4401ff803e007c00

def z670 : W := mkw 0x803dd08fca0e89e6 0x0c01ee847e50744f 0x803ff007c00f80f0 0x5401ff803e007c07

def z671 : W := mkw 0x7ff77fffc10068c2 0x73ffbbfffe080346 0xdfffffffc00078f0 0x1efffffffe0003c7

def z672 : W := mkw 0x0000800002258168 0x0000040000112c0b 0x00000000000f80e0 0x5000000000007c07

def z673 : W := mkw 0xdfffffffbfffc368 0xfefffffffdfffe1b 0xffffffffffffc7ff 0xfffffffffffffe3f

def z674 : W := mkw 0x9f3c4e21bcca0000 0xfcf9e2710de65000 0x18380c01f8000014 0x00c1c0600fc00000

def z675 : W := mkw 0x74efbbdf6f0c68c2 0x0ba77ddefb786346 0xffffffffff0c78fe 0x1ffffffffff863c7

def z676 : W := mkw 0x40c3319e00008120 0x0206198cf0000409 0xe7c7f3fe008fc7e9 0x7f3e3f9ff0047e3f

def z677 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0xf8380c07ff0c78fe 0x1fc1c0603ff863c7

def z678 : W := mkw 0x9f3c4420fcca1c84 0x9cf9e22107e650e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z679 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0x85c7f3c6077f80e2 0xd42e3f9e303bfc07

def z680 : W := mkw 0x5fb7708f80000000 0x52fdbb847c000000 0x9ffff007c0000010 0x0cffff803e000000

def z681 : W := mkw 0xbfffeff57fff7ec3 0xbdffff7fabfffbf6 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0x7fff7fbfec082882 0x7bfffbfdff604144 0xdffffffff8003814 0x0effffffffc001c0

def z683 : W := mkw 0x342d8a856e0c28c2 0x09a16c542b706146 0x983f8c07f80c38f4 0x14c1fc603fc061c7

def z684 : W := mkw 0xbf505f7ab5d2f725 0x25fa82fbd5ae97b9 0x7fc07ff83ff3ff0f 0xebfe03ffc1ff9ff8

def z685 : W := mkw 0x8a58557ad99adfa4 0x0452c2abd6ccd6fd 0xfff87fffffffffff 0xffffc3ffffffffff

def z686 : W := mkw 0x34250ac5410068c2 0x01a128562a080346 0xdc3f8fc7c00078f0 0x1ee1fc7e3e0003c7

def z687 : W := mkw 0x40c3b5fec335dfec 0x02061daff619aeff 0xe7c7ffffc7fffffb 0xff3e3ffffe3fffff

def z688 : W := mkw 0x5fc3bffe0335c368 0x22fe1dfff019ae1b 0xffc7fffe07ffc7eb 0xfffe3ffff03ffe3f

def z689 : W := mkw 0x9f1840003cca0000 0x04f8c20001e65000 0xbff870003fff800f 0xcdffc38001fffc00

def z690 : W := mkw 0x5fc3b1de37f5c368 0x02fe1d8ef1bfae1b 0xffc7f3fe3fffc7ef 0xfffe3f9ff1fffe3f

def z691 : W := mkw 0x9fbee0403fffc368 0x9cfdf70201fffe1b 0xbffff0003fffc7ef 0xfdffff8001fffe3f

def z692 : W := mkw 0xdfffe1d43fff4248 0x9effff0ea1fffa12 0xbffff3c03fff800f 0xcdffff9e01fffc00

def z693 : W := mkw 0xcbd3f1de13f7c368 0x965e9f8ef09fbe1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z694 : W := mkw 0x1f000e2000000000 0x20f8007100000000 0x18000c0000000000 0x00c0006000000000

def z695 : W := mkw 0x9fbee0000a2f0000 0x9cfdf70000517800 0x9ffff000000f8000 0x4cffff8000007c00

def z696 : W := mkw 0x20000e2000003401 0x21000071000001a0 0x00000c0000003800 0x00000060000001c0

def z697 : W := mkw 0x8a18d42afeef9da4 0x8c50c6a157f77ced 0xfa387c3fffffffff 0xffd1c3e1ffffffff

def z698 : W := mkw 0x9fbe60003ceb0000 0x9cfdf30001e75800 0x1bf8700038f38005 0xc0dfc38001c79c00

def z699 : W := mkw 0x7fe72ff535d07601 0x73ff397fa9ae83b0 0x7fc78ff83ff07f0f 0xabfe3c7fc1ff83f8

def z700 : W := mkw 0x55e7b1de2775c368 0x9aaf3d8ef13bae1b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z701 : W := mkw 0x40c331de0131c368 0x0206198ef0098e1b 0x43c073fe00f3c7e1 0xf21e039ff0079e3f

def z702 : W := mkw 0x1f744f3180000000 0x70fba2798c000000 0x5ff80ff9c0000010 0x0affc07fce000000

def z703 : W := mkw 0x40c3a1d403354248 0x02061d0ea019aa12 0xa7c7f3c007ff800b 0xcd3e3f9e003ffc00

def z704 : W := mkw 0x0008000008080000 0x0000400000404000 0xb8380000380c000c 0x0dc1c00001c06000

def z705 : W := mkw 0x40c331de01104200 0x0206198ef0088210 0xe7c7f3fe07f0470b 0xaf3e3f9ff03f8238

def z706 : W := mkw 0x202d8ac54b0c68c2 0x09016c562a586346 0xc03f8fc7c00c78f0 0x1601fc7e3e0063c7

def z707 : W := mkw 0x9fbeea013eef0000 0x9cfdf75009f77800 0xbffffc01ffff801f 0xcdffffe00ffffc00

def z708 : W := mkw 0x0082a00002250000 0x0004150000112800 0xe7c7f00607ffc0eb 0xdf3e3f80303ffe07

def z709 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0xfe3fffc7ff8ff8ff 0x5ff1fffe3ffc7fc7

def z710 : W := mkw 0xcbd2753a90e39524 0xf65e93a9d4871ca9 0x03c0703800f38701 0xe01e0381c0079c38

def z711 : W := mkw 0x5ff77fbf90809520 0x72ffbbfdfc8404a9 0xfffffffff88ffffd 0x7fffffffffc47fff

def z712 : W := mkw 0x800880407fffdfec 0x8c00440203fffeff 0x200000003fffffef 0xf100000001ffffff

def z713 : W := mkw 0x8b9ae0001aef0000 0x945cd70000d77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z714 : W := mkw 0x5ff76b9500000000 0x72ffbb5ca8000000 0xdfffffc7c0000010 0x0efffffe3e000000

def z715 : W := mkw 0x60b770cfb5d07601 0x5305bb867dae83b0 0xa03ff007fff07f1f 0xa501ff803fff83f8

def z716 : W := mkw 0x15250a8500000000 0x70a9285428000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z717 : W := mkw 0xbfbeee217eef3c83 0xbdfdf7710bf779e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z718 : W := mkw 0x008aa0002e2d0000 0x0804550001716800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z719 : W := mkw 0x1f34ce618335c368 0x70f9a6730c19ae1b 0x38380c01c7ffc7fb 0xf1c1c0600e3ffe3f

def z720 : W := mkw 0x000880404b3dcbea 0x080044020259ee5f 0x2000000007ffc7eb 0xf1000000003ffe3f

def z721 : W := mkw 0xbf504f70b5d27605 0x25fa827b85ae93b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z722 : W := mkw 0x9fbeea003eef0000 0x9cfdf75001f77800 0xffffffc03fff800f 0xcffffffe01fffc00

def z723 : W := mkw 0x40c3b1df8335c368 0x42061d8efc19ae1b 0xe7c7f3ffc7ffc7fb 0xff3e3f9ffe3ffe3f

def z724 : W := mkw 0x1f400f7011905600 0x20fa007b808c82b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z725 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x1fc00ff83ff03f07 0xa0fe007fc1ff81f8

def z726 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0xfffff0063fffc0ef 0xdfffff8031fffe07

def z727 : W := mkw 0x1582a00026650000 0x00ac150001332800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z728 : W := mkw 0x5f755fff8110c368 0x72fbaafffc08861b 0x58380fffc00047f0 0x32c1c07ffe00023f

def z729 : W := mkw 0x54e72b9500000000 0x02a7395ca8000000 0xddff8fc7c0000010 0x0eeffc7e3e000000

def z730 : W := mkw 0x15a72a8500000000 0x10ad395428000000 0xddff8fc7c0000010 0x0eeffc7e3e000000

def z731 : W := mkw 0x7f83beae36e5b569 0x23fc1df571b72dab 0x9807fc06380fb8e4 0x54c03fe031c07dc7

def z732 : W := mkw 0x60411bde0110e368 0x030208def008871b 0x40000ffe00007fe0 0x3200007ff00003ff

def z733 : W := mkw 0x3f640f7035d07601 0x21fb207b81ae83b0 0xffff8ff83ff07f0f 0xaffffc7fc1ff83f8

def z734 : W := mkw 0x3f400f71b5d07601 0x61fa007b8dae83b0 0x7fc00ff9fff07f1f 0xabfe007fcfff83f8

def z735 : W := mkw 0x5ff77fbf80218128 0x72ffbbfdfc010c09 0xdfffffffc0038010 0x4efffffffe001c00

def z736 : W := mkw 0x000880404b0c48c0 0x0000440202586246 0x200000003f0c78ee 0x1100000001f863c7

def z737 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0x27c7f3f807ffc7eb 0xf13e3f9fc03ffe3f

def z738 : W := mkw 0x5ff76fb580000000 0x72ffbb7dac000000 0x9fffffc1c0000010 0x0cfffffe0e000000

def z739 : W := mkw 0xcadbe5f4dbbf5ecc 0x0656df2fa6ddfaf6 0x1dff8fc1ff703816 0x80effc7e0ffb81c0

def z740 : W := mkw 0x5ff77fbf90801400 0x72ffbbfdfc8400a0 0xdfffffffc0800711 0x2efffffffe040038

def z741 : W := mkw 0x60411fffc110ffee 0x030208fffe0887ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z742 : W := mkw 0x3f640f7135d07603 0x29fb207b89ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z743 : W := mkw 0xdff77fbf90f31601 0xf6ffbbfdfc8798b0 0xdfffffffc0f38711 0xeefffffffe079c38

def z744 : W := mkw 0x1fb6e00026650000 0x98fdb70001332800 0xbffff00007ff800b 0xcdffff80003ffc00

def z745 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xffffffffc08f8019 0x4ffffffffe047c00

def z746 : W := mkw 0x14a6a00002250000 0x00a5350000112800 0xbffff00007ff800b 0xcdffff80003ffc00

def z747 : W := mkw 0x9fb6e00012e70000 0x94fdb70000973800 0xbffff00007ff800b 0xcdffff80003ffc00

def z748 : W := mkw 0xb5585b5aed5aeba5 0x25aac2dad76ad75d 0x85f873c7c77f80f2 0xd42fc39e3e3bfc07

def z749 : W := mkw 0xdff77fbf90b3972c 0x76ffbbfdfc859cb9 0xdfffffffc0f38711 0xeefffffffe079c38

def z750 : W := mkw 0x004191de0314c360 0x00020c8ef018a61b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z751 : W := mkw 0x5ff77fbf80318328 0x72ffbbfdfc018c19 0xffffffffc0ffc7f9 0xfffffffffe07fe3f

def z752 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xffffffffc0804719 0x2ffffffffe040238

def z753 : W := mkw 0x1fb77eaf80000000 0x10fdbbf57c000000 0xdfffffffc0000010 0x0efffffffe000000

def z754 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0x78000c003f0c78ee 0x1bc0006001f863c7

def z755 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0xd8387c3ff80ffff4 0x76c1c3e1ffc07fff

def z756 : W := mkw 0x60cab15a6f3debea 0x0b06558ad379ef5f 0x23c070383fffffef 0xf11e0381c1ffffff

def z757 : W := mkw 0x5ff77fbf90801400 0x72ffbbfdfc8400a0 0xdffffffff8003814 0x0effffffffc001c0

def z758 : W := mkw 0x1ff76fb500000000 0x30ffbb7da8000000 0xdfffffffc0000010 0x0efffffffe000000

def z759 : W := mkw 0xc0499fbfbeef0000 0xee024cfdfdf77800 0x60000fffffff801f 0xc300007ffffffc00

def z760 : W := mkw 0x40c3319e00000000 0x0206198cf0000000 0xdfffffffc0000010 0x0efffffffe000000

def z761 : W := mkw 0xbfbeee21beef3401 0xfdfdf7710df779a0 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z762 : W := mkw 0x342d8ac56f2d68c2 0x09a16c562b796b46 0xfc3f8fc7fffff8ff 0xdfe1fc7e3fffffc7

def z763 : W := mkw 0x5ff77fbfb4c01400 0x72ffbbfdfda600a0 0xfffffffffff07f1f 0xafffffffffff83f8

def z764 : W := mkw 0xa0feef700b3f7601 0xbd07f77b8059fbb0 0xc03ffff8000fff00 0x6601ffffc0007ff8

def z765 : W := mkw 0xbfbeee21feef3c86 0x9dfdf7710ff779e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z766 : W := mkw 0x15a6b42ae6659da4 0x98ad35a157332ced 0x45c78c3fc7707ff2 0xb22e3c61fe3b83ff

def z767 : W := mkw 0x340880406f0c68c2 0x09a0440203786346 0x3c0000003f0c78ee 0x19e0000001f863c7

def z768 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xfffffffff800781c 0x0fffffffffc003c0

def z769 : W := mkw 0x404115fe0110d769 0x220208aff00886bb 0x400003fe000047e0 0x3200001ff000023f

def z770 : W := mkw 0x74ee3b1b6c39abaa 0x0ba771d8db61cd5d 0x1bf87c39f8f3bf15 0xe0dfc3e1cfc79df8

def z771 : W := mkw 0x5ff77fbfa4400000 0xfaffbbfdfd220000 0xdfffffffc0000010 0x0efffffffe000000

def z772 : W := mkw 0x8018500ac80a89a4 0x0400c2805640544d 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z773 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xffffffffc00c40f8 0x1ffffffffe006207

def z774 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x27c003f83ff07f0f 0xa13e001fc1ff83f8

def z775 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0x9c3f8fc7ff0c38f6 0x14e1fc7e3ff861c7

def z776 : W := mkw 0xa00880407fffffa5 0x8d00440203fffffd 0x200000003fffffef 0xf100000001ffffff

def z777 : W := mkw 0x0a08142a58889da0 0x005040a152c444ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z778 : W := mkw 0x8b18542ad8ca9da4 0x0458c2a156c654ed 0xfbf87c3ff8fffffd 0xffdfc3e1ffc7ffff

def z779 : W := mkw 0x808aa0000a2f0000 0x8c04550000517800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z780 : W := mkw 0x9fbee0002e6f0000 0x9cfdf70001737800 0x9ffff000077f8002 0xccffff80003bfc00

def z781 : W := mkw 0x34250a8524002002 0x09a1285429200100 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z782 : W := mkw 0xa00880406f2f68c2 0x8d00440203797b46 0x200000003f0ff8ee 0x5100000001f87fc7

def z783 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0xffff8fc7fffc78ff 0x9ffffc7e3fffe3c7

def z784 : W := mkw 0xdff77fbf80028124 0x76ffbbfdfc001409 0xdfffffffc0038010 0x4efffffffe001c00

def z785 : W := mkw 0x404111de4110cbe8 0x0202088ef208865f 0x40000fffc0007ff0 0x3200007ffe0003ff

def z786 : W := mkw 0x60411ffec110ffed 0x230208fff60887ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z787 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0xe00003fe000c47e8 0x3f00001ff000623f

def z788 : W := mkw 0x8bbee0003eef0000 0x9c5df70001f77800 0xa3fff0003fff800f 0xc51fff8001fffc00

def z789 : W := mkw 0x54f77fbf80000000 0x72a7bbfdfc000000 0xdc3fffffc0000010 0x0ee1fffffe000000

def z790 : W := mkw 0x5ff77fbf80310208 0x72ffbbfdfc018810 0xdfffffffc0700010 0x8efffffffe038000

def z791 : W := mkw 0x4ad37fbf80000000 0x62569bfdfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z792 : W := mkw 0x5f651fbf80000000 0x62fb28fdfc000000 0xdfff8fffc0000010 0x0efffc7ffe000000

def z793 : W := mkw 0x1e250ea510801400 0x00f12875288400a0 0xfe3f8ffff8807f1d 0x2ff1fc7fffc403f8

def z794 : W := mkw 0x95bee0003eef0000 0x9cadf70001f77800 0xa5fff0003fff800f 0xc52fff8001fffc00

def z795 : W := mkw 0x5ff76fb580000000 0x72ffbb7dac000000 0x5fff8ff9c0000010 0x0afffc7fce000000

def z796 : W := mkw 0x54251a8f80000000 0x42a128d47c000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z797 : W := mkw 0xdf7d51de3ddac368 0x9efbea8ef1eed61b 0x583803fe380047e4 0x32c1c01ff1c0023f

def z798 : W := mkw 0x0b6d85b55adc1ec3 0x285b6c2daad6e0f6 0x83ff803fc0fc07f1 0xb41ffc01fe07e03f

def z799 : W := mkw 0xa00880407fdeffe7 0x0d00440203fef7ff 0x200000003fffffef 0xf100000001ffffff

def z800 : W := mkw 0x8b92e00012e70000 0x945c970000973800 0x07c7f00007f38003 0xc03e3f80003f9c00

def z801 : W := mkw 0x7ff77fbfa4002002 0x7bffbbfdfd200100 0xdfffffffc0000010 0x0efffffffe000000

def z802 : W := mkw 0x1482a00026250000 0x00a4150001312800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z803 : W := mkw 0x5ff77fbf80008120 0x72ffbbfdfc000409 0xdfffffffc0838711 0x6efffffffe041c38

def z804 : W := mkw 0x3f0880407fcc68c2 0x09f8440203fe6346 0x3fc000003ffc78ef 0x99fe000001ffe3c7

def z805 : W := mkw 0x14354a8580000000 0x50a1aa542c000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z806 : W := mkw 0x342d0ac5490868c2 0x01a168562a484346 0xfc3f8fc7f80c78fc 0x1fe1fc7e3fc063c7

def z807 : W := mkw 0x5fe72fb500000000 0x72ff397da8000000 0xdfff8fffc0000010 0x0efffc7ffe000000

def z808 : W := mkw 0xa00880407fbfffee 0x0d00440203fdffff 0x200000003fffffef 0xf100000001ffffff

def z809 : W := mkw 0x40411bdf0110c368 0x020208def808861b 0x40000fffc00047f0 0x3200007ffe00023f

def z810 : W := mkw 0x342d8ac56f1c6ac2 0x09a16c562b78e356 0xfc3f8fc7fffc7fff 0xbfe1fc7e3fffe3ff

def z811 : W := mkw 0xcbd2753a90f3972d 0x265e93a9d4879cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z812 : W := mkw 0x7ff77fbfb4c03401 0x73ffbbfdfda601a0 0xfffffffffff0381f 0x8fffffffffff81c0

def z813 : W := mkw 0x002d80c54b0c48c2 0x08016c062a586246 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z814 : W := mkw 0x54a72a8500000000 0x52a5395428000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z815 : W := mkw 0x800880404b3fcbec 0x040044020259fe5f 0x2000000007ffc7eb 0xf1000000003ffe3f

def z816 : W := mkw 0x34400b5035d07601 0x01a2005a81ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z817 : W := mkw 0xd5ef2b95588a9da4 0x76af795caac454ed 0x25c783c0388fffed 0x712e3c1e01c47fff

def z818 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0x620003fe008047e9 0x3b10001ff004023f

def z819 : W := mkw 0x0b82a00012e50000 0x005c150000972800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z820 : W := mkw 0x94bee0002e2f0000 0x9ca5f70001717800 0xbffff0003fff800f 0xcdffff8001fffc00

def z821 : W := mkw 0x40b7708f80000000 0x5205bb847c000000 0xc43ff3c7c0000010 0x0e21ff9e3e000000

def z822 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0xffffffffc7ffc7fb 0xfffffffffe3ffe3f

def z823 : W := mkw 0x8a18542ad88a9da4 0x0450c2a156c454ed 0xfff87c3fffffffff 0xffffc3e1ffffffff

def z824 : W := mkw 0x200880406f0ce9e2 0x090044020378674f 0x200000003f8fffef 0x7100000001fc7fff

def z825 : W := mkw 0x404111df8110c368 0x4202088efc08861b 0x400003ffc00047f0 0x3200001ffe00023f

def z826 : W := mkw 0x8b9ae0003eef0000 0x9c5cd70001f77800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z827 : W := mkw 0xbe35deefb786f566 0x0df1aef77dbc37ab 0x0607f3f807838703 0x60303f9fc03c1c38

def z828 : W := mkw 0x5ff77fbfb4c00000 0x72ffbbfdfda60000 0xdffffffff8000014 0x0effffffffc00000

def z829 : W := mkw 0xcbd2753a90d29725 0x765e93a9d48694b9 0x03c0703800f38701 0xe01e0381c0079c38

def z830 : W := mkw 0x9fbee4203eef1401 0xbcfdf72101f778a0 0xbffff0003fff800f 0xcdffff8001fffc00

def z831 : W := mkw 0x95aea0003eef0000 0x9cad750001f77800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z832 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0xe00000063f0c78ee 0x1f00000031f863c7

def z833 : W := mkw 0xbfbeea003eef2000 0x9dfdf75001f77900 0xbffffc003fffb80f 0xcdffffe001fffdc0

def z834 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xd83fffffc0000010 0x06c1fffffe000000

def z835 : W := mkw 0xcbd2753a90b3972c 0x765e93a9d4859cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z836 : W := mkw 0x200880407ffdffeb 0x0900440203ffefff 0x200000003fffffef 0xf100000001ffffff

def z837 : W := mkw 0xdff77fbf90f38328 0xf6ffbbfdfc879c19 0xdfffffffc0f38711 0xeefffffffe079c38

def z838 : W := mkw 0x2b40057035d07601 0x215a002b81ae83b0 0x67c003f83ff07f0f 0xab3e001fc1ff83f8

def z839 : W := mkw 0x9fbee000feef0884 0x9cfdf70007f77844 0xbffff001ffff801f 0xcdffff800ffffc00

def z840 : W := mkw 0x142d8a856e0c0880 0x08a16c542b706044 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z841 : W := mkw 0x5ff77fbf90c01401 0x72ffbbfdfc8600a0 0xdfffffffc0000010 0x0efffffffe000000

def z842 : W := mkw 0x3e400f7035907600 0x01f2007b81ac83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z843 : W := mkw 0x14250a8500000000 0x00a1285428000000 0x1c3f8fc1c0000010 0x00e1fc7e0e000000

def z844 : W := mkw 0x6bdaf57aef0c68c2 0x7b5ed7abd7786346 0x23c070383f0c78ee 0x111e0381c1f863c7

def z845 : W := mkw 0x5ff77fbf80008120 0x72ffbbfdfc000409 0xdfffffffc00f80f0 0x5efffffffe007c07

def z846 : W := mkw 0x342d0ac56d086880 0x01a168562b684344 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z847 : W := mkw 0x5fb77a8f80000000 0x52fdbbd47c000000 0xdfffffc7c0000010 0x0efffffe3e000000

def z848 : W := mkw 0x9fbee420beef0000 0xfcfdf72105f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z849 : W := mkw 0x5ff76fb580000000 0x72ffbb7dac000000 0xddff8fc7c0000010 0x0eeffc7e3e000000

def z850 : W := mkw 0xbf504f7035d27601 0x25fa827b81ae93b0 0x7fc07ff83ff3ff0f 0xebfe03ffc1ff9ff8

def z851 : W := mkw 0xab936ac551e368c2 0x955c9b562a8f1b46 0x43c07fc7c0f3f8f1 0xd21e03fe3e079fc7

def z852 : W := mkw 0x0082a00002250000 0x0004150000112800 0xe7c7f03807ffc70b 0xef3e3f81c03ffe38

def z853 : W := mkw 0x7ff77fbfa4002000 0x73ffbbfdfd200100 0xdffffffff8003814 0x0effffffffc001c0

def z854 : W := mkw 0x5ff77b9f80000000 0x72ffbbdcfc000000 0x9ffff3c7c0000010 0x0cffff9e3e000000

def z855 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0x87fff3ffc0000010 0x043fff9ffe000000

def z856 : W := mkw 0x60411fffc110ffa5 0x630208fffe0887fd 0x40000fffc0007ff0 0x3200007ffe0003ff

def z857 : W := mkw 0x9fbee0007eef08c2 0x9cfdf70003f77846 0xbffff0003fff80ef 0xddffff8001fffc07

def z858 : W := mkw 0xbfbee0007eef2882 0x9dfdf70003f77944 0xbffff0003fffb80f 0xcdffff8001fffdc0

def z859 : W := mkw 0x54b77a8f80000000 0x52a5bbd47c000000 0x843ff3c7c0000010 0x0421ff9e3e000000

def z860 : W := mkw 0x55f77b9f80000000 0x72afbbdcfc000000 0xc7fff3ffc0000010 0x0e3fff9ffe000000

def z861 : W := mkw 0x14250a8500000000 0x00a1285428000000 0xfc3f8fc7f800781c 0x0fe1fc7e3fc003c0

def z862 : W := mkw 0x2040015025106200 0x0102000a81288310 0x67c003f83ff07f0f 0xab3e001fc1ff83f8

def z863 : W := mkw 0x40411ffe0110c368 0x220208fff008861b 0x40000ffe000047e0 0x3200007ff000023f

def z864 : W := mkw 0x200880406f6d68c2 0x89004402037b6b46 0x200000003f7c78ee 0x9100000001fbe3c7

def z865 : W := mkw 0x0082a00002250000 0x0004150000112800 0x07c7f00007f38003 0xc03e3f80003f9c00

def z866 : W := mkw 0x14a72a8500000000 0x00a5395428000000 0xdfffffc7c0000010 0x0efffffe3e000000

def z867 : W := mkw 0xcad375be90b3972c 0x06569badf4859cb9 0xdfffffffc0f38711 0xeefffffffe079c38

def z868 : W := mkw 0x9fbee420feef1c84 0x9cfdf72107f778e4 0xfffffc39ffffff1f 0xefffffe1cffffff8

def z869 : W := mkw 0x5f755fbf80000000 0x72fbaafdfc000000 0xdc3f8fffc0000010 0x0ee1fc7ffe000000

def z870 : W := mkw 0xdff77fbf90e39524 0xf6ffbbfdfc871ca9 0xdfffffffc0f38711 0xeefffffffe079c38

def z871 : W := mkw 0x9fbee4203eef1400 0x9cfdf72101f778a0 0xbffff0383fff870f 0xedffff81c1fffc38

def z872 : W := mkw 0x15aea0002e6d0000 0x98ad750001736800 0xbffff0003fff800f 0xcdffff8001fffc00

def z873 : W := mkw 0x404115fe8110c368 0x620208aff408861b 0x400003fe000047e0 0x3200001ff000023f

def z874 : W := mkw 0x5ff77fbf80108328 0x72ffbbfdfc008419 0xdfffffffc0000710 0x2efffffffe000038

def z875 : W := mkw 0x352d8ac56f4c68c2 0x99a96c562b7a6346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z876 : W := mkw 0x5ff77fbf80100200 0x72ffbbfdfc008010 0xdfffffffc0f00711 0xaefffffffe078038

def z877 : W := mkw 0x9fbee420beef1404 0x9cfdf72105f778a0 0xbffff0003fff800f 0xcdffff8001fffc00

def z878 : W := mkw 0xbfbeee21feef2882 0xfdfdf7710ff77944 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z879 : W := mkw 0x8a92e00012a70000 0x0454970000953800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z880 : W := mkw 0x5ff77fbfb4d01601 0x72ffbbfdfda680b0 0xfffffffffff0071f 0xafffffffffff8038

def z881 : W := mkw 0xdff77fbfb4e30000 0xf6ffbbfdfda71800 0xfffffffffff3801f 0xcfffffffffff9c00

def z882 : W := mkw 0x54651b9f00000000 0x02a328dcf8000000 0xdc3f8fffc0000010 0x0ee1fc7ffe000000

def z883 : W := mkw 0x1f755fbf80000000 0x20fbaafdfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z884 : W := mkw 0x5ff77fbf80610000 0xf2ffbbfdfc030800 0xdfffffffc0700010 0x8efffffffe038000

def z885 : W := mkw 0x14250ea580000000 0x60a128752c000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z886 : W := mkw 0x000880404b3dcbe8 0x000044020259ee5f 0x200000003fffffef 0xf100000001ffffff

def z887 : W := mkw 0x00b6e00002250000 0x1005b70000112800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z888 : W := mkw 0x352d8ac56f0c68c2 0x79a96c562b786346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z889 : W := mkw 0x342d0ac56d0868c2 0x09a168562b684346 0xdc3f8fc7f80078f4 0x1ee1fc7e3fc003c7

def z890 : W := mkw 0x14251a8f00008120 0x00a128d478000409 0xfe3fffffc08fc7f9 0x7ff1fffffe047e3f

def z891 : W := mkw 0x5ff77fbfa4400000 0x72ffbbfdfd220000 0xdfffffffc7700012 0x8efffffffe3b8000

def z892 : W := mkw 0x34250ac5650068c2 0x01a128562b280346 0xfc3f8fc7ff0078fe 0x1fe1fc7e3ff803c7

def z893 : W := mkw 0xca5955fed99adfec 0x0652caaff6ccd6ff 0x58380ffff8007ff4 0x32c1c07fffc003ff

def z894 : W := mkw 0x0a10d46a8335c368 0x005086a35419ae1b 0xfa387c3fc7ffc7fb 0xffd1c3e1fe3ffe3f

def z895 : W := mkw 0x200880406f0cfde6 0x09004402037867ef 0x200000003f0c7fee 0x3100000001f863ff

def z896 : W := mkw 0x00250a8500000000 0x0001285428000000 0xc03f8fc7c0000010 0x0601fc7e3e000000

def z897 : W := mkw 0x1ff66f3180000000 0x70ffb3798c000000 0xdffffff9c0000010 0x0effffffce000000

def z898 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0x5dc00ff83f707f06 0xa2ee007fc1fb83f8

def z899 : W := mkw 0xc0cb319e588a9da4 0x0606598cf2c454ed 0xe7c7f3fe388fffed 0x7f3e3f9ff1c47fff

def z900 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0x1ffffff9c0000010 0x00ffffffce000000

def z901 : W := mkw 0x0a82a00012a50000 0x0054150000952800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z902 : W := mkw 0x8a18500a588a89a0 0x0450c28052c4544d 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z903 : W := mkw 0x00c2b15a0335c320 0x0006158ad019ae19 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z904 : W := mkw 0x00aea0000a2d0000 0x0805750000516800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z905 : W := mkw 0x2b400f7035d07601 0x215a007b81ae83b0 0x63c00ff83ff07f0f 0xa31e007fc1ff83f8

def z906 : W := mkw 0x1f40057035d05600 0x00fa002b81ae82b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z907 : W := mkw 0x14250a8500000000 0x00a1285428000000 0x843f83c7c0000010 0x0421fc1e3e000000

def z908 : W := mkw 0x342d8a856e0c28c2 0x09a16c542b706146 0xdc3f8fc7f80c38f4 0x1ee1fc7e3fc061c7

def z909 : W := mkw 0x9f9ae0003eef0000 0x04fcd70001f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z910 : W := mkw 0x5ff77b9f00000000 0x12ffbbdcf8000000 0xdfffffffc0000010 0x0efffffffe000000

def z911 : W := mkw 0x0a10542a90809520 0x005082a1548404a9 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z912 : W := mkw 0x9fbee0007eef1c84 0x9cfdf70003f778e4 0xbffff0003fffb80f 0xcdffff8001fffdc0

def z913 : W := mkw 0x9f92e00036e70000 0x94fc970001b73800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z914 : W := mkw 0x40bff08fca2d89ea 0x5a05ff847e516c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z915 : W := mkw 0x9e355eaf90829524 0x04f1aaf57c8414a9 0xde3fffffc0838711 0x6ef1fffffe041c38

def z916 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0xffc07ff83fffff0f 0xeffe03ffc1fffff8

def z917 : W := mkw 0x94aea0003eef0000 0x8ca5750001f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z918 : W := mkw 0x604111de4110ebea 0x0302088ef208875f 0x400003fe00007fe0 0x3200001ff00003ff

def z919 : W := mkw 0x0b92e00002250000 0x105c970000112800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z920 : W := mkw 0x4af77fbf80000000 0x7257bbfdfc000000 0xda3fffffc0000010 0x0ed1fffffe000000

def z921 : W := mkw 0xc0bff08f4a2f89ea 0x9e05ff847a517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z922 : W := mkw 0x40411fffc110dfec 0x620208fffe0886ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z923 : W := mkw 0x80bff08fca2f89e6 0x9c05ff847e517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z924 : W := mkw 0x3f250ea534c03401 0x21f9287529a601a0 0xdc3f8fc7f8003814 0x0ee1fc7e3fc001c0

def z925 : W := mkw 0x60411fff8110f769 0x630208fffc0887bb 0x40000fffc0007ff0 0x3200007ffe0003ff

def z926 : W := mkw 0x008aa0004a2d0880 0x0004550002516844 0xfffffc07fffff8ff 0xdfffffe03fffffc7

def z927 : W := mkw 0x5fe73fbf00000000 0x22ff39fdf8000000 0xdfffffffc0000010 0x0efffffffe000000

def z928 : W := mkw 0x5ff77fbf80008168 0x72ffbbfdfc00040b 0xdfffffffc00000f0 0x1efffffffe000007

def z929 : W := mkw 0x54a73a8f00000000 0x02a539d478000000 0xdc3fffc7c0000010 0x0ee1fffe3e000000

def z930 : W := mkw 0x342c8a406f0c6880 0x09a1645203786344 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z931 : W := mkw 0x7ff77fbfb4c03401 0x73ffbbfdfda601a0 0xfffffffff8807f1d 0x2fffffffffc403f8

def z932 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0x000003c6000000e0 0x1000001e30000007

def z933 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0xfff80ffffff07f1f 0xafffc07fffff83f8

def z934 : W := mkw 0x1f354ea580000000 0x70f9aa752c000000 0x1c3f8fc1c0000010 0x00e1fc7e0e000000

def z935 : W := mkw 0x40e7319f00000000 0x0207398cf8000000 0xc7fff3ffc0000010 0x0e3fff9ffe000000

def z936 : W := mkw 0x9fbee0001aaf0000 0x14fdf70000d57800 0xbffff0003fff800f 0xcdffff8001fffc00

def z937 : W := mkw 0x8018542ac80a9da4 0x0400c2a1564054ed 0xf8387c3ff80ffffc 0x7fc1c3e1ffc07fff

def z938 : W := mkw 0x5ff77fbf90f19729 0x72ffbbfdfc878cb9 0xdfffffffc0f38711 0xeefffffffe079c38

def z939 : W := mkw 0x5ff77fbf80001400 0x72ffbbfdfc0000a0 0xdfffffffc0007f10 0x2efffffffe0003f8

def z940 : W := mkw 0x5ff77fbf80210000 0x72ffbbfdfc010800 0xdfffffffc0f38011 0xcefffffffe079c00

def z941 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0xffffffffc7f0001b 0x8ffffffffe3f8000

def z942 : W := mkw 0x8082a00012e70000 0x8404150000973800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z943 : W := mkw 0x8a184420588a1c80 0x0450c22102c450e4 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z944 : W := mkw 0x8bbee0001aef0000 0x9c5df70000d77800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z945 : W := mkw 0xdff77fbf80230000 0xf6ffbbfdfc011800 0xdfffffffc0038010 0x4efffffffe001c00

def z946 : W := mkw 0x5e755fbf80000000 0x62f3aafdfc000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z947 : W := mkw 0x202d8ac54b0c68c2 0x09016c562a586346 0xf83f8fc7f80c78fc 0x1fc1fc7e3fc063c7

def z948 : W := mkw 0x200880406f2d68c2 0x0900440203796b46 0x200000003ffff8ef 0xd100000001ffffc7

def z949 : W := mkw 0x0083b0ce0325c160 0x00041d8670192e0b 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z950 : W := mkw 0x404115fe8110d76c 0x020208aff40886bb 0x400003fe000047e0 0x3200001ff000023f

def z951 : W := mkw 0x75e7abd52775624a 0x9baf3d5ea93bab12 0x05c783c007700002 0x802e3c1e003b8000

def z952 : W := mkw 0x15a6a00026650000 0x98ad350001332800 0x85c7f000077f8002 0xc42e3f80003bfc00

def z953 : W := mkw 0x342d0a856c082882 0x09a168542b604144 0xfc3f8fc7f80c78fc 0x1fe1fc7e3fc063c7

def z954 : W := mkw 0x4bd375be80000000 0x725e9badf4000000 0xdfffffffc0000010 0x0efffffffe000000

def z955 : W := mkw 0x408bb08e4a2d89e8 0x02045d8472516c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z956 : W := mkw 0x1fb6e00036e50000 0x10fdb70001b72800 0xbffff0003fff800f 0xcdffff8001fffc00

def z957 : W := mkw 0x1f400f3034c01400 0x20fa007981a600a0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z958 : W := mkw 0xa00880407fff7ec3 0x8d00440203fffbf6 0x200000003fffffef 0xf100000001ffffff

def z959 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0x000000003f003806 0x0000000001f801c0

def z960 : W := mkw 0x1ff67f3a80000000 0x30ffb3f9d4000000 0xdfffffffc0000010 0x0efffffffe000000

def z961 : W := mkw 0x5ff77fbf80500201 0x72ffbbfdfc028010 0xdfffffffc0700010 0x8efffffffe038000

def z962 : W := mkw 0xbfbeea013eef2002 0x9dfdf75009f77900 0xbffff0003fff800f 0xcdffff8001fffc00

def z963 : W := mkw 0xdff77fbf90d29725 0x76ffbbfdfc8694b9 0xdfffffffc0f38711 0xeefffffffe079c38

def z964 : W := mkw 0x40c3b19e02258120 0x02061d8cf0112c09 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z965 : W := mkw 0x15a6a00002250000 0x10ad350000112800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z966 : W := mkw 0x8008100a588a9da4 0x0400408052c454ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z967 : W := mkw 0x9fb6e00036e70000 0x9cfdb70001b73800 0x9ffff00007f38003 0xccffff80003f9c00

def z968 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x27c7f0003fff800f 0xc13e3f8001fffc00

def z969 : W := mkw 0x2a400f7011907601 0x2152007b808c83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z970 : W := mkw 0x14b76a8500000000 0x10a5bb5428000000 0xdc3fffc7c0000010 0x0ee1fffe3e000000

def z971 : W := mkw 0x40f7719f80000000 0x5207bb8cfc000000 0xc03ff3ffc0000010 0x0601ff9ffe000000

def z972 : W := mkw 0x54f77b9f80000000 0x52a7bbdcfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z973 : W := mkw 0x1faea0003eed0000 0x08fd750001f76800 0xbffff0003fff800f 0xcdffff8001fffc00

def z974 : W := mkw 0x3f088e607fcc7cc3 0x29f8447303fe63e6 0x38000c003f0c78ee 0x11c0006001f863c7

def z975 : W := mkw 0x200880407f8c7cc2 0x0900440203fc63e6 0x200000003f8c7fef 0x3100000001fc63ff

def z976 : W := mkw 0xa00880407f8e7cc6 0x0d00440203fc73e6 0x200000003f0c78ee 0x1100000001f863c7

def z977 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0xfe3f8fffff8c7fff 0x3ff1fc7ffffc63ff

def z978 : W := mkw 0x4bd2753a90f19729 0x725e93a9d4878cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z979 : W := mkw 0x0082a00036e50000 0x0004150001b72800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z980 : W := mkw 0x35400b5025506201 0x21aa005a812a8310 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z981 : W := mkw 0x5ff77fbf90d01601 0x72ffbbfdfc8680b0 0xfffffffff8f07f1d 0xafffffffffc783f8

def z982 : W := mkw 0x15650b9500000000 0x20ab285ca8000000 0xddff8fc7c0000010 0x0eeffc7e3e000000

def z983 : W := mkw 0x14250a8524000000 0x00a1285429200000 0xfc3f8fc7ff00001e 0x0fe1fc7e3ff80000

def z984 : W := mkw 0x2b4885707fdc7ec3 0x295a442b83fee3f6 0x23c000383ffc7fef 0xb11e0001c1ffe3ff

def z985 : W := mkw 0x7ff77fbf80003401 0x73ffbbfdfc0001a0 0xdfffffffc0003810 0x0efffffffe0001c0

def z986 : W := mkw 0xbfbeee20feef3c85 0xbdfdf77107f779e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z987 : W := mkw 0x0008142ac8089da4 0x000040a1564044ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z988 : W := mkw 0xaa18d46aff8efde6 0x0d50c6a357fc77ef 0x220070383f8fffef 0x71100381c1fc7fff

def z989 : W := mkw 0x54e73fbf80000000 0x62a739fdfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z990 : W := mkw 0x5ef77fbf80000000 0x02f7bbfdfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z991 : W := mkw 0x200880406f1c6ac2 0x090044020378e356 0x200000003ffc7fef 0xb100000001ffe3ff

def z992 : W := mkw 0x200880406f1c7ec3 0x090044020378e3f6 0x200000003f0c7fee 0x3100000001f863ff

def z993 : W := mkw 0xdff77fbf90c20000 0xf6ffbbfdfc861000 0xdfffffffc0000010 0x0efffffffe000000

def z994 : W := mkw 0x404911de4918cbe8 0x0202488ef248c65f 0xf8380ffff80c7ffc 0x3fc1c07fffc063ff

def z995 : W := mkw 0x5ff7719f80000000 0x52ffbb8cfc000000 0xdffff3ffc0000010 0x0effff9ffe000000

def z996 : W := mkw 0x40c331de0110c320 0x0206198ef0088619 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z997 : W := mkw 0x4a4115fe1190d768 0x025208aff08c86bb 0x7a000ffe38807fed 0x3bd0007ff1c403ff

def z998 : W := mkw 0x8a9ae420daaf1c84 0x0454d72106d578e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z999 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x87fff00007ff8003 0xc43fff80003ffc00

def z1000 : W := mkw 0x00a6a00002250000 0x9805350000112800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1001 : W := mkw 0x3f400f7025106200 0x21fa007b81288310 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1002 : W := mkw 0x3f000e6035c07400 0x01f8007301ae03a0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1003 : W := mkw 0x9fb6e00036e70000 0x9cfdb70001b73800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1004 : W := mkw 0x2008904a6f0ce9e2 0x090044825378674f 0xe200703e3f8fffef 0x7f100381f1fc7fff

def z1005 : W := mkw 0x14650b9500000000 0x00a3285ca8000000 0xdfff8fffc0000010 0x0efffc7ffe000000

def z1006 : W := mkw 0x342d8ac56f3d6aca 0x09a16c562b79eb56 0xfc3f8fc7ff7c78fe 0x9fe1fc7e3ffbe3c7

def z1007 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0xd83f8fc7f80c78f4 0x16c1fc7e3fc063c7

def z1008 : W := mkw 0xa00880406f0ee9e6 0x0d0044020378774f 0x200000003f0ff8ee 0x5100000001f87fc7

def z1009 : W := mkw 0x1e250ea500000000 0x00f1287528000000 0xde3f8fffc0000010 0x0ef1fc7ffe000000

def z1010 : W := mkw 0x200880406f2de9ea 0x0900440203796f4f 0x200000003f0ff8ee 0x5100000001f87fc7

def z1011 : W := mkw 0x3f640f7035d07601 0xb9fb207b81ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1012 : W := mkw 0x75e7abd52735624a 0x7baf3d5ea939ab12 0x05c783c007700002 0x802e3c1e003b8000

def z1013 : W := mkw 0x404115fe0110d768 0x020208aff00886bb 0x40000ffe00007fe0 0x3200007ff00003ff

def z1014 : W := mkw 0x352d8ac56f4c68c2 0x09a96c562b7a6346 0xfdff8fc7ff7c78fe 0x9feffc7e3ffbe3c7

def z1015 : W := mkw 0x80bee0003eef0000 0x9c05f70001f77800 0xa7fff0003fff800f 0xcd3fff8001fffc00

def z1016 : W := mkw 0x14251a8f00000000 0x00a128d478000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1017 : W := mkw 0x9fbee4203eef0000 0x9cfdf72101f77800 0xfffffc383fff800f 0xcfffffe1c1fffc00

def z1018 : W := mkw 0x0025008500000000 0x0001280428000000 0xc43f83c7c0000010 0x0e21fc1e3e000000

def z1019 : W := mkw 0x0040015001104200 0x0002000a80088210 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1020 : W := mkw 0x14a6a00026250000 0x08a5350001312800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1021 : W := mkw 0x342c8a416f0c68c2 0x09a164520b786346 0x200000003f0c78ee 0x1100000001f863c7

def z1022 : W := mkw 0x0a18542ac80889a0 0x0050c2a15640444d 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z1023 : W := mkw 0x15a6a00026650000 0x98ad350001332800 0x07c7f00007f38003 0xc03e3f80003f9c00

def z1024 : W := mkw 0xa00880407f8e68c2 0x0d00440203fc7346 0x200000003f8ff8ef 0x5100000001fc7fc7

def z1025 : W := mkw 0x0a1154ae80000000 0x00508aa574000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1026 : W := mkw 0x5fb77eaf80000000 0x72fdbbf57c000000 0xdc3fffc7c0000010 0x0ee1fffe3e000000

def z1027 : W := mkw 0x34098ac46f0c68c0 0x01a04c5623786346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1028 : W := mkw 0x55e73b9f00000000 0x72af39dcf8000000 0xdfffffffc0000010 0x0efffffffe000000

def z1029 : W := mkw 0x9fbee420beef0000 0x9cfdf72105f77800 0xbffffc01ffff801f 0xcdffffe00ffffc00

def z1030 : W := mkw 0x3f640f7135d07601 0x21fb207b89ae83b0 0x7ff80ff9fff07f1f 0xabffc07fcfff83f8

def z1031 : W := mkw 0x7f411ffe35d0f769 0x23fa08fff1ae87bb 0x58000ffe38007fe4 0x32c0007ff1c003ff

def z1032 : W := mkw 0x35400f7035d07601 0x21aa007b81ae83b0 0x65c00ff83ff07f0f 0xa32e007fc1ff83f8

def z1033 : W := mkw 0x4bf775bf80000000 0x725fbbadfc000000 0xc7fff3ffc0000010 0x0e3fff9ffe000000

def z1034 : W := mkw 0x7ff77fbfb4d03601 0x73ffbbfdfda681b0 0xdffffffff8f03f15 0xaeffffffffc781f8

def z1035 : W := mkw 0x95bee0002e6f0000 0x9cadf70001737800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z1036 : W := mkw 0x7ff77fbfa4402001 0x73ffbbfdfd220100 0xdfffffffc0000010 0x0efffffffe000000

def z1037 : W := mkw 0xbfbeea003eef2001 0xbdfdf75001f77900 0xbffff0003fff800f 0xcdffff8001fffc00

def z1038 : W := mkw 0x35400b5035d07601 0x21aa005a81ae83b0 0x67c003f83ff07f0f 0xab3e001fc1ff83f8

def z1039 : W := mkw 0xc0bff08eca2f89ec 0x9e05ff8476517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z1040 : W := mkw 0x5ff77fbf80101601 0x72ffbbfdfc0080b0 0xdfffffffc0000710 0x2efffffffe000038

def z1041 : W := mkw 0x9fbee420feef1c84 0x9cfdf72107f778e4 0xfffffc07fffff8ff 0xdfffffe03fffffc7

def z1042 : W := mkw 0xc0bff08fca2f89ec 0x5605ff847e517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z1043 : W := mkw 0x60411bdf0110e36a 0x030208def808871b 0x400003fe000047e0 0x3200001ff000023f

def z1044 : W := mkw 0x0a82a42012a51400 0x00541521009528a0 0xffc7fc383fffff0f 0xeffe3fe1c1fffff8

def z1045 : W := mkw 0x95b6e00026670000 0x9cadb70001333800 0x05c7f00007738002 0xc02e3f80003b9c00

def z1046 : W := mkw 0x408bb08e4a2d89ea 0x0a045d8472516c4f 0x8007f006000f80e0 0x54003f8030007c07

def z1047 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0xfffff0383fffc70f 0xefffff81c1fffe38

def z1048 : W := mkw 0x14251eaf80000000 0x00a128f57c000000 0xdc3f8fffc0000010 0x0ee1fc7ffe000000

def z1049 : W := mkw 0x20400f7035d07601 0x2102007b81ae83b0 0x67c00ff83ff07f0f 0xab3e007fc1ff83f8

def z1050 : W := mkw 0x1f354a8500000000 0x10f9aa5428000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z1051 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x9dfff0003f7f8006 0xc4efff8001fbfc00

def z1052 : W := mkw 0x14650fb500000000 0x20a3287da8000000 0xdc3f8fffc0000010 0x0ee1fc7ffe000000

def z1053 : W := mkw 0x54e73b9f00318328 0x02a739dcf8018c19 0xdfffffffc0f38711 0xeefffffffe079c38

def z1054 : W := mkw 0x75e7abd52775624b 0x2baf3d5ea93bab12 0x05c783c007700002 0x802e3c1e003b8000

def z1055 : W := mkw 0x5ff77fbf80008120 0x72ffbbfdfc000409 0xdfffffffc00047f0 0x3efffffffe00023f

def z1056 : W := mkw 0x200880406f1cebea 0x090044020378e75f 0x200000003f0c7fee 0x3100000001f863ff

def z1057 : W := mkw 0x404115fe8110c368 0x020208aff408861b 0x40000fffc00047f0 0x3200007ffe00023f

def z1058 : W := mkw 0xbfbee0003eef3401 0x9dfdf70001f779a0 0xbffff0003fffb80f 0xcdffff8001fffdc0

def z1059 : W := mkw 0x404111de4110dfec 0x0202088ef20886ff 0x400003fe00007fe0 0x3200001ff00003ff

def z1060 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0x9dffffc7c0000010 0x04effffe3e000000

def z1061 : W := mkw 0x3f744f7035d07601 0x31fba27b81ae83b0 0x7ff80ff83ff07f0f 0xabffc07fc1ff83f8

def z1062 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z1063 : W := mkw 0x55f77b9f80000000 0x72afbbdcfc000000 0xddffffc7c0000010 0x0eeffffe3e000000

def z1064 : W := mkw 0x55f77fbf80000000 0x72afbbfdfc000000 0xc5ffffffc0000010 0x062ffffffe000000

def z1065 : W := mkw 0x8a9ae0003eef0000 0x8c54d70001f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1066 : W := mkw 0x9fb6600034e30000 0x94fdb30001a71800 0xbffff0003ff3800f 0xcdffff8001ff9c00

def z1067 : W := mkw 0xbfbeee203eef3401 0xbdfdf77101f779a0 0xfffffc383fffff0f 0xefffffe1c1fffff8

def z1068 : W := mkw 0x3f504f7035d07601 0x21fa827b81ae83b0 0xfff87ff83ff07f0f 0xafffc3ffc1ff83f8

def z1069 : W := mkw 0x1f250a8500000000 0x00f9285428000000 0xdfff8fc7c0000010 0x0efffc7e3e000000

def z1070 : W := mkw 0x0001008400000000 0x0000080420000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z1071 : W := mkw 0x0a92e00002250000 0x0054970000112800 0xbffff00007ff800b 0xcdffff80003ffc00

def z1072 : W := mkw 0x404111de0110c368 0x0202088ef008861b 0x000003f800000700 0x2000001fc0000038

def z1073 : W := mkw 0x34250a8524002000 0x01a1285429200100 0xdc3f8fc7f8003814 0x0ee1fc7e3fc001c0

def z1074 : W := mkw 0x14250a8500000000 0x00a1285428000000 0xfc3f8fc7c00c40f8 0x1fe1fc7e3e006207

def z1075 : W := mkw 0x40f7719f80000000 0x5207bb8cfc000000 0x85fff3c7c0000010 0x042fff9e3e000000

def z1076 : W := mkw 0x8092e00002270000 0x9404970000113800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1077 : W := mkw 0x5eb77eaf80000000 0x52f5bbf57c000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1078 : W := mkw 0x0182a00002650000 0x900c150000132800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1079 : W := mkw 0x1fa6a00036e50000 0x98fd350001b72800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z1080 : W := mkw 0x9fbee0007eef0880 0x9cfdf70003f77844 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z1081 : W := mkw 0xcadaf57adbbfdfec 0x0656d7abd6ddfeff 0x23c070383fffffef 0xf11e0381c1ffffff

def z1082 : W := mkw 0x55f76b9580000000 0x72afbb5cac000000 0x05ff83c1c0000010 0x002ffc1e0e000000

def z1083 : W := mkw 0x00c3a1d403354240 0x00061d0ea019aa12 0xe7c7f3fe07ffc7eb 0xff3e3f9ff03ffe3f

def z1084 : W := mkw 0x1f250a8534c00000 0x00f9285429a60000 0xffff8fc7fff0001f 0x8ffffc7e3fff8000

def z1085 : W := mkw 0x808aa0001aaf0000 0x0404550000d57800 0xa7c7f0003fff800f 0xcd3e3f8001fffc00

def z1086 : W := mkw 0xbf3c4e217cca3c83 0xbdf9e2710be651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1087 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0x1ffff0003ff38007 0xc0ffff8001ff9c00

def z1088 : W := mkw 0x5ff77fbf90800000 0x72ffbbfdfc840000 0xfffffffff880001d 0x0fffffffffc40000

def z1089 : W := mkw 0x1fb6ee2182250000 0x70fdb7710c112800 0xbffffc01c7ff801b 0xcdffffe00e3ffc00

def z1090 : W := mkw 0x55e72b9500000000 0x72af395ca8000000 0x85ff83c7c0000010 0x042ffc1e3e000000

def z1091 : W := mkw 0x809ae0000a2f0000 0x0404d70000517800 0xa7fff00007ff800b 0xcd3fff80003ffc00

def z1092 : W := mkw 0x342d8ac56f0c68c2 0x09a16c562b786346 0x5c3f8fc7ff0078f6 0x12e1fc7e3ff803c7

def z1093 : W := mkw 0x2a0884607f8c7cc2 0x0950442303fc63e6 0x7a000c383f8c7fef 0x3bd00061c1fc63ff

def z1094 : W := mkw 0x60411fff4110ffeb 0x230208fffa0887ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z1095 : W := mkw 0x9fb6e00036e70000 0x9cfdb70001b73800 0x3fc7f0003ff3800f 0xc9fe3f8001ff9c00

def z1096 : W := mkw 0x1fb76ea580000000 0x70fdbb752c000000 0xdfffffc7c0000010 0x0efffffe3e000000

def z1097 : W := mkw 0x5ff77fbf80000000 0x72ffbbfdfc000000 0x5dff8fffc0000010 0x02effc7ffe000000

def z1098 : W := mkw 0x9f3cc0003ece0000 0x0cf9e60001f67000 0xbffff0003fff800f 0xcdffff8001fffc00

def z1099 : W := mkw 0x000880404b0c48c2 0x0800440202586246 0x20000000070c40ea 0x1100000000386207

def z1100 : W := mkw 0x9fbee0000a2f0000 0x9cfdf70000517800 0xbffff00007ff800b 0xcdffff80003ffc00

def z1101 : W := mkw 0xcbd2753a90f3972c 0x965e93a9d4879cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z1102 : W := mkw 0x40b77a8f80000000 0x5205bbd47c000000 0xc03fffc7c0000010 0x0601fffe3e000000

def z1103 : W := mkw 0x9fbeee203eef0000 0xbcfdf77101f77800 0xbffffc003fff800f 0xcdffffe001fffc00

def z1104 : W := mkw 0x95bee0002e6f0000 0x9cadf70001737800 0xbdfff0003f7f800e 0xcdefff8001fbfc00

def z1105 : W := mkw 0x8abee0001aaf0000 0x9c55f70000d57800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1106 : W := mkw 0x604111de0110f769 0x0302088ef00887bb 0x400003fe00007fe0 0x3200001ff00003ff

def z1107 : W := mkw 0x3f640f7135d07601 0x71fb207b89ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1108 : W := mkw 0xbf504f7035d27601 0xb5fa827b81ae93b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1109 : W := mkw 0x8b18542ad8ca9da4 0x9458c2a156c654ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z1110 : W := mkw 0x60411bde0110e369 0x230208def008871b 0x400003fe000047e0 0x3200001ff000023f

def z1111 : W := mkw 0x404111dec110cbec 0x0202088ef608865f 0x400003ffc00047f0 0x3200001ffe00023f

def z1112 : W := mkw 0x9fbee0007eef0880 0x9cfdf70003f77844 0xbffff0003ffff8ef 0xddffff8001ffffc7

def z1113 : W := mkw 0x5ff77fbf80009524 0x72ffbbfdfc0004a9 0xdfffffffc0000710 0x2efffffffe000038

def z1114 : W := mkw 0x75e7abd527756249 0x73af3d5ea93bab12 0x05c783c007700002 0x802e3c1e003b8000

def z1115 : W := mkw 0x1f754fb580000000 0x70fbaa7dac000000 0xdfff8fffc0000010 0x0efffc7ffe000000

def z1116 : W := mkw 0x60411fffc110ebea 0x630208fffe08875f 0x40000fffc0007ff0 0x3200007ffe0003ff

def z1117 : W := mkw 0x3f400f7035d07601 0x21fa007b81ae83b0 0xffc00ffe3ffc7fef 0xbffe007ff1ffe3ff

def z1118 : W := mkw 0x35400f7025507601 0x21aa007b812a83b0 0x7dc00ff83f707f0e 0xabee007fc1fb83f8

def z1119 : W := mkw 0x9fbee4203eef1400 0x9cfdf72101f778a0 0xbffffc003fffb80f 0xcdffffe001fffdc0

def z1120 : W := mkw 0x404111df4110cbea 0x0202088efa08865f 0x400003ffc00047f0 0x3200001ffe00023f

def z1121 : W := mkw 0x40411bdf0110c368 0x620208def808861b 0x400003fe000047e0 0x3200001ff000023f

def z1122 : W := mkw 0x9fb76a8510e30000 0x94fdbb5428871800 0xdfffffc7c0f38011 0xcefffffe3e079c00

def z1123 : W := mkw 0x1f250ea500000000 0x20f9287528000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z1124 : W := mkw 0x9fbeee21feef1c84 0xfcfdf7710ff778e4 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

def z1125 : W := mkw 0x9fbee001beef0000 0xdcfdf7000df77800 0xbffff001ffff801f 0xcdffff800ffffc00

def z1126 : W := mkw 0x1f355eaf80000000 0x70f9aaf57c000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1127 : W := mkw 0x20411fffc110ffe7 0x210208fffe0887ff 0x40000fffc0007ff0 0x3200007ffe0003ff

def z1128 : W := mkw 0xbf3c4e21fcca3c86 0x9df9e2710fe651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1129 : W := mkw 0xdff77fbf90821404 0x76ffbbfdfc8410a0 0xdfffffffc0000010 0x0efffffffe000000

def z1130 : W := mkw 0x9fbe60003cca0000 0x14fdf30001e65000 0xbffff0003fff800f 0xcdffff8001fffc00

def z1131 : W := mkw 0x55e72b9500000000 0x72af395ca8000000 0x1dff8fc1c0000010 0x00effc7e0e000000

def z1132 : W := mkw 0x34088a406f0c68c2 0x09a0445203786346 0x38000c003f0c78ee 0x11c0006001f863c7

def z1133 : W := mkw 0x9fbee0003eef1400 0x9cfdf70001f778a0 0xbffff0003fffff0f 0xedffff8001fffff8

def z1134 : W := mkw 0x2a40057035d07601 0x0152002b81ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1135 : W := mkw 0xbfbeea017eef2882 0x9dfdf7500bf77944 0xfffffc07fffff8ff 0xdfffffe03fffffc7

def z1136 : W := mkw 0xab9ae0407fef68c2 0x9d5cd70203ff7b46 0x23c070003ffff8ef 0xd11e038001ffffc7

def z1137 : W := mkw 0x0082a00026650000 0x8804150001332800 0xa7c7f00007ff800b 0xcd3e3f80003ffc00

def z1138 : W := mkw 0x9fbee0007eef0880 0x9cfdf70003f77844 0xbffff007ffff80ff 0xddffff803ffffc07

def z1139 : W := mkw 0xdff77fbf90829524 0x76ffbbfdfc8414a9 0xfffffffff883ff1d 0x6fffffffffc41ff8

def z1140 : W := mkw 0xc08bb08e4a2f89ec 0x06045d8472517c4f 0x8007f006000f80e0 0x54003f8030007c07

def z1141 : W := mkw 0x0040015011905600 0x0002000a808c82b0 0x67c003f83ff07f0f 0xab3e001fc1ff83f8

def z1142 : W := mkw 0x1f650fb510d01601 0x20fb287da88680b0 0xdfff8fffc0f00711 0xaefffc7ffe078038

def z1143 : W := mkw 0x3f400b5035d06200 0x01fa005a81ae8310 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1144 : W := mkw 0x0082a00002250000 0x0004150000112800 0x85c7f000077f8002 0xc42e3f80003bfc00

def z1145 : W := mkw 0x800880405b8edde4 0x0400440202dc76ef 0x200000003f8fffef 0x7100000001fc7fff

def z1146 : W := mkw 0x9ebee0003eaf0000 0x0cf5f70001f57800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1147 : W := mkw 0x80bee0000a2f0000 0x9c05f70000517800 0x85fff000077f8002 0xc42fff80003bfc00

def z1148 : W := mkw 0x5fd37fbe80000000 0x22fe9bfdf4000000 0xdfffffffc0000010 0x0efffffffe000000

def z1149 : W := mkw 0x40f77fbf80000000 0x7207bbfdfc000000 0xc7ffffffc0000010 0x0e3ffffffe000000

def z1150 : W := mkw 0x5ff775be80000000 0x12ffbbadf4000000 0xdfffffffc0000010 0x0efffffffe000000

def z1151 : W := mkw 0x55e73fbf80000000 0x72af39fdfc000000 0xddff8fffc0000010 0x0eeffc7ffe000000

def z1152 : W := mkw 0x1f82a00002250000 0x00fc150000112800 0xbfc7f00007ff800b 0xcdfe3f80003ffc00

def z1153 : W := mkw 0x9f3c4e21fcca1c84 0xfcf9e2710fe650e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1154 : W := mkw 0xa00880407fffffed 0x0500440203ffffff 0x200000003fffffef 0xf100000001ffffff

def z1155 : W := mkw 0x342d8ac56f5c6ac3 0x09a16c562b7ae356 0xfc3f8fc7ff7c78fe 0x9fe1fc7e3ffbe3c7

def z1156 : W := mkw 0x3f40015035d07601 0x01fa000a81ae83b0 0x7fc003f83ff07f0f 0xabfe001fc1ff83f8

def z1157 : W := mkw 0x40651fbf80000000 0x620328fdfc000000 0xc03f8fffc0000010 0x0601fc7ffe000000

def z1158 : W := mkw 0x40d3719e80000000 0x02069b8cf4000000 0xc7fff3ffc0000010 0x0e3fff9ffe000000

def z1159 : W := mkw 0x200980c46f0c68c2 0x09004c0623786346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1160 : W := mkw 0x5ff77fbf90c00000 0x72ffbbfdfc860000 0xdfffffffc0f00011 0x8efffffffe078000

def z1161 : W := mkw 0xcad2753a90829524 0x065693a9d48414a9 0x03c0703800838701 0x601e0381c0041c38

def z1162 : W := mkw 0x142d80c46f0c48c0 0x08a16c0623786246 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1163 : W := mkw 0x8b18542ad88a9da4 0x7458c2a156c454ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z1164 : W := mkw 0x00c2a1500335c368 0x0006150a8019ae1b 0xe7c7f3f807ffc7eb 0xff3e3f9fc03ffe3f

def z1165 : W := mkw 0x9fbee4207eef1c80 0x9cfdf72103f778e4 0xfffffc3fffffffff 0xffffffe1ffffffff

def z1166 : W := mkw 0x352d8ac56f4c68c3 0x29a96c562b7a6346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1167 : W := mkw 0x0009008448080880 0x0000480422404044 0xfc3f8fc7f80c78fc 0x1fe1fc7e3fc063c7

def z1168 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0xfffffc003ffff80f 0xcfffffe001ffffc0

def z1169 : W := mkw 0x35e7abd527756243 0xb9af3d5ea93bab12 0x05c783c007700002 0x802e3c1e003b8000

def z1170 : W := mkw 0x746d1bdf6d18ebea 0x0ba368defb68c75f 0x58380ffff8007ff4 0x32c1c07fffc003ff

def z1171 : W := mkw 0x34400f7025107601 0x21a2007b812883b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1172 : W := mkw 0x4af775bf80000000 0x5257bbadfc000000 0xdfffffffc0000010 0x0efffffffe000000

def z1173 : W := mkw 0x342d8ac56f6d68c2 0x89a16c562b7b6b46 0xfc3f8fc7ff7c78fe 0x9fe1fc7e3ffbe3c7

def z1174 : W := mkw 0x5ff77fbfa4000000 0x72ffbbfdfd200000 0xffffffffff00001e 0x0ffffffffff80000

def z1175 : W := mkw 0x0b40057011d05601 0x205a002b808e82b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1176 : W := mkw 0xc0bff08fca2f89a4 0xde05ff847e517c4d 0x803ff007c00f80f0 0x5401ff803e007c07

def z1177 : W := mkw 0xa00880407fffebea 0x8d00440203ffff5f 0x200000003fffffef 0xf100000001ffffff

def z1178 : W := mkw 0x9fbeea013eef0000 0xfcfdf75009f77800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1179 : W := mkw 0x1e354a8500000000 0x00f1aa5428000000 0xde3fffc7c0000010 0x0ef1fffe3e000000

def z1180 : W := mkw 0x142d8a854a0c08c2 0x08a16c542a506046 0xfc3f8fc7f80c78fc 0x1fe1fc7e3fc063c7

def z1181 : W := mkw 0x40c3b1de0335c368 0x02061d8ef019ae1b 0x87c7f3fe07ff87e3 0xf43e3f9ff03ffc3f

def z1182 : W := mkw 0x4bf77fbf80000000 0x725fbbfdfc000000 0xc3ffffffc0000010 0x061ffffffe000000

def z1183 : W := mkw 0xc0bff08fca2f89ee 0x0e05ff847e517c4f 0x803ff007c00f80f0 0x5401ff803e007c07

def z1184 : W := mkw 0x200880404b0c68c2 0x0900440202586346 0x00000000000c78e0 0x10000000000063c7

def z1185 : W := mkw 0x008aa0000a2d0000 0x0004550000516800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1186 : W := mkw 0x9fbee0003eef0000 0x9cfdf70001f77800 0xfffffc07ffff801f 0xcfffffe03ffffc00

def z1187 : W := mkw 0xb42d8ac56f2f68c2 0x8da16c562b797b46 0xfc3f8fc7ff0ff8fe 0x5fe1fc7e3ff87fc7

def z1188 : W := mkw 0x40f77b9f80000000 0x7207bbdcfc000000 0x803ff3c7c0000010 0x0401ff9e3e000000

def z1189 : W := mkw 0x200880406f0c68c2 0x0900440203786346 0x00000000070c00e2 0x1000000000386007

def z1190 : W := mkw 0xdff77fbf90820000 0x76ffbbfdfc841000 0xdfffffffc0838011 0x4efffffffe041c00

def z1191 : W := mkw 0x20098ac54b0c68c2 0x01004c562a586346 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1192 : W := mkw 0x34258ac527046040 0x01a12c5629382302 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1193 : W := mkw 0x142d8ac54b0c48c0 0x00a16c562a586246 0xfc3f8fc7ff0c78fe 0x1fe1fc7e3ff863c7

def z1194 : W := mkw 0x200880406f3d6aca 0x090044020379eb56 0x200000003f7c78ee 0x9100000001fbe3c7

def z1195 : W := mkw 0x200880407fcc7cc3 0x0900440203fe63e6 0x200000003f0c78ee 0x1100000001f863c7

def z1196 : W := mkw 0x200880407fcc68c2 0x0900440203fe6346 0x200000003ffc78ef 0x9100000001ffe3c7

def z1197 : W := mkw 0x54650b9500000000 0x62a3285ca8000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z1198 : W := mkw 0x1fbee0002e2d0000 0x18fdf70001716800 0xbffff0003fff800f 0xcdffff8001fffc00

def z1199 : W := mkw 0x1e354ea580000000 0x00f1aa752c000000 0xdc3f8fc7c0000010 0x0ee1fc7e3e000000

def z1200 : W := mkw 0x8b18542ad8ca9da5 0x2458c2a156c654ed 0xfa387c3ff88ffffd 0x7fd1c3e1ffc47fff

def z1201 : W := mkw 0xa00880407feffde6 0x8d00440203ff7fef 0x200000003fffffef 0xf100000001ffffff

def z1202 : W := mkw 0x3f82ae2036e53401 0x21fc157101b729a0 0xbfc7fc003fffb80f 0xcdfe3fe001fffdc0

def z1203 : W := mkw 0x3f504f70b5d07601 0x21fa827b85ae83b0 0x7ff80ff9fff07f1f 0xabffc07fcfff83f8

def z1204 : W := mkw 0xdff77fbf90829524 0x76ffbbfdfc8414a9 0xffffffffc08fc7f9 0x7ffffffffe047e3f

def z1205 : W := mkw 0x8bd2753a90f39725 0xb45e93a9d4879cb9 0x03c0703800f38701 0xe01e0381c0079c38

def z1206 : W := mkw 0xbf3c4e20fcca3c85 0xbdf9e27107e651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1207 : W := mkw 0xbf3c4e21fcca3c85 0x75f9e2710fe651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1208 : W := mkw 0x9fbee0017eef0882 0x9cfdf7000bf77844 0xbffff001ffff801f 0xcdffff800ffffc00

def z1209 : W := mkw 0x200880406f5c6ac3 0x09004402037ae356 0x200000003f7c78ee 0x9100000001fbe3c7

def z1210 : W := mkw 0xa00880407fce68c2 0x8d00440203fe7346 0x200000003f0c78ee 0x1100000001f863c7

def z1211 : W := mkw 0x14355a8f80000000 0x00a1aad47c000000 0xdc3fffc7c0000010 0x0ee1fffe3e000000

def z1212 : W := mkw 0xbf3c4e21fcca3c87 0x2df9e2710fe651e4 0x18380c01f8003814 0x00c1c0600fc001c0

def z1213 : W := mkw 0x3f504f70b5d07601 0x71fa827b85ae83b0 0x7fc00ff83ff07f0f 0xabfe007fc1ff83f8

def z1214 : W := mkw 0x9f8aa0003eef0000 0x8cfc550001f77800 0xbfc7f0003fff800f 0xcdfe3f8001fffc00

def z1215 : W := mkw 0x34aeaa016e2d2882 0x09a575500b716944 0xbffffc01ffffb81f 0xcdffffe00ffffdc0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z7,z6]),(0,[z1,z2,z3,z4,z5,z6,z8]),(0,[z1,z2,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z5,z6])],[(0,[z1,z2,z3,z4,z11,z5,z6]),(0,[z12,z1,z2,z3,z13,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z15]),(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z17,z3,z4,z5,z6])],[(0,[z12,z18,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z20]),(0,[z21,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z22,z3,z23,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z25,z6,z26])],[(0,[z1,z27,z2,z3,z4,z5,z6]),(0,[z28,z12,z1,z2,z3,z5,z6]),(0,[z12,z29,z1,z2,z3,z5,z6]),(0,[z14,z1,z2,z30,z3,z4,z5]),(0,[z31,z2,z3,z32,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z33]),(0,[z1,z2,z30,z3,z4,z34,z5])],[(1,[z1,z2,z3,z4,z35,z6]),(0,[z1,z2,z3,z4,z36,z5,z6]),(0,[z2,z3,z4,z5,z6,z37,z38]),(0,[z1,z2,z3,z4,z39,z5,z6])],[],[(0,[z1,z2,z3,z40,z4,z5,z6]),(0,[z41,z29,z2,z3,z4,z5,z6]),(0,[z42,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z43,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z45]),(0,[z12,z1,z2,z30,z3,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z38]),(0,[z1,z2,z3,z47,z4,z5,z6]),(0,[z48,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z12,z1,z2,z3,z49,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z50]),(0,[z51,z1,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z53,z3,z4,z5,z6]),(0,[z1,z2,z54,z3,z4,z6,z38]),(0,[z55,z1,z2,z3,z4,z5,z6])],[(1,[z56,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z5,z6,z57]),(0,[z1,z58,z2,z3,z4,z59,z5]),(0,[z1,z2,z22,z3,z5,z6,z60]),(1,[z61,z1,z3,z4,z62,z5]),(0,[z63,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6])],[(1,[z65,z1,z2,z3,z5,z6]),(0,[z1,z2,z66,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z67,z5,z6]),(0,[z1,z68,z2,z3,z4,z5,z6]),(0,[z29,z1,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z4,z5,z6,z70]),(0,[z1,z2,z3,z71,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z72]),(0,[z73,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z74,z5,z6]),(0,[z1,z2,z3,z4,z5,z75,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z25,z6]),(0,[z41,z14,z1,z2,z3,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z79,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z81,z5]),(0,[z82,z1,z2,z3,z4,z5,z60])],[(1,[z1,z2,z3,z83,z5,z6]),(0,[z1,z2,z3,z83,z4,z5,z6]),(0,[z84,z1,z2,z3,z4,z5,z6])],[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z15]),(0,[z1,z2,z30,z53,z3,z4,z5]),(0,[z1,z2,z3,z13,z5,z6,z60])],[(0,[z1,z2,z3,z4,z5,z6,z87]),(0,[z1,z2,z3,z4,z88,z5,z6]),(1,[z89,z1,z3,z4,z5,z6])],[(0,[z0,z1,z2,z4,z90,z5,z6]),(1,[z16,z2,z3,z4,z5,z6]),(0,[z91,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z60])]],
   [[(0,[z1,z2,z3,z4,z35,z90,z6]),(0,[z1,z2,z93,z3,z4,z5,z6]),(1,[z1,z2,z3,z94,z5,z6]),(0,[z1,z2,z3,z23,z95,z5,z6]),(1,[z96,z1,z22,z3,z5,z6]),(0,[z97,z1,z98,z3,z4,z5,z6]),(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z100]),(0,[z1,z2,z3,z4,z101,z5,z6]),(0,[z1,z102,z2,z3,z4,z5,z6])],[(0,[z1,z2,z30,z103,z3,z4,z5]),(0,[z31,z14,z1,z2,z3,z5,z6]),(0,[z104,z1,z2,z3,z4,z36,z6]),(0,[z105,z1,z2,z3,z4,z106,z6]),(0,[z107,z108,z1,z2,z3,z4,z5])],[(0,[z14,z1,z2,z3,z109,z5,z6]),(0,[z1,z2,z3,z4,z110,z5,z6]),(0,[z111,z80,z1,z2,z3,z4,z5]),(0,[z82,z1,z2,z3,z4,z5,z6])],[(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z113,z5,z6]),(0,[z114,z2,z115,z3,z4,z5,z6]),(0,[z97,z1,z3,z4,z5,z6,z116]),(0,[z117,z1,z2,z30,z3,z4,z5])],[(0,[z118,z1,z119,z3,z4,z5,z6]),(0,[z1,z119,z3,z4,z120,z5,z6]),(0,[z121,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z98,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z122,z6]),(0,[z31,z2,z103,z3,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z124,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z125]),(0,[z1,z2,z92,z22,z3,z5,z6]),(0,[z80,z1,z2,z53,z3,z4,z5]),(0,[z1,z2,z3,z126,z4,z5,z6])],[(0,[z12,z1,z2,z127,z3,z5,z6]),(0,[z128,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z129,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z62,z5]),(0,[z1,z2,z3,z4,z62,z5,z130]),(0,[z1,z2,z3,z131,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z6]),(0,[z1,z2,z132,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z133,z6]),(0,[z1,z2,z3,z4,z134,z5,z6]),(0,[z14,z1,z2,z22,z3,z5,z6]),(0,[z31,z2,z3,z4,z5,z6,z135]),(0,[z1,z2,z136,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z137,z5,z6]),(1,[z1,z2,z138,z3,z4,z5])]],
   [[(0,[z80,z1,z2,z3,z4,z139,z5]),(1,[z1,z2,z3,z4,z5,z140])],[(0,[z141,z2,z3,z4,z90,z5,z6]),(1,[z80,z12,z1,z2,z3,z5]),(1,[z12,z1,z2,z30,z3,z5]),(0,[z142,z1,z2,z3,z5,z6,z143]),(0,[z121,z1,z3,z4,z95,z5,z6]),(0,[z144,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z145])],[(0,[z146,z1,z2,z115,z3,z5,z6]),(1,[z12,z14,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z38]),(0,[z1,z2,z147,z3,z4,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z143]),(0,[z121,z96,z1,z3,z4,z5,z6]),(0,[z148,z1,z2,z3,z4,z5,z6]),(0,[z149,z1,z2,z3,z4,z5,z6]),(0,[z150,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z151,z5,z6]),(0,[z1,z2,z152,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z153,z6]),(0,[z1,z2,z154,z30,z3,z4,z5]),(0,[z155,z1,z2,z3,z23,z5,z6])],[(1,[z1,z2,z3,z4,z5,z156]),(0,[z12,z1,z2,z3,z139,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z158,z1,z2,z3,z49,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6]),(0,[z105,z1,z2,z3,z88,z5,z6]),(0,[z160,z1,z2,z3,z4,z5,z6])],[(0,[z161,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z106,z5,z162])],[(0,[z1,z2,z3,z4,z5,z163,z6]),(0,[z1,z2,z3,z4,z164,z5,z6]),(0,[z0,z2,z103,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z166]),(0,[z1,z2,z3,z167,z4,z5,z6]),(0,[z61,z1,z2,z3,z4,z62,z5]),(0,[z80,z1,z2,z4,z5,z6,z26]),(0,[z1,z2,z30,z4,z5,z25,z6])],[(0,[z1,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z115,z30,z3,z4,z5]),(0,[z12,z1,z2,z54,z3,z5,z6]),(0,[z80,z12,z1,z2,z3,z5,z6]),(0,[z31,z80,z1,z2,z3,z4,z5]),(0,[z41,z1,z2,z30,z3,z4,z5]),(0,[z169,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z12,z1,z2,z3,z5,z6,z135]),(0,[z1,z98,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z49,z5]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z3,z4,z5,z6,z171])],[(0,[z172,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z124,z5,z6]),(0,[z1,z2,z3,z5,z6,z57,z143])],[(0,[z1,z2,z173,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z57]),(0,[z174,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z4,z5,z6])],[(0,[z141,z0,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z176]),(0,[z107,z12,z1,z2,z3,z5,z6]),(0,[z177,z14,z1,z2,z3,z5,z6]),(0,[z178,z1,z2,z3,z4,z5,z6]),(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z180,z1,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z182,z2,z3,z4,z5,z6]),(0,[z14,z1,z1,z2,z3,z5,z6]),(0,[z14,z2,z3,z32,z4,z5,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z2,z184,z3,z4,z5,z6])],[(0,[z141,z12,z1,z2,z3,z5,z6]),(0,[z31,z1,z2,z30,z3,z4,z5]),(0,[z121,z1,z2,z3,z95,z5,z6]),(0,[z185,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z5,z6]),(0,[z1,z2,z3,z4,z187,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z188]),(0,[z1,z2,z3,z4,z189,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z38])],[(0,[z1,z2,z3,z190,z4,z5,z6]),(0,[z191,z14,z1,z2,z3,z5,z6]),(0,[z158,z1,z2,z53,z4,z5,z6]),(0,[z192,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z12,z1,z2,z92,z3,z5,z6]),(0,[z1,z193,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z95,z5]),(0,[z194,z1,z2,z3,z4,z5,z6])],[(0,[z1,z195,z3,z4,z90,z5,z6]),(1,[z142,z1,z2,z3,z5,z6]),(0,[z1,z2,z53,z3,z81,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z109,z5]),(0,[z197,z1,z2,z3,z4,z5,z6])],[(0,[z198,z1,z2,z3,z4,z5,z6]),(0,[z118,z14,z1,z2,z3,z5,z6]),(0,[z199,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z90,z5,z6]),(0,[z200,z1,z2,z3,z4,z5,z6]),(1,[z191,z1,z4,z139,z5,z6]),(0,[z201,z1,z2,z3,z4,z5,z6])],[(0,[z14,z61,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z202]),(1,[z1,z2,z53,z49,z5,z6]),(0,[z1,z2,z3,z203,z5,z6,z38]),(0,[z80,z204,z1,z2,z3,z4,z5]),(0,[z205,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z206,z5,z6]),(0,[z1,z2,z3,z207,z36,z5,z6]),(0,[z208,z1,z2,z3,z4,z5,z6]),(0,[z1,z209,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z210,z5,z6])],[(0,[z80,z199,z1,z2,z3,z4,z5]),(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z212,z4,z5,z6]),(0,[z1,z2,z3,z4,z34,z5,z6])],[(0,[z0,z1,z2,z30,z3,z4,z5]),(0,[z213,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z214,z4,z5,z6])],[(0,[z14,z1,z2,z215,z3,z5,z6]),(0,[z14,z1,z2,z3,z106,z5,z6]),(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6]),(1,[z105,z1,z2,z4,z6,z38]),(0,[z1,z2,z218,z3,z4,z5,z6])]],
   [[(0,[z219,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z220,z6]),(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z138,z3,z4,z5,z6])],[(0,[z1,z2,z221,z3,z4,z5,z6])],[(0,[z222,z1,z2,z3,z4,z5,z6]),(1,[z0,z2,z103,z4,z5,z6]),(0,[z12,z1,z2,z3,z120,z5,z6]),(0,[z14,z14,z1,z2,z3,z5,z6]),(0,[z105,z104,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z69,z6,z223]),(0,[z1,z224,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z225,z5,z6]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z25]),(0,[z226,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z23,z4,z81,z6])],[(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z228,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z22,z3,z4,z5]),(0,[z229,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z230])],[(0,[z1,z2,z3,z4,z5,z6,z231]),(0,[z1,z2,z3,z4,z5,z6,z232]),(0,[z1,z2,z119,z3,z4,z5,z6]),(0,[z97,z1,z119,z3,z4,z5,z6]),(0,[z1,z2,z233,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z23,z5,z6]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z4,z234,z5,z6]),(0,[z191,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z30,z3,z4,z106,z5])],[(0,[z141,z2,z3,z4,z36,z5,z6]),(0,[z155,z12,z1,z2,z3,z5,z6]),(0,[z12,z82,z1,z2,z3,z5,z6]),(0,[z1,z2,z22,z3,z5,z6,z235]),(0,[z80,z1,z2,z3,z4,z13,z5])],[(0,[z14,z1,z2,z3,z13,z5,z6]),(0,[z1,z2,z3,z4,z236,z5,z6])]],
   [[(0,[z118,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z237,z6]),(0,[z1,z238,z2,z3,z4,z5,z6]),(0,[z73,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z130])],[(0,[z1,z2,z3,z239,z4,z5,z6]),(0,[z14,z1,z2,z3,z81,z5,z6]),(1,[z1,z2,z3,z4,z5,z240]),(0,[z1,z2,z3,z4,z241,z5,z6]),(1,[z1,z2,z30,z3,z4,z5]),(0,[z242,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6])],[(0,[z243,z14,z1,z2,z3,z5,z6]),(1,[z14,z2,z3,z32,z5,z6]),(0,[z80,z96,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z3,z126,z4,z5])],[(0,[z1,z244,z2,z3,z4,z5,z6]),(0,[z191,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z106,z5,z6])],[(0,[z12,z1,z98,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z60]),(0,[z245,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z246,z5,z6]),(0,[z1,z2,z3,z247,z4,z5,z6]),(1,[z1,z2,z3,z212,z5,z6]),(0,[z97,z1,z2,z3,z4,z5,z140]),(0,[z248,z1,z2,z3,z4,z5,z6]),(0,[z105,z1,z2,z4,z5,z6,z38]),(0,[z80,z1,z2,z3,z4,z106,z5])],[(0,[z1,z2,z3,z4,z5,z249,z6]),(0,[z1,z2,z3,z4,z5,z6,z250]),(0,[z251,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z23,z4,z6,z235])],[(0,[z104,z2,z3,z4,z36,z5,z6]),(0,[z252,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z253,z2,z3,z4,z5,z6]),(0,[z254,z1,z2,z3,z4,z5,z6]),(1,[z1,z98,z3,z4,z120,z6]),(0,[z18,z61,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z255,z6]),(0,[z80,z1,z2,z43,z3,z4,z5]),(0,[z82,z1,z2,z30,z3,z4,z5])],[(0,[z256,z1,z2,z3,z4,z5,z6]),(0,[z257,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z103,z3,z5,z6]),(0,[z1,z2,z3,z4,z258,z5,z6]),(0,[z1,z98,z2,z3,z4,z6,z116]),(0,[z1,z2,z3,z4,z259,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z260]),(0,[z117,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z23,z4,z5,z6])],[(0,[z261,z1,z2,z3,z4,z5,z6])],[(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z263,z4,z5,z6]),(0,[z1,z264,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z265])],[(0,[z1,z2,z266,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z267,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z268]),(0,[z1,z2,z3,z94,z4,z5,z6]),(0,[z1,z2,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z269]),(0,[z1,z2,z3,z4,z5,z72,z38]),(0,[z1,z2,z3,z4,z81,z5,z6])],[(0,[z270,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z26]),(0,[z1,z271,z2,z3,z4,z5,z6]),(1,[z80,z1,z2,z4,z5,z26]),(0,[z1,z2,z30,z3,z4,z81,z5])],[(0,[z18,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z95,z5,z6,z235]),(0,[z272,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z31,z1,z2,z3,z4,z36,z6]),(0,[z1,z2,z3,z4,z5,z6,z273]),(0,[z1,z2,z3,z4,z274,z5,z6]),(0,[z1,z2,z3,z275,z5,z6,z38])],[(0,[z12,z41,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z119,z3,z5,z6]),(0,[z1,z2,z3,z4,z276,z5,z6]),(0,[z277,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z259,z5]),(0,[z1,z2,z152,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z278])],[(0,[z191,z1,z2,z119,z4,z5,z6]),(0,[z279,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z280,z5,z6])],[(0,[z1,z2,z3,z281,z4,z5,z6]),(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z116]),(0,[z1,z284,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z135]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z286,z5,z6]),(0,[z1,z2,z3,z4,z5,z287,z6]),(0,[z1,z2,z3,z4,z5,z6,z288])],[(0,[z141,z31,z2,z3,z4,z5,z6]),(0,[z105,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z289,z135]),(0,[z1,z2,z3,z207,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z69,z6]),(0,[z142,z1,z2,z3,z4,z5,z6]),(0,[z96,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z290,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z164,z90,z5]),(0,[z2,z3,z32,z4,z36,z5,z6]),(0,[z1,z2,z30,z3,z32,z4,z5]),(0,[z80,z1,z58,z2,z3,z4,z5]),(0,[z1,z2,z22,z53,z3,z5,z6]),(0,[z18,z1,z3,z4,z5,z6,z15])],[(0,[z1,z2,z291,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z292]),(0,[z1,z2,z3,z4,z5,z6,z293])],[(0,[z14,z1,z2,z115,z3,z5,z6]),(0,[z1,z2,z294,z3,z4,z5,z6]),(0,[z1,z2,z295,z3,z4,z5,z6]),(0,[z1,z119,z3,z4,z95,z5,z6]),(0,[z155,z1,z2,z3,z5,z6,z235])]],
   [[(0,[z12,z12,z1,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z296]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z3,z4,z5,z230]),(0,[z80,z108,z1,z2,z3,z4,z5]),(1,[z1,z2,z30,z4,z5,z25]),(0,[z1,z298,z2,z3,z4,z5,z6])],[(0,[z299,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z164,z5]),(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z97,z1,z2,z3,z4,z6,z116]),(0,[z1,z2,z30,z3,z4,z62,z5]),(0,[z89,z1,z2,z3,z4,z5,z6])],[(0,[z56,z1,z2,z3,z4,z90,z5]),(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z12,z121,z1,z2,z3,z5,z6]),(0,[z80,z117,z1,z2,z3,z4,z5]),(0,[z1,z2,z301,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z302,z5,z6]),(0,[z1,z2,z195,z3,z4,z5,z6]),(0,[z303,z1,z2,z3,z5,z6,z135]),(0,[z304,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z139,z5]),(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z306,z4,z5,z6])],[(1,[z146,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z307,z3,z5,z6])],[(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z32,z4,z5]),(0,[z1,z2,z3,z212,z5,z69,z6])],[(0,[z1,z2,z3,z4,z309,z5,z6]),(0,[z1,z58,z2,z3,z4,z5,z6]),(0,[z121,z1,z2,z22,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z310]),(0,[z1,z311,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z312])],[(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z4,z49,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z289]),(1,[z1,z2,z3,z4,z5,z125]),(0,[z1,z2,z3,z4,z5,z314,z6]),(0,[z1,z2,z3,z4,z5,z6,z315])],[(0,[z199,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z316,z5,z6]),(0,[z31,z12,z2,z3,z4,z5,z6]),(0,[z104,z1,z2,z54,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z317]),(0,[z1,z2,z3,z4,z318,z5,z6]),(0,[z1,z319,z2,z3,z4,z5,z6]),(0,[z320,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z321])],[(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z12,z0,z1,z2,z3,z5,z6]),(0,[z323,z1,z2,z3,z4,z5,z6]),(0,[z1,z58,z119,z3,z4,z5,z6]),(0,[z105,z80,z1,z2,z3,z4,z5])],[(0,[z1,z2,z324,z3,z4,z5,z6]),(0,[z1,z58,z2,z3,z94,z5,z6]),(0,[z18,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z30,z3,z4,z49,z5]),(0,[z1,z2,z3,z4,z325,z5,z6])],[(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z327,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6])],[(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z96,z1,z2,z3,z95,z5,z6]),(0,[z1,z2,z3,z95,z5,z6,z60]),(0,[z330,z80,z1,z2,z3,z4,z5]),(0,[z217,z1,z2,z30,z3,z4,z5]),(0,[z1,z331,z2,z3,z4,z5,z6])],[(0,[z80,z104,z1,z2,z3,z4,z5]),(0,[z97,z1,z2,z3,z4,z5,z240]),(0,[z97,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z332]),(0,[z80,z1,z2,z3,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z333])],[(0,[z12,z114,z1,z2,z3,z5,z6]),(0,[z334,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z335]),(1,[z80,z1,z2,z30,z4,z5]),(0,[z1,z2,z336,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z337,z5,z6]),(0,[z1,z2,z3,z338,z4,z5,z6]),(0,[z105,z1,z2,z30,z3,z4,z5]),(0,[z222,z1,z2,z30,z3,z4,z5])],[(1,[z141,z2,z4,z90,z5,z6]),(0,[z12,z2,z3,z4,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z339]),(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z106,z5,z6,z38]),(0,[z1,z2,z3,z4,z109,z5,z6])],[(0,[z108,z1,z2,z3,z4,z5,z143]),(0,[z1,z2,z3,z341,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z342,z6])],[(0,[z199,z1,z2,z3,z343,z5,z6]),(1,[z1,z2,z3,z344,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z23,z81,z5,z6])],[(0,[z346,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z62,z5,z6]),(0,[z158,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z347]),(0,[z1,z2,z3,z4,z5,z6,z296]),(0,[z158,z117,z1,z2,z4,z5,z6]),(0,[z348,z80,z1,z2,z3,z4,z5]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z109,z5])],[(0,[z128,z1,z2,z3,z4,z5,z6]),(0,[z350,z1,z2,z3,z4,z5,z6]),(0,[z351,z1,z2,z3,z4,z5,z6]),(0,[z105,z1,z2,z3,z352,z5,z6])],[(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z118,z191,z1,z3,z4,z5,z6]),(0,[z56,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z354]),(0,[z155,z1,z2,z53,z3,z5,z6]),(0,[z105,z1,z2,z3,z4,z6,z38])],[(0,[z80,z1,z2,z3,z4,z5,z60]),(0,[z242,z1,z2,z30,z3,z4,z5]),(0,[z108,z1,z2,z30,z3,z4,z5])]],
   [[(0,[z114,z1,z115,z3,z4,z5,z6]),(0,[z199,z2,z115,z3,z4,z5,z6]),(1,[z14,z1,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z120,z5,z6]),(0,[z1,z2,z30,z3,z4,z120,z5])],[(0,[z355,z12,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z235]),(0,[z356,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z26])],[(1,[z1,z2,z3,z4,z357,z5]),(0,[z1,z358,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z359])],[(0,[z80,z1,z2,z115,z3,z4,z5]),(0,[z360,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z23,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z361]),(0,[z1,z2,z30,z3,z4,z362,z5])],[(0,[z1,z2,z3,z363,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z143]),(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z36,z5]),(0,[z1,z2,z3,z4,z5,z6,z364]),(0,[z1,z2,z22,z3,z4,z5,z6]),(0,[z1,z2,z3,z365,z4,z5,z6])],[(0,[z12,z1,z2,z3,z95,z5,z6]),(0,[z1,z2,z3,z4,z165,z5,z6]),(0,[z1,z2,z3,z4,z366,z5,z6]),(0,[z1,z3,z4,z62,z5,z6,z15]),(0,[z1,z2,z3,z367,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z25])],[(0,[z368,z1,z2,z103,z3,z5,z6]),(0,[z1,z2,z3,z369,z4,z5,z6]),(0,[z1,z2,z3,z4,z370,z5,z6]),(0,[z1,z2,z30,z22,z3,z4,z5]),(0,[z117,z351,z1,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z6])],[(0,[z371,z12,z1,z2,z3,z5,z6]),(0,[z82,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z372,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z1,z2,z3,z4,z5,z6,z374]),(0,[z12,z1,z2,z3,z5,z375,z6]),(0,[z1,z2,z3,z4,z5,z6,z376]),(0,[z80,z1,z2,z3,z4,z120,z5]),(0,[z158,z1,z2,z3,z4,z5,z6])],[(1,[z1,z195,z3,z4,z5,z6]),(0,[z121,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z377,z4,z5,z6]),(0,[z1,z2,z53,z3,z49,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z26]),(0,[z1,z2,z30,z3,z4,z13,z5])],[(1,[z1,z2,z3,z343,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z223]),(0,[z1,z2,z3,z4,z5,z6,z378]),(0,[z18,z1,z2,z3,z4,z5,z15]),(0,[z61,z1,z3,z4,z62,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6])],[(0,[z0,z1,z2,z3,z4,z5,z133]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z104,z1,z2,z3,z4,z6,z135])],[(0,[z1,z2,z3,z4,z5,z381,z6]),(0,[z141,z1,z2,z3,z4,z5,z6])],[(0,[z382,z1,z2,z3,z4,z5,z6]),(0,[z1,z98,z2,z3,z4,z120,z6]),(0,[z1,z383,z2,z3,z4,z5,z6]),(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z81,z6]),(0,[z385,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z386,z3,z4,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z116]),(0,[z61,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z230]),(1,[z80,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z388,z6])]],
   [[(0,[z0,z1,z2,z103,z4,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6]),(0,[z297,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z92,z3,z13,z5,z6])],[(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z391,z6]),(0,[z1,z2,z3,z4,z5,z69,z130])],[(0,[z392,z1,z2,z3,z4,z5,z6]),(0,[z12,z117,z1,z2,z3,z5,z6]),(1,[z104,z2,z3,z4,z36,z6]),(0,[z96,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z53,z4,z49,z5,z6]),(0,[z1,z2,z3,z49,z5,z6,z235])],[(0,[z117,z1,z2,z3,z23,z5,z6]),(0,[z204,z1,z2,z3,z4,z5,z6])],[(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z26]),(0,[z1,z2,z394,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z395,z6]),(0,[z1,z2,z3,z4,z344,z5,z6]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z397,z5,z6]),(0,[z117,z1,z398,z3,z4,z5,z6]),(0,[z1,z2,z291,z30,z3,z4,z5])],[(0,[z1,z2,z30,z3,z4,z165,z5]),(0,[z1,z2,z3,z4,z399,z5,z6])],[(0,[z118,z12,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z4,z5,z133]),(0,[z191,z1,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z400,z5,z6]),(0,[z1,z22,z3,z4,z95,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z15])],[(0,[z12,z1,z2,z3,z36,z5,z6]),(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z401,z5,z6]),(0,[z14,z1,z2,z119,z3,z5,z6]),(0,[z1,z2,z3,z4,z402,z5,z6]),(0,[z1,z2,z403,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z404]),(0,[z1,z2,z3,z405,z4,z5,z6])]],
   [[(1,[z114,z115,z3,z4,z5,z6]),(0,[z406,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z53,z3,z5,z6]),(0,[z14,z1,z2,z30,z3,z5,z6]),(0,[z1,z2,z3,z407,z4,z5,z6]),(0,[z1,z2,z3,z4,z408,z5,z6]),(0,[z107,z1,z2,z3,z4,z109,z6])],[(0,[z118,z114,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z49,z5,z6]),(0,[z158,z1,z2,z3,z95,z5,z6]),(1,[z1,z2,z3,z352,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z409])],[(1,[z14,z1,z2,z30,z3,z5]),(1,[z1,z2,z3,z5,z6,z289]),(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z411,z1,z2,z3,z4,z5,z6])],[(0,[z141,z1,z2,z4,z90,z5,z6]),(0,[z29,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z412,z3,z4,z5,z6]),(1,[z1,z2,z54,z4,z106,z6]),(0,[z1,z2,z3,z4,z5,z6,z413]),(0,[z1,z414,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z415]),(0,[z14,z1,z2,z3,z5,z25,z6]),(0,[z1,z58,z2,z30,z3,z4,z5]),(0,[z1,z2,z416,z3,z4,z49,z5]),(0,[z1,z2,z398,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z37]),(0,[z80,z155,z1,z2,z3,z4,z5])],[(0,[z80,z1,z2,z3,z4,z165,z5]),(0,[z121,z1,z2,z30,z3,z4,z5]),(0,[z97,z1,z2,z3,z4,z120,z6]),(0,[z150,z80,z1,z2,z3,z4,z5]),(0,[z155,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z30,z3,z4,z5,z135]),(1,[z1,z2,z3,z207,z5,z6]),(0,[z417,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z74,z5]),(0,[z1,z2,z3,z4,z13,z5,z6])],[(0,[z12,z2,z3,z4,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z418])]],
   [[(0,[z12,z1,z2,z3,z5,z6,z15]),(0,[z1,z2,z419,z3,z4,z5,z6]),(0,[z420,z1,z2,z3,z4,z5,z6]),(0,[z105,z1,z2,z54,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z421])],[(0,[z1,z2,z307,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z109,z130])],[(0,[z191,z114,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z424,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z425,z6]),(0,[z80,z61,z1,z2,z3,z4,z5]),(0,[z1,z426,z2,z3,z4,z5,z6]),(0,[z1,z427,z2,z3,z4,z5,z6]),(0,[z89,z1,z3,z4,z5,z6,z38])],[(0,[z1,z2,z3,z4,z428,z5,z6]),(0,[z1,z2,z3,z4,z343,z5,z6]),(1,[z2,z3,z4,z5,z6,z404])],[(0,[z429,z1,z2,z3,z4,z5,z6]),(0,[z1,z430,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z431,z6]),(0,[z1,z2,z432,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z235])],[(0,[z97,z14,z1,z2,z3,z5,z6]),(0,[z29,z2,z3,z4,z5,z69,z6]),(0,[z1,z2,z433,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z49,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z434]),(0,[z435,z1,z2,z3,z4,z5,z6]),(0,[z436,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z35,z5,z6]),(0,[z437,z1,z2,z3,z4,z5,z6]),(0,[z96,z1,z2,z22,z3,z5,z6]),(0,[z1,z2,z3,z438,z4,z5,z6]),(0,[z158,z117,z1,z2,z3,z5,z6]),(0,[z1,z2,z138,z3,z4,z5,z38])],[(0,[z1,z2,z439,z3,z4,z5,z6]),(0,[z222,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z440,z5,z6]),(0,[z1,z2,z3,z4,z441,z5,z6])]],
   [[(0,[z14,z0,z1,z2,z3,z5,z6]),(1,[z12,z2,z3,z36,z5,z6]),(0,[z442,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z54,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z443]),(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z1,z444,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z32,z4,z5,z6]),(0,[z80,z14,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z36,z5,z6,z135]),(0,[z1,z2,z3,z4,z445,z5,z6]),(0,[z1,z98,z2,z30,z3,z4,z5]),(0,[z1,z2,z54,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z446,z5,z6]),(1,[z1,z2,z3,z23,z81,z6])],[(0,[z1,z2,z3,z447,z4,z5,z6]),(0,[z1,z448,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z449,z5,z6]),(0,[z1,z2,z3,z4,z450,z5,z6])],[(0,[z2,z103,z3,z4,z36,z5,z6]),(0,[z451,z1,z2,z3,z4,z5,z6]),(0,[z191,z1,z2,z4,z139,z5,z6]),(0,[z96,z1,z119,z3,z4,z5,z6]),(0,[z452,z1,z2,z3,z4,z5,z6]),(0,[z453,z1,z2,z3,z4,z5,z6])],[(0,[z392,z14,z1,z2,z3,z5,z6]),(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z191,z1,z3,z4,z120,z5,z6]),(0,[z1,z2,z3,z4,z455,z5,z6]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z235]),(0,[z1,z2,z457,z3,z4,z5,z6])],[(0,[z14,z114,z1,z2,z3,z5,z6]),(0,[z1,z2,z30,z3,z4,z90,z5]),(0,[z14,z1,z2,z3,z139,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z156]),(0,[z1,z2,z103,z3,z134,z5,z6]),(0,[z1,z2,z3,z4,z458,z5,z6]),(0,[z108,z14,z1,z2,z3,z5,z6]),(1,[z31,z2,z3,z4,z6,z135]),(0,[z1,z2,z3,z4,z5,z6,z459])],[(0,[z80,z18,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z460,z3,z4,z5,z6]),(0,[z14,z1,z2,z54,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z461]),(0,[z80,z29,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z357,z139,z5]),(0,[z462,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z463]),(0,[z1,z2,z464,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z135]),(0,[z191,z97,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z465,z5,z6]),(0,[z1,z2,z3,z352,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z466]),(0,[z1,z2,z30,z3,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z467,z6]),(0,[z1,z2,z3,z4,z468,z5,z6]),(0,[z14,z1,z2,z3,z62,z5,z6]),(0,[z1,z2,z3,z4,z469,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z471]),(1,[z155,z1,z2,z3,z6,z235])],[(0,[z472,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z473,z4,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z92,z3,z5,z6]),(1,[z82,z1,z2,z3,z5,z60])],[(0,[z1,z2,z475,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z476]),(1,[z1,z2,z3,z5,z6,z223]),(0,[z1,z3,z4,z120,z5,z6,z116]),(0,[z1,z477,z2,z3,z4,z5,z6])],[(0,[z80,z1,z2,z3,z4,z90,z5]),(0,[z1,z478,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z479]),(0,[z222,z80,z1,z2,z3,z4,z5])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z480,z6]),(0,[z12,z1,z2,z22,z3,z5,z6]),(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z257,z14,z1,z2,z3,z5,z6]),(0,[z482,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z483,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z235]),(0,[z484,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z485,z4,z5,z6]),(1,[z1,z2,z92,z3,z13,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z487,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z488]),(0,[z1,z2,z3,z4,z489,z5,z6]),(0,[z41,z2,z3,z4,z5,z6,z143]),(0,[z107,z1,z2,z30,z3,z4,z5]),(0,[z1,z490,z2,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z5,z6,z38]),(0,[z14,z1,z2,z92,z3,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z491])],[(0,[z141,z1,z2,z30,z3,z4,z5]),(1,[z1,z398,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z60])],[(0,[z492,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z103,z3,z4,z5,z6]),(0,[z1,z493,z2,z3,z4,z5,z6]),(0,[z1,z58,z2,z3,z4,z5,z125]),(0,[z1,z2,z3,z4,z494,z5,z6]),(0,[z1,z2,z3,z81,z5,z6,z235])],[(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z61,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z496,z4,z5,z6])],[(0,[z497,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z90,z5,z6]),(0,[z12,z96,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z135]),(0,[z1,z2,z498,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z499,z6])],[(0,[z429,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z500]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z2,z3,z4,z502,z5,z6]),(0,[z1,z503,z2,z3,z4,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6])],[(0,[z114,z1,z2,z3,z4,z5,z6]),(0,[z505,z1,z2,z3,z4,z5,z6]),(1,[z282,z1,z2,z3,z4,z6]),(0,[z111,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z296]),(0,[z1,z2,z3,z4,z506,z5,z6]),(0,[z1,z2,z30,z3,z4,z36,z5]),(0,[z1,z2,z3,z4,z507,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z421]),(0,[z1,z2,z3,z4,z109,z6,z130]),(0,[z107,z108,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z508,z5,z6]),(0,[z31,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z509]),(0,[z1,z2,z3,z4,z5,z6,z510])],[(1,[z31,z12,z2,z3,z5,z6]),(0,[z96,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z36,z5,z6,z509]),(0,[z511,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z512])],[(1,[z1,z493,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z4,z6,z135]),(0,[z1,z2,z3,z4,z513,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z162])],[(0,[z114,z1,z119,z3,z4,z5,z6]),(0,[z12,z1,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z23,z49,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z514]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z516,z1,z2,z3,z4,z49,z5]),(1,[z1,z2,z3,z203,z5,z6]),(0,[z80,z1,z2,z30,z4,z5,z6])],[(0,[z1,z2,z3,z517,z4,z5,z6]),(0,[z199,z12,z1,z2,z3,z5,z6]),(0,[z518,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z519,z4,z5,z6]),(0,[z12,z14,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z520]),(0,[z1,z2,z521,z3,z4,z5,z6]),(0,[z16,z2,z3,z4,z5,z6,z235])],[(0,[z522,z1,z2,z3,z4,z5,z6]),(0,[z1,z58,z2,z3,z344,z5,z6]),(0,[z523,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z524,z5,z6]),(1,[z516,z1,z2,z3,z4,z5]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z525,z3,z4,z5,z6]),(0,[z526,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z527]),(0,[z528,z1,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z3,z5,z6,z235]),(0,[z1,z2,z3,z4,z5,z6,z529]),(0,[z1,z2,z3,z4,z530,z5,z6]),(0,[z82,z1,z2,z3,z5,z6,z60])]],
   [[(0,[z1,z531,z2,z3,z4,z5,z6]),(1,[z532,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z533,z6]),(0,[z1,z2,z3,z4,z5,z6,z534]),(0,[z1,z535,z2,z3,z4,z5,z6])],[(0,[z536,z1,z2,z3,z4,z5,z6]),(0,[z537,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z116]),(0,[z538,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z54,z4,z106,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z539]),(0,[z51,z1,z2,z3,z4,z139,z5]),(0,[z158,z1,z2,z22,z3,z5,z6])],[(0,[z1,z2,z3,z519,z90,z5,z6]),(0,[z12,z1,z2,z3,z5,z6,z130]),(1,[z1,z2,z3,z449,z5,z6]),(1,[z18,z1,z3,z4,z5,z15]),(0,[z80,z1,z2,z3,z4,z5,z15]),(0,[z1,z2,z3,z4,z5,z540,z6]),(0,[z1,z2,z54,z3,z4,z106,z6]),(0,[z1,z541,z2,z3,z4,z5,z6]),(0,[z155,z1,z2,z30,z3,z4,z5])],[(0,[z542,z2,z3,z4,z5,z6,z38]),(0,[z1,z2,z3,z4,z5,z6,z543]),(0,[z1,z544,z2,z3,z4,z5,z6])],[(0,[z14,z1,z98,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z60]),(0,[z1,z2,z3,z4,z5,z6,z545])],[(0,[z12,z1,z2,z3,z106,z5,z6]),(0,[z2,z3,z32,z4,z165,z5,z6]),(0,[z14,z1,z2,z53,z3,z5,z6]),(0,[z546,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z547,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z548]),(0,[z420,z1,z2,z30,z3,z4,z5])],[(0,[z1,z2,z3,z4,z120,z5,z6]),(0,[z1,z549,z2,z3,z4,z5,z6])]],
   [[(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z532,z1,z2,z3,z4,z5,z6]),(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z58,z2,z3,z5,z6]),(1,[z97,z1,z3,z4,z6,z116])],[(0,[z2,z103,z3,z4,z90,z5,z6]),(0,[z1,z2,z3,z551,z4,z5,z6]),(0,[z552,z1,z2,z3,z4,z5,z6]),(0,[z1,z553,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z554])],[(0,[z118,z199,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z103,z3,z5,z6]),(0,[z1,z2,z3,z4,z555,z5,z6]),(0,[z1,z2,z432,z30,z3,z4,z5])],[(0,[z12,z108,z1,z2,z3,z5,z6]),(0,[z1,z556,z2,z3,z4,z5,z6]),(0,[z1,z2,z557,z3,z4,z5,z6]),(0,[z61,z1,z2,z3,z4,z5,z15]),(1,[z542,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z37]),(0,[z451,z80,z1,z2,z3,z4,z5])],[(0,[z199,z114,z1,z3,z4,z5,z6]),(1,[z12,z1,z2,z3,z5,z6]),(0,[z558,z1,z2,z3,z4,z5,z6])],[(1,[z80,z14,z1,z2,z3,z5]),(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z560,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z92,z3,z4,z5])],[(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z532,z1,z2,z3,z90,z5,z6]),(0,[z191,z12,z1,z2,z3,z5,z6]),(0,[z561,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z59,z5]),(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z1,z444,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z563,z6]),(0,[z564,z1,z2,z3,z4,z5,z6])],[(1,[z107,z108,z1,z2,z3,z4])]],
   [[(0,[z12,z1,z2,z3,z32,z5,z6]),(0,[z12,z1,z2,z3,z81,z5,z6]),(0,[z104,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z565,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z69]),(0,[z80,z97,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z566,z6]),(0,[z158,z155,z1,z2,z3,z5,z6]),(0,[z1,z2,z567,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z568]),(0,[z1,z2,z3,z4,z5,z6,z60]),(0,[z1,z2,z3,z4,z569,z5,z6])],[(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z571]),(0,[z1,z2,z3,z4,z572,z5,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z23,z4,z5]),(0,[z108,z1,z2,z3,z4,z6,z130])],[(0,[z1,z2,z3,z4,z574,z5,z6]),(0,[z1,z2,z3,z575,z4,z5,z6]),(0,[z1,z2,z576,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z577,z5,z6])],[(0,[z112,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z127,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z5,z6,z116]),(0,[z578,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z275,z5,z6]),(0,[z155,z1,z2,z3,z4,z6,z235]),(0,[z1,z2,z579,z3,z4,z5,z6])],[(0,[z1,z2,z3,z580,z4,z5,z6]),(0,[z1,z2,z581,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z582,z5,z6])],[(0,[z177,z1,z2,z3,z4,z5,z6]),(0,[z118,z199,z1,z3,z4,z5,z6]),(0,[z1,z2,z583,z3,z4,z5,z6]),(0,[z117,z1,z2,z53,z3,z5,z6]),(0,[z584,z1,z2,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z5,z69,z6]),(0,[z1,z2,z3,z4,z5,z6,z260]),(0,[z1,z2,z585,z3,z4,z5,z6]),(0,[z1,z2,z3,z586,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z245,z1,z2,z3,z4,z106,z5])],[(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z12,z104,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z589])],[(0,[z1,z2,z3,z4,z590,z5,z6]),(0,[z591,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z267,z5,z6]),(1,[z303,z1,z2,z3,z5,z6]),(0,[z191,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z4,z592,z5]),(0,[z80,z1,z2,z3,z23,z4,z5])],[(0,[z80,z14,z1,z2,z3,z5,z6]),(0,[z96,z1,z22,z3,z4,z5,z6]),(1,[z158,z117,z1,z2,z5,z6]),(0,[z80,z82,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z26]),(0,[z1,z2,z3,z4,z5,z593,z6])],[(0,[z368,z1,z2,z3,z4,z5,z6]),(0,[z594,z1,z2,z3,z4,z5,z6]),(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z596,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z449,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z38])],[(0,[z118,z1,z2,z3,z4,z5,z6]),(0,[z282,z1,z2,z3,z4,z90,z6]),(0,[z12,z1,z2,z30,z3,z4,z5]),(0,[z158,z14,z1,z2,z3,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z598,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z599,z6])],[(0,[z1,z2,z3,z4,z5,z6,z600]),(0,[z0,z1,z2,z3,z4,z5,z156]),(0,[z601,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z602,z6])],[(0,[z107,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z603,z4,z5,z6]),(0,[z191,z1,z3,z4,z95,z5,z6]),(0,[z1,z2,z604,z3,z4,z5,z6]),(1,[z121,z1,z3,z95,z5,z6]),(0,[z605,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z606,z1,z2,z3,z4,z5,z6]),(0,[z380,z14,z1,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z607,z6]),(0,[z191,z96,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z116]),(0,[z608,z1,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z3,z4,z408,z5]),(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z1,z609,z2,z3,z4,z5,z6])],[(0,[z118,z1,z115,z3,z4,z5,z6]),(0,[z141,z14,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z610,z5,z6]),(0,[z611,z1,z2,z3,z4,z5,z6]),(1,[z245,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z612]),(0,[z1,z2,z3,z4,z109,z5,z130])],[(0,[z12,z1,z2,z3,z239,z5,z6]),(0,[z31,z104,z2,z3,z4,z5,z6]),(0,[z303,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z509]),(1,[z41,z2,z3,z4,z5,z143]),(0,[z1,z2,z30,z3,z4,z5,z143]),(0,[z1,z2,z416,z3,z4,z5,z6]),(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z615,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z616,z6])],[(0,[z1,z2,z3,z4,z617,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z618]),(0,[z158,z1,z2,z3,z81,z5,z6])],[(0,[z114,z1,z2,z30,z3,z4,z5]),(0,[z65,z1,z2,z115,z3,z5,z6]),(0,[z619,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z519,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z620]),(0,[z1,z2,z621,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z140]),(0,[z18,z1,z2,z3,z4,z62,z5]),(0,[z1,z3,z4,z5,z6,z434,z38])],[(0,[z12,z1,z2,z115,z3,z5,z6]),(0,[z591,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z103,z3,z4,z5]),(0,[z1,z58,z2,z119,z4,z5,z6]),(0,[z1,z2,z30,z119,z3,z4,z5]),(0,[z1,z2,z53,z3,z95,z5,z6]),(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z130])],[(0,[z1,z2,z3,z623,z4,z5,z6]),(1,[z351,z1,z3,z4,z5,z6]),(0,[z1,z2,z30,z30,z3,z4,z5]),(0,[z624,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z625,z3,z4,z5,z6]),(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z147,z3,z5,z6]),(0,[z561,z14,z1,z2,z3,z5,z6]),(0,[z80,z1,z609,z2,z3,z4,z5]),(0,[z1,z2,z627,z3,z4,z5,z6])],[(1,[z1,z2,z3,z338,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z628]),(0,[z629,z1,z2,z3,z4,z5,z6]),(0,[z80,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z471,z6])],[(0,[z80,z1,z2,z3,z4,z5,z143]),(0,[z515,z1,z2,z30,z3,z4,z5]),(0,[z82,z1,z2,z3,z4,z13,z5]),(0,[z1,z2,z630,z3,z4,z5,z6])],[(0,[z14,z1,z2,z3,z90,z5,z6]),(0,[z158,z80,z1,z2,z3,z4,z5]),(0,[z80,z1,z541,z2,z3,z4,z5]),(0,[z518,z1,z2,z30,z3,z4,z5])],[(0,[z12,z1,z2,z3,z109,z5,z6]),(0,[z1,z2,z3,z4,z5,z607,z6]),(0,[z1,z58,z2,z4,z139,z5,z6]),(0,[z1,z2,z3,z631,z4,z5,z6])],[(0,[z14,z1,z2,z3,z632,z5,z6]),(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z167,z5,z6]),(0,[z107,z80,z1,z2,z3,z4,z5])],[(0,[z31,z1,z2,z3,z4,z5,z423]),(0,[z80,z41,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z119,z3,z4,z5]),(0,[z1,z2,z3,z4,z633,z5,z6]),(0,[z80,z1,z2,z3,z4,z5,z130]),(0,[z1,z2,z92,z3,z4,z13,z5])],[(0,[z141,z80,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z634,z6]),(0,[z14,z1,z2,z3,z5,z6,z635]),(0,[z636,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z69,z6,z143]),(0,[z80,z1,z2,z30,z3,z4,z5])]],
   [[(0,[z1,z493,z3,z4,z90,z5,z6]),(0,[z29,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z637,z6]),(1,[z51,z1,z2,z3,z4,z5]),(0,[z638,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z639]),(0,[z640,z1,z2,z3,z4,z5,z6])],[(0,[z97,z12,z1,z2,z3,z5,z6]),(0,[z641,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z62,z5]),(0,[z158,z1,z2,z30,z3,z4,z5]),(0,[z1,z642,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z643,z6])],[(0,[z155,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z644,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z130])],[(1,[z118,z199,z3,z4,z5,z6]),(0,[z222,z12,z1,z2,z3,z5,z6]),(0,[z105,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z130,z143]),(0,[z191,z1,z58,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z645,z5]),(0,[z2,z3,z4,z5,z6,z404,z235])],[(0,[z1,z2,z3,z4,z646,z5,z6]),(0,[z1,z2,z92,z3,z95,z5,z6]),(0,[z1,z647,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z362,z5,z6])],[(0,[z80,z12,z1,z2,z3,z4,z5]),(0,[z14,z1,z2,z3,z5,z6,z143]),(0,[z1,z2,z3,z4,z648,z5,z6]),(0,[z117,z1,z2,z3,z4,z5,z6])],[(0,[z14,z1,z2,z3,z5,z6,z649]),(0,[z14,z1,z2,z3,z95,z5,z6]),(0,[z1,z2,z3,z203,z4,z5,z6]),(0,[z1,z2,z3,z4,z645,z5,z6])],[(0,[z1,z2,z3,z4,z650,z5,z6]),(0,[z651,z1,z2,z3,z4,z5,z6]),(0,[z652,z1,z2,z3,z4,z5,z6]),(0,[z80,z121,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z240,z6]),(0,[z653,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z654,z5,z6])]],
   [[(0,[z12,z1,z2,z3,z165,z5,z6]),(0,[z1,z2,z655,z3,z4,z5,z6]),(0,[z656,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z657]),(0,[z1,z2,z3,z4,z658,z5,z6])],[(0,[z14,z1,z2,z3,z5,z6,z130]),(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z659,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z660,z5,z6]),(0,[z1,z2,z3,z4,z62,z5,z6])],[(0,[z606,z14,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z661,z5,z6]),(1,[z29,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z4,z610,z5,z6]),(0,[z1,z98,z3,z4,z120,z5,z6]),(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z662,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z663]),(0,[z1,z2,z3,z4,z5,z6,z635]),(0,[z1,z2,z3,z4,z664,z5,z6])],[(0,[z141,z1,z2,z103,z4,z5,z6]),(0,[z105,z31,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z665,z5,z6]),(0,[z1,z666,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z667,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z69]),(0,[z80,z1,z2,z3,z4,z95,z5]),(0,[z1,z2,z154,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z162])],[(0,[z1,z2,z668,z3,z4,z5,z6]),(0,[z14,z1,z58,z2,z3,z5,z6]),(0,[z104,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z357,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z15]),(1,[z1,z3,z4,z5,z6,z434]),(1,[z1,z2,z3,z275,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z235]),(0,[z1,z2,z3,z4,z5,z6,z669])],[(0,[z80,z0,z1,z2,z3,z4,z5]),(1,[z368,z1,z2,z3,z5,z6]),(0,[z29,z1,z2,z3,z4,z5,z143]),(0,[z1,z2,z30,z54,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z670,z5,z6]),(1,[z1,z2,z416,z3,z4,z5])],[(0,[z1,z2,z115,z3,z4,z5,z6]),(0,[z454,z14,z1,z2,z3,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z143]),(0,[z1,z2,z3,z4,z671,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6]),(0,[z417,z80,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z649]),(1,[z1,z2,z3,z4,z5,z423]),(0,[z1,z2,z3,z4,z95,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z673]),(0,[z1,z2,z3,z4,z5,z674,z6])],[(0,[z80,z114,z1,z2,z3,z4,z5]),(0,[z29,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z675,z5,z6]),(0,[z1,z2,z676,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z109,z5])],[(0,[z12,z61,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z375,z6]),(0,[z80,z1,z2,z3,z4,z5,z69]),(1,[z1,z2,z3,z88,z5,z6]),(0,[z677,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z678,z6])],[(0,[z14,z1,z2,z3,z32,z5,z6]),(0,[z1,z2,z679,z3,z4,z5,z6]),(0,[z97,z1,z2,z3,z610,z5,z6]),(0,[z1,z2,z3,z680,z4,z5,z6]),(1,[z1,z2,z3,z4,z408,z5])],[(0,[z1,z2,z3,z4,z5,z6,z681]),(0,[z1,z2,z3,z4,z682,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z54,z3,z4,z5])]],
   [[(0,[z14,z1,z2,z3,z36,z5,z6]),(0,[z683,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z92,z3,z4,z5])],[(0,[z348,z1,z2,z3,z4,z5,z6]),(1,[z12,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z684]),(0,[z1,z2,z3,z4,z5,z685,z6]),(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z687,z4,z5,z6])],[(0,[z12,z442,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z688,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z689,z6]),(0,[z1,z2,z3,z690,z4,z5,z6]),(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z691]),(0,[z1,z2,z3,z4,z5,z6,z692])],[(0,[z118,z1,z2,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z693]),(0,[z694,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z695,z6])],[(0,[z199,z1,z2,z3,z4,z5,z6]),(0,[z12,z14,z1,z2,z3,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z697,z6])],[(0,[z199,z1,z2,z3,z83,z5,z6]),(0,[z1,z2,z3,z4,z5,z698,z6]),(0,[z14,z1,z2,z3,z5,z69,z6]),(0,[z1,z2,z3,z4,z699,z5,z6]),(0,[z1,z2,z3,z700,z4,z5,z6])],[(1,[z1,z2,z3,z134,z5,z6]),(0,[z1,z2,z3,z4,z5,z391,z6]),(0,[z1,z2,z701,z3,z4,z5,z6]),(0,[z1,z119,z3,z4,z139,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z97,z1,z2,z3,z338,z5,z6]),(1,[z1,z2,z3,z167,z5,z6]),(0,[z1,z2,z703,z3,z4,z5,z6])],[(0,[z14,z104,z1,z2,z3,z5,z6]),(0,[z704,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z706,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z130,z15])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z5,z156]),(0,[z12,z1,z2,z3,z5,z707]),(0,[z708,z1,z2,z3,z4,z5]),(0,[z709,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z13,z5]),(0,[z2,z3,z4,z5,z6,z710])],[(0,[z1,z2,z3,z711,z5,z6]),(0,[z1,z2,z3,z712,z5,z6])],[(0,[z1,z2,z3,z4,z5,z713]),(0,[z14,z1,z398,z3,z5,z6]),(0,[z1,z2,z3,z714,z5,z6]),(0,[z1,z2,z30,z4,z5,z479]),(0,[z191,z51,z1,z4,z139,z5]),(0,[z1,z3,z4,z715,z5,z6]),(0,[z105,z80,z1,z2,z4,z38])],[(0,[z114,z224,z3,z4,z5,z6]),(0,[z716,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z717]),(0,[z355,z1,z2,z307,z5,z6]),(0,[z80,z14,z2,z3,z32,z5]),(0,[z16,z2,z3,z95,z5,z6]),(0,[z251,z1,z3,z95,z5,z6])],[(0,[z718,z14,z1,z2,z3,z5]),(0,[z2,z3,z32,z5,z6,z509]),(0,[z80,z142,z1,z2,z3,z5]),(0,[z1,z2,z3,z610,z5,z140]),(0,[z158,z719,z1,z2,z5,z6])],[(0,[z720,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z6,z721]),(0,[z12,z1,z2,z3,z5,z722]),(0,[z1,z2,z723,z4,z5,z6]),(0,[z724,z1,z3,z4,z5,z6])],[(0,[z1,z725,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z726]),(0,[z1,z2,z92,z3,z5,z153]),(0,[z727,z1,z2,z3,z4,z5]),(0,[z1,z2,z30,z4,z274,z5]),(0,[z1,z2,z3,z728,z4,z5]),(0,[z1,z2,z3,z729,z5,z6]),(0,[z730,z1,z2,z3,z5,z6])]],
   [[(0,[z97,z1,z3,z4,z685,z6]),(0,[z1,z2,z4,z731,z5,z6]),(0,[z1,z444,z152,z3,z4,z5])],[(0,[z1,z2,z3,z4,z732,z5]),(0,[z0,z2,z103,z134,z5,z6]),(0,[z12,z1,z733,z3,z5,z6]),(0,[z12,z18,z1,z3,z5,z15]),(0,[z542,z14,z2,z3,z5,z6]),(0,[z158,z1,z264,z2,z5,z6]),(0,[z1,z734,z3,z4,z5,z6]),(0,[z1,z2,z30,z687,z4,z5])],[(0,[z118,z199,z3,z4,z5,z6]),(0,[z1,z2,z3,z735,z5,z6]),(0,[z454,z12,z2,z3,z5,z6]),(0,[z736,z1,z2,z3,z5,z6])],[(0,[z118,z199,z3,z83,z5,z6]),(0,[z80,z368,z1,z2,z3,z5]),(0,[z12,z1,z2,z737,z5,z6]),(0,[z303,z1,z2,z30,z3,z5]),(0,[z1,z2,z3,z738,z5,z6]),(0,[z105,z1,z2,z4,z6,z739])],[(0,[z1,z2,z3,z740,z5,z6]),(0,[z1,z2,z3,z4,z741,z5]),(0,[z1,z2,z30,z433,z4,z5]),(0,[z158,z117,z351,z1,z5,z6]),(0,[z80,z1,z2,z3,z203,z5])],[(0,[z31,z2,z3,z4,z237,z6]),(0,[z12,z683,z2,z3,z5,z6]),(0,[z2,z30,z3,z4,z5,z404])],[(0,[z1,z742,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z743]),(0,[z744,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z3,z745,z5])],[(0,[z368,z0,z2,z103,z5,z6]),(0,[z12,z746,z1,z2,z3,z5]),(0,[z12,z2,z3,z327,z5,z6]),(0,[z80,z96,z1,z22,z3,z5]),(0,[z1,z2,z53,z49,z5,z6]),(0,[z454,z16,z2,z3,z5,z6])]],
   [[(0,[z118,z199,z12,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z747]),(0,[z31,z80,z2,z3,z4,z135]),(0,[z80,z1,z398,z3,z4,z5])],[(0,[z1,z98,z3,z4,z6,z748]),(0,[z2,z3,z5,z6,z37,z749])],[(0,[z750,z1,z2,z4,z5,z6]),(0,[z105,z1,z2,z138,z4,z38]),(0,[z80,z1,z2,z132,z4,z5])],[(0,[z371,z442,z1,z3,z5,z6]),(0,[z1,z2,z3,z751,z5,z6]),(0,[z1,z2,z3,z752,z5,z6])],[(0,[z1,z2,z53,z438,z5,z6]),(0,[z1,z2,z30,z336,z4,z5])],[(0,[z753,z1,z2,z3,z5,z6]),(0,[z754,z1,z2,z3,z5,z6]),(0,[z516,z1,z2,z53,z49,z5]),(0,[z1,z2,z3,z275,z5,z6]),(0,[z80,z1,z2,z3,z4,z755]),(0,[z155,z1,z2,z30,z3,z235])],[(0,[z0,z2,z103,z4,z5,z6]),(0,[z368,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z756,z5,z6])],[(0,[z1,z2,z3,z757,z5,z6]),(0,[z1,z2,z416,z3,z4,z5])]],
   [[(0,[z758,z1,z2,z3,z5,z6]),(0,[z12,z14,z2,z30,z3,z5]),(0,[z80,z1,z2,z3,z610,z5]),(0,[z80,z1,z2,z3,z88,z5]),(0,[z1,z2,z3,z4,z5,z759])],[(0,[z1,z2,z3,z4,z5,z423]),(0,[z1,z2,z760,z3,z5,z6]),(0,[z29,z2,z3,z5,z69,z223]),(0,[z1,z2,z3,z4,z5,z761]),(0,[z762,z2,z3,z4,z5,z6]),(0,[z80,z16,z2,z3,z4,z5]),(0,[z1,z2,z3,z763,z5,z6])],[(0,[z14,z2,z3,z5,z6,z37]),(0,[z1,z3,z4,z6,z748,z116]),(0,[z1,z3,z4,z5,z6,z764]),(0,[z330,z1,z2,z3,z4,z471])],[(0,[z80,z1,z2,z3,z134,z5]),(0,[z1,z2,z3,z4,z5,z765]),(0,[z1,z2,z3,z4,z6,z739]),(0,[z766,z1,z2,z3,z4,z5])],[(0,[z1,z2,z54,z4,z19,z6]),(0,[z104,z2,z3,z207,z36,z6]),(0,[z767,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z88,z5,z6]),(0,[z1,z398,z3,z23,z5,z6])],[(0,[z169,z12,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z240]),(0,[z1,z2,z3,z4,z408,z5]),(0,[z217,z1,z2,z3,z4,z421])],[(0,[z1,z2,z3,z768,z5,z6]),(0,[z1,z2,z769,z3,z4,z5]),(0,[z0,z2,z4,z770,z5,z6]),(0,[z12,z1,z2,z416,z3,z5]),(0,[z1,z98,z30,z3,z4,z120]),(0,[z1,z2,z30,z3,z88,z5]),(0,[z1,z2,z3,z771,z5,z6]),(0,[z80,z1,z2,z676,z4,z5])],[(0,[z1,z195,z3,z519,z5,z6]),(0,[z73,z2,z3,z4,z5,z143]),(0,[z719,z1,z2,z49,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z772,z6]),(0,[z1,z2,z3,z773,z5,z6]),(0,[z12,z1,z774,z3,z5,z6]),(0,[z12,z2,z3,z165,z5,z6]),(0,[z1,z2,z3,z23,z267,z6]),(0,[z41,z14,z2,z3,z5,z143]),(0,[z80,z1,z2,z53,z49,z5]),(0,[z89,z1,z30,z3,z4,z5]),(0,[z1,z2,z30,z3,z738,z5])],[(0,[z282,z2,z103,z3,z4,z6]),(0,[z1,z2,z3,z212,z5,z6]),(0,[z12,z2,z3,z370,z5,z6]),(0,[z775,z2,z3,z4,z5,z6]),(0,[z105,z2,z4,z6,z37,z38])],[(0,[z12,z2,z3,z5,z372,z6]),(0,[z191,z14,z1,z139,z5,z6]),(0,[z77,z31,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z6,z776]),(1,[z1,z2,z3,z5,z759])],[(0,[z777,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z778,z6]),(0,[z282,z1,z2,z3,z4,z164]),(0,[z12,z331,z2,z3,z5,z6]),(0,[z573,z108,z1,z2,z3,z4])],[(0,[z1,z2,z3,z4,z779,z5]),(0,[z1,z98,z3,z4,z120,z6]),(0,[z18,z1,z43,z3,z4,z5])],[(0,[z1,z2,z3,z134,z5,z6]),(0,[z282,z1,z2,z3,z519,z6]),(0,[z31,z2,z30,z3,z4,z135]),(0,[z1,z2,z3,z4,z5,z780]),(0,[z781,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z607,z60]),(0,[z1,z2,z3,z5,z6,z782]),(0,[z351,z1,z3,z4,z5,z230]),(0,[z80,z783,z2,z3,z4,z5])],[(0,[z1,z2,z3,z5,z6,z784]),(0,[z0,z2,z103,z4,z5,z156]),(0,[z31,z14,z2,z3,z6,z135]),(0,[z1,z2,z785,z3,z4,z5]),(0,[z1,z2,z3,z4,z786,z5]),(0,[z462,z1,z3,z4,z5,z15])]],
   [[(0,[z31,z12,z2,z3,z267,z6]),(0,[z1,z2,z787,z3,z4,z5]),(0,[z111,z204,z2,z3,z4,z5]),(0,[z80,z709,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z788]),(0,[z1,z2,z3,z789,z5,z6]),(0,[z12,z1,z2,z3,z164,z5]),(0,[z1,z2,z3,z790,z5,z6]),(0,[z31,z12,z2,z3,z5,z296]),(0,[z31,z80,z12,z2,z3,z5]),(0,[z77,z80,z1,z2,z4,z5]),(0,[z104,z2,z3,z36,z6,z509]),(0,[z1,z2,z3,z791,z5,z6]),(0,[z80,z1,z2,z4,z5,z418])],[(0,[z1,z2,z3,z792,z5,z6]),(0,[z793,z1,z2,z3,z5,z6]),(0,[z1,z2,z30,z3,z5,z289]),(0,[z80,z1,z58,z119,z4,z5]),(0,[z1,z2,z3,z4,z5,z794]),(0,[z158,z80,z117,z1,z2,z5]),(0,[z1,z2,z4,z6,z739,z38])],[(0,[z141,z2,z4,z35,z90,z6]),(0,[z12,z1,z98,z3,z120,z6]),(0,[z1,z2,z3,z795,z5,z6]),(0,[z1,z2,z3,z796,z5,z6]),(0,[z736,z542,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z25,z797])],[(0,[z798,z115,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z799]),(0,[z12,z2,z3,z485,z5,z6]),(0,[z1,z2,z3,z4,z5,z800])],[(0,[z1,z2,z3,z801,z5,z6]),(0,[z1,z2,z30,z3,z449,z5]),(0,[z105,z1,z4,z6,z434,z38])],[(0,[z802,z1,z2,z3,z4,z5]),(0,[z282,z12,z1,z2,z3,z6]),(0,[z1,z2,z3,z803,z5,z6]),(0,[z1,z2,z737,z4,z5,z6]),(0,[z1,z804,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z162]),(0,[z31,z2,z3,z4,z296,z135]),(0,[z805,z1,z2,z3,z5,z6]),(0,[z1,z2,z676,z49,z5,z6]),(0,[z158,z117,z1,z2,z30,z5]),(0,[z806,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z807,z5,z6]),(0,[z1,z2,z3,z5,z6,z808]),(0,[z1,z2,z809,z3,z4,z5]),(0,[z810,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z811]),(0,[z158,z1,z2,z5,z6,z554]),(0,[z1,z2,z3,z812,z5,z6])]],
   [[(0,[z368,z1,z2,z30,z3,z5]),(0,[z1,z2,z3,z5,z6,z57]),(0,[z813,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z338,z5]),(0,[z1,z2,z3,z814,z5,z6]),(0,[z1,z2,z3,z815,z5,z6]),(0,[z61,z1,z3,z4,z62,z5])],[(0,[z1,z816,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z748]),(0,[z80,z1,z2,z4,z5,z797]),(0,[z1,z2,z3,z23,z6,z817])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z12,z2,z3,z401,z5,z6]),(0,[z12,z2,z3,z5,z6,z404]),(0,[z504,z2,z3,z4,z5,z143]),(0,[z1,z4,z731,z139,z5,z6]),(0,[z1,z2,z818,z3,z4,z5]),(0,[z105,z1,z2,z4,z72,z38])],[(0,[z1,z2,z3,z83,z5,z6]),(0,[z819,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z820]),(0,[z1,z2,z821,z3,z5,z6]),(0,[z12,z1,z2,z822,z5,z6]),(0,[z1,z774,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z823,z6]),(0,[z824,z1,z2,z3,z5,z6]),(0,[z80,z1,z2,z4,z5,z293])],[(0,[z56,z14,z1,z2,z3,z5]),(0,[z1,z2,z825,z3,z4,z5]),(0,[z1,z2,z30,z4,z5,z25])],[(0,[z1,z2,z3,z4,z164,z5]),(0,[z12,z1,z2,z3,z5,z826]),(0,[z2,z3,z4,z36,z6,z827]),(0,[z1,z2,z30,z3,z212,z5]),(0,[z1,z2,z3,z828,z5,z6]),(0,[z2,z3,z4,z5,z6,z829]),(0,[z16,z2,z22,z3,z5,z6]),(0,[z16,z117,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z830]),(0,[z16,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z632,z6,z235]),(0,[z2,z3,z4,z36,z6,z232]),(0,[z179,z1,z2,z3,z6,z235]),(0,[z158,z117,z1,z398,z5,z6]),(0,[z1,z2,z3,z4,z5,z831])],[(0,[z80,z1,z2,z3,z519,z5]),(0,[z2,z103,z4,z5,z6,z20]),(0,[z117,z1,z2,z307,z5,z6]),(0,[z1,z2,z3,z94,z5,z6]),(0,[z96,z1,z22,z3,z5,z6]),(0,[z1,z2,z3,z4,z455,z130]),(0,[z832,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z833]),(0,[z12,z609,z2,z3,z5,z6]),(0,[z29,z14,z2,z3,z5,z69]),(0,[z1,z2,z3,z834,z5,z6]),(0,[z191,z80,z1,z4,z139,z5]),(0,[z2,z3,z4,z5,z6,z835]),(0,[z542,z2,z54,z3,z4,z6])],[(0,[z836,z1,z2,z3,z5,z6]),(0,[z141,z14,z2,z90,z5,z6]),(0,[z12,z351,z1,z3,z5,z6]),(0,[z89,z14,z1,z3,z5,z6]),(0,[z105,z89,z1,z4,z6,z38]),(0,[z105,z1,z2,z275,z6,z38]),(0,[z1,z2,z3,z5,z6,z837])],[(0,[z12,z838,z1,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z839]),(1,[z719,z1,z2,z5,z6]),(0,[z80,z1,z2,z3,z352,z5]),(0,[z840,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z841,z5,z6]),(0,[z1,z842,z3,z4,z5,z6]),(0,[z843,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z844,z5,z6]),(0,[z1,z2,z3,z845,z5,z6]),(0,[z846,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z6,z748]),(0,[z1,z3,z4,z62,z5,z764]),(0,[z420,z242,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z759,z60])],[(0,[z1,z2,z3,z847,z5,z6]),(0,[z12,z1,z2,z3,z5,z296]),(0,[z1,z2,z3,z4,z5,z125])],[(0,[z1,z2,z3,z4,z5,z848]),(0,[z1,z2,z3,z849,z5,z6]),(0,[z12,z2,z30,z3,z36,z5]),(0,[z1,z3,z4,z5,z6,z850]),(0,[z41,z2,z3,z4,z5,z851]),(0,[z852,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z579,z4,z5])],[(0,[z1,z2,z3,z853,z5,z6]),(0,[z1,z2,z3,z854,z5,z6]),(0,[z1,z541,z3,z4,z62,z5]),(0,[z1,z2,z138,z3,z4,z5]),(0,[z1,z2,z30,z615,z4,z5])],[(0,[z1,z2,z3,z855,z5,z6]),(0,[z2,z4,z770,z90,z5,z6]),(0,[z1,z2,z3,z4,z856,z5]),(0,[z1,z2,z3,z4,z5,z140]),(0,[z1,z2,z3,z4,z5,z764]),(0,[z542,z3,z4,z5,z6,z434])]],
   [[(0,[z1,z2,z3,z4,z5,z857]),(0,[z14,z1,z493,z3,z5,z6]),(0,[z80,z12,z1,z2,z3,z5]),(0,[z14,z1,z2,z3,z5,z858]),(0,[z1,z2,z3,z859,z5,z6]),(0,[z1,z2,z3,z860,z5,z6]),(0,[z861,z1,z2,z3,z5,z6]),(0,[z105,z1,z2,z88,z6,z38]),(0,[z1,z2,z30,z3,z352,z5]),(0,[z542,z2,z3,z203,z5,z6])],[(0,[z1,z2,z3,z94,z5,z125]),(0,[z1,z358,z22,z3,z5,z6])],[(0,[z12,z1,z2,z3,z357,z5]),(0,[z14,z862,z1,z3,z5,z6])],[(0,[z1,z2,z863,z3,z4,z5]),(0,[z105,z542,z2,z3,z4,z6]),(0,[z1,z2,z138,z3,z275,z5]),(0,[z80,z1,z2,z30,z4,z5]),(0,[z864,z1,z2,z3,z5,z6])],[(0,[z1,z493,z3,z4,z35,z6]),(0,[z865,z1,z2,z3,z4,z5]),(0,[z1,z2,z30,z3,z5,z223])],[(0,[z141,z2,z4,z90,z5,z6]),(0,[z14,z1,z2,z3,z35,z6]),(0,[z12,z61,z1,z3,z62,z5]),(0,[z1,z2,z4,z5,z797,z26])],[(0,[z80,z1,z2,z4,z5,z339]),(0,[z155,z1,z2,z3,z6,z548]),(0,[z80,z866,z1,z2,z3,z5])],[(0,[z1,z2,z3,z5,z6,z867]),(0,[z41,z2,z3,z5,z57,z143]),(0,[z1,z2,z3,z4,z5,z868]),(0,[z97,z1,z30,z3,z4,z116]),(0,[z80,z1,z2,z3,z869,z5]),(0,[z80,z1,z2,z4,z5,z342]),(0,[z1,z2,z3,z5,z6,z870]),(0,[z107,z766,z1,z2,z3,z4])]],
   [[(0,[z1,z2,z3,z4,z5,z871]),(0,[z2,z3,z4,z770,z5,z6]),(0,[z872,z1,z2,z3,z4,z5]),(0,[z1,z2,z873,z3,z4,z5]),(0,[z191,z1,z4,z357,z139,z5]),(1,[z766,z1,z2,z3,z4])],[(0,[z1,z2,z3,z874,z5,z6]),(0,[z12,z55,z2,z3,z5,z6]),(1,[z1,z3,z4,z5,z764]),(0,[z2,z30,z3,z4,z5,z37]),(0,[z1,z2,z54,z4,z106,z162])],[(0,[z105,z1,z2,z247,z4,z6]),(0,[z1,z22,z3,z715,z5,z6]),(0,[z875,z2,z3,z4,z5,z6])],[(0,[z65,z1,z2,z30,z3,z5]),(0,[z1,z30,z195,z3,z4,z5]),(0,[z392,z1,z2,z215,z5,z6]),(0,[z14,z1,z2,z3,z5,z72]),(0,[z31,z2,z3,z4,z6,z827])],[(0,[z12,z1,z2,z809,z3,z5]),(0,[z12,z1,z3,z5,z6,z434]),(0,[z29,z2,z3,z4,z362,z5]),(0,[z410,z108,z1,z2,z3,z4]),(0,[z1,z159,z3,z95,z5,z6]),(0,[z80,z1,z2,z3,z167,z5])],[(0,[z1,z2,z3,z876,z5,z6]),(0,[z1,z2,z3,z4,z5,z877]),(0,[z12,z63,z2,z3,z5,z6]),(0,[z12,z1,z2,z30,z5,z25])],[(0,[z80,z1,z493,z3,z4,z5]),(0,[z1,z195,z3,z4,z35,z6]),(0,[z12,z1,z2,z3,z5,z230]),(0,[z1,z2,z3,z4,z5,z878]),(0,[z1,z2,z3,z4,z5,z879]),(0,[z1,z2,z3,z880,z5,z6]),(0,[z117,z719,z1,z2,z5,z6])],[(0,[z1,z2,z3,z5,z6,z881]),(0,[z1,z2,z3,z4,z5,z707]),(0,[z12,z546,z2,z3,z5,z6]),(0,[z606,z1,z2,z124,z5,z6]),(0,[z80,z1,z2,z216,z4,z5]),(0,[z80,z1,z2,z3,z4,z823]),(0,[z1,z2,z3,z882,z5,z6])]],
   [[(0,[z883,z1,z2,z3,z5,z6]),(0,[z105,z31,z12,z2,z3,z6]),(0,[z142,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z884,z5,z6]),(0,[z885,z1,z2,z3,z5,z6])],[(0,[z12,z482,z2,z3,z5,z6]),(0,[z191,z1,z4,z139,z5,z6])],[(0,[z12,z175,z2,z3,z5,z6]),(0,[z14,z1,z2,z138,z3,z5]),(0,[z886,z1,z2,z3,z5,z6]),(0,[z887,z1,z2,z3,z4,z5]),(0,[z1,z2,z30,z3,z167,z5]),(0,[z888,z2,z3,z4,z5,z6]),(0,[z80,z889,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z59,z5]),(0,[z890,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z891,z5,z6])],[(0,[z14,z2,z3,z71,z5,z6]),(0,[z892,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z893])],[(0,[z1,z2,z3,z4,z5,z722]),(0,[z141,z56,z2,z4,z90,z5]),(0,[z243,z1,z3,z95,z5,z6]),(0,[z894,z1,z2,z3,z5,z6]),(0,[z895,z1,z2,z3,z5,z6])],[(0,[z12,z1,z2,z3,z5,z133]),(0,[z896,z1,z2,z3,z5,z6]),(0,[z12,z2,z30,z3,z165,z5]),(0,[z12,z1,z398,z3,z5,z6]),(0,[z177,z1,z147,z3,z5,z6]),(0,[z191,z1,z4,z501,z5,z6]),(0,[z897,z1,z2,z3,z5,z6]),(0,[z105,z1,z2,z4,z6,z38]),(0,[z1,z898,z3,z4,z5,z6])],[(1,[z2,z3,z844,z5,z6]),(0,[z80,z1,z2,z583,z4,z5]),(0,[z1,z2,z3,z5,z6,z899]),(0,[z108,z1,z2,z3,z4,z592]),(0,[z16,z2,z3,z81,z5,z6])]],
   [[(0,[z1,z493,z3,z519,z5,z6]),(0,[z31,z2,z3,z6,z289,z135]),(0,[z1,z2,z92,z3,z34,z5])],[(0,[z12,z114,z115,z3,z5,z6]),(0,[z862,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z900,z5,z6]),(0,[z80,z12,z204,z2,z3,z5]),(0,[z901,z1,z2,z3,z4,z5]),(0,[z3,z4,z5,z6,z434,z37]),(0,[z108,z766,z1,z2,z3,z4])],[(0,[z1,z2,z3,z4,z902,z6]),(0,[z128,z1,z2,z3,z5,z260]),(0,[z12,z2,z3,z5,z6,z509]),(0,[z903,z1,z2,z4,z5,z6]),(0,[z542,z2,z3,z4,z5,z72])],[(0,[z80,z1,z244,z2,z4,z5]),(0,[z904,z1,z2,z3,z4,z5]),(0,[z121,z1,z127,z3,z5,z6]),(0,[z905,z1,z3,z4,z5,z6]),(0,[z80,z303,z1,z2,z3,z5]),(0,[z1,z3,z715,z95,z5,z6]),(0,[z906,z1,z3,z4,z5,z6])],[(0,[z14,z1,z2,z3,z5,z156]),(0,[z907,z1,z2,z3,z5,z6]),(0,[z16,z14,z2,z3,z5,z6]),(0,[z158,z117,z1,z2,z5,z230])],[(0,[z104,z2,z3,z4,z36,z6]),(0,[z908,z2,z3,z4,z5,z6]),(0,[z191,z1,z4,z731,z5,z6])],[(0,[z12,z16,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z909])]],
   [[(0,[z1,z2,z30,z3,z4,z5]),(0,[z118,z199,z14,z3,z5,z6]),(0,[z1,z2,z3,z910,z5,z6]),(0,[z911,z1,z2,z3,z4,z6]),(0,[z1,z119,z4,z5,z6,z269]),(0,[z1,z2,z3,z4,z5,z912])],[(0,[z1,z2,z3,z4,z5,z913]),(0,[z56,z532,z1,z2,z3,z5]),(0,[z12,z1,z2,z3,z109,z130]),(0,[z14,z2,z3,z32,z5,z6]),(0,[z204,z2,z3,z4,z5,z69]),(0,[z82,z1,z2,z3,z259,z5])],[(0,[z1,z914,z3,z4,z5,z6]),(0,[z2,z3,z36,z5,z915,z6]),(0,[z14,z228,z2,z3,z5,z6]),(0,[z80,z1,z916,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z917]),(0,[z1,z2,z3,z4,z918,z5]),(0,[z919,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z920,z5,z6])],[(0,[z65,z114,z115,z3,z5,z6]),(0,[z348,z609,z2,z3,z4,z5]),(0,[z16,z2,z30,z3,z4,z5])],[(0,[z282,z1,z195,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z921]),(0,[z542,z12,z2,z3,z5,z6]),(0,[z12,z453,z2,z3,z5,z6]),(0,[z80,z12,z2,z3,z165,z5]),(0,[z14,z2,z3,z5,z6,z278]),(0,[z1,z2,z922,z3,z4,z5])],[(0,[z1,z119,z281,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z289]),(0,[z1,z3,z4,z923,z5,z6])],[(0,[z12,z2,z3,z5,z915,z6]),(0,[z1,z924,z2,z3,z5,z6]),(0,[z14,z2,z3,z5,z6,z288]),(0,[z80,z1,z2,z3,z5,z289]),(0,[z1,z2,z3,z4,z925,z5]),(0,[z1,z398,z53,z3,z5,z6])]],
   [[(0,[z141,z2,z4,z164,z90,z5]),(0,[z2,z3,z4,z5,z851,z143]),(0,[z2,z3,z4,z5,z6,z851])],[(0,[z14,z1,z195,z3,z5,z6]),(0,[z80,z14,z1,z2,z30,z5]),(0,[z926,z1,z2,z3,z4,z5]),(0,[z105,z1,z2,z30,z4,z38]),(0,[z1,z2,z3,z5,z6,z817])],[(0,[z1,z2,z3,z927,z5,z6]),(0,[z80,z12,z14,z2,z3,z5]),(0,[z2,z3,z844,z165,z5,z6]),(0,[z142,z1,z2,z30,z3,z5]),(0,[z1,z2,z3,z928,z5,z6]),(0,[z97,z1,z3,z338,z6,z116]),(0,[z80,z1,z2,z3,z449,z5]),(0,[z297,z1,z541,z3,z4,z5])],[(0,[z798,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z755,z6]),(0,[z1,z2,z3,z929,z5,z6]),(0,[z930,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z931,z5,z6])],[(0,[z1,z2,z932,z3,z4,z5]),(0,[z417,z1,z2,z3,z259,z5]),(0,[z1,z2,z3,z4,z109,z471])],[(1,[z2,z4,z770,z5,z6]),(0,[z12,z1,z933,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z747]),(0,[z80,z1,z2,z3,z338,z5]),(0,[z64,z1,z3,z4,z62,z5]),(0,[z2,z3,z203,z5,z6,z37]),(0,[z80,z1,z2,z4,z5,z26]),(0,[z1,z2,z3,z4,z109,z130])],[(0,[z1,z2,z30,z3,z83,z5]),(0,[z532,z1,z195,z3,z5,z6]),(0,[z12,z2,z3,z5,z6,z37]),(0,[z934,z1,z2,z3,z5,z6]),(0,[z766,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z935,z5,z6]),(0,[z2,z3,z4,z5,z6,z404]),(0,[z1,z2,z3,z4,z5,z936])]],
   [[(0,[z1,z2,z3,z4,z937,z6]),(0,[z345,z1,z22,z3,z5,z6]),(0,[z1,z30,z3,z4,z5,z434]),(0,[z155,z2,z3,z6,z404,z235])],[(0,[z118,z199,z3,z343,z5,z6]),(1,[z2,z3,z4,z6,z827]),(0,[z1,z2,z3,z938,z5,z6]),(0,[z1,z2,z3,z939,z5,z6]),(0,[z80,z1,z2,z3,z940,z5]),(0,[z80,z1,z2,z3,z941,z5])],[(0,[z2,z3,z4,z36,z6,z373]),(0,[z1,z2,z3,z4,z942,z5]),(0,[z80,z1,z2,z3,z212,z5])],[(0,[z798,z114,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z943,z6]),(0,[z1,z2,z3,z4,z6,z827])],[(0,[z31,z12,z2,z3,z5,z423]),(0,[z12,z2,z17,z3,z5,z6])],[(0,[z56,z1,z2,z3,z4,z35]),(0,[z105,z12,z1,z2,z6,z38])],[(0,[z1,z2,z3,z4,z5,z944]),(0,[z1,z2,z3,z5,z6,z945]),(0,[z199,z798,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z5,z423]),(0,[z1,z2,z3,z946,z5,z6]),(0,[z1,z2,z30,z3,z94,z5]),(0,[z947,z2,z3,z4,z5,z6]),(0,[z948,z1,z2,z3,z5,z6])],[(0,[z798,z1,z3,z4,z5,z6]),(0,[z80,z1,z195,z3,z4,z5]),(0,[z949,z1,z2,z4,z5,z6]),(0,[z1,z2,z950,z3,z4,z5]),(0,[z453,z2,z3,z4,z5,z69]),(0,[z719,z1,z2,z53,z5,z6]),(0,[z105,z542,z2,z4,z6,z38]),(0,[z526,z1,z2,z30,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z951,z6]),(0,[z952,z1,z2,z3,z4,z5]),(0,[z953,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z954,z5,z6]),(0,[z1,z955,z3,z4,z5,z6]),(0,[z956,z1,z2,z3,z4,z5]),(0,[z957,z1,z3,z4,z5,z6])],[(0,[z570,z80,z1,z2,z4,z5]),(0,[z14,z1,z2,z3,z5,z240]),(0,[z14,z1,z2,z3,z408,z5]),(0,[z158,z1,z398,z3,z5,z6]),(0,[z1,z2,z3,z13,z5,z759])],[(0,[z146,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z958]),(0,[z1,z2,z822,z4,z5,z6]),(0,[z959,z1,z2,z3,z5,z6]),(0,[z960,z1,z2,z3,z5,z6]),(0,[z80,z2,z3,z4,z5,z37])],[(0,[z1,z2,z3,z961,z5,z6]),(0,[z1,z2,z3,z4,z5,z962]),(0,[z1,z2,z3,z5,z6,z963]),(0,[z1,z2,z964,z4,z5,z6]),(0,[z965,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z966,z6]),(0,[z1,z733,z3,z4,z5,z6]),(0,[z429,z1,z2,z3,z5,z607]),(0,[z1,z2,z3,z4,z5,z967])],[(0,[z191,z12,z1,z139,z5,z6]),(0,[z205,z14,z2,z3,z5,z6]),(0,[z121,z1,z3,z715,z5,z6]),(0,[z1,z2,z4,z106,z6,z739]),(0,[z155,z1,z2,z3,z6,z235])],[(0,[z282,z1,z493,z3,z4,z6]),(0,[z12,z1,z2,z3,z5,z968]),(0,[z31,z2,z3,z4,z423,z135]),(0,[z659,z1,z2,z30,z4,z5]),(0,[z969,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z30,z103,z4,z5]),(0,[z28,z1,z2,z3,z391,z6]),(0,[z12,z2,z3,z5,z599,z6]),(0,[z1,z2,z3,z5,z6,z223]),(0,[z970,z1,z2,z3,z5,z6]),(0,[z80,z89,z1,z3,z4,z5]),(0,[z1,z2,z3,z971,z5,z6])],[(0,[z1,z2,z3,z972,z5,z6]),(0,[z80,z1,z2,z3,z5,z223]),(0,[z1,z2,z30,z4,z5,z628]),(0,[z80,z155,z1,z2,z3,z235])],[(0,[z97,z12,z1,z3,z6,z116]),(0,[z12,z1,z2,z3,z5,z162]),(0,[z303,z2,z3,z36,z5,z6]),(0,[z18,z1,z3,z449,z5,z15]),(0,[z542,z2,z3,z275,z5,z6]),(0,[z80,z2,z3,z4,z5,z404]),(0,[z73,z2,z291,z3,z4,z5]),(0,[z1,z2,z30,z3,z971,z5])],[(0,[z973,z1,z2,z3,z4,z5]),(0,[z31,z12,z2,z3,z6,z135]),(0,[z1,z974,z2,z3,z5,z6]),(0,[z975,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z976]),(0,[z1,z2,z92,z3,z13,z5])],[(0,[z1,z2,z3,z4,z5,z826]),(0,[z41,z142,z2,z3,z5,z143]),(0,[z977,z2,z3,z4,z5,z6]),(0,[z2,z3,z978,z4,z5,z6]),(0,[z979,z1,z2,z3,z4,z5])],[(0,[z1,z980,z3,z4,z5,z6]),(0,[z1,z2,z3,z981,z5,z6]),(0,[z285,z1,z3,z95,z5,z6]),(0,[z305,z80,z1,z2,z4,z5]),(0,[z982,z1,z2,z3,z5,z6]),(0,[z983,z1,z2,z3,z5,z6])],[(0,[z984,z1,z2,z3,z5,z6]),(0,[z12,z29,z2,z3,z5,z69])],[(1,[z798,z3,z4,z5,z6]),(0,[z12,z2,z3,z5,z6,z618]),(0,[z14,z1,z2,z416,z3,z5]),(0,[z1,z2,z3,z985,z5,z6]),(0,[z1,z2,z3,z4,z5,z986]),(0,[z2,z3,z4,z5,z72,z37])]],
   [[(0,[z532,z1,z493,z3,z5,z6]),(0,[z987,z1,z2,z3,z4,z6]),(0,[z1,z2,z215,z49,z5,z6]),(0,[z515,z1,z3,z4,z645,z5])],[(0,[z0,z2,z103,z4,z5,z133]),(0,[z12,z504,z2,z3,z5,z6]),(0,[z248,z14,z2,z3,z5,z6]),(0,[z80,z1,z2,z701,z4,z5])],[(0,[z1,z2,z3,z5,z6,z988]),(0,[z14,z640,z2,z3,z5,z6]),(0,[z1,z2,z3,z344,z5,z6]),(0,[z18,z1,z3,z167,z5,z15]),(0,[z866,z1,z2,z3,z5,z6])],[(0,[z282,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z989,z5,z6]),(0,[z12,z516,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z296])],[(0,[z1,z2,z3,z990,z5,z6]),(0,[z80,z12,z1,z2,z5,z26]),(0,[z454,z1,z2,z3,z6,z635]),(0,[z991,z1,z2,z3,z5,z6]),(0,[z992,z1,z2,z3,z5,z6])],[(0,[z532,z1,z2,z3,z35,z6]),(0,[z1,z2,z3,z5,z6,z993]),(0,[z31,z12,z2,z3,z5,z6]),(0,[z1,z2,z994,z3,z4,z5]),(0,[z1,z2,z3,z995,z5,z6]),(0,[z1,z2,z996,z4,z5,z6]),(0,[z1,z2,z3,z997,z4,z5]),(0,[z1,z2,z3,z4,z5,z998])],[(0,[z1,z493,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z999]),(0,[z141,z80,z2,z4,z90,z5]),(0,[z141,z282,z2,z3,z4,z6]),(0,[z155,z1,z2,z3,z391,z6]),(0,[z1,z119,z3,z344,z5,z6]),(0,[z1000,z1,z2,z3,z4,z5]),(0,[z716,z2,z3,z5,z6,z37])],[(0,[z14,z1,z2,z3,z5,z6]),(0,[z282,z14,z1,z2,z3,z6]),(0,[z1,z1001,z3,z4,z5,z6]),(0,[z31,z2,z460,z3,z4,z6]),(0,[z12,z677,z2,z3,z5,z6]),(0,[z80,z12,z2,z3,z36,z5]),(0,[z1,z2,z3,z81,z6,z635]),(0,[z595,z80,z1,z2,z4,z5]),(0,[z1,z2,z3,z203,z5,z72])]],
   [[(0,[z12,z558,z2,z3,z5,z6]),(0,[z1,z1002,z3,z4,z5,z6])],[(0,[z161,z1,z2,z3,z5,z375]),(0,[z1,z2,z92,z3,z5,z375]),(0,[z104,z2,z3,z4,z6,z827]),(0,[z191,z1,z3,z610,z5,z6]),(0,[z1,z2,z3,z4,z357,z5])],[(0,[z14,z1,z2,z3,z164,z5]),(0,[z1,z2,z3,z4,z5,z1003]),(0,[z12,z245,z1,z2,z3,z5]),(0,[z516,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z700,z4,z5])],[(0,[z1004,z1,z2,z3,z5,z6]),(0,[z1005,z1,z2,z3,z5,z6]),(0,[z1006,z2,z3,z4,z5,z6]),(0,[z1,z398,z3,z5,z6,z235]),(0,[z89,z1,z3,z203,z5,z6])],[(0,[z12,z1,z493,z3,z5,z6]),(0,[z532,z1,z2,z3,z5,z6]),(0,[z1007,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z344,z5,z125]),(0,[z1,z2,z3,z5,z6,z1008])],[(0,[z146,z1,z2,z30,z3,z5]),(0,[z89,z12,z1,z3,z5,z6]),(0,[z12,z2,z498,z3,z5,z6]),(0,[z80,z104,z2,z3,z4,z36]),(0,[z61,z1,z3,z4,z5,z764]),(0,[z614,z117,z1,z2,z5,z6])],[(0,[z80,z0,z2,z103,z4,z5]),(0,[z516,z14,z1,z2,z3,z5]),(0,[z1009,z1,z2,z3,z5,z6]),(1,[z1,z2,z4,z5,z797])],[(0,[z191,z1,z4,z650,z5,z6]),(0,[z158,z1,z2,z124,z5,z6]),(0,[z1010,z1,z2,z3,z5,z6]),(0,[z1,z1011,z3,z4,z5,z6])]],
   [[(0,[z1,z195,z3,z4,z5,z6]),(0,[z282,z56,z1,z2,z3,z4]),(0,[z12,z91,z2,z3,z5,z6]),(0,[z14,z647,z2,z3,z5,z6])],[(0,[z1,z2,z3,z343,z5,z6]),(0,[z12,z1,z2,z3,z35,z6]),(0,[z1,z2,z3,z4,z1012,z6]),(0,[z31,z12,z2,z3,z391,z6]),(0,[z14,z1,z2,z3,z5,z125]),(0,[z1,z2,z1013,z3,z4,z5])],[(0,[z1014,z2,z3,z4,z5,z6]),(0,[z1,z2,z416,z53,z49,z5])],[(0,[z141,z2,z247,z4,z5,z6]),(0,[z1,z195,z3,z4,z164,z5]),(0,[z31,z368,z2,z3,z5,z6]),(0,[z200,z12,z2,z3,z5,z6]),(0,[z12,z2,z3,z658,z5,z6]),(0,[z1,z2,z3,z4,z1015,z5]),(0,[z1016,z1,z2,z3,z5,z6]),(0,[z80,z1,z2,z54,z4,z106]),(0,[z1,z2,z3,z4,z6,z817])],[(0,[z12,z2,z3,z632,z5,z6]),(0,[z1,z2,z3,z844,z5,z6]),(0,[z14,z1,z2,z3,z5,z140]),(0,[z1,z2,z3,z4,z5,z1017]),(0,[z80,z1,z3,z4,z5,z434])],[(0,[z80,z1,z2,z3,z4,z5]),(0,[z1018,z1,z2,z3,z5,z6]),(0,[z12,z2,z3,z661,z5,z6]),(0,[z14,z1,z2,z3,z5,z857]),(0,[z14,z2,z3,z5,z6,z409]),(0,[z1019,z1,z3,z4,z5,z6]),(0,[z1020,z1,z2,z3,z4,z5]),(1,[z2,z3,z4,z5,z851]),(0,[z1,z2,z3,z4,z5,z230]),(0,[z1021,z1,z2,z3,z5,z6])],[(0,[z80,z1,z2,z3,z343,z5]),(0,[z1022,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z745,z5,z6])],[(0,[z542,z2,z3,z4,z5,z6]),(0,[z1023,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z5,z72]),(0,[z31,z303,z2,z3,z6,z135]),(0,[z80,z1,z2,z24,z4,z5]),(0,[z16,z2,z3,z49,z5,z6]),(0,[z1,z2,z30,z4,z5,z674]),(0,[z1,z2,z3,z5,z6,z1024])]],
   [[(0,[z1025,z1,z2,z3,z5,z6]),(0,[z12,z56,z1,z2,z3,z5]),(0,[z656,z1,z2,z30,z4,z5])],[(0,[z1,z2,z3,z1026,z5,z6]),(0,[z141,z493,z4,z90,z5,z6]),(0,[z80,z14,z1,z2,z3,z5]),(0,[z1027,z2,z3,z4,z5,z6]),(0,[z702,z1,z3,z95,z5,z6]),(0,[z1,z2,z154,z3,z34,z5]),(0,[z1,z2,z92,z3,z5,z759])],[(0,[z1,z2,z3,z1028,z5,z6]),(0,[z14,z351,z1,z3,z5,z6]),(0,[z2,z3,z5,z6,z404,z509]),(0,[z1,z2,z3,z4,z59,z5]),(0,[z18,z1,z3,z4,z5,z764]),(0,[z80,z1,z2,z3,z275,z5])],[(0,[z141,z2,z30,z4,z90,z5]),(0,[z838,z1,z3,z4,z5,z6]),(0,[z12,z51,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z1029]),(0,[z80,z1,z2,z9,z4,z5]),(0,[z107,z108,z1,z2,z3,z4])],[(0,[z1,z2,z30,z3,z343,z5]),(0,[z12,z1,z1030,z3,z5,z6]),(0,[z1,z2,z3,z4,z1031,z5]),(0,[z1,z2,z30,z3,z882,z5]),(0,[z1,z1032,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1033,z5,z6]),(0,[z1,z2,z3,z4,z5,z133]),(0,[z1,z2,z3,z1034,z5,z6]),(0,[z1,z2,z30,z3,z4,z35]),(0,[z1,z2,z3,z4,z5,z1035]),(0,[z1,z2,z3,z1036,z5,z6]),(0,[z1,z2,z3,z4,z5,z1037]),(0,[z1,z2,z3,z23,z555,z6]),(0,[z97,z1,z3,z610,z6,z116]),(0,[z1,z1038,z3,z4,z5,z6]),(0,[z542,z89,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1039]),(1,[z1,z2,z3,z6,z817])],[(0,[z1,z2,z3,z1040,z5,z6]),(0,[z1,z2,z3,z4,z5,z1041]),(0,[z1,z3,z4,z5,z6,z1042]),(0,[z351,z1,z3,z4,z408,z5]),(0,[z1,z2,z4,z5,z6,z797]),(0,[z242,z1,z2,z3,z5,z60])],[(0,[z114,z115,z3,z4,z5,z6]),(0,[z12,z2,z3,z675,z5,z6]),(0,[z1,z2,z3,z4,z1043,z5]),(0,[z1,z2,z3,z94,z59,z5]),(0,[z1044,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z1045]),(0,[z14,z1,z1046,z3,z5,z6]),(0,[z2,z3,z32,z844,z5,z6]),(0,[z1,z2,z3,z4,z5,z1047]),(0,[z1,z2,z3,z352,z5,z6]),(0,[z1,z2,z30,z3,z275,z5]),(0,[z1048,z1,z2,z3,z5,z6])],[(0,[z80,z146,z1,z2,z3,z5]),(0,[z141,z532,z2,z90,z5,z6]),(0,[z14,z1,z2,z30,z3,z5]),(0,[z14,z653,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z69,z851]),(0,[z97,z1,z3,z4,z140,z116]),(0,[z1049,z1,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z834,z5]),(0,[z80,z762,z2,z3,z4,z5]),(0,[z1050,z1,z2,z3,z5,z6])],[(0,[z14,z2,z3,z844,z5,z6]),(0,[z1,z2,z3,z4,z5,z1051]),(0,[z1,z2,z54,z4,z106,z6])],[(0,[z80,z1,z2,z3,z83,z5]),(0,[z141,z195,z4,z90,z5,z6]),(0,[z2,z3,z4,z5,z6,z37]),(0,[z14,z1,z2,z3,z357,z5]),(0,[z1052,z1,z2,z3,z5,z6]),(0,[z542,z2,z138,z3,z4,z5]),(0,[z766,z1,z2,z3,z4,z109])],[(0,[z1,z2,z3,z1053,z5,z6]),(0,[z1,z2,z30,z3,z344,z5])],[(0,[z1,z2,z3,z4,z1054,z6]),(0,[z1,z2,z3,z207,z5,z6]),(0,[z1,z2,z138,z3,z203,z5]),(0,[z1,z2,z30,z3,z1055,z5]),(0,[z1056,z1,z2,z3,z5,z6]),(0,[z1,z2,z1057,z3,z4,z5])],[(0,[z146,z114,z115,z3,z5,z6]),(0,[z303,z1,z2,z3,z5,z6]),(0,[z12,z383,z2,z3,z5,z6]),(0,[z257,z243,z1,z3,z5,z6]),(0,[z14,z61,z1,z3,z62,z5]),(0,[z1,z2,z3,z4,z5,z1058]),(0,[z89,z1,z3,z4,z5,z72]),(0,[z1,z3,z4,z5,z72,z434]),(0,[z1,z2,z1059,z3,z4,z5])],[(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z1061,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z5,z759])]],
   [[(0,[z1,z2,z1062,z4,z5,z6]),(0,[z1,z2,z3,z1063,z5,z6]),(0,[z80,z1,z2,z4,z5,z87]),(0,[z1,z2,z53,z379,z5,z6]),(0,[z80,z351,z1,z3,z4,z5]),(0,[z1,z2,z3,z1055,z5,z6])],[(0,[z12,z1,z2,z3,z5,z156]),(0,[z1,z2,z3,z1064,z5,z6]),(0,[z80,z1,z98,z3,z4,z120]),(0,[z1,z2,z3,z4,z5,z1065])],[(0,[z1,z2,z3,z4,z5,z1066]),(0,[z1,z2,z4,z770,z5,z6]),(0,[z1,z2,z3,z519,z35,z6]),(0,[z80,z1,z2,z4,z5,z100]),(0,[z1,z2,z3,z4,z5,z1067]),(0,[z1,z1068,z3,z4,z5,z6])],[(0,[z14,z686,z2,z3,z5,z6]),(0,[z191,z1,z30,z4,z139,z5]),(0,[z80,z1,z2,z3,z94,z5]),(0,[z121,z1,z3,z95,z5,z6]),(0,[z1069,z1,z2,z3,z5,z6]),(0,[z1070,z542,z2,z3,z5,z6]),(0,[z897,z1,z2,z30,z3,z5]),(0,[z1071,z1,z2,z3,z4,z5])],[(0,[z1,z2,z1072,z3,z4,z5]),(0,[z41,z609,z2,z3,z4,z5]),(0,[z1073,z1,z2,z3,z5,z6]),(0,[z1,z398,z3,z4,z408,z5]),(0,[z1074,z1,z2,z3,z5,z6]),(0,[z89,z3,z4,z5,z6,z37]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z1,z2,z54,z4,z6,z739])],[(0,[z1,z2,z3,z4,z1076,z5]),(0,[z1,z2,z3,z1077,z5,z6]),(0,[z1078,z1,z2,z3,z4,z5]),(0,[z104,z2,z3,z4,z241,z6]),(0,[z1,z2,z30,z3,z207,z5]),(0,[z1079,z1,z2,z3,z4,z5]),(0,[z96,z1,z30,z22,z3,z5])],[(0,[z141,z2,z4,z770,z5,z6]),(0,[z1,z2,z3,z4,z5,z1080]),(0,[z1,z2,z3,z5,z6,z1081]),(0,[z41,z2,z3,z4,z5,z143]),(0,[z1,z2,z3,z1082,z5,z6]),(0,[z719,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z797])],[(0,[z1083,z1,z2,z4,z5,z6]),(0,[z12,z2,z3,z36,z5,z6]),(0,[z1084,z1,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z5,z230]),(0,[z80,z1,z2,z3,z5,z509]),(0,[z1,z2,z3,z4,z1085,z5])]],
   [[(0,[z1,z2,z4,z5,z6,z1086]),(0,[z219,z1,z2,z3,z267,z6]),(0,[z542,z80,z2,z3,z4,z5]),(0,[z1,z2,z3,z23,z81,z6])],[(0,[z1,z2,z3,z4,z5,z1087]),(0,[z1,z2,z3,z519,z5,z6]),(0,[z12,z149,z2,z3,z5,z6]),(0,[z1,z3,z4,z120,z6,z527]),(0,[z1,z2,z3,z1088,z5,z6]),(0,[z1089,z1,z2,z3,z4,z5]),(0,[z144,z1,z2,z3,z4,z592]),(0,[z80,z1,z2,z4,z530,z5])],[(0,[z1,z2,z3,z1090,z5,z6]),(0,[z1,z2,z3,z4,z1091,z5])],[(0,[z351,z1,z3,z4,z5,z6]),(0,[z96,z1,z3,z603,z5,z6]),(0,[z80,z1092,z2,z3,z4,z5]),(0,[z1,z2,z30,z703,z4,z5])],[(0,[z1,z493,z30,z3,z4,z5]),(0,[z1,z1030,z3,z4,z5,z6]),(0,[z1093,z1,z2,z3,z5,z6]),(0,[z14,z426,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z759])],[(0,[z1,z2,z3,z4,z1094,z5]),(0,[z1,z2,z3,z4,z5,z1095]),(0,[z12,z1,z195,z3,z5,z6]),(0,[z1,z2,z3,z4,z164,z35]),(0,[z1096,z1,z2,z3,z5,z6]),(0,[z31,z2,z3,z4,z6,z135]),(0,[z1,z2,z30,z3,z5,z509]),(0,[z29,z2,z3,z212,z5,z69]),(0,[z1,z2,z3,z338,z5,z6]),(0,[z97,z1,z3,z4,z6,z748]),(0,[z80,z1,z2,z3,z1097,z5]),(0,[z1,z2,z30,z3,z23,z81])],[(0,[z1,z2,z3,z4,z5,z1098]),(0,[z1099,z1,z2,z3,z5,z6]),(0,[z718,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z13,z5,z649])],[(0,[z14,z1,z2,z3,z5,z133]),(0,[z1,z2,z3,z4,z5,z1100]),(0,[z2,z3,z4,z5,z6,z1101]),(0,[z1,z2,z432,z3,z4,z74])]],
   [[(0,[z591,z1,z2,z239,z5,z6]),(0,[z12,z905,z1,z3,z5,z6]),(0,[z14,z1,z2,z3,z918,z5]),(0,[z1,z2,z1102,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1103])],[(0,[z1,z2,z3,z4,z5,z1104]),(0,[z1,z2,z3,z4,z5,z1105]),(0,[z1,z2,z3,z4,z1106,z5]),(0,[z1,z1107,z3,z4,z5,z6])],[(0,[z14,z114,z115,z3,z5,z6]),(0,[z118,z3,z4,z400,z5,z6]),(0,[z1,z3,z4,z5,z6,z1108]),(0,[z1,z2,z3,z4,z1109,z6]),(0,[z1,z2,z3,z5,z915,z6]),(0,[z1,z2,z3,z4,z1110,z5]),(0,[z1,z2,z1111,z3,z4,z5]),(0,[z61,z1,z3,z4,z645,z5]),(0,[z1,z2,z3,z5,z6,z749]),(0,[z82,z1,z2,z3,z5,z60])],[(0,[z1,z2,z3,z4,z5,z1112]),(0,[z1,z916,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z812,z5])],[(0,[z112,z1,z127,z3,z5,z6]),(0,[z12,z484,z2,z3,z5,z6]),(0,[z1,z933,z3,z4,z5,z6]),(0,[z51,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z81,z170,z6])],[(0,[z12,z41,z2,z3,z5,z143]),(0,[z80,z12,z1,z2,z30,z5]),(0,[z1,z2,z3,z1113,z5,z6]),(0,[z1,z2,z3,z4,z1114,z6])],[(0,[z1115,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1116,z5]),(0,[z12,z204,z2,z3,z5,z6]),(0,[z185,z1,z2,z3,z5,z60])],[(0,[z56,z1,z195,z3,z4,z5]),(0,[z1056,z1,z2,z30,z3,z5]),(0,[z1,z2,z30,z3,z874,z5])]],
   [[(0,[z1,z2,z3,z869,z5,z6]),(0,[z82,z1,z2,z3,z5,z260]),(0,[z51,z14,z1,z2,z3,z5]),(0,[z14,z2,z3,z586,z5,z6])],[(0,[z1,z1117,z3,z4,z5,z6]),(0,[z104,z2,z30,z3,z4,z36]),(0,[z1,z1118,z3,z4,z5,z6]),(0,[z1,z398,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1119])],[(0,[z1,z2,z1120,z3,z4,z5]),(0,[z56,z1,z2,z3,z519,z5]),(0,[z12,z1,z2,z3,z5,z423]),(0,[z14,z1,z2,z3,z109,z130]),(0,[z1,z2,z3,z338,z5,z140]),(0,[z1,z2,z1121,z3,z4,z5])],[(0,[z118,z798,z3,z4,z5,z6]),(0,[z1,z2,z3,z940,z5,z6]),(0,[z1,z2,z3,z5,z1122,z6]),(0,[z1,z1046,z3,z4,z5,z6]),(0,[z1123,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z715,z5,z6]),(0,[z80,z1,z898,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1124])],[(0,[z746,z1,z2,z3,z4,z5]),(0,[z14,z1,z2,z3,z5,z1066]),(0,[z1,z2,z3,z4,z5,z1125]),(0,[z121,z1,z30,z3,z95,z5]),(0,[z105,z1,z2,z352,z6,z38])],[(0,[z141,z282,z2,z4,z90,z6]),(0,[z542,z2,z30,z3,z4,z5]),(0,[z2,z3,z275,z5,z6,z37]),(0,[z80,z1007,z2,z3,z4,z5])],[(0,[z141,z2,z519,z90,z5,z6]),(0,[z80,z532,z1,z2,z3,z5]),(0,[z1126,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z5,z240]),(0,[z1,z2,z3,z4,z5,z968]),(0,[z12,z1,z2,z3,z408,z5]),(0,[z29,z2,z3,z4,z5,z69]),(0,[z783,z2,z3,z4,z5,z6]),(0,[z80,z121,z1,z3,z95,z5]),(0,[z80,z1,z2,z525,z4,z5])],[(0,[z1127,z1,z2,z3,z4,z5]),(0,[z442,z1,z22,z3,z5,z6]),(0,[z2,z3,z4,z6,z827,z135]),(0,[z1,z2,z4,z5,z6,z1128]),(0,[z191,z1,z341,z4,z5,z6]),(0,[z528,z1,z2,z3,z6,z235]),(0,[z1,z2,z3,z1097,z5,z6]),(0,[z1,z2,z30,z3,z203,z5])]],
   [[(0,[z80,z114,z115,z3,z4,z5]),(0,[z2,z103,z4,z770,z5,z6]),(0,[z2,z138,z3,z4,z5,z37]),(0,[z48,z1,z2,z30,z4,z5])],[(0,[z282,z80,z1,z2,z3,z4]),(0,[z96,z1,z3,z715,z5,z6]),(0,[z1,z2,z3,z4,z5,z162]),(0,[z1,z2,z3,z275,z5,z72])],[(0,[z1,z3,z4,z5,z6,z434]),(0,[z1,z2,z3,z4,z74,z130])],[(0,[z1,z2,z3,z5,z6,z1129]),(0,[z31,z2,z3,z4,z391,z6]),(0,[z1,z2,z3,z4,z5,z1130]),(0,[z1,z2,z3,z203,z5,z6]),(0,[z889,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z4,z5,z678])],[(0,[z1,z493,z3,z4,z164,z5])],[(0,[z114,z115,z30,z3,z4,z5]),(0,[z1,z2,z3,z1131,z5,z6]),(0,[z12,z340,z2,z3,z5,z6]),(0,[z1070,z1,z2,z3,z5,z6]),(0,[z1132,z1,z2,z3,z5,z6]),(1,[z1,z3,z715,z5,z6]),(0,[z1,z2,z3,z4,z5,z1133]),(0,[z1134,z1,z3,z4,z5,z6]),(0,[z89,z1,z3,z275,z5,z6]),(0,[z1,z2,z3,z4,z5,z1135])],[(0,[z1,z2,z3,z5,z6,z1136]),(0,[z105,z14,z1,z2,z6,z38]),(0,[z1,z311,z22,z3,z5,z6]),(0,[z80,z97,z1,z3,z4,z116]),(0,[z1137,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1138]),(0,[z1,z2,z3,z5,z6,z1139]),(0,[z14,z1,z98,z3,z120,z6]),(0,[z107,z108,z14,z1,z2,z3]),(0,[z1,z2,z3,z941,z5,z6]),(0,[z1,z3,z203,z5,z6,z434]),(0,[z1096,z1,z2,z30,z3,z5]),(0,[z1,z2,z3,z6,z817,z235]),(0,[z1,z3,z4,z5,z6,z1140])]],
   [[(0,[z141,z12,z2,z90,z5,z6]),(0,[z1,z2,z3,z23,z110,z6]),(0,[z1141,z1,z3,z4,z5,z6])],[(0,[z80,z12,z609,z2,z3,z5]),(0,[z1,z2,z53,z239,z5,z6]),(0,[z1092,z2,z3,z4,z5,z6])],[(0,[z1142,z1,z2,z3,z5,z6]),(0,[z532,z1,z2,z3,z164,z5]),(0,[z1,z1143,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z5,z788]),(0,[z14,z1,z2,z3,z5,z967]),(0,[z1,z2,z3,z449,z5,z6]),(0,[z1144,z1,z2,z3,z4,z5]),(0,[z18,z1,z3,z4,z5,z15]),(0,[z150,z1,z2,z3,z126,z5])],[(0,[z1,z2,z3,z1145,z5,z6]),(0,[z1,z2,z3,z4,z5,z1146]),(0,[z1,z2,z30,z3,z610,z5]),(0,[z1,z2,z3,z4,z1147,z5])],[(0,[z12,z0,z2,z103,z5,z6]),(0,[z1,z2,z3,z1148,z5,z6]),(0,[z1,z2,z3,z1149,z5,z6]),(0,[z1,z2,z3,z1150,z5,z6])],[(0,[z14,z1,z2,z3,z5,z1112]),(0,[z1,z2,z3,z1151,z5,z6]),(0,[z1152,z1,z2,z3,z4,z5]),(0,[z158,z117,z1,z2,z408,z5])],[(0,[z1,z2,z30,z3,z134,z5]),(0,[z31,z12,z2,z3,z36,z6]),(0,[z561,z1,z2,z3,z5,z649]),(0,[z18,z14,z1,z3,z5,z15]),(0,[z14,z2,z3,z5,z6,z404]),(0,[z1,z2,z3,z4,z665,z130]),(0,[z1,z3,z4,z5,z764,z15]),(0,[z766,z1,z2,z3,z4,z130])],[(0,[z97,z1,z3,z4,z6,z116]),(0,[z1,z2,z4,z5,z1153,z6])]],
   [[(0,[z31,z12,z2,z54,z3,z6]),(0,[z2,z3,z4,z5,z6,z827]),(0,[z80,z1,z2,z4,z5,z693]),(0,[z191,z1,z3,z344,z5,z6]),(0,[z1,z2,z3,z5,z6,z1154]),(0,[z1155,z2,z3,z4,z5,z6]),(0,[z719,z1,z2,z3,z5,z6]),(0,[z1,z1156,z3,z4,z5,z6])],[(0,[z1,z2,z1157,z3,z5,z6]),(0,[z56,z1,z493,z3,z4,z5]),(0,[z12,z104,z2,z3,z36,z6]),(0,[z80,z1,z2,z438,z4,z5]),(0,[z1,z2,z3,z1158,z5,z6]),(0,[z1159,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z928,z5])],[(0,[z1,z2,z3,z1160,z5,z6]),(0,[z80,z1,z2,z3,z4,z35]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z1,z2,z3,z167,z5,z6]),(0,[z2,z3,z4,z5,z6,z1161]),(0,[z1162,z2,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1163,z6]),(0,[z1,z2,z3,z4,z5,z858]),(0,[z97,z14,z1,z3,z6,z116]),(0,[z1164,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z610,z5,z240]),(0,[z1,z2,z30,z53,z49,z5]),(0,[z518,z2,z3,z4,z362,z5])],[(0,[z1,z2,z3,z4,z5,z1165]),(0,[z1166,z2,z3,z4,z5,z6])],[(0,[z107,z12,z108,z1,z2,z3]),(0,[z1,z2,z30,z565,z4,z5]),(0,[z1167,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1168]),(0,[z1,z1169,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1170,z5]),(0,[z1,z1171,z3,z4,z5,z6]),(0,[z380,z1,z2,z3,z632,z6]),(0,[z1,z2,z3,z1172,z5,z6]),(0,[z1173,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1174,z5,z6]),(0,[z1175,z1,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z35,z6]),(0,[z14,z1,z2,z3,z5,z296]),(0,[z1,z3,z4,z5,z6,z1176])],[(0,[z1,z2,z3,z5,z6,z1177]),(0,[z12,z1,z2,z138,z3,z5]),(0,[z80,z1,z2,z3,z344,z5]),(0,[z1,z444,z3,z4,z5,z15]),(0,[z351,z1,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1178]),(0,[z1179,z1,z2,z3,z5,z6])],[(0,[z368,z2,z3,z36,z5,z6]),(0,[z31,z12,z2,z30,z3,z5]),(0,[z12,z356,z2,z3,z5,z6]),(0,[z1180,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1181,z4,z5,z6]),(0,[z1,z2,z3,z1182,z5,z6]),(0,[z1,z2,z3,z338,z5,z240]),(0,[z155,z1,z2,z3,z6,z817])],[(0,[z1,z3,z4,z5,z6,z1183]),(0,[z12,z2,z3,z241,z5,z6]),(0,[z31,z303,z2,z3,z5,z6])],[(0,[z80,z65,z1,z2,z3,z5]),(0,[z56,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z5,z125]),(0,[z1184,z1,z2,z3,z5,z6]),(0,[z80,z14,z1,z2,z5,z26]),(0,[z1185,z1,z2,z3,z4,z5])],[(0,[z65,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z5,z1186]),(0,[z80,z1,z2,z3,z5,z57]),(0,[z1,z2,z30,z4,z234,z5]),(0,[z2,z3,z4,z5,z6,z1187]),(0,[z1,z2,z3,z4,z5,z72]),(0,[z1,z2,z3,z1188,z5,z6])],[(0,[z1189,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1190]),(0,[z1191,z2,z3,z4,z5,z6])]],
   [[(0,[z12,z1,z2,z3,z5,z140]),(0,[z1192,z2,z3,z4,z5,z6]),(0,[z1193,z2,z3,z4,z5,z6]),(0,[z1194,z1,z2,z3,z5,z6]),(0,[z80,z948,z1,z2,z3,z5]),(0,[z107,z1,z2,z3,z4,z421])],[(0,[z532,z1,z2,z30,z3,z5]),(0,[z12,z448,z2,z3,z5,z6]),(0,[z1195,z1,z2,z3,z5,z6]),(0,[z1196,z1,z2,z3,z5,z6]),(0,[z1,z398,z3,z4,z5,z230]),(0,[z1,z2,z3,z1197,z5,z6])],[(0,[z80,z1,z2,z3,z207,z5]),(0,[z89,z1,z3,z4,z5,z6]),(0,[z158,z117,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z739])],[(0,[z1,z3,z4,z731,z5,z6]),(0,[z1,z3,z4,z5,z6,z748])],[(0,[z12,z224,z2,z3,z5,z6]),(0,[z1,z2,z30,z3,z5,z57]),(0,[z1,z3,z275,z5,z6,z434]),(0,[z1,z2,z30,z4,z5,z797])],[(0,[z282,z1,z2,z30,z3,z4])],[(0,[z1198,z1,z2,z3,z4,z5]),(0,[z80,z1,z2,z690,z4,z5]),(0,[z245,z1,z2,z54,z4,z106]),(0,[z1199,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z1200,z6]),(0,[z523,z14,z2,z3,z5,z6]),(0,[z31,z642,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z6,z1201]),(0,[z29,z2,z3,z4,z5,z851]),(0,[z1,z2,z1202,z3,z4,z5]),(0,[z1,z398,z30,z3,z4,z5]),(0,[z1,z1203,z3,z4,z5,z6]),(0,[z105,z1,z2,z203,z6,z38]),(0,[z1,z138,z3,z4,z5,z434])]],
   [[(0,[z1,z2,z3,z5,z6,z1204]),(0,[z14,z1,z3,z5,z6,z434]),(0,[z96,z1,z147,z3,z5,z6]),(0,[z1,z2,z3,z610,z5,z6]),(0,[z2,z3,z4,z5,z1205,z6]),(0,[z1,z2,z4,z5,z6,z1206]),(0,[z245,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z5,z6,z509]),(0,[z14,z1,z2,z30,z5,z25]),(0,[z1,z2,z4,z5,z6,z1207])],[(0,[z1,z2,z3,z4,z5,z1208]),(0,[z1,z2,z30,z3,z519,z5]),(0,[z1,z2,z3,z4,z5,z1186]),(0,[z1,z2,z3,z344,z59,z5]),(0,[z192,z1,z3,z95,z5,z6]),(0,[z1209,z1,z2,z3,z5,z6]),(0,[z80,z1,z2,z3,z23,z81]),(0,[z1,z2,z3,z5,z6,z1210]),(0,[z155,z16,z2,z3,z6,z235])],[(0,[z1,z655,z3,z95,z5,z6]),(0,[z1,z3,z4,z120,z6,z748]),(0,[z1211,z1,z2,z3,z5,z6]),(1,[z1,z2,z4,z6,z739])],[(0,[z1,z2,z4,z5,z6,z1212]),(0,[z1,z1213,z3,z4,z5,z6]),(0,[z245,z14,z1,z2,z3,z5]),(0,[z1,z119,z3,z610,z5,z6])],[(0,[z12,z1,z2,z30,z3,z5]),(0,[z14,z2,z30,z3,z32,z5]),(0,[z1,z2,z3,z4,z5,z1214]),(0,[z451,z1,z43,z3,z4,z5])],[(0,[z1,z1215,z2,z3,z4,z5]),(0,[z12,z14,z2,z3,z5,z6]),(0,[z12,z2,z3,z844,z5,z6]),(0,[z97,z1,z3,z4,z240,z116]),(0,[z80,z1,z2,z403,z4,z5]),(0,[z89,z1,z138,z3,z4,z5]),(0,[z155,z16,z2,z3,z5,z6])],[(0,[z1,z2,z3,z519,z164,z5]),(0,[z282,z532,z1,z2,z3,z6]),(0,[z12,z298,z2,z3,z5,z6]),(0,[z14,z1,z2,z3,z59,z5]),(0,[z1,z2,z3,z81,z6,z817])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 520).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1040).take 299) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1339)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [520, 520, 299] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 104).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 207).take 49).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [104, 103, 49] = true :=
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

end PEqualNP.Outside.L_meta_84935

theorem PEqualNP.Outside.L_meta_84935 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84935.solve