import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86589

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
  Nat.testBit (4008241288 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x070d0d6c586e1b40#64 ++ 0x08070d0d6c586e1b#64 ++ 0x0f1f1ffcf8fe3fbb#64 ++ 0xbd0f1f1ffcf8fe3f#64 : BitVec 256),
   (0x706262b52b16c520#64 ++ 0x10706262b52b16c5#64 ++ 0xf0e3e3ff3f1fc7dd#64 ++ 0xfef0e3e3ff3f1fc7#64 : BitVec 256),
   (0x00b4b4e28da36810#64 ++ 0x4700b4b4e28da368#64 ++ 0x00fcfce3cfe3f8ee#64 ++ 0xdf00fcfce3cfe3f8#64 : BitVec 256),
   (0xbb00db03f001b608#64 ++ 0xa7bb00db03f001b6#64 ++ 0xff00ff03f003ff0f#64 ++ 0xefff00ff03f003ff#64 : BitVec 256),
   (0xdddb0003f6d80005#64 ++ 0x23dddb0003f6d800#64 ++ 0xffff0003fffc00f0#64 ++ 0xf7ffff0003fffc00#64 : BitVec 256),
   (0xeeffffd800000003#64 ++ 0xdbeeffffd8000000#64 ++ 0xfffffffc00000000#64 ++ 0xfbfffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [8, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0094944284a12810 0x470094944284a128 0x001c1c00c0e03822 0x01001c1c00c0e038

def z1 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z2 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z3 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z4 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z5 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z6 : W := mkw 0xee6b6b9800000003 0x98ee6b6b98000000 0xffe3e3fc00000000 0xfaffe3e3fc000000

def z7 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z8 : W := mkw 0xeefffffa8da36813 0xdfeefffffa8da368 0xffffffffcfe3f8ee 0xffffffffffcfe3f8

def z9 : W := mkw 0xb900d203f001a408 0xa7b900d203f001a4 0xff00e003f001c004 0xe7ff00e003f001c0

def z10 : W := mkw 0xecfbf29000000003 0xd3ecfbf290000000 0xffffe00000000000 0xf3ffffe000000000

def z11 : W := mkw 0x8b009902d0013208 0xa78b009902d00132 0x0f001c00c0003802 0x010f001c00c00038

def z12 : W := mkw 0xfb62fbb7fb17f728 0xb7fb62fbb7fb17f7 0xffe3ffffff1fffdf 0xffffe3ffffff1fff

def z13 : W := mkw 0x049d044800000003 0x48049d0448000000 0x001c000000000000 0x00001c0000000000

def z14 : W := mkw 0x74fb62b52fdec525 0x1074fb62b52fdec5 0xf0ffe3ff3fffc7fd 0xfef0ffe3ff3fffc7

def z15 : W := mkw 0xffffffdbf001b60b 0xffffffffdbf001b6 0xfffffffff003ff0f 0xfffffffffff003ff

def z16 : W := mkw 0xdddb0023fffb6815 0x27dddb0023fffb68 0xffff0003fffff8fe 0xf7ffff0003fffff8

def z17 : W := mkw 0x0000002408060100 0x0000000024080601 0x000303fc381e0799 0xbc000303fc381e07

def z18 : W := mkw 0x776f6ffd7b7edf60 0x18776f6ffd7b7edf 0xffffffffffffffff 0xffffffffffffffff

def z19 : W := mkw 0x44db000006d80005 0x0044db000006d800 0x00ff00000ffc00f0 0x1000ff00000ffc00

def z20 : W := mkw 0xccdb000000000001 0x03ccdb0000000000 0xffff000000000000 0xf3ffff0000000000

def z21 : W := mkw 0xf8f2f293a001a40b 0xf7f8f2f293a001a4 0xf0e0e0030001c004 0x42f0e0e0030001c0

def z22 : W := mkw 0xffffffdbf6d80007 0xfbffffffdbf6d800 0xfffffffffffc00f0 0xfffffffffffffc00

def z23 : W := mkw 0x7042421522148520 0x1070424215221485 0xf003031c301c0711 0x20f003031c301c07

def z24 : W := mkw 0x0200090000000000 0x0002000900000000 0x0f001f0000000000 0xa90f001f00000000

def z25 : W := mkw 0x0300090050001200 0x0003000900500012 0x0f001f00f0023f0b 0xad0f001f00f0023f

def z26 : W := mkw 0xbf0ddf6ff86fbf48 0xafbf0ddf6ff86fbf 0xff1ffffff8ffffbf 0xffff1ffffff8ffff

def z27 : W := mkw 0xae9ddf4800000003 0xcbae9ddf48000000 0xff1cff0000000000 0xebff1cff00000000

def z28 : W := mkw 0x3000420120008400 0x0030004201200084 0xf000e3033003c70d 0xeef000e3033003c7

def z29 : W := mkw 0x01000024586e1b40 0x0001000024586e1b 0x00000000f8fe3fbb 0x0400000000f8fe3f

def z30 : W := mkw 0x100000252b16c520 0x00100000252b16c5 0x000000033f1fc7dd 0x04000000033f1fc7

def z31 : W := mkw 0x100000252b16c520 0x00100000252b16c5 0x000303ff3f1fc7dd 0xbc000303ff3f1fc7

def z32 : W := mkw 0x0024b4e289236810 0x470024b4e2892368 0x0000fce3c003f80e 0xcf0000fce3c003f8

def z33 : W := mkw 0xeefffff809236813 0xdfeefffff8092368 0xfffffffc0003f80e 0xfbfffffffc0003f8

def z34 : W := mkw 0xb800d203a001a408 0xa7b800d203a001a4 0xf000e0030001c004 0x42f000e0030001c0

def z35 : W := mkw 0x8f9d0d6edcee1b45 0x2b8f9d0d6edcee1b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z36 : W := mkw 0x8b009902d0013208 0xa78b009902d00132 0x0f00fc03c003f80e 0xcf0f00fc03c003f8

def z37 : W := mkw 0xffffffd972580007 0xfbffffffd9725800 0xfffffffc301c0010 0xfbfffffffc301c00

def z38 : W := mkw 0xdcdb0003a6d80005 0x23dcdb0003a6d800 0xf0ff00030ffc00f0 0x52f0ff00030ffc00

def z39 : W := mkw 0x0709092c584e1340 0x080709092c584e13 0x0f0303fc381e0799 0xbc0f0303fc381e07

def z40 : W := mkw 0xeaf6ffd800000003 0xdbeaf6ffd8000000 0xf0e0fffc00000000 0x4af0e0fffc000000

def z41 : W := mkw 0xdfdf0d6ffefe1b45 0x2bdfdf0d6ffefe1b 0xffff1ffffffe3ffb 0xffffff1ffffffe3f

def z42 : W := mkw 0x2200db000001b608 0x842200db000001b6 0x0000ff000003ff0f 0x080000ff000003ff

def z43 : W := mkw 0xccff24d800000003 0x5bccff24d8000000 0xffff00fc00000000 0xf3ffff00fc000000

def z44 : W := mkw 0x070d0d4850480000 0x08070d0d48504800 0x0f1f1ffcf8fc00b0 0xbd0f1f1ffcf8fc00

def z45 : W := mkw 0x70f6f6f7afb7ed30 0x5770f6f6f7afb7ed 0xf0ffffffffffffff 0xfff0ffffffffffff

def z46 : W := mkw 0x40f624f40fb64930 0x5040f624f40fb649 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z47 : W := mkw 0xeeffffda80012003 0xdfeeffffda800120 0xffffffffc003f80e 0xffffffffffc003f8

def z48 : W := mkw 0xbbb4ffe3fda3fe18 0xe7bbb4ffe3fda3fe 0xfffcffe3ffe3ffef 0xfffffcffe3ffe3ff

def z49 : W := mkw 0x8d9d9442d4e92815 0x678d9d9442d4e928 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z50 : W := mkw 0x8f9d0d4ad4e81a45 0x2b8f9d0d4ad4e81a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z51 : W := mkw 0xffffffffffdec527 0xfbffffffffffdec5 0xffffffffffffc7fd 0xffffffffffffffc7

def z52 : W := mkw 0x8dbdb4e2ddeb6815 0x678dbdb4e2ddeb68 0x0ffcfce3cfe3f8ee 0xdf0ffcfce3cfe3f8

def z53 : W := mkw 0x02040d4800000000 0x0802040d48000000 0x00001ffc00000000 0x0800001ffc000000

def z54 : W := mkw 0xaa24ffd800000002 0xdbaa24ffd8000000 0xff00fffc00000000 0xebff00fffc000000

def z55 : W := mkw 0x6062629000000000 0x1060626290000000 0xf0e3e3fc00000000 0xfaf0e3e3fc000000

def z56 : W := mkw 0xee4b4b1800000003 0x98ee4b4b18000000 0xff03031c00000000 0x20ff03031c000000

def z57 : W := mkw 0x040d044800000000 0x08040d0448000000 0x001f00fc00000000 0x10001f00fc000000

def z58 : W := mkw 0x0024b4e009236810 0x440024b4e0092368 0x00e0fce30f03f8ce 0xde00e0fce30f03f8

def z59 : W := mkw 0xccdb000006d80005 0x03ccdb000006d800 0xffff00000ffc00f0 0xf3ffff00000ffc00

def z60 : W := mkw 0xea62fb9000000000 0x93ea62fb90000000 0xffe3fffc00000000 0xfbffe3fffc000000

def z61 : W := mkw 0xeeffffd806d80007 0xdbeeffffd806d800 0xfffffffc0ffc00f0 0xfbfffffffc0ffc00

def z62 : W := mkw 0x0024b4e009236810 0x440024b4e0092368 0x0000fce00003f80e 0x080000fce00003f8

def z63 : W := mkw 0x506220a12b124000 0x00506220a12b1240 0xf0e3e0e33f1fc0dc 0xfef0e3e0e33f1fc0

def z64 : W := mkw 0x44df046c0efe0945 0x0844df046c0efe09 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z65 : W := mkw 0xcedf0d4800000001 0x0bcedf0d48000000 0xffff1ffc00000000 0xfbffff1ffc000000

def z66 : W := mkw 0x202062b40906c520 0x10202062b40906c5 0x0000e3fc0003c70d 0x080000e3fc0003c7

def z67 : W := mkw 0xcddb0002d4c80005 0x23cddb0002d4c800 0xffff0000c0e00020 0xf3ffff0000c0e000

def z68 : W := mkw 0x99000003f6d80004 0x2399000003f6d800 0xff000003fffc00f0 0xe7ff000003fffc00

def z69 : W := mkw 0x0090000284800000 0x0300900002848000 0x00fc0003cfe000e0 0xd700fc0003cfe000

def z70 : W := mkw 0xbb00db017001b608 0xa4bb00db017001b6 0xff00ff003003ff0f 0x28ff00ff003003ff

def z71 : W := mkw 0x15090003f6d80004 0x2015090003f6d800 0x0f1f0003fffc00f0 0xb50f1f0003fffc00

def z72 : W := mkw 0x0004944000212810 0x4400049440002128 0x00001c0000003802 0x0000001c00000038

def z73 : W := mkw 0xffdb4b03f6d8960d 0xa3ffdb4b03f6d896 0xffff0303fffc07f1 0xf7ffff0303fffc07

def z74 : W := mkw 0x44ff24e00ffa4815 0x4044ff24e00ffa48 0x00ff00e00ffc00f0 0x1000ff00e00ffc00

def z75 : W := mkw 0xeffffffc586e1b43 0xdbeffffffc586e1b 0xfffffffcf8fe3fbb 0xfffffffffcf8fe3f

def z76 : W := mkw 0xdd4b000172580005 0x20dd4b0001725800 0xff030000301c0010 0x20ff030000301c00

def z77 : W := mkw 0xddffb4e3fffb6815 0x67ddffb4e3fffb68 0xfffffce3fffff8fe 0xfffffffce3fffff8

def z78 : W := mkw 0x11000027fefe1b44 0x2011000027fefe1b 0x00000003fffe3ffb 0x0400000003fffe3f

def z79 : W := mkw 0x574f0d6d7a7e1b40 0x08574f0d6d7a7e1b 0xffff1ffffffe3ffb 0xffffff1ffffffe3f

def z80 : W := mkw 0xaebdffd800000003 0xdbaebdffd8000000 0x0f1cfffc00000000 0x090f1cfffc000000

def z81 : W := mkw 0xffdbdb03f6d9b60d 0xa7ffdbdb03f6d9b6 0xffffff03ffffffff 0xffffffff03ffffff

def z82 : W := mkw 0x270ddf6c586fbf48 0x8c270ddf6c586fbf 0x0f1ffffcf8ffffbf 0xbd0f1ffffcf8ffff

def z83 : W := mkw 0x0300090050001200 0x0003000900500012 0x0f00030030000701 0x200f000300300007

def z84 : W := mkw 0x000000228da36810 0x04000000228da368 0x00000003cfe3f8ee 0x0400000003cfe3f8

def z85 : W := mkw 0x73626bb57b16d720 0x1073626bb57b16d7 0xffe3ffffff1fffdf 0xffffe3ffffff1fff

def z86 : W := mkw 0x05bdb4e2ddeb6810 0x4705bdb4e2ddeb68 0x0ffffce3fffff8fe 0xff0ffffce3fffff8

def z87 : W := mkw 0x746f66fd2b7ecd60 0x18746f66fd2b7ecd 0xf0ffe3ff3fffc7fd 0xfef0ffe3ff3fffc7

def z88 : W := mkw 0x060d0d4800000000 0x08060d0d48000000 0x0f1f1ffc00000000 0xb90f1f1ffc000000

def z89 : W := mkw 0x02049d4800000002 0xc802049d48000000 0x00001c0000000000 0x0000001c00000000

def z90 : W := mkw 0xdddf0463fefa0805 0x23dddf0463fefa08 0xffff1ce3fffe38fa 0xffffff1ce3fffe38

def z91 : W := mkw 0x8e09090800000003 0x888e090908000000 0x0f00000000000000 0x000f000000000000

def z92 : W := mkw 0xdfdf0d4bf6f81a45 0x2bdfdf0d4bf6f81a 0xffff1c03fffc38f2 0xf7ffff1c03fffc38

def z93 : W := mkw 0x7262fbb52b17f728 0x947262fbb52b17f7 0xf0e3ffff3f1fffdf 0xfef0e3ffff3f1fff

def z94 : W := mkw 0x8b00090050001208 0xa08b000900500012 0x0f00000000000000 0x000f000000000000

def z95 : W := mkw 0xefffffd850480003 0xdbefffffd8504800 0xfffffffcf8fc00b0 0xfffffffffcf8fc00

def z96 : W := mkw 0x02b4bdee8da77b50 0x4f02b4bdee8da77b 0x00fcffffcfe3ffef 0xdf00fcffffcfe3ff

def z97 : W := mkw 0xff4b4b017258960d 0xa0ff4b4b01725896 0xff030300301c0711 0x20ff030300301c07

def z98 : W := mkw 0x2224ffd800000002 0xd82224ffd8000000 0x0000fffc00000000 0x080000fffc000000

def z99 : W := mkw 0xdddb000176d80005 0x20dddb000176d800 0xffff00003ffc00f0 0x30ffff00003ffc00

def z100 : W := mkw 0x7062629122100000 0x1070626291221000 0xf0e3e3ff3f1c00d0 0xfef0e3e3ff3f1c00

def z101 : W := mkw 0x0090000000000000 0x0300900000000000 0x00fc000000000000 0xd300fc0000000000

def z102 : W := mkw 0xffff6ffffffedf65 0x3bffff6ffffffedf 0xffffffffffffffff 0xffffffffffffffff

def z103 : W := mkw 0x554b000172580000 0x00554b0001725800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z104 : W := mkw 0x8890900000000003 0xc388909000000000 0x0000000000000000 0x0000000000000000

def z105 : W := mkw 0x01000002d4c80004 0x2001000002d4c800 0x00000000c0e00020 0x0000000000c0e000

def z106 : W := mkw 0x8f9d9d6c586e1b43 0xcb8f9d9d6c586e1b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z107 : W := mkw 0x0000000284800000 0x0000000002848000 0x00000003cfe000e0 0x0400000003cfe000

def z108 : W := mkw 0x202062b40906c520 0x10202062b40906c5 0x00e0e3ff0f03c7cd 0xde00e0e3ff0f03c7

def z109 : W := mkw 0x5042000122100000 0x0050420001221000 0xf0e300033f1c00d0 0xf6f0e300033f1c00

def z110 : W := mkw 0xfdfb62b7ffdec525 0x33fdfb62b7ffdec5 0xffffe3ffffffc7fd 0xffffffe3ffffffc7

def z111 : W := mkw 0xff6ffffffb7fff68 0xbfff6ffffffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z112 : W := mkw 0x8f0d9d6ed86f3b48 0xaf8f0d9d6ed86f3b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z113 : W := mkw 0x11000003f001b608 0x2411000003f001b6 0x00000003f003ff0f 0x0400000003f003ff

def z114 : W := mkw 0x44ff24d800000003 0x5844ff24d8000000 0x00ff00fc00000000 0x1000ff00fc000000

def z115 : W := mkw 0x00b424c000000000 0x4000b424c0000000 0x00fc00e000000000 0x1000fc00e0000000

def z116 : W := mkw 0xfd6b62b57b5ec525 0x30fd6b62b57b5ec5 0xffe3e3ff3f1fc7dd 0xfeffe3e3ff3f1fc7

def z117 : W := mkw 0x44ff24f80da24813 0x5844ff24f80da248 0x00ff00fc0fe000e0 0x1000ff00fc0fe000

def z118 : W := mkw 0x002424e009224800 0x00002424e0092248 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z119 : W := mkw 0xbb004b0170009608 0xa0bb004b01700096 0xff001f00f0023f0b 0xadff001f00f0023f

def z120 : W := mkw 0xdd4b000172580005 0x20dd4b0001725800 0xff1f0000f8fc00b0 0xb5ff1f0000f8fc00

def z121 : W := mkw 0x00b4b4c284800000 0x4300b4b4c2848000 0x00fcfce3cfe000e0 0xdf00fcfce3cfe000

def z122 : W := mkw 0xfffffffbfffb6817 0xfffffffffbfffb68 0xfffffffffffff8fe 0xfffffffffffffff8

def z123 : W := mkw 0x00b424e28da24810 0x4300b424e28da248 0x00fc00e3cfe000e0 0xd700fc00e3cfe000

def z124 : W := mkw 0x2224fff809236812 0xdc2224fff8092368 0x0000fffc0003f80e 0x080000fffc0003f8

def z125 : W := mkw 0x8f0d9d4ad0693a48 0xaf8f0d9d4ad0693a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z126 : W := mkw 0xe8f2f29000000003 0xd3e8f2f290000000 0xf0e0e00000000000 0x42f0e0e000000000

def z127 : W := mkw 0xdddb0027fefe1b45 0x23dddb0027fefe1b 0xffff0003fffe3ffb 0xf7ffff0003fffe3f

def z128 : W := mkw 0x8f9d9d4ad4c80007 0xeb8f9d9d4ad4c800 0x0f1c1c00c0e00020 0x010f1c1c00c0e000

def z129 : W := mkw 0xbbb4ffc3f001b608 0xe7bbb4ffc3f001b6 0xfffcffe3f003ff0f 0xfffffcffe3f003ff

def z130 : W := mkw 0x0000900280012000 0x0700009002800120 0x0000fc03c003f80e 0xcf0000fc03c003f8

def z131 : W := mkw 0x00b4b4c285a16810 0x4700b4b4c285a168 0x00fcfc03c7e1f866 0x4300fcfc03c7e1f8

def z132 : W := mkw 0x272d6ffc596edf60 0x18272d6ffc596edf 0x0f1ffffcf8ffffbf 0xbd0f1ffffcf8ffff

def z133 : W := mkw 0x70f666f52fb6cd30 0x5070f666f52fb6cd 0xf0ffe3ff3fffc7fd 0xfef0ffe3ff3fffc7

def z134 : W := mkw 0x07bdbdec586e1b40 0x4b07bdbdec586e1b 0x0ffffffcf8fe3fbb 0xff0ffffffcf8fe3f

def z135 : W := mkw 0xba00db03a001a408 0xa7ba00db03a001a4 0xff00ff030001c004 0xebff00ff030001c0

def z136 : W := mkw 0x8a00990000000000 0x838a009900000000 0x0f001c0000000000 0x010f001c00000000

def z137 : W := mkw 0x1000000122100000 0x0010000001221000 0x000000033f1c00d0 0x04000000033f1c00

def z138 : W := mkw 0x00b0b08285816010 0x4700b0b082858160 0x00e0e0030701c044 0x4200e0e0030701c0

def z139 : W := mkw 0x07bdbdeeddef7b50 0x4f07bdbdeeddef7b 0x0fffffffffffffff 0xff0fffffffffffff

def z140 : W := mkw 0xbb04df6ff827bf48 0xafbb04df6ff827bf 0xff00fffff003ff0f 0xefff00fffff003ff

def z141 : W := mkw 0x606262b40b164120 0x10606262b40b1641 0xf0e3e3fc0f1c00d0 0xfaf0e3e3fc0f1c00

def z142 : W := mkw 0xbb00db03f6d9b60c 0xa7bb00db03f6d9b6 0xff00ff03ffffffff 0xefff00ff03ffffff

def z143 : W := mkw 0x0004046408260900 0x0000040464082609 0x001f1ffcf8fe3fbb 0xbd001f1ffcf8fe3f

def z144 : W := mkw 0x99000003f0000000 0x2399000003f00000 0xff000003f0000000 0xe7ff000003f00000

def z145 : W := mkw 0x666f6fd800000000 0x18666f6fd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z146 : W := mkw 0xef4b4b1c504c1343 0x98ef4b4b1c504c13 0xff03031c301c0711 0x20ff03031c301c07

def z147 : W := mkw 0x1000000120000000 0x0010000001200000 0xf000000330000000 0xe6f0000003300000

def z148 : W := mkw 0x0004046008220800 0x0000040460082208 0x001c1ce0c8e238aa 0x9d001c1ce0c8e238

def z149 : W := mkw 0x706262b12b12c420 0x10706262b12b12c4 0xf0e0e0e30f03c0cc 0xdef0e0e0e30f03c0

def z150 : W := mkw 0xeeffffda84800003 0xdbeeffffda848000 0xffffffffcfe000e0 0xffffffffffcfe000

def z151 : W := mkw 0x33004b0170009600 0x0033004b01700096 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z152 : W := mkw 0x040d046c086e0940 0x08040d046c086e09 0x001f00fc08fc00b0 0x10001f00fc08fc00

def z153 : W := mkw 0x170d0d6ffefe1b44 0x28170d0d6ffefe1b 0x0f1f1ffffffe3ffb 0xbd0f1f1ffffffe3f

def z154 : W := mkw 0xbb20fba3f903f608 0xa7bb20fba3f903f6 0xffe0ffe3ff03ffcf 0xffffe0ffe3ff03ff

def z155 : W := mkw 0x05990002d4c80000 0x0305990002d4c800 0x0fff0003fffc00f0 0xf70fff0003fffc00

def z156 : W := mkw 0x00b424e00da24810 0x4000b424e00da248 0x00fc00e00fe000e0 0x1000fc00e00fe000

def z157 : W := mkw 0x302062a12902c400 0x00302062a12902c4 0xf0e0e3e33f03c7cd 0xfef0e0e3e33f03c7

def z158 : W := mkw 0x072dbdec596f7b50 0x4c072dbdec596f7b 0x0f1ffffcf8ffffbf 0xbd0f1ffffcf8ffff

def z159 : W := mkw 0xef4f4f7c586e1b43 0x98ef4f4f7c586e1b 0xff1f1ffcf8fe3fbb 0xbdff1f1ffcf8fe3f

def z160 : W := mkw 0x102020a52b16c520 0x00102020a52b16c5 0x00e0e0e33f1fc7dd 0xde00e0e0e33f1fc7

def z161 : W := mkw 0x11000003f6d80004 0x2011000003f6d800 0x00000003fffc00f0 0x0400000003fffc00

def z162 : W := mkw 0x070d9d6ed86f3b40 0x0f070d9d6ed86f3b 0x0f1ffffff8ffffbf 0xff0f1ffffff8ffff

def z163 : W := mkw 0xdd4b0003f2580005 0x23dd4b0003f25800 0xff030003f01c0010 0xe7ff030003f01c00

def z164 : W := mkw 0xbb90db03f481b608 0xa7bb90db03f481b6 0xfffcff03ffe3ffef 0xfffffcff03ffe3ff

def z165 : W := mkw 0x2024f6f40927ed30 0x542024f6f40927ed 0x0000fffc0003ff0f 0x080000fffc0003ff

def z166 : W := mkw 0xbb004b0170009608 0xa0bb004b01700096 0xff00030030000701 0x20ff000300300007

def z167 : W := mkw 0x0000002408261b40 0x000000002408261b 0x0000000000023f0b 0x000000000000023f

def z168 : W := mkw 0x8d990002d4c80005 0x238d990002d4c800 0x0ffc0003cfe000e0 0xd70ffc0003cfe000

def z169 : W := mkw 0x110000257b7edf60 0x00110000257b7edf 0x00000003ffffffff 0x0400000003ffffff

def z170 : W := mkw 0x4062209003104020 0x1040622090031040 0x00e0000007000040 0x0000e00000070000

def z171 : W := mkw 0x0509000050480000 0x0005090000504800 0x0f1f0000f8fc00b0 0xb50f1f0000f8fc00

def z172 : W := mkw 0x02040d6c08261b40 0x0802040d6c08261b 0x00001ffc00023f0b 0x0800001ffc00023f

def z173 : W := mkw 0xd8d20003a6900005 0x23d8d20003a69000 0xf0e0000307000040 0x42f0e00003070000

def z174 : W := mkw 0x8ebdbdea8da36813 0xcf8ebdbdea8da368 0x0ffcfce3cfe3f8ee 0xdf0ffcfce3cfe3f8

def z175 : W := mkw 0x002020a28da36810 0x04002020a28da368 0x00e0e0e3cfe3f8ee 0xde00e0e0e3cfe3f8

def z176 : W := mkw 0xaa00db000001b608 0x87aa00db000001b6 0xff00ff000003ff0f 0xebff00ff000003ff

def z177 : W := mkw 0x0024b4c000000000 0x400024b4c0000000 0x0000fce000000000 0x080000fce0000000

def z178 : W := mkw 0x8bb4bde2dda37a18 0xe78bb4bde2dda37a 0x0ffcfce3cfe3f8ee 0xdf0ffcfce3cfe3f8

def z179 : W := mkw 0x002020a009024000 0x00002020a0090240 0x00e0e0e30f03c0cc 0xde00e0e0e30f03c0

def z180 : W := mkw 0x002424e009224810 0x40002424e0092248 0x000000e000000000 0x00000000e0000000

def z181 : W := mkw 0xaa00db0000000000 0x83aa00db00000000 0xff00ff0000000000 0xebff00ff00000000

def z182 : W := mkw 0x0000000280012000 0x0400000002800120 0x00000003c003f80e 0x0400000003c003f8

def z183 : W := mkw 0xeefffffc08060103 0xdbeefffffc080601 0xfffffffc381e0799 0xfffffffffc381e07

def z184 : W := mkw 0x22246ffc0926df60 0x1822246ffc0926df 0x0000fffc0003ff0f 0x080000fffc0003ff

def z185 : W := mkw 0x00b0b0a28d836010 0x4700b0b0a28d8360 0x00e0e0e30f03c0cc 0xde00e0e0e30f03c0

def z186 : W := mkw 0x706262912310c420 0x10706262912310c4 0xf0e3e3ff0701c044 0xfaf0e3e3ff0701c0

def z187 : W := mkw 0x2224fffc0906c522 0xd82224fffc0906c5 0x0000fffc0003c70d 0x080000fffc0003c7

def z188 : W := mkw 0x8d09000050480005 0x208d090000504800 0x0f00000000000000 0x000f000000000000

def z189 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xff1f0000f0fc0030 0x21ff1f0000f0fc00

def z190 : W := mkw 0xbb94df43f4a1be18 0xe7bb94df43f4a1be 0xff1cff03f0e3ff2f 0xefff1cff03f0e3ff

def z191 : W := mkw 0x706262912310c420 0x10706262912310c4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z192 : W := mkw 0x00b4b4c280012000 0x4700b4b4c2800120 0x00fcfce3c003f80e 0xdf00fcfce3c003f8

def z193 : W := mkw 0xe842421000000003 0x90e8424210000000 0xf000000000000000 0x00f0000000000000

def z194 : W := mkw 0xe8f2f29285816013 0xd7e8f2f292858160 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z195 : W := mkw 0x8e9d9d4800000003 0xcb8e9d9d48000000 0x0f1f1ffc00000000 0xb90f1f1ffc000000

def z196 : W := mkw 0xa800d20000000000 0x83a800d200000000 0xf000e00000000000 0x42f000e000000000

def z197 : W := mkw 0xdf4b090d725c1345 0x28df4b090d725c13 0xff03031c301c0711 0x20ff03031c301c07

def z198 : W := mkw 0xf8f262b7af96c525 0x33f8f262b7af96c5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z199 : W := mkw 0x00b4b4c284a12810 0x4700b4b4c284a128 0x00fcfce0c0e03822 0xdb00fcfce0c0e038

def z200 : W := mkw 0xf8d2d203a691a40d 0xa7f8d2d203a691a4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z201 : W := mkw 0xaf0ddf6c586e1b40 0x8baf0ddf6c586e1b 0xff1ffffcf8fe3fbb 0xffff1ffffcf8fe3f

def z202 : W := mkw 0x11b4b4e3fffb6814 0x6711b4b4e3fffb68 0x00fcfce3fffff8fe 0xdf00fcfce3fffff8

def z203 : W := mkw 0x00b0b08285816010 0x4700b0b082858160 0x00fce003cfe1c0e4 0xd700fce003cfe1c0

def z204 : W := mkw 0xbb04df63f823be08 0xa7bb04df63f823be 0xff1cffe3f8e3ffaf 0xffff1cffe3f8e3ff

def z205 : W := mkw 0x3000422528068500 0x0030004225280685 0xf003e3ff381fc79d 0xfef003e3ff381fc7

def z206 : W := mkw 0xeeffffda84a12813 0xdfeeffffda84a128 0xfffffffcc0e03822 0xfbfffffffcc0e038

def z207 : W := mkw 0x0509000050480000 0x0005090000504800 0x0f1c0000c0e00020 0x010f1c0000c0e000

def z208 : W := mkw 0xfb62fb93f001b608 0xb7fb62fb93f001b6 0xffe3fffff003ff0f 0xffffe3fffff003ff

def z209 : W := mkw 0x6042421000000000 0x1060424210000000 0xf003031c00000000 0x20f003031c000000

def z210 : W := mkw 0x00b4b4e68da76910 0x4700b4b4e68da769 0x00ffffffffffffff 0xff00ffffffffffff

def z211 : W := mkw 0x774b4b1d725c9760 0x18774b4b1d725c97 0xff03031c301c0711 0x20ff03031c301c07

def z212 : W := mkw 0x0300092458061300 0x0003000924580613 0x0f031ffcf81e3f9b 0xbd0f031ffcf81e3f

def z213 : W := mkw 0x272dfffc586e1b42 0xd8272dfffc586e1b 0x0f1ffffcf8fe3fbb 0xbd0f1ffffcf8fe3f

def z214 : W := mkw 0x0100000050681a40 0x000100000050681a 0x00000000c0e03822 0x0000000000c0e038

def z215 : W := mkw 0x000404628da36810 0x04000404628da368 0x001c1ce3cfe3f8ee 0x9d001c1ce3cfe3f8

def z216 : W := mkw 0x44db000000000001 0x0044db0000000000 0x00ff000000000000 0x1000ff0000000000

def z217 : W := mkw 0x06bdbdc800000000 0x4b06bdbdc8000000 0x0ffffffc00000000 0xfb0ffffffc000000

def z218 : W := mkw 0xffdb4b1bf6d80007 0xbbffdb4b1bf6d800 0xffff031ffffc00f0 0xf7ffff031ffffc00

def z219 : W := mkw 0x07bdbdeaddeb7a50 0x4f07bdbdeaddeb7a 0x0ffcfce3cfe3f8ee 0xdf0ffcfce3cfe3f8

def z220 : W := mkw 0x706262912310c420 0x10706262912310c4 0xf0e3e0033f1dc0d4 0xf6f0e3e0033f1dc0

def z221 : W := mkw 0x05090024586e1b40 0x0005090024586e1b 0x0f1f0000f8fe3fbb 0xb50f1f0000f8fe3f

def z222 : W := mkw 0xbb004b0170009608 0xa0bb004b01700096 0xff00e3033003c70d 0xeeff00e3033003c7

def z223 : W := mkw 0x11000027f86fbf48 0x2411000027f86fbf 0x00000003f8ffffbf 0x0400000003f8ffff

def z224 : W := mkw 0x00b0b08000000000 0x4300b0b080000000 0x00e0e00000000000 0x4200e0e000000000

def z225 : W := mkw 0xbf094b0d704c9748 0xa8bf094b0d704c97 0xff03031c301c0711 0x20ff03031c301c07

def z226 : W := mkw 0x606262b40b16c520 0x10606262b40b16c5 0x00e3e3fc0f1fc7dd 0x1800e3e3fc0f1fc7

def z227 : W := mkw 0xee4bdb1800000003 0x9bee4bdb18000000 0xff03ff1c00000000 0xebff03ff1c000000

def z228 : W := mkw 0x406220b40b164120 0x10406220b40b1641 0x00e3e0ff0f1fc0dc 0xde00e3e0ff0f1fc0

def z229 : W := mkw 0xee6fffd800000003 0xd8ee6fffd8000000 0xff03fffc00000000 0x28ff03fffc000000

def z230 : W := mkw 0xbb004b03f0009608 0xa3bb004b03f00096 0xff000303f0000701 0xe7ff000303f00007

def z231 : W := mkw 0x8d990002d4c80005 0x238d990002d4c800 0x0f1f0000f8fc00b0 0xb50f1f0000f8fc00

def z232 : W := mkw 0xbb00db27fb17f728 0xa7bb00db27fb17f7 0xff00ff03ff1fffdf 0xefff00ff03ff1fff

def z233 : W := mkw 0xd8d20003a6900005 0x23d8d20003a69000 0xf0fc0003cfe000e0 0xd7f0fc0003cfe000

def z234 : W := mkw 0x1000000120008400 0x0010000001200084 0x000000033003c70d 0x04000000033003c7

def z235 : W := mkw 0x0094944284a12810 0x470094944284a128 0x00fc1c03cfe038e2 0xd700fc1c03cfe038

def z236 : W := mkw 0x0709090c504c1340 0x080709090c504c13 0x0f03031c301c0711 0x200f03031c301c07

def z237 : W := mkw 0x079d9d6edcef3b50 0x4f079d9d6edcef3b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z238 : W := mkw 0x0000002408060100 0x0000000024080601 0x00000000381e0799 0x0400000000381e07

def z239 : W := mkw 0xb9004203f0008400 0x23b9004203f00084 0xff00e303f003c70d 0xefff00e303f003c7

def z240 : W := mkw 0x170d0d6d7b7edf60 0x08170d0d6d7b7edf 0x0f1f1fffffffffff 0xbd0f1f1fffffffff

def z241 : W := mkw 0x606262b40906c520 0x10606262b40906c5 0xf0e3e3fc0003c70d 0xfaf0e3e3fc0003c7

def z242 : W := mkw 0x444b000002580005 0x00444b0000025800 0x00030000001c0010 0x0000030000001c00

def z243 : W := mkw 0x03b4bde2dda37a10 0x4703b4bde2dda37a 0x0ffcffe3ffe3ffef 0xff0ffcffe3ffe3ff

def z244 : W := mkw 0x0090900284812000 0x0700909002848120 0x00fcfc03cfe3f8ee 0xdf00fcfc03cfe3f8

def z245 : W := mkw 0x070d0d4850001200 0x08070d0d48500012 0x0f1f1ffcf0023f0b 0xbd0f1f1ffcf0023f

def z246 : W := mkw 0xfcfb62b52b16c521 0x13fcfb62b52b16c5 0xffffe3ff3f1fc7dd 0xffffffe3ff3f1fc7

def z247 : W := mkw 0x0004046008220800 0x0000040460082208 0x00001ce00002380a 0x0800001ce0000238

def z248 : W := mkw 0x704242352b16c520 0x10704242352b16c5 0xf003031f3f1fc7dd 0x24f003031f3f1fc7

def z249 : W := mkw 0x050d046c586e1b40 0x08050d046c586e1b 0x001f00fcf8fe3fbb 0x14001f00fcf8fe3f

def z250 : W := mkw 0x0000002009024000 0x0000000020090240 0x000000030f03c0cc 0x04000000030f03c0

def z251 : W := mkw 0xecfb629000000001 0x13ecfb6290000000 0xffffe3fc00000000 0xfbffffe3fc000000

def z252 : W := mkw 0x8890000284800005 0x2388900002848000 0x0000000000000000 0x0000000000000000

def z253 : W := mkw 0x11b4b4e3fda3fe18 0x6711b4b4e3fda3fe 0x00fcfce3ffe3ffef 0xdf00fcfce3ffe3ff

def z254 : W := mkw 0x0020b08001016010 0x440020b080010160 0x0000e0000001c004 0x000000e0000001c0

def z255 : W := mkw 0xe8f6f6d000000003 0xd3e8f6f6d0000000 0xf0fcfce000000000 0xdbf0fcfce0000000

def z256 : W := mkw 0x262dffd800000002 0xd8262dffd8000000 0x0f1ffffc00000000 0xb90f1ffffc000000

def z257 : W := mkw 0xefffffdad001320b 0xffefffffdad00132 0xfffffffcc0003802 0xfbfffffffcc00038

def z258 : W := mkw 0x00b4b4e009024000 0x4300b4b4e0090240 0x00fcfce30f03c0cc 0xdf00fcfce30f03c0

def z259 : W := mkw 0xb900d203f001b608 0xa7b900d203f001b6 0xf000e003f003ff0f 0x46f000e003f003ff

def z260 : W := mkw 0x0004044000200800 0x0000040440002008 0x001c1c00c0e03822 0x01001c1c00c0e038

def z261 : W := mkw 0x5042000122100000 0x0050420001221000 0xf0030000301c0010 0x20f0030000301c00

def z262 : W := mkw 0xfddbd203f6d9a40d 0xa7fddbd203f6d9a4 0xffffe003fffdc0f4 0xf7ffffe003fffdc0

def z263 : W := mkw 0x2224fffc08261b42 0xd82224fffc08261b 0x0000fffc00023f0b 0x080000fffc00023f

def z264 : W := mkw 0x6266ffd800000002 0xd86266ffd8000000 0xf0e3fffc00000000 0xfaf0e3fffc000000

def z265 : W := mkw 0xfb62fb93f311f628 0xb7fb62fb93f311f6 0xffe0ff03f703ff4f 0xefffe0ff03f703ff

def z266 : W := mkw 0xba00db0120008400 0x83ba00db01200084 0xff00ff033003c70d 0xefff00ff033003c7

def z267 : W := mkw 0x0300090050001200 0x0003000900500012 0x0f001c00c0003802 0x010f001c00c00038

def z268 : W := mkw 0x40f2209000000003 0x5040f22090000000 0x00e0000000000000 0x0000e00000000000

def z269 : W := mkw 0x44ff24fc0b164123 0x5844ff24fc0b1641 0x00ff00fc0f1c00d0 0x1000ff00fc0f1c00

def z270 : W := mkw 0xf96262b7fb16c520 0x33f96262b7fb16c5 0xffe3e3ffff1fc7dd 0xffffe3e3ffff1fc7

def z271 : W := mkw 0x8800000000000000 0x0388000000000000 0xff00000000000000 0xe3ff000000000000

def z272 : W := mkw 0x04bd24ec0dee4950 0x4804bd24ec0dee49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z273 : W := mkw 0x060d0d6c08060100 0x08060d0d6c080601 0x0f1f1ffc381e0799 0xbd0f1f1ffc381e07

def z274 : W := mkw 0x716262b7fb17f728 0x34716262b7fb17f7 0xf0e3e3ffff1fffdf 0xfef0e3e3ffff1fff

def z275 : W := mkw 0x0094944000000000 0x4300949440000000 0x001c1c0000000000 0x01001c1c00000000

def z276 : W := mkw 0x040d044800680840 0x08040d0448006808 0x001c000000e00020 0x00001c000000e000

def z277 : W := mkw 0x70f2f2b7af97e530 0x5770f2f2b7af97e5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z278 : W := mkw 0x22004b0000009608 0x8022004b00000096 0x0000030000000701 0x0000000300000007

def z279 : W := mkw 0xfeffffd92310c423 0xdbfeffffd92310c4 0xffffffff0701c044 0xfbffffffff0701c0

def z280 : W := mkw 0xbb00db27f86fbf48 0xa7bb00db27f86fbf 0xff00ff03f8ffffbf 0xefff00ff03f8ffff

def z281 : W := mkw 0x02040d6c08261b40 0x0802040d6c08261b 0x00031ffc381e3f9b 0xbc00031ffc381e3f

def z282 : W := mkw 0xeedbdb0000000001 0x83eedbdb00000000 0xffffff0000000000 0xfbffffff00000000

def z283 : W := mkw 0xeedb4b1800000003 0x9beedb4b18000000 0xffff031c00000000 0xf3ffff031c000000

def z284 : W := mkw 0xdfdb0903f6d81205 0x23dfdb0903f6d812 0xffff1f03fffe3ffb 0xffffff1f03fffe3f

def z285 : W := mkw 0xdd4b000172580005 0x20dd4b0001725800 0xffe300033f1c00d0 0xf6ffe300033f1c00

def z286 : W := mkw 0xae0ddf4800000000 0x8bae0ddf48000000 0xff1ffffc00000000 0xfbff1ffffc000000

def z287 : W := mkw 0x7066f6f52b37ed30 0x547066f6f52b37ed 0xf0e3ffff3f1fffdf 0xfef0e3ffff3f1fff

def z288 : W := mkw 0x72666ffd2b36df60 0x1872666ffd2b36df 0xf0e3ffff3f1fffdf 0xfef0e3ffff3f1fff

def z289 : W := mkw 0x77ffffffffffff70 0x5f77ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z290 : W := mkw 0x70f2f293a791e430 0x5770f2f293a791e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z291 : W := mkw 0xf8f2f2b52b16c523 0xd3f8f2f2b52b16c5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z292 : W := mkw 0x51420003f6d80004 0x2051420003f6d800 0xf0e30003fffc00f0 0xf6f0e30003fffc00

def z293 : W := mkw 0xfe6b6bbd2b16c523 0x98fe6b6bbd2b16c5 0xffe3e3ff3f1fc7dd 0xfeffe3e3ff3f1fc7

def z294 : W := mkw 0x8c99000000000001 0x038c990000000000 0x0f1c000000000000 0x010f1c0000000000

def z295 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000e0030003c00c 0xce0000e0030003c0

def z296 : W := mkw 0x00b424e00da24810 0x4000b424e00da248 0x00fc1ce0cfe238ea 0x9d00fc1ce0cfe238

def z297 : W := mkw 0xeedfdf5800000003 0xdbeedfdf58000000 0xff1f1f1c00000000 0x21ff1f1f1c000000

def z298 : W := mkw 0x2000421400048520 0x1020004214000485 0x0000031c00000701 0x000000031c000007

def z299 : W := mkw 0xfffbfbb7ffdff72d 0xb7fffbfbb7ffdff7 0xffffffffffffffff 0xffffffffffffffff

def z300 : W := mkw 0x9d990003f4c80005 0x239d990003f4c800 0xff1c0003f0e00020 0xe7ff1c0003f0e000

def z301 : W := mkw 0x07bd2dec5dee5b50 0x4807bd2dec5dee5b 0x0fff1ffcfffe3ffb 0xbd0fff1ffcfffe3f

def z302 : W := mkw 0xeaf2fb9000000003 0xd3eaf2fb90000000 0xffe0ff0000000000 0xebffe0ff00000000

def z303 : W := mkw 0x0000000006d80004 0x000000000006d800 0x000000000ffc00f0 0x00000000000ffc00

def z304 : W := mkw 0x079d0d6edcee1b40 0x0b079d0d6edcee1b 0x0fff1ffffffe3ffb 0xff0fff1ffffffe3f

def z305 : W := mkw 0x406220b40b164120 0x10406220b40b1641 0x00e300fc0f1c00d0 0x1000e300fc0f1c00

def z306 : W := mkw 0x8d990002d4c80005 0x238d990002d4c800 0x0f1c0000c0e00020 0x010f1c0000c0e000

def z307 : W := mkw 0x0000002008020000 0x0000000020080200 0x000000e008020088 0x9c000000e0080200

def z308 : W := mkw 0x0709090850481240 0x0807090908504812 0x0f00000000000000 0x000f000000000000

def z309 : W := mkw 0x0609090800000000 0x0806090908000000 0x0f03031c00000000 0x200f03031c000000

def z310 : W := mkw 0x7062f2b7ab17e520 0x177062f2b7ab17e5 0xf0e3ffffff1fffdf 0xfff0e3ffffff1fff

def z311 : W := mkw 0x8ebdbdc800000003 0xcb8ebdbdc8000000 0x0ffcfce000000000 0xdb0ffcfce0000000

def z312 : W := mkw 0xeeff6fd800000003 0xd8eeff6fd8000000 0xffff03fc00000000 0x30ffff03fc000000

def z313 : W := mkw 0x89000002d0000000 0x2389000002d00000 0x0f000000c0000000 0x010f000000c00000

def z314 : W := mkw 0x54db000126d80005 0x0054db000126d800 0xf0ff00033ffc00f0 0xf6f0ff00033ffc00

def z315 : W := mkw 0xdddb0027ffdec525 0x23dddb0027ffdec5 0xffff0003ffffc7fd 0xf7ffff0003ffffc7

def z316 : W := mkw 0x7062629522148520 0x1070626295221485 0xf0e3e3fc301c0711 0xfaf0e3e3fc301c07

def z317 : W := mkw 0x0000900000012000 0x0400009000000120 0x0000fc000003f80e 0x080000fc000003f8

def z318 : W := mkw 0x8800900280012008 0xa788009002800120 0x0000000000000000 0x0000000000000000

def z319 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00e0fce30703f84e 0x4a00e0fce30703f8

def z320 : W := mkw 0x0000002009236810 0x0400000020092368 0x000000000003f80e 0x00000000000003f8

def z321 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e0e3ff0703c74d 0x4af0e0e3ff0703c7

def z322 : W := mkw 0x070d0d4850681a40 0x08070d0d4850681a 0x0f1f1c00f8fc38b2 0xb50f1f1c00f8fc38

def z323 : W := mkw 0x060d0d4800000000 0x08060d0d48000000 0x0f1c1c0000000000 0x010f1c1c00000000

def z324 : W := mkw 0x060d0d6c086e1b40 0x08060d0d6c086e1b 0x001f1ffc08fe3fbb 0x18001f1ffc08fe3f

def z325 : W := mkw 0x050d046c586e0940 0x08050d046c586e09 0x0f1f00fcf8fc00b0 0xb50f1f00fcf8fc00

def z326 : W := mkw 0x000090228da36810 0x07000090228da368 0x0000fc03cfe3f8ee 0xcf0000fc03cfe3f8

def z327 : W := mkw 0x0000000000000000 0x0000000000000000 0x001c0000c8e000a0 0x95001c0000c8e000

def z328 : W := mkw 0x99000003f001b608 0x2799000003f001b6 0xff000003f003ff0f 0xe7ff000003f003ff

def z329 : W := mkw 0x11900003f6d80004 0x2311900003f6d800 0x00fc0003fffc00f0 0xd700fc0003fffc00

def z330 : W := mkw 0x446f24fc0b7e4960 0x18446f24fc0b7e49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z331 : W := mkw 0x02040d4800201a40 0x0802040d4800201a 0x00001c0000003802 0x0000001c00000038

def z332 : W := mkw 0x00b4b4e009236810 0x4700b4b4e0092368 0x00fcfce00003f80e 0xdb00fcfce00003f8

def z333 : W := mkw 0x050d0460586a0800 0x00050d0460586a08 0x0f1f1ce0f8fe38ba 0xbd0f1f1ce0f8fe38

def z334 : W := mkw 0xbb24ffe3f923fe18 0xe7bb24ffe3f923fe 0xff00ffe3f003ff0f 0xefff00ffe3f003ff

def z335 : W := mkw 0x7042421122108420 0x1070424211221084 0xf000000000000000 0x00f0000000000000

def z336 : W := mkw 0x774f4f7d7a7e9f60 0x18774f4f7d7a7e9f 0xff1f1ffcf8fe3fbb 0xbdff1f1ffcf8fe3f

def z337 : W := mkw 0x00b4b4c000000000 0x4300b4b4c0000000 0x00fcfce000000000 0xdb00fcfce0000000

def z338 : W := mkw 0x0000002408060100 0x0000000024080601 0x000003fc00020709 0x08000003fc000207

def z339 : W := mkw 0xdddb0003f6d9b60d 0x27dddb0003f6d9b6 0xffff0003ffffffff 0xf7ffff0003ffffff

def z340 : W := mkw 0x3000420120008400 0x0030004201200084 0xf000030030000701 0x20f0000300300007

def z341 : W := mkw 0x02040d6c08261b40 0x0802040d6c08261b 0x001c1ffcc8e23fab 0x9d001c1ffcc8e23f

def z342 : W := mkw 0xfeffffdba001a40b 0xfffeffffdba001a4 0xffffffff0001c004 0xfbffffffff0001c0

def z343 : W := mkw 0xdfdf9d4bf6d80007 0xebdfdf9d4bf6d800 0xffff1c03fffc00f0 0xf7ffff1c03fffc00

def z344 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffe30003371c0050 0x62ffe30003371c00

def z345 : W := mkw 0x0000900280012000 0x0700009002800120 0x0000e0030001c004 0x420000e0030001c0

def z346 : W := mkw 0xbf09db0ff04db748 0xafbf09db0ff04db7 0xff03ff1ff01fff1f 0xefff03ff1ff01fff

def z347 : W := mkw 0x1000000522148520 0x0010000005221485 0x00000000301c0711 0x0000000000301c07

def z348 : W := mkw 0x8e9d9d4800000003 0xcb8e9d9d48000000 0x0f1c1c0000000000 0x010f1c1c00000000

def z349 : W := mkw 0xfefffffd2b16c523 0xdbfefffffd2b16c5 0xffffffff3f1fc7dd 0xffffffffff3f1fc7

def z350 : W := mkw 0x01000004504c1340 0x0001000004504c13 0x00000000301c0711 0x0000000000301c07

def z351 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fc1ce0cfe038e2 0x1100fc1ce0cfe038

def z352 : W := mkw 0x01000002d0013208 0x2401000002d00132 0x00000000c0003802 0x0000000000c00038

def z353 : W := mkw 0x31004203f001b608 0x2431004203f001b6 0xf000e303f003ff0f 0xeef000e303f003ff

def z354 : W := mkw 0x7266fffd2b16c522 0xd87266fffd2b16c5 0xf0e3ffff3f1fc7dd 0xfef0e3ffff3f1fc7

def z355 : W := mkw 0x11000003f0000000 0x2011000003f00000 0x00000003f0000000 0x0400000003f00000

def z356 : W := mkw 0xbf0d4f6d786e9f48 0xa8bf0d4f6d786e9f 0xff1f1ffcf8fe3fbb 0xbdff1f1ffcf8fe3f

def z357 : W := mkw 0xba00db03a001b608 0xa7ba00db03a001b6 0xf000ff030003ff0f 0x4af000ff030003ff

def z358 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e0e0033f1fc7dd 0x46f0e0e0033f1fc7

def z359 : W := mkw 0x606262b408060100 0x10606262b4080601 0xf0e3e3fc381e0799 0xfef0e3e3fc381e07

def z360 : W := mkw 0x00b020a28d824000 0x0300b020a28d8240 0x00fce0e3cfe3c0ec 0xdf00fce0e3cfe3c0

def z361 : W := mkw 0x60f6f6f28da36810 0x5760f6f6f28da368 0xf0ffffffcfe3f8ee 0xfff0ffffffcfe3f8

def z362 : W := mkw 0xf8f2f293a6900007 0xf3f8f2f293a69000 0xf0e0e00307000040 0x42f0e0e003070000

def z363 : W := mkw 0x704242352a168520 0x10704242352a1685 0xf00303fc381e0799 0xbcf00303fc381e07

def z364 : W := mkw 0xdddf046ffefe0945 0x2bdddf046ffefe09 0xffff00fffffc00f0 0xf7ffff00fffffc00

def z365 : W := mkw 0xee4f4f5800000003 0x98ee4f4f58000000 0xff1f1ffc00000000 0xb9ff1f1ffc000000

def z366 : W := mkw 0xfdfff6f7ffffed35 0x77fdfff6f7ffffed 0xffffffffffffffff 0xffffffffffffffff

def z367 : W := mkw 0x3200db012001b608 0x843200db012001b6 0xf000ff033003ff0f 0xeef000ff033003ff

def z368 : W := mkw 0xab00db02d0013208 0xa7ab00db02d00132 0xff00ff00c0003802 0xebff00ff00c00038

def z369 : W := mkw 0x070d0d4c506c1b40 0x08070d0d4c506c1b 0x0f1f1f1cf0fc3f33 0x210f1f1f1cf0fc3f

def z370 : W := mkw 0x3000420120008400 0x0030004201200084 0xf000e0030001c004 0x42f000e0030001c0

def z371 : W := mkw 0x070d0d4850681a40 0x08070d0d4850681a 0x0f1f1ffcc0e03822 0xb90f1f1ffcc0e038

def z372 : W := mkw 0xfe4b4b1d22148523 0x98fe4b4b1d221485 0xff03031c301c0711 0x20ff03031c301c07

def z373 : W := mkw 0x11000027fb17f728 0x2411000027fb17f7 0x00000003ff1fffdf 0x0400000003ff1fff

def z374 : W := mkw 0xdcdb000122100001 0x03dcdb0001221000 0xffff00033f1c00d0 0xf7ffff00033f1c00

def z375 : W := mkw 0xeeffffda85816013 0xdfeeffffda858160 0xffffffff0701c044 0xfbffffffff0701c0

def z376 : W := mkw 0x0000000284a12810 0x040000000284a128 0x00000000c0e03822 0x0000000000c0e038

def z377 : W := mkw 0x44ffb4e28ffb6815 0x4744ffb4e28ffb68 0x00fffce3cffff8fe 0xdf00fffce3cffff8

def z378 : W := mkw 0xdddb0003f0000001 0x23dddb0003f00000 0xffff0003f0000000 0xf7ffff0003f00000

def z379 : W := mkw 0x706262952314c520 0x10706262952314c5 0xf0e3e31f371dc755 0x62f0e3e31f371dc7

def z380 : W := mkw 0xeefffffc086e0943 0xdbeefffffc086e09 0xfffffffc08fc00b0 0xfbfffffffc08fc00

def z381 : W := mkw 0x009404628ca20800 0x03009404628ca208 0x00fc1ce3cfe238ea 0xdf00fc1ce3cfe238

def z382 : W := mkw 0x476f2dfc5b7e5b60 0x18476f2dfc5b7e5b 0x0fff1ffcfffe3ffb 0xbd0fff1ffcfffe3f

def z383 : W := mkw 0x040d046c086e0940 0x08040d046c086e09 0x001f1cfcc8fe38ba 0x9d001f1cfcc8fe38

def z384 : W := mkw 0x40d2000006900005 0x0040d20000069000 0x00e0000007000040 0x0000e00000070000

def z385 : W := mkw 0xcddb0002d6d80005 0x23cddb0002d6d800 0x0fff0000cffc00f0 0x110fff0000cffc00

def z386 : W := mkw 0x2220fbb40907f728 0x942220fbb40907f7 0x0000fffc0003ff0f 0x080000fffc0003ff

def z387 : W := mkw 0x0090000004800000 0x0000900000048000 0x00fc00000fe000e0 0x1000fc00000fe000

def z388 : W := mkw 0xfffffffd7b7edf63 0xdbfffffffd7b7edf 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0x0090900284812010 0x4700909002848120 0x0000000000000000 0x0000000000000000

def z390 : W := mkw 0x7062629120008400 0x1070626291200084 0xf0e3e3ff3003c70d 0xfef0e3e3ff3003c7

def z391 : W := mkw 0x11009003f001b608 0x2711009003f001b6 0x0000fc03f003ff0f 0xcf0000fc03f003ff

def z392 : W := mkw 0x060d0d6c086e0940 0x08060d0d6c086e09 0x0f1f1ffc08fc00b0 0xb90f1f1ffc08fc00

def z393 : W := mkw 0x300042252b16c520 0x00300042252b16c5 0xf000e3033f1fc7dd 0xeef000e3033f1fc7

def z394 : W := mkw 0x079d9d4ad4e93a50 0x4f079d9d4ad4e93a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z395 : W := mkw 0x2300db005001b608 0x842300db005001b6 0x0f00ff00f003ff0f 0xad0f00ff00f003ff

def z396 : W := mkw 0x0000000000000000 0x0000000000000000 0x00e000030f0000c0 0xd600e000030f0000

def z397 : W := mkw 0x002020a009024000 0x00002020a0090240 0x0000e0e00003c00c 0x080000e0e00003c0

def z398 : W := mkw 0x070d0d4850681a40 0x08070d0d4850681a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z399 : W := mkw 0x70f6f6f3afb3ec30 0x5770f6f6f3afb3ec 0xf0fcfce3cfe3f8ee 0xdff0fcfce3cfe3f8

def z400 : W := mkw 0xbf09db03f049b608 0xa7bf09db03f049b6 0xff1fff03f8ffffbf 0xffff1fff03f8ffff

def z401 : W := mkw 0x50f6b4e3afb36810 0x4750f6b4e3afb368 0xf0fffce3fffff8fe 0xfff0fffce3fffff8

def z402 : W := mkw 0x776b6bbd7b5ed760 0x18776b6bbd7b5ed7 0xffe3e3ff3f1fc7dd 0xfeffe3e3ff3f1fc7

def z403 : W := mkw 0x4042001402140120 0x1040420014021401 0x0003001c001c0010 0x000003001c001c00

def z404 : W := mkw 0x0000002408060100 0x0000000024080601 0x000300fc081c0090 0x10000300fc081c00

def z405 : W := mkw 0x8b009902d0013208 0xa78b009902d00132 0x0f001f00f0023f0b 0xad0f001f00f0023f

def z406 : W := mkw 0x716262b57b7edf60 0x10716262b57b7edf 0xf0e3e3ffffffffff 0xfef0e3e3ffffffff

def z407 : W := mkw 0x13000903f001b608 0x2413000903f001b6 0x0f001f03f003ff0f 0xad0f001f03f003ff

def z408 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z409 : W := mkw 0xddfbb083f7d96015 0x67ddfbb083f7d960 0xffffe003fffdc0f4 0xf7ffffe003fffdc0

def z410 : W := mkw 0x03000924586e1b40 0x0003000924586e1b 0x0f001f00f8fe3fbb 0xad0f001f00f8fe3f

def z411 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffcfc0000000000 0x43fffcfc00000000

def z412 : W := mkw 0xfdfbf293f6d80007 0xf3fdfbf293f6d800 0xffffe003fffc00f0 0xf7ffffe003fffc00

def z413 : W := mkw 0x22b4ffe28da3fe18 0xc722b4ffe28da3fe 0x00fcffe3cfe3ffef 0xdf00fcffe3cfe3ff

def z414 : W := mkw 0x072d2dec596e5b40 0x08072d2dec596e5b 0x0fffffffffffffff 0xff0fffffffffffff

def z415 : W := mkw 0x002424d800000002 0x58002424d8000000 0x000000fc00000000 0x00000000fc000000

def z416 : W := mkw 0xe8f2f29000000003 0xd3e8f2f290000000 0xf0e3e3fc00000000 0xfaf0e3e3fc000000

def z417 : W := mkw 0xefffffdc504c1343 0xdbefffffdc504c13 0xfffffffc301c0711 0xfbfffffffc301c07

def z418 : W := mkw 0x10000003a001a408 0x2410000003a001a4 0x000000030001c004 0x00000000030001c0

def z419 : W := mkw 0xe8f6f6f28da36813 0xd7e8f6f6f28da368 0xf0fcfce3cfe3f8ee 0xdff0fcfce3cfe3f8

def z420 : W := mkw 0x03040d6c586e1b40 0x0803040d6c586e1b 0x00001ffcf8fe3fbb 0x0c00001ffcf8fe3f

def z421 : W := mkw 0xb800d203a001a408 0xa7b800d203a001a4 0xf000e3033003c70d 0xeef000e3033003c7

def z422 : W := mkw 0xeeffffd80001b60b 0xdfeeffffd80001b6 0xfffffffc0003ff0f 0xfbfffffffc0003ff

def z423 : W := mkw 0xdfffbdefffff7b55 0x6fdfffbdefffff7b 0xffffffffffffffff 0xffffffffffffffff

def z424 : W := mkw 0xdf4f0d6d7a7e1b45 0x28df4f0d6d7a7e1b 0xff1f1ffcf8fe3fbb 0xbdff1f1ffcf8fe3f

def z425 : W := mkw 0x070d0d4850681a40 0x08070d0d4850681a 0x0f1c1f00f0e23f2b 0xad0f1c1f00f0e23f

def z426 : W := mkw 0xdddb9003f6d92005 0x27dddb9003f6d920 0xfffffc03fffff8fe 0xfffffffc03fffff8

def z427 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1f03fc38fc07b1 0x300f1f03fc38fc07

def z428 : W := mkw 0x60f6f6d000000000 0x5360f6f6d0000000 0xf0fffffc00000000 0xfbf0fffffc000000

def z429 : W := mkw 0x10000027afb7ed30 0x0410000027afb7ed 0x00000003ffffffff 0x0400000003ffffff

def z430 : W := mkw 0x000000200da24810 0x00000000200da248 0x000000000fe000e0 0x00000000000fe000

def z431 : W := mkw 0xaa00db0280012000 0x87aa00db02800120 0xff00ff03c003f80e 0xefff00ff03c003f8

def z432 : W := mkw 0xf862f293a311e428 0xb7f862f293a311e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z433 : W := mkw 0xd9420003f2100000 0x23d9420003f21000 0xffe30003ff1c00d0 0xf7ffe30003ff1c00

def z434 : W := mkw 0x06bdbdea8da36810 0x4f06bdbdea8da368 0x0fffffffcfe3f8ee 0xff0fffffffcfe3f8

def z435 : W := mkw 0x22004b1800000002 0x9822004b18000000 0x0000031c00000000 0x000000031c000000

def z436 : W := mkw 0x504200252a160100 0x00504200252a1601 0xf0e303ff3f1e07d9 0xfef0e303ff3f1e07

def z437 : W := mkw 0x9f0d0d6ff86e1b40 0x2b9f0d0d6ff86e1b 0xff1f1ffff8fe3fbb 0xffff1f1ffff8fe3f

def z438 : W := mkw 0x706262b7afb7ed30 0x14706262b7afb7ed 0xf0e3e3ffffffffff 0xfef0e3e3ffffffff

def z439 : W := mkw 0x00b4b4e00da24810 0x4300b4b4e00da248 0x00fcfce00fe000e0 0xdb00fcfce00fe000

def z440 : W := mkw 0xfddb4217f6dc8525 0x33fddb4217f6dc85 0xffff031ffffc07f1 0xf7ffff031ffffc07

def z441 : W := mkw 0xfeffffdd22148523 0xdbfeffffdd221485 0xfffffffc301c0711 0xfbfffffffc301c07

def z442 : W := mkw 0xfffffffff86fbf4b 0xfffffffffff86fbf 0xfffffffff8ffffbf 0xfffffffffff8ffff

def z443 : W := mkw 0xcedf9d4800000003 0xcbcedf9d48000000 0xffff1c0000000000 0xf3ffff1c00000000

def z444 : W := mkw 0xfa62fbb52b16c520 0x93fa62fbb52b16c5 0xffe3ffff3f1fc7dd 0xffffe3ffff3f1fc7

def z445 : W := mkw 0xbb00db03f0000000 0xa3bb00db03f00000 0xff00ff03f0000000 0xefff00ff03f00000

def z446 : W := mkw 0x009000228da36810 0x07009000228da368 0x00fc0003cfe3f8ee 0xd700fc0003cfe3f8

def z447 : W := mkw 0x444b001800000003 0x18444b0018000000 0x0003001c00000000 0x000003001c000000

def z448 : W := mkw 0xddffb4c3f6d80005 0x63ddffb4c3f6d800 0xfffffce3fffc00f0 0xfffffffce3fffc00

def z449 : W := mkw 0xbf0ddf4bf001b608 0xafbf0ddf4bf001b6 0xff1ffffff003ff0f 0xffff1ffffff003ff

def z450 : W := mkw 0xfeffffd922100003 0xdbfeffffd9221000 0xffffffff3f1c00d0 0xffffffffff3f1c00

def z451 : W := mkw 0x506220b52b164120 0x10506220b52b1641 0xf0e300ff3f1c00d0 0xf6f0e300ff3f1c00

def z452 : W := mkw 0x2224ffd80001b60a 0xdc2224ffd80001b6 0x0000fffc0003ff0f 0x080000fffc0003ff

def z453 : W := mkw 0xddff24dbf6d80007 0x7bddff24dbf6d800 0xffff00fffffc00f0 0xf7ffff00fffffc00

def z454 : W := mkw 0x03040d6058221a00 0x0003040d6058221a 0x0f1c1fe0f8e23fab 0xbd0f1c1fe0f8e23f

def z455 : W := mkw 0xfb626bb57b16d728 0xb0fb626bb57b16d7 0xffe3e3ff3f1fc7dd 0xfeffe3e3ff3f1fc7

def z456 : W := mkw 0x00b424e28da36810 0x4400b424e28da368 0x00fc00e3cfe3f8ee 0x1400fc00e3cfe3f8

def z457 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f031ffc301e3f1b 0x280f031ffc301e3f

def z458 : W := mkw 0xd8f2b083a7916015 0x67d8f2b083a79160 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z459 : W := mkw 0x002020b409064120 0x10002020b4090641 0x000000fc00000000 0x00000000fc000000

def z460 : W := mkw 0xbf99db03f4c9b60d 0xa7bf99db03f4c9b6 0xff1cff03f0e3ff2f 0xefff1cff03f0e3ff

def z461 : W := mkw 0x47ff2dfc586e1b43 0x5847ff2dfc586e1b 0x0fff1ffcf8fe3fbb 0xbd0fff1ffcf8fe3f

def z462 : W := mkw 0xdfdb9903f6d9320d 0xa7dfdb9903f6d932 0xffff1c03fffc38f2 0xf7ffff1c03fffc38

def z463 : W := mkw 0xefffffdad4c80007 0xfbefffffdad4c800 0xfffffffcc0e00020 0xfbfffffffcc0e000

def z464 : W := mkw 0x30b4f6e3ada3ec10 0x4730b4f6e3ada3ec 0xf0fcffe3ffe3ffef 0xfff0fcffe3ffe3ff

def z465 : W := mkw 0xdddb000172580005 0x23dddb0001725800 0xffff0000301c0010 0xf3ffff0000301c00

def z466 : W := mkw 0xab00db0050001200 0x83ab00db00500012 0xff00ff00f0023f0b 0xefff00ff00f0023f

def z467 : W := mkw 0x10b4b4e7afb7ed30 0x4710b4b4e7afb7ed 0x00fcfce3ffffffff 0xdf00fcfce3ffffff

def z468 : W := mkw 0xccffb4c000000001 0x43ccffb4c0000000 0xfffffce000000000 0xfbfffffce0000000

def z469 : W := mkw 0x01b4b4e6ddef7b50 0x4701b4b4e6ddef7b 0x00fcfce3ffffffff 0xdf00fcfce3ffffff

def z470 : W := mkw 0x22b4ffd800000002 0xdb22b4ffd8000000 0x00fcfffc00000000 0xdb00fcfffc000000

def z471 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000030030020709 0xac00000300300207

def z472 : W := mkw 0x11000003f6d9b60c 0x2411000003f6d9b6 0x00000003ffffffff 0x0400000003ffffff

def z473 : W := mkw 0x03040d6c58261b40 0x0803040d6c58261b 0x0f001ffcf0023f0b 0xad0f001ffcf0023f

def z474 : W := mkw 0x070d0d4c504c1340 0x08070d0d4c504c13 0x0f1f1ffc301c0711 0xb90f1f1ffc301c07

def z475 : W := mkw 0xfdfb6293f7d8c425 0x33fdfb6293f7d8c4 0xffffe003fffdc0f4 0xf7ffffe003fffdc0

def z476 : W := mkw 0xddfb20b7ffde4125 0x33ddfb20b7ffde41 0xffff00fffffc00f0 0xf7ffff00fffffc00

def z477 : W := mkw 0xeffffffeddef7b53 0xdfeffffffeddef7b 0xffffffffffffffff 0xffffffffffffffff

def z478 : W := mkw 0x0020208001004000 0x0000202080010040 0x00e0e0030701c044 0x4200e0e0030701c0

def z479 : W := mkw 0xd8d20003a6900005 0x23d8d20003a69000 0xf0e300033f1c00d0 0xf6f0e300033f1c00

def z480 : W := mkw 0xeefffffc0b164123 0xdbeefffffc0b1641 0xfffffffc0f1c00d0 0xfbfffffffc0f1c00

def z481 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff001f00f0003f03 0x21ff001f00f0003f

def z482 : W := mkw 0x44ffb4d800000003 0x5b44ffb4d8000000 0x00fffcfc00000000 0xdb00fffcfc000000

def z483 : W := mkw 0xfddb4203f6d88405 0x23fddb4203f6d884 0xffffe303ffffc7fd 0xffffffe303ffffc7

def z484 : W := mkw 0xceffbdd800000003 0xdbceffbdd8000000 0x0fff1cfc00000000 0x110fff1cfc000000

def z485 : W := mkw 0xffffffdbf0000003 0xfbffffffdbf00000 0xfffffffff0000000 0xfffffffffff00000

def z486 : W := mkw 0xffffffdbf6d9b60f 0xffffffffdbf6d9b6 0xffffffffffffffff 0xffffffffffffffff

def z487 : W := mkw 0x55db0003f6d80005 0x2055db0003f6d800 0x00ff0003fffc00f0 0x1400ff0003fffc00

def z488 : W := mkw 0xddff24e3fffa4815 0x63ddff24e3fffa48 0xffff00e3fffc00f0 0xf7ffff00e3fffc00

def z489 : W := mkw 0xff4b4b1972580007 0xb8ff4b4b19725800 0xff03031c301c0010 0x20ff03031c301c00

def z490 : W := mkw 0x070d0d6eddef7b50 0x0c070d0d6eddef7b 0x0f1f1fffffffffff 0xbd0f1f1fffffffff

def z491 : W := mkw 0x6062629000000000 0x1060626290000000 0xf0e0e00000000000 0x42f0e0e000000000

def z492 : W := mkw 0x0004046c08260940 0x080004046c082609 0x000000fc00000000 0x00000000fc000000

def z493 : W := mkw 0xd9d20003f6900005 0x23d9d20003f69000 0xffe00003f7000040 0xe7ffe00003f70000

def z494 : W := mkw 0x46ff2dd800000003 0x5846ff2dd8000000 0x0fff1ffc00000000 0xb90fff1ffc000000

def z495 : W := mkw 0xffdbdb03f001b609 0xa7ffdbdb03f001b6 0xffffff03f003ff0f 0xffffffff03f003ff

def z496 : W := mkw 0x766f6ffd2b16c520 0x18766f6ffd2b16c5 0xffffffff3f1fc7dd 0xffffffffff3f1fc7

def z497 : W := mkw 0xffdbdb03f6d80005 0xa3ffdbdb03f6d800 0xffffff03fffc00f0 0xffffffff03fffc00

def z498 : W := mkw 0x44fb20b40fde4125 0x1044fb20b40fde41 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z499 : W := mkw 0x0024b4e28da36810 0x440024b4e28da368 0x0000fce3cfe3f8ee 0x0c0000fce3cfe3f8

def z500 : W := mkw 0x03009902d0013200 0x0703009902d00132 0x0f00ff03f003ff0f 0xef0f00ff03f003ff

def z501 : W := mkw 0x4042000002100000 0x0040420000021000 0x00e300000f1c00d0 0x1000e300000f1c00

def z502 : W := mkw 0xb800d203a001a408 0xa7b800d203a001a4 0xf000fc03c003f80e 0xcff000fc03c003f8

def z503 : W := mkw 0xfeffffffafb7ed33 0xdffeffffffafb7ed 0xffffffffffffffff 0xffffffffffffffff

def z504 : W := mkw 0xb8b0f283a581e418 0xe7b8b0f283a581e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z505 : W := mkw 0x8f9d9d4ad001320b 0xef8f9d9d4ad00132 0x0f1c1c00c0003802 0x010f1c1c00c00038

def z506 : W := mkw 0x0409000000480000 0x0004090000004800 0x001f000008fc00b0 0x10001f000008fc00

def z507 : W := mkw 0xccffb4e28da36811 0x47ccffb4e28da368 0xfffffce3cfe3f8ee 0xfffffffce3cfe3f8

def z508 : W := mkw 0x70f6f6f52b16c520 0x5370f6f6f52b16c5 0xf0ffffff3f1fc7dd 0xfff0ffffff3f1fc7

def z509 : W := mkw 0x45db000056d80005 0x0045db000056d800 0x0fff0000fffc00f0 0xb50fff0000fffc00

def z510 : W := mkw 0x0024b4e009236810 0x440024b4e0092368 0x001cfce0c8e3f8ae 0x9d001cfce0c8e3f8

def z511 : W := mkw 0x4042000000000000 0x0040420000000000 0xf0e3000000000000 0xf2f0e30000000000

def z512 : W := mkw 0xfdfb6293f6d80005 0x33fdfb6293f6d800 0xffffe3fffffc00f0 0xffffffe3fffffc00

def z513 : W := mkw 0xdfdb090ff6dc1345 0x2bdfdb090ff6dc13 0xffff031ffffc07f1 0xf7ffff031ffffc07

def z514 : W := mkw 0xdddb0027fede0105 0x23dddb0027fede01 0xffff03fffffe07f9 0xffffff03fffffe07

def z515 : W := mkw 0x676f6ffc586e1b40 0x18676f6ffc586e1b 0xfffffffcf8fe3fbb 0xfffffffffcf8fe3f

def z516 : W := mkw 0x0000000000000000 0x0000000000000000 0x00001c00c002380a 0x8d00001c00c00238

def z517 : W := mkw 0x9b009903f0013208 0xa79b009903f00132 0xff001c03f0003802 0xe7ff001c03f00038

def z518 : W := mkw 0xbb004b03f001b608 0xa4bb004b03f001b6 0xff000303f003ff0f 0x24ff000303f003ff

def z519 : W := mkw 0x2020629000000000 0x1020206290000000 0x0000e3fc00000000 0x080000e3fc000000

def z520 : W := mkw 0x00b0208005804010 0x4000b02080058040 0x00e0000007000040 0x0000e00000070000

def z521 : W := mkw 0x99009003f0012000 0x2799009003f00120 0xff00fc03f003f80e 0xefff00fc03f003f8

def z522 : W := mkw 0x40f6b4f68fb76930 0x5740f6b4f68fb769 0x00fffcffcffff8fe 0xdf00fffcffcffff8

def z523 : W := mkw 0x0409000c004c0140 0x080409000c004c01 0x0003001c001c0010 0x000003001c001c00

def z524 : W := mkw 0xfb424b1572149728 0xb0fb424b15721497 0xff03031c301c0711 0x20ff03031c301c07

def z525 : W := mkw 0xeefffff808220803 0xdbeefffff8082208 0xfffffffcc8e238aa 0xfffffffffcc8e238

def z526 : W := mkw 0x0020208000000000 0x0000202080000000 0x00e0e0e000000000 0xda00e0e0e0000000

def z527 : W := mkw 0x2000420000000000 0x0020004200000000 0xf000e30000000000 0xeaf000e300000000

def z528 : W := mkw 0x0090000284800000 0x0300900002848000 0x001c0000c0e00020 0x01001c0000c0e000

def z529 : W := mkw 0xcc4b000000000001 0x00cc4b0000000000 0xff03000000000000 0x20ff030000000000

def z530 : W := mkw 0xdcdb0003a6900005 0x23dcdb0003a69000 0xffff000307000040 0xf3ffff0003070000

def z531 : W := mkw 0x504200252b16c520 0x00504200252b16c5 0xf0e300033f1fc7dd 0xf6f0e300033f1fc7

def z532 : W := mkw 0x2200db028001b608 0x872200db028001b6 0x0000ff03c003ff0f 0xcf0000ff03c003ff

def z533 : W := mkw 0x3300db03f001b608 0xa43300db03f001b6 0x0000ff03f003ff0f 0x0c0000ff03f003ff

def z534 : W := mkw 0xbb24ffdbf001b60a 0xffbb24ffdbf001b6 0xff00fffff003ff0f 0xefff00fffff003ff

def z535 : W := mkw 0x0000000000000000 0x0000000000000000 0x00030000381c0090 0xb400030000381c00

def z536 : W := mkw 0xb800420120008408 0xa0b8004201200084 0xf000000000000000 0x00f0000000000000

def z537 : W := mkw 0x01000026ddef7b50 0x0401000026ddef7b 0x00000003ffffffff 0x0400000003ffffff

def z538 : W := mkw 0x0000000280000000 0x0300000002800000 0x00000003c0000000 0xc700000003c00000

def z539 : W := mkw 0x00b0b0a28da36810 0x4700b0b0a28da368 0x00e0e003cfe3f8ee 0x4600e0e003cfe3f8

def z540 : W := mkw 0xfffffffffb17f72b 0xfffffffffffb17f7 0xffffffffff1fffdf 0xffffffffffff1fff

def z541 : W := mkw 0x060d0d6c08261b40 0x08060d0d6c08261b 0x0f1f1ffc00023f0b 0xb90f1f1ffc00023f

def z542 : W := mkw 0x302062b52b16c520 0x10302062b52b16c5 0x0000e3ff3f1fc7dd 0x0c0000e3ff3f1fc7

def z543 : W := mkw 0x002020a409064100 0x00002020a4090641 0x00e3e3ff3f1fc7dd 0xfe00e3e3ff3f1fc7

def z544 : W := mkw 0x370d4f6d786e9f40 0x08370d4f6d786e9f 0xff1ffffff8ffffbf 0xffff1ffffff8ffff

def z545 : W := mkw 0x0020b0a289036000 0x070020b0a2890360 0x00e0fce3cf03f8ce 0xdf00e0fce3cf03f8

def z546 : W := mkw 0x00b424e00da24810 0x4000b424e00da248 0x00fce0e30fe3c0ec 0xde00fce0e30fe3c0

def z547 : W := mkw 0xeefbfb9800000003 0xdbeefbfb98000000 0xffe3e31c00000000 0x62ffe3e31c000000

def z548 : W := mkw 0x706262912310c420 0x10706262912310c4 0xf0e0e3033703c74d 0xeef0e0e3033703c7

def z549 : W := mkw 0x2200db0000000000 0x802200db00000000 0x0000ff0000000000 0x080000ff00000000

def z550 : W := mkw 0x302062b52906c520 0x10302062b52906c5 0xf000e3ff3003c70d 0xeef000e3ff3003c7

def z551 : W := mkw 0x7042421522148520 0x1070424215221485 0xf0e3031f3f1c07d1 0xf6f0e3031f3f1c07

def z552 : W := mkw 0xc8d2000000000001 0x03c8d20000000000 0xf0e0000000000000 0x42f0e00000000000

def z553 : W := mkw 0x0409000000000000 0x0004090000000000 0x0f1f000000000000 0xb10f1f0000000000

def z554 : W := mkw 0x22b4fffa8da36812 0xdf22b4fffa8da368 0x00fcffffcfe3f8ee 0xdf00fcffffcfe3f8

def z555 : W := mkw 0x0000000400040100 0x0000000004000401 0x0003031c301c0711 0x200003031c301c07

def z556 : W := mkw 0x0000900280012000 0x0700009002800120 0x00001c00c0003802 0x0100001c00c00038

def z557 : W := mkw 0x0094044004a00810 0x400094044004a008 0x001c000000e00020 0x00001c000000e000

def z558 : W := mkw 0x9900000170000000 0x2099000001700000 0xff00000030000000 0x20ff000000300000

def z559 : W := mkw 0x1100000172580004 0x2011000001725800 0x00000000301c0010 0x0000000000301c00

def z560 : W := mkw 0xfbf2fb93f001b60b 0xf7fbf2fb93f001b6 0xffe0ff03f003ff0f 0xefffe0ff03f003ff

def z561 : W := mkw 0xff4b4b197000960b 0xb8ff4b4b19700096 0xff03031c30000701 0x20ff03031c300007

def z562 : W := mkw 0xd8f6b4e3afb36815 0x67d8f6b4e3afb368 0xf0fcfce3cfe3f8ee 0xdff0fcfce3cfe3f8

def z563 : W := mkw 0x11000027ffdec524 0x2011000027ffdec5 0x00000003ffffc7fd 0x0400000003ffffc7

def z564 : W := mkw 0x47df0d6c5efe1b45 0x0847df0d6c5efe1b 0x0fff1ffcfffe3ffb 0xbd0fff1ffcfffe3f

def z565 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00e3033001c705 0x62ff00e3033001c7

def z566 : W := mkw 0x0004044000000000 0x0000040440000000 0x001c1ce000000000 0x99001c1ce0000000

def z567 : W := mkw 0xefffffd850001203 0xdbefffffd8500012 0xfffffffcf0023f0b 0xfffffffffcf0023f

def z568 : W := mkw 0x00b4b4e00da36810 0x4400b4b4e00da368 0x00fcfce00fe3f8ee 0x1800fcfce00fe3f8

def z569 : W := mkw 0x44ff24d806d80007 0x5844ff24d806d800 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z570 : W := mkw 0x716262b7ffdec524 0x30716262b7ffdec5 0xf0e3e3ffffffc7fd 0xfef0e3e3ffffffc7

def z571 : W := mkw 0xddfb20a3ffda4005 0x23ddfb20a3ffda40 0xffffe0e3ffffc0fc 0xffffffe0e3ffffc0

def z572 : W := mkw 0xffdfdf6ffeffbf4d 0xafffdfdf6ffeffbf 0xffffffffffffffff 0xffffffffffffffff

def z573 : W := mkw 0x44ffb4fa8da36813 0x5f44ffb4fa8da368 0x00fffcffcfe3f8ee 0xdf00fffcffcfe3f8

def z574 : W := mkw 0xbf0ddf4bf069be48 0xafbf0ddf4bf069be 0xff1cff03f0e3ff2f 0xefff1cff03f0e3ff

def z575 : W := mkw 0xefffffd850681a43 0xdbefffffd850681a 0xfffffffcc0e03822 0xfbfffffffcc0e038

def z576 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1f1cfcc8fc38b2 0x110f1f1cfcc8fc38

def z577 : W := mkw 0x5042000122100000 0x0050420001221000 0xf0e0000307000040 0x42f0e00003070000

def z578 : W := mkw 0x2000d2000001a408 0x842000d2000001a4 0x0000e0000001c004 0x000000e0000001c0

def z579 : W := mkw 0x0499000004c80005 0x000499000004c800 0x001c000000e00020 0x00001c000000e000

def z580 : W := mkw 0x000000240906c520 0x00000000240906c5 0x000000000003c70d 0x00000000000003c7

def z581 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xfffc0003c7e00060 0x43fffc0003c7e000

def z582 : W := mkw 0x00b0b08285816010 0x4700b0b082858160 0x00e0fc03c703f84e 0xcf00e0fc03c703f8

def z583 : W := mkw 0x009494628da36810 0x47009494628da368 0x001c1c03cfe3f8ee 0x05001c1c03cfe3f8

def z584 : W := mkw 0x8f999902d4c9320d 0xa78f999902d4c932 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z585 : W := mkw 0xfb42db17f215b728 0xb7fb42db17f215b7 0xff03ff1ff01fff1f 0xefff03ff1ff01fff

def z586 : W := mkw 0x0004946288232800 0x0700049462882328 0x001cfce3c8e3f8ae 0xdf001cfce3c8e3f8

def z587 : W := mkw 0x9d090003f0480000 0x239d090003f04800 0xff1f0003f8fc00b0 0xf7ff1f0003f8fc00

def z588 : W := mkw 0x7042421522148520 0x1070424215221485 0xf003e31f301fc71d 0xeef003e31f301fc7

def z589 : W := mkw 0x0100000050001200 0x0001000000500012 0x00000000f0023f0b 0x0400000000f0023f

def z590 : W := mkw 0xcddb000050480001 0x03cddb0000504800 0xffff0000f8fc00b0 0xf7ffff0000f8fc00

def z591 : W := mkw 0xf8f26293a790c425 0x33f8f26293a790c4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z592 : W := mkw 0xd842000122100005 0x20d8420001221000 0xf000000000000000 0x00f0000000000000

def z593 : W := mkw 0x3000d203a001a400 0x073000d203a001a4 0xf000ff03f003ff0f 0xeff000ff03f003ff

def z594 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fce0e30fe1c0e4 0x5200fce0e30fe1c0

def z595 : W := mkw 0x20b4f6f68da7ed30 0x5720b4f6f68da7ed 0x00fcffffcfe3ffef 0xdf00fcffffcfe3ff

def z596 : W := mkw 0x0224bdec09277b50 0x4c0224bdec09277b 0x0000fffc0003ff0f 0x080000fffc0003ff

def z597 : W := mkw 0xdddf9443f6f92815 0x67dddf9443f6f928 0xffff1c03fffc38f2 0xf7ffff1c03fffc38

def z598 : W := mkw 0x0090000284800000 0x0300900002848000 0x00e0000307000040 0x4200e00003070000

def z599 : W := mkw 0x98000003a0000000 0x2398000003a00000 0xf000000300000000 0x42f0000003000000

def z600 : W := mkw 0x0100000050480000 0x0001000000504800 0x00000000f8fc00b0 0x0400000000f8fc00

def z601 : W := mkw 0x2000420000008400 0x0020004200000084 0x0000e3000003c70d 0x080000e3000003c7

def z602 : W := mkw 0x000000240b164120 0x00000000240b1641 0x000000000f1c00d0 0x00000000000f1c00

def z603 : W := mkw 0x170d0d6ff86fbf48 0x2c170d0d6ff86fbf 0x0f1f1ffff8ffffbf 0xbd0f1f1ffff8ffff

def z604 : W := mkw 0x1100000170009608 0x2011000001700096 0x0000000030000701 0x0000000000300007

def z605 : W := mkw 0xff4bdb03f259b60d 0xa7ff4bdb03f259b6 0xff03ff03f01fff1f 0xefff03ff03f01fff

def z606 : W := mkw 0xb8b4f6e3ada3ec18 0xe7b8b4f6e3ada3ec 0xf0fcfce3cfe3f8ee 0xdff0fcfce3cfe3f8

def z607 : W := mkw 0x756b62b57b5ec520 0x10756b62b57b5ec5 0xffffe3ffffffc7fd 0xffffffe3ffffffc7

def z608 : W := mkw 0xfeffffdba6900007 0xfbfeffffdba69000 0xffffffff07000040 0xfbffffffff070000

def z609 : W := mkw 0x64ff66d800000003 0x5864ff66d8000000 0xf0ffe3fc00000000 0xfaf0ffe3fc000000

def z610 : W := mkw 0x9d990003f6d80005 0x239d990003f6d800 0x0f1c0003fffc00f0 0x050f1c0003fffc00

def z611 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e303fc3f1c07d1 0x30f0e303fc3f1c07

def z612 : W := mkw 0x202062900100c420 0x10202062900100c4 0x0000e0000001c004 0x000000e0000001c0

def z613 : W := mkw 0x0094944284a12810 0x470094944284a128 0x001cfc03c0e3f82e 0xcf001cfc03c0e3f8

def z614 : W := mkw 0x0000000285816010 0x0400000002858160 0x000000030701c044 0x00000000030701c0

def z615 : W := mkw 0x0709092c586e1b40 0x080709092c586e1b 0x0f03031cf8fe3fbb 0x240f03031cf8fe3f

def z616 : W := mkw 0x0000000000000000 0x0000000000000000 0x000303fc00000000 0xb8000303fc000000

def z617 : W := mkw 0xff4bdb1bf001b60b 0xbfff4bdb1bf001b6 0xff03ff1ff003ff0f 0xefff03ff1ff003ff

def z618 : W := mkw 0xbb00db27f807b708 0xa7bb00db27f807b7 0xff03fffff81fff9f 0xffff03fffff81fff

def z619 : W := mkw 0x00000024086e0940 0x0000000024086e09 0x0000000008fc00b0 0x000000000008fc00

def z620 : W := mkw 0x8f9d9d4850681a43 0xcb8f9d9d4850681a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z621 : W := mkw 0x99b4b4e3fda36810 0x6799b4b4e3fda368 0xfffcfce3ffe3f8ee 0xfffffcfce3ffe3f8

def z622 : W := mkw 0x10000003a6900004 0x2010000003a69000 0x0000000307000040 0x0000000003070000

def z623 : W := mkw 0x00b4b4c285816010 0x4700b4b4c2858160 0x00fcfce30701c044 0xdb00fcfce30701c0

def z624 : W := mkw 0x66ffffd800000003 0xd866ffffd8000000 0x00fffffc00000000 0x1800fffffc000000

def z625 : W := mkw 0x009494628ca32810 0x47009494628ca328 0x001c1ce0c8e238aa 0x9d001c1ce0c8e238

def z626 : W := mkw 0x070d0d68586a1a40 0x08070d0d68586a1a 0x0f1c1ce0c8e238aa 0x9d0f1c1ce0c8e238

def z627 : W := mkw 0x060d0d6808220800 0x08060d0d68082208 0x0f1f1ffcc8e238aa 0xbd0f1f1ffcc8e238

def z628 : W := mkw 0x2204df6c0827bf48 0x8c2204df6c0827bf 0x0000fffc0003ff0f 0x080000fffc0003ff

def z629 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1c1c00f8fe3fbb 0x050f1c1c00f8fe3f

def z630 : W := mkw 0xbbb0fb83f581f618 0xe7bbb0fb83f581f6 0xffe0ff03f703ff4f 0xefffe0ff03f703ff

def z631 : W := mkw 0xeefffff80da24813 0xdbeefffff80da248 0xfffffffc0fe000e0 0xfbfffffffc0fe000

def z632 : W := mkw 0xaa004b0000000000 0x80aa004b00000000 0xff00030000000000 0x20ff000300000000

def z633 : W := mkw 0xffffffd97000960b 0xfbffffffd9700096 0xfffffffc30000701 0xfbfffffffc300007

def z634 : W := mkw 0x0509000050480000 0x0005090000504800 0x0f030000301c0010 0x200f030000301c00

def z635 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e3e0ff0f1dc0d4 0x52f0e3e0ff0f1dc0

def z636 : W := mkw 0x74ff66fd2b16c523 0x5874ff66fd2b16c5 0xf0ffe3ff3f1fc7dd 0xfef0ffe3ff3f1fc7

def z637 : W := mkw 0x2224ffe00923fe18 0xc42224ffe00923fe 0x0000ffe00003ff0f 0x080000ffe00003ff

def z638 : W := mkw 0x0709090c504c1340 0x080709090c504c13 0x0f1f031cf8fc07b1 0xb50f1f031cf8fc07

def z639 : W := mkw 0x202062b40906c520 0x10202062b40906c5 0x0003e3fc381fc79d 0xbc0003e3fc381fc7

def z640 : W := mkw 0xfeffffd920008403 0xdbfeffffd9200084 0xffffffff3003c70d 0xffffffffff3003c7

def z641 : W := mkw 0xeefffffc08261b43 0xdbeefffffc08261b 0xfffffffc00023f0b 0xfbfffffffc00023f

def z642 : W := mkw 0x44ff24fc086e0943 0x5844ff24fc086e09 0x00ff00fc08fc00b0 0x1000ff00fc08fc00

def z643 : W := mkw 0xfb42db03f211b608 0xa7fb42db03f211b6 0xffe3ff03ff1fffdf 0xffffe3ff03ff1fff

def z644 : W := mkw 0x0000002008220800 0x0000000020082208 0x00000000c8e238aa 0x0400000000c8e238

def z645 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf003e3fc301fc71d 0x28f003e3fc301fc7

def z646 : W := mkw 0x0200090c00041340 0x080200090c000413 0x0000031c00000701 0x000000031c000007

def z647 : W := mkw 0xaab4ffc000000000 0xc3aab4ffc0000000 0xfffcffe000000000 0xfbfffcffe0000000

def z648 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00fc03c001f806 0x43ff00fc03c001f8

def z649 : W := mkw 0x04bdb4ee8def6950 0x4f04bdb4ee8def69 0x00fffcffcffff8fe 0xdf00fffcffcffff8

def z650 : W := mkw 0xdfdf0d4bf6d80005 0x2bdfdf0d4bf6d800 0xffff1ffffffc00f0 0xffffff1ffffffc00

def z651 : W := mkw 0x0709090050481200 0x0007090900504812 0x0f1f1f00f8fe3fbb 0xbd0f1f1f00f8fe3f

def z652 : W := mkw 0x44db000286d80005 0x0344db000286d800 0x00ff0003cffc00f0 0xd700ff0003cffc00

def z653 : W := mkw 0x11000023fffb6814 0x2411000023fffb68 0x00000003fffff8fe 0x0400000003fffff8

def z654 : W := mkw 0x05090024584e0100 0x0005090024584e01 0x0f1f03fcf8fe07b9 0xbd0f1f03fcf8fe07

def z655 : W := mkw 0x00b4b4e008220800 0x4300b4b4e0082208 0x00fcfce0c8e238aa 0xdf00fcfce0c8e238

def z656 : W := mkw 0x002020a009024000 0x00002020a0090240 0x00e000e00f0000c0 0x1000e000e00f0000

def z657 : W := mkw 0x0000900000000000 0x0300009000000000 0x0000fc0000000000 0xcb0000fc00000000

def z658 : W := mkw 0x70f262b7af96c520 0x1370f262b7af96c5 0xf0ffe3ffffffc7fd 0xfff0ffe3ffffffc7

def z659 : W := mkw 0xccdb000284800001 0x03ccdb0002848000 0xffff0003cfe000e0 0xf7ffff0003cfe000

def z660 : W := mkw 0x0100000050000000 0x0001000000500000 0x0f000000f0000000 0xa50f000000f00000

def z661 : W := mkw 0x0200090000001200 0x0002000900000012 0x00001f0000023f0b 0x0800001f0000023f

def z662 : W := mkw 0xbb20fbb7f907f728 0xb7bb20fbb7f907f7 0xff00fffff003ff0f 0xefff00fffff003ff

def z663 : W := mkw 0x01000024586e1b40 0x0001000024586e1b 0x000303fcf8fe3fbb 0xbc000303fcf8fe3f

def z664 : W := mkw 0x0200990000013208 0x8402009900000132 0x00001c0000003802 0x0000001c00000038

def z665 : W := mkw 0xfbf6fff7ffb7ff38 0xf7fbf6fff7ffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z666 : W := mkw 0x706666f52b36cd20 0x10706666f52b36cd 0xf0ffffffffffffff 0xfff0ffffffffffff

def z667 : W := mkw 0x8e9d9d4a84a12813 0xcf8e9d9d4a84a128 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z668 : W := mkw 0x4062209000000000 0x1040622090000000 0x00e300fc00000000 0x1000e300fc000000

def z669 : W := mkw 0xf8f2f2912310c423 0xd3f8f2f2912310c4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z670 : W := mkw 0x8b949d42d4a13a18 0xe78b949d42d4a13a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z671 : W := mkw 0xdd4b0003f6d80005 0x20dd4b0003f6d800 0xff030003fffc00f0 0x24ff030003fffc00

def z672 : W := mkw 0x50d20003a6900000 0x0350d20003a69000 0xf0ff0003fffc00f0 0xf7f0ff0003fffc00

def z673 : W := mkw 0x0709090c504c1340 0x080709090c504c13 0x0f031f1cf01e3f1b 0xad0f031f1cf01e3f

def z674 : W := mkw 0x01040464586e1b40 0x0001040464586e1b 0x001c1ce0f8fe3fbb 0x9d001c1ce0f8fe3f

def z675 : W := mkw 0xbb00db0170009608 0xa3bb00db01700096 0xff00ff0030000701 0xebff00ff00300007

def z676 : W := mkw 0xeefffffc0906c523 0xdbeefffffc0906c5 0xfffffffc0003c70d 0xfbfffffffc0003c7

def z677 : W := mkw 0xcfdf0d6c586e1b41 0x0bcfdf0d6c586e1b 0xffff1ffcf8fe3fbb 0xffffff1ffcf8fe3f

def z678 : W := mkw 0xffffffe3fffbfe1d 0xe7ffffffe3fffbfe 0xffffffe3ffffffff 0xffffffffe3ffffff

def z679 : W := mkw 0xecfff6d800000003 0xdbecfff6d8000000 0xf0ffe0fc00000000 0x52f0ffe0fc000000

def z680 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1c1ffcc0e23f2b 0x090f1c1ffcc0e23f

def z681 : W := mkw 0xeefffff809024003 0xdbeefffff8090240 0xffffffff0f03c0cc 0xffffffffff0f03c0

def z682 : W := mkw 0x2020f29000000002 0xd02020f290000000 0x0000e00000000000 0x000000e000000000

def z683 : W := mkw 0xbfbdffeffdefff58 0xefbfbdffeffdefff 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x9b000903f0001200 0x239b000903f00012 0xff001f03f0023f0b 0xefff001f03f0023f

def z685 : W := mkw 0x9b009903f001b608 0xa79b009903f001b6 0x0f001c03f003ff0f 0x050f001c03f003ff

def z686 : W := mkw 0x000000000001b608 0x04000000000001b6 0x000000000003ff0f 0x00000000000003ff

def z687 : W := mkw 0x406220b40b164120 0x10406220b40b1641 0x00e303fc3f1e07d9 0xbc00e303fc3f1e07

def z688 : W := mkw 0x506220b52b16c520 0x10506220b52b16c5 0x00e300ff3f1fc7dd 0x1400e300ff3f1fc7

def z689 : W := mkw 0xd9d20003f6d80005 0x23d9d20003f6d800 0xf0e00003fffc00f0 0x46f0e00003fffc00

def z690 : W := mkw 0x7042420122108400 0x0070424201221084 0xf0e3e3033f1fc7dd 0xfef0e3e3033f1fc7

def z691 : W := mkw 0x11000023fda3fe18 0x2411000023fda3fe 0x00000003ffe3ffef 0x0400000003ffe3ff

def z692 : W := mkw 0xf862f2b7ab17e528 0xb7f862f2b7ab17e5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z693 : W := mkw 0xfbd2db03f691b60d 0xa7fbd2db03f691b6 0xffe0ff03f703ff4f 0xefffe0ff03f703ff

def z694 : W := mkw 0xfd4b4215725c8525 0x30fd4b4215725c85 0xff03031c301c0711 0x20ff03031c301c07

def z695 : W := mkw 0x0004046008220800 0x0000040460082208 0x001c00e008e000a0 0x10001c00e008e000

def z696 : W := mkw 0xbb00db23fda3fe18 0xa7bb00db23fda3fe 0xff00ff03ffe3ffef 0xefff00ff03ffe3ff

def z697 : W := mkw 0xab00db02d001b608 0xa7ab00db02d001b6 0x0f00ff00c003ff0f 0x090f00ff00c003ff

def z698 : W := mkw 0xfffffffbfda3fe1b 0xfffffffffbfda3fe 0xffffffffffe3ffef 0xffffffffffffe3ff

def z699 : W := mkw 0xaab4ffe28da36810 0xc7aab4ffe28da368 0xfffcffe3cfe3f8ee 0xfffffcffe3cfe3f8

def z700 : W := mkw 0x100000012310c420 0x00100000012310c4 0x000000030701c044 0x00000000030701c0

def z701 : W := mkw 0x040d046c086e0940 0x08040d046c086e09 0x001f03fc38fe07b9 0xbc001f03fc38fe07

def z702 : W := mkw 0xbf9ddf4bf001b60b 0xefbf9ddf4bf001b6 0xff1cff03f003ff0f 0xefff1cff03f003ff

def z703 : W := mkw 0xfffffffffefe1b47 0xfbfffffffffefe1b 0xfffffffffffe3ffb 0xfffffffffffffe3f

def z704 : W := mkw 0x606262b009024000 0x10606262b0090240 0xf0e3e3ff0f03c0cc 0xfef0e3e3ff0f03c0

def z705 : W := mkw 0x99900003f4800000 0x2399900003f48000 0xfffc0003ffe000e0 0xf7fffc0003ffe000

def z706 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x001cfce0c0e3f82e 0x09001cfce0c0e3f8

def z707 : W := mkw 0xeeffffd804a00813 0xdbeeffffd804a008 0xfffffffc00e00020 0xfbfffffffc00e000

def z708 : W := mkw 0xdd6fb4e17b7b6815 0x64dd6fb4e17b7b68 0xff03fce0301ff81e 0x28ff03fce0301ff8

def z709 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffffc30020709 0xfffffffffc300207

def z710 : W := mkw 0x00b4b4ee8da76950 0x4f00b4b4ee8da769 0x00fcfcffcfe3f8ee 0xdf00fcfcffcfe3f8

def z711 : W := mkw 0x88b4b4e28da36810 0x4788b4b4e28da368 0xfffcfce3cfe3f8ee 0xfffffcfce3cfe3f8

def z712 : W := mkw 0x44ff24fc0ffe4970 0x5844ff24fc0ffe49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z713 : W := mkw 0xeeffffda85816013 0xdfeeffffda858160 0xffffffffc703f84e 0xffffffffffc703f8

def z714 : W := mkw 0xdddb0003f6d80005 0x20dddb0003f6d800 0xffff0003fffc00f0 0x34ffff0003fffc00

def z715 : W := mkw 0x55ff24dbf001b60b 0x7c55ff24dbf001b6 0x00ff00fff003ff0f 0x1400ff00fff003ff

def z716 : W := mkw 0x66ffffd800000000 0x5b66ffffd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z717 : W := mkw 0xeeffffd800201a43 0xdbeeffffd800201a 0xfffffffc00003802 0xfbfffffffc000038

def z718 : W := mkw 0x009494628ca32800 0x07009494628ca328 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z719 : W := mkw 0xeeffffd804c80007 0xdbeeffffd804c800 0xfffffffc00e00020 0xfbfffffffc00e000

def z720 : W := mkw 0x11000027f807b708 0x2411000027f807b7 0x00000003f81fff9f 0x0400000003f81fff

def z721 : W := mkw 0xeeffffda8001200b 0xffeeffffda800120 0xfffffffc00000000 0xfbfffffffc000000

def z722 : W := mkw 0x0024b4e009236810 0x440024b4e0092368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z723 : W := mkw 0xe9f2f2b4586e1b43 0xd3e9f2f2b4586e1b 0xf0e0e000f8fe3fbb 0x46f0e0e000f8fe3f

def z724 : W := mkw 0x050d0464586e0900 0x00050d0464586e09 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z725 : W := mkw 0x2224fffc09277b52 0xdc2224fffc09277b 0x0000fffc0003ff0f 0x080000fffc0003ff

def z726 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fcffe3ffe3ffef 0xff00fcffe3ffe3ff

def z727 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff0303fffe07f9 0xffffff0303fffe07

def z728 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff03fffff003ff0f 0xffff03fffff003ff

def z729 : W := mkw 0x00b4b4c285a16810 0x4700b4b4c285a168 0x00fcfce3c7e1f866 0xdb00fcfce3c7e1f8

def z730 : W := mkw 0x776f6fd97378de60 0x18776f6fd97378de 0xfffcfc03c7e1f866 0x43fffcfc03c7e1f8

def z731 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e3e3ff371fc75d 0x6af0e3e3ff371fc7

def z732 : W := mkw 0xbb00db017001b608 0xa4bb00db017001b6 0xff00ff00f003ff0f 0xadff00ff00f003ff

def z733 : W := mkw 0xbbb46fe17da2de18 0xe0bbb46fe17da2de 0xfffc03e03fe007e1 0x30fffc03e03fe007

def z734 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff03fffffc00f0 0xffffff03fffffc00

def z735 : W := mkw 0x62626b9000000000 0x1062626b90000000 0xffe3fffc00000000 0xfbffe3fffc000000

def z736 : W := mkw 0xadb962b6ddcec525 0x33adb962b6ddcec5 0x0f1ce3fcc0e3c72d 0x090f1ce3fcc0e3c7

def z737 : W := mkw 0x11000027ffdff72c 0x2411000027ffdff7 0x00000003ffffffff 0x0400000003ffffff

def z738 : W := mkw 0xaebdffd800000003 0xdbaebdffd8000000 0xff1cfffc00000000 0xebff1cfffc000000

def z739 : W := mkw 0x3324ffdbf6d80006 0xf83324ffdbf6d800 0x0000fffffffc00f0 0x0c0000fffffffc00

def z740 : W := mkw 0x666b6b9800000000 0x18666b6b98000000 0xffe3e3fc00000000 0xfaffe3e3fc000000

def z741 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0fff1ffffffe3ffb 0xff0fff1ffffffe3f

def z742 : W := mkw 0x99900003f6d80004 0x2399900003f6d800 0xfffc0003fffc00f0 0xf7fffc0003fffc00

def z743 : W := mkw 0x44ff24ec0ffe4955 0x4844ff24ec0ffe49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z744 : W := mkw 0xab00db02d0013200 0x87ab00db02d00132 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z745 : W := mkw 0x70d6d657a6b5ad30 0x5770d6d657a6b5ad 0xf01f1f1cf0fc3f33 0x21f01f1f1cf0fc3f

def z746 : W := mkw 0xeeff6fd800000001 0x1beeff6fd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z747 : W := mkw 0xdddb9003f6d80007 0xe3dddb9003f6d800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z748 : W := mkw 0xff4b4b15725c972d 0xb0ff4b4b15725c97 0xff03031c301c0711 0x20ff03031c301c07

def z749 : W := mkw 0xbb90db03f001b608 0xa7bb90db03f001b6 0xfffcff03f003ff0f 0xfffffcff03f003ff

def z750 : W := mkw 0xbb00db03f691b60c 0xa7bb00db03f691b6 0xff00ff03f703ff4f 0xefff00ff03f703ff

def z751 : W := mkw 0x55ff24dbf6d80007 0x7855ff24dbf6d800 0x00ff00fffffc00f0 0x1400ff00fffffc00

def z752 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xffe0ff03ff03ffcf 0xffffe0ff03ff03ff

def z753 : W := mkw 0xeeffffd80100c423 0xdbeeffffd80100c4 0xfffffffc0001c004 0xfbfffffffc0001c0

def z754 : W := mkw 0xba00db012001b608 0x87ba00db012001b6 0xff00ff033003ff0f 0xefff00ff033003ff

def z755 : W := mkw 0x009090228da36810 0x07009090228da368 0x00fcfc03cfe3f8ee 0xdf00fcfc03cfe3f8

def z756 : W := mkw 0x110000257b5ed760 0x00110000257b5ed7 0x000000033f1fc7dd 0x04000000033f1fc7

def z757 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e3ffffff1fffdf 0xfff0e3ffffff1fff

def z758 : W := mkw 0x666fffd800000002 0xd8666fffd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z759 : W := mkw 0xdddb0003f6d9a40d 0x27dddb0003f6d9a4 0xffff0003fffdc0f4 0xf7ffff0003fffdc0

def z760 : W := mkw 0x00b4b4e009224800 0x4300b4b4e0092248 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z761 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xffff1ffc00000000 0x31ffff1ffc000000

def z762 : W := mkw 0xee4b4b3a8da36813 0x9cee4b4b3a8da368 0xff03031fcfe3f8ee 0x24ff03031fcfe3f8

def z763 : W := mkw 0xbb90db03f6d9b60c 0xa7bb90db03f6d9b6 0xfffcff03ffffffff 0xfffffcff03ffffff

def z764 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fcfce3cfe1f8e6 0x5300fcfce3cfe1f8

def z765 : W := mkw 0x00b4b4e68da76910 0x4700b4b4e68da769 0x00fcfce3ffffffff 0xdf00fcfce3ffffff

def z766 : W := mkw 0xdddb000176d80005 0x20dddb000176d800 0xffff00033ffc00f0 0xf6ffff00033ffc00

def z767 : W := mkw 0xee4f4f5800000003 0x98ee4f4f58000000 0xff031ffc00000000 0x28ff031ffc000000

def z768 : W := mkw 0x2224fff40927ff38 0xd42224fff40927ff 0x0000fffc0003ff0f 0x080000fffc0003ff

def z769 : W := mkw 0x2224fffc0927ed32 0xdc2224fffc0927ed 0x0000fffc0003ff0f 0x080000fffc0003ff

def z770 : W := mkw 0x66dbdb0006d9b60d 0x8466dbdb0006d9b6 0x00ffff000fffffff 0x1800ffff000fffff

def z771 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00ff033003ff0f 0x6aff00ff033003ff

def z772 : W := mkw 0xbb00db017001b608 0xa4bb00db017001b6 0xff00ff033003ff0f 0xeeff00ff033003ff

def z773 : W := mkw 0x00b4b4e68da76910 0x4700b4b4e68da769 0x00fffcffcffff8fe 0xdf00fffcffcffff8

def z774 : W := mkw 0x0024b4e289236800 0x070024b4e2892368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z775 : W := mkw 0xcb62b9b6db177328 0xb7cb62b9b6db1773 0x0fe31cfccf1c38d2 0x110fe31cfccf1c38

def z776 : W := mkw 0x9e9d9d6d2b16c523 0xcb9e9d9d6d2b16c5 0x0f1c1c033f1fc7dd 0x050f1c1c033f1fc7

def z777 : W := mkw 0x88b4b4e28da36815 0x6788b4b4e28da368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z778 : W := mkw 0xff4b4b1d725c9763 0x98ff4b4b1d725c97 0xff03031c301c0711 0x20ff03031c301c07

def z779 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffffe003ffffc0fc 0xffffffe003ffffc0

def z780 : W := mkw 0xdcdb0003a6900001 0x03dcdb0003a69000 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z781 : W := mkw 0xbb00db03f4c9b60c 0xa7bb00db03f4c9b6 0xff00ff03f0e3ff2f 0xefff00ff03f0e3ff

def z782 : W := mkw 0x11000027fb16c520 0x2011000027fb16c5 0x00000003ff1fc7dd 0x0400000003ff1fc7

def z783 : W := mkw 0x072929ac594e5340 0x08072929ac594e53 0x0fe3e3ff3f1fc7dd 0xfe0fe3e3ff3f1fc7

def z784 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1f1ffcf8fc3fb3 0x310f1f1ffcf8fc3f

def z785 : W := mkw 0xd9d20003f6900000 0x23d9d20003f69000 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z786 : W := mkw 0x664f4f5800000000 0x18664f4f58000000 0xff1f1ffc00000000 0xb9ff1f1ffc000000

def z787 : W := mkw 0xff4b4b0d725c974d 0xa8ff4b4b0d725c97 0xff03031c301c0711 0x20ff03031c301c07

def z788 : W := mkw 0x11000027f827bf48 0x2411000027f827bf 0x00000003f003ff0f 0x0400000003f003ff

def z789 : W := mkw 0xeefbfb9000000001 0x93eefbfb90000000 0xfffffffc00000000 0xfbfffffffc000000

def z790 : W := mkw 0x704646752a368d20 0x10704646752a368d 0xf01f1ffcf8fe3fbb 0xbdf01f1ffcf8fe3f

def z791 : W := mkw 0xdddb9003f6d92005 0x27dddb9003f6d920 0xffff1c03fffc38f2 0xf7ffff1c03fffc38

def z792 : W := mkw 0xeeffffda84800003 0xdbeeffffda848000 0xfffffffcc0e00020 0xfbfffffffcc0e000

def z793 : W := mkw 0xeeffffda86d80007 0xdbeeffffda86d800 0xffffffffcffc00f0 0xffffffffffcffc00

def z794 : W := mkw 0x2224fffc0926df62 0xd82224fffc0926df 0x0000fffc0003ff0f 0x080000fffc0003ff

def z795 : W := mkw 0x8f9d9d4ad4e93a4d 0xaf8f9d9d4ad4e93a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z796 : W := mkw 0xf8f2f293a791e435 0x77f8f2f293a791e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z797 : W := mkw 0x2224fffc0927ff68 0x9c2224fffc0927ff 0x0000fffc0003ff0f 0x080000fffc0003ff

def z798 : W := mkw 0xecfbf29000000003 0xd3ecfbf290000000 0xffffe3fc00000000 0xfbffffe3fc000000

def z799 : W := mkw 0xeeffffd802100003 0xdbeeffffd8021000 0xfffffffc0f1c00d0 0xfbfffffffc0f1c00

def z800 : W := mkw 0xdad60d6faeb61b45 0x2bdad60d6faeb61b 0xf0e01fff07023f4b 0x4af0e01fff07023f

def z801 : W := mkw 0xea66ffd800000002 0xdbea66ffd8000000 0xffe3fffc00000000 0xfbffe3fffc000000

def z802 : W := mkw 0xdcdb000126d80005 0x03dcdb000126d800 0xffff00033ffc00f0 0xf7ffff00033ffc00

def z803 : W := mkw 0xeeffffda84a12813 0xdfeeffffda84a128 0xffffffffc0e3f82e 0xffffffffffc0e3f8

def z804 : W := mkw 0x07b9b98ed5cd7350 0x4f07b9b98ed5cd73 0x0fe3e31f371dc755 0x620fe3e31f371dc7

def z805 : W := mkw 0x44ff24f40ffe4935 0x5044ff24f40ffe49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z806 : W := mkw 0x11000027fede0104 0x2011000027fede01 0x00000003fffe07f9 0x0400000003fffe07

def z807 : W := mkw 0x44ff24fc0b7e4963 0x5844ff24fc0b7e49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z808 : W := mkw 0xeeffffd800001203 0xdbeeffffd8000012 0xfffffffc00023f0b 0xfbfffffffc00023f

def z809 : W := mkw 0xdddb0003f6d9320d 0x27dddb0003f6d932 0xffff0003fffc38f2 0xf7ffff0003fffc38

def z810 : W := mkw 0xff4b4b197258960f 0xb8ff4b4b19725896 0xff03031c301c0711 0x20ff03031c301c07

def z811 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xffffffff0f0000c0 0xffffffffff0f0000

def z812 : W := mkw 0x00b4b4c285a16810 0x4700b4b4c285a168 0x00fcfc03c7e3f86e 0xcf00fcfc03c7e3f8

def z813 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00ff03c003ff0f 0x4bff00ff03c003ff

def z814 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xfffc0003fffc00f0 0x47fffc0003fffc00

def z815 : W := mkw 0xeeffffd801016013 0xdfeeffffd8010160 0xfffffffc0001c004 0xfbfffffffc0001c0

def z816 : W := mkw 0xbb00db0170009600 0x83bb00db01700096 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z817 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xff1ffffc00000000 0x29ff1ffffc000000

def z818 : W := mkw 0xbb004b03f0009600 0x23bb004b03f00096 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z819 : W := mkw 0x3300db017001b608 0x843300db017001b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z820 : W := mkw 0xecfff6d800000003 0xdbecfff6d8000000 0xffffe0fc00000000 0xf3ffffe0fc000000

def z821 : W := mkw 0xeeffffd800012003 0xdfeeffffd8000120 0xfffffffc0003f80e 0xfbfffffffc0003f8

def z822 : W := mkw 0xdddb0003f6d88405 0x23dddb0003f6d884 0xffff0003ffffc7fd 0xf7ffff0003ffffc7

def z823 : W := mkw 0xeefbfb9800000003 0xdbeefbfb98000000 0xffe3e3fc00000000 0xfaffe3e3fc000000

def z824 : W := mkw 0x99009003f001b608 0x2799009003f001b6 0xff00fc03f003ff0f 0xefff00fc03f003ff

def z825 : W := mkw 0xcddb0002d6d80005 0x23cddb0002d6d800 0xffff0000cffc00f0 0xf3ffff0000cffc00

def z826 : W := mkw 0x2224fffc0927ff70 0x5c2224fffc0927ff 0x0000fffc0003ff0f 0x080000fffc0003ff

def z827 : W := mkw 0x11000027ffff7b54 0x2411000027ffff7b 0x00000003ffffffff 0x0400000003ffffff

def z828 : W := mkw 0xaa00db0000000000 0x83aa00db00000000 0xff03fffc00000000 0xfbff03fffc000000

def z829 : W := mkw 0x8f9d9d4ad4c9320f 0xef8f9d9d4ad4c932 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z830 : W := mkw 0xf8f2f293a791e42d 0xb7f8f2f293a791e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z831 : W := mkw 0x00b424e00da24810 0x4000b424e00da248 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z832 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0ffe3ffffffc7fd 0xfff0ffe3ffffffc7

def z833 : W := mkw 0x706262952314c520 0x10706262952314c5 0xf0e3e3ff371dc755 0xfaf0e3e3ff371dc7

def z834 : W := mkw 0xee4f4f5800000003 0x98ee4f4f58000000 0xff1f03fc00000000 0x30ff1f03fc000000

def z835 : W := mkw 0xea626b9000000000 0x90ea626b90000000 0xffe3e3fc00000000 0xfaffe3e3fc000000

def z836 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00fc03f003ff0f 0x47ff00fc03f003ff

def z837 : W := mkw 0xeeffffd806900007 0xdbeeffffd8069000 0xfffffffc07000040 0xfbfffffffc070000

def z838 : W := mkw 0x00b4b4e28da36810 0x4400b4b4e28da368 0x00fcfce3cfe3f8ee 0x1c00fcfce3cfe3f8

def z839 : W := mkw 0xeeffffda80012003 0xdfeeffffda800120 0xffffffff0001c004 0xfbffffffff0001c0

def z840 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fcfc03cfe3f8ee 0x4700fcfc03cfe3f8

def z841 : W := mkw 0x002424e28da36810 0x04002424e28da368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z842 : W := mkw 0xbb00db03f211b608 0xa7bb00db03f211b6 0xff00ff03ff1fffdf 0xefff00ff03ff1fff

def z843 : W := mkw 0x11000027ffffff70 0x0411000027ffffff 0x00000003ffffffff 0x0400000003ffffff

def z844 : W := mkw 0x606262b409064100 0x10606262b4090641 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z845 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fcfce3c7e3f86e 0x4b00fcfce3c7e3f8

def z846 : W := mkw 0xaa04df4800000000 0x8baa04df48000000 0xff00fffc00000000 0xebff00fffc000000

def z847 : W := mkw 0xeeff6fd800000003 0xd8eeff6fd8000000 0xffff1ffc00000000 0xb9ffff1ffc000000

def z848 : W := mkw 0xecfff6d000000001 0x53ecfff6d0000000 0xfffffffc00000000 0xfbfffffffc000000

def z849 : W := mkw 0xf8f2f293a691a40f 0xf7f8f2f293a691a4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z850 : W := mkw 0x44ff24fc0fb64933 0x5844ff24fc0fb649 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z851 : W := mkw 0xeeff6fd800000003 0xdbeeff6fd8000000 0xffff03fc00000000 0xf3ffff03fc000000

def z852 : W := mkw 0xff4b4b1d725c9765 0x38ff4b4b1d725c97 0xff03031c301c0711 0x20ff03031c301c07

def z853 : W := mkw 0xeeffffd80001320b 0xdfeeffffd8000132 0xfffffffc00003802 0xfbfffffffc000038

def z854 : W := mkw 0xeeffffd800212813 0xdfeeffffd8002128 0xfffffffc00003802 0xfbfffffffc000038

def z855 : W := mkw 0xbc0dd66fa86fad48 0xafbc0dd66fa86fad 0xf01fe0ff08fdc0b4 0x52f01fe0ff08fdc0

def z856 : W := mkw 0x8f9d9d4ad4e93a58 0xef8f9d9d4ad4e93a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z857 : W := mkw 0x03040d6458261b00 0x0003040d6458261b 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z858 : W := mkw 0x9d990003f4c80000 0x239d990003f4c800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z859 : W := mkw 0x11000027ffffed34 0x2411000027ffffed 0x00000003ffffffff 0x0400000003ffffff

def z860 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1ffffff8ffffbf 0xff0f1ffffff8ffff

def z861 : W := mkw 0xae0d4f4800000000 0x88ae0d4f48000000 0xff1f1ffc00000000 0xb9ff1f1ffc000000

def z862 : W := mkw 0xdddb9003f6d9b60d 0x27dddb9003f6d9b6 0xfffffc03ffffffff 0xfffffffc03ffffff

def z863 : W := mkw 0x060d0d6c08260900 0x08060d0d6c082609 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z864 : W := mkw 0xeefb6b9800000003 0x9beefb6b98000000 0xffffe3fc00000000 0xfbffffe3fc000000

def z865 : W := mkw 0xccdf044800000001 0x0bccdf0448000000 0xffff00fc00000000 0xf3ffff00fc000000

def z866 : W := mkw 0xeeffffd801004003 0xdbeeffffd8010040 0xffffffff0701c044 0xfbffffffff0701c0

def z867 : W := mkw 0xccffb4d800000003 0x5bccffb4d8000000 0xfffffcfc00000000 0xfbfffffcfc000000

def z868 : W := mkw 0xae9ddf4800000003 0xcbae9ddf48000000 0xff1ffffc00000000 0xfbff1ffffc000000

def z869 : W := mkw 0xbb00db03f049b608 0xa7bb00db03f049b6 0xff00ff03f8ffffbf 0xefff00ff03f8ffff

def z870 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffcfc00000000 0x53fffffcfc000000

def z871 : W := mkw 0x554b0003f6d80004 0x20554b0003f6d800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z872 : W := mkw 0x464f0d4800000000 0x08464f0d48000000 0xffff1ffc00000000 0xfbffff1ffc000000

def z873 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xffe3fffc00000000 0x6affe3fffc000000

def z874 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00fffce3fffff8fe 0xff00fffce3fffff8

def z875 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff0000fffc00f0 0x31ffff0000fffc00

def z876 : W := mkw 0xeeffffda85a16813 0xdfeeffffda85a168 0xffffffffc7e1f866 0xfbffffffffc7e1f8

def z877 : W := mkw 0xdd4b0003f2580000 0x23dd4b0003f25800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z878 : W := mkw 0x11000027fffedf64 0x2011000027fffedf 0x00000003ffffffff 0x0400000003ffffff

def z879 : W := mkw 0xf8f2f293a791e433 0xd7f8f2f293a791e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z880 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff0003cffc00f0 0x53ffff0003cffc00

def z881 : W := mkw 0xab00db02d001b608 0xa7ab00db02d001b6 0xff00ff00c003ff0f 0xebff00ff00c003ff

def z882 : W := mkw 0x3324ffdbf001b60a 0xfc3324ffdbf001b6 0x0000fffff003ff0f 0x0c0000fffff003ff

def z883 : W := mkw 0x070d0d6c596e5b40 0x08070d0d6c596e5b 0x0f1f1fffffffffff 0xbd0f1f1fffffffff

def z884 : W := mkw 0xbb90db03f481b608 0xa7bb90db03f481b6 0xff1cff03f0e3ff2f 0xefff1cff03f0e3ff

def z885 : W := mkw 0xbb00db03f259b60c 0xa7bb00db03f259b6 0xff00ff03f01fff1f 0xefff00ff03f01fff

def z886 : W := mkw 0x2224ffec0927ff58 0xcc2224ffec0927ff 0x0000fffc0003ff0f 0x080000fffc0003ff

def z887 : W := mkw 0xee6fffd800000003 0xd8ee6fffd8000000 0xffe3fffc00000000 0xfaffe3fffc000000

def z888 : W := mkw 0x00b4b4c285a16810 0x4700b4b4c285a168 0x00fcfc03cfe1f8e6 0xd700fcfc03cfe1f8

def z889 : W := mkw 0xee6f6fd800000003 0xd8ee6f6fd8000000 0xff0303fc00000000 0x20ff0303fc000000

def z890 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff1c03fffe38fa 0xffffff1c03fffe38

def z891 : W := mkw 0xeedfdf5800000003 0xdbeedfdf58000000 0xff1f1ffc00000000 0xb9ff1f1ffc000000

def z892 : W := mkw 0xceffbdd800000003 0xdbceffbdd8000000 0xffff1cfc00000000 0xf3ffff1cfc000000

def z893 : W := mkw 0xdddb0003f6d92005 0x27dddb0003f6d920 0xffff0003fffff8fe 0xf7ffff0003fffff8

def z894 : W := mkw 0xeeffffd804800003 0xdbeeffffd8048000 0xfffffffc0fe000e0 0xfbfffffffc0fe000

def z895 : W := mkw 0xbb00db03f481b608 0xa7bb00db03f481b6 0xff00ff03ffe3ffef 0xefff00ff03ffe3ff

def z896 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff00ff00f003ff0f 0x29ff00ff00f003ff

def z897 : W := mkw 0xeeffffd800680843 0xdbeeffffd8006808 0xfffffffc00e00020 0xfbfffffffc00e000

def z898 : W := mkw 0xee6bfb9800000003 0x9bee6bfb98000000 0xffe3fffc00000000 0xfbffe3fffc000000

def z899 : W := mkw 0xdddb0003f6d8960d 0x23dddb0003f6d896 0xffff0003fffc07f1 0xf7ffff0003fffc07

def z900 : W := mkw 0x11000027fefe0944 0x2011000027fefe09 0x00000003fffc00f0 0x0400000003fffc00

def z901 : W := mkw 0x506220a52b164100 0x00506220a52b1641 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z902 : W := mkw 0x11000027ffb7ff38 0x2411000027ffb7ff 0x00000003ffffffff 0x0400000003ffffff

def z903 : W := mkw 0x11000027f907f728 0x2411000027f907f7 0x00000003f003ff0f 0x0400000003f003ff

def z904 : W := mkw 0xe862629000000000 0x13e8626290000000 0xffe3e3fc00000000 0xfbffe3e3fc000000

def z905 : W := mkw 0xccdb000006d80005 0x00ccdb000006d800 0xffff00000ffc00f0 0x30ffff00000ffc00

def z906 : W := mkw 0xeedfdf4800000001 0x8beedfdf48000000 0xfffffffc00000000 0xfbfffffffc000000

def z907 : W := mkw 0xaa00db000001b608 0x84aa00db000001b6 0xff00ff000003ff0f 0x28ff00ff000003ff

def z908 : W := mkw 0x33004b03f001b608 0x2433004b03f001b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z909 : W := mkw 0xccff24d800000003 0x58ccff24d8000000 0xffff00fc00000000 0x30ffff00fc000000

def z910 : W := mkw 0xceffbdc800000001 0x4bceffbdc8000000 0xfffffffc00000000 0xfbfffffffc000000

def z911 : W := mkw 0x00b4b4e28da36810 0x4700b4b4e28da368 0x00ffffffcfe3f8ee 0xff00ffffffcfe3f8

def z912 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xffffffff0003c00c 0xffffffffff0003c0

def z913 : W := mkw 0xdddb9003f6d9200d 0xa7dddb9003f6d920 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z914 : W := mkw 0xae2dffd800000002 0xdbae2dffd8000000 0xff1ffffc00000000 0xfbff1ffffc000000

def z915 : W := mkw 0xee6b6b9800000003 0x98ee6b6b98000000 0xffe303fc00000000 0x30ffe303fc000000

def z916 : W := mkw 0xee6fffd800000003 0xdbee6fffd8000000 0xff03fffc00000000 0xebff03fffc000000

def z917 : W := mkw 0x55db0003f6d80000 0x0355db0003f6d800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z918 : W := mkw 0x8f9d9d4ad4e93a53 0xcf8f9d9d4ad4e93a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z919 : W := mkw 0xeeffffda84812003 0xdfeeffffda848120 0xffffffffcfe3f8ee 0xffffffffffcfe3f8

def z920 : W := mkw 0xeeffffda80012003 0xdfeeffffda800120 0xfffffffcc0003802 0xfbfffffffcc00038

def z921 : W := mkw 0xdddb000176d80005 0x23dddb000176d800 0xffff00003ffc00f0 0xf3ffff00003ffc00

def z922 : W := mkw 0xecff66d800000003 0x5becff66d8000000 0xffffe3fc00000000 0xfbffffe3fc000000

def z923 : W := mkw 0xeeffffda84812013 0xdfeeffffda848120 0xfffffffc00000000 0xfbfffffffc000000

def z924 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffffc381c0090 0xfffffffffc381c00

def z925 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffffcc8e000a0 0xfffffffffcc8e000

def z926 : W := mkw 0xcddb000056d80005 0x03cddb000056d800 0xffff0000fffc00f0 0xf7ffff0000fffc00

def z927 : W := mkw 0xeeffffd800000003 0xd8eeffffd8000000 0xfffffffc00000000 0x38fffffffc000000

def z928 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xffffe3fc00000000 0x72ffffe3fc000000

def z929 : W := mkw 0xee6f6fd800000003 0x98ee6f6fd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z930 : W := mkw 0xeeffffda84800007 0xfbeeffffda848000 0xfffffffc00000000 0xfbfffffffc000000

def z931 : W := mkw 0x302062a52906c500 0x00302062a52906c5 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z932 : W := mkw 0xeeffffda8001b60b 0xdfeeffffda8001b6 0xffffffffc003ff0f 0xffffffffffc003ff

def z933 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff03ff03f81fff9f 0xffff03ff03f81fff

def z934 : W := mkw 0x260d4f4800000000 0x08260d4f48000000 0xff1ffffc00000000 0xfbff1ffffc000000

def z935 : W := mkw 0xf8f2f293a791e438 0xf7f8f2f293a791e4 0xf0e0e0030701c044 0x42f0e0e0030701c0

def z936 : W := mkw 0x110000257b5ec520 0x00110000257b5ec5 0x00000003ffffc7fd 0x0400000003ffffc7

def z937 : W := mkw 0xdddb0003f6d80005 0x23dddb0003f6d800 0xffff00033ffc00f0 0x72ffff00033ffc00

def z938 : W := mkw 0x646b629000000000 0x10646b6290000000 0xffffe3fc00000000 0xfbffffe3fc000000

def z939 : W := mkw 0xccfb209000000001 0x13ccfb2090000000 0xffff00fc00000000 0xf3ffff00fc000000

def z940 : W := mkw 0x110000257b5ec524 0x20110000257b5ec5 0x000000033f1fc7dd 0x04000000033f1fc7

def z941 : W := mkw 0xeaf2fb9000000003 0xd3eaf2fb90000000 0xffe3fffc00000000 0xfbffe3fffc000000

def z942 : W := mkw 0x11000027f86e1b40 0x2011000027f86e1b 0x00000003f8fe3fbb 0x0400000003f8fe3f

def z943 : W := mkw 0x00b4b4c284812000 0x4700b4b4c2848120 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z944 : W := mkw 0x11000027feffbf4c 0x2411000027feffbf 0x00000003ffffffff 0x0400000003ffffff

def z945 : W := mkw 0xeeffffd802580007 0xdbeeffffd8025800 0xfffffffc001c0010 0xfbfffffffc001c00

def z946 : W := mkw 0xab00db005001b608 0x87ab00db005001b6 0xff00ff00f003ff0f 0xefff00ff00f003ff

def z947 : W := mkw 0x110000257a7e1b40 0x00110000257a7e1b 0x00000003fffe3ffb 0x0400000003fffe3f

def z948 : W := mkw 0x44ff24fc0dee4953 0x5844ff24fc0dee49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z949 : W := mkw 0xee6fffd800000000 0x9bee6fffd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z950 : W := mkw 0xdddb9003f6d92015 0x67dddb9003f6d920 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z951 : W := mkw 0xeeffffd805804013 0xdbeeffffd8058040 0xfffffffc07000040 0xfbfffffffc070000

def z952 : W := mkw 0xbb00db1bf001b60a 0xbfbb00db1bf001b6 0xff00ff1ff003ff0f 0xefff00ff1ff003ff

def z953 : W := mkw 0x110000257a7e1b44 0x20110000257a7e1b 0x00000000f8fe3fbb 0x0400000000f8fe3f

def z954 : W := mkw 0xee6b6b9800000003 0x98ee6b6b98000000 0xff03e3fc00000000 0x28ff03e3fc000000

def z955 : W := mkw 0x00b4b4e68da76910 0x4700b4b4e68da769 0x00fcffffcfe3ffef 0xdf00fcffffcfe3ff

def z956 : W := mkw 0xbb00db017001b608 0xa7bb00db017001b6 0xff00ff003003ff0f 0xebff00ff003003ff

def z957 : W := mkw 0xce4f0d4800000001 0x08ce4f0d48000000 0xff1f1ffc00000000 0xb9ff1f1ffc000000

def z958 : W := mkw 0xeeffffda85816013 0xdfeeffffda858160 0xffffffffcfe1c0e4 0xffffffffffcfe1c0

def z959 : W := mkw 0x88b4b4e28da36818 0xe788b4b4e28da368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z960 : W := mkw 0xcedf9d4800000003 0xcbcedf9d48000000 0xffff1ffc00000000 0xfbffff1ffc000000

def z961 : W := mkw 0xeaf6ffd800000003 0xdbeaf6ffd8000000 0xffe0fffc00000000 0xebffe0fffc000000

def z962 : W := mkw 0xee6fffd800000003 0xd8ee6fffd8000000 0xff1ffffc00000000 0xb9ff1ffffc000000

def z963 : W := mkw 0x110000257a7e9f60 0x00110000257a7e9f 0x00000000f8fe3fbb 0x0400000000f8fe3f

def z964 : W := mkw 0x44ff24fc0ffe4965 0x1844ff24fc0ffe49 0x00ff00fc0ffc00f0 0x1000ff00fc0ffc00

def z965 : W := mkw 0x00b0b08285816010 0x4700b0b082858160 0x00fcfc03cfe3f8ee 0xdf00fcfc03cfe3f8

def z966 : W := mkw 0xee4fdf5800000003 0x9bee4fdf58000000 0xff1ffffc00000000 0xfbff1ffffc000000

def z967 : W := mkw 0xba00db03a001a400 0x87ba00db03a001a4 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z968 : W := mkw 0xceff2dd800000003 0x5bceff2dd8000000 0xffff1ffc00000000 0xfbffff1ffc000000

def z969 : W := mkw 0xbb00db03f001b608 0xa7bb00db03f001b6 0xff1cff03f8e3ffaf 0xffff1cff03f8e3ff

def z970 : W := mkw 0xbb90db03f481b608 0xa7bb90db03f481b6 0xffe0ff03f703ff4f 0xefffe0ff03f703ff

def z971 : W := mkw 0x00b4b4f68da76930 0x5700b4b4f68da769 0x00fcfcffcfe3f8ee 0xdf00fcfcffcfe3f8

def z972 : W := mkw 0xbb004b0170009608 0xa0bb004b01700096 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z973 : W := mkw 0x110000257b16d720 0x00110000257b16d7 0x00000003ff1fffdf 0x0400000003ff1fff

def z974 : W := mkw 0x00b4b4fa8da36812 0x5f00b4b4fa8da368 0x00fcfcffcfe3f8ee 0xdf00fcfcffcfe3f8

def z975 : W := mkw 0xeeffffda84800003 0xdbeeffffda848000 0xffffffff07000040 0xfbffffffff070000

def z976 : W := mkw 0xaa24ffd800000002 0xd8aa24ffd8000000 0xff00fffc00000000 0x28ff00fffc000000

def z977 : W := mkw 0x8f9d9d4ad4e93a55 0x6f8f9d9d4ad4e93a 0x0f1c1c00c0e03822 0x010f1c1c00c0e038

def z978 : W := mkw 0x110000257b16d728 0x20110000257b16d7 0x000000033f1fc7dd 0x04000000033f1fc7

def z979 : W := mkw 0xeeffffd800008403 0xdbeeffffd8000084 0xfffffffc0003c70d 0xfbfffffffc0003c7

def z980 : W := mkw 0x706262b52b16c520 0x10706262b52b16c5 0xf0e3e3ff3f1dc7d5 0x72f0e3e3ff3f1dc7

def z981 : W := mkw 0x070d0d4c506c1b40 0x08070d0d4c506c1b 0x0f1f1ffcf0fc3f33 0xb90f1f1ffcf0fc3f

def z982 : W := mkw 0x11000025786e9f48 0x2011000025786e9f 0x00000000f8fe3fbb 0x0400000000f8fe3f

def z983 : W := mkw 0xec6b629000000001 0x10ec6b6290000000 0xffe3e3fc00000000 0xfaffe3e3fc000000

def z984 : W := mkw 0x0094944284a12810 0x470094944284a128 0x00fcfc03cfe3f8ee 0xdf00fcfc03cfe3f8

def z985 : W := mkw 0xb900d203f001a400 0x27b900d203f001a4 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z986 : W := mkw 0xaa00db028001b608 0x87aa00db028001b6 0xff00ff03c003ff0f 0xefff00ff03c003ff

def z987 : W := mkw 0xff4b4b1d725c9768 0xb8ff4b4b1d725c97 0xff03031c301c0711 0x20ff03031c301c07

def z988 : W := mkw 0xbb90db03f001b60b 0xe7bb90db03f001b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z989 : W := mkw 0xeeffffd803104023 0xdbeeffffd8031040 0xfffffffc07000040 0xfbfffffffc070000

def z990 : W := mkw 0xeedf4f5800000003 0x9beedf4f58000000 0xffff1ffc00000000 0xfbffff1ffc000000

def z991 : W := mkw 0xdddb9003f6d80005 0x23dddb9003f6d800 0xfffffc03fffc00f0 0xfffffffc03fffc00

def z992 : W := mkw 0xbb90db03f481b60d 0xa7bb90db03f481b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z993 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffffffcc002380a 0xfffffffffcc00238

def z994 : W := mkw 0x9b009903f0013200 0x279b009903f00132 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z995 : W := mkw 0xdddb9003f6d92005 0x27dddb9003f6d920 0xffffe003fffdc0f4 0xf7ffffe003fffdc0

def z996 : W := mkw 0xdddb001bf6d80007 0x3bdddb001bf6d800 0xffff001ffffc00f0 0xf7ffff001ffffc00

def z997 : W := mkw 0xeaf6ffd000000000 0xd3eaf6ffd0000000 0xfffffffc00000000 0xfbfffffffc000000

def z998 : W := mkw 0xee4b4b1800000003 0x98ee4b4b18000000 0xff0303fc00000000 0xb8ff0303fc000000

def z999 : W := mkw 0x11000027fdefff58 0x2411000027fdefff 0x00000003ffffffff 0x0400000003ffffff

def z1000 : W := mkw 0xbb90db03f481b618 0xe7bb90db03f481b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z1001 : W := mkw 0xeeff6fd800000003 0xd8eeff6fd8000000 0xffffe3fc00000000 0xfaffffe3fc000000

def z1002 : W := mkw 0x66ff6fd800000003 0x5866ff6fd8000000 0xfffffffc00000000 0xfbfffffffc000000

def z1003 : W := mkw 0xdcdb0003a6d80005 0x23dcdb0003a6d800 0xffff00030ffc00f0 0xf3ffff00030ffc00

def z1004 : W := mkw 0xeeffffd800480003 0xdbeeffffd8004800 0xfffffffc08fc00b0 0xfbfffffffc08fc00

def z1005 : W := mkw 0xba00db03a001b608 0xa7ba00db03a001b6 0xff00ff030003ff0f 0xebff00ff030003ff

def z1006 : W := mkw 0x8e0d0d4800000000 0x0b8e0d0d48000000 0xff1f1ffc00000000 0xfbff1f1ffc000000

def z1007 : W := mkw 0x11000027fb7fff68 0x2411000027fb7fff 0x00000003ffffffff 0x0400000003ffffff

def z1008 : W := mkw 0x704242252a168500 0x00704242252a1685 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

def z1009 : W := mkw 0xeeffffda84a12813 0xdfeeffffda84a128 0xffffffffcfe038e2 0xffffffffffcfe038

def z1010 : W := mkw 0x3300db03f001b600 0x073300db03f001b6 0xff00ff03f003ff0f 0xefff00ff03f003ff

def z1011 : W := mkw 0xccdb000286d80005 0x03ccdb000286d800 0xffff0003cffc00f0 0xf7ffff0003cffc00

def z1012 : W := mkw 0x11000027ffde4124 0x2011000027ffde41 0x00000003fffc00f0 0x0400000003fffc00

def z1013 : W := mkw 0x706262b52b36cd20 0x10706262b52b36cd 0xf0e3e3ffffffffff 0xfef0e3e3ffffffff

def z1014 : W := mkw 0xdddb000172580001 0x03dddb0001725800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z1015 : W := mkw 0xaebdffc800000000 0xcbaebdffc8000000 0xfffffffc00000000 0xfbfffffffc000000

def z1016 : W := mkw 0xaa20fb9000000000 0x93aa20fb90000000 0xff00fffc00000000 0xebff00fffc000000

def z1017 : W := mkw 0x55db000176d80005 0x0055db000176d800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z1018 : W := mkw 0x11000025786e9f40 0x0011000025786e9f 0x00000003f8ffffbf 0x0400000003f8ffff

def z1019 : W := mkw 0x070d0d4850481200 0x08070d0d48504812 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z1020 : W := mkw 0xcddb0002d4c80001 0x03cddb0002d4c800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z1021 : W := mkw 0xdddb000176d80005 0x20dddb000176d800 0xffff0000fffc00f0 0xb5ffff0000fffc00

def z1022 : W := mkw 0xeeffffda80000003 0xdbeeffffda800000 0xffffffffc0000000 0xffffffffffc00000

def z1023 : W := mkw 0xeeffffd80000960b 0xdbeeffffd8000096 0xfffffffc00000701 0xfbfffffffc000007

def z1024 : W := mkw 0xccdb000000000001 0x03ccdb0000000000 0xffff03fc00000000 0xfbffff03fc000000

def z1025 : W := mkw 0x00b424e28da24800 0x0300b424e28da248 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z1026 : W := mkw 0xdddb0003f6d81205 0x23dddb0003f6d812 0xffff0003fffe3ffb 0xf7ffff0003fffe3f

def z1027 : W := mkw 0xdd4b000172580005 0x20dd4b0001725800 0xffff0003fffc00f0 0xf7ffff0003fffc00

def z1028 : W := mkw 0xbb00db03f001b608 0xa4bb00db03f001b6 0xff00ff03f003ff0f 0x2cff00ff03f003ff

def z1029 : W := mkw 0xaab4ffd800000002 0xdbaab4ffd8000000 0xfffcfffc00000000 0xfbfffcfffc000000

def z1030 : W := mkw 0xeeffffd800000003 0xdbeeffffd8000000 0xfffcfffc00000000 0x4bfffcfffc000000

def z1031 : W := mkw 0x07090924584e1300 0x0007090924584e13 0x0f1f1ffcf8fe3fbb 0xbd0f1f1ffcf8fe3f

def z1032 : W := mkw 0x88b4b4e28da36813 0xc788b4b4e28da368 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z1033 : W := mkw 0x00b0b0a28d836000 0x0700b0b0a28d8360 0x00fcfce3cfe3f8ee 0xdf00fcfce3cfe3f8

def z1034 : W := mkw 0xeeffffd800200803 0xdbeeffffd8002008 0xfffffffcc0e03822 0xfbfffffffcc0e038

def z1035 : W := mkw 0x070d0d6c586e1b40 0x08070d0d6c586e1b 0x0f1f1ffcf0fe3f3b 0x290f1f1ffcf0fe3f

def z1036 : W := mkw 0xeeffffd80001a40b 0xdfeeffffd80001a4 0xfffffffc0001c004 0xfbfffffffc0001c0

def z1037 : W := mkw 0x7062629122108400 0x1070626291221084 0xf0e3e3ff3f1fc7dd 0xfef0e3e3ff3f1fc7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z7,z8]),(0,[z1,z2,z3,z9,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z10,z7]),(0,[z1,z2,z11,z4,z5,z7,z12]),(0,[z1,z13,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z14,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z15])],[(0,[z1,z2,z3,z4,z5,z16,z7]),(1,[z17,z1,z18,z4,z5,z7]),(0,[z1,z2,z19,z3,z4,z20,z7]),(0,[z1,z2,z3,z4,z5,z7,z21]),(0,[z1,z2,z3,z4,z5,z7,z22])],[(0,[z0,z1,z2,z3,z4,z5,z7]),(0,[z0,z1,z2,z23,z4,z5,z7]),(0,[z1,z24,z2,z3,z4,z5,z7]),(0,[z1,z25,z3,z4,z26,z5,z7]),(0,[z1,z2,z3,z27,z4,z5,z7])],[(0,[z1,z25,z2,z28,z3,z5,z7]),(0,[z1,z29,z2,z30,z3,z4,z5]),(0,[z1,z2,z31,z3,z4,z5,z7]),(0,[z32,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z33]),(0,[z1,z25,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z34,z4,z5,z7]),(0,[z1,z2,z3,z35,z4,z5,z7])],[(0,[z1,z2,z3,z36,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z37]),(0,[z1,z2,z3,z4,z38,z5,z7])],[(0,[z1,z39,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z40,z7]),(0,[z1,z2,z3,z4,z5,z41,z7]),(0,[z1,z2,z42,z3,z4,z43,z5]),(0,[z1,z44,z2,z3,z4,z5,z7])],[]],
   [[(0,[z1,z2,z3,z45,z4,z5,z7]),(0,[z1,z2,z46,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z47]),(0,[z1,z2,z42,z3,z48,z5,z7]),(0,[z1,z2,z3,z49,z4,z5,z7]),(0,[z1,z2,z3,z50,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z51]),(0,[z1,z2,z3,z52,z4,z5,z7])],[(0,[z1,z53,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z54,z4,z5,z7])],[(0,[z1,z2,z55,z3,z4,z5,z56]),(0,[z1,z57,z2,z3,z4,z5,z7]),(0,[z58,z1,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z4,z20,z22])],[(0,[z1,z3,z34,z4,z26,z5,z7]),(0,[z1,z2,z3,z4,z59,z5,z7])],[(0,[z1,z2,z3,z4,z5,z60,z12]),(0,[z1,z2,z19,z3,z4,z5,z61]),(1,[z1,z2,z3,z54,z4,z5])],[(0,[z62,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z63,z3,z4,z5,z7]),(0,[z1,z2,z64,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z65,z5,z41]),(0,[z1,z2,z66,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z67,z5,z7]),(0,[z1,z2,z3,z68,z4,z5,z7])],[(0,[z69,z1,z2,z3,z70,z5,z7]),(0,[z1,z2,z71,z3,z4,z5,z7])]],
   [[(0,[z72,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z73]),(0,[z1,z2,z74,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z75])],[(0,[z2,z3,z4,z76,z5,z77,z7]),(0,[z1,z2,z78,z3,z4,z5,z7]),(0,[z1,z2,z79,z3,z4,z5,z7]),(0,[z1,z2,z3,z80,z4,z5,z7]),(0,[z1,z2,z3,z4,z20,z7,z81]),(0,[z1,z2,z82,z3,z4,z5,z7])],[(0,[z1,z83,z2,z3,z4,z5,z7]),(0,[z84,z1,z2,z3,z4,z5,z8]),(0,[z17,z1,z3,z18,z4,z5,z7]),(0,[z1,z2,z3,z85,z4,z5,z7]),(0,[z1,z86,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z87,z4,z5,z7]),(0,[z1,z29,z88,z3,z4,z5,z7]),(0,[z1,z89,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z90,z7]),(0,[z1,z2,z3,z91,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z92,z7]),(0,[z1,z2,z3,z93,z4,z5,z7])],[(0,[z1,z2,z3,z94,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z95]),(0,[z1,z2,z3,z4,z43,z5,z7])],[(0,[z1,z96,z2,z3,z4,z5,z7]),(1,[z2,z3,z4,z5,z7,z97]),(0,[z1,z2,z98,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z99,z5,z7]),(0,[z1,z25,z2,z3,z26,z5,z7]),(0,[z1,z2,z100,z3,z4,z5,z7])]],
   [[(0,[z101,z1,z2,z3,z4,z5,z7]),(0,[z1,z88,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z7,z102])],[(0,[z1,z2,z103,z3,z18,z4,z7]),(0,[z1,z2,z3,z104,z4,z5,z7]),(0,[z1,z105,z2,z3,z4,z5,z7]),(0,[z1,z2,z55,z3,z4,z20,z5]),(0,[z1,z2,z3,z106,z4,z5,z7])],[(0,[z107,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z108,z3,z4,z5,z7]),(1,[z1,z25,z3,z26,z5,z7]),(0,[z1,z2,z109,z4,z5,z7,z110]),(0,[z1,z2,z98,z3,z4,z7,z22])],[(0,[z1,z2,z3,z4,z5,z7,z111]),(0,[z1,z2,z3,z112,z4,z5,z7]),(0,[z1,z2,z113,z114,z3,z5,z7])],[(0,[z115,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z116]),(0,[z1,z2,z117,z3,z4,z5,z7]),(1,[z118,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z119,z4,z5,z7]),(0,[z1,z2,z3,z4,z120,z5,z7]),(0,[z1,z2,z98,z3,z4,z7,z81]),(0,[z1,z2,z19,z3,z54,z4,z5]),(0,[z121,z1,z2,z3,z4,z5,z7])],[(1,[z0,z2,z23,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z122]),(0,[z123,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z124,z3,z4,z5,z7]),(0,[z1,z2,z3,z125,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z126,z7]),(0,[z1,z2,z3,z4,z5,z127,z7]),(0,[z1,z2,z3,z128,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z129,z5,z7])],[(0,[z130,z1,z2,z3,z48,z5,z7]),(0,[z131,z1,z2,z3,z4,z5,z7]),(1,[z1,z29,z3,z4,z5,z126]),(0,[z1,z2,z132,z3,z4,z5,z7])],[(0,[z1,z2,z3,z133,z4,z5,z7]),(0,[z1,z2,z134,z3,z4,z5,z7]),(0,[z1,z2,z3,z135,z4,z5,z7]),(0,[z1,z2,z3,z136,z4,z5,z7]),(0,[z1,z2,z137,z3,z4,z5,z7])],[(0,[z138,z1,z139,z3,z4,z5,z7]),(0,[z130,z2,z3,z4,z76,z5,z7]),(0,[z62,z69,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z140,z5,z7]),(0,[z1,z2,z141,z3,z4,z5,z7]),(1,[z1,z2,z3,z142,z5,z7])],[(0,[z143,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z19,z3,z144,z4,z7]),(1,[z1,z2,z3,z4,z43,z5])],[(1,[z1,z2,z145,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z7,z146]),(0,[z1,z2,z147,z3,z4,z5,z7])],[(0,[z148,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z149,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z150]),(0,[z1,z2,z151,z3,z4,z5,z7]),(0,[z1,z152,z2,z3,z34,z5,z7]),(0,[z1,z2,z153,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z154,z5,z7])]],
   [[(0,[z1,z155,z2,z3,z4,z5,z7]),(0,[z156,z1,z2,z3,z4,z5,z7]),(0,[z130,z1,z2,z3,z4,z99,z7]),(0,[z1,z2,z78,z3,z4,z5,z41]),(0,[z1,z2,z55,z3,z4,z5,z7])],[(0,[z1,z2,z157,z3,z4,z5,z7])],[(0,[z1,z2,z158,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z159]),(0,[z1,z2,z160,z3,z4,z5,z7]),(0,[z1,z2,z161,z114,z3,z4,z5])],[(0,[z1,z2,z162,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z163,z5,z7]),(1,[z1,z2,z3,z164,z5,z7])],[(0,[z1,z2,z165,z3,z4,z5,z7]),(0,[z130,z1,z2,z3,z166,z5,z7]),(0,[z167,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z113,z3,z4,z5,z7])],[(0,[z1,z2,z3,z168,z4,z5,z7]),(0,[z1,z2,z169,z3,z18,z4,z5]),(0,[z1,z2,z170,z3,z4,z5,z7]),(0,[z1,z171,z2,z109,z3,z4,z7]),(1,[z1,z172,z3,z4,z173,z7]),(0,[z1,z2,z3,z174,z4,z5,z7]),(0,[z175,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z114,z3,z5,z7,z15]),(0,[z1,z2,z161,z3,z176,z5,z7])],[(0,[z69,z2,z3,z166,z4,z5,z7]),(0,[z177,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z169,z3,z4,z5,z7]),(0,[z1,z2,z3,z178,z4,z5,z7]),(0,[z1,z2,z30,z3,z4,z20,z5])],[(0,[z148,z179,z2,z3,z4,z5,z7]),(0,[z180,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z181,z5,z7,z15]),(0,[z1,z2,z161,z98,z3,z4,z7])]],
   [[(0,[z182,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z161,z3,z4,z20,z7])],[(0,[z148,z2,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z183]),(0,[z1,z2,z184,z3,z4,z5,z7]),(0,[z185,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z186,z3,z4,z5,z7]),(0,[z1,z2,z187,z3,z4,z5,z7]),(0,[z1,z2,z114,z3,z5,z7,z81]),(0,[z1,z2,z113,z3,z4,z59,z7])],[(0,[z1,z2,z3,z3,z4,z5,z7]),(0,[z1,z2,z3,z188,z4,z5,z7]),(0,[z1,z2,z66,z109,z4,z5,z7])],[(0,[z1,z2,z3,z4,z189,z5,z7]),(0,[z1,z2,z3,z4,z190,z5,z7]),(0,[z1,z191,z3,z18,z4,z5,z7]),(0,[z1,z2,z42,z3,z144,z5,z7]),(0,[z1,z2,z3,z181,z5,z7,z81]),(0,[z192,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z193,z7]),(0,[z1,z2,z3,z4,z5,z194,z7]),(0,[z1,z2,z114,z3,z4,z5,z56])],[(0,[z1,z2,z3,z195,z4,z5,z7])],[(0,[z1,z2,z3,z196,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z197,z7]),(0,[z1,z172,z2,z66,z3,z4,z7]),(0,[z1,z2,z3,z4,z5,z7,z198]),(0,[z199,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z200]),(0,[z1,z2,z3,z201,z4,z5,z7]),(0,[z1,z2,z202,z3,z4,z5,z7])],[(0,[z179,z1,z2,z23,z4,z5,z7]),(0,[z1,z2,z19,z3,z4,z76,z7]),(0,[z203,z1,z2,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z204,z5,z7]),(0,[z1,z2,z205,z3,z4,z5,z7]),(0,[z1,z2,z98,z3,z181,z4,z5])],[(0,[z1,z2,z3,z4,z5,z7,z206]),(0,[z1,z29,z2,z3,z4,z20,z5])],[(0,[z1,z207,z2,z3,z4,z5,z7]),(0,[z1,z171,z2,z66,z3,z4,z7]),(0,[z1,z2,z3,z4,z65,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z208])],[(0,[z1,z2,z209,z3,z4,z5,z7]),(1,[z210,z2,z3,z4,z5,z7]),(0,[z17,z210,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z211,z4,z5,z7]),(0,[z1,z212,z2,z3,z4,z5,z7]),(0,[z1,z2,z213,z3,z4,z5,z7])],[(0,[z69,z1,z2,z3,z4,z76,z7]),(0,[z118,z2,z3,z18,z4,z5,z7]),(0,[z1,z214,z2,z3,z4,z5,z7]),(0,[z215,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z42,z19,z3,z5,z7]),(0,[z1,z2,z216,z3,z4,z5,z7])],[(0,[z1,z217,z2,z3,z4,z5,z7]),(0,[z1,z2,z30,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z8,z15]),(0,[z1,z2,z3,z4,z5,z7,z218]),(0,[z1,z2,z219,z3,z4,z5,z7]),(0,[z1,z2,z220,z3,z4,z5,z7]),(0,[z1,z2,z3,z11,z4,z5,z7]),(0,[z1,z221,z2,z3,z4,z5,z7])],[(0,[z179,z0,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z222,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z8,z22]),(1,[z1,z2,z223,z3,z4,z5])]],
   [[(0,[z224,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z225,z5,z7]),(0,[z1,z2,z226,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z227,z7]),(0,[z1,z2,z228,z3,z4,z5,z7]),(0,[z69,z1,z2,z3,z164,z5,z7]),(1,[z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z3,z230,z4,z5,z7]),(0,[z1,z2,z55,z3,z4,z5,z8]),(0,[z1,z2,z3,z231,z4,z5,z7]),(0,[z1,z2,z113,z55,z3,z4,z5]),(0,[z1,z2,z3,z4,z232,z5,z7]),(0,[z1,z2,z42,z3,z181,z5,z7])],[(0,[z1,z2,z3,z4,z233,z5,z7]),(0,[z1,z152,z2,z28,z3,z5,z7]),(0,[z1,z88,z2,z3,z4,z5,z7]),(0,[z1,z2,z234,z3,z4,z5,z7]),(0,[z235,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z30,z113,z3,z4,z5])],[(0,[z236,z2,z139,z3,z4,z5,z7]),(0,[z1,z2,z237,z3,z4,z5,z7]),(0,[z238,z1,z2,z3,z4,z5,z7]),(0,[z1,z152,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z60,z7]),(0,[z1,z2,z3,z239,z4,z5,z7]),(0,[z1,z2,z240,z3,z4,z5,z7]),(0,[z1,z2,z114,z3,z4,z20,z5]),(0,[z1,z2,z241,z3,z4,z5,z7])],[(0,[z1,z2,z242,z3,z4,z5,z7]),(0,[z1,z243,z2,z3,z4,z5,z7]),(0,[z1,z172,z2,z3,z4,z173,z7]),(1,[z244,z2,z3,z4,z5,z7]),(0,[z1,z245,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z246])],[(0,[z247,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z248,z3,z4,z5,z7]),(0,[z118,z1,z2,z3,z4,z5,z7]),(0,[z1,z249,z2,z3,z4,z5,z7]),(0,[z1,z2,z113,z3,z4,z5,z15])],[(0,[z250,z1,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z251]),(1,[z1,z2,z113,z114,z3,z5]),(0,[z1,z2,z113,z3,z4,z5,z22])],[(0,[z1,z2,z19,z3,z4,z77,z7]),(0,[z1,z2,z3,z252,z4,z5,z7]),(0,[z1,z88,z2,z113,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z7,z81]),(0,[z1,z2,z253,z3,z4,z5,z7])]],
   [[(0,[z254,z1,z2,z3,z4,z5,z7]),(0,[z1,z29,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z255,z7]),(0,[z2,z3,z166,z4,z76,z5,z7]),(0,[z1,z2,z256,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z257]),(0,[z258,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z19,z3,z5,z7,z81])],[(0,[z1,z2,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z259,z4,z5,z7]),(0,[z1,z2,z55,z3,z181,z4,z5])],[(0,[z260,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z261,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z262]),(1,[z1,z171,z3,z4,z41,z7]),(0,[z1,z2,z263,z3,z4,z5,z7]),(0,[z1,z2,z264,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z265]),(0,[z1,z2,z3,z266,z4,z5,z7])],[(0,[z69,z2,z3,z4,z5,z77,z7]),(1,[z131,z2,z3,z4,z5,z7]),(0,[z17,z131,z2,z3,z4,z5,z7]),(0,[z1,z267,z2,z3,z4,z5,z7]),(0,[z1,z2,z268,z3,z4,z5,z7]),(0,[z1,z29,z2,z113,z3,z4,z5]),(0,[z1,z2,z269,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z270]),(0,[z1,z2,z3,z271,z4,z5,z7]),(0,[z244,z1,z2,z3,z4,z5,z7])],[(0,[z1,z272,z2,z3,z4,z5,z7]),(0,[z1,z2,z28,z3,z5,z7,z12]),(0,[z1,z273,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z274,z4,z5,z7])],[(0,[z275,z1,z2,z3,z4,z5,z7]),(0,[z1,z276,z2,z3,z4,z5,z7]),(0,[z1,z25,z152,z3,z4,z5,z7]),(0,[z1,z2,z109,z3,z4,z7,z110])]],
   [[(0,[z0,z2,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z277,z4,z5,z7]),(0,[z179,z1,z2,z45,z4,z5,z7]),(0,[z1,z2,z278,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z279]),(0,[z1,z171,z3,z4,z5,z41,z7]),(0,[z1,z2,z3,z4,z280,z5,z7]),(0,[z1,z281,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z282,z7])],[(0,[z1,z2,z3,z4,z5,z283,z7]),(0,[z1,z2,z3,z4,z5,z284,z7])],[(0,[z1,z2,z3,z4,z285,z5,z7]),(0,[z1,z2,z3,z286,z4,z5,z7]),(0,[z1,z2,z114,z3,z4,z5,z7])],[(0,[z1,z2,z3,z287,z4,z5,z7]),(0,[z1,z2,z3,z288,z4,z5,z7])],[(0,[z1,z2,z3,z289,z4,z5,z7]),(0,[z138,z236,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z290,z4,z5,z7]),(0,[z0,z1,z2,z3,z4,z5,z206]),(0,[z1,z2,z3,z4,z5,z7,z291]),(0,[z1,z2,z292,z3,z4,z5,z7]),(0,[z1,z2,z3,z181,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z293]),(0,[z1,z2,z3,z294,z4,z5,z7])],[(0,[z2,z139,z3,z45,z4,z5,z7]),(0,[z295,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z42,z3,z166,z5,z7]),(0,[z1,z2,z30,z3,z4,z5,z8]),(0,[z1,z152,z2,z3,z26,z5,z7])],[(0,[z2,z23,z3,z45,z4,z5,z7]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z166,z5,z7,z81]),(0,[z69,z1,z2,z3,z4,z5,z229]),(0,[z296,z1,z2,z3,z4,z5,z7]),(0,[z1,z88,z2,z55,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z297,z7]),(0,[z1,z2,z298,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z299]),(0,[z1,z2,z3,z300,z4,z5,z7])],[(0,[z1,z2,z301,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z302,z7]),(0,[z303,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z304,z3,z4,z5,z7]),(0,[z1,z25,z2,z305,z3,z5,z7]),(0,[z1,z2,z306,z4,z5,z7,z110])],[(0,[z307,z1,z2,z3,z4,z5,z7]),(0,[z1,z308,z2,z3,z4,z5,z7]),(0,[z1,z309,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z310,z4,z5,z7])],[(0,[z1,z2,z3,z311,z4,z5,z7]),(0,[z130,z1,z2,z3,z4,z5,z312]),(0,[z1,z2,z3,z70,z4,z5,z7]),(0,[z1,z2,z3,z313,z4,z5,z7]),(0,[z1,z2,z314,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z315,z7])],[(0,[z1,z2,z316,z3,z4,z5,z7]),(0,[z17,z1,z2,z18,z4,z5,z7]),(0,[z1,z29,z2,z55,z3,z4,z5])],[(0,[z317,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z318,z4,z5,z7]),(0,[z319,z1,z2,z3,z4,z5,z7])],[(0,[z320,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z321,z3,z4,z5,z7]),(0,[z1,z322,z2,z3,z4,z5,z7]),(0,[z1,z2,z30,z3,z181,z4,z5])]],
   [[(0,[z1,z323,z2,z3,z4,z5,z7]),(0,[z1,z324,z2,z3,z4,z5,z7]),(0,[z1,z325,z2,z3,z4,z5,z7]),(0,[z326,z1,z2,z3,z4,z5,z7])],[(0,[z327,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z6,z7]),(1,[z1,z2,z3,z4,z5,z312]),(0,[z1,z29,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z328,z4,z5,z7])],[(0,[z1,z2,z329,z3,z4,z5,z7]),(0,[z1,z2,z330,z3,z18,z5,z7]),(0,[z1,z331,z2,z3,z4,z5,z7]),(0,[z332,z1,z2,z3,z4,z5,z7])],[(0,[z1,z333,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z334,z5,z7]),(0,[z1,z2,z223,z3,z4,z26,z5]),(0,[z1,z2,z161,z3,z142,z5,z7])],[(0,[z1,z2,z335,z3,z4,z5,z7]),(0,[z1,z2,z3,z336,z4,z5,z7]),(0,[z1,z88,z2,z3,z181,z4,z5])],[(0,[z337,z1,z2,z3,z4,z5,z56]),(1,[z337,z2,z3,z4,z5,z8]),(0,[z338,z1,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z4,z339,z7])],[],[(0,[z1,z2,z340,z3,z4,z5,z7]),(0,[z1,z341,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z342]),(1,[z1,z2,z305,z11,z5,z7]),(0,[z1,z2,z3,z4,z5,z343,z7])]],
   [[(0,[z1,z2,z3,z4,z344,z5,z7]),(0,[z345,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z346,z5,z7]),(0,[z1,z2,z347,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z229,z7]),(0,[z1,z2,z348,z4,z5,z7,z349])],[(0,[z1,z350,z2,z3,z4,z5,z7]),(0,[z1,z172,z171,z3,z4,z5,z7]),(0,[z351,z1,z2,z3,z4,z5,z7])],[(0,[z1,z29,z2,z3,z181,z4,z5]),(0,[z1,z352,z2,z3,z4,z5,z7]),(0,[z1,z2,z353,z3,z4,z5,z7]),(0,[z1,z2,z19,z3,z4,z5,z7]),(0,[z1,z2,z3,z354,z4,z5,z7])],[(0,[z1,z2,z114,z3,z4,z5,z8]),(0,[z1,z2,z191,z3,z4,z5,z7]),(0,[z1,z88,z2,z3,z4,z5,z75]),(0,[z1,z2,z355,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z356,z5,z7]),(0,[z1,z2,z3,z357,z4,z5,z7]),(0,[z1,z2,z358,z3,z4,z5,z7]),(0,[z1,z2,z359,z3,z4,z5,z7]),(0,[z360,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z361,z3,z4,z5,z7]),(0,[z1,z2,z42,z114,z3,z5,z7]),(0,[z1,z2,z3,z181,z4,z5,z15]),(0,[z1,z2,z3,z4,z5,z7,z362]),(1,[z1,z2,z161,z98,z3,z4])],[(0,[z1,z2,z363,z3,z4,z5,z7]),(0,[z1,z2,z3,z181,z4,z5,z22])],[(0,[z1,z2,z3,z4,z5,z364,z7])]],
   [[(0,[z138,z1,z2,z3,z4,z5,z365]),(0,[z1,z2,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z366]),(1,[z1,z2,z3,z4,z99,z7]),(0,[z1,z2,z3,z48,z5,z7,z81]),(0,[z1,z2,z305,z3,z5,z7,z12]),(0,[z1,z2,z367,z3,z4,z5,z7]),(0,[z1,z2,z3,z368,z4,z5,z7])],[(1,[z138,z236,z3,z4,z5,z7]),(0,[z1,z369,z2,z3,z4,z5,z7]),(0,[z1,z2,z370,z3,z4,z5,z7]),(0,[z1,z29,z2,z3,z4,z5,z75]),(0,[z1,z2,z66,z3,z306,z4,z7]),(0,[z1,z371,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z372])],[(1,[z1,z2,z3,z4,z5,z365]),(1,[z1,z2,z184,z3,z4,z7]),(1,[z1,z2,z373,z3,z4,z5]),(1,[z1,z2,z66,z306,z4,z7]),(0,[z1,z2,z3,z4,z374,z5,z7])],[(1,[z1,z2,z3,z4,z65,z5]),(0,[z1,z2,z114,z3,z181,z4,z5])],[],[(0,[z1,z2,z3,z4,z5,z7,z375]),(0,[z376,z1,z2,z3,z4,z5,z7]),(0,[z0,z2,z23,z3,z4,z5,z7]),(0,[z1,z2,z377,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z378,z5,z7])],[(0,[z1,z2,z379,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z380]),(0,[z381,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z382,z3,z4,z5,z7])]],
   [[(0,[z179,z236,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z166,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z312,z7]),(0,[z1,z383,z2,z3,z4,z5,z7]),(0,[z1,z2,z384,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z385,z5,z7]),(0,[z1,z2,z386,z3,z4,z5,z7]),(1,[z1,z2,z3,z181,z5,z15])],[(0,[z387,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z388])],[(0,[z389,z1,z2,z3,z4,z5,z7]),(0,[z179,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z390,z3,z4,z5,z7]),(0,[z1,z2,z113,z114,z3,z4,z5])],[(1,[z179,z2,z45,z4,z5,z7]),(0,[z1,z2,z391,z3,z4,z5,z7]),(1,[z1,z2,z151,z3,z5,z7]),(0,[z1,z2,z3,z4,z26,z5,z7]),(0,[z1,z392,z2,z3,z4,z5,z7]),(0,[z1,z2,z393,z3,z4,z5,z7])],[(0,[z1,z2,z394,z3,z4,z5,z7]),(0,[z1,z2,z395,z3,z4,z5,z7])],[(0,[z1,z2,z2,z3,z4,z5,z7]),(0,[z396,z1,z2,z3,z4,z5,z7]),(0,[z397,z1,z2,z3,z4,z5,z7]),(0,[z1,z398,z191,z3,z4,z5,z7]),(0,[z1,z2,z3,z399,z4,z5,z7]),(0,[z1,z2,z3,z4,z400,z5,z7]),(0,[z1,z2,z401,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z251,z7])],[(0,[z148,z1,z236,z3,z4,z5,z7]),(0,[z1,z2,z3,z402,z4,z5,z7]),(0,[z1,z2,z42,z3,z4,z5,z7])],[(0,[z0,z138,z2,z3,z4,z5,z7]),(0,[z1,z2,z403,z3,z4,z5,z7]),(0,[z404,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z405,z4,z5,z7]),(0,[z1,z2,z3,z406,z4,z5,z7]),(0,[z1,z2,z407,z3,z4,z5,z7])]],
   [[(0,[z408,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z409,z7]),(0,[z1,z172,z2,z3,z4,z5,z7]),(0,[z1,z410,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z411,z7])],[(0,[z1,z2,z3,z4,z5,z7,z412]),(0,[z1,z2,z413,z3,z4,z5,z7])],[(0,[z337,z1,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z126,z7,z75])],[(0,[z1,z2,z414,z3,z4,z5,z7]),(0,[z1,z2,z28,z4,z5,z7,z12]),(0,[z415,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z416,z7]),(1,[z1,z2,z55,z4,z5,z349])],[(0,[z1,z2,z3,z4,z5,z7,z417]),(0,[z179,z2,z3,z45,z4,z5,z7])],[(0,[z337,z2,z3,z4,z5,z7,z8]),(1,[z1,z152,z3,z34,z5,z7]),(0,[z1,z2,z418,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z419,z7]),(0,[z1,z420,z2,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z76,z5,z7]),(0,[z1,z2,z3,z421,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z422])],[(0,[z1,z2,z3,z4,z5,z423,z7]),(0,[z1,z2,z3,z4,z5,z424,z7]),(0,[z1,z172,z2,z3,z4,z41,z7]),(0,[z1,z425,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z61]),(0,[z1,z2,z161,z98,z3,z4,z5])],[(0,[z130,z1,z2,z3,z4,z426,z7])],[(0,[z1,z427,z2,z3,z4,z5,z7]),(0,[z1,z171,z2,z3,z4,z173,z7]),(0,[z1,z2,z3,z4,z5,z251,z110])],[(0,[z1,z2,z428,z3,z4,z5,z7]),(0,[z1,z2,z429,z3,z4,z5,z7]),(0,[z430,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z431,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z432]),(0,[z1,z2,z3,z4,z433,z5,z7])],[(0,[z130,z2,z3,z4,z48,z5,z7]),(0,[z1,z434,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z348,z4,z5,z7])],[(0,[z1,z2,z435,z3,z4,z5,z7]),(0,[z1,z2,z436,z3,z4,z5,z7]),(0,[z1,z2,z3,z437,z4,z5,z7])],[(1,[z1,z2,z3,z4,z426,z7]),(1,[z69,z2,z3,z4,z77,z7]),(0,[z69,z1,z2,z3,z4,z77,z7]),(0,[z1,z2,z3,z438,z4,z5,z7]),(0,[z439,z1,z2,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z7,z440]),(0,[z1,z2,z3,z4,z5,z7,z441]),(0,[z1,z2,z3,z4,z5,z7,z442]),(1,[z1,z88,z3,z4,z5,z75]),(0,[z1,z2,z55,z4,z5,z7,z349])],[(0,[z1,z2,z3,z4,z443,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z444]),(0,[z1,z2,z3,z445,z4,z5,z7]),(0,[z446,z1,z2,z3,z4,z5,z7])],[(0,[z17,z1,z398,z3,z4,z5,z7])],[(0,[z1,z2,z447,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z448,z7]),(0,[z1,z398,z2,z18,z4,z5,z7]),(0,[z1,z2,z184,z3,z18,z4,z7]),(0,[z1,z2,z3,z4,z449,z5,z7]),(1,[z1,z2,z3,z4,z5,z60]),(0,[z1,z2,z3,z4,z5,z7,z450])],[(0,[z2,z3,z211,z18,z4,z5,z7]),(0,[z1,z2,z451,z3,z4,z5,z7]),(0,[z1,z2,z452,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z453,z7])],[(0,[z1,z454,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z455]),(0,[z456,z1,z2,z3,z4,z5,z7])],[(0,[z1,z457,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z458,z5,z7]),(0,[z459,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z460,z5,z7]),(0,[z1,z2,z98,z19,z3,z4,z7])],[(0,[z130,z1,z2,z3,z4,z5,z7]),(0,[z62,z1,z2,z3,z4,z76,z7]),(0,[z1,z2,z305,z3,z11,z5,z7]),(0,[z1,z2,z461,z3,z4,z5,z7])]],
   [[(1,[z1,z2,z3,z4,z5,z150]),(0,[z1,z2,z3,z4,z5,z462,z7]),(0,[z1,z2,z3,z4,z5,z7,z463]),(0,[z1,z2,z55,z3,z4,z5,z349]),(0,[z1,z2,z30,z348,z4,z5,z7]),(0,[z244,z2,z3,z4,z5,z7,z81])],[(0,[z138,z1,z2,z3,z4,z5,z7]),(0,[z62,z2,z3,z4,z76,z5,z7]),(0,[z1,z152,z2,z305,z3,z5,z7]),(0,[z1,z2,z464,z3,z4,z5,z7]),(0,[z1,z2,z28,z305,z4,z5,z7])],[(0,[z148,z2,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z465,z5,z7]),(0,[z1,z2,z3,z466,z4,z5,z7]),(0,[z1,z2,z109,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z349]),(0,[z1,z2,z467,z3,z4,z5,z7])],[(1,[z156,z2,z3,z166,z5,z7]),(0,[z1,z2,z3,z4,z468,z5,z7]),(0,[z1,z210,z2,z3,z4,z5,z7]),(0,[z1,z469,z2,z3,z4,z5,z7]),(1,[z1,z2,z3,z144,z7,z81])],[(1,[z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z470,z3,z4,z5,z7]),(0,[z337,z1,z2,z3,z4,z5,z8]),(1,[z84,z2,z3,z4,z5,z56]),(0,[z17,z1,z2,z3,z4,z5,z7])],[(0,[z471,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z472,z3,z4,z5,z7]),(0,[z1,z473,z2,z3,z4,z5,z7])],[(0,[z1,z474,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z475]),(0,[z1,z2,z3,z4,z5,z476,z7])],[(0,[z1,z2,z3,z4,z5,z7,z477]),(0,[z478,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z479,z5,z7]),(0,[z1,z3,z4,z173,z5,z41,z7])]],
   [[(0,[z17,z1,z2,z191,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z480])],[(0,[z1,z2,z3,z481,z4,z5,z7]),(0,[z1,z2,z482,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z483]),(0,[z1,z2,z3,z4,z484,z5,z7]),(1,[z1,z2,z3,z4,z59,z7])],[(1,[z1,z2,z103,z3,z4,z7]),(0,[z1,z2,z305,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z485]),(0,[z1,z2,z3,z4,z5,z7,z486]),(0,[z1,z2,z487,z3,z4,z5,z7])],[(0,[z148,z138,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z488,z7]),(0,[z156,z2,z3,z166,z4,z5,z7]),(1,[z1,z2,z169,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z7,z489])],[(0,[z138,z2,z3,z45,z4,z5,z7]),(0,[z1,z2,z490,z3,z4,z5,z7]),(0,[z1,z2,z491,z3,z4,z5,z7]),(0,[z492,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z493,z5,z7]),(0,[z1,z2,z494,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z495])],[(0,[z1,z2,z3,z496,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z497])],[(0,[z2,z3,z4,z5,z56,z7,z8]),(0,[z1,z2,z498,z3,z4,z5,z7]),(0,[z499,z1,z2,z3,z4,z5,z7])]],
   [[(0,[z1,z500,z2,z3,z4,z5,z7]),(0,[z1,z2,z501,z3,z4,z5,z7])],[(0,[z1,z2,z3,z502,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z503]),(0,[z1,z2,z3,z504,z4,z5,z7]),(0,[z84,z337,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z505,z4,z5,z7])],[(0,[z1,z506,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z507,z5,z7])],[(1,[z1,z2,z3,z4,z5,z206]),(0,[z1,z2,z3,z508,z4,z5,z7]),(0,[z1,z2,z509,z3,z4,z5,z7]),(0,[z510,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z511,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z512]),(0,[z1,z2,z55,z3,z348,z4,z5])],[(0,[z236,z2,z23,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z513,z7]),(0,[z1,z2,z3,z4,z5,z514,z7]),(0,[z1,z2,z515,z3,z4,z5,z7]),(0,[z1,z2,z3,z144,z5,z7,z81]),(1,[z1,z2,z42,z19,z3,z7]),(0,[z1,z2,z3,z4,z142,z5,z7])],[(0,[z130,z69,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z173,z5,z7]),(0,[z1,z2,z30,z3,z4,z5,z349])],[(0,[z69,z1,z2,z3,z4,z5,z150]),(0,[z1,z2,z305,z11,z4,z5,z7])],[(0,[z516,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z517,z4,z5,z7])]],
   [[(0,[z148,z1,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z518,z4,z5,z7]),(0,[z1,z172,z3,z4,z173,z5,z7]),(0,[z1,z2,z519,z3,z4,z5,z7])],[(0,[z520,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z521,z4,z5,z7]),(0,[z1,z2,z522,z3,z4,z5,z7])],[(0,[z1,z523,z2,z3,z4,z5,z7]),(0,[z156,z1,z2,z3,z48,z5,z7]),(0,[z69,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z524]),(0,[z1,z2,z3,z4,z5,z7,z110])],[(0,[z2,z3,z166,z4,z48,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z525]),(0,[z526,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z527,z3,z4,z5,z7])],[(0,[z528,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z529,z5,z7]),(0,[z1,z2,z98,z3,z4,z5,z56]),(0,[z1,z2,z3,z4,z530,z5,z7]),(0,[z1,z2,z531,z3,z4,z5,z7])],[(0,[z1,z2,z532,z3,z4,z5,z7]),(0,[z1,z2,z30,z55,z4,z5,z7]),(0,[z1,z2,z533,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z534,z5,z7])],[(0,[z535,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z103,z3,z4,z5,z7])]],
   [[(0,[z130,z1,z2,z3,z4,z5,z47]),(0,[z1,z2,z28,z3,z11,z5,z7]),(1,[z1,z2,z109,z4,z7,z110])],[(0,[z1,z2,z3,z536,z4,z5,z7]),(0,[z1,z537,z2,z3,z4,z5,z7]),(0,[z538,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z145,z3,z18,z4,z5]),(0,[z539,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z540]),(0,[z1,z2,z3,z4,z5,z7,z97]),(0,[z1,z541,z2,z3,z4,z5,z7])],[(1,[z148,z139,z3,z4,z5,z7]),(0,[z1,z2,z145,z3,z4,z5,z7]),(0,[z1,z88,z2,z30,z3,z4,z5]),(0,[z1,z2,z542,z3,z4,z5,z7])],[(0,[z543,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z544,z3,z4,z5,z7]),(0,[z545,z1,z2,z3,z4,z5,z7]),(0,[z546,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z223,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z547,z7]),(1,[z1,z2,z3,z4,z5,z47]),(0,[z156,z1,z2,z3,z166,z5,z7]),(0,[z1,z2,z548,z3,z4,z5,z7]),(0,[z1,z2,z549,z3,z4,z5,z7]),(0,[z1,z2,z550,z3,z4,z5,z7])],[(0,[z130,z156,z2,z3,z4,z5,z7])],[(0,[z1,z2,z551,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z552,z5,z7])]],
   [[(0,[z1,z553,z2,z3,z4,z5,z7]),(0,[z1,z2,z30,z3,z348,z4,z5]),(0,[z1,z2,z554,z3,z4,z5,z7])],[(0,[z555,z1,z2,z3,z4,z5,z7]),(0,[z556,z1,z2,z3,z4,z5,z7]),(0,[z557,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z558,z4,z5,z7]),(0,[z1,z2,z559,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z560]),(0,[z1,z2,z3,z4,z5,z7,z561])],[(0,[z1,z2,z330,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z562,z5,z7]),(0,[z1,z2,z563,z3,z4,z5,z110]),(0,[z1,z2,z564,z3,z4,z5,z7])],[(0,[z1,z2,z3,z565,z4,z5,z7]),(0,[z566,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z567]),(0,[z1,z2,z28,z3,z4,z5,z7]),(0,[z1,z2,z66,z3,z4,z7,z110]),(0,[z1,z2,z66,z306,z4,z5,z7]),(0,[z568,z1,z2,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z97,z81]),(0,[z1,z2,z569,z3,z4,z5,z7])],[(0,[z1,z2,z98,z3,z4,z20,z5]),(0,[z1,z2,z3,z570,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z571,z7]),(0,[z1,z2,z3,z4,z5,z7,z572]),(0,[z1,z2,z573,z3,z4,z5,z7])],[(0,[z1,z2,z151,z3,z18,z5,z7]),(0,[z1,z2,z3,z4,z574,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z575]),(0,[z1,z576,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z339,z7])],[(0,[z1,z2,z3,z4,z77,z7,z81]),(0,[z1,z2,z577,z3,z4,z5,z7]),(0,[z1,z2,z578,z3,z4,z5,z7]),(0,[z1,z171,z2,z3,z4,z5,z7]),(0,[z1,z579,z2,z3,z4,z5,z7]),(0,[z580,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z20,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z581,z5,z7]),(0,[z582,z1,z2,z3,z4,z5,z7]),(0,[z583,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z42,z3,z4,z7,z81])],[(0,[z1,z2,z3,z584,z4,z5,z7])],[(0,[z1,z152,z3,z34,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z585]),(0,[z586,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z587,z4,z5,z7]),(0,[z1,z2,z3,z4,z20,z7,z22])],[(0,[z1,z2,z588,z3,z4,z5,z7]),(0,[z1,z589,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z590,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z591])],[(0,[z1,z2,z3,z4,z592,z5,z7]),(0,[z1,z2,z593,z3,z4,z5,z7]),(1,[z130,z2,z3,z48,z5,z7]),(0,[z594,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z595,z3,z4,z5,z7]),(0,[z1,z2,z3,z144,z4,z5,z7])],[(0,[z1,z596,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z597,z7]),(0,[z84,z2,z3,z4,z5,z56,z7])]],
   [[(0,[z1,z171,z2,z3,z4,z41,z7])],[(0,[z598,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z599,z4,z5,z7]),(0,[z1,z600,z2,z3,z4,z5,z7]),(0,[z1,z2,z601,z3,z4,z5,z7]),(0,[z602,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z603,z3,z4,z5,z7])],[(0,[z1,z2,z604,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z605]),(0,[z1,z2,z3,z4,z76,z7,z81]),(0,[z1,z2,z3,z4,z5,z56,z7]),(0,[z1,z398,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z606,z4,z5,z7]),(0,[z1,z2,z3,z607,z4,z5,z7])],[(1,[z1,z2,z330,z3,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z608]),(0,[z1,z2,z609,z3,z4,z5,z7]),(0,[z1,z2,z3,z610,z4,z5,z7])],[(0,[z1,z2,z3,z144,z4,z7,z81])],[(0,[z1,z88,z3,z4,z5,z7,z75])],[(0,[z1,z2,z611,z3,z4,z5,z7]),(0,[z1,z398,z2,z191,z4,z5,z7])],[(0,[z1,z2,z612,z3,z4,z5,z7])]],
   [[(0,[z0,z1,z2,z45,z4,z5,z7]),(0,[z613,z1,z2,z3,z4,z5,z7])],[(0,[z614,z1,z2,z3,z4,z5,z7]),(0,[z1,z615,z2,z3,z4,z5,z7]),(0,[z616,z1,z2,z3,z4,z5,z7]),(1,[z1,z398,z191,z4,z5,z7]),(0,[z1,z2,z113,z98,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z77,z7]),(0,[z1,z2,z3,z4,z5,z7,z617]),(0,[z1,z2,z3,z4,z618,z5,z7]),(0,[z619,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z620,z4,z5,z7]),(0,[z1,z2,z3,z621,z4,z5,z7])],[(0,[z84,z1,z2,z3,z4,z5,z56]),(1,[z2,z3,z211,z4,z5,z7])],[(0,[z1,z2,z30,z3,z4,z5,z56]),(0,[z1,z2,z622,z3,z4,z5,z7]),(0,[z1,z88,z2,z3,z4,z5,z126]),(0,[z623,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z624,z3,z4,z5,z7]),(0,[z1,z2,z42,z3,z4,z5,z422]),(0,[z1,z2,z161,z3,z4,z5,z7])],[(0,[z625,z1,z2,z3,z4,z5,z7])],[(0,[z1,z626,z2,z3,z4,z5,z7]),(1,[z62,z2,z3,z4,z76,z7]),(0,[z1,z627,z2,z3,z4,z5,z7]),(0,[z1,z2,z628,z3,z4,z5,z7]),(0,[z1,z629,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z630,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z631]),(0,[z1,z2,z3,z632,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z633])]],
   [[(0,[z1,z634,z2,z3,z4,z5,z7]),(0,[z1,z2,z635,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z20,z5,z15]),(0,[z1,z2,z3,z636,z4,z5,z7])],[(0,[z1,z2,z637,z3,z4,z5,z7]),(0,[z1,z638,z2,z3,z4,z5,z7]),(0,[z1,z88,z2,z3,z4,z5,z56]),(0,[z1,z2,z639,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z640]),(0,[z1,z2,z3,z4,z20,z5,z22])],[(0,[z1,z2,z3,z4,z5,z7,z641]),(0,[z1,z2,z642,z3,z4,z5,z7]),(0,[z1,z29,z2,z3,z4,z5,z126]),(0,[z1,z2,z3,z4,z5,z7,z643])],[(0,[z644,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z645,z3,z4,z5,z7])],[(0,[z1,z646,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z647,z4,z5,z7]),(0,[z1,z2,z3,z648,z4,z5,z7]),(0,[z1,z649,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z650,z7]),(0,[z1,z2,z373,z3,z4,z5,z7]),(0,[z1,z651,z2,z3,z4,z5,z7])],[(0,[z138,z1,z2,z3,z4,z5,z375]),(0,[z1,z2,z652,z3,z4,z5,z7]),(0,[z1,z2,z653,z3,z4,z5,z7]),(0,[z1,z654,z2,z3,z4,z5,z7])],[(0,[z1,z172,z2,z109,z3,z4,z7]),(0,[z655,z1,z2,z3,z4,z5,z7])],[(0,[z656,z1,z2,z3,z4,z5,z7]),(0,[z657,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z658,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z7]),(0,[z1,z2,z3,z4,z659,z5,z7]),(0,[z1,z29,z2,z3,z4,z5,z56]),(0,[z1,z25,z2,z3,z34,z5,z7]),(0,[z1,z660,z2,z3,z4,z5,z7]),(0,[z1,z661,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z306,z4,z5,z7]),(0,[z1,z2,z3,z4,z662,z5,z7]),(0,[z1,z663,z2,z3,z4,z5,z7])]],
   [[(1,[z1,z2,z3,z4,z5,z375]),(0,[z1,z664,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z176,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z665]),(1,[z1,z2,z3,z286,z4,z5]),(1,[z1,z2,z28,z5,z7,z12]),(1,[z1,z2,z563,z3,z4,z5])],[(0,[z1,z2,z3,z666,z4,z5,z7]),(0,[z62,z1,z2,z3,z4,z77,z7]),(0,[z1,z2,z3,z667,z4,z5,z7]),(0,[z1,z29,z3,z4,z5,z126,z7]),(0,[z1,z2,z668,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z669])],[(0,[z1,z2,z3,z670,z4,z5,z7]),(0,[z1,z2,z3,z4,z671,z5,z7]),(0,[z1,z2,z3,z4,z5,z56,z15])],[(0,[z1,z2,z672,z3,z4,z5,z7]),(0,[z1,z673,z2,z3,z4,z5,z7]),(0,[z1,z2,z98,z3,z4,z5,z8]),(0,[z1,z674,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z56,z22])],[(0,[z1,z2,z3,z675,z4,z5,z7]),(1,[z1,z2,z78,z3,z4,z5]),(1,[z1,z2,z3,z176,z5,z7])],[(0,[z1,z2,z3,z4,z5,z7,z676])],[(0,[z1,z2,z30,z161,z3,z4,z5]),(0,[z1,z2,z113,z3,z181,z5,z7]),(0,[z1,z2,z3,z4,z677,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z426,z7]),(0,[z1,z2,z3,z4,z5,z7,z678]),(0,[z1,z2,z3,z4,z5,z679,z7]),(0,[z1,z88,z2,z3,z4,z20,z5]),(0,[z1,z2,z373,z3,z4,z5,z12]),(0,[z1,z680,z2,z3,z4,z5,z7])],[(0,[z138,z1,z236,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z681]),(0,[z1,z2,z682,z3,z4,z5,z7]),(0,[z1,z2,z161,z55,z3,z4,z5])],[(0,[z1,z2,z3,z4,z683,z5,z7]),(0,[z1,z2,z3,z4,z48,z5,z7]),(0,[z1,z2,z3,z684,z4,z5,z7])],[(0,[z1,z2,z3,z18,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z12]),(0,[z1,z2,z3,z685,z4,z5,z7]),(0,[z686,z1,z2,z3,z4,z5,z7])],[(0,[z1,z2,z687,z3,z4,z5,z7]),(0,[z1,z88,z2,z161,z3,z4,z5]),(0,[z1,z2,z688,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z689,z5,z7]),(0,[z1,z2,z690,z3,z4,z5,z7]),(0,[z1,z2,z161,z3,z4,z5,z15]),(0,[z1,z2,z113,z3,z4,z339,z7])],[(0,[z1,z2,z691,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z7,z692]),(0,[z1,z2,z3,z4,z5,z7,z693]),(0,[z1,z2,z3,z4,z5,z7,z694]),(0,[z1,z2,z161,z3,z4,z5,z22])],[(0,[z695,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z164,z5,z7]),(0,[z1,z2,z3,z4,z696,z5,z7]),(0,[z1,z2,z3,z697,z4,z5,z7]),(0,[z1,z2,z563,z3,z4,z5,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z7,z698]),(0,[z1,z2,z3,z699,z4,z5,z7])],[(1,[z1,z2,z3,z70,z5,z7]),(0,[z84,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z700,z3,z4,z5,z7]),(0,[z1,z2,z3,z286,z4,z26,z5])],[(0,[z1,z236,z2,z3,z4,z5,z7]),(0,[z1,z29,z2,z161,z3,z4,z5]),(0,[z1,z701,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z702,z5,z7]),(1,[z1,z2,z3,z4,z5,z422])],[(1,[z1,z2,z30,z348,z4,z5]),(1,[z1,z2,z3,z4,z5,z61])],[(0,[z1,z1,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z365,z7]),(0,[z1,z2,z3,z4,z5,z7,z703])],[(0,[z1,z2,z3,z4,z5,z5,z7]),(0,[z1,z2,z704,z3,z4,z5,z7]),(0,[z1,z2,z109,z3,z306,z4,z7])],[(0,[z1,z2,z42,z19,z3,z4,z7])],[(0,[z1,z2,z3,z705,z4,z5,z7]),(0,[z706,z1,z2,z3,z4,z5,z7])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z5,z7]),(0,[z118,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z707]),(0,[z0,z2,z23,z4,z5,z6]),(1,[z2,z3,z4,z708,z7]),(0,[z84,z2,z3,z4,z5,z56]),(0,[z1,z2,z3,z4,z5,z709]),(0,[z710,z2,z3,z4,z5,z7]),(0,[z2,z3,z711,z4,z5,z7])],[(0,[z1,z2,z712,z3,z5,z7]),(0,[z1,z2,z3,z4,z5,z713])],[(0,[z0,z2,z23,z4,z5,z7]),(0,[z1,z2,z3,z4,z714,z7]),(0,[z1,z2,z3,z70,z5,z229]),(0,[z1,z2,z42,z487,z3,z7])],[(0,[z1,z2,z30,z3,z176,z5]),(0,[z1,z2,z624,z3,z7,z81]),(0,[z1,z2,z452,z3,z181,z5]),(0,[z1,z2,z715,z3,z5,z7])]],
   [[(0,[z1,z2,z716,z3,z4,z5]),(0,[z1,z2,z3,z521,z7,z81]),(0,[z1,z2,z3,z4,z5,z717]),(0,[z718,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z719])],[(0,[z130,z2,z3,z48,z99,z7]),(0,[z62,z2,z3,z4,z76,z7]),(0,[z1,z2,z720,z3,z4,z5]),(0,[z1,z29,z3,z4,z5,z126]),(0,[z1,z2,z42,z19,z3,z54])],[(0,[z118,z2,z103,z3,z4,z7]),(0,[z1,z2,z103,z3,z4,z7]),(0,[z1,z2,z330,z103,z3,z7]),(0,[z1,z2,z3,z4,z5,z721]),(0,[z722,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z723]),(0,[z1,z2,z3,z68,z7,z81])],[(0,[z1,z724,z3,z4,z5,z7]),(1,[z1,z3,z4,z5,z723]),(0,[z1,z88,z2,z3,z4,z59]),(0,[z1,z2,z3,z142,z5,z7])]],
   [[(0,[z1,z2,z725,z3,z4,z7]),(0,[z1,z2,z3,z4,z5,z312]),(0,[z726,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z727,z7]),(0,[z1,z2,z3,z728,z5,z7]),(0,[z729,z2,z3,z4,z5,z7]),(0,[z1,z2,z730,z4,z5,z7]),(0,[z1,z2,z169,z3,z4,z5])],[(0,[z1,z2,z731,z4,z5,z7]),(0,[z1,z2,z3,z732,z5,z7]),(0,[z130,z2,z3,z733,z5,z7]),(0,[z32,z2,z3,z4,z76,z7]),(0,[z1,z2,z3,z4,z734,z7]),(1,[z1,z730,z4,z5,z7]),(0,[z1,z2,z735,z3,z4,z5]),(0,[z1,z2,z736,z4,z7,z110])],[(0,[z1,z2,z737,z3,z4,z5]),(0,[z1,z2,z3,z738,z4,z5]),(1,[z1,z2,z739,z3,z4])],[(0,[z1,z2,z740,z3,z4,z5]),(0,[z1,z741,z3,z4,z5,z7]),(0,[z1,z2,z3,z742,z4,z7]),(0,[z1,z3,z4,z5,z723,z75])]],
   [[(0,[z1,z2,z743,z3,z5,z7]),(0,[z1,z2,z3,z744,z5,z7]),(0,[z2,z3,z745,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z746]),(0,[z1,z2,z3,z4,z747,z7]),(0,[z2,z3,z4,z5,z7,z748]),(0,[z1,z2,z3,z181,z339,z7])],[(0,[z1,z2,z3,z749,z5,z7]),(0,[z17,z1,z103,z18,z4,z7]),(0,[z1,z2,z3,z328,z7,z81])],[(0,[z1,z88,z3,z4,z5,z159]),(0,[z1,z2,z3,z750,z5,z7]),(0,[z1,z2,z3,z4,z43,z81])],[(0,[z1,z2,z3,z4,z5,z375]),(0,[z17,z1,z169,z18,z4,z5]),(0,[z1,z29,z240,z3,z4,z5]),(0,[z1,z2,z3,z4,z20,z486]),(0,[z1,z2,z751,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z752,z5,z7]),(0,[z17,z1,z145,z18,z4,z5]),(0,[z1,z2,z3,z4,z5,z753]),(0,[z1,z2,z3,z286,z4,z5]),(0,[z1,z2,z3,z754,z5,z7]),(0,[z1,z2,z42,z19,z3,z7]),(0,[z755,z2,z3,z4,z5,z7]),(0,[z1,z2,z114,z3,z5,z422]),(0,[z1,z2,z533,z19,z3,z7])],[(0,[z1,z2,z756,z3,z4,z5]),(0,[z1,z2,z736,z4,z5,z7])],[(0,[z1,z2,z757,z4,z5,z7]),(0,[z1,z2,z758,z3,z4,z5]),(0,[z1,z2,z3,z4,z759,z7]),(0,[z1,z2,z109,z736,z4,z7])],[(0,[z760,z2,z3,z4,z5,z7]),(0,[z1,z2,z98,z487,z3,z4])]],
   [[(0,[z1,z2,z3,z4,z5,z761]),(0,[z1,z2,z3,z4,z426,z47]),(0,[z2,z3,z4,z5,z762,z7]),(0,[z1,z2,z3,z763,z5,z7]),(0,[z764,z2,z3,z4,z5,z7]),(0,[z765,z2,z3,z4,z5,z7]),(0,[z1,z2,z78,z3,z4,z5]),(0,[z1,z2,z161,z98,z3,z4]),(0,[z1,z2,z739,z3,z4,z7])],[(0,[z1,z2,z3,z4,z766,z7]),(0,[z1,z2,z3,z4,z5,z767])],[(0,[z1,z2,z768,z3,z4,z7]),(0,[z1,z2,z769,z3,z4,z7]),(0,[z1,z2,z3,z181,z5,z208]),(0,[z1,z2,z770,z3,z144,z7]),(0,[z1,z2,z114,z3,z176,z5])],[(0,[z1,z2,z3,z771,z5,z7]),(0,[z1,z2,z3,z772,z5,z7]),(0,[z326,z2,z3,z4,z5,z56]),(0,[z773,z2,z3,z4,z5,z7]),(0,[z774,z2,z3,z4,z5,z7])]],
   [[(0,[z69,z2,z3,z4,z77,z229]),(0,[z1,z2,z775,z5,z7,z12]),(0,[z1,z2,z30,z776,z4,z5])],[(0,[z84,z2,z3,z4,z5,z762]),(0,[z2,z3,z777,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z778]),(0,[z1,z25,z223,z3,z26,z5])],[(0,[z1,z2,z3,z4,z779,z7]),(0,[z1,z2,z3,z4,z780,z7]),(0,[z1,z2,z3,z781,z5,z7]),(0,[z1,z2,z782,z3,z4,z5])],[(0,[z2,z783,z3,z4,z5,z7]),(0,[z1,z784,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z785,z7]),(0,[z1,z2,z786,z3,z4,z5]),(0,[z17,z1,z184,z18,z4,z7]),(0,[z2,z3,z4,z5,z7,z787]),(0,[z1,z2,z788,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z789])]],
   [[(0,[z2,z790,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z791,z7]),(0,[z1,z2,z3,z4,z5,z792]),(0,[z1,z2,z3,z4,z5,z793]),(0,[z1,z2,z3,z70,z5,z150]),(0,[z1,z2,z532,z19,z3,z7]),(0,[z1,z2,z109,z4,z7,z110]),(0,[z1,z2,z715,z3,z5,z15])],[(0,[z1,z2,z794,z3,z4,z7]),(0,[z1,z2,z795,z4,z5,z7]),(0,[z1,z2,z55,z3,z4,z59])],[(0,[z148,z139,z3,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z796]),(0,[z1,z2,z797,z3,z4,z7]),(0,[z1,z2,z3,z4,z5,z798]),(0,[z1,z2,z3,z4,z5,z799]),(0,[z1,z2,z30,z274,z4,z5]),(0,[z1,z2,z42,z770,z3,z7])],[(0,[z210,z2,z3,z4,z5,z7]),(0,[z1,z3,z4,z800,z41,z7]),(0,[z1,z2,z3,z4,z5,z801]),(0,[z1,z2,z3,z4,z802,z7])]],
   [[],[(0,[z1,z2,z3,z4,z5,z47]),(0,[z2,z3,z166,z733,z5,z7]),(0,[z1,z2,z3,z4,z5,z803]),(0,[z1,z2,z3,z4,z5,z422])],[(0,[z138,z804,z3,z4,z5,z7]),(0,[z179,z2,z45,z4,z5,z7]),(0,[z1,z2,z805,z3,z5,z7]),(0,[z1,z2,z806,z3,z4,z5]),(0,[z1,z2,z807,z3,z5,z7]),(0,[z1,z2,z3,z4,z5,z808]),(0,[z1,z2,z3,z4,z809,z7]),(0,[z1,z2,z30,z348,z4,z5]),(0,[z1,z2,z3,z4,z5,z61]),(0,[z2,z3,z4,z5,z7,z810]),(0,[z1,z2,z161,z452,z3,z4])],[(0,[z236,z804,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z811]),(0,[z583,z2,z3,z4,z5,z56]),(0,[z812,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z813,z5,z7]),(0,[z1,z2,z3,z4,z814,z7]),(0,[z1,z2,z306,z736,z4,z7]),(0,[z1,z2,z55,z4,z5,z444]),(0,[z1,z2,z770,z3,z7,z81]),(0,[z1,z2,z114,z3,z20,z81])]],
   [[(0,[z1,z2,z3,z4,z5,z815]),(0,[z1,z2,z3,z816,z5,z7]),(0,[z1,z29,z2,z3,z176,z5])],[(0,[z1,z804,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z817]),(0,[z1,z2,z3,z733,z5,z7]),(0,[z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z3,z818,z5,z7])],[(0,[z2,z804,z3,z4,z5,z7]),(0,[z1,z2,z819,z3,z5,z7]),(0,[z1,z2,z3,z4,z5,z820]),(0,[z1,z2,z3,z775,z5,z7])],[(0,[z1,z2,z3,z4,z5,z821]),(0,[z1,z2,z3,z4,z822,z7]),(0,[z1,z2,z3,z4,z59,z61])]],
   [[(0,[z1,z2,z3,z4,z5,z823]),(0,[z1,z2,z3,z4,z659,z22]),(0,[z17,z1,z18,z4,z5,z7]),(0,[z1,z3,z4,z5,z126,z723]),(0,[z1,z2,z472,z98,z3,z4]),(0,[z1,z2,z42,z3,z54,z5])],[(0,[z2,z3,z166,z5,z7,z605]),(0,[z2,z3,z166,z76,z7,z81]),(0,[z1,z2,z3,z824,z5,z7]),(0,[z1,z2,z3,z4,z825,z7]),(0,[z1,z2,z19,z770,z3,z7])],[(0,[z1,z2,z826,z3,z4,z7]),(0,[z1,z2,z827,z3,z4,z5]),(0,[z1,z2,z3,z4,z708,z7]),(0,[z17,z131,z18,z4,z5,z7]),(0,[z1,z2,z3,z828,z4,z5]),(0,[z1,z29,z603,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z251]),(0,[z1,z2,z829,z4,z5,z7])],[(0,[z337,z2,z3,z4,z5,z762]),(0,[z1,z3,z4,z5,z7,z830])]],
   [[(1,[z2,z745,z4,z5,z7]),(0,[z2,z3,z4,z708,z77,z7]),(0,[z17,z1,z730,z4,z5,z7]),(0,[z2,z184,z3,z211,z4,z7]),(0,[z831,z2,z3,z4,z5,z7]),(0,[z1,z2,z184,z145,z3,z4]),(0,[z1,z2,z169,z184,z3,z4]),(0,[z1,z2,z55,z4,z5,z349])],[(0,[z1,z2,z832,z4,z5,z7]),(0,[z1,z2,z833,z4,z5,z7]),(0,[z2,z3,z4,z5,z762,z8]),(0,[z446,z2,z3,z4,z5,z56]),(0,[z1,z2,z3,z4,z5,z834])],[(0,[z1,z2,z3,z4,z5,z835]),(0,[z1,z2,z3,z836,z5,z7]),(0,[z1,z152,z3,z34,z5,z7]),(0,[z1,z2,z3,z4,z5,z837]),(0,[z1,z29,z3,z4,z5,z723]),(0,[z838,z2,z3,z4,z5,z7]),(0,[z1,z2,z472,z114,z3,z5]),(0,[z1,z2,z739,z3,z4,z22])],[(0,[z1,z2,z3,z4,z5,z839]),(0,[z1,z2,z3,z164,z77,z7]),(0,[z840,z2,z3,z4,z5,z7])]],
   [[(0,[z841,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z842,z5,z7])],[(0,[z1,z2,z843,z3,z4,z5]),(0,[z1,z2,z844,z4,z5,z7]),(0,[z845,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z846,z4,z5]),(0,[z1,z2,z42,z19,z3,z422]),(0,[z1,z2,z113,z569,z3,z5]),(0,[z1,z2,z533,z114,z3,z5]),(0,[z1,z2,z3,z4,z20,z22])],[(0,[z1,z2,z3,z4,z5,z847]),(0,[z1,z2,z3,z4,z5,z848]),(0,[z69,z2,z3,z4,z77,z150]),(0,[z1,z2,z30,z667,z4,z5]),(0,[z1,z730,z18,z4,z5,z7]),(0,[z1,z171,z79,z3,z4,z7]),(0,[z1,z2,z11,z775,z5,z7]),(0,[z1,z2,z109,z4,z251,z110]),(0,[z1,z3,z4,z5,z7,z849]),(0,[z1,z2,z42,z19,z3,z61]),(0,[z1,z2,z113,z114,z3,z59])],[(0,[z1,z2,z850,z3,z5,z7]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z1,z191,z730,z4,z5,z7]),(0,[z1,z2,z563,z109,z4,z110])]],
   [[(0,[z2,z3,z4,z5,z7,z852]),(0,[z1,z2,z305,z87,z5,z7]),(0,[z1,z171,z78,z3,z4,z41])],[(0,[z1,z2,z3,z4,z5,z853]),(0,[z1,z2,z55,z776,z4,z5]),(0,[z1,z2,z98,z3,z4,z59])],[(0,[z0,z2,z363,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z854]),(0,[z1,z2,z3,z4,z426,z7]),(0,[z130,z2,z3,z164,z5,z7]),(0,[z2,z3,z4,z76,z708,z7]),(0,[z1,z3,z855,z26,z5,z7]),(0,[z1,z171,z3,z4,z800,z7]),(0,[z1,z2,z55,z496,z4,z5])],[(0,[z1,z2,z856,z4,z5,z7]),(0,[z1,z857,z3,z4,z5,z7]),(0,[z118,z2,z330,z3,z5,z7]),(0,[z1,z2,z330,z3,z5,z7]),(0,[z1,z88,z3,z4,z5,z75]),(0,[z2,z3,z144,z7,z97,z81])]],
   [[(0,[z1,z2,z3,z858,z4,z7]),(0,[z1,z2,z859,z3,z4,z5]),(0,[z1,z2,z330,z145,z3,z5]),(0,[z1,z2,z569,z3,z4,z20])],[(0,[z130,z2,z3,z48,z5,z312])],[(0,[z1,z860,z3,z4,z5,z7]),(0,[z1,z2,z3,z861,z4,z5]),(0,[z1,z2,z3,z4,z862,z7]),(0,[z1,z2,z3,z4,z5,z60])],[(0,[z1,z863,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z864]),(0,[z1,z2,z3,z4,z865,z5]),(0,[z1,z171,z3,z4,z65,z41]),(0,[z1,z2,z66,z288,z4,z7])]],
   [[(0,[z1,z2,z3,z4,z5,z866]),(0,[z1,z2,z3,z4,z867,z5]),(0,[z1,z2,z3,z868,z4,z5]),(0,[z1,z2,z3,z869,z5,z7])],[(0,[z143,z139,z3,z4,z5,z7]),(0,[z2,z3,z4,z5,z7,z97]),(0,[z1,z398,z191,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z870]),(0,[z1,z3,z730,z4,z5,z7]),(0,[z1,z2,z871,z3,z4,z7]),(0,[z1,z2,z872,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z873]),(1,[z804,z3,z4,z5,z7]),(0,[z874,z2,z3,z4,z5,z7]),(0,[z17,z1,z330,z18,z5,z7])],[(0,[z2,z3,z211,z4,z5,z7]),(0,[z1,z2,z3,z4,z875,z7]),(0,[z1,z2,z3,z4,z5,z150]),(0,[z131,z2,z3,z4,z5,z876]),(0,[z1,z2,z3,z4,z877,z7]),(0,[z1,z2,z878,z3,z4,z5]),(0,[z1,z2,z113,z3,z280,z5])]],
   [[(0,[z2,z23,z402,z4,z5,z7]),(0,[z1,z3,z4,z5,z7,z879]),(0,[z1,z2,z3,z48,z426,z7]),(0,[z69,z2,z3,z4,z708,z7])],[(0,[z179,z2,z666,z4,z5,z7]),(0,[z543,z2,z45,z4,z5,z7]),(0,[z1,z2,z3,z4,z880,z7]),(0,[z1,z25,z3,z26,z5,z7]),(0,[z1,z2,z28,z85,z5,z7]),(0,[z1,z152,z3,z855,z5,z7]),(0,[z1,z2,z3,z881,z5,z7]),(1,[z1,z2,z770,z3,z7]),(0,[z1,z2,z882,z3,z4,z5])],[(0,[z1,z883,z3,z4,z5,z7]),(0,[z1,z2,z3,z884,z5,z7]),(0,[z156,z2,z3,z166,z5,z7]),(0,[z2,z3,z4,z76,z426,z7]),(0,[z1,z2,z3,z885,z5,z7]),(0,[z1,z2,z329,z98,z3,z4])],[(0,[z1,z2,z886,z3,z4,z7]),(0,[z1,z2,z3,z4,z5,z887]),(0,[z244,z2,z3,z166,z5,z7]),(0,[z888,z2,z3,z4,z5,z7]),(0,[z1,z25,z3,z286,z26,z5]),(0,[z1,z2,z30,z3,z4,z59]),(0,[z244,z2,z3,z4,z5,z889])]],
   [[(0,[z1,z2,z3,z4,z890,z7]),(0,[z1,z2,z3,z4,z5,z891]),(0,[z1,z2,z109,z607,z4,z7]),(0,[z1,z2,z3,z4,z892,z5]),(1,[z1,z2,z736,z4,z7])],[(0,[z1,z2,z3,z4,z893,z7]),(0,[z1,z2,z3,z4,z5,z894]),(0,[z69,z2,z3,z164,z77,z7]),(0,[z1,z2,z3,z895,z5,z7]),(0,[z1,z2,z30,z570,z4,z5]),(0,[z1,z2,z98,z739,z3,z4])],[(0,[z1,z2,z3,z896,z5,z7]),(0,[z123,z2,z3,z166,z5,z7]),(0,[z2,z169,z3,z211,z4,z5]),(0,[z1,z2,z3,z4,z5,z897])],[(0,[z1,z2,z3,z4,z5,z898]),(0,[z1,z2,z3,z4,z899,z7]),(0,[z1,z88,z2,z3,z176,z5]),(0,[z1,z2,z98,z3,z142,z7])]],
   [[(0,[z244,z2,z3,z4,z77,z7]),(0,[z192,z2,z3,z4,z5,z8]),(0,[z1,z2,z900,z3,z4,z5]),(0,[z1,z2,z3,z4,z59,z7])],[(0,[z1,z2,z901,z4,z5,z7]),(0,[z1,z2,z902,z3,z4,z5]),(0,[z337,z2,z3,z4,z5,z8]),(0,[z17,z211,z18,z4,z5,z7]),(0,[z1,z2,z903,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z904]),(0,[z1,z2,z3,z4,z339,z7])],[(0,[z2,z23,z745,z4,z5,z7]),(0,[z1,z2,z3,z4,z905,z7]),(0,[z1,z2,z3,z4,z5,z906]),(0,[z1,z2,z161,z739,z3,z4])],[(0,[z1,z2,z3,z166,z426,z7]),(0,[z1,z2,z3,z4,z5,z876]),(0,[z118,z2,z169,z3,z4,z5]),(0,[z1,z2,z305,z11,z5,z7]),(0,[z1,z2,z3,z4,z43,z5]),(0,[z1,z2,z113,z114,z3,z339])]],
   [[(0,[z69,z2,z3,z4,z426,z7]),(0,[z156,z2,z3,z733,z5,z7]),(0,[z1,z2,z3,z907,z5,z7]),(0,[z118,z2,z145,z3,z4,z5]),(0,[z1,z2,z145,z3,z4,z5]),(0,[z1,z2,z908,z3,z5,z7]),(0,[z1,z2,z3,z4,z20,z453])],[(0,[z1,z2,z3,z4,z909,z5]),(0,[z1,z2,z3,z4,z800,z7]),(0,[z1,z2,z28,z5,z7,z12]),(0,[z1,z2,z563,z3,z4,z5])],[(0,[z1,z2,z3,z4,z910,z5]),(0,[z2,z3,z4,z733,z5,z7]),(0,[z2,z3,z166,z164,z5,z7]),(0,[z1,z2,z3,z164,z5,z150]),(0,[z911,z2,z3,z4,z5,z7]),(1,[z1,z3,z4,z800,z7])],[(0,[z1,z2,z3,z4,z5,z912]),(0,[z2,z3,z4,z708,z5,z7]),(0,[z1,z2,z3,z4,z913,z7]),(0,[z1,z2,z3,z914,z4,z5]),(0,[z1,z2,z3,z4,z5,z915]),(1,[z1,z2,z776,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z916]),(0,[z69,z2,z3,z70,z77,z7]),(0,[z1,z2,z3,z271,z7,z81])],[(0,[z1,z2,z917,z3,z4,z7]),(0,[z1,z2,z918,z4,z5,z7]),(0,[z1,z2,z3,z705,z7,z81]),(1,[z2,z3,z4,z5,z762]),(0,[z1,z29,z3,z4,z5,z194]),(0,[z2,z3,z4,z5,z56,z762]),(0,[z1,z88,z3,z4,z5,z723]),(0,[z1,z2,z3,z621,z7,z81]),(0,[z1,z2,z3,z176,z5,z7]),(0,[z244,z2,z3,z4,z5,z919])],[(0,[z1,z2,z3,z4,z5,z206]),(0,[z1,z2,z3,z4,z5,z920]),(0,[z130,z2,z3,z48,z5,z47]),(0,[z1,z2,z3,z4,z921,z7]),(0,[z1,z2,z3,z164,z5,z7]),(0,[z2,z145,z3,z211,z4,z5]),(0,[z1,z2,z3,z4,z5,z922]),(0,[z1,z2,z776,z4,z5,z349])],[(0,[z1,z2,z3,z4,z5,z923]),(0,[z138,z39,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z924]),(0,[z1,z2,z169,z151,z3,z5]),(0,[z1,z3,z4,z800,z5,z7]),(0,[z1,z88,z3,z201,z4,z5]),(0,[z1,z2,z373,z28,z5,z12])]],
   [[(0,[z1,z2,z3,z4,z5,z925]),(0,[z0,z2,z23,z4,z5,z206]),(0,[z1,z2,z3,z4,z99,z7]),(0,[z1,z2,z3,z4,z926,z7]),(0,[z1,z172,z3,z4,z173,z7]),(0,[z1,z2,z348,z776,z4,z5]),(1,[z1,z2,z715,z3,z5]),(0,[z1,z2,z739,z3,z4,z20])],[(0,[z138,z236,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z927])],[(0,[z1,z2,z3,z4,z5,z928]),(0,[z1,z2,z3,z4,z5,z929]),(0,[z1,z2,z745,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z930]),(0,[z1,z2,z55,z4,z5,z246]),(0,[z1,z2,z114,z3,z4,z59])],[(0,[z1,z2,z3,z4,z5,z365]),(0,[z118,z2,z184,z3,z4,z7]),(0,[z1,z2,z184,z3,z4,z7]),(0,[z1,z2,z373,z3,z4,z5]),(0,[z1,z2,z66,z306,z4,z7])]],
   [[(0,[z148,z414,z3,z4,z5,z7]),(0,[z1,z2,z931,z4,z5,z7]),(0,[z0,z2,z745,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z932]),(0,[z1,z2,z3,z933,z5,z7]),(0,[z1,z2,z169,z330,z3,z5]),(0,[z1,z2,z3,z4,z65,z5]),(0,[z1,z29,z153,z3,z4,z5]),(0,[z1,z2,z934,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z889])],[(0,[z1,z3,z4,z5,z7,z935]),(0,[z1,z2,z936,z3,z4,z5]),(0,[z1,z2,z770,z3,z5,z7]),(0,[z1,z2,z161,z98,z3,z176])],[(0,[z1,z2,z3,z4,z937,z7]),(0,[z199,z2,z3,z4,z5,z8]),(0,[z1,z2,z938,z3,z4,z5]),(0,[z1,z2,z3,z4,z939,z5])],[(0,[z1,z2,z940,z3,z4,z5]),(0,[z1,z2,z103,z145,z3,z4]),(0,[z1,z2,z3,z4,z5,z941]),(0,[z1,z2,z3,z4,z20,z512]),(0,[z1,z2,z942,z3,z4,z5]),(0,[z943,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z142,z20,z7])]],
   [[(0,[z1,z2,z3,z4,z99,z312]),(0,[z1,z2,z3,z558,z7,z81]),(0,[z1,z2,z3,z164,z76,z7]),(0,[z1,z2,z3,z431,z5,z15]),(0,[z1,z2,z944,z3,z4,z5]),(0,[z1,z2,z4,z775,z5,z7]),(0,[z1,z2,z3,z181,z5,z15])],[(0,[z1,z2,z3,z70,z5,z7]),(0,[z1,z2,z3,z4,z5,z945]),(0,[z1,z172,z3,z4,z800,z7]),(0,[z1,z2,z3,z946,z5,z7]),(0,[z1,z2,z947,z3,z4,z5]),(0,[z1,z2,z55,z3,z176,z5])],[(0,[z1,z2,z948,z3,z5,z7]),(0,[z244,z2,z3,z4,z426,z7]),(0,[z1,z2,z770,z3,z4,z7]),(0,[z1,z2,z19,z3,z4,z43])],[(0,[z179,z2,z745,z4,z5,z7]),(0,[z118,z2,z151,z3,z5,z7]),(0,[z2,z151,z3,z211,z5,z7]),(0,[z1,z2,z151,z3,z5,z7]),(0,[z1,z2,z184,z151,z3,z7]),(0,[z1,z2,z3,z4,z5,z949])]],
   [[(0,[z1,z2,z3,z4,z950,z7]),(0,[z1,z2,z3,z4,z5,z951]),(0,[z1,z2,z3,z952,z5,z7]),(0,[z1,z2,z953,z3,z4,z5]),(0,[z1,z2,z151,z145,z3,z5]),(0,[z1,z2,z3,z4,z5,z954])],[(0,[z955,z2,z3,z4,z5,z7]),(0,[z1,z25,z3,z855,z5,z7]),(0,[z1,z3,z4,z855,z5,z7]),(0,[z1,z172,z132,z3,z4,z7]),(0,[z1,z2,z715,z3,z181,z5]),(0,[z1,z2,z3,z4,z59,z15])],[(0,[z2,z3,z4,z76,z7,z73]),(0,[z1,z2,z3,z956,z5,z7]),(0,[z62,z2,z3,z4,z708,z7]),(0,[z1,z2,z391,z114,z3,z5]),(0,[z17,z118,z18,z4,z5,z7]),(0,[z1,z3,z4,z5,z723,z7]),(0,[z1,z2,z66,z736,z4,z7]),(0,[z1,z2,z776,z4,z5,z7]),(0,[z1,z2,z715,z3,z4,z5]),(0,[z1,z2,z3,z4,z59,z22])],[(0,[z1,z2,z3,z4,z957,z5]),(0,[z1,z2,z3,z4,z5,z958]),(0,[z1,z88,z3,z4,z677,z5])]],
   [[(0,[z138,z236,z3,z4,z5,z375]),(0,[z121,z2,z3,z4,z5,z8]),(0,[z1,z2,z184,z330,z3,z7]),(0,[z2,z3,z959,z4,z5,z7]),(0,[z1,z2,z3,z4,z960,z5]),(0,[z1,z29,z2,z3,z4,z59]),(0,[z1,z2,z3,z181,z5,z422])],[(0,[z236,z3,z336,z4,z5,z7])],[(0,[z17,z1,z151,z18,z5,z7]),(0,[z1,z25,z544,z3,z5,z7]),(0,[z1,z2,z223,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z961]),(0,[z1,z152,z382,z3,z5,z7]),(0,[z1,z2,z28,z5,z60,z12]),(0,[z1,z2,z3,z4,z5,z919])],[(0,[z1,z2,z3,z4,z5,z962]),(0,[z1,z2,z963,z3,z4,z5]),(0,[z130,z2,z3,z48,z426,z7]),(0,[z1,z2,z55,z4,z5,z293]),(0,[z1,z2,z964,z3,z5,z7]),(0,[z965,z2,z3,z4,z5,z7]),(0,[z1,z2,z113,z715,z3,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z966]),(0,[z1,z2,z3,z967,z5,z7]),(0,[z1,z2,z3,z4,z968,z5]),(0,[z1,z2,z28,z775,z5,z7])],[(0,[z1,z2,z3,z969,z5,z7]),(0,[z1,z2,z3,z970,z5,z7]),(0,[z971,z2,z3,z4,z5,z7])],[(0,[z1,z2,z3,z972,z5,z7]),(0,[z1,z2,z973,z3,z4,z5]),(0,[z244,z2,z3,z144,z7,z81]),(0,[z974,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z176,z5,z15])],[(0,[z1,z2,z3,z4,z5,z975]),(0,[z244,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z976,z4,z5]),(0,[z1,z2,z3,z176,z5,z22])]],
   [[(0,[z1,z2,z977,z4,z5,z7]),(0,[z1,z2,z978,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z979])],[(0,[z1,z2,z980,z4,z5,z7]),(0,[z1,z981,z3,z4,z5,z7]),(0,[z1,z2,z982,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z983]),(0,[z984,z2,z3,z4,z5,z7]),(0,[z1,z2,z113,z114,z3,z5])],[(0,[z1,z2,z169,z103,z3,z4]),(0,[z1,z2,z3,z736,z4,z7]),(0,[z1,z2,z42,z19,z3,z43]),(0,[z1,z2,z739,z3,z4,z5])],[(0,[z138,z236,z3,z4,z5,z365]),(0,[z1,z2,z3,z985,z5,z7]),(0,[z1,z2,z3,z986,z5,z7]),(0,[z2,z3,z4,z5,z7,z987]),(0,[z1,z2,z3,z988,z5,z7]),(0,[z1,z2,z3,z4,z5,z989]),(0,[z1,z2,z98,z3,z181,z81])]],
   [[(0,[z1,z2,z3,z4,z5,z990]),(0,[z1,z2,z3,z4,z20,z650]),(0,[z1,z2,z161,z3,z4,z127]),(0,[z1,z2,z3,z54,z4,z5])],[(0,[z1,z2,z3,z4,z991,z7]),(0,[z17,z210,z18,z4,z5,z7]),(0,[z1,z2,z151,z103,z3,z7]),(0,[z1,z2,z3,z992,z5,z7]),(0,[z1,z2,z3,z54,z5,z81])],[(0,[z1,z2,z3,z4,z5,z993]),(0,[z1,z2,z3,z994,z5,z7]),(0,[z1,z2,z3,z4,z995,z7]),(0,[z2,z3,z733,z48,z5,z7]),(0,[z1,z2,z3,z4,z996,z7]),(0,[z1,z171,z3,z4,z41,z7]),(0,[z1,z2,z113,z3,z232,z5]),(0,[z1,z2,z3,z176,z5,z422])],[(0,[z1,z2,z3,z4,z5,z997]),(0,[z69,z2,z3,z4,z77,z7]),(0,[z131,z2,z3,z4,z5,z998]),(0,[z1,z2,z3,z181,z449,z5]),(0,[z1,z2,z114,z715,z3,z5]),(0,[z1,z2,z161,z98,z3,z142])]],
   [[(0,[z131,z2,z3,z4,z5,z7]),(0,[z1,z2,z999,z3,z4,z5]),(0,[z1,z2,z3,z1000,z5,z7]),(0,[z1,z2,z3,z4,z5,z1001]),(0,[z130,z2,z3,z48,z5,z7]),(0,[z1,z2,z1002,z3,z4,z5]),(0,[z1,z2,z3,z4,z1003,z7]),(0,[z1,z2,z3,z4,z5,z1004]),(0,[z1,z2,z3,z1005,z5,z7]),(0,[z1,z2,z3,z1006,z4,z5])],[(0,[z1,z2,z3,z4,z99,z47]),(0,[z244,z2,z3,z48,z5,z7]),(0,[z244,z2,z3,z4,z76,z7]),(0,[z2,z103,z3,z211,z4,z7]),(0,[z1,z2,z1007,z3,z4,z5]),(0,[z1,z2,z1008,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1,z2,z98,z3,z4,z61]),(0,[z1,z2,z98,z3,z176,z5])],[(0,[z148,z804,z3,z4,z5,z7]),(0,[z1,z2,z1010,z3,z5,z7]),(0,[z1,z2,z42,z652,z3,z7]),(0,[z1,z2,z3,z4,z1011,z7]),(0,[z1,z2,z3,z855,z5,z7]),(0,[z1,z2,z1012,z3,z4,z5]),(0,[z1,z2,z3,z4,z20,z61])],[(0,[z1,z2,z1013,z4,z5,z7]),(0,[z1,z2,z3,z164,z5,z229]),(0,[z1,z2,z3,z4,z1014,z7]),(1,[z1,z3,z855,z5,z7])]],
   [[(0,[z1,z2,z3,z1015,z4,z5]),(0,[z1,z2,z3,z1016,z4,z5])],[(0,[z1,z2,z1017,z3,z4,z7]),(0,[z1,z2,z1018,z3,z4,z5]),(0,[z1,z2,z3,z776,z4,z5]),(0,[z1,z1019,z3,z4,z5,z7])],[(0,[z804,z139,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1020,z7]),(0,[z1,z2,z3,z4,z1021,z7]),(0,[z1,z2,z3,z4,z5,z1022]),(0,[z1,z2,z3,z4,z5,z1023]),(0,[z244,z2,z3,z164,z5,z7]),(0,[z1,z2,z3,z4,z1024,z5]),(0,[z1025,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z1026,z7])],[(0,[z1,z2,z3,z4,z1027,z7]),(0,[z1,z2,z3,z4,z426,z312]),(1,[z2,z3,z733,z5,z7]),(0,[z1,z2,z3,z1028,z5,z7]),(0,[z1,z2,z3,z4,z5,z762]),(0,[z539,z2,z3,z4,z5,z56]),(0,[z2,z330,z3,z211,z5,z7]),(0,[z1,z88,z515,z3,z4,z5]),(0,[z1,z2,z114,z3,z339,z7])]],
   [[(1,[z1,z2,z775,z5,z7]),(0,[z1,z2,z305,z775,z5,z7]),(0,[z1,z2,z161,z3,z4,z315]),(0,[z1,z2,z3,z181,z534,z5])],[(0,[z2,z745,z45,z4,z5,z7]),(0,[z1,z2,z3,z1029,z4,z5]),(0,[z623,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z5,z1030]),(0,[z1,z3,z34,z855,z5,z7]),(0,[z1,z3,z4,z173,z800,z7]),(0,[z1,z2,z30,z406,z4,z5]),(0,[z1,z1031,z3,z4,z5,z7])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z1032,z4,z5,z7]),(0,[z1,z398,z730,z4,z5,z7]),(0,[z1033,z2,z3,z4,z5,z7]),(0,[z1,z2,z3,z181,z5,z486])],[(0,[z1,z2,z3,z4,z5,z1034]),(0,[z1,z1035,z3,z4,z5,z7]),(0,[z1,z2,z3,z4,z5,z998]),(0,[z1,z2,z3,z4,z5,z1036]),(0,[z1,z2,z3,z144,z7,z81]),(0,[z1,z2,z1037,z4,z5,z7])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 4 128 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 560) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 560).take 458) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1018)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [560, 458] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 99).take 29).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [99, 29] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 4) (nb2 := 128) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_86589

theorem PEqualNP.Outside.L_meta_86589 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241288 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241288 * 2 ^ 32 + 3907577856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86589.solve