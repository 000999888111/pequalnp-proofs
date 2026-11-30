import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88621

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
  Nat.testBit (3939033216 * 2 ^ 32 + 3925909504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0805783c1bc16db5#64 ++ 0x00805783c1bc16db#64 ++ 0xfbcff87c3fc3fffb#64 ++ 0xffbcff87c3fc3fff#64 : BitVec 256),
   (0x44130bddc5dce383#64 ++ 0x544130bddc5dce38#64 ++ 0x3d731fffc7fce38d#64 ++ 0x53d731fffc7fce38#64 : BitVec 256),
   (0x226c1d82eeef02d0#64 ++ 0xc226c1d82eeef02d#64 ++ 0xaffc1f87ffff03fe#64 ++ 0x7affc1f87ffff03f#64 : BitVec 256),
   (0x017ba0077036b760#64 ++ 0x3017ba0077036b76#64 ++ 0xceffe007f87fffff#64 ++ 0xfceffe007f87ffff#64 : BitVec 256),
   (0xe0fedee8007bd800#64 ++ 0x0e0fedee8007bd80#64 ++ 0xf0fffff8007ffc0f#64 ++ 0x9f0fffff8007ffc0#64 : BitVec 256),
   (0x1fbff777bf000000#64 ++ 0x01fbff777bf00000#64 ++ 0xff7fffffff800000#64 ++ 0x1ff7fffffff80000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0805783c1bc16db5 0x00805783c1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1 : W := mkw 0x1e8457708f000000 0x01e8457708f00000 0x31001ff807800000 0x031001ff80780000

def z2 : W := mkw 0x1fbff777bf000000 0x01fbff777bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z3 : W := mkw 0x1ffff777ff36b760 0x31ffff777ff36b76 0xffffffffffffffff 0xffffffffffffffff

def z4 : W := mkw 0x226c1d82eeef02d0 0xc226c1d82eeef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z5 : W := mkw 0x44130bddc5dce383 0x544130bddc5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z6 : W := mkw 0xe0fedee8007bd800 0x0e0fedee8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z7 : W := mkw 0x017ba0077036b760 0x3017ba0077036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z8 : W := mkw 0xe0fedee800fbfdb5 0x0e0fedee800fbfdb 0xf0fffff8007fffff 0xff0fffff8007ffff

def z9 : W := mkw 0x44130bdd8558c000 0x044130bdd8558c00 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z10 : W := mkw 0x226c14022a230050 0x8226c14022a23005 0x828c000038030072 0x2828c00003803007

def z11 : W := mkw 0xe2fa87c2e43e9240 0xce2fa87c2e43e924 0x04300783c03c0004 0x004300783c03c000

def z12 : W := mkw 0xe2fedfeaeeffdad0 0xce2fedfeaeeffdad 0xffffffffffffffff 0xffffffffffffffff

def z13 : W := mkw 0xecfffffddfffffb7 0x5ecfffffddfffffb 0xffffffffffffffff 0xffffffffffffffff

def z14 : W := mkw 0x0153a0055036b760 0x30153a0055036b76 0x4083e000007fffff 0xe4083e000007ffff

def z15 : W := mkw 0x40000080401c8202 0x540000080401c820 0x00000000003c0004 0x000000000003c000

def z16 : W := mkw 0x4000088840dce383 0x54000088840dce38 0x00000000007ce38d 0x400000000007ce38

def z17 : W := mkw 0x013ba00730000000 0x0013ba0073000000 0xce7fe007f8000000 0x1ce7fe007f800000

def z18 : W := mkw 0x1f012117ff042760 0x31f012117ff04276 0x0f000007ff8003f0 0x60f000007ff8003f

def z19 : W := mkw 0x2068088260ef02d0 0xc2068088260ef02d 0x8efc0007f87f03fe 0x78efc0007f87f03f

def z20 : W := mkw 0x0413035585000000 0x0041303558500000 0x3d731fffc7800000 0x13d731fffc780000

def z21 : W := mkw 0x080120141b8025b5 0x0080120141b8025b 0x0b0000043f8003f0 0x60b0000043f8003f

def z22 : W := mkw 0x226c1c826aef02d0 0xc226c1c826aef02d 0x828c0000387f03fe 0x6828c0000387f03f

def z23 : W := mkw 0x480578bc5bddefb7 0x5480578bc5bddefb 0xfbcff87c3fffffff 0xffbcff87c3ffffff

def z24 : W := mkw 0x000418000ac10090 0x0000418000ac1009 0xabcc18043fc303fa 0x7abcc18043fc303f

def z25 : W := mkw 0xe0fac6e8003ad800 0x0e0fac6e8003ad80 0x5033e7f8003cfc05 0x85033e7f8003cfc0

def z26 : W := mkw 0xe8fffefc1bfbfdb5 0x0e8fffefc1bfbfdb 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z27 : W := mkw 0x0412034184000000 0x0041203418400000 0x04300783c0000000 0x004300783c000000

def z28 : W := mkw 0x206c1c80006b0000 0x0206c1c80006b000 0xa0fc1f80007f000e 0x1a0fc1f80007f000

def z29 : W := mkw 0x02000982eecc02d0 0xc02000982eecc02d 0x2f701f87fffc03fc 0x72f701f87fffc03f

def z30 : W := mkw 0x44120bd9c5dcc283 0x544120bd9c5dcc28 0x35301ffbc7bc0004 0x035301ffbc7bc000

def z31 : W := mkw 0x1fbfff7fbfc16db5 0x01fbfff7fbfc16db 0xffffffffffc3fffb 0xfffffffffffc3fff

def z32 : W := mkw 0x000410000a000000 0x0000410000a00000 0xab4c18043f800000 0x1ab4c18043f80000

def z33 : W := mkw 0x0069200670262760 0x0006920067026276 0xceffe007f87fffff 0xfceffe007f87ffff

def z34 : W := mkw 0x40165ae80059c800 0x040165ae80059c80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z35 : W := mkw 0x04010115c5842383 0x504010115c584238 0x0d000007c7800380 0x40d000007c780038

def z36 : W := mkw 0xa0ecd42000231800 0x0a0ecd4200023180 0xc08ce00000031c02 0x8c08ce00000031c0

def z37 : W := mkw 0xe0fa86c0003a9000 0x0e0fa86c0003a900 0x00300780003c0004 0x000300780003c000

def z38 : W := mkw 0xe0ecdca8007bd800 0x0e0ecdca8007bd80 0xc08ce000007ffc0f 0x8c08ce000007ffc0

def z39 : W := mkw 0x1bacf4223a000000 0x01bacf4223a00000 0xc20ce00038000000 0x0c20ce0003800000

def z40 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z41 : W := mkw 0x0001200410002520 0x0000120041000252 0xcacfe0043843fffb 0xfcacfe0043843fff

def z42 : W := mkw 0x001300054014a300 0x1001300054014a30 0x0c730007c07ce38d 0x50c730007c07ce38

def z43 : W := mkw 0x1fbff777bf010c34 0x01fbff777bf010c3 0xffffffffff831c72 0xbffffffffff831c7

def z44 : W := mkw 0x063f1757af000000 0x0063f1757af00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z45 : W := mkw 0x017a800360369240 0x3017a80036036924 0x04300003c03c0004 0x004300003c03c000

def z46 : W := mkw 0x0128a00230000000 0x00128a0023000000 0xc20ce00038000000 0x0c20ce0003800000

def z47 : W := mkw 0x1fbff777bf10b520 0x31fbff777bf10b52 0xff7fffffff80fc01 0x9ff7fffffff80fc0

def z48 : W := mkw 0x0113a0051010b520 0x30113a0051010b52 0x4003e0000000fc01 0x84003e0000000fc0

def z49 : W := mkw 0x0a2d7536bf000000 0x00a2d7536bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z50 : W := mkw 0x00bed66000000000 0x000bed6600000000 0xf07ffff800000000 0x1f07ffff80000000

def z51 : W := mkw 0x022c1502ae000000 0x0022c1502ae00000 0xaf7c1f87ff800000 0x1af7c1f87ff80000

def z52 : W := mkw 0x0817783d5bd5efb5 0x10817783d5bd5efb 0xfffff87fffffffff 0xffffff87ffffffff

def z53 : W := mkw 0x17ba8743a4000000 0x017ba8743a400000 0x04300783c0000000 0x004300783c000000

def z54 : W := mkw 0x080470201a010c34 0x0080470201a010c3 0xc28ce00038031c72 0xac28ce00038031c7

def z55 : W := mkw 0x4c177bfddfddefb7 0x54c177bfddfddefb 0xffffffffffffffff 0xffffffffffffffff

def z56 : W := mkw 0x667e1fc3eeff82d2 0xd667e1fc3eeff82d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z57 : W := mkw 0x44130add41dce383 0x544130add41dce38 0x10030078007ce38d 0x410030078007ce38

def z58 : W := mkw 0xffffffffbf7bd800 0x0ffffffffbf7bd80 0xfffffffffffffc0f 0x9fffffffffffffc0

def z59 : W := mkw 0x1bbef6623a000000 0x01bbef6623a00000 0xf27ffff838000000 0x1f27ffff83800000

def z60 : W := mkw 0x4040088840fef7e3 0x74040088840fef7e 0x00800000007fffff 0xe00800000007ffff

def z61 : W := mkw 0x5e845ff88fc84083 0x45e845ff88fc8408 0x31001ff807800000 0x031001ff80780000

def z62 : W := mkw 0x5f132bdfffdce383 0x55f132bdfffdce38 0x3f731ffffffce38d 0x53f731ffffffce38

def z63 : W := mkw 0x0113a0055014b720 0x30113a0055014b72 0x4c73e007c07cff8d 0xd4c73e007c07cff8

def z64 : W := mkw 0x080570341b002520 0x0080570341b00252 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z65 : W := mkw 0x080570341b000000 0x0080570341b00000 0xfb4ff87c3f800000 0x1fb4ff87c3f80000

def z66 : W := mkw 0x00000180c40c0200 0x400000180c40c020 0x04300783c03c0004 0x004300783c03c000

def z67 : W := mkw 0xe0fedee840ffdad0 0xce0fedee840ffdad 0xf0fffff8007fffff 0xff0fffff8007ffff

def z68 : W := mkw 0x40120bc8c4dcc280 0x440120bc8c4dcc28 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z69 : W := mkw 0x017aa00230329460 0x2017aa0023032946 0xc2ffe000387ffc7f 0xbc2ffe000387ffc7

def z70 : W := mkw 0x0001000400002100 0x0000100040000210 0x084300040040e389 0x5084300040040e38

def z71 : W := mkw 0x0101200510002520 0x3010120051000252 0x0000000000000000 0x0000000000000000

def z72 : W := mkw 0x00000980c4cc0280 0x400000980c4cc028 0x2d701f87c7fc038c 0x52d701f87c7fc038

def z73 : W := mkw 0x17bba747b4000000 0x017bba747b400000 0xce7fe787f8000000 0x1ce7fe787f800000

def z74 : W := mkw 0xfefedff88f7bd800 0x0fefedff88f7bd80 0xf1fffff807fffc0f 0x9f1fffff807fffc0

def z75 : W := mkw 0x1f857777bf000000 0x01f857777bf00000 0x3f001fffff800000 0x03f001fffff80000

def z76 : W := mkw 0x00ba864000000000 0x000ba86400000000 0x0030078000000000 0x0003007800000000

def z77 : W := mkw 0x0801603c11006d25 0x00801603c11006d2 0x5003e0780000fc01 0x85003e0780000fc0

def z78 : W := mkw 0x206c1c800aeb0090 0x0206c1c800aeb009 0xabfc1f843fff03fe 0x7abfc1f843fff03f

def z79 : W := mkw 0x22041d808ec90090 0xc22041d808ec9009 0xabcc1f843fc303fa 0x7abcc1f843fc303f

def z80 : W := mkw 0x1eac5772af000000 0x01eac5772af00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z81 : W := mkw 0x226c1d82aeeb00d0 0xc226c1d82aeeb00d 0xa38c1f803f830072 0x2a38c1f803f83007

def z82 : W := mkw 0x007a800000329000 0x0007a80000032900 0xc0ffe000007ffc0f 0x9c0ffe000007ffc0

def z83 : W := mkw 0x40120ac80058c000 0x040120ac80058c00 0x30731ff8007ce00d 0x130731ff8007ce00

def z84 : W := mkw 0x0905783f7bc56ff5 0x30905783f7bc56ff 0xffcff87fffc3fffb 0xfffcff87fffc3fff

def z85 : W := mkw 0xe000088800494800 0x0e00008880049480 0x0000000000000000 0x0000000000000000

def z86 : W := mkw 0x236cb4023a231470 0xa236cb4023a23147 0xc28ce00038031c72 0xac28ce00038031c7

def z87 : W := mkw 0x44000bd885c84083 0x444000bd885c8408 0x31001ff807800000 0x031001ff80780000

def z88 : W := mkw 0x20400080402e0240 0xc20400080402e024 0x00000000003c0004 0x000000000003c000

def z89 : W := mkw 0x04130bd5c5cc0280 0x404130bd5c5cc028 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z90 : W := mkw 0x090120177b8427f5 0x3090120177b8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z91 : W := mkw 0x457babdff5fef7e3 0x7457babdff5fef7e 0xffffffffffffffff 0xffffffffffffffff

def z92 : W := mkw 0x40130acd405ce300 0x140130acd405ce30 0x3c731fffc07ce38d 0x53c731fffc07ce38

def z93 : W := mkw 0x1f012117bf000000 0x01f012117bf00000 0x0f000007ff800000 0x00f000007ff80000

def z94 : W := mkw 0x017ba987f4feb7e0 0x7017ba987f4feb7e 0xefffff87ffffffff 0xfefffff87fffffff

def z95 : W := mkw 0x097ff83f7bf7fff5 0x3097ff83f7bf7fff 0xfffff87fffffffff 0xffffff87ffffffff

def z96 : W := mkw 0x1d93e27511000000 0x01d93e2751100000 0x5003e07800000000 0x05003e0780000000

def z97 : W := mkw 0x2040088040ef02d0 0xc2040088040ef02d 0x00800000007f03fe 0x600800000007f03f

def z98 : W := mkw 0xe0400888007bd800 0x0e0400888007bd80 0x00800000007ffc0f 0x800800000007ffc0

def z99 : W := mkw 0x226c5daaeeef4ad0 0xc226c5daaeeef4ad 0xffffffffffffffff 0xffffffffffffffff

def z100 : W := mkw 0x000458280ac14890 0x0000458280ac1489 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z101 : W := mkw 0x011320077014a760 0x3011320077014a76 0x0e730007f87ce3fd 0x70e730007f87ce3f

def z102 : W := mkw 0x080458380bc14895 0x0080458380bc1489 0x3100187807800000 0x0310018780780000

def z103 : W := mkw 0xe1fffeef307bd800 0x0e1fffeef307bd80 0xfefffffff87ffc0f 0x9fefffffff87ffc0

def z104 : W := mkw 0x0c1773759f000000 0x00c1773759f00000 0xff7fffffff800000 0x1ff7fffffff80000

def z105 : W := mkw 0x007b00076036a340 0x1007b00076036a34 0x8eff0007f87fe3ff 0x78eff0007f87fe3f

def z106 : W := mkw 0x086d783e7be76ff5 0x0086d783e7be76ff 0xfffff87fffffffff 0xffffff87ffffffff

def z107 : W := mkw 0x45132bdff5dce7e3 0x745132bdff5dce7e 0x3f731ffffffce3fd 0x73f731ffffffce3f

def z108 : W := mkw 0x22680582e42e0240 0xc22680582e42e024 0x04300783c03c0004 0x004300783c03c000

def z109 : W := mkw 0x3ffffff7ffef02d0 0xc3ffffff7ffef02d 0xffffffffffff03fe 0x7ffffffffffff03f

def z110 : W := mkw 0x453babdff5dce383 0x5453babdff5dce38 0xff7ffffffffce38d 0x5ff7ffffffffce38

def z111 : W := mkw 0x17fa8743e4369240 0x317fa8743e436924 0x04300783c03c0004 0x004300783c03c000

def z112 : W := mkw 0x20400880006b0000 0x020400880006b000 0x00800000007f000e 0x000800000007f000

def z113 : W := mkw 0x0168a00270261660 0x20168a0027026166 0xcefce007f87f1ffe 0xfcefce007f87f1ff

def z114 : W := mkw 0x1c80427001000000 0x01c8042700100000 0x1000007800000000 0x0100000780000000

def z115 : W := mkw 0x4c057bfc9fc96db7 0x44c057bfc9fc96db 0xfbcffffc3fc3fffb 0xffbcffffc3fc3fff

def z116 : W := mkw 0x0113a00510000000 0x00113a0051000000 0x4003e00000000000 0x04003e0000000000

def z117 : W := mkw 0x097ff0377b36b760 0x3097ff0377b36b76 0xfffff87fffffffff 0xffffff87ffffffff

def z118 : W := mkw 0x00041980cecd0290 0x400041980cecd029 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z119 : W := mkw 0x0004502000010800 0x0000450200001080 0xc08ce00000031c02 0x8c08ce00000031c0

def z120 : W := mkw 0xa8ecf4201a231c34 0x0a8ecf4201a231c3 0xc28ce00038031c72 0xac28ce00038031c7

def z121 : W := mkw 0x080538141bc125b5 0x0080538141bc125b 0xabcc18043fc303fa 0x7abcc18043fc303f

def z122 : W := mkw 0x22041d808ec90090 0xc22041d808ec9009 0x21001f8007800000 0x021001f800780000

def z123 : W := mkw 0x237fbd87feffb7f0 0xf237fbd87feffb7f 0xefffff87ffffffff 0xfefffff87fffffff

def z124 : W := mkw 0x0000080800c16db5 0x00000080800c16db 0x008000000043fffb 0xe008000000043fff

def z125 : W := mkw 0x441303d5c51c8202 0x5441303d5c51c820 0x3d731fffc7bc0004 0x13d731fffc7bc000

def z126 : W := mkw 0x020001008e800090 0xc020001008e80009 0x0100000007800000 0x0010000000780000

def z127 : W := mkw 0xe8845ef80bc94895 0x0e8845ef80bc9489 0x31001ff807800000 0x031001ff80780000

def z128 : W := mkw 0x44132bddd5dce7a3 0x544132bddd5dce7a 0xffffffffffffffff 0xffffffffffffffff

def z129 : W := mkw 0x0400035085000000 0x0040003508500000 0x31001ff807800000 0x031001ff80780000

def z130 : W := mkw 0x1fbff777ff8402d0 0xc1fbff777ff8402d 0xff7fffffff8003f0 0x7ff7fffffff8003f

def z131 : W := mkw 0x1fbff777ff842383 0x51fbff777ff84238 0xff7fffffff800380 0x5ff7fffffff80038

def z132 : W := mkw 0x057ba357f536b760 0x3057ba357f536b76 0xffffffffffffffff 0xffffffffffffffff

def z133 : W := mkw 0x3becfda2feef02d0 0xc3becfda2feef02d 0xeffcff87ffff03fe 0x7effcff87ffff03f

def z134 : W := mkw 0x000538041ac125b0 0x0000538041ac125b 0xebcff8043fc3fffb 0xfebcff8043fc3fff

def z135 : W := mkw 0x1fbff777ff042760 0x31fbff777ff04276 0xff7fffffff8003f0 0x7ff7fffffff8003f

def z136 : W := mkw 0x2a6d7dbeffef6ff5 0xc2a6d7dbeffef6ff 0xffffffffffffffff 0xffffffffffffffff

def z137 : W := mkw 0xa0ecdca0006b1800 0x0a0ecdca0006b180 0xe0fcff80007f1c0e 0x9e0fcff80007f1c0

def z138 : W := mkw 0x0101200770042760 0x3010120077004276 0x0e000007f80003f0 0x60e000007f80003f

def z139 : W := mkw 0x457ba3c7f43eb762 0x7457ba3c7f43eb76 0xceffe787f87fffff 0xfceffe787f87ffff

def z140 : W := mkw 0xe4ffdffdc5fffb83 0x5e4ffdffdc5fffb8 0xfdffffffc7ffff8f 0xdfdffffffc7ffff8

def z141 : W := mkw 0xe040088840ffdad0 0xce040088840ffdad 0x00800000007fffff 0xe00800000007ffff

def z142 : W := mkw 0x02000102ee8402d0 0xc02000102ee8402d 0x0f000007ff8003f0 0x60f000007ff8003f

def z143 : W := mkw 0xc092c2680010d800 0x0c092c2680010d80 0x5003e0780000fc01 0x85003e0780000fc0

def z144 : W := mkw 0x4513abddd5dcf7a3 0x74513abddd5dcf7a 0x7d73ffffc7fcff8d 0xd7d73ffffc7fcff8

def z145 : W := mkw 0x0004582800414800 0x0000458280041480 0xf0cff8780043fc0b 0x9f0cff8780043fc0

def z146 : W := mkw 0x08bffe7c1bc16db5 0x008bffe7c1bc16db 0xfbfffffc3fc3fffb 0xffbfffffc3fc3fff

def z147 : W := mkw 0x44000bd8c5dce383 0x544000bd8c5dce38 0x31001ff807fce38d 0x431001ff807fce38

def z148 : W := mkw 0x0801201411002525 0x0080120141100252 0x0000000000000000 0x0000000000000000

def z149 : W := mkw 0x40130adc01d8e181 0x040130adc01d8e18 0x39731ffc07fce38d 0x539731ffc07fce38

def z150 : W := mkw 0x4413035dc594e383 0x54413035dc594e38 0x1d03007fc780e381 0x41d03007fc780e38

def z151 : W := mkw 0xe8fedef80bfbd895 0x0e8fedef80bfbd89 0xf1fffff807fffc0f 0x9f1fffff807fffc0

def z152 : W := mkw 0x1e0001108f000000 0x01e0001108f00000 0x0100000007800000 0x0010000000780000

def z153 : W := mkw 0x1fbfff77bfc10090 0x01fbfff77bfc1009 0xffffffffffc303fa 0x7ffffffffffc303f

def z154 : W := mkw 0x206c5ca8006b4800 0x0206c5ca8006b480 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z155 : W := mkw 0xe0520ac8007bd800 0x0e0520ac8007bd80 0x30f31ff8007ffc0f 0x930f31ff8007ffc0

def z156 : W := mkw 0x00fed66000329000 0x000fed6600032900 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z157 : W := mkw 0x017a800360369240 0x3017a80036036924 0x8efc0007f87f03fe 0x78efc0007f87f03f

def z158 : W := mkw 0x226c1d82eeffb7f0 0xf226c1d82eeffb7f 0xaffc1f87ffffffff 0xfaffc1f87fffffff

def z159 : W := mkw 0x4013088d40dce383 0x54013088d40dce38 0x0c730007c07ce38d 0x50c730007c07ce38

def z160 : W := mkw 0xe0ec5ee8006b4800 0x0e0ec5ee8006b480 0xb0fc1ff8007f000e 0x1b0fc1ff8007f000

def z161 : W := mkw 0x05012117f58427e3 0x705012117f58427e 0x0f000007ff8003f0 0x60f000007ff8003f

def z162 : W := mkw 0x0168a00230221460 0x20168a0023022146 0xc28ce00038031c72 0xac28ce00038031c7

def z163 : W := mkw 0x1e845f788fc14895 0x01e845f788fc1489 0x31001ff807800000 0x031001ff80780000

def z164 : W := mkw 0x004120045036b760 0x3004120045036b76 0xcacfe004387fffff 0xfcacfe004387ffff

def z165 : W := mkw 0x17bb8757a5000000 0x017bb8757a500000 0x3d731fffc7800000 0x13d731fffc780000

def z166 : W := mkw 0x667b0fdfe5fee3c3 0xd667b0fdfe5fee3c 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z167 : W := mkw 0x01fff6677036b760 0x301fff6677036b76 0xfefffffff87fffff 0xffefffffff87ffff

def z168 : W := mkw 0x17bed763a4000000 0x017bed763a400000 0xf47ffffbc0000000 0x1f47ffffbc000000

def z169 : W := mkw 0x04bfd77585000000 0x004bfd7758500000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z170 : W := mkw 0x1ffff777bf329000 0x01ffff777bf32900 0xfffffffffffffc0f 0x9fffffffffffffc0

def z171 : W := mkw 0x206c1c8040ef02d0 0xc206c1c8040ef02d 0xa0fc1f80007f03fe 0x7a0fc1f80007f03f

def z172 : W := mkw 0x080579bcdfcd6fb5 0x4080579bcdfcd6fb 0xffffffffffffffff 0xffffffffffffffff

def z173 : W := mkw 0x02bed762ae000000 0x002bed762ae00000 0xff7fffffff800000 0x1ff7fffffff80000

def z174 : W := mkw 0x44130bdd85c84083 0x444130bdd85c8408 0x3d731fffc7800000 0x13d731fffc780000

def z175 : W := mkw 0x66171fddcfdde393 0xd66171fddcfdde39 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z176 : W := mkw 0x44130bddc5ddefb7 0x544130bddc5ddefb 0x3df31fffc7ffffff 0xf3df31fffc7fffff

def z177 : W := mkw 0x001320055014a720 0x1001320055014a72 0xceffe007f87fffff 0xfceffe007f87ffff

def z178 : W := mkw 0xa2ecd4222a231850 0x8a2ecd4222a23185 0xc28ce00038031c72 0xac28ce00038031c7

def z179 : W := mkw 0x44010bdc85c86183 0x444010bdc85c8618 0x39431ffc07c0e389 0x539431ffc07c0e38

def z180 : W := mkw 0x17fba747f436b760 0x317fba747f436b76 0xceffe787f87fffff 0xfceffe787f87ffff

def z181 : W := mkw 0x2a045db88fc94895 0xc2a045db88fc9489 0x31001ff807800000 0x031001ff80780000

def z182 : W := mkw 0x5fbff7f7ff1c8202 0x55fbff7f7ff1c820 0xff7fffffffbc0004 0x1ff7fffffffbc000

def z183 : W := mkw 0x0101200770042760 0x3010120077004276 0xcecfe007f843fffb 0xfcecfe007f843fff

def z184 : W := mkw 0x014120077036b760 0x3014120077036b76 0x0e800007f87fffff 0xe0e800007f87ffff

def z185 : W := mkw 0x0805703c1b016d35 0x00805703c1b016d3 0xd28fe0783803fc73 0xad28fe0783803fc7

def z186 : W := mkw 0xe06c1c88007bd800 0x0e06c1c88007bd80 0xa0fc1f80007ffc0f 0x9a0fc1f80007ffc0

def z187 : W := mkw 0x0c177b7d9fc16db5 0x00c177b7d9fc16db 0xffffffffffc3fffb 0xfffffffffffc3fff

def z188 : W := mkw 0x0004582800414800 0x0000458280041480 0x3000187800000000 0x0300018780000000

def z189 : W := mkw 0x02280502a4000000 0x002280502a400000 0x04300783c0000000 0x004300783c000000

def z190 : W := mkw 0xc893e27c1110fd25 0x0c893e27c1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z191 : W := mkw 0x080478281ac16db5 0x0080478281ac16db 0xc28ce0003843fffb 0xec28ce0003843fff

def z192 : W := mkw 0x004000004036b760 0x3004000004036b76 0x00800000007fffff 0xe00800000007ffff

def z193 : W := mkw 0x017ff82f7077ff60 0x3017ff82f7077ff6 0xfefff87ff87fffff 0xffefff87ff87ffff

def z194 : W := mkw 0x080578341bc10090 0x0080578341bc1009 0xfbcff87c3fc303fa 0x7fbcff87c3fc303f

def z195 : W := mkw 0xe07a8888007bd800 0x0e07a8888007bd80 0xc0ffe000007ffc0f 0x9c0ffe000007ffc0

def z196 : W := mkw 0x0a012116ff8427f5 0xc0a012116ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z197 : W := mkw 0x0801683c11c16db5 0x00801683c11c16db 0x5083e0780043fffb 0xe5083e0780043fff

def z198 : W := mkw 0x417baacf707ef760 0x3417baacf707ef76 0xfefffffff87fffff 0xffefffffff87ffff

def z199 : W := mkw 0x4d7ffbfffffffff7 0x74d7ffbfffffffff 0xffffffffffffffff 0xffffffffffffffff

def z200 : W := mkw 0xe2845fe88ec94890 0xce2845fe88ec9489 0x31001ff807800000 0x031001ff80780000

def z201 : W := mkw 0x0028000220000000 0x0002800022000000 0x8e7c0007f8000000 0x18e7c0007f800000

def z202 : W := mkw 0x0068000260260240 0x0006800026026024 0x8efc0007f87f03fe 0x78efc0007f87f03f

def z203 : W := mkw 0x1e9757758f000000 0x01e9757758f00000 0x3d731fffc7800000 0x13d731fffc780000

def z204 : W := mkw 0x0168a0027036b760 0x30168a0027036b76 0xc28ce000387fffff 0xec28ce000387ffff

def z205 : W := mkw 0x0000098084c80080 0x40000098084c8008 0x21001f8007800000 0x021001f800780000

def z206 : W := mkw 0x666c1fdaefef42d3 0xc666c1fdaefef42d 0xbffc1fffffff03fe 0x7bffc1fffffff03f

def z207 : W := mkw 0x0000081801c04081 0x00000081801c0408 0x3100187807800000 0x0310018780780000

def z208 : W := mkw 0x237fbd87feef02d0 0xc237fbd87feef02d 0xefffff87ffff03fe 0x7efffff87ffff03f

def z209 : W := mkw 0x0068000000220000 0x0006800000022000 0x80fc0000007f000e 0x180fc0000007f000

def z210 : W := mkw 0x022c1d82eecc0280 0x4022c1d82eecc028 0xaf7c1f87fffc038c 0x5af7c1f87fffc038

def z211 : W := mkw 0x1ffff777bf221460 0x21ffff777bf22146 0xffffffffff831c72 0xbffffffffff831c7

def z212 : W := mkw 0x0801603411000000 0x0080160341100000 0x5003e07800000000 0x05003e0780000000

def z213 : W := mkw 0x5fbfffffffddefb7 0x55fbfffffffddefb 0xffffffffffffffff 0xffffffffffffffff

def z214 : W := mkw 0x0001081c01c06181 0x00001081c01c0618 0x3943187c07c0e389 0x53943187c07c0e38

def z215 : W := mkw 0x441203c1c41c8202 0x5441203c1c41c820 0x04300783c03c0004 0x004300783c03c000

def z216 : W := mkw 0x5fbff77fbf10e103 0x15fbff77fbf10e10 0xff7fffffff80e001 0x1ff7fffffff80e00

def z217 : W := mkw 0x3ffff7f7ff2e0240 0xc3ffff7f7ff2e024 0xff7fffffffbc0004 0x1ff7fffffffbc000

def z218 : W := mkw 0xe2fedeea2a7bd850 0x8e2fedeea2a7bd85 0xf2fffff8387ffc7f 0xbf2fffff8387ffc7

def z219 : W := mkw 0x1ffff777ff369240 0x31ffff777ff36924 0xff7fffffffbc0004 0x1ff7fffffffbc000

def z220 : W := mkw 0x00000100c4840280 0x400000100c484028 0x0d000007c7800380 0x40d000007c780038

def z221 : W := mkw 0x007a800260369240 0x0007a80026036924 0xceffe007f87fffff 0xfceffe007f87ffff

def z222 : W := mkw 0x0000000000000000 0x0000000000000000 0x8acc0004384303fa 0x78acc0004384303f

def z223 : W := mkw 0xe0ffdefc01fbf981 0x0e0ffdefc01fbf98 0xf9fffffc07ffff8f 0xdf9fffffc07ffff8

def z224 : W := mkw 0x457ba25f7136f763 0x3457ba25f7136f76 0xdeffe07ff87fffff 0xfdeffe07ff87ffff

def z225 : W := mkw 0x226c1d82eeef02d0 0xc226c1d82eeef02d 0x25301f83c7bc0004 0x025301f83c7bc000

def z226 : W := mkw 0x22041d80cecd0290 0xc22041d80cecd029 0x2d701f87c7fc038c 0x52d701f87c7fc038

def z227 : W := mkw 0x226c1d82ae6b0000 0x0226c1d82ae6b000 0xaffc1f87ffff000e 0x1affc1f87ffff000

def z228 : W := mkw 0x4001089c41dce383 0x54001089c41dce38 0x3943187c07fce38d 0x53943187c07fce38

def z229 : W := mkw 0x3e845ff08fc90090 0xc3e845ff08fc9009 0x31001ff807800000 0x031001ff80780000

def z230 : W := mkw 0xe0fedeea607fda40 0x0e0fedeea607fda4 0xfefffffff87fffff 0xffefffffff87ffff

def z231 : W := mkw 0x0001001401000000 0x0000100140100000 0x3943187c07800000 0x13943187c0780000

def z232 : W := mkw 0x226c1502eea702d0 0xc226c1502eea702d 0x8f8c0007ff8303f2 0x68f8c0007ff8303f

def z233 : W := mkw 0x093ff0373b000000 0x0093ff0373b00000 0xff7ff87fff800000 0x1ff7ff87fff80000

def z234 : W := mkw 0xe8857efc1bc96db5 0x0e8857efc1bc96db 0xfbcffffc3fc3fffb 0xffbcffffc3fc3fff

def z235 : W := mkw 0x080570341b010c34 0x0080570341b010c3 0xfbcff87c3f831c72 0xbfbcff87c3f831c7

def z236 : W := mkw 0x226c1d8aeeef6ff5 0xc226c1d8aeeef6ff 0xaffc1f87ffffffff 0xfaffc1f87fffffff

def z237 : W := mkw 0x400008880058c000 0x0400008880058c00 0x00000000007ce00d 0x000000000007ce00

def z238 : W := mkw 0xe1fedeeb607fda40 0x3e1fedeeb607fda4 0xf4fffffbc07ffc0f 0x9f4fffffbc07ffc0

def z239 : W := mkw 0x0000000040842383 0x5000000004084238 0x0000000000000380 0x4000000000000038

def z240 : W := mkw 0x4413025d0110e103 0x14413025d0110e10 0x100300780000e001 0x0100300780000e00

def z241 : W := mkw 0xa2ecdda2eeef1ad0 0xca2ecdda2eeef1ad 0xeffcff87ffff1ffe 0xfeffcff87ffff1ff

def z242 : W := mkw 0x1e8577749f000000 0x01e8577749f00000 0xfb4ffffc3f800000 0x1fb4ffffc3f80000

def z243 : W := mkw 0x017fb8077af7b7f0 0x3017fb8077af7b7f 0xeffff807ffffffff 0xfeffff807fffffff

def z244 : W := mkw 0x2a6c7da2feef0ef4 0xc2a6c7da2feef0ef 0xeffcff87ffff1ffe 0xfeffcff87ffff1ff

def z245 : W := mkw 0x3ffff777bf230050 0x83ffff777bf23005 0xffffffffff830072 0x3ffffffffff83007

def z246 : W := mkw 0x0113a0077014b760 0x30113a0077014b76 0x4e03e007f800fff1 0xe4e03e007f800fff

def z247 : W := mkw 0x1dbff67511000000 0x01dbff6751100000 0xf07ffff800000000 0x1f07ffff80000000

def z248 : W := mkw 0xe0fedee80afbd890 0x0e0fedee80afbd89 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z249 : W := mkw 0xa0fed66000231800 0x0a0fed6600023180 0xf0fffff800031c02 0x9f0fffff800031c0

def z250 : W := mkw 0x667f1fdfefffe3d3 0xd667f1fdfefffe3d 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z251 : W := mkw 0x0013000500000000 0x0001300050000000 0x0c730007c0000000 0x10c730007c000000

def z252 : W := mkw 0xe9fffeff7bfffff5 0x3e9fffeff7bfffff 0xffffffffffffffff 0xffffffffffffffff

def z253 : W := mkw 0x0012024000000000 0x0001202400000000 0x30731ff800000000 0x130731ff80000000

def z254 : W := mkw 0x080450300b000000 0x0080450300b00000 0x3100187807800000 0x0310018780780000

def z255 : W := mkw 0x44130bdd85d8e183 0x544130bdd85d8e18 0x31031ff80780e001 0x031031ff80780e00

def z256 : W := mkw 0x417ba88f70fef7e3 0x7417ba88f70fef7e 0xceffe007f87fffff 0xfceffe007f87ffff

def z257 : W := mkw 0x0400011085800083 0x4040001108580008 0x0100000007800000 0x0010000000780000

def z258 : W := mkw 0x44000bd8c5cc4283 0x444000bd8c5cc428 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z259 : W := mkw 0xc092824000109000 0x0c09282400010900 0x0000000000000000 0x0000000000000000

def z260 : W := mkw 0xf7fedfeba47bd800 0x0f7fedfeba47bd80 0xf4fffffbc07ffc0f 0x9f4fffffbc07ffc0

def z261 : W := mkw 0x0000402800004800 0x0000040280000480 0x5003e0780000fc01 0x85003e0780000fc0

def z262 : W := mkw 0x0001001401802181 0x0000100140180218 0x0900000407800380 0x4090000040780038

def z263 : W := mkw 0x0000010084000000 0x0000001008400000 0x2d701f87c7800000 0x12d701f87c780000

def z264 : W := mkw 0x4c177a7d1bd1edb7 0x14c177a7d1bd1edb 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z265 : W := mkw 0x44130add0158e103 0x144130add0158e10 0x30731ff8007ce00d 0x130731ff8007ce00

def z266 : W := mkw 0x4c177bfddfdce383 0x54c177bfddfdce38 0xff7ffffffffce38d 0x5ff7ffffffffce38

def z267 : W := mkw 0x1f012117bf8025b5 0x01f012117bf8025b 0x0f000007ff8003f0 0x60f000007ff8003f

def z268 : W := mkw 0x080570341b8025b5 0x0080570341b8025b 0xfb4ff87c3f8003f0 0x7fb4ff87c3f8003f

def z269 : W := mkw 0xfffff7f7bf3a9000 0x0fffff7f7bf3a900 0xff7fffffffbc0004 0x1ff7fffffffbc000

def z270 : W := mkw 0xe0845ee800494800 0x0e0845ee80049480 0x30001ff800000000 0x030001ff80000000

def z271 : W := mkw 0xe0fedee8007bd800 0x0e0fedee8007bd80 0x30301ff8003c0004 0x030301ff8003c000

def z272 : W := mkw 0xe0ffdeed407ffb00 0x1e0ffdeed407ffb0 0xfcffffffc07fff8f 0xdfcffffffc07fff8

def z273 : W := mkw 0x44120bc9c4dce383 0x544120bc9c4dce38 0x04300783c07ce38d 0x404300783c07ce38

def z274 : W := mkw 0xffffffffbffbfdb5 0x0ffffffffbffbfdb 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x017ba81f71f6f7e1 0x3017ba81f71f6f7e 0xfffff87fffffffff 0xffffff87ffffffff

def z276 : W := mkw 0x5fbfffffffdce383 0x55fbfffffffdce38 0xff7ffffffffce38d 0x5ff7ffffffffce38

def z277 : W := mkw 0x0005181c0bc16191 0x00005181c0bc1619 0xbbcf187c3fc3e3fb 0x7bbcf187c3fc3e3f

def z278 : W := mkw 0x007a800000329000 0x0007a80000032900 0x00300000003c0004 0x000300000003c000

def z279 : W := mkw 0x003a800000000000 0x0003a80000000000 0xc07fe00000000000 0x1c07fe0000000000

def z280 : W := mkw 0x220414000a010010 0x8220414000a01001 0x0000000000000000 0x0000000000000000

def z281 : W := mkw 0x0000080800c06181 0x00000080800c0618 0x000000000040e389 0x4000000000040e38

def z282 : W := mkw 0x237ba587f43eb760 0xf237ba587f43eb76 0xceffe787f87fffff 0xfceffe787f87ffff

def z283 : W := mkw 0xa0e8840000221000 0x0a0e884000022100 0x0000000000000000 0x0000000000000000

def z284 : W := mkw 0x0168800220221040 0x2016880022022104 0x0000000000000000 0x0000000000000000

def z285 : W := mkw 0xe4ffdffd857bd800 0x0e4ffdffd857bd80 0xfdffffffc7fffc0f 0x9fdffffffc7fffc0

def z286 : W := mkw 0xe26c1d8aeeffdad0 0xce26c1d8aeeffdad 0xaffc1f87ffffffff 0xfaffc1f87fffffff

def z287 : W := mkw 0x66041fd88fc94093 0xc66041fd88fc9409 0x31001ff807800000 0x031001ff80780000

def z288 : W := mkw 0x2a6c5dbaefef4ad5 0xc2a6c5dbaefef4ad 0xbffc1fffffff03fe 0x7bffc1fffffff03f

def z289 : W := mkw 0x44120bc9c45cc202 0x544120bc9c45cc20 0x34731ffbc07ce00d 0x134731ffbc07ce00

def z290 : W := mkw 0xe0fedee840fffb83 0x5e0fedee840fffb8 0xf0fffff8007fff8f 0xdf0fffff8007fff8

def z291 : W := mkw 0x6040088840ffe3d3 0xd6040088840ffe3d 0x00800000007fe3ff 0x600800000007fe3f

def z292 : W := mkw 0x20680480002a0000 0x020680480002a000 0x00300780003c0004 0x000300780003c000

def z293 : W := mkw 0xc092cae80058d800 0x0c092cae80058d80 0x7073fff8007cfc0d 0x97073fff8007cfc0

def z294 : W := mkw 0x2200058084080000 0xc220005808408000 0x0000078000000000 0x0000007800000000

def z295 : W := mkw 0x1f97f7759f000000 0x01f97f7759f00000 0x7103fff807800000 0x07103fff80780000

def z296 : W := mkw 0x1fbff6773b000000 0x01fbff6773b00000 0xd20fe07838000000 0x0d20fe0783800000

def z297 : W := mkw 0x1fbed773af000000 0x01fbed773af00000 0x35301ffbc7800000 0x035301ffbc780000

def z298 : W := mkw 0x013a800320000000 0x0013a80032000000 0x04300003c0000000 0x004300003c000000

def z299 : W := mkw 0x04130115c594a383 0x504130115c594a38 0x0d730007c7fce38d 0x50d730007c7fce38

def z300 : W := mkw 0x0001200410002520 0x0000120041000252 0x4003e0000000fc01 0x84003e0000000fc0

def z301 : W := mkw 0xe0ecdee8006b5800 0x0e0ecdee8006b580 0xf08cfff800031c02 0x8f08cfff800031c0

def z302 : W := mkw 0x4513a25d1110f523 0x34513a25d1110f52 0x5003e0780000fc01 0x85003e0780000fc0

def z303 : W := mkw 0x0000080800c14895 0x00000080800c1489 0x0000000000000000 0x0000000000000000

def z304 : W := mkw 0x226c1d82e46f0240 0xc226c1d82e46f024 0xa4fc1f83c07f000e 0x1a4fc1f83c07f000

def z305 : W := mkw 0x4c132bdddfdce7b7 0x54c132bdddfdce7b 0x3f731ffffffce3fd 0x73f731ffffffce3f

def z306 : W := mkw 0x037fb507fe36b760 0x3037fb507fe36b76 0xefffff87ffffffff 0xfefffff87fffffff

def z307 : W := mkw 0x37fe9fc3eeef02d0 0xc37fe9fc3eeef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z308 : W := mkw 0xffffffffffffdad0 0xcffffffffffffdad 0xffffffffffffffff 0xffffffffffffffff

def z309 : W := mkw 0xe6ffdfffeffffbd3 0xde6ffdfffeffffbd 0xffffffffffffffff 0xffffffffffffffff

def z310 : W := mkw 0x1d93e37595000000 0x01d93e3759500000 0x7d73ffffc7800000 0x17d73ffffc780000

def z311 : W := mkw 0xe0fa8ec8007bd800 0x0e0fa8ec8007bd80 0x00b00780007ffc0f 0x800b00780007ffc0

def z312 : W := mkw 0x0000080000c10090 0x00000080000c1009 0x00800000004303fa 0x600800000004303f

def z313 : W := mkw 0xe4fb8fddc5fef383 0x5e4fb8fddc5fef38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z314 : W := mkw 0x647f1fddc5ffe383 0x5647f1fddc5ffe38 0xbdff1fffc7ffe38f 0x5bdff1fffc7ffe38

def z315 : W := mkw 0x04000101c4040202 0x504000101c404020 0x04000003c0000000 0x004000003c000000

def z316 : W := mkw 0x626c1d8aeeffe3d3 0xd626c1d8aeeffe3d 0xaffc1f87ffffe3ff 0x7affc1f87ffffe3f

def z317 : W := mkw 0x5ffffffffffef7e3 0x75ffffffffffef7e 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x080478381bc14cb5 0x0080478381bc14cb 0xf38cf8783f831c72 0xaf38cf8783f831c7

def z319 : W := mkw 0x17000103a4000000 0x017000103a400000 0x04000003c0000000 0x004000003c000000

def z320 : W := mkw 0x022c1502ee8402d0 0xc022c1502ee8402d 0xaf7c1f87ff8003f0 0x7af7c1f87ff8003f

def z321 : W := mkw 0x1a8454200a000000 0x01a8454200a00000 0x0000000000000000 0x0000000000000000

def z322 : W := mkw 0xa084542000010800 0x0a08454200001080 0x0000000000000000 0x0000000000000000

def z323 : W := mkw 0xe1fffeef707fff60 0x3e1fffeef707fff6 0xfefffffff87fffff 0xffefffffff87ffff

def z324 : W := mkw 0x04010995c5cc2383 0x504010995c5cc238 0x2d701f87c7fc038c 0x52d701f87c7fc038

def z325 : W := mkw 0x1facf772bf000000 0x01facf772bf00000 0xf30cfff83f800000 0x0f30cfff83f80000

def z326 : W := mkw 0x401202c000188000 0x0401202c00018800 0x00300780003c0004 0x000300780003c000

def z327 : W := mkw 0x006800026036b760 0x3006800026036b76 0x8efc0007f87fffff 0xf8efc0007f87ffff

def z328 : W := mkw 0x4413035d8510e103 0x14413035d8510e10 0x3d731fffc780e001 0x13d731fffc780e00

def z329 : W := mkw 0x1f012117ff842383 0x51f012117ff84238 0x0f000007ff800380 0x40f000007ff80038

def z330 : W := mkw 0x0805783c1bc16db5 0x00805783c1bc16db 0x7103f8780780fc01 0x87103f8780780fc0

def z331 : W := mkw 0x44120bd885d8c083 0x444120bd885d8c08 0x31731ff807fce00d 0x131731ff807fce00

def z332 : W := mkw 0x0800602010000c24 0x00800602010000c2 0x4000e00000001c00 0x84000e00000001c0

def z333 : W := mkw 0x217fbc87707fb760 0x3217fbc87707fb76 0xeeffff87f87fffff 0xfeeffff87f87ffff

def z334 : W := mkw 0x001300050010a100 0x1001300050010a10 0x000300000000e001 0x0000300000000e00

def z335 : W := mkw 0x0401091dc5c46383 0x50401091dc5c4638 0x3d43187fc7c0e389 0x53d43187fc7c0e38

def z336 : W := mkw 0x2040088040ffb7f0 0xf2040088040ffb7f 0x00800000007fffff 0xe00800000007ffff

def z337 : W := mkw 0x0004502000000000 0x0000450200000000 0xf04ff87800000000 0x1f04ff8780000000

def z338 : W := mkw 0xc096da680051d800 0x0c096da680051d80 0xf0cff8780043fc0b 0x9f0cff8780043fc0

def z339 : W := mkw 0x1fbfff7fbfc06181 0x01fbfff7fbfc0618 0xff7fffffffc0e389 0x5ff7fffffffc0e38

def z340 : W := mkw 0x0100a00010001420 0x20100a0001000142 0x4000e00000001c00 0x84000e00000001c0

def z341 : W := mkw 0x1f3ba117bf000000 0x01f3ba117bf00000 0xcf7fe007ff800000 0x1cf7fe007ff80000

def z342 : W := mkw 0x080470201a000000 0x0080470201a00000 0xc20ce00038000000 0x0c20ce0003800000

def z343 : W := mkw 0x0413025501000000 0x0041302550100000 0x1003007800000000 0x0100300780000000

def z344 : W := mkw 0xe4530bddc5fffb83 0x5e4530bddc5fffb8 0x3df31fffc7ffff8f 0xd3df31fffc7ffff8

def z345 : W := mkw 0x0068800000221000 0x0006880000022100 0xc08ce00000031c02 0x8c08ce00000031c0

def z346 : W := mkw 0xe0845ee800494800 0x0e0845ee80049480 0xf0cffff80043fc0b 0x9f0cffff80043fc0

def z347 : W := mkw 0x1badf4363b000000 0x01badf4363b00000 0xfb4ff87c3f800000 0x1fb4ff87c3f80000

def z348 : W := mkw 0x267f1fd7efef02d0 0xc267f1fd7efef02d 0xbfff1fffffff03fe 0x7bfff1fffffff03f

def z349 : W := mkw 0xdfbff77fbf10d800 0x0dfbff77fbf10d80 0xff7fffffff80fc01 0x9ff7fffffff80fc0

def z350 : W := mkw 0x457b8bdfe5fef3c3 0x7457b8bdfe5fef3c 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z351 : W := mkw 0x4413025d4114e303 0x14413025d4114e30 0x1c73007fc07ce38d 0x51c73007fc07ce38

def z352 : W := mkw 0x440003c084080002 0x4440003c08408000 0x0000078000000000 0x0000007800000000

def z353 : W := mkw 0xfdfffefd117bd800 0x0fdfffefd117bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z354 : W := mkw 0xe4ffdefd017bf903 0x1e4ffdefd017bf90 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z355 : W := mkw 0x017ba0051032b520 0x3017ba0051032b52 0xc0ffe000007ffc0f 0x9c0ffe000007ffc0

def z356 : W := mkw 0x226d3d86feef27f0 0xc226d3d86feef27f 0xefffff87ffffffff 0xfefffff87fffffff

def z357 : W := mkw 0x1d93e2751110b520 0x31d93e2751110b52 0x5003e0780000fc01 0x85003e0780000fc0

def z358 : W := mkw 0x0001281c11c065a1 0x00001281c11c065a 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z359 : W := mkw 0x080570241a012d34 0x0080570241a012d3 0xcacfe0043843fffb 0xfcacfe0043843fff

def z360 : W := mkw 0x022c1d02aec10090 0x0022c1d02aec1009 0xaffc1f87ffc303fa 0x7affc1f87ffc303f

def z361 : W := mkw 0x226c1582ee2f0250 0xc226c1582ee2f025 0x86bc0783f83f0076 0x286bc0783f83f007

def z362 : W := mkw 0xe0fed6e0003b9800 0x0e0fed6e0003b980 0xc0bce780003f1c06 0x8c0bce780003f1c0

def z363 : W := mkw 0x08bff6741b000000 0x008bff6741b00000 0xfb7ffffc3f800000 0x1fb7ffffc3f80000

def z364 : W := mkw 0x1f93e377bf000000 0x01f93e377bf00000 0x5f03e07fff800000 0x05f03e07fff80000

def z365 : W := mkw 0x026c1502ee260240 0x0026c1502ee26024 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z366 : W := mkw 0x053ba357b5000000 0x0053ba357b500000 0xff7fffffff800000 0x1ff7fffffff80000

def z367 : W := mkw 0x0005782c10416d20 0x00005782c10416d2 0xfacff87c3843fffb 0xffacff87c3843fff

def z368 : W := mkw 0xa0ecdc2800635800 0x0a0ecdc280063580 0xf0cff8780043fc0b 0x9f0cff8780043fc0

def z369 : W := mkw 0x017aa00370369660 0x3017aa0037036966 0xc6bce003f83f1c76 0xac6bce003f83f1c7

def z370 : W := mkw 0x0805783c1bc06181 0x00805783c1bc0618 0xfb4ff87c3fc0e389 0x5fb4ff87c3fc0e38

def z371 : W := mkw 0x0001000540042300 0x1000100054004230 0x0c000007c0000380 0x40c000007c000038

def z372 : W := mkw 0x0100200230000460 0x2010020023000046 0x0200000038000070 0x2020000003800007

def z373 : W := mkw 0x284578bc5bef6ff5 0xc284578bc5bef6ff 0xfbcff87c3fffffff 0xffbcff87c3ffffff

def z374 : W := mkw 0x0401011585000000 0x0040101158500000 0x0d000007c7800000 0x00d000007c780000

def z375 : W := mkw 0x0068000220220040 0x0006800022022004 0x828c000038030072 0x2828c00003803007

def z376 : W := mkw 0x0805783c1bc16db5 0x00805783c1bc16db 0x3b00187c3f8003f0 0x63b00187c3f8003f

def z377 : W := mkw 0x44530bddc5fef7e3 0x744530bddc5fef7e 0x3df31fffc7ffffff 0xf3df31fffc7fffff

def z378 : W := mkw 0x080120141b000000 0x0080120141b00000 0x0b0000043f800000 0x00b0000043f80000

def z379 : W := mkw 0x02000102e4040240 0xc02000102e404024 0x04000003c0000000 0x004000003c000000

def z380 : W := mkw 0xc0bed6680010d800 0x0c0bed6680010d80 0xf07ffff80000fc01 0x9f07ffff80000fc0

def z381 : W := mkw 0x447b8bddc5fef383 0x5447b8bddc5fef38 0xfdffffffc7ffff8f 0xdfdffffffc7ffff8

def z382 : W := mkw 0x005300054036b760 0x3005300054036b76 0x0cf30007c07fffff 0xf0cf30007c07ffff

def z383 : W := mkw 0x206c1d80c4ef0280 0x4206c1d80c4ef028 0xadfc1f87c7ff038e 0x5adfc1f87c7ff038

def z384 : W := mkw 0x0112800100109000 0x3011280010010900 0x0000000000000000 0x0000000000000000

def z385 : W := mkw 0x2000088000c90090 0xc2000088000c9009 0x0000000000000000 0x0000000000000000

def z386 : W := mkw 0x463f1fdfefdce383 0x5463f1fdfefdce38 0xbf7f1ffffffce38d 0x5bf7f1ffffffce38

def z387 : W := mkw 0x1d97fa7d1bc16db5 0x01d97fa7d1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z388 : W := mkw 0x8080c02000001800 0x08080c0200000180 0x4000e00000001c00 0x84000e00000001c0

def z389 : W := mkw 0x207e9c80007b9000 0x0207e9c80007b900 0xe0ffff80007ffc0f 0x9e0ffff80007ffc0

def z390 : W := mkw 0x0801603c11006d25 0x00801603c11006d2 0xdacfe07c3843fffb 0xfdacfe07c3843fff

def z391 : W := mkw 0x1dfbe2777136b760 0x31dfbe2777136b76 0xdeffe07ff87fffff 0xfdeffe07ff87ffff

def z392 : W := mkw 0x5d93e27d1110e103 0x15d93e27d1110e10 0x5003e0780000e001 0x05003e0780000e00

def z393 : W := mkw 0x3fbffff7bfc90090 0xc3fbffff7bfc9009 0xff7fffffff800000 0x1ff7fffffff80000

def z394 : W := mkw 0x22680582eeae02d0 0xc22680582eeae02d 0x0f300787ffbc03f4 0x60f300787ffbc03f

def z395 : W := mkw 0x00680982e4ee02c0 0x400680982e4ee02c 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z396 : W := mkw 0x226c1582ee2e0240 0xc226c1582ee2e024 0xaf7c1f87ffbc0004 0x1af7c1f87ffbc000

def z397 : W := mkw 0x2040088840ef6ff5 0xc2040088840ef6ff 0x00800000007fffff 0xe00800000007ffff

def z398 : W := mkw 0x226d1d9eefef63d1 0xc226d1d9eefef63d 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z399 : W := mkw 0x4c045bf88fc94897 0x44c045bf88fc9489 0x31001ff807800000 0x031001ff80780000

def z400 : W := mkw 0xc493c27d0110f903 0x1c493c27d0110f90 0x5003e0780000fc01 0x85003e0780000fc0

def z401 : W := mkw 0xc080426800004800 0x0c08042680000480 0x1000007800000000 0x0100000780000000

def z402 : W := mkw 0x407a8ac8007ad000 0x0407a8ac8007ad00 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z403 : W := mkw 0x02680102eea602d0 0xc02680102eea602d 0x8ffc0007ffff03fe 0x78ffc0007ffff03f

def z404 : W := mkw 0x44120bc1c4dc8282 0x544120bc1c4dc828 0x2d701f87c7fc038c 0x52d701f87c7fc038

def z405 : W := mkw 0x1fbffff7ffcc0280 0x41fbffff7ffcc028 0xff7ffffffffc038c 0x5ff7ffffffffc038

def z406 : W := mkw 0x2a6d7db6ffef02d0 0xc2a6d7db6ffef02d 0xffffffffffff03fe 0x7ffffffffffff03f

def z407 : W := mkw 0x2a6c74223a230c74 0x82a6c74223a230c7 0xc28ce00038031c72 0xac28ce00038031c7

def z408 : W := mkw 0x007a80004036b760 0x3007a80004036b76 0xc0ffe000007fffff 0xfc0ffe000007ffff

def z409 : W := mkw 0x4000088840ddefb7 0x54000088840ddefb 0x00800000007fffff 0xe00800000007ffff

def z410 : W := mkw 0x3becf4223a230050 0x83becf4223a23005 0xc28ce00038030072 0x2c28ce0003803007

def z411 : W := mkw 0x1fbba757bf000000 0x01fbba757bf00000 0x0f300787ff800000 0x00f300787ff80000

def z412 : W := mkw 0x080570341b812db5 0x0080570341b812db 0xcb8ce0043f831ff2 0xecb8ce0043f831ff

def z413 : W := mkw 0xbffff777bf231800 0x0bffff777bf23180 0xffffffffff831c02 0x9ffffffffff831c0

def z414 : W := mkw 0x04130b5d85c06181 0x004130b5d85c0618 0x3d731fffc7c0e389 0x53d731fffc7c0e38

def z415 : W := mkw 0x7fffffffffffe3d3 0xd7fffffffffffe3d 0xffffffffffffe3ff 0x7ffffffffffffe3f

def z416 : W := mkw 0xa0fed42000339800 0x0a0fed4200033980 0xc0ffe000007ffc0f 0x9c0ffe000007ffc0

def z417 : W := mkw 0x017a80036036b760 0x3017a80036036b76 0x04b00003c07fffff 0xe04b00003c07ffff

def z418 : W := mkw 0x00000000008025b5 0x000000000008025b 0x00000000000003f0 0x600000000000003f

def z419 : W := mkw 0x44175bfdc5ddeb83 0x544175bfdc5ddeb8 0xfdffffffc7ffff8f 0xdfdffffffc7ffff8

def z420 : W := mkw 0x40000988c4dce383 0x540000988c4dce38 0x2d701f87c7fce38d 0x52d701f87c7fce38

def z421 : W := mkw 0xc00000080010d800 0x0c00000080010d80 0x000000000000fc01 0x8000000000000fc0

def z422 : W := mkw 0x1f7ba117ff36b760 0x31f7ba117ff36b76 0xcfffe007ffffffff 0xfcfffe007fffffff

def z423 : W := mkw 0x0040080840f7fff5 0x30040080840f7fff 0x00800000007fffff 0xe00800000007ffff

def z424 : W := mkw 0x080458380bc16db5 0x0080458380bc16db 0x3180187807c3fffb 0xe3180187807c3fff

def z425 : W := mkw 0xe2fedfeae47fda40 0xce2fedfeae47fda4 0xf4fffffbc07ffc0f 0x9f4fffffbc07ffc0

def z426 : W := mkw 0x0000200010000420 0x0000020001000042 0xc28ce00038031c72 0xac28ce00038031c7

def z427 : W := mkw 0x226c1c022ae300d0 0x8226c1c022ae300d 0xabcc18043fc303fa 0x7abcc18043fc303f

def z428 : W := mkw 0x1980e02010000000 0x01980e0201000000 0x4000e00000000000 0x04000e0000000000

def z429 : W := mkw 0x0000088040cc0280 0x40000088040cc028 0x00000000007c038c 0x400000000007c038

def z430 : W := mkw 0x0001001c01006101 0x00001001c0100610 0x100300780000e001 0x0100300780000e00

def z431 : W := mkw 0x1b0020023a000000 0x01b0020023a00000 0x0200000038000000 0x0020000003800000

def z432 : W := mkw 0x457a83c3e43e9242 0x7457a83c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z433 : W := mkw 0xffbfffffbf494800 0x0ffbfffffbf49480 0xff7fffffff800000 0x1ff7fffffff80000

def z434 : W := mkw 0x206c140000230000 0x0206c14000023000 0x808c000000030002 0x0808c00000003000

def z435 : W := mkw 0xeafffffefffffff5 0xceafffffefffffff 0xffffffffffffffff 0xffffffffffffffff

def z436 : W := mkw 0x266d1d97efef23d3 0xd266d1d97efef23d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z437 : W := mkw 0x03012107fe8427f0 0xf03012107fe8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z438 : W := mkw 0x080120141b8025b5 0x0080120141b8025b 0xcbcfe0043fc3fffb 0xfcbcfe0043fc3fff

def z439 : W := mkw 0x5d93ebfdd5dce383 0x55d93ebfdd5dce38 0x7d73ffffc7fce38d 0x57d73ffffc7fce38

def z440 : W := mkw 0x0092c26000000000 0x00092c2600000000 0x5003e07800000000 0x05003e0780000000

def z441 : W := mkw 0x607e1ec8007bc000 0x0607e1ec8007bc00 0xb0ff1ff8007fe00f 0x1b0ff1ff8007fe00

def z442 : W := mkw 0x5fbfffffbfc84083 0x45fbfffffbfc8408 0xff7fffffff800000 0x1ff7fffffff80000

def z443 : W := mkw 0x1592824100000000 0x0159282410000000 0x0000000000000000 0x0000000000000000

def z444 : W := mkw 0x1fbff777bf002520 0x01fbff777bf00252 0xffffffffffc3fffb 0xfffffffffffc3fff

def z445 : W := mkw 0x000000004014a300 0x1000000004014a30 0x00000000007ce38d 0x400000000007ce38

def z446 : W := mkw 0x04130355c514a300 0x104130355c514a30 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z447 : W := mkw 0x227e9d82eeff92d0 0xc227e9d82eeff92d 0xefffff87ffffffff 0xfefffff87fffffff

def z448 : W := mkw 0x1f05793fbfc16db5 0x01f05793fbfc16db 0xffcff87fffc3fffb 0xfffcff87fffc3fff

def z449 : W := mkw 0xc493cbfdc5dcfb83 0x5c493cbfdc5dcfb8 0x7d73ffffc7fcff8d 0xd7d73ffffc7fcff8

def z450 : W := mkw 0x0012000000108000 0x0001200000010800 0x00730000007ce00d 0x100730000007ce00

def z451 : W := mkw 0x00bede6800414800 0x000bede680041480 0xf0fffff80043fc0b 0x9f0fffff80043fc0

def z452 : W := mkw 0x007ba0041032b520 0x0007ba0041032b52 0xcaffe004387fffff 0xfcaffe004387ffff

def z453 : W := mkw 0x017a800360369240 0x3017a80036036924 0xc4ffe003c07ffc0f 0x9c4ffe003c07ffc0

def z454 : W := mkw 0x022c14022a000000 0x0022c14022a00000 0x820c000038000000 0x0820c00003800000

def z455 : W := mkw 0x22400982eeef02d0 0xc22400982eeef02d 0x0f800007ffff03fe 0x60f800007ffff03f

def z456 : W := mkw 0x0805783c1b414800 0x00805783c1b41480 0xfbcff87c3fc3fc0b 0x9fbcff87c3fc3fc0

def z457 : W := mkw 0xe0fedfe8c4ffda80 0x4e0fedfe8c4ffda8 0xfdffffffc7ffff8f 0xdfdffffffc7ffff8

def z458 : W := mkw 0x1becf4223a221460 0x21becf4223a22146 0xc28ce00038031c72 0xac28ce00038031c7

def z459 : W := mkw 0xe04458a8007bd800 0x0e04458a8007bd80 0xf0cff878007ffc0f 0x9f0cff878007ffc0

def z460 : W := mkw 0x0169a00630223560 0x20169a0063022356 0xcacfe0043843fffb 0xfcacfe0043843fff

def z461 : W := mkw 0x080478281a414c34 0x0080478281a414c3 0xf2cff8783843fc7b 0xbf2cff8783843fc7

def z462 : W := mkw 0xe08006c000080000 0x0e08006c00008000 0x0000078000000000 0x0000007800000000

def z463 : W := mkw 0x0001081c01c16db5 0x00001081c01c16db 0x39c3187c07c3fffb 0xf39c3187c07c3fff

def z464 : W := mkw 0x1fbff777ff14a300 0x11fbff777ff14a30 0xff7ffffffffce38d 0x5ff7ffffffffce38

def z465 : W := mkw 0x013ba00730002520 0x0013ba0073000252 0xceffe007f843fffb 0xfceffe007f843fff

def z466 : W := mkw 0x1fbff77fbf006d25 0x01fbff77fbf006d2 0xff7fffffff80fc01 0x9ff7fffffff80fc0

def z467 : W := mkw 0x64530bddc5ffe3d3 0xd64530bddc5ffe3d 0x3df31fffc7ffe3ff 0x73df31fffc7ffe3f

def z468 : W := mkw 0x4000088800c84083 0x44000088800c8408 0x0000000000000000 0x0000000000000000

def z469 : W := mkw 0xc897fa7c1bd1fdb5 0x0c897fa7c1bd1fdb 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z470 : W := mkw 0xe0fa8ec8007ad000 0x0e0fa8ec8007ad00 0x30731ff8007ce00d 0x130731ff8007ce00

def z471 : W := mkw 0x0000088000480000 0x0000008800048000 0x20701f80007c000c 0x120701f80007c000

def z472 : W := mkw 0x006c18026ae702d0 0x0006c18026ae702d 0xaffc1807ffff03fe 0x7affc1807ffff03f

def z473 : W := mkw 0x0001280c10c16db5 0x00001280c10c16db 0xcacfe0043843fffb 0xfcacfe0043843fff

def z474 : W := mkw 0x40000ac800484000 0x040000ac80048400 0x30001ff800000000 0x030001ff80000000

def z475 : W := mkw 0x0c012115df8427b7 0x50c012115df8427b 0x0f000007ff8003f0 0x60f000007ff8003f

def z476 : W := mkw 0x0001099cc5cc6381 0x40001099cc5cc638 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z477 : W := mkw 0x04130355c5842383 0x504130355c584238 0x3d731fffc7800380 0x53d731fffc780038

def z478 : W := mkw 0x000000000a800090 0x0000000000a80009 0x0b0000043f8003f0 0x60b0000043f8003f

def z479 : W := mkw 0x0000000040040200 0x0000000004004020 0x0c700007c07c038c 0x50c700007c07c038

def z480 : W := mkw 0xe8fffefc117bfd25 0x0e8fffefc117bfd2 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z481 : W := mkw 0x0000000000002520 0x0000000000000252 0x008000000043fffb 0xe008000000043fff

def z482 : W := mkw 0x22041d82eecd02d0 0xc22041d82eecd02d 0x2f001f87ff8003f0 0x62f001f87ff8003f

def z483 : W := mkw 0xe040088840fffb83 0x5e040088840fffb8 0x00800000007fff8f 0xc00800000007fff8

def z484 : W := mkw 0x40bedee80058c000 0x040bedee80058c00 0xf07ffff8007ce00d 0x1f07ffff8007ce00

def z485 : W := mkw 0xe4fa87c1c43e9202 0x5e4fa87c1c43e920 0x04300783c03c0004 0x004300783c03c000

def z486 : W := mkw 0xa8edfc3c1be37db5 0x0a8edfc3c1be37db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z487 : W := mkw 0x222c1d82aec90090 0xc222c1d82aec9009 0xaf7c1f87ff800000 0x1af7c1f87ff80000

def z488 : W := mkw 0x0013081d41d4e381 0x10013081d41d4e38 0x3d73187fc7fce38d 0x53d73187fc7fce38

def z489 : W := mkw 0x44130a5d01d0e183 0x144130a5d01d0e18 0x3943187c07c0e389 0x53943187c07c0e38

def z490 : W := mkw 0xc0fac2680032d800 0x0c0fac2680032d80 0xd0ffe078007ffc0f 0x9d0ffe078007ffc0

def z491 : W := mkw 0x080458380bc14895 0x0080458380bc1489 0xf1cff87807c3fc0b 0x9f1cff87807c3fc0

def z492 : W := mkw 0x1dbbe27731000000 0x01dbbe2773100000 0xde7fe07ff8000000 0x1de7fe07ff800000

def z493 : W := mkw 0x3f6d3d97ffef02d0 0xc3f6d3d97ffef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z494 : W := mkw 0x020000022a000050 0x8020000022a00005 0x0200000038000070 0x2020000003800007

def z495 : W := mkw 0x3eec5ff2efef02d0 0xc3eec5ff2efef02d 0xbffc1fffffff03fe 0x7bffc1fffffff03f

def z496 : W := mkw 0x017ba00730329000 0x0017ba0073032900 0xceffe007f87ffc0f 0x9ceffe007f87ffc0

def z497 : W := mkw 0xbbecf4223a231800 0x0bbecf4223a23180 0xc28ce00038031c02 0x8c28ce00038031c0

def z498 : W := mkw 0x080478201ac10cb4 0x0080478201ac10cb 0xebccf8043fc31ffa 0xfebccf8043fc31ff

def z499 : W := mkw 0x1f132357bf000000 0x01f132357bf00000 0x3f731fffff800000 0x13f731fffff80000

def z500 : W := mkw 0x0000000000010c34 0x00000000000010c3 0x0080000000031c72 0xa0080000000031c7

def z501 : W := mkw 0x000410000a010010 0x0000410000a01001 0x828c000038030072 0x2828c00003803007

def z502 : W := mkw 0x000418080ac16db5 0x0000418080ac16db 0xabcc18043fc3fffb 0xfabcc18043fc3fff

def z503 : W := mkw 0x1bbff4273a000000 0x01bbff4273a00000 0xce7fe007f8000000 0x1ce7fe007f800000

def z504 : W := mkw 0xe4845ff885c94883 0x4e4845ff885c9488 0x31001ff807800000 0x031001ff80780000

def z505 : W := mkw 0x677fbfdffffff7f3 0xf677fbfdffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0xe0965ee80059c800 0x0e0965ee80059c80 0x30731ff8007ce00d 0x130731ff8007ce00

def z507 : W := mkw 0xe0fed6e0003a9000 0x0e0fed6e0003a900 0xf07ffff8003c0004 0x1f07ffff8003c000

def z508 : W := mkw 0x0000000000000000 0x0000000000000000 0xc0cfe0000043fc0b 0x9c0cfe0000043fc0

def z509 : W := mkw 0x0040000000329000 0x0004000000032900 0x00800000007ffc0f 0x800800000007ffc0

def z510 : W := mkw 0x01bff66730000000 0x001bff6673000000 0xfe7ffffff8000000 0x1fe7ffffff800000

def z511 : W := mkw 0x286d7cbc1beb6db5 0x0286d7cbc1beb6db 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z512 : W := mkw 0x080450200a010814 0x0080450200a01081 0x0000000000000000 0x0000000000000000

def z513 : W := mkw 0x4c13627d1110ed27 0x14c13627d1110ed2 0x5003e0780000fc01 0x85003e0780000fc0

def z514 : W := mkw 0x1f012117ff8402d0 0xc1f012117ff8402d 0x0f000007ff8003f0 0x60f000007ff8003f

def z515 : W := mkw 0xdd93e27d1110d800 0x0dd93e27d1110d80 0x5003e0780000fc01 0x85003e0780000fc0

def z516 : W := mkw 0x2a6d7c3e3be36df5 0x82a6d7c3e3be36df 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z517 : W := mkw 0x096cf0223a231c74 0x2096cf0223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z518 : W := mkw 0x097be03f7136ff65 0x3097be03f7136ff6 0xdeffe07ff87fffff 0xfdeffe07ff87ffff

def z519 : W := mkw 0x0805703c1b006d25 0x00805703c1b006d2 0xfb4ff87c3f80fc01 0x9fb4ff87c3f80fc0

def z520 : W := mkw 0x20400980c4ef02d0 0xc20400980c4ef02d 0x2df01f87c7ff03fe 0x72df01f87c7ff03f

def z521 : W := mkw 0x4400025801004003 0x0440002580100400 0x1000007800000000 0x0100000780000000

def z522 : W := mkw 0x2a6d3d96ffef27f5 0xc2a6d3d96ffef27f 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z523 : W := mkw 0x002c140000000000 0x0002c14000000000 0xa07c1f8000000000 0x1a07c1f800000000

def z524 : W := mkw 0x667a07c3e43e8242 0xd667a07c3e43e824 0x04300783c03c0004 0x004300783c03c000

def z525 : W := mkw 0xe3ffffeffefffff0 0xfe3ffffeffefffff 0xffffffffffffffff 0xffffffffffffffff

def z526 : W := mkw 0xe2fe9fc2eeff92d0 0xce2fe9fc2eeff92d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z527 : W := mkw 0x037ba107feb6b7f0 0xf037ba107feb6b7f 0xcfffe007ffffffff 0xfcfffe007fffffff

def z528 : W := mkw 0x46130bdfefdce3d3 0xd46130bdfefdce3d 0x3f731ffffffce3fd 0x73f731ffffffce3f

def z529 : W := mkw 0xe1fefeea307bdc60 0x2e1fefeea307bdc6 0xf2fffff8387ffc7f 0xbf2fffff8387ffc7

def z530 : W := mkw 0x02041902eec502d0 0xc02041902eec502d 0xafcc1807ffc303fa 0x7afcc1807ffc303f

def z531 : W := mkw 0x013ba0073010b520 0x3013ba0073010b52 0xce7fe007f800fc01 0x9ce7fe007f800fc0

def z532 : W := mkw 0x227f1d87eeffa3d0 0xd227f1d87eeffa3d 0xafff1f87ffffe3ff 0x7afff1f87ffffe3f

def z533 : W := mkw 0x0805583c0bc16995 0x00805583c0bc1699 0x3943187c07c0e389 0x53943187c07c0e38

def z534 : W := mkw 0x017ba80f70f7fff5 0x3017ba80f70f7fff 0xceffe007f87fffff 0xfceffe007f87ffff

def z535 : W := mkw 0x0801281c1bc16db5 0x00801281c1bc16db 0x0b8000043fc3fffb 0xe0b8000043fc3fff

def z536 : W := mkw 0x1bacf4223a010c34 0x01bacf4223a010c3 0xc28ce00038031c72 0xac28ce00038031c7

def z537 : W := mkw 0x0801683c11c06da5 0x00801683c11c06da 0x7943f87c07c0ff89 0xd7943f87c07c0ff8

def z538 : W := mkw 0x1fbbe777b5000000 0x01fbbe777b500000 0x5433e7fbc0000000 0x05433e7fbc000000

def z539 : W := mkw 0x0800403801004805 0x0080040380100480 0x1000007800000000 0x0100000780000000

def z540 : W := mkw 0xe0fa86c0003a9000 0x0e0fa86c0003a900 0xc0ffe780007ffc0f 0x9c0ffe780007ffc0

def z541 : W := mkw 0x1d93e27d11006d25 0x01d93e27d11006d2 0x5003e0780000fc01 0x85003e0780000fc0

def z542 : W := mkw 0x013ba0077014a300 0x1013ba0077014a30 0xce7fe007f87ce38d 0x5ce7fe007f87ce38

def z543 : W := mkw 0x1bacf522be000000 0x01bacf522be00000 0xef7cff87ff800000 0x1ef7cff87ff80000

def z544 : W := mkw 0x000000000010b520 0x3000000000010b52 0x000000000000fc01 0x8000000000000fc0

def z545 : W := mkw 0x206c1c82606f0240 0x0206c1c82606f024 0xaefc1f87f87f03fe 0x7aefc1f87f87f03f

def z546 : W := mkw 0x0000080800414800 0x0000008080041480 0x008000000043fc0b 0x8008000000043fc0

def z547 : W := mkw 0x57bb8fdfe5dce383 0x557bb8fdfe5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z548 : W := mkw 0x0113a0051010b520 0x30113a0051010b52 0xcacfe0043843fffb 0xfcacfe0043843fff

def z549 : W := mkw 0x236cbd82feef16f0 0xe236cbd82feef16f 0xeffcff87ffff1ffe 0xfeffcff87ffff1ff

def z550 : W := mkw 0x40120ac840dce383 0x540120ac840dce38 0x30731ff8007ce38d 0x530731ff8007ce38

def z551 : W := mkw 0xa1fff4277037bf60 0x3a1fff4277037bf6 0xceffe007f87fffff 0xfceffe007f87ffff

def z552 : W := mkw 0x22441d80ceef02d0 0xc22441d80ceef02d 0x21801f8007ff03fe 0x621801f8007ff03f

def z553 : W := mkw 0x093ff83f3bc16db5 0x0093ff83f3bc16db 0xfffff87fffc3fffb 0xffffff87fffc3fff

def z554 : W := mkw 0x017b80076036b340 0x3017b80076036b34 0x0c730007c07ce38d 0x50c730007c07ce38

def z555 : W := mkw 0x080020001a000434 0x0080020001a00043 0x0200000038000070 0x2020000003800007

def z556 : W := mkw 0xe0400080003a9000 0x0e0400080003a900 0x00000000003c0004 0x000000000003c000

def z557 : W := mkw 0x22680d82e4ee02c0 0xc22680d82e4ee02c 0x2d701f87c7fc038c 0x52d701f87c7fc038

def z558 : W := mkw 0x217ba88770ffb7f0 0xf217ba88770ffb7f 0xceffe007f87fffff 0xfceffe007f87ffff

def z559 : W := mkw 0x17be9743ae000000 0x017be9743ae00000 0xaf7c1f87ff800000 0x1af7c1f87ff80000

def z560 : W := mkw 0x0401001501002103 0x1040100150100210 0x0000000000000000 0x0000000000000000

def z561 : W := mkw 0xe0fffeec107bfd20 0x0e0fffeec107bfd2 0xfafffffc387fffff 0xffafffffc387ffff

def z562 : W := mkw 0xe0c45ee8007bd800 0x0e0c45ee8007bd80 0x30801ff8007ffc0f 0x830801ff8007ffc0

def z563 : W := mkw 0x1e857f7c9fc16db5 0x01e857f7c9fc16db 0xfbcffffc3fc3fffb 0xffbcffffc3fc3fff

def z564 : W := mkw 0xe0fed6680033d800 0x0e0fed6680033d80 0xd08fe0780003fc03 0x8d08fe0780003fc0

def z565 : W := mkw 0x441303d5c59ca383 0x5441303d5c59ca38 0x0d300787c7bc0384 0x40d300787c7bc038

def z566 : W := mkw 0x0000080800404000 0x0000008080040400 0x304318780040e009 0x1304318780040e00

def z567 : W := mkw 0x237a8583e43e9240 0xf237a8583e43e924 0x04300783c03c0004 0x004300783c03c000

def z568 : W := mkw 0xe1fffeed107bfd20 0x3e1fffeed107bfd2 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z569 : W := mkw 0x1fbfff7fbf414800 0x01fbfff7fbf41480 0xffffffffffc3fc0b 0x9ffffffffffc3fc0

def z570 : W := mkw 0x2040000000230050 0x8204000000023005 0x0080000000030072 0x2008000000003007

def z571 : W := mkw 0x4c175bfdcfddeb97 0x54c175bfdcfddeb9 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z572 : W := mkw 0x0801281c1bc065b5 0x00801281c1bc065b 0x3b43187c3fc0e3f9 0x73b43187c3fc0e3f

def z573 : W := mkw 0x0012800000109000 0x0001280000010900 0x4003e0000000fc01 0x84003e0000000fc0

def z574 : W := mkw 0xe0d2cae8007bd800 0x0e0d2cae8007bd80 0x5083e078007ffc0f 0x85083e078007ffc0

def z575 : W := mkw 0x1d01201511000000 0x01d0120151100000 0x0000000000000000 0x0000000000000000

def z576 : W := mkw 0x1bfff4277a36b760 0x31bfff4277a36b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z577 : W := mkw 0x0169200770262760 0x3016920077026276 0x8efc0007f87f03fe 0x78efc0007f87f03f

def z578 : W := mkw 0x1ffff777ff260240 0x01ffff777ff26024 0xffffffffffff03fe 0x7ffffffffffff03f

def z579 : W := mkw 0x0000080000c00080 0x00000080000c0008 0x2940180407c00388 0x52940180407c0038

def z580 : W := mkw 0x080000100b800095 0x0080000100b80009 0x0100000007800000 0x0010000000780000

def z581 : W := mkw 0xe040088800fbfdb5 0x0e040088800fbfdb 0x00800000007fffff 0xe00800000007ffff

def z582 : W := mkw 0x0913e03d1110fd25 0x30913e03d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z583 : W := mkw 0xe2ec5feaeeef4ad0 0xce2ec5feaeeef4ad 0xbffc1fffffff03fe 0x7bffc1fffffff03f

def z584 : W := mkw 0x017ba00730221460 0x2017ba0073022146 0xceffe007f8031c72 0xbceffe007f8031c7

def z585 : W := mkw 0xfe845ff88f494800 0x0fe845ff88f49480 0x31001ff807800000 0x031001ff80780000

def z586 : W := mkw 0xfbfefeea3a7bd800 0x0fbfefeea3a7bd80 0xf2fffff8387ffc0f 0x9f2fffff8387ffc0

def z587 : W := mkw 0x2268040220220040 0x8226804022022004 0x0000000000000000 0x0000000000000000

def z588 : W := mkw 0x0005583c01c16981 0x00005583c01c1698 0xf9cff87c07c3ff8b 0xdf9cff87c07c3ff8

def z589 : W := mkw 0x097ba0177bb6b7f5 0x3097ba0177bb6b7f 0xcfffe007ffffffff 0xfcfffe007fffffff

def z590 : W := mkw 0xe17ba88f707fff60 0x3e17ba88f707fff6 0xceffe007f87fffff 0xfceffe007f87ffff

def z591 : W := mkw 0x0068000260260240 0x0006800026026024 0x04300003c03c0004 0x004300003c03c000

def z592 : W := mkw 0x017ba00770260240 0x0017ba0077026024 0xceffe007f87f03fe 0x7ceffe007f87f03f

def z593 : W := mkw 0x007b80054036b300 0x1007b80054036b30 0xccffe007c07fff8f 0xdccffe007c07fff8

def z594 : W := mkw 0x0805783c1bc14895 0x00805783c1bc1489 0xfb4ff87c3f800000 0x1fb4ff87c3f80000

def z595 : W := mkw 0x0040000000221460 0x2004000000022146 0x0080000000031c72 0xa0080000000031c7

def z596 : W := mkw 0x020415008e000000 0x0020415008e00000 0x21001f8007800000 0x021001f800780000

def z597 : W := mkw 0x0917f83d1bd1fdb5 0x30917f83d1bd1fdb 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z598 : W := mkw 0x2a057dbc9fc96db5 0xc2a057dbc9fc96db 0xfbcffffc3fc3fffb 0xffbcffffc3fc3fff

def z599 : W := mkw 0xe2fedfe88efbd890 0xce2fedfe88efbd89 0xf1fffff807fffc0f 0x9f1fffff807fffc0

def z600 : W := mkw 0xe5fffffff5ffffe3 0x7e5fffffff5ffffe 0xffffffffffffffff 0xffffffffffffffff

def z601 : W := mkw 0x097ff0277a37bf74 0x3097ff0277a37bf7 0xceffe007f87fffff 0xfceffe007f87ffff

def z602 : W := mkw 0x0004180000410000 0x0000418000041000 0xa0cc18000043000a 0x1a0cc18000043000

def z603 : W := mkw 0x1680074084000000 0x0168007408400000 0x0000078000000000 0x0000007800000000

def z604 : W := mkw 0x204418804aef02d0 0xc204418804aef02d 0xabcc18043fff03fe 0x7abcc18043fff03f

def z605 : W := mkw 0x226c1502ae230050 0x8226c1502ae23005 0xaffc1f87ff830072 0x3affc1f87ff83007

def z606 : W := mkw 0x401202480010c000 0x0401202480010c00 0x100300780000e001 0x0100300780000e00

def z607 : W := mkw 0xc1fbe26f7036ff60 0x3c1fbe26f7036ff6 0xdeffe07ff87fffff 0xfdeffe07ff87ffff

def z608 : W := mkw 0x007ed8280073d800 0x0007ed8280073d80 0xf0fff878007ffc0f 0x9f0fff878007ffc0

def z609 : W := mkw 0x0000000260040240 0x0000000026004024 0x0e000007f80003f0 0x60e000007f80003f

def z610 : W := mkw 0x06010117ef8423d3 0xd06010117ef8423d 0x0f000007ff8003f0 0x60f000007ff8003f

def z611 : W := mkw 0x0a05793effc56ff5 0xc0a05793effc56ff 0xffcff87fffc3fffb 0xfffcff87fffc3fff

def z612 : W := mkw 0xe84578bc1bfbfdb5 0x0e84578bc1bfbfdb 0xfbcff87c3fffffff 0xffbcff87c3ffffff

def z613 : W := mkw 0x0040000040260240 0x0004000004026024 0x00800000007f03fe 0x600800000007f03f

def z614 : W := mkw 0x087ff83c1bf3fdb5 0x0087ff83c1bf3fdb 0xfbfff87c3fffffff 0xffbfff87c3ffffff

def z615 : W := mkw 0x5fbfffffbf58c000 0x05fbfffffbf58c00 0xff7ffffffffce00d 0x1ff7ffffffffce00

def z616 : W := mkw 0x236d3d87feef27f0 0xf236d3d87feef27f 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z617 : W := mkw 0x441303ddc51ce303 0x5441303ddc51ce30 0x143307fbc03ce005 0x0143307fbc03ce00

def z618 : W := mkw 0x237fb4077a37b770 0xb237fb4077a37b77 0xceffe007f87fffff 0xfceffe007f87ffff

def z619 : W := mkw 0xe096dee80059d800 0x0e096dee80059d80 0x7003fff80000fc01 0x87003fff80000fc0

def z620 : W := mkw 0x1fffff7ffff7fff5 0x31fffff7ffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z621 : W := mkw 0x2b7ffdbffffffff5 0xf2b7ffdbffffffff 0xffffffffffffffff 0xffffffffffffffff

def z622 : W := mkw 0x00000000408402d0 0xc00000000408402d 0x00000000000003f0 0x600000000000003f

def z623 : W := mkw 0x033fb507be000000 0x0033fb507be00000 0xef7fff87ff800000 0x1ef7fff87ff80000

def z624 : W := mkw 0x1f057137bf000000 0x01f057137bf00000 0xff4ff87fff800000 0x1ff4ff87fff80000

def z625 : W := mkw 0x057ba117f5b6b7e3 0x7057ba117f5b6b7e 0xcfffe007ffffffff 0xfcfffe007fffffff

def z626 : W := mkw 0x096df83e3be37df5 0x2096df83e3be37df 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z627 : W := mkw 0xe4975ffdc5ddeb83 0x5e4975ffdc5ddeb8 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z628 : W := mkw 0x0000000800006d25 0x00000000800006d2 0x000000000000fc01 0x8000000000000fc0

def z629 : W := mkw 0x017ba0077036b760 0x3017ba0077036b76 0x0e300007f83c03f4 0x60e300007f83c03f

def z630 : W := mkw 0x013ba00770042760 0x3013ba0077004276 0xce7fe007f80003f0 0x7ce7fe007f80003f

def z631 : W := mkw 0xa1ecf42230231c60 0x2a1ecf42230231c6 0xc28ce00038031c72 0xac28ce00038031c7

def z632 : W := mkw 0xe8fffefc1b7bd800 0x0e8fffefc1b7bd80 0xfbfffffc3ffffc0f 0x9fbfffffc3ffffc0

def z633 : W := mkw 0x4412024100108002 0x1441202410010800 0x0000000000000000 0x0000000000000000

def z634 : W := mkw 0x4401099dc5dce383 0x54401099dc5dce38 0x0d000007c7fce38d 0x40d000007c7fce38

def z635 : W := mkw 0x48177afc1bd9edb5 0x048177afc1bd9edb 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z636 : W := mkw 0x447b0bdfe5fee3c3 0x5447b0bdfe5fee3c 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z637 : W := mkw 0x1badfc3e3bc16db5 0x01badfc3e3bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z638 : W := mkw 0x0801603c1b806db5 0x00801603c1b806db 0x5b03e07c3f80fff1 0xe5b03e07c3f80fff

def z639 : W := mkw 0x3ffffff7ffffb7f0 0xf3ffffff7ffffb7f 0xffffffffffffffff 0xffffffffffffffff

def z640 : W := mkw 0x0000000040042760 0x3000000004004276 0x00000000000003f0 0x600000000000003f

def z641 : W := mkw 0x00130985c4dca380 0x500130985c4dca38 0x2d731f87c7fce38d 0x52d731f87c7fce38

def z642 : W := mkw 0xe1fa86c3603e9240 0x3e1fa86c3603e924 0x04300783c03c0004 0x004300783c03c000

def z643 : W := mkw 0x37fa87c3e42e0240 0xc37fa87c3e42e024 0x04300783c03c0004 0x004300783c03c000

def z644 : W := mkw 0x20041c8000490000 0x020041c800049000 0x20001f8000000000 0x020001f800000000

def z645 : W := mkw 0x226c14026a270250 0x8226c14026a27025 0x8efc0007f87f03fe 0x78efc0007f87f03f

def z646 : W := mkw 0x44171bddcfdde393 0x544171bddcfdde39 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z647 : W := mkw 0x1fbef763be000000 0x01fbef763be00000 0xc63ce783f8000000 0x0c63ce783f800000

def z648 : W := mkw 0x400000080010e103 0x1400000080010e10 0x000000000000e001 0x0000000000000e00

def z649 : W := mkw 0x0084566000000000 0x0008456600000000 0x30001ff800000000 0x030001ff80000000

def z650 : W := mkw 0xa040000000231800 0x0a04000000023180 0x0080000000031c02 0x80080000000031c0

def z651 : W := mkw 0xe8fefee81a7bdc34 0x0e8fefee81a7bdc3 0xf2fffff8387ffc7f 0xbf2fffff8387ffc7

def z652 : W := mkw 0x1fbfff7fbfc14895 0x01fbfff7fbfc1489 0xff7fffffff800000 0x1ff7fffffff80000

def z653 : W := mkw 0x000418000ac10090 0x0000418000ac1009 0x2100180007800000 0x0210018000780000

def z654 : W := mkw 0x22680582e42e0240 0xc22680582e42e024 0x8efc0787f87f03fe 0x78efc0787f87f03f

def z655 : W := mkw 0x017ba00770369240 0x3017ba0077036924 0xce7fe007f83c0004 0x1ce7fe007f83c000

def z656 : W := mkw 0x02000102ae000000 0x002000102ae00000 0x0f000007ff800000 0x00f000007ff80000

def z657 : W := mkw 0x0c05793ddfc56fb7 0x50c05793ddfc56fb 0xffcff87fffc3fffb 0xfffcff87fffc3fff

def z658 : W := mkw 0xe0fedee8407fff60 0x3e0fedee8407fff6 0xf0fffff8007fffff 0xff0fffff8007ffff

def z659 : W := mkw 0x017ba0073032b560 0x3017ba0073032b56 0xc28fe0003803fc73 0xac28fe0003803fc7

def z660 : W := mkw 0x5e975ffdcfdce383 0x55e975ffdcfdce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z661 : W := mkw 0xe0400888407fff60 0x3e0400888407fff6 0x00800000007fffff 0xe00800000007ffff

def z662 : W := mkw 0xf7fa87c3a43a9000 0x0f7fa87c3a43a900 0x04300783c03c0004 0x004300783c03c000

def z663 : W := mkw 0xc193e26d1010fd20 0x3c193e26d1010fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z664 : W := mkw 0xfffffffffffffb83 0x5fffffffffffffb8 0xffffffffffffff8f 0xdffffffffffffff8

def z665 : W := mkw 0x627e1fcaeeffc2d0 0xc627e1fcaeeffc2d 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z666 : W := mkw 0x441303c5c41ca302 0x5441303c5c41ca30 0x0c730787c07ce38d 0x50c730787c07ce38

def z667 : W := mkw 0x0040000040369240 0x3004000004036924 0x00000000003c0004 0x000000000003c000

def z668 : W := mkw 0x22680d82e4ef02d0 0xc22680d82e4ef02d 0x04b00783c07f03fe 0x604b00783c07f03f

def z669 : W := mkw 0x1f2d3517bf000000 0x01f2d3517bf00000 0xaf7c1f87ff800000 0x1af7c1f87ff80000

def z670 : W := mkw 0x0845783c5bf7fff5 0x30845783c5bf7fff 0xfbcff87c3fffffff 0xffbcff87c3ffffff

def z671 : W := mkw 0x44010bddc5cc6383 0x544010bddc5cc638 0x3d001fffc7800380 0x43d001fffc780038

def z672 : W := mkw 0x20fedee0006b0000 0x020fedee0006b000 0xf0fffff8007f000e 0x1f0fffff8007f000

def z673 : W := mkw 0x080458380bc14895 0x0080458380bc1489 0xbbcc187c3fc303fa 0x7bbcc187c3fc303f

def z674 : W := mkw 0x00acd42000000000 0x000acd4200000000 0xc00ce00000000000 0x0c00ce0000000000

def z675 : W := mkw 0x3ffffff7bf6b0000 0x03ffffff7bf6b000 0xffffffffffff000e 0x1ffffffffffff000

def z676 : W := mkw 0xe4fedff885fbd883 0x4e4fedff885fbd88 0xf1fffff807fffc0f 0x9f1fffff807fffc0

def z677 : W := mkw 0x0012000140148200 0x1001200014014820 0x04300003c03c0004 0x004300003c03c000

def z678 : W := mkw 0x1ebed7708f000000 0x01ebed7708f00000 0xf17ffff807800000 0x1f17ffff80780000

def z679 : W := mkw 0x0001200410002520 0x0000120041000252 0x0a000004380003f0 0x60a000004380003f

def z680 : W := mkw 0x0100000360040240 0x3010000036004024 0x04000003c0000000 0x004000003c000000

def z681 : W := mkw 0xffffffffff7fff60 0x3ffffffffff7fff6 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0x0169a00770263760 0x30169a0077026376 0xce8ce007f8031ff2 0xece8ce007f8031ff

def z683 : W := mkw 0x57ba87c3e41c8202 0x557ba87c3e41c820 0x04300783c03c0004 0x004300783c03c000

def z684 : W := mkw 0x44bfdffdc5dce383 0x544bfdffdc5dce38 0xfd7fffffc7fce38d 0x5fd7fffffc7fce38

def z685 : W := mkw 0x13a8840220000000 0x013a884022000000 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0x6e7f7fffffffeff7 0xd6e7f7fffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x237e9d83eeff92d0 0xf237e9d83eeff92d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z688 : W := mkw 0x226c1c822a6b0050 0x8226c1c822a6b005 0xa2fc1f80387f007e 0x3a2fc1f80387f007

def z689 : W := mkw 0xe0fe9ec0007b9000 0x0e0fe9ec0007b900 0xa0fc1f80007f000e 0x1a0fc1f80007f000

def z690 : W := mkw 0x22fedfe2eeef02d0 0xc22fedfe2eeef02d 0xffffffffffff03fe 0x7ffffffffffff03f

def z691 : W := mkw 0x0a2d7d3ebfc16db5 0x00a2d7d3ebfc16db 0xffffffffffc3fffb 0xfffffffffffc3fff

def z692 : W := mkw 0x226c1d808eeb0090 0xc226c1d808eeb009 0xa1fc1f8007ff000e 0x1a1fc1f8007ff000

def z693 : W := mkw 0x3fffffffffef6ff5 0xc3fffffffffef6ff 0xffffffffffffffff 0xffffffffffffffff

def z694 : W := mkw 0x1fadf537bf000000 0x01fadf537bf00000 0xcf0ce007ff800000 0x0cf0ce007ff80000

def z695 : W := mkw 0x0001200410000000 0x0000120041000000 0xca4fe00438000000 0x1ca4fe0043800000

def z696 : W := mkw 0x4c136bfdd5dcefa7 0x54c136bfdd5dcefa 0x7d73ffffc7fcff8d 0xd7d73ffffc7fcff8

def z697 : W := mkw 0x017ba0077036b760 0x3017ba0077036b76 0x4433e003c03cfc05 0x84433e003c03cfc0

def z698 : W := mkw 0x1fbff777bf8025b5 0x01fbff777bf8025b 0xff7fffffff8003f0 0x7ff7fffffff8003f

def z699 : W := mkw 0xe2fedfeaae7bd800 0x0e2fedfeaae7bd80 0xfffffffffffffc0f 0x9fffffffffffffc0

def z700 : W := mkw 0x0805783c11416d25 0x00805783c11416d2 0xf0cff8780043fc0b 0x9f0cff8780043fc0

def z701 : W := mkw 0xe4fedfe9c47fda02 0x5e4fedfe9c47fda0 0xf4fffffbc07ffc0f 0x9f4fffffbc07ffc0

def z702 : W := mkw 0x0101200730000000 0x0010120073000000 0x0e000007f8000000 0x00e000007f800000

def z703 : W := mkw 0xe0bedee800494800 0x0e0bedee80049480 0xf07ffff800000000 0x1f07ffff80000000

def z704 : W := mkw 0x0004582800c16db5 0x00004582800c16db 0xf0cff8780043fffb 0xff0cff8780043fff

def z705 : W := mkw 0x1d97f2751b000000 0x01d97f2751b00000 0xfb4ff87c3f800000 0x1fb4ff87c3f80000

def z706 : W := mkw 0xe1fba6c7703eb760 0x3e1fba6c7703eb76 0xceffe787f87fffff 0xfceffe787f87ffff

def z707 : W := mkw 0x4413035585108002 0x1441303558510800 0x3d731fffc7800000 0x13d731fffc780000

def z708 : W := mkw 0x480478a85addefb7 0x5480478a85addefb 0xc28ce000387fffff 0xec28ce000387ffff

def z709 : W := mkw 0xe0fedeea207bd800 0x0e0fedeea207bd80 0xfefffffff87ffc0f 0x9fefffffff87ffc0

def z710 : W := mkw 0xa2ec9d82eeef12d0 0xca2ec9d82eeef12d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z711 : W := mkw 0x017ba00770369240 0x0017ba0077036924 0xceffe007f87fffff 0xfceffe007f87ffff

def z712 : W := mkw 0x6040088840ffeff7 0xd6040088840ffeff 0x00800000007fffff 0xe00800000007ffff

def z713 : W := mkw 0x2a6965bef52e6f65 0xc2a6965bef52e6f6 0x5433e7fbc03cfc05 0x85433e7fbc03cfc0

def z714 : W := mkw 0x667f165f2b33e153 0x9667f165f2b33e15 0x928f00783803e073 0x2928f00783803e07

def z715 : W := mkw 0x1ffff777bf220040 0x01ffff777bf22004 0xffffffffff830072 0x3ffffffffff83007

def z716 : W := mkw 0xe040088840fffbd3 0xde040088840fffbd 0x00800000007fffff 0xe00800000007ffff

def z717 : W := mkw 0x40000bc8c4cc4280 0x440000bc8c4cc428 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z718 : W := mkw 0x0401099dc5cc6383 0x50401099dc5cc638 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z719 : W := mkw 0xc292c36aee94dad0 0xcc292c36aee94dad 0x5f03e07fff80fff1 0xe5f03e07fff80fff

def z720 : W := mkw 0x1d13235595000000 0x01d1323559500000 0x3d731fffc7800000 0x13d731fffc780000

def z721 : W := mkw 0x02680982eeee02d0 0xc02680982eeee02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z722 : W := mkw 0xa4edd535c5a73b83 0x5a4edd535c5a73b8 0xcd8ce007c7831f82 0xccd8ce007c7831f8

def z723 : W := mkw 0x2a6c74223a230050 0x82a6c74223a23005 0xc28ce00038030072 0x2c28ce0003803007

def z724 : W := mkw 0x0805783c1b416d20 0x00805783c1b416d2 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z725 : W := mkw 0x017aa0037036b760 0x3017aa0037036b76 0xc6bce003f87fffff 0xec6bce003f87ffff

def z726 : W := mkw 0x4040088840fef383 0x54040088840fef38 0x00800000007fff8f 0xc00800000007fff8

def z727 : W := mkw 0x1ebfd7758f000000 0x01ebfd7758f00000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z728 : W := mkw 0x1ec45770cf36b760 0x31ec45770cf36b76 0x31801ff807ffffff 0xe31801ff807fffff

def z729 : W := mkw 0x0801603c1b806db5 0x00801603c1b806db 0xdbcfe07c3fc3fffb 0xfdbcfe07c3fc3fff

def z730 : W := mkw 0x226c5daaeeef4ad0 0xc226c5daaeeef4ad 0xbffc1fffffff03fe 0x7bffc1fffffff03f

def z731 : W := mkw 0xe4130bddc5ddeb83 0x5e4130bddc5ddeb8 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z732 : W := mkw 0xe0fedee80a7bd800 0x0e0fedee80a7bd80 0xfbfffffc3ffffc0f 0x9fbfffffc3ffffc0

def z733 : W := mkw 0x4513abddd5dcf7a3 0x74513abddd5dcf7a 0xffffffffffffffff 0xffffffffffffffff

def z734 : W := mkw 0x441203d1c51c8202 0x5441203d1c51c820 0x35301ffbc7bc0004 0x035301ffbc7bc000

def z735 : W := mkw 0xe1857eef704d6f60 0x3e1857eef704d6f6 0x3e001ffff80003f0 0x63e001ffff80003f

def z736 : W := mkw 0xe0facee8007ad800 0x0e0facee8007ad80 0x7073fff8007cfc0d 0x97073fff8007cfc0

def z737 : W := mkw 0x226c5da2eeef0ad0 0xc226c5da2eeef0ad 0xeffcff87ffff1ffe 0xfeffcff87ffff1ff

def z738 : W := mkw 0x00000998c5cc4281 0x400000998c5cc428 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z739 : W := mkw 0x441303d585188000 0x0441303d58518800 0x3d731fffc7bc0004 0x13d731fffc7bc000

def z740 : W := mkw 0x1f857777bf000000 0x01f857777bf00000 0xff4fffffff800000 0x1ff4fffffff80000

def z741 : W := mkw 0x22680d82e4ee02c0 0xc22680d82e4ee02c 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z742 : W := mkw 0x1ffff777bf221000 0x01ffff777bf22100 0xffffffffff831c02 0x9ffffffffff831c0

def z743 : W := mkw 0x4113a88d50dcf7a3 0x74113a88d50dcf7a 0x4003e000007cff8d 0xc4003e000007cff8

def z744 : W := mkw 0x5d93e27d1110ed27 0x15d93e27d1110ed2 0x5003e0780000fc01 0x85003e0780000fc0

def z745 : W := mkw 0x226c1d8aeeef42d0 0xc226c1d8aeeef42d 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z746 : W := mkw 0x1fbff777bf000000 0x01fbff777bf00000 0x3f301fffff800000 0x03f301fffff80000

def z747 : W := mkw 0x043b0357a5000000 0x0043b0357a500000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z748 : W := mkw 0x1fbff777bf10b520 0x31fbff777bf10b52 0xffffffffffc3fffb 0xfffffffffffc3fff

def z749 : W := mkw 0x44130bddc5cc4283 0x444130bddc5cc428 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z750 : W := mkw 0x2a6c7caa7aef6ff5 0xc2a6c7caa7aef6ff 0xc28ce000387fffff 0xec28ce000387ffff

def z751 : W := mkw 0x1fbff777bf000434 0x01fbff777bf00043 0xff7fffffff800070 0x3ff7fffffff80007

def z752 : W := mkw 0x17130357a5000000 0x017130357a500000 0x3d731fffc7800000 0x13d731fffc780000

def z753 : W := mkw 0x4000088840dcc280 0x44000088840dcc28 0x00000000007ce38d 0x400000000007ce38

def z754 : W := mkw 0xe0ec5ee8006b4800 0x0e0ec5ee8006b480 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z755 : W := mkw 0x1ffff777bf221040 0x21ffff777bf22104 0xff7fffffff800000 0x1ff7fffffff80000

def z756 : W := mkw 0x1593835585000000 0x0159383558500000 0x3d731fffc7800000 0x13d731fffc780000

def z757 : W := mkw 0xc0fed6680032d800 0x0c0fed6680032d80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z758 : W := mkw 0x4c13225d1110e527 0x14c13225d1110e52 0x100300780000e001 0x0100300780000e00

def z759 : W := mkw 0xc0bedee80058d800 0x0c0bedee80058d80 0xf07ffff8007cfc0d 0x9f07ffff8007cfc0

def z760 : W := mkw 0xe0965ee80059c800 0x0e0965ee80059c80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z761 : W := mkw 0xe2fedee80a7bd810 0x8e2fedee80a7bd81 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z762 : W := mkw 0xa1fba4077036b760 0x3a1fba4077036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z763 : W := mkw 0x3dd3eaf551ef02d0 0xc3dd3eaf551ef02d 0x5083e078007f03fe 0x65083e078007f03f

def z764 : W := mkw 0x44132bddd5dce383 0x544132bddd5dce38 0xff7ffffffffce38d 0x5ff7ffffffffce38

def z765 : W := mkw 0x2040088840ef63d1 0xc2040088840ef63d 0x00800000007fe3ff 0x600800000007fe3f

def z766 : W := mkw 0x04012115d58427a3 0x504012115d58427a 0x0f000007ff8003f0 0x60f000007ff8003f

def z767 : W := mkw 0xa9ecf4223a231c74 0x2a9ecf4223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z768 : W := mkw 0x226c1d8aeeef4ad5 0xc226c1d8aeeef4ad 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z769 : W := mkw 0x04130355c5040200 0x004130355c504020 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z770 : W := mkw 0x22680d82eeee02d0 0xc22680d82eeee02d 0x2f701f87fffc03fc 0x72f701f87fffc03f

def z771 : W := mkw 0x206c1d82e4ef02c0 0x4206c1d82e4ef02c 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z772 : W := mkw 0x0801683c11c06da5 0x00801683c11c06da 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z773 : W := mkw 0x3becf4223a231470 0xa3becf4223a23147 0xc28ce00038031c72 0xac28ce00038031c7

def z774 : W := mkw 0x0401035585000000 0x0040103558500000 0x3d001fffc7800000 0x03d001fffc780000

def z775 : W := mkw 0x1fbff777bf002520 0x01fbff777bf00252 0xff7fffffff8003f0 0x7ff7fffffff8003f

def z776 : W := mkw 0x1693075585000000 0x0169307558500000 0x3d731fffc7800000 0x13d731fffc780000

def z777 : W := mkw 0x64130bddc5dde393 0xd64130bddc5dde39 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z778 : W := mkw 0x226c9d82eeef12d0 0xc226c9d82eeef12d 0xeffcff87ffff1ffe 0xfeffcff87ffff1ff

def z779 : W := mkw 0xdd93e27d1110fd25 0x0dd93e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z780 : W := mkw 0xe040088840ffda80 0x4e040088840ffda8 0x00800000007fff8f 0xc00800000007fff8

def z781 : W := mkw 0x4000088840dce7a3 0x54000088840dce7a 0x00800000007fffff 0xe00800000007ffff

def z782 : W := mkw 0x04000bd0c5cc0280 0x404000bd0c5cc028 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z783 : W := mkw 0x0113a0055014b720 0x30113a0055014b72 0xceffe007f87fffff 0xfceffe007f87ffff

def z784 : W := mkw 0x1fbff777bf000000 0x01fbff777bf00000 0xffffffffffc3fc0b 0x9ffffffffffc3fc0

def z785 : W := mkw 0xbbecf4223a231850 0x8bbecf4223a23185 0xc28ce00038031c72 0xac28ce00038031c7

def z786 : W := mkw 0x04130b5dc5d4e381 0x104130b5dc5d4e38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z787 : W := mkw 0x1fbff777bf010814 0x01fbff777bf01081 0xff7fffffff800000 0x1ff7fffffff80000

def z788 : W := mkw 0x22ecdda2eeef02d0 0xc22ecdda2eeef02d 0xeffcff87ffff03fe 0x7effcff87ffff03f

def z789 : W := mkw 0x1ffff777bf329460 0x21ffff777bf32946 0xfffffffffffffc7f 0xbfffffffffffffc7

def z790 : W := mkw 0x5bacfcaa7adce383 0x55bacfcaa7adce38 0xc20ce000387ce38d 0x4c20ce000387ce38

def z791 : W := mkw 0x3ffff777bf230000 0x03ffff777bf23000 0xffffffffff830002 0x1ffffffffff83000

def z792 : W := mkw 0x4000088840dcc283 0x54000088840dcc28 0x00000000003c0004 0x000000000003c000

def z793 : W := mkw 0x4c1673e1de1d8e36 0x54c1673e1de1d8e3 0xc6bce783f83f1c76 0xac6bce783f83f1c7

def z794 : W := mkw 0x9fbff777bf001800 0x09fbff777bf00180 0xff7fffffff801c00 0x9ff7fffffff801c0

def z795 : W := mkw 0x017aa00270369660 0x2017aa0027036966 0xceffe007f87fffff 0xfceffe007f87ffff

def z796 : W := mkw 0x6040088840fff7f3 0xf6040088840fff7f 0x00800000007fffff 0xe00800000007ffff

def z797 : W := mkw 0x1facf772bf000000 0x01facf772bf00000 0xff7cffffff800000 0x1ff7cffffff80000

def z798 : W := mkw 0x44132bddd5dce7a3 0x544132bddd5dce7a 0x3f731ffffffce3fd 0x73f731ffffffce3f

def z799 : W := mkw 0xbffff777bf221000 0x0bffff777bf22100 0xff7fffffff800000 0x1ff7fffffff80000

def z800 : W := mkw 0x286d3c941beb25b5 0x0286d3c941beb25b 0xabfc1f843fff03fe 0x7abfc1f843fff03f

def z801 : W := mkw 0x0413035585108000 0x0041303558510800 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z802 : W := mkw 0x1ead7776bf000000 0x01ead7776bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z803 : W := mkw 0x006920067036b760 0x3006920067036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z804 : W := mkw 0x0c13637595000000 0x00c1363759500000 0x7d73ffffc7800000 0x17d73ffffc780000

def z805 : W := mkw 0xff41299fbf7bd800 0x0ff41299fbf7bd80 0x0f800007fffffc0f 0x80f800007fffffc0

def z806 : W := mkw 0x00fede680073d800 0x000fede680073d80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z807 : W := mkw 0x080578bc1bc96db5 0x0080578bc1bc96db 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z808 : W := mkw 0x041303d5c50c0200 0x4041303d5c50c020 0x3d731fffc7bc0004 0x13d731fffc7bc000

def z809 : W := mkw 0x1f845773af000000 0x01f845773af00000 0x35001ffbc7800000 0x035001ffbc780000

def z810 : W := mkw 0x0801281c1bc065b5 0x00801281c1bc065b 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z811 : W := mkw 0x080570341b012d34 0x0080570341b012d3 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z812 : W := mkw 0x2040088840ef4ad0 0xc2040088840ef4ad 0x00800000007fffff 0xe00800000007ffff

def z813 : W := mkw 0x1fbba757bf000000 0x01fbba757bf00000 0x3f731fffff800000 0x13f731fffff80000

def z814 : W := mkw 0x1f97f7759f000000 0x01f97f7759f00000 0x7d73ffffc7800000 0x17d73ffffc780000

def z815 : W := mkw 0x22400982eeef02d0 0xc22400982eeef02d 0x2ff01f87ffff03fe 0x72ff01f87ffff03f

def z816 : W := mkw 0x057ba0177136b763 0x3057ba0177136b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z817 : W := mkw 0x1bbef762be000000 0x01bbef762be00000 0xff7fffffff800000 0x1ff7fffffff80000

def z818 : W := mkw 0x4013088d40dce383 0x54013088d40dce38 0x00030000007ce38d 0x400030000007ce38

def z819 : W := mkw 0x44120ac940dce383 0x544120ac940dce38 0x00000000007ce38d 0x400000000007ce38

def z820 : W := mkw 0x0001201411002520 0x0000120141100252 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z821 : W := mkw 0xe0fac6e8003ad800 0x0e0fac6e8003ad80 0xd0ffe7f8007ffc0f 0x9d0ffe7f8007ffc0

def z822 : W := mkw 0x5d93e27d1110f523 0x35d93e27d1110f52 0x5003e0780000fc01 0x85003e0780000fc0

def z823 : W := mkw 0x1f012117ff8427f5 0xc1f012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z824 : W := mkw 0x0412035185000000 0x0041203518500000 0x35301ffbc7800000 0x035301ffbc780000

def z825 : W := mkw 0x007ba0067036b760 0x0007ba0067036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z826 : W := mkw 0x0169a0077036b760 0x30169a0077036b76 0xce8ce007f87fffff 0xece8ce007f87ffff

def z827 : W := mkw 0x1becf4223a220040 0x01becf4223a22004 0xc28ce00038030072 0x2c28ce0003803007

def z828 : W := mkw 0x0413035585002100 0x0041303558500210 0x3d731fffc7c0e389 0x53d731fffc7c0e38

def z829 : W := mkw 0x05012115d58427a3 0x705012115d58427a 0x0d000007c7800380 0x40d000007c780038

def z830 : W := mkw 0x1fbff777bf002520 0x31fbff777bf00252 0xff7fffffff800000 0x1ff7fffffff80000

def z831 : W := mkw 0x226c1d82eeef02d0 0xc226c1d82eeef02d 0xefffff87ffffffff 0xfefffff87fffffff

def z832 : W := mkw 0x0c1753758f000000 0x00c1753758f00000 0x3d731fffc7800000 0x13d731fffc780000

def z833 : W := mkw 0x3ffff777bf230c74 0x83ffff777bf230c7 0xffffffffff831c72 0xbffffffffff831c7

def z834 : W := mkw 0x44000bd8c5dce383 0x544000bd8c5dce38 0x3d701fffc7fce38d 0x53d701fffc7fce38

def z835 : W := mkw 0x017ba0177136b760 0x3017ba0177136b76 0xfffff87fffffffff 0xffffff87ffffffff

def z836 : W := mkw 0xe0fedee800fbd883 0x4e0fedee800fbd88 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z837 : W := mkw 0x2317bd859ed9b5b0 0xf2317bd859ed9b5b 0x6103ff800780fc01 0x86103ff800780fc0

def z838 : W := mkw 0xbffff777bf339800 0x0bffff777bf33980 0xfffffffffffffc0f 0x9fffffffffffffc0

def z839 : W := mkw 0x17ba8f4ba4c16db5 0x017ba8f4ba4c16db 0x04b00783c043fffb 0xe04b00783c043fff

def z840 : W := mkw 0x22041d82eecd02d0 0xc22041d82eecd02d 0x2f701f87fffc03fc 0x72f701f87fffc03f

def z841 : W := mkw 0x44132bddd5ddefb7 0x544132bddd5ddefb 0xffffffffffffffff 0xffffffffffffffff

def z842 : W := mkw 0x0417537585000000 0x0041753758500000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z843 : W := mkw 0x226c1582eeae02d0 0xc226c1582eeae02d 0xaf7c1f87ffbc03f4 0x7af7c1f87ffbc03f

def z844 : W := mkw 0x007b20077036a760 0x1007b20077036a76 0xceffe007f87fffff 0xfceffe007f87ffff

def z845 : W := mkw 0x44130bddc5dce3d3 0xd44130bddc5dce3d 0x3d731fffc7fce3fd 0x73d731fffc7fce3f

def z846 : W := mkw 0x267f1757af230050 0x8267f1757af23005 0xbfff1fffff830072 0x3bfff1fffff83007

def z847 : W := mkw 0x0b012117ff8427f5 0xf0b012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z848 : W := mkw 0xe0fedee800fbd890 0x0e0fedee800fbd89 0xf0fffff8007fffff 0xff0fffff8007ffff

def z849 : W := mkw 0x407edae8007bd800 0x0407edae8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z850 : W := mkw 0x057ba2577136b760 0x3057ba2577136b76 0xdeffe07ff87fffff 0xfdeffe07ff87ffff

def z851 : W := mkw 0x226c5da2eeef02d0 0xc226c5da2eeef02d 0xffffffffffff03fe 0x7ffffffffffff03f

def z852 : W := mkw 0xc000088840dcfb83 0x5c000088840dcfb8 0x00000000007cff8d 0xc00000000007cff8

def z853 : W := mkw 0x014120077036b760 0x3014120077036b76 0xcecfe007f87fffff 0xfcecfe007f87ffff

def z854 : W := mkw 0xe040088840ef4ad0 0xce040088840ef4ad 0x00800000007f03fe 0x600800000007f03f

def z855 : W := mkw 0x22680582eeae02d0 0xc22680582eeae02d 0x8ffc0787ffff03fe 0x78ffc0787ffff03f

def z856 : W := mkw 0x4568abdab5ea54e3 0x64568abdab5ea54e 0xf38cfff83f831c72 0xaf38cfff83f831c7

def z857 : W := mkw 0xe040088840fef383 0x5e040088840fef38 0x00000000007ce38d 0x400000000007ce38

def z858 : W := mkw 0x2a6c5da2eeef0ad4 0xc2a6c5da2eeef0ad 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z859 : W := mkw 0x0513a35595000000 0x00513a3559500000 0x7d73ffffc7800000 0x17d73ffffc780000

def z860 : W := mkw 0xe0565ae8007bd800 0x0e0565ae8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z861 : W := mkw 0x0497577585000000 0x0049757758500000 0x3d731fffc7800000 0x13d731fffc780000

def z862 : W := mkw 0x226c54222a230850 0x8226c54222a23085 0xc28ce00038031c72 0xac28ce00038031c7

def z863 : W := mkw 0x44130bdd8558e103 0x144130bdd8558e10 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z864 : W := mkw 0xaaecf4223a231c74 0x8aaecf4223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z865 : W := mkw 0x44120bd9c5dcc283 0x544120bd9c5dcc28 0x35731ffbc7fce00d 0x135731ffbc7fce00

def z866 : W := mkw 0x1fbff777bf109000 0x01fbff777bf10900 0xff7fffffff80fc01 0x9ff7fffffff80fc0

def z867 : W := mkw 0xbffff777bf231c34 0x0bffff777bf231c3 0xffffffffff831c72 0xbffffffffff831c7

def z868 : W := mkw 0x0493c37585000000 0x00493c3758500000 0x7d73ffffc7800000 0x17d73ffffc780000

def z869 : W := mkw 0x22680d82eeef02d0 0xc22680d82eeef02d 0x0fb00787ffff03fe 0x60fb00787ffff03f

def z870 : W := mkw 0x1fad7777bf000000 0x01fad7777bf00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z871 : W := mkw 0x1ffff777bf223560 0x21ffff777bf22356 0xffffffffffc3fffb 0xfffffffffffc3fff

def z872 : W := mkw 0x0005783c11c16da1 0x00005783c11c16da 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z873 : W := mkw 0x0e3f7777bf000000 0x00e3f7777bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z874 : W := mkw 0x0169a00670263760 0x20169a0067026376 0xceffe007f87fffff 0xfceffe007f87ffff

def z875 : W := mkw 0x0001281c11c16db5 0x00001281c11c16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z876 : W := mkw 0x40120bc8c4dce383 0x540120bc8c4dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z877 : W := mkw 0xe8fba6d41bbab5b5 0x0e8fba6d41bbab5b 0x0b3007843fbc03f4 0x60b3007843fbc03f

def z878 : W := mkw 0x0012034084000000 0x0001203408400000 0x3d731fffc7800000 0x13d731fffc780000

def z879 : W := mkw 0x17bed763ae000000 0x017bed763ae00000 0xff7fffffff800000 0x1ff7fffffff80000

def z880 : W := mkw 0x1e845772af000000 0x01e845772af00000 0x3f001fffff800000 0x03f001fffff80000

def z881 : W := mkw 0x22ecd4222a230050 0x822ecd4222a23005 0xc28ce00038030072 0x2c28ce0003803007

def z882 : W := mkw 0x4000088840cc4283 0x44000088840cc428 0x00000000007c038c 0x400000000007c038

def z883 : W := mkw 0x0400035085000000 0x0040003508500000 0x3d701fffc7800000 0x13d701fffc780000

def z884 : W := mkw 0x00000982e4cc02c0 0x400000982e4cc02c 0x2f701f87fffc03fc 0x72f701f87fffc03f

def z885 : W := mkw 0xe2fedeea207bd840 0x8e2fedeea207bd84 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z886 : W := mkw 0x2040088840ef4ad5 0xc2040088840ef4ad 0x00800000007f03fe 0x600800000007f03f

def z887 : W := mkw 0x20fedee0007b9000 0x020fedee0007b900 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z888 : W := mkw 0x097ed83b6bf7dad5 0x3097ed83b6bf7dad 0x3530187bc7bc0004 0x03530187bc7bc000

def z889 : W := mkw 0x06bfd777af000000 0x006bfd777af00000 0xff7fffffff800000 0x1ff7fffffff80000

def z890 : W := mkw 0x000458280ac16db5 0x0000458280ac16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z891 : W := mkw 0xe6845ff88fc94893 0xce6845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z892 : W := mkw 0x20680982e4ef02d0 0xc20680982e4ef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z893 : W := mkw 0xf5fedee9007bd800 0x0f5fedee9007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z894 : W := mkw 0x626c1c8a6affe3d3 0xd626c1c8a6affe3d 0x828c0000387fe3ff 0x6828c0000387fe3f

def z895 : W := mkw 0xbfbff777bf010800 0x0bfbff777bf01080 0xff7fffffff800000 0x1ff7fffffff80000

def z896 : W := mkw 0x17bfd777a5000000 0x017bfd777a500000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z897 : W := mkw 0x44130bd5c5dc8282 0x544130bd5c5dc828 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z898 : W := mkw 0x1ffff777bf32b560 0x31ffff777bf32b56 0xffffffffff83fc73 0xbffffffffff83fc7

def z899 : W := mkw 0x1fbed773af000000 0x01fbed773af00000 0xf57ffffbc7800000 0x1f57ffffbc780000

def z900 : W := mkw 0x1fbff777bf012d34 0x01fbff777bf012d3 0xffffffffffc3fffb 0xfffffffffffc3fff

def z901 : W := mkw 0x0169200770262760 0x3016920077026276 0xceffe007f87fffff 0xfceffe007f87ffff

def z902 : W := mkw 0x44130bddc5dcc280 0x444130bddc5dcc28 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z903 : W := mkw 0x1f93e377bf000000 0x01f93e377bf00000 0x7f73ffffff800000 0x17f73ffffff80000

def z904 : W := mkw 0x44130bddc5dce383 0x544130bddc5dce38 0x3d301fffc7bc0384 0x43d301fffc7bc038

def z905 : W := mkw 0x226c1502ee270250 0x8226c1502ee27025 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z906 : W := mkw 0xe040088840fffff5 0x3e040088840fffff 0x00800000007fffff 0xe00800000007ffff

def z907 : W := mkw 0x0000088840cc6381 0x40000088840cc638 0x00000000007ce38d 0x400000000007ce38

def z908 : W := mkw 0x40120ac80058c000 0x040120ac80058c00 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z909 : W := mkw 0xe6fa87c3e43e9242 0xde6fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z910 : W := mkw 0x0413235595000000 0x0041323559500000 0xff7fffffff800000 0x1ff7fffffff80000

def z911 : W := mkw 0x062c1752af000000 0x0062c1752af00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z912 : W := mkw 0xcc93e27d1110fd27 0x1cc93e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z913 : W := mkw 0x1ebed772af000000 0x01ebed772af00000 0xff7fffffff800000 0x1ff7fffffff80000

def z914 : W := mkw 0x1fbed773af000000 0x01fbed773af00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z915 : W := mkw 0xe0fa8ec8007ad000 0x0e0fa8ec8007ad00 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z916 : W := mkw 0xa2ec54222a230850 0x8a2ec54222a23085 0x828c000038030072 0x2828c00003803007

def z917 : W := mkw 0xe2ecdcaa6affdad0 0xce2ecdcaa6affdad 0xc28ce000387fffff 0xec28ce000387ffff

def z918 : W := mkw 0x006c1982eeef02d0 0x4006c1982eeef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z919 : W := mkw 0x1c93437585000000 0x01c9343758500000 0x3d731fffc7800000 0x13d731fffc780000

def z920 : W := mkw 0x1d97f3759f000000 0x01d97f3759f00000 0xff7fffffff800000 0x1ff7fffffff80000

def z921 : W := mkw 0x080478281ac14cb4 0x0080478281ac14cb 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z922 : W := mkw 0x4513225d1110e523 0x34513225d1110e52 0x100300780000e001 0x0100300780000e00

def z923 : W := mkw 0x04130bd5c5dca380 0x504130bd5c5dca38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z924 : W := mkw 0x40130add41dce381 0x140130add41dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z925 : W := mkw 0x1ebf5777af000000 0x01ebf5777af00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z926 : W := mkw 0xbbecf4223a221000 0x0bbecf4223a22100 0xc20ce00038000000 0x0c20ce0003800000

def z927 : W := mkw 0xbffff777bf231850 0x8bffff777bf23185 0xffffffffff831c72 0xbffffffffff831c7

def z928 : W := mkw 0x043b835585000000 0x0043b83558500000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z929 : W := mkw 0x226c1d82ee6f0240 0x0226c1d82ee6f024 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z930 : W := mkw 0x4000088840dce7e3 0x74000088840dce7e 0x00000000007ce3fd 0x600000000007ce3f

def z931 : W := mkw 0x022c5522ae000000 0x0022c5522ae00000 0xff7fffffff800000 0x1ff7fffffff80000

def z932 : W := mkw 0xfafedee80a7bd800 0x0fafedee80a7bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z933 : W := mkw 0x1becf4223a221000 0x01becf4223a22100 0xc28ce00038031c02 0x8c28ce00038031c0

def z934 : W := mkw 0x00000980cecc0290 0x400000980cecc029 0x2f701f87fffc03fc 0x72f701f87fffc03f

def z935 : W := mkw 0x017ba00770262760 0x0017ba0077026276 0xceffe007f87fffff 0xfceffe007f87ffff

def z936 : W := mkw 0x4000088840dce3d3 0xd4000088840dce3d 0x00000000007ce3fd 0x600000000007ce3f

def z937 : W := mkw 0x1eac5772af000000 0x01eac5772af00000 0x35301ffbc7800000 0x035301ffbc780000

def z938 : W := mkw 0x4413225d1110e523 0x14413225d1110e52 0x5003e0780000fc01 0x85003e0780000fc0

def z939 : W := mkw 0x1f012357bf000000 0x01f012357bf00000 0x3f001fffff800000 0x03f001fffff80000

def z940 : W := mkw 0x017ba0073032b520 0x0017ba0073032b52 0xceffe007f87fffff 0xfceffe007f87ffff

def z941 : W := mkw 0xe0fed6e8003ad800 0x0e0fed6e8003ad80 0xf07ffff8003cfc05 0x9f07ffff8003cfc0

def z942 : W := mkw 0x226c1d82eeef02d0 0xc226c1d82eeef02d 0x2f301f87ffbc03f4 0x62f301f87ffbc03f

def z943 : W := mkw 0x1becf4223a221040 0x21becf4223a22104 0xc20ce00038000000 0x0c20ce0003800000

def z944 : W := mkw 0xc0facae8007ad800 0x0c0facae8007ad80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z945 : W := mkw 0xe040088840ffffb7 0x5e040088840ffffb 0x00800000007fffff 0xe00800000007ffff

def z946 : W := mkw 0xf7fa87c3e43e9240 0x3f7fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z947 : W := mkw 0x04bb875585000000 0x004bb87558500000 0x3d731fffc7800000 0x13d731fffc780000

def z948 : W := mkw 0xe0ecdca840fffb83 0x5e0ecdca840fffb8 0xc08ce000007fff8f 0xcc08ce000007fff8

def z949 : W := mkw 0xbffff777bf231c60 0x2bffff777bf231c6 0xffffffffff831c72 0xbffffffffff831c7

def z950 : W := mkw 0xe0fedee8007bd800 0x0e0fedee8007bd80 0xfafffffc387fffff 0xffafffffc387ffff

def z951 : W := mkw 0x0000088840cd6fb5 0x40000088840cd6fb 0x00800000007fffff 0xe00800000007ffff

def z952 : W := mkw 0xe1fedee9007bd800 0x3e1fedee9007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z953 : W := mkw 0x44010bdcc5cc6383 0x444010bdcc5cc638 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z954 : W := mkw 0x06130357af000000 0x006130357af00000 0x3f731fffff800000 0x13f731fffff80000

def z955 : W := mkw 0xe0fed6e0003a9000 0x0e0fed6e0003a900 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z956 : W := mkw 0x4000088840ddeb97 0x54000088840ddeb9 0x00000000007ce38d 0x400000000007ce38

def z957 : W := mkw 0xe2fedeea2afbd8d0 0x8e2fedeea2afbd8d 0xfbfffffc3fffffff 0xffbfffffc3ffffff

def z958 : W := mkw 0x4000088840dcf7a3 0x74000088840dcf7a 0x00000000007cff8d 0xc00000000007cff8

def z959 : W := mkw 0x0513a3559510b520 0x30513a3559510b52 0x7d73ffffc780fc01 0x97d73ffffc780fc0

def z960 : W := mkw 0x1f3ba357bf000000 0x01f3ba357bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z961 : W := mkw 0x5d132bddd5dce383 0x55d132bddd5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z962 : W := mkw 0x073fb757bf000000 0x0073fb757bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z963 : W := mkw 0x0a2c5532af000000 0x00a2c5532af00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z964 : W := mkw 0x44130bddc5dcefa7 0x544130bddc5dcefa 0x3d731fffc7fcff8d 0xd3d731fffc7fcff8

def z965 : W := mkw 0x02041982eecd02d0 0xc02041982eecd02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z966 : W := mkw 0xe1fedeeb207bd800 0x0e1fedeeb207bd80 0xf4fffffbc07ffc0f 0x9f4fffffbc07ffc0

def z967 : W := mkw 0xc4130bddc5dcfb83 0x5c4130bddc5dcfb8 0x3d731fffc7fcff8d 0xd3d731fffc7fcff8

def z968 : W := mkw 0x04130bd585480000 0x004130bd58548000 0x3d731fffc7fc000c 0x13d731fffc7fc000

def z969 : W := mkw 0x080571349f000000 0x0080571349f00000 0xff7fffffff800000 0x1ff7fffffff80000

def z970 : W := mkw 0xe000088840ddeb83 0x5e000088840ddeb8 0x00000000007ce38d 0x400000000007ce38

def z971 : W := mkw 0x20fedee8006b4800 0x020fedee8006b480 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z972 : W := mkw 0x017ba2477036b760 0x3017ba2477036b76 0xfefffffff87fffff 0xffefffffff87ffff

def z973 : W := mkw 0xe096dee80059d800 0x0e096dee80059d80 0x7073fff8007cfc0d 0x97073fff8007cfc0

def z974 : W := mkw 0x2a057c3c1bc16db5 0x82a057c3c1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z975 : W := mkw 0x1fbff777bf000050 0x81fbff777bf00005 0xff7fffffff800070 0x3ff7fffffff80007

def z976 : W := mkw 0x1fbff777bf002103 0x11fbff777bf00210 0xff7fffffff800000 0x1ff7fffffff80000

def z977 : W := mkw 0x04130355c5148200 0x104130355c514820 0x3d731fffc7bc0004 0x13d731fffc7bc000

def z978 : W := mkw 0x0204592aeec54ad0 0xc0204592aeec54ad 0xffcff87fffc3fffb 0xfffcff87fffc3fff

def z979 : W := mkw 0xa26c1d82eeef1ad0 0xca26c1d82eeef1ad 0xaffc1f87ffff1ffe 0xfaffc1f87ffff1ff

def z980 : W := mkw 0x00000980c4cc0280 0x400000980c4cc028 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z981 : W := mkw 0x2a6c54222a230854 0x82a6c54222a23085 0x828c000038030072 0x2828c00003803007

def z982 : W := mkw 0x4000088840dce7b7 0x54000088840dce7b 0x00000000007ce3fd 0x600000000007ce3f

def z983 : W := mkw 0x0001200450042720 0x0000120045004272 0xceffe007f87fffff 0xfceffe007f87ffff

def z984 : W := mkw 0x226c1582ee2e0240 0xc226c1582ee2e024 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z985 : W := mkw 0x043f175585000000 0x0043f17558500000 0xbd7f1fffc7800000 0x1bd7f1fffc780000

def z986 : W := mkw 0x13fba4077036b760 0x313fba4077036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z987 : W := mkw 0x1fbff777bf000420 0x01fbff777bf00042 0xffffffffff831c72 0xbffffffffff831c7

def z988 : W := mkw 0x44130bddc5dce7a3 0x544130bddc5dce7a 0x3df31fffc7ffffff 0xf3df31fffc7fffff

def z989 : W := mkw 0x007a824000329000 0x0007a82400032900 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z990 : W := mkw 0xbbecf4223a231c34 0x0bbecf4223a231c3 0xc28ce00038031c72 0xac28ce00038031c7

def z991 : W := mkw 0x441303d5c59ca383 0x5441303d5c59ca38 0x3d731fffc7bc0384 0x53d731fffc7bc038

def z992 : W := mkw 0x022c1d82eecc02d0 0xc022c1d82eecc02d 0xaf7c1f87fffc03fc 0x7af7c1f87fffc03f

def z993 : W := mkw 0x0005583c0bc16991 0x00005583c0bc1699 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z994 : W := mkw 0x45138bddc5dcf383 0x745138bddc5dcf38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z995 : W := mkw 0x1f977777bf000000 0x01f977777bf00000 0x3f731fffff800000 0x13f731fffff80000

def z996 : W := mkw 0x1e8457708f000000 0x01e8457708f00000 0x3d701fffc7800000 0x13d701fffc780000

def z997 : W := mkw 0x1f012117ff8427b7 0x51f012117ff8427b 0x0f000007ff8003f0 0x60f000007ff8003f

def z998 : W := mkw 0x1fbff777bf000460 0x21fbff777bf00046 0xff7fffffff800070 0x3ff7fffffff80007

def z999 : W := mkw 0x1ffff777bf220000 0x01ffff777bf22000 0xffffffffffff000e 0x1ffffffffffff000

def z1000 : W := mkw 0x4000088840dde393 0x54000088840dde39 0x00800000007fe3ff 0x600800000007fe3f

def z1001 : W := mkw 0x0c05783d1bc16db7 0x10c05783d1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1002 : W := mkw 0x44138bddc5dcf383 0x544138bddc5dcf38 0x7d73ffffc7fcff8d 0xd7d73ffffc7fcff8

def z1003 : W := mkw 0x3fbff777bf010010 0x83fbff777bf01001 0xff7fffffff800000 0x1ff7fffffff80000

def z1004 : W := mkw 0x6040088840ffe383 0x56040088840ffe38 0x00800000007fe38f 0x400800000007fe38

def z1005 : W := mkw 0x1fbef773bf000000 0x01fbef773bf00000 0xf73cfffbff800000 0x0f73cfffbff80000

def z1006 : W := mkw 0x1ffff777bf231c74 0x21ffff777bf231c7 0xffffffffff831c72 0xbffffffffff831c7

def z1007 : W := mkw 0x053b8357a5000000 0x0053b8357a500000 0x3d731fffc7800000 0x13d731fffc780000

def z1008 : W := mkw 0xa8857c3c1bc16db5 0x0a8857c3c1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1009 : W := mkw 0x0e012117ff8427f7 0xd0e012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z1010 : W := mkw 0x44130bddc5dcc283 0x544130bddc5dcc28 0x3d731fffc7bc0004 0x13d731fffc7bc000

def z1011 : W := mkw 0x057a8343e4369240 0x3057a8343e436924 0x04300783c03c0004 0x004300783c03c000

def z1012 : W := mkw 0x226c1582eeaf02d0 0xc226c1582eeaf02d 0x8fbc0787ffbf03f6 0x68fbc0787ffbf03f

def z1013 : W := mkw 0x1fbff777bf010800 0x01fbff777bf01080 0xffffffffff831c02 0x9ffffffffff831c0

def z1014 : W := mkw 0x041303558510a100 0x1041303558510a10 0x3d731fffc780e001 0x13d731fffc780e00

def z1015 : W := mkw 0x057ba357b5221460 0x2057ba357b522146 0xffffffffff831c72 0xbffffffffff831c7

def z1016 : W := mkw 0x05012117f5042760 0x305012117f504276 0x0f000007ff8003f0 0x60f000007ff8003f

def z1017 : W := mkw 0x1fbff777bf001420 0x21fbff777bf00142 0xff7fffffff801c00 0x9ff7fffffff801c0

def z1018 : W := mkw 0x44130bddc5dcf7a3 0x744130bddc5dcf7a 0x3d731fffc7fcff8d 0xd3d731fffc7fcff8

def z1019 : W := mkw 0x0c1773759f010c34 0x00c1773759f010c3 0xffffffffff831c72 0xbffffffffff831c7

def z1020 : W := mkw 0x626c1d8aeeef42d3 0xc626c1d8aeeef42d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1021 : W := mkw 0x013ba0077014a720 0x1013ba0077014a72 0xceffe007f87fffff 0xfceffe007f87ffff

def z1022 : W := mkw 0x0513a2551110b520 0x30513a2551110b52 0x5003e0780000fc01 0x85003e0780000fc0

def z1023 : W := mkw 0x44010bddc5cc6383 0x544010bddc5cc638 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z1024 : W := mkw 0x4c132bddd5dce7a7 0x54c132bddd5dce7a 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1025 : W := mkw 0x44130bddc5dce383 0x544130bddc5dce38 0xfdffffffc7ffff8f 0xdfdffffffc7ffff8

def z1026 : W := mkw 0x017a800360369240 0x3017a80036036924 0xceffe007f87fffff 0xfceffe007f87ffff

def z1027 : W := mkw 0xe0fedee80a7bd810 0x0e0fedee80a7bd81 0xf2fffff8387ffc7f 0xbf2fffff8387ffc7

def z1028 : W := mkw 0xa0fed66000339800 0x0a0fed6600033980 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1029 : W := mkw 0x0005381c1bc165b1 0x00005381c1bc165b 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1030 : W := mkw 0x6e045ff88fc94897 0xc6e045ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1031 : W := mkw 0x097ba0177136b765 0x3097ba0177136b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1032 : W := mkw 0x1f3f3757bf000000 0x01f3f3757bf00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z1033 : W := mkw 0x000458a800494800 0x0000458a80049480 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1034 : W := mkw 0x44130bddc5dce7b7 0x544130bddc5dce7b 0x3d731fffc7fce3fd 0x73d731fffc7fce3f

def z1035 : W := mkw 0x4000088840dcefa7 0x54000088840dcefa 0x00000000007cff8d 0xc00000000007cff8

def z1036 : W := mkw 0x40128ac80058d000 0x040128ac80058d00 0x7073fff8007cfc0d 0x97073fff8007cfc0

def z1037 : W := mkw 0x441303d5c51ca302 0x5441303d5c51ca30 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1038 : W := mkw 0x00010994c5cc0280 0x400010994c5cc028 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z1039 : W := mkw 0x007ba0055036b720 0x1007ba0055036b72 0xceffe007f87fffff 0xfceffe007f87ffff

def z1040 : W := mkw 0x44130bddc5dce383 0x544130bddc5dce38 0x35331ffbc7bce005 0x035331ffbc7bce00

def z1041 : W := mkw 0x1fbff777bf002520 0x01fbff777bf00252 0xff7fffffff80fc01 0x9ff7fffffff80fc0

def z1042 : W := mkw 0x1f2d7537bf000000 0x01f2d7537bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1043 : W := mkw 0xf7fa87c3e43e9240 0xcf7fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1044 : W := mkw 0xc593e27d1110fd23 0x3c593e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z1045 : W := mkw 0xc092c2e80018d800 0x0c092c2e80018d80 0x5033e7f8003cfc05 0x85033e7f8003cfc0

def z1046 : W := mkw 0x5e845ff88fc94897 0x45e845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1047 : W := mkw 0x2040088840fffff5 0xf2040088840fffff 0x00800000007fffff 0xe00800000007ffff

def z1048 : W := mkw 0x4001099cc5dce383 0x54001099cc5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1049 : W := mkw 0x33ec9d82eeef02d0 0xc33ec9d82eeef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1050 : W := mkw 0x4001288c50dce7a3 0x54001288c50dce7a 0xcacfe004387fffff 0xfcacfe004387ffff

def z1051 : W := mkw 0x3e845ff88fc94895 0xc3e845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1052 : W := mkw 0x1f012117ff8427f0 0xf1f012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z1053 : W := mkw 0x1fadf777bf000000 0x01fadf777bf00000 0xff0cffffff800000 0x0ff0cffffff80000

def z1054 : W := mkw 0x3becf4223a230000 0x03becf4223a23000 0xc28ce00038030002 0x0c28ce0003803000

def z1055 : W := mkw 0x007b80076036b340 0x1007b80076036b34 0xceffe007f87fffff 0xfceffe007f87ffff

def z1056 : W := mkw 0xe07a8ac8007bd800 0x0e07a8ac8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1057 : W := mkw 0x607e9ec8007bd000 0x0607e9ec8007bd00 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1058 : W := mkw 0x1f012117ff8427f5 0x31f012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z1059 : W := mkw 0xe1fedeea207bd840 0x2e1fedeea207bd84 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1060 : W := mkw 0xa2ecd4222a231800 0x0a2ecd4222a23180 0xc28ce00038031c02 0x8c28ce00038031c0

def z1061 : W := mkw 0x0168a0027036b760 0x30168a0027036b76 0xcefce007f87fffff 0xfcefce007f87ffff

def z1062 : W := mkw 0x0abff776bf000000 0x00abff776bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1063 : W := mkw 0xe040088840ffffe3 0x7e040088840ffffe 0x00800000007fffff 0xe00800000007ffff

def z1064 : W := mkw 0x08012114df8427b5 0x408012114df8427b 0x0f000007ff8003f0 0x60f000007ff8003f

def z1065 : W := mkw 0x4001088c40dce383 0x54001088c40dce38 0x08430004007ce38d 0x508430004007ce38

def z1066 : W := mkw 0x40124ae80058c800 0x040124ae80058c80 0x7073fff8007cfc0d 0x97073fff8007cfc0

def z1067 : W := mkw 0xa2fed762ae231850 0x8a2fed762ae23185 0xffffffffff831c72 0xbffffffffff831c7

def z1068 : W := mkw 0x022d1516af000000 0x0022d1516af00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z1069 : W := mkw 0x080570341b8025b5 0x0080570341b8025b 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1070 : W := mkw 0x44130bddc55cc202 0x544130bddc55cc20 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z1071 : W := mkw 0x4000088840ddeb83 0x54000088840ddeb8 0x00800000007fff8f 0xc00800000007fff8

def z1072 : W := mkw 0x6040088840ef42d3 0xc6040088840ef42d 0x00800000007f03fe 0x600800000007f03f

def z1073 : W := mkw 0xa4ffd77585231800 0x0a4ffd7758523180 0xfdffffffc7831c02 0x9fdffffffc7831c0

def z1074 : W := mkw 0x480578bc1bc96db7 0x4480578bc1bc96db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1075 : W := mkw 0xe80578bc1bc96db5 0x0e80578bc1bc96db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1076 : W := mkw 0x0413235595002520 0x0041323559500252 0xffffffffffc3fffb 0xfffffffffffc3fff

def z1077 : W := mkw 0xe0fedeea207bd840 0x0e0fedeea207bd84 0xf2fffff8387ffc7f 0xbf2fffff8387ffc7

def z1078 : W := mkw 0xe5fa87c3e43e9242 0x7e5fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1079 : W := mkw 0x1ffff777bf329000 0x01ffff777bf32900 0xff7fffffffbc0004 0x1ff7fffffffbc000

def z1080 : W := mkw 0xa3ecf4223a231c70 0xaa3ecf4223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z1081 : W := mkw 0x44120bc9c4dcc282 0x544120bc9c4dcc28 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1082 : W := mkw 0x04130bd5c5cc2383 0x504130bd5c5cc238 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z1083 : W := mkw 0x280578bc1bc96db5 0xc280578bc1bc96db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1084 : W := mkw 0x080458380bc14895 0x0080458380bc1489 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1085 : W := mkw 0x40fedee8007ad000 0x040fedee8007ad00 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1086 : W := mkw 0x1fbbe777b5000000 0x01fbbe777b500000 0x7d73ffffc7800000 0x17d73ffffc780000

def z1087 : W := mkw 0x00000988c4cc4280 0x400000988c4cc428 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1088 : W := mkw 0x0805703c1b006d25 0x00805703c1b006d2 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1089 : W := mkw 0x00bed76084000000 0x000bed7608400000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z1090 : W := mkw 0x061717558f000000 0x0061717558f00000 0x3d731fffc7800000 0x13d731fffc780000

def z1091 : W := mkw 0x0013099dc5dce381 0x50013099dc5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1092 : W := mkw 0x28057cbc1bc96db5 0x028057cbc1bc96db 0xfbcffffc3fc3fffb 0xffbcffffc3fc3fff

def z1093 : W := mkw 0xfe845ff88fc94895 0x0fe845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1094 : W := mkw 0xe3fa87c3e43e9240 0xfe3fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1095 : W := mkw 0xe26c1d8aeeef4ad0 0xce26c1d8aeeef4ad 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1096 : W := mkw 0x44130bddc5ddeb83 0x544130bddc5ddeb8 0x3df31fffc7ffff8f 0xd3df31fffc7ffff8

def z1097 : W := mkw 0x1dbff77595000000 0x01dbff7759500000 0xfd7fffffc7800000 0x1fd7fffffc780000

def z1098 : W := mkw 0xfe845ff88fc94890 0xcfe845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1099 : W := mkw 0x55938bddc5dce383 0x555938bddc5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1100 : W := mkw 0x1a857c3c1bc16db5 0x01a857c3c1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1101 : W := mkw 0x226c1d82aeeb0090 0x0226c1d82aeeb009 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1102 : W := mkw 0x44120bd8c5dcc283 0x444120bd8c5dcc28 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1103 : W := mkw 0x3aec5da2eeef02d0 0xc3aec5da2eeef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1104 : W := mkw 0xe06c5ca8007bd800 0x0e06c5ca8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1105 : W := mkw 0x457ba2477036b762 0x3457ba2477036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1106 : W := mkw 0x44000bd8c5cc4283 0x444000bd8c5cc428 0x35301ffbc7bc0004 0x035301ffbc7bc000

def z1107 : W := mkw 0x44130bddc5dce383 0x544130bddc5dce38 0xbfff1fffffffe3ff 0x7bfff1fffffffe3f

def z1108 : W := mkw 0x44130bddc5dce7e3 0x744130bddc5dce7e 0x3d731fffc7fce3fd 0x73d731fffc7fce3f

def z1109 : W := mkw 0x40120bc88458c000 0x040120bc88458c00 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z1110 : W := mkw 0x026c1d02eee702d0 0x0026c1d02eee702d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1111 : W := mkw 0x5fbff777bf108002 0x15fbff777bf10800 0xff7fffffff800000 0x1ff7fffffff80000

def z1112 : W := mkw 0x1fbff777bf108000 0x01fbff777bf10800 0xff7ffffffffce00d 0x1ff7ffffffffce00

def z1113 : W := mkw 0xe040088840fffff0 0xfe040088840fffff 0x00800000007fffff 0xe00800000007ffff

def z1114 : W := mkw 0x02000182ee8c02d0 0xc02000182ee8c02d 0x0f300787ffbc03f4 0x60f300787ffbc03f

def z1115 : W := mkw 0x1fbfd777af000000 0x01fbfd777af00000 0x3d731fffc7800000 0x13d731fffc780000

def z1116 : W := mkw 0xa0ecdca8006b5800 0x0a0ecdca8006b580 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1117 : W := mkw 0x20441980ceef02d0 0xc20441980ceef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1118 : W := mkw 0xe8fedee80a7bd814 0x0e8fedee80a7bd81 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1119 : W := mkw 0xbbecf4223a231c60 0x2bbecf4223a231c6 0xc28ce00038031c72 0xac28ce00038031c7

def z1120 : W := mkw 0x0005782c1ac16db0 0x00005782c1ac16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1121 : W := mkw 0xe0d2cae8007bd800 0x0e0d2cae8007bd80 0x70f3fff8007ffc0f 0x970f3fff8007ffc0

def z1122 : W := mkw 0x00680102e4260240 0x000680102e426024 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1123 : W := mkw 0x011320077014a760 0x3011320077014a76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1124 : W := mkw 0x237ba4077036b760 0xb237ba4077036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1125 : W := mkw 0x17bba757b5000000 0x017bba757b500000 0xff7fffffff800000 0x1ff7fffffff80000

def z1126 : W := mkw 0x1d05783d1bc16db5 0x01d05783d1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1127 : W := mkw 0x080459b88fc94895 0x4080459b88fc9489 0x31001ff807800000 0x031001ff80780000

def z1128 : W := mkw 0xe0facee8007bd800 0x0e0facee8007bd80 0x50b3e7f8007ffc0f 0x850b3e7f8007ffc0

def z1129 : W := mkw 0x007a80026036b760 0x3007a80026036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1130 : W := mkw 0x1fbff777bf002525 0x01fbff777bf00252 0xff7fffffff800000 0x1ff7fffffff80000

def z1131 : W := mkw 0x1f177377bf000000 0x01f177377bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1132 : W := mkw 0x1fbff777bf000000 0x01fbff777bf00000 0xffffffffffc303fa 0x7ffffffffffc303f

def z1133 : W := mkw 0x44130bddc55ce300 0x144130bddc55ce30 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1134 : W := mkw 0x0c1323559f000000 0x00c1323559f00000 0x3f731fffff800000 0x13f731fffff80000

def z1135 : W := mkw 0x1d93e27d1110fd25 0x31d93e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z1136 : W := mkw 0x207edca8007bd800 0x0207edca8007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1137 : W := mkw 0x1d7ba0177136b760 0x31d7ba0177136b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1138 : W := mkw 0xdd93e27d1110fd20 0x3dd93e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z1139 : W := mkw 0xdfbff777bf109000 0x0dfbff777bf10900 0xff7fffffff800000 0x1ff7fffffff80000

def z1140 : W := mkw 0xc096dae80059d800 0x0c096dae80059d80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1141 : W := mkw 0x2b6cf4223a231c74 0xa2b6cf4223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z1142 : W := mkw 0x4413035dc514e303 0x14413035dc514e30 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1143 : W := mkw 0x005320055036b760 0x3005320055036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1144 : W := mkw 0x3ffff777bf231470 0xa3ffff777bf23147 0xffffffffff831c72 0xbffffffffff831c7

def z1145 : W := mkw 0x1fbff777bf010010 0x01fbff777bf01001 0xffffffffff830072 0x3ffffffffff83007

def z1146 : W := mkw 0x0c012115d58427a7 0x50c012115d58427a 0x0d000007c7800380 0x40d000007c780038

def z1147 : W := mkw 0x1e9777759f000000 0x01e9777759f00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1148 : W := mkw 0x09bff6773b000000 0x009bff6773b00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1149 : W := mkw 0x4000088840cc6383 0x54000088840cc638 0x0000000000000380 0x4000000000000038

def z1150 : W := mkw 0x4040088840fffff7 0x74040088840fffff 0x00800000007fffff 0xe00800000007ffff

def z1151 : W := mkw 0x17bf9757af000000 0x017bf9757af00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z1152 : W := mkw 0x063b0757a5000000 0x0063b0757a500000 0x3d731fffc7800000 0x13d731fffc780000

def z1153 : W := mkw 0xe0fedee8007bd850 0x8e0fedee8007bd85 0xf0fffff8007ffc7f 0xbf0fffff8007ffc7

def z1154 : W := mkw 0x206c1d80ceef0290 0x4206c1d80ceef029 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1155 : W := mkw 0x44130bddc5ddeb97 0x544130bddc5ddeb9 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1156 : W := mkw 0x441303ddc51ce303 0x5441303ddc51ce30 0x3d731fffc7bce005 0x13d731fffc7bce00

def z1157 : W := mkw 0xe0fedee8007bd800 0x0e0fedee8007bd80 0x7033fff8003cfc05 0x87033fff8003cfc0

def z1158 : W := mkw 0x4040088840fef3c3 0x74040088840fef3c 0x00000000007ce38d 0x400000000007ce38

def z1159 : W := mkw 0x1fbff777bf000c24 0x01fbff777bf000c2 0xff7fffffff801c00 0x9ff7fffffff801c0

def z1160 : W := mkw 0xe0fedee800fbd880 0x0e0fedee800fbd88 0xf9fffffc07ffff8f 0xdf9fffffc07ffff8

def z1161 : W := mkw 0x1badf536bf000000 0x01badf536bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1162 : W := mkw 0x1becf4223a231c74 0x21becf4223a231c7 0xc28ce00038031c72 0xac28ce00038031c7

def z1163 : W := mkw 0x0805783c1bc14890 0x00805783c1bc1489 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1164 : W := mkw 0x04130bddc5cc6381 0x404130bddc5cc638 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1165 : W := mkw 0xec845ff88fc94897 0x4ec845ff88fc9489 0x31001ff807800000 0x031001ff80780000

def z1166 : W := mkw 0x37fa87c3e43e9240 0xf37fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1167 : W := mkw 0x0d3ff377bf000000 0x00d3ff377bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1168 : W := mkw 0x1f97f777bf000000 0x01f97f777bf00000 0x7f03ffffff800000 0x07f03ffffff80000

def z1169 : W := mkw 0x02ac5762ae000000 0x002ac5762ae00000 0xbf7c1fffff800000 0x1bf7c1fffff80000

def z1170 : W := mkw 0xf3fedeea207bd800 0x0f3fedeea207bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1171 : W := mkw 0x0d012117ff8427f7 0x70d012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z1172 : W := mkw 0x15fba2477036b760 0x315fba2477036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1173 : W := mkw 0x4d13e27d1110fd27 0x34d13e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z1174 : W := mkw 0x3becf4223a220040 0x83becf4223a22004 0xc20ce00038000000 0x0c20ce0003800000

def z1175 : W := mkw 0x4012088840dce383 0x54012088840dce38 0x00730000007ce38d 0x500730000007ce38

def z1176 : W := mkw 0x40bedee80059c800 0x040bedee80059c80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1177 : W := mkw 0x0413035585002103 0x1041303558500210 0x3d731fffc7800000 0x13d731fffc780000

def z1178 : W := mkw 0xe0c45ee8007bd800 0x0e0c45ee8007bd80 0xf0cffff8007ffc0f 0x9f0cffff8007ffc0

def z1179 : W := mkw 0x023e1742ae000000 0x0023e1742ae00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z1180 : W := mkw 0x1fbff777bf109000 0x31fbff777bf10900 0xff7fffffff800000 0x1ff7fffffff80000

def z1181 : W := mkw 0x22045da88ec94890 0xc22045da88ec9489 0x31001ff807800000 0x031001ff80780000

def z1182 : W := mkw 0x1ffff777bf32b520 0x01ffff777bf32b52 0xffffffffffffffff 0xffffffffffffffff

def z1183 : W := mkw 0x44120bd9c5dcc283 0x544120bd9c5dcc28 0x3d701fffc7fc038c 0x53d701fffc7fc038

def z1184 : W := mkw 0xe0fedee80afbd890 0x0e0fedee80afbd89 0xf1fffff807fffc0f 0x9f1fffff807fffc0

def z1185 : W := mkw 0x44130bddc5dde393 0x544130bddc5dde39 0x3df31fffc7ffe3ff 0x73df31fffc7ffe3f

def z1186 : W := mkw 0x0001011485000000 0x0000101148500000 0x3d731fffc7800000 0x13d731fffc780000

def z1187 : W := mkw 0x0cbff7759f000000 0x00cbff7759f00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1188 : W := mkw 0x1fbff777bf002100 0x01fbff777bf00210 0xff7fffffffc0e389 0x5ff7fffffffc0e38

def z1189 : W := mkw 0xc1fba2477036b760 0x3c1fba2477036b76 0xceffe007f87fffff 0xfceffe007f87ffff

def z1190 : W := mkw 0x6040088840fee3c3 0xd6040088840fee3c 0x00000000007ce38d 0x400000000007ce38

def z1191 : W := mkw 0x07012117ff8427f3 0xf07012117ff8427f 0x0f000007ff8003f0 0x60f000007ff8003f

def z1192 : W := mkw 0x407a888840fef383 0x5407a888840fef38 0xc0ffe000007fff8f 0xdc0ffe000007fff8

def z1193 : W := mkw 0x22041d80cecd0290 0xc22041d80cecd029 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1194 : W := mkw 0xe0d6dee8007bd800 0x0e0d6dee8007bd80 0x7083fff8007ffc0f 0x87083fff8007ffc0

def z1195 : W := mkw 0xc993e27d1110fd25 0x3c993e27d1110fd2 0x5003e0780000fc01 0x85003e0780000fc0

def z1196 : W := mkw 0x00120bc0c4cc0280 0x400120bc0c4cc028 0x3d731fffc7fc038c 0x53d731fffc7fc038

def z1197 : W := mkw 0x1e9657718f000000 0x01e9657718f00000 0x35301ffbc7800000 0x035301ffbc780000

def z1198 : W := mkw 0x026c1d82eeee02c0 0x4026c1d82eeee02c 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1199 : W := mkw 0x2a6d7536bf230c74 0x82a6d7536bf230c7 0xffffffffff831c72 0xbffffffffff831c7

def z1200 : W := mkw 0xe0fedee800fbd895 0x0e0fedee800fbd89 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1201 : W := mkw 0x04130355c594a383 0x504130355c594a38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1202 : W := mkw 0xe0fedee800fbd890 0xce0fedee800fbd89 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1203 : W := mkw 0x40130bcdc4dce380 0x540130bcdc4dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1204 : W := mkw 0x1fbff777bf000000 0x01fbff777bf00000 0x7533fffbc7800000 0x07533fffbc780000

def z1205 : W := mkw 0x1e1303558f000000 0x01e1303558f00000 0x3d731fffc7800000 0x13d731fffc780000

def z1206 : W := mkw 0xe4fedee9007bd802 0x1e4fedee9007bd80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1207 : W := mkw 0x6040088840ffc2d0 0xc6040088840ffc2d 0x00800000007fe3ff 0x600800000007fe3f

def z1208 : W := mkw 0x3aec54222a230050 0x83aec54222a23005 0x828c000038030072 0x2828c00003803007

def z1209 : W := mkw 0x4401089d41dce383 0x54401089d41dce38 0x00000000007ce38d 0x400000000007ce38

def z1210 : W := mkw 0x026c1502eea602d0 0xc026c1502eea602d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1211 : W := mkw 0x03bff767be000000 0x003bff767be00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1212 : W := mkw 0x677a87c3e43e9242 0xf677a87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1213 : W := mkw 0x1fbff777bf10a100 0x11fbff777bf10a10 0xff7fffffff80e001 0x1ff7fffffff80e00

def z1214 : W := mkw 0x0068000260260240 0x0006800026026024 0xceffe007f87fffff 0xfceffe007f87ffff

def z1215 : W := mkw 0xa2ecddaaeeef5ad0 0xca2ecddaaeeef5ad 0xffffffffffffffff 0xffffffffffffffff

def z1216 : W := mkw 0x206c1c826aef02d0 0x0206c1c826aef02d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1217 : W := mkw 0x6000088840dde393 0xd6000088840dde39 0x00000000007ce38d 0x400000000007ce38

def z1218 : W := mkw 0xa2ec5da2eeef0ad0 0xca2ec5da2eeef0ad 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1219 : W := mkw 0x0805783c1bc065a1 0x00805783c1bc065a 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1220 : W := mkw 0x1f012117ff8427e3 0x71f012117ff8427e 0x0f000007ff8003f0 0x60f000007ff8003f

def z1221 : W := mkw 0x4513abddd5dce383 0x54513abddd5dce38 0x7d73ffffc7fce38d 0x57d73ffffc7fce38

def z1222 : W := mkw 0xe040088840fffff5 0xce040088840fffff 0x00800000007fffff 0xe00800000007ffff

def z1223 : W := mkw 0x0805703c1b816db5 0x00805703c1b816db 0xdb8fe07c3f83fff3 0xedb8fe07c3f83fff

def z1224 : W := mkw 0x44120bd9c5dce383 0x544120bd9c5dce38 0x35301ffbc7fce38d 0x435301ffbc7fce38

def z1225 : W := mkw 0x041713558f000000 0x0041713558f00000 0xbf7f1fffff800000 0x1bf7f1fffff80000

def z1226 : W := mkw 0xe2fedeea2a7bd800 0x0e2fedeea2a7bd80 0xf2fffff8387ffc0f 0x9f2fffff8387ffc0

def z1227 : W := mkw 0x44130bdd85d8e181 0x044130bdd85d8e18 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1228 : W := mkw 0x1ffff777bf32b520 0x31ffff777bf32b52 0xfffffffffffffc0f 0x9fffffffffffffc0

def z1229 : W := mkw 0x01fba6477036b760 0x301fba6477036b76 0xceffe787f87fffff 0xfceffe787f87ffff

def z1230 : W := mkw 0xe0fed6e8003bd800 0x0e0fed6e8003bd80 0xd0bfe7f8003ffc07 0x8d0bfe7f8003ffc0

def z1231 : W := mkw 0x40130bdcc5dce381 0x440130bdcc5dce38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1232 : W := mkw 0x57fa87c3e43e9242 0x757fa87c3e43e924 0x04300783c03c0004 0x004300783c03c000

def z1233 : W := mkw 0x05132357b5000000 0x005132357b500000 0x3f731fffff800000 0x13f731fffff80000

def z1234 : W := mkw 0x44130bdd85d8c083 0x444130bdd85d8c08 0x3d731fffc7fce00d 0x13d731fffc7fce00

def z1235 : W := mkw 0x0b3ff537bf000000 0x00b3ff537bf00000 0xff7fffffff800000 0x1ff7fffffff80000

def z1236 : W := mkw 0x45132bddd5dce7a3 0x745132bddd5dce7a 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1237 : W := mkw 0x047b835585329000 0x0047b83558532900 0xfdffffffc7fffc0f 0x9fdffffffc7fffc0

def z1238 : W := mkw 0x236c9d82eeef12d0 0xe236c9d82eeef12d 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1239 : W := mkw 0x17ba8753a5000000 0x017ba8753a500000 0x35301ffbc7800000 0x035301ffbc780000

def z1240 : W := mkw 0x4040088840fee3c3 0x54040088840fee3c 0x00800000007fe3ff 0x600800000007fe3f

def z1241 : W := mkw 0x607e5ee8007bc800 0x0607e5ee8007bc80 0xf0fffff8007ffc0f 0x9f0fffff8007ffc0

def z1242 : W := mkw 0x1dbbe377b5000000 0x01dbbe377b500000 0xff7fffffff800000 0x1ff7fffffff80000

def z1243 : W := mkw 0x3becf4223a230c74 0x83becf4223a230c7 0xc28ce00038031c72 0xac28ce00038031c7

def z1244 : W := mkw 0x022c1d82eecd0290 0x4022c1d82eecd029 0xaffc1f87ffff03fe 0x7affc1f87ffff03f

def z1245 : W := mkw 0xc4938bddc5dcf383 0x5c4938bddc5dcf38 0x3d731fffc7fce38d 0x53d731fffc7fce38

def z1246 : W := mkw 0x3ffff777bf220040 0x83ffff777bf22004 0xff7fffffff800000 0x1ff7fffffff80000

def z1247 : W := mkw 0x0905783d1bc16db5 0x30905783d1bc16db 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1248 : W := mkw 0x44132bddd5dce7a3 0x544132bddd5dce7a 0x7d73ffffc7fcff8d 0xd7d73ffffc7fcff8

def z1249 : W := mkw 0x1e8557758f000000 0x01e8557758f00000 0x3d001fffc7800000 0x03d001fffc780000

def z1250 : W := mkw 0x080578341bc125b0 0x0080578341bc125b 0xfbcff87c3fc3fffb 0xffbcff87c3fc3fff

def z1251 : W := mkw 0x226c1d8aeeef4ad0 0xc226c1d8aeeef4ad 0xaffc1f87ffffffff 0xfaffc1f87fffffff

def z1252 : W := mkw 0x05bff777b5000000 0x005bff777b500000 0xff7fffffff800000 0x1ff7fffffff80000

def z1253 : W := mkw 0x4168a88a70fef7e3 0x74168a88a70fef7e 0xc28ce000387fffff 0xec28ce000387ffff

def z1254 : W := mkw 0xea845ff88fc94895 0xcea845ff88fc9489 0x31001ff807800000 0x031001ff80780000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z8]),(1,[z7,z0,z2,z4,z9,z6]),(0,[z7,z0,z2,z10,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z11,z12])],[(0,[z7,z0,z2,z4,z5,z6,z13]),(0,[z14,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z4,z15,z16,z5,z6])],[(0,[z17,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z18,z2,z4,z5]),(0,[z7,z0,z2,z19,z4,z5,z6]),(0,[z7,z20,z21,z0,z4,z5,z6]),(0,[z7,z20,z0,z22,z4,z5,z6]),(1,[z7,z20,z0,z10,z4,z6]),(0,[z7,z0,z4,z16,z5,z23,z6])],[(0,[z24,z7,z0,z2,z4,z5,z25])],[(0,[z7,z20,z0,z4,z5,z6,z26]),(0,[z7,z27,z20,z0,z4,z5,z6]),(0,[z7,z0,z28,z4,z16,z5,z6]),(0,[z7,z29,z0,z2,z4,z5,z6])],[(1,[z7,z0,z2,z4,z30,z6]),(0,[z7,z0,z2,z4,z9,z5,z6])],[(0,[z7,z0,z1,z31,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z5,z6]),(0,[z32,z7,z0,z2,z4,z5,z6]),(0,[z33,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z34,z5]),(1,[z7,z35,z0,z2,z4,z36])],[(0,[z7,z21,z0,z2,z4,z5,z37]),(0,[z7,z0,z2,z4,z5,z38,z6]),(1,[z7,z0,z39,z4,z16,z6])]],
   [[(0,[z40,z7,z0,z2,z4,z5,z6]),(0,[z41,z42,z0,z2,z4,z5,z6]),(1,[z7,z0,z43,z4,z5,z6]),(0,[z7,z44,z0,z2,z4,z5,z6])],[(0,[z45,z7,z0,z4,z16,z5,z6]),(0,[z46,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z47,z4,z5,z6]),(0,[z48,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z25,z6]),(1,[z7,z0,z49,z4,z5,z6]),(0,[z50,z7,z51,z0,z4,z5,z6])],[(0,[z7,z0,z52,z2,z4,z5,z6]),(0,[z7,z20,z0,z53,z4,z5,z6]),(0,[z7,z54,z0,z2,z4,z55,z6]),(0,[z7,z0,z2,z4,z5,z56,z6]),(0,[z7,z0,z2,z4,z57,z5,z6]),(0,[z7,z20,z0,z4,z5,z6,z58]),(0,[z7,z0,z59,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z60,z5,z6]),(0,[z7,z0,z2,z4,z5,z61,z6]),(0,[z7,z0,z2,z4,z5,z62,z6]),(0,[z63,z7,z0,z2,z4,z5,z6])],[(0,[z7,z64,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z6]),(0,[z7,z65,z2,z31,z4,z5,z6]),(0,[z66,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z67]),(1,[z7,z0,z2,z4,z68,z6]),(0,[z69,z7,z0,z2,z4,z5,z6])],[(0,[z70,z7,z0,z2,z4,z5,z6]),(0,[z71,z7,z0,z2,z4,z5,z6]),(0,[z72,z7,z20,z0,z4,z5,z6])],[(0,[z7,z0,z73,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z74]),(1,[z7,z0,z75,z4,z5,z6]),(0,[z76,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z53,z4,z16,z5,z6]),(0,[z24,z7,z77,z2,z4,z5,z6]),(0,[z7,z0,z2,z78,z4,z5,z6]),(0,[z7,z0,z2,z22,z4,z5,z6])],[(0,[z7,z0,z2,z79,z4,z5,z6]),(1,[z7,z0,z80,z4,z5,z6]),(0,[z7,z0,z2,z81,z4,z5,z6]),(0,[z82,z7,z0,z2,z4,z83,z5]),(0,[z7,z0,z84,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z85,z6]),(0,[z7,z20,z0,z1,z4,z5,z6]),(0,[z7,z0,z2,z4,z86,z5,z6]),(0,[z7,z0,z2,z4,z87,z55,z6]),(0,[z7,z0,z2,z88,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z26]),(0,[z7,z89,z0,z2,z4,z5,z6])],[(0,[z7,z0,z90,z2,z4,z5,z6]),(0,[z0,z2,z4,z87,z5,z91,z6]),(0,[z7,z0,z2,z4,z92,z5,z6]),(0,[z50,z7,z0,z93,z4,z5,z6]),(0,[z7,z94,z0,z2,z4,z5,z6])],[(0,[z41,z7,z95,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z5,z25]),(0,[z72,z24,z7,z0,z2,z5,z6]),(1,[z7,z0,z96,z97,z5,z6]),(0,[z7,z20,z0,z4,z5,z98,z6])],[(0,[z7,z0,z2,z4,z99,z5,z6]),(0,[z7,z51,z20,z0,z4,z5,z6]),(0,[z100,z7,z0,z2,z4,z5,z6]),(0,[z101,z7,z0,z2,z4,z5,z6])],[(0,[z41,z7,z20,z0,z4,z5,z6]),(0,[z102,z0,z2,z4,z87,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z103]),(0,[z7,z0,z31,z3,z4,z5,z6]),(0,[z7,z0,z1,z93,z4,z5,z6]),(1,[z7,z0,z104,z4,z5,z6]),(0,[z105,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z106,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z107,z6]),(0,[z24,z7,z0,z2,z4,z5,z6]),(0,[z7,z77,z0,z2,z108,z5,z6]),(0,[z7,z0,z4,z109,z16,z5,z6]),(0,[z7,z0,z96,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z9,z6,z58])],[(0,[z7,z0,z2,z4,z5,z110,z6]),(0,[z7,z111,z2,z3,z4,z5,z6]),(0,[z7,z21,z2,z4,z5,z37,z6]),(0,[z7,z0,z2,z112,z4,z5,z6]),(0,[z113,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z114,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z115,z6]),(0,[z7,z21,z0,z2,z4,z83,z5])]],
   [[(0,[z116,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z117,z2,z4,z5,z6])],[(0,[z118,z7,z0,z2,z4,z5,z6]),(0,[z119,z7,z0,z2,z4,z5,z6])],[(0,[z17,z7,z0,z4,z16,z5,z6]),(0,[z48,z7,z0,z47,z4,z5,z6]),(0,[z7,z0,z104,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z120,z6]),(0,[z7,z121,z0,z2,z4,z5,z6])],[(0,[z0,z2,z122,z4,z123,z5,z6]),(0,[z124,z7,z0,z2,z4,z125,z6])],[(0,[z7,z126,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z127])],[(0,[z7,z0,z2,z4,z5,z128,z6]),(1,[z42,z0,z2,z4,z91,z6]),(0,[z7,z129,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z11]),(0,[z7,z0,z2,z130,z4,z5,z6]),(0,[z7,z0,z2,z131,z4,z5,z6])],[(0,[z7,z0,z39,z2,z4,z55,z6]),(0,[z7,z132,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z133,z5,z6]),(0,[z72,z7,z0,z39,z2,z4,z6]),(0,[z7,z0,z2,z4,z5,z98,z6])],[(0,[z134,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z135,z4,z5,z6]),(0,[z7,z0,z4,z136,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z137,z6])]],
   [[(0,[z138,z7,z35,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z139,z6]),(0,[z7,z20,z0,z4,z5,z6,z140]),(0,[z40,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z4,z5,z141,z6,z12]),(0,[z7,z142,z0,z2,z4,z5,z143])],[(0,[z48,z7,z0,z2,z4,z144,z6]),(0,[z145,z7,z0,z2,z4,z5,z37]),(0,[z7,z0,z146,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z147,z5,z6]),(0,[z7,z148,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z149,z5,z6]),(0,[z7,z0,z2,z4,z150,z5,z6])],[(0,[z7,z0,z2,z4,z5,z6,z151]),(0,[z7,z64,z2,z3,z4,z5,z6]),(0,[z7,z0,z152,z2,z4,z5,z6]),(0,[z7,z0,z2,z153,z4,z5,z6]),(1,[z7,z0,z2,z154,z4,z5]),(0,[z7,z54,z0,z43,z4,z5,z6]),(0,[z7,z20,z0,z2,z4,z36,z6]),(0,[z7,z0,z2,z4,z5,z155,z6])],[(1,[z7,z0,z2,z4,z5,z6]),(0,[z156,z7,z0,z2,z3,z4,z5]),(0,[z157,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z158,z5,z6]),(0,[z7,z0,z2,z4,z159,z5,z6]),(0,[z7,z0,z2,z4,z5,z160,z6]),(0,[z7,z161,z0,z2,z4,z5,z91]),(0,[z162,z7,z0,z39,z2,z4,z6]),(0,[z7,z0,z163,z2,z4,z5,z6]),(0,[z164,z7,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z108,z4,z5,z6]),(0,[z7,z54,z0,z165,z4,z5,z6]),(0,[z7,z0,z4,z16,z83,z5,z6])],[(0,[z41,z7,z0,z2,z4,z30,z6]),(0,[z48,z7,z0,z96,z2,z5,z6]),(0,[z7,z0,z2,z4,z5,z166,z6]),(0,[z7,z89,z0,z2,z4,z109,z6]),(0,[z7,z167,z0,z2,z4,z5,z6])],[(0,[z42,z7,z0,z2,z4,z91,z6]),(0,[z7,z0,z2,z10,z4,z87,z6]),(1,[z24,z7,z2,z136,z5,z6]),(0,[z7,z0,z168,z2,z4,z5,z6]),(0,[z50,z7,z0,z2,z4,z5,z6]),(0,[z7,z169,z0,z2,z4,z5,z6])]],
   [[(0,[z82,z7,z0,z170,z4,z5,z6]),(0,[z7,z0,z2,z171,z4,z5,z6]),(0,[z7,z0,z172,z2,z4,z5,z6]),(0,[z7,z173,z0,z2,z4,z5,z6])],[(1,[z7,z64,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z174,z5,z6]),(0,[z7,z0,z2,z4,z5,z175,z6]),(0,[z7,z65,z0,z31,z4,z5,z6]),(0,[z124,z7,z0,z2,z4,z176,z6]),(0,[z177,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z178,z6])],[(1,[z41,z95,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z179,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z53,z3,z4,z5,z6]),(0,[z7,z0,z180,z2,z4,z5,z6]),(1,[z0,z2,z4,z181,z5,z6]),(0,[z7,z0,z2,z4,z5,z182,z6]),(0,[z183,z7,z0,z2,z4,z5,z6]),(0,[z184,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z95,z4,z16,z5,z6]),(0,[z7,z185,z0,z2,z4,z5,z6])],[(0,[z7,z0,z18,z2,z3,z4,z5]),(0,[z7,z0,z2,z4,z5,z186,z6]),(0,[z7,z20,z0,z187,z4,z5,z6]),(0,[z7,z0,z2,z10,z4,z83,z6]),(0,[z7,z0,z2,z4,z5,z6,z140])],[(0,[z102,z0,z2,z122,z4,z5,z6]),(0,[z24,z7,z0,z4,z16,z5,z6]),(0,[z7,z35,z0,z4,z16,z5,z6]),(0,[z7,z142,z0,z2,z5,z143,z6]),(1,[z7,z0,z2,z4,z83,z140])],[(0,[z7,z7,z0,z2,z4,z5,z6]),(0,[z188,z7,z0,z2,z4,z5,z6]),(0,[z48,z7,z51,z0,z2,z5,z6])],[(0,[z7,z189,z0,z2,z4,z5,z6]),(0,[z7,z77,z0,z2,z136,z5,z6]),(0,[z7,z0,z2,z4,z5,z190,z6]),(0,[z7,z20,z191,z0,z4,z5,z6])]],
   [[(0,[z192,z0,z1,z2,z4,z5,z6]),(0,[z7,z193,z0,z2,z4,z5,z6]),(0,[z7,z194,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z195,z6]),(0,[z7,z0,z2,z108,z4,z5,z6]),(1,[z7,z0,z196,z2,z4,z5]),(0,[z145,z7,z0,z2,z4,z83,z5]),(0,[z7,z197,z0,z2,z4,z5,z6])],[(0,[z7,z0,z3,z4,z5,z6,z58]),(0,[z7,z0,z2,z4,z198,z5,z6])],[(0,[z7,z0,z2,z4,z5,z199,z6]),(0,[z82,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z93,z2,z4,z5,z58]),(1,[z0,z2,z4,z5,z6,z200])],[(0,[z192,z7,z0,z2,z4,z5,z6]),(1,[z7,z111,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z181,z5,z6])],[(0,[z201,z7,z0,z2,z4,z5,z6]),(0,[z72,z202,z7,z0,z2,z5,z6]),(0,[z7,z0,z203,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z16,z5,z6]),(0,[z204,z7,z0,z2,z4,z5,z6])],[(0,[z17,z7,z0,z3,z4,z5,z6]),(0,[z205,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z206,z6])],[(0,[z207,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z208,z5,z6]),(0,[z7,z51,z0,z1,z4,z5,z6]),(0,[z209,z7,z0,z2,z4,z5,z6]),(0,[z7,z210,z0,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z211,z4,z5,z6]),(0,[z82,z7,z35,z0,z2,z4,z5]),(0,[z7,z212,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z213,z6]),(0,[z214,z7,z0,z2,z4,z215,z6]),(1,[z7,z20,z0,z4,z55,z6]),(0,[z7,z0,z2,z4,z5,z216,z6])],[(0,[z7,z20,z0,z4,z87,z5,z6]),(0,[z7,z0,z2,z4,z217,z5,z6]),(0,[z7,z20,z0,z4,z215,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z218])],[(0,[z7,z0,z2,z219,z4,z5,z6]),(0,[z42,z7,z20,z0,z4,z5,z6]),(0,[z138,z7,z0,z2,z4,z83,z5]),(0,[z7,z20,z0,z96,z4,z5,z6]),(0,[z220,z7,z0,z2,z4,z5,z6]),(0,[z221,z0,z2,z4,z5,z6,z12])],[(0,[z222,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z128,z6]),(0,[z7,z0,z2,z4,z5,z6,z223]),(0,[z7,z20,z0,z39,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z224,z6])],[(0,[z7,z0,z2,z225,z4,z5,z6]),(0,[z7,z0,z2,z226,z4,z5,z6]),(0,[z7,z0,z104,z4,z5,z55,z6]),(0,[z7,z0,z2,z227,z4,z5,z6])],[(0,[z7,z0,z2,z4,z228,z5,z6]),(0,[z7,z0,z2,z4,z229,z5,z6]),(0,[z7,z0,z2,z4,z83,z5,z36])],[(0,[z7,z0,z2,z4,z5,z6,z230]),(0,[z7,z54,z2,z4,z215,z5,z6]),(0,[z7,z51,z0,z2,z109,z5,z6]),(0,[z231,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z36,z6]),(0,[z7,z0,z2,z232,z4,z5,z6])],[(0,[z7,z0,z233,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z234]),(0,[z7,z20,z132,z0,z4,z5,z6]),(0,[z7,z235,z0,z4,z16,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z236,z5,z6]),(0,[z124,z7,z0,z97,z4,z5,z6]),(0,[z7,z0,z2,z108,z5,z6,z12]),(0,[z7,z0,z96,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z237,z5,z6])],[(0,[z7,z0,z2,z4,z5,z6,z238]),(0,[z239,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z240,z5,z6,z12]),(0,[z7,z35,z0,z2,z4,z83,z6]),(0,[z7,z0,z2,z5,z36,z241,z6])],[(0,[z7,z0,z242,z2,z4,z5,z6]),(0,[z7,z243,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z244,z5,z6]),(0,[z7,z0,z2,z4,z245,z5,z6]),(0,[z246,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z247,z2,z4,z5,z6])],[(0,[z42,z102,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z248]),(0,[z7,z0,z4,z16,z5,z249,z6]),(0,[z7,z0,z2,z240,z5,z250,z6])],[(0,[z41,z7,z2,z4,z215,z5,z6]),(0,[z251,z7,z0,z2,z4,z5,z6]),(0,[z162,z7,z0,z2,z4,z91,z6]),(0,[z72,z7,z0,z2,z4,z36,z6])],[(0,[z7,z0,z2,z4,z5,z6,z252]),(0,[z7,z0,z2,z4,z215,z5,z6]),(0,[z253,z7,z0,z2,z4,z5,z6])],[(0,[z7,z254,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z255,z5,z6]),(0,[z7,z0,z4,z16,z5,z55,z6]),(0,[z7,z0,z2,z4,z256,z5,z6])],[(0,[z7,z257,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z178,z6])]],
   [[(0,[z7,z0,z2,z4,z258,z5,z6]),(0,[z7,z0,z2,z31,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z259,z6]),(0,[z7,z0,z4,z237,z16,z5,z6]),(0,[z7,z35,z0,z2,z4,z5,z12])],[(1,[z7,z65,z31,z4,z5,z6]),(0,[z7,z20,z65,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z260]),(0,[z261,z7,z0,z2,z4,z5,z6]),(0,[z262,z7,z0,z2,z4,z5,z6]),(0,[z263,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z264,z6]),(0,[z7,z0,z2,z4,z265,z5,z6])],[(0,[z7,z0,z2,z4,z5,z266,z6]),(0,[z7,z0,z267,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z176,z6]),(1,[z7,z0,z2,z99,z5,z6]),(0,[z7,z20,z0,z93,z4,z5,z6]),(0,[z7,z268,z0,z2,z4,z5,z6])],[(0,[z42,z7,z0,z39,z2,z4,z6]),(0,[z214,z7,z0,z2,z10,z4,z6]),(0,[z7,z0,z2,z4,z5,z6,z269])],[(0,[z192,z7,z0,z4,z16,z5,z6]),(0,[z138,z0,z2,z4,z5,z270,z6])],[(0,[z7,z0,z2,z4,z5,z271,z6]),(0,[z7,z0,z2,z4,z5,z6,z272]),(0,[z7,z65,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z273,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z274]),(0,[z7,z275,z0,z2,z4,z5,z6]),(0,[z7,z0,z93,z2,z4,z5,z98])],[(0,[z7,z20,z0,z95,z4,z5,z6]),(0,[z202,z102,z0,z2,z4,z5,z6]),(0,[z202,z82,z0,z2,z4,z5,z6]),(0,[z7,z77,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z2,z4,z276,z6]),(0,[z277,z7,z0,z2,z4,z5,z6])],[(0,[z278,z7,z0,z2,z4,z5,z6]),(0,[z279,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z280,z4,z5,z6]),(0,[z281,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z282,z5,z6]),(0,[z7,z0,z2,z4,z5,z283,z6]),(1,[z7,z89,z0,z2,z4,z6])]],
   [[(0,[z284,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z43,z4,z5,z6]),(0,[z145,z7,z2,z4,z5,z6,z26]),(0,[z7,z20,z0,z4,z5,z6,z285]),(0,[z7,z0,z2,z4,z5,z6,z286]),(0,[z7,z0,z2,z4,z5,z287,z6])],[(0,[z7,z0,z2,z4,z288,z5,z6]),(0,[z7,z20,z0,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z289,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z290]),(1,[z7,z0,z4,z5,z291,z6]),(1,[z7,z0,z2,z4,z5,z218])],[(0,[z7,z20,z0,z122,z4,z5,z6]),(0,[z7,z0,z2,z292,z4,z5,z6]),(0,[z7,z0,z2,z10,z4,z5,z293])],[(0,[z7,z0,z2,z294,z4,z5,z6]),(0,[z7,z0,z295,z2,z4,z5,z6]),(0,[z7,z0,z296,z2,z4,z5,z6])],[(1,[z7,z0,z297,z4,z5,z6]),(0,[z7,z0,z297,z2,z4,z5,z6]),(0,[z298,z7,z0,z2,z4,z5,z6]),(0,[z7,z299,z0,z2,z4,z5,z6]),(0,[z7,z0,z96,z2,z97,z5,z6])],[(0,[z300,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z301,z6]),(0,[z7,z0,z2,z4,z5,z302,z6]),(0,[z145,z7,z20,z0,z4,z5,z6]),(0,[z7,z20,z0,z4,z5,z143,z6])],[(0,[z7,z0,z95,z2,z4,z5,z6]),(0,[z303,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z304,z4,z5,z6]),(1,[z221,z0,z2,z4,z5,z6])],[(1,[z162,z7,z20,z0,z4,z6]),(0,[z162,z7,z20,z0,z4,z5,z6]),(0,[z7,z54,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z305,z6]),(0,[z7,z306,z0,z2,z4,z5,z6])]],
   [[(0,[z7,z35,z0,z2,z4,z5,z6])],[(0,[z41,z202,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z307,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z308]),(0,[z7,z20,z0,z4,z240,z5,z6]),(0,[z7,z0,z39,z2,z4,z36,z6]),(0,[z7,z0,z2,z4,z5,z6,z58]),(0,[z7,z0,z2,z4,z5,z6,z309]),(0,[z7,z0,z310,z2,z4,z5,z6])],[(0,[z50,z138,z7,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z311,z6]),(0,[z312,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z125,z6]),(0,[z24,z7,z2,z4,z136,z5,z6]),(0,[z145,z7,z35,z0,z2,z4,z5]),(0,[z7,z0,z97,z4,z5,z98,z6])],[(0,[z202,z48,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z313]),(0,[z7,z0,z2,z4,z5,z314,z6])],[(0,[z41,z7,z0,z2,z4,z128,z6]),(1,[z7,z0,z2,z4,z258,z6]),(0,[z7,z315,z0,z2,z4,z5,z6]),(0,[z7,z51,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z285]),(0,[z7,z0,z2,z4,z5,z316,z6])],[(0,[z41,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z3,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z317,z6])],[(0,[z7,z0,z2,z122,z4,z5,z6]),(0,[z7,z318,z0,z2,z4,z5,z6]),(0,[z138,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z319,z2,z4,z5,z6]),(0,[z7,z320,z0,z2,z4,z5,z6])],[(0,[z7,z0,z321,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z322,z6])]],
   [[(0,[z45,z7,z102,z2,z4,z5,z6]),(0,[z48,z7,z0,z2,z122,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z323]),(0,[z7,z0,z4,z16,z5,z270,z6]),(0,[z7,z20,z0,z2,z4,z5,z6]),(0,[z7,z324,z0,z2,z4,z5,z6])],[(0,[z7,z0,z325,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z326,z5,z6]),(0,[z7,z51,z0,z96,z4,z5,z6]),(0,[z327,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z328,z5,z6]),(0,[z7,z0,z329,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z143,z6])],[(0,[z7,z330,z0,z2,z4,z5,z6]),(0,[z202,z7,z0,z96,z2,z5,z6]),(0,[z7,z0,z2,z4,z331,z5,z6]),(0,[z7,z332,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z333,z4,z5,z6])],[(0,[z7,z20,z0,z4,z123,z5,z6]),(0,[z334,z7,z0,z2,z4,z5,z6]),(0,[z7,z335,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z68,z6,z12])],[(0,[z7,z0,z2,z4,z30,z5,z6]),(0,[z214,z45,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z336,z4,z5,z6]),(0,[z82,z0,z2,z4,z5,z6,z323]),(0,[z337,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z338,z6]),(0,[z7,z0,z2,z339,z4,z5,z6])],[(0,[z340,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z341,z2,z4,z5,z6]),(0,[z7,z342,z0,z2,z4,z5,z6]),(0,[z7,z65,z0,z4,z16,z5,z6]),(0,[z145,z7,z142,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z143,z26]),(0,[z7,z0,z4,z16,z5,z37,z6]),(0,[z7,z343,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z344]),(0,[z7,z0,z2,z4,z240,z5,z6])],[(0,[z345,z7,z0,z2,z4,z5,z6]),(0,[z7,z77,z0,z4,z16,z5,z6])],[(0,[z7,z0,z2,z4,z5,z346,z6]),(0,[z7,z0,z347,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z348,z5,z6]),(0,[z281,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z28,z4,z5,z12]),(0,[z7,z0,z2,z4,z5,z349,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z350,z6]),(0,[z192,z7,z0,z3,z4,z5,z6]),(0,[z48,z7,z0,z80,z4,z5,z6]),(0,[z7,z0,z2,z4,z351,z5,z6]),(1,[z7,z0,z2,z4,z176,z6]),(0,[z7,z20,z0,z2,z4,z16,z6])],[(0,[z7,z0,z2,z4,z352,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z353]),(0,[z7,z0,z4,z16,z5,z276,z6]),(0,[z7,z0,z2,z4,z5,z6,z354]),(0,[z355,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z356,z5,z6]),(1,[z7,z0,z357,z2,z5,z6]),(0,[z202,z7,z51,z0,z2,z5,z6]),(0,[z358,z7,z2,z4,z5,z91,z6]),(0,[z7,z359,z0,z2,z4,z5,z6]),(0,[z7,z360,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z361,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z362,z6]),(0,[z7,z0,z363,z2,z4,z5,z6]),(0,[z7,z235,z0,z2,z4,z5,z6]),(0,[z7,z0,z364,z2,z4,z5,z6])],[(0,[z7,z365,z0,z2,z4,z5,z6]),(0,[z7,z366,z0,z4,z5,z91,z6]),(0,[z367,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z368,z6]),(0,[z7,z20,z0,z28,z4,z5,z6]),(0,[z7,z0,z39,z4,z16,z5,z6])],[(0,[z7,z0,z2,z2,z4,z5,z6]),(0,[z369,z7,z0,z2,z4,z5,z6]),(0,[z7,z370,z0,z2,z4,z5,z6]),(0,[z239,z7,z0,z2,z4,z5,z6]),(0,[z221,z7,z0,z2,z4,z5,z6])],[(0,[z41,z0,z95,z2,z4,z5,z6]),(0,[z371,z7,z0,z2,z4,z5,z6]),(0,[z372,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z373,z5,z6]),(0,[z7,z374,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z68,z5,z6])],[(0,[z375,z7,z0,z2,z4,z5,z6]),(0,[z7,z376,z0,z2,z4,z5,z6])],[(0,[z7,z20,z102,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z377,z6]),(0,[z7,z0,z2,z4,z123,z5,z6]),(0,[z7,z378,z0,z2,z4,z5,z6]),(0,[z7,z379,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z12,z26]),(0,[z7,z0,z2,z4,z5,z380,z6]),(0,[z72,z7,z0,z2,z4,z240,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z381,z6]),(0,[z7,z51,z65,z0,z4,z5,z6]),(0,[z7,z21,z0,z2,z4,z5,z26]),(0,[z382,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z10,z4,z5,z218])],[(0,[z124,z7,z65,z2,z4,z5,z6]),(0,[z124,z7,z20,z0,z4,z5,z6]),(0,[z145,z7,z2,z108,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z12]),(1,[z7,z0,z2,z10,z240,z6])],[(0,[z82,z50,z7,z0,z2,z4,z5]),(0,[z7,z0,z2,z136,z5,z6,z12]),(1,[z100,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z383,z4,z5,z6])],[(0,[z384,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z385,z4,z5,z6]),(0,[z7,z20,z0,z4,z5,z91,z6]),(0,[z7,z0,z2,z4,z5,z386,z6]),(0,[z7,z0,z387,z2,z4,z5,z6]),(1,[z7,z20,z0,z4,z36,z6]),(0,[z7,z0,z2,z4,z348,z5,z6]),(0,[z7,z0,z4,z16,z5,z250,z6])],[(0,[z17,z0,z2,z3,z4,z5,z6]),(0,[z202,z7,z0,z2,z240,z5,z6]),(0,[z358,z7,z0,z2,z4,z5,z6]),(0,[z50,z7,z0,z2,z4,z5,z58]),(0,[z7,z0,z2,z4,z5,z388,z6]),(0,[z7,z142,z0,z2,z240,z5,z6])],[(0,[z41,z0,z2,z122,z4,z5,z6]),(0,[z7,z0,z2,z389,z4,z5,z6]),(0,[z7,z390,z0,z2,z4,z5,z6]),(0,[z7,z0,z391,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z392,z6]),(1,[z7,z0,z93,z4,z5,z98])],[(0,[z202,z0,z2,z4,z5,z270,z6]),(1,[z7,z0,z2,z4,z5,z293])],[(1,[z7,z54,z2,z4,z215,z6]),(0,[z7,z0,z2,z28,z4,z5,z6])]],
   [[(0,[z7,z51,z0,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z393,z5,z6]),(0,[z7,z27,z0,z2,z4,z5,z6]),(0,[z145,z7,z0,z2,z394,z5,z6]),(0,[z7,z0,z2,z10,z240,z5,z6]),(0,[z7,z35,z0,z2,z4,z5,z140])],[(0,[z7,z0,z2,z10,z4,z91,z6]),(0,[z395,z7,z0,z2,z5,z91,z6]),(0,[z7,z0,z2,z396,z4,z5,z6]),(0,[z7,z0,z397,z4,z136,z5,z6]),(0,[z7,z0,z2,z4,z398,z5,z6]),(0,[z0,z2,z4,z5,z399,z55,z6]),(0,[z72,z7,z0,z2,z4,z250,z6]),(0,[z7,z0,z2,z4,z5,z400,z6])],[(0,[z7,z0,z2,z4,z5,z401,z6]),(0,[z7,z0,z2,z4,z402,z5,z6]),(0,[z7,z403,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z404,z5,z6]),(0,[z7,z0,z2,z405,z4,z5,z6]),(0,[z7,z0,z2,z4,z36,z6,z140])],[(0,[z7,z0,z2,z4,z406,z5,z6]),(0,[z7,z0,z2,z4,z407,z136,z6]),(0,[z7,z0,z4,z16,z5,z5,z6]),(0,[z408,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z15,z5,z6]),(0,[z7,z35,z0,z2,z4,z5,z143])],[(0,[z45,z7,z65,z2,z4,z5,z6]),(0,[z45,z7,z20,z0,z4,z5,z6]),(0,[z48,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z409,z5,z6]),(0,[z7,z0,z2,z4,z410,z5,z6])],[(0,[z202,z7,z0,z2,z123,z5,z6]),(0,[z7,z0,z411,z2,z4,z5,z6]),(1,[z7,z21,z2,z4,z5,z37]),(0,[z7,z412,z0,z2,z4,z5,z6]),(1,[z7,z0,z4,z5,z413,z6]),(0,[z7,z0,z2,z4,z5,z241,z6])],[(0,[z156,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z91,z6]),(0,[z7,z414,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z415,z6]),(0,[z7,z0,z39,z2,z4,z83,z6])]],
   [[(1,[z156,z7,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z416,z6]),(0,[z417,z7,z0,z2,z4,z5,z6]),(0,[z418,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z419,z6]),(0,[z7,z0,z2,z4,z420,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z200]),(1,[z7,z0,z4,z5,z141,z6])],[(1,[z162,z0,z2,z4,z87,z6]),(0,[z214,z7,z0,z2,z4,z55,z6]),(0,[z7,z0,z2,z4,z5,z421,z6]),(0,[z7,z0,z422,z2,z4,z5,z6]),(0,[z72,z7,z0,z2,z4,z5,z6])],[(0,[z423,z7,z0,z2,z4,z5,z6]),(0,[z7,z424,z0,z2,z4,z5,z6]),(0,[z7,z0,z49,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z425]),(0,[z7,z54,z0,z2,z4,z5,z6]),(1,[z177,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z5,z55,z6]),(0,[z50,z7,z0,z97,z4,z5,z6]),(1,[z72,z7,z20,z0,z4,z6])],[(0,[z426,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z427,z4,z5,z6]),(0,[z7,z0,z428,z2,z4,z5,z6]),(0,[z429,z7,z0,z2,z4,z5,z6])],[(0,[z430,z7,z0,z2,z4,z5,z6]),(0,[z7,z21,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z16,z5,z6]),(0,[z7,z0,z39,z2,z4,z276,z6]),(0,[z7,z0,z431,z2,z4,z5,z6])],[(0,[z7,z0,z1,z97,z4,z5,z6]),(1,[z7,z2,z4,z5,z432,z6]),(0,[z162,z7,z0,z203,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z433]),(0,[z214,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z26]),(0,[z7,z0,z2,z434,z4,z5,z6])],[(0,[z45,z102,z0,z2,z4,z5,z6]),(0,[z7,z0,z80,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z435]),(1,[z7,z0,z2,z4,z410,z6]),(0,[z7,z0,z2,z28,z5,z6,z12]),(0,[z100,z7,z2,z4,z5,z6,z12]),(0,[z7,z0,z2,z4,z436,z5,z6])],[(0,[z7,z437,z0,z2,z4,z5,z6]),(0,[z7,z438,z0,z2,z4,z5,z6]),(0,[z7,z51,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z439,z6]),(0,[z440,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z441,z6])]],
   [[(0,[z41,z7,z0,z2,z4,z5,z6]),(0,[z202,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z87,z5,z6]),(0,[z138,z7,z0,z2,z4,z5,z270]),(0,[z7,z21,z0,z2,z28,z4,z5]),(0,[z7,z142,z20,z0,z4,z5,z6])],[(0,[z7,z0,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z442,z6]),(0,[z7,z0,z443,z2,z4,z5,z6]),(0,[z177,z0,z2,z4,z5,z55,z6])],[(1,[z7,z0,z444,z4,z5,z6]),(0,[z445,z7,z0,z4,z16,z5,z6]),(1,[z7,z173,z0,z4,z5,z6])],[(1,[z7,z446,z0,z2,z4,z6]),(0,[z7,z0,z2,z4,z447,z5,z6]),(0,[z7,z0,z448,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z449,z6])],[(0,[z450,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z5,z302,z6]),(0,[z451,z7,z0,z2,z4,z5,z6]),(0,[z452,z7,z0,z2,z4,z5,z6]),(0,[z453,z7,z0,z2,z4,z5,z6]),(0,[z7,z454,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z2,z4,z83,z6]),(0,[z7,z0,z2,z455,z4,z5,z6]),(0,[z7,z456,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z457])],[(1,[z7,z0,z458,z2,z4,z6]),(0,[z7,z0,z2,z4,z5,z459,z6]),(0,[z24,z7,z0,z2,z240,z5,z6]),(0,[z7,z2,z108,z4,z136,z5,z6]),(0,[z460,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z23,z6]),(0,[z7,z461,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z462,z6]),(0,[z17,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z55,z6]),(0,[z7,z0,z187,z2,z4,z5,z6]),(0,[z50,z7,z0,z2,z4,z5,z98])],[(0,[z124,z7,z0,z53,z4,z5,z6]),(0,[z24,z7,z0,z2,z4,z5,z248]),(0,[z463,z7,z0,z2,z4,z5,z6])]],
   [[(1,[z7,z161,z0,z2,z4,z5]),(0,[z72,z7,z0,z2,z5,z6,z12])],[(0,[z7,z129,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z464,z4,z5,z6]),(0,[z82,z7,z0,z75,z4,z5,z6]),(0,[z465,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z466,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z467,z6]),(0,[z7,z0,z4,z468,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z469,z6])],[(1,[z17,z0,z3,z4,z5,z6]),(0,[z7,z0,z357,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z470,z6]),(0,[z471,z7,z0,z2,z4,z5,z6]),(0,[z72,z7,z0,z2,z5,z250,z6])],[(0,[z472,z7,z0,z2,z4,z5,z6]),(0,[z473,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z474,z5,z6]),(1,[z7,z0,z475,z2,z4,z5]),(0,[z7,z0,z2,z4,z410,z109,z6]),(0,[z7,z0,z4,z16,z5,z98,z6]),(0,[z7,z0,z2,z4,z83,z6,z140])],[(0,[z476,z7,z0,z2,z4,z136,z6]),(1,[z0,z2,z4,z5,z399,z6]),(0,[z40,z7,z20,z0,z4,z5,z6]),(0,[z7,z477,z0,z2,z4,z5,z6])],[(0,[z48,z7,z0,z4,z16,z5,z6]),(0,[z124,z7,z53,z2,z4,z5,z6]),(0,[z478,z7,z0,z2,z4,z5,z6]),(0,[z7,z2,z4,z215,z5,z55,z6]),(0,[z7,z0,z2,z4,z34,z5,z6]),(0,[z7,z0,z2,z5,z143,z6,z12])],[(0,[z479,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z480]),(0,[z7,z0,z39,z2,z4,z5,z6])],[(0,[z481,z7,z0,z2,z4,z5,z6]),(0,[z0,z2,z122,z4,z5,z270,z6]),(0,[z162,z7,z0,z211,z4,z5,z6]),(0,[z7,z0,z2,z482,z4,z5,z6]),(0,[z7,z0,z4,z5,z483,z6,z140])]],
   [[(0,[z7,z102,z0,z4,z16,z5,z6]),(1,[z82,z0,z2,z4,z5,z323]),(0,[z7,z20,z0,z4,z109,z5,z6]),(0,[z7,z0,z2,z4,z484,z5,z6]),(0,[z7,z0,z93,z4,z5,z98,z6]),(0,[z7,z0,z2,z4,z5,z6,z485]),(0,[z7,z0,z2,z4,z5,z486,z6])],[(0,[z7,z0,z111,z2,z4,z5,z6]),(0,[z7,z0,z458,z2,z4,z5,z6]),(0,[z7,z0,z2,z487,z4,z5,z6]),(0,[z72,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z291,z6])],[(0,[z488,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z489,z5,z6]),(0,[z7,z44,z0,z4,z5,z250,z6])],[(0,[z7,z0,z2,z4,z5,z490,z6]),(0,[z7,z366,z0,z2,z4,z5,z6]),(0,[z7,z491,z0,z2,z4,z5,z6]),(0,[z7,z51,z0,z2,z97,z5,z6]),(0,[z7,z0,z96,z97,z4,z5,z6]),(0,[z429,z7,z0,z4,z16,z5,z6])],[(0,[z7,z0,z492,z2,z4,z5,z6]),(0,[z7,z142,z21,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z493,z5,z6]),(0,[z7,z0,z4,z5,z291,z250,z6]),(0,[z7,z494,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z495,z5,z6]),(0,[z496,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z497,z6,z58]),(0,[z7,z498,z0,z2,z4,z5,z6]),(0,[z7,z0,z499,z2,z4,z5,z6])],[(0,[z7,z365,z0,z2,z3,z5,z6]),(0,[z7,z446,z0,z2,z4,z5,z6]),(0,[z7,z0,z4,z123,z16,z5,z6]),(0,[z500,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z2,z4,z5,z248]),(0,[z145,z7,z0,z4,z16,z5,z6]),(1,[z7,z20,z0,z4,z276,z6]),(0,[z7,z0,z39,z2,z4,z16,z6])],[(0,[z41,z0,z2,z4,z87,z5,z6]),(1,[z7,z365,z0,z2,z5,z6]),(0,[z7,z20,z0,z2,z4,z215,z6])]],
   [[(0,[z7,z0,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z432,z91,z6]),(0,[z162,z7,z0,z4,z16,z5,z6]),(0,[z82,z7,z0,z2,z4,z5,z270]),(0,[z501,z7,z0,z2,z4,z5,z6]),(0,[z502,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z83,z5,z12])],[(0,[z45,z7,z53,z2,z4,z5,z6]),(0,[z7,z0,z503,z2,z4,z5,z6]),(0,[z24,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z407,z5,z6]),(0,[z7,z0,z475,z2,z4,z5,z6]),(0,[z7,z191,z0,z2,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z140]),(0,[z7,z0,z2,z4,z5,z6,z504])],[(0,[z7,z0,z2,z4,z5,z505,z6]),(0,[z7,z0,z2,z4,z5,z506,z6]),(0,[z7,z0,z2,z4,z5,z507,z6]),(0,[z145,z7,z0,z2,z28,z4,z5])],[(0,[z508,z7,z0,z2,z4,z5,z6]),(0,[z509,z7,z0,z2,z4,z5,z6]),(0,[z7,z510,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z511,z5,z6])],[(0,[z7,z512,z0,z2,z4,z5,z6]),(1,[z7,z0,z397,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z513,z6]),(0,[z7,z0,z2,z4,z109,z5,z6]),(0,[z7,z0,z514,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z83,z5,z6]),(0,[z7,z0,z2,z4,z5,z515,z6])],[(1,[z7,z0,z170,z4,z5,z6]),(0,[z7,z0,z2,z4,z516,z5,z6]),(1,[z7,z0,z499,z4,z5,z6])],[(0,[z214,z41,z7,z2,z4,z5,z6]),(0,[z7,z0,z517,z2,z4,z5,z6]),(0,[z7,z0,z53,z1,z4,z5,z6]),(0,[z33,z0,z2,z4,z136,z5,z6]),(0,[z7,z0,z518,z2,z4,z5,z6]),(0,[z7,z519,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z520,z4,z5,z6]),(0,[z7,z142,z0,z2,z28,z5,z6])],[(0,[z7,z0,z2,z4,z468,z5,z6]),(0,[z7,z0,z2,z4,z521,z5,z6]),(0,[z7,z0,z2,z4,z5,z432,z6]),(0,[z82,z7,z0,z2,z4,z5,z6]),(0,[z138,z7,z0,z4,z16,z5,z6])]],
   [[(0,[z72,z7,z0,z2,z4,z87,z6]),(0,[z7,z65,z0,z97,z4,z5,z6]),(0,[z7,z0,z2,z4,z522,z5,z6]),(0,[z523,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z524,z6])],[(0,[z7,z0,z2,z4,z5,z6,z525]),(0,[z7,z0,z2,z4,z5,z6,z526]),(0,[z7,z527,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z528,z6])],[(0,[z7,z0,z2,z4,z5,z144,z6]),(0,[z7,z0,z2,z4,z5,z6,z529]),(0,[z7,z530,z0,z2,z4,z5,z6]),(0,[z531,z7,z0,z2,z4,z5,z6])],[(0,[z41,z7,z0,z444,z4,z5,z6]),(0,[z7,z0,z2,z4,z532,z5,z6]),(0,[z7,z533,z0,z2,z4,z5,z6]),(0,[z7,z534,z0,z2,z4,z5,z6]),(0,[z7,z535,z0,z2,z4,z5,z6])],[(0,[z7,z0,z536,z2,z4,z5,z6]),(0,[z7,z537,z0,z2,z4,z5,z6])],[(0,[z45,z7,z2,z4,z215,z5,z6]),(0,[z48,z0,z2,z122,z4,z5,z6]),(0,[z7,z0,z538,z2,z4,z5,z6]),(0,[z72,z7,z0,z2,z4,z83,z6])],[(0,[z42,z7,z0,z2,z4,z5,z6])],[(0,[z7,z539,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z540,z6]),(0,[z7,z0,z2,z4,z91,z55,z6]),(0,[z7,z0,z541,z2,z4,z5,z6]),(0,[z7,z2,z108,z4,z5,z37,z6]),(0,[z7,z21,z0,z2,z4,z5,z6]),(0,[z542,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z543,z2,z4,z5,z6])]],
   [[(0,[z544,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z545,z4,z5,z6]),(0,[z546,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z547,z6]),(0,[z548,z7,z0,z2,z4,z5,z6]),(1,[z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z83,z5,z6])],[(0,[z192,z17,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z549,z5,z6]),(0,[z138,z7,z0,z2,z4,z5,z323]),(0,[z7,z0,z2,z4,z550,z5,z6]),(0,[z7,z0,z2,z4,z5,z551,z6])],[(0,[z17,z7,z0,z1,z4,z5,z6]),(0,[z7,z0,z2,z552,z4,z5,z6]),(0,[z7,z161,z0,z2,z4,z5,z6]),(0,[z231,z7,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z2,z10,z4,z6])],[(0,[z7,z0,z553,z2,z4,z5,z6]),(0,[z554,z7,z0,z2,z4,z5,z6]),(0,[z7,z555,z0,z2,z4,z5,z6]),(0,[z50,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z10,z4,z16,z5,z6])],[(0,[z7,z0,z2,z4,z5,z556,z6]),(0,[z7,z0,z2,z557,z4,z5,z6]),(0,[z72,z7,z54,z0,z2,z4,z6]),(0,[z7,z0,z2,z558,z4,z5,z6]),(0,[z7,z0,z10,z4,z245,z5,z6])],[(0,[z445,z7,z0,z2,z4,z5,z6]),(0,[z48,z7,z0,z2,z4,z258,z6]),(1,[z7,z0,z2,z4,z407,z6]),(0,[z7,z0,z559,z2,z4,z5,z6]),(0,[z7,z560,z0,z2,z4,z5,z6]),(1,[z7,z142,z0,z2,z5,z143]),(1,[z7,z0,z2,z5,z241,z6])],[(0,[z7,z0,z2,z4,z5,z6,z561]),(0,[z7,z0,z2,z4,z5,z562,z6]),(0,[z7,z0,z563,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z564,z6])],[(0,[z7,z0,z2,z5,z513,z55,z6]),(0,[z7,z0,z2,z4,z565,z5,z6]),(0,[z7,z0,z2,z4,z5,z293,z6]),(1,[z7,z0,z4,z5,z483,z6]),(0,[z7,z0,z499,z4,z5,z36,z6])]],
   [[(0,[z41,z7,z0,z297,z4,z5,z6]),(0,[z566,z7,z0,z2,z4,z5,z6]),(1,[z7,z20,z0,z4,z16,z6]),(0,[z7,z20,z0,z4,z5,z38,z6]),(1,[z7,z2,z4,z5,z6,z11]),(0,[z7,z173,z0,z4,z5,z6,z12])],[(0,[z7,z0,z2,z4,z567,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z568]),(0,[z7,z0,z2,z569,z4,z5,z6]),(0,[z7,z2,z4,z5,z37,z6,z26]),(0,[z7,z0,z2,z4,z5,z143,z37]),(0,[z7,z0,z2,z570,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z571,z6]),(1,[z202,z0,z2,z123,z5,z6]),(0,[z138,z7,z0,z93,z2,z4,z5]),(0,[z118,z7,z0,z2,z5,z55,z6]),(0,[z7,z0,z2,z4,z34,z5,z55]),(0,[z7,z0,z4,z16,z215,z5,z6]),(0,[z0,z2,z4,z5,z6,z200,z12]),(0,[z7,z572,z0,z2,z4,z5,z6])],[(0,[z573,z7,z0,z2,z4,z5,z6]),(1,[z395,z7,z0,z2,z5,z6]),(0,[z7,z0,z2,z4,z5,z574,z6]),(0,[z7,z20,z0,z97,z4,z5,z6]),(0,[z7,z0,z4,z16,z256,z5,z6]),(0,[z7,z0,z93,z4,z16,z5,z6])],[(0,[z7,z0,z575,z2,z4,z5,z6])],[(1,[z7,z51,z0,z109,z5,z6]),(0,[z7,z20,z0,z4,z5,z36,z6]),(0,[z7,z0,z576,z2,z4,z5,z6])],[(0,[z45,z7,z95,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z215,z91,z6]),(1,[z7,z0,z2,z28,z5,z12]),(0,[z577,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z458,z2,z3,z4,z6]),(0,[z82,z7,z0,z4,z16,z5,z6]),(0,[z24,z7,z2,z4,z5,z37,z6]),(0,[z0,z2,z4,z181,z136,z5,z6]),(1,[z118,z7,z0,z2,z5,z6]),(0,[z7,z51,z0,z4,z109,z5,z6])]],
   [[(0,[z192,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z578,z4,z5,z6]),(0,[z7,z0,z4,z60,z5,z91,z6]),(0,[z579,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z97,z4,z16,z5,z6])],[(0,[z7,z580,z0,z2,z4,z5,z6]),(1,[z7,z0,z47,z4,z5,z6]),(0,[z124,z7,z0,z31,z4,z5,z6]),(1,[z476,z7,z0,z2,z4,z6]),(0,[z7,z54,z0,z2,z4,z215,z6]),(0,[z204,z7,z20,z0,z4,z5,z6])],[(0,[z41,z45,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z136,z5,z6]),(0,[z7,z0,z2,z154,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z581,z6]),(1,[z7,z169,z0,z4,z5,z6])],[(0,[z7,z102,z0,z2,z4,z5,z6]),(0,[z7,z0,z582,z2,z4,z5,z6]),(0,[z72,z48,z7,z0,z2,z5,z6]),(1,[z7,z0,z4,z60,z5,z6]),(0,[z7,z142,z0,z2,z108,z5,z6]),(0,[z7,z0,z4,z5,z98,z6,z58]),(1,[z7,z44,z0,z4,z5,z6]),(0,[z7,z0,z2,z10,z4,z36,z6])],[(0,[z7,z446,z0,z2,z3,z4,z6]),(0,[z7,z0,z2,z4,z5,z6,z583]),(0,[z584,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z585])],[(0,[z7,z0,z357,z2,z3,z5,z6])],[(0,[z7,z0,z122,z4,z16,z5,z6]),(0,[z42,z7,z0,z4,z16,z5,z6]),(0,[z7,z77,z0,z2,z240,z5,z6]),(0,[z7,z0,z475,z2,z4,z5,z55]),(0,[z7,z0,z2,z4,z5,z6,z586]),(0,[z7,z0,z2,z4,z5,z413,z6])],[(0,[z7,z0,z2,z4,z87,z215,z6]),(0,[z124,z7,z51,z0,z4,z5,z6]),(0,[z7,z0,z2,z587,z4,z5,z6]),(1,[z7,z0,z165,z4,z5,z6]),(0,[z7,z0,z165,z2,z4,z5,z6]),(0,[z7,z0,z2,z97,z4,z5,z6]),(0,[z588,z7,z0,z2,z4,z5,z6])]],
   [[(1,[z7,z0,z2,z4,z144,z6]),(0,[z82,z138,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z394,z4,z5,z6]),(0,[z7,z0,z589,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z590]),(0,[z7,z0,z2,z4,z5,z141,z6])],[(0,[z591,z7,z0,z2,z4,z5,z6]),(0,[z82,z7,z0,z2,z4,z5,z323]),(0,[z145,z7,z0,z2,z4,z5,z6]),(0,[z592,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z36,z6]),(0,[z593,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z18,z2,z4,z5,z6]),(0,[z7,z594,z0,z2,z4,z5,z6]),(0,[z595,z7,z0,z2,z4,z5,z6]),(1,[z192,z0,z1,z4,z5,z6]),(0,[z7,z596,z0,z2,z4,z5,z6]),(0,[z7,z0,z597,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z598,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z599]),(0,[z7,z0,z2,z4,z5,z6,z600]),(0,[z214,z7,z54,z2,z4,z5,z6]),(0,[z7,z0,z601,z2,z4,z5,z6])],[(0,[z162,z7,z0,z2,z4,z5,z6]),(0,[z602,z7,z0,z2,z4,z5,z6]),(0,[z145,z7,z21,z2,z4,z5,z6])],[(0,[z7,z0,z603,z2,z4,z5,z6]),(0,[z7,z0,z2,z604,z4,z5,z6]),(0,[z7,z0,z605,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z606,z5,z6]),(0,[z7,z0,z2,z4,z5,z607,z6])],[(0,[z608,z7,z0,z2,z4,z5,z6]),(0,[z609,z7,z0,z2,z4,z5,z6]),(0,[z145,z7,z0,z2,z4,z5,z26]),(0,[z7,z610,z0,z2,z4,z5,z6]),(0,[z7,z0,z611,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z136,z5,z6]),(0,[z214,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z4,z16,z5,z6,z58]),(0,[z7,z0,z2,z4,z5,z249,z6]),(0,[z7,z0,z2,z4,z5,z497,z6]),(0,[z7,z0,z2,z4,z5,z6,z612])],[(0,[z613,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z196,z2,z4,z5,z6]),(0,[z72,z7,z20,z0,z2,z4,z6])]],
   [[(0,[z7,z0,z614,z2,z4,z5,z6]),(0,[z251,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z615,z6]),(0,[z7,z0,z2,z4,z83,z5,z140])],[(0,[z41,z7,z65,z2,z4,z5,z6]),(0,[z202,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z616,z5,z6]),(0,[z7,z0,z2,z4,z617,z5,z6]),(0,[z72,z214,z7,z0,z2,z4,z6]),(0,[z7,z20,z54,z0,z4,z5,z6]),(0,[z253,z7,z20,z0,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z316,z6]),(0,[z7,z142,z0,z4,z16,z5,z6]),(0,[z50,z7,z0,z4,z5,z6,z58]),(0,[z7,z0,z2,z4,z618,z5,z6])],[(0,[z7,z0,z2,z444,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z619,z6]),(0,[z138,z7,z0,z2,z4,z5,z6]),(0,[z82,z7,z0,z93,z2,z4,z5])],[(0,[z7,z0,z2,z620,z4,z5,z6]),(0,[z7,z0,z2,z4,z621,z5,z6]),(1,[z7,z0,z2,z394,z5,z6]),(0,[z622,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z1,z4,z5,z6,z58]),(0,[z7,z623,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z5,z302,z91,z6]),(0,[z7,z54,z0,z2,z10,z4,z6]),(0,[z7,z0,z624,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z83,z5,z143]),(0,[z7,z625,z0,z2,z4,z5,z6])],[(0,[z42,z7,z0,z2,z4,z87,z6]),(0,[z7,z0,z626,z2,z4,z5,z6]),(0,[z7,z0,z39,z2,z4,z215,z6]),(0,[z263,z7,z20,z0,z4,z5,z6])],[(0,[z162,z7,z20,z0,z2,z4,z6]),(0,[z7,z0,z2,z4,z5,z6,z627]),(0,[z628,z7,z0,z2,z4,z5,z6]),(0,[z24,z145,z7,z2,z4,z5,z6]),(0,[z629,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z4,z16,z5,z143,z6]),(0,[z630,z7,z0,z2,z4,z5,z6])],[(0,[z7,z0,z93,z3,z4,z5,z6]),(0,[z82,z0,z2,z122,z4,z5,z6]),(1,[z33,z0,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z631,z6]),(0,[z7,z0,z2,z154,z4,z136,z5]),(0,[z7,z35,z0,z2,z4,z36,z6])],[(0,[z7,z0,z2,z4,z5,z6,z632]),(0,[z7,z0,z2,z4,z633,z5,z6]),(0,[z7,z0,z2,z4,z634,z5,z6]),(0,[z7,z0,z2,z4,z5,z635,z6])],[(0,[z7,z0,z4,z16,z240,z5,z6]),(1,[z72,z7,z0,z2,z250,z6])],[(0,[z7,z0,z2,z4,z5,z636,z6]),(1,[z7,z0,z2,z5,z513,z6]),(0,[z7,z0,z637,z2,z4,z5,z6]),(0,[z7,z638,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z639,z5,z6]),(0,[z640,z7,z0,z2,z4,z5,z6]),(0,[z641,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z642]),(0,[z24,z7,z0,z2,z108,z5,z6]),(1,[z7,z20,z0,z4,z83,z6]),(0,[z584,z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z290])],[(0,[z7,z142,z0,z2,z136,z5,z6]),(1,[z214,z7,z2,z4,z55,z6]),(0,[z7,z0,z2,z4,z643,z5,z6]),(1,[z7,z0,z310,z4,z5,z6])],[(0,[z7,z0,z2,z644,z4,z5,z6]),(1,[z7,z0,z203,z4,z5,z6]),(0,[z7,z0,z2,z645,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z646,z6]),(0,[z7,z0,z647,z2,z4,z5,z6]),(0,[z7,z0,z2,z28,z4,z5,z143])],[(0,[z202,z7,z0,z2,z122,z5,z6]),(0,[z7,z20,z0,z4,z5,z6,z323]),(0,[z7,z20,z0,z4,z5,z270,z6]),(0,[z7,z0,z2,z4,z648,z5,z6]),(0,[z7,z0,z2,z605,z4,z5,z6])]],
   [[(0,[z649,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z37,z12]),(0,[z7,z0,z97,z4,z109,z5,z6]),(0,[z7,z0,z2,z4,z5,z650,z6]),(0,[z72,z7,z0,z2,z10,z5,z6]),(0,[z7,z29,z0,z2,z5,z36,z6])],[(0,[z7,z0,z2,z4,z5,z399,z6]),(0,[z7,z0,z2,z4,z5,z6,z651]),(0,[z7,z374,z0,z2,z4,z5,z6])],[(0,[z102,z0,z95,z2,z4,z5,z6]),(0,[z7,z0,z2,z652,z4,z5,z6]),(0,[z653,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z654,z4,z5,z6]),(0,[z162,z0,z2,z4,z87,z5,z6]),(0,[z655,z7,z0,z2,z4,z5,z6]),(0,[z7,z656,z0,z2,z4,z5,z6]),(0,[z7,z0,z657,z2,z4,z5,z6])],[(0,[z7,z0,z3,z97,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z658]),(0,[z659,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z178,z6,z12])],[(0,[z192,z7,z0,z1,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z660,z6]),(0,[z42,z162,z0,z2,z4,z5,z6]),(1,[z42,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z4,z5,z661,z6]),(0,[z7,z0,z49,z4,z136,z5,z6]),(0,[z7,z20,z0,z4,z5,z37,z6]),(0,[z7,z35,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z662])],[(0,[z124,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z196,z2,z4,z136,z5]),(0,[z7,z0,z108,z4,z16,z5,z6]),(0,[z7,z35,z0,z2,z4,z5,z36])],[(0,[z7,z0,z2,z4,z5,z663,z6]),(0,[z7,z0,z2,z4,z5,z6,z664]),(0,[z7,z0,z93,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z665,z6])],[(0,[z7,z0,z2,z4,z666,z5,z6]),(1,[z7,z366,z0,z4,z5,z6]),(0,[z395,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z4,z409,z5,z55,z6]),(0,[z7,z169,z0,z4,z5,z6,z140])]],
   [[(0,[z667,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z668,z4,z5,z6]),(0,[z7,z20,z0,z2,z4,z55,z6]),(0,[z7,z20,z0,z4,z5,z276,z6]),(0,[z7,z0,z39,z2,z10,z4,z6]),(0,[z7,z0,z669,z2,z4,z5,z6])],[(0,[z7,z0,z670,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z671,z5,z6]),(0,[z72,z7,z77,z0,z2,z5,z6]),(1,[z145,z7,z2,z4,z5,z26]),(0,[z7,z0,z2,z672,z4,z5,z6])],[(0,[z7,z673,z0,z2,z4,z5,z6]),(0,[z674,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z675,z5,z6])],[(0,[z7,z0,z2,z4,z5,z6,z676]),(0,[z7,z0,z2,z4,z5,z270,z6]),(0,[z7,z0,z2,z4,z5,z6,z323]),(0,[z7,z0,z4,z648,z16,z5,z6])],[(0,[z677,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z678,z2,z4,z5,z6]),(0,[z7,z0,z2,z397,z4,z5,z6]),(0,[z7,z20,z20,z0,z4,z5,z6]),(1,[z7,z0,z2,z4,z497,z6]),(0,[z7,z142,z0,z2,z4,z5,z12])],[(0,[z679,z7,z0,z2,z4,z5,z6]),(0,[z680,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z681]),(0,[z7,z0,z2,z4,z4,z5,z6]),(0,[z7,z0,z2,z4,z402,z5,z91]),(0,[z7,z0,z2,z170,z4,z5,z6]),(0,[z7,z0,z75,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z270,z6,z323]),(0,[z7,z0,z310,z10,z4,z5,z6]),(0,[z682,z7,z0,z2,z4,z5,z6])],[(0,[z72,z7,z142,z0,z2,z5,z6]),(0,[z7,z0,z2,z10,z4,z240,z6])],[(1,[z7,z20,z0,z4,z215,z6]),(0,[z145,z7,z0,z2,z99,z5,z6]),(0,[z7,z0,z2,z4,z5,z683,z6]),(0,[z7,z0,z2,z4,z5,z684,z6])]],
   [[(1,[z358,z7,z2,z4,z5,z6]),(1,[z7,z0,z211,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z37,z6]),(0,[z7,z20,z0,z4,z5,z6,z12])],[(0,[z45,z7,z0,z2,z4,z5,z6]),(1,[z124,z7,z53,z4,z5,z6]),(0,[z7,z0,z685,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z686,z6]),(0,[z7,z343,z20,z0,z4,z5,z6]),(0,[z7,z0,z4,z5,z36,z413,z6])],[(0,[z7,z0,z2,z4,z687,z5,z6]),(0,[z162,z7,z0,z2,z4,z87,z6]),(1,[z7,z0,z4,z409,z5,z6]),(0,[z7,z20,z0,z4,z5,z250,z6]),(0,[z7,z0,z2,z688,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z689,z6])],[(0,[z7,z0,z4,z16,z5,z91,z6]),(0,[z7,z20,z0,z10,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z276,z6])],[(0,[z41,z7,z53,z2,z4,z5,z6]),(0,[z48,z7,z0,z2,z240,z5,z6]),(0,[z7,z0,z2,z4,z690,z5,z6])],[(1,[z7,z0,z2,z4,z402,z5]),(0,[z7,z0,z53,z2,z4,z5,z6]),(0,[z24,z7,z0,z2,z136,z5,z6]),(0,[z7,z77,z2,z108,z4,z5,z6]),(0,[z7,z0,z691,z2,z4,z5,z6]),(0,[z7,z51,z0,z4,z5,z98,z6])],[(0,[z41,z7,z102,z2,z4,z5,z6]),(0,[z7,z0,z2,z692,z4,z5,z6]),(0,[z7,z65,z0,z53,z4,z5,z6]),(0,[z7,z0,z2,z4,z693,z5,z6]),(0,[z7,z0,z96,z2,z109,z5,z6])]],
   [[(0,[z7,z0,z31,z4,z16,z5,z6]),(0,[z7,z35,z21,z0,z2,z4,z5]),(0,[z7,z0,z2,z10,z4,z250,z6]),(0,[z7,z0,z694,z2,z4,z5,z6])],[(0,[z695,z7,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z31,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z696,z6]),(0,[z7,z20,z77,z0,z4,z5,z6]),(0,[z214,z7,z0,z2,z4,z5,z6]),(1,[z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z4,z16,z16,z5,z6])],[(0,[z202,z0,z2,z4,z123,z5,z6]),(0,[z72,z7,z0,z2,z4,z91,z6]),(0,[z7,z53,z2,z31,z4,z5,z6]),(0,[z7,z20,z0,z4,z5,z5,z6]),(1,[z7,z0,z4,z245,z5,z6])],[(0,[z697,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z698,z4,z5,z6]),(1,[z50,z7,z0,z4,z5,z58])],[(0,[z202,z7,z0,z2,z4,z5,z6]),(0,[z42,z7,z20,z0,z2,z4,z6]),(0,[z7,z0,z2,z4,z5,z6,z699]),(0,[z50,z7,z0,z4,z16,z5,z6]),(0,[z7,z142,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z12]),(0,[z7,z700,z0,z2,z4,z5,z6])],[(0,[z7,z0,z4,z16,z87,z5,z6]),(0,[z124,z7,z0,z4,z16,z5,z6]),(0,[z476,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z701])],[(0,[z702,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z703,z6]),(0,[z7,z0,z2,z4,z125,z5,z6]),(0,[z214,z7,z2,z4,z5,z55,z6]),(0,[z704,z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z250,z6]),(1,[z7,z29,z0,z2,z5,z6])],[(0,[z7,z0,z1,z4,z16,z5,z6]),(0,[z48,z7,z0,z2,z123,z5,z6]),(0,[z42,z0,z2,z4,z5,z91,z6]),(0,[z7,z0,z705,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z6,z706]),(0,[z7,z0,z2,z4,z5,z483,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z446,z0,z4,z6,z58]),(0,[z7,z0,z4,z707,z5,z6]),(0,[z7,z0,z475,z4,z16,z5])],[(0,[z42,z0,z2,z4,z91,z6]),(0,[z7,z0,z4,z708,z55,z6]),(0,[z100,z7,z2,z4,z83,z5])],[(0,[z7,z0,z2,z4,z5,z709]),(0,[z20,z0,z4,z181,z5,z6]),(0,[z7,z35,z0,z499,z4,z36])],[(0,[z177,z0,z39,z2,z4,z6]),(0,[z542,z7,z20,z0,z4,z6])],[(0,[z7,z0,z2,z5,z710,z6]),(0,[z711,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z5,z218])],[(0,[z41,z52,z2,z4,z5,z6]),(0,[z7,z0,z203,z4,z5,z6]),(0,[z214,z7,z172,z2,z4,z6])],[(0,[z7,z0,z4,z5,z712,z6])],[(0,[z7,z2,z713,z136,z5,z6]),(0,[z7,z0,z2,z5,z714,z6])],[(0,[z7,z0,z715,z4,z5,z6]),(0,[z7,z0,z4,z5,z716,z6]),(0,[z7,z0,z2,z28,z178,z12])],[(0,[z7,z0,z2,z4,z83,z381]),(0,[z7,z0,z2,z4,z717,z6]),(0,[z7,z20,z0,z4,z213,z6]),(0,[z7,z718,z0,z2,z4,z6]),(0,[z221,z20,z0,z4,z5,z6]),(0,[z7,z0,z2,z28,z5,z719]),(0,[z7,z0,z720,z4,z178,z6])],[(0,[z7,z721,z0,z2,z5,z6]),(0,[z7,z35,z0,z2,z4,z722])],[(0,[z7,z0,z2,z4,z723,z6]),(0,[z124,z7,z53,z4,z125,z6]),(0,[z24,z7,z2,z136,z5,z6]),(0,[z7,z374,z0,z4,z5,z38])],[(0,[z72,z7,z0,z291,z250,z6])],[(0,[z7,z64,z2,z4,z5,z6]),(0,[z7,z724,z2,z4,z5,z6])],[(0,[z0,z2,z4,z181,z5,z6]),(0,[z7,z366,z0,z4,z5,z6]),(0,[z42,z7,z366,z0,z4,z6]),(0,[z7,z0,z4,z16,z5,z25]),(0,[z725,z20,z0,z4,z5,z6]),(0,[z7,z0,z310,z10,z240,z6])],[(0,[z0,z2,z122,z5,z6,z583]),(0,[z7,z0,z4,z726,z5,z6])]],
   [[(0,[z7,z0,z727,z4,z5,z6]),(0,[z24,z7,z2,z154,z136,z5]),(0,[z145,z7,z2,z78,z4,z5]),(0,[z263,z7,z0,z348,z5,z6]),(0,[z7,z20,z0,z4,z83,z285])],[(0,[z0,z728,z3,z4,z5,z6]),(0,[z7,z729,z2,z4,z5,z6]),(0,[z100,z7,z2,z240,z5,z6])],[(0,[z7,z0,z2,z730,z5,z6]),(0,[z156,z7,z51,z0,z4,z5]),(0,[z7,z0,z2,z4,z6,z731]),(0,[z7,z0,z2,z4,z5,z732])],[(0,[z358,z42,z2,z4,z91,z6]),(0,[z7,z0,z310,z4,z5,z293])],[(0,[z7,z0,z2,z4,z733,z6])],[(0,[z7,z35,z0,z2,z5,z241])],[(0,[z7,z0,z357,z16,z5,z6]),(0,[z7,z0,z2,z4,z734,z6])],[(0,[z7,z0,z211,z4,z5,z6]),(0,[z7,z446,z0,z93,z4,z6]),(0,[z221,z0,z2,z28,z5,z12])],[(0,[z7,z0,z3,z4,z9,z6]),(0,[z0,z2,z4,z5,z735,z323]),(0,[z7,z0,z2,z4,z5,z736]),(0,[z7,z0,z2,z737,z5,z6])],[(0,[z7,z0,z297,z4,z30,z6]),(0,[z7,z20,z0,z4,z86,z6]),(0,[z7,z0,z4,z409,z5,z6]),(0,[z124,z7,z53,z4,z176,z6])],[(0,[z738,z7,z0,z2,z4,z6]),(0,[z7,z0,z31,z4,z125,z6]),(0,[z7,z0,z2,z4,z739,z6])],[(0,[z192,z0,z4,z256,z5,z6]),(0,[z7,z20,z0,z4,z266,z6]),(0,[z118,z7,z20,z0,z55,z6]),(0,[z7,z20,z0,z4,z23,z6])],[(0,[z100,z2,z4,z5,z6,z200])],[(0,[z7,z0,z740,z4,z5,z6]),(0,[z7,z0,z2,z741,z5,z6]),(0,[z7,z0,z742,z4,z5,z6]),(0,[z177,z0,z2,z5,z513,z6])],[(0,[z7,z53,z444,z4,z5,z6]),(0,[z7,z0,z4,z743,z5,z6]),(0,[z7,z0,z2,z5,z744,z6]),(0,[z7,z0,z2,z745,z5,z6]),(0,[z7,z20,z0,z4,z326,z6]),(0,[z7,z0,z2,z10,z133,z6])],[(0,[z7,z0,z2,z4,z128,z6]),(0,[z162,z0,z203,z4,z87,z6]),(0,[z118,z7,z20,z0,z2,z6])]],
   [[(0,[z7,z0,z4,z16,z5,z6]),(0,[z7,z0,z746,z4,z5,z6]),(0,[z0,z728,z2,z4,z5,z6]),(0,[z7,z747,z0,z4,z5,z6]),(0,[z7,z0,z47,z4,z258,z6]),(0,[z7,z0,z2,z154,z99,z5]),(0,[z7,z0,z748,z4,z5,z6]),(0,[z7,z0,z93,z4,z5,z38])],[],[(0,[z7,z0,z2,z4,z749,z6]),(0,[z7,z0,z4,z750,z5,z6]),(0,[z177,z2,z4,z215,z5,z6]),(0,[z145,z7,z2,z4,z511,z5]),(0,[z7,z0,z2,z10,z241,z6])],[],[(0,[z7,z0,z2,z240,z144,z6])],[(0,[z118,z7,z0,z104,z5,z6]),(0,[z7,z0,z751,z4,z5,z6]),(0,[z7,z0,z752,z4,z5,z6]),(0,[z7,z0,z4,z753,z68,z6])],[],[(0,[z7,z0,z2,z4,z5,z754]),(0,[z7,z0,z2,z4,z9,z6])],[(0,[z7,z0,z755,z4,z5,z6]),(0,[z7,z20,z446,z0,z4,z6]),(0,[z0,z4,z181,z16,z5,z6])],[(0,[z42,z132,z0,z2,z4,z6]),(0,[z7,z0,z756,z4,z407,z6])],[(0,[z7,z0,z2,z4,z5,z757]),(0,[z202,z20,z0,z123,z5,z6]),(0,[z7,z0,z2,z402,z5,z302]),(0,[z7,z0,z2,z5,z758,z6]),(0,[z7,z0,z2,z4,z5,z759]),(0,[z7,z0,z2,z5,z137,z12])],[(0,[z7,z0,z80,z4,z258,z6])],[(0,[z7,z0,z2,z4,z5,z760]),(0,[z7,z0,z18,z4,z16,z5]),(0,[z204,z0,z1,z4,z5,z6]),(0,[z7,z0,z39,z211,z4,z6]),(0,[z7,z2,z28,z5,z11,z12])],[(0,[z7,z0,z2,z4,z5,z761]),(0,[z395,z7,z2,z5,z432,z6]),(0,[z0,z2,z4,z5,z762,z6]),(0,[z7,z0,z165,z4,z215,z6])],[(0,[z7,z0,z97,z763,z5,z6])],[(0,[z7,z0,z2,z4,z764,z6]),(0,[z17,z0,z357,z3,z5,z6]),(0,[z7,z0,z49,z154,z4,z5]),(0,[z7,z0,z196,z49,z4,z5]),(0,[z7,z0,z765,z4,z5,z6]),(0,[z7,z0,z39,z4,z409,z6]),(0,[z7,z29,z0,z39,z2,z6]),(0,[z281,z7,z4,z5,z23,z6])]],
   [[(0,[z7,z766,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z767,z6]),(0,[z7,z0,z2,z768,z5,z6]),(0,[z7,z365,z20,z0,z5,z6]),(0,[z0,z4,z16,z5,z399,z6]),(0,[z7,z0,z4,z245,z5,z293])],[(0,[z156,z7,z64,z2,z4,z5]),(0,[z7,z769,z0,z2,z4,z6]),(0,[z162,z0,z211,z4,z87,z6]),(0,[z7,z0,z310,z4,z5,z218])],[],[(0,[z7,z20,z0,z464,z4,z6]),(0,[z7,z0,z2,z770,z5,z6]),(0,[z7,z0,z2,z4,z68,z6])],[(0,[z7,z0,z2,z771,z5,z6]),(0,[z177,z0,z4,z409,z5,z6])],[(0,[z7,z20,z0,z4,z666,z6]),(0,[z7,z772,z2,z4,z5,z6]),(0,[z7,z0,z4,z5,z291,z6])],[(0,[z0,z2,z4,z87,z128,z6]),(1,[z7,z20,z0,z4,z34])],[(0,[z7,z0,z2,z4,z773,z6])],[(0,[z7,z774,z0,z4,z5,z6])],[(0,[z7,z0,z775,z4,z5,z6]),(0,[z7,z0,z776,z4,z5,z6]),(0,[z7,z20,z0,z517,z4,z6]),(0,[z7,z20,z0,z570,z4,z6])],[(0,[z7,z0,z2,z4,z777,z6]),(0,[z7,z0,z2,z778,z5,z6]),(0,[z7,z0,z2,z5,z779,z6]),(0,[z7,z20,z0,z4,z34,z6]),(0,[z7,z0,z4,z5,z780,z6])],[(0,[z7,z0,z4,z781,z128,z6]),(0,[z7,z782,z0,z2,z4,z6]),(0,[z7,z0,z104,z4,z5,z6])],[(0,[z156,z7,z111,z2,z4,z5]),(0,[z445,z7,z20,z0,z4,z6]),(0,[z358,z7,z2,z5,z302,z6]),(0,[z783,z0,z2,z4,z5,z6])],[(0,[z7,z0,z784,z4,z5,z6]),(0,[z42,z0,z2,z302,z91,z6]),(0,[z7,z0,z2,z28,z99,z5]),(0,[z7,z0,z2,z4,z785,z6])],[(0,[z14,z0,z1,z4,z5,z6]),(0,[z7,z20,z0,z4,z547,z6]),(0,[z7,z20,z0,z4,z57,z6])],[(0,[z408,z0,z1,z4,z5,z6]),(0,[z7,z54,z43,z4,z215,z6])]],
   [[(0,[z7,z786,z0,z2,z4,z6]),(0,[z7,z0,z787,z4,z5,z6]),(0,[z72,z7,z0,z2,z5,z248]),(0,[z7,z0,z165,z10,z4,z6]),(0,[z7,z0,z2,z788,z5,z6]),(0,[z7,z0,z789,z4,z5,z6])],[(0,[z41,z275,z2,z4,z5,z6]),(0,[z7,z0,z16,z5,z302,z6]),(0,[z7,z54,z165,z4,z215,z6]),(0,[z7,z0,z2,z4,z790,z6]),(0,[z0,z2,z4,z178,z6,z200])],[(0,[z156,z7,z365,z0,z2,z5]),(0,[z7,z20,z187,z4,z215,z6]),(0,[z7,z0,z4,z791,z5,z6])],[(0,[z7,z0,z4,z792,z30,z6]),(0,[z595,z7,z20,z0,z4,z6])],[(1,[z7,z2,z4,z793,z6]),(0,[z7,z0,z475,z4,z409,z5]),(0,[z7,z0,z4,z5,z794,z6]),(0,[z795,z0,z2,z4,z5,z6])],[(0,[z7,z0,z4,z5,z796,z6]),(0,[z7,z0,z797,z4,z5,z6]),(0,[z214,z118,z7,z0,z2,z6]),(0,[z7,z20,z0,z4,z293,z6])],[(0,[z7,z0,z2,z4,z798,z6]),(0,[z7,z0,z4,z16,z377,z6]),(0,[z7,z142,z20,z0,z5,z143])],[(0,[z7,z446,z111,z2,z4,z6])],[(0,[z177,z0,z2,z4,z34,z5]),(0,[z7,z0,z4,z5,z799,z6]),(0,[z7,z0,z2,z4,z800,z5]),(0,[z584,z0,z4,z468,z5,z6])],[(0,[z7,z0,z47,z4,z144,z6]),(0,[z82,z7,z801,z0,z4,z6]),(0,[z50,z7,z0,z170,z4,z5]),(0,[z7,z0,z2,z108,z5,z248]),(1,[z7,z0,z2,z4,z722])],[(0,[z7,z0,z802,z4,z5,z6]),(0,[z803,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z154,z4,z5]),(0,[z7,z0,z804,z4,z5,z6])],[(0,[z156,z7,z446,z0,z2,z4]),(1,[z7,z0,z4,z5,z805])],[(0,[z806,z7,z0,z2,z4,z5]),(0,[z124,z7,z4,z5,z23,z6]),(0,[z33,z0,z2,z4,z407,z6]),(0,[z0,z475,z2,z4,z5,z399]),(0,[z7,z807,z2,z4,z5,z6])],[(0,[z7,z20,z0,z4,z159,z6]),(0,[z7,z366,z0,z4,z215,z6]),(0,[z7,z808,z0,z2,z4,z6]),(0,[z7,z0,z809,z4,z5,z6]),(0,[z584,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z10,z714,z6])],[(0,[z7,z0,z357,z2,z5,z6]),(0,[z7,z0,z4,z245,z5,z218])],[(0,[z7,z0,z444,z4,z30,z6]),(0,[z156,z7,z0,z93,z4,z5]),(0,[z7,z810,z2,z4,z5,z6]),(0,[z7,z811,z4,z16,z5,z6])]],
   [[(0,[z214,z7,z2,z4,z128,z6]),(0,[z17,z446,z0,z3,z4,z6]),(0,[z118,z7,z20,z0,z5,z6])],[(0,[z41,z95,z2,z4,z5,z6]),(0,[z7,z0,z812,z4,z5,z6])],[(0,[z17,z0,z458,z3,z4,z6]),(0,[z7,z0,z813,z4,z5,z6]),(0,[z7,z29,z20,z0,z36,z6])],[],[(1,[z118,z7,z20,z0,z6]),(0,[z7,z0,z4,z763,z5,z6]),(0,[z7,z0,z2,z4,z83,z140])],[(0,[z7,z0,z2,z10,z240,z6])],[(0,[z7,z0,z4,z16,z125,z6]),(0,[z177,z0,z104,z4,z5,z6]),(0,[z7,z20,z0,z10,z4,z218]),(0,[z7,z173,z0,z4,z68,z6])],[(0,[z7,z0,z814,z4,z5,z6]),(0,[z7,z2,z4,z713,z5,z6])],[(0,[z7,z0,z4,z16,z258,z6]),(0,[z72,z7,z0,z2,z302,z6]),(0,[z7,z0,z196,z2,z4,z5]),(1,[z7,z20,z0,z4,z293]),(0,[z7,z0,z2,z815,z5,z6]),(0,[z816,z0,z2,z4,z5,z6])],[(0,[z7,z0,z817,z4,z5,z6])],[(0,[z42,z20,z102,z0,z4,z6]),(0,[z7,z0,z4,z818,z5,z6]),(0,[z7,z0,z4,z819,z5,z6]),(0,[z820,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z293])],[(0,[z7,z111,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z821]),(0,[z7,z20,z0,z458,z4,z6]),(0,[z72,z7,z0,z2,z348,z6])],[],[(0,[z7,z0,z2,z5,z822,z6]),(0,[z7,z0,z4,z409,z176,z6])],[(0,[z41,z20,z95,z4,z5,z6]),(0,[z7,z0,z823,z2,z4,z5]),(0,[z7,z142,z0,z2,z154,z5]),(0,[z7,z20,z0,z427,z4,z6]),(0,[z253,z7,z0,z4,z5,z285]),(0,[z72,z7,z142,z20,z0,z6])],[(0,[z7,z824,z0,z4,z30,z6]),(0,[z118,z7,z0,z2,z91,z6]),(0,[z825,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z55,z6]),(0,[z7,z20,z0,z475,z4,z55]),(0,[z826,z20,z0,z4,z5,z6]),(0,[z7,z0,z5,z241,z413,z6])]],
   [[(0,[z7,z366,z0,z10,z4,z6]),(0,[z7,z65,z187,z4,z5,z6]),(0,[z100,z7,z2,z108,z5,z6])],[(0,[z7,z20,z64,z4,z5,z6]),(0,[z24,z7,z196,z2,z136,z5])],[(0,[z7,z0,z827,z2,z4,z6]),(0,[z7,z299,z20,z0,z4,z6]),(0,[z7,z0,z4,z5,z413,z6])],[(0,[z7,z0,z2,z136,z5,z248])],[(0,[z7,z828,z0,z4,z5,z6]),(0,[z7,z829,z0,z2,z4,z5]),(0,[z7,z0,z830,z4,z5,z6]),(0,[z7,z0,z4,z16,z176,z6]),(0,[z7,z0,z4,z410,z16,z6]),(0,[z7,z0,z4,z16,z328,z6])],[],[],[(0,[z7,z0,z2,z831,z5,z6]),(0,[z7,z0,z832,z4,z5,z6]),(0,[z7,z365,z0,z18,z2,z5]),(0,[z395,z7,z0,z16,z5,z6]),(0,[z7,z161,z366,z0,z4,z5]),(0,[z7,z20,z0,z4,z708,z6])],[(0,[z7,z64,z97,z4,z5,z6]),(0,[z7,z0,z4,z407,z833,z6])],[(0,[z7,z0,z2,z4,z834,z6]),(0,[z17,z0,z728,z4,z5,z6]),(0,[z0,z104,z4,z5,z399,z6]),(0,[z72,z7,z20,z0,z6,z12]),(0,[z7,z20,z0,z4,z486,z6]),(0,[z72,z7,z0,z2,z528,z6])],[(0,[z72,z7,z0,z2,z144,z6]),(0,[z835,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z410,z6])],[(0,[z72,z7,z20,z0,z250,z6]),(0,[z7,z0,z4,z16,z5,z836])],[(0,[z7,z20,z111,z4,z5,z6]),(0,[z0,z2,z837,z123,z5,z6]),(0,[z7,z20,z0,z4,z646,z6]),(0,[z24,z7,z2,z154,z4,z5]),(0,[z7,z0,z2,z154,z4,z407]),(0,[z251,z132,z0,z4,z5,z6])],[(0,[z7,z0,z2,z837,z5,z6])],[(0,[z72,z7,z0,z2,z4,z402]),(0,[z100,z7,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z178,z6])],[(0,[z7,z446,z0,z2,z4,z6]),(0,[z7,z0,z4,z5,z838,z6]),(0,[z7,z839,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z5,z302,z6]),(0,[z7,z0,z2,z840,z5,z6])],[(0,[z7,z0,z458,z2,z4,z6]),(0,[z7,z20,z0,z28,z5,z12])],[(0,[z100,z7,z2,z28,z4,z5])],[(0,[z7,z64,z444,z4,z5,z6]),(0,[z7,z0,z2,z4,z841,z6]),(0,[z358,z7,z4,z60,z5,z6]),(0,[z7,z842,z0,z4,z5,z6]),(0,[z7,z35,z0,z4,z16,z36])],[(0,[z7,z0,z409,z5,z513,z6])],[(0,[z82,z0,z2,z4,z5,z735]),(0,[z7,z0,z2,z843,z5,z6]),(0,[z24,z7,z136,z16,z5,z6]),(0,[z844,z0,z2,z4,z5,z6]),(0,[z214,z177,z2,z4,z55,z6]),(0,[z7,z0,z4,z5,z708,z6]),(0,[z7,z0,z2,z4,z845,z6]),(0,[z7,z0,z10,z4,z846,z6])],[(0,[z7,z0,z847,z2,z4,z5]),(0,[z7,z89,z0,z2,z4,z6])],[(0,[z7,z0,z812,z99,z5,z6])],[(0,[z465,z0,z3,z4,z5,z6]),(0,[z7,z51,z0,z406,z5,z6]),(0,[z7,z0,z2,z4,z5,z848]),(0,[z7,z0,z2,z4,z5,z218])],[],[(0,[z7,z2,z154,z108,z4,z5]),(0,[z100,z7,z2,z136,z5,z6]),(0,[z177,z20,z0,z4,z55,z6]),(0,[z7,z21,z4,z16,z5,z37])],[(0,[z7,z0,z2,z4,z849,z5]),(0,[z7,z20,z0,z10,z4,z293])],[(0,[z476,z7,z0,z49,z4,z6]),(0,[z850,z0,z2,z4,z5,z6])],[(0,[z177,z0,z2,z4,z128,z6]),(0,[z221,z0,z2,z4,z5,z6]),(0,[z162,z0,z4,z16,z87,z6]),(0,[z7,z0,z2,z851,z5,z6]),(0,[z7,z20,z0,z4,z684,z6]),(0,[z7,z0,z4,z5,z852,z6])],[(0,[z7,z51,z446,z0,z4,z6]),(0,[z853,z0,z2,z4,z5,z6]),(0,[z177,z0,z4,z16,z5,z6]),(0,[z0,z4,z5,z141,z6,z200])],[(0,[z7,z0,z4,z5,z854,z6]),(0,[z7,z343,z0,z22,z5,z6]),(0,[z7,z0,z4,z16,z6,z344]),(0,[z7,z173,z4,z5,z6,z11])]],
   [[(0,[z7,z0,z2,z855,z5,z6]),(0,[z0,z2,z4,z5,z856,z6]),(0,[z476,z7,z0,z397,z4,z6])],[(0,[z41,z95,z297,z4,z5,z6]),(0,[z202,z0,z2,z837,z5,z6]),(0,[z7,z0,z4,z5,z857,z6]),(0,[z100,z7,z2,z4,z68,z6])],[(0,[z7,z0,z2,z858,z5,z6]),(0,[z7,z859,z0,z4,z5,z6]),(0,[z725,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z860]),(0,[z7,z20,z0,z4,z5,z25]),(0,[z7,z29,z20,z0,z4,z6])],[(0,[z0,z2,z4,z5,z270,z599]),(0,[z7,z861,z0,z4,z5,z6]),(0,[z7,z0,z2,z862,z99,z6])],[(0,[z7,z0,z2,z4,z83,z285])],[(0,[z7,z0,z444,z4,z128,z6]),(0,[z24,z7,z2,z136,z5,z248])],[(0,[z7,z0,z357,z47,z5,z6]),(0,[z7,z235,z31,z4,z5,z6]),(0,[z7,z0,z763,z109,z5,z6])],[(0,[z7,z20,z0,z4,z696,z6]),(0,[z100,z7,z35,z2,z4,z5])],[(0,[z7,z0,z397,z4,z5,z6]),(0,[z7,z0,z2,z4,z863,z6])],[(0,[z7,z0,z170,z4,z5,z6]),(0,[z7,z0,z2,z4,z864,z6]),(0,[z50,z7,z0,z4,z5,z805])],[(0,[z41,z42,z20,z0,z4,z6]),(0,[z7,z142,z0,z2,z5,z564])],[],[(0,[z7,z0,z2,z4,z865,z6]),(0,[z156,z7,z0,z357,z2,z5]),(0,[z7,z0,z866,z4,z5,z6]),(0,[z7,z0,z4,z5,z867,z6]),(0,[z7,z868,z0,z4,z5,z6])],[(0,[z177,z0,z2,z4,z87,z6]),(0,[z7,z0,z2,z869,z5,z6])],[(0,[z7,z0,z870,z4,z5,z6]),(0,[z7,z0,z839,z4,z5,z6]),(0,[z7,z0,z871,z4,z5,z6]),(0,[z7,z0,z4,z178,z141,z6])],[(0,[z872,z7,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z634,z6])]],
   [[(0,[z7,z51,z0,z410,z109,z6]),(0,[z7,z20,z0,z434,z4,z6])],[(0,[z42,z0,z2,z4,z402,z91]),(0,[z7,z0,z873,z4,z5,z6]),(0,[z874,z0,z2,z4,z5,z6])],[(0,[z7,z0,z297,z4,z128,z6]),(0,[z395,z7,z366,z0,z5,z6]),(0,[z7,z0,z39,z2,z4,z34])],[(0,[z7,z0,z357,z97,z5,z6]),(0,[z7,z20,z0,z4,z228,z6])],[(0,[z7,z20,z0,z4,z5,z6]),(0,[z875,z7,z2,z4,z5,z6]),(0,[z375,z7,z20,z0,z4,z6]),(0,[z82,z0,z4,z16,z5,z323]),(0,[z7,z0,z2,z4,z876,z6])],[],[(1,[z7,z2,z4,z5,z877]),(0,[z878,z7,z0,z4,z5,z6])],[(0,[z7,z446,z0,z357,z2,z6]),(0,[z7,z0,z80,z4,z144,z6]),(0,[z214,z7,z20,z4,z55,z6]),(0,[z7,z35,z20,z0,z4,z36]),(0,[z7,z20,z0,z4,z413,z6])],[],[(0,[z7,z0,z458,z357,z2,z6]),(0,[z471,z7,z0,z2,z5,z12])],[(0,[z7,z0,z4,z16,z5,z248]),(0,[z7,z0,z879,z4,z5,z6]),(0,[z145,z7,z379,z2,z4,z5]),(0,[z7,z0,z28,z16,z5,z12]),(0,[z7,z0,z880,z4,z5,z6])],[(0,[z7,z0,z2,z4,z881,z6])],[(0,[z7,z0,z4,z882,z5,z6]),(0,[z7,z883,z0,z4,z5,z6]),(0,[z884,z7,z0,z2,z5,z6]),(0,[z7,z0,z2,z4,z5,z885]),(0,[z72,z7,z0,z165,z4,z6])],[(0,[z7,z0,z886,z4,z5,z6]),(0,[z7,z0,z2,z887,z4,z5])],[(0,[z202,z0,z2,z123,z5,z6]),(0,[z7,z0,z196,z4,z16,z5])],[(0,[z42,z0,z2,z4,z128,z6]),(0,[z0,z888,z2,z4,z5,z6]),(0,[z395,z7,z0,z2,z5,z6]),(0,[z358,z7,z2,z4,z55,z6]),(0,[z7,z20,z0,z4,z497,z6]),(0,[z7,z889,z0,z4,z5,z6])]],
   [[(0,[z82,z0,z2,z4,z198,z5]),(0,[z24,z2,z181,z136,z5,z6]),(0,[z7,z20,z0,z4,z404,z6]),(0,[z890,z7,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z891])],[(0,[z7,z51,z0,z109,z5,z6]),(0,[z7,z20,z0,z4,z615,z6])],[(0,[z7,z0,z2,z892,z5,z6]),(0,[z7,z0,z2,z4,z5,z893]),(0,[z7,z0,z4,z5,z894,z6])],[(0,[z145,z7,z20,z4,z5,z26])],[(0,[z7,z0,z4,z5,z895,z6]),(0,[z7,z0,z896,z4,z5,z6])],[(0,[z7,z0,z2,z4,z897,z6]),(0,[z476,z7,z0,z2,z4,z6]),(0,[z7,z0,z898,z4,z5,z6])],[(0,[z7,z0,z899,z4,z5,z6]),(0,[z7,z0,z900,z4,z5,z6]),(0,[z177,z7,z20,z0,z4,z6]),(0,[z7,z169,z0,z4,z5,z6])],[(0,[z156,z7,z0,z2,z4,z5]),(0,[z7,z0,z4,z60,z5,z6]),(0,[z901,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z902,z6]),(0,[z7,z0,z903,z4,z5,z6])],[(0,[z7,z0,z2,z4,z904,z6]),(0,[z7,z0,z2,z4,z856,z6]),(0,[z7,z20,z0,z4,z120,z6])],[(0,[z7,z366,z4,z5,z432,z6]),(0,[z7,z0,z905,z16,z5,z6])],[(0,[z7,z0,z4,z5,z906,z6]),(0,[z358,z7,z20,z4,z5,z6]),(0,[z659,z0,z2,z4,z87,z6]),(0,[z907,z476,z7,z0,z4,z6]),(0,[z7,z29,z0,z16,z5,z6])],[(0,[z7,z0,z2,z4,z908,z128]),(0,[z641,z7,z20,z0,z4,z6]),(0,[z7,z2,z4,z5,z6,z909])],[(0,[z72,z7,z366,z0,z4,z6])],[(0,[z7,z910,z0,z4,z128,z6])],[(0,[z429,z7,z0,z5,z316,z6])],[(0,[z7,z20,z0,z357,z5,z6]),(0,[z7,z911,z0,z4,z5,z6]),(0,[z7,z2,z108,z5,z6,z526]),(0,[z20,z0,z4,z5,z399,z6]),(0,[z7,z0,z2,z5,z912,z6])]],
   [[(0,[z7,z0,z913,z4,z5,z6]),(0,[z7,z0,z2,z713,z5,z6]),(0,[z7,z20,z0,z4,z83,z12])],[(0,[z7,z0,z914,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z915]),(0,[z7,z0,z2,z4,z916,z6]),(0,[z124,z7,z839,z4,z5,z6]),(0,[z7,z0,z4,z5,z6,z917])],[(0,[z918,z7,z0,z2,z5,z6]),(0,[z7,z0,z919,z4,z5,z6]),(0,[z7,z0,z920,z4,z5,z6]),(0,[z72,z7,z44,z0,z250,z6]),(0,[z7,z921,z2,z4,z5,z6])],[(0,[z7,z0,z2,z5,z922,z6])],[(0,[z7,z446,z0,z97,z4,z6]),(0,[z7,z923,z0,z2,z4,z6]),(0,[z358,z7,z161,z2,z4,z5]),(0,[z177,z20,z0,z2,z4,z6])],[(0,[z7,z446,z0,z4,z16,z6]),(0,[z7,z0,z4,z16,z174,z6]),(0,[z7,z142,z0,z2,z522,z5])],[(0,[z7,z0,z2,z4,z924,z6]),(0,[z7,z0,z925,z4,z5,z6]),(0,[z82,z167,z0,z2,z4,z5]),(0,[z7,z0,z2,z4,z926,z6]),(0,[z7,z0,z4,z178,z927,z6])],[(0,[z41,z95,z444,z4,z5,z6]),(0,[z7,z64,z53,z4,z5,z6]),(0,[z7,z51,z64,z4,z5,z6]),(0,[z7,z0,z458,z4,z16,z6]),(0,[z7,z20,z0,z4,z175,z6]),(0,[z7,z161,z0,z2,z4,z5]),(0,[z7,z928,z0,z4,z5,z6])],[(0,[z7,z0,z2,z929,z5,z6]),(0,[z7,z0,z4,z930,z5,z6]),(0,[z7,z931,z0,z4,z5,z6]),(0,[z7,z20,z0,z4,z289,z6])],[(0,[z17,z0,z3,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z932]),(0,[z0,z397,z4,z181,z5,z6]),(0,[z7,z20,z0,z475,z4,z5]),(0,[z7,z191,z2,z4,z215,z6]),(0,[z7,z0,z4,z9,z98,z6])],[(0,[z42,z20,z132,z0,z4,z6]),(0,[z7,z0,z933,z2,z4,z6]),(0,[z33,z0,z2,z154,z4,z5]),(1,[z177,z20,z0,z4,z6]),(0,[z7,z20,z0,z99,z5,z6]),(0,[z934,z7,z0,z2,z5,z6])],[(0,[z0,z2,z4,z5,z399,z6]),(0,[z7,z89,z0,z97,z4,z6])],[(0,[z7,z0,z2,z905,z5,z6]),(0,[z935,z0,z2,z4,z5,z6]),(0,[z7,z20,z21,z0,z4,z83]),(0,[z7,z89,z0,z4,z16,z6]),(0,[z7,z0,z2,z4,z5,z805]),(0,[z100,z7,z2,z4,z178,z6]),(0,[z7,z0,z4,z936,z5,z6])],[(0,[z42,z204,z20,z0,z4,z6]),(0,[z7,z0,z196,z2,z4,z407]),(0,[z7,z0,z937,z4,z5,z6]),(0,[z7,z142,z0,z2,z99,z5])],[(0,[z7,z0,z2,z5,z938,z6]),(0,[z7,z2,z5,z302,z432,z6])],[(0,[z7,z20,z21,z4,z5,z37])]],
   [[(0,[z41,z888,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z683,z6])],[(0,[z156,z7,z0,z458,z2,z4]),(0,[z7,z0,z939,z4,z5,z6]),(0,[z940,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z941]),(0,[z214,z7,z2,z4,z55,z6]),(0,[z0,z2,z4,z68,z6,z200])],[],[(0,[z659,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z178,z241,z6])],[(0,[z7,z0,z4,z16,z144,z6]),(0,[z162,z7,z366,z0,z4,z6])],[(0,[z7,z0,z2,z942,z5,z6]),(0,[z7,z0,z943,z2,z4,z6]),(0,[z7,z0,z2,z4,z5,z944]),(0,[z7,z0,z4,z5,z945,z6])],[(0,[z7,z2,z4,z5,z6,z946]),(0,[z7,z2,z4,z178,z6,z11])],[(0,[z7,z947,z0,z4,z5,z6]),(0,[z7,z0,z4,z5,z948,z6])],[(0,[z42,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z154,z5,z12]),(0,[z118,z7,z0,z2,z34,z5])],[],[(0,[z7,z0,z4,z5,z949,z6]),(0,[z7,z20,z0,z4,z125,z6]),(0,[z24,z33,z2,z136,z5,z6]),(0,[z214,z118,z7,z2,z55,z6]),(0,[z7,z21,z611,z2,z4,z5])],[(0,[z7,z0,z2,z5,z719,z12])],[(0,[z7,z0,z2,z4,z5,z950]),(0,[z7,z20,z0,z4,z258,z6]),(0,[z7,z0,z499,z4,z5,z6]),(0,[z951,z7,z0,z4,z5,z6]),(0,[z7,z142,z0,z2,z5,z719])],[(0,[z7,z2,z4,z402,z5,z432]),(0,[z7,z0,z2,z78,z5,z12])],[(0,[z7,z0,z2,z232,z5,z143])],[(0,[z7,z0,z2,z4,z5,z952]),(0,[z7,z0,z536,z4,z16,z6]),(0,[z0,z4,z16,z5,z6,z200])]],
   [[(0,[z7,z0,z2,z4,z953,z6]),(0,[z7,z954,z0,z4,z5,z6])],[(0,[z72,z7,z0,z499,z4,z6])],[(0,[z7,z0,z2,z4,z5,z955]),(0,[z7,z0,z4,z956,z5,z6]),(0,[z7,z20,z0,z4,z15,z6]),(0,[z24,z7,z2,z713,z5,z6]),(0,[z72,z24,z7,z20,z0,z6]),(0,[z7,z0,z97,z5,z316,z6])],[(0,[z33,z0,z4,z16,z5,z6]),(0,[z7,z0,z2,z4,z5,z957]),(0,[z826,z0,z2,z4,z5,z6])],[(0,[z358,z7,z2,z4,z5,z6]),(0,[z7,z0,z4,z958,z5,z6]),(0,[z7,z883,z0,z4,z258,z6]),(0,[z7,z0,z4,z882,z258,z6]),(0,[z7,z959,z0,z4,z5,z6]),(0,[z476,z7,z0,z2,z154,z4]),(0,[z7,z173,z0,z4,z178,z6])],[],[],[(0,[z7,z0,z960,z4,z5,z6]),(0,[z7,z0,z2,z4,z961,z6])],[(0,[z7,z962,z0,z4,z5,z6]),(0,[z7,z20,z0,z4,z176,z6]),(0,[z7,z20,z0,z4,z265,z6]),(0,[z7,z35,z0,z2,z36,z241])],[(0,[z7,z0,z963,z4,z5,z6]),(0,[z7,z0,z2,z4,z964,z6]),(0,[z7,z965,z0,z2,z5,z6]),(0,[z7,z0,z39,z4,z790,z6]),(0,[z221,z0,z4,z5,z141,z6])],[(0,[z7,z0,z2,z4,z5,z966]),(0,[z7,z20,z191,z4,z215,z6])],[(0,[z7,z2,z4,z215,z128,z6]),(0,[z7,z0,z2,z4,z967,z6]),(0,[z7,z968,z0,z2,z4,z6])],[(0,[z7,z969,z0,z4,z5,z6])],[(0,[z7,z0,z4,z5,z970,z6]),(0,[z7,z0,z2,z971,z4,z5])],[(0,[z7,z4,z16,z5,z432,z6]),(0,[z463,z7,z2,z4,z55,z6]),(0,[z7,z931,z0,z99,z5,z6]),(0,[z7,z0,z4,z245,z5,z6]),(0,[z972,z20,z0,z4,z5,z6]),(0,[z7,z0,z4,z5,z483,z6])],[(0,[z7,z20,z0,z4,z16,z6]),(0,[z7,z0,z10,z245,z240,z6])]],
   [[(0,[z677,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z4,z5,z973]),(0,[z7,z2,z4,z974,z5,z6]),(0,[z7,z366,z0,z4,z402,z5]),(0,[z7,z0,z2,z4,z5,z735]),(0,[z7,z20,z0,z4,z273,z6]),(0,[z7,z20,z0,z4,z409,z6]),(0,[z7,z0,z975,z4,z5,z6]),(0,[z7,z0,z976,z4,z5,z6])],[(0,[z345,z7,z20,z0,z4,z6])],[(0,[z7,z977,z0,z2,z4,z6]),(0,[z192,z0,z728,z4,z5,z6]),(0,[z7,z20,z0,z4,z92,z6]),(0,[z0,z2,z4,z181,z407,z6]),(0,[z72,z7,z332,z0,z2,z6]),(0,[z7,z29,z0,z2,z5,z6]),(0,[z100,z7,z173,z4,z5,z6]),(0,[z7,z0,z2,z4,z722,z6])],[(0,[z221,z173,z0,z4,z5,z6])],[(0,[z7,z20,z0,z4,z550,z6])],[(0,[z7,z978,z0,z2,z4,z5]),(0,[z7,z0,z2,z28,z5,z12]),(0,[z221,z0,z2,z4,z83,z5])],[(0,[z7,z20,z0,z4,z107,z6]),(0,[z7,z0,z96,z22,z5,z6]),(0,[z231,z7,z187,z4,z5,z6]),(0,[z7,z20,z0,z4,z516,z6]),(0,[z7,z0,z2,z240,z178,z6]),(0,[z7,z0,z720,z4,z5,z6])],[(0,[z488,z7,z20,z0,z4,z6]),(0,[z7,z20,z0,z4,z110,z6]),(0,[z42,z162,z20,z0,z4,z6]),(0,[z7,z0,z2,z5,z979,z6])],[],[(0,[z7,z64,z31,z4,z5,z6]),(0,[z7,z0,z4,z497,z413,z6]),(0,[z72,z7,z0,z2,z665,z6])],[(0,[z980,z7,z0,z2,z128,z6]),(0,[z7,z0,z2,z4,z981,z6]),(0,[z42,z2,z4,z432,z91,z6]),(0,[z7,z44,z0,z4,z5,z6]),(0,[z50,z7,z0,z4,z497,z58])],[(0,[z7,z64,z18,z2,z4,z5]),(0,[z358,z395,z7,z2,z5,z6]),(0,[z63,z0,z2,z4,z91,z6])],[(0,[z7,z0,z728,z4,z5,z6]),(0,[z156,z7,z0,z97,z4,z5]),(0,[z7,z29,z0,z5,z413,z6])],[(0,[z156,z7,z0,z4,z16,z5]),(0,[z214,z177,z2,z4,z5,z6])],[(0,[z888,z95,z2,z4,z5,z6]),(0,[z395,z7,z0,z60,z5,z6]),(0,[z7,z0,z4,z982,z5,z6]),(0,[z7,z0,z2,z714,z250,z6]),(0,[z7,z0,z2,z4,z714,z6])],[(0,[z41,z95,z2,z4,z30,z6]),(0,[z156,z17,z0,z3,z4,z5]),(0,[z7,z0,z4,z237,z5,z290]),(0,[z983,z0,z2,z4,z5,z6])]],
   [[(0,[z72,z7,z0,z2,z398,z6]),(0,[z118,z7,z0,z39,z2,z6]),(1,[z7,z29,z20,z0,z6]),(0,[z7,z0,z2,z240,z5,z218])],[(0,[z7,z0,z2,z984,z5,z6]),(0,[z192,z0,z1,z4,z5,z6]),(0,[z162,z20,z0,z4,z87,z6]),(0,[z7,z985,z0,z4,z5,z6])],[(0,[z7,z0,z75,z4,z5,z6]),(0,[z7,z0,z4,z16,z402,z5]),(0,[z907,z7,z0,z4,z5,z6]),(0,[z177,z20,z0,z4,z5,z6]),(0,[z7,z0,z104,z5,z513,z6]),(0,[z7,z51,z0,z690,z5,z6])],[],[(0,[z0,z986,z2,z4,z5,z6])],[(0,[z221,z0,z2,z240,z5,z6])],[(0,[z7,z111,z18,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z25])],[(0,[z7,z0,z987,z4,z5,z6]),(0,[z118,z0,z2,z5,z399,z6]),(0,[z7,z0,z39,z2,z4,z293])],[(0,[z7,z0,z2,z4,z988,z6]),(0,[z164,z0,z1,z4,z5,z6]),(0,[z100,z221,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z722])],[(0,[z7,z0,z2,z10,z302,z6]),(0,[z7,z0,z97,z236,z5,z6]),(0,[z7,z20,z0,z4,z368,z6]),(0,[z989,z7,z0,z2,z4,z5])],[(0,[z7,z65,z444,z4,z5,z6]),(0,[z450,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z4,z990,z6]),(0,[z7,z29,z0,z499,z5,z6])],[(0,[z7,z0,z2,z4,z991,z6]),(0,[z7,z0,z4,z409,z34,z5]),(0,[z7,z0,z394,z16,z5,z6]),(0,[z7,z20,z0,z405,z4,z6])],[(0,[z7,z992,z0,z2,z5,z6]),(0,[z7,z0,z4,z16,z9,z6]),(0,[z993,z7,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z994,z6]),(0,[z7,z161,z0,z4,z16,z5]),(0,[z7,z0,z995,z4,z5,z6]),(0,[z82,z0,z170,z4,z5,z323])],[(0,[z584,z0,z3,z4,z5,z6])],[(0,[z7,z0,z4,z5,z805,z58]),(0,[z7,z0,z996,z4,z5,z6])]],
   [[(0,[z214,z7,z2,z4,z793,z6])],[(0,[z7,z0,z4,z16,z30,z6]),(0,[z7,z0,z997,z2,z4,z5]),(0,[z7,z20,z0,z4,z386,z6])],[(0,[z7,z0,z998,z4,z5,z6]),(0,[z0,z2,z4,z87,z856,z6]),(0,[z7,z0,z4,z16,z34,z5]),(0,[z7,z0,z2,z4,z722,z140])],[(0,[z24,z7,z172,z2,z5,z6]),(0,[z7,z4,z5,z141,z6,z11])],[(0,[z7,z0,z310,z4,z5,z6])],[(0,[z7,z51,z0,z357,z5,z6]),(0,[z7,z0,z999,z4,z5,z6]),(0,[z7,z29,z35,z0,z2,z36])],[(0,[z7,z0,z4,z1000,z5,z6]),(0,[z471,z7,z20,z0,z4,z6]),(0,[z7,z1001,z2,z4,z5,z6])],[(0,[z41,z488,z2,z4,z5,z6]),(0,[z42,z366,z0,z4,z91,z6])],[(0,[z7,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z1002,z6]),(0,[z7,z839,z31,z4,z5,z6]),(0,[z7,z121,z2,z4,z5,z37]),(0,[z72,z7,z20,z0,z348,z6]),(0,[z7,z0,z4,z16,z68,z6]),(0,[z7,z173,z0,z28,z5,z12])],[],[(0,[z7,z20,z0,z4,z617,z6])],[(0,[z7,z0,z4,z1003,z5,z6]),(0,[z33,z0,z196,z2,z4,z5]),(0,[z7,z0,z4,z5,z1004,z6])],[(0,[z7,z0,z1005,z4,z5,z6]),(0,[z7,z766,z0,z2,z4,z128]),(0,[z7,z0,z1006,z4,z5,z6]),(0,[z7,z1007,z0,z4,z5,z6]),(0,[z7,z2,z4,z5,z1008,z6])],[(0,[z41,z7,z20,z4,z215,z6]),(0,[z7,z365,z64,z2,z5,z6]),(0,[z72,z358,z7,z2,z4,z6]),(0,[z7,z0,z60,z5,z302,z6]),(0,[z118,z7,z0,z2,z87,z6])],[(0,[z7,z20,z0,z4,z5,z248]),(0,[z7,z20,z0,z4,z419,z6]),(0,[z221,z35,z0,z2,z4,z5]),(0,[z7,z0,z4,z68,z141,z6])],[(0,[z7,z0,z2,z10,z4,z402]),(0,[z7,z0,z1009,z2,z4,z5])]],
   [[(0,[z41,z106,z2,z4,z5,z6]),(0,[z145,z7,z2,z4,z5,z26]),(0,[z72,z7,z20,z0,z22,z6])],[(0,[z7,z0,z2,z4,z1010,z6]),(0,[z156,z7,z20,z0,z4,z5]),(0,[z7,z20,z89,z0,z4,z6]),(0,[z7,z20,z1011,z4,z5,z6]),(0,[z221,z2,z4,z5,z6,z11])],[(0,[z7,z0,z93,z4,z5,z195]),(0,[z82,z0,z2,z4,z5,z230]),(0,[z7,z0,z2,z1012,z5,z6]),(0,[z7,z0,z2,z4,z793,z6]),(0,[z7,z0,z1013,z4,z5,z6])],[(0,[z7,z0,z2,z4,z497,z6])],[(0,[z0,z4,z409,z5,z399,z6])],[(0,[z7,z1014,z0,z4,z5,z6]),(0,[z7,z20,z1015,z0,z4,z6])],[(0,[z7,z20,z0,z4,z215,z6]),(0,[z7,z1016,z0,z2,z4,z5]),(0,[z7,z0,z4,z16,z790,z6]),(0,[z173,z0,z4,z5,z6,z200])],[(0,[z7,z0,z1017,z4,z5,z6])],[(0,[z7,z0,z2,z4,z1018,z6])],[(0,[z42,z0,z4,z16,z91,z6]),(0,[z7,z0,z397,z4,z407,z6]),(0,[z7,z2,z108,z99,z5,z6]),(0,[z7,z0,z4,z5,z6,z805])],[(0,[z7,z0,z499,z5,z241,z6])],[],[(0,[z7,z20,z0,z4,z34,z55])],[(0,[z156,z7,z0,z170,z4,z5]),(0,[z7,z0,z104,z4,z34,z5])],[(0,[z7,z0,z499,z10,z4,z6])],[(0,[z7,z0,z1019,z4,z5,z6]),(0,[z7,z0,z16,z5,z1020,z6])]],
   [[(0,[z7,z20,z0,z211,z4,z6]),(0,[z1021,z0,z2,z4,z5,z6]),(0,[z7,z51,z0,z4,z125,z6]),(0,[z7,z20,z0,z4,z283,z6]),(0,[z7,z20,z1022,z0,z5,z6])],[(0,[z7,z0,z2,z4,z1023,z6])],[(0,[z50,z7,z0,z4,z5,z58])],[(0,[z7,z161,z0,z4,z60,z5]),(0,[z7,z0,z2,z4,z1024,z6])],[(0,[z7,z0,z4,z781,z5,z6]),(0,[z7,z0,z2,z4,z1025,z6]),(0,[z7,z365,z446,z0,z2,z6]),(0,[z7,z191,z53,z4,z5,z6]),(0,[z0,z49,z4,z181,z5,z6])],[(0,[z7,z64,z4,z16,z5,z6]),(0,[z7,z20,z0,z587,z4,z6]),(0,[z7,z20,z54,z4,z215,z6]),(0,[z7,z20,z0,z605,z4,z6]),(0,[z7,z20,z0,z5,z241,z6]),(0,[z50,z7,z0,z4,z5,z285])],[(0,[z41,z95,z4,z16,z5,z6]),(0,[z7,z20,z0,z4,z147,z6]),(0,[z7,z859,z0,z4,z144,z6]),(0,[z1026,z0,z2,z4,z5,z6]),(0,[z7,z54,z2,z4,z793,z6])],[(0,[z7,z0,z2,z4,z5,z1027]),(0,[z7,z20,z0,z4,z83,z143]),(0,[z7,z0,z16,z5,z241,z6])],[(0,[z42,z0,z2,z4,z856,z6])],[(0,[z7,z0,z2,z4,z5,z1028]),(0,[z7,z20,z0,z10,z4,z6]),(0,[z7,z0,z4,z16,z83,z140])],[(0,[z1029,z7,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z877])],[(0,[z42,z161,z0,z2,z4,z91]),(0,[z0,z2,z4,z5,z1030,z6]),(0,[z7,z0,z4,z5,z98,z805])],[(0,[z0,z2,z4,z837,z5,z6]),(0,[z124,z7,z4,z373,z5,z6]),(0,[z7,z2,z4,z5,z37,z248]),(0,[z0,z1031,z2,z4,z5,z6]),(0,[z7,z20,z0,z513,z55,z6]),(0,[z100,z7,z20,z4,z5,z6]),(0,[z72,z7,z0,z2,z178,z6])],[(0,[z17,z7,z446,z0,z4,z6]),(0,[z7,z65,z31,z4,z5,z6]),(0,[z7,z0,z1032,z4,z5,z6])],[(0,[z476,z7,z0,z4,z16,z6]),(0,[z7,z0,z2,z99,z5,z6])],[(0,[z7,z0,z4,z790,z276,z6])]],
   [[(0,[z7,z111,z4,z16,z5,z6]),(0,[z7,z20,z0,z4,z506,z6]),(0,[z7,z0,z933,z170,z4,z6]),(0,[z7,z0,z49,z4,z5,z6]),(0,[z1033,z7,z0,z2,z4,z5])],[(0,[z7,z0,z2,z4,z83,z178])],[(0,[z7,z0,z357,z18,z2,z5]),(0,[z7,z0,z2,z4,z1034,z6]),(0,[z7,z0,z2,z99,z5,z26])],[(0,[z7,z0,z4,z1035,z5,z6]),(0,[z100,z7,z2,z28,z5,z12])],[(0,[z7,z0,z2,z4,z1036,z144])],[(0,[z7,z0,z2,z4,z1037,z6]),(0,[z1038,z7,z0,z2,z4,z6]),(0,[z1039,z0,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z565,z6]),(0,[z7,z20,z0,z4,z420,z6])],[(0,[z7,z0,z2,z4,z1040,z6]),(0,[z7,z0,z1041,z4,z5,z6]),(0,[z7,z0,z1042,z4,z5,z6]),(0,[z145,z7,z2,z99,z5,z26]),(0,[z7,z2,z4,z5,z6,z1043]),(0,[z7,z210,z20,z0,z4,z6]),(0,[z72,z7,z0,z2,z5,z218])],[(0,[z7,z0,z4,z16,z128,z6]),(0,[z145,z7,z20,z0,z4,z83]),(0,[z7,z20,z0,z4,z528,z6])],[(0,[z7,z20,z0,z4,z144,z6]),(0,[z7,z0,z2,z5,z1044,z6]),(0,[z7,z0,z2,z4,z5,z1045])],[(0,[z0,z2,z4,z5,z1046,z6]),(0,[z7,z20,z0,z172,z4,z6])],[(0,[z7,z0,z1047,z4,z5,z6]),(0,[z7,z0,z2,z4,z1048,z6]),(0,[z7,z0,z2,z1049,z5,z6])],[(0,[z7,z0,z4,z1050,z5,z6]),(0,[z7,z0,z458,z211,z4,z6]),(0,[z33,z0,z397,z4,z5,z6]),(0,[z118,z7,z54,z0,z2,z6]),(0,[z7,z0,z2,z4,z36,z218]),(0,[z7,z0,z2,z688,z5,z12])],[(0,[z82,z7,z20,z0,z4,z83]),(0,[z476,z7,z77,z0,z2,z6]),(0,[z7,z44,z0,z10,z4,z6])],[(0,[z7,z0,z39,z4,z245,z6]),(0,[z7,z0,z4,z753,z5,z6])],[(0,[z7,z0,z2,z4,z125,z6]),(0,[z7,z53,z839,z4,z5,z6])],[(0,[z0,z2,z4,z1051,z5,z6]),(0,[z7,z530,z0,z2,z5,z143])]],
   [[(0,[z7,z0,z1052,z2,z4,z5]),(0,[z7,z0,z2,z4,z258,z6]),(0,[z7,z0,z1053,z4,z5,z6]),(0,[z7,z0,z2,z4,z1054,z6])],[(0,[z7,z0,z2,z4,z83,z419]),(0,[z1055,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z1056])],[(0,[z7,z0,z2,z4,z5,z1057]),(0,[z145,z7,z2,z4,z5,z248]),(0,[z7,z20,z0,z196,z4,z5]),(0,[z20,z0,z4,z399,z55,z6]),(0,[z118,z7,z20,z0,z4,z6]),(0,[z7,z0,z4,z16,z178,z6])],[(0,[z7,z888,z2,z4,z5,z6]),(0,[z7,z0,z1058,z2,z4,z5]),(0,[z7,z0,z2,z4,z5,z1059]),(0,[z7,z0,z2,z4,z1060,z6]),(0,[z1061,z20,z0,z4,z5,z6]),(0,[z7,z20,z0,z4,z564,z6])],[(0,[z7,z0,z1062,z4,z5,z6])],[(0,[z72,z48,z7,z20,z0,z6]),(0,[z7,z0,z4,z5,z1063,z6]),(0,[z7,z1064,z0,z2,z4,z5]),(0,[z7,z2,z4,z68,z6,z11])],[(0,[z7,z0,z4,z1065,z5,z6]),(0,[z33,z20,z0,z4,z5,z6]),(0,[z7,z51,z89,z0,z109,z6])],[(0,[z7,z20,z0,z4,z571,z6]),(0,[z7,z0,z2,z4,z1066,z5])],[(0,[z7,z0,z4,z5,z1067,z6])],[(0,[z496,z0,z3,z4,z5,z6]),(0,[z202,z94,z0,z2,z5,z6]),(0,[z7,z1068,z0,z4,z5,z6])],[(0,[z7,z365,z0,z16,z5,z6]),(0,[z7,z1069,z2,z4,z5,z6]),(0,[z7,z20,z161,z0,z4,z5]),(0,[z82,z20,z0,z4,z5,z323]),(0,[z7,z0,z2,z4,z1070,z6]),(0,[z66,z7,z20,z0,z4,z6]),(0,[z7,z20,z0,z5,z513,z6]),(0,[z7,z0,z4,z1071,z5,z6])],[(0,[z395,z7,z20,z0,z5,z6]),(0,[z7,z0,z2,z4,z176,z6]),(0,[z682,z7,z20,z0,z4,z6]),(1,[z7,z0,z2,z714,z6])],[(0,[z7,z0,z2,z10,z244,z6]),(0,[z7,z20,z0,z4,z83,z36]),(0,[z7,z0,z4,z16,z5,z218]),(0,[z7,z35,z0,z4,z36,z413])],[(0,[z7,z0,z4,z15,z125,z6]),(0,[z214,z7,z475,z2,z4,z55]),(0,[z20,z0,z4,z5,z6,z200])],[(0,[z7,z0,z4,z5,z1072,z6]),(0,[z7,z20,z0,z4,z1073,z6])]],
   [[(0,[z24,z7,z2,z99,z5,z6]),(0,[z7,z4,z16,z5,z1074,z6])],[(0,[z7,z2,z4,z5,z6,z1075]),(0,[z7,z2,z4,z5,z37,z877])],[(0,[z7,z1076,z0,z4,z5,z6]),(0,[z7,z801,z0,z2,z4,z6]),(0,[z476,z7,z20,z0,z4,z6]),(0,[z972,z0,z2,z4,z5,z6]),(0,[z221,z0,z4,z16,z5,z6])],[(0,[z7,z64,z357,z2,z5,z6]),(0,[z7,z0,z2,z4,z5,z836]),(0,[z7,z0,z2,z4,z5,z1077]),(0,[z7,z2,z4,z5,z6,z1078])],[(0,[z7,z0,z1079,z4,z5,z6]),(0,[z72,z7,z20,z0,z10,z6]),(0,[z7,z4,z16,z5,z6,z11])],[(0,[z7,z0,z2,z4,z1080,z6]),(0,[z7,z65,z691,z4,z5,z6]),(0,[z7,z0,z756,z4,z5,z6]),(0,[z7,z0,z2,z4,z1081,z6])],[(0,[z41,z117,z2,z4,z5,z6]),(0,[z7,z446,z0,z53,z4,z6]),(0,[z358,z7,z2,z4,z215,z6]),(0,[z7,z1082,z0,z2,z4,z6])],[(0,[z7,z365,z0,z458,z2,z6]),(0,[z7,z2,z4,z1083,z5,z6]),(0,[z7,z20,z0,z4,z36,z6])],[(0,[z531,z0,z3,z4,z5,z6]),(0,[z7,z1084,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z439,z6])],[(0,[z7,z0,z93,z4,z5,z98])],[(0,[z7,z0,z2,z4,z1085,z5]),(0,[z0,z2,z4,z5,z6,z200]),(0,[z7,z0,z1086,z4,z5,z6]),(0,[z7,z477,z0,z4,z16,z6]),(0,[z7,z35,z0,z2,z4,z178])],[(0,[z7,z365,z111,z2,z5,z6]),(0,[z7,z54,z2,z4,z215,z6]),(0,[z7,z0,z2,z34,z5,z513]),(0,[z1087,z7,z0,z2,z99,z6])],[(0,[z7,z20,z0,z4,z449,z6])],[(0,[z7,z1088,z2,z4,z5,z6]),(0,[z7,z77,z2,z5,z264,z6]),(0,[z7,z0,z4,z5,z1073,z6]),(0,[z1089,z7,z0,z4,z5,z6])],[(0,[z7,z111,z357,z2,z5,z6]),(0,[z7,z1090,z0,z4,z5,z6]),(0,[z7,z29,z20,z0,z2,z6])],[(0,[z1091,z7,z0,z2,z4,z6]),(0,[z7,z2,z4,z1092,z5,z6]),(0,[z7,z0,z2,z4,z5,z719])]],
   [[],[(0,[z445,z7,z446,z0,z4,z6]),(0,[z0,z2,z4,z5,z6,z1093]),(0,[z7,z142,z0,z16,z5,z143])],[],[(0,[z7,z2,z4,z5,z6,z1094]),(0,[z395,z7,z161,z0,z2,z5]),(0,[z989,z7,z20,z0,z4,z5])],[(0,[z41,z2,z4,z352,z5,z6]),(0,[z17,z365,z0,z3,z5,z6]),(0,[z17,z132,z0,z4,z5,z6]),(0,[z7,z0,z93,z135,z4,z5]),(0,[z7,z20,z0,z4,z6,z627]),(0,[z118,z7,z0,z409,z5,z6]),(0,[z7,z0,z4,z5,z141,z6])],[(0,[z7,z0,z2,z5,z6,z1095]),(0,[z162,z0,z2,z4,z87,z6]),(0,[z7,z0,z2,z4,z1096,z6]),(0,[z101,z7,z20,z0,z4,z6]),(0,[z7,z0,z1097,z4,z5,z6]),(0,[z221,z0,z2,z4,z68,z6]),(0,[z7,z0,z4,z83,z483,z140])],[(0,[z177,z0,z2,z4,z5,z6]),(1,[z0,z2,z4,z856,z6]),(0,[z7,z20,z0,z4,z402,z5]),(0,[z7,z20,z0,z4,z631,z6]),(0,[z460,z7,z20,z0,z4,z6]),(0,[z0,z2,z4,z5,z6,z1098]),(0,[z72,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z240,z714,z6])],[(0,[z7,z0,z2,z4,z1099,z6]),(0,[z7,z51,z89,z0,z4,z6]),(0,[z7,z20,z0,z4,z635,z6])],[(0,[z41,z95,z2,z4,z128,z6]),(0,[z7,z1100,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z407,z6]),(0,[z145,z7,z2,z4,z5,z877]),(0,[z72,z221,z0,z2,z5,z6])],[(0,[z7,z2,z4,z5,z432,z6]),(0,[z7,z2,z4,z215,z350,z6]),(0,[z358,z7,z2,z10,z4,z6]),(0,[z7,z0,z2,z1101,z5,z6]),(0,[z7,z169,z0,z4,z36,z6])],[(0,[z7,z0,z2,z4,z1102,z6])],[(0,[z7,z20,z0,z18,z4,z5]),(0,[z7,z2,z4,z5,z37,z425]),(0,[z118,z7,z0,z16,z5,z6]),(0,[z7,z0,z99,z16,z5,z6])],[(0,[z7,z0,z2,z1103,z5,z6]),(0,[z72,z7,z20,z77,z0,z6])],[(0,[z7,z20,z0,z226,z4,z6]),(0,[z7,z20,z0,z4,z846,z6])],[(0,[z7,z0,z444,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1104]),(0,[z0,z2,z4,z5,z1105,z6]),(0,[z7,z0,z2,z4,z1106,z6]),(0,[z7,z54,z2,z4,z516,z6]),(0,[z7,z35,z0,z2,z4,z305]),(0,[z7,z173,z0,z4,z5,z6]),(0,[z7,z20,z0,z4,z650,z6])],[]],
   [[(0,[z7,z0,z2,z4,z1107,z6]),(0,[z7,z446,z0,z31,z4,z6]),(0,[z7,z0,z2,z4,z1108,z6]),(0,[z7,z0,z2,z4,z1036,z5]),(0,[z7,z0,z2,z4,z1109,z6]),(0,[z7,z0,z2,z150,z5,z12])],[(0,[z7,z1110,z0,z2,z5,z6]),(0,[z395,z7,z0,z2,z402,z5]),(0,[z7,z0,z4,z5,z1111,z6])],[(0,[z7,z20,z0,z4,z660,z6]),(0,[z7,z20,z4,z5,z432,z6]),(1,[z7,z801,z0,z4,z6]),(0,[z7,z20,z0,z4,z331,z6]),(0,[z7,z0,z4,z16,z5,z293])],[(0,[z7,z0,z2,z240,z696,z6]),(0,[z7,z0,z4,z410,z245,z6])],[(0,[z7,z0,z1112,z4,z5,z6])],[(0,[z7,z20,z0,z4,z30,z6]),(0,[z7,z0,z4,z5,z1113,z6]),(0,[z7,z0,z605,z109,z5,z6])],[(0,[z7,z64,z458,z2,z4,z6]),(0,[z7,z366,z0,z5,z302,z6]),(0,[z7,z0,z165,z4,z55,z6]),(0,[z7,z20,z0,z4,z34,z5]),(0,[z7,z1114,z0,z2,z5,z6]),(0,[z7,z0,z2,z83,z5,z241])],[(0,[z7,z0,z1115,z4,z5,z6]),(0,[z7,z324,z20,z0,z4,z6])],[(0,[z7,z0,z4,z958,z144,z6]),(0,[z7,z0,z2,z4,z5,z1116])],[(0,[z7,z0,z2,z1117,z5,z6]),(0,[z429,z7,z89,z0,z4,z6])],[(0,[z7,z811,z2,z4,z5,z6]),(0,[z7,z35,z0,z2,z4,z107])],[(0,[z7,z0,z297,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1118]),(0,[z7,z0,z2,z4,z1119,z6]),(0,[z1120,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1121]),(0,[z1122,z7,z0,z2,z5,z6])],[(0,[z1123,z0,z2,z4,z5,z6])],[(1,[z7,z839,z4,z5,z6]),(0,[z0,z2,z4,z1124,z5,z6])],[(0,[z162,z7,z20,z0,z4,z6]),(0,[z214,z7,z2,z4,z34,z55]),(0,[z878,z7,z0,z4,z68,z6])],[(0,[z7,z0,z1125,z4,z5,z6]),(0,[z476,z7,z142,z0,z2,z6]),(0,[z7,z1126,z2,z4,z5,z6]),(0,[z1127,z0,z2,z4,z5,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z1128])],[(0,[z7,z111,z458,z2,z4,z6]),(0,[z1129,z0,z2,z4,z5,z6]),(0,[z72,z7,z0,z2,z241,z6])],[(0,[z7,z0,z2,z4,z5,z248]),(0,[z7,z0,z1130,z4,z5,z6]),(0,[z7,z0,z1131,z4,z5,z6])],[(0,[z7,z0,z1132,z4,z5,z6]),(0,[z7,z365,z0,z2,z5,z6]),(0,[z479,z7,z20,z0,z4,z6]),(0,[z0,z2,z4,z34,z5,z399])],[(0,[z7,z0,z310,z4,z36,z6])],[(0,[z7,z0,z2,z4,z1133,z6]),(0,[z1087,z7,z0,z2,z4,z6]),(0,[z7,z0,z1134,z4,z5,z6])],[(0,[z7,z53,z219,z4,z5,z6]),(0,[z7,z20,z0,z2,z4,z34]),(0,[z7,z20,z0,z394,z5,z6]),(0,[z72,z7,z0,z16,z250,z6])],[(0,[z476,z24,z7,z2,z136,z6]),(0,[z7,z0,z397,z154,z4,z5])],[(0,[z7,z0,z1135,z2,z5,z6]),(0,[z7,z0,z4,z407,z16,z6])],[(0,[z7,z0,z2,z1136,z4,z5])],[(0,[z0,z1137,z2,z4,z5,z6]),(0,[z7,z1022,z0,z2,z5,z6]),(0,[z7,z0,z4,z5,z98,z290])],[(0,[z24,z7,z397,z136,z5,z6])],[(0,[z7,z0,z2,z4,z908,z5])],[(0,[z7,z0,z2,z5,z1138,z6]),(0,[z42,z20,z0,z4,z91,z6]),(0,[z7,z0,z4,z5,z1139,z6]),(0,[z7,z0,z2,z4,z5,z1140])],[(0,[z7,z0,z2,z4,z1141,z6]),(0,[z7,z0,z2,z4,z1142,z6]),(0,[z214,z7,z2,z513,z55,z6])],[(0,[z7,z2,z4,z5,z793,z6]),(0,[z7,z29,z20,z0,z5,z6])]],
   [[(0,[z162,z7,z1015,z0,z4,z6]),(0,[z460,z0,z2,z4,z87,z6]),(0,[z7,z0,z16,z5,z513,z6])],[(0,[z7,z0,z2,z5,z1020,z6]),(0,[z1143,z0,z2,z4,z5,z6])],[(0,[z7,z0,z4,z1144,z5,z6])],[(0,[z7,z20,z0,z4,z351,z6]),(0,[z7,z0,z1145,z4,z5,z6])],[(0,[z7,z0,z1146,z2,z4,z5]),(0,[z7,z0,z2,z292,z5,z12])],[],[(0,[z7,z0,z1147,z4,z5,z6]),(0,[z7,z366,z0,z4,z55,z6]),(0,[z7,z0,z2,z99,z83,z5]),(0,[z7,z20,z1016,z0,z4,z5])],[(0,[z7,z0,z1148,z4,z5,z6]),(0,[z7,z161,z0,z2,z5,z302]),(0,[z0,z2,z5,z399,z513,z6])],[(0,[z7,z20,z4,z215,z55,z6])],[(0,[z202,z0,z2,z356,z5,z6]),(0,[z7,z446,z0,z18,z2,z4]),(0,[z7,z0,z4,z1149,z5,z6]),(0,[z7,z0,z97,z4,z125,z6]),(0,[z100,z7,z2,z4,z5,z6]),(0,[z7,z0,z2,z5,z241,z6])],[(0,[z7,z51,z0,z495,z5,z6]),(0,[z358,z42,z2,z4,z5,z6]),(0,[z0,z196,z2,z4,z181,z5]),(0,[z118,z177,z0,z2,z5,z6])],[(0,[z7,z0,z458,z18,z2,z4]),(0,[z7,z0,z2,z4,z178,z218])],[(0,[z7,z0,z4,z1150,z5,z6]),(0,[z0,z2,z122,z288,z5,z6]),(0,[z7,z0,z1151,z4,z5,z6]),(0,[z7,z1152,z0,z4,z5,z6])],[(0,[z100,z7,z2,z4,z5,z26]),(0,[z7,z0,z2,z4,z5,z1153])],[(0,[z138,z0,z422,z2,z4,z5]),(0,[z72,z7,z0,z2,z646,z6]),(0,[z7,z0,z2,z1154,z5,z6])],[(0,[z7,z0,z2,z4,z1155,z6]),(0,[z7,z20,z0,z4,z249,z6]),(0,[z72,z100,z7,z2,z5,z6])]],
   [[(0,[z284,z7,z20,z0,z4,z6]),(0,[z42,z0,z4,z60,z91,z6]),(0,[z221,z0,z2,z4,z178,z6])],[(0,[z7,z0,z2,z4,z1156,z6])],[(0,[z358,z2,z4,z87,z5,z6])],[(0,[z7,z0,z2,z4,z5,z1157]),(0,[z7,z0,z4,z1158,z5,z6]),(0,[z7,z0,z39,z4,z413,z6])],[(0,[z7,z0,z1159,z4,z5,z6]),(0,[z7,z0,z2,z4,z83,z218])],[(0,[z7,z0,z4,z792,z5,z6]),(0,[z0,z1,z728,z4,z5,z6]),(0,[z7,z21,z2,z4,z5,z37]),(1,[z7,z0,z763,z5,z6]),(0,[z7,z20,z4,z5,z6,z11])],[(0,[z192,z7,z446,z0,z4,z6]),(0,[z358,z7,z2,z4,z402,z5]),(0,[z7,z0,z2,z4,z5,z1160]),(0,[z7,z0,z93,z4,z5,z805]),(0,[z7,z0,z2,z4,z83,z449])],[(0,[z476,z33,z0,z2,z4,z6]),(0,[z476,z7,z0,z196,z2,z4]),(0,[z7,z0,z1161,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z877]),(0,[z7,z0,z2,z10,z240,z293])],[(0,[z476,z7,z0,z2,z6,z12]),(0,[z7,z20,z0,z2,z4,z293]),(0,[z239,z7,z0,z4,z5,z249])],[(0,[z7,z0,z1162,z2,z4,z6]),(0,[z7,z20,z0,z52,z4,z6]),(0,[z7,z0,z93,z170,z4,z5]),(0,[z82,z0,z75,z4,z5,z323]),(0,[z7,z21,z2,z4,z5,z877]),(0,[z7,z1163,z2,z4,z5,z6]),(0,[z7,z20,z0,z4,z484,z6]),(0,[z2,z4,z5,z6,z200,z11])],[(1,[z0,z728,z4,z5,z6]),(0,[z7,z161,z2,z4,z5,z432])],[(0,[z7,z20,z0,z4,z128,z6]),(0,[z7,z1164,z0,z2,z4,z6]),(0,[z0,z2,z4,z5,z6,z1165]),(0,[z7,z0,z4,z16,z467,z6]),(0,[z7,z20,z0,z4,z83,z38])],[(0,[z7,z2,z4,z1166,z5,z6]),(0,[z7,z0,z2,z4,z144,z6]),(0,[z72,z7,z0,z2,z714,z6])],[(0,[z7,z0,z1167,z4,z5,z6]),(0,[z7,z0,z96,z763,z5,z6]),(0,[z7,z0,z4,z846,z5,z6]),(0,[z72,z7,z44,z0,z4,z6])],[(0,[z429,z7,z20,z0,z4,z6]),(0,[z7,z0,z2,z511,z5,z12])],[(0,[z7,z0,z1168,z4,z5,z6]),(0,[z7,z1169,z0,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1170]),(0,[z7,z169,z0,z4,z83,z140])]],
   [[(0,[z7,z0,z1171,z2,z4,z5]),(0,[z7,z0,z475,z2,z5,z513]),(0,[z7,z0,z605,z648,z5,z6])],[(0,[z214,z2,z4,z399,z55,z6]),(0,[z214,z7,z104,z4,z55,z6])],[(0,[z7,z35,z0,z2,z99,z5]),(0,[z63,z7,z20,z0,z4,z6])],[(0,[z156,z7,z0,z4,z5,z58]),(0,[z0,z1172,z2,z4,z5,z6]),(0,[z7,z51,z0,z348,z5,z6]),(0,[z7,z20,z0,z4,z9,z6])],[(0,[z7,z0,z2,z5,z1173,z6]),(0,[z7,z0,z2,z4,z1174,z6])],[(0,[z7,z0,z2,z938,z128,z6]),(0,[z7,z51,z0,z763,z5,z6])],[(0,[z7,z0,z4,z1175,z5,z6]),(0,[z7,z0,z2,z4,z1176,z5]),(0,[z7,z20,z0,z36,z241,z6])],[(0,[z7,z0,z4,z5,z249,z58]),(0,[z7,z1177,z0,z4,z5,z6])],[(0,[z24,z7,z2,z407,z136,z6]),(0,[z7,z20,z0,z4,z182,z6]),(0,[z1061,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z5,z1178]),(0,[z0,z2,z4,z856,z91,z6]),(0,[z7,z1179,z0,z4,z5,z6])],[(0,[z7,z0,z1180,z4,z5,z6]),(0,[z202,z0,z2,z447,z5,z6]),(0,[z7,z0,z475,z2,z4,z5]),(0,[z0,z2,z1181,z99,z5,z6]),(0,[z7,z0,z1182,z4,z5,z6]),(0,[z7,z235,z4,z15,z5,z6])],[(0,[z33,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z1183,z6]),(0,[z7,z20,z0,z4,z237,z6]),(0,[z7,z0,z2,z4,z36,z722])],[(0,[z7,z0,z4,z60,z402,z5])],[(1,[z7,z0,z2,z5,z719])],[(0,[z7,z0,z2,z4,z5,z1184]),(0,[z17,z64,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z735]),(0,[z7,z0,z2,z4,z1185,z6]),(0,[z1186,z476,z7,z0,z4,z6]),(0,[z72,z7,z0,z2,z250,z6]),(0,[z100,z7,z142,z2,z4,z5])],[(0,[z82,z0,z2,z4,z5,z323]),(0,[z7,z0,z2,z5,z513,z6]),(0,[z100,z7,z2,z99,z5,z6]),(0,[z145,z7,z2,z394,z5,z26]),(0,[z7,z20,z0,z4,z68,z6])]],
   [[(0,[z7,z20,z0,z4,z83,z6])],[(0,[z7,z824,z0,z4,z5,z6]),(0,[z7,z0,z49,z4,z407,z6]),(0,[z7,z0,z1187,z4,z5,z6]),(0,[z7,z0,z2,z4,z862,z6])],[(0,[z7,z0,z1188,z4,z5,z6]),(0,[z41,z2,z4,z87,z215,z6]),(0,[z0,z2,z4,z5,z1189,z6]),(0,[z7,z0,z4,z5,z1190,z6])],[(0,[z7,z1191,z0,z2,z4,z5]),(0,[z7,z0,z4,z1192,z5,z6]),(0,[z1186,z7,z0,z4,z5,z6])],[(0,[z7,z0,z2,z1193,z5,z6]),(0,[z7,z0,z2,z4,z5,z1194])],[(0,[z7,z0,z2,z5,z1195,z6]),(0,[z50,z7,z0,z4,z5,z699]),(0,[z7,z20,z0,z4,z276,z6]),(0,[z1196,z7,z0,z2,z4,z6]),(0,[z7,z0,z2,z10,z240,z218])],[(0,[z7,z0,z1197,z4,z5,z6]),(0,[z7,z0,z97,z5,z6,z286])],[(0,[z17,z0,z18,z3,z4,z5]),(0,[z7,z20,z0,z81,z4,z6]),(0,[z476,z0,z2,z4,z181,z6])],[(0,[z7,z1198,z0,z2,z5,z6]),(0,[z7,z801,z0,z170,z4,z6]),(0,[z138,z7,z20,z0,z4,z83]),(0,[z7,z0,z4,z1199,z5,z6]),(0,[z7,z0,z2,z4,z36,z586])],[(0,[z17,z111,z3,z4,z5,z6]),(0,[z7,z0,z2,z99,z5,z37])],[(0,[z7,z27,z191,z4,z5,z6])],[(0,[z45,z7,z20,z4,z215,z6]),(0,[z7,z0,z2,z4,z5,z1200])],[],[(0,[z7,z1201,z0,z2,z4,z6]),(0,[z7,z20,z0,z4,z790,z6]),(0,[z7,z0,z2,z28,z68,z12])],[(0,[z7,z1015,z0,z4,z5,z6]),(0,[z7,z2,z4,z215,z793,z6])],[(0,[z202,z306,z0,z2,z5,z6]),(0,[z145,z7,z142,z2,z108,z5]),(0,[z7,z0,z4,z5,z927,z6])]],
   [[(0,[z7,z0,z2,z4,z5,z1202]),(0,[z100,z7,z2,z4,z5,z248]),(0,[z0,z2,z154,z4,z181,z5]),(0,[z20,z850,z0,z4,z5,z6]),(1,[z7,z0,z4,z790,z6])],[(0,[z7,z0,z2,z4,z1203,z6])],[(0,[z7,z0,z1204,z4,z5,z6]),(0,[z214,z7,z4,z409,z55,z6]),(0,[z7,z169,z0,z4,z83,z6])],[(0,[z980,z7,z0,z2,z5,z6]),(0,[z0,z2,z4,z87,z571,z6]),(0,[z7,z801,z0,z4,z5,z6]),(0,[z7,z0,z2,z763,z5,z6]),(0,[z7,z0,z2,z5,z143,z719])],[(0,[z7,z0,z1205,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1206]),(0,[z7,z0,z4,z5,z1207,z6])],[(0,[z124,z7,z53,z4,z5,z6]),(0,[z177,z0,z475,z2,z4,z5]),(0,[z118,z7,z0,z475,z2,z5])],[(0,[z7,z0,z2,z4,z1208,z6]),(0,[z162,z0,z576,z2,z4,z6]),(0,[z7,z20,z0,z154,z4,z5]),(0,[z445,z0,z4,z256,z5,z6]),(0,[z7,z0,z4,z1209,z5,z6])],[(0,[z7,z1210,z0,z2,z5,z6]),(0,[z7,z0,z1,z4,z9,z6]),(0,[z7,z65,z839,z4,z5,z6]),(0,[z0,z2,z1181,z4,z5,z6])],[(0,[z7,z1211,z0,z4,z5,z6])],[(0,[z7,z910,z0,z4,z5,z6]),(0,[z7,z2,z4,z5,z1212,z6]),(0,[z7,z0,z1213,z4,z5,z6]),(0,[z214,z7,z4,z16,z55,z6]),(0,[z1214,z0,z2,z4,z5,z6])],[(0,[z7,z0,z2,z4,z402,z5]),(0,[z7,z0,z2,z5,z1215,z6])],[(0,[z7,z0,z2,z1216,z5,z6]),(0,[z7,z2,z4,z5,z1074,z6]),(0,[z7,z0,z4,z5,z790,z6]),(0,[z7,z0,z2,z5,z719,z6])],[(0,[z473,z7,z53,z4,z5,z6]),(0,[z7,z0,z4,z5,z1217,z6]),(0,[z7,z0,z2,z5,z1218,z6]),(0,[z7,z0,z2,z4,z407,z6]),(0,[z7,z20,z0,z4,z62,z6]),(0,[z7,z142,z0,z2,z5,z143])],[],[(0,[z7,z1219,z2,z4,z5,z6]),(0,[z7,z0,z1220,z2,z4,z5]),(0,[z72,z7,z0,z2,z636,z6]),(0,[z162,z0,z2,z4,z856,z6]),(0,[z7,z0,z10,z16,z240,z6]),(0,[z7,z0,z28,z5,z141,z12])],[(0,[z7,z0,z2,z4,z1221,z6]),(0,[z177,z0,z2,z4,z91,z6]),(0,[z7,z2,z4,z5,z6,z11]),(0,[z7,z0,z4,z5,z1222,z6]),(0,[z7,z20,z0,z4,z149,z6]),(0,[z7,z1223,z2,z4,z5,z6]),(0,[z72,z277,z7,z0,z2,z6])]],
   [[(0,[z7,z0,z2,z4,z1224,z6]),(0,[z7,z20,z0,z4,z83,z140])],[(0,[z24,z7,z20,z136,z5,z6]),(0,[z7,z20,z0,z10,z240,z6]),(0,[z7,z0,z2,z4,z83,z722])],[(0,[z7,z1225,z0,z4,z5,z6]),(0,[z72,z7,z0,z2,z83,z12])],[(0,[z7,z20,z0,z4,z301,z6]),(0,[z33,z0,z49,z4,z5,z6]),(0,[z7,z2,z4,z5,z877,z26]),(0,[z7,z0,z2,z4,z5,z1226])],[(0,[z7,z0,z2,z4,z1227,z6])],[(0,[z7,z51,z0,z578,z5,z6]),(0,[z7,z829,z0,z2,z4,z144]),(0,[z7,z0,z154,z4,z16,z5]),(0,[z145,z7,z4,z16,z5,z26]),(0,[z7,z20,z0,z4,z305,z6]),(0,[z1122,z7,z20,z0,z5,z6]),(0,[z7,z0,z1228,z4,z5,z6])],[(0,[z7,z0,z18,z2,z4,z5]),(0,[z202,z0,z123,z16,z5,z6]),(0,[z1229,z0,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z1230]),(0,[z118,z7,z0,z2,z5,z6]),(0,[z7,z0,z2,z4,z1231,z6]),(0,[z7,z2,z108,z5,z37,z12]),(0,[z7,z20,z0,z4,z5,z293]),(0,[z7,z20,z0,z232,z4,z6])],[(0,[z7,z2,z4,z5,z1232,z6])],[(0,[z7,z0,z47,z4,z5,z6]),(0,[z7,z0,z2,z302,z144,z6]),(0,[z7,z0,z53,z4,z125,z6]),(0,[z7,z2,z4,z793,z55,z6]),(0,[z7,z0,z4,z16,z497,z6])],[(0,[z7,z0,z2,z4,z30,z6]),(0,[z7,z0,z96,z47,z5,z6]),(0,[z7,z21,z657,z2,z4,z5])],[(0,[z7,z0,z2,z4,z34,z5]),(0,[z7,z35,z0,z2,z4,z36])],[(0,[z358,z7,z2,z4,z128,z6]),(0,[z7,z1233,z0,z4,z5,z6]),(0,[z7,z0,z39,z4,z16,z6])],[(0,[z358,z7,z4,z16,z5,z6]),(0,[z7,z0,z43,z4,z5,z6])],[(0,[z7,z0,z2,z4,z1234,z6]),(0,[z7,z4,z60,z5,z432,z6]),(0,[z820,z7,z20,z4,z5,z6]),(0,[z7,z0,z310,z4,z83,z6])],[(0,[z7,z0,z1235,z4,z5,z6]),(0,[z7,z0,z165,z4,z5,z6]),(0,[z7,z142,z0,z2,z5,z338]),(0,[z7,z0,z4,z36,z1073,z6]),(0,[z7,z20,z0,z4,z245,z6])],[(0,[z7,z0,z2,z4,z1236,z6]),(0,[z7,z1237,z0,z4,z5,z6])]],
   [[(0,[z358,z7,z366,z4,z5,z6]),(0,[z24,z7,z49,z136,z5,z6]),(0,[z7,z0,z196,z397,z4,z5])],[(0,[z7,z0,z2,z1238,z5,z6]),(0,[z72,z202,z7,z20,z0,z6]),(0,[z7,z51,z0,z47,z5,z6]),(0,[z7,z0,z4,z833,z5,z6]),(0,[z100,z7,z2,z4,z5,z37])],[(0,[z7,z0,z1239,z4,z5,z6]),(0,[z0,z2,z28,z5,z200,z12])],[(0,[z7,z0,z80,z4,z5,z6]),(0,[z7,z0,z4,z1240,z5,z6]),(0,[z476,z24,z7,z0,z2,z6])],[(0,[z50,z7,z0,z4,z9,z6])],[(0,[z100,z7,z4,z5,z141,z6])],[(0,[z72,z7,z0,z2,z206,z6]),(0,[z7,z0,z2,z4,z5,z1241]),(0,[z7,z0,z96,z97,z5,z6]),(0,[z7,z20,z0,z4,z410,z6]),(0,[z835,z20,z0,z4,z5,z6])],[(0,[z42,z395,z0,z2,z91,z6]),(0,[z7,z0,z2,z4,z83,z457])],[(0,[z7,z0,z1242,z4,z5,z6]),(0,[z7,z0,z2,z4,z1243,z6]),(0,[z7,z1244,z0,z2,z5,z6]),(0,[z7,z0,z2,z4,z1245,z6]),(0,[z7,z0,z4,z1246,z5,z6])],[(0,[z7,z446,z64,z2,z4,z6]),(0,[z7,z1247,z2,z4,z5,z6]),(0,[z24,z7,z2,z136,z5,z25]),(0,[z7,z0,z475,z104,z4,z5])],[(0,[z7,z0,z2,z4,z1248,z6]),(0,[z7,z20,z0,z626,z4,z6]),(0,[z7,z414,z0,z4,z16,z6]),(0,[z7,z0,z2,z394,z5,z6]),(0,[z7,z0,z2,z240,z5,z248]),(0,[z7,z20,z0,z4,z178,z6]),(0,[z7,z0,z1249,z4,z5,z6])],[(0,[z7,z1250,z2,z4,z5,z6]),(0,[z7,z1011,z2,z4,z5,z6]),(0,[z7,z0,z4,z237,z9,z6])],[(0,[z7,z20,z0,z5,z302,z6]),(0,[z7,z0,z2,z1251,z5,z6])],[(0,[z7,z1252,z0,z4,z5,z6]),(0,[z145,z7,z2,z4,z5,z635]),(0,[z7,z0,z4,z5,z98,z67]),(0,[z204,z129,z0,z4,z5,z6])],[(0,[z7,z0,z4,z1253,z5,z6]),(0,[z7,z359,z2,z4,z215,z6]),(0,[z0,z2,z4,z5,z6,z1254]),(0,[z7,z0,z4,z16,z5,z1028]),(0,[z50,z7,z0,z4,z9,z58])],[(0,[z1214,z0,z2,z99,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 511) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 511).take 508) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1019).take 269) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1288)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [511, 508, 269] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 155).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 155).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 313).take 163).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 476).take 36).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [155, 158, 163, 36] = true :=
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

end PEqualNP.Outside.L_meta_88621

theorem PEqualNP.Outside.L_meta_88621 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033216 * 2 ^ 32 + 3925909504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033216 * 2 ^ 32 + 3925909504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88621.solve