import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91428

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
  Nat.testBit (3900737664 * 2 ^ 32 + 2692743168) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8410400eedbbb775#64 ++ 0x48410400eedbbb77#64 ++ 0xdffefc1fffffffff#64 ++ 0xfdffefc1ffffffff#64 : BitVec 256),
   (0x524825e176ddf0b3#64 ++ 0x2524825e176ddf0b#64 ++ 0xef5d7fe1fffff0f7#64 ++ 0xeef5d7fe1fffff0f#64 : BitVec 256),
   (0x310516f61b86dbd0#64 ++ 0xe310516f61b86dbd#64 ++ 0xf6ebbffe1f87fffb#64 ++ 0x7f6ebbffe1f87fff#64 : BitVec 256),
   (0xf0c30f7ba3e87d00#64 ++ 0x1f0c30f7ba3e87d0#64 ++ 0x7bf7d7ffe3f87f0d#64 ++ 0xb7bf7d7ffe3f87f0#64 : BitVec 256),
   (0x0fc0fbbdfc006ee0#64 ++ 0x00fc0fbbdfc006ee#64 ++ 0xfcfbe7fffc007ffe#64 ++ 0x3fcfbe7fffc007ff#64 : BitVec 256),
   (0x003fffdfdf770000#64 ++ 0x0003fffdfdf77000#64 ++ 0x7f7dffffffff800f#64 ++ 0xc7f7dffffffff800#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 8]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0034d00408020000 0x00034d0040802000 0x0000000000000000 0x0000000000000000

def z1 : W := mkw 0x003fffdfdf770000 0x0003fffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z2 : W := mkw 0x0fc0fbbdfc006ee0 0x00fc0fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z3 : W := mkw 0x310516f61b86dbd0 0xe310516f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z4 : W := mkw 0x524825e176ddf0b3 0x2524825e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z5 : W := mkw 0x8410400eedbbb775 0x48410400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z6 : W := mkw 0xf0c30f7ba3e87d00 0x1f0c30f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z7 : W := mkw 0x010012b61982dbd0 0x4010012b61982dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z8 : W := mkw 0x8fd0fbbffdbbfff5 0x48fd0fbbffdbbfff 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x4248210164592023 0x0424821016459202 0x09144001e0780004 0x809144001e078000

def z10 : W := mkw 0xc0c20909a0682400 0x1c0c20909a068240 0x09144001e0780004 0x809144001e078000

def z11 : W := mkw 0x01c01bbdb8006ec0 0x001c01bbdb8006ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z12 : W := mkw 0xf1c71fffbbeeffd0 0xff1c71fffbbeeffd 0xffffffffffffffff 0xffffffffffffffff

def z13 : W := mkw 0x3105ffffdf86dbd0 0xe3105ffffdf86dbd 0xfefbffffff87ffff 0x7fefbffffff87fff

def z14 : W := mkw 0x524000202088f0b3 0x2524000202088f0b 0x80000000000070f0 0x280000000000070f

def z15 : W := mkw 0x734d37f77fdffbf3 0xe734d37f77fdffbf 0xffffffffffffffff 0xffffffffffffffff

def z16 : W := mkw 0x0037fb9fdd220000 0x00037fb9fdd22000 0x7c79e7fffc00000e 0x07c79e7fffc00000

def z17 : W := mkw 0x8010000201bb9115 0x48010000201bb911 0x0304180003ff8001 0xc0304180003ff800

def z18 : W := mkw 0xf003044203e81100 0x1f003044203e8110 0x0304100003f80001 0x80304100003f8000

def z19 : W := mkw 0x803fffdfffff3500 0x0803fffdfffff350 0x7fffffffffffff0f 0xf7fffffffffffff0

def z20 : W := mkw 0x4ec8e909e4592423 0x04ec8e909e459242 0x09144001e0780004 0x809144001e078000

def z21 : W := mkw 0x5008044002dd9013 0x25008044002dd901 0x0304180003ff8001 0xc0304180003ff800

def z22 : W := mkw 0x503f044203ff9013 0x2503f044203ff901 0x0304180003ff8001 0xc0304180003ff800

def z23 : W := mkw 0x5000044002c81000 0x05000044002c8100 0x0304100003f80001 0x80304100003f8000

def z24 : W := mkw 0xffc3ffffffe87fe0 0x1ffc3ffffffe87fe 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z25 : W := mkw 0xffc30f7ba3e87fe0 0x1ffc30f7ba3e87fe 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z26 : W := mkw 0x100004e01284d090 0x2100004e01284d09 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z27 : W := mkw 0x84104008e4392425 0x084104008e439242 0x09144001e0780004 0x809144001e078000

def z28 : W := mkw 0x0fc0fbbd98004ec0 0x00fc0fbbd98004ec 0x30a383fe00000f08 0x130a383fe00000f0

def z29 : W := mkw 0x010012b418004ac0 0x0010012b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z30 : W := mkw 0x0400400cec002660 0x00400400cec00266 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z31 : W := mkw 0x310516f012044880 0xa310516f01204488 0x200103e000000000 0x0200103e00000000

def z32 : W := mkw 0x003f044203770000 0x0003f04420377000 0x0304180003ff8001 0xc0304180003ff800

def z33 : W := mkw 0x003ae90fcd730000 0x0003ae90fcd73000 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z34 : W := mkw 0x8410400e89220744 0x48410400e8922074 0x10a2801e00000f08 0x110a2801e00000f0

def z35 : W := mkw 0xb51556feffbffff5 0xeb51556feffbffff 0xffffffffffffffff 0xffffffffffffffff

def z36 : W := mkw 0xf0c0002aa1a87d00 0x1f0c0002aa1a87d0 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z37 : W := mkw 0x00c00b39a0006c00 0x000c00b39a0006c0 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z38 : W := mkw 0x0fffffffff776ee0 0x00fffffffff776ee 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x524b2ffbf7fdf0b3 0x2524b2ffbf7fdf0b 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z40 : W := mkw 0x534837f57eddfaf3 0x2534837f57eddfaf 0xffffffffffffffff 0xffffffffffffffff

def z41 : W := mkw 0x0d80fb9ddc000e40 0x00d80fb9ddc000e4 0x7cfbe7fffc000f0e 0x17cfbe7fffc000f0

def z42 : W := mkw 0x524825e112444082 0x2524825e11244408 0x200103e000000000 0x0200103e00000000

def z43 : W := mkw 0x01041084180682d0 0xe01041084180682d 0x840828001c0780f2 0x4840828001c0780f

def z44 : W := mkw 0x3001067203805900 0x0300106720380590 0x72e397fe03807f09 0x372e397fe03807f0

def z45 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z46 : W := mkw 0x5248046022ddf0b3 0x25248046022ddf0b 0x8304180003fff0f1 0xe8304180003fff0f

def z47 : W := mkw 0x000516d61b060000 0x0000516d61b06000 0x7669bffe1f87800b 0x47669bffe1f87800

def z48 : W := mkw 0x0010400ecd330000 0x00010400ecd33000 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z49 : W := mkw 0x3005044203869110 0xe300504420386911 0x0200180003878001 0x4020018000387800

def z50 : W := mkw 0x313fffffdff7dbd0 0xe313fffffdff7dbd 0xffffffffffffffff 0xffffffffffffffff

def z51 : W := mkw 0x710d16f61bdfdbd3 0xe710d16f61bdfdbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z52 : W := mkw 0x000825c156550000 0x0000825c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z53 : W := mkw 0xf2cb2ffbf7fdfdb3 0x3f2cb2ffbf7fdfdb 0xffffffffffffffff 0xffffffffffffffff

def z54 : W := mkw 0xf0c0002020887d00 0x1f0c0002020887d0 0x0082000000007f00 0x30082000000007f0

def z55 : W := mkw 0x527cf5e57edff0b3 0x2527cf5e57edff0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z56 : W := mkw 0x0f00f0845c0002e0 0x00f00f0845c0002e 0x840820001c0000f2 0x0840820001c0000f

def z57 : W := mkw 0xa0830f5b83600d00 0x1a0830f5b83600d0 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z58 : W := mkw 0x024021a1740060a0 0x0024021a1740060a 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z59 : W := mkw 0x003fffdfffffb031 0x0003fffdfffffb03 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z60 : W := mkw 0x0ffafbbdfc716ee0 0x00ffafbbdfc716ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z61 : W := mkw 0x0037da1e89220000 0x00037da1e8922000 0x1020801e00000008 0x01020801e0000000

def z62 : W := mkw 0x843fffdfffffb775 0x4843fffdfffffb77 0xffffffffffffffff 0xffffffffffffffff

def z63 : W := mkw 0x0dc0db3da8006e40 0x00dc0db3da8006e4 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z64 : W := mkw 0x02082080541580b3 0x202082080541580b 0x840828001c0780f2 0x4840828001c0780f

def z65 : W := mkw 0x8437da1e89220744 0x48437da1e8922074 0x10a2801e00000f08 0x110a2801e00000f0

def z66 : W := mkw 0xd64825e176ddf7f7 0x6d64825e176ddf7f 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z67 : W := mkw 0x003cf0845c170000 0x0003cf0845c17000 0x040828001c078002 0x4040828001c07800

def z68 : W := mkw 0x0ffcfbbdfc176ee0 0x00ffcfbbdfc176ee 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z69 : W := mkw 0x000000066d9bb371 0x4000000066d9bb37 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z70 : W := mkw 0x041040044c138275 0x4041040044c13827 0x840828001c0780f2 0x4840828001c0780f

def z71 : W := mkw 0x70c30f7102404800 0x170c30f710240480 0x200103e000000000 0x0200103e00000000

def z72 : W := mkw 0xf0f7df7fabea7d00 0x1f0f7df7fabea7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z73 : W := mkw 0x5bc8bff112444882 0x25bc8bff11244488 0x200103e000000000 0x0200103e00000000

def z74 : W := mkw 0x5fc8fffdfeddfef3 0x25fc8fffdfeddfef 0xffffffffffffffff 0xffffffffffffffff

def z75 : W := mkw 0x2105121609020b40 0xc2105121609020b4 0x10a2801e00000f08 0x110a2801e00000f0

def z76 : W := mkw 0x100004e0769df0b1 0x2100004e0769df0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z77 : W := mkw 0x0fc00b39a0006ee0 0x00fc00b39a0006ee 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z78 : W := mkw 0x8010000609bb9355 0x48010000609bb935 0xd7eebc1e1ffffffb 0xfd7eebc1e1ffffff

def z79 : W := mkw 0x003cf08edd370000 0x0003cf08edd37000 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z80 : W := mkw 0xf0c30d4ba3e83500 0x1f0c30d4ba3e8350 0x0b145001e3f80005 0x80b145001e3f8000

def z81 : W := mkw 0x31c51fffbb86ffd0 0xe31c51fffbb86ffd 0xfefbffffff87ffff 0x7fefbffffff87fff

def z82 : W := mkw 0x0000000044110000 0x0000000004411000 0x4f5c7c01ffff8007 0xc4f5c7c01ffff800

def z83 : W := mkw 0x3ffffffffff7fff0 0xe3ffffffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z84 : W := mkw 0x300106760b82db50 0x4300106760b82db5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z85 : W := mkw 0xf4d34f7feffbff75 0x5f4d34f7feffbff7 0xffffffffffffffff 0xffffffffffffffff

def z86 : W := mkw 0x0000fb9ddc000000 0x00000fb9ddc00000 0x7c79e7fffc00000e 0x07c79e7fffc00000

def z87 : W := mkw 0x010516f61b064ac0 0x0010516f61b064ac 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z88 : W := mkw 0x527ffffffffff0b3 0x2527ffffffffff0b 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z89 : W := mkw 0x0bc0bbb1740068a0 0x00bc0bbb1740068a 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z90 : W := mkw 0x524825e132cc7082 0x2524825e132cc708 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z91 : W := mkw 0x0bc0bbb110004880 0x00bc0bbb11000488 0x200103e000000000 0x0200103e00000000

def z92 : W := mkw 0x5040056122c87000 0x05040056122c8700 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z93 : W := mkw 0x8d90da1eedbbbf75 0x48d90da1eedbbbf7 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z94 : W := mkw 0xc0c30f5ba3682400 0x1c0c30f5ba368240 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z95 : W := mkw 0x0008ffddde550000 0x00008ffddde55000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z96 : W := mkw 0x0f3fffdfdf7702e0 0x00f3fffdfdf7702e 0xff7dffffffff80ff 0xcff7dffffffff80f

def z97 : W := mkw 0x00071fdf9b660000 0x000071fdf9b66000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z98 : W := mkw 0x013fffdfdf7782d0 0xe013fffdfdf7782d 0xff7dffffffff80ff 0xcff7dffffffff80f

def z99 : W := mkw 0x003ae909c4710000 0x0003ae909c471000 0x09144001e0780004 0x809144001e078000

def z100 : W := mkw 0x310000200080dbd0 0xe310000200080dbd 0x8082000000007ff0 0x38082000000007ff

def z101 : W := mkw 0xf0c70f7ba3eefd10 0xff0c70f7ba3eefd1 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z102 : W := mkw 0x3d85defe9b86dfd0 0xe3d85defe9b86dfd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z103 : W := mkw 0x8000000aa1a83500 0x08000000aa1a8350 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z104 : W := mkw 0xd65865effffff7f7 0x6d65865effffff7f 0xffffffffffffffff 0xffffffffffffffff

def z105 : W := mkw 0xffcbfffffffdfff3 0x3ffcbfffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z106 : W := mkw 0x40c2090100400000 0x140c209010040000 0x0000000000000000 0x0000000000000000

def z107 : W := mkw 0x8400400cec88b775 0x48400400cec88b77 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z108 : W := mkw 0x000825c176ddb031 0x0000825c176ddb03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z109 : W := mkw 0x525865effffff0b3 0x2525865effffff0b 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z110 : W := mkw 0x8000000020883500 0x0800000002088350 0x0082000000007f00 0x30082000000007f0

def z111 : W := mkw 0x0000000408000240 0x0000000040800024 0xd4eaa41e1c007ffa 0x3d4eaa41e1c007ff

def z112 : W := mkw 0x50c00f79a2c87c00 0x050c00f79a2c87c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z113 : W := mkw 0x0037000201220000 0x0003700020122000 0x0000000000000000 0x0000000000000000

def z114 : W := mkw 0x5048056122ddf013 0x25048056122ddf01 0x6b555fe1e3fff005 0xe6b555fe1e3fff00

def z115 : W := mkw 0x0f00f2b45c004ae0 0x00f00f2b45c004ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z116 : W := mkw 0xf00b044203fd9113 0x3f00b044203fd911 0x0304180003ff8001 0xc0304180003ff800

def z117 : W := mkw 0xf0ffffffffff7d00 0x1f0ffffffffff7d0 0x7fffffffffffff0f 0xf7fffffffffffff0

def z118 : W := mkw 0xb51556fe9ba6dfd4 0xeb51556fe9ba6dfd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z119 : W := mkw 0x5fc0fbbdfc88fef3 0x25fc0fbbdfc88fef 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z120 : W := mkw 0x000516d61b869350 0x4000516d61b86935 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z121 : W := mkw 0x2005000201020100 0xc200500020102010 0x0000000000000000 0x0000000000000000

def z122 : W := mkw 0xb10516febbaeffd0 0xeb10516febbaeffd 0xffffffffffffffff 0xffffffffffffffff

def z123 : W := mkw 0x0000054102400000 0x0000005410240000 0x6b5557e1e3f80005 0x86b5557e1e3f8000

def z124 : W := mkw 0x427ae909e4792023 0x0427ae909e479202 0x09144001e0780004 0x809144001e078000

def z125 : W := mkw 0x840000002088b775 0x4840000002088b77 0x8082000000007ff0 0x38082000000007ff

def z126 : W := mkw 0xa0c30b3ba1206d00 0x1a0c30b3ba1206d0 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z127 : W := mkw 0x0410400eed332660 0x00410400eed33266 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z128 : W := mkw 0x024021a110004080 0x0024021a11000408 0x200103e000000000 0x0200103e00000000

def z129 : W := mkw 0x0f00f08cfc0026e0 0x00f00f08cfc0026e 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z130 : W := mkw 0x100825e156d5d090 0x2100825e156d5d09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z131 : W := mkw 0x1000046002805000 0x0100004600280500 0x624117e003807001 0x2624117e00380700

def z132 : W := mkw 0x8410400880200404 0x0841040088020040 0x0000000000000000 0x0000000000000000

def z133 : W := mkw 0xc4d2490fedfbb775 0x5c4d2490fedfbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z134 : W := mkw 0x527f25e377fff0b3 0x2527f25e377fff0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z135 : W := mkw 0x0d80da1c88000e40 0x00d80da1c88000e4 0x10a2801e00000f08 0x110a2801e00000f0

def z136 : W := mkw 0xd018044203ff9117 0x6d018044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z137 : W := mkw 0x061860845c1782f7 0x6061860845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z138 : W := mkw 0x70c0002000004800 0x170c000200000480 0x0000000000000000 0x0000000000000000

def z139 : W := mkw 0x0dbfffdfdf770e40 0x00dbfffdfdf770e4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z140 : W := mkw 0x4fc8fbbdfc596ee3 0x04fc8fbbdfc596ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z141 : W := mkw 0x0400000020002660 0x0040000002000266 0x8082000000007ff0 0x38082000000007ff

def z142 : W := mkw 0x3100002000004880 0xa310000200000488 0x0000000000000000 0x0000000000000000

def z143 : W := mkw 0x0000000000809010 0x0000000000080901 0xc6483c001f87f0f3 0x6c6483c001f87f0f

def z144 : W := mkw 0xf4d34f7be7f97d25 0x1f4d34f7be7f97d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z145 : W := mkw 0x0ec0e909e4002420 0x00ec0e909e400242 0x08104001e0000004 0x008104001e000000

def z146 : W := mkw 0x0000218154000000 0x0000021815400000 0x6c5967e1fc000006 0x06c5967e1fc00000

def z147 : W := mkw 0x3137defe9ba6dbd0 0xe3137defe9ba6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z148 : W := mkw 0xf03f044203ff1100 0x1f03f044203ff110 0x0304180003ff8001 0xc0304180003ff800

def z149 : W := mkw 0x70efbff112444800 0x170efbff11244480 0x200103e000000000 0x0200103e00000000

def z150 : W := mkw 0x0010fb9fdd330000 0x00010fb9fdd33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z151 : W := mkw 0xf1c71ffbb3ec7d80 0xbf1c71ffbb3ec7d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z152 : W := mkw 0x0000129418000000 0x0000012941800000 0x7469a7fe1c00000a 0x07469a7fe1c00000

def z153 : W := mkw 0xf1c000202088ffd0 0xff1c000202088ffd 0x8082000000007ff0 0x38082000000007ff

def z154 : W := mkw 0x0fc0402cec006ee0 0x00fc0402cec006ee 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z155 : W := mkw 0x0fc0f98dfc0026e0 0x00fc0f98dfc0026e 0x8c186001fc0000f6 0x08c186001fc0000f

def z156 : W := mkw 0x0008210144510000 0x0000821014451000 0x09144001e0780004 0x809144001e078000

def z157 : W := mkw 0x524825e112ddd093 0x2524825e112ddd09 0x23051be003ff8001 0xc23051be003ff800

def z158 : W := mkw 0xd450456feffbf775 0x4d450456feffbf77 0xffffffffffffffff 0xffffffffffffffff

def z159 : W := mkw 0x000000006499b031 0x0000000006499b03 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z160 : W := mkw 0x00030f5b83600000 0x000030f5b8360000 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z161 : W := mkw 0xf1c31fffbbe87fc0 0x1f1c31fffbbe87fc 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z162 : W := mkw 0x524d37f77fdff0b3 0x2524d37f77fdff0b 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z163 : W := mkw 0x5240056122c8f0b3 0x25240056122c8f0b 0xeb5557e1e3f870f5 0xaeb5557e1e3f870f

def z164 : W := mkw 0x00ffffffff776c00 0x000ffffffff776c0 0x7fffffffffffff0f 0xf7fffffffffffff0

def z165 : W := mkw 0x000b2fdbd7750000 0x0000b2fdbd775000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z166 : W := mkw 0x000000a010004080 0x0000000a01000408 0xe44927e01c0070f2 0x2e44927e01c0070f

def z167 : W := mkw 0x0003ffdfdf600000 0x00003ffdfdf60000 0x7f7df7fffff8000f 0x87f7df7fffff8000

def z168 : W := mkw 0x00c30f7ba3606c00 0x000c30f7ba3606c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z169 : W := mkw 0xf0c20929a0e87d00 0x1f0c20929a0e87d0 0x09964001e0787f04 0xb09964001e0787f0

def z170 : W := mkw 0xf043056323e87100 0x1f043056323e8710 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z171 : W := mkw 0x000004c012040000 0x0000004c01204000 0x66493fe01f878003 0x466493fe01f87800

def z172 : W := mkw 0x003f444ecf770000 0x0003f444ecf77000 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z173 : W := mkw 0x313df6f65f97dbd0 0xe313df6f65f97dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z174 : W := mkw 0xf0c0056122c87d00 0x1f0c0056122c87d0 0x6bd757e1e3f87f05 0xb6bd757e1e3f87f0

def z175 : W := mkw 0x310516560b869b50 0xe310516560b869b5 0x12a2981e03878f09 0x512a2981e03878f0

def z176 : W := mkw 0x80c00b3ba1a87d00 0x080c00b3ba1a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z177 : W := mkw 0xa515521e89220f44 0xca515521e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z178 : W := mkw 0x5040056102404000 0x0504005610240400 0x200103e000000000 0x0200103e00000000

def z179 : W := mkw 0x2137da1e89220b40 0xc2137da1e89220b4 0x10a2801e00000f08 0x110a2801e00000f0

def z180 : W := mkw 0x024821a17415e0b3 0x2024821a17415e0b 0xec596fe1fc07f0f6 0x6ec596fe1fc07f0f

def z181 : W := mkw 0x0000000609829350 0x4000000060982935 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z182 : W := mkw 0x351556f65f97dbf5 0xe351556f65f97dbf 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z183 : W := mkw 0xf2c30f7ba3e8fdb3 0x3f2c30f7ba3e8fdb 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z184 : W := mkw 0x020825c1565580b3 0x2020825c1565580b 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z185 : W := mkw 0x002fbfd71b460000 0x0002fbfd71b46000 0x7669bffe1f87800b 0x47669bffe1f87800

def z186 : W := mkw 0x303fffdfdff79110 0xe303fffdfdff7911 0x7f7dffffffff800f 0xc7f7dffffffff800

def z187 : W := mkw 0x110016f41a84dad0 0x2110016f41a84dad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z188 : W := mkw 0x8d90da1e89220f44 0x48d90da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z189 : W := mkw 0xc4d24909e4792425 0x1c4d24909e479242 0x09144001e0780004 0x809144001e078000

def z190 : W := mkw 0x843fffdfdf770744 0x4843fffdfdf77074 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z191 : W := mkw 0xb510402eedbbfff5 0xeb510402eedbbfff 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z192 : W := mkw 0x507fffffffff7000 0x0507fffffffff700 0x7f7dfffffffff00f 0xe7f7dfffffffff00

def z193 : W := mkw 0x1000044002849010 0x2100004400284901 0x0200180003878001 0x4020018000387800

def z194 : W := mkw 0x024021a17499f0b1 0x0024021a17499f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z195 : W := mkw 0x0000000020883000 0x0000000002088300 0x4b545401e3f87005 0xa4b545401e3f8700

def z196 : W := mkw 0x524825e132ccf0b3 0x2524825e132ccf0b 0xa00103e0000070f0 0x2a00103e0000070f

def z197 : W := mkw 0x4040010120482000 0x0404001012048200 0x09144001e0780004 0x809144001e078000

def z198 : W := mkw 0x0efae909e4712420 0x00efae909e471242 0x09144001e0780004 0x809144001e078000

def z199 : W := mkw 0x841556deffbfb775 0x4841556deffbfb77 0xffffffffffffffff 0xffffffffffffffff

def z200 : W := mkw 0x002fbfd112440000 0x0002fbfd11244000 0x200103e000000000 0x0200103e00000000

def z201 : W := mkw 0x724927f377ddf9b3 0x2724927f377ddf9b 0xffffffffffffffff 0xffffffffffffffff

def z202 : W := mkw 0x024825e1765560a0 0x0024825e1765560a 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z203 : W := mkw 0x504825e176dd7000 0x0504825e176dd700 0x6f5d7fe1fffff007 0xe6f5d7fe1fffff00

def z204 : W := mkw 0x0010000201330000 0x0001000020133000 0x0304180003ff8001 0xc0304180003ff800

def z205 : W := mkw 0xf1c30f7ba3e8ffd0 0xff1c30f7ba3e8ffd 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z206 : W := mkw 0xf0c30a3aa1a87d00 0x1f0c30a3aa1a87d0 0x10a2801e00007f08 0x310a2801e00007f0

def z207 : W := mkw 0x8010000000390005 0x0801000000039000 0x0104000000780000 0x8010400000078000

def z208 : W := mkw 0x5008044002440002 0x2500804400244000 0x0000000000000000 0x0000000000000000

def z209 : W := mkw 0xa0830a1a81200d00 0x1a0830a1a81200d0 0x10a2801e00000f08 0x110a2801e00000f0

def z210 : W := mkw 0x527fffffdf774082 0x2527fffffdf77408 0x7f7dffffffff800f 0xc7f7dffffffff800

def z211 : W := mkw 0x003aedc9d6750000 0x0003aedc9d675000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z212 : W := mkw 0x0feffffdfe446ee0 0x00feffffdfe446ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z213 : W := mkw 0x003fffd9d6750000 0x0003fffd9d675000 0x291543e1e0780004 0x8291543e1e078000

def z214 : W := mkw 0x300516f61b865900 0x0300516f61b86590 0x76ebbffe1f87ff0b 0x776ebbffe1f87ff0

def z215 : W := mkw 0x003cf5c55e570000 0x0003cf5c55e57000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z216 : W := mkw 0x0000023000004800 0x0000002300000480 0x70e387fe00007f08 0x370e387fe00007f0

def z217 : W := mkw 0xd040056ba3e87500 0x0d040056ba3e8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z218 : W := mkw 0x003f16d61b770000 0x0003f16d61b77000 0x776dbffe1fff800b 0xc776dbffe1fff800

def z219 : W := mkw 0x0003044203600000 0x0000304420360000 0x0304100003f80001 0x80304100003f8000

def z220 : W := mkw 0x843ae90fedfbb775 0x4843ae90fedfbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z221 : W := mkw 0x564865edfeddf6f3 0x2564865edfeddf6f 0xffffffffffffffff 0xffffffffffffffff

def z222 : W := mkw 0x00134f5fcf730000 0x000134f5fcf73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z223 : W := mkw 0x0ec0fb9dfc002420 0x00ec0fb9dfc00242 0x7c79e7fffc00000e 0x07c79e7fffc00000

def z224 : W := mkw 0xf003044aa3e83500 0x1f003044aa3e8350 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z225 : W := mkw 0x50430f7ba3e87000 0x050430f7ba3e8700 0x7b75d7ffe3f8700d 0xa7b75d7ffe3f8700

def z226 : W := mkw 0x3001044203801100 0x0300104420380110 0x0200100003800001 0x0020010000380000

def z227 : W := mkw 0x0004000000068010 0xe000400000006801 0x0000080000078000 0x4000008000007800

def z228 : W := mkw 0x027fffffff7760a0 0x0027fffffff7760a 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z229 : W := mkw 0xf0c30f7303e85900 0x1f0c30f7303e8590 0x230513e003f80001 0x8230513e003f8000

def z230 : W := mkw 0x000d37d75f570000 0x0000d37d75f57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z231 : W := mkw 0x0001065203000000 0x0000106520300000 0x726197fe03800009 0x0726197fe0380000

def z232 : W := mkw 0x4248210100400002 0x0424821010040000 0x0000000000000000 0x0000000000000000

def z233 : W := mkw 0x300106f21384d990 0x2300106f21384d99 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z234 : W := mkw 0x803f044203ff9115 0x4803f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z235 : W := mkw 0x8fc000202088fff5 0x48fc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z236 : W := mkw 0x0fc8fffdfe556ee0 0x00fc8fffdfe556ee 0xffffffffffffffff 0xffffffffffffffff

def z237 : W := mkw 0x503fffdfdfff9013 0x2503fffdfdfff901 0x7f7dffffffff800f 0xc7f7dffffffff800

def z238 : W := mkw 0x2100000000000b40 0xc2100000000000b4 0x0082000000000f00 0x10082000000000f0

def z239 : W := mkw 0x0100121408000a40 0x00100121408000a4 0x10a2801e00000f08 0x110a2801e00000f0

def z240 : W := mkw 0x2105121000000800 0x8210512100000080 0x0000000000000000 0x0000000000000000

def z241 : W := mkw 0xd0c20d69a2e87400 0x1d0c20d69a2e8740 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z242 : W := mkw 0x0fc0fbb9f4006ca0 0x00fc0fbb9f4006ca 0x281143e1e0000004 0x0281143e1e000000

def z243 : W := mkw 0x051450845c1782f5 0xe051450845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z244 : W := mkw 0x0400fb9dfc002660 0x00400fb9dfc00266 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z245 : W := mkw 0x001556dedf370000 0x0001556dedf37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z246 : W := mkw 0x8410400ae5b93525 0x08410400ae5b9352 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z247 : W := mkw 0x500825c156dd9013 0x2500825c156dd901 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z248 : W := mkw 0x524025e176c870a0 0x0524025e176c870a 0xef5d77e1fff870f7 0xaef5d77e1fff870f

def z249 : W := mkw 0xf4d34f7fabea7f44 0x5f4d34f7fabea7f4 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z250 : W := mkw 0xb415444eefbfb775 0xeb415444eefbfb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z251 : W := mkw 0x8fd0fbbdfc396ee5 0x08fd0fbbdfc396ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z252 : W := mkw 0xf0ff0f7ba3ff7d00 0x1f0ff0f7ba3ff7d0 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z253 : W := mkw 0x8010400ecdbb9115 0x48010400ecdbb911 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z254 : W := mkw 0x0f10f0845c1382f5 0x40f10f0845c1382f 0x840828001c0780f2 0x4840828001c0780f

def z255 : W := mkw 0x734d37f112444882 0xa734d37f11244488 0x200103e000000000 0x0200103e00000000

def z256 : W := mkw 0x803fffdfdfff9115 0x4803fffdfdfff911 0x7f7dffffffff800f 0xc7f7dffffffff800

def z257 : W := mkw 0xf0d30f7ba3fbfd15 0x5f0d30f7ba3fbfd1 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z258 : W := mkw 0x002fbfd156550000 0x0002fbfd15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z259 : W := mkw 0xf2c825e176ddfdb3 0x3f2c825e176ddfdb 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z260 : W := mkw 0xb001067aa3a87d00 0x0b001067aa3a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z261 : W := mkw 0x0037da1ecd330000 0x00037da1ecd33000 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z262 : W := mkw 0x030c30845c1782f3 0xe030c30845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z263 : W := mkw 0x8410400cec3ba675 0x48410400cec3ba67 0x8d1c6801fc7f80f6 0xc8d1c6801fc7f80f

def z264 : W := mkw 0xc6586109e4792427 0x0c6586109e479242 0x09144001e0780004 0x809144001e078000

def z265 : W := mkw 0x0f08f0845c1582f3 0x20f08f0845c1582f 0x840828001c0780f2 0x4840828001c0780f

def z266 : W := mkw 0x0fc0fbb55c004ae0 0x00fc0fbb55c004ae 0xa40923e01c0000f2 0x0a40923e01c0000f

def z267 : W := mkw 0x5040056166d9f031 0x05040056166d9f03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z268 : W := mkw 0x034033b57c006ae0 0x0034033b57c006ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z269 : W := mkw 0xcfc2fbbdfc686ee0 0x1cfc2fbbdfc686ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z270 : W := mkw 0x0fc0002020006ee0 0x00fc0002020006ee 0x8082000000007ff0 0x38082000000007ff

def z271 : W := mkw 0x3fc5ffffff86fff0 0xe3fc5ffffff86fff 0xfefbffffff87ffff 0x7fefbffffff87fff

def z272 : W := mkw 0x041040064d939375 0x4041040064d93937 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z273 : W := mkw 0x5ffffffffffffef3 0x25ffffffffffffef 0xffffffffffffffff 0xffffffffffffffff

def z274 : W := mkw 0x526fbff112444082 0x2526fbff11244408 0x200103e000000000 0x0200103e00000000

def z275 : W := mkw 0x003a000000710000 0x0003a00000071000 0x0104000000780000 0x8010400000078000

def z276 : W := mkw 0x0040012120006000 0x0004001212000600 0x685147e1e0007004 0x2685147e1e000700

def z277 : W := mkw 0x003f25c357770000 0x0003f25c35777000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z278 : W := mkw 0xf0d34f7feffb7d00 0x1f0d34f7feffb7d0 0x7fffffffffffff0f 0xf7fffffffffffff0

def z279 : W := mkw 0x0fc012b438006ee0 0x00fc012b438006ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z280 : W := mkw 0xc2ca2909e4792423 0x1c2ca2909e479242 0x09144001e0780004 0x809144001e078000

def z281 : W := mkw 0xa0b7da1e89220d00 0x1a0b7da1e89220d0 0x10a2801e00000f08 0x110a2801e00000f0

def z282 : W := mkw 0x5248212164d9f0b3 0x25248212164d9f0b 0x89144001e07870f4 0xa89144001e07870f

def z283 : W := mkw 0x0002090980600000 0x0000209098060000 0x09144001e0780004 0x809144001e078000

def z284 : W := mkw 0x8010000265bbb135 0x48010000265bbb13 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z285 : W := mkw 0xf0830e5a83e81d00 0x1f0830e5a83e81d0 0x13a6901e03f80f09 0x913a6901e03f80f0

def z286 : W := mkw 0x04c04b3dec006e60 0x004c04b3dec006e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z287 : W := mkw 0xf0cb2ffbf7fd7d00 0x1f0cb2ffbf7fd7d0 0x7fffffffffffff0f 0xf7fffffffffffff0

def z288 : W := mkw 0x0100fbbddc004ac0 0x00100fbbddc004ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z289 : W := mkw 0x1fc0fffdfe84fef0 0x21fc0fffdfe84fef 0xfefbffffff87ffff 0x7fefbffffff87fff

def z290 : W := mkw 0x003afb9ddc710000 0x0003afb9ddc71000 0x7d7de7fffc78000e 0x87d7de7fffc78000

def z291 : W := mkw 0x8410400e89bb9755 0x48410400e89bb975 0x13a6981e03ff8f09 0xd13a6981e03ff8f0

def z292 : W := mkw 0x5008044066ddb033 0x25008044066ddb03 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z293 : W := mkw 0xf10716f61beedbd0 0xff10716f61beedbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z294 : W := mkw 0x00000b1980000000 0x000000b198000000 0x7871c7ffe000000c 0x07871c7ffe000000

def z295 : W := mkw 0xd25825e377fff1b7 0x6d25825e377fff1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z296 : W := mkw 0x8010000aa1bbb515 0x48010000aa1bbb51 0x5bf6dc1fe3ffff0d 0xf5bf6dc1fe3ffff0

def z297 : W := mkw 0x0f80fa9cdc000ee0 0x00f80fa9cdc000ee 0x94aaa01e1c000ffa 0x194aaa01e1c000ff

def z298 : W := mkw 0xf2fffffffffffdb3 0x3f2fffffffffffdb 0xffffffffffffffff 0xffffffffffffffff

def z299 : W := mkw 0x0d80dabc98004ec0 0x00d80dabc98004ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z300 : W := mkw 0x0410400408020244 0x4041040040802024 0x0000000000000000 0x0000000000000000

def z301 : W := mkw 0x2001021201000900 0x0200102120100090 0x10a2801e00000f08 0x110a2801e00000f0

def z302 : W := mkw 0x003ff4c65f770000 0x0003ff4c65f77000 0x070c38001fff8003 0xc070c38001fff800

def z303 : W := mkw 0x8000000000889115 0x4800000000088911 0x0000000000000000 0x0000000000000000

def z304 : W := mkw 0x3fc516f63b86fff0 0xe3fc516f63b86fff 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z305 : W := mkw 0x504005e132ccf090 0x2504005e132ccf09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z306 : W := mkw 0xb50516f63b8efff5 0xeb50516f63b8efff 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z307 : W := mkw 0x5fc0fffdfec87ee0 0x05fc0fffdfec87ee 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z308 : W := mkw 0x0008208054150000 0x0000820805415000 0x040828001c078002 0x4040828001c07800

def z309 : W := mkw 0x8410400eed222764 0x48410400eed22276 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z310 : W := mkw 0x0d80da1cec002e60 0x00d80da1cec002e6 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z311 : W := mkw 0x8000000a81200500 0x08000000a8120050 0x10a2801e00000f08 0x110a2801e00000f0

def z312 : W := mkw 0x003df6d65f170000 0x0003df6d65f17000 0x7669bffe1f87800b 0x47669bffe1f87800

def z313 : W := mkw 0x0000000064002020 0x0000000006400202 0xcc586401fc0070f6 0x2cc586401fc0070f

def z314 : W := mkw 0xf4c000202088ff75 0x5f4c000202088ff7 0x8082000000007ff0 0x38082000000007ff

def z315 : W := mkw 0x2d85da1e89020f40 0xc2d85da1e89020f4 0x10a2801e00000f08 0x110a2801e00000f0

def z316 : W := mkw 0xfec3ef7be7e87d20 0x1fec3ef7be7e87d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z317 : W := mkw 0x5fc000202088fef3 0x25fc000202088fef 0x8082000000007ff0 0x38082000000007ff

def z318 : W := mkw 0x043fffdfff772660 0x0043fffdfff77266 0xffffffffffffffff 0xffffffffffffffff

def z319 : W := mkw 0x0208200044110023 0x0020820004411002 0x0000000000000000 0x0000000000000000

def z320 : W := mkw 0x003fffdfdff79350 0x4003fffdfdff7935 0xffffffffffffffff 0xffffffffffffffff

def z321 : W := mkw 0x0000da1c88000000 0x00000da1c8800000 0x1020801e00000008 0x01020801e0000000

def z322 : W := mkw 0x70c30f7122c87800 0x170c30f7122c8780 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z323 : W := mkw 0x312fbff112444880 0xa312fbff11244488 0x200103e000000000 0x0200103e00000000

def z324 : W := mkw 0x0005ffdfdf060000 0x00005ffdfdf06000 0x7e79ffffff87800f 0x47e79ffffff87800

def z325 : W := mkw 0x00c00909a0002400 0x000c00909a000240 0x08104001e0000004 0x008104001e000000

def z326 : W := mkw 0x520824c056dd90b3 0x2520824c056dd90b 0x870c38001fff80f3 0xc870c38001fff80f

def z327 : W := mkw 0x0f3cf0845c1702e0 0x00f3cf0845c1702e 0x840828001c0780f2 0x4840828001c0780f

def z328 : W := mkw 0x851052befdbbfff5 0x4851052befdbbfff 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0x010412b41806cad0 0xe010412b41806cad 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z330 : W := mkw 0xf0c1067223887d00 0x1f0c1067223887d0 0x72e397fe03807f09 0x372e397fe03807f0

def z331 : W := mkw 0x52c82ff9f6ddfcb3 0x252c82ff9f6ddfcb 0xffffffffffffffff 0xffffffffffffffff

def z332 : W := mkw 0xd650402eedbbf7f7 0x6d650402eedbbf7f 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z333 : W := mkw 0x4240000020082023 0x0424000002008202 0x0000000000000000 0x0000000000000000

def z334 : W := mkw 0x734825e176ddfbf3 0xe734825e176ddfbf 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z335 : W := mkw 0xf03fffdfdfff1100 0x1f03fffdfdfff110 0x7f7dffffffff800f 0xc7f7dffffffff800

def z336 : W := mkw 0x42482181745da0b3 0x242482181745da0b 0x8d1c6801fc7f80f6 0xc8d1c6801fc7f80f

def z337 : W := mkw 0x303f044203f79110 0xe303f044203f7911 0x0304180003ff8001 0xc0304180003ff800

def z338 : W := mkw 0x0fc0fb1dec002e60 0x00fc0fb1dec002e6 0x18b2c01fe0000f0c 0x118b2c01fe0000f0

def z339 : W := mkw 0x0005044203060000 0x0000504420306000 0x0200180003878001 0x4020018000387800

def z340 : W := mkw 0x0100002000004ac0 0x00100002000004ac 0x8082000000007ff0 0x38082000000007ff

def z341 : W := mkw 0x000825c112440000 0x0000825c11244000 0x200103e000000000 0x0200103e00000000

def z342 : W := mkw 0x524825e156554082 0x2524825e15655408 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z343 : W := mkw 0xd2ca2de9f6fdf4b3 0x3d2ca2de9f6fdf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z344 : W := mkw 0xad83da1e89200f40 0x1ad83da1e89200f4 0x10a2801e00000f08 0x110a2801e00000f0

def z345 : W := mkw 0xb53ffffffffffff5 0xeb53ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z346 : W := mkw 0xf013044203fb9115 0x5f013044203fb911 0x0304180003ff8001 0xc0304180003ff800

def z347 : W := mkw 0xa1871a1e89220f40 0xda1871a1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z348 : W := mkw 0x0000000609020340 0x4000000060902034 0x10a2801e00000f08 0x110a2801e00000f0

def z349 : W := mkw 0xf003067203e85900 0x1f003067203e8590 0x73e797fe03f87f09 0xb73e797fe03f87f0

def z350 : W := mkw 0x002aa90100400000 0x0002aa9010040000 0x0000000000000000 0x0000000000000000

def z351 : W := mkw 0x865061affdbbf7f5 0x4865061affdbbf7f 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x0db7da1e89220e40 0x00db7da1e89220e4 0x10a2801e00000f08 0x110a2801e00000f0

def z353 : W := mkw 0x734516f63b8efbf3 0xe734516f63b8efbf 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z354 : W := mkw 0xf4d0402eedbbff75 0x5f4d0402eedbbff7 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z355 : W := mkw 0x210516d61b060b40 0xc210516d61b060b4 0x76ebbffe1f878f0b 0x576ebbffe1f878f0

def z356 : W := mkw 0x100004e61b86d3d0 0x6100004e61b86d3d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z357 : W := mkw 0xffc0fbbdfc887fe0 0x1ffc0fbbdfc887fe 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z358 : W := mkw 0x003ef98ddc770000 0x0003ef98ddc77000 0x0d1c6801fc7f8006 0xc0d1c6801fc7f800

def z359 : W := mkw 0x7bc3bff112404880 0x17bc3bff11240488 0x200103e000000000 0x0200103e00000000

def z360 : W := mkw 0x0104100408020240 0xc010410040802024 0x0000000000000000 0x0000000000000000

def z361 : W := mkw 0x3000000000809110 0xe300000000080911 0x0000000000000000 0x0000000000000000

def z362 : W := mkw 0x003fed4bc7770000 0x0003fed4bc777000 0x0b145801e3ff8005 0xc0b145801e3ff800

def z363 : W := mkw 0xf2cb2f7be7f97d23 0x1f2cb2f7be7f97d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z364 : W := mkw 0x3001067002004800 0x0300106700200480 0x200103e000000000 0x0200103e00000000

def z365 : W := mkw 0x002cb08010040000 0x0002cb0801004000 0x0000000000000000 0x0000000000000000

def z366 : W := mkw 0x334537f77f86fbf0 0xe334537f77f86fbf 0xfefbffffff87ffff 0x7fefbffffff87fff

def z367 : W := mkw 0x003cfb9ddc170000 0x0003cfb9ddc17000 0x7c79effffc07800e 0x47c79effffc07800

def z368 : W := mkw 0xf0efbffbb3ec7d00 0x1f0efbffbb3ec7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z369 : W := mkw 0x840000006499b775 0x4840000006499b77 0xcfde7c01fffffff7 0xfcfde7c01fffffff

def z370 : W := mkw 0x00030a1a81200000 0x000030a1a8120000 0x1020801e00000008 0x01020801e0000000

def z371 : W := mkw 0x524825e1764460a2 0x2524825e1764460a 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z372 : W := mkw 0x313fffffdf774880 0xa313fffffdf77488 0x7f7dffffffff800f 0xc7f7dffffffff800

def z373 : W := mkw 0x0000000609020000 0x0000000060902000 0x5668bc1e1f87800b 0x45668bc1e1f87800

def z374 : W := mkw 0x3fc000202080fff0 0xe3fc000202080fff 0x8082000000007ff0 0x38082000000007ff

def z375 : W := mkw 0x303fffffdff75900 0x0303fffffdff7590 0x7fffffffffffff0f 0xf7fffffffffffff0

def z376 : W := mkw 0x71c71ff112444880 0xb71c71ff11244488 0x200103e000000000 0x0200103e00000000

def z377 : W := mkw 0x3f05f6f65f86dbf0 0xe3f05f6f65f86dbf 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z378 : W := mkw 0x002fffddde440000 0x0002fffddde44000 0x7c79e7fffc00000e 0x07c79e7fffc00000

def z379 : W := mkw 0x041040046c9bb275 0x4041040046c9bb27 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z380 : W := mkw 0x0008000000158013 0x2000800000015801 0x0000080000078000 0x4000008000007800

def z381 : W := mkw 0x841040064dbb9375 0x4841040064dbb937 0x870c38001fff80f3 0xc870c38001fff80f

def z382 : W := mkw 0x013fffffdf774ac0 0x0013fffffdf774ac 0xffffffffffffffff 0xffffffffffffffff

def z383 : W := mkw 0xc0ffffdfff7f2400 0x1c0ffffdfff7f240 0x7f7dffffffff800f 0xc7f7dffffffff800

def z384 : W := mkw 0x70c30f7b83604800 0x170c30f7b8360480 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z385 : W := mkw 0x0037df5f8b620000 0x00037df5f8b62000 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z386 : W := mkw 0x0fc0fbbdfc99fef1 0x00fc0fbbdfc99fef 0xffffffffffffffff 0xffffffffffffffff

def z387 : W := mkw 0x100000200080d090 0x2100000200080d09 0x80000000000070f0 0x280000000000070f

def z388 : W := mkw 0x8ed0e90fedbbb775 0x48ed0e90fedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z389 : W := mkw 0x565865e57edff2f7 0x6565865e57edff2f 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z390 : W := mkw 0xf0c3ffffffe87d00 0x1f0c3ffffffe87d0 0x7ffff7fffff87f0f 0xb7ffff7fffff87f0

def z391 : W := mkw 0x110414e41a86d2d0 0xe110414e41a86d2d 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z392 : W := mkw 0x00104008c4310000 0x000104008c431000 0x09144001e0780004 0x809144001e078000

def z393 : W := mkw 0x84000006298ab775 0x484000006298ab77 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z394 : W := mkw 0xf1c516f63b8effd0 0xff1c516f63b8effd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z395 : W := mkw 0x5f48f5e57eddf2f3 0x25f48f5e57eddf2f 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z396 : W := mkw 0x064061adfc0066e0 0x0064061adfc0066e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z397 : W := mkw 0x534c35e57edff2f3 0xe534c35e57edff2f 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z398 : W := mkw 0xf0c30f7122c87d00 0x1f0c30f7122c87d0 0x208303e000007f00 0x3208303e000007f0

def z399 : W := mkw 0x8fc0fbbdfc88fff5 0x48fc0fbbdfc88fff 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z400 : W := mkw 0x0bc0fbbddc004880 0x00bc0fbbddc00488 0x7c79e7fffc00000e 0x07c79e7fffc00000

def z401 : W := mkw 0x01001084180002c0 0x001001084180002c 0x840820001c0000f2 0x0840820001c0000f

def z402 : W := mkw 0xf0c30f7b83604d00 0x1f0c30f7b83604d0 0x30a383fe00000f08 0x130a383fe00000f0

def z403 : W := mkw 0x841865cfffffb775 0x4841865cfffffb77 0xffffffffffffffff 0xffffffffffffffff

def z404 : W := mkw 0x050052bcfc006ee0 0x0050052bcfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z405 : W := mkw 0x003f0f5b83770000 0x0003f0f5b8377000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z406 : W := mkw 0x0104108010040080 0xa010410801004008 0x0000000000000000 0x0000000000000000

def z407 : W := mkw 0x0000bb9110000000 0x00000bb911000000 0x200103e000000000 0x0200103e00000000

def z408 : W := mkw 0x003ffb1fcd730000 0x0003ffb1fcd73000 0x1934c01fe078000c 0x81934c01fe078000

def z409 : W := mkw 0x700d044203df9113 0xe700d044203df911 0x0304180003ff8001 0xc0304180003ff800

def z410 : W := mkw 0xb015044203bf9115 0xeb015044203bf911 0x0304180003ff8001 0xc0304180003ff800

def z411 : W := mkw 0x4248210164d9b033 0x04248210164d9b03 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z412 : W := mkw 0x02400020200060a0 0x002400020200060a 0x80000000000070f0 0x280000000000070f

def z413 : W := mkw 0x00c00b3100004800 0x000c00b310000480 0x200103e000000000 0x0200103e00000000

def z414 : W := mkw 0x003c000000170000 0x0003c00000017000 0x0000080000078000 0x4000008000007800

def z415 : W := mkw 0x013cf0845c1782d0 0xe013cf0845c1782d 0x840828001c0780f2 0x4840828001c0780f

def z416 : W := mkw 0x524825e15655c0b3 0x2524825e15655c0b 0xa4092be01c0780f2 0x4a4092be01c0780f

def z417 : W := mkw 0x210512b619024bc0 0xc210512b619024bc 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z418 : W := mkw 0x0400400cec99b671 0x00400400cec99b67 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z419 : W := mkw 0x0037dede9b260000 0x00037dede9b26000 0x7669bffe1f87800b 0x47669bffe1f87800

def z420 : W := mkw 0xc658610fedfbb777 0x4c658610fedfbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z421 : W := mkw 0xf5d75ffffffffff5 0xff5d75ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z422 : W := mkw 0x8410000221bbb775 0x48410000221bbb77 0x8386180003fffff1 0xf8386180003fffff

def z423 : W := mkw 0xf6db6ffffffffff7 0x7f6db6ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z424 : W := mkw 0x002f044002440000 0x0002f04400244000 0x0000000000000000 0x0000000000000000

def z425 : W := mkw 0xf2c32ffbf7e87da0 0x1f2c32ffbf7e87da 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z426 : W := mkw 0xa0bfffdfdf770d00 0x1a0bfffdfdf770d0 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z427 : W := mkw 0x310512360982dbd0 0xe310512360982dbd 0x90a2801e00007ff8 0x390a2801e00007ff

def z428 : W := mkw 0xf0cb0f7ba3fdfd13 0x3f0cb0f7ba3fdfd1 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z429 : W := mkw 0xf007044203ee9110 0xff007044203ee911 0x0304180003ff8001 0xc0304180003ff800

def z430 : W := mkw 0xa4934a1e89220f44 0x5a4934a1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z431 : W := mkw 0x0400400c88000640 0x00400400c8800064 0x10a2801e00000f08 0x110a2801e00000f0

def z432 : W := mkw 0xffc0002020887fe0 0x1ffc0002020887fe 0x8082000000007ff0 0x38082000000007ff

def z433 : W := mkw 0xd64000202088f7f7 0x6d64000202088f7f 0x8082000000007ff0 0x38082000000007ff

def z434 : W := mkw 0x8410400eed3b2425 0x08410400eed3b242 0x5f7cfc1fffff800f 0xc5f7cfc1fffff800

def z435 : W := mkw 0x7003044002400000 0x1700304400240000 0x0000000000000000 0x0000000000000000

def z436 : W := mkw 0x72cb2ff176ddf8b3 0x372cb2ff176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z437 : W := mkw 0x00800a1880000c00 0x000800a1880000c0 0x10a2801e00000f08 0x110a2801e00000f0

def z438 : W := mkw 0xf1c71f7fabea7f40 0xdf1c71f7fabea7f4 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z439 : W := mkw 0x003ffa9edd370000 0x0003ffa9edd37000 0x1428a81e1c07800a 0x41428a81e1c07800

def z440 : W := mkw 0x5248254166ddb033 0x25248254166ddb03 0x0b145801e3ff8005 0xc0b145801e3ff800

def z441 : W := mkw 0x0bc0bbb518004ac0 0x00bc0bbb518004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z442 : W := mkw 0xf413444eeffbb775 0x5f413444eeffbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z443 : W := mkw 0x02002080540000a0 0x002002080540000a 0x840820001c0000f2 0x0840820001c0000f

def z444 : W := mkw 0x843ae909e4792425 0x0843ae909e479242 0x09144001e0780004 0x809144001e078000

def z445 : W := mkw 0x8410400ae5bbb535 0x48410400ae5bbb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z446 : W := mkw 0x0038e00044110000 0x00038e0004411000 0x0000000000000000 0x0000000000000000

def z447 : W := mkw 0x310d37f75fd7dbd0 0xe310d37f75fd7dbd 0xffffffffffffffff 0xffffffffffffffff

def z448 : W := mkw 0xd67ffffffffff7f7 0x6d67ffffffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z449 : W := mkw 0x010516d61b0682d0 0xe010516d61b0682d 0xf669bffe1f8780fb 0x4f669bffe1f8780f

def z450 : W := mkw 0x3005044002040000 0xa300504400204000 0x0000000000000000 0x0000000000000000

def z451 : W := mkw 0xb0830e7a83a05d00 0x1b0830e7a83a05d0 0x72e397fe03807f09 0x372e397fe03807f0

def z452 : W := mkw 0x5040002020887000 0x0504000202088700 0x0000000000007000 0x2000000000000700

def z453 : W := mkw 0x80030f5ba3e83500 0x080030f5ba3e8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z454 : W := mkw 0x0000e909c4000000 0x00000e909c400000 0x08104001e0000004 0x008104001e000000

def z455 : W := mkw 0x0fc0da3ca8006ee0 0x00fc0da3ca8006ee 0x90a2801e00007ff8 0x390a2801e00007ff

def z456 : W := mkw 0x00030f5102400000 0x000030f510240000 0x200103e000000000 0x0200103e00000000

def z457 : W := mkw 0xc0c2090ba1e83500 0x1c0c2090ba1e8350 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z458 : W := mkw 0x310106720380dbd0 0xe310106720380dbd 0xf2e397fe03807ff9 0x3f2e397fe03807ff

def z459 : W := mkw 0x010012b010004880 0x0010012b01000488 0x200103e000000000 0x0200103e00000000

def z460 : W := mkw 0x8400400eeda83760 0x08400400eeda8376 0xdffef41ffff87fff 0xbdffef41ffff87ff

def z461 : W := mkw 0x8000000ea9aab750 0x48000000ea9aab75 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z462 : W := mkw 0xd24825ebf7fdf5b3 0x2d24825ebf7fdf5b 0xffffffffffffffff 0xffffffffffffffff

def z463 : W := mkw 0x300504e21386d190 0xe300504e21386d19 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z464 : W := mkw 0x524825e112c4d092 0x2524825e112c4d09 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z465 : W := mkw 0x3fc5fffdfe046ee0 0xa3fc5fffdfe046ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z466 : W := mkw 0x0240210164002020 0x0024021016400202 0x08104001e0000004 0x008104001e000000

def z467 : W := mkw 0x000516d012040000 0x0000516d01204000 0x200103e000000000 0x0200103e00000000

def z468 : W := mkw 0xfbc3bffbb3e87d80 0x1fbc3bffbb3e87d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z469 : W := mkw 0x72cb2ff112444882 0x372cb2ff11244488 0x200103e000000000 0x0200103e00000000

def z470 : W := mkw 0xf0c3046223e87d00 0x1f0c3046223e87d0 0x0386100003f87f01 0xb0386100003f87f0

def z471 : W := mkw 0x02000000000080b3 0x202000000000080b 0x80000000000000f0 0x080000000000000f

def z472 : W := mkw 0x8400000020082425 0x0840000002008242 0x0000000000000000 0x0000000000000000

def z473 : W := mkw 0x5bc8bff176ddf8b3 0x25bc8bff176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z474 : W := mkw 0x0008044002550000 0x0000804400255000 0x0304180003ff8001 0xc0304180003ff800

def z475 : W := mkw 0xf0c30ffbb3ecfd90 0x3f0c30ffbb3ecfd9 0xffffffffffffffff 0xffffffffffffffff

def z476 : W := mkw 0xa4934a1eedbbbf75 0x5a4934a1eedbbbf7 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z477 : W := mkw 0x0befbff112444880 0x00befbff11244488 0x200103e000000000 0x0200103e00000000

def z478 : W := mkw 0x00c0fbbdfc006c00 0x000c0fbbdfc006c0 0x7cfbe7fffc007f0e 0x37cfbe7fffc007f0

def z479 : W := mkw 0xbfd5ffffffbffff5 0xebfd5ffffffbffff 0xffffffffffffffff 0xffffffffffffffff

def z480 : W := mkw 0x71c71ff71bc6dbd0 0xf71c71ff71bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z481 : W := mkw 0x00279a1000000000 0x000279a100000000 0x0000000000000000 0x0000000000000000

def z482 : W := mkw 0x02c02bb9f4006ca0 0x002c02bb9f4006ca 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z483 : W := mkw 0x01041086198693d0 0xe01041086198693d 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z484 : W := mkw 0x8410400ecd330744 0x48410400ecd33074 0x5ffefc1fffff8f0f 0xd5ffefc1fffff8f0

def z485 : W := mkw 0x0fc0bbb130006ee0 0x00fc0bbb130006ee 0xa08303e000007ff0 0x3a08303e000007ff

def z486 : W := mkw 0xc0c20b39a0686c00 0x1c0c20b39a0686c0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z487 : W := mkw 0xf3cf3ffffffffff3 0xff3cf3ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z488 : W := mkw 0x3fc0fbbdfc80fff0 0xe3fc0fbbdfc80fff 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z489 : W := mkw 0x0010400eedbbb031 0x00010400eedbbb03 0xdf7cfc1ffffff0ff 0xedf7cfc1ffffff0f

def z490 : W := mkw 0xb411467eefbbff75 0x4b411467eefbbff7 0xffffffffffffffff 0xffffffffffffffff

def z491 : W := mkw 0x3bc5bff71b86dbd0 0xe3bc5bff71b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z492 : W := mkw 0x0000000408028250 0x4000000040802825 0x840828001c0780f2 0x4840828001c0780f

def z493 : W := mkw 0x5fc8fffdfe446ee2 0x25fc8fffdfe446ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z494 : W := mkw 0x043cf0845c178275 0x4043cf0845c17827 0x840828001c0780f2 0x4840828001c0780f

def z495 : W := mkw 0x0400000000008275 0x4040000000000827 0x80000000000000f0 0x080000000000000f

def z496 : W := mkw 0x0ac0a90100000000 0x00ac0a9010000000 0x0000000000000000 0x0000000000000000

def z497 : W := mkw 0x310000260982dbd0 0xe310000260982dbd 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z498 : W := mkw 0x3000002000805900 0x0300000200080590 0x0082000000007f00 0x30082000000007f0

def z499 : W := mkw 0x8fd0402eedbbfff5 0x48fd0402eedbbfff 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z500 : W := mkw 0x000000002088b031 0x0000000002088b03 0x80000000000070f0 0x280000000000070f

def z501 : W := mkw 0x0f00fb9ddc0002e0 0x00f00fb9ddc0002e 0xfc79e7fffc0000fe 0x0fc79e7fffc0000f

def z502 : W := mkw 0x0ec0000020002420 0x00ec000002000242 0x0000000000000000 0x0000000000000000

def z503 : W := mkw 0x843cf08efdbfb775 0x4843cf08efdbfb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z504 : W := mkw 0x003fffd55e570000 0x0003fffd55e57000 0x24092be01c078002 0x424092be01c07800

def z505 : W := mkw 0x941044eeffbff7f5 0x6941044eeffbff7f 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0xb11516f61bbfdbd5 0xeb11516f61bbfdbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z507 : W := mkw 0x100516f61b86d090 0x2100516f61b86d09 0xf669bffe1f87f0fb 0x6f669bffe1f87f0f

def z508 : W := mkw 0x0240fbbdfc0060a0 0x00240fbbdfc0060a 0xfc79e7fffc0070fe 0x2fc79e7fffc0070f

def z509 : W := mkw 0x4008000000590003 0x0400800000059000 0x0104000000780000 0x8010400000078000

def z510 : W := mkw 0x30030f7b83e05900 0x030030f7b83e0590 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z511 : W := mkw 0x841040046c9bb775 0x4841040046c9bb77 0x848a28001c07fff2 0x7848a28001c07fff

def z512 : W := mkw 0xf24b25e377fdf1b3 0x3f24b25e377fdf1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z513 : W := mkw 0x0032c80880200000 0x00032c8088020000 0x0000000000000000 0x0000000000000000

def z514 : W := mkw 0x0000000000999011 0x0000000000099901 0x0304180003ff8001 0xc0304180003ff800

def z515 : W := mkw 0x003fffdf9b660000 0x0003fffdf9b66000 0x302183fe00000008 0x0302183fe0000000

def z516 : W := mkw 0x524004e0328cf0b3 0x2524004e0328cf0b 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z517 : W := mkw 0xffc7ffffffeefff0 0xfffc7ffffffeefff 0xffffffffffffffff 0xffffffffffffffff

def z518 : W := mkw 0x0010400ecdb39350 0x40010400ecdb3935 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z519 : W := mkw 0x5240002000004082 0x2524000200000408 0x0000000000000000 0x0000000000000000

def z520 : W := mkw 0x31071fff9be6dbd0 0xe31071fff9be6dbd 0xffffffffffffffff 0xffffffffffffffff

def z521 : W := mkw 0x8010000201220104 0x4801000020122010 0x0000000000000000 0x0000000000000000

def z522 : W := mkw 0x310004e01284dbd0 0xe310004e01284dbd 0xe6cb3fe01f87fff3 0x7e6cb3fe01f87fff

def z523 : W := mkw 0x04004008e4002420 0x004004008e400242 0x08104001e0000004 0x008104001e000000

def z524 : W := mkw 0xf000000000881100 0x1f00000000088110 0x0000000000000000 0x0000000000000000

def z525 : W := mkw 0x714517f73bcefbd0 0xe714517f73bcefbd 0xffffffffffffffff 0xffffffffffffffff

def z526 : W := mkw 0x5000000000889013 0x2500000000088901 0x0000000000000000 0x0000000000000000

def z527 : W := mkw 0x843f444eefffb775 0x4843f444eefffb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z528 : W := mkw 0x8ed0e909e4392425 0x08ed0e909e439242 0x09144001e0780004 0x809144001e078000

def z529 : W := mkw 0x040040044c000260 0x0040040044c00026 0x840820001c0000f2 0x0840820001c0000f

def z530 : W := mkw 0x103fffffdff7d090 0x2103fffffdff7d09 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z531 : W := mkw 0x310516f41a06cad0 0xe310516f41a06cad 0xa4092be01c0780f2 0x4a4092be01c0780f

def z532 : W := mkw 0xb50000202088fff5 0xeb50000202088fff 0x8082000000007ff0 0x38082000000007ff

def z533 : W := mkw 0x001865cfdf770000 0x0001865cfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z534 : W := mkw 0xcec2e909e4682420 0x1cec2e909e468242 0x09144001e0780004 0x809144001e078000

def z535 : W := mkw 0x8f10f08efdbbb7f5 0x48f10f08efdbbb7f 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z536 : W := mkw 0x310504620386dbd0 0xe310504620386dbd 0x828218000387fff1 0x7828218000387fff

def z537 : W := mkw 0x0004108418060000 0x0000410841806000 0x040828001c078002 0x4040828001c07800

def z538 : W := mkw 0x023cf0845c1780b3 0x2023cf0845c1780b 0x840828001c0780f2 0x4840828001c0780f

def z539 : W := mkw 0x0000000201829110 0x4000000020182911 0x0200180003878001 0x4020018000387800

def z540 : W := mkw 0xd418444eefffb777 0x6d418444eefffb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z541 : W := mkw 0x310516f21386d990 0xe310516f21386d99 0x22011be003878001 0x422011be00387800

def z542 : W := mkw 0x80000008a0282400 0x080000008a028240 0x09144001e0780004 0x809144001e078000

def z543 : W := mkw 0x310012b41880dbd0 0xe310012b41880dbd 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z544 : W := mkw 0x300506720386d910 0xe300506720386d91 0x72e39ffe0387ff09 0x772e39ffe0387ff0

def z545 : W := mkw 0xf0c30f79a2686c00 0x1f0c30f79a2686c0 0x291543e1e0780004 0x8291543e1e078000

def z546 : W := mkw 0x424821a1745960a3 0x0424821a1745960a 0xed5d67e1fc7870f6 0xaed5d67e1fc7870f

def z547 : W := mkw 0x0fc4fbbdfc06eef0 0xe0fc4fbbdfc06eef 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z548 : W := mkw 0x0ff7fbbffd226ee0 0x00ff7fbbffd226ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z549 : W := mkw 0x524021a17488f0b3 0x2524021a17488f0b 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z550 : W := mkw 0x2105129619068bd0 0xe2105129619068bd 0x94aaa81e1c078ffa 0x594aaa81e1c078ff

def z551 : W := mkw 0x310516f61b064880 0xa310516f61b06488 0x7669bffe1f87800b 0x47669bffe1f87800

def z552 : W := mkw 0x8410400eed3b2765 0x48410400eed3b276 0x19b6c01fe0780f0c 0x919b6c01fe0780f0

def z553 : W := mkw 0x8082080880200400 0x1808208088020040 0x0000000000000000 0x0000000000000000

def z554 : W := mkw 0x524000206499f0b3 0x2524000206499f0b 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z555 : W := mkw 0x84104008e4b9b435 0x084104008e4b9b43 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z556 : W := mkw 0x524825e77fdff3f3 0x6524825e77fdff3f 0xffffffffffffffff 0xffffffffffffffff

def z557 : W := mkw 0x8410400ea9aa3744 0x48410400ea9aa374 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z558 : W := mkw 0x0000400ccc000000 0x00000400ccc00000 0x5c78e41ffc00000e 0x05c78e41ffc00000

def z559 : W := mkw 0x0fd0fbbffd336ee0 0x00fd0fbbffd336ee 0xffffffffffffffff 0xffffffffffffffff

def z560 : W := mkw 0x0fc0fbbffd82fff0 0x40fc0fbbffd82fff 0xfefbffffff87ffff 0x7fefbffffff87fff

def z561 : W := mkw 0x8000000ae5b9b531 0x08000000ae5b9b53 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z562 : W := mkw 0x84d04b3fedbbff75 0x484d04b3fedbbff7 0xffffffffffffffff 0xffffffffffffffff

def z563 : W := mkw 0xc002000000680000 0x1c00200000068000 0x0104000000780000 0x8010400000078000

def z564 : W := mkw 0x724d25e377dff1b3 0xe724d25e377dff1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z565 : W := mkw 0x5fc825e176ddfef3 0x25fc825e176ddfef 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z566 : W := mkw 0x0010000000138015 0x4001000000013801 0x0000080000078000 0x4000008000007800

def z567 : W := mkw 0x0fc0f0a47c006ee0 0x00fc0f0a47c006ee 0x848a20001c007ff2 0x3848a20001c007ff

def z568 : W := mkw 0x8410400cec392665 0x08410400cec39266 0xddfee41ffc787ffe 0xbddfee41ffc787ff

def z569 : W := mkw 0x002fbfdb93640000 0x0002fbfdb9364000 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z570 : W := mkw 0x8400000000000744 0x4840000000000074 0x0082000000000f00 0x10082000000000f0

def z571 : W := mkw 0x350556feff86fff0 0xe350556feff86fff 0xfefbffffff87ffff 0x7fefbffffff87fff

def z572 : W := mkw 0xb1871efe9ba6dfd0 0xfb1871efe9ba6dfd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z573 : W := mkw 0x8ffffffffffffff5 0x48ffffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z574 : W := mkw 0x313f16f61bf7dbd0 0xe313f16f61bf7dbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z575 : W := mkw 0x0000f0845c000000 0x00000f0845c00000 0x040820001c000002 0x0040820001c00000

def z576 : W := mkw 0x00000008a0002400 0x000000008a000240 0x58f2c41fe0007f0c 0x358f2c41fe0007f0

def z577 : W := mkw 0x70c30f79a2406c00 0x170c30f79a2406c0 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z578 : W := mkw 0xf2c000202088fdb3 0x3f2c000202088fdb 0x8082000000007ff0 0x38082000000007ff

def z579 : W := mkw 0x0005121609020000 0x0000512160902000 0x1020801e00000008 0x01020801e0000000

def z580 : W := mkw 0x524820a0749df0b3 0x2524820a0749df0b 0x840828001c07f0f2 0x6840828001c07f0f

def z581 : W := mkw 0x310516f61b064bc0 0xe310516f61b064bc 0x30a383fe00000f08 0x130a383fe00000f0

def z582 : W := mkw 0x043fffdfdf778275 0x4043fffdfdf77827 0xff7dffffffff80ff 0xcff7dffffffff80f

def z583 : W := mkw 0x0000000044118031 0x0000000004411803 0x840828001c0780f2 0x4840828001c0780f

def z584 : W := mkw 0x310516f01284d890 0xa310516f01284d89 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z585 : W := mkw 0x8437da1eedbbb775 0x48437da1eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z586 : W := mkw 0x8400000aa1a8b775 0x48400000aa1a8b77 0xdbf6d41fe3f87ffd 0xbdbf6d41fe3f87ff

def z587 : W := mkw 0x0ec0e9a9f40064a0 0x00ec0e9a9f40064a 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z588 : W := mkw 0x02082080749db0b3 0x202082080749db0b 0xcf5c7c01fffff0f7 0xecf5c7c01fffff0f

def z589 : W := mkw 0x310516f67f9ffbf1 0xe310516f67f9ffbf 0xffffffffffffffff 0xffffffffffffffff

def z590 : W := mkw 0x0effffdfff772420 0x00effffdfff77242 0x7f7dffffffff800f 0xc7f7dffffffff800

def z591 : W := mkw 0xf0c30f7be7f9fd31 0x1f0c30f7be7f9fd3 0xffffffffffffffff 0xffffffffffffffff

def z592 : W := mkw 0xdfd8fffffffffff7 0x6dfd8fffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z593 : W := mkw 0x0b00b08010000080 0x00b00b0801000008 0x0000000000000000 0x0000000000000000

def z594 : W := mkw 0xf75d77fffffffff7 0xef75d77fffffffff 0xffffffffffffffff 0xffffffffffffffff

def z595 : W := mkw 0xd65865e9f6fdf4b7 0x2d65865e9f6fdf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z596 : W := mkw 0x0208208010040082 0x2020820801004008 0x0000000000000000 0x0000000000000000

def z597 : W := mkw 0xf0fbef7be7f97d00 0x1f0fbef7be7f97d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z598 : W := mkw 0x0410400cec13a675 0x40410400cec13a67 0xdcfaec1ffc07fffe 0x7dcfaec1ffc07fff

def z599 : W := mkw 0x0bc0002000004880 0x00bc000200000488 0x0000000000000000 0x0000000000000000

def z600 : W := mkw 0x2105121609829b50 0xc2105121609829b5 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z601 : W := mkw 0x30c10f7ba3807d00 0x030c10f7ba3807d0 0x7af3d7ffe3807f0d 0x37af3d7ffe3807f0

def z602 : W := mkw 0x310516f01284dbd0 0xe310516f01284dbd 0xa08303e000007ff0 0x3a08303e000007ff

def z603 : W := mkw 0x001040044c130000 0x0001040044c13000 0x040828001c078002 0x4040828001c07800

def z604 : W := mkw 0xa003000201200100 0x1a00300020120010 0x0000000000000000 0x0000000000000000

def z605 : W := mkw 0x737ffffffffffbf3 0xe737ffffffffffbf 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0xa080000000000d00 0x1a080000000000d0 0x0082000000000f00 0x10082000000000f0

def z607 : W := mkw 0x0c80c80880000400 0x00c80c8088000040 0x0000000000000000 0x0000000000000000

def z608 : W := mkw 0x0000000064192021 0x0000000006419202 0x09144001e0780004 0x809144001e078000

def z609 : W := mkw 0x003fbfd313770000 0x0003fbfd31377000 0x23051be003ff8001 0xc23051be003ff800

def z610 : W := mkw 0xf0c71fffbbee7d00 0x1f0c71fffbbee7d0 0x7fffffffffffff0f 0xf7fffffffffffff0

def z611 : W := mkw 0x527aede9f6fdf0b3 0x2527aede9f6fdf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z612 : W := mkw 0xf4ffffffffffff75 0x5f4ffffffffffff7 0xffffffffffffffff 0xffffffffffffffff

def z613 : W := mkw 0x8410fb9ffdbbb775 0x48410fb9ffdbbb77 0xffffffffffffffff 0xffffffffffffffff

def z614 : W := mkw 0x8410400ecd338775 0x48410400ecd33877 0x94aaa81e1c078ffa 0x594aaa81e1c078ff

def z615 : W := mkw 0x310516f41a044ac0 0xa310516f41a044ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z616 : W := mkw 0x003fde5e8b770000 0x0003fde5e8b77000 0x1324981e03ff8009 0xc1324981e03ff800

def z617 : W := mkw 0x8410400e89a29754 0x48410400e89a2975 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z618 : W := mkw 0xc0c0000020082400 0x1c0c000002008240 0x0000000000000000 0x0000000000000000

def z619 : W := mkw 0x8410400ea9aab775 0x48410400ea9aab77 0x90a2801e00007ff8 0x390a2801e00007ff

def z620 : W := mkw 0x524825e1765d60a3 0x2524825e1765d60a 0x291543e1e0780004 0x8291543e1e078000

def z621 : W := mkw 0x0010400e89220000 0x00010400e8922000 0x1020801e00000008 0x01020801e0000000

def z622 : W := mkw 0xffd3fffffffbfff5 0x5ffd3fffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z623 : W := mkw 0x8000000201a81100 0x08000000201a8110 0x0304100003f80001 0x80304100003f8000

def z624 : W := mkw 0x734d37f176ddf8b3 0xa734d37f176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z625 : W := mkw 0x7041077323c87900 0x07041077323c8790 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z626 : W := mkw 0x310516760b825b40 0xc310516760b825b4 0x72e397fe03807f09 0x372e397fe03807f0

def z627 : W := mkw 0x0f04f0845c0682f0 0xe0f04f0845c0682f 0x840828001c0780f2 0x4840828001c0780f

def z628 : W := mkw 0x0bc0bbb9b0006c80 0x00bc0bbb9b0006c8 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z629 : W := mkw 0x0fc021a174006ee0 0x00fc021a174006ee 0xecdb67e1fc007ff6 0x3ecdb67e1fc007ff

def z630 : W := mkw 0xa515521eedbbbf75 0xca515521eedbbbf7 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z631 : W := mkw 0xe0c30b1ba1682d00 0x1e0c30b1ba1682d0 0x19b6c01fe0780f0c 0x919b6c01fe0780f0

def z632 : W := mkw 0x003bef5bc7710000 0x0003bef5bc771000 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z633 : W := mkw 0x310516f213845980 0xa310516f21384598 0x72e397fe03807f09 0x372e397fe03807f0

def z634 : W := mkw 0x3fc1ffffff807fe0 0x03fc1ffffff807fe 0xfefbf7ffff807fff 0x3fefbf7ffff807ff

def z635 : W := mkw 0x0fc5ffffff066ee0 0x00fc5ffffff066ee 0xfefbffffff87ffff 0x7fefbffffff87fff

def z636 : W := mkw 0x120824e05695d0b3 0x2120824e05695d0b 0xe6493fe01f87f0f3 0x6e6493fe01f87f0f

def z637 : W := mkw 0xf0030f5b83e81100 0x1f0030f5b83e8110 0x7b75d7ffe3f8000d 0x87b75d7ffe3f8000

def z638 : W := mkw 0x01000000000082d0 0xe01000000000082d 0x80000000000000f0 0x080000000000000f

def z639 : W := mkw 0x213fffdfdf770b40 0xc213fffdfdf770b4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z640 : W := mkw 0xf4c30f7ba3e8ff75 0x5f4c30f7ba3e8ff7 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z641 : W := mkw 0x310410a41886dbd0 0xe310410a41886dbd 0x848a28001c07fff2 0x7848a28001c07fff

def z642 : W := mkw 0x734000202088fbf3 0xe734000202088fbf 0x8082000000007ff0 0x38082000000007ff

def z643 : W := mkw 0x0ec0e90dec002660 0x00ec0e90dec00266 0xdcfae41ffc007ffe 0x3dcfae41ffc007ff

def z644 : W := mkw 0x0000000201801100 0x0000000020180110 0x52e2941e03807f09 0x352e2941e03807f0

def z645 : W := mkw 0xc0fae909e4792400 0x1c0fae909e479240 0x09144001e0780004 0x809144001e078000

def z646 : W := mkw 0xf0c30f7fabeaff50 0x5f0c30f7fabeaff5 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0x023fffdfdf7780b3 0x2023fffdfdf7780b 0xff7dffffffff80ff 0xcff7dffffffff80f

def z648 : W := mkw 0xafc3fbbffd206fe0 0x1afc3fbbffd206fe 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z649 : W := mkw 0x0400400eed82b770 0x40400400eed82b77 0xdefafc1fff87ffff 0x7defafc1fff87fff

def z650 : W := mkw 0x0fc0e929e4006ee0 0x00fc0e929e4006ee 0x88924001e0007ff4 0x388924001e0007ff

def z651 : W := mkw 0x84134f5feffbb775 0x484134f5feffbb77 0xffffffffffffffff 0xffffffffffffffff

def z652 : W := mkw 0x8514508efdbfb7f5 0xe8514508efdbfb7f 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z653 : W := mkw 0x0e00e00044000020 0x00e00e0004400002 0x0000000000000000 0x0000000000000000

def z654 : W := mkw 0xf4c34f7fefe87f60 0x1f4c34f7fefe87f6 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z655 : W := mkw 0x311556fedfb7dbd0 0xe311556fedfb7dbd 0xffffffffffffffff 0xffffffffffffffff

def z656 : W := mkw 0x70c30f7303c05900 0x170c30f7303c0590 0x72e397fe03807f09 0x372e397fe03807f0

def z657 : W := mkw 0x0fc8fbbdfc15eef3 0x20fc8fbbdfc15eef 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z658 : W := mkw 0x0d80000000000e40 0x00d80000000000e4 0x0082000000000f00 0x10082000000000f0

def z659 : W := mkw 0x8fd0fbbffd226fe4 0x48fd0fbbffd226fe 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z660 : W := mkw 0x8618608efdbfb7f7 0x68618608efdbfb7f 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z661 : W := mkw 0x70ffffffdf774800 0x170ffffffdf77480 0x7f7dffffffff800f 0xc7f7dffffffff800

def z662 : W := mkw 0xf0c00b39a0887d00 0x1f0c00b39a0887d0 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z663 : W := mkw 0x124025e17684f0b0 0x2124025e17684f0b 0xee597fe1ff87f0f7 0x6ee597fe1ff87f0f

def z664 : W := mkw 0x500804e012ddd093 0x2500804e012ddd09 0xe74d3fe01ffff0f3 0xee74d3fe01ffff0f

def z665 : W := mkw 0x0f40f1a57c0062e0 0x00f40f1a57c0062e 0xec5967e1fc0070f6 0x2ec5967e1fc0070f

def z666 : W := mkw 0x0fc3ffffff606ee0 0x00fc3ffffff606ee 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z667 : W := mkw 0x00c0002020006c00 0x000c0002020006c0 0x0082000000007f00 0x30082000000007f0

def z668 : W := mkw 0xa0830a1aa1a83d00 0x1a0830a1aa1a83d0 0x5bf6d41fe3f87f0d 0xb5bf6d41fe3f87f0

def z669 : W := mkw 0x8fc0fbbffda87fe0 0x08fc0fbbffda87fe 0xfffff7fffff87fff 0xbfffff7fffff87ff

def z670 : W := mkw 0x330d36f65f97dbf3 0xe330d36f65f97dbf 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z671 : W := mkw 0x0000000000809350 0x4000000000080935 0x8082000000007ff0 0x38082000000007ff

def z672 : W := mkw 0x310514c61b8693d0 0xe310514c61b8693d 0x860838001f8780f3 0x4860838001f8780f

def z673 : W := mkw 0x5248256166d97023 0x05248256166d9702 0x6b5557e1e3f87005 0xa6b5557e1e3f8700

def z674 : W := mkw 0x0410400ecd338275 0x40410400ecd33827 0xdf7cfc1fffff80ff 0xcdf7cfc1fffff80f

def z675 : W := mkw 0x0000008010048090 0x2000000801004809 0x840828001c0780f2 0x4840828001c0780f

def z676 : W := mkw 0x300504460b869350 0xe300504460b86935 0xd6eabc1e1f87fffb 0x7d6eabc1e1f87fff

def z677 : W := mkw 0x0000000a81200000 0x00000000a8120000 0x5b74d41fe3f8000d 0x85b74d41fe3f8000

def z678 : W := mkw 0x300516d61b869110 0xe300516d61b86911 0x7669bffe1f87800b 0x47669bffe1f87800

def z679 : W := mkw 0x734d37f71bc6dbd2 0xe734d37f71bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z680 : W := mkw 0x0fd0fbbdfc13eef5 0x40fd0fbbdfc13eef 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z681 : W := mkw 0xffffffffffff7fe0 0x1ffffffffffff7fe 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0x7fcdffffffdffff3 0xe7fcdffffffdffff 0xffffffffffffffff 0xffffffffffffffff

def z683 : W := mkw 0x2fc5fbbffd026fe0 0xc2fc5fbbffd026fe 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z684 : W := mkw 0x0ec0eb39e4006c20 0x00ec0eb39e4006c2 0x78f3c7ffe0007f0c 0x378f3c7ffe0007f0

def z685 : W := mkw 0x0d00d00408000240 0x00d00d0040800024 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0x843fffdfff7f2425 0x0843fffdfff7f242 0x7f7dffffffff800f 0xc7f7dffffffff800

def z687 : W := mkw 0x5248fffdfeddf0b3 0x25248fffdfeddf0b 0xff7dfffffffff0ff 0xeff7dfffffffff0f

def z688 : W := mkw 0x5ec8ede9f6ddf4b3 0x25ec8ede9f6ddf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z689 : W := mkw 0x0f000000000002e0 0x00f000000000002e 0x80000000000000f0 0x080000000000000f

def z690 : W := mkw 0x84104008e4b9b775 0x484104008e4b9b77 0x89964001e0787ff4 0xb89964001e0787ff

def z691 : W := mkw 0xfdc3df7fabe87f40 0x1fdc3df7fabe87f4 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z692 : W := mkw 0x0410400044110025 0x0041040004411002 0x0000000000000000 0x0000000000000000

def z693 : W := mkw 0xf2cb2ffbb3ec7d82 0x3f2cb2ffbb3ec7d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z694 : W := mkw 0x09809a1000000800 0x009809a100000080 0x0000000000000000 0x0000000000000000

def z695 : W := mkw 0xf1ffffffffffffd0 0xff1ffffffffffffd 0xffffffffffffffff 0xffffffffffffffff

def z696 : W := mkw 0x310116f61b805bc0 0x0310116f61b805bc 0xf6ebb7fe1f807ffb 0x3f6ebb7fe1f807ff

def z697 : W := mkw 0x312fbff71bc6dbd0 0xe312fbff71bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z698 : W := mkw 0x0bffffffdf774880 0x00bffffffdf77488 0x7f7dffffffff800f 0xc7f7dffffffff800

def z699 : W := mkw 0x427fffdfff7f2023 0x0427fffdfff7f202 0x7f7dffffffff800f 0xc7f7dffffffff800

def z700 : W := mkw 0x526fbff176ddf0b3 0x2526fbff176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z701 : W := mkw 0x100004e012044080 0x2100004e01204408 0x200103e000000000 0x0200103e00000000

def z702 : W := mkw 0x20830a1000000800 0x120830a100000080 0x0000000000000000 0x0000000000000000

def z703 : W := mkw 0x3bc5bff112044880 0xa3bc5bff11204488 0x200103e000000000 0x0200103e00000000

def z704 : W := mkw 0x424825c1765d2023 0x0424825c1765d202 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z705 : W := mkw 0x8010400eedbb3500 0x08010400eedbb350 0x5ffefc1fffffff0f 0xf5ffefc1fffffff0

def z706 : W := mkw 0x7fc3fffdfe406ee0 0x17fc3fffdfe406ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z707 : W := mkw 0x8010000ae5bbb535 0x48010000ae5bbb53 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z708 : W := mkw 0x003c25c156570000 0x0003c25c15657000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z709 : W := mkw 0x0fc04b3dec006ee0 0x00fc04b3dec006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z710 : W := mkw 0x012fbff112444880 0x0012fbff11244488 0x200103e000000000 0x0200103e00000000

def z711 : W := mkw 0x5fc0da3ca888fef3 0x25fc0da3ca888fef 0x90a2801e00007ff8 0x390a2801e00007ff

def z712 : W := mkw 0x0400529cfc002660 0x00400529cfc00266 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z713 : W := mkw 0x424821a174d9f0b3 0x0424821a174d9f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z714 : W := mkw 0x0410400eedb3b770 0x40410400eedb3b77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z715 : W := mkw 0x0000000e89a29350 0x40000000e89a2935 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z716 : W := mkw 0x0f08f0845c1102e3 0x00f08f0845c1102e 0x840820001c0000f2 0x0840820001c0000f

def z717 : W := mkw 0x842fbfd132ccb775 0x4842fbfd132ccb77 0xa08303e000007ff0 0x3a08303e000007ff

def z718 : W := mkw 0x203fffdfdf770100 0xc203fffdfdf77010 0x7f7dffffffff800f 0xc7f7dffffffff800

def z719 : W := mkw 0x8514500eedbbb775 0xc8514500eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z720 : W := mkw 0xd24825e176ddf1b7 0x6d24825e176ddf1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z721 : W := mkw 0x534000202088faf3 0x2534000202088faf 0x8082000000007ff0 0x38082000000007ff

def z722 : W := mkw 0x8415521e89220744 0x48415521e8922074 0x10a2801e00000f08 0x110a2801e00000f0

def z723 : W := mkw 0xf03f044203ff9110 0xff03f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z724 : W := mkw 0x0437da1e89220244 0x40437da1e8922024 0x1020801e00000008 0x01020801e0000000

def z725 : W := mkw 0x110016f61b86dbd0 0x6110016f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z726 : W := mkw 0x09bfffdfdf770800 0x009bfffdfdf77080 0x7f7dffffffff800f 0xc7f7dffffffff800

def z727 : W := mkw 0x714517f112444880 0xa714517f11244488 0x200103e000000000 0x0200103e00000000

def z728 : W := mkw 0xf0c20b39a0e87d00 0x1f0c20b39a0e87d0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z729 : W := mkw 0x0fc8fbbdfc516ee0 0x00fc8fbbdfc516ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z730 : W := mkw 0x0f3cf0845c1782f5 0x40f3cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z731 : W := mkw 0xf0c30f7ba3e8fd90 0x3f0c30f7ba3e8fd9 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z732 : W := mkw 0x024023b1740068a0 0x0024023b1740068a 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z733 : W := mkw 0xd65865ef9b6647c6 0x6d65865ef9b6647c 0x30a383fe00000f08 0x130a383fe00000f0

def z734 : W := mkw 0x00c20b39a0606c00 0x000c20b39a0606c0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z735 : W := mkw 0xf003044203e89110 0xff003044203e8911 0x0304100003f80001 0x80304100003f8000

def z736 : W := mkw 0x74d34f754e53ca75 0x574d34f754e53ca7 0xa4092be01c0780f2 0x4a4092be01c0780f

def z737 : W := mkw 0x000d25c357570000 0x0000d25c35757000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z738 : W := mkw 0x534837f112444882 0x2534837f11244488 0x200103e000000000 0x0200103e00000000

def z739 : W := mkw 0x8410400eed332764 0x48410400eed33276 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z740 : W := mkw 0x034012b438006ae0 0x0034012b438006ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z741 : W := mkw 0x010052bcdc004ac0 0x0010052bcdc004ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z742 : W := mkw 0x010412b418064ac0 0x0010412b418064ac 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z743 : W := mkw 0xa53fffdfdf770f44 0xca53fffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z744 : W := mkw 0x0011465ecf330000 0x00011465ecf33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z745 : W := mkw 0x000516de9b260000 0x0000516de9b26000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z746 : W := mkw 0x010016f41a044ac0 0x0010016f41a044ac 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z747 : W := mkw 0x063cf0845c1782f7 0x6063cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z748 : W := mkw 0x72efbff112444882 0x372efbff11244488 0x200103e000000000 0x0200103e00000000

def z749 : W := mkw 0x00070f5b83660000 0x000070f5b8366000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z750 : W := mkw 0xf003044203ea9110 0x5f003044203ea911 0x0304180003ff8001 0xc0304180003ff800

def z751 : W := mkw 0xc6da6909e4792427 0x1c6da6909e479242 0x09144001e0780004 0x809144001e078000

def z752 : W := mkw 0x110516f61b86dad0 0x2110516f61b86dad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z753 : W := mkw 0x0fff046223776ee0 0x00fff046223776ee 0x8386180003fffff1 0xf8386180003fffff

def z754 : W := mkw 0x003fffdfdf770240 0x0003fffdfdf77024 0xffffffffffffffff 0xffffffffffffffff

def z755 : W := mkw 0x000825c176552020 0x0000825c17655202 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z756 : W := mkw 0xad87da1e89220f40 0xdad87da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z757 : W := mkw 0x040040acfc0066e0 0x0040040acfc0066e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z758 : W := mkw 0x0fc4fbbdfc026ee0 0xc0fc4fbbdfc026ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z759 : W := mkw 0xb51556f8f63d6ca5 0xab51556f8f63d6ca 0x291543e1e0780004 0x8291543e1e078000

def z760 : W := mkw 0x0ec0e909e4192421 0x00ec0e909e419242 0x09144001e0780004 0x809144001e078000

def z761 : W := mkw 0x09809ab418004ac0 0x009809ab418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z762 : W := mkw 0x424825c1765da0b3 0x2424825c1765da0b 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z763 : W := mkw 0x003fffdbd7770000 0x0003fffdbd777000 0x2b155be1e3ff8005 0xc2b155be1e3ff800

def z764 : W := mkw 0x000837d55e550000 0x0000837d55e55000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z765 : W := mkw 0x0008f5c55e550000 0x00008f5c55e55000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z766 : W := mkw 0xf4c30f7ba3e87d25 0x1f4c30f7ba3e87d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z767 : W := mkw 0x801000066dbbb375 0x4801000066dbbb37 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z768 : W := mkw 0xfcc3cf7ba3e87d00 0x1fcc3cf7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z769 : W := mkw 0xf0c30f7ba3e8fd13 0x3f0c30f7ba3e8fd1 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z770 : W := mkw 0xf003044203f99111 0x1f003044203f9911 0x0304180003ff8001 0xc0304180003ff800

def z771 : W := mkw 0xcfd2fbbdfc796ee5 0x1cfd2fbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z772 : W := mkw 0xcfc0fbbdfc086ee0 0x1cfc0fbbdfc086ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z773 : W := mkw 0x010c30845c1782d0 0xe010c30845c1782d 0x840828001c0780f2 0x4840828001c0780f

def z774 : W := mkw 0x00130f5b83730000 0x000130f5b8373000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z775 : W := mkw 0x020825c1565500a0 0x0020825c1565500a 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z776 : W := mkw 0x565865e176ddf0b7 0x2565865e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z777 : W := mkw 0x0100023000004ac0 0x00100023000004ac 0xf0e387fe00007ff8 0x3f0e387fe00007ff

def z778 : W := mkw 0xf24000202088f1b3 0x3f24000202088f1b 0x80000000000070f0 0x280000000000070f

def z779 : W := mkw 0xc1c6198db86ea6d0 0xfc1c6198db86ea6d 0x8d1c6801fc7f80f6 0xc8d1c6801fc7f80f

def z780 : W := mkw 0x84d04909e4392425 0x084d04909e439242 0x09144001e0780004 0x809144001e078000

def z781 : W := mkw 0x0f00f0845c1182f1 0x00f00f0845c1182f 0x840828001c0780f2 0x4840828001c0780f

def z782 : W := mkw 0x00c00b39e4006c20 0x000c00b39e4006c2 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z783 : W := mkw 0x504000202088f013 0x2504000202088f01 0x0000000000007000 0x2000000000000700

def z784 : W := mkw 0x0affffdfdf770000 0x00affffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z785 : W := mkw 0x524825e176dd70a0 0x0524825e176dd70a 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z786 : W := mkw 0x0100dabc98004ac0 0x00100dabc98004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z787 : W := mkw 0x003cf5cfdf770000 0x0003cf5cfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z788 : W := mkw 0x851052bcfc396ee5 0x0851052bcfc396ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z789 : W := mkw 0x043cf0845c170244 0x4043cf0845c17024 0x040828001c078002 0x4040828001c07800

def z790 : W := mkw 0x850000202088fff5 0x4850000202088fff 0x8082000000007ff0 0x38082000000007ff

def z791 : W := mkw 0x70c30f7323c87900 0x170c30f7323c8790 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z792 : W := mkw 0xd010044203fb9115 0x4d010044203fb911 0x0304180003ff8001 0xc0304180003ff800

def z793 : W := mkw 0x564000202088f2f7 0x6564000202088f2f 0x80000000000070f0 0x280000000000070f

def z794 : W := mkw 0x504000202088f031 0x0504000202088f03 0x80000000000070f0 0x280000000000070f

def z795 : W := mkw 0x504005e176ddf0b1 0x2504005e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z796 : W := mkw 0x8efae909e4792425 0x08efae909e479242 0x09144001e0780004 0x809144001e078000

def z797 : W := mkw 0x003fef5bc7770000 0x0003fef5bc777000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z798 : W := mkw 0x30c30f7ba3e07d00 0x030c30f7ba3e07d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z799 : W := mkw 0x52c000202088fcb3 0x252c000202088fcb 0x8082000000007ff0 0x38082000000007ff

def z800 : W := mkw 0x010012b41880dad0 0x0010012b41880dad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z801 : W := mkw 0x8015044203bf9115 0x48015044203bf911 0x0304180003ff8001 0xc0304180003ff800

def z802 : W := mkw 0xb10000202088ffd0 0xeb10000202088ffd 0x8082000000007ff0 0x38082000000007ff

def z803 : W := mkw 0x7bc7bff112444880 0xb7bc7bff11244488 0x200103e000000000 0x0200103e00000000

def z804 : W := mkw 0x100004606699f031 0x0100004606699f03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z805 : W := mkw 0xf2c30f7ba3e87d23 0x1f2c30f7ba3e87d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z806 : W := mkw 0x70c30f7b83e05900 0x170c30f7b83e0590 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z807 : W := mkw 0x303fffdfdf770000 0xa303fffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z808 : W := mkw 0x40c00b39a0486c00 0x040c00b39a0486c0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z809 : W := mkw 0x5277da3ea9aaf0b3 0x25277da3ea9aaf0b 0x9020801e000070f8 0x29020801e000070f

def z810 : W := mkw 0x010516d61b8693d0 0xe010516d61b8693d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z811 : W := mkw 0x434833b57c596ae3 0x0434833b57c596ae 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z812 : W := mkw 0x3001044203849110 0x2300104420384911 0x0200180003878001 0x4020018000387800

def z813 : W := mkw 0x0440412dec006660 0x00440412dec00666 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z814 : W := mkw 0x000004c61b869350 0x4000004c61b86935 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z815 : W := mkw 0x00830f5b83600c00 0x000830f5b83600c0 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z816 : W := mkw 0xf043056ba3e87500 0x1f043056ba3e8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z817 : W := mkw 0x0008bfd156550000 0x00008bfd15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z818 : W := mkw 0x5040077122c87800 0x05040077122c8780 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z819 : W := mkw 0xf003067aa3e87d00 0x1f003067aa3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z820 : W := mkw 0x8ed0400eedbbb775 0x48ed0400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z821 : W := mkw 0x300d044203d79110 0xe300d044203d7911 0x0304180003ff8001 0xc0304180003ff800

def z822 : W := mkw 0x053cf0845c1782f5 0xe053cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z823 : W := mkw 0x000b25c357750000 0x0000b25c35775000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z824 : W := mkw 0x0fc0fbb55c004ae0 0x00fc0fbb55c004ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z825 : W := mkw 0x000825c156558090 0x2000825c15655809 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z826 : W := mkw 0x0d88ffddde550e40 0x00d88ffddde550e4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z827 : W := mkw 0x3ec5ed4be786b530 0xe3ec5ed4be786b53 0x0a105801e3878005 0x40a105801e387800

def z828 : W := mkw 0xc2ca2bb9f4796ca3 0x1c2ca2bb9f4796ca 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z829 : W := mkw 0x002aadc156550000 0x0002aadc15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z830 : W := mkw 0x31871ef61b86dbd0 0xf31871ef61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z831 : W := mkw 0x310412b41886dbd0 0xe310412b41886dbd 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z832 : W := mkw 0x424825c176ddb033 0x0424825c176ddb03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z833 : W := mkw 0x0f08f0845c1502e0 0x00f08f0845c1502e 0x840828001c0780f2 0x4840828001c0780f

def z834 : W := mkw 0x8434d00eedbbb775 0x48434d00eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z835 : W := mkw 0x5008044203df9113 0x65008044203df911 0x0304180003ff8001 0xc0304180003ff800

def z836 : W := mkw 0x5240056166d9f0b3 0x25240056166d9f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z837 : W := mkw 0x0dc0dbbdb8006ec0 0x00dc0dbbdb8006ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z838 : W := mkw 0xc4504109e4792425 0x0c4504109e479242 0x09144001e0780004 0x809144001e078000

def z839 : W := mkw 0xf0c30f7ba3ecfd10 0x3f0c30f7ba3ecfd1 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z840 : W := mkw 0x003cfb9fdd370000 0x0003cfb9fdd37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z841 : W := mkw 0xf6c000202088fff7 0x7f6c000202088fff 0x8082000000007ff0 0x38082000000007ff

def z842 : W := mkw 0x0410f0845c138275 0x40410f0845c13827 0x840828001c0780f2 0x4840828001c0780f

def z843 : W := mkw 0x84186109e4792425 0x084186109e479242 0x09144001e0780004 0x809144001e078000

def z844 : W := mkw 0xc650400eedbbb777 0x4c650400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z845 : W := mkw 0x524025e176ccf0b0 0x2524025e176ccf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z846 : W := mkw 0xf0d30f7ba3ea7d04 0x5f0d30f7ba3ea7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z847 : W := mkw 0x043fffdfdf770260 0x0043fffdfdf77026 0xff7dffffffff80ff 0xcff7dffffffff80f

def z848 : W := mkw 0x504000202088f090 0x2504000202088f09 0x80000000000070f0 0x280000000000070f

def z849 : W := mkw 0x8410e909e4392425 0x08410e909e439242 0x09144001e0780004 0x809144001e078000

def z850 : W := mkw 0x52c82ff112444882 0x252c82ff11244488 0x200103e000000000 0x0200103e00000000

def z851 : W := mkw 0xb0830f7b83e05d00 0x1b0830f7b83e05d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z852 : W := mkw 0x0400400cec112660 0x00400400cec11266 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z853 : W := mkw 0xf0c1067aa3a87d00 0x1f0c1067aa3a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z854 : W := mkw 0x000000064d939350 0x4000000064d93935 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z855 : W := mkw 0x0bc8bff112444880 0x00bc8bff11244488 0x200103e000000000 0x0200103e00000000

def z856 : W := mkw 0x03c03bbdfc006ee0 0x003c03bbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z857 : W := mkw 0xcfd8fbbdfc796ee7 0x0cfd8fbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z858 : W := mkw 0xa415400eedbbb775 0xca415400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z859 : W := mkw 0xb007044203a69110 0xfb007044203a6911 0x0200180003878001 0x4020018000387800

def z860 : W := mkw 0x80c30f7ba3e87d00 0x080c30f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z861 : W := mkw 0x0fc02bb9f4006ee0 0x00fc02bb9f4006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z862 : W := mkw 0xf0c000202088fd10 0xff0c000202088fd1 0x0082000000007f00 0x30082000000007f0

def z863 : W := mkw 0x043cf0845c170260 0x0043cf0845c17026 0x840828001c0780f2 0x4840828001c0780f

def z864 : W := mkw 0x0fe7fbbdfc006ee0 0x00fe7fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z865 : W := mkw 0xf5c000202088fff5 0xff5c000202088fff 0x8082000000007ff0 0x38082000000007ff

def z866 : W := mkw 0xf043077323e87900 0x1f043077323e8790 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z867 : W := mkw 0x724000202088f1b3 0xe724000202088f1b 0x80000000000070f0 0x280000000000070f

def z868 : W := mkw 0x110414e61b86d3d0 0xe110414e61b86d3d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z869 : W := mkw 0x024825e17655e0b3 0x2024825e17655e0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z870 : W := mkw 0x1000044203869110 0x6100004420386911 0x0200180003878001 0x4020018000387800

def z871 : W := mkw 0x000dffdfdf570000 0x0000dffdfdf57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z872 : W := mkw 0x000f3fdfdf770000 0x0000f3fdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z873 : W := mkw 0x8618600eedbbb777 0x48618600eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z874 : W := mkw 0x3001067a83a05900 0x03001067a83a0590 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z875 : W := mkw 0x2db7da1e89220f40 0xc2db7da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z876 : W := mkw 0xa1b7da1e89220f40 0xda1b7da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z877 : W := mkw 0x043ae909e4712420 0x0043ae909e471242 0x09144001e0780004 0x809144001e078000

def z878 : W := mkw 0xfec30f7ba3e87d20 0x1fec30f7ba3e87d2 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z879 : W := mkw 0x003a25c156750000 0x0003a25c15675000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z880 : W := mkw 0x724927f112444882 0x2724927f11244488 0x200103e000000000 0x0200103e00000000

def z881 : W := mkw 0x0038e5c156550000 0x00038e5c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z882 : W := mkw 0x0ec8e909e4512420 0x00ec8e909e451242 0x09144001e0780004 0x809144001e078000

def z883 : W := mkw 0x8018044203ff9115 0x48018044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z884 : W := mkw 0x010412b61986dbd0 0xe010412b61986dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z885 : W := mkw 0x843fffdfdf770404 0x0843fffdfdf77040 0x7f7dffffffff800f 0xc7f7dffffffff800

def z886 : W := mkw 0x8410400eedbb3760 0x08410400eedbb376 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z887 : W := mkw 0x100000202088f0b1 0x2100000202088f0b 0x80000000000070f0 0x280000000000070f

def z888 : W := mkw 0x2dbfffdfdf770f40 0xc2dbfffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z889 : W := mkw 0x0fc0fbbdfc116ee0 0x00fc0fbbdfc116ee 0xffffffffffffffff 0xffffffffffffffff

def z890 : W := mkw 0xa5975a1e89220f44 0xda5975a1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z891 : W := mkw 0x303fed4bc7f79110 0xe303fed4bc7f7911 0x0b145801e3ff8005 0xc0b145801e3ff800

def z892 : W := mkw 0x0f38f0845c1102e0 0x00f38f0845c1102e 0x840820001c0000f2 0x0840820001c0000f

def z893 : W := mkw 0x734516f61b86dbd2 0xe734516f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z894 : W := mkw 0x7bcbbff112444882 0x37bcbbff11244488 0x200103e000000000 0x0200103e00000000

def z895 : W := mkw 0x310012b418004ac0 0xa310012b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z896 : W := mkw 0x8400400eedaab770 0x48400400eedaab77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z897 : W := mkw 0x0000054146510000 0x0000005414651000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z898 : W := mkw 0xf410400eedbbb775 0x5f410400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z899 : W := mkw 0xf0c000202088fd90 0x3f0c000202088fd9 0x8082000000007ff0 0x38082000000007ff

def z900 : W := mkw 0x3105165203869910 0xe310516520386991 0x0200180003878001 0x4020018000387800

def z901 : W := mkw 0x01c01bb518004ac0 0x001c01bb518004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z902 : W := mkw 0x0010400eedbbb371 0x40010400eedbbb37 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z903 : W := mkw 0x0410400ecdb39375 0x40410400ecdb3937 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z904 : W := mkw 0xf0c000202088fd13 0x3f0c000202088fd1 0x0082000000007f00 0x30082000000007f0

def z905 : W := mkw 0x724b25e176ddf0b3 0x3724b25e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z906 : W := mkw 0xd24000202088f1b7 0x6d24000202088f1b 0x80000000000070f0 0x280000000000070f

def z907 : W := mkw 0xf3c000202088fff3 0xff3c000202088fff 0x8082000000007ff0 0x38082000000007ff

def z908 : W := mkw 0x024021a9f40064a0 0x0024021a9f40064a 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z909 : W := mkw 0x72c000202088f8b3 0x372c000202088f8b 0x80000000000070f0 0x280000000000070f

def z910 : W := mkw 0x100825e176ddf0b1 0x2100825e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z911 : W := mkw 0x0037dededf370000 0x00037dededf37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z912 : W := mkw 0x50400569a2c87400 0x050400569a2c8740 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z913 : W := mkw 0xf2c30f7ba3e87da0 0x1f2c30f7ba3e87da 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z914 : W := mkw 0x8400400eedb9b771 0x08400400eedb9b77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z915 : W := mkw 0xced2e909e4792425 0x1ced2e909e479242 0x09144001e0780004 0x809144001e078000

def z916 : W := mkw 0x001b6fdfdf770000 0x0001b6fdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z917 : W := mkw 0x524825e156d5d092 0x2524825e156d5d09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z918 : W := mkw 0xfac3af7ba3e87d00 0x1fac3af7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z919 : W := mkw 0x310000202088fbf1 0xe310000202088fbf 0x8082000000007ff0 0x38082000000007ff

def z920 : W := mkw 0x050052b45c004ae0 0x0050052b45c004ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z921 : W := mkw 0x0fc0fbbd98004ec0 0x00fc0fbbd98004ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z922 : W := mkw 0x8fc0fbbdfc086ee5 0x08fc0fbbdfc086ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z923 : W := mkw 0x84134a1e89220744 0x484134a1e8922074 0x10a2801e00000f08 0x110a2801e00000f0

def z924 : W := mkw 0x310116f61b84dbd0 0x2310116f61b84dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z925 : W := mkw 0x100004e0328cf090 0x2100004e0328cf09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z926 : W := mkw 0x5f40f0a47c88f2f3 0x25f40f0a47c88f2f 0x840820001c0070f2 0x2840820001c0070f

def z927 : W := mkw 0x0013ffdfdf730000 0x00013ffdfdf73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z928 : W := mkw 0xf0c30f7b83604d00 0x1f0c30f7b83604d0 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z929 : W := mkw 0x0000023408004a40 0x00000023408004a4 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z930 : W := mkw 0x01c0fbbdfc006ec0 0x001c0fbbdfc006ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z931 : W := mkw 0x4fc0fbbdfc486ee0 0x04fc0fbbdfc486ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z932 : W := mkw 0x80c00b39a0286c00 0x080c00b39a0286c0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z933 : W := mkw 0xf0fcf0a47c9f7d00 0x1f0fcf0a47c9f7d0 0x048a28001c07ff02 0x7048a28001c07ff0

def z934 : W := mkw 0xc0c20b3ba1e87d00 0x1c0c20b3ba1e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z935 : W := mkw 0x003cffddde570000 0x0003cffddde57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z936 : W := mkw 0x003efdcdde770000 0x0003efdcdde77000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z937 : W := mkw 0x313ae929c4f1dbd0 0xe313ae929c4f1dbd 0x89964001e0787ff4 0xb89964001e0787ff

def z938 : W := mkw 0x060860845c1582f3 0x2060860845c1582f 0x840828001c0780f2 0x4840828001c0780f

def z939 : W := mkw 0x310504620386d990 0xe310504620386d99 0x0200180003878001 0x4020018000387800

def z940 : W := mkw 0x310004e61b86dbd0 0xe310004e61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z941 : W := mkw 0x000002360982db50 0x4000002360982db5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z942 : W := mkw 0x0400618dfc002660 0x00400618dfc00266 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z943 : W := mkw 0x003f65cfdf770000 0x0003f65cfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z944 : W := mkw 0xff03f4c65fe813e0 0x1ff03f4c65fe813e 0x870c30001ff800f3 0x8870c30001ff800f

def z945 : W := mkw 0x3037044203a69110 0xe3037044203a6911 0x0200180003878001 0x4020018000387800

def z946 : W := mkw 0x0bc0bbb57c006ae0 0x00bc0bbb57c006ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z947 : W := mkw 0x80030f5b83600500 0x080030f5b8360050 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z948 : W := mkw 0x8fd0da3ea9aafff5 0x48fd0da3ea9aafff 0x90a2801e00007ff8 0x390a2801e00007ff

def z949 : W := mkw 0x500804e076ddf0b3 0x2500804e076ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z950 : W := mkw 0x000927d357550000 0x0000927d35755000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z951 : W := mkw 0x3bc516f61b86dbd0 0xe3bc516f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z952 : W := mkw 0x80000b1ba1a83500 0x080000b1ba1a8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z953 : W := mkw 0x52c825e176ddfcb3 0x252c825e176ddfcb 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z954 : W := mkw 0x0ff8fbbdfc116ee0 0x00ff8fbbdfc116ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z955 : W := mkw 0x010033b55c004ac0 0x0010033b55c004ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z956 : W := mkw 0x00c00f79a2406c00 0x000c00f79a2406c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z957 : W := mkw 0x0fc8fbbdfc116ee3 0x00fc8fbbdfc116ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z958 : W := mkw 0x02c0fbbdfc006ca0 0x002c0fbbdfc006ca 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z959 : W := mkw 0xa0830f5ba3e83d00 0x1a0830f5ba3e83d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z960 : W := mkw 0xf0c000202088fd31 0x1f0c000202088fd3 0x8082000000007ff0 0x38082000000007ff

def z961 : W := mkw 0xa105121e89220f40 0xca105121e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z962 : W := mkw 0x4fc0fbbdfc086ee3 0x04fc0fbbdfc086ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z963 : W := mkw 0x003f4f5fcf770000 0x0003f4f5fcf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z964 : W := mkw 0xffc000202088fff0 0xfffc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z965 : W := mkw 0x5bc000202088f8b3 0x25bc000202088f8b 0x80000000000070f0 0x280000000000070f

def z966 : W := mkw 0x001044cedf370000 0x0001044cedf37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z967 : W := mkw 0x003fffdfdf770340 0x4003fffdfdf77034 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z968 : W := mkw 0x041860845c178275 0x4041860845c17827 0x840828001c0780f2 0x4840828001c0780f

def z969 : W := mkw 0x310106f21384dbd0 0xe310106f21384dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z970 : W := mkw 0x0d00d2b418004ac0 0x00d00d2b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z971 : W := mkw 0x002cb5c156550000 0x0002cb5c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z972 : W := mkw 0x0d8012b418004ec0 0x00d8012b418004ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z973 : W := mkw 0x0d80fbbddc004ec0 0x00d80fbbddc004ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z974 : W := mkw 0x4fc2fbbdfc406ee0 0x14fc2fbbdfc406ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z975 : W := mkw 0xf0c30f7ba3e8fd10 0xff0c30f7ba3e8fd1 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z976 : W := mkw 0x8bd0bbb311bbd995 0x48bd0bbb311bbd99 0x23051be003ff8001 0xc23051be003ff800

def z977 : W := mkw 0xf2c30a3aa1a8fdb3 0x3f2c30a3aa1a8fdb 0x90a2801e00007ff8 0x390a2801e00007ff

def z978 : W := mkw 0x8510521e89220f44 0x48510521e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z979 : W := mkw 0xf017044203ff9115 0xff017044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z980 : W := mkw 0x003fedcbd7770000 0x0003fedcbd777000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z981 : W := mkw 0x0400400eed9bb771 0x40400400eed9bb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z982 : W := mkw 0x0037df5fcf730000 0x00037df5fcf73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z983 : W := mkw 0x7007044203c69110 0xf7007044203c6911 0x0200180003878001 0x4020018000387800

def z984 : W := mkw 0x0d37da1e89220240 0x00d37da1e8922024 0x1020801e00000008 0x01020801e0000000

def z985 : W := mkw 0x5befbff112444882 0x25befbff11244488 0x200103e000000000 0x0200103e00000000

def z986 : W := mkw 0xa4b7da1e89220f44 0x5a4b7da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z987 : W := mkw 0x310106760b82dbd0 0xe310106760b82dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z988 : W := mkw 0x061060845c1382f5 0x4061060845c1382f 0x840828001c0780f2 0x4840828001c0780f

def z989 : W := mkw 0xb40000202088ff75 0x4b40000202088ff7 0x8082000000007ff0 0x38082000000007ff

def z990 : W := mkw 0x310d37f112444880 0xa310d37f11244488 0x200103e000000000 0x0200103e00000000

def z991 : W := mkw 0x0100bbb518004ac0 0x00100bbb518004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z992 : W := mkw 0x0ff2fbbdfc206ee0 0x00ff2fbbdfc206ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z993 : W := mkw 0x503fffdfdf770002 0x2503fffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z994 : W := mkw 0xb10516f61baedbd0 0xeb10516f61baedbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z995 : W := mkw 0xb0030f7ba3e87d00 0x0b0030f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z996 : W := mkw 0xd658654be7ffb537 0x6d658654be7ffb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z997 : W := mkw 0x050052bc98004ec0 0x0050052bc98004ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z998 : W := mkw 0xa28b2a9ad5358db3 0x3a28b2a9ad5358db 0x94aaa81e1c078ffa 0x594aaa81e1c078ff

def z999 : W := mkw 0x84124909e4792425 0x084124909e479242 0x09144001e0780004 0x809144001e078000

def z1000 : W := mkw 0x023fffdfdf770023 0x0023fffdfdf77002 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1001 : W := mkw 0xa1bfffdfdf770f40 0xda1bfffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1002 : W := mkw 0x110416f41a86dad0 0xe110416f41a86dad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1003 : W := mkw 0x210512b61906cbd0 0xe210512b61906cbd 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z1004 : W := mkw 0xb03f044203ff9115 0xeb03f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1005 : W := mkw 0x841865cfdf770744 0x4841865cfdf77074 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1006 : W := mkw 0x8410400ecdb39754 0x48410400ecdb3975 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1007 : W := mkw 0x500825c156550002 0x2500825c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1008 : W := mkw 0x8fd0fbbdfc206ee4 0x08fd0fbbdfc206ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1009 : W := mkw 0xd2c825e176ddf4b3 0x3d2c825e176ddf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1010 : W := mkw 0x4efae909e4792423 0x04efae909e479242 0x09144001e0780004 0x809144001e078000

def z1011 : W := mkw 0x0f3cf0845c1782f3 0x20f3cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1012 : W := mkw 0x0037fb9fdd330000 0x00037fb9fdd33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1013 : W := mkw 0x40ffffdfdf770000 0x140ffffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1014 : W := mkw 0x0fc4fbbdfc046ee0 0xa0fc4fbbdfc046ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1015 : W := mkw 0x8432c80eedbbb775 0x48432c80eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1016 : W := mkw 0x8010000ea9bbb755 0x48010000ea9bbb75 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1017 : W := mkw 0x013fffdfdf7702c0 0x0013fffdfdf7702c 0xff7dffffffff80ff 0xcff7dffffffff80f

def z1018 : W := mkw 0x000b0f5b83750000 0x0000b0f5b8375000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z1019 : W := mkw 0x0037dfdf9b660000 0x00037dfdf9b66000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1020 : W := mkw 0x124825e176d5f0b0 0x2124825e176d5f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1021 : W := mkw 0x0f0012b418004ae0 0x00f0012b418004ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1022 : W := mkw 0x8e10e00eedbbb775 0x48e10e00eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1023 : W := mkw 0x100004e41a84d2d0 0x2100004e41a84d2d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1024 : W := mkw 0x9010044203bf9115 0x69010044203bf911 0x0304180003ff8001 0xc0304180003ff800

def z1025 : W := mkw 0x8013044203fb9115 0x48013044203fb911 0x0304180003ff8001 0xc0304180003ff800

def z1026 : W := mkw 0x70c30f79a2c87c00 0x170c30f79a2c87c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1027 : W := mkw 0x3001067223887900 0x0300106722388790 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1028 : W := mkw 0x00c00b3ba1206c00 0x000c00b3ba1206c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1029 : W := mkw 0x0fc8fbbdfc156ee0 0x00fc8fbbdfc156ee 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z1030 : W := mkw 0x000000046c99b271 0x0000000046c99b27 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1031 : W := mkw 0x3fc0fbbdfc006ee0 0xa3fc0fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1032 : W := mkw 0x8000054ba3e83500 0x08000054ba3e8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1033 : W := mkw 0x000bffdfdf750000 0x0000bffdfdf75000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1034 : W := mkw 0xd0c20d6ba3e87500 0x1d0c20d6ba3e8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1035 : W := mkw 0x010012b47c006ae0 0x0010012b47c006ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1036 : W := mkw 0x3001077303c05900 0x03001077303c0590 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1037 : W := mkw 0xe0c30f5ba3682d00 0x1e0c30f5ba3682d0 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z1038 : W := mkw 0xb0c10f7ba3a87d00 0x0b0c10f7ba3a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1039 : W := mkw 0x000825e156554080 0x0000825e15655408 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1040 : W := mkw 0x0000218154110000 0x0000021815411000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1041 : W := mkw 0x0f18f0845c1782f7 0x60f18f0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1042 : W := mkw 0x0d3cf0845c170240 0x00d3cf0845c17024 0x040828001c078002 0x4040828001c07800

def z1043 : W := mkw 0x0fecfbbdfc046ee0 0x00fecfbbdfc046ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1044 : W := mkw 0x303d044203979110 0xe303d04420397911 0x0200180003878001 0x4020018000387800

def z1045 : W := mkw 0x524025e176d9f0b1 0x0524025e176d9f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1046 : W := mkw 0xd2c000202088f4b3 0x3d2c000202088f4b 0x80000000000070f0 0x280000000000070f

def z1047 : W := mkw 0xf2c30f7ba3e87d82 0x3f2c30f7ba3e87d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1048 : W := mkw 0x030830845c1582f3 0x2030830845c1582f 0x840828001c0780f2 0x4840828001c0780f

def z1049 : W := mkw 0x7fc000202088fff3 0xe7fc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z1050 : W := mkw 0xf0c30f79a2686c00 0x1f0c30f79a2686c0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z1051 : W := mkw 0x710516f61b8edbd3 0xe710516f61b8edbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1052 : W := mkw 0xa1871fdf9b660f40 0xda1871fdf9b660f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1053 : W := mkw 0xf4d34d4be7fbb535 0x5f4d34d4be7fbb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1054 : W := mkw 0x300d044203979113 0xe300d04420397911 0x0200180003878001 0x4020018000387800

def z1055 : W := mkw 0x051050845c1382f5 0x4051050845c1382f 0x840828001c0780f2 0x4840828001c0780f

def z1056 : W := mkw 0x20030f5b83600900 0x020030f5b8360090 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z1057 : W := mkw 0x0f00f2bcfc006ee0 0x00f00f2bcfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1058 : W := mkw 0x001d77dfdf770000 0x0001d77dfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1059 : W := mkw 0x0010454fcf730000 0x00010454fcf73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1060 : W := mkw 0x72c825e176ddf8b3 0x372c825e176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1061 : W := mkw 0x100005e112c4d090 0x2100005e112c4d09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1062 : W := mkw 0x5d88de5c8add9e53 0x25d88de5c8add9e5 0x13a6981e03ff8f09 0xd13a6981e03ff8f0

def z1063 : W := mkw 0x3001044203829110 0x4300104420382911 0x0200180003878001 0x4020018000387800

def z1064 : W := mkw 0x8c90c80eedbbb775 0x48c90c80eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1065 : W := mkw 0xf0c70f7ba3ee7d00 0x1f0c70f7ba3ee7d0 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z1066 : W := mkw 0xf1c30f7ba3e87d80 0xbf1c30f7ba3e87d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1067 : W := mkw 0x7005044203ce9110 0xe7005044203ce911 0x0304180003ff8001 0xc0304180003ff800

def z1068 : W := mkw 0xf0cb0f7ba3ec7d02 0x3f0cb0f7ba3ec7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1069 : W := mkw 0xcfcafbbdfc796ee3 0x1cfcafbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1070 : W := mkw 0x3b05b6f61b86dbd0 0xe3b05b6f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1071 : W := mkw 0x504825e176ddf090 0x2504825e176ddf09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1072 : W := mkw 0x020825c176ddb0b3 0x2020825c176ddb0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1073 : W := mkw 0x043fffdfdf770025 0x0043fffdfdf77002 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1074 : W := mkw 0x5248212120c8f0b3 0x25248212120c8f0b 0x80000000000070f0 0x280000000000070f

def z1075 : W := mkw 0xf0c00b3ba1a87d00 0x1f0c00b3ba1a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1076 : W := mkw 0x0010618fdd330000 0x00010618fdd33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1077 : W := mkw 0x8410da1e89220744 0x48410da1e8922074 0x10a2801e00000f08 0x110a2801e00000f0

def z1078 : W := mkw 0x0fc052bcfc006ee0 0x00fc052bcfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1079 : W := mkw 0xf0c30f7ba3e8fd31 0x1f0c30f7ba3e8fd3 0xfbf7d7ffe3f87ffd 0xbfbf7d7ffe3f87ff

def z1080 : W := mkw 0x84904a1e89220f44 0x484904a1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1081 : W := mkw 0x330d36f61b86dbd2 0xe330d36f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1082 : W := mkw 0xc0c30f5ba3e83500 0x1c0c30f5ba3e8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1083 : W := mkw 0x003affddde750000 0x0003affddde75000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1084 : W := mkw 0x4ffafbbdfc796ee3 0x04ffafbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1085 : W := mkw 0xa51556dedf370f44 0xca51556dedf370f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1086 : W := mkw 0x8010400eedbbb531 0x08010400eedbbb53 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1087 : W := mkw 0xcffafbbdfc796ee0 0x1cffafbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1088 : W := mkw 0xf0c70d4ba3eeb510 0xff0c70d4ba3eeb51 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1089 : W := mkw 0xbfc000202088fff5 0xebfc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z1090 : W := mkw 0x8d10d00eedbbb775 0x48d10d00eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1091 : W := mkw 0x00000006298ab350 0x400000006298ab35 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1092 : W := mkw 0x5b48b5e176ddf0b3 0x25b48b5e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1093 : W := mkw 0x0340fbbdfc006ae0 0x00340fbbdfc006ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1094 : W := mkw 0x0fd0fbbdfc316ee0 0x00fd0fbbdfc316ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1095 : W := mkw 0x0fc0db3da8006ee0 0x00fc0db3da8006ee 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1096 : W := mkw 0x000b2fd156550000 0x0000b2fd15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1097 : W := mkw 0x700d044203c69112 0xe700d044203c6911 0x0200180003878001 0x4020018000387800

def z1098 : W := mkw 0x0ec0ebb9f4006ca0 0x00ec0ebb9f4006ca 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1099 : W := mkw 0x634d33176d5b2b63 0xc634d33176d5b2b6 0x19b6c01fe0780f0c 0x919b6c01fe0780f0

def z1100 : W := mkw 0x0fbfffdfdf770ee0 0x00fbfffdfdf770ee 0xffffffffffff8fff 0xdffffffffffff8ff

def z1101 : W := mkw 0x31071ff112444880 0xa31071ff11244488 0x200103e000000000 0x0200103e00000000

def z1102 : W := mkw 0xa4bfffdfdf770f44 0x5a4bfffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1103 : W := mkw 0x000002b010004880 0x0000002b01000488 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1104 : W := mkw 0x024821a1749df0b3 0x2024821a1749df0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1105 : W := mkw 0x0fc0023020006ee0 0x00fc0023020006ee 0xf0e387fe00007ff8 0x3f0e387fe00007ff

def z1106 : W := mkw 0x0f00fb9dfc0026e0 0x00f00fb9dfc0026e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1107 : W := mkw 0xa411421e89220f44 0x4a411421e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1108 : W := mkw 0x8001065aa3a83500 0x08001065aa3a8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1109 : W := mkw 0x00104b1fcd330000 0x000104b1fcd33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1110 : W := mkw 0x0fc0dabcb8006ee0 0x00fc0dabcb8006ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1111 : W := mkw 0x003f2fdbd7770000 0x0003f2fdbd777000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1112 : W := mkw 0x724000202088f9b3 0x2724000202088f9b 0x8082000000007ff0 0x38082000000007ff

def z1113 : W := mkw 0xad93da1e89220f44 0x5ad93da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1114 : W := mkw 0x5040056323c87100 0x05040056323c8710 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1115 : W := mkw 0x013afbbddc714ac0 0x0013afbbddc714ac 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1116 : W := mkw 0x300516f61b86db50 0x4300516f61b86db5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1117 : W := mkw 0x3001044203809110 0xe300104420380911 0x0200100003800001 0x0020010000380000

def z1118 : W := mkw 0x010012b619024ac0 0x0010012b619024ac 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1119 : W := mkw 0x312db6f61b86dbd0 0xe312db6f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1120 : W := mkw 0x0010529edd330000 0x00010529edd33000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1121 : W := mkw 0x002f25c156550000 0x0002f25c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1122 : W := mkw 0x5bc825e176ddf8b3 0x25bc825e176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1123 : W := mkw 0x310516f61b865bc0 0x0310516f61b865bc 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1124 : W := mkw 0x310716f61be6dbd0 0xe310716f61be6dbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z1125 : W := mkw 0x736fbff112444882 0xa736fbff11244488 0x200103e000000000 0x0200103e00000000

def z1126 : W := mkw 0x0005044203869110 0x4000504420386911 0x0200180003878001 0x4020018000387800

def z1127 : W := mkw 0x8410400ae5b9b535 0x08410400ae5b9b53 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1128 : W := mkw 0x000005c112440000 0x0000005c11244000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1129 : W := mkw 0x041040066d9bb375 0x4041040066d9bb37 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1130 : W := mkw 0xffc000202088fff5 0x5ffc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z1131 : W := mkw 0x04c0fbbdfc006e60 0x004c0fbbdfc006e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1132 : W := mkw 0x000000a07499f0b1 0x0000000a07499f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1133 : W := mkw 0x003f054303770000 0x0003f05430377000 0x6b555fe1e3ff8005 0xc6b555fe1e3ff800

def z1134 : W := mkw 0xc0c30f7ba3686c00 0x1c0c30f7ba3686c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1135 : W := mkw 0xb005044203ae9110 0xeb005044203ae911 0x0304180003ff8001 0xc0304180003ff800

def z1136 : W := mkw 0x013fffdfdf770a40 0x0013fffdfdf770a4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1137 : W := mkw 0x703fffdfdf770000 0x1703fffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1138 : W := mkw 0x310016f41a84dbd0 0xe310016f41a84dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1139 : W := mkw 0x0f10f0845c1302e0 0x00f10f0845c1302e 0x840828001c0780f2 0x4840828001c0780f

def z1140 : W := mkw 0x203fffdfdf770900 0x0203fffdfdf77090 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1141 : W := mkw 0x210512b418004ac0 0x8210512b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1142 : W := mkw 0x0fc033b57c006ee0 0x00fc033b57c006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1143 : W := mkw 0x5fc0fbbdfc006ee2 0x25fc0fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1144 : W := mkw 0x000106560b829350 0x4000106560b82935 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1145 : W := mkw 0x8410400cecb9b675 0x08410400cecb9b67 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1146 : W := mkw 0x8ffafbbdfc796ee5 0x08ffafbbdfc796ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1147 : W := mkw 0x000004c056150000 0x0000004c05615000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1148 : W := mkw 0xf24825e176ddf1b3 0x3f24825e176ddf1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1149 : W := mkw 0x0bc0bbbdb8006ec0 0x00bc0bbbdb8006ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1150 : W := mkw 0x00030f7b83604800 0x000030f7b8360480 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1151 : W := mkw 0xd03f044203ff9117 0x6d03f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1152 : W := mkw 0x8000023aa1a87d00 0x08000023aa1a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1153 : W := mkw 0x00c00bb9b0006c80 0x000c00bb9b0006c8 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1154 : W := mkw 0xf0830f5b83e81d00 0x1f0830f5b83e81d0 0x7bf7d7ffe3f80f0d 0x97bf7d7ffe3f80f0

def z1155 : W := mkw 0x300506f21386d990 0xe300506f21386d99 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1156 : W := mkw 0xf0c30f7ba3e8fd10 0x1f0c30f7ba3e8fd1 0xffffffffffffffff 0xffffffffffffffff

def z1157 : W := mkw 0x074073bdfc006ee0 0x0074073bdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1158 : W := mkw 0xb515523ea9aafff5 0xeb515523ea9aafff 0x90a2801e00007ff8 0x390a2801e00007ff

def z1159 : W := mkw 0x3015044203b79110 0xe3015044203b7911 0x0304180003ff8001 0xc0304180003ff800

def z1160 : W := mkw 0x7bcdbff112444882 0xa7bcdbff11244488 0x200103e000000000 0x0200103e00000000

def z1161 : W := mkw 0x310516f41a84dad0 0xa310516f41a84dad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1162 : W := mkw 0x0fc0bbb538006ee0 0x00fc0bbb538006ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1163 : W := mkw 0x734000202088f8b3 0xa734000202088f8b 0x80000000000070f0 0x280000000000070f

def z1164 : W := mkw 0xf1c71a3ea9aaffd0 0xff1c71a3ea9aaffd 0x90a2801e00007ff8 0x390a2801e00007ff

def z1165 : W := mkw 0xf0ef0f7ba3ec7d00 0x1f0ef0f7ba3ec7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1166 : W := mkw 0x0000129418000240 0x0000012941800024 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1167 : W := mkw 0x70050442038e9113 0xe70050442038e911 0x0200180003878001 0x4020018000387800

def z1168 : W := mkw 0xadb7da1e89220f40 0x1adb7da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1169 : W := mkw 0x524825e15655c0b3 0x2524825e15655c0b 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z1170 : W := mkw 0x00c00b39a0887c00 0x000c00b39a0887c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1171 : W := mkw 0xf01b044203ff9117 0x7f01b044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1172 : W := mkw 0xf0c30f7ba3e8fd15 0x5f0c30f7ba3e8fd1 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1173 : W := mkw 0x0f10f0845c1102e5 0x00f10f0845c1102e 0x840820001c0000f2 0x0840820001c0000f

def z1174 : W := mkw 0xb415444ae7bfb535 0xeb415444ae7bfb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1175 : W := mkw 0xf0030f5ba3e83500 0x1f0030f5ba3e8350 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1176 : W := mkw 0x843fed4be7ffb535 0x4843fed4be7ffb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1177 : W := mkw 0x004001216499f031 0x0004001216499f03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1178 : W := mkw 0x7fc0fbbdfc006ee0 0x17fc0fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1179 : W := mkw 0x724825e176ddf1b3 0xe724825e176ddf1b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1180 : W := mkw 0x0000129619829350 0x4000012961982935 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1181 : W := mkw 0xf041077ba3e87d00 0x0f041077ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1182 : W := mkw 0x0037da1e89220340 0x40037da1e8922034 0x10a2801e00000f08 0x110a2801e00000f0

def z1183 : W := mkw 0x864000202088f7f5 0x4864000202088f7f 0x8082000000007ff0 0x38082000000007ff

def z1184 : W := mkw 0x5048056166ddf033 0x25048056166ddf03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1185 : W := mkw 0x010412b418024ac0 0xc010412b418024ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1186 : W := mkw 0x8db7da1e89220f44 0x48db7da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1187 : W := mkw 0x013cf2b45c174ac0 0x0013cf2b45c174ac 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z1188 : W := mkw 0x803fffdfdf770104 0x4803fffdfdf77010 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1189 : W := mkw 0xa03fffdfdf770100 0x1a03fffdfdf77010 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1190 : W := mkw 0x50c30f7ba3e87c00 0x050c30f7ba3e87c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1191 : W := mkw 0x310514c213869190 0xe310514c21386919 0x0200180003878001 0x4020018000387800

def z1192 : W := mkw 0x010516f61b86dbd0 0x4010516f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1193 : W := mkw 0x0f00fbbddc004ae0 0x00f00fbbddc004ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1194 : W := mkw 0x0feafbbdfc406ee0 0x00feafbbdfc406ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1195 : W := mkw 0xc67ae909e4792427 0x0c67ae909e479242 0x09144001e0780004 0x809144001e078000

def z1196 : W := mkw 0xf0f3cf7ba3e87d00 0x1f0f3cf7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1197 : W := mkw 0x011450845c1782d0 0xe011450845c1782d 0x840828001c0780f2 0x4840828001c0780f

def z1198 : W := mkw 0x030032b45c004ae0 0x0030032b45c004ae 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1199 : W := mkw 0x002fbfd75f570000 0x0002fbfd75f57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1200 : W := mkw 0x002fbfdbd7750000 0x0002fbfdbd775000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1201 : W := mkw 0x300516f61b86d990 0x2300516f61b86d99 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1202 : W := mkw 0x000d37d156550000 0x0000d37d15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1203 : W := mkw 0x7009044203dd9113 0x27009044203dd911 0x0304180003ff8001 0xc0304180003ff800

def z1204 : W := mkw 0x8400400cec99b775 0x48400400cec99b77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1205 : W := mkw 0x300514c61b869110 0xe300514c61b86911 0x060838001f878003 0x4060838001f87800

def z1206 : W := mkw 0xf0c70f7ba3ea7d00 0xdf0c70f7ba3ea7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1207 : W := mkw 0x2fc3fbbdfc006ee0 0x12fc3fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1208 : W := mkw 0x010012bcb8006ec0 0x0010012bcb8006ec 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1209 : W := mkw 0x213fffdfdf770800 0x8213fffdfdf77080 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1210 : W := mkw 0x0e3fffdfdf770020 0x00e3fffdfdf77002 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1211 : W := mkw 0x000516d61b060240 0x0000516d61b06024 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1212 : W := mkw 0x000825c156d59010 0x0000825c156d5901 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1213 : W := mkw 0x020825c156550023 0x0020825c15655002 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1214 : W := mkw 0xb10516f61b8edbd5 0xeb10516f61b8edbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1215 : W := mkw 0xf0c000202088fd15 0x5f0c000202088fd1 0x0082000000007f00 0x30082000000007f0

def z1216 : W := mkw 0x52ca2de176ddf0b3 0x352ca2de176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1217 : W := mkw 0x300106720380d910 0x0300106720380d91 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1218 : W := mkw 0x0fd0fbbdfc116ee5 0x00fd0fbbdfc116ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1219 : W := mkw 0x724825e176ddf9b3 0x2724825e176ddf9b 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z1220 : W := mkw 0x564000202088f6f3 0x2564000202088f6f 0x8082000000007ff0 0x38082000000007ff

def z1221 : W := mkw 0x003befdbd7750000 0x0003befdbd775000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1222 : W := mkw 0xf03f044203ff9113 0x3f03f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1223 : W := mkw 0x050012b438006ee0 0x0050012b438006ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1224 : W := mkw 0x100004e05695d090 0x2100004e05695d09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1225 : W := mkw 0x5ac8ade176ddf0b3 0x25ac8ade176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1226 : W := mkw 0xd410400eedbbb777 0x6d410400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1227 : W := mkw 0x02c00b39a0006ca0 0x002c00b39a0006ca 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1228 : W := mkw 0x003bef5fcf730000 0x0003bef5fcf73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1229 : W := mkw 0xced8e909e4792427 0x0ced8e909e479242 0x09144001e0780004 0x809144001e078000

def z1230 : W := mkw 0x0137da1e89220240 0xc0137da1e8922024 0x1020801e00000008 0x01020801e0000000

def z1231 : W := mkw 0x003afb9fdd730000 0x0003afb9fdd73000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1232 : W := mkw 0xf0c30f7ba3686d00 0x1f0c30f7ba3686d0 0x39b7c3ffe0780f0c 0x939b7c3ffe0780f0

def z1233 : W := mkw 0x8410400ea9aab754 0x48410400ea9aab75 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1234 : W := mkw 0xf003044203e89113 0x3f003044203e8911 0x0304100003f80001 0x80304100003f8000

def z1235 : W := mkw 0x70c10f7ba3c87d00 0x070c10f7ba3c87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1236 : W := mkw 0x0ffefbbdfc776ee0 0x00ffefbbdfc776ee 0xfdffeffffc7ffffe 0xffdffeffffc7ffff

def z1237 : W := mkw 0x504825e176ddf031 0x0504825e176ddf03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1238 : W := mkw 0x003f37d75f770000 0x0003f37d75f77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1239 : W := mkw 0x003ff5c75f770000 0x0003ff5c75f77000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1240 : W := mkw 0x003df7d75f570000 0x0003df7d75f57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1241 : W := mkw 0x06c06bbdfc006ee0 0x006c06bbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1242 : W := mkw 0xa0c30f7ba3606d00 0x1a0c30f7ba3606d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1243 : W := mkw 0x351556f61b86dbd4 0xe351556f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1244 : W := mkw 0x0fc061adfc006ee0 0x00fc061adfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1245 : W := mkw 0x0fc000202088fef1 0x00fc000202088fef 0x8082000000007ff0 0x38082000000007ff

def z1246 : W := mkw 0x0437da1e89220640 0x00437da1e8922064 0x10a2801e00000f08 0x110a2801e00000f0

def z1247 : W := mkw 0x0100f2b45c004ac0 0x00100f2b45c004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1248 : W := mkw 0x710716f61bc6dbd0 0xf710716f61bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1249 : W := mkw 0x30050442039f9111 0xe30050442039f911 0x0304180003ff8001 0xc0304180003ff800

def z1250 : W := mkw 0x033cf0845c1782f3 0xe033cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1251 : W := mkw 0x013fffdfdf770240 0xc013fffdfdf77024 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1252 : W := mkw 0x843afb9dfc792665 0x0843afb9dfc79266 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1253 : W := mkw 0x000825c75f570000 0x0000825c75f57000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1254 : W := mkw 0x024021a57c0062e0 0x0024021a57c0062e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1255 : W := mkw 0x000825cbd7750000 0x0000825cbd775000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1256 : W := mkw 0x013cf0845c170240 0xc013cf0845c17024 0x040828001c078002 0x4040828001c07800

def z1257 : W := mkw 0x84c000202088ff75 0x484c000202088ff7 0x8082000000007ff0 0x38082000000007ff

def z1258 : W := mkw 0x0fc0eb39e4006ee0 0x00fc0eb39e4006ee 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1259 : W := mkw 0x302f044203c69110 0xe302f044203c6911 0x0200180003878001 0x4020018000387800

def z1260 : W := mkw 0x010012b41802cad0 0x4010012b41802cad 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z1261 : W := mkw 0xf0ebaf7ba3e87d00 0x1f0ebaf7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1262 : W := mkw 0x024021a1741160a0 0x0024021a1741160a 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1263 : W := mkw 0x5040056122c8f010 0x05040056122c8f01 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1264 : W := mkw 0x023fffdfdf770082 0x2023fffdfdf77008 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1265 : W := mkw 0xc4d24b3dec796e65 0x1c4d24b3dec796e6 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1266 : W := mkw 0x043fffdfdf770244 0x4043fffdfdf77024 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1267 : W := mkw 0x7befbff112444880 0x17befbff11244488 0x200103e000000000 0x0200103e00000000

def z1268 : W := mkw 0x071c70845c1782f7 0xe071c70845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1269 : W := mkw 0xf0c00f79a2c87d00 0x1f0c00f79a2c87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1270 : W := mkw 0x002fffddde550000 0x0002fffddde55000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1271 : W := mkw 0x003fbfd357770000 0x0003fbfd35777000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1272 : W := mkw 0x0ec0eb3dec006e60 0x00ec0eb3dec006e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1273 : W := mkw 0x0fc8fbbdfc046ee2 0x20fc8fbbdfc046ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1274 : W := mkw 0x0000054166d9b031 0x00000054166d9b03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1275 : W := mkw 0x0007ffdfdf660000 0x00007ffdfdf66000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1276 : W := mkw 0xfbc30f7ba3e87d80 0x1fbc30f7ba3e87d8 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1277 : W := mkw 0x71c516f61b86dbd0 0xf71c516f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1278 : W := mkw 0x8fc2fbbdfc206ee0 0x18fc2fbbdfc206ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1279 : W := mkw 0x734825e176ddf8b3 0xa734825e176ddf8b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1280 : W := mkw 0x003df6dedf370000 0x0003df6dedf37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1281 : W := mkw 0x524820a0308cf0b3 0x2524820a0308cf0b 0x80000000000070f0 0x280000000000070f

def z1282 : W := mkw 0xd24825e176ddf5b3 0x2d24825e176ddf5b 0xefdf7fe1fffffff7 0xfefdf7fe1fffffff

def z1283 : W := mkw 0xb11516f61ba6dbd4 0xeb11516f61ba6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1284 : W := mkw 0x0fc0fbbdfc196ee1 0x00fc0fbbdfc196ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1285 : W := mkw 0x3015044203979115 0xe301504420397911 0x0200180003878001 0x4020018000387800

def z1286 : W := mkw 0x003fdf5f8b770000 0x0003fdf5f8b77000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z1287 : W := mkw 0x0fd0fbbdfc136ee0 0x00fd0fbbdfc136ee 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z1288 : W := mkw 0x120824e0769df0b3 0x2120824e0769df0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1289 : W := mkw 0x04004b1dec002660 0x004004b1dec00266 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1290 : W := mkw 0x310516f41a06cad0 0xe310516f41a06cad 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z1291 : W := mkw 0xf01d044203ff9117 0xef01d044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1292 : W := mkw 0xa537da1e89220f44 0xca537da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1293 : W := mkw 0x0ef8e909e4112420 0x00ef8e909e411242 0x08104001e0000004 0x008104001e000000

def z1294 : W := mkw 0x100004660b82d350 0x4100004660b82d35 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1295 : W := mkw 0x0fc0bbb9b0006ee0 0x00fc0bbb9b0006ee 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1296 : W := mkw 0x120825e156d5d0b3 0x2120825e156d5d0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1297 : W := mkw 0x0ec8e909e4112423 0x00ec8e909e411242 0x08104001e0000004 0x008104001e000000

def z1298 : W := mkw 0xc4d0400eedbbb775 0x5c4d0400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1299 : W := mkw 0x0ff4fbbdfc026ee0 0x00ff4fbbdfc026ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1300 : W := mkw 0x71efbff112444880 0xb71efbff11244488 0x200103e000000000 0x0200103e00000000

def z1301 : W := mkw 0x0fc2fbbdfc606ee0 0x00fc2fbbdfc606ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1302 : W := mkw 0x5278e5e176ddf0b3 0x25278e5e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1303 : W := mkw 0xf10516f61b8edbd0 0xff10516f61b8edbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1304 : W := mkw 0x8400000ea9aab775 0x48400000ea9aab77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1305 : W := mkw 0x0010400ecd330240 0x00010400ecd33024 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1306 : W := mkw 0x013fffdfdf770080 0xa013fffdfdf77008 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1307 : W := mkw 0x5ec000202088f4b3 0x25ec000202088f4b 0x80000000000070f0 0x280000000000070f

def z1308 : W := mkw 0x312f16f61bc6dbd0 0xe312f16f61bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1309 : W := mkw 0x100516f61b86d3d0 0x6100516f61b86d3d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1310 : W := mkw 0xdfc000202088fff7 0x6dfc000202088fff 0x8082000000007ff0 0x38082000000007ff

def z1311 : W := mkw 0x000004c0769db031 0x0000004c0769db03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1312 : W := mkw 0x0f3cf0845c1782f0 0xe0f3cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1313 : W := mkw 0x0d80dabcfc006ee0 0x00d80dabcfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1314 : W := mkw 0x9000046aa3a87500 0x09000046aa3a8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1315 : W := mkw 0x0f0cf0845c1782f3 0xe0f0cf0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1316 : W := mkw 0x42c82909e4592423 0x042c82909e459242 0x09144001e0780004 0x809144001e078000

def z1317 : W := mkw 0xb410400eedbbb775 0xeb410400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1318 : W := mkw 0x70430f7ba3e87900 0x070430f7ba3e8790 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1319 : W := mkw 0x0f40f3b57c006ae0 0x00f40f3b57c006ae 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1320 : W := mkw 0xf0c000202088ff50 0x5f0c000202088ff5 0x8082000000007ff0 0x38082000000007ff

def z1321 : W := mkw 0x0fd0fbbdfc026ee4 0x40fd0fbbdfc026ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1322 : W := mkw 0x524005e132ccf0b3 0x2524005e132ccf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1323 : W := mkw 0x210d37d75f570b40 0xc210d37d75f570b4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1324 : W := mkw 0x3135d6f61b86dbd0 0xe3135d6f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1325 : W := mkw 0x300506760b86db50 0xe300506760b86db5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1326 : W := mkw 0xd008044203fd9113 0x2d008044203fd911 0x0304180003ff8001 0xc0304180003ff800

def z1327 : W := mkw 0x21071a1e89220b40 0xc21071a1e89220b4 0x10a2801e00000f08 0x110a2801e00000f0

def z1328 : W := mkw 0xf0050442038e9110 0xff0050442038e911 0x0200180003878001 0x4020018000387800

def z1329 : W := mkw 0x000865cdde550000 0x0000865cdde55000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1330 : W := mkw 0x001825c357770000 0x0001825c35777000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1331 : W := mkw 0x003f044203f79110 0x4003f044203f7911 0x0304180003ff8001 0xc0304180003ff800

def z1332 : W := mkw 0xad95da1e89220f44 0xcad95da1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1333 : W := mkw 0x00c00b3da8006e40 0x000c00b3da8006e4 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1334 : W := mkw 0x002fbfdf9b660000 0x0002fbfdf9b66000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1335 : W := mkw 0x210516f61b064bc0 0xc210516f61b064bc 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1336 : W := mkw 0x524004e0769df0b3 0x2524004e0769df0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1337 : W := mkw 0xa08b2fdbd7750d00 0x1a08b2fdbd7750d0 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1338 : W := mkw 0x710d16f61bc6dbd2 0xe710d16f61bc6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1339 : W := mkw 0x8000000aa1a8b510 0x08000000aa1a8b51 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1340 : W := mkw 0x0410400eedbbb671 0x00410400eedbbb67 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1341 : W := mkw 0x0015ffdfdf370000 0x00015ffdfdf37000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1342 : W := mkw 0x0fc0fbbdb8006ee0 0x00fc0fbbdb8006ee 0xb0a383fe00007ff8 0x3b0a383fe00007ff

def z1343 : W := mkw 0x5248046022ccf0b3 0x25248046022ccf0b 0x80000000000070f0 0x280000000000070f

def z1344 : W := mkw 0x0f08f5c55e5502e0 0x00f08f5c55e5502e 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z1345 : W := mkw 0x0400423cec006e60 0x00400423cec006e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1346 : W := mkw 0xf0e79f7ba3e87d00 0x1f0e79f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1347 : W := mkw 0x0bc012b418004ac0 0x00bc012b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1348 : W := mkw 0x124025e1769df0b1 0x2124025e1769df0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1349 : W := mkw 0xd0c00f7ba3e87d00 0x0d0c00f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1350 : W := mkw 0x524820206499f0b3 0x2524820206499f0b 0x80000000000070f0 0x280000000000070f

def z1351 : W := mkw 0x0b3fffdfdf770080 0x00b3fffdfdf77008 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1352 : W := mkw 0x0b00b2b418004ac0 0x00b00b2b418004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1353 : W := mkw 0x500825c176ddb033 0x2500825c176ddb03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1354 : W := mkw 0x01001bbd98004ac0 0x001001bbd98004ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1355 : W := mkw 0x003fffd55e570000 0x0003fffd55e57000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1356 : W := mkw 0x00bfffdfdf770c00 0x000bfffdfdf770c0 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1357 : W := mkw 0x00030f5ba3602400 0x000030f5ba360240 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1358 : W := mkw 0xe0c30b3ba1686d00 0x1e0c30b3ba1686d0 0x79f7c7ffe0787f0c 0xb79f7c7ffe0787f0

def z1359 : W := mkw 0x714000202088fbd0 0xe714000202088fbd 0x8082000000007ff0 0x38082000000007ff

def z1360 : W := mkw 0x0fc4fbbdfc066ee0 0x00fc4fbbdfc066ee 0xfcfbeffffc07fffe 0x7fcfbeffffc07fff

def z1361 : W := mkw 0xa4934f5fcf730f44 0x5a4934f5fcf730f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1362 : W := mkw 0x0dc0db3dec006e60 0x00dc0db3dec006e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1363 : W := mkw 0xd0c20f79a2e87c00 0x1d0c20f79a2e87c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1364 : W := mkw 0xc65861adfc7966e7 0x0c65861adfc7966e 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1365 : W := mkw 0x300516d61b869350 0xe300516d61b86935 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1366 : W := mkw 0xf0c1077323c87d00 0x1f0c1077323c87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1367 : W := mkw 0x5f4000202088f2f3 0x25f4000202088f2f 0x80000000000070f0 0x280000000000070f

def z1368 : W := mkw 0x000a2dc9d6750000 0x0000a2dc9d675000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1369 : W := mkw 0x013cf0845c1702c0 0x0013cf0845c1702c 0x840828001c0780f2 0x4840828001c0780f

def z1370 : W := mkw 0x5e48e5e176ddf0b3 0x25e48e5e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1371 : W := mkw 0x3007044203e69110 0xe3007044203e6911 0x0304180003ff8001 0xc0304180003ff800

def z1372 : W := mkw 0x2115521e89220b40 0xc2115521e89220b4 0x10a2801e00000f08 0x110a2801e00000f0

def z1373 : W := mkw 0x003cf0845c178250 0x4003cf0845c17825 0x840828001c0780f2 0x4840828001c0780f

def z1374 : W := mkw 0x5248256166d9f033 0x05248256166d9f03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1375 : W := mkw 0x526cb5e176ddf0b3 0x2526cb5e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1376 : W := mkw 0x010412b418044ac0 0xa010412b418044ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1377 : W := mkw 0xf0030f7b83e85900 0x1f0030f7b83e8590 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1378 : W := mkw 0x0f80fabcdc004ee0 0x00f80fabcdc004ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1379 : W := mkw 0x310514460b869350 0xe310514460b86935 0x0200180003878001 0x4020018000387800

def z1380 : W := mkw 0x100004e21384d190 0x2100004e21384d19 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1381 : W := mkw 0x024000202088f0b1 0x0024000202088f0b 0x80000000000070f0 0x280000000000070f

def z1382 : W := mkw 0x014013b538006ac0 0x0014013b538006ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1383 : W := mkw 0x526f25e176ddf0b3 0x2526f25e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1384 : W := mkw 0x043fffdfdf770640 0x0043fffdfdf77064 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1385 : W := mkw 0xc4fae909e4792425 0x1c4fae909e479242 0x09144001e0780004 0x809144001e078000

def z1386 : W := mkw 0xf9c39f7ba3e87d00 0x1f9c39f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1387 : W := mkw 0x31279ef61b86dbd0 0xe31279ef61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1388 : W := mkw 0x80bfffdfdf770400 0x180bfffdfdf77040 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1389 : W := mkw 0x524020a07488f0b3 0x2524020a07488f0b 0x840820001c0070f2 0x2840820001c0070f

def z1390 : W := mkw 0x840000066d9bb775 0x4840000066d9bb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1391 : W := mkw 0x00030f5b83e01100 0x000030f5b83e0110 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1392 : W := mkw 0xd64825e176ddf4b7 0x2d64825e176ddf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1393 : W := mkw 0x427fffdfdf770002 0x0427fffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1394 : W := mkw 0x0000fb9ddc000240 0x00000fb9ddc00024 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1395 : W := mkw 0xd650402ea9aaf7f7 0x6d650402ea9aaf7f 0x90a2801e00007ff8 0x390a2801e00007ff

def z1396 : W := mkw 0xf0c70f7ba3ec7d00 0xbf0c70f7ba3ec7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1397 : W := mkw 0x000825c156558031 0x0000825c15655803 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z1398 : W := mkw 0x524000202088f3f3 0x6524000202088f3f 0x8082000000007ff0 0x38082000000007ff

def z1399 : W := mkw 0x000021817499b031 0x0000021817499b03 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1400 : W := mkw 0x024825e176ddf0b1 0x0024825e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1401 : W := mkw 0x504805e132ddf093 0x2504805e132ddf09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1402 : W := mkw 0x003fbfdb93770000 0x0003fbfdb9377000 0x7b75dfffe3ff800d 0xc7b75dfffe3ff800

def z1403 : W := mkw 0xc0c20909e4792421 0x1c0c20909e479242 0x09144001e0780004 0x809144001e078000

def z1404 : W := mkw 0x526aade176ddf0b3 0x2526aade176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1405 : W := mkw 0x0ed0e909e4312420 0x00ed0e909e431242 0x09144001e0780004 0x809144001e078000

def z1406 : W := mkw 0x0d90da1e89220e40 0x00d90da1e89220e4 0x10a2801e00000f08 0x110a2801e00000f0

def z1407 : W := mkw 0xf4d34f7ba3e87d04 0x1f4d34f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1408 : W := mkw 0x424825c156550002 0x0424825c15655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1409 : W := mkw 0x524825e1765560a2 0x2524825e1765560a 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1410 : W := mkw 0x023fffdfdf7700a0 0x0023fffdfdf7700a 0xff7dffffffff80ff 0xcff7dffffffff80f

def z1411 : W := mkw 0x001865c55e570000 0x0001865c55e57000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1412 : W := mkw 0x00030f5bc7710000 0x000030f5bc771000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1413 : W := mkw 0x46486109e4592423 0x046486109e459242 0x09144001e0780004 0x809144001e078000

def z1414 : W := mkw 0x710516f61bcedbd0 0xe710516f61bcedbd 0xf7efbffe1ffffffb 0xff7efbffe1ffffff

def z1415 : W := mkw 0xd24000202088f5b3 0x2d24000202088f5b 0x8082000000007ff0 0x38082000000007ff

def z1416 : W := mkw 0x0410400eed33a675 0x40410400eed33a67 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1417 : W := mkw 0x01c00b39a0006ec0 0x001c00b39a0006ec 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1418 : W := mkw 0x39859ef61b86dbd0 0xe39859ef61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1419 : W := mkw 0x05c05bbdfc006ee0 0x005c05bbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1420 : W := mkw 0x8010400eedbbb750 0x48010400eedbbb75 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1421 : W := mkw 0x00000008e499b431 0x000000008e499b43 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1422 : W := mkw 0x8400000ae5b9b775 0x48400000ae5b9b77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1423 : W := mkw 0xa0c30b3ba1a87d00 0x1a0c30b3ba1a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1424 : W := mkw 0x000000a4180042c0 0x0000000a4180042c 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1425 : W := mkw 0x310516760b82db50 0xc310516760b82db5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1426 : W := mkw 0x003f56dedf770000 0x0003f56dedf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1427 : W := mkw 0x010410845c1782f1 0xe010410845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1428 : W := mkw 0x0bc0bbb9f4006ca0 0x00bc0bbb9f4006ca 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1429 : W := mkw 0x424825e1765d60a3 0x0424825e1765d60a 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1430 : W := mkw 0x8dbfffdfdf770f44 0x48dbfffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1431 : W := mkw 0x8492480eedbbb775 0x58492480eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1432 : W := mkw 0xf0f70f7ba3ea7d00 0x1f0f70f7ba3ea7d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1433 : W := mkw 0x70c30ff112444880 0x370c30ff11244488 0x200103e000000000 0x0200103e00000000

def z1434 : W := mkw 0xf0c0056ba3e87d00 0x1f0c0056ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1435 : W := mkw 0xf2cb2d4be7fdb533 0x3f2cb2d4be7fdb53 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1436 : W := mkw 0x01801abc98004ec0 0x001801abc98004ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1437 : W := mkw 0x3befbff112444880 0xa3befbff11244488 0x200103e000000000 0x0200103e00000000

def z1438 : W := mkw 0x310516f61b064ac0 0xa310516f61b064ac 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1439 : W := mkw 0x70c30f7ba3606c00 0x170c30f7ba3606c0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1440 : W := mkw 0x5ec825e176ddf4b3 0x25ec825e176ddf4b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1441 : W := mkw 0x0137da1e89220a40 0x00137da1e89220a4 0x10a2801e00000f08 0x110a2801e00000f0

def z1442 : W := mkw 0xf0c30f7ba3eafd10 0x5f0c30f7ba3eafd1 0x7bf7dfffe3ffff0d 0xf7bf7dfffe3ffff0

def z1443 : W := mkw 0xb0050442038e9115 0xeb0050442038e911 0x0200180003878001 0x4020018000387800

def z1444 : W := mkw 0x724d25e176ddf0b3 0xa724d25e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1445 : W := mkw 0x0640fbbdfc0066e0 0x00640fbbdfc0066e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1446 : W := mkw 0x4fc8fbbdfc406ee2 0x04fc8fbbdfc406ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1447 : W := mkw 0x0f40f1adfc0066e0 0x00f40f1adfc0066e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1448 : W := mkw 0xa413400eedbbb775 0x5a413400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1449 : W := mkw 0x003fffd9d6750000 0x0003fffd9d675000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1450 : W := mkw 0x303df4c65f979110 0xe303df4c65f97911 0x060838001f878003 0x4060838001f87800

def z1451 : W := mkw 0x010012b41804cad0 0x2010012b41804cad 0xf4ebaffe1c07fffa 0x7f4ebaffe1c07fff

def z1452 : W := mkw 0x210516d61b869b50 0xc210516d61b869b5 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1453 : W := mkw 0x73451236298afbf3 0xe73451236298afbf 0x90a2801e00007ff8 0x390a2801e00007ff

def z1454 : W := mkw 0x000516d65f170000 0x0000516d65f17000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1455 : W := mkw 0x313716f61ba6dbd0 0xe313716f61ba6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1456 : W := mkw 0x310012b61982dbd0 0xe310012b61982dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1457 : W := mkw 0xadbfffdfdf770f40 0x1adbfffdfdf770f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1458 : W := mkw 0x0008edc9d6550000 0x00008edc9d655000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1459 : W := mkw 0x00082fd9d6550000 0x000082fd9d655000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1460 : W := mkw 0x300106f61b86dbd0 0x6300106f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1461 : W := mkw 0x020825c156550082 0x2020825c15655008 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1462 : W := mkw 0x300504e61b86d3d0 0xe300504e61b86d3d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1463 : W := mkw 0x8438e00eedbbb775 0x48438e00eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1464 : W := mkw 0x8010400ecdbb9355 0x48010400ecdbb935 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1465 : W := mkw 0x00175fdfdf770000 0x000175fdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1466 : W := mkw 0x86506109e4392425 0x086506109e439242 0x09144001e0780004 0x809144001e078000

def z1467 : W := mkw 0x100006f01284d890 0x2100006f01284d89 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1468 : W := mkw 0x000c35c55e570000 0x0000c35c55e57000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1469 : W := mkw 0x8d90fb9fdd330f44 0x48d90fb9fdd330f4 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1470 : W := mkw 0x041040845c1782f5 0x6041040845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1471 : W := mkw 0x703f044203ff9113 0xe703f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1472 : W := mkw 0x0000fb9ddc110000 0x00000fb9ddc11000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1473 : W := mkw 0xc1c21bbdb8686ec0 0x1c1c21bbdb8686ec 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1474 : W := mkw 0x210512b61982dbd0 0xc210512b61982dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1475 : W := mkw 0x520825c156dd90b3 0x2520825c156dd90b 0xef5d7fe1ffff80f7 0xcef5d7fe1ffff80f

def z1476 : W := mkw 0xc2fae909e4792423 0x1c2fae909e479242 0x09144001e0780004 0x809144001e078000

def z1477 : W := mkw 0x8000000eedbbb771 0x48000000eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1478 : W := mkw 0x04c00b39a0006e60 0x004c00b39a0006e6 0xf8f3c7ffe0007ffc 0x3f8f3c7ffe0007ff

def z1479 : W := mkw 0x0500fbbdfc006ee0 0x00500fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1480 : W := mkw 0x0008054102550000 0x0000805410255000 0x6b555fe1e3ff8005 0xc6b555fe1e3ff800

def z1481 : W := mkw 0x0018ffdfdf770000 0x00018ffdfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1482 : W := mkw 0xf1c71f7ba3e87d00 0x9f1c71f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1483 : W := mkw 0xf2cb2f7ba3e87d02 0x1f2cb2f7ba3e87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1484 : W := mkw 0xcecae909e4792423 0x1cecae909e479242 0x09144001e0780004 0x809144001e078000

def z1485 : W := mkw 0x020820845c1782f3 0x6020820845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1486 : W := mkw 0xb011044203bb9115 0x4b011044203bb911 0x0304180003ff8001 0xc0304180003ff800

def z1487 : W := mkw 0xd44000202088f775 0x4d44000202088f77 0x8082000000007ff0 0x38082000000007ff

def z1488 : W := mkw 0x003aedcfdf770000 0x0003aedcfdf77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1489 : W := mkw 0x310516f21384d990 0xa310516f21384d99 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1490 : W := mkw 0x0fc01bbdb8006ee0 0x00fc01bbdb8006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1491 : W := mkw 0x20bfffdfdf770800 0x120bfffdfdf77080 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1492 : W := mkw 0x0fc0f2b47c006ee0 0x00fc0f2b47c006ee 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1493 : W := mkw 0x0ec0fb9dfc002660 0x00ec0fb9dfc00266 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1494 : W := mkw 0x0d3fffdfdf770240 0x00d3fffdfdf77024 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1495 : W := mkw 0xb0830e7aa3a87d00 0x1b0830e7aa3a87d0 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1496 : W := mkw 0x001865c9d6750000 0x0001865c9d675000 0x6f5d7fe1ffff8007 0xc6f5d7fe1ffff800

def z1497 : W := mkw 0x3d05d6f61b86dbd0 0xe3d05d6f61b86dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1498 : W := mkw 0x8fc0fbbdfc286ee0 0x08fc0fbbdfc286ee 0xfdffe7fffc787ffe 0xbfdffe7fffc787ff

def z1499 : W := mkw 0xb015044203a69114 0xeb015044203a6911 0x0200180003878001 0x4020018000387800

def z1500 : W := mkw 0xf03f044203ff9115 0x5f03f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1501 : W := mkw 0xa0830a1e89220f40 0x5a0830a1e89220f4 0x10a2801e00000f08 0x110a2801e00000f0

def z1502 : W := mkw 0xf003044203ec9110 0x3f003044203ec911 0x0304180003ff8001 0xc0304180003ff800

def z1503 : W := mkw 0x534c35e176ddf0b3 0xa534c35e176ddf0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1504 : W := mkw 0x940000202088f7f5 0x6940000202088f7f 0x8082000000007ff0 0x38082000000007ff

def z1505 : W := mkw 0x73cf3ff112444882 0xb73cf3ff11244488 0x200103e000000000 0x0200103e00000000

def z1506 : W := mkw 0xcefae909e4792420 0x1cefae909e479242 0x09144001e0780004 0x809144001e078000

def z1507 : W := mkw 0x8410400eed3b2665 0x08410400eed3b266 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1508 : W := mkw 0xf003044203e89115 0x5f003044203e8911 0x0304100003f80001 0x80304100003f8000

def z1509 : W := mkw 0x8437400eedbbb775 0x48437400eedbbb77 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1510 : W := mkw 0x0cbfffdfdf770400 0x00cbfffdfdf77040 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1511 : W := mkw 0xd64000202088f4b7 0x2d64000202088f4b 0x80000000000070f0 0x280000000000070f

def z1512 : W := mkw 0x524021a17499f0b3 0x2524021a17499f0b 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1513 : W := mkw 0x0bc0fbbddc004ac0 0x00bc0fbbddc004ac 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1514 : W := mkw 0x000000026599b131 0x0000000026599b13 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1515 : W := mkw 0x500825e156ddd093 0x2500825e156ddd09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1516 : W := mkw 0x003f1fdf9b770000 0x0003f1fdf9b77000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1517 : W := mkw 0xf74000202088fff7 0xef74000202088fff 0x8082000000007ff0 0x38082000000007ff

def z1518 : W := mkw 0x0ec0e9adfc0066e0 0x00ec0e9adfc0066e 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1519 : W := mkw 0x041450845c178275 0x4041450845c17827 0x840828001c0780f2 0x4840828001c0780f

def z1520 : W := mkw 0x00030fdb93640000 0x000030fdb9364000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1521 : W := mkw 0x0ed0e909e4112425 0x00ed0e909e411242 0x08104001e0000004 0x008104001e000000

def z1522 : W := mkw 0x034033b518004ac0 0x0034033b518004ac 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1523 : W := mkw 0x524825e132ccf092 0x2524825e132ccf09 0xef5d7fe1fffff0f7 0xeef5d7fe1fffff0f

def z1524 : W := mkw 0x010516f61b06cad0 0xe010516f61b06cad 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1525 : W := mkw 0x00030f5f8b620000 0x000030f5f8b62000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1526 : W := mkw 0x0410400cec9bb675 0x40410400cec9bb67 0xdffefc1fffffffff 0xfdffefc1ffffffff

def z1527 : W := mkw 0x000517d71b460000 0x0000517d71b46000 0x7f7dffffffff800f 0xc7f7dffffffff800

def z1528 : W := mkw 0xd0430f7ba3e87500 0x0d0430f7ba3e8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1529 : W := mkw 0x0d80fb9dfc002e60 0x00d80fb9dfc002e6 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1530 : W := mkw 0xb10716f61ba6dbd0 0xfb10716f61ba6dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1531 : W := mkw 0x2fc5fbbdfc006ee0 0x82fc5fbbdfc006ee 0xfcfbe7fffc007ffe 0x3fcfbe7fffc007ff

def z1532 : W := mkw 0xf4d34a3ea9aaff75 0x5f4d34a3ea9aaff7 0x90a2801e00007ff8 0x390a2801e00007ff

def z1533 : W := mkw 0x8040012ba1a87500 0x08040012ba1a8750 0x7bf7d7ffe3f87f0d 0xb7bf7d7ffe3f87f0

def z1534 : W := mkw 0x803fffdfdf770500 0x0803fffdfdf77050 0x7fffffffffff8f0f 0xd7fffffffffff8f0

def z1535 : W := mkw 0x724d254367dfb133 0xe724d254367dfb13 0x0b145801e3ff8005 0xc0b145801e3ff800

def z1536 : W := mkw 0x0f14f0845c1782f5 0xe0f14f0845c1782f 0x840828001c0780f2 0x4840828001c0780f

def z1537 : W := mkw 0x000000a61982d3d0 0x4000000a61982d3d 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1538 : W := mkw 0x310116f61b82dbd0 0x4310116f61b82dbd 0xf6ebbffe1f87fffb 0x7f6ebbffe1f87fff

def z1539 : W := mkw 0xf00f044203ff9113 0xff00f044203ff911 0x0304180003ff8001 0xc0304180003ff800

def z1540 : W := mkw 0xc2482109e4792423 0x0c2482109e479242 0x09144001e0780004 0x809144001e078000

def z1541 : W := mkw 0x01c012b438006ec0 0x001c012b438006ec 0xf4eba7fe1c007ffa 0x3f4eba7fe1c007ff

def z1542 : W := mkw 0x534000202088f2f3 0xe534000202088f2f 0x80000000000070f0 0x280000000000070f

def z1543 : W := mkw 0xffc000202088fff3 0x3ffc000202088fff 0x8082000000007ff0 0x38082000000007ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z8,z6]),(0,[z1,z2,z9,z4,z5,z10,z6]),(0,[z1,z11,z3,z4,z5,z6,z12])],[(0,[z1,z2,z3,z13,z4,z5,z6]),(0,[z2,z3,z14,z4,z15,z5,z6]),(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z17,z5,z18,z6]),(0,[z1,z2,z3,z4,z19,z5,z6])],[(1,[z1,z2,z20,z4,z5,z6])],[(0,[z2,z3,z21,z14,z4,z5,z6])],[(0,[z1,z2,z3,z22,z4,z5,z6]),(0,[z2,z3,z14,z4,z4,z5,z6]),(0,[z1,z2,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z24])],[(0,[z1,z2,z3,z4,z5,z6,z25]),(0,[z1,z2,z26,z4,z27,z5,z6]),(0,[z1,z28,z2,z3,z4,z5,z6])],[(0,[z1,z29,z3,z4,z5,z6,z12]),(0,[z1,z29,z3,z21,z4,z5,z6]),(0,[z1,z30,z3,z21,z4,z5,z6])],[(0,[z1,z2,z31,z3,z4,z5,z6])],[(0,[z32,z1,z29,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z34,z5,z6])],[(0,[z2,z3,z14,z4,z5,z35,z6]),(0,[z2,z3,z14,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z5,z36,z6])],[(0,[z1,z37,z38,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z39,z5,z6]),(0,[z1,z29,z3,z4,z40,z5,z6]),(0,[z1,z29,z26,z3,z4,z5,z6])],[(0,[z41,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z31,z3,z42,z4,z6]),(0,[z1,z43,z2,z44,z4,z5,z6])],[(0,[z45,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z4,z5,z6]),(0,[z47,z48,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z50,z4,z5,z6]),(0,[z1,z26,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z51,z5,z6]),(0,[z1,z2,z26,z4,z5,z10,z6])],[(0,[z52,z1,z2,z3,z5,z6,z53]),(0,[z1,z2,z3,z4,z5,z54,z6]),(0,[z1,z2,z3,z4,z55,z5,z6]),(1,[z1,z56,z3,z4,z5,z18])],[(0,[z1,z2,z3,z4,z5,z57,z6]),(0,[z1,z29,z30,z3,z4,z5,z6]),(0,[z1,z37,z58,z3,z4,z5,z6]),(0,[z1,z59,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z60,z3,z4,z5,z6]),(0,[z61,z1,z2,z3,z5,z6,z53]),(0,[z48,z2,z3,z4,z5,z62,z6]),(0,[z1,z63,z2,z3,z4,z5,z6])],[(0,[z52,z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z6]),(0,[z1,z2,z3,z4,z5,z66,z6]),(0,[z67,z1,z68,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z70,z2,z3,z4,z71,z5])],[(0,[z1,z2,z3,z4,z5,z6,z72]),(0,[z1,z2,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z73,z74,z6]),(0,[z1,z3,z21,z4,z17,z5,z6]),(0,[z1,z56,z3,z4,z5,z18,z6]),(0,[z1,z2,z75,z9,z4,z5,z6]),(0,[z1,z2,z76,z3,z4,z5,z6])],[(0,[z1,z77,z2,z3,z4,z5,z6]),(1,[z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z78,z5,z6]),(0,[z79,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z80,z6]),(0,[z1,z49,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z81,z4,z5,z6])],[(0,[z82,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z83,z4,z5,z6]),(0,[z1,z2,z84,z4,z5,z6,z85])],[(0,[z1,z2,z76,z3,z5,z35,z6])],[(0,[z86,z1,z49,z3,z4,z5,z6]),(0,[z1,z87,z2,z38,z4,z5,z6]),(0,[z1,z49,z3,z4,z88,z5,z6]),(0,[z61,z1,z2,z75,z3,z5,z6]),(0,[z2,z3,z14,z4,z5,z62,z6]),(0,[z1,z89,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z90,z4,z5,z6])],[(0,[z67,z1,z56,z2,z3,z4,z5]),(0,[z1,z29,z91,z3,z4,z5,z6]),(0,[z1,z2,z75,z3,z15,z5,z6]),(0,[z1,z64,z2,z3,z92,z5,z6])],[(1,[z1,z77,z3,z4,z5,z6]),(0,[z1,z58,z3,z4,z17,z5,z6]),(0,[z1,z2,z3,z4,z5,z93,z6])],[(0,[z1,z2,z3,z4,z5,z94,z6]),(1,[z95,z2,z3,z4,z5,z6]),(0,[z56,z96,z2,z3,z4,z5,z6]),(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z1,z98,z2,z3,z4,z5,z6])],[(1,[z99,z2,z100,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z101]),(0,[z1,z2,z3,z102,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z103,z5]),(0,[z1,z2,z75,z3,z4,z5,z6])],[(0,[z52,z2,z3,z4,z5,z104,z6]),(0,[z1,z2,z3,z4,z5,z6,z105]),(0,[z1,z2,z3,z106,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z107,z5,z6]),(0,[z108,z1,z2,z3,z5,z62,z6])]],
   [[(0,[z99,z2,z100,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z2,z3,z4,z110,z5,z6]),(0,[z67,z1,z2,z3,z4,z103,z5]),(0,[z111,z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z112,z4,z5,z6])],[(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z67,z1,z70,z2,z3,z4,z5]),(0,[z1,z56,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z115,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z116,z6])],[(0,[z67,z1,z2,z3,z4,z5,z117]),(0,[z1,z29,z3,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z118,z6])],[(0,[z2,z3,z14,z4,z119,z5,z6]),(0,[z120,z1,z2,z4,z5,z62,z6])],[(0,[z1,z2,z121,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z122,z6])],[(0,[z52,z37,z2,z3,z4,z5,z6])],[(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z124,z4,z5,z6]),(0,[z2,z3,z14,z4,z125,z5,z6]),(0,[z1,z2,z3,z4,z5,z126,z6])],[(0,[z2,z3,z14,z4,z5,z6,z85])],[(1,[z1,z127,z2,z3,z4,z6]),(0,[z1,z128,z2,z3,z4,z5,z6]),(0,[z1,z129,z2,z3,z4,z5,z6])],[(0,[z1,z2,z130,z3,z4,z5,z6]),(0,[z52,z58,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z5,z65,z62,z6]),(0,[z1,z2,z131,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z132,z5,z6]),(1,[z1,z2,z84,z4,z5,z6])],[(0,[z58,z2,z3,z14,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z35,z6]),(0,[z1,z2,z3,z4,z5,z133,z6])],[],[(0,[z1,z2,z3,z4,z134,z5,z6]),(1,[z52,z135,z2,z3,z5,z6]),(1,[z52,z2,z3,z34,z5,z6]),(1,[z1,z3,z4,z5,z136,z6]),(0,[z1,z137,z2,z3,z4,z5,z104])],[(0,[z1,z2,z3,z4,z138,z5,z6]),(0,[z1,z139,z2,z3,z4,z5,z6]),(1,[z1,z3,z140,z4,z5,z6])],[(0,[z32,z2,z3,z4,z5,z54,z6])],[(0,[z1,z141,z2,z3,z4,z5,z6]),(0,[z48,z2,z100,z3,z4,z5,z6]),(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z143,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z144]),(0,[z1,z70,z2,z3,z4,z103,z6])]],
   [[(0,[z99,z1,z145,z2,z4,z5,z6]),(0,[z146,z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z147,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z148,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z151])],[(0,[z152,z1,z29,z3,z4,z5,z6]),(0,[z1,z3,z21,z4,z74,z5,z6]),(0,[z2,z3,z4,z5,z6,z153,z12])],[],[(0,[z2,z3,z14,z4,z5,z8,z6]),(0,[z1,z154,z2,z3,z4,z5,z6]),(0,[z1,z155,z2,z3,z4,z5,z6])],[(0,[z156,z1,z2,z3,z4,z5,z6]),(1,[z69,z1,z2,z3,z4,z6])],[(0,[z1,z49,z3,z4,z5,z6,z117]),(0,[z1,z135,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z157,z4,z5,z6])],[(0,[z32,z1,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z158,z6]),(0,[z1,z2,z3,z4,z103,z5,z6])],[(0,[z159,z61,z1,z2,z3,z5,z6]),(0,[z160,z2,z3,z4,z5,z6,z117]),(0,[z1,z2,z3,z4,z5,z6,z161]),(0,[z1,z2,z3,z4,z5,z18,z6])],[(0,[z1,z2,z3,z4,z162,z5,z6]),(0,[z1,z2,z3,z163,z4,z5,z6]),(0,[z45,z1,z49,z3,z4,z5,z6]),(0,[z1,z164,z2,z3,z4,z5,z6]),(1,[z165,z2,z3,z4,z5,z6])],[(0,[z1,z29,z3,z4,z5,z62,z6]),(0,[z166,z1,z29,z3,z4,z5,z6]),(0,[z1,z58,z3,z4,z74,z5,z6]),(0,[z159,z1,z135,z2,z3,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z6]),(0,[z167,z1,z2,z3,z4,z5,z6])],[(0,[z1,z168,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z125,z5,z54,z6])],[(0,[z1,z2,z3,z4,z5,z169,z6]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z9,z4,z27,z5,z6])],[(0,[z171,z1,z2,z3,z4,z5,z6]),(0,[z172,z1,z2,z3,z4,z5,z6])],[(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z173,z4,z5,z6]),(0,[z1,z2,z44,z3,z4,z5,z10])],[(0,[z1,z2,z3,z4,z5,z174,z6]),(0,[z1,z2,z175,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z176,z5,z6]),(0,[z1,z2,z44,z3,z4,z103,z5])],[(0,[z47,z1,z2,z4,z27,z5,z6])]],
   [[(1,[z1,z2,z3,z112,z4,z5]),(0,[z1,z2,z3,z4,z5,z177,z6]),(1,[z1,z70,z2,z3,z4,z71])],[(0,[z1,z29,z38,z3,z4,z5,z6]),(0,[z1,z2,z3,z178,z4,z5,z6])],[(0,[z1,z37,z2,z3,z4,z5,z24])],[(0,[z1,z2,z179,z3,z50,z5,z6])],[(0,[z159,z52,z2,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z27,z5,z6]),(0,[z1,z56,z2,z3,z92,z4,z5]),(0,[z1,z180,z2,z3,z4,z5,z6]),(0,[z159,z181,z1,z2,z3,z4,z6])],[(0,[z2,z75,z3,z14,z4,z5,z6]),(1,[z1,z29,z26,z4,z5,z6]),(0,[z1,z64,z56,z2,z3,z4,z5]),(0,[z1,z2,z3,z182,z4,z5,z6])],[(0,[z1,z2,z3,z14,z4,z5,z183]),(0,[z1,z184,z2,z3,z4,z5,z6]),(0,[z1,z2,z49,z3,z4,z5,z6]),(0,[z1,z29,z58,z3,z4,z5,z6]),(0,[z185,z1,z2,z3,z4,z5,z6])],[(0,[z1,z29,z3,z4,z125,z5,z6]),(1,[z1,z29,z4,z5,z6,z12]),(0,[z1,z29,z145,z3,z4,z5,z6]),(1,[z1,z49,z3,z4,z5,z101]),(0,[z1,z2,z186,z3,z4,z5,z6]),(0,[z1,z2,z187,z4,z74,z5,z6]),(1,[z1,z2,z3,z5,z188,z6]),(0,[z97,z2,z3,z4,z5,z6,z12]),(0,[z1,z2,z4,z5,z189,z6,z85])],[(0,[z1,z29,z3,z4,z5,z6,z85]),(0,[z159,z1,z2,z3,z4,z103,z6])],[(0,[z32,z2,z3,z14,z4,z5,z6]),(0,[z99,z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z190,z6])],[(0,[z1,z2,z3,z4,z5,z191,z6]),(0,[z1,z2,z3,z4,z88,z5,z6]),(0,[z1,z2,z3,z192,z4,z5,z6])],[(0,[z2,z3,z14,z4,z74,z5,z6]),(0,[z1,z193,z49,z3,z4,z5,z6]),(0,[z1,z194,z2,z3,z5,z8,z6]),(0,[z195,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z196,z4,z5,z6]),(0,[z1,z121,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z197,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z103,z5])],[(0,[z1,z198,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z199,z6]),(0,[z200,z2,z3,z4,z125,z5,z6]),(0,[z1,z2,z3,z4,z201,z5,z6]),(0,[z159,z1,z2,z3,z4,z34,z6]),(0,[z1,z64,z70,z2,z3,z4,z5])],[(0,[z86,z48,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z44,z4,z5,z6])],[(1,[z1,z202,z2,z3,z5,z6]),(0,[z1,z2,z3,z203,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z35,z6])]],
   [[(0,[z204,z1,z2,z3,z4,z5,z6])],[(0,[z2,z100,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z205]),(0,[z52,z2,z3,z9,z4,z5,z6]),(0,[z52,z2,z3,z4,z71,z5,z6]),(0,[z1,z96,z2,z3,z4,z5,z6]),(0,[z1,z2,z44,z9,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z206,z6]),(0,[z1,z145,z2,z4,z27,z5,z6])],[(0,[z1,z2,z3,z4,z207,z5,z6]),(0,[z1,z2,z3,z208,z4,z5,z6]),(0,[z159,z1,z2,z3,z5,z209,z6]),(0,[z1,z2,z3,z4,z210,z5,z6])],[(1,[z2,z3,z14,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z8,z6]),(0,[z1,z30,z3,z4,z5,z8,z6]),(1,[z211,z2,z3,z4,z5,z6])],[(0,[z1,z2,z212,z3,z4,z5,z6]),(0,[z213,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z214,z3,z4,z5,z6]),(0,[z215,z1,z2,z3,z4,z5,z6])],[(0,[z43,z2,z3,z14,z4,z5,z6]),(0,[z216,z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z217,z104])],[(0,[z48,z1,z29,z3,z4,z5,z6]),(0,[z218,z1,z2,z3,z4,z5,z6]),(1,[z139,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z176,z5,z8])],[(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z220,z6]),(0,[z52,z2,z3,z4,z5,z6,z53]),(0,[z1,z2,z3,z4,z221,z5,z6]),(0,[z1,z37,z3,z4,z17,z5,z6]),(0,[z1,z2,z3,z4,z103,z6,z85]),(0,[z222,z1,z2,z3,z4,z5,z6])],[(0,[z47,z1,z29,z2,z4,z5,z6])],[(0,[z1,z223,z2,z3,z4,z5,z6]),(0,[z70,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z224,z6]),(0,[z1,z2,z44,z3,z4,z5,z6])],[(0,[z47,z2,z3,z4,z125,z5,z6]),(0,[z52,z29,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z225,z4,z5,z6]),(0,[z1,z226,z49,z3,z4,z5,z6]),(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z1,z228,z2,z3,z4,z5,z6]),(0,[z1,z30,z91,z3,z4,z5,z6])],[],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z229,z6]),(0,[z230,z2,z3,z4,z15,z5,z6]),(1,[z215,z2,z3,z4,z5,z6])],[(0,[z231,z1,z2,z3,z4,z5,z6]),(0,[z1,z194,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z232,z4,z5,z6]),(1,[z1,z2,z233,z4,z5,z6])]],
   [[(1,[z99,z1,z29,z4,z5,z6]),(1,[z1,z3,z4,z234,z5,z6]),(0,[z1,z135,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z235,z6])],[(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z30,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z237,z4,z5,z6])],[(0,[z1,z2,z238,z3,z4,z5,z6]),(0,[z1,z239,z29,z3,z4,z5,z6]),(0,[z1,z2,z240,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z1,z242,z2,z3,z4,z5,z6])],[(0,[z52,z1,z2,z3,z4,z5,z6]),(1,[z1,z243,z2,z3,z4,z5])],[(0,[z1,z244,z3,z4,z5,z62,z6]),(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z246,z5,z6])],[(0,[z1,z29,z3,z4,z27,z5,z6])],[(0,[z1,z2,z3,z247,z4,z5,z6]),(0,[z1,z2,z3,z248,z4,z5,z6]),(0,[z1,z2,z44,z3,z92,z4,z5]),(0,[z1,z43,z2,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z6,z249])],[(0,[z160,z1,z56,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z117]),(0,[z1,z49,z3,z4,z5,z250,z6]),(1,[z1,z3,z4,z5,z251,z6]),(0,[z1,z43,z2,z3,z4,z103,z5]),(0,[z2,z3,z4,z34,z5,z190,z6])],[(0,[z32,z1,z38,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z252]),(0,[z1,z2,z3,z4,z253,z5,z6]),(0,[z67,z1,z49,z3,z4,z5,z6]),(0,[z1,z43,z70,z2,z3,z4,z5])],[(0,[z181,z200,z1,z2,z3,z4,z6]),(0,[z160,z67,z2,z3,z4,z5,z6]),(0,[z1,z254,z2,z3,z4,z5,z8]),(0,[z1,z2,z3,z4,z255,z5,z6]),(1,[z1,z2,z3,z4,z5,z217]),(0,[z1,z64,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z256,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z257])],[(0,[z1,z29,z3,z4,z74,z5,z6]),(0,[z1,z43,z49,z3,z4,z5,z6]),(0,[z258,z2,z3,z4,z34,z5,z6])],[(1,[z1,z2,z3,z5,z6,z259]),(0,[z1,z29,z3,z4,z5,z10,z6]),(0,[z1,z37,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z260,z35]),(0,[z261,z1,z2,z3,z4,z5,z6])],[(1,[z52,z2,z3,z88,z5,z6]),(1,[z1,z262,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z263,z5,z6]),(0,[z1,z2,z4,z5,z264,z104,z6])],[(0,[z2,z3,z14,z4,z17,z5,z6]),(0,[z1,z145,z2,z49,z4,z5,z6]),(1,[z1,z265,z2,z3,z4,z5]),(0,[z1,z2,z75,z3,z5,z209,z6]),(0,[z1,z266,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z267,z4,z5,z6])]],
   [[(1,[z1,z30,z3,z4,z8,z6]),(1,[z1,z268,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z10,z269,z6])],[(0,[z1,z37,z270,z3,z4,z5,z6]),(0,[z47,z99,z2,z3,z4,z5,z6]),(1,[z2,z3,z14,z4,z5,z183]),(1,[z1,z244,z3,z4,z5,z6]),(0,[z1,z29,z3,z271,z4,z5,z6]),(0,[z1,z272,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z267,z5,z6])],[(0,[z1,z2,z3,z4,z273,z5,z6]),(1,[z47,z1,z29,z4,z5,z6]),(0,[z67,z1,z2,z44,z3,z4,z5]),(0,[z1,z2,z3,z42,z4,z71,z6])],[(0,[z135,z139,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z190,z6])],[(0,[z1,z2,z3,z4,z274,z5,z6])],[(0,[z275,z1,z2,z3,z4,z5,z6]),(0,[z47,z52,z2,z3,z4,z5,z6]),(0,[z1,z276,z2,z3,z4,z5,z6])],[(0,[z1,z49,z3,z9,z4,z5,z6]),(0,[z1,z49,z3,z4,z71,z5,z6]),(0,[z277,z1,z2,z3,z4,z5,z6]),(0,[z1,z43,z64,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z278]),(1,[z1,z2,z3,z42,z34,z6])],[(1,[z1,z279,z3,z4,z5,z6]),(0,[z2,z100,z3,z4,z5,z54,z6]),(0,[z181,z1,z2,z9,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z280,z6])],[(0,[z1,z2,z3,z4,z5,z281,z6])],[(0,[z1,z2,z3,z282,z4,z5,z6]),(0,[z1,z2,z3,z5,z54,z6,z259]),(0,[z1,z262,z2,z3,z4,z5,z6])],[(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z91,z2,z3,z14,z4,z5,z6]),(0,[z1,z135,z2,z3,z74,z5,z6]),(0,[z1,z2,z3,z4,z284,z5,z6]),(1,[z96,z2,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z42,z5,z6])],[(0,[z47,z1,z145,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z285,z6]),(0,[z1,z286,z3,z4,z5,z6,z85])],[(0,[z52,z2,z3,z4,z5,z6,z287])]],
   [[(1,[z1,z288,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z34,z5,z6]),(0,[z1,z2,z289,z3,z4,z5,z6])],[(0,[z290,z1,z49,z3,z4,z5,z6]),(0,[z1,z58,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z291,z5,z6]),(0,[z1,z2,z3,z292,z4,z5,z6]),(0,[z1,z2,z4,z5,z18,z6,z293])],[(0,[z294,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z5,z295,z6])],[(0,[z1,z2,z3,z4,z296,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z6]),(0,[z1,z297,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z298]),(0,[z1,z43,z2,z3,z4,z5,z6])],[(1,[z230,z2,z3,z4,z5,z6]),(0,[z1,z299,z3,z9,z4,z5,z6]),(0,[z1,z300,z2,z3,z4,z5,z6])],[(0,[z1,z49,z3,z4,z5,z104,z6])],[(0,[z200,z1,z29,z3,z4,z5,z6]),(0,[z227,z1,z49,z3,z4,z5,z6]),(0,[z1,z44,z49,z3,z4,z5,z6]),(0,[z1,z2,z301,z3,z4,z5,z6])],[(0,[z1,z127,z2,z38,z3,z4,z6]),(1,[z1,z2,z3,z4,z5,z57]),(0,[z181,z1,z2,z3,z42,z4,z6])],[(0,[z302,z1,z2,z3,z4,z5,z6]),(0,[z1,z268,z3,z4,z15,z5,z6]),(1,[z1,z299,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z303,z5,z6]),(0,[z1,z2,z3,z304,z4,z5,z6]),(0,[z99,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z305,z5,z6,z12])],[(0,[z1,z2,z3,z4,z5,z306,z6]),(1,[z2,z3,z4,z5,z235,z6])],[(0,[z1,z2,z3,z4,z307,z5,z6])],[(0,[z52,z270,z2,z3,z4,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z309,z5,z6]),(1,[z1,z254,z2,z3,z4,z5])],[(0,[z52,z1,z49,z3,z4,z5,z6]),(0,[z1,z310,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z311,z5,z6]),(0,[z1,z70,z2,z3,z4,z5,z85])],[(0,[z52,z2,z3,z21,z4,z5,z6]),(0,[z52,z2,z3,z4,z5,z6,z12]),(0,[z1,z2,z44,z4,z5,z6,z12]),(0,[z1,z43,z2,z3,z92,z4,z5]),(0,[z312,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z52,z58,z2,z3,z5,z6]),(0,[z1,z29,z3,z4,z17,z5,z6])],[(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z314,z85])],[(0,[z1,z2,z315,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z316]),(0,[z1,z2,z3,z4,z317,z5,z6]),(0,[z1,z318,z2,z3,z4,z5,z6]),(0,[z1,z254,z2,z3,z4,z5,z6]),(0,[z1,z319,z2,z3,z4,z5,z6]),(0,[z1,z320,z2,z3,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z103,z6]),(0,[z1,z2,z3,z267,z5,z6,z85])],[],[(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z45,z52,z2,z3,z4,z5,z6]),(0,[z1,z64,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z322,z5,z6])],[(0,[z1,z2,z3,z323,z4,z5,z6]),(0,[z324,z1,z2,z3,z4,z5,z6]),(0,[z1,z325,z2,z3,z4,z5,z6]),(0,[z1,z3,z21,z4,z5,z18,z6]),(0,[z1,z2,z3,z326,z4,z5,z6])],[(1,[z1,z327,z2,z3,z4,z5]),(0,[z47,z1,z29,z3,z4,z5,z6]),(0,[z1,z137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z314])],[(0,[z86,z2,z38,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z328,z6]),(1,[z1,z329,z2,z4,z5,z6]),(1,[z1,z137,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z330,z6]),(0,[z1,z2,z3,z4,z331,z5,z6]),(0,[z1,z2,z75,z3,z34,z5,z6]),(0,[z1,z2,z31,z3,z4,z27,z6])],[(0,[z48,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z332,z6]),(0,[z290,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z333,z4,z5,z6]),(0,[z1,z2,z3,z323,z50,z4,z6]),(0,[z1,z2,z3,z4,z334,z5,z6]),(1,[z52,z29,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z209,z6]),(0,[z1,z2,z3,z4,z5,z335,z6]),(0,[z1,z2,z31,z4,z27,z5,z6]),(0,[z1,z2,z3,z336,z4,z5,z6])],[(0,[z1,z337,z3,z50,z4,z5,z6]),(0,[z1,z29,z100,z3,z4,z5,z6])],[(0,[z181,z99,z1,z2,z4,z5,z6]),(0,[z82,z52,z2,z3,z4,z5,z6]),(0,[z1,z338,z2,z3,z4,z5,z6])],[(0,[z86,z2,z3,z4,z125,z5,z6]),(0,[z67,z1,z2,z3,z4,z5,z209]),(0,[z339,z1,z49,z3,z4,z5,z6]),(0,[z1,z58,z3,z4,z5,z18,z6]),(0,[z159,z1,z58,z2,z3,z5,z6])],[(0,[z1,z340,z2,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z342,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z12]),(0,[z1,z2,z3,z4,z5,z343,z6]),(1,[z1,z2,z3,z4,z103,z85])],[(0,[z52,z30,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z183]),(0,[z1,z2,z3,z4,z5,z344,z6]),(0,[z1,z64,z2,z44,z3,z4,z5])]],
   [[],[(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z2,z3,z14,z14,z4,z5,z6]),(0,[z1,z29,z3,z4,z34,z5,z6]),(0,[z1,z145,z2,z271,z4,z5,z6])],[(0,[z2,z3,z271,z14,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z10]),(1,[z181,z1,z2,z4,z35,z6]),(1,[z1,z3,z4,z5,z346,z6])],[(0,[z52,z2,z3,z92,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z103,z5]),(0,[z1,z243,z2,z3,z4,z5,z35]),(0,[z1,z2,z3,z5,z347,z6,z12])],[(0,[z1,z29,z56,z3,z4,z5,z6]),(0,[z1,z37,z70,z2,z3,z4,z5]),(0,[z348,z1,z2,z3,z4,z5,z6])],[(0,[z52,z1,z2,z26,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z349,z6])],[(1,[z1,z29,z4,z27,z5,z6]),(0,[z1,z2,z3,z92,z5,z6,z53])],[(0,[z350,z1,z2,z3,z4,z5,z6]),(0,[z159,z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z351,z6]),(1,[z1,z3,z4,z5,z269,z6])],[(0,[z1,z29,z270,z3,z4,z5,z6]),(0,[z99,z1,z2,z50,z4,z5,z6]),(0,[z61,z1,z2,z3,z4,z5,z6])],[(1,[z1,z352,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z353,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z354]),(0,[z1,z37,z3,z4,z5,z6,z24])],[(0,[z2,z100,z3,z50,z4,z5,z6]),(0,[z48,z200,z2,z3,z4,z5,z6]),(0,[z150,z2,z3,z4,z5,z8,z6]),(0,[z1,z2,z3,z4,z5,z188,z6])],[(0,[z2,z355,z3,z14,z4,z5,z6]),(0,[z1,z262,z2,z3,z4,z15,z5]),(0,[z1,z2,z356,z4,z5,z104,z6])],[(0,[z1,z2,z3,z4,z5,z6,z357]),(0,[z1,z29,z70,z3,z4,z5,z6]),(0,[z1,z58,z49,z3,z4,z5,z6]),(0,[z211,z2,z75,z3,z4,z5,z6]),(0,[z358,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z280,z6])],[(0,[z123,z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z359,z5,z6]),(0,[z1,z360,z2,z3,z4,z5,z6])],[(0,[z1,z2,z361,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z103,z5,z6]),(0,[z48,z1,z2,z3,z4,z125,z6]),(0,[z362,z1,z29,z3,z4,z5,z6]),(0,[z181,z1,z49,z3,z4,z5,z6])],[(0,[z181,z47,z1,z2,z4,z5,z6]),(0,[z99,z1,z279,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z18,z6]),(0,[z67,z1,z2,z3,z4,z5,z53]),(0,[z1,z329,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z363])]],
   [[(0,[z1,z127,z2,z3,z4,z5,z6]),(1,[z1,z194,z2,z3,z5,z6])],[(0,[z160,z1,z2,z3,z4,z103,z5]),(0,[z1,z135,z2,z3,z34,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6])],[(0,[z365,z1,z2,z3,z4,z5,z6]),(0,[z160,z1,z70,z2,z3,z4,z5]),(1,[z1,z29,z271,z4,z5,z6]),(0,[z1,z2,z3,z366,z4,z5,z6]),(0,[z367,z1,z2,z3,z4,z5,z6])],[(0,[z135,z2,z3,z14,z4,z5,z6]),(0,[z160,z1,z2,z3,z4,z5,z117]),(0,[z1,z37,z64,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z368])],[(0,[z339,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6]),(0,[z370,z1,z2,z3,z4,z5,z6]),(0,[z1,z29,z75,z3,z4,z5,z6]),(0,[z1,z49,z3,z21,z4,z5,z6]),(0,[z1,z2,z3,z371,z4,z5,z6]),(0,[z181,z1,z2,z26,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6])],[(0,[z373,z1,z2,z3,z4,z5,z6])],[(0,[z86,z52,z2,z3,z4,z5,z6]),(0,[z2,z38,z3,z4,z5,z54,z6]),(0,[z32,z1,z3,z4,z17,z5,z6])],[(0,[z1,z2,z3,z374,z4,z5,z6]),(0,[z1,z2,z375,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z104,z6])],[(1,[z1,z2,z3,z4,z376,z6]),(0,[z1,z70,z2,z3,z4,z71,z6])],[(1,[z1,z68,z3,z4,z5,z6]),(0,[z1,z2,z193,z3,z4,z5,z6]),(0,[z1,z2,z3,z377,z4,z5,z6])],[(0,[z156,z52,z2,z3,z4,z5,z6]),(0,[z1,z29,z64,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z209,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z189,z6])],[(0,[z1,z379,z2,z3,z4,z5,z6])],[(1,[z2,z3,z4,z317,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z381,z5,z6])],[(0,[z1,z382,z2,z3,z4,z5,z6]),(1,[z277,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z383,z6])],[(0,[z2,z3,z14,z4,z5,z6,z24]),(0,[z1,z2,z3,z4,z384,z5,z6]),(1,[z1,z58,z3,z74,z5,z6])]],
   [[(0,[z1,z37,z2,z3,z4,z5,z6])],[(0,[z48,z2,z3,z4,z5,z54,z6]),(0,[z1,z2,z3,z4,z5,z217,z6]),(0,[z385,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z314])],[(0,[z1,z49,z3,z4,z5,z6,z53]),(0,[z1,z2,z386,z3,z4,z5,z6])],[(1,[z1,z337,z3,z4,z5,z6]),(0,[z171,z52,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z42,z4,z5,z6]),(0,[z2,z387,z3,z14,z4,z5,z6]),(0,[z1,z3,z4,z234,z5,z62,z6]),(1,[z1,z29,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z388,z6]),(0,[z1,z2,z3,z4,z389,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z390]),(0,[z52,z48,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z3,z4,z5,z6]),(0,[z1,z2,z391,z3,z4,z5,z6])],[(0,[z392,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z393,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z394]),(0,[z1,z2,z3,z4,z395,z5,z6]),(0,[z1,z396,z2,z3,z4,z5,z6]),(0,[z222,z2,z3,z4,z5,z6,z85])],[(0,[z200,z2,z3,z14,z4,z5,z6]),(0,[z1,z184,z2,z3,z5,z54,z6]),(0,[z1,z58,z2,z3,z74,z5,z6]),(0,[z1,z2,z3,z4,z397,z5,z6])],[(0,[z2,z3,z14,z4,z5,z54,z6]),(0,[z1,z49,z3,z92,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z5,z209])],[(0,[z2,z3,z14,z4,z5,z57,z6]),(0,[z1,z2,z3,z4,z5,z398,z6]),(0,[z1,z2,z3,z4,z5,z399,z6]),(0,[z1,z400,z2,z3,z4,z5,z6])],[(0,[z1,z37,z2,z3,z92,z4,z5]),(0,[z181,z1,z2,z3,z4,z35,z6])],[(0,[z1,z401,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z402,z6])],[(0,[z52,z2,z3,z4,z5,z403,z6]),(0,[z1,z404,z3,z4,z5,z35,z6]),(0,[z1,z2,z3,z42,z4,z104,z6])],[(0,[z160,z1,z2,z3,z4,z5,z6]),(0,[z405,z56,z2,z3,z4,z5,z6]),(0,[z1,z406,z2,z3,z4,z5,z6])],[(0,[z407,z1,z2,z3,z4,z5,z6]),(0,[z1,z198,z2,z38,z4,z5,z6]),(0,[z32,z1,z270,z3,z4,z5,z6]),(0,[z408,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z409,z5,z6]),(0,[z1,z2,z3,z4,z71,z103,z5])]],
   [[(1,[z52,z2,z3,z14,z5,z6]),(0,[z1,z29,z3,z4,z5,z6,z161]),(0,[z1,z29,z3,z4,z5,z18,z6]),(0,[z1,z3,z4,z5,z410,z35,z6]),(0,[z1,z2,z3,z411,z4,z5,z6])],[(0,[z52,z2,z3,z4,z5,z6,z85]),(0,[z412,z2,z3,z14,z4,z5,z6]),(0,[z1,z413,z2,z3,z4,z5,z6])],[(0,[z2,z38,z3,z14,z4,z5,z6]),(0,[z414,z1,z2,z3,z4,z5,z6]),(1,[z1,z415,z2,z3,z4,z5]),(0,[z1,z2,z26,z75,z4,z5,z6]),(0,[z159,z1,z2,z3,z4,z71,z6]),(0,[z1,z2,z3,z416,z4,z5,z6])],[(0,[z61,z1,z49,z3,z4,z5,z6])],[(0,[z1,z2,z417,z3,z4,z5,z6])],[(0,[z1,z418,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z346,z6,z85])],[(1,[z1,z2,z356,z4,z5,z6])],[(0,[z86,z1,z29,z3,z4,z5,z6]),(0,[z47,z2,z3,z14,z4,z5,z6]),(0,[z52,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z287]),(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z420,z6]),(0,[z1,z2,z3,z4,z5,z6,z421])],[(0,[z1,z2,z3,z4,z422,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z423])],[(0,[z1,z327,z2,z38,z3,z4,z5])],[],[(0,[z424,z1,z2,z3,z4,z5,z6]),(1,[z1,z60,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z425]),(0,[z1,z64,z2,z3,z4,z5,z53])],[(0,[z1,z2,z3,z4,z5,z250,z6])],[(0,[z52,z2,z3,z4,z5,z8,z6]),(0,[z200,z1,z2,z3,z4,z125,z6]),(1,[z2,z3,z4,z5,z426,z6])],[(0,[z52,z2,z427,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z428]),(1,[z405,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z4,z103,z5])],[(0,[z52,z1,z135,z2,z3,z5,z6]),(0,[z52,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z26,z3,z92,z5,z6])]],
   [[(0,[z1,z29,z3,z4,z5,z6,z24]),(0,[z1,z2,z3,z4,z5,z429,z6]),(0,[z1,z2,z3,z5,z430,z6,z85])],[(0,[z1,z431,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z305,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z432]),(0,[z2,z3,z4,z5,z433,z104,z6])],[(0,[z1,z202,z2,z3,z4,z5,z6]),(0,[z1,z29,z31,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z410,z6])],[(0,[z1,z2,z3,z4,z434,z5,z6]),(0,[z1,z2,z3,z4,z435,z5,z6]),(0,[z1,z2,z3,z4,z436,z5,z6])],[(0,[z1,z437,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z438]),(0,[z439,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z440,z4,z5,z6]),(0,[z1,z75,z49,z3,z4,z5,z6]),(0,[z1,z441,z3,z4,z27,z5,z6])],[(1,[z1,z7,z2,z4,z5,z6])],[(0,[z1,z2,z130,z3,z50,z5,z6]),(0,[z159,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z442])],[(1,[z120,z1,z2,z4,z5,z6]),(0,[z1,z49,z3,z42,z4,z5,z6]),(0,[z1,z443,z2,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z5,z104,z6]),(0,[z1,z2,z356,z3,z4,z5,z6])],[(0,[z52,z52,z2,z3,z4,z5,z6]),(0,[z61,z1,z2,z26,z3,z5,z6]),(0,[z37,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z444,z6]),(0,[z1,z29,z3,z4,z5,z54,z6]),(0,[z1,z2,z3,z4,z445,z5,z6]),(0,[z95,z1,z2,z3,z4,z5,z6])],[(0,[z1,z37,z49,z3,z4,z5,z6])],[(0,[z1,z2,z3,z9,z4,z5,z6]),(0,[z1,z2,z3,z305,z4,z5,z6]),(0,[z1,z2,z3,z4,z71,z5,z6])],[(1,[z29,z3,z14,z4,z5,z6]),(0,[z1,z29,z2,z9,z4,z5,z6])],[(0,[z52,z2,z3,z4,z15,z5,z6]),(0,[z52,z2,z3,z4,z27,z5,z6]),(0,[z181,z1,z29,z2,z4,z5,z6]),(0,[z1,z2,z44,z4,z27,z5,z6]),(1,[z1,z2,z3,z5,z347,z6]),(1,[z1,z2,z4,z5,z189,z6])],[]],
   [[(0,[z446,z1,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z447,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z448,z6]),(0,[z1,z29,z3,z4,z5,z80,z6])],[(0,[z52,z2,z3,z4,z4,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6])],[],[(0,[z1,z449,z2,z3,z4,z5,z6]),(0,[z1,z2,z450,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z451,z6])],[(0,[z2,z3,z452,z14,z4,z5,z6]),(0,[z1,z29,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z53])],[(0,[z1,z2,z3,z4,z453,z5,z6]),(0,[z1,z2,z3,z4,z5,z426,z6])],[(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z52,z2,z3,z4,z5,z35,z6]),(0,[z52,z2,z3,z4,z5,z10,z6])],[(0,[z45,z1,z29,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z245,z2,z3,z4,z5,z35,z6])],[(0,[z52,z455,z2,z3,z4,z5,z6]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z6,z12]),(0,[z1,z2,z3,z4,z5,z457,z6])],[(0,[z160,z1,z49,z3,z4,z5,z6]),(0,[z67,z1,z37,z2,z3,z4,z5])],[(0,[z86,z32,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z44,z4,z5,z6])],[(0,[z1,z2,z458,z3,z4,z5,z6]),(0,[z1,z459,z2,z3,z4,z5,z6]),(0,[z1,z2,z20,z4,z74,z5,z6])],[(1,[z159,z52,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z460,z5,z6]),(0,[z1,z2,z3,z4,z461,z6,z12])],[(0,[z1,z58,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z5,z462,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z463,z3,z4,z5,z6])],[(0,[z47,z2,z3,z4,z5,z54,z6]),(0,[z1,z2,z3,z4,z453,z5,z62]),(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z1,z64,z2,z3,z5,z209,z6])]],
   [[(0,[z1,z41,z2,z3,z4,z5,z6])],[(0,[z270,z2,z38,z3,z4,z5,z6]),(0,[z1,z270,z3,z4,z5,z18,z6]),(0,[z2,z3,z4,z5,z54,z6,z117]),(0,[z1,z2,z3,z465,z4,z5,z6])],[(0,[z1,z466,z2,z3,z4,z5,z6])],[(1,[z86,z38,z3,z4,z5,z6]),(0,[z467,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z468]),(0,[z1,z2,z44,z3,z4,z5,z12]),(1,[z1,z2,z3,z4,z469,z6])],[(0,[z160,z1,z2,z44,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z470,z6]),(0,[z86,z1,z30,z3,z4,z5,z6]),(1,[z52,z64,z2,z3,z5,z6]),(0,[z52,z2,z3,z4,z5,z62,z6]),(0,[z2,z3,z14,z4,z88,z5,z6]),(0,[z471,z2,z3,z14,z4,z5,z6]),(0,[z1,z29,z3,z14,z4,z5,z6])],[(0,[z32,z1,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z472,z5,z6]),(0,[z1,z2,z3,z4,z473,z5,z6])],[(0,[z270,z2,z3,z4,z125,z5,z6])],[(1,[z1,z2,z3,z92,z5,z53])],[(0,[z52,z70,z2,z3,z4,z5,z6])],[(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z181,z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z475]),(0,[z1,z2,z3,z4,z5,z476,z6])],[(0,[z1,z477,z2,z38,z3,z4,z6]),(0,[z1,z478,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z479,z6]),(0,[z165,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z480,z5,z6])],[(0,[z481,z1,z2,z3,z4,z5,z6])],[(0,[z52,z2,z38,z3,z4,z5,z6])],[(0,[z181,z1,z2,z3,z4,z103,z6]),(0,[z1,z482,z2,z3,z4,z5,z6]),(0,[z1,z483,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z484,z5,z6]),(0,[z1,z2,z3,z4,z71,z6,z85])]],
   [[(0,[z1,z485,z2,z3,z4,z5,z6]),(1,[z160,z2,z3,z4,z5,z117])],[(0,[z99,z1,z60,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z332,z6]),(1,[z1,z49,z3,z4,z5,z6])],[(0,[z1,z29,z3,z4,z103,z5,z6]),(0,[z1,z2,z49,z3,z4,z5,z486]),(1,[z1,z404,z3,z4,z5,z6])],[(0,[z1,z415,z2,z3,z50,z4,z5]),(0,[z52,z2,z3,z4,z125,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z259]),(0,[z1,z30,z3,z4,z5,z18,z6])],[(0,[z308,z52,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z487]),(0,[z181,z1,z2,z3,z4,z27,z6])],[(0,[z1,z2,z3,z488,z4,z5,z6]),(1,[z1,z2,z26,z15,z5,z6])],[(0,[z489,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z490,z6])],[(0,[z1,z2,z3,z491,z4,z5,z6]),(0,[z492,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z493,z5,z6])],[(0,[z86,z2,z3,z14,z4,z5,z6]),(1,[z52,z2,z3,z5,z6,z53]),(1,[z1,z184,z2,z3,z5,z6])],[(0,[z1,z494,z2,z3,z4,z5,z6])],[(0,[z67,z1,z2,z3,z4,z5,z54])],[(0,[z1,z495,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z27,z5,z35,z6]),(0,[z1,z2,z4,z27,z5,z10,z6]),(0,[z1,z2,z3,z4,z461,z5,z6])],[(0,[z1,z496,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z35,z6]),(0,[z1,z49,z3,z4,z5,z10,z6]),(0,[z1,z2,z31,z3,z4,z71,z6])],[(1,[z1,z2,z4,z5,z444,z6])],[(0,[z32,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z497,z3,z4,z5,z6]),(0,[z181,z1,z2,z4,z5,z35,z6]),(0,[z181,z1,z2,z4,z5,z10,z6])],[(0,[z1,z2,z498,z3,z4,z5,z6]),(0,[z1,z43,z2,z4,z5,z10,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z499,z6]),(1,[z52,z2,z75,z3,z5,z6]),(0,[z1,z3,z4,z5,z18,z6,z24]),(0,[z1,z2,z3,z4,z103,z5,z85])],[],[(0,[z2,z3,z14,z4,z5,z6,z117]),(0,[z1,z244,z2,z3,z4,z5,z6]),(0,[z1,z29,z49,z3,z4,z5,z6]),(0,[z1,z30,z49,z3,z4,z5,z6]),(0,[z1,z418,z2,z3,z4,z74,z6])],[(0,[z500,z2,z3,z14,z4,z5,z6]),(0,[z1,z494,z2,z3,z4,z5,z62])],[(0,[z52,z2,z100,z3,z4,z5,z6]),(0,[z52,z91,z2,z3,z4,z5,z6]),(0,[z61,z1,z135,z2,z3,z5,z6]),(0,[z61,z1,z2,z3,z34,z5,z6]),(0,[z1,z501,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z31,z4,z5,z6])],[(0,[z1,z502,z2,z3,z4,z5,z6]),(0,[z341,z52,z2,z3,z4,z5,z6])],[(0,[z1,z29,z3,z4,z88,z5,z6])],[(0,[z1,z2,z3,z4,z5,z503,z6]),(0,[z67,z1,z29,z3,z4,z5,z6])],[(0,[z1,z270,z2,z3,z4,z5,z6]),(0,[z52,z99,z2,z3,z4,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z2,z26,z3,z14,z4,z5,z6]),(0,[z1,z29,z2,z26,z4,z5,z6]),(1,[z1,z145,z49,z4,z5,z6])],[(0,[z1,z2,z3,z21,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z505,z6]),(0,[z1,z2,z3,z4,z5,z6,z12])],[(0,[z1,z49,z3,z4,z5,z62,z6]),(0,[z1,z29,z2,z4,z5,z6,z12]),(0,[z1,z2,z3,z4,z5,z506,z6])],[(1,[z1,z87,z2,z4,z5,z6]),(0,[z1,z2,z507,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z15,z6]),(0,[z1,z43,z2,z3,z4,z5,z12]),(0,[z159,z1,z2,z3,z4,z104,z6])],[(0,[z159,z1,z2,z75,z3,z5,z6])],[(1,[z1,z2,z3,z323,z4,z6]),(0,[z160,z1,z2,z3,z4,z5,z209]),(0,[z67,z1,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z153])],[(0,[z1,z508,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z452,z4,z5,z6]),(0,[z160,z48,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z6])]],
   [[(0,[z2,z49,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z509,z4,z5,z6]),(0,[z1,z3,z4,z5,z429,z6,z12])],[(0,[z1,z2,z3,z5,z209,z6,z53])],[(0,[z1,z2,z510,z3,z50,z4,z5]),(0,[z1,z361,z49,z3,z4,z5,z6])],[(0,[z1,z477,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z511,z5,z6]),(1,[z1,z2,z3,z4,z176,z5]),(0,[z1,z2,z3,z4,z5,z6,z512])],[],[],[(0,[z111,z1,z2,z3,z4,z5,z6])],[(0,[z86,z1,z38,z3,z4,z5,z6]),(0,[z215,z2,z3,z4,z5,z209,z6]),(1,[z1,z2,z3,z5,z430,z6])],[(0,[z47,z1,z2,z50,z4,z5,z6]),(0,[z513,z1,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z4,z74,z5,z6]),(0,[z45,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z4,z5,z444,z62,z6]),(1,[z1,z37,z3,z4,z5,z24])],[(0,[z1,z49,z3,z4,z125,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z136,z104,z6])],[(0,[z1,z2,z3,z516,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z517]),(0,[z1,z49,z3,z4,z5,z6,z85]),(0,[z1,z30,z2,z3,z4,z5,z6])],[(0,[z518,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z519,z4,z5,z6]),(0,[z1,z2,z3,z520,z4,z5,z6]),(0,[z1,z2,z3,z4,z521,z5,z6])],[(0,[z1,z2,z522,z3,z4,z5,z6])],[(0,[z52,z2,z3,z271,z4,z5,z6])],[(0,[z1,z523,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z4,z5,z6])],[(0,[z1,z30,z2,z3,z42,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z524,z6]),(0,[z518,z1,z2,z3,z50,z4,z6]),(0,[z160,z1,z2,z3,z4,z5,z53])],[(0,[z67,z1,z43,z2,z3,z4,z5]),(0,[z1,z30,z2,z3,z4,z17,z6]),(0,[z1,z2,z3,z4,z255,z15,z6]),(0,[z1,z2,z3,z4,z525,z5,z6])],[(0,[z1,z3,z4,z17,z5,z8,z6])],[(0,[z1,z352,z2,z3,z4,z5,z6]),(0,[z52,z1,z58,z2,z3,z5,z6]),(0,[z1,z29,z3,z4,z5,z6,z117]),(0,[z1,z2,z226,z3,z4,z5,z6])],[(0,[z2,z3,z333,z14,z4,z5,z6]),(0,[z1,z135,z3,z21,z4,z5,z6]),(0,[z165,z2,z3,z4,z5,z6,z53])],[],[(0,[z1,z2,z3,z526,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z183]),(0,[z1,z49,z3,z4,z5,z8,z6])],[(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z99,z1,z49,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z527,z6]),(0,[z32,z270,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z447,z4,z5,z6]),(0,[z1,z2,z4,z5,z528,z8,z6])],[(0,[z1,z2,z3,z4,z5,z5,z6])],[(0,[z1,z49,z100,z3,z4,z5,z6])],[(0,[z1,z529,z2,z3,z4,z5,z6]),(0,[z1,z2,z530,z3,z4,z5,z6])],[(0,[z2,z31,z3,z14,z4,z5,z6]),(0,[z1,z2,z531,z3,z4,z5,z6])],[(0,[z52,z1,z29,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z532,z35,z6]),(1,[z1,z11,z3,z4,z5,z6]),(1,[z533,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z469,z6,z53])],[(0,[z166,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z27,z5,z251,z6])],[(0,[z1,z2,z3,z5,z188,z8,z6]),(0,[z1,z2,z3,z4,z5,z534,z6]),(0,[z1,z2,z3,z4,z5,z535,z6]),(0,[z1,z2,z3,z4,z5,z347,z6]),(0,[z1,z2,z3,z34,z5,z209,z6])],[(0,[z1,z2,z3,z4,z234,z5,z6])],[(0,[z1,z270,z49,z3,z4,z5,z6])],[(0,[z181,z1,z145,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z528,z6])],[(0,[z160,z52,z2,z3,z4,z5,z6]),(0,[z1,z43,z145,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z116,z6])],[(0,[z1,z2,z536,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z27,z5,z6]),(0,[z1,z3,z4,z5,z116,z6,z53])],[(0,[z1,z91,z3,z4,z17,z5,z6]),(1,[z1,z2,z4,z5,z264,z6])],[(1,[z1,z2,z44,z4,z5,z12]),(1,[z2,z3,z4,z5,z6,z153])],[(0,[z537,z1,z2,z3,z4,z5,z6]),(0,[z1,z538,z2,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z6,z183]),(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z540,z6]),(0,[z1,z2,z541,z3,z4,z5,z6])],[(1,[z1,z168,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z542,z5,z6])],[(1,[z1,z477,z2,z3,z4,z6]),(0,[z52,z2,z3,z4,z17,z5,z6]),(0,[z1,z471,z2,z3,z4,z5,z6])],[(0,[z48,z1,z30,z2,z3,z4,z6])],[(0,[z1,z2,z543,z3,z4,z5,z6]),(0,[z1,z29,z3,z50,z4,z5,z6]),(0,[z1,z49,z3,z4,z74,z5,z6]),(0,[z1,z265,z2,z3,z4,z74,z5]),(0,[z1,z2,z544,z3,z4,z5,z6]),(0,[z1,z268,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z545,z6]),(0,[z1,z2,z3,z42,z4,z5,z6])],[(0,[z99,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z49,z3,z546,z4,z5,z6])],[(0,[z1,z135,z2,z3,z21,z5,z6]),(0,[z1,z2,z547,z3,z4,z5,z6]),(1,[z1,z43,z2,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z136,z6])],[(0,[z1,z2,z548,z3,z4,z5,z6]),(0,[z1,z2,z3,z140,z4,z5,z6]),(0,[z258,z1,z2,z3,z4,z5,z6])],[(0,[z1,z49,z3,z271,z4,z5,z6])],[(0,[z1,z38,z3,z4,z5,z18,z6]),(0,[z52,z1,z2,z3,z88,z5,z6]),(0,[z2,z3,z14,z4,z353,z5,z6]),(0,[z2,z3,z14,z4,z71,z5,z6]),(0,[z1,z396,z3,z4,z5,z104,z6])],[(0,[z1,z2,z38,z3,z4,z5,z6]),(0,[z1,z2,z3,z549,z4,z5,z6]),(0,[z48,z1,z2,z31,z3,z4,z6]),(0,[z1,z2,z550,z3,z4,z5,z6])],[(0,[z1,z2,z551,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z255,z6])],[(0,[z52,z145,z2,z3,z4,z5,z6]),(0,[z48,z1,z91,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z403,z6]),(0,[z29,z2,z3,z14,z4,z5,z6]),(0,[z67,z2,z3,z14,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z12]),(0,[z1,z2,z3,z4,z552,z5,z6]),(0,[z1,z2,z3,z4,z553,z5,z6]),(0,[z1,z2,z3,z4,z5,z264,z6])],[(0,[z52,z2,z3,z4,z5,z6,z24]),(0,[z1,z2,z3,z554,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z8,z6])],[(0,[z1,z168,z2,z38,z3,z4,z5]),(0,[z1,z2,z187,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z555,z5,z6])],[(0,[z1,z2,z3,z4,z556,z5,z6])],[(0,[z52,z2,z31,z3,z4,z5,z6]),(0,[z1,z58,z135,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z85])],[(0,[z52,z2,z3,z4,z34,z5,z6]),(0,[z181,z1,z29,z3,z4,z5,z6]),(0,[z216,z1,z2,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z92,z5,z6]),(0,[z1,z2,z3,z92,z4,z5,z53]),(0,[z1,z2,z3,z4,z557,z5,z6])],[(0,[z558,z1,z2,z3,z4,z5,z6]),(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z559,z3,z4,z5,z6]),(0,[z1,z2,z560,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z561,z6])],[(0,[z1,z2,z26,z3,z15,z5,z6]),(0,[z1,z2,z3,z4,z376,z6,z12])]],
   [[(0,[z52,z32,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z562,z6]),(0,[z1,z286,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z563,z6]),(0,[z1,z49,z3,z4,z564,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z18])],[(0,[z1,z2,z3,z4,z565,z5,z6]),(1,[z150,z2,z3,z4,z5,z6]),(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z4,z5,z6])],[(0,[z1,z38,z49,z3,z4,z5,z6]),(0,[z47,z2,z3,z50,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z104,z6]),(0,[z1,z567,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z568,z5,z6]),(0,[z569,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z570,z5,z6]),(0,[z2,z3,z519,z14,z4,z5,z6]),(0,[z1,z2,z3,z571,z4,z5,z6])],[(0,[z1,z202,z2,z38,z3,z5,z6]),(0,[z145,z2,z3,z14,z4,z5,z6])],[(0,[z1,z2,z75,z3,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z572,z6])],[(0,[z1,z2,z3,z4,z5,z573,z6]),(0,[z1,z2,z3,z574,z4,z5,z6]),(0,[z1,z2,z3,z92,z34,z5,z6])],[(0,[z575,z1,z2,z3,z4,z5,z6]),(0,[z160,z2,z38,z3,z4,z5,z6]),(0,[z1,z239,z2,z3,z4,z5,z6]),(0,[z576,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z8,z6]),(0,[z1,z2,z3,z4,z577,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z24]),(0,[z1,z441,z2,z3,z4,z5,z6])],[(0,[z52,z61,z2,z3,z4,z5,z6]),(0,[z1,z2,z427,z3,z4,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6])],[],[],[(0,[z1,z2,z49,z3,z4,z5,z101]),(1,[z1,z418,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z578])],[(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6])],[(0,[z160,z2,z3,z4,z125,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z581,z3,z4,z5,z6]),(0,[z1,z582,z2,z3,z4,z5,z6])],[(0,[z1,z29,z3,z440,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z293]),(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z584,z3,z4,z5,z6])]],
   [[(0,[z1,z70,z56,z2,z3,z4,z5])],[(0,[z52,z2,z75,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z585,z6]),(0,[z1,z2,z3,z4,z586,z5,z6]),(0,[z1,z587,z2,z3,z4,z5,z6]),(0,[z1,z588,z2,z3,z4,z5,z6])],[(0,[z270,z2,z3,z14,z4,z5,z6]),(0,[z1,z49,z3,z4,z17,z5,z6]),(0,[z1,z2,z3,z112,z4,z74,z5])],[(0,[z52,z1,z2,z3,z14,z5,z6]),(0,[z1,z2,z3,z589,z4,z5,z6])],[(0,[z1,z2,z179,z3,z4,z5,z6])],[(0,[z64,z2,z3,z14,z4,z5,z6]),(1,[z1,z2,z3,z4,z453,z5]),(0,[z539,z1,z49,z3,z4,z5,z6])],[(0,[z86,z1,z3,z4,z17,z5,z6]),(0,[z1,z49,z3,z4,z5,z6,z101])],[(0,[z52,z2,z3,z4,z5,z209,z6]),(1,[z1,z2,z4,z5,z528,z6])],[(0,[z61,z1,z58,z2,z3,z5,z6]),(0,[z1,z2,z3,z14,z4,z5,z57]),(0,[z1,z340,z29,z3,z4,z5,z6]),(0,[z1,z590,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z591])],[(0,[z1,z2,z3,z4,z5,z592,z6]),(0,[z1,z593,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z594]),(0,[z1,z2,z3,z4,z27,z5,z6])],[(0,[z160,z1,z37,z2,z3,z4,z5]),(0,[z1,z29,z2,z4,z27,z5,z6]),(0,[z1,z2,z3,z4,z5,z532,z6])],[(1,[z258,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z200,z1,z30,z2,z3,z4,z6]),(0,[z1,z37,z3,z21,z4,z5,z6])],[(1,[z47,z2,z50,z4,z5,z6]),(0,[z99,z1,z2,z100,z4,z5,z6]),(0,[z1,z450,z49,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z235,z8,z6]),(0,[z1,z2,z3,z4,z5,z595,z6]),(1,[z159,z1,z2,z3,z104,z6]),(0,[z1,z596,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z597]),(0,[z52,z2,z3,z14,z4,z5,z6]),(0,[z2,z3,z92,z14,z4,z5,z6]),(0,[z181,z48,z1,z2,z3,z4,z6]),(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z376,z5,z6])],[(0,[z160,z2,z100,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z6,z24]),(0,[z1,z2,z3,z4,z5,z6,z293])]],
   [[(1,[z1,z2,z179,z3,z5,z6]),(0,[z67,z2,z3,z4,z5,z54,z6]),(0,[z1,z29,z43,z2,z4,z5,z6])],[(0,[z1,z288,z2,z3,z4,z5,z6]),(0,[z474,z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z35,z6]),(0,[z1,z2,z3,z4,z5,z10,z6])],[(0,[z61,z1,z29,z3,z4,z5,z6]),(0,[z1,z49,z31,z3,z4,z5,z6]),(0,[z1,z2,z3,z546,z4,z5,z6])],[(0,[z1,z455,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z34,z5,z6]),(0,[z405,z1,z2,z3,z4,z5,z6]),(0,[z1,z598,z2,z3,z4,z5,z6])],[(0,[z1,z599,z2,z3,z4,z5,z6]),(0,[z200,z1,z2,z31,z3,z4,z6]),(0,[z1,z29,z3,z4,z5,z104,z6]),(0,[z1,z2,z600,z3,z4,z5,z6])],[(0,[z1,z2,z3,z271,z4,z5,z6])],[(0,[z200,z1,z91,z2,z3,z4,z6]),(0,[z1,z29,z2,z271,z4,z5,z6]),(0,[z1,z2,z601,z3,z4,z5,z6])],[(0,[z1,z2,z602,z3,z4,z5,z6]),(0,[z1,z115,z3,z4,z5,z10,z6])],[(0,[z160,z32,z2,z3,z4,z5,z6]),(0,[z48,z270,z2,z3,z4,z5,z6]),(1,[z52,z49,z3,z4,z5,z6]),(0,[z603,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z604,z6]),(0,[z181,z1,z2,z3,z4,z71,z6])],[(0,[z1,z2,z355,z3,z4,z5,z6]),(0,[z48,z1,z49,z3,z4,z5,z6]),(0,[z1,z58,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z269,z6])],[(0,[z52,z135,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z409,z5,z6]),(0,[z1,z404,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z605,z5,z6]),(0,[z52,z2,z3,z4,z103,z5,z6]),(0,[z1,z2,z3,z4,z5,z606,z6]),(0,[z1,z607,z2,z3,z4,z5,z6]),(0,[z608,z1,z2,z3,z4,z5,z6])],[(0,[z52,z2,z3,z4,z5,z18,z6]),(0,[z1,z2,z3,z4,z5,z251,z6])],[(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z609,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z610]),(0,[z1,z2,z3,z4,z611,z5,z6]),(0,[z52,z56,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z612]),(0,[z1,z2,z3,z92,z4,z5,z209])],[(0,[z52,z200,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z62,z6]),(1,[z1,z2,z3,z4,z5,z260]),(0,[z1,z2,z84,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z613,z6]),(1,[z67,z2,z3,z4,z5,z54]),(0,[z1,z2,z3,z4,z5,z260,z6]),(0,[z1,z2,z3,z4,z614,z5,z6])],[(1,[z1,z396,z3,z4,z5,z6]),(0,[z1,z2,z233,z4,z5,z6,z53])],[(0,[z2,z44,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z564,z5,z6]),(0,[z1,z2,z615,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z469,z5,z6])],[(1,[z32,z270,z3,z4,z5,z6]),(1,[z1,z2,z510,z3,z4,z5]),(0,[z1,z482,z3,z4,z5,z6,z53]),(0,[z1,z2,z233,z3,z4,z5,z6]),(0,[z1,z70,z2,z3,z4,z5,z6])],[(1,[z200,z2,z3,z4,z125,z6]),(0,[z616,z1,z2,z3,z4,z5,z6])],[(0,[z160,z47,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z617,z5,z6])],[(0,[z1,z2,z3,z4,z5,z618,z6]),(0,[z52,z2,z3,z4,z619,z5,z6]),(0,[z1,z29,z2,z49,z4,z5,z6]),(0,[z1,z91,z49,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z578])],[(0,[z159,z52,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z620,z4,z5,z6])],[(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z61,z1,z2,z3,z88,z5,z6]),(0,[z621,z1,z2,z3,z4,z5,z6]),(1,[z1,z286,z3,z4,z5,z6])],[(0,[z1,z37,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z622]),(0,[z1,z2,z3,z4,z623,z5,z6]),(0,[z1,z2,z3,z4,z624,z5,z6])],[(0,[z52,z2,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z119,z5,z6]),(0,[z160,z1,z2,z3,z4,z5,z54]),(1,[z1,z2,z3,z4,z625,z5]),(1,[z1,z3,z4,z5,z429,z6]),(1,[z1,z115,z3,z4,z5,z6])],[(1,[z1,z198,z2,z4,z5,z6]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z159,z1,z30,z2,z3,z4,z6])],[(0,[z1,z49,z3,z4,z5,z209,z6]),(0,[z1,z58,z2,z3,z21,z5,z6]),(0,[z1,z329,z2,z4,z5,z18,z6]),(0,[z1,z2,z626,z3,z4,z5,z6])],[(0,[z181,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z125,z5,z6]),(1,[z1,z2,z3,z5,z65,z6]),(0,[z1,z627,z2,z3,z4,z5,z6]),(0,[z277,z135,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z410,z6]),(0,[z1,z628,z2,z3,z4,z5,z6])],[(0,[z2,z3,z14,z4,z5,z6,z53])]],
   [[(1,[z52,z2,z3,z4,z5,z6]),(0,[z1,z629,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z630,z6])],[(0,[z1,z2,z3,z4,z5,z631,z6]),(0,[z632,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z633,z3,z4,z5,z6])],[(1,[z1,z494,z2,z3,z4,z5]),(0,[z1,z2,z3,z634,z4,z5,z6])],[(0,[z1,z2,z635,z3,z4,z5,z6]),(1,[z2,z3,z14,z4,z5,z57]),(0,[z1,z2,z636,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z637,z6]),(0,[z1,z49,z3,z14,z4,z5,z6]),(0,[z159,z1,z2,z31,z3,z4,z6]),(1,[z222,z2,z3,z4,z5,z6])],[(0,[z1,z145,z2,z9,z4,z5,z6]),(1,[z2,z3,z4,z5,z532,z6]),(1,[z1,z2,z76,z3,z5,z6])],[(0,[z1,z415,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z4,z5,z54,z6]),(0,[z1,z401,z29,z3,z4,z5,z6]),(0,[z159,z1,z91,z2,z3,z4,z6])],[],[(0,[z1,z638,z2,z3,z4,z5,z6]),(0,[z52,z1,z64,z2,z3,z5,z6]),(0,[z160,z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z101]),(0,[z1,z2,z639,z3,z4,z5,z6]),(0,[z1,z3,z9,z140,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z640]),(0,[z1,z265,z2,z3,z4,z5,z6]),(0,[z533,z2,z3,z4,z5,z104,z6])],[(0,[z1,z2,z641,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z642,z5,z6]),(0,[z1,z2,z3,z4,z625,z5,z6])],[(1,[z181,z1,z29,z4,z5,z6]),(0,[z1,z643,z2,z3,z4,z5,z6])],[(0,[z644,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z461,z6])],[(1,[z1,z2,z130,z3,z5,z6]),(0,[z2,z3,z526,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z645,z6]),(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z561,z6,z53])],[(0,[z1,z3,z4,z409,z15,z5,z6])],[(0,[z1,z2,z100,z3,z4,z5,z6]),(0,[z1,z145,z2,z3,z4,z5,z6]),(0,[z95,z2,z3,z4,z74,z5,z6]),(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z646]),(0,[z1,z647,z2,z3,z4,z5,z6])]],
   [[(0,[z52,z2,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z648,z6])],[(0,[z1,z649,z2,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z103,z5,z6]),(1,[z2,z3,z4,z5,z433,z6])],[(0,[z1,z650,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z651,z6]),(0,[z1,z49,z3,z4,z5,z18,z6]),(1,[z1,z2,z187,z4,z5,z6]),(0,[z1,z2,z26,z4,z15,z5,z6])],[],[(0,[z1,z279,z2,z3,z4,z5,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z1,z91,z2,z3,z42,z4,z6]),(0,[z1,z2,z3,z4,z5,z652,z6])],[(0,[z48,z1,z2,z3,z4,z62,z6]),(0,[z1,z653,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z73,z5,z6]),(0,[z1,z2,z26,z3,z5,z209,z6])],[(0,[z52,z2,z236,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z445,z5,z6]),(1,[z1,z29,z9,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z654]),(0,[z1,z91,z2,z3,z4,z17,z6])],[(0,[z1,z2,z3,z655,z4,z5,z6]),(0,[z1,z2,z3,z4,z656,z5,z6])],[(1,[z518,z1,z2,z3,z4,z6]),(0,[z61,z1,z2,z3,z14,z5,z6]),(0,[z200,z1,z49,z3,z4,z5,z6]),(0,[z1,z29,z3,z9,z4,z5,z6]),(0,[z1,z29,z3,z4,z71,z5,z6]),(0,[z1,z2,z657,z3,z4,z5,z6])],[],[(0,[z1,z658,z2,z3,z4,z5,z6]),(0,[z99,z1,z29,z2,z4,z5,z6]),(0,[z2,z3,z14,z4,z484,z5,z6])],[(0,[z2,z3,z4,z317,z74,z5,z6]),(0,[z1,z2,z3,z5,z177,z35,z6]),(0,[z1,z2,z3,z4,z5,z659,z6]),(0,[z1,z2,z3,z4,z5,z660,z6]),(0,[z1,z2,z3,z4,z661,z5,z6])],[(0,[z52,z2,z3,z4,z5,z6,z117]),(0,[z2,z3,z4,z125,z5,z62,z6]),(0,[z1,z29,z43,z3,z4,z5,z6]),(0,[z1,z2,z75,z3,z92,z5,z6])],[(0,[z1,z49,z3,z4,z5,z486,z6])],[(0,[z1,z2,z3,z4,z5,z662,z6])],[(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z1,z70,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z561,z5,z6])]],
   [[(0,[z1,z29,z3,z4,z5,z6,z53]),(0,[z1,z2,z3,z664,z4,z5,z6]),(1,[z1,z2,z3,z4,z73,z6])],[(0,[z1,z665,z2,z3,z4,z5,z6])],[(0,[z160,z1,z43,z2,z3,z4,z5]),(0,[z1,z29,z3,z3,z4,z5,z6]),(0,[z1,z49,z186,z3,z4,z5,z6])],[(0,[z52,z1,z2,z75,z3,z5,z6]),(0,[z61,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z74,z5,z6]),(0,[z230,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z666,z3,z4,z5,z6]),(0,[z2,z75,z639,z3,z4,z5,z6])],[(0,[z1,z352,z2,z38,z3,z5,z6]),(0,[z1,z667,z2,z3,z4,z5,z6]),(0,[z1,z2,z510,z3,z4,z5,z6])],[(0,[z2,z100,z3,z4,z125,z5,z6]),(0,[z2,z3,z14,z42,z4,z5,z6]),(1,[z245,z2,z3,z4,z5,z6]),(1,[z1,z482,z3,z4,z5,z6])],[(0,[z47,z1,z49,z3,z4,z5,z6]),(0,[z1,z29,z3,z92,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z10,z6,z12]),(0,[z1,z2,z3,z4,z5,z346,z6])],[(0,[z1,z37,z30,z3,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z668,z6]),(0,[z1,z2,z3,z4,z5,z669,z6])],[(0,[z1,z87,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z670,z4,z5,z6])],[(0,[z47,z1,z2,z100,z4,z5,z6]),(0,[z671,z1,z2,z3,z4,z5,z6]),(1,[z1,z29,z43,z4,z5,z6]),(0,[z1,z70,z2,z44,z3,z4,z5]),(0,[z1,z2,z3,z42,z34,z5,z6])],[(0,[z1,z29,z382,z3,z4,z5,z6])],[(0,[z1,z49,z3,z4,z5,z54,z6])],[(1,[z1,z49,z3,z4,z5,z486]),(1,[z1,z2,z3,z5,z177,z6]),(0,[z1,z2,z3,z4,z5,z430,z6])],[(0,[z1,z2,z672,z3,z4,z5,z6]),(0,[z1,z2,z3,z673,z4,z5,z6]),(0,[z2,z3,z4,z5,z209,z426,z6])],[(1,[z49,z3,z14,z4,z5,z6]),(0,[z1,z674,z2,z3,z4,z5,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z642,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z209,z6])]],
   [[(0,[z2,z3,z4,z5,z6,z578,z53])],[(0,[z86,z1,z270,z3,z4,z5,z6]),(1,[z48,z2,z3,z4,z62,z6]),(0,[z1,z29,z29,z3,z4,z5,z6])],[(1,[z108,z1,z2,z3,z5,z6]),(0,[z1,z29,z135,z3,z4,z5,z6]),(0,[z1,z2,z676,z3,z4,z5,z6])],[(0,[z677,z1,z2,z3,z4,z5,z6]),(1,[z2,z639,z3,z4,z5,z6]),(1,[z1,z2,z75,z9,z5,z6])],[],[(0,[z1,z2,z678,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z6,z12]),(0,[z1,z459,z29,z3,z4,z5,z6]),(1,[z2,z3,z4,z642,z5,z6])],[(0,[z1,z2,z3,z4,z679,z5,z6]),(0,[z1,z2,z680,z3,z4,z5,z6])],[(0,[z52,z2,z3,z50,z4,z5,z6]),(1,[z1,z441,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z104,z6])],[(0,[z159,z1,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z568,z5,z6])],[(0,[z52,z43,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z4,z103,z6]),(0,[z1,z2,z4,z5,z280,z6,z53])],[(0,[z1,z2,z3,z4,z5,z6,z681]),(0,[z1,z2,z3,z4,z682,z5,z6]),(0,[z1,z145,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z625,z15,z5]),(0,[z1,z2,z683,z3,z4,z5,z6]),(0,[z1,z684,z2,z3,z4,z5,z6])],[(0,[z1,z685,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z686,z6])],[(0,[z1,z327,z2,z3,z4,z5,z6])],[(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z687,z5,z6]),(0,[z1,z2,z3,z4,z688,z5,z6])],[(0,[z1,z689,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z690,z5,z6]),(0,[z2,z3,z50,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z691]),(0,[z1,z91,z2,z3,z4,z8,z6]),(0,[z1,z2,z26,z3,z34,z5,z6]),(0,[z1,z692,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z693]),(0,[z1,z2,z3,z42,z4,z34,z6])],[(0,[z1,z2,z68,z3,z4,z5,z6]),(0,[z1,z694,z2,z3,z4,z5,z6])]],
   [[],[(0,[z1,z145,z2,z26,z4,z5,z6])],[(0,[z99,z1,z2,z4,z27,z5,z6]),(1,[z52,z2,z26,z3,z5,z6]),(0,[z52,z2,z3,z4,z88,z5,z6]),(0,[z1,z70,z2,z3,z92,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z695]),(0,[z56,z2,z3,z14,z4,z5,z6]),(0,[z1,z145,z2,z4,z5,z6,z12]),(0,[z1,z2,z696,z3,z4,z5,z6])],[(0,[z200,z1,z2,z3,z4,z62,z6]),(0,[z1,z2,z3,z697,z4,z5,z6])],[(0,[z1,z2,z387,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z486])],[],[(0,[z1,z29,z3,z42,z4,z5,z6]),(0,[z1,z2,z3,z4,z17,z5,z6]),(0,[z1,z698,z2,z3,z4,z5,z6]),(0,[z1,z299,z2,z3,z4,z5,z6]),(1,[z97,z2,z3,z4,z5,z6])],[(0,[z1,z288,z3,z50,z4,z5,z6]),(0,[z1,z2,z337,z3,z4,z5,z6]),(0,[z500,z1,z2,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z18]),(0,[z1,z2,z9,z4,z15,z5,z6]),(0,[z1,z2,z3,z699,z4,z5,z6])],[(0,[z1,z412,z2,z3,z4,z5,z6]),(0,[z160,z2,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z700,z5,z6])],[(0,[z52,z2,z3,z4,z5,z206,z6]),(0,[z1,z2,z701,z3,z4,z5,z6]),(0,[z1,z2,z702,z3,z4,z5,z6])],[(0,[z2,z3,z9,z14,z4,z5,z6]),(0,[z1,z2,z3,z703,z4,z5,z6])],[],[(0,[z1,z2,z3,z704,z4,z5,z6]),(0,[z61,z1,z64,z2,z3,z5,z6])],[(0,[z52,z67,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z705,z5,z6]),(0,[z1,z2,z3,z4,z5,z328,z6])],[(0,[z1,z2,z3,z4,z619,z5,z6]),(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z159,z1,z2,z26,z3,z5,z6]),(0,[z533,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z706,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z87,z2,z4,z5,z54,z6]),(0,[z1,z2,z187,z112,z4,z5]),(0,[z1,z2,z3,z4,z707,z6]),(0,[z708,z2,z3,z4,z5,z6])],[(0,[z52,z327,z2,z3,z4,z5]),(0,[z1,z168,z127,z2,z3,z4]),(0,[z1,z2,z4,z5,z444,z6]),(0,[z1,z709,z3,z4,z5,z6]),(0,[z1,z710,z2,z3,z4,z6]),(0,[z1,z2,z5,z188,z528,z6])],[(0,[z2,z3,z4,z711,z5,z6]),(0,[z1,z2,z3,z92,z5,z475]),(0,[z1,z2,z4,z5,z264,z217]),(0,[z1,z2,z3,z92,z561,z6]),(0,[z1,z286,z3,z4,z103,z85])],[(0,[z1,z712,z3,z4,z5,z6]),(0,[z52,z108,z2,z3,z5,z6]),(0,[z1,z145,z4,z5,z251,z6]),(0,[z1,z2,z3,z713,z5,z6])],[(0,[z1,z714,z2,z3,z4,z6]),(0,[z52,z2,z75,z3,z5,z6]),(0,[z2,z3,z4,z5,z426,z6]),(0,[z2,z3,z14,z4,z5,z486]),(0,[z715,z1,z2,z3,z4,z6]),(0,[z1,z716,z3,z140,z4,z5]),(0,[z1,z2,z9,z5,z595,z6])],[(0,[z405,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z5,z462,z6]),(0,[z160,z2,z3,z4,z5,z278]),(0,[z48,z2,z3,z4,z717,z6]),(0,[z1,z29,z550,z4,z5,z6]),(0,[z2,z718,z3,z4,z5,z6]),(0,[z1,z262,z3,z4,z409,z5]),(0,[z1,z2,z3,z4,z719,z6]),(0,[z1,z11,z3,z4,z376,z6])],[(0,[z86,z1,z127,z3,z4,z6]),(0,[z86,z202,z2,z3,z5,z6]),(0,[z352,z139,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z720,z6]),(0,[z2,z3,z4,z721,z5,z6]),(0,[z37,z96,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z625]),(0,[z439,z1,z2,z3,z5,z53])],[(0,[z1,z2,z3,z5,z722,z6]),(0,[z1,z3,z4,z5,z723,z6]),(0,[z2,z355,z3,z4,z5,z57]),(0,[z67,z98,z2,z3,z4,z5]),(0,[z1,z58,z386,z3,z5,z6]),(0,[z1,z724,z2,z3,z5,z6])],[(0,[z1,z3,z4,z5,z429,z101]),(0,[z1,z418,z265,z2,z3,z4]),(0,[z1,z2,z725,z4,z5,z6]),(0,[z726,z2,z3,z4,z5,z6]),(0,[z1,z56,z3,z4,z5,z269]),(0,[z1,z2,z305,z5,z10,z6]),(0,[z1,z2,z3,z4,z727,z6])],[(0,[z1,z2,z3,z4,z5,z728]),(0,[z52,z729,z3,z4,z5,z6]),(0,[z52,z2,z3,z4,z103,z85]),(0,[z1,z3,z4,z568,z8,z6]),(0,[z1,z2,z3,z92,z469,z53])],[(0,[z1,z730,z2,z3,z4,z5]),(0,[z2,z3,z323,z14,z4,z6]),(0,[z52,z2,z3,z163,z5,z6]),(0,[z1,z56,z68,z3,z4,z5])],[(0,[z47,z288,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z731]),(0,[z500,z2,z3,z4,z332,z6]),(0,[z49,z3,z4,z5,z6,z153]),(0,[z1,z732,z3,z4,z5,z6])],[(0,[z32,z1,z87,z4,z5,z6]),(0,[z1,z187,z49,z4,z5,z6]),(0,[z268,z3,z4,z642,z5,z6]),(0,[z1,z2,z3,z5,z733,z6]),(0,[z1,z2,z3,z34,z5,z217]),(0,[z165,z482,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z518,z1,z29,z3,z4,z6]),(0,[z1,z734,z2,z3,z4,z5]),(0,[z52,z2,z233,z4,z5,z6]),(0,[z2,z3,z4,z125,z332,z6]),(0,[z48,z244,z3,z4,z62,z6]),(0,[z1,z145,z49,z4,z5,z6]),(0,[z222,z2,z3,z4,z103,z85])],[(0,[z1,z288,z179,z3,z5,z6]),(0,[z1,z3,z4,z5,z735,z6]),(0,[z11,z3,z14,z4,z5,z6]),(0,[z2,z3,z14,z4,z461,z6]),(0,[z1,z29,z3,z112,z4,z5]),(0,[z1,z70,z2,z3,z4,z736])],[(0,[z47,z2,z510,z50,z4,z5]),(0,[z1,z29,z641,z4,z5,z6]),(0,[z737,z49,z3,z4,z5,z6]),(0,[z2,z3,z4,z461,z6,z153])]],
   [[(0,[z1,z87,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z738,z6]),(0,[z1,z2,z44,z4,z376,z12]),(0,[z159,z1,z2,z3,z217,z104])],[(0,[z1,z2,z3,z4,z739,z6]),(0,[z52,z29,z4,z27,z5,z6]),(0,[z52,z243,z2,z3,z4,z5]),(0,[z2,z3,z4,z125,z717,z6])],[(0,[z160,z87,z2,z4,z5,z6]),(0,[z1,z2,z3,z323,z4,z6]),(0,[z52,z99,z29,z4,z5,z6]),(0,[z52,z3,z4,z5,z269,z6]),(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z741,z3,z4,z5,z6]),(0,[z120,z108,z1,z2,z5,z6]),(1,[z1,z742,z4,z5,z6]),(0,[z1,z49,z3,z4,z469,z6]),(1,[z1,z58,z418,z3,z6]),(0,[z1,z3,z21,z5,z295,z6]),(0,[z2,z3,z4,z5,z743,z6]),(0,[z744,z2,z3,z4,z5,z6]),(0,[z745,z2,z3,z4,z5,z6])],[(0,[z86,z168,z38,z3,z4,z5]),(0,[z52,z746,z2,z4,z5,z6]),(0,[z1,z747,z2,z3,z4,z5]),(0,[z120,z1,z494,z2,z4,z5]),(0,[z160,z1,z29,z43,z4,z5]),(0,[z1,z29,z20,z4,z5,z6])],[(0,[z86,z477,z38,z3,z4,z6]),(0,[z52,z352,z2,z3,z5,z6]),(0,[z29,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z748,z6]),(0,[z1,z145,z2,z4,z5,z101]),(0,[z749,z49,z3,z4,z5,z101]),(0,[z1,z3,z4,z5,z750,z6]),(0,[z1,z2,z4,z5,z751,z6])],[(0,[z86,z1,z87,z4,z5,z6]),(0,[z1,z2,z752,z4,z5,z6]),(0,[z32,z753,z3,z4,z5,z6]),(0,[z52,z3,z4,z5,z251,z6]),(0,[z52,z1,z2,z3,z5,z183]),(0,[z754,z29,z3,z4,z5,z6]),(0,[z492,z1,z29,z4,z5,z6]),(0,[z1,z29,z3,z5,z188,z6]),(0,[z1,z29,z81,z4,z5,z6]),(0,[z2,z187,z4,z317,z5,z6]),(0,[z755,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z347,z6])],[(0,[z2,z38,z3,z4,z5,z57]),(0,[z1,z2,z3,z5,z756,z6]),(0,[z1,z757,z3,z4,z5,z6]),(0,[z1,z758,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z436,z6])],[(0,[z52,z2,z3,z4,z5,z217]),(0,[z108,z1,z494,z2,z3,z5]),(0,[z1,z49,z3,z92,z5,z53]),(0,[z150,z1,z30,z3,z4,z6]),(0,[z1,z2,z3,z4,z176,z5]),(0,[z181,z1,z2,z4,z759,z6]),(0,[z1,z2,z3,z376,z347,z6]),(0,[z1,z760,z2,z4,z5,z6])],[(0,[z1,z4,z234,z5,z444,z6]),(0,[z69,z1,z2,z26,z5,z6]),(0,[z404,z3,z4,z5,z532,z6]),(0,[z1,z761,z3,z4,z5,z6])],[(0,[z1,z2,z3,z762,z5,z6]),(0,[z2,z3,z4,z119,z5,z57]),(0,[z763,z29,z3,z4,z5,z6]),(0,[z408,z1,z29,z4,z5,z6]),(0,[z764,z2,z3,z4,z5,z6]),(0,[z765,z2,z3,z4,z5,z6]),(0,[z1,z268,z3,z4,z625,z5]),(0,[z1,z286,z3,z267,z5,z6])],[(0,[z1,z2,z3,z4,z5,z766]),(0,[z52,z3,z5,z116,z6,z53]),(0,[z500,z2,z3,z4,z5,z57]),(0,[z1,z2,z3,z4,z767,z6]),(0,[z1,z2,z3,z4,z5,z768])],[(0,[z87,z2,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z769]),(0,[z52,z194,z2,z3,z5,z6]),(0,[z52,z2,z3,z371,z5,z6]),(0,[z52,z2,z3,z5,z6,z259]),(0,[z95,z2,z20,z4,z5,z6]),(0,[z1,z2,z26,z553,z5,z6]),(0,[z1,z3,z4,z5,z770,z6]),(0,[z1,z4,z5,z189,z771,z6])],[(0,[z1,z3,z4,z5,z772,z6]),(0,[z52,z262,z2,z3,z4,z5]),(0,[z1,z773,z2,z3,z4,z5]),(0,[z2,z3,z4,z125,z5,z57]),(0,[z774,z2,z3,z4,z5,z6]),(0,[z1,z37,z3,z4,z5,z24]),(0,[z775,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z776,z5,z6]),(0,[z1,z64,z2,z3,z4,z561])],[(0,[z1,z37,z3,z4,z5,z25]),(0,[z52,z300,z2,z3,z5,z6]),(0,[z52,z2,z233,z3,z5,z6]),(0,[z2,z3,z4,z125,z6,z354]),(0,[z1,z29,z102,z4,z5,z6]),(0,[z1,z2,z44,z4,z5,z475])],[(0,[z52,z30,z3,z4,z8,z6]),(0,[z52,z268,z3,z4,z5,z6]),(0,[z120,z200,z1,z2,z4,z6]),(0,[z277,z2,z3,z34,z5,z6]),(0,[z1,z2,z26,z556,z5,z6])],[(0,[z52,z244,z3,z4,z5,z6]),(0,[z160,z49,z3,z4,z5,z117]),(0,[z1,z777,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z578,z259]),(0,[z2,z3,z4,z5,z6,z778]),(0,[z1,z2,z44,z4,z5,z779])]],
   [[(0,[z47,z99,z29,z4,z5,z6]),(0,[z52,z2,z3,z267,z5,z6]),(0,[z1,z2,z4,z5,z780,z6]),(0,[z181,z1,z2,z177,z35,z6]),(0,[z1,z781,z2,z3,z4,z5]),(0,[z1,z782,z3,z4,z5,z6])],[(0,[z2,z3,z783,z4,z5,z6]),(0,[z784,z2,z3,z4,z5,z6]),(1,[z181,z245,z2,z4,z6])],[(0,[z1,z2,z3,z785,z5,z6]),(0,[z1,z786,z3,z4,z5,z6]),(0,[z95,z58,z2,z3,z5,z6]),(0,[z787,z2,z3,z4,z5,z6])],[(0,[z1,z38,z3,z4,z5,z486]),(0,[z1,z70,z2,z3,z4,z503]),(0,[z1,z29,z4,z5,z788,z6]),(0,[z1,z789,z2,z3,z4,z5])],[(0,[z518,z1,z2,z130,z3,z6]),(0,[z1,z70,z77,z3,z4,z5]),(0,[z29,z3,z4,z5,z790,z6]),(0,[z1,z37,z29,z4,z5,z12]),(0,[z1,z2,z3,z4,z791,z5]),(0,[z159,z533,z2,z3,z5,z6]),(0,[z1,z2,z3,z267,z103,z6])],[(0,[z48,z2,z142,z3,z4,z6]),(0,[z3,z14,z4,z5,z346,z6]),(0,[z1,z29,z4,z5,z122,z6]),(0,[z2,z3,z4,z5,z217,z433])],[(0,[z1,z3,z4,z5,z792,z6]),(0,[z2,z3,z4,z793,z5,z6])],[(0,[z52,z279,z3,z4,z5,z6]),(0,[z52,z49,z3,z5,z6,z53]),(0,[z1,z29,z124,z4,z5,z6]),(0,[z2,z3,z794,z4,z5,z6]),(0,[z108,z1,z29,z3,z5,z6]),(0,[z1,z2,z3,z795,z5,z6])],[(0,[z1,z2,z4,z5,z796,z6]),(0,[z47,z2,z130,z50,z5,z6]),(0,[z797,z2,z3,z4,z5,z6]),(0,[z1,z226,z3,z4,z5,z101]),(0,[z1,z56,z3,z4,z5,z429])],[(0,[z1,z2,z798,z3,z4,z5]),(0,[z1,z168,z202,z2,z3,z5]),(0,[z120,z1,z2,z4,z453,z5]),(0,[z1,z29,z31,z4,z27,z6]),(0,[z1,z58,z3,z221,z5,z6]),(0,[z2,z3,z4,z799,z5,z6]),(0,[z1,z43,z2,z3,z305,z5]),(0,[z1,z800,z2,z4,z5,z6])],[(0,[z86,z38,z3,z4,z5,z6]),(0,[z1,z3,z4,z801,z5,z6]),(0,[z52,z58,z3,z74,z5,z6]),(0,[z1,z2,z3,z4,z5,z183]),(0,[z3,z14,z4,z5,z269,z6]),(0,[z500,z108,z2,z3,z5,z6]),(0,[z265,z2,z3,z4,z317,z5]),(0,[z2,z3,z4,z5,z802,z6])],[(0,[z1,z168,z198,z2,z4,z5]),(0,[z67,z1,z2,z233,z4,z5]),(0,[z1,z2,z3,z4,z803,z6]),(0,[z1,z2,z804,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z805]),(0,[z1,z2,z3,z4,z806,z5]),(0,[z2,z3,z704,z14,z5,z6]),(0,[z52,z64,z2,z3,z5,z6]),(0,[z145,z49,z14,z4,z5,z6]),(0,[z160,z2,z3,z4,z5,z183]),(0,[z1,z49,z4,z5,z444,z6]),(0,[z95,z29,z3,z4,z5,z6]),(0,[z49,z807,z3,z4,z5,z6]),(0,[z749,z2,z3,z4,z5,z101]),(0,[z181,z245,z1,z2,z4,z6])],[(0,[z2,z100,z3,z4,z5,z57]),(0,[z52,z587,z2,z3,z5,z6]),(0,[z160,z1,z2,z3,z4,z561]),(0,[z1,z29,z3,z4,z5,z101]),(0,[z1,z3,z808,z140,z4,z5]),(0,[z1,z11,z3,z305,z5,z6])],[(0,[z412,z202,z2,z3,z5,z6]),(0,[z52,z288,z3,z4,z5,z6]),(0,[z52,z29,z49,z4,z5,z6]),(0,[z1,z2,z3,z809,z5,z6]),(0,[z1,z810,z2,z4,z5,z6]),(0,[z111,z1,z3,z4,z328,z6]),(0,[z1,z3,z811,z4,z5,z6]),(0,[z159,z181,z1,z29,z4,z6]),(0,[z1,z49,z3,z713,z5,z6]),(0,[z1,z329,z21,z4,z5,z6]),(0,[z1,z2,z44,z305,z4,z5])],[(0,[z181,z52,z2,z26,z5,z6]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z1,z70,z2,z3,z4,z535]),(0,[z1,z2,z3,z92,z5,z53]),(0,[z1,z813,z3,z4,z5,z6])]],
   [[(0,[z1,z37,z127,z3,z4,z6]),(0,[z814,z52,z2,z4,z5,z6]),(0,[z52,z2,z26,z75,z5,z6]),(0,[z184,z2,z3,z5,z6,z117]),(0,[z1,z29,z4,z5,z6,z144]),(0,[z1,z29,z265,z3,z4,z5]),(0,[z1,z815,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z816]),(0,[z817,z2,z3,z4,z5,z6])],[(0,[z1,z29,z147,z4,z5,z6]),(0,[z29,z3,z14,z4,z5,z183]),(0,[z1,z2,z3,z818,z4,z5]),(0,[z1,z2,z3,z92,z561,z53])],[(0,[z533,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z819]),(0,[z150,z3,z4,z17,z5,z6]),(0,[z1,z3,z305,z5,z429,z6])],[(0,[z181,z1,z279,z4,z5,z6]),(0,[z1,z279,z4,z27,z5,z6]),(0,[z1,z3,z21,z112,z4,z5]),(0,[z1,z482,z233,z4,z5,z6])],[(0,[z1,z2,z3,z4,z820,z6]),(0,[z2,z355,z50,z4,z5,z6]),(0,[z392,z1,z29,z4,z5,z6]),(0,[z52,z821,z3,z4,z5,z6]),(0,[z2,z3,z809,z88,z5,z6]),(0,[z29,z3,z4,z5,z190,z6]),(0,[z324,z1,z29,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z728]),(0,[z1,z37,z3,z248,z4,z5])],[(0,[z47,z52,z29,z4,z5,z6]),(0,[z1,z822,z2,z3,z4,z5]),(0,[z69,z1,z268,z3,z4,z6]),(0,[z1,z2,z3,z103,z430,z85])],[(0,[z1,z179,z49,z3,z5,z6]),(0,[z1,z29,z522,z4,z5,z6]),(0,[z675,z1,z29,z4,z5,z6]),(0,[z823,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z26,z3,z6]),(0,[z1,z824,z3,z4,z5,z6]),(0,[z825,z1,z2,z3,z5,z6]),(0,[z1,z2,z356,z34,z5,z6])],[(0,[z86,z48,z30,z3,z4,z6]),(0,[z48,z599,z2,z3,z4,z6]),(0,[z135,z826,z2,z3,z5,z6]),(0,[z52,z299,z3,z4,z5,z6]),(0,[z1,z3,z827,z4,z5,z6]),(0,[z1,z3,z4,z5,z828,z6]),(0,[z181,z1,z2,z589,z4,z6]),(0,[z245,z243,z2,z3,z4,z5]),(0,[z829,z2,z3,z4,z5,z6]),(0,[z1,z2,z830,z4,z5,z6])],[(0,[z1,z49,z3,z4,z5,z6]),(0,[z1,z2,z831,z4,z5,z6]),(0,[z1,z2,z3,z832,z5,z6]),(0,[z52,z58,z455,z3,z5,z6]),(0,[z1,z833,z2,z3,z4,z5]),(0,[z1,z58,z187,z4,z5,z6]),(0,[z1,z2,z44,z305,z5,z12])],[(0,[z69,z52,z2,z3,z4,z6]),(0,[z52,z2,z3,z336,z5,z6]),(0,[z1,z404,z3,z4,z5,z6]),(0,[z1,z20,z140,z4,z5,z6])],[(0,[z1,z2,z3,z4,z834,z6]),(0,[z1,z29,z84,z4,z5,z6]),(0,[z181,z1,z2,z76,z4,z6]),(0,[z1,z11,z3,z5,z347,z6])],[(0,[z1,z127,z49,z3,z4,z6]),(0,[z1,z288,z130,z3,z5,z6]),(0,[z1,z29,z600,z4,z5,z6]),(0,[z1,z3,z835,z4,z5,z6])],[(0,[z1,z2,z3,z836,z5,z6]),(0,[z1,z29,z672,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z461]),(0,[z1,z2,z26,z15,z5,z6]),(0,[z1,z837,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z490])],[(0,[z52,z415,z2,z3,z4,z5]),(0,[z1,z49,z3,z323,z4,z6]),(0,[z2,z3,z4,z5,z6,z153]),(0,[z52,z2,z463,z3,z5,z6]),(0,[z52,z1,z2,z3,z561,z6]),(0,[z1,z29,z811,z4,z5,z6]),(1,[z1,z29,z4,z461,z6]),(0,[z29,z96,z3,z4,z5,z6]),(0,[z1,z2,z44,z4,z5,z12]),(0,[z1,z2,z4,z5,z838,z6]),(0,[z1,z482,z4,z5,z280,z6])],[(0,[z47,z2,z179,z50,z5,z6]),(0,[z159,z52,z2,z31,z3,z6]),(0,[z419,z1,z29,z4,z5,z6])],[(0,[z1,z37,z87,z4,z5,z6]),(0,[z52,z2,z3,z5,z6,z53]),(0,[z52,z135,z49,z3,z5,z6]),(0,[z244,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z839]),(0,[z1,z3,z4,z5,z486,z269]),(0,[z840,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z841])]],
   [[(0,[z1,z842,z2,z3,z4,z5]),(0,[z32,z1,z127,z3,z4,z6]),(0,[z1,z477,z2,z3,z4,z6]),(0,[z52,z2,z4,z5,z843,z6]),(0,[z1,z29,z3,z267,z5,z6]),(0,[z1,z2,z20,z112,z4,z5])],[(0,[z1,z198,z327,z2,z4,z5]),(0,[z52,z64,z56,z2,z3,z5]),(0,[z52,z2,z356,z4,z5,z6]),(0,[z2,z3,z14,z4,z844,z6]),(0,[z2,z76,z3,z14,z5,z6]),(0,[z1,z2,z3,z845,z5,z6]),(0,[z1,z2,z3,z4,z5,z846]),(0,[z847,z2,z3,z4,z5,z6]),(0,[z1,z30,z254,z3,z4,z8])],[(0,[z1,z84,z49,z4,z5,z6]),(0,[z1,z49,z3,z4,z176,z5]),(0,[z159,z1,z58,z30,z3,z6]),(0,[z1,z3,z4,z5,z18,z428]),(0,[z194,z2,z3,z5,z235,z6])],[(0,[z1,z299,z4,z27,z5,z6]),(0,[z3,z4,z5,z429,z6,z153]),(0,[z2,z3,z848,z305,z5,z6])],[(0,[z1,z2,z4,z5,z849,z6]),(0,[z47,z2,z3,z4,z5,z57]),(0,[z52,z588,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z850,z6])],[(0,[z1,z29,z13,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z313,z52,z2,z3,z5,z6]),(0,[z52,z2,z3,z292,z5,z6]),(0,[z52,z329,z2,z4,z5,z6]),(0,[z52,z137,z2,z3,z4,z5]),(0,[z1,z852,z2,z3,z4,z6]),(0,[z1,z3,z4,z453,z234,z5]),(0,[z181,z245,z2,z3,z4,z6]),(0,[z1,z43,z2,z4,z5,z10]),(1,[z1,z2,z44,z305,z5]),(0,[z1,z2,z44,z5,z347,z12])],[(0,[z52,z60,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z853]),(0,[z854,z52,z2,z3,z4,z6]),(0,[z1,z855,z2,z3,z4,z6]),(0,[z1,z29,z494,z3,z4,z5]),(0,[z1,z29,z3,z42,z34,z6]),(0,[z1,z29,z827,z4,z5,z6]),(0,[z1,z233,z49,z4,z5,z6]),(0,[z1,z49,z3,z5,z430,z6]),(0,[z1,z856,z3,z4,z5,z6]),(0,[z1,z2,z75,z5,z118,z6]),(0,[z1,z3,z4,z5,z857,z6])],[(0,[z1,z2,z3,z4,z858,z6]),(0,[z1,z3,z4,z5,z859,z6])],[(0,[z1,z2,z3,z4,z860,z5]),(0,[z52,z63,z2,z3,z5,z6]),(0,[z1,z56,z2,z4,z5,z293])],[(1,[z52,z482,z3,z5,z6]),(0,[z1,z861,z3,z4,z5,z6]),(1,[z2,z3,z4,z717,z6]),(0,[z165,z29,z3,z4,z5,z6]),(0,[z49,z3,z4,z5,z862,z101]),(0,[z1,z863,z2,z3,z4,z5])],[(0,[z1,z168,z352,z2,z3,z5]),(0,[z1,z864,z3,z4,z5,z6]),(0,[z181,z29,z14,z4,z5,z6]),(0,[z1,z2,z3,z4,z255,z6]),(0,[z2,z3,z4,z5,z6,z865])],[(0,[z1,z477,z352,z2,z3,z6]),(0,[z29,z3,z4,z5,z235,z6]),(0,[z1,z2,z3,z4,z5,z866]),(0,[z1,z3,z5,z347,z429,z6])],[(0,[z2,z355,z333,z4,z5,z6]),(0,[z49,z3,z4,z867,z5,z6]),(0,[z2,z3,z5,z177,z743,z6]),(0,[z1,z396,z3,z4,z5,z217]),(0,[z1,z2,z868,z4,z5,z6])],[(0,[z1,z202,z3,z5,z18,z6]),(0,[z29,z26,z14,z4,z5,z6])],[(0,[z1,z869,z2,z3,z5,z6]),(0,[z47,z337,z50,z4,z5,z6]),(0,[z52,z58,z3,z17,z5,z6]),(0,[z1,z870,z3,z4,z5,z6]),(0,[z2,z3,z112,z4,z317,z5]),(0,[z1,z418,z2,z20,z4,z6]),(0,[z159,z1,z3,z136,z104,z6])],[(0,[z52,z471,z2,z3,z5,z6]),(0,[z1,z29,z262,z3,z4,z5]),(0,[z1,z37,z3,z4,z5,z161]),(0,[z871,z2,z3,z4,z5,z6]),(0,[z872,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z873,z6]),(0,[z1,z2,z3,z4,z733,z6]),(0,[z2,z84,z4,z5,z6,z314])]],
   [[(0,[z52,z3,z4,z5,z346,z6]),(0,[z1,z2,z874,z3,z4,z5]),(0,[z1,z3,z546,z4,z5,z486]),(0,[z1,z243,z3,z4,z5,z410])],[(0,[z1,z2,z875,z3,z5,z6]),(0,[z52,z2,z3,z282,z5,z6]),(0,[z1,z2,z3,z5,z876,z6]),(0,[z52,z2,z3,z473,z5,z6]),(0,[z29,z43,z14,z4,z5,z6]),(0,[z1,z29,z175,z4,z5,z6]),(0,[z1,z877,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z878]),(0,[z52,z7,z2,z4,z5,z6]),(0,[z120,z1,z2,z5,z65,z6]),(0,[z879,z2,z3,z4,z5,z6]),(0,[z1,z37,z3,z4,z460,z5]),(0,[z1,z2,z3,z4,z880,z6]),(0,[z881,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z561,z6]),(0,[z1,z286,z4,z5,z189,z6])],[(0,[z1,z882,z2,z4,z5,z6]),(0,[z230,z29,z3,z4,z5,z6]),(0,[z1,z70,z49,z3,z4,z71])],[(0,[z52,z3,z4,z883,z5,z6]),(0,[z2,z3,z4,z5,z54,z640]),(0,[z1,z29,z4,z207,z5,z6]),(0,[z1,z884,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z885,z6]),(0,[z222,z3,z4,z5,z346,z6]),(0,[z1,z2,z3,z4,z71,z736])],[(0,[z1,z2,z3,z4,z886,z6]),(0,[z52,z2,z3,z5,z6,z475]),(0,[z412,z3,z4,z119,z5,z6]),(0,[z2,z887,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z183]),(0,[z2,z888,z3,z4,z5,z6]),(0,[z1,z49,z696,z4,z5,z6]),(0,[z1,z2,z4,z5,z10,z144])],[(0,[z1,z889,z3,z4,z5,z6]),(0,[z2,z3,z14,z5,z188,z6]),(0,[z1,z29,z3,z4,z5,z57]),(0,[z1,z2,z3,z5,z890,z6])],[(0,[z1,z891,z3,z4,z5,z6]),(0,[z1,z892,z2,z3,z4,z5]),(0,[z1,z2,z4,z893,z5,z6]),(0,[z108,z1,z2,z5,z444,z6]),(0,[z1,z2,z3,z4,z894,z6]),(0,[z150,z7,z2,z4,z5,z6]),(0,[z165,z3,z4,z5,z116,z6])],[(0,[z2,z130,z3,z14,z5,z6]),(1,[z52,z29,z26,z5,z6]),(0,[z1,z895,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z896,z6]),(1,[z1,z2,z3,z733,z6]),(0,[z897,z2,z3,z267,z5,z6])],[(0,[z1,z29,z87,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z898]),(0,[z52,z2,z4,z5,z189,z6]),(0,[z67,z68,z3,z4,z5,z54]),(0,[z49,z3,z4,z5,z6,z578]),(0,[z95,z2,z3,z112,z4,z5]),(0,[z2,z3,z4,z5,z899,z6]),(0,[z1,z716,z2,z3,z4,z5]),(0,[z1,z2,z4,z561,z280,z6])],[(0,[z52,z2,z3,z484,z5,z6]),(0,[z52,z2,z4,z5,z280,z6]),(0,[z471,z184,z2,z3,z5,z6]),(0,[z881,z2,z3,z5,z347,z6])],[(0,[z52,z64,z2,z3,z5,z53]),(0,[z2,z3,z452,z4,z5,z183]),(0,[z1,z29,z547,z4,z5,z6]),(0,[z1,z900,z3,z4,z5,z6]),(0,[z1,z901,z3,z4,z5,z6])],[(0,[z518,z1,z337,z3,z4,z6]),(0,[z902,z1,z2,z3,z4,z6]),(0,[z1,z903,z2,z3,z4,z6]),(0,[z108,z48,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z904,z6]),(0,[z1,z2,z3,z905,z5,z6]),(0,[z2,z3,z4,z5,z906,z6]),(0,[z2,z3,z4,z5,z6,z907]),(0,[z181,z1,z2,z4,z122,z6]),(0,[z1,z908,z3,z4,z5,z6]),(0,[z2,z3,z4,z909,z5,z6])],[(0,[z1,z2,z910,z3,z5,z6]),(0,[z48,z184,z2,z3,z5,z6]),(0,[z1,z742,z3,z4,z5,z6]),(0,[z533,z49,z3,z4,z5,z6]),(0,[z911,z2,z3,z4,z5,z6]),(0,[z222,z2,z4,z5,z189,z6])],[(0,[z2,z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z912,z4,z5]),(0,[z1,z2,z3,z5,z430,z6])],[(0,[z1,z202,z477,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z913]),(0,[z1,z2,z3,z4,z914,z6])]],
   [[(0,[z1,z2,z130,z3,z323,z6]),(0,[z52,z29,z271,z4,z5,z6]),(0,[z2,z20,z14,z4,z5,z6]),(0,[z1,z2,z4,z5,z915,z6]),(1,[z159,z1,z2,z3,z217]),(0,[z916,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z917,z5,z6])],[(0,[z1,z202,z49,z3,z5,z6]),(0,[z160,z47,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z918]),(0,[z2,z919,z3,z4,z5,z6]),(0,[z1,z920,z3,z4,z5,z6])],[(0,[z2,z100,z4,z5,z306,z6]),(0,[z2,z387,z3,z4,z5,z57]),(0,[z1,z3,z4,z568,z5,z486]),(0,[z1,z2,z544,z4,z5,z12]),(0,[z1,z921,z3,z4,z5,z6]),(0,[z181,z1,z115,z4,z5,z6])],[(0,[z86,z198,z38,z4,z5,z6]),(0,[z1,z29,z477,z3,z4,z6]),(0,[z52,z518,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z922,z6]),(0,[z181,z52,z2,z4,z35,z6]),(0,[z160,z2,z3,z4,z5,z287]),(0,[z1,z2,z9,z688,z5,z6]),(0,[z1,z2,z4,z5,z349,z12]),(0,[z1,z58,z418,z3,z4,z6])],[(0,[z49,z3,z14,z4,z5,z57]),(0,[z1,z2,z3,z5,z923,z6]),(0,[z211,z29,z3,z4,z5,z6]),(0,[z1,z29,z4,z246,z5,z6]),(0,[z1,z2,z924,z4,z5,z6]),(0,[z1,z2,z925,z3,z5,z6]),(0,[z1,z2,z84,z4,z71,z6])],[(0,[z159,z1,z29,z26,z5,z6]),(0,[z1,z29,z4,z5,z118,z6]),(0,[z1,z29,z649,z4,z5,z6])],[(0,[z52,z2,z3,z4,z376,z6]),(0,[z2,z3,z4,z926,z5,z6]),(0,[z49,z3,z4,z5,z532,z6]),(0,[z927,z2,z3,z4,z5,z6])],[(0,[z2,z753,z3,z4,z5,z6]),(0,[z127,z2,z3,z14,z4,z6]),(0,[z518,z2,z3,z14,z4,z6]),(0,[z52,z135,z3,z21,z5,z6]),(0,[z52,z68,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z928]),(0,[z929,z1,z3,z4,z5,z6]),(0,[z1,z58,z3,z331,z5,z6])],[(0,[z1,z930,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z453,z5]),(0,[z1,z3,z931,z4,z5,z6]),(0,[z1,z2,z3,z4,z932,z5])],[(0,[z67,z2,z3,z4,z5,z933]),(0,[z1,z49,z3,z4,z5,z839]),(0,[z1,z2,z3,z4,z5,z934]),(0,[z1,z299,z75,z9,z5,z6])],[(0,[z159,z52,z2,z3,z103,z6]),(0,[z1,z2,z4,z5,z528,z6]),(0,[z1,z58,z3,z4,z5,z486]),(0,[z935,z2,z3,z4,z5,z6]),(0,[z936,z2,z3,z4,z5,z6]),(0,[z1,z2,z44,z4,z461,z6]),(0,[z97,z2,z3,z4,z376,z6])],[(0,[z52,z2,z3,z549,z5,z6]),(1,[z2,z937,z4,z5,z6]),(0,[z1,z29,z3,z4,z103,z85]),(0,[z29,z139,z3,z4,z5,z6])],[(0,[z29,z14,z4,z5,z6,z12]),(0,[z1,z49,z4,z5,z506,z6]),(0,[z1,z938,z2,z3,z4,z5]),(0,[z1,z2,z26,z625,z5,z6]),(0,[z159,z1,z2,z356,z4,z6])],[(0,[z52,z2,z3,z4,z469,z6]),(0,[z2,z3,z14,z4,z5,z101]),(0,[z1,z939,z3,z4,z5,z6]),(0,[z718,z49,z3,z4,z5,z6]),(0,[z1,z194,z3,z17,z5,z6])],[(0,[z258,z2,z3,z4,z5,z6]),(0,[z1,z2,z940,z4,z5,z6]),(0,[z1,z29,z541,z4,z5,z6]),(0,[z215,z29,z3,z4,z5,z6]),(0,[z1,z262,z268,z3,z4,z5])]],
   [[(0,[z159,z52,z2,z3,z34,z6]),(0,[z159,z2,z3,z14,z104,z6]),(0,[z1,z29,z233,z4,z5,z6]),(1,[z1,z194,z30,z3,z6]),(0,[z941,z1,z2,z4,z5,z6]),(0,[z1,z286,z3,z4,z103,z5])],[(0,[z47,z2,z50,z4,z5,z6]),(0,[z52,z337,z3,z4,z5,z6]),(0,[z826,z2,z3,z4,z5,z6]),(0,[z1,z942,z3,z4,z5,z6]),(0,[z943,z2,z3,z4,z5,z6])],[(0,[z52,z2,z3,z555,z5,z6]),(0,[z1,z29,z676,z4,z5,z6]),(0,[z1,z29,z289,z4,z5,z6]),(0,[z1,z49,z3,z4,z858,z6]),(0,[z1,z3,z4,z17,z5,z486])],[(0,[z1,z29,z49,z4,z5,z486]),(0,[z1,z29,z43,z4,z5,z161]),(0,[z1,z29,z2,z305,z5,z6]),(0,[z49,z3,z4,z5,z433,z6]),(0,[z1,z84,z4,z5,z346,z6])],[(0,[z1,z87,z477,z2,z4,z6]),(0,[z1,z179,z337,z3,z5,z6]),(0,[z67,z184,z2,z3,z5,z54]),(0,[z1,z2,z3,z4,z103,z562]),(0,[z1,z56,z3,z4,z5,z944]),(0,[z97,z56,z2,z3,z4,z5])],[(0,[z1,z945,z3,z4,z5,z6]),(0,[z184,z2,z3,z14,z5,z6]),(0,[z2,z3,z4,z484,z62,z6]),(0,[z160,z96,z2,z3,z4,z5]),(0,[z1,z11,z3,z4,z5,z6]),(0,[z339,z186,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z255,z6]),(0,[z1,z946,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z947,z5])],[(0,[z1,z49,z574,z4,z5,z6]),(0,[z1,z2,z179,z3,z323,z6]),(0,[z1,z243,z49,z3,z4,z5]),(1,[z159,z1,z2,z356,z6]),(0,[z1,z396,z356,z4,z5,z6])],[(0,[z2,z3,z4,z5,z948,z6]),(0,[z181,z48,z1,z29,z4,z6]),(0,[z1,z2,z3,z92,z4,z561])],[(0,[z146,z236,z3,z4,z5,z6])],[(0,[z32,z2,z3,z4,z5,z57]),(0,[z1,z2,z3,z949,z5,z6]),(0,[z1,z2,z3,z42,z624,z6]),(0,[z950,z2,z3,z4,z5,z6])],[(0,[z1,z2,z951,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z217]),(0,[z1,z2,z4,z461,z10,z6]),(0,[z159,z1,z2,z3,z217,z6]),(0,[z159,z1,z2,z3,z92,z103])],[(0,[z1,z2,z3,z4,z952,z5]),(0,[z1,z2,z3,z953,z5,z6]),(0,[z1,z954,z3,z4,z5,z6]),(0,[z268,z3,z14,z4,z5,z6]),(0,[z2,z3,z4,z5,z862,z101]),(0,[z1,z2,z3,z92,z201,z5]),(0,[z222,z2,z3,z4,z103,z5])],[(0,[z1,z329,z38,z4,z5,z6]),(0,[z1,z29,z282,z4,z5,z6]),(0,[z1,z955,z3,z4,z5,z6]),(0,[z52,z2,z3,z570,z5,z6]),(1,[z150,z30,z3,z4,z6]),(0,[z222,z70,z2,z3,z4,z5])],[(0,[z1,z956,z2,z3,z4,z5]),(0,[z29,z3,z4,z317,z5,z6]),(0,[z1,z49,z3,z4,z561,z6]),(0,[z1,z957,z3,z4,z5,z6])],[(0,[z52,z2,z3,z5,z6,z512]),(0,[z1,z958,z3,z4,z5,z6]),(0,[z1,z29,z3,z5,z6,z259]),(0,[z1,z3,z4,z409,z5,z6]),(0,[z2,z3,z4,z867,z5,z6]),(0,[z159,z1,z2,z3,z221,z6]),(0,[z181,z1,z2,z232,z4,z6])],[(0,[z52,z443,z2,z3,z5,z6]),(0,[z52,z29,z3,z88,z5,z6]),(0,[z2,z3,z14,z4,z5,z959]),(0,[z1,z58,z187,z74,z5,z6]),(0,[z1,z2,z4,z5,z264,z6])]],
   [[(0,[z160,z52,z2,z3,z5,z53]),(0,[z2,z3,z4,z5,z960,z6]),(0,[z1,z2,z3,z5,z961,z6]),(0,[z2,z4,z5,z189,z6,z314])],[(0,[z1,z3,z962,z4,z5,z6]),(0,[z52,z2,z3,z580,z5,z6]),(0,[z52,z64,z2,z3,z5,z287]),(0,[z29,z3,z4,z5,z6,z314]),(0,[z1,z262,z49,z3,z4,z5]),(0,[z150,z49,z3,z4,z5,z6]),(0,[z963,z2,z3,z4,z5,z6])],[(0,[z1,z168,z2,z3,z4,z5]),(0,[z1,z29,z627,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z964]),(0,[z1,z265,z49,z3,z4,z5]),(0,[z2,z3,z4,z965,z5,z6]),(0,[z966,z2,z3,z4,z5,z6]),(0,[z2,z75,z639,z9,z5,z6]),(0,[z2,z3,z4,z376,z6,z153])],[(0,[z415,z2,z3,z14,z4,z5]),(0,[z52,z184,z2,z3,z5,z6]),(0,[z29,z9,z14,z4,z5,z6]),(0,[z1,z29,z193,z4,z5,z6]),(0,[z1,z29,z26,z9,z5,z6]),(0,[z967,z2,z3,z4,z5,z6])],[(0,[z1,z968,z2,z3,z4,z5]),(0,[z1,z2,z969,z4,z5,z6]),(0,[z181,z1,z4,z410,z35,z6]),(0,[z1,z970,z4,z5,z280,z6]),(0,[z971,z2,z3,z4,z5,z6])],[(0,[z181,z1,z2,z4,z199,z6]),(0,[z1,z972,z3,z4,z5,z6]),(0,[z973,z3,z14,z4,z5,z6]),(0,[z67,z2,z3,z4,z5,z54]),(0,[z1,z2,z9,z4,z625,z5]),(0,[z1,z3,z974,z4,z5,z6]),(0,[z159,z1,z2,z3,z5,z217])],[(0,[z265,z2,z3,z14,z4,z5]),(0,[z30,z3,z14,z4,z8,z6]),(0,[z1,z49,z3,z4,z5,z975]),(0,[z1,z56,z3,z4,z5,z486]),(0,[z1,z2,z3,z4,z976,z6])],[(0,[z47,z29,z4,z125,z5,z6]),(0,[z2,z3,z5,z6,z977,z53]),(0,[z2,z3,z14,z42,z34,z6]),(0,[z1,z29,z3,z4,z376,z6]),(0,[z1,z2,z3,z5,z978,z6]),(0,[z1,z3,z4,z5,z979,z6])],[(0,[z1,z202,z127,z2,z3,z6]),(0,[z1,z2,z510,z3,z4,z5]),(0,[z2,z100,z937,z4,z5,z6]),(0,[z52,z2,z4,z5,z444,z6]),(0,[z980,z2,z3,z4,z5,z6]),(0,[z1,z981,z2,z3,z4,z6]),(0,[z95,z265,z2,z3,z4,z5]),(0,[z150,z30,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z260,z410]),(0,[z982,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z983,z5,z6])],[(0,[z47,z2,z323,z50,z4,z6]),(0,[z29,z14,z4,z27,z5,z6]),(0,[z200,z2,z3,z4,z125,z6]),(0,[z1,z984,z2,z3,z5,z6])],[(0,[z127,z270,z2,z3,z4,z6]),(0,[z1,z2,z5,z65,z444,z6]),(0,[z69,z1,z49,z3,z4,z6]),(0,[z1,z761,z4,z5,z264,z6])],[(0,[z1,z2,z3,z4,z985,z6]),(0,[z1,z29,z304,z4,z5,z6]),(0,[z52,z139,z2,z3,z5,z6]),(0,[z2,z3,z848,z4,z5,z6]),(0,[z1,z2,z3,z5,z986,z6]),(0,[z1,z2,z987,z4,z5,z6]),(0,[z1,z29,z305,z5,z6,z12]),(0,[z1,z988,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z989,z6])],[(0,[z99,z2,z937,z4,z5,z6]),(0,[z99,z590,z2,z4,z5,z6]),(0,[z52,z64,z2,z3,z5,z209]),(0,[z1,z2,z3,z990,z4,z6]),(0,[z1,z991,z3,z4,z5,z6]),(0,[z1,z29,z4,z5,z306,z6]),(0,[z277,z29,z3,z4,z5,z6]),(0,[z1,z418,z2,z187,z4,z6])],[(0,[z1,z29,z127,z3,z4,z6]),(0,[z1,z992,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z403,z6]),(0,[z418,z2,z3,z14,z4,z6]),(0,[z286,z3,z14,z4,z5,z6]),(0,[z48,z244,z2,z3,z4,z6]),(0,[z2,z3,z993,z4,z5,z6]),(0,[z1,z286,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z994,z6]),(0,[z1,z2,z3,z34,z476,z6])],[(0,[z1,z2,z3,z4,z5,z995]),(0,[z1,z734,z60,z3,z4,z5]),(0,[z52,z58,z3,z5,z18,z6]),(0,[z194,z2,z3,z14,z5,z6]),(0,[z56,z3,z14,z4,z5,z18]),(0,[z1,z30,z4,z528,z8,z6]),(0,[z1,z2,z3,z4,z71,z693]),(1,[z1,z2,z3,z4,z736])],[(0,[z198,z2,z14,z4,z5,z6]),(0,[z52,z2,z3,z305,z5,z6]),(0,[z1,z3,z4,z5,z996,z6]),(0,[z1,z2,z3,z4,z625,z5]),(0,[z1,z997,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z5,z998])]],
   [[(0,[z1,z198,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z999,z6]),(0,[z1,z29,z463,z4,z5,z6]),(0,[z1000,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z779]),(0,[z2,z3,z5,z347,z1001,z6])],[(0,[z1,z2,z1002,z4,z5,z6]),(0,[z1,z2,z1003,z4,z5,z6])],[(0,[z99,z1,z288,z4,z5,z6]),(0,[z1,z3,z4,z5,z1004,z6]),(0,[z52,z2,z663,z3,z5,z6]),(0,[z2,z3,z34,z5,z1005,z6]),(0,[z1,z2,z3,z5,z65,z6]),(0,[z2,z3,z14,z4,z1006,z6]),(0,[z150,z91,z2,z3,z4,z6]),(0,[z2,z3,z1007,z4,z5,z6]),(0,[z1,z3,z4,z5,z1008,z6]),(0,[z1,z2,z4,z5,z10,z363])],[(0,[z1,z2,z3,z5,z1009,z6]),(0,[z99,z279,z100,z4,z5,z6]),(0,[z52,z2,z26,z427,z5,z6]),(0,[z1,z49,z4,z5,z534,z6]),(0,[z97,z2,z3,z305,z5,z6]),(0,[z1,z3,z4,z5,z136,z217])],[(0,[z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z1010,z4,z5,z6]),(0,[z2,z3,z4,z125,z499,z6]),(0,[z518,z1,z415,z2,z3,z4]),(0,[z52,z145,z49,z4,z5,z6]),(0,[z1,z49,z3,z4,z453,z5]),(0,[z58,z3,z317,z74,z5,z6]),(1,[z1,z2,z3,z92,z561]),(0,[z1,z482,z3,z4,z469,z6])],[(0,[z1,z1011,z2,z3,z4,z5]),(0,[z1,z892,z60,z3,z4,z5]),(0,[z52,z2,z3,z5,z595,z6]),(0,[z441,z3,z14,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z934]),(0,[z1012,z2,z3,z4,z5,z6]),(0,[z2,z3,z1013,z4,z5,z6]),(0,[z165,z2,z233,z4,z5,z6])],[(0,[z1,z494,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z933]),(0,[z1,z145,z2,z305,z5,z6]),(0,[z1,z49,z4,z5,z528,z6]),(0,[z1,z1014,z3,z4,z5,z6]),(0,[z1,z2,z44,z3,z4,z461]),(0,[z159,z1,z2,z356,z104,z6])],[(0,[z52,z87,z2,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z57]),(0,[z49,z3,z4,z642,z5,z6]),(0,[z1,z2,z3,z4,z5,z779]),(0,[z1,z2,z3,z4,z736,z6])],[(0,[z1,z2,z3,z4,z1015,z6]),(0,[z222,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1016,z6])],[(0,[z150,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z323,z4,z6]),(0,[z2,z3,z4,z5,z532,z6]),(0,[z52,z2,z3,z469,z6,z53]),(0,[z29,z1017,z3,z4,z5,z6]),(0,[z1018,z2,z3,z4,z5,z6]),(0,[z1,z2,z76,z3,z5,z6]),(0,[z1019,z2,z3,z4,z5,z6]),(0,[z1,z2,z84,z267,z5,z6])],[(0,[z52,z239,z2,z3,z5,z6]),(0,[z258,z49,z3,z4,z5,z6])],[(0,[z1,z2,z1020,z3,z5,z6]),(0,[z1,z1021,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1022,z6]),(0,[z1,z2,z1023,z4,z5,z6]),(0,[z1,z3,z4,z5,z1024,z6]),(1,[z1,z2,z26,z625,z5]),(0,[z159,z1,z2,z240,z3,z6]),(0,[z1,z2,z3,z305,z461,z6])],[(0,[z47,z49,z50,z4,z5,z6]),(0,[z52,z2,z3,z5,z347,z6]),(0,[z2,z3,z4,z453,z125,z5]),(0,[z1,z3,z4,z1025,z5,z6]),(0,[z1017,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z112,z4,z73]),(0,[z1,z2,z3,z4,z1026,z5]),(0,[z69,z1,z262,z2,z3,z4]),(0,[z1,z44,z4,z5,z429,z12]),(0,[z1,z2,z1027,z3,z4,z5])],[(0,[z1,z87,z127,z2,z4,z6]),(1,[z1,z29,z4,z5,z101]),(0,[z1,z9,z811,z4,z5,z6]),(0,[z1,z2,z26,z625,z15,z5])],[(0,[z1,z2,z3,z4,z5,z975]),(0,[z279,z3,z14,z4,z5,z6]),(0,[z52,z29,z3,z14,z5,z6]),(0,[z52,z2,z3,z4,z176,z5]),(0,[z1,z1028,z2,z3,z4,z5]),(0,[z2,z4,z5,z264,z433,z6]),(0,[z1,z70,z286,z3,z4,z5])],[(0,[z47,z2,z937,z4,z5,z6]),(0,[z2,z100,z4,z5,z6,z394]),(0,[z1,z1029,z3,z4,z5,z6]),(0,[z181,z1,z29,z4,z5,z6]),(0,[z1030,z1,z29,z3,z4,z6])]],
   [[(0,[z2,z179,z639,z3,z5,z6]),(0,[z120,z48,z1,z2,z4,z6]),(0,[z1,z29,z43,z4,z5,z10]),(0,[z1,z254,z49,z3,z4,z5]),(0,[z97,z2,z3,z5,z347,z6])],[(0,[z1,z2,z130,z3,z5,z6]),(0,[z1,z3,z1031,z4,z5,z6]),(0,[z1,z2,z3,z4,z1032,z5]),(0,[z52,z2,z639,z3,z5,z6]),(0,[z1033,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1034]),(0,[z1,z1035,z3,z4,z5,z6])],[(0,[z2,z510,z3,z14,z4,z5]),(0,[z1,z2,z1036,z3,z4,z5]),(0,[z2,z3,z14,z4,z5,z1037]),(0,[z67,z2,z3,z4,z5,z578]),(0,[z1,z2,z3,z4,z5,z1038]),(0,[z1,z2,z3,z92,z331,z5]),(0,[z1,z262,z2,z3,z4,z255])],[(0,[z52,z773,z2,z3,z4,z5]),(0,[z52,z37,z3,z4,z5,z24]),(0,[z1039,z1,z2,z3,z5,z6]),(0,[z159,z1,z2,z3,z351,z6]),(0,[z1,z418,z2,z3,z4,z6]),(0,[z150,z2,z3,z4,z176,z5]),(0,[z1040,z194,z2,z3,z5,z6])],[(0,[z61,z1,z2,z3,z5,z183]),(0,[z243,z2,z3,z14,z4,z5]),(0,[z1,z244,z494,z3,z4,z5]),(0,[z181,z1,z29,z42,z4,z6]),(0,[z1,z29,z5,z347,z6,z12]),(0,[z1,z29,z356,z4,z5,z6]),(0,[z1,z1041,z2,z3,z4,z5]),(0,[z1,z3,z4,z461,z429,z6]),(0,[z533,z2,z4,z5,z264,z6]),(0,[z1,z4,z5,z189,z346,z6])],[(0,[z47,z1,z288,z4,z5,z6]),(0,[z171,z2,z447,z4,z5,z6]),(0,[z159,z181,z52,z2,z3,z6]),(0,[z2,z3,z4,z5,z57,z426]),(0,[z1,z29,z544,z4,z5,z6]),(0,[z1,z29,z483,z4,z5,z6]),(0,[z1,z1042,z2,z3,z4,z5]),(0,[z69,z1,z2,z9,z4,z6]),(0,[z181,z1,z2,z4,z260,z35]),(0,[z1,z11,z44,z4,z5,z12])],[(0,[z52,z2,z3,z611,z5,z6]),(0,[z1,z1043,z3,z4,z5,z6]),(0,[z1,z1044,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z293]),(0,[z1,z2,z3,z1045,z5,z6]),(0,[z2,z3,z4,z5,z1046,z6])],[(0,[z1,z2,z3,z4,z5,z1047]),(0,[z1,z29,z1048,z3,z4,z5]),(0,[z2,z3,z4,z1049,z5,z6]),(0,[z1,z49,z3,z4,z5,z1050])],[(0,[z2,z14,z4,z1051,z5,z6]),(0,[z2,z3,z4,z5,z1052,z6]),(0,[z43,z2,z14,z4,z5,z10]),(0,[z48,z320,z2,z3,z4,z6]),(0,[z120,z1,z4,z234,z5,z6]),(0,[z1,z3,z4,z5,z6,z1053]),(0,[z1,z1054,z3,z4,z5,z6])],[(0,[z1,z327,z49,z3,z4,z5]),(0,[z67,z2,z3,z4,z5,z206]),(0,[z1,z29,z1055,z3,z4,z5]),(0,[z2,z1056,z639,z3,z4,z5]),(0,[z1,z1057,z3,z4,z5,z6])],[(0,[z185,z1,z29,z4,z5,z6]),(0,[z1,z49,z4,z5,z264,z6])],[(0,[z52,z26,z49,z3,z5,z6]),(0,[z120,z52,z2,z4,z5,z6]),(0,[z200,z698,z2,z3,z4,z6]),(0,[z1,z194,z30,z3,z5,z6])],[(0,[z518,z1,z2,z3,z4,z6]),(0,[z1,z145,z827,z4,z5,z6])],[(0,[z2,z3,z14,z4,z103,z85]),(0,[z1058,z2,z3,z4,z5,z6]),(0,[z159,z1,z396,z3,z4,z6]),(0,[z1059,z2,z3,z4,z5,z6])],[(0,[z753,z38,z3,z4,z5,z6]),(0,[z288,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z2,z1061,z3,z5,z6]),(0,[z1,z3,z4,z1062,z5,z6]),(0,[z230,z262,z2,z3,z4,z5]),(0,[z533,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z267,z71,z6])],[(0,[z2,z3,z4,z5,z6,z977]),(0,[z52,z64,z70,z2,z3,z5]),(0,[z1,z49,z3,z4,z5,z260]),(0,[z1,z1063,z84,z4,z5,z6])]],
   [[(0,[z67,z49,z3,z4,z5,z54]),(0,[z1,z29,z7,z4,z5,z6]),(0,[z1,z29,z4,z5,z6,z363])],[(0,[z52,z2,z3,z4,z5,z183]),(0,[z1,z2,z3,z4,z1064,z6]),(0,[z258,z2,z26,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1065]),(0,[z99,z60,z100,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1066]),(0,[z52,z2,z3,z624,z5,z6]),(0,[z1,z3,z4,z1067,z5,z6])],[(0,[z1,z29,z415,z3,z4,z5]),(0,[z52,z2,z3,z552,z5,z6]),(0,[z108,z48,z2,z3,z62,z6]),(0,[z1,z2,z3,z4,z103,z651]),(0,[z1,z29,z366,z4,z5,z6])],[(0,[z1,z2,z510,z3,z323,z4]),(0,[z52,z28,z2,z3,z5,z6]),(0,[z200,z49,z3,z4,z125,z6]),(0,[z1,z2,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z5,z1068]),(0,[z150,z2,z4,z5,z528,z6]),(0,[z159,z1,z2,z3,z104,z6]),(0,[z1,z3,z4,z5,z1069,z6])],[(0,[z1,z127,z198,z2,z4,z6]),(0,[z47,z518,z2,z3,z4,z6]),(0,[z52,z2,z3,z809,z5,z6]),(0,[z181,z1,z49,z4,z35,z6]),(0,[z1,z2,z1070,z4,z5,z6])],[(0,[z1,z2,z3,z1071,z5,z6]),(0,[z52,z2,z3,z92,z5,z53]),(0,[z1,z1072,z2,z3,z5,z6]),(0,[z1,z58,z3,z112,z4,z5]),(0,[z984,z96,z2,z3,z5,z6]),(0,[z159,z1,z2,z3,z462,z6])],[(0,[z202,z2,z3,z5,z54,z6]),(0,[z1,z2,z179,z3,z5,z6]),(0,[z29,z355,z14,z4,z5,z6]),(0,[z2,z387,z4,z353,z5,z6]),(0,[z404,z3,z14,z4,z5,z6]),(0,[z1,z29,z497,z4,z5,z6]),(0,[z56,z96,z3,z4,z5,z18]),(0,[z1,z137,z3,z4,z5,z136]),(0,[z286,z3,z4,z5,z6,z314])],[(0,[z290,z38,z3,z4,z5,z6]),(0,[z52,z2,z3,z557,z5,z6]),(0,[z1073,z2,z3,z4,z5,z6])],[(0,[z327,z2,z3,z14,z4,z5]),(0,[z120,z48,z2,z3,z4,z6]),(0,[z29,z4,z5,z6,z153,z12]),(0,[z1,z26,z409,z15,z5,z6]),(0,[z2,z3,z1074,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1075]),(0,[z500,z52,z2,z3,z5,z6]),(0,[z1,z49,z3,z4,z625,z5]),(0,[z1076,z2,z3,z4,z5,z6]),(0,[z1,z482,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1077,z6]),(0,[z1,z1078,z3,z4,z5,z6]),(0,[z52,z489,z2,z3,z5,z6]),(0,[z2,z3,z14,z4,z5,z1079]),(0,[z2,z3,z14,z4,z5,z217]),(0,[z160,z2,z375,z3,z4,z5]),(0,[z67,z2,z3,z5,z54,z259]),(0,[z1,z29,z243,z3,z4,z5]),(0,[z1,z29,z377,z4,z5,z6]),(0,[z1,z2,z3,z5,z1080,z6]),(0,[z1,z3,z4,z409,z255,z6])],[(0,[z1,z352,z49,z3,z5,z6]),(0,[z2,z937,z50,z4,z5,z6]),(0,[z348,z52,z2,z3,z5,z6]),(0,[z2,z3,z4,z809,z5,z6]),(0,[z52,z1,z2,z233,z5,z6]),(0,[z67,z1,z482,z3,z4,z5]),(0,[z362,z340,z3,z4,z5,z6]),(0,[z69,z1,z29,z3,z4,z6]),(0,[z1,z29,z4,z5,z189,z6]),(0,[z1,z2,z1081,z4,z5,z6])],[(0,[z47,z29,z382,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1082]),(0,[z1,z49,z3,z5,z65,z6]),(0,[z1,z29,z4,z5,z280,z6]),(0,[z1083,z2,z3,z4,z5,z6])],[(0,[z1,z56,z2,z3,z305,z5]),(0,[z2,z26,z642,z15,z5,z6]),(0,[z1,z2,z31,z3,z4,z260])],[(0,[z52,z833,z2,z3,z4,z5]),(0,[z52,z49,z3,z4,z5,z6]),(0,[z1,z3,z1084,z4,z5,z6]),(0,[z2,z3,z4,z5,z1085,z6]),(0,[z2,z3,z14,z5,z6,z259]),(0,[z1,z2,z3,z4,z5,z1050]),(0,[z1,z58,z20,z74,z5,z6])]],
   [[(0,[z52,z404,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1086,z6]),(0,[z1,z3,z4,z5,z1087,z6]),(0,[z1,z3,z4,z5,z6,z1088]),(0,[z2,z3,z4,z5,z1089,z6]),(0,[z1,z2,z3,z4,z1090,z6]),(0,[z1091,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z34,z585,z6]),(0,[z2,z3,z203,z14,z5,z6]),(0,[z1,z2,z3,z453,z5,z65]),(0,[z1,z2,z3,z1092,z5,z6]),(0,[z1,z2,z26,z4,z625,z5]),(0,[z1,z2,z3,z5,z177,z6]),(0,[z1,z441,z9,z4,z5,z6])],[(0,[z1,z1093,z3,z4,z5,z6]),(0,[z1,z1094,z3,z4,z5,z6]),(0,[z1,z1095,z3,z4,z5,z6]),(1,[z97,z29,z4,z5,z6]),(1,[z69,z1,z2,z26,z6]),(0,[z1096,z2,z3,z4,z5,z6])],[(0,[z52,z2,z26,z27,z5,z6]),(0,[z52,z2,z26,z15,z5,z6]),(0,[z222,z49,z3,z4,z5,z6]),(0,[z1,z194,z49,z3,z5,z6]),(0,[z1,z2,z3,z5,z209,z438]),(0,[z1,z2,z3,z92,z5,z591]),(0,[z1,z3,z4,z1097,z5,z6])],[(0,[z2,z100,z4,z353,z5,z6]),(0,[z1,z76,z49,z3,z5,z6]),(0,[z1,z1098,z3,z4,z5,z6]),(0,[z1,z2,z75,z1099,z5,z6]),(0,[z1100,z2,z3,z4,z5,z6]),(0,[z1,z64,z2,z233,z4,z5])],[(0,[z1,z37,z202,z3,z5,z6]),(0,[z171,z1,z29,z4,z5,z6]),(0,[z52,z2,z3,z561,z6,z53]),(0,[z108,z2,z3,z14,z5,z6]),(0,[z48,z2,z3,z4,z62,z6]),(0,[z1,z2,z3,z1101,z4,z6]),(0,[z67,z1,z742,z4,z5,z6]),(0,[z1,z404,z76,z3,z5,z6]),(0,[z1,z2,z84,z4,z103,z85]),(0,[z2,z3,z5,z430,z1102,z6])],[(0,[z48,z2,z3,z4,z613,z6]),(0,[z1,z327,z3,z4,z5,z18]),(0,[z108,z1,z2,z3,z5,z6]),(0,[z1103,z1,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z351,z6]),(0,[z1,z4,z5,z264,z136,z6])],[(0,[z52,z477,z2,z3,z4,z6]),(0,[z127,z2,z3,z4,z54,z6]),(0,[z1,z29,z4,z393,z5,z6]),(0,[z52,z2,z3,z5,z6,z578]),(0,[z740,z3,z14,z4,z5,z6]),(0,[z1,z1104,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z944]),(0,[z1,z2,z75,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z260])],[(0,[z583,z52,z2,z3,z5,z6]),(0,[z2,z3,z14,z4,z376,z6]),(0,[z1,z29,z4,z5,z6,z394]),(0,[z1,z115,z9,z4,z5,z6]),(0,[z1,z1105,z3,z4,z5,z6])],[(0,[z2,z3,z4,z642,z5,z6]),(0,[z120,z1,z244,z4,z5,z6]),(0,[z1,z1106,z3,z4,z5,z6]),(0,[z1,z396,z3,z4,z5,z6]),(0,[z2,z20,z4,z317,z5,z6]),(0,[z1,z2,z76,z27,z5,z6]),(0,[z1,z2,z3,z5,z1107,z6])],[(0,[z1,z2,z3,z4,z1108,z5]),(0,[z48,z2,z3,z4,z453,z5]),(0,[z1109,z2,z3,z4,z5,z6])],[(0,[z32,z270,z3,z4,z5,z6]),(0,[z1,z1110,z3,z4,z5,z6]),(0,[z52,z2,z26,z5,z10,z6]),(0,[z1,z265,z2,z3,z4,z73]),(0,[z1111,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1112,z5,z6]),(0,[z1,z2,z3,z34,z733,z6]),(0,[z1,z2,z3,z267,z103,z85]),(0,[z2,z3,z267,z5,z6,z314])],[(0,[z52,z852,z2,z3,z4,z6]),(0,[z166,z52,z29,z3,z5,z6]),(0,[z61,z1,z2,z3,z561,z6]),(0,[z1,z56,z657,z3,z4,z5]),(0,[z1,z404,z4,z27,z5,z6])],[(0,[z1,z270,z3,z4,z5,z486]),(0,[z52,z855,z2,z3,z4,z6])],[(0,[z52,z58,z30,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z578]),(0,[z1,z2,z3,z5,z1113,z6]),(0,[z1,z396,z3,z42,z4,z6])],[(0,[z1,z2,z3,z4,z5,z933]),(0,[z1,z29,z4,z5,z6,z1088]),(0,[z1,z58,z3,z1062,z5,z6]),(0,[z1,z2,z3,z1114,z4,z5])]],
   [[(0,[z99,z1,z1115,z4,z5,z6]),(0,[z1,z56,z3,z4,z5,z80]),(0,[z539,z1,z3,z4,z5,z486]),(0,[z1,z2,z3,z4,z71,z151])],[(1,[z86,z127,z3,z4,z6]),(0,[z52,z2,z3,z4,z255,z6]),(0,[z299,z3,z14,z4,z5,z6]),(0,[z160,z2,z3,z4,z5,z933]),(0,[z1,z29,z3,z4,z469,z6]),(0,[z1,z49,z4,z5,z6,z293]),(0,[z1,z2,z26,z3,z625,z5])],[(0,[z52,z482,z2,z3,z5,z6]),(0,[z1,z2,z1116,z4,z5,z6]),(0,[z1,z1117,z3,z4,z5,z6]),(0,[z1,z115,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z429,z6]),(0,[z1,z2,z44,z4,z5,z646])],[(0,[z52,z2,z3,z5,z6,z591]),(0,[z1,z1118,z2,z4,z5,z6]),(0,[z1,z2,z1119,z4,z5,z6]),(0,[z1120,z29,z3,z4,z5,z6]),(0,[z1121,z2,z3,z4,z5,z6]),(0,[z2,z3,z5,z177,z532,z6])],[(0,[z1,z2,z3,z1122,z5,z6]),(0,[z47,z184,z2,z3,z5,z6])],[(0,[z1,z2,z1123,z4,z5,z6]),(0,[z1,z2,z1124,z4,z5,z6]),(0,[z1,z2,z3,z4,z1125,z6]),(0,[z1126,z1,z3,z4,z5,z6]),(0,[z160,z1,z2,z233,z4,z5]),(0,[z1,z3,z4,z5,z410,z6]),(0,[z1,z329,z30,z4,z5,z6]),(0,[z971,z2,z3,z5,z430,z6])],[(0,[z52,z2,z26,z3,z5,z6]),(0,[z52,z49,z3,z564,z5,z6]),(0,[z1,z2,z3,z4,z1127,z6]),(0,[z159,z1,z396,z3,z104,z6])],[(0,[z61,z139,z2,z3,z5,z6])],[(0,[z2,z3,z247,z14,z5,z6]),(0,[z1,z29,z137,z3,z4,z5]),(0,[z95,z58,z3,z74,z5,z6]),(0,[z1128,z2,z3,z305,z5,z6])],[(0,[z52,z2,z3,z4,z561,z6]),(0,[z1,z29,z26,z92,z5,z6]),(0,[z1,z2,z3,z4,z5,z486]),(0,[z1,z145,z49,z4,z5,z486]),(0,[z230,z2,z75,z3,z5,z6])],[(0,[z52,z882,z2,z4,z5,z6]),(0,[z1,z1129,z2,z3,z4,z6]),(0,[z215,z64,z2,z3,z5,z6])],[(0,[z1,z168,z87,z2,z4,z5]),(0,[z97,z2,z3,z4,z5,z6]),(0,[z1,z130,z49,z3,z5,z6]),(0,[z1,z30,z3,z208,z4,z6]),(0,[z2,z3,z4,z5,z6,z1130]),(0,[z2,z356,z4,z5,z433,z6])],[(0,[z1,z202,z198,z2,z5,z6]),(0,[z1,z1131,z3,z4,z5,z6]),(0,[z1132,z1,z29,z3,z5,z6]),(0,[z2,z3,z4,z176,z5,z235]),(0,[z1,z2,z26,z132,z5,z6]),(0,[z1133,z2,z3,z4,z5,z6]),(0,[z1,z482,z3,z92,z5,z53])],[(0,[z1,z2,z3,z4,z5,z1134]),(0,[z52,z889,z3,z4,z5,z6]),(0,[z1,z29,z49,z4,z5,z101]),(0,[z1,z49,z3,z4,z5,z1065]),(0,[z1,z2,z44,z4,z525,z5]),(0,[z1,z3,z4,z5,z1135,z6])],[(0,[z160,z29,z3,z4,z5,z117]),(0,[z29,z1136,z3,z4,z5,z6]),(0,[z2,z3,z4,z73,z317,z6]),(0,[z2,z3,z4,z1137,z5,z6]),(0,[z1,z286,z3,z5,z430,z6])],[(0,[z1,z29,z202,z3,z5,z6]),(0,[z47,z518,z1,z2,z4,z6]),(0,[z1,z49,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z5,z998]),(0,[z1,z2,z3,z5,z998,z6])]],
   [[(0,[z86,z127,z38,z3,z4,z6]),(0,[z2,z14,z4,z5,z280,z6]),(0,[z200,z2,z3,z4,z717,z6]),(0,[z29,z3,z4,z5,z426,z6])],[(0,[z1,z2,z1138,z4,z5,z6]),(0,[z2,z3,z267,z14,z5,z6]),(0,[z1,z1139,z2,z3,z4,z5]),(0,[z1,z77,z3,z4,z103,z5]),(0,[z1,z29,z4,z5,z429,z6]),(0,[z1,z775,z2,z3,z5,z6]),(0,[z2,z1140,z3,z4,z5,z6]),(0,[z1,z1141,z3,z4,z5,z6])],[(0,[z1,z1142,z3,z4,z5,z6]),(0,[z1,z3,z4,z1143,z5,z6]),(0,[z1144,z1,z2,z4,z5,z6]),(0,[z166,z1,z3,z40,z5,z6]),(0,[z29,z3,z4,z721,z5,z6]),(0,[z1,z2,z3,z4,z1145,z6]),(0,[z1,z7,z30,z4,z5,z6]),(0,[z1,z406,z2,z3,z4,z103]),(0,[z165,z2,z4,z5,z280,z6])],[(0,[z1,z477,z327,z2,z3,z4]),(0,[z156,z1,z29,z4,z5,z6]),(0,[z1,z4,z5,z444,z1146,z6]),(0,[z608,z1,z29,z4,z5,z6]),(0,[z1,z2,z3,z42,z473,z6]),(0,[z1,z3,z4,z5,z18,z944]),(0,[z159,z1,z2,z3,z505,z6]),(0,[z1,z2,z3,z4,z461,z6])],[(0,[z1147,z2,z3,z4,z5,z6]),(0,[z1,z29,z43,z4,z103,z5]),(0,[z1,z3,z4,z5,z486,z101]),(0,[z159,z277,z2,z3,z5,z6]),(0,[z159,z1,z2,z356,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1148]),(0,[z1,z415,z49,z3,z4,z5]),(0,[z52,z2,z3,z5,z430,z6]),(0,[z1,z29,z663,z4,z5,z6]),(0,[z245,z49,z3,z4,z5,z6]),(0,[z1,z1149,z3,z4,z5,z6])],[(0,[z270,z3,z4,z5,z399,z6]),(0,[z52,z58,z49,z3,z5,z6]),(0,[z1150,z1,z29,z3,z4,z5]),(0,[z539,z1,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z759,z6]),(0,[z159,z215,z2,z3,z5,z6])],[(0,[z47,z29,z4,z5,z54,z6]),(0,[z1,z3,z4,z5,z1151,z6]),(0,[z48,z2,z3,z4,z651,z6]),(0,[z67,z582,z2,z3,z4,z5]),(0,[z152,z382,z3,z4,z5,z6]),(0,[z181,z1,z29,z4,z35,z6])],[(0,[z537,z1,z29,z4,z5,z6]),(0,[z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z4,z1152,z5]),(0,[z1083,z49,z3,z4,z5,z6]),(0,[z1,z37,z3,z4,z5,z269])],[(0,[z32,z455,z3,z4,z5,z6]),(0,[z1,z2,z187,z4,z5,z6]),(0,[z1,z7,z2,z5,z188,z6]),(0,[z1,z1153,z3,z4,z5,z6]),(0,[z222,z2,z3,z5,z430,z6])],[(0,[z52,z64,z2,z3,z5,z206]),(0,[z2,z3,z14,z4,z5,z1154]),(0,[z1,z37,z68,z3,z4,z5]),(0,[z405,z56,z3,z4,z5,z18])],[(0,[z477,z2,z3,z14,z4,z6]),(0,[z52,z2,z3,z5,z6,z977]),(0,[z1,z29,z4,z5,z444,z6]),(0,[z1,z2,z1155,z4,z5,z6]),(0,[z258,z135,z2,z3,z5,z6]),(0,[z829,z2,z3,z5,z177,z6]),(0,[z159,z2,z3,z433,z104,z6]),(0,[z159,z1,z2,z264,z104,z6])],[(0,[z2,z3,z4,z5,z54,z205]),(0,[z52,z482,z3,z5,z6,z53]),(0,[z1,z2,z26,z447,z5,z6]),(0,[z67,z2,z3,z4,z5,z426]),(0,[z1,z49,z3,z5,z177,z6]),(0,[z1,z2,z3,z4,z5,z1156]),(0,[z1,z1157,z3,z4,z5,z6])],[(0,[z275,z1,z29,z4,z5,z6]),(0,[z2,z3,z4,z5,z1158,z6]),(0,[z2,z3,z112,z14,z4,z5]),(0,[z1,z29,z4,z353,z5,z6]),(0,[z1,z1159,z3,z4,z5,z6]),(0,[z1,z29,z9,z4,z5,z6]),(0,[z1,z29,z305,z4,z5,z6]),(0,[z1,z329,z49,z4,z5,z6]),(0,[z1,z137,z49,z3,z4,z5]),(0,[z2,z3,z4,z625,z642,z5]),(0,[z1,z404,z3,z5,z177,z6]),(0,[z1,z43,z2,z4,z5,z779]),(0,[z215,z2,z3,z5,z6,z53])],[(0,[z52,z29,z75,z3,z5,z6]),(0,[z52,z2,z3,z564,z5,z6]),(0,[z1,z29,z70,z3,z4,z71]),(0,[z1,z2,z3,z4,z1160,z6]),(0,[z1,z2,z1161,z4,z5,z6]),(0,[z533,z396,z3,z4,z5,z6]),(0,[z3,z4,z5,z116,z6,z578])],[(0,[z99,z29,z14,z4,z5,z6]),(0,[z82,z2,z3,z4,z403,z6]),(0,[z52,z538,z2,z3,z5,z6]),(0,[z200,z1,z244,z3,z4,z6]),(0,[z216,z1,z29,z4,z5,z12]),(0,[z405,z29,z3,z4,z5,z6]),(0,[z181,z245,z2,z4,z5,z6]),(0,[z1,z3,z267,z5,z346,z6])]],
   [[(0,[z518,z1,z2,z179,z3,z6]),(0,[z52,z29,z135,z3,z5,z6]),(0,[z48,z49,z3,z4,z62,z6]),(0,[z1,z3,z1062,z74,z5,z6]),(0,[z69,z1,z2,z26,z15,z6]),(0,[z1,z2,z3,z34,z630,z6])],[(0,[z329,z2,z14,z4,z5,z6]),(0,[z1,z2,z672,z4,z5,z10])],[(0,[z52,z658,z2,z3,z5,z6]),(0,[z1,z973,z3,z4,z5,z6]),(0,[z1,z1162,z3,z4,z5,z6]),(0,[z52,z2,z4,z5,z528,z6]),(0,[z1,z29,z3,z305,z5,z6]),(0,[z1,z56,z3,z4,z5,z18]),(0,[z2,z3,z4,z1163,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1164]),(0,[z2,z3,z519,z4,z484,z6]),(0,[z1,z37,z3,z4,z5,z425]),(0,[z230,z268,z3,z4,z5,z6]),(0,[z1,z404,z3,z4,z5,z260]),(0,[z1,z2,z233,z92,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1165]),(0,[z1166,z1,z3,z4,z5,z6]),(0,[z181,z1,z2,z76,z5,z6]),(0,[z245,z2,z31,z3,z4,z6])],[(0,[z52,z2,z3,z687,z5,z6]),(0,[z47,z2,z4,z472,z5,z6]),(0,[z159,z52,z2,z3,z71,z6]),(0,[z1,z3,z4,z1167,z5,z6]),(0,[z1,z401,z3,z4,z5,z80]),(0,[z215,z2,z75,z3,z5,z6])],[(0,[z1,z2,z3,z5,z1168,z6]),(0,[z52,z2,z3,z5,z6,z691]),(0,[z52,z2,z626,z3,z5,z6]),(0,[z1,z2,z3,z1169,z5,z6]),(0,[z1,z29,z184,z3,z5,z6]),(0,[z749,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z759,z6]),(0,[z1,z1170,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z1171,z6])],[(0,[z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1172]),(0,[z41,z3,z526,z4,z5,z6]),(0,[z1,z1173,z2,z3,z4,z5]),(0,[z1,z2,z44,z4,z5,z122])],[(0,[z1,z3,z4,z5,z1174,z6]),(0,[z1,z2,z267,z5,z189,z6])],[(0,[z1,z29,z678,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1175]),(0,[z1,z29,z60,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1176,z6]),(0,[z160,z2,z3,z4,z705,z5]),(0,[z1,z29,z3,z4,z738,z6]),(0,[z1,z7,z49,z4,z5,z6]),(0,[z1,z1177,z2,z3,z5,z6])],[(0,[z52,z89,z2,z3,z5,z6]),(0,[z1,z3,z4,z1178,z5,z6]),(0,[z1,z49,z3,z1179,z5,z6]),(0,[z1,z329,z4,z17,z5,z6])],[(0,[z1180,z1,z2,z4,z5,z6]),(0,[z1,z29,z3,z323,z4,z6]),(0,[z52,z11,z3,z4,z5,z6]),(0,[z120,z1,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1181])],[(0,[z245,z2,z3,z4,z5,z6]),(0,[z1,z29,z4,z461,z6,z12]),(0,[z1,z441,z26,z4,z5,z6]),(0,[z1,z75,z9,z140,z5,z6]),(0,[z1182,z1,z2,z3,z5,z6])],[(0,[z1,z77,z3,z4,z5,z6]),(0,[z339,z1,z29,z4,z5,z6]),(0,[z52,z2,z3,z554,z5,z6])],[(0,[z1,z29,z3,z5,z347,z6]),(0,[z2,z3,z4,z5,z1183,z6]),(0,[z1,z482,z3,z4,z561,z6])]],
   [[(0,[z99,z2,z100,z4,z5,z6]),(0,[z1,z2,z44,z520,z4,z5]),(0,[z1,z29,z464,z4,z5,z6]),(0,[z1,z2,z3,z1184,z5,z6]),(0,[z1,z2,z26,z201,z5,z6]),(0,[z1,z3,z4,z409,z625,z5]),(0,[z97,z11,z3,z4,z5,z6]),(0,[z1,z1185,z3,z4,z5,z6])],[(0,[z52,z2,z3,z700,z5,z6]),(0,[z1,z29,z43,z4,z5,z6]),(0,[z1,z1055,z2,z3,z4,z5]),(0,[z1,z29,z3,z4,z176,z5]),(0,[z1,z970,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1186,z6]),(0,[z47,z29,z14,z4,z5,z6]),(0,[z1,z2,z4,z453,z5,z444]),(0,[z1,z1187,z3,z4,z5,z6]),(0,[z2,z3,z4,z1188,z5,z6]),(0,[z1,z3,z4,z5,z944,z24]),(0,[z159,z1,z2,z356,z3,z6])],[(0,[z32,z186,z3,z4,z5,z6]),(0,[z52,z955,z3,z4,z5,z6]),(0,[z52,z2,z581,z3,z5,z6]),(0,[z2,z3,z4,z5,z57,z117]),(0,[z764,z29,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1189,z6])],[(0,[z52,z956,z2,z3,z4,z5]),(0,[z1,z49,z3,z4,z5,z486]),(0,[z1,z115,z26,z4,z5,z6])],[(0,[z1,z2,z3,z1190,z4,z5]),(0,[z52,z3,z4,z409,z5,z6]),(0,[z1,z186,z3,z4,z5,z486]),(0,[z1,z3,z4,z5,z116,z6]),(0,[z1,z2,z3,z4,z103,z158]),(0,[z1,z2,z3,z4,z736,z103]),(0,[z1,z1191,z3,z4,z5,z6])],[(0,[z49,z3,z14,z4,z5,z6]),(0,[z52,z2,z4,z5,z264,z6]),(0,[z97,z49,z3,z4,z5,z6]),(0,[z2,z3,z4,z642,z255,z6]),(0,[z1,z115,z4,z5,z6,z12])],[(0,[z86,z202,z38,z3,z5,z6]),(0,[z168,z2,z3,z14,z4,z5]),(0,[z52,z2,z44,z4,z5,z12]),(0,[z67,z2,z3,z4,z5,z57])],[(0,[z86,z127,z3,z4,z5,z6]),(0,[z1,z753,z3,z4,z5,z6]),(0,[z1,z1192,z2,z4,z5,z6]),(0,[z1,z1193,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z1134]),(0,[z1,z329,z4,z5,z6,z24]),(0,[z1,z11,z3,z4,z461,z6]),(0,[z1,z482,z3,z92,z4,z5])],[(0,[z52,z168,z2,z3,z4,z5]),(0,[z32,z184,z2,z3,z5,z6]),(0,[z160,z2,z3,z4,z5,z578]),(0,[z1,z450,z3,z4,z568,z6])],[(0,[z2,z639,z3,z4,z5,z6]),(0,[z1,z1194,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1195,z6]),(0,[z1,z2,z3,z267,z4,z103])],[(0,[z373,z1,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1196]),(0,[z52,z968,z2,z3,z4,z5]),(0,[z1,z1197,z2,z3,z4,z5]),(0,[z1,z29,z4,z5,z6,z475]),(0,[z1,z121,z3,z546,z5,z6]),(0,[z181,z1,z2,z4,z490,z6]),(0,[z97,z2,z44,z4,z5,z12]),(0,[z1,z1198,z3,z4,z5,z6])],[(0,[z1,z127,z2,z3,z4,z6]),(0,[z52,z2,z3,z326,z5,z6]),(0,[z181,z1,z29,z4,z445,z6]),(0,[z1,z29,z43,z92,z4,z5]),(0,[z1,z29,z4,z480,z5,z6]),(0,[z1199,z2,z3,z4,z5,z6]),(0,[z1200,z2,z3,z4,z5,z6])],[(0,[z1,z49,z3,z4,z1145,z6])],[(0,[z160,z127,z2,z3,z4,z6]),(0,[z1,z441,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z461,z6]),(0,[z1,z37,z3,z4,z5,z669]),(0,[z159,z181,z1,z2,z26,z6]),(0,[z1,z2,z3,z42,z733,z6]),(0,[z3,z4,z5,z346,z6,z314])],[(0,[z52,z2,z510,z3,z4,z5]),(0,[z159,z52,z49,z3,z5,z6]),(0,[z52,z43,z2,z4,z5,z10]),(0,[z897,z2,z3,z4,z5,z6]),(0,[z1,z2,z1201,z4,z5,z6]),(0,[z1,z29,z26,z40,z5,z6]),(0,[z1,z3,z5,z177,z410,z6]),(0,[z1202,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z1203,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z1204,z6]),(0,[z52,z135,z2,z3,z5,z6]),(0,[z52,z2,z3,z34,z5,z6]),(0,[z1,z1205,z3,z4,z5,z6]),(0,[z1,z29,z531,z4,z5,z6])],[(0,[z1,z37,z327,z3,z4,z5]),(0,[z1,z198,z60,z4,z5,z6]),(1,[z52,z2,z3,z5,z183]),(0,[z1,z3,z140,z4,z5,z6]),(0,[z1,z49,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1206]),(0,[z97,z2,z44,z3,z4,z5]),(0,[z1,z1207,z3,z4,z5,z6]),(0,[z1,z1208,z3,z4,z5,z6])],[(0,[z202,z2,z3,z14,z5,z6]),(0,[z2,z3,z14,z4,z469,z6]),(0,[z797,z29,z3,z4,z5,z6]),(0,[z181,z1,z2,z76,z3,z6])],[(0,[z1,z2,z3,z1179,z5,z6]),(0,[z52,z2,z3,z990,z4,z6]),(0,[z52,z2,z3,z14,z5,z57]),(0,[z52,z2,z3,z39,z5,z6]),(0,[z68,z3,z4,z5,z54,z6]),(0,[z49,z3,z4,z5,z862,z6]),(0,[z2,z1209,z3,z4,z5,z6]),(0,[z1,z2,z44,z4,z461,z12]),(0,[z11,z3,z4,z5,z6,z153])],[(0,[z1,z58,z236,z3,z5,z6]),(0,[z1,z29,z3,z4,z5,z183]),(0,[z1210,z2,z3,z4,z5,z6]),(0,[z1211,z1,z2,z4,z5,z6]),(0,[z1,z2,z84,z3,z4,z103])],[(0,[z52,z2,z355,z3,z5,z6]),(0,[z1,z2,z9,z5,z343,z6])],[(0,[z302,z270,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z844,z6]),(0,[z52,z2,z3,z4,z625,z5]),(0,[z52,z2,z3,z55,z5,z6]),(0,[z380,z1,z37,z3,z4,z5]),(0,[z1,z30,z386,z3,z4,z6]),(0,[z1212,z1,z2,z3,z5,z6])],[(0,[z52,z198,z2,z4,z5,z6]),(0,[z1,z127,z352,z2,z3,z6]),(0,[z69,z2,z3,z14,z4,z6]),(0,[z181,z1,z2,z655,z4,z6]),(0,[z2,z3,z4,z717,z62,z6]),(0,[z1213,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z376,z429,z6]),(0,[z2,z3,z4,z5,z1001,z6]),(0,[z1,z2,z3,z92,z561,z5])],[(0,[z1,z2,z4,z5,z1214,z6]),(0,[z518,z1,z288,z3,z4,z6]),(0,[z160,z638,z2,z3,z4,z5]),(0,[z52,z64,z49,z3,z5,z6]),(0,[z2,z3,z4,z5,z1215,z6]),(0,[z1,z2,z3,z1216,z5,z6]),(0,[z1,z2,z1217,z4,z5,z6]),(0,[z222,z286,z3,z4,z5,z6])],[(0,[z1,z130,z337,z3,z5,z6]),(0,[z52,z2,z3,z5,z65,z6]),(0,[z29,z3,z4,z5,z6,z153]),(0,[z1,z29,z3,z92,z5,z53]),(0,[z2,z3,z5,z430,z6,z314])],[(0,[z52,z2,z3,z561,z5,z6]),(0,[z123,z1,z2,z3,z5,z53]),(0,[z216,z1,z3,z4,z5,z161])],[(0,[z2,z3,z305,z14,z5,z6]),(0,[z1,z29,z3,z818,z4,z5]),(0,[z1,z1218,z3,z4,z5,z6])],[(0,[z1040,z2,z3,z4,z5,z6]),(0,[z37,z3,z14,z4,z5,z24]),(0,[z1,z29,z4,z461,z5,z6]),(0,[z533,z29,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z18,z101]),(0,[z1,z37,z2,z3,z4,z461])],[(0,[z1,z2,z3,z1219,z5,z6]),(0,[z156,z2,z427,z4,z5,z6]),(0,[z52,z494,z2,z3,z4,z5]),(0,[z3,z14,z4,z409,z5,z6]),(0,[z2,z3,z4,z1220,z5,z6]),(0,[z1,z194,z30,z3,z8,z6]),(0,[z1,z329,z56,z4,z5,z18]),(0,[z1221,z2,z3,z4,z5,z6]),(0,[z181,z1,z404,z4,z5,z6]),(0,[z1,z2,z233,z4,z469,z6])],[(0,[z327,z96,z2,z3,z4,z5]),(0,[z2,z3,z14,z565,z5,z6]),(0,[z1,z329,z270,z4,z5,z6]),(0,[z1,z3,z4,z5,z1222,z6]),(0,[z1,z1223,z3,z4,z5,z6]),(0,[z1,z58,z418,z3,z5,z6]),(0,[z1,z155,z2,z4,z5,z12])],[(0,[z52,z228,z2,z3,z5,z6]),(1,[z1,z29,z305,z5,z6])]],
   [[(0,[z1,z2,z179,z510,z3,z5]),(0,[z1128,z2,z3,z4,z5,z6]),(0,[z1,z2,z1224,z3,z5,z6]),(0,[z1,z4,z5,z6,z1088,z12]),(0,[z1,z2,z3,z1225,z5,z6]),(0,[z1,z37,z3,z4,z307,z5])],[(0,[z52,z180,z2,z3,z5,z6]),(0,[z2,z3,z14,z4,z1226,z6]),(0,[z1,z494,z2,z4,z5,z444]),(0,[z749,z49,z3,z4,z5,z6])],[(0,[z424,z1,z30,z3,z4,z6]),(0,[z1227,z3,z14,z4,z5,z6]),(0,[z2,z14,z4,z5,z189,z6]),(0,[z1228,z2,z3,z4,z5,z6])],[(0,[z1,z127,z3,z4,z18,z6]),(0,[z52,z2,z530,z3,z5,z6]),(0,[z49,z3,z14,z4,z5,z183]),(0,[z160,z1,z482,z3,z4,z5]),(0,[z1,z2,z4,z5,z1229,z6]),(0,[z1,z1230,z2,z3,z5,z6]),(0,[z159,z1,z137,z2,z3,z104])],[(0,[z160,z164,z2,z3,z4,z5]),(0,[z1231,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z112,z4,z5]),(0,[z1,z194,z91,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z1232]),(0,[z1,z2,z3,z4,z1233,z6]),(0,[z2,z887,z76,z3,z5,z6]),(0,[z1,z70,z2,z3,z4,z71])],[(0,[z1,z510,z49,z3,z4,z5]),(0,[z52,z37,z58,z3,z5,z6]),(0,[z52,z59,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z1234,z6]),(0,[z1,z2,z3,z4,z1235,z5]),(0,[z1,z692,z2,z44,z4,z5]),(0,[z1,z1236,z3,z4,z5,z6])],[(0,[z86,z236,z3,z4,z5,z6]),(0,[z52,z1029,z3,z4,z5,z6]),(0,[z1,z29,z26,z15,z5,z6]),(0,[z49,z3,z4,z5,z190,z6])],[(0,[z32,z3,z4,z256,z5,z6]),(0,[z1,z2,z3,z1237,z5,z6]),(0,[z1238,z2,z3,z4,z5,z6]),(0,[z1239,z2,z3,z4,z5,z6]),(0,[z1240,z2,z3,z4,z5,z6]),(0,[z1,z1241,z3,z4,z5,z6])],[(0,[z52,z2,z130,z3,z5,z6]),(0,[z52,z2,z3,z4,z1032,z5]),(0,[z52,z2,z3,z109,z5,z6]),(0,[z2,z3,z14,z4,z5,z1242]),(0,[z1,z37,z2,z4,z5,z293]),(0,[z1,z2,z1243,z4,z5,z6]),(0,[z2,z3,z4,z469,z6,z578])],[(0,[z52,z2,z1036,z3,z4,z5]),(0,[z52,z29,z3,z5,z6,z53]),(0,[z52,z2,z584,z3,z5,z6]),(0,[z1,z1244,z3,z4,z5,z6]),(0,[z1,z29,z26,z4,z5,z6]),(0,[z1,z29,z319,z4,z5,z6]),(0,[z1,z2,z20,z4,z5,z6]),(0,[z245,z404,z3,z4,z5,z6]),(0,[z1,z3,z92,z5,z116,z53]),(0,[z1,z2,z3,z561,z209,z6])],[(0,[z47,z2,z520,z4,z5,z6]),(0,[z52,z2,z315,z3,z5,z6]),(0,[z52,z418,z2,z3,z4,z6]),(0,[z29,z271,z14,z4,z5,z6]),(0,[z1,z29,z551,z4,z5,z6]),(0,[z95,z49,z3,z4,z5,z6]),(0,[z1,z262,z2,z26,z15,z5]),(0,[z1,z2,z26,z44,z92,z5])],[(0,[z160,z2,z3,z4,z5,z610]),(0,[z99,z49,z100,z4,z5,z6]),(0,[z2,z356,z14,z4,z5,z6]),(0,[z1,z184,z49,z3,z5,z6]),(0,[z1,z29,z4,z5,z6,z12]),(0,[z1,z49,z3,z4,z5,z101]),(0,[z754,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z188,z6]),(0,[z1,z2,z4,z5,z779,z6]),(0,[z1245,z2,z3,z4,z5,z6])],[(0,[z200,z2,z3,z372,z4,z6]),(0,[z30,z3,z4,z235,z8,z6])],[(0,[z52,z2,z4,z5,z6,z293]),(0,[z1,z1246,z2,z3,z5,z6])],[(0,[z1,z415,z2,z130,z3,z5]),(0,[z3,z14,z4,z5,z429,z6]),(0,[z68,z3,z14,z4,z5,z6]),(0,[z120,z1,z29,z4,z5,z6]),(0,[z1,z1247,z3,z4,z5,z6]),(0,[z1,z2,z4,z1248,z5,z6]),(0,[z1,z3,z4,z5,z6,z944]),(0,[z1,z1249,z3,z4,z5,z6])],[(0,[z1,z1250,z2,z3,z4,z5]),(0,[z52,z2,z3,z416,z5,z6]),(0,[z160,z2,z214,z3,z4,z5]),(0,[z763,z2,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z176,z5]),(0,[z1251,z2,z3,z4,z5,z6])]],
   [[(0,[z47,z48,z29,z4,z5,z6]),(0,[z77,z3,z14,z4,z5,z6]),(0,[z181,z1,z29,z4,z27,z6]),(0,[z1,z3,z4,z5,z486,z24]),(0,[z254,z2,z3,z4,z5,z235])],[(0,[z3,z14,z4,z5,z410,z6]),(0,[z120,z2,z4,z125,z5,z6]),(0,[z1,z3,z4,z5,z1252,z6]),(0,[z1,z29,z509,z4,z5,z6]),(0,[z1253,z2,z3,z4,z5,z6]),(0,[z1,z1254,z3,z4,z5,z6]),(0,[z1255,z2,z3,z4,z5,z6])],[(0,[z1,z87,z202,z2,z5,z6]),(0,[z270,z753,z3,z4,z5,z6]),(0,[z1256,z2,z639,z3,z4,z5]),(0,[z1,z2,z4,z5,z10,z779])],[(0,[z1,z202,z2,z3,z5,z6]),(0,[z52,z2,z3,z4,z453,z5]),(0,[z1,z417,z49,z4,z5,z6]),(0,[z1,z2,z84,z4,z103,z5])],[(0,[z52,z2,z3,z134,z5,z6]),(0,[z52,z2,z3,z464,z5,z6]),(0,[z1,z29,z3,z4,z255,z6]),(0,[z2,z3,z4,z5,z1257,z6])],[(0,[z160,z202,z2,z3,z5,z6]),(0,[z1,z1258,z3,z4,z5,z6]),(0,[z1,z1259,z3,z4,z5,z6]),(0,[z1,z1260,z2,z4,z5,z6])],[(0,[z1,z352,z198,z2,z5,z6]),(0,[z1,z2,z3,z4,z5,z1261]),(0,[z2,z3,z14,z4,z5,z731]),(0,[z1,z1262,z2,z3,z5,z6]),(0,[z1126,z120,z1,z4,z5,z6])],[(0,[z47,z2,z447,z4,z5,z6]),(0,[z1,z135,z3,z5,z659,z6]),(0,[z1,z2,z3,z1263,z5,z6]),(0,[z181,z245,z2,z4,z35,z6]),(0,[z1264,z2,z3,z4,z5,z6])],[(0,[z2,z3,z14,z4,z5,z6]),(0,[z52,z2,z3,z688,z5,z6]),(0,[z1,z3,z4,z5,z1265,z6])],[(1,[z52,z2,z3,z561,z6]),(0,[z96,z3,z4,z5,z18,z6]),(0,[z1266,z2,z3,z4,z5,z6]),(0,[z165,z2,z3,z4,z469,z6]),(0,[z2,z233,z4,z5,z6,z578]),(0,[z1,z2,z3,z267,z103,z5])],[(0,[z3,z140,z14,z4,z5,z6]),(0,[z2,z3,z4,z5,z54,z183]),(0,[z1,z2,z76,z31,z3,z6])],[(0,[z1,z2,z3,z4,z1267,z6]),(0,[z1,z29,z635,z4,z5,z6]),(0,[z1,z29,z516,z4,z5,z6]),(0,[z52,z942,z3,z4,z5,z6]),(0,[z52,z49,z3,z34,z5,z6]),(0,[z52,z2,z3,z4,z73,z6]),(0,[z1,z29,z4,z5,z6,z517]),(0,[z1,z396,z4,z5,z264,z6])],[(0,[z139,z2,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z739,z6]),(0,[z1,z29,z520,z4,z5,z6]),(0,[z1,z29,z3,z4,z561,z6]),(0,[z1,z49,z3,z4,z5,z1206]),(0,[z1231,z2,z3,z4,z5,z6]),(0,[z1,z265,z2,z187,z4,z5]),(0,[z1,z254,z2,z4,z5,z528]),(0,[z1,z1268,z2,z3,z4,z5]),(0,[z181,z1,z2,z76,z35,z6]),(1,[z1,z2,z233,z92,z5])],[(0,[z49,z3,z4,z5,z235,z6]),(0,[z1,z2,z356,z4,z5,z217]),(0,[z1,z3,z5,z430,z346,z6])],[(0,[z1,z2,z3,z4,z5,z1269]),(0,[z52,z2,z179,z3,z5,z6]),(0,[z115,z3,z14,z4,z5,z6]),(0,[z108,z1,z3,z234,z5,z6]),(0,[z1030,z1,z2,z3,z4,z6]),(0,[z1270,z2,z3,z4,z5,z6]),(0,[z1271,z2,z3,z4,z5,z6]),(0,[z165,z2,z3,z92,z5,z53])],[(0,[z1,z87,z49,z4,z5,z6]),(0,[z1227,z3,z14,z4,z5,z183]),(0,[z2,z4,z5,z528,z235,z6]),(1,[z1,z3,z4,z5,z944]),(0,[z1,z1256,z2,z3,z4,z5]),(0,[z1,z43,z2,z182,z4,z5])]],
   [[(0,[z2,z3,z14,z5,z347,z6]),(0,[z1,z1272,z3,z4,z5,z6]),(0,[z1,z1273,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z771,z6])],[(0,[z38,z3,z4,z5,z470,z6]),(0,[z52,z41,z2,z3,z5,z6]),(0,[z159,z52,z29,z3,z5,z6]),(0,[z52,z482,z3,z4,z5,z6]),(0,[z2,z3,z14,z342,z5,z6]),(0,[z1274,z1,z2,z3,z5,z6]),(0,[z1275,z2,z3,z4,z5,z6]),(0,[z1,z265,z2,z20,z4,z5]),(0,[z3,z4,z409,z642,z5,z6])],[(0,[z95,z2,z3,z4,z5,z6]),(0,[z52,z37,z64,z2,z3,z5]),(0,[z2,z3,z14,z4,z176,z5]),(0,[z1,z3,z4,z5,z1234,z183]),(0,[z1,z29,z4,z525,z5,z6]),(0,[z1,z58,z3,z40,z5,z6])],[(0,[z1,z29,z352,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1276]),(0,[z52,z2,z238,z3,z5,z6]),(0,[z1,z494,z2,z3,z5,z65]),(0,[z1,z2,z4,z1277,z5,z6]),(0,[z1,z2,z3,z4,z5,z101]),(0,[z1,z145,z49,z4,z5,z101]),(0,[z1,z3,z4,z5,z1278,z6])],[(0,[z1,z3,z4,z234,z5,z6]),(0,[z1,z2,z3,z1279,z5,z6]),(0,[z52,z826,z2,z3,z5,z6]),(0,[z1280,z2,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z733,z6]),(0,[z2,z3,z1281,z4,z5,z6])],[(0,[z2,z44,z14,z4,z5,z12]),(0,[z1,z2,z3,z5,z1282,z6]),(0,[z1,z193,z187,z4,z5,z6]),(0,[z1,z396,z3,z34,z5,z6])],[(0,[z2,z3,z14,z4,z5,z769]),(0,[z1,z43,z2,z173,z4,z5]),(0,[z97,z29,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1283,z6]),(0,[z1,z2,z1056,z3,z4,z5]),(0,[z1,z1284,z3,z4,z5,z6]),(0,[z1,z356,z4,z5,z136,z6]),(0,[z1,z2,z5,z430,z189,z6]),(0,[z1,z1285,z3,z4,z5,z6])],[(0,[z1,z29,z56,z4,z5,z12]),(0,[z1,z145,z4,z5,z429,z6]),(0,[z165,z49,z3,z4,z5,z6]),(0,[z1286,z2,z3,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5])],[(0,[z52,z2,z3,z5,z177,z6]),(0,[z262,z2,z3,z14,z4,z5]),(0,[z1,z1287,z3,z4,z5,z6]),(0,[z1,z29,z3,z5,z430,z6]),(0,[z2,z3,z5,z188,z235,z6]),(0,[z159,z211,z2,z3,z5,z6]),(0,[z1,z2,z1288,z3,z5,z6]),(1,[z1,z2,z3,z267,z103])],[(0,[z1,z746,z2,z4,z5,z6]),(0,[z1,z244,z4,z5,z444,z6]),(0,[z1,z1289,z3,z4,z5,z6])],[(0,[z47,z382,z2,z4,z5,z6]),(0,[z1,z30,z3,z188,z8,z6]),(0,[z1,z2,z1290,z4,z5,z6]),(0,[z1,z268,z9,z4,z5,z6]),(0,[z69,z1,z2,z75,z3,z6]),(0,[z1,z3,z4,z5,z1291,z6]),(0,[z1,z2,z3,z733,z104,z6])],[(0,[z61,z1,z2,z233,z5,z6]),(0,[z1,z3,z4,z5,z1146,z6]),(0,[z1,z7,z4,z17,z5,z6]),(0,[z1,z37,z3,z4,z5,z429])],[(0,[z1,z2,z3,z5,z1292,z6]),(0,[z1,z1293,z2,z4,z5,z6]),(0,[z1,z30,z3,z4,z562,z6]),(0,[z1,z194,z2,z5,z528,z6]),(0,[z1,z2,z1294,z4,z5,z6])],[(0,[z1,z2,z130,z510,z3,z5]),(0,[z52,z1,z482,z3,z5,z6]),(0,[z1,z1295,z3,z4,z5,z6]),(0,[z97,z1,z29,z4,z5,z6]),(0,[z1,z187,z21,z4,z5,z6])],[(0,[z86,z327,z38,z3,z4,z5]),(0,[z1,z2,z1296,z3,z5,z6]),(0,[z52,z2,z75,z9,z5,z6]),(0,[z52,z2,z3,z4,z5,z260]),(0,[z1,z29,z2,z4,z461,z6]),(0,[z1,z58,z3,z521,z5,z6]),(1,[z181,z1,z2,z76,z6]),(0,[z181,z1,z2,z3,z4,z260]),(0,[z1,z1297,z2,z4,z5,z6])],[(0,[z86,z3,z4,z303,z5,z6]),(0,[z1,z2,z3,z4,z1298,z6]),(0,[z52,z2,z26,z44,z5,z6]),(0,[z159,z52,z2,z3,z104,z6]),(0,[z1,z1299,z3,z4,z5,z6]),(0,[z1,z29,z560,z4,z5,z6]),(0,[z1,z49,z3,z112,z4,z5]),(0,[z1,z49,z4,z51,z5,z6])]],
   [[(0,[z52,z396,z3,z4,z5,z6]),(0,[z1,z2,z84,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1300,z6]),(0,[z1,z1301,z3,z4,z5,z6]),(0,[z1,z2,z3,z1302,z5,z6]),(0,[z52,z2,z3,z5,z190,z6]),(0,[z3,z14,z4,z1167,z5,z6]),(0,[z2,z14,z4,z5,z444,z6]),(0,[z160,z2,z3,z4,z19,z5]),(0,[z1,z29,z254,z3,z4,z5]),(0,[z1,z137,z2,z4,z5,z264]),(0,[z1,z2,z3,z5,z998,z53]),(0,[z2,z3,z4,z5,z1102,z6])],[(0,[z1,z2,z4,z5,z6,z1303]),(0,[z1,z2,z3,z4,z1304,z6]),(0,[z52,z1110,z3,z4,z5,z6])],[(0,[z1,z87,z352,z2,z5,z6]),(0,[z1,z29,z3,z4,z453,z5]),(0,[z160,z2,z3,z4,z5,z426]),(0,[z1,z265,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z136,z6]),(0,[z1,z2,z76,z3,z5,z260])],[(0,[z1,z2,z3,z4,z5,z959]),(0,[z1305,z1,z29,z3,z4,z6]),(0,[z181,z1,z29,z4,z328,z6]),(0,[z1,z30,z3,z4,z8,z6]),(0,[z1,z7,z30,z4,z8,z6]),(0,[z1,z37,z3,z4,z5,z944]),(0,[z2,z3,z4,z561,z6,z578])],[(0,[z1,z244,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z183]),(0,[z52,z29,z2,z26,z5,z6]),(0,[z52,z75,z49,z3,z5,z6]),(0,[z52,z58,z135,z3,z5,z6]),(0,[z52,z2,z3,z201,z5,z6]),(0,[z1166,z120,z1,z4,z5,z6]),(0,[z1,z29,z4,z5,z528,z6]),(0,[z1306,z2,z3,z4,z5,z6]),(0,[z1,z64,z482,z3,z4,z5])],[(0,[z2,z3,z4,z1307,z5,z6]),(0,[z1,z49,z3,z5,z188,z6]),(0,[z1,z2,z3,z267,z5,z6])],[(0,[z1,z2,z1308,z4,z5,z6]),(0,[z52,z286,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z805]),(0,[z1,z2,z75,z5,z572,z6])],[(0,[z1,z2,z1309,z4,z5,z6]),(0,[z2,z3,z4,z5,z190,z6]),(0,[z2,z3,z4,z5,z1310,z6])],[(0,[z41,z38,z3,z4,z5,z6]),(0,[z1311,z1,z2,z3,z5,z6]),(0,[z1,z1115,z3,z4,z5,z6]),(0,[z52,z3,z4,z5,z429,z6]),(0,[z52,z115,z3,z4,z5,z6]),(0,[z258,z29,z3,z4,z5,z6]),(0,[z1,z43,z2,z670,z4,z5]),(0,[z1,z596,z2,z3,z4,z103])],[(0,[z1,z1312,z2,z3,z4,z5]),(0,[z67,z1,z2,z3,z5,z259]),(0,[z1,z2,z3,z34,z93,z6]),(0,[z775,z56,z2,z3,z5,z6]),(0,[z1,z2,z9,z1099,z5,z6]),(0,[z1,z1313,z3,z4,z5,z6]),(0,[z1,z2,z4,z27,z5,z260])],[(0,[z47,z29,z50,z4,z5,z6]),(0,[z52,z2,z3,z664,z5,z6]),(0,[z1,z29,z491,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1314]),(0,[z69,z1,z2,z3,z4,z6]),(0,[z1,z76,z3,z5,z410,z6]),(0,[z1,z2,z44,z3,z305,z5])],[(0,[z518,z99,z1,z2,z4,z6]),(0,[z143,z52,z2,z3,z5,z6]),(0,[z52,z3,z4,z5,z410,z6]),(0,[z52,z2,z3,z5,z1005,z6]),(0,[z52,z1,z29,z26,z5,z6]),(0,[z1,z29,z43,z64,z4,z5]),(0,[z1,z2,z827,z4,z5,z6]),(0,[z1,z1315,z2,z3,z4,z5]),(0,[z1,z70,z2,z3,z4,z652]),(0,[z1,z2,z3,z42,z34,z6])],[(0,[z1,z2,z1316,z4,z5,z6]),(0,[z1,z4,z5,z429,z6,z293]),(1,[z1,z2,z1099,z5,z6]),(0,[z1,z70,z2,z3,z4,z660])],[(0,[z1,z2,z3,z4,z1317,z6]),(0,[z1,z2,z3,z4,z1318,z5]),(0,[z1,z4,z5,z528,z251,z6]),(0,[z69,z1,z2,z26,z4,z6]),(0,[z1,z1319,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1320,z6]),(0,[z1,z1321,z3,z4,z5,z6]),(0,[z1,z2,z84,z5,z430,z6])],[(0,[z47,z518,z2,z4,z5,z6]),(0,[z1,z145,z60,z4,z5,z6]),(0,[z1,z2,z3,z1322,z5,z6]),(0,[z2,z1323,z3,z4,z5,z6]),(0,[z165,z2,z3,z4,z5,z6]),(0,[z254,z2,z3,z14,z4,z5]),(0,[z1,z7,z254,z2,z4,z5]),(0,[z1,z3,z4,z469,z116,z6])]],
   [[(0,[z96,z2,z3,z4,z5,z6]),(0,[z47,z2,z510,z3,z4,z5]),(0,[z52,z2,z3,z4,z5,z486])],[(0,[z86,z352,z38,z3,z5,z6]),(0,[z181,z47,z48,z2,z4,z6]),(0,[z1,z2,z1324,z4,z5,z6]),(0,[z1,z30,z559,z3,z4,z6]),(0,[z1,z49,z615,z4,z5,z6])],[(0,[z1,z44,z49,z4,z5,z12]),(0,[z1,z2,z1325,z4,z5,z6]),(0,[z181,z1,z2,z4,z505,z6]),(0,[z2,z76,z3,z5,z532,z6]),(0,[z1,z3,z4,z5,z1326,z6])],[(0,[z1,z288,z415,z3,z4,z5]),(0,[z1,z510,z337,z3,z4,z5]),(0,[z52,z2,z76,z3,z5,z6]),(0,[z2,z3,z4,z5,z1005,z6]),(0,[z137,z2,z3,z14,z4,z5]),(0,[z120,z48,z2,z4,z5,z6]),(0,[z1,z2,z1327,z3,z5,z6]),(0,[z1,z3,z4,z5,z1328,z6]),(0,[z1,z29,z140,z4,z5,z6]),(0,[z211,z49,z3,z4,z5,z6]),(0,[z1329,z2,z3,z4,z5,z6]),(0,[z1330,z2,z3,z4,z5,z6]),(0,[z1331,z1,z3,z4,z5,z6]),(1,[z159,z1,z396,z3,z6])],[(0,[z159,z1,z2,z3,z403,z6]),(0,[z29,z49,z14,z4,z5,z6]),(0,[z2,z14,z4,z893,z5,z6]),(0,[z1,z2,z3,z1099,z5,z6]),(0,[z1,z43,z2,z3,z4,z461])],[(0,[z362,z270,z3,z4,z5,z6]),(0,[z1,z29,z1115,z4,z5,z6]),(0,[z181,z2,z14,z4,z35,z6]),(0,[z108,z1,z2,z3,z453,z5]),(0,[z1136,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z1332,z6]),(0,[z1,z1333,z3,z4,z5,z6]),(0,[z181,z1,z404,z4,z35,z6]),(0,[z1,z115,z4,z27,z5,z6]),(0,[z1334,z2,z3,z4,z5,z6]),(0,[z1,z2,z233,z92,z5,z53]),(0,[z1,z812,z233,z4,z5,z6])],[(0,[z1,z415,z337,z3,z4,z5]),(0,[z1,z29,z43,z4,z5,z12])],[(0,[z1,z2,z1335,z4,z5,z6]),(0,[z1,z2,z3,z4,z1006,z6]),(0,[z1,z2,z3,z1336,z5,z6]),(0,[z52,z2,z1323,z3,z5,z6]),(0,[z29,z3,z4,z5,z6,z578]),(0,[z139,z49,z3,z4,z5,z6]),(0,[z159,z1,z396,z3,z5,z6])],[(0,[z854,z1,z2,z3,z4,z6]),(0,[z1,z29,z355,z4,z5,z6])],[(0,[z1,z202,z327,z2,z3,z5]),(0,[z230,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1337,z6]),(0,[z1,z29,z214,z4,z5,z6]),(0,[z1,z401,z29,z4,z5,z12]),(0,[z1,z29,z4,z552,z5,z6]),(0,[z1,z29,z4,z5,z264,z6]),(0,[z1,z2,z4,z1338,z5,z6]),(0,[z1,z2,z3,z4,z1339,z6]),(0,[z3,z4,z5,z136,z433,z6])],[(0,[z1,z1340,z2,z3,z4,z6]),(0,[z52,z2,z3,z4,z461,z6]),(0,[z1,z821,z3,z4,z5,z6]),(0,[z1,z29,z44,z4,z5,z12]),(0,[z1341,z2,z3,z4,z5,z6]),(0,[z1,z43,z115,z4,z5,z10])],[(0,[z308,z52,z2,z3,z5,z53]),(0,[z166,z52,z2,z3,z5,z6]),(0,[z1,z1342,z3,z4,z5,z6]),(0,[z1,z58,z418,z3,z74,z6]),(0,[z2,z3,z1343,z4,z5,z6]),(1,[z1,z2,z84,z4,z103])],[(0,[z1344,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z57]),(0,[z1,z361,z3,z4,z5,z486]),(0,[z1,z1345,z3,z4,z5,z6])],[(0,[z52,z338,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1346]),(0,[z1,z1347,z4,z5,z444,z6]),(0,[z1,z1293,z68,z4,z5,z6]),(0,[z181,z1,z29,z4,z103,z6]),(0,[z1,z2,z1348,z3,z5,z6]),(0,[z215,z49,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1349])],[(0,[z1,z29,z327,z3,z4,z5]),(0,[z52,z29,z64,z3,z5,z6]),(0,[z2,z3,z4,z5,z578,z183]),(0,[z150,z30,z3,z4,z5,z6]),(0,[z2,z3,z1350,z4,z5,z6])],[(0,[z1,z477,z49,z3,z4,z6]),(0,[z2,z3,z4,z5,z235,z6]),(0,[z1,z1227,z3,z4,z5,z6]),(0,[z67,z29,z3,z4,z5,z54]),(0,[z49,z3,z4,z317,z5,z6]),(0,[z1351,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z5,z462]),(0,[z1,z1352,z4,z5,z189,z6]),(0,[z1,z70,z2,z3,z267,z5])]],
   [[(0,[z1,z2,z3,z1353,z5,z6]),(0,[z52,z2,z187,z4,z5,z6]),(0,[z159,z52,z91,z2,z3,z6]),(0,[z2,z3,z14,z4,z5,z851]),(0,[z1,z1354,z3,z4,z5,z6]),(0,[z1,z29,z4,z376,z6,z12]),(0,[z1355,z2,z3,z4,z5,z6])],[(0,[z52,z67,z2,z3,z5,z53]),(0,[z1,z29,z3,z5,z978,z6]),(0,[z1356,z2,z3,z4,z5,z6]),(0,[z1357,z1,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z976,z6]),(0,[z1,z254,z2,z3,z4,z5])],[(0,[z86,z318,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z199,z6]),(0,[z1,z29,z510,z3,z4,z5]),(0,[z980,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1358]),(0,[z1,z64,z2,z3,z397,z5]),(0,[z2,z3,z4,z1359,z5,z6])],[(0,[z1,z1360,z3,z4,z5,z6]),(0,[z52,z2,z26,z447,z5,z6]),(0,[z200,z2,z3,z4,z619,z6]),(0,[z29,z3,z14,z4,z5,z57]),(0,[z2,z3,z4,z5,z1361,z6]),(0,[z200,z29,z3,z4,z125,z6]),(0,[z49,z3,z4,z5,z6,z314]),(0,[z1,z319,z2,z44,z4,z5]),(0,[z1,z1362,z3,z4,z5,z6]),(0,[z789,z2,z3,z4,z5,z190])],[(0,[z52,z29,z9,z4,z5,z6]),(0,[z1,z2,z3,z5,z174,z53]),(0,[z1,z43,z49,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z1363]),(0,[z150,z2,z3,z5,z188,z6]),(0,[z245,z2,z3,z4,z5,z260])],[(0,[z52,z2,z233,z5,z6,z53]),(0,[z2,z3,z14,z4,z255,z6]),(0,[z29,z3,z4,z5,z532,z6]),(0,[z1,z29,z571,z4,z5,z6]),(0,[z1,z3,z4,z5,z1364,z6]),(0,[z2,z3,z92,z5,z578,z53])],[(0,[z1,z2,z1365,z4,z5,z6]),(0,[z2,z130,z100,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1366]),(0,[z52,z2,z636,z3,z5,z6]),(0,[z67,z77,z3,z4,z5,z54]),(0,[z2,z3,z4,z1367,z5,z6])],[(0,[z202,z270,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1037]),(0,[z184,z2,z3,z125,z5,z6]),(0,[z1,z29,z4,z5,z572,z6])],[(0,[z52,z145,z2,z26,z5,z6]),(0,[z1,z193,z3,z4,z5,z486]),(0,[z1,z49,z3,z4,z5,z217]),(0,[z533,z3,z4,z5,z136,z6])],[(0,[z47,z2,z130,z3,z5,z6]),(0,[z1,z1347,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z625,z5]),(0,[z1,z43,z2,z4,z5,z80]),(0,[z2,z44,z4,z5,z153,z12])],[(0,[z1,z327,z2,z3,z4,z5]),(0,[z1,z58,z3,z112,z74,z5]),(0,[z539,z1,z7,z4,z5,z6]),(0,[z1368,z2,z3,z4,z5,z6])],[(0,[z211,z2,z3,z4,z5,z6]),(0,[z1,z29,z1369,z3,z4,z5]),(0,[z1132,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1370,z5,z6]),(0,[z95,z135,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z177,z260])],[(0,[z160,z327,z2,z3,z4,z5]),(0,[z48,z2,z3,z4,z453,z62]),(0,[z1,z29,z3,z5,z65,z6]),(0,[z1,z1371,z3,z4,z5,z6]),(0,[z1,z49,z3,z5,z6,z259]),(0,[z1,z29,z584,z4,z5,z6])],[(0,[z1,z30,z3,z4,z613,z6]),(0,[z501,z38,z3,z4,z5,z6]),(0,[z181,z52,z29,z4,z5,z6]),(0,[z2,z3,z14,z4,z561,z6]),(0,[z1,z2,z1372,z3,z5,z6]),(0,[z69,z2,z3,z4,z642,z6])],[(0,[z339,z1,z87,z4,z5,z6]),(0,[z156,z52,z29,z4,z5,z6]),(0,[z52,z29,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z57,z183]),(0,[z482,z3,z4,z5,z6,z578])],[(0,[z1373,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1374,z5,z6])]],
   [[(0,[z47,z415,z2,z50,z4,z5]),(0,[z1,z2,z3,z1375,z5,z6]),(0,[z1,z2,z3,z1062,z5,z6]),(1,[z1,z2,z44,z4,z461]),(0,[z2,z4,z5,z280,z6,z578]),(0,[z1,z1376,z3,z4,z5,z6])],[(0,[z86,z382,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1377]),(0,[z3,z14,z4,z1143,z5,z6]),(0,[z3,z14,z4,z5,z1234,z6]),(0,[z1,z49,z3,z267,z5,z6]),(0,[z1,z1378,z3,z4,z5,z6]),(0,[z1,z1379,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z736,z85])],[(0,[z518,z1,z2,z510,z3,z4]),(0,[z1,z729,z3,z4,z5,z6]),(0,[z52,z29,z58,z3,z5,z6]),(0,[z222,z29,z3,z4,z5,z6]),(0,[z245,z3,z4,z5,z410,z6]),(0,[z1,z2,z1380,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z85])],[(0,[z52,z2,z3,z162,z5,z6]),(0,[z1,z29,z76,z3,z5,z6]),(0,[z150,z29,z3,z4,z5,z6]),(0,[z1381,z194,z2,z3,z5,z6]),(0,[z1,z268,z26,z15,z5,z6]),(0,[z1,z1382,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1383,z5,z6]),(0,[z270,z3,z4,z119,z5,z6]),(0,[z48,z2,z4,z444,z62,z6]),(0,[z1384,z2,z3,z4,z5,z6]),(0,[z1,z194,z30,z2,z3,z6]),(0,[z215,z2,z26,z3,z5,z6])],[(0,[z215,z2,z3,z4,z5,z6]),(0,[z52,z77,z3,z4,z5,z6]),(0,[z1150,z1,z2,z3,z4,z5])],[(0,[z52,z412,z2,z3,z5,z6]),(0,[z518,z2,z100,z3,z4,z6]),(0,[z1,z2,z4,z5,z1385,z6]),(0,[z1,z145,z140,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1386]),(0,[z1,z2,z233,z4,z5,z6]),(0,[z1,z268,z26,z4,z5,z6]),(0,[z181,z1,z2,z4,z35,z6])],[(0,[z99,z1,z29,z4,z5,z6]),(0,[z1,z49,z827,z4,z5,z6]),(0,[z1,z49,z3,z42,z34,z6]),(0,[z159,z1,z694,z2,z3,z6])],[(0,[z52,z29,z43,z4,z5,z6]),(0,[z2,z3,z4,z5,z862,z6]),(0,[z1,z43,z115,z4,z5,z6]),(0,[z1,z2,z233,z4,z561,z6])],[(0,[z2,z3,z14,z5,z430,z6]),(0,[z1,z49,z3,z4,z1317,z6]),(0,[z245,z2,z76,z3,z5,z6])],[(0,[z52,z43,z64,z2,z3,z5]),(0,[z1,z2,z1387,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z913]),(0,[z1,z29,z4,z27,z5,z6]),(0,[z2,z3,z4,z1388,z5,z6])],[(0,[z1,z29,z130,z3,z5,z6]),(0,[z52,z49,z3,z4,z5,z486]),(0,[z2,z3,z4,z5,z790,z6]),(0,[z1,z3,z4,z5,z269,z6]),(0,[z1,z356,z49,z4,z5,z6]),(0,[z96,z49,z3,z4,z5,z6])],[(0,[z52,z1095,z3,z4,z5,z6]),(0,[z52,z2,z3,z5,z6,z298]),(0,[z1,z1227,z3,z4,z5,z183]),(0,[z1,z1048,z2,z3,z4,z5]),(0,[z2,z3,z1389,z4,z5,z6]),(0,[z1,z360,z2,z3,z92,z5]),(0,[z2,z3,z4,z947,z5,z190])],[(0,[z1,z352,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1390,z6]),(0,[z52,z2,z3,z196,z5,z6]),(0,[z1391,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z5,z1392,z6]),(0,[z1,z29,z26,z440,z5,z6]),(0,[z1,z3,z4,z5,z251,z6]),(0,[z2,z3,z1393,z4,z5,z6]),(0,[z1394,z1,z3,z4,z5,z6])],[(0,[z1,z29,z4,z5,z6,z597]),(0,[z2,z3,z4,z5,z1395,z6]),(0,[z1,z2,z75,z147,z5,z6]),(0,[z49,z3,z4,z5,z426,z6]),(0,[z1,z2,z3,z4,z5,z1396]),(0,[z1397,z1,z2,z3,z5,z6])]],
   [[(0,[z52,z2,z3,z248,z5,z6]),(0,[z1,z2,z3,z4,z5,z1079]),(0,[z1,z29,z4,z5,z6,z293]),(0,[z1,z2,z187,z4,z73,z6]),(0,[z1,z2,z4,z5,z280,z6]),(0,[z2,z3,z1398,z4,z5,z6]),(0,[z245,z2,z4,z27,z5,z6]),(0,[z1,z2,z44,z305,z5,z6]),(0,[z1,z2,z3,z4,z5,z217])],[(0,[z1399,z1,z2,z3,z5,z6]),(0,[z1,z1400,z2,z3,z5,z6]),(0,[z446,z1,z29,z4,z5,z6]),(0,[z1,z2,z3,z1401,z5,z6]),(0,[z1,z418,z135,z2,z3,z6]),(0,[z1402,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1403,z6]),(0,[z1,z2,z233,z92,z4,z5])],[(0,[z258,z58,z2,z3,z5,z6]),(0,[z1,z70,z2,z84,z4,z5])],[(0,[z52,z127,z2,z3,z4,z6]),(0,[z1,z2,z3,z1404,z5,z6]),(0,[z184,z2,z100,z3,z5,z6]),(0,[z2,z3,z14,z4,z5,z928]),(0,[z1,z1405,z2,z4,z5,z6]),(0,[z1,z1406,z2,z3,z5,z6]),(0,[z1,z29,z546,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1407]),(0,[z2,z3,z1408,z4,z5,z6]),(0,[z159,z533,z2,z3,z104,z6])],[(0,[z337,z3,z14,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z259]),(0,[z2,z3,z14,z4,z453,z5]),(0,[z230,z49,z3,z4,z5,z6]),(0,[z1,z194,z2,z3,z5,z6]),(0,[z1,z2,z3,z808,z4,z5]),(0,[z396,z3,z4,z5,z433,z6])],[(0,[z1,z2,z3,z1409,z5,z6]),(0,[z52,z441,z3,z4,z5,z6]),(0,[z52,z2,z3,z88,z5,z6]),(0,[z814,z1,z2,z4,z5,z6]),(0,[z1410,z2,z3,z4,z5,z6]),(0,[z95,z418,z2,z3,z4,z6]),(0,[z1,z262,z2,z3,z4,z5]),(0,[z1,z2,z3,z42,z4,z217]),(0,[z1411,z2,z3,z4,z5,z6])],[(0,[z1,z29,z271,z4,z5,z6]),(0,[z1,z2,z26,z1099,z5,z6]),(1,[z181,z1,z2,z4,z260])],[(0,[z52,z2,z507,z3,z5,z6]),(0,[z1,z49,z3,z4,z5,z57]),(0,[z67,z184,z2,z3,z5,z6]),(0,[z1,z268,z3,z4,z5,z6]),(0,[z97,z37,z2,z3,z4,z5]),(0,[z1412,z2,z3,z4,z5,z6])],[(0,[z2,z387,z130,z3,z5,z6]),(0,[z341,z2,z3,z4,z619,z6]),(0,[z52,z3,z140,z4,z5,z6]),(0,[z230,z2,z26,z15,z5,z6]),(0,[z1,z2,z3,z305,z376,z6])],[(0,[z61,z1,z482,z3,z5,z6]),(0,[z1,z2,z1413,z4,z5,z6])],[(0,[z47,z1,z29,z4,z5,z6])],[(0,[z1,z2,z4,z1051,z5,z6]),(0,[z1,z327,z68,z3,z4,z5]),(0,[z52,z58,z236,z3,z5,z6]),(0,[z1,z2,z4,z1414,z5,z6]),(0,[z2,z3,z4,z5,z1415,z6])],[(0,[z1,z1416,z2,z3,z4,z6]),(0,[z1,z58,z265,z3,z74,z5])],[(0,[z1,z1417,z3,z4,z5,z6]),(0,[z1,z29,z4,z5,z251,z6]),(0,[z1,z49,z3,z4,z5,z1358]),(0,[z1,z2,z1418,z4,z5,z6]),(0,[z1,z1419,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z376,z6]),(0,[z1,z1173,z3,z4,z5,z251]),(0,[z2,z3,z305,z5,z6,z153])],[(0,[z1,z2,z3,z4,z1420,z6]),(0,[z3,z14,z4,z5,z1234,z183]),(0,[z1,z4,z27,z5,z788,z6]),(0,[z1,z29,z3,z4,z73,z6]),(0,[z1,z30,z3,z4,z976,z6]),(0,[z1,z194,z2,z3,z176,z5]),(0,[z1421,z1,z2,z3,z4,z6]),(0,[z1,z243,z2,z3,z5,z177]),(0,[z1,z2,z3,z4,z103,z591])],[(0,[z1,z29,z4,z5,z6,z610]),(0,[z1,z2,z3,z4,z1422,z6]),(0,[z1,z49,z3,z4,z5,z1363]),(0,[z1,z2,z3,z4,z5,z1423]),(0,[z1424,z1,z356,z4,z5,z6]),(0,[z1,z2,z1425,z4,z5,z6])]],
   [[(0,[z1,z279,z3,z4,z5,z6]),(0,[z1,z168,z29,z3,z4,z5]),(0,[z52,z2,z3,z331,z5,z6]),(0,[z1426,z2,z3,z4,z5,z6]),(0,[z97,z3,z4,z5,z429,z6]),(0,[z1,z1427,z2,z3,z4,z5]),(0,[z1,z137,z2,z356,z4,z5]),(0,[z1,z1428,z3,z4,z5,z6]),(0,[z1,z3,z4,z103,z346,z85])],[(0,[z1,z2,z3,z1429,z5,z6]),(0,[z2,z3,z4,z317,z5,z6]),(0,[z1,z29,z179,z3,z5,z6]),(0,[z2,z3,z5,z188,z1430,z6])],[(0,[z277,z2,z3,z4,z5,z6]),(0,[z1,z329,z56,z4,z5,z6]),(0,[z1,z2,z3,z4,z1431,z6])],[(0,[z171,z52,z29,z4,z5,z6]),(0,[z29,z639,z3,z4,z5,z6]),(0,[z1,z58,z3,z74,z5,z6]),(0,[z181,z1,z2,z106,z4,z6])],[(0,[z3,z14,z4,z5,z116,z6]),(0,[z70,z2,z3,z14,z4,z71]),(0,[z1,z2,z3,z4,z717,z6]),(0,[z165,z2,z3,z4,z561,z6]),(0,[z2,z3,z4,z103,z314,z85])],[(0,[z1,z29,z536,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1432]),(0,[z2,z3,z4,z5,z6,z314]),(0,[z1,z29,z26,z34,z5,z6]),(0,[z29,z3,z4,z642,z5,z6]),(0,[z1,z2,z3,z4,z1433,z6])],[(0,[z1,z2,z3,z4,z5,z1434]),(0,[z1,z3,z4,z5,z6,z1435]),(0,[z230,z2,z3,z4,z255,z6]),(0,[z1,z1436,z3,z4,z5,z6])],[(0,[z1,z288,z3,z4,z5,z6]),(0,[z1,z2,z3,z1437,z4,z6]),(0,[z1,z2,z1438,z4,z5,z6]),(0,[z1,z2,z3,z4,z1439,z5]),(0,[z47,z518,z2,z50,z4,z6]),(0,[z52,z2,z3,z5,z344,z6]),(0,[z1,z29,z49,z4,z5,z6]),(0,[z1,z29,z4,z617,z5,z6]),(0,[z2,z3,z4,z5,z260,z532])],[(0,[z1,z2,z3,z1440,z5,z6]),(0,[z99,z1,z441,z4,z5,z6])],[(0,[z1,z29,z198,z4,z5,z6]),(0,[z48,z494,z2,z3,z4,z62]),(0,[z1,z37,z666,z3,z4,z5]),(0,[z1,z29,z1441,z3,z5,z6]),(0,[z1,z29,z620,z4,z5,z6]),(0,[z1,z49,z3,z4,z5,z1442]),(0,[z1,z4,z5,z280,z1069,z6]),(0,[z1,z2,z4,z103,z189,z85])],[(0,[z1,z1352,z3,z4,z5,z6])],[(0,[z52,z70,z2,z3,z4,z71]),(0,[z1,z3,z4,z5,z1443,z6]),(0,[z1,z29,z3,z5,z177,z6]),(0,[z230,z2,z26,z3,z5,z6]),(0,[z929,z1,z84,z4,z5,z6])],[(0,[z1,z288,z3,z323,z4,z6]),(0,[z2,z187,z14,z4,z5,z6]),(0,[z120,z2,z14,z4,z5,z6]),(0,[z67,z1,z29,z43,z4,z5]),(0,[z97,z145,z2,z4,z5,z6]),(0,[z1,z49,z3,z1444,z5,z6])],[(0,[z1,z1445,z3,z4,z5,z6]),(0,[z1,z49,z3,z4,z103,z85]),(0,[z1,z194,z254,z2,z3,z5])],[(0,[z48,z2,z3,z65,z62,z6]),(0,[z1,z29,z2,z4,z5,z101]),(0,[z262,z2,z3,z4,z642,z5])],[(0,[z1,z127,z327,z2,z3,z4]),(0,[z3,z14,z4,z5,z136,z6]),(0,[z48,z29,z3,z4,z62,z6]),(0,[z1,z1063,z3,z4,z5,z6]),(0,[z1,z2,z26,z589,z5,z6]),(0,[z1,z3,z1446,z4,z5,z6]),(0,[z1,z1447,z3,z4,z5,z6])]],
   [[(0,[z52,z29,z26,z4,z5,z6]),(0,[z52,z2,z20,z4,z5,z6]),(0,[z1,z299,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1448,z6]),(0,[z1,z3,z4,z17,z176,z5]),(0,[z181,z1,z243,z2,z4,z35])],[(0,[z1,z168,z49,z3,z4,z5]),(0,[z52,z2,z3,z5,z6,z249]),(0,[z2,z26,z14,z15,z5,z6]),(0,[z1,z29,z75,z9,z5,z6]),(0,[z1,z29,z3,z4,z5,z260]),(0,[z245,z2,z3,z5,z177,z6]),(0,[z97,z2,z3,z4,z461,z6])],[(0,[z52,z29,z4,z5,z6,z12]),(0,[z52,z685,z2,z3,z5,z6]),(0,[z52,z2,z3,z5,z188,z6])],[(1,[z47,z518,z2,z4,z6]),(0,[z2,z179,z3,z14,z5,z6]),(0,[z1,z3,z234,z5,z65,z6]),(0,[z1449,z2,z3,z4,z5,z6]),(0,[z1147,z2,z76,z3,z5,z6]),(0,[z1,z233,z4,z5,z116,z6]),(0,[z2,z3,z794,z267,z5,z6])],[(0,[z52,z2,z3,z14,z5,z6]),(0,[z52,z49,z3,z546,z5,z6]),(0,[z2,z3,z526,z4,z5,z57]),(0,[z1,z29,z710,z3,z4,z6]),(0,[z1,z145,z2,z4,z461,z6]),(0,[z1,z58,z418,z2,z3,z6]),(0,[z211,z2,z3,z34,z5,z6]),(0,[z1,z2,z92,z5,z280,z53])],[(0,[z1,z1450,z3,z4,z5,z6]),(0,[z533,z2,z3,z4,z5,z217]),(0,[z1,z300,z2,z3,z92,z5]),(0,[z1,z2,z233,z3,z92,z5]),(0,[z1,z1451,z2,z4,z5,z6])],[(0,[z47,z2,z655,z4,z5,z6]),(0,[z1,z415,z2,z3,z4,z5]),(0,[z48,z244,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z556,z6]),(0,[z2,z3,z5,z347,z6,z153])],[(0,[z181,z350,z1,z2,z4,z6]),(0,[z52,z58,z2,z3,z5,z6]),(0,[z2,z1452,z14,z4,z5,z6]),(1,[z2,z3,z4,z5,z933]),(0,[z227,z1,z329,z4,z5,z6])],[(0,[z1,z49,z543,z4,z5,z6]),(0,[z47,z362,z29,z4,z5,z6]),(0,[z52,z239,z29,z3,z5,z6]),(0,[z2,z3,z4,z1453,z5,z6]),(1,[z52,z2,z233,z5,z6])],[(0,[z1,z2,z4,z5,z843,z6]),(1,[z120,z48,z2,z4,z6]),(0,[z1,z29,z4,z5,z6,z101]),(0,[z1,z418,z2,z3,z112,z4]),(0,[z1454,z2,z3,z4,z5,z6]),(0,[z1,z4,z5,z264,z857,z6])],[(0,[z52,z202,z2,z3,z5,z6]),(0,[z2,z3,z14,z4,z625,z5]),(0,[z120,z48,z2,z4,z62,z6]),(0,[z1,z49,z3,z4,z5,z1396]),(0,[z150,z254,z2,z3,z4,z5]),(0,[z1,z2,z356,z4,z5,z6])],[(0,[z1,z2,z1455,z4,z5,z6]),(0,[z1,z2,z1456,z4,z5,z6]),(0,[z47,z1,z441,z4,z5,z6]),(0,[z2,z14,z4,z5,z528,z6]),(0,[z1,z49,z4,z5,z280,z6])],[(0,[z52,z56,z3,z4,z5,z18]),(0,[z1,z29,z329,z4,z5,z6]),(0,[z2,z3,z4,z5,z1457,z6])],[(0,[z2,z3,z14,z5,z65,z6]),(0,[z1458,z2,z3,z4,z5,z6]),(0,[z1459,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z125,z191,z6]),(0,[z1,z29,z4,z5,z645,z6]),(0,[z1,z329,z2,z4,z5,z6]),(0,[z290,z361,z3,z4,z5,z6]),(0,[z227,z1,z3,z4,z5,z486]),(0,[z181,z1,z2,z44,z4,z103]),(0,[z1,z137,z2,z3,z4,z5]),(0,[z1,z2,z1460,z4,z5,z6]),(0,[z258,z2,z3,z42,z34,z6]),(0,[z215,z2,z3,z34,z5,z6]),(0,[z1461,z2,z3,z4,z5,z6])],[(0,[z1,z60,z3,z4,z5,z6]),(0,[z1,z198,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1154]),(0,[z2,z3,z937,z4,z5,z6]),(0,[z1,z29,z26,z5,z209,z6]),(0,[z1,z2,z1462,z4,z5,z6]),(0,[z1,z2,z356,z42,z4,z6])]],
   [[(0,[z2,z510,z100,z3,z4,z5]),(0,[z52,z29,z26,z3,z5,z6]),(0,[z52,z49,z3,z88,z5,z6]),(0,[z7,z2,z14,z4,z5,z6]),(0,[z2,z3,z4,z484,z5,z57]),(0,[z1,z29,z4,z5,z6,z646])],[(0,[z1,z87,z327,z2,z4,z5]),(0,[z1,z2,z3,z4,z1463,z6]),(0,[z99,z2,z427,z4,z5,z6]),(0,[z160,z1,z2,z3,z5,z259]),(0,[z1039,z1,z29,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1442])],[(0,[z108,z1,z244,z3,z5,z6])],[(0,[z1,z352,z327,z2,z3,z5]),(0,[z675,z52,z2,z3,z5,z6]),(0,[z1,z29,z3,z4,z5,z486]),(0,[z1,z2,z44,z4,z461,z5])],[(0,[z244,z3,z4,z125,z5,z6]),(0,[z29,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z1444,z5,z6])],[(0,[z52,z2,z387,z3,z5,z6]),(0,[z3,z962,z14,z4,z5,z6]),(0,[z1,z494,z49,z3,z4,z5]),(0,[z1,z494,z3,z4,z234,z5]),(0,[z97,z29,z3,z4,z5,z6]),(0,[z815,z139,z2,z3,z4,z5]),(0,[z1042,z139,z2,z3,z4,z5]),(0,[z1,z56,z4,z5,z18,z293]),(0,[z1,z2,z3,z305,z5,z6]),(0,[z181,z1,z299,z4,z5,z6]),(0,[z1,z243,z2,z76,z3,z5])],[(0,[z1,z2,z3,z4,z1464,z6]),(0,[z60,z3,z14,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z561]),(0,[z639,z49,z3,z4,z5,z6]),(0,[z1465,z2,z3,z4,z5,z6])],[(0,[z1,z2,z937,z4,z5,z6]),(0,[z99,z2,z4,z5,z686,z6]),(0,[z159,z52,z2,z3,z619,z6]),(0,[z52,z2,z3,z284,z5,z6]),(0,[z108,z2,z3,z125,z5,z6]),(0,[z1,z2,z4,z5,z1466,z6]),(0,[z1,z2,z1467,z4,z5,z6]),(0,[z1468,z2,z3,z4,z5,z6])],[(0,[z1,z49,z3,z4,z376,z6]),(0,[z2,z3,z4,z5,z1430,z6])],[(0,[z47,z320,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z1469,z6]),(0,[z1,z3,z4,z5,z346,z6]),(1,[z775,z2,z3,z5,z6]),(0,[z1,z1470,z2,z3,z4,z5])],[(0,[z1,z3,z4,z1471,z5,z6]),(0,[z52,z2,z3,z4,z5,z101]),(0,[z471,z2,z3,z4,z5,z57]),(0,[z1472,z2,z3,z4,z5,z6])],[(0,[z52,z3,z4,z234,z5,z6]),(0,[z67,z96,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z1473,z6]),(0,[z1,z7,z2,z4,z5,z6]),(0,[z1,z3,z546,z74,z5,z6]),(0,[z1,z2,z1474,z4,z5,z6]),(0,[z69,z1,z3,z4,z409,z6]),(0,[z1,z2,z4,z759,z35,z6]),(0,[z1,z43,z4,z5,z10,z269]),(0,[z159,z1,z2,z3,z4,z217])],[(0,[z160,z37,z38,z3,z4,z5]),(0,[z1,z2,z3,z1475,z5,z6]),(0,[z52,z2,z3,z546,z5,z6]),(0,[z52,z2,z3,z291,z5,z6]),(0,[z52,z431,z2,z3,z5,z6]),(0,[z52,z64,z2,z3,z103,z5]),(0,[z1,z2,z4,z5,z1476,z6]),(0,[z1,z49,z3,z1429,z5,z6]),(0,[z1,z2,z3,z4,z1477,z6])],[(0,[z120,z1,z2,z4,z5,z6]),(0,[z52,z2,z3,z5,z295,z6]),(0,[z1,z3,z4,z883,z5,z6]),(0,[z48,z2,z3,z4,z5,z57]),(0,[z1,z1478,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z461,z6]),(0,[z277,z49,z3,z4,z5,z6])],[(0,[z1,z1479,z3,z4,z5,z6]),(0,[z1480,z2,z3,z4,z5,z6]),(0,[z1,z26,z49,z15,z5,z6]),(0,[z1481,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z176,z5,z528]),(0,[z1,z2,z1099,z15,z5,z6]),(0,[z1,z3,z4,z561,z116,z6])],[(0,[z52,z2,z3,z411,z5,z6]),(0,[z52,z3,z4,z5,z116,z6]),(0,[z2,z14,z4,z5,z264,z6]),(0,[z143,z1,z29,z4,z5,z6]),(0,[z1,z3,z4,z5,z18,z257]),(0,[z1,z2,z3,z4,z5,z1482])]],
   [[(0,[z1,z87,z4,z5,z18,z6]),(0,[z159,z52,z30,z2,z3,z6]),(0,[z1,z37,z3,z4,z5,z101]),(0,[z1,z2,z20,z4,z73,z6]),(0,[z1,z2,z3,z4,z5,z1483]),(0,[z1,z286,z84,z4,z5,z6])],[(0,[z52,z2,z3,z14,z5,z183]),(0,[z48,z1,z244,z3,z4,z6]),(0,[z1,z3,z4,z5,z788,z6]),(0,[z216,z1,z2,z4,z5,z12])],[(0,[z49,z3,z14,z4,z5,z486]),(0,[z2,z3,z14,z4,z5,z1047]),(0,[z1,z29,z3,z4,z1152,z5]),(0,[z159,z1,z29,z3,z104,z6]),(0,[z1,z29,z194,z3,z5,z6]),(0,[z1,z418,z49,z3,z4,z6]),(0,[z1,z2,z4,z5,z189,z6])],[(0,[z1,z29,z187,z4,z5,z6]),(0,[z213,z1,z29,z4,z5,z6]),(0,[z1,z2,z4,z5,z779,z12])],[(0,[z227,z1,z29,z4,z5,z6]),(0,[z1,z29,z43,z4,z5,z80]),(1,[z1,z827,z4,z5,z6]),(0,[z1,z2,z4,z5,z1484,z6]),(0,[z1,z268,z3,z4,z255,z6]),(0,[z1,z1485,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z1486,z6]),(0,[z2,z3,z4,z5,z1487,z6])],[(0,[z52,z508,z2,z3,z5,z6]),(0,[z1,z75,z49,z9,z5,z6]),(0,[z1,z7,z2,z4,z176,z5]),(0,[z1488,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z646]),(0,[z159,z1,z2,z702,z3,z6]),(0,[z1,z2,z1489,z4,z5,z6])],[(0,[z1,z1490,z3,z4,z5,z6]),(0,[z1,z1369,z2,z3,z4,z5]),(0,[z2,z1491,z3,z4,z5,z6])],[(0,[z1,z1492,z3,z4,z5,z6]),(0,[z1,z1493,z3,z4,z5,z6]),(0,[z52,z2,z84,z4,z5,z6]),(0,[z48,z318,z2,z3,z4,z6])],[(0,[z327,z2,z3,z4,z5,z54]),(0,[z1,z168,z477,z2,z3,z4]),(0,[z52,z64,z2,z44,z3,z5]),(0,[z1,z29,z692,z4,z5,z6]),(0,[z1494,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1495]),(0,[z3,z4,z5,z410,z532,z6]),(0,[z1496,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1497,z4,z5,z6]),(0,[z181,z1,z2,z4,z260,z6]),(0,[z1,z3,z4,z5,z1498,z6]),(0,[z1,z3,z4,z5,z1499,z6]),(0,[z1,z2,z233,z5,z209,z6])],[(0,[z32,z567,z3,z4,z5,z6]),(0,[z52,z265,z2,z3,z4,z5]),(0,[z52,z3,z4,z5,z136,z6]),(0,[z1,z244,z3,z5,z65,z6]),(0,[z1,z3,z4,z5,z1500,z6]),(0,[z1,z30,z3,z4,z328,z6]),(0,[z230,z3,z4,z409,z5,z6]),(0,[z1,z2,z3,z5,z1501,z6])],[(0,[z86,z753,z3,z4,z5,z6]),(0,[z518,z1,z49,z3,z4,z6]),(0,[z474,z455,z3,z4,z5,z6]),(0,[z95,z2,z187,z4,z5,z6]),(0,[z1,z2,z84,z4,z103,z6]),(0,[z222,z2,z84,z4,z5,z6])],[(0,[z52,z2,z3,z46,z5,z6]),(0,[z123,z2,z3,z4,z5,z287]),(0,[z1,z29,z43,z70,z4,z5]),(0,[z1,z2,z3,z176,z5,z188]),(0,[z1,z3,z4,z5,z1502,z6])],[(0,[z367,z38,z3,z4,z5,z6]),(0,[z150,z194,z2,z3,z5,z6]),(0,[z243,z2,z3,z4,z5,z532])],[(0,[z1,z742,z2,z4,z5,z6]),(0,[z1,z37,z3,z4,z5,z654]),(0,[z1,z2,z3,z1503,z5,z6])],[(0,[z294,z38,z3,z4,z5,z6]),(0,[z86,z127,z2,z3,z4,z6]),(0,[z1,z288,z510,z3,z4,z5]),(0,[z52,z49,z3,z14,z5,z6]),(0,[z2,z3,z14,z4,z73,z6]),(0,[z2,z3,z92,z14,z5,z53]),(0,[z2,z3,z4,z5,z54,z933]),(0,[z1,z29,z673,z4,z5,z6]),(0,[z2,z3,z4,z5,z1504,z6]),(0,[z1,z2,z3,z4,z625,z255]),(0,[z1,z2,z3,z4,z1505,z6]),(0,[z258,z2,z75,z3,z5,z6]),(0,[z97,z43,z2,z3,z4,z5]),(0,[z533,z2,z356,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z5,z1506,z6]),(0,[z159,z52,z2,z3,z5,z6]),(0,[z290,z1,z29,z4,z5,z6]),(0,[z1,z49,z3,z4,z1507,z6]),(0,[z150,z30,z3,z4,z8,z6]),(0,[z1,z7,z194,z2,z5,z6]),(0,[z1,z137,z396,z3,z4,z5])],[(0,[z1,z68,z3,z4,z5,z6]),(0,[z2,z3,z5,z65,z190,z6]),(0,[z1,z3,z4,z5,z1508,z6]),(0,[z1,z3,z4,z976,z8,z6]),(0,[z1,z37,z2,z3,z305,z5]),(0,[z222,z2,z3,z267,z5,z6])],[(0,[z1,z415,z2,z3,z323,z4]),(0,[z2,z84,z14,z4,z5,z6]),(0,[z1,z2,z26,z40,z5,z6]),(0,[z1,z58,z3,z73,z74,z6])],[(0,[z52,z2,z3,z5,z6,z425]),(0,[z52,z2,z3,z42,z34,z6]),(0,[z3,z14,z4,z234,z5,z6]),(0,[z160,z68,z3,z4,z5,z6]),(0,[z159,z1,z49,z3,z104,z6]),(0,[z533,z137,z2,z3,z4,z5])],[(0,[z86,z87,z38,z4,z5,z6]),(0,[z1,z2,z3,z4,z1509,z6]),(0,[z396,z3,z14,z4,z5,z6]),(0,[z1510,z2,z3,z4,z5,z6]),(0,[z737,z2,z3,z4,z5,z6]),(0,[z775,z96,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z1511,z6])],[(0,[z58,z3,z14,z74,z5,z6])],[(0,[z1,z2,z3,z1512,z5,z6]),(0,[z1,z1513,z3,z4,z5,z6]),(0,[z2,z233,z14,z4,z5,z6]),(0,[z494,z2,z3,z14,z4,z5]),(0,[z1514,z1,z2,z3,z4,z6])],[(0,[z184,z2,z38,z3,z5,z6]),(0,[z2,z1335,z14,z4,z5,z6]),(0,[z245,z29,z3,z4,z5,z6]),(0,[z1,z29,z4,z679,z5,z6]),(0,[z1,z2,z3,z461,z347,z6]),(0,[z1,z2,z3,z4,z469,z6])],[(0,[z1,z2,z3,z1515,z5,z6]),(0,[z52,z647,z2,z3,z5,z6]),(0,[z482,z3,z14,z4,z5,z6]),(0,[z2,z3,z4,z5,z933,z117]),(0,[z1,z3,z21,z4,z5,z486]),(0,[z405,z2,z3,z4,z103,z5])],[(0,[z1,z477,z198,z2,z4,z6]),(0,[z52,z2,z3,z5,z343,z6]),(0,[z1,z29,z449,z4,z5,z6]),(0,[z1,z29,z4,z568,z5,z6]),(0,[z1120,z2,z3,z4,z5,z6]),(0,[z95,z2,z3,z4,z73,z6]),(0,[z405,z70,z2,z3,z4,z5]),(0,[z2,z3,z42,z34,z190,z6])],[(0,[z1,z337,z3,z4,z5,z6]),(0,[z99,z29,z100,z4,z5,z6]),(0,[z52,z2,z3,z5,z6,z183]),(0,[z1,z29,z507,z4,z5,z6]),(0,[z3,z14,z4,z5,z251,z6]),(0,[z1516,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1517]),(0,[z1,z1518,z3,z4,z5,z6]),(0,[z1,z2,z4,z469,z280,z6])],[(0,[z1,z1519,z2,z3,z4,z5]),(0,[z61,z1,z29,z26,z5,z6]),(0,[z1520,z2,z3,z4,z5,z6]),(0,[z230,z2,z3,z4,z625,z5])],[(0,[z52,z2,z3,z436,z5,z6]),(0,[z29,z14,z4,z353,z5,z6]),(0,[z2,z3,z14,z5,z177,z6]),(0,[z1,z1521,z2,z4,z5,z6])],[(0,[z52,z2,z3,z5,z6,z438]),(0,[z1,z827,z271,z4,z5,z6]),(0,[z405,z49,z3,z4,z5,z6]),(0,[z1,z56,z680,z3,z4,z5]),(0,[z1,z1522,z3,z4,z5,z6])],[(0,[z52,z2,z3,z112,z4,z5]),(1,[z48,z244,z3,z4,z6]),(0,[z1,z329,z58,z4,z5,z6]),(0,[z418,z2,z3,z4,z317,z6]),(0,[z1,z2,z3,z1523,z5,z6])],[(0,[z1,z29,z4,z690,z5,z6]),(0,[z1,z337,z3,z323,z4,z6]),(0,[z2,z3,z4,z5,z717,z6]),(0,[z566,z1,z37,z3,z4,z5]),(0,[z159,z1,z2,z3,z158,z6]),(0,[z1,z2,z3,z4,z736,z5])]],
   [[(1,[z753,z3,z4,z5,z6]),(0,[z86,z559,z3,z4,z5,z6]),(0,[z1,z1524,z2,z4,z5,z6]),(0,[z1,z49,z3,z305,z5,z6]),(0,[z1,z254,z2,z3,z5,z188]),(0,[z1525,z2,z3,z4,z5,z6])],[(0,[z1,z30,z3,z4,z5,z486]),(0,[z1,z194,z30,z3,z4,z6]),(0,[z1,z30,z3,z4,z176,z8]),(0,[z1121,z2,z3,z5,z188,z6])],[(0,[z52,z1342,z3,z4,z5,z6]),(0,[z2,z3,z14,z4,z5,z260]),(0,[z1424,z1,z3,z4,z5,z6]),(0,[z211,z2,z75,z9,z5,z6])],[(0,[z52,z2,z3,z4,z5,z57]),(0,[z1,z2,z1452,z4,z5,z6]),(0,[z1,z29,z391,z4,z5,z6]),(0,[z1305,z1,z2,z3,z4,z6]),(0,[z181,z1,z2,z4,z328,z6]),(0,[z69,z230,z2,z3,z4,z6])],[(0,[z52,z360,z2,z3,z5,z6]),(0,[z1,z244,z3,z4,z453,z5]),(0,[z160,z2,z3,z4,z5,z117]),(0,[z1,z1526,z2,z3,z4,z6]),(0,[z1,z2,z26,z255,z15,z6]),(0,[z1,z2,z26,z525,z5,z6])],[(0,[z160,z2,z3,z4,z5,z252]),(0,[z52,z49,z3,z4,z5,z101]),(0,[z108,z1,z49,z3,z5,z6]),(0,[z1,z29,z697,z4,z5,z6]),(0,[z181,z200,z1,z29,z4,z6]),(0,[z1,z2,z3,z163,z5,z53]),(0,[z1527,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1226,z6]),(0,[z2,z14,z4,z5,z6,z293]),(0,[z632,z1,z29,z4,z5,z6]),(0,[z181,z2,z4,z532,z35,z6])],[(0,[z52,z2,z3,z516,z5,z6]),(0,[z1,z2,z3,z4,z5,z1528]),(0,[z1529,z3,z14,z4,z5,z6]),(0,[z181,z1,z29,z4,z71,z6]),(0,[z1,z2,z4,z5,z1530,z6]),(0,[z7,z2,z4,z5,z235,z6]),(0,[z1,z1531,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1507,z6]),(0,[z123,z52,z2,z3,z5,z53]),(0,[z52,z254,z2,z3,z4,z5]),(0,[z1,z1529,z3,z4,z5,z6]),(0,[z160,z495,z2,z3,z4,z5]),(0,[z181,z1,z2,z4,z5,z260])],[(0,[z2,z3,z4,z5,z6,z1532]),(0,[z49,z3,z14,z4,z5,z101]),(0,[z97,z29,z4,z5,z6,z12]),(0,[z1,z2,z3,z4,z1533,z5]),(0,[z2,z3,z4,z1534,z5,z6])],[(0,[z1,z415,z2,z179,z3,z5]),(0,[z52,z29,z3,z34,z5,z6]),(0,[z1,z3,z4,z1535,z5,z6]),(0,[z1,z1536,z2,z3,z4,z5]),(0,[z1537,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1099,z5,z6]),(0,[z1,z3,z4,z932,z5,z251]),(0,[z137,z2,z3,z4,z5,z433]),(0,[z1,z4,z5,z280,z116,z6])],[(0,[z308,z2,z3,z4,z5,z206]),(0,[z52,z2,z5,z280,z6,z53]),(0,[z1,z418,z3,z21,z4,z6]),(0,[z1,z2,z1538,z4,z5,z6]),(0,[z1,z3,z4,z5,z1539,z6]),(0,[z1,z870,z356,z4,z5,z6]),(0,[z1,z2,z4,z5,z1540,z6])],[(0,[z1,z184,z2,z3,z5,z6]),(0,[z1381,z2,z3,z4,z5,z6]),(0,[z48,z3,z4,z234,z62,z6]),(0,[z1,z1541,z3,z4,z5,z6]),(0,[z2,z3,z4,z1542,z5,z6]),(0,[z1103,z1,z233,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1242]),(0,[z1,z49,z3,z5,z347,z6]),(0,[z1,z49,z4,z5,z189,z6]),(0,[z1,z404,z243,z3,z4,z5]),(0,[z159,z1,z396,z2,z3,z6])],[(0,[z52,z2,z175,z3,z5,z6]),(0,[z2,z75,z1323,z3,z5,z6])],[(0,[z159,z52,z2,z3,z403,z6]),(0,[z1,z742,z68,z4,z5,z6]),(0,[z1,z1441,z2,z3,z5,z6]),(0,[z1,z29,z418,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z1543]),(0,[z1,z2,z75,z3,z625,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 465) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 465).take 459) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 924).take 461) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1385).take 200) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1585)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [465, 459, 461, 200] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 61).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 61).take 70).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 131).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 193).take 63).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 256).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 318).take 55).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 373).take 69).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 442).take 64).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 506).take 6).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [61, 70, 62, 63, 62, 55, 69, 64, 6] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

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

end PEqualNP.Outside.L_meta_91428

theorem PEqualNP.Outside.L_meta_91428 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3900737664 * 2 ^ 32 + 2692743168) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3900737664 * 2 ^ 32 + 2692743168) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91428.solve