import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85601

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
  Nat.testBit (4008241312 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x061b85b661f10da0#64 ++ 0x080c370b6cc3e21b#64 ++ 0x8e3f8ffee3f11fb5#64 ++ 0xfd1c7f1ffdc7e23f#64 : BitVec 256),
   (0x30c5b2f02c376290#64 ++ 0x10618b65e0586ec5#64 ++ 0x71c7f3f13c7fe3de#64 ++ 0xfee38fe7e278ffc7#64 : BitVec 256),
   (0x8168585bc05bb408#64 ++ 0x0702d0b0b780b768#64 ++ 0x81f87c7fc07ffc1f#64 ++ 0x5f03f0f8ff80fff8#64 : BitVec 256),
   (0xda006f019680db04#64 ++ 0x63b400de032d01b6#64 ++ 0xfe007f81ff81ffe7#64 ++ 0xeffc00ff03ff03ff#64 : BitVec 256),
   (0xedbe8001fb6c0002#64 ++ 0xa7db7d0003f6d800#64 ++ 0xffff8001fffe0078#64 ++ 0x77ffff0003fffc00#64 : BitVec 256),
   (0xfff77fec00000001#64 ++ 0xdbffeeffd8000000#64 ++ 0xfffffffe00000000#64 ++ 0x7bfffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z1 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z2 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z3 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z4 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z5 : W := mkw 0xf9e47a480c066211 0xd3f3c8f490180cc4 0x71c070011c0ee04a 0x02e380e002381dc0

def z6 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z7 : W := mkw 0x000080102c376290 0x0000010020586ec5 0x000000013c7fe3de 0x840000000278ffc7

def z8 : W := mkw 0x8160584800000000 0x0302c0b090000000 0x81f87c7e00000000 0x5b03f0f8fc000000

def z9 : W := mkw 0xe9a400019a0c0002 0xa7d3480003341800 0x71c000011c0e0048 0x02e3800002381c00

def z10 : W := mkw 0xefbf85b7fbfd0da2 0xafdf7f0b6ff7fa1b 0xffff8fffffff1ffd 0xffffff1ffffffe3f

def z11 : W := mkw 0x061a050641c00d20 0x080c340a0c83801a 0x8e380f8ee3811fa5 0xed1c701f1dc7023f

def z12 : W := mkw 0x2084800028240000 0x0041090000504800 0x71c780013c7e0058 0x76e38f000278fc00

def z13 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x01ff807e00000000 0x1003ff00fc000000

def z14 : W := mkw 0x0128000040480000 0x0402500000809000 0x01f80000007e0018 0x1003f0000000fc00

def z15 : W := mkw 0xcf324d0d92809905 0xeb9e649a1b250132 0x8e380c0ec3801c21 0x011c70181d870038

def z16 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z17 : W := mkw 0x061305a400000000 0x080c260b48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z18 : W := mkw 0x061385a421a009a0 0x080c270b48434013 0x0e078380238003a0 0xa01c0f0700470007

def z19 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x01f8707f007ee01a 0x1203f0e0fe00fdc0

def z20 : W := mkw 0xefb705a400000000 0x8bdf6e0b48000000 0xffff8ffe00000000 0x7bffff1ffc000000

def z21 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x00000000e3f11fb5 0x8400000001c7e23f

def z22 : W := mkw 0xfff7fffc2c376291 0xdbffeffff8586ec5 0xffffffff3c7fe3de 0xfffffffffe78ffc7

def z23 : W := mkw 0x0532000c00000001 0x880a640018000000 0x0038000e00000000 0x000070001c000000

def z24 : W := mkw 0x000100b6001104a0 0x080002016c002209 0x0000007e00000000 0x00000000fc000000

def z25 : W := mkw 0xca00050192800900 0x2394000a03250012 0xfe000f81ff811fe5 0xeffc001f03ff023f

def z26 : W := mkw 0x00088012617104a0 0x0000110024c2e209 0x0000000000700010 0x000000000000e000

def z27 : W := mkw 0x1200270004804b04 0x4024004e00090096 0x0000038000000380 0x8000000700000007

def z28 : W := mkw 0xfe96ef01bfa4db06 0xe3fd2dde037f49b6 0xfe07ff81ff81ffe7 0xeffc0fff03ff03ff

def z29 : W := mkw 0xf8c5b2f1be376290 0x33f18b65e37c6ec5 0xffc7f3f1ffffe3fe 0xffff8fe7e3ffffc7

def z30 : W := mkw 0xe9a4000000000000 0x83d3480000000000 0x71c0000000000000 0x02e3800000000000

def z31 : W := mkw 0xedb6000000000000 0x83db6c0000000000 0xffff800000000000 0x73ffff0000000000

def z32 : W := mkw 0x8000480180009000 0x0300009003000120 0x80007c01c001fc07 0x4f0000f8038003f8

def z33 : W := mkw 0xdb687f5bd6dbff0c 0x67b6d0feb7adb7fe 0xfff87fffffffffff 0xfffff0ffffffffff

def z34 : W := mkw 0xffff7fffc05bb409 0xdffffeffff80b768 0xffffffffc07ffc1f 0x7fffffffff80fff8

def z35 : W := mkw 0x4c12000013000002 0xa098240000260000 0x0e00000003800020 0x001c000000070000

def z36 : W := mkw 0xb0c5faf1ac37f290 0x13618bf5e3586fe5 0xf1c7fff1fc7fffdf 0xffe38fffe3f8ffff

def z37 : W := mkw 0x30c532e004004200 0x10618a65c0080084 0x71c7f3f13c01e3c6 0xfee38fe7e27803c7

def z38 : W := mkw 0xffffffedfb6c0003 0xffffffffdbf6d800 0xfffffffffffe0078 0x7ffffffffffffc00

def z39 : W := mkw 0x36dfb7f66df76fb0 0x186dbf6fecdbeedf 0xffffffffffffffff 0xffffffffffffffff

def z40 : W := mkw 0x041a800061600000 0x0008350000c2c000 0x8e3f8000e3f00030 0x751c7f0001c7e000

def z41 : W := mkw 0x104132f004136290 0x10208265e00826c5 0x000073f00001e386 0x880000e7e00003c7

def z42 : W := mkw 0x6e9785a43ba409a2 0xa8dd2f0b48774813 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z43 : W := mkw 0x8169d8fbe07bb488 0x0702d3b1f7c0f769 0x81ffffffe07fff9f 0xff03ffffffc0ffff

def z44 : W := mkw 0x3085a2a02c244290 0x10610b4540584885 0x700783803c0003c0 0xa0e00f0700780007

def z45 : W := mkw 0x000000000c066210 0x0000000000180cc4 0x000000011c0ee04a 0x0000000002381dc0

def z46 : W := mkw 0x0200050000800900 0x0004000a00010012 0x8e000f80e3811fa5 0xed1c001f01c7023f

def z47 : W := mkw 0xfdf77aec00000001 0xdbfbeef5d8000000 0x71fff07e00000000 0x12e3ffe0fc000000

def z48 : W := mkw 0x7c97a2a03f244292 0xb0f92f45407e4885 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z49 : W := mkw 0xc800000192000000 0x2390000003240000 0xfe000001ff800060 0x67fc000003ff0000

def z50 : W := mkw 0xb1ed7afbc05bb408 0x1763daf5f780b768 0xf1ffffffc07ffc1f 0x7fe3ffffff80fff8

def z51 : W := mkw 0x00088013fb7fb40a 0x2400110027f6ff68 0x00000001fffffc7f 0x0400000003fffff8

def z52 : W := mkw 0x804058518013b000 0x030080b0a3002760 0x81c07c71c07ffc1f 0x5f0380f8e380fff8

def z53 : W := mkw 0x20c590f028372090 0x10418b21e0506e41 0x01c78070007e0018 0x10038f00e000fc00

def z54 : W := mkw 0x7e9727a400000001 0xd8fd2e4f48000000 0x7e07838000000000 0x20fc0f0700000000

def z55 : W := mkw 0x1000a2102c376290 0x0020014420586ec5 0x700073813c7fe3de 0xeee000e70278ffc7

def z56 : W := mkw 0x0048105240532400 0x00009020a480a648 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z57 : W := mkw 0xfff77fec00800901 0xdbffeeffd8010012 0xfffffffee3811fa5 0xfffffffffdc7023f

def z58 : W := mkw 0xde1befb7f7f1dfa4 0x6bbc37df6fefe3bf 0xfe3ffffffff1fff7 0xfffc7fffffffe3ff

def z59 : W := mkw 0xd9687a5bd65bf60c 0x67b2d0f4b7acb7ec 0xf1f87c7fdc7ffc5f 0x5fe3f0f8ffb8fff8

def z60 : W := mkw 0x161ba7b665f14fa0 0x082c374f6ccbe29f 0xfe3ffffffff1fff7 0xfffc7fffffffe3ff

def z61 : W := mkw 0xca004d0192809904 0x6394009a03250132 0xfe000c01ff801c61 0x67fc001803ff0038

def z62 : W := mkw 0xa5f758ec00000001 0x9b4beeb1d8000000 0x81fffc7e00000000 0x5b03fff8fc000000

def z63 : W := mkw 0x7e9727a400000001 0xd8fd2e4f48000000 0xfe3f8ffe00000000 0x79fc7f1ffc000000

def z64 : W := mkw 0xb1edfafbec7ff698 0x1763dbf5f7d8ffed 0xf1fffffffc7fffdf 0xffe3fffffff8ffff

def z65 : W := mkw 0xfdffb2f1ff7f6292 0xb7fbff65e3fefec5 0xfffff3f1ffffe3fe 0xffffffe7e3ffffc7

def z66 : W := mkw 0xda086f13d6d1df04 0x63b410de27ada3be 0xfe387ffffff1fff7 0xfffc70ffffffe3ff

def z67 : W := mkw 0x0008800061600000 0x0000110000c2c000 0x00000000e3f00030 0x0400000001c7e000

def z68 : W := mkw 0x7ed77fec00000001 0xd8fdaeffd8000000 0x7e07fffe00000000 0x28fc0ffffc000000

def z69 : W := mkw 0xfffffffe61f10da1 0xdbfffffffcc3e21b 0xfffffffee3f11fb5 0xfffffffffdc7e23f

def z70 : W := mkw 0x26df95f669f72db0 0x184dbf2becd3ee5b 0x8fff8ffee3ff1fbd 0xfd1fff1ffdc7fe3f

def z71 : W := mkw 0xe9e458499a0eb00a 0xa7d3c8b093341d60 0x71c070011c0ee04a 0x02e380e002381dc0

def z72 : W := mkw 0x00088001ffecdb06 0x2400110003ffd9b6 0x00000001ffffffff 0x8400000003ffffff

def z73 : W := mkw 0x93697fffc05bb409 0x5f26d2ffff80b768 0x81f87fffc07ffc1f 0x5f03f0ffff80fff8

def z74 : W := mkw 0xda01efb1b6b1db84 0x63b403df636d63b7 0xfe07fff1fff1fff7 0xfffc0fffe3ffe3ff

def z75 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xfe007c01df80fc63 0x03fc00f803bf01f8

def z76 : W := mkw 0x0612050400000000 0x080c240a08000000 0x8e380c0e00000000 0x011c70181c000000

def z77 : W := mkw 0x12006f000480db04 0x402400de000901b6 0x70007f813c01ffc7 0xeee000ff027803ff

def z78 : W := mkw 0x061b85b6617104a0 0x080c370b6cc2e209 0x8e3f8ffe00700010 0x791c7f1ffc00e000

def z79 : W := mkw 0x165bfffe61f10da1 0x582cb7fffcc3e21b 0x8e3ffffee3f11fb5 0xfd1c7ffffdc7e23f

def z80 : W := mkw 0xffff7ffe40510401 0xdbfffefffc80a208 0xfffffffec0711c15 0x7ffffffffd80e238

def z81 : W := mkw 0x00088013e1fbbda8 0x0400110027c3f77b 0x00000001e3ffffbf 0x8400000003c7ffff

def z82 : W := mkw 0x020105b600910da0 0x0804020b6c01221b 0x00000ffe00011f85 0x8800001ffc00023f

def z83 : W := mkw 0x6c9680003b240002 0xa0d92d0000764800 0x7fc780013ffe0078 0x76ff8f00027ffc00

def z84 : W := mkw 0x8128480bc0489408 0x0702509017809128 0x80380c0ec0001c01 0x010070181d800038

def z85 : W := mkw 0x20c590f02c376290 0x10418b21e0586ec5 0x01c780713c7fe3de 0x94038f00e278ffc7

def z86 : W := mkw 0xfff7ffec2c244291 0xdbffefffd8584885 0xfffffffe3c0003c0 0xfbfffffffc780007

def z87 : W := mkw 0xfff7ffec28240001 0xdbffefffd8504800 0xffffffff3c7e0058 0x7ffffffffe78fc00

def z88 : W := mkw 0x20c590f028372090 0x10418b21e0506e41 0x01c7f071007fe01e 0x5e038fe0e200ffc0

def z89 : W := mkw 0xa5be8001e96c0002 0x874b7d0003d2d800 0x81ff8001c07e0018 0x5703ff000380fc00

def z90 : W := mkw 0x12417ffe0013b409 0x582482fffc002768 0x00007ffe0001fc07 0x080000fffc0003f8

def z91 : W := mkw 0xedf710ec00000001 0x9bdbee21d8000000 0xffff807e00000000 0x73ffff00fc000000

def z92 : W := mkw 0x8160585b801bb408 0x0702c0b0b7003768 0x01c07c7f000ffc0f 0x0a0380f8fe001ff8

def z93 : W := mkw 0xb1e57ae800000000 0x1363caf5d0000000 0xf1fffffe00000000 0x7be3fffffc000000

def z94 : W := mkw 0xfff77ffe0013b409 0xdbffeefffc002768 0xfffffffe0001fc07 0x7bfffffffc0003f8

def z95 : W := mkw 0x000180b020310080 0x0000030160406201 0x000783f020710394 0xfc000f07e040e207

def z96 : W := mkw 0xce1a4d07d3c09d24 0x6b9c349a0fa7813a 0x8e380c0ec3801c21 0x011c70181d870038

def z97 : W := mkw 0x81280013c0590400 0x070250002780b208 0x81f80c7fc07f1c1d 0x5f03f018ff80fe38

def z98 : W := mkw 0xcf3a0507d3c80d22 0xaf9e740a0fa7901a 0x8e380c0ec3801c21 0x011c70181d870038

def z99 : W := mkw 0xedfed85bfb7fb40a 0xa7dbfdb0b7f6ff68 0xfffffc7ffffffc7f 0x7ffffff8fffffff8

def z100 : W := mkw 0x877bddffe1fbbda8 0x0f0ef7bbffc3f77b 0x8fffffffe3ffffbf 0xff1fffffffc7ffff

def z101 : W := mkw 0x27f715ec00000001 0x984fee2bd8000000 0x8fff8ffe00000000 0x791fff1ffc000000

def z102 : W := mkw 0xd8006a019600d204 0x63b000d4032c01a4 0x700070011c00e042 0x02e000e0023801c0

def z103 : W := mkw 0xa1ac8001e86c0000 0x0743590003d0d800 0xf1ff8001fc7e0058 0x77e3ff0003f8fc00

def z104 : W := mkw 0x877bddfe61f10da0 0x0b0ef7bbfcc3e21b 0x8ffffffee3f11fb5 0xff1ffffffdc7e23f

def z105 : W := mkw 0xde1befb661f10da0 0x4bbc37df6cc3e21b 0xfe3ffffee3f11fb5 0xfffc7ffffdc7e23f

def z106 : W := mkw 0x01601048000a2008 0x0402c02090001440 0x01c00000000e0008 0x0003800000001c00

def z107 : W := mkw 0xde136fa400000000 0x4bbc26df48000000 0xfe3ffffe00000000 0x7bfc7ffffc000000

def z108 : W := mkw 0x0168105a405b2408 0x0402d020b480b648 0x01f8007e007e0018 0x1003f000fc00fc00

def z109 : W := mkw 0x1000220004004200 0x0020004400080084 0x700073813c01e3c6 0xeee000e7027803c7

def z110 : W := mkw 0x0040585a0013b408 0x000080b0b4002768 0x00007c7e0001fc07 0x080000f8fc0003f8

def z111 : W := mkw 0x6c9680003b240002 0xa0d92d0000764800 0x7e0780003f800060 0x20fc0f00007f0000

def z112 : W := mkw 0x93617fec00000001 0x5b26c2ffd8000000 0x81f87ffe00000000 0x5b03f0fffc000000

def z113 : W := mkw 0x20c510e000000000 0x10418a21c0000000 0x01c7807000000000 0x10038f00e0000000

def z114 : W := mkw 0x0000800020200000 0x0000010000404000 0x0007800020700010 0x74000f000040e000

def z115 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0x7e0073813f80e3e2 0xa2fc00e7027f01c7

def z116 : W := mkw 0x004058480002b008 0x000080b090000560 0x000070000000e002 0x000000e0000001c0

def z117 : W := mkw 0x6dbe80007b6c0002 0xa4db7d0000f6d800 0x7fff80003ffe0078 0x30ffff00007ffc00

def z118 : W := mkw 0xfdf7b2f02c376290 0x93fbef65e0586ec5 0xfffff3f13c7fe3de 0xffffffe7e278ffc7

def z119 : W := mkw 0xdb607f49968afb0c 0x67b6c0fe932d15f6 0xffc07f81ff8fffef 0xefff80ff03ff1fff

def z120 : W := mkw 0x34dfb2f06d776290 0x1069bf65e0daeec5 0xfffff3f1ffffe3fe 0xffffffe7e3ffffc7

def z121 : W := mkw 0xe9ac8001fb6c0002 0xa7d3590003f6d800 0x71c00001fffe0078 0x06e3800003fffc00

def z122 : W := mkw 0x21e4104800000001 0x9043c82090000000 0x01c0000000000000 0x0003800000000000

def z123 : W := mkw 0x0000801020310080 0x0000010020406201 0x0000000020710394 0x840000000040e207

def z124 : W := mkw 0x0008001240510400 0x000010002480a208 0x80380c7ec0711c15 0x5d007018fd80e238

def z125 : W := mkw 0xca004d0192809904 0x6394009a03250132 0x8e000c00c3801c21 0x011c001801870038

def z126 : W := mkw 0xcd3a0001d3480002 0xa79a740003a69000 0x8e380000c3800020 0x011c700001870000

def z127 : W := mkw 0x02004d0c00000001 0x4804009a18000000 0x00000c0e00000000 0x000000181c000000

def z128 : W := mkw 0x061385b621b10da0 0x080c270b6c43621b 0x0e078ffe23811fa5 0xa81c0f1ffc47023f

def z129 : W := mkw 0xfff77fec04004201 0xdbffeeffd8080084 0xffffffff3c01e3c6 0xfffffffffe7803c7

def z130 : W := mkw 0xfedffff7fff7ffb4 0x7bfdbfffefffefff 0xffffffffffffffff 0xffffffffffffffff

def z131 : W := mkw 0x000000019600d204 0x20000000032c01a4 0x000000011c00e042 0x00000000023801c0

def z132 : W := mkw 0x1041b2f024336290 0x10208365e04866c5 0x0007f3f02071e396 0xfc000fe7e040e3c7

def z133 : W := mkw 0xd8006a019680db04 0x63b000d4032d01b6 0x70007001ff81ffe7 0x86e000e003ff03ff

def z134 : W := mkw 0xfac5fff1beb7fb94 0x73f58bffe37d6ff7 0xffc7fff1ffffffff 0xffff8fffe3ffffff

def z135 : W := mkw 0x8120000000000000 0x0302400000000000 0x81f8000000000000 0x5303f00000000000

def z136 : W := mkw 0x2084000008040000 0x0041080000100800 0x71c000011c0e0048 0x02e3800002381c00

def z137 : W := mkw 0x00088013fbfd0da2 0x2400110027f7fa1b 0x00000001ffff1ffd 0x8400000003fffe3f

def z138 : W := mkw 0x061305a400000000 0x080c260b48000000 0x0e07838000000000 0x201c0f0700000000

def z139 : W := mkw 0x25fe905a697f240a 0x844bfd20b4d2fe48 0x01ff807e007e0018 0x1003ff00fc00fc00

def z140 : W := mkw 0xdb607f499680db04 0x63b6c0fe932d01b6 0xfff87fffff81ffe7 0xfffff0ffffff03ff

def z141 : W := mkw 0x12006f000480db04 0x402400de000901b6 0x00007f800001ff87 0x880000ff000003ff

def z142 : W := mkw 0xfff77fec0480db05 0xdbffeeffd80901b6 0xfffffffe0001ff87 0xfbfffffffc0003ff

def z143 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z144 : W := mkw 0x81280001c0480000 0x0702500003809000 0x81f80001c07e0018 0x5703f0000380fc00

def z145 : W := mkw 0x12006f0000000000 0x402400de00000000 0x00007f8000000000 0x080000ff00000000

def z146 : W := mkw 0x30c432400c066210 0x1061886480180cc4 0x71c070011c0ee04a 0x02e380e002381dc0

def z147 : W := mkw 0xfff77fec0c066211 0xdbffeeffd8180cc4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z148 : W := mkw 0x0000001200110400 0x0000000024002208 0x00000c7e00011c05 0x08000018fc000238

def z149 : W := mkw 0x020105a4008009a0 0x0804020b48010013 0x0000038000000380 0x8000000700000007

def z150 : W := mkw 0x81605849800ab008 0x0702c0b093001560 0x01c07001000ee00a 0x020380e002001dc0

def z151 : W := mkw 0x041300a400000000 0x0808260148000000 0x003f807e00000000 0x10007f00fc000000

def z152 : W := mkw 0x0040105000132000 0x00008020a0002640 0x01c07071007fe01e 0x5e0380e0e200ffc0

def z153 : W := mkw 0x30c532e000000000 0x10618a65c0000000 0x71c7f3f000000000 0x7ae38fe7e0000000

def z154 : W := mkw 0x00080012405b2408 0x040010002480b648 0x00000000007e0018 0x000000000000fc00

def z155 : W := mkw 0xf9e432419e0e6212 0xb7f3c864833c1cc4 0x71c070011c0ee04a 0x02e380e002381dc0

def z156 : W := mkw 0x000000019680db04 0x20000000032d01b6 0x00000001ff81ffe7 0x8400000003ff03ff

def z157 : W := mkw 0x27ff95fe61f10da1 0x984fff2bfcc3e21b 0x8fff8ffee3f11fb5 0xfd1fff1ffdc7e23f

def z158 : W := mkw 0xf9e57ae800000001 0xd3f3caf5d0000000 0x71c7f3f000000000 0x7ae38fe7e0000000

def z159 : W := mkw 0x30c432400c066210 0x1061886480180cc4 0x71c073813c0fe3ce 0xeee380e702781fc7

def z160 : W := mkw 0x3697a7a42da44bb0 0x186d2f4f485b4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z161 : W := mkw 0xfffffffe6df76fb1 0xdbfffffffcdbeedf 0xffffffffffffffff 0xffffffffffffffff

def z162 : W := mkw 0xca004d0192809904 0x6394009a03250132 0x8e000f80e3811fa5 0xed1c001f01c7023f

def z163 : W := mkw 0x82004d0180809900 0x0304009a03010132 0x8e007f81e381ffa7 0xef1c00ff03c703ff

def z164 : W := mkw 0x87735dec00000000 0x0b0ee6bbd8000000 0x8ffffffe00000000 0x7b1ffffffc000000

def z165 : W := mkw 0x020105a400000000 0x0804020b48000000 0x00000ffe00000000 0x0800001ffc000000

def z166 : W := mkw 0xcf324d0c00000001 0xcb9e649a18000000 0x8e380c0e00000000 0x011c70181c000000

def z167 : W := mkw 0xb1e5faf82c376290 0x1363cbf5f0586ec5 0xf1ffffff3c7fe3de 0xffe3fffffe78ffc7

def z168 : W := mkw 0x80084813c05bb408 0x070010902780b768 0x80007c01c07ffc1f 0x4f0000f80380fff8

def z169 : W := mkw 0xf9e47a4800000001 0xd3f3c8f490000000 0x71c0700000000000 0x02e380e000000000

def z170 : W := mkw 0x0000480000009000 0x0000009000000120 0x00007c000001fc07 0x080000f8000003f8

def z171 : W := mkw 0xda407f5b9693ff0c 0x63b480feb72d27fe 0xfe007fffff81ffe7 0xeffc00ffffff03ff

def z172 : W := mkw 0x21ed90fa687f2498 0x1443db21f4d0fe49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z173 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0x8e007f80c381ffa7 0x891c00ff018703ff

def z174 : W := mkw 0xfff7fffdbeb7fb95 0xfbffeffffb7d6ff7 0xffffffffffffffff 0xffffffffffffffff

def z175 : W := mkw 0xedbe0001db4c0002 0xa7db7c0003b69800 0xfff80001df8e0068 0x03fff00003bf1c00

def z176 : W := mkw 0x6c9e80007b640002 0xa0d93d0000f6c800 0xfe3f8000fff00070 0x75fc7f0001ffe000

def z177 : W := mkw 0x1001a2b024314280 0x0020034560486285 0x7007f3f13c71e3d6 0xfee00fe7e278e3c7

def z178 : W := mkw 0x16537fec00000001 0x582ca6ffd8000000 0x8e3ffffe00000000 0x791c7ffffc000000

def z179 : W := mkw 0xffbeef01ffecdb06 0xe7ff7dde03ffd9b6 0xffffff81ffffffff 0xffffffff03ffffff

def z180 : W := mkw 0x249700a400000001 0x98492e0148000000 0x0007800000000000 0x00000f0000000000

def z181 : W := mkw 0x000180a020200080 0x0000030140404001 0x0007838020000380 0xa0000f0700400007

def z182 : W := mkw 0x00088001fb6c0002 0x2400110003f6d800 0x00000001fffe0078 0x0400000003fffc00

def z183 : W := mkw 0x12417fec0480db05 0x582482ffd80901b6 0x00007ffe0001ff87 0x880000fffc0003ff

def z184 : W := mkw 0xf9e47a499a0c0003 0xf7f3c8f493341800 0x71c070011c0e0048 0x02e380e002381c00

def z185 : W := mkw 0x1000220004004200 0x0020004400080084 0x700003803c0003c0 0xa0e0000700780007

def z186 : W := mkw 0x100022019680db04 0x20200044032d01b6 0x70007381ff81ffe7 0xeee000e703ff03ff

def z187 : W := mkw 0x20c590f028372090 0x10418b21e0506e41 0x01c783f0207f039c 0xfc038f07e040fe07

def z188 : W := mkw 0xeff75dec00000001 0xdbdfeebbd8000000 0x8fff8c7e00000000 0x111fff18fc000000

def z189 : W := mkw 0x5a00270016804b04 0x60b4004e002d0096 0x7e0003803f8003e0 0xa0fc0007007f0007

def z190 : W := mkw 0xcd3a8001f3680002 0xa79a750003e6d000 0x8e3f8000e3f00030 0x751c7f0001c7e000

def z191 : W := mkw 0xfa85efa1bea4db94 0x73f50bdf437d49b7 0xfe07ff81ff81ffe7 0xeffc0fff03ff03ff

def z192 : W := mkw 0x004090502c376290 0x00008120a0586ec5 0x01c070713c7fe3de 0xde0380e0e278ffc7

def z193 : W := mkw 0xf9e5faf82c376291 0xd3f3cbf5f0586ec5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z194 : W := mkw 0xfffffff1fffffb96 0xf7ffffffe3fffff7 0xfffffff1ffffffff 0xffffffffe3ffffff

def z195 : W := mkw 0x041b80b6617104a0 0x080837016cc2e209 0x003f83fe20710394 0xfc007f07fc40e207

def z196 : W := mkw 0x041b80b6617104a0 0x080837016cc2e209 0x003f807e00700010 0x10007f00fc00e000

def z197 : W := mkw 0xefb64d0c00000001 0xcbdf6c9a18000000 0xffff8c0e00000000 0x73ffff181c000000

def z198 : W := mkw 0x7e97a7a421a009a1 0xd8fd2f4f48434013 0x7e078380238003a0 0xa0fc0f0700470007

def z199 : W := mkw 0x81605849800ab008 0x0702c0b093001560 0x81f87c7f000ee00a 0x5b03f0f8fe001dc0

def z200 : W := mkw 0xfff7fffc20310081 0xdbffeffff8406201 0xfffffffe20710394 0xfffffffffc40e207

def z201 : W := mkw 0xda006f0000000000 0x43b400de00000000 0xfe007f8000000000 0x6bfc00ff00000000

def z202 : W := mkw 0xfbe47f499680db05 0xf3f7c8fe932d01b6 0xffc07f81ff81ffe7 0xefff80ff03ff03ff

def z203 : W := mkw 0xedfe9051fb7f2002 0xa7dbfd20a3f6fe40 0xfffff071ffffe07e 0x7fffffe0e3ffffc0

def z204 : W := mkw 0x00088011ff7f6292 0x2400110023fefec5 0x00000001ffffe3fe 0x8400000003ffffc7

def z205 : W := mkw 0x8168585a40510400 0x0302d0b0b480a208 0x81f87c7ec0711c15 0x5f03f0f8fd80e238

def z206 : W := mkw 0x0412000000000000 0x0008240000000000 0x8e3f800000000000 0x711c7f0000000000

def z207 : W := mkw 0xfdfffafbff7ff69a 0xb7fbfff5f7feffed 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0xfac57fe19680db04 0x73f58affc32d01b6 0xffc7fff1ff81ffe7 0xffff8fffe3ff03ff

def z209 : W := mkw 0xf9e47a49800ab009 0xd7f3c8f493001560 0x71c07001000ee00a 0x02e380e002001dc0

def z210 : W := mkw 0x124137f604936fb0 0x1824826fec0926df 0x00007ffe0001ff87 0x880000fffc0003ff

def z211 : W := mkw 0x21a40000080c0002 0x8443480000101800 0x01c00000000e0008 0x0003800000001c00

def z212 : W := mkw 0xdb687f5bc05bb408 0x47b6d0feb780b768 0xfff87fffc07ffc1f 0x7ffff0ffff80fff8

def z213 : W := mkw 0x10006a000400d204 0x402000d4000801a4 0x000070000000e002 0x000000e0000001c0

def z214 : W := mkw 0x30c4b2502c376290 0x10618964a0586ec5 0x71c070013c7fe3de 0x86e380e00278ffc7

def z215 : W := mkw 0x0000000192809904 0x2000000003250132 0x00000000c3801c21 0x0000000001870038

def z216 : W := mkw 0x0048585bc05bb408 0x040090b0b780b768 0x00007c7fc07ffc1f 0x0c0000f8ff80fff8

def z217 : W := mkw 0x061b85a461600000 0x080c370b48c2c000 0x8e3f8ffee3f00030 0x7d1c7f1ffdc7e000

def z218 : W := mkw 0x1200270004804b00 0x0024004e00090096 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z219 : W := mkw 0x83685d5bc0dbbd08 0x0706d0bab781b77a 0x8ff87fffe3ffffbf 0xff1ff0ffffc7ffff

def z220 : W := mkw 0xfbe47f4800000001 0xd3f7c8fe90000000 0xffc07f8000000000 0x6bff80ff00000000

def z221 : W := mkw 0x208580b028350080 0x00410b0160506a01 0x71c783f13c7f03dc 0xfee38f07e278fe07

def z222 : W := mkw 0xffb76fac00000001 0xdbff6edf58000000 0xfe3f8f8e00000000 0x21fc7f1f1c000000

def z223 : W := mkw 0x000980b260710480 0x0000130164c0e209 0x803f8ffee0711f95 0xfd007f1ffdc0e23f

def z224 : W := mkw 0xcd3a0001d3480002 0xa79a740003a69000 0x8ff80001c3fe0038 0x571ff0000387fc00

def z225 : W := mkw 0x8168584bc0489408 0x0702d0b097809128 0x81f87c7ec0001c01 0x5b03f0f8fd800038

def z226 : W := mkw 0xedbe0001d3480002 0xa7db7c0003a69000 0xffff8000c3800020 0x73ffff0001870000

def z227 : W := mkw 0xedf6584800000000 0x83dbecb090000000 0xfffffc7e00000000 0x7bfffff8fc000000

def z228 : W := mkw 0x25ff90ec696c0003 0x9c4bff21d8d2d800 0x01ff807e007e0018 0x1003ff00fc00fc00

def z229 : W := mkw 0xcf3b85b7f3f90da2 0xaf9e770b6fe7f21b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z230 : W := mkw 0x8128481bc05bb408 0x070250903780b768 0x80380c0fc07ffc1f 0x050070181f80fff8

def z231 : W := mkw 0xfac57fe000000000 0x53f58affc0000000 0xffc7fff000000000 0x7bff8fffe0000000

def z232 : W := mkw 0xda417fec00000001 0x5bb482ffd8000000 0xfe007ffe00000000 0x6bfc00fffc000000

def z233 : W := mkw 0x061305a400800900 0x080c260b48010012 0x8e3f8ffee3811fa5 0xfd1c7f1ffdc7023f

def z234 : W := mkw 0x90006a018400d200 0x032000d4030801a4 0xf0007f81fc01ffc7 0xefe000ff03f803ff

def z235 : W := mkw 0x1040325004136200 0x00208064a00826c4 0x71c073f13c7fe3de 0xfee380e7e278ffc7

def z236 : W := mkw 0xfff77fec16804b05 0xfbffeeffd82d0096 0xfffffffe3f8003e0 0xfbfffffffc7f0007

def z237 : W := mkw 0xc9280001d2480000 0x2792500003a49000 0xfff80001fffe0078 0x77fff00003fffc00

def z238 : W := mkw 0x8160584980009000 0x0302c0b093000120 0x81f87c7fc001fc07 0x5f03f0f8ff8003f8

def z239 : W := mkw 0x877b5dffc05bb408 0x0f0ef6bbff80b768 0x8fffffffc07ffc1f 0x7f1fffffff80fff8

def z240 : W := mkw 0xedbe8000696c0002 0x87db7d0000d2d800 0xffff8000007e0018 0x73ffff000000fc00

def z241 : W := mkw 0x0200050000800900 0x0004000a00010012 0x00000f8000011f85 0x8800001f0000023f

def z242 : W := mkw 0xfffffffffb7fb40b 0xfffffffffff6ff68 0xfffffffffffffc7f 0x7ffffffffffffff8

def z243 : W := mkw 0x30c5fafa2c37f698 0x10618bf5f4586fed 0x71c7ffff3c7fffdf 0xfee38ffffe78ffff

def z244 : W := mkw 0xcf3a4d0dd3480003 0xef9e749a1ba69000 0x8e380c0ec3800020 0x011c70181d870000

def z245 : W := mkw 0xedbe8013fb7d0402 0xa7db7d0027f6fa08 0xffff8c7fffff1c7d 0x7fffff18fffffe38

def z246 : W := mkw 0x10417afa0413f698 0x102082f5f40827ed 0x00007ffe0001ff87 0x880000fffc0003ff

def z247 : W := mkw 0x000000019a0c0002 0x2400000003341800 0x000000011c0e0048 0x0000000002381c00

def z248 : W := mkw 0xfa84ef01bea4db04 0x63f509de037d49b6 0xffc7ff81ffffffff 0xffff8fff03ffffff

def z249 : W := mkw 0xfffffffff7f1dfa5 0xfbffffffffefe3bf 0xfffffffffff1fff7 0xffffffffffffe3ff

def z250 : W := mkw 0xcd3a0001d3480002 0xa79a740003a69000 0xfe380001ff800060 0x67fc700003ff0000

def z251 : W := mkw 0x25be8000696c0002 0x844b7d0000d2d800 0x01ff8000007e0018 0x1003ff000000fc00

def z252 : W := mkw 0x00088013f7f1dfa4 0x2000110027efe3bf 0x00000001fff1fff7 0x8400000003ffe3ff

def z253 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x7007f3f03c01e3c6 0xa8e00fe7e07803c7

def z254 : W := mkw 0xcf334dac00000001 0xcb9e669b58000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z255 : W := mkw 0xedfed849fb6eb00a 0xa7dbfdb093f6dd60 0xfffff001fffee07a 0x77ffffe003fffdc0

def z256 : W := mkw 0x37f77fec00000001 0xd86feeffd8000000 0x01fffffe00000000 0x1803fffffc000000

def z257 : W := mkw 0x5a00270016804b04 0x60b4004e002d0096 0xfe000f80ff811fe5 0xedfc001f01ff023f

def z258 : W := mkw 0x053a000041480002 0x840a740000829000 0x0038000000000000 0x0000700000000000

def z259 : W := mkw 0x061385b420310080 0x080c270b68406201 0x8e3f8ffe20710394 0xfd1c7f1ffc40e207

def z260 : W := mkw 0xa5fed85be97fb40a 0x874bfdb0b7d2ff68 0x81fffc7fc07ffc1f 0x5f03fff8ff80fff8

def z261 : W := mkw 0x0200050600800d20 0x0804000a0c01001a 0x00000c0e00001c01 0x000000181c000038

def z262 : W := mkw 0x25be8000696c0002 0x844b7d0000d2d800 0x8fff8000e3fe0038 0x751fff0001c7fc00

def z263 : W := mkw 0x12417ffe00910da1 0x582482fffc01221b 0x00007ffe00011f85 0x880000fffc00023f

def z264 : W := mkw 0x7ac5b7f03eb76b94 0x70f58b6fe07d6ed7 0x7fc7f3f13fffe3fe 0xfeff8fe7e27fffc7

def z265 : W := mkw 0x7e9fa7b661f10da1 0xd8fd3f4f6cc3e21b 0xfe3f8ffee3f11fb5 0xfdfc7f1ffdc7e23f

def z266 : W := mkw 0x041b80b661f10da0 0x080837016cc3e21b 0x003f807ee3f11fb5 0x94007f00fdc7e23f

def z267 : W := mkw 0xfac5fff02c376290 0x53f58bffe0586ec5 0xffc7fff13c7fe3de 0xffff8fffe278ffc7

def z268 : W := mkw 0x36d7b7f42db76bb0 0x186daf6fe85b6ed7 0x7fc7f3f13fffe3fe 0xfeff8fe7e27fffc7

def z269 : W := mkw 0x25bf80b6697d04a2 0x8c4b7f016cd2fa09 0x01ff807e007e0018 0x1003ff00fc00fc00

def z270 : W := mkw 0xfff77ffe00910da1 0xdbffeefffc01221b 0xfffffffe00011f85 0xfbfffffffc00023f

def z271 : W := mkw 0xf9ec7a5bc05bb409 0xd7f3d8f4b780b768 0xf1f87c7fc07ffc1f 0x5fe3f0f8ff80fff8

def z272 : W := mkw 0x00088013ec7ff698 0x0400110027d8ffed 0x00000001fc7fffdf 0x8400000003f8ffff

def z273 : W := mkw 0x30c5b2e02c266290 0x10618b65c0584cc5 0x71c7f3813c0ee3ca 0xa2e38fe702781dc7

def z274 : W := mkw 0x065bddfe61f3bda8 0x080cb7bbfcc3e77b 0x8e3ffffee3f1ffb7 0xfd1c7ffffdc7e3ff

def z275 : W := mkw 0x041a800061600000 0x0008350000c2c000 0x003f800000700010 0x10007f000000e000

def z276 : W := mkw 0xdb286f0bd6c8df0c 0x67b650de17ad91be 0xfe387f8fff81ffe7 0xeffc70ff1fff03ff

def z277 : W := mkw 0x0200050000800900 0x0004000a00010012 0x0e000380238003a0 0xa01c000700470007

def z278 : W := mkw 0x000100a000000000 0x0000020140000000 0x000783f000000000 0x78000f07e0000000

def z279 : W := mkw 0xedbe800061600000 0x83db7d0000c2c000 0xffff8000e3f00030 0x77ffff0001c7e000

def z280 : W := mkw 0xd800220196004200 0x23b00044032c0084 0xfe007381ff81e3e6 0xeffc00e703ff03c7

def z281 : W := mkw 0x12417ffc04136291 0x582482fff80826c5 0x00007ffe0001e386 0x880000fffc0003c7

def z282 : W := mkw 0x24df90f6697724b0 0x1849bf21ecd2ee49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z283 : W := mkw 0xedb600019a0c0002 0xa7db6c0003341800 0xffff80011c0e0048 0x73ffff0002381c00

def z284 : W := mkw 0x8168d85be1fbbda8 0x0702d1b0b7c3f77b 0x81f87c7fe3ffffbf 0xdf03f0f8ffc7ffff

def z285 : W := mkw 0xe8848001ba240000 0x23d1090003744800 0xffc78001fffe0078 0x77ff8f0003fffc00

def z286 : W := mkw 0x0040585a0013b408 0x000080b0b4002768 0x01c07c7f007ffc1f 0x5e0380f8fe00fff8

def z287 : W := mkw 0x0040104000022000 0x0000802080000440 0x01c07001000ee00a 0x020380e002001dc0

def z288 : W := mkw 0x30c4324000000000 0x1061886480000000 0x71c0700000000000 0x02e380e000000000

def z289 : W := mkw 0xb1e47a498c0ef218 0x1763c8f493181de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z290 : W := mkw 0x25f790fc28372091 0x984bef21f8506e41 0x01ff807e007e0018 0x1003ff00fc00fc00

def z291 : W := mkw 0x30c5b2f1beb7fb94 0x30618b65e37d6ff7 0x71c7f3f1ffffffff 0xfee38fe7e3ffffff

def z292 : W := mkw 0x041380a4212000a0 0x0808270148424001 0x0007800000000000 0x00000f0000000000

def z293 : W := mkw 0xda08ef13f7f1dfa4 0x63b411de27efe3bf 0xfe007f81fff1fff7 0xeffc00ff03ffe3ff

def z294 : W := mkw 0x061a050641c00d20 0x080c340a0c83801a 0x8e380c0ec3801c21 0x011c70181d870038

def z295 : W := mkw 0x857bd8ffe17bb4a8 0x0f0af7b1ffc2f769 0x81fffc7fc07ffc1f 0x5f03fff8ff80fff8

def z296 : W := mkw 0xf9e5b2f1be3f6292 0xb7f3cb65e37c7ec5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z297 : W := mkw 0x30cdb2f26df76fb0 0x10619b65e4dbeedf 0x71c7f3f1ffffffff 0xfee38fe7e3ffffff

def z298 : W := mkw 0xedbec80bfb6c940a 0xa7db7d9017f6d928 0xffff8c0ffffe1c79 0x77ffff181ffffc38

def z299 : W := mkw 0xedbec801fb6c9002 0xa7db7d9003f6d920 0xfffffc01fffffc7f 0x7ffffff803fffff8

def z300 : W := mkw 0xd8006a019600d204 0x63b000d4032c01a4 0xfe007001ff80e062 0x67fc00e003ff01c0

def z301 : W := mkw 0x00080013c05bb408 0x040010002780b768 0x00000001c07ffc1f 0x040000000380fff8

def z302 : W := mkw 0x3084a2002c244200 0x0061094400584884 0x71c7f3813c7fe3de 0xfee38fe70278ffc7

def z303 : W := mkw 0x8168105bc05b2408 0x0702d020b780b648 0x81f8007fc07e0018 0x5703f000ff80fc00

def z304 : W := mkw 0xfff77fed92000001 0xfbffeeffdb240000 0xffffffffff800060 0x7fffffffffff0000

def z305 : W := mkw 0xfdf732e000000000 0x93fbee65c0000000 0xfffff3f000000000 0x7bffffe7e0000000

def z306 : W := mkw 0x81288001fb6c0002 0x2702510003f6d800 0x81f80001fffe0078 0x5703f00003fffc00

def z307 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0x7fc7f38000000000 0x22ff8fe700000000

def z308 : W := mkw 0xda006f019600d204 0x63b400de032c01a4 0xfe007f811c00e042 0x6bfc00ff023801c0

def z309 : W := mkw 0x00080003c0489408 0x0400100007809128 0x00000000c0001c01 0x0000000001800038

def z310 : W := mkw 0x120127a400000001 0x5824024f48000000 0x0000038000000000 0x0000000700000000

def z311 : W := mkw 0x8040585b8013b408 0x030080b0b7002768 0x80007c7fc001fc07 0x4f0000f8ff8003f8

def z312 : W := mkw 0xedfe905bfb7f240a 0xa7dbfd20b7f6fe48 0xffff807ffffe0078 0x77ffff00fffffc00

def z313 : W := mkw 0xfff77fed800ab009 0xdfffeeffdb001560 0xffffffff000ee00a 0x7bfffffffe001dc0

def z314 : W := mkw 0xfff77fed92809905 0xfbffeeffdb250132 0xfffffffec3801c21 0x7bfffffffd870038

def z315 : W := mkw 0x0208051240d10d00 0x0004100a2481a21a 0x8e380ffee3f11fb5 0xfd1c701ffdc7e23f

def z316 : W := mkw 0x000000120013b408 0x0000000024002768 0x000000000001fc07 0x00000000000003f8

def z317 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0x8fff8000c3fe0038 0x111fff000187fc00

def z318 : W := mkw 0xdf737fec00000001 0xdbbee6ffd8000000 0x8e387ffe00000000 0x091c70fffc000000

def z319 : W := mkw 0x0000000016804b04 0x20000000002d0096 0x000000003f8003e0 0x80000000007f0007

def z320 : W := mkw 0xf9a46a019e0cd206 0xe7f348d4033c19a4 0x71c070011c0ee04a 0x02e380e002381dc0

def z321 : W := mkw 0x041b80b6617104a0 0x080837016cc2e209 0x803f8c7ec0711c15 0x5d007f18fd80e238

def z322 : W := mkw 0xc80000019680db04 0x23900000032d01b6 0xfe000001ff81ffe7 0xe7fc000003ff03ff

def z323 : W := mkw 0xfff77fed9a0c0003 0xffffeeffdb341800 0xffffffff1c0e0048 0x7bfffffffe381c00

def z324 : W := mkw 0x5a00270016804b04 0x60b4004e002d0096 0x7e0073813f81e3e6 0xeefc00e7027f03c7

def z325 : W := mkw 0x81681051c05b2000 0x0702d020a380b640 0x81f87071c07fe01e 0x5f03f0e0e380ffc0

def z326 : W := mkw 0xc800480192009000 0x2390009003240120 0xfe007c01ff81fc67 0x6ffc00f803ff03f8

def z327 : W := mkw 0x020105b600910da0 0x0804020b6c01221b 0x8e000ffee3811fa5 0xed1c001ffdc7023f

def z328 : W := mkw 0x8168585bd6dbff0c 0x2702d0b0b7adb7fe 0x81f87c7fffffffff 0xdf03f0f8ffffffff

def z329 : W := mkw 0xedff90edfb6c0003 0xbfdbff21dbf6d800 0xffff807ffffe0078 0x77ffff00fffffc00

def z330 : W := mkw 0xfff7fffc28372091 0xdbffeffff8506e41 0xfffffffe007e0018 0x7bfffffffc00fc00

def z331 : W := mkw 0x3085a2b02c376290 0x10610b4560586ec5 0x700783813c7fe3de 0xa4e00f070278ffc7

def z332 : W := mkw 0x000000000480db04 0x00000000000901b6 0x000000000001ff87 0x80000000000003ff

def z333 : W := mkw 0x249e800069640000 0x00493d0000d2c800 0xffff8001fffe0078 0x77ffff0003fffc00

def z334 : W := mkw 0x308422000c044210 0x1061084400180884 0x700000001c000040 0x00e0000000380000

def z335 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xfe3f8000ff800060 0x21fc7f0001ff0000

def z336 : W := mkw 0xcd3a480bd348940a 0xa79a749017a69128 0x8e380c0ec3801c21 0x011c70181d870038

def z337 : W := mkw 0xedfed849fb6c0002 0xa7dbfdb093f6d800 0xfffffc7ffffe0078 0x7ffffff8fffffc00

def z338 : W := mkw 0x25ff10fe405b2409 0x9c4bfe21fc80b648 0x01ff807e007e0018 0x1003ff00fc00fc00

def z339 : W := mkw 0x12417fec00000001 0x582482ffd8000000 0x00007ffe00000000 0x080000fffc000000

def z340 : W := mkw 0x0200050000000000 0x0004000a00000000 0x8e000f8000000000 0x691c001f00000000

def z341 : W := mkw 0xa1edd8fbe87fb498 0x1743dbb1f7d0ff69 0x81fffc7fc07ffc1f 0x5f03fff8ff80fff8

def z342 : W := mkw 0x041b80b061710080 0x0008370160c2e201 0x8e3f83f0e3f103b4 0xfd1c7f07e1c7e207

def z343 : W := mkw 0x0008000241c00d20 0x000010000483801a 0x00000000c3801c21 0x0000000001870038

def z344 : W := mkw 0x5800220016004204 0x60b00044002c0084 0x700000001c000040 0x00e0000000380000

def z345 : W := mkw 0x269f85b669f50da0 0x084d3f0b6cd3ea1b 0xffff8fffffff1ffd 0xffffff1ffffffe3f

def z346 : W := mkw 0xedbe0001c0480000 0x87db7c0003809000 0xffff8001c07e0018 0x77ffff000380fc00

def z347 : W := mkw 0xcd32000000000000 0x839a640000000000 0x8e38000000000000 0x011c700000000000

def z348 : W := mkw 0x6e9f85b67bf50da2 0xa8dd3f0b6cf7ea1b 0xfe3f8ffefff11ff5 0xfdfc7f1ffdffe23f

def z349 : W := mkw 0x30c5b2e02c244290 0x10618b65c0584885 0x71c7f3f03c0003c0 0xfae38fe7e0780007

def z350 : W := mkw 0x4e12050400000001 0xc89c240a08000000 0x0e00000000000000 0x001c000000000000

def z351 : W := mkw 0xde136fa59680db04 0x6bbc26df4b2d01b6 0xfe3fffffff81ffe7 0xfffc7fffffff03ff

def z352 : W := mkw 0x91697afbc45bf698 0x1722d2f5f788b7ed 0x81f87fffc07fff9f 0xdf03f0ffff80ffff

def z353 : W := mkw 0xedbe8011ff7f6292 0xa7db7d0023fefec5 0xffff8001ffffe3fe 0xf7ffff0003ffffc7

def z354 : W := mkw 0xfff77fed80009001 0xdbffeeffdb000120 0xffffffffc001fc07 0x7fffffffff8003f8

def z355 : W := mkw 0x20c590f028372090 0x10418b21e0506e41 0x71c780713c7e0058 0x76e38f00e278fc00

def z356 : W := mkw 0x12006f019680db04 0x602400de032d01b6 0x00007f81ff81ffe7 0x8c0000ff03ff03ff

def z357 : W := mkw 0x7e97a7a42c244291 0xd8fd2f4f48584885 0x7e0783803c0003c0 0xa0fc0f0700780007

def z358 : W := mkw 0xcf3a4d01d3c89906 0xe79e749a03a79132 0x8e380c00c3801c21 0x011c701801870038

def z359 : W := mkw 0x041b80b6617104a0 0x080837016cc2e209 0x8e3f807ee3f00030 0x751c7f00fdc7e000

def z360 : W := mkw 0x00080013d6dbff0c 0x2400100027adb7fe 0x00000001ffffffff 0x8400000003ffffff

def z361 : W := mkw 0xefffddfffbffbdaa 0xafdfffbbfff7ff7b 0xffffffffffffffff 0xffffffffffffffff

def z362 : W := mkw 0xfff77ffc00132001 0xdbffeefff8002640 0xffffffff007fe01e 0x7ffffffffe00ffc0

def z363 : W := mkw 0xfff77ffc04136291 0xdbffeefff80826c5 0xfffffffe0001e386 0xfbfffffffc0003c7

def z364 : W := mkw 0xc968585bd25bb408 0x2792d0b0b7a4b768 0xfff87c7ffffffc7f 0x7ffff0f8fffffff8

def z365 : W := mkw 0x35f7b2fc2c376291 0x986bef65f8586ec5 0x71fff3ff3c7fe3de 0xfee3ffe7fe78ffc7

def z366 : W := mkw 0xfff77fed9600d205 0xfbffeeffdb2c01a4 0xffffffff1c00e042 0x7bfffffffe3801c0

def z367 : W := mkw 0x8000480000000000 0x0300009000000000 0x80007c0000000000 0x4b0000f800000000

def z368 : W := mkw 0x8168d85bfb7fb40a 0x2702d1b0b7f6ff68 0x81f87c7ffffffc7f 0x5f03f0f8fffffff8

def z369 : W := mkw 0xfe976fa59680db05 0xfbfd2edf4b2d01b6 0xfe07ff81ff81ffe7 0xeffc0fff03ff03ff

def z370 : W := mkw 0x32c5fff02cb7fb94 0x50658bffe0596ff7 0x71c7fff13c7fffdf 0xfee38fffe278ffff

def z371 : W := mkw 0xcd7a585bd35bb40a 0xa79af4b0b7a6b768 0x8ff87c7fc3fffc3f 0x5f1ff0f8ff87fff8

def z372 : W := mkw 0x0612050401800920 0x080c240a08030012 0x0e00000003800020 0x001c000000070000

def z373 : W := mkw 0xffb66f019680db04 0xe3ff6cde032d01b6 0xffffff81ff81ffe7 0xffffffff03ff03ff

def z374 : W := mkw 0x0000001200910da0 0x000000002401221b 0x0000000000011f85 0x800000000000023f

def z375 : W := mkw 0x0000000000800900 0x0000000000010012 0x00000000e3811fa5 0x8400000001c7023f

def z376 : W := mkw 0xedbe8013fbfd0da2 0xa7db7d0027f7fa1b 0xffff8001ffff1ffd 0xf7ffff0003fffe3f

def z377 : W := mkw 0xfe976fa400000001 0xdbfd2edf48000000 0xfe07ff8000000000 0x6bfc0fff00000000

def z378 : W := mkw 0xb1e5faf9ac3ff298 0x1763cbf5f3587fe5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z379 : W := mkw 0x2084800028240000 0x0041090000504800 0x700780003c000040 0x20e00f0000780000

def z380 : W := mkw 0xffff7fffd6dbff0d 0xfffffeffffadb7fe 0xffffffffffffffff 0xffffffffffffffff

def z381 : W := mkw 0x308522a000000000 0x10610a4540000000 0x7007838000000000 0x20e00f0700000000

def z382 : W := mkw 0xffb66f0000000000 0xc3ff6cde00000000 0xffffff8000000000 0x7bffffff00000000

def z383 : W := mkw 0xa5ff58ffc05bb409 0x9f4bfeb1ff80b768 0x81fffc7fc07ffc1f 0x5f03fff8ff80fff8

def z384 : W := mkw 0x36d737e400000000 0x186dae6fc8000000 0xfffffffe00000000 0x7bfffffffc000000

def z385 : W := mkw 0xfffffffffbfd0da3 0xfffffffffff7fa1b 0xffffffffffff1ffd 0xfffffffffffffe3f

def z386 : W := mkw 0xffffffffec7ff699 0xdfffffffffd8ffed 0xfffffffffc7fffdf 0xfffffffffff8ffff

def z387 : W := mkw 0x5a00270000000000 0x40b4004e00000000 0x7e00038000000000 0x20fc000700000000

def z388 : W := mkw 0xffffffedffecdb07 0xffffffffdbffd9b6 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0xffbea701ffec4b06 0xe7ff7d4e03ffd896 0xffff8381fffe03f8 0xf7ffff0703fffc07

def z390 : W := mkw 0xedfe585bc05bb408 0x87dbfcb0b780b768 0xfffffc7fc07ffc1f 0x7ffffff8ff80fff8

def z391 : W := mkw 0x7e97a7a43b240003 0xf8fd2f4f48764800 0x7e0783803f800060 0x20fc0f07007f0000

def z392 : W := mkw 0xfffffffe617104a1 0xdbfffffffcc2e209 0xfffffffe00700010 0x7bfffffffc00e000

def z393 : W := mkw 0x0200050000800900 0x0004000a00010012 0x8e000c00c3801c21 0x011c001801870038

def z394 : W := mkw 0x020005019680db04 0x2004000a032d01b6 0x8e000f81ff81ffe7 0xed1c001f03ff03ff

def z395 : W := mkw 0x25ff90f0697f2092 0x944bff21e0d2fe41 0x01ff8070007e0018 0x1003ff00e000fc00

def z396 : W := mkw 0x8128480bc0489408 0x0702509017809128 0x81f80c0fc07e1c19 0x5703f0181f80fc38

def z397 : W := mkw 0x0208851261f10da0 0x0004110a24c3e21b 0x8e000f80e3f11fb5 0xed1c001f01c7e23f

def z398 : W := mkw 0x161befb665f1dfa4 0x482c37df6ccbe3bf 0x8e3ffffee3f1ffb7 0xfd1c7ffffdc7e3ff

def z399 : W := mkw 0x7e9727a416804b05 0xf8fd2e4f482d0096 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z400 : W := mkw 0x8160585a0013b408 0x0302c0b0b4002768 0x81f87c7e0001fc07 0x5b03f0f8fc0003f8

def z401 : W := mkw 0xd8006a0000000000 0x43b000d400000000 0x7000700000000000 0x02e000e000000000

def z402 : W := mkw 0x061a051641d10d20 0x080c340a2c83a21a 0x8e380c7ec3f11c35 0x5d1c7018fd87e238

def z403 : W := mkw 0x104132f004136290 0x10208265e00826c5 0x700073f13c01e3c6 0xeee000e7e27803c7

def z404 : W := mkw 0x061b85b7fbfd0da2 0x2c0c370b6ff7fa1b 0x8e3f8fffffff1ffd 0xfd1c7f1ffffffe3f

def z405 : W := mkw 0x0000000004004200 0x0000000000080084 0x000000013c01e3c6 0x84000000027803c7

def z406 : W := mkw 0x2084000000000000 0x0041080000000000 0x71c7800000000000 0x72e38f0000000000

def z407 : W := mkw 0x3085a2a02c244290 0x10610b4540584885 0x71c783813c7e03d8 0xf6e38f070278fc07

def z408 : W := mkw 0x7cd7b2f03f376292 0xb0f9af65e07e6ec5 0x7fc7f3f13fffe3fe 0xfeff8fe7e27fffc7

def z409 : W := mkw 0xedb6000192000000 0xa3db6c0003240000 0xffff8001ff800060 0x77ffff0003ff0000

def z410 : W := mkw 0x30c532e00c066210 0x10618a65c0180cc4 0x71c7f3f11c0ee04a 0x7ae38fe7e2381dc0

def z411 : W := mkw 0x8120480800000000 0x0302409010000000 0x80380c0e00000000 0x010070181c000000

def z412 : W := mkw 0xffffffec61600001 0xdbffffffd8c2c000 0xfffffffee3f00030 0x7ffffffffdc7e000

def z413 : W := mkw 0xf8c47a419e06f214 0x73f188f4833c0de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z414 : W := mkw 0x20c4905028372000 0x00418920a0506e40 0x71c7f0713c7fe05e 0x7ee38fe0e278ffc0

def z415 : W := mkw 0x81284801c0489000 0x0702509003809120 0x81f87c01c07ffc1f 0x5f03f0f80380fff8

def z416 : W := mkw 0xda006f000480db04 0x43b400de000901b6 0xfe007f800001ff87 0xebfc00ff000003ff

def z417 : W := mkw 0x0000001004136290 0x00000000200826c5 0x000000000001e386 0x80000000000003c7

def z418 : W := mkw 0xedbf80b1fb7d0082 0xa7db7f0163f6fa01 0xffff83f1ffff03fc 0xffffff07e3fffe07

def z419 : W := mkw 0x100122a004004290 0x1020024540080085 0x0000038000000380 0x8000000700000007

def z420 : W := mkw 0x041a801261710400 0x0008350024c2e208 0x8e3f8c7ee3f11c35 0x7d1c7f18fdc7e238

def z421 : W := mkw 0x061b85a461e009a0 0x080c370b48c3c013 0x8e3f8380e3f003b0 0xf51c7f0701c7e007

def z422 : W := mkw 0x02415dfe0093bda8 0x080482bbfc01277b 0x00007ffe0001ff87 0x880000fffc0003ff

def z423 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0x70007f811c01ffc7 0x8ae000ff023803ff

def z424 : W := mkw 0xfdf67a4800000001 0xd3fbecf490000000 0xfffff00000000000 0x73ffffe000000000

def z425 : W := mkw 0xdf326f0c00000001 0xcbbe64de18000000 0xfe387f8e00000000 0x6bfc70ff1c000000

def z426 : W := mkw 0xc800000192000000 0x2390000003240000 0x8e000000c3800020 0x011c000001870000

def z427 : W := mkw 0x0000801028372090 0x0000010020506e41 0x00000000007e0018 0x000000000000fc00

def z428 : W := mkw 0x0040105000132000 0x00008020a0002640 0x01c00070007e0018 0x10038000e000fc00

def z429 : W := mkw 0x8128480bc0489408 0x0702509017809128 0x80387c0fc001fc07 0x4f0070f81f8003f8

def z430 : W := mkw 0x92006f018480db04 0x432400de030901b6 0x80007f81c001ff87 0xcf0000ff038003ff

def z431 : W := mkw 0x12407f5a0493ff0c 0x402480feb40927fe 0x00007ffe0001ff87 0x880000fffc0003ff

def z432 : W := mkw 0x1041b2f02c376290 0x10208365e0586ec5 0x000073f13c7fe3de 0x8c0000e7e278ffc7

def z433 : W := mkw 0xefbe8501fbec0902 0xa7df7d0a03f7d812 0xffff8f81ffff1ffd 0xffffff1f03fffe3f

def z434 : W := mkw 0xedff90f1fb7f2092 0xb7dbff21e3f6fe41 0xffff8071fffe0078 0x77ffff00e3fffc00

def z435 : W := mkw 0x25b6000000000000 0x804b6c0000000000 0x01ff800000000000 0x1003ff0000000000

def z436 : W := mkw 0xf9e47a499600d205 0xf3f3c8f4932c01a4 0x71c070011c00e042 0x02e380e0023801c0

def z437 : W := mkw 0x0008000040400000 0x0000100000808000 0x80380000c0700010 0x550070000180e000

def z438 : W := mkw 0xcf3a4d0fc0489409 0xcf9e749a1f809128 0x8e380c0ec0001c01 0x011c70181d800038

def z439 : W := mkw 0x061b05a641c00d20 0x080c360b4c83801a 0x8e3f8ffec3801c21 0x791c7f1ffd870038

def z440 : W := mkw 0xedb680003b240002 0xa3db6d0000764800 0xffff80003f800060 0x73ffff00007f0000

def z441 : W := mkw 0x800048019680db04 0x23000090032d01b6 0x80007c01ff81ffe7 0xcf0000f803ff03ff

def z442 : W := mkw 0xcc1a8001f3600000 0x2398350003e6c000 0xfe3f8001fff00070 0x77fc7f0003ffe000

def z443 : W := mkw 0x061b05b641d10da0 0x080c360b6c83a21b 0x8e380ffec3811fa5 0x891c701ffd87023f

def z444 : W := mkw 0xcd3a8001fb6c0002 0xa79a750003f6d800 0x8e380001fffe0078 0x051c700003fffc00

def z445 : W := mkw 0x077b95fe61fb2da8 0x0c0ef72bfcc3f65b 0x8fff8ffee3ff1fbd 0xfd1fff1ffdc7fe3f

def z446 : W := mkw 0x000180b02c376290 0x0000030160586ec5 0x000783f13c7fe3de 0xfc000f07e278ffc7

def z447 : W := mkw 0xb7ffffffedffffb8 0x1f6fffffffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z448 : W := mkw 0xa1ecd85be87fb408 0x0743d9b0b7d0ff68 0xf1fffc7ffc7ffc5f 0x7fe3fff8fff8fff8

def z449 : W := mkw 0xe9a48001ba2c0002 0xa7d3490003745800 0x71c780013c7e0058 0x76e38f000278fc00

def z450 : W := mkw 0x31edb2fa6c7f6698 0x1463db65f4d8fecd 0x71fff3ff3c7fe3de 0xfee3ffe7fe78ffc7

def z451 : W := mkw 0x688400001a040002 0xa0d1080000340800 0x700000001c000040 0x00e0000000380000

def z452 : W := mkw 0x000080002c244290 0x0000010000584885 0x000000003c0003c0 0x8000000000780007

def z453 : W := mkw 0xdf3a6f01d7c8db06 0xe7be74de03af91b6 0xfe387f81ff81ffe7 0xeffc70ff03ff03ff

def z454 : W := mkw 0x32c57fec00000001 0x58658affd8000000 0x71c7fffe00000000 0x7ae38ffffc000000

def z455 : W := mkw 0x8120480980089008 0x0702409013001120 0x0000000000000000 0x0000000000000000

def z456 : W := mkw 0xffff7fee41c00d21 0xdbfffeffdc83801a 0xfffffffec3801c21 0x7bfffffffd870038

def z457 : W := mkw 0x36d7b7f42c376290 0x186daf6fe8586ec5 0xffffffff3c7fe3de 0xfffffffffe78ffc7

def z458 : W := mkw 0xfffffffdff7f6293 0xfffffffffbfefec5 0xffffffffffffe3fe 0xffffffffffffffc7

def z459 : W := mkw 0x5a0027019680db04 0x60b4004e032d01b6 0x7e000381ff81ffe7 0xa4fc000703ff03ff

def z460 : W := mkw 0x30c532f004136290 0x10618a65e00826c5 0x71c7f3f00001e386 0xfae38fe7e00003c7

def z461 : W := mkw 0xdf7bfffff7fbffac 0x6fbef7ffffeff7ff 0xffffffffffffffff 0xffffffffffffffff

def z462 : W := mkw 0x0040105000132000 0x00008020a0002640 0x000070700001e006 0x080000e0e00003c0

def z463 : W := mkw 0x91687a5bc45bf608 0x0722d0f4b788b7ec 0xf1f87ffffc7fffdf 0xffe3f0fffff8ffff

def z464 : W := mkw 0x7ff737ec00000001 0xd8ffee6fd8000000 0x7fff83fe00000000 0x30ffff07fc000000

def z465 : W := mkw 0x30c5b2e028240000 0x10618b65c0504800 0x71c7f3f13c7e0058 0x7ee38fe7e278fc00

def z466 : W := mkw 0x0000000000000000 0x0000000000000000 0x700000013c000040 0x66e0000002780000

def z467 : W := mkw 0xcf7a5d5fc05bb409 0xcf9ef4babf80b768 0x8ff87c7fc07ffc1f 0x5f1ff0f8ff80fff8

def z468 : W := mkw 0xffb727a400000001 0xdbff6e4f48000000 0xffff838000000000 0x73ffff0700000000

def z469 : W := mkw 0xc800000000000000 0x0390000000000000 0xfe00000000000000 0x63fc000000000000

def z470 : W := mkw 0x7a85a7a03ea44b94 0x70f50b4f407d4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z471 : W := mkw 0x061305b600910da0 0x080c260b6c01221b 0x8e3f8ffe00011f85 0xf91c7f1ffc00023f

def z472 : W := mkw 0x00080001c0480000 0x0400100003809000 0x00000001c07e0018 0x040000000380fc00

def z473 : W := mkw 0xc800000192000000 0x2390000003240000 0x700000011c000040 0x02e0000002380000

def z474 : W := mkw 0x6c96000000000000 0x80d92c0000000000 0x7e07800000000000 0x20fc0f0000000000

def z475 : W := mkw 0xedbf80b7fb7d04a2 0xafdb7f016ff6fa09 0xffff807ffffe0078 0x77ffff00fffffc00

def z476 : W := mkw 0xde1aef01f7e0db04 0x63bc35de03efc1b6 0xfe3fff81fff1fff7 0xfffc7fff03ffe3ff

def z477 : W := mkw 0xfbe57fec00000001 0xdbf7caffd8000000 0x71c07ffe00000000 0x0ae380fffc000000

def z478 : W := mkw 0x35f732ec00000001 0x986bee65d8000000 0x71fff3fe00000000 0x7ae3ffe7fc000000

def z479 : W := mkw 0x104132e000000000 0x10208265c0000000 0x000073f000000000 0x080000e7e0000000

def z480 : W := mkw 0x0000001000132000 0x0000000020002640 0x00000001007fe01e 0x040000000200ffc0

def z481 : W := mkw 0x0128000a40480408 0x0402500014809008 0x0038000e00000000 0x000070001c000000

def z482 : W := mkw 0x0000000192000000 0x2000000003240000 0x00000001ff800060 0x0400000003ff0000

def z483 : W := mkw 0x30cdb2f26c776690 0x10619b65e4d8eecd 0xf1fffffffc7fffdf 0xffe3fffffff8ffff

def z484 : W := mkw 0xfffeff5bffffff0e 0xe7fffdfeb7fffffe 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x01c07001c07ffc1f 0x060380e00380fff8

def z486 : W := mkw 0x0000800021a009a0 0x0000010000434013 0x00000000238003a0 0x8000000000470007

def z487 : W := mkw 0xcf725d4c00000001 0xcb9ee4ba98000000 0x8ff87c7e00000000 0x5b1ff0f8fc000000

def z488 : W := mkw 0x000880126df76fb0 0x0000110024dbeedf 0x00000001ffffffff 0x8400000003ffffff

def z489 : W := mkw 0xefbe8507fbec0d22 0xafdf7d0a0ff7d81a 0xffff8c0ffffe1c79 0x77ffff181ffffc38

def z490 : W := mkw 0xefbecd0dfb6c0003 0xefdf7d9a1bf6d800 0xffff8c0ffffe0078 0x77ffff181ffffc00

def z491 : W := mkw 0x0000000180009000 0x0000000003000120 0x00000001c001fc07 0x04000000038003f8

def z492 : W := mkw 0x061a850061e00900 0x000c350a00c3c012 0x8e3f8f80e3f11fb5 0xfd1c7f1f01c7e23f

def z493 : W := mkw 0x8000480180009000 0x0300009003000120 0x80000c00c0001c01 0x0100001801800038

def z494 : W := mkw 0xfdbea201ff6c4202 0xa7fb7d4403fed884 0xfffff381ffffe3fe 0xffffffe703ffffc7

def z495 : W := mkw 0x000180b020310080 0x0000030160406201 0x0007807000700010 0x10000f00e000e000

def z496 : W := mkw 0x041a8001fb6c0002 0x2408350003f6d800 0x8e3f8001fffe0078 0x751c7f0003fffc00

def z497 : W := mkw 0xda407f519693fb04 0x63b480fea32d27f6 0xffc07ff1ffffffff 0xffff80ffe3ffffff

def z498 : W := mkw 0x061385a421a009a0 0x080c270b48434013 0x8e078f80e3811fa5 0xed1c0f1f01c7023f

def z499 : W := mkw 0xca004d0192809904 0x6394009a03250132 0x8e007c01c381fc27 0x4f1c00f8038703f8

def z500 : W := mkw 0xfdfeb241ff6e6212 0xb7fbfd6483fedcc4 0xfffff001fffee07a 0x77ffffe003fffdc0

def z501 : W := mkw 0x12417ff00493fb94 0x502482ffe00927f7 0x00007ff00001ff87 0x880000ffe00003ff

def z502 : W := mkw 0xda006f0016804b04 0x63b400de002d0096 0xfe007f803f8003e0 0xebfc00ff007f0007

def z503 : W := mkw 0xffffffec696c0003 0xdfffffffd8d2d800 0xfffffffe007e0018 0x7bfffffffc00fc00

def z504 : W := mkw 0x061a850661e00d20 0x080c350a0cc3c01a 0x8e3f8c0ee3f01c31 0x751c7f181dc7e038

def z505 : W := mkw 0xcf3bcdbe61f10da1 0xcb9e779b7cc3e21b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z506 : W := mkw 0x0168585a405bb408 0x0402d0b0b480b768 0x01f87c7e007ffc1f 0x1803f0f8fc00fff8

def z507 : W := mkw 0x8128481bc0599408 0x070250903780b328 0x80380c7ec0711c15 0x5d007018fd80e238

def z508 : W := mkw 0x0000000000000000 0x0000000000000000 0x80000c00c0011c05 0x4d00001801800238

def z509 : W := mkw 0x061a851661f10da0 0x080c350a2cc3e21b 0x8e380c0ee3f11fb5 0x851c70181dc7e23f

def z510 : W := mkw 0xc920480800000001 0xc392409010000000 0x0000000000000000 0x0000000000000000

def z511 : W := mkw 0xde1a6f07d7c0df24 0x6bbc34de0faf81be 0xfe387f8fff81ffe7 0xeffc70ff1fff03ff

def z512 : W := mkw 0x30c5b2f020310080 0x10618b65e0406201 0x71c7f3f020710394 0xfee38fe7e040e207

def z513 : W := mkw 0x061385a421a009a0 0x080c270b48434013 0x8e3f8ffe238003a0 0xf91c7f1ffc470007

def z514 : W := mkw 0xffffb7f7ffff6fb2 0xbfffff6feffffedf 0xffffffffffffffff 0xffffffffffffffff

def z515 : W := mkw 0x36dfb7f661f10da0 0x186dbf6fecc3e21b 0xfffffffee3f11fb5 0xfffffffffdc7e23f

def z516 : W := mkw 0xde13efa5b7a0dba4 0x6bbc27df4b6f41b7 0xfe07ff81ff81ffe7 0xeffc0fff03ff03ff

def z517 : W := mkw 0x12006f000480db04 0x402400de000901b6 0x8e007f80e381ffa7 0xed1c00ff01c703ff

def z518 : W := mkw 0x0000000000000000 0x0000000000000000 0x01c00001007e0018 0x560380000200fc00

def z519 : W := mkw 0xda417ff19693fb94 0x73b482ffe32d27f7 0xfe007ff1ff81ffe7 0xeffc00ffe3ff03ff

def z520 : W := mkw 0x4800000012000000 0x2090000000240000 0x7e0000003f800060 0x20fc0000007f0000

def z521 : W := mkw 0x208480102c376290 0x0041090020586ec5 0x71c780013c7fe3de 0xf6e38f000278ffc7

def z522 : W := mkw 0x12016fb60491dfa4 0x482402df6c0923bf 0x00007ffe0001ff87 0x880000fffc0003ff

def z523 : W := mkw 0xf8c5faf1be37f294 0x73f18bf5e37c6fe5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z524 : W := mkw 0x0000800028240000 0x0000010000504800 0x000000013c7e0058 0x040000000278fc00

def z525 : W := mkw 0x0000000000000000 0x0000000000000000 0x80380c7e00000000 0x59007018fc000000

def z526 : W := mkw 0x0000480a00009408 0x0000009014000128 0x00000c0e00001c01 0x000000181c000038

def z527 : W := mkw 0xedb6800028240000 0x83db6d0000504800 0xffff80013c7e0058 0x77ffff000278fc00

def z528 : W := mkw 0x30c432500c176210 0x10618864a0182ec4 0x71c070711c7fe05e 0x5ee380e0e238ffc0

def z529 : W := mkw 0x25be8000696c0002 0x844b7d0000d2d800 0x71ff80013c7e0058 0x76e3ff000278fc00

def z530 : W := mkw 0x30cdb2f3ec7ff698 0x14619b65e7d8ffed 0x71c7f3f1fc7fffdf 0xfee38fe7e3f8ffff

def z531 : W := mkw 0xdb607f4800000000 0x43b6c0fe90000000 0xfff87ffe00000000 0x7bfff0fffc000000

def z532 : W := mkw 0x041a000641400420 0x080834000c828008 0x0038000e00000000 0x000070001c000000

def z533 : W := mkw 0xfff7ffec21a009a1 0xdbffefffd8434013 0xfffffffe238003a0 0xfbfffffffc470007

def z534 : W := mkw 0x0000000000000000 0x0000000000000000 0x8e000000e3800020 0x651c000001c70000

def z535 : W := mkw 0xefbf85a5fb6c0002 0xafdf7f0b4bf6d800 0xffff8ffffffe0078 0x7fffff1ffffffc00

def z536 : W := mkw 0x873a4d0fc1c89d28 0x0f0e749a1f83913a 0x8e380c0ec3801c21 0x011c70181d870038

def z537 : W := mkw 0x8000480180009000 0x0300009003000120 0x000070010000e002 0x020000e0020001c0

def z538 : W := mkw 0x7ed737e400000001 0xd8fdae6fc8000000 0x7fc7f3f000000000 0x7aff8fe7e0000000

def z539 : W := mkw 0x061b85a661e00da0 0x080c370b4cc3c01b 0x8e3f8f8ee3801fa1 0xa11c7f1f1dc7003f

def z540 : W := mkw 0x7884220000000001 0xd0f1084400000000 0x7000000000000000 0x00e0000000000000

def z541 : W := mkw 0x34dfb2f66d7766b0 0x1869bf65ecdaeecd 0x71fff3ff3c7fe3de 0xfee3ffe7fe78ffc7

def z542 : W := mkw 0x0412800021200000 0x0008250000424000 0x0e07800023800020 0x201c0f0000470000

def z543 : W := mkw 0xd8006a019600d204 0x63b000d4032c01a4 0xf0007c01dc01fc47 0x4fe000f803b803f8

def z544 : W := mkw 0x3085a2b02c354290 0x10610b4560586a85 0x700783f03c7103d4 0xfce00f07e078e207

def z545 : W := mkw 0x0000000000000000 0x0000000000000000 0x000070010001e006 0x4e0000e0020003c0

def z546 : W := mkw 0xd9607a49960af20c 0x67b2c0f4932c15e4 0x71c070011c0ee04a 0x02e380e002381dc0

def z547 : W := mkw 0x27bf85b669fd0da2 0x8c4f7f0b6cd3fa1b 0x8fff8ffee3ff1fbd 0xfd1fff1ffdc7fe3f

def z548 : W := mkw 0x81685849c04ab008 0x0702d0b093809560 0x81f87001c07ee01a 0x5703f0e00380fdc0

def z549 : W := mkw 0x0008000240400400 0x0000100004808008 0x80380c0ec0001c01 0x010070181d800038

def z550 : W := mkw 0x8168585a405b2408 0x0702d0b0b480b648 0x81f87c7e007e0018 0x5b03f0f8fc00fc00

def z551 : W := mkw 0x020985b661f10da0 0x0804130b6cc3e21b 0x00000ffee3f11fb5 0x8c00001ffdc7e23f

def z552 : W := mkw 0x000080003b240002 0x2000010000764800 0x000000003f800060 0x00000000007f0000

def z553 : W := mkw 0xec968001bb240002 0xa3d92d0003764800 0xfe078001ff800060 0x67fc0f0003ff0000

def z554 : W := mkw 0xca004d019680db04 0x6394009a032d01b6 0x8e000c01ff81ffe7 0x851c001803ff03ff

def z555 : W := mkw 0x7e96a7003fa44b06 0xe0fd2d4e007f4896 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z556 : W := mkw 0xda006f0192809904 0x63b400de03250132 0xfe007f80c3801c21 0x6bfc00ff01870038

def z557 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000038020010384 0xec00000700400207

def z558 : W := mkw 0x8120000180080000 0x0702400003001000 0x01c00001000e0008 0x0203800002001c00

def z559 : W := mkw 0x30c4b2402c266210 0x1061896480584cc4 0x71c7f0013c7ee05a 0x76e38fe00278fdc0

def z560 : W := mkw 0xfdffb2e1fb6c0002 0xb7fbff65c3f6d800 0xfffff3f1fffe0078 0x7fffffe7e3fffc00

def z561 : W := mkw 0x0160104800000000 0x0002c02090000000 0x01f8007e00000000 0x1003f000fc000000

def z562 : W := mkw 0x877a5d5fc1dbbd28 0x0f0ef4babf83b77a 0x8ff87c7fc3fffc3f 0x5f1ff0f8ff87fff8

def z563 : W := mkw 0xd8006a019600d204 0x63b000d4032c01a4 0x700073813c01e3c6 0xeee000e7027803c7

def z564 : W := mkw 0xdb286f01d6c8db04 0x67b650de03ad91b6 0xfff87f81ffffffff 0xfffff0ff03ffffff

def z565 : W := mkw 0x208580a028240090 0x10410b0140504801 0x0007800000000000 0x00000f0000000000

def z566 : W := mkw 0x30c532f000132000 0x10618a65e0002640 0x71c7f3f1007fe01e 0x7ee38fe7e200ffc0

def z567 : W := mkw 0xcf3a4d0e41c00d21 0xcb9e749a1c83801a 0x8e380c0ec3801c21 0x011c70181d870038

def z568 : W := mkw 0xedbe8001ffecdb06 0xa7db7d0003ffd9b6 0xffff8001ffffffff 0xf7ffff0003ffffff

def z569 : W := mkw 0x1040324004026210 0x10208064800804c4 0x000070000000e002 0x000000e0000001c0

def z570 : W := mkw 0x32c5b7f62cb76fb0 0x18658b6fec596edf 0x71c7ffff3c7fffdf 0xfee38ffffe78ffff

def z571 : W := mkw 0x00008011beb7fb94 0x20000100237d6ff7 0x00000001ffffffff 0x8400000003ffffff

def z572 : W := mkw 0x020185b620b10da0 0x0804030b6c41621b 0x00078ffe20711f95 0xfc000f1ffc40e23f

def z573 : W := mkw 0xf9e47a4800000001 0xd3f3c8f490000000 0xf1f87c7e00000000 0x5be3f0f8fc000000

def z574 : W := mkw 0x853a8001e1680000 0x070a750003c2d000 0x8fff8001e3fe0038 0x771fff0003c7fc00

def z575 : W := mkw 0x065b95f661f32da0 0x080cb72becc3e65b 0x8fffffffe3ffffbf 0xff1fffffffc7ffff

def z576 : W := mkw 0x30cdb2f1ff7f6292 0x34619b65e3fefec5 0x71c7f3f1ffffe3fe 0xfee38fe7e3ffffc7

def z577 : W := mkw 0x80084813c0519400 0x030010902780a328 0x80387c7fc071fc17 0x5f0070f8ff80e3f8

def z578 : W := mkw 0x81605849800ab008 0x0702c0b093001560 0x81c07c01c00ffc0f 0x4f0380f803801ff8

def z579 : W := mkw 0x2084800028240000 0x0041090000504800 0x01c78000007e0018 0x10038f000000fc00

def z580 : W := mkw 0xda086f13d6dbff0c 0x67b410de27adb7fe 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z581 : W := mkw 0x6c9e8001fb6c0002 0xa4d93d0003f6d800 0x7e078001fffe0078 0x24fc0f0003fffc00

def z582 : W := mkw 0x041a801261f10da0 0x0008350024c3e21b 0x8e3f8000e3f11fb5 0xf51c7f0001c7e23f

def z583 : W := mkw 0x004190f020332080 0x00008321e0406641 0x01c7f3f1207fe39e 0xfe038fe7e240ffc7

def z584 : W := mkw 0xffffffffe1fbbda9 0xdfffffffffc3f77b 0xffffffffe3ffffbf 0xffffffffffc7ffff

def z585 : W := mkw 0xb1edb2f1ec7f6290 0x1763db65e3d8fec5 0xf1fff3f1fc7fe3de 0xffe3ffe7e3f8ffc7

def z586 : W := mkw 0xc8088001fb6c0002 0x2790110003f6d800 0xfe000001fffe0078 0x67fc000003fffc00

def z587 : W := mkw 0x057b90fe617b24a8 0x0c0af721fcc2f649 0x01ff807e007e0018 0x1003ff00fc00fc00

def z588 : W := mkw 0x8168584bc04ab408 0x0702d0b097809568 0x81f87c0fc00efc0b 0x0303f0f81f801df8

def z589 : W := mkw 0x00088000696c0002 0x0400110000d2d800 0x00000000007e0018 0x000000000000fc00

def z590 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x80380c7ee3f11fb5 0xdd007018fdc7e23f

def z591 : W := mkw 0x061b85b7f7f1dfa4 0x280c370b6fefe3bf 0x8e3f8ffffff1fff7 0xfd1c7f1fffffe3ff

def z592 : W := mkw 0x1000220004004200 0x0020004400080084 0x700070011c00e042 0x02e000e0023801c0

def z593 : W := mkw 0x3085a2a02c244290 0x10610b4540584885 0x7007f3813c01e3c6 0xeee00fe7027803c7

def z594 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c7f0711c7ee05a 0x12e38fe0e238fdc0

def z595 : W := mkw 0x873b85b7e1f90da0 0x0f0e770b6fc3f21b 0x8fff8fffe3ff1fbd 0xff1fff1fffc7fe3f

def z596 : W := mkw 0x104132f004136290 0x10208265e00826c5 0x01c073f1007fe39e 0xde0380e7e200ffc7

def z597 : W := mkw 0x20c4104008062010 0x1041882080100c40 0x01c00000000e0008 0x0003800000001c00

def z598 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0x71ff80011c7e0058 0x12e3ff000238fc00

def z599 : W := mkw 0x10407a4800000001 0x502080f490000000 0x0000700000000000 0x000000e000000000

def z600 : W := mkw 0x83695dffc0dbbda8 0x0f06d2bbff81b77b 0x81f87fffc07fff9f 0xdf03f0ffff80ffff

def z601 : W := mkw 0xfba46f019e8cdb06 0xe7f748de033d19b6 0xffc07f81ff8fffef 0xefff80ff03ff1fff

def z602 : W := mkw 0x4a00050012800904 0x6094000a00250012 0x0e00000003800020 0x001c000000070000

def z603 : W := mkw 0x0040105a00132408 0x00008020b4002648 0x0000007e00000000 0x00000000fc000000

def z604 : W := mkw 0x7ed7b7f42c376291 0xd8fdaf6fe8586ec5 0x7fc7f3f13c7fe3de 0xfeff8fe7e278ffc7

def z605 : W := mkw 0xda08ef01ffecdb06 0x67b411de03ffd9b6 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z606 : W := mkw 0x0008001240510400 0x000010002480a208 0x00000000c0711c15 0x040000000180e238

def z607 : W := mkw 0x873bcdbfe1f99da8 0x0f0e779b7fc3f33b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z608 : W := mkw 0xce1b85b7f3f10da0 0x2b9c370b6fe7e21b 0xfe3f8ffffff11ff5 0xfffc7f1fffffe23f

def z609 : W := mkw 0xe9ac0001da4c0002 0xa7d3580003b49800 0xf1f80001dc7e0058 0x57e3f00003b8fc00

def z610 : W := mkw 0xfdbeea01ff6cd206 0xe7fb7dd403fed9a4 0xfffff001fffee07a 0x77ffffe003fffdc0

def z611 : W := mkw 0x061b85b66df76fb0 0x080c370b6cdbeedf 0x8e3f8fffffffffff 0xfd1c7f1fffffffff

def z612 : W := mkw 0xefbf85b661f10da0 0x8bdf7f0b6cc3e21b 0xffff8ffee3f11fb5 0xffffff1ffdc7e23f

def z613 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xfe000f80ff801fe1 0xa1fc001f01ff003f

def z614 : W := mkw 0xda006f0180009000 0x43b400de03000120 0xfe007f81c001fc07 0x6ffc00ff038003f8

def z615 : W := mkw 0x93687f5bc4dbff0c 0x4726d0feb789b7fe 0x81f87fffc07fff9f 0xdf03f0ffff80ffff

def z616 : W := mkw 0x0168105bc05bb408 0x0402d020b780b768 0x01f8007fc07ffc1f 0x1403f000ff80fff8

def z617 : W := mkw 0x5e13a7a437a04ba4 0x68bc274f486f4097 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z618 : W := mkw 0xffff7fefc0489409 0xdffffeffdf809128 0xfffffffec0001c01 0x7bfffffffd800038

def z619 : W := mkw 0xffbeef01fb6c0002 0xe7ff7dde03f6d800 0xffffff81fffe0078 0x7fffffff03fffc00

def z620 : W := mkw 0xefbf85a5fbec09a2 0xafdf7f0b4bf7d813 0xffff8381fffe03f8 0xf7ffff0703fffc07

def z621 : W := mkw 0x1000220004004200 0x0020004400080084 0x000073800001e386 0x880000e7000003c7

def z622 : W := mkw 0x8160584800000000 0x0302c0b090000000 0x01c0700000000000 0x020380e000000000

def z623 : W := mkw 0xda016fb79691dfa4 0x6bb402df6f2d23bf 0xfe007fffff81ffe7 0xeffc00ffffff03ff

def z624 : W := mkw 0x000980b261f10da0 0x0000130164c3e21b 0x000783f0e3f11fb5 0xfc000f07e1c7e23f

def z625 : W := mkw 0x81280013c05bb408 0x070250002780b768 0x81f80001c07ffc1f 0x5703f0000380fff8

def z626 : W := mkw 0x041a000041400000 0x0008340000828000 0x8e380000c3800020 0x011c700001870000

def z627 : W := mkw 0xffff7ffe405b2409 0xdffffefffc80b648 0xfffffffe007e0018 0x7bfffffffc00fc00

def z628 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x01c7f3f0007fe39e 0x98038fe7e000ffc7

def z629 : W := mkw 0xedb68001bb2c0002 0xa7db6d0003765800 0x7fc780013f8e0068 0x22ff8f00027f1c00

def z630 : W := mkw 0xfbedfffbfeffff9c 0x77f7dbfff7fdffff 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0xfff7ffec3b240003 0xfbffefffd8764800 0xfffffffe3f800060 0x7bfffffffc7f0000

def z632 : W := mkw 0x061b05b640510400 0x080c360b6c80a208 0x8e3f8ffec0711c15 0x7d1c7f1ffd80e238

def z633 : W := mkw 0x0168105a405b2408 0x0402d020b480b648 0x81f80c7ec07f1c1d 0x5d03f018fd80fe38

def z634 : W := mkw 0xe9ec585bda5fb40a 0xa7d3d8b0b7b4bf68 0xf1f87c7fdc7ffc5f 0x5fe3f0f8ffb8fff8

def z635 : W := mkw 0x8168d85bec7ff698 0x0702d1b0b7d8ffed 0x81f87c7ffc7fffdf 0xdf03f0f8fff8ffff

def z636 : W := mkw 0xedbe8013fb7fb40a 0xa7db7d0027f6ff68 0xffff8001fffffc7f 0x77ffff0003fffff8

def z637 : W := mkw 0xb1ec7a5bcc5ff618 0x1763d8f4b798bfec 0xf1f87c7fdc7ffc5f 0x5fe3f0f8ffb8fff8

def z638 : W := mkw 0xe9a400019a0c0002 0xa7d3480003341800 0xffc00001ff8e0068 0x67ff800003ff1c00

def z639 : W := mkw 0x0048585a4053b408 0x000090b0b480a768 0x80387c7ec071fc17 0x5d0070f8fd80e3f8

def z640 : W := mkw 0x0040104000000000 0x0000802080000000 0x01c0707000000000 0x5a0380e0e0000000

def z641 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3f8c7ec3f01c31 0x111c7f18fd87e038

def z642 : W := mkw 0x0040584800000000 0x000080b090000000 0x00007c7e00000000 0x080000f8fc000000

def z643 : W := mkw 0x32c5b7f02cb76b90 0x10658b6fe0596ed7 0xffc7fff1ffffffff 0xffff8fffe3ffffff

def z644 : W := mkw 0xda006f0000800900 0x43b400de00010012 0xfe007f80e3811fa5 0xeffc00ff01c7023f

def z645 : W := mkw 0x061385b421b109a0 0x080c270b68436213 0x0e0783f023f103b4 0xfc1c0f07e047e207

def z646 : W := mkw 0x00080001d3480002 0x2400100003a69000 0x00000000c3800020 0x0000000001870000

def z647 : W := mkw 0x1000220000000000 0x0020004400000000 0x7000738000000000 0x6ae000e700000000

def z648 : W := mkw 0x8160585800132000 0x0302c0b0b0002640 0x81f87c7f007fe01e 0x5f03f0f8fe00ffc0

def z649 : W := mkw 0xcb284d0bd2c89d0c 0x6796509a17a5913a 0x8e380c0ec3801c21 0x011c70181d870038

def z650 : W := mkw 0xffff7fedc0480001 0xdffffeffdb809000 0xffffffffc07e0018 0x7fffffffff80fc00

def z651 : W := mkw 0x369fa7b66df54fb0 0x186d3f4f6cdbea9f 0xfe3f8ffefff11ff5 0xfdfc7f1ffdffe23f

def z652 : W := mkw 0x81280001c0480000 0x0702500003809000 0x80380000c0000000 0x0100700001800000

def z653 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c783f03c7e03d8 0xb0e38f07e078fc07

def z654 : W := mkw 0x35ffb2f06d7f6292 0x946bff65e0dafec5 0x71fff3f13c7fe3de 0xfee3ffe7e278ffc7

def z655 : W := mkw 0x004110f000132090 0x10008221e0002641 0x0000007000000000 0x00000000e0000000

def z656 : W := mkw 0x020905b640d10da0 0x0804120b6c81a21b 0x80380ffec0711f95 0xdd00701ffd80e23f

def z657 : W := mkw 0x30c5b2f028372090 0x10618b65e0506e41 0x71c7f3f0007e0018 0x7ae38fe7e000fc00

def z658 : W := mkw 0x004110ec00000001 0x18008221d8000000 0x0000007e00000000 0x00000000fc000000

def z659 : W := mkw 0xfdfefa49fb6c0003 0xf7fbfdf493f6d800 0xfffff001fffe0078 0x77ffffe003fffc00

def z660 : W := mkw 0x02004d0000809904 0x4004009a00010132 0x00000c0000001c01 0x0000001800000038

def z661 : W := mkw 0x0000001000110000 0x0000000020002200 0x0000007000710014 0x5c000000e000e200

def z662 : W := mkw 0xfdbfa2a1ff6c4292 0xb7fb7f4543fed885 0xffff8381fffe03f8 0xf7ffff0703fffc07

def z663 : W := mkw 0x5e1ba7b677f14fa4 0x68bc374f6cefe29f 0xfe3f8ffefff11ff5 0xfdfc7f1ffdffe23f

def z664 : W := mkw 0xda417fed9680db05 0x7bb482ffdb2d01b6 0xfe007fffff81ffe7 0xeffc00ffffff03ff

def z665 : W := mkw 0x00000001800ab008 0x0400000003001560 0x00000001000ee00a 0x0000000002001dc0

def z666 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x81f80c7ec07e1c19 0x1103f018fd80fc38

def z667 : W := mkw 0x81685849c0480000 0x0702d0b093809000 0x81f87c7fc07e0018 0x5f03f0f8ff80fc00

def z668 : W := mkw 0xda00ef11beb7fb94 0x63b401de237d6ff7 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z669 : W := mkw 0x020185b020b10980 0x0004030b60416213 0x8e078ff0e3f11fb5 0xfd1c0f1fe1c7e23f

def z670 : W := mkw 0x00481053c05bb408 0x04009020a780b768 0x01c07071c07ffc1f 0x5e0380e0e380fff8

def z671 : W := mkw 0xdf326f0d9680db05 0xebbe64de1b2d01b6 0xfe387f8fff81ffe7 0xeffc70ff1fff03ff

def z672 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x003f8ffe00711f95 0x98007f1ffc00e23f

def z673 : W := mkw 0x32c5fffc2c376291 0x58658bfff8586ec5 0x71c7ffff3c7fe3de 0xfee38ffffe78ffc7

def z674 : W := mkw 0xfff67f4c00000001 0xdbffecfe98000000 0xfff87c0e00000000 0x03fff0f81c000000

def z675 : W := mkw 0x30c532f00c176290 0x10618a65e0182ec5 0x71c073f11c0fe3ce 0x8ae380e7e2381fc7

def z676 : W := mkw 0x0168105a405b2408 0x0402d020b480b648 0x01f8707f007fe01e 0x5e03f0e0fe00ffc0

def z677 : W := mkw 0x25ff90fe617104a1 0x984bff21fcc2e209 0x01ff807e00700010 0x1003ff00fc00e000

def z678 : W := mkw 0xce1bcdb7f3f19da4 0x6b9c379b6fe7e33b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z679 : W := mkw 0xca004d0000000000 0x4394009a00000000 0x8e000c0000000000 0x011c001800000000

def z680 : W := mkw 0x208c8001fb6c0002 0x2441190003f6d800 0x71c78001fffe0078 0x76e38f0003fffc00

def z681 : W := mkw 0x861bcdb7e1f19da0 0x0b0c379b6fc3e33b 0x8e3fffffe3f1ffb7 0xff1c7fffffc7e3ff

def z682 : W := mkw 0x857ad85be17bb408 0x070af5b0b7c2f768 0x8ffffc7fe3fffc3f 0x7f1ffff8ffc7fff8

def z683 : W := mkw 0xcb685d5bd2dbbd0c 0x6796d0bab7a5b77a 0x8ff87c7fc3fffc3f 0x5f1ff0f8ff87fff8

def z684 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x0e078380e3f11fb5 0xa41c0f0701c7e23f

def z685 : W := mkw 0xc800480192009004 0x6390009003240120 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0xfac47f419e86fb14 0x73f588fe833d0df6 0xffc07f81ff8fffef 0xefff80ff03ff1fff

def z687 : W := mkw 0xc920000192080002 0xa792400003241000 0x0000000000000000 0x0000000000000000

def z688 : W := mkw 0x5a006f001680db04 0x60b400de002d01b6 0x7e007f803f81ffe7 0xa8fc00ff007f03ff

def z689 : W := mkw 0xffbfefb7fffddfa6 0xefff7fdf6ffffbbf 0xffffffffffffffff 0xffffffffffffffff

def z690 : W := mkw 0xffff7fedd3480003 0xfffffeffdba69000 0xfffffffec3800020 0x7bfffffffd870000

def z691 : W := mkw 0x2496800029240002 0x80492d0000524800 0x0007800000000000 0x00000f0000000000

def z692 : W := mkw 0x00080013c05bb408 0x040010002780b768 0x80380c7fc07ffc1f 0x5d007018ff80fff8

def z693 : W := mkw 0xda00270196804b04 0x63b4004e032d0096 0xfe000381ff8003e0 0xe7fc000703ff0007

def z694 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x0e3f83fe23f003b0 0xb01c7f07fc47e007

def z695 : W := mkw 0xda006f0192000000 0x63b400de03240000 0xfe007f81ff800060 0x6ffc00ff03ff0000

def z696 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x80387c7ec001fc07 0x090070f8fd8003f8

def z697 : W := mkw 0x8000000180000000 0x0300000003000000 0x80000001c0000000 0x4700000003800000

def z698 : W := mkw 0xffbfa7a5fb6c0003 0xffff7f4f4bf6d800 0xffff8381fffe0078 0x77ffff0703fffc00

def z699 : W := mkw 0x000100b000110080 0x0000020160002201 0x000003f000010384 0x88000007e0000207

def z700 : W := mkw 0x81605859801bb008 0x0702c0b0b3003760 0x01c07071007fe01e 0x5e0380e0e200ffc0

def z701 : W := mkw 0xda006f0004004200 0x43b400de00080084 0xfe007f813c01e3c6 0xeffc00ff027803c7

def z702 : W := mkw 0x061b85b7e1fbbda8 0x0c0c370b6fc3f77b 0x8e3f8fffe3ffffbf 0xfd1c7f1fffc7ffff

def z703 : W := mkw 0x25be8001fb6c0002 0xa44b7d0003f6d800 0x01ff8001fffe0078 0x1403ff0003fffc00

def z704 : W := mkw 0xefbecd01fbec9906 0xe7df7d9a03f7d932 0xffff8c01fffe1c79 0x77ffff1803fffc38

def z705 : W := mkw 0x0008001240510400 0x000010002480a208 0x0038007e00700010 0x10007000fc00e000

def z706 : W := mkw 0x165bb7f665f36fb0 0x182cb76feccbe6df 0x8e3ffffee3f1ffb7 0xfd1c7ffffdc7e3ff

def z707 : W := mkw 0xfff77fed9600d205 0xfbffeeffdb2c01a4 0xffffffffdc01fc47 0x7fffffffffb803f8

def z708 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c7f3813c7fe3de 0xa6e38fe70278ffc7

def z709 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfe3ffffe00000000 0x29fc7ffffc000000

def z710 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3f8ffec3f11fb5 0x991c7f1ffd87e23f

def z711 : W := mkw 0x25f710ec000a2009 0x9c4bee21d8001440 0x01ff807e000e0008 0x1003ff00fc001c00

def z712 : W := mkw 0x061b85b661fb2da8 0x0c0c370b6cc3f65b 0x8e3f8ffee3ff1fbd 0xfd1c7f1ffdc7fe3f

def z713 : W := mkw 0x0612050400800900 0x080c240a08010012 0x8e380c0ec3801c21 0x011c70181d870038

def z714 : W := mkw 0xeff75dec00000000 0x8bdfeebbd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z715 : W := mkw 0x35f732ec00000001 0x986bee65d8000000 0x71ff83fe00000000 0x30e3ff07fc000000

def z716 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3fffffe3f1ffb7 0xff1c7fffffc7e3ff

def z717 : W := mkw 0xfff77fec12000001 0xfbffeeffd8240000 0xfffffffe3f800060 0x7bfffffffc7f0000

def z718 : W := mkw 0xcf3a4d0dd3c89907 0xef9e749a1ba79132 0x8e380c0ec3801c21 0x011c70181d870038

def z719 : W := mkw 0xfff77fec08062011 0xdbffeeffd8100c40 0xfffffffe000e0008 0x7bfffffffc001c00

def z720 : W := mkw 0xda006f0d9680db05 0x6bb400de1b2d01b6 0xfe007f8fff81ffe7 0xeffc00ff1fff03ff

def z721 : W := mkw 0x873305a400000000 0x0b0e660b48000000 0x8fff8ffe00000000 0x7b1fff1ffc000000

def z722 : W := mkw 0x6dbe80007b6c0002 0xa4db7d0000f6d800 0x7fff80013ffe0078 0x76ffff00027ffc00

def z723 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8381ffff03fc 0xffffff0703fffe07

def z724 : W := mkw 0xb1adeaabec6cd698 0x17635bd557d8d9ad 0xf03f8f8efc001fc1 0xa1e07f1f1df8003f

def z725 : W := mkw 0xeff65d4c00000001 0xcbdfecba98000000 0xfffffc7e00000000 0x7bfffff8fc000000

def z726 : W := mkw 0x35f732ec04004201 0x986bee65d8080084 0x71fff3ff3c01e3c6 0xfee3ffe7fe7803c7

def z727 : W := mkw 0xfff77fed80000001 0xdbffeeffdb000000 0xffffffffc0000000 0x7fffffffff800000

def z728 : W := mkw 0x37f737ec00000001 0xd86fee6fd8000000 0x01ff83fe00000000 0x1003ff07fc000000

def z729 : W := mkw 0xedb68001ba240000 0xa3db6d0003744800 0xffff8001fffe0078 0x77ffff0003fffc00

def z730 : W := mkw 0xa5be8001e96c0000 0x074b7d0003d2d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z731 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0x7ffff3fe00000000 0x32ffffe7fc000000

def z732 : W := mkw 0x6cd6d85a3b37b40a 0xa0d9adb0b4766f68 0x7e07fc7e3f81fc67 0x28fc0ff8fc7f03f8

def z733 : W := mkw 0x1249ffedfb6c0003 0x7c2493ffdbf6d800 0x00007ffffffe0078 0x0c0000fffffffc00

def z734 : W := mkw 0x061305a400000000 0x080c260b48000000 0x8e3f8ffee3800020 0x7d1c7f1ffdc70000

def z735 : W := mkw 0xfff77fed9a0c0003 0xffffeeffdb341800 0xffffffffff8e0068 0x7fffffffffff1c00

def z736 : W := mkw 0xce1305a400000000 0x0b9c260b48000000 0xfe3f8ffe00000000 0x7bfc7f1ffc000000

def z737 : W := mkw 0x7ed77fec00000001 0xd8fdaeffd8000000 0xfe3ffffe00000000 0x79fc7ffffc000000

def z738 : W := mkw 0xdb206f019688db04 0x67b640de032d11b6 0xffc07f81ff8fffef 0xefff80ff03ff1fff

def z739 : W := mkw 0xde136fa59600d204 0x6bbc26df4b2c01a4 0xfe3fffff1c00e042 0x7bfc7ffffe3801c0

def z740 : W := mkw 0xf9ecfa5a61f10da1 0xd3f3d9f4b4c3e21b 0x71c07000e3f11fb5 0x86e380e001c7e23f

def z741 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0x7e007381ff81ffe7 0xa6fc00e703ff03ff

def z742 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8c7ffffe0078 0x7fffff18fffffc00

def z743 : W := mkw 0x5a006f001680db04 0x60b400de002d01b6 0xfe007f80ff81ffe7 0xedfc00ff01ff03ff

def z744 : W := mkw 0x0412000000000000 0x0008240000000000 0x8e3f8000e3800020 0x751c7f0001c70000

def z745 : W := mkw 0xedbec809fb6c900a 0xa7db7d9013f6d920 0xffff8001fffe0078 0x77ffff0003fffc00

def z746 : W := mkw 0x87334dac00000000 0x0b0e669b58000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z747 : W := mkw 0x061b05b640d10d00 0x080c360b6c81a21a 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z748 : W := mkw 0xdc1beab7f771d6a4 0x6bb837d56feee3ad 0x703ff07f1c70e052 0x12e07fe0fe38e1c0

def z749 : W := mkw 0x37f737ec00000001 0x986fee6fd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z750 : W := mkw 0xfed77fe59680db04 0x7bfdaeffcb2d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z751 : W := mkw 0xedbec809fb6c0003 0xe7db7d9013f6d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z752 : W := mkw 0xcf334dad92809905 0xeb9e669b5b250132 0x8e3f8ffee3811fa5 0xfd1c7f1ffdc7023f

def z753 : W := mkw 0xeff715ec00000001 0x9bdfee2bd8000000 0xffff8ffe00000000 0x7bffff1ffc000000

def z754 : W := mkw 0xeff75dec00000001 0xdbdfeebbd8000000 0xffff8c7e00000000 0x73ffff18fc000000

def z755 : W := mkw 0xfff77fec000a2009 0xdfffeeffd8001440 0xfffffffe000e0008 0x7bfffffffc001c00

def z756 : W := mkw 0x00088012697d04a2 0x0400110024d2fa09 0x00000000007e0018 0x000000000000fc00

def z757 : W := mkw 0xeac5ddf1bab7b994 0x73d58bbbe3756f73 0x8fc78c70c3fe1c39 0x111f8f18e187fc38

def z758 : W := mkw 0xdd7b32f1d75b6292 0xb7baf665e3aeb6c5 0x8e3873f0c381e3a6 0x891c70e7e18703c7

def z759 : W := mkw 0x00088013fb7f240a 0x2400110027f6fe48 0x00000001fffe0078 0x0400000003fffc00

def z760 : W := mkw 0x061385b420b10980 0x080c270b68416213 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z761 : W := mkw 0xfff77fec00800901 0xdbffeeffd8010012 0xfffffffec3801c21 0x7bfffffffd870038

def z762 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x8e000000e3f11fb5 0xe51c000001c7e23f

def z763 : W := mkw 0x37beef006decdb06 0xc46f7dde00dbd9b6 0x01ffff80007fff9f 0x9803ffff0000ffff

def z764 : W := mkw 0x0008801260710480 0x0000110024c0e209 0x00000000e0711f95 0x8400000001c0e23f

def z765 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3f8ffee3811fa5 0xa91c7f1ffdc7023f

def z766 : W := mkw 0xfff77fec16804b05 0xfbffeeffd82d0096 0xffffffff3f81e3e6 0xfffffffffe7f03c7

def z767 : W := mkw 0x6c9680003b240002 0xa0d92d0000764800 0x7fc780003ffe0078 0x30ff8f00007ffc00

def z768 : W := mkw 0x877b5dffc0dbbd08 0x0f0ef6bbff81b77a 0x8fffffffe3ffffbf 0xff1fffffffc7ffff

def z769 : W := mkw 0x061305a59680db04 0x280c260b4b2d01b6 0x8e3f8fffff81ffe7 0xfd1c7f1fffff03ff

def z770 : W := mkw 0xda08ef13feffff9c 0x67b411de27fdffff 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z771 : W := mkw 0xfff77fed92809905 0xfbffeeffdb250132 0xffffffffc381fc27 0x7fffffffff8703f8

def z772 : W := mkw 0xffb76fa400000000 0xcbff6edf48000000 0xfffffffe00000000 0x7bfffffffc000000

def z773 : W := mkw 0xedf710ed9a0c0003 0xbfdbee21db341800 0x71ff807f1c0e0048 0x12e3ff00fe381c00

def z774 : W := mkw 0xedbec801fb6c0002 0xa7db7d9003f6d800 0xfffffc01fffe0078 0x7ffffff803fffc00

def z775 : W := mkw 0x0208851261f10da0 0x0004110a24c3e21b 0x00000f80e3f11fb5 0x8c00001f01c7e23f

def z776 : W := mkw 0xc968585bd25bb40a 0xa792d0b0b7a4b768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z777 : W := mkw 0xfff737ec00000001 0xdbffee6fd8000000 0xffff83fe00000000 0x73ffff07fc000000

def z778 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xffffffff3f80e3e2 0xfbfffffffe7f01c7

def z779 : W := mkw 0xce134da400000000 0x4b9c269b48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z780 : W := mkw 0xfff77fed9e0e6213 0xffffeeffdb3c1cc4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z781 : W := mkw 0x0008801269fd0da2 0x0400110024d3fa1b 0x00000000e3ff1fbd 0x8400000001c7fe3f

def z782 : W := mkw 0x7e97a7a43fa44ba6 0xe8fd2f4f487f4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z783 : W := mkw 0xf9e47a499e0ef21a 0xb7f3c8f4933c1de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z784 : W := mkw 0x12417ffc0493fb95 0x582482fff80927f7 0x00007ffe0001ff87 0x880000fffc0003ff

def z785 : W := mkw 0xedbec801fb6c9002 0xa7db7d9003f6d920 0xfffff001fffee07a 0x77ffffe003fffdc0

def z786 : W := mkw 0xfff77fec04004201 0xdbffeeffd8080084 0xfffffffe0001e386 0xfbfffffffc0003c7

def z787 : W := mkw 0x0048585a4053b408 0x000090b0b480a768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z788 : W := mkw 0xfff77fed9600d205 0xfbffeeffdb2c01a4 0xffffffffff80e062 0x7fffffffffff01c0

def z789 : W := mkw 0xe9ac8001fa6c0000 0x27d3590003f4d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z790 : W := mkw 0xa1e4584800000000 0x0343c8b090000000 0xf1fffc7e00000000 0x7be3fff8fc000000

def z791 : W := mkw 0x269705a400000001 0x984d2e0b48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z792 : W := mkw 0x12417ffe0493ff0d 0x582482fffc0927fe 0x00007ffe0001ff87 0x880000fffc0003ff

def z793 : W := mkw 0xc808c813fb7fb40a 0x2790119027f6ff68 0xfe007c01fffffc7f 0x6ffc00f803fffff8

def z794 : W := mkw 0xc968585bd25bb40c 0x6792d0b0b7a4b768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z795 : W := mkw 0xfff77fed92009005 0xfbffeeffdb240120 0xfffffffe00000000 0x7bfffffffc000000

def z796 : W := mkw 0xfff77fec04004201 0xdbffeeffd8080084 0xffffffff1c00e042 0x7bfffffffe3801c0

def z797 : W := mkw 0x1208ef1265f1dfa4 0x402411de24cbe3bf 0x00007f80e3f1ffb7 0x8c0000ff01c7e3ff

def z798 : W := mkw 0x816058598013b000 0x0302c0b0b3002760 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z799 : W := mkw 0xda08ef13fff7ffb4 0x63b411de27ffefff 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z800 : W := mkw 0x00088013fbffbdaa 0x2400110027f7ff7b 0x00000001ffffffff 0x8400000003ffffff

def z801 : W := mkw 0xcf32cd1c2c376291 0xcb9e659a38586ec5 0x8e380c0f3c7fe3de 0x851c70181e78ffc7

def z802 : W := mkw 0xc968585bc05bb409 0xc792d0b0b780b768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z803 : W := mkw 0x27b705a400000000 0x884f6e0b48000000 0x8fff8ffe00000000 0x791fff1ffc000000

def z804 : W := mkw 0x36d737e40c066210 0x186dae6fc8180cc4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z805 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x71ff807e00000000 0x72e3ff00fc000000

def z806 : W := mkw 0xedbe8003fb6c940a 0xa7db7d0007f6d928 0xffff8001fffe1c79 0x77ffff0003fffc38

def z807 : W := mkw 0x30c5b2fc2c376291 0x18618b65f8586ec5 0x71c7f3ff3c7fe3de 0xfee38fe7fe78ffc7

def z808 : W := mkw 0xffb727a400000001 0xdbff6e4f48000000 0xffff8ffe00000000 0x7bffff1ffc000000

def z809 : W := mkw 0xfff77fed92000001 0xfbffeeffdb240000 0xfffffffec3800020 0x7bfffffffd870000

def z810 : W := mkw 0xca088513fbfd0da2 0x2794110a27f7fa1b 0xfe000f81ffff1ffd 0xeffc001f03fffe3f

def z811 : W := mkw 0xedf6584992009000 0xa3dbecb093240120 0xfffffc7fff81fc67 0x7ffffff8ffff03f8

def z812 : W := mkw 0x249e8001fb6c0002 0x24493d0003f6d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z813 : W := mkw 0x00088013feffff9c 0x2400110027fdffff 0x00000001ffffffff 0x8400000003ffffff

def z814 : W := mkw 0xfff77fec13000003 0xfbffeeffd8260000 0xfffffffe03800020 0x7bfffffffc070000

def z815 : W := mkw 0x5a006f019680db04 0x60b400de032d01b6 0x7e007f81ff81ffe7 0xacfc00ff03ff03ff

def z816 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xfe007f80ff81ffe7 0xa9fc00ff01ff03ff

def z817 : W := mkw 0x7e97a7a43ea44b95 0xf8fd2f4f487d4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z818 : W := mkw 0xfff77fec04804b01 0xdbffeeffd8090096 0xffffffffff81ffe7 0xffffffffffff03ff

def z819 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8000fffe0078 0x31ffff0001fffc00

def z820 : W := mkw 0x0008801265f1dfa4 0x0000110024cbe3bf 0x00000000e3f1ffb7 0x8400000001c7e3ff

def z821 : W := mkw 0x00088013e97fb40a 0x0400110027d2ff68 0x00000001c07ffc1f 0x040000000380fff8

def z822 : W := mkw 0x7e9727a416804b05 0xf8fd2e4f482d0096 0xfe3f8ffeff811fe5 0xfdfc7f1ffdff023f

def z823 : W := mkw 0xda08ef13fffddfa6 0x67b411de27fffbbf 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z824 : W := mkw 0xfff77fec04804b05 0xdbffeeffd8090096 0xfffffffe00000380 0xfbfffffffc000007

def z825 : W := mkw 0x2084800028240000 0x0041090000504800 0xffc78001fffe0078 0x77ff8f0003fffc00

def z826 : W := mkw 0x1008a21265f14fa0 0x0020114424cbe29f 0x70007381fff1fff7 0xeee000e703ffe3ff

def z827 : W := mkw 0x12417ffe0493ffb8 0x182482fffc0927ff 0x00007ffe0001ff87 0x880000fffc0003ff

def z828 : W := mkw 0x061305a400800900 0x080c260b48010012 0x0e078380238003a0 0xa01c0f0700470007

def z829 : W := mkw 0xfdf77aec00000001 0xdbfbeef5d8000000 0xf1fffc7e00000000 0x5be3fff8fc000000

def z830 : W := mkw 0xe9ecd85bfb7fb40a 0xa7d3d9b0b7f6ff68 0x71c07001fffffc7f 0x06e380e003fffff8

def z831 : W := mkw 0xfff77fec0480db05 0xdbffeeffd80901b6 0xffffffff3c01ffc7 0xfffffffffe7803ff

def z832 : W := mkw 0x061305b600910da0 0x080c260b6c01221b 0x8e3f8ffee3811fa5 0xfd1c7f1ffdc7023f

def z833 : W := mkw 0x120027019680db04 0x2024004e032d01b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z834 : W := mkw 0x3085a2b02c354280 0x00610b4560586a85 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z835 : W := mkw 0x000880127bf50da2 0x2000110024f7ea1b 0x00000000fff11ff5 0x8400000001ffe23f

def z836 : W := mkw 0xedb700a400000000 0x8bdb6e0148000000 0xffff807e00000000 0x73ffff00fc000000

def z837 : W := mkw 0x8773ddeda1aab9a8 0x0f0ee7bbdb435573 0x0fc7f381238ee3aa 0xa21f8fe702471dc7

def z838 : W := mkw 0x30c5b2f62c3766b0 0x18618b65ec586ecd 0x71c7f3ff3c7fe3de 0xfee38fe7fe78ffc7

def z839 : W := mkw 0x0008801265f36fb0 0x0000110024cbe6df 0x00000000e3f1ffb7 0x8400000001c7e3ff

def z840 : W := mkw 0xeff75dec00000001 0xdbdfeebbd8000000 0x8fff8ffe00000000 0x791fff1ffc000000

def z841 : W := mkw 0xb3e57fec00000001 0x5b67caffd8000000 0xf1fffffe00000000 0x7be3fffffc000000

def z842 : W := mkw 0x0168585bc05bb408 0x0402d0b0b780b768 0x01f87c7fc07ffc1f 0x1c03f0f8ff80fff8

def z843 : W := mkw 0x30c532f004136200 0x10618a65e00826c4 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z844 : W := mkw 0xfed77fe400000000 0x5bfdaeffc8000000 0xfffffffe00000000 0x7bfffffffc000000

def z845 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0xf1ffffff3c7fe3de 0xffe3fffffe78ffc7

def z846 : W := mkw 0xd808ea13f7f1dfa4 0x63b011d427efe3bf 0x70007001fff1fff7 0x86e000e003ffe3ff

def z847 : W := mkw 0x816158e800000000 0x0302c2b1d0000000 0x81fffffe00000000 0x7b03fffffc000000

def z848 : W := mkw 0xfff77fed8c0ef219 0xdfffeeffdb181de4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z849 : W := mkw 0x36d7b7f42cb76b90 0x186daf6fe8596ed7 0xffffffffffffffff 0xffffffffffffffff

def z850 : W := mkw 0xeba505b79a9d0da2 0xafd74a0b6f353a1b 0x71c00fff1c0f1fcd 0x8ae3801ffe381e3f

def z851 : W := mkw 0xfff77fec00800901 0xdbffeeffd8010012 0xfffffffe00011f85 0xfbfffffffc00023f

def z852 : W := mkw 0x369727a400000000 0x186d2e4f48000000 0xfe3f8ffe00000000 0x79fc7f1ffc000000

def z853 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xfe387fffff81ffe7 0xfffc70ffffff03ff

def z854 : W := mkw 0xfff77fed92809905 0xfbffeeffdb250132 0xffffffffff801c61 0x7fffffffffff0038

def z855 : W := mkw 0x9008ea13ec7ff698 0x072011d427d8ffed 0xf0007f81fc7fffdf 0xefe000ff03f8ffff

def z856 : W := mkw 0xcd3a8001f3680000 0x279a750003e6d000 0xffff8001fffe0078 0x77ffff0003fffc00

def z857 : W := mkw 0xedf658499a0eb00a 0xa7dbecb093341d60 0xfffffc7f1c0ee04a 0x7bfffff8fe381dc0

def z858 : W := mkw 0x061b85b669fd0da2 0x0c0c370b6cd3fa1b 0x8e3f8ffee3ff1fbd 0xfd1c7f1ffdc7fe3f

def z859 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x01c07001007ee01a 0x020380e00200fdc0

def z860 : W := mkw 0x3084a2102c376290 0x0061094420586ec5 0x71c7f3813c7fe3de 0xfee38fe70278ffc7

def z861 : W := mkw 0xfff77fec0c044211 0xdbffeeffd8180884 0xfffffffe1c000040 0x7bfffffffc380000

def z862 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0x7fff80013ffe0078 0x32ffff00027ffc00

def z863 : W := mkw 0x37f77fec00000001 0xd86feeffd8000000 0x8ffffffe00000000 0x791ffffffc000000

def z864 : W := mkw 0xb1ecfa5bec7ff698 0x1763d9f4b7d8ffed 0x71c07001fc7fffdf 0x86e380e003f8ffff

def z865 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xfffff001ffffe07e 0x7fffffe003ffffc0

def z866 : W := mkw 0x0008801265f14fa0 0x0000110024cbe29f 0x00000001fff1fff7 0x8400000003ffe3ff

def z867 : W := mkw 0x5b68375a56db6f0c 0x64b6d06eb4adb6de 0x7ff803fe3ffe03f8 0xb0fff007fc7ffc07

def z868 : W := mkw 0x00088013e87fb408 0x0400110027d0ff68 0x00000001fc7ffc5f 0x0400000003f8fff8

def z869 : W := mkw 0x25ff90fe697f24aa 0x8c4bff21fcd2fe49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z870 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0xfe3f8ffffff11ff5 0xfffc7f1fffffe23f

def z871 : W := mkw 0xfff77fed9a0eb00b 0xffffeeffdb341d60 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z872 : W := mkw 0xfff77fed9e0cd207 0xffffeeffdb3c19a4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z873 : W := mkw 0xfff77fec04004201 0xdbffeeffd8080084 0xfffffffe3c0003c0 0xfbfffffffc780007

def z874 : W := mkw 0x36d737e404804b00 0x186dae6fc8090096 0xffffffffff81ffe7 0xffffffffffff03ff

def z875 : W := mkw 0xce134da592809904 0x6b9c269b4b250132 0x8e3f8ffec3801c21 0x791c7f1ffd870038

def z876 : W := mkw 0xcf3305a400000000 0x8b9e660b48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z877 : W := mkw 0xdb206f099680db05 0xe3b640de132d01b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z878 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x00000000c3f01c31 0x000000000187e038

def z879 : W := mkw 0x30c4b2502c376200 0x00618964a0586ec4 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z880 : W := mkw 0x36de37464dc66f30 0x186dbc6e8c9b8cde 0xfff87c0fdf8efc6b 0x03fff0f81fbf1df8

def z881 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c7f3f13c7ee3da 0xb2e38fe7e278fdc7

def z882 : W := mkw 0xfff77fec1a040003 0xfbffeeffd8340800 0xfffffffe1c000040 0x7bfffffffc380000

def z883 : W := mkw 0xdf737fed9680db04 0x6bbee6ffdb2d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z884 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x01fff07e00000000 0x5a03ffe0fc000000

def z885 : W := mkw 0xec968001bb240002 0xa3d92d0003764800 0xffc78001fffe0078 0x77ff8f0003fffc00

def z886 : W := mkw 0x124137f004936b90 0x1024826fe00926d7 0x00007ff00001ff87 0x880000ffe00003ff

def z887 : W := mkw 0x30c5b2fa2c376698 0x10618b65f4586ecd 0x71c7f3ff3c7fe3de 0xfee38fe7fe78ffc7

def z888 : W := mkw 0x25ff90f6697f24b2 0x9c4bff21ecd2fe49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z889 : W := mkw 0x00088013f7fbffac 0x2400110027eff7ff 0x00000001ffffffff 0x8400000003ffffff

def z890 : W := mkw 0xcf3a4d07d3c89d26 0xef9e749a0fa7913a 0x8e380c0ec3801c21 0x011c70181d870038

def z891 : W := mkw 0x4e1305a400000001 0xc89c260b48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z892 : W := mkw 0x8168585bd35bb40a 0x2702d0b0b7a6b768 0x81f87c7fc3fffc3f 0x5f03f0f8ff87fff8

def z893 : W := mkw 0xedbe80007b6c0002 0xa7db7d0000f6d800 0xffff80003ffe0078 0x73ffff00007ffc00

def z894 : W := mkw 0xdf737fec00000000 0x4bbee6ffd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z895 : W := mkw 0x020985b260f10d80 0x0004130b64c1e21b 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z896 : W := mkw 0x8208cd13e1fbbda8 0x0704119a27c3f77b 0x8e007f81e3ffffbf 0xef1c00ff03c7ffff

def z897 : W := mkw 0x857358ec00000000 0x0b0ae6b1d8000000 0x81fffc7e00000000 0x5b03fff8fc000000

def z898 : W := mkw 0x7e9f27b7c05bb409 0xdcfd3e4f6f80b768 0x7e078381c07ffc1f 0x24fc0f070380fff8

def z899 : W := mkw 0x249700a400000001 0x98492e0148000000 0x003f807e00000000 0x10007f00fc000000

def z900 : W := mkw 0x061305a400000000 0x080c260b48000000 0x8e3f8c7e00000000 0x111c7f18fc000000

def z901 : W := mkw 0x25f710ed9680db05 0xb84bee21db2d01b6 0x01ff807fff81ffe7 0x9403ff00ffff03ff

def z902 : W := mkw 0xefb705a592800900 0xabdf6e0b4b250012 0xffff8fffff811fe5 0xffffff1fffff023f

def z903 : W := mkw 0xf9e47a49960af20d 0xf7f3c8f4932c15e4 0x71c070011c0ee04a 0x02e380e002381dc0

def z904 : W := mkw 0x00088013e1f19da0 0x0000110027c3e33b 0x00000001e3f1ffb7 0x8400000003c7e3ff

def z905 : W := mkw 0x30c4b2502c376290 0x10618964a0586ec5 0x71c070011c7ee05a 0x02e380e00238fdc0

def z906 : W := mkw 0x25b700a400000000 0x884b6e0148000000 0x01ff807e00000000 0x1003ff00fc000000

def z907 : W := mkw 0x161327a404004200 0x082c264f48080084 0xfe3fffff3c01e3c6 0xfffc7ffffe7803c7

def z908 : W := mkw 0x061305a400000000 0x080c260b48000000 0x8e3f8ffec0011c05 0x7d1c7f1ffd800238

def z909 : W := mkw 0x061b05b641d10da0 0x080c360b6c83a21b 0x8e3f8ffec3811fa5 0xf91c7f1ffd87023f

def z910 : W := mkw 0xfff77fec1680db05 0xfbffeeffd82d01b6 0xfffffffe3f81ffe7 0xfbfffffffc7f03ff

def z911 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0xffc7f3f1ffffe3fe 0xffff8fe7e3ffffc7

def z912 : W := mkw 0x065315e400000000 0x080ca62bc8000000 0x8ffffffe00000000 0x7b1ffffffc000000

def z913 : W := mkw 0x3085a2a02c244290 0x10610b4540584885 0x71c7f3813c7fe3de 0xfee38fe70278ffc7

def z914 : W := mkw 0x00088013ffff6fb2 0x2400110027fffedf 0x00000001ffffffff 0x8400000003ffffff

def z915 : W := mkw 0x041b80b261710480 0x0008370164c2e209 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z916 : W := mkw 0x161327a400000000 0x082c264f48000000 0xfe3ffffe00000000 0x7bfc7ffffc000000

def z917 : W := mkw 0xedbe800dfb6c0003 0xafdb7d001bf6d800 0xffff800ffffe0078 0x77ffff001ffffc00

def z918 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xffffffff007e0018 0x7ffffffffe00fc00

def z919 : W := mkw 0xfff77fec04004291 0xdbffeeffd8080085 0xfffffffe00000380 0xfbfffffffc000007

def z920 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x00000380e3f11fb5 0xec00000701c7e23f

def z921 : W := mkw 0x0208851261f10da0 0x0004110a24c3e21b 0x0e000380e3f11fb5 0xa41c000701c7e23f

def z922 : W := mkw 0xfff77fed8480db05 0xdbffeeffdb0901b6 0xffffffffc001ff87 0xffffffffff8003ff

def z923 : W := mkw 0xedbe8007fb6c0422 0xafdb7d000ff6d808 0xffff800ffffe0078 0x77ffff001ffffc00

def z924 : W := mkw 0x7ff737ec16804b05 0xf8ffee6fd82d0096 0x7fff83fe3f8003e0 0xb0ffff07fc7f0007

def z925 : W := mkw 0x061b85a461e00900 0x080c370b48c3c012 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z926 : W := mkw 0x35f732ec0c066211 0x986bee65d8180cc4 0x71fff07f1c0ee04a 0x12e3ffe0fe381dc0

def z927 : W := mkw 0xfff77fed9e8cdb07 0xffffeeffdb3d19b6 0xffffffffff8fffef 0xffffffffffff1fff

def z928 : W := mkw 0xedbe8001fb6c9002 0xa7db7d0003f6d920 0xffff8001fffffc7f 0x77ffff0003fffff8

def z929 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x81f87fffe07fff9f 0xff03f0ffffc0ffff

def z930 : W := mkw 0x0008801277f14fa4 0x2000110024efe29f 0x00000000fff11ff5 0x8400000001ffe23f

def z931 : W := mkw 0x061305a4008009a0 0x080c260b48010013 0x8e3f8ffe00000380 0xf91c7f1ffc000007

def z932 : W := mkw 0xfff77fec00800901 0xdbffeeffd8010012 0xfffffffe238003a0 0xfbfffffffc470007

def z933 : W := mkw 0xa1e558e800000000 0x1343cab1d0000000 0x81fffc7e00000000 0x5b03fff8fc000000

def z934 : W := mkw 0xa5f6584800000000 0x834becb090000000 0x81fffc7e00000000 0x5b03fff8fc000000

def z935 : W := mkw 0x061b85b661f32da0 0x080c370b6cc3e65b 0x8e3f8fffe3ffffbf 0xfd1c7f1fffc7ffff

def z936 : W := mkw 0x25ff90fa697f249a 0x944bff21f4d2fe49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z937 : W := mkw 0xedbe800bfb6c040a 0xa7db7d0017f6d808 0xffff800ffffe0078 0x77ffff001ffffc00

def z938 : W := mkw 0x269705a400000000 0x084d2e0b48000000 0xffff8ffe00000000 0x7bffff1ffc000000

def z939 : W := mkw 0x16537fec0480db05 0x582ca6ffd80901b6 0x8e3ffffee381ffa7 0xfd1c7ffffdc703ff

def z940 : W := mkw 0x0168105a405b2408 0x0402d020b480b648 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z941 : W := mkw 0xfe976fa59680db05 0xfbfd2edf4b2d01b6 0xfe3fffffff81ffe7 0xfffc7fffffff03ff

def z942 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfffffffee3800020 0x7ffffffffdc70000

def z943 : W := mkw 0xfdf77aed9600d205 0xfbfbeef5db2c01a4 0x71fff07f1c00e042 0x12e3ffe0fe3801c0

def z944 : W := mkw 0xefbf85a5fbec0902 0xafdf7f0b4bf7d812 0xffff8fffffff1ffd 0xffffff1ffffffe3f

def z945 : W := mkw 0xf9e57ae800000001 0xd3f3caf5d0000000 0xf1fffffe00000000 0x7be3fffffc000000

def z946 : W := mkw 0xc8088013f3f10da0 0x2390110027e7e21b 0xfe000001fff11ff5 0xe7fc000003ffe23f

def z947 : W := mkw 0x87735ded80809900 0x0b0ee6bbdb010132 0x8fffffffe381ffa7 0xff1fffffffc703ff

def z948 : W := mkw 0x041300a400000000 0x0808260148000000 0x003f83fe00000000 0x78007f07fc000000

def z949 : W := mkw 0x061305a400000000 0x080c260b48000000 0x0e3f83fe00000000 0x301c7f07fc000000

def z950 : W := mkw 0x30c532e000000000 0x10618a65c0000000 0xf1fffffe00000000 0x7be3fffffc000000

def z951 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0x7fc78001fffe0078 0x26ff8f0003fffc00

def z952 : W := mkw 0xa5f758ed80009001 0x9b4beeb1db000120 0x81fffc7fc001fc07 0x5f03fff8ff8003f8

def z953 : W := mkw 0x061305a400800900 0x080c260b48010012 0x8e3f8ffe00011f85 0xf91c7f1ffc00023f

def z954 : W := mkw 0xffb76fac00000001 0xdbff6edf58000000 0xfe3f8ffe00000000 0x79fc7f1ffc000000

def z955 : W := mkw 0x30c4b2402c266210 0x1061896480584cc4 0x71c7f3813c7fe3de 0xfee38fe70278ffc7

def z956 : W := mkw 0x00088012617104a0 0x0000110024c2e209 0x0000000020710394 0x840000000040e207

def z957 : W := mkw 0x00088013e1f90da0 0x0400110027c3f21b 0x00000001e3ff1fbd 0x8400000003c7fe3f

def z958 : W := mkw 0x00088013edffffb8 0x0400110027dbffff 0x00000001ffffffff 0x8400000003ffffff

def z959 : W := mkw 0x7ed737e400000001 0xd8fdae6fc8000000 0xfffffffe00000000 0x7bfffffffc000000

def z960 : W := mkw 0x8168d85be1fbbda8 0x0702d1b0b7c3f77b 0x01c07001e3ffffbf 0x860380e003c7ffff

def z961 : W := mkw 0x7df732ec00000001 0xd8fbee65d8000000 0x71ff807e00000000 0x10e3ff00fc000000

def z962 : W := mkw 0xfff77fec0c066211 0xdbffeeffd8180cc4 0xffffffff3c0fe3ce 0xfffffffffe781fc7

def z963 : W := mkw 0x81284813c0599400 0x070250902780b328 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z964 : W := mkw 0xfff77fed92009001 0xfbffeeffdb240120 0xffffffffff81fc67 0x7fffffffffff03f8

def z965 : W := mkw 0x0000000000000000 0x0000000000000000 0x80380c7ec0011c05 0x5d007018fd800238

def z966 : W := mkw 0x5a08a71277f14fa4 0x60b4114e24efe29f 0x7e000380fff11ff5 0xa4fc000701ffe23f

def z967 : W := mkw 0x00088012697f240a 0x0400110024d2fe48 0x00000000007e0018 0x000000000000fc00

def z968 : W := mkw 0x00088013ff7ff69a 0x2400110027feffed 0x00000001ffffffff 0x8400000003ffffff

def z969 : W := mkw 0x7ff737ec00000001 0xd8ffee6fd8000000 0x7ffff3fe00000000 0x7affffe7fc000000

def z970 : W := mkw 0xfff77fed80009001 0xdbffeeffdb000120 0xffffffff0000e002 0x7bfffffffe0001c0

def z971 : W := mkw 0x00088013f3f19da4 0x2000110027e7e33b 0x00000000e3f11fb5 0x8400000001c7e23f

def z972 : W := mkw 0x8168585a40532400 0x0302d0b0b480a648 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z973 : W := mkw 0x061b85b669f72db0 0x080c370b6cd3ee5b 0x8e3f8ffee3ff1fbd 0xfd1c7f1ffdc7fe3f

def z974 : W := mkw 0xedf710ec00000001 0x9bdbee21d8000000 0x71ff807e00000000 0x12e3ff00fc000000

def z975 : W := mkw 0xedbec801fb6c9002 0xa7db7d9003f6d920 0xffff8c01fffe1c79 0x77ffff1803fffc38

def z976 : W := mkw 0x020985b661f10da0 0x0804130b6cc3e21b 0x00000380e3f11fb5 0x8400000701c7e23f

def z977 : W := mkw 0xa7f75dec00000001 0x9b4feebbd8000000 0x8ffffffe00000000 0x7b1ffffffc000000

def z978 : W := mkw 0x0412000000000000 0x0008240000000000 0x8e3f8c7e00000000 0x791c7f18fc000000

def z979 : W := mkw 0xca08cd13f3f19da4 0x6394119a27e7e33b 0x8e000c00e3f11fb5 0x851c001801c7e23f

def z980 : W := mkw 0xfff77fec04026211 0xdbffeeffd80804c4 0xfffffffe0000e002 0x7bfffffffc0001c0

def z981 : W := mkw 0x86134da580009000 0x0b0c269b4b000120 0x8e3fffffc001fc07 0x7f1c7fffff8003f8

def z982 : W := mkw 0x30c5b2e02c244200 0x10618b65c0584884 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z983 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x81f87c7ec07ffc1f 0x1903f0f8fd80fff8

def z984 : W := mkw 0x165337e400000000 0x182ca66fc8000000 0x8e3ffffe00000000 0x791c7ffffc000000

def z985 : W := mkw 0xb7f77fec00000001 0xdb6feeffd8000000 0x81fffffe00000000 0x5b03fffffc000000

def z986 : W := mkw 0xe88c8001fb6c0002 0x27d1190003f6d800 0xffc78001fffe0078 0x77ff8f0003fffc00

def z987 : W := mkw 0xfff77fed92809905 0xfbffeeffdb250132 0xfffffffee3811fa5 0xfffffffffdc7023f

def z988 : W := mkw 0xedbec801fb6c9006 0xe7db7d9003f6d920 0xffff8001fffe0078 0x77ffff0003fffc00

def z989 : W := mkw 0xfff77fed800ab009 0xdfffeeffdb001560 0xffffffffc00ffc0f 0x7fffffffff801ff8

def z990 : W := mkw 0x00088013e17bb408 0x0400110027c2f768 0x00000001e3fffc3f 0x0400000003c7fff8

def z991 : W := mkw 0x8160585a0013b408 0x0302c0b0b4002768 0x81f87c7f007ffc1f 0x5f03f0f8fe00fff8

def z992 : W := mkw 0xefb705a59a0c0002 0xafdf6e0b4b341800 0xffff8fff1c0e0048 0x7bffff1ffe381c00

def z993 : W := mkw 0x0008801261f32da0 0x0000110024c3e65b 0x00000001e3ffffbf 0x8400000003c7ffff

def z994 : W := mkw 0x073305ac00000001 0x880e660b58000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z995 : W := mkw 0x000880126df54fb0 0x0000110024dbea9f 0x00000000fff11ff5 0x8400000001ffe23f

def z996 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xfffffffec381ffa7 0xfbfffffffd8703ff

def z997 : W := mkw 0x7e97a7a43fa44b07 0xf8fd2f4f487f4896 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z998 : W := mkw 0x25f710ec08062011 0x984bee21d8100c40 0x01ff807e000e0008 0x1003ff00fc001c00

def z999 : W := mkw 0x34d732e400000000 0x1869ae65c8000000 0x71fff3fe00000000 0x7ae3ffe7fc000000

def z1000 : W := mkw 0xfdf77ae800000000 0x93fbeef5d0000000 0xfffffffe00000000 0x7bfffffffc000000

def z1001 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0x8ffffffe00000000 0x191ffffffc000000

def z1002 : W := mkw 0x061305a400800900 0x080c260b48010012 0x8e3f8ffec3801c21 0x791c7f1ffd870038

def z1003 : W := mkw 0xdb206f019680db04 0x63b640de032d01b6 0xfff87f81ff81ffe7 0xfffff0ff03ff03ff

def z1004 : W := mkw 0x061b05a641c00d20 0x080c360b4c83801a 0x8e3f8ffee3811fa5 0xfd1c7f1ffdc7023f

def z1005 : W := mkw 0xedbe0001d2480000 0xa7db7c0003a49000 0xffff8001fffe0078 0x77ffff0003fffc00

def z1006 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xffffffffdf80fc63 0x7bffffffffbf01f8

def z1007 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfffffffec0011c05 0x7ffffffffd800238

def z1008 : W := mkw 0x26d715e400000000 0x184dae2bc8000000 0x8fff8ffe00000000 0x791fff1ffc000000

def z1009 : W := mkw 0x30ccb2526df76fb0 0x10619964a4dbeedf 0x71c07001ffffffff 0x86e380e003ffffff

def z1010 : W := mkw 0xcf3a4d0fd2c89d0d 0xef9e749a1fa5913a 0x8e380c0ec3801c21 0x011c70181d870038

def z1011 : W := mkw 0xfdf67a4800000001 0xd3fbecf490000000 0xfffffc7e00000000 0x7bfffff8fc000000

def z1012 : W := mkw 0x00088012617104a0 0x0000110024c2e209 0x00000000e3f00030 0x0400000001c7e000

def z1013 : W := mkw 0x061385a421a009a0 0x080c270b48434013 0x8e3f8ffee3811fa5 0xfd1c7f1ffdc7023f

def z1014 : W := mkw 0xfff737e400000000 0x9bffee6fc8000000 0xfffffffe00000000 0x7bfffffffc000000

def z1015 : W := mkw 0x35f732ec00000001 0x986bee65d8000000 0x71fff07e00000000 0x12e3ffe0fc000000

def z1016 : W := mkw 0x12417ffe0493ffac 0x482482fffc0927ff 0x00007ffe0001ff87 0x880000fffc0003ff

def z1017 : W := mkw 0x0168585a405bb408 0x0402d0b0b480b768 0x81f87c7ec07ffc1f 0x5d03f0f8fd80fff8

def z1018 : W := mkw 0x0208851261f10da0 0x0004110a24c3e21b 0x8e000c00e3f11fb5 0x851c001801c7e23f

def z1019 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x80000c00e3f11fb5 0xcd00001801c7e23f

def z1020 : W := mkw 0x25ff90fe697f24b8 0x1c4bff21fcd2fe49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z1021 : W := mkw 0xfff77fec16004205 0xfbffeeffd82c0084 0xfffffffe1c000040 0x7bfffffffc380000

def z1022 : W := mkw 0x5a0027019680db04 0x60b4004e032d01b6 0x7e007381ff81ffe7 0xeefc00e703ff03ff

def z1023 : W := mkw 0xfff77fed80009001 0xdbffeeffdb000120 0xfffffffec0001c01 0x7bfffffffd800038

def z1024 : W := mkw 0xa5f758ec00000001 0x9b4beeb1d8000000 0x81ff8c7e00000000 0x1103ff18fc000000

def z1025 : W := mkw 0x6dbe80007b6c0002 0xa4db7d0000f6d800 0xffff8000fffe0078 0x75ffff0001fffc00

def z1026 : W := mkw 0xfff77fec080c0003 0xdfffeeffd8101800 0xfffffffe000e0008 0x7bfffffffc001c00

def z1027 : W := mkw 0x21e510e800000000 0x1043ca21d0000000 0x01ff807e00000000 0x1003ff00fc000000

def z1028 : W := mkw 0x5e1327a416804b04 0x68bc264f482d0096 0xfe3f8ffe3f8003e0 0xf9fc7f1ffc7f0007

def z1029 : W := mkw 0x25f758ec00000001 0x984beeb1d8000000 0x01fffc7e00000000 0x1803fff8fc000000

def z1030 : W := mkw 0xfff77fed9600d205 0xfbffeeffdb2c01a4 0xffffffff3c01e3c6 0xfffffffffe7803c7

def z1031 : W := mkw 0xcf3a4d0bd3c89d0e 0xe79e749a17a7913a 0x8e380c0ec3801c21 0x011c70181d870038

def z1032 : W := mkw 0x12417ff60493ffb4 0x582482ffec0927ff 0x00007ffe0001ff87 0x880000fffc0003ff

def z1033 : W := mkw 0xda08ef13f7fbffac 0x67b411de27eff7ff 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z1034 : W := mkw 0x0008801261710400 0x0000110024c2e208 0x00000000e3f11c35 0x0400000001c7e238

def z1035 : W := mkw 0x124137f004936b94 0x5024826fe00926d7 0x000073f00001e386 0x880000e7e00003c7

def z1036 : W := mkw 0x7e97a7a43fa44bb4 0x78fd2f4f487f4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z1037 : W := mkw 0xfe976fa400000001 0xdbfd2edf48000000 0xfe3ffffe00000000 0x7bfc7ffffc000000

def z1038 : W := mkw 0x00088013fffddfa6 0x2400110027fffbbf 0x00000001ffffffff 0x8400000003ffffff

def z1039 : W := mkw 0x045310ec00000001 0x1808a621d8000000 0x003f807e00000000 0x10007f00fc000000

def z1040 : W := mkw 0xedf758ec00000001 0xdbdbeeb1d8000000 0x01ff807e00000000 0x1003ff00fc000000

def z1041 : W := mkw 0x27f715ec00000001 0x984fee2bd8000000 0x0fff83fe00000000 0x301fff07fc000000

def z1042 : W := mkw 0xb5f77aec00000001 0x9b6beef5d8000000 0xf1fffffe00000000 0x7be3fffffc000000

def z1043 : W := mkw 0xedbec80bfb6c940a 0xa7db7d9017f6d928 0xfffffc0ffffffc7f 0x7ffffff81ffffff8

def z1044 : W := mkw 0x31e532e800000000 0x1063ca65d0000000 0x71fff3fe00000000 0x7ae3ffe7fc000000

def z1045 : W := mkw 0x000880126c776690 0x0000110024d8eecd 0x00000001fc7fffdf 0x8400000003f8ffff

def z1046 : W := mkw 0x041300a400000000 0x0808260148000000 0x803f8c7e00000000 0x59007f18fc000000

def z1047 : W := mkw 0xda08ef1261f10da0 0x43b411de24c3e21b 0xfe007f80e3f11fb5 0xeffc00ff01c7e23f

def z1048 : W := mkw 0xfdf77aec00000001 0xdbfbeef5d8000000 0xfffff07e00000000 0x73ffffe0fc000000

def z1049 : W := mkw 0xfdf732ec00000001 0x9bfbee65d8000000 0xfffff3fe00000000 0x7bffffe7fc000000

def z1050 : W := mkw 0x7e97a7a42da44bb1 0xd8fd2f4f485b4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z1051 : W := mkw 0xc968585bd25bb408 0x2792d0b0b7a4b768 0xf1f87c7fdc7ffc5f 0x5fe3f0f8ffb8fff8

def z1052 : W := mkw 0xfff77fed96004201 0xfbffeeffdb2c0084 0xffffffffff81e3e6 0xffffffffffff03c7

def z1053 : W := mkw 0x688480003a240000 0x20d1090000744800 0x7fc780013ffe0078 0x76ff8f00027ffc00

def z1054 : W := mkw 0x36d77fec00000001 0x586daeffd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z1055 : W := mkw 0xedb680003b240002 0xa3db6d0000764800 0xffff80013ffe0078 0x77ffff00027ffc00

def z1056 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfffffc7e00000000 0x13fffff8fc000000

def z1057 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x0000000023f003b0 0x800000000047e007

def z1058 : W := mkw 0xe9ac8001fb6c0002 0xa7d3590003f6d800 0x71c000011c7e0058 0x02e380000238fc00

def z1059 : W := mkw 0xfff77fec01800921 0xdbffeeffd8030012 0xfffffffe03800020 0x7bfffffffc070000

def z1060 : W := mkw 0xfdf77aec00000001 0xdbfbeef5d8000000 0x71fff3fe00000000 0x7ae3ffe7fc000000

def z1061 : W := mkw 0xedb6000000000000 0x83db6c0000000000 0xffff8c7e00000000 0x7bffff18fc000000

def z1062 : W := mkw 0x27f75dec00000001 0xd84feebbd8000000 0x01ff8c7e00000000 0x1003ff18fc000000

def z1063 : W := mkw 0xfff77fed92000001 0xfbffeeffdb240000 0xffffffff1c000040 0x7bfffffffe380000

def z1064 : W := mkw 0x053300ac00000001 0x880a660158000000 0x003f807e00000000 0x10007f00fc000000

def z1065 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8c01ffff1c7d 0x7fffff1803fffe38

def z1066 : W := mkw 0x16537fec00000001 0x582ca6ffd8000000 0x003ffffe00000000 0x18007ffffc000000

def z1067 : W := mkw 0xedf710ec00000001 0x9bdbee21d8000000 0x8fff807e00000000 0x111fff00fc000000

def z1068 : W := mkw 0xedbe800069640000 0x83db7d0000d2c800 0xffff8001fffe0078 0x77ffff0003fffc00

def z1069 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0x71c7f3f11c7fe3de 0x9ae38fe7e238ffc7

def z1070 : W := mkw 0xca004d0192809900 0x2394009a03250132 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1071 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0x71fffffe00000000 0x1ae3fffffc000000

def z1072 : W := mkw 0xfbe57fe99680db04 0x73f7caffd32d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z1073 : W := mkw 0xdf737fec00000001 0xdbbee6ffd8000000 0x8e3ffffe00000000 0x791c7ffffc000000

def z1074 : W := mkw 0x8572584800000000 0x030ae4b090000000 0x8ffffc7e00000000 0x7b1ffff8fc000000

def z1075 : W := mkw 0x6c9e8001fb6c0002 0xa4d93d0003f6d800 0x7fc78001fffe0078 0x76ff8f0003fffc00

def z1076 : W := mkw 0xfff77fed80089009 0xdfffeeffdb001120 0xfffffffe00000000 0x7bfffffffc000000

def z1077 : W := mkw 0x27f715ec00800901 0x984fee2bd8010012 0x8fff8ffee3811fa5 0xfd1fff1ffdc7023f

def z1078 : W := mkw 0x00088013e87fb498 0x0400110027d0ff69 0x00000001c07ffc1f 0x040000000380fff8

def z1079 : W := mkw 0xfff77fec0002b009 0xdbffeeffd8000560 0xfffffffe0000e002 0x7bfffffffc0001c0

def z1080 : W := mkw 0xfff77fec0400d205 0xdbffeeffd80801a4 0xfffffffe0000e002 0x7bfffffffc0001c0

def z1081 : W := mkw 0xfff77fec12800905 0xfbffeeffd8250012 0xfffffffe03800020 0x7bfffffffc070000

def z1082 : W := mkw 0x37f77fec00000001 0xd86feeffd8000000 0x71fffffe00000000 0x7ae3fffffc000000

def z1083 : W := mkw 0xedbe8001fb6c0002 0xa7db7d0003f6d800 0xffff8001dffe0078 0x13ffff0003bffc00

def z1084 : W := mkw 0xec9e8001fb640000 0x23d93d0003f6c800 0xffff8001fffe0078 0x77ffff0003fffc00

def z1085 : W := mkw 0xfff77fec08040001 0xdbffeeffd8100800 0xffffffff1c0e0048 0x7bfffffffe381c00

def z1086 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x8fff807e00000000 0x711fff00fc000000

def z1087 : W := mkw 0x12417ffa0493ff9c 0x502482fff40927ff 0x00007ffe0001ff87 0x880000fffc0003ff

def z1088 : W := mkw 0xfff77fed96804b05 0xfbffeeffdb2d0096 0xffffffffff8003e0 0xffffffffffff0007

def z1089 : W := mkw 0x061305a400000000 0x080c260b48000000 0x8e3f8ffe20010384 0xfd1c7f1ffc400207

def z1090 : W := mkw 0x6c9e80007b640002 0xa0d93d0000f6c800 0xffff8001fffe0078 0x77ffff0003fffc00

def z1091 : W := mkw 0xdf336fad9680db05 0xebbe66df5b2d01b6 0xfe3fffffff81ffe7 0xfffc7fffffff03ff

def z1092 : W := mkw 0xcf3a4d0fd3c89d2c 0x6f9e749a1fa7913a 0x8e380c0ec3801c21 0x011c70181d870038

def z1093 : W := mkw 0xdb206f099688db0c 0x67b640de132d11b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1094 : W := mkw 0x30c5b2f22c376690 0x10618b65e4586ecd 0x71c7ffff3c7fffdf 0xfee38ffffe78ffff

def z1095 : W := mkw 0x6df710ec00000001 0x98dbee21d8000000 0x7fff807e00000000 0x30ffff00fc000000

def z1096 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x01ff83fe00000000 0x7803ff07fc000000

def z1097 : W := mkw 0xa5f758ec00000001 0x9b4beeb1d8000000 0x01fff07e00000000 0x1203ffe0fc000000

def z1098 : W := mkw 0xdf336fac00000001 0xcbbe66df58000000 0xfe3ffffe00000000 0x7bfc7ffffc000000

def z1099 : W := mkw 0xeff75ded92809905 0xfbdfeebbdb250132 0x8fff8c7ec3801c21 0x111fff18fd870038

def z1100 : W := mkw 0x6ff715ec00000001 0xd8dfee2bd8000000 0x0fff807e00000000 0x101fff00fc000000

def z1101 : W := mkw 0xda00270196804b00 0x23b4004e032d0096 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1102 : W := mkw 0xcf334dac00000001 0xcb9e669b58000000 0x8e3f8c7e00000000 0x111c7f18fc000000

def z1103 : W := mkw 0x00088012697724b0 0x0000110024d2ee49 0x00000000007e0018 0x000000000000fc00

def z1104 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xffffffff0001e006 0x7ffffffffe0003c0

def z1105 : W := mkw 0x16136fa40480db04 0x482c26df480901b6 0x8e3ffffe0001ff87 0xf91c7ffffc0003ff

def z1106 : W := mkw 0x00088013ffffff0e 0x2400110027fffffe 0x00000001ffffffff 0x8400000003ffffff

def z1107 : W := mkw 0xdb206f019688db06 0xe7b640de032d11b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1108 : W := mkw 0x30c5b2f02c376290 0x10618b65e0586ec5 0xf1c7fff1fc7fffdf 0xffe38fffe3f8ffff

def z1109 : W := mkw 0x061a851661f10da0 0x080c350a2cc3e21b 0x0e000000e3f11fb5 0x841c000001c7e23f

def z1110 : W := mkw 0xedbec809fb6c0002 0xa7db7d9013f6d800 0xffff8c0ffffe0078 0x77ffff181ffffc00

def z1111 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8fff8fffe3ff1fbd 0xff1fff1fffc7fe3f

def z1112 : W := mkw 0xfff77fed8400d201 0xdbffeeffdb0801a4 0xfffffffffc01ffc7 0xfffffffffff803ff

def z1113 : W := mkw 0x24d710e400000000 0x1849ae21c8000000 0x01ff807e00000000 0x1003ff00fc000000

def z1114 : W := mkw 0x00481053c05bb408 0x04009020a780b768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z1115 : W := mkw 0xfff77fed92800901 0xfbffeeffdb250012 0xffffffffff811fe5 0xffffffffffff023f

def z1116 : W := mkw 0x8008c813e1f19da0 0x0300119027c3e33b 0x80007c01e3f1ffb7 0xcf0000f803c7e3ff

def z1117 : W := mkw 0xfff77fed9e06f215 0xfbffeeffdb3c0de4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z1118 : W := mkw 0x06134dac00000001 0x480c269b58000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z1119 : W := mkw 0xf9e47a499e06f215 0xf3f3c8f4933c0de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z1120 : W := mkw 0x25f710ec080c0003 0x9c4bee21d8101800 0x01ff807e000e0008 0x1003ff00fc001c00

def z1121 : W := mkw 0x35f732ec00000001 0x986bee65d8000000 0x01fff3fe00000000 0x1803ffe7fc000000

def z1122 : W := mkw 0x81685849c0489000 0x0702d0b093809120 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z1123 : W := mkw 0x1041b2f024336280 0x00208365e04866c5 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z1124 : W := mkw 0xeff75dec00000001 0xdbdfeebbd8000000 0x8ffffc7e00000000 0x5b1ffff8fc000000

def z1125 : W := mkw 0x97737fec00000001 0x5b2ee6ffd8000000 0x8ffffffe00000000 0x7b1ffffffc000000

def z1126 : W := mkw 0x0008801261f3bda8 0x0000110024c3e77b 0x00000000e3f1ffb7 0x8400000001c7e3ff

def z1127 : W := mkw 0x35f77aec00000001 0xd86beef5d8000000 0x01fff07e00000000 0x1003ffe0fc000000

def z1128 : W := mkw 0x0168585a405bb408 0x0402d0b0b480b768 0x01f87c7f007ffc1f 0x5e03f0f8fe00fff8

def z1129 : W := mkw 0x00088013e07bb488 0x0400110027c0f769 0x00000001e07fff9f 0x8400000003c0ffff

def z1130 : W := mkw 0xda08ef13ffffff0e 0x67b411de27fffffe 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z1131 : W := mkw 0xfff77fec0480db05 0xdbffeeffd80901b6 0xfffffffee381ffa7 0xfffffffffdc703ff

def z1132 : W := mkw 0x2496800029240000 0x00492d0000524800 0x7fc780013ffe0078 0x76ff8f00027ffc00

def z1133 : W := mkw 0x0008801269f72db0 0x0000110024d3ee5b 0x00000000e3ff1fbd 0x8400000001c7fe3f

def z1134 : W := mkw 0x061b85b661f10da0 0x080c370b6cc3e21b 0x8e3f8ffee3f01fb1 0xb11c7f1ffdc7e03f

def z1135 : W := mkw 0xe9a48001ba2c0002 0xa7d3490003745800 0xffc78001fffe0078 0x77ff8f0003fffc00

def z1136 : W := mkw 0xfff77fec00809905 0xdbffeeffd8010132 0xfffffffe00001c01 0x7bfffffffc000038

def z1137 : W := mkw 0xf9e47a499e0cd207 0xf7f3c8f4933c19a4 0x71c070011c0ee04a 0x02e380e002381dc0

def z1138 : W := mkw 0xfff77fed92080003 0xffffeeffdb241000 0xfffffffe00000000 0x7bfffffffc000000

def z1139 : W := mkw 0xce1305a592000000 0x2b9c260b4b240000 0xfe3f8fffff800060 0x7ffc7f1fffff0000

def z1140 : W := mkw 0x25f6104800000000 0x804bec2090000000 0x01ff807e00000000 0x1003ff00fc000000

def z1141 : W := mkw 0xf9e47a499e0ef21c 0x77f3c8f4933c1de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z1142 : W := mkw 0xfff77fed960af20d 0xffffeeffdb2c15e4 0xffffffff1c0ee04a 0x7bfffffffe381dc0

def z1143 : W := mkw 0x061a851261f10d00 0x000c350a24c3e21a 0x8e3f8ffee3f11fb5 0xfd1c7f1ffdc7e23f

def z1144 : W := mkw 0x00088013e17bb4a8 0x0400110027c2f769 0x00000001c07ffc1f 0x040000000380fff8

def z1145 : W := mkw 0x00088012617b24a8 0x0400110024c2f649 0x00000000007e0018 0x000000000000fc00

def z1146 : W := mkw 0x20c590f028372080 0x00418b21e0506e41 0x71c7f3f13c7fe3de 0xfee38fe7e278ffc7

def z1147 : W := mkw 0x0008801269f50da0 0x0000110024d3ea1b 0x00000001ffff1ffd 0x8400000003fffe3f

def z1148 : W := mkw 0x80485853c053b400 0x030090b0a780a768 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z1149 : W := mkw 0x87735ded800ab008 0x0f0ee6bbdb001560 0x8fffffff000ee00a 0x7b1ffffffe001dc0

def z1150 : W := mkw 0xd80022019680db04 0x23b00044032d01b6 0xfe007381ff81ffe7 0xeffc00e703ff03ff

def z1151 : W := mkw 0x00088013f3f10da0 0x2000110027e7e21b 0x00000001fff11ff5 0x8400000003ffe23f

def z1152 : W := mkw 0x12006f000480db04 0x402400de000901b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1153 : W := mkw 0xda006f019680db04 0x63b400de032d01b6 0xffc07f81ffffffff 0xffff80ff03ffffff

def z1154 : W := mkw 0xfff67f499680db04 0xe3ffecfe932d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z1155 : W := mkw 0xfbe57fe800000000 0x53f7caffd0000000 0xfffffffe00000000 0x7bfffffffc000000

def z1156 : W := mkw 0xedf758ec00000001 0x9bdbeeb1d8000000 0xfffffc7e00000000 0x7bfffff8fc000000

def z1157 : W := mkw 0x7e97a7a43fa44bb2 0xb8fd2f4f487f4897 0x7e0783803f8003e0 0xa0fc0f07007f0007

def z1158 : W := mkw 0x12417ffe04936fb1 0x582482fffc0926df 0x00007ffe0001ff87 0x880000fffc0003ff

def z1159 : W := mkw 0x8168585a405bb408 0x0702d0b0b480b768 0x81f87c7e007ffc1f 0x5b03f0f8fc00fff8

def z1160 : W := mkw 0x1208a7126df76fb0 0x0024114e24dbeedf 0xfe007f81ffffffff 0xeffc00ff03ffffff

def z1161 : W := mkw 0xedbe8003fb6c0402 0xa7db7d0007f6d808 0xffff8c0ffffe1c79 0x77ffff181ffffc38

def z1162 : W := mkw 0x27f715ec00000001 0x984fee2bd8000000 0x8fff8c7e00000000 0x111fff18fc000000

def z1163 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0xf1f87c7ffc7ffc5f 0x7fe3f0f8fff8fff8

def z1164 : W := mkw 0x7ff77fec00000001 0xd8ffeeffd8000000 0x7ffffffe00000000 0x38fffffffc000000

def z1165 : W := mkw 0xedf6104800000000 0x83dbec2090000000 0xffff807e00000000 0x73ffff00fc000000

def z1166 : W := mkw 0x8168585bd25bb408 0x2702d0b0b7a4b768 0x81f87c7ffffffc7f 0x5f03f0f8fffffff8

def z1167 : W := mkw 0xfff77fed80809901 0xdbffeeffdb010132 0xffffffffe381ffa7 0xffffffffffc703ff

def z1168 : W := mkw 0xb1e57ae98400d200 0x1363caf5d30801a4 0xf1fffffffc01ffc7 0xffe3fffffff803ff

def z1169 : W := mkw 0x06535dec00000000 0x080ca6bbd8000000 0x8e3ffffe00000000 0x791c7ffffc000000

def z1170 : W := mkw 0x81681053c05b2400 0x0702d020a780b648 0x81f87c7fc07ffc1f 0x5f03f0f8ff80fff8

def z1171 : W := mkw 0xfff77fed9e86fb15 0xfbffeeffdb3d0df6 0xffffffffff8fffef 0xffffffffffff1fff

def z1172 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xffff8ffe00000000 0x31ffff1ffc000000

def z1173 : W := mkw 0x0008801261fb2da8 0x0400110024c3f65b 0x00000000e3ff1fbd 0x8400000001c7fe3f

def z1174 : W := mkw 0x061305a400800900 0x080c260b48010012 0x8e3f8ffe238003a0 0xf91c7f1ffc470007

def z1175 : W := mkw 0xa5f710ec00000001 0x9b4bee21d8000000 0x81ff807e00000000 0x5303ff00fc000000

def z1176 : W := mkw 0xfff77fec008009a1 0xdbffeeffd8010013 0xfffffffe00000380 0xfbfffffffc000007

def z1177 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xfffffffe20010384 0xfffffffffc400207

def z1178 : W := mkw 0x124137f404936bb0 0x1824826fe80926d7 0x000073f00001e386 0x880000e7e00003c7

def z1179 : W := mkw 0x27f715ec00000001 0x984fee2bd8000000 0x01ff8ffe00000000 0x1803ff1ffc000000

def z1180 : W := mkw 0xb1e57ae98c0ef218 0x1763caf5d3181de4 0xf1ffffff1c0ee04a 0x7be3fffffe381dc0

def z1181 : W := mkw 0x00088013f3f90da2 0x2400110027e7f21b 0x00000000e3f11fb5 0x8400000001c7e23f

def z1182 : W := mkw 0xa5f758ed800ab009 0x9f4beeb1db001560 0x01fff07f000ee00a 0x1203ffe0fe001dc0

def z1183 : W := mkw 0x00088012617104a0 0x0000110024c2e209 0x00000000c0711c15 0x040000000180e238

def z1184 : W := mkw 0xedf710ed92000001 0xbbdbee21db240000 0xffff807fff800060 0x77ffff00ffff0000

def z1185 : W := mkw 0x041300a400000000 0x0808260148000000 0x8e3f807e00000000 0x711c7f00fc000000

def z1186 : W := mkw 0xfff77fec00000001 0xdbffeeffd8000000 0xffffffff3c000040 0x7ffffffffe780000

def z1187 : W := mkw 0x020105a400800900 0x0804020b48010012 0x00000ffe00011f85 0x8800001ffc00023f

def z1188 : W := mkw 0x92006f018480db00 0x032400de030901b6 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1189 : W := mkw 0xde537fed9680db05 0x7bbca6ffdb2d01b6 0xfe3fffffff81ffe7 0xfffc7fffffff03ff

def z1190 : W := mkw 0xe9ac8013fbfd0da2 0xa7d3590027f7fa1b 0x71c00001ffff1ffd 0x86e3800003fffe3f

def z1191 : W := mkw 0xfff77fed80080001 0xdfffeeffdb001000 0xffffffff000e0008 0x7bfffffffe001c00

def z1192 : W := mkw 0x061b85a661e00da0 0x080c370b4cc3c01b 0x8e3f8ffee3801fa1 0xf91c7f1ffdc7003f

def z1193 : W := mkw 0x061305a401800920 0x080c260b48030012 0x8e3f8ffe03800020 0x791c7f1ffc070000

def z1194 : W := mkw 0xfff77fec00022001 0xdbffeeffd8000440 0xffffffff000ee00a 0x7bfffffffe001dc0

def z1195 : W := mkw 0xefb74dac00000001 0xcbdf6e9b58000000 0xffff8ffe00000000 0x7bffff1ffc000000

def z1196 : W := mkw 0x7e9727a400000001 0xd8fd2e4f48000000 0x7e3f83fe00000000 0x30fc7f07fc000000

def z1197 : W := mkw 0xde537fec00000001 0x5bbca6ffd8000000 0xfe3ffffe00000000 0x7bfc7ffffc000000

def z1198 : W := mkw 0xb7f77fec00000000 0x1b6feeffd8000000 0xfffffffe00000000 0x7bfffffffc000000

def z1199 : W := mkw 0xfff77fed968afb0d 0xffffeeffdb2d15f6 0xffffffffff8fffef 0xffffffffffff1fff

def z1200 : W := mkw 0x061305a400000000 0x080c260b48000000 0x003f8ffe00000000 0x18007f1ffc000000

def z1201 : W := mkw 0x000880126c7f6698 0x0400110024d8fecd 0x000000013c7fe3de 0x840000000278ffc7

def z1202 : W := mkw 0x065315ec00000001 0x180ca62bd8000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

def z1203 : W := mkw 0x37f77fec0480db05 0xd86feeffd80901b6 0x01fffffe0001ff87 0x9803fffffc0003ff

def z1204 : W := mkw 0x25ff90fe697724b1 0x984bff21fcd2ee49 0x01ff807e007e0018 0x1003ff00fc00fc00

def z1205 : W := mkw 0xcf3a4d0fd3c89d2a 0xaf9e749a1fa7913a 0x8e380c0ec3801c21 0x011c70181d870038

def z1206 : W := mkw 0x5e1327a400000000 0x48bc264f48000000 0xfe3f8ffe00000000 0x79fc7f1ffc000000

def z1207 : W := mkw 0xfff77fec16804b05 0xfbffeeffd82d0096 0xfffffffeff811fe5 0xfffffffffdff023f

def z1208 : W := mkw 0x077315ec00000000 0x080ee62bd8000000 0x8fff8ffe00000000 0x791fff1ffc000000

def z1209 : W := mkw 0xda006f0004804b00 0x43b400de00090096 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1210 : W := mkw 0x00088012687f2498 0x0400110024d0fe49 0x00000000007e0018 0x000000000000fc00

def z1211 : W := mkw 0x000100a000000000 0x0000020140000000 0x000783f020010384 0xfc000f07e0400207

def z1212 : W := mkw 0x25f710ec00000001 0x984bee21d8000000 0x81ff8c7e00000000 0x5903ff18fc000000

def z1213 : W := mkw 0x16136fa400000000 0x482c26df48000000 0x8e3ffffe00000000 0x791c7ffffc000000

def z1214 : W := mkw 0xedb68001bb2c0002 0xa7db6d0003765800 0x7fc780013ffe0078 0x76ff8f00027ffc00

def z1215 : W := mkw 0xffb76fa59680db04 0xebff6edf4b2d01b6 0xffffffffff81ffe7 0xffffffffffff03ff

def z1216 : W := mkw 0x057310ec00000000 0x080ae621d8000000 0x01ff807e00000000 0x1003ff00fc000000

def z1217 : W := mkw 0x5a00270016804b04 0x60b4004e002d0096 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1218 : W := mkw 0x0008801261f10da0 0x0000110024c3e21b 0x0000000000711f95 0x800000000000e23f

def z1219 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xfffffffeff801fe1 0xfbfffffffdff003f

def z1220 : W := mkw 0x00088013fb7d04a2 0x2400110027f6fa09 0x00000001fffe0078 0x0400000003fffc00

def z1221 : W := mkw 0x00088013e1f99da8 0x0400110027c3f33b 0x00000000e3f11fb5 0x8400000001c7e23f

def z1222 : W := mkw 0xdb206f099680db04 0x63b640de132d01b6 0xfe387f8fff81ffe7 0xeffc70ff1fff03ff

def z1223 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x8ff87c7fe3fffc3f 0x7f1ff0f8ffc7fff8

def z1224 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x01f87c7f007ffc1f 0x1a03f0f8fe00fff8

def z1225 : W := mkw 0x000880126d7766b0 0x0000110024daeecd 0x000000013c7fe3de 0x840000000278ffc7

def z1226 : W := mkw 0x061b85b669f50da0 0x080c370b6cd3ea1b 0x8e3f8fffffff1ffd 0xfd1c7f1ffffffe3f

def z1227 : W := mkw 0x6dbe8001fb6c0002 0xa4db7d0003f6d800 0x7fff8001fffe0078 0x34ffff0003fffc00

def z1228 : W := mkw 0x8168585bc05bb408 0x0702d0b0b780b768 0x81f87c7fc07efc1b 0x1303f0f8ff80fdf8

def z1229 : W := mkw 0x25be8000696c0002 0x844b7d0000d2d800 0xffff8001fffe0078 0x77ffff0003fffc00

def z1230 : W := mkw 0x30c5b2e02c266290 0x10618b65c0584cc5 0x71c7f3813c7ee3da 0xf6e38fe70278fdc7

def z1231 : W := mkw 0x7ff737ec00000001 0xd8ffee6fd8000000 0xffff8ffe00000000 0x79ffff1ffc000000

def z1232 : W := mkw 0x6e9705a400000000 0x88dd2e0b48000000 0xfe3f8ffe00000000 0x79fc7f1ffc000000

def z1233 : W := mkw 0xfff77fed9680db05 0xfbffeeffdb2d01b6 0xffffffff1c01ffc7 0xfbfffffffe3803ff

def z1234 : W := mkw 0xd8006a019600d200 0x23b000d4032c01a4 0xfe007f81ff81ffe7 0xeffc00ff03ff03ff

def z1235 : W := mkw 0x00088013fff7ffb4 0x2000110027ffefff 0x00000001ffffffff 0x8400000003ffffff

def z1236 : W := mkw 0xcf735dec00000001 0xcb9ee6bbd8000000 0x8ffffffe00000000 0x7b1ffffffc000000

def z1237 : W := mkw 0xfff77fec00009001 0xdbffeeffd8000120 0xfffffffe0001fc07 0x7bfffffffc0003f8

def z1238 : W := mkw 0x00088013fb7d0402 0x2400110027f6fa08 0x00000001ffff1c7d 0x0400000003fffe38

def z1239 : W := mkw 0xc968585bd25bb408 0x2792d0b0b7a4b768 0x8ff87c7fc3fffc3f 0x5f1ff0f8ff87fff8

def z1240 : W := mkw 0xc968585bc05bb408 0x0792d0b0b780b768 0xfff87c7fc07ffc1f 0x7ffff0f8ff80fff8

def z1241 : W := mkw 0x86134da400000000 0x0b0c269b48000000 0x8e3ffffe00000000 0x7b1c7ffffc000000

def z1242 : W := mkw 0x000100a000000000 0x0000020140000000 0x803f8ffe00000000 0x79007f1ffc000000

def z1243 : W := mkw 0xf9e47a499e0ef20e 0xe7f3c8f4933c1de4 0x71c070011c0ee04a 0x02e380e002381dc0

def z1244 : W := mkw 0xfff67f4800000000 0xc3ffecfe90000000 0xfffffffe00000000 0x7bfffffffc000000

def z1245 : W := mkw 0x161327a400000001 0x582c264f48000000 0x8e3f8ffe00000000 0x791c7f1ffc000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z8,z2,z3,z4])],[(0,[z1,z2,z3,z9,z4,z10,z6]),(0,[z11,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z13,z1,z2,z3,z4]),(0,[z14,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z16])],[(0,[z17,z18,z0,z1,z2,z3,z4]),(0,[z0,z1,z19,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z20]),(0,[z17,z0,z1,z2,z3,z4,z16]),(0,[z21,z0,z1,z2,z3,z4,z22]),(0,[z23,z0,z1,z2,z3,z4,z6])],[(0,[z24,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z25,z3,z4,z6]),(0,[z26,z21,z0,z1,z2,z3,z4]),(0,[z0,z27,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z28,z6]),(0,[z0,z1,z2,z3,z4,z29,z6])],[(0,[z0,z1,z2,z3,z30,z4,z6]),(0,[z17,z0,z1,z2,z3,z31,z4]),(0,[z0,z1,z32,z2,z33,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z34])],[(0,[z0,z1,z35,z2,z3,z4,z6]),(0,[z0,z1,z2,z36,z3,z4,z6]),(0,[z0,z37,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z31,z6,z38])],[(0,[z0,z13,z1,z39,z2,z3,z4]),(0,[z40,z0,z41,z1,z2,z3,z6]),(0,[z0,z1,z42,z2,z3,z4,z6])],[(0,[z0,z1,z2,z43,z3,z4,z6]),(0,[z18,z0,z44,z1,z3,z4,z6]),(0,[z21,z17,z1,z2,z3,z4,z6])]],
   [[(0,[z45,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z1,z2,z3,z4,z47]),(0,[z0,z1,z48,z2,z3,z4,z6]),(0,[z0,z41,z1,z2,z49,z3,z6]),(0,[z0,z1,z2,z50,z3,z4,z6]),(0,[z51,z0,z1,z2,z3,z4,z6])],[(1,[z21,z17,z1,z2,z3,z4]),(0,[z0,z1,z52,z2,z3,z4,z6]),(0,[z0,z53,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z34]),(0,[z0,z1,z54,z2,z3,z4,z16]),(0,[z0,z55,z13,z1,z2,z3,z4])],[(1,[z56,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z57]),(0,[z21,z0,z1,z2,z3,z58,z4]),(0,[z0,z1,z2,z59,z3,z4,z6]),(0,[z0,z60,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z61,z3,z4,z6]),(1,[z0,z1,z2,z62,z3,z4])],[(0,[z0,z1,z63,z2,z3,z4,z6]),(0,[z0,z1,z2,z64,z3,z4,z16]),(0,[z0,z12,z2,z3,z4,z65,z6])],[(0,[z0,z1,z2,z3,z66,z4,z6]),(0,[z67,z0,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z64,z3,z4]),(0,[z0,z1,z68,z2,z3,z4,z6]),(0,[z0,z1,z8,z2,z3,z4,z34])],[(0,[z17,z0,z1,z2,z3,z4,z69]),(0,[z0,z70,z1,z2,z3,z4,z6]),(0,[z7,z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z71,z4,z6]),(0,[z72,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z73,z3,z4,z6])],[(0,[z0,z1,z2,z3,z74,z4,z6]),(0,[z0,z1,z2,z75,z3,z4,z6]),(0,[z76,z17,z0,z1,z2,z3,z4]),(0,[z0,z12,z1,z2,z3,z4,z6]),(0,[z0,z77,z1,z2,z3,z4,z6]),(0,[z78,z0,z1,z2,z3,z4,z6]),(0,[z0,z79,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z80]),(0,[z81,z0,z1,z2,z3,z4,z6]),(0,[z82,z0,z41,z1,z2,z3,z6]),(0,[z0,z1,z83,z84,z2,z3,z6]),(0,[z0,z85,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z31,z4,z38])]],
   [[(0,[z21,z82,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z86]),(0,[z0,z1,z2,z3,z4,z6,z87]),(0,[z0,z88,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z89,z3,z4,z6]),(0,[z0,z90,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z91,z6])],[(0,[z0,z1,z92,z2,z3,z4,z6]),(0,[z17,z0,z44,z1,z2,z3,z4]),(0,[z0,z84,z2,z64,z3,z4,z6]),(0,[z0,z1,z2,z93,z3,z4,z6]),(0,[z0,z41,z1,z2,z3,z65,z6]),(0,[z0,z1,z2,z3,z4,z6,z94])],[(1,[z95,z39,z2,z3,z4,z6]),(0,[z0,z1,z2,z96,z3,z4,z6]),(0,[z0,z1,z97,z2,z3,z4,z6])],[(0,[z0,z1,z2,z98,z3,z4,z6]),(0,[z0,z1,z32,z3,z33,z4,z6]),(0,[z0,z1,z2,z3,z4,z99,z16])],[(0,[z0,z1,z2,z100,z3,z4,z6]),(0,[z46,z0,z1,z2,z58,z4,z6]),(1,[z46,z17,z1,z2,z3,z4]),(0,[z0,z101,z1,z2,z102,z3,z4]),(0,[z0,z1,z2,z103,z3,z4,z6]),(0,[z0,z1,z2,z104,z3,z4,z6]),(0,[z0,z1,z2,z3,z105,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z38])],[(0,[z95,z17,z0,z1,z2,z3,z4]),(0,[z106,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z107,z58,z4]),(0,[z108,z17,z0,z1,z2,z3,z4]),(0,[z21,z0,z109,z1,z2,z3,z4]),(0,[z0,z53,z1,z2,z3,z4,z6]),(0,[z110,z0,z1,z111,z3,z4,z6]),(0,[z0,z1,z2,z112,z3,z4,z6]),(0,[z0,z113,z13,z1,z2,z3,z4]),(0,[z0,z55,z1,z2,z3,z4,z6])],[(0,[z114,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z115,z3,z4,z6]),(0,[z116,z0,z1,z2,z3,z4,z6]),(1,[z40,z1,z2,z3,z10,z6]),(0,[z0,z13,z1,z2,z3,z9,z4]),(1,[z0,z1,z117,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z118,z6])]],
   [[(0,[z18,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z119,z4,z6]),(0,[z0,z1,z120,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z10]),(0,[z0,z1,z2,z3,z121,z4,z6]),(0,[z0,z122,z13,z1,z2,z3,z4])],[(0,[z123,z0,z1,z2,z3,z4,z6]),(0,[z124,z1,z2,z100,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z38])],[(0,[z0,z2,z125,z126,z3,z4,z6]),(0,[z127,z0,z1,z2,z3,z4,z6]),(0,[z128,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z129]),(0,[z0,z1,z32,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z130,z6]),(0,[z131,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z10,z6]),(0,[z0,z132,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z133,z3,z4]),(0,[z0,z53,z1,z2,z4,z134,z6]),(0,[z0,z1,z135,z2,z3,z4,z6])],[(0,[z0,z136,z1,z2,z3,z4,z6]),(0,[z137,z0,z1,z2,z3,z4,z6]),(0,[z138,z17,z0,z1,z2,z3,z4]),(0,[z0,z139,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z140,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z142]),(0,[z143,z0,z1,z2,z3,z4,z16])],[(0,[z17,z0,z1,z144,z2,z3,z4]),(0,[z0,z41,z13,z1,z2,z3,z4]),(0,[z0,z145,z1,z2,z3,z4,z6])],[(0,[z0,z146,z1,z2,z3,z4,z147]),(0,[z148,z0,z1,z2,z3,z4,z6]),(0,[z149,z0,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z150,z2,z3,z4]),(0,[z151,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z0,z1,z2,z3,z4]),(0,[z152,z0,z1,z84,z3,z4,z6]),(0,[z152,z0,z13,z1,z2,z3,z4]),(0,[z0,z153,z1,z8,z2,z3,z4]),(0,[z154,z0,z1,z2,z3,z4,z16])]],
   [[(0,[z0,z1,z2,z3,z4,z155,z6]),(0,[z156,z0,z13,z1,z2,z4,z6]),(0,[z0,z157,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z158,z6]),(0,[z0,z159,z1,z2,z3,z4,z6])],[(0,[z0,z1,z160,z39,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z161]),(0,[z0,z1,z2,z162,z3,z4,z6]),(0,[z0,z1,z2,z163,z3,z4,z6]),(0,[z0,z1,z2,z164,z100,z3,z4]),(0,[z0,z1,z2,z102,z3,z4,z16]),(0,[z165,z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z65,z6]),(0,[z0,z2,z166,z3,z4,z6,z22]),(0,[z0,z1,z2,z167,z3,z4,z6]),(0,[z0,z1,z168,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z169,z6]),(0,[z7,z17,z0,z1,z2,z3,z4]),(0,[z0,z109,z1,z2,z3,z4,z6]),(0,[z0,z113,z1,z2,z3,z4,z6]),(0,[z170,z0,z1,z2,z3,z4,z6])],[(0,[z17,z0,z0,z1,z2,z3,z4]),(0,[z143,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z171,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(1,[z0,z101,z1,z2,z3,z4])],[(0,[z0,z172,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z173,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z174])],[(0,[z0,z1,z2,z3,z175,z4,z6]),(0,[z0,z1,z176,z2,z3,z4,z6]),(0,[z0,z177,z1,z2,z3,z4,z6]),(0,[z0,z178,z1,z2,z3,z9,z4]),(0,[z0,z141,z1,z2,z3,z179,z6]),(0,[z0,z180,z13,z1,z2,z3,z4])]],
   [[(0,[z181,z0,z1,z2,z3,z4,z6]),(0,[z182,z0,z1,z8,z2,z3,z4]),(0,[z0,z13,z1,z2,z3,z4,z16]),(0,[z0,z183,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z184,z6])],[(0,[z26,z0,z1,z2,z3,z4,z6]),(0,[z40,z0,z1,z2,z3,z9,z6]),(0,[z67,z21,z0,z1,z2,z3,z4]),(0,[z0,z185,z1,z2,z3,z4,z6]),(0,[z0,z186,z1,z2,z3,z4,z6]),(0,[z182,z0,z1,z2,z3,z4,z38])],[(0,[z0,z187,z1,z2,z3,z4,z6]),(0,[z82,z0,z13,z1,z2,z3,z4]),(0,[z0,z109,z1,z2,z3,z4,z188]),(0,[z0,z1,z189,z32,z2,z4,z6]),(0,[z0,z13,z1,z2,z3,z31,z4])],[(0,[z95,z1,z39,z2,z3,z4,z6]),(0,[z0,z1,z2,z190,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z191,z6]),(0,[z0,z41,z1,z2,z3,z4,z6]),(0,[z192,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z150,z2,z3,z4,z16]),(0,[z17,z1,z2,z102,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z10]),(0,[z0,z1,z2,z3,z4,z193,z6]),(0,[z0,z1,z2,z3,z4,z6,z194]),(0,[z195,z0,z1,z2,z3,z4,z6])],[(0,[z46,z196,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z197,z6]),(0,[z0,z1,z144,z3,z4,z99,z6]),(0,[z0,z1,z144,z2,z3,z4,z16])],[(0,[z0,z1,z198,z2,z3,z4,z6]),(0,[z0,z1,z199,z2,z3,z4,z6]),(0,[z0,z1,z111,z2,z3,z179,z6]),(0,[z0,z1,z2,z15,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z200]),(0,[z17,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z201,z3,z4]),(0,[z0,z1,z2,z3,z4,z179,z16])]],
   [[(0,[z0,z1,z2,z3,z4,z202,z6]),(0,[z0,z1,z2,z3,z4,z203,z6]),(0,[z204,z0,z1,z2,z3,z4,z6])],[(0,[z124,z21,z0,z1,z2,z3,z4]),(0,[z196,z0,z109,z1,z2,z4,z6]),(0,[z0,z1,z205,z2,z3,z4,z6])],[(0,[z206,z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z207,z6]),(0,[z0,z13,z1,z2,z64,z3,z4]),(0,[z0,z1,z2,z3,z4,z208,z6]),(0,[z108,z0,z1,z189,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z209,z6]),(0,[z0,z37,z1,z2,z3,z4,z6])],[(0,[z0,z210,z1,z2,z3,z4,z6]),(0,[z0,z211,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z69]),(0,[z21,z152,z0,z1,z2,z3,z4]),(0,[z110,z0,z1,z2,z3,z99,z6]),(0,[z0,z1,z2,z3,z212,z4,z6]),(0,[z156,z0,z1,z2,z3,z4,z16])],[(0,[z0,z13,z1,z2,z100,z3,z4]),(0,[z196,z0,z13,z1,z2,z3,z4]),(0,[z0,z213,z1,z2,z3,z4,z6]),(0,[z0,z214,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z201,z3,z4]),(0,[z215,z0,z1,z2,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6]),(0,[z217,z0,z1,z2,z3,z4,z6])],[(0,[z0,z218,z1,z39,z2,z4,z6]),(0,[z0,z1,z2,z219,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z220,z6]),(0,[z0,z221,z1,z2,z3,z4,z6]),(0,[z152,z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z222,z6]),(0,[z223,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z224,z3,z4,z6]),(0,[z0,z1,z225,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z226,z4,z6]),(0,[z0,z1,z2,z3,z4,z227,z99]),(0,[z182,z0,z13,z1,z2,z3,z4]),(0,[z0,z228,z1,z2,z3,z4,z6])],[(0,[z123,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z229,z3,z4,z6]),(0,[z0,z1,z230,z2,z3,z4,z6]),(0,[z0,z1,z111,z144,z2,z3,z6]),(0,[z0,z1,z54,z2,z3,z4,z6])],[(0,[z21,z0,z1,z150,z2,z3,z4]),(0,[z137,z0,z1,z2,z3,z4,z10]),(0,[z21,z0,z1,z32,z2,z3,z4]),(0,[z0,z13,z44,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z231,z6]),(0,[z0,z1,z2,z49,z3,z179,z6]),(0,[z0,z1,z2,z3,z232,z4,z6]),(2,[z233,z1,z2,z3,z4])]],
   [[(0,[z46,z17,z1,z2,z3,z4,z6]),(0,[z110,z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z64,z3,z4,z6]),(0,[z0,z1,z2,z234,z3,z4,z6]),(0,[z0,z235,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z33,z4,z16]),(0,[z0,z1,z189,z2,z3,z4,z236]),(0,[z110,z0,z1,z111,z2,z3,z6])],[(0,[z21,z0,z1,z2,z3,z4,z65]),(0,[z0,z1,z2,z237,z3,z4,z6]),(0,[z0,z1,z238,z2,z3,z4,z16]),(1,[z0,z1,z2,z3,z4,z16])],[(0,[z0,z1,z2,z239,z3,z4,z6]),(0,[z156,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z240,z4,z6])],[(0,[z241,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z133,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z242]),(0,[z0,z1,z243,z2,z3,z4,z6]),(0,[z0,z1,z2,z244,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z245,z6]),(0,[z17,z0,z1,z32,z2,z3,z4]),(0,[z0,z246,z1,z2,z3,z4,z6])],[(0,[z0,z218,z1,z2,z3,z4,z6]),(0,[z247,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z248,z6]),(0,[z0,z1,z2,z3,z4,z16,z249])],[(1,[z0,z1,z63,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z4,z65]),(0,[z21,z1,z2,z3,z4,z169,z6]),(0,[z0,z1,z2,z250,z3,z4,z6]),(0,[z0,z251,z1,z2,z49,z3,z6]),(1,[z0,z1,z2,z3,z4,z91])],[(0,[z252,z0,z1,z2,z3,z4,z6]),(0,[z152,z0,z2,z64,z3,z4,z6]),(0,[z0,z1,z2,z166,z3,z4,z16]),(0,[z0,z253,z1,z2,z3,z4,z6])]],
   [[(1,[z0,z1,z2,z254,z3,z4]),(0,[z21,z18,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z255,z6]),(0,[z82,z17,z0,z1,z2,z3,z4]),(1,[z21,z0,z1,z2,z3,z4]),(1,[z0,z1,z256,z2,z3,z4])],[(0,[z0,z1,z257,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z6]),(0,[z21,z0,z12,z1,z2,z3,z4]),(0,[z258,z0,z1,z2,z3,z4,z6]),(0,[z259,z0,z1,z2,z3,z4,z6]),(0,[z0,z251,z1,z2,z4,z179,z6]),(0,[z0,z1,z2,z260,z3,z4,z6])],[(0,[z261,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z249]),(0,[z0,z262,z1,z2,z3,z4,z6]),(0,[z0,z263,z1,z2,z3,z4,z6]),(0,[z0,z1,z264,z2,z3,z4,z6]),(0,[z0,z1,z265,z2,z3,z4,z6]),(0,[z266,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z267,z6])],[(0,[z0,z1,z2,z164,z3,z4,z6]),(0,[z0,z1,z268,z2,z3,z4,z6]),(0,[z0,z269,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z270]),(0,[z0,z1,z2,z3,z4,z271,z6]),(1,[z272,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z147]),(0,[z0,z273,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z4,z10]),(0,[z0,z13,z1,z144,z2,z3,z4]),(0,[z0,z274,z1,z2,z3,z4,z6])],[(0,[z18,z0,z1,z2,z3,z4,z6]),(0,[z275,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z276,z4,z6]),(0,[z7,z0,z1,z2,z166,z3,z4])],[(0,[z277,z0,z1,z2,z3,z4,z6]),(0,[z278,z17,z0,z1,z2,z3,z4]),(0,[z17,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z279,z4,z6]),(0,[z0,z1,z2,z280,z3,z4,z6]),(0,[z0,z281,z1,z2,z3,z4,z6]),(0,[z233,z0,z1,z2,z3,z4,z16])],[(1,[z0,z282,z1,z2,z4,z6]),(0,[z21,z21,z0,z1,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z283,z4]),(0,[z0,z1,z2,z284,z3,z4,z6]),(1,[z0,z1,z2,z3,z285,z6]),(0,[z286,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z287,z0,z1,z2,z3,z4,z6]),(0,[z0,z288,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z289,z3,z4,z6]),(0,[z0,z290,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z142]),(0,[z0,z1,z291,z2,z3,z4,z6])],[(0,[z292,z0,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z3,z4,z10]),(1,[z0,z1,z2,z3,z293,z4]),(0,[z21,z108,z0,z1,z2,z3,z4])],[(0,[z143,z0,z1,z2,z3,z4,z6]),(0,[z124,z0,z13,z1,z2,z3,z4]),(0,[z196,z17,z0,z1,z2,z3,z4]),(0,[z21,z0,z1,z2,z64,z3,z4])],[(0,[z294,z146,z1,z2,z3,z4,z6]),(0,[z182,z17,z0,z1,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z4,z69]),(0,[z21,z0,z1,z189,z2,z3,z4]),(0,[z0,z1,z8,z3,z4,z6,z34])],[(0,[z21,z0,z1,z2,z100,z3,z4]),(0,[z18,z1,z150,z2,z3,z4,z6]),(0,[z0,z1,z2,z295,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z296,z6]),(0,[z0,z1,z297,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z298,z6]),(0,[z0,z1,z32,z2,z3,z299,z6]),(0,[z154,z0,z1,z2,z3,z4,z6])],[(1,[z151,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z300,z3,z4,z6]),(0,[z17,z0,z1,z2,z49,z3,z4]),(1,[z0,z53,z2,z125,z4,z6]),(0,[z7,z301,z0,z1,z2,z3,z4]),(0,[z0,z302,z2,z3,z4,z179,z6]),(0,[z0,z1,z303,z2,z3,z4,z6])],[(0,[z0,z1,z2,z49,z3,z4,z304]),(0,[z0,z1,z256,z2,z3,z4,z6])],[(0,[z0,z1,z2,z102,z3,z4,z6]),(0,[z21,z0,z44,z1,z2,z3,z4]),(0,[z0,z109,z1,z2,z3,z4,z129]),(0,[z0,z1,z2,z3,z4,z305,z6]),(0,[z0,z1,z306,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z3,z4,z16])]],
   [[(0,[z0,z1,z2,z3,z4,z307,z6]),(0,[z17,z0,z1,z189,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z293,z4]),(0,[z21,z0,z1,z2,z308,z3,z4]),(0,[z309,z0,z1,z2,z3,z4,z6]),(0,[z51,z0,z1,z2,z3,z4,z99]),(0,[z0,z310,z1,z2,z3,z4,z6])],[(0,[z17,z0,z1,z2,z100,z3,z4]),(0,[z0,z1,z84,z2,z3,z298,z6]),(0,[z0,z1,z2,z3,z4,z6,z236]),(0,[z0,z1,z311,z2,z3,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z21,z46,z0,z1,z2,z3,z4]),(0,[z1,z2,z102,z3,z58,z4,z6]),(0,[z196,z0,z53,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z312,z6])],[(0,[z0,z1,z150,z2,z3,z4,z313]),(0,[z0,z1,z2,z3,z4,z6,z314]),(0,[z315,z0,z1,z2,z3,z4,z6]),(0,[z316,z0,z1,z2,z3,z4,z6])],[(0,[z17,z0,z1,z2,z239,z3,z4]),(0,[z21,z0,z1,z2,z3,z4,z38]),(0,[z0,z1,z2,z3,z317,z4,z6]),(0,[z0,z1,z2,z3,z318,z4,z6]),(1,[z0,z1,z2,z3,z299,z6]),(0,[z319,z0,z1,z2,z3,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z16]),(0,[z0,z251,z13,z1,z2,z3,z4])],[(0,[z56,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z99,z6]),(0,[z0,z153,z2,z3,z4,z6,z22]),(0,[z0,z1,z2,z3,z4,z320,z6]),(0,[z0,z13,z1,z2,z3,z4,z6]),(0,[z151,z0,z13,z1,z2,z3,z4])],[(0,[z17,z0,z1,z2,z125,z3,z4]),(0,[z0,z12,z1,z2,z126,z3,z6]),(0,[z321,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z322,z3,z4,z6])],[(0,[z124,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z9,z4,z323]),(0,[z0,z1,z324,z2,z3,z4,z6]),(0,[z0,z141,z12,z1,z2,z3,z6]),(0,[z0,z1,z325,z2,z3,z4,z6]),(0,[z0,z1,z2,z326,z3,z4,z6]),(0,[z327,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z328,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z329])]],
   [[(0,[z95,z0,z39,z2,z3,z4,z6]),(1,[z0,z218,z1,z2,z4,z6]),(1,[z0,z1,z2,z3,z107,z4]),(0,[z17,z0,z1,z2,z3,z121,z4]),(0,[z17,z0,z1,z8,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z330]),(0,[z0,z331,z1,z2,z3,z4,z6]),(0,[z332,z0,z1,z2,z3,z4,z6])],[(0,[z0,z333,z1,z39,z2,z3,z6]),(0,[z0,z334,z1,z2,z3,z4,z6]),(0,[z0,z1,z150,z2,z3,z4,z6]),(0,[z82,z1,z2,z3,z9,z4,z6]),(0,[z17,z0,z1,z2,z3,z4,z38]),(0,[z0,z1,z2,z3,z335,z4,z6]),(0,[z0,z109,z53,z2,z3,z4,z6]),(0,[z0,z109,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z336,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z337,z6]),(0,[z0,z338,z1,z2,z3,z4,z6]),(1,[z0,z13,z1,z2,z3,z4]),(0,[z182,z0,z339,z1,z2,z3,z6])],[(0,[z340,z0,z1,z2,z3,z4,z6]),(1,[z17,z1,z2,z102,z3,z4]),(0,[z0,z1,z2,z341,z3,z4,z6]),(0,[z0,z12,z1,z111,z2,z3,z6]),(0,[z342,z0,z1,z2,z3,z4,z6]),(0,[z108,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z144,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z201,z3,z4])],[(0,[z343,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z344,z2,z3,z4,z6]),(0,[z0,z1,z2,z125,z3,z4,z314]),(0,[z0,z345,z1,z2,z3,z4,z6]),(0,[z0,z1,z111,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z346,z4,z6])],[(0,[z21,z0,z1,z144,z2,z3,z4]),(0,[z0,z1,z2,z347,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z179,z6])],[(0,[z0,z41,z141,z1,z2,z3,z6]),(0,[z0,z1,z348,z2,z3,z4,z6]),(0,[z0,z349,z1,z2,z3,z4,z6])],[(0,[z21,z110,z0,z1,z2,z3,z4]),(0,[z0,z1,z350,z2,z3,z4,z6])],[(0,[z17,z0,z1,z2,z3,z351,z4])]],
   [[(1,[z0,z210,z1,z2,z3,z6]),(0,[z0,z210,z1,z39,z2,z3,z6]),(1,[z0,z1,z2,z3,z4,z313]),(0,[z21,z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z352,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z353,z6]),(0,[z0,z1,z2,z3,z4,z6,z354]),(0,[z0,z355,z1,z2,z3,z4,z6]),(0,[z156,z0,z1,z2,z3,z4,z6]),(0,[z0,z356,z1,z2,z3,z4,z6])],[(0,[z0,z1,z357,z2,z3,z4,z6]),(0,[z7,z0,z2,z166,z3,z4,z6]),(0,[z0,z251,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z358,z3,z4,z6]),(0,[z359,z0,z1,z2,z3,z4,z6])],[(0,[z294,z0,z39,z2,z3,z4,z6]),(0,[z0,z13,z1,z32,z2,z3,z4]),(0,[z360,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z227])],[(0,[z0,z1,z2,z3,z4,z361,z6]),(0,[z0,z1,z2,z3,z4,z6,z362]),(1,[z152,z0,z64,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z363]),(1,[z0,z1,z364,z3,z4,z6]),(0,[z0,z13,z1,z365,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z366]),(0,[z0,z13,z1,z2,z3,z4,z65]),(0,[z0,z153,z1,z2,z166,z3,z4]),(0,[z0,z1,z367,z2,z3,z4,z6]),(0,[z0,z1,z2,z49,z3,z4,z16]),(0,[z0,z1,z2,z368,z3,z4,z6])],[(0,[z17,z0,z1,z54,z2,z3,z4]),(0,[z17,z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z33,z4,z6]),(0,[z110,z108,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z369,z6]),(0,[z0,z1,z370,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z371,z3,z4,z6])],[(0,[z372,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z373,z6])]],
   [[(0,[z374,z0,z1,z2,z3,z4,z6]),(0,[z375,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z376,z6]),(0,[z0,z1,z2,z3,z99,z179,z6])],[(0,[z0,z1,z2,z3,z4,z6,z304])],[(0,[z26,z196,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z377,z6]),(0,[z0,z1,z2,z364,z3,z4,z6])],[(0,[z0,z1,z2,z378,z3,z4,z6]),(0,[z151,z17,z0,z1,z2,z3,z4]),(0,[z0,z379,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z380])],[(0,[z0,z381,z1,z2,z3,z4,z6]),(0,[z0,z109,z1,z2,z4,z134,z6]),(0,[z7,z0,z1,z2,z3,z4,z22]),(0,[z0,z141,z1,z2,z49,z4,z6]),(0,[z0,z1,z256,z2,z49,z3,z4]),(0,[z0,z1,z2,z3,z4,z382,z6]),(0,[z0,z1,z2,z383,z3,z4,z6])],[(0,[z0,z1,z384,z2,z3,z4,z6]),(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z385]),(0,[z21,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z386]),(1,[z0,z1,z2,z3,z4,z188]),(0,[z0,z1,z387,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z388])],[(0,[z95,z294,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z389,z6]),(0,[z301,z0,z1,z54,z3,z4,z6]),(0,[z301,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z390,z6]),(0,[z0,z1,z391,z2,z3,z4,z6])],[(1,[z0,z1,z384,z2,z3,z4]),(0,[z46,z1,z2,z3,z4,z169,z6]),(0,[z0,z1,z2,z3,z4,z6,z392]),(0,[z0,z13,z1,z2,z3,z4,z34]),(0,[z0,z141,z251,z1,z2,z4,z6])]],
   [[(0,[z393,z0,z1,z2,z3,z4,z6]),(0,[z394,z0,z1,z2,z3,z4,z6]),(0,[z0,z395,z1,z2,z3,z4,z6]),(0,[z0,z1,z396,z2,z3,z4,z6]),(0,[z108,z0,z1,z2,z33,z4,z6]),(0,[z301,z0,z1,z2,z3,z31,z4]),(0,[z397,z0,z13,z1,z2,z3,z4])],[(0,[z46,z0,z1,z2,z3,z4,z16]),(1,[z0,z1,z2,z49,z179,z6])],[(0,[z40,z1,z2,z3,z4,z10,z6]),(0,[z21,z0,z1,z2,z3,z4,z99]),(0,[z0,z41,z1,z2,z3,z99,z6]),(0,[z0,z1,z2,z3,z4,z6,z388]),(0,[z0,z398,z1,z2,z3,z4,z6]),(0,[z0,z1,z399,z2,z3,z4,z16]),(0,[z0,z1,z400,z2,z3,z4,z6])],[(0,[z0,z41,z1,z2,z126,z3,z6]),(0,[z0,z13,z1,z2,z49,z3,z4]),(0,[z233,z0,z1,z2,z3,z4,z6])],[(0,[z196,z0,z1,z2,z58,z4,z6]),(0,[z0,z1,z2,z401,z3,z4,z6]),(0,[z402,z0,z1,z2,z3,z4,z6]),(0,[z108,z0,z1,z32,z3,z4,z6]),(1,[z51,z0,z1,z2,z3,z4])],[(0,[z82,z0,z1,z2,z3,z9,z6]),(0,[z301,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z62,z3,z4,z6]),(0,[z0,z403,z1,z2,z3,z4,z6]),(0,[z0,z404,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z298,z6]),(0,[z405,z0,z1,z2,z3,z4,z6]),(0,[z0,z406,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z189,z2,z3,z4]),(0,[z0,z407,z1,z2,z3,z4,z6])],[(1,[z26,z0,z1,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z4,z99]),(0,[z0,z41,z1,z111,z2,z3,z6]),(0,[z0,z1,z408,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z409,z4,z16])]],
   [[(0,[z124,z18,z1,z2,z3,z4,z6]),(0,[z343,z21,z0,z1,z2,z3,z4]),(0,[z0,z410,z1,z2,z3,z4,z6]),(0,[z0,z1,z411,z2,z3,z4,z6]),(0,[z110,z0,z1,z144,z3,z4,z6])],[(0,[z0,z1,z2,z3,z107,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z412])],[(0,[z21,z0,z146,z1,z2,z3,z4]),(0,[z152,z0,z44,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z413,z6]),(0,[z0,z1,z189,z2,z62,z3,z4]),(0,[z0,z414,z1,z2,z3,z4,z6]),(0,[z0,z1,z415,z2,z3,z4,z6]),(0,[z0,z1,z2,z416,z3,z4,z6])],[(0,[z18,z0,z13,z1,z2,z3,z4]),(0,[z40,z0,z1,z2,z3,z4,z16]),(0,[z17,z17,z0,z1,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z4,z169]),(0,[z417,z0,z1,z2,z3,z4,z6]),(1,[z233,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z418,z6]),(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z0,z419,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z125,z3,z4]),(1,[z0,z1,z144,z3,z99,z6]),(0,[z110,z0,z1,z2,z3,z4,z16]),(0,[z0,z13,z1,z168,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z329,z6])],[(0,[z0,z13,z1,z2,z3,z33,z4]),(0,[z420,z0,z1,z2,z3,z4,z6]),(0,[z421,z0,z1,z2,z3,z4,z6]),(0,[z397,z0,z1,z2,z3,z4,z6])],[(0,[z422,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z423,z3,z4,z6]),(0,[z40,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z424,z6]),(0,[z0,z1,z2,z3,z425,z4,z6]),(0,[z0,z1,z2,z426,z3,z4,z6]),(0,[z0,z13,z1,z8,z2,z3,z4]),(0,[z427,z0,z1,z2,z3,z4,z16])],[(0,[z17,z0,z146,z1,z2,z3,z4]),(0,[z428,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z429,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z22]),(0,[z0,z1,z2,z430,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z38])]],
   [[(0,[z21,z0,z1,z84,z2,z3,z4]),(0,[z0,z431,z1,z2,z3,z4,z6]),(0,[z143,z0,z13,z1,z2,z3,z4]),(0,[z0,z432,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z433,z6]),(1,[z0,z1,z2,z3,z4,z57]),(0,[z46,z1,z2,z3,z58,z4,z6]),(0,[z0,z1,z2,z3,z4,z434,z6]),(0,[z0,z435,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z436,z6,z16])],[(0,[z437,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z1,z2,z102,z4,z6]),(0,[z82,z40,z1,z2,z3,z4,z6]),(0,[z0,z1,z8,z2,z3,z4,z16]),(0,[z0,z1,z2,z438,z3,z4,z6])],[(0,[z1,z2,z102,z3,z4,z169,z6]),(0,[z439,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z99,z6]),(0,[z0,z1,z2,z3,z440,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z22]),(0,[z0,z1,z8,z2,z3,z31,z4]),(0,[z0,z1,z441,z2,z3,z4,z6]),(0,[z0,z339,z1,z2,z3,z31,z4])],[(0,[z0,z1,z2,z442,z3,z4,z6]),(0,[z17,z0,z1,z84,z2,z3,z4]),(0,[z374,z21,z0,z1,z2,z3,z4]),(0,[z443,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z444,z3,z4,z6]),(1,[z0,z1,z2,z201,z4,z16])],[(0,[z0,z13,z153,z1,z2,z3,z4]),(0,[z0,z445,z1,z2,z3,z4,z6])],[(0,[z0,z1,z39,z2,z3,z4,z16]),(0,[z21,z0,z1,z2,z3,z4,z34]),(0,[z446,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z125,z3,z4,z16])]],
   [[(0,[z0,z1,z2,z447,z3,z4,z6]),(0,[z0,z1,z2,z448,z3,z4,z6]),(0,[z108,z0,z1,z189,z3,z4,z6]),(0,[z0,z1,z111,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z436,z16])],[(0,[z0,z1,z2,z3,z449,z4,z6]),(0,[z17,z0,z1,z2,z102,z3,z4]),(0,[z0,z1,z450,z2,z3,z4,z6]),(1,[z0,z1,z8,z3,z4,z34])],[(0,[z0,z1,z451,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z9,z4,z16]),(0,[z21,z0,z1,z2,z284,z3,z4])],[(0,[z21,z0,z1,z2,z49,z3,z4]),(0,[z0,z153,z1,z2,z3,z4,z22]),(0,[z0,z1,z189,z3,z33,z4,z6]),(0,[z301,z182,z0,z1,z2,z3,z4]),(0,[z0,z13,z1,z54,z2,z3,z4]),(0,[z0,z13,z13,z1,z2,z3,z4])],[(0,[z17,z0,z1,z2,z3,z4,z34]),(0,[z452,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z453,z4,z6]),(0,[z0,z1,z454,z2,z3,z4,z6]),(0,[z0,z1,z32,z2,z3,z4,z354])],[(0,[z0,z1,z455,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z456]),(0,[z0,z1,z457,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z458]),(0,[z0,z1,z459,z2,z3,z4,z6]),(0,[z0,z460,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z461,z4,z6]),(0,[z375,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z251,z1,z2,z3,z4]),(0,[z462,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z463,z3,z4,z6]),(0,[z0,z1,z464,z32,z2,z3,z4]),(0,[z301,z0,z13,z1,z2,z3,z4]),(0,[z0,z13,z157,z1,z2,z3,z4]),(0,[z0,z465,z1,z2,z3,z4,z6])],[(0,[z294,z0,z146,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z323]),(0,[z17,z0,z214,z1,z2,z3,z4]),(0,[z466,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z467,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z468,z6]),(0,[z0,z1,z2,z469,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z308,z3,z4,z6]),(0,[z0,z1,z470,z2,z3,z4,z6]),(0,[z471,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z160,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z129]),(0,[z472,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z473,z3,z4,z6]),(0,[z17,z0,z251,z1,z2,z3,z4]),(0,[z0,z1,z474,z2,z3,z4,z6]),(0,[z182,z0,z1,z2,z3,z31,z6])],[(0,[z0,z1,z2,z3,z4,z475,z6]),(0,[z0,z1,z2,z3,z476,z4,z6]),(0,[z0,z1,z2,z3,z4,z477,z6]),(0,[z21,z0,z1,z2,z125,z3,z4]),(0,[z0,z1,z478,z2,z3,z4,z6]),(0,[z0,z479,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z354]),(0,[z0,z2,z358,z3,z4,z179,z6])],[(0,[z21,z0,z1,z2,z3,z33,z4]),(0,[z480,z0,z1,z2,z3,z4,z6]),(0,[z481,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z464,z2,z3,z4]),(0,[z482,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z483,z2,z3,z4,z6]),(0,[z143,z17,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z351,z4]),(0,[z21,z0,z1,z199,z2,z3,z4]),(0,[z21,z0,z1,z8,z2,z3,z4]),(0,[z156,z0,z13,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z484])]],
   [[(0,[z0,z1,z485,z2,z3,z4,z6]),(0,[z486,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z283,z4,z6]),(0,[z21,z0,z1,z2,z166,z3,z4]),(0,[z0,z1,z2,z487,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z134,z16]),(0,[z0,z183,z1,z2,z3,z4,z6])],[(0,[z488,z0,z1,z39,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z489,z6]),(0,[z17,z0,z1,z2,z3,z4,z134]),(0,[z0,z1,z2,z3,z4,z490,z6]),(0,[z491,z0,z1,z2,z3,z4,z6]),(0,[z492,z0,z1,z2,z3,z4,z6])],[(0,[z17,z0,z1,z2,z3,z33,z4]),(0,[z0,z1,z493,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z494,z6]),(0,[z182,z0,z339,z1,z2,z3,z4])],[(0,[z495,z0,z1,z2,z3,z4,z6]),(0,[z496,z0,z1,z2,z3,z4,z6]),(0,[z301,z0,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z4,z6,z16])],[(0,[z95,z0,z1,z2,z3,z4,z16]),(0,[z152,z18,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z497,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z91]),(1,[z233,z1,z2,z3,z4,z16]),(1,[z1,z2,z3,z4,z436,z16])],[(0,[z0,z146,z1,z2,z3,z4,z16]),(0,[z17,z0,z1,z2,z166,z3,z4]),(0,[z21,z0,z141,z1,z2,z3,z4]),(0,[z0,z12,z2,z125,z3,z4,z6]),(0,[z498,z0,z1,z2,z3,z4,z6]),(0,[z108,z0,z1,z3,z4,z99,z6]),(0,[z0,z13,z1,z2,z3,z4,z99])],[(0,[z46,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z153,z1,z2,z3,z4]),(0,[z0,z44,z1,z64,z3,z4,z6]),(0,[z0,z1,z2,z499,z3,z4,z6]),(0,[z0,z1,z111,z3,z4,z99,z6])],[(0,[z0,z1,z2,z3,z4,z500,z6]),(0,[z0,z501,z1,z2,z3,z134,z6]),(0,[z0,z1,z2,z502,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z503]),(0,[z0,z1,z399,z2,z3,z4,z6])]],
   [[(0,[z504,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z505,z3,z4,z6]),(1,[z506,z0,z1,z3,z4,z6])],[(0,[z0,z1,z507,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z169]),(0,[z110,z0,z1,z3,z33,z4,z6]),(0,[z0,z1,z144,z2,z3,z99,z6])],[(0,[z508,z0,z1,z2,z3,z4,z6]),(0,[z17,z0,z141,z1,z2,z3,z4]),(0,[z509,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z54,z8,z2,z3,z4]),(1,[z0,z2,z358,z3,z4,z6])],[(0,[z95,z21,z0,z1,z2,z3,z4]),(0,[z56,z0,z1,z39,z3,z4,z6]),(0,[z0,z1,z2,z510,z3,z4,z6]),(0,[z0,z1,z2,z3,z511,z4,z6]),(0,[z124,z17,z0,z1,z2,z3,z4]),(0,[z151,z196,z0,z1,z2,z3,z4]),(0,[z17,z0,z153,z1,z2,z3,z4]),(0,[z0,z512,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z54,z2,z3,z4]),(0,[z513,z0,z1,z2,z3,z4,z6]),(0,[z506,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z514]),(0,[z0,z146,z1,z2,z254,z3,z4]),(0,[z0,z1,z515,z2,z3,z4,z6]),(0,[z301,z0,z1,z8,z3,z4,z6]),(0,[z0,z141,z251,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z409,z4,z6])],[(0,[z0,z13,z146,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z516,z4,z6]),(0,[z0,z517,z1,z2,z3,z4,z6]),(0,[z518,z0,z1,z2,z3,z4,z6]),(0,[z0,z53,z2,z125,z3,z4,z6]),(0,[z0,z1,z2,z3,z519,z4,z6]),(0,[z0,z1,z520,z2,z3,z4,z6]),(1,[z397,z0,z1,z2,z3,z4]),(0,[z0,z521,z1,z2,z3,z4,z6])],[(0,[z294,z0,z1,z2,z3,z4,z16]),(0,[z0,z522,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z523,z6]),(1,[z137,z0,z1,z2,z3,z4]),(0,[z0,z44,z1,z2,z3,z4,z16]),(0,[z0,z109,z12,z2,z3,z4,z6]),(0,[z0,z53,z1,z2,z3,z4,z16]),(0,[z524,z0,z1,z2,z3,z4,z6])],[]],
   [[(0,[z525,z0,z1,z2,z3,z4,z6]),(0,[z40,z0,z1,z2,z3,z4,z6]),(0,[z0,z178,z1,z2,z3,z4,z6]),(0,[z526,z0,z1,z2,z3,z4,z6]),(0,[z0,z251,z1,z2,z3,z99,z6])],[(1,[z0,z1,z2,z93,z3,z4]),(0,[z0,z1,z2,z3,z527,z4,z6]),(0,[z0,z1,z189,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z16,z380]),(0,[z0,z1,z238,z2,z3,z4,z6])],[(0,[z17,z1,z2,z3,z4,z6,z69]),(0,[z7,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z3,z33,z4,z99,z6])],[(0,[z0,z528,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z84,z2,z3,z4]),(0,[z427,z0,z1,z2,z3,z4,z6]),(0,[z0,z529,z1,z2,z3,z4,z6]),(0,[z0,z1,z530,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z10,z16]),(0,[z156,z17,z0,z1,z2,z3,z4]),(0,[z0,z44,z84,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z531,z4,z6]),(1,[z301,z0,z1,z54,z3,z4])],[(0,[z532,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z533]),(0,[z534,z0,z1,z2,z3,z4,z6]),(0,[z21,z40,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z535,z6]),(0,[z0,z251,z1,z111,z2,z3,z6])],[(1,[z124,z1,z100,z3,z4,z6]),(0,[z21,z196,z0,z1,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z4,z179]),(0,[z1,z2,z3,z4,z169,z6,z69]),(0,[z21,z0,z410,z1,z2,z3,z4]),(0,[z0,z41,z12,z2,z3,z4,z6])],[(0,[z0,z13,z1,z2,z102,z3,z4]),(0,[z0,z1,z2,z166,z3,z4,z6]),(0,[z0,z1,z8,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z536,z3,z4,z6]),(0,[z0,z1,z537,z2,z3,z4,z6]),(0,[z0,z1,z538,z2,z3,z4,z6])],[(0,[z7,z21,z0,z1,z2,z3,z4]),(0,[z539,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z540,z2,z3,z4,z6]),(0,[z0,z1,z541,z2,z3,z4,z6]),(1,[z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z65,z16])],[(0,[z542,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z126,z3,z4]),(0,[z0,z1,z117,z32,z2,z3,z6])],[(0,[z0,z1,z39,z2,z3,z4,z6]),(0,[z0,z1,z2,z543,z3,z4,z6]),(0,[z0,z544,z1,z2,z3,z4,z6]),(0,[z545,z0,z1,z2,z3,z4,z6]),(0,[z152,z0,z1,z64,z3,z4,z6]),(0,[z0,z1,z2,z125,z3,z4,z6]),(0,[z0,z1,z2,z546,z3,z4,z6]),(0,[z0,z1,z2,z49,z4,z179,z6]),(0,[z0,z547,z1,z2,z3,z4,z6]),(0,[z0,z1,z365,z2,z3,z4,z6])],[(0,[z0,z1,z548,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z285,z134,z6]),(0,[z301,z0,z1,z2,z3,z4,z34]),(0,[z0,z1,z2,z3,z4,z436,z6])],[(0,[z549,z0,z1,z2,z3,z4,z6]),(1,[z0,z13,z1,z2,z4,z16]),(0,[z0,z1,z550,z2,z3,z4,z6]),(0,[z551,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z9,z4,z6]),(0,[z7,z0,z153,z2,z3,z4,z6]),(0,[z552,z0,z1,z2,z3,z4,z6]),(0,[z0,z141,z13,z1,z2,z3,z4]),(0,[z0,z435,z13,z1,z2,z3,z4])]],
   [[(0,[z17,z0,z1,z2,z126,z3,z4]),(0,[z0,z1,z2,z3,z553,z4,z6]),(0,[z0,z1,z2,z3,z31,z4,z16])],[(0,[z46,z0,z1,z2,z3,z4,z57]),(1,[z252,z0,z1,z2,z3,z4]),(0,[z21,z17,z0,z1,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z4,z169]),(0,[z0,z1,z2,z554,z3,z4,z6]),(0,[z0,z1,z555,z2,z3,z4,z6])],[(0,[z124,z152,z0,z1,z3,z4,z6]),(0,[z0,z101,z1,z2,z3,z4,z6]),(0,[z272,z0,z1,z2,z64,z3,z4]),(0,[z0,z1,z2,z556,z3,z4,z6])],[(0,[z557,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z147]),(0,[z0,z1,z558,z2,z3,z4,z6]),(0,[z0,z559,z1,z2,z3,z4,z6]),(0,[z0,z1,z478,z2,z125,z3,z4]),(0,[z0,z41,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z126,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z560,z6]),(0,[z561,z0,z13,z1,z2,z3,z4])],[(0,[z17,z0,z1,z111,z2,z3,z4]),(0,[z152,z0,z1,z2,z3,z4,z16])],[(0,[z0,z1,z2,z562,z3,z4,z6]),(0,[z0,z1,z2,z563,z3,z4,z6]),(0,[z108,z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z564,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z16])],[(0,[z124,z0,z1,z150,z3,z4,z6]),(0,[z486,z0,z1,z2,z3,z4,z6]),(0,[z0,z565,z1,z2,z3,z4,z6]),(0,[z0,z566,z1,z2,z3,z4,z6])],[(0,[z21,z0,z1,z2,z3,z4,z376]),(0,[z0,z13,z1,z2,z3,z4,z134]),(1,[z0,z1,z2,z3,z4,z142])]],
   [[(0,[z0,z1,z2,z567,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z568,z6])],[(0,[z0,z569,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z164,z3,z4]),(0,[z0,z1,z570,z2,z3,z4,z6]),(1,[z0,z501,z1,z2,z3,z6]),(0,[z571,z0,z1,z2,z3,z4,z6]),(0,[z572,z0,z1,z2,z3,z4,z6])],[(0,[z146,z1,z39,z2,z3,z4,z6]),(1,[z488,z0,z1,z2,z3,z4]),(0,[z76,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z573,z6]),(0,[z0,z1,z2,z3,z4,z6,z16])],[(0,[z0,z1,z2,z574,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z323]),(0,[z0,z575,z1,z2,z3,z4,z6]),(0,[z0,z109,z2,z3,z4,z134,z6]),(0,[z0,z13,z1,z2,z166,z3,z4]),(1,[z108,z0,z1,z189,z4,z6]),(0,[z0,z13,z1,z2,z383,z3,z4]),(0,[z0,z1,z576,z2,z3,z4,z6])],[(0,[z21,z294,z0,z1,z2,z3,z4]),(0,[z0,z1,z577,z2,z3,z4,z6]),(0,[z0,z1,z578,z2,z3,z4,z6]),(0,[z0,z1,z2,z102,z3,z4,z366]),(0,[z17,z0,z1,z2,z3,z4,z22]),(1,[z0,z109,z2,z4,z134,z6]),(0,[z0,z579,z1,z2,z3,z4,z6]),(0,[z0,z1,z464,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z580,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z58,z4,z16]),(0,[z21,z0,z339,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z134,z6]),(0,[z0,z339,z1,z2,z3,z4,z16])],[(0,[z294,z0,z13,z1,z2,z3,z4]),(0,[z0,z44,z1,z84,z3,z4,z6]),(0,[z0,z1,z581,z2,z3,z4,z6]),(0,[z582,z0,z1,z2,z3,z4,z6])],[(1,[z294,z146,z2,z3,z4,z6]),(0,[z583,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z584]),(0,[z21,z0,z1,z2,z102,z3,z4]),(0,[z82,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z293,z4,z6]),(0,[z0,z53,z1,z2,z125,z4,z6]),(0,[z0,z1,z2,z585,z3,z4,z6]),(0,[z506,z0,z1,z49,z3,z4,z6])]],
   [[(0,[z95,z0,z146,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z16,z69]),(0,[z561,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z236]),(0,[z0,z13,z1,z2,z586,z3,z4])],[(0,[z95,z0,z1,z2,z3,z4,z6]),(0,[z17,z294,z0,z1,z2,z3,z4]),(0,[z587,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z41,z1,z2,z3,z4]),(0,[z0,z153,z1,z2,z3,z4,z16]),(1,[z233,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z436,z6])],[(0,[z0,z146,z1,z2,z3,z4,z6]),(0,[z0,z1,z588,z2,z3,z4,z6]),(0,[z82,z0,z12,z1,z2,z3,z6]),(0,[z17,z0,z339,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z314]),(0,[z108,z0,z1,z2,z3,z4,z6]),(0,[z589,z0,z1,z2,z3,z4,z16])],[(0,[z40,z0,z1,z2,z3,z10,z6]),(0,[z590,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z201,z3,z4,z16]),(0,[z0,z591,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z3,z4])],[(0,[z0,z592,z1,z2,z3,z4,z6]),(1,[z46,z1,z2,z58,z4,z6]),(0,[z17,z0,z1,z2,z3,z58,z4]),(0,[z301,z0,z153,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z69]),(0,[z0,z593,z1,z2,z3,z4,z6])],[(0,[z0,z594,z1,z2,z3,z4,z6]),(0,[z17,z0,z41,z1,z2,z3,z4]),(0,[z0,z1,z2,z595,z3,z4,z6]),(0,[z0,z596,z1,z2,z3,z4,z6])],[(0,[z0,z597,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z254,z3,z4,z6]),(0,[z0,z1,z2,z3,z598,z4,z6]),(0,[z17,z0,z1,z457,z2,z3,z4]),(0,[z21,z0,z1,z297,z2,z3,z4]),(1,[z0,z12,z2,z3,z65,z6]),(0,[z0,z339,z1,z2,z3,z6,z38])]],
   [[(1,[z0,z1,z2,z3,z4,z47]),(0,[z0,z599,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z600,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z601,z6]),(0,[z0,z1,z602,z2,z3,z4,z6]),(0,[z603,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z604,z2,z3,z4,z6])],[(0,[z138,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z109,z1,z2,z4,z6]),(0,[z196,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z84,z2,z3,z4,z16]),(0,[z301,z0,z1,z54,z2,z3,z4]),(0,[z0,z1,z2,z3,z605,z4,z6])],[(0,[z0,z1,z54,z3,z4,z6,z34]),(0,[z182,z0,z1,z2,z3,z4,z16])],[(0,[z294,z0,z1,z2,z3,z4,z6]),(0,[z606,z21,z0,z1,z2,z3,z4]),(0,[z0,z44,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z607,z3,z4,z6]),(0,[z0,z501,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z608,z3,z4,z6]),(0,[z0,z302,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z609,z4,z6]),(0,[z46,z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z610,z6]),(0,[z82,z0,z1,z2,z3,z10,z6]),(0,[z0,z109,z1,z2,z125,z4,z6]),(0,[z0,z611,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z49,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z179]),(0,[z0,z1,z2,z3,z4,z612,z6])],[(0,[z0,z1,z63,z150,z2,z3,z4]),(0,[z0,z1,z2,z613,z3,z4,z6]),(0,[z0,z1,z2,z614,z3,z4,z6]),(0,[z0,z1,z2,z615,z3,z4,z6])],[(0,[z124,z0,z44,z1,z3,z4,z6]),(0,[z165,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z189,z2,z3,z4,z6]),(0,[z616,z0,z1,z2,z3,z4,z6])],[(0,[z0,z282,z1,z39,z2,z4,z6]),(0,[z0,z1,z617,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z4,z134]),(0,[z0,z2,z126,z3,z4,z65,z6]),(0,[z7,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z82,z1,z2,z3,z9,z6]),(0,[z17,z0,z109,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z618]),(0,[z0,z1,z2,z3,z4,z619,z6])],[(0,[z0,z1,z2,z3,z4,z620,z6]),(1,[z196,z1,z2,z102,z4,z6]),(0,[z182,z21,z0,z1,z2,z3,z4]),(0,[z0,z621,z1,z2,z3,z4,z6])],[(1,[z0,z1,z160,z3,z4,z6]),(0,[z0,z1,z622,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z623,z4,z6]),(1,[z21,z1,z2,z3,z4,z169]),(0,[z624,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z625,z2,z3,z4,z6])],[(0,[z21,z0,z1,z39,z2,z3,z4]),(0,[z0,z1,z384,z39,z2,z3,z4]),(0,[z626,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z366]),(1,[z0,z153,z2,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z6,z627]),(0,[z0,z628,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z629,z4,z6]),(0,[z252,z0,z1,z2,z3,z58,z4])],[(0,[z0,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z3,z4,z630,z6]),(0,[z272,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z478,z2,z3,z4])],[(0,[z40,z0,z13,z1,z2,z3,z4]),(1,[z17,z1,z2,z3,z4,z69]),(0,[z0,z13,z1,z2,z126,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z631]),(0,[z632,z0,z1,z2,z3,z4,z6])],[(0,[z0,z282,z1,z2,z3,z4,z6]),(0,[z633,z0,z1,z2,z3,z4,z6]),(0,[z110,z0,z13,z1,z2,z3,z4])]],
   [[(0,[z17,z0,z1,z39,z2,z3,z4]),(0,[z0,z1,z2,z3,z634,z4,z6]),(0,[z0,z1,z2,z635,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z636,z6]),(1,[z0,z1,z2,z3,z4,z304])],[(0,[z0,z1,z2,z637,z3,z4,z6]),(0,[z0,z1,z2,z3,z638,z4,z6]),(0,[z639,z0,z1,z2,z3,z4,z6]),(0,[z640,z0,z1,z2,z3,z4,z6]),(0,[z641,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z16]),(1,[z0,z1,z2,z3,z31,z38])],[(0,[z0,z122,z1,z2,z3,z4,z6]),(0,[z196,z0,z1,z2,z102,z4,z6]),(0,[z0,z13,z1,z111,z2,z3,z4])],[(1,[z7,z0,z2,z166,z3,z4]),(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z233,z1,z2,z3,z4,z6,z16])],[(0,[z0,z1,z643,z2,z3,z4,z6]),(0,[z0,z1,z2,z644,z3,z4,z6])],[(0,[z0,z339,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z31,z4,z6])],[(0,[z206,z0,z1,z2,z3,z4,z6]),(0,[z645,z0,z1,z2,z3,z4,z6]),(0,[z0,z109,z2,z126,z3,z4,z6]),(0,[z646,z0,z1,z2,z3,z4,z6])],[(0,[z124,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z100,z3,z4,z16]),(0,[z301,z17,z0,z1,z2,z3,z4]),(0,[z0,z647,z1,z2,z3,z4,z6]),(0,[z0,z1,z648,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z299,z6]),(0,[z0,z1,z117,z2,z3,z4,z6]),(0,[z0,z1,z2,z649,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z650]),(1,[z156,z0,z13,z1,z2,z4])]],
   [[(0,[z488,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z651,z2,z3,z4,z6]),(0,[z0,z1,z652,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z174]),(0,[z0,z1,z2,z126,z3,z4,z6]),(0,[z0,z653,z1,z2,z3,z4,z6]),(0,[z0,z1,z654,z2,z3,z4,z6])],[(0,[z0,z333,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z313]),(0,[z340,z17,z0,z1,z2,z3,z4]),(0,[z152,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z285,z4,z6]),(0,[z655,z0,z1,z2,z3,z4,z6]),(0,[z656,z0,z1,z2,z3,z4,z6]),(0,[z0,z657,z1,z2,z3,z4,z6]),(0,[z658,z0,z13,z1,z2,z3,z4])],[(0,[z46,z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z351,z4,z6]),(0,[z0,z1,z2,z3,z4,z659,z6]),(1,[z0,z44,z84,z3,z4,z6]),(0,[z660,z0,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z4,z22]),(0,[z0,z1,z49,z364,z3,z4,z6])],[(0,[z661,z0,z1,z2,z3,z4,z6]),(1,[z81,z0,z1,z2,z3,z4]),(1,[z0,z178,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z662,z6]),(0,[z0,z12,z1,z2,z49,z3,z6]),(0,[z0,z1,z663,z2,z3,z4,z6]),(1,[z182,z0,z339,z1,z2,z3]),(0,[z0,z1,z2,z3,z664,z4,z6])],[(1,[z0,z333,z1,z2,z3,z6]),(0,[z18,z0,z1,z100,z3,z4,z6]),(0,[z665,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z9,z4]),(0,[z21,z0,z1,z2,z3,z4,z179]),(0,[z0,z1,z666,z2,z3,z4,z6]),(0,[z110,z0,z1,z2,z3,z4,z6])],[(0,[z1,z150,z2,z100,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z227,z6]),(0,[z0,z1,z667,z2,z3,z4,z6])],[(0,[z81,z0,z1,z2,z100,z3,z4]),(1,[z18,z1,z150,z3,z4,z6]),(0,[z0,z1,z2,z93,z64,z3,z4]),(0,[z0,z41,z2,z126,z3,z4,z6]),(0,[z0,z1,z2,z3,z668,z4,z6]),(0,[z0,z1,z32,z2,z3,z4,z16])],[(0,[z18,z0,z1,z150,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z669,z0,z1,z2,z3,z4,z6]),(0,[z670,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z671,z4,z6]),(0,[z672,z0,z1,z2,z3,z4,z6]),(0,[z156,z0,z1,z2,z201,z4,z6]),(0,[z0,z1,z673,z2,z3,z4,z6])]],
   [[(0,[z17,z0,z1,z485,z2,z3,z4]),(1,[z110,z0,z1,z111,z3,z6])],[(0,[z0,z1,z2,z3,z4,z674,z6]),(0,[z0,z675,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z3,z9,z4]),(0,[z676,z0,z1,z2,z3,z4,z6]),(0,[z0,z180,z1,z2,z3,z4,z6]),(0,[z0,z251,z1,z2,z3,z4,z16])],[(0,[z46,z0,z53,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z58,z4,z6]),(0,[z0,z13,z1,z2,z3,z58,z4]),(0,[z0,z677,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z678,z3,z4,z6]),(0,[z0,z1,z2,z679,z3,z4,z6]),(0,[z0,z680,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z681,z3,z4,z6]),(0,[z0,z339,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z188,z6])],[(0,[z82,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z682,z3,z4,z6]),(0,[z40,z17,z0,z1,z2,z3,z4]),(0,[z525,z17,z0,z1,z2,z3,z4]),(0,[z21,z0,z53,z1,z2,z3,z4]),(0,[z0,z1,z2,z683,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z65,z6]),(0,[z684,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z685,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z686,z6]),(0,[z17,z0,z1,z2,z3,z4,z535]),(0,[z23,z0,z13,z1,z2,z3,z4])],[(0,[z0,z1,z2,z687,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z169,z16]),(0,[z0,z109,z1,z2,z3,z4,z16]),(0,[z0,z153,z1,z2,z3,z4,z6]),(0,[z0,z1,z688,z2,z3,z4,z6]),(0,[z658,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z689,z6]),(0,[z0,z2,z125,z3,z4,z134,z6]),(0,[z589,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z690]),(0,[z0,z691,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z201,z3,z4,z6])],[(0,[z606,z0,z1,z2,z3,z4,z6]),(0,[z17,z0,z1,z150,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z17,z0,z53,z1,z2,z3,z4]),(0,[z692,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z32,z33,z4,z6]),(0,[z0,z1,z2,z693,z3,z4,z6])],[(0,[z278,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z111,z2,z3,z4]),(0,[z0,z1,z83,z2,z3,z4,z6]),(0,[z694,z0,z1,z2,z3,z4,z6]),(1,[z0,z302,z2,z3,z4,z6]),(0,[z0,z1,z2,z695,z3,z4,z6])],[(0,[z196,z1,z2,z102,z3,z4,z6]),(0,[z0,z1,z696,z2,z3,z4,z6]),(0,[z0,z1,z697,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z698,z6]),(0,[z0,z1,z2,z201,z4,z6,z16]),(0,[z0,z1,z2,z586,z3,z4,z6])],[(0,[z699,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z700,z2,z3,z4,z6]),(0,[z26,z0,z1,z2,z3,z4,z16])],[(0,[z21,z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z701,z3,z4,z6]),(0,[z0,z702,z1,z2,z3,z4,z6]),(0,[z0,z703,z1,z2,z3,z4,z6])],[(0,[z124,z0,z1,z100,z3,z4,z6]),(0,[z196,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z84,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z704,z6])],[(0,[z95,z0,z13,z1,z2,z3,z4]),(0,[z705,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z31,z4]),(1,[z0,z1,z83,z2,z3,z6]),(0,[z0,z706,z1,z2,z3,z4,z6]),(0,[z182,z0,z1,z2,z3,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z707]),(0,[z131,z17,z1,z2,z3,z4]),(0,[z17,z0,z708,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z709]),(0,[z710,z1,z2,z3,z4,z6]),(0,[z0,z290,z1,z2,z4,z16])],[(0,[z0,z711,z1,z2,z3,z4]),(0,[z712,z1,z2,z3,z4,z6]),(0,[z713,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z366])],[(0,[z124,z21,z1,z100,z3,z4]),(0,[z0,z1,z2,z3,z4,z714]),(0,[z17,z1,z2,z3,z4,z320]),(0,[z233,z1,z84,z2,z3,z4]),(0,[z0,z53,z13,z2,z125,z4]),(0,[z7,z0,z530,z2,z3,z4]),(0,[z0,z13,z1,z2,z664,z4])],[(0,[z0,z1,z715,z2,z3,z4]),(0,[z0,z1,z478,z2,z3,z4]),(0,[z0,z141,z1,z2,z519,z6]),(0,[z0,z1,z2,z3,z31,z337])],[(0,[z716,z1,z2,z3,z4,z6]),(0,[z110,z0,z1,z3,z553,z6]),(0,[z0,z1,z2,z3,z4,z717]),(0,[z0,z13,z1,z2,z140,z4]),(0,[z301,z0,z1,z399,z3,z4]),(0,[z0,z2,z718,z3,z4,z16])],[(0,[z0,z1,z2,z3,z4,z719]),(0,[z124,z233,z1,z2,z3,z4]),(0,[z0,z1,z2,z720,z4,z6]),(0,[z0,z1,z2,z721,z3,z4])],[(0,[z0,z1,z722,z2,z3,z6]),(0,[z154,z0,z1,z399,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z723,z6]),(0,[z17,z0,z501,z1,z2,z3]),(0,[z0,z1,z724,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z725]),(0,[z0,z1,z2,z3,z31,z38])],[(0,[z0,z1,z2,z201,z351,z4]),(0,[z0,z1,z726,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z727]),(0,[z108,z0,z1,z189,z4,z236]),(0,[z0,z1,z728,z2,z3,z4]),(0,[z0,z1,z49,z364,z179,z6]),(0,[z0,z1,z2,z3,z729,z16])],[(0,[z0,z1,z2,z730,z3,z6]),(0,[z0,z1,z2,z3,z4,z731]),(0,[z17,z1,z2,z308,z3,z4]),(0,[z21,z0,z2,z358,z3,z4]),(0,[z0,z1,z732,z2,z3,z6]),(0,[z233,z1,z2,z3,z4,z34]),(1,[z0,z733,z1,z2,z3])],[(0,[z56,z0,z210,z1,z3,z6]),(0,[z233,z1,z2,z3,z4,z57]),(0,[z0,z13,z1,z2,z4,z208]),(0,[z0,z1,z2,z3,z299,z16]),(0,[z734,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z735]),(0,[z0,z41,z2,z336,z3,z6]),(0,[z0,z1,z2,z736,z3,z4])],[(0,[z488,z0,z210,z1,z2,z3]),(0,[z0,z1,z737,z2,z3,z4]),(0,[z506,z17,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z283,z38])],[(0,[z0,z1,z2,z738,z4,z6]),(0,[z46,z1,z2,z58,z4,z57]),(0,[z1,z2,z102,z3,z739,z4]),(0,[z17,z1,z2,z3,z4,z740]),(0,[z233,z1,z2,z49,z3,z4])],[(0,[z0,z1,z2,z741,z4,z6]),(0,[z0,z1,z2,z3,z742,z6]),(0,[z18,z1,z150,z3,z4,z313]),(0,[z0,z1,z743,z2,z4,z6]),(0,[z551,z17,z1,z2,z3,z4]),(0,[z233,z1,z2,z201,z4,z16]),(0,[z744,z233,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z745,z6]),(0,[z0,z1,z2,z746,z3,z4]),(0,[z747,z1,z2,z3,z4,z16])],[(0,[z1,z2,z3,z748,z4,z6]),(0,[z0,z1,z2,z3,z739,z4]),(0,[z0,z1,z117,z2,z3,z16]),(0,[z233,z251,z1,z2,z3,z4])],[(0,[z0,z1,z749,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z750]),(0,[z81,z0,z1,z2,z3,z4]),(0,[z0,z12,z120,z2,z3,z6]),(0,[z0,z178,z1,z2,z3,z4]),(0,[z0,z2,z126,z3,z704,z6]),(0,[z233,z183,z1,z2,z3,z4])],[(0,[z0,z333,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z751,z6]),(0,[z0,z1,z2,z752,z3,z4]),(0,[z0,z1,z2,z3,z4,z753]),(0,[z21,z1,z2,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z298]),(0,[z0,z1,z2,z3,z4,z754]),(0,[z7,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z755]),(0,[z756,z0,z1,z2,z3,z4]),(1,[z0,z2,z757,z4,z6]),(0,[z0,z12,z2,z3,z758,z6]),(0,[z0,z1,z396,z3,z99,z6]),(0,[z759,z0,z1,z2,z3,z4]),(0,[z760,z1,z2,z3,z4,z16])],[(0,[z0,z1,z2,z3,z4,z761]),(0,[z18,z1,z150,z3,z4,z6]),(0,[z82,z706,z1,z2,z3,z6])],[(0,[z762,z0,z1,z2,z3,z4])],[(0,[z0,z210,z1,z2,z3,z16]),(0,[z0,z109,z2,z4,z134,z129]),(0,[z233,z1,z2,z125,z3,z4]),(0,[z110,z0,z1,z111,z3,z6]),(0,[z0,z1,z763,z2,z179,z6])]],
   [[(0,[z233,z1,z2,z3,z33,z4]),(0,[z0,z733,z1,z2,z3,z4])],[(1,[z46,z1,z2,z351,z4]),(0,[z46,z60,z1,z2,z4,z6]),(0,[z764,z0,z1,z2,z3,z4]),(0,[z765,z1,z2,z3,z4,z6]),(0,[z0,z12,z408,z2,z3,z6]),(0,[z0,z1,z117,z464,z2,z3]),(0,[z233,z1,z8,z2,z3,z4])],[(0,[z56,z0,z1,z384,z3,z4]),(0,[z252,z46,z1,z2,z58,z4]),(0,[z152,z0,z64,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z766]),(0,[z0,z1,z767,z2,z3,z6]),(0,[z0,z1,z364,z3,z4,z16]),(0,[z233,z1,z2,z768,z3,z4])],[(0,[z769,z0,z1,z2,z3,z4]),(0,[z233,z1,z2,z166,z3,z4])],[(0,[z196,z17,z1,z2,z102,z4]),(0,[z0,z1,z2,z3,z770,z4]),(0,[z0,z1,z2,z3,z4,z771])],[(0,[z0,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z772]),(0,[z0,z1,z2,z3,z4,z773]),(0,[z17,z157,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z774,z6]),(0,[z0,z2,z49,z358,z179,z6]),(0,[z775,z0,z1,z2,z3,z4])],[(0,[z0,z1,z776,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z777])],[(0,[z0,z1,z2,z3,z4,z778]),(0,[z46,z17,z1,z2,z58,z4]),(0,[z151,z0,z1,z2,z133,z4]),(0,[z21,z0,z1,z144,z3,z99]),(0,[z0,z53,z2,z757,z4,z6])]],
   [[(0,[z0,z282,z1,z384,z2,z4]),(0,[z0,z1,z2,z779,z3,z4]),(0,[z0,z1,z2,z3,z4,z780]),(0,[z233,z141,z1,z2,z3,z4]),(0,[z781,z0,z1,z2,z3,z4]),(0,[z0,z37,z2,z3,z4,z174])],[(0,[z0,z1,z782,z3,z4,z6]),(0,[z1,z2,z3,z4,z783,z6]),(0,[z0,z44,z84,z3,z298,z6]),(0,[z0,z302,z2,z3,z4,z6]),(0,[z233,z153,z1,z2,z3,z4]),(0,[z0,z784,z1,z2,z3,z16])],[(0,[z21,z0,z282,z1,z2,z4]),(0,[z0,z210,z1,z160,z3,z6]),(0,[z0,z1,z63,z2,z3,z4]),(0,[z0,z1,z2,z3,z785,z6])],[(0,[z56,z0,z282,z1,z4,z6]),(0,[z397,z1,z2,z3,z4,z169]),(0,[z0,z1,z2,z3,z4,z786]),(0,[z110,z0,z1,z732,z3,z6])],[(0,[z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z254,z3,z4]),(0,[z787,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z788]),(0,[z0,z1,z2,z3,z789,z6]),(0,[z0,z84,z724,z3,z4,z6]),(0,[z0,z1,z2,z790,z3,z4]),(0,[z0,z791,z1,z2,z3,z4]),(0,[z0,z792,z1,z2,z3,z6]),(0,[z0,z1,z3,z564,z99,z6]),(0,[z0,z1,z2,z793,z3,z4])],[(0,[z0,z1,z794,z3,z4,z6]),(0,[z0,z1,z189,z2,z351,z4])],[(0,[z0,z1,z2,z3,z4,z795]),(0,[z0,z1,z2,z3,z4,z796]),(0,[z196,z70,z1,z2,z4,z6]),(0,[z21,z0,z302,z2,z3,z4]),(0,[z0,z797,z1,z2,z3,z4]),(0,[z233,z1,z54,z2,z3,z4])],[(0,[z272,z0,z1,z2,z3,z4]),(0,[z0,z1,z798,z3,z4,z6]),(0,[z143,z233,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z799,z4]),(0,[z800,z0,z1,z2,z3,z4]),(0,[z21,z152,z0,z64,z3,z4]),(0,[z0,z2,z801,z3,z4,z6]),(0,[z0,z1,z2,z49,z179,z16])],[(0,[z0,z1,z802,z3,z4,z6]),(0,[z17,z0,z1,z2,z3,z298]),(0,[z0,z803,z1,z2,z3,z4])],[(0,[z0,z1,z804,z2,z3,z4]),(0,[z21,z404,z1,z2,z3,z4]),(0,[z0,z805,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z285,z6]),(0,[z154,z233,z1,z2,z3,z4])],[(0,[z46,z151,z1,z2,z3,z4]),(0,[z40,z17,z1,z2,z3,z10]),(0,[z0,z1,z2,z3,z806,z6]),(0,[z0,z2,z125,z453,z4,z6]),(0,[z110,z0,z13,z1,z111,z3]),(0,[z0,z302,z2,z49,z179,z6]),(0,[z0,z13,z807,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z808]),(0,[z137,z40,z1,z2,z3,z10]),(0,[z561,z0,z1,z383,z3,z4])],[(0,[z0,z1,z2,z3,z4,z809])],[(1,[z233,z1,z2,z3,z4]),(0,[z0,z1,z2,z810,z3,z4]),(0,[z0,z1,z2,z3,z4,z811])]],
   [[(0,[z0,z812,z1,z2,z3,z6]),(0,[z21,z17,z1,z2,z3,z4]),(0,[z21,z0,z1,z32,z33,z4]),(0,[z152,z0,z13,z64,z3,z4]),(0,[z813,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z814]),(0,[z0,z1,z3,z33,z299,z6]),(0,[z0,z1,z815,z2,z4,z6]),(0,[z233,z1,z2,z3,z4,z388])],[(0,[z0,z218,z1,z384,z2,z4]),(0,[z151,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z62,z3,z4])],[(0,[z0,z1,z2,z816,z4,z6]),(0,[z0,z2,z757,z4,z134,z6]),(0,[z0,z2,z718,z3,z4,z6]),(0,[z0,z1,z817,z3,z4,z16])],[(0,[z17,z0,z218,z1,z2,z4]),(0,[z0,z218,z1,z2,z4,z818]),(0,[z196,z1,z2,z748,z4,z6]),(0,[z0,z1,z2,z3,z819,z6]),(0,[z0,z55,z2,z166,z3,z4]),(0,[z0,z1,z144,z3,z99,z16]),(0,[z820,z0,z1,z2,z3,z4]),(0,[z821,z0,z1,z2,z3,z4])],[(0,[z0,z1,z822,z2,z3,z4]),(0,[z0,z1,z2,z3,z823,z4]),(0,[z0,z395,z1,z2,z4,z16]),(0,[z0,z1,z2,z3,z4,z824]),(0,[z506,z0,z1,z256,z3,z4])],[(0,[z0,z825,z1,z2,z3,z6]),(0,[z0,z1,z8,z239,z3,z4]),(0,[z0,z826,z1,z2,z3,z4])],[(0,[z0,z827,z1,z2,z3,z6]),(0,[z152,z233,z1,z2,z3,z4]),(0,[z0,z13,z44,z84,z3,z4]),(0,[z0,z1,z2,z3,z729,z6]),(0,[z0,z1,z2,z49,z248,z6]),(0,[z233,z1,z2,z126,z3,z4]),(0,[z828,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z829]),(0,[z375,z0,z1,z2,z293,z4])]],
   [[(0,[z0,z1,z2,z3,z830,z4]),(0,[z0,z153,z365,z2,z3,z4]),(0,[z0,z13,z1,z2,z671,z4]),(0,[z0,z1,z2,z3,z299,z6])],[(0,[z17,z0,z1,z83,z2,z3]),(0,[z17,z547,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z831]),(0,[z832,z1,z2,z3,z4,z16])],[(0,[z0,z833,z1,z2,z4,z6]),(0,[z0,z834,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z351,z4]),(0,[z835,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z836,z4]),(0,[z196,z0,z1,z2,z293,z4]),(0,[z182,z0,z733,z1,z2,z3])],[(0,[z124,z1,z837,z3,z4,z6]),(0,[z0,z109,z643,z2,z4,z6]),(0,[z0,z838,z2,z3,z4,z6]),(0,[z233,z1,z2,z3,z4,z169]),(0,[z0,z13,z1,z441,z2,z4]),(0,[z0,z1,z2,z3,z409,z38])],[(0,[z21,z18,z1,z150,z3,z4]),(0,[z839,z0,z1,z2,z3,z4]),(0,[z747,z1,z2,z3,z4,z6]),(0,[z397,z122,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z840]),(0,[z17,z1,z2,z102,z3,z4]),(1,[z1,z2,z3,z4,z740]),(0,[z0,z1,z2,z841,z3,z4]),(0,[z0,z1,z117,z2,z3,z6]),(0,[z842,z0,z1,z3,z4,z6]),(0,[z0,z843,z2,z3,z4,z16])],[(0,[z95,z233,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z844]),(0,[z0,z845,z2,z3,z4,z6]),(0,[z124,z81,z1,z100,z3,z4]),(0,[z0,z1,z2,z846,z3,z4]),(0,[z17,z445,z1,z2,z3,z4]),(0,[z506,z0,z13,z1,z3,z4]),(0,[z0,z13,z302,z2,z3,z4])]],
   [[(0,[z0,z1,z847,z2,z3,z4]),(0,[z82,z17,z1,z2,z3,z9]),(0,[z0,z109,z2,z4,z188,z134]),(0,[z0,z2,z3,z757,z4,z6]),(0,[z233,z13,z1,z2,z4,z16])],[(0,[z0,z1,z2,z3,z4,z818]),(0,[z0,z1,z2,z3,z4,z848]),(0,[z760,z1,z2,z3,z4,z6]),(0,[z506,z0,z1,z3,z4,z304]),(0,[z233,z1,z849,z2,z3,z4])],[(0,[z95,z17,z39,z2,z3,z4]),(0,[z0,z210,z282,z1,z2,z6]),(0,[z17,z1,z2,z3,z4,z57]),(0,[z1,z2,z3,z850,z4,z6]),(0,[z21,z0,z1,z2,z49,z179]),(0,[z0,z1,z256,z2,z49,z179])],[(0,[z488,z0,z218,z1,z2,z4]),(0,[z294,z146,z2,z3,z4,z147]),(0,[z0,z1,z2,z3,z4,z851]),(0,[z0,z1,z852,z2,z3,z4]),(0,[z233,z1,z2,z3,z4,z249])],[(0,[z0,z210,z1,z2,z3,z6]),(0,[z56,z0,z333,z1,z3,z6]),(0,[z0,z1,z2,z3,z4,z313]),(0,[z0,z1,z2,z853,z4,z6]),(0,[z0,z2,z3,z758,z4,z6]),(0,[z0,z1,z2,z3,z4,z854])],[(0,[z21,z0,z1,z160,z3,z4]),(0,[z196,z0,z1,z2,z351,z4]),(0,[z17,z0,z1,z2,z853,z4]),(0,[z21,z0,z1,z2,z3,z299]),(0,[z1,z2,z3,z4,z169,z740]),(0,[z0,z1,z2,z855,z3,z4])],[(0,[z0,z333,z1,z384,z2,z3]),(0,[z488,z0,z333,z1,z2,z3]),(0,[z0,z1,z2,z856,z3,z6]),(0,[z0,z1,z2,z3,z4,z857]),(0,[z108,z0,z1,z189,z62,z4]),(0,[z0,z1,z2,z3,z4,z227]),(0,[z858,z1,z2,z3,z4,z6]),(0,[z233,z1,z859,z2,z3,z4]),(0,[z0,z13,z860,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z861]),(0,[z0,z1,z2,z3,z862,z6]),(0,[z0,z1,z863,z2,z3,z4]),(0,[z0,z1,z2,z864,z3,z4]),(0,[z0,z1,z2,z3,z865,z6]),(0,[z866,z0,z1,z2,z3,z4]),(0,[z0,z53,z2,z125,z4,z16]),(0,[z0,z1,z867,z33,z4,z6]),(0,[z0,z1,z364,z3,z4,z6]),(0,[z233,z1,z2,z15,z3,z4])]],
   [[(0,[z233,z339,z1,z2,z3,z4])],[(0,[z124,z575,z1,z3,z4,z6]),(0,[z868,z0,z1,z2,z3,z4]),(0,[z0,z13,z1,z32,z33,z4])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z869,z1,z2,z4,z6]),(0,[z233,z1,z2,z102,z3,z4]),(0,[z82,z178,z1,z2,z3,z9]),(0,[z870,z1,z2,z3,z4,z6]),(0,[z0,z109,z13,z2,z4,z134]),(0,[z0,z1,z117,z32,z33,z6]),(0,[z0,z1,z2,z3,z4,z871]),(0,[z0,z1,z238,z3,z4,z34]),(0,[z0,z1,z2,z3,z4,z872])],[(0,[z233,z18,z1,z2,z3,z4]),(0,[z0,z1,z54,z485,z3,z4]),(0,[z21,z0,z109,z2,z4,z134]),(0,[z0,z1,z2,z3,z4,z873]),(0,[z0,z1,z867,z2,z4,z6]),(0,[z0,z1,z688,z2,z4,z16])],[(0,[z0,z282,z1,z160,z4,z6]),(0,[z0,z1,z874,z2,z3,z4]),(0,[z0,z101,z1,z2,z3,z4]),(0,[z17,z0,z44,z84,z3,z4]),(0,[z0,z1,z2,z875,z3,z4]),(0,[z233,z41,z1,z2,z3,z4]),(0,[z0,z1,z2,z876,z3,z4]),(0,[z0,z1,z2,z668,z4,z16]),(0,[z108,z233,z1,z2,z3,z4])],[(0,[z95,z333,z39,z2,z3,z6])],[(0,[z0,z1,z2,z877,z4,z6]),(0,[z878,z0,z1,z2,z3,z4]),(0,[z0,z784,z1,z2,z3,z6]),(0,[z0,z1,z32,z33,z4,z354])],[(0,[z0,z12,z13,z2,z3,z65]),(0,[z0,z153,z2,z801,z3,z4]),(0,[z0,z879,z2,z3,z4,z6]),(0,[z0,z435,z1,z2,z3,z329])]],
   [[(0,[z146,z880,z2,z3,z4,z6]),(0,[z0,z881,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z882]),(0,[z0,z1,z2,z3,z883,z4]),(0,[z0,z884,z1,z2,z3,z4])],[(0,[z21,z0,z1,z2,z3,z285]),(0,[z0,z1,z2,z3,z885,z6]),(0,[z0,z1,z2,z3,z4,z188]),(0,[z13,z1,z2,z3,z4,z436])],[(0,[z0,z218,z1,z2,z4,z16]),(0,[z0,z886,z1,z2,z3,z6]),(0,[z0,z887,z2,z3,z4,z6])],[(0,[z488,z56,z0,z1,z3,z4]),(0,[z0,z888,z1,z2,z4,z6]),(0,[z1,z2,z3,z9,z850,z6]),(0,[z51,z0,z1,z144,z3,z99])],[(0,[z889,z0,z1,z2,z3,z4]),(0,[z0,z2,z890,z3,z4,z6]),(0,[z0,z1,z891,z2,z3,z4]),(0,[z0,z12,z2,z280,z3,z6]),(0,[z0,z1,z892,z3,z4,z6]),(0,[z0,z1,z2,z3,z893,z6])],[(0,[z0,z1,z2,z3,z894,z4]),(0,[z46,z233,z1,z2,z3,z4]),(0,[z0,z1,z144,z3,z227,z99]),(0,[z0,z1,z111,z311,z3,z6])],[(0,[z82,z233,z1,z2,z3,z4]),(0,[z17,z1,z2,z3,z4,z413]),(0,[z895,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z896,z3,z4]),(0,[z0,z1,z2,z897,z3,z4]),(0,[z21,z439,z1,z2,z3,z4]),(0,[z0,z1,z898,z3,z4,z6]),(0,[z151,z233,z1,z2,z3,z4])]],
   [[(0,[z0,z899,z1,z2,z3,z4]),(0,[z900,z0,z1,z2,z3,z4]),(1,[z0,z901,z1,z2,z4])],[(0,[z0,z1,z2,z3,z4,z902]),(0,[z17,z1,z2,z505,z3,z4]),(0,[z0,z2,z358,z3,z4,z16])],[(0,[z17,z0,z53,z2,z125,z4]),(0,[z21,z110,z0,z1,z111,z3]),(0,[z233,z1,z2,z3,z4,z134]),(0,[z1,z2,z3,z4,z903,z6]),(0,[z301,z0,z1,z898,z3,z4])],[(0,[z0,z218,z333,z1,z2,z6]),(0,[z26,z0,z1,z2,z3,z4]),(0,[z904,z0,z1,z2,z3,z4]),(0,[z0,z13,z1,z2,z49,z179]),(0,[z0,z141,z251,z1,z2,z16]),(0,[z233,z905,z1,z2,z3,z4])],[(0,[z0,z44,z268,z3,z4,z6]),(0,[z82,z1,z2,z3,z9,z323]),(0,[z182,z0,z1,z2,z3,z636])],[(0,[z0,z218,z1,z160,z4,z6]),(0,[z46,z1,z2,z58,z4,z47]),(0,[z0,z906,z1,z2,z3,z4]),(0,[z0,z907,z1,z2,z3,z4]),(0,[z908,z0,z1,z2,z3,z4]),(0,[z0,z1,z54,z898,z3,z4])],[(0,[z0,z13,z1,z160,z3,z4]),(0,[z233,z1,z39,z2,z3,z4]),(0,[z233,z294,z1,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z742]),(0,[z17,z1,z2,z3,z4,z612]),(0,[z21,z1,z2,z3,z4,z184]),(0,[z909,z1,z2,z3,z4,z6]),(0,[z0,z13,z1,z2,z3,z299]),(0,[z0,z1,z867,z3,z4,z6]),(0,[z0,z1,z2,z564,z4,z16]),(0,[z0,z1,z2,z3,z4,z910]),(0,[z301,z0,z1,z368,z3,z4]),(0,[z0,z1,z2,z416,z4,z16])],[(0,[z0,z911,z2,z3,z4,z6]),(0,[z0,z912,z1,z2,z3,z4]),(0,[z0,z1,z817,z3,z4,z6]),(0,[z0,z913,z2,z3,z4,z6]),(0,[z108,z0,z1,z693,z4,z6])]],
   [[(0,[z95,z384,z39,z2,z3,z4]),(0,[z914,z0,z1,z2,z3,z4]),(0,[z196,z101,z1,z2,z102,z4]),(0,[z266,z17,z1,z2,z3,z4]),(0,[z915,z1,z2,z3,z4,z6]),(0,[z0,z916,z1,z2,z3,z4]),(0,[z0,z1,z8,z50,z3,z4]),(0,[z0,z1,z144,z3,z99,z6]),(0,[z182,z233,z1,z2,z3,z4])],[(0,[z0,z13,z1,z2,z3,z917])],[(0,[z17,z575,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z918]),(0,[z0,z1,z2,z3,z4,z919]),(0,[z920,z0,z1,z2,z3,z4]),(0,[z0,z1,z867,z32,z4,z6]),(0,[z921,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z922]),(0,[z0,z901,z1,z2,z201,z4])],[(0,[z0,z1,z2,z3,z923,z6]),(0,[z0,z1,z2,z33,z351,z4]),(0,[z21,z506,z0,z1,z3,z4]),(0,[z0,z109,z2,z4,z248,z6]),(0,[z0,z1,z924,z2,z3,z4])],[(0,[z95,z160,z39,z3,z4,z6]),(0,[z17,z70,z1,z2,z3,z4]),(0,[z925,z1,z2,z3,z4,z16])],[(0,[z0,z218,z210,z1,z2,z6]),(0,[z0,z1,z926,z2,z3,z4]),(1,[z1,z837,z3,z4,z6]),(0,[z124,z1,z100,z3,z4,z16]),(0,[z1,z2,z3,z4,z436,z366]),(0,[z1,z2,z3,z850,z10,z6]),(0,[z0,z1,z2,z3,z4,z927]),(0,[z0,z1,z2,z3,z928,z6]),(0,[z0,z1,z2,z580,z4,z16]),(0,[z0,z1,z2,z3,z4,z91])],[(0,[z0,z1,z929,z3,z4,z6]),(0,[z95,z56,z39,z3,z4,z6]),(0,[z56,z0,z13,z1,z3,z4]),(0,[z930,z0,z1,z2,z3,z4]),(0,[z931,z0,z1,z2,z3,z4]),(0,[z0,z13,z2,z358,z3,z4]),(0,[z832,z1,z2,z3,z4,z6]),(0,[z233,z1,z2,z3,z3,z4])],[(0,[z0,z1,z2,z3,z4,z932]),(0,[z0,z501,z13,z1,z2,z3]),(0,[z0,z1,z2,z933,z3,z4]),(0,[z0,z153,z2,z167,z3,z4]),(0,[z0,z1,z256,z2,z3,z4]),(0,[z0,z1,z2,z934,z3,z4])]],
   [[(0,[z124,z17,z1,z100,z3,z4]),(0,[z21,z0,z1,z117,z2,z3]),(0,[z0,z1,z2,z293,z4,z16]),(0,[z0,z302,z2,z3,z99,z6])],[(0,[z935,z1,z2,z3,z4,z6]),(0,[z0,z936,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z937,z6]),(0,[z0,z1,z8,z3,z4,z390]),(0,[z156,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z66,z4,z16]),(0,[z0,z708,z2,z3,z4,z6]),(0,[z0,z938,z1,z2,z3,z4]),(0,[z26,z1,z2,z3,z4,z436])],[(0,[z0,z939,z1,z2,z3,z4]),(0,[z67,z0,z1,z2,z3,z376]),(0,[z0,z12,z1,z364,z3,z6]),(0,[z0,z843,z2,z3,z4,z6]),(1,[z0,z1,z732,z3,z6]),(0,[z0,z1,z2,z695,z4,z16]),(0,[z0,z113,z365,z2,z3,z4])],[(0,[z0,z282,z13,z1,z2,z4]),(0,[z940,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z941]),(0,[z0,z1,z2,z3,z4,z942]),(0,[z0,z1,z2,z3,z4,z943]),(0,[z0,z13,z1,z459,z2,z4]),(0,[z233,z1,z2,z3,z4,z944]),(0,[z233,z1,z2,z3,z4,z380])],[(0,[z0,z1,z2,z3,z4,z945]),(0,[z0,z1,z2,z946,z3,z4]),(0,[z0,z2,z3,z758,z65,z6]),(0,[z0,z302,z111,z2,z3,z6]),(0,[z0,z1,z8,z3,z4,z34])],[(0,[z0,z282,z1,z2,z4,z6]),(1,[z1,z2,z748,z4,z6]),(0,[z0,z13,z1,z2,z133,z4]),(0,[z0,z12,z2,z3,z494,z6])],[(0,[z0,z1,z2,z947,z3,z4]),(0,[z233,z1,z2,z3,z9,z4]),(0,[z948,z0,z1,z2,z3,z4]),(0,[z949,z0,z1,z2,z3,z4]),(0,[z21,z632,z1,z2,z3,z4]),(0,[z21,z0,z1,z364,z3,z4]),(0,[z0,z1,z2,z280,z4,z16]),(0,[z0,z1,z2,z801,z3,z4]),(0,[z233,z1,z2,z3,z4,z179])]],
   [[(0,[z0,z950,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z951,z6]),(0,[z18,z1,z63,z150,z3,z4]),(0,[z0,z1,z2,z3,z293,z4]),(0,[z0,z1,z2,z3,z298,z16]),(0,[z0,z1,z2,z952,z3,z4]),(0,[z953,z0,z1,z2,z3,z4])],[(0,[z17,z0,z1,z2,z49,z179]),(0,[z0,z1,z898,z3,z4,z34])],[(0,[z17,z294,z146,z2,z3,z4]),(0,[z486,z0,z1,z199,z3,z4]),(0,[z0,z1,z732,z3,z99,z6]),(0,[z0,z1,z2,z605,z4,z16])],[(0,[z0,z339,z1,z2,z3,z121]),(0,[z394,z0,z13,z1,z2,z4]),(1,[z0,z1,z867,z4,z6])],[(0,[z0,z1,z2,z3,z4,z954]),(0,[z0,z955,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z740]),(0,[z956,z0,z1,z2,z3,z4]),(0,[z0,z53,z2,z125,z4,z6]),(0,[z957,z0,z1,z2,z3,z4])],[(0,[z958,z0,z1,z2,z3,z4]),(0,[z0,z1,z959,z2,z3,z4]),(0,[z0,z1,z2,z960,z3,z4]),(0,[z0,z1,z961,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z962]),(0,[z196,z1,z2,z102,z4,z366]),(0,[z151,z157,z1,z2,z3,z4])],[(0,[z0,z1,z963,z3,z4,z6]),(0,[z21,z1,z2,z3,z4,z436]),(1,[z0,z724,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z964]),(0,[z965,z233,z1,z2,z3,z4])],[(0,[z880,z39,z2,z3,z4,z6]),(0,[z56,z17,z0,z1,z3,z4]),(0,[z0,z210,z1,z384,z2,z3]),(0,[z233,z1,z150,z2,z3,z4]),(0,[z1,z2,z102,z3,z351,z4]),(0,[z21,z611,z1,z2,z3,z4]),(0,[z233,z53,z1,z2,z3,z4]),(0,[z0,z1,z898,z2,z3,z4])]],
   [[(0,[z18,z1,z651,z3,z4,z6]),(0,[z0,z1,z966,z2,z3,z4]),(0,[z0,z501,z1,z2,z3,z16]),(0,[z0,z2,z125,z757,z4,z6]),(0,[z967,z0,z1,z2,z3,z4])],[(0,[z1,z2,z3,z4,z169,z57]),(0,[z968,z0,z1,z2,z3,z4]),(0,[z0,z1,z969,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z970]),(0,[z0,z1,z2,z3,z351,z4]),(0,[z971,z0,z1,z2,z3,z4]),(0,[z108,z0,z1,z189,z4,z16])],[(0,[z0,z1,z972,z3,z4,z6]),(0,[z0,z109,z2,z4,z134,z16]),(0,[z0,z13,z1,z144,z3,z99])],[(0,[z1,z2,z102,z3,z107,z4]),(0,[z40,z1,z2,z3,z850,z6]),(0,[z17,z0,z2,z358,z3,z4]),(0,[z17,z1,z2,z644,z3,z4]),(0,[z123,z0,z297,z2,z3,z4]),(0,[z0,z13,z1,z2,z4,z202]),(0,[z0,z1,z111,z732,z3,z6]),(0,[z973,z1,z2,z3,z4,z16])],[(0,[z294,z880,z2,z3,z4,z6]),(0,[z46,z17,z1,z2,z102,z4]),(0,[z0,z1,z2,z3,z4,z974]),(0,[z152,z0,z724,z3,z4,z6]),(0,[z233,z1,z111,z2,z3,z4])],[(0,[z95,z210,z39,z2,z3,z6]),(0,[z0,z1,z2,z3,z975,z6]),(0,[z7,z0,z2,z801,z3,z4]),(0,[z976,z0,z1,z2,z3,z4]),(0,[z0,z141,z302,z2,z3,z6])],[(0,[z0,z218,z1,z2,z4,z6]),(0,[z0,z1,z2,z977,z3,z4]),(0,[z0,z1,z2,z3,z107,z4]),(0,[z978,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z979,z3,z4])]],
   [[(0,[z0,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z980]),(0,[z0,z1,z2,z981,z3,z4]),(0,[z233,z1,z2,z3,z4,z16]),(0,[z0,z982,z2,z3,z4,z16])],[(0,[z26,z233,z1,z2,z3,z4]),(0,[z0,z1,z983,z3,z4,z6]),(0,[z0,z984,z1,z2,z3,z4]),(0,[z0,z13,z1,z117,z2,z3]),(0,[z0,z1,z2,z985,z3,z4])],[(0,[z21,z0,z12,z2,z3,z65]),(0,[z0,z1,z2,z3,z986,z6]),(0,[z233,z1,z2,z3,z31,z4])],[(0,[z21,z108,z0,z1,z189,z4]),(0,[z0,z109,z2,z3,z285,z6])],[(0,[z0,z1,z2,z3,z4,z987]),(0,[z0,z214,z2,z166,z3,z4]),(0,[z374,z0,z1,z2,z3,z283]),(0,[z0,z13,z1,z2,z554,z4])],[(0,[z0,z1,z2,z3,z988,z6]),(0,[z0,z1,z2,z3,z4,z989]),(0,[z990,z0,z1,z2,z3,z4]),(0,[z76,z0,z214,z2,z3,z4]),(0,[z0,z1,z991,z3,z4,z6]),(0,[z233,z1,z2,z3,z4,z22]),(0,[z0,z1,z464,z32,z33,z4])],[(0,[z0,z1,z2,z3,z4,z992]),(0,[z993,z0,z1,z2,z3,z4]),(0,[z0,z994,z1,z2,z3,z4]),(0,[z0,z2,z358,z3,z4,z6]),(0,[z0,z1,z763,z2,z49,z6])],[(0,[z0,z153,z457,z2,z3,z4]),(0,[z995,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z996]),(0,[z0,z1,z997,z3,z4,z16])]],
   [[(0,[z0,z998,z1,z2,z3,z4]),(0,[z0,z1,z999,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1000]),(0,[z0,z1,z2,z3,z4,z1001])],[(0,[z1002,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1003,z4,z6]),(0,[z1004,z1,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z1005,z16])],[(0,[z0,z1,z2,z3,z4,z1006]),(0,[z137,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z308,z4,z16]),(0,[z152,z0,z64,z3,z4,z6])],[(0,[z21,z0,z210,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z1007]),(0,[z233,z1,z2,z3,z4,z69]),(0,[z0,z1008,z1,z2,z3,z4])],[(0,[z0,z1,z1009,z2,z3,z4]),(0,[z0,z2,z1010,z3,z4,z16])],[(0,[z0,z1,z2,z3,z4,z1011]),(0,[z1,z2,z748,z58,z4,z6]),(0,[z233,z1,z2,z3,z58,z4]),(0,[z151,z196,z1,z2,z102,z4]),(0,[z17,z1,z265,z2,z3,z4]),(0,[z21,z233,z1,z2,z3,z4]),(0,[z1012,z0,z1,z2,z3,z4]),(0,[z1013,z1,z2,z3,z4,z16])],[(0,[z0,z1,z2,z3,z4,z1014]),(0,[z0,z1,z1015,z2,z3,z4]),(0,[z0,z1016,z1,z2,z3,z6]),(0,[z1017,z0,z1,z3,z4,z6]),(0,[z525,z0,z1,z239,z3,z4]),(0,[z182,z0,z1,z2,z3,z376]),(0,[z1018,z0,z1,z2,z3,z4]),(0,[z1019,z0,z1,z2,z3,z4])],[(0,[z0,z1020,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1021]),(0,[z82,z1,z2,z3,z9,z16]),(0,[z0,z1,z1022,z2,z4,z6]),(0,[z0,z13,z1,z2,z3,z986])]],
   [[(0,[z196,z1,z2,z102,z4,z16]),(0,[z0,z1,z2,z3,z4,z1023]),(0,[z0,z1,z2,z1024,z3,z4]),(0,[z301,z0,z1,z635,z3,z4]),(0,[z108,z0,z1,z867,z4,z6]),(0,[z0,z13,z1,z2,z4,z369])],[(0,[z0,z1,z160,z3,z4,z16]),(0,[z17,z0,z1,z144,z3,z99]),(0,[z0,z1,z2,z3,z758,z6]),(0,[z14,z0,z1,z3,z99,z6])],[(0,[z0,z333,z13,z1,z2,z3]),(0,[z124,z1,z100,z3,z4,z6]),(0,[z0,z1,z1025,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1026]),(0,[z0,z1027,z1,z2,z3,z4]),(0,[z156,z0,z901,z1,z2,z4])],[(0,[z375,z17,z1,z2,z3,z4]),(0,[z46,z17,z109,z1,z2,z4]),(0,[z0,z1,z1028,z2,z3,z4]),(0,[z0,z2,z724,z3,z4,z6]),(0,[z0,z1029,z1,z2,z3,z4])],[(0,[z17,z0,z282,z1,z2,z4]),(0,[z196,z13,z1,z2,z102,z4]),(0,[z182,z0,z183,z1,z2,z3]),(0,[z0,z180,z1,z168,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1030]),(0,[z397,z17,z1,z2,z3,z4]),(0,[z0,z2,z1031,z3,z4,z6]),(0,[z0,z1,z2,z3,z409,z388])],[(0,[z17,z0,z1,z2,z3,z4]),(0,[z0,z1,z384,z2,z3,z4]),(0,[z138,z0,z1,z485,z3,z4]),(0,[z21,z0,z501,z1,z2,z3])],[(0,[z0,z1032,z1,z2,z3,z6]),(0,[z0,z1,z2,z115,z4,z16]),(0,[z0,z1,z2,z3,z1033,z4]),(0,[z46,z13,z1,z2,z58,z4]),(0,[z17,z1,z2,z546,z3,z4]),(0,[z1034,z0,z1,z2,z3,z4]),(0,[z0,z1035,z1,z2,z3,z6])]],
   [[(0,[z46,z17,z53,z1,z2,z4]),(0,[z17,z0,z302,z2,z3,z4]),(0,[z0,z1,z2,z49,z179,z6])],[(0,[z0,z1,z1036,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1037]),(0,[z1038,z0,z1,z2,z3,z4]),(0,[z1039,z0,z1,z2,z3,z4]),(0,[z0,z44,z724,z3,z4,z6]),(0,[z233,z109,z1,z2,z3,z4])],[(0,[z0,z218,z1,z2,z4,z1040]),(0,[z0,z1041,z1,z2,z3,z4]),(0,[z0,z1,z2,z1042,z3,z4]),(0,[z0,z1,z2,z3,z1043,z6]),(1,[z0,z2,z801,z3,z4]),(0,[z0,z1,z464,z2,z3,z299]),(0,[z0,z1,z1044,z2,z3,z4]),(0,[z506,z0,z1,z3,z4,z16])],[(0,[z1045,z0,z1,z2,z3,z4]),(0,[z0,z1,z837,z3,z4,z6]),(0,[z1046,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1047,z4]),(0,[z51,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z502,z4,z16]),(0,[z0,z356,z13,z1,z2,z4])],[(0,[z0,z1,z2,z3,z4,z1048]),(0,[z46,z0,z1,z2,z293,z4]),(0,[z17,z1,z2,z3,z4,z366]),(0,[z21,z1,z2,z3,z4,z740]),(0,[z0,z1,z2,z3,z4,z1049]),(0,[z13,z1,z2,z4,z436,z16])],[(0,[z0,z1,z1050,z3,z4,z6]),(0,[z252,z0,z1,z2,z3,z4]),(0,[z0,z1,z1051,z3,z4,z6]),(0,[z0,z1,z2,z3,z298,z6]),(0,[z0,z109,z501,z2,z134,z6]),(0,[z0,z1,z2,z3,z4,z1052]),(0,[z0,z1,z1053,z2,z3,z6])],[],[(0,[z0,z1,z2,z3,z4,z147]),(0,[z0,z1,z1054,z2,z3,z4]),(0,[z0,z1,z2,z3,z1055,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z1056]),(0,[z124,z1,z164,z100,z3,z4]),(0,[z17,z79,z1,z2,z3,z4]),(0,[z21,z217,z1,z2,z3,z4]),(0,[z1057,z0,z1,z2,z3,z4]),(0,[z0,z1,z237,z3,z99,z6]),(0,[z0,z901,z1,z2,z3,z4]),(0,[z233,z1,z2,z3,z1058,z4])],[(0,[z0,z1,z2,z3,z4,z1059]),(0,[z0,z1,z2,z3,z4,z1060]),(0,[z0,z1,z2,z3,z1061,z4]),(0,[z1,z2,z102,z748,z4,z6]),(0,[z0,z44,z84,z3,z4,z16]),(0,[z0,z1062,z1,z2,z3,z4]),(0,[z0,z338,z1,z2,z4,z16]),(0,[z0,z13,z1,z2,z322,z4])],[(1,[z880,z2,z3,z4,z6]),(0,[z1,z150,z837,z3,z4,z6]),(0,[z233,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1063]),(0,[z17,z0,z845,z2,z3,z4]),(0,[z17,z0,z1,z32,z33,z4])],[(0,[z1064,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1065,z6]),(0,[z0,z1066,z1,z2,z3,z4]),(0,[z397,z196,z1,z2,z3,z4]),(0,[z21,z702,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1067]),(1,[z0,z1,z898,z3,z4]),(0,[z0,z1,z2,z3,z4,z142]),(0,[z0,z339,z733,z1,z2,z3])],[(0,[z488,z0,z282,z1,z2,z4]),(0,[z0,z1,z2,z3,z1068,z6]),(0,[z0,z1069,z2,z3,z4,z6]),(0,[z0,z1,z2,z748,z4,z6]),(0,[z0,z1,z2,z3,z31,z535]),(0,[z110,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z164,z3,z4]),(0,[z0,z1,z2,z1070,z4,z6]),(0,[z18,z1,z150,z3,z4,z16]),(0,[z0,z1,z2,z3,z4,z1071]),(0,[z17,z509,z1,z2,z3,z4]),(0,[z0,z501,z1,z2,z3,z6])],[(0,[z488,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1072])],[(0,[z0,z1,z2,z3,z1073,z4]),(0,[z108,z0,z1,z189,z4,z6]),(0,[z110,z0,z1,z111,z3,z16])]],
   [[(0,[z95,z282,z39,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1040]),(0,[z0,z1,z2,z3,z4,z57]),(0,[z46,z1,z2,z351,z4,z6]),(0,[z0,z1,z2,z1074,z3,z4]),(0,[z0,z1,z1075,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1076]),(0,[z0,z1077,z1,z2,z3,z4]),(0,[z1078,z0,z1,z2,z3,z4]),(0,[z973,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z299,z354])],[(0,[z0,z1,z2,z3,z4,z1079]),(0,[z0,z1,z2,z3,z4,z1080])],[(0,[z1,z880,z2,z3,z4,z6]),(0,[z17,z1,z2,z3,z739,z4]),(0,[z0,z1,z2,z3,z850,z6]),(0,[z0,z1,z2,z3,z4,z1081]),(0,[z0,z1,z1082,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1083,z6]),(0,[z0,z1,z2,z3,z1084,z6]),(0,[z0,z1,z2,z3,z4,z1085]),(0,[z0,z1086,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z236]),(0,[z0,z1,z2,z201,z4,z16]),(0,[z0,z1,z238,z3,z4,z380])],[(0,[z46,z1,z2,z3,z351,z4]),(0,[z0,z1087,z1,z2,z3,z6]),(0,[z0,z13,z1,z2,z3,z285]),(0,[z0,z982,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1088])],[(0,[z17,z18,z1,z150,z3,z4]),(0,[z1089,z0,z1,z2,z3,z4]),(0,[z0,z1,z117,z2,z3,z354])]],
   [[(0,[z0,z1,z1090,z2,z3,z6]),(0,[z0,z1,z2,z3,z1091,z4]),(0,[z0,z2,z1092,z3,z4,z6]),(0,[z0,z1,z199,z3,z4,z34]),(0,[z156,z0,z1,z2,z293,z4]),(0,[z0,z41,z1,z364,z3,z6]),(0,[z0,z1,z32,z33,z4,z16]),(0,[z0,z807,z2,z3,z4,z6])],[(0,[z0,z1,z2,z1093,z4,z6]),(0,[z0,z1094,z2,z3,z4,z6]),(0,[z165,z0,z1,z2,z3,z121]),(0,[z0,z1,z1095,z2,z3,z4]),(0,[z233,z1,z2,z3,z4,z436])],[(0,[z0,z1096,z1,z2,z3,z4]),(0,[z46,z1,z2,z3,z107,z4]),(0,[z46,z17,z1,z2,z351,z4]),(0,[z0,z1,z324,z2,z4,z16]),(0,[z0,z1,z256,z364,z3,z4]),(0,[z233,z1,z2,z201,z3,z4])],[(0,[z0,z1,z2,z1097,z3,z4])],[(0,[z0,z1,z2,z3,z4,z47]),(0,[z21,z471,z1,z2,z3,z4]),(0,[z0,z1,z763,z2,z4,z6]),(0,[z0,z1,z997,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1098,z4]),(0,[z0,z1,z2,z3,z4,z1099]),(0,[z589,z0,z183,z1,z2,z3]),(0,[z23,z0,z55,z2,z3,z4])],[(0,[z1,z2,z837,z3,z4,z6]),(0,[z0,z1,z1100,z2,z3,z4]),(0,[z0,z1,z83,z2,z3,z16]),(0,[z1004,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1005,z6])],[(0,[z17,z0,z1,z160,z3,z4]),(0,[z0,z1,z2,z1101,z4,z6]),(0,[z1,z837,z100,z3,z4,z6]),(0,[z397,z1,z2,z3,z58,z4]),(0,[z0,z1,z2,z1102,z3,z4]),(0,[z26,z196,z1,z2,z102,z4]),(0,[z17,z0,z1,z2,z3,z299]),(0,[z0,z677,z1,z2,z4,z16]),(0,[z427,z0,z2,z15,z3,z4])]],
   [[(0,[z1103,z0,z282,z1,z2,z4]),(1,[z1,z2,z3,z850,z6]),(0,[z82,z13,z1,z2,z3,z9]),(0,[z21,z1,z2,z3,z4,z209]),(0,[z0,z1,z2,z3,z4,z1104]),(0,[z0,z251,z1,z364,z3,z6])],[(0,[z95,z218,z39,z2,z4,z6]),(0,[z0,z1105,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z129]),(0,[z0,z2,z1010,z3,z4,z6])],[(0,[z95,z13,z39,z2,z3,z4]),(0,[z1103,z0,z1,z2,z3,z4]),(0,[z0,z2,z125,z3,z285,z6]),(0,[z233,z1,z32,z2,z3,z4]),(0,[z1106,z0,z1,z2,z3,z4]),(0,[z0,z901,z1,z2,z4,z16])],[(0,[z0,z1,z2,z1107,z4,z6]),(0,[z0,z1108,z2,z3,z4,z6]),(0,[z278,z0,z457,z2,z3,z4]),(0,[z1109,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1110,z6]),(0,[z0,z1,z2,z3,z4,z354])],[(0,[z18,z1,z837,z3,z4,z6]),(0,[z17,z233,z1,z2,z3,z4]),(0,[z82,z1,z2,z3,z9,z6]),(0,[z17,z11,z1,z2,z3,z4]),(0,[z1111,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1112]),(0,[z233,z1,z2,z3,z4,z65]),(0,[z0,z37,z2,z3,z4,z22]),(0,[z0,z1,z464,z2,z3,z4])],[(0,[z0,z1113,z282,z1,z2,z4]),(0,[z1114,z0,z1,z3,z4,z6]),(0,[z152,z0,z483,z3,z4,z6]),(0,[z196,z1,z2,z102,z4,z6]),(0,[z0,z1,z2,z3,z4,z1115]),(0,[z17,z0,z109,z2,z4,z134]),(0,[z0,z1,z1116,z2,z3,z4]),(0,[z301,z0,z1,z284,z3,z4]),(0,[z0,z2,z801,z3,z4,z22])],[(0,[z0,z1,z160,z3,z4,z6]),(0,[z21,z1,z2,z3,z4,z169]),(0,[z17,z1,z515,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1117]),(0,[z1118,z0,z1,z2,z3,z4]),(0,[z108,z0,z13,z1,z189,z4]),(0,[z0,z860,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1119,z16]),(0,[z0,z733,z1,z2,z3,z38])],[(0,[z0,z1113,z1,z2,z3,z4]),(0,[z0,z1120,z1,z2,z3,z4]),(0,[z0,z153,z2,z3,z4,z22])]],
   [[(0,[z0,z218,z13,z1,z2,z4]),(0,[z0,z1,z1121,z2,z3,z4]),(0,[z0,z1,z1122,z3,z4,z16])],[(0,[z21,z0,z218,z1,z2,z4]),(0,[z56,z0,z1,z3,z4,z16]),(0,[z0,z1123,z2,z3,z4,z6]),(0,[z17,z684,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1124]),(0,[z0,z1,z8,z383,z3,z4]),(0,[z0,z1,z364,z3,z4,z304])],[(0,[z56,z0,z218,z1,z4,z6]),(0,[z0,z1,z2,z1125,z3,z4]),(0,[z17,z1,z2,z3,z4,z69]),(0,[z1126,z0,z1,z2,z3,z4])],[(0,[z0,z210,z13,z1,z2,z3]),(0,[z21,z196,z1,z2,z102,z4]),(0,[z0,z1,z1127,z2,z3,z4]),(0,[z17,z0,z1,z2,z3,z285]),(0,[z1128,z0,z1,z3,z4,z6]),(0,[z1,z2,z3,z4,z436,z16])],[(0,[z1129,z0,z1,z2,z3,z4]),(0,[z21,z0,z333,z1,z2,z3]),(0,[z233,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1130,z4]),(0,[z0,z1,z2,z3,z4,z304]),(0,[z589,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1131]),(0,[z17,z0,z1,z2,z3,z951])],[(0,[z0,z1132,z1,z2,z3,z6]),(0,[z46,z1,z2,z58,z4,z16]),(0,[z1133,z0,z1,z2,z3,z4]),(0,[z0,z53,z478,z2,z125,z4])],[(0,[z488,z0,z1,z160,z3,z4]),(0,[z21,z40,z1,z2,z3,z10]),(0,[z233,z1,z2,z3,z4,z10]),(0,[z21,z78,z1,z2,z3,z4]),(0,[z21,z0,z1,z83,z2,z3]),(0,[z7,z0,z2,z166,z3,z4]),(0,[z506,z0,z1,z3,z4,z6])]],
   [[(0,[z294,z146,z2,z254,z3,z4]),(0,[z26,z0,z1,z2,z293,z4]),(0,[z1134,z1,z2,z3,z4,z6]),(0,[z233,z233,z1,z2,z3,z4])],[(0,[z95,z39,z2,z3,z4,z16]),(0,[z0,z1,z2,z3,z1135,z6]),(0,[z397,z151,z1,z2,z3,z4]),(0,[z0,z12,z2,z3,z65,z16])],[(0,[z0,z1,z2,z3,z4,z1136]),(0,[z1,z2,z3,z4,z1137,z16])],[(0,[z0,z1,z2,z3,z4,z1138]),(0,[z0,z1,z2,z1139,z3,z4]),(0,[z0,z1,z32,z33,z299,z6]),(0,[z0,z1140,z1,z2,z3,z4]),(0,[z0,z13,z1,z364,z3,z4]),(0,[z156,z0,z13,z1,z2,z4])],[(0,[z397,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z1141,z6]),(0,[z0,z1,z2,z3,z4,z1142]),(0,[z1143,z1,z2,z3,z4,z6])],[(0,[z1144,z0,z1,z2,z3,z4]),(0,[z233,z1,z2,z64,z3,z4]),(0,[z233,z1,z399,z2,z3,z4])],[(0,[z0,z333,z282,z1,z2,z6]),(0,[z18,z13,z1,z150,z3,z4]),(0,[z40,z1,z2,z3,z10,z16]),(0,[z21,z82,z1,z2,z3,z9]),(0,[z17,z492,z1,z2,z3,z4]),(0,[z0,z44,z84,z3,z4,z6]),(0,[z233,z1,z189,z2,z3,z4])],[(0,[z1145,z0,z1,z2,z3,z4]),(0,[z233,z1,z2,z100,z3,z4]),(0,[z108,z17,z0,z1,z189,z4]),(0,[z1,z2,z3,z4,z740,z69]),(0,[z606,z0,z1,z284,z3,z4]),(0,[z0,z410,z2,z3,z4,z22]),(0,[z0,z1,z2,z49,z179,z304]),(0,[z0,z13,z901,z1,z2,z4]),(0,[z182,z0,z339,z1,z2,z3])]],
   [[(0,[z0,z1146,z2,z3,z4,z6]),(0,[z0,z1,z2,z93,z3,z4]),(0,[z1147,z0,z1,z2,z3,z4])],[(0,[z21,z56,z0,z1,z3,z4]),(0,[z0,z1,z1148,z3,z4,z6]),(0,[z0,z1,z2,z1149,z3,z4]),(0,[z0,z1,z2,z1150,z4,z6]),(0,[z1151,z0,z1,z2,z3,z4])],[(0,[z0,z1152,z1,z2,z4,z6]),(0,[z0,z1,z2,z1153,z4,z6]),(0,[z233,z44,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1154]),(0,[z506,z0,z1,z49,z179,z6])],[(0,[z1,z2,z3,z4,z169,z366]),(0,[z0,z41,z570,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1155]),(0,[z301,z0,z1,z54,z3,z4])],[(0,[z46,z1,z2,z107,z58,z4]),(0,[z0,z1,z2,z3,z4,z1156]),(0,[z925,z1,z2,z3,z4,z6]),(0,[z712,z1,z2,z3,z4,z16])],[(0,[z0,z1,z1157,z3,z4,z6]),(0,[z0,z1158,z1,z2,z3,z6]),(0,[z0,z1,z189,z867,z4,z6]),(0,[z0,z1,z1159,z3,z4,z6])],[(0,[z858,z1,z2,z3,z4,z16])],[(0,[z0,z1160,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1161,z6]),(0,[z0,z1162,z1,z2,z3,z4]),(0,[z46,z1,z2,z748,z4,z6]),(0,[z40,z345,z1,z2,z3,z6]),(0,[z0,z1,z1163,z3,z4,z6]),(0,[z0,z12,z2,z3,z29,z6]),(0,[z0,z1,z1164,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1165]),(0,[z0,z1,z1166,z3,z4,z6]),(0,[z427,z233,z1,z2,z3,z4]),(0,[z233,z1,z2,z3,z4,z38]),(0,[z0,z733,z1,z2,z3,z6])]],
   [[(0,[z0,z880,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1167]),(0,[z0,z1,z2,z1168,z3,z4]),(0,[z0,z53,z2,z125,z4,z314]),(0,[z0,z1,z2,z556,z4,z16]),(0,[z0,z1169,z1,z2,z3,z4])],[(0,[z0,z1,z1170,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1171]),(0,[z151,z1,z2,z102,z3,z4]),(0,[z0,z13,z1,z2,z4,z373])],[(0,[z17,z0,z1,z117,z2,z3]),(0,[z327,z17,z1,z2,z3,z4]),(0,[z17,z1,z2,z104,z3,z4]),(0,[z21,z0,z44,z84,z3,z4]),(0,[z0,z1,z2,z3,z4,z1172]),(0,[z0,z1,z326,z33,z4,z6]),(0,[z658,z0,z1,z2,z586,z3])],[(0,[z0,z109,z2,z285,z134,z6]),(0,[z1173,z0,z1,z2,z3,z4]),(0,[z1174,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1175,z3,z4]),(0,[z233,z37,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1176])],[(0,[z0,z1,z2,z3,z4,z1177]),(0,[z95,z21,z39,z2,z3,z4]),(0,[z0,z1178,z1,z2,z3,z6]),(0,[z0,z1179,z1,z2,z3,z4]),(0,[z340,z0,z1,z2,z351,z4]),(0,[z233,z1,z2,z3,z351,z4]),(0,[z0,z1,z32,z33,z4,z6]),(0,[z0,z13,z1,z2,z4,z16])],[(0,[z624,z17,z1,z2,z3,z4]),(0,[z0,z1,z2,z1180,z3,z4]),(0,[z0,z41,z370,z2,z3,z6]),(0,[z1181,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1182,z3,z4]),(0,[z82,z1,z2,z3,z850,z6]),(0,[z1183,z0,z1,z2,z3,z4]),(0,[z233,z1,z144,z2,z3,z4]),(0,[z0,z1,z54,z168,z3,z4]),(0,[z0,z1,z2,z3,z4,z1184])]],
   [[(0,[z124,z13,z1,z100,z3,z4]),(0,[z1185,z0,z1,z2,z3,z4]),(0,[z0,z13,z1,z83,z2,z3]),(0,[z0,z1,z2,z3,z4,z1186]),(0,[z1187,z233,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z31,z329])],[(0,[z0,z1,z2,z1188,z4,z6]),(0,[z0,z1,z2,z3,z1189,z4]),(0,[z17,z345,z1,z2,z3,z4]),(0,[z17,z0,z1,z364,z3,z4]),(0,[z0,z186,z13,z1,z2,z4])],[(0,[z0,z1,z2,z3,z1190,z4])],[(0,[z0,z1,z83,z2,z3,z6]),(0,[z0,z1,z415,z3,z99,z6]),(0,[z233,z13,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1191]),(0,[z21,z46,z1,z2,z58,z4]),(0,[z1192,z1,z2,z3,z4,z6]),(0,[z1193,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1194]),(0,[z0,z1,z2,z3,z4,z1195]),(0,[z0,z1,z1196,z2,z3,z4]),(0,[z21,z513,z1,z2,z3,z4])],[(0,[z0,z333,z1,z2,z3,z16]),(0,[z46,z17,z1,z2,z133,z4]),(0,[z0,z1,z2,z3,z1197,z4]),(0,[z0,z1,z2,z3,z4,z20]),(0,[z582,z17,z1,z2,z3,z4]),(0,[z0,z1,z2,z276,z4,z16]),(0,[z301,z233,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1198,z3,z4]),(0,[z0,z1,z2,z3,z4,z1199]),(0,[z40,z13,z1,z2,z3,z10]),(0,[z1200,z0,z1,z2,z3,z4]),(0,[z21,z591,z1,z2,z3,z4]),(0,[z1201,z0,z1,z2,z3,z4]),(0,[z0,z901,z1,z2,z4,z6])]],
   [[(0,[z17,z1,z2,z3,z4,z436]),(0,[z21,z0,z53,z2,z125,z4]),(0,[z272,z152,z0,z64,z3,z4]),(0,[z0,z1,z732,z3,z4,z6]),(0,[z0,z1202,z1,z2,z3,z4])],[(0,[z46,z0,z1,z2,z351,z4]),(0,[z17,z0,z1,z2,z741,z4]),(0,[z315,z17,z1,z2,z3,z4]),(0,[z0,z1,z2,z757,z4,z6]),(0,[z0,z1,z763,z2,z3,z6]),(0,[z0,z1,z1203,z2,z3,z4]),(0,[z233,z1,z2,z3,z4,z174])],[(0,[z0,z1,z160,z384,z3,z4]),(0,[z0,z1,z2,z3,z4,z323]),(0,[z1,z2,z3,z4,z903,z16]),(0,[z0,z339,z1,z2,z586,z3])],[(0,[z151,z0,z1,z2,z351,z4]),(0,[z0,z109,z2,z4,z134,z6]),(0,[z1,z2,z3,z4,z1119,z6]),(0,[z0,z1,z2,z614,z4,z16])],[(0,[z0,z1204,z1,z2,z4,z6]),(0,[z0,z2,z1205,z3,z4,z6]),(0,[z17,z443,z1,z2,z3,z4]),(0,[z0,z1,z1206,z2,z3,z4])],[(0,[z95,z488,z39,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1207]),(0,[z17,z498,z1,z2,z3,z4]),(0,[z0,z1208,z1,z2,z3,z4]),(0,[z0,z1,z364,z3,z179,z6]),(0,[z0,z1,z1122,z3,z4,z6])],[(0,[z294,z146,z2,z3,z4,z6]),(0,[z56,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z1209,z4,z6]),(0,[z1210,z0,z1,z2,z3,z4]),(0,[z1211,z233,z1,z2,z3,z4]),(0,[z0,z733,z1,z2,z3,z31])],[(0,[z0,z1212,z1,z2,z3,z4]),(0,[z17,z1,z2,z3,z105,z4]),(0,[z0,z1213,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z1214,z6]),(0,[z233,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z436,z6]),(0,[z0,z1,z2,z3,z4,z1215]),(0,[z0,z1,z898,z8,z3,z4]),(0,[z375,z233,z1,z2,z3,z4])],[(0,[z0,z333,z1,z160,z3,z6]),(0,[z1216,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z740,z6]),(0,[z0,z724,z64,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z314]),(0,[z0,z1,z2,z701,z4,z16])],[(0,[z0,z1,z1217,z2,z4,z6]),(0,[z26,z0,z1,z2,z308,z4]),(0,[z1218,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1219])],[(0,[z17,z0,z333,z1,z2,z3]),(0,[z46,z1,z2,z58,z4,z6]),(0,[z1220,z0,z1,z2,z3,z4]),(0,[z40,z233,z1,z2,z3,z4]),(0,[z17,z539,z1,z2,z3,z4]),(0,[z1221,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1222,z4,z6]),(0,[z7,z0,z2,z15,z3,z4])],[(0,[z0,z1,z1223,z3,z4,z6]),(0,[z196,z233,z1,z2,z3,z4]),(0,[z17,z0,z12,z2,z3,z65]),(0,[z0,z44,z83,z84,z3,z6]),(0,[z108,z0,z1,z3,z299,z6]),(0,[z0,z302,z2,z3,z4,z16])],[(0,[z95,z880,z2,z3,z4,z6]),(0,[z233,z1,z2,z3,z4,z99])],[(0,[z95,z39,z2,z3,z4,z6]),(0,[z0,z1,z1224,z3,z4,z6]),(0,[z1225,z0,z1,z2,z3,z4]),(0,[z0,z12,z2,z3,z65,z6]),(0,[z0,z1,z111,z696,z3,z6]),(0,[z1226,z1,z2,z3,z4,z6]),(0,[z0,z1,z1227,z2,z3,z6]),(0,[z233,z1,z238,z2,z3,z4])],[(0,[z40,z1,z2,z3,z20,z10]),(0,[z0,z1,z2,z3,z917,z6]),(0,[z1,z2,z3,z4,z1137,z6]),(0,[z0,z792,z1,z2,z3,z16])]],
   [[(0,[z0,z1,z1228,z3,z4,z6]),(0,[z0,z1229,z1,z2,z3,z6]),(0,[z46,z17,z1,z2,z3,z4]),(0,[z660,z0,z12,z2,z3,z6])],[(0,[z0,z1230,z2,z3,z4,z6]),(0,[z0,z1,z1231,z2,z3,z4]),(0,[z206,z0,z1,z2,z3,z535]),(0,[z0,z2,z166,z801,z3,z4]),(0,[z233,z1,z2,z3,z409,z4])],[(0,[z110,z17,z0,z1,z111,z3]),(0,[z343,z0,z410,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z298]),(0,[z0,z1,z1232,z2,z3,z4]),(0,[z0,z1,z798,z3,z4,z16])],[(0,[z1,z2,z102,z4,z202,z6]),(0,[z40,z1,z2,z3,z10,z6]),(0,[z0,z1,z2,z3,z4,z1233]),(0,[z590,z17,z1,z2,z3,z4]),(0,[z0,z1,z2,z1234,z4,z6])],[(0,[z1235,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1236,z3,z4]),(0,[z0,z53,z541,z2,z4,z6]),(0,[z669,z17,z1,z2,z3,z4]),(0,[z0,z1,z2,z644,z4,z16]),(0,[z0,z1,z2,z3,z4,z1237]),(0,[z0,z1,z2,z326,z179,z6]),(0,[z1,z2,z201,z4,z436,z16])],[(0,[z17,z0,z210,z1,z2,z3]),(0,[z233,z146,z1,z2,z3,z4]),(0,[z1238,z0,z1,z2,z3,z4]),(0,[z21,z259,z1,z2,z3,z4]),(0,[z152,z0,z93,z64,z3,z4]),(0,[z0,z1,z1239,z3,z4,z6]),(0,[z1013,z1,z2,z3,z4,z6]),(0,[z0,z1,z1240,z3,z4,z6]),(0,[z0,z228,z1,z2,z4,z16])],[(0,[z0,z282,z1,z2,z4,z16]),(0,[z152,z17,z0,z64,z3,z4]),(0,[z7,z0,z297,z2,z3,z4]),(0,[z0,z109,z2,z757,z4,z6]),(0,[z0,z1,z2,z3,z285,z16]),(0,[z0,z1,z2,z1241,z3,z4]),(0,[z0,z1,z732,z144,z3,z6]),(0,[z0,z302,z2,z49,z3,z6])],[(0,[z1242,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z1243,z6]),(0,[z0,z1,z2,z3,z4,z1244]),(0,[z0,z1245,z1,z2,z3,z4])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 522).take 514) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1036).take 285) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1321)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [522, 514, 285] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 84).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 84).take 79).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 163).take 85).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 248).take 8).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [84, 79, 85, 8] = true :=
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

end PEqualNP.Outside.L_meta_85601

theorem PEqualNP.Outside.L_meta_85601 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241312 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85601.solve