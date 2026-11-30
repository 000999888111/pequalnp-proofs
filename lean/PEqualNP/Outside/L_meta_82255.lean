import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82255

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
  Nat.testBit (3941132968 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000437056b70dbe1#64 ++ 0x00010dc15adc36f8#64 ++ 0xe73c7f0ffff1ffe3#64 ++ 0x79cf1fc3fffc7ff8#64 : BitVec 256),
   (0x02518b7318b6386c#64 ++ 0x809462dcc62d8e1b#64 ++ 0xbfd38ff318fe38ff#64 ++ 0xaff4e3fcc63f8e3f#64 : BitVec 256),
   (0x41a2d1bc1d1bc0b4#64 ++ 0x5068b46f0746f02d#64 ++ 0x3fe3f1fc1f1fc0fd#64 ++ 0xcff8fc7f07c7f03f#64 : BitVec 256),
   (0xc6f801dfa01f6d00#64 ++ 0x31be0077e807db40#64 ++ 0xd6fc01ffe01fff01#64 ++ 0xf5bf007ff807ffc0#64 : BitVec 256),
   (0x2dff7e00000db6d8#64 ++ 0x0b7fdf8000036db6#64 ++ 0x1dfffe00001ffffe#64 ++ 0x077fff800007ffff#64 : BitVec 256),
   (0x1dffecead6c00000#64 ++ 0x077ffb3ab5b00000#64 ++ 0xe7ffffffffe00003#64 ++ 0xf9fffffffff80000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0004260162601b41 0x00010980589806d0 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z1 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z2 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z3 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z4 : W := mkw 0x41a2c0b8140b0014 0x5068b02e0502c005 0x18c380f0000e001c 0x8630e03c00038007

def z5 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z6 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z7 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z8 : W := mkw 0x01a2c1b81c120024 0x0068b06e07048009 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z9 : W := mkw 0x100080ead6c00000 0x0400203ab5b00000 0xe20001ffffe00001 0xf880007ffff80000

def z10 : W := mkw 0x3dfffeead6cdb6d8 0x0f7fffbab5b36db6 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0xc6f811dfa91feda0 0x31be0477ea47fb68 0xf7fc71ffff1fffe1 0xfdff1c7fffc7fff8

def z12 : W := mkw 0x000436004b6092e1 0x00010d8012d824b8 0x21007e001fe000e2 0x08401f8007f80038

def z13 : W := mkw 0x04f800ca80000000 0x013e0032a0000000 0xc6fc01ffe0000001 0xf1bf007ff8000000

def z14 : W := mkw 0xc7fad1fe9d1fe4b4 0x71feb47fa747f92d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z15 : W := mkw 0x0051897218920024 0x0014625c86248009 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z16 : W := mkw 0x5dfffdfedfdbc0b4 0x577fff7fb7f6f02d 0xffffffffffffc0ff 0xfffffffffffff03f

def z17 : W := mkw 0x6dae748c0509c690 0x5b6b9d23014271a4 0x002c700c0701c700 0x400b1c0301c071c0

def z18 : W := mkw 0x0004270562705b41 0x000109c1589c16d0 0xc63c0f0fe0f1ff03 0x718f03c3f83c7fc0

def z19 : W := mkw 0x0000000000000000 0x0000000000000000 0xc63c010fe0000001 0x718f0043f8000000

def z20 : W := mkw 0x000013052930dbe1 0x000004c14a4c36f8 0x000000000011ffe0 0x0000000000047ff8

def z21 : W := mkw 0x0000813018120024 0x0000204c06048009 0x3fc381f0181e00fd 0x8ff0e07c0607803f

def z22 : W := mkw 0x02510a4300a43848 0x80944290c0290e12 0x80100e0300e03802 0x20040380c0380e00

def z23 : W := mkw 0xc6f800dea00f6500 0x31be0037a803d940 0x50ec00fce00fc700 0xd43b003f3803f1c0

def z24 : W := mkw 0x20001200000db6d8 0x0800048000036db6 0x18000000001ffffc 0x060000000007ffff

def z25 : W := mkw 0x1c5d2c42c2c00000 0x07174b10b0b00000 0xc01c0e03e0e00002 0x30070380f8380000

def z26 : W := mkw 0x02510b5300b63848 0x809442d4c02d8e12 0x96d00ff300fe3803 0xa5b403fcc03f8e00

def z27 : W := mkw 0x19a7eca856c00000 0x0669fb2a15b00000 0x27e3fffc1fe00003 0xc9f8ffff07f80000

def z28 : W := mkw 0x020013152936fbed 0x808004c54a4dbefb 0x18000000001ffffc 0x060000000007ffff

def z29 : W := mkw 0x0255bf777bf6fbed 0x80956fdddefdbefb 0xffffffffffffffff 0xffffffffffffffff

def z30 : W := mkw 0x0051886210800000 0x0014621884200000 0x00c380f000000000 0x8030e03c00000000

def z31 : W := mkw 0x1dffecea94800000 0x077ffb3aa5200000 0x05fffef000000002 0x817fffbc00000000

def z32 : W := mkw 0x41f3dbbc1d1ff0fc 0x507cf6ef0747fc3f 0x3ff3fffc1f1ff8ff 0xcffcffff07c7fe3f

def z33 : W := mkw 0x00a0008800000000 0x0028002200000000 0x06e001fc00000001 0xc1b8007f00000000

def z34 : W := mkw 0x2e5daf7318b63e6c 0x8b976bdcc62d8f9b 0xbfdf8ff318fe3fff 0xaff7e3fcc63f8fff

def z35 : W := mkw 0x1dfbc8ea94800000 0x077ef23aa5200000 0x00c380f000000000 0x8030e03c00000000

def z36 : W := mkw 0x0000010520104900 0x0000004148041240 0xc63c010fe011ff01 0x718f0043f8047fc0

def z37 : W := mkw 0x000001056b704921 0x000000415adc1248 0xe200010fffe00001 0x78800043fff80000

def z38 : W := mkw 0x2dff7f056b7dfff9 0x0b7fdfc15adf7ffe 0xffffff0fffffffff 0x7fffffc3ffffffff

def z39 : W := mkw 0x40001315293bdbf5 0x500004c54a4ef6fd 0x18000000001ffffc 0x060000000007ffff

def z40 : W := mkw 0x1dae6488c6400000 0x076b992231900000 0x402c700ce7000000 0x500b1c0339c00000

def z41 : W := mkw 0x41a2508c0509c090 0x5068942301427024 0x0020700c0701c000 0x40081c0301c07000

def z42 : W := mkw 0x1906640046400000 0x0641990011900000 0x0000700007000000 0x00001c0001c00000

def z43 : W := mkw 0xc000008ca0004100 0x3000002328001040 0x4000000ce0000000 0x5000000338000000

def z44 : W := mkw 0xc2000115201f6d00 0x308000454807db40 0x10000000001fff00 0x040000000007ffc0

def z45 : W := mkw 0xdfffedfff6df6d00 0x37fffb7ffdb7db40 0xf7ffffffffffff03 0xfdffffffffffffc0

def z46 : W := mkw 0x04f80000000d2400 0x013e000000034900 0x14fc0000001fff00 0x053f00000007ffc0

def z47 : W := mkw 0xefff7fdfa01fffd8 0x3bffdff7e807fff6 0xdfffffffe01fffff 0xf7fffffff807ffff

def z48 : W := mkw 0x41a2508c0509c090 0x5068942301427024 0x1de3f00c071fc0fc 0x4778fc0301c7f03f

def z49 : W := mkw 0x3907fe2056c092d8 0x0e41ff8815b024b6 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z50 : W := mkw 0x43f3d9fe1d9fe0bc 0xd0fcf67f8767f82f 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z51 : W := mkw 0x41a6f7bd7f7bdbf5 0x5069bdef5fdef6fd 0xffffffffffffffff 0xffffffffffffffff

def z52 : W := mkw 0x0106f6205f6092f5 0x4041bd8817d824bd 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z53 : W := mkw 0x1dffeeead6c43048 0x077ffbbab5b10c12 0xfffffffffffe38ff 0xffffffffffff8e3f

def z54 : W := mkw 0x00018a2018a0106c 0x800062880628041b 0x29038e0018e000fe 0x0a40e3800638003f

def z55 : W := mkw 0xc6f98bffb8bf7d6c 0xb1be62ffee2fdf5b 0xffff8ffff8ffffff 0xffffe3fffe3fffff

def z56 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x222071fc1f01c001 0xc8881c7f07c07000

def z57 : W := mkw 0x100080ea94800000 0x0400203aa5200000 0x000000f000000000 0x8000003c00000000

def z58 : W := mkw 0x0000000000000000 0x0000000000000000 0x043c00000011ff00 0x010f000000047fc0

def z59 : W := mkw 0xc6fc27dfe27f7f41 0x31bf09f7f89fdfd0 0xd6fc0fffe0ffff03 0xf5bf03fff83fffc0

def z60 : W := mkw 0x000435056350cb81 0x00010d4158d432e0 0xc63c710fe711ff01 0x718f1c43f9c47fc0

def z61 : W := mkw 0x40001114091bc0b4 0x500004450246f02d 0x18000000001fc0fc 0x060000000007f03f

def z62 : W := mkw 0x0dff6e0000043048 0x037fdb8000010c12 0x1dfffe00001e38fe 0x077fff8000078e3f

def z63 : W := mkw 0x6fffffff1dbffefc 0xdbffffffc76fffbf 0xbfffffff1fffffff 0xefffffffc7ffffff

def z64 : W := mkw 0x0004250562504900 0x0001094158941240 0xe73c7f0ffff1ff03 0x79cf1fc3fffc7fc0

def z65 : W := mkw 0x04fc37056b7dffe1 0x013f0dc15adf7ff8 0xf7fc7f0fffffffe3 0x7dff1fc3fffffff8

def z66 : W := mkw 0x1d5fec62d6c00000 0x0757fb18b5b00000 0xe11ffe03ffe00002 0x3847ff80fff80000

def z67 : W := mkw 0xc6f800da800f2400 0x31be0036a003c900 0x10c000f0000e0000 0x8430003c00038000

def z68 : W := mkw 0x000011040910c0a0 0x0000044102443028 0x2720710c1f11c0e1 0x49c81c4307c47038

def z69 : W := mkw 0x42001315093ff8fc 0xd08004c5424ffe3f 0x18000000001ff8fc 0x060000000007fe3f

def z70 : W := mkw 0x0251897318b20824 0x8094625cc62c8209 0xa7d38ff318e00003 0xa9f4e3fcc6380000

def z71 : W := mkw 0x2c5d2e0000043648 0x0b174b8000010d92 0x001c0e0000003f02 0x0007038000000fc0

def z72 : W := mkw 0x6dffffbc1d1ff6fc 0x5b7fffef0747fdbf 0x3ffffffc1f1fffff 0xcfffffff07c7ffff

def z73 : W := mkw 0xc7fac0fa940f2414 0x71feb03ea503c905 0x18c380f0000e001c 0x8630e03c00038007

def z74 : W := mkw 0x0250015720166900 0x00940055c8059a40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z75 : W := mkw 0x1907fe205fe092e1 0x0641ff8817f824b8 0x2103fe001fe000e2 0x0840ff8007f80038

def z76 : W := mkw 0x1dffffeffff0dbe1 0x077ffffbfffc36f8 0xe7fffffffff1ffe3 0xf9fffffffffc7ff8

def z77 : W := mkw 0x2dff7eca800db6d8 0x0b7fdfb2a0036db6 0xdfffffffe01fffff 0xf7fffffff807ffff

def z78 : W := mkw 0x86f80043a00d2d00 0x21be0010e8034b40 0xd4fc0003e01fff00 0x353f0000f807ffc0

def z79 : W := mkw 0x2dfb4800000d2418 0x0b7ed20000034906 0x18c38000000e001c 0x0630e00000038007

def z80 : W := mkw 0x04f800ca800d2400 0x013e0032a0034900 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z81 : W := mkw 0x02518a6310a43848 0x80946298c4290e12 0xa7d38ff318e03803 0xa9f4e3fcc6380e00

def z82 : W := mkw 0x0004240042400000 0x0001090010900000 0x402c700ce7000000 0x500b1c0339c00000

def z83 : W := mkw 0x000434046340c381 0x00010d0118d030e0 0x402c700ce701c700 0x500b1c0339c071c0

def z84 : W := mkw 0x025188721086200c 0x8094621c84218803 0x18c380f0000e001c 0x8630e03c00038007

def z85 : W := mkw 0x3dff7e88c64db6d8 0x0f7fdfa231936db6 0x5dfffe0ce71ffffe 0x577fff8339c7ffff

def z86 : W := mkw 0x3dfbc8ea948d2418 0x0f7ef23aa5234906 0x18c380f0000e001c 0x8630e03c00038007

def z87 : W := mkw 0xc2518bffb8b6796c 0xb09462ffee2d9e5b 0xffd38ffff8fe38ff 0xfff4e3fffe3f8e3f

def z88 : W := mkw 0x0000833118321864 0x000020cc460c8619 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z89 : W := mkw 0x00010a0000a01048 0x8000428000280412 0x00000e0000e00002 0x0000038000380000

def z90 : W := mkw 0x0250015300162800 0x00940054c0058a00 0x96d001f3001e3801 0xa5b4007cc0078e00

def z91 : W := mkw 0xc4a8008ca0094500 0x312a002328025140 0x402c000ce001c700 0x500b0003380071c0

def z92 : W := mkw 0xe2001315201fffd8 0x388004c54807fff6 0x18000000001ffffc 0x060000000007ffff

def z93 : W := mkw 0x2dff7f01083dbef8 0x0b7fdfc0420f6fbe 0xbfffff0318ffffff 0x2fffffc0c63fffff

def z94 : W := mkw 0x2dff7e00424db6d8 0x0b7fdf8010936db6 0xffffff0fffffffff 0x7fffffc3ffffffff

def z95 : W := mkw 0xc6f800da800f2400 0x31be0036a003c900 0xd6fc01ffe00e0001 0xf5bf007ff8038000

def z96 : W := mkw 0x020003110836386c 0x808000c4420d8e1b 0x18000000001e38fc 0x0600000000078e3f

def z97 : W := mkw 0x0005bf257bf0dbed 0x80016fc95efc36fb 0xef3fff0ffff1ffff 0x7bcfffc3fffc7fff

def z98 : W := mkw 0x28052e0000001248 0x0a014b8000000492 0x00000e0000000002 0x0000038000000000

def z99 : W := mkw 0x400010040109c090 0x5000040100427024 0x000000000001c000 0x0000000000007000

def z100 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x003c7e000001ff02 0x000f1f8000007fc0

def z101 : W := mkw 0x00043600424092c0 0x00010d80109024b0 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z102 : W := mkw 0x01a2d0a814098090 0x0068b42a05026024 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z103 : W := mkw 0x12518bfbdef6386c 0x849462fef7bd8e1b 0xffd38ffffffe38ff 0xfff4e3ffffff8e3f

def z104 : W := mkw 0x00a0000000090000 0x0028000000024000 0x14e00000001fc000 0x053800000007f000

def z105 : W := mkw 0x41a2d3bd3d3bdbf5 0x5068b4ef4f4ef6fd 0x3fe3f1fc1f1ffffd 0xcff8fc7f07c7ffff

def z106 : W := mkw 0xc6a801dfa01b4d00 0x31aa0077e806d340 0xc22c01ffe001c701 0xf08b007ff80071c0

def z107 : W := mkw 0x0000802018000024 0x0000200806000009 0x29038000180000fc 0x0a40e0000600003f

def z108 : W := mkw 0xddffeceef6c94500 0x377ffb3bbdb25140 0xe7ffffffffe1c703 0xf9fffffffff871c0

def z109 : W := mkw 0xe6f813dfa01fffd8 0x39be04f7e807fff6 0xdefc01ffe01ffffd 0xf7bf007ff807ffff

def z110 : W := mkw 0x29077f056b70dbf9 0x0a41dfc15adc36fe 0xef3fff0ffff1ffff 0x7bcfffc3fffc7fff

def z111 : W := mkw 0x0005be205be092ed 0x80016f8816f824bb 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z112 : W := mkw 0x0004240042400000 0x0001090010900000 0xe73c7f0fffe00003 0x79cf1fc3fff80000

def z113 : W := mkw 0x0051886210800000 0x0014621884200000 0xa7d38ff318e00003 0xa9f4e3fcc6380000

def z114 : W := mkw 0x0102d1301d1280b4 0x4040b44c0744a02d 0x3fc3f1f01f1e00fd 0x8ff0fc7c07c7803f

def z115 : W := mkw 0x40a0019c001b4000 0x102800670006d000 0x16e001fc001fc001 0xc5b8007f0007f000

def z116 : W := mkw 0x1e5daf73daf6386c 0x87976bdcf6bd8e1b 0xffdf8ff3f8fe38ff 0xbff7e3fcfe3f8e3f

def z117 : W := mkw 0x1907ec2056c00000 0x0641fb0815b00000 0x2103fe001fe00002 0x0840ff8007f80000

def z118 : W := mkw 0xedae748ca009c790 0x3b6b9d23280271e4 0x402c700ce001c700 0x500b1c03380071c0

def z119 : W := mkw 0x1dfffeead6c092c0 0x077fffbab5b024b0 0xe7fffffffff1ffe3 0xf9fffffffffc7ff8

def z120 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0x40eff0fce7000000 0xd03bfc3f39c00000

def z121 : W := mkw 0x2dfb5a00000db6d8 0x0b7ed68000036db6 0x18c38000001ffffc 0x0630e0000007ffff

def z122 : W := mkw 0x0102d0201d0080b4 0x4040b4080740202d 0x2903f0001f0000fc 0x0a40fc0007c0003f

def z123 : W := mkw 0x04f988ea90800000 0x013e623aa4200000 0xe7ff8ffff8e00003 0xf9ffe3fffe380000

def z124 : W := mkw 0x0000000042400000 0x0000000010900000 0xe200010fffe00001 0x78800043fff80000

def z125 : W := mkw 0x00510a0000043048 0x0014428000010c12 0x1dd38e00001e38fe 0x0774e38000078e3f

def z126 : W := mkw 0x200437056b7dfff9 0x08010dc15adf7ffe 0xff3c7f0fffffffff 0x7fcf1fc3ffffffff

def z127 : W := mkw 0x5dffedfed6db4000 0x177ffb7fb5b6d000 0xf7ffffffffffc003 0xfdfffffffffff000

def z128 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xc0df8ef3e0e00002 0xb037e3bcf8380000

def z129 : W := mkw 0x0458004280000000 0x01160010a0000000 0xc01c0003e0000000 0x30070000f8000000

def z130 : W := mkw 0x02518a6318a4386c 0x80946298c6290e1b 0xa9138e0318e038fe 0x2a44e380c6380e3f

def z131 : W := mkw 0x00018b3018b2106c 0x800062cc062c841b 0x3fc38ff018fe00ff 0x8ff0e3fc063f803f

def z132 : W := mkw 0x86580043a0042d00 0x21960010e8010b40 0xc01c0003e0003f00 0x30070000f8000fc0

def z133 : W := mkw 0x41a2d1bd7f7bc9b5 0x5068b46f5fdef26d 0xffe3f1ffffffc0fd 0xfff8fc7ffffff03f

def z134 : W := mkw 0xc6f800cfa00d6d00 0x31be0033e8035b40 0xc03c000fe001ff00 0x700f0003f8007fc0

def z135 : W := mkw 0xfffffffff6dfffd8 0x3ffffffffdb7fff6 0xffffffffffffffff 0xffffffffffffffff

def z136 : W := mkw 0xc7fad1ffbd1fedb4 0x71feb47fef47fb6d 0xfffff1ffff1ffffd 0xfffffc7fffc7ffff

def z137 : W := mkw 0x00043600000092c0 0x00010d80000024b0 0x053c7e000011ffe2 0x014f1f8000047ff8

def z138 : W := mkw 0x0200817318b20824 0x8080205cc62c8209 0xa20001f318e00001 0xa880007cc6380000

def z139 : W := mkw 0x03f3cbfb1cb6386c 0x80fcf2fec72d8e1b 0xbff3ffff1ffe38ff 0xeffcffffc7ff8e3f

def z140 : W := mkw 0x01a2c0a814000000 0x0068b02a05000000 0x27e3f1fc1f000001 0xc9f8fc7f07c00000

def z141 : W := mkw 0x43f3dbff1dbff8fc 0xd0fcf6ffc76ffe3f 0xbff3ffff1ffff8ff 0xeffcffffc7fffe3f

def z142 : W := mkw 0x2c5d3f056b74ffe9 0x0b174fc15add3ffa 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z143 : W := mkw 0x29077e00000092d8 0x0a41df80000024b6 0x0903fe00000000fe 0x0240ff800000003f

def z144 : W := mkw 0x1dfbc8ea94800000 0x077ef23aa5200000 0x27e3f1fc1f000001 0xc9f8fc7f07c00000

def z145 : W := mkw 0x29577e000004b2d8 0x0a55df8000012cb6 0x1dd3fe00001e38fe 0x0774ff8000078e3f

def z146 : W := mkw 0x000437052930dbe1 0x00010dc14a4c36f8 0x053c7e000011ffe2 0x014f1f8000047ff8

def z147 : W := mkw 0x01f35a00000db0d8 0x007cd68000036c36 0x1df3fe00001ff8fe 0x077cff800007fe3f

def z148 : W := mkw 0x020083311836386c 0x808020cc460d8e1b 0x3fc381f0181e38fd 0x8ff0e07c06078e3f

def z149 : W := mkw 0x1dfbc8ea94800000 0x077ef23aa5200000 0xa7d38ff318e00003 0xa9f4e3fcc6380000

def z150 : W := mkw 0x000091341912c0a4 0x0000244d0644b029 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z151 : W := mkw 0x3dfffeea948db6d8 0x0f7fffbaa5236db6 0x1dfffef0001ffffe 0x877fffbc0007ffff

def z152 : W := mkw 0x00518a6210843048 0x0014629884210c12 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z153 : W := mkw 0xefff7f15201fffd8 0x3bffdfc54807fff6 0x1dfffe00001ffffe 0x077fff800007ffff

def z154 : W := mkw 0x2dfffe201d0db6fc 0x4b7fff8807436dbf 0x3dfffe001f1ffffe 0x0f7fff8007c7ffff

def z155 : W := mkw 0x9fffecebf6c42d00 0x27fffb3afdb10b40 0xe7ffffffffe03f03 0xf9fffffffff80fc0

def z156 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x19c3fe00000e00fe 0x0670ff800003803f

def z157 : W := mkw 0x2dae7600000db6d8 0x0b6b9d8000036db6 0x182c7000001ffffc 0x060b1c000007ffff

def z158 : W := mkw 0x02552e4362e43b49 0x80954b90d8b90ed2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z159 : W := mkw 0x100081effff04921 0x0400207bfffc1248 0xe20001ffffe00001 0xf880007ffff80000

def z160 : W := mkw 0x40a0119c091bc0a0 0x102804670246f028 0x37e071fc1f1fc0e1 0xcdf81c7f07c7f038

def z161 : W := mkw 0x0200015300120800 0x00800054c0048200 0x820001f300000001 0xa080007cc0000000

def z162 : W := mkw 0x400091bc1d1bc0b4 0x5000246f0746f02d 0x3a0001fc1f1fc0fd 0xce80007f07c7f03f

def z163 : W := mkw 0xc7fa51dfa01fed90 0x31fe9477e807fb64 0xdffff1ffe01ffffd 0xf7fffc7ff807ffff

def z164 : W := mkw 0xeefd2fdfa01f7f48 0x3bbf4bf7e807dfd2 0xd6fc0fffe01fff03 0xf5bf03fff807ffc0

def z165 : W := mkw 0x1daee4a8d6400000 0x076bb92a35900000 0x67eff1fcff000001 0xd9fbfc7f3fc00000

def z166 : W := mkw 0x3dae7488c6498690 0x0f6b9d22319261a4 0x402c700ce701c700 0x500b1c0339c071c0

def z167 : W := mkw 0x01a2500000098090 0x0068940000026024 0x1de3f000001fc0fc 0x0778fc000007f03f

def z168 : W := mkw 0xc20001dfa0124900 0x30800077e8049240 0xc20001ffe0000001 0xf080007ff8000000

def z169 : W := mkw 0x0050000000042000 0x0014000000010800 0x14d00000001e3800 0x0534000000078e00

def z170 : W := mkw 0x29077e00000db6d8 0x0a41df8000036db6 0x1903fe00001ffffe 0x0640ff800007ffff

def z171 : W := mkw 0x2903480000000018 0x0a40d20000000006 0x080380000000001c 0x0200e00000000007

def z172 : W := mkw 0x000013052930dbe1 0x000004c14a4c36f8 0xa7100f0318f1ffe3 0x29c403c0c63c7ff8

def z173 : W := mkw 0x500081fedfd24024 0x5400207fb7f49009 0xe20001ffffe00001 0xf880007ffff80000

def z174 : W := mkw 0xdefd2ddfe2df6d00 0x37bf4b77f8b7db40 0xd6fc0fffe0ffff03 0xf5bf03fff83fffc0

def z175 : W := mkw 0x400437156b7bdbf5 0x50010dc55adef6fd 0xff3c7f0fffffffff 0x7fcf1fc3ffffffff

def z176 : W := mkw 0x025437576b76fbe1 0x00950dd5daddbef8 0xf7fc7fffffffffe3 0xfdff1ffffffffff8

def z177 : W := mkw 0x400081bc1d124024 0x5000206f07449009 0x220001fc1f000001 0xc880007f07c00000

def z178 : W := mkw 0xc2001115291fedb4 0x708004454a47fb6d 0x18000000001ffffc 0x060000000007ffff

def z179 : W := mkw 0x41a2d0bc150bc094 0x5068b42f0542f025 0x18e3f0fc070fc01c 0xc638fc3f01c3f007

def z180 : W := mkw 0x0000020008201060 0x0000008002080418 0x21000e0018e000e2 0x0840038006380038

def z181 : W := mkw 0x2fffff7318bfbefc 0x8bffffdcc62fefbf 0xbffffff318ffffff 0xaffffffcc63fffff

def z182 : W := mkw 0x420081ff1db24824 0xd080207fc76c9209 0xa20001ff1fe00001 0xe880007fc7f80000

def z183 : W := mkw 0x40a0119c091bc0b4 0x502804670246f02d 0x1ee001fc001fc0fd 0xc7b8007f0007f03f

def z184 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0xe3007f0fffe000e3 0x78c01fc3fff80038

def z185 : W := mkw 0xc20081ffbd124924 0x7080207fef449249 0xe20001ffff000001 0xf880007fffc00000

def z186 : W := mkw 0xc2001315293fffe1 0x308004c54a4ffff8 0x10000000001fffe0 0x040000000007fff8

def z187 : W := mkw 0xc7fbdbffbdbffdfc 0xf1fef6ffef6fff7f 0xffffffffffffffff 0xffffffffffffffff

def z188 : W := mkw 0x0fffef7318b6386c 0x83fffbdcc62d8e1b 0xbffffff318fe38ff 0xaffffffcc63f8e3f

def z189 : W := mkw 0x20001200000092d8 0x08000480000024b6 0x08000000000000fc 0x020000000000003f

def z190 : W := mkw 0x1dffec2056c00000 0x077ffb0815b00000 0x25fffe001fe00002 0x097fff8007f80000

def z191 : W := mkw 0x00553e000004b2c8 0x00154f8000012cb2 0x1dfffe00001ffffe 0x077fff800007ffff

def z192 : W := mkw 0x00510b0108343868 0x001442c0420d0e1a 0xbfd38f0318fe38ff 0x2ff4e3c0c63f8e3f

def z193 : W := mkw 0xc6fc37dfeb7fffe1 0x31bf0df7fadffff8 0xf7fc7fffffffffe3 0xfdff1ffffffffff8

def z194 : W := mkw 0x1907ee205ee0106c 0x8641fb8817b8041b 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z195 : W := mkw 0x2dae740000098690 0x0b6b9d00000261a4 0x002c70000001c700 0x000b1c00000071c0

def z196 : W := mkw 0x86598b73b8b63d6c 0xa19662dcee2d8f5b 0xffdf8ff3f8fe3fff 0xbff7e3fcfe3f8fff

def z197 : W := mkw 0xc6fdbffffbffffed 0xb1bf6ffffefffffb 0xffffffffffffffff 0xffffffffffffffff

def z198 : W := mkw 0x41a2408804090010 0x5068902201024004 0x0000000000000000 0x0000000000000000

def z199 : W := mkw 0x1dfbc8ead6c00000 0x077ef23ab5b00000 0xe2c381ffffe00001 0xf8b0e07ffff80000

def z200 : W := mkw 0x61a2d3bc1d1ff6fc 0x5868b4ef0747fdbf 0x3fe3f1fc1f1ffffd 0xcff8fc7f07c7ffff

def z201 : W := mkw 0x1907ff257ff0dbe1 0x0641ffc95ffc36f8 0xe73fff0ffff1ffe3 0x79cfffc3fffc7ff8

def z202 : W := mkw 0x1000802056c00000 0x0400200815b00000 0x200000001fe00000 0x0800000007f80000

def z203 : W := mkw 0x00000000000d2400 0x0000000000034900 0x10000000001fff00 0x040000000007ffc0

def z204 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0x21007e001ff1ffe2 0x08401f8007fc7ff8

def z205 : W := mkw 0x00001000090080a0 0x0000040002402028 0x210070001f0000e0 0x08401c0007c00038

def z206 : W := mkw 0x01a67600000992d0 0x00699d80000264b4 0x1dfffe00001ffffe 0x077fff800007ffff

def z207 : W := mkw 0x1dffeeebf6e01b41 0x077ffbbafdb806d0 0xe7ffffffffe03f03 0xf9fffffffff80fc0

def z208 : W := mkw 0x5dffecfad6cb0014 0x577ffb3eb5b2c005 0xffffffffffee001f 0xfffffffffffb8007

def z209 : W := mkw 0x04fc3600000db6c0 0x013f0d8000036db0 0x15fc7e00001fffe2 0x057f1f800007fff8

def z210 : W := mkw 0x1dfbc8ea94800000 0x077ef23aa5200000 0xc6ff81ffe0000001 0xf1bfe07ff8000000

def z211 : W := mkw 0x18052c0042c00000 0x06014b0010b00000 0x00000e0000e00002 0x0000038000380000

def z212 : W := mkw 0x1dff6c42c2c00000 0x077fdb10b0b00000 0xc5fffe03e0e00002 0x317fff80f8380000

def z213 : W := mkw 0xcfff6ddfa01f6d00 0x33ffdb77e807db40 0xd7ffffffe01fff03 0xf5fffffff807ffc0

def z214 : W := mkw 0x0102d1241d10c0b4 0x4040b4490744302d 0x2f23f10c1f11c0fd 0x4bc8fc4307c4703f

def z215 : W := mkw 0x0004360162609bc1 0x00010d80589826f0 0xc53c7e03e0f1ffe2 0x314f1f80f83c7ff8

def z216 : W := mkw 0x42519b7719bff8fc 0xd09466ddc66ffe3f 0xbfd38ff318fff8ff 0xaff4e3fcc63ffe3f

def z217 : W := mkw 0x1004a4ead6c00000 0x0401293ab5b00000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z218 : W := mkw 0x2dff6e00000d3658 0x0b7fdb8000034d96 0x18df8e00000e3f1e 0x0637e38000038fc7

def z219 : W := mkw 0xc6f988fa908f240c 0xb1be623ea423c903 0x18c380f0000e001c 0x8630e03c00038007

def z220 : W := mkw 0x0dff7f056b70dbe1 0x037fdfc15adc36f8 0xe7ffff0ffff1ffe3 0x79ffffc3fffc7ff8

def z221 : W := mkw 0x0000030108301860 0x000000c0420c0618 0xa7100f0318f038e3 0x29c403c0c63c0e38

def z222 : W := mkw 0x0250005200062000 0x0094001480018800 0x10c000f0000e0000 0x8430003c00038000

def z223 : W := mkw 0x1ffbcbfb9cb6386c 0x87fef2fee72d8e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z224 : W := mkw 0x04f80105201d6d00 0x013e004148075b40 0xd6fc010fe01fff01 0x75bf0043f807ffc0

def z225 : W := mkw 0x1e5d2e43c2e43848 0x87974b90f0b90e12 0xc01c0e03e0e03802 0x30070380f8380e00

def z226 : W := mkw 0x000436056360dbc1 0x00010d8158d836f0 0xc03c7e0fe7e1ff02 0x700f1f83f9f87fc0

def z227 : W := mkw 0x1dfe64cac6400000 0x077f9932b1900000 0xc6fc71ffe7000001 0xf1bf1c7ff9c00000

def z228 : W := mkw 0x000011056b70c9a1 0x000004415adc3268 0xe720710ffff1c0e1 0x79c81c43fffc7038

def z229 : W := mkw 0x02519b7739b6fbed 0x809466ddce6dbefb 0xbfd38ff318ffffff 0xaff4e3fcc63fffff

def z230 : W := mkw 0x1fffeffbdef6386c 0x87fffbfef7bd8e1b 0xfffffffffffe38ff 0xffffffffffff8e3f

def z231 : W := mkw 0x22001311083fbefc 0x888004c4420fefbf 0x18000000001ffffc 0x060000000007ffff

def z232 : W := mkw 0x4004b7bd7f72dbe5 0x50012def5fdcb6f9 0xe73c7ffffff1ffe3 0xf9cf1ffffffc7ff8

def z233 : W := mkw 0x0102500005008090 0x4040940001402024 0x0000700007000000 0x00001c0001c00000

def z234 : W := mkw 0x41a3dbbc1dbbd0fc 0xd068f6ef076ef43f 0x3fe3fffc1fffc0ff 0xcff8ffff07fff03f

def z235 : W := mkw 0x04f8000000000000 0x013e000000000000 0x04fc000000000000 0x013f000000000000

def z236 : W := mkw 0x025003530836386c 0x809400d4c20d8e1b 0x9ed001f3001e38fd 0xa7b4007cc0078e3f

def z237 : W := mkw 0x01a6e4a856400000 0x0069b92a15900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z238 : W := mkw 0x2c0c240000000600 0x0b03090000000180 0x000c000000000700 0x00030000000001c0

def z239 : W := mkw 0x0000010520104900 0x0000004148041240 0xc200010fe0000001 0x70800043f8000000

def z240 : W := mkw 0xc20001dfeb724921 0x30800077fadc9248 0xe20001ffffe00001 0xf880007ffff80000

def z241 : W := mkw 0x41a6f7bc5f7bd2f5 0x5069bdef17def4bd 0x3fe3fffc1fffc0ff 0xcff8ffff07fff03f

def z242 : W := mkw 0x000436046340d3c1 0x00010d8118d034f0 0x453c7e0ce711ffe2 0x514f1f8339c47ff8

def z243 : W := mkw 0x1957ec6256c00000 0x0655fb1895b00000 0xa7d3fff31fe00003 0xa9f4fffcc7f80000

def z244 : W := mkw 0x1907ecead6c00000 0x0641fb3ab5b00000 0xe303ffffffe00003 0xf8c0fffffff80000

def z245 : W := mkw 0x0251897318b6282c 0x8094625cc62d8a0b 0xbac381f318ee001d 0xaeb0e07cc63b8007

def z246 : W := mkw 0x1c5dacead6c00000 0x07176b3ab5b00000 0xe21c0fffffe00003 0xf88703fffff80000

def z247 : W := mkw 0x41a2d1bd3d1bc9b4 0x5068b46f4f46f26d 0xfffff1ffff1ffffd 0xfffffc7fffc7ffff

def z248 : W := mkw 0x1dfffdeedfd0c0a0 0x077fff7bb7f43028 0xe7fffffffff1c0e3 0xf9fffffffffc7038

def z249 : W := mkw 0x02510b4308b43868 0x809442d0c22d0e1a 0xa7100f0318f038e3 0x29c403c0c63c0e38

def z250 : W := mkw 0x06f801db80162800 0x01be0076e0058a00 0xd6fc01ffe01e3801 0xf5bf007ff8078e00

def z251 : W := mkw 0xdffe65dfe65f6d00 0x37ff9977f997db40 0xd6fc71ffe71fff01 0xf5bf1c7ff9c7ffc0

def z252 : W := mkw 0xefff7eda800fb6d8 0x3bffdfb6a003edb6 0x1dfffef0001ffffe 0x877fffbc0007ffff

def z253 : W := mkw 0x0001882010800000 0x0000620804200000 0x21038e0018e00002 0x0840e38006380000

def z254 : W := mkw 0x0051080000042008 0x0014420000010802 0x18c38000000e001c 0x0630e00000038007

def z255 : W := mkw 0x0000010520104900 0x0000004148041240 0x000000000011ff00 0x0000000000047fc0

def z256 : W := mkw 0x2907fe2018a092fc 0x8a41ff88062824bf 0x2903fe0018e000fe 0x0a40ff800638003f

def z257 : W := mkw 0x45fad1bc1d1fe4b4 0x517eb46f0747f92d 0x3ffff1fc1f1ffffd 0xcffffc7f07c7ffff

def z258 : W := mkw 0x000000004b600021 0x0000000012d80008 0x200000001fe00000 0x0800000007f80000

def z259 : W := mkw 0x6dfbd9bc1d1fe4bc 0x5b7ef66f0747f92f 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z260 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0x21c3fef01fe00002 0x8870ffbc07f80000

def z261 : W := mkw 0x020437156b76fbed 0x80810dc55addbefb 0xff3c7f0fffffffff 0x7fcf1fc3ffffffff

def z262 : W := mkw 0x00510a0000043048 0x0014428000010c12 0x00100e0000003802 0x0004038000000e00

def z263 : W := mkw 0x04a8000000090400 0x012a000000024100 0x002c00000001c700 0x000b0000000071c0

def z264 : W := mkw 0x8200000120042d00 0x2080000048010b40 0x0000000000003f00 0x0000000000000fc0

def z265 : W := mkw 0x4102d1bc1d12c0b4 0x5040b46f0744b02d 0x2b03f1fc1f0000fd 0xcac0fc7f07c0003f

def z266 : W := mkw 0x2dff6c00000d2418 0x0b7fdb0000034906 0x1dfffe00000e001e 0x077fff8000038007

def z267 : W := mkw 0xc6f800da800f2400 0x31be0036a003c900 0x14fc00f0001fff00 0x853f003c0007ffc0

def z268 : W := mkw 0xc7fef7ffff7ffff5 0x71ffbdffffdffffd 0xffffffffffffffff 0xffffffffffffffff

def z269 : W := mkw 0x1dffedeff6d04900 0x077ffb7bfdb41240 0xe7fffffffff1ff03 0xf9fffffffffc7fc0

def z270 : W := mkw 0x0000000463404101 0x0000000118d01040 0x4000000ce7000000 0x5000000339c00000

def z271 : W := mkw 0x400080b814020004 0x5000202e05008001 0x000000f000000000 0x8000003c00000000

def z272 : W := mkw 0x0204b7777bf2dbe5 0x80812ddddefcb6f9 0xe73c7ffffff1ffe3 0xf9cf1ffffffc7ff8

def z273 : W := mkw 0x000003056b705961 0x000000c15adc1658 0xe7100f0ffff038e3 0x79c403c3fffc0e38

def z274 : W := mkw 0xedff7e8ca00df7d8 0x3b7fdfa328037df6 0x5dfffe0ce01ffffe 0x577fff833807ffff

def z275 : W := mkw 0x40a0019d201b4900 0x102800674806d240 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z276 : W := mkw 0x1c5d2e43e2e01b41 0x07174b90f8b806d0 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z277 : W := mkw 0x04fc24cac2400000 0x013f0932b0900000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z278 : W := mkw 0x5dfffceed7c9c090 0x577fff3bb5f27024 0xe7ffffffffe1c003 0xf9fffffffff87000

def z279 : W := mkw 0x11a2c0ead6c00000 0x0468b03ab5b00000 0xe7e3f1ffffe00001 0xf9f8fc7ffff80000

def z280 : W := mkw 0x3dffffeffffdfff9 0x0f7ffffbffff7ffe 0xffffffffffffffff 0xffffffffffffffff

def z281 : W := mkw 0x1c59084280800000 0x07164210a0200000 0x0000000000000000 0x0000000000000000

def z282 : W := mkw 0xc4ac378deb79dfe1 0x312b0de37ade77f8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z283 : W := mkw 0x000435044b50c0a0 0x00010d4112d43028 0xe73c7f0ffff1c0e3 0x79cf1fc3fffc7038

def z284 : W := mkw 0x0255bf7318b6baec 0x80956fdcc62daebb 0xbffffff318ffffff 0xaffffffcc63fffff

def z285 : W := mkw 0x41a2c1bc1d1b4034 0x5068b06f0746d00d 0x3ac381fc1f0e001d 0xceb0e07f07c38007

def z286 : W := mkw 0x0000010400104000 0x0000004100041000 0x0620010c0011c001 0x4188004300047000

def z287 : W := mkw 0x40a0008c00094000 0x1028002300025000 0x0020000c0001c000 0x4008000300007000

def z288 : W := mkw 0x4000011409124024 0x5000004502449009 0x0000000000000000 0x0000000000000000

def z289 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0xc01c0e03e0f1ffe2 0x30070380f83c7ff8

def z290 : W := mkw 0x020081777bf24925 0x8080205ddefc9249 0xe20001ffffe00001 0xf880007ffff80000

def z291 : W := mkw 0xc4a8008880090400 0x312a002220024100 0x0000000000000000 0x0000000000000000

def z292 : W := mkw 0xc6fc25dfe25f6d00 0x31bf0977f897db40 0xf7fc7fffffffff03 0xfdff1fffffffffc0

def z293 : W := mkw 0x04f800ca80000000 0x013e0032a0000000 0x00c000f000000000 0x8030003c00000000

def z294 : W := mkw 0xc6f801dfeb7f6d21 0x31be0077fadfdb48 0xf6fc01ffffffff01 0xfdbf007fffffffc0

def z295 : W := mkw 0xc20081ffb8b24924 0xb080207fee2c9249 0xe20001fff8e00001 0xf880007ffe380000

def z296 : W := mkw 0x0102c02014000000 0x0040b00805000000 0x2103f0001f000000 0x0840fc0007c00000

def z297 : W := mkw 0x1dffecead6cd2400 0x077ffb3ab5b34900 0xf7ffffffffffff03 0xfdffffffffffffc0

def z298 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0x18c380f0001e38fc 0x8630e03c00078e3f

def z299 : W := mkw 0x1c0c2400c2400000 0x0703090030900000 0x400c0000e0000000 0x1003000038000000

def z300 : W := mkw 0x41a2519c051bc090 0x506894670146f024 0x16e071fc071fc001 0xc5b81c7f01c7f000

def z301 : W := mkw 0x0004260162601b41 0x00010980589806d0 0xe73c7f0fffe03f03 0x79cf1fc3fff80fc0

def z302 : W := mkw 0x44f8019c001f6400 0x113e00670007d900 0x16fc01fc001fff01 0xc5bf007f0007ffc0

def z303 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x18c380f0001fc0fc 0x8630e03c0007f03f

def z304 : W := mkw 0x2dff7c0000098690 0x0b7fdf00000261a4 0x05fffe000001c702 0x017fff80000071c0

def z305 : W := mkw 0x43a2d3bd1d3ff8fc 0xd0e8b4ef474ffe3f 0x3fe3f1fc1f1ff8fd 0xcff8fc7f07c7fe3f

def z306 : W := mkw 0x0251084200842008 0x8094421080210802 0x0000000000000000 0x0000000000000000

def z307 : W := mkw 0x2c5d3e00000db6d8 0x0b174f8000036db6 0x181c0e00001ffffe 0x060703800007ffff

def z308 : W := mkw 0x02518a7218a6306c 0x8094629c86298c1b 0x39c38ef018ee00fe 0x8e70e3bc063b803f

def z309 : W := mkw 0xc6f881ffb81f6d24 0x31be207fee07db49 0xffff81fff81ffffd 0xffffe07ffe07ffff

def z310 : W := mkw 0x2dfb5800000da498 0x0b7ed60000036926 0x1de3f000001fc0fc 0x0778fc000007f03f

def z311 : W := mkw 0x1c5d2c42c2c00000 0x07174b10b0b00000 0xe73c7f0fffe00003 0x79cf1fc3fff80000

def z312 : W := mkw 0xc000000420094500 0x3000000108025140 0x000000000001c700 0x00000000000071c0

def z313 : W := mkw 0xeffe75dfa01fef90 0x3bff9d77e807fbe4 0xd6fc71ffe01fff01 0xf5bf1c7ff807ffc0

def z314 : W := mkw 0xc25001dfa0166900 0x30940077e8059a40 0xd6d001ffe01e3801 0xf5b4007ff8078e00

def z315 : W := mkw 0x00001200000092c0 0x00000480000024b0 0x000000000011ffe0 0x0000000000047ff8

def z316 : W := mkw 0x41f3d9fe1d9bc0b4 0x507cf67f8766f02d 0xbff3ffff1fffc0ff 0xeffcffffc7fff03f

def z317 : W := mkw 0x1dae778def70dbe1 0x076b9de37bdc36f8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z318 : W := mkw 0xc6f881ffb8bf6d24 0xb1be207fee2fdb49 0xf6fc01fff8ffff01 0xfdbf007ffe3fffc0

def z319 : W := mkw 0xc6f811dfa91fedb4 0x71be0477ea47fb6d 0xdefc01ffe01ffffd 0xf7bf007ff807ffff

def z320 : W := mkw 0x20001305293dfff9 0x080004c14a4f7ffe 0x18000000001ffffc 0x060000000007ffff

def z321 : W := mkw 0xafff7e43a00dbfd8 0x2bffdf90e8036ff6 0xddfffe03e01ffffe 0x377fff80f807ffff

def z322 : W := mkw 0x0000030108301860 0x000000c0420c0618 0x00000000001038e0 0x0000000000040e38

def z323 : W := mkw 0x0dae640000000000 0x036b990000000000 0x002c700000000000 0x000b1c0000000000

def z324 : W := mkw 0x59a7fdbc5fdbc0b4 0x5669ff6f17f6f02d 0x3fe3fffc1fffc0ff 0xcff8ffff07fff03f

def z325 : W := mkw 0x0055ac6252c00000 0x00156b1894b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z326 : W := mkw 0xc4a8018da0194d00 0x312a006368065340 0xc63c010fe011ff01 0x718f0043f8047fc0

def z327 : W := mkw 0x2906740000008290 0x0a419d00000020a4 0x0000700000000000 0x00001c0000000000

def z328 : W := mkw 0x0000802010000000 0x0000200804000000 0x27c381f018000001 0x89f0e07c06000000

def z329 : W := mkw 0x1dffedfaded20024 0x077ffb7eb7b48009 0xfffffffffffe00ff 0xffffffffffff803f

def z330 : W := mkw 0xc6f80115201f6d00 0x31be00454807db40 0x14fc0000001fff00 0x053f00000007ffc0

def z331 : W := mkw 0x0dff7e00000092c0 0x037fdf80000024b0 0x05fffe000011ffe2 0x017fff8000047ff8

def z332 : W := mkw 0x02510b110836386c 0x809442c4420d8e1b 0x1dd38e00001e38fe 0x0774e38000078e3f

def z333 : W := mkw 0xefffffffbd1ffffc 0x7bffffffef47ffff 0xffffffffff1fffff 0xffffffffffc7ffff

def z334 : W := mkw 0x41a6f7bc1d1bd2f4 0x5069bdef0746f4bd 0x3ffffffc1f1fffff 0xcfffffff07c7ffff

def z335 : W := mkw 0x0000030528305960 0x000000c14a0c1658 0xe73c0f0ff8f1ffe3 0x79cf03c3fe3c7ff8

def z336 : W := mkw 0x01a2400000000000 0x0068900000000000 0x05e3f00000000000 0x0178fc0000000000

def z337 : W := mkw 0x41a2519c001bc090 0x106894670006f024 0x1fe3f1fc001fc0fd 0xc7f8fc7f0007f03f

def z338 : W := mkw 0x0250817318b62824 0x8094205cc62d8a09 0xb6d001f318fe3801 0xadb4007cc63f8e00

def z339 : W := mkw 0x000435046b50c3a1 0x00010d411ad430e8 0x672c710cff11c7e1 0x59cb1c433fc471f8

def z340 : W := mkw 0x40000114001b4000 0x100000450006d000 0x10000000001fc000 0x040000000007f000

def z341 : W := mkw 0x69a7ffbc1d1bd2fc 0x5a69ffef0746f4bf 0x3fe3fffc1f1fc0ff 0xcff8ffff07c7f03f

def z342 : W := mkw 0x0200004300a00800 0x80800010c0280200 0x8000000300e00000 0x20000000c0380000

def z343 : W := mkw 0xdffffdffffdfedb4 0x77ffff7ffff7fb6d 0xffffffffffffffff 0xffffffffffffffff

def z344 : W := mkw 0xd20081fff6d24900 0x3480207ffdb49240 0xe20001ffffe00001 0xf880007ffff80000

def z345 : W := mkw 0xc2518b7738bf7d6c 0xb09462ddce2fdf5b 0xbfd38ff318ffffff 0xaff4e3fcc63fffff

def z346 : W := mkw 0x1dfffcead6c98090 0x077fff3ab5b26024 0xffffffffffffc0ff 0xfffffffffffff03f

def z347 : W := mkw 0x0004240000000000 0x0001090000000000 0x053c7e0000000002 0x014f1f8000000000

def z348 : W := mkw 0x2dae740000098690 0x0b6b9d00000261a4 0x1deff000001fc7fc 0x077bfc000007f1ff

def z349 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z350 : W := mkw 0x0250035308363860 0x009400d4c20d8e18 0xb7d00ff318fe38e3 0xadf403fcc63f8e38

def z351 : W := mkw 0xc6f801dfa0124900 0x31be0077e8049240 0xc6fc01ffe0000001 0xf1bf007ff8000000

def z352 : W := mkw 0xdffbc8fa948f2400 0x37fef23ea523c900 0x10c380f0000e0000 0x8430e03c00038000

def z353 : W := mkw 0x01a677056b79dbf1 0x00699dc15ade76fc 0xffffff0fffffffff 0x7fffffc3ffffffff

def z354 : W := mkw 0x14f880ead6c00000 0x053e203ab5b00000 0xe6fc01ffffe00001 0xf9bf007ffff80000

def z355 : W := mkw 0x1cfd2ccac2c00000 0x073f4b32b0b00000 0xc6fc0fffe0e00003 0xf1bf03fff8380000

def z356 : W := mkw 0x1fffeeebd6e43848 0x87fffbbaf5b90e12 0xe7ffffffffe03803 0xf9fffffffff80e00

def z357 : W := mkw 0xc6f803dfa83f7d60 0x31be00f7ea0fdf58 0xf7fc0ffff8ffffe3 0xfdff03fffe3ffff8

def z358 : W := mkw 0x000010042100c381 0x00000401084030e0 0x000000000001c700 0x00000000000071c0

def z359 : W := mkw 0x41a2519c0d1bc0b4 0x506894670346f02d 0x1820700c071fc0fc 0x46081c0301c7f03f

def z360 : W := mkw 0x41a6f5bc5f5bc0b4 0x5069bd6f17d6f02d 0xffffffffffffc0ff 0xfffffffffffff03f

def z361 : W := mkw 0x02519b7719b6f8ec 0x809466ddc66dbe3b 0xbff3ffff1ffff8ff 0xeffcffffc7fffe3f

def z362 : W := mkw 0x000011052910c9a0 0x000004414a443268 0xe73c710fff11ffe1 0x79cf1c43ffc47ff8

def z363 : W := mkw 0x0000010529304921 0x000000414a4c1248 0x0000000000000000 0x0000000000000000

def z364 : W := mkw 0x0200807210820004 0x8080201c84208001 0x000000f000000000 0x8000003c00000000

def z365 : W := mkw 0xdffbc9ffb49f6d00 0x37fef27fed27db40 0xd6ff81ffe01fff01 0xf5bfe07ff807ffc0

def z366 : W := mkw 0x01a251040919c0b0 0x006894410246702c 0x3fe3f10c1f1fc0fd 0x4ff8fc4307c7f03f

def z367 : W := mkw 0xc65801dfa0166d00 0x31960077e8059b40 0xc21c01ffe0003f01 0xf087007ff8000fc0

def z368 : W := mkw 0x0000000000000000 0x0000000000000000 0xa7100f0318e00003 0x29c403c0c6380000

def z369 : W := mkw 0xc2500157201f6d00 0x30940055c807db40 0x96d001f3001fff01 0xa5b4007cc007ffc0

def z370 : W := mkw 0x04f90a00000d3448 0x013e428000034d12 0x1dff8e00001ffffe 0x077fe3800007ffff

def z371 : W := mkw 0x000427056b705b61 0x000109c15adc16d8 0xe21c0f0fffe03f03 0x788703c3fff80fc0

def z372 : W := mkw 0x1dfffeeadfe092e1 0x077fffbab7f824b8 0xe7ffffffffe000e3 0xf9fffffffff80038

def z373 : W := mkw 0x2dfb4800000d2418 0x0b7ed20000034906 0x1cff8000001fff1c 0x073fe0000007ffc7

def z374 : W := mkw 0x2ffbc872108f241c 0x8bfef21c8423c907 0x18c380f0000e001c 0x8630e03c00038007

def z375 : W := mkw 0x2d5f7e000004b6d8 0x0b57df8000012db6 0x091ffe0000003ffe 0x0247ff8000000fff

def z376 : W := mkw 0x40a00098000b0000 0x102800260002c000 0x10c000f0000e0000 0x8430003c00038000

def z377 : W := mkw 0x0106f7257f70dbf5 0x4041bdc95fdc36fd 0xef3fff0ffff1ffff 0x7bcfffc3fffc7fff

def z378 : W := mkw 0x3ffffffbdeffbefc 0x8ffffffef7bfefbf 0xffffffffffffffff 0xffffffffffffffff

def z379 : W := mkw 0x01a6f7ad7f70dbe1 0x0069bdeb5fdc36f8 0xe7fffffffff1ffe3 0xf9fffffffffc7ff8

def z380 : W := mkw 0x2907fe201d0092fc 0x4a41ff88074024bf 0x2903fe001f0000fe 0x0a40ff8007c0003f

def z381 : W := mkw 0x400081bd7f724925 0x5000206f5fdc9249 0xe20001ffffe00001 0xf880007ffff80000

def z382 : W := mkw 0x22519b7318bfbefc 0x889466dcc62fefbf 0xbfd38ff318ffffff 0xaff4e3fcc63fffff

def z383 : W := mkw 0xc3a2d1bd3d1fedb4 0x70e8b46f4f47fb6d 0x3fe3f1fc1f1ffffd 0xcff8fc7f07c7ffff

def z384 : W := mkw 0x0dff6c0000000000 0x037fdb0000000000 0x05fffe0000000002 0x017fff8000000000

def z385 : W := mkw 0x02018b7318b2186c 0x808062dcc62c861b 0xab038ff318e000ff 0xaac0e3fcc638003f

def z386 : W := mkw 0xdfffedfff6d24900 0x37fffb7ffdb49240 0xe7ffffffffe00003 0xf9fffffffff80000

def z387 : W := mkw 0x04f801cfa0104900 0x013e0073e8041240 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z388 : W := mkw 0x43f2d1ff1d1fe8b4 0x50fcb47fc747fa2d 0xbff3f1ff1f1ff8fd 0xeffcfc7fc7c7fe3f

def z389 : W := mkw 0x4dfffdbc1d1bc0b4 0x537fff6f0746f02d 0x3ffffffc1f1fc0ff 0xcfffffff07c7f03f

def z390 : W := mkw 0x24f81200000db6d8 0x093e048000036db6 0x1cfc0000001ffffc 0x073f00000007ffff

def z391 : W := mkw 0x6dffffbd7f7ffffd 0x5b7fffef5fdfffff 0xffffffffffffffff 0xffffffffffffffff

def z392 : W := mkw 0x00518a2018a4306c 0x8014628806290c1b 0x3dd38e0018fe38fe 0x0f74e380063f8e3f

def z393 : W := mkw 0x2ffffe72108fb6dc 0x8bffff9c8423edb7 0x1dfffef0001ffffe 0x877fffbc0007ffff

def z394 : W := mkw 0x0000802018a00024 0x8000200806280009 0x2000000018e00000 0x0800000006380000

def z395 : W := mkw 0x0000100000098090 0x0000040000026024 0x18000000001fc0fc 0x060000000007f03f

def z396 : W := mkw 0xc20437156b7fffe1 0x30810dc55adffff8 0xf73c7f0fffffffe3 0x7dcf1fc3fffffff8

def z397 : W := mkw 0x3dffecead6cd2418 0x0f7ffb3ab5b34906 0xffffffffffee001f 0xfffffffffffb8007

def z398 : W := mkw 0x20511a00000db6d8 0x0814468000036db6 0x1dd38e00001ffffe 0x0774e3800007ffff

def z399 : W := mkw 0x00518b301816306c 0x001462cc06058c1b 0x3fd38ff0181e38ff 0x8ff4e3fc06078e3f

def z400 : W := mkw 0x0004240042400000 0x0001090010900000 0x21007e001fe00002 0x08401f8007f80000

def z401 : W := mkw 0x01a2d1ac1d10c0a0 0x0068b46b07443028 0x27e3f1fc1f11c0e1 0xc9f8fc7f07c47038

def z402 : W := mkw 0xc5aad1bcbd1bc5b4 0x716ab46f2f46f16d 0x7feff1fcff1fc7fd 0xdffbfc7f3fc7f1ff

def z403 : W := mkw 0x10000042c2c00000 0x04000010b0b00000 0xc0000003e0e00000 0x30000000f8380000

def z404 : W := mkw 0x6dfbc8b8140f241c 0x5b7ef22e0503c907 0x18c380f0000e001c 0x8630e03c00038007

def z405 : W := mkw 0xc2000010000f2400 0x308000040003c900 0x10000000000e0000 0x0400000000038000

def z406 : W := mkw 0x0051084200800000 0x0014421080200000 0x80100e0300e00002 0x20040380c0380000

def z407 : W := mkw 0x2dffff30181fb6fc 0x0b7fffcc0607edbf 0x3ffffff0181fffff 0x8ffffffc0607ffff

def z408 : W := mkw 0x42f18bff18bf786c 0x90bc62ffc62fde1b 0xbff38fff18fff8ff 0xeffce3ffc63ffe3f

def z409 : W := mkw 0x29a77e00000992d8 0x0a69df80000264b6 0x1de3fe00001fc0fe 0x0778ff800007f03f

def z410 : W := mkw 0x3dfffcead6c98690 0x0f7fff3ab5b261a4 0xe7ffffffffe1c703 0xf9fffffffff871c0

def z411 : W := mkw 0x1004b7effff0dbe1 0x04012dfbfffc36f8 0xe73c7ffffff1ffe3 0xf9cf1ffffffc7ff8

def z412 : W := mkw 0x4000008c05004000 0x5000002301401000 0x0000000c07000000 0x4000000301c00000

def z413 : W := mkw 0x1c5d3f47ebf0dbe1 0x07174fd1fafc36f8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z414 : W := mkw 0x865c3747eb74ffe1 0x21970dd1fadd3ff8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z415 : W := mkw 0x1dff6c88c6400000 0x077fdb2231900000 0x45fffe0ce7000002 0x517fff8339c00000

def z416 : W := mkw 0x000437044b70d2e1 0x00010dc112dc34b8 0x27207f0c1ff1c0e3 0x49c81fc307fc7038

def z417 : W := mkw 0x0000011008120024 0x0000004402048009 0x18000000001e00fc 0x060000000007803f

def z418 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xa2100ff318e03803 0xa88403fcc6380e00

def z419 : W := mkw 0x00001200092092e1 0x00000480024824b8 0x00000000000000e0 0x0000000000000038

def z420 : W := mkw 0x0000000162600901 0x0000000058980240 0xc0000003e0e00000 0x30000000f8380000

def z421 : W := mkw 0x0250004300042800 0x00940010c0010a00 0x8010000300003800 0x20040000c0000e00

def z422 : W := mkw 0x3dff7e42c2cdb6d8 0x0f7fdf90b0b36db6 0xddfffe03e0fffffe 0x377fff80f83fffff

def z423 : W := mkw 0x21a25200000db6d8 0x0868948000036db6 0x1de3f000001ffffc 0x0778fc000007ffff

def z424 : W := mkw 0xc2a0019d201f6d00 0x30a800674807db40 0x16e001fc001fff01 0xc5b8007f0007ffc0

def z425 : W := mkw 0xc6f803dfa83f7d6c 0xb1be00f7ea0fdf5b 0xdefc01ffe01ffffd 0xf7bf007ff807ffff

def z426 : W := mkw 0x10000088c6400000 0x0400002231900000 0x4000000ce7000000 0x5000000339c00000

def z427 : W := mkw 0x2e5d2e4300a43e48 0x8b974b90c0290f92 0x801c0e0300e03f02 0x20070380c0380fc0

def z428 : W := mkw 0x04fc37cfeb70dbe1 0x013f0df3fadc36f8 0xe7fc7ffffff1ffe3 0xf9ff1ffffffc7ff8

def z429 : W := mkw 0x41a2c0b8140b0014 0x5068b02e0502c005 0x3fe3f1fc1f0e001d 0xcff8fc7f07c38007

def z430 : W := mkw 0xc6f98bfb98bf3c6c 0xb1be62fee62fcf1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z431 : W := mkw 0x42f001df001f6800 0x10bc0077c007da00 0x96f001ff001ff801 0xe5bc007fc007fe00

def z432 : W := mkw 0x000010040100c080 0x0000040100403020 0x0020700c0701c000 0x40081c0301c07000

def z433 : W := mkw 0x000013050930d8e0 0x000004c1424c3638 0xa7307f0f1ff1f8e3 0x69cc1fc3c7fc7e38

def z434 : W := mkw 0x0255af735af6386c 0x80956bdcd6bd8e1b 0xfffffffffffe38ff 0xffffffffffff8e3f

def z435 : W := mkw 0x1daee4ead6c00000 0x076bb93ab5b00000 0xe22c71ffffe00001 0xf88b1c7ffff80000

def z436 : W := mkw 0xc2000115201f6d00 0x308000454807db40 0xd63c010fe01fff01 0x758f0043f807ffc0

def z437 : W := mkw 0x025189721896202c 0x8094625c8625880b 0x3fc381f0181e00fd 0x8ff0e07c0607803f

def z438 : W := mkw 0xc4a8019ca01b4500 0x312a00672806d140 0x56ec01fce01fc701 0xd5bb007f3807f1c0

def z439 : W := mkw 0x2dfffe2018adb6fc 0x8b7fff88062b6dbf 0x3dfffe0018fffffe 0x0f7fff80063fffff

def z440 : W := mkw 0x41a2d0b8140b8094 0x5068b42e0502e025 0x1de3f0f0001fc0fc 0x8778fc3c0007f03f

def z441 : W := mkw 0x1c5dac62d2c00000 0x07176b18b4b00000 0xe7df8ff3f8e00003 0xb9f7e3fcfe380000

def z442 : W := mkw 0xd6f881fff6df6d00 0x35be207ffdb7db40 0xf6fc01ffffffff01 0xfdbf007fffffffc0

def z443 : W := mkw 0x3dfffe2056cdb6d8 0x0f7fff8815b36db6 0x3dfffe001ffffffe 0x0f7fff8007ffffff

def z444 : W := mkw 0x2dff7e00000092d8 0x0b7fdf80000024b6 0x0dfffe00000000fe 0x037fff800000003f

def z445 : W := mkw 0xdfffeffffeff7d6c 0xb7fffbffffbfdf5b 0xffffffffffffffff 0xffffffffffffffff

def z446 : W := mkw 0x41a2d0b81d0b80b4 0x5068b42e0742e02d 0x39c3f0f01f0e00fc 0x8e70fc3c07c3803f

def z447 : W := mkw 0x41a6f5bc7f5bc3b5 0x5069bd6f1fd6f0ed 0x7feff1fcff1fc7fd 0xdffbfc7f3fc7f1ff

def z448 : W := mkw 0xeffb49dfa01f6d18 0x3bfed277e807db46 0xdeff81ffe01fff1d 0xf7bfe07ff807ffc7

def z449 : W := mkw 0x84080000a0000500 0x2102000028000140 0x400c0000e0000700 0x10030000380001c0

def z450 : W := mkw 0x40009134191bc0b4 0x5000244d0646f02d 0x3fc381f0181fc0fd 0x8ff0e07c0607f03f

def z451 : W := mkw 0x0dff6c00000d2400 0x037fdb0000034900 0x15fffe00001fff02 0x057fff800007ffc0

def z452 : W := mkw 0x1b57ef735ef6386c 0x86d5fbdcd7bd8e1b 0xbfd3fff31ffe38ff 0xaff4fffcc7ff8e3f

def z453 : W := mkw 0x3dffeeead6c43648 0x0f7ffbbab5b10d92 0xe7ffffffffe03f03 0xf9fffffffff80fc0

def z454 : W := mkw 0x2dff7e04634df7d9 0x0b7fdf8118d37df6 0x5dfffe0ce71ffffe 0x577fff8339c7ffff

def z455 : W := mkw 0x2dff7f05293dfff9 0x0b7fdfc14a4f7ffe 0x1dfffe00001ffffe 0x077fff800007ffff

def z456 : W := mkw 0xc4f8008ca00d6500 0x313e002328035940 0x54fc000ce01fff00 0x553f00033807ffc0

def z457 : W := mkw 0x000436046b60d3e1 0x00010d811ad834f8 0x612c7e0cffe1c7e2 0x584b1f833ff871f8

def z458 : W := mkw 0x41a25114091bc0b4 0x506894450246f02d 0x1de3f000001fc0fc 0x0778fc000007f03f

def z459 : W := mkw 0x03f3db7318bfb8fc 0x80fcf6dcc62fee3f 0xbff3fff318fff8ff 0xaffcfffcc63ffe3f

def z460 : W := mkw 0x04f80000000d2400 0x013e000000034900 0x10c00000000e0000 0x0430000000038000

def z461 : W := mkw 0x0dffec6210800000 0x037ffb1884200000 0xa7fffff318e00003 0xa9fffffcc6380000

def z462 : W := mkw 0x0004240042400000 0x0001090010900000 0xc01c0e03e0e00002 0x30070380f8380000

def z463 : W := mkw 0x025189731096280c 0x8094625cc4258a03 0x9ed381f3001e381d 0xa7b4e07cc0078e07

def z464 : W := mkw 0x0200817318b20824 0x8080205cc62c8209 0xbfc381f318fe00fd 0xaff0e07cc63f803f

def z465 : W := mkw 0x0200837318b21864 0x808020dcc62c8619 0xa7100ff318f038e3 0xa9c403fcc63c0e38

def z466 : W := mkw 0x02553f476bf4fbe9 0x80954fd1dafd3efa 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z467 : W := mkw 0x2000020000043648 0x0800008000010d92 0x0000000000003f00 0x0000000000000fc0

def z468 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0x10c000f0001fff00 0x8430003c0007ffc0

def z469 : W := mkw 0xc7fac1ffb41f6d00 0x31feb07fed07db40 0xf7fff1ffff1fff01 0xfdfffc7fffc7ffc0

def z470 : W := mkw 0x02510a4300a43848 0x80944290c0290e12 0x9dd38e0300fe38fe 0x2774e380c03f8e3f

def z471 : W := mkw 0x2b57ff7318b6bafc 0x8ad5ffdcc62daebf 0xbfd3fff318fe38ff 0xaff4fffcc63f8e3f

def z472 : W := mkw 0x0255af737af63b6d 0x80956bdcdebd8edb 0xffdf8ff3f8fe3fff 0xbff7e3fcfe3f8fff

def z473 : W := mkw 0x000002000820106c 0x800000800208041b 0x08000000000000fc 0x020000000000003f

def z474 : W := mkw 0x000000ca80000000 0x00000032a0000000 0xc20001ffe0000001 0xf080007ff8000000

def z475 : W := mkw 0x1dae748ce740c381 0x076b9d2339d030e0 0x402c700ce701c700 0x500b1c0339c071c0

def z476 : W := mkw 0x2dae74046349c791 0x0b6b9d0118d271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z477 : W := mkw 0x02510b5300163848 0x009442d4c0058e12 0x9fd38ff3001e38ff 0xa7f4e3fcc0078e3f

def z478 : W := mkw 0x2cfd2e00000d3648 0x0b3f4b8000034d92 0x14fc0e00001fff02 0x053f03800007ffc0

def z479 : W := mkw 0x02518b7738b6796c 0x809462ddce2d9e5b 0xffff8ffff8ffffff 0xffffe3fffe3fffff

def z480 : W := mkw 0x0055bf677bf0dbe1 0x00156fd9defc36f8 0xe7fffffffff1ffe3 0xf9fffffffffc7ff8

def z481 : W := mkw 0x000013052930dbe1 0x000004c14a4c36f8 0x2720710c1f11ffe1 0x49c81c4307c47ff8

def z482 : W := mkw 0xc7fa51dfa51fed90 0x71fe9477e947fb64 0xd6fc71ffe71fff01 0xf5bf1c7ff9c7ffc0

def z483 : W := mkw 0x1dfffceef7c0c381 0x077fff3bbdf030e0 0xe7ffffffffe1c703 0xf9fffffffff871c0

def z484 : W := mkw 0x0200011100162800 0x0080004440058a00 0x10000000001e3800 0x0400000000078e00

def z485 : W := mkw 0x0dffeca814000000 0x037ffb2a05000000 0x27fffffc1f000003 0xc9ffffff07c00000

def z486 : W := mkw 0x0000010100100800 0x0000004040040200 0x8610010300103801 0x21840040c0040e00

def z487 : W := mkw 0xc6fc35dfe35fef81 0x31bf0d77f8d7fbe0 0xd6fc71ffe71fff01 0xf5bf1c7ff9c7ffc0

def z488 : W := mkw 0x1dffedeffff04921 0x077ffb7bfffc1248 0xe7ffffffffe00003 0xf9fffffffff80000

def z489 : W := mkw 0x000435056b70cba1 0x00010d415adc32e8 0xe22c710fffe1c701 0x788b1c43fff871c0

def z490 : W := mkw 0x86580153a0162d00 0x21960054e8058b40 0xd6dc01f3e01e3f01 0xb5b7007cf8078fc0

def z491 : W := mkw 0x5dfffffffffbdbf5 0x577ffffffffef6fd 0xffffffffffffffff 0xffffffffffffffff

def z492 : W := mkw 0x6daef5bc1d1bc6b4 0x5b6bbd6f0746f1ad 0x3feff1fc1f1fc7fd 0xcffbfc7f07c7f1ff

def z493 : W := mkw 0x2fffff777bfffffd 0x8bffffdddeffffff 0xffffffffffffffff 0xffffffffffffffff

def z494 : W := mkw 0x40001114091bc0b4 0x500004450246f02d 0x3f20710c1f1fc0fd 0x4fc81c4307c7f03f

def z495 : W := mkw 0xc4ac348ce349c781 0x312b0d2338d271e0 0x402c700ce701c700 0x500b1c0339c071c0

def z496 : W := mkw 0x0000000420004100 0x0000000108001040 0x402c000ce001c700 0x500b0003380071c0

def z497 : W := mkw 0x41a2d0ac1509c090 0x5068b42b05427024 0x27e3f1fc1f01c001 0xc9f8fc7f07c07000

def z498 : W := mkw 0x01a2500000098090 0x0068940000026024 0x002070000001c000 0x00081c0000007000

def z499 : W := mkw 0x6dff7f9c001ff6d8 0x1b7fdfe70007fdb6 0x1ffffffc001fffff 0xc7ffffff0007ffff

def z500 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xd2c001ffe00e0001 0xf4b0007ff8038000

def z501 : W := mkw 0x40a4379d6b7bdbe1 0x10290de75adef6f8 0xf7fc7fffffffffe3 0xfdff1ffffffffff8

def z502 : W := mkw 0xc6f801db801f2c00 0x31be0076e007cb00 0x96d001f3001e3801 0xa5b4007cc0078e00

def z503 : W := mkw 0x5dfbc8fa948b0014 0x577ef23ea522c005 0x18c380f0000e001c 0x8630e03c00038007

def z504 : W := mkw 0x0050004200000000 0x0014001080000000 0x86d001f300000001 0xa1b4007cc0000000

def z505 : W := mkw 0x120081fbdef20824 0x8480207ef7bc8209 0xe20001ffffe00001 0xf880007ffff80000

def z506 : W := mkw 0x06f80153001f2c00 0x01be0054c007cb00 0x96fc01f3001fff01 0xa5bf007cc007ffc0

def z507 : W := mkw 0x51a2d1fedfdbc0b4 0x5468b47fb7f6f02d 0xffe3f1ffffffc0fd 0xfff8fc7ffffff03f

def z508 : W := mkw 0x00010a0000001048 0x0000428000000412 0x09038e00000000fe 0x0240e3800000003f

def z509 : W := mkw 0x020000100006200c 0x8080000400018803 0x18000000000e001c 0x0600000000038007

def z510 : W := mkw 0x2dfffea8140db6d8 0x0b7fffaa05036db6 0x3ffffffc1f1fffff 0xcfffffff07c7ffff

def z511 : W := mkw 0x0004240062400301 0x00010900189000c0 0x400c0000e0000700 0x10030000380001c0

def z512 : W := mkw 0x2dff7e01626dbfd9 0x0b7fdf80589b6ff6 0xddfffe03e0fffffe 0x377fff80f83fffff

def z513 : W := mkw 0x43a2d1ff1dbbc8b4 0xd0e8b47fc76ef22d 0xbfe3f1ff1fffc0fd 0xeff8fc7fc7fff03f

def z514 : W := mkw 0x000427016a701b61 0x000109c05a9c06d8 0xe71c0f03f8f03fe3 0x39c703c0fe3c0ff8

def z515 : W := mkw 0x06f98bfb98b6386c 0x81be62fee62d8e1b 0xffff8ffff8fe38ff 0xffffe3fffe3f8e3f

def z516 : W := mkw 0xc3a2d1ffbd1bc9b4 0x70e8b47fef46f26d 0xffe3f1ffff1fc0fd 0xfff8fc7fffc7f03f

def z517 : W := mkw 0x6dff7e8c050df6d8 0x5b7fdfa301437db6 0x1dfffe0c071ffffe 0x477fff8301c7ffff

def z518 : W := mkw 0x41a2c1b81c1b0034 0x5068b06e0706c00d 0x3fc381f0181e00fd 0x8ff0e07c0607803f

def z519 : W := mkw 0x6dfffeb8140fb6dc 0x5b7fffae0503edb7 0x1dfffef0001ffffe 0x877fffbc0007ffff

def z520 : W := mkw 0x000437040910d2e0 0x00010dc1024434b8 0x273c7f0c1f11ffe3 0x49cf1fc307c47ff8

def z521 : W := mkw 0x1fffecfad6c6200c 0x87fffb3eb5b18803 0xffffffffffee001f 0xfffffffffffb8007

def z522 : W := mkw 0x2dff7f04091df6f8 0x0b7fdfc102477dbe 0x3fffff0c1f1fffff 0x4fffffc307c7ffff

def z523 : W := mkw 0x00018b2118b0186c 0x800062c8462c061b 0xaf138f0318f038ff 0x2bc4e3c0c63c0e3f

def z524 : W := mkw 0x86590a43a0a43d48 0xa1964290e8290f52 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z525 : W := mkw 0x6dff7f14091ff6fc 0x5b7fdfc50247fdbf 0x1dfffe00001ffffe 0x077fff800007ffff

def z526 : W := mkw 0x5dfbd9fe9d9bc0b4 0x577ef67fa766f02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z527 : W := mkw 0x0000000120000900 0x0000000048000240 0xc01c0003e0003f00 0x30070000f8000fc0

def z528 : W := mkw 0x865c2643e2643f41 0x21970990f8990fd0 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z529 : W := mkw 0x09076c0000000000 0x0241db0000000000 0x0103fe0000000002 0x0040ff8000000000

def z530 : W := mkw 0xc20437dfeb72dbe1 0x30810df7fadcb6f8 0xe73c7ffffff1ffe3 0xf9cf1ffffffc7ff8

def z531 : W := mkw 0xc6a8019da01f6d00 0x31aa00676807db40 0x502c000ce01fff00 0x540b00033807ffc0

def z532 : W := mkw 0xc6f813dfa93fffe1 0x31be04f7ea4ffff8 0xd6fc01ffe01fffe1 0xf5bf007ff807fff8

def z533 : W := mkw 0xc6fc37dfa01fffc0 0x31bf0df7e807fff0 0xd7fc7fffe01fffe3 0xf5ff1ffff807fff8

def z534 : W := mkw 0x02518b777bf6796d 0x809462dddefd9e5b 0xffd38ffffffe38ff 0xfff4e3ffffff8e3f

def z535 : W := mkw 0x400091bc1d12c0a4 0x5000246f0744b029 0x272071fc1f11c0e1 0xc9c81c7f07c47038

def z536 : W := mkw 0x5dae748cc749c090 0x576b9d2331d27024 0x402c700ce701c000 0x500b1c0339c07000

def z537 : W := mkw 0x00043600000092c0 0x00010d80000024b0 0x01007e00000000e2 0x00401f8000000038

def z538 : W := mkw 0x0250817318162824 0x0094205cc6058a09 0xbfd381f3181e38fd 0xaff4e07cc6078e3f

def z539 : W := mkw 0xc20000da80020000 0x30800036a0008000 0x000000f000000000 0x8000003c00000000

def z540 : W := mkw 0x2fff7f11083fbefc 0x8bffdfc4420fefbf 0x1dfffe00001ffffe 0x077fff800007ffff

def z541 : W := mkw 0x05fa5000000da490 0x017e940000036924 0x1dfff000001ffffc 0x077ffc000007ffff

def z542 : W := mkw 0xdfffecfad6cf2400 0x37fffb3eb5b3c900 0xf7ffffffffee0003 0xfdfffffffffb8000

def z543 : W := mkw 0x41a2d0ac1d09c0b4 0x5068b42b0742702d 0x2923f00c1f01c0fc 0x4a48fc0307c0703f

def z544 : W := mkw 0x000013052930dbe1 0x000004c14a4c36f8 0xc63c010fe011ffe1 0x718f0043f8047ff8

def z545 : W := mkw 0x1903c82014800000 0x0640f20805200000 0x0003800000000000 0x0000e00000000000

def z546 : W := mkw 0x3c5d2e42c2c43648 0x0f174b90b0b10d92 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z547 : W := mkw 0x105188ead6c00000 0x0414623ab5b00000 0xe7d38fffffe00003 0xf9f4e3fffff80000

def z548 : W := mkw 0xc2a001dfa01b4900 0x30a80077e806d240 0xd6e001ffe01fc001 0xf5b8007ff807f000

def z549 : W := mkw 0xdfffffffffffffe1 0x37fffffffffffff8 0xf7ffffffffffffe3 0xfdfffffffffffff8

def z550 : W := mkw 0x000001056b704921 0x000000415adc1248 0xe63c010ffff1ff01 0x798f0043fffc7fc0

def z551 : W := mkw 0x0dff7c0000098090 0x037fdf0000026024 0x1dfffe00001fc0fe 0x077fff800007f03f

def z552 : W := mkw 0x45fad1fe9d1bc0b4 0x517eb47fa746f02d 0xfffff1ffff1fc0fd 0xfffffc7fffc7f03f

def z553 : W := mkw 0x40a081bc1d1b4024 0x5028206f0746d009 0x36e001fc1f1fc001 0xcdb8007f07c7f000

def z554 : W := mkw 0x1fffedfbdef20824 0x87fffb7ef7bc8209 0xe7ffffffffe00003 0xf9fffffffff80000

def z555 : W := mkw 0x82000043a0000900 0x20800010e8000240 0xc0000003e0000000 0x30000000f8000000

def z556 : W := mkw 0xc6f801de801f6400 0x31be0077a007d900 0x16e001fc001fc001 0xc5b8007f0007f000

def z557 : W := mkw 0xc6f989ffb09f6d00 0x31be627fec27db40 0xf7ff8ffff8ffff03 0xfdffe3fffe3fffc0

def z558 : W := mkw 0x5daef5bcdf5bc0b4 0x576bbd6f37d6f02d 0x7feff1fcff1fc0fd 0xdffbfc7f3fc7f03f

def z559 : W := mkw 0x7dfffffedfdff6fc 0x5f7fffffb7f7fdbf 0xffffffffffffffff 0xffffffffffffffff

def z560 : W := mkw 0x0dfb480000000000 0x037ed20000000000 0x00c3800000000000 0x0030e00000000000

def z561 : W := mkw 0x0251897310962800 0x0094625cc4258a00 0xb7d38ff318fe3803 0xadf4e3fcc63f8e00

def z562 : W := mkw 0xc20001dfa01f6d00 0x30800077e807db40 0xd20001ffe01fff01 0xf480007ff807ffc0

def z563 : W := mkw 0x0000100000008080 0x0000040000002020 0x052070000011c0e0 0x01481c0000047038

def z564 : W := mkw 0x8658004280042400 0x21960010a0010900 0x0000000000000000 0x0000000000000000

def z565 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0x402c700ce711ffe0 0x500b1c0339c47ff8

def z566 : W := mkw 0xc20001dfa0124900 0x30800077e8049240 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z567 : W := mkw 0x41a6748c6749c391 0x50699d2319d270e4 0x402c700ce701c700 0x500b1c0339c071c0

def z568 : W := mkw 0x1907ec2056c00000 0x0641fb0815b00000 0xe73fff0fffe00003 0x79cfffc3fff80000

def z569 : W := mkw 0x2fff7e4300adbed8 0x8bffdf90c02b6fb6 0x9dfffe0300fffffe 0x277fff80c03fffff

def z570 : W := mkw 0x0458000000042400 0x0116000000010900 0x001c000000003f00 0x0007000000000fc0

def z571 : W := mkw 0x0004260042601241 0x0001098010980490 0x00000e0000e00002 0x0000038000380000

def z572 : W := mkw 0x29077e00000092d8 0x0a41df80000024b6 0x0d3ffe000011fffe 0x034fff8000047fff

def z573 : W := mkw 0x000427014a701860 0x000109c0529c0618 0xe73c7f0ffff038e3 0x79cf1fc3fffc0e38

def z574 : W := mkw 0x01a2408804000000 0x0068902201000000 0x0020700c07000000 0x40081c0301c00000

def z575 : W := mkw 0x0200837318b6386c 0x808020dcc62d8e1b 0xba0001f318fe38fd 0xae80007cc63f8e3f

def z576 : W := mkw 0x02510b5308b6386c 0x809442d4c22d8e1b 0x98100e0300fe38fe 0x26040380c03f8e3f

def z577 : W := mkw 0x01a2400000090010 0x0068900000024004 0x18c38000000e001c 0x0630e00000038007

def z578 : W := mkw 0x0051080000000000 0x0014420000000000 0x05d38e0000000002 0x0174e38000000000

def z579 : W := mkw 0x2daf7e00000996d8 0x0b6bdf80000265b6 0x092ffe000001c7fe 0x024bff80000071ff

def z580 : W := mkw 0x40a081bc181b4024 0x1028206f0606d009 0x3fe381fc181fc0fd 0xcff8e07f0607f03f

def z581 : W := mkw 0x4102d1341d1bc0b4 0x5040b44d0746f02d 0x3903f0001f1fc0fc 0x0e40fc0007c7f03f

def z582 : W := mkw 0x025188721086200c 0x8094621c84218803 0xbfd38ff318ee001f 0xaff4e3fcc63b8007

def z583 : W := mkw 0x20043600000db6d8 0x08010d8000036db6 0x1d3c7e00001ffffe 0x074f1f800007ffff

def z584 : W := mkw 0x0dff6c0042400000 0x037fdb0010900000 0xe7ffff0fffe00003 0x79ffffc3fff80000

def z585 : W := mkw 0x2dff7f05201dffd8 0x0b7fdfc148077ff6 0xdfffff0fe01fffff 0x77ffffc3f807ffff

def z586 : W := mkw 0x2dfffe62108db6d8 0x0b7fff9884236db6 0xbffffff318ffffff 0xaffffffcc63fffff

def z587 : W := mkw 0x0000011000120000 0x0000004400048000 0x16c001f0001e0001 0x85b0007c00078000

def z588 : W := mkw 0x000013056b70dbe1 0x000004c15adc36f8 0xe200010ffff1ffe1 0x78800043fffc7ff8

def z589 : W := mkw 0x0103da201da090fc 0xc040f6880768243f 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z590 : W := mkw 0x1dafeca8d6c00000 0x076bfb2a35b00000 0x612ffe0cffe00002 0x584bff833ff80000

def z591 : W := mkw 0x0c5d2c0000000000 0x03174b0000000000 0x001c0e0000000002 0x0007038000000000

def z592 : W := mkw 0x44f801de801b4000 0x113e0077a006d000 0xd6fc01ffe01fc001 0xf5bf007ff807f000

def z593 : W := mkw 0x0000020100201840 0x0000008040080610 0x80100e0300e03802 0x20040380c0380e00

def z594 : W := mkw 0x06f98b7318bf3c6c 0x81be62dcc62fcf1b 0xbfff8ff318ffffff 0xafffe3fcc63fffff

def z595 : W := mkw 0x0004340043408281 0x00010d0010d020a0 0x0000700007000000 0x00001c0001c00000

def z596 : W := mkw 0x000437014b709ae1 0x00010dc052dc26b8 0xa7107f031ff038e3 0x29c41fc0c7fc0e38

def z597 : W := mkw 0xc200011520124900 0x3080004548049240 0x0000000000000000 0x0000000000000000

def z598 : W := mkw 0x1dffefebdef01860 0x077ffbfaf7bc0618 0xe7fffffffff038e3 0xf9fffffffffc0e38

def z599 : W := mkw 0xc6f881ffbd1f6d24 0x71be207fef47db49 0xf6fc01ffff1fff01 0xfdbf007fffc7ffc0

def z600 : W := mkw 0x2c5d3e000004b6c8 0x0b174f8000012db2 0x053c7e000011ffe2 0x014f1f8000047ff8

def z601 : W := mkw 0x86580147a0146d00 0x21960051e8051b40 0xc63c010fe011ff01 0x718f0043f8047fc0

def z602 : W := mkw 0x2dff7e004b6db6f9 0x0b7fdf8012db6dbe 0x3dfffe001ffffffe 0x0f7fff8007ffffff

def z603 : W := mkw 0x0000806210800000 0x0000201884200000 0xa20001f318e00001 0xa880007cc6380000

def z604 : W := mkw 0x1fffedfbd6d62800 0x07fffb7ef5b58a00 0xf7fffffffffe3803 0xfdffffffffff8e00

def z605 : W := mkw 0x0000020000001040 0x0000008000000410 0x05100e00001038e2 0x0144038000040e38

def z606 : W := mkw 0x000434046340c381 0x00010d0118d030e0 0xe73c7f0fffe1c703 0x79cf1fc3fff871c0

def z607 : W := mkw 0x9e5d2c43e2c42d00 0x27974b10f8b10b40 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z608 : W := mkw 0x0000020000043048 0x0000008000010c12 0x18000000001e38fc 0x0600000000078e3f

def z609 : W := mkw 0x2dae7600000996d0 0x0b6b9d80000265b4 0x053c7e000011ffe2 0x014f1f8000047ff8

def z610 : W := mkw 0x0102c02014000014 0x4040b00805000005 0x080380000000001c 0x0200e00000000007

def z611 : W := mkw 0x000425056b704921 0x000109415adc1248 0xe73c7f0fffe00003 0x79cf1fc3fff80000

def z612 : W := mkw 0x3dfffeead6c092d8 0x0f7fffbab5b024b6 0xefffffffffe000ff 0xfbfffffffff8003f

def z613 : W := mkw 0x020003110836386c 0x808000c4420d8e1b 0xbf100f0318fe38ff 0x2fc403c0c63f8e3f

def z614 : W := mkw 0x01a2d130181b80b4 0x0068b44c0606e02d 0x3fe3f1f0181fc0fd 0x8ff8fc7c0607f03f

def z615 : W := mkw 0x41a6778d6f79dbf1 0x50699de35bde76fc 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z616 : W := mkw 0x86f800cba0042d00 0x21be0032e8010b40 0xc6fc01ffe0003f01 0xf1bf007ff8000fc0

def z617 : W := mkw 0x42518bff1db6786c 0xd09462ffc76d9e1b 0xbfd38fff1ffe38ff 0xeff4e3ffc7ff8e3f

def z618 : W := mkw 0xc5aa508ca509c590 0x716a942329427164 0x402c700ce701c700 0x500b1c0339c071c0

def z619 : W := mkw 0x01a2c0a814000000 0x0068b02a05000000 0x00c380f000000000 0x8030e03c00000000

def z620 : W := mkw 0x00001000090080b4 0x400004000240202d 0x08000000000000fc 0x020000000000003f

def z621 : W := mkw 0x4000019c00124000 0x1000006700049000 0x020001fc00000001 0xc080007f00000000

def z622 : W := mkw 0xae5d2e43a0043f48 0x2b974b90e8010fd2 0xc01c0e03e0003f02 0x30070380f8000fc0

def z623 : W := mkw 0x02518a7310a6384c 0x8094629cc4298e13 0x98d38ef300ee381e 0xa634e3bcc03b8e07

def z624 : W := mkw 0x00553f056b74fbe9 0x00154fc15add3efa 0xffffff0fffffffff 0x7fffffc3ffffffff

def z625 : W := mkw 0x2dae77056b79dff1 0x0b6b9dc15ade77fc 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z626 : W := mkw 0xc6f989ffb09f6d0c 0xb1be627fec27db43 0xdeff81ffe01fff1d 0xf7bfe07ff807ffc7

def z627 : W := mkw 0x04a8008880000000 0x012a002220000000 0x402c000ce0000000 0x500b000338000000

def z628 : W := mkw 0x2ffbcb7318bf3c7c 0x8bfef2dcc62fcf1f 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z629 : W := mkw 0x000011040910c0a0 0x0000044102443028 0x000000000011c0e0 0x0000000000047038

def z630 : W := mkw 0x2dff7c00000da698 0x0b7fdf00000369a6 0x18eff000000fc71c 0x063bfc000003f1c7

def z631 : W := mkw 0xefff7fdfeb7ffff9 0x3bffdff7fadffffe 0xffffffffffffffff 0xffffffffffffffff

def z632 : W := mkw 0x41a2518c0d19c0b0 0x506894630346702c 0x2720710c1f11c0e1 0x49c81c4307c47038

def z633 : W := mkw 0x41a2c1bc1d124024 0x5068b06f07449009 0x27e3f1fc1f000001 0xc9f8fc7f07c00000

def z634 : W := mkw 0xc6580157a01f6d00 0x31960055e807db40 0xd01c0003e01fff00 0x34070000f807ffc0

def z635 : W := mkw 0x1ffffffffff6fbed 0x87fffffffffdbefb 0xffffffffffffffff 0xffffffffffffffff

def z636 : W := mkw 0x0000000000000000 0x0000000000000000 0x2720710c1f000001 0x49c81c4307c00000

def z637 : W := mkw 0x02518a721086304c 0x8094629c84218c13 0x1dd38ef0001e38fe 0x8774e3bc00078e3f

def z638 : W := mkw 0x1dff6ccac6c00000 0x077fdb32b1b00000 0xc03c7e0fe7e00002 0x700f1f83f9f80000

def z639 : W := mkw 0x000436016b609be1 0x00010d805ad826f8 0xe11c7e03ffe03fe2 0x38471f80fff80ff8

def z640 : W := mkw 0x0000803010020004 0x0000200c04008001 0x18c380f0000e001c 0x8630e03c00038007

def z641 : W := mkw 0x43f3cbfb1cbf387c 0xd0fcf2fec72fce1f 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z642 : W := mkw 0x5fffffffdffff8fc 0xd7fffffff7fffe3f 0xfffffffffffff8ff 0xfffffffffffffe3f

def z643 : W := mkw 0x1daa408884000000 0x076a902221000000 0x0000000000000000 0x0000000000000000

def z644 : W := mkw 0x0000020120201b41 0x00000080480806d0 0x0000000000003f00 0x0000000000000fc0

def z645 : W := mkw 0x000080a814000000 0x0000202a05000000 0x220001fc1f000001 0xc880007f07c00000

def z646 : W := mkw 0x60001314091ff6fc 0x580004c50247fdbf 0x18000000001ffffc 0x060000000007ffff

def z647 : W := mkw 0x20000000000d2418 0x0800000000034906 0x18000000000e001c 0x0600000000038007

def z648 : W := mkw 0xc6f800dba00f2d00 0x31be0036e803cb40 0xd0dc00f3e00e3f00 0xb437003cf8038fc0

def z649 : W := mkw 0x0200011108320824 0x80800044420c8209 0x0000000000000000 0x0000000000000000

def z650 : W := mkw 0xeffb48da800f2418 0x3bfed236a003c906 0x18c380f0000e001c 0x8630e03c00038007

def z651 : W := mkw 0x05fac0ea94000000 0x017eb03aa5000000 0xe7fff1ffff000001 0xf9fffc7fffc00000

def z652 : W := mkw 0x2c5d2e0162643f49 0x0b174b8058990fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z653 : W := mkw 0x0dff6cca80000000 0x037fdb32a0000000 0xc7ffffffe0000003 0xf1fffffff8000000

def z654 : W := mkw 0x0200020100243848 0x8080008040090e12 0x0000000000003800 0x0000000000000e00

def z655 : W := mkw 0xefffffffb8bffffc 0xbbffffffee2fffff 0xfffffffff8ffffff 0xfffffffffe3fffff

def z656 : W := mkw 0xc6f90bdfa01f7d48 0x31be42f7e807df52 0xdfff8fffe01fffff 0xf7ffe3fff807ffff

def z657 : W := mkw 0x2dfe7400000da690 0x0b7f9d00000369a4 0x14fc7000001fff00 0x053f1c000007ffc0

def z658 : W := mkw 0x0004340000008280 0x00010d00000020a0 0x002c70000001c700 0x000b1c00000071c0

def z659 : W := mkw 0x0004370108309ae0 0x00010dc0420c26b8 0xa73c7f0318f1ffe3 0x29cf1fc0c63c7ff8

def z660 : W := mkw 0x41a2d3bd1d3bd8f4 0x5068b4ef474ef63d 0xbff3ffff1ffff8ff 0xeffcffffc7fffe3f

def z661 : W := mkw 0x2c59080000042408 0x0b16420000010902 0x0000000000000000 0x0000000000000000

def z662 : W := mkw 0x0000000000000000 0x0000000000000000 0x1dc38000001e00fc 0x0770e0000007803f

def z663 : W := mkw 0x00518b6318b01860 0x001462d8c62c0618 0xa7d38ff318f038e3 0xa9f4e3fcc63c0e38

def z664 : W := mkw 0xc4f800cea0094500 0x313e0033a8025140 0xc6fc01ffe001c701 0xf1bf007ff80071c0

def z665 : W := mkw 0x01f3c8ea14800000 0x007cf23a85200000 0xa7f3ffff1fe00003 0xe9fcffffc7f80000

def z666 : W := mkw 0xc6f90bdfa0bf7d48 0xb1be42f7e82fdf52 0xd6fc0fffe0ffff03 0xf5bf03fff83fffc0

def z667 : W := mkw 0x0102500000008090 0x0040940000002024 0x0903f000000000fc 0x0240fc000000003f

def z668 : W := mkw 0x000437052010dbc0 0x00010dc1480436f0 0xc73c7f0fe011ffe3 0x71cf1fc3f8047ff8

def z669 : W := mkw 0x29077e004b6092f9 0x0a41df8012d824be 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z670 : W := mkw 0x000436004b6092e1 0x00010d8012d824b8 0xe73c7f0fffe000e3 0x79cf1fc3fff80038

def z671 : W := mkw 0x000080201d000024 0x4000200807400009 0x200000001f000000 0x0800000007c00000

def z672 : W := mkw 0x2daa400000090410 0x0b6a900000024104 0x0000000000000000 0x0000000000000000

def z673 : W := mkw 0x2dfb4a00000d3458 0x0b7ed28000034d16 0x1dd38e00001e38fe 0x0774e38000078e3f

def z674 : W := mkw 0x40000010000b0014 0x500000040002c005 0x18000000000e001c 0x0600000000038007

def z675 : W := mkw 0x02018b3118b6386c 0x808062cc462d8e1b 0x39038e0018fe38fe 0x0e40e380063f8e3f

def z676 : W := mkw 0x01a2d0a81d0080b4 0x4068b42a0740202d 0x2fe3f1fc1f0000fd 0xcbf8fc7f07c0003f

def z677 : W := mkw 0x5dffedfedfd24024 0x577ffb7fb7f49009 0xe7ffffffffe00003 0xf9fffffffff80000

def z678 : W := mkw 0x1dae6488c6400000 0x076b992231900000 0xe73c7f0fffe00003 0x79cf1fc3fff80000

def z679 : W := mkw 0x0004b7357b72dbe5 0x00012dcd5edcb6f9 0xffffffffffffffff 0xffffffffffffffff

def z680 : W := mkw 0x0000813018120024 0x0000204c06048009 0x220001f018000001 0x8880007c06000000

def z681 : W := mkw 0x1dffeeeadee0106c 0x877ffbbab7b8041b 0xefffffffffe000ff 0xfbfffffffff8003f

def z682 : W := mkw 0xc7fac1ffb41f6d14 0x71feb07fed07db45 0xdeff81ffe01fff1d 0xf7bfe07ff807ffc7

def z683 : W := mkw 0x43f7ffff7ffffbfd 0xd0fdffffdffffeff 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x000188201080000c 0x8000620804200003 0x080380000000001c 0x0200e00000000007

def z685 : W := mkw 0x2000100000098690 0x08000400000261a4 0x000000000001c700 0x00000000000071c0

def z686 : W := mkw 0xc2000315283f7d6c 0xb08000c54a0fdf5b 0x18000000001ffffc 0x060000000007ffff

def z687 : W := mkw 0x0000010108300820 0x00000040420c0208 0xa200010318e00001 0x28800040c6380000

def z688 : W := mkw 0x41a2c1bc141b4000 0x1068b06f0506d000 0x37e3f1fc1f1fc001 0xcdf8fc7f07c7f000

def z689 : W := mkw 0x000436004b6092e1 0x00010d8012d824b8 0x253c7e001ff1ffe2 0x094f1f8007fc7ff8

def z690 : W := mkw 0x1ffbc8fa9486200c 0x87fef23ea5218803 0x18c380f0000e001c 0x8630e03c00038007

def z691 : W := mkw 0x2dff6e0000043648 0x0b7fdb8000010d92 0x05fffe0000003f02 0x017fff8000000fc0

def z692 : W := mkw 0x0353db731db6b8fc 0xc0d4f6dcc76dae3f 0xbfd3fff31ffe38ff 0xaff4fffcc7ff8e3f

def z693 : W := mkw 0x1dfffceadfc080b4 0x477fff3ab7f0202d 0xefffffffffe000ff 0xfbfffffffff8003f

def z694 : W := mkw 0x1907fc205fc080b4 0x4641ff0817f0202d 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z695 : W := mkw 0x43f3c8fa148f201c 0xd0fcf23e8523c807 0x18c380f0000e001c 0x8630e03c00038007

def z696 : W := mkw 0x2c5d2e0000043648 0x0b174b8000010d92 0x1ddf8e00001e3ffe 0x0777e38000078fff

def z697 : W := mkw 0xddae648ce6494500 0x376b992339925140 0x402c700ce701c700 0x500b1c0339c071c0

def z698 : W := mkw 0x00518a6218a0106c 0x801462988628041b 0xafd38ff318e000ff 0xabf4e3fcc638003f

def z699 : W := mkw 0x0000010008100020 0x0000004002040008 0x27000100181000e1 0x09c0004006040038

def z700 : W := mkw 0x0004260000001240 0x0001098000000490 0x001c0e0000003f02 0x0007038000000fc0

def z701 : W := mkw 0x2fff7f53001fbed8 0x0bffdfd4c007efb6 0x9ffffff3001fffff 0xa7fffffcc007ffff

def z702 : W := mkw 0x400081bc1d124024 0x5000206f07449009 0x3fc381fc1f1e00fd 0xcff0e07f07c7803f

def z703 : W := mkw 0x0000010409104020 0x0000004102441008 0x2200010c1f000001 0x4880004307c00000

def z704 : W := mkw 0x0255bf735bf6baed 0x80956fdcd6fdaebb 0xbfd3fff31ffe38ff 0xaff4fffcc7ff8e3f

def z705 : W := mkw 0x41a2c1bc141b4014 0x5068b06f0506d005 0x1ee381fc001fc01d 0xc7b8e07f0007f007

def z706 : W := mkw 0x01a2d0201d0980b4 0x4068b4080742602d 0x3de3f0001f1fc0fc 0x0f78fc0007c7f03f

def z707 : W := mkw 0x2907fe205be092fd 0x8a41ff8816f824bf 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z708 : W := mkw 0x0dffeca856400000 0x037ffb2a15900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z709 : W := mkw 0x1dffecead6c42000 0x077ffb3ab5b10800 0xf7fffffffffe3803 0xfdffffffffff8e00

def z710 : W := mkw 0x0004a46252c00000 0x0001291894b00000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z711 : W := mkw 0x41a2d1b81d1b80b4 0x5068b46e0746e02d 0x3fc3f1f01f1e00fd 0x8ff0fc7c07c7803f

def z712 : W := mkw 0x82518b73b8b6396c 0xa09462dcee2d8e5b 0xffd38ff3f8fe38ff 0xbff4e3fcfe3f8e3f

def z713 : W := mkw 0x41a2d1bd3d1bc9b4 0x5068b46f4f46f26d 0x3fe3f1fc1f1ffffd 0xcff8fc7f07c7ffff

def z714 : W := mkw 0x0001893018920024 0x0000624c06248009 0x3fc38ff018fe00ff 0x8ff0e3fc063f803f

def z715 : W := mkw 0xc6a801dfa01f6d00 0x31aa0077e807db40 0xd22c01ffe01fff01 0xf48b007ff807ffc0

def z716 : W := mkw 0x2dff7e88800db6d8 0x0b7fdfa220036db6 0x5dfffe0ce01ffffe 0x577fff833807ffff

def z717 : W := mkw 0x05fbc8ea94800000 0x017ef23aa5200000 0xe7ffffffffe00003 0xf9fffffffff80000

def z718 : W := mkw 0xc5aad1bdbd1bcdb4 0x716ab46f6f46f36d 0xfffff1ffff1ffffd 0xfffffc7fffc7ffff

def z719 : W := mkw 0x400081bd3d124924 0x5000206f4f449249 0xe20001ffff000001 0xf880007fffc00000

def z720 : W := mkw 0x44f801de801f6400 0x113e0077a007d900 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z721 : W := mkw 0x02510b5308363868 0x009442d4c20d8e1a 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z722 : W := mkw 0x3dff7ecac6cdb6d8 0x0f7fdfb2b1b36db6 0xddfffe0fe7fffffe 0x777fff83f9ffffff

def z723 : W := mkw 0xdb07ed3576df6d00 0x36c1fb4d5db7db40 0x3103fe001fffff02 0x0c40ff8007ffffc0

def z724 : W := mkw 0x05fee4ead6400000 0x017fb93ab5900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z725 : W := mkw 0x2c5d3e00000db6d8 0x0b174f8000036db6 0x1ddf8e00001ffffe 0x0777e3800007ffff

def z726 : W := mkw 0x20553e00000db6d8 0x08154f8000036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z727 : W := mkw 0x1dfbdbefbdb0dbe1 0x077ef6fbef6c36f8 0x00c380f00011ffe0 0x8030e03c00047ff8

def z728 : W := mkw 0x02518b7719b6786c 0x809462ddc66d9e1b 0xbfd38fff1ffe38ff 0xeff4e3ffc7ff8e3f

def z729 : W := mkw 0x0004a4a856400000 0x0001292a15900000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z730 : W := mkw 0x1a552e4342e43848 0x86954b90d0b90e12 0x80100e0300e03802 0x20040380c0380e00

def z731 : W := mkw 0x0054244242400000 0x0015091090900000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z732 : W := mkw 0xeb077fdfa012dbd8 0x3ac1dff7e804b6f6 0xcb03ffffe00000ff 0xf2c0fffff800003f

def z733 : W := mkw 0x1fae6799ce76386c 0x87eb99e6739d8e1b 0x582c700ce71e38fc 0x560b1c0339c78e3f

def z734 : W := mkw 0xafff7e42800db6d8 0x2bffdf90a0036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z735 : W := mkw 0x0251897318b20824 0x8094625cc62c8209 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z736 : W := mkw 0x29577e00000db6d8 0x0a55df8000036db6 0x1dd3fe00001ffffe 0x0774ff800007ffff

def z737 : W := mkw 0xc4a98aacb8a9556c 0xb12a62ab2e2a555b 0x692f8e0cf8e1c7fe 0x5a4be3833e3871ff

def z738 : W := mkw 0x0dff7e00000992d0 0x037fdf80000264b4 0x1dfffe00001ffffe 0x077fff800007ffff

def z739 : W := mkw 0xc6fc36dacb6fb6e1 0x31bf0db6b2dbedb8 0x31c07ef01fee00e2 0x8c701fbc07fb8038

def z740 : W := mkw 0xc7fa41dfa41f6d00 0x31fe9077e907db40 0xd6fc71ffe71fff01 0xf5bf1c7ff9c7ffc0

def z741 : W := mkw 0x875ad063bd04adb4 0x61d6b418ef412b6d 0xe91ff003ff003ffc 0x3a47fc00ffc00fff

def z742 : W := mkw 0x86580157a0166d00 0x21960055e8059b40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z743 : W := mkw 0x29035a00000db6d8 0x0a40d68000036db6 0x18038000001ffffc 0x0600e0000007ffff

def z744 : W := mkw 0xd20081fffef24924 0xb480207fffbc9249 0xe20001ffffe00001 0xf880007ffff80000

def z745 : W := mkw 0x02518b7310963848 0x009462dcc4258e12 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z746 : W := mkw 0xddae748ce749c590 0x776b9d2339d27164 0x402c700ce701c700 0x500b1c0339c071c0

def z747 : W := mkw 0x0004240042400000 0x0001090010900000 0xe73c7f0ffff1ff03 0x79cf1fc3fffc7fc0

def z748 : W := mkw 0x300092ead6cdb6d8 0x0c0024bab5b36db6 0xfa0001fffffffffd 0xfe80007fffffffff

def z749 : W := mkw 0x42f001df201f6900 0x10bc0077c807da40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z750 : W := mkw 0x19a7eca856c00000 0x0669fb2a15b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z751 : W := mkw 0x02518b7218b6306c 0x809462dc862d8c1b 0x3fc38ff018fe00ff 0x8ff0e3fc063f803f

def z752 : W := mkw 0x000081357b724925 0x0000204d5edc9249 0xe20001ffffe00001 0xf880007ffff80000

def z753 : W := mkw 0x2faef57318bb8eb4 0x8bebbd5cc62ee3ad 0xa22c71f318e1c701 0xa88b1c7cc63871c0

def z754 : W := mkw 0x0004a42052400000 0x0001290814900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z755 : W := mkw 0x2dff7e0000adb6d8 0x8b7fdf80002b6db6 0x1dfffe0000fffffe 0x077fff80003fffff

def z756 : W := mkw 0x41a2d0bc150bc094 0x5068b42f0542f025 0x1de3f0fc071fc0fc 0xc778fc3f01c7f03f

def z757 : W := mkw 0x0255bc7673c6e38d 0x80956f1d9cf1b8e3 0x58eff0fce70fc71c 0xd63bfc3f39c3f1c7

def z758 : W := mkw 0x400091bc1d12c0a4 0x5000246f0744b029 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z759 : W := mkw 0x00518b6318b43868 0x001462d8c62d0e1a 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z760 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xbbc38ff318ee00ff 0xaef0e3fcc63b803f

def z761 : W := mkw 0x20001200000db6d8 0x0800048000036db6 0x1dc38000001ffffc 0x0770e0000007ffff

def z762 : W := mkw 0x000427056a705960 0x000109c15a9c1658 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z763 : W := mkw 0x000437156b72dbe5 0x00010dc55adcb6f9 0xff3c7f0fffffffff 0x7fcf1fc3ffffffff

def z764 : W := mkw 0x41a2c1b81c1b0034 0x5068b06e0706c00d 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z765 : W := mkw 0x2dff7e00424db6d8 0x0b7fdf8010936db6 0x3dfffe001ffffffe 0x0f7fff8007ffffff

def z766 : W := mkw 0x3dffecead6c00600 0x0f7ffb3ab5b00180 0xe7ffffffffe00703 0xf9fffffffff801c0

def z767 : W := mkw 0xc7fa41dfa01f6d00 0x31fe9077e807db40 0xd7fff1ffe01fff01 0xf5fffc7ff807ffc0

def z768 : W := mkw 0xdffa41dfa41f6d00 0x37fe9077e907db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z769 : W := mkw 0x2dfb49056b7d6d39 0x0b7ed2415adf5b4e 0xfac3810fffee001d 0x7eb0e043fffb8007

def z770 : W := mkw 0x41a2c1bc1c1b4024 0x1068b06f0706d009 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z771 : W := mkw 0x2c5d3e000004b6c8 0x0b174f8000012db2 0x1dfffe00001ffffe 0x077fff800007ffff

def z772 : W := mkw 0x01a2d1ac1d19c0b0 0x0068b46b0746702c 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z773 : W := mkw 0xc6a801dfa01b4d00 0x31aa0077e806d340 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z774 : W := mkw 0x01f77e00000db2d8 0x007ddf8000036cb6 0x1dfffe00001ffffe 0x077fff800007ffff

def z775 : W := mkw 0x2dff7e00426db6d9 0x0b7fdf80109b6db6 0x1dfffe0000fffffe 0x077fff80003fffff

def z776 : W := mkw 0x020013152936fbe1 0x008004c54a4dbef8 0x10000000001fffe0 0x040000000007fff8

def z777 : W := mkw 0x2dae7600000db6d8 0x0b6b9d8000036db6 0x1deff000001ffffc 0x077bfc000007ffff

def z778 : W := mkw 0x3c5d2e43e2e43f49 0x0f174b90f8b90fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z779 : W := mkw 0x29077e00000db6d8 0x0a41df8000036db6 0x1d3ffe00001ffffe 0x074fff800007ffff

def z780 : W := mkw 0x2dfe7400000da690 0x0b7f9d00000369a4 0x1dfff000001ffffc 0x077ffc000007ffff

def z781 : W := mkw 0x01a2d0a81d0980b4 0x4068b42a0742602d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z782 : W := mkw 0x5dffecead6c90010 0x577ffb3ab5b24004 0xe7ffffffffe00003 0xf9fffffffff80000

def z783 : W := mkw 0x14fca4ead6c00000 0x053f293ab5b00000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z784 : W := mkw 0x020013152932dbe5 0x808004c54a4cb6f9 0x000000000011ffe0 0x0000000000047ff8

def z785 : W := mkw 0x0107fe205fe092fd 0xc041ff8817f824bf 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z786 : W := mkw 0x0000813018120024 0x0000204c06048009 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z787 : W := mkw 0x02518a6310a43848 0x80946298c4290e12 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z788 : W := mkw 0x5dae748ce749c391 0x576b9d2339d270e4 0x402c700ce701c700 0x500b1c0339c071c0

def z789 : W := mkw 0x43f35acf05adf8d8 0xd0fcd6b3c16b7e36 0x80307e0f07e1f802 0x600c1f83c1f87e00

def z790 : W := mkw 0x29a77e00000992d8 0x0a69df80000264b6 0x1dfffe00001ffffe 0x077fff800007ffff

def z791 : W := mkw 0x000436046340d3c1 0x00010d8118d034f0 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z792 : W := mkw 0xedae748ce349c791 0x3b6b9d2338d271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z793 : W := mkw 0x61a2d1bc1d1bc6b4 0x5868b46f0746f1ad 0x3fe3f1fc1f1fc7fd 0xcff8fc7f07c7f1ff

def z794 : W := mkw 0xc2a0019d201f6d00 0x30a800674807db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z795 : W := mkw 0x0dff7e000004b2c8 0x037fdf8000012cb2 0x1dfffe00001ffffe 0x077fff800007ffff

def z796 : W := mkw 0x0dffec6252c00000 0x037ffb1894b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z797 : W := mkw 0xcffb49dfa01f6d00 0x33fed277e807db40 0xd6ff81ffe01fff01 0xf5bfe07ff807ffc0

def z798 : W := mkw 0xc6f909dfa01f6d00 0x31be4277e807db40 0xd7ff8fffe01fff03 0xf5ffe3fff807ffc0

def z799 : W := mkw 0x1907fe205fe092ed 0x8641ff8817f824bb 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z800 : W := mkw 0xc5ae748ce749c791 0x716b9d2339d271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z801 : W := mkw 0x0000011520124900 0x0000004548049240 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z802 : W := mkw 0x04f80000000d2400 0x013e000000034900 0x1dff8000001ffffc 0x077fe0000007ffff

def z803 : W := mkw 0x1c5dac62d2c00000 0x07176b18b4b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z804 : W := mkw 0xae5d2e43e2643f49 0x2b974b90f8990fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z805 : W := mkw 0x06f801dfa0166900 0x01be0077e8059a40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z806 : W := mkw 0x0200817739b24925 0x8080205dce6c9249 0xa20001f318e00001 0xa880007cc6380000

def z807 : W := mkw 0x1957ec6256c00000 0x0655fb1895b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z808 : W := mkw 0x1dfe64cac6400000 0x077f9932b1900000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z809 : W := mkw 0x00018b3118b2186c 0x800062cc462c861b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z810 : W := mkw 0x0102d1341d12c0b4 0x4040b44d0744b02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z811 : W := mkw 0x41a2d0b81d0b80b4 0x5068b42e0742e02d 0x3fe3f1fc1f0e00fd 0xcff8fc7f07c3803f

def z812 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xbfff8ff318ffffff 0xafffe3fcc63fffff

def z813 : W := mkw 0x02510b5300b63848 0x809442d4c02d8e12 0x9fd38ff300fe38ff 0xa7f4e3fcc03f8e3f

def z814 : W := mkw 0xc6f800dfa00f6d00 0x31be0037e803db40 0xd0fc00ffe00fff00 0xf43f003ff803ffc0

def z815 : W := mkw 0x1055acead6c00000 0x04156b3ab5b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z816 : W := mkw 0x2dff7e00424db6d8 0x0b7fdf8010936db6 0xddfffe03e0fffffe 0x377fff80f83fffff

def z817 : W := mkw 0x02518b731db6386c 0xc09462dcc76d8e1b 0xbfd38ff31ffe38ff 0xaff4e3fcc7ff8e3f

def z818 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xd0dc00f3e01fff00 0xb437003cf807ffc0

def z819 : W := mkw 0x5c5d3d56cbdbc0b4 0x57174f55b2f6f02d 0xd81c0e03e0ffc0fe 0x36070380f83ff03f

def z820 : W := mkw 0x0004270562705b41 0x000109c1589c16d0 0xe73c7f0ffff1ff03 0x79cf1fc3fffc7fc0

def z821 : W := mkw 0x1dffecead6c90000 0x077ffb3ab5b24000 0xf7ffffffffffc003 0xfdfffffffffff000

def z822 : W := mkw 0xc20437156b72dbe1 0x30810dc55adcb6f8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z823 : W := mkw 0x6c5dafbc1d16766c 0x5b176bef07459d9b 0x221c0ffc1f003f03 0xc88703ff07c00fc0

def z824 : W := mkw 0x4000019d20124900 0x1000006748049240 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z825 : W := mkw 0xc20013152932dbe1 0x308004c54a4cb6f8 0x000000000011ffe0 0x0000000000047ff8

def z826 : W := mkw 0x420081ff7ff24925 0xd080207fdffc9249 0xe20001ffffe00001 0xf880007ffff80000

def z827 : W := mkw 0x86598b7398b63c6c 0xa19662dce62d8f1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z828 : W := mkw 0x86f80153a01f2d00 0x21be0054e807cb40 0xd6fc01f3e01fff01 0xb5bf007cf807ffc0

def z829 : W := mkw 0x3dffecead6c90410 0x0f7ffb3ab5b24104 0xe7ffffffffe00003 0xf9fffffffff80000

def z830 : W := mkw 0x0102d0301d0280b4 0x4040b40c0740a02d 0x39c3f0f01f0e00fc 0x8e70fc3c07c3803f

def z831 : W := mkw 0x2dff7ecac24db6d8 0x0b7fdfb2b0936db6 0xffffffffffffffff 0xffffffffffffffff

def z832 : W := mkw 0xbe5d2e43e2c43f48 0x2f974b90f8b10fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z833 : W := mkw 0x6daad1bc1d1bc4b4 0x5b6ab46f0746f12d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z834 : W := mkw 0x0dff6ccac2400000 0x037fdb32b0900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z835 : W := mkw 0x00510a00000d3448 0x0014428000034d12 0x1dd38e00001ffffe 0x0774e3800007ffff

def z836 : W := mkw 0xddffecead6c90400 0x377ffb3ab5b24100 0xe7ffffffffe00003 0xf9fffffffff80000

def z837 : W := mkw 0x86f801cfa0146d00 0x21be0073e8051b40 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z838 : W := mkw 0x41a2d1bd3d1bc9b4 0x5068b46f4f46f26d 0xffe3f1ffff1fc0fd 0xfff8fc7fffc7f03f

def z839 : W := mkw 0x45aad1bc9d1bc0b4 0x516ab46f2746f02d 0x7feff1fcff1fc0fd 0xdffbfc7f3fc7f03f

def z840 : W := mkw 0xc25001dfa0166900 0x30940077e8059a40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z841 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xe23c7fffffe00003 0xf88f1ffffff80000

def z842 : W := mkw 0x000001cfa0104900 0x00000073e8041240 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z843 : W := mkw 0xc6f909dfa01f6d08 0x31be4277e807db42 0xdeff81ffe01fff1d 0xf7bfe07ff807ffc7

def z844 : W := mkw 0x01a2500000098090 0x0068940000026024 0x1dfff000001ffffc 0x077ffc000007ffff

def z845 : W := mkw 0xfffbc8fa948f2418 0x3ffef23ea523c906 0x18c380f0000e001c 0x8630e03c00038007

def z846 : W := mkw 0x2d5f7e00000db6d8 0x0b57df8000036db6 0x191ffe00001ffffe 0x0647ff800007ffff

def z847 : W := mkw 0x1dffecead6c00014 0x477ffb3ab5b00005 0xefffffffffe0001f 0xfbfffffffff80007

def z848 : W := mkw 0x0004b6205be092e5 0x80012d8816f824b9 0x21007e001fe000e2 0x08401f8007f80038

def z849 : W := mkw 0x0200837318b21864 0x808020dcc62c8619 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z850 : W := mkw 0x0050014720104900 0x00140051c8041240 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z851 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xdfff81ffe01ffffd 0xf7ffe07ff807ffff

def z852 : W := mkw 0x3dff7ecac2cdb6d8 0x0f7fdfb2b0b36db6 0xdfffffffe0ffffff 0xf7fffffff83fffff

def z853 : W := mkw 0x41a6e6b9766b1b55 0x5069b9ae5d9ac6d5 0xd8df8ef3e0ee3f1e 0xb637e3bcf83b8fc7

def z854 : W := mkw 0x43a2d1bd1d3bc8b4 0xd0e8b46f474ef22d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z855 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xfffffffffffe00ff 0xffffffffffff803f

def z856 : W := mkw 0xe6f801dfa01f6d18 0x39be0077e807db46 0xdefc01ffe01fff1d 0xf7bf007ff807ffc7

def z857 : W := mkw 0x06f80157201f6d00 0x01be0055c807db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z858 : W := mkw 0x3dff7e00464db6d8 0x0f7fdf8011936db6 0x1dfffe00071ffffe 0x077fff8001c7ffff

def z859 : W := mkw 0xc6f801dfa0bf6d00 0xb1be0077e82fdb40 0xd6fc01ffe0ffff01 0xf5bf007ff83fffc0

def z860 : W := mkw 0xc6a8019da01f6d00 0x31aa00676807db40 0x56ec01fce01fff01 0xd5bb007f3807ffc0

def z861 : W := mkw 0x0dff7c00000da490 0x037fdf0000036924 0x1dfffe00001ffffe 0x077fff800007ffff

def z862 : W := mkw 0x3907fe205fe092f9 0x0e41ff8817f824be 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z863 : W := mkw 0xc6580157a01f6d00 0x31960055e807db40 0xd6dc01f3e01fff01 0xb5b7007cf807ffc0

def z864 : W := mkw 0xc6f801dfa91f6d24 0x71be0077ea47db49 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z865 : W := mkw 0x29a77e00000db6d8 0x0a69df8000036db6 0x1de3fe00001ffffe 0x0778ff800007ffff

def z866 : W := mkw 0x2dff7e00424db6d8 0x0b7fdf8010936db6 0x5dfffe0ce71ffffe 0x577fff8339c7ffff

def z867 : W := mkw 0x02552e4342e43a49 0x80954b90d0b90e92 0x80100e0300e03802 0x20040380c0380e00

def z868 : W := mkw 0xc4f800cea00d6500 0x313e0033a8035940 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z869 : W := mkw 0x60001315293ffffd 0x580004c54a4fffff 0x18000000001ffffc 0x060000000007ffff

def z870 : W := mkw 0x00018a3018a2106c 0x8000628c0628841b 0x39c38ef018ee00fe 0x8e70e3bc063b803f

def z871 : W := mkw 0x04f800ca80000000 0x013e0032a0000000 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z872 : W := mkw 0x2dfb4a00000d3458 0x0b7ed28000034d16 0x1dff8e00001ffffe 0x077fe3800007ffff

def z873 : W := mkw 0x1907ecead6c00000 0x0641fb3ab5b00000 0xe73fffffffe00003 0xf9cffffffff80000

def z874 : W := mkw 0xd20081ffffd24924 0x7480207ffff49249 0xe20001ffffe00001 0xf880007ffff80000

def z875 : W := mkw 0x21025200000db6d8 0x0840948000036db6 0x1903f000001ffffc 0x0640fc000007ffff

def z876 : W := mkw 0x02518a7310a6384c 0x8094629cc4298e13 0x9dd38ef300fe38fe 0xa774e3bcc03f8e3f

def z877 : W := mkw 0x42518b7719b6786c 0xd09462ddc66d9e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z878 : W := mkw 0x04f801cfa01d6d00 0x013e0073e8075b40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z879 : W := mkw 0x06598b7318b63c6c 0x819662dcc62d8f1b 0xbfdf8ff318fe3fff 0xaff7e3fcc63f8fff

def z880 : W := mkw 0x1dffecead6c42400 0x077ffb3ab5b10900 0xe7ffffffffe03f03 0xf9fffffffff80fc0

def z881 : W := mkw 0x29577e000004b2d8 0x0a55df8000012cb6 0x1dfffe00001ffffe 0x077fff800007ffff

def z882 : W := mkw 0x11a6e4ead6c00000 0x0469b93ab5b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z883 : W := mkw 0x01a2c0a814000000 0x0068b02a05000000 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z884 : W := mkw 0xc20081bd3d124924 0x7080206f4f449249 0x220001fc1f000001 0xc880007f07c00000

def z885 : W := mkw 0xdef909dfa09f6d00 0x37be4277e827db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z886 : W := mkw 0x7dae748cc749c690 0x5f6b9d2331d271a4 0x402c700ce701c700 0x500b1c0339c071c0

def z887 : W := mkw 0xc6f909dfa09f6d08 0xb1be4277e827db42 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z888 : W := mkw 0x41a6748c4749c090 0x50699d2311d27024 0x402c700ce701c000 0x500b1c0339c07000

def z889 : W := mkw 0x41a2519c091bc0b0 0x106894670246f02c 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z890 : W := mkw 0x1cfd2ccac2c00000 0x073f4b32b0b00000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z891 : W := mkw 0x02518b7718b6786c 0x809462ddc62d9e1b 0xbff38fff18fff8ff 0xeffce3ffc63ffe3f

def z892 : W := mkw 0x1c5dacead6c00000 0x07176b3ab5b00000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z893 : W := mkw 0x2fff7e42008db6d8 0x8bffdf9080236db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z894 : W := mkw 0x02518b7738b6796c 0x809462ddce2d9e5b 0xbfd38ff318ffffff 0xaff4e3fcc63fffff

def z895 : W := mkw 0x2dff7e00434db6d9 0x0b7fdf8010d36db6 0x1dfffe00071ffffe 0x077fff8001c7ffff

def z896 : W := mkw 0x0005be205be092e1 0x00016f8816f824b8 0x2103fe001fe000e2 0x0840ff8007f80038

def z897 : W := mkw 0x86f800cba00d2d00 0x21be0032e8034b40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z898 : W := mkw 0x3dae748ce749c791 0x0f6b9d2339d271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z899 : W := mkw 0x200437056b70dbf9 0x08010dc15adc36fe 0xef3c7f0ffff1ffff 0x7bcf1fc3fffc7fff

def z900 : W := mkw 0x1004a4ead6c00000 0x0401293ab5b00000 0xe3007fffffe00003 0xf8c01ffffff80000

def z901 : W := mkw 0x40009134191bc0b4 0x5000244d0646f02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z902 : W := mkw 0x44f8019d201f6d00 0x113e00674807db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z903 : W := mkw 0x000436056b60dbe1 0x00010d815ad836f8 0xe13c7e0fffe1ffe2 0x784f1f83fff87ff8

def z904 : W := mkw 0xc65801dfa01f6d00 0x31960077e807db40 0xd21c01ffe01fff01 0xf487007ff807ffc0

def z905 : W := mkw 0x000436004b6092e1 0x00010d8012d824b8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z906 : W := mkw 0x0106f6205f6092e1 0x0041bd8817d824b8 0x2103fe001fe000e2 0x0840ff8007f80038

def z907 : W := mkw 0x02518a7218a6306c 0x8094629c86298c1b 0x3dd38ef018fe38fe 0x8f74e3bc063f8e3f

def z908 : W := mkw 0x41a2d0b81d0b80b4 0x5068b42e0742e02d 0x3de3f0f01f1fc0fc 0x8f78fc3c07c7f03f

def z909 : W := mkw 0x0250837318363864 0x009420dcc60d8e19 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z910 : W := mkw 0x9e5d2e43e2e43d48 0xa7974b90f8b90f52 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z911 : W := mkw 0x02518a7318a6386c 0x8094629cc6298e1b 0xb9d38ef318ee38fe 0xae74e3bcc63b8e3f

def z912 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xf7fc0ffff8ffff03 0xfdff03fffe3fffc0

def z913 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x18df8e00001ffffe 0x0637e3800007ffff

def z914 : W := mkw 0x02518b7739b6796d 0x809462ddce6d9e5b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z915 : W := mkw 0x1dafecead6c00000 0x076bfb3ab5b00000 0xe32fffffffe00003 0xf8cbfffffff80000

def z916 : W := mkw 0x2dff7e42800db6d8 0x0b7fdf90a0036db6 0xddfffe03e01ffffe 0x377fff80f807ffff

def z917 : W := mkw 0x000437044b50d2e0 0x00010dc112d434b8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z918 : W := mkw 0x0200015720124900 0x00800055c8049240 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z919 : W := mkw 0x000435056b50c9a0 0x00010d415ad43268 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z920 : W := mkw 0x82518b7338b63d6c 0xa09462dcce2d8f5b 0xbfd38ff318fe3fff 0xaff4e3fcc63f8fff

def z921 : W := mkw 0x01a2d134191bc0b4 0x0068b44d0646f02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z922 : W := mkw 0x6dff7e88040db6d8 0x5b7fdfa201036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z923 : W := mkw 0x00518b311836386c 0x001462cc460d8e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z924 : W := mkw 0x3dff7e00c24db6d8 0x0f7fdf8030936db6 0x5dfffe00e01ffffe 0x177fff803807ffff

def z925 : W := mkw 0x000424cac2400000 0x00010932b0900000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z926 : W := mkw 0x00511a000004b2c8 0x0014468000012cb2 0x1dd38e00001ffffe 0x0774e3800007ffff

def z927 : W := mkw 0xeffa41dfa01f6d10 0x3bfe9077e807db44 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z928 : W := mkw 0xc7fa41dfa41f6d10 0x71fe9077e907db44 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z929 : W := mkw 0x000437056250dbc0 0x00010dc1589436f0 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z930 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x18e3f0fc071fc0fc 0xc638fc3f01c7f03f

def z931 : W := mkw 0x41a2d1bc3d1bc1b4 0x5068b46f0f46f06d 0x7feff1fcff1fc7fd 0xdffbfc7f3fc7f1ff

def z932 : W := mkw 0x41a2d0b8140b8094 0x5068b42e0502e025 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z933 : W := mkw 0x1907fe205fe092f5 0x4641ff8817f824bd 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z934 : W := mkw 0x00510a0000043048 0x0014428000010c12 0x1dff8e00001ffffe 0x077fe3800007ffff

def z935 : W := mkw 0x19a7ecead6c00000 0x0669fb3ab5b00000 0xe7e3ffffffe00003 0xf9f8fffffff80000

def z936 : W := mkw 0x500081fffff24925 0x5400207ffffc9249 0xe20001ffffe00001 0xf880007ffff80000

def z937 : W := mkw 0xc200817738b24924 0xb080205dce2c9249 0xa20001f318e00001 0xa880007cc6380000

def z938 : W := mkw 0x3dffecead6c42408 0x0f7ffb3ab5b10902 0xe7ffffffffe00003 0xf9fffffffff80000

def z939 : W := mkw 0x000437056b70dbed 0x80010dc15adc36fb 0xef3c7f0ffff1ffff 0x7bcf1fc3fffc7fff

def z940 : W := mkw 0x02018b3118b6386c 0x808062cc462d8e1b 0x3fc38ff018fe38ff 0x8ff0e3fc063f8e3f

def z941 : W := mkw 0x01a25000000da490 0x0068940000036924 0x1de3f000001ffffc 0x0778fc000007ffff

def z942 : W := mkw 0xc6f800dea00f6500 0x31be0037a803d940 0x54fc00fce01fff00 0xd53f003f3807ffc0

def z943 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0x39c38ef018fe38fe 0x8e70e3bc063f8e3f

def z944 : W := mkw 0x21a25200000db6d8 0x0868948000036db6 0x18c38000001ffffc 0x0630e0000007ffff

def z945 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x3fffff0c1f1fffff 0x4fffffc307c7ffff

def z946 : W := mkw 0xc6f800cfa00d6d00 0x31be0033e8035b40 0xc6fc01ffe001ff01 0xf1bf007ff8007fc0

def z947 : W := mkw 0xdffbc8fa948f240c 0xb7fef23ea523c903 0x18c380f0000e001c 0x8630e03c00038007

def z948 : W := mkw 0x25fa5200000db6d8 0x097e948000036db6 0x1dfff000001ffffc 0x077ffc000007ffff

def z949 : W := mkw 0x00518b721896306c 0x001462dc86258c1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z950 : W := mkw 0x1daee4ead6c00000 0x076bb93ab5b00000 0xe73c7fffffe00003 0xf9cf1ffffff80000

def z951 : W := mkw 0x000437056b70dbf5 0x40010dc15adc36fd 0xef3c7f0ffff1ffff 0x7bcf1fc3fffc7fff

def z952 : W := mkw 0xc2500157201f6d00 0x30940055c807db40 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z953 : W := mkw 0x6dae748c6749c791 0x5b6b9d2319d271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z954 : W := mkw 0x20011a00000db6d8 0x0800468000036db6 0x19038e00001ffffe 0x0640e3800007ffff

def z955 : W := mkw 0x120081fffff24925 0x8480207ffffc9249 0xe20001ffffe00001 0xf880007ffff80000

def z956 : W := mkw 0xc6f801dfa81f6d24 0x31be0077ea07db49 0xdefc01ffe01ffffd 0xf7bf007ff807ffff

def z957 : W := mkw 0x865d2e43e2e43f49 0xa1974b90f8b90fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z958 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xf7fc71ffff1fff01 0xfdff1c7fffc7ffc0

def z959 : W := mkw 0xc6f801dfa01f6d0c 0xb1be0077e807db43 0xdefc01ffe01fff1d 0xf7bf007ff807ffc7

def z960 : W := mkw 0x41a2d1bd1d3bc8b4 0x5068b46f474ef22d 0xbfe3f1ff1fffc0fd 0xeff8fc7fc7fff03f

def z961 : W := mkw 0x2907fe205f6092fd 0x4a41ff8817d824bf 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z962 : W := mkw 0xedff7e88800db6d8 0x3b7fdfa220036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z963 : W := mkw 0x1dfbc8ea948d2400 0x077ef23aa5234900 0x10c380f0000e0000 0x8430e03c00038000

def z964 : W := mkw 0x2daf7e00000db6d8 0x0b6bdf8000036db6 0x192ffe00001ffffe 0x064bff800007ffff

def z965 : W := mkw 0x1d5fecead6c00000 0x0757fb3ab5b00000 0xe31fffffffe00003 0xf8c7fffffff80000

def z966 : W := mkw 0x2dff7e42000db6d8 0x0b7fdf9080036db6 0x9ffffff3001fffff 0xa7fffffcc007ffff

def z967 : W := mkw 0x02518a721086304c 0x8094629c84218c13 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z968 : W := mkw 0x40a091bc191bc0a4 0x1028246f0646f029 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z969 : W := mkw 0x2cfd2e00000d3648 0x0b3f4b8000034d92 0x1dff8e00001ffffe 0x077fe3800007ffff

def z970 : W := mkw 0x2e598b7318b63c6c 0x8b9662dcc62d8f1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z971 : W := mkw 0x41a2519c051bc090 0x506894670146f024 0x1fe3f1fc071fc0fd 0xc7f8fc7f01c7f03f

def z972 : W := mkw 0x1004b6205fe092e1 0x04012d8817f824b8 0x21007e001fe000e2 0x08401f8007f80038

def z973 : W := mkw 0x000435056350cb81 0x00010d4158d432e0 0xe73c7f0ffff1ff03 0x79cf1fc3fffc7fc0

def z974 : W := mkw 0x20511a00000db6d8 0x0814468000036db6 0x18c38000001ffffc 0x0630e0000007ffff

def z975 : W := mkw 0x2dff7e88040db6d8 0x0b7fdfa201036db6 0x1dfffe0c071ffffe 0x477fff8301c7ffff

def z976 : W := mkw 0x1dffecead6c90400 0x077ffb3ab5b24100 0xe7ffffffffe1c703 0xf9fffffffff871c0

def z977 : W := mkw 0x00518a6218a4306c 0x8014629886290c1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z978 : W := mkw 0xc2001315293ffff5 0x708004c54a4ffffd 0x18000000001ffffc 0x060000000007ffff

def z979 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0xe23c7f0fffe1ff03 0x788f1fc3fff87fc0

def z980 : W := mkw 0x3ffbc8fa948f241c 0x8ffef23ea523c907 0x18c380f0000e001c 0x8630e03c00038007

def z981 : W := mkw 0x1957ecead6c00000 0x0655fb3ab5b00000 0xe7d3ffffffe00003 0xf9f4fffffff80000

def z982 : W := mkw 0xc7fbc8fa948f241c 0xf1fef23ea523c907 0x18c380f0000e001c 0x8630e03c00038007

def z983 : W := mkw 0x00a4248842400000 0x0029092210900000 0xe7fc7fffffe00003 0xf9ff1ffffff80000

def z984 : W := mkw 0xc6f801dfa0124900 0x31be0077e8049240 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z985 : W := mkw 0x01a25200000992d0 0x00689480000264b4 0x1de3f000001ffffc 0x0778fc000007ffff

def z986 : W := mkw 0x02518b7338b63b6d 0x809462dcce2d8edb 0xbfd38ff318fe3fff 0xaff4e3fcc63f8fff

def z987 : W := mkw 0x0004b6205b6092e5 0x00012d8816d824b9 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z988 : W := mkw 0x400437156b72dbe5 0x50010dc55adcb6f9 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z989 : W := mkw 0xc2a001dfa01b4900 0x30a80077e806d240 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z990 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x18eff000001ffffc 0x063bfc000007ffff

def z991 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0xdfffff0fe01fffff 0x77ffffc3f807ffff

def z992 : W := mkw 0xfdae748ce649c790 0x3f6b9d23399271e4 0x402c700ce701c700 0x500b1c0339c071c0

def z993 : W := mkw 0x00043600000092c0 0x00010d80000024b0 0x1dfffe00001ffffe 0x077fff800007ffff

def z994 : W := mkw 0x0251897318962824 0x0094625cc6258a09 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z995 : W := mkw 0xc20081ffb8124924 0x3080207fee049249 0xe20001fff8000001 0xf880007ffe000000

def z996 : W := mkw 0x1dffecead6c90010 0x077ffb3ab5b24004 0xffffffffffee001f 0xfffffffffffb8007

def z997 : W := mkw 0xc1a2d1bcbd1bc1b4 0x7068b46f2f46f06d 0x7fe3f1fcff1fc0fd 0xdff8fc7f3fc7f03f

def z998 : W := mkw 0x41a2d1bc1dbbc0b4 0xd068b46f076ef02d 0x3fe3f1fc1fffc0fd 0xcff8fc7f07fff03f

def z999 : W := mkw 0x0051886210800000 0x0014621884200000 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z1000 : W := mkw 0x1dffecead6cd2400 0x077ffb3ab5b34900 0xf7ffffffffee0003 0xfdfffffffffb8000

def z1001 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0xbfffff0318ffffff 0x2fffffc0c63fffff

def z1002 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x3bc3f1fc1f0e00fd 0xcef0fc7f07c3803f

def z1003 : W := mkw 0x01a2d1301d1b80b4 0x4068b44c0746e02d 0x3fe3f1f01f1fc0fd 0x8ff8fc7c07c7f03f

def z1004 : W := mkw 0x41a2d1bd1d1bc8b4 0x5068b46f4746f22d 0xbff3f1ff1f1ff8fd 0xeffcfc7fc7c7fe3f

def z1005 : W := mkw 0xc2001315293fffed 0xb08004c54a4ffffb 0x18000000001ffffc 0x060000000007ffff

def z1006 : W := mkw 0x3dff7e88c64db6d8 0x0f7fdfa231936db6 0xffffff0fffffffff 0x7fffffc3ffffffff

def z1007 : W := mkw 0x02018b7318b2186c 0x808062dcc62c861b 0xbfc38ff318fe00ff 0xaff0e3fcc63f803f

def z1008 : W := mkw 0x0200817738b24924 0x8080205dce2c9249 0xe20001fff8e00001 0xf880007ffe380000

def z1009 : W := mkw 0x0004360162609bc1 0x00010d80589826f0 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z1010 : W := mkw 0x41a2d1bd3d3bc9b5 0x5068b46f4f4ef26d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1011 : W := mkw 0xc7fa41dfa01f6d10 0x31fe9077e807db44 0xdeff81ffe01fff1d 0xf7bfe07ff807ffc7

def z1012 : W := mkw 0x24f91a00000db6d8 0x093e468000036db6 0x1dff8e00001ffffe 0x077fe3800007ffff

def z1013 : W := mkw 0x02552e4342e43848 0x80954b90d0b90e12 0xc01c0e03e0e03802 0x30070380f8380e00

def z1014 : W := mkw 0x3dffecead6c00018 0x0f7ffb3ab5b00006 0xefffffffffe0001f 0xfbfffffffff80007

def z1015 : W := mkw 0x22518b7318b63e6c 0x889462dcc62d8f9b 0xbfd38ff318fe3fff 0xaff4e3fcc63f8fff

def z1016 : W := mkw 0xc6f800dba00f2d00 0x31be0036e803cb40 0xd4fc00f3e01fff00 0xb53f003cf807ffc0

def z1017 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0xc23c01ffe001ff01 0xf08f007ff8007fc0

def z1018 : W := mkw 0x86598b77b8b67d6c 0xa19662ddee2d9f5b 0xffff8ffff8ffffff 0xffffe3fffe3fffff

def z1019 : W := mkw 0x45aad1bc1d1bc4b4 0x516ab46f0746f12d 0x3feff1fc1f1fc7fd 0xcffbfc7f07c7f1ff

def z1020 : W := mkw 0x42001315293ffbfd 0xd08004c54a4ffeff 0x18000000001ffffc 0x060000000007ffff

def z1021 : W := mkw 0x2dfb5a00000db6d8 0x0b7ed68000036db6 0x1dd38e00001ffffe 0x0774e3800007ffff

def z1022 : W := mkw 0x00518b3018b6306c 0x801462cc062d8c1b 0x3fd38ff018fe38ff 0x8ff4e3fc063f8e3f

def z1023 : W := mkw 0x1dffecead6c0000c 0x877ffb3ab5b00003 0xefffffffffe0001f 0xfbfffffffff80007

def z1024 : W := mkw 0xc20081ffbdb24924 0xf080207fef6c9249 0xe20001ffffe00001 0xf880007ffff80000

def z1025 : W := mkw 0x3e5d2e43c2e43e48 0x8f974b90f0b90f92 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z1026 : W := mkw 0x1e5d2e43e2e43b49 0x87974b90f8b90ed2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z1027 : W := mkw 0x02518a7218a6306c 0x8094629c86298c1b 0xbfd38ff318ee00ff 0xaff4e3fcc63b803f

def z1028 : W := mkw 0x2dff7e42008db6d8 0x0b7fdf9080236db6 0x9dfffe0300fffffe 0x277fff80c03fffff

def z1029 : W := mkw 0x06598b7398b6386c 0x819662dce62d8e1b 0xffdf8ff3f8fe38ff 0xbff7e3fcfe3f8e3f

def z1030 : W := mkw 0x2dff7e00000db6d8 0x0b7fdf8000036db6 0x19c3fe00001ffffe 0x0670ff800007ffff

def z1031 : W := mkw 0x1e598b7398b6386c 0x879662dce62d8e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z1032 : W := mkw 0x000436056360dbc1 0x00010d8158d836f0 0xe73c7f0fffe1ff03 0x79cf1fc3fff87fc0

def z1033 : W := mkw 0xe2001315293ffff9 0x388004c54a4ffffe 0x18000000001ffffc 0x060000000007ffff

def z1034 : W := mkw 0x05fb5a00000db4d8 0x017ed68000036d36 0x1dfffe00001ffffe 0x077fff800007ffff

def z1035 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xffff8ffff8fe38ff 0xffffe3fffe3f8e3f

def z1036 : W := mkw 0xc65801dfa0166d00 0x31960077e8059b40 0xc63c01ffe011ff01 0xf18f007ff8047fc0

def z1037 : W := mkw 0x2dfb5800000da498 0x0b7ed60000036926 0x1dfff000001ffffc 0x077ffc000007ffff

def z1038 : W := mkw 0x000437056b70dbe1 0x00010dc15adc36f8 0xffffff0fffffffff 0x7fffffc3ffffffff

def z1039 : W := mkw 0x3dff7e0042cdb6d8 0x0f7fdf8010b36db6 0x1dfffe0000fffffe 0x077fff80003fffff

def z1040 : W := mkw 0x02518b7338b6396c 0x809462dcce2d8e5b 0xffdf8ff3f8fe3fff 0xbff7e3fcfe3f8fff

def z1041 : W := mkw 0xc6f801dfa83f6d20 0x31be0077ea0fdb48 0xf6fc01fff8ffff01 0xfdbf007ffe3fffc0

def z1042 : W := mkw 0x025189721896202c 0x8094625c8625880b 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z1043 : W := mkw 0xc20001dfa01f6d00 0x30800077e807db40 0xd63c01ffe01fff01 0xf58f007ff807ffc0

def z1044 : W := mkw 0xc6f801dfa83f6d24 0xb1be0077ea0fdb49 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1045 : W := mkw 0x40001315293bdbe1 0x100004c54a4ef6f8 0x10000000001fffe0 0x040000000007fff8

def z1046 : W := mkw 0xc6f801dfa51f6d00 0x71be0077e947db40 0xd6fc01ffe71fff01 0xf5bf007ff9c7ffc0

def z1047 : W := mkw 0x2dae7600000996d0 0x0b6b9d80000265b4 0x1dfffe00001ffffe 0x077fff800007ffff

def z1048 : W := mkw 0xeef909dfa01f6d08 0x3bbe4277e807db42 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1049 : W := mkw 0x1dffecead6c42008 0x077ffb3ab5b10802 0xffffffffffee001f 0xfffffffffffb8007

def z1050 : W := mkw 0x400013152932dbe5 0x500004c54a4cb6f9 0x000000000011ffe0 0x0000000000047ff8

def z1051 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0xbff3ffff1fffc0ff 0xeffcffffc7fff03f

def z1052 : W := mkw 0x00518b7318b21864 0x001462dcc62c8619 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z1053 : W := mkw 0xc4f801cfa0194d00 0x313e0073e8065340 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z1054 : W := mkw 0x22001315293ffffd 0x888004c54a4fffff 0x18000000001ffffc 0x060000000007ffff

def z1055 : W := mkw 0xc20081ffff724925 0x7080207fffdc9249 0xe20001ffffe00001 0xf880007ffff80000

def z1056 : W := mkw 0x41a2c1bc1d124024 0x5068b06f07449009 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z1057 : W := mkw 0x04fd3e00000db6c8 0x013f4f8000036db2 0x1dfffe00001ffffe 0x077fff800007ffff

def z1058 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0xbff3ffff1ffe38ff 0xeffcffffc7ff8e3f

def z1059 : W := mkw 0x01f7ecea56c00000 0x007dfb3a95b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z1060 : W := mkw 0x0000813018120024 0x0000204c06048009 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z1061 : W := mkw 0x000013152932dbe5 0x000004c54a4cb6f9 0x18000000001ffffc 0x060000000007ffff

def z1062 : W := mkw 0x41a2d0bc1d0bc0b4 0x5068b42f0742f02d 0x39e3f0fc1f0fc0fc 0xce78fc3f07c3f03f

def z1063 : W := mkw 0xc6f801dfa91f6d20 0x31be0077ea47db48 0xf6fc01ffff1fff01 0xfdbf007fffc7ffc0

def z1064 : W := mkw 0xc3a2d1bd3d1bc9b4 0x70e8b46f4f46f26d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1065 : W := mkw 0x4102d1341d1bc0b4 0x5040b44d0746f02d 0x3fc3f1f01f1fc0fd 0x8ff0fc7c07c7f03f

def z1066 : W := mkw 0x1dae7488c6498090 0x076b9d2231926024 0x402c700ce701c000 0x500b1c0339c07000

def z1067 : W := mkw 0x41a6748c4749c291 0x50699d2311d270a4 0x0020700c0701c000 0x40081c0301c07000

def z1068 : W := mkw 0x06f801db801f2c00 0x01be0076e007cb00 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1069 : W := mkw 0xc4f8019ca01f6500 0x313e00672807d940 0x56fc01fce01fff01 0xd5bf007f3807ffc0

def z1070 : W := mkw 0xc6f801dfa81f6d20 0x31be0077ea07db48 0xf7fc01fff81fffe1 0xfdff007ffe07fff8

def z1071 : W := mkw 0xc1a2d1bc3d1bc5b4 0x7068b46f0f46f16d 0x3fe3f1fc1f1fc7fd 0xcff8fc7f07c7f1ff

def z1072 : W := mkw 0x3dff7ecac64db6d8 0x0f7fdfb2b1936db6 0xdfffffffe71fffff 0xf7fffffff9c7ffff

def z1073 : W := mkw 0x020437156b72dbe5 0x80810dc55adcb6f9 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z1074 : W := mkw 0x1c5d2e42c2c43048 0x07174b90b0b10c12 0xc01c0e03e0e03802 0x30070380f8380e00

def z1075 : W := mkw 0xc6f801dfa01f6d00 0x31be0077e807db40 0x50ec00fce01fff00 0xd43b003f3807ffc0

def z1076 : W := mkw 0xdffbc8fa948f2414 0x77fef23ea523c905 0x18c380f0000e001c 0x8630e03c00038007

def z1077 : W := mkw 0x5daad1bc9d1bc0b4 0x576ab46f2746f02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1078 : W := mkw 0x2dfb5a00000db6d8 0x0b7ed68000036db6 0x1cff8000001ffffc 0x073fe0000007ffff

def z1079 : W := mkw 0x44f801dfa01b4900 0x113e0077e806d240 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1080 : W := mkw 0xc2518b7738b6796c 0xb09462ddce2d9e5b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z1081 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0xfffff1ffff1fc0fd 0xfffffc7fffc7f03f

def z1082 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x3ffff1fc1f1ffffd 0xcffffc7f07c7ffff

def z1083 : W := mkw 0x00a0018d20104900 0x0028006348041240 0xc6fc01ffe011ff01 0xf1bf007ff8047fc0

def z1084 : W := mkw 0x1daee4a8d6400000 0x076bb92a35900000 0xe7ffffffffe00003 0xf9fffffffff80000

def z1085 : W := mkw 0x41a2d1bc1d1bc0b4 0x5068b46f0746f02d 0x39c3f0f01f1fc0fc 0x8e70fc3c07c7f03f

def z1086 : W := mkw 0x01a2d1b81d1280b4 0x4068b46e0744a02d 0x3fe3f1fc1f1e00fd 0xcff8fc7f07c7803f

def z1087 : W := mkw 0x2dff7e88000db6d8 0x0b7fdfa200036db6 0x1ffffffc001fffff 0xc7ffffff0007ffff

def z1088 : W := mkw 0xc6f800da800f2400 0x31be0036a003c900 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1089 : W := mkw 0x0000833018321064 0x000020cc060c8419 0x3fc38ff018fe00ff 0x8ff0e3fc063f803f

def z1090 : W := mkw 0x41a2d0ac1509c090 0x5068b42b05427024 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1091 : W := mkw 0x2e5d2e4362e43f49 0x8b974b90d8b90fd2 0xc01c0e03e0e03f02 0x30070380f8380fc0

def z1092 : W := mkw 0xc20081fffbf24925 0xb080207ffefc9249 0xe20001ffffe00001 0xf880007ffff80000

def z1093 : W := mkw 0xc6f801dfa01f6d14 0x71be0077e807db45 0xdefc01ffe01fff1d 0xf7bf007ff807ffc7

def z1094 : W := mkw 0x11f3c8ead6c00000 0x047cf23ab5b00000 0xe7f3ffffffe00003 0xf9fcfffffff80000

def z1095 : W := mkw 0xc2001315293ffdfc 0xf08004c54a4fff7f 0x18000000001ffffc 0x060000000007ffff

def z1096 : W := mkw 0x02518b7318b6386c 0x809462dcc62d8e1b 0x98d38ef300fe38fe 0xa634e3bcc03f8e3f

def z1097 : W := mkw 0x400081bd3d324925 0x5000206f4f4c9249 0x220001fc1f000001 0xc880007f07c00000

def z1098 : W := mkw 0x05fe7600000db6d0 0x017f9d8000036db4 0x1dfffe00001ffffe 0x077fff800007ffff

def z1099 : W := mkw 0x0004b6205f6092e5 0x40012d8817d824b9 0x21007e001fe000e2 0x08401f8007f80038

def z1100 : W := mkw 0x9fffecead6c42400 0x27fffb3ab5b10900 0xe7ffffffffe00003 0xf9fffffffff80000

def z1101 : W := mkw 0xc5aad1bc9d1bc4b4 0x716ab46f2746f12d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1102 : W := mkw 0x00518b7218b2106c 0x801462dc862c841b 0xbfd38ff318fe00ff 0xaff4e3fcc63f803f

def z1103 : W := mkw 0x2dfb5a00000db6d8 0x0b7ed68000036db6 0x1de3f000001ffffc 0x0778fc000007ffff

def z1104 : W := mkw 0x3dff7e42c2cdb6d8 0x0f7fdf90b0b36db6 0xffffff0fffffffff 0x7fffffc3ffffffff

def z1105 : W := mkw 0x2dff7e00050db6d8 0x4b7fdf8001436db6 0x1dfffe00071ffffe 0x077fff8001c7ffff

def z1106 : W := mkw 0x21a67600000db6d8 0x08699d8000036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z1107 : W := mkw 0x7dfbc8fa948f241c 0x5f7ef23ea523c907 0x18c380f0000e001c 0x8630e03c00038007

def z1108 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xe7fffffffff1ff03 0xf9fffffffffc7fc0

def z1109 : W := mkw 0x0dff6e00000d3448 0x037fdb8000034d12 0x1dfffe00001ffffe 0x077fff800007ffff

def z1110 : W := mkw 0x41a2d1bc3d1bc3b5 0x5068b46f0f46f0ed 0x3fe3f1fc1f1fc7fd 0xcff8fc7f07c7f1ff

def z1111 : W := mkw 0x2dff7eca800db6d8 0x0b7fdfb2a0036db6 0x1dfffef0001ffffe 0x877fffbc0007ffff

def z1112 : W := mkw 0x02518b7738b6796c 0x809462ddce2d9e5b 0xffd38ffff8fe38ff 0xfff4e3fffe3f8e3f

def z1113 : W := mkw 0x01a2d1b81c1b80b4 0x0068b46e0706e02d 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1114 : W := mkw 0x3907fe205ee092fc 0x8e41ff8817b824bf 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z1115 : W := mkw 0x04fdacead2c00000 0x013f6b3ab4b00000 0xe7ffffffffe00003 0xf9fffffffff80000

def z1116 : W := mkw 0x1fffecead6c42008 0x87fffb3ab5b10802 0xe7ffffffffe00003 0xf9fffffffff80000

def z1117 : W := mkw 0x3907fe205fc092fc 0x4e41ff8817f024bf 0x2903fe001fe000fe 0x0a40ff8007f8003f

def z1118 : W := mkw 0x41a2d1bc141bc090 0x1068b46f0506f024 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1119 : W := mkw 0x0102c1301c120024 0x0040b04c07048009 0x3fc3f1f01f1e00fd 0x8ff0fc7c07c7803f

def z1120 : W := mkw 0x1907fe2056c092c0 0x0641ff8815b024b0 0x2103fe001fe000e2 0x0840ff8007f80038

def z1121 : W := mkw 0x3dffecead6cd2418 0x0f7ffb3ab5b34906 0xffffffffffffff1f 0xffffffffffffffc7

def z1122 : W := mkw 0xc6f801dfa93f6d21 0x31be0077ea4fdb48 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1123 : W := mkw 0xc6f909dfa09f6d00 0x31be4277e827db40 0xd6fc0fffe0ffff03 0xf5bf03fff83fffc0

def z1124 : W := mkw 0x4102d1bc1d12c0b4 0x5040b46f0744b02d 0x3fc3f1fc1f1e00fd 0xcff0fc7f07c7803f

def z1125 : W := mkw 0x01a2d1bc1d12c0a4 0x0068b46f0744b029 0x3fe3f1fc1f1fc0fd 0xcff8fc7f07c7f03f

def z1126 : W := mkw 0x020083311836386c 0x808020cc460d8e1b 0xbfd38ff318fe38ff 0xaff4e3fcc63f8e3f

def z1127 : W := mkw 0x1dffecead6c00000 0x077ffb3ab5b00000 0xe3c3ffffffe00003 0xf8f0fffffff80000

def z1128 : W := mkw 0xc4a8019da01b4d00 0x312a00676806d340 0xd6fc01ffe01fff01 0xf5bf007ff807ffc0

def z1129 : W := mkw 0x3dff7e42808db6d8 0x0f7fdf90a0236db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z1130 : W := mkw 0x00009130191280a4 0x0000244c0644a029 0x3fc3f1f01f1e00fd 0x8ff0fc7c07c7803f

def z1131 : W := mkw 0x000425056b704921 0x000109415adc1248 0xe73c7f0ffff1ff03 0x79cf1fc3fffc7fc0

def z1132 : W := mkw 0x000437156b72dbe1 0x00010dc55adcb6f8 0xf7fc7fffffffffe3 0xfdff1ffffffffff8

def z1133 : W := mkw 0x000013052930d9e0 0x000004c14a4c3678 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z1134 : W := mkw 0x3dff7e88840db6d8 0x0f7fdfa221036db6 0x1dfffe00001ffffe 0x077fff800007ffff

def z1135 : W := mkw 0x000437014a709ae0 0x00010dc0529c26b8 0xe73c7f0ffff1ffe3 0x79cf1fc3fffc7ff8

def z1136 : W := mkw 0x59a6748c4749c090 0x56699d2311d27024 0x0020700c0701c000 0x40081c0301c07000

def z1137 : W := mkw 0x21f35a00000db6d8 0x087cd68000036db6 0x1df3fe00001ffffe 0x077cff800007ffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z1,z2,z3,z5,z6]),(0,[z7,z1,z9,z2,z10,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z11]),(0,[z12,z7,z1,z13,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z6,z14]),(0,[z7,z15,z2,z3,z5,z16,z6]),(0,[z7,z1,z2,z3,z5,z17,z6]),(0,[z18,z7,z1,z2,z3,z5,z6])],[(0,[z19,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z9,z3,z5,z6]),(0,[z21,z7,z22,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z23,z6]),(0,[z7,z1,z9,z24,z3,z5,z6]),(0,[z7,z1,z25,z2,z3,z16,z6]),(0,[z7,z26,z1,z2,z3,z5,z6]),(0,[z7,z1,z27,z2,z3,z5,z6])],[(0,[z7,z28,z1,z29,z3,z5,z6]),(0,[z7,z30,z1,z2,z3,z5,z6]),(0,[z7,z1,z31,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z32,z6]),(0,[z7,z33,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z34,z5,z6])],[(1,[z20,z1,z35,z3,z5,z6]),(0,[z36,z1,z35,z2,z3,z5,z6]),(0,[z37,z7,z1,z2,z38,z5,z6]),(1,[z7,z1,z3,z39,z5,z6]),(0,[z7,z40,z2,z3,z41,z5,z6]),(0,[z7,z1,z42,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z43,z6]),(0,[z7,z1,z3,z5,z44,z6,z45]),(0,[z7,z1,z46,z2,z5,z6,z47])],[(0,[z7,z1,z2,z3,z48,z5,z6]),(0,[z7,z1,z2,z3,z49,z10,z5])],[(0,[z7,z1,z2,z3,z5,z50,z6]),(0,[z0,z7,z1,z2,z3,z51,z6]),(1,[z7,z52,z1,z2,z3,z5]),(0,[z7,z1,z2,z53,z3,z5,z6]),(0,[z54,z7,z1,z2,z3,z5,z55]),(1,[z7,z15,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z56,z5,z6])],[(0,[z7,z1,z57,z2,z3,z5,z6]),(0,[z58,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z59]),(0,[z60,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z25,z3,z61,z6])],[(0,[z7,z1,z62,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z63,z6]),(0,[z64,z1,z2,z3,z5,z6,z45]),(0,[z7,z1,z65,z2,z3,z5,z6]),(0,[z7,z1,z66,z2,z3,z5,z6])],[(0,[z1,z35,z2,z3,z5,z67,z6]),(0,[z68,z7,z1,z2,z3,z51,z6]),(0,[z0,z7,z1,z2,z3,z4,z6]),(0,[z7,z1,z2,z3,z5,z69,z6]),(0,[z7,z70,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z24,z5,z6,z47]),(0,[z7,z1,z2,z71,z3,z72,z6]),(0,[z7,z1,z2,z3,z5,z6,z73])],[(0,[z7,z74,z1,z29,z2,z3,z5]),(0,[z7,z1,z75,z2,z76,z3,z5]),(1,[z7,z1,z2,z77,z5,z6]),(0,[z7,z1,z2,z3,z5,z78,z6])],[(1,[z37,z1,z2,z79,z5,z6]),(0,[z7,z1,z80,z2,z3,z5,z6]),(0,[z7,z81,z1,z2,z3,z5,z6])],[(0,[z82,z7,z1,z2,z3,z5,z6]),(0,[z83,z7,z84,z2,z3,z5,z6]),(0,[z7,z1,z40,z2,z85,z5,z6]),(1,[z1,z2,z3,z86,z5,z6]),(0,[z7,z1,z2,z3,z5,z87,z6])],[(0,[z83,z7,z2,z3,z41,z5,z6]),(0,[z88,z7,z2,z3,z5,z51,z6]),(0,[z89,z7,z1,z2,z3,z5,z6]),(0,[z7,z90,z1,z2,z3,z5,z91]),(0,[z7,z1,z2,z3,z5,z6,z92])]],
   [[(0,[z7,z1,z2,z3,z93,z5,z6]),(0,[z7,z1,z2,z3,z94,z5,z6]),(0,[z7,z1,z2,z3,z5,z95,z6]),(1,[z7,z96,z40,z3,z5,z6]),(0,[z7,z97,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z98,z3,z5,z6])],[(0,[z7,z1,z2,z3,z99,z5,z6]),(0,[z7,z1,z2,z100,z3,z5,z6]),(0,[z101,z1,z2,z3,z10,z5,z6]),(0,[z7,z102,z1,z2,z3,z5,z6]),(0,[z7,z1,z103,z2,z3,z5,z6]),(0,[z7,z104,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z105,z6]),(0,[z7,z1,z2,z3,z5,z106,z6]),(0,[z107,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z108]),(0,[z7,z1,z2,z3,z5,z6,z109]),(0,[z7,z1,z2,z110,z3,z5,z6])],[(0,[z7,z111,z1,z29,z2,z3,z5]),(0,[z112,z7,z113,z1,z3,z5,z6]),(0,[z37,z7,z1,z2,z79,z5,z6]),(0,[z7,z114,z1,z2,z3,z91,z6])],[(0,[z36,z7,z1,z2,z3,z115,z5]),(0,[z7,z1,z2,z116,z3,z5,z6]),(0,[z7,z1,z117,z3,z5,z44,z6]),(0,[z7,z1,z2,z3,z5,z6,z118])],[(0,[z7,z1,z2,z119,z3,z5,z6])],[(0,[z7,z1,z120,z2,z3,z5,z6]),(0,[z112,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z121,z5,z6]),(0,[z112,z1,z2,z3,z5,z67,z6]),(0,[z7,z122,z1,z2,z3,z4,z6]),(0,[z7,z1,z123,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z10,z5,z6]),(0,[z7,z1,z117,z2,z3,z5,z45])],[(0,[z124,z7,z1,z2,z3,z5,z6]),(0,[z36,z7,z122,z1,z2,z3,z5]),(0,[z7,z125,z113,z2,z3,z5,z6]),(0,[z7,z1,z2,z126,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z127,z6])]],
   [[(0,[z1,z2,z79,z3,z38,z5,z6]),(0,[z0,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z128,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z4,z6]),(0,[z7,z1,z129,z2,z3,z5,z6])],[(0,[z112,z7,z1,z35,z3,z5,z6]),(0,[z7,z130,z1,z2,z3,z5,z6]),(0,[z131,z7,z2,z3,z5,z132,z6])],[(0,[z7,z1,z29,z2,z3,z5,z6]),(0,[z7,z29,z2,z3,z5,z6,z55]),(0,[z7,z1,z2,z3,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z133,z6]),(0,[z7,z1,z2,z3,z5,z134,z6]),(0,[z7,z1,z2,z3,z5,z6,z135]),(0,[z7,z1,z2,z3,z5,z6,z136])],[(0,[z137,z7,z138,z1,z2,z5,z6]),(0,[z7,z1,z2,z38,z10,z5,z6]),(0,[z7,z1,z139,z2,z3,z5,z6]),(0,[z7,z140,z1,z2,z3,z61,z6])],[(0,[z112,z7,z1,z3,z5,z44,z6]),(0,[z37,z7,z1,z2,z3,z5,z6]),(0,[z68,z7,z1,z2,z3,z5,z6]),(0,[z21,z7,z2,z3,z5,z141,z6]),(0,[z7,z140,z1,z3,z5,z16,z6]),(0,[z7,z1,z2,z142,z3,z5,z6]),(0,[z7,z1,z2,z143,z3,z5,z47])],[(0,[z7,z1,z144,z2,z3,z5,z6]),(0,[z7,z1,z2,z145,z3,z5,z6]),(0,[z146,z7,z1,z2,z3,z5,z6])],[(0,[z7,z113,z1,z40,z3,z5,z6]),(0,[z7,z147,z1,z2,z3,z5,z6]),(0,[z7,z148,z1,z2,z3,z5,z6]),(0,[z7,z122,z1,z2,z3,z5,z136])],[(0,[z7,z1,z149,z2,z3,z5,z6]),(0,[z20,z7,z1,z13,z3,z5,z6])]],
   [[(0,[z150,z7,z1,z29,z2,z3,z6]),(0,[z7,z1,z2,z3,z151,z5,z6]),(0,[z7,z152,z2,z3,z10,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z153]),(0,[z7,z1,z2,z3,z154,z5,z6]),(0,[z7,z1,z2,z3,z5,z155,z6])],[(0,[z7,z74,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z156,z3,z5,z6]),(0,[z7,z1,z2,z157,z3,z5,z6]),(1,[z7,z152,z2,z3,z5,z6])],[(0,[z7,z1,z158,z2,z3,z5,z6]),(0,[z37,z7,z125,z1,z2,z5,z6])],[(0,[z7,z1,z159,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z160,z5,z6]),(0,[z7,z161,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z162,z5,z6]),(0,[z7,z1,z2,z3,z49,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z163]),(0,[z7,z1,z2,z3,z5,z6,z164])],[(0,[z7,z125,z1,z2,z10,z5,z6]),(0,[z7,z1,z165,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z166,z5,z6]),(0,[z7,z167,z1,z25,z2,z3,z6]),(0,[z7,z1,z2,z5,z168,z6,z47])],[(0,[z7,z1,z2,z3,z5,z5,z6]),(0,[z7,z169,z1,z2,z3,z5,z6]),(0,[z7,z1,z13,z2,z170,z5,z6])],[(0,[z7,z1,z2,z171,z3,z5,z6]),(0,[z172,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z173,z6]),(0,[z7,z1,z2,z3,z5,z6,z174])],[(0,[z7,z1,z2,z3,z175,z5,z6])]],
   [[(0,[z7,z111,z1,z2,z3,z5,z6]),(0,[z7,z1,z176,z2,z3,z5,z6]),(1,[z64,z1,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z3,z72,z6]),(0,[z7,z1,z2,z177,z5,z72,z6])],[(0,[z7,z1,z2,z10,z177,z5,z6])],[(0,[z7,z1,z2,z3,z5,z178,z6])],[(0,[z7,z1,z2,z3,z179,z5,z6]),(0,[z180,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z158,z2,z3,z6]),(0,[z36,z7,z1,z2,z3,z5,z47]),(0,[z7,z1,z2,z3,z181,z5,z6]),(0,[z7,z138,z1,z2,z10,z5,z6]),(0,[z7,z1,z2,z3,z5,z182,z6]),(0,[z7,z1,z2,z3,z183,z5,z6]),(0,[z184,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z185,z6])],[(1,[z7,z1,z3,z5,z186,z6]),(0,[z12,z7,z1,z2,z3,z5,z168]),(0,[z7,z1,z9,z3,z5,z6,z45])],[(0,[z54,z7,z29,z2,z3,z5,z6]),(1,[z150,z7,z1,z2,z3,z6]),(0,[z21,z7,z1,z2,z3,z6,z136]),(0,[z7,z1,z2,z3,z5,z6,z187]),(0,[z7,z1,z188,z2,z3,z5,z6]),(0,[z7,z1,z2,z189,z3,z5,z6]),(0,[z7,z1,z190,z2,z3,z5,z6])],[(1,[z7,z191,z1,z2,z5,z6]),(0,[z7,z192,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z193]),(0,[z7,z1,z194,z2,z3,z5,z6]),(0,[z7,z125,z1,z2,z195,z5,z6])],[(0,[z112,z7,z96,z1,z3,z5,z6]),(0,[z7,z1,z2,z79,z10,z5,z6]),(0,[z7,z138,z1,z2,z3,z5,z6]),(1,[z7,z2,z3,z5,z196,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z6,z197])],[(0,[z7,z1,z2,z3,z198,z5,z6]),(0,[z7,z1,z199,z2,z3,z5,z6]),(0,[z54,z7,z1,z2,z3,z5,z91]),(0,[z7,z1,z2,z3,z5,z200,z6]),(0,[z7,z1,z201,z2,z3,z5,z6])],[(0,[z36,z7,z1,z2,z3,z5,z193]),(0,[z7,z1,z202,z2,z3,z5,z6]),(0,[z203,z7,z1,z2,z3,z5,z6]),(0,[z204,z7,z1,z2,z3,z5,z6])],[(0,[z205,z7,z1,z2,z3,z5,z6]),(0,[z7,z206,z1,z2,z5,z51,z6]),(0,[z7,z1,z2,z207,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z208,z6]),(0,[z7,z1,z209,z2,z3,z5,z6]),(0,[z7,z1,z210,z2,z3,z5,z6]),(1,[z7,z1,z9,z24,z5,z6]),(0,[z7,z1,z211,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z5,z72,z6]),(0,[z7,z1,z212,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z213])],[(1,[z7,z1,z2,z94,z5,z6]),(0,[z20,z7,z1,z3,z10,z5,z6]),(1,[z68,z1,z2,z3,z51,z6]),(0,[z7,z214,z1,z2,z3,z5,z6]),(0,[z215,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z216,z6]),(0,[z7,z1,z117,z2,z143,z3,z5])],[(1,[z7,z1,z217,z3,z5,z6]),(0,[z7,z1,z2,z218,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z219]),(0,[z7,z1,z2,z177,z5,z168,z6])]],
   [[(0,[z21,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z220,z2,z3,z5,z6])],[(0,[z221,z83,z1,z2,z3,z5,z6]),(0,[z7,z222,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z223,z3,z5,z6]),(0,[z7,z1,z224,z2,z3,z5,z6]),(0,[z7,z206,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z225,z3,z5,z6]),(0,[z226,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z227,z2,z3,z5,z6]),(0,[z228,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z229,z2,z3,z5,z6]),(0,[z7,z8,z1,z2,z230,z3,z6]),(0,[z7,z1,z2,z231,z3,z5,z6]),(0,[z7,z1,z2,z3,z232,z5,z6])],[(0,[z7,z233,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z234,z6]),(0,[z7,z1,z235,z2,z3,z5,z6]),(0,[z7,z236,z1,z2,z3,z5,z6])],[(1,[z7,z237,z1,z3,z5,z6]),(0,[z7,z1,z2,z238,z3,z5,z6])],[(0,[z239,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z240,z6]),(0,[z7,z1,z2,z3,z5,z241,z6]),(0,[z242,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z243,z2,z3,z5,z6]),(0,[z7,z1,z46,z244,z3,z5,z6])],[(0,[z7,z84,z2,z3,z5,z6,z55]),(0,[z7,z245,z1,z2,z3,z5,z6]),(0,[z7,z1,z246,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z247,z6]),(0,[z7,z138,z1,z2,z24,z5,z6])]],
   [[(0,[z7,z1,z2,z248,z3,z5,z6]),(0,[z7,z249,z1,z2,z3,z5,z6]),(0,[z36,z1,z2,z3,z5,z6,z193]),(0,[z7,z138,z1,z2,z181,z5,z6])],[(0,[z7,z1,z250,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z251]),(0,[z1,z2,z3,z86,z10,z5,z6])],[(0,[z7,z1,z2,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z252]),(0,[z253,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z46,z2,z3,z5,z47])],[(0,[z7,z254,z1,z2,z3,z5,z6]),(0,[z255,z7,z1,z2,z3,z5,z6]),(0,[z137,z7,z1,z2,z38,z5,z6]),(0,[z7,z1,z2,z256,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z257,z6])],[(1,[z221,z29,z2,z3,z5,z6]),(0,[z258,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z259,z6]),(0,[z7,z1,z260,z2,z3,z5,z6]),(0,[z7,z261,z1,z2,z3,z5,z6]),(0,[z7,z262,z1,z2,z3,z5,z6]),(0,[z7,z1,z263,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z264,z6])],[(0,[z7,z1,z2,z3,z38,z5,z6]),(0,[z7,z1,z2,z3,z265,z5,z6])],[(0,[z7,z1,z2,z266,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z267,z6]),(0,[z7,z1,z2,z3,z5,z6,z268]),(0,[z7,z1,z2,z269,z3,z5,z6]),(0,[z7,z1,z9,z2,z3,z5,z6])]],
   [[(0,[z270,z7,z1,z2,z3,z5,z6]),(0,[z20,z112,z1,z2,z3,z5,z6]),(0,[z112,z7,z1,z76,z3,z5,z6]),(0,[z7,z1,z2,z3,z271,z5,z6]),(0,[z7,z272,z1,z2,z3,z5,z6]),(0,[z273,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z44,z6]),(1,[z7,z1,z13,z3,z5,z45])],[(0,[z7,z1,z2,z121,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z274]),(0,[z7,z167,z1,z2,z3,z177,z6])],[(0,[z7,z1,z2,z3,z275,z5,z51]),(0,[z36,z7,z1,z13,z2,z3,z5])],[(0,[z7,z1,z276,z2,z3,z5,z6]),(0,[z7,z1,z277,z3,z5,z6,z193]),(0,[z21,z7,z122,z1,z2,z3,z6]),(0,[z7,z140,z22,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z278,z6]),(0,[z7,z1,z279,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z280,z5,z6]),(0,[z7,z1,z3,z61,z5,z16,z6])],[(0,[z7,z1,z281,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z282,z6]),(0,[z283,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z13,z2,z3,z5,z44])],[(0,[z7,z1,z284,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z168,z6])],[(0,[z7,z1,z2,z3,z285,z5,z6]),(0,[z286,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z287,z5,z6]),(0,[z54,z7,z90,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z288,z5,z6]),(0,[z289,z7,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z13,z2,z3,z5,z6])],[(1,[z7,z290,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z5,z291,z6])],[(0,[z137,z7,z1,z2,z79,z5,z6]),(0,[z68,z7,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z67,z6,z193]),(0,[z7,z1,z2,z24,z143,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z292]),(0,[z7,z1,z293,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z294]),(0,[z7,z1,z2,z5,z295,z6,z55]),(0,[z7,z296,z1,z2,z3,z5,z6]),(1,[z7,z1,z297,z3,z5,z6])],[(0,[z7,z298,z1,z2,z3,z5,z6]),(0,[z7,z1,z299,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z300,z5,z6]),(0,[z301,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z302,z6])],[(0,[z7,z1,z2,z3,z303,z5,z6]),(0,[z7,z1,z2,z304,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z305,z6]),(0,[z21,z7,z140,z1,z2,z3,z6]),(1,[z7,z114,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z196,z6])],[(0,[z7,z306,z1,z2,z3,z5,z6]),(0,[z7,z113,z2,z3,z41,z5,z6]),(0,[z7,z90,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z307,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z51,z6]),(0,[z36,z7,z308,z2,z3,z5,z6]),(0,[z7,z1,z9,z2,z24,z5,z6]),(1,[z7,z1,z2,z170,z5,z6])]],
   [[(0,[z7,z1,z217,z2,z3,z5,z6]),(0,[z7,z113,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z309]),(0,[z7,z1,z13,z2,z3,z5,z45]),(1,[z7,z122,z1,z2,z3,z132]),(0,[z7,z122,z1,z2,z3,z132,z6])],[(0,[z150,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z310,z3,z5,z6]),(0,[z7,z1,z311,z2,z3,z5,z6])],[(0,[z7,z237,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z86,z5,z6])],[(0,[z137,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z312,z6]),(0,[z7,z1,z2,z3,z5,z6,z313]),(0,[z7,z1,z2,z3,z5,z314,z6]),(1,[z7,z1,z2,z3,z49,z5])],[(0,[z315,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z316,z6]),(0,[z7,z1,z317,z2,z3,z5,z6]),(0,[z7,z1,z2,z195,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z318]),(0,[z7,z1,z2,z3,z5,z6,z319])],[(0,[z7,z1,z2,z320,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z321,z6])],[(0,[z322,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z113,z1,z3,z5,z6]),(0,[z7,z1,z323,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z324,z6])],[(1,[z7,z325,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z326,z6]),(0,[z7,z1,z277,z2,z3,z5,z6]),(0,[z7,z1,z2,z327,z3,z5,z6]),(0,[z7,z1,z2,z170,z3,z5,z6])]],
   [[(0,[z328,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z329,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z295,z6]),(0,[z7,z1,z2,z3,z5,z330,z6])],[(0,[z20,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z331,z2,z3,z5,z6]),(0,[z137,z7,z125,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z85,z5,z6]),(0,[z7,z332,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z333])],[(0,[z7,z1,z2,z3,z5,z334,z6]),(0,[z335,z7,z1,z2,z3,z5,z6]),(0,[z7,z336,z1,z2,z3,z5,z6]),(0,[z7,z1,z46,z13,z2,z3,z5]),(0,[z7,z1,z2,z3,z337,z5,z6]),(0,[z7,z338,z1,z2,z3,z5,z6])],[(0,[z221,z7,z84,z2,z3,z5,z6]),(0,[z7,z138,z1,z2,z5,z168,z6]),(0,[z339,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z340,z5,z6]),(0,[z7,z1,z2,z3,z5,z341,z6])],[(0,[z221,z21,z7,z2,z3,z5,z6]),(0,[z221,z7,z2,z3,z41,z5,z6]),(0,[z20,z7,z1,z35,z3,z5,z6]),(0,[z7,z342,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z343]),(0,[z7,z1,z2,z3,z5,z6,z344]),(0,[z7,z1,z2,z3,z5,z345,z6]),(0,[z7,z1,z2,z346,z3,z5,z6])],[(0,[z347,z7,z1,z2,z3,z5,z6]),(0,[z112,z7,z1,z3,z61,z5,z6]),(0,[z7,z1,z2,z348,z3,z5,z6]),(0,[z7,z140,z1,z2,z3,z5,z6])],[(0,[z221,z7,z1,z2,z3,z5,z6]),(0,[z349,z7,z1,z2,z3,z5,z6]),(0,[z7,z350,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z351,z6]),(0,[z1,z2,z3,z5,z6,z352,z45]),(0,[z7,z353,z1,z2,z3,z5,z6]),(0,[z7,z1,z354,z2,z3,z5,z6]),(0,[z7,z1,z2,z143,z3,z5,z168])],[(0,[z20,z7,z1,z3,z5,z44,z6]),(1,[z7,z22,z2,z3,z41,z6]),(0,[z7,z1,z355,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z4,z6,z136]),(0,[z7,z1,z2,z356,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z357]),(0,[z358,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z359,z5,z6]),(0,[z7,z22,z1,z2,z3,z6,z136])],[(0,[z7,z1,z2,z3,z5,z360,z6]),(0,[z7,z1,z361,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z47]),(0,[z362,z7,z1,z2,z3,z5,z6])],[(0,[z363,z7,z1,z2,z3,z5,z6]),(0,[z12,z7,z90,z1,z2,z3,z5]),(0,[z7,z125,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z55])],[(0,[z7,z364,z1,z2,z3,z5,z6]),(1,[z7,z167,z1,z2,z72,z6])],[(0,[z7,z1,z2,z3,z5,z6,z365]),(0,[z7,z366,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z367,z6])],[(0,[z368,z7,z1,z2,z3,z5,z6]),(0,[z1,z35,z2,z76,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z369,z6]),(1,[z7,z1,z370,z2,z5,z6]),(0,[z371,z7,z1,z2,z3,z5,z6])],[(0,[z7,z237,z1,z3,z5,z51,z6]),(0,[z7,z1,z2,z372,z3,z5,z6]),(0,[z7,z1,z2,z373,z3,z5,z6]),(0,[z7,z1,z2,z3,z374,z5,z6]),(0,[z7,z114,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z71,z3,z177,z6]),(0,[z7,z1,z2,z375,z3,z5,z6])]],
   [[(1,[z7,z28,z1,z3,z5,z6]),(0,[z1,z35,z2,z79,z3,z5,z6]),(1,[z7,z125,z2,z181,z5,z6]),(1,[z131,z7,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z376,z5,z6]),(0,[z7,z377,z1,z2,z3,z5,z6])],[(1,[z7,z113,z230,z3,z5,z6]),(0,[z7,z1,z2,z3,z378,z5,z6]),(0,[z7,z22,z2,z3,z41,z5,z6]),(0,[z7,z1,z25,z2,z3,z5,z6])],[(0,[z7,z379,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z380,z3,z5,z6])],[(0,[z7,z1,z2,z76,z3,z5,z6]),(0,[z7,z1,z2,z3,z381,z5,z6]),(0,[z7,z22,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z382,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z383,z6])],[(0,[z36,z7,z1,z2,z3,z5,z168]),(0,[z7,z1,z384,z9,z3,z5,z6]),(0,[z7,z1,z2,z71,z177,z5,z6]),(0,[z7,z385,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z386])],[(0,[z7,z1,z387,z2,z76,z3,z5]),(0,[z7,z1,z2,z79,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z388,z6]),(0,[z7,z1,z2,z3,z5,z389,z6]),(0,[z7,z1,z2,z390,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z391,z6]),(0,[z7,z392,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z393,z5,z6]),(0,[z394,z7,z1,z2,z3,z5,z6]),(0,[z54,z7,z1,z2,z3,z5,z6]),(0,[z395,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z396,z6])],[(0,[z7,z1,z2,z3,z397,z5,z6]),(0,[z68,z21,z7,z1,z2,z3,z6]),(1,[z7,z1,z2,z398,z5,z6]),(0,[z7,z140,z1,z25,z3,z5,z6]),(0,[z7,z399,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z71,z177,z6])],[(0,[z400,z7,z1,z2,z3,z5,z6]),(0,[z7,z401,z1,z2,z3,z5,z6]),(0,[z20,z7,z96,z1,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z352])],[(0,[z112,z1,z2,z79,z3,z5,z6]),(0,[z7,z125,z1,z2,z24,z5,z6]),(0,[z7,z1,z2,z3,z5,z402,z6]),(0,[z7,z1,z403,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z404,z6])],[(0,[z7,z1,z2,z3,z5,z405,z6]),(0,[z7,z406,z1,z2,z3,z5,z6]),(0,[z7,z125,z1,z2,z181,z5,z6]),(0,[z7,z1,z2,z3,z407,z5,z6]),(0,[z7,z1,z46,z2,z177,z5,z6]),(0,[z7,z1,z2,z3,z5,z408,z6]),(0,[z7,z1,z2,z409,z3,z5,z6])],[(0,[z7,z1,z2,z3,z410,z5,z6]),(0,[z7,z2,z3,z5,z91,z6,z55])],[(0,[z7,z1,z411,z2,z3,z5,z6])],[(0,[z36,z54,z7,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z412,z5,z6]),(0,[z7,z1,z413,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z414,z6])]],
   [[(0,[z137,z1,z35,z2,z3,z5,z6]),(0,[z7,z1,z415,z2,z3,z5,z6]),(0,[z416,z7,z1,z2,z3,z5,z6])],[(1,[z137,z1,z2,z38,z5,z6]),(0,[z37,z1,z2,z79,z3,z5,z6]),(0,[z417,z7,z1,z2,z3,z5,z6])],[(1,[z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z24,z177,z5,z6]),(0,[z7,z418,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z72,z6])],[(0,[z83,z7,z29,z2,z3,z5,z6]),(0,[z419,z7,z1,z2,z3,z5,z6]),(0,[z420,z7,z1,z2,z3,z5,z6]),(0,[z7,z122,z22,z1,z2,z3,z6])],[(0,[z7,z325,z1,z2,z3,z5,z6]),(0,[z7,z421,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z422,z5,z6]),(0,[z7,z1,z25,z2,z423,z5,z6]),(0,[z7,z1,z2,z3,z5,z424,z6])],[(0,[z7,z96,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z425]),(0,[z7,z1,z426,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z427,z5,z6]),(0,[z7,z1,z428,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z429,z5,z6]),(0,[z20,z1,z35,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z430]),(0,[z7,z1,z2,z230,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z431,z6])],[(0,[z432,z7,z1,z2,z3,z5,z6]),(0,[z433,z7,z1,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z71,z5,z6])]],
   [[(0,[z7,z1,z434,z2,z3,z5,z6]),(0,[z7,z167,z1,z46,z2,z5,z6])],[(0,[z7,z1,z435,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z91,z402,z6])],[(0,[z7,z1,z2,z3,z5,z436,z6]),(0,[z7,z437,z1,z2,z3,z5,z6]),(0,[z7,z125,z40,z2,z3,z5,z6]),(0,[z7,z1,z2,z143,z10,z5,z6]),(1,[z7,z1,z46,z2,z5,z47])],[(0,[z7,z1,z2,z3,z5,z438,z6]),(0,[z7,z1,z2,z3,z439,z5,z6]),(1,[z7,z102,z1,z2,z3,z6])],[(0,[z7,z1,z2,z3,z440,z5,z6]),(0,[z7,z1,z217,z79,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z141,z6]),(0,[z7,z1,z441,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z442]),(0,[z7,z1,z2,z3,z443,z5,z6]),(0,[z7,z1,z2,z444,z3,z5,z6])],[(0,[z7,z1,z75,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z445]),(0,[z7,z1,z384,z2,z10,z5,z6]),(0,[z7,z102,z1,z2,z3,z10,z6]),(0,[z7,z1,z46,z2,z3,z5,z168]),(1,[z7,z1,z2,z3,z115,z136])],[(0,[z7,z1,z79,z3,z397,z5,z6]),(1,[z7,z1,z2,z3,z446,z6]),(0,[z7,z96,z1,z40,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z447,z6]),(0,[z7,z1,z2,z3,z5,z6,z448]),(0,[z7,z1,z2,z3,z5,z449,z6]),(0,[z7,z1,z46,z2,z143,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z450,z5,z6])],[(0,[z21,z7,z1,z25,z2,z3,z6]),(0,[z7,z1,z2,z3,z61,z5,z6]),(0,[z7,z1,z451,z2,z3,z5,z6]),(0,[z7,z1,z452,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z453,z5,z6])],[],[(0,[z7,z1,z2,z3,z454,z5,z6]),(0,[z20,z7,z1,z76,z3,z5,z6]),(0,[z7,z1,z2,z3,z455,z5,z6]),(0,[z7,z1,z2,z3,z5,z456,z6]),(0,[z457,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z458,z5,z6]),(1,[z7,z1,z2,z5,z185,z6])],[(0,[z7,z2,z3,z41,z5,z6,z55]),(0,[z7,z2,z3,z166,z10,z5,z6]),(1,[z7,z1,z2,z423,z5,z6]),(0,[z7,z1,z459,z2,z3,z5,z6])],[(0,[z7,z1,z460,z2,z3,z5,z6])],[(0,[z7,z1,z461,z2,z3,z5,z6]),(0,[z21,z7,z1,z2,z3,z41,z6])],[(0,[z462,z7,z1,z2,z3,z5,z6]),(0,[z12,z7,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z5,z67,z6]),(0,[z7,z1,z13,z2,z77,z5,z6])]],
   [[(0,[z84,z1,z29,z2,z3,z5,z6]),(0,[z7,z463,z1,z2,z3,z5,z6]),(0,[z7,z22,z1,z2,z3,z141,z6]),(0,[z7,z464,z1,z2,z3,z5,z6])],[(0,[z7,z290,z1,z2,z3,z5,z6]),(0,[z7,z465,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z381,z5,z6]),(0,[z7,z1,z3,z5,z186,z6,z193]),(1,[z7,z138,z2,z195,z5,z6]),(0,[z7,z1,z466,z2,z3,z5,z6]),(0,[z54,z7,z2,z3,z5,z91,z6]),(0,[z7,z1,z2,z467,z3,z5,z6]),(0,[z7,z1,z25,z2,z422,z5,z6])],[(0,[z7,z1,z2,z3,z5,z468,z6]),(0,[z21,z7,z40,z2,z3,z5,z6]),(1,[z54,z7,z2,z3,z5,z91]),(0,[z7,z1,z2,z3,z5,z6,z469]),(0,[z7,z470,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z471,z3,z5,z6])],[(1,[z112,z1,z76,z3,z5,z6]),(0,[z7,z1,z472,z2,z3,z5,z6]),(0,[z12,z7,z1,z117,z2,z3,z5]),(0,[z473,z7,z1,z2,z3,z5,z6]),(1,[z101,z1,z2,z3,z5,z6]),(0,[z474,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z25,z2,z71,z3,z6])],[(0,[z7,z1,z475,z2,z3,z5,z6]),(0,[z7,z1,z2,z476,z3,z5,z6]),(1,[z7,z1,z2,z3,z247,z6]),(0,[z7,z113,z1,z230,z3,z5,z6]),(0,[z7,z477,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z478,z3,z5,z6])],[(0,[z7,z1,z2,z3,z51,z6,z136]),(0,[z21,z0,z7,z1,z2,z3,z6]),(1,[z7,z479,z2,z3,z5,z6]),(0,[z7,z480,z1,z2,z3,z5,z6]),(0,[z481,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z482])],[(0,[z7,z125,z1,z2,z5,z168,z6]),(0,[z21,z7,z1,z2,z3,z141,z6]),(0,[z7,z1,z9,z117,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z483,z3,z5,z6]),(0,[z37,z7,z1,z2,z177,z5,z6]),(0,[z7,z484,z1,z2,z3,z5,z6]),(0,[z7,z1,z485,z2,z3,z5,z6])],[(0,[z486,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z487]),(0,[z7,z1,z2,z488,z3,z5,z6])],[(0,[z489,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z490,z6]),(0,[z7,z90,z1,z2,z3,z5,z55])],[(0,[z7,z1,z2,z3,z5,z491,z6]),(0,[z88,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z492,z6])],[(0,[z7,z1,z2,z3,z493,z5,z6]),(0,[z7,z1,z2,z3,z494,z5,z6]),(0,[z7,z1,z2,z3,z5,z495,z6]),(0,[z7,z96,z40,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z77,z5,z6])],[(0,[z496,z7,z1,z2,z3,z5,z6]),(0,[z68,z1,z2,z3,z5,z51,z6]),(0,[z7,z1,z2,z3,z497,z5,z6]),(0,[z7,z498,z1,z2,z3,z5,z6]),(1,[z7,z90,z2,z3,z5,z55]),(0,[z7,z1,z2,z3,z5,z499,z6])],[(0,[z7,z1,z2,z3,z5,z500,z6]),(0,[z1,z2,z3,z4,z5,z51,z6]),(0,[z7,z1,z2,z3,z41,z5,z6]),(0,[z7,z1,z2,z3,z501,z5,z6])],[(0,[z7,z1,z2,z3,z5,z502,z6]),(0,[z7,z1,z2,z3,z5,z503,z6])]],
   [[(0,[z7,z1,z1,z2,z3,z5,z6]),(0,[z7,z504,z1,z2,z3,z5,z6]),(0,[z7,z1,z505,z2,z3,z5,z6]),(1,[z7,z1,z2,z225,z3,z6]),(0,[z7,z1,z506,z2,z3,z5,z6]),(0,[z7,z1,z384,z3,z10,z5,z6]),(0,[z7,z1,z2,z3,z5,z507,z6]),(1,[z7,z140,z1,z3,z16,z6]),(0,[z7,z1,z13,z117,z3,z5,z6])],[(0,[z37,z7,z167,z1,z2,z5,z6]),(0,[z508,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z422,z5,z6])],[(0,[z112,z7,z1,z2,z121,z5,z6])],[(0,[z112,z7,z140,z1,z3,z5,z6])],[(0,[z7,z509,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z510,z5,z6])],[(0,[z511,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z512,z5,z6]),(0,[z12,z7,z1,z2,z3,z5,z67]),(0,[z7,z1,z2,z3,z5,z513,z6]),(0,[z514,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z515,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z516,z6])],[(0,[z7,z1,z370,z2,z3,z5,z6]),(1,[z7,z1,z2,z143,z5,z168])],[(0,[z7,z1,z2,z3,z5,z517,z6]),(0,[z7,z1,z2,z3,z115,z6,z136])]],
   [[(0,[z7,z191,z1,z2,z3,z5,z6]),(0,[z7,z290,z1,z29,z2,z5,z6]),(0,[z7,z1,z2,z3,z518,z5,z6]),(0,[z20,z7,z1,z3,z61,z5,z6]),(0,[z7,z1,z2,z3,z5,z519,z6]),(0,[z7,z15,z1,z2,z3,z5,z6])],[(0,[z64,z7,z1,z2,z3,z5,z6]),(0,[z520,z7,z1,z2,z3,z5,z6])],[(0,[z221,z1,z29,z2,z3,z5,z6]),(0,[z7,z1,z2,z521,z3,z5,z6]),(0,[z7,z152,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z10,z5,z6,z47])],[(0,[z7,z1,z2,z3,z522,z5,z6]),(0,[z523,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z524,z6]),(0,[z7,z1,z2,z3,z5,z525,z6])],[(1,[z7,z74,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z526,z6]),(0,[z527,z7,z1,z2,z3,z5,z6]),(0,[z36,z7,z90,z1,z2,z3,z5]),(0,[z7,z2,z195,z3,z181,z5,z6])],[(0,[z7,z1,z2,z3,z5,z528,z6]),(0,[z7,z2,z3,z41,z5,z141,z6]),(0,[z7,z1,z529,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z530,z6])],[(1,[z7,z111,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z531,z6]),(0,[z7,z1,z2,z225,z230,z3,z6]),(0,[z7,z1,z2,z3,z5,z16,z6])],[(0,[z112,z7,z1,z9,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z532]),(0,[z7,z1,z2,z3,z5,z6,z533]),(0,[z7,z1,z534,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z535,z5,z6]),(1,[z7,z2,z3,z5,z536,z6])]],
   [[(0,[z54,z7,z84,z2,z3,z5,z6]),(0,[z537,z7,z1,z2,z3,z5,z6]),(0,[z7,z538,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z539,z6]),(1,[z7,z1,z3,z397,z5,z6]),(0,[z54,z12,z7,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z540,z5,z6]),(0,[z54,z7,z2,z3,z41,z5,z6]),(0,[z7,z1,z541,z2,z3,z5,z6]),(0,[z7,z1,z541,z2,z5,z6,z136])],[(0,[z7,z1,z2,z3,z5,z6,z542]),(0,[z7,z1,z2,z3,z543,z5,z6]),(0,[z544,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z132,z6,z136])],[(0,[z0,z7,z22,z1,z2,z3,z6]),(1,[z7,z8,z1,z2,z3,z6]),(0,[z7,z40,z2,z195,z3,z5,z6]),(0,[z7,z1,z2,z24,z3,z5,z6]),(0,[z7,z1,z13,z2,z143,z3,z5])],[(0,[z112,z1,z2,z76,z3,z5,z6]),(0,[z7,z1,z545,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z546,z10,z6])],[(0,[z7,z1,z547,z2,z3,z5,z6]),(1,[z7,z1,z80,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z548,z6]),(1,[z7,z1,z541,z2,z5,z6])],[(0,[z7,z84,z1,z2,z3,z5,z6]),(0,[z83,z84,z1,z2,z3,z5,z6]),(0,[z7,z1,z40,z2,z398,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z549]),(0,[z68,z0,z1,z2,z3,z5,z6]),(0,[z68,z7,z22,z1,z2,z3,z6]),(0,[z7,z125,z138,z2,z3,z5,z6]),(0,[z550,z7,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z551,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z552,z6]),(0,[z7,z1,z2,z3,z553,z5,z6]),(0,[z7,z1,z2,z3,z115,z5,z132])],[(0,[z7,z1,z2,z554,z3,z5,z6]),(0,[z7,z1,z25,z3,z61,z5,z6]),(0,[z7,z1,z2,z3,z5,z555,z6])],[(0,[z7,z1,z2,z3,z5,z556,z6]),(0,[z7,z1,z2,z3,z5,z6,z557]),(0,[z7,z1,z2,z3,z5,z558,z6]),(0,[z7,z1,z2,z3,z5,z559,z6]),(0,[z7,z1,z2,z423,z3,z5,z6]),(0,[z7,z1,z2,z143,z5,z168,z6])],[(0,[z7,z325,z1,z29,z3,z5,z6]),(0,[z7,z1,z560,z2,z3,z5,z6]),(0,[z7,z1,z479,z2,z3,z5,z6]),(0,[z7,z561,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z562,z6])],[(0,[z7,z28,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z5,z6])],[(0,[z563,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z564,z6]),(0,[z565,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z352])],[(0,[z7,z191,z1,z29,z2,z5,z6]),(0,[z36,z112,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z566,z6]),(1,[z7,z2,z3,z5,z567,z6]),(0,[z7,z1,z40,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z10,z5,z6]),(1,[z7,z1,z244,z3,z5,z6])]],
   [[(0,[z7,z1,z568,z2,z3,z5,z6]),(1,[z7,z1,z2,z5,z295,z6]),(0,[z7,z1,z117,z2,z3,z5,z44])],[(0,[z112,z7,z1,z2,z94,z5,z6]),(0,[z7,z113,z2,z195,z3,z5,z6]),(0,[z7,z96,z1,z230,z3,z5,z6]),(1,[z7,z1,z2,z85,z5,z6]),(0,[z7,z1,z2,z3,z569,z5,z6]),(0,[z7,z1,z2,z3,z5,z91,z6]),(0,[z101,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z570,z2,z3,z5,z6]),(0,[z7,z1,z46,z297,z3,z5,z6])],[(0,[z571,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z572,z3,z5,z6])],[(0,[z12,z7,z1,z2,z3,z115,z5]),(0,[z573,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z117,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z3,z5,z6])],[(0,[z7,z52,z1,z2,z3,z5,z6]),(0,[z7,z574,z1,z2,z3,z5,z6]),(0,[z7,z575,z1,z2,z3,z5,z6]),(0,[z7,z576,z1,z2,z3,z5,z6])],[(0,[z7,z577,z1,z2,z3,z5,z6]),(0,[z7,z22,z1,z25,z2,z3,z6])],[(0,[z7,z7,z1,z2,z3,z5,z6]),(0,[z83,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z79,z3,z5,z566]),(0,[z7,z308,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z67,z6]),(0,[z12,z7,z122,z1,z2,z3,z5]),(0,[z7,z578,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z579,z3,z5,z6]),(0,[z7,z1,z2,z3,z580,z5,z6]),(0,[z7,z1,z24,z3,z10,z5,z6]),(0,[z7,z1,z2,z3,z581,z5,z6])],[(0,[z7,z582,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z583,z3,z5,z6]),(0,[z7,z1,z584,z2,z3,z5,z6]),(0,[z7,z122,z1,z2,z3,z51,z6]),(0,[z7,z1,z2,z3,z585,z5,z6]),(0,[z7,z1,z2,z3,z586,z5,z6]),(0,[z587,z7,z1,z2,z3,z5,z6]),(0,[z588,z7,z1,z2,z3,z5,z6])]],
   [[(1,[z7,z1,z2,z3,z275,z5]),(0,[z7,z589,z1,z2,z3,z5,z6]),(0,[z7,z1,z590,z2,z3,z5,z6]),(0,[z7,z1,z591,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z592,z6]),(0,[z7,z1,z2,z297,z3,z5,z6])],[(0,[z593,z7,z1,z2,z3,z5,z6]),(0,[z7,z140,z1,z2,z71,z3,z6]),(0,[z7,z1,z594,z2,z3,z5,z6]),(0,[z7,z1,z2,z143,z3,z5,z6])],[(0,[z595,z7,z1,z2,z3,z5,z6]),(0,[z7,z22,z1,z2,z3,z41,z6]),(0,[z596,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z597,z6])],[(0,[z7,z1,z2,z598,z3,z5,z6]),(0,[z137,z1,z2,z3,z38,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z599])],[(0,[z112,z7,z1,z13,z3,z5,z6]),(0,[z7,z1,z2,z600,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z601,z6]),(0,[z7,z1,z2,z3,z602,z5,z6]),(0,[z603,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z604,z3,z5,z6]),(0,[z7,z1,z384,z2,z3,z5,z6])],[(0,[z605,z7,z1,z2,z3,z5,z6])],[(0,[z606,z7,z1,z2,z3,z5,z6]),(0,[z7,z90,z2,z3,z5,z6,z55]),(0,[z7,z1,z2,z3,z5,z607,z6])],[(0,[z608,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z117,z3,z5,z44])]],
   [[(0,[z221,z7,z29,z2,z3,z5,z6]),(0,[z7,z1,z2,z609,z3,z5,z6]),(0,[z7,z610,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z402,z6]),(0,[z611,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z612,z5,z6])],[(0,[z7,z613,z1,z2,z3,z5,z6]),(0,[z7,z614,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z615,z6]),(0,[z7,z1,z2,z3,z5,z616,z6]),(0,[z7,z1,z2,z3,z5,z617,z6]),(0,[z7,z1,z2,z3,z5,z618,z6])],[(0,[z7,z619,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z5,z566]),(0,[z21,z54,z7,z2,z3,z5,z6]),(0,[z7,z1,z2,z5,z185,z6,z136])],[(0,[z7,z167,z1,z2,z24,z5,z6]),(0,[z620,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z621,z5,z6]),(0,[z7,z1,z2,z3,z5,z622,z6])],[(0,[z37,z7,z138,z1,z2,z5,z6]),(0,[z7,z623,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z446,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z6])],[(1,[z7,z1,z277,z3,z5,z6]),(0,[z7,z113,z96,z2,z3,z5,z6]),(0,[z7,z624,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z625,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z536,z6])],[(0,[z7,z1,z2,z3,z5,z6,z626]),(0,[z7,z1,z3,z39,z5,z51,z6]),(0,[z7,z1,z627,z2,z3,z5,z6])],[(0,[z137,z7,z1,z2,z177,z5,z6]),(0,[z7,z1,z2,z3,z628,z5,z6]),(0,[z7,z1,z3,z10,z5,z6,z45])]],
   [[(0,[z629,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z275,z5,z6]),(0,[z36,z7,z1,z2,z3,z5,z6]),(1,[z36,z1,z2,z3,z5,z193]),(0,[z7,z1,z244,z2,z3,z5,z6]),(0,[z7,z122,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z132,z6])],[(0,[z7,z1,z2,z630,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z631]),(1,[z88,z7,z2,z3,z5,z6]),(1,[z7,z206,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z177,z5,z6]),(0,[z131,z7,z1,z2,z3,z5,z6])],[(0,[z12,z7,z1,z2,z3,z5,z47]),(0,[z7,z1,z117,z3,z10,z5,z6])],[(0,[z7,z1,z2,z3,z632,z5,z6]),(0,[z7,z138,z2,z195,z3,z5,z6]),(0,[z7,z1,z2,z3,z633,z5,z6]),(0,[z7,z1,z2,z3,z5,z634,z6])],[(0,[z7,z1,z2,z635,z3,z5,z6]),(0,[z36,z7,z1,z117,z2,z3,z5]),(0,[z21,z7,z113,z2,z3,z5,z6]),(0,[z7,z1,z384,z2,z24,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z45])],[(0,[z636,z7,z1,z2,z3,z5,z6]),(0,[z7,z637,z1,z2,z3,z5,z6]),(0,[z7,z40,z2,z230,z3,z5,z6]),(0,[z7,z125,z1,z46,z2,z5,z6]),(0,[z7,z1,z638,z2,z3,z5,z6]),(0,[z7,z1,z25,z2,z3,z61,z6]),(0,[z639,z7,z1,z2,z3,z5,z6])],[(0,[z640,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z79,z3,z5,z448]),(0,[z7,z1,z2,z3,z5,z641,z6]),(0,[z7,z1,z2,z3,z5,z642,z6]),(0,[z7,z122,z1,z2,z3,z5,z132])],[(0,[z7,z1,z643,z2,z3,z5,z6]),(0,[z644,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z24,z38,z5,z6]),(1,[z21,z7,z2,z3,z141,z6]),(0,[z645,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z646,z6])]],
   [[(0,[z7,z1,z2,z647,z3,z5,z6]),(0,[z137,z7,z167,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z5,z648,z6]),(0,[z7,z649,z1,z2,z3,z5,z6]),(0,[z7,z167,z140,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z650]),(0,[z7,z1,z651,z2,z3,z5,z6])],[(0,[z7,z1,z158,z29,z2,z3,z6]),(0,[z112,z137,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z652,z3,z5,z6]),(0,[z7,z2,z3,z5,z567,z51,z6]),(0,[z12,z7,z1,z2,z3,z5,z193]),(0,[z7,z1,z653,z2,z3,z5,z6])],[(0,[z112,z7,z1,z3,z10,z5,z6]),(0,[z7,z654,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z655])],[(0,[z7,z1,z2,z3,z5,z6,z656]),(0,[z7,z1,z2,z657,z3,z5,z6])],[(0,[z658,z7,z1,z2,z3,z5,z6]),(0,[z36,z7,z1,z2,z3,z446,z6]),(0,[z7,z1,z2,z3,z5,z186,z6]),(0,[z659,z7,z1,z2,z3,z5,z6]),(0,[z7,z138,z1,z46,z2,z5,z6])],[(0,[z7,z1,z2,z3,z5,z660,z6]),(0,[z7,z1,z2,z661,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z567,z6]),(0,[z662,z7,z1,z2,z3,z5,z6])],[(0,[z7,z663,z1,z2,z3,z5,z6]),(0,[z7,z125,z2,z3,z181,z5,z6])],[(0,[z37,z137,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z664,z6]),(0,[z7,z665,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z666]),(0,[z7,z667,z1,z2,z3,z5,z6]),(0,[z668,z7,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z669,z3,z5,z6]),(1,[z7,z1,z2,z3,z546,z6]),(0,[z7,z1,z80,z2,z3,z10,z5]),(0,[z670,z7,z1,z2,z3,z5,z6]),(0,[z671,z7,z1,z2,z3,z5,z6]),(0,[z7,z122,z1,z2,z3,z115,z6])],[(0,[z7,z1,z2,z672,z3,z5,z6]),(1,[z7,z1,z387,z2,z3,z5]),(0,[z7,z1,z2,z71,z3,z5,z6])],[(0,[z7,z1,z2,z673,z3,z5,z6]),(0,[z7,z1,z2,z3,z674,z5,z6]),(1,[z7,z1,z2,z3,z5,z448]),(0,[z7,z138,z1,z2,z195,z5,z6]),(0,[z7,z675,z1,z2,z3,z5,z6]),(0,[z7,z1,z13,z3,z5,z6,z45]),(0,[z7,z676,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z677,z6])],[(0,[z7,z1,z678,z2,z3,z5,z6]),(0,[z7,z1,z35,z2,z3,z5,z6]),(0,[z7,z52,z1,z2,z3,z5,z51]),(1,[z12,z1,z2,z3,z5,z67]),(0,[z7,z113,z2,z230,z3,z5,z6]),(0,[z7,z679,z1,z2,z3,z5,z6]),(1,[z7,z1,z384,z10,z5,z6])],[(0,[z21,z83,z7,z2,z3,z5,z6]),(0,[z680,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z681,z3,z5,z6])],[(0,[z7,z1,z2,z24,z79,z5,z6]),(0,[z7,z1,z2,z381,z5,z51,z6]),(0,[z7,z1,z2,z3,z5,z6,z682])],[(0,[z7,z1,z2,z3,z5,z683,z6]),(0,[z684,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z75,z2,z3,z5]),(0,[z20,z7,z140,z1,z3,z5,z6]),(0,[z36,z7,z1,z2,z3,z5,z67]),(0,[z7,z1,z2,z685,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z686,z6]),(0,[z7,z140,z1,z2,z3,z16,z6]),(0,[z7,z2,z3,z5,z536,z16,z6])],[(0,[z687,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z387,z2,z3,z5,z6]),(0,[z7,z1,z2,z398,z3,z5,z6]),(0,[z7,z1,z2,z3,z688,z5,z6]),(0,[z689,z7,z1,z2,z3,z5,z6])]],
   [[(0,[z36,z12,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z690,z3,z5,z6]),(0,[z7,z1,z2,z691,z3,z5,z6]),(0,[z7,z1,z46,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z115,z5,z136]),(0,[z7,z1,z692,z2,z3,z5,z6]),(0,[z7,z1,z2,z693,z3,z5,z6])],[(1,[z7,z308,z2,z3,z5,z6]),(0,[z7,z1,z694,z2,z3,z5,z6]),(0,[z7,z2,z3,z5,z132,z196,z6])],[(0,[z36,z7,z1,z2,z3,z247,z6]),(0,[z7,z1,z2,z3,z5,z695,z6]),(0,[z7,z1,z2,z696,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z697]),(0,[z7,z698,z1,z2,z3,z5,z6])],[(0,[z699,z7,z1,z2,z3,z5,z6]),(0,[z700,z7,z1,z2,z3,z5,z6]),(0,[z36,z7,z479,z2,z3,z5,z6]),(0,[z21,z7,z2,z3,z5,z6,z55])],[(0,[z7,z1,z46,z117,z2,z3,z5])],[(0,[z7,z1,z2,z3,z701,z5,z6]),(0,[z7,z1,z2,z3,z546,z5,z6]),(0,[z7,z1,z2,z3,z115,z5,z6])],[(0,[z7,z1,z2,z3,z702,z5,z6]),(1,[z7,z2,z3,z166,z5,z6])],[(0,[z703,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z704,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z705,z5,z6]),(0,[z7,z1,z370,z2,z5,z6,z55]),(0,[z7,z167,z1,z2,z5,z168,z6]),(0,[z7,z706,z1,z2,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z1,z2,z707,z3,z5]),(0,[z7,z1,z708,z3,z5,z6])],[(0,[z7,z2,z3,z41,z558,z6]),(0,[z7,z1,z709,z3,z5,z6]),(0,[z7,z710,z1,z3,z5,z6])],[(0,[z150,z83,z7,z2,z3,z6]),(0,[z7,z1,z2,z3,z711,z6]),(0,[z7,z2,z3,z5,z712,z6])],[(0,[z7,z1,z2,z3,z713,z6]),(0,[z7,z40,z3,z410,z5,z6]),(0,[z714,z7,z2,z3,z5,z6])],[(0,[z1,z2,z79,z94,z5,z6]),(0,[z7,z1,z277,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z715]),(0,[z7,z1,z2,z716,z5,z6]),(0,[z7,z1,z717,z3,z5,z6]),(0,[z7,z15,z140,z3,z16,z6])],[(0,[z7,z111,z325,z1,z3,z5]),(0,[z7,z1,z2,z3,z718,z6]),(0,[z7,z1,z2,z719,z5,z6]),(0,[z7,z152,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z720]),(1,[z64,z1,z13,z3,z5])],[(0,[z7,z721,z2,z3,z5,z6]),(0,[z7,z52,z1,z3,z39,z5]),(0,[z7,z1,z2,z722,z5,z6]),(0,[z7,z1,z117,z3,z5,z723])],[(0,[z7,z1,z724,z3,z5,z6]),(0,[z36,z1,z2,z3,z5,z193]),(0,[z7,z1,z2,z725,z5,z6])]],
   [[(0,[z7,z1,z2,z726,z5,z6]),(0,[z112,z1,z727,z3,z5,z6]),(0,[z7,z206,z1,z2,z5,z6]),(0,[z7,z728,z2,z3,z5,z6]),(0,[z7,z140,z1,z346,z3,z6]),(0,[z7,z729,z1,z3,z5,z6])],[(0,[z88,z7,z122,z2,z3,z6]),(0,[z1,z80,z2,z3,z86,z5]),(0,[z7,z1,z730,z2,z3,z6])],[(0,[z7,z1,z2,z3,z438,z136]),(0,[z7,z731,z1,z3,z5,z6]),(1,[z7,z1,z2,z5,z732])],[(1,[z7,z733,z3,z5,z6])],[(0,[z64,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z5,z734,z6]),(0,[z7,z125,z1,z80,z2,z5]),(0,[z101,z167,z1,z2,z5,z6]),(0,[z7,z735,z2,z3,z5,z6])],[(0,[z7,z122,z1,z2,z3,z601]),(0,[z7,z1,z2,z736,z5,z6]),(0,[z54,z7,z2,z3,z5,z737]),(0,[z64,z1,z13,z3,z5,z6])],[(0,[z7,z1,z738,z2,z5,z6]),(0,[z7,z1,z2,z381,z275,z5]),(0,[z21,z7,z2,z3,z141,z6])],[(0,[z7,z1,z158,z2,z3,z6]),(0,[z7,z28,z1,z158,z3,z6]),(0,[z7,z80,z2,z3,z166,z5])]],
   [[(0,[z7,z28,z290,z1,z5,z6]),(0,[z36,z1,z277,z3,z5,z6])],[(0,[z7,z2,z3,z41,z447,z6]),(0,[z112,z7,z1,z77,z5,z6]),(0,[z68,z88,z2,z3,z51,z6]),(0,[z7,z1,z2,z3,z5,z739]),(0,[z1,z2,z3,z5,z67,z739]),(0,[z7,z1,z2,z3,z5,z740]),(0,[z7,z1,z2,z3,z741,z6])],[(0,[z7,z1,z2,z3,z5,z742]),(0,[z7,z1,z277,z743,z5,z6]),(0,[z7,z1,z2,z5,z6,z744]),(0,[z7,z90,z2,z5,z295,z55]),(0,[z7,z745,z2,z3,z5,z6]),(0,[z7,z2,z3,z5,z6,z746]),(0,[z7,z1,z2,z71,z422,z6]),(0,[z747,z1,z2,z3,z5,z6])],[(0,[z88,z7,z2,z3,z275,z5]),(0,[z36,z1,z2,z3,z446,z193]),(0,[z7,z1,z9,z748,z5,z6])],[(0,[z1,z2,z79,z151,z5,z6]),(0,[z12,z1,z201,z2,z3,z5]),(0,[z7,z8,z40,z2,z3,z6])],[(0,[z7,z1,z2,z3,z5,z749]),(0,[z88,z7,z237,z3,z5,z6]),(0,[z7,z1,z750,z3,z5,z6]),(0,[z7,z40,z733,z3,z5,z6]),(0,[z64,z1,z13,z3,z5,z45])],[(0,[z20,z7,z1,z80,z3,z5]),(0,[z68,z237,z1,z3,z51,z6]),(0,[z7,z751,z2,z3,z5,z6]),(0,[z752,z7,z1,z2,z5,z6])],[(0,[z36,z7,z1,z2,z77,z5]),(0,[z7,z125,z2,z753,z5,z6]),(0,[z7,z754,z1,z3,z5,z6]),(0,[z7,z1,z2,z755,z5,z6]),(0,[z7,z1,z9,z24,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z756,z6]),(0,[z7,z757,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z758,z6]),(0,[z7,z1,z387,z2,z3,z5]),(0,[z7,z759,z2,z3,z5,z6]),(0,[z7,z760,z2,z3,z5,z6]),(0,[z36,z1,z176,z2,z3,z5])],[(0,[z419,z7,z1,z13,z3,z5]),(0,[z7,z1,z2,z3,z5,z448]),(0,[z7,z1,z2,z761,z5,z6])],[(0,[z7,z125,z284,z2,z5,z6]),(0,[z37,z1,z2,z232,z5,z6]),(0,[z762,z1,z2,z3,z5,z6]),(0,[z763,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z5,z168,z318])],[(0,[z7,z1,z2,z3,z764,z6]),(0,[z7,z1,z217,z3,z5,z6]),(0,[z7,z1,z2,z765,z5,z6]),(0,[z88,z0,z7,z2,z3,z6]),(1,[z7,z1,z748,z5,z6])],[(0,[z20,z1,z3,z5,z396,z6]),(0,[z36,z1,z545,z2,z3,z5]),(0,[z7,z1,z3,z766,z5,z6]),(0,[z7,z1,z2,z3,z5,z767]),(0,[z7,z1,z529,z10,z5,z6])],[(0,[z7,z1,z2,z3,z5,z768]),(0,[z112,z1,z428,z3,z5,z6]),(0,[z37,z1,z2,z769,z5,z6]),(0,[z36,z1,z2,z3,z5,z739]),(0,[z7,z1,z80,z2,z77,z5])],[(0,[z20,z7,z1,z387,z3,z5]),(0,[z7,z1,z2,z3,z770,z6]),(0,[z101,z152,z2,z3,z5,z6])],[(0,[z7,z1,z2,z771,z5,z6]),(0,[z7,z772,z1,z2,z3,z6]),(0,[z7,z1,z2,z719,z247,z6]),(0,[z1,z2,z3,z5,z6,z739]),(0,[z1,z2,z3,z49,z86,z5])]],
   [[(0,[z7,z1,z2,z3,z5,z773]),(0,[z112,z1,z119,z3,z5,z6]),(0,[z7,z96,z229,z3,z5,z6]),(0,[z20,z7,z102,z1,z3,z6]),(0,[z7,z1,z2,z143,z5,z732])],[(0,[z221,z679,z2,z3,z5,z6]),(0,[z7,z774,z1,z2,z5,z6]),(0,[z7,z1,z727,z3,z5,z6]),(0,[z7,z1,z2,z775,z5,z6]),(0,[z36,z1,z2,z3,z247,z193]),(0,[z7,z776,z1,z3,z5,z6])],[(0,[z36,z479,z2,z3,z5,z193]),(0,[z7,z1,z2,z777,z5,z6]),(0,[z7,z1,z80,z297,z3,z5]),(0,[z7,z1,z2,z3,z132,z741])],[(0,[z7,z191,z74,z1,z2,z5]),(0,[z7,z1,z2,z3,z778,z6]),(0,[z7,z1,z2,z779,z5,z6]),(0,[z88,z7,z206,z2,z5,z6]),(0,[z12,z7,z1,z2,z77,z5]),(0,[z7,z1,z2,z780,z5,z6]),(0,[z64,z1,z3,z10,z5,z6]),(0,[z7,z781,z1,z2,z3,z6])],[(0,[z7,z1,z3,z5,z782,z6]),(0,[z37,z272,z1,z2,z5,z6])],[(0,[z7,z1,z783,z3,z5,z6]),(0,[z7,z784,z1,z3,z5,z6]),(0,[z7,z2,z3,z49,z166,z5])],[(0,[z7,z785,z1,z2,z3,z5]),(0,[z786,z7,z1,z2,z3,z6]),(0,[z1,z35,z2,z3,z5,z566]),(0,[z7,z206,z237,z1,z5,z6]),(0,[z7,z1,z10,z5,z6,z213]),(0,[z7,z787,z2,z3,z5,z6]),(0,[z7,z167,z1,z2,z422,z6])],[(0,[z7,z2,z3,z5,z788,z6]),(0,[z7,z1,z46,z2,z5,z163])]],
   [[],[(0,[z7,z1,z2,z24,z5,z448]),(0,[z12,z1,z2,z3,z5,z739]),(0,[z21,z7,z2,z3,z789,z6]),(0,[z7,z2,z3,z41,z789,z6])],[(0,[z7,z1,z2,z790,z5,z6]),(0,[z791,z1,z2,z3,z5,z6])],[(0,[z7,z2,z3,z5,z6,z792]),(0,[z7,z1,z217,z24,z5,z6]),(0,[z7,z1,z2,z3,z793,z6])],[(0,[z21,z7,z2,z3,z660,z6]),(0,[z20,z1,z35,z3,z5,z6]),(0,[z36,z1,z2,z3,z5,z292]),(0,[z7,z1,z3,z39,z5,z6]),(0,[z7,z1,z2,z3,z5,z794]),(0,[z7,z206,z2,z5,z567,z6])],[],[(0,[z7,z1,z795,z2,z5,z6]),(0,[z7,z1,z796,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z797]),(0,[z7,z52,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z798]),(0,[z7,z15,z2,z3,z5,z6]),(0,[z7,z96,z40,z398,z5,z6])],[(0,[z137,z1,z2,z94,z5,z6])]],
   [[(0,[z7,z325,z74,z1,z3,z5]),(0,[z7,z1,z799,z2,z3,z5]),(0,[z7,z167,z1,z2,z334,z6]),(0,[z7,z2,z3,z5,z800,z6]),(0,[z7,z113,z329,z3,z5,z6]),(0,[z801,z7,z1,z2,z3,z5]),(0,[z7,z1,z802,z2,z5,z6])],[(0,[z221,z290,z29,z2,z5,z6]),(0,[z7,z1,z803,z3,z5,z6]),(0,[z7,z1,z2,z3,z804,z6])],[(0,[z7,z1,z805,z2,z3,z5]),(0,[z7,z806,z1,z2,z5,z6]),(0,[z7,z1,z25,z3,z453,z6])],[(0,[z150,z7,z74,z1,z2,z3]),(0,[z7,z1,z807,z3,z5,z6])],[(0,[z7,z191,z1,z158,z2,z6]),(0,[z7,z1,z808,z3,z5,z6]),(0,[z809,z7,z2,z3,z5,z6]),(0,[z7,z1,z25,z356,z3,z6])],[(0,[z7,z290,z1,z2,z5,z6]),(0,[z21,z7,z139,z2,z3,z6]),(0,[z7,z384,z166,z10,z5,z6])],[(0,[z7,z122,z1,z2,z3,z134]),(0,[z7,z1,z2,z5,z732,z47])],[(0,[z335,z29,z2,z3,z5,z6]),(0,[z7,z810,z1,z2,z3,z6]),(0,[z1,z727,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z811,z6]),(0,[z7,z96,z40,z3,z5,z6]),(0,[z7,z152,z102,z2,z3,z6]),(0,[z7,z1,z297,z3,z5,z6])]],
   [[(0,[z7,z812,z2,z3,z5,z6]),(0,[z7,z1,z3,z397,z5,z566]),(0,[z7,z1,z117,z143,z10,z5]),(0,[z7,z1,z77,z5,z6,z45])],[(0,[z7,z114,z1,z2,z3,z6]),(0,[z7,z1,z2,z546,z422,z6]),(0,[z7,z813,z2,z3,z5,z6])],[(0,[z7,z1,z2,z753,z5,z6]),(0,[z7,z2,z3,z5,z737,z6]),(0,[z7,z1,z212,z10,z5,z6])],[(0,[z7,z1,z2,z3,z5,z814]),(0,[z7,z1,z815,z3,z5,z6]),(1,[z1,z2,z769,z5,z6]),(0,[z7,z1,z2,z170,z5,z6])],[(0,[z7,z122,z1,z2,z3,z132])],[(0,[z7,z1,z2,z816,z5,z6])],[(0,[z36,z112,z1,z13,z3,z5]),(0,[z1,z384,z86,z10,z5,z6]),(0,[z7,z817,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z818]),(0,[z101,z138,z1,z2,z5,z6]),(0,[z152,z2,z3,z86,z5,z6]),(0,[z7,z1,z2,z3,z49,z5]),(0,[z7,z1,z3,z61,z819,z6]),(0,[z820,z1,z2,z3,z5,z6]),(0,[z7,z1,z821,z3,z5,z6])]],
   [[(0,[z7,z140,z1,z3,z360,z6]),(1,[z7,z2,z3,z789,z6])],[(0,[z7,z325,z1,z158,z3,z6]),(0,[z7,z1,z2,z156,z5,z168]),(0,[z1,z2,z3,z5,z822,z6]),(0,[z7,z1,z2,z3,z823,z6]),(0,[z7,z1,z2,z3,z824,z5]),(0,[z7,z1,z3,z5,z825,z6])],[(0,[z7,z325,z290,z1,z5,z6]),(0,[z7,z1,z2,z5,z826,z6]),(0,[z7,z2,z3,z5,z827,z6]),(0,[z7,z1,z2,z3,z5,z828]),(0,[z7,z1,z9,z390,z5,z6]),(0,[z7,z140,z1,z3,z819,z6])],[(0,[z7,z1,z3,z829,z5,z6]),(0,[z7,z830,z1,z2,z3,z6]),(0,[z54,z7,z479,z2,z3,z5]),(0,[z7,z1,z277,z831,z5,z6]),(0,[z7,z1,z46,z244,z5,z47])],[(0,[z7,z1,z2,z3,z832,z6]),(0,[z7,z1,z13,z170,z5,z45]),(0,[z7,z1,z297,z5,z6,z47])],[(0,[z7,z1,z2,z3,z833,z6]),(0,[z7,z1,z834,z3,z5,z6]),(0,[z7,z835,z1,z2,z5,z6])],[(0,[z7,z290,z74,z1,z2,z5]),(0,[z7,z1,z3,z5,z6,z836]),(0,[z7,z1,z2,z3,z5,z837]),(0,[z1,z35,z727,z3,z5,z6]),(0,[z1,z35,z3,z5,z6,z542]),(0,[z7,z1,z2,z3,z838,z6]),(0,[z7,z1,z2,z3,z839,z6]),(0,[z7,z140,z1,z329,z3,z6]),(0,[z101,z1,z2,z177,z5,z6]),(0,[z7,z1,z46,z2,z5,z732])],[(0,[z7,z1,z2,z3,z5,z840]),(0,[z7,z1,z3,z5,z44,z532]),(0,[z7,z1,z841,z3,z5,z6])]],
   [[(0,[z1,z35,z3,z397,z5,z6]),(0,[z842,z7,z1,z2,z3,z5]),(0,[z7,z1,z3,z5,z6,z723])],[(0,[z7,z1,z2,z3,z5,z843]),(0,[z7,z844,z1,z2,z5,z6]),(0,[z54,z7,z114,z2,z3,z91]),(0,[z1,z2,z3,z5,z6,z845]),(0,[z131,z7,z2,z3,z6,z136])],[(0,[z7,z1,z3,z748,z5,z6]),(0,[z7,z1,z2,z846,z5,z6]),(0,[z7,z1,z2,z115,z185,z136])],[(0,[z112,z7,z152,z3,z5,z6]),(0,[z7,z1,z847,z3,z5,z6]),(0,[z7,z125,z2,z382,z5,z6]),(0,[z7,z848,z1,z2,z3,z5]),(0,[z7,z22,z2,z3,z41,z6]),(0,[z7,z1,z2,z143,z5,z351]),(0,[z7,z1,z2,z5,z6,z732])],[(0,[z7,z52,z237,z1,z3,z5]),(0,[z7,z1,z2,z5,z823,z6])],[(0,[z7,z849,z2,z3,z5,z6]),(0,[z7,z2,z733,z3,z5,z6]),(0,[z7,z125,z2,z166,z5,z6]),(0,[z7,z1,z2,z143,z77,z5])],[(0,[z7,z850,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z851]),(0,[z7,z1,z2,z852,z5,z6])],[(0,[z68,z1,z2,z3,z853,z6]),(0,[z7,z1,z2,z3,z854,z6]),(1,[z7,z2,z753,z5,z6]),(0,[z7,z1,z2,z3,z741,z136])]],
   [[(0,[z221,z28,z29,z3,z5,z6]),(0,[z7,z1,z855,z3,z5,z6]),(0,[z7,z167,z1,z80,z2,z5]),(0,[z7,z167,z1,z2,z72,z6])],[(0,[z221,z191,z29,z2,z5,z6]),(0,[z7,z1,z2,z3,z5,z856]),(0,[z18,z1,z2,z3,z4,z6]),(0,[z7,z1,z13,z297,z3,z5])],[(0,[z7,z1,z857,z2,z3,z5]),(0,[z7,z1,z2,z858,z5,z6]),(0,[z7,z1,z370,z2,z5,z6]),(0,[z7,z1,z2,z3,z5,z859])],[(0,[z112,z1,z387,z3,z5,z6]),(0,[z7,z1,z3,z5,z186,z6]),(0,[z7,z1,z2,z3,z5,z860]),(0,[z7,z1,z861,z2,z5,z6]),(0,[z64,z1,z117,z2,z3,z5])],[(0,[z7,z28,z1,z3,z5,z6]),(0,[z150,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z862,z5]),(0,[z7,z125,z2,z181,z5,z6])],[(0,[z7,z191,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z5,z863]),(0,[z7,z1,z2,z3,z5,z864]),(0,[z64,z1,z3,z5,z44,z6]),(0,[z7,z167,z1,z2,z257,z6])],[(0,[z112,z1,z76,z121,z5,z6]),(0,[z1,z2,z769,z3,z5,z6]),(0,[z7,z206,z1,z2,z275,z5]),(0,[z7,z113,z230,z3,z5,z6]),(0,[z7,z2,z3,z5,z196,z6]),(0,[z7,z1,z80,z2,z143,z5]),(1,[z7,z1,z3,z819,z6])],[(0,[z7,z290,z1,z158,z2,z6]),(0,[z7,z1,z25,z422,z61,z6]),(0,[z7,z1,z2,z865,z5,z6]),(1,[z7,z1,z3,z5,z723])]],
   [[(0,[z7,z1,z2,z866,z5,z6]),(0,[z7,z1,z867,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z868]),(0,[z101,z1,z2,z3,z49,z5])],[(0,[z7,z1,z13,z269,z3,z5])],[(0,[z7,z1,z3,z5,z869,z6]),(0,[z870,z7,z2,z3,z5,z6]),(0,[z7,z140,z3,z536,z16,z6])],[(0,[z7,z1,z871,z2,z3,z5]),(0,[z7,z1,z80,z2,z5,z47]),(0,[z131,z7,z122,z2,z3,z132])],[(0,[z7,z1,z2,z872,z5,z6]),(0,[z7,z1,z2,z94,z5,z6]),(0,[z7,z1,z873,z3,z5,z6]),(0,[z68,z1,z2,z3,z51,z6]),(0,[z7,z1,z2,z5,z6,z874]),(0,[z7,z1,z2,z875,z5,z6])],[(0,[z7,z876,z2,z3,z5,z6]),(0,[z7,z1,z2,z398,z5,z6]),(0,[z7,z2,z3,z5,z877,z6])],[(0,[z54,z7,z74,z2,z3,z5]),(0,[z7,z1,z878,z2,z3,z5]),(0,[z1,z2,z3,z5,z6,z352]),(0,[z20,z1,z727,z3,z5,z6]),(0,[z7,z879,z2,z3,z5,z6]),(0,[z7,z1,z880,z3,z5,z6])],[(0,[z7,z1,z2,z881,z5,z6]),(0,[z7,z1,z882,z3,z5,z6]),(0,[z36,z1,z2,z3,z5,z530]),(0,[z7,z113,z733,z3,z5,z6]),(0,[z7,z883,z1,z2,z3,z6]),(0,[z7,z1,z2,z5,z884,z6])]],
   [[(0,[z150,z7,z28,z1,z3,z6]),(0,[z7,z1,z2,z3,z5,z885]),(0,[z7,z733,z230,z3,z5,z6]),(0,[z54,z7,z2,z3,z91,z402]),(0,[z7,z2,z3,z5,z886,z6])],[(0,[z7,z191,z28,z1,z5,z6]),(0,[z7,z2,z195,z85,z5,z6])],[(0,[z7,z1,z2,z3,z5,z887]),(0,[z7,z2,z3,z5,z888,z6]),(0,[z36,z1,z277,z3,z5,z193])],[(0,[z7,z237,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z889,z6]),(0,[z7,z1,z890,z3,z5,z6]),(0,[z7,z844,z1,z2,z247,z6]),(0,[z7,z114,z2,z3,z6,z55])],[(0,[z7,z891,z2,z3,z5,z6]),(0,[z7,z1,z415,z10,z5,z6]),(0,[z7,z1,z2,z143,z443,z5])],[(0,[z137,z1,z2,z38,z5,z6]),(0,[z7,z1,z892,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z893,z5,z6]),(0,[z7,z894,z2,z3,z5,z6]),(0,[z7,z1,z748,z10,z5,z6])],[(0,[z7,z1,z2,z895,z5,z6]),(0,[z7,z1,z266,z10,z5,z6]),(0,[z68,z2,z3,z567,z51,z6]),(0,[z7,z896,z1,z2,z3,z5])]],
   [[(0,[z7,z1,z2,z3,z5,z897])],[(0,[z221,z757,z2,z3,z5,z6]),(0,[z7,z1,z121,z10,z5,z6]),(0,[z1,z727,z76,z3,z5,z6]),(0,[z7,z2,z3,z898,z5,z6]),(0,[z1,z2,z899,z3,z5,z6])],[(0,[z7,z1,z900,z3,z5,z6])],[(0,[z7,z1,z2,z3,z901,z6]),(0,[z7,z1,z2,z3,z5,z902])],[(0,[z221,z29,z2,z3,z5,z6]),(0,[z7,z111,z191,z1,z2,z5]),(0,[z903,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z904]),(0,[z7,z1,z2,z3,z49,z546]),(0,[z905,z1,z2,z3,z5,z6]),(0,[z7,z906,z1,z2,z3,z5]),(0,[z7,z1,z13,z3,z5,z723])],[(0,[z68,z679,z1,z2,z3,z6])],[(0,[z7,z907,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z908,z6]),(0,[z611,z1,z2,z79,z5,z6]),(0,[z7,z909,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z910,z6]),(0,[z7,z1,z117,z3,z612,z5]),(0,[z7,z1,z46,z2,z5,z47])],[(0,[z7,z1,z246,z24,z5,z6]),(0,[z7,z1,z13,z3,z5,z45])]],
   [[(0,[z112,z379,z1,z3,z5,z6]),(0,[z7,z911,z2,z3,z5,z6])],[],[(0,[z7,z1,z2,z3,z5,z912]),(0,[z7,z1,z2,z913,z5,z6]),(0,[z7,z914,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z446,z6]),(1,[z36,z1,z277,z3,z5]),(0,[z7,z1,z915,z3,z5,z6]),(0,[z7,z1,z2,z748,z5,z6]),(0,[z7,z167,z1,z2,z510,z6]),(0,[z7,z1,z2,z916,z5,z6])],[(0,[z7,z1,z217,z3,z5,z566]),(0,[z68,z1,z2,z381,z51,z6]),(0,[z1,z2,z3,z4,z853,z6]),(0,[z7,z152,z2,z3,z546,z6]),(0,[z7,z102,z2,z3,z166,z6]),(0,[z7,z1,z46,z2,z77,z5])],[(0,[z1,z2,z79,z769,z5,z6]),(0,[z917,z1,z2,z3,z5,z6]),(0,[z7,z167,z1,z297,z5,z6])],[(0,[z101,z1,z2,z94,z5,z6]),(0,[z112,z1,z76,z94,z5,z6]),(0,[z7,z3,z39,z5,z567,z6])],[(0,[z7,z918,z1,z2,z3,z5]),(0,[z7,z152,z384,z10,z5,z6]),(0,[z919,z1,z2,z3,z5,z6]),(0,[z7,z2,z3,z5,z920,z6])],[(0,[z757,z29,z2,z3,z5,z6]),(0,[z7,z921,z1,z2,z3,z6]),(0,[z150,z7,z290,z1,z2,z6]),(0,[z7,z1,z2,z5,z922,z6]),(0,[z112,z1,z411,z3,z5,z6]),(0,[z7,z923,z2,z3,z5,z6]),(0,[z7,z1,z2,z924,z5,z6]),(0,[z7,z1,z2,z5,z185,z6]),(0,[z925,z7,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z115,z741])]],
   [[(0,[z7,z926,z1,z2,z5,z6]),(0,[z7,z122,z1,z2,z3,z275]),(0,[z7,z1,z2,z423,z5,z6])],[(0,[z7,z1,z2,z3,z5,z927]),(0,[z7,z1,z2,z3,z5,z928]),(0,[z929,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z930,z6]),(0,[z7,z1,z2,z3,z931,z6]),(0,[z7,z237,z3,z5,z567,z6]),(0,[z7,z237,z1,z381,z5,z6]),(0,[z7,z1,z3,z39,z275,z5]),(0,[z7,z122,z1,z2,z3,z741])],[(0,[z7,z1,z2,z3,z932,z6]),(0,[z7,z96,z733,z3,z5,z6])],[(0,[z7,z1,z933,z2,z3,z5]),(0,[z88,z7,z52,z2,z3,z5]),(0,[z7,z934,z479,z2,z5,z6]),(0,[z21,z7,z589,z2,z3,z6])],[(0,[z112,z1,z79,z10,z5,z6]),(0,[z112,z7,z1,z80,z3,z5]),(0,[z7,z1,z584,z10,z5,z6]),(0,[z7,z138,z2,z195,z5,z6]),(0,[z7,z1,z435,z24,z5,z6]),(0,[z7,z1,z384,z546,z10,z6]),(0,[z7,z1,z935,z3,z5,z6])],[(0,[z150,z7,z2,z3,z6,z55]),(0,[z7,z1,z2,z5,z936,z6]),(0,[z36,z308,z2,z3,z5,z193]),(0,[z7,z96,z40,z85,z5,z6]),(0,[z7,z1,z25,z3,z819,z6])],[(0,[z101,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z5,z937,z6])]],
   [[(0,[z7,z1,z3,z938,z5,z6]),(0,[z7,z1,z2,z3,z247,z6]),(1,[z1,z2,z3,z5,z739]),(0,[z939,z1,z2,z3,z5,z6])],[(0,[z7,z479,z2,z3,z5,z6]),(0,[z1,z387,z35,z2,z3,z5]),(0,[z7,z934,z1,z2,z5,z6]),(0,[z7,z940,z2,z3,z5,z6]),(0,[z7,z941,z1,z2,z5,z6])],[(0,[z221,z325,z29,z3,z5,z6]),(0,[z1,z2,z769,z38,z5,z6])],[(0,[z54,z7,z2,z3,z5,z326]),(0,[z7,z138,z1,z80,z2,z5]),(0,[z7,z152,z80,z2,z3,z5])],[(0,[z7,z1,z2,z3,z5,z942]),(0,[z7,z943,z2,z3,z5,z6]),(0,[z7,z1,z2,z944,z5,z6])],[(0,[z7,z1,z2,z945,z5,z6]),(0,[z7,z1,z2,z3,z5,z946]),(0,[z7,z90,z2,z3,z5,z737])],[(0,[z7,z325,z1,z3,z5,z6]),(0,[z7,z113,z225,z230,z3,z6]),(0,[z1,z2,z3,z5,z6,z947])],[(0,[z7,z15,z25,z2,z3,z6]),(0,[z7,z1,z2,z948,z5,z6])]],
   [[(0,[z7,z74,z1,z158,z2,z3]),(0,[z101,z102,z1,z2,z3,z6]),(0,[z7,z949,z2,z3,z5,z6])],[(0,[z7,z1,z950,z3,z5,z6]),(0,[z951,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z732])],[(0,[z7,z1,z2,z3,z5,z952]),(0,[z7,z111,z1,z158,z2,z3]),(0,[z7,z2,z3,z5,z953,z6]),(0,[z12,z1,z2,z3,z5,z650]),(0,[z7,z125,z2,z85,z5,z6])],[(0,[z7,z1,z2,z3,z853,z6]),(0,[z88,z7,z3,z39,z5,z6]),(0,[z7,z1,z2,z954,z5,z6]),(0,[z7,z1,z117,z77,z5,z6])],[(0,[z7,z1,z955,z2,z5,z6]),(0,[z37,z1,z2,z79,z5,z566]),(0,[z7,z2,z381,z5,z567,z6]),(0,[z7,z1,z2,z225,z3,z6]),(0,[z7,z1,z2,z3,z5,z956])],[(0,[z7,z1,z2,z3,z957,z6]),(0,[z7,z1,z2,z3,z5,z958]),(0,[z37,z1,z79,z397,z5,z6]),(0,[z7,z479,z2,z3,z446,z6])],[(0,[z7,z1,z2,z3,z5,z959]),(0,[z7,z138,z2,z753,z5,z6])],[]],
   [[(0,[z7,z1,z2,z3,z960,z6]),(1,[z1,z727,z3,z5,z6]),(0,[z54,z7,z114,z2,z3,z6])],[(0,[z7,z1,z2,z5,z168,z599])],[(0,[z7,z1,z2,z961,z3,z5])],[(0,[z7,z1,z2,z5,z6,z962]),(0,[z7,z1,z3,z397,z5,z448]),(0,[z1,z963,z297,z3,z5,z6])],[(0,[z221,z74,z29,z2,z3,z5]),(0,[z112,z1,z75,z76,z3,z5]),(0,[z7,z1,z2,z964,z5,z6]),(0,[z7,z1,z965,z3,z5,z6])],[(0,[z112,z1,z269,z3,z5,z6]),(0,[z7,z1,z2,z966,z5,z6])],[(0,[z221,z111,z29,z2,z3,z5]),(0,[z7,z967,z2,z3,z5,z6])],[(0,[z131,z7,z2,z3,z5,z6])]],
   [[(0,[z7,z74,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z968,z6]),(0,[z7,z206,z1,z39,z5,z6]),(0,[z7,z1,z2,z969,z5,z6]),(1,[z7,z1,z2,z3,z741]),(0,[z131,z7,z122,z2,z3,z6])],[(0,[z7,z2,z3,z970,z5,z6]),(0,[z12,z97,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z971,z6]),(0,[z7,z102,z1,z2,z3,z49]),(0,[z7,z1,z972,z2,z3,z5])],[(0,[z7,z111,z1,z2,z3,z5]),(0,[z7,z2,z3,z789,z141,z6]),(0,[z7,z102,z1,z80,z2,z3])],[(0,[z7,z1,z9,z121,z5,z6]),(0,[z7,z2,z3,z275,z5,z567]),(0,[z7,z479,z2,z3,z247,z6]),(0,[z973,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z974,z5,z6]),(0,[z7,z1,z2,z975,z5,z6]),(0,[z7,z1,z976,z3,z5,z6]),(0,[z7,z977,z2,z3,z5,z6])],[],[(0,[z7,z1,z3,z5,z978,z6]),(0,[z979,z1,z2,z3,z5,z6])],[(0,[z137,z1,z2,z769,z5,z6]),(0,[z7,z8,z1,z2,z3,z6]),(0,[z1,z2,z3,z980,z5,z6]),(0,[z7,z1,z981,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z982]),(0,[z7,z983,z1,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z984]),(0,[z7,z985,z1,z2,z5,z6]),(0,[z7,z986,z2,z3,z5,z6]),(0,[z7,z1,z2,z71,z177,z6])],[(0,[z20,z7,z152,z3,z5,z6]),(0,[z7,z22,z2,z3,z618,z6]),(0,[z7,z1,z80,z2,z3,z5]),(0,[z7,z1,z541,z2,z5,z6])],[(0,[z7,z1,z3,z61,z105,z6]),(0,[z0,z1,z466,z2,z3,z6]),(0,[z7,z987,z1,z2,z3,z5]),(0,[z1,z2,z3,z988,z5,z6])],[(0,[z7,z1,z2,z3,z5,z989])],[(0,[z37,z1,z2,z79,z5,z448]),(0,[z7,z167,z1,z2,z546,z6])],[(0,[z7,z1,z2,z990,z5,z6]),(0,[z112,z1,z2,z3,z5,z566]),(0,[z7,z1,z2,z831,z5,z6])],[(0,[z7,z111,z28,z1,z3,z5]),(0,[z37,z1,z217,z79,z5,z6]),(0,[z102,z1,z2,z3,z86,z6])],[(0,[z221,z150,z29,z2,z3,z6]),(0,[z7,z1,z2,z991,z5,z6]),(0,[z7,z138,z1,z297,z5,z6]),(0,[z7,z2,z3,z5,z6,z992])]],
   [[(0,[z112,z1,z3,z86,z5,z6]),(0,[z7,z52,z2,z3,z5,z567]),(0,[z7,z2,z753,z181,z5,z6]),(0,[z7,z2,z3,z5,z789,z6]),(0,[z7,z1,z451,z10,z5,z6])],[(0,[z7,z138,z534,z2,z5,z6]),(0,[z993,z7,z1,z2,z5,z6]),(0,[z7,z994,z2,z3,z5,z6])],[(0,[z20,z7,z1,z77,z5,z6]),(0,[z7,z1,z2,z5,z995,z6]),(0,[z7,z1,z2,z3,z5,z741])],[(0,[z7,z2,z3,z5,z567,z6]),(0,[z101,z1,z2,z38,z5,z6]),(0,[z7,z1,z996,z3,z5,z6]),(0,[z7,z1,z2,z3,z997,z6]),(0,[z7,z1,z2,z3,z998,z6]),(0,[z7,z1,z244,z3,z5,z6]),(0,[z7,z999,z2,z3,z5,z6])],[(0,[z7,z1,z1000,z3,z5,z6]),(0,[z68,z88,z7,z2,z3,z6]),(0,[z362,z1,z2,z3,z51,z6]),(0,[z7,z2,z3,z753,z5,z6]),(0,[z7,z125,z594,z2,z5,z6]),(0,[z7,z1,z2,z5,z295,z6]),(0,[z7,z1,z46,z297,z5,z47])],[(0,[z7,z1,z2,z1001,z5,z6]),(0,[z221,z150,z7,z2,z3,z6]),(0,[z7,z1,z2,z3,z1002,z6]),(0,[z7,z1,z2,z85,z5,z6]),(0,[z7,z1003,z1,z2,z3,z6]),(0,[z64,z1,z9,z3,z5,z6]),(0,[z7,z1,z2,z3,z819,z6]),(0,[z7,z122,z2,z3,z132,z196])],[(0,[z7,z52,z1,z2,z381,z5]),(0,[z7,z138,z2,z5,z87,z6]),(0,[z21,z7,z665,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z737]),(0,[z7,z1,z2,z3,z5,z723])],[(0,[z7,z1,z2,z3,z1004,z6]),(0,[z7,z1,z217,z121,z5,z6]),(0,[z7,z1,z39,z381,z5,z6]),(0,[z7,z113,z8,z230,z3,z6]),(0,[z21,z7,z2,z3,z6,z187])]],
   [[(0,[z7,z113,z434,z3,z5,z6])],[(0,[z7,z1,z3,z5,z1005,z6]),(0,[z7,z1,z2,z1006,z5,z6]),(0,[z7,z237,z1,z3,z275,z5]),(0,[z36,z1,z3,z5,z186,z193]),(0,[z7,z1007,z2,z3,z5,z6])],[(0,[z137,z353,z1,z2,z5,z6]),(0,[z7,z1008,z1,z2,z5,z6]),(0,[z7,z22,z2,z3,z789,z6]),(0,[z7,z102,z1,z2,z3,z6]),(0,[z7,z1,z80,z2,z177,z5])],[(0,[z7,z1,z2,z3,z115,z247]),(0,[z7,z1,z733,z3,z5,z6]),(0,[z2,z3,z166,z86,z5,z6])],[(0,[z7,z1,z2,z3,z275,z5]),(0,[z7,z22,z472,z2,z3,z6]),(0,[z1009,z1,z2,z3,z5,z6]),(0,[z7,z1,z3,z5,z44,z723]),(0,[z7,z1,z2,z3,z115,z136])],[(0,[z7,z1,z2,z3,z1010,z6]),(0,[z7,z1,z2,z3,z5,z1011]),(0,[z54,z7,z704,z2,z3,z5]),(0,[z7,z1,z2,z177,z516,z6])],[(0,[z7,z122,z1,z2,z3,z247]),(0,[z7,z1,z2,z1012,z5,z6]),(0,[z7,z1,z13,z77,z5,z45])],[(0,[z7,z1,z1013,z2,z3,z6]),(0,[z7,z1,z3,z1014,z5,z6]),(0,[z7,z1,z2,z743,z5,z6]),(0,[z7,z1,z117,z3,z5,z330]),(0,[z7,z2,z1015,z3,z5,z6])]],
   [[(0,[z7,z90,z370,z2,z5,z55])],[(0,[z150,z54,z7,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z1016]),(0,[z101,z1,z2,z79,z5,z6]),(0,[z7,z1,z2,z3,z5,z1017]),(0,[z64,z1,z13,z2,z3,z5])],[(0,[z88,z7,z2,z3,z6,z136]),(0,[z7,z2,z3,z5,z1018,z6]),(0,[z7,z1,z2,z3,z1019,z6]),(0,[z101,z1,z80,z2,z3,z5]),(0,[z7,z1,z2,z71,z823,z6])],[(0,[z7,z1,z3,z5,z1020,z6]),(0,[z7,z1,z2,z1021,z5,z6]),(0,[z68,z206,z1,z2,z51,z6]),(0,[z7,z90,z479,z2,z3,z5]),(0,[z7,z1022,z2,z3,z5,z6])],[(0,[z7,z1,z1023,z3,z5,z6]),(0,[z36,z1,z277,z2,z3,z5]),(0,[z7,z1,z2,z5,z1024,z6]),(0,[z7,z1,z2,z3,z402,z6]),(0,[z1,z13,z3,z5,z352,z45])],[(0,[z7,z111,z290,z1,z2,z5]),(0,[z7,z1,z2,z3,z1025,z6]),(0,[z21,z7,z2,z3,z234,z6]),(0,[z7,z1,z2,z5,z168,z732])],[(0,[z7,z1,z2,z1026,z3,z6]),(0,[z7,z1,z2,z3,z5,z566]),(0,[z68,z1,z2,z3,z275,z51])],[(0,[z150,z7,z325,z1,z3,z6]),(0,[z7,z1027,z2,z3,z5,z6]),(0,[z7,z1,z2,z1028,z5,z6]),(0,[z433,z21,z7,z2,z3,z6])]],
   [[(0,[z7,z191,z325,z1,z5,z6]),(0,[z7,z1,z2,z381,z5,z6]),(0,[z1,z2,z3,z853,z51,z6]),(0,[z7,z1029,z2,z3,z5,z6])],[(0,[z7,z1,z2,z1030,z5,z6]),(0,[z7,z52,z206,z1,z2,z5]),(0,[z54,z7,z2,z3,z5,z91])],[(0,[z112,z1,z76,z3,z5,z6]),(0,[z7,z2,z1031,z3,z5,z6]),(0,[z1,z3,z86,z397,z5,z6]),(0,[z1032,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z823,z6]),(0,[z1,z963,z2,z3,z5,z6])],[(0,[z7,z1,z3,z5,z6,z1033]),(0,[z21,z7,z361,z2,z3,z6]),(0,[z7,z1,z1034,z2,z5,z6]),(1,[z7,z2,z3,z5,z737])],[(0,[z7,z1035,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1036]),(0,[z7,z1,z2,z1037,z5,z6]),(0,[z1038,z1,z2,z3,z5,z6]),(0,[z7,z138,z2,z166,z5,z6]),(0,[z7,z1,z653,z10,z5,z6]),(0,[z7,z1,z2,z1039,z5,z6])],[(0,[z88,z7,z2,z3,z5,z6]),(0,[z54,z7,z2,z3,z5,z134]),(0,[z7,z102,z1,z384,z10,z6]),(0,[z7,z1,z2,z177,z823,z6])],[(0,[z7,z1040,z2,z3,z5,z6]),(0,[z1,z277,z3,z5,z67,z6]),(0,[z21,z7,z299,z2,z3,z6])],[(0,[z7,z1,z2,z3,z5,z1041]),(0,[z112,z1,z3,z397,z5,z6]),(0,[z7,z1042,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1043]),(0,[z7,z1,z384,z49,z10,z5]),(0,[z7,z1,z2,z546,z177,z6])]],
   [[(0,[z112,z7,z1,z387,z3,z5]),(0,[z7,z1,z2,z3,z5,z1044]),(0,[z101,z125,z1,z2,z5,z6]),(0,[z7,z1,z3,z1045,z5,z6])],[(0,[z7,z1,z2,z3,z5,z1046]),(0,[z7,z2,z3,z5,z737,z55])],[(0,[z7,z1,z2,z1047,z5,z6]),(0,[z112,z1,z3,z5,z405,z6]),(0,[z112,z7,z102,z1,z3,z6]),(0,[z7,z1,z2,z3,z5,z1048]),(0,[z7,z122,z1,z2,z3,z241])],[(0,[z7,z1,z1049,z3,z5,z6]),(0,[z20,z1,z3,z175,z5,z6])],[(0,[z7,z1,z2,z769,z5,z6]),(0,[z7,z90,z2,z3,z5,z55]),(0,[z7,z1,z3,z1050,z5,z6])],[(0,[z7,z1,z2,z3,z1051,z6]),(0,[z7,z1052,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z275,z247])],[(0,[z7,z1,z2,z3,z5,z1053]),(0,[z7,z1,z217,z3,z5,z448]),(0,[z7,z1,z2,z3,z275,z136]),(0,[z7,z1,z80,z2,z3,z546]),(0,[z7,z167,z1,z2,z823,z6]),(0,[z7,z1,z297,z143,z5,z6])],[(0,[z7,z1,z1054,z3,z5,z6]),(0,[z7,z1,z2,z5,z1055,z6]),(0,[z7,z1,z2,z3,z1056,z6]),(0,[z7,z2,z3,z5,z91,z737]),(0,[z7,z140,z1,z3,z16,z6])]],
   [[(0,[z7,z1,z1057,z2,z5,z6]),(0,[z7,z1058,z2,z3,z5,z6]),(0,[z7,z1,z2,z422,z5,z6])],[(0,[z7,z40,z3,z5,z278,z6])],[(0,[z7,z1059,z1,z3,z5,z6]),(0,[z112,z1,z387,z76,z3,z5]),(0,[z7,z1,z2,z10,z5,z448]),(0,[z21,z7,z692,z2,z3,z6]),(0,[z7,z1,z354,z24,z5,z6])],[(0,[z1060,z7,z2,z3,z5,z6]),(0,[z7,z1,z3,z5,z819,z6])],[(0,[z7,z1,z217,z10,z5,z6]),(0,[z1061,z7,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z546,z6]),(0,[z7,z1,z2,z823,z72,z6])],[(0,[z7,z22,z2,z116,z3,z6]),(0,[z1,z2,z3,z546,z86,z6]),(0,[z7,z1,z2,z143,z5,z168])],[(0,[z7,z1,z2,z3,z1062,z6]),(0,[z7,z74,z479,z2,z3,z5]),(0,[z112,z480,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1063]),(0,[z7,z1,z2,z3,z1064,z6])],[(0,[z12,z1,z2,z3,z5,z67]),(0,[z7,z113,z53,z3,z5,z6]),(0,[z7,z1,z384,z10,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z1065,z6]),(0,[z7,z1066,z2,z3,z5,z6])],[],[(0,[z7,z1,z75,z2,z3,z5]),(0,[z7,z2,z3,z5,z1067,z6])],[(0,[z7,z1,z1068,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z1069]),(0,[z7,z2,z3,z546,z166,z6])],[(0,[z7,z1,z2,z3,z5,z1070]),(0,[z88,z7,z2,z381,z5,z6]),(0,[z7,z1,z2,z3,z1071,z6]),(0,[z7,z1,z2,z1072,z5,z6])],[(0,[z7,z308,z2,z3,z5,z6]),(0,[z1073,z1,z2,z3,z5,z6]),(0,[z7,z1,z1074,z2,z3,z6])],[(0,[z7,z1,z2,z3,z5,z1075]),(0,[z7,z1,z13,z3,z5,z292]),(0,[z21,z7,z2,z3,z316,z6]),(0,[z7,z2,z3,z5,z536,z6]),(0,[z7,z152,z2,z3,z49,z5])],[(0,[z7,z1,z2,z177,z133,z6]),(0,[z68,z1,z3,z39,z51,z6])]],
   [[(0,[z7,z1,z3,z397,z5,z6]),(0,[z20,z261,z1,z3,z5,z6]),(0,[z36,z7,z1,z277,z3,z5]),(0,[z1,z2,z3,z5,z6,z1076])],[(0,[z7,z1,z3,z819,z16,z6])],[(0,[z7,z1,z2,z3,z1077,z6]),(0,[z7,z1,z2,z1078,z5,z6]),(0,[z7,z1,z2,z3,z5,z1079]),(0,[z1,z2,z3,z5,z853,z6]),(0,[z7,z2,z3,z166,z5,z6]),(0,[z7,z2,z3,z5,z1080,z6])],[(0,[z150,z7,z191,z1,z2,z6]),(0,[z7,z1,z2,z3,z1081,z6]),(0,[z7,z1,z2,z3,z1082,z6]),(0,[z7,z1083,z1,z2,z3,z5]),(0,[z747,z1,z297,z3,z5,z6])],[(0,[z7,z1,z1084,z3,z5,z6]),(0,[z7,z1,z2,z3,z1085,z6]),(0,[z7,z1086,z1,z2,z3,z6]),(0,[z7,z1,z2,z1087,z5,z6])],[(0,[z7,z1,z2,z3,z5,z1088]),(0,[z1089,z7,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1090,z6])],[],[(0,[z7,z74,z2,z3,z5,z55]),(0,[z7,z1,z2,z3,z1091,z6]),(1,[z112,z1,z387,z3,z5]),(0,[z7,z1,z384,z748,z5,z6])]],
   [[(0,[z7,z1,z2,z5,z1092,z6]),(0,[z7,z1,z2,z3,z5,z1093]),(0,[z7,z1,z2,z373,z5,z47]),(0,[z7,z1,z1094,z3,z5,z6]),(0,[z7,z1,z2,z3,z789,z6]),(0,[z7,z1,z3,z5,z1095,z6])],[(0,[z7,z1096,z2,z3,z5,z6]),(0,[z7,z1,z2,z1097,z5,z6]),(0,[z7,z1,z1098,z2,z5,z6]),(0,[z7,z308,z2,z3,z446,z6]),(0,[z1,z2,z3,z5,z739,z193]),(0,[z7,z1099,z1,z2,z3,z5])],[(0,[z7,z1,z3,z5,z1100,z6]),(0,[z12,z377,z1,z2,z3,z5])],[(0,[z7,z1,z2,z3,z1101,z6]),(0,[z0,z1,z2,z3,z853,z6]),(0,[z7,z1,z24,z748,z5,z6]),(0,[z7,z1102,z2,z3,z5,z6]),(0,[z7,z1,z117,z297,z3,z5])],[(0,[z12,z7,z1,z277,z3,z5]),(0,[z7,z1,z80,z117,z3,z5])],[(0,[z7,z125,z1,z297,z5,z6]),(0,[z101,z1,z2,z3,z546,z6]),(0,[z7,z1,z25,z3,z61,z6])],[(0,[z7,z1,z2,z1103,z5,z6]),(0,[z36,z1,z428,z2,z3,z5]),(0,[z7,z2,z166,z85,z5,z6]),(0,[z7,z2,z195,z753,z5,z6])],[(0,[z7,z1,z2,z1104,z5,z6]),(0,[z7,z1,z46,z2,z5,z656]),(0,[z7,z2,z3,z5,z490,z55]),(0,[z7,z1,z2,z1105,z5,z6]),(0,[z7,z1,z541,z2,z115,z136])]],
   [[(0,[z7,z1,z2,z1106,z5,z6]),(0,[z7,z1008,z479,z2,z5,z6]),(0,[z101,z1,z384,z10,z5,z6]),(0,[z7,z1,z2,z77,z5,z6]),(0,[z1,z2,z3,z5,z1107,z6])],[(0,[z150,z7,z111,z1,z2,z3]),(0,[z37,z1,z2,z79,z5,z6]),(0,[z7,z1,z1108,z3,z5,z6]),(0,[z36,z1,z2,z3,z501,z5]),(0,[z7,z1,z1109,z2,z5,z6])],[(0,[z1,z757,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1110,z6]),(0,[z21,z511,z7,z2,z3,z6]),(0,[z1,z2,z3,z86,z5,z6]),(0,[z7,z1,z2,z1111,z5,z6]),(0,[z7,z1112,z2,z3,z5,z6]),(0,[z7,z1113,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z1114,z5]),(0,[z7,z2,z3,z41,z524,z6])],[(0,[z7,z1,z1115,z3,z5,z6]),(0,[z7,z1,z1116,z3,z5,z6])],[(0,[z7,z1,z2,z3,z1117,z5]),(0,[z7,z1,z2,z3,z1118,z6]),(0,[z7,z1119,z1,z2,z3,z6])],[(0,[z7,z1,z1120,z2,z3,z5]),(0,[z68,z52,z1,z2,z3,z51]),(0,[z7,z1,z3,z1121,z5,z6])],[(0,[z7,z1,z2,z3,z5,z1122]),(0,[z7,z1,z2,z3,z5,z1123]),(0,[z7,z1,z2,z3,z1124,z6])],[(0,[z7,z1125,z1,z2,z3,z6]),(0,[z1,z2,z3,z5,z67,z365]),(0,[z7,z1126,z2,z3,z5,z6]),(0,[z7,z308,z2,z3,z247,z6]),(0,[z7,z1,z117,z372,z3,z5]),(0,[z7,z1,z80,z384,z10,z5])]],
   [[(0,[z221,z158,z29,z2,z3,z6]),(0,[z7,z1,z1127,z3,z5,z6]),(0,[z7,z125,z2,z586,z5,z6])],[(0,[z7,z1,z2,z3,z5,z1128]),(0,[z7,z1,z2,z1129,z5,z6]),(0,[z1130,z7,z1,z2,z3,z6]),(0,[z1131,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z121,z5,z6]),(1,[z1,z2,z3,z853,z6])],[(0,[z1132,z1,z2,z3,z5,z6]),(0,[z1133,z1,z2,z3,z5,z6]),(0,[z101,z2,z3,z166,z5,z6]),(0,[z7,z15,z140,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z6])],[(0,[z7,z113,z8,z2,z3,z6]),(0,[z7,z1,z80,z3,z5,z45])],[(0,[z7,z28,z74,z1,z3,z5]),(0,[z7,z1,z2,z1134,z5,z6]),(0,[z20,z1,z3,z86,z5,z6]),(0,[z1135,z1,z2,z3,z5,z6]),(0,[z7,z1,z117,z3,z5,z44]),(0,[z64,z7,z1,z13,z3,z5]),(0,[z7,z1,z3,z5,z723,z45]),(0,[z7,z2,z3,z5,z1136,z6]),(0,[z7,z1,z297,z177,z5,z6])],[(0,[z112,z1,z387,z2,z3,z5]),(0,[z137,z624,z1,z2,z5,z6]),(0,[z7,z1,z2,z1137,z5,z6]),(0,[z7,z167,z1,z2,z200,z6]),(0,[z7,z1,z25,z423,z61,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 543) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 543).take 547) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1090).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1097)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [543, 547, 7] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 125).take 131).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [125, 131] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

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

end PEqualNP.Outside.L_meta_82255

theorem PEqualNP.Outside.L_meta_82255 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82255.solve