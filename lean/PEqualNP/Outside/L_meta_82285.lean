import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82285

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
  Nat.testBit (3939035328 * 2 ^ 32 + 3934781440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0489c3877e20d6da#64 ++ 0x40913870efc41adb#64 ++ 0xbb9fc78ffe21fffe#64 ++ 0xf773f8f1ffc43fff#64 : BitVec 256),
   (0x80241db0b6ee3169#64 ++ 0x100483b616ddc62d#64 ++ 0xede47ff0fffe31ff#64 ++ 0x5dbc8ffe1fffc63f#64 : BitVec 256),
   (0x505868db0b77c1c0#64 ++ 0xca0b0d1b616ef838#64 ++ 0xdef878ff0fffc1c3#64 ++ 0x9bdf0f1fe1fff838#64 : BitVec 256),
   (0xc27680fdd03b7a00#64 ++ 0x384ed01fba076f40#64 ++ 0x13ff80fff03ffe03#64 ++ 0xe27ff01ffe07ffc0#64 : BitVec 256),
   (0x31ff7e00001dadb0#64 ++ 0x063fefc00003b5b6#64 ++ 0xe3ffff00003fffff#64 ++ 0xfc7fffe00007ffff#64 : BitVec 256),
   (0x0ffff76eed800000#64 ++ 0x01fffeedddb00000#64 ++ 0xfcffffffffc00003#64 ++ 0xff9ffffffff80000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [9, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000000811220524a 0x4000001022440a49 0x0000000000000000 0x0000000000000000

def z1 : W := mkw 0x0489c3877e20d6da 0x40913870efc41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z2 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z3 : W := mkw 0x31ff7e00001dadb0 0x063fefc00003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z4 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z5 : W := mkw 0x80241db0b6ee3169 0x100483b616ddc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z6 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z7 : W := mkw 0xf376bcfdd03f7b20 0x3e6ed79fba07ef64 0x53ffb8fff03ffe03 0xea7ff71ffe07ffc0

def z8 : W := mkw 0xd276a8fdd17f7b00 0xba4ed51fba2fef60 0x57ffb8fff1fffe03 0xeafff71ffe3fffc0

def z9 : W := mkw 0x0058604a09000000 0x000b0c0941200000 0xdcf878ff0fc00003 0x9b9f0f1fe1f80000

def z10 : W := mkw 0x31ff7e4a091dadb0 0x063fefc94123b5b6 0xffffffff0fffffff 0xffffffffe1ffffff

def z11 : W := mkw 0xf3fffeffdb7ffff0 0xfe7fffdffb6ffffe 0xffffffffffffffff 0xffffffffffffffff

def z12 : W := mkw 0x71d97edb0b77c5f0 0xce3b2fdb616ef8be 0xfef87fff0fffc1ff 0x9fdf0fffe1fff83f

def z13 : W := mkw 0x25afd7877e28fefa 0x44b5faf0efc51fdf 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z14 : W := mkw 0xd27ee0ffd93bfa80 0xfa4fdc1ffb277f50 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z15 : W := mkw 0x31af7e00000cadb0 0x0635efc0000195b6 0xe107ff0000003ffc 0x7c20ffe0000007ff

def z16 : W := mkw 0x000000811220d6da 0x4000001022441adb 0x030000000021fffc 0x0060000000043fff

def z17 : W := mkw 0x0ffff7efffa0d6da 0x41fffefdfff41adb 0xffffffffffe1ffff 0xfffffffffffc3fff

def z18 : W := mkw 0x505868db1b77d7da 0xca0b0d1b636efafb 0xdff878ff0fffffff 0x9bff0f1fe1ffffff

def z19 : W := mkw 0x31003c0000040120 0x0620078000008024 0x4000380000000000 0x0800070000000000

def z20 : W := mkw 0x04895f022ec485fb 0x40912be045d890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z21 : W := mkw 0x0276806cc0000000 0x004ed00d98000000 0x10ff80fff0000003 0xe21ff01ffe000000

def z22 : W := mkw 0xcffff7fffdbb7a00 0x39fffeffffb76f40 0xfffffffffffffe03 0xffffffffffffffc0

def z23 : W := mkw 0x0fdbe24e49000000 0x01fb7c49c9200000 0xdcfbf8ff0fc00003 0xbb9f7f1fe1f80000

def z24 : W := mkw 0x46dbc3cf7e31deda 0x68db7879efc63bdb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z25 : W := mkw 0x0ffff76eed992800 0x01fffeedddb32500 0xfffffffffffffe03 0xffffffffffffffc0

def z26 : W := mkw 0xc689c3fffe22d6da 0x78d1387fffc45adb 0xbb9fc7fffe21fffe 0xf773f8ffffc43fff

def z27 : W := mkw 0x31db6a0000158d90 0x063b6d400002b1b2 0xc2fbf800003fcfc3 0xb85f7f000007f9f8

def z28 : W := mkw 0x425280dd40334a00 0x284a501ba8066940 0x12fb80ff003fce03 0xa25f701fe007f9c0

def z29 : W := mkw 0x8276806cd0083a00 0x304ed00d9a010740 0x11ff80fff0003e03 0xe23ff01ffe0007c0

def z30 : W := mkw 0x0fdbe24e49000000 0x01fb7c49c9200000 0x101b800f00000000 0xa2037001e0000000

def z31 : W := mkw 0x31db620000118c90 0x063b6c4000023192 0x021b80000001ce00 0xa0437000000039c0

def z32 : W := mkw 0x0276956ce4800000 0x004ed2ad9c900000 0xfcffffffffc00003 0xff9ffffffff80000

def z33 : W := mkw 0xc2769dfdf6ff7b69 0x384ed3bfbedfef6d 0xffffffffffffffff 0xffffffffffffffff

def z34 : W := mkw 0x31ad7e00000ca5b0 0x0635afc0000194b6 0xe1e47f00003e31ff 0x5c3c8fe00007c63f

def z35 : W := mkw 0x30000800001d2920 0x060001000003a524 0x00000000001e0000 0x000000000003c000

def z36 : W := mkw 0x0d89f7066d800000 0x01b13ee0cdb00000 0xfc9fff8fffc00002 0xff93fff1fff80000

def z37 : W := mkw 0x3d897f022d8485b0 0x07b12fe045b090b6 0xec007f000fc001fc 0x1d800fe001f8003f

def z38 : W := mkw 0x31ff7e00000485b0 0x063fefc0000090b6 0xe0ffff00000001ff 0xfc1fffe00000003f

def z39 : W := mkw 0x21a7160000082c30 0x0434e2c000010586 0x2107870000003e3c 0x6420f0e0000007c7

def z40 : W := mkw 0x0000808550205200 0x00001010aa040a40 0x139f808ff021fe02 0xe273f011fe043fc0

def z41 : W := mkw 0x80241c3080ce2121 0x100483861019c424 0x4460387001de0001 0x088c070e003bc000

def z42 : W := mkw 0x0fa79724e4800000 0x01f4f2e49c900000 0x20078700f0000000 0x6400f0e01e000000

def z43 : W := mkw 0x405000d900334000 0x080a001b20066800 0x12f800ff003fc003 0x825f001fe007f800

def z44 : W := mkw 0x500008910277c1c0 0xca000112204ef838 0x02000000003fc1c0 0x004000000007f838

def z45 : W := mkw 0xc0000091103b7a00 0x3800001222076f40 0x03000000003ffe00 0x006000000007ffc0

def z46 : W := mkw 0xc02400b1903b7a00 0x3804801632076f40 0x03e400f0f03ffe03 0x407c801e1e07ffc0

def z47 : W := mkw 0x4fdbe24f49114a00 0x29fb7c49e9222940 0x121b800f0001ce00 0xa2437001e00039c0

def z48 : W := mkw 0xb1ad7fb0b6eeb5f9 0x1635aff616ddd6bf 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z49 : W := mkw 0x0076808550397a00 0x000ed010aa072f40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z50 : W := mkw 0xf3fffffdf6fffff9 0x3e7fffffbedfffff 0xffffffffffffffff 0xffffffffffffffff

def z51 : W := mkw 0x505028d803770140 0x8a0a051b006ee028 0xcce078f00ffe01c3 0x199c0f1e01ffc038

def z52 : W := mkw 0x400000db0b624040 0xc800001b616c4808 0x1c0000ff0fc00000 0x0380001fe1f80000

def z53 : W := mkw 0x800000b090221000 0x1000001612044200 0x000000f0f0000000 0x0000001e1e000000

def z54 : W := mkw 0x0481830464000000 0x009030608c800000 0x20078700f0000000 0x6400f0e01e000000

def z55 : W := mkw 0xf7fffffffe3ffffa 0x7effffffffc7ffff 0xfbfffffffe3fffff 0xff7fffffffc7ffff

def z56 : W := mkw 0x21af56000008acb0 0x0435eac000011596 0xa39fc7000021fffe 0xf473f8e000043fff

def z57 : W := mkw 0x0089c2855020d690 0x00113850aa041ad2 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z58 : W := mkw 0x0489c3077c00d69a 0x40913860ef801ad3 0x331f870ff001fe3c 0xe663f0e1fe003fc7

def z59 : W := mkw 0xc0741df9b6ff7169 0x180e83bf36dfee2d 0xfffc7ffffffff1ff 0xdfff8ffffffffe3f

def z60 : W := mkw 0x0489c3066c000000 0x00913860cd800000 0xb89fc78ffe000002 0xf713f8f1ffc00000

def z61 : W := mkw 0x31f73e00001d2d30 0x063ee7c00003a5a6 0x6167bf00001e3e3d 0x6c2cf7e00003c7c7

def z62 : W := mkw 0x0000018036201048 0x0000003006c40209 0xa9844780fe2031fe 0x553088f01fc4063f

def z63 : W := mkw 0x84addfb7feeef7fb 0x5095bbf6ffdddeff 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0x06ffc36eec000000 0x00dff86ddd800000 0xb8ffc7fffe000003 0xf71ff8ffffc00000

def z65 : W := mkw 0x00ff42000019ac90 0x001fe84000033592 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z66 : W := mkw 0xc6ffc3fffe3bfeda 0x78dff87fffc77fdb 0xbbffc7fffe3fffff 0xf77ff8ffffc7ffff

def z67 : W := mkw 0x00241520a4800000 0x000482a414900000 0xece47ff0ffc00003 0x5d9c8ffe1ff80000

def z68 : W := mkw 0x3fffff6eed9dadb0 0x07ffffedddb3b5b6 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x000000020b400040 0xc000000041680008 0x0c0000000fc00000 0x0180000001f80000

def z70 : W := mkw 0x0008400000008080 0x0001080000001010 0x829840000021c1c2 0x9053080000043838

def z71 : W := mkw 0xc27600f8903b3800 0x384ec01f12076700 0x01e400f0f03e3003 0x403c801e1e07c600

def z72 : W := mkw 0x3489cb877e3dfffa 0x46913970efc7bfff 0xbb9fc78ffe3ffffe 0xf773f8f1ffc7ffff

def z73 : W := mkw 0x0fdbe3cf7f20d6da 0x41fb7c79efe41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z74 : W := mkw 0x0e24956eed800000 0x01c492adddb00000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z75 : W := mkw 0x0000089002660140 0x00000112004cc028 0xcce078f00ffe01c3 0x199c0f1e01ffc038

def z76 : W := mkw 0x80241520b4883029 0x100482a416910605 0x21040700f000303c 0x442080e01e000607

def z77 : W := mkw 0x00001d0026c40169 0x000003a004d8802d 0xec007f000fc001fc 0x1d800fe001f8003f

def z78 : W := mkw 0x4252804d40114a00 0x284a5009a8022940 0x121b800f0001ce00 0xa2437001e00039c0

def z79 : W := mkw 0x027680edd0205200 0x004ed01dba040a40 0x13ff80fff021fe03 0xe27ff01ffe043fc0

def z80 : W := mkw 0x800001b0b6e21049 0x1000003616dc4209 0xad8447f0ffe031fe 0x55b088fe1ffc063f

def z81 : W := mkw 0x80000891126ef7fb 0x50000112224ddeff 0x03000000003ffffc 0x006000000007ffff

def z82 : W := mkw 0x84ad5fb2beeeb5fb 0x5095abf657ddd6bf 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z83 : W := mkw 0x0e00816eed800000 0x01c0102dddb00000 0x1c0000ffffc00000 0x0380001ffff80000

def z84 : W := mkw 0x80000890126e3169 0x10000112024dc62d 0x01000000003e31fc 0x002000000007c63f

def z85 : W := mkw 0x0276806cc0192800 0x004ed00d98032500 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z86 : W := mkw 0x71ff7edb0b7fedf0 0xce3fefdb616ffdbe 0xffffffff0fffffff 0xffffffffe1ffffff

def z87 : W := mkw 0x00ad5e00000ca5b0 0x0015abc0000194b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z88 : W := mkw 0x840081b7fee2524b 0x50801036ffdc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z89 : W := mkw 0x0489c3066c008490 0x00913860cd801092 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z90 : W := mkw 0xc25280dd503b7a00 0x384a501baa076f40 0x131b800f003ffe00 0xa2637001e007ffc0

def z91 : W := mkw 0xf1ff7e91103fffb0 0x3e3fefd22207fff6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z92 : W := mkw 0x0f76b56eed800000 0x01eed6adddb00000 0x5c6038ffffc00001 0x0b8c071ffff80000

def z93 : W := mkw 0x505028db0b774140 0xca0a051b616ee828 0x5c6038ff0fde0001 0x0b8c071fe1fbc000

def z94 : W := mkw 0x0076000000192800 0x000ec00000032500 0x03ff8000003ffe03 0xe07ff0000007ffc0

def z95 : W := mkw 0xc20080fdd0225200 0x3840101fba044a40 0x100000fff0000000 0x0200001ffe000000

def z96 : W := mkw 0x10087d022fc481e9 0xc2010fa045f8903d 0xec007f000fc001fc 0x1d800fe001f8003f

def z97 : W := mkw 0x0b76346881800000 0x016ec68d10300000 0x4460387001c00001 0x088c070e00380000

def z98 : W := mkw 0x802480b5d02a7200 0x10049016ba054e40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z99 : W := mkw 0x80241db0b6ee3169 0x100483b616ddc62d 0x21040700f03e31fc 0x442080e01e07c63f

def z100 : W := mkw 0x5fdbeadf4b77c1c0 0xcbfb7d5be96ef838 0xdefbf8ff0fffc1c3 0xbbdf7f1fe1fff838

def z101 : W := mkw 0x500008910277c1c0 0xca000112204ef838 0xcee078f00fffc1c3 0x19dc0f1e01fff838

def z102 : W := mkw 0x5ffffffffff7d7da 0xcbfffffffffefafb 0xffffffffffffffff 0xffffffffffffffff

def z103 : W := mkw 0x80000810004e2121 0x100001020009c424 0x00000000001e0000 0x000000000003c000

def z104 : W := mkw 0xc27688fdd27f7b69 0x384ed11fba4fef6d 0x13ff80fff03fffff 0xe27ff01ffe07ffff

def z105 : W := mkw 0x21f7160000192c30 0x043ee2c000032586 0x23ff8700003ffe3f 0xe47ff0e00007ffc7

def z106 : W := mkw 0x048183047400161a 0x009030608e8002c3 0x21078700f0003e3c 0x6420f0e01e0007c7

def z107 : W := mkw 0x5050285801570100 0x8a0a050b002ae020 0x4460387001de0001 0x088c070e003bc000

def z108 : W := mkw 0x00241c00000c2120 0x0004838000018424 0xe1e47f00003e31ff 0x5c3c8fe00007c63f

def z109 : W := mkw 0x800001b0b6e21049 0x1000003616dc4209 0x0c0000f0ffc00000 0x0180001e1ff80000

def z110 : W := mkw 0x35dbe3877e31deda 0x46bb7c70efc63bdb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z111 : W := mkw 0x3ffff76eed918c90 0x07fffeedddb23192 0xfeffffffffc1ce03 0xffdffffffff839c0

def z112 : W := mkw 0xc27680fdd23bfeda 0x784ed01fba477fdb 0x13ff80fff03fffff 0xe27ff01ffe07ffff

def z113 : W := mkw 0xc000009110225200 0x3800001222044a40 0x0000000000000000 0x0000000000000000

def z114 : W := mkw 0x3fffff24e49dadb0 0x07ffffe49c93b5b6 0xe3ffff00f03fffff 0xfc7fffe01e07ffff

def z115 : W := mkw 0xc22680fdd02a7a00 0x3844d01fba054f40 0x110780fff0003e00 0x6220f01ffe0007c0

def z116 : W := mkw 0xf3ffe2fdd03bfe90 0x3e7ffc5fba077fd2 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z117 : W := mkw 0xc2760078801b2800 0x384ec00f10036500 0x00600070001e0001 0x000c000e0003c000

def z118 : W := mkw 0x0189760000000000 0x00312ec000000000 0xe0007f0000000000 0x1c000fe000000000

def z119 : W := mkw 0x80000120b4801009 0x1000002416900201 0x00000000f0000000 0x000000001e000000

def z120 : W := mkw 0x0489c3877e20d6da 0x40913870efc41adb 0x1a1b808ffe01ce00 0xa3437011ffc039c0

def z121 : W := mkw 0x5058604b0911c080 0xca0b0c0961223810 0x1218000f0001c000 0x82430001e0003800

def z122 : W := mkw 0xd0000891127ff1e9 0xda000112224ffe3d 0x03000000003ff1fc 0x006000000007fe3f

def z123 : W := mkw 0xd07c7dfbbffff1e9 0xda0f8fbf77fffe3d 0xfffc7ffffffff1ff 0xdfff8ffffffffe3f

def z124 : W := mkw 0x107e6800001da980 0x020fcd000003b530 0xc3fff800003fffc3 0xf87fff000007fff8

def z125 : W := mkw 0x80000890126e3169 0x10000112024dc62d 0xcde078f00ffe31ff 0x19bc0f1e01ffc63f

def z126 : W := mkw 0x8ffffffeffee3169 0x11ffffffdffdc62d 0xfdfffffffffe31ff 0xffbfffffffffc63f

def z127 : W := mkw 0x10586890027781c0 0x020b0d12004ef038 0xcef878f00fffc1c3 0x99df0f1e01fff838

def z128 : W := mkw 0x8226002080082800 0x3044c00410010500 0x0000000000000000 0x0000000000000000

def z129 : W := mkw 0x5fffff7eedd70100 0x8bffffefddbae020 0xfcffffffffde0003 0xff9ffffffffbc000

def z130 : W := mkw 0x31db620000118c90 0x063b6c4000023192 0xa39fc7000021fffe 0xf473f8e000043fff

def z131 : W := mkw 0x0dd9774a2d800000 0x01bb2ee945b00000 0xfcf87fff0fc00003 0x9f9f0fffe1f80000

def z132 : W := mkw 0xc276807cc01b2800 0x384ed00f98036500 0x10ff80fff01e0003 0xe21ff01ffe03c000

def z133 : W := mkw 0x040081047400120a 0x008010208e800241 0x00000000f0000000 0x000000001e000000

def z134 : W := mkw 0x31ff7e830a3dedf0 0x463fefd06147bdbe 0xfbffff8f0e3fffff 0xff7ffff1e1c7ffff

def z135 : W := mkw 0x2fa79724e4882c30 0x05f4f2e49c910586 0x21078700f0003e3c 0x6420f0e01e0007c7

def z136 : W := mkw 0x0e0081efffa0524a 0x41c0103dfff40a49 0x1c0000ffffc00000 0x0380001ffff80000

def z137 : W := mkw 0x0089420000008490 0x0011284000001092 0xa39fc7000021fffe 0xf473f8e000043fff

def z138 : W := mkw 0x440081df7f62524a 0xc880103befec4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z139 : W := mkw 0x54d9ebdf7f77d7da 0xca9b3d7befeefafb 0xffffffffffffffff 0xffffffffffffffff

def z140 : W := mkw 0x0489c2074800c692 0x40913840e90018d2 0x121b800f0001ce00 0xa2437001e00039c0

def z141 : W := mkw 0x048943823e2094da 0x4091287047c4129b 0xa9844780fe2031fe 0x553088f01fc4063f

def z142 : W := mkw 0x0900340001800000 0x0120068000300000 0x4400380001c00000 0x0880070000380000

def z143 : W := mkw 0x14896b022f4485da 0xc2912d6045e890bb 0xec007f000fc001fc 0x1d800fe001f8003f

def z144 : W := mkw 0x0ffff76fed80c692 0x41fffeedfdb018d2 0xfeffffffffc1ce03 0xffdffffffff839c0

def z145 : W := mkw 0x01ff760000192800 0x003feec000032500 0xe3ffff00003ffe03 0xfc7fffe00007ffc0

def z146 : W := mkw 0x00241c90026e2160 0x00048392004dc42c 0xede47ff00ffe31ff 0x5dbc8ffe01ffc63f

def z147 : W := mkw 0x705868db0b7fedf0 0xce0b0d1b616ffdbe 0xdff878ff0fffffff 0x9bff0f1fe1ffffff

def z148 : W := mkw 0xf1ff7ffbbffffdf9 0xde3fefff77ffffbf 0xffffffffffffffff 0xffffffffffffffff

def z149 : W := mkw 0xcffff7fffda25200 0x39fffeffffb44a40 0xfcffffffffc00003 0xff9ffffffff80000

def z150 : W := mkw 0x31ff7e81123dfffa 0x463fefd02247bfff 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z151 : W := mkw 0x040081877e20524a 0x40801030efc40a49 0x1800008ffe000000 0x03000011ffc00000

def z152 : W := mkw 0x1000280001440100 0x8200050000288020 0x4400380001c00000 0x0880070000380000

def z153 : W := mkw 0x31897e00000485b0 0x06312fc0000090b6 0xe0007f00000001fc 0x1c000fe00000003f

def z154 : W := mkw 0x0489c3067c00161a 0x00913860cf8002c3 0xb99fc78ffe003e3e 0xf733f8f1ffc007c7

def z155 : W := mkw 0xd0241db1b6fff1e9 0xda0483b636dffe3d 0xefe47ff0fffff1ff 0x5dfc8ffe1ffffe3f

def z156 : W := mkw 0x0489c3877e20d6da 0x40913870efc41adb 0xb800478ffe0001fc 0x170008f1ffc0003f

def z157 : W := mkw 0x000840020a0080c0 0x4001080041401018 0x880040000e0001c0 0x1100080001c00038

def z158 : W := mkw 0x00001c0000040120 0x0000038000008024 0xe0007f00000001fc 0x1c000fe00000003f

def z159 : W := mkw 0x35897f022e0485fa 0x46b12fe045c090bf 0xe8007f000e0001fc 0x1d000fe001c0003f

def z160 : W := mkw 0x35ffff877e3dfffa 0x46bffff0efc7bfff 0xfbffff8ffe3fffff 0xff7ffff1ffc7ffff

def z161 : W := mkw 0xc27680ffdb7b7a40 0xf84ed01ffb6f6f48 0x1fff80fffffffe03 0xe3fff01fffffffc0

def z162 : W := mkw 0x35fffe07481defb2 0x46bfffc0e903bdf6 0xf3ffff0f003fffff 0xfe7fffe1e007ffff

def z163 : W := mkw 0xd05868db1b7ff1e9 0xda0b0d1b636ffe3d 0xdff878ff0ffff1ff 0x9bff0f1fe1fffe3f

def z164 : W := mkw 0x000841833e20d0c8 0x4001083067c41a19 0xbb9c478ffe21f1fe 0xd77388f1ffc43e3f

def z165 : W := mkw 0x0000010024000000 0x0000002004800000 0xa8844780fe000002 0x551088f01fc00000

def z166 : W := mkw 0x8024142080882021 0x1004828410110404 0x0000000000000000 0x0000000000000000

def z167 : W := mkw 0x8489c3b7fee2d6db 0x50913876ffdc5adb 0xbf9fc7ffffe1fffe 0xf7f3f8fffffc3fff

def z168 : W := mkw 0x717e7cdb0b7fe9e0 0xce2fcf9b616ffd3c 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z169 : W := mkw 0x02268024c0000000 0x0044d00498000000 0x00078000f0000000 0x6000f0001e000000

def z170 : W := mkw 0xd07c68fb9b7ff1c0 0xda0f8d1f736ffe38 0xdffc78fffffff1c3 0xdbff8f1ffffffe38

def z171 : W := mkw 0x5e58e9ffeff7c1c0 0xcbcb1d3ffdfef838 0xdef878ffffffc1c3 0x9bdf0f1ffffff838

def z172 : W := mkw 0x027ee06ec9000000 0x004fdc0dd9200000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z173 : W := mkw 0xd27ee8ffdb7ffbc0 0xfa4fdd1ffb6fff78 0xdffff8ffffffffc3 0xfbffff1ffffffff8

def z174 : W := mkw 0x00761c00001d2920 0x000ec3800003a524 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z175 : W := mkw 0xc200007880020000 0x3840000f10004000 0x0000007000000000 0x0000000e00000000

def z176 : W := mkw 0x0f83820440000000 0x01f0704088000000 0x0003800000000000 0x2000700000000000

def z177 : W := mkw 0x8b763c7881ce2121 0x116ec78f1039c424 0x4460387001de0001 0x088c070e003bc000

def z178 : W := mkw 0x4000000100114a00 0x2800000020022940 0x020000000001ce00 0x00400000000039c0

def z179 : W := mkw 0xb1ff7fb0b6ffbdf9 0x163feff616dff7bf 0xeffffff0ffffffff 0xfdfffffe1fffffff

def z180 : W := mkw 0xc0760091103b7a00 0x380ec01222076f40 0x03ff8000003ffe03 0xe07ff0000007ffc0

def z181 : W := mkw 0x31ff7f20a49dadb0 0x063fefe41493b5b6 0xeffffff0ffffffff 0xfdfffffe1fffffff

def z182 : W := mkw 0x100868020b4481c0 0xc2010d0041689038 0xcc0078000fc001c0 0x19800f0001f80038

def z183 : W := mkw 0x82268024d0083a00 0x3044d0049a010740 0x01078000f0003e00 0x6020f0001e0007c0

def z184 : W := mkw 0x00241d20a6c40169 0x000483a414d8802d 0xece47ff0ffc001ff 0x5d9c8ffe1ff8003f

def z185 : W := mkw 0x80761db0b6ff3969 0x100ec3b616dfe72d 0xeffffff0ffffffff 0xfdfffffe1fffffff

def z186 : W := mkw 0x827680fcd02a3000 0x104ed01f9a054600 0x11ff80fff03e3003 0xe23ff01ffe07c600

def z187 : W := mkw 0x31ff7f0026ddadf9 0x063fefe004dbb5bf 0xefffff000fffffff 0xfdffffe001ffffff

def z188 : W := mkw 0xc0000091123bfeda 0x7800001222477fdb 0x03000000003ffffc 0x006000000007ffff

def z189 : W := mkw 0x8000000010083a00 0x3000000002010740 0x0100000000003e00 0x00200000000007c0

def z190 : W := mkw 0x3ffffe4e491dadb0 0x07ffffc9c923b5b6 0xf3ffff0f003fffff 0xfe7fffe1e007ffff

def z191 : W := mkw 0x31ff760000118c90 0x063feec000023192 0xe2ffff000001ce03 0xfc5fffe0000039c0

def z192 : W := mkw 0x1fffff6eed958180 0x03ffffedddb2b030 0xfeffffffffffc1c3 0xffdffffffffff838

def z193 : W := mkw 0xc67681fffe3b7a4a 0x78ced03fffc76f49 0x1bff80fffe3ffe03 0xe37ff01fffc7ffc0

def z194 : W := mkw 0x0050004800000000 0x000a000900000000 0x10f800ff00000003 0x821f001fe0000000

def z195 : W := mkw 0x500000010011c080 0xca00000020023810 0x020000000001c000 0x0040000000003800

def z196 : W := mkw 0x8fa79724f4883a00 0x31f4f2e49e910740 0x21078700f0003e00 0x6420f0e01e0007c0

def z197 : W := mkw 0x80001db0b6e61169 0x100003b616dcc22d 0xec007ff0ffc001fc 0x1d800ffe1ff8003f

def z198 : W := mkw 0x0202800440000a00 0x2040500088000140 0x0003800000000e00 0x20007000000001c0

def z199 : W := mkw 0x802400b0902a3000 0x1004801612054600 0x01e400f0f03e3003 0x403c801e1e07c600

def z200 : W := mkw 0x31763c00001d2920 0x062ec7800003a524 0x40603800001e0001 0x080c07000003c000

def z201 : W := mkw 0x0fafd726ec800000 0x01f5fae4dd900000 0xb89fc78ffe000002 0xf713f8f1ffc00000

def z202 : W := mkw 0x31763c00001d2920 0x062ec7800003a524 0x43ffb800003ffe03 0xe87ff7000007ffc0

def z203 : W := mkw 0x80241d30a4ce2121 0x100483a61499c424 0xece47ff0ffde0003 0x5d9c8ffe1ffbc000

def z204 : W := mkw 0x30894a00001dadb0 0x061129400003b5b6 0xa39fc700003ffffe 0xf473f8e00007ffff

def z205 : W := mkw 0x3b763c68819d2920 0x076ec78d1033a524 0x4460387001de0001 0x088c070e003bc000

def z206 : W := mkw 0x7fffffffefffedf0 0xcffffffffdfffdbe 0xffffffffffffffff 0xffffffffffffffff

def z207 : W := mkw 0x0f89f76eed800000 0x01f13eedddb00000 0xfc007fffffc00000 0x1f800ffffff80000

def z208 : W := mkw 0x000000010000c692 0x40000000200018d2 0x020000000001ce00 0x00400000000039c0

def z209 : W := mkw 0x80241c90126e3169 0x10048392024dc62d 0xe1e47f00003e31ff 0x5c3c8fe00007c63f

def z210 : W := mkw 0x30586800001dadb0 0x060b0d000003b5b6 0xc3f87800003fffff 0x987f0f000007ffff

def z211 : W := mkw 0x405860db09334000 0x080b0c1b61266800 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z212 : W := mkw 0x3dff7f022d9dadb0 0x07bfefe045b3b5b6 0xefffff000fffffff 0xfdffffe001ffffff

def z213 : W := mkw 0x31763c00001d2920 0x062ec7800003a524 0xe1e47f00003e31ff 0x5c3c8fe00007c63f

def z214 : W := mkw 0x048943832e20c4da 0x4091287065c4189b 0xba98478f0e21c1fe 0x975308f1e1c4383f

def z215 : W := mkw 0x0d8977022f8084da 0x41b12ee045f0109b 0xec007f000fc001fc 0x1d800fe001f8003f

def z216 : W := mkw 0x0076000000192800 0x000ec00000032500 0x00600000001e0001 0x000c00000003c000

def z217 : W := mkw 0x01ff760000000000 0x003feec000000000 0xe0ffff0000000003 0xfc1fffe000000000

def z218 : W := mkw 0xc20081fdf6e25249 0x3840103fbedc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z219 : W := mkw 0x31db6a00001dadb0 0x063b6d400003b5b6 0x031b8000003ffffc 0xa06370000007ffff

def z220 : W := mkw 0x8489cb977e6ef7fb 0x50913972efcddeff 0xbb9fc78ffe3ffffe 0xf773f8f1ffc7ffff

def z221 : W := mkw 0x0000080002440169 0x000001000048802d 0x00000000000001fc 0x000000000000003f

def z222 : W := mkw 0xc20080ffdb625240 0xf840101ffb6c4a48 0x1c0000ffffc00000 0x0380001ffff80000

def z223 : W := mkw 0x80000990366e3169 0x1000013206cdc62d 0xa9844780fe3e31fe 0x553088f01fc7c63f

def z224 : W := mkw 0x4252004800110800 0x284a400900022100 0x0000000000000000 0x0000000000000000

def z225 : W := mkw 0xc20080fdd03b7a00 0x3840101fba076f40 0x130000fff03ffe00 0x0260001ffe07ffc0

def z226 : W := mkw 0xc05000d9103b7a00 0x380a001b22076f40 0x13f800ff003ffe03 0x827f001fe007ffc0

def z227 : W := mkw 0x5058684b0915c180 0xca0b0d096122b830 0xd2f8780f003fc1c3 0x9a5f0f01e007f838

def z228 : W := mkw 0x0000009000220000 0x0000001200044000 0x00e000f0003e0003 0x001c001e0007c000

def z229 : W := mkw 0x82269524f4883a29 0x3044d2a49e910745 0x21078700f0003e3c 0x6420f0e01e0007c7

def z230 : W := mkw 0x0200806cc0000000 0x0040100d98000000 0x100000fff0000000 0x0200001ffe000000

def z231 : W := mkw 0x31a71e00001dadb0 0x0634e3c00003b5b6 0x23078700003ffffc 0x6460f0e00007ffff

def z232 : W := mkw 0x0000150024800000 0x000002a004900000 0xec007f000fc00000 0x1d800fe001f80000

def z233 : W := mkw 0x31763c00001dadb0 0x062ec7800003b5b6 0x43603800003ffffd 0x086c07000007ffff

def z234 : W := mkw 0x25a7970474083e3a 0x04b4f2e08e8107c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z235 : W := mkw 0xc2761df8b6ff3969 0x384ec3bf16dfe72d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z236 : W := mkw 0x1058684a0b4481c0 0xc20b0d0941689038 0xdcf878ff0fc001c3 0x9b9f0f1fe1f80038

def z237 : W := mkw 0xc0241dfbbfee7169 0xd80483bf77fdce2d 0xfde47ffffffe31ff 0x5fbc8fffffffc63f

def z238 : W := mkw 0x400008db0b664140 0xc800011b616cc828 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z239 : W := mkw 0xd0000891127ffbc0 0xfa000112224fff78 0x03000000003fffc0 0x006000000007fff8

def z240 : W := mkw 0x0ffff76eed808490 0x01fffeedddb01092 0xffffffffffe1ffff 0xfffffffffffc3fff

def z241 : W := mkw 0x31ff7f80363dbdf8 0x063feff006c7b7bf 0xebffff80fe3fffff 0xfd7ffff01fc7ffff

def z242 : W := mkw 0x0489c3066e0084da 0x40913860cdc0109b 0xb89fc78ffe0001fe 0xf713f8f1ffc0003f

def z243 : W := mkw 0x048943022c000000 0x0091286045800000 0xa80047000e000000 0x150008e001c00000

def z244 : W := mkw 0x4000005801420000 0x8800000b00284000 0x0400007001c00000 0x0080000e00380000

def z245 : W := mkw 0xc2760078801b2800 0x384ec00f10036500 0x03ff8070003ffe03 0xe07ff00e0007ffc0

def z246 : W := mkw 0xb1763db0b6ff3969 0x162ec7b616dfe72d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z247 : W := mkw 0x3fffff6eed8485b0 0x07ffffedddb090b6 0xfcffffffffc001ff 0xff9ffffffff8003f

def z248 : W := mkw 0x0058600000000000 0x000b0c0000000000 0xc0f8780000000003 0x981f0f0000000000

def z249 : W := mkw 0x4ffff76fed914a00 0x29fffeedfdb22940 0xfeffffffffc1ce03 0xffdffffffff839c0

def z250 : W := mkw 0x0fdbe24f4900c692 0x41fb7c49e92018d2 0x121b800f0001ce00 0xa2437001e00039c0

def z251 : W := mkw 0x0fffff6eefc40169 0x01ffffedddf8802d 0xfcffffffffc001ff 0xff9ffffffff8003f

def z252 : W := mkw 0x35ffff066c1dadb0 0x06bfffe0cd83b5b6 0xfbffff8ffe3fffff 0xff7ffff1ffc7ffff

def z253 : W := mkw 0x31ff7e00001d2920 0x063fefc00003a524 0xe0ffff00001e0003 0xfc1fffe00003c000

def z254 : W := mkw 0xc2769cfdd0ff7b21 0x384ed39fba1fef64 0x57ffb8fff1fffe03 0xeafff71ffe3fffc0

def z255 : W := mkw 0x80241cb090ee3121 0x10048396121dc624 0x45e438f0f1fe3003 0x48bc871e1e3fc600

def z256 : W := mkw 0xdffffffffffffbc0 0xfbffffffffffff78 0xffffffffffffffc3 0xfffffffffffffff8

def z257 : W := mkw 0x0008c0875a20d2c0 0x40011810eb441a58 0x9b9fc08ffe21ffc2 0xf373f811ffc43ff8

def z258 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0x106000fff01e0001 0x020c001ffe03c000

def z259 : W := mkw 0xbffffffeffffbdf9 0x17ffffffdffff7bf 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0x0d81170024800000 0x01b022e004900000 0x2000070000000000 0x040000e000000000

def z261 : W := mkw 0x0489c2074800c692 0x40913840e90018d2 0xb39fc70f0021fffe 0xf673f8e1e0043fff

def z262 : W := mkw 0x4050004900114000 0x080a000920022800 0x1218000f0001c000 0x82430001e0003800

def z263 : W := mkw 0x5058684b0b55c1c0 0xca0b0d09616ab838 0xde18780f0fc1c1c0 0x9bc30f01e1f83838

def z264 : W := mkw 0xce7681fffdbb7a00 0x39ced03fffb76f40 0x1fff80fffffffe03 0xe3fff01fffffffc0

def z265 : W := mkw 0x1489eb877f64d7da 0xc2913d70efec9afb 0xff9fff8fffe1fffe 0xfff3fff1fffc3fff

def z266 : W := mkw 0x8ffff76efd883a00 0x31fffeeddfb10740 0xfdffffffffc03e03 0xffbffffffff807c0

def z267 : W := mkw 0xc0008095503b7a00 0x38001012aa076f40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z268 : W := mkw 0x84a59724f488363b 0x1094b2e49e9106c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z269 : W := mkw 0x802408b0926e3169 0x10048116124dc62d 0x01e400f0f03e31ff 0x403c801e1e07c63f

def z270 : W := mkw 0x35ffff04741dbfba 0x06bfffe08e83b7f7 0xe3ffff00f03fffff 0xfc7fffe01e07ffff

def z271 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0x1218000f003fc1c0 0x82430001e007f838

def z272 : W := mkw 0x0000080000040100 0x0000010000008020 0xc0e07800003e01c3 0x181c0f000007c038

def z273 : W := mkw 0x907c7db0b6ffb1e9 0x120f8fb616dff63d 0xeffc7ff0fffff1ff 0xddff8ffe1ffffe3f

def z274 : W := mkw 0x00241d0026cc2169 0x000483a004d9842d 0xede47f000ffe31ff 0x5dbc8fe001ffc63f

def z275 : W := mkw 0x1058684a09158180 0x020b0d094122b030 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z276 : W := mkw 0x0000008010201000 0x0000001002040200 0x01840080f0203002 0x403080101e040600

def z277 : W := mkw 0x802415a0b6a83069 0x100482b416d5060d 0xa9844780fe2031fe 0x553088f01fc4063f

def z278 : W := mkw 0x31ff7e00001dadb0 0x063fefc00003b5b6 0x427bb800001fce01 0xa84f77000003f9c0

def z279 : W := mkw 0xc60081fffe22524a 0x78c0103fffc44a49 0x180000fffe000000 0x0300001fffc00000

def z280 : W := mkw 0x048943022e0084da 0x4091286045c0109b 0xa80047000e0001fc 0x150008e001c0003f

def z281 : W := mkw 0x1058600000118080 0x020b0c0000023010 0x021800000001c000 0x8043000000003800

def z282 : W := mkw 0xf3fffefdd03fffb0 0x3e7fffdfba07fff6 0xf3fffffff03fffff 0xfe7ffffffe07ffff

def z283 : W := mkw 0x405008d902774140 0x080a011b204ee828 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z284 : W := mkw 0x000840830a20c0c0 0x4001081061441818 0x9a98408f0e21c1c2 0x93530811e1c43838

def z285 : W := mkw 0x008942811220d6da 0x4011285022441adb 0xa39fc7000021fffe 0xf473f8e000043fff

def z286 : W := mkw 0x0fa7976eed800000 0x01f4f2edddb00000 0x3c0787ffffc00000 0x6780f0fffff80000

def z287 : W := mkw 0x0000000000008490 0x0000000000001092 0x030000000021fffc 0x0060000000043fff

def z288 : W := mkw 0x5b7e7cfb8bf7c1c0 0xcb6fcf9f717ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z289 : W := mkw 0x0000808550205200 0x00001010aa040a40 0x1000008ff0000000 0x02000011fe000000

def z290 : W := mkw 0x0000099036661148 0x0000013206ccc229 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z291 : W := mkw 0x31ff7e00001dadb0 0x063fefc00003b5b6 0xe0607f00001e01fd 0x1c0c0fe00003c03f

def z292 : W := mkw 0x71db6adb0b77cdd0 0xce3b6d5b616ef9ba 0xdefbf8ff0fffcfc3 0xbbdf7f1fe1fff9f8

def z293 : W := mkw 0x0000010026c00049 0x0000002004d80009 0x0c0000000fc00000 0x0180000001f80000

def z294 : W := mkw 0xb1ff7eb0903fbdb0 0x163fefd61207f7b6 0xe3fffff0f03fffff 0xfc7ffffe1e07ffff

def z295 : W := mkw 0x0ffff64e49000000 0x01fffec9c9200000 0xf0ffff0f00000003 0xfe1fffe1e0000000

def z296 : W := mkw 0x04ffc3877e39feda 0x409ff870efc73fdb 0xbbffc78ffe3fffff 0xf77ff8f1ffc7ffff

def z297 : W := mkw 0x0489c2874a20c6d2 0x40913850e94418da 0x9a9bc08f0e21cfc2 0xb3537811e1c439f8

def z298 : W := mkw 0x802408b0926e3140 0x10048116124dc628 0xcde478f0fffe31c3 0x59bc8f1e1fffc638

def z299 : W := mkw 0x525ae04f4911ca80 0xea4b5c09e9223950 0x121b800f0001ce00 0xa2437001e00039c0

def z300 : W := mkw 0x0081020000000410 0x0010204000000082 0x2107870000003e3c 0x6420f0e0000007c7

def z301 : W := mkw 0x0d8977022d800000 0x01b12ee045b00000 0xec007f000fc00000 0x1d800fe001f80000

def z302 : W := mkw 0xd258e8ffdb77d3c0 0xfa4b1d1ffb6efa78 0xdef878ffffffc1c3 0x9bdf0f1ffffff838

def z303 : W := mkw 0x0050204801000000 0x000a040900200000 0x4460387001c00001 0x088c070e00380000

def z304 : W := mkw 0x30000800001dadb0 0x060001000003b5b6 0x03000000003ffffc 0x006000000007ffff

def z305 : W := mkw 0x10d96a0000158590 0x021b2d400002b0b2 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z306 : W := mkw 0xd6ffebffff7fffda 0xfadffd7fffeffffb 0xffffffffffffffff 0xffffffffffffffff

def z307 : W := mkw 0x505028d901774100 0x8a0a051b202ee820 0x56f838ff01ffc003 0x8adf071fe03ff800

def z308 : W := mkw 0x30000881123dfffa 0x460001102247bfff 0x03000000003ffffc 0x006000000007ffff

def z309 : W := mkw 0x3fffff6eed9d2920 0x07ffffedddb3a524 0xfcffffffffde0003 0xff9ffffffffbc000

def z310 : W := mkw 0x80249db5f6ee7369 0x100493b6beddce6d 0xffffffffffffffff 0xffffffffffffffff

def z311 : W := mkw 0x04d9e3cf7f20d6da 0x409b3c79efe41adb 0xffffffffffe1ffff 0xfffffffffffc3fff

def z312 : W := mkw 0x84add7a7fea8f6fb 0x5095baf4ffd51edf 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z313 : W := mkw 0xb5ffffb7fefffffb 0x56bffff6ffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z314 : W := mkw 0xc27ec0ffda3bfac0 0x784fd81ffb477f58 0x9bffc0fffe3fffc3 0xf37ff81fffc7fff8

def z315 : W := mkw 0x005868da0b660140 0x000b0d1b416cc028 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z316 : W := mkw 0x048183847620165a 0x009030708ec402cb 0xa987c780fe203ffe 0x7530f8f01fc407ff

def z317 : W := mkw 0x002415a0b6a01048 0x000482b416d40209 0xede47ff0ffe031ff 0x5dbc8ffe1ffc063f

def z318 : W := mkw 0x03fff66cc0000000 0x007ffecd98000000 0xf0fffffff0000003 0xfe1ffffffe000000

def z319 : W := mkw 0x1058680000158180 0x020b0d000002b030 0xc2f87800003fc1c3 0x985f0f000007f838

def z320 : W := mkw 0x82769dfcf6ee3169 0x104ed3bf9eddc62d 0xfdfffffffffe31ff 0xffbfffffffffc63f

def z321 : W := mkw 0x0489c3877c205200 0x00913870ef840a40 0xbb9fc78ffe21fe02 0xf773f8f1ffc43fc0

def z322 : W := mkw 0x0000008100204000 0x0000001020040800 0x1298008f0021c002 0x82530011e0043800

def z323 : W := mkw 0x0ffff66ec9800000 0x01fffecdd9300000 0x547bb87f01c00001 0xaa8f770fe0380000

def z324 : W := mkw 0x11ff7e0000158180 0x023fefc00002b030 0xe2ffff00003fc1c3 0xfc5fffe00007f838

def z325 : W := mkw 0x73fffe4d401defb0 0x2e7fffc9a803bdf6 0xf3ffff0f003fffff 0xfe7fffe1e007ffff

def z326 : W := mkw 0xc3fff6fdd03b7a00 0x387ffedfba076f40 0xf3fffffff03ffe03 0xfe7ffffffe07ffc0

def z327 : W := mkw 0x505868d90037c180 0x0a0b0d1b2006f830 0xd2f878ff003fc1c3 0x9a5f0f1fe007f838

def z328 : W := mkw 0x31ff76000019acb0 0x063feec000033596 0x231f87000001fe3c 0xe463f0e000003fc7

def z329 : W := mkw 0x0000818576205248 0x00001030aec40a49 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z330 : W := mkw 0x14d9eb877e35d7da 0x429b3d70efc6bafb 0xfbffff8ffe3fffff 0xff7ffff1ffc7ffff

def z331 : W := mkw 0x3bff7e68819dadb0 0x077fefcd1033b5b6 0xe7ffff7001ffffff 0xfcffffee003fffff

def z332 : W := mkw 0x822680a5d0287a00 0x3044d014ba050f40 0x139f808ff021fe02 0xe273f011fe043fc0

def z333 : W := mkw 0xc27695fdf4bb7a29 0x384ed2bfbe976f45 0x33ff87fff03ffe3f 0xe67ff0fffe07ffc7

def z334 : W := mkw 0x0000008012201048 0x0000001002440209 0x01000000002031fc 0x002000000004063f

def z335 : W := mkw 0x000000001000161a 0x00000000020002c3 0x0100000000003e3c 0x00200000000007c7

def z336 : W := mkw 0x500008911277d7da 0xca000112224efafb 0x03000000003ffffc 0x006000000007ffff

def z337 : W := mkw 0x54d9eadf4b77c7d2 0xca9b3d5be96ef8fa 0xdefbf8ff0fffcfc3 0xbbdf7f1fe1fff9f8

def z338 : W := mkw 0x4000009100334000 0x0800001220066800 0x02000000003fc000 0x004000000007f800

def z339 : W := mkw 0x500868930b77c1c0 0xca010d12616ef838 0xce0078000fffc1c0 0x19c00f0001fff838

def z340 : W := mkw 0x70000891027fedf0 0xce000112204ffdbe 0x03000000003ffffc 0x006000000007ffff

def z341 : W := mkw 0x71ff7e4b091dedb0 0xce3fefc96123bdb6 0xf3ffff0f003fffff 0xfe7fffe1e007ffff

def z342 : W := mkw 0xc0000891127f7b69 0x38000112224fef6d 0x03000000003ffffc 0x006000000007ffff

def z343 : W := mkw 0xd27688fdd27ffbc0 0xfa4ed11fba4fff78 0x13ff80fff03fffc3 0xe27ff01ffe07fff8

def z344 : W := mkw 0x802415b0b6ea3069 0x100482b616dd460d 0x2d0407f0ffc0303c 0x45a080fe1ff80607

def z345 : W := mkw 0x0000800440000000 0x0000100088000000 0x109f808ff0000002 0xe213f011fe000000

def z346 : W := mkw 0x00241c00000c2120 0x0004838000018424 0x40603800001e0001 0x080c07000003c000

def z347 : W := mkw 0x0076000000000000 0x000ec00000000000 0x00ff800000000003 0xe01ff00000000000

def z348 : W := mkw 0x0489c3047400969a 0x009138608e8012d3 0xa39fc700f021fffe 0xf473f8e01e043fff

def z349 : W := mkw 0xfffffffffdbfffb0 0x3fffffffffb7fff6 0xffffffffffffffff 0xffffffffffffffff

def z350 : W := mkw 0x4050005800130000 0x080a000b00026000 0x00600070001e0001 0x000c000e0003c000

def z351 : W := mkw 0x5058685a0b5781c0 0xca0b0d0b416af038 0xcc6078700fde01c1 0x198c0f0e01fbc038

def z352 : W := mkw 0x31ff7e020b5dadf0 0xc63fefc0416bb5be 0xefffff000fffffff 0xfdffffe001ffffff

def z353 : W := mkw 0xb3fffe24d01dbfb0 0x367fffc49a03b7f6 0xe3ffff00f03fffff 0xfc7fffe01e07ffff

def z354 : W := mkw 0x0176340000000000 0x002ec68000000000 0x4060380000000001 0x080c070000000000

def z355 : W := mkw 0x400840db0b62c0c0 0xc801081b616c5818 0x9e9840ff0fe1c1c2 0x93d3081fe1fc3838

def z356 : W := mkw 0x8fffff7eedce2121 0x11ffffefddb9c424 0xfcffffffffde0003 0xff9ffffffffbc000

def z357 : W := mkw 0x46dbc24f4811ce92 0x68db7849e90239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z358 : W := mkw 0x8ffff7fefdaa3000 0x11fffeffdfb54600 0xfdfffffffffe3003 0xffbfffffffffc600

def z359 : W := mkw 0x0b7e746a89800000 0x016fce8d51300000 0xdcf878ff0fc00003 0x9b9f0f1fe1f80000

def z360 : W := mkw 0x8ffff7feffe21049 0x11fffeffdffc4209 0xfcffffffffc00003 0xff9ffffffff80000

def z361 : W := mkw 0x84addfb6feee3169 0x1095bbf6dfddc62d 0xfdfffffffffe31ff 0xffbfffffffffc63f

def z362 : W := mkw 0x0000081000460100 0x000001020008c020 0x4460387001de0001 0x088c070e003bc000

def z363 : W := mkw 0x1000080000158180 0x020001000002b030 0x02000000003fc1c0 0x004000000007f838

def z364 : W := mkw 0x0089420000008490 0x0011284000001092 0x021b80000001ce00 0xa0437000000039c0

def z365 : W := mkw 0x807c7dfabfee3169 0x100f8fbf57fdc62d 0xfdfc7ffffffe31ff 0xdfbf8fffffffc63f

def z366 : W := mkw 0x407600d9003b6800 0x080ec01b20076d00 0x13ff80ff003ffe03 0xe27ff01fe007ffc0

def z367 : W := mkw 0xe3f796fdd03b7e30 0x3c7ef2dfba076fc6 0x33ff87fff03ffe3f 0xe67ff0fffe07ffc7

def z368 : W := mkw 0x5050204801110000 0x8a0a040900222000 0x0000000000000000 0x0000000000000000

def z369 : W := mkw 0x0ffff7eeffa01048 0x01fffefddff40209 0xfdffffffffe031ff 0xffbffffffffc063f

def z370 : W := mkw 0xc20080fdd0225200 0x3840101fba044a40 0x139f80fff021fe02 0xe273f01ffe043fc0

def z371 : W := mkw 0x317e7c00001da9a0 0x062fcf800003b534 0xc2f87800003fc1c3 0x985f0f000007f838

def z372 : W := mkw 0x33fffe6cc01dadb0 0x067fffcd9803b5b6 0xf3fffffff03fffff 0xfe7ffffffe07ffff

def z373 : W := mkw 0xb0000890127fbdf9 0x16000112024ff7bf 0x03000000003ffffc 0x006000000007ffff

def z374 : W := mkw 0xa1a71720b4883c39 0x1434e2e416910787 0x21078700f0003e3c 0x6420f0e01e0007c7

def z375 : W := mkw 0x0fa79724e4800000 0x01f4f2e49c900000 0xece7fff0ffc00003 0x7d9cfffe1ff80000

def z376 : W := mkw 0xc276807dc01b6a00 0x384ed00fb8036d40 0x127b807f001fce01 0xa24f700fe003f9c0

def z377 : W := mkw 0x2000000000082c30 0x0400000000010586 0x0100000000003e3c 0x00200000000007c7

def z378 : W := mkw 0xb0241db0b6ffbdf9 0x160483b616dff7bf 0xefe47ff0ffffffff 0x5dfc8ffe1fffffff

def z379 : W := mkw 0x527ee8ffcb77c1c0 0xca4fdd1ff96ef838 0xdefff8ffffffc1c3 0xfbdfff1ffffff838

def z380 : W := mkw 0x80241d20b48c3129 0x100483a416918625 0xe1e47f00f03e31ff 0x5c3c8fe01e07c63f

def z381 : W := mkw 0xd05869fbbff7d1c9 0xda0b0d3f77fefa39 0xdef878ffffffc1c3 0x9bdf0f1ffffff838

def z382 : W := mkw 0x5000081000570100 0x8a000102000ae020 0x00000000001e0000 0x000000000003c000

def z383 : W := mkw 0x007c756aad800000 0x000f8ead55b00000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z384 : W := mkw 0x0489c3876e20c0c0 0x40913870edc41818 0xba9fc78ffe21c1c2 0xf753f8f1ffc43838

def z385 : W := mkw 0x902c7db2bfeeb1e9 0xd2058fb657fdd63d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z386 : W := mkw 0xc27681fdf63b7a48 0x384ed03fbec76f49 0xbbffc7fffe3fffff 0xf77ff8ffffc7ffff

def z387 : W := mkw 0x0089420000008490 0x0011284000001092 0xa0004700000001fc 0x140008e00000003f

def z388 : W := mkw 0x31897e00000485b0 0x06312fc0000090b6 0xe39fff000021fffe 0xfc73ffe000043fff

def z389 : W := mkw 0x8fa79724f4883029 0x11f4f2e49e910605 0x21078700f000303c 0x6420f0e01e000607

def z390 : W := mkw 0x0fdbe36eed800000 0x01fb7c6dddb00000 0x1c1b80ffffc00000 0xa383701ffff80000

def z391 : W := mkw 0x04add726ec800000 0x0095bae4dd900000 0xfcffffffffc00003 0xff9ffffffff80000

def z392 : W := mkw 0x4ffff7ffedb34000 0x09fffefffdb66800 0xfeffffffffffc003 0xffdffffffffff800

def z393 : W := mkw 0x0489420208008492 0x4091284041001092 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x0e00804e49000000 0x01c01009c9200000 0x1000000f00000000 0x02000001e0000000

def z395 : W := mkw 0x0d89f7877fa0d6da 0x41b13ef0eff41adb 0xff9fff8fffe1fffe 0xfff3fff1fffc3fff

def z396 : W := mkw 0xcb763478819b2800 0x396ec68f10336500 0x4460387001de0001 0x088c070e003bc000

def z397 : W := mkw 0xc25280fdd0335a00 0x384a501fba066b40 0x121b80fff001ce00 0xa243701ffe0039c0

def z398 : W := mkw 0xd27e68fb8b7fe9c0 0xfa4fcd1f716ffd38 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z399 : W := mkw 0x5fffffffeff7c1c0 0xcbfffffffdfef838 0xfeffffffffffc1c3 0xffdffffffffff838

def z400 : W := mkw 0x0489c20648000000 0x00913840c9000000 0x101b800f00000000 0xa2037001e0000000

def z401 : W := mkw 0x35dbe2074811ce92 0x46bb7c40e90239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z402 : W := mkw 0xd27ee8fdd03ffb80 0x3a4fdd1fba07ff70 0xd3fff8fff03fffc3 0xfa7fff1ffe07fff8

def z403 : W := mkw 0x2ffff76eed882c30 0x05fffeedddb10586 0xfdffffffffc03e3f 0xffbffffffff807c7

def z404 : W := mkw 0x0fa79724f480161a 0x01f4f2e49e9002c3 0x21078700f0003e3c 0x6420f0e01e0007c7

def z405 : W := mkw 0x00241d20a48c2120 0x000483a414918424 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z406 : W := mkw 0x0ff7976ce4800000 0x01fef2ed9c900000 0x30ff87fff0000003 0xe61ff0fffe000000

def z407 : W := mkw 0x06ffc3effe20d6da 0x40dff87dffc41adb 0xbbffc7fffe21ffff 0xf77ff8ffffc43fff

def z408 : W := mkw 0xc0241db1b6ff7b69 0x380483b636dfef6d 0xefe47ff0ffffffff 0x5dfc8ffe1fffffff

def z409 : W := mkw 0x50d96adb0b77c5d0 0xca1b2d5b616ef8ba 0xffffffff0fffffff 0xffffffffe1ffffff

def z410 : W := mkw 0x30241c00001dadb0 0x060483800003b5b6 0xe3e47f00003fffff 0x5c7c8fe00007ffff

def z411 : W := mkw 0xc22480fdd02a7200 0x3844901fba054e40 0x11e400fff03e3003 0x423c801ffe07c600

def z412 : W := mkw 0x1d897f022fc481c0 0xc3b12fe045f89038 0xec007f000fc001c0 0x1d800fe001f80038

def z413 : W := mkw 0xd4fdfffffffff7fb 0xda9fbffffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z414 : W := mkw 0xd0743df8b7ff3169 0x9a0e87bf16ffe62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z415 : W := mkw 0x31fffe85503dffb0 0x063fffd0aa07bff6 0xf3ffff8ff03fffff 0xfe7ffff1fe07ffff

def z416 : W := mkw 0x3fdbe24e49118c90 0x07fb7c49c9223192 0x121b800f0001ce00 0xa2437001e00039c0

def z417 : W := mkw 0xcffff77eed9b2800 0x39fffeefddb36500 0xfcffffffffde0003 0xff9ffffffffbc000

def z418 : W := mkw 0x00000120a4800000 0x0000002414900000 0x0c0000f0ffc00000 0x0180001e1ff80000

def z419 : W := mkw 0x505868910277c1c0 0xca0b0d12204ef838 0xc2f87800003fc1c3 0x985f0f000007f838

def z420 : W := mkw 0x0000150024800029 0x000002a004900005 0x200007000000003c 0x040000e000000007

def z421 : W := mkw 0xc0000010001b2800 0x3800000200036500 0x00000000001e0000 0x000000000003c000

def z422 : W := mkw 0x00000800000c2120 0x0000010000018424 0x01000000003e31fc 0x002000000007c63f

def z423 : W := mkw 0x048183857620d6da 0x40903070aec41adb 0x23078700f021fffc 0x6460f0e01e043fff

def z424 : W := mkw 0x5dd97fdb2ff7c1c0 0xcbbb2ffb65fef838 0xfef87fff0fffc1c3 0x9fdf0fffe1fff838

def z425 : W := mkw 0x0ffff7efefa0c0c0 0x41fffefdfdf41818 0xfeffffffffe1c1c3 0xffdffffffffc3838

def z426 : W := mkw 0x0000010026000048 0x0000002004c00009 0xa80047000e0001fc 0x150008e001c0003f

def z427 : W := mkw 0x00241520a4800000 0x000482a414900000 0x20040700f0000000 0x440080e01e000000

def z428 : W := mkw 0x405000db0b734040 0xc80a001b616e6808 0x1ef800ff0fffc003 0x83df001fe1fff800

def z429 : W := mkw 0x107c7c00001da1a0 0x020f8f800003b434 0xe3fc7f00003ff1ff 0xdc7f8fe00007fe3f

def z430 : W := mkw 0xf27688fdd03fffb0 0x3e4ed11fba07fff6 0x13ff80fff03fffff 0xe27ff01ffe07ffff

def z431 : W := mkw 0x5058685a09570100 0x8a0b0d0b412ae020 0xdcf878ff0fde0003 0x9b9f0f1fe1fbc000

def z432 : W := mkw 0x040001022e00004a 0x4080002045c00009 0x080000000e000000 0x0100000001c00000

def z433 : W := mkw 0x0489c3877e20524a 0x40913870efc40a49 0xb89fc78ffe000002 0xf713f8f1ffc00000

def z434 : W := mkw 0x2183020000000c10 0x0430604000000182 0x0003800000000e00 0x20007000000001c0

def z435 : W := mkw 0x80241d30b4ce3129 0x100483a61699c625 0x65643f70f1de303d 0x4cac87ee1e3bc607

def z436 : W := mkw 0x80241c3080ce2121 0x100483861019c424 0xe5e47f7001fe31ff 0x5cbc8fee003fc63f

def z437 : W := mkw 0x0e89c36eed800000 0x01d1386dddb00000 0xbc9fc7ffffc00002 0xf793f8fffff80000

def z438 : W := mkw 0x802401b0b6ea3049 0x1004803616dd4609 0x0de400f0fffe3003 0x41bc801e1fffc600

def z439 : W := mkw 0x31ff7e90027fadf0 0x063fefd2004ff5be 0xeffffff00fffffff 0xfdfffffe01ffffff

def z440 : W := mkw 0x0b26142080800000 0x0164c28410100000 0x0000000000000000 0x0000000000000000

def z441 : W := mkw 0xdffffffffffff1e9 0xdbfffffffffffe3d 0xfffffffffffff1ff 0xfffffffffffffe3f

def z442 : W := mkw 0xf3763c78801f2920 0x3e6ec78f1003e524 0x40603870001e0001 0x080c070e0003c000

def z443 : W := mkw 0xd2762878815f2900 0xba4ec50f102be520 0x4460387001de0001 0x088c070e003bc000

def z444 : W := mkw 0x00001d9026e60169 0x000003b204dcc02d 0xece07ff00ffe01ff 0x1d9c0ffe01ffc03f

def z445 : W := mkw 0xc6ffdffffefffffb 0x78dffbffffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z446 : W := mkw 0x405840db0a33c0c0 0x480b081b61467818 0x9af840ff0e3fc1c3 0x935f081fe1c7f838

def z447 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z448 : W := mkw 0x00241db0a6e60140 0x000483b614dcc028 0xece47ff0fffe01c3 0x5d9c8ffe1fffc038

def z449 : W := mkw 0x0489c2875820d692 0x40913850eb041ad2 0x139f808ff021fe02 0xe273f011fe043fc0

def z450 : W := mkw 0x0008400208000000 0x0001080041000000 0x9898408f0e000002 0x93130811e1c00000

def z451 : W := mkw 0x505869db3f77d1c8 0xca0b0d3b67eefa39 0xfffc7ffffffff1ff 0xdfff8ffffffffe3f

def z452 : W := mkw 0x0ffff7effda05200 0x01fffefdffb40a40 0xffffffffffe1fe03 0xfffffffffffc3fc0

def z453 : W := mkw 0x0000000000000000 0x0000000000000000 0xcce078f00fc00003 0x199c0f1e01f80000

def z454 : W := mkw 0x4e0081ffefe24040 0xc9c0103ffdfc4808 0x1c0000ffffc00000 0x0380001ffff80000

def z455 : W := mkw 0x05fff7066c000000 0x00bffee0cd800000 0xf8ffff8ffe000003 0xff1ffff1ffc00000

def z456 : W := mkw 0x505860cb0b31c0c0 0xca0b0c1961663818 0x9a98408f0e21c1c2 0x93530811e1c43838

def z457 : W := mkw 0x0058604a09000000 0x000b0c0941200000 0x1018000f00000000 0x82030001e0000000

def z458 : W := mkw 0x0000008110205200 0x0000001022040a40 0x030000000021fe00 0x0060000000043fc0

def z459 : W := mkw 0xc276807cd01b3a00 0x384ed00f9a036740 0x01678070f01e3e01 0x602cf00e1e03c7c0

def z460 : W := mkw 0x0024140000000000 0x0004828000000000 0xe0e47f0000000003 0x5c1c8fe000000000

def z461 : W := mkw 0xc489c3977e3bfeda 0x78913872efc77fdb 0xbb9fc78ffe3ffffe 0xf773f8f1ffc7ffff

def z462 : W := mkw 0x0dff77022d800000 0x01bfeee045b00000 0xecffff000fc00003 0xfd9fffe001f80000

def z463 : W := mkw 0xc27688fdd27f7b40 0x384ed11fba4fef68 0xdffff8ffffffffc3 0xfbffff1ffffffff8

def z464 : W := mkw 0x500848930a77c1c0 0xca010912614ef838 0x9a98408f0e3fc1c2 0x93530811e1c7f838

def z465 : W := mkw 0x00001d8036e41169 0x000003b006dc822d 0xed847f80ffe031fe 0x5db08ff01ffc063f

def z466 : W := mkw 0x8e249dfeffee3169 0x11c493bfdffdc62d 0xfde47ffffffe31ff 0x5fbc8fffffffc63f

def z467 : W := mkw 0x5fdbe24f4911c080 0xcbfb7c49e9223810 0x121b800f0001c000 0xa2437001e0003800

def z468 : W := mkw 0x0000089002660140 0x00000112004cc028 0x00000000003e01c0 0x000000000007c038

def z469 : W := mkw 0x0024002080000000 0x0004800410000000 0x00e400f0f0000003 0x401c801e1e000000

def z470 : W := mkw 0x04addf877e2cf7fa 0x4095bbf0efc59eff 0xfbffff8ffe3fffff 0xff7ffff1ffc7ffff

def z471 : W := mkw 0x822680b4d02a3a00 0x3044d0169a054740 0x01e780f0f03e3e03 0x603cf01e1e07c7c0

def z472 : W := mkw 0xc27695fdf4bb7a00 0x384ed2bfbe976f40 0xfffffffffffffe03 0xffffffffffffffc0

def z473 : W := mkw 0xc6ffc2ffd83bfe92 0x78dff85ffb077fd2 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z474 : W := mkw 0xb1ff7e3080dfadb1 0x163fefc6101bf5b6 0xe7ffff7001ffffff 0xfcffffee003fffff

def z475 : W := mkw 0x0fafd7a7fea0d6da 0x41f5faf4ffd41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z476 : W := mkw 0x800009b0b6e61149 0x1000013616dcc229 0xcce078f0fffe01c3 0x199c0f1e1fffc038

def z477 : W := mkw 0x0b76b46cc1800000 0x016ed68d98300000 0x54ffb8fff1c00003 0xea9ff71ffe380000

def z478 : W := mkw 0x01ff7720a4800000 0x003feee414900000 0xecfffff0ffc00003 0xfd9ffffe1ff80000

def z479 : W := mkw 0x000001813620d6da 0x4000003026c41adb 0xab844780fe21fffe 0x557088f01fc43fff

def z480 : W := mkw 0x8000000010083029 0x1000000002010605 0x010000000000303c 0x0020000000000607

def z481 : W := mkw 0x0a00006881800000 0x0140000d10300000 0x0400007001c00000 0x0080000e00380000

def z482 : W := mkw 0x8000009012621049 0x10000012024c4209 0x0000000000000000 0x0000000000000000

def z483 : W := mkw 0x507c7cdb0b7fe1e0 0xca0f8f9b616ffc3c 0xfffc7fff0ffff1ff 0xdfff8fffe1fffe3f

def z484 : W := mkw 0xc276806dd0197a00 0x384ed00dba032f40 0x131f800ff001fe00 0xe263f001fe003fc0

def z485 : W := mkw 0x405860db0b624040 0xc80b0c1b616c4808 0xdcf878ff0fc00003 0x9b9f0f1fe1f80000

def z486 : W := mkw 0x040081877e20524a 0x40801030efc40a49 0x1b9f808ffe21fe02 0xe373f011ffc43fc0

def z487 : W := mkw 0xc27600f9903b7a00 0x384ec01f32076f40 0x03600070003ffe01 0x006c000e0007ffc0

def z488 : W := mkw 0x802c5db3beeef1e9 0x50058bb677ddde3d 0xfffc7ffffffff1ff 0xdfff8ffffffffe3f

def z489 : W := mkw 0x21ff760000082c30 0x043feec000010586 0xe1ffff0000003e3f 0xfc3fffe0000007c7

def z490 : W := mkw 0x0000004a09000000 0x0000000941200000 0x1c0000ff0fc00000 0x0380001fe1f80000

def z491 : W := mkw 0x80241cb0902e3120 0x100483961205c624 0xe1e47ff0f03e31ff 0x5c3c8ffe1e07c63f

def z492 : W := mkw 0xcff797fdf4bb7a00 0x39fef2ffbe976f40 0x33ff87fff03ffe03 0xe67ff0fffe07ffc0

def z493 : W := mkw 0xc2249dfdf6ee7369 0x384493bfbeddce6d 0xfde47ffffffe31ff 0x5fbc8fffffffc63f

def z494 : W := mkw 0x2126140000082820 0x0424c28000010504 0x0000000000000000 0x0000000000000000

def z495 : W := mkw 0xcb76b4fdd1bb7a00 0x396ed69fba376f40 0x57ffb8fff1fffe03 0xeafff71ffe3fffc0

def z496 : W := mkw 0x80241db0b6ee3169 0x100483b616ddc62d 0x4c6038f0ffde0001 0x098c071e1ffbc000

def z497 : W := mkw 0x0d89620209000000 0x01b12c4041200000 0x0000000000000000 0x0000000000000000

def z498 : W := mkw 0x80241cb082ee2161 0x10048396105dc42c 0xcce078f00ffe01c3 0x199c0f1e01ffc038

def z499 : W := mkw 0x4276806dc0114a00 0x284ed00db8022940 0x12ff80fff001ce03 0xe25ff01ffe0039c0

def z500 : W := mkw 0x04d9e34e6d000000 0x009b3c69cda00000 0xfcffffffffc00003 0xff9ffffffff80000

def z501 : W := mkw 0x0fdbe34e6d000000 0x01fb7c69cda00000 0xb89fc78ffe000002 0xf713f8f1ffc00000

def z502 : W := mkw 0x0489c2875a20d6da 0x40913850eb441adb 0x131b800f0021fffc 0xa2637001e0043fff

def z503 : W := mkw 0x01ff760000008490 0x003feec000001092 0xe3ffff000021ffff 0xfc7fffe000043fff

def z504 : W := mkw 0x0481820440000612 0x00903040880000c2 0x0003800000000e00 0x20007000000001c0

def z505 : W := mkw 0x5058685b0957c180 0xca0b0d0b612af830 0x5678387f01dfc001 0x8acf070fe03bf800

def z506 : W := mkw 0x040081877e20524a 0x40801030efc40a49 0xb984478ffe2031fe 0x573088f1ffc4063f

def z507 : W := mkw 0x048183857420561a 0x00903070ae840ac3 0x339f878ff021fe3e 0xe673f0f1fe043fc7

def z508 : W := mkw 0x84249db7feee736b 0x508493b6ffddce6d 0xfde47ffffffe31ff 0x5fbc8fffffffc63f

def z509 : W := mkw 0x405080dd50335200 0x080a101baa066a40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z510 : W := mkw 0xc2761c7880df2921 0x384ec38f101be524 0x4460387001de0001 0x088c070e003bc000

def z511 : W := mkw 0x71ff7ed9003fedb0 0x0e3fefdb2007fdb6 0xf3ffffff003fffff 0xfe7fffffe007ffff

def z512 : W := mkw 0xb1763c3080df2921 0x162ec786101be524 0x4460387001de0001 0x088c070e003bc000

def z513 : W := mkw 0x000000830a204040 0x4000001061440808 0x1800008f0e000000 0x03000011e1c00000

def z514 : W := mkw 0x0008600209000000 0x00010c0041200000 0xcc0078000fc00000 0x19800f0001f80000

def z515 : W := mkw 0x048943833e20d6da 0x4091287067c41adb 0xab0047000e21fffc 0x156008e001c43fff

def z516 : W := mkw 0x31897e00001dadb0 0x06312fc00003b5b6 0xe3007f00003ffffc 0x1c600fe00007ffff

def z517 : W := mkw 0x008942830a20c4d0 0x401128506144189a 0xbb9fc78f0e21fffe 0xf773f8f1e1c43fff

def z518 : W := mkw 0x0ffffffeefe60140 0x01ffffffddfcc028 0xfcfffffffffe01c3 0xff9fffffffffc038

def z519 : W := mkw 0x5ffff76fed91c080 0xcbfffeedfdb23810 0xfeffffffffc1c003 0xffdffffffff83800

def z520 : W := mkw 0x31db7e0000158db0 0x063b6fc00002b1b6 0xe21bff000001cffc 0xbc437fe0000039ff

def z521 : W := mkw 0x31ff62000019ac90 0x063fec4000033592 0x03ff8000003ffe03 0xe07ff0000007ffc0

def z522 : W := mkw 0x0489c3076c00c692 0x40913860ed8018d2 0xba9fc78ffe01ce02 0xf753f8f1ffc039c0

def z523 : W := mkw 0x400000d900224000 0x0800001b20044800 0x100000ff00000000 0x0200001fe0000000

def z524 : W := mkw 0x500868db0b66c1c0 0xca010d1b616cd838 0xdc0078ff0fc001c0 0x1b800f1fe1f80038

def z525 : W := mkw 0xf0000891103fffb0 0x3e0001122207fff6 0x03000000003ffffc 0x006000000007ffff

def z526 : W := mkw 0x000848930a66c1c0 0x40010912614cd838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z527 : W := mkw 0x31d97e00001585b0 0x063b2fc00002b0b6 0xe2f87f00003fc1ff 0x9c5f0fe00007f83f

def z528 : W := mkw 0x0489df877ee4d7fb 0x40913bf0efdc9aff 0xff9fff8fffe1fffe 0xfff3fff1fffc3fff

def z529 : W := mkw 0xc6f783fdf43b7e1a 0x38def07fbe876fc3 0x33ff87fff03ffe3f 0xe67ff0fffe07ffc7

def z530 : W := mkw 0x0ffff7efffa0524a 0x41fffefdfff40a49 0xfcffffffffc00003 0xff9ffffffff80000

def z531 : W := mkw 0x0ffff76eef8084da 0x41fffeedddf0109b 0xfcffffffffc001ff 0xff9ffffffff8003f

def z532 : W := mkw 0x4276804d40196a00 0x284ed009a8032d40 0x13ff800f003ffe03 0xe27ff001e007ffc0

def z533 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0x301f870ff0000000 0xe603f0e1fe000000

def z534 : W := mkw 0xc27680fdd0225200 0x384ed01fba044a40 0x10ff80fff0000003 0xe21ff01ffe000000

def z535 : W := mkw 0xb1ff7f20b49dbdb9 0x163fefe41693b7b7 0xe3ffff00f03fffff 0xfc7fffe01e07ffff

def z536 : W := mkw 0x8b763df8b7ee3169 0x116ec7bf16fdc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z537 : W := mkw 0x80ad5fb0b6eeb5f9 0x1015abf616ddd6bf 0xeffffff0ffffffff 0xfdfffffe1fffffff

def z538 : W := mkw 0x71763c58015f2920 0x8e2ec78b002be524 0x4460387001de0001 0x088c070e003bc000

def z539 : W := mkw 0x0489c3067e0096da 0x40913860cfc012db 0xa907c700fe003ffc 0x7520f8e01fc007ff

def z540 : W := mkw 0x0bff766881800000 0x017feecd10300000 0xe4ffff7001c00003 0xfc9fffee00380000

def z541 : W := mkw 0x3589ff877e24d7fa 0x46b13ff0efc49aff 0xfb9fff8ffe21fffe 0xff73fff1ffc43fff

def z542 : W := mkw 0x00000000020084da 0x400000000040109b 0x00000000000001fc 0x000000000000003f

def z543 : W := mkw 0x0c0001022d800000 0x0180002045b00000 0x0c0000000fc00000 0x0180000001f80000

def z544 : W := mkw 0x0b52204801000000 0x016a440900200000 0x0000000000000000 0x0000000000000000

def z545 : W := mkw 0x000840030800c080 0x4001080061001810 0x1218000f0001c000 0x82430001e0003800

def z546 : W := mkw 0x0fff776aad800000 0x01ffeeed55b00000 0xec607f700fc00001 0x1d8c0fee01f80000

def z547 : W := mkw 0x505860db0b73c0c0 0xca0b0c1b616e7818 0x1e1800ff0fc1c000 0x83c3001fe1f83800

def z548 : W := mkw 0x0000008002200040 0x0000001000440008 0x888040800e2001c2 0x1110081001c40038

def z549 : W := mkw 0x425280cd50315a00 0x284a5019aa062b40 0x139f808ff021fe02 0xe273f011fe043fc0

def z550 : W := mkw 0x0252804c40000000 0x004a500988000000 0x101b800f00000000 0xa2037001e0000000

def z551 : W := mkw 0x0000000000192800 0x0000000000032500 0x03000000003ffe00 0x006000000007ffc0

def z552 : W := mkw 0xce0081fffda25200 0x39c0103fffb44a40 0x1c0000ffffc00000 0x0380001ffff80000

def z553 : W := mkw 0x82269db4f6ee3b69 0x3044d3b69eddc76d 0xede7fff0fffe3fff 0x7dbcfffe1fffc7ff

def z554 : W := mkw 0x505028d90377c1c0 0xca0a051b206ef838 0x4660387001ffc1c1 0x08cc070e003ff838

def z555 : W := mkw 0x84a59fb4f6ee377b 0x1094b3f69eddc6ef 0xede7fff0fffe3fff 0x7dbcfffe1fffc7ff

def z556 : W := mkw 0x0408c1877e20d2ca 0x40811830efc41a59 0x9a98408ffe21c1c2 0x93530811ffc43838

def z557 : W := mkw 0x21a71e00000c2d30 0x0434e3c0000185a6 0xe1e7ff00003e3fff 0x7c3cffe00007c7ff

def z558 : W := mkw 0x1fffff6eefc481c0 0xc3ffffedddf89038 0xfcffffffffc001c3 0xff9ffffffff80038

def z559 : W := mkw 0x0ffff76efd80161a 0x01fffeeddfb002c3 0xfdffffffffc03e3f 0xffbffffffff807c7

def z560 : W := mkw 0x86afc3a7fe28feda 0x70d5f874ffc51fdb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z561 : W := mkw 0x54d9e24f4911c692 0xca9b3c49e92238d2 0x121b800f0001ce00 0xa2437001e00039c0

def z562 : W := mkw 0x73dbe24d4011ce90 0x2e7b7c49a80239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z563 : W := mkw 0x0000010034001008 0x0000002006800201 0x21040700f000303c 0x442080e01e000607

def z564 : W := mkw 0x51ff7edb0b77c1c0 0xca3fefdb616ef838 0xfeffffff0fffc1c3 0xffdfffffe1fff838

def z565 : W := mkw 0xc2769cfdd03f7b20 0x384ed39fba07ef64 0xf3fffffff03fffff 0xfe7ffffffe07ffff

def z566 : W := mkw 0x105868830a35c1c0 0x420b0d106146b838 0xdaf8788f0e3fc1c3 0x9b5f0f11e1c7f838

def z567 : W := mkw 0x82008024d0001200 0x304010049a000240 0x00000000f0000000 0x000000001e000000

def z568 : W := mkw 0x8dad7fb2bfee3169 0x11b5aff657fdc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z569 : W := mkw 0x048943022e0084da 0x4091286045c0109b 0xab9fc7000e21fffe 0xf573f8e001c43fff

def z570 : W := mkw 0x0e58e16eed800000 0x01cb1c2dddb00000 0xdcf878ffffc00003 0x9b9f0f1ffff80000

def z571 : W := mkw 0x040081066c000000 0x00801020cd800000 0x1800008ffe000000 0x03000011ffc00000

def z572 : W := mkw 0x00241d80362c3168 0x000483b006c5862d 0xe9e47f80fe3e31ff 0x5d3c8ff01fc7c63f

def z573 : W := mkw 0x71db624b0911cc90 0xce3b6c4961223992 0x121b800f0001ce00 0xa2437001e00039c0

def z574 : W := mkw 0x4489c3df7f62d6da 0xc891387befec5adb 0xbf9fc7ffffe1fffe 0xf7f3f8fffffc3fff

def z575 : W := mkw 0x80240030800a2000 0x1004800610014400 0x00600070001e0001 0x000c000e0003c000

def z576 : W := mkw 0x5058e8df5b77d3c0 0xca0b1d1beb6efa78 0xdffff8ffffffffc3 0xfbffff1ffffffff8

def z577 : W := mkw 0x81ff7fb0b6ee3169 0x103feff616ddc62d 0xedfffff0fffe31ff 0xfdbffffe1fffc63f

def z578 : W := mkw 0xc00001fbbfe25049 0xd800003f77fc4a09 0x1c0000ffffc00000 0x0380001ffff80000

def z579 : W := mkw 0x5489cb977e77d7da 0xca913972efcefafb 0xbb9fc78ffe3ffffe 0xf773f8f1ffc7ffff

def z580 : W := mkw 0x3189620000008490 0x06312c4000001092 0x0000000000000000 0x0000000000000000

def z581 : W := mkw 0x0489c3076e00c6da 0x40913860edc018db 0xba1bc70f0e01cffc 0xb74378e1e1c039ff

def z582 : W := mkw 0x80000090102a3000 0x1000001202054600 0x01000000003e3000 0x002000000007c600

def z583 : W := mkw 0x8024002090083000 0x1004800412010600 0x01040000f0003000 0x402080001e000600

def z584 : W := mkw 0x525ae8df4b77cbc0 0xea4b5d1be96ef978 0xdefbf8ff0fffcfc3 0xbbdf7f1fe1fff9f8

def z585 : W := mkw 0x8fffffffffeef7fb 0x51fffffffffddeff 0xffffffffffffffff 0xffffffffffffffff

def z586 : W := mkw 0x100868920b6681c0 0xc2010d12416cd038 0xcce078f00ffe01c3 0x199c0f1e01ffc038

def z587 : W := mkw 0x0000018036201048 0x0000003006c40209 0x08000080fe000000 0x010000101fc00000

def z588 : W := mkw 0x00894380362094d8 0x0011287006c4129b 0xab9fc780fe21fffe 0xf573f8f01fc43fff

def z589 : W := mkw 0x0489cb977e66d7da 0x40913972efccdafb 0xffffffffffffffff 0xffffffffffffffff

def z590 : W := mkw 0x84adc3b7fe2af6da 0x5095b876ffc55edb 0xbbffc7fffe3fffff 0xf77ff8ffffc7ffff

def z591 : W := mkw 0x048103002400041a 0x0090206004800083 0x200007000000003c 0x040000e000000007

def z592 : W := mkw 0x0024140000082020 0x0004828000010404 0x210407000000303c 0x442080e000000607

def z593 : W := mkw 0x0089420000000000 0x0011284000000000 0xa09fc70000000002 0xf413f8e000000000

def z594 : W := mkw 0x4000004b09004000 0xc800000961200800 0x1000000f00000000 0x02000001e0000000

def z595 : W := mkw 0xc25080fdd0335200 0x384a101fba066a40 0x12f800fff03fc003 0x825f001ffe07f800

def z596 : W := mkw 0x30000800000485b0 0x06000100000090b6 0x00000000000001fc 0x000000000000003f

def z597 : W := mkw 0x000080855220d6da 0x40001010aa441adb 0x139f808ff021fffe 0xe273f011fe043fff

def z598 : W := mkw 0xa3a79624d0083e30 0x3474f2c49a0107c6 0x21078700f0003e3c 0x6420f0e01e0007c7

def z599 : W := mkw 0x71ff7e58015fadb0 0x8e3fefcb002bf5b6 0xe7ffff7001ffffff 0xfcffffee003fffff

def z600 : W := mkw 0x4000009102624040 0xc8000012204c4808 0x0000000000000000 0x0000000000000000

def z601 : W := mkw 0x507c7dfbaff7c1c0 0xca0f8fbf75fef838 0xfefc7fffffffc1c3 0xdfdf8ffffffff838

def z602 : W := mkw 0x82768024d0193a00 0x304ed0049a032740 0x03ff8000f03ffe03 0xe07ff0001e07ffc0

def z603 : W := mkw 0x5b763c7881d70100 0x8b6ec78f103ae020 0x4460387001de0001 0x088c070e003bc000

def z604 : W := mkw 0x0ffff724e4800000 0x01fffee49c900000 0xe0ffff00f0000003 0xfc1fffe01e000000

def z605 : W := mkw 0xc2ffc2fdd03bfe90 0x385ff85fba077fd2 0xb3ffc7fff03fffff 0xf67ff8fffe07ffff

def z606 : W := mkw 0x500008db0b77c1c0 0xca00011b616ef838 0x1e0000ff0fffc1c0 0x03c0001fe1fff838

def z607 : W := mkw 0x3fffffefffbdfffa 0x47fffffdfff7bfff 0xffffffffffffffff 0xffffffffffffffff

def z608 : W := mkw 0x427680fdc0334000 0x084ed01fb8066800 0x12ff80fff03fc003 0xe25ff01ffe07f800

def z609 : W := mkw 0x04add7a7fea0d6da 0x4095baf4ffd41adb 0xffffffffffe1ffff 0xfffffffffffc3fff

def z610 : W := mkw 0xd05868db1b7ffbc0 0xfa0b0d1b636fff78 0xdff878ff0fffffc3 0x9bff0f1fe1fffff8

def z611 : W := mkw 0x0fffe26ec9000000 0x01fffc4dd9200000 0x10ff80fff0000003 0xe21ff01ffe000000

def z612 : W := mkw 0x802415b0b4aa3029 0x100482b616954605 0x21e407f0f03e303f 0x443c80fe1e07c607

def z613 : W := mkw 0x0000800450001200 0x000010008a000240 0x01078000f0003e00 0x6020f0001e0007c0

def z614 : W := mkw 0x0489c3867e201048 0x00913870cfc40209 0xb99fc78ffe2031fe 0xf733f8f1ffc4063f

def z615 : W := mkw 0x01ff7e00000c2120 0x003fefc000018424 0xe1ffff00003e31ff 0xfc3fffe00007c63f

def z616 : W := mkw 0x54d96bdb2f77c5da 0xca9b2d7b65eef8bb 0xfef87fff0fffc1ff 0x9fdf0fffe1fff83f

def z617 : W := mkw 0x507e68db0b7fe9c0 0xca0fcd1b616ffd38 0xdffff8ff0fffffc3 0xfbffff1fe1fffff8

def z618 : W := mkw 0x0fdbf74e6d800000 0x01fb7ee9cdb00000 0xfc1bff0f0fc00000 0xbf837fe1e1f80000

def z619 : W := mkw 0x31897e020b4485f0 0xc6312fc0416890be 0xec007f000fc001fc 0x1d800fe001f8003f

def z620 : W := mkw 0xf3ff7e78801fadb0 0x3e7fefcf1003f5b6 0xe3ffff70003fffff 0xfc7fffee0007ffff

def z621 : W := mkw 0x5058685801578180 0x8a0b0d0b002af030 0xc6f8787001ffc1c3 0x98df0f0e003ff838

def z622 : W := mkw 0xd07c7cfb8bffe1e1 0xda0f8f9f717ffc3c 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z623 : W := mkw 0x35ff7f022e1dadfa 0x46bfefe045c3b5bf 0xebffff000e3fffff 0xfd7fffe001c7ffff

def z624 : W := mkw 0x0000009002620040 0x00000012004c4008 0x0c0000f00fc00000 0x0180001e01f80000

def z625 : W := mkw 0x0fffff6eed8c2120 0x01ffffedddb18424 0xfdfffffffffe31ff 0xffbfffffffffc63f

def z626 : W := mkw 0xc07400f9903b7000 0x180e801f32076e00 0x13fc00fff03ff003 0xc27f801ffe07fe00

def z627 : W := mkw 0x8e0081feffe21049 0x11c0103fdffc4209 0x1c0000ffffc00000 0x0380001ffff80000

def z628 : W := mkw 0x31897f0026c485f9 0x06312fe004d890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z629 : W := mkw 0x01db620000000000 0x003b6c4000000000 0x001b800000000000 0xa003700000000000

def z630 : W := mkw 0x0dad7722ad800000 0x01b5aee455b00000 0xece47ff0ffc00003 0x5d9c8ffe1ff80000

def z631 : W := mkw 0x802415b0b4aa3000 0x100482b616954600 0xede47ff0fffe3003 0x5dbc8ffe1fffc600

def z632 : W := mkw 0x54d9ebdf6f77c1c0 0xca9b3d7bedeef838 0xfeffffffffffc1c3 0xffdffffffffff838

def z633 : W := mkw 0xc27600f9803b6800 0x384ec01f30076d00 0x12f800ff003fc003 0x825f001fe007f800

def z634 : W := mkw 0xc22680b5d03b7a00 0x3844d016ba076f40 0x03078000f03ffe00 0x6060f0001e07ffc0

def z635 : W := mkw 0x802401b0b62a3048 0x1004803616c54609 0xa9e447f0fe3e31ff 0x553c88fe1fc7c63f

def z636 : W := mkw 0x4ffff7ffefe24040 0xc9fffefffdfc4808 0xfcffffffffc00003 0xff9ffffffff80000

def z637 : W := mkw 0xc27681fdf6fb7a49 0x384ed03fbedf6f49 0x1fff80fffffffe03 0xe3fff01fffffffc0

def z638 : W := mkw 0x50587ddb2ff7c1e9 0xca0b0fbb65fef83d 0xfef87fff0fffc1ff 0x9fdf0fffe1fff83f

def z639 : W := mkw 0x00001c0000c40121 0x0000038000188024 0x4400380001c00000 0x0880070000380000

def z640 : W := mkw 0xb1ff7e90127fbdf9 0x163fefd2024ff7bf 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z641 : W := mkw 0x0024142080800000 0x0004828410100000 0x4460387001c00001 0x088c070e00380000

def z642 : W := mkw 0x86a78324f4083e1a 0x30d4f0649e8107c3 0x21078700f0003e3c 0x6420f0e01e0007c7

def z643 : W := mkw 0x80241d30a6ce2169 0x100483a614d9c42d 0xec607f700fde01fd 0x1d8c0fee01fbc03f

def z644 : W := mkw 0x0faff726ed800000 0x01f5fee4ddb00000 0xec07ff00ffc00000 0x7d80ffe01ff80000

def z645 : W := mkw 0x000000810220c0c0 0x4000001020441818 0x020000000021c1c0 0x0040000000043838

def z646 : W := mkw 0x0000000000000000 0x0000000000000000 0x039f80000021fe02 0xe073f00000043fc0

def z647 : W := mkw 0x5458e9df7f77d3ca 0xca8b1d3befeefa79 0xdef878ffffffc1c3 0x9bdf0f1ffffff838

def z648 : W := mkw 0x100868830b64c1c0 0xc2010d10616c9838 0xde98788f0fe1c1c2 0x9bd30f11e1fc3838

def z649 : W := mkw 0x0050000000110000 0x000a000000022000 0x02f80000003fc003 0x805f00000007f800

def z650 : W := mkw 0x2181160000000430 0x043022c000000086 0x200007000000003c 0x040000e000000007

def z651 : W := mkw 0x0052000000110800 0x000a400000022100 0x021b80000001ce00 0xa0437000000039c0

def z652 : W := mkw 0x80001d9036ee3169 0x100003b206ddc62d 0xed007f000ffe31fc 0x1da00fe001ffc63f

def z653 : W := mkw 0x0000080002440140 0x0000010000488028 0xcc0078000fc001c0 0x19800f0001f80038

def z654 : W := mkw 0x80241d20b6cc3169 0x100483a416d9862d 0xed047f00ffc031fc 0x5da08fe01ff8063f

def z655 : W := mkw 0xc6ffc3fffc3b7a00 0x38dff87fff876f40 0xbbffc7fffe3ffe03 0xf77ff8ffffc7ffc0

def z656 : W := mkw 0x0e89c3efffa0d6da 0x41d1387dfff41adb 0xbf9fc7ffffe1fffe 0xf7f3f8fffffc3fff

def z657 : W := mkw 0x0ff7b76ce5800000 0x01fef6ed9cb00000 0x6467bf70f1c00001 0x6c8cf7ee1e380000

def z658 : W := mkw 0x1008680000048180 0x02010d0000009030 0xc0007800000001c0 0x18000f0000000038

def z659 : W := mkw 0x0026000000082800 0x0004c00000010500 0x0107800000003e00 0x6020f000000007c0

def z660 : W := mkw 0x0024000000082000 0x0004800000010400 0x01e40000003e3003 0x403c80000007c600

def z661 : W := mkw 0x8000003080c20001 0x1000000610184000 0x0400007001c00000 0x0080000e00380000

def z662 : W := mkw 0x0000800540004200 0x00001000a8000840 0x121b800f0001ce00 0xa2437001e00039c0

def z663 : W := mkw 0x71ff7e91027fedf0 0xce3fefd2204ffdbe 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z664 : W := mkw 0x44d9c3df7e33d6da 0x489b387befc67adb 0xbbffc7fffe3fffff 0xf77ff8ffffc7ffff

def z665 : W := mkw 0x0e76816eed800000 0x01ced02dddb00000 0x1cff80ffffc00003 0xe39ff01ffff80000

def z666 : W := mkw 0x005860cb0b20c0c0 0x400b0c1961641818 0xdef878ff0fe1c1c3 0x9bdf0f1fe1fc3838

def z667 : W := mkw 0xa1a71fb0b6ee3d79 0x1434e3f616ddc7af 0xede7fff0fffe3fff 0x7dbcfffe1fffc7ff

def z668 : W := mkw 0x0276006880000000 0x004ec00d10000000 0x0060007000000001 0x000c000e00000000

def z669 : W := mkw 0x75ffffdf7f7ffffa 0xcebffffbefefffff 0xffffffffffffffff 0xffffffffffffffff

def z670 : W := mkw 0x3152200000110800 0x062a440000022100 0x0000000000000000 0x0000000000000000

def z671 : W := mkw 0xcfffffffffff7b69 0x39ffffffffffef6d 0xffffffffffffffff 0xffffffffffffffff

def z672 : W := mkw 0x105868020b5581c0 0xc20b0d00416ab038 0xcef878000fffc1c3 0x99df0f0001fff838

def z673 : W := mkw 0x0000000000000000 0x0000000000000000 0xa1844700002031fe 0x543088e00004063f

def z674 : W := mkw 0x5058604b0911c080 0xca0b0c0961223810 0xdef878ff0fc1c003 0x9bdf0f1fe1f83800

def z675 : W := mkw 0xcffff7ffffbbfeda 0x79fffefffff77fdb 0xffffffffffffffff 0xffffffffffffffff

def z676 : W := mkw 0xc27ee0ffd93b7a00 0x384fdc1ffb276f40 0xdffff8fffffffe03 0xfbffff1fffffffc0

def z677 : W := mkw 0x3000000000118c90 0x0600000000023192 0x020000000001ce00 0x00400000000039c0

def z678 : W := mkw 0x80241520b4883029 0x100482a416910605 0xede47ff0ffc0303f 0x5dbc8ffe1ff80607

def z679 : W := mkw 0xd0743c7881df2121 0x9a0e878f103be424 0x4460387001de0001 0x088c070e003bc000

def z680 : W := mkw 0xd27efdfffffffbe9 0xfa4fdfbfffffff7d 0xffffffffffffffff 0xffffffffffffffff

def z681 : W := mkw 0x1050280000150100 0x020a05000002a020 0x40603800001e0001 0x080c07000003c000

def z682 : W := mkw 0x802415b0b6e21049 0x100482b616dc4209 0xece47ff0ffc00003 0x5d9c8ffe1ff80000

def z683 : W := mkw 0x8fa79fb4f6ee3169 0x11f4f3f69eddc62d 0xede7fff0fffe31ff 0x7dbcfffe1fffc63f

def z684 : W := mkw 0x505008d90277c1c0 0xca0a011b204ef838 0x12f800ff003fc1c3 0x825f001fe007f838

def z685 : W := mkw 0x505860db0933c080 0xca0b0c1b61267810 0x12f800ff003fc003 0x825f001fe007f800

def z686 : W := mkw 0x80241cb092ee3169 0x10048396125dc62d 0x4560387001fe31fd 0x08ac070e003fc63f

def z687 : W := mkw 0x05fff7877e20d6da 0x40bffef0efc41adb 0xfbffff8ffe21ffff 0xff7ffff1ffc43fff

def z688 : W := mkw 0x040081877e20d6da 0x40801030efc41adb 0x1b00008ffe21fffc 0x03600011ffc43fff

def z689 : W := mkw 0x01a7160000000000 0x0034e2c000000000 0x2007870000000000 0x6400f0e000000000

def z690 : W := mkw 0x10000800024481c0 0xc200010000489038 0x00000000000001c0 0x0000000000000038

def z691 : W := mkw 0x0d897f022fc40169 0x01b12fe045f8802d 0xec007f000fc001fc 0x1d800fe001f8003f

def z692 : W := mkw 0x1008600209008080 0xc2010c0041201010 0x0000000000000000 0x0000000000000000

def z693 : W := mkw 0x8ffff76efd883029 0x11fffeeddfb10605 0xfdffffffffc0303f 0xffbffffffff80607

def z694 : W := mkw 0x80241db1b6eef7fb 0x500483b636dddeff 0xefe47ff0ffffffff 0x5dfc8ffe1fffffff

def z695 : W := mkw 0x0400800748004202 0x40801000e9000840 0x1000000f00000000 0x02000001e0000000

def z696 : W := mkw 0x0b763568a5800000 0x016ec6ad14b00000 0xece47ff0ffc00003 0x5d9c8ffe1ff80000

def z697 : W := mkw 0x30760800001dadb0 0x060ec1000003b5b6 0x03ff8000003fffff 0xe07ff0000007ffff

def z698 : W := mkw 0x800009b0b6ee3169 0x1000013616ddc62d 0x0d0000f0fffe31fc 0x01a0001e1fffc63f

def z699 : W := mkw 0x54d9e3cf7f31d6da 0xca9b3c79efe63adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z700 : W := mkw 0x0e008124e4800000 0x01c010249c900000 0x00000000f0000000 0x000000001e000000

def z701 : W := mkw 0x048183877e20565a 0x40903070efc40acb 0x3907878ffe003e3c 0x6720f0f1ffc007c7

def z702 : W := mkw 0x01ff764a09000000 0x003feec941200000 0xfcffffff0fc00003 0xff9fffffe1f80000

def z703 : W := mkw 0x4200804d40004200 0x28401009a8000840 0x1000000f00000000 0x02000001e0000000

def z704 : W := mkw 0x807600b0903b3800 0x100ec01612076700 0x03ff80f0f03ffe03 0xe07ff01e1e07ffc0

def z705 : W := mkw 0x000840831a20d6da 0x4001081063441adb 0x9b98408f0e21fffe 0x93730811e1c43fff

def z706 : W := mkw 0xcfffe2ffd93b7a00 0x39fffc5ffb276f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z707 : W := mkw 0xd05868db1b77d1c9 0xda0b0d1b636efa39 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z708 : W := mkw 0x1489e3877f20d6da 0xc2913c70efe41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z709 : W := mkw 0x80241db1b6ee736b 0x500483b636ddce6d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z710 : W := mkw 0xb3ff7e20801dadb0 0x367fefc41003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z711 : W := mkw 0x8fdbeade5b6e3169 0x11fb7d5bcb6dc62d 0x111b800f003e31fc 0xa2237001e007c63f

def z712 : W := mkw 0x00ff5e00001dadb0 0x001febc00003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z713 : W := mkw 0x31ff7e00001dadb0 0x063fefc00003b5b6 0x231f8700003ffffc 0xe463f0e00007ffff

def z714 : W := mkw 0x0ffff76eed882000 0x01fffeedddb10400 0xfdfffffffffe3003 0xffbfffffffffc600

def z715 : W := mkw 0x405860db0b33c0c0 0x480b0c1b61667818 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z716 : W := mkw 0xf376a0fdd03b7a00 0x3e6ed41fba076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z717 : W := mkw 0x0f00b56eed800000 0x01e016adddb00000 0x5c0038ffffc00000 0x0b80071ffff80000

def z718 : W := mkw 0x405868db0b664140 0xc80b0d1b616cc828 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z719 : W := mkw 0x00894a0000048590 0x00112940000090b2 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z720 : W := mkw 0x048183857620565a 0x00903070aec40acb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z721 : W := mkw 0x35897f022c0485b0 0x06b12fe0458090b6 0xe8007f000e0001fc 0x1d000fe001c0003f

def z722 : W := mkw 0xd0000891127ff7fb 0xda000112224ffeff 0x03000000003ffffc 0x006000000007ffff

def z723 : W := mkw 0x8ffff76eed882021 0x11fffeedddb10404 0xfcffffffffc00003 0xff9ffffffff80000

def z724 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0xb3ffc7fff03fffff 0xf67ff8fffe07ffff

def z725 : W := mkw 0x06ffd76eec800000 0x00dffaeddd900000 0xfcffffffffc00003 0xff9ffffffff80000

def z726 : W := mkw 0xc0241db1b6ee7169 0xd80483b636ddce2d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z727 : W := mkw 0x30ad5e00001dadb0 0x0615abc00003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z728 : W := mkw 0x50d96adb0b77c5d0 0xca1b2d5b616ef8ba 0xdefbf8ff0fffcfc3 0xbbdf7f1fe1fff9f8

def z729 : W := mkw 0x54d1ab5c7557171a 0x8a9a356b8eaae2e3 0x6567bf70f1de3e3d 0x6cacf7ee1e3bc7c7

def z730 : W := mkw 0x00249524e4800000 0x000492a49c900000 0xfcffffffffc00003 0xff9ffffffff80000

def z731 : W := mkw 0x10894a0000158590 0x021129400002b0b2 0xa39fc700003ffffe 0xf473f8e00007ffff

def z732 : W := mkw 0x0fd9f76eed800000 0x01fb3eedddb00000 0xfcf87fffffc00003 0x9f9f0ffffff80000

def z733 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0xfdffffffffe031ff 0xffbffffffffc063f

def z734 : W := mkw 0x5fa79fb5e6f7c1c0 0xcbf4f3f6bcdef838 0x22078700f03fc1c0 0x6440f0e01e07f838

def z735 : W := mkw 0x1ffff76eed918080 0x03fffeedddb23010 0xfeffffffffc1c003 0xffdffffffff83800

def z736 : W := mkw 0x0fa79724e4882800 0x01f4f2e49c910500 0x21078700f0003e00 0x6420f0e01e0007c0

def z737 : W := mkw 0xc0000891126e7369 0x38000112224dce6d 0x01000000003e31fc 0x002000000007c63f

def z738 : W := mkw 0x8fa79724e4882800 0x31f4f2e49c910500 0x20078700f0000000 0x6400f0e01e000000

def z739 : W := mkw 0x0058616aad800000 0x000b0c2d55b00000 0xdcf878ffffc00003 0x9b9f0f1ffff80000

def z740 : W := mkw 0x922ee826db4cbbc0 0xf245dd04db699778 0xcd07f800ffc03fc0 0x79a0ff001ff807f8

def z741 : W := mkw 0xf0000891127ffff0 0xfe000112224ffffe 0x03000000003ffffc 0x006000000007ffff

def z742 : W := mkw 0x50d96adb0b77c1c0 0xca1b2d5b616ef838 0xfeffffff0fffc1c3 0xffdfffffe1fff838

def z743 : W := mkw 0xcd8977933dbb7a00 0x39b12ef267b76f40 0xef007f000ffffe00 0x1de00fe001ffffc0

def z744 : W := mkw 0x427680cd50397a00 0x284ed019aa072f40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z745 : W := mkw 0xc0768095503b7a00 0x380ed012aa076f40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z746 : W := mkw 0xb1ff7e20809dadb1 0x163fefc41013b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z747 : W := mkw 0x0b7634e993a0d6da 0x416ec69d32741adb 0x4760387001e1fffd 0x08ec070e003c3fff

def z748 : W := mkw 0x0fadf76eed800000 0x01f5beedddb00000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z749 : W := mkw 0x0dfd776aad800000 0x01bfaeed55b00000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z750 : W := mkw 0xc6ff437aae1bacda 0x78dfe86f55c3759b 0xa86047700e1e01fd 0x150c08ee01c3c03f

def z751 : W := mkw 0x8fa79724f4883a29 0x31f4f2e49e910745 0x21078700f0003e3c 0x6420f0e01e0007c7

def z752 : W := mkw 0x82269524f4883a00 0x3044d2a49e910740 0x21078700f0003e00 0x6420f0e01e0007c0

def z753 : W := mkw 0xd07c756bbd99f0a9 0xda0f8ead77b33e15 0x331c070ff001f03c 0xc66380e1fe003e07

def z754 : W := mkw 0x505868db1b77d3ca 0xca0b0d1b636efa79 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z755 : W := mkw 0xb1db63b0b6f39cd9 0x163b6c7616de739b 0x0e1b80f0ffc1ce00 0xa1c3701e1ff839c0

def z756 : W := mkw 0xc276807dc01b6a00 0x384ed00fb8036d40 0x12ff80fff01fce03 0xe25ff01ffe03f9c0

def z757 : W := mkw 0x8e0081ffffe2524b 0x51c0103ffffc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z758 : W := mkw 0x0fa79724e4882020 0x01f4f2e49c910404 0x21078700f000303c 0x6420f0e01e000607

def z759 : W := mkw 0x0058604a09110000 0x000b0c0941222000 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z760 : W := mkw 0x005860da09220000 0x000b0c1b41244000 0xdcf878ff0ffe0003 0x9b9f0f1fe1ffc000

def z761 : W := mkw 0x31ff7e48011dadb0 0x063fefc90023b5b6 0xe7ffff7001ffffff 0xfcffffee003fffff

def z762 : W := mkw 0xbb763c7881df2921 0x176ec78f103be524 0x4460387001de0001 0x088c070e003bc000

def z763 : W := mkw 0x0e50a16eed800000 0x01ca142dddb00000 0x5c6038ffffc00001 0x0b8c071ffff80000

def z764 : W := mkw 0x00241db0a6ee2160 0x000483b614ddc42c 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z765 : W := mkw 0x505868db0b77c7d2 0xca0b0d1b616ef8fa 0xdef878ff0fffcfc3 0x9bdf0f1fe1fff9f8

def z766 : W := mkw 0x802415b0b6aa3048 0x100482b616d54609 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z767 : W := mkw 0x802409b0b66e3148 0x1004813616cdc629 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z768 : W := mkw 0x505028db0b77c1c0 0xca0a051b616ef838 0x5e6038ff0fffc1c1 0x0bcc071fe1fff838

def z769 : W := mkw 0xc60081fffee2524b 0x78c0103fffdc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z770 : W := mkw 0x21ff56000019acb0 0x043feac000033596 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z771 : W := mkw 0x00ad42000008a490 0x0015a84000011492 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z772 : W := mkw 0x80241d20b48c3129 0x100483a416918625 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z773 : W := mkw 0x0489c3077e00d6da 0x40913860efc01adb 0xbb1fc70ffe01fffc 0xf763f8e1ffc03fff

def z774 : W := mkw 0x0008c1877e20d2c8 0x40011830efc41a59 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z775 : W := mkw 0x4058605a09130000 0x080b0c0b41226000 0xdcf878ff0fde0003 0x9b9f0f1fe1fbc000

def z776 : W := mkw 0x61a716db0b6a6c70 0xcc34e2db616d4d8e 0x3d0787ff0fc03e3c 0x67a0f0ffe1f807c7

def z777 : W := mkw 0x0024808550287200 0x00049010aa050e40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z778 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0xdc6078ff0fde01c1 0x1b8c0f1fe1fbc038

def z779 : W := mkw 0x715a68db0b77c9c0 0xce2b4d1b616ef938 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z780 : W := mkw 0x3ffff76eed99ac90 0x07fffeedddb33592 0xfffffffffffffe03 0xffffffffffffffc0

def z781 : W := mkw 0x84adde37c8cee7b3 0x5095bbc6f919dcf6 0x567bb87f01dfce01 0xaacf770fe03bf9c0

def z782 : W := mkw 0x0c89c3877fa0d6da 0x41913870eff41adb 0xbf9fc78fffe1fffe 0xf7f3f8f1fffc3fff

def z783 : W := mkw 0x0489c3077c00d69a 0x40913860ef801ad3 0xb39fc70ff021fffe 0xf673f8e1fe043fff

def z784 : W := mkw 0xa5a79724f4883e3b 0x14b4f2e49e9107c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z785 : W := mkw 0x0b76b56ce5800000 0x016ed6ad9cb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z786 : W := mkw 0x0f76b56eed800000 0x01eed6adddb00000 0x5cffb8ffffc00003 0xeb9ff71ffff80000

def z787 : W := mkw 0x0ffff76eed882800 0x01fffeedddb10500 0xfdffffffffc03e03 0xffbffffffff807c0

def z788 : W := mkw 0x505028d903774140 0x8a0a051b206ee828 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z789 : W := mkw 0x50d96adb1b77d7da 0xca1b2d5b636efafb 0xffffffff0fffffff 0xffffffffe1ffffff

def z790 : W := mkw 0x2fa79724f4883e3a 0x05f4f2e49e9107c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z791 : W := mkw 0xc0000891127ffffb 0x78000112224fffff 0x03000000003ffffc 0x006000000007ffff

def z792 : W := mkw 0x505860db0933c080 0xca0b0c1b61267810 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z793 : W := mkw 0x0489c2875820d692 0x40913850eb041ad2 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z794 : W := mkw 0x35897f022f4485fa 0xc6b12fe045e890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z795 : W := mkw 0x0489e3877f20d6da 0x40913c70efe41adb 0xff9fff8fffe1fffe 0xfff3fff1fffc3fff

def z796 : W := mkw 0x107e7c00001da9a0 0x020fcf800003b534 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z797 : W := mkw 0x34894b022e0485fa 0x4691296045c090bf 0xa80047000e0001fc 0x150008e001c0003f

def z798 : W := mkw 0x0ffff76eed800410 0x01fffeedddb00082 0xfdffffffffc03e3f 0xffbffffffff807c7

def z799 : W := mkw 0xf389fefdd026d7b0 0x3e713fdfba04daf6 0xf0007ffff00001fc 0x1e000ffffe00003f

def z800 : W := mkw 0x2ffff76eed992c30 0x05fffeedddb32586 0xfffffffffffffe3f 0xffffffffffffffc7

def z801 : W := mkw 0x01ff776aad800000 0x003feeed55b00000 0xfcffffffffc00003 0xff9ffffffff80000

def z802 : W := mkw 0x400848db0b66c1c0 0xc801091b616cd838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z803 : W := mkw 0x705868db0b77c5f0 0xce0b0d1b616ef8be 0xdef878ff0fffc1ff 0x9bdf0f1fe1fff83f

def z804 : W := mkw 0x4e0081ffffe2524a 0xc9c0103ffffc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z805 : W := mkw 0x5058685b0b57c1c0 0xca0b0d0b616af838 0xde78787f0fdfc1c1 0x9bcf0f0fe1fbf838

def z806 : W := mkw 0x71db6adb0b77cdd0 0xce3b6d5b616ef9ba 0xffffffff0fffffff 0xffffffffe1ffffff

def z807 : W := mkw 0x0076000000192800 0x000ec00000032500 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z808 : W := mkw 0xc22680b5d03b7a00 0x3844d016ba076f40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z809 : W := mkw 0x42529d4d66d54b69 0x284a53a9acdaa96d 0xfe1bff0f0fc1cffc 0xbfc37fe1e1f839ff

def z810 : W := mkw 0x505868da0b770140 0x8a0b0d1b416ee028 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z811 : W := mkw 0x0d89e3877f20d6da 0x41b13c70efe41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z812 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0x5e7838ff0fdfc001 0x8bcf071fe1fbf800

def z813 : W := mkw 0x31ff62000019ac90 0x063fec4000033592 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z814 : W := mkw 0x0000808550205200 0x00001010aa040a40 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z815 : W := mkw 0x0489c3977e22d6da 0x40913872efc45adb 0xbbffc7fffe3fffff 0xf77ff8ffffc7ffff

def z816 : W := mkw 0x1ffff76eed808080 0xc3fffeedddb01010 0xfcffffffffc00003 0xff9ffffffff80000

def z817 : W := mkw 0x0489c3066e0084da 0x40913860cdc0109b 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z818 : W := mkw 0x3576bd877e3d7b6a 0x46aed7b0efc7af6d 0x5860388ffe1e0001 0x0b0c0711ffc3c000

def z819 : W := mkw 0x80241db1b6ee7169 0x100483b636ddce2d 0xfffc7ffffffff1ff 0xdfff8ffffffffe3f

def z820 : W := mkw 0x0489c3067c00969a 0x00913860cf8012d3 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z821 : W := mkw 0x0ffff76eed808492 0x41fffeedddb01092 0xfcffffffffc00003 0xff9ffffffff80000

def z822 : W := mkw 0xd0000891127ff1c0 0xda000112224ffe38 0x03000000003ff1c0 0x006000000007fe38

def z823 : W := mkw 0x31f73e00001dadb0 0x063ee7c00003b5b6 0x6367bf00003ffffd 0x6c6cf7e00007ffff

def z824 : W := mkw 0x03fff66ec9000000 0x007ffecdd9200000 0xfcffffffffc00003 0xff9ffffffff80000

def z825 : W := mkw 0x0b7ef46ec9800000 0x016fde8dd9300000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z826 : W := mkw 0xf0000891127ffdf9 0xde000112224fffbf 0x03000000003ffffc 0x006000000007ffff

def z827 : W := mkw 0xc0000891127f7b40 0x38000112224fef68 0x03000000003fffc0 0x006000000007fff8

def z828 : W := mkw 0x01ff76000019ac90 0x003feec000033592 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z829 : W := mkw 0x06ffe36eed000000 0x00dffc6ddda00000 0xfcffffffffc00003 0xff9ffffffff80000

def z830 : W := mkw 0x405868db0b774140 0x080b0d1b616ee828 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z831 : W := mkw 0xd0000891127ffbe9 0xfa000112224fff7d 0x03000000003ffffc 0x006000000007ffff

def z832 : W := mkw 0x4489c3977e62d6da 0xc8913872efcc5adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z833 : W := mkw 0x007c606a89000000 0x000f8c0d51200000 0xdcfc78ffffc00003 0xdb9f8f1ffff80000

def z834 : W := mkw 0x3bff7e20809dadb0 0x077fefc41013b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z835 : W := mkw 0x00d9420000118490 0x001b284000023092 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z836 : W := mkw 0x5058685a09578180 0x8a0b0d0b412af030 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z837 : W := mkw 0x0050808550315200 0x000a1010aa062a40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z838 : W := mkw 0x80241cb0926e3160 0x10048396124dc62c 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z839 : W := mkw 0x0458e14e6d000000 0x008b1c29cda00000 0xdcf878ffffc00003 0x9b9f0f1ffff80000

def z840 : W := mkw 0x0e00956eed800000 0x01c012adddb00000 0xfc007fffffc00000 0x1f800ffffff80000

def z841 : W := mkw 0xc60081ffff62524a 0xf8c0103fffec4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z842 : W := mkw 0x505868db1b77d1c0 0xca0b0d1b636efa38 0xdffc78fffffff1c3 0xdbff8f1ffffffe38

def z843 : W := mkw 0x8fa79724f4883000 0x11f4f2e49e910600 0x21078700f0003000 0x6420f0e01e000600

def z844 : W := mkw 0x525a68db0b77c9c0 0xea4b4d1b616ef938 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z845 : W := mkw 0xc0000891126e7169 0xd8000112224dce2d 0x01000000003e31fc 0x002000000007c63f

def z846 : W := mkw 0x0e08e16eed800000 0x01c11c2dddb00000 0xdc0078ffffc00000 0x1b800f1ffff80000

def z847 : W := mkw 0xd276a0fdd13b7a00 0xba4ed41fba276f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z848 : W := mkw 0x505868db0937c180 0x0a0b0d1b6126f830 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z849 : W := mkw 0x0089c3857620d6d8 0x00113870aec41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z850 : W := mkw 0x0000089102664140 0x00000112204cc828 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z851 : W := mkw 0x01ff7e00001d2920 0x003fefc00003a524 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z852 : W := mkw 0x500848930a77c1c0 0xca010912614ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z853 : W := mkw 0x500008911277d1c8 0xca000112224efa39 0x03000000003ff1fc 0x006000000007fe3f

def z854 : W := mkw 0x0489c3867e2094d8 0x00913870cfc4129b 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z855 : W := mkw 0x840081977e62524b 0x50801032efcc4a49 0x1800008ffe000000 0x03000011ffc00000

def z856 : W := mkw 0x0489c3066c000000 0x00913860cd800000 0xfcffffffffc00003 0xff9ffffffff80000

def z857 : W := mkw 0xce0081ffffa2524a 0x79c0103ffff44a49 0x1c0000ffffc00000 0x0380001ffff80000

def z858 : W := mkw 0xd0000891127fffda 0xfa000112224ffffb 0x03000000003ffffc 0x006000000007ffff

def z859 : W := mkw 0x31db7e00001dadb0 0x063b6fc00003b5b6 0xe31bff00003ffffc 0xbc637fe00007ffff

def z860 : W := mkw 0x0f89f76eed800000 0x01f13eedddb00000 0xfc9fffffffc00002 0xff93fffffff80000

def z861 : W := mkw 0x31763c00001d2920 0x062ec7800003a524 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z862 : W := mkw 0x80261db0b6ee3969 0x1004c3b616ddc72d 0xede7fff0fffe3fff 0x7dbcfffe1fffc7ff

def z863 : W := mkw 0xc27680fdd23b7a48 0x384ed01fba476f49 0x13ff80fff03fffff 0xe27ff01ffe07ffff

def z864 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0xfc607fffffc00001 0x1f8c0ffffff80000

def z865 : W := mkw 0x00241d90366e3168 0x000483b206cdc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z866 : W := mkw 0x80241db1b6ee7369 0x100483b636ddce6d 0xefe47ff0ffffffff 0x5dfc8ffe1fffffff

def z867 : W := mkw 0xc276807dd01b7a00 0x384ed00fba036f40 0x137f807ff01ffe01 0xe26ff00ffe03ffc0

def z868 : W := mkw 0x405008db0b774140 0xc80a011b616ee828 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z869 : W := mkw 0x840081b7fe22524a 0x50801036ffc44a49 0x180000fffe000000 0x0300001fffc00000

def z870 : W := mkw 0x405860db0b734040 0xc80b0c1b616e6808 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z871 : W := mkw 0x80241db0b6ee3169 0x100483b616ddc62d 0xec607ff0ffde01fd 0x1d8c0ffe1ffbc03f

def z872 : W := mkw 0x2ffff76eed882820 0x05fffeedddb10504 0xfcffffffffc00003 0xff9ffffffff80000

def z873 : W := mkw 0x500868db0b66c1c0 0xca010d1b616cd838 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z874 : W := mkw 0x0e00816eed800000 0x01c0102dddb00000 0xdce078ffffc00003 0x1b9c0f1ffff80000

def z875 : W := mkw 0x21f71e00001d2d30 0x043ee3c00003a5a6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z876 : W := mkw 0x0489c3877e20d6da 0x40913870efc41adb 0x331f870ff021fffc 0xe663f0e1fe043fff

def z877 : W := mkw 0x00241da0b6ac3168 0x000483b416d5862d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z878 : W := mkw 0x5dd96adb0b77c1c0 0xcbbb2d5b616ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z879 : W := mkw 0x3ffff76eed910800 0x07fffeedddb22100 0xfcffffffffc00003 0xff9ffffffff80000

def z880 : W := mkw 0x04fdf76eed800000 0x009fbeedddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z881 : W := mkw 0x35ff7e02081dadb2 0x46bfefc04103b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z882 : W := mkw 0xcb763c7881df2921 0x396ec78f103be524 0x4460387001de0001 0x088c070e003bc000

def z883 : W := mkw 0x505868db09774100 0x8a0b0d1b612ee820 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z884 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0x127b80fff01fce01 0xa24f701ffe03f9c0

def z885 : W := mkw 0x0489c3877e20d6da 0x40913870efc41adb 0xffffffffffe1ffff 0xfffffffffffc3fff

def z886 : W := mkw 0x2ffff76eed800430 0x05fffeedddb00086 0xfcffffffffc0003f 0xff9ffffffff80007

def z887 : W := mkw 0x0ffff76eed800a00 0x21fffeedddb00140 0xfcffffffffc00e03 0xff9ffffffff801c0

def z888 : W := mkw 0x82261db0b6ee3969 0x3044c3b616ddc72d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z889 : W := mkw 0x71ff7e48011dadb0 0x8e3fefc90023b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z890 : W := mkw 0x3d897f022fc485f0 0xc7b12fe045f890be 0xec007f000fc001fc 0x1d800fe001f8003f

def z891 : W := mkw 0x427680fdd0335200 0x084ed01fba066a40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z892 : W := mkw 0xf1763c7881df2921 0x9e2ec78f103be524 0x4460387001de0001 0x088c070e003bc000

def z893 : W := mkw 0xc27680fdd27b7a40 0x384ed01fba4f6f48 0x1fff80fffffffe03 0xe3fff01fffffffc0

def z894 : W := mkw 0x33ff7e68801dadb0 0x067fefcd1003b5b6 0xe3ffff70003fffff 0xfc7fffee0007ffff

def z895 : W := mkw 0x31ff7e0000ddadb1 0x063fefc0001bb5b6 0xe7ffff0001ffffff 0xfcffffe0003fffff

def z896 : W := mkw 0x000008911266d7da 0x40000112224cdafb 0x03000000003ffffc 0x006000000007ffff

def z897 : W := mkw 0x31ff7e02091dadb0 0xc63fefc04123b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z898 : W := mkw 0x3fdbe24f4911ce92 0x47fb7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z899 : W := mkw 0xc27680fdd17b7a00 0xb84ed01fba2f6f40 0x17ff80fff1fffe03 0xe2fff01ffe3fffc0

def z900 : W := mkw 0xe37694fdd03b7a20 0x3c6ed29fba076f44 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z901 : W := mkw 0x31ff7e02081dadb0 0x063fefc04103b5b6 0xfbffff8f0e3fffff 0xff7ffff1e1c7ffff

def z902 : W := mkw 0xb0000891127ffffb 0x56000112224fffff 0x03000000003ffffc 0x006000000007ffff

def z903 : W := mkw 0x3ffff76eed99acb0 0x07fffeedddb33596 0xffffffffffc1fe3f 0xfffffffffff83fc7

def z904 : W := mkw 0x705868db0b77cdd0 0xce0b0d1b616ef9ba 0xdef878ff0fffcfc3 0x9bdf0f1fe1fff9f8

def z905 : W := mkw 0x005008d802660140 0x000a011b004cc028 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z906 : W := mkw 0x0e7ee16eed800000 0x01cfdc2dddb00000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z907 : W := mkw 0x7fdbe24f4911ce90 0x2ffb7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z908 : W := mkw 0x3589e3877e20d6da 0x46b13c70efc41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z909 : W := mkw 0x400008d902664140 0x0800011b204cc828 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z910 : W := mkw 0x8b261db0b6ee3169 0x1164c3b616ddc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z911 : W := mkw 0x80241d30b6ce3169 0x100483a616d9c62d 0xed647f70ffde31fd 0x5dac8fee1ffbc63f

def z912 : W := mkw 0x0058684a09040100 0x000b0d0941208020 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z913 : W := mkw 0x0ff7976ce4800000 0x01fef2ed9c900000 0xfcffffffffc00003 0xff9ffffffff80000

def z914 : W := mkw 0x84249524f488322b 0x108492a49e910645 0x21040700f000303c 0x442080e01e000607

def z915 : W := mkw 0xc25280dd503b7a00 0x384a501baa076f40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z916 : W := mkw 0x0ffff76eed808080 0x01fffeedddb01010 0xfeffffffffe1c1c3 0xffdffffffffc3838

def z917 : W := mkw 0x4276806dc0196a00 0x284ed00db8032d40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z918 : W := mkw 0x405000d900334000 0x080a001b20066800 0xdef878ff0fffc003 0x9bdf0f1fe1fff800

def z919 : W := mkw 0x80241db0b6ee3169 0x100483b616ddc62d 0xeffffff0ffffffff 0xfdfffffe1fffffff

def z920 : W := mkw 0x0eadd76eed800000 0x01d5baedddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z921 : W := mkw 0x5058684b0915c180 0xca0b0d096122b830 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z922 : W := mkw 0x0e7cf56eed800000 0x01cf9eadddb00000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z923 : W := mkw 0x8fa79724f4883e1a 0x31f4f2e49e9107c3 0x21078700f0003e3c 0x6420f0e01e0007c7

def z924 : W := mkw 0x440081df7e22524a 0x4880103befc44a49 0x180000fffe000000 0x0300001fffc00000

def z925 : W := mkw 0x000081857620d6da 0x40001030aec41adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z926 : W := mkw 0x71d96adb0b77c5d0 0xce3b2d5b616ef8ba 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z927 : W := mkw 0x31ff7e00015dadb0 0x863fefc0002bb5b6 0xe7ffff0001ffffff 0xfcffffe0003fffff

def z928 : W := mkw 0x00241c00000c2120 0x0004838000018424 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z929 : W := mkw 0x14896b022e0485da 0x42912d6045c090bb 0xe8007f000e0001fc 0x1d000fe001c0003f

def z930 : W := mkw 0xc27694fdd0bb7a00 0x384ed29fba176f40 0x57ffb8fff1fffe03 0xeafff71ffe3fffc0

def z931 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0x5c7bb8ffffc00001 0xab8f771ffff80000

def z932 : W := mkw 0xc27680fdd0fb7a01 0x384ed01fba1f6f40 0x17ff80fff1fffe03 0xe2fff01ffe3fffc0

def z933 : W := mkw 0x73dbe24f4911ce90 0xee7b7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z934 : W := mkw 0x80000891126e736b 0x50000112224dce6d 0x01000000003e31fc 0x002000000007c63f

def z935 : W := mkw 0x0489c3076c00c692 0x40913860ed8018d2 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z936 : W := mkw 0x000848920a660140 0x00010912414cc028 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z937 : W := mkw 0x505868db1b77d3c0 0xca0b0d1b636efa78 0xdff878ff0fffffc3 0x9bff0f1fe1fffff8

def z938 : W := mkw 0x3e00896eed9dadb0 0x07c0112dddb3b5b6 0x1f0000fffffffffc 0x03e0001fffffffff

def z939 : W := mkw 0x01ff7e00000ca5b0 0x003fefc0000194b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z940 : W := mkw 0xc02480b5d03b7a00 0x38049016ba076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z941 : W := mkw 0x822680b5d02a7a00 0x3044d016ba054f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z942 : W := mkw 0x005868db0b66c1c0 0x400b0d1b616cd838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z943 : W := mkw 0x505868db0b77c1e9 0xca0b0d1b616ef83d 0xdef878ff0fffc1ff 0x9bdf0f1fe1fff83f

def z944 : W := mkw 0x0276806cc0000000 0x004ed00d98000000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z945 : W := mkw 0xf3763c7880df2921 0x3e6ec78f101be524 0x4460387001de0001 0x088c070e003bc000

def z946 : W := mkw 0x5058685a0b5781c0 0xca0b0d0b416af038 0xdcf878ff0fde01c3 0x9b9f0f1fe1fbc038

def z947 : W := mkw 0x0058e04e49000000 0x000b1c09c9200000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z948 : W := mkw 0x11ff7e0000158590 0x023fefc00002b0b2 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z949 : W := mkw 0x31db6a00001dadb0 0x063b6d400003b5b6 0xa39fc700003ffffe 0xf473f8e00007ffff

def z950 : W := mkw 0xc27694fdd0bb7a21 0x384ed29fba176f44 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z951 : W := mkw 0x0fffe26ec9000000 0x01fffc4dd9200000 0xdcfff8ffffc00003 0xfb9fff1ffff80000

def z952 : W := mkw 0x0d897f022fc485fb 0x41b12fe045f890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z953 : W := mkw 0x505028db0b774140 0xca0a051b616ee828 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z954 : W := mkw 0x8fa79724e4882021 0x11f4f2e49c910404 0x20078700f0000000 0x6400f0e01e000000

def z955 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0xdffff8ff0fffffc3 0xfbffff1fe1fffff8

def z956 : W := mkw 0x10ff6a00001dad90 0x021fed400003b5b2 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z957 : W := mkw 0xc27694fdd03b7a00 0x384ed29fba076f40 0xf3fffffff03ffe03 0xfe7ffffffe07ffc0

def z958 : W := mkw 0x105868cb0b35c1c0 0x420b0d196166b838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z959 : W := mkw 0x14897f022fc485fb 0xc2912fe045f890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z960 : W := mkw 0x425280dd50335a00 0x284a501baa066b40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z961 : W := mkw 0x80241db0b6ee3b69 0x300483b616ddc76d 0xede47ff0fffe3fff 0x5dbc8ffe1fffc7ff

def z962 : W := mkw 0x0089c2875a20d6d0 0x40113850eb441ada 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z963 : W := mkw 0xd2763c7881df2921 0xba4ec78f103be524 0x4460387001de0001 0x088c070e003bc000

def z964 : W := mkw 0xf0000891127ffff9 0x3e000112224fffff 0x03000000003ffffc 0x006000000007ffff

def z965 : W := mkw 0x1058684a09150100 0x020b0d094122a020 0xdcf878ff0fde0003 0x9b9f0f1fe1fbc000

def z966 : W := mkw 0x80241db0b4ae3120 0x100483b61695c624 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z967 : W := mkw 0xc489c3977e22d6da 0x78913872efc45adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z968 : W := mkw 0xc276806dd0197a00 0x384ed00dba032f40 0x13ff800ff03ffe03 0xe27ff001fe07ffc0

def z969 : W := mkw 0xc20081fdf6225248 0x3840103fbec44a49 0x180000fffe000000 0x0300001fffc00000

def z970 : W := mkw 0x0089c2855220d6da 0x40113850aa441adb 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z971 : W := mkw 0x50d96adb0b77c5d0 0xca1b2d5b616ef8ba 0xfef87fff0fffc1ff 0x9fdf0fffe1fff83f

def z972 : W := mkw 0xc27694fdd03b7a20 0x384ed29fba076f44 0x33ff87fff03ffe3f 0xe67ff0fffe07ffc7

def z973 : W := mkw 0x04894b022e4485da 0x4091296045c890bb 0xec007f000fc001fc 0x1d800fe001f8003f

def z974 : W := mkw 0x0ffff76eed808490 0x01fffeedddb01092 0xfeffffffffc1ce03 0xffdffffffff839c0

def z975 : W := mkw 0x2fa79724e4882820 0x05f4f2e49c910504 0x20078700f0000000 0x6400f0e01e000000

def z976 : W := mkw 0x3ffff76eed918c90 0x07fffeedddb23192 0xffffffffffe1ffff 0xfffffffffffc3fff

def z977 : W := mkw 0xc27680fdd27b7a40 0xf84ed01fba4f6f48 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z978 : W := mkw 0x0076800440192800 0x000ed00088032500 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z979 : W := mkw 0xc27680fdd23b7a40 0x384ed01fba476f48 0x9bffc0fffe3fffc3 0xf37ff81fffc7fff8

def z980 : W := mkw 0x21af5e00000cadb0 0x0435ebc0000195b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z981 : W := mkw 0xafa79724f4883c39 0x15f4f2e49e910787 0x21078700f0003e3c 0x6420f0e01e0007c7

def z982 : W := mkw 0x4000809550335200 0x08001012aa066a40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z983 : W := mkw 0x00741568a4800000 0x000e82ad14900000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z984 : W := mkw 0x0089c20440008490 0x0011384088001092 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z985 : W := mkw 0x827680a5d0397a00 0x304ed014ba072f40 0x13ff808ff03ffe03 0xe27ff011fe07ffc0

def z986 : W := mkw 0xc2761c78801f2920 0x384ec38f1003e524 0x40603870001e0001 0x080c070e0003c000

def z987 : W := mkw 0x31ff7e20809dadb0 0x063fefc41013b5b6 0xe7ffff7001ffffff 0xfcffffee003fffff

def z988 : W := mkw 0x048183857620d6da 0x40903070aec41adb 0x339f878ff021fffe 0xe673f0f1fe043fff

def z989 : W := mkw 0x505028db0b774140 0xca0a051b616ee828 0x5ef838ff0fffc003 0x8bdf071fe1fff800

def z990 : W := mkw 0x04894b022e4485fb 0x4091296045c890bf 0xa80047000e0001fc 0x150008e001c0003f

def z991 : W := mkw 0x0489c3877ee0d6db 0x40913870efdc1adb 0xbf9fc78fffe1fffe 0xf7f3f8f1fffc3fff

def z992 : W := mkw 0x0224956ce4800000 0x004492ad9c900000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z993 : W := mkw 0x0b7e756aad800000 0x016fcead55b00000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z994 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0x131f800ff03ffe00 0xe263f001fe07ffc0

def z995 : W := mkw 0xc376b4fdd03b7a00 0x386ed69fba076f40 0x53ffb8fff03ffe03 0xea7ff71ffe07ffc0

def z996 : W := mkw 0x0489c3877e205248 0x00913870efc40a49 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z997 : W := mkw 0x31897f022fc485f9 0xc6312fe045f890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z998 : W := mkw 0x505868db0b774140 0xca0b0d1b616ee828 0xdcf878ff0fde0003 0x9b9f0f1fe1fbc000

def z999 : W := mkw 0x505868db0b77c5da 0xca0b0d1b616ef8bb 0xdef878ff0fffc1ff 0x9bdf0f1fe1fff83f

def z1000 : W := mkw 0x3d897f022fc485f9 0x07b12fe045f890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z1001 : W := mkw 0xc27680fdd23b7a4a 0x784ed01fba476f49 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1002 : W := mkw 0x3d897f022f8485fa 0x47b12fe045f090bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z1003 : W := mkw 0x3dff7e02091dadb0 0x07bfefc04123b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1004 : W := mkw 0xc276a0fdd13b7a00 0x384ed41fba276f40 0x57ffb8fff1fffe03 0xeafff71ffe3fffc0

def z1005 : W := mkw 0xc40081977e22524a 0x78801032efc44a49 0x1800008ffe000000 0x03000011ffc00000

def z1006 : W := mkw 0x505a68db0b77c9c0 0xca0b4d1b616ef938 0xdefbf8ff0fffcfc3 0xbbdf7f1fe1fff9f8

def z1007 : W := mkw 0x0e76956eed800000 0x01ced2adddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1008 : W := mkw 0x05fff74e6d000000 0x00bffee9cda00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1009 : W := mkw 0x31db6a0000158d90 0x063b6d400002b1b2 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1010 : W := mkw 0x31ff7e00001dadb0 0x063fefc00003b5b6 0xeffffff00fffffff 0xfdfffffe01ffffff

def z1011 : W := mkw 0x10fd7e00001da5b0 0x021fafc00003b4b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1012 : W := mkw 0x31ff7e48001dadb0 0x063fefc90003b5b6 0xf3ffffff003fffff 0xfe7fffffe007ffff

def z1013 : W := mkw 0x105868da0b6681c0 0xc20b0d1b416cd038 0xdcf878ff0ffe01c3 0x9b9f0f1fe1ffc038

def z1014 : W := mkw 0x0ed9e36eed800000 0x01db3c6dddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1015 : W := mkw 0xc22480fdd02a7200 0x3844901fba054e40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1016 : W := mkw 0x500008911277d3c0 0xca000112224efa78 0x03000000003fffc0 0x006000000007fff8

def z1017 : W := mkw 0x7fdbe24f4911cc90 0xcffb7c49e9223992 0x121b800f0001ce00 0xa2437001e00039c0

def z1018 : W := mkw 0x1058684a0b5581c0 0xc20b0d09416ab038 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1019 : W := mkw 0x027ef56eed800000 0x004fdeadddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1020 : W := mkw 0xc27680fdd03b7a29 0x384ed01fba076f45 0x13ff80fff03ffe3f 0xe27ff01ffe07ffc7

def z1021 : W := mkw 0xa3a79724f4883e39 0x3474f2e49e9107c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z1022 : W := mkw 0x000008da0b660140 0x0000011b416cc028 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z1023 : W := mkw 0x002c5522ac800000 0x00058aa455900000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z1024 : W := mkw 0xc25280fdd03b7a00 0x384a501fba076f40 0x131b80fff03ffe00 0xa263701ffe07ffc0

def z1025 : W := mkw 0xd00008911277d3c0 0xfa000112224efa78 0x02000000003fc1c0 0x004000000007f838

def z1026 : W := mkw 0x0ffff76eed910000 0x01fffeedddb22000 0xfeffffffffffc003 0xffdffffffffff800

def z1027 : W := mkw 0xf3763c78815f2920 0xbe6ec78f102be524 0x4460387001de0001 0x088c070e003bc000

def z1028 : W := mkw 0x0ffff76eed800029 0x01fffeedddb00005 0xfcffffffffc0003f 0xff9ffffffff80007

def z1029 : W := mkw 0x31897e00001dadb0 0x06312fc00003b5b6 0xe39fff00003ffffe 0xfc73ffe00007ffff

def z1030 : W := mkw 0x3bff7e6a899dadb0 0x077fefcd5133b5b6 0xffffffff0fffffff 0xffffffffe1ffffff

def z1031 : W := mkw 0x0058685a09460100 0x000b0d0b4128c020 0xdcf878ff0fde0003 0x9b9f0f1fe1fbc000

def z1032 : W := mkw 0x500008db0b77c1c0 0xca00011b616ef838 0xdee078ff0fffc1c3 0x1bdc0f1fe1fff838

def z1033 : W := mkw 0x70000891127ffffa 0xce000112224fffff 0x03000000003ffffc 0x006000000007ffff

def z1034 : W := mkw 0xc07600f9903b7800 0x180ec01f32076f00 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1035 : W := mkw 0x0ff7b76eed800000 0x01fef6edddb00000 0x7c67bfffffc00001 0x6f8cf7fffff80000

def z1036 : W := mkw 0x427680fdc03b6800 0x084ed01fb8076d00 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1037 : W := mkw 0xc0000891127f7169 0x18000112224fee2d 0x03000000003ff1fc 0x006000000007fe3f

def z1038 : W := mkw 0xca7680fdd1bb7a00 0x394ed01fba376f40 0x17ff80fff1fffe03 0xe2fff01ffe3fffc0

def z1039 : W := mkw 0x00241d20a6cc2169 0x000483a414d9842d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1040 : W := mkw 0x3bff7e48011dadb0 0x077fefc90023b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1041 : W := mkw 0x30810a00001dadb0 0x061021400003b5b6 0x23078700003ffffc 0x6460f0e00007ffff

def z1042 : W := mkw 0x51db6adb0b77c1c0 0xca3b6d5b616ef838 0xdefbf8ff0fffc1c3 0xbbdf7f1fe1fff838

def z1043 : W := mkw 0x80000891126e7369 0x10000112224dce6d 0x03000000003ffffc 0x006000000007ffff

def z1044 : W := mkw 0x31af5e00001dadb0 0x0635ebc00003b5b6 0xa39fc700003ffffe 0xf473f8e00007ffff

def z1045 : W := mkw 0x027680edd0397a00 0x004ed01dba072f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1046 : W := mkw 0x0ffff76eed882020 0x01fffeedddb10404 0xfdffffffffc0303f 0xffbffffffff80607

def z1047 : W := mkw 0x105868930a77c1c0 0x420b0d12614ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1048 : W := mkw 0xfb763c78819f2920 0x3f6ec78f1033e524 0x4460387001de0001 0x088c070e003bc000

def z1049 : W := mkw 0x82249524f4883229 0x304492a49e910645 0x21040700f000303c 0x442080e01e000607

def z1050 : W := mkw 0x05fff726ec800000 0x00bffee4dd900000 0xfcffffffffc00003 0xff9ffffffff80000

def z1051 : W := mkw 0x80000990366e3169 0x1000013206cdc62d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1052 : W := mkw 0x0ffff76eed808490 0x01fffeedddb01092 0xfcffffffffc001ff 0xff9ffffffff8003f

def z1053 : W := mkw 0xc25080fdd0335200 0x384a101fba066a40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1054 : W := mkw 0x56dbe24f4911ce92 0xeadb7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z1055 : W := mkw 0xc0241db1b6ee7369 0x380483b636ddce6d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1056 : W := mkw 0x0f7ef56eed800000 0x01efdeadddb00000 0xdcf878ffffc00003 0x9b9f0f1ffff80000

def z1057 : W := mkw 0x4ffff76eed910800 0x29fffeedddb22100 0xfcffffffffc00003 0xff9ffffffff80000

def z1058 : W := mkw 0x7b763c7881df2920 0x8f6ec78f103be524 0x4460387001de0001 0x088c070e003bc000

def z1059 : W := mkw 0xc05080dd503b7a00 0x380a101baa076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1060 : W := mkw 0x80000891126ef1e9 0x50000112224dde3d 0x03000000003ff1fc 0x006000000007fe3f

def z1061 : W := mkw 0x505868d90277c1c0 0x0a0b0d1b204ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1062 : W := mkw 0x8ffff76eed882800 0x31fffeedddb10500 0xfcffffffffc00003 0xff9ffffffff80000

def z1063 : W := mkw 0x008942000019ac90 0x0011284000033592 0xa39fc700003ffffe 0xf473f8e00007ffff

def z1064 : W := mkw 0x2ffff76eed800c10 0x05fffeedddb00182 0xfcffffffffc00e03 0xff9ffffffff801c0

def z1065 : W := mkw 0x00894a00000ca5b0 0x00112940000194b6 0xa39fc700003ffffe 0xf473f8e00007ffff

def z1066 : W := mkw 0x0000808550397a00 0x00001010aa072f40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z1067 : W := mkw 0xd05868db1b77d3c0 0xfa0b0d1b636efa78 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1068 : W := mkw 0x82269524f4883029 0x1044d2a49e910605 0x21078700f000303c 0x6420f0e01e000607

def z1069 : W := mkw 0x04895f022e0485fa 0x40912be045c090bf 0xe8007f000e0001fc 0x1d000fe001c0003f

def z1070 : W := mkw 0x5fdbe24f4911c692 0xcbfb7c49e92238d2 0x121b800f0001ce00 0xa2437001e00039c0

def z1071 : W := mkw 0x505868db1b77d1c8 0xca0b0d1b636efa39 0xdff878ff0ffff1ff 0x9bff0f1fe1fffe3f

def z1072 : W := mkw 0x0ffff76eed99ac90 0x01fffeedddb33592 0xffffffffffffffff 0xffffffffffffffff

def z1073 : W := mkw 0x80001db0b6e61169 0x100003b616dcc22d 0xece07ff0fffe01ff 0x1d9c0ffe1fffc03f

def z1074 : W := mkw 0x807680b5d03b7a00 0x100ed016ba076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1075 : W := mkw 0x31d97e00001585b0 0x063b2fc00002b0b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1076 : W := mkw 0x8489c3977e62d6db 0x50913872efcc5adb 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z1077 : W := mkw 0xce0081ffffe25249 0x39c0103ffffc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z1078 : W := mkw 0x0489c3877f60d6da 0xc0913870efec1adb 0xbf9fc78fffe1fffe 0xf7f3f8f1fffc3fff

def z1079 : W := mkw 0x5b5a68db0b77c1c0 0xcb6b4d1b616ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1080 : W := mkw 0x0000809550225200 0x00001012aa044a40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1081 : W := mkw 0x30d96a00001dadb0 0x061b2d400003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1082 : W := mkw 0x0ffff76eed800612 0x01fffeedddb000c2 0xfcffffffffc00e03 0xff9ffffffff801c0

def z1083 : W := mkw 0x040081877e20524a 0x40801030efc40a49 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z1084 : W := mkw 0x505868db0b77c5d0 0xca0b0d1b616ef8ba 0xdff878ff0fffffff 0x9bff0f1fe1ffffff

def z1085 : W := mkw 0x31ff7e02091dadb0 0x063fefc04123b5b6 0xefffff000fffffff 0xfdffffe001ffffff

def z1086 : W := mkw 0x3ffff76eed808490 0x07fffeedddb01092 0xfcffffffffc00003 0xff9ffffffff80000

def z1087 : W := mkw 0x04249526ec800000 0x008492a4dd900000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z1088 : W := mkw 0x31ff7e4a091dadb0 0x063fefc94123b5b6 0xf3ffff0f003fffff 0xfe7fffe1e007ffff

def z1089 : W := mkw 0x00241db0a6e60169 0x000483b614dcc02d 0xece47ff0fffe01ff 0x5d9c8ffe1fffc03f

def z1090 : W := mkw 0x505868db0b77cbc0 0xea0b0d1b616ef978 0xdef878ff0fffcfc3 0x9bdf0f1fe1fff9f8

def z1091 : W := mkw 0x800009b0b6e61149 0x1000013616dcc229 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1092 : W := mkw 0x0ffff76eed910800 0x01fffeedddb22100 0xfeffffffffc1ce03 0xffdffffffff839c0

def z1093 : W := mkw 0x80241d30a6ce2169 0x100483a614d9c42d 0xece47ff0ffde01ff 0x5d9c8ffe1ffbc03f

def z1094 : W := mkw 0x0dd9f74e6d800000 0x01bb3ee9cdb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1095 : W := mkw 0x31ad7e00000ca5b0 0x0635afc0000194b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1096 : W := mkw 0x80241d30a4ce2121 0x100483a61499c424 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1097 : W := mkw 0x505868db0b77c1c0 0xca0b0d1b616ef838 0xfffc7fff0ffff1ff 0xdfff8fffe1fffe3f

def z1098 : W := mkw 0xa1261db0b6ee3969 0x1424c3b616ddc72d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1099 : W := mkw 0x0258e06ec9000000 0x004b1c0dd9200000 0xdcf878ffffc00003 0x9b9f0f1ffff80000

def z1100 : W := mkw 0x500008911277d3ca 0xca000112224efa79 0x02000000003fc1c0 0x004000000007f838

def z1101 : W := mkw 0x100868930b66c1c0 0xc2010d12616cd838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1102 : W := mkw 0x31af7e00001dadb0 0x0635efc00003b5b6 0xe307ff00003ffffc 0x7c60ffe00007ffff

def z1103 : W := mkw 0x30ff4a00001dadb0 0x061fe9400003b5b6 0xa3ffc700003fffff 0xf47ff8e00007ffff

def z1104 : W := mkw 0x0fafd726ec800000 0x01f5fae4dd900000 0xfcffffffffc00003 0xff9ffffffff80000

def z1105 : W := mkw 0xc25280fdd0335a00 0x384a501fba066b40 0x12fb80fff03fce03 0xa25f701ffe07f9c0

def z1106 : W := mkw 0x54d96adb0b77c5d2 0xca9b2d5b616ef8ba 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1107 : W := mkw 0x400008db0b664140 0xc800011b616cc828 0x5c6038ff0fde0001 0x0b8c071fe1fbc000

def z1108 : W := mkw 0x0489c3876e20c4d0 0x40913870edc4189a 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z1109 : W := mkw 0xc27680fdd27b7a49 0x384ed01fba4f6f49 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1110 : W := mkw 0xc276807cc01b2800 0x384ed00f98036500 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1111 : W := mkw 0xcb76a0fdd13b7a00 0x396ed41fba276f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1112 : W := mkw 0x0ffff76eed800000 0x01fffeedddb00000 0xffffffffffe1fe03 0xfffffffffffc3fc0

def z1113 : W := mkw 0x31f71e00001dadb0 0x063ee3c00003b5b6 0x23ff8700003fffff 0xe47ff0e00007ffff

def z1114 : W := mkw 0x0489c3877c20d690 0x00913870ef841ad2 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z1115 : W := mkw 0x84a59724f4883029 0x1094b2e49e910605 0x21078700f000303c 0x6420f0e01e000607

def z1116 : W := mkw 0x505008d90277c1c0 0xca0a011b204ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1117 : W := mkw 0x008943833e20d4d8 0x4011287067c41a9b 0xbb9fc78ffe21fffe 0xf773f8f1ffc43fff

def z1118 : W := mkw 0x0024156aad800000 0x000482ad55b00000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z1119 : W := mkw 0x0fdbf76eed800000 0x01fb7eedddb00000 0xfc1bffffffc00000 0xbf837ffffff80000

def z1120 : W := mkw 0x440081977e62524a 0xc8801032efcc4a49 0x1800008ffe000000 0x03000011ffc00000

def z1121 : W := mkw 0x0ffff76eed80041a 0x01fffeedddb00083 0xfcffffffffc0003f 0xff9ffffffff80007

def z1122 : W := mkw 0x0e24956eed800000 0x01c492adddb00000 0x5c6038ffffc00001 0x0b8c071ffff80000

def z1123 : W := mkw 0x14894b022e4485da 0xc291296045c890bb 0xa80047000e0001fc 0x150008e001c0003f

def z1124 : W := mkw 0x31ff7e20801dadb0 0x063fefc41003b5b6 0xe3fffff0f03fffff 0xfc7ffffe1e07ffff

def z1125 : W := mkw 0x0489c3857420d69a 0x00913870ae841ad3 0xb39fc78ff021fffe 0xf673f8f1fe043fff

def z1126 : W := mkw 0xd00008911277d1c9 0xda000112224efa39 0x02000000003fc1c0 0x004000000007f838

def z1127 : W := mkw 0x00241db0b6e61148 0x000483b616dcc229 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1128 : W := mkw 0x35897f022ec485fb 0x46b12fe045d890bf 0xec007f000fc001fc 0x1d800fe001f8003f

def z1129 : W := mkw 0x0058614a2d000000 0x000b0c2945a00000 0xfcfc7fffffc00003 0xdf9f8ffffff80000

def z1130 : W := mkw 0x5ffff76eed910000 0x8bfffeedddb22000 0xfcffffffffc00003 0xff9ffffffff80000

def z1131 : W := mkw 0x33763c68801d2920 0x066ec78d1003a524 0x40603870001e0001 0x080c070e0003c000

def z1132 : W := mkw 0x0faff76eed800000 0x01f5feedddb00000 0xfc07ffffffc00000 0x7f80fffffff80000

def z1133 : W := mkw 0xc27680fdd03b7a00 0x384ed01fba076f40 0xdffff8fffffffe03 0xfbffff1fffffffc0

def z1134 : W := mkw 0xc20080fdd03b7a00 0x3840101fba076f40 0x139f80fff03ffe02 0xe273f01ffe07ffc0

def z1135 : W := mkw 0xc20081ffffe25249 0xf840103ffffc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z1136 : W := mkw 0x03fff76ce4800000 0x007ffeed9c900000 0xfcffffffffc00003 0xff9ffffffff80000

def z1137 : W := mkw 0x000008930a664140 0x40000112614cc828 0xdce078ff0ffe01c3 0x1b9c0f1fe1ffc038

def z1138 : W := mkw 0x2ffff76eed88acb0 0x05fffeedddb11596 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1139 : W := mkw 0x8e249524f4883029 0x11c492a49e910605 0x21040700f000303c 0x442080e01e000607

def z1140 : W := mkw 0x8276806cd0193a00 0x304ed00d9a032740 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1141 : W := mkw 0x39ff7e00019dadb0 0x073fefc00033b5b6 0xe7ffff0001ffffff 0xfcffffe0003fffff

def z1142 : W := mkw 0x75dbe24f4911ce92 0xcebb7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z1143 : W := mkw 0x86a79724f4883e3b 0x30d4f2e49e9107c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z1144 : W := mkw 0x80249524f4883229 0x100492a49e910645 0x21078700f0003e3c 0x6420f0e01e0007c7

def z1145 : W := mkw 0x0489c3977e62d6da 0x40913872efcc5adb 0xbf9fc7ffffe1fffe 0xf7f3f8fffffc3fff

def z1146 : W := mkw 0xafa79724f4883e30 0x35f4f2e49e9107c6 0x21078700f0003e3c 0x6420f0e01e0007c7

def z1147 : W := mkw 0x0dadf726ed800000 0x01b5bee4ddb00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1148 : W := mkw 0x827680fcd03b3800 0x104ed01f9a076700 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1149 : W := mkw 0x4fdbe24f4911ce92 0x69fb7c49e92239d2 0x121b800f0001ce00 0xa2437001e00039c0

def z1150 : W := mkw 0xcb7694fdd0bb7a00 0x396ed29fba176f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1151 : W := mkw 0x5050285a09570100 0x8a0a050b412ae020 0x5c6038ff0fde0001 0x0b8c071fe1fbc000

def z1152 : W := mkw 0x827680fdd02a7200 0x104ed01fba054e40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1153 : W := mkw 0xc07480fdd03b7200 0x180e901fba076e40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

def z1154 : W := mkw 0x30761c00001dadb0 0x060ec3800003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1155 : W := mkw 0x0fdbe36eed800000 0x01fb7c6dddb00000 0xdcfbf8ffffc00003 0xbb9f7f1ffff80000

def z1156 : W := mkw 0x0ffff76eed992800 0x01fffeedddb32500 0xfcffffffffde0003 0xff9ffffffffbc000

def z1157 : W := mkw 0x0fdbe34e6d000000 0x01fb7c69cda00000 0xfcffffffffc00003 0xff9ffffffff80000

def z1158 : W := mkw 0x105868da0b7781c0 0x020b0d1b416ef038 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1159 : W := mkw 0x80008095502a7200 0x10001012aa054e40 0x139f808ff03ffe02 0xe273f011fe07ffc0

def z1160 : W := mkw 0x5058685b0957c180 0xca0b0d0b612af830 0xdef878ff0fdfc003 0x9bdf0f1fe1fbf800

def z1161 : W := mkw 0x73ff7e48001dadb0 0x2e7fefc90003b5b6 0xe3ffff00003fffff 0xfc7fffe00007ffff

def z1162 : W := mkw 0x040081977e62524a 0x40801032efcc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z1163 : W := mkw 0x0f76b56eed800000 0x01eed6adddb00000 0xfce47fffffc00003 0x5f9c8ffffff80000

def z1164 : W := mkw 0x00001d9036e61169 0x000003b206dcc22d 0xede47ff0fffe31ff 0x5dbc8ffe1fffc63f

def z1165 : W := mkw 0x31a71e00001dadb0 0x0634e3c00003b5b6 0xe3e7ff00003fffff 0x7c7cffe00007ffff

def z1166 : W := mkw 0x427680fdc0334a00 0x284ed01fb8066940 0x12ff80fff03fce03 0xe25ff01ffe07f9c0

def z1167 : W := mkw 0x0fa7976eed800000 0x01f4f2edddb00000 0xfce7ffffffc00003 0x7f9cfffffff80000

def z1168 : W := mkw 0x1d897f022fc485da 0xc3b12fe045f890bb 0xec007f000fc001fc 0x1d800fe001f8003f

def z1169 : W := mkw 0x8fa79724f488363b 0x11f4f2e49e9106c7 0x21078700f0003e3c 0x6420f0e01e0007c7

def z1170 : W := mkw 0xc40081ffffe2524b 0xd880103ffffc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z1171 : W := mkw 0x405848db0a77c1c0 0x480b091b614ef838 0xdef878ff0fffc1c3 0x9bdf0f1fe1fff838

def z1172 : W := mkw 0x800081b5f6e25249 0x10001036bedc4a49 0x1c0000ffffc00000 0x0380001ffff80000

def z1173 : W := mkw 0x407680dd503b7a00 0x080ed01baa076f40 0x13ff80fff03ffe03 0xe27ff01ffe07ffc0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z7]),(0,[z1,z2,z3,z4,z5,z6,z8]),(0,[z9,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z11])],[(0,[z1,z2,z3,z4,z12,z5,z6])],[(0,[z1,z2,z13,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z14]),(0,[z1,z2,z15,z3,z4,z5,z6])],[(0,[z16,z1,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z18,z5,z6]),(0,[z1,z2,z19,z3,z4,z5,z6]),(1,[z20,z1,z2,z3,z4,z5]),(0,[z21,z1,z3,z4,z5,z6,z22]),(0,[z1,z23,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z24,z4,z5,z6])],[(0,[z20,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z25,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z26]),(0,[z1,z2,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z29,z6]),(0,[z1,z30,z2,z31,z3,z4,z6]),(0,[z32,z1,z3,z4,z5,z6,z33]),(0,[z1,z2,z34,z3,z4,z5,z6])],[(0,[z1,z2,z35,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z37,z4,z5]),(0,[z1,z2,z38,z3,z4,z5,z6]),(0,[z1,z2,z39,z3,z4,z5,z6])],[(0,[z40,z2,z3,z4,z41,z5,z6]),(0,[z1,z42,z2,z3,z43,z5,z6]),(0,[z1,z3,z44,z4,z5,z45,z6]),(0,[z1,z2,z3,z4,z5,z46,z6]),(0,[z1,z2,z3,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z48,z6])]],
   [[(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z50])],[(0,[z1,z2,z3,z51,z4,z5,z6]),(0,[z1,z2,z39,z3,z52,z5,z6]),(0,[z1,z2,z3,z4,z53,z5,z6])],[(0,[z54,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z55]),(0,[z1,z2,z56,z3,z4,z5,z6]),(1,[z57,z2,z3,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z59,z6])],[(0,[z60,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z61,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z63,z6]),(0,[z1,z64,z2,z3,z4,z5,z6]),(0,[z65,z1,z2,z4,z5,z6,z66]),(0,[z67,z1,z3,z68,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z6])],[(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z71,z6]),(0,[z40,z1,z2,z3,z43,z4,z5]),(0,[z1,z2,z3,z72,z4,z5,z6]),(0,[z1,z73,z2,z3,z4,z5,z6]),(1,[z1,z74,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z76,z6]),(0,[z77,z1,z2,z3,z78,z4,z5])],[(0,[z79,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z80,z5,z6]),(0,[z1,z2,z3,z4,z81,z5,z6]),(0,[z1,z2,z3,z4,z5,z82,z6]),(0,[z1,z83,z3,z4,z84,z5,z6])],[(0,[z85,z1,z2,z3,z68,z4,z5]),(0,[z9,z1,z42,z3,z4,z5,z6]),(0,[z1,z2,z39,z3,z86,z5,z6])],[(1,[z87,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z88,z63,z6]),(0,[z89,z2,z3,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z90,z6]),(0,[z1,z2,z3,z4,z5,z6,z91])]],
   [[(1,[z1,z92,z3,z4,z5,z6]),(0,[z1,z2,z3,z93,z4,z5,z6]),(0,[z94,z1,z2,z3,z4,z5,z95]),(0,[z1,z2,z96,z3,z4,z5,z6])],[(0,[z1,z97,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z98])],[(0,[z1,z2,z3,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z100,z5,z6]),(0,[z1,z2,z3,z101,z4,z5,z6])],[(0,[z1,z2,z3,z4,z102,z5,z6]),(0,[z1,z2,z3,z4,z103,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z104]),(0,[z1,z2,z105,z3,z4,z5,z6])],[(1,[z106,z2,z3,z107,z5,z6]),(0,[z108,z1,z2,z3,z4,z109,z6]),(0,[z1,z2,z3,z110,z4,z5,z6]),(1,[z1,z3,z111,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z112]),(0,[z1,z2,z3,z4,z5,z113,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z115,z6]),(0,[z1,z2,z3,z4,z5,z6,z116])],[(0,[z1,z2,z3,z52,z107,z5,z6]),(0,[z2,z3,z4,z5,z117,z6,z66]),(0,[z118,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z3,z4,z119,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z121,z5,z6]),(0,[z1,z3,z4,z5,z6,z122,z123]),(0,[z1,z2,z124,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z125,z5,z6]),(0,[z1,z2,z3,z4,z5,z126,z6]),(0,[z1,z2,z127,z3,z4,z5,z6])]],
   [[],[(0,[z1,z2,z3,z4,z5,z128,z6]),(0,[z1,z2,z3,z4,z129,z5,z6]),(0,[z1,z2,z130,z3,z4,z5,z6]),(0,[z1,z131,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z132,z6]),(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z134,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z117,z6]),(1,[z1,z2,z135,z3,z5,z6])],[(0,[z1,z136,z2,z3,z4,z5,z6]),(0,[z108,z137,z1,z2,z4,z5,z6]),(0,[z1,z2,z138,z4,z139,z5,z6]),(0,[z75,z140,z1,z2,z3,z4,z6]),(0,[z141,z1,z2,z3,z4,z5,z6])],[(0,[z1,z142,z2,z3,z4,z5,z6]),(0,[z1,z2,z143,z3,z4,z139,z5]),(0,[z1,z2,z144,z3,z4,z5,z6]),(0,[z145,z1,z2,z3,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z52,z76,z5,z6])],[(0,[z1,z2,z3,z4,z147,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z148]),(0,[z1,z2,z3,z4,z5,z6,z149])],[(0,[z1,z2,z3,z150,z4,z5,z6]),(0,[z151,z1,z2,z4,z109,z5,z6]),(0,[z1,z2,z152,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z5,z6]),(0,[z94,z1,z2,z153,z4,z5,z6])],[(0,[z1,z97,z83,z3,z4,z5,z6]),(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z155]),(0,[z156,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z9,z1,z2,z3,z107,z5,z6]),(0,[z158,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z159,z160,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z161])],[(0,[z62,z40,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z162,z4,z5,z6]),(0,[z1,z83,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z163]),(0,[z94,z21,z1,z2,z3,z4,z5]),(0,[z164,z1,z2,z3,z4,z5,z6])],[(0,[z165,z1,z2,z3,z4,z5,z6]),(0,[z40,z137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z166,z5,z6]),(0,[z1,z2,z3,z4,z5,z167,z6]),(0,[z1,z2,z153,z3,z4,z5,z95]),(0,[z1,z2,z3,z4,z5,z6,z123])],[(0,[z1,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z169,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z170])],[(0,[z1,z2,z3,z4,z171,z5,z6]),(0,[z1,z2,z52,z4,z86,z5,z6]),(0,[z172,z1,z3,z4,z5,z6,z173]),(1,[z174,z1,z2,z4,z5,z6])],[(0,[z16,z1,z3,z44,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z175,z6]),(0,[z9,z1,z2,z3,z76,z5,z6]),(0,[z1,z176,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z177,z6]),(0,[z1,z2,z3,z178,z4,z5,z6]),(0,[z1,z2,z4,z109,z5,z179,z6]),(0,[z174,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z180,z6]),(0,[z1,z2,z3,z181,z4,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z183])]],
   [[(0,[z184,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z185,z6])],[(0,[z1,z2,z3,z4,z5,z186,z6]),(0,[z1,z2,z3,z187,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z188,z6]),(0,[z1,z2,z3,z4,z189,z5,z6]),(0,[z1,z2,z3,z190,z4,z5,z6]),(0,[z1,z2,z191,z3,z4,z5,z6]),(0,[z1,z2,z192,z3,z4,z5,z6]),(0,[z172,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z193]),(0,[z40,z1,z2,z3,z4,z5,z117]),(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z195,z4,z5,z6]),(1,[z1,z2,z3,z5,z196,z6]),(0,[z1,z2,z3,z4,z197,z5,z6]),(0,[z198,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z43,z5,z173]),(0,[z1,z2,z3,z4,z199,z6,z33])],[(0,[z151,z1,z2,z200,z4,z5,z6]),(0,[z1,z201,z2,z3,z4,z5,z6]),(0,[z1,z2,z202,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z199,z33])],[(0,[z1,z2,z3,z4,z203,z5,z6]),(0,[z1,z2,z204,z3,z4,z5,z6]),(1,[z2,z3,z205,z4,z5,z6]),(0,[z1,z2,z3,z4,z206,z5,z6]),(0,[z94,z1,z207,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z4,z5,z183])],[(0,[z208,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z209,z5,z6]),(0,[z1,z2,z210,z3,z4,z5,z6]),(0,[z1,z2,z3,z211,z5,z6,z22]),(0,[z1,z2,z3,z212,z4,z5,z6]),(0,[z1,z2,z31,z4,z109,z5,z6]),(0,[z1,z207,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z76,z5,z6,z123])],[(0,[z1,z42,z2,z3,z139,z5,z6]),(0,[z1,z2,z213,z3,z4,z5,z6]),(0,[z94,z1,z2,z4,z109,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z215,z2,z3,z4,z5,z6]),(0,[z216,z1,z2,z3,z4,z5,z6]),(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z217,z1,z3,z68,z4,z5,z6]),(0,[z21,z1,z3,z44,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z218,z6])],[(0,[z60,z2,z200,z3,z4,z5,z6]),(0,[z62,z75,z1,z2,z3,z4,z6]),(0,[z1,z2,z219,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z220,z6]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z222,z6])],[(0,[z1,z2,z3,z4,z223,z5,z6]),(0,[z1,z2,z3,z224,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z225,z6]),(0,[z2,z3,z205,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z226,z6])],[],[(0,[z60,z1,z97,z3,z4,z5,z6]),(0,[z9,z1,z2,z3,z5,z183,z6]),(0,[z1,z2,z3,z227,z4,z5,z6]),(0,[z228,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z229,z6])],[(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z231,z3,z4,z5,z6]),(0,[z232,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z233,z3,z4,z5,z6]),(0,[z1,z2,z234,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z235,z6]),(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z237,z6]),(0,[z1,z2,z31,z3,z238,z5,z6]),(1,[z1,z3,z4,z5,z6,z239])],[(1,[z1,z240,z3,z4,z5,z6]),(0,[z137,z1,z92,z3,z4,z5,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(0,[z242,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z244,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z245,z6]),(0,[z1,z2,z3,z4,z5,z246,z6]),(0,[z9,z1,z2,z231,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z179,z6]),(0,[z1,z2,z3,z247,z4,z5,z6])],[(0,[z248,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z22]),(0,[z75,z1,z2,z3,z5,z183,z6]),(0,[z1,z2,z3,z249,z4,z5,z6])],[(0,[z1,z250,z2,z3,z4,z5,z6]),(0,[z1,z2,z251,z3,z4,z5,z6])],[(0,[z1,z2,z3,z252,z4,z5,z6]),(0,[z1,z2,z253,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z254]),(0,[z1,z2,z3,z4,z255,z5,z6]),(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z256]),(0,[z257,z1,z2,z3,z4,z5,z6])],[(0,[z9,z60,z1,z3,z4,z5,z6]),(0,[z151,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z258,z6]),(0,[z1,z2,z3,z4,z5,z259,z6]),(0,[z1,z260,z2,z3,z4,z5,z6]),(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z262,z4,z5,z6]),(0,[z1,z2,z3,z263,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z264]),(0,[z1,z2,z265,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z266,z6])],[(0,[z1,z97,z2,z3,z4,z5,z267]),(0,[z1,z2,z3,z5,z268,z63,z6]),(0,[z1,z2,z3,z4,z269,z5,z6]),(1,[z1,z3,z4,z5,z6,z122])],[(0,[z2,z200,z3,z160,z4,z5,z6]),(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z1,z2,z3,z271,z4,z5,z6]),(0,[z272,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z273,z6]),(0,[z274,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z2,z275,z3,z5,z6])],[(0,[z276,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z22])],[(1,[z60,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z277,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z279]),(0,[z280,z2,z3,z4,z5,z117,z6]),(0,[z67,z1,z3,z4,z5,z45,z6]),(0,[z1,z2,z281,z3,z4,z5,z6]),(0,[z57,z2,z3,z4,z5,z6,z282]),(0,[z1,z2,z3,z283,z5,z6,z33])],[(0,[z1,z2,z17,z3,z4,z5,z6]),(0,[z137,z1,z2,z68,z4,z5,z6]),(1,[z284,z2,z3,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z22]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z52,z4,z5,z6]),(1,[z1,z207,z3,z4,z5,z6])],[(0,[z16,z67,z1,z3,z4,z5,z6]),(0,[z137,z1,z2,z52,z4,z5,z6]),(0,[z1,z286,z2,z3,z4,z5,z6]),(0,[z1,z74,z31,z3,z4,z5,z6]),(1,[z1,z2,z31,z4,z109,z6])],[(0,[z287,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z288,z5,z6]),(0,[z289,z1,z2,z3,z4,z5,z6]),(1,[z290,z1,z2,z3,z4,z6]),(0,[z140,z1,z2,z3,z4,z41,z6]),(0,[z1,z2,z291,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z292,z5,z6]),(0,[z57,z1,z2,z3,z4,z5,z6])],[(1,[z140,z2,z3,z4,z41,z6]),(0,[z293,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z294,z6])]],
   [[(0,[z1,z295,z2,z3,z4,z5,z6]),(0,[z1,z296,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z95,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z298,z5,z6])],[(0,[z137,z1,z2,z4,z5,z95,z6]),(0,[z1,z2,z3,z205,z4,z5,z6]),(0,[z1,z3,z4,z84,z5,z45,z6])],[(1,[z85,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z299,z5,z6])],[(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z137,z1,z2,z160,z4,z5,z6]),(0,[z77,z280,z1,z2,z3,z4,z5]),(1,[z1,z301,z3,z4,z5,z45]),(0,[z1,z2,z3,z4,z5,z6,z302])],[(0,[z303,z1,z2,z3,z4,z5,z6]),(0,[z217,z1,z2,z304,z4,z5,z6]),(0,[z67,z1,z83,z3,z4,z5,z6])],[(0,[z1,z2,z305,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z306]),(0,[z1,z2,z3,z307,z4,z5,z6]),(1,[z1,z2,z3,z238,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z33])],[(0,[z1,z2,z308,z3,z4,z5,z6]),(0,[z1,z2,z3,z309,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z310,z6]),(0,[z1,z301,z3,z68,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6]),(1,[z1,z2,z231,z4,z5,z6])],[(0,[z75,z9,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z312,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z313,z6]),(0,[z1,z2,z3,z4,z5,z6,z314]),(1,[z315,z1,z2,z3,z5,z6]),(0,[z316,z1,z2,z3,z4,z5,z6])],[(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z9,z1,z3,z4,z5,z45,z6]),(0,[z318,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z319,z39,z4,z5,z6])],[(0,[z60,z1,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z320,z6]),(0,[z321,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z52,z139,z5,z6])],[(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z1,z323,z2,z3,z4,z5,z6]),(0,[z1,z2,z324,z3,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z126,z6]),(0,[z75,z1,z2,z3,z52,z5,z6]),(0,[z1,z2,z3,z78,z4,z5,z6]),(0,[z1,z2,z3,z4,z325,z5,z6])],[(1,[z1,z2,z3,z93,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z326]),(0,[z94,z1,z25,z3,z4,z5,z6])],[(0,[z1,z2,z3,z327,z4,z5,z6]),(0,[z1,z2,z328,z3,z4,z5,z6]),(0,[z329,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z139,z86,z5,z6]),(0,[z1,z2,z330,z3,z4,z5,z6])],[(0,[z1,z2,z3,z331,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z332,z6]),(1,[z75,z1,z2,z3,z6,z123]),(0,[z1,z2,z3,z4,z5,z6,z333])],[(0,[z334,z1,z2,z3,z4,z5,z6]),(0,[z20,z1,z2,z3,z4,z5,z63]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z67,z1,z3,z4,z5,z126,z6])],[(0,[z335,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z336,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z1,z2,z3,z4,z337,z5,z6]),(0,[z9,z1,z83,z3,z4,z5,z6]),(0,[z1,z2,z3,z338,z4,z5,z6]),(0,[z1,z2,z3,z339,z4,z5,z6]),(0,[z1,z2,z3,z4,z340,z5,z6]),(0,[z1,z2,z3,z4,z341,z5,z6]),(0,[z1,z3,z4,z5,z342,z6,z33])],[(0,[z1,z2,z3,z4,z5,z6,z343]),(0,[z94,z1,z301,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z344,z5,z6])],[(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z346,z1,z2,z3,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z347,z1,z2,z3,z4,z5,z6]),(0,[z348,z1,z2,z3,z4,z5,z6])],[(0,[z137,z1,z240,z3,z4,z5,z6]),(0,[z9,z1,z2,z3,z139,z5,z6])],[(0,[z137,z97,z2,z3,z4,z5,z6]),(0,[z217,z1,z2,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z349]),(0,[z1,z2,z3,z78,z4,z6,z33])]],
   [[(0,[z1,z2,z305,z3,z4,z5,z6]),(0,[z75,z106,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z350,z4,z5,z6]),(0,[z1,z2,z3,z351,z4,z5,z6]),(0,[z1,z83,z3,z4,z5,z6,z22]),(0,[z1,z2,z3,z352,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z353,z6])],[(0,[z354,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z355,z4,z5,z6]),(0,[z106,z2,z3,z107,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z356,z6]),(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z358,z6])],[(0,[z151,z2,z200,z3,z4,z5,z6]),(0,[z1,z359,z2,z3,z4,z5,z6]),(1,[z1,z42,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z360,z6]),(0,[z1,z2,z153,z4,z5,z95,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z361,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z363,z3,z4,z5,z6]),(0,[z67,z9,z1,z3,z4,z5,z6])],[(0,[z137,z60,z2,z3,z4,z5,z6]),(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z62,z140,z2,z3,z4,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z365,z6]),(0,[z1,z2,z3,z366,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z367])],[(0,[z1,z2,z3,z368,z4,z5,z6]),(0,[z1,z2,z369,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z41,z6]),(0,[z1,z2,z3,z5,z196,z6,z22])],[(0,[z1,z2,z3,z4,z5,z370,z6]),(0,[z1,z2,z371,z3,z4,z5,z6]),(0,[z40,z280,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z44,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z373,z6])],[(0,[z1,z2,z3,z4,z5,z374,z6]),(0,[z1,z375,z2,z3,z4,z5,z6])]],
   [[(0,[z137,z2,z3,z4,z5,z117,z6]),(0,[z284,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z376,z6]),(0,[z1,z2,z3,z4,z5,z6,z279]),(0,[z1,z2,z377,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z378,z6]),(0,[z1,z2,z3,z4,z379,z5,z6]),(0,[z1,z2,z3,z4,z380,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z381]),(0,[z329,z2,z3,z4,z5,z6,z33])],[],[(0,[z1,z83,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z382,z4,z5,z6]),(1,[z89,z2,z3,z4,z5,z6]),(0,[z383,z1,z3,z4,z5,z6,z123]),(1,[z172,z1,z3,z4,z5,z6]),(1,[z1,z2,z182,z3,z5,z183])],[(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z385,z6])],[(0,[z137,z1,z2,z4,z109,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z386]),(0,[z108,z94,z1,z2,z4,z5,z6]),(1,[z1,z25,z3,z4,z5,z6])],[(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z388,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z389,z6]),(0,[z1,z2,z3,z86,z76,z5,z6]),(0,[z1,z390,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z159,z4,z5,z6]),(0,[z1,z391,z2,z3,z4,z5,z6]),(1,[z94,z1,z2,z4,z5,z282]),(0,[z1,z2,z3,z392,z4,z5,z6])],[(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z1,z394,z2,z3,z4,z5,z6]),(0,[z1,z395,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z179,z6])]],
   [[(0,[z67,z60,z1,z3,z4,z5,z6]),(0,[z97,z2,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z396]),(0,[z1,z2,z3,z4,z5,z397,z6])],[(0,[z1,z2,z3,z4,z5,z6,z398]),(0,[z1,z42,z2,z3,z399,z5,z6]),(1,[z1,z2,z153,z4,z5,z95])],[(0,[z400,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z401,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z402]),(0,[z1,z2,z403,z3,z4,z5,z6]),(1,[z108,z1,z2,z4,z179,z6]),(0,[z1,z3,z4,z5,z6,z239,z173]),(0,[z1,z2,z3,z4,z5,z342,z6])],[(0,[z1,z404,z2,z3,z4,z5,z6]),(0,[z137,z1,z2,z304,z4,z5,z6]),(0,[z405,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z238,z4,z5,z6]),(0,[z1,z406,z2,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z78,z4,z6])],[(0,[z1,z3,z44,z4,z84,z5,z6]),(0,[z1,z407,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z408,z6])],[(1,[z1,z2,z3,z409,z5,z6]),(1,[z1,z3,z4,z81,z5,z6]),(0,[z1,z2,z410,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z411,z6]),(0,[z75,z1,z2,z3,z4,z6,z123])],[(0,[z60,z1,z3,z44,z4,z5,z6]),(0,[z77,z40,z1,z2,z3,z4,z5])],[(1,[z405,z1,z2,z3,z4,z6]),(0,[z1,z2,z412,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z268,z6]),(0,[z140,z2,z3,z4,z41,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z413]),(0,[z1,z2,z3,z4,z5,z6,z414]),(0,[z1,z2,z3,z415,z4,z5,z6]),(1,[z1,z2,z3,z416,z4,z6]),(0,[z1,z2,z3,z37,z4,z5,z6]),(0,[z9,z1,z2,z3,z43,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z417]),(0,[z1,z2,z3,z416,z4,z5,z6]),(0,[z418,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z419,z4,z5,z6]),(0,[z9,z1,z3,z4,z84,z5,z6]),(0,[z420,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z421,z6]),(0,[z140,z1,z2,z3,z121,z4,z6]),(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z282])],[(0,[z137,z1,z2,z3,z93,z5,z6])],[(0,[z423,z1,z2,z3,z4,z5,z6]),(0,[z21,z1,z301,z3,z4,z5,z6]),(1,[z21,z1,z3,z4,z5,z22]),(0,[z1,z2,z3,z4,z424,z5,z6]),(0,[z75,z1,z2,z3,z43,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z425,z3,z4,z5,z6]),(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z427,z1,z2,z3,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z84,z6]),(0,[z1,z2,z3,z428,z4,z5,z6]),(0,[z1,z2,z429,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z430]),(0,[z1,z2,z4,z5,z95,z6,z282]),(1,[z383,z1,z3,z4,z5,z6])],[(1,[z1,z2,z3,z431,z5,z6]),(0,[z432,z1,z2,z3,z4,z5,z6]),(0,[z1,z304,z3,z68,z4,z5,z6]),(0,[z433,z1,z2,z3,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z434,z3,z4,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z173]),(0,[z1,z2,z3,z78,z4,z199,z5])],[(0,[z1,z2,z3,z4,z435,z5,z6]),(0,[z1,z2,z4,z109,z5,z95,z6])],[(0,[z1,z2,z3,z4,z436,z5,z6]),(0,[z1,z437,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z438,z5,z6]),(0,[z1,z2,z3,z439,z4,z5,z6])],[(0,[z40,z1,z2,z153,z3,z4,z5])],[(0,[z1,z440,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z68,z4,z5,z6]),(0,[z1,z301,z3,z4,z5,z45,z6]),(0,[z383,z1,z2,z3,z4,z5,z6])],[(0,[z280,z1,z2,z153,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z441]),(0,[z1,z2,z3,z4,z5,z6,z442]),(0,[z1,z2,z3,z4,z5,z6,z443]),(0,[z444,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z43,z4,z5,z173]),(1,[z77,z1,z2,z3,z78,z4])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z445]),(0,[z1,z2,z135,z3,z68,z5,z6])],[(0,[z1,z2,z3,z446,z4,z5,z6]),(0,[z1,z3,z44,z4,z399,z5,z6]),(0,[z1,z42,z3,z44,z4,z5,z6]),(0,[z1,z2,z182,z3,z5,z183,z6])],[(0,[z447,z1,z2,z3,z4,z5,z6]),(0,[z448,z1,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z5,z6,z123]),(0,[z449,z1,z2,z3,z4,z5,z6])],[(0,[z450,z1,z2,z3,z4,z5,z6]),(0,[z1,z42,z2,z319,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z239])],[(0,[z1,z2,z143,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z451,z5,z6]),(1,[z1,z2,z4,z5,z88,z6]),(0,[z1,z2,z452,z3,z4,z5,z6]),(0,[z453,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z454,z4,z5,z6]),(0,[z1,z42,z2,z39,z3,z5,z6])],[(0,[z1,z2,z3,z160,z4,z5,z6]),(0,[z1,z83,z3,z44,z4,z5,z6])],[(0,[z1,z455,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z456,z4,z5,z6]),(0,[z457,z1,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z126,z6])],[(0,[z458,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z37,z68,z4,z5]),(0,[z1,z301,z83,z3,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z183,z6]),(0,[z1,z2,z3,z5,z183,z6,z173])]],
   [[(0,[z16,z97,z2,z3,z4,z5,z6]),(0,[z1,z97,z2,z204,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z267]),(0,[z1,z2,z3,z4,z5,z459,z6]),(1,[z1,z2,z138,z4,z5,z6]),(1,[z1,z391,z3,z4,z5,z6]),(0,[z1,z3,z68,z4,z84,z5,z6]),(0,[z9,z1,z2,z3,z4,z5,z6]),(0,[z9,z1,z3,z4,z399,z5,z6]),(0,[z94,z1,z2,z3,z4,z5,z6])],[(0,[z40,z1,z2,z3,z4,z5,z45]),(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z461]),(0,[z1,z462,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z463])],[(1,[z1,z2,z143,z3,z4,z5])],[(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z151,z1,z2,z319,z4,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z45]),(0,[z465,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z466,z6]),(0,[z1,z2,z3,z4,z467,z5,z6]),(0,[z468,z1,z2,z3,z4,z5,z6]),(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z470,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z471,z6])],[(0,[z75,z284,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z472])],[(0,[z16,z60,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z473]),(0,[z1,z2,z3,z4,z5,z474,z6]),(0,[z1,z475,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z476,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z6])],[(0,[z94,z151,z1,z2,z4,z5,z6]),(0,[z1,z477,z2,z3,z4,z5,z6]),(0,[z478,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z279,z66]),(0,[z1,z2,z304,z3,z4,z5,z6]),(0,[z479,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z9,z1,z3,z399,z5,z6]),(0,[z1,z2,z3,z4,z480,z5,z6])],[(0,[z1,z481,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z482,z5,z6]),(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z483,z5,z6]),(0,[z1,z2,z3,z4,z5,z484,z6])],[(0,[z1,z92,z2,z3,z4,z5,z6])],[(0,[z1,z97,z3,z68,z4,z5,z6]),(0,[z1,z2,z3,z485,z4,z5,z6])],[(0,[z137,z1,z2,z3,z409,z5,z6]),(0,[z62,z1,z2,z3,z121,z4,z6]),(1,[z40,z2,z3,z4,z5,z66]),(0,[z486,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z487,z6]),(0,[z1,z2,z3,z4,z5,z488,z6]),(0,[z1,z2,z489,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z86,z5,z6])],[(0,[z1,z97,z2,z331,z4,z5,z6]),(0,[z490,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z491,z5,z6]),(1,[z1,z2,z3,z121,z76,z6]),(0,[z1,z2,z3,z5,z229,z6,z33])],[(1,[z1,z2,z3,z159,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z492]),(0,[z1,z42,z2,z3,z44,z5,z6]),(0,[z67,z108,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z493,z6])]],
   [[(0,[z1,z2,z494,z3,z4,z5,z6]),(0,[z9,z1,z2,z3,z399,z5,z6]),(0,[z108,z1,z30,z2,z3,z4,z6])],[(0,[z1,z97,z2,z3,z4,z5,z495]),(0,[z1,z2,z3,z4,z496,z5,z6]),(0,[z1,z497,z2,z3,z4,z5,z6])],[(1,[z16,z97,z3,z4,z5,z6]),(1,[z137,z2,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z498,z5,z6]),(0,[z1,z2,z275,z3,z4,z5,z6]),(0,[z1,z2,z3,z499,z4,z5,z6])],[(0,[z1,z500,z3,z4,z139,z5,z6]),(0,[z1,z501,z2,z3,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z22]),(0,[z108,z1,z2,z4,z5,z179,z6])],[(0,[z503,z1,z2,z3,z4,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z505,z4,z5,z6]),(0,[z1,z3,z4,z84,z5,z126,z6]),(0,[z21,z1,z2,z3,z4,z5,z22]),(0,[z2,z3,z4,z5,z6,z442,z282])],[(0,[z1,z2,z200,z3,z4,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z2,z182,z3,z4,z5]),(0,[z1,z30,z3,z4,z84,z5,z6]),(0,[z506,z1,z2,z3,z4,z5,z6])],[(0,[z507,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z508,z6]),(0,[z1,z2,z3,z509,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z66]),(0,[z280,z1,z2,z182,z3,z4,z5]),(0,[z174,z1,z2,z4,z5,z6,z33])]],
   [[(0,[z1,z3,z4,z81,z5,z63,z6]),(0,[z1,z2,z3,z4,z5,z510,z6])],[(0,[z67,z1,z3,z44,z4,z5,z6]),(0,[z1,z2,z3,z4,z511,z5,z6])],[(0,[z1,z2,z3,z4,z5,z512,z6])],[(0,[z2,z3,z107,z4,z139,z5,z6])],[(0,[z513,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z305,z4,z5,z6]),(0,[z1,z2,z39,z304,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z516,z3,z4,z5,z6]),(0,[z517,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z111,z4,z5,z6]),(1,[z1,z2,z3,z5,z229,z6])],[(1,[z1,z500,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z442]),(0,[z1,z2,z518,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z519,z5,z6]),(0,[z1,z2,z520,z3,z4,z5,z6])],[(0,[z106,z1,z2,z3,z107,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z2,z521,z3,z4,z5,z6])],[(0,[z40,z1,z2,z3,z4,z5,z66]),(0,[z522,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z523,z4,z5,z6]),(0,[z1,z2,z3,z524,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z525])]],
   [[(1,[z526,z1,z2,z3,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z527,z3,z4,z5,z6]),(0,[z1,z528,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z529]),(0,[z280,z1,z2,z3,z4,z5,z66]),(0,[z1,z2,z3,z5,z389,z126,z6])],[(0,[z1,z2,z530,z3,z4,z5,z6]),(0,[z1,z2,z531,z3,z4,z5,z6]),(0,[z1,z2,z3,z532,z4,z5,z6]),(0,[z94,z1,z2,z3,z4,z5,z282]),(0,[z1,z533,z2,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z4,z199,z6])],[(0,[z151,z1,z2,z52,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z534,z6]),(0,[z1,z2,z3,z4,z5,z196,z6]),(0,[z1,z2,z3,z4,z5,z535,z6]),(0,[z32,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z536,z6]),(0,[z1,z2,z3,z4,z5,z537,z6]),(0,[z106,z1,z2,z3,z76,z5,z6]),(0,[z217,z1,z83,z3,z4,z5,z6]),(0,[z1,z2,z3,z416,z68,z4,z6]),(0,[z1,z2,z3,z4,z538,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6])],[(0,[z1,z540,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z541,z4,z5,z6])],[(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z138,z4,z5,z6]),(1,[z1,z2,z3,z283,z5,z6])],[(0,[z1,z2,z319,z3,z4,z5,z6]),(1,[z329,z2,z3,z4,z5,z6])]],
   [[(0,[z151,z1,z2,z4,z5,z95,z6]),(0,[z1,z543,z2,z3,z4,z5,z6]),(0,[z1,z30,z2,z3,z4,z84,z6])],[(0,[z1,z544,z2,z3,z4,z5,z6]),(0,[z545,z1,z2,z3,z4,z5,z6]),(0,[z1,z546,z2,z3,z4,z5,z6])],[(0,[z9,z1,z2,z319,z3,z5,z6]),(0,[z1,z30,z2,z3,z4,z5,z6]),(0,[z1,z2,z319,z3,z52,z5,z6])],[(0,[z49,z1,z2,z3,z160,z4,z5]),(0,[z1,z2,z3,z547,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z267,z6]),(0,[z548,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z549,z4,z5,z6]),(0,[z94,z280,z1,z2,z3,z4,z5]),(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z45,z6])],[(0,[z137,z1,z2,z200,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z98,z63]),(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z67,z21,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z552]),(1,[z1,z2,z3,z292,z5,z6]),(0,[z1,z2,z3,z4,z5,z553,z6])],[(0,[z1,z2,z3,z554,z4,z5,z6]),(0,[z284,z1,z2,z3,z107,z5,z6]),(0,[z1,z2,z3,z4,z5,z555,z6]),(0,[z1,z83,z304,z3,z4,z5,z6]),(0,[z1,z2,z304,z4,z86,z5,z6]),(0,[z556,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z39,z52,z5,z6]),(0,[z1,z2,z557,z3,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z76,z6]),(0,[z1,z2,z558,z3,z4,z5,z6])],[(0,[z1,z2,z559,z3,z4,z5,z6]),(0,[z1,z2,z39,z68,z4,z5,z6]),(0,[z1,z2,z319,z3,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z560,z6])]],
   [[(1,[z1,z2,z3,z4,z561,z6]),(1,[z67,z1,z3,z4,z126,z6]),(0,[z1,z2,z39,z52,z4,z5,z6]),(0,[z1,z2,z3,z4,z562,z5,z6])],[(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z564,z5,z6]),(1,[z1,z30,z3,z4,z84,z6]),(0,[z1,z2,z3,z4,z5,z6,z565])],[(0,[z1,z2,z566,z3,z4,z5,z6]),(0,[z1,z2,z3,z107,z4,z5,z6]),(0,[z1,z42,z2,z3,z5,z183,z6]),(1,[z1,z2,z319,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z567,z6]),(1,[z32,z1,z3,z4,z5,z6])],[(0,[z290,z1,z2,z3,z4,z139,z6])],[(0,[z284,z1,z2,z3,z76,z5,z6]),(0,[z526,z1,z2,z3,z4,z5,z6]),(1,[z65,z1,z2,z4,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z568,z6]),(0,[z569,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z76,z5,z6]),(0,[z1,z2,z3,z43,z76,z5,z6])],[(1,[z151,z2,z200,z4,z5,z6]),(0,[z315,z1,z2,z3,z5,z126,z6]),(0,[z21,z1,z2,z3,z4,z5,z6]),(1,[z1,z570,z3,z4,z5,z6]),(0,[z1,z2,z153,z3,z4,z5,z282])],[(0,[z571,z1,z2,z3,z4,z5,z6]),(0,[z572,z1,z2,z3,z4,z5,z6]),(1,[z49,z1,z2,z3,z4,z5]),(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z573,z5,z6]),(0,[z1,z2,z3,z574,z4,z5,z6])],[(0,[z1,z2,z3,z4,z575,z5,z6]),(0,[z1,z2,z3,z4,z576,z5,z6]),(0,[z1,z2,z3,z4,z5,z577,z6]),(0,[z1,z2,z3,z4,z5,z578,z6]),(1,[z1,z2,z4,z5,z218,z6])]],
   [[(0,[z1,z3,z336,z4,z139,z5,z6]),(0,[z1,z2,z68,z4,z86,z5,z6]),(0,[z1,z83,z2,z304,z4,z5,z6]),(0,[z1,z2,z3,z4,z579,z5,z6]),(0,[z1,z2,z580,z3,z4,z5,z6]),(0,[z581,z1,z2,z3,z4,z5,z6])],[(0,[z284,z106,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z582,z5,z6]),(0,[z1,z2,z3,z4,z583,z5,z6]),(0,[z1,z2,z3,z4,z584,z5,z6])],[(0,[z1,z2,z3,z107,z86,z5,z6])],[(0,[z40,z2,z200,z3,z4,z5,z6]),(0,[z280,z1,z2,z3,z43,z4,z5])],[(0,[z1,z2,z3,z4,z5,z585,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z108,z151,z1,z2,z4,z5,z6]),(0,[z2,z200,z3,z4,z5,z117,z6]),(0,[z290,z1,z2,z3,z4,z5,z6]),(0,[z9,z21,z1,z3,z4,z5,z6]),(0,[z67,z1,z2,z31,z3,z4,z6]),(0,[z1,z2,z586,z3,z4,z5,z6])],[(0,[z137,z1,z2,z3,z4,z5,z6]),(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z6,z66]),(0,[z1,z3,z68,z44,z4,z5,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z1,z589,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z590,z6])],[(0,[z591,z1,z2,z3,z4,z5,z6]),(0,[z1,z391,z3,z4,z5,z63,z6]),(0,[z9,z1,z2,z3,z44,z5,z6]),(0,[z592,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z182,z3,z43,z5,z6])],[(0,[z593,z1,z2,z3,z4,z5,z6]),(0,[z60,z2,z17,z3,z4,z5,z6]),(0,[z1,z2,z240,z3,z4,z5,z6]),(0,[z62,z2,z3,z4,z5,z63,z6]),(0,[z1,z2,z3,z594,z4,z5,z6]),(1,[z2,z3,z4,z5,z510,z6]),(0,[z77,z1,z2,z3,z4,z5,z33])]],
   [[(0,[z1,z2,z3,z4,z5,z595,z6])],[(0,[z62,z2,z3,z4,z5,z117,z6]),(0,[z40,z1,z2,z3,z4,z199,z5]),(0,[z1,z2,z596,z3,z4,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z1,z2,z3,z4,z199,z5,z33])],[(0,[z97,z2,z200,z3,z4,z5,z6])],[(0,[z16,z1,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z4,z561,z139,z6]),(0,[z1,z2,z3,z4,z599,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z6]),(0,[z280,z1,z2,z3,z4,z199,z5]),(0,[z1,z2,z3,z600,z4,z5,z6]),(0,[z108,z1,z2,z31,z4,z5,z6])],[(1,[z1,z83,z304,z4,z5,z6]),(0,[z1,z2,z3,z4,z601,z5,z6]),(0,[z1,z2,z3,z4,z5,z602,z6])],[(0,[z1,z2,z3,z4,z603,z5,z6]),(0,[z1,z604,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z605]),(0,[z1,z2,z3,z606,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z122]),(0,[z2,z3,z4,z5,z510,z6,z33])],[(0,[z1,z2,z3,z607,z4,z5,z6]),(0,[z9,z1,z3,z68,z4,z5,z6]),(0,[z1,z2,z3,z608,z4,z5,z6]),(0,[z1,z609,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z610])]],
   [[(0,[z1,z611,z2,z3,z4,z5,z6])],[(0,[z16,z1,z2,z3,z431,z5,z6]),(0,[z1,z570,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z612,z5,z6])],[(0,[z613,z1,z2,z3,z4,z5,z6]),(1,[z1,z403,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z342,z6])],[(0,[z137,z2,z3,z160,z4,z5,z6]),(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z1,z83,z2,z68,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z615,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z561,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z616,z5,z6]),(0,[z1,z2,z31,z3,z4,z109,z6]),(0,[z1,z2,z3,z4,z617,z5,z6]),(0,[z1,z2,z3,z121,z76,z5,z6]),(0,[z1,z2,z3,z76,z5,z183,z6]),(0,[z1,z618,z2,z3,z4,z5,z6])],[(0,[z1,z2,z319,z4,z86,z5,z6]),(0,[z1,z2,z619,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z199,z5,z6])],[(0,[z40,z94,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z620]),(0,[z1,z39,z403,z3,z4,z5,z6])]],
   [[(0,[z16,z9,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z621,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z622]),(0,[z1,z2,z3,z623,z4,z5,z6]),(0,[z1,z2,z3,z211,z4,z5,z6]),(0,[z624,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z625,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z626,z6]),(0,[z1,z2,z3,z283,z4,z5,z6])],[(0,[z137,z1,z2,z319,z4,z5,z6]),(0,[z1,z2,z3,z4,z41,z5,z6]),(0,[z67,z1,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z627,z6]),(0,[z1,z2,z628,z3,z4,z5,z6])],[(1,[z1,z2,z204,z4,z5,z6]),(0,[z151,z1,z2,z304,z4,z5,z6]),(0,[z629,z1,z2,z3,z4,z5,z6]),(0,[z1,z31,z3,z111,z4,z5,z6]),(0,[z1,z630,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z41,z5,z63,z6]),(0,[z1,z3,z68,z4,z5,z6,z22]),(0,[z1,z2,z3,z4,z631,z5,z6])],[(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z16,z1,z97,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z633,z6]),(0,[z1,z2,z3,z4,z5,z634,z6]),(0,[z1,z570,z39,z3,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z6,z123])],[(0,[z94,z137,z1,z2,z4,z5,z6]),(0,[z1,z500,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z41,z5,z117,z6]),(1,[z1,z2,z3,z5,z389,z6]),(0,[z1,z2,z182,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z635,z5,z6]),(0,[z1,z2,z3,z4,z84,z5,z6]),(0,[z1,z301,z2,z153,z3,z4,z5]),(0,[z1,z2,z3,z636,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z637]),(0,[z1,z2,z153,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z638,z5,z6])],[(0,[z639,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z640,z6]),(0,[z21,z1,z2,z153,z3,z4,z5]),(0,[z1,z3,z4,z5,z45,z6,z22])]],
   [[(0,[z641,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z642,z6])],[(0,[z16,z1,z3,z4,z84,z5,z6]),(1,[z1,z2,z3,z509,z4,z5]),(0,[z1,z2,z3,z4,z643,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z31,z3,z292,z5,z6]),(0,[z1,z644,z2,z3,z4,z5,z6])],[(0,[z645,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z495]),(0,[z646,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z647,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z117]),(0,[z1,z2,z648,z3,z4,z5,z6]),(0,[z649,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z650,z3,z4,z5,z6]),(0,[z651,z1,z2,z3,z4,z5,z6])],[(0,[z284,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z63,z6]),(0,[z75,z1,z42,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z652,z5,z6]),(0,[z653,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z4,z5,z6]),(0,[z1,z2,z3,z4,z654,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z655]),(0,[z106,z1,z2,z3,z139,z5,z6]),(0,[z87,z1,z2,z4,z5,z63,z6]),(0,[z1,z656,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z179,z6])],[(0,[z1,z657,z2,z3,z4,z5,z6]),(1,[z280,z2,z3,z4,z5,z117]),(0,[z1,z2,z658,z3,z4,z5,z6]),(0,[z659,z1,z2,z3,z4,z5,z6]),(0,[z660,z1,z2,z3,z4,z5,z6])],[(0,[z1,z17,z3,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z661,z5,z6]),(0,[z662,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z663,z5,z6]),(0,[z1,z2,z3,z664,z4,z5,z6])],[(0,[z1,z2,z3,z431,z4,z5,z6]),(0,[z1,z665,z2,z3,z4,z5,z6])]],
   [[(0,[z666,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z331,z4,z5,z6]),(1,[z1,z2,z3,z5,z268,z6]),(0,[z1,z2,z135,z3,z4,z5,z6]),(0,[z405,z1,z2,z3,z68,z4,z6]),(0,[z1,z2,z3,z4,z5,z667,z6])],[(0,[z1,z42,z2,z3,z107,z5,z6]),(0,[z526,z1,z2,z3,z5,z63,z6])],[(0,[z668,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z669,z5,z6]),(0,[z1,z2,z670,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z671]),(0,[z1,z2,z672,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z495]),(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z336,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z84,z5,z6]),(0,[z1,z2,z3,z674,z4,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z45]),(0,[z1,z2,z3,z4,z86,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z675]),(0,[z1,z2,z3,z509,z4,z139,z5]),(0,[z1,z2,z3,z4,z5,z6,z676]),(0,[z21,z1,z2,z3,z4,z5,z45])],[(0,[z151,z1,z2,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z88,z6]),(0,[z1,z2,z677,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z678,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z679]),(0,[z1,z2,z3,z4,z5,z6,z680])],[(0,[z60,z1,z3,z4,z84,z5,z6]),(0,[z1,z2,z681,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z682,z5,z6]),(0,[z1,z2,z3,z4,z5,z683,z6]),(0,[z1,z2,z3,z684,z4,z5,z6]),(0,[z1,z2,z3,z43,z5,z6,z173]),(0,[z1,z2,z3,z4,z5,z6,z173]),(0,[z1,z2,z4,z5,z218,z6,z33]),(0,[z1,z2,z3,z685,z4,z5,z6])],[(0,[z1,z2,z3,z4,z686,z5,z6]),(0,[z1,z687,z2,z3,z4,z5,z6]),(0,[z688,z1,z2,z3,z4,z5,z6]),(0,[z689,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z275,z3,z68,z5,z6]),(0,[z1,z42,z2,z3,z76,z5,z6]),(0,[z1,z2,z690,z3,z4,z5,z6]),(0,[z1,z691,z2,z3,z4,z5,z6]),(0,[z1,z2,z692,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z693,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z694,z6])],[(0,[z695,z1,z2,z3,z4,z5,z6])],[(1,[z62,z2,z3,z4,z63,z6]),(0,[z1,z696,z2,z3,z4,z5,z6]),(1,[z217,z1,z68,z4,z5,z6]),(0,[z1,z2,z697,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z698,z5,z6]),(0,[z1,z2,z3,z4,z399,z5,z6]),(1,[z1,z2,z3,z211,z5,z6]),(0,[z1,z2,z3,z4,z699,z5,z6])],[(0,[z137,z151,z2,z3,z4,z5,z6]),(0,[z284,z1,z2,z3,z139,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z1,z700,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z409,z5,z6]),(0,[z151,z1,z2,z160,z4,z5,z6]),(0,[z701,z1,z2,z3,z4,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z703,z4,z5,z6]),(0,[z94,z1,z2,z4,z5,z6,z282])],[(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z9,z1,z2,z39,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z704,z6])],[(0,[z705,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z706]),(0,[z108,z1,z2,z4,z5,z95,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z52,z647,z5,z6]),(0,[z1,z135,z3,z44,z5,z6]),(0,[z1,z2,z3,z5,z6,z707]),(0,[z21,z1,z3,z4,z5,z472]),(0,[z67,z1,z3,z111,z4,z6]),(0,[z2,z708,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z709,z6]),(0,[z290,z284,z1,z2,z3,z6]),(0,[z1,z2,z4,z5,z710,z6]),(0,[z1,z391,z3,z5,z268,z6]),(0,[z1,z403,z3,z4,z5,z6]),(0,[z1,z3,z4,z711,z126,z6]),(0,[z1,z3,z4,z5,z342,z6])],[(0,[z712,z1,z2,z4,z5,z6]),(0,[z1,z2,z713,z4,z5,z6]),(0,[z1,z714,z3,z4,z5,z6]),(0,[z94,z2,z4,z5,z442,z282])],[(0,[z1,z2,z3,z715,z5,z6]),(0,[z1,z2,z3,z4,z5,z716])],[(0,[z280,z2,z3,z541,z4,z5]),(0,[z405,z1,z3,z44,z4,z6]),(0,[z1,z3,z4,z5,z45,z104]),(0,[z1,z570,z39,z52,z5,z6]),(0,[z2,z3,z5,z229,z510,z6])],[(0,[z1,z717,z3,z4,z5,z6]),(0,[z89,z2,z135,z3,z5,z6]),(0,[z1,z2,z3,z718,z5,z6]),(0,[z719,z1,z2,z4,z5,z6]),(0,[z720,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z721,z4,z5]),(0,[z1,z3,z4,z5,z6,z722]),(0,[z1,z3,z4,z5,z723,z6])],[(0,[z1,z2,z3,z4,z5,z724]),(0,[z1,z3,z4,z81,z5,z98]),(0,[z1,z725,z3,z4,z5,z6]),(0,[z1,z3,z416,z4,z84,z6]),(0,[z1,z2,z3,z4,z726,z6])]],
   [[],[(0,[z1,z2,z204,z4,z5,z6]),(0,[z1,z2,z727,z4,z5,z6]),(0,[z1,z2,z3,z728,z5,z6]),(0,[z106,z2,z3,z729,z5,z6]),(0,[z730,z1,z3,z4,z5,z6]),(0,[z1,z2,z731,z4,z5,z6]),(0,[z1,z732,z3,z4,z5,z6]),(0,[z1,z31,z111,z4,z109,z6])],[(0,[z1,z3,z509,z336,z4,z5]),(0,[z329,z2,z3,z4,z199,z5]),(0,[z32,z1,z4,z5,z218,z6])],[(0,[z1,z733,z3,z4,z5,z6]),(0,[z1,z2,z10,z139,z5,z6]),(0,[z9,z1,z2,z305,z5,z6]),(0,[z62,z391,z3,z4,z63,z6]),(0,[z1,z3,z4,z734,z5,z6]),(0,[z1,z735,z3,z4,z5,z6]),(0,[z1,z736,z25,z3,z5,z6]),(0,[z1,z3,z4,z5,z737,z6])],[(0,[z423,z2,z3,z107,z5,z6]),(0,[z1,z2,z3,z5,z738,z6]),(0,[z1,z2,z3,z5,z389,z6]),(0,[z67,z315,z1,z3,z126,z6]),(0,[z739,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z183,z740])],[(0,[z1,z2,z3,z43,z5,z676]),(0,[z1,z3,z4,z5,z6,z741])],[(0,[z1,z2,z3,z742,z5,z6]),(0,[z1,z301,z3,z4,z5,z743]),(0,[z174,z2,z4,z5,z510,z6])],[(0,[z1,z2,z3,z744,z4,z5]),(0,[z1,z2,z3,z43,z5,z173])]],
   [[(0,[z1,z2,z3,z4,z5,z745]),(0,[z151,z2,z4,z5,z167,z6]),(0,[z1,z2,z4,z5,z746,z6]),(0,[z57,z2,z153,z3,z4,z5])],[(0,[z16,z747,z3,z4,z5,z6]),(0,[z290,z1,z42,z2,z3,z6]),(0,[z1,z748,z3,z4,z5,z6]),(0,[z1,z749,z3,z4,z5,z6])],[(0,[z1,z2,z68,z409,z5,z6]),(0,[z137,z2,z330,z4,z5,z6]),(1,[z2,z3,z4,z5,z750]),(0,[z1,z2,z3,z5,z751,z6]),(0,[z329,z3,z4,z5,z342,z6])],[(0,[z16,z97,z331,z4,z5,z6]),(0,[z1,z2,z3,z5,z752,z6]),(0,[z75,z1,z2,z3,z6,z753])],[(0,[z1,z2,z3,z754,z5,z6]),(0,[z49,z137,z2,z160,z4,z5]),(0,[z62,z2,z3,z4,z310,z6]),(0,[z9,z1,z3,z392,z5,z6]),(0,[z1,z42,z3,z5,z693,z6]),(0,[z1,z2,z31,z4,z755,z6])],[(0,[z1,z2,z3,z4,z5,z756]),(0,[z290,z1,z2,z138,z4,z6])],[(0,[z1,z2,z4,z5,z757,z6]),(0,[z16,z97,z3,z4,z5,z495]),(0,[z1,z2,z305,z509,z4,z5]),(0,[z65,z280,z1,z2,z4,z5]),(0,[z172,z1,z3,z43,z5,z173])],[(0,[z1,z500,z3,z509,z4,z5]),(0,[z1,z758,z2,z3,z5,z6]),(0,[z759,z1,z2,z3,z5,z6]),(0,[z760,z1,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z761,z4,z5,z6]),(0,[z2,z3,z4,z5,z762,z6])],[(0,[z94,z1,z2,z415,z4,z5]),(0,[z9,z1,z39,z68,z5,z6]),(0,[z9,z1,z3,z480,z5,z6])],[(0,[z1,z763,z3,z4,z5,z6]),(0,[z85,z1,z3,z44,z4,z5]),(0,[z764,z1,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z239]),(0,[z1,z2,z328,z52,z5,z6])],[(0,[z1,z240,z3,z4,z5,z6]),(0,[z1,z2,z3,z765,z5,z6]),(0,[z1,z2,z3,z734,z5,z6]),(0,[z21,z1,z3,z211,z5,z6])],[(0,[z1,z2,z3,z4,z766,z6]),(0,[z1,z2,z3,z4,z767,z6])],[(0,[z1,z2,z3,z768,z5,z6]),(0,[z1,z500,z305,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z769]),(0,[z280,z1,z2,z3,z211,z5])],[(0,[z1,z2,z770,z4,z5,z6]),(0,[z280,z2,z3,z4,z5,z750])],[(0,[z284,z3,z336,z139,z5,z6]),(0,[z62,z2,z4,z88,z63,z6]),(0,[z65,z2,z4,z5,z117,z6]),(0,[z771,z1,z2,z4,z5,z6])]],
   [[(0,[z151,z1,z25,z4,z5,z6]),(0,[z290,z1,z2,z3,z52,z6]),(0,[z20,z1,z3,z4,z81,z5]),(0,[z1,z2,z3,z4,z772,z6]),(0,[z67,z1,z3,z4,z466,z6]),(0,[z1,z83,z697,z4,z5,z6]),(0,[z773,z2,z3,z4,z5,z6]),(0,[z774,z2,z3,z4,z5,z6])],[(0,[z526,z1,z3,z81,z5,z6]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z217,z1,z68,z4,z5,z6]),(0,[z2,z135,z3,z205,z5,z6]),(1,[z1,z2,z776,z5,z6]),(0,[z777,z1,z2,z3,z4,z5])],[(0,[z89,z240,z3,z4,z5,z6]),(0,[z1,z2,z3,z778,z5,z6]),(0,[z40,z2,z19,z3,z4,z5]),(0,[z1,z2,z3,z779,z5,z6]),(0,[z526,z1,z391,z3,z5,z6]),(0,[z1,z391,z3,z4,z5,z98]),(0,[z2,z3,z4,z41,z235,z6]),(0,[z77,z329,z2,z3,z4,z5]),(0,[z1,z3,z780,z4,z5,z6])],[(1,[z2,z3,z729,z5,z6]),(0,[z2,z3,z4,z781,z63,z6]),(0,[z782,z2,z3,z4,z5,z6]),(0,[z67,z1,z3,z4,z320,z6]),(0,[z783,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z784,z6]),(0,[z1,z785,z3,z4,z5,z6])],[(0,[z1,z786,z3,z4,z5,z6]),(0,[z1,z787,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z279]),(0,[z1,z2,z3,z788,z5,z6]),(0,[z1,z2,z182,z3,z616,z5]),(0,[z1,z2,z3,z789,z5,z6])],[(0,[z1,z2,z790,z3,z5,z6]),(0,[z1,z42,z2,z3,z509,z5]),(0,[z62,z2,z3,z268,z63,z6]),(0,[z1,z3,z4,z5,z791,z6]),(0,[z1,z207,z3,z4,z5,z6]),(0,[z2,z3,z205,z416,z4,z6]),(0,[z1,z2,z275,z39,z5,z6]),(0,[z1,z2,z3,z792,z5,z6]),(0,[z793,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z3,z734,z5,z6]),(0,[z1,z2,z31,z4,z109,z6])],[(0,[z1,z2,z3,z794,z4,z5]),(0,[z795,z2,z3,z4,z5,z6]),(0,[z1,z2,z796,z4,z5,z6])],[(0,[z285,z97,z3,z4,z5,z6]),(0,[z140,z2,z3,z4,z41,z6]),(0,[z62,z589,z2,z3,z4,z6])],[(0,[z1,z2,z3,z729,z5,z6]),(0,[z217,z1,z37,z68,z4,z5]),(0,[z1,z2,z3,z797,z4,z5]),(1,[z94,z57,z2,z4,z5])],[(0,[z1,z798,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z98,z88]),(0,[z1,z275,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z5,z799]),(0,[z1,z800,z3,z4,z5,z6])],[(0,[z1,z240,z3,z409,z5,z6]),(0,[z1,z2,z3,z37,z4,z5]),(0,[z94,z1,z207,z4,z5,z282]),(0,[z1,z2,z182,z3,z5,z740])],[(0,[z20,z1,z2,z3,z5,z268]),(0,[z40,z2,z3,z4,z5,z590]),(0,[z801,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z802,z5,z6]),(0,[z1,z191,z68,z4,z5,z6]),(0,[z1,z2,z3,z803,z5,z6]),(0,[z1,z301,z3,z4,z5,z45])]],
   [[(0,[z1,z2,z804,z4,z5,z6])],[(0,[z1,z2,z3,z238,z5,z6])],[(0,[z1,z143,z3,z336,z4,z5]),(0,[z1,z2,z39,z114,z5,z6]),(0,[z32,z1,z3,z5,z229,z6])],[(0,[z137,z92,z160,z4,z5,z6]),(0,[z290,z1,z2,z305,z4,z6]),(0,[z77,z1,z2,z3,z4,z82]),(0,[z1,z301,z3,z247,z4,z5])],[(0,[z1,z2,z3,z805,z5,z6]),(0,[z1,z2,z3,z806,z5,z6]),(0,[z315,z1,z2,z3,z5,z6]),(0,[z75,z1,z3,z6,z122,z123])],[(0,[z137,z1,z2,z275,z5,z6]),(0,[z290,z1,z2,z3,z509,z4]),(0,[z807,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z808]),(0,[z87,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z809,z4,z33])],[(0,[z1,z2,z3,z810,z5,z6]),(0,[z811,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z812,z5,z6]),(0,[z1,z2,z813,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z750]),(0,[z405,z1,z2,z135,z3,z6]),(0,[z814,z2,z3,z4,z5,z6]),(0,[z815,z2,z3,z4,z5,z6])],[(0,[z405,z9,z1,z3,z4,z6]),(0,[z1,z816,z3,z4,z5,z6])],[(0,[z1,z2,z3,z93,z5,z6]),(0,[z817,z2,z3,z4,z5,z6])],[(0,[z1,z2,z818,z4,z5,z6]),(0,[z405,z1,z2,z275,z3,z6]),(0,[z1,z2,z4,z5,z755,z6])],[(0,[z1,z2,z3,z4,z819,z6]),(0,[z820,z2,z3,z4,z5,z6]),(0,[z9,z1,z518,z3,z5,z6]),(0,[z32,z1,z3,z283,z5,z6])],[(0,[z49,z137,z1,z2,z4,z5]),(0,[z1,z821,z3,z4,z5,z6]),(0,[z383,z1,z3,z76,z5,z6]),(0,[z1,z3,z4,z5,z6,z822])],[(0,[z94,z57,z1,z2,z4,z5]),(0,[z32,z3,z4,z5,z510,z6])],[(0,[z1,z2,z823,z4,z5,z6]),(0,[z1,z3,z336,z4,z5,z6]),(0,[z824,z1,z3,z4,z5,z6]),(0,[z1,z2,z5,z229,z218,z6])]],
   [[(0,[z1,z825,z3,z4,z5,z6]),(0,[z1,z83,z231,z4,z5,z6]),(0,[z67,z1,z10,z4,z5,z6]),(0,[z1,z3,z211,z5,z45,z6]),(0,[z1,z3,z4,z5,z6,z826])],[(0,[z284,z2,z3,z561,z139,z6]),(0,[z1,z2,z135,z3,z5,z6]),(0,[z1,z3,z4,z5,z827,z6])],[(0,[z828,z1,z2,z4,z5,z6]),(0,[z137,z2,z205,z4,z5,z6]),(0,[z1,z829,z3,z4,z5,z6]),(0,[z526,z1,z2,z3,z5,z98]),(0,[z140,z2,z3,z4,z781,z6]),(0,[z1,z2,z3,z830,z5,z6]),(0,[z1,z2,z31,z190,z4,z6]),(0,[z1,z3,z4,z5,z6,z831])],[(0,[z2,z3,z729,z139,z5,z6]),(0,[z2,z3,z832,z4,z5,z6]),(0,[z1,z3,z44,z734,z5,z6]),(0,[z1,z2,z3,z809,z4,z6])],[(0,[z40,z65,z2,z4,z5,z66]),(0,[z1,z42,z403,z3,z5,z6])],[(0,[z833,z1,z3,z4,z5,z6])],[(0,[z1,z2,z834,z4,z5,z6]),(0,[z280,z1,z25,z3,z4,z5]),(0,[z835,z1,z2,z4,z5,z6])],[(0,[z702,z1,z68,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z836,z5,z6]),(0,[z16,z97,z204,z4,z5,z6]),(0,[z137,z2,z72,z4,z5,z6]),(0,[z40,z1,z2,z3,z211,z5]),(0,[z837,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z838,z6])],[(0,[z839,z1,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z117,z254]),(0,[z40,z2,z3,z4,z5,z750]),(0,[z1,z840,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z841]),(0,[z1,z74,z3,z292,z5,z6])],[(0,[z1,z2,z3,z842,z5,z6])],[(0,[z174,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z5,z843,z6])],[(0,[z1,z2,z3,z844,z5,z6]),(0,[z1,z3,z4,z5,z45,z343]),(0,[z1,z3,z4,z5,z845,z6]),(1,[z1,z2,z3,z5,z740]),(0,[z1,z846,z3,z4,z5,z6])],[(0,[z85,z1,z2,z135,z3,z5]),(0,[z405,z1,z2,z3,z37,z4]),(0,[z172,z1,z3,z4,z5,z6]),(0,[z1,z2,z182,z3,z5,z183])],[(0,[z60,z747,z3,z4,z5,z6]),(0,[z85,z151,z1,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z847]),(0,[z1,z2,z3,z848,z5,z6])]],
   [[(0,[z62,z2,z3,z4,z781,z6]),(0,[z526,z20,z1,z2,z3,z5]),(0,[z217,z1,z416,z68,z4,z6]),(0,[z1,z25,z3,z4,z5,z6]),(0,[z1,z3,z734,z399,z5,z6])],[(0,[z405,z2,z3,z205,z4,z6]),(0,[z85,z1,z2,z275,z3,z5]),(0,[z1,z3,z4,z84,z6,z155]),(0,[z849,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z5,z740])],[(0,[z137,z2,z331,z4,z5,z6]),(0,[z850,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z196,z6]),(0,[z851,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z776,z5,z6]),(0,[z94,z1,z2,z4,z5,z282]),(0,[z1,z3,z5,z229,z342,z6]),(0,[z174,z1,z2,z5,z229,z6])],[(0,[z290,z1,z2,z143,z3,z4]),(0,[z1,z2,z3,z4,z199,z33])],[(0,[z2,z3,z205,z4,z5,z6]),(0,[z284,z2,z138,z139,z5,z6])],[(0,[z1,z2,z3,z852,z5,z6]),(0,[z1,z3,z853,z4,z5,z6]),(0,[z854,z2,z3,z4,z5,z6]),(0,[z9,z1,z3,z601,z5,z6]),(0,[z1,z2,z4,z5,z855,z6]),(0,[z1,z2,z153,z4,z5,z95]),(0,[z856,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z753])],[(0,[z1,z2,z204,z4,z5,z495])],[(0,[z1,z2,z4,z5,z6,z857]),(0,[z1,z3,z336,z18,z5,z6]),(0,[z284,z2,z143,z3,z139,z5]),(0,[z1,z3,z4,z5,z6,z858]),(0,[z1,z2,z859,z4,z5,z6]),(0,[z1,z2,z3,z78,z809,z4])]],
   [[(0,[z1,z860,z3,z4,z5,z6]),(0,[z1,z2,z861,z4,z5,z6]),(0,[z1,z2,z3,z37,z416,z4]),(0,[z1,z2,z3,z4,z862,z6])],[(0,[z1,z2,z3,z4,z5,z863]),(0,[z1,z2,z3,z409,z5,z6]),(0,[z1,z864,z3,z4,z5,z6]),(0,[z1,z2,z275,z86,z5,z6]),(0,[z1,z3,z4,z5,z45,z743])],[(0,[z137,z240,z160,z4,z5,z6]),(0,[z865,z1,z2,z3,z4,z6]),(0,[z1,z42,z3,z5,z266,z6])],[(0,[z405,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z866,z6]),(0,[z1,z2,z3,z4,z5,z867]),(0,[z67,z89,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z711,z6]),(0,[z1,z2,z3,z868,z5,z6]),(0,[z1,z2,z4,z5,z869,z6]),(0,[z2,z4,z5,z218,z510,z6]),(0,[z174,z1,z2,z283,z5,z6])],[(0,[z137,z2,z159,z160,z4,z5]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z1,z2,z3,z416,z4,z6]),(0,[z1,z2,z3,z870,z5,z6])],[(0,[z1,z2,z3,z4,z871,z6]),(0,[z217,z1,z135,z68,z5,z6])],[(0,[z1,z872,z3,z4,z5,z6]),(0,[z1,z2,z39,z485,z5,z6]),(0,[z1,z2,z3,z873,z5,z6]),(0,[z1,z874,z3,z4,z5,z6]),(0,[z1,z2,z875,z4,z5,z6])]],
   [[(0,[z1,z10,z4,z84,z5,z6]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z5,z676])],[(0,[z1,z3,z68,z4,z5,z495]),(0,[z108,z1,z2,z4,z537,z6]),(0,[z49,z137,z2,z4,z5,z6]),(0,[z2,z200,z818,z4,z5,z6]),(0,[z280,z2,z3,z4,z5,z396])],[(0,[z877,z1,z2,z3,z4,z6]),(0,[z137,z2,z4,z5,z175,z6]),(0,[z1,z2,z143,z138,z4,z5]),(0,[z1,z2,z3,z878,z5,z6]),(0,[z1,z3,z4,z5,z743,z22]),(0,[z94,z57,z2,z4,z5,z6])],[(0,[z348,z2,z3,z107,z5,z6])],[(0,[z1,z2,z331,z4,z5,z495]),(0,[z1,z3,z879,z4,z5,z6]),(0,[z1,z880,z3,z4,z5,z6]),(0,[z1,z2,z881,z4,z5,z6]),(0,[z89,z2,z3,z416,z4,z6]),(0,[z383,z1,z3,z4,z5,z6]),(0,[z759,z1,z25,z3,z5,z6]),(0,[z329,z2,z3,z4,z199,z33])],[(0,[z9,z1,z3,z632,z5,z6]),(1,[z49,z137,z2,z4,z5]),(0,[z639,z40,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z122]),(0,[z2,z3,z4,z5,z6,z882])],[(0,[z1,z2,z3,z883,z5,z6]),(0,[z1,z2,z3,z4,z5,z884]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z1,z886,z3,z4,z5,z6])],[(0,[z1,z2,z3,z43,z576,z5]),(0,[z85,z2,z3,z205,z4,z5]),(0,[z1,z2,z275,z3,z5,z6]),(0,[z9,z1,z231,z399,z5,z6]),(0,[z75,z1,z2,z3,z59,z6]),(0,[z1,z887,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z888,z6]),(0,[z1,z2,z4,z889,z5,z6]),(0,[z1,z2,z3,z890,z4,z5]),(0,[z9,z1,z3,z189,z5,z6]),(0,[z1,z2,z3,z4,z5,z740])],[(0,[z60,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z891,z4,z5]),(0,[z2,z818,z160,z4,z5,z6]),(0,[z1,z3,z68,z211,z5,z6]),(0,[z21,z1,z25,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z892]),(0,[z1,z2,z3,z4,z5,z893])],[(0,[z1,z2,z894,z4,z5,z6]),(0,[z151,z2,z818,z4,z5,z6]),(0,[z284,z2,z3,z139,z5,z6]),(0,[z1,z2,z895,z4,z5,z6]),(0,[z217,z89,z68,z4,z5,z6]),(0,[z57,z2,z4,z5,z95,z6]),(0,[z896,z1,z3,z4,z5,z6]),(0,[z1,z2,z897,z4,z5,z6])],[(0,[z1,z2,z3,z898,z4,z6]),(0,[z1,z2,z3,z4,z5,z899]),(0,[z1,z2,z3,z4,z5,z900]),(0,[z1,z2,z305,z143,z4,z5])],[(0,[z1,z2,z901,z4,z5,z6]),(0,[z1,z3,z4,z5,z902,z6]),(0,[z290,z1,z2,z3,z4,z6]),(0,[z1,z2,z275,z10,z5,z6]),(0,[z1,z3,z903,z4,z5,z6])],[(0,[z1,z3,z4,z84,z694,z6]),(0,[z16,z3,z4,z579,z5,z6]),(0,[z1,z2,z3,z904,z5,z6]),(0,[z905,z1,z2,z3,z5,z6]),(0,[z21,z1,z3,z5,z196,z22]),(0,[z1,z906,z3,z4,z5,z6])],[(0,[z2,z3,z107,z729,z5,z6]),(0,[z405,z217,z1,z68,z4,z6]),(0,[z89,z2,z275,z3,z5,z6]),(0,[z9,z85,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z907,z6]),(0,[z2,z3,z908,z4,z5,z6])],[(0,[z137,z1,z25,z4,z5,z6]),(0,[z1,z477,z3,z4,z5,z22]),(0,[z1,z2,z135,z3,z37,z5]),(0,[z1,z2,z3,z909,z5,z6])]],
   [[],[(0,[z1,z2,z3,z4,z910,z6]),(0,[z40,z1,z25,z3,z4,z5]),(0,[z85,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z776,z5,z6]),(0,[z1,z2,z4,z5,z799,z282])],[(0,[z40,z94,z137,z2,z4,z5]),(0,[z1,z2,z3,z4,z911,z6])],[(0,[z1,z92,z204,z4,z5,z6]),(0,[z1,z2,z3,z5,z183,z492])],[(0,[z1,z2,z3,z4,z5,z267]),(0,[z1,z2,z138,z4,z5,z6]),(0,[z290,z9,z1,z2,z3,z6]),(0,[z62,z2,z3,z4,z5,z98])],[(0,[z1,z204,z68,z4,z5,z6]),(0,[z20,z1,z391,z3,z4,z5]),(0,[z1,z2,z231,z4,z5,z6]),(0,[z912,z1,z2,z3,z5,z6])],[(0,[z1,z2,z143,z3,z4,z5]),(0,[z2,z3,z4,z41,z781,z6]),(0,[z1,z2,z153,z623,z4,z5]),(0,[z145,z1,z68,z4,z5,z6]),(0,[z448,z9,z1,z3,z5,z6]),(0,[z1,z913,z3,z4,z5,z6])],[(0,[z137,z2,z252,z4,z5,z6]),(0,[z89,z97,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z914,z6]),(0,[z1,z2,z4,z5,z6,z799]),(0,[z1,z2,z153,z4,z5,z799]),(0,[z1,z2,z3,z5,z740,z173])]],
   [[(0,[z1,z2,z3,z4,z5,z915])],[(0,[z1,z3,z431,z84,z5,z6]),(0,[z1,z916,z3,z4,z5,z6]),(0,[z137,z2,z160,z93,z5,z6])],[(0,[z40,z2,z3,z664,z4,z5]),(0,[z280,z528,z2,z3,z4,z5]),(0,[z1,z2,z3,z917,z4,z5]),(0,[z1,z2,z3,z918,z5,z6]),(0,[z172,z1,z3,z43,z5,z6])],[(0,[z290,z1,z2,z3,z86,z6]),(0,[z1,z736,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z919,z6]),(0,[z405,z151,z1,z2,z4,z6]),(0,[z89,z3,z4,z84,z5,z6]),(0,[z9,z1,z3,z399,z5,z6]),(0,[z1,z2,z4,z199,z218,z33])],[(0,[z1,z920,z3,z4,z5,z6]),(0,[z75,z504,z1,z2,z3,z6]),(0,[z1,z231,z68,z4,z5,z6]),(0,[z1,z2,z3,z921,z5,z6]),(0,[z1,z922,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z923,z6]),(0,[z1,z83,z219,z4,z5,z6]),(0,[z1,z2,z3,z121,z6,z753]),(0,[z1,z2,z924,z4,z5,z6])],[(0,[z925,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z926,z5,z6])]],
   [[(0,[z1,z2,z927,z4,z5,z6]),(0,[z87,z1,z2,z5,z268,z6]),(0,[z928,z1,z2,z4,z5,z6]),(0,[z1,z2,z929,z3,z4,z5]),(0,[z75,z1,z2,z3,z6,z123])],[(0,[z1,z2,z3,z4,z5,z930]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z137,z296,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z932]),(0,[z87,z1,z391,z4,z5,z6]),(0,[z40,z2,z3,z4,z635,z5]),(0,[z75,z164,z1,z2,z3,z6])],[(0,[z1,z2,z3,z4,z933,z6]),(0,[z1,z2,z31,z292,z109,z6]),(0,[z1,z2,z3,z121,z76,z6])],[(0,[z1,z2,z3,z159,z4,z5]),(0,[z1,z3,z4,z934,z5,z6]),(0,[z62,z2,z3,z4,z98,z63]),(0,[z40,z296,z2,z3,z4,z5]),(0,[z935,z2,z3,z4,z5,z6])],[(0,[z936,z1,z2,z3,z5,z6]),(0,[z9,z1,z3,z18,z5,z6]),(0,[z217,z1,z275,z68,z5,z6]),(0,[z94,z57,z2,z4,z5,z282]),(0,[z2,z3,z4,z199,z510,z33])],[(0,[z1,z2,z3,z937,z5,z6]),(0,[z1,z304,z938,z4,z5,z6])],[(0,[z939,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z940]),(0,[z1,z2,z3,z4,z5,z941])],[(0,[z942,z1,z2,z3,z5,z6]),(0,[z62,z20,z2,z3,z4,z63]),(0,[z1,z3,z81,z5,z268,z6]),(0,[z1,z2,z3,z943,z5,z6]),(0,[z944,z1,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z818,z4,z5,z6]),(0,[z290,z106,z1,z2,z3,z6]),(0,[z40,z2,z3,z4,z5,z386]),(0,[z1,z2,z3,z5,z98,z268]),(0,[z2,z3,z4,z5,z6,z945])],[(0,[z1,z2,z3,z946,z5,z6]),(0,[z947,z1,z3,z4,z5,z6]),(0,[z1,z42,z3,z44,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z948,z4,z5,z6]),(0,[z1,z2,z949,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z950]),(0,[z1,z3,z4,z84,z711,z6]),(0,[z1,z951,z3,z4,z5,z6])],[(0,[z1,z952,z2,z3,z4,z5]),(0,[z9,z1,z2,z3,z509,z5]),(0,[z40,z65,z2,z3,z4,z5])],[(0,[z1,z2,z3,z953,z5,z6]),(0,[z1,z2,z3,z5,z954,z6])],[(0,[z97,z747,z3,z4,z5,z6]),(0,[z1,z2,z3,z955,z5,z6]),(0,[z1,z2,z956,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z957])],[(0,[z2,z205,z331,z4,z5,z6]),(0,[z1,z74,z31,z4,z109,z6])],[(0,[z1,z2,z143,z3,z4,z561]),(0,[z1,z3,z4,z199,z342,z33])]],
   [[(0,[z1,z2,z958,z3,z5,z6]),(0,[z1,z2,z959,z3,z4,z5]),(0,[z1,z2,z3,z960,z4,z5]),(0,[z1,z2,z3,z4,z961,z6]),(0,[z1,z2,z3,z6,z753,z123])],[(0,[z89,z2,z3,z4,z5,z6]),(0,[z503,z1,z68,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z442]),(0,[z962,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z963])],[(0,[z1,z570,z304,z4,z5,z6]),(0,[z108,z1,z2,z4,z185,z6]),(0,[z1,z2,z4,z5,z95,z637])],[(0,[z1,z2,z305,z52,z5,z6]),(0,[z75,z1,z2,z3,z237,z6]),(1,[z1,z2,z4,z755,z6]),(0,[z1,z3,z4,z5,z6,z964])],[(0,[z1,z2,z4,z5,z95,z193]),(0,[z1,z2,z965,z3,z5,z6]),(0,[z9,z1,z192,z3,z5,z6])],[(0,[z2,z3,z4,z5,z781,z6]),(0,[z1,z2,z275,z3,z37,z5]),(0,[z1,z2,z3,z4,z966,z6]),(0,[z2,z3,z4,z5,z6,z967]),(0,[z1,z2,z3,z4,z5,z968]),(0,[z1,z3,z111,z292,z5,z6])],[(0,[z60,z609,z3,z4,z5,z6])],[(0,[z2,z3,z4,z729,z5,z6]),(0,[z1,z2,z4,z5,z969,z6]),(0,[z970,z2,z3,z4,z5,z6]),(0,[z94,z1,z2,z4,z5,z565]),(0,[z1,z74,z3,z238,z5,z6])]],
   [[(0,[z137,z2,z160,z409,z5,z6]),(0,[z1,z2,z3,z4,z5,z743])],[(0,[z1,z2,z3,z971,z5,z6]),(0,[z1,z546,z3,z4,z5,z45]),(0,[z1,z42,z3,z734,z5,z6]),(0,[z1,z2,z3,z4,z5,z972]),(0,[z108,z1,z2,z4,z179,z6]),(0,[z973,z1,z2,z3,z4,z5])],[(0,[z2,z200,z3,z4,z5,z267]),(0,[z1,z92,z304,z4,z5,z6]),(0,[z1,z974,z3,z4,z5,z6]),(0,[z1,z2,z975,z3,z5,z6]),(0,[z9,z1,z3,z129,z5,z6]),(0,[z2,z3,z4,z41,z5,z98]),(0,[z315,z1,z3,z84,z5,z6]),(0,[z329,z174,z2,z4,z5,z6])],[(0,[z329,z2,z3,z4,z5,z6]),(0,[z1,z3,z976,z4,z5,z6]),(1,[z40,z65,z2,z4,z5])],[(0,[z1,z3,z4,z81,z5,z6]),(0,[z1,z3,z336,z4,z561,z6]),(0,[z1,z2,z3,z4,z5,z977]),(0,[z85,z1,z2,z3,z416,z4])],[(0,[z978,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z979]),(0,[z1,z2,z980,z4,z5,z6]),(0,[z20,z1,z2,z4,z5,z88]),(0,[z1,z2,z3,z5,z981,z6]),(0,[z1,z2,z3,z982,z4,z5]),(0,[z983,z1,z3,z4,z5,z6])],[(0,[z1,z3,z44,z5,z6,z610]),(0,[z984,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z985]),(0,[z2,z3,z4,z5,z986,z6])]],
   [[(0,[z1,z2,z987,z4,z5,z6])],[(0,[z1,z42,z3,z336,z5,z6]),(0,[z1,z138,z336,z4,z5,z6]),(0,[z87,z1,z2,z4,z5,z98]),(0,[z988,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z18,z5,z6]),(0,[z1,z2,z305,z409,z5,z6]),(0,[z1,z2,z3,z989,z5,z6]),(0,[z1,z2,z509,z138,z4,z5]),(0,[z1,z2,z39,z52,z5,z6])],[(0,[z67,z1,z3,z416,z4,z6])],[(0,[z16,z97,z3,z431,z5,z6]),(0,[z1,z92,z3,z93,z5,z6]),(0,[z1,z2,z3,z4,z561,z6]),(0,[z67,z1,z3,z4,z126,z6]),(0,[z67,z1,z3,z389,z126,z6]),(0,[z1,z3,z4,z5,z711,z6]),(0,[z990,z1,z2,z3,z4,z5]),(0,[z991,z2,z3,z4,z5,z6]),(0,[z992,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z199,z229,z33])],[(0,[z290,z284,z2,z3,z139,z6]),(0,[z1,z993,z3,z4,z5,z6]),(0,[z1,z570,z68,z4,z5,z6]),(0,[z75,z1,z2,z10,z5,z6]),(0,[z1,z2,z3,z4,z5,z994]),(0,[z21,z1,z3,z4,z5,z22]),(1,[z1,z3,z4,z5,z743])],[(0,[z1,z2,z3,z4,z5,z995]),(0,[z9,z1,z3,z171,z5,z6]),(0,[z996,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z84,z408,z6]),(0,[z1,z2,z319,z86,z5,z6]),(0,[z1,z2,z997,z3,z4,z5]),(0,[z1,z2,z4,z109,z755,z6]),(0,[z1,z2,z3,z283,z199,z33])],[(0,[z1,z2,z3,z998,z5,z6]),(0,[z1,z2,z3,z999,z5,z6]),(0,[z1,z2,z135,z3,z416,z6])]],
   [[(0,[z1,z2,z3,z431,z5,z6]),(0,[z1,z2,z3,z1000,z4,z5]),(0,[z9,z1,z403,z3,z5,z6]),(0,[z1,z2,z4,z5,z95,z799]),(0,[z2,z3,z283,z5,z510,z6])],[(0,[z1,z2,z3,z4,z5,z1001]),(0,[z151,z2,z200,z4,z5,z6]),(0,[z217,z85,z1,z68,z4,z5]),(0,[z67,z1,z625,z3,z4,z6]),(0,[z1,z2,z319,z776,z5,z6])],[(0,[z1,z2,z3,z1002,z4,z5]),(0,[z1,z2,z39,z776,z5,z6]),(0,[z1,z2,z3,z43,z5,z463])],[(0,[z405,z137,z1,z2,z4,z6]),(0,[z1,z2,z1003,z4,z5,z6]),(0,[z1,z2,z4,z5,z218,z6])],[(0,[z1,z2,z3,z4,z5,z1004]),(0,[z94,z1,z2,z4,z5,z605]),(1,[z1,z3,z4,z711,z6]),(0,[z1,z2,z4,z5,z6,z1005]),(0,[z1,z2,z3,z1006,z5,z6]),(0,[z1,z1007,z3,z4,z5,z6])],[(0,[z1,z92,z68,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z461]),(0,[z67,z1,z275,z3,z5,z6])],[(0,[z1,z1008,z3,z4,z5,z6]),(0,[z284,z2,z3,z509,z139,z5]),(0,[z1,z2,z1009,z4,z5,z6]),(0,[z1,z2,z3,z121,z337,z6]),(0,[z1,z2,z1010,z4,z5,z6]),(0,[z77,z1,z2,z3,z78,z4])],[(0,[z1,z2,z1011,z4,z5,z6]),(0,[z1,z2,z1012,z4,z5,z6]),(0,[z1,z2,z1013,z3,z5,z6])]],
   [[(1,[z747,z3,z4,z5,z6]),(0,[z1,z2,z319,z409,z5,z6]),(0,[z1,z1014,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1015]),(0,[z1,z3,z1016,z4,z5,z6]),(0,[z1,z2,z3,z4,z1017,z6]),(0,[z1,z2,z1018,z3,z5,z6]),(0,[z1019,z1,z3,z4,z5,z6])],[],[(0,[z60,z240,z3,z4,z5,z6]),(0,[z97,z3,z309,z4,z5,z6]),(0,[z85,z1,z3,z4,z84,z5]),(0,[z1,z2,z3,z4,z5,z1020]),(0,[z1,z2,z776,z86,z5,z6]),(0,[z1,z2,z3,z5,z1021,z6]),(0,[z32,z1,z3,z4,z199,z33])],[(0,[z60,z311,z3,z4,z5,z6]),(0,[z16,z97,z3,z4,z5,z267]),(0,[z1,z2,z4,z5,z88,z6]),(0,[z151,z2,z574,z4,z5,z6]),(0,[z284,z2,z305,z139,z5,z6]),(0,[z62,z87,z2,z4,z63,z6]),(0,[z2,z3,z4,z5,z510,z6]),(0,[z1022,z1,z2,z3,z5,z6])],[(0,[z1023,z1,z3,z4,z5,z6]),(0,[z284,z500,z3,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z1024]),(0,[z1,z938,z68,z4,z5,z6]),(0,[z1,z83,z938,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1025])],[(0,[z137,z2,z415,z4,z5,z6]),(0,[z87,z1,z4,z81,z5,z6]),(0,[z9,z89,z3,z4,z5,z6]),(0,[z1,z1026,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1027]),(0,[z1,z1028,z3,z4,z5,z6]),(0,[z1,z4,z5,z342,z218,z6])],[(0,[z1,z2,z1029,z4,z5,z6]),(0,[z1,z2,z1030,z4,z5,z6]),(0,[z1031,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1032,z5,z6])],[(0,[z1,z391,z3,z4,z5,z6]),(0,[z1,z3,z4,z1033,z5,z6]),(0,[z405,z85,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z5,z1034])]],
   [[(0,[z1,z747,z3,z4,z5,z6]),(0,[z1,z1035,z3,z4,z5,z6]),(0,[z1,z2,z3,z1036,z4,z5]),(0,[z1,z3,z4,z5,z1037,z6])],[(0,[z137,z2,z818,z4,z5,z6]),(0,[z89,z3,z44,z4,z5,z6])],[(0,[z1,z3,z938,z4,z5,z6]),(0,[z85,z89,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1038]),(0,[z94,z432,z1,z2,z4,z5]),(0,[z1,z135,z403,z3,z5,z6]),(0,[z1039,z1,z2,z3,z4,z6])],[(0,[z1,z30,z3,z4,z711,z6]),(0,[z329,z2,z4,z5,z218,z6])],[(0,[z108,z1,z2,z181,z4,z6])],[(0,[z1,z2,z331,z4,z5,z267]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z1,z500,z138,z4,z5,z6]),(0,[z1,z2,z1041,z4,z5,z6]),(0,[z1,z2,z3,z4,z199,z310]),(0,[z1,z2,z3,z1042,z5,z6]),(0,[z85,z1,z25,z3,z4,z5]),(0,[z1,z39,z403,z52,z5,z6])],[(0,[z1,z540,z68,z4,z5,z6]),(0,[z705,z2,z3,z139,z5,z6]),(0,[z62,z526,z1,z2,z3,z6]),(0,[z1,z3,z4,z1043,z5,z6])]],
   [[(0,[z1,z2,z1044,z4,z5,z6]),(0,[z1,z500,z143,z3,z4,z5]),(0,[z1,z2,z56,z52,z5,z6])],[(0,[z1045,z1,z2,z3,z4,z5]),(0,[z280,z2,z265,z3,z4,z5]),(0,[z75,z1,z2,z3,z365,z6]),(0,[z1,z1046,z3,z4,z5,z6]),(0,[z3,z4,z5,z342,z510,z6])],[(0,[z1,z2,z1047,z3,z5,z6]),(0,[z9,z1,z3,z336,z5,z6]),(0,[z2,z3,z4,z5,z6,z1048]),(0,[z1,z2,z3,z5,z1049,z6])],[(0,[z1,z92,z3,z409,z5,z6]),(0,[z49,z2,z200,z3,z4,z5]),(0,[z2,z200,z4,z5,z6,z620]),(0,[z40,z2,z3,z4,z5,z66]),(0,[z1,z3,z43,z5,z239,z173])],[(0,[z1,z1050,z3,z4,z5,z6]),(0,[z217,z205,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z755,z6])],[(0,[z1,z2,z3,z4,z1051,z6]),(0,[z1,z1052,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1053]),(0,[z1,z2,z3,z4,z1054,z6]),(0,[z1,z2,z3,z4,z1055,z6])],[(0,[z1,z1056,z3,z4,z5,z6]),(0,[z1,z3,z1057,z4,z5,z6])],[(0,[z62,z526,z2,z3,z63,z6]),(0,[z217,z1,z938,z4,z5,z6]),(0,[z2,z3,z4,z1058,z5,z6])]],
   [[(0,[z747,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1059]),(0,[z1,z3,z4,z1060,z5,z6]),(0,[z1,z2,z4,z755,z179,z6]),(0,[z1,z2,z3,z1061,z5,z6]),(0,[z1,z2,z4,z109,z493,z6])],[(0,[z16,z97,z3,z4,z5,z6]),(0,[z137,z2,z160,z4,z5,z6]),(0,[z1,z3,z4,z5,z1062,z6]),(1,[z2,z3,z4,z781,z6]),(0,[z1,z2,z52,z776,z5,z6]),(0,[z174,z32,z1,z4,z5,z6])],[(0,[z1,z3,z44,z18,z5,z6]),(0,[z1063,z1,z2,z4,z5,z6]),(0,[z1,z1064,z3,z4,z5,z6])],[(0,[z1,z240,z3,z93,z5,z6]),(0,[z49,z151,z1,z2,z4,z5]),(0,[z2,z3,z4,z5,z117,z7]),(0,[z526,z1,z2,z5,z88,z6]),(0,[z1065,z1,z2,z4,z5,z6])],[(0,[z106,z2,z3,z5,z312,z6]),(0,[z1066,z1,z2,z3,z4,z5])],[(0,[z747,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z509,z4,z5]),(0,[z1,z2,z10,z107,z5,z6]),(0,[z1,z2,z275,z3,z416,z6]),(0,[z1,z2,z3,z5,z6,z1067]),(0,[z1,z2,z3,z5,z1068,z6]),(0,[z1069,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z809,z4])],[(0,[z1,z2,z3,z4,z1070,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z1072,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1073,z6])],[(0,[z1,z2,z3,z4,z5,z1074]),(0,[z1,z2,z27,z86,z5,z6]),(0,[z1,z2,z31,z238,z109,z6])]],
   [[(0,[z1,z2,z52,z409,z5,z6]),(0,[z1,z2,z4,z109,z508,z6]),(0,[z517,z2,z3,z139,z5,z6]),(0,[z1,z2,z1075,z4,z5,z6]),(0,[z2,z3,z4,z5,z1076,z6]),(0,[z1,z2,z4,z5,z6,z1077]),(0,[z1078,z2,z3,z4,z5,z6])],[(0,[z1,z2,z138,z4,z561,z6]),(0,[z1,z2,z3,z4,z781,z6]),(0,[z280,z2,z3,z4,z5,z117])],[(0,[z1,z2,z3,z1079,z5,z6]),(0,[z67,z85,z1,z3,z4,z5]),(0,[z9,z1,z3,z608,z5,z6]),(0,[z94,z1,z2,z372,z4,z5]),(0,[z94,z1,z2,z4,z5,z799]),(0,[z1080,z1,z2,z3,z4,z5]),(0,[z174,z1,z2,z4,z199,z33])],[(0,[z1,z2,z1081,z4,z5,z6]),(0,[z1,z2,z305,z4,z5,z6]),(0,[z1,z305,z336,z4,z5,z6]),(0,[z40,z65,z1,z2,z4,z5]),(0,[z2,z275,z3,z205,z5,z6]),(0,[z1,z2,z10,z76,z5,z6]),(0,[z1,z2,z3,z76,z683,z6]),(0,[z1,z2,z3,z5,z229,z6])],[(0,[z1,z2,z331,z4,z5,z6]),(0,[z1,z500,z3,z4,z5,z6]),(0,[z1,z83,z204,z4,z5,z6]),(0,[z1,z2,z3,z5,z268,z6]),(0,[z1,z1082,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z5,z743]),(0,[z1083,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1084,z5,z6]),(0,[z137,z470,z2,z4,z5,z6]),(0,[z1,z2,z1085,z4,z5,z6]),(0,[z1,z3,z1086,z4,z5,z6])],[(0,[z16,z3,z4,z5,z220,z6]),(0,[z1087,z1,z3,z4,z5,z6]),(0,[z1,z301,z3,z4,z5,z180]),(0,[z1,z2,z1088,z4,z5,z6]),(0,[z1089,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1090,z5,z6]),(0,[z1,z2,z3,z76,z6,z753])],[(0,[z1,z2,z3,z4,z5,z495]),(0,[z526,z1,z2,z3,z5,z6]),(0,[z1,z570,z231,z4,z5,z6]),(0,[z1,z30,z3,z111,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z1091,z6]),(0,[z284,z589,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z750,z66]),(0,[z40,z2,z4,z5,z279,z66]),(0,[z1,z1092,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z809,z4])],[(0,[z89,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1093,z6]),(0,[z1,z1094,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z451,z6]),(0,[z1,z2,z1095,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1096,z6]),(0,[z1,z2,z3,z1097,z5,z6]),(0,[z1,z2,z3,z4,z1098,z6]),(0,[z526,z87,z1,z2,z5,z6]),(0,[z1099,z1,z3,z4,z5,z6])],[(0,[z1,z3,z1100,z4,z5,z6]),(0,[z1,z2,z305,z86,z5,z6]),(0,[z75,z383,z1,z3,z6,z123]),(0,[z1,z2,z3,z5,z740,z6])],[(0,[z1,z2,z1101,z3,z5,z6]),(0,[z1,z2,z1102,z4,z5,z6]),(0,[z1,z2,z3,z573,z76,z6]),(0,[z1,z2,z3,z809,z4,z5])],[(0,[z1,z2,z1103,z4,z5,z6]),(0,[z1,z1104,z3,z4,z5,z6]),(0,[z1,z2,z153,z212,z4,z5]),(0,[z1,z2,z3,z283,z5,z6]),(0,[z1,z2,z3,z76,z553,z6])],[(0,[z1,z2,z3,z76,z555,z6]),(0,[z62,z2,z3,z4,z63,z6]),(0,[z1,z2,z3,z4,z5,z1105])],[(0,[z1,z2,z3,z1106,z5,z6]),(0,[z1,z2,z3,z1107,z5,z6]),(0,[z1108,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1109]),(0,[z1,z2,z3,z211,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1110]),(0,[z1,z2,z3,z4,z5,z1111]),(0,[z1,z1112,z3,z4,z5,z6]),(0,[z1,z391,z4,z5,z88,z6]),(0,[z9,z1,z135,z3,z5,z6]),(0,[z1,z2,z1113,z4,z5,z6])],[(0,[z16,z97,z3,z18,z5,z6]),(0,[z1114,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1115,z6]),(0,[z87,z20,z1,z2,z4,z5]),(0,[z1,z2,z3,z1116,z5,z6]),(0,[z1117,z2,z3,z4,z5,z6]),(0,[z1,z3,z111,z238,z5,z6]),(0,[z94,z1,z25,z4,z5,z282]),(1,[z1,z2,z3,z6,z753])],[(0,[z65,z1,z1072,z4,z5,z6]),(0,[z1118,z1,z3,z4,z5,z6]),(0,[z1,z1119,z3,z4,z5,z6]),(0,[z1,z2,z283,z5,z218,z6])],[(0,[z1,z2,z3,z292,z5,z6]),(0,[z329,z2,z3,z5,z229,z6])],[(0,[z1,z83,z3,z4,z5,z495]),(0,[z1,z489,z68,z4,z5,z6]),(0,[z67,z1,z3,z4,z711,z6])],[(0,[z151,z1,z2,z275,z5,z6]),(0,[z1,z2,z3,z509,z4,z561]),(0,[z140,z2,z3,z4,z699,z6]),(0,[z1,z2,z1120,z4,z5,z6]),(0,[z1,z301,z25,z3,z4,z5])],[(0,[z1,z1121,z3,z4,z5,z6]),(0,[z20,z1,z2,z3,z4,z5]),(0,[z1,z1122,z3,z4,z5,z6]),(0,[z405,z89,z2,z3,z4,z6]),(0,[z1,z2,z1123,z3,z4,z5]),(0,[z1,z2,z1124,z4,z5,z6]),(0,[z1125,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z4,z755,z6]),(0,[z1,z3,z4,z5,z6,z1126])]],
   [[(0,[z1127,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1128,z4,z5]),(0,[z1129,z1,z3,z4,z5,z6]),(0,[z1,z30,z3,z4,z84,z6])],[(0,[z1,z3,z4,z1130,z5,z6]),(0,[z1,z2,z938,z4,z5,z6]),(0,[z9,z1,z3,z379,z5,z6]),(0,[z1,z3,z44,z5,z6,z163]),(0,[z32,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z809,z4,z199])],[(0,[z137,z97,z68,z4,z5,z6]),(0,[z1,z42,z2,z305,z5,z6]),(0,[z290,z1,z3,z336,z4,z6]),(0,[z2,z3,z1131,z4,z5,z6]),(0,[z1,z2,z3,z5,z183,z333])],[(0,[z65,z1,z2,z4,z5,z6]),(0,[z1,z1132,z3,z4,z5,z6])],[(0,[z137,z85,z1,z2,z4,z5]),(0,[z1,z570,z3,z4,z5,z6]),(0,[z9,z1,z10,z399,z5,z6])],[(0,[z49,z1,z2,z3,z4,z5]),(0,[z1,z2,z305,z4,z561,z6]),(0,[z1,z83,z3,z211,z5,z6]),(0,[z1,z2,z3,z4,z5,z1133]),(0,[z174,z1,z4,z5,z342,z6])],[(0,[z67,z1,z3,z431,z5,z6]),(0,[z1,z2,z3,z4,z5,z1134]),(0,[z57,z2,z3,z4,z5,z6]),(0,[z1,z500,z3,z4,z561,z6]),(0,[z1,z2,z4,z5,z1135,z6]),(0,[z329,z2,z3,z283,z5,z6])],[(0,[z1136,z1,z3,z4,z5,z6])]],
   [[(0,[z67,z1,z3,z4,z361,z6]),(0,[z97,z240,z3,z4,z5,z6]),(1,[z2,z818,z4,z5,z6]),(0,[z1137,z1,z2,z3,z5,z6]),(0,[z1,z1138,z3,z4,z5,z6]),(0,[z62,z3,z4,z81,z63,z6]),(0,[z1,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z1139,z6])],[(0,[z151,z2,z4,z5,z6,z26]),(0,[z89,z2,z3,z37,z4,z5]),(0,[z1,z2,z3,z4,z5,z1140]),(0,[z67,z1,z3,z4,z365,z6])],[(0,[z137,z2,z3,z4,z5,z267]),(0,[z40,z2,z3,z4,z5,z605]),(0,[z1,z2,z5,z88,z268,z6]),(0,[z172,z1,z3,z5,z183,z6])],[(0,[z1,z2,z204,z4,z5,z267]),(0,[z151,z2,z205,z4,z5,z6])],[(0,[z1,z92,z3,z4,z5,z6]),(0,[z1,z2,z1141,z4,z5,z6]),(0,[z1,z2,z3,z4,z1142,z6])],[(0,[z49,z137,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z98]),(0,[z1,z2,z3,z5,z1143,z6]),(0,[z1,z2,z3,z5,z1144,z6]),(0,[z85,z1,z301,z3,z4,z5]),(0,[z67,z315,z1,z3,z5,z6]),(0,[z1145,z2,z3,z4,z5,z6]),(0,[z329,z32,z3,z4,z5,z6])],[(1,[z1,z938,z4,z5,z6]),(0,[z1,z3,z416,z111,z4,z6]),(0,[z1,z2,z3,z5,z1146,z6]),(0,[z94,z57,z2,z3,z4,z5]),(0,[z1,z3,z283,z5,z342,z6])],[(0,[z1,z1147,z3,z4,z5,z6]),(0,[z40,z65,z2,z4,z5,z6]),(0,[z2,z3,z205,z37,z4,z5]),(0,[z1,z2,z3,z4,z5,z1148]),(0,[z1,z3,z4,z5,z6,z743])]],
   [[(0,[z1,z2,z3,z1149,z4,z6]),(0,[z1,z2,z3,z4,z5,z1150]),(0,[z106,z2,z3,z107,z5,z6]),(0,[z2,z3,z4,z5,z117,z750]),(0,[z1,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z1151,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1152]),(0,[z290,z1,z500,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1153]),(0,[z1,z2,z1154,z4,z5,z6]),(0,[z1,z1155,z3,z4,z5,z6])],[(0,[z2,z200,z331,z4,z5,z6]),(0,[z1,z1156,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z488,z6]),(0,[z284,z2,z3,z729,z5,z6]),(0,[z1,z1157,z3,z4,z5,z6]),(0,[z526,z140,z1,z2,z3,z6]),(0,[z85,z1,z3,z4,z5,z22]),(0,[z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z1158,z3,z5,z6]),(0,[z1,z2,z3,z4,z1159,z5]),(0,[z21,z1,z3,z211,z5,z22])],[(0,[z1,z2,z3,z1160,z5,z6]),(0,[z1,z2,z4,z1161,z5,z6]),(0,[z65,z1,z717,z4,z5,z6]),(0,[z1,z83,z304,z4,z5,z6]),(1,[z1,z2,z4,z5,z799]),(0,[z1162,z1,z2,z4,z5,z6]),(0,[z75,z383,z1,z3,z5,z6])],[(0,[z1,z4,z81,z5,z88,z6]),(0,[z1,z2,z319,z10,z5,z6])],[(0,[z1,z1163,z3,z4,z5,z6]),(0,[z1164,z1,z2,z3,z4,z6]),(0,[z1,z2,z39,z10,z5,z6]),(0,[z1,z2,z1165,z4,z5,z6]),(0,[z9,z1,z3,z734,z5,z6]),(0,[z1,z2,z3,z1166,z4,z5]),(0,[z1,z1167,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z753])],[(0,[z1,z2,z1168,z3,z4,z5]),(0,[z1,z2,z3,z5,z1169,z6]),(0,[z1,z2,z4,z5,z6,z1170]),(0,[z1,z2,z3,z1171,z5,z6]),(0,[z1,z2,z4,z1172,z5,z6])],[(0,[z1,z2,z304,z409,z5,z6]),(0,[z1,z2,z3,z1173,z4,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 542) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 542).take 538) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1080).take 42) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1122)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [542, 538, 42] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 126).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 246).take 10).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [126, 120, 10] = true :=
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

end PEqualNP.Outside.L_meta_82285

theorem PEqualNP.Outside.L_meta_82285 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035328 * 2 ^ 32 + 3934781440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035328 * 2 ^ 32 + 3934781440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82285.solve