import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83641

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
  Nat.testBit (3941132424 * 2 ^ 32 + 3939035272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00030e86a89c21aa#64 ++ 0x00018743544e10d5#64 ++ 0xff9f1f8ff9fc63ff#64 ++ 0x7fcf8fc7fcfe31ff#64 : BitVec 256),
   (0x02a861315241cc54#64 ++ 0x01543098a920e62a#64 ++ 0x7fe8e1f1fe47fc7f#64 ++ 0xbff470f8ff23fe3f#64 : BitVec 256),
   (0x0450b65a65869698#64 ++ 0x82285b2d32c34b4c#64 ++ 0xaff0fe7e67879f99#64 ++ 0xd7f87f3f33c3cfcc#64 : BitVec 256),
   (0x897d006d87681b60#64 ++ 0x44be8036c3b40db0#64 ++ 0xcbff007f87f81fe1#64 ++ 0xe5ff803fc3fc0ff0#64 : BitVec 256),
   (0x517edb8007f76000#64 ++ 0x28bf6dc003fbb000#64 ++ 0x0d7fff8007ffe000#64 ++ 0x06bfffc003fff000#64 : BitVec 256),
   (0x3e7ffdfff8000000#64 ++ 0x1f3ffefffc000000#64 ++ 0x0e7ffffff8000000#64 ++ 0x073ffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [6, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z1 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z2 : W := mkw 0x0401245ee80897ba 0x8200922f74044bdd 0xf280007ff8001fff 0xf940003ffc000fff

def z3 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z4 : W := mkw 0x0453bedeed9eb7ba 0x8229df6f76cf5bdd 0xffffffffffffffff 0xffffffffffffffff

def z5 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z6 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z7 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf180000001fc63ff 0x78c0000000fe31ff

def z8 : W := mkw 0x3e7ffffff89c21aa 0x1f3ffffffc4e10d5 0xfffffffff9fc63ff 0x7ffffffffcfe31ff

def z9 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z10 : W := mkw 0x8101000487681b60 0x4080800243b40db0 0xcb9f000f87f81fe1 0xe5cf8007c3fc0ff0

def z11 : W := mkw 0x0000201040008410 0x0000100820004208 0x2fe0e07066079c19 0x97f070383303ce0c

def z12 : W := mkw 0x06f8f77b77c7dedc 0x837c7bbdbbe3ef6e 0xfff8ffffffc7ffff 0xfffc7fffffe3ffff

def z13 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z14 : W := mkw 0xd97fdbed87ff7b60 0x6cbfedf6c3ffbdb0 0xcfffffff87ffffe1 0xe7ffffffc3fffff0

def z15 : W := mkw 0x8955006d85281b60 0x44aa8036c2940db0 0xc297007f81b81fe1 0xe14b803fc0dc0ff0

def z16 : W := mkw 0x0400b41260000000 0x02005a0930000000 0x0400fe0060000000 0x02007f0030000000

def z17 : W := mkw 0x0000000005001200 0x0000000002800900 0x8180000007801f81 0xc0c0000003c00fc0

def z18 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xa180000007879f99 0xd0c0000003c3cfcc

def z19 : W := mkw 0x02ab6fb7faddedfe 0x0155b7dbfd6ef6ff 0xffffffffffffffff 0xffffffffffffffff

def z20 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0c7fff8000000000 0x063fffc000000000

def z21 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x00171e0e00000000 0x000b8f0700000000

def z22 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z23 : W := mkw 0x008000000241cc54 0x004000000120e62a 0x718000000647fc7f 0xb8c000000323fe3f

def z24 : W := mkw 0x0228613150000000 0x01143098a8000000 0x7fe8e1f1f844607f 0x3ff470f8fc22303f

def z25 : W := mkw 0x0000060220840088 0x0000030110420044 0xaf901e0e61840399 0x57c80f0730c201cc

def z26 : W := mkw 0x53fefbb157f7ec54 0x29ff7dd8abfbf62a 0x7ffffff1fffffc7f 0xbffffff8fffffe3f

def z27 : W := mkw 0x8c01247fe0089ff8 0xc600923ff0044ffc 0xe280007fe0001ff9 0xf140003ff0000ffc

def z28 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xfb9f000f81fc63ff 0x7dcf8007c0fe31ff

def z29 : W := mkw 0x517edf8227f76088 0x28bf6fc113fbb044 0xafffff8e67ffe399 0x57ffffc733fff1cc

def z30 : W := mkw 0x3a2f4da7b8000000 0x1d17a6d3dc000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z31 : W := mkw 0x3e7cf17950000000 0x1f3e78bca8000000 0x0060e07000000000 0x0030703800000000

def z32 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x0100000007ffe000 0x0080000003fff000

def z33 : W := mkw 0x0000020005860000 0x0000010002c30000 0x0100000007878000 0x0080000003c3c000

def z34 : W := mkw 0xbf7ffdfffd281320 0x5fbffefffe940990 0x8e7ffffff9b80380 0x473ffffffcdc01c0

def z35 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x00171e0e00000000 0x000b8f0700000000

def z36 : W := mkw 0x0a7d617dd0000000 0x053eb0bee8000000 0x0e7fe1fff8000000 0x073ff0fffc000000

def z37 : W := mkw 0x897c006907601a40 0x44be003483b00d20 0x8bf0007e07801f81 0xc5f8003f03c00fc0

def z38 : W := mkw 0x8d7db67fe7ee9ff8 0xc6bedb3ff3f74ffc 0xeffffe7fe7ff9ff9 0xf7ffff3ff3ffcffc

def z39 : W := mkw 0x017c000007600000 0x00be000003b00000 0x097f000007f80000 0x04bf800003fc0000

def z40 : W := mkw 0x43a8633157f7ec54 0x21d43198abfbf62a 0x7fe8e1f1fffffc7f 0xbff470f8fffffe3f

def z41 : W := mkw 0x0000040220000000 0x0000020110000000 0x0e101e0e60000000 0x07080f0730000000

def z42 : W := mkw 0x3a2f49a598000000 0x1d17a4d2cc000000 0x000f018198000000 0x000780c0cc000000

def z43 : W := mkw 0x017d000487680120 0x00be800243b40090 0xcbff000f87f803e1 0x65ff8007c3fc01f0

def z44 : W := mkw 0x0000221045869698 0x8000110822c34b4c 0xafe0e07067879f99 0xd7f0703833c3cfcc

def z45 : W := mkw 0x0154000005200000 0x00aa000002900000 0x0017000001b80000 0x000b800000dc0000

def z46 : W := mkw 0x0000000000000000 0x0000000000000000 0x718000000044607f 0x38c000000022303f

def z47 : W := mkw 0x0228613150000000 0x01143098a8000000 0x0060e07000000000 0x0030703800000000

def z48 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z49 : W := mkw 0x0400245a60009698 0x8200122d30004b4c 0xa280007e60001f99 0xd140003f30000fcc

def z50 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x00171e0001b80000 0x000b8f0000dc0000

def z51 : W := mkw 0x997fd9ed87681b60 0x4cbfecf6c3b40db0 0xcfffffff87f81fe1 0xe7ffffffc3fc0ff0

def z52 : W := mkw 0x8955004c85281320 0x44aa802642940990 0x8017000e01b80380 0x400b800700dc01c0

def z53 : W := mkw 0x897f0eefaffc3bea 0x44bf8777d7fe1df5 0xffff1ffffffc7fff 0xffff8ffffffe3fff

def z54 : W := mkw 0x0003088488000000 0x0001844244000000 0x000f018198000000 0x000780c0cc000000

def z55 : W := mkw 0xc97d026d87ff7b60 0x64be8136c3ffbdb0 0xcbff007f87ffffe1 0xe5ff803fc3fffff0

def z56 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z57 : W := mkw 0x897c006907601a40 0x44be003483b00d20 0x0060007006001c00 0x8030003803000e00

def z58 : W := mkw 0x2e032cfff8000000 0x1701967ffc000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z59 : W := mkw 0x0050004805001200 0x0028002402800900 0x8bf0007e07801f81 0xc5f8003f03c00fc0

def z60 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0400ff8078000000 0x02007fc03c000000

def z61 : W := mkw 0x8bfd617dd769df74 0x45feb0beebb4efba 0xffffe1ffffffffff 0xfffff0ffffffffff

def z62 : W := mkw 0x02a8613150008c54 0x01543098a800462a 0x7ee8e1f1f8001c7f 0xbf7470f8fc000e3f

def z63 : W := mkw 0x00010406a80801aa 0x00008203540400d5 0xf280000ff80003ff 0x79400007fc0001ff

def z64 : W := mkw 0x1056988000000000 0x082b4c4000000000 0x00171e0000000000 0x000b8f0000000000

def z65 : W := mkw 0x512e498002716000 0x289724c00138b000 0x000f018000786000 0x000780c0003c3000

def z66 : W := mkw 0x7f7ffdfffa716000 0x3fbffefffd38b000 0x0e7ffffff8786000 0x073ffffffc3c3000

def z67 : W := mkw 0x00530ecead9c33aa 0x0029876756ce19d5 0xffff1ffffffc7fff 0xffff8ffffffe3fff

def z68 : W := mkw 0x517ed98007634000 0x28bf6cc003b1a000 0x0c7fff8006038000 0x063fffc00301c000

def z69 : W := mkw 0x3e7ffdfff80801aa 0x1f3ffefffc0400d5 0xfefffffff80003ff 0x7f7ffffffc0001ff

def z70 : W := mkw 0x0000002100000840 0x0000001080000420 0x4280007180001c61 0xa1400038c0000e30

def z71 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z72 : W := mkw 0x0003088488182122 0x00018442440c1091 0x500f018198786066 0x280780c0cc3c3033

def z73 : W := mkw 0x3c57bcdee8000000 0x1e2bde6f74000000 0x0e77fe7e60000000 0x073bff3f30000000

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x7f880181f844607f 0x3fc400c0fc22303f

def z75 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xffff01fffffc7fff 0xffff80fffffe3fff

def z76 : W := mkw 0x0001000480080120 0x0000800240040090 0xcb9f000f81f803e1 0x65cf8007c0fc01f0

def z77 : W := mkw 0x3e7ffdfffa400840 0x1f3ffefffd200420 0x4ffffffffe401c61 0xa7ffffffff200e30

def z78 : W := mkw 0x0450b05845029610 0x8228582c22814b08 0x0060e07006039c00 0x803070380301ce00

def z79 : W := mkw 0x517fdb848fff6122 0x28bfedc247ffb091 0x5d7fff819fffe066 0x2ebfffc0cffff033

def z80 : W := mkw 0x897d006d87601a40 0x44be8036c3b00d20 0x0a7f007f86001c00 0x853f803fc3000e00

def z81 : W := mkw 0x0228613150000000 0x01143098a8000000 0x0e68e1f1f8000000 0x073470f8fc000000

def z82 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0e70fe7e60000000 0x07387f3f30000000

def z83 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0x8070fe7e07839f80 0xc0387f3f03c1cfc0

def z84 : W := mkw 0x2e01247ff8000000 0x1700923ffc000000 0x0200007ff8000000 0x0100003ffc000000

def z85 : W := mkw 0x517cd10007634000 0x28be688003b1a000 0x0060e00006038000 0x003070000301c000

def z86 : W := mkw 0x7d7fdfceaff76000 0x3ebfefe757fbb000 0x0d7fff8e07ffe000 0x06bfffc703fff000

def z87 : W := mkw 0x8100000007681b60 0x4080000003b40db0 0xc180000007f81fe1 0xe0c0000003fc0ff0

def z88 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x0060e07006039c00 0x803070380301ce00

def z89 : W := mkw 0xd97edbe907f77a40 0x6cbf6df483fbbd20 0x0d7ffff007fffc00 0x86bffff803fffe00

def z90 : W := mkw 0x0003088488182122 0x00018442440c1091 0x7f8f0181f87c607f 0x3fc780c0fc3e303f

def z91 : W := mkw 0x897d026d87ee9ff8 0xc4be8136c3f74ffc 0xebff007f87ff9ff9 0xf5ff803fc3ffcffc

def z92 : W := mkw 0x5002498000116000 0x280124c00008b000 0x0000018000006000 0x000000c000003000

def z93 : W := mkw 0x087f0cefa8000000 0x043f8677d4000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z94 : W := mkw 0xbd7f9cefaf681b60 0x5ebfce77d7b40db0 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z95 : W := mkw 0x517edb8007f7f698 0xa8bf6dc003fbfb4c 0xadffff8007ffff99 0xd6ffffc003ffffcc

def z96 : W := mkw 0x897d066fa7ec1be8 0x44be8337d3f60df4 0xefff1e7fe7fc1ff9 0xf7ff8f3ff3fe0ffc

def z97 : W := mkw 0x517edbc807f77200 0x28bf6de403fbb900 0x8ffffffe07ffff81 0xc7ffffff03ffffc0

def z98 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0x8077007e07b81f80 0xc03b803f03dc0fc0

def z99 : W := mkw 0x022b6db7f8000000 0x0115b6dbfc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z100 : W := mkw 0x02a8412112414844 0x015420908920a422 0x5008018198406066 0x280400c0cc203033

def z101 : W := mkw 0x3e7ffffffd861288 0x9f3ffffffec30944 0x8e7ffffff9800380 0x473ffffffcc001c0

def z102 : W := mkw 0xbffffdffff69df74 0x5ffffeffffb4efba 0xffffffffffffffff 0xffffffffffffffff

def z103 : W := mkw 0x89fd006d8769df74 0x44fe8036c3b4efba 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z104 : W := mkw 0x8bfd207dd7689f74 0x45fe903eebb44fba 0xfbff007ffff81fff 0xfdff803ffffc0fff

def z105 : W := mkw 0x007c000000000000 0x003e000000000000 0x087f000000000000 0x043f800000000000

def z106 : W := mkw 0x4100020005b62000 0x2080010002db1000 0x0000000001b80000 0x0000000000dc0000

def z107 : W := mkw 0x0028410002414000 0x001420800120a000 0x0d68e1800647e000 0x06b470c00323f000

def z108 : W := mkw 0x897d416d87695b60 0x44bea0b6c3b4adb0 0xcfffe1ff87ffffe1 0xe7fff0ffc3fffff0

def z109 : W := mkw 0x06f8f57b7241cc54 0x037c7abdb920e62a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z110 : W := mkw 0x0400b61260868498 0x82005b093043424c 0x2400fe0060078018 0x12007f003003c00c

def z111 : W := mkw 0x5002db8000976000 0x28016dc0004bb000 0x0400ff800007e000 0x02007fc00003f000

def z112 : W := mkw 0x0450964a25861288 0x82284b2512c30944 0x80101e0e01800380 0x40080f0700c001c0

def z113 : W := mkw 0xbf7ffdfffa680960 0x5fbffefffd3404b0 0x4e7ffffff8780060 0x273ffffffc3c0030

def z114 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x0d1f1f8001fc6000 0x068f8fc000fe3000

def z115 : W := mkw 0x0000060220840088 0x0000030110420044 0xff981f8ff9c463ff 0x7fcc0fc7fce231ff

def z116 : W := mkw 0x02832eb7f89cadfe 0x0141975bfc4e56ff 0xff9f1ffff9fc7fff 0xffcf8ffffcfe3fff

def z117 : W := mkw 0x0c7db47fe0000000 0x063eda3ff0000000 0x0e7ffe7fe0000000 0x073fff3ff0000000

def z118 : W := mkw 0x02826f927895e49e 0x014137c93c4af24f 0x3400ff807807e01e 0x1a007fc03c03f00f

def z119 : W := mkw 0x3e7efdfb78000000 0x1f3f7efdbc000000 0x0460fff078000000 0x02307ff83c000000

def z120 : W := mkw 0x34029c8228000000 0x1a014e4114000000 0x00001e0000000000 0x00000f0000000000

def z121 : W := mkw 0xd92f49a582796960 0x6c97a4d2c13cb4b0 0x400f018180786060 0x200780c0c03c3030

def z122 : W := mkw 0x517fdf86afff61aa 0x28bfefc357ffb0d5 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z123 : W := mkw 0x8bad412592694964 0x45d6a092c934a4b2 0x500f018198786066 0x280780c0cc3c3033

def z124 : W := mkw 0x028061105001c414 0x014030882800e20a 0x3400e1807807e01e 0x1a0070c03c03f00f

def z125 : W := mkw 0x3e7ffdfffd001200 0x1f3ffefffe800900 0x8fffffffff801f81 0xc7ffffffffc00fc0

def z126 : W := mkw 0x00020c8228000000 0x0001064114000000 0x04001f8078000000 0x02000fc03c000000

def z127 : W := mkw 0x51579e86adbe21aa 0x28abcf4356df10d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z128 : W := mkw 0x0000201040008410 0x0000100820004208 0x2280007060001c19 0x9140003830000e0c

def z129 : W := mkw 0x4180020007f7ec54 0x20c0010003fbf62a 0x7180000007fffc7f 0xb8c0000003fffe3f

def z130 : W := mkw 0xd97cd16907635a40 0x6cbe68b483b1ad20 0x0060e07006039c00 0x803070380301ce00

def z131 : W := mkw 0x0450b45a65029610 0x82285a2d32814b08 0x0e70fe7e66039c00 0x87387f3f3301ce00

def z132 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x0d68e1f00647fc00 0x86b470f80323fe00

def z133 : W := mkw 0x0028002102400840 0x0014001081200420 0x4be8007186401c61 0xa5f40038c3200e30

def z134 : W := mkw 0x5102db8007f76000 0x28816dc003fbb000 0x0500ff8007ffe000 0x02807fc003fff000

def z135 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf6801f8ff80463ff 0x7b400fc7fc0231ff

def z136 : W := mkw 0x517cd10007634000 0x28be688003b1a000 0x0d68e1800647e000 0x06b470c00323f000

def z137 : W := mkw 0x0050b21045868410 0x0028590822c34208 0x2ff0fe7067879c19 0x97f87f3833c3ce0c

def z138 : W := mkw 0x892d002582680960 0x44968012c13404b0 0x400f000180780060 0x20078000c03c0030

def z139 : W := mkw 0xc100020007ff7b60 0x6080010003ffbdb0 0xc180000007ffffe1 0xe0c0000003fffff0

def z140 : W := mkw 0x3c7fddcea8000000 0x1e3feee754000000 0x0c7fff8e00000000 0x063fffc700000000

def z141 : W := mkw 0x0050920005860000 0x0028490002c30000 0x0d70fe0007878000 0x06b87f0003c3c000

def z142 : W := mkw 0x3c54904800000000 0x1e2a482400000000 0x0000000000000000 0x0000000000000000

def z143 : W := mkw 0x8100020007fc3bea 0x4080010003fe1df5 0xf180000007fc7fff 0xf8c0000003fe3fff

def z144 : W := mkw 0x0000201040000000 0x0000100820000000 0x0e60e07060000000 0x0730703830000000

def z145 : W := mkw 0x0000060220840088 0x0000030110420044 0x24001e0060040018 0x12000f003002000c

def z146 : W := mkw 0x7f7cf17957634000 0x3fbe78bcabb1a000 0x0060e07006038000 0x003070380301c000

def z147 : W := mkw 0x3e7df57ff8000000 0x1f3efabffc000000 0x0260e07ff8000000 0x0130703ffc000000

def z148 : W := mkw 0x557effda67f76000 0x2abf7fed33fbb000 0x0f7ffffe67ffe000 0x07bfffff33fff000

def z149 : W := mkw 0x8d7db47fe7681b60 0x46beda3ff3b40db0 0xcffffe7fe7f81fe1 0xe7ffff3ff3fc0ff0

def z150 : W := mkw 0x0000000005029610 0x8000000002814b08 0x0000000006039c00 0x800000000301ce00

def z151 : W := mkw 0x117ed98007600000 0x08bf6cc003b00000 0x0d7fff8007f80000 0x06bfffc003fc0000

def z152 : W := mkw 0x53fefbb157f7ec54 0x29ff7dd8abfbf62a 0x0d7ffff007fffc00 0x86bffff803fffe00

def z153 : W := mkw 0x0680f7127087c49c 0x83407b893843e24e 0x3400ff807807e01e 0x1a007fc03c03f00f

def z154 : W := mkw 0x017c920007e60000 0x00be490003f30000 0x0d7ffe0007ff8000 0x06bfff0003ffc000

def z155 : W := mkw 0x367efd9278000000 0x1b3f7ec93c000000 0x0c7fff8078000000 0x063fffc03c000000

def z156 : W := mkw 0x8801006d80081b60 0x44008036c0040db0 0xc280007f80001fe1 0xe140003fc0000ff0

def z157 : W := mkw 0x3e7ffdfffd029610 0x9f3ffefffe814b08 0x0e7ffffffe039c00 0x873fffffff01ce00

def z158 : W := mkw 0x0453bedeed869698 0x8229df6f76c34b4c 0xafffffffff879f99 0xd7ffffffffc3cfcc

def z159 : W := mkw 0x0002088000000000 0x0001044000000000 0x0c1f1f8000000000 0x060f8fc000000000

def z160 : W := mkw 0xbf7ffdffff601a40 0x5fbffeffffb00d20 0x0e7ffffffe001c00 0x873fffffff000e00

def z161 : W := mkw 0x0050024805869698 0x8028012402c34b4c 0xabf0007e07879f99 0xd5f8003f03c3cfcc

def z162 : W := mkw 0x8100000005281320 0x4080000002940990 0x8000000001b80380 0x4000000000dc01c0

def z163 : W := mkw 0x3aaf69b5da41cc54 0x1d57b4daed20e62a 0x7fefe1f1fe47fc7f 0xbff7f0f8ff23fe3f

def z164 : W := mkw 0x0001000488080122 0x0000800244040091 0x5000000198000066 0x28000000cc000033

def z165 : W := mkw 0x087d006d85001200 0x043e8036c2800900 0x8bff007f87801f81 0xc5ff803fc3c00fc0

def z166 : W := mkw 0x8bad6135d269cd74 0x45d6b09ae934e6ba 0x7fefe1f1fe7ffc7f 0xbff7f0f8ff3ffe3f

def z167 : W := mkw 0x3e57bcfff8000000 0x1f2bde7ffc000000 0x02171e7ff8000000 0x010b8f3ffc000000

def z168 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x5e1f1f8ff8786066 0x2f0f8fc7fc3c3033

def z169 : W := mkw 0x8550b65a67ee9ff8 0xc2a85b2d33f74ffc 0xeff0fe7e67ff9ff9 0xf7f87f3f33ffcffc

def z170 : W := mkw 0x8100000007601a40 0x4080000003b00d20 0x0000000006001c00 0x8000000003000e00

def z171 : W := mkw 0x022b6fb7f89c21aa 0x0115b7dbfc4e10d5 0xfffffffff9fc63ff 0x7ffffffffcfe31ff

def z172 : W := mkw 0x0280203150008c54 0x01401018a800462a 0x72800071f8001c7f 0xb9400038fc000e3f

def z173 : W := mkw 0xbf7cf17957601a40 0x5fbe78bcabb00d20 0x0060e07006001c00 0x8030703803000e00

def z174 : W := mkw 0x52aafbb152d7ec54 0x29557dd8a96bf62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z175 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xff880181f9fc63ff 0x7fc400c0fcfe31ff

def z176 : W := mkw 0x2e01247ff8009698 0x9700923ffc004b4c 0xa280007ff8001f99 0xd140003ffc000fcc

def z177 : W := mkw 0x4100020007f7f698 0xa080010003fbfb4c 0xa180000007ffff99 0xd0c0000003ffffcc

def z178 : W := mkw 0xd97f49ed87797b60 0x6cbfa4f6c3bcbdb0 0xcbff01ff87f87fe1 0xe5ff80ffc3fc3ff0

def z179 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x3460e1f07e07fc1e 0x9a3070f83f03fe0f

def z180 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x0d77fe0007bf8000 0x06bbff0003dfc000

def z181 : W := mkw 0x8bfd416d97695b64 0x45fea0b6cbb4adb2 0xdbff01ff9ff87fe7 0xedff80ffcffc3ff3

def z182 : W := mkw 0x8955004c85281320 0x44aa802642940990 0x8bf7007e07b81f81 0xc5fb803f03dc0fc0

def z183 : W := mkw 0x897c006907601a40 0x44be003483b00d20 0x4be8007186401c61 0xa5f40038c3200e30

def z184 : W := mkw 0x00020e822894208a 0x00010741144a1045 0x34001f807804601e 0x1a000fc03c02300f

def z185 : W := mkw 0x7ffffffffff7ec54 0x3ffffffffffbf62a 0x7ffffffffffffc7f 0xbffffffffffffe3f

def z186 : W := mkw 0x0450944a20000000 0x02284a2510000000 0x00101e0e00000000 0x00080f0700000000

def z187 : W := mkw 0x2e29657ff8000000 0x1714b2bffc000000 0x0e68e1fff8000000 0x073470fffc000000

def z188 : W := mkw 0x017c410007614000 0x00be208003b0a000 0x0d7fe18007ffe000 0x06bff0c003fff000

def z189 : W := mkw 0xbe7ffdfff8081b60 0x5f3ffefffc040db0 0xcefffffff8001fe1 0xe77ffffffc000ff0

def z190 : W := mkw 0x517cd30007f76000 0x28be698003fbb000 0x0160e00007ffe000 0x00b0700003fff000

def z191 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0x2460fe7066079c18 0x92307f383303ce0c

def z192 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x71e0e0700647fc7f 0xb8f070380323fe3f

def z193 : W := mkw 0x0000020000840088 0x0000010000420044 0xa180000001840399 0x50c0000000c201cc

def z194 : W := mkw 0x3e7ffdfff8182122 0x1f3ffefffc0c1091 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z195 : W := mkw 0x3603fd96f8000000 0x1b01fecb7c000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z196 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xd01f1f8f99f863e6 0x680f8fc7ccfc31f3

def z197 : W := mkw 0x3f7ffdffff600000 0x1fbffeffffb00000 0x0f7ffffffff80000 0x07bffffffffc0000

def z198 : W := mkw 0x53fefb9057f7e414 0x29ff7dc82bfbf20a 0x3d7fff807fffe01e 0x1ebfffc03ffff00f

def z199 : W := mkw 0xdd7fffffe7fffff8 0xeebffffff3fffffc 0xefffffffe7fffff9 0xf7fffffff3fffffc

def z200 : W := mkw 0x008000000241cc54 0x004000000120e62a 0x7f880181fe47fc7f 0xbfc400c0ff23fe3f

def z201 : W := mkw 0x8ffdf77ff7efdffc 0xc7fefbbffbf7effe 0xffffffffffffffff 0xffffffffffffffff

def z202 : W := mkw 0x0228613152400840 0x01143098a9200420 0x4fe8e1f1fe401c61 0xa7f470f8ff200e30

def z203 : W := mkw 0x3652ffda7d869698 0x9b297fed3ec34b4c 0xaff0fffe7f879f99 0xd7f87fff3fc3cfcc

def z204 : W := mkw 0x2a01002598000000 0x15008012cc000000 0x0000000198000000 0x00000000cc000000

def z205 : W := mkw 0x8901006d87681b60 0x44808036c3b40db0 0xc380007f87f81fe1 0xe1c0003fc3fc0ff0

def z206 : W := mkw 0x087d006d80000000 0x043e8036c0000000 0x0a7f007f80000000 0x053f803fc0000000

def z207 : W := mkw 0x4100020007ff61aa 0x2080010003ffb0d5 0xf180000007ffe3ff 0x78c0000003fff1ff

def z208 : W := mkw 0x3682fd927801c414 0x1b417ec93c00e20a 0x3400ff807807e01e 0x1a007fc03c03f00f

def z209 : W := mkw 0x3e03fdfff8000000 0x1f01fefffc000000 0x0600fffff8000000 0x03007ffffc000000

def z210 : W := mkw 0x4100000007634000 0x2080000003b1a000 0x0000000006038000 0x000000000301c000

def z211 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x0e68e1f1fe039c00 0x873470f8ff01ce00

def z212 : W := mkw 0x8128002107681b60 0x4094001083b40db0 0xcbe8007187f81fe1 0xe5f40038c3fc0ff0

def z213 : W := mkw 0x0403be96e89ea5ba 0x8201df4b744f52dd 0xff9fff8ff9ffe3ff 0x7fcfffc7fcfff1ff

def z214 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xf380000ff9fc63ff 0x79c00007fcfe31ff

def z215 : W := mkw 0xd9579acc85be3320 0x6cabcd6642df1990 0x80171e0e01b80380 0x400b8f0700dc01c0

def z216 : W := mkw 0x7f7ffdffff634000 0x3fbffeffffb1a000 0x0e7ffffffe038000 0x073fffffff01c000

def z217 : W := mkw 0x0080020007c7dedc 0x8040010003e3ef6e 0xf180000007c7ffff 0xf8c0000003e3ffff

def z218 : W := mkw 0x50029a8000962000 0x28014d40004b1000 0x00001e0000000000 0x00000f0000000000

def z219 : W := mkw 0x0450b45a60009698 0x82285a2d30004b4c 0xaef0fe7e60001f99 0xd7787f3f30000fcc

def z220 : W := mkw 0x008000000001c414 0x004000000000e20a 0x300000000007e01e 0x180000000003f00f

def z221 : W := mkw 0x3e57fddef8000000 0x1f2bfeef7c000000 0x0417ff8e78000000 0x020bffc73c000000

def z222 : W := mkw 0x7e7ffffff8976000 0x3f3ffffffc4bb000 0x0e7ffffff807e000 0x073ffffffc03f000

def z223 : W := mkw 0x8829006d82481b60 0x44148036c1240db0 0xcbe8007f86401fe1 0xe5f4003fc3200ff0

def z224 : W := mkw 0x000002000094208a 0x00000100004a1045 0x300000000004601e 0x180000000002300f

def z225 : W := mkw 0xbb2f49a59a680960 0x5d97a4d2cd3404b0 0x400f018198780060 0x200780c0cc3c0030

def z226 : W := mkw 0x0280201050008414 0x014010082800420a 0x300000007800001e 0x180000003c00000f

def z227 : W := mkw 0x0050900000000000 0x0028480000000000 0x0c70fe0000000000 0x06387f0000000000

def z228 : W := mkw 0x517fdf86afff61aa 0x28bfefc357ffb0d5 0x8d7fff8e07ffe380 0x46bfffc703fff1c0

def z229 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf2971e0ff9b803ff 0x794b8f07fcdc01ff

def z230 : W := mkw 0x3a2c412110000000 0x1d16209088000000 0x0000000000000000 0x0000000000000000

def z231 : W := mkw 0x017c000007600000 0x00be000003b00000 0x0060000006000000 0x0030000003000000

def z232 : W := mkw 0x127ef9b150000000 0x093f7cd8a8000000 0x0e7ffff1f8000000 0x073ffff8fc000000

def z233 : W := mkw 0x89570eceadbc33aa 0x44ab876756de19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z234 : W := mkw 0x0001000480080120 0x0000800240040090 0xff9f018ff9fc63ff 0x7fcf80c7fcfe31ff

def z235 : W := mkw 0x3652fdda78000000 0x1b297eed3c000000 0x0e70fffe78000000 0x07387fff3c000000

def z236 : W := mkw 0x5052db8005976000 0x28296dc002cbb000 0x0d70ff800787e000 0x06b87fc003c3f000

def z237 : W := mkw 0x0000000000182122 0x00000000000c1091 0x5000000000786066 0x28000000003c3033

def z238 : W := mkw 0x0453bcdee8000000 0x0229de6f74000000 0x0e7ffffff8000000 0x073ffffffc000000

def z239 : W := mkw 0x3602ff927894208a 0x1b017fc93c4a1045 0x3400ff807804601e 0x1a007fc03c02300f

def z240 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x728801f1f8407c7f 0xb94400f8fc203e3f

def z241 : W := mkw 0x892f0ea7aafc29ea 0x44978753d57e14f5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z242 : W := mkw 0x8bfd617dd769df74 0x45feb0beebb4efba 0xcbffe07f87fb9fe1 0xe5fff03fc3fdcff0

def z243 : W := mkw 0x897d004c87681320 0x44be802643b40990 0x897f000e07f80380 0x44bf800703fc01c0

def z244 : W := mkw 0x517ed98002716000 0x28bf6cc00138b000 0x0c7fff8000786000 0x063fffc0003c3000

def z245 : W := mkw 0x107fdd86a8000000 0x083feec354000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z246 : W := mkw 0x2e00207950000000 0x1700103ca8000000 0x0000007000000000 0x0000003800000000

def z247 : W := mkw 0x0450b65a65860000 0x02285b2d32c30000 0x0f70fe7e67878000 0x07b87f3f33c3c000

def z248 : W := mkw 0x7f7ffffffff76000 0x3fbffffffffbb000 0x0f7fffffffffe000 0x07bffffffffff000

def z249 : W := mkw 0xbf7ffffffffc3bea 0x5fbffffffffe1df5 0xfffffffffffc7fff 0xfffffffffffe3fff

def z250 : W := mkw 0x0450b61265868498 0x82285b0932c3424c 0x2d70fe0067878018 0x16b87f0033c3c00c

def z251 : W := mkw 0x8955004c87681b60 0x44aa802643b40db0 0xc197000e07f81fe1 0xe0cb800703fc0ff0

def z252 : W := mkw 0x0280203150008c54 0x01401018a800462a 0x7fe0e071fe079c7f 0xbff07038ff03ce3f

def z253 : W := mkw 0x0afd617dd241cc54 0x057eb0bee920e62a 0x7fffe1fffe47fc7f 0xbffff0ffff23fe3f

def z254 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0077fe0007bb8000 0x003bff0003ddc000

def z255 : W := mkw 0x2e01247ff80801aa 0x1700923ffc0400d5 0xf280007ff80003ff 0x7940003ffc0001ff

def z256 : W := mkw 0x0000020000942000 0x00000100004a1000 0x0100000001fc6000 0x0080000000fe3000

def z257 : W := mkw 0x892d006d82681b60 0x44968036c1340db0 0xc28f007f80781fe1 0xe147803fc03c0ff0

def z258 : W := mkw 0x02f861795741de54 0x017c30bcaba0ef2a 0xfff8e1ffffc7ffff 0xfffc70ffffe3ffff

def z259 : W := mkw 0x147effda65869698 0x8a3f7fed32c34b4c 0xaffffffe67879f99 0xd7ffffff33c3cfcc

def z260 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x00171e0001b80000 0x000b8f0000dc0000

def z261 : W := mkw 0x3a2f49a598182122 0x1d17a4d2cc0c1091 0x500f018198786066 0x280780c0cc3c3033

def z262 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0xf18f018199fc63ff 0x78c780c0ccfe31ff

def z263 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z264 : W := mkw 0x517fdf86aff76000 0x28bfefc357fbb000 0x0f7fff8fffffe000 0x07bfffc7fffff000

def z265 : W := mkw 0x3807088488000000 0x1c03844244000000 0x0007000000000000 0x0003800000000000

def z266 : W := mkw 0x53fcf1315763cc54 0x29fe7898abb1e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z267 : W := mkw 0x0678f57b70000000 0x033c7abdb8000000 0x0e78fffff8000000 0x073c7ffffc000000

def z268 : W := mkw 0x087d006d82400840 0x043e8036c1200420 0x4bff007f86401c61 0xa5ff803fc3200e30

def z269 : W := mkw 0x3c7f9cefa8000000 0x1e3fce77d4000000 0x0a7f1e7f80000000 0x053f8f3fc0000000

def z270 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0xfe9f1f8ff80003ff 0x7f4f8fc7fc0001ff

def z271 : W := mkw 0x7602ff9278976000 0x3b017fc93c4bb000 0x0400ff807807e000 0x02007fc03c03f000

def z272 : W := mkw 0x0228613150008410 0x01143098a8004208 0x2fe8e1f1fe079c19 0x97f470f8ff03ce0c

def z273 : W := mkw 0x557fffdeeffff7ba 0xaabfffef77fffbdd 0xffffffffffffffff 0xffffffffffffffff

def z274 : W := mkw 0x3efcf1795241cc54 0x1f7e78bca920e62a 0x0060e07006039c00 0x803070380301ce00

def z275 : W := mkw 0x818000000769df74 0x40c0000003b4efba 0xf180000007ffffff 0xf8c0000003ffffff

def z276 : W := mkw 0x557effda67f7f698 0xaabf7fed33fbfb4c 0xaffffffe67ffff99 0xd7ffffff33ffffcc

def z277 : W := mkw 0x02a8633157c7dedc 0x81543198abe3ef6e 0xffe8e1f1ffc7ffff 0xfff470f8ffe3ffff

def z278 : W := mkw 0x187fd9ed80000000 0x0c3fecf6c0000000 0x0e7fffff80000000 0x073fffffc0000000

def z279 : W := mkw 0x0000020000868498 0x800001000043424c 0x2000000000078018 0x100000000003c00c

def z280 : W := mkw 0x0400265a60849698 0x8200132d30424b4c 0xaf901e7e61841f99 0xd7c80f3f30c20fcc

def z281 : W := mkw 0x53fcf1315763cc54 0x29fe7898abb1e62a 0x0060e07006039c00 0x803070380301ce00

def z282 : W := mkw 0x3efffdfff801c414 0x1f7ffefffc00e20a 0x3e7ffffff807e01e 0x1f3ffffffc03f00f

def z283 : W := mkw 0x36aafdb37a41cc54 0x1b557ed9bd20e62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z284 : W := mkw 0x00010406a80801aa 0x00008203540400d5 0xfb9f000ff9f803ff 0x7dcf8007fcfc01ff

def z285 : W := mkw 0x0478b67b67c69ed8 0x823c5b3db3e34f6c 0xeff8fe7fe7c79ff9 0xf7fc7f3ff3e3cffc

def z286 : W := mkw 0x0450b05845029610 0x8228582c22814b08 0x2fe0e07066079c19 0x97f070383303ce0c

def z287 : W := mkw 0x897c006907601a40 0x44be003483b00d20 0x097f007007f81c00 0x84bf803803fc0e00

def z288 : W := mkw 0x028061105241cc54 0x014030882920e62a 0x7580e1807e47fc7f 0xbac070c03f23fe3f

def z289 : W := mkw 0x00030c86a8080120 0x0001864354040090 0xcf9f1f8ff9f803e1 0x67cf8fc7fcfc01f0

def z290 : W := mkw 0x897f0cefaf681b60 0x44bf8677d7b40db0 0xcfff1ffffff81fe1 0xe7ff8ffffffc0ff0

def z291 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xaf971e0e61bc0399 0x57cb8f0730de01cc

def z292 : W := mkw 0x0000020005861288 0x8000010002c30944 0x8000000001800380 0x4000000000c001c0

def z293 : W := mkw 0x0478f75a67c7d698 0x823c7bad33e3eb4c 0xaff8fffe67c7ff99 0xd7fc7fff33e3ffcc

def z294 : W := mkw 0x512edb8002f76000 0x28976dc0017bb000 0x040fff80007fe000 0x0207ffc0003ff000

def z295 : W := mkw 0x0001000480080120 0x0000800240040090 0xc280000f800003e1 0x61400007c00001f0

def z296 : W := mkw 0x4128430007f76000 0x2094218003fbb000 0x0d68e18007ffe000 0x06b470c003fff000

def z297 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x04001f8000046000 0x02000fc000023000

def z298 : W := mkw 0x3c579ecead861288 0x9e2bcf6756c30944 0x80171e0e01800380 0x400b8f0700c001c0

def z299 : W := mkw 0x107cd10000000000 0x083e688000000000 0x0060e00000000000 0x0030700000000000

def z300 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x2fe0e07066079c19 0x97f070383303ce0c

def z301 : W := mkw 0x02a8633152ddedfe 0x01543198a96ef6ff 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z302 : W := mkw 0x017f0e86affc21aa 0x00bf874357fe10d5 0xffff1f8ffffc63ff 0x7fff8fc7fffe31ff

def z303 : W := mkw 0x0450b45a65001200 0x02285a2d32800900 0x8ff0fe7e67801f81 0xc7f87f3f33c00fc0

def z304 : W := mkw 0x02ab6db7fa41cc54 0x0155b6dbfd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z305 : W := mkw 0x0000000000000000 0x0000000000000000 0x0be0007006001c01 0x85f0003803000e00

def z306 : W := mkw 0x3e7ffffff8942000 0x1f3ffffffc4a1000 0x0f7ffffff9fc6000 0x07bffffffcfe3000

def z307 : W := mkw 0x0000261260848498 0x000013093042424c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z308 : W := mkw 0x517cd30007e74000 0x28be698003f3a000 0x0d70fe0007878000 0x06b87f0003c3c000

def z309 : W := mkw 0x897c006907681b60 0x44be003483b40db0 0xc1e0007007f81fe1 0xe0f0003803fc0ff0

def z310 : W := mkw 0x00030e86ad9eb7ba 0x8001874356cf5bdd 0xff9f1f8fffffffff 0xffcf8fc7ffffffff

def z311 : W := mkw 0x00030e86a8942000 0x00018743544a1000 0x0f1f1f8ff9fc6000 0x078f8fc7fcfe3000

def z312 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x7f9f1f8ff844607f 0x3fcf8fc7fc22303f

def z313 : W := mkw 0x517edba107f76840 0x28bf6dd083fbb420 0x4ffffff187fffc61 0xa7fffff8c3fffe30

def z314 : W := mkw 0x0000000000000000 0x0000000000000000 0x72800001f800007f 0x39400000fc00003f

def z315 : W := mkw 0x00010406a80801aa 0x00008203540400d5 0xff88018ff84463ff 0x7fc400c7fc2231ff

def z316 : W := mkw 0x008000000241cc54 0x004000000120e62a 0x0000000006039c00 0x800000000301ce00

def z317 : W := mkw 0x512c410002614000 0x289620800130a000 0x0000000000000000 0x0000000000000000

def z318 : W := mkw 0x89570eceadbc33aa 0x44ab876756de19d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z319 : W := mkw 0x0050924805861200 0x0028492402c30900 0x8ff0fe7e07879f81 0xc7f87f3f03c3cfc0

def z320 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0077fe7e00000000 0x003bff3f00000000

def z321 : W := mkw 0x04539ecead9e33aa 0x8229cf6756cf19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z322 : W := mkw 0xd97fdbcc87ff7320 0x6cbfede643ffb990 0x8d7fff8e07ffe380 0x46bfffc703fff1c0

def z323 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0x8000000001b80380 0x4000000000dc01c0

def z324 : W := mkw 0x3600f11050000000 0x1b00788828000000 0x0000e00000000000 0x0000700000000000

def z325 : W := mkw 0x00529a8005962000 0x00294d4002cb1000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z326 : W := mkw 0x0051004c85081320 0x0028802642840990 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z327 : W := mkw 0x1002d98000000000 0x08016cc000000000 0x0400ff8000000000 0x02007fc000000000

def z328 : W := mkw 0x0452beda6596b698 0x82295f6d32cb5b4c 0xaffffffe67ffff99 0xd7ffffff33ffffcc

def z329 : W := mkw 0x107ed98002414000 0x083f6cc00120a000 0x0d7fff800647e000 0x06bfffc00323f000

def z330 : W := mkw 0x0028203142408c50 0x00141018a1204628 0x6fe8e071e6479c79 0xb7f47038f323ce3c

def z331 : W := mkw 0x0450b45a60008410 0x02285a2d30004208 0x2ff0fe7e66079c19 0x97f87f3f3303ce0c

def z332 : W := mkw 0x3e7ffdfff8009698 0x9f3ffefffc004b4c 0xaefffffff8001f99 0xd77ffffffc000fcc

def z333 : W := mkw 0x0000201040008410 0x0000100820004208 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z334 : W := mkw 0x51fedb8007f7ec54 0x28ff6dc003fbf62a 0x7dffff8007fffc7f 0xbeffffc003fffe3f

def z335 : W := mkw 0x2ea9657ffa41cc54 0x1754b2bffd20e62a 0x7fe8e1fffe47fc7f 0xbff470ffff23fe3f

def z336 : W := mkw 0x0450b25845869610 0x8228592c22c34b08 0x0d70fe7007879c00 0x86b87f3803c3ce00

def z337 : W := mkw 0x0028410002414000 0x001420800120a000 0x7fe8e181fe47e07f 0x3ff470c0ff23f03f

def z338 : W := mkw 0x4550b65a67f7f698 0xa2a85b2d33fbfb4c 0xaff0fe7e67ffff99 0xd7f87f3f33ffffcc

def z339 : W := mkw 0x00020e822894208a 0x00010741144a1045 0x00001e0000000000 0x00000f0000000000

def z340 : W := mkw 0x3e7ffdfff8080120 0x1f3ffefffc040090 0xcffffffff9f803e1 0x67fffffffcfc01f0

def z341 : W := mkw 0x0028410000000000 0x0014208000000000 0x0c68e18000000000 0x063470c000000000

def z342 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x7fffff81ffffe07f 0x3fffffc0fffff03f

def z343 : W := mkw 0x892d002582680960 0x44968012c13404b0 0x4bef007186781c61 0xa5f78038c33c0e30

def z344 : W := mkw 0x5156db8005b76000 0x28ab6dc002dbb000 0x0417ff8001bfe000 0x020bffc000dff000

def z345 : W := mkw 0x0000004800001200 0x0000002400000900 0x8280007e00001f81 0xc140003f00000fc0

def z346 : W := mkw 0x3c579ecea89c21aa 0x1e2bcf67544e10d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z347 : W := mkw 0x0200611050000000 0x0100308828000000 0x0400e18078000000 0x020070c03c000000

def z348 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x7ffffffff844607f 0x3ffffffffc22303f

def z349 : W := mkw 0x0029002582480960 0x00148012c12404b0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z350 : W := mkw 0x5002db8000976000 0x28016dc0004bb000 0x0d1fff8001ffe000 0x068fffc000fff000

def z351 : W := mkw 0x53fedba117f76844 0x29ff6dd08bfbb422 0x5d7fff819fffe066 0x2ebfffc0cffff033

def z352 : W := mkw 0x8d7d966fa7ee1be8 0xc6becb37d3f70df4 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z353 : W := mkw 0x3efffdfff8008c54 0x1f7ffefffc00462a 0x7efffffff8001c7f 0xbf7ffffffc000e3f

def z354 : W := mkw 0x3e7ef9f950000000 0x1f3f7cfca8000000 0x0c7ffff000000000 0x063ffff800000000

def z355 : W := mkw 0x417c020007f76000 0x20be010003fbb000 0x097f000007ffe000 0x04bf800003fff000

def z356 : W := mkw 0x3e7ffffff8840088 0x1f3ffffffc420044 0xaffffffff9840399 0x57fffffffcc201cc

def z357 : W := mkw 0x7d579eceadb62000 0x3eabcf6756db1000 0x00171e0e01b80000 0x000b8f0700dc0000

def z358 : W := mkw 0x3202498018000000 0x190124c00c000000 0x0000018018000000 0x000000c00c000000

def z359 : W := mkw 0x0028002102400840 0x0014001081200420 0x7fe801f1fe447c7f 0xbff400f8ff223e3f

def z360 : W := mkw 0x0080020002ddedfe 0x00400100016ef6ff 0xf180000007ffffff 0xf8c0000003ffffff

def z361 : W := mkw 0x512e4b8007f76000 0x289725c003fbb000 0x010f018007ffe000 0x008780c003fff000

def z362 : W := mkw 0x3a2f4fa7b89c21aa 0x1d17a7d3dc4e10d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z363 : W := mkw 0x8b7d617dd7681b60 0x45beb0beebb40db0 0xcfffe1fffff81fe1 0xe7fff0fffffc0ff0

def z364 : W := mkw 0x41020a8007f76000 0x2081054003fbb000 0x0d1f1f8007ffe000 0x068f8fc003fff000

def z365 : W := mkw 0x0080000000008c54 0x004000000000462a 0x7080000000001c7f 0xb840000000000e3f

def z366 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0x8d1f1f8e01fc6380 0x468f8fc700fe31c0

def z367 : W := mkw 0x3e7ffffffd869698 0x9f3ffffffec34b4c 0xafffffffff879f99 0xd7ffffffffc3cfcc

def z368 : W := mkw 0x557eff9267f7e498 0xaabf7fc933fbf24c 0x2d7fff8067ffe018 0x16bfffc033fff00c

def z369 : W := mkw 0x507edb8000976000 0x283f6dc0004bb000 0x0c7fff800007e000 0x063fffc00003f000

def z370 : W := mkw 0x512e4b8002f56000 0x289725c0017ab000 0x0d1f1f8001fc6000 0x068f8fc000fe3000

def z371 : W := mkw 0x00000000000801aa 0x00000000000400d5 0xf0800000000003ff 0x78400000000001ff

def z372 : W := mkw 0x0400245a60009698 0x8200122d30004b4c 0xafe0e07e66079f99 0xd7f0703f3303cfcc

def z373 : W := mkw 0x3e7df17dd0000000 0x1f3ef8bee8000000 0x0a7fe07f80000000 0x053ff03fc0000000

def z374 : W := mkw 0x892c002102600840 0x4496001081300420 0x0000000000000000 0x0000000000000000

def z375 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xfff8ffffffc7ffff 0xfffc7fffffe3ffff

def z376 : W := mkw 0x147efdda60000000 0x0a3f7eed30000000 0x0e7ffffe60000000 0x073fffff30000000

def z377 : W := mkw 0x2e032efff89c21aa 0x1701977ffc4e10d5 0xff9f1ffff9fc63ff 0x7fcf8ffffcfe31ff

def z378 : W := mkw 0x0000000000000000 0x0000000000000000 0x2f80000060040019 0x17c000003002000c

def z379 : W := mkw 0x4000020000976000 0x20000100004bb000 0x000000000007e000 0x000000000003f000

def z380 : W := mkw 0xbf7fffffffee9ff8 0xdfbffffffff74ffc 0xefffffffffff9ff9 0xf7ffffffffffcffc

def z381 : W := mkw 0x3c579ecea89c21aa 0x1e2bcf67544e10d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z382 : W := mkw 0x0400044a20001288 0x8200022510000944 0x8000000e00000380 0x40000007000001c0

def z383 : W := mkw 0x087c006900000000 0x043e003480000000 0x0060007000000000 0x0030003800000000

def z384 : W := mkw 0x06d0f75a7587d69c 0x83687bad3ac3eb4e 0xbff0fffe7f87ff9f 0xdff87fff3fc3ffcf

def z385 : W := mkw 0x2e51b47ff8000000 0x1728da3ffc000000 0x0e70fe7ff8000000 0x07387f3ffc000000

def z386 : W := mkw 0x0450b45a65029698 0x82285a2d32814b4c 0xa2e0e07e66039f99 0xd170703f3301cfcc

def z387 : W := mkw 0x04d0b65a67c7dedc 0x82685b2d33e3ef6e 0xfff0fe7e67c7ffff 0xfff87f3f33e3ffff

def z388 : W := mkw 0x3e7ffdfff8008410 0x1f3ffefffc004208 0x2ffffffffe079c19 0x97ffffffff03ce0c

def z389 : W := mkw 0x0678f77b75869698 0x833c7bbdbac34b4c 0xaff8ffffff879f99 0xd7fc7fffffc3cfcc

def z390 : W := mkw 0x097d006d87600000 0x04be8036c3b00000 0x0b7f007f87f80000 0x05bf803fc3fc0000

def z391 : W := mkw 0x5154900005220000 0x28aa480002910000 0x0000000000000000 0x0000000000000000

def z392 : W := mkw 0x0450b65a60840088 0x02285b2d30420044 0xaff0fe7e61840399 0x57f87f3f30c201cc

def z393 : W := mkw 0x3c57bedeed869698 0x9e2bdf6f76c34b4c 0xaff7fe7e67879f99 0xd7fbff3f33c3cfcc

def z394 : W := mkw 0x00020e822894208a 0x00010741144a1045 0x3d1f1f8079fc601e 0x1e8f8fc03cfe300f

def z395 : W := mkw 0xae01247ff8081b60 0x5700923ffc040db0 0xc280007ff8001fe1 0xe140003ffc000ff0

def z396 : W := mkw 0x0100000007600000 0x0080000003b00000 0x0100000007f80000 0x0080000003fc0000

def z397 : W := mkw 0x892d002582680960 0x44968012c13404b0 0xcb9f000f81f803e1 0x65cf8007c0fc01f0

def z398 : W := mkw 0x00830e86aaddedfe 0x00418743556ef6ff 0xff9f1f8fffffffff 0xffcf8fc7ffffffff

def z399 : W := mkw 0x0000000000000000 0x0000000000000000 0x5008018198406066 0x280400c0cc203033

def z400 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa2901e7e61801f99 0xd1480f3f30c00fcc

def z401 : W := mkw 0x0450904805021200 0x8228482402810900 0x0000000000000000 0x0000000000000000

def z402 : W := mkw 0x88030eefa89c3bea 0x44018777d44e1df5 0xff9f1ffff9fc7fff 0xffcf8ffffcfe3fff

def z403 : W := mkw 0x02ab49a59a596966 0x0155a4d2cd2cb4b3 0x500f018198786066 0x280780c0cc3c3033

def z404 : W := mkw 0x00020e8220942088 0x00010741104a1044 0xaf9f1f8e61fc6399 0x57cf8fc730fe31cc

def z405 : W := mkw 0x0451b65ee58e97b8 0x8228db2f72c74bdc 0xeffffe7fe7ff9ff9 0xf7ffff3ff3ffcffc

def z406 : W := mkw 0x2e81247ff8008c54 0x1740923ffc00462a 0x7280007ff8001c7f 0xb940003ffc000e3f

def z407 : W := mkw 0x3603ff96f89c21aa 0x1b01ffcb7c4e10d5 0xff9fff8ff9fc63ff 0x7fcfffc7fcfe31ff

def z408 : W := mkw 0x897f0aed87fc3b60 0x44bf8576c3fe1db0 0xcfff1fff87fc7fe1 0xe7ff8fffc3fe3ff0

def z409 : W := mkw 0x517edf822ff7608a 0x28bf6fc117fbb045 0x3d7fff807fffe01e 0x1ebfffc03ffff00f

def z410 : W := mkw 0x557efbd847f7f610 0xaabf7dec23fbfb08 0x0d7ffff007fffc00 0x86bffff803fffe00

def z411 : W := mkw 0x0000000000080120 0x0000000000040090 0xc180000001f803e1 0x60c0000000fc01f0

def z412 : W := mkw 0x897d006d82680960 0x44be8036c13404b0 0x4a7f007f80780060 0x253f803fc03c0030

def z413 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x7408e181f847e07e 0x3a0470c0fc23f03f

def z414 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x001f1f8001f86000 0x000f8fc000fc3000

def z415 : W := mkw 0x04032edee89cb7ba 0x8201976f744e5bdd 0xff9f1ffff9fc7fff 0xffcf8ffffcfe3fff

def z416 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa410fe0e61878398 0x52087f0730c3c1cc

def z417 : W := mkw 0x02a861105241c414 0x015430882920e20a 0x3d68e1807e47e01e 0x1eb470c03f23f00f

def z418 : W := mkw 0x0453bedeed9eb7ba 0x8229df6f76cf5bdd 0xaff7fe7e67bf9f99 0xd7fbff3f33dfcfcc

def z419 : W := mkw 0x597fdbed87f76000 0x2cbfedf6c3fbb000 0x0f7fffff87ffe000 0x07bfffffc3fff000

def z420 : W := mkw 0x0000000000009698 0x8000000000004b4c 0xa080000000001f99 0xd040000000000fcc

def z421 : W := mkw 0x7b2f49a59a716000 0x3d97a4d2cd38b000 0x000f018198786000 0x000780c0cc3c3000

def z422 : W := mkw 0x0000000000000000 0x0000000000000000 0x091f000001f80000 0x048f800000fc0000

def z423 : W := mkw 0x3a7fd9a598000000 0x1d3fecd2cc000000 0x0c7fff8198000000 0x063fffc0cc000000

def z424 : W := mkw 0x0050920005860000 0x0028490002c30000 0x00101e0001800000 0x00080f0000c00000

def z425 : W := mkw 0x897d026d87fc3bea 0x44be8136c3fe1df5 0xfbff007f87fc7fff 0xfdff803fc3fe3fff

def z426 : W := mkw 0x897d207dc7689f70 0x44be903ee3b44fb8 0xefffe07fe7ff9ff9 0xf7fff03ff3ffcffc

def z427 : W := mkw 0x0402be926896a49a 0x82015f49344b524d 0x3400ff807807e01e 0x1a007fc03c03f00f

def z428 : W := mkw 0x0003088488182122 0x00018442440c1091 0x0007000000380000 0x00038000001c0000

def z429 : W := mkw 0x8801002580080960 0x44008012c00404b0 0x4000000180000060 0x20000000c0000030

def z430 : W := mkw 0x3e2ffdb7f8000000 0x1f17fedbfc000000 0x040fff81f8000000 0x0207ffc0fc000000

def z431 : W := mkw 0x028020315241cc54 0x01401018a920e62a 0x73800071fe47fc7f 0xb9c00038ff23fe3f

def z432 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x0e7ffffffe039c00 0x873fffffff01ce00

def z433 : W := mkw 0x0450b65a65861288 0x82285b2d32c30944 0x8e70fe7e61800380 0x47387f3f30c001c0

def z434 : W := mkw 0x0400b01040028410 0x8200580820014208 0x0000e00000038000 0x000070000001c000

def z435 : W := mkw 0x0801006d80000000 0x04008036c0000000 0x0200007f80000000 0x0100003fc0000000

def z436 : W := mkw 0x02a8412112414844 0x015420908920a422 0x7f880181f844607f 0x3fc400c0fc22303f

def z437 : W := mkw 0x0855004c80000000 0x042a802640000000 0x0017000e00000000 0x000b800700000000

def z438 : W := mkw 0x3efffdfffa414844 0x1f7ffefffd20a422 0x5e7ffffff8406066 0x2f3ffffffc203033

def z439 : W := mkw 0x00a841000241cc54 0x005420800120e62a 0x7de8e1800647fc7f 0xbef470c00323fe3f

def z440 : W := mkw 0x8bff6ffffffdfffe 0x45ffb7fffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z441 : W := mkw 0x8801006d80081b60 0x44008036c0040db0 0xcb9f007f81f81fe1 0xe5cf803fc0fc0ff0

def z442 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0460ff800607e000 0x02307fc00303f000

def z443 : W := mkw 0x3a7f49ed98000000 0x1d3fa4f6cc000000 0x0a7f01ff98000000 0x053f80ffcc000000

def z444 : W := mkw 0x0000201040008410 0x0000100820004208 0x0060e07006039c00 0x803070380301ce00

def z445 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc2e0007f86001fe1 0xe170003fc3000ff0

def z446 : W := mkw 0x5452ffda6597f698 0xaa297fed32cbfb4c 0xaff0fffe6787ff99 0xd7f87fff33c3ffcc

def z447 : W := mkw 0x0000000000000000 0x0000000000000000 0x0d08018000446000 0x068400c000223000

def z448 : W := mkw 0x897d046faf681bea 0x44be8237d7b40df5 0xfbff007ffff81fff 0xfdff803ffffc0fff

def z449 : W := mkw 0x8100000002680960 0x40800000013404b0 0x4000000000780060 0x20000000003c0030

def z450 : W := mkw 0x0028410002414000 0x001420800120a000 0x0060e00006038000 0x003070000301c000

def z451 : W := mkw 0x8a81207dd0089f74 0x4540903ee8044fba 0xf280007ff8001fff 0xf940003ffc000fff

def z452 : W := mkw 0x00000200059eb7ba 0x8000010002cf5bdd 0xf180000007ffffff 0xf8c0000003ffffff

def z453 : W := mkw 0xd97dd16d876b5b60 0x6cbee8b6c3b5adb0 0xcbffe07f87fb9fe1 0xe5fff03fc3fdcff0

def z454 : W := mkw 0x892d002587681b60 0x44968012c3b40db0 0xc18f000187f81fe1 0xe0c78000c3fc0ff0

def z455 : W := mkw 0x00000602209c21aa 0x00000301104e10d5 0xff901e0e61fc63ff 0x7fc80f0730fe31ff

def z456 : W := mkw 0x3e2f6dfff8000000 0x1f17b6fffc000000 0x020f01fff8000000 0x010780fffc000000

def z457 : W := mkw 0x02ab4fa7badd69ee 0x0155a7d3dd6eb4f7 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z458 : W := mkw 0x0050900005020000 0x0028480002810000 0x0060e00006038000 0x003070000301c000

def z459 : W := mkw 0x0028002102400840 0x0014001081200420 0x0060007006001c00 0x8030003803000e00

def z460 : W := mkw 0x0050960225860088 0x00284b0112c30044 0xaff0fe0e67878399 0x57f87f0733c3c1cc

def z461 : W := mkw 0x02a8613152414844 0x01543098a920a422 0x5e68e1f1f8406066 0x2f3470f8fc203033

def z462 : W := mkw 0x8955004c85281320 0x44aa802642940990 0xcb9f000f81f803e1 0x65cf8007c0fc01f0

def z463 : W := mkw 0x06d0b67b75869edc 0x83685b3dbac34f6e 0xfff0fe7fff879fff 0xfff87f3fffc3cfff

def z464 : W := mkw 0x3e7ffdfffa414000 0x1f3ffefffd20a000 0x0f7ffffffe47e000 0x07bfffffff23f000

def z465 : W := mkw 0x57fefffb77f7fedc 0xabff7ffdbbfbff6e 0xffffffffffffffff 0xffffffffffffffff

def z466 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xb4171f8e79bc639e 0x5a0b8fc73cde31cf

def z467 : W := mkw 0xff7fffffffff7b60 0x7fbfffffffffbdb0 0xcfffffffffffffe1 0xe7fffffffffffff0

def z468 : W := mkw 0x817c000007681b60 0x40be000003b40db0 0xc9ff000007f81fe1 0xe4ff800003fc0ff0

def z469 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x5068e1f19e43fc66 0xa83470f8cf21fe33

def z470 : W := mkw 0x8801046fa8081bea 0x44008237d4040df5 0xf280007ff8001fff 0xf940003ffc000fff

def z471 : W := mkw 0x00030c86a81821aa 0x00018643540c10d5 0xf28f018ff87863ff 0x794780c7fc3c31ff

def z472 : W := mkw 0x0400265a65869698 0x8200132d32c34b4c 0xa380007e67879f99 0xd1c0003f33c3cfcc

def z473 : W := mkw 0x0400b61265869698 0x82005b0932c34b4c 0xa580fe0067879f99 0xd2c07f0033c3cfcc

def z474 : W := mkw 0x0050205845009610 0x0028102c22804b08 0xaff0e07e67879f99 0xd7f8703f33c3cfcc

def z475 : W := mkw 0x0003088488182122 0x00018442440c1091 0xdb9f018f99f863e7 0x6dcf80c7ccfc31f3

def z476 : W := mkw 0x8bfc61795761de54 0x45fe30bcabb0ef2a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z477 : W := mkw 0x557cf1584763d610 0xaabe78ac23b1eb08 0x0060e07006039c00 0x803070380301ce00

def z478 : W := mkw 0x00010606a08c01a8 0x00008303504600d4 0xef9f1e0fe1fc03f9 0x77cf8f07f0fe01fc

def z479 : W := mkw 0x087f0eefa89c21aa 0x043f8777d44e10d5 0xffff1ffff9fc63ff 0x7fff8ffffcfe31ff

def z480 : W := mkw 0x3e7ffffff894208a 0x1f3ffffffc4a1045 0x3e7ffffff804601e 0x1f3ffffffc02300f

def z481 : W := mkw 0x028061315001cc54 0x01403098a800e62a 0x7680e1f1f807fc7f 0xbb4070f8fc03fe3f

def z482 : W := mkw 0x5003df86a89f61aa 0x2801efc3544fb0d5 0xff9fff8ff9ffe3ff 0x7fcfffc7fcfff1ff

def z483 : W := mkw 0x028061105001c414 0x014030882800e20a 0x3fe0e1f07e07fc1f 0x9ff070f83f03fe0f

def z484 : W := mkw 0x0000201040008410 0x0000100820004208 0x2400e00060078018 0x120070003003c00c

def z485 : W := mkw 0x512f49848a796122 0x2897a4c2453cb091 0x500f018198786066 0x280780c0cc3c3033

def z486 : W := mkw 0x2c01044ea8000000 0x1600822754000000 0x0000000e00000000 0x0000000700000000

def z487 : W := mkw 0x8bfc61795761de54 0x45fe30bcabb0ef2a 0x0060e07006039c00 0x803070380301ce00

def z488 : W := mkw 0x8d7db07dc76a9f70 0xc6bed83ee3b54fb8 0xcbffe07f87fb9fe1 0xe5fff03fc3fdcff0

def z489 : W := mkw 0x002b4f86aadd61aa 0x0015a7c3556eb0d5 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z490 : W := mkw 0x8c51b67fe58e9ff8 0xc628db3ff2c74ffc 0xeff0fe7fe7879ff9 0xf7f87f3ff3c3cffc

def z491 : W := mkw 0x0400245a60000000 0x0200122d30000000 0x0200007e60000000 0x0100003f30000000

def z492 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x0d1f1f8001fc6000 0x068f8fc000fe3000

def z493 : W := mkw 0x362afdb378000000 0x1b157ed9bc000000 0x0e68fff1f8000000 0x07347ff8fc000000

def z494 : W := mkw 0x3e7cf57b70000000 0x1f3e7abdb8000000 0x0e70fe7e60000000 0x07387f3f30000000

def z495 : W := mkw 0x0000060220840088 0x0000030110420044 0x80101e0e01800380 0x40080f0700c001c0

def z496 : W := mkw 0x00539e86ad9e21aa 0x0029cf4356cf10d5 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z497 : W := mkw 0x002b0ea7aadc29ea 0x00158753d56e14f5 0xffff1ffffffc7fff 0xffff8ffffffe3fff

def z498 : W := mkw 0x0400241260008498 0x820012093000424c 0x2000000060000018 0x100000003000000c

def z499 : W := mkw 0xbd579ccead281320 0x5eabce6756940990 0x80171e0e01b80380 0x400b8f0700dc01c0

def z500 : W := mkw 0x517edb8007ff61aa 0x28bf6dc003ffb0d5 0xfdffff8007ffe3ff 0x7effffc003fff1ff

def z501 : W := mkw 0x0680247b70009edc 0x8340123db8004f6e 0xf280007ff8001fff 0xf940003ffc000fff

def z502 : W := mkw 0x0450b65a659eb7ba 0x82285b2d32cf5bdd 0xfff0fe7e67ffffff 0xfff87f3f33ffffff

def z503 : W := mkw 0x02a8412112414844 0x015420908920a422 0x0000000000000000 0x0000000000000000

def z504 : W := mkw 0x5282fb905097e414 0x29417dc8284bf20a 0x3400ff807807e01e 0x1a007fc03c03f00f

def z505 : W := mkw 0xdbfffbfdd7ffff74 0x6dfffdfeebffffba 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0x8954004805201200 0x44aa002402900900 0x0000000000000000 0x0000000000000000

def z507 : W := mkw 0x517cd10007634000 0x28be688003b1a000 0x097fe00007fb8000 0x04bff00003fdc000

def z508 : W := mkw 0x017e0a8007f42000 0x00bf054003fa1000 0x0d7f1f8007fc6000 0x06bf8fc003fe3000

def z509 : W := mkw 0x017c004807601200 0x00be002403b00900 0x8bff007e07f81f81 0xc5ff803f03fc0fc0

def z510 : W := mkw 0x04539ecead9e33aa 0x8229cf6756cf19d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z511 : W := mkw 0x0450b65a60868498 0x82285b2d3043424c 0x2e70fe7e60078018 0x17387f3f3003c00c

def z512 : W := mkw 0x02a841211241cc54 0x015420908920e62a 0x718801819e47fc7f 0xb8c400c0cf23fe3f

def z513 : W := mkw 0x0c7db67fe5869698 0x863edb3ff2c34b4c 0xaffffe7fe7879f99 0xd7ffff3ff3c3cfcc

def z514 : W := mkw 0x06a8f73372c7ccdc 0x83547b99b963e66e 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z515 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0x8e1f1f8ff9b80380 0x470f8fc7fcdc01c0

def z516 : W := mkw 0x3e7ffffffd860000 0x1f3ffffffec30000 0x0f7fffffff878000 0x07bfffffffc3c000

def z517 : W := mkw 0x8aa9617dd249df74 0x4554b0bee924efba 0xffe8e1fffe47ffff 0xfff470ffff23ffff

def z518 : W := mkw 0x06f8f1795743de54 0x837c78bcaba1ef2a 0x0060e07006039c00 0x803070380301ce00

def z519 : W := mkw 0x0000000000000000 0x0000000000000000 0x340001807804601e 0x1a0000c03c02300f

def z520 : W := mkw 0x107edb8000942000 0x083f6dc0004a1000 0x0d7fff8001fc6000 0x06bfffc000fe3000

def z521 : W := mkw 0x008020104241cc54 0x004010082120e62a 0x7fe0e0706647fc7f 0xbff070383323fe3f

def z522 : W := mkw 0x8d7d247fe7689ff8 0xc6be923ff3b44ffc 0xebff007fe7f81ff9 0xf5ff803ff3fc0ffc

def z523 : W := mkw 0xd97fdba587ff6960 0x6cbfedd2c3ffb4b0 0x4d7fff8187ffe060 0x26bfffc0c3fff030

def z524 : W := mkw 0x5402ff926097e498 0xaa017fc9304bf24c 0x2400ff806007e018 0x12007fc03003f00c

def z525 : W := mkw 0x0028002102400840 0x0014001081200420 0x4008000180400060 0x20040000c0200030

def z526 : W := mkw 0xbf7df17dd7681b60 0x5fbef8beebb40db0 0xcbffe07f87f81fe1 0xe5fff03fc3fc0ff0

def z527 : W := mkw 0x06a8657b7241dedc 0x835432bdb920ef6e 0xffe8e1fffe47ffff 0xfff470ffff23ffff

def z528 : W := mkw 0x897f0eefaffc3bea 0x44bf8777d7fe1df5 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z529 : W := mkw 0x8801004c80081320 0x4400802640040990 0x8000000e00000380 0x40000007000001c0

def z530 : W := mkw 0x0028000002400000 0x0014000001200000 0x0968000006400000 0x04b4000003200000

def z531 : W := mkw 0x8100020007ee9ff8 0xc080010003f74ffc 0xe180000007ff9ff9 0xf0c0000003ffcffc

def z532 : W := mkw 0x002861104241c410 0x001430882120e208 0x2fe8e1f06647fc19 0x97f470f83323fe0c

def z533 : W := mkw 0x00030e86a894208a 0x00018743544a1045 0x3e1f1f8ff804601e 0x1f0f8fc7fc02300f

def z534 : W := mkw 0x087d006d80080120 0x043e8036c0040090 0xcbff007f81f803e1 0x65ff803fc0fc01f0

def z535 : W := mkw 0x0078d30007c74000 0x003c698003e3a000 0x0d78ff8007c7e000 0x06bc7fc003e3f000

def z536 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x4be8e07186439c61 0xa5f47038c321ce30

def z537 : W := mkw 0x02812437f8088dfe 0x0140921bfc0446ff 0xf280007ff8001fff 0xf940003ffc000fff

def z538 : W := mkw 0x0453bedee89c21aa 0x0229df6f744e10d5 0xfffffffff9fc63ff 0x7ffffffffcfe31ff

def z539 : W := mkw 0x0280002110000844 0x0140001088000422 0x5000000198000066 0x28000000cc000033

def z540 : W := mkw 0x892f08a58a782962 0x44978452c53c14b1 0x500f018198786066 0x280780c0cc3c3033

def z541 : W := mkw 0x3efffffffaddedfe 0x1f7ffffffd6ef6ff 0xffffffffffffffff 0xffffffffffffffff

def z542 : W := mkw 0x3aaf49a59a414844 0x1d57a4d2cd20a422 0x500f018198406066 0x280780c0cc203033

def z543 : W := mkw 0x3e7cf17950000000 0x1f3e78bca8000000 0x0e68e1f1f8000000 0x073470f8fc000000

def z544 : W := mkw 0x517fdb8487ff6120 0x28bfedc243ffb090 0xcfffff8f87ffe3e1 0x67ffffc7c3fff1f0

def z545 : W := mkw 0x0000920000860000 0x0000490000430000 0x0400fe0000078000 0x02007f000003c000

def z546 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0x740f1f81f87c607e 0x3a078fc0fc3e303f

def z547 : W := mkw 0x517efb9047f7e410 0x28bf7dc823fbf208 0x2ffffff067fffc19 0x97fffff833fffe0c

def z548 : W := mkw 0x0078006907401a40 0x003c003483a00d20 0xcbf8007f87c01fe1 0xe5fc003fc3e00ff0

def z549 : W := mkw 0x0001000480080120 0x0000800240040090 0x8017000e01b80380 0x400b800700dc01c0

def z550 : W := mkw 0x00030a84889c2122 0x00018542444e1091 0x5d1f1f8199fc6066 0x2e8f8fc0ccfe3033

def z551 : W := mkw 0x0001000480000000 0x0000800240000000 0x0a1f000f80000000 0x050f8007c0000000

def z552 : W := mkw 0x0450b05845029610 0x8228582c22814b08 0x8bf0e07e07839f81 0xc5f8703f03c1cfc0

def z553 : W := mkw 0x0228412110000000 0x0114209088000000 0x0008018198000000 0x000400c0cc000000

def z554 : W := mkw 0x0400205840009610 0x8200102c20004b08 0x0000007000001c00 0x8000003800000e00

def z555 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x72e0e071fe039c7f 0xb9707038ff01ce3f

def z556 : W := mkw 0x02a8412112414844 0x015420908920a422 0x5be801f19e407c67 0xadf400f8cf203e33

def z557 : W := mkw 0x057cb65a67e69698 0x82be5b2d33f34b4c 0xaffffe7e67ff9f99 0xd7ffff3f33ffcfcc

def z558 : W := mkw 0x02a8673372c5ccdc 0x01543399b962e66e 0xfff8ffffffc7ffff 0xfffc7fffffe3ffff

def z559 : W := mkw 0x5002df822897608a 0x28016fc1144bb045 0x3400ff807807e01e 0x1a007fc03c03f00f

def z560 : W := mkw 0x8800006900001a40 0x4400003480000d20 0x0000007000001c00 0x8000003800000e00

def z561 : W := mkw 0x51569a8007f76000 0x28ab4d4003fbb000 0x01171e0007ffe000 0x008b8f0003fff000

def z562 : W := mkw 0x537efbb157f76000 0x29bf7dd8abfbb000 0x0f7ffff1ffffe000 0x07bffff8fffff000

def z563 : W := mkw 0x0050004800000000 0x0028002400000000 0x0a70007e00000000 0x0538003f00000000

def z564 : W := mkw 0x02a861315001c414 0x01543098a800e20a 0x3e68e1f1f807e01e 0x1f3470f8fc03f00f

def z565 : W := mkw 0x0002088000102000 0x0001044000081000 0x000f018000786000 0x000780c0003c3000

def z566 : W := mkw 0x0000000002414000 0x000000000120a000 0x010000000647e000 0x008000000323f000

def z567 : W := mkw 0x8d55964ea5ae13a8 0xc6aacb2752d709d4 0x80171e0e01b80380 0x400b8f0700dc01c0

def z568 : W := mkw 0x02f8f33157c7cc54 0x017c7998abe3e62a 0x7ff8fff1ffc7fc7f 0xbffc7ff8ffe3fe3f

def z569 : W := mkw 0x017c002107600840 0x00be001083b00420 0x4bff007187f81c61 0xa5ff8038c3fc0e30

def z570 : W := mkw 0x83a861315769df74 0x41d43098abb4efba 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z571 : W := mkw 0x00010406a8000000 0x0000820354000000 0x0200000ff8000000 0x01000007fc000000

def z572 : W := mkw 0x0000000000000000 0x0000000000000000 0x0e080181f8000000 0x070400c0fc000000

def z573 : W := mkw 0x777eff927ff76000 0x3bbf7fc93ffbb000 0x0d7fff807fffe000 0x06bfffc03ffff000

def z574 : W := mkw 0x0400b61260868498 0x82005b093043424c 0x2fe0fe7066079c19 0x97f07f383303ce0c

def z575 : W := mkw 0x0200203150000000 0x01001018a8000000 0x02000071f8000000 0x01000038fc000000

def z576 : W := mkw 0x5556beda65b6b698 0xaaab5f6d32db5b4c 0xaff7fe7e67bf9f99 0xd7fbff3f33dfcfcc

def z577 : W := mkw 0x0000000000000000 0x0000000000000000 0x0d60e00006078000 0x06b070000303c000

def z578 : W := mkw 0x8d55b65ee5ae97b8 0xc6aadb2f72d74bdc 0xaff7fe7e67bf9f99 0xd7fbff3f33dfcfcc

def z579 : W := mkw 0x06f8f77b77c7dedc 0x837c7bbdbbe3ef6e 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z580 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc01f000f81f803e0 0x600f8007c0fc01f0

def z581 : W := mkw 0x3effffffffc7dedc 0x9f7fffffffe3ef6e 0xffffffffffc7ffff 0xffffffffffe3ffff

def z582 : W := mkw 0x3e7ffffff8868498 0x9f3ffffffc43424c 0x2e7ffffff8078018 0x173ffffffc03c00c

def z583 : W := mkw 0x02aa6fb37ad5ecde 0x015537d9bd6af66f 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z584 : W := mkw 0x7b7fdba59ff76000 0x3dbfedd2cffbb000 0x0d7fff819fffe000 0x06bfffc0cffff000

def z585 : W := mkw 0x102e498000000000 0x081724c000000000 0x000f018000000000 0x000780c000000000

def z586 : W := mkw 0x3e7fddefb8000000 0x1f3feef7dc000000 0x001f1f8f98000000 0x000f8fc7cc000000

def z587 : W := mkw 0x517ed98007736000 0x28bf6cc003b9b000 0x006fe180067be000 0x0037f0c0033df000

def z588 : W := mkw 0x02a8412112414844 0x015420908920a422 0x5d68e1819e47e066 0x2eb470c0cf23f033

def z589 : W := mkw 0x107fdf86a89c21aa 0x083fefc3544e10d5 0xffffff8ff9fc63ff 0x7fffffc7fcfe31ff

def z590 : W := mkw 0xd97f9aed87fe3b60 0x6cbfcd76c3ff1db0 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z591 : W := mkw 0x06fbffffffdffffe 0x837dffffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z592 : W := mkw 0x00010406a80801aa 0x00008203540400d5 0x8000000e00000380 0x40000007000001c0

def z593 : W := mkw 0x06f8f1795743de54 0x837c78bcaba1ef2a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z594 : W := mkw 0x897f08ed8f783b62 0x44bf8476c7bc1db1 0xdbff01ff9ff87fe7 0xedff80ffcffc3ff3

def z595 : W := mkw 0x02aa6bb152d5ec54 0x015535d8a96af62a 0x7ffffff1fffffc7f 0xbffffff8fffffe3f

def z596 : W := mkw 0x00020e822894208a 0x00010741144a1045 0xbf901f8e7984639f 0x5fc80fc73cc231cf

def z597 : W := mkw 0x5000d10000034000 0x280068800001a000 0x0000e00000038000 0x000070000001c000

def z598 : W := mkw 0x8905000480280120 0x4482800240140090 0x0007000000380000 0x00038000001c0000

def z599 : W := mkw 0x3e7cf17955029610 0x9f3e78bcaa814b08 0x0060e07006039c00 0x803070380301ce00

def z600 : W := mkw 0x7f7fffffffff61aa 0x3fbfffffffffb0d5 0xffffffffffffe3ff 0x7ffffffffffff1ff

def z601 : W := mkw 0x2600241278000000 0x130012093c000000 0x0000000078000000 0x000000003c000000

def z602 : W := mkw 0x0450b25845869698 0x8228592c22c34b4c 0xa1e0e07007879f99 0xd0f0703803c3cfcc

def z603 : W := mkw 0x00010606a88c01aa 0x00008303544600d5 0xff901e0ff98403ff 0x7fc80f07fcc201ff

def z604 : W := mkw 0x000004022800008a 0x0000020114000045 0x300000007800001e 0x180000003c00000f

def z605 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0x406f007186781c60 0xa0378038c33c0e30

def z606 : W := mkw 0x02a96537fa49cdfe 0x0154b29bfd24e6ff 0xffe8e1fffe47ffff 0xfff470ffff23ffff

def z607 : W := mkw 0x8d7fbeffeffebffa 0xc6bfdf7ff7ff5ffd 0xffffffffffffffff 0xffffffffffffffff

def z608 : W := mkw 0x81030e86affc3bea 0x4081874357fe1df5 0xff9f1f8ffffc7fff 0xffcf8fc7fffe3fff

def z609 : W := mkw 0x3e7ffffffd9eb7ba 0x9f3ffffffecf5bdd 0xffffffffffffffff 0xffffffffffffffff

def z610 : W := mkw 0x887d006d80081b60 0x443e8036c0040db0 0xcaff007f80001fe1 0xe57f803fc0000ff0

def z611 : W := mkw 0x0450245a65009698 0x8228122d32804b4c 0xabf0007e67801f99 0xd5f8003f33c00fcc

def z612 : W := mkw 0x028061105001c414 0x014030882800e20a 0x7f88e181f847e07f 0x3fc470c0fc23f03f

def z613 : W := mkw 0x00032e96e89ca5ba 0x0001974b744e52dd 0xffffffffffffffff 0xffffffffffffffff

def z614 : W := mkw 0x0450b05840000000 0x0228582c20000000 0x0060e07000000000 0x0030703800000000

def z615 : W := mkw 0x0000060225869698 0x8000030112c34b4c 0xaf901e0e67879f99 0xd7c80f0733c3cfcc

def z616 : W := mkw 0x41030e86afff61aa 0x2081874357ffb0d5 0xff9f1f8fffffe3ff 0x7fcf8fc7fffff1ff

def z617 : W := mkw 0x00020e82289c21aa 0x00010741144e10d5 0xf5801f8079fc63ff 0x7ac00fc03cfe31ff

def z618 : W := mkw 0x00030a84809c2120 0x00018542404e1090 0xcf9f1f8f81fc63e1 0x67cf8fc7c0fe31f0

def z619 : W := mkw 0x0000000000008410 0x0000000000004208 0x2180000006079c19 0x90c000000303ce0c

def z620 : W := mkw 0x0000000000000000 0x0000000000000000 0x8b90000e01800381 0x45c8000700c001c0

def z621 : W := mkw 0x517edb8005b62000 0x28bf6dc002db1000 0x0c7fff8001b80000 0x063fffc000dc0000

def z622 : W := mkw 0x028061105001c414 0x014030882800e20a 0x0000e00000038000 0x000070000001c000

def z623 : W := mkw 0x0280203150008c54 0x01401018a800462a 0x7f8801f1f8447c7f 0xbfc400f8fc223e3f

def z624 : W := mkw 0x0001000480080120 0x0000800240040090 0x400f000180780060 0x20078000c03c0030

def z625 : W := mkw 0x02a96135d249cd74 0x0154b09ae924e6ba 0xffffe1ffffffffff 0xfffff0ffffffffff

def z626 : W := mkw 0x55569eca25b63288 0xaaab4f6512db1944 0x80171e0e01b80380 0x400b8f0700dc01c0

def z627 : W := mkw 0x00a800210241cc54 0x005400108120e62a 0x7be800718647fc7f 0xbdf40038c323fe3f

def z628 : W := mkw 0x012c000002600000 0x0096000001300000 0x000f000000780000 0x00078000003c0000

def z629 : W := mkw 0x512e498002716000 0x289724c00138b000 0x0d6fe180067fe000 0x06b7f0c0033ff000

def z630 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x7f9f1f81f9fc607f 0x3fcf8fc0fcfe303f

def z631 : W := mkw 0x082d002580000000 0x04168012c0000000 0x000f000180000000 0x00078000c0000000

def z632 : W := mkw 0x897d002587680960 0x44be8012c3b404b0 0x497f000187f80060 0x24bf8000c3fc0030

def z633 : W := mkw 0x53ae49a112716844 0x29d724d08938b422 0x500f018198786066 0x280780c0cc3c3033

def z634 : W := mkw 0x00030e86a8840088 0x0001874354420044 0xaf9f1f8ff9840399 0x57cf8fc7fcc201cc

def z635 : W := mkw 0x12fef9b15241cc54 0x097f7cd8a920e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z636 : W := mkw 0x2e7d247ff8000000 0x173e923ffc000000 0x0a7f007ff8000000 0x053f803ffc000000

def z637 : W := mkw 0x897d006d85281320 0x44be8036c2940990 0x8a7f007f81b80380 0x453f803fc0dc01c0

def z638 : W := mkw 0x0400960220860088 0x82004b0110430044 0x00001e0000000000 0x00000f0000000000

def z639 : W := mkw 0x517e498007716000 0x28bf24c003b8b000 0x097f018007f86000 0x04bf80c003fc3000

def z640 : W := mkw 0x3e7ff9fdd8000000 0x1f3ffcfeec000000 0x006fe1f198000000 0x0037f0f8cc000000

def z641 : W := mkw 0x53ae69b15271ec54 0x29d734d8a938f62a 0x7fefe1f1fe7ffc7f 0xbff7f0f8ff3ffe3f

def z642 : W := mkw 0x557edfca27f77288 0xaabf6fe513fbb944 0x8d7fff8e07ffe380 0x46bfffc703fff1c0

def z643 : W := mkw 0x107edb8005860000 0x083f6dc002c30000 0x0d7fff8007878000 0x06bfffc003c3c000

def z644 : W := mkw 0x002a4b8002d56000 0x001525c0016ab000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z645 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xcb9f1e0f81f803e1 0x65cf8f07c0fc01f0

def z646 : W := mkw 0x3602ff9278868498 0x9b017fc93c43424c 0x2400ff8078078018 0x12007fc03c03c00c

def z647 : W := mkw 0x0452beda6d96b69a 0x82295f6d36cb5b4d 0xbff0fffe7f87ff9f 0xdff87fff3fc3ffcf

def z648 : W := mkw 0x2e51b67ffd869698 0x9728db3ffec34b4c 0xaff0fe7fff879f99 0xd7f87f3fffc3cfcc

def z649 : W := mkw 0xbb7f49ed9f681b60 0x5dbfa4f6cfb40db0 0xcbff01ff9ff81fe1 0xe5ff80ffcffc0ff0

def z650 : W := mkw 0x512f4f86aafd61aa 0x2897a7c3557eb0d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z651 : W := mkw 0x02ab69b5da59ed76 0x0155b4daed2cf6bb 0x7fefe1f1fe7ffc7f 0xbff7f0f8ff3ffe3f

def z652 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf1971e0e01fc63ff 0x78cb8f0700fe31ff

def z653 : W := mkw 0x8d7cb07947629e50 0xc6be583ca3b14f28 0x0060e07006039c00 0x803070380301ce00

def z654 : W := mkw 0x00020a80009c21aa 0x00010540004e10d5 0xfd9f1f8001fc63ff 0x7ecf8fc000fe31ff

def z655 : W := mkw 0x557cf75a67e7d698 0xaabe7bad33f3eb4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z656 : W := mkw 0x0400b65a60869698 0x82005b2d30434b4c 0xa680fe7e60079f99 0xd3407f3f3003cfcc

def z657 : W := mkw 0x3a2f69b5d8000000 0x1d17b4daec000000 0x0e6fe1f1f8000000 0x0737f0f8fc000000

def z658 : W := mkw 0x3e7cf77b75869698 0x9f3e7bbdbac34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z659 : W := mkw 0x02836f96f89de5be 0x0141b7cb7c4ef2df 0xff9fff8ff9ffe3ff 0x7fcfffc7fcfff1ff

def z660 : W := mkw 0x0028002100000000 0x0014001080000000 0x0a68007180000000 0x05340038c0000000

def z661 : W := mkw 0x7f7ffffffff7f698 0xbfbffffffffbfb4c 0xafffffffffffff99 0xd7ffffffffffffcc

def z662 : W := mkw 0x53ffffb7ffffedfe 0x29ffffdbfffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z663 : W := mkw 0x0050920005869698 0x8028490002c34b4c 0xadf0fe0007879f99 0xd6f87f0003c3cfcc

def z664 : W := mkw 0x0450964a25861288 0x82284b2512c30944 0xaf901e0e61840399 0x57c80f0730c201cc

def z665 : W := mkw 0x0000000002400840 0x0000000001200420 0x4180000006401c61 0xa0c0000003200e30

def z666 : W := mkw 0x0050000005000000 0x0028000002800000 0x0970000007800000 0x04b8000003c00000

def z667 : W := mkw 0x4150920007f76000 0x20a8490003fbb000 0x0d70fe0007ffe000 0x06b87f0003fff000

def z668 : W := mkw 0x0080000002414844 0x004000000120a422 0x5000000000406066 0x2800000000203033

def z669 : W := mkw 0x0450964a25869698 0x82284b2512c34b4c 0xa1901e0e07879f99 0xd0c80f0703c3cfcc

def z670 : W := mkw 0x7f7ffffffdb62000 0x3fbffffffedb1000 0x0e7ffffff9b80000 0x073ffffffcdc0000

def z671 : W := mkw 0x0050004805001200 0x0028002402800900 0x0060007006001c00 0x8030003803000e00

def z672 : W := mkw 0x0000040220000088 0x0000020110000044 0xa280000e60000399 0x51400007300001cc

def z673 : W := mkw 0x00020e822894208a 0x00010741144a1045 0x7f881f81f844607f 0x3fc40fc0fc22303f

def z674 : W := mkw 0x4100000002716000 0x208000000138b000 0x0000000000786000 0x00000000003c3000

def z675 : W := mkw 0x8000000000081b60 0x4000000000040db0 0xc080000000001fe1 0xe040000000000ff0

def z676 : W := mkw 0x0050064a25841288 0x0028032512c20944 0xaff01e7e67841f99 0xd7f80f3f33c20fcc

def z677 : W := mkw 0x517e9a8007f62000 0x28bf4d4003fb1000 0x097f1e0007f80000 0x04bf8f0003fc0000

def z678 : W := mkw 0x0228613152414000 0x01143098a920a000 0x0f68e1f1fe47e000 0x07b470f8ff23f000

def z679 : W := mkw 0x3efcf1795241cc54 0x1f7e78bca920e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z680 : W := mkw 0x8851006d85081b60 0x44288036c2840db0 0xcbf0007f87801fe1 0xe5f8003fc3c00ff0

def z681 : W := mkw 0x0028410002414000 0x001420800120a000 0x0008018000406000 0x000400c000203000

def z682 : W := mkw 0x0002088008102002 0x0001044004081001 0x1000018018006006 0x080000c00c003003

def z683 : W := mkw 0x7f7efbf957f76000 0x3fbf7dfcabfbb000 0x0d7ffff007ffe000 0x06bffff803fff000

def z684 : W := mkw 0x0451b65eed8e97ba 0x8228db2f76c74bdd 0xfff0fe7fff879fff 0xfff87f3fffc3cfff

def z685 : W := mkw 0x0000020000840000 0x0000010000420000 0x0d101e0001840000 0x06880f0000c20000

def z686 : W := mkw 0xd17edb8007ff7b60 0x68bf6dc003ffbdb0 0xcdffff8007ffffe1 0xe6ffffc003fffff0

def z687 : W := mkw 0x0450964a25861288 0x82284b2512c30944 0x8bf01e7e07801f81 0xc5f80f3f03c00fc0

def z688 : W := mkw 0xaf7d247fff681b60 0x57be923fffb40db0 0xcbff007ffff81fe1 0xe5ff803ffffc0ff0

def z689 : W := mkw 0x03fc61315761cc54 0x01fe3098abb0e62a 0x7fffe1f1fffffc7f 0xbffff0f8fffffe3f

def z690 : W := mkw 0x0280203150008c54 0x01401018a800462a 0x0000007000001c00 0x8000003800000e00

def z691 : W := mkw 0xd97fdfefafff7bea 0x6cbfeff7d7ffbdf5 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0x0050004805001200 0x0028002402800900 0x8010000e01800380 0x4008000700c001c0

def z693 : W := mkw 0x0400b61260868498 0x82005b093043424c 0xaf90fe0e61878399 0x57c87f0730c3c1cc

def z694 : W := mkw 0x51579e86adbe21aa 0x28abcf4356df10d5 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z695 : W := mkw 0x02a8203152408c54 0x01541018a920462a 0x7be80071fe401c7f 0xbdf40038ff200e3f

def z696 : W := mkw 0x0000410000014000 0x000020800000a000 0x0400e1800007e000 0x020070c00003f000

def z697 : W := mkw 0x0000000000000000 0x0000000000000000 0x4b88000180400061 0x25c40000c0200030

def z698 : W := mkw 0x8150004807681b60 0x40a8002403b40db0 0xcbf0007e07f81fe1 0xe5f8003f03fc0ff0

def z699 : W := mkw 0x3e7ffffff89c21aa 0x1f3ffffffc4e10d5 0x8e7ffffff9b80380 0x473ffffffcdc01c0

def z700 : W := mkw 0x8d7cb67b67e69ed8 0xc6be5b3db3f34f6c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z701 : W := mkw 0x0450964a25861288 0x82284b2512c30944 0x8d70fe0e07878380 0x46b87f0703c3c1c0

def z702 : W := mkw 0x0280410010014004 0x014020800800a002 0x1000018018006006 0x080000c00c003003

def z703 : W := mkw 0x897d926d87ee1b60 0x44bec936c3f70db0 0xcffffe7f87ff9fe1 0xe7ffff3fc3ffcff0

def z704 : W := mkw 0x0028412102414840 0x001420908120a420 0x4fe8e1f18647fc61 0xa7f470f8c323fe30

def z705 : W := mkw 0x5106088000302000 0x2883044000181000 0x0007000000380000 0x00038000001c0000

def z706 : W := mkw 0x502adb8002d76000 0x28156dc0016bb000 0x0d68ff800647e000 0x06b47fc00323f000

def z707 : W := mkw 0x517edbc807f77200 0x28bf6de403fbb900 0x0d7ffff007fffc00 0x86bffff803fffe00

def z708 : W := mkw 0xae01247ff8089ff8 0xd700923ffc044ffc 0xe280007ff8001ff9 0xf140003ffc000ffc

def z709 : W := mkw 0x002b4d86aa414000 0x0015a6c35520a000 0x0f7fff8ffe47e000 0x07bfffc7ff23f000

def z710 : W := mkw 0x8d7cb27947ee9ff8 0xc6be593ca3f74ffc 0xe1e0e07007ff9ff9 0xf0f0703803ffcffc

def z711 : W := mkw 0x3e7cf379509c21aa 0x1f3e79bca84e10d5 0xf1e0e07001fc63ff 0x78f0703800fe31ff

def z712 : W := mkw 0xc97d026d87fe3b60 0x64be8136c3ff1db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z713 : W := mkw 0x3efffdfff8008c54 0x1f7ffefffc00462a 0x0e7ffffff8001c00 0x873ffffffc000e00

def z714 : W := mkw 0x897d906d876a1b60 0x44bec836c3b50db0 0xcbffe07f87fb9fe1 0xe5fff03fc3fdcff0

def z715 : W := mkw 0x057cb45a67600000 0x02be5a2d33b00000 0x0f7ffe7e67f80000 0x07bfff3f33fc0000

def z716 : W := mkw 0x3efffdfff8088dfe 0x1f7ffefffc0446ff 0xfefffffff8001fff 0xff7ffffffc000fff

def z717 : W := mkw 0x53fedba117f76844 0x29ff6dd08bfbb422 0x0d7fff8007ffe000 0x06bfffc003fff000

def z718 : W := mkw 0x507ed98000116000 0x283f6cc00008b000 0x0c7fff8000006000 0x063fffc000003000

def z719 : W := mkw 0xbffcf1795761de54 0x5ffe78bcabb0ef2a 0x0060e07006039c00 0x803070380301ce00

def z720 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x0000000007bb8000 0x0000000003ddc000

def z721 : W := mkw 0x13fef9b15761cc54 0x09ff7cd8abb0e62a 0x7ffffff1fffffc7f 0xbffffff8fffffe3f

def z722 : W := mkw 0x3603fd96f8000000 0x1b01fecb7c000000 0x0417ff8e78000000 0x020bffc73c000000

def z723 : W := mkw 0x2e832cfff8008c54 0x1741967ffc00462a 0x7f9f1ffff8447c7f 0xbfcf8ffffc223e3f

def z724 : W := mkw 0x06f8d76b37c75acc 0x837c6bb59be3ad66 0xd0181f8f99c063e6 0x680c0fc7cce031f3

def z725 : W := mkw 0x2e01267ffd869698 0x9700933ffec34b4c 0xa380007fff879f99 0xd1c0003fffc3cfcc

def z726 : W := mkw 0x7f7ffdfffa716000 0x3fbffefffd38b000 0x0f7ffffffe7fe000 0x07bfffffff3ff000

def z727 : W := mkw 0x3e2ffdb7f8000000 0x1f17fedbfc000000 0x0e6ffff1f8000000 0x0737fff8fc000000

def z728 : W := mkw 0xbd7fbcffef681b60 0x5ebfde7ff7b40db0 0xcffffe7fe7f81fe1 0xe7ffff3ff3fc0ff0

def z729 : W := mkw 0x997f98ed87681b60 0x4cbfcc76c3b40db0 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z730 : W := mkw 0x517cd30007e74000 0x28be698003f3a000 0x0d7ffe0007ff8000 0x06bfff0003ffc000

def z731 : W := mkw 0x00000200009c2120 0x00000100004e1090 0xc180000001fc63e1 0x60c0000000fe31f0

def z732 : W := mkw 0x887d006d80081b60 0x443e8036c0040db0 0xcbff007f81f81fe1 0xe5ff803fc0fc0ff0

def z733 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x2f9f1f8ff8040019 0x17cf8fc7fc02000c

def z734 : W := mkw 0x517e4b8007f76000 0x28bf25c003fbb000 0x097f018007ffe000 0x04bf80c003fff000

def z735 : W := mkw 0x02ab6db7fa59ed76 0x0155b6dbfd2cf6bb 0x7ffffffffe7ffc7f 0xbfffffffff3ffe3f

def z736 : W := mkw 0xb702fd927f681b60 0x5b817ec93fb40db0 0xc580ff807ff81fe1 0xe2c07fc03ffc0ff0

def z737 : W := mkw 0x2650b45a78000000 0x13285a2d3c000000 0x0e70fe7e78000000 0x07387f3f3c000000

def z738 : W := mkw 0x8baf49a59a796966 0x45d7a4d2cd3cb4b3 0x500f018198786066 0x280780c0cc3c3033

def z739 : W := mkw 0x517e9a8007f62000 0x28bf4d4003fb1000 0x0d7ffe0007ff8000 0x06bfff0003ffc000

def z740 : W := mkw 0x0400064a25861288 0x8200032512c30944 0x8000000e01800380 0x4000000700c001c0

def z741 : W := mkw 0xfb2f49a59a796960 0x7d97a4d2cd3cb4b0 0x400f018198786060 0x200780c0cc3c3030

def z742 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x04171f8e78000000 0x020b8fc73c000000

def z743 : W := mkw 0x897d026d87ec1be8 0x44be8136c3f60df4 0xebff007f87fc1ff9 0xf5ff803fc3fe0ffc

def z744 : W := mkw 0x0050024805841288 0x0028012402c20944 0xabf0007e07841f99 0xd5f8003f03c20fcc

def z745 : W := mkw 0x512edb8007f76000 0x28976dc003fbb000 0x050fff8007ffe000 0x0287ffc003fff000

def z746 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x4fffff8187ffe061 0x27ffffc0c3fff030

def z747 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xff9f018ff9fc63ff 0x7fcf80c7fcfe31ff

def z748 : W := mkw 0x5102db8007f76000 0x28816dc003fbb000 0x0d1fff8007ffe000 0x068fffc003fff000

def z749 : W := mkw 0x00010606ad8e97ba 0x8000830356c74bdd 0xf380000fff879fff 0xf9c00007ffc3cfff

def z750 : W := mkw 0x83a8633157fdfffe 0x41d43198abfeffff 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z751 : W := mkw 0x3c54b45a60000000 0x1e2a5a2d30000000 0x0e70fe7e60000000 0x07387f3f30000000

def z752 : W := mkw 0x00010406a8000000 0x0000820354000000 0x0e101e0ff8000000 0x07080f07fc000000

def z753 : W := mkw 0xbd579cceaf681b60 0x5eabce6757b40db0 0xc1971e0e07f81fe1 0xe0cb8f0703fc0ff0

def z754 : W := mkw 0x147ef9d845029610 0x8a3f7cec22814b08 0x0c7ffff006039c00 0x863ffff80301ce00

def z755 : W := mkw 0x3e57fddef8000000 0x1f2bfeef7c000000 0x0017fe0e00000000 0x000bff0700000000

def z756 : W := mkw 0x512ed98002716000 0x28976cc00138b000 0x040fff8000786000 0x0207ffc0003c3000

def z757 : W := mkw 0x507ed98000034000 0x283f6cc00001a000 0x0c7fff8000038000 0x063fffc00001c000

def z758 : W := mkw 0xc97d436d87ff7b60 0x64bea1b6c3ffbdb0 0xcfffe1ff87ffffe1 0xe7fff0ffc3fffff0

def z759 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0c1f1f8e00000000 0x060f8fc700000000

def z760 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xf180000007c7ffff 0xf8c0000003e3ffff

def z761 : W := mkw 0x0450b45a60008410 0x02285a2d30004208 0x2e70fe7e60078018 0x17387f3f3003c00c

def z762 : W := mkw 0x00010406a0080120 0x0000820350040090 0xcf9f1e0fe1f803e1 0x67cf8f07f0fc01f0

def z763 : W := mkw 0x04022e926894a49a 0x82011749344a524d 0x34001f807804601e 0x1a000fc03c02300f

def z764 : W := mkw 0x0080020007c7dedc 0x8040010003e3ef6e 0xa180000007879f99 0xd0c0000003c3cfcc

def z765 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x046fff80067fe000 0x0237ffc0033ff000

def z766 : W := mkw 0x7e7ffdfff8034000 0x3f3ffefffc01a000 0x0e7ffffff8038000 0x073ffffffc01c000

def z767 : W := mkw 0x3e7fbcfff8000000 0x1f3fde7ffc000000 0x0a7f1e7ff8000000 0x053f8f3ffc000000

def z768 : W := mkw 0x02812416f80885be 0x0140920b7c0442df 0xf280000ff80003ff 0x79400007fc0001ff

def z769 : W := mkw 0x107ed98005000000 0x083f6cc002800000 0x0d7fff8007800000 0x06bfffc003c00000

def z770 : W := mkw 0x0450944a25001200 0x02284a2512800900 0x80101e0e01800380 0x40080f0700c001c0

def z771 : W := mkw 0x3efffdfff801c414 0x1f7ffefffc00e20a 0x7ffffffff847e07f 0x3ffffffffc23f03f

def z772 : W := mkw 0x147ffddee8000000 0x0a3ffeef74000000 0x0e7ffffff8000000 0x073ffffffc000000

def z773 : W := mkw 0x3650f55a70000000 0x1b287aad38000000 0x0e70fe7e60000000 0x07387f3f30000000

def z774 : W := mkw 0x107edb8002d56000 0x083f6dc0016ab000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z775 : W := mkw 0x53fef9b152716844 0x29ff7cd8a938b422 0x5e7ffff1f8786066 0x2f3ffff8fc3c3033

def z776 : W := mkw 0x1156988005200000 0x08ab4c4002900000 0x00171e0001b80000 0x000b8f0000dc0000

def z777 : W := mkw 0x997fd9ed87695b60 0x4cbfecf6c3b4adb0 0xcfffffff87ffffe1 0xe7ffffffc3fffff0

def z778 : W := mkw 0x9b7ff9fdd7681b60 0x4dbffcfeebb40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z779 : W := mkw 0x8d01267fe7ee9ff8 0xc680933ff3f74ffc 0xe380007fe7ff9ff9 0xf1c0003ff3ffcffc

def z780 : W := mkw 0x0453b8dccd1ab732 0x8229dc6e668d5b99 0x506fe1f19e7bfc66 0xa837f0f8cf3dfe33

def z781 : W := mkw 0x0000241260008410 0x0000120930004208 0x2ff0fe7e66079c19 0x97f87f3f3303ce0c

def z782 : W := mkw 0xbf7fddefbf681b60 0x5fbfeef7dfb40db0 0xc01f1f8f99f803e0 0x600f8fc7ccfc01f0

def z783 : W := mkw 0x2e7f2cfff8000000 0x173f967ffc000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z784 : W := mkw 0x517ed98007634000 0x28bf6cc003b1a000 0x0d7fff8007fb8000 0x06bfffc003fdc000

def z785 : W := mkw 0xbefffdfffa49df74 0x5f7ffefffd24efba 0xfffffffffe47ffff 0xffffffffff23ffff

def z786 : W := mkw 0x3effddefba414844 0x1f7feef7dd20a422 0x501f1f8f98406066 0x280f8fc7cc203033

def z787 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x7efffffff8407c7f 0xbf7ffffffc203e3f

def z788 : W := mkw 0x6f01267ffff76000 0x3780933ffffbb000 0x0300007fffffe000 0x0180003ffffff000

def z789 : W := mkw 0x02ab6fb7faddedfe 0x0155b7dbfd6ef6ff 0x8077fe7e07bb9f80 0xc03bff3f03ddcfc0

def z790 : W := mkw 0x00030c86a8080120 0x0001864354040090 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z791 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc1f7007e07f81fe1 0xe0fb803f03fc0ff0

def z792 : W := mkw 0x552e6dda6271f698 0xaa9736ed3138fb4c 0xa28f01fe60787f99 0xd14780ff303c3fcc

def z793 : W := mkw 0x06f8f57b7741de54 0x037c7abdbba0ef2a 0xfff8ffffffc7ffff 0xfffc7fffffe3ffff

def z794 : W := mkw 0x0450b45a60001288 0x82285a2d30000944 0x8e70fe7e60000380 0x47387f3f300001c0

def z795 : W := mkw 0x4100020005b76000 0x2080010002dbb000 0x0000000001bfe000 0x0000000000dff000

def z796 : W := mkw 0x4128430007f76000 0x2094218003fbb000 0x0160e00007ffe000 0x00b0700003fff000

def z797 : W := mkw 0xbffffdffff61de54 0x5ffffeffffb0ef2a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z798 : W := mkw 0x3e7ffdfffd021200 0x9f3ffefffe810900 0x0e7ffffff8000000 0x073ffffffc000000

def z799 : W := mkw 0x8bfd416d97695b64 0x45fea0b6cbb4adb2 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z800 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0e77fe7e60000000 0x073bff3f30000000

def z801 : W := mkw 0x0080020002d5ec54 0x00400100016af62a 0x7180000007fffc7f 0xb8c0000003fffe3f

def z802 : W := mkw 0x517edb8007f77288 0xa8bf6dc003fbb944 0x8d7fff8007ffe380 0x46bfffc003fff1c0

def z803 : W := mkw 0x3f7ffdfffa600000 0x1fbffefffd300000 0x0e7ffffff8780000 0x073ffffffc3c0000

def z804 : W := mkw 0x0003088488000000 0x0001844244000000 0x0c1f1f8198000000 0x060f8fc0cc000000

def z805 : W := mkw 0x3aaf49a59a596966 0x1d57a4d2cd2cb4b3 0x500f018198786066 0x280780c0cc3c3033

def z806 : W := mkw 0x107ed98005020000 0x083f6cc002810000 0x0c7fff8006038000 0x063fffc00301c000

def z807 : W := mkw 0x0450b45a60009698 0x82285a2d30004b4c 0xa2901e7e60001f99 0xd1480f3f30000fcc

def z808 : W := mkw 0x00030c86a8000088 0x0001864354000044 0xae9f1f8ff8000399 0x574f8fc7fc0001cc

def z809 : W := mkw 0x0000020000840088 0x0000010000420044 0xf180000001c463ff 0x78c0000000e231ff

def z810 : W := mkw 0x8955004c87681b60 0x44aa802643b40db0 0xcbf7007e07f81fe1 0xe5fb803f03fc0ff0

def z811 : W := mkw 0xbffffdfffa69cd74 0x5ffffefffd34e6ba 0x7ffffffffe7ffc7f 0xbfffffffff3ffe3f

def z812 : W := mkw 0xbf2ffdb7fa680960 0x5f97fedbfd3404b0 0x440fff81f8780060 0x2207ffc0fc3c0030

def z813 : W := mkw 0x0051024c859eb7ba 0x8028812642cf5bdd 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z814 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xfbff007f87fc7fff 0xfdff803fc3fe3fff

def z815 : W := mkw 0x0080020002dd69ee 0x00400100016eb4f7 0xf180000001fc63ff 0x78c0000000fe31ff

def z816 : W := mkw 0x3e7ffdfff80801aa 0x1f3ffefffc0400d5 0xfffffffff9f803ff 0x7ffffffffcfc01ff

def z817 : W := mkw 0x3e7ffdfff8102000 0x1f3ffefffc081000 0x0e7ffffff8786000 0x073ffffffc3c3000

def z818 : W := mkw 0x997fddefaf681b60 0x4cbfeef7d7b40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z819 : W := mkw 0x117e988007600000 0x08bf4c4003b00000 0x097f1e0007f80000 0x04bf8f0003fc0000

def z820 : W := mkw 0x0450b45a65009610 0x02285a2d32804b08 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z821 : W := mkw 0x3e7ffdfffa41c410 0x1f3ffefffd20e208 0x2ffffffffe47fc19 0x97ffffffff23fe0c

def z822 : W := mkw 0x3e7ffdfff81821aa 0x1f3ffefffc0c10d5 0xfefffffff87863ff 0x7f7ffffffc3c31ff

def z823 : W := mkw 0x53ae4ba117f7ec54 0x29d725d08bfbf62a 0x718f01819ffffc7f 0xb8c780c0cffffe3f

def z824 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xabe0007007879f99 0xd5f0003803c3cfcc

def z825 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0x8d70fe7e07879f80 0xc6b87f3f03c3cfc0

def z826 : W := mkw 0x8bfd006d97681b64 0x45fe8036cbb40db2 0xdbff007f9ff81fe7 0xedff803fcffc0ff3

def z827 : W := mkw 0x3602bc9278000000 0x1b015e493c000000 0x00001e0078000000 0x00000f003c000000

def z828 : W := mkw 0x06f8f57b7241dedc 0x837c7abdb920ef6e 0xfff8fffffe47ffff 0xfffc7fffff23ffff

def z829 : W := mkw 0x0682ff927897e49e 0x83417fc93c4bf24f 0x3400ff807807e01e 0x1a007fc03c03f00f

def z830 : W := mkw 0x3eabfdfffa41cc54 0x1f55fefffd20e62a 0x7fe8fffffe47fc7f 0xbff47fffff23fe3f

def z831 : W := mkw 0x028061105001c414 0x014030882800e20a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z832 : W := mkw 0x3652fd9278000000 0x1b297ec93c000000 0x0c70ff8078000000 0x06387fc03c000000

def z833 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x001f1f8000000000 0x000f8fc000000000

def z834 : W := mkw 0x3f7ffdffff680120 0x1fbffeffffb40090 0xcffffffffff803e1 0x67fffffffffc01f0

def z835 : W := mkw 0x41fc022107f7ec54 0x20fe011083fbf62a 0x7bff007187fffc7f 0xbdff8038c3fffe3f

def z836 : W := mkw 0x107ed98002414000 0x083f6cc00120a000 0x0c7fff8006038000 0x063fffc00301c000

def z837 : W := mkw 0x26022c9278000000 0x130116493c000000 0x04001f8078000000 0x02000fc03c000000

def z838 : W := mkw 0x517edb8007f76088 0x28bf6dc003fbb044 0xadffff8007ffe399 0x56ffffc003fff1cc

def z839 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z840 : W := mkw 0x028063105095e49e 0x01403188284af24f 0x3400e1807807e01e 0x1a0070c03c03f00f

def z841 : W := mkw 0x0450b25845869698 0x8228592c22c34b4c 0x2060e07006079c18 0x903070380303ce0c

def z842 : W := mkw 0xbf7ffdffff6a9f70 0xdfbffeffffb54fb8 0xcffffffffffb9fe1 0xe7fffffffffdcff0

def z843 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xa000000001878398 0x5000000000c3c1cc

def z844 : W := mkw 0xbe7ffdfff8089ff8 0xdf3ffefffc044ffc 0xeefffffff8001ff9 0xf77ffffffc000ffc

def z845 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0x8e70fe7e67839f80 0xc7387f3f33c1cfc0

def z846 : W := mkw 0x517edb8007f7608a 0x28bf6dc003fbb045 0x3d7fff8007ffe01e 0x1ebfffc003fff00f

def z847 : W := mkw 0x3652fdda78000000 0x1b297eed3c000000 0x0410ff8e78000000 0x02087fc73c000000

def z848 : W := mkw 0x0450944a20000000 0x02284a2510000000 0x0c70fe0e00000000 0x06387f0700000000

def z849 : W := mkw 0x3e7efdfb78000000 0x1f3f7efdbc000000 0x0e68fff1f8000000 0x07347ff8fc000000

def z850 : W := mkw 0x4128022107f76840 0x2094011083fbb420 0x4be8007187fffc61 0xa5f40038c3fffe30

def z851 : W := mkw 0x737edb801ff76000 0x39bf6dc00ffbb000 0x0d7fff801fffe000 0x06bfffc00ffff000

def z852 : W := mkw 0x0450b45a65029698 0x82285a2d32814b4c 0xaef0fe7e66039f99 0xd7787f3f3301cfcc

def z853 : W := mkw 0x087d026d809c21aa 0x043e8136c04e10d5 0xfbff007f81fc63ff 0x7dff803fc0fe31ff

def z854 : W := mkw 0xd97edbe907f77a40 0x6cbf6df483fbbd20 0x8ffffffe07ffff81 0xc7ffffff03ffffc0

def z855 : W := mkw 0x00000200059e33aa 0x8000010002cf19d5 0xf180000001fc63ff 0x78c0000000fe31ff

def z856 : W := mkw 0x53fedba117f76844 0x29ff6dd08bfbb422 0x7fffff81ffffe07f 0x3fffffc0fffff03f

def z857 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x001f1f8f98000000 0x000f8fc7cc000000

def z858 : W := mkw 0x517fdd86aa796122 0x28bfeec3553cb091 0x5e7fff8ff8786066 0x2f3fffc7fc3c3033

def z859 : W := mkw 0x5156988005220000 0x28ab4c4002910000 0x00171e0000000000 0x000b8f0000000000

def z860 : W := mkw 0x00800200009de5be 0x00400100004ef2df 0xf180000001ffe3ff 0x78c0000000fff1ff

def z861 : W := mkw 0xbb2f4da7ba680960 0x5d97a6d3dd3404b0 0xcf9f1f8ff9f803e1 0x67cf8fc7fcfc01f0

def z862 : W := mkw 0x7e7ffdfff8116000 0x3f3ffefffc08b000 0x0e7ffffff8006000 0x073ffffffc003000

def z863 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x5e1f1f8ff8406066 0x2f0f8fc7fc203033

def z864 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x540f1f81f8786066 0x2a078fc0fc3c3033

def z865 : W := mkw 0x0000020000942000 0x00000100004a1000 0x091f000001fc6000 0x048f800000fe3000

def z866 : W := mkw 0x0080020002c7ccdc 0x804001000163e66e 0x718000000647fc7f 0xb8c000000323fe3f

def z867 : W := mkw 0x8bfd416d97695b64 0x45fea0b6cbb4adb2 0xdfffe1ff9fffffe7 0xeffff0ffcffffff3

def z868 : W := mkw 0x0000241260000000 0x0000120930000000 0x0e70fe7e60000000 0x07387f3f30000000

def z869 : W := mkw 0x3e7ffdfff8000088 0x1f3ffefffc000044 0xaefffffff8000399 0x577ffffffc0001cc

def z870 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x76e0e1f1fe07fc7f 0xbb7070f8ff03fe3f

def z871 : W := mkw 0x0000261265869698 0x8000130932c34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z872 : W := mkw 0x02f8637957c7dedc 0x817c31bcabe3ef6e 0xfff8e1ffffc7ffff 0xfffc70ffffe3ffff

def z873 : W := mkw 0x517cd30007ff61aa 0x28be698003ffb0d5 0xf1e0e00007ffe3ff 0x78f0700003fff1ff

def z874 : W := mkw 0x3c039ccea8000000 0x1e01ce6754000000 0x00001e0e00000000 0x00000f0700000000

def z875 : W := mkw 0x4000020002d76000 0x20000100016bb000 0x010000000647e000 0x008000000323f000

def z876 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0e78fffff8000000 0x073c7ffffc000000

def z877 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0x8017000e01b80380 0x400b800700dc01c0

def z878 : W := mkw 0x0450944a25021200 0x82284a2512810900 0x00101e0e00000000 0x00080f0700000000

def z879 : W := mkw 0x417c024807f7f698 0xa0be012403fbfb4c 0xabff007e07ffff99 0xd5ff803f03ffffcc

def z880 : W := mkw 0x02aa6db37a41cc54 0x015536d9bd20e62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z881 : W := mkw 0x127ed9a110000000 0x093f6cd088000000 0x0c7fff8198000000 0x063fffc0cc000000

def z882 : W := mkw 0x3c7f9cefa8000000 0x1e3fce77d4000000 0x001f1e0f80000000 0x000f8f07c0000000

def z883 : W := mkw 0x897d006d8f681b62 0x44be8036c7b40db1 0xdbff007f9ff81fe7 0xedff803fcffc0ff3

def z884 : W := mkw 0x3e7ffdfff8009610 0x9f3ffefffc004b08 0x0e7ffffff8001c00 0x873ffffffc000e00

def z885 : W := mkw 0xd92f4ba587ff7b60 0x6c97a5d2c3ffbdb0 0xc18f018187ffffe1 0xe0c780c0c3fffff0

def z886 : W := mkw 0x157efdda67601200 0x0abf7eed33b00900 0x8ffffffe67f81f81 0xc7ffffff33fc0fc0

def z887 : W := mkw 0x02ab6db7fa49cdfe 0x0155b6dbfd24e6ff 0xfffffffffe47ffff 0xffffffffff23ffff

def z888 : W := mkw 0x0401265eed9eb7ba 0x8200932f76cf5bdd 0xf380007fffffffff 0xf9c0003fffffffff

def z889 : W := mkw 0x417c020007f62000 0x20be010003fb1000 0x097f000007f80000 0x04bf800003fc0000

def z890 : W := mkw 0x0100020007e69698 0x8080010003f34b4c 0xa180000007ff9f99 0xd0c0000003ffcfcc

def z891 : W := mkw 0x017d002587680960 0x00be8012c3b404b0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z892 : W := mkw 0x4180020007f7fedc 0xa0c0010003fbff6e 0xf180000007ffffff 0xf8c0000003ffffff

def z893 : W := mkw 0x3e7ffdfffa414840 0x1f3ffefffd20a420 0x4ffffffffe47fc61 0xa7ffffffff23fe30

def z894 : W := mkw 0x00020e8220942088 0x00010741104a1044 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z895 : W := mkw 0xd97edbc807f77200 0x6cbf6de403fbb900 0x0d7fff8007ffe000 0x06bfffc003fff000

def z896 : W := mkw 0x2eab6dfffa41cc54 0x1755b6fffd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z897 : W := mkw 0x3f7ffdfffd200000 0x1fbffefffe900000 0x0e7ffffff9b80000 0x073ffffffcdc0000

def z898 : W := mkw 0x1282f9905001c414 0x09417cc82800e20a 0x3400ff807807e01e 0x1a007fc03c03f00f

def z899 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xf380000f81fc63ff 0x79c00007c0fe31ff

def z900 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xfff0fe7e67c7ffff 0xfff87f3f33e3ffff

def z901 : W := mkw 0x0050024805861288 0x8028012402c30944 0x8bf0007e07801f81 0xc5f8003f03c00fc0

def z902 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0x8000000e01b80380 0x4000000700dc01c0

def z903 : W := mkw 0x107ed9c800000000 0x083f6ce400000000 0x0e7ffffe00000000 0x073fffff00000000

def z904 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x7e9f1f8ff800007f 0x3f4f8fc7fc00003f

def z905 : W := mkw 0xbefffdfff8089f74 0x5f7ffefffc044fba 0xfefffffff8001fff 0xff7ffffffc000fff

def z906 : W := mkw 0x4100020007ff6122 0x2080010003ffb091 0x5100000007ffe066 0x2880000003fff033

def z907 : W := mkw 0x8851926d858e1b60 0x4428c936c2c70db0 0xcff0fe7f87879fe1 0xe7f87f3fc3c3cff0

def z908 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x7f9f1f8ff87c607f 0x3fcf8fc7fc3e303f

def z909 : W := mkw 0xbd7f9cefaf601a40 0x5ebfce77d7b00d20 0x00771e7e06001c00 0x803b8f3f03000e00

def z910 : W := mkw 0x0a7f6dfff8000000 0x053fb6fffc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z911 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0c1fff8078000000 0x060fffc03c000000

def z912 : W := mkw 0x50024b8000976000 0x280125c0004bb000 0x000001800007e000 0x000000c00003f000

def z913 : W := mkw 0x8c7db47fe0089ff8 0xc63eda3ff0044ffc 0xeefffe7fe0001ff9 0xf77fff3ff0000ffc

def z914 : W := mkw 0x0000040220000000 0x0000020110000000 0x8f901e0e61800381 0x47c80f0730c001c0

def z915 : W := mkw 0x8955024c85bc33aa 0x44aa812642de19d5 0x8017000e01b80380 0x400b800700dc01c0

def z916 : W := mkw 0x3ed7fddef801c414 0x1f6bfeef7c00e20a 0x3417ff8e7807e01e 0x1a0bffc73c03f00f

def z917 : W := mkw 0x028061315001cc54 0x01403098a800e62a 0x7fe0e1f1fe07fc7f 0xbff070f8ff03fe3f

def z918 : W := mkw 0x4100020007f77200 0x2080010003fbb900 0x8180000007ffff81 0xc0c0000003ffffc0

def z919 : W := mkw 0x008002000087c49c 0x804001000043e24e 0x300000000007e01e 0x180000000003f00f

def z920 : W := mkw 0x3402bc9268000000 0x1a015e4934000000 0x0400fe0060000000 0x02007f0030000000

def z921 : W := mkw 0x3683fd96f801c414 0x1b41fecb7c00e20a 0x7f9fff8ff847e07f 0x3fcfffc7fc23f03f

def z922 : W := mkw 0x4128631047f7f698 0xa094318823fbfb4c 0xafe8e1f067ffff99 0xd7f470f833ffffcc

def z923 : W := mkw 0x26032c96f8000000 0x1301964b7c000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z924 : W := mkw 0x3efffdfffa596966 0x1f7ffefffd2cb4b3 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z925 : W := mkw 0xbf7ffdfffd281320 0x5fbffefffe940990 0xcffffffff9f803e1 0x67fffffffcfc01f0

def z926 : W := mkw 0xbd579ccead281320 0x5eabce6756940990 0xcf9f1f8ff9f803e1 0x67cf8fc7fcfc01f0

def z927 : W := mkw 0x3a7fdda7b8000000 0x1d3feed3dc000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z928 : W := mkw 0x06fbfdfffa41cc54 0x037dfefffd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z929 : W := mkw 0x017f0c86af600000 0x00bf864357b00000 0x0f7f1f8ffff80000 0x07bf8fc7fffc0000

def z930 : W := mkw 0x3e7ffdfffd001200 0x1f3ffefffe800900 0x8e7ffffff9800380 0x473ffffffcc001c0

def z931 : W := mkw 0x3afff9b5da41cc54 0x1d7ffcdaed20e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z932 : W := mkw 0x187f98ed80000000 0x0c3fcc76c0000000 0x0a7f1e7f80000000 0x053f8f3fc0000000

def z933 : W := mkw 0x002a498000000000 0x001524c000000000 0x0c7fff8000000000 0x063fffc000000000

def z934 : W := mkw 0x400002000097608a 0x20000100004bb045 0x300000000007e01e 0x180000000003f00f

def z935 : W := mkw 0x2c030ccea8000000 0x1601866754000000 0x00171e0e00000000 0x000b8f0700000000

def z936 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0460fe7060000000 0x02307f3830000000

def z937 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x4ffffffffe439c61 0xa7ffffffff21ce30

def z938 : W := mkw 0xae032cfff8081b60 0x5701967ffc040db0 0xcf9f1ffff9f81fe1 0xe7cf8ffffcfc0ff0

def z939 : W := mkw 0x00032c96e8000000 0x0001964b74000000 0x0e7ffffff8000000 0x073ffffffc000000

def z940 : W := mkw 0x087f08ed80000000 0x043f8476c0000000 0x0e7f1fff80000000 0x073f8fffc0000000

def z941 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0x8077fe7e07b81f80 0xc03bff3f03dc0fc0

def z942 : W := mkw 0x897e0eeb2ff43aca 0x44bf077597fa1d65 0x34601ff07e047c1e 0x9a300ff83f023e0f

def z943 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0070fe7e00000000 0x00387f3f00000000

def z944 : W := mkw 0x0678f57b70000000 0x033c7abdb8000000 0x0e70fe7e60000000 0x07387f3f30000000

def z945 : W := mkw 0x4100020007e74000 0x2080010003f3a000 0x0100000007878000 0x0080000003c3c000

def z946 : W := mkw 0x0402be926096a498 0x82015f49304b524c 0x2400ff806007e018 0x12007fc03003f00c

def z947 : W := mkw 0x0000020005861288 0x8000010002c30944 0x8180000007801f81 0xc0c0000003c00fc0

def z948 : W := mkw 0x12aaf9b15241cc54 0x09557cd8a920e62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z949 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0177fe0007ffe000 0x00bbff0003fff000

def z950 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf99f000001fc63ff 0x7ccf800000fe31ff

def z951 : W := mkw 0x3652fdda78000000 0x1b297eed3c000000 0x0460fff078000000 0x02307ff83c000000

def z952 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xaff8ffffff879f99 0xd7fc7fffffc3cfcc

def z953 : W := mkw 0x0000020005861200 0x0000010002c30900 0x8180000007879f81 0xc0c0000003c3cfc0

def z954 : W := mkw 0x2ef9f57ffa41cc54 0x177cfabffd20e62a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z955 : W := mkw 0xc100020007ff6960 0x6080010003ffb4b0 0x4100000007ffe060 0x2080000003fff030

def z956 : W := mkw 0x0050265a65849698 0x0028132d32c24b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z957 : W := mkw 0xbe7ffdfff8081b60 0x5f3ffefffc040db0 0xcffffffff9f81fe1 0xe7fffffffcfc0ff0

def z958 : W := mkw 0x3c7fddcea8000000 0x1e3feee754000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z959 : W := mkw 0xff7ffdffff6b5b60 0x7fbffeffffb5adb0 0xcffffffffffb9fe1 0xe7fffffffffdcff0

def z960 : W := mkw 0x0451b45ee0080120 0x0228da2f70040090 0xcffffe7fe1f803e1 0x67ffff3ff0fc01f0

def z961 : W := mkw 0x428063105097e414 0x21403188284bf20a 0x3400e1807807e01e 0x1a0070c03c03f00f

def z962 : W := mkw 0x897d046fa7681b60 0x44be8237d3b40db0 0xcfff1e7fe7f81fe1 0xe7ff8f3ff3fc0ff0

def z963 : W := mkw 0x4000020005976000 0x2000010002cbb000 0x010000000787e000 0x0080000003c3f000

def z964 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x02171e0ff8000000 0x010b8f07fc000000

def z965 : W := mkw 0x897d906d87681b60 0x44bec836c3b40db0 0xcffffe7f87f81fe1 0xe7ffff3fc3fc0ff0

def z966 : W := mkw 0x517ed98007634000 0x28bf6cc003b1a000 0x0460ff8006038000 0x02307fc00301c000

def z967 : W := mkw 0x3c579cefa8000000 0x1e2bce77d4000000 0x02171e7f80000000 0x010b8f3fc0000000

def z968 : W := mkw 0x3a7fd9a598000000 0x1d3fecd2cc000000 0x001f1f8198000000 0x000f8fc0cc000000

def z969 : W := mkw 0x3e7ffdfff8102002 0x1f3ffefffc081001 0x1e7ffffff8006006 0x0f3ffffffc003003

def z970 : W := mkw 0xbf7ffdffff680960 0x5fbffeffffb404b0 0x4f7ffffffff80060 0x27bffffffffc0030

def z971 : W := mkw 0x4180020007f7ec54 0x20c0010003fbf62a 0x0100000007fffc00 0x8080000003fffe00

def z972 : W := mkw 0xbb7fd9a59f680960 0x5dbfecd2cfb404b0 0x4d7fff819ff80060 0x26bfffc0cffc0030

def z973 : W := mkw 0x3e57bcfff8000000 0x1f2bde7ffc000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z974 : W := mkw 0x04539ccea8000000 0x0229ce6754000000 0x00171e0e00000000 0x000b8f0700000000

def z975 : W := mkw 0x3857988488000000 0x1c2bcc4244000000 0x00171e0000000000 0x000b8f0000000000

def z976 : W := mkw 0x4180020007ffedfe 0x20c0010003fff6ff 0xf180000007ffffff 0xf8c0000003ffffff

def z977 : W := mkw 0x3e7ffdfffa400000 0x1f3ffefffd200000 0x0f7ffffffe400000 0x07bfffffff200000

def z978 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa3e0e07e67879f99 0xd1f0703f33c3cfcc

def z979 : W := mkw 0x36d2fdda7801c414 0x1b697eed3c00e20a 0x3ff0fffe7e07fc1f 0x9ff87fff3f03fe0f

def z980 : W := mkw 0x02a865337241cc54 0x01543299b920e62a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z981 : W := mkw 0x557edbc807f77200 0xaabf6de403fbb900 0x0d7fff8007ffe000 0x06bfffc003fff000

def z982 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0a1f1e0f80000000 0x050f8f07c0000000

def z983 : W := mkw 0x89fd006d87695b64 0x44fe8036c3b4adb2 0xdbff007f87f87fe7 0xedff803fc3fc3ff3

def z984 : W := mkw 0x3e7ffdfff8182122 0x1f3ffefffc0c1091 0x7ffffffff87c607f 0x3ffffffffc3e303f

def z985 : W := mkw 0x0450b45a65029610 0x82285a2d32814b08 0x0070fe7e06039c00 0x80387f3f0301ce00

def z986 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x0077fe0007bb8000 0x003bff0003ddc000

def z987 : W := mkw 0x7d579ccead220000 0x3eabce6756910000 0x00171e0e00000000 0x000b8f0700000000

def z988 : W := mkw 0x02802231509cadfe 0x01401118a84e56ff 0xf3800071f9fc7fff 0xf9c00038fcfe3fff

def z989 : W := mkw 0x5100d30007f76000 0x2880698003fbb000 0x0100e00007ffe000 0x0080700003fff000

def z990 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xaf80000067879f99 0xd7c0000033c3cfcc

def z991 : W := mkw 0x1002988000000000 0x08014c4000000000 0x00001e0000000000 0x00000f0000000000

def z992 : W := mkw 0x8ffdf57ff769df74 0x47fefabffbb4efba 0xffffffffffffffff 0xffffffffffffffff

def z993 : W := mkw 0x008002000587d69c 0x8040010002c3eb4e 0xb18000000787ff9f 0xd8c0000003c3ffcf

def z994 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xcfff01fffff81fe1 0xe7ff80fffffc0ff0

def z995 : W := mkw 0x00024b8000956000 0x000125c0004ab000 0x0d1fff8001ffe000 0x068fffc000fff000

def z996 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0e08ff81f8000000 0x07047fc0fc000000

def z997 : W := mkw 0x8151004c87681b60 0x40a8802643b40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z998 : W := mkw 0x00020c822800008a 0x0001064114000045 0x34001f807800001e 0x1a000fc03c00000f

def z999 : W := mkw 0x0450b45a65029610 0x82285a2d32814b08 0x0460fe7066039c00 0x82307f383301ce00

def z1000 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xeff8fe7fe7c79ff9 0xf7fc7f3ff3e3cffc

def z1001 : W := mkw 0x517edb8007f76840 0x28bf6dc003fbb420 0x4dffff8007fffc61 0xa6ffffc003fffe30

def z1002 : W := mkw 0x2c51944ea8000000 0x1628ca2754000000 0x00101e0e00000000 0x00080f0700000000

def z1003 : W := mkw 0x02ab6bb5daddedfe 0x0155b5daed6ef6ff 0xffefe1f1ffffffff 0xfff7f0f8ffffffff

def z1004 : W := mkw 0xd803dbed809f7b60 0x6c01edf6c04fbdb0 0xc680ffff8007ffe1 0xe3407fffc003fff0

def z1005 : W := mkw 0x53fcf33157f7ec54 0x29fe7998abfbf62a 0x7fe8e1f1fffffc7f 0xbff470f8fffffe3f

def z1006 : W := mkw 0x41010606afff61aa 0x2080830357ffb0d5 0xf380000fffffe3ff 0x79c00007fffff1ff

def z1007 : W := mkw 0x0450b45a60009698 0x82285a2d30004b4c 0xaff0fe7e66079f99 0xd7f87f3f3303cfcc

def z1008 : W := mkw 0x4100430007f76000 0x2080218003fbb000 0x0500e18007ffe000 0x028070c003fff000

def z1009 : W := mkw 0x597edbe907f76000 0x2cbf6df483fbb000 0x0d7ffff007ffe000 0x06bffff803fff000

def z1010 : W := mkw 0x8d7d906d876a1b60 0xc6bec836c3b50db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1011 : W := mkw 0x0450944a20000000 0x02284a2510000000 0x0e101e0e60000000 0x07080f0730000000

def z1012 : W := mkw 0x897f0cefaf681bea 0x44bf8677d7b40df5 0xffff1ffffff81fff 0xffff8ffffffc0fff

def z1013 : W := mkw 0x00010204858e97b8 0x8000810242c74bdc 0xeb9f000f87ff9ff9 0xf5cf8007c3ffcffc

def z1014 : W := mkw 0x0450b45a65029610 0x82285a2d32814b08 0x8ff0fe7e67839f81 0xc7f87f3f33c1cfc0

def z1015 : W := mkw 0x400002000097e498 0xa0000100004bf24c 0x200000000007e018 0x100000000003f00c

def z1016 : W := mkw 0x0efdf57ff241cc54 0x077efabff920e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1017 : W := mkw 0x8d2db637e2ee8df8 0xc696db1bf17746fc 0x640ffe01e07f8078 0x3207ff00f03fc03c

def z1018 : W := mkw 0xbf7ffdfffa680960 0x5fbffefffd3404b0 0x4ffffffffe781c61 0xa7ffffffff3c0e30

def z1019 : W := mkw 0x1402fd9260000000 0x0a017ec930000000 0x0400ff8060000000 0x02007fc030000000

def z1020 : W := mkw 0x117fdd86af680120 0x08bfeec357b40090 0xcfffff8ffff803e1 0x67ffffc7fffc01f0

def z1021 : W := mkw 0x107ef99040008410 0x083f7cc820004208 0x2ffffff066079c19 0x97fffff83303ce0c

def z1022 : W := mkw 0x517ed98007634000 0x28bf6cc003b1a000 0x0077fe0006038000 0x003bff000301c000

def z1023 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xffff1ffffffc7fff 0xffff8ffffffe3fff

def z1024 : W := mkw 0x12fed9a112414844 0x097f6cd08920a422 0x5c7fff8198406066 0x2e3fffc0cc203033

def z1025 : W := mkw 0x0400261260868498 0x820013093043424c 0x2000000060078018 0x100000003003c00c

def z1026 : W := mkw 0x3cd79cceaa41cc54 0x1e6bce675520e62a 0x71971e0e0647fc7f 0xb8cb8f070323fe3f

def z1027 : W := mkw 0x0000900000000000 0x0000480000000000 0x0400fe0000000000 0x02007f0000000000

def z1028 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x2ffffffff8040019 0x17fffffffc02000c

def z1029 : W := mkw 0x3602fd9278102002 0x1b017ec93c081001 0x1400ff8078006006 0x0a007fc03c003003

def z1030 : W := mkw 0x2e01b47ff8000000 0x1700da3ffc000000 0x0600fe7ff8000000 0x03007f3ffc000000

def z1031 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x2ff0fe7e60040019 0x17f87f3f3002000c

def z1032 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x00171e0e00380000 0x000b8f07001c0000

def z1033 : W := mkw 0x3efffdfff8014004 0x1f7ffefffc00a002 0x1e7ffffff8006006 0x0f3ffffffc003003

def z1034 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0ffffff007fffc01 0x87fffff803fffe00

def z1035 : W := mkw 0x512e4b8007f76000 0x289725c003fbb000 0x000f018001f86000 0x000780c000fc3000

def z1036 : W := mkw 0x0000020005869610 0x8000010002c34b08 0x0100000007879c00 0x8080000003c3ce00

def z1037 : W := mkw 0x517ed98002716000 0x28bf6cc00138b000 0x0d7fff80067fe000 0x06bfffc0033ff000

def z1038 : W := mkw 0x0000060225869698 0x8000030112c34b4c 0xa380000e67879f99 0xd1c0000733c3cfcc

def z1039 : W := mkw 0x3653fddef8000000 0x1b29feef7c000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1040 : W := mkw 0x3efef9f95241cc54 0x1f7f7cfca920e62a 0x0d7ffff00647fc00 0x86bffff80323fe00

def z1041 : W := mkw 0xdbfcf1795763de54 0x6dfe78bcabb1ef2a 0x0060e07006039c00 0x803070380301ce00

def z1042 : W := mkw 0x8d7db47fe2680960 0x46beda3ff13404b0 0x4e7ffe7fe0780060 0x273fff3ff03c0030

def z1043 : W := mkw 0x8955004c85281320 0x44aa802642940990 0x8297007e01b81f81 0xc14b803f00dc0fc0

def z1044 : W := mkw 0x5554b65a65a69698 0xaaaa5b2d32d34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1045 : W := mkw 0x0000040220000000 0x0000020110000000 0x7f981f8ff844607f 0x3fcc0fc7fc22303f

def z1046 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x007fffff98000000 0x003fffffcc000000

def z1047 : W := mkw 0xbf7efdfb7f601a40 0x5fbf7efdbfb00d20 0x0460fff07e001c00 0x82307ff83f000e00

def z1048 : W := mkw 0x3affd9a59a414844 0x1d7fecd2cd20a422 0x5d7fff819e47e066 0x2ebfffc0cf23f033

def z1049 : W := mkw 0x0c55944ea0000000 0x062aca2750000000 0x00171e0e00000000 0x000b8f0700000000

def z1050 : W := mkw 0xbd7f9cefaa680960 0x5ebfce77d53404b0 0x401f1e0f80780060 0x200f8f07c03c0030

def z1051 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0xf2971e0ff80003ff 0x794b8f07fc0001ff

def z1052 : W := mkw 0x3c57bcdee8000000 0x1e2bde6f74000000 0x0077fe7e00000000 0x003bff3f00000000

def z1053 : W := mkw 0x0451b45ee8000000 0x0228da2f74000000 0x0e70fe7ff8000000 0x07387f3ffc000000

def z1054 : W := mkw 0xae81247ff8089f74 0x5740923ffc044fba 0xf280007ff8001fff 0xf940003ffc000fff

def z1055 : W := mkw 0x187fd9ed82414840 0x0c3fecf6c120a420 0x4fffffff8647fc61 0xa7ffffffc323fe30

def z1056 : W := mkw 0x3f7ffdffff600000 0x1fbffeffffb00000 0x0e7ffffffe000000 0x073fffffff000000

def z1057 : W := mkw 0x0000020000942000 0x00000100004a1000 0x0d08018001fc6000 0x068400c000fe3000

def z1058 : W := mkw 0x0451b45ee80801aa 0x0228da2f740400d5 0xfef0fe7ff80003ff 0x7f787f3ffc0001ff

def z1059 : W := mkw 0x00002210459eb7ba 0x8000110822cf5bdd 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z1060 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0x8007000001b80380 0x4003800000dc01c0

def z1061 : W := mkw 0x00500248059c33aa 0x0028012402ce19d5 0xfbf0007e07fc7fff 0xfdf8003f03fe3fff

def z1062 : W := mkw 0x7f7ffdfff8302000 0x3fbffefffc181000 0x0e7ffffff8380000 0x073ffffffc1c0000

def z1063 : W := mkw 0x00294506aa4941aa 0x0014a2835524a0d5 0xffe8e18ffe47e3ff 0x7ff470c7ff23f1ff

def z1064 : W := mkw 0x04032cdee8000000 0x0201966f74000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z1065 : W := mkw 0x517ed98007736000 0x28bf6cc003b9b000 0x0c7fff80067be000 0x063fffc0033df000

def z1066 : W := mkw 0x897d006d85281320 0x44be8036c2940990 0x8bff007f87b81f81 0xc5ff803fc3dc0fc0

def z1067 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1068 : W := mkw 0x3e579cefb8000000 0x1f2bce77dc000000 0x00171e0f98000000 0x000b8f07cc000000

def z1069 : W := mkw 0x1002d98000000000 0x08016cc000000000 0x0c1fff8000000000 0x060fffc000000000

def z1070 : W := mkw 0x3e7ffdfff8000840 0x1f3ffefffc000420 0x4efffffff8001c61 0xa77ffffffc000e30

def z1071 : W := mkw 0xc3a8633157ffff74 0x61d43198abffffba 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z1072 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0e7fff81f8000000 0x073fffc0fc000000

def z1073 : W := mkw 0x0000020000840088 0x0000010000420044 0xff880181f9c463ff 0x7fc400c0fce231ff

def z1074 : W := mkw 0x517ed98007716000 0x28bf6cc003b8b000 0x0d7fff8007f86000 0x06bfffc003fc3000

def z1075 : W := mkw 0x517dd506af6b41aa 0x28beea8357b5a0d5 0xf2e0e00ffe0383ff 0x79707007ff01c1ff

def z1076 : W := mkw 0x1056988000000000 0x082b4c4000000000 0x0c77fe0000000000 0x063bff0000000000

def z1077 : W := mkw 0x0080020007dffffe 0x8040010003efffff 0xf180000007ffffff 0xf8c0000003ffffff

def z1078 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x02101e7e60000000 0x01080f3f30000000

def z1079 : W := mkw 0x0450b65a6596b698 0x82285b2d32cb5b4c 0xaff0fe7e67ffff99 0xd7f87f3f33ffffcc

def z1080 : W := mkw 0x0402bc9268000000 0x02015e4934000000 0x0400ff8078000000 0x02007fc03c000000

def z1081 : W := mkw 0x8100020007febffa 0xc080010003ff5ffd 0xf180000007ffffff 0xf8c0000003ffffff

def z1082 : W := mkw 0x5052db8005976000 0x28296dc002cbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1083 : W := mkw 0x02a8633152d5ec54 0x01543198a96af62a 0x7fe8e1f1fffffc7f 0xbff470f8fffffe3f

def z1084 : W := mkw 0x3682fd9278014004 0x1b417ec93c00a002 0x1400ff8078006006 0x0a007fc03c003003

def z1085 : W := mkw 0x3602f99050000000 0x1b017cc828000000 0x0400ff8000000000 0x02007fc000000000

def z1086 : W := mkw 0xbd57bcdeed281320 0x5eabde6f76940990 0x8ff7fe7e67b81f81 0xc7fbff3f33dc0fc0

def z1087 : W := mkw 0x7f7ffdffff716000 0x3fbffeffffb8b000 0x0f7ffffffff86000 0x07bffffffffc3000

def z1088 : W := mkw 0x0450b45a65009698 0x82285a2d32804b4c 0xaff0fe7e67801f99 0xd7f87f3f33c00fcc

def z1089 : W := mkw 0x0280203150008c54 0x01401018a800462a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1090 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x091f000007ffe000 0x048f800003fff000

def z1091 : W := mkw 0x02a96335d2ddedfe 0x0154b19ae96ef6ff 0xffffe1ffffffffff 0xfffff0ffffffffff

def z1092 : W := mkw 0x3ed7bcfff8008c54 0x1f6bde7ffc00462a 0x72971e7ff8001c7f 0xb94b8f3ffc000e3f

def z1093 : W := mkw 0x0c7db47fe2408c50 0x063eda3ff1204628 0x6ffffe7fe6479c79 0xb7ffff3ff323ce3c

def z1094 : W := mkw 0x0050b61265868498 0x00285b0932c3424c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1095 : W := mkw 0x3e7ffdfffd020000 0x1f3ffefffe810000 0x0e7ffffffe038000 0x073fffffff01c000

def z1096 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0x8000000007839f80 0xc000000003c1cfc0

def z1097 : W := mkw 0x3efffdfff8008c54 0x1f7ffefffc00462a 0x7ffffffffe079c7f 0xbfffffffff03ce3f

def z1098 : W := mkw 0x0000020000848498 0x000001000042424c 0xa180000007879f99 0xd0c0000003c3cfcc

def z1099 : W := mkw 0x0450b45a60008410 0x02285a2d30004208 0x0e70fe7e66039c00 0x87387f3f3301ce00

def z1100 : W := mkw 0x81030c86af681b60 0x4081864357b40db0 0xcf9f1f8ffff81fe1 0xe7cf8fc7fffc0ff0

def z1101 : W := mkw 0x4100020005b6b698 0xa080010002db5b4c 0xa180000007bf9f99 0xd0c0000003dfcfcc

def z1102 : W := mkw 0x3a2f4da7b8000000 0x1d17a6d3dc000000 0x040f1f81f8000000 0x02078fc0fc000000

def z1103 : W := mkw 0x3e2bfdfff8000000 0x1f15fefffc000000 0x0e68fffff8000000 0x07347ffffc000000

def z1104 : W := mkw 0x00010204809c2120 0x00008102404e1090 0xcb9f000f81fc63e1 0x65cf8007c0fe31f0

def z1105 : W := mkw 0x4100020007f76088 0x2080010003fbb044 0xa180000007ffe399 0x50c0000003fff1cc

def z1106 : W := mkw 0x000002000096a49a 0x80000100004b524d 0x300000000007e01e 0x180000000003f00f

def z1107 : W := mkw 0x04d0b45a6241cc54 0x02685a2d3120e62a 0x7ff0fe7e6647fc7f 0xbff87f3f3323fe3f

def z1108 : W := mkw 0x38070c86a8000000 0x1c03864354000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1109 : W := mkw 0x000002000094208a 0x00000100004a1045 0x0000000000000000 0x0000000000000000

def z1110 : W := mkw 0x3c7fbcffe8000000 0x1e3fde7ff4000000 0x0e7ffe7fe0000000 0x073fff3ff0000000

def z1111 : W := mkw 0x2e81247ff8088dfe 0x1740923ffc0446ff 0xf280007ff8001fff 0xf940003ffc000fff

def z1112 : W := mkw 0xbf7ffdfffd281b60 0x5fbffefffe940db0 0xcefffffff9b81fe1 0xe77ffffffcdc0ff0

def z1113 : W := mkw 0x4100020007f7f610 0xa080010003fbfb08 0x0100000007fffc00 0x8080000003fffe00

def z1114 : W := mkw 0x89570ccead281320 0x44ab866756940990 0x8e1f1f8ff9b80380 0x470f8fc7fcdc01c0

def z1115 : W := mkw 0x022a69b150000000 0x011534d8a8000000 0x0e7ffff1f8000000 0x073ffff8fc000000

def z1116 : W := mkw 0x0050004805001200 0x0028002402800900 0x8bff007e07f81f81 0xc5ff803f03fc0fc0

def z1117 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf580018079fc63ff 0x7ac000c03cfe31ff

def z1118 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0c7ffffe00000000 0x063fffff00000000

def z1119 : W := mkw 0x7f7ffdfffa614000 0x3fbffefffd30a000 0x0e7ffffff8000000 0x073ffffffc000000

def z1120 : W := mkw 0x02832cb7f8008c54 0x0141965bfc00462a 0x7e9f1ffff8001c7f 0xbf4f8ffffc000e3f

def z1121 : W := mkw 0x0452bcda68000000 0x02295e6d34000000 0x0e70fffe78000000 0x07387fff3c000000

def z1122 : W := mkw 0x897d004c87681320 0x44be802643b40990 0x8bff007e07f81f81 0xc5ff803f03fc0fc0

def z1123 : W := mkw 0x4100020007fff7ba 0xa080010003fffbdd 0xf180000007ffffff 0xf8c0000003ffffff

def z1124 : W := mkw 0x507edb8000976000 0x283f6dc0004bb000 0x0d7fff8001ffe000 0x06bfffc000fff000

def z1125 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x021f1ffff8000000 0x010f8ffffc000000

def z1126 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xcfffe07f87ff9fe1 0xe7fff03fc3ffcff0

def z1127 : W := mkw 0x8c51b47fe0081b60 0x4628da3ff0040db0 0xcef0fe7fe0001fe1 0xe7787f3ff0000ff0

def z1128 : W := mkw 0x897d026d87fc3b60 0x44be8136c3fe1db0 0xcbff007f87fc7fe1 0xe5ff803fc3fe3ff0

def z1129 : W := mkw 0x3c57bcdee8000000 0x1e2bde6f74000000 0x02171e7e60000000 0x010b8f3f30000000

def z1130 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0d7fff8006078000 0x06bfffc00303c000

def z1131 : W := mkw 0x3602fd9278008498 0x9b017ec93c00424c 0x2400ff8078000018 0x12007fc03c00000c

def z1132 : W := mkw 0x987fd9ed80081b60 0x4c3fecf6c0040db0 0xceffffff80001fe1 0xe77fffffc0000ff0

def z1133 : W := mkw 0x377efd927f600000 0x1bbf7ec93fb00000 0x0d7fff807ff80000 0x06bfffc03ffc0000

def z1134 : W := mkw 0xbb7fd9ed9f681b60 0x5dbfecf6cfb40db0 0xcfffffff9ff81fe1 0xe7ffffffcffc0ff0

def z1135 : W := mkw 0x517ed98002716000 0x28bf6cc00138b000 0x001f1f8000786000 0x000f8fc0003c3000

def z1136 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xfd88018001fc63ff 0x7ec400c000fe31ff

def z1137 : W := mkw 0x0478f55a62414000 0x023c7aad3120a000 0x0f78fffe6647e000 0x07bc7fff3323f000

def z1138 : W := mkw 0x0050b25845869610 0x0028592c22c34b08 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1139 : W := mkw 0x017c020007fc21aa 0x00be010003fe10d5 0xf9ff000007fc63ff 0x7cff800003fe31ff

def z1140 : W := mkw 0x00000200059eb7ba 0x8000010002cf5bdd 0xa180000007bf9f99 0xd0c0000003dfcfcc

def z1141 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xab90000e07879f99 0xd5c8000703c3cfcc

def z1142 : W := mkw 0x3e7fddefb8000000 0x1f3feef7dc000000 0x00171e0e00000000 0x000b8f0700000000

def z1143 : W := mkw 0x10579c86a8000000 0x082bce4354000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1144 : W := mkw 0x0450b65a6596b69a 0x82285b2d32cb5b4d 0xbff0fe7e6787ff9f 0xdff87f3f33c3ffcf

def z1145 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x06001f8ff8000000 0x03000fc7fc000000

def z1146 : W := mkw 0x8100020005ae97b8 0xc080010002d74bdc 0xa180000007bf9f99 0xd0c0000003dfcfcc

def z1147 : W := mkw 0x1452fdda60000000 0x0a297eed30000000 0x0e70fffe60000000 0x07387fff30000000

def z1148 : W := mkw 0x557cf55a67634000 0x2abe7aad33b1a000 0x0e70fe7e66038000 0x07387f3f3301c000

def z1149 : W := mkw 0x3682fd9278008414 0x1b417ec93c00420a 0x3400ff807800001e 0x1a007fc03c00000f

def z1150 : W := mkw 0x3e56fdda78000000 0x1f2b7eed3c000000 0x0400ff8078000000 0x02007fc03c000000

def z1151 : W := mkw 0x897d066faffc3bea 0x44be8337d7fe1df5 0xfbff007ffffc7fff 0xfdff803ffffe3fff

def z1152 : W := mkw 0xd97d416d87695b60 0x6cbea0b6c3b4adb0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1153 : W := mkw 0x002a0ea32ad428ca 0x00150751956a1465 0x7fe81ff1fe447c7f 0xbff40ff8ff223e3f

def z1154 : W := mkw 0x00022e926894a49a 0x00011749344a524d 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1155 : W := mkw 0x3efffdfffa49cd74 0x1f7ffefffd24e6ba 0xffffffffffffffff 0xffffffffffffffff

def z1156 : W := mkw 0x7f7ffdffff736000 0x3fbffeffffb9b000 0x0e7ffffffe7be000 0x073fffffff3df000

def z1157 : W := mkw 0x41030a848fff6122 0x2081854247ffb091 0x510f01819fffe066 0x288780c0cffff033

def z1158 : W := mkw 0x83a8633157efdffc 0xc1d43198abf7effe 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z1159 : W := mkw 0x4100020007e7d698 0xa080010003f3eb4c 0xa180000007879f99 0xd0c0000003c3cfcc

def z1160 : W := mkw 0x7d7edbc807f76000 0x3ebf6de403fbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1161 : W := mkw 0x2e2b6dfff8000000 0x1715b6fffc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1162 : W := mkw 0xbf57fddefd281320 0x5fabfeef7e940990 0x8417ff8e79b80380 0x420bffc73cdc01c0

def z1163 : W := mkw 0x57fcf1795763de54 0xabfe78bcabb1ef2a 0x0060e07006039c00 0x803070380301ce00

def z1164 : W := mkw 0x362afdb378000000 0x1b157ed9bc000000 0x0408ff81f8000000 0x02047fc0fc000000

def z1165 : W := mkw 0x3e7efdfb78000000 0x1f3f7efdbc000000 0x0060fe7000000000 0x00307f3800000000

def z1166 : W := mkw 0x0400064a25869698 0x8200032512c34b4c 0xa180000e07879f99 0xd0c0000703c3cfcc

def z1167 : W := mkw 0x0451b45ee0000000 0x0228da2f70000000 0x0e7ffe7fe0000000 0x073fff3ff0000000

def z1168 : W := mkw 0x017c020007e69698 0x80be010003f34b4c 0xa9ff000007ff9f99 0xd4ff800003ffcfcc

def z1169 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0f7ffffff8446000 0x07bffffffc223000

def z1170 : W := mkw 0x3e7ffdfff8008410 0x1f3ffefffc004208 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1171 : W := mkw 0x8955024c85bc33aa 0x44aa812642de19d5 0xf197000e01fc63ff 0x78cb800700fe31ff

def z1172 : W := mkw 0x3e7ffdfff80801aa 0x1f3ffefffc0400d5 0xfffffffff84463ff 0x7ffffffffc2231ff

def z1173 : W := mkw 0x4550b65a65b6b698 0xa2a85b2d32db5b4c 0xaff0fe7e67bf9f99 0xd7f87f3f33dfcfcc

def z1174 : W := mkw 0x02806310509de5be 0x01403188284ef2df 0xf580e18079ffe3ff 0x7ac070c03cfff1ff

def z1175 : W := mkw 0x400002000597f698 0xa000010002cbfb4c 0xa18000000787ff99 0xd0c0000003c3ffcc

def z1176 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x7ff8fffff844607f 0x3ffc7ffffc22303f

def z1177 : W := mkw 0x0051004c85081320 0x0028802642840990 0x8bf7007e07b81f81 0xc5fb803f03dc0fc0

def z1178 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0x700f0181987c607e 0x380780c0cc3e303f

def z1179 : W := mkw 0x8180020007fdfffe 0x40c0010003feffff 0xf180000007ffffff 0xf8c0000003ffffff

def z1180 : W := mkw 0x3aaf4da7ba414844 0x1d57a6d3dd20a422 0x7f9f1f8ff844607f 0x3fcf8fc7fc22303f

def z1181 : W := mkw 0x0000020000840088 0x0000010000420044 0x8000000001800380 0x4000000000c001c0

def z1182 : W := mkw 0x4128430007f76000 0x2094218003fbb000 0x0108018007ffe000 0x008400c003fff000

def z1183 : W := mkw 0x8d7d267fe7ee9ff8 0xc6be933ff3f74ffc 0xebff007fe7ff9ff9 0xf5ff803ff3ffcffc

def z1184 : W := mkw 0x02026d9278000000 0x010136c93c000000 0x0400ff8078000000 0x02007fc03c000000

def z1185 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0x8100000001fc6380 0x4080000000fe31c0

def z1186 : W := mkw 0x3e07fd96f8000000 0x1f03fecb7c000000 0x0407ff8078000000 0x0203ffc03c000000

def z1187 : W := mkw 0x8801026d858e9ff8 0xc4008136c2c74ffc 0xe380007f87879ff9 0xf1c0003fc3c3cffc

def z1188 : W := mkw 0xaf7db47fff681b60 0x57beda3fffb40db0 0xcffffe7ffff81fe1 0xe7ffff3ffffc0ff0

def z1189 : W := mkw 0x0002088000000000 0x0001044000000000 0x7f9f1f81f844607f 0x3fcf8fc0fc22303f

def z1190 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xfbff007ffff81fff 0xfdff803ffffc0fff

def z1191 : W := mkw 0x00020c8228000000 0x0001064114000000 0x0c1f1f8078000000 0x060f8fc03c000000

def z1192 : W := mkw 0x3c579ccea8080120 0x1e2bce6754040090 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1193 : W := mkw 0x0400b21045869698 0x8200590822c34b4c 0xa180e00007879f99 0xd0c0700003c3cfcc

def z1194 : W := mkw 0x3efffdfffa414844 0x1f7ffefffd20a422 0x5f7ffffffe47e066 0x2fbfffffff23f033

def z1195 : W := mkw 0x3a7ff9b5d8000000 0x1d3ffcdaec000000 0x0e7ffff1f8000000 0x073ffff8fc000000

def z1196 : W := mkw 0x367efdda78000000 0x1b3f7eed3c000000 0x0e7ffffe78000000 0x073fffff3c000000

def z1197 : W := mkw 0x3656fd9278000000 0x1b2b7ec93c000000 0x0417ff8078000000 0x020bffc03c000000

def z1198 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x7dffff8007ffe07f 0x3effffc003fff03f

def z1199 : W := mkw 0x53d6bab155b6ac54 0x29eb5d58aadb562a 0x72971e71f9b81c7f 0xb94b8f38fcdc0e3f

def z1200 : W := mkw 0x017e4b8007f56000 0x00bf25c003fab000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1201 : W := mkw 0x0052988000000000 0x00294c4000000000 0x0c7fff8000000000 0x063fffc000000000

def z1202 : W := mkw 0x107ed9a100000000 0x083f6cd080000000 0x0e7ffff180000000 0x073ffff8c0000000

def z1203 : W := mkw 0x00020c8228000000 0x0001064114000000 0x7f881f81f844607f 0x3fc40fc0fc22303f

def z1204 : W := mkw 0x122af9b150000000 0x09157cd8a8000000 0x0e68fff1f8000000 0x07347ff8fc000000

def z1205 : W := mkw 0x00010606a08c01a8 0x00008303504600d4 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z1206 : W := mkw 0x02a8633152c5ccdc 0x01543198a962e66e 0xffe8e1f1ffc7ffff 0xfff470f8ffe3ffff

def z1207 : W := mkw 0xd9579eceadbe33aa 0x6cabcf6756df19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1208 : W := mkw 0x0450b65a6d86969a 0x82285b2d36c34b4d 0xbff0fe7e7f879f9f 0xdff87f3f3fc3cfcf

def z1209 : W := mkw 0x3a2f4ba59d869698 0x9d17a5d2cec34b4c 0xa18f01819f879f99 0xd0c780c0cfc3cfcc

def z1210 : W := mkw 0x00800200009cadfe 0x00400100004e56ff 0xf180000001fc7fff 0xf8c0000000fe3fff

def z1211 : W := mkw 0x0000024805869698 0x8000012402c34b4c 0xa380007e07879f99 0xd1c0003f03c3cfcc

def z1212 : W := mkw 0x5002db8000976000 0x28016dc0004bb000 0x0417ff8001bfe000 0x020bffc000dff000

def z1213 : W := mkw 0x0450b45a60009610 0x82285a2d30004b08 0x0e70fe7e60001c00 0x87387f3f30000e00

def z1214 : W := mkw 0x0050900000000000 0x0028480000000000 0x0d70fe0006078000 0x06b87f000303c000

def z1215 : W := mkw 0x00530ccea8000000 0x0029866754000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z1216 : W := mkw 0x00000200059e33aa 0x8000010002cf19d5 0x8000000001b80380 0x4000000000dc01c0

def z1217 : W := mkw 0x997ed9e907601a40 0x4cbf6cf483b00d20 0x0c7ffff006001c00 0x863ffff803000e00

def z1218 : W := mkw 0x3eaffdb7fa41cc54 0x1f57fedbfd20e62a 0x740fff81f847e07e 0x3a07ffc0fc23f03f

def z1219 : W := mkw 0x3e57bcdef8000000 0x1f2bde6f7c000000 0x00171e0e78000000 0x000b8f073c000000

def z1220 : W := mkw 0x897f0cefaa782962 0x44bf8677d53c14b1 0x5e7f1ffff8786066 0x2f3f8ffffc3c3033

def z1221 : W := mkw 0x0400940220000000 0x02004a0110000000 0x00001e0000000000 0x00000f0000000000

def z1222 : W := mkw 0x102ed98000000000 0x08176cc000000000 0x040fff8000000000 0x0207ffc000000000

def z1223 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0xf6801f8ff80003ff 0x7b400fc7fc0001ff

def z1224 : W := mkw 0xc97d006d876b5b60 0x64be8036c3b5adb0 0xcbff007f87fb9fe1 0xe5ff803fc3fdcff0

def z1225 : W := mkw 0x0450b45a65001200 0x02285a2d32800900 0x0e70fe7e66001c00 0x87387f3f33000e00

def z1226 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xa080000001801f99 0xd040000000c00fcc

def z1227 : W := mkw 0x127ef9b150000000 0x093f7cd8a8000000 0x0c7ffff000000000 0x063ffff800000000

def z1228 : W := mkw 0x0000020000840088 0x0000010000420044 0xab90000e01840399 0x55c8000700c201cc

def z1229 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xa180000001bc0399 0x50c0000000de01cc

def z1230 : W := mkw 0x0000020005860088 0x0000010002c30044 0xa180000007878399 0x50c0000003c3c1cc

def z1231 : W := mkw 0x0050964a25861288 0x00284b2512c30944 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1232 : W := mkw 0x3e7ffdfffa400840 0x1f3ffefffd200420 0x4e7ffffff8400060 0x273ffffffc200030

def z1233 : W := mkw 0x028063105087c49c 0x814031882843e24e 0x3400e1807807e01e 0x1a0070c03c03f00f

def z1234 : W := mkw 0x5002d98000116000 0x28016cc00008b000 0x0400ff8000006000 0x02007fc000003000

def z1235 : W := mkw 0x897d416d87695b60 0x44bea0b6c3b4adb0 0xffffe1ffffffffff 0xfffff0ffffffffff

def z1236 : W := mkw 0x8b7d416d97681b60 0x45bea0b6cbb40db0 0xcbff01ff9ff81fe1 0xe5ff80ffcffc0ff0

def z1237 : W := mkw 0xbf7df57ff7681b60 0x5fbefabffbb40db0 0xcffffe7fe7f81fe1 0xe7ffff3ff3fc0ff0

def z1238 : W := mkw 0x0050920005869698 0x8028490002c34b4c 0xa1e0e00007879f99 0xd0f0700003c3cfcc

def z1239 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xff80000061fc63ff 0x7fc0000030fe31ff

def z1240 : W := mkw 0x0452bcda60000000 0x02295e6d30000000 0x0e7ffffe60000000 0x073fffff30000000

def z1241 : W := mkw 0x8d7db47fe7689f70 0x46beda3ff3b44fb8 0xeffffe7fe7ff9ff9 0xf7ffff3ff3ffcffc

def z1242 : W := mkw 0x147cf55a60000000 0x0a3e7aad30000000 0x0e70fe7e60000000 0x07387f3f30000000

def z1243 : W := mkw 0x51024b8007f76000 0x288125c003fbb000 0x0100018007ffe000 0x008000c003fff000

def z1244 : W := mkw 0x3602fdb378000000 0x1b017ed9bc000000 0x0600fff1f8000000 0x03007ff8fc000000

def z1245 : W := mkw 0x0400b65a60869698 0x82005b2d30434b4c 0xafe0fe7e66079f99 0xd7f07f3f3303cfcc

def z1246 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0xfffffffffffc7fff 0xfffffffffffe3fff

def z1247 : W := mkw 0xab7d006d9f681b60 0x55be8036cfb40db0 0xcbff007f9ff81fe1 0xe5ff803fcffc0ff0

def z1248 : W := mkw 0x3efffdffff43de54 0x9f7ffeffffa1ef2a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1249 : W := mkw 0x3e7ffdfff8028410 0x9f3ffefffc014208 0x0e7ffffff8038000 0x073ffffffc01c000

def z1250 : W := mkw 0x0450b45a60028410 0x82285a2d30014208 0x0e70fe7e60038000 0x07387f3f3001c000

def z1251 : W := mkw 0xc128432107ff7b60 0x6094219083ffbdb0 0xcfe8e1f187ffffe1 0xe7f470f8c3fffff0

def z1252 : W := mkw 0xc100020007ff7bea 0x6080010003ffbdf5 0xf180000007ffffff 0xf8c0000003ffffff

def z1253 : W := mkw 0x00000200009ca5ba 0x00000100004e52dd 0xf180000007ffffff 0xf8c0000003ffffff

def z1254 : W := mkw 0x4180020007f76844 0x20c0010003fbb422 0x5100000007ffe066 0x2880000003fff033

def z1255 : W := mkw 0x8851006d85081b60 0x44288036c2840db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1256 : W := mkw 0x06f8f57b7743de54 0x837c7abdbba1ef2a 0x0e78fffffe039c00 0x873c7fffff01ce00

def z1257 : W := mkw 0x06f8f57b7241cc54 0x037c7abdb920e62a 0x0e70fe7e66039c00 0x87387f3f3301ce00

def z1258 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa1f0fe7e07879f99 0xd0f87f3f03c3cfcc

def z1259 : W := mkw 0x3e02fdfb78000000 0x1f017efdbc000000 0x0400fff078000000 0x02007ff83c000000

def z1260 : W := mkw 0x51060a8007f76000 0x2883054003fbb000 0x0107000007ffe000 0x0083800003fff000

def z1261 : W := mkw 0x7ffffdffff63cc54 0x3ffffeffffb1e62a 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1262 : W := mkw 0x0001000480080120 0x0000800240040090 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1263 : W := mkw 0x8100020007ec1be8 0x4080010003f60df4 0xe180000007fc1ff9 0xf0c0000003fe0ffc

def z1264 : W := mkw 0x3a7f4defb8000000 0x1d3fa6f7dc000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z1265 : W := mkw 0xbf7ffdffff629e50 0xdfbffeffffb14f28 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1266 : W := mkw 0x082f0ca7a8000000 0x04178653d4000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1267 : W := mkw 0x0e7df57ff0000000 0x073efabff8000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1268 : W := mkw 0x0400265a65869698 0x8200132d32c34b4c 0xa280007e61801f99 0xd140003f30c00fcc

def z1269 : W := mkw 0x3e7ffdfffd009698 0x9f3ffefffe804b4c 0xafffffffff801f99 0xd7ffffffffc00fcc

def z1270 : W := mkw 0xbf7ffdffff681bea 0x5fbffeffffb40df5 0xfffffffffff81fff 0xfffffffffffc0fff

def z1271 : W := mkw 0x557efdda62716000 0x2abf7eed3138b000 0x0e7ffffe60786000 0x073fffff303c3000

def z1272 : W := mkw 0x3e53fdfff8000000 0x1f29fefffc000000 0x0e70fffff8000000 0x07387ffffc000000

def z1273 : W := mkw 0x0450b05840000000 0x0228582c20000000 0x0c70fe7000000000 0x06387f3800000000

def z1274 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0xce7ffffff9f803e0 0x673ffffffcfc01f0

def z1275 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x0e1f1f8ff8380000 0x070f8fc7fc1c0000

def z1276 : W := mkw 0x0c55b45ee0000000 0x062ada2f70000000 0x0e77fe7e60000000 0x073bff3f30000000

def z1277 : W := mkw 0x00000200009c2122 0x00000100004e1091 0x5100000001fc6066 0x2880000000fe3033

def z1278 : W := mkw 0x0028430007c7d698 0x8014218003e3eb4c 0xade8e18007c7ff99 0xd6f470c003e3ffcc

def z1279 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x7468e1f1fe47fc7e 0xba3470f8ff23fe3f

def z1280 : W := mkw 0x0450b45a65001200 0x02285a2d32800900 0x8e70fe7e61800380 0x47387f3f30c001c0

def z1281 : W := mkw 0x3efefdfb7a41cc54 0x1f7f7efdbd20e62a 0x3460fff07e07fc1e 0x9a307ff83f03fe0f

def z1282 : W := mkw 0x00000602209c21aa 0x00000301104e10d5 0xf380000e61fc63ff 0x79c0000730fe31ff

def z1283 : W := mkw 0xbbaf49a59a694964 0x5dd7a4d2cd34a4b2 0x500f018198786066 0x280780c0cc3c3033

def z1284 : W := mkw 0x02822e927894a49e 0x014117493c4a524f 0x34001f807804601e 0x1a000fc03c02300f

def z1285 : W := mkw 0xbffffdfffa694964 0x5ffffefffd34a4b2 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z1286 : W := mkw 0x517cd30007f76000 0x28be698003fbb000 0x0060e0000607e000 0x003070000303f000

def z1287 : W := mkw 0x107fdd86a8000000 0x083feec354000000 0x0c7fff8e00000000 0x063fffc700000000

def z1288 : W := mkw 0x897d416d87695b60 0x44bea0b6c3b4adb0 0xcbffe07f87fb9fe1 0xe5fff03fc3fdcff0

def z1289 : W := mkw 0xbb7d416d97681b60 0x5dbea0b6cbb40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1290 : W := mkw 0x3c579ccead021200 0x9e2bce6756810900 0x00171e0e00000000 0x000b8f0700000000

def z1291 : W := mkw 0x00530ccead001200 0x0029866756800900 0x8fff1fffff801f81 0xc7ff8fffffc00fc0

def z1292 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x0000000001f86000 0x0000000000fc3000

def z1293 : W := mkw 0x017c006907601a40 0x00be003483b00d20 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1294 : W := mkw 0x0401245ee80897ba 0x8200922f74044bdd 0xa280007e60001f99 0xd140003f30000fcc

def z1295 : W := mkw 0x02816114d009c534 0x0140b08a6804e29a 0xff9fe18ff9ffe3ff 0x7fcff0c7fcfff1ff

def z1296 : W := mkw 0x028063105587d69c 0x814031882ac3eb4e 0xb580e1807f87ff9f 0xdac070c03fc3ffcf

def z1297 : W := mkw 0x0278f13150000000 0x013c7898a8000000 0x0e78fff1f8000000 0x073c7ff8fc000000

def z1298 : W := mkw 0xbffffdffff69df74 0x5ffffeffffb4efba 0xcffffffffffb9fe1 0xe7fffffffffdcff0

def z1299 : W := mkw 0xd97fd9ed87797b60 0x6cbfecf6c3bcbdb0 0xcfffffff87f87fe1 0xe7ffffffc3fc3ff0

def z1300 : W := mkw 0x06f8f37957c7dedc 0x837c79bcabe3ef6e 0xf1e0e07007c7ffff 0xf8f0703803e3ffff

def z1301 : W := mkw 0x0100020007e60000 0x0080010003f30000 0x0100000007ff8000 0x0080000003ffc000

def z1302 : W := mkw 0xbf7fbcffff681b60 0x5fbfde7fffb40db0 0xcbff1e7ffff81fe1 0xe5ff8f3ffffc0ff0

def z1303 : W := mkw 0x3e7ffdfffd029698 0x9f3ffefffe814b4c 0xaefffffffe039f99 0xd77fffffff01cfcc

def z1304 : W := mkw 0x022a6db378000000 0x011536d9bc000000 0x0e68fff1f8000000 0x07347ff8fc000000

def z1305 : W := mkw 0x3c7f9ccea8000000 0x1e3fce6754000000 0x087f1e0e00000000 0x043f8f0700000000

def z1306 : W := mkw 0x0002088000000000 0x0001044000000000 0x00171e0000000000 0x000b8f0000000000

def z1307 : W := mkw 0x0450b25845869698 0x8228592c22c34b4c 0xabf0e07e07879f99 0xd5f8703f03c3cfcc

def z1308 : W := mkw 0x897d416d87681b60 0x44bea0b6c3b40db0 0xcfffe1ff87f81fe1 0xe7fff0ffc3fc0ff0

def z1309 : W := mkw 0x00020a800894208a 0x00010540044a1045 0x300001801804601e 0x180000c00c02300f

def z1310 : W := mkw 0x89fd026d87efdffc 0xc4fe8136c3f7effe 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z1311 : W := mkw 0x3e7ffdfff8014000 0x1f3ffefffc00a000 0x0e7ffffff807e000 0x073ffffffc03f000

def z1312 : W := mkw 0x02a8633152c7ccdc 0x81543198a963e66e 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1313 : W := mkw 0x147efdda60009698 0x8a3f7eed30004b4c 0xaefffffe60001f99 0xd77fffff30000fcc

def z1314 : W := mkw 0x32024d8238000000 0x190126c11c000000 0x04001f8078000000 0x02000fc03c000000

def z1315 : W := mkw 0x8bd5615cd529d734 0x45eab0ae6a94eb9a 0xb417e18e79bfe39e 0x5a0bf0c73cdff1cf

def z1316 : W := mkw 0xd97edbe907f77a40 0x6cbf6df483fbbd20 0x4ffffff187fffc61 0xa7fffff8c3fffe30

def z1317 : W := mkw 0x4180020007f7e414 0x20c0010003fbf20a 0x3100000007ffe01e 0x1880000003fff00f

def z1318 : W := mkw 0x0600f51270000000 0x03007a8938000000 0x0400ff8078000000 0x02007fc03c000000

def z1319 : W := mkw 0x8100020005ae13a8 0xc080010002d709d4 0x8000000001b80380 0x4000000000dc01c0

def z1320 : W := mkw 0x00020a80009c21aa 0x00010540004e10d5 0xf18f018001fc63ff 0x78c780c000fe31ff

def z1321 : W := mkw 0x892d006d87681b60 0x44968036c3b40db0 0xc38f007f87f81fe1 0xe1c7803fc3fc0ff0

def z1322 : W := mkw 0x12fef9905001c414 0x097f7cc82800e20a 0x3c7fff807807e01e 0x1e3fffc03c03f00f

def z1323 : W := mkw 0x047cb45a60000000 0x023e5a2d30000000 0x0e7ffe7e60000000 0x073fff3f30000000

def z1324 : W := mkw 0x8c01245ee00897b8 0xc600922f70044bdc 0xa280007e60001f99 0xd140003f30000fcc

def z1325 : W := mkw 0x087d026d85869698 0x843e8136c2c34b4c 0xabff007f87879f99 0xd5ff803fc3c3cfcc

def z1326 : W := mkw 0x00020c8228000000 0x0001064114000000 0x00001e0000000000 0x00000f0000000000

def z1327 : W := mkw 0x512c430007f76000 0x2896218003fbb000 0x0100000007ffe000 0x0080000003fff000

def z1328 : W := mkw 0x3c57bcdee8009698 0x9e2bde6f74004b4c 0xa2971e7e60001f99 0xd14b8f3f30000fcc

def z1329 : W := mkw 0x06d0b47b70008c54 0x03685a3db800462a 0x7ef0fe7ff8001c7f 0xbf787f3ffc000e3f

def z1330 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xfb88000181fc63ff 0x7dc40000c0fe31ff

def z1331 : W := mkw 0x1afff9fdd241cc54 0x0d7ffcfee920e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1332 : W := mkw 0x3efef9f95241cc54 0x1f7f7cfca920e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z1333 : W := mkw 0x0450944a20000000 0x02284a2510000000 0x0a701e7e00000000 0x05380f3f00000000

def z1334 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xd000000001f863e6 0x6800000000fc31f3

def z1335 : W := mkw 0x02f8f1315241cc54 0x017c7898a920e62a 0x7ff8fff1fe47fc7f 0xbffc7ff8ff23fe3f

def z1336 : W := mkw 0x3e03fdfff8000000 0x1f01fefffc000000 0x0e1ffffff8000000 0x070ffffffc000000

def z1337 : W := mkw 0x00030c86a800008a 0x0001864354000045 0x3e1f1f8ff800001e 0x1f0f8fc7fc00000f

def z1338 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0ff0fe7e66001c01 0x87f87f3f33000e00

def z1339 : W := mkw 0x0050904800000000 0x0028482400000000 0x0e70fe7e00000000 0x07387f3f00000000

def z1340 : W := mkw 0x88030cefa8081b60 0x44018677d4040db0 0xce9f1ffff8001fe1 0xe74f8ffffc000ff0

def z1341 : W := mkw 0x0aff6dfffa41cc54 0x057fb6fffd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1342 : W := mkw 0x00030c86a8080120 0x0001864354040090 0x8e1f1f8ff9b80380 0x470f8fc7fcdc01c0

def z1343 : W := mkw 0x3e2ffdb7f8000000 0x1f17fedbfc000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z1344 : W := mkw 0x8bfd637dd7efdffc 0xc5feb1beebf7effe 0xffffe1ffffffffff 0xfffff0ffffffffff

def z1345 : W := mkw 0xbc579ccea8081320 0x5e2bce6754040990 0x80171e0e00000380 0x400b8f07000001c0

def z1346 : W := mkw 0x8901006d87681b60 0x44808036c3b40db0 0xcb9f007f87f81fe1 0xe5cf803fc3fc0ff0

def z1347 : W := mkw 0x00000200058e97b8 0x8000010002c74bdc 0xe180000007ff9ff9 0xf0c0000003ffcffc

def z1348 : W := mkw 0x412a4b8007f76000 0x209525c003fbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1349 : W := mkw 0x0000221045869698 0x8000110822c34b4c 0xa1e0e07007879f99 0xd0f0703803c3cfcc

def z1350 : W := mkw 0x1056d98000000000 0x082b6cc000000000 0x0417ff8000000000 0x020bffc000000000

def z1351 : W := mkw 0x3602ff927896a49a 0x9b017fc93c4b524d 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1352 : W := mkw 0x00032894c818a532 0x0001944a640c5299 0x7fefe1f1fe7ffc7f 0xbff7f0f8ff3ffe3f

def z1353 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x3e7ffffffe07fc1e 0x9f3fffffff03fe0f

def z1354 : W := mkw 0xbf7ffdfff8280120 0x5fbffefffc140090 0x0e7ffffff8380000 0x073ffffffc1c0000

def z1355 : W := mkw 0x2ed1b47ff8008c54 0x1768da3ffc00462a 0x7ff0fe7ffe079c7f 0xbff87f3fff03ce3f

def z1356 : W := mkw 0x897f0cefaf783b62 0x44bf8677d7bc1db1 0xdfff1ffffff87fe7 0xefff8ffffffc3ff3

def z1357 : W := mkw 0x3efffdfff801c414 0x1f7ffefffc00e20a 0x0e7ffffff8038000 0x073ffffffc01c000

def z1358 : W := mkw 0x0000020007c74000 0x0000010003e3a000 0x0100000007c7e000 0x0080000003e3f000

def z1359 : W := mkw 0x517edbc807f76000 0x28bf6de403fbb000 0x0f7ffffe07ffe000 0x07bfffff03fff000

def z1360 : W := mkw 0x3e7df57ff8000000 0x1f3efabffc000000 0x0e70fe7ff8000000 0x07387f3ffc000000

def z1361 : W := mkw 0x8955006d87681b60 0x44aa8036c3b40db0 0xc397007f87f81fe1 0xe1cb803fc3fc0ff0

def z1362 : W := mkw 0x0450b45a60008410 0x02285a2d30004208 0x2ef0fe7e60001c19 0x97787f3f30000e0c

def z1363 : W := mkw 0x80000200058e9ff8 0xc000010002c74ffc 0xe180000007879ff9 0xf0c0000003c3cffc

def z1364 : W := mkw 0x117ed98007614000 0x08bf6cc003b0a000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1365 : W := mkw 0x0000020005962000 0x0000010002cb1000 0x0100000007ffe000 0x0080000003fff000

def z1366 : W := mkw 0xbd579ccead201200 0x5eabce6756900900 0x00171e0e00000000 0x000b8f0700000000

def z1367 : W := mkw 0x517cd30007f76000 0x28be698003fbb000 0x0d68e18007ffe000 0x06b470c003fff000

def z1368 : W := mkw 0xbe7ffdfff8001a40 0x5f3ffefffc000d20 0x0e7ffffff8001c00 0x873ffffffc000e00

def z1369 : W := mkw 0x3efffdffff41de54 0x1f7ffeffffa0ef2a 0xffffffffffc7ffff 0xffffffffffe3ffff

def z1370 : W := mkw 0x3602fd9278014000 0x1b017ec93c00a000 0x0400ff807807e000 0x02007fc03c03f000

def z1371 : W := mkw 0xff7ffdffff635a40 0x7fbffeffffb1ad20 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1372 : W := mkw 0x187fddefa8000000 0x0c3feef7d4000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1373 : W := mkw 0xc100020007fffff8 0xe080010003fffffc 0xe180000007fffff9 0xf0c0000003fffffc

def z1374 : W := mkw 0x0450b45a65021200 0x82285a2d32810900 0x0e70fe7e60000000 0x07387f3f30000000

def z1375 : W := mkw 0x185798cc80000000 0x0c2bcc6640000000 0x00171e0e00000000 0x000b8f0700000000

def z1376 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x5d7fff819fffe066 0x2ebfffc0cffff033

def z1377 : W := mkw 0x3c5698c800000000 0x1e2b4c6400000000 0x00171e0000000000 0x000b8f0000000000

def z1378 : W := mkw 0x3e57fddef8000000 0x1f2bfeef7c000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z1379 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf080000001b803ff 0x7840000000dc01ff

def z1380 : W := mkw 0x3aac61315241cc54 0x1d563098a920e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1381 : W := mkw 0x2e51b47ff8000000 0x1728da3ffc000000 0x02101e7ff8000000 0x01080f3ffc000000

def z1382 : W := mkw 0xbd579ccea8280120 0x5eabce6754140090 0x00171e0e00380000 0x000b8f07001c0000

def z1383 : W := mkw 0x00000200059e21aa 0x0000010002cf10d5 0xf180000007ffe3ff 0x78c0000003fff1ff

def z1384 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xfb90000e01fc63ff 0x7dc8000700fe31ff

def z1385 : W := mkw 0x3652fdda7d029610 0x9b297eed3e814b08 0x0460fff07e039c00 0x82307ff83f01ce00

def z1386 : W := mkw 0x3e7fddefb8000000 0x1f3feef7dc000000 0x0a7f1fff98000000 0x053f8fffcc000000

def z1387 : W := mkw 0x4100020007f76840 0x2080010003fbb420 0x4180000007fffc61 0xa0c0000003fffe30

def z1388 : W := mkw 0xbd7f9cefaf681b60 0x5ebfce77d7b40db0 0xcfff1ffffff81fe1 0xe7ff8ffffffc0ff0

def z1389 : W := mkw 0x3f7ffdffff601200 0x1fbffeffffb00900 0x8ffffffffff81f81 0xc7fffffffffc0fc0

def z1390 : W := mkw 0xbf7ffdffff689ff8 0xdfbffeffffb44ffc 0xeffffffffff81ff9 0xf7fffffffffc0ffc

def z1391 : W := mkw 0x08570ccea8000000 0x042b866754000000 0x00171e0e00000000 0x000b8f0700000000

def z1392 : W := mkw 0x34039c86a8000000 0x1a01ce4354000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1393 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0a771e7e00000000 0x053b8f3f00000000

def z1394 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0660fffff8000000 0x03307ffffc000000

def z1395 : W := mkw 0x0400265a60869698 0x8200132d30434b4c 0xa280007e60079f99 0xd140003f3003cfcc

def z1396 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0x4e7ffffffe781c60 0xa73fffffff3c0e30

def z1397 : W := mkw 0x53ac61315261cc54 0x29d63098a930e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1398 : W := mkw 0x087d006d82480960 0x043e8036c12404b0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1399 : W := mkw 0x3a7ed9a110000000 0x1d3f6cd088000000 0x0c7fff8000000000 0x063fffc000000000

def z1400 : W := mkw 0x0400265a609cb7ba 0x8200132d304e5bdd 0xf380007e61fc7fff 0xf9c0003f30fe3fff

def z1401 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x8ff0fe7e61800381 0x47f87f3f30c001c0

def z1402 : W := mkw 0x3e7cf57b70000000 0x1f3e7abdb8000000 0x0460fe7060000000 0x02307f3830000000

def z1403 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xdbff01ff9ff87fe7 0xedff80ffcffc3ff3

def z1404 : W := mkw 0x107fdd86a80801aa 0x083feec3540400d5 0xfeffff8ff80003ff 0x7f7fffc7fc0001ff

def z1405 : W := mkw 0x2650b65a7d869698 0x93285b2d3ec34b4c 0xaff0fe7e7f879f99 0xd7f87f3f3fc3cfcc

def z1406 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0x8a7f007f87b81f80 0xc53f803fc3dc0fc0

def z1407 : W := mkw 0x02826d927801c414 0x014136c93c00e20a 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1408 : W := mkw 0x897c026907fc3bea 0x44be013483fe1df5 0xf1e0007007fc7fff 0xf8f0003803fe3fff

def z1409 : W := mkw 0x0000040220000000 0x0000020110000000 0x0e181f8ff8000000 0x070c0fc7fc000000

def z1410 : W := mkw 0x0028430002dd61aa 0x00142180016eb0d5 0xfde8e18007ffe3ff 0x7ef470c003fff1ff

def z1411 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc29f007f81f81fe1 0xe14f803fc0fc0ff0

def z1412 : W := mkw 0x3efffdfffa41dedc 0x9f7ffefffd20ef6e 0xfffffffffe47ffff 0xffffffffff23ffff

def z1413 : W := mkw 0x107ed9a102400840 0x083f6cd081200420 0x4ffffff186401c61 0xa7fffff8c3200e30

def z1414 : W := mkw 0x497d026d87f76000 0x24be8136c3fbb000 0x0b7f007f87ffe000 0x05bf803fc3fff000

def z1415 : W := mkw 0x102e498000000000 0x081724c000000000 0x0c1f1f8000000000 0x060f8fc000000000

def z1416 : W := mkw 0x512e4b8007f7f698 0xa89725c003fbfb4c 0xa18f018007ffff99 0xd0c780c003ffffcc

def z1417 : W := mkw 0x117edb8007e60000 0x08bf6dc003f30000 0x0d7fff8007ff8000 0x06bfffc003ffc000

def z1418 : W := mkw 0x3c579ccead001200 0x1e2bce6756800900 0x80171e0e01800380 0x400b8f0700c001c0

def z1419 : W := mkw 0x36fefdb37a41cc54 0x1b7f7ed9bd20e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z1420 : W := mkw 0x4128430007ff61aa 0x2094218003ffb0d5 0xffe8e181ffffe3ff 0x7ff470c0fffff1ff

def z1421 : W := mkw 0x362afd927a414000 0x1b157ec93d20a000 0x0d68ff807e47e000 0x06b47fc03f23f000

def z1422 : W := mkw 0x3682fd927801c414 0x1b417ec93c00e20a 0x0400ff8078038000 0x02007fc03c01c000

def z1423 : W := mkw 0x517cd30007f76000 0x28be698003fbb000 0x097fe00007ffe000 0x04bff00003fff000

def z1424 : W := mkw 0xbffffdffff695b64 0x5ffffeffffb4adb2 0xdffffffffff87fe7 0xeffffffffffc3ff3

def z1425 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x7efffffff800007f 0x3f7ffffffc00003f

def z1426 : W := mkw 0x107e988000000000 0x083f4c4000000000 0x087f1e0000000000 0x043f8f0000000000

def z1427 : W := mkw 0x0050904805001200 0x0028482402800900 0x8ff0fe7e07801f81 0xc7f87f3f03c00fc0

def z1428 : W := mkw 0x8901066faffc3bea 0x44808337d7fe1df5 0xf380007ffffc7fff 0xf9c0003ffffe3fff

def z1429 : W := mkw 0x892d022587ee9ff8 0xc4968112c3f74ffc 0xe18f000187ff9ff9 0xf0c78000c3ffcffc

def z1430 : W := mkw 0x107edb8005962000 0x083f6dc002cb1000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1431 : W := mkw 0x00030c86a8080120 0x0001864354040090 0xce9f1f8ff80003e1 0x674f8fc7fc0001f0

def z1432 : W := mkw 0x1002dd8228000000 0x08016ec114000000 0x0400ff8078000000 0x02007fc03c000000

def z1433 : W := mkw 0x3e7efdfb78000000 0x1f3f7efdbc000000 0x0e70fffe78000000 0x07387fff3c000000

def z1434 : W := mkw 0x3e7ffdfff8080120 0x1f3ffefffc040090 0xcefffffff80003e1 0x677ffffffc0001f0

def z1435 : W := mkw 0x8ffcf1795763de54 0xc7fe78bcabb1ef2a 0x0060e07006039c00 0x803070380301ce00

def z1436 : W := mkw 0x51060a8005b62000 0x2883054002db1000 0x0007000001b80000 0x0003800000dc0000

def z1437 : W := mkw 0x3652fdda7d001200 0x1b297eed3e800900 0x8ff0fffe7f801f81 0xc7f87fff3fc00fc0

def z1438 : W := mkw 0x8bac61315261cc54 0x45d63098a930e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1439 : W := mkw 0x0000020005841288 0x0000010002c20944 0xa180000007841f99 0xd0c0000003c20fcc

def z1440 : W := mkw 0x3602fd9278008410 0x1b017ec93c004208 0x2400ff8078078018 0x12007fc03c03c00c

def z1441 : W := mkw 0x3e7ffdfffd081320 0x1f3ffefffe840990 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1442 : W := mkw 0x00000200009ea5ba 0x80000100004f52dd 0xf180000001ffe3ff 0x78c0000000fff1ff

def z1443 : W := mkw 0x06a8677b77c7dedc 0x835433bdbbe3ef6e 0xffe8e1ffffc7ffff 0xfff470ffffe3ffff

def z1444 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0277fe7ff8000000 0x013bff3ffc000000

def z1445 : W := mkw 0x3602dd8238000000 0x1b016ec11c000000 0x00001f8018000000 0x00000fc00c000000

def z1446 : W := mkw 0x00029a8000962000 0x00014d40004b1000 0x0d1fff8001ffe000 0x068fffc000fff000

def z1447 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xc180000001f803e1 0x60c0000000fc01f0

def z1448 : W := mkw 0x0080020005869edc 0x8040010002c34f6e 0xf180000007879fff 0xf8c0000003c3cfff

def z1449 : W := mkw 0x517ed98007634000 0x28bf6cc003b1a000 0x0d7fff800647e000 0x06bfffc00323f000

def z1450 : W := mkw 0x00000200008c01a8 0x00000100004600d4 0xe180000001fc03f9 0x70c0000000fe01fc

def z1451 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x016fe18007ffe000 0x00b7f0c003fff000

def z1452 : W := mkw 0x3c579ccea8001288 0x9e2bce6754000944 0x80171e0e00000380 0x400b8f07000001c0

def z1453 : W := mkw 0x8d7cb47b67601a40 0x46be5a3db3b00d20 0x0e70fe7e66001c00 0x87387f3f33000e00

def z1454 : W := mkw 0x34569c8228000000 0x1a2b4e4114000000 0x00171e0000000000 0x000b8f0000000000

def z1455 : W := mkw 0x0450b65a65861200 0x02285b2d32c30900 0x8ff0fe7e67879f81 0xc7f87f3f33c3cfc0

def z1456 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0d77fe0007bf8000 0x06bbff0003dfc000

def z1457 : W := mkw 0xbb7f4defbf681b60 0x5dbfa6f7dfb40db0 0xcfff1ffffff81fe1 0xe7ff8ffffffc0ff0

def z1458 : W := mkw 0x0000020000868498 0x800001000043424c 0x2180000006079c19 0x90c000000303ce0c

def z1459 : W := mkw 0x417c920007f76000 0x20be490003fbb000 0x0d7ffe0007ffe000 0x06bfff0003fff000

def z1460 : W := mkw 0x117ed98002600000 0x08bf6cc001300000 0x0c7fff8000780000 0x063fffc0003c0000

def z1461 : W := mkw 0x008002000095e49e 0x00400100004af24f 0x300000000007e01e 0x180000000003f00f

def z1462 : W := mkw 0x8bfd416d97695b64 0x45fea0b6cbb4adb2 0xffff01fffffc7fff 0xffff80fffffe3fff

def z1463 : W := mkw 0x02036d96f8000000 0x0101b6cb7c000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z1464 : W := mkw 0x3e7ffdfffd029610 0x9f3ffefffe814b08 0x2ffffffffe079c19 0x97ffffffff03ce0c

def z1465 : W := mkw 0x7b7edba117f76000 0x3dbf6dd08bfbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1466 : W := mkw 0x4100020002f76000 0x20800100017bb000 0x00000000007fe000 0x00000000003ff000

def z1467 : W := mkw 0x0402be926896a49a 0x82015f49344b524d 0x2400fe0060078018 0x12007f003003c00c

def z1468 : W := mkw 0x02a8432112dd69ee 0x01542190896eb4f7 0xf188018199fc63ff 0x78c400c0ccfe31ff

def z1469 : W := mkw 0x8955006d85281b60 0x44aa8036c2940db0 0xcb9f007f81f81fe1 0xe5cf803fc0fc0ff0

def z1470 : W := mkw 0x3e2ffdfff8000000 0x1f17fefffc000000 0x060ffffff8000000 0x0307fffffc000000

def z1471 : W := mkw 0xd97dd36d87ff7b60 0x6cbee9b6c3ffbdb0 0xcbffe07f87ffffe1 0xe5fff03fc3fffff0

def z1472 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0f70fe7e66078000 0x07b87f3f3303c000

def z1473 : W := mkw 0x3682ff927895e49e 0x1b417fc93c4af24f 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1474 : W := mkw 0x53fef9b15763cc54 0x29ff7cd8abb1e62a 0x0e7ffff1fe039c00 0x873ffff8ff01ce00

def z1475 : W := mkw 0x0228633155869698 0x81143198aac34b4c 0xafe8e1f1ff879f99 0xd7f470f8ffc3cfcc

def z1476 : W := mkw 0x0050225845869698 0x8028112c22c34b4c 0xaff0e07e67879f99 0xd7f8703f33c3cfcc

def z1477 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0xcefffffffe001fe1 0xe77fffffff000ff0

def z1478 : W := mkw 0x3a7fd9ed98000000 0x1d3fecf6cc000000 0x0e7fffff98000000 0x073fffffcc000000

def z1479 : W := mkw 0x7d579ccea8302000 0x3eabce6754181000 0x00171e0e00380000 0x000b8f07001c0000

def z1480 : W := mkw 0x3a2f4ba5989c21aa 0x1d17a5d2cc4e10d5 0xf18f018199fc63ff 0x78c780c0ccfe31ff

def z1481 : W := mkw 0x3c57bcdeed029610 0x9e2bde6f76814b08 0x0077fe7e06039c00 0x803bff3f0301ce00

def z1482 : W := mkw 0x0400265a60849698 0x8200132d30424b4c 0xa380007e61841f99 0xd1c0003f30c20fcc

def z1483 : W := mkw 0x3e7df57ff0000000 0x1f3efabff8000000 0x0e7ffe7fe0000000 0x073fff3ff0000000

def z1484 : W := mkw 0x517edb800ff76002 0x28bf6dc007fbb001 0x1d7fff801fffe006 0x0ebfffc00ffff003

def z1485 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x0f7ffffffe47fc00 0x87bfffffff23fe00

def z1486 : W := mkw 0x5156db8007f76000 0x28ab6dc003fbb000 0x0517ff8007ffe000 0x028bffc003fff000

def z1487 : W := mkw 0x0680f5127001c414 0x03407a893800e20a 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1488 : W := mkw 0x0050024805861288 0x8028012402c30944 0x8010000e01800380 0x4008000700c001c0

def z1489 : W := mkw 0x3efffdfffa49cdfe 0x1f7ffefffd24e6ff 0xfffffffffe47ffff 0xffffffffff23ffff

def z1490 : W := mkw 0x0453bcdee80897ba 0x8229de6f74044bdd 0xfefffffff8001fff 0xff7ffffffc000fff

def z1491 : W := mkw 0x8bff6dffff69df74 0x45ffb6ffffb4efba 0xffffffffffffffff 0xffffffffffffffff

def z1492 : W := mkw 0x0650f55a70000000 0x03287aad38000000 0x0e70fffe78000000 0x07387fff3c000000

def z1493 : W := mkw 0x0002088000000000 0x0001044000000000 0x04001f8000000000 0x02000fc000000000

def z1494 : W := mkw 0x00030c86a8080120 0x0001864354040090 0x4e1f1f8ff8780060 0x270f8fc7fc3c0030

def z1495 : W := mkw 0x4080020002d7ec54 0x20400100016bf62a 0x718000000647fc7f 0xb8c000000323fe3f

def z1496 : W := mkw 0x5154920005b62000 0x28aa490002db1000 0x0000000001b80000 0x0000000000dc0000

def z1497 : W := mkw 0xbf7ffdfffa782962 0x5fbffefffd3c14b1 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z1498 : W := mkw 0x3e7cf57b70000000 0x1f3e7abdb8000000 0x0070fe7e00000000 0x00387f3f00000000

def z1499 : W := mkw 0x00010204889c21aa 0x00008102444e10d5 0xf180000199fc63ff 0x78c00000ccfe31ff

def z1500 : W := mkw 0x0050024805861200 0x0028012402c30900 0x8bf0007e07879f81 0xc5f8003f03c3cfc0

def z1501 : W := mkw 0x0100020007f42000 0x0080010003fa1000 0x0100000007fc6000 0x0080000003fe3000

def z1502 : W := mkw 0xbf7ffdfffd281320 0x5fbffefffe940990 0x8fffffffffb81f81 0xc7ffffffffdc0fc0

def z1503 : W := mkw 0x007c900000000000 0x003e480000000000 0x0c7ffe0000000000 0x063fff0000000000

def z1504 : W := mkw 0x3e83fdfff801cc54 0x1f41fefffc00e62a 0x7680fffff807fc7f 0xbb407ffffc03fe3f

def z1505 : W := mkw 0x0228613150008410 0x01143098a8004208 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1506 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0xff9f1f8ff84463ff 0x7fcf8fc7fc2231ff

def z1507 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x097ffe0007fb8000 0x04bfff0003fdc000

def z1508 : W := mkw 0x897d026d87ee1be8 0xc4be8136c3f70df4 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1509 : W := mkw 0x43a8633157f7ec54 0x21d43198abfbf62a 0x0160e07007fffc00 0x80b0703803fffe00

def z1510 : W := mkw 0x0400245a60009698 0x8200122d30004b4c 0xae901e7e60001f99 0xd7480f3f30000fcc

def z1511 : W := mkw 0x0001002580080960 0x00008012c00404b0 0xcb9f007f81f81fe1 0xe5cf803fc0fc0ff0

def z1512 : W := mkw 0x017c900007600000 0x00be480003b00000 0x0d7ffe0007f80000 0x06bfff0003fc0000

def z1513 : W := mkw 0x0050020005869698 0x8028010002c34b4c 0xa9f0000007879f99 0xd4f8000003c3cfcc

def z1514 : W := mkw 0x897c006907601a40 0x44be003483b00d20 0x8bff007e07f81f81 0xc5ff803f03fc0fc0

def z1515 : W := mkw 0x0450b45a60000000 0x02285a2d30000000 0x0410fe0e60000000 0x02087f0730000000

def z1516 : W := mkw 0x512edb8002f76000 0x28976dc0017bb000 0x0d1fff8001ffe000 0x068fffc000fff000

def z1517 : W := mkw 0x0400265a60849698 0x8200132d30424b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1518 : W := mkw 0x04032cdee8009698 0x8201966f74004b4c 0xae9f1ffff8001f99 0xd74f8ffffc000fcc

def z1519 : W := mkw 0x362afd9278000000 0x1b157ec93c000000 0x0c68ff8078000000 0x06347fc03c000000

def z1520 : W := mkw 0x0000221045869698 0x8000110822c34b4c 0xa580e00067879f99 0xd2c0700033c3cfcc

def z1521 : W := mkw 0x43fc633157f7ec54 0x21fe3198abfbf62a 0x7fffe1f1fffffc7f 0xbffff0f8fffffe3f

def z1522 : W := mkw 0xbf7ffdfffa600840 0x5fbffefffd300420 0x0e7ffffff8000000 0x073ffffffc000000

def z1523 : W := mkw 0x0001004c80081320 0x0000802640040990 0xcb9f007f81f81fe1 0xe5cf803fc0fc0ff0

def z1524 : W := mkw 0x1003dd86a8000000 0x0801eec354000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z1525 : W := mkw 0x367ef99050000000 0x1b3f7cc828000000 0x0c7fff8000000000 0x063fffc000000000

def z1526 : W := mkw 0x53fedb8017f76004 0x29ff6dc00bfbb002 0x1d7fff801fffe006 0x0ebfffc00ffff003

def z1527 : W := mkw 0x997fd9a582680960 0x4cbfecd2c13404b0 0x4c7fff8180780060 0x263fffc0c03c0030

def z1528 : W := mkw 0x02a8633152ddedfe 0x01543198a96ef6ff 0xf1e0e07007ffffff 0xf8f0703803ffffff

def z1529 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0ffffffffe001c01 0x87ffffffff000e00

def z1530 : W := mkw 0x0c7d946fa0000000 0x063eca37d0000000 0x0a7f1e7f80000000 0x053f8f3fc0000000

def z1531 : W := mkw 0x2a030ca7b8000000 0x15018653dc000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1532 : W := mkw 0x02286331509c21aa 0x01143198a84e10d5 0xffe8e1f1f9fc63ff 0x7ff470f8fcfe31ff

def z1533 : W := mkw 0x7ffffdffff63cc54 0x3ffffeffffb1e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1534 : W := mkw 0x517edba107f76840 0x28bf6dd083fbb420 0x4d7fff8187ffe060 0x26bfffc0c3fff030

def z1535 : W := mkw 0x3c579ccea80801aa 0x1e2bce67540400d5 0x80171e0e00000380 0x400b8f07000001c0

def z1536 : W := mkw 0x1002d98000014000 0x08016cc00000a000 0x0400ff800007e000 0x02007fc00003f000

def z1537 : W := mkw 0x02a8633157dffffe 0x81543198abefffff 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z1538 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0f7ffffff9f80000 0x07bffffffcfc0000

def z1539 : W := mkw 0x107ed98002414000 0x083f6cc00120a000 0x0c7fff8000406000 0x063fffc000203000

def z1540 : W := mkw 0x0450924805869698 0x8228492402c34b4c 0xa180000007879f99 0xd0c0000003c3cfcc

def z1541 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa2f0fe7e67839f99 0xd1787f3f33c1cfcc

def z1542 : W := mkw 0x897d026d87febffa 0xc4be8136c3ff5ffd 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z1543 : W := mkw 0x3603fd96f8000000 0x1b01fecb7c000000 0x0600ff8ff8000000 0x03007fc7fc000000

def z1544 : W := mkw 0x0078d10000000000 0x003c688000000000 0x0c78ff8000000000 0x063c7fc000000000

def z1545 : W := mkw 0x0028203142408c50 0x00141018a1204628 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1546 : W := mkw 0x3202d98018000000 0x19016cc00c000000 0x0400ff8018000000 0x02007fc00c000000

def z1547 : W := mkw 0x3603fd96f80801aa 0x1b01fecb7c0400d5 0xf680ff8ff80003ff 0x7b407fc7fc0001ff

def z1548 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x8f9f1f8ff9800381 0x47cf8fc7fcc001c0

def z1549 : W := mkw 0x0554b65a65a69698 0x82aa5b2d32d34b4c 0xaff7fe7e67bf9f99 0xd7fbff3f33dfcfcc

def z1550 : W := mkw 0x3a2f49a598000000 0x1d17a4d2cc000000 0x0c1f1f8198000000 0x060f8fc0cc000000

def z1551 : W := mkw 0x5156988000302000 0x28ab4c4000181000 0x00171e0000380000 0x000b8f00001c0000

def z1552 : W := mkw 0x117ed98005200000 0x08bf6cc002900000 0x0c7fff8001b80000 0x063fffc000dc0000

def z1553 : W := mkw 0x3e7ffdb7f8000000 0x1f3ffedbfc000000 0x0c7fff81f8000000 0x063fffc0fc000000

def z1554 : W := mkw 0x3e7ffdfffa400840 0x1f3ffefffd200420 0x7ffffffffe447c7f 0xbfffffffff223e3f

def z1555 : W := mkw 0x000006022894208a 0x00000301144a1045 0x300000007804601e 0x180000003c02300f

def z1556 : W := mkw 0x0000020000860088 0x8000010000430044 0x0000000000000000 0x0000000000000000

def z1557 : W := mkw 0x8100020002fc29ea 0x40800100017e14f5 0xf180000001fc63ff 0x78c0000000fe31ff

def z1558 : W := mkw 0x7b2f4ba59ff76000 0x3d97a5d2cffbb000 0x010f01819fffe000 0x008780c0cffff000

def z1559 : W := mkw 0x12fef9b15241cc54 0x097f7cd8a920e62a 0x0c7ffff006039c00 0x863ffff80301ce00

def z1560 : W := mkw 0x0000020000860000 0x0000010000430000 0x0000000000078000 0x000000000003c000

def z1561 : W := mkw 0x0400b61260868498 0x82005b093043424c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1562 : W := mkw 0x5156db8005b76000 0x28ab6dc002dbb000 0x0d77ff8007bfe000 0x06bbffc003dff000

def z1563 : W := mkw 0x2c030ccea8000000 0x1601866754000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1564 : W := mkw 0x0050940220000000 0x00284a0110000000 0x0e70fe0e60000000 0x07387f0730000000

def z1565 : W := mkw 0x4380223157f7ec54 0x21c01118abfbf62a 0x73800071fffffc7f 0xb9c00038fffffe3f

def z1566 : W := mkw 0x3e03fddef8000000 0x1f01feef7c000000 0x0400ff8e78000000 0x02007fc73c000000

def z1567 : W := mkw 0x8955004c85281320 0x44aa802642940990 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1568 : W := mkw 0x8d55944ea5281320 0x46aaca2752940990 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1569 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x041fff8ff8000000 0x020fffc7fc000000

def z1570 : W := mkw 0x4154020005b62000 0x20aa010002db1000 0x0017000001b80000 0x000b800000dc0000

def z1571 : W := mkw 0x3e7efdfb70000000 0x1f3f7efdb8000000 0x0e7ffffe60000000 0x073fffff30000000

def z1572 : W := mkw 0x00010406a80801aa 0x00008203540400d5 0xfe901e0ff80003ff 0x7f480f07fc0001ff

def z1573 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0x7fffe1f1fffffc7f 0xbffff0f8fffffe3f

def z1574 : W := mkw 0x3c57bcdee8000000 0x1e2bde6f74000000 0x0417fe0e60000000 0x020bff0730000000

def z1575 : W := mkw 0x0002088000000000 0x0001044000000000 0x0e1f1f81f8000000 0x070f8fc0fc000000

def z1576 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xaffffe7e67ff9f99 0xd7ffff3f33ffcfcc

def z1577 : W := mkw 0x517edba107f76000 0x28bf6dd083fbb000 0x0f7ffff187ffe000 0x07bffff8c3fff000

def z1578 : W := mkw 0x00010606a88c01aa 0x00008303544600d5 0xf380000ff98403ff 0x79c00007fcc201ff

def z1579 : W := mkw 0x0078d10002414000 0x003c68800120a000 0x0d78ff800647e000 0x06bc7fc00323f000

def z1580 : W := mkw 0x502adb8002d76000 0x28156dc0016bb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1581 : W := mkw 0x3e7ffdfff8182122 0x1f3ffefffc0c1091 0x0e7ffffff8380000 0x073ffffffc1c0000

def z1582 : W := mkw 0x3c7f9cefa8000000 0x1e3fce77d4000000 0x00771e7e00000000 0x003b8f3f00000000

def z1583 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x5e7ffffff8406066 0x2f3ffffffc203033

def z1584 : W := mkw 0x02ab6db7fa49cd74 0x0155b6dbfd24e6ba 0xffffffffffffffff 0xffffffffffffffff

def z1585 : W := mkw 0xbd7fddceaf681320 0x5ebfeee757b40990 0x8d7fff8e07f80380 0x46bfffc703fc01c0

def z1586 : W := mkw 0x007e088000000000 0x003f044000000000 0x0c7f1f8000000000 0x063f8fc000000000

def z1587 : W := mkw 0x5682ff927097e49c 0xab417fc9384bf24e 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1588 : W := mkw 0x102ad98002414000 0x08156cc00120a000 0x0d68ff800647e000 0x06b47fc00323f000

def z1589 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0e10ff8e78000000 0x07087fc73c000000

def z1590 : W := mkw 0x017e088007600000 0x00bf044003b00000 0x0d7f1f8007f80000 0x06bf8fc003fc0000

def z1591 : W := mkw 0x0050b01040000000 0x0028580820000000 0x0e70fe7060000000 0x07387f3830000000

def z1592 : W := mkw 0x4100020005be21aa 0x2080010002df10d5 0xf180000001fc63ff 0x78c0000000fe31ff

def z1593 : W := mkw 0x7f7ffdffff63d610 0xbfbffeffffb1eb08 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1594 : W := mkw 0x008020104241cc54 0x004010082120e62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1595 : W := mkw 0x8180020007efdffc 0xc0c0010003f7effe 0xf180000007ffffff 0xf8c0000003ffffff

def z1596 : W := mkw 0x897f0cefaf681b60 0x44bf8677d7b40db0 0xffff1ffffffc7fff 0xffff8ffffffe3fff

def z1597 : W := mkw 0x0453bcdee8182122 0x0229de6f740c1091 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z1598 : W := mkw 0x00020c8228000000 0x0001064114000000 0x0e081f81f8000000 0x07040fc0fc000000

def z1599 : W := mkw 0x3efffdfff8009edc 0x9f7ffefffc004f6e 0xfefffffff8001fff 0xff7ffffffc000fff

def z1600 : W := mkw 0x04539ccea8000000 0x0229ce6754000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1601 : W := mkw 0x3e7ffdfffd009610 0x1f3ffefffe804b08 0xafffffffff879f99 0xd7ffffffffc3cfcc

def z1602 : W := mkw 0x017c020007e60000 0x00be010003f30000 0x097f000007ff8000 0x04bf800003ffc000

def z1603 : W := mkw 0x5282ff927897e49e 0x29417fc93c4bf24f 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1604 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0e171e0e60000000 0x070b8f0730000000

def z1605 : W := mkw 0x512f4b848fff61aa 0x2897a5c247ffb0d5 0xf18f01819fffe3ff 0x78c780c0cffff1ff

def z1606 : W := mkw 0x3efffdfffa408c54 0x1f7ffefffd20462a 0x7ffffffffe401c7f 0xbfffffffff200e3f

def z1607 : W := mkw 0x3c7fddceaa414000 0x1e3feee75520a000 0x0d7fff8e0647e000 0x06bfffc70323f000

def z1608 : W := mkw 0xd97f4bed87ff7b60 0x6cbfa5f6c3ffbdb0 0xcbff01ff87ffffe1 0xe5ff80ffc3fffff0

def z1609 : W := mkw 0x00000200059c33aa 0x0000010002ce19d5 0xf180000007fc7fff 0xf8c0000003fe3fff

def z1610 : W := mkw 0x4100020005b62000 0x2080010002db1000 0x0100000007bf8000 0x0080000003dfc000

def z1611 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0f1f1f8ff9f80000 0x078f8fc7fcfc0000

def z1612 : W := mkw 0xc97c026907f77a40 0x64be013483fbbd20 0x0160007007fffc00 0x80b0003803fffe00

def z1613 : W := mkw 0x897d227dc7ee9ff8 0xc4be913ee3f74ffc 0xefffe07fe7ff9ff9 0xf7fff03ff3ffcffc

def z1614 : W := mkw 0x1a7ff9fdd0000000 0x0d3ffcfee8000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1615 : W := mkw 0x3e7ef9f950000000 0x1f3f7cfca8000000 0x0e7ffff1f8000000 0x073ffff8fc000000

def z1616 : W := mkw 0x53fedba117f76844 0x29ff6dd08bfbb422 0x5ffffff19ffffc67 0xaffffff8cffffe33

def z1617 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0xf187000001fc63ff 0x78c3800000fe31ff

def z1618 : W := mkw 0x3c7ed9c800000000 0x1e3f6ce400000000 0x0c7fff8000000000 0x063fffc000000000

def z1619 : W := mkw 0x8d7fbcffef681b60 0x46bfde7ff7b40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1620 : W := mkw 0x897d006d87695b60 0x44be8036c3b4adb0 0xcbff007f87ffffe1 0xe5ff803fc3fffff0

def z1621 : W := mkw 0x517edb8005b62000 0x28bf6dc002db1000 0x0d7fff8007bf8000 0x06bfffc003dfc000

def z1622 : W := mkw 0x0400b45a60000000 0x02005a2d30000000 0x0600fe7e60000000 0x03007f3f30000000

def z1623 : W := mkw 0x0450b41260000000 0x02285a0930000000 0x0c70fe0060000000 0x06387f0030000000

def z1624 : W := mkw 0x0154920005a60000 0x00aa490002d30000 0x0d77fe0007bf8000 0x06bbff0003dfc000

def z1625 : W := mkw 0x5402ff926897e49a 0xaa017fc9344bf24d 0x3400ff807807e01e 0x1a007fc03c03f00f

def z1626 : W := mkw 0xff7ffdfffa796960 0x7fbffefffd3cb4b0 0x4e7ffffff8786060 0x273ffffffc3c3030

def z1627 : W := mkw 0x517ed98005220000 0x28bf6cc002910000 0x0c7fff8000000000 0x063fffc000000000

def z1628 : W := mkw 0x8d579eceadbe33aa 0xc6abcf6756df19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1629 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0x80171e0e00000380 0x400b8f07000001c0

def z1630 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc2f7007f87b81fe1 0xe17b803fc3dc0ff0

def z1631 : W := mkw 0x00020c8228000000 0x0001064114000000 0x0e101f8e78000000 0x07080fc73c000000

def z1632 : W := mkw 0x817c004807681b60 0x40be002403b40db0 0xcbff007e07f81fe1 0xe5ff803f03fc0ff0

def z1633 : W := mkw 0xbf7fddefbf681b60 0x5fbfeef7dfb40db0 0xcbff1fff9ff81fe1 0xe5ff8fffcffc0ff0

def z1634 : W := mkw 0xbf7ffdffff783b62 0x5fbffeffffbc1db1 0xdffffffffff87fe7 0xeffffffffffc3ff3

def z1635 : W := mkw 0x4028430002d76000 0x20142180016bb000 0x0d68e1800647e000 0x06b470c00323f000

def z1636 : W := mkw 0x3e57fdfff8000000 0x1f2bfefffc000000 0x0617fffff8000000 0x030bfffffc000000

def z1637 : W := mkw 0x022b6db7fa480960 0x0115b6dbfd2404b0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1638 : W := mkw 0x897f0cefaf681b60 0x44bf8677d7b40db0 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z1639 : W := mkw 0x0228653370000000 0x01143299b8000000 0x0e78fffff8000000 0x073c7ffffc000000

def z1640 : W := mkw 0xc97d026d87ff7bea 0x64be8136c3ffbdf5 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z1641 : W := mkw 0x7602fd9278034000 0x3b017ec93c01a000 0x0400ff8078038000 0x02007fc03c01c000

def z1642 : W := mkw 0x517cd10007634000 0x28be688003b1a000 0x0c70fe0006038000 0x06387f000301c000

def z1643 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x0077fe7e06039c00 0x803bff3f0301ce00

def z1644 : W := mkw 0x517cd30007f76000 0x28be698003fbb000 0x0060e00007bb8000 0x0030700003ddc000

def z1645 : W := mkw 0x517ed98002614000 0x28bf6cc00130a000 0x0c7fff8000000000 0x063fffc000000000

def z1646 : W := mkw 0x0050920005860000 0x0028490002c30000 0x0160e00007878000 0x00b0700003c3c000

def z1647 : W := mkw 0x00000200009cb7ba 0x80000100004e5bdd 0xf180000001fc7fff 0xf8c0000000fe3fff

def z1648 : W := mkw 0x9d7ffdffe7681b60 0x4ebffefff3b40db0 0xcfffffffe7f81fe1 0xe7fffffff3fc0ff0

def z1649 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x7180000007ffe07f 0x38c0000003fff03f

def z1650 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x046ffff1f8000000 0x0237fff8fc000000

def z1651 : W := mkw 0x02a8432117c7dedc 0x815421908be3ef6e 0xf18801819fc7ffff 0xf8c400c0cfe3ffff

def z1652 : W := mkw 0x00020a80089c21aa 0x00010540044e10d5 0xf180018019fc63ff 0x78c000c00cfe31ff

def z1653 : W := mkw 0x3c57bcdee8000000 0x1e2bde6f74000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1654 : W := mkw 0x02a8633157c7dedc 0x81543198abe3ef6e 0xa1e0e07007879f99 0xd0f0703803c3cfcc

def z1655 : W := mkw 0x1202f99050000000 0x09017cc828000000 0x0400ff8078000000 0x02007fc03c000000

def z1656 : W := mkw 0x000002000094208a 0x00000100004a1045 0x718000000044607f 0x38c000000022303f

def z1657 : W := mkw 0x36abfdb7fa41cc54 0x1b55fedbfd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1658 : W := mkw 0x0400265a65869698 0x8200132d32c34b4c 0xafe0e07e67879f99 0xd7f0703f33c3cfcc

def z1659 : W := mkw 0x4550b25847f7f610 0xa2a8592c23fbfb08 0x0160e07007fffc00 0x80b0703803fffe00

def z1660 : W := mkw 0x022b4da7b8000000 0x0115a6d3dc000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1661 : W := mkw 0x4100020007ff6120 0x2080010003ffb090 0xc180000007ffe3e1 0x60c0000003fff1f0

def z1662 : W := mkw 0x02836d96f801c414 0x0141b6cb7c00e20a 0x3e1fff8ff807e01e 0x1f0fffc7fc03f00f

def z1663 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0e60fff078000000 0x07307ff83c000000

def z1664 : W := mkw 0x3e7ffdfff8001288 0x9f3ffefffc000944 0x8e7ffffff8000380 0x473ffffffc0001c0

def z1665 : W := mkw 0x8b7f6dffff681b60 0x45bfb6ffffb40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1666 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x4f9f1f8ff8400061 0x27cf8fc7fc200030

def z1667 : W := mkw 0x127ffdb7f8000000 0x093ffedbfc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1668 : W := mkw 0x000002000596b698 0x8000010002cb5b4c 0xa180000007ffff99 0xd0c0000003ffffcc

def z1669 : W := mkw 0x3efffdfff801c414 0x1f7ffefffc00e20a 0x3ffffffffe07fc1f 0x9fffffffff03fe0f

def z1670 : W := mkw 0x367efdb378000000 0x1b3f7ed9bc000000 0x0e7ffff1f8000000 0x073ffff8fc000000

def z1671 : W := mkw 0x897f08ed87681b60 0x44bf8476c3b40db0 0xcfff1fff87f81fe1 0xe7ff8fffc3fc0ff0

def z1672 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0xff9f1f8ff9f803ff 0x7fcf8fc7fcfc01ff

def z1673 : W := mkw 0x8128022107fc3bea 0x4094011083fe1df5 0xffe801f1fffc7fff 0xfff400f8fffe3fff

def z1674 : W := mkw 0x3e7ffdfff8182122 0x1f3ffefffc0c1091 0xdffffffff9f863e7 0x6ffffffffcfc31f3

def z1675 : W := mkw 0x8955006d85281b60 0x44aa8036c2940db0 0xcbf7007f87b81fe1 0xe5fb803fc3dc0ff0

def z1676 : W := mkw 0x8100020007ee1be8 0xc080010003f70df4 0xc180000007f81fe1 0xe0c0000003fc0ff0

def z1677 : W := mkw 0x3602fdda78000000 0x1b017eed3c000000 0x0600fffe78000000 0x03007fff3c000000

def z1678 : W := mkw 0x0000020005868410 0x0000010002c34208 0x2180000007879c19 0x90c0000003c3ce0c

def z1679 : W := mkw 0x0400b41260008498 0x82005a093000424c 0x2400fe0060000018 0x12007f003000000c

def z1680 : W := mkw 0x4328633157f76000 0x21943198abfbb000 0x0f68e1f1ffffe000 0x07b470f8fffff000

def z1681 : W := mkw 0x3e2f6dfff8000000 0x1f17b6fffc000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z1682 : W := mkw 0x117ed98007600000 0x08bf6cc003b00000 0x0c7fff8006000000 0x063fffc003000000

def z1683 : W := mkw 0x0050024805869698 0x8028012402c34b4c 0xa190000e07879f99 0xd0c8000703c3cfcc

def z1684 : W := mkw 0x0028430007c74000 0x0014218003e3a000 0x0d68e18007c7e000 0x06b470c003e3f000

def z1685 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0xdf9f1f8ff9f863e7 0x6fcf8fc7fcfc31f3

def z1686 : W := mkw 0xbe7ffdfff8080960 0x5f3ffefffc0404b0 0x4e7ffffff8000060 0x273ffffffc000030

def z1687 : W := mkw 0x8d7db47fe7629e50 0xc6beda3ff3b14f28 0x0e7ffe7fe6039c00 0x873fff3ff301ce00

def z1688 : W := mkw 0x517edbc807f77200 0x28bf6de403fbb900 0x8d7fff8e07ffe380 0x46bfffc703fff1c0

def z1689 : W := mkw 0x3e7efdfb78000000 0x1f3f7efdbc000000 0x0c7ffff078000000 0x063ffff83c000000

def z1690 : W := mkw 0x187fd9a580000000 0x0c3fecd2c0000000 0x0c7fff8180000000 0x063fffc0c0000000

def z1691 : W := mkw 0x147eddca20000000 0x0a3f6ee510000000 0x0c7fff8e00000000 0x063fffc700000000

def z1692 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x04171f8e78000000 0x020b8fc73c000000

def z1693 : W := mkw 0x537edba117f76000 0x29bf6dd08bfbb000 0x0d7fff819fffe000 0x06bfffc0cffff000

def z1694 : W := mkw 0x000002000094208a 0x00000100004a1045 0x340001807804601e 0x1a0000c03c02300f

def z1695 : W := mkw 0x512e498002716000 0x289724c00138b000 0x0c1f1f8000786000 0x060f8fc0003c3000

def z1696 : W := mkw 0x34039c86a8000000 0x1a01ce4354000000 0x00171e0e00000000 0x000b8f0700000000

def z1697 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xff88018ff9fc63ff 0x7fc400c7fcfe31ff

def z1698 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xefff007fe7fc1ff9 0xf7ff803ff3fe0ffc

def z1699 : W := mkw 0xbd7d906d87681b60 0x5ebec836c3b40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1700 : W := mkw 0x55579eceadbe33aa 0xaaabcf6756df19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1701 : W := mkw 0x3e7ffdfff8008410 0x1f3ffefffc004208 0x2efffffff8001c19 0x977ffffffc000e0c

def z1702 : W := mkw 0x4150920007f76000 0x20a8490003fbb000 0x0160e00007ffe000 0x00b0700003fff000

def z1703 : W := mkw 0x512edb8002f76000 0x28976dc0017bb000 0x0d6fff80067fe000 0x06b7ffc0033ff000

def z1704 : W := mkw 0x06f8f57b70009edc 0x837c7abdb8004f6e 0xfef8fffff8001fff 0xff7c7ffffc000fff

def z1705 : W := mkw 0x0000040220000000 0x0000020110000000 0x04001e0060000000 0x02000f0030000000

def z1706 : W := mkw 0x42a8633152d7ec54 0x21543198a96bf62a 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1707 : W := mkw 0xbffffdffff61de54 0x5ffffeffffb0ef2a 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1708 : W := mkw 0x3e7ffdfffa480960 0x1f3ffefffd2404b0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1709 : W := mkw 0x3c7fddefa8000000 0x1e3feef7d4000000 0x0e7fffff80000000 0x073fffffc0000000

def z1710 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x8ffffffff9800381 0x47fffffffcc001c0

def z1711 : W := mkw 0x0400b41260000000 0x02005a0930000000 0x0e60fe7060000000 0x07307f3830000000

def z1712 : W := mkw 0x107edd8220000000 0x083f6ec110000000 0x0e7fff8e60000000 0x073fffc730000000

def z1713 : W := mkw 0x02a861315241cc54 0x01543098a920e62a 0xfff8e1ffffc7ffff 0xfffc70ffffe3ffff

def z1714 : W := mkw 0x897d006d85281b60 0x44be8036c2940db0 0xcaff007f81b81fe1 0xe57f803fc0dc0ff0

def z1715 : W := mkw 0x0080020002c5ccdc 0x004001000162e66e 0xf180000007c7ffff 0xf8c0000003e3ffff

def z1716 : W := mkw 0x387fd98488000000 0x1c3fecc244000000 0x0c7fff8000000000 0x063fffc000000000

def z1717 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0x8bf0fe7e07839f81 0xc5f87f3f03c1cfc0

def z1718 : W := mkw 0x3682fd927a41cc54 0x1b417ec93d20e62a 0x7580ff807e47fc7f 0xbac07fc03f23fe3f

def z1719 : W := mkw 0x7602fd9278116000 0x3b017ec93c08b000 0x0400ff8078006000 0x02007fc03c003000

def z1720 : W := mkw 0x53fef9b15763cc54 0x29ff7cd8abb1e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z1721 : W := mkw 0xbf7ffdffff689f70 0x5fbffeffffb44fb8 0xefffffffffff9ff9 0xf7ffffffffffcffc

def z1722 : W := mkw 0x3efffdfffa414844 0x1f7ffefffd20a422 0x7ffffffff844607f 0x3ffffffffc22303f

def z1723 : W := mkw 0x0000221040848498 0x000011082042424c 0xafe0e07067879f99 0xd7f0703833c3cfcc

def z1724 : W := mkw 0xd97fd9ed87635a40 0x6cbfecf6c3b1ad20 0x0e7fffff86039c00 0x873fffffc301ce00

def z1725 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x7efffffffe039c7f 0xbf7fffffff01ce3f

def z1726 : W := mkw 0x0000020007c7d698 0x8000010003e3eb4c 0xa180000007c7ff99 0xd0c0000003e3ffcc

def z1727 : W := mkw 0x53ae6bb157f7ec54 0x29d735d8abfbf62a 0x7fefe1f1fffffc7f 0xbff7f0f8fffffe3f

def z1728 : W := mkw 0x3e7ffdfff800008a 0x1f3ffefffc000045 0x3e7ffffff800001e 0x1f3ffffffc00000f

def z1729 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf41f1f8ff9fc63fe 0x7a0f8fc7fcfe31ff

def z1730 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x7f9f1f8ff844607f 0x3fcf8fc7fc22303f

def z1731 : W := mkw 0x0028412102414840 0x001420908120a420 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1732 : W := mkw 0x0478b47b62400840 0x023c5a3db1200420 0x4ff8fe7fe6401c61 0xa7fc7f3ff3200e30

def z1733 : W := mkw 0xc955024c87ff7320 0x64aa812643ffb990 0x8117000e07ffe380 0x408b800703fff1c0

def z1734 : W := mkw 0x02812637faddedfe 0x0140931bfd6ef6ff 0xf380007fffffffff 0xf9c0003fffffffff

def z1735 : W := mkw 0x102ad98000000000 0x08156cc000000000 0x0c68ff8000000000 0x06347fc000000000

def z1736 : W := mkw 0x3603fd96f8182122 0x1b01fecb7c0c1091 0x540fff81f8786066 0x2a07ffc0fc3c3033

def z1737 : W := mkw 0x0050900005020000 0x0028480002810000 0x0c70fe0006038000 0x06387f000301c000

def z1738 : W := mkw 0x4101020487ff6120 0x2080810243ffb090 0xcb9f000f87ffe3e1 0x65cf8007c3fff1f0

def z1739 : W := mkw 0x3e7ffdfff80801aa 0x1f3ffefffc0400d5 0x8e7ffffff8000380 0x473ffffffc0001c0

def z1740 : W := mkw 0x0681247ff8089ffe 0x8340923ffc044fff 0xf280007ff8001fff 0xf940003ffc000fff

def z1741 : W := mkw 0x0000040220000000 0x0000020110000000 0x2f901e0e60040019 0x17c80f073002000c

def z1742 : W := mkw 0x4000020000962000 0x20000100004b1000 0x0000000000000000 0x0000000000000000

def z1743 : W := mkw 0x3e7ffdfff8080120 0x1f3ffefffc040090 0xfffffffff9fc63ff 0x7ffffffffcfe31ff

def z1744 : W := mkw 0xc97d026d87fffff8 0xe4be8136c3fffffc 0xebff007f87fffff9 0xf5ff803fc3fffffc

def z1745 : W := mkw 0x00012416e80885ba 0x0000920b740442dd 0xf280007ff8001fff 0xf940003ffc000fff

def z1746 : W := mkw 0x0400245a60000000 0x0200122d30000000 0x0e101e7e60000000 0x07080f3f30000000

def z1747 : W := mkw 0x3c7f9cefaa400840 0x1e3fce77d5200420 0x4bff1e7f86401c61 0xa5ff8f3fc3200e30

def z1748 : W := mkw 0x3e7ffdfffd000000 0x1f3ffefffe800000 0x0f7fffffff800000 0x07bfffffffc00000

def z1749 : W := mkw 0x0000020000942088 0x00000100004a1044 0xa180000001fc6399 0x50c0000000fe31cc

def z1750 : W := mkw 0x4128020007f76000 0x2094010003fbb000 0x0968000007ffe000 0x04b4000003fff000

def z1751 : W := mkw 0x0002088000000000 0x0001044000000000 0x0d1f1f8000446000 0x068f8fc000223000

def z1752 : W := mkw 0x36fafdfb7a41cc54 0x1b7d7efdbd20e62a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z1753 : W := mkw 0x0450b258459eb7ba 0x8228592c22cf5bdd 0xf1e0e07007ffffff 0xf8f0703803ffffff

def z1754 : W := mkw 0x00f8026907c7dedc 0x807c013483e3ef6e 0xfbf8007f87c7ffff 0xfdfc003fc3e3ffff

def z1755 : W := mkw 0x02a96737faddedfe 0x0154b39bfd6ef6ff 0xffe8e1ffffffffff 0xfff470ffffffffff

def z1756 : W := mkw 0x4000020000976000 0x20000100004bb000 0x0100000001ffe000 0x0080000000fff000

def z1757 : W := mkw 0x0000020005860000 0x0000010002c30000 0x0000000001800000 0x0000000000c00000

def z1758 : W := mkw 0x017c020007f42000 0x00be010003fa1000 0x097f000007fc6000 0x04bf800003fe3000

def z1759 : W := mkw 0x0000221045869698 0x8000110822c34b4c 0xa380007067879f99 0xd1c0003833c3cfcc

def z1760 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xf280000ff80463ff 0x79400007fc0231ff

def z1761 : W := mkw 0x3402dd8228000000 0x1a016ec114000000 0x0400ff8000000000 0x02007fc000000000

def z1762 : W := mkw 0x8d7db27dc7ee9ff8 0xc6bed93ee3f74ffc 0xebffe07f87ff9ff9 0xf5fff03fc3ffcffc

def z1763 : W := mkw 0x0100020007fc21aa 0x0080010003fe10d5 0xf180000007fc63ff 0x78c0000003fe31ff

def z1764 : W := mkw 0x517edbe907f77a40 0x28bf6df483fbbd20 0xcfffffff87ffffe1 0xe7ffffffc3fffff0

def z1765 : W := mkw 0xbc579cefa8081b60 0x5e2bce77d4040db0 0xc2971e7f80001fe1 0xe14b8f3fc0000ff0

def z1766 : W := mkw 0x0050b01040008410 0x0028580820004208 0x2ff0fe7066079c19 0x97f87f383303ce0c

def z1767 : W := mkw 0xbf7cf57b77601a40 0x5fbe7abdbbb00d20 0x8ff0fe7e67801f81 0xc7f87f3f33c00fc0

def z1768 : W := mkw 0x7f7cf37957f76000 0x3fbe79bcabfbb000 0x0160e07007ffe000 0x00b0703803fff000

def z1769 : W := mkw 0x3efffdfff8008c54 0x1f7ffefffc00462a 0x7ffffffff8447c7f 0xbffffffffc223e3f

def z1770 : W := mkw 0x0450b45a65029610 0x82285a2d32814b08 0x2ff0fe7e66079c19 0x97f87f3f3303ce0c

def z1771 : W := mkw 0x0000020000840088 0x0000010000420044 0xaf80000061840399 0x57c0000030c201cc

def z1772 : W := mkw 0x892d022582fc29ea 0x44968112c17e14f5 0xf18f000181fc63ff 0x78c78000c0fe31ff

def z1773 : W := mkw 0x4150024807f77200 0x20a8012403fbb900 0x8bf0007e07ffff81 0xc5f8003f03ffffc0

def z1774 : W := mkw 0x0000020002dc29ea 0x00000100016e14f5 0xf180000007fc7fff 0xf8c0000003fe3fff

def z1775 : W := mkw 0x517edba107f76840 0x28bf6dd083fbb420 0x0d7ffff007fffc00 0x86bffff803fffe00

def z1776 : W := mkw 0x3603fd96f8000000 0x1b01fecb7c000000 0x040fff81f8000000 0x0207ffc0fc000000

def z1777 : W := mkw 0x0050900000000000 0x0028480000000000 0x00101e0000000000 0x00080f0000000000

def z1778 : W := mkw 0x02822ab15094ac54 0x01411558a84a562a 0x7f9f1ff1f9fc7c7f 0xbfcf8ff8fcfe3e3f

def z1779 : W := mkw 0x3602fd927800008a 0x1b017ec93c000045 0x3400ff807800001e 0x1a007fc03c00000f

def z1780 : W := mkw 0xc180020007ffff74 0x60c0010003ffffba 0xf180000007ffffff 0xf8c0000003ffffff

def z1781 : W := mkw 0x02a8633157c7cc54 0x01543198abe3e62a 0x7fe8e1f1ffc7fc7f 0xbff470f8ffe3fe3f

def z1782 : W := mkw 0x3efcf57b7241cc54 0x1f7e7abdb920e62a 0x2ff0fe7e66079c19 0x97f87f3f3303ce0c

def z1783 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xcb9f000f81f803e1 0x65cf8007c0fc01f0

def z1784 : W := mkw 0x8100020007ee1b60 0x4080010003f70db0 0xc180000007ff9fe1 0xe0c0000003ffcff0

def z1785 : W := mkw 0x00010204808c01a8 0x00008102404600d4 0xeb9f000f81fc03f9 0x75cf8007c0fe01fc

def z1786 : W := mkw 0x0628f53370000000 0x03147a99b8000000 0x0e68fff1f8000000 0x07347ff8fc000000

def z1787 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0477ff8007bfe000 0x023bffc003dff000

def z1788 : W := mkw 0xbf7ffdfffa680960 0x5fbffefffd3404b0 0xcffffffff9f803e1 0x67fffffffcfc01f0

def z1789 : W := mkw 0x0450b45a60008498 0x82285a2d3000424c 0x2e70fe7e60000018 0x17387f3f3000000c

def z1790 : W := mkw 0x8d54b65a65a69698 0xc6aa5b2d32d34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1791 : W := mkw 0x8801026d809c3bea 0x44008136c04e1df5 0xf380007f81fc7fff 0xf9c0003fc0fe3fff

def z1792 : W := mkw 0x3e7ffdfff80897ba 0x9f3ffefffc044bdd 0xfefffffff8001fff 0xff7ffffffc000fff

def z1793 : W := mkw 0x002b0ca7aa400840 0x00158653d5200420 0x4fff1ffffe401c61 0xa7ff8fffff200e30

def z1794 : W := mkw 0x3e7ffdfffa414000 0x1f3ffefffd20a000 0x0e7ffffff8406000 0x073ffffffc203000

def z1795 : W := mkw 0x34529cca28000000 0x1a294e6514000000 0x00101e0e00000000 0x00080f0700000000

def z1796 : W := mkw 0xbffffdffff689f74 0x5ffffeffffb44fba 0xfffffffffff81fff 0xfffffffffffc0fff

def z1797 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0d7fff8000446000 0x06bfffc000223000

def z1798 : W := mkw 0x0000020002d56000 0x00000100016ab000 0x0100000007ffe000 0x0080000003fff000

def z1799 : W := mkw 0x00030c86a8080120 0x0001864354040090 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1800 : W := mkw 0x00030c86a8102000 0x0001864354081000 0x0e1f1f8ff8786000 0x070f8fc7fc3c3000

def z1801 : W := mkw 0x897f0cefaf601a40 0x44bf8677d7b00d20 0x0e7f1ffffe001c00 0x873f8fffff000e00

def z1802 : W := mkw 0x8d7db47fe7689ff8 0xc6beda3ff3b44ffc 0xeffffe7fe7f81ff9 0xf7ffff3ff3fc0ffc

def z1803 : W := mkw 0x0c7fbcffe8000000 0x063fde7ff4000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1804 : W := mkw 0x2e50b47b70000000 0x17285a3db8000000 0x0e70fe7e60000000 0x07387f3f30000000

def z1805 : W := mkw 0x00000200058e97ba 0x8000010002c74bdd 0xf180000007879fff 0xf8c0000003c3cfff

def z1806 : W := mkw 0x5402be926096a498 0xaa015f49304b524c 0x2400fe0060078018 0x12007f003003c00c

def z1807 : W := mkw 0x16fefdfb7241cc54 0x0b7f7efdb920e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1808 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x3d7fff807fffe01e 0x1ebfffc03ffff00f

def z1809 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c101e0000000000 0x06080f0000000000

def z1810 : W := mkw 0x3e7fddefb8000000 0x1f3feef7dc000000 0x0c7fff8f98000000 0x063fffc7cc000000

def z1811 : W := mkw 0x0000040220000088 0x0000020110000044 0xae901e0e60000399 0x57480f07300001cc

def z1812 : W := mkw 0x5002db8000976000 0x28016dc0004bb000 0x040fff80007fe000 0x0207ffc0003ff000

def z1813 : W := mkw 0x0000020005860000 0x0000010002c30000 0x0d60e00007878000 0x06b0700003c3c000

def z1814 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0c77fe0e00000000 0x063bff0700000000

def z1815 : W := mkw 0x0000020000840000 0x0000010000420000 0x0100000001840000 0x0080000000c20000

def z1816 : W := mkw 0x02aa69b15241cc54 0x015534d8a920e62a 0x7ffffff1fe47fc7f 0xbffffff8ff23fe3f

def z1817 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x02171e0ff8000000 0x010b8f07fc000000

def z1818 : W := mkw 0xbe7ffdfffd081b60 0x5f3ffefffe840db0 0xcfffffffff801fe1 0xe7ffffffffc00ff0

def z1819 : W := mkw 0x3e7ffdfffa414000 0x1f3ffefffd20a000 0x0e7ffffffe038000 0x073fffffff01c000

def z1820 : W := mkw 0x0453bcdeed081320 0x0229de6f76840990 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z1821 : W := mkw 0x4500265a67f7f698 0xa280132d33fbfb4c 0xa380007e67ffff99 0xd1c0003f33ffffcc

def z1822 : W := mkw 0x0000060220840088 0x0000030110420044 0xa380000e61840399 0x51c0000730c201cc

def z1823 : W := mkw 0x3c579ccea80801aa 0x1e2bce67540400d5 0xf2971e0ff80003ff 0x794b8f07fc0001ff

def z1824 : W := mkw 0x02ab6db7fa41cc54 0x0155b6dbfd20e62a 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1825 : W := mkw 0x0079006d87481b60 0x003c8036c3a40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1826 : W := mkw 0x3efffdffff43de54 0x9f7ffeffffa1ef2a 0x0e7ffffffe039c00 0x873fffffff01ce00

def z1827 : W := mkw 0x8955024c85ae97b8 0xc4aa812642d74bdc 0xa197000e07bf9f99 0xd0cb800703dfcfcc

def z1828 : W := mkw 0x3e57ddceb8000000 0x1f2beee75c000000 0x00171f8e18000000 0x000b8fc70c000000

def z1829 : W := mkw 0x06d0b65a7586969c 0x83685b2d3ac34b4e 0xbff0fe7e7f879f9f 0xdff87f3f3fc3cfcf

def z1830 : W := mkw 0xbf7ffdffff695b60 0x5fbffeffffb4adb0 0xcfffffffffffffe1 0xe7fffffffffffff0

def z1831 : W := mkw 0x3e7cf17950000000 0x1f3e78bca8000000 0x0c70fe7000000000 0x06387f3800000000

def z1832 : W := mkw 0x3efffdfffa41c414 0x1f7ffefffd20e20a 0x3f7ffffffe47e01e 0x1fbfffffff23f00f

def z1833 : W := mkw 0x3efcf57b7241cc54 0x1f7e7abdb920e62a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z1834 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0x8e7fffffffb81f80 0xc73fffffffdc0fc0

def z1835 : W := mkw 0x0050900005000000 0x0028480002800000 0x0d70fe0007800000 0x06b87f0003c00000

def z1836 : W := mkw 0x362afdb378000000 0x1b157ed9bc000000 0x0460fff078000000 0x02307ff83c000000

def z1837 : W := mkw 0x0003088480000000 0x0001844240000000 0x0e1f1f8f80000000 0x070f8fc7c0000000

def z1838 : W := mkw 0x897d026d87ee1b60 0x44be8136c3f70db0 0xcbff007f87ff9fe1 0xe5ff803fc3ffcff0

def z1839 : W := mkw 0x007f0c86a8000000 0x003f864354000000 0x0e7f1f8ff8000000 0x073f8fc7fc000000

def z1840 : W := mkw 0x1c7ffdffe0000000 0x0e3ffefff0000000 0x0e7fffffe0000000 0x073ffffff0000000

def z1841 : W := mkw 0x187ed9e900000000 0x0c3f6cf480000000 0x0c7ffff000000000 0x063ffff800000000

def z1842 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x007fff8007fbe000 0x003fffc003fdf000

def z1843 : W := mkw 0x00032c96e8008410 0x0001964b74004208 0x2ffffffffe079c19 0x97ffffffff03ce0c

def z1844 : W := mkw 0x557cf35847f7f698 0xaabe79ac23fbfb4c 0xa1e0e07007ffff99 0xd0f0703803ffffcc

def z1845 : W := mkw 0x0000020000942000 0x00000100004a1000 0x7180000001fc607f 0x38c0000000fe303f

def z1846 : W := mkw 0x7f7ffdfffa796122 0x3fbffefffd3cb091 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z1847 : W := mkw 0x8100020005bc33aa 0x4080010002de19d5 0x8000000001b80380 0x4000000000dc01c0

def z1848 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0xff8f0181f9fc63ff 0x7fc780c0fcfe31ff

def z1849 : W := mkw 0x002b0ca7a8000000 0x00158653d4000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z1850 : W := mkw 0xc955024c85be3320 0x64aa812642df1990 0x8017000e01b80380 0x400b800700dc01c0

def z1851 : W := mkw 0x14569cca20000000 0x0a2b4e6510000000 0x00171e0e00000000 0x000b8f0700000000

def z1852 : W := mkw 0x3682fdb378008c54 0x1b417ed9bc00462a 0x7680fff1f8001c7f 0xbb407ff8fc000e3f

def z1853 : W := mkw 0x102f4d86a8000000 0x0817a6c354000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1854 : W := mkw 0xff7ffdffff797b60 0x7fbffeffffbcbdb0 0xcffffffffff87fe1 0xe7fffffffffc3ff0

def z1855 : W := mkw 0x107edd8228000000 0x083f6ec114000000 0x0c7fff8078000000 0x063fffc03c000000

def z1856 : W := mkw 0x0000040220000000 0x0000020110000000 0x00101e0e00000000 0x00080f0700000000

def z1857 : W := mkw 0x0450b45a60000088 0x02285a2d30000044 0xaef0fe7e60000399 0x57787f3f300001cc

def z1858 : W := mkw 0x3e7ef9f950000000 0x1f3f7cfca8000000 0x0460fff000000000 0x02307ff800000000

def z1859 : W := mkw 0x087f0cefa8000000 0x043f8677d4000000 0x0a7f1e7f80000000 0x053f8f3fc0000000

def z1860 : W := mkw 0x897f0aed8ffc3bea 0x44bf8576c7fe1df5 0xfbff01ff9ffc7fff 0xfdff80ffcffe3fff

def z1861 : W := mkw 0x00030c86a80801aa 0x00018643540400d5 0x8e1f1f8ff8000380 0x470f8fc7fc0001c0

def z1862 : W := mkw 0x995798cc85281320 0x4cabcc6642940990 0x80171e0e01b80380 0x400b8f0700dc01c0

def z1863 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0c7fff8007bb8000 0x063fffc003ddc000

def z1864 : W := mkw 0x3603fd96f8080120 0x1b01fecb7c040090 0xcf9fff8ff9f803e1 0x67cfffc7fcfc01f0

def z1865 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xc07f007f87f81fe0 0xe03f803fc3fc0ff0

def z1866 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x000000000607e000 0x000000000303f000

def z1867 : W := mkw 0x097d006d87601200 0x04be8036c3b00900 0x8bff007f87f81f81 0xc5ff803fc3fc0fc0

def z1868 : W := mkw 0x36aafdb37a414844 0x1b557ed9bd20a422 0x5408ff81f8406066 0x2a047fc0fc203033

def z1869 : W := mkw 0x00000602289c21aa 0x00000301144e10d5 0xf180000079fc63ff 0x78c000003cfe31ff

def z1870 : W := mkw 0x3e7ffdfffa408c50 0x1f3ffefffd204628 0x6ffffffffe479c79 0xb7ffffffff23ce3c

def z1871 : W := mkw 0x0450b65a60848498 0x02285b2d3042424c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1872 : W := mkw 0x7f7ffdffff634000 0x3fbffeffffb1a000 0x0f7ffffffe47e000 0x07bfffffff23f000

def z1873 : W := mkw 0x3c7ffddee8000000 0x1e3ffeef74000000 0x0e7ffffe60000000 0x073fffff30000000

def z1874 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x5e7ffffffe43fc66 0xaf3fffffff21fe33

def z1875 : W := mkw 0x3c54944a20000000 0x1e2a4a2510000000 0x00101e0e00000000 0x00080f0700000000

def z1876 : W := mkw 0x367efd9278000000 0x1b3f7ec93c000000 0x0460ff8078000000 0x02307fc03c000000

def z1877 : W := mkw 0x8100020007fc3b60 0x4080010003fe1db0 0xc180000007fc7fe1 0xe0c0000003fe3ff0

def z1878 : W := mkw 0x0050024805869698 0x8028012402c34b4c 0xa1e0007007879f99 0xd0f0003803c3cfcc

def z1879 : W := mkw 0x3c57bcdee8008410 0x1e2bde6f74004208 0x2ff7fe7e66079c19 0x97fbff3f3303ce0c

def z1880 : W := mkw 0x00002210409ca5ba 0x00001108204e52dd 0xffe0e07067ffffff 0xfff0703833ffffff

def z1881 : W := mkw 0x0000020002dd61aa 0x00000100016eb0d5 0xf180000007ffe3ff 0x78c0000003fff1ff

def z1882 : W := mkw 0x0003088488182122 0x00018442440c1091 0x5c1f1f8198786066 0x2e0f8fc0cc3c3033

def z1883 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xfff0fe7fff879fff 0xfff87f3fffc3cfff

def z1884 : W := mkw 0x00030c86a81821aa 0x00018643540c10d5 0xfe9f1f8ff87863ff 0x7f4f8fc7fc3c31ff

def z1885 : W := mkw 0x2e01267ff89c21aa 0x1700933ffc4e10d5 0xf380007ff9fc63ff 0x79c0003ffcfe31ff

def z1886 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xff880181ffc7ffff 0xffc400c0ffe3ffff

def z1887 : W := mkw 0x0453bcdee8008410 0x0229de6f74004208 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z1888 : W := mkw 0xbe7ffdfffa481b60 0x5f3ffefffd240db0 0xcffffffffe401fe1 0xe7ffffffff200ff0

def z1889 : W := mkw 0x00030a84889c2122 0x00018542444e1091 0x510f018199fc6066 0x288780c0ccfe3033

def z1890 : W := mkw 0x3e7fddefb8000000 0x1f3feef7dc000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1891 : W := mkw 0x3602fdda78009698 0x9b017eed3c004b4c 0xa680fffe78001f99 0xd3407fff3c000fcc

def z1892 : W := mkw 0x02032cb7f8000000 0x0101965bfc000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z1893 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf38f018ff9fc63ff 0x79c780c7fcfe31ff

def z1894 : W := mkw 0x00a9022582ddedfe 0x00548112c16ef6ff 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z1895 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0e171e0e60000000 0x070b8f0730000000

def z1896 : W := mkw 0x4100020007f77288 0xa080010003fbb944 0x8100000007ffe380 0x4080000003fff1c0

def z1897 : W := mkw 0x00000200008c01aa 0x00000100004600d5 0xf1800000018403ff 0x78c0000000c201ff

def z1898 : W := mkw 0x00030a84809c2120 0x00018542404e1090 0xff9f1f8ff9fc63ff 0x7fcf8fc7fcfe31ff

def z1899 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x2fffff8067ffe019 0x17ffffc033fff00c

def z1900 : W := mkw 0xbf7ffdffff681b60 0x5fbffeffffb40db0 0xcbfffe7f87f81fe1 0xe5ffff3fc3fc0ff0

def z1901 : W := mkw 0x517edba107f76840 0x28bf6dd083fbb420 0x7ffffff1fffffc7f 0xbffffff8fffffe3f

def z1902 : W := mkw 0x000002000094208a 0x00000100004a1045 0x7f880181f844607f 0x3fc400c0fc22303f

def z1903 : W := mkw 0xbf7ffdffff601a40 0x5fbffeffffb00d20 0x4ffffffffe401c61 0xa7ffffffff200e30

def z1904 : W := mkw 0x0400b21040868498 0x820059082043424c 0x2000e00000078018 0x100070000003c00c

def z1905 : W := mkw 0x107fd98480080120 0x083fecc240040090 0xcfffff8f81f803e1 0x67ffffc7c0fc01f0

def z1906 : W := mkw 0x1052d98000000000 0x08296cc000000000 0x0c70ff8000000000 0x06387fc000000000

def z1907 : W := mkw 0x06f8f37957c7dedc 0x837c79bcabe3ef6e 0xffe8e1f1ffc7ffff 0xfff470f8ffe3ffff

def z1908 : W := mkw 0x3e7ef9f950000000 0x1f3f7cfca8000000 0x0077fe7000000000 0x003bff3800000000

def z1909 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0xcfff01ff87fc7fe1 0xe7ff80ffc3fe3ff0

def z1910 : W := mkw 0x408002000097e414 0x20400100004bf20a 0x300000000007e01e 0x180000000003f00f

def z1911 : W := mkw 0x0000020000869698 0x8000010000434b4c 0xa080000000079f99 0xd04000000003cfcc

def z1912 : W := mkw 0x0050020005860000 0x0028010002c30000 0x0970000007878000 0x04b8000003c3c000

def z1913 : W := mkw 0x7f7ffdffff634000 0x3fbffeffffb1a000 0x0f7ffffffffb8000 0x07bffffffffdc000

def z1914 : W := mkw 0x00020c8228102002 0x0001064114081001 0x14001f8078006006 0x0a000fc03c003003

def z1915 : W := mkw 0x00020c8228000000 0x0001064114000000 0x34001f807804601e 0x1a000fc03c02300f

def z1916 : W := mkw 0x362bfdb7f8000000 0x1b15fedbfc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z1917 : W := mkw 0x0050924805869698 0x8028492402c34b4c 0xaff0fe7e07879f99 0xd7f87f3f03c3cfcc

def z1918 : W := mkw 0x0400261265869698 0x8200130932c34b4c 0xa180000067879f99 0xd0c0000033c3cfcc

def z1919 : W := mkw 0x2e01247ff80897ba 0x9700923ffc044bdd 0xf280007ff8001fff 0xf940003ffc000fff

def z1920 : W := mkw 0x0450944a20001288 0x82284a2510000944 0x80101e0e00000380 0x40080f07000001c0

def z1921 : W := mkw 0x3efffdfff801cc54 0x1f7ffefffc00e62a 0x7efffffff807fc7f 0xbf7ffffffc03fe3f

def z1922 : W := mkw 0xbf57bcfffd281b60 0x5fabde7ffe940db0 0xc2971e7ff9b81fe1 0xe14b8f3ffcdc0ff0

def z1923 : W := mkw 0x00030c86a8182122 0x00018643540c1091 0x501f1f8f98786066 0x280f8fc7cc3c3033

def z1924 : W := mkw 0x4150020007f76000 0x20a8010003fbb000 0x0970000007ffe000 0x04b8000003fff000

def z1925 : W := mkw 0x3c54b65a65869698 0x9e2a5b2d32c34b4c 0xaff0fe7e67879f99 0xd7f87f3f33c3cfcc

def z1926 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0x2000000006079c18 0x900000000303ce0c

def z1927 : W := mkw 0x4100020007f7e410 0x2080010003fbf208 0x2180000007fffc19 0x90c0000003fffe0c

def z1928 : W := mkw 0x5156db8005b76000 0x28ab6dc002dbb000 0x0d1fff8001ffe000 0x068fffc000fff000

def z1929 : W := mkw 0x0002088000000000 0x0001044000000000 0x0d1f1f8001f80000 0x068f8fc000fc0000

def z1930 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x0000fe0000000000 0x00007f0000000000

def z1931 : W := mkw 0x3e7ff9fdd0000000 0x1f3ffcfee8000000 0x0e7fffff80000000 0x073fffffc0000000

def z1932 : W := mkw 0x00529a8005962000 0x00294d4002cb1000 0x0d77fe0007bf8000 0x06bbff0003dfc000

def z1933 : W := mkw 0xbf7ff9fdd7681b60 0x5fbffcfeebb40db0 0xcfffffff87f81fe1 0xe7ffffffc3fc0ff0

def z1934 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0a7ffe7f80000000 0x053fff3fc0000000

def z1935 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xf280000ff9b803ff 0x79400007fcdc01ff

def z1936 : W := mkw 0x8801006d80081b60 0x44008036c0040db0 0xc297007f81b81fe1 0xe14b803fc0dc0ff0

def z1937 : W := mkw 0x2e01247ff8000000 0x1700923ffc000000 0x0e101e7ff8000000 0x07080f3ffc000000

def z1938 : W := mkw 0x00030c86a8080122 0x0001864354040091 0x5e1f1f8ff8000066 0x2f0f8fc7fc000033

def z1939 : W := mkw 0x362efd9278000000 0x1b177ec93c000000 0x040fff8078000000 0x0207ffc03c000000

def z1940 : W := mkw 0x7d7fddceaf634000 0x3ebfeee757b1a000 0x0077fe0e06038000 0x003bff070301c000

def z1941 : W := mkw 0x017cd30007e74000 0x00be698003f3a000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1942 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0x8bf7007e07b81f81 0xc5fb803f03dc0fc0

def z1943 : W := mkw 0x12fef9b150008c54 0x097f7cd8a800462a 0x7efffff1f8001c7f 0xbf7ffff8fc000e3f

def z1944 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x0d08018007ffe000 0x068400c003fff000

def z1945 : W := mkw 0x107ed98000014000 0x083f6cc00000a000 0x0c7fff800007e000 0x063fffc00003f000

def z1946 : W := mkw 0x147ef9d840000000 0x0a3f7cec20000000 0x0c7ffff000000000 0x063ffff800000000

def z1947 : W := mkw 0x367ffd96f8000000 0x1b3ffecb7c000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z1948 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0xd00f018199f863e6 0x680780c0ccfc31f3

def z1949 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x3e7ffffff804601e 0x1f3ffffffc02300f

def z1950 : W := mkw 0x327ed98018000000 0x193f6cc00c000000 0x0c7fff8018000000 0x063fffc00c000000

def z1951 : W := mkw 0x08030cefa8000000 0x04018677d4000000 0x0e1f1ffff8000000 0x070f8ffffc000000

def z1952 : W := mkw 0x5002d98000034000 0x28016cc00001a000 0x0400ff8000038000 0x02007fc00001c000

def z1953 : W := mkw 0x0401245ee00897b8 0x8200922f70044bdc 0xe280007fe0001ff9 0xf140003ff0000ffc

def z1954 : W := mkw 0x8e81247ff0089ffc 0xc740923ff8044ffe 0xf280007ff8001fff 0xf940003ffc000fff

def z1955 : W := mkw 0xdbaf49a592796964 0x6dd7a4d2c93cb4b2 0x500f018198786066 0x280780c0cc3c3033

def z1956 : W := mkw 0x02ab6db7fa596966 0x0155b6dbfd2cb4b3 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z1957 : W := mkw 0x4100020007f7608a 0x2080010003fbb045 0x3100000007ffe01e 0x1880000003fff00f

def z1958 : W := mkw 0x8100020007e69ed8 0xc080010003f34f6c 0xa180000007879f99 0xd0c0000003c3cfcc

def z1959 : W := mkw 0x3c7fddcea8000000 0x1e3feee754000000 0x0077fe0e00000000 0x003bff0700000000

def z1960 : W := mkw 0x3e03bcfff8000000 0x1f01de7ffc000000 0x02001e7ff8000000 0x01000f3ffc000000

def z1961 : W := mkw 0x53fcf33157f7ec54 0x29fe7998abfbf62a 0x71e0e07007fffc7f 0xb8f0703803fffe3f

def z1962 : W := mkw 0x80000200009c3bea 0x40000100004e1df5 0xf180000001fc7fff 0xf8c0000000fe3fff

def z1963 : W := mkw 0x3e7ffddef8000000 0x1f3ffeef7c000000 0x0c7fff8e78000000 0x063fffc73c000000

def z1964 : W := mkw 0xc100020007fe3b60 0x6080010003ff1db0 0xc180000007f81fe1 0xe0c0000003fc0ff0

def z1965 : W := mkw 0x8d7db47fe76a9f70 0xc6beda3ff3b54fb8 0xcffffe7fe7fb9fe1 0xe7ffff3ff3fdcff0

def z1966 : W := mkw 0x8a81247ff8089ffe 0x4540923ffc044fff 0xf280007ff8001fff 0xf940003ffc000fff

def z1967 : W := mkw 0x2e032cfff8000000 0x1701967ffc000000 0x06001ffff8000000 0x03000ffffc000000

def z1968 : W := mkw 0x7602ff927897e498 0xbb017fc93c4bf24c 0x2400ff807807e018 0x12007fc03c03f00c

def z1969 : W := mkw 0x89fd026d87fdfffe 0x44fe8136c3feffff 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z1970 : W := mkw 0x4100020007ff61aa 0x2080010003ffb0d5 0x8100000007ffe380 0x4080000003fff1c0

def z1971 : W := mkw 0x517cd30007e74000 0x28be698003f3a000 0x0160e00007878000 0x00b0700003c3c000

def z1972 : W := mkw 0x017d004c87681320 0x00be802643b40990 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z1973 : W := mkw 0x017e9a8007f62000 0x00bf4d4003fb1000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z1974 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x8fffff8e07ffe381 0x47ffffc703fff1c0

def z1975 : W := mkw 0x3e57bcfff8000000 0x1f2bde7ffc000000 0x00171e7e00000000 0x000b8f3f00000000

def z1976 : W := mkw 0xbe03fdfff8081b60 0x5f01fefffc040db0 0xc680fffff8001fe1 0xe3407ffffc000ff0

def z1977 : W := mkw 0x002861104241c410 0x001430882120e208 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z1978 : W := mkw 0x0000020000868498 0x800001000043424c 0xa180000001878399 0x50c0000000c3c1cc

def z1979 : W := mkw 0x107ef99040000000 0x083f7cc820000000 0x0e7ffff060000000 0x073ffff830000000

def z1980 : W := mkw 0x3e7ffdfff8008498 0x9f3ffefffc00424c 0x2e7ffffff8000018 0x173ffffffc00000c

def z1981 : W := mkw 0x0450b45a60001200 0x02285a2d30000900 0x8ef0fe7e60001f81 0xc7787f3f30000fc0

def z1982 : W := mkw 0xbe7ffdfff8081bea 0x5f3ffefffc040df5 0xfefffffff8001fff 0xff7ffffffc000fff

def z1983 : W := mkw 0xbd7fddefaf681b60 0x5ebfeef7d7b40db0 0xcfffffff87f81fe1 0xe7ffffffc3fc0ff0

def z1984 : W := mkw 0x4380631057f7e414 0x21c031882bfbf20a 0x3500e1807fffe01e 0x1a8070c03ffff00f

def z1985 : W := mkw 0x08570ccea8000000 0x042b866754000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z1986 : W := mkw 0x772efd927a716000 0x3b977ec93d38b000 0x040fff8078786000 0x0207ffc03c3c3000

def z1987 : W := mkw 0x3efffdfffa59ed76 0x1f7ffefffd2cf6bb 0x7ffffffffe7ffc7f 0xbfffffffff3ffe3f

def z1988 : W := mkw 0x00030a84889c21aa 0x00018542444e10d5 0xfb9f018f99fc63ff 0x7dcf80c7ccfe31ff

def z1989 : W := mkw 0x107cd10000000000 0x083e688000000000 0x0c70fe0000000000 0x06387f0000000000

def z1990 : W := mkw 0x0450b25845869610 0x8228592c22c34b08 0x0160e07007879c00 0x80b0703803c3ce00

def z1991 : W := mkw 0x3efffdfff8008414 0x1f7ffefffc00420a 0x3e7ffffff800001e 0x1f3ffffffc00000f

def z1992 : W := mkw 0x997dd16d87681b60 0x4cbee8b6c3b40db0 0xcbffe07f87f81fe1 0xe5fff03fc3fc0ff0

def z1993 : W := mkw 0x0478f55a60000000 0x023c7aad30000000 0x0e78fffe60000000 0x073c7fff30000000

def z1994 : W := mkw 0x0000020005868498 0x8000010002c3424c 0x2100000007878018 0x1080000003c3c00c

def z1995 : W := mkw 0x3602fd9278028410 0x9b017ec93c014208 0x0400ff8078038000 0x02007fc03c01c000

def z1996 : W := mkw 0x7ffffdfffa71ec54 0x3ffffefffd38f62a 0x7ffffffffe7ffc7f 0xbfffffffff3ffe3f

def z1997 : W := mkw 0x8955024c85ae13a8 0xc4aa812642d709d4 0x8017000e01b80380 0x400b800700dc01c0

def z1998 : W := mkw 0x8c01247fe8089ffa 0xc600923ff4044ffd 0xf280007ff8001fff 0xf940003ffc000fff

def z1999 : W := mkw 0xd92f49a58a796962 0x6c97a4d2c53cb4b1 0x500f018198786066 0x280780c0cc3c3033

def z2000 : W := mkw 0x512e4b8007f76000 0x289725c003fbb000 0x0d6fe18007ffe000 0x06b7f0c003fff000

def z2001 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x3400ff807804601e 0x1a007fc03c02300f

def z2002 : W := mkw 0x8bfd637dd7fdfffe 0x45feb1beebfeffff 0xffffe1ffffffffff 0xfffff0ffffffffff

def z2003 : W := mkw 0x00030c86a8080120 0x0001864354040090 0xcb9f1e0f81f803e1 0x65cf8f07c0fc01f0

def z2004 : W := mkw 0xd97fd9ed876b5b60 0x6cbfecf6c3b5adb0 0xcfffffff87fb9fe1 0xe7ffffffc3fdcff0

def z2005 : W := mkw 0x8128223147ee9ff8 0xc0941118a3f74ffc 0xefe8e071e7ff9ff9 0xf7f47038f3ffcffc

def z2006 : W := mkw 0x0450b25845869698 0x8228592c22c34b4c 0xafe0e07067879f99 0xd7f0703833c3cfcc

def z2007 : W := mkw 0x3e03fdb7f8000000 0x1f01fedbfc000000 0x0400ff81f8000000 0x02007fc0fc000000

def z2008 : W := mkw 0x887f0cefa8081bea 0x443f8677d4040df5 0xfeff1ffff8001fff 0xff7f8ffffc000fff

def z2009 : W := mkw 0x0000020000840088 0x0000010000420044 0x2000000000040018 0x100000000002000c

def z2010 : W := mkw 0x2e032cfff8000000 0x1701967ffc000000 0x02171e7ff8000000 0x010b8f3ffc000000

def z2011 : W := mkw 0x02a8633152d5ecde 0x01543198a96af66f 0x7fe8e1f1fe47fc7f 0xbff470f8ff23fe3f

def z2012 : W := mkw 0x8829006d82481b60 0x44148036c1240db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2013 : W := mkw 0x367afdfb78000000 0x1b3d7efdbc000000 0x0e78fffff8000000 0x073c7ffffc000000

def z2014 : W := mkw 0x0450b05845029610 0x8228582c22814b08 0x0c70fe7006039c00 0x86387f380301ce00

def z2015 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0460ff8000000000 0x02307fc000000000

def z2016 : W := mkw 0x3602fd9278000000 0x1b017ec93c000000 0x7f88ff81f844607f 0x3fc47fc0fc22303f

def z2017 : W := mkw 0x41020a8007f76000 0x2081054003fbb000 0x010f018007ffe000 0x008780c003fff000

def z2018 : W := mkw 0x892f0ca7aa680960 0x44978653d53404b0 0x4e1f1f8ff8780060 0x270f8fc7fc3c0030

def z2019 : W := mkw 0x41529a8007f76000 0x20a94d4003fbb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z2020 : W := mkw 0x3452bcda68000000 0x1a295e6d34000000 0x0e70fe7e60000000 0x07387f3f30000000

def z2021 : W := mkw 0x8d55b45ee5281320 0x46aada2f72940990 0x8e77fe7e61b80380 0x473bff3f30dc01c0

def z2022 : W := mkw 0x43a8633157f7fedc 0xa1d43198abfbff6e 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z2023 : W := mkw 0x0450924805861288 0x8228492402c30944 0x8000000001800380 0x4000000000c001c0

def z2024 : W := mkw 0x0000020000942000 0x00000100004a1000 0x0000000000046000 0x0000000000023000

def z2025 : W := mkw 0x51569a8005b62000 0x28ab4d4002db1000 0x0417fe0001bf8000 0x020bff0000dfc000

def z2026 : W := mkw 0x512e4b8002f56000 0x289725c0017ab000 0x010f018001fc6000 0x008780c000fe3000

def z2027 : W := mkw 0x0450265a65869698 0x8228132d32c34b4c 0xabf0007e67879f99 0xd5f8003f33c3cfcc

def z2028 : W := mkw 0x3c579ccea8182122 0x1e2bce67540c1091 0x00171e0e00380000 0x000b8f07001c0000

def z2029 : W := mkw 0x0028430002d56000 0x00142180016ab000 0x0d68e18007ffe000 0x06b470c003fff000

def z2030 : W := mkw 0x362afdb37a400840 0x1b157ed9bd200420 0x4fe8fff1fe401c61 0xa7f47ff8ff200e30

def z2031 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x2ffffffffe079c19 0x97ffffffff03ce0c

def z2032 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xb000000001bc639e 0x5800000000de31cf

def z2033 : W := mkw 0x512e4b8002fd61aa 0x289725c0017eb0d5 0xf18f018001fc63ff 0x78c780c000fe31ff

def z2034 : W := mkw 0x51fedb8007f76844 0x28ff6dc003fbb422 0x5d7fff8007ffe066 0x2ebfffc003fff033

def z2035 : W := mkw 0x917ed98007681b60 0x48bf6cc003b40db0 0xcdffff8007f81fe1 0xe6ffffc003fc0ff0

def z2036 : W := mkw 0xd97cd36907ff7b60 0x6cbe69b483ffbdb0 0xc1e0e07007ffffe1 0xe0f0703803fffff0

def z2037 : W := mkw 0x0453bcdeed029610 0x8229de6f76814b08 0x0e7ffffffe039c00 0x873fffffff01ce00

def z2038 : W := mkw 0x0400b41260028410 0x82005a0930014208 0x0400fe0060038000 0x02007f003001c000

def z2039 : W := mkw 0x417c020007f76000 0x20be010003fbb000 0x0160000007ffe000 0x00b0000003fff000

def z2040 : W := mkw 0x8d7d946fa7681b60 0x46beca37d3b40db0 0xcbff1e7f87f81fe1 0xe5ff8f3fc3fc0ff0

def z2041 : W := mkw 0x3e57fddef8000000 0x1f2bfeef7c000000 0x0e77fffe78000000 0x073bffff3c000000

def z2042 : W := mkw 0x0400b45a60009698 0x82005a2d30004b4c 0xa680fe7e60001f99 0xd3407f3f30000fcc

def z2043 : W := mkw 0x3e7ffdfff8008410 0x1f3ffefffc004208 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z2044 : W := mkw 0x2e53bcfff8000000 0x1729de7ffc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z2045 : W := mkw 0x00010406a0000000 0x0000820350000000 0x0e1f1e0fe0000000 0x070f8f07f0000000

def z2046 : W := mkw 0x3efffdfff8000844 0x1f7ffefffc000422 0x5e7ffffff8000066 0x2f3ffffffc000033

def z2047 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xf29f1f8ff9f863ff 0x794f8fc7fcfc31ff

def z2048 : W := mkw 0x06f8f57b72414844 0x037c7abdb920a422 0x5e78fffff8406066 0x2f3c7ffffc203033

def z2049 : W := mkw 0x4100020005b63288 0xa080010002db1944 0x8000000001b80380 0x4000000000dc01c0

def z2050 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x0f7fff81ffffe000 0x07bfffc0fffff000

def z2051 : W := mkw 0x5156db8005b76000 0x28ab6dc002dbb000 0x0017fe0001bb8000 0x000bff0000ddc000

def z2052 : W := mkw 0x512e4b8002f76000 0x289725c0017bb000 0x000f0180007fe000 0x000780c0003ff000

def z2053 : W := mkw 0x3aaf6db7fa41cc54 0x1d57b6dbfd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z2054 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0077fe0000000000 0x003bff0000000000

def z2055 : W := mkw 0x167efdfb70000000 0x0b3f7efdb8000000 0x0e7ffffff8000000 0x073ffffffc000000

def z2056 : W := mkw 0x4100020007f62000 0x2080010003fb1000 0x0100000007f80000 0x0080000003fc0000

def z2057 : W := mkw 0x002a498002414000 0x001524c00120a000 0x0d7fff800647e000 0x06bfffc00323f000

def z2058 : W := mkw 0x897d416d87695b60 0x44bea0b6c3b4adb0 0xcbff01ff87f87fe1 0xe5ff80ffc3fc3ff0

def z2059 : W := mkw 0xd97fd9ed82796960 0x6cbfecf6c13cb4b0 0x4e7fffff80786060 0x273fffffc03c3030

def z2060 : W := mkw 0x0080020007c7cc54 0x0040010003e3e62a 0x7180000007c7fc7f 0xb8c0000003e3fe3f

def z2061 : W := mkw 0x3e7ff9fdd8000000 0x1f3ffcfeec000000 0x0c7ffff198000000 0x063ffff8cc000000

def z2062 : W := mkw 0x1456bcda60000000 0x0a2b5e6d30000000 0x0e77fe7e60000000 0x073bff3f30000000

def z2063 : W := mkw 0x0000221040868498 0x800011082043424c 0x2fe0e07066079c19 0x97f070383303ce0c

def z2064 : W := mkw 0x3c579ccea8182122 0x1e2bce67540c1091 0x501f1f8f98786066 0x280f8fc7cc3c3033

def z2065 : W := mkw 0x127ef99050000000 0x093f7cc828000000 0x0c7fff8078000000 0x063fffc03c000000

def z2066 : W := mkw 0x00030a848d9eb7ba 0x8001854246cf5bdd 0xf18f01819fffffff 0xf8c780c0cfffffff

def z2067 : W := mkw 0x3c579ecead9e33aa 0x9e2bcf6756cf19d5 0x80171e0e01b80380 0x400b8f0700dc01c0

def z2068 : W := mkw 0x0050920005860000 0x0028490002c30000 0x0d7ffe0007ff8000 0x06bfff0003ffc000

def z2069 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xf18f000181fc63ff 0x78c78000c0fe31ff

def z2070 : W := mkw 0x8f7df57ff7681b60 0x47befabffbb40db0 0xcffffffffff81fe1 0xe7fffffffffc0ff0

def z2071 : W := mkw 0x3efffdfffa41cc54 0x1f7ffefffd20e62a 0x7e7ffffff847e07e 0x3f3ffffffc23f03f

def z2072 : W := mkw 0x8129002587681b60 0x40948012c3b40db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2073 : W := mkw 0x89570ccead281320 0x44ab866756940990 0x80171e0e01b80380 0x400b8f0700dc01c0

def z2074 : W := mkw 0x997fd9cc85281320 0x4cbfece642940990 0x8c7fff8e01b80380 0x463fffc700dc01c0

def z2075 : W := mkw 0x3f7ffdffff600840 0x1fbffeffffb00420 0x4ffffffffff81c61 0xa7fffffffffc0e30

def z2076 : W := mkw 0x0000020000942000 0x00000100004a1000 0x7f880181f9fc607f 0x3fc400c0fcfe303f

def z2077 : W := mkw 0x087d046fa0000000 0x043e8237d0000000 0x0e7f1e7fe0000000 0x073f8f3ff0000000

def z2078 : W := mkw 0x0000221040868498 0x800011082043424c 0x2400e00060078018 0x120070003003c00c

def z2079 : W := mkw 0x3e7cf57b70000000 0x1f3e7abdb8000000 0x0e78fffff8000000 0x073c7ffffc000000

def z2080 : W := mkw 0x0028022107c69ed8 0x8014011083e34f6c 0xebe8007187c79ff9 0xf5f40038c3e3cffc

def z2081 : W := mkw 0x3eaffdb7fa41cc54 0x1f57fedbfd20e62a 0x7feffff1fe47fc7f 0xbff7fff8ff23fe3f

def z2082 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0f7ffffffe078000 0x07bfffffff03c000

def z2083 : W := mkw 0x897d026d87fc3bea 0x44be8136c3fe1df5 0xffff01fffffc7fff 0xffff80fffffe3fff

def z2084 : W := mkw 0x8100020005bc33aa 0x4080010002de19d5 0xf180000001fc63ff 0x78c0000000fe31ff

def z2085 : W := mkw 0x0c51b47fe0000000 0x0628da3ff0000000 0x0e70fe7fe0000000 0x07387f3ff0000000

def z2086 : W := mkw 0x32034d86b8000000 0x1901a6c35c000000 0x0e1f1f8ff8000000 0x070f8fc7fc000000

def z2087 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x7fffff81f844607f 0x3fffffc0fc22303f

def z2088 : W := mkw 0x0080020002d5ecde 0x00400100016af66f 0x718000000647fc7f 0xb8c000000323fe3f

def z2089 : W := mkw 0x067bfdfff8000000 0x033dfefffc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z2090 : W := mkw 0x3a2f4da7b8000000 0x1d17a6d3dc000000 0x001f1f8f98000000 0x000f8fc7cc000000

def z2091 : W := mkw 0x12fffdb7fa41cc54 0x097ffedbfd20e62a 0x7ffffffffe47fc7f 0xbfffffffff23fe3f

def z2092 : W := mkw 0x43a8633157ffedfe 0x21d43198abfff6ff 0xffe8e1f1ffffffff 0xfff470f8ffffffff

def z2093 : W := mkw 0x107fd98480000000 0x083fecc240000000 0x0e7fff8f80000000 0x073fffc7c0000000

def z2094 : W := mkw 0x0453bcdee8000000 0x0229de6f74000000 0x0e77fe7e60000000 0x073bff3f30000000

def z2095 : W := mkw 0x02ab4ba59addedfe 0x0155a5d2cd6ef6ff 0xf18f01819fffffff 0xf8c780c0cfffffff

def z2096 : W := mkw 0x3e7ffdfffa400840 0x1f3ffefffd200420 0x0e7ffffffe001c00 0x873fffffff000e00

def z2097 : W := mkw 0x38070c86a8000000 0x1c03864354000000 0x00171e0e00000000 0x000b8f0700000000

def z2098 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf0800000000463ff 0x78400000000231ff

def z2099 : W := mkw 0x0450b25845869610 0x8228592c22c34b08 0x8ff0fe7e07879f81 0xc7f87f3f03c3cfc0

def z2100 : W := mkw 0x892d002582680960 0x44968012c13404b0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2101 : W := mkw 0x8955006d85281b60 0x44aa8036c2940db0 0x8017007e01b81f80 0xc00b803f00dc0fc0

def z2102 : W := mkw 0x00030e86a89c21aa 0x00018743544e10d5 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z2103 : W := mkw 0xd17edb8007f77a40 0x68bf6dc003fbbd20 0x0d7fff8007fffc00 0x86bfffc003fffe00

def z2104 : W := mkw 0x3c579ccea8080120 0x1e2bce6754040090 0xcb9f1e0f81f803e1 0x65cf8f07c0fc01f0

def z2105 : W := mkw 0x0280223155869edc 0x81401118aac34f6e 0xf3800071ff879fff 0xf9c00038ffc3cfff

def z2106 : W := mkw 0x412c020007f76000 0x2096010003fbb000 0x010f000007ffe000 0x0087800003fff000

def z2107 : W := mkw 0x0400b41260008410 0x02005a0930004208 0x2fe0fe7066079c19 0x97f07f383303ce0c

def z2108 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x001f1f8f98000000 0x000f8fc7cc000000

def z2109 : W := mkw 0x3e7ffdffff401a40 0x1f3ffeffffa00d20 0xcfffffffffc01fe1 0xe7ffffffffe00ff0

def z2110 : W := mkw 0x187fd9cc80000000 0x0c3fece640000000 0x0c7fff8e00000000 0x063fffc700000000

def z2111 : W := mkw 0x417c430007f76000 0x20be218003fbb000 0x0d7fe18007ffe000 0x06bff0c003fff000

def z2112 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf188018199fc63ff 0x78c400c0ccfe31ff

def z2113 : W := mkw 0x000002000596b69a 0x8000010002cb5b4d 0xb18000000787ff9f 0xd8c0000003c3ffcf

def z2114 : W := mkw 0x2e79f57ff8000000 0x173cfabffc000000 0x0e78fffff8000000 0x073c7ffffc000000

def z2115 : W := mkw 0x0028022102dc29ea 0x00140110816e14f5 0xfbe8007187fc7fff 0xfdf40038c3fe3fff

def z2116 : W := mkw 0x00010204809c21aa 0x00008102404e10d5 0xf197000e01fc63ff 0x78cb800700fe31ff

def z2117 : W := mkw 0x417d020487ff61aa 0x20be810243ffb0d5 0xfbff000f87ffe3ff 0x7dff8007c3fff1ff

def z2118 : W := mkw 0x0450b25845869698 0x8228592c22c34b4c 0x8060e07007839f80 0xc030703803c1cfc0

def z2119 : W := mkw 0x2c51b45ee8000000 0x1628da2f74000000 0x0e70fe7e60000000 0x07387f3f30000000

def z2120 : W := mkw 0x3e2fdda7b8000000 0x1f17eed3dc000000 0x000f1f8198000000 0x00078fc0cc000000

def z2121 : W := mkw 0x3c079c86a8000000 0x1e03ce4354000000 0x00071e0000000000 0x00038f0000000000

def z2122 : W := mkw 0x512f4d86aa716000 0x2897a6c35538b000 0x0e1f1f8ff8786000 0x070f8fc7fc3c3000

def z2123 : W := mkw 0x517edb8007f77200 0x28bf6dc003fbb900 0x8dffff8007ffff81 0xc6ffffc003ffffc0

def z2124 : W := mkw 0x4100020005be21aa 0x2080010002df10d5 0x8000000001b80380 0x4000000000dc01c0

def z2125 : W := mkw 0x10579c86a8000000 0x082bce4354000000 0x00171e0e00000000 0x000b8f0700000000

def z2126 : W := mkw 0x3e7ffdfffd029610 0x9f3ffefffe814b08 0x8fffffffff839f81 0xc7ffffffffc1cfc0

def z2127 : W := mkw 0x36aafdb37a41cc54 0x1b557ed9bd20e62a 0x0460fff07e039c00 0x82307ff83f01ce00

def z2128 : W := mkw 0x3e7ffdfff8080120 0x1f3ffefffc040090 0x4e7ffffff8780060 0x273ffffffc3c0030

def z2129 : W := mkw 0x0002088000102000 0x0001044000081000 0x0c1f1f8000786000 0x060f8fc0003c3000

def z2130 : W := mkw 0x087f0cefaa400840 0x043f8677d5200420 0x7fff1ffffe447c7f 0xbfff8fffff223e3f

def z2131 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xf180000e01fc63ff 0x78c0000700fe31ff

def z2132 : W := mkw 0x2e7db47ff8000000 0x173eda3ffc000000 0x0e7ffe7ff8000000 0x073fff3ffc000000

def z2133 : W := mkw 0x0478b47b60000000 0x023c5a3db0000000 0x0e78fe7fe0000000 0x073c7f3ff0000000

def z2134 : W := mkw 0x3c57ddcea8000000 0x1e2beee754000000 0x0417ff8e00000000 0x020bffc700000000

def z2135 : W := mkw 0x00020a8000942000 0x00010540004a1000 0x010f018001fc6000 0x008780c000fe3000

def z2136 : W := mkw 0x3e7ffdfffa414000 0x1f3ffefffd20a000 0x7ffffffffe47e07f 0x3fffffffff23f03f

def z2137 : W := mkw 0x897d026d87fc3bea 0x44be8136c3fe1df5 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2138 : W := mkw 0x107ed98000000000 0x083f6cc000000000 0x0d7fff8001f80000 0x06bfffc000fc0000

def z2139 : W := mkw 0x557efdda6763d610 0xaabf7eed33b1eb08 0x0e7ffffe66039c00 0x873fffff3301ce00

def z2140 : W := mkw 0x4100221047f7e410 0x2080110823fbf208 0x2fe0e07067fffc19 0x97f0703833fffe0c

def z2141 : W := mkw 0x3c7f9cefa8000000 0x1e3fce77d4000000 0x0e7f1ffff8000000 0x073f8ffffc000000

def z2142 : W := mkw 0x107ed98000102000 0x083f6cc000081000 0x0c7fff8000786000 0x063fffc0003c3000

def z2143 : W := mkw 0x0450b45a65020000 0x02285a2d32810000 0x0e70fe7e66038000 0x07387f3f3301c000

def z2144 : W := mkw 0xc9fd026d87ffff74 0x64fe8136c3ffffba 0xfbff007f87ffffff 0xfdff803fc3ffffff

def z2145 : W := mkw 0x00830c86aa41cc54 0x004186435520e62a 0x7f9f1f8ffe47fc7f 0xbfcf8fc7ff23fe3f

def z2146 : W := mkw 0x0003088480080120 0x0001844240040090 0xcf9f1f8f81f803e1 0x67cf8fc7c0fc01f0

def z2147 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0x70000000007c607e 0x38000000003e303f

def z2148 : W := mkw 0x7f7ffdfffd220000 0x3fbffefffe910000 0x0e7ffffff8000000 0x073ffffffc000000

def z2149 : W := mkw 0x3e2efdb378000000 0x1f177ed9bc000000 0x0400ff8078000000 0x02007fc03c000000

def z2150 : W := mkw 0x517cd30007e7d698 0xa8be698003f3eb4c 0xa1e0e00007879f99 0xd0f0700003c3cfcc

def z2151 : W := mkw 0x0000020005869698 0x8000010002c34b4c 0xade0e00007879f99 0xd6f0700003c3cfcc

def z2152 : W := mkw 0x0000020005861288 0x8000010002c30944 0x8100000007878380 0x4080000003c3c1c0

def z2153 : W := mkw 0x00539c86a8000000 0x0029ce4354000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z2154 : W := mkw 0x0050044a20000000 0x0028022510000000 0x0e701e7e60000000 0x07380f3f30000000

def z2155 : W := mkw 0x7ffffdfffa716844 0x3ffffefffd38b422 0x5e7ffffff8786066 0x2f3ffffffc3c3033

def z2156 : W := mkw 0x0000020000849698 0x8000010000424b4c 0xa180000001841f99 0xd0c0000000c20fcc

def z2157 : W := mkw 0xae51b47ffd081b60 0x5728da3ffe840db0 0xcff0fe7fff801fe1 0xe7f87f3fffc00ff0

def z2158 : W := mkw 0x517edb8007f76000 0x28bf6dc003fbb000 0x041fff8001ffe000 0x020fffc000fff000

def z2159 : W := mkw 0x057c245a67609698 0x82be122d33b04b4c 0xabff007e67f81f99 0xd5ff803f33fc0fcc

def z2160 : W := mkw 0x03ac61315261cc54 0x01d63098a930e62a 0x7fefe1f1fe7ffc7f 0xbff7f0f8ff3ffe3f

def z2161 : W := mkw 0x897d006d87681b60 0x44be8036c3b40db0 0x897f007e07f81f80 0xc4bf803f03fc0fc0

def z2162 : W := mkw 0x897c026907e69ed8 0xc4be013483f34f6c 0xa1e0007007879f99 0xd0f0003803c3cfcc

def z2163 : W := mkw 0x8100020007fc3bea 0x4080010003fe1df5 0xc180000007f81fe1 0xe0c0000003fc0ff0

def z2164 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0c1f1f8e00000000 0x060f8fc700000000

def z2165 : W := mkw 0x347edd8228000000 0x1a3f6ec114000000 0x0c7fff8000000000 0x063fffc000000000

def z2166 : W := mkw 0x8955004c85281320 0x44aa802642940990 0x8077007e07b81f80 0xc03b803f03dc0fc0

def z2167 : W := mkw 0x137ef9b157600840 0x09bf7cd8abb00420 0x4ffffff1fff81c61 0xa7fffff8fffc0e30

def z2168 : W := mkw 0xcbfd637dd7ffff74 0x65feb1beebffffba 0xffffe1ffffffffff 0xfffff0ffffffffff

def z2169 : W := mkw 0x3efefdfb7a41cc54 0x1f7f7efdbd20e62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z2170 : W := mkw 0x3e57bcfff8000000 0x1f2bde7ffc000000 0x0e77fe7ff8000000 0x073bff3ffc000000

def z2171 : W := mkw 0x107fd98488182122 0x083fecc2440c1091 0x5c7fff8198786066 0x2e3fffc0cc3c3033

def z2172 : W := mkw 0xc100020007f77a40 0x6080010003fbbd20 0x0100000007fffc00 0x8080000003fffe00

def z2173 : W := mkw 0x0000020007c69ed8 0x8000010003e34f6c 0xe180000007c79ff9 0xf0c0000003e3cffc

def z2174 : W := mkw 0x2600b41278000000 0x13005a093c000000 0x0400fe0078000000 0x02007f003c000000

def z2175 : W := mkw 0x02ab6db7f8088dfe 0x0155b6dbfc0446ff 0xfefffffff8001fff 0xff7ffffffc000fff

def z2176 : W := mkw 0x0000020000942000 0x00000100004a1000 0x0000000001b80000 0x0000000000dc0000

def z2177 : W := mkw 0xc100020007ff7320 0x6080010003ffb990 0x8100000007ffe380 0x4080000003fff1c0

def z2178 : W := mkw 0x4100020007f7e498 0xa080010003fbf24c 0x2100000007ffe018 0x1080000003fff00c

def z2179 : W := mkw 0x00020c8220000000 0x0001064110000000 0x0e1f1f8e60000000 0x070f8fc730000000

def z2180 : W := mkw 0x777efd927f634000 0x3bbf7ec93fb1a000 0x0460ff807e038000 0x02307fc03f01c000

def z2181 : W := mkw 0xd97d906d876a1b60 0x6cbec836c3b50db0 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2182 : W := mkw 0x9bfff9fdd769df74 0x4dfffcfeebb4efba 0xffffffffffffffff 0xffffffffffffffff

def z2183 : W := mkw 0x53fef9b15271ec54 0x29ff7cd8a938f62a 0x7ffffff1fe7ffc7f 0xbffffff8ff3ffe3f

def z2184 : W := mkw 0x34029c8228000000 0x1a014e4114000000 0x04001f8078000000 0x02000fc03c000000

def z2185 : W := mkw 0x000002000094208a 0x00000100004a1045 0xb18000000184639f 0x58c0000000c231cf

def z2186 : W := mkw 0x3efffdfffa414844 0x1f7ffefffd20a422 0x5ffffffffe407c67 0xafffffffff203e33

def z2187 : W := mkw 0x00010606a89c21aa 0x00008303544e10d5 0xfb9f000ff9fc63ff 0x7dcf8007fcfe31ff

def z2188 : W := mkw 0x0450964a25861288 0x82284b2512c30944 0x8ff0fe7e07879f81 0xc7f87f3f03c3cfc0

def z2189 : W := mkw 0xbf7ffdfffa681b60 0x5fbffefffd340db0 0xcefffffff8781fe1 0xe77ffffffc3c0ff0

def z2190 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x0477fffe78000000 0x023bffff3c000000

def z2191 : W := mkw 0x517fdd86af634000 0x28bfeec357b1a000 0x0e7fff8ffe038000 0x073fffc7ff01c000

def z2192 : W := mkw 0x517edb8002f76000 0x28bf6dc0017bb000 0x0c7fff80007fe000 0x063fffc0003ff000

def z2193 : W := mkw 0x3a2fd9a598000000 0x1d17ecd2cc000000 0x040fff8198000000 0x0207ffc0cc000000

def z2194 : W := mkw 0xaf7f2cffff681b60 0x57bf967fffb40db0 0xcfff1ffffff81fe1 0xe7ff8ffffffc0ff0

def z2195 : W := mkw 0xbf7ffdffff681320 0x5fbffeffffb40990 0x8f7ffffffff80380 0x47bffffffffc01c0

def z2196 : W := mkw 0x5154920007f76000 0x28aa490003fbb000 0x0100000007ffe000 0x0080000003fff000

def z2197 : W := mkw 0x00000200009c21aa 0x00000100004e10d5 0xf3800001f9fc63ff 0x79c00000fcfe31ff

def z2198 : W := mkw 0x892d006d82681b60 0x44968036c1340db0 0xcb9f007f81f81fe1 0xe5cf803fc0fc0ff0

def z2199 : W := mkw 0x06a8f5337241cc54 0x03547a99b920e62a 0x7fe8fff1fe47fc7f 0xbff47ff8ff23fe3f

def z2200 : W := mkw 0x3600f51270000000 0x1b007a8938000000 0x0400fe0060000000 0x02007f0030000000

def z2201 : W := mkw 0x892f0aa58ffc3bea 0x44978552c7fe1df5 0xf18f01819ffc7fff 0xf8c780c0cffe3fff

def z2202 : W := mkw 0x3e7ffdfff8000000 0x1f3ffefffc000000 0x4ffffffff8400061 0x27fffffffc200030

def z2203 : W := mkw 0x0450944a25001200 0x02284a2512800900 0x8bf01e7e07801f81 0xc5f80f3f03c00fc0

def z2204 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa6e0fe7e66079f99 0xd3707f3f3303cfcc

def z2205 : W := mkw 0xbe7ffdfff8081320 0x5f3ffefffc040990 0x8e7ffffff8000380 0x473ffffffc0001c0

def z2206 : W := mkw 0xc92d022587ff6960 0x64968112c3ffb4b0 0x410f000187ffe060 0x20878000c3fff030

def z2207 : W := mkw 0x3e7cf37955869698 0x9f3e79bcaac34b4c 0xa1e0e07007879f99 0xd0f0703803c3cfcc

def z2208 : W := mkw 0xbf7ef9f957601a40 0x5fbf7cfcabb00d20 0x0d7ffff007f81c00 0x86bffff803fc0e00

def z2209 : W := mkw 0x3c569cca28000000 0x1e2b4e6514000000 0x00001e0000000000 0x00000f0000000000

def z2210 : W := mkw 0x107fd98488000000 0x083fecc244000000 0x0c7fff8198000000 0x063fffc0cc000000

def z2211 : W := mkw 0x107ed9c805001200 0x083f6ce402800900 0x8ffffffe07801f81 0xc7ffffff03c00fc0

def z2212 : W := mkw 0x3ffffdffff61cc54 0x1ffffeffffb0e62a 0x7ffffffffffffc7f 0xbffffffffffffe3f

def z2213 : W := mkw 0x8550b45a67681b60 0x42a85a2d33b40db0 0xcff0fe7e67f81fe1 0xe7f87f3f33fc0ff0

def z2214 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x7f880181ffffe07f 0x3fc400c0fffff03f

def z2215 : W := mkw 0xd97dd16d876b5b60 0x6cbee8b6c3b5adb0 0xcfffe1ff87ffffe1 0xe7fff0ffc3fffff0

def z2216 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xa470fe7e67879f98 0xd2387f3f33c3cfcc

def z2217 : W := mkw 0x517edb8005b76000 0x28bf6dc002dbb000 0x0c7fff8001bfe000 0x063fffc000dff000

def z2218 : W := mkw 0x0450b45a65000000 0x02285a2d32800000 0x0f70fe7e67800000 0x07b87f3f33c00000

def z2219 : W := mkw 0x0154004805201200 0x00aa002402900900 0x8bf7007e07b81f81 0xc5fb803f03dc0fc0

def z2220 : W := mkw 0xbf7ffdfffd201200 0x5fbffefffe900900 0x0e7ffffff8000000 0x073ffffffc000000

def z2221 : W := mkw 0x0678f57b77401a40 0x033c7abdbba00d20 0xcff8ffffffc01fe1 0xe7fc7fffffe00ff0

def z2222 : W := mkw 0x0050044a25001200 0x0028022512800900 0x8ff01e7e67801f81 0xc7f80f3f33c00fc0

def z2223 : W := mkw 0x0c7cb47b60000000 0x063e5a3db0000000 0x0e70fe7e60000000 0x07387f3f30000000

def z2224 : W := mkw 0x00030c86a8102002 0x0001864354081001 0x1e1f1f8ff8006006 0x0f0f8fc7fc003003

def z2225 : W := mkw 0xbf7ffdffff601a40 0x5fbffeffffb00d20 0x0f7ffffffff81c00 0x87bffffffffc0e00

def z2226 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x3e1f1f8ff804601e 0x1f0f8fc7fc02300f

def z2227 : W := mkw 0x53af49a59a796966 0x29d7a4d2cd3cb4b3 0x500f018198786066 0x280780c0cc3c3033

def z2228 : W := mkw 0x4100020005b62000 0x2080010002db1000 0x0100000001fc6000 0x0080000000fe3000

def z2229 : W := mkw 0x4100020007f76000 0x2080010003fbb000 0x0d60e00007ffe000 0x06b0700003fff000

def z2230 : W := mkw 0x5000d30000976000 0x28006980004bb000 0x0000e0000007e000 0x000070000003f000

def z2231 : W := mkw 0x0400b41260008410 0x02005a0930004208 0x2400fe0060078018 0x12007f003003c00c

def z2232 : W := mkw 0x007adb8007d76000 0x003d6dc003ebb000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z2233 : W := mkw 0x02a8472332c548cc 0x015423919962a466 0xff981f8ff9c463ff 0x7fcc0fc7fce231ff

def z2234 : W := mkw 0x5106db8000b76000 0x28836dc0005bb000 0x0407ff80003fe000 0x0203ffc0001ff000

def z2235 : W := mkw 0x0400b41260000000 0x02005a0930000000 0x0e10fe0e60000000 0x07087f0730000000

def z2236 : W := mkw 0x000002000094208a 0x00000100004a1045 0x3100000001fc601e 0x1880000000fe300f

def z2237 : W := mkw 0x0400225845869698 0x8200112c22c34b4c 0xa180007007879f99 0xd0c0003803c3cfcc

def z2238 : W := mkw 0x517ed98000302000 0x28bf6cc000181000 0x0c7fff8000380000 0x063fffc0001c0000

def z2239 : W := mkw 0x4000430000976000 0x20002180004bb000 0x0400e1800007e000 0x020070c00003f000

def z2240 : W := mkw 0x0403bc96e8000000 0x0201de4b74000000 0x0e1fff8ff8000000 0x070fffc7fc000000

def z2241 : W := mkw 0x3c579ccead001200 0x1e2bce6756800900 0x8bf71e7e07801f81 0xc5fb8f3f03c00fc0

def z2242 : W := mkw 0x4154020007f76000 0x20aa010003fbb000 0x0117000007ffe000 0x008b800003fff000

def z2243 : W := mkw 0x3d579ccead200000 0x1eabce6756900000 0x00171e0e01b80000 0x000b8f0700dc0000

def z2244 : W := mkw 0x087d006d85081320 0x043e8036c2840990 0xcbff007f87f81fe1 0xe5ff803fc3fc0ff0

def z2245 : W := mkw 0x3e7ffdfff8080122 0x1f3ffefffc040091 0x5e7ffffff8000066 0x2f3ffffffc000033

def z2246 : W := mkw 0x3e7ffdfff8008410 0x1f3ffefffc004208 0x2e7ffffff8078018 0x173ffffffc03c00c

def z2247 : W := mkw 0x43a8432117f76844 0x21d421908bfbb422 0x510801819fffe066 0x288400c0cffff033

def z2248 : W := mkw 0x06f8f57b7743de54 0x837c7abdbba1ef2a 0x7ff8fffffe47fc7f 0xbffc7fffff23fe3f

def z2249 : W := mkw 0x4100020002f56000 0x20800100017ab000 0x0100000001fc6000 0x0080000000fe3000

def z2250 : W := mkw 0x0680267b77c7dedc 0x8340133dbbe3ef6e 0xf380007fffc7ffff 0xf9c0003fffe3ffff

def z2251 : W := mkw 0x4100020002fd61aa 0x20800100017eb0d5 0xf180000001fc63ff 0x78c0000000fe31ff

def z2252 : W := mkw 0x3e7ffdfff8001200 0x1f3ffefffc000900 0x8efffffff8001f81 0xc77ffffffc000fc0

def z2253 : W := mkw 0x51569a8007f76000 0x28ab4d4003fbb000 0x0d77fe0007ffe000 0x06bbff0003fff000

def z2254 : W := mkw 0x10fed9800241cc54 0x087f6cc00120e62a 0x7dffff800647fc7f 0xbeffffc00323fe3f

def z2255 : W := mkw 0x3efffdfffa414844 0x1f7ffefffd20a422 0x0e7ffffff8000000 0x073ffffffc000000

def z2256 : W := mkw 0x087d906d80000000 0x043ec836c0000000 0x0e7ffe7f80000000 0x073fff3fc0000000

def z2257 : W := mkw 0x1056988000000000 0x082b4c4000000000 0x0c1f1f8000000000 0x060f8fc000000000

def z2258 : W := mkw 0x02ab4da7ba414844 0x0155a6d3dd20a422 0x5e1f1f8ff8406066 0x2f0f8fc7fc203033

def z2259 : W := mkw 0x107ed98002400000 0x083f6cc001200000 0x0d7fff8006400000 0x06bfffc003200000

def z2260 : W := mkw 0x0000221045868410 0x0000110822c34208 0x2fe0e07067879c19 0x97f0703833c3ce0c

def z2261 : W := mkw 0x3602fd9278008410 0x1b017ec93c004208 0x2fe0fff07e079c19 0x97f07ff83f03ce0c

def z2262 : W := mkw 0x3e7ffdfff8009698 0x9f3ffefffc004b4c 0xaffffffffe079f99 0xd7ffffffff03cfcc

def z2263 : W := mkw 0xd97edba107f76840 0x6cbf6dd083fbb420 0x0d7fff8007ffe000 0x06bfffc003fff000

def z2264 : W := mkw 0x36fefd927a41c414 0x1b7f7ec93d20e20a 0x3d7fff807e47e01e 0x1ebfffc03f23f00f

def z2265 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xbff0fffe7f87ff9f 0xdff87fff3fc3ffcf

def z2266 : W := mkw 0x0000020005861288 0x8000010002c30944 0xa180000001840399 0x50c0000000c201cc

def z2267 : W := mkw 0x147efdda6241c410 0x0a3f7eed3120e208 0x2ffffffe6647fc19 0x97ffffff3323fe0c

def z2268 : W := mkw 0x002b4d86a8000000 0x0015a6c354000000 0x0e7fff8ff8000000 0x073fffc7fc000000

def z2269 : W := mkw 0x147efd9260000000 0x0a3f7ec930000000 0x0c7fff8060000000 0x063fffc030000000

def z2270 : W := mkw 0xc100020005be3320 0x6080010002df1990 0x8000000001b80380 0x4000000000dc01c0

def z2271 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x040f1f81f8000000 0x02078fc0fc000000

def z2272 : W := mkw 0x107fdd86aa414000 0x083feec35520a000 0x7fffff8ffe47e07f 0x3fffffc7ff23f03f

def z2273 : W := mkw 0x3c579ccea8000000 0x1e2bce6754000000 0x0a1f1e0f80000000 0x050f8f07c0000000

def z2274 : W := mkw 0x3e7ffdfff8080120 0x1f3ffefffc040090 0x8e7ffffff9b80380 0x473ffffffcdc01c0

def z2275 : W := mkw 0x00030c86a8000000 0x0001864354000000 0x0f1f1f8ff8446000 0x078f8fc7fc223000

def z2276 : W := mkw 0xc901026d87ff7b60 0x64808136c3ffbdb0 0xc380007f87ffffe1 0xe1c0003fc3fffff0

def z2277 : W := mkw 0x3d7f9cceaf600000 0x1ebfce6757b00000 0x097f1e0e07f80000 0x04bf8f0703fc0000

def z2278 : W := mkw 0x512e4b8002f56000 0x289725c0017ab000 0x0d7fff8007ffe000 0x06bfffc003fff000

def z2279 : W := mkw 0x7d7fddceaa716000 0x3ebfeee75538b000 0x001f1f8e00786000 0x000f8fc7003c3000

def z2280 : W := mkw 0x0450b65a65869698 0x82285b2d32c34b4c 0xaff8fffe67c7ff99 0xd7fc7fff33e3ffcc

def z2281 : W := mkw 0x3a2f6db7f8000000 0x1d17b6dbfc000000 0x0e7ffffff8000000 0x073ffffffc000000

def z2282 : W := mkw 0x0650b47b70000000 0x03285a3db8000000 0x0e70fe7ff8000000 0x07387f3ffc000000

def z2283 : W := mkw 0x3f7ffdffff614000 0x1fbffeffffb0a000 0x0f7fffffffffe000 0x07bffffffffff000

def z2284 : W := mkw 0x3e7ffdfffd001200 0x1f3ffefffe800900 0x0e7ffffffe001c00 0x873fffffff000e00

def z2285 : W := mkw 0x06d0f55a7001c414 0x03687aad3800e20a 0x3e70fffe7807e01e 0x1f387fff3c03f00f

def z2286 : W := mkw 0x3c7fddcea8000000 0x1e3feee754000000 0x001f1f8e00000000 0x000f8fc700000000

def z2287 : W := mkw 0x40000200009f61aa 0x20000100004fb0d5 0xf180000001ffe3ff 0x78c0000000fff1ff

def z2288 : W := mkw 0xbf7ffdffff601a40 0x5fbffeffffb00d20 0x8fffffffff801f81 0xc7ffffffffc00fc0

def z2289 : W := mkw 0x04012416e80885ba 0x8200920b740442dd 0xf280000ff80003ff 0x79400007fc0001ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z3,z8,z9,z6])],[(0,[z0,z1,z3,z5,z9,z10,z6]),(0,[z11,z0,z3,z12,z5,z9,z6]),(0,[z0,z1,z3,z13,z9,z6,z14]),(0,[z0,z1,z3,z5,z9,z15,z6]),(1,[z0,z1,z16,z3,z9,z6]),(0,[z17,z18,z0,z1,z3,z9,z6])],[(0,[z0,z1,z19,z3,z20,z9,z6]),(1,[z21,z0,z1,z3,z9,z6]),(0,[z22,z0,z23,z1,z3,z9,z6]),(0,[z0,z24,z1,z3,z5,z9,z6])],[(0,[z0,z0,z1,z3,z5,z9,z6])],[(0,[z18,z25,z0,z1,z3,z9,z6]),(0,[z22,z0,z1,z3,z9,z26,z6]),(0,[z0,z1,z3,z5,z9,z6,z27]),(1,[z28,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z29,z6]),(0,[z0,z1,z3,z30,z5,z9,z6]),(0,[z0,z1,z3,z31,z32,z9,z6]),(0,[z33,z0,z1,z3,z32,z9,z6])],[(1,[z0,z1,z3,z9,z6,z34])],[(0,[z7,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z36,z5,z9,z6])],[(0,[z25,z1,z3,z4,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z37,z6]),(0,[z0,z1,z3,z35,z9,z6,z38]),(0,[z0,z39,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z5,z40,z9,z6])],[(0,[z41,z25,z0,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z42,z9,z6]),(0,[z0,z43,z1,z3,z5,z9,z6]),(0,[z44,z0,z1,z3,z5,z9,z6]),(0,[z0,z45,z1,z3,z5,z9,z6])],[(0,[z46,z0,z1,z3,z5,z9,z6]),(0,[z0,z47,z1,z3,z5,z9,z6]),(0,[z48,z7,z0,z1,z3,z9,z6]),(0,[z0,z1,z49,z3,z5,z50,z6]),(1,[z0,z1,z3,z9,z6,z51])],[],[(0,[z0,z1,z3,z5,z9,z52,z53])],[(0,[z54,z0,z1,z3,z5,z9,z6])],[(0,[z25,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z20,z31,z9,z6]),(1,[z0,z1,z3,z9,z6,z55]),(0,[z0,z1,z3,z32,z9,z6,z56])],[(0,[z22,z0,z1,z3,z9,z57,z6]),(0,[z0,z1,z3,z58,z5,z9,z6]),(0,[z0,z59,z1,z3,z60,z9,z6])]],
   [[(0,[z0,z1,z3,z32,z9,z6,z61]),(0,[z0,z62,z1,z3,z32,z9,z6])],[(0,[z63,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z64,z20,z9,z6])],[(0,[z0,z1,z3,z65,z9,z66,z6])],[(1,[z0,z1,z3,z5,z9,z6]),(0,[z0,z67,z1,z3,z5,z9,z6])],[(0,[z7,z0,z1,z3,z9,z6,z38]),(0,[z0,z1,z3,z5,z68,z9,z6]),(0,[z0,z1,z3,z13,z32,z9,z6])],[(1,[z0,z1,z3,z69,z9,z6]),(0,[z70,z0,z1,z3,z5,z9,z6])],[(0,[z71,z0,z1,z3,z13,z9,z6]),(0,[z11,z72,z0,z1,z5,z9,z6]),(0,[z22,z0,z59,z1,z3,z9,z6]),(0,[z63,z0,z1,z49,z3,z5,z6]),(1,[z0,z1,z3,z73,z9,z6])],[(0,[z74,z0,z1,z3,z5,z9,z75]),(0,[z76,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z77,z9,z6])],[(0,[z25,z0,z1,z78,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z79,z6]),(0,[z0,z1,z3,z5,z9,z80,z6]),(0,[z0,z81,z1,z3,z35,z9,z6]),(0,[z0,z1,z82,z3,z13,z9,z6]),(0,[z0,z1,z49,z3,z5,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z51])],[(1,[z0,z1,z83,z5,z9,z6]),(0,[z0,z1,z3,z5,z26,z6,z14]),(0,[z0,z1,z3,z60,z9,z6,z61]),(1,[z0,z1,z3,z84,z32,z6])],[(0,[z22,z0,z1,z3,z4,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z53]),(0,[z0,z1,z3,z12,z5,z9,z6])],[(0,[z22,z0,z1,z3,z85,z9,z6])],[(1,[z76,z1,z3,z5,z9,z53]),(0,[z0,z1,z3,z35,z9,z86,z6]),(0,[z0,z1,z3,z35,z9,z87,z6]),(0,[z18,z0,z1,z3,z9,z6,z61])],[(0,[z0,z88,z1,z3,z9,z6,z56]),(0,[z72,z0,z1,z78,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z89]),(0,[z90,z0,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z6,z91]),(0,[z0,z1,z3,z5,z92,z9,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z93,z9,z6,z53]),(0,[z0,z1,z3,z5,z9,z6,z94]),(0,[z18,z0,z1,z3,z9,z95,z6])],[(0,[z0,z1,z3,z5,z9,z6,z96]),(0,[z0,z1,z3,z5,z9,z97,z6])]],
   [[(0,[z74,z0,z1,z3,z5,z9,z98]),(0,[z0,z99,z1,z3,z5,z9,z6]),(0,[z0,z88,z1,z3,z13,z9,z6]),(0,[z72,z0,z100,z1,z5,z9,z6]),(0,[z0,z1,z3,z5,z101,z9,z6]),(0,[z0,z1,z3,z13,z9,z6,z102]),(0,[z0,z1,z3,z5,z9,z6,z103]),(0,[z0,z1,z3,z5,z9,z6,z104]),(0,[z0,z105,z1,z3,z20,z9,z6])],[(0,[z0,z1,z3,z5,z106,z9,z6]),(0,[z0,z107,z1,z3,z5,z9,z108]),(0,[z0,z1,z3,z109,z5,z9,z6]),(0,[z0,z1,z110,z3,z5,z111,z9]),(0,[z0,z1,z3,z20,z5,z9,z6])],[(1,[z0,z100,z112,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z113])],[(0,[z7,z114,z0,z1,z3,z9,z6]),(0,[z115,z0,z1,z3,z5,z9,z6]),(0,[z0,z116,z1,z3,z5,z9,z6]),(0,[z0,z59,z1,z82,z3,z9,z6]),(1,[z0,z1,z3,z117,z9,z6])],[],[(0,[z0,z118,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z119,z5,z9,z6]),(0,[z0,z100,z1,z12,z5,z9,z6]),(0,[z0,z1,z3,z120,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z121])],[(0,[z22,z0,z1,z3,z9,z122,z6]),(0,[z0,z1,z3,z5,z9,z6,z123]),(0,[z0,z124,z3,z5,z9,z52,z6]),(0,[z0,z59,z1,z3,z125,z9,z6])],[(0,[z0,z1,z3,z5,z9,z61,z14]),(0,[z126,z0,z1,z3,z60,z9,z6])],[(0,[z7,z0,z1,z3,z9,z87,z6]),(0,[z0,z1,z3,z5,z127,z9,z6]),(0,[z128,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z35,z9,z26,z6]),(1,[z0,z1,z3,z129,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z130])],[(1,[z0,z1,z131,z3,z9,z6]),(0,[z7,z0,z1,z3,z20,z9,z6]),(0,[z11,z0,z1,z112,z5,z9,z6])],[(0,[z0,z1,z82,z3,z8,z9,z6]),(0,[z0,z132,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z5,z9,z108]),(0,[z0,z133,z1,z3,z77,z9,z6]),(0,[z0,z1,z3,z5,z134,z9,z6]),(0,[z135,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z136,z9,z6]),(0,[z0,z1,z3,z13,z50,z9,z6]),(0,[z0,z137,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z9,z138,z6,z113])],[(0,[z0,z1,z3,z5,z9,z6,z139])],[(1,[z7,z1,z3,z31,z9,z6]),(0,[z0,z107,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z140,z5,z9,z6]),(0,[z33,z0,z141,z1,z3,z9,z6])],[(0,[z0,z1,z3,z142,z35,z9,z6])],[(0,[z74,z0,z19,z3,z5,z9,z6]),(0,[z71,z0,z1,z3,z35,z9,z6]),(0,[z76,z0,z133,z1,z3,z5,z9]),(0,[z0,z124,z1,z3,z9,z6,z56]),(0,[z0,z1,z110,z3,z20,z9,z6])]],
   [[(0,[z25,z0,z1,z3,z20,z9,z6]),(1,[z0,z1,z3,z9,z143,z6]),(0,[z144,z0,z1,z82,z3,z9,z6])],[(0,[z145,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z146,z6])],[(0,[z21,z0,z1,z3,z5,z9,z6]),(0,[z7,z0,z23,z1,z3,z9,z6]),(0,[z0,z1,z3,z147,z5,z9,z6]),(0,[z0,z1,z3,z5,z50,z6,z14]),(0,[z0,z1,z82,z3,z9,z148,z6]),(1,[z0,z1,z3,z9,z6,z149]),(0,[z150,z18,z0,z1,z3,z9,z6]),(1,[z0,z1,z3,z151,z9,z6])],[(0,[z0,z1,z3,z5,z9,z152,z6]),(0,[z63,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z35,z9,z57,z6]),(0,[z0,z1,z3,z153,z5,z9,z6]),(0,[z0,z1,z82,z3,z42,z9,z6]),(0,[z0,z154,z1,z3,z5,z6,z38]),(0,[z0,z1,z3,z155,z9,z156,z6])],[(0,[z18,z0,z88,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z157,z9,z6]),(0,[z22,z0,z1,z3,z158,z9,z6]),(0,[z159,z0,z1,z3,z5,z9,z6]),(0,[z7,z0,z1,z3,z9,z26,z6]),(0,[z0,z1,z3,z9,z57,z6,z160]),(1,[z0,z161,z1,z3,z9,z6])],[(0,[z0,z1,z3,z13,z9,z162,z6]),(0,[z0,z1,z3,z84,z13,z9,z6]),(0,[z0,z1,z3,z163,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z56])],[(0,[z164,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z165,z5,z9,z6]),(0,[z0,z1,z3,z117,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z166]),(1,[z0,z1,z3,z60,z9,z6])],[(0,[z0,z1,z110,z3,z13,z9,z6]),(1,[z0,z1,z3,z167,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z61]),(0,[z18,z168,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z169,z6])],[(0,[z18,z71,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z170,z6]),(0,[z0,z1,z3,z9,z6,z53,z56]),(0,[z0,z171,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z91])],[(0,[z0,z88,z1,z3,z35,z9,z6]),(1,[z11,z0,z12,z5,z9,z6]),(0,[z0,z172,z1,z3,z5,z50,z6]),(0,[z0,z1,z3,z5,z9,z95,z6]),(0,[z0,z1,z3,z20,z9,z9,z6]),(0,[z0,z1,z3,z9,z6,z173,z56]),(0,[z0,z1,z3,z5,z9,z174,z6])],[(0,[z76,z0,z1,z3,z60,z9,z6]),(0,[z0,z81,z1,z3,z20,z9,z6]),(0,[z175,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z176,z5,z9,z6]),(0,[z0,z1,z3,z5,z177,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z178])],[(0,[z114,z0,z1,z3,z60,z9,z6]),(0,[z0,z179,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z180,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z181]),(0,[z0,z100,z1,z3,z5,z9,z182]),(0,[z0,z1,z49,z3,z60,z9,z6])],[(0,[z0,z1,z3,z5,z9,z183,z6]),(0,[z184,z0,z1,z3,z13,z9,z6]),(0,[z18,z184,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z185,z6])],[(0,[z74,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z12,z60,z9,z6]),(0,[z0,z1,z186,z112,z3,z9,z6]),(0,[z0,z23,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z187,z5,z9,z6])],[(0,[z0,z188,z1,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z9,z6,z38]),(0,[z0,z1,z3,z9,z138,z6,z56])],[(0,[z7,z0,z1,z3,z9,z57,z6]),(0,[z0,z1,z3,z35,z85,z9,z6]),(0,[z0,z1,z3,z5,z9,z52,z57]),(0,[z0,z107,z1,z3,z5,z50,z6]),(0,[z0,z1,z3,z5,z9,z6,z189])]],
   [[(0,[z0,z1,z78,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z65,z9,z6]),(0,[z0,z1,z3,z129,z9,z26,z6]),(0,[z0,z39,z1,z3,z5,z9,z156])],[(0,[z0,z1,z3,z5,z190,z9,z6]),(0,[z0,z107,z1,z82,z3,z9,z6]),(0,[z18,z0,z172,z1,z3,z9,z6]),(0,[z0,z141,z1,z3,z5,z65,z6])],[(0,[z0,z1,z191,z3,z5,z9,z6])],[(0,[z74,z0,z1,z83,z5,z9,z6]),(0,[z22,z0,z192,z1,z3,z9,z6])],[(0,[z193,z0,z1,z3,z5,z9,z6]),(0,[z72,z0,z1,z3,z194,z9,z6]),(0,[z0,z1,z3,z195,z5,z9,z6]),(0,[z196,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z20,z60,z9,z6]),(0,[z0,z39,z1,z3,z197,z9,z6])],[],[(0,[z7,z0,z59,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z198,z6]),(0,[z0,z1,z3,z5,z9,z6,z199])],[(0,[z126,z0,z1,z3,z5,z9,z6]),(0,[z0,z200,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z201]),(0,[z0,z172,z1,z3,z5,z9,z6]),(0,[z0,z202,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z203,z5,z9,z6])],[(0,[z7,z1,z3,z31,z5,z9,z6]),(0,[z0,z133,z1,z3,z9,z6,z56]),(1,[z18,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z204,z5,z9,z6]),(0,[z0,z141,z1,z3,z9,z6,z56]),(0,[z0,z59,z39,z1,z3,z5,z9]),(0,[z0,z1,z3,z5,z9,z205,z6]),(0,[z0,z1,z3,z206,z32,z9,z6])],[(0,[z0,z1,z3,z207,z9,z122,z6]),(0,[z0,z1,z3,z208,z13,z9,z6])],[(0,[z7,z0,z1,z3,z4,z9,z6]),(0,[z0,z1,z3,z35,z9,z122,z6]),(1,[z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z209,z5,z9,z6])],[(0,[z22,z0,z39,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z210,z9,z6]),(0,[z7,z0,z211,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z85,z9,z6]),(0,[z0,z1,z3,z85,z9,z6,z56]),(0,[z0,z100,z112,z3,z5,z9,z6]),(0,[z0,z141,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z35,z9,z212,z6]),(0,[z0,z1,z213,z3,z5,z9,z6]),(1,[z214,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z215])],[(0,[z0,z1,z3,z5,z9,z216,z6]),(0,[z0,z217,z1,z3,z12,z9,z6]),(0,[z0,z1,z3,z5,z218,z9,z6]),(0,[z0,z1,z219,z3,z32,z9,z6])],[(0,[z0,z220,z1,z3,z5,z9,z6]),(0,[z0,z107,z1,z3,z5,z9,z6]),(0,[z0,z133,z1,z3,z221,z9,z6]),(1,[z0,z1,z3,z125,z9,z6]),(0,[z48,z0,z1,z3,z9,z6,z56])],[(0,[z76,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z84,z35,z9,z6]),(0,[z0,z1,z3,z5,z156,z6,z14])],[(0,[z114,z0,z1,z82,z3,z9,z6]),(0,[z0,z107,z3,z5,z9,z26,z6]),(0,[z0,z1,z49,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z222,z6])]],
   [[(0,[z22,z0,z1,z3,z206,z9,z6]),(0,[z48,z0,z1,z3,z13,z9,z6]),(0,[z0,z1,z110,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z223,z6]),(0,[z18,z0,z1,z82,z5,z9,z6])],[(0,[z71,z0,z1,z3,z20,z9,z6])],[(0,[z0,z1,z82,z3,z9,z87,z6])],[(1,[z224,z0,z1,z3,z9,z6]),(0,[z0,z1,z82,z3,z20,z9,z6]),(0,[z0,z1,z3,z9,z6,z225,z56])],[(0,[z0,z226,z1,z3,z5,z9,z6]),(0,[z0,z227,z1,z82,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z228,z6]),(0,[z184,z0,z1,z3,z35,z9,z6]),(0,[z229,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z230,z5,z9,z6]),(0,[z7,z0,z1,z3,z9,z122,z6]),(0,[z0,z1,z3,z60,z5,z9,z87])],[(1,[z0,z1,z3,z208,z9,z6]),(0,[z0,z1,z49,z3,z5,z156,z6])],[(0,[z0,z231,z1,z3,z5,z9,z6])],[(1,[z0,z1,z3,z232,z9,z6])],[(0,[z0,z1,z3,z8,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z233,z6]),(0,[z234,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z235,z9,z6]),(0,[z0,z1,z3,z5,z236,z9,z6]),(0,[z214,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z60,z9,z6,z56]),(0,[z0,z39,z1,z3,z5,z111,z6]),(0,[z0,z1,z5,z9,z6,z121,z14])],[(0,[z0,z88,z1,z3,z20,z9,z6]),(0,[z237,z7,z0,z1,z3,z9,z6]),(0,[z114,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z238,z4,z9,z6]),(0,[z0,z1,z3,z239,z5,z9,z6]),(0,[z114,z0,z1,z3,z5,z85,z6]),(0,[z0,z240,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z241,z6])],[(0,[z0,z1,z3,z5,z9,z6,z242]),(0,[z0,z1,z3,z60,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z243,z6]),(1,[z0,z1,z3,z244,z9,z6]),(0,[z18,z0,z1,z3,z9,z6,z56])],[(0,[z72,z0,z1,z3,z5,z9,z6]),(0,[z25,z0,z100,z1,z5,z9,z6]),(0,[z22,z0,z1,z3,z9,z6,z53]),(0,[z0,z1,z3,z245,z9,z122,z6]),(0,[z0,z1,z82,z3,z9,z26,z6])],[(0,[z0,z1,z3,z5,z85,z26,z6])]],
   [[(0,[z74,z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z246,z5,z9,z6]),(0,[z18,z0,z1,z3,z13,z9,z6]),(0,[z0,z227,z1,z3,z5,z9,z6]),(0,[z0,z1,z247,z3,z5,z9,z6])],[(0,[z22,z0,z1,z3,z9,z248,z6])],[(0,[z0,z1,z3,z85,z9,z216,z6]),(0,[z0,z1,z3,z9,z6,z56,z249])],[(0,[z0,z1,z78,z3,z60,z9,z6]),(0,[z7,z11,z0,z1,z3,z9,z6]),(0,[z11,z0,z1,z3,z5,z9,z6])],[(1,[z114,z1,z3,z5,z122,z6]),(0,[z0,z141,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z35,z65,z9,z6])],[(0,[z22,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z250,z3,z5,z9,z6])],[(0,[z76,z184,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z251,z6]),(0,[z0,z39,z1,z3,z209,z9,z6])],[(0,[z18,z0,z1,z49,z3,z9,z6]),(0,[z0,z252,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z253,z5,z9,z6])],[(0,[z0,z1,z3,z93,z5,z9,z6]),(0,[z0,z1,z3,z84,z5,z32,z6])],[(1,[z0,z1,z3,z5,z254,z6]),(0,[z0,z1,z3,z255,z5,z9,z6]),(0,[z256,z114,z0,z1,z3,z9,z6]),(0,[z0,z1,z82,z3,z9,z57,z6]),(0,[z48,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z257,z6]),(0,[z0,z1,z258,z3,z5,z9,z6]),(0,[z0,z1,z3,z20,z259,z9,z6]),(0,[z0,z1,z3,z5,z111,z9,z156])],[(0,[z260,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z261,z5,z9,z6]),(1,[z0,z1,z3,z195,z9,z6]),(0,[z0,z172,z1,z3,z60,z9,z6]),(1,[z262,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z263,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z264,z6]),(0,[z0,z1,z3,z265,z35,z9,z6])],[(0,[z0,z1,z3,z5,z9,z266,z6]),(0,[z0,z1,z3,z267,z12,z9,z6]),(0,[z0,z1,z82,z3,z109,z9,z6])],[(0,[z0,z1,z3,z268,z5,z9,z6]),(1,[z0,z1,z3,z269,z9,z6])],[(0,[z0,z1,z19,z3,z5,z9,z6]),(0,[z0,z1,z4,z12,z5,z9,z6]),(1,[z7,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z57,z61]),(0,[z0,z1,z16,z3,z5,z9,z6]),(0,[z270,z0,z1,z3,z32,z9,z6])],[(0,[z0,z1,z3,z5,z9,z6,z75]),(0,[z0,z1,z3,z60,z8,z9,z6]),(0,[z0,z1,z3,z5,z9,z271,z6])]],
   [[(0,[z7,z0,z1,z3,z65,z9,z6]),(1,[z0,z1,z3,z9,z6,z160]),(0,[z0,z272,z1,z3,z5,z9,z6])],[(0,[z0,z107,z1,z3,z167,z9,z6])],[(0,[z74,z18,z0,z1,z3,z9,z6]),(0,[z72,z0,z1,z4,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z273,z6]),(0,[z0,z1,z3,z274,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z275,z6]),(0,[z0,z1,z49,z3,z5,z276,z6])],[(1,[z0,z1,z277,z3,z9,z6])],[(0,[z74,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z82,z3,z4,z9,z6]),(0,[z0,z1,z112,z3,z9,z6,z56]),(0,[z0,z1,z3,z210,z32,z9,z6]),(1,[z0,z1,z3,z278,z9,z6])],[(0,[z0,z1,z82,z3,z85,z9,z6]),(0,[z0,z124,z1,z3,z13,z9,z6]),(0,[z279,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z280,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z35,z9,z6])],[(0,[z0,z1,z2,z3,z5,z9,z6]),(0,[z0,z1,z78,z82,z3,z9,z6]),(0,[z184,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z5,z9,z281,z6]),(1,[z0,z1,z3,z282,z9,z6]),(1,[z0,z1,z3,z283,z9,z6]),(0,[z0,z1,z3,z60,z9,z6,z6])],[(1,[z0,z23,z3,z35,z9,z6]),(0,[z0,z1,z3,z60,z42,z9,z6]),(0,[z0,z1,z3,z20,z9,z156,z6]),(0,[z284,z0,z1,z3,z5,z9,z6])],[(0,[z0,z100,z1,z3,z9,z6,z56]),(0,[z18,z0,z1,z3,z35,z9,z6]),(0,[z0,z141,z1,z3,z5,z26,z6]),(0,[z0,z1,z3,z285,z5,z9,z6]),(0,[z193,z18,z0,z1,z3,z9,z6])],[(0,[z0,z1,z286,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z287,z6]),(0,[z0,z1,z3,z32,z9,z6,z38]),(0,[z0,z288,z1,z3,z5,z9,z6]),(0,[z289,z0,z1,z3,z9,z6,z56])],[(1,[z0,z1,z3,z9,z6,z290]),(0,[z7,z0,z39,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z13,z9,z6])],[(0,[z291,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z50,z9,z6,z56])],[(0,[z7,z22,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z156,z52]),(0,[z0,z1,z3,z84,z5,z248,z6])],[(1,[z0,z1,z3,z245,z9,z6]),(0,[z1,z3,z5,z9,z57,z6,z53]),(1,[z292,z0,z1,z3,z9,z6]),(0,[z0,z172,z1,z82,z3,z9,z6]),(0,[z0,z59,z1,z3,z32,z9,z6])],[(0,[z114,z0,z1,z3,z5,z6,z14]),(0,[z0,z1,z3,z293,z5,z9,z6]),(0,[z0,z1,z3,z5,z294,z9,z6])]],
   [[(0,[z7,z0,z1,z3,z206,z9,z6]),(0,[z0,z1,z82,z3,z9,z122,z6]),(0,[z0,z1,z110,z3,z5,z9,z61]),(0,[z0,z1,z3,z9,z6,z56,z14])],[(1,[z193,z0,z1,z3,z9,z6]),(0,[z72,z0,z1,z3,z60,z9,z6]),(0,[z295,z0,z1,z3,z5,z9,z6]),(0,[z76,z0,z59,z1,z3,z5,z9]),(0,[z0,z1,z3,z13,z106,z9,z6]),(1,[z0,z1,z3,z296,z9,z6])],[(1,[z0,z99,z1,z3,z9,z6]),(0,[z0,z1,z3,z4,z9,z6,z56]),(0,[z7,z0,z1,z3,z31,z9,z6]),(0,[z297,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z35,z9,z6,z53]),(0,[z0,z1,z3,z298,z5,z9,z6]),(0,[z0,z1,z3,z299,z20,z9,z6]),(0,[z0,z39,z1,z3,z5,z9,z14])],[(0,[z0,z99,z1,z19,z3,z9,z6]),(0,[z0,z300,z1,z3,z5,z9,z6]),(0,[z0,z1,z301,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z9,z6,z38]),(0,[z0,z1,z3,z20,z9,z138,z6])],[(0,[z1,z3,z31,z5,z8,z9,z6])],[(0,[z0,z1,z3,z4,z13,z9,z6]),(0,[z0,z1,z3,z35,z9,z248,z6]),(0,[z0,z1,z3,z20,z9,z52,z6])],[(0,[z0,z1,z3,z31,z9,z6,z56]),(0,[z11,z0,z1,z3,z60,z9,z6]),(0,[z0,z141,z1,z3,z20,z9,z6]),(0,[z0,z302,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z20,z50,z9,z6]),(0,[z0,z1,z3,z5,z276,z6,z14]),(1,[z0,z1,z303,z3,z9,z6])],[(0,[z74,z71,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z60,z9,z6])],[(0,[z0,z1,z3,z35,z5,z9,z6]),(0,[z0,z39,z1,z3,z9,z6,z56])],[(1,[z0,z1,z304,z3,z9,z6]),(0,[z305,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z306,z9,z6]),(0,[z63,z0,z1,z3,z5,z122,z6]),(1,[z18,z0,z1,z42,z9,z6]),(0,[z18,z0,z1,z42,z5,z9,z6]),(0,[z48,z0,z1,z3,z20,z9,z6])],[(0,[z307,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z308,z9,z6]),(0,[z22,z0,z1,z3,z9,z309,z6]),(0,[z18,z0,z310,z1,z3,z9,z6]),(0,[z0,z105,z1,z3,z5,z9,z6]),(0,[z311,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z8,z9,z6])],[(0,[z7,z0,z1,z3,z9,z6,z53]),(0,[z312,z0,z1,z3,z13,z9,z6]),(0,[z0,z133,z1,z3,z13,z9,z6]),(0,[z0,z124,z1,z3,z35,z9,z6]),(1,[z0,z1,z3,z5,z313,z6]),(1,[z270,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z87,z6])],[(0,[z314,z0,z1,z3,z5,z9,z6])]],
   [[(1,[z0,z1,z3,z120,z9,z6]),(0,[z315,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z19,z3,z60,z9,z6]),(0,[z7,z0,z1,z3,z9,z248,z6]),(0,[z0,z1,z16,z3,z60,z9,z6])],[(0,[z0,z316,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z317,z9,z6]),(0,[z0,z1,z3,z5,z9,z318,z6]),(0,[z0,z1,z3,z5,z9,z52,z14]),(1,[z0,z319,z1,z5,z9,z6])],[(1,[z0,z1,z3,z320,z9,z6]),(0,[z74,z0,z1,z3,z5,z254,z6]),(0,[z0,z1,z3,z321,z5,z9,z6]),(0,[z0,z1,z3,z20,z9,z276,z6])],[(0,[z0,z1,z3,z5,z9,z6,z322])],[(0,[z72,z0,z1,z82,z3,z9,z6]),(0,[z7,z0,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z31,z9,z6]),(0,[z323,z7,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z324,z5,z9,z6]),(0,[z18,z114,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z6]),(1,[z0,z172,z3,z5,z50,z6]),(0,[z0,z1,z3,z5,z9,z148,z6])],[(1,[z0,z325,z1,z3,z5,z6]),(1,[z0,z326,z1,z3,z5,z9])],[(0,[z0,z1,z3,z13,z9,z6,z61]),(0,[z0,z1,z277,z3,z5,z9,z6]),(0,[z0,z39,z1,z110,z3,z5,z9]),(1,[z0,z1,z3,z327,z9,z6]),(0,[z0,z1,z3,z60,z9,z87,z6])],[(0,[z54,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z328,z5,z9,z6]),(0,[z0,z1,z3,z329,z5,z9,z6]),(0,[z0,z330,z1,z3,z5,z9,z6])],[(0,[z0,z1,z331,z3,z13,z9,z6]),(1,[z0,z1,z3,z332,z9,z6])],[(0,[z25,z72,z1,z3,z5,z9,z6]),(0,[z333,z0,z3,z4,z5,z9,z6]),(0,[z11,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z26,z6]),(0,[z0,z1,z82,z3,z65,z9,z6]),(0,[z0,z1,z3,z327,z20,z9,z6])],[(0,[z72,z1,z78,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z334,z6]),(0,[z18,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z20,z84,z9,z6])],[(0,[z25,z0,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z13,z9,z185,z6]),(0,[z0,z107,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z42,z5,z9,z6])],[(0,[z0,z1,z3,z245,z5,z9,z6]),(0,[z76,z0,z1,z3,z5,z9,z53]),(0,[z292,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z335,z5,z9,z6])],[(0,[z0,z1,z3,z4,z35,z9,z6]),(1,[z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z336,z3,z5,z9,z6]),(0,[z0,z1,z49,z3,z332,z9,z6]),(0,[z0,z1,z3,z20,z111,z9,z6])],[(0,[z0,z337,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z338,z9,z6]),(0,[z0,z1,z3,z9,z6,z56,z102])]],
   [[(0,[z339,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z340,z9,z6]),(0,[z0,z341,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z14])],[(1,[z0,z1,z3,z5,z342,z6]),(0,[z0,z1,z3,z5,z9,z343,z6]),(0,[z0,z133,z1,z3,z5,z344,z6]),(0,[z0,z1,z3,z5,z9,z6,z38])],[(0,[z76,z22,z0,z1,z3,z9,z6]),(0,[z345,z0,z1,z3,z5,z9,z6])],[(0,[z114,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z35,z346,z9,z6]),(0,[z0,z1,z3,z60,z9,z26,z6])],[(0,[z0,z347,z1,z3,z5,z9,z6])],[(1,[z0,z1,z3,z348,z9,z6]),(0,[z0,z349,z1,z3,z5,z9,z6]),(0,[z0,z1,z19,z82,z3,z9,z6]),(0,[z7,z63,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z57,z6]),(1,[z0,z1,z3,z5,z350,z6]),(0,[z0,z1,z3,z5,z9,z351,z6]),(0,[z0,z1,z3,z5,z9,z6,z352]),(0,[z0,z81,z3,z5,z13,z9,z6]),(0,[z0,z1,z3,z5,z353,z9,z6]),(0,[z0,z1,z16,z82,z3,z9,z6]),(1,[z0,z1,z3,z32,z9,z6])],[(0,[z22,z0,z81,z1,z3,z9,z6]),(0,[z224,z7,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z354,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z26,z6]),(0,[z0,z1,z3,z60,z355,z9,z6])],[(0,[z0,z1,z3,z5,z356,z9,z6]),(0,[z0,z1,z3,z238,z5,z9,z6]),(1,[z0,z1,z3,z207,z9,z6]),(0,[z0,z3,z35,z5,z13,z9,z6]),(0,[z0,z133,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z357,z6]),(0,[z0,z1,z3,z358,z60,z9,z6])],[],[(1,[z0,z1,z301,z3,z9,z6]),(0,[z76,z0,z1,z3,z32,z9,z6]),(0,[z0,z359,z1,z3,z5,z9,z6]),(0,[z18,z0,z133,z1,z3,z9,z6])],[(0,[z0,z360,z1,z3,z5,z9,z6]),(0,[z0,z1,z304,z3,z5,z9,z6]),(0,[z114,z0,z1,z3,z32,z9,z6]),(1,[z0,z1,z3,z267,z9,z6]),(0,[z0,z1,z82,z3,z206,z9,z6]),(0,[z279,z18,z0,z1,z3,z9,z6]),(0,[z0,z1,z49,z3,z32,z9,z6]),(0,[z0,z39,z1,z49,z3,z5,z6])],[(0,[z7,z0,z1,z131,z3,z9,z6]),(0,[z0,z1,z82,z3,z361,z9,z6]),(0,[z0,z1,z3,z362,z5,z9,z6]),(0,[z0,z1,z3,z5,z111,z65,z6]),(0,[z0,z1,z3,z5,z111,z9,z14])],[(0,[z11,z0,z100,z3,z5,z9,z6]),(0,[z0,z1,z3,z12,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z363]),(0,[z0,z1,z3,z5,z9,z6,z108])],[(0,[z0,z1,z3,z5,z364,z9,z6]),(0,[z0,z365,z1,z3,z5,z9,z6]),(1,[z0,z133,z3,z5,z9,z61]),(0,[z0,z1,z3,z9,z6,z61,z102]),(0,[z0,z59,z1,z3,z5,z9,z52])],[(0,[z0,z1,z3,z60,z9,z57,z6]),(0,[z366,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z367,z32,z9,z6])],[(0,[z71,z0,z19,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z368,z6]),(0,[z0,z1,z3,z5,z369,z9,z6])]],
   [[(0,[z25,z0,z1,z4,z5,z9,z6]),(0,[z0,z124,z1,z3,z20,z9,z6])],[(0,[z0,z1,z3,z5,z370,z9,z6]),(0,[z371,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z85,z9,z6]),(0,[z18,z0,z1,z3,z9,z57,z6]),(1,[z0,z1,z3,z9,z6,z102])],[(0,[z0,z1,z372,z3,z5,z9,z6])],[(0,[z323,z71,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z373,z5,z9,z6]),(0,[z0,z1,z3,z20,z32,z9,z6])],[(0,[z0,z1,z3,z5,z9,z374,z6]),(0,[z0,z1,z3,z32,z9,z248,z6])],[(1,[z0,z1,z375,z5,z9,z6]),(0,[z18,z0,z1,z3,z8,z9,z6]),(0,[z0,z1,z3,z5,z9,z86,z6]),(0,[z0,z1,z3,z232,z9,z26,z6]),(0,[z0,z1,z3,z376,z5,z9,z6]),(1,[z0,z1,z3,z9,z66,z6]),(0,[z0,z1,z3,z377,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z87,z6])],[(0,[z378,z0,z1,z3,z5,z9,z6]),(0,[z168,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z40,z9,z6]),(0,[z0,z1,z3,z379,z111,z9,z6])],[(0,[z0,z100,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z9,z6,z56,z380])],[(0,[z0,z1,z3,z381,z5,z9,z6]),(0,[z7,z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z82,z3,z9,z6,z53]),(0,[z184,z0,z133,z1,z3,z5,z9]),(0,[z0,z1,z382,z3,z5,z9,z6]),(0,[z0,z1,z186,z3,z35,z9,z6]),(0,[z0,z1,z3,z20,z367,z9,z6]),(0,[z0,z1,z3,z324,z60,z9,z6])],[(1,[z0,z1,z3,z30,z9,z6]),(0,[z0,z1,z3,z35,z31,z9,z6]),(0,[z0,z1,z3,z383,z5,z9,z6]),(0,[z0,z1,z3,z384,z5,z9,z6]),(1,[z0,z1,z3,z385,z9,z6])],[(0,[z0,z1,z386,z3,z5,z9,z6]),(0,[z0,z1,z112,z3,z13,z9,z6]),(0,[z0,z1,z3,z387,z5,z9,z6]),(0,[z0,z1,z3,z111,z9,z6,z56])],[(0,[z7,z76,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z388,z9,z6]),(0,[z0,z1,z3,z389,z5,z9,z6]),(0,[z0,z1,z82,z3,z9,z248,z6]),(0,[z0,z1,z3,z390,z5,z9,z6])],[(0,[z0,z1,z3,z142,z5,z9,z6]),(0,[z0,z1,z3,z5,z391,z9,z6]),(0,[z18,z0,z1,z3,z4,z9,z6]),(0,[z22,z0,z1,z3,z9,z156,z6]),(0,[z0,z1,z392,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z9,z122,z6]),(0,[z0,z1,z3,z393,z5,z9,z6]),(0,[z394,z0,z1,z3,z5,z9,z6])],[(0,[z71,z0,z1,z3,z5,z9,z6]),(0,[z74,z0,z1,z3,z320,z9,z6]),(0,[z21,z22,z0,z1,z3,z9,z6])],[(0,[z0,z23,z1,z3,z9,z6,z56]),(0,[z0,z124,z1,z3,z5,z9,z61]),(0,[z18,z0,z1,z3,z42,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z395])],[(0,[z0,z1,z1,z3,z5,z9,z6]),(0,[z25,z0,z1,z3,z60,z9,z6]),(0,[z159,z22,z0,z1,z3,z9,z6]),(0,[z0,z100,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z9,z52,z6,z56]),(0,[z0,z1,z82,z3,z5,z9,z6]),(0,[z0,z396,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z9,z87,z6,z56])]],
   [[(0,[z74,z0,z88,z3,z5,z9,z6]),(0,[z0,z1,z3,z4,z20,z9,z6]),(0,[z0,z1,z3,z5,z9,z397,z6]),(0,[z0,z398,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z64,z5,z9,z6])],[(0,[z399,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z400,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z26,z6])],[(1,[z0,z1,z3,z263,z9,z6]),(1,[z0,z1,z3,z68,z9,z6])],[(0,[z0,z1,z401,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z402,z6])],[(1,[z0,z1,z403,z5,z9,z6]),(0,[z404,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z355,z9,z6])],[(0,[z0,z1,z3,z60,z9,z122,z6]),(0,[z0,z1,z3,z405,z5,z9,z6]),(0,[z0,z1,z3,z406,z5,z9,z6])],[(0,[z0,z1,z3,z65,z9,z6,z56]),(0,[z214,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z407,z9,z6])],[(0,[z0,z88,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z9,z138,z6]),(0,[z0,z1,z3,z5,z9,z6,z408]),(0,[z0,z1,z3,z358,z5,z9,z6]),(0,[z0,z347,z1,z3,z60,z9,z6])],[(0,[z74,z22,z0,z1,z3,z9,z6]),(0,[z22,z0,z1,z19,z3,z9,z6]),(0,[z18,z0,z1,z3,z9,z122,z6]),(0,[z224,z184,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z409,z6]),(0,[z175,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z410,z6]),(0,[z22,z0,z1,z3,z9,z52,z6]),(0,[z411,z7,z0,z1,z3,z9,z6]),(0,[z0,z100,z1,z3,z5,z9,z181]),(0,[z0,z81,z1,z3,z60,z9,z6]),(0,[z0,z133,z1,z3,z20,z9,z6]),(0,[z18,z0,z1,z3,z9,z6,z38]),(0,[z0,z1,z3,z5,z9,z412,z6]),(0,[z0,z413,z1,z3,z5,z9,z6]),(0,[z0,z1,z110,z3,z5,z9,z138])],[(0,[z7,z18,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z414,z9,z6]),(0,[z0,z1,z415,z3,z5,z9,z6])],[(0,[z74,z0,z1,z3,z5,z342,z6]),(0,[z0,z1,z416,z3,z5,z9,z6]),(0,[z0,z1,z3,z177,z9,z276,z6]),(0,[z0,z1,z3,z379,z32,z9,z6])],[(0,[z7,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z31,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z57,z6]),(0,[z0,z1,z3,z9,z26,z6,z56]),(0,[z0,z154,z1,z3,z5,z9,z6]),(0,[z0,z417,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z418,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z419,z6])],[(0,[z420,z0,z1,z3,z5,z9,z6])],[(0,[z74,z0,z1,z3,z348,z9,z6]),(0,[z74,z0,z1,z3,z32,z9,z6]),(1,[z0,z1,z3,z106,z9,z6]),(0,[z0,z39,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z421,z6])]],
   [[(0,[z422,z0,z1,z3,z5,z9,z6]),(0,[z76,z0,z1,z3,z5,z9,z57])],[(0,[z0,z100,z1,z3,z5,z351,z6]),(0,[z0,z1,z3,z269,z5,z9,z6]),(0,[z0,z1,z3,z423,z5,z9,z6]),(0,[z0,z59,z1,z3,z5,z97,z6])],[(0,[z0,z1,z78,z3,z32,z9,z6]),(0,[z126,z22,z0,z1,z3,z9,z6]),(0,[z0,z424,z1,z3,z5,z9,z6]),(0,[z292,z18,z0,z1,z3,z9,z6])],[(0,[z25,z0,z1,z82,z3,z9,z6]),(0,[z114,z0,z107,z1,z3,z5,z6]),(0,[z0,z1,z112,z3,z35,z9,z6]),(0,[z0,z1,z3,z106,z32,z9,z6])],[(1,[z0,z1,z3,z9,z6,z425]),(0,[z0,z1,z3,z5,z9,z6,z426])],[],[(0,[z0,z1,z427,z3,z5,z9,z6]),(0,[z7,z0,z81,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z65,z9,z6]),(0,[z28,z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z120,z60,z9,z6])],[(0,[z428,z0,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z9,z276,z6]),(0,[z0,z133,z1,z3,z5,z9,z61]),(0,[z0,z227,z141,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z429,z6])],[(0,[z0,z1,z3,z5,z85,z9,z6]),(0,[z0,z100,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z13,z9,z6,z56]),(0,[z0,z1,z5,z65,z9,z138,z6])],[(0,[z0,z172,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z430,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z38,z56]),(0,[z0,z431,z1,z3,z20,z9,z6])],[(1,[z0,z1,z3,z432,z9,z6]),(0,[z46,z7,z0,z1,z3,z9,z6]),(0,[z0,z1,z433,z3,z5,z9,z6]),(0,[z0,z1,z3,z221,z5,z9,z6])],[(0,[z0,z1,z3,z13,z13,z9,z6])],[(0,[z0,z1,z434,z3,z5,z9,z6]),(0,[z22,z0,z1,z304,z3,z9,z6]),(0,[z0,z1,z3,z84,z5,z9,z6])],[(0,[z0,z81,z1,z82,z3,z9,z6]),(0,[z0,z107,z172,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z87,z6]),(1,[z0,z1,z3,z5,z6,z27]),(1,[z0,z1,z5,z9,z6,z121])],[(0,[z0,z1,z83,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z9,z6,z149]),(0,[z0,z1,z110,z3,z5,z9,z6]),(0,[z0,z1,z3,z435,z5,z9,z6]),(0,[z0,z161,z1,z3,z5,z9,z6])],[(0,[z74,z0,z1,z375,z5,z9,z6]),(0,[z0,z436,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z3,z84,z9,z6]),(0,[z0,z1,z3,z60,z65,z9,z6]),(0,[z0,z1,z3,z9,z6,z6,z56])]],
   [[(0,[z71,z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z437,z35,z9,z6]),(0,[z0,z1,z3,z35,z9,z156,z6])],[(1,[z71,z88,z3,z5,z9,z6]),(0,[z76,z0,z1,z3,z5,z9,z156]),(1,[z0,z1,z3,z197,z9,z6])],[(0,[z22,z0,z1,z3,z111,z9,z6]),(0,[z63,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z438,z9,z6]),(0,[z0,z1,z82,z3,z60,z9,z6]),(1,[z0,z59,z1,z5,z9,z38]),(0,[z0,z439,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z6,z440]),(1,[z7,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z122,z6]),(1,[z0,z1,z3,z5,z9,z441]),(0,[z184,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z151,z5,z9,z6])],[(0,[z22,z0,z124,z1,z3,z9,z6]),(0,[z22,z0,z1,z3,z9,z6,z14]),(0,[z63,z0,z1,z3,z69,z9,z6]),(0,[z0,z1,z3,z5,z9,z212,z6]),(0,[z0,z141,z1,z3,z5,z50,z6])],[(0,[z0,z1,z3,z5,z442,z9,z6]),(0,[z0,z1,z3,z443,z5,z9,z6])],[(0,[z0,z1,z78,z3,z30,z9,z6]),(0,[z0,z1,z3,z5,z9,z182,z6])],[(0,[z444,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z445,z6]),(0,[z18,z0,z23,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z5,z9,z56]),(0,[z0,z1,z3,z5,z9,z446,z6])],[(0,[z447,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z5,z9,z182]),(0,[z0,z39,z1,z3,z35,z9,z6]),(0,[z0,z1,z5,z65,z9,z276,z6])],[(0,[z72,z22,z0,z1,z3,z9,z6]),(0,[z114,z0,z141,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z9,z6,z448]),(0,[z0,z81,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z449,z6]),(0,[z224,z0,z1,z3,z9,z6,z56])],[(0,[z11,z71,z0,z3,z5,z9,z6]),(0,[z0,z450,z1,z3,z5,z9,z6]),(0,[z0,z88,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z106,z50,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z451]),(0,[z0,z1,z110,z3,z5,z9,z38]),(0,[z0,z1,z3,z407,z5,z9,z6])],[(0,[z74,z1,z19,z3,z5,z9,z6]),(0,[z0,z1,z3,z35,z9,z138,z6]),(0,[z0,z1,z3,z42,z32,z9,z6]),(0,[z0,z1,z303,z3,z5,z9,z6])],[(0,[z7,z0,z1,z3,z9,z156,z6]),(0,[z0,z1,z3,z385,z65,z9,z6])],[(1,[z452,z0,z1,z3,z9,z6]),(1,[z0,z1,z3,z5,z9,z453]),(0,[z0,z1,z3,z35,z9,z52,z6]),(0,[z0,z1,z82,z3,z9,z454,z6]),(0,[z455,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z456,z5,z9,z6])],[(0,[z11,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z299,z5,z9,z6])],[(0,[z0,z1,z82,z3,z31,z9,z6]),(0,[z0,z141,z39,z1,z3,z5,z6])]],
   [[(0,[z72,z0,z1,z3,z32,z9,z6]),(0,[z22,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z208,z5,z9,z6]),(0,[z0,z133,z3,z5,z9,z6,z61])],[(0,[z0,z1,z457,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z412,z6])],[(0,[z0,z458,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z206,z9,z6]),(0,[z0,z141,z1,z3,z5,z9,z6])],[(1,[z256,z0,z1,z3,z9,z6])],[(0,[z71,z0,z1,z82,z3,z9,z6]),(0,[z0,z459,z1,z3,z5,z9,z6]),(0,[z0,z460,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z9,z6,z53])],[(0,[z11,z0,z1,z3,z32,z9,z6]),(0,[z0,z1,z112,z3,z20,z9,z6]),(0,[z0,z461,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z462,z6]),(1,[z0,z1,z3,z5,z6,z89]),(0,[z0,z1,z3,z5,z57,z6,z89]),(0,[z0,z1,z3,z120,z5,z9,z6]),(0,[z0,z1,z3,z463,z5,z9,z6]),(0,[z0,z1,z82,z82,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z6,z55]),(0,[z28,z0,z1,z3,z5,z9,z6])],[(0,[z22,z0,z1,z3,z32,z9,z6]),(0,[z7,z0,z1,z3,z9,z138,z6]),(0,[z0,z1,z3,z35,z296,z9,z6])],[(0,[z7,z0,z1,z19,z3,z9,z6]),(0,[z0,z1,z3,z5,z464,z9,z6]),(1,[z0,z1,z3,z5,z97,z6])],[(0,[z7,z0,z1,z3,z9,z52,z6])],[],[(0,[z0,z1,z3,z35,z9,z276,z6]),(0,[z18,z0,z59,z1,z3,z9,z6])],[(0,[z0,z3,z321,z4,z5,z9,z6]),(0,[z22,z0,z1,z3,z367,z9,z6]),(0,[z0,z23,z1,z3,z20,z9,z6])],[(0,[z0,z1,z3,z60,z85,z9,z6]),(0,[z0,z1,z3,z60,z9,z6,z53]),(0,[z0,z1,z3,z5,z65,z9,z6])],[(0,[z0,z88,z1,z82,z3,z9,z6]),(0,[z193,z25,z0,z1,z3,z9,z6])],[(0,[z0,z1,z78,z12,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z465,z6]),(0,[z0,z59,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z84,z60,z9,z6])]],
   [[(0,[z0,z1,z19,z3,z32,z9,z6]),(0,[z18,z0,z1,z3,z85,z9,z6]),(0,[z18,z0,z1,z3,z9,z6,z53]),(0,[z466,z0,z1,z3,z5,z9,z6]),(1,[z168,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z9,z248,z6]),(0,[z0,z1,z3,z5,z9,z6,z467])],[(0,[z0,z1,z427,z3,z4,z5,z9]),(0,[z0,z1,z3,z13,z9,z6,z38]),(0,[z0,z1,z110,z3,z60,z9,z6]),(0,[z0,z1,z3,z9,z156,z6,z56]),(0,[z0,z161,z1,z3,z60,z9,z6])],[(0,[z0,z59,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z468,z6])],[(0,[z0,z469,z1,z3,z5,z9,z6]),(1,[z0,z81,z3,z13,z9,z6]),(0,[z420,z18,z0,z1,z3,z9,z6]),(0,[z18,z0,z1,z3,z9,z248,z6]),(0,[z0,z1,z3,z9,z248,z6,z56]),(1,[z0,z1,z3,z209,z9,z6])],[(0,[z0,z23,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z60,z5,z9,z6])],[(0,[z63,z0,z1,z3,z60,z9,z6])],[(0,[z184,z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z3,z35,z111,z9,z6])],[(0,[z7,z0,z1,z3,z9,z276,z6]),(0,[z0,z1,z3,z5,z9,z470,z6]),(0,[z0,z1,z110,z5,z9,z138,z6])],[(0,[z0,z1,z3,z5,z194,z9,z6]),(0,[z0,z1,z3,z35,z9,z6,z14]),(1,[z0,z1,z3,z77,z9,z6]),(0,[z0,z1,z3,z206,z5,z9,z87])],[(0,[z22,z0,z107,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z338,z9,z6])],[(0,[z184,z0,z59,z1,z3,z5,z9]),(0,[z0,z133,z124,z3,z5,z9,z6]),(0,[z471,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z472,z3,z20,z9,z6]),(0,[z0,z39,z1,z3,z20,z9,z6]),(0,[z0,z1,z473,z3,z5,z9,z6])],[(0,[z0,z1,z3,z9,z156,z6,z189])],[(0,[z76,z0,z124,z1,z3,z5,z9]),(0,[z0,z341,z1,z3,z5,z9,z6]),(0,[z0,z474,z1,z3,z5,z9,z6]),(0,[z475,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z206,z9,z6,z56])],[(0,[z74,z7,z0,z1,z3,z9,z6]),(0,[z452,z0,z1,z3,z4,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z476]),(0,[z0,z1,z3,z5,z9,z477,z6])],[(0,[z22,z0,z1,z3,z50,z9,z6]),(0,[z0,z1,z3,z5,z361,z9,z6]),(0,[z478,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z479,z5,z9,z6])],[(0,[z7,z0,z1,z3,z84,z9,z6]),(0,[z0,z1,z3,z5,z480,z9,z6]),(0,[z0,z1,z3,z206,z13,z9,z6]),(1,[z0,z1,z3,z9,z6,z94]),(1,[z0,z1,z472,z3,z9,z6]),(0,[z0,z481,z1,z3,z5,z9,z6])]],
   [[(0,[z22,z0,z1,z3,z9,z6,z290]),(0,[z22,z0,z1,z3,z12,z9,z6]),(0,[z22,z0,z1,z110,z3,z9,z6]),(0,[z0,z1,z3,z5,z482,z9,z6])],[(1,[z0,z1,z186,z3,z9,z6]),(0,[z0,z1,z3,z346,z5,z9,z6]),(0,[z0,z1,z3,z385,z5,z9,z6])],[(0,[z22,z0,z1,z78,z3,z9,z6]),(0,[z7,z0,z1,z3,z111,z9,z6]),(0,[z0,z483,z1,z3,z5,z9,z6])],[(0,[z484,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z9,z6,z113]),(0,[z0,z1,z3,z32,z9,z9,z6])],[(0,[z193,z7,z0,z1,z3,z9,z6]),(0,[z7,z0,z124,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z9,z6,z14]),(0,[z0,z1,z3,z9,z6,z56,z56])],[(0,[z1,z78,z3,z4,z5,z9,z6]),(0,[z22,z0,z100,z1,z3,z9,z6]),(0,[z0,z1,z3,z13,z9,z87,z6]),(0,[z0,z1,z3,z5,z9,z6,z34]),(0,[z0,z1,z110,z82,z3,z9,z6]),(0,[z0,z141,z1,z3,z60,z9,z6])],[(0,[z0,z1,z3,z5,z485,z9,z6]),(0,[z0,z1,z3,z486,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z487]),(0,[z0,z1,z82,z3,z9,z156,z6])],[(1,[z41,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z488]),(0,[z18,z63,z0,z1,z3,z9,z6])],[(0,[z18,z11,z0,z1,z3,z9,z6]),(0,[z0,z489,z1,z3,z5,z9,z6])],[(1,[z0,z349,z1,z3,z5,z9]),(0,[z63,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z16,z110,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z51])],[(0,[z184,z0,z1,z82,z3,z9,z6]),(0,[z48,z0,z1,z3,z60,z9,z6])],[(0,[z0,z1,z3,z5,z9,z6,z53]),(1,[z184,z1,z3,z5,z9,z57]),(0,[z0,z59,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z35,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z156,z61])],[(0,[z0,z124,z1,z3,z5,z9,z6]),(1,[z0,z39,z1,z3,z5,z14]),(0,[z0,z1,z3,z5,z9,z6,z490])],[(0,[z0,z23,z1,z3,z35,z9,z6]),(0,[z0,z1,z491,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z55]),(1,[z0,z1,z3,z9,z6,z139])],[(0,[z0,z1,z3,z5,z492,z9,z6]),(0,[z0,z1,z3,z8,z9,z6,z56]),(0,[z256,z0,z1,z3,z5,z9,z6]),(0,[z323,z0,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z5,z344,z9,z6]),(1,[z0,z1,z3,z493,z9,z6]),(0,[z0,z1,z3,z5,z9,z248,z6])],[(0,[z0,z1,z3,z494,z5,z9,z6]),(0,[z22,z0,z141,z1,z3,z9,z6])]],
   [[(0,[z495,z0,z1,z3,z5,z9,z6]),(0,[z21,z71,z0,z1,z3,z9,z6]),(0,[z0,z1,z112,z78,z5,z9,z6]),(0,[z7,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z35,z367,z9,z6]),(0,[z0,z496,z1,z3,z5,z9,z6]),(0,[z279,z0,z1,z110,z3,z9,z6])],[(0,[z0,z1,z3,z8,z13,z9,z6]),(0,[z0,z1,z3,z13,z9,z26,z6]),(0,[z0,z1,z82,z3,z9,z138,z6])],[(0,[z74,z0,z112,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z5,z9,z6]),(0,[z0,z497,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z61,z56]),(0,[z0,z1,z498,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z499])],[(0,[z88,z1,z19,z3,z5,z9,z6]),(1,[z22,z1,z3,z8,z9,z6]),(0,[z76,z0,z1,z3,z5,z9,z14]),(0,[z0,z1,z3,z35,z393,z9,z6]),(0,[z0,z1,z82,z3,z9,z52,z6])],[(0,[z0,z1,z3,z5,z69,z9,z6]),(0,[z0,z1,z49,z3,z5,z65,z6]),(0,[z289,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z98,z6]),(1,[z0,z1,z3,z157,z9,z6]),(0,[z7,z0,z1,z3,z9,z500,z6]),(0,[z0,z1,z3,z501,z5,z9,z6]),(0,[z18,z0,z1,z3,z65,z9,z6])],[(0,[z63,z0,z1,z3,z5,z85,z6]),(0,[z0,z100,z1,z3,z438,z9,z6]),(0,[z0,z1,z3,z5,z111,z26,z6]),(0,[z0,z1,z3,z64,z50,z9,z6]),(1,[z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z9,z6,z139,z14])],[(0,[z25,z22,z0,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z441,z6]),(0,[z0,z1,z3,z376,z9,z276,z6]),(0,[z0,z1,z3,z60,z60,z9,z6])],[(0,[z0,z1,z3,z206,z35,z9,z6])],[(0,[z0,z1,z3,z502,z5,z9,z6]),(0,[z0,z141,z1,z82,z3,z9,z6]),(1,[z0,z1,z3,z9,z6,z91]),(0,[z0,z1,z3,z5,z379,z9,z6])],[(0,[z0,z503,z1,z3,z5,z9,z6]),(0,[z76,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z5,z9,z504,z6]),(0,[z18,z0,z1,z3,z60,z9,z6])],[(0,[z7,z0,z1,z301,z3,z9,z6]),(1,[z0,z1,z3,z221,z9,z6]),(1,[z0,z1,z3,z177,z9,z6]),(0,[z0,z1,z49,z3,z9,z6,z56])],[(0,[z7,z0,z1,z3,z367,z9,z6]),(0,[z0,z1,z3,z13,z9,z57,z6]),(0,[z0,z100,z1,z112,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z505]),(1,[z0,z227,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z506,z6]),(0,[z0,z1,z3,z5,z507,z9,z6]),(0,[z0,z1,z3,z9,z57,z6,z56]),(0,[z0,z1,z3,z12,z9,z6,z56])],[(0,[z25,z0,z1,z3,z32,z9,z6]),(0,[z0,z508,z1,z3,z5,z9,z6]),(0,[z0,z1,z49,z3,z13,z9,z6]),(0,[z48,z0,z1,z82,z3,z9,z6]),(0,[z0,z509,z1,z3,z5,z9,z276]),(1,[z289,z0,z1,z3,z9,z6])],[(0,[z76,z1,z3,z5,z9,z6,z53]),(0,[z0,z1,z3,z510,z5,z9,z6]),(0,[z0,z1,z3,z367,z9,z6,z56]),(0,[z0,z59,z1,z3,z5,z111,z9]),(0,[z0,z1,z511,z3,z5,z9,z6])]],
   [[(0,[z0,z512,z1,z3,z5,z9,z6]),(0,[z18,z0,z461,z1,z3,z9,z6]),(0,[z18,z0,z39,z1,z3,z9,z6]),(0,[z0,z1,z3,z513,z5,z9,z6]),(1,[z0,z1,z3,z9,z6,z189])],[(0,[z0,z1,z3,z5,z50,z122,z6]),(0,[z0,z1,z82,z3,z9,z276,z6])],[(1,[z0,z1,z3,z190,z9,z6]),(0,[z22,z1,z3,z5,z8,z9,z6]),(0,[z0,z1,z3,z367,z13,z9,z6]),(0,[z0,z1,z3,z35,z50,z9,z6]),(0,[z0,z59,z1,z5,z9,z6,z38]),(0,[z0,z1,z3,z514,z5,z9,z6])],[(0,[z515,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z516,z9,z6]),(1,[z0,z1,z3,z20,z32,z6]),(0,[z0,z1,z3,z5,z9,z6,z517])],[(0,[z0,z1,z3,z60,z31,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z56])],[(0,[z312,z0,z1,z3,z5,z9,z6]),(0,[z0,z133,z1,z3,z5,z9,z6])],[(0,[z7,z72,z0,z1,z3,z9,z6]),(1,[z159,z0,z1,z3,z9,z6]),(1,[z0,z3,z35,z13,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z61])],[(0,[z18,z0,z1,z3,z31,z9,z6]),(0,[z0,z1,z3,z518,z5,z9,z6]),(0,[z0,z112,z3,z12,z5,z9,z6]),(0,[z0,z1,z3,z5,z129,z9,z6])],[(0,[z0,z1,z3,z13,z85,z9,z6]),(0,[z76,z0,z1,z110,z3,z5,z9]),(0,[z0,z81,z1,z3,z32,z9,z6])],[(0,[z7,z0,z107,z1,z3,z9,z6]),(0,[z126,z184,z0,z1,z3,z9,z6]),(0,[z0,z1,z82,z3,z84,z9,z6])],[(0,[z48,z0,z1,z3,z5,z9,z6]),(0,[z519,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z520,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z9,z6]),(1,[z0,z1,z3,z329,z9,z6]),(0,[z0,z521,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z522])],[(0,[z114,z1,z3,z5,z9,z122,z6])],[(1,[z0,z1,z3,z354,z9,z6]),(0,[z0,z1,z3,z265,z5,z9,z6]),(0,[z0,z1,z82,z3,z111,z9,z6]),(0,[z0,z1,z3,z9,z6,z499,z56])],[(1,[z0,z1,z3,z9,z216,z6]),(0,[z0,z59,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z523])],[(0,[z7,z0,z1,z3,z50,z9,z6]),(0,[z0,z1,z82,z3,z9,z6,z14]),(0,[z0,z1,z3,z5,z9,z524,z276])],[(0,[z114,z0,z1,z3,z5,z111,z6]),(0,[z0,z1,z3,z5,z9,z143,z6]),(0,[z0,z525,z1,z3,z5,z9,z6]),(0,[z0,z124,z1,z3,z60,z9,z6])]],
   [[(0,[z0,z1,z3,z320,z5,z9,z6]),(0,[z71,z0,z88,z3,z5,z9,z6]),(0,[z7,z0,z1,z3,z12,z9,z6]),(0,[z7,z0,z1,z110,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z526]),(0,[z0,z1,z331,z3,z5,z9,z6]),(0,[z0,z1,z3,z527,z5,z9,z6])],[(0,[z0,z118,z1,z19,z3,z5,z9]),(0,[z0,z1,z3,z5,z9,z6,z528]),(0,[z0,z1,z3,z5,z9,z529,z6]),(0,[z0,z1,z3,z5,z9,z6,z149])],[(0,[z7,z0,z1,z78,z3,z9,z6]),(0,[z0,z23,z81,z3,z5,z9,z6]),(0,[z0,z530,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z531,z6]),(0,[z0,z319,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z13,z9,z122,z6]),(0,[z0,z532,z1,z3,z5,z9,z6])],[(0,[z7,z0,z1,z3,z68,z9,z6]),(0,[z0,z100,z1,z3,z5,z180,z6]),(0,[z533,z0,z1,z3,z5,z9,z6])],[(0,[z7,z0,z100,z1,z3,z9,z6]),(0,[z0,z431,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z60,z9,z87])],[(0,[z0,z1,z186,z3,z5,z9,z6]),(1,[z0,z1,z3,z155,z9,z6])],[(0,[z0,z1,z3,z534,z5,z9,z6]),(0,[z0,z1,z49,z3,z35,z9,z6]),(0,[z0,z1,z3,z20,z9,z205,z6])],[(0,[z18,z0,z81,z1,z3,z9,z6]),(1,[z0,z1,z3,z20,z248,z6])],[(0,[z0,z1,z3,z5,z9,z309,z6]),(0,[z63,z0,z1,z3,z5,z6,z14]),(0,[z0,z1,z42,z5,z367,z9,z6]),(0,[z0,z1,z3,z327,z5,z9,z6])],[(0,[z0,z535,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z206,z20,z9,z6])],[(0,[z0,z1,z403,z19,z5,z9,z6]),(1,[z0,z1,z3,z238,z9,z6]),(0,[z22,z0,z0,z1,z3,z9,z6]),(0,[z0,z536,z1,z3,z5,z9,z6]),(1,[z0,z1,z331,z3,z9,z6])],[(0,[z0,z141,z1,z3,z5,z276,z6]),(0,[z0,z1,z3,z379,z9,z6,z56])],[(0,[z0,z537,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z538,z5,z9,z6]),(0,[z0,z1,z3,z235,z5,z9,z6])],[(1,[z0,z1,z49,z5,z65,z6])],[(0,[z71,z0,z1,z3,z32,z9,z6]),(0,[z22,z0,z88,z1,z3,z9,z6]),(0,[z7,z25,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z4,z60,z9,z6]),(0,[z7,z0,z141,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z143,z6,z53])]],
   [[(0,[z74,z0,z1,z3,z9,z6,z56]),(0,[z0,z360,z1,z19,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z454,z6])],[(0,[z0,z325,z1,z3,z4,z5,z6]),(0,[z0,z539,z1,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z32,z9,z6]),(0,[z18,z0,z1,z3,z244,z9,z6]),(0,[z0,z396,z1,z3,z32,z9,z6])],[(0,[z0,z1,z78,z3,z157,z9,z6]),(0,[z0,z1,z3,z5,z9,z540,z6]),(0,[z0,z1,z3,z32,z9,z156,z6])],[(0,[z22,z71,z0,z1,z3,z9,z6]),(0,[z0,z326,z1,z3,z5,z9,z6]),(0,[z0,z1,z78,z3,z9,z6,z56]),(0,[z0,z172,z3,z5,z50,z9,z6]),(0,[z0,z124,z1,z82,z3,z9,z6])],[(0,[z0,z1,z3,z5,z541,z9,z6]),(0,[z0,z1,z3,z542,z13,z9,z6]),(0,[z0,z1,z491,z82,z3,z9,z6])],[(0,[z0,z1,z3,z543,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z544,z6]),(0,[z545,z0,z1,z3,z5,z9,z6]),(0,[z546,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z78,z3,z13,z9,z6]),(0,[z7,z0,z1,z3,z9,z6,z425]),(0,[z0,z1,z3,z5,z9,z547,z6]),(0,[z0,z548,z1,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z367,z9,z6])],[(0,[z549,z0,z1,z3,z5,z9,z6]),(0,[z550,z0,z1,z3,z5,z9,z6])],[(0,[z551,z0,z1,z3,z5,z9,z6]),(0,[z0,z133,z1,z3,z60,z9,z6])],[(0,[z0,z88,z1,z3,z32,z9,z6]),(0,[z0,z1,z552,z3,z5,z9,z6]),(0,[z0,z1,z3,z232,z5,z9,z6])],[(0,[z0,z553,z1,z3,z5,z9,z6]),(0,[z0,z172,z1,z3,z9,z6,z56]),(0,[z0,z202,z1,z3,z9,z6,z56])],[(0,[z0,z1,z3,z3,z5,z9,z6]),(0,[z0,z1,z554,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z9,z156,z6])],[(0,[z22,z0,z1,z112,z3,z9,z6]),(0,[z0,z555,z1,z3,z5,z9,z6]),(0,[z0,z1,z49,z3,z5,z26,z6]),(0,[z0,z1,z3,z5,z125,z9,z6]),(0,[z0,z556,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z557,z5,z9,z6])],[(0,[z0,z1,z558,z3,z5,z9,z6]),(0,[z0,z1,z3,z13,z65,z9,z6]),(1,[z33,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z138,z6])],[(0,[z0,z1,z3,z158,z5,z9,z6]),(0,[z0,z1,z131,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z559,z9,z6]),(0,[z0,z1,z3,z5,z9,z560,z6]),(0,[z0,z1,z3,z5,z561,z9,z6]),(0,[z0,z141,z1,z5,z9,z138,z6])],[(0,[z0,z1,z3,z32,z9,z52,z6])]],
   [[(0,[z0,z1,z3,z5,z9,z562,z6]),(0,[z0,z107,z1,z3,z9,z6,z56]),(0,[z0,z1,z82,z5,z367,z9,z6]),(0,[z0,z220,z1,z3,z9,z6,z56])],[(0,[z0,z1,z112,z3,z5,z9,z6]),(1,[z0,z1,z3,z140,z9,z6]),(0,[z0,z1,z3,z32,z50,z9,z6]),(0,[z0,z563,z1,z3,z5,z9,z6]),(0,[z0,z564,z1,z3,z5,z9,z6])],[(0,[z565,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z538,z9,z6])],[(0,[z0,z107,z1,z3,z13,z9,z6]),(0,[z566,z0,z1,z3,z5,z9,z6])],[(0,[z0,z141,z1,z49,z5,z9,z6]),(0,[z0,z1,z3,z5,z65,z6,z14])],[(0,[z7,z7,z0,z1,z3,z9,z6]),(0,[z11,z0,z1,z12,z5,z9,z6]),(1,[z0,z509,z1,z3,z5,z9])],[(0,[z0,z100,z1,z3,z5,z9,z6]),(0,[z0,z59,z1,z110,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z567]),(0,[z0,z1,z3,z60,z9,z138,z6])],[(0,[z0,z512,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z278,z5,z9,z6])],[(0,[z0,z1,z82,z3,z50,z9,z6]),(0,[z0,z1,z3,z60,z9,z52,z6]),(0,[z0,z1,z568,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z283,z9,z6])],[(0,[z7,z0,z1,z3,z502,z9,z6]),(0,[z114,z0,z172,z1,z3,z5,z6]),(0,[z184,z0,z1,z3,z5,z9,z53]),(0,[z0,z100,z1,z3,z73,z9,z6]),(0,[z0,z569,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z138,z6]),(0,[z0,z1,z49,z3,z20,z9,z6])],[(0,[z0,z1,z82,z3,z12,z9,z6]),(0,[z0,z1,z3,z5,z9,z570,z6])],[(0,[z571,z0,z1,z3,z5,z9,z6])],[(1,[z0,z1,z3,z13,z9,z6]),(0,[z0,z133,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z244,z9,z6]),(0,[z0,z1,z3,z259,z5,z9,z6]),(0,[z0,z1,z3,z327,z60,z9,z6])],[(0,[z572,z0,z1,z3,z5,z9,z6]),(0,[z63,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z276,z6]),(0,[z0,z1,z3,z60,z9,z573,z6])],[(0,[z184,z22,z0,z1,z3,z9,z6]),(0,[z114,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z437,z5,z9,z6]),(0,[z0,z1,z574,z3,z5,z9,z6]),(0,[z0,z141,z1,z5,z9,z276,z6]),(0,[z0,z1,z3,z84,z32,z9,z6])],[(0,[z0,z1,z3,z4,z5,z9,z6]),(0,[z0,z1,z78,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z453]),(0,[z0,z575,z1,z3,z5,z9,z6]),(0,[z48,z18,z0,z1,z3,z9,z6])]],
   [[(0,[z0,z1,z3,z9,z122,z6,z56]),(0,[z63,z0,z141,z1,z3,z5,z6]),(0,[z76,z0,z1,z3,z13,z9,z6]),(0,[z18,z76,z0,z1,z3,z9,z6]),(0,[z0,z1,z110,z3,z32,z9,z6])],[(0,[z72,z0,z1,z3,z9,z6,z56]),(0,[z114,z0,z1,z3,z13,z9,z6])],[(0,[z0,z1,z3,z5,z9,z576,z6]),(0,[z0,z1,z3,z20,z20,z9,z6])],[(0,[z0,z1,z3,z31,z5,z9,z6]),(0,[z0,z1,z3,z12,z13,z9,z6]),(0,[z33,z0,z1,z3,z5,z9,z6])],[(1,[z0,z360,z1,z3,z9,z6]),(0,[z63,z0,z1,z3,z32,z9,z6]),(0,[z0,z141,z1,z3,z5,z156,z6])],[(0,[z0,z1,z112,z4,z5,z9,z6]),(1,[z0,z1,z3,z494,z9,z6]),(0,[z184,z0,z1,z3,z32,z9,z6]),(0,[z577,z0,z1,z3,z5,z9,z6]),(0,[z0,z59,z141,z1,z5,z9,z6])],[(0,[z11,z0,z1,z3,z9,z6,z56]),(1,[z0,z1,z3,z5,z9,z181]),(0,[z0,z124,z1,z3,z269,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z578]),(0,[z0,z1,z3,z60,z9,z276,z6]),(0,[z0,z1,z472,z3,z5,z9,z6]),(0,[z0,z39,z1,z3,z5,z9,z6])],[],[(0,[z0,z1,z3,z579,z5,z9,z6]),(0,[z22,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z5,z9,z580,z6]),(1,[z0,z1,z110,z5,z9,z138]),(0,[z0,z1,z3,z32,z111,z9,z6])],[(0,[z0,z1,z3,z5,z581,z9,z6]),(0,[z0,z1,z3,z5,z9,z156,z6])],[(0,[z22,z0,z1,z3,z9,z6,z61]),(0,[z0,z1,z3,z20,z13,z9,z6]),(0,[z0,z1,z3,z32,z9,z6,z14])],[(0,[z7,z0,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z13,z9,z6,z53]),(0,[z44,z0,z1,z3,z35,z9,z6])],[(1,[z307,z0,z1,z5,z9,z6]),(0,[z25,z11,z0,z1,z5,z9,z6]),(0,[z0,z107,z1,z3,z35,z9,z6])],[(1,[z126,z0,z1,z3,z9,z6]),(0,[z0,z1,z186,z82,z3,z9,z6]),(0,[z0,z1,z3,z9,z276,z6,z56]),(0,[z0,z59,z1,z3,z5,z294,z6])],[(0,[z0,z349,z1,z19,z3,z5,z9]),(0,[z0,z326,z1,z3,z4,z5,z9]),(1,[z0,z1,z3,z5,z351,z6]),(0,[z0,z1,z3,z13,z9,z248,z6]),(0,[z0,z62,z1,z3,z5,z9,z6])],[(0,[z7,z0,z88,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z160]),(1,[z175,z0,z1,z3,z9,z6]),(1,[z0,z1,z3,z5,z344,z6]),(0,[z18,z18,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z582,z9,z6])]],
   [[(0,[z0,z1,z583,z3,z5,z9,z6]),(0,[z0,z124,z1,z3,z282,z9,z6]),(0,[z0,z1,z3,z5,z9,z584,z6]),(0,[z0,z1,z3,z585,z20,z9,z6])],[(0,[z371,z7,z0,z1,z3,z9,z6]),(1,[z63,z1,z3,z5,z85,z6]),(0,[z18,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z60,z111,z9,z6])],[(0,[z48,z22,z0,z1,z3,z9,z6]),(1,[z0,z1,z3,z586,z9,z6])],[(0,[z7,z71,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z268,z13,z9,z6]),(0,[z0,z509,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z9,z6,z14])],[(0,[z0,z537,z1,z19,z3,z5,z6]),(0,[z22,z0,z1,z3,z190,z9,z6]),(0,[z0,z1,z112,z3,z60,z9,z6]),(0,[z18,z0,z1,z3,z111,z9,z6]),(0,[z0,z141,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z138,z6])],[(1,[z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z35,z9,z6,z94]),(0,[z0,z59,z1,z3,z430,z9,z6]),(0,[z0,z1,z3,z5,z6,z27,z38])],[(0,[z0,z1,z3,z5,z587,z9,z6]),(1,[z0,z1,z3,z58,z9,z6]),(0,[z0,z1,z3,z5,z350,z57,z6]),(0,[z0,z1,z3,z5,z9,z52,z6]),(0,[z0,z1,z3,z5,z282,z9,z6]),(0,[z18,z0,z124,z1,z3,z9,z6]),(0,[z41,z0,z1,z82,z3,z9,z6]),(0,[z0,z588,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z589,z5,z9,z6])],[],[(0,[z0,z1,z3,z9,z531,z6,z38]),(0,[z279,z0,z1,z3,z9,z6,z56]),(0,[z0,z319,z1,z5,z9,z6,z14])],[(0,[z76,z0,z1,z3,z35,z9,z6]),(0,[z0,z100,z1,z3,z60,z9,z6]),(0,[z48,z0,z1,z3,z32,z9,z6])],[(0,[z63,z114,z1,z3,z5,z9,z6]),(0,[z114,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z590])],[(0,[z237,z0,z1,z3,z5,z9,z6]),(0,[z7,z0,z1,z3,z9,z80,z6]),(0,[z0,z1,z3,z5,z9,z573,z6])],[(1,[z74,z19,z3,z5,z9,z6]),(0,[z0,z1,z3,z591,z5,z9,z6]),(0,[z0,z1,z3,z20,z8,z9,z6]),(0,[z7,z0,z1,z112,z3,z9,z6]),(0,[z0,z1,z3,z12,z35,z9,z6])],[(0,[z592,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z32,z9,z6])],[(0,[z0,z88,z1,z3,z432,z9,z6]),(0,[z0,z59,z1,z3,z5,z9,z61]),(0,[z0,z59,z1,z5,z65,z9,z6])],[(0,[z114,z0,z1,z49,z3,z5,z6]),(0,[z0,z1,z3,z493,z5,z9,z6])]],
   [[(0,[z0,z1,z3,z593,z5,z9,z6]),(0,[z0,z1,z3,z5,z296,z9,z6])],[(0,[z0,z1,z3,z5,z9,z6,z594]),(0,[z0,z1,z78,z3,z20,z9,z6]),(0,[z0,z1,z595,z3,z5,z9,z6]),(1,[z0,z1,z3,z340,z9,z6]),(0,[z0,z107,z1,z3,z5,z26,z6]),(0,[z0,z1,z3,z5,z111,z50,z6]),(0,[z596,z0,z1,z3,z5,z9,z6])],[(0,[z41,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z597,z9,z6]),(0,[z0,z1,z3,z5,z9,z598,z6])],[(0,[z0,z1,z3,z20,z35,z9,z6])],[(0,[z292,z0,z1,z112,z3,z9,z6]),(1,[z0,z107,z3,z5,z26,z6]),(0,[z0,z1,z3,z5,z9,z276,z6])],[(0,[z76,z0,z1,z3,z340,z9,z6]),(0,[z0,z172,z1,z3,z140,z9,z6]),(0,[z0,z1,z3,z599,z5,z9,z6]),(0,[z0,z1,z3,z20,z42,z9,z6])],[(0,[z74,z0,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z600,z6]),(1,[z0,z1,z3,z353,z9,z6]),(0,[z0,z1,z3,z601,z5,z9,z6]),(0,[z0,z1,z3,z60,z32,z9,z6])],[],[(1,[z0,z1,z602,z3,z9,z6]),(0,[z0,z1,z112,z82,z3,z9,z6]),(0,[z0,z563,z1,z82,z3,z9,z6]),(0,[z603,z0,z1,z3,z5,z9,z6])],[(0,[z18,z0,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z206,z5,z9,z56]),(0,[z0,z39,z1,z3,z60,z9,z6])],[],[(0,[z452,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z427,z3,z5,z9]),(0,[z604,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z367,z9,z6])],[(0,[z0,z1,z3,z5,z9,z605,z6]),(0,[z0,z1,z606,z3,z5,z9,z6]),(0,[z184,z0,z1,z3,z5,z9,z57]),(0,[z0,z1,z3,z35,z9,z6,z56]),(0,[z0,z1,z3,z9,z6,z56,z467])],[(0,[z0,z1,z3,z5,z9,z6,z607]),(0,[z63,z0,z107,z1,z3,z5,z6]),(0,[z0,z100,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z608,z6])],[(0,[z0,z1,z3,z35,z9,z6,z61]),(0,[z0,z107,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z32,z40,z9,z6]),(1,[z0,z1,z3,z206,z9,z56])],[(0,[z0,z1,z3,z5,z609,z9,z6]),(0,[z22,z0,z172,z1,z3,z9,z6]),(0,[z0,z1,z110,z3,z5,z9,z52]),(0,[z0,z1,z3,z9,z52,z6,z34]),(0,[z0,z1,z3,z32,z9,z610,z6]),(0,[z0,z1,z3,z5,z111,z9,z6]),(0,[z0,z1,z611,z3,z5,z9,z6])]],
   [[(0,[z0,z612,z1,z3,z5,z9,z6]),(0,[z0,z613,z1,z3,z5,z9,z6]),(0,[z0,z172,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z20,z9,z6,z38])],[(0,[z0,z1,z614,z3,z5,z9,z6]),(0,[z0,z217,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z9,z156,z6]),(0,[z0,z1,z3,z5,z9,z6,z14])],[(0,[z71,z0,z112,z3,z5,z9,z6]),(0,[z615,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z616,z9,z6]),(0,[z617,z0,z1,z3,z5,z9,z6]),(0,[z618,z0,z1,z3,z5,z9,z6])],[],[(0,[z74,z11,z0,z3,z5,z9,z6]),(0,[z619,z0,z1,z3,z5,z9,z6]),(0,[z21,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z486,z5,z9,z6])],[(0,[z620,z0,z1,z3,z5,z9,z6])],[(0,[z0,z211,z1,z3,z5,z9,z6])],[(0,[z1,z3,z5,z85,z9,z122,z6]),(0,[z0,z1,z3,z5,z621,z9,z6]),(1,[z0,z1,z3,z20,z9,z6])],[(0,[z0,z622,z1,z3,z5,z9,z6]),(0,[z7,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z5,z85,z9,z441]),(0,[z33,z18,z0,z1,z3,z9,z6]),(1,[z0,z1,z219,z3,z9,z6])],[],[(0,[z7,z0,z1,z3,z9,z6,z61]),(0,[z0,z623,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z277,z3,z9,z6])],[(0,[z76,z0,z1,z3,z20,z9,z6]),(0,[z0,z23,z1,z3,z5,z9,z6]),(0,[z262,z0,z1,z3,z5,z9,z6])],[(0,[z624,z0,z1,z3,z5,z9,z6]),(0,[z114,z0,z1,z3,z20,z9,z6]),(0,[z184,z1,z3,z5,z9,z57,z6]),(1,[z0,z1,z3,z388,z9,z6])],[(0,[z18,z0,z1,z19,z3,z9,z6]),(0,[z0,z1,z625,z3,z5,z9,z6]),(0,[z184,z0,z1,z3,z5,z9,z156]),(0,[z0,z1,z3,z60,z50,z9,z6]),(0,[z0,z39,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z626,z6]),(0,[z0,z1,z3,z20,z5,z32,z6]),(0,[z0,z627,z1,z3,z5,z9,z6])],[(0,[z22,z0,z1,z3,z9,z264,z6]),(0,[z0,z1,z3,z12,z20,z9,z6]),(0,[z0,z124,z1,z3,z32,z9,z6]),(0,[z18,z0,z1,z3,z9,z52,z6])],[(0,[z74,z0,z1,z3,z35,z9,z6]),(0,[z25,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z42,z9,z6,z56]),(0,[z0,z628,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z235,z9,z138,z6])]],
   [[(0,[z0,z1,z3,z5,z629,z9,z6]),(0,[z630,z0,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z50,z9,z6]),(0,[z0,z133,z1,z3,z5,z313,z6]),(0,[z0,z1,z3,z493,z9,z52,z6]),(1,[z0,z1,z82,z367,z9,z6]),(0,[z0,z1,z3,z631,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z632,z6]),(0,[z0,z1,z5,z9,z138,z6,z38]),(0,[z256,z0,z1,z3,z32,z9,z6])],[(0,[z0,z1,z3,z5,z9,z633,z6]),(1,[z18,z0,z1,z82,z9,z6]),(0,[z0,z227,z1,z3,z20,z9,z6])],[(0,[z0,z1,z3,z5,z9,z500,z6]),(0,[z0,z1,z3,z5,z85,z9,z453]),(0,[z0,z1,z3,z42,z13,z9,z6]),(0,[z634,z0,z1,z3,z5,z9,z6]),(0,[z18,z0,z1,z110,z3,z9,z6]),(1,[z0,z1,z3,z635,z9,z6])],[(0,[z571,z22,z0,z1,z3,z9,z6]),(1,[z0,z1,z3,z423,z9,z6])],[(0,[z0,z1,z3,z5,z348,z9,z6]),(0,[z18,z0,z1,z78,z3,z9,z6]),(0,[z0,z1,z3,z13,z541,z9,z6]),(0,[z0,z1,z3,z5,z32,z9,z6]),(0,[z0,z1,z3,z20,z9,z87,z6]),(0,[z0,z1,z3,z636,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z637,z6]),(0,[z0,z1,z3,z5,z9,z313,z6]),(0,[z0,z1,z3,z117,z9,z6,z38]),(1,[z0,z1,z3,z355,z9,z6])],[(1,[z333,z0,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z207,z9,z6])],[(0,[z72,z0,z1,z3,z13,z9,z6]),(0,[z63,z1,z3,z5,z85,z9,z6]),(0,[z0,z1,z638,z3,z5,z9,z6]),(1,[z312,z0,z1,z3,z9,z6]),(0,[z0,z3,z5,z9,z52,z6,z61]),(0,[z0,z1,z3,z5,z9,z6,z225])],[(0,[z0,z23,z3,z35,z5,z9,z6]),(0,[z0,z1,z49,z3,z423,z9,z6]),(0,[z0,z1,z3,z5,z639,z9,z6])],[(0,[z0,z88,z1,z3,z263,z9,z6]),(0,[z0,z1,z3,z640,z5,z9,z6]),(0,[z0,z172,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z367,z9,z6]),(0,[z0,z1,z3,z5,z9,z641,z6]),(0,[z0,z1,z3,z635,z5,z9,z6]),(0,[z0,z1,z3,z601,z60,z9,z6])],[(0,[z0,z1,z49,z5,z65,z9,z6]),(0,[z0,z1,z219,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z642,z6])],[(0,[z11,z0,z1,z3,z13,z9,z6]),(0,[z18,z0,z1,z3,z9,z276,z6])],[(0,[z0,z1,z3,z643,z5,z9,z6]),(1,[z279,z0,z1,z3,z9,z6])],[(0,[z307,z0,z1,z19,z5,z9,z6]),(0,[z0,z1,z3,z4,z32,z9,z6]),(0,[z22,z0,z1,z3,z13,z9,z6])],[]],
   [[(0,[z0,z644,z1,z3,z5,z9,z6]),(0,[z72,z0,z1,z3,z494,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z102]),(0,[z0,z1,z3,z20,z9,z26,z6]),(0,[z645,z0,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z109,z9,z6]),(0,[z0,z1,z3,z20,z635,z9,z6])],[(0,[z114,z0,z1,z3,z5,z122,z6]),(0,[z184,z0,z1,z110,z3,z5,z9]),(0,[z0,z1,z3,z267,z5,z9,z6]),(0,[z0,z1,z3,z167,z5,z9,z6]),(0,[z0,z1,z3,z646,z5,z9,z6]),(0,[z18,z0,z141,z1,z3,z9,z6]),(1,[z0,z1,z3,z5,z111,z156])],[(0,[z159,z114,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z647,z5,z9,z6]),(0,[z0,z1,z3,z73,z5,z9,z6]),(0,[z0,z1,z3,z20,z5,z248,z6])],[],[(0,[z0,z1,z19,z3,z9,z6,z56]),(0,[z71,z88,z1,z3,z5,z9,z6]),(0,[z22,z0,z133,z1,z3,z9,z6]),(0,[z18,z0,z1,z3,z84,z9,z6]),(1,[z0,z1,z3,z376,z9,z6]),(0,[z0,z1,z3,z5,z9,z66,z6])],[(0,[z323,z0,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z49,z3,z9,z6]),(0,[z0,z1,z3,z58,z85,z9,z6])],[(0,[z0,z1,z3,z5,z9,z6,z249]),(0,[z63,z0,z1,z3,z5,z111,z6]),(0,[z0,z1,z3,z5,z9,z610,z6]),(0,[z0,z1,z3,z327,z111,z9,z6])],[(0,[z0,z1,z19,z3,z13,z9,z6]),(0,[z0,z133,z1,z3,z32,z9,z6])],[(0,[z0,z1,z3,z5,z9,z342,z6]),(0,[z0,z325,z1,z3,z5,z9,z6]),(0,[z63,z0,z1,z3,z354,z9,z6]),(0,[z0,z1,z3,z120,z9,z6,z61]),(0,[z159,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z648,z5,z9,z6])],[(1,[z0,z118,z1,z3,z5,z9]),(0,[z18,z0,z1,z3,z9,z6,z14]),(0,[z0,z1,z3,z5,z616,z9,z6])],[(1,[z323,z0,z1,z3,z9,z6]),(0,[z7,z184,z0,z1,z3,z9,z6]),(0,[z0,z172,z1,z3,z353,z9,z6]),(0,[z0,z310,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z20,z9,z57,z6]),(1,[z0,z217,z1,z3,z9,z6]),(1,[z0,z1,z3,z64,z9,z6]),(0,[z0,z1,z3,z42,z35,z9,z6]),(0,[z0,z1,z3,z5,z50,z9,z6])],[(0,[z0,z1,z3,z5,z50,z85,z6]),(0,[z17,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z649]),(1,[z0,z154,z1,z3,z5,z6])],[(0,[z0,z1,z3,z5,z9,z6,z290]),(0,[z0,z1,z3,z5,z650,z9,z6])],[(0,[z0,z23,z1,z3,z60,z9,z6]),(0,[z0,z172,z1,z3,z5,z26,z6])],[(0,[z7,z0,z172,z1,z3,z9,z6])]],
   [[(0,[z71,z0,z1,z3,z9,z6,z56]),(0,[z0,z1,z651,z3,z5,z9,z6]),(0,[z72,z0,z1,z3,z35,z9,z6]),(0,[z22,z0,z1,z3,z8,z9,z6]),(0,[z652,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z653]),(1,[z0,z1,z3,z9,z6,z499]),(0,[z0,z627,z1,z3,z60,z9,z6])],[(0,[z74,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z9,z6,z395,z56])],[(0,[z11,z0,z1,z3,z586,z9,z6]),(0,[z0,z1,z82,z3,z9,z6,z56]),(0,[z654,z0,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z53,z61]),(1,[z0,z1,z3,z438,z9,z6])],[(0,[z0,z1,z3,z5,z9,z655,z6]),(0,[z0,z1,z82,z3,z9,z6,z61]),(0,[z0,z1,z656,z3,z5,z9,z6])],[(0,[z18,z22,z0,z1,z3,z9,z6]),(0,[z11,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z657,z5,z9,z6]),(0,[z0,z1,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z162,z6])],[(0,[z0,z1,z403,z3,z5,z9,z6]),(0,[z224,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z658,z5,z9,z6]),(0,[z0,z1,z3,z5,z274,z9,z6]),(0,[z0,z659,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z524,z6]),(1,[z0,z1,z3,z60,z9,z56])],[(0,[z22,z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z3,z20,z85,z9,z6]),(0,[z0,z660,z1,z3,z5,z9,z6]),(1,[z44,z0,z1,z3,z9,z6]),(0,[z0,z59,z1,z3,z5,z9,z138]),(1,[z0,z1,z3,z379,z9,z6])],[(0,[z184,z0,z124,z1,z3,z5,z9]),(0,[z0,z107,z1,z3,z5,z9,z15]),(0,[z0,z1,z614,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z380])],[(0,[z22,z0,z1,z3,z42,z9,z6]),(0,[z0,z1,z3,z13,z581,z9,z6]),(0,[z0,z1,z3,z13,z9,z156,z6]),(0,[z619,z18,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z206,z60,z9,z6])],[(0,[z41,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z661,z6]),(0,[z0,z1,z3,z20,z9,z248,z6])],[(0,[z0,z1,z3,z406,z13,z9,z6]),(0,[z0,z172,z1,z3,z20,z9,z6])],[(0,[z0,z1,z3,z5,z9,z662,z6]),(0,[z270,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z155,z5,z9,z6])],[(0,[z0,z1,z3,z5,z122,z26,z6]),(1,[z0,z1,z3,z93,z9,z6]),(0,[z0,z124,z1,z3,z5,z9,z52]),(0,[z0,z663,z1,z3,z5,z9,z6]),(0,[z0,z39,z1,z3,z5,z6,z14])],[(0,[z0,z1,z664,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z111,z156,z6])],[(1,[z0,z1,z3,z119,z9,z6]),(0,[z665,z0,z1,z3,z5,z9,z6]),(0,[z0,z666,z1,z3,z5,z9,z6])]],
   [[(0,[z0,z1,z19,z3,z35,z9,z6]),(0,[z0,z192,z1,z3,z5,z9,z6]),(0,[z0,z107,z1,z3,z464,z9,z6]),(0,[z0,z1,z3,z5,z667,z9,z6])],[(0,[z0,z668,z1,z3,z5,z9,z6]),(1,[z0,z1,z3,z5,z9,z15]),(0,[z18,z0,z1,z3,z367,z9,z6]),(1,[z0,z1,z3,z5,z9,z524])],[(0,[z0,z1,z3,z20,z9,z122,z6]),(0,[z0,z1,z669,z3,z5,z9,z6]),(0,[z0,z1,z3,z35,z13,z9,z6]),(0,[z0,z23,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z670,z6]),(0,[z262,z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z60,z203,z9,z6])],[(1,[z0,z644,z1,z3,z5,z6]),(0,[z551,z22,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z425]),(0,[z76,z0,z1,z3,z119,z9,z6])],[(0,[z22,z0,z1,z3,z9,z6,z38]),(0,[z0,z1,z3,z13,z9,z138,z6])],[(0,[z0,z671,z1,z3,z5,z9,z6])],[(0,[z672,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z13,z9,z52,z6]),(0,[z673,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z674,z9,z6]),(0,[z0,z1,z3,z5,z9,z675,z6]),(0,[z0,z1,z3,z278,z9,z6,z14])],[(0,[z0,z1,z3,z5,z254,z9,z6]),(1,[z0,z3,z321,z5,z9,z6]),(0,[z0,z676,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z677,z9,z6]),(1,[z0,z1,z3,z5,z294,z6]),(0,[z0,z678,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z679,z9,z6]),(0,[z0,z1,z3,z5,z9,z680,z6])],[(0,[z0,z1,z3,z5,z432,z9,z6]),(0,[z0,z1,z3,z586,z5,z9,z6]),(1,[z0,z1,z3,z464,z9,z6])],[(0,[z333,z0,z1,z3,z5,z9,z6]),(0,[z22,z0,z1,z602,z3,z9,z6]),(0,[z0,z681,z1,z3,z5,z9,z6])],[(0,[z18,z72,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z332,z9,z6])],[(0,[z682,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z585,z5,z9,z6]),(0,[z0,z59,z1,z3,z5,z9,z6])],[(1,[z0,z1,z3,z5,z9,z75]),(0,[z0,z1,z3,z5,z9,z683,z6])],[(0,[z256,z7,z0,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z195,z9,z57,z6]),(0,[z0,z1,z1,z3,z35,z9,z6]),(0,[z18,z0,z107,z1,z3,z9,z6])],[(0,[z0,z1,z3,z684,z5,z9,z6]),(0,[z184,z0,z1,z3,z5,z9,z14]),(0,[z0,z1,z3,z64,z35,z9,z6]),(1,[z0,z1,z3,z430,z9,z6]),(0,[z0,z1,z3,z84,z9,z6,z56]),(0,[z0,z1,z3,z283,z5,z9,z6])]],
   [[(0,[z685,z0,z1,z3,z5,z9,z6]),(0,[z63,z0,z172,z1,z3,z5,z6]),(0,[z0,z1,z82,z3,z3,z9,z6]),(1,[z0,z1,z3,z9,z531,z6]),(0,[z0,z1,z3,z5,z9,z6,z686]),(0,[z0,z1,z3,z5,z197,z9,z6])],[(1,[z0,z1,z3,z5,z180,z6]),(0,[z0,z1,z3,z329,z13,z9,z6]),(0,[z0,z1,z687,z3,z5,z9,z6]),(0,[z0,z1,z110,z3,z9,z6,z56]),(0,[z0,z1,z3,z674,z32,z9,z6])],[(0,[z72,z0,z1,z3,z20,z9,z6])],[(0,[z0,z1,z112,z3,z32,z9,z6])],[(0,[z0,z1,z3,z35,z8,z9,z6]),(0,[z7,z0,z133,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z350,z9,z6]),(0,[z0,z1,z3,z13,z9,z276,z6]),(0,[z0,z1,z3,z5,z9,z6,z688]),(0,[z0,z1,z689,z3,z5,z9,z6])],[(0,[z0,z690,z1,z3,z5,z9,z6]),(0,[z25,z0,z1,z3,z13,z9,z6]),(0,[z7,z0,z1,z49,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z691]),(0,[z63,z0,z1,z3,z9,z6,z56]),(0,[z18,z0,z1,z3,z12,z9,z6]),(0,[z566,z0,z1,z3,z32,z9,z6])],[(1,[z0,z1,z3,z5,z9,z98]),(0,[z184,z0,z1,z3,z9,z6,z56]),(0,[z0,z692,z1,z3,z5,z9,z6]),(0,[z292,z0,z1,z3,z13,z9,z6]),(0,[z0,z133,z1,z3,z5,z9,z52]),(1,[z0,z141,z1,z5,z276,z6]),(0,[z0,z1,z3,z151,z9,z6,z56])],[(0,[z0,z644,z1,z19,z3,z5,z6]),(0,[z0,z1,z693,z3,z5,z9,z6]),(0,[z11,z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z5,z694,z9,z6]),(0,[z0,z1,z3,z20,z589,z9,z6]),(0,[z0,z695,z1,z3,z5,z9,z6])],[(0,[z572,z22,z0,z1,z3,z9,z6]),(0,[z22,z0,z1,z3,z9,z87,z6]),(0,[z63,z0,z1,z3,z13,z9,z6]),(0,[z0,z100,z1,z3,z32,z9,z6]),(0,[z696,z0,z1,z3,z5,z9,z6]),(0,[z0,z59,z1,z3,z5,z9,z38])],[(1,[z0,z1,z3,z194,z9,z6]),(0,[z22,z0,z1,z3,z20,z9,z6]),(0,[z411,z0,z1,z3,z5,z9,z6]),(0,[z144,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z111,z276,z6]),(0,[z0,z1,z3,z206,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z173])],[(0,[z697,z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z602,z3,z5,z9,z6]),(0,[z18,z0,z100,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z698,z6])],[(0,[z0,z1,z3,z5,z699,z9,z6]),(1,[z25,z1,z4,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z6,z700]),(0,[z0,z1,z3,z542,z5,z9,z6]),(0,[z0,z1,z3,z35,z35,z9,z6]),(0,[z0,z1,z701,z3,z5,z9,z6])],[(0,[z11,z0,z1,z3,z388,z9,z6]),(0,[z0,z702,z1,z3,z5,z9,z6]),(0,[z0,z81,z1,z3,z9,z6,z56]),(0,[z0,z1,z3,z5,z9,z6,z703]),(0,[z0,z1,z3,z20,z65,z9,z6])],[(0,[z0,z1,z3,z375,z5,z9,z6]),(0,[z150,z0,z1,z3,z5,z9,z6]),(0,[z0,z704,z1,z3,z5,z9,z6])],[(1,[z0,z537,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z705,z9,z6]),(0,[z18,z0,z1,z112,z3,z9,z6]),(0,[z0,z3,z5,z50,z9,z26,z6]),(0,[z0,z1,z3,z5,z706,z9,z6]),(0,[z0,z1,z303,z3,z9,z6,z56])],[(0,[z0,z81,z1,z3,z13,z9,z6]),(0,[z0,z1,z3,z13,z111,z9,z6]),(1,[z0,z1,z3,z361,z9,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z3,z5,z707,z6]),(0,[z654,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z6,z708,z56]),(0,[z0,z39,z1,z3,z5,z14])],[(0,[z452,z25,z1,z4,z9,z6]),(0,[z0,z325,z1,z427,z3,z5]),(0,[z18,z0,z1,z3,z350,z6]),(0,[z0,z509,z1,z3,z32,z9])],[(0,[z0,z709,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z710]),(0,[z1,z3,z31,z711,z9,z6]),(0,[z0,z1,z3,z9,z6,z712]),(0,[z0,z1,z110,z5,z9,z123])],[(0,[z0,z1,z3,z713,z9,z6]),(0,[z0,z1,z3,z5,z9,z714]),(0,[z0,z1,z82,z3,z350,z6]),(0,[z0,z1,z3,z715,z9,z6])],[(0,[z54,z0,z1,z602,z9,z6]),(0,[z193,z310,z1,z3,z9,z6]),(0,[z0,z1,z5,z9,z6,z121])],[(0,[z0,z1,z3,z320,z342,z6]),(0,[z0,z1,z3,z716,z9,z6]),(0,[z0,z1,z3,z5,z717,z6]),(0,[z0,z161,z1,z65,z9,z6]),(0,[z0,z1,z3,z718,z9,z6])],[(0,[z18,z0,z1,z3,z9,z453]),(0,[z1,z3,z5,z9,z6,z719]),(0,[z0,z1,z3,z20,z86,z6])],[(0,[z0,z1,z3,z720,z254,z6]),(0,[z0,z1,z3,z721,z9,z6])],[(0,[z0,z1,z3,z722,z9,z6]),(0,[z0,z1,z3,z723,z9,z6]),(0,[z0,z1,z82,z3,z9,z453]),(0,[z0,z100,z724,z5,z9,z6]),(0,[z0,z1,z3,z725,z9,z6])],[(0,[z0,z1,z3,z157,z9,z6]),(0,[z0,z277,z112,z3,z9,z6]),(0,[z0,z1,z3,z9,z726,z6]),(0,[z0,z1,z3,z727,z9,z6])],[(0,[z0,z1,z2,z3,z35,z6]),(0,[z0,z1,z3,z9,z6,z728]),(0,[z0,z1,z3,z9,z6,z729]),(0,[z0,z319,z39,z1,z3,z5])],[(0,[z0,z1,z3,z5,z730,z6]),(0,[z22,z0,z319,z1,z9,z6]),(0,[z731,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z732])],[(0,[z733,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z734,z9,z6]),(0,[z0,z1,z735,z3,z9,z6]),(0,[z0,z1,z3,z60,z9,z736])],[],[(0,[z0,z1,z3,z350,z6,z160]),(0,[z0,z3,z109,z35,z9,z6]),(0,[z0,z1,z3,z313,z6,z56]),(0,[z0,z1,z3,z737,z9,z6])],[(0,[z0,z1,z5,z9,z6,z738]),(0,[z25,z1,z238,z4,z9,z6]),(0,[z0,z1,z3,z35,z9,z181]),(0,[z0,z1,z3,z5,z739,z6]),(0,[z0,z1,z740,z3,z9,z6]),(0,[z0,z1,z3,z221,z9,z6]),(0,[z0,z1,z5,z9,z6,z741])],[(0,[z0,z1,z3,z320,z254,z6]),(0,[z742,z0,z1,z3,z9,z6]),(0,[z0,z227,z1,z3,z9,z6]),(0,[z0,z319,z1,z82,z9,z6])],[(0,[z0,z1,z3,z9,z6,z743]),(0,[z0,z744,z1,z3,z9,z6]),(0,[z114,z1,z3,z122,z6,z56]),(0,[z0,z1,z3,z5,z745,z6])],[(0,[z0,z1,z3,z5,z746,z6]),(0,[z747,z0,z1,z3,z9,z6])],[(0,[z126,z0,z1,z3,z9,z309]),(0,[z0,z1,z3,z5,z748,z6]),(0,[z749,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z442,z156]),(0,[z0,z1,z3,z9,z750,z6]),(0,[z289,z1,z3,z9,z6,z249])],[(0,[z0,z107,z3,z13,z26,z6]),(0,[z0,z1,z3,z9,z6,z189])],[(0,[z0,z1,z403,z751,z9,z6]),(0,[z752,z0,z1,z3,z9,z6]),(0,[z0,z663,z1,z82,z9,z6]),(0,[z0,z1,z49,z423,z65,z6])],[(0,[z0,z1,z3,z125,z97,z6]),(0,[z0,z1,z3,z151,z379,z6])],[(0,[z0,z1,z3,z348,z342,z6]),(0,[z0,z644,z360,z1,z3,z6]),(0,[z0,z325,z1,z3,z13,z6]),(0,[z0,z326,z1,z3,z13,z9]),(0,[z0,z724,z12,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z753])],[(0,[z0,z1,z3,z754,z9,z6]),(0,[z0,z1,z3,z5,z111,z445]),(0,[z0,z1,z3,z755,z9,z6]),(0,[z0,z1,z3,z756,z9,z6])],[(0,[z0,z1,z3,z757,z9,z6]),(0,[z0,z100,z112,z9,z6,z56]),(0,[z0,z1,z3,z9,z6,z758]),(0,[z0,z59,z1,z117,z9,z38])],[(0,[z0,z118,z1,z3,z9,z56]),(0,[z759,z0,z1,z3,z9,z6]),(0,[z0,z107,z3,z40,z9,z6]),(0,[z0,z319,z1,z278,z9,z6])],[(0,[z760,z0,z1,z375,z9,z6]),(0,[z0,z1,z761,z3,z9,z6])],[(0,[z234,z22,z1,z3,z9,z6]),(0,[z762,z0,z1,z3,z9,z6]),(0,[z0,z1,z763,z3,z5,z9])],[(0,[z0,z349,z1,z3,z60,z9]),(0,[z0,z764,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z765,z6]),(0,[z0,z1,z3,z9,z766,z6]),(0,[z0,z1,z3,z767,z9,z6]),(0,[z0,z768,z1,z3,z5,z6]),(0,[z0,z1,z3,z769,z9,z6])],[(0,[z0,z1,z770,z3,z9,z6]),(0,[z0,z1,z3,z13,z9,z524]),(0,[z0,z1,z3,z20,z419,z6])],[(0,[z0,z1,z3,z771,z9,z6])]],
   [[(0,[z0,z1,z3,z772,z9,z6]),(0,[z0,z1,z3,z354,z9,z6]),(0,[z0,z1,z3,z773,z9,z6]),(0,[z0,z1,z3,z774,z13,z6]),(0,[z0,z1,z3,z9,z775,z6]),(0,[z0,z1,z3,z776,z9,z6]),(0,[z0,z1,z3,z177,z9,z524])],[(0,[z0,z1,z3,z9,z6,z777]),(0,[z0,z1,z3,z9,z6,z778]),(0,[z0,z1,z3,z9,z6,z779])],[(0,[z0,z1,z3,z348,z254,z6]),(0,[z1,z3,z780,z5,z9,z6]),(0,[z781,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z782])],[(0,[z7,z1,z3,z599,z9,z6]),(0,[z0,z1,z3,z783,z9,z6]),(0,[z0,z133,z3,z32,z9,z61]),(0,[z0,z319,z39,z1,z5,z6])],[(0,[z0,z1,z3,z13,z294,z6])],[(0,[z184,z0,z1,z3,z784,z6]),(0,[z0,z1,z3,z9,z6,z785])],[(0,[z0,z537,z1,z403,z5,z6]),(0,[z0,z1,z3,z786,z9,z6])],[(0,[z0,z1,z375,z5,z342,z6]),(0,[z0,z1,z3,z787,z9,z6]),(1,[z0,z1,z3,z788,z6])],[(0,[z1,z789,z3,z5,z9,z6]),(1,[z790,z1,z3,z9,z6]),(0,[z0,z59,z1,z5,z111,z65])],[(0,[z0,z1,z3,z5,z9,z791]),(0,[z0,z1,z2,z3,z6,z56]),(0,[z0,z141,z1,z5,z792,z6])],[(0,[z0,z81,z3,z13,z9,z6]),(0,[z0,z1,z3,z209,z9,z6]),(0,[z0,z1,z3,z155,z9,z6]),(0,[z0,z1,z3,z793,z9,z6])],[(0,[z0,z1,z375,z348,z9,z6]),(0,[z0,z100,z651,z5,z9,z6]),(0,[z22,z0,z107,z3,z26,z6]),(0,[z0,z1,z3,z9,z181,z56])],[(0,[z25,z0,z1,z131,z9,z6]),(0,[z22,z0,z154,z1,z3,z6]),(0,[z0,z1,z82,z647,z9,z6]),(0,[z0,z1,z794,z3,z9,z6]),(0,[z0,z1,z3,z795,z9,z6])],[(0,[z0,z537,z1,z3,z35,z6]),(0,[z0,z1,z3,z796,z9,z6]),(0,[z0,z107,z3,z35,z26,z6]),(0,[z0,z1,z3,z9,z87,z91])],[(0,[z333,z0,z3,z20,z9,z6]),(0,[z0,z1,z427,z3,z238,z9]),(0,[z0,z1,z3,z9,z6,z797]),(0,[z0,z1,z3,z13,z180,z6])],[(0,[z0,z1,z331,z3,z9,z6]),(0,[z0,z1,z3,z77,z9,z6])],[(0,[z0,z1,z3,z798,z9,z6]),(0,[z0,z1,z49,z3,z355,z6])],[(0,[z0,z644,z99,z1,z3,z6]),(0,[z0,z1,z3,z5,z9,z799]),(0,[z0,z1,z3,z195,z6,z89])],[(0,[z0,z1,z3,z800,z9,z6]),(0,[z0,z1,z303,z4,z9,z6])],[(0,[z18,z0,z3,z321,z9,z6]),(0,[z7,z1,z3,z9,z146,z6]),(0,[z0,z801,z1,z3,z9,z6]),(0,[z0,z141,z1,z328,z5,z6]),(0,[z0,z1,z3,z13,z802,z6]),(0,[z0,z141,z1,z13,z276,z6]),(0,[z0,z1,z3,z5,z313,z52]),(0,[z0,z1,z3,z803,z9,z6])],[(0,[z804,z0,z1,z3,z9,z6])],[(0,[z0,z1,z805,z5,z9,z6]),(0,[z25,z1,z4,z9,z6,z56]),(0,[z0,z1,z3,z806,z9,z6]),(0,[z0,z141,z1,z177,z276,z6])],[(0,[z0,z1,z807,z3,z9,z6]),(0,[z0,z1,z472,z42,z9,z6]),(0,[z808,z0,z1,z3,z9,z6])],[(0,[z809,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z810]),(0,[z0,z1,z3,z9,z6,z811]),(0,[z0,z1,z3,z35,z9,z524])],[(0,[z25,z1,z4,z13,z9,z6]),(0,[z0,z1,z3,z9,z6,z812])],[(0,[z0,z813,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z9,z814]),(0,[z0,z815,z1,z3,z9,z6]),(0,[z0,z154,z1,z110,z3,z5]),(0,[z0,z1,z3,z20,z111,z156])],[(0,[z7,z25,z1,z4,z9,z6]),(0,[z0,z124,z583,z3,z5,z9]),(0,[z0,z1,z3,z816,z9,z6])],[],[(0,[z0,z1,z3,z817,z9,z6]),(0,[z0,z1,z3,z9,z6,z818]),(0,[z0,z1,z3,z819,z9,z6]),(0,[z0,z1,z820,z9,z6,z61])],[(0,[z0,z1,z3,z35,z294,z6]),(0,[z0,z59,z141,z39,z1,z5]),(0,[z0,z1,z3,z821,z9,z6]),(0,[z0,z1,z3,z151,z111,z6])],[(0,[z28,z1,z3,z9,z6,z53]),(0,[z0,z1,z3,z822,z9,z6])],[(0,[z0,z1,z3,z9,z823,z6]),(0,[z824,z0,z1,z3,z9,z6]),(0,[z0,z1,z49,z65,z6,z56]),(0,[z0,z1,z3,z32,z6,z686])]],
   [[(0,[z0,z1,z825,z5,z9,z6]),(0,[z25,z613,z1,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z826]),(0,[z0,z1,z3,z827,z9,z6]),(0,[z0,z1,z3,z828,z9,z6])],[(0,[z0,z1,z3,z829,z5,z9]),(0,[z0,z59,z1,z557,z5,z9])],[(0,[z0,z1,z3,z830,z9,z6])],[(0,[z0,z831,z3,z5,z9,z6]),(0,[z0,z1,z3,z68,z276,z6]),(0,[z0,z1,z3,z832,z9,z6]),(0,[z0,z59,z154,z1,z3,z5])],[(0,[z0,z1,z49,z684,z5,z6]),(0,[z0,z1,z3,z833,z9,z6])],[(0,[z0,z1,z3,z834,z9,z6]),(0,[z0,z1,z3,z140,z9,z6]),(0,[z0,z1,z3,z493,z9,z6]),(0,[z0,z1,z3,z835,z9,z6])],[(0,[z0,z1,z3,z836,z9,z6]),(0,[z0,z3,z321,z238,z9,z6]),(0,[z0,z1,z3,z837,z9,z6])],[(0,[z0,z1,z3,z5,z838,z6]),(0,[z0,z1,z3,z35,z180,z6]),(0,[z0,z3,z9,z6,z61,z499])],[(0,[z0,z1,z3,z5,z839,z6]),(0,[z0,z840,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z9,z212]),(0,[z0,z1,z82,z3,z745,z6]),(0,[z0,z1,z841,z3,z9,z6]),(0,[z279,z0,z1,z9,z6,z225])],[(0,[z0,z1,z3,z9,z6,z842]),(0,[z0,z3,z381,z13,z9,z6]),(0,[z843,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z6,z27,z844])],[(0,[z74,z19,z3,z5,z9,z75]),(0,[z22,z1,z3,z8,z9,z6]),(0,[z7,z0,z1,z845,z9,z6]),(0,[z7,z0,z1,z3,z846,z6])],[(0,[z0,z1,z3,z847,z9,z6]),(0,[z0,z1,z848,z3,z9,z6])],[(0,[z0,z537,z1,z3,z6,z56]),(0,[z0,z1,z3,z849,z9,z6]),(0,[z0,z141,z1,z35,z276,z6]),(0,[z0,z1,z3,z850,z9,z6]),(0,[z0,z1,z3,z5,z851,z6]),(0,[z0,z1,z852,z32,z9,z6])],[(0,[z0,z1,z3,z853,z9,z6]),(0,[z0,z1,z3,z32,z621,z6])],[(0,[z0,z1,z3,z5,z6,z854]),(0,[z0,z39,z1,z3,z68,z6]),(0,[z855,z0,z1,z3,z9,z6]),(0,[z0,z107,z3,z464,z26,z6]),(0,[z0,z172,z3,z32,z50,z6]),(0,[z0,z1,z110,z3,z9,z149])],[(0,[z256,z0,z1,z3,z500,z6])],[(0,[z0,z1,z3,z5,z856,z6]),(0,[z857,z0,z1,z3,z9,z6]),(0,[z7,z0,z319,z1,z9,z6])],[(0,[z25,z1,z4,z35,z9,z6]),(0,[z0,z1,z3,z9,z858,z6]),(0,[z0,z1,z3,z60,z9,z649])],[(0,[z22,z0,z1,z3,z9,z441]),(0,[z0,z1,z3,z60,z9,z290]),(0,[z0,z1,z3,z859,z9,z6]),(0,[z0,z860,z1,z3,z9,z6])],[(0,[z0,z1,z83,z9,z6,z56]),(0,[z74,z19,z3,z5,z9,z98]),(0,[z0,z1,z3,z9,z6,z861]),(0,[z0,z1,z3,z329,z50,z6]),(0,[z0,z1,z3,z9,z862,z6])],[(0,[z7,z114,z1,z3,z122,z6]),(0,[z863,z0,z1,z3,z9,z6]),(0,[z864,z0,z1,z3,z9,z6])],[(0,[z289,z0,z1,z3,z9,z6])],[(0,[z0,z1,z83,z13,z9,z6]),(0,[z865,z0,z1,z3,z9,z6]),(0,[z0,z3,z298,z13,z9,z6]),(0,[z0,z1,z3,z5,z111,z680]),(0,[z0,z866,z1,z3,z9,z6])],[(0,[z22,z0,z1,z3,z350,z6]),(0,[z22,z0,z1,z3,z9,z182]),(0,[z790,z1,z3,z9,z6,z102]),(0,[z0,z1,z3,z827,z9,z108]),(0,[z0,z1,z3,z5,z9,z867])],[(0,[z868,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z869,z9,z6]),(0,[z25,z326,z1,z4,z5,z9]),(0,[z0,z1,z669,z82,z9,z6]),(0,[z0,z1,z303,z65,z9,z6]),(0,[z0,z59,z1,z32,z9,z38])],[(0,[z0,z870,z3,z5,z9,z6]),(0,[z0,z1,z3,z32,z9,z441]),(0,[z76,z1,z3,z13,z9,z53]),(0,[z871,z0,z1,z35,z9,z6]),(0,[z0,z1,z3,z20,z9,z15]),(0,[z0,z1,z872,z3,z9,z6])],[],[(0,[z0,z1,z3,z873,z9,z6]),(0,[z0,z3,z724,z5,z9,z6]),(0,[z0,z1,z3,z874,z9,z6]),(0,[z0,z1,z3,z875,z9,z6]),(0,[z0,z319,z1,z5,z97,z6])],[(0,[z22,z0,z1,z3,z9,z453]),(0,[z0,z59,z154,z1,z5,z6])],[(0,[z0,z1,z876,z3,z9,z6]),(0,[z307,z0,z118,z1,z5,z9]),(0,[z0,z360,z118,z1,z3,z9]),(0,[z877,z0,z1,z3,z9,z6]),(0,[z159,z0,z1,z3,z9,z6]),(0,[z18,z0,z1,z392,z9,z6]),(0,[z0,z1,z878,z3,z9,z6]),(0,[z0,z1,z3,z879,z9,z6])],[(0,[z0,z1,z880,z3,z9,z6]),(0,[z0,z1,z3,z881,z351,z6]),(0,[z0,z1,z3,z32,z9,z182]),(0,[z0,z1,z3,z882,z9,z6])],[(0,[z0,z3,z321,z20,z9,z6]),(0,[z0,z326,z1,z82,z3,z9]),(0,[z0,z1,z3,z5,z9,z883]),(0,[z0,z1,z3,z884,z9,z6]),(0,[z0,z1,z3,z9,z6,z885]),(0,[z0,z39,z1,z3,z20,z14])]],
   [[],[(0,[z0,z1,z3,z886,z9,z6])],[(0,[z0,z1,z887,z3,z9,z6])],[(0,[z0,z1,z888,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z453]),(0,[z0,z1,z3,z889,z9,z6]),(0,[z0,z1,z3,z5,z344,z6]),(0,[z0,z890,z1,z3,z9,z6])],[(0,[z0,z1,z3,z9,z216,z6]),(0,[z0,z1,z3,z20,z355,z6])],[(0,[z0,z1,z3,z20,z9,z75]),(0,[z0,z891,z1,z3,z5,z9]),(0,[z0,z1,z3,z892,z9,z6]),(0,[z0,z1,z3,z893,z9,z6])],[(0,[z72,z0,z1,z602,z9,z6]),(0,[z894,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z6,z895]),(0,[z0,z3,z321,z13,z9,z6]),(0,[z0,z1,z3,z896,z9,z6]),(0,[z0,z1,z3,z77,z313,z6])],[(0,[z0,z1,z3,z897,z9,z6]),(0,[z0,z59,z154,z1,z5,z38]),(0,[z0,z1,z3,z898,z9,z6])],[(0,[z789,z19,z3,z5,z9,z6]),(0,[z0,z1,z112,z131,z9,z6]),(0,[z899,z0,z1,z3,z9,z6])],[(0,[z0,z1,z900,z5,z9,z6]),(0,[z18,z0,z644,z1,z3,z6]),(0,[z0,z901,z1,z3,z9,z6])],[(0,[z902,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z206,z9,z94]),(0,[z0,z1,z3,z903,z97,z6])],[(0,[z904,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z905])],[(0,[z0,z1,z3,z906,z9,z6]),(0,[z0,z1,z3,z5,z907,z6])],[(0,[z0,z1,z3,z20,z9,z98]),(0,[z908,z0,z1,z3,z9,z6])],[(0,[z0,z1,z83,z35,z9,z6]),(0,[z0,z1,z3,z9,z6,z909])],[(0,[z0,z1,z3,z910,z9,z6]),(0,[z7,z0,z107,z3,z26,z6]),(0,[z114,z0,z1,z3,z5,z108])],[(0,[z0,z1,z3,z911,z9,z6]),(0,[z0,z100,z112,z5,z351,z6]),(0,[z0,z1,z3,z912,z9,z6]),(0,[z0,z1,z3,z9,z6,z913])],[(0,[z914,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z238,z9,z6]),(0,[z0,z1,z3,z9,z915,z6]),(0,[z76,z1,z3,z35,z9,z53]),(0,[z0,z1,z16,z110,z9,z138])],[(0,[z88,z789,z3,z5,z9,z6]),(0,[z0,z1,z3,z50,z190,z6]),(0,[z28,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z916,z9,z6]),(0,[z33,z0,z1,z219,z9,z6]),(0,[z0,z917,z3,z5,z9,z6])],[(0,[z71,z88,z3,z263,z9,z6]),(0,[z0,z1,z552,z82,z9,z6]),(0,[z0,z1,z3,z918,z9,z6])],[(0,[z0,z919,z1,z3,z9,z6]),(0,[z0,z1,z3,z920,z9,z181]),(0,[z0,z1,z49,z5,z65,z6])],[(0,[z63,z0,z1,z3,z329,z6]),(0,[z0,z1,z3,z921,z9,z6]),(0,[z0,z227,z1,z3,z361,z6])],[(0,[z25,z44,z0,z1,z9,z6])],[(0,[z63,z0,z1,z3,z68,z6]),(0,[z0,z1,z3,z922,z9,z6])],[(0,[z214,z1,z3,z31,z9,z6]),(0,[z0,z1,z3,z60,z9,z688])],[(0,[z0,z1,z876,z375,z9,z6]),(0,[z0,z133,z625,z3,z5,z9]),(0,[z0,z1,z3,z923,z9,z6])],[(0,[z224,z184,z1,z3,z9,z57])],[(0,[z0,z1,z403,z924,z9,z6]),(0,[z0,z1,z3,z9,z6,z925]),(0,[z0,z1,z3,z9,z6,z926]),(0,[z0,z1,z3,z927,z9,z6]),(0,[z18,z0,z1,z3,z838,z6])],[(0,[z0,z1,z3,z928,z9,z6]),(0,[z0,z929,z1,z3,z9,z6]),(0,[z0,z1,z3,z930,z9,z6]),(0,[z0,z1,z3,z931,z9,z6]),(0,[z0,z1,z3,z601,z355,z6])],[(0,[z114,z270,z1,z3,z9,z6]),(0,[z76,z1,z3,z340,z9,z53]),(0,[z0,z81,z3,z109,z9,z6]),(0,[z0,z1,z3,z932,z9,z6])],[(0,[z0,z933,z644,z1,z3,z6]),(0,[z0,z644,z1,z3,z32,z6]),(0,[z25,z0,z1,z602,z9,z6])]],
   [[(0,[z0,z3,z321,z35,z9,z6]),(0,[z0,z1,z3,z934,z9,z6]),(0,[z0,z1,z3,z935,z9,z6])],[(0,[z0,z325,z3,z321,z5,z6]),(0,[z0,z326,z3,z321,z5,z9]),(0,[z0,z1,z131,z9,z138,z6]),(0,[z224,z0,z1,z3,z9,z80]),(0,[z0,z1,z936,z3,z9,z6])],[(0,[z307,z71,z0,z5,z9,z6]),(0,[z0,z325,z1,z3,z35,z6]),(0,[z0,z1,z3,z937,z9,z6]),(0,[z0,z1,z3,z206,z9,z56]),(0,[z0,z319,z39,z1,z5,z9])],[(0,[z307,z0,z1,z60,z9,z6]),(0,[z0,z1,z3,z9,z6,z938]),(0,[z0,z939,z1,z3,z9,z6]),(1,[z0,z59,z154,z1,z5])],[(0,[z0,z1,z3,z940,z9,z6]),(0,[z184,z289,z1,z3,z9,z6]),(0,[z33,z0,z1,z3,z9,z6]),(0,[z0,z141,z1,z5,z524,z276])],[(0,[z0,z1,z3,z9,z6,z941]),(0,[z184,z1,z3,z5,z9,z942]),(0,[z0,z1,z3,z60,z351,z6])],[(0,[z0,z1,z943,z83,z9,z6]),(0,[z0,z1,z3,z944,z9,z6]),(0,[z0,z1,z3,z60,z344,z6])],[(0,[z0,z1,z3,z945,z9,z6]),(0,[z0,z1,z946,z3,z5,z9]),(0,[z279,z0,z1,z303,z9,z6])],[(0,[z947,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z948,z9,z6])],[(1,[z789,z3,z5,z9,z6]),(0,[z22,z0,z3,z321,z9,z6]),(0,[z22,z0,z1,z3,z949,z6]),(0,[z0,z1,z3,z60,z9,z309]),(0,[z0,z107,z3,z5,z26,z15]),(0,[z950,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z951,z9,z6]),(0,[z22,z0,z1,z952,z9,z6]),(0,[z0,z3,z335,z35,z9,z6]),(0,[z953,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z20,z9,z6]),(0,[z0,z1,z3,z954,z9,z6]),(0,[z0,z1,z3,z9,z6,z955])],[(0,[z0,z956,z1,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z957]),(0,[z0,z509,z1,z3,z5,z9])],[(0,[z0,z1,z3,z958,z9,z6]),(0,[z0,z1,z3,z9,z6,z959])],[],[(0,[z0,z1,z3,z960,z9,z6]),(0,[z0,z1,z3,z961,z9,z6])],[(0,[z0,z1,z3,z9,z6,z962]),(0,[z0,z1,z3,z963,z9,z6])],[(0,[z964,z0,z1,z3,z9,z6]),(0,[z184,z1,z3,z5,z350,z57])],[(0,[z0,z240,z3,z5,z50,z6]),(0,[z0,z1,z3,z5,z9,z965]),(0,[z0,z1,z3,z966,z9,z6]),(0,[z0,z1,z3,z967,z9,z6])],[(0,[z74,z19,z3,z60,z9,z6]),(0,[z25,z262,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z52,z290]),(0,[z0,z1,z3,z968,z9,z6])],[(0,[z0,z1,z3,z969,z9,z6]),(0,[z0,z1,z3,z9,z6,z970])],[(0,[z0,z1,z3,z971,z9,z6]),(0,[z452,z0,z3,z321,z9,z6]),(0,[z0,z1,z3,z5,z26,z108]),(0,[z0,z1,z3,z9,z6,z972])],[(0,[z0,z1,z3,z973,z9,z6]),(0,[z0,z1,z3,z974,z9,z6]),(0,[z0,z1,z3,z975,z9,z6])],[(0,[z0,z1,z3,z976,z9,z6]),(0,[z333,z72,z0,z5,z9,z6]),(0,[z7,z0,z1,z3,z9,z441]),(0,[z0,z1,z3,z977,z9,z6])],[(0,[z18,z0,z1,z3,z344,z6]),(0,[z0,z1,z49,z60,z65,z6])],[(0,[z0,z1,z978,z3,z9,z6]),(0,[z0,z1,z3,z979,z9,z6]),(0,[z0,z1,z3,z355,z9,z6])],[(0,[z0,z1,z980,z3,z9,z6]),(0,[z0,z100,z112,z20,z9,z6]),(0,[z0,z1,z82,z3,z344,z6])],[(0,[z0,z1,z3,z5,z981,z6]),(0,[z982,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z464,z9,z15])],[(0,[z7,z0,z1,z3,z350,z6])],[(0,[z0,z1,z3,z5,z9,z181]),(0,[z0,z1,z3,z5,z9,z983]),(0,[z0,z1,z3,z984,z9,z6]),(0,[z0,z39,z1,z3,z13,z14]),(0,[z0,z1,z985,z3,z9,z6])],[(0,[z0,z1,z3,z5,z986,z6]),(0,[z0,z1,z3,z9,z987,z6])],[(0,[z0,z349,z1,z82,z3,z9]),(0,[z790,z0,z1,z3,z9,z6]),(0,[z175,z1,z3,z142,z9,z6]),(0,[z0,z1,z110,z5,z9,z138])]],
   [[(0,[z0,z988,z1,z3,z9,z6]),(0,[z0,z1,z3,z989,z9,z6]),(0,[z0,z1,z3,z73,z9,z181]),(0,[z0,z1,z3,z5,z792,z6]),(0,[z0,z1,z9,z6,z56,z121])],[(0,[z990,z0,z1,z3,z9,z6]),(0,[z0,z325,z1,z3,z6,z56]),(0,[z7,z0,z1,z3,z9,z453]),(0,[z0,z1,z3,z991,z9,z6]),(0,[z0,z1,z3,z9,z6,z992]),(0,[z0,z993,z1,z3,z9,z6]),(0,[z0,z154,z1,z3,z531,z6]),(0,[z0,z1,z3,z531,z6,z27])],[(0,[z0,z1,z3,z5,z9,z994]),(0,[z0,z1,z3,z20,z9,z108]),(0,[z995,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z9,z736,z56])],[(0,[z0,z1,z3,z996,z9,z6]),(0,[z0,z1,z3,z5,z9,z997]),(0,[z998,z0,z1,z3,z9,z6]),(0,[z0,z1,z999,z3,z9,z6])],[(0,[z0,z1,z1000,z5,z9,z6]),(0,[z0,z1,z3,z5,z1001,z6]),(0,[z0,z1,z3,z1002,z9,z6]),(0,[z0,z1,z1003,z3,z9,z6]),(0,[z292,z0,z461,z3,z9,z6]),(1,[z0,z1,z3,z5,z1004])],[(0,[z0,z1,z3,z9,z1005,z6]),(0,[z0,z1,z3,z1006,z9,z6]),(0,[z0,z1,z1007,z50,z9,z6])],[(0,[z0,z1,z3,z1008,z9,z6])],[(0,[z0,z1,z3,z5,z1009,z6])],[(0,[z0,z1,z3,z5,z9,z1010]),(0,[z0,z1,z1011,z3,z9,z6]),(0,[z0,z82,z3,z321,z9,z6]),(0,[z0,z1,z852,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1012])],[(0,[z1013,z0,z1,z3,z9,z6]),(0,[z0,z133,z3,z221,z9,z61])],[(1,[z0,z1,z1014,z9,z6]),(0,[z63,z1,z3,z69,z85,z6]),(0,[z18,z0,z39,z1,z3,z14]),(0,[z0,z1,z3,z1015,z9,z524])],[(0,[z11,z0,z1,z303,z9,z6]),(0,[z0,z1,z3,z1016,z9,z6]),(0,[z0,z1,z110,z5,z9,z1017]),(0,[z0,z1,z9,z6,z56,z741])],[(0,[z168,z1,z3,z8,z9,z6]),(0,[z0,z100,z112,z5,z9,z181]),(0,[z0,z1,z3,z9,z6,z1018]),(0,[z0,z1,z3,z379,z111,z156])],[],[(0,[z76,z0,z1,z3,z9,z425]),(0,[z0,z1,z3,z1019,z9,z524])],[(0,[z0,z217,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1020,z9,z6]),(0,[z0,z154,z1,z3,z5,z6])],[(0,[z11,z0,z12,z20,z9,z6]),(0,[z0,z1,z3,z1021,z9,z6]),(0,[z0,z1,z3,z20,z562,z6]),(0,[z0,z1,z3,z1022,z9,z6])],[(0,[z0,z564,z3,z13,z9,z6])],[(0,[z1023,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z1024,z9,z6]),(0,[z0,z141,z1,z3,z151,z6]),(0,[z0,z1,z1025,z3,z9,z6])],[(0,[z22,z0,z1,z3,z9,z791]),(0,[z0,z161,z141,z1,z9,z6])],[(0,[z193,z0,z1,z3,z838,z6]),(0,[z22,z1,z3,z589,z9,z6]),(0,[z0,z23,z3,z1026,z9,z6]),(0,[z1027,z0,z1,z3,z9,z6])],[(0,[z0,z1,z131,z367,z9,z6])],[(0,[z0,z1,z3,z1028,z9,z6]),(0,[z0,z1,z3,z1029,z9,z6]),(0,[z0,z1,z3,z438,z9,z6]),(0,[z0,z1,z372,z82,z9,z6]),(0,[z0,z1,z3,z1030,z9,z6])],[(0,[z0,z1,z1031,z3,z9,z6]),(0,[z0,z1,z3,z340,z9,z6])],[(0,[z74,z19,z83,z5,z9,z6]),(0,[z1032,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1033,z9,z6]),(0,[z18,z0,z1,z110,z9,z138])],[(0,[z452,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z32,z6]),(0,[z0,z1,z3,z60,z9,z10]),(0,[z0,z1,z3,z5,z1034,z6]),(0,[z0,z1,z3,z1035,z9,z6]),(0,[z0,z161,z1,z110,z9,z6]),(0,[z0,z1,z3,z32,z369,z6])],[(0,[z1,z3,z711,z8,z9,z6]),(0,[z1036,z0,z1,z3,z9,z6]),(0,[z44,z0,z1,z3,z9,z6]),(0,[z292,z0,z1,z3,z1037,z6]),(0,[z0,z1,z3,z329,z276,z6]),(0,[z0,z107,z3,z5,z26,z6])],[(0,[z0,z1,z112,z602,z9,z6])],[(0,[z1038,z0,z1,z3,z9,z6]),(0,[z0,z3,z1026,z13,z9,z6]),(0,[z0,z1,z49,z3,z361,z6])],[(0,[z0,z1,z3,z1039,z9,z6])],[(0,[z0,z1,z3,z1040,z9,z6]),(0,[z323,z1,z3,z274,z9,z6]),(0,[z1,z3,z5,z9,z6,z1041]),(0,[z0,z512,z186,z3,z9,z6])]],
   [[(0,[z22,z0,z644,z1,z3,z6]),(0,[z0,z1,z3,z60,z9,z181]),(0,[z0,z1,z3,z9,z6,z1042]),(0,[z0,z1,z3,z5,z9,z1043]),(0,[z0,z1,z20,z9,z6,z121])],[(0,[z0,z1,z5,z9,z1044,z6]),(0,[z1045,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1046,z9,z6])],[(0,[z0,z23,z301,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1047]),(0,[z0,z1,z3,z1048,z9,z6]),(0,[z0,z1,z3,z406,z32,z6]),(0,[z0,z319,z1,z9,z6,z139])],[(0,[z0,z1,z3,z1049,z9,z6]),(0,[z0,z1,z3,z9,z6,z1050]),(0,[z1051,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1052,z9,z6]),(0,[z0,z319,z1,z5,z65,z6])],[(0,[z0,z1,z3,z1053,z9,z6]),(0,[z0,z100,z112,z438,z9,z6]),(0,[z0,z1,z3,z6,z1054,z102]),(0,[z0,z1,z3,z1055,z9,z6]),(0,[z0,z45,z1,z3,z5,z14])],[(0,[z0,z1,z3,z1056,z9,z6])],[(0,[z224,z0,z1,z3,z9,z425]),(0,[z1057,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1058,z9,z6]),(0,[z270,z1,z3,z85,z9,z6])],[(0,[z0,z1,z82,z3,z9,z965])],[(0,[z1059,z0,z1,z3,z9,z6]),(0,[z76,z1,z3,z93,z9,z53]),(0,[z0,z39,z1,z3,z5,z1004])],[(0,[z1060,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z13,z313,z6]),(0,[z0,z1,z3,z5,z294,z6])],[(0,[z0,z1061,z1,z3,z9,z6]),(0,[z76,z1,z3,z119,z9,z53]),(0,[z0,z124,z3,z9,z6,z499]),(0,[z0,z1,z49,z82,z65,z6]),(0,[z790,z1,z3,z9,z6,z56]),(0,[z0,z319,z1,z9,z6,z56])],[(0,[z0,z99,z537,z1,z3,z6]),(0,[z21,z71,z88,z3,z9,z6]),(0,[z0,z1,z3,z9,z1062,z6]),(0,[z0,z1,z3,z464,z9,z6]),(0,[z0,z1,z3,z5,z9,z1004])],[(0,[z7,z0,z3,z321,z9,z6]),(0,[z0,z1063,z1,z3,z5,z6]),(0,[z790,z1,z3,z9,z6,z61]),(0,[z0,z1,z1064,z3,z9,z6])],[(1,[z0,z1,z3,z1065,z6]),(0,[z237,z0,z1,z131,z9,z6]),(0,[z0,z1,z3,z5,z9,z1066]),(0,[z0,z319,z1,z13,z9,z6])],[(0,[z1067,z0,z1,z3,z5,z6]),(0,[z0,z23,z277,z3,z9,z6])],[(0,[z0,z1,z3,z20,z584,z6]),(0,[z0,z1,z3,z1068,z9,z6])],[(0,[z0,z1,z3,z9,z75,z56]),(0,[z0,z1,z49,z131,z9,z6]),(0,[z0,z1,z3,z1069,z9,z6]),(0,[z18,z0,z1,z3,z9,z181]),(0,[z0,z172,z3,z13,z50,z6]),(0,[z0,z107,z3,z5,z26,z108]),(0,[z0,z1,z3,z1070,z9,z6]),(0,[z0,z1,z3,z9,z703,z56]),(0,[z0,z1,z3,z9,z6,z1071])],[(0,[z0,z1,z3,z1072,z9,z6]),(0,[z0,z1,z3,z430,z9,z6]),(0,[z1073,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1074,z9,z6])],[(0,[z1,z3,z5,z1075,z122,z6]),(0,[z0,z1,z3,z1076,z180,z6]),(0,[z0,z1,z82,z3,z9,z181]),(0,[z18,z0,z133,z3,z9,z61])],[(0,[z0,z1,z3,z5,z180,z6]),(1,[z0,z724,z5,z9,z6]),(0,[z0,z1,z16,z203,z9,z6])],[(0,[z18,z0,z537,z1,z3,z6])],[(0,[z0,z1,z83,z5,z9,z75]),(0,[z0,z1,z3,z9,z425,z56])],[(0,[z0,z1077,z1,z3,z9,z6]),(0,[z323,z71,z88,z3,z9,z6]),(0,[z0,z1,z3,z73,z180,z6]),(1,[z0,z3,z1026,z9,z6]),(0,[z0,z1,z1078,z3,z9,z6]),(0,[z18,z0,z1,z82,z9,z6])],[(0,[z256,z0,z1,z1079,z9,z6])],[(0,[z0,z1,z3,z5,z802,z6]),(0,[z0,z1,z3,z423,z9,z6])],[(0,[z0,z1,z1080,z3,z9,z6]),(0,[z0,z1,z3,z9,z1081,z6]),(0,[z0,z1,z3,z5,z1082,z6])],[(0,[z41,z0,z1,z158,z9,z6]),(0,[z0,z1,z1083,z3,z9,z6]),(0,[z114,z1,z3,z20,z122,z6]),(0,[z0,z1,z3,z1084,z9,z6])],[(0,[z0,z1,z3,z9,z98,z56]),(0,[z323,z0,z301,z3,z9,z6]),(0,[z0,z1,z3,z1085,z9,z6])],[(0,[z312,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z13,z342,z6]),(0,[z0,z1,z427,z3,z20,z9]),(0,[z0,z107,z3,z60,z26,z6])],[(0,[z0,z1,z3,z9,z441,z56]),(0,[z0,z1,z3,z9,z6,z1086]),(0,[z0,z1,z5,z65,z6,z523]),(0,[z0,z1,z3,z9,z1087,z6]),(0,[z0,z1,z1088,z3,z9,z6])]],
   [[(0,[z0,z1,z83,z5,z9,z98]),(0,[z0,z1089,z3,z5,z9,z6]),(0,[z0,z1,z3,z1090,z9,z6]),(0,[z0,z107,z1,z3,z151,z6]),(0,[z0,z1,z1091,z3,z9,z6])],[(0,[z0,z1,z3,z20,z254,z6]),(0,[z0,z1,z3,z1092,z9,z6]),(0,[z0,z1,z3,z1093,z9,z6]),(0,[z0,z1,z3,z5,z111,z97])],[(0,[z0,z1094,z1,z5,z9,z6]),(0,[z0,z1,z427,z3,z60,z9]),(0,[z114,z0,z319,z1,z5,z6]),(0,[z0,z1,z3,z13,z350,z6])],[(0,[z114,z0,z1,z3,z296,z6]),(0,[z0,z3,z13,z40,z9,z6])],[(0,[z0,z1,z3,z1095,z9,z6]),(0,[z0,z1,z3,z5,z1075,z6]),(0,[z0,z100,z112,z5,z180,z6]),(0,[z0,z1,z3,z35,z313,z6]),(0,[z0,z1,z3,z464,z9,z108]),(0,[z214,z1,z3,z299,z9,z6])],[(0,[z1096,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z60,z9,z94]),(0,[z0,z1,z3,z1097,z9,z6])],[(0,[z871,z0,z1,z5,z9,z6]),(0,[z0,z644,z1,z3,z60,z6]),(0,[z0,z1,z3,z784,z9,z6]),(0,[z0,z59,z1,z405,z5,z9]),(0,[z0,z1,z3,z109,z9,z6]),(0,[z0,z1,z82,z513,z9,z6])],[(0,[z1098,z0,z1,z3,z9,z6]),(0,[z0,z1,z1099,z3,z9,z6]),(0,[z0,z1,z3,z9,z1100,z6]),(0,[z0,z319,z1,z35,z9,z6]),(0,[z0,z1,z3,z1101,z9,z6]),(0,[z0,z1,z3,z60,z9,z524])],[(0,[z74,z99,z19,z3,z9,z6]),(0,[z0,z1,z3,z1102,z9,z6]),(0,[z0,z1,z3,z20,z296,z6]),(0,[z0,z1,z3,z1103,z9,z6]),(0,[z1104,z0,z1,z3,z9,z6])],[(0,[z323,z312,z1,z3,z9,z6]),(0,[z0,z1,z3,z1105,z9,z6]),(0,[z1106,z0,z1,z3,z9,z6]),(0,[z159,z114,z1,z3,z122,z6]),(0,[z0,z1,z3,z244,z122,z6]),(0,[z0,z1,z3,z1107,z9,z6]),(0,[z0,z1,z3,z32,z334,z6])],[(0,[z74,z22,z19,z3,z9,z6]),(0,[z0,z1,z3,z1065,z9,z6]),(0,[z0,z1,z3,z1108,z9,z6]),(0,[z0,z172,z3,z35,z50,z6]),(0,[z0,z509,z1,z82,z3,z9]),(0,[z0,z1,z3,z376,z9,z6])],[(0,[z18,z0,z1,z387,z9,z6])],[(0,[z1109,z0,z1,z3,z9,z6]),(0,[z22,z0,z1,z3,z351,z6])],[(0,[z22,z0,z1,z3,z344,z6]),(0,[z0,z1,z3,z60,z294,z6]),(0,[z0,z1,z3,z6,z27,z56]),(0,[z0,z1,z3,z9,z6,z51])],[(0,[z0,z1,z3,z1110,z9,z6])],[(0,[z1096,z0,z1,z83,z9,z6]),(0,[z0,z1,z3,z5,z784,z6]),(0,[z0,z1,z112,z331,z9,z6]),(0,[z0,z1,z3,z1111,z13,z6]),(0,[z0,z1,z3,z9,z15,z1112]),(0,[z0,z509,z1,z3,z5,z97])],[(0,[z0,z1,z3,z1113,z9,z6]),(0,[z0,z1,z3,z9,z1114,z6]),(0,[z0,z1115,z1,z3,z9,z6]),(0,[z0,z1116,z1,z3,z5,z9]),(0,[z1117,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z361,z6])],[(0,[z0,z1,z375,z13,z9,z6]),(0,[z0,z1,z3,z1118,z9,z6]),(0,[z307,z0,z1,z32,z9,z6]),(0,[z0,z1,z3,z9,z1119,z6]),(0,[z0,z1120,z1,z3,z9,z6]),(0,[z0,z1,z3,z1121,z9,z6]),(0,[z0,z1,z3,z5,z9,z1122]),(0,[z0,z107,z82,z3,z26,z6])],[(0,[z0,z1,z3,z1123,z9,z6]),(0,[z0,z1,z3,z5,z1124,z6]),(0,[z0,z1,z3,z1125,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1126]),(0,[z0,z1,z3,z32,z351,z6]),(0,[z0,z1,z3,z9,z6,z1127])],[(0,[z0,z1,z3,z9,z6,z1128]),(0,[z0,z1,z3,z32,z344,z6])],[(0,[z1106,z0,z1,z427,z3,z9]),(0,[z0,z1,z110,z82,z9,z138]),(0,[z0,z1,z3,z1129,z9,z6])],[(0,[z0,z1,z3,z35,z342,z6]),(0,[z46,z0,z301,z3,z9,z6]),(0,[z0,z1,z3,z1130,z9,z6]),(0,[z0,z1,z3,z9,z6,z499])],[(0,[z0,z1,z3,z60,z180,z6]),(0,[z0,z1,z3,z1131,z9,z6]),(0,[z0,z1,z3,z9,z6,z1132]),(0,[z0,z1,z3,z1133,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1134])],[(0,[z0,z337,z3,z5,z26,z6]),(0,[z0,z623,z3,z5,z50,z6]),(0,[z0,z1,z3,z1135,z9,z6]),(0,[z0,z1,z3,z151,z248,z6])],[(0,[z452,z333,z0,z3,z9,z6]),(0,[z0,z1,z3,z35,z350,z6]),(0,[z1136,z0,z1,z3,z9,z6]),(0,[z0,z1,z49,z332,z65,z6])],[(0,[z0,z1,z3,z1137,z9,z6]),(0,[z0,z1138,z1,z5,z9,z6])],[(0,[z0,z133,z3,z5,z344,z61]),(0,[z0,z1,z49,z3,z244,z6]),(0,[z0,z141,z1,z60,z276,z6]),(0,[z0,z1,z3,z60,z9,z56])],[(0,[z0,z1139,z1,z3,z9,z6]),(0,[z0,z1,z3,z379,z9,z6])],[(0,[z1140,z0,z1,z3,z9,z6]),(0,[z1141,z0,z1,z3,z9,z6]),(0,[z76,z0,z1,z3,z5,z89]),(0,[z1,z3,z5,z9,z57,z942])]],
   [[(0,[z22,z0,z39,z1,z3,z14]),(0,[z76,z1,z3,z5,z9,z53]),(0,[z0,z1,z3,z5,z50,z108]),(0,[z18,z0,z1,z3,z294,z6])],[(0,[z333,z0,z3,z1142,z9,z6]),(0,[z11,z0,z277,z3,z9,z6]),(0,[z0,z107,z3,z232,z26,z6]),(0,[z0,z1,z3,z1143,z9,z6]),(0,[z0,z1,z82,z9,z6,z123]),(0,[z0,z1,z1144,z9,z6,z56])],[(0,[z74,z19,z3,z32,z9,z6]),(0,[z0,z1,z82,z3,z294,z6])],[(0,[z1145,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z1146,z6])],[(0,[z0,z644,z118,z1,z3,z5]),(0,[z0,z1,z3,z1147,z9,z6])],[(0,[z7,z0,z644,z1,z3,z6]),(0,[z0,z1,z3,z9,z1148,z6]),(0,[z0,z1,z3,z1149,z9,z6])],[(0,[z0,z349,z1,z3,z1150,z9]),(0,[z0,z1,z3,z119,z9,z6]),(0,[z184,z0,z1,z3,z5,z97]),(0,[z0,z1,z3,z9,z6,z1151])],[(0,[z0,z1,z49,z32,z65,z6])],[(0,[z0,z1,z3,z5,z9,z1152]),(0,[z0,z39,z1,z3,z35,z14]),(0,[z0,z1,z3,z5,z9,z15]),(0,[z0,z1,z5,z9,z138,z178])],[(0,[z0,z1153,z1,z3,z5,z9]),(0,[z1154,z0,z1,z3,z5,z9]),(0,[z0,z141,z1,z3,z9,z965])],[(0,[z0,z1,z3,z1155,z9,z6]),(0,[z18,z0,z1,z3,z180,z6]),(0,[z0,z59,z1,z9,z38,z56])],[(0,[z0,z1,z375,z35,z9,z6]),(0,[z0,z1,z3,z9,z1156,z6]),(0,[z0,z1,z3,z1157,z9,z6])],[(0,[z0,z118,z1,z3,z20,z9]),(0,[z7,z0,z1,z1079,z9,z6]),(0,[z0,z1,z82,z3,z180,z6]),(0,[z0,z1,z3,z20,z642,z6]),(0,[z0,z1,z3,z129,z9,z6]),(0,[z0,z1,z3,z9,z1158,z6]),(0,[z0,z1,z3,z5,z156,z1004])],[(0,[z0,z1,z3,z1159,z9,z6]),(0,[z0,z1,z3,z35,z1160,z6])],[(0,[z0,z3,z321,z5,z9,z6]),(0,[z0,z1,z3,z1161,z9,z6]),(0,[z0,z1,z3,z5,z52,z89]),(0,[z0,z1,z3,z9,z6,z1162])],[(0,[z22,z0,z1,z110,z9,z138]),(0,[z1,z3,z5,z9,z1163,z6]),(0,[z0,z1,z3,z1164,z9,z6]),(0,[z0,z1,z3,z1165,z9,z6]),(0,[z18,z0,z1,z3,z802,z6]),(0,[z0,z154,z1,z3,z20,z6])],[(0,[z18,z0,z349,z1,z3,z9]),(0,[z0,z118,z1,z3,z60,z9]),(0,[z0,z1,z1166,z3,z9,z6])],[(0,[z0,z1,z3,z50,z68,z6]),(0,[z0,z1,z3,z1167,z9,z6]),(0,[z0,z1168,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1169,z9,z6]),(0,[z18,z0,z325,z1,z3,z6]),(0,[z0,z1,z3,z920,z9,z6]),(1,[z0,z1,z1007,z9,z6])],[(0,[z0,z1,z3,z1170,z9,z6]),(0,[z0,z23,z3,z40,z9,z6]),(0,[z0,z124,z3,z9,z52,z56]),(0,[z953,z0,z319,z1,z9,z6])],[(0,[z0,z1,z3,z9,z143,z6]),(0,[z0,z1,z3,z9,z1171,z6]),(0,[z0,z1,z3,z1172,z9,z6]),(0,[z0,z1,z3,z5,z313,z61]),(0,[z0,z1,z303,z367,z9,z6]),(0,[z0,z1,z32,z1173,z9,z6])],[(0,[z0,z1174,z1,z3,z9,z6])],[(0,[z7,z515,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z149]),(0,[z0,z1,z3,z918,z97,z6]),(0,[z0,z1,z3,z1175,z9,z6])],[(0,[z0,z1,z1176,z3,z9,z6]),(0,[z7,z0,z1,z3,z838,z6]),(0,[z0,z1,z3,z646,z9,z56]),(0,[z0,z1,z3,z9,z531,z6])],[(0,[z11,z428,z0,z5,z9,z6]),(0,[z25,z321,z4,z5,z9,z6]),(0,[z0,z319,z1,z5,z9,z61])],[(0,[z0,z1177,z1,z3,z5,z9])],[(0,[z0,z1,z3,z13,z6,z27]),(0,[z0,z1,z3,z5,z111,z223]),(0,[z1178,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z9,z1179,z6]),(0,[z0,z1,z49,z385,z65,z6])],[(0,[z0,z1,z427,z3,z13,z9])],[(0,[z0,z1,z3,z1180,z9,z6]),(0,[z0,z1,z3,z486,z296,z6])],[(0,[z0,z1,z3,z1072,z342,z6]),(0,[z1181,z0,z1,z3,z9,z6]),(0,[z312,z71,z1,z3,z9,z6]),(0,[z71,z88,z3,z13,z9,z6]),(0,[z0,z1,z3,z9,z290,z61]),(0,[z0,z1,z3,z1182,z9,z6]),(0,[z0,z1,z82,z203,z9,z6]),(0,[z0,z1,z3,z9,z6,z1183])],[]],
   [[(0,[z0,z1,z83,z60,z9,z6]),(0,[z0,z1184,z1,z3,z9,z6]),(0,[z1185,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z837,z9,z453]),(0,[z0,z1,z3,z329,z185,z6])],[(0,[z0,z1,z3,z1186,z9,z6]),(0,[z0,z1,z3,z9,z1187,z6]),(0,[z0,z1,z3,z9,z6,z1188]),(0,[z1189,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1190]),(0,[z0,z1,z2,z3,z60,z6]),(0,[z18,z0,z141,z1,z276,z6]),(0,[z0,z1,z3,z5,z111,z368])],[(0,[z1191,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1192,z9,z6]),(0,[z76,z1,z3,z60,z9,z53]),(0,[z0,z1,z1193,z3,z9,z6]),(0,[z0,z1,z3,z1194,z9,z6])],[(0,[z615,z0,z1,z82,z9,z6]),(0,[z0,z1,z3,z1195,z9,z6])],[(0,[z0,z133,z3,z20,z9,z61]),(0,[z0,z1,z3,z1196,z9,z6])],[(0,[z0,z1,z16,z3,z9,z454])],[(0,[z0,z1,z3,z9,z52,z94])],[(0,[z22,z0,z1,z3,z9,z181]),(0,[z0,z1,z3,z1197,z9,z6]),(0,[z0,z1,z16,z3,z9,z6])],[(0,[z175,z71,z1,z3,z9,z6])],[(0,[z224,z0,z1,z1014,z9,z6]),(0,[z33,z0,z1,z3,z244,z6])],[(0,[z0,z1,z3,z5,z1198,z6]),(0,[z1,z3,z5,z1075,z9,z6]),(0,[z184,z0,z319,z1,z5,z9]),(0,[z0,z1,z3,z9,z38,z51])],[(0,[z63,z1,z3,z85,z216,z6])],[(0,[z333,z0,z325,z3,z5,z6]),(0,[z0,z1,z3,z68,z26,z6]),(0,[z0,z1,z1007,z3,z9,z6])],[(0,[z76,z22,z1,z3,z9,z53]),(0,[z0,z3,z5,z9,z1199,z6])],[(0,[z0,z1200,z1,z3,z5,z6]),(0,[z0,z1201,z1,z3,z9,z6]),(0,[z214,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z181]),(0,[z0,z1,z3,z1202,z313,z6]),(0,[z1203,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1204,z9,z6])],[(0,[z1205,z1,z3,z5,z9,z6])],[(0,[z0,z3,z321,z60,z9,z6]),(0,[z0,z172,z3,z64,z50,z6])],[(0,[z0,z1,z1206,z3,z9,z6]),(0,[z0,z325,z1,z3,z32,z6]),(0,[z0,z326,z1,z3,z32,z9]),(0,[z0,z3,z5,z9,z6,z1207]),(0,[z0,z1,z1208,z5,z9,z6]),(0,[z0,z1,z3,z167,z9,z108]),(0,[z0,z1,z1209,z5,z9,z6])],[(0,[z74,z19,z3,z320,z9,z6]),(0,[z7,z0,z1,z3,z344,z6]),(0,[z114,z0,z1,z3,z5,z453]),(0,[z0,z1,z3,z35,z6,z27]),(0,[z0,z1210,z1,z3,z9,z6]),(0,[z0,z172,z1,z3,z151,z6]),(0,[z1211,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z1212,z6]),(0,[z0,z1,z1213,z3,z9,z6]),(0,[z0,z1214,z1,z3,z9,z6]),(0,[z0,z1215,z1,z3,z9,z6])],[(0,[z1216,z0,z1,z3,z9,z6]),(0,[z0,z427,z3,z321,z5,z9]),(0,[z0,z1,z3,z9,z6,z1217]),(0,[z0,z1,z3,z1218,z9,z6]),(0,[z0,z1,z3,z13,z97,z6]),(0,[z0,z1,z3,z1219,z9,z6])],[(0,[z74,z789,z3,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z1220]),(0,[z0,z1,z1221,z3,z9,z6]),(0,[z0,z1,z3,z1222,z294,z6]),(0,[z1223,z0,z1,z3,z9,z6])],[(0,[z71,z88,z3,z35,z9,z6]),(0,[z224,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1224]),(0,[z76,z1,z82,z3,z9,z53]),(0,[z0,z1,z1225,z3,z9,z6]),(0,[z1226,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1227,z9,z6]),(0,[z1228,z0,z1,z3,z9,z6]),(0,[z1229,z0,z1,z3,z9,z6]),(0,[z1230,z0,z1,z3,z9,z6]),(0,[z0,z1231,z1,z5,z9,z6]),(0,[z0,z1,z3,z1232,z9,z6]),(0,[z0,z1233,z1,z3,z9,z6]),(0,[z0,z1,z3,z1234,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1235]),(1,[z0,z319,z39,z1,z5])],[(0,[z0,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z58,z9,z441]),(0,[z76,z67,z1,z3,z5,z9]),(0,[z0,z1,z3,z5,z9,z1236]),(0,[z33,z0,z1,z338,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1237]),(0,[z0,z1,z3,z6,z1054,z56])],[(0,[z333,z0,z375,z5,z9,z6]),(0,[z0,z1,z403,z20,z9,z6]),(0,[z0,z1,z3,z69,z9,z6]),(0,[z0,z1238,z1,z3,z9,z6]),(0,[z1239,z0,z1,z3,z9,z6])],[(0,[z7,z533,z1,z3,z9,z6]),(0,[z0,z1,z3,z1240,z9,z6]),(0,[z0,z1,z3,z73,z9,z6])],[(0,[z0,z1,z3,z20,z683,z6]),(0,[z0,z1,z3,z9,z216,z453]),(0,[z0,z1,z3,z9,z6,z1241])],[(0,[z0,z1,z3,z1242,z9,z6]),(0,[z0,z172,z3,z353,z50,z6]),(0,[z0,z1,z3,z1243,z9,z6])]],
   [[],[(0,[z0,z537,z1,z3,z20,z6]),(0,[z0,z1,z3,z244,z9,z6])],[],[(0,[z0,z1,z3,z1244,z9,z6]),(0,[z0,z172,z3,z5,z1199,z6]),(0,[z0,z1,z1245,z5,z9,z6])],[(0,[z0,z1,z3,z9,z75,z1246]),(0,[z0,z1,z3,z58,z9,z453])],[(0,[z74,z19,z3,z348,z9,z6]),(0,[z0,z537,z1,z3,z60,z6]),(0,[z7,z0,z39,z1,z3,z14]),(0,[z292,z0,z1,z3,z802,z6]),(0,[z0,z1,z3,z5,z9,z1247]),(0,[z0,z1,z110,z303,z9,z6])],[(0,[z0,z1,z3,z1248,z9,z6]),(0,[z0,z188,z1,z3,z20,z6])],[(0,[z0,z1,z3,z1249,z9,z6]),(0,[z0,z1,z1250,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1251])],[(0,[z0,z81,z304,z3,z9,z6]),(0,[z256,z0,z1,z3,z68,z6]),(0,[z0,z1,z473,z82,z9,z6])],[],[(0,[z0,z118,z1,z3,z13,z9]),(0,[z0,z1,z3,z9,z6,z1252]),(0,[z1253,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1254,z351,z6]),(0,[z0,z1,z3,z361,z6,z14])],[(0,[z0,z1,z3,z5,z9,z1255]),(0,[z0,z1,z3,z1256,z9,z6])],[],[(0,[z0,z1,z3,z1257,z9,z6]),(0,[z22,z0,z1,z1258,z9,z6]),(0,[z0,z1,z3,z1259,z9,z6]),(0,[z0,z154,z1,z3,z13,z6]),(0,[z0,z107,z3,z32,z26,z6])],[(0,[z0,z1,z3,z1260,z9,z6]),(0,[z0,z1,z3,z35,z97,z6]),(0,[z0,z1,z3,z9,z1261,z6])],[(0,[z7,z634,z1,z3,z9,z6]),(0,[z1262,z0,z1,z3,z5,z9])],[(0,[z0,z1,z3,z9,z1263,z6]),(0,[z0,z1,z3,z1264,z9,z6]),(0,[z1,z3,z711,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z1265]),(0,[z0,z1,z3,z390,z9,z56])],[(0,[z0,z1,z3,z1266,z9,z6])],[(0,[z7,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z1267,z9,z6]),(0,[z0,z1,z1268,z3,z9,z6]),(0,[z0,z1,z3,z1269,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1270]),(0,[z0,z1,z3,z9,z1271,z6]),(0,[z0,z1,z3,z1272,z9,z6])],[(0,[z7,z1,z3,z31,z9,z6]),(0,[z7,z0,z1,z110,z9,z138]),(0,[z0,z1,z1273,z3,z9,z6]),(0,[z0,z59,z1,z3,z9,z149])],[(0,[z0,z1,z3,z9,z6,z1274]),(0,[z1275,z0,z1,z3,z9,z6]),(0,[z0,z1,z1007,z13,z9,z6]),(0,[z0,z1,z3,z1276,z9,z6]),(0,[z0,z1,z3,z9,z87,z55])],[(0,[z22,z0,z1,z3,z294,z6]),(0,[z1277,z0,z1,z3,z9,z6]),(0,[z0,z1278,z1,z3,z9,z6])],[(0,[z0,z1279,z3,z5,z9,z6]),(0,[z0,z1,z1280,z3,z9,z6])],[(0,[z262,z1,z78,z3,z9,z6]),(0,[z0,z1,z3,z5,z26,z453]),(0,[z0,z1,z3,z1281,z9,z6]),(0,[z184,z1,z3,z13,z9,z57]),(0,[z1282,z0,z1,z3,z9,z6])],[(0,[z7,z311,z1,z3,z9,z6]),(0,[z0,z81,z3,z1026,z9,z6]),(0,[z0,z1,z49,z331,z9,z6]),(0,[z0,z1,z13,z9,z6,z1283]),(0,[z0,z1,z3,z151,z9,z6])],[(0,[z0,z1,z3,z320,z9,z98]),(0,[z18,z72,z1,z78,z9,z6]),(0,[z0,z1,z3,z151,z85,z6]),(0,[z0,z1284,z1,z3,z5,z9]),(0,[z0,z1,z3,z9,z6,z1285]),(0,[z0,z59,z1,z20,z9,z38]),(0,[z0,z1,z5,z9,z138,z1017])],[(0,[z0,z1,z3,z20,z9,z441]),(0,[z0,z1,z3,z283,z9,z6]),(0,[z0,z1,z3,z60,z9,z454]),(0,[z0,z1,z3,z1286,z9,z6])],[(0,[z0,z1,z3,z9,z6,z736])],[(0,[z0,z1,z3,z1287,z9,z6]),(0,[z0,z1,z3,z32,z294,z6])],[(0,[z115,z1,z4,z5,z9,z6]),(0,[z0,z1,z3,z1142,z9,z6]),(0,[z18,z0,z1,z219,z9,z6])],[(0,[z0,z1,z3,z5,z342,z75]),(0,[z0,z1,z3,z5,z9,z1288]),(0,[z0,z1,z3,z5,z9,z1289]),(0,[z0,z1,z3,z1290,z9,z6]),(0,[z0,z1,z491,z3,z361,z6])]],
   [[(0,[z22,z0,z1,z3,z180,z6]),(0,[z0,z1291,z1,z3,z9,z6]),(0,[z11,z0,z12,z5,z9,z6]),(0,[z0,z1,z3,z1292,z9,z6]),(0,[z0,z1293,z1,z3,z5,z9]),(0,[z0,z1,z3,z20,z9,z182])],[(0,[z0,z1,z1294,z3,z5,z6]),(0,[z0,z1,z3,z9,z453,z959]),(0,[z0,z1295,z1,z3,z5,z9]),(0,[z0,z588,z3,z5,z26,z6]),(0,[z0,z39,z1,z3,z9,z51])],[],[(0,[z0,z1,z3,z348,z9,z75])],[(0,[z0,z1,z3,z1150,z9,z6]),(0,[z7,z0,z1,z1144,z9,z6]),(0,[z63,z0,z319,z1,z5,z6]),(0,[z0,z3,z1026,z5,z9,z6]),(0,[z0,z1296,z1,z3,z9,z6]),(0,[z0,z1297,z1,z3,z9,z6]),(0,[z0,z59,z1,z5,z9,z703])],[(0,[z175,z21,z1,z3,z9,z6]),(0,[z63,z0,z1,z3,z296,z6]),(0,[z0,z1,z3,z20,z9,z453]),(0,[z0,z1,z3,z296,z9,z6]),(0,[z0,z141,z1,z5,z97,z6])],[(0,[z0,z99,z1,z3,z9,z6]),(0,[z22,z0,z349,z1,z3,z9]),(0,[z0,z1,z3,z9,z6,z1298]),(0,[z0,z1,z3,z13,z1037,z6]),(0,[z0,z1,z3,z206,z9,z51])],[(0,[z0,z1,z3,z32,z180,z6]),(0,[z0,z1,z3,z9,z6,z1299]),(0,[z0,z1,z3,z5,z1004,z14])],[(0,[z0,z1,z3,z5,z342,z98]),(0,[z22,z0,z325,z1,z3,z6]),(0,[z0,z1,z3,z1300,z9,z6]),(0,[z0,z1301,z1,z3,z9,z6])],[(0,[z0,z644,z1,z82,z3,z6]),(0,[z0,z1,z3,z9,z6,z1302]),(0,[z0,z1,z3,z9,z149,z14]),(0,[z0,z1,z3,z60,z9,z468])],[(0,[z0,z1,z3,z1303,z9,z6]),(0,[z0,z1304,z1,z3,z9,z6])],[(0,[z0,z1,z35,z9,z6,z121]),(0,[z0,z1,z3,z1305,z9,z6])],[(0,[z0,z1,z3,z348,z9,z98]),(0,[z0,z789,z3,z5,z9,z6]),(0,[z1306,z0,z1,z3,z9,z6]),(0,[z0,z1,z1307,z3,z9,z6]),(0,[z0,z141,z1,z32,z276,z6])],[(0,[z7,z0,z1,z3,z9,z181]),(0,[z0,z1,z3,z9,z637,z56])],[(0,[z0,z1,z3,z20,z6,z89]),(0,[z0,z172,z3,z50,z6,z56])],[(0,[z18,z0,z1,z3,z9,z6]),(0,[z7,z0,z133,z3,z9,z61]),(0,[z0,z1,z3,z20,z9,z1308])],[(0,[z76,z0,z1,z3,z208,z9]),(0,[z1309,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1310]),(0,[z0,z1,z3,z1311,z9,z6])],[(0,[z7,z0,z537,z1,z3,z6]),(0,[z184,z1,z3,z35,z9,z57]),(0,[z0,z1,z1312,z3,z9,z6]),(0,[z0,z1,z3,z1313,z9,z6])],[(0,[z0,z1,z3,z5,z313,z6])],[(0,[z0,z1,z375,z5,z9,z75]),(0,[z0,z349,z644,z1,z3,z5]),(0,[z0,z1,z3,z1314,z9,z6]),(0,[z28,z184,z1,z3,z9,z6]),(0,[z0,z3,z5,z9,z6,z1315])],[(0,[z74,z0,z304,z3,z9,z6]),(0,[z0,z1,z3,z5,z6,z1316]),(0,[z0,z1,z3,z120,z9,z6]),(0,[z0,z1,z3,z1317,z9,z6])],[(0,[z0,z1,z3,z1318,z9,z6])],[(0,[z0,z1,z3,z9,z15,z56])],[(0,[z0,z1,z3,z9,z1319,z6]),(0,[z1320,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z9,z1321])],[(0,[z22,z0,z141,z1,z276,z6]),(0,[z0,z1,z3,z1322,z9,z6]),(0,[z0,z1,z3,z1323,z9,z6])],[(0,[z0,z1,z3,z5,z6,z1324]),(0,[z0,z1,z3,z1325,z9,z6]),(0,[z0,z1,z219,z65,z9,z6])],[(0,[z1326,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1327,z9,z6]),(0,[z0,z1,z82,z386,z9,z6]),(0,[z76,z497,z1,z3,z5,z9])],[(0,[z0,z1,z3,z221,z344,z6]),(0,[z0,z474,z1,z82,z9,z6]),(0,[z0,z1,z689,z3,z5,z14])],[(0,[z0,z1,z375,z5,z9,z98]),(0,[z0,z1,z3,z1328,z9,z6]),(0,[z0,z3,z5,z50,z1199,z6]),(0,[z0,z1,z3,z1329,z9,z6]),(0,[z1330,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z151,z6,z14]),(0,[z0,z1,z3,z1331,z9,z6])],[(0,[z0,z1,z3,z1332,z9,z6]),(0,[z0,z1,z3,z5,z97,z61])],[(0,[z0,z537,z1,z3,z13,z6]),(0,[z7,z398,z1,z3,z9,z6]),(0,[z0,z1,z1333,z3,z9,z6])]],
   [[(0,[z74,z349,z19,z3,z5,z9]),(0,[z0,z1,z3,z520,z32,z6]),(0,[z1334,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z232,z9,z6]),(0,[z0,z1,z1335,z3,z9,z6]),(0,[z126,z1,z3,z407,z9,z6])],[(0,[z0,z1,z3,z1336,z9,z6]),(0,[z1337,z0,z1,z3,z9,z6])],[(0,[z0,z3,z13,z9,z357,z6])],[(0,[z0,z436,z112,z5,z9,z6]),(0,[z0,z1,z3,z20,z629,z6]),(0,[z0,z1,z3,z437,z9,z94])],[(0,[z0,z704,z3,z5,z9,z61])],[(0,[z0,z1,z3,z5,z342,z6]),(0,[z0,z1,z1338,z3,z9,z6]),(0,[z0,z1339,z1,z3,z9,z6]),(0,[z0,z141,z1,z472,z9,z6])],[(0,[z0,z1,z3,z9,z1340,z6]),(0,[z0,z1,z3,z1341,z9,z6]),(0,[z1342,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z903,z9,z6]),(0,[z0,z1,z3,z379,z9,z55])],[(0,[z0,z1,z3,z1343,z9,z6]),(0,[z0,z1,z3,z9,z6,z1344]),(0,[z0,z1,z3,z9,z6,z1345])],[(0,[z0,z1,z3,z924,z9,z6]),(0,[z0,z1,z3,z5,z9,z1346]),(0,[z1347,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z1348,z6]),(0,[z1349,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1350,z9,z6])],[(0,[z0,z1,z3,z1351,z5,z9]),(0,[z0,z1,z3,z68,z248,z6]),(0,[z0,z141,z1,z3,z355,z6])],[(0,[z0,z1352,z1,z5,z9,z6]),(0,[z0,z1,z49,z13,z65,z6])],[(0,[z114,z1,z3,z5,z1075,z6]),(0,[z0,z1,z3,z1353,z9,z6]),(0,[z0,z1,z3,z9,z6,z1354]),(0,[z0,z1,z3,z438,z9,z182]),(0,[z0,z1,z3,z1355,z9,z6]),(0,[z0,z1,z3,z9,z6,z1356])],[(0,[z0,z1,z3,z1357,z9,z6]),(0,[z411,z0,z1,z3,z9,z425]),(0,[z1358,z0,z1,z3,z9,z6]),(0,[z0,z100,z1,z303,z9,z6]),(0,[z0,z1,z82,z3,z1359,z6])],[(0,[z0,z1,z3,z1360,z9,z6]),(0,[z159,z0,z1,z3,z264,z6]),(0,[z0,z1,z3,z267,z9,z6]),(0,[z0,z1,z3,z5,z9,z1361]),(0,[z0,z1,z1362,z3,z9,z6]),(0,[z0,z1,z3,z206,z9,z149]),(0,[z0,z1,z3,z9,z1363,z6])],[(0,[z0,z1,z83,z32,z9,z6]),(0,[z0,z1,z3,z1364,z9,z6])],[(0,[z0,z1,z3,z5,z254,z6]),(0,[z1365,z0,z325,z1,z3,z6]),(0,[z0,z1,z3,z9,z6,z1366])],[(0,[z0,z1,z3,z1367,z9,z6])],[(0,[z76,z1,z3,z32,z9,z53]),(0,[z0,z1,z3,z294,z6,z56])],[(0,[z74,z0,z301,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1368]),(0,[z0,z1,z3,z1369,z9,z6]),(0,[z0,z1,z3,z1370,z9,z6])],[(0,[z0,z509,z1,z3,z35,z9]),(0,[z0,z509,z1,z49,z3,z5]),(0,[z0,z1,z3,z9,z6,z1371])],[(0,[z193,z25,z1,z4,z9,z6]),(0,[z0,z1,z3,z1372,z9,z6]),(0,[z0,z1,z3,z60,z313,z6]),(0,[z0,z1,z3,z9,z6,z1373])],[(0,[z307,z0,z644,z1,z5,z6]),(0,[z0,z1,z1374,z3,z9,z6]),(0,[z0,z1,z3,z85,z244,z6]),(0,[z0,z1,z3,z1375,z9,z6]),(0,[z0,z1,z3,z111,z156,z56])],[(0,[z0,z1,z3,z5,z1376,z6]),(0,[z0,z1,z3,z1377,z9,z6])],[(0,[z0,z1,z3,z1378,z9,z6]),(0,[z18,z0,z1,z261,z9,z6]),(0,[z1379,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z795,z344,z6])],[(0,[z0,z1,z375,z5,z9,z6]),(0,[z0,z3,z1380,z5,z9,z6]),(0,[z126,z0,z1,z3,z9,z290]),(0,[z0,z1,z3,z1381,z9,z6]),(0,[z0,z3,z283,z35,z9,z6]),(0,[z0,z1,z3,z9,z66,z6]),(0,[z0,z1,z3,z9,z6,z1382]),(0,[z0,z319,z1,z60,z9,z6])],[(0,[z0,z325,z1,z3,z60,z6]),(0,[z1383,z0,z1,z3,z9,z6]),(0,[z1384,z0,z1,z3,z9,z6]),(0,[z0,z59,z1,z5,z294,z38])],[(0,[z74,z307,z19,z5,z9,z6]),(0,[z7,z0,z1,z3,z294,z6]),(0,[z0,z1,z13,z1173,z9,z6]),(0,[z0,z1,z3,z278,z9,z6])],[(0,[z1,z780,z4,z5,z9,z6]),(0,[z0,z1,z3,z1385,z9,z6]),(0,[z0,z1,z3,z1386,z9,z6]),(0,[z0,z1,z3,z1387,z313,z6])],[(0,[z25,z1,z2,z4,z5,z6])],[(0,[z0,z1,z3,z9,z6,z1388]),(0,[z0,z509,z1,z3,z1389,z9]),(0,[z0,z1,z3,z9,z6,z1390])],[(0,[z7,z1,z3,z9,z608,z6]),(0,[z0,z1,z3,z1391,z9,z6]),(0,[z0,z1,z3,z1392,z9,z6]),(0,[z0,z1,z3,z1393,z9,z6])]],
   [[(0,[z0,z3,z321,z32,z9,z6]),(0,[z0,z1,z3,z1394,z9,z6]),(0,[z0,z100,z112,z82,z9,z6]),(0,[z0,z1,z1395,z3,z9,z6])],[(0,[z868,z307,z0,z1,z9,z6]),(0,[z0,z1,z186,z393,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1396]),(0,[z0,z1,z3,z9,z6,z290]),(0,[z0,z59,z1,z430,z9,z38]),(0,[z0,z39,z1,z5,z121,z14])],[(0,[z7,z0,z1,z852,z9,z6])],[(0,[z0,z1,z2,z82,z3,z6]),(0,[z0,z3,z5,z9,z1397,z6]),(0,[z0,z1,z3,z1398,z13,z9]),(0,[z0,z1,z49,z35,z65,z6])],[(0,[z0,z1,z3,z1399,z9,z6]),(0,[z0,z1,z3,z245,z9,z6]),(0,[z7,z0,z1,z3,z180,z6]),(0,[z0,z1,z1400,z3,z9,z6]),(0,[z0,z1,z1401,z3,z9,z6]),(0,[z292,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z329,z26,z6]),(0,[z0,z1,z3,z1402,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1403])],[(0,[z0,z1,z3,z1404,z9,z6]),(0,[z0,z1,z3,z1069,z350,z6]),(0,[z18,z0,z1,z3,z313,z6]),(0,[z0,z1,z1405,z5,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1406]),(0,[z0,z1,z3,z60,z342,z6]),(0,[z307,z0,z360,z1,z9,z6]),(0,[z0,z1407,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z1408,z6]),(0,[z1409,z0,z1,z3,z9,z6]),(0,[z0,z1410,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1411])],[(0,[z0,z1,z3,z1412,z9,z6]),(0,[z0,z1,z82,z3,z313,z6]),(0,[z0,z1,z3,z1413,z9,z6]),(0,[z0,z161,z1,z9,z6,z38]),(0,[z0,z1,z3,z1414,z9,z6]),(1,[z0,z1,z3,z9,z736])],[(0,[z0,z1,z3,z5,z180,z182])],[(0,[z7,z0,z349,z1,z3,z9]),(0,[z193,z168,z1,z3,z9,z6]),(0,[z0,z319,z1,z5,z50,z6]),(0,[z0,z227,z1,z3,z9,z965])],[(0,[z0,z1,z3,z1415,z9,z6]),(0,[z0,z1,z3,z60,z350,z6]),(0,[z0,z1,z3,z1416,z9,z6]),(0,[z0,z1,z3,z1417,z5,z6]),(0,[z0,z1,z3,z1418,z9,z6]),(0,[z0,z1,z3,z1419,z9,z6])],[],[(0,[z0,z227,z1,z3,z148,z6])],[(0,[z0,z1,z3,z1420,z9,z6]),(0,[z184,z0,z1,z3,z5,z313]),(0,[z0,z1,z3,z1421,z9,z6])],[(0,[z0,z1,z3,z1422,z9,z6]),(0,[z0,z1,z3,z1423,z9,z6]),(0,[z0,z1,z3,z9,z6,z1424])],[(0,[z0,z1,z3,z1425,z9,z6]),(0,[z0,z186,z3,z109,z9,z6]),(0,[z0,z1,z3,z1426,z9,z6]),(0,[z0,z1,z3,z20,z667,z6]),(0,[z0,z59,z1,z5,z9,z1017]),(0,[z0,z1427,z1,z3,z9,z6])],[(0,[z0,z1,z3,z9,z1428,z6]),(0,[z0,z1,z3,z9,z1429,z6]),(0,[z18,z0,z1,z42,z9,z6])],[(0,[z0,z1,z331,z9,z276,z6]),(0,[z0,z39,z1,z3,z209,z14])],[],[(0,[z0,z1,z3,z1430,z5,z6]),(0,[z184,z0,z1,z3,z9,z94]),(0,[z0,z1,z110,z13,z9,z138])],[(0,[z0,z509,z1,z3,z9,z56]),(0,[z1431,z0,z1,z3,z9,z6])],[(0,[z71,z789,z3,z5,z9,z6])],[(0,[z7,z0,z1,z3,z111,z156]),(0,[z7,z1,z3,z9,z6,z173]),(0,[z0,z1,z3,z1432,z9,z6]),(0,[z18,z76,z1,z3,z9,z53]),(0,[z0,z154,z1,z3,z35,z6])],[(0,[z76,z1,z3,z5,z9,z942]),(0,[z0,z1,z3,z20,z561,z6])],[(0,[z18,z0,z1,z3,z342,z6]),(0,[z0,z1,z3,z1433,z9,z6]),(0,[z224,z0,z1,z3,z846,z6]),(0,[z0,z1,z3,z1434,z9,z6]),(0,[z0,z1,z3,z268,z9,z56])],[(0,[z1,z3,z5,z9,z6,z1435]),(0,[z0,z1,z3,z1436,z9,z6]),(0,[z0,z1,z3,z1437,z9,z6])],[(0,[z0,z1,z375,z60,z9,z6]),(0,[z0,z1,z82,z3,z342,z6]),(0,[z0,z3,z5,z9,z6,z1438]),(0,[z0,z1,z3,z20,z264,z6]),(0,[z1439,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1440,z9,z6]),(0,[z0,z39,z1,z3,z56,z14])],[(0,[z0,z326,z1,z3,z5,z9]),(0,[z0,z1,z3,z1441,z9,z6]),(0,[z22,z1,z3,z377,z9,z6]),(0,[z7,z0,z141,z1,z276,z6]),(0,[z0,z59,z1,z5,z27,z38]),(0,[z1442,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1443,z9,z6])],[(1,[z1,z3,z5,z1075,z6]),(0,[z63,z1,z3,z13,z85,z6])],[(0,[z0,z1,z3,z1444,z9,z6]),(0,[z0,z1,z3,z1445,z9,z6]),(0,[z0,z1,z724,z5,z9,z6]),(0,[z1446,z0,z1,z3,z5,z6])]],
   [[(0,[z0,z1,z83,z320,z9,z6]),(0,[z25,z22,z1,z4,z9,z6]),(0,[z7,z0,z1,z3,z784,z6]),(0,[z1447,z0,z1,z3,z9,z6]),(0,[z0,z1448,z1,z3,z9,z6]),(0,[z0,z1,z3,z332,z9,z6]),(1,[z0,z1,z5,z9,z1017])],[(0,[z0,z1,z3,z1449,z9,z6]),(0,[z1450,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z6,z27]),(0,[z0,z1,z5,z65,z97,z6])],[(0,[z307,z0,z99,z1,z9,z6]),(0,[z0,z1,z3,z1451,z9,z6]),(0,[z0,z1,z3,z1026,z9,z6]),(0,[z0,z1,z3,z1452,z9,z6])],[(0,[z22,z171,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z50,z453])],[],[(0,[z71,z88,z3,z5,z9,z6]),(0,[z18,z0,z1,z3,z254,z6]),(0,[z0,z1,z3,z9,z6,z1453]),(0,[z0,z1,z3,z1454,z9,z6])],[(0,[z0,z1,z1455,z5,z9,z6])],[(0,[z0,z1,z3,z5,z1456,z6]),(0,[z0,z1,z82,z3,z254,z6]),(0,[z0,z1,z3,z9,z6,z1457]),(0,[z0,z1,z1014,z3,z9,z6]),(0,[z1458,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z1459,z6]),(0,[z0,z1,z3,z1460,z9,z6])],[(0,[z0,z1461,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1462]),(0,[z315,z1,z3,z5,z85,z6]),(0,[z0,z202,z3,z13,z9,z6]),(0,[z0,z1463,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1464,z9,z6]),(0,[z25,z1,z82,z4,z9,z6]),(0,[z0,z1,z1209,z367,z9,z6]),(0,[z0,z1,z3,z32,z9,z1224])],[(0,[z0,z1,z3,z5,z1465,z6]),(0,[z0,z3,z35,z679,z9,z6])],[(0,[z0,z1,z3,z1466,z294,z6])],[(0,[z0,z1,z3,z5,z6,z708]),(0,[z18,z0,z59,z1,z9,z38]),(0,[z0,z1,z3,z327,z573,z6])],[(0,[z0,z1,z1467,z3,z5,z9]),(0,[z0,z1468,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1469]),(0,[z0,z1,z3,z207,z9,z6]),(0,[z0,z1,z110,z35,z9,z138]),(0,[z0,z1,z3,z1470,z9,z6]),(0,[z0,z1,z49,z65,z66,z6])],[(0,[z0,z1,z3,z9,z6,z1471]),(0,[z0,z461,z3,z13,z9,z6]),(0,[z0,z1,z1472,z3,z9,z6]),(0,[z0,z1,z3,z846,z6,z56])],[(0,[z0,z1,z3,z1473,z5,z9]),(0,[z256,z270,z1,z3,z9,z6]),(0,[z76,z1,z3,z5,z9,z402])],[(0,[z452,z0,z1,z3,z9,z6]),(0,[z22,z1,z3,z479,z9,z6])],[(0,[z0,z1,z83,z348,z9,z6]),(0,[z333,z0,z3,z238,z9,z6])],[(0,[z0,z1,z3,z9,z1474,z6])],[(0,[z0,z1475,z1,z3,z9,z6]),(0,[z0,z1476,z1,z3,z9,z6]),(0,[z0,z1,z3,z206,z9,z736])],[(0,[z0,z1,z3,z9,z6,z1477]),(0,[z0,z1,z3,z1478,z9,z6]),(0,[z0,z1,z3,z9,z1479,z6])],[(0,[z0,z1,z3,z1480,z9,z6])],[(0,[z0,z1,z3,z1481,z9,z6]),(0,[z256,z0,z1,z3,z9,z6]),(0,[z0,z1,z1482,z3,z9,z6]),(0,[z63,z1,z3,z35,z85,z6]),(0,[z0,z154,z1,z3,z6,z56])],[(0,[z7,z0,z1,z3,z9,z15]),(0,[z0,z1,z3,z9,z6,z102])],[(0,[z0,z1,z3,z1483,z9,z6]),(0,[z0,z1,z3,z5,z1484,z6]),(0,[z0,z1,z3,z1485,z9,z6]),(0,[z0,z1,z3,z5,z1486,z6]),(0,[z0,z1,z3,z1487,z9,z6])],[(0,[z114,z1,z3,z5,z482,z6]),(0,[z0,z1488,z1,z3,z9,z6])],[(0,[z0,z326,z325,z1,z3,z5]),(0,[z0,z1,z3,z1489,z9,z6])],[(0,[z0,z1,z3,z1490,z9,z6]),(0,[z0,z1,z3,z9,z6,z1491]),(0,[z0,z1,z82,z328,z9,z6]),(0,[z0,z1,z3,z1492,z9,z6]),(0,[z0,z1,z3,z5,z97,z6])],[(0,[z452,z0,z1,z427,z3,z9]),(0,[z630,z1,z3,z5,z122,z6]),(0,[z17,z0,z1,z3,z9,z91])],[(0,[z1493,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z257,z56]),(0,[z1494,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1495,z9,z6])],[(0,[z0,z349,z537,z1,z3,z5]),(0,[z0,z1,z3,z1496,z9,z6])]],
   [[(0,[z0,z1,z3,z195,z350,z6]),(0,[z0,z1,z49,z5,z633,z6]),(0,[z0,z1,z3,z385,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1497]),(0,[z0,z1,z3,z1498,z9,z6]),(0,[z1499,z0,z1,z3,z9,z6]),(0,[z0,z1500,z1,z3,z9,z6])],[(0,[z0,z1501,z1,z3,z9,z6]),(0,[z11,z0,z217,z12,z9,z6]),(0,[z0,z1,z3,z9,z6,z1502]),(0,[z0,z1503,z1,z3,z9,z6]),(0,[z0,z1,z3,z784,z6,z56]),(0,[z135,z0,z1,z3,z5,z14])],[(0,[z0,z1,z3,z1504,z9,z6])],[(0,[z0,z1505,z3,z5,z9,z6]),(0,[z0,z1,z3,z1164,z9,z182]),(0,[z1506,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z6,z27])],[(0,[z0,z1,z3,z5,z1507,z6]),(0,[z0,z1,z3,z9,z6,z1508]),(0,[z0,z161,z1,z358,z9,z6])],[(0,[z0,z1,z3,z1509,z9,z6]),(0,[z0,z1,z1510,z3,z9,z6]),(0,[z1511,z0,z1,z3,z5,z9]),(0,[z0,z3,z5,z9,z1315,z61]),(0,[z0,z1512,z1,z3,z9,z6]),(0,[z0,z59,z1,z9,z531,z38]),(0,[z0,z1513,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1514]),(0,[z312,z1,z3,z541,z9,z6]),(0,[z0,z1,z1515,z3,z9,z6])],[(0,[z71,z88,z3,z60,z9,z6]),(0,[z0,z1,z3,z5,z1516,z6])],[(0,[z0,z1,z1517,z5,z9,z6]),(0,[z0,z1,z3,z68,z9,z6]),(0,[z0,z1,z1518,z3,z9,z6])],[(0,[z571,z0,z1,z3,z190,z6]),(0,[z18,z0,z1,z131,z9,z6]),(0,[z0,z1,z3,z1519,z9,z15])],[(0,[z0,z1,z403,z5,z9,z6]),(0,[z1520,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1521,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1522]),(0,[z0,z1,z331,z12,z9,z6]),(0,[z1523,z0,z1,z3,z5,z9]),(0,[z0,z1,z3,z1524,z9,z6])],[(0,[z25,z333,z0,z5,z9,z6]),(0,[z0,z1,z3,z1525,z9,z6]),(0,[z0,z1,z3,z5,z1526,z6]),(0,[z0,z1,z3,z9,z6,z1527])],[(0,[z0,z1,z1528,z3,z9,z6]),(0,[z175,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z1529,z9,z6])],[(0,[z0,z1,z375,z5,z254,z6]),(0,[z0,z1,z3,z1530,z9,z6]),(0,[z0,z1,z3,z1531,z9,z6])],[(0,[z333,z0,z3,z9,z6,z56]),(0,[z0,z1532,z1,z3,z9,z6]),(0,[z175,z1,z3,z31,z9,z6]),(0,[z0,z1,z3,z9,z1533,z6]),(0,[z0,z1,z3,z9,z182,z1502]),(0,[z0,z1,z3,z97,z6,z56])],[],[(0,[z0,z1,z3,z5,z1534,z6])],[(0,[z0,z1,z845,z5,z9,z6]),(0,[z333,z0,z3,z13,z9,z6]),(0,[z0,z188,z1,z3,z5,z14])],[(0,[z307,z0,z1,z20,z9,z6]),(0,[z0,z1,z3,z1535,z9,z6]),(0,[z0,z1,z3,z1536,z9,z6])],[(0,[z71,z0,z304,z3,z9,z6]),(0,[z0,z1,z1537,z3,z9,z6]),(0,[z7,z72,z1,z78,z9,z6]),(0,[z0,z1,z3,z1538,z9,z6]),(0,[z0,z1,z3,z5,z507,z14]),(0,[z0,z1,z186,z3,z9,z6]),(0,[z0,z1,z3,z1539,z9,z6]),(0,[z0,z154,z1,z5,z138,z6])],[(0,[z0,z1,z1540,z3,z9,z6]),(0,[z0,z1,z3,z20,z351,z6]),(0,[z18,z0,z1,z3,z6,z27])],[(0,[z0,z1,z1541,z5,z9,z6]),(0,[z25,z168,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1542]),(0,[z0,z1,z3,z1543,z9,z6]),(0,[z0,z1544,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z344,z6]),(0,[z0,z1,z3,z9,z6,z113])],[(0,[z0,z1545,z3,z5,z9,z6]),(0,[z0,z1,z82,z3,z6,z27]),(0,[z0,z1,z3,z1546,z9,z6])],[(0,[z0,z172,z606,z3,z5,z6]),(0,[z0,z1,z3,z1547,z9,z6]),(0,[z1548,z0,z1,z3,z9,z6])],[(0,[z0,z678,z3,z13,z9,z6]),(0,[z0,z1,z1549,z5,z9,z6]),(0,[z0,z39,z1,z3,z5,z97])],[(0,[z41,z0,z1,z3,z9,z6]),(0,[z7,z0,z1,z3,z1198,z6]),(0,[z0,z1,z3,z1550,z9,z6]),(0,[z0,z1,z3,z1551,z9,z6]),(0,[z41,z1,z3,z538,z9,z6])],[(0,[z71,z88,z82,z3,z9,z6]),(0,[z1,z3,z5,z85,z1075,z6]),(0,[z0,z1,z1007,z5,z9,z6]),(0,[z0,z1,z3,z1552,z9,z6]),(0,[z0,z1,z3,z1553,z9,z6]),(0,[z0,z1,z303,z9,z6,z38])],[(0,[z0,z349,z1,z3,z5,z9]),(0,[z22,z0,z1,z3,z313,z6]),(0,[z0,z107,z595,z3,z5,z6]),(0,[z0,z1,z3,z1554,z9,z6]),(0,[z1555,z0,z1,z3,z9,z6]),(0,[z1556,z0,z1,z3,z9,z6]),(0,[z0,z3,z13,z9,z6,z499]),(0,[z0,z1,z3,z9,z1557,z6])],[(0,[z0,z1,z3,z13,z111,z156]),(0,[z0,z1,z3,z9,z1558,z6])],[(0,[z0,z1,z3,z1559,z9,z6]),(0,[z184,z1,z3,z5,z9,z57]),(0,[z1560,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z97,z6])]],
   [[(0,[z0,z1,z1561,z5,z9,z6]),(0,[z0,z1,z3,z5,z1562,z6]),(0,[z0,z1,z3,z1364,z13,z6]),(0,[z0,z1,z3,z1563,z9,z6]),(0,[z0,z59,z1,z125,z9,z38])],[(0,[z0,z1,z3,z32,z500,z6]),(0,[z0,z1564,z1,z3,z9,z6]),(0,[z0,z1,z3,z1565,z9,z6]),(0,[z0,z1,z3,z1566,z9,z6])],[(0,[z307,z0,z537,z1,z5,z6]),(0,[z0,z360,z537,z1,z3,z6]),(0,[z0,z1,z3,z329,z248,z6]),(0,[z0,z3,z5,z1199,z26,z6])],[(0,[z0,z1,z3,z5,z9,z1567]),(0,[z44,z72,z0,z1,z9,z6]),(0,[z0,z1,z3,z9,z6,z1568]),(0,[z0,z509,z1,z3,z376,z9])],[(0,[z74,z19,z3,z20,z9,z6]),(0,[z0,z1,z3,z1569,z9,z6]),(0,[z0,z1,z3,z1570,z9,z6]),(0,[z0,z1,z3,z32,z313,z6])],[(0,[z0,z1,z3,z1571,z9,z6]),(0,[z0,z1,z3,z9,z6,z965]),(0,[z1572,z0,z1,z3,z9,z6])],[(0,[z0,z227,z141,z1,z276,z6]),(0,[z0,z1,z278,z9,z6,z121])],[(0,[z0,z1573,z3,z5,z9,z6]),(0,[z0,z1,z3,z1574,z9,z6])],[(0,[z1575,z0,z1,z3,z9,z6]),(0,[z0,z1,z1576,z5,z9,z6]),(0,[z0,z1,z3,z5,z351,z181]),(0,[z0,z1,z3,z5,z1577,z6]),(0,[z0,z319,z1,z32,z9,z6])],[(0,[z1578,z0,z1,z3,z9,z6]),(0,[z0,z59,z1,z5,z9,z38])],[(0,[z7,z0,z1,z3,z9,z6]),(0,[z0,z1579,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z1580,z6]),(0,[z0,z1,z3,z1581,z9,z6]),(0,[z0,z1,z3,z1582,z9,z6])],[(0,[z0,z1,z3,z1583,z9,z6]),(0,[z333,z0,z3,z35,z9,z6]),(0,[z214,z159,z1,z3,z9,z6]),(0,[z0,z133,z3,z5,z313,z61]),(0,[z0,z1,z1584,z3,z9,z6])],[(0,[z7,z168,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z1037,z6]),(0,[z0,z1,z3,z9,z6,z1585]),(0,[z0,z1,z3,z9,z6,z91])],[(0,[z63,z1,z3,z5,z1075,z6]),(0,[z0,z1586,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1587]),(0,[z0,z133,z3,z120,z9,z61]),(0,[z0,z1,z611,z5,z65,z6]),(0,[z0,z1339,z319,z1,z9,z6])],[(0,[z0,z1,z82,z158,z9,z6]),(0,[z0,z1,z3,z5,z9,z182])],[(0,[z22,z0,z1,z3,z342,z6]),(0,[z0,z1,z3,z1588,z9,z6])],[(0,[z0,z1,z3,z1589,z9,z6]),(0,[z18,z0,z1,z3,z97,z6])],[(0,[z0,z1590,z1,z3,z9,z6]),(0,[z0,z1,z3,z73,z9,z182]),(0,[z0,z1301,z154,z1,z3,z6])],[(0,[z214,z114,z1,z3,z9,z6]),(0,[z0,z1591,z1,z3,z9,z6]),(0,[z0,z1,z3,z1592,z9,z6]),(0,[z0,z1,z82,z3,z97,z6]),(0,[z0,z1,z3,z9,z1593,z6]),(0,[z0,z319,z1,z5,z276,z6])],[(0,[z71,z0,z301,z3,z9,z6]),(0,[z0,z1594,z3,z5,z9,z6]),(0,[z0,z301,z3,z13,z9,z6]),(0,[z0,z1,z3,z9,z1595,z6]),(0,[z0,z1,z3,z9,z6,z1596]),(0,[z0,z1,z3,z117,z6,z27])],[(0,[z25,z325,z1,z4,z5,z6]),(0,[z0,z1,z3,z1597,z9,z6]),(0,[z18,z0,z1,z2,z3,z6]),(0,[z0,z1,z3,z1364,z6,z102])],[(0,[z0,z1,z3,z190,z9,z6]),(0,[z1598,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1599,z9,z6]),(0,[z0,z1,z3,z1600,z9,z6]),(0,[z0,z1,z3,z1601,z9,z6]),(0,[z0,z1602,z1,z3,z9,z6])],[(0,[z0,z1,z3,z32,z342,z6]),(0,[z0,z1,z3,z5,z9,z1603]),(0,[z0,z1,z3,z35,z111,z156]),(0,[z0,z141,z1,z3,z361,z6]),(0,[z0,z1,z3,z20,z32,z6])],[(0,[z1604,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z20,z409,z6])],[(0,[z0,z1,z3,z206,z9,z290]),(0,[z0,z1,z3,z1605,z9,z6]),(0,[z0,z141,z509,z1,z5,z6]),(0,[z0,z1,z3,z1606,z9,z6])],[(0,[z0,z1,z3,z9,z87,z425]),(0,[z0,z1,z3,z32,z350,z6]),(0,[z0,z1,z3,z1607,z9,z6])],[(0,[z0,z325,z1,z82,z3,z6]),(0,[z0,z1,z3,z1519,z9,z6]),(0,[z0,z1,z5,z792,z276,z6])],[(0,[z0,z1,z3,z5,z6,z89]),(0,[z0,z141,z1,z5,z429,z6]),(0,[z0,z1,z3,z60,z9,z205])],[(0,[z74,z360,z19,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1308]),(0,[z0,z1,z3,z13,z9,z15]),(0,[z0,z1,z3,z9,z6,z1608]),(0,[z0,z1,z3,z5,z156,z522]),(0,[z1609,z0,z1,z3,z9,z6])],[(0,[z7,z289,z1,z3,z9,z6]),(0,[z0,z1,z3,z1610,z9,z6]),(0,[z0,z288,z3,z35,z9,z6]),(0,[z0,z1,z219,z674,z9,z6])]],
   [[(0,[z0,z39,z1,z3,z60,z14])],[(0,[z0,z3,z321,z9,z6,z56]),(0,[z1611,z0,z1,z3,z9,z6])],[(0,[z184,z1,z3,z60,z9,z57]),(0,[z0,z1,z3,z438,z351,z6])],[(0,[z0,z1,z3,z9,z6,z1612])],[(0,[z0,z1,z3,z9,z6,z1613]),(0,[z0,z1,z3,z1614,z9,z6])],[(0,[z0,z1,z3,z1615,z9,z6]),(0,[z0,z1,z3,z5,z1616,z6])],[(0,[z0,z1,z3,z5,z9,z1321])],[(0,[z168,z0,z1,z3,z9,z6]),(0,[z1617,z0,z1,z3,z9,z6])],[(0,[z0,z537,z1,z3,z1618,z6]),(0,[z0,z1,z3,z9,z6,z1619]),(0,[z0,z1,z602,z82,z9,z6]),(0,[z0,z1,z3,z68,z156,z6]),(0,[z0,z1,z3,z643,z32,z6]),(0,[z0,z1,z3,z5,z6,z1004])],[(0,[z0,z1,z3,z60,z9,z87])],[(0,[z0,z1,z3,z13,z9,z75]),(0,[z72,z1,z457,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z1620]),(0,[z0,z1,z3,z64,z86,z6]),(0,[z0,z1,z472,z585,z9,z6])],[(0,[z0,z1,z375,z32,z9,z6]),(0,[z333,z22,z0,z3,z9,z6]),(0,[z0,z1,z3,z5,z1621,z6]),(0,[z0,z1,z1622,z3,z9,z6]),(0,[z0,z1,z1623,z3,z9,z6]),(0,[z0,z1,z3,z60,z9,z698]),(0,[z0,z154,z1,z3,z117,z6])],[(0,[z0,z1,z3,z13,z6,z1054]),(0,[z0,z1624,z1,z3,z5,z6]),(0,[z0,z1,z3,z60,z851,z6])],[(0,[z0,z1,z3,z5,z9,z1625]),(0,[z184,z22,z1,z3,z9,z57]),(0,[z0,z81,z3,z635,z9,z6]),(0,[z0,z23,z3,z9,z6,z499]),(0,[z0,z1,z9,z6,z121,z1626])],[(0,[z0,z1,z3,z1627,z9,z6]),(0,[z0,z3,z5,z9,z6,z1628]),(0,[z279,z0,z1,z110,z9,z138])],[(0,[z1629,z0,z1,z3,z9,z6])],[],[(0,[z0,z1,z3,z5,z9,z1630]),(0,[z1098,z307,z0,z1,z9,z6])],[(0,[z28,z1,z3,z31,z9,z6])],[(0,[z0,z1,z3,z13,z9,z98])],[(0,[z0,z2,z3,z321,z5,z6]),(0,[z1631,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1632])],[(0,[z0,z1,z3,z6,z160,z89])],[(0,[z0,z1,z3,z5,z9,z942]),(0,[z184,z1,z82,z3,z9,z57]),(0,[z0,z1,z3,z9,z6,z1633]),(0,[z0,z1,z3,z9,z6,z94])],[(0,[z0,z1,z427,z3,z32,z9]),(0,[z0,z1,z3,z9,z6,z1634]),(0,[z22,z1,z3,z711,z9,z6]),(0,[z323,z0,z211,z3,z9,z6]),(0,[z0,z1,z3,z35,z9,z15]),(0,[z0,z1,z3,z1635,z9,z6])],[(0,[z0,z1,z3,z1636,z9,z6])],[(0,[z0,z1637,z1,z3,z9,z6]),(0,[z0,z1,z602,z12,z9,z6]),(0,[z0,z1,z82,z658,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1638]),(0,[z270,z1,z3,z8,z9,z6]),(0,[z76,z0,z1,z3,z5,z97]),(0,[z0,z1,z3,z1466,z9,z6])],[(0,[z0,z1639,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1640]),(0,[z0,z1,z3,z20,z6,z451]),(0,[z270,z1,z3,z210,z9,z6])],[(0,[z307,z0,z349,z1,z5,z9]),(0,[z1216,z0,z3,z321,z9,z6])],[(0,[z0,z1,z3,z9,z1641,z6]),(0,[z0,z62,z3,z13,z9,z6]),(0,[z0,z1,z3,z1642,z9,z6])],[(0,[z0,z1,z3,z1643,z9,z6]),(0,[z0,z1,z3,z1644,z9,z6]),(0,[z18,z0,z1,z49,z65,z6]),(0,[z0,z1,z3,z20,z134,z6])],[(0,[z0,z1,z3,z1645,z9,z6]),(0,[z0,z1,z3,z208,z9,z52]),(0,[z0,z1,z3,z379,z6,z395])]],
   [[(0,[z0,z1,z3,z60,z6,z89])],[(0,[z760,z0,z1,z3,z9,z6]),(0,[z0,z1646,z1,z3,z9,z6]),(0,[z1647,z0,z1,z3,z9,z6])],[(0,[z0,z1,z403,z82,z9,z6]),(0,[z7,z0,z1,z3,z313,z6]),(0,[z214,z1,z3,z85,z9,z6]),(0,[z18,z0,z1,z3,z1037,z6]),(0,[z0,z1,z3,z9,z6,z1648]),(0,[z0,z1,z5,z65,z792,z6])],[(0,[z0,z1,z3,z1649,z9,z6]),(0,[z0,z1,z3,z35,z9,z75]),(0,[z0,z1,z3,z996,z9,z98]),(0,[z0,z1,z3,z1650,z9,z6]),(0,[z0,z1,z3,z534,z9,z56]),(0,[z0,z1,z3,z65,z68,z6]),(0,[z0,z1651,z1,z3,z9,z6]),(0,[z0,z1,z42,z1209,z9,z6]),(0,[z1652,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z84,z190,z6]),(0,[z18,z0,z1,z3,z9,z182]),(0,[z279,z0,z1,z3,z9,z91]),(0,[z0,z1,z3,z9,z6,z139])],[(0,[z0,z1,z3,z1653,z9,z6]),(0,[z0,z1,z1654,z3,z9,z6]),(0,[z0,z3,z13,z9,z570,z6])],[(0,[z7,z312,z1,z3,z9,z6]),(0,[z0,z1,z82,z3,z9,z182])],[(0,[z617,z22,z1,z3,z9,z6]),(0,[z0,z1,z3,z1655,z9,z6])],[],[(0,[z1656,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1657,z9,z6]),(0,[z0,z1,z1658,z3,z9,z6]),(0,[z18,z0,z1,z1209,z9,z6])],[(0,[z74,z644,z19,z3,z5,z6])],[(0,[z0,z1,z3,z1659,z9,z6]),(0,[z0,z1660,z1,z3,z9,z6]),(0,[z0,z1,z82,z1209,z9,z6]),(0,[z0,z59,z1,z3,z9,z91])],[(0,[z0,z1,z3,z35,z9,z98]),(0,[z22,z0,z1,z3,z6,z27]),(0,[z0,z1,z3,z1661,z9,z6]),(0,[z0,z220,z3,z9,z6,z499])],[(0,[z0,z1,z3,z9,z6,z56])],[(0,[z11,z0,z3,z109,z9,z6])],[(0,[z0,z107,z3,z20,z26,z6])],[(0,[z0,z1,z3,z13,z9,z6]),(0,[z0,z1662,z1,z3,z9,z6]),(0,[z0,z1,z3,z1663,z9,z6]),(0,[z0,z1,z3,z1664,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1665]),(0,[z1666,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1667,z9,z6]),(0,[z1668,z0,z1,z3,z9,z6]),(0,[z18,z0,z1,z3,z6,z89]),(0,[z11,z0,z82,z12,z9,z6]),(0,[z0,z133,z3,z5,z9,z1315]),(1,[z0,z1,z3,z9,z965]),(0,[z0,z1,z3,z177,z9,z6]),(0,[z0,z1,z3,z1669,z9,z6])],[(0,[z7,z76,z1,z3,z9,z53]),(0,[z0,z1,z3,z1670,z9,z6]),(0,[z0,z1,z3,z32,z6,z27])],[(0,[z0,z1,z3,z9,z6,z1671]),(0,[z0,z1,z82,z3,z6,z89]),(0,[z0,z3,z253,z35,z9,z6]),(0,[z1672,z0,z1,z3,z9,z6])],[(0,[z7,z0,z1,z3,z342,z6]),(0,[z76,z0,z1,z3,z9,z290]),(0,[z0,z1,z3,z9,z1673,z6]),(0,[z0,z1,z3,z1674,z9,z6])],[(0,[z18,z333,z0,z3,z9,z6]),(0,[z72,z0,z1,z131,z9,z6]),(0,[z184,z1,z3,z195,z9,z57])],[(0,[z71,z88,z3,z32,z9,z6]),(0,[z0,z1,z3,z5,z9,z1675]),(0,[z0,z1,z3,z9,z1676,z6]),(0,[z0,z141,z1,z3,z244,z6])],[(0,[z0,z1,z820,z3,z9,z6]),(0,[z0,z1,z3,z1677,z9,z6])],[(0,[z289,z88,z1,z3,z9,z6]),(0,[z0,z1,z3,z494,z9,z6]),(0,[z1678,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z9,z524]),(0,[z0,z1,z1679,z3,z9,z6])],[(0,[z0,z1,z3,z1680,z9,z6])],[(0,[z312,z1,z19,z3,z9,z6]),(0,[z0,z1,z3,z1681,z9,z6]),(0,[z572,z0,z304,z3,z9,z6]),(0,[z0,z1,z3,z1682,z9,z6]),(0,[z0,z1,z3,z9,z182,z56]),(0,[z0,z1683,z1,z3,z9,z6]),(0,[z0,z1684,z1,z3,z9,z6]),(0,[z1685,z0,z1,z3,z9,z6]),(0,[z0,z39,z1,z3,z5,z703]),(0,[z0,z1,z3,z9,z6,z1686])],[(0,[z0,z1,z375,z320,z9,z6]),(0,[z0,z349,z1,z3,z20,z9]),(0,[z0,z1,z3,z9,z6,z1687]),(0,[z0,z1,z3,z5,z1688,z6])],[(0,[z0,z1,z3,z1689,z9,z6]),(0,[z0,z1,z3,z438,z9,z181]),(0,[z0,z3,z35,z13,z9,z6]),(0,[z21,z1,z3,z346,z9,z6]),(0,[z0,z1,z82,z3,z9,z1321]),(0,[z0,z161,z1,z16,z9,z6]),(0,[z0,z1,z3,z111,z244,z6]),(0,[z0,z1,z3,z1690,z9,z6])],[(0,[z22,z1,z3,z407,z9,z6]),(0,[z0,z1,z3,z1691,z9,z6]),(0,[z0,z3,z40,z50,z9,z6])],[(0,[z76,z0,z319,z1,z5,z9]),(0,[z0,z100,z112,z13,z9,z6]),(0,[z0,z1,z3,z20,z294,z6])]],
   [[(0,[z7,z0,z1,z3,z254,z6]),(0,[z0,z1,z3,z1692,z9,z6]),(0,[z0,z1,z3,z5,z61,z89]),(0,[z0,z1,z3,z5,z1693,z6]),(0,[z0,z59,z1,z82,z9,z38]),(0,[z0,z1,z110,z9,z138,z113])],[(0,[z11,z0,z558,z5,z9,z6]),(0,[z114,z0,z1,z852,z9,z6]),(0,[z1694,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z329,z9,z6])],[(0,[z0,z1,z3,z1695,z9,z6]),(0,[z0,z1,z3,z1696,z9,z6]),(0,[z0,z39,z1,z3,z139,z14])],[(0,[z1697,z0,z1,z3,z9,z6])],[(0,[z256,z114,z1,z3,z122,z6]),(0,[z0,z1,z13,z9,z6,z121])],[(0,[z0,z1,z3,z5,z9,z1698]),(0,[z0,z118,z1,z3,z32,z9]),(0,[z333,z0,z427,z3,z5,z9]),(0,[z63,z1,z3,z5,z85,z6]),(0,[z0,z1,z3,z35,z9,z1699])],[(0,[z175,z1,z19,z3,z9,z6]),(0,[z0,z3,z5,z9,z1700,z6]),(0,[z0,z1,z3,z586,z9,z6]),(0,[z1,z3,z13,z9,z6,z719])],[(0,[z0,z99,z1,z403,z9,z6]),(0,[z22,z0,z1,z3,z97,z6]),(0,[z7,z0,z59,z1,z9,z38]),(0,[z0,z1,z3,z1701,z9,z6]),(0,[z0,z1,z3,z13,z9,z108]),(0,[z44,z0,z1,z82,z9,z6]),(0,[z0,z1,z3,z5,z788,z6])],[(0,[z0,z1,z3,z1702,z9,z6]),(0,[z0,z1,z3,z5,z1703,z6]),(0,[z0,z272,z3,z13,z9,z6]),(0,[z0,z154,z1,z3,z32,z6])],[(0,[z0,z1,z3,z35,z9,z6]),(0,[z0,z1,z952,z5,z9,z6]),(0,[z0,z1,z3,z20,z180,z6])],[(0,[z0,z1,z3,z1704,z9,z6])],[(0,[z1705,z0,z1,z3,z9,z6]),(0,[z22,z0,z1,z2,z3,z6]),(0,[z0,z200,z3,z35,z9,z6]),(0,[z0,z277,z3,z13,z9,z6]),(0,[z0,z1,z5,z9,z6,z1017])],[(0,[z0,z1,z3,z1706,z9,z6])],[(0,[z0,z1,z3,z1473,z13,z9]),(0,[z0,z1,z3,z9,z6,z1707]),(0,[z0,z1,z3,z1389,z9,z6])],[(0,[z0,z349,z1,z3,z1708,z9]),(0,[z41,z25,z1,z4,z9,z6]),(0,[z0,z1,z3,z329,z106,z6]),(0,[z0,z1,z3,z1709,z9,z6]),(0,[z0,z141,z1,z20,z276,z6]),(0,[z0,z1,z3,z32,z97,z6])],[(0,[z0,z1,z3,z1710,z9,z6]),(0,[z0,z1,z1711,z3,z9,z6]),(0,[z0,z1,z3,z20,z248,z6])],[(0,[z18,z0,z1,z403,z9,z6]),(0,[z0,z1,z3,z1712,z9,z6]),(0,[z0,z1713,z3,z5,z9,z6]),(0,[z18,z184,z1,z3,z9,z57]),(0,[z0,z1,z3,z5,z1199,z6]),(0,[z0,z1,z3,z9,z6,z1626])],[(0,[z18,z0,z1,z331,z9,z6]),(0,[z0,z1,z3,z5,z9,z1714])],[(0,[z0,z1715,z1,z3,z9,z6]),(0,[z0,z1,z3,z1716,z9,z6]),(0,[z0,z1,z3,z32,z244,z6])],[(0,[z0,z1,z1717,z5,z9,z6]),(0,[z74,z118,z19,z3,z5,z9]),(0,[z25,z1,z4,z20,z9,z6]),(0,[z11,z0,z12,z9,z6,z56]),(0,[z0,z1,z3,z1718,z9,z6]),(0,[z0,z1,z3,z9,z1719,z6])],[(0,[z234,z1,z3,z5,z9,z53])],[(0,[z0,z1,z3,z9,z1720,z6]),(0,[z0,z1,z3,z9,z6,z1721])],[(0,[z11,z0,z12,z13,z9,z6])],[(0,[z0,z1,z3,z1722,z9,z6]),(0,[z1723,z0,z1,z3,z9,z6]),(0,[z0,z1,z9,z6,z1283,z102])],[(0,[z7,z0,z1,z3,z9,z1406]),(0,[z0,z1,z3,z9,z6,z1724]),(0,[z0,z1,z3,z1725,z9,z6]),(0,[z63,z1,z415,z3,z5,z6]),(0,[z44,z0,z1,z12,z9,z6]),(0,[z0,z100,z112,z35,z9,z6]),(0,[z1726,z0,z1,z3,z9,z6]),(0,[z0,z172,z3,z106,z50,z6]),(0,[z0,z1,z3,z9,z1727,z6])],[(0,[z0,z1,z3,z1728,z9,z6]),(0,[z0,z1,z3,z9,z61,z94]),(0,[z0,z141,z509,z1,z5,z9])],[(0,[z74,z613,z3,z5,z9,z6]),(0,[z1729,z1,z3,z5,z9,z6]),(0,[z0,z319,z1,z5,z9,z52]),(0,[z33,z0,z141,z1,z276,z6])],[(0,[z0,z1,z3,z1730,z9,z6]),(0,[z0,z1731,z3,z5,z9,z6]),(0,[z0,z1,z3,z5,z180,z181]),(0,[z0,z1,z3,z1732,z9,z6])],[(0,[z7,z1,z3,z711,z9,z6]),(0,[z0,z1,z3,z9,z6,z1733])],[(0,[z0,z1,z403,z32,z9,z6]),(0,[z0,z1734,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z507,z6]),(0,[z0,z1,z3,z1735,z9,z6]),(0,[z0,z1,z820,z9,z6,z56])],[(0,[z0,z112,z375,z5,z9,z6]),(0,[z0,z1,z3,z327,z9,z205])],[(0,[z184,z0,z1,z3,z208,z9]),(0,[z0,z1,z5,z9,z792,z6]),(0,[z0,z1,z110,z60,z9,z138]),(0,[z0,z1,z3,z9,z788,z6])]],
   [[(0,[z0,z1,z3,z1736,z9,z6]),(0,[z0,z1737,z1,z3,z9,z6]),(0,[z0,z1,z3,z1738,z9,z6]),(0,[z0,z1,z820,z13,z9,z6]),(0,[z0,z1,z3,z35,z9,z108])],[(0,[z0,z1,z3,z9,z412,z56])],[(0,[z0,z1,z3,z1739,z9,z6])],[(0,[z673,z1,z3,z5,z9,z57])],[(0,[z0,z107,z1,z3,z244,z6]),(0,[z144,z0,z3,z109,z9,z6])],[(0,[z0,z1,z3,z1740,z5,z6]),(0,[z1741,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1742,z9,z6])],[(0,[z0,z133,z3,z77,z9,z61]),(0,[z0,z1,z3,z1743,z9,z6]),(0,[z0,z1,z3,z9,z6,z1744])],[(0,[z0,z1,z1258,z5,z9,z6]),(0,[z0,z537,z1,z3,z716,z6]),(0,[z1745,z0,z1,z3,z5,z6])],[(0,[z63,z1,z3,z60,z85,z6]),(0,[z0,z1,z1746,z3,z9,z6]),(0,[z0,z1,z82,z259,z9,z6]),(0,[z0,z1,z3,z32,z95,z6])],[(0,[z0,z1,z3,z1747,z9,z6]),(0,[z0,z1,z3,z1748,z9,z6]),(0,[z28,z1,z3,z324,z9,z6])],[(0,[z0,z1,z3,z221,z313,z6]),(0,[z0,z1,z3,z1364,z6,z56])],[(0,[z1749,z0,z1,z3,z9,z6]),(0,[z114,z489,z1,z3,z5,z6]),(0,[z0,z1,z3,z1750,z9,z6])],[(0,[z71,z88,z3,z432,z9,z6]),(0,[z1751,z0,z1,z3,z9,z6]),(0,[z11,z0,z12,z586,z9,z6]),(0,[z0,z1,z3,z1364,z6,z61]),(0,[z0,z1,z219,z3,z9,z6]),(0,[z0,z1503,z154,z1,z3,z6]),(0,[z0,z1,z3,z1752,z9,z6])],[(0,[z74,z18,z19,z3,z9,z6]),(0,[z0,z1,z1753,z3,z9,z6]),(0,[z0,z1754,z1,z3,z9,z6]),(0,[z0,z1,z3,z208,z9,z87]),(0,[z0,z1,z1755,z3,z9,z6])],[(0,[z0,z1,z3,z1649,z342,z6]),(0,[z0,z1,z3,z1756,z350,z6]),(0,[z279,z0,z1,z3,z9,z412]),(0,[z0,z1,z1007,z32,z9,z6])],[(0,[z0,z1,z3,z20,z587,z6]),(0,[z11,z0,z12,z35,z9,z6]),(0,[z1757,z0,z1,z3,z9,z6]),(0,[z0,z39,z1,z3,z329,z6])],[(0,[z0,z1758,z1,z3,z9,z6]),(0,[z1759,z0,z1,z3,z9,z6]),(0,[z0,z1,z82,z9,z576,z6]),(0,[z1760,z0,z1,z3,z9,z6])],[(0,[z0,z1,z83,z20,z9,z6]),(0,[z0,z1,z131,z9,z276,z6]),(0,[z7,z0,z1,z3,z6,z27]),(0,[z184,z1,z3,z32,z9,z57]),(0,[z44,z0,z1,z112,z9,z6]),(0,[z0,z1,z3,z1761,z9,z6])],[(0,[z0,z1,z3,z711,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1762]),(0,[z63,z22,z1,z3,z85,z6]),(1,[z0,z1,z852,z9,z6]),(0,[z0,z509,z1,z5,z65,z9]),(0,[z0,z1763,z1,z3,z9,z6])],[(0,[z22,z0,z1,z49,z65,z6]),(0,[z76,z1,z3,z20,z9,z53]),(0,[z0,z1,z3,z5,z1764,z6]),(0,[z0,z1,z3,z9,z6,z1765]),(0,[z0,z1766,z1,z3,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1767]),(0,[z0,z1,z3,z9,z1768,z6]),(0,[z0,z1,z3,z1769,z9,z6]),(0,[z0,z1,z3,z438,z180,z6])],[(0,[z0,z1,z3,z1111,z5,z6]),(0,[z18,z0,z326,z1,z3,z9]),(0,[z0,z1,z3,z9,z425,z61]),(0,[z0,z1,z1014,z5,z9,z6]),(0,[z0,z1,z3,z635,z9,z6])],[(0,[z0,z1,z1770,z3,z9,z6]),(0,[z1771,z0,z1,z3,z9,z6]),(0,[z0,z304,z3,z35,z9,z6]),(0,[z0,z3,z64,z635,z9,z6]),(0,[z0,z1,z3,z9,z91,z56]),(0,[z0,z1,z110,z5,z9,z446])],[(0,[z0,z1,z3,z9,z1772,z6]),(0,[z0,z1,z3,z1773,z9,z6])],[(0,[z1774,z0,z1,z3,z9,z6])],[(0,[z333,z0,z3,z5,z9,z6]),(0,[z0,z349,z1,z3,z13,z9]),(0,[z0,z537,z1,z3,z32,z6]),(0,[z0,z1,z3,z5,z1775,z6]),(0,[z0,z1,z3,z1776,z9,z6]),(0,[z0,z1777,z1,z3,z9,z6]),(0,[z0,z3,z635,z50,z9,z6])],[(0,[z0,z360,z1,z3,z9,z6]),(0,[z0,z1778,z1,z3,z5,z6])],[(0,[z0,z1,z3,z1779,z9,z6]),(0,[z63,z1,z82,z3,z85,z6]),(0,[z0,z1,z3,z9,z6,z1780]),(0,[z0,z1,z1781,z3,z9,z6])],[(0,[z0,z1,z3,z1782,z9,z6]),(0,[z0,z1,z106,z1173,z9,z6])],[(0,[z25,z1,z780,z5,z9,z6]),(0,[z1783,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z1784,z6])],[(0,[z1785,z0,z1,z3,z9,z6])]],
   [[(0,[z0,z1,z3,z329,z156,z6]),(0,[z0,z1,z3,z1786,z9,z6])],[(0,[z114,z1,z3,z13,z122,z6])],[(0,[z0,z1,z3,z5,z1787,z6]),(0,[z0,z1,z3,z9,z6,z1788]),(0,[z63,z116,z1,z3,z5,z6]),(0,[z0,z1,z3,z120,z9,z212]),(0,[z0,z39,z1,z82,z3,z14]),(0,[z0,z1,z1789,z3,z9,z6])],[(0,[z307,z0,z1,z5,z9,z6]),(0,[z0,z1,z5,z9,z6,z1790]),(0,[z333,z0,z112,z5,z9,z6]),(0,[z0,z1,z3,z9,z1791,z6]),(0,[z184,z1,z3,z5,z57,z89])],[(0,[z0,z1,z3,z1792,z9,z6]),(0,[z0,z1,z1080,z427,z3,z9]),(0,[z126,z0,z1,z3,z9,z6]),(0,[z0,z1793,z1,z3,z9,z6]),(0,[z0,z1,z3,z1794,z9,z6]),(0,[z0,z112,z724,z5,z9,z6])],[(0,[z333,z0,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z351,z6]),(0,[z0,z1,z3,z1795,z9,z6]),(0,[z0,z1,z3,z9,z6,z1796]),(0,[z0,z1,z3,z5,z111,z156])],[(0,[z0,z1,z3,z1797,z9,z6]),(0,[z175,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z13,z254,z6]),(0,[z1798,z0,z1,z3,z9,z6]),(0,[z18,z0,z1,z247,z9,z6])],[(0,[z1799,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z239,z9,z56]),(0,[z292,z0,z1,z331,z9,z6]),(0,[z0,z1,z3,z430,z294,z6])],[(0,[z74,z537,z19,z3,z5,z6]),(0,[z22,z0,z1,z3,z6,z89]),(0,[z0,z1,z3,z73,z351,z6]),(0,[z0,z141,z1,z557,z5,z6]),(0,[z0,z509,z1,z3,z20,z9]),(0,[z1800,z0,z1,z3,z9,z6])],[(0,[z74,z7,z19,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1801]),(0,[z7,z310,z1,z3,z9,z6]),(0,[z0,z1,z3,z208,z9,z102])],[(0,[z0,z1,z3,z9,z6,z1802])],[(0,[z0,z1,z3,z1803,z9,z6]),(0,[z0,z1,z3,z1804,z9,z6]),(0,[z1805,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z1806]),(0,[z0,z59,z1,z5,z97,z38])],[(0,[z0,z1,z375,z9,z6,z56]),(0,[z7,z0,z1,z3,z97,z6]),(0,[z0,z1,z3,z1807,z9,z6]),(0,[z0,z509,z1,z3,z60,z9])],[(0,[z0,z1,z3,z5,z1808,z6]),(0,[z1809,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z58,z9,z6]),(0,[z0,z1,z3,z1810,z9,z6]),(0,[z0,z107,z3,z5,z1199,z6])],[(0,[z0,z569,z1,z3,z5,z14])],[(0,[z1811,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z1812,z6]),(0,[z0,z1,z3,z32,z6,z89]),(0,[z0,z1,z3,z64,z9,z6]),(0,[z1813,z0,z1,z3,z9,z6])],[(0,[z7,z0,z1,z2,z3,z6]),(1,[z0,z1,z3,z784,z6]),(0,[z184,z0,z1,z3,z9,z51]),(0,[z0,z1,z3,z1814,z9,z6])],[(0,[z1815,z0,z1,z3,z9,z6]),(0,[z333,z0,z326,z3,z5,z9]),(0,[z0,z1,z2,z3,z238,z6]),(0,[z0,z1,z1816,z3,z9,z6]),(0,[z0,z1,z3,z1817,z9,z6]),(0,[z0,z1,z3,z9,z6,z1818])],[(0,[z0,z1,z3,z1819,z9,z6]),(0,[z0,z1,z3,z1820,z9,z6]),(0,[z0,z1,z3,z6,z56,z89]),(0,[z0,z1,z3,z1821,z9,z6])],[(0,[z74,z19,z3,z5,z9,z6]),(0,[z1822,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1823,z9,z6])],[(0,[z0,z1,z1824,z3,z9,z6]),(0,[z0,z1825,z1,z3,z5,z9]),(0,[z7,z0,z154,z1,z3,z6]),(0,[z184,z659,z1,z3,z5,z9]),(0,[z184,z0,z1,z3,z9,z55]),(0,[z0,z1,z3,z1826,z9,z6]),(0,[z0,z1,z3,z1202,z9,z6]),(0,[z0,z1,z3,z9,z1827,z6]),(0,[z0,z1,z3,z1828,z9,z6])],[(0,[z0,z1,z1829,z5,z9,z6])],[(0,[z0,z1,z110,z9,z138,z56])],[(0,[z0,z1,z3,z9,z108,z1830]),(0,[z0,z1,z3,z1831,z9,z6])],[(0,[z18,z307,z0,z1,z9,z6]),(0,[z0,z1,z3,z35,z1348,z6]),(0,[z0,z141,z1,z5,z576,z6]),(0,[z0,z1,z3,z1832,z9,z6])],[(0,[z0,z1,z3,z376,z9,z524])],[(0,[z0,z1,z3,z1833,z9,z6]),(0,[z214,z22,z1,z3,z9,z6]),(0,[z114,z1,z3,z35,z122,z6])],[(0,[z0,z1,z3,z9,z6,z1834]),(0,[z0,z1835,z1,z3,z9,z6]),(0,[z0,z59,z1,z5,z92,z9])],[(0,[z0,z1,z3,z1836,z9,z6]),(0,[z1837,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z165,z9,z56]),(0,[z0,z1,z3,z9,z6,z1838]),(0,[z0,z141,z1,z276,z6,z56]),(0,[z0,z1,z3,z32,z9,z1620]),(0,[z0,z1839,z1,z3,z9,z6])],[(0,[z333,z0,z3,z60,z9,z6]),(0,[z0,z1,z3,z353,z9,z6]),(0,[z0,z1,z3,z1840,z9,z6])],[(0,[z0,z1,z943,z3,z9,z6]),(0,[z0,z1,z3,z1841,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1246]),(0,[z0,z1,z3,z35,z254,z6]),(0,[z0,z1,z602,z3,z9,z6]),(0,[z0,z1,z3,z151,z122,z6]),(0,[z1,z3,z9,z6,z719,z102]),(0,[z0,z107,z3,z26,z6,z56])]],
   [[(0,[z0,z1,z3,z5,z1842,z6]),(0,[z0,z341,z3,z635,z9,z6])],[(0,[z0,z1843,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z1844,z6]),(0,[z0,z1,z3,z93,z9,z6]),(0,[z1845,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z1846,z6]),(0,[z0,z1,z3,z9,z1847,z6])],[(0,[z0,z1,z427,z3,z5,z9])],[(0,[z1848,z0,z1,z3,z9,z6]),(0,[z0,z1849,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1850])],[(0,[z0,z161,z1,z82,z9,z6])],[(0,[z0,z326,z1,z3,z35,z9]),(0,[z0,z1,z3,z1851,z9,z6]),(0,[z0,z1,z3,z379,z9,z610])],[(0,[z22,z0,z1,z403,z9,z6]),(0,[z0,z1,z3,z1852,z9,z6]),(0,[z0,z1,z3,z1853,z9,z6]),(0,[z0,z1,z3,z9,z6,z1854])],[(0,[z0,z644,z1,z3,z5,z6]),(0,[z0,z172,z3,z140,z50,z6])],[(0,[z1,z3,z5,z9,z6,z942]),(0,[z0,z1,z3,z1855,z9,z6]),(0,[z0,z1,z3,z351,z6,z56]),(0,[z18,z0,z100,z112,z9,z6]),(0,[z0,z1,z3,z60,z111,z156])],[(0,[z1856,z0,z1,z3,z9,z6]),(0,[z41,z0,z1,z602,z9,z6]),(0,[z0,z1,z1857,z3,z9,z6]),(0,[z0,z1,z3,z1858,z9,z6])],[(0,[z0,z1,z3,z1859,z9,z6]),(0,[z0,z1,z780,z5,z9,z6]),(0,[z0,z1,z131,z12,z9,z6]),(0,[z0,z359,z3,z5,z9,z61]),(0,[z0,z1,z3,z9,z6,z1860])],[(0,[z1861,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1862])],[(0,[z0,z1,z3,z5,z1863,z6]),(0,[z0,z1,z3,z1864,z9,z6])],[],[(0,[z0,z1,z3,z5,z9,z1865]),(0,[z0,z1,z3,z1866,z9,z6]),(0,[z0,z1,z3,z1867,z5,z9]),(0,[z0,z141,z1,z376,z276,z6])],[(0,[z0,z1,z3,z1868,z9,z6]),(0,[z0,z1,z49,z5,z792,z6]),(0,[z0,z39,z1,z3,z197,z14])],[(0,[z18,z11,z0,z12,z9,z6]),(0,[z0,z107,z3,z129,z26,z6]),(0,[z0,z154,z1,z3,z60,z6]),(0,[z1869,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z75]),(0,[z333,z0,z82,z3,z9,z6]),(0,[z0,z1,z3,z1870,z9,z6])],[(0,[z0,z1,z1871,z5,z9,z6]),(0,[z0,z1,z3,z9,z1872,z6]),(0,[z0,z1,z3,z1873,z9,z6])],[(0,[z0,z1,z3,z1874,z9,z6]),(0,[z0,z1,z3,z1875,z9,z6]),(0,[z22,z1,z3,z9,z6,z487]),(0,[z0,z1,z1079,z5,z9,z6]),(0,[z0,z1,z3,z1876,z9,z6]),(0,[z184,z1,z3,z9,z57,z56]),(0,[z0,z1,z3,z388,z9,z6]),(0,[z0,z1,z3,z5,z6,z1054]),(0,[z0,z107,z3,z635,z9,z6]),(0,[z18,z0,z1,z9,z6,z225]),(0,[z0,z1,z3,z1417,z6,z56])],[(0,[z224,z0,z1,z1144,z9,z6]),(0,[z0,z1,z3,z9,z1877,z6])],[],[(0,[z0,z1878,z1,z3,z9,z6]),(0,[z0,z1,z3,z1879,z9,z6])],[(0,[z0,z172,z1,z3,z244,z6]),(0,[z0,z1,z82,z367,z9,z6])],[(0,[z71,z88,z3,z9,z6,z56])],[(0,[z262,z22,z1,z3,z9,z6]),(0,[z1880,z0,z1,z3,z9,z6]),(0,[z7,z0,z1,z49,z65,z6]),(0,[z184,z1,z3,z5,z9,z130]),(0,[z1881,z0,z1,z3,z9,z6]),(0,[z1882,z0,z1,z3,z9,z6]),(0,[z0,z1,z1455,z9,z6,z56])],[(0,[z0,z1,z3,z5,z9,z98]),(0,[z289,z1,z3,z8,z9,z6]),(0,[z18,z0,z1,z3,z351,z6]),(0,[z0,z1,z82,z393,z9,z6]),(0,[z18,z0,z1,z3,z111,z156])],[(0,[z0,z1,z1883,z5,z9,z6]),(0,[z0,z24,z3,z13,z9,z6]),(0,[z262,z1,z3,z31,z9,z6]),(0,[z1884,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1885,z9,z6]),(0,[z7,z0,z1,z900,z9,z6]),(0,[z0,z1,z82,z3,z351,z6]),(0,[z0,z1,z82,z3,z111,z156]),(0,[z0,z1,z3,z1015,z9,z6]),(0,[z0,z1,z3,z20,z573,z6]),(0,[z0,z1,z3,z151,z6,z467])],[(0,[z1886,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z194,z9,z6]),(0,[z41,z262,z1,z3,z9,z6]),(0,[z0,z1,z3,z1887,z9,z6]),(0,[z72,z0,z1,z331,z9,z6]),(0,[z0,z1,z3,z9,z6,z1888]),(0,[z1889,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1890,z9,z6]),(0,[z0,z326,z1,z2,z3,z5]),(0,[z0,z59,z1,z5,z9,z578]),(0,[z0,z1,z3,z1891,z9,z6])],[(0,[z7,z0,z1,z3,z9,z182]),(0,[z0,z107,z3,z167,z26,z6]),(0,[z0,z1892,z1,z3,z9,z6]),(0,[z1893,z0,z1,z3,z9,z6])]],
   [[(0,[z0,z1,z3,z5,z97,z52]),(0,[z0,z1,z3,z1019,z9,z6]),(0,[z0,z1,z472,z65,z9,z6])],[(0,[z0,z1894,z1,z3,z9,z6]),(0,[z0,z1,z3,z1895,z9,z6]),(0,[z0,z1,z3,z84,z788,z6])],[(0,[z0,z1184,z118,z1,z3,z9]),(0,[z0,z1,z3,z1896,z9,z6])],[(0,[z76,z0,z1,z3,z5,z313]),(0,[z0,z1,z3,z361,z9,z6])],[(0,[z1897,z0,z1,z3,z9,z6]),(0,[z1898,z1,z3,z5,z9,z6]),(0,[z279,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z1899,z6]),(0,[z0,z1,z3,z9,z6,z1900]),(0,[z0,z1,z3,z5,z1901,z6]),(0,[z0,z1,z3,z151,z32,z6]),(0,[z1,z3,z9,z6,z56,z719]),(0,[z1902,z0,z1,z3,z9,z6])],[(0,[z21,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z1903]),(0,[z0,z1,z1904,z3,z9,z6]),(0,[z0,z1,z3,z1905,z9,z6]),(0,[z115,z11,z0,z5,z9,z6]),(0,[z0,z509,z1,z3,z13,z9]),(0,[z0,z1,z110,z235,z9,z138])],[(0,[z0,z326,z1,z3,z9,z56]),(0,[z22,z0,z133,z3,z9,z61]),(0,[z0,z1,z3,z1906,z9,z6])],[(0,[z0,z1,z3,z1907,z9,z6]),(0,[z28,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z60,z9,z15]),(0,[z0,z1,z3,z1908,z9,z6])],[(0,[z0,z1,z3,z5,z9,z1909]),(0,[z22,z0,z537,z1,z3,z6]),(0,[z0,z1,z3,z1708,z9,z6]),(0,[z25,z333,z4,z5,z9,z6]),(0,[z76,z0,z1,z3,z9,z94]),(0,[z0,z1,z3,z1910,z9,z6]),(0,[z566,z0,z3,z40,z9,z6])],[(0,[z74,z19,z82,z3,z9,z6]),(0,[z22,z0,z1,z3,z9,z994]),(0,[z0,z133,z3,z13,z9,z61]),(0,[z1911,z0,z1,z3,z9,z6])],[(0,[z0,z1912,z1,z3,z9,z6]),(0,[z0,z347,z3,z283,z9,z6])],[(0,[z22,z0,z326,z1,z3,z9]),(0,[z0,z1,z3,z9,z52,z425]),(0,[z0,z1,z3,z9,z1913,z6]),(0,[z0,z1,z3,z296,z26,z6]),(0,[z0,z1,z9,z6,z1283,z56]),(0,[z0,z319,z39,z1,z5,z14])],[(0,[z7,z0,z1,z3,z6,z89]),(0,[z1914,z0,z1,z3,z9,z6])],[(0,[z1915,z0,z1,z3,z9,z6]),(0,[z0,z1,z110,z32,z9,z138])],[],[(0,[z0,z118,z1,z3,z5,z9]),(0,[z0,z1,z3,z1916,z9,z6]),(0,[z22,z1,z3,z362,z9,z6]),(0,[z0,z512,z3,z35,z9,z6]),(0,[z0,z1917,z1,z5,z9,z6]),(0,[z0,z1,z1918,z3,z9,z6])],[(0,[z323,z0,z1,z3,z9,z6]),(0,[z7,z333,z0,z3,z9,z6]),(0,[z0,z1,z3,z9,z216,z441])],[(0,[z0,z1,z3,z1919,z5,z6])],[(0,[z0,z1,z3,z5,z9,z1699]),(0,[z0,z1,z3,z881,z9,z6]),(0,[z0,z1,z1920,z3,z9,z6]),(0,[z0,z1,z3,z1921,z9,z6])],[(0,[z0,z1,z3,z60,z9,z75]),(0,[z0,z1,z3,z9,z6,z1922]),(0,[z0,z627,z3,z120,z9,z6])],[(0,[z1923,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1350,z344,z6]),(0,[z0,z1,z3,z1924,z9,z6])],[(0,[z21,z0,z304,z3,z9,z6]),(0,[z25,z0,z1,z331,z9,z6]),(0,[z0,z1,z3,z1076,z9,z6]),(0,[z0,z1,z1925,z35,z9,z6]),(0,[z0,z695,z3,z5,z50,z6]),(0,[z0,z509,z1,z3,z5,z14])],[(0,[z63,z1,z3,z32,z85,z6]),(0,[z11,z0,z1,z219,z9,z6])],[(0,[z452,z0,z326,z1,z3,z9]),(0,[z1926,z0,z1,z3,z9,z6])],[(0,[z22,z652,z1,z3,z9,z6]),(0,[z22,z1,z3,z346,z9,z6]),(0,[z11,z0,z12,z388,z9,z6]),(0,[z0,z1,z3,z1927,z9,z6]),(0,[z0,z1,z5,z9,z6,z1283]),(0,[z0,z1,z3,z32,z788,z6])],[(0,[z0,z1,z3,z254,z6,z56]),(0,[z307,z0,z1,z82,z9,z6]),(0,[z0,z1,z3,z32,z68,z6]),(0,[z18,z0,z1,z3,z9,z15]),(0,[z0,z396,z1,z3,z9,z55])],[(0,[z74,z307,z0,z5,z9,z6]),(0,[z0,z1,z3,z5,z1928,z6]),(0,[z0,z1,z1007,z106,z9,z6]),(0,[z0,z39,z1,z498,z3,z5])],[(0,[z1929,z0,z1,z3,z9,z6]),(0,[z0,z439,z3,z35,z9,z6]),(0,[z0,z1,z82,z3,z9,z15]),(0,[z0,z319,z1,z5,z111,z9])],[(0,[z0,z1,z3,z1930,z9,z75]),(0,[z0,z1,z3,z60,z9,z98]),(0,[z0,z1,z3,z1931,z9,z6]),(0,[z0,z319,z1,z5,z26,z6])],[(0,[z74,z19,z3,z5,z342,z6]),(0,[z0,z1,z403,z9,z6,z56]),(0,[z0,z349,z1,z403,z5,z9]),(0,[z0,z1932,z1,z3,z5,z6]),(0,[z292,z0,z100,z112,z9,z6]),(0,[z0,z59,z154,z1,z5,z9])],[(0,[z0,z1,z3,z9,z6,z1933]),(0,[z0,z3,z9,z6,z499,z102])]],
   [[(0,[z11,z0,z375,z5,z9,z6]),(0,[z0,z1,z3,z1934,z9,z6]),(0,[z1935,z0,z1,z3,z9,z6]),(0,[z0,z509,z1,z3,z177,z9]),(0,[z0,z1,z3,z355,z6,z14])],[(0,[z0,z1,z403,z13,z9,z6]),(0,[z0,z1,z3,z5,z9,z1936]),(0,[z0,z1,z3,z1937,z9,z6]),(0,[z1938,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1939,z9,z6])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z602,z42,z9,z6]),(0,[z0,z1,z3,z9,z1940,z6]),(0,[z0,z1941,z1,z3,z5,z6]),(0,[z0,z1,z3,z268,z9,z102]),(0,[z0,z1,z3,z1209,z9,z6]),(0,[z0,z1,z110,z3,z9,z91])],[(0,[z0,z1,z3,z5,z9,z1942]),(0,[z0,z133,z3,z35,z9,z61]),(0,[z0,z1,z3,z1943,z9,z6]),(0,[z0,z1,z3,z32,z9,z1714])],[(0,[z0,z1,z3,z1944,z9,z6]),(0,[z21,z0,z192,z3,z9,z6]),(0,[z0,z1,z112,z3,z1037,z6]),(0,[z0,z1,z3,z1945,z9,z6])],[(0,[z0,z349,z1,z3,z35,z9]),(0,[z0,z1,z3,z125,z294,z6])],[(0,[z18,z0,z1,z3,z9,z75]),(0,[z0,z1,z3,z1946,z9,z6]),(0,[z0,z100,z112,z5,z9,z6]),(0,[z0,z1,z3,z20,z313,z6])],[(0,[z0,z1,z3,z1947,z9,z6]),(0,[z0,z1,z3,z350,z6,z56]),(0,[z1948,z0,z1,z3,z9,z6])],[(0,[z0,z1,z82,z3,z9,z75]),(0,[z0,z1,z3,z1949,z9,z6]),(0,[z0,z1,z3,z5,z9,z524]),(0,[z0,z1,z3,z1950,z9,z6]),(0,[z0,z1,z3,z1951,z9,z6])],[(0,[z74,z19,z3,z5,z254,z6]),(0,[z0,z1,z3,z1952,z9,z6]),(0,[z0,z100,z112,z73,z9,z6])],[(0,[z0,z1,z1953,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1954]),(0,[z0,z1,z5,z9,z6,z1955]),(0,[z0,z319,z1,z20,z9,z6])],[(0,[z7,z0,z1,z403,z9,z6]),(0,[z0,z1,z1956,z3,z9,z6]),(0,[z7,z184,z1,z3,z9,z57]),(0,[z0,z1,z3,z1957,z9,z6])],[(0,[z0,z1,z3,z342,z6,z56]),(0,[z0,z1,z3,z9,z1958,z6]),(0,[z0,z431,z3,z35,z9,z6])],[(0,[z0,z1,z3,z1959,z9,z6]),(0,[z0,z1,z3,z64,z296,z6]),(0,[z0,z172,z3,z20,z50,z6]),(0,[z0,z1,z3,z1960,z9,z6]),(0,[z0,z1,z3,z32,z6,z395]),(0,[z0,z202,z3,z9,z6,z102])],[(0,[z0,z1,z3,z5,z9,z108])],[(0,[z18,z0,z1,z3,z9,z98]),(0,[z0,z1,z3,z5,z1065,z6]),(0,[z0,z1,z3,z9,z1961,z6]),(0,[z63,z1,z3,z5,z6,z130])],[(0,[z0,z1,z219,z4,z9,z6]),(0,[z371,z0,z1,z3,z68,z6]),(1,[z1,z3,z5,z9,z942]),(0,[z0,z1,z3,z9,z1962,z6])],[(0,[z0,z1,z82,z3,z9,z98]),(0,[z0,z1,z3,z1963,z9,z6]),(0,[z0,z1,z3,z9,z6,z1964])],[(0,[z74,z19,z375,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z1965]),(0,[z18,z0,z1,z502,z9,z6]),(0,[z790,z1,z3,z13,z9,z6]),(0,[z18,z0,z1,z303,z9,z6])],[(0,[z0,z1,z3,z5,z6,z1966]),(0,[z0,z1,z3,z1967,z9,z6]),(0,[z0,z133,z3,z9,z61,z102]),(0,[z0,z1,z3,z5,z9,z1968]),(0,[z0,z509,z1,z3,z5,z111]),(0,[z0,z1917,z1,z60,z9,z6])],[(0,[z0,z1,z3,z9,z6,z1969]),(0,[z0,z1,z3,z1970,z9,z6]),(0,[z0,z1,z3,z1971,z9,z6])],[(0,[z0,z1201,z325,z1,z3,z6]),(0,[z0,z1972,z1,z3,z5,z9]),(0,[z0,z1973,z1,z3,z5,z6]),(0,[z63,z1,z3,z85,z6,z56])],[(0,[z0,z1,z3,z5,z1974,z6]),(0,[z0,z1,z3,z1975,z9,z6]),(0,[z0,z1,z110,z647,z5,z9])],[(0,[z0,z1,z3,z9,z6,z1976])],[(0,[z0,z1977,z3,z5,z9,z6]),(0,[z1978,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z1979,z9,z6]),(0,[z0,z521,z3,z35,z9,z6]),(0,[z0,z1,z3,z1980,z9,z6]),(0,[z0,z1,z1981,z3,z9,z6])],[(0,[z0,z1,z3,z20,z342,z6])],[(0,[z0,z1,z3,z60,z9,z6]),(0,[z0,z1,z403,z35,z9,z6]),(0,[z25,z1,z427,z4,z5,z9]),(0,[z0,z1,z3,z9,z6,z1982]),(0,[z0,z1,z3,z9,z6,z1983]),(0,[z0,z1,z3,z1984,z9,z6])],[],[(0,[z0,z1,z3,z20,z9,z1346])],[(0,[z18,z63,z1,z3,z85,z6]),(0,[z76,z1,z3,z9,z143,z53]),(0,[z0,z1,z3,z20,z350,z6]),(0,[z0,z141,z1,z5,z276,z6])],[(0,[z22,z0,z100,z112,z9,z6]),(0,[z0,z1,z3,z9,z441,z957]),(0,[z0,z1,z3,z208,z9,z56])],[(0,[z0,z537,z118,z1,z3,z5]),(0,[z0,z59,z1,z13,z9,z38]),(0,[z0,z1,z3,z1985,z9,z6])]],
   [[(0,[z0,z1,z3,z13,z9,z441]),(0,[z0,z1,z3,z208,z9,z61]),(0,[z0,z1,z3,z9,z1986,z6])],[(0,[z0,z1,z427,z82,z3,z9]),(0,[z0,z1,z3,z1987,z9,z6]),(0,[z0,z1,z3,z1387,z9,z6]),(0,[z1988,z0,z1,z3,z9,z6])],[(0,[z25,z1,z4,z5,z9,z6]),(0,[z0,z1,z3,z1989,z9,z6]),(0,[z0,z1,z3,z20,z9,z1361])],[(0,[z0,z1,z3,z1930,z9,z6])],[(0,[z0,z1,z1990,z3,z9,z6])],[(0,[z0,z537,z1,z3,z5,z6]),(0,[z0,z1,z3,z13,z9,z182]),(0,[z0,z1,z3,z1991,z9,z6]),(0,[z0,z1,z3,z244,z248,z6]),(0,[z0,z1,z3,z20,z9,z1992])],[(0,[z0,z644,z1,z3,z20,z6]),(0,[z11,z0,z724,z5,z9,z6]),(0,[z0,z1,z3,z1993,z9,z6]),(0,[z1994,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z5,z254,z75]),(0,[z0,z349,z1,z3,z9,z56]),(0,[z0,z1,z3,z1995,z9,z6]),(0,[z0,z1,z3,z9,z1996,z6]),(0,[z0,z1,z820,z5,z9,z6])],[(0,[z0,z99,z118,z1,z3,z9]),(0,[z0,z1,z3,z9,z1997,z6]),(0,[z224,z1,z3,z9,z6,z173])],[(0,[z0,z325,z1,z3,z238,z6]),(0,[z0,z326,z1,z3,z238,z9]),(0,[z0,z1,z2,z3,z1792,z6]),(0,[z0,z1,z3,z5,z6,z1998]),(0,[z0,z1,z5,z9,z6,z1999]),(0,[z76,z1,z3,z9,z53,z56]),(0,[z0,z100,z112,z60,z9,z6]),(0,[z0,z124,z3,z13,z9,z52]),(0,[z0,z1,z3,z327,z111,z156])],[(0,[z0,z1,z3,z13,z9,z453]),(0,[z0,z1,z3,z2000,z9,z6])],[(0,[z0,z1,z3,z2001,z9,z6]),(0,[z0,z1,z3,z9,z6,z2002]),(0,[z0,z1,z82,z389,z9,z6]),(0,[z2003,z0,z1,z3,z9,z6])],[(0,[z333,z0,z3,z32,z9,z6]),(0,[z0,z1,z3,z167,z9,z15])],[(0,[z0,z1,z375,z20,z9,z6]),(0,[z0,z1,z3,z9,z6,z34]),(0,[z18,z0,z509,z1,z3,z9])],[(0,[z0,z1,z82,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z2004]),(0,[z0,z1,z3,z9,z2005,z6])],[(0,[z0,z1,z2006,z3,z9,z6]),(1,[z0,z1,z5,z792,z6]),(0,[z0,z1,z3,z2007,z9,z6])],[(0,[z0,z1,z3,z5,z254,z98]),(0,[z159,z0,z1,z3,z190,z6]),(0,[z22,z0,z1,z3,z111,z156]),(0,[z224,z0,z1,z3,z784,z6]),(0,[z0,z1,z3,z9,z2008,z6])],[(0,[z18,z0,z118,z1,z3,z9]),(0,[z2009,z0,z1,z3,z9,z6]),(0,[z7,z0,z326,z1,z3,z9]),(0,[z0,z1,z3,z60,z9,z363]),(0,[z0,z1,z3,z60,z9,z108]),(0,[z0,z1,z3,z5,z9,z1017])],[(0,[z0,z1,z3,z2010,z9,z6]),(0,[z0,z1,z2011,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z2012]),(0,[z0,z1,z3,z13,z6,z89]),(0,[z0,z1,z3,z2013,z9,z6]),(0,[z0,z1,z2014,z3,z9,z6]),(0,[z0,z1,z303,z9,z6,z380])],[(0,[z0,z1,z3,z2015,z9,z6])],[(0,[z0,z1,z3,z2016,z9,z6]),(0,[z0,z1,z3,z2017,z9,z6]),(0,[z0,z1,z3,z9,z2018,z6]),(0,[z63,z1,z3,z5,z85,z441]),(0,[z63,z0,z1,z3,z5,z108]),(0,[z0,z81,z3,z283,z9,z6]),(0,[z18,z0,z1,z511,z9,z6]),(0,[z0,z1,z3,z9,z6,z55])],[(0,[z0,z1,z3,z5,z2019,z6]),(0,[z0,z1,z3,z2020,z9,z6]),(0,[z0,z1,z3,z9,z6,z2021]),(0,[z0,z1,z3,z2022,z9,z6])],[(0,[z18,z0,z1,z83,z9,z6]),(0,[z0,z1,z3,z32,z111,z156])],[(0,[z18,z0,z1,z427,z3,z9]),(0,[z0,z1,z2023,z3,z9,z6]),(0,[z2024,z0,z1,z3,z9,z6]),(0,[z0,z59,z1,z35,z9,z38]),(0,[z0,z1,z3,z5,z2025,z6])],[(0,[z0,z1,z82,z83,z9,z6]),(0,[z0,z1,z3,z2026,z9,z6]),(0,[z0,z1,z3,z35,z9,z441]),(0,[z0,z1,z2027,z3,z9,z6])],[(0,[z0,z1,z3,z2028,z9,z6]),(0,[z0,z2029,z1,z3,z9,z6]),(0,[z0,z1,z3,z2030,z9,z6])],[(0,[z0,z1,z3,z2031,z9,z6]),(0,[z2032,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2033,z9,z6]),(0,[z0,z1,z5,z1173,z9,z6])],[(0,[z307,z22,z0,z1,z9,z6]),(0,[z0,z1,z3,z5,z2034,z6]),(0,[z0,z3,z283,z9,z6,z61])],[(0,[z0,z1,z3,z9,z6,z1830]),(0,[z18,z0,z1,z3,z9,z524]),(0,[z0,z1,z3,z9,z6,z2035])],[(0,[z0,z1,z3,z9,z6,z2036]),(0,[z114,z496,z1,z3,z5,z6]),(0,[z0,z1,z3,z35,z9,z182]),(0,[z0,z1,z3,z60,z9,z251])],[(0,[z63,z1,z3,z5,z85,z453]),(1,[z0,z1,z820,z9,z6]),(0,[z0,z227,z1,z3,z9,z1321]),(0,[z0,z1,z82,z3,z9,z524])]],
   [[(0,[z0,z1,z83,z5,z9,z6]),(0,[z11,z0,z12,z60,z9,z6]),(0,[z0,z1,z3,z120,z9,z94]),(0,[z420,z0,z1,z3,z244,z6]),(0,[z0,z1,z3,z84,z32,z6])],[(0,[z0,z933,z1,z3,z9,z6]),(0,[z0,z1,z3,z2037,z9,z6]),(0,[z0,z1,z2038,z3,z9,z6]),(0,[z44,z0,z1,z42,z9,z6]),(0,[z18,z0,z1,z9,z6,z121])],[(0,[z0,z1,z3,z255,z32,z6]),(0,[z0,z1,z3,z2039,z9,z6]),(0,[z0,z1,z3,z9,z6,z2040])],[(0,[z0,z1,z3,z5,z287,z14]),(0,[z0,z1,z3,z35,z9,z453]),(0,[z18,z0,z1,z3,z9,z108]),(0,[z0,z1,z82,z9,z6,z121])],[(0,[z0,z1,z3,z20,z364,z6]),(0,[z0,z1,z3,z406,z106,z6]),(0,[z44,z0,z1,z265,z9,z6]),(0,[z18,z0,z1,z3,z1065,z6])],[(0,[z25,z1,z4,z60,z9,z6]),(0,[z0,z1,z3,z2041,z9,z6]),(0,[z0,z1,z82,z3,z9,z108])],[(0,[z18,z0,z172,z3,z50,z6]),(0,[z0,z1,z2042,z3,z9,z6])],[(0,[z0,z1,z78,z303,z9,z6])],[(0,[z333,z0,z3,z2043,z9,z6]),(0,[z114,z1,z3,z5,z122,z6])],[(0,[z18,z0,z1,z375,z9,z6]),(0,[z0,z1,z3,z2044,z9,z6]),(0,[z2045,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z1398,z5,z9]),(0,[z0,z1,z3,z117,z9,z6]),(0,[z0,z1,z3,z84,z355,z6])],[(0,[z0,z1,z82,z375,z9,z6]),(0,[z193,z0,z1,z502,z9,z6]),(0,[z0,z1,z3,z9,z524,z56]),(0,[z0,z1,z49,z5,z6,z490])],[(0,[z0,z1,z3,z35,z6,z89])],[(0,[z0,z349,z360,z1,z3,z9]),(0,[z0,z1,z3,z2046,z9,z6]),(0,[z159,z1,z3,z589,z9,z6])],[(0,[z0,z112,z418,z5,z9,z6]),(0,[z0,z1,z3,z195,z9,z6]),(0,[z2047,z1,z3,z5,z9,z6]),(0,[z0,z1,z3,z2048,z9,z6]),(0,[z0,z1,z3,z180,z6,z56])],[(0,[z0,z118,z1,z82,z3,z9]),(0,[z0,z1,z3,z2049,z9,z6])],[(0,[z0,z1,z131,z3,z9,z6]),(0,[z22,z0,z1,z3,z9,z15])],[(0,[z0,z1,z3,z5,z2050,z6]),(0,[z0,z1,z3,z5,z2051,z6]),(0,[z0,z1,z3,z2052,z9,z6])],[(0,[z0,z1,z3,z2053,z9,z6]),(0,[z0,z154,z1,z82,z3,z6]),(0,[z0,z431,z3,z64,z9,z6])],[(0,[z0,z1,z3,z2054,z9,z6]),(0,[z7,z307,z0,z1,z9,z6]),(0,[z0,z1,z3,z2055,z9,z6]),(0,[z0,z1,z3,z2056,z9,z6]),(0,[z18,z0,z1,z9,z169,z6])],[(0,[z0,z2057,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z160]),(0,[z0,z1,z3,z5,z9,z2058]),(0,[z0,z1,z3,z9,z6,z2059]),(0,[z0,z2060,z1,z3,z9,z6]),(0,[z0,z141,z1,z303,z9,z6]),(0,[z0,z1,z3,z327,z355,z6])],[(0,[z0,z1,z3,z2061,z9,z6]),(0,[z0,z1,z331,z581,z9,z6]),(0,[z0,z1,z3,z20,z6,z27])],[(0,[z18,z71,z88,z3,z9,z6]),(0,[z0,z1,z3,z20,z29,z6]),(0,[z0,z1,z3,z2062,z9,z6]),(0,[z2063,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z2064,z9,z6]),(0,[z0,z1,z3,z296,z50,z6]),(0,[z0,z1,z3,z32,z9,z15]),(0,[z0,z1,z3,z2065,z9,z6])],[(0,[z2066,z0,z1,z3,z9,z6]),(0,[z0,z3,z2067,z5,z9,z6]),(0,[z114,z0,z1,z3,z190,z6]),(0,[z0,z2068,z1,z3,z5,z6]),(0,[z0,z1,z3,z77,z344,z6]),(0,[z2069,z0,z1,z3,z9,z6])],[(0,[z71,z88,z3,z20,z9,z6]),(0,[z0,z1,z3,z9,z6,z2070]),(0,[z0,z1,z49,z3,z151,z6]),(0,[z0,z1,z3,z2071,z9,z6])],[(0,[z0,z1,z3,z35,z9,z2072])],[(0,[z0,z1,z3,z9,z2073,z6]),(0,[z0,z1,z3,z282,z9,z6]),(0,[z0,z1,z3,z9,z6,z2074]),(0,[z0,z161,z1,z3,z9,z6])],[(0,[z22,z0,z1,z3,z9,z75]),(0,[z0,z1,z472,z82,z9,z6])],[(0,[z0,z1,z3,z2075,z9,z6]),(0,[z2076,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z111,z156,z189])],[(0,[z0,z1,z3,z20,z190,z6]),(0,[z0,z1,z3,z167,z9,z6])],[]],
   [[(0,[z0,z1,z3,z2077,z9,z6]),(0,[z2078,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z2079,z9,z6]),(0,[z0,z1,z2,z3,z20,z6])],[(0,[z0,z2080,z1,z3,z9,z6]),(0,[z0,z1,z3,z2081,z9,z6]),(0,[z0,z1,z3,z1222,z9,z6])],[(0,[z0,z1,z3,z32,z9,z75]),(0,[z312,z1,z3,z8,z9,z6]),(0,[z7,z0,z100,z112,z9,z6]),(0,[z0,z1,z3,z2082,z9,z6]),(0,[z0,z1,z3,z9,z6,z2083]),(0,[z0,z3,z635,z35,z9,z6]),(0,[z0,z1,z3,z9,z2084,z6]),(0,[z0,z1,z3,z2085,z9,z6])],[(0,[z0,z644,z1,z3,z13,z6]),(0,[z0,z1,z3,z751,z9,z6]),(0,[z184,z0,z1,z3,z9,z290]),(0,[z0,z1,z3,z2086,z9,z6])],[(0,[z22,z0,z1,z3,z9,z98]),(0,[z0,z1,z3,z2087,z9,z6]),(0,[z193,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z844]),(0,[z0,z1,z1079,z32,z9,z6])],[(0,[z0,z59,z1,z131,z9,z6]),(0,[z0,z2088,z1,z3,z9,z6])],[(0,[z0,z1,z3,z2089,z9,z6]),(0,[z0,z349,z99,z1,z3,z9])],[(0,[z0,z1,z3,z2090,z9,z6]),(0,[z0,z1,z3,z2091,z9,z6]),(0,[z0,z1,z3,z2092,z9,z6]),(0,[z0,z1,z3,z2093,z9,z6]),(0,[z289,z1,z3,z9,z6,z53])],[(0,[z0,z1,z3,z5,z9,z814]),(0,[z11,z22,z0,z12,z9,z6]),(0,[z0,z704,z3,z5,z26,z6])],[(0,[z0,z1,z3,z2094,z9,z6]),(0,[z0,z1,z3,z1037,z9,z6]),(0,[z0,z227,z1,z259,z9,z6]),(0,[z0,z1,z3,z9,z56,z55])],[(0,[z0,z1,z2095,z3,z9,z6]),(0,[z0,z1,z3,z2096,z9,z6]),(0,[z0,z1,z3,z2097,z9,z6]),(0,[z7,z11,z0,z12,z9,z6]),(0,[z2098,z0,z1,z3,z9,z6]),(0,[z114,z1,z3,z60,z122,z6]),(0,[z0,z563,z1,z3,z9,z149])],[(0,[z0,z1,z3,z32,z9,z98]),(1,[z1,z3,z711,z9,z6]),(0,[z0,z1,z2099,z5,z9,z6])],[(0,[z0,z1,z3,z329,z65,z6]),(0,[z0,z1,z3,z208,z9,z162])],[(0,[z0,z1,z304,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z2100]),(0,[z0,z1,z3,z5,z9,z2101]),(0,[z2102,z1,z3,z5,z9,z6])],[(0,[z0,z1,z3,z5,z6,z2103])],[(0,[z0,z1,z3,z60,z254,z6]),(0,[z0,z1,z3,z2104,z9,z6]),(0,[z0,z2105,z1,z3,z9,z6]),(0,[z0,z1,z3,z20,z97,z6]),(0,[z0,z1,z3,z2106,z9,z6]),(0,[z0,z1,z2107,z3,z9,z6])],[(0,[z0,z1,z3,z2108,z9,z6])],[(0,[z0,z1,z3,z2109,z9,z6]),(0,[z18,z0,z1,z542,z9,z6]),(0,[z0,z556,z3,z5,z9,z61]),(0,[z0,z1,z3,z2110,z9,z6]),(0,[z619,z0,z277,z3,z9,z6])],[(0,[z0,z1,z3,z1618,z9,z6]),(0,[z0,z1,z3,z2111,z9,z6]),(0,[z0,z124,z3,z283,z9,z6])],[(0,[z2112,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z61,z51]),(0,[z0,z141,z1,z82,z276,z6]),(0,[z0,z1,z3,z125,z9,z6])],[(0,[z7,z0,z1,z3,z351,z6]),(0,[z2113,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2114,z9,z6]),(0,[z0,z39,z1,z3,z32,z14])],[(0,[z114,z22,z1,z3,z122,z6]),(0,[z0,z2115,z1,z3,z9,z6]),(0,[z2116,z0,z1,z3,z9,z6])],[],[(0,[z0,z1,z3,z2117,z9,z6]),(0,[z0,z1,z2118,z3,z9,z6]),(0,[z0,z1,z3,z2119,z9,z6]),(0,[z0,z1,z3,z2120,z9,z6]),(0,[z0,z1,z3,z9,z61,z55])],[(0,[z0,z1,z3,z5,z9,z732]),(0,[z262,z1,z614,z3,z9,z6])],[(0,[z0,z325,z1,z3,z5,z6]),(0,[z184,z0,z1,z3,z9,z425]),(0,[z0,z1,z3,z5,z846,z6]),(0,[z0,z1,z3,z5,z351,z182])],[(0,[z0,z1,z3,z2121,z9,z6]),(0,[z0,z1,z3,z327,z9,z6])],[(0,[z0,z1,z3,z2122,z9,z6]),(0,[z0,z1,z3,z5,z706,z156]),(0,[z0,z1,z3,z9,z87,z736])],[(0,[z193,z0,z1,z3,z1065,z6]),(0,[z0,z1,z82,z648,z9,z6]),(0,[z0,z1,z3,z5,z2123,z6]),(0,[z0,z1,z3,z355,z111,z6])],[(0,[z0,z1,z3,z208,z9,z6]),(0,[z0,z1,z3,z9,z610,z56])],[(0,[z114,z1,z82,z3,z122,z6])]],
   [[],[(0,[z0,z1,z3,z2124,z9,z6]),(0,[z0,z1,z3,z2125,z9,z6]),(0,[z0,z1,z3,z2126,z9,z6]),(0,[z0,z1,z3,z235,z9,z6])],[(0,[z22,z0,z1,z3,z9,z6]),(0,[z22,z1,z3,z538,z9,z6]),(0,[z0,z141,z509,z1,z5,z276])],[(0,[z0,z1,z3,z774,z5,z6]),(0,[z0,z1,z3,z2127,z9,z6]),(0,[z0,z1,z3,z2128,z9,z6]),(0,[z22,z0,z509,z1,z3,z9]),(0,[z2129,z0,z1,z3,z9,z6]),(0,[z33,z0,z1,z3,z95,z6])],[(0,[z0,z1,z1925,z5,z9,z6]),(0,[z0,z537,z1,z82,z3,z6]),(0,[z0,z1,z3,z2130,z9,z6]),(0,[z0,z1,z3,z9,z108,z56]),(0,[z0,z1,z3,z9,z6,z1112]),(0,[z2131,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2132,z9,z6])],[],[(0,[z0,z1,z3,z2133,z9,z6]),(0,[z0,z1,z3,z2134,z9,z6])],[(0,[z22,z0,z118,z1,z3,z9]),(0,[z2135,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2136,z9,z6]),(0,[z0,z1,z1405,z60,z9,z6])],[(0,[z0,z133,z3,z9,z61,z56])],[(0,[z0,z1,z3,z32,z9,z6]),(0,[z0,z1,z3,z9,z6,z2137]),(0,[z0,z1,z2,z427,z3,z5]),(0,[z0,z1,z3,z2138,z9,z6]),(0,[z0,z112,z3,z109,z9,z6]),(0,[z0,z1,z9,z6,z139,z121])],[(0,[z0,z1461,z118,z1,z3,z9]),(0,[z0,z1,z3,z9,z2139,z6]),(0,[z0,z1,z3,z2140,z9,z6])],[(0,[z0,z1,z83,z5,z342,z6]),(0,[z0,z1,z3,z2141,z9,z6])],[(0,[z0,z3,z35,z1026,z9,z6])],[(0,[z22,z0,z1,z83,z9,z6]),(0,[z0,z1,z301,z3,z9,z6]),(0,[z0,z1,z3,z2142,z9,z6]),(0,[z0,z1,z3,z9,z80,z56]),(0,[z0,z1,z2143,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z2144])],[(0,[z0,z1,z3,z9,z98,z1834]),(0,[z22,z0,z1,z427,z3,z9]),(0,[z0,z2145,z1,z3,z9,z6]),(0,[z63,z1,z3,z354,z85,z6]),(0,[z0,z1,z3,z9,z181,z1424]),(0,[z0,z1,z805,z13,z9,z6])],[(0,[z224,z289,z1,z3,z9,z6]),(0,[z0,z1,z3,z1950,z6,z27]),(0,[z2146,z0,z1,z3,z9,z6])],[(0,[z74,z403,z19,z5,z9,z6])],[(0,[z262,z0,z1,z3,z9,z6]),(0,[z0,z133,z3,z5,z9,z61]),(0,[z0,z1,z16,z3,z9,z149])],[(0,[z0,z3,z120,z283,z9,z6])],[(0,[z22,z0,z1,z3,z9,z524]),(0,[z2147,z0,z1,z3,z9,z6]),(0,[z184,z1,z3,z20,z9,z57]),(0,[z44,z0,z1,z186,z9,z6])],[(0,[z0,z1,z3,z320,z9,z75]),(0,[z0,z326,z1,z3,z1441,z9]),(0,[z0,z1,z3,z269,z9,z6])],[],[(0,[z0,z1,z83,z5,z254,z6]),(0,[z0,z1,z3,z9,z2148,z6]),(0,[z0,z1,z3,z2149,z9,z6])],[(0,[z22,z0,z1,z9,z6,z121])],[(0,[z0,z100,z112,z32,z9,z6]),(0,[z256,z1,z3,z616,z9,z6])],[(0,[z22,z0,z1,z3,z9,z108]),(0,[z0,z1,z3,z5,z1359,z6])],[(0,[z0,z1,z3,z2150,z9,z6]),(0,[z0,z1,z277,z3,z9,z6]),(0,[z2151,z0,z1,z3,z9,z6]),(0,[z2152,z0,z1,z3,z9,z6]),(0,[z0,z2153,z1,z3,z9,z6]),(0,[z0,z1,z3,z32,z9,z524]),(0,[z0,z1,z32,z9,z6,z121])],[(0,[z0,z2154,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z2155,z6])],[(0,[z0,z360,z1,z403,z9,z6]),(0,[z333,z0,z12,z5,z9,z6]),(0,[z22,z0,z172,z3,z50,z6]),(0,[z7,z0,z1,z3,z1863,z6]),(0,[z2156,z0,z1,z3,z9,z6]),(0,[z76,z312,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z2157])],[(0,[z0,z1,z3,z190,z26,z6]),(0,[z0,z192,z3,z35,z9,z6]),(0,[z0,z1,z3,z5,z2158,z6]),(0,[z0,z1,z3,z5,z9,z1315]),(0,[z0,z1,z3,z2159,z5,z6])],[(0,[z292,z0,z277,z3,z9,z6]),(0,[z0,z161,z1,z42,z9,z6]),(0,[z0,z2160,z3,z5,z9,z6]),(0,[z0,z1,z3,z60,z9,z51])],[(0,[z22,z0,z1,z375,z9,z6]),(0,[z18,z25,z1,z4,z9,z6]),(0,[z0,z1,z2,z3,z13,z6]),(0,[z0,z211,z3,z13,z9,z6]),(0,[z184,z1,z213,z3,z5,z9]),(0,[z0,z23,z3,z35,z9,z6])]],
   [[(0,[z0,z1,z3,z5,z9,z2161]),(0,[z0,z1,z3,z9,z2162,z6]),(0,[z0,z1,z3,z32,z9,z108]),(0,[z0,z105,z1,z3,z9,z51])],[(0,[z7,z0,z1,z3,z9,z75]),(0,[z0,z1,z3,z9,z2163,z6]),(0,[z0,z1,z3,z2164,z9,z6]),(0,[z0,z1,z3,z1841,z6,z89]),(0,[z0,z1,z3,z2165,z9,z6])],[(0,[z312,z1,z3,z9,z57,z6]),(0,[z0,z3,z106,z40,z9,z6])],[(0,[z0,z1,z3,z5,z9,z2166]),(0,[z0,z1,z3,z1876,z9,z441]),(0,[z0,z1,z331,z9,z138,z6]),(0,[z0,z1,z3,z2167,z9,z6])],[(0,[z0,z1,z3,z9,z6,z2168])],[(0,[z0,z1,z3,z2043,z9,z6]),(0,[z0,z1,z3,z2169,z9,z6]),(0,[z126,z184,z1,z3,z9,z57]),(0,[z0,z1,z3,z2170,z9,z6])],[(0,[z0,z1,z3,z2171,z9,z6]),(0,[z0,z1,z3,z6,z2172,z89]),(0,[z0,z1,z3,z1364,z5,z6])],[(0,[z2173,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2174,z9,z6]),(0,[z0,z1,z3,z60,z1459,z6])],[(0,[z0,z1,z2175,z3,z9,z6]),(0,[z2176,z0,z1,z3,z9,z6]),(0,[z292,z0,z1,z542,z9,z6]),(0,[z0,z1,z3,z244,z6,z14]),(0,[z18,z0,z1,z9,z421,z6]),(0,[z0,z39,z1,z3,z9,z55])],[(0,[z0,z1,z3,z2054,z254,z6]),(0,[z0,z1,z1014,z9,z6,z56])],[(0,[z7,z0,z1,z3,z9,z98]),(0,[z1365,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z2177]),(0,[z0,z1,z3,z2178,z9,z6])],[(0,[z2179,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z2180,z6])],[(0,[z0,z1,z3,z5,z9,z2181]),(0,[z22,z71,z88,z3,z9,z6]),(0,[z0,z1,z3,z9,z6,z2182]),(0,[z0,z1,z3,z9,z2183,z6]),(0,[z0,z1,z5,z9,z1017,z38])],[(0,[z422,z0,z1,z3,z5,z14])],[(0,[z0,z1,z3,z2184,z9,z6]),(0,[z2185,z0,z1,z3,z9,z6]),(0,[z0,z1,z303,z3,z9,z6]),(0,[z0,z1,z3,z2186,z9,z6]),(0,[z2187,z0,z1,z3,z9,z6])],[(0,[z11,z0,z12,z32,z9,z6])],[(0,[z0,z1,z2188,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z2189]),(0,[z0,z1,z737,z9,z6,z121])],[(0,[z0,z1,z3,z720,z9,z6]),(0,[z0,z1,z3,z2190,z9,z6]),(0,[z0,z1,z3,z9,z2191,z6]),(0,[z0,z1,z3,z5,z2192,z6]),(0,[z0,z1,z3,z2193,z9,z6]),(0,[z0,z1,z3,z5,z111,z1004])],[(0,[z71,z3,z510,z5,z9,z6]),(0,[z11,z0,z267,z12,z9,z6]),(0,[z18,z0,z1,z3,z2123,z6])],[(0,[z0,z326,z1,z3,z2149,z9]),(0,[z256,z0,z1,z852,z9,z6]),(0,[z114,z1,z3,z245,z122,z6]),(0,[z0,z1,z3,z9,z6,z2194]),(0,[z0,z1,z3,z9,z6,z2195])],[(0,[z25,z1,z4,z32,z9,z6]),(0,[z0,z133,z3,z60,z9,z61])],[(0,[z0,z1,z3,z2196,z9,z6]),(0,[z0,z349,z1,z3,z32,z9]),(0,[z270,z0,z1,z3,z9,z6]),(0,[z2197,z0,z1,z3,z9,z6]),(0,[z18,z0,z319,z1,z9,z6])],[(0,[z307,z0,z1,z9,z6,z56]),(0,[z0,z1,z3,z5,z9,z2198]),(0,[z0,z1,z3,z2199,z9,z6])],[(0,[z452,z0,z325,z1,z3,z6])],[(0,[z7,z63,z1,z3,z85,z6]),(0,[z0,z1,z3,z430,z97,z6])],[(0,[z307,z0,z1,z13,z9,z6]),(0,[z0,z1,z3,z2200,z9,z6]),(0,[z18,z114,z1,z3,z122,z6]),(0,[z0,z1,z3,z9,z2201,z6]),(0,[z790,z1,z3,z5,z9,z6]),(0,[z0,z319,z1,z5,z9,z6])],[(0,[z0,z1,z3,z320,z9,z6]),(0,[z7,z0,z1,z1014,z9,z6]),(0,[z0,z1,z852,z5,z9,z6])],[(0,[z0,z1,z3,z2202,z9,z6]),(0,[z0,z1,z3,z13,z351,z6])],[(0,[z74,z289,z1,z3,z9,z6]),(0,[z0,z1,z3,z9,z56,z453]),(0,[z0,z1,z3,z13,z344,z6]),(0,[z0,z1,z2203,z3,z9,z6]),(0,[z0,z172,z3,z5,z50,z6]),(0,[z150,z168,z1,z3,z9,z6])],[(0,[z0,z1,z2204,z5,z9,z6]),(0,[z0,z1,z3,z9,z6,z2205]),(0,[z0,z1,z3,z9,z6,z2206])],[(0,[z0,z1,z3,z432,z9,z6]),(0,[z0,z1,z3,z2207,z9,z6]),(0,[z0,z1,z3,z9,z6,z2208]),(0,[z0,z1,z3,z2209,z9,z6]),(0,[z0,z141,z509,z1,z3,z5])],[]],
   [[(0,[z0,z1,z3,z2210,z9,z6]),(0,[z7,z270,z1,z3,z9,z6]),(0,[z0,z1,z3,z2211,z9,z6])],[(0,[z0,z1,z3,z2212,z9,z6])],[(1,[z0,z1,z3,z1364,z6]),(0,[z0,z1,z3,z9,z2213,z6])],[(0,[z0,z1,z3,z2214,z9,z6]),(0,[z0,z1,z3,z5,z9,z2215]),(0,[z0,z1,z3,z9,z6,z2172])],[(0,[z0,z1,z2216,z5,z9,z6]),(0,[z0,z1,z3,z5,z2217,z6]),(0,[z0,z1,z2218,z3,z9,z6])],[(0,[z551,z0,z1,z3,z9,z290]),(0,[z0,z1,z3,z60,z9,z526]),(0,[z0,z1,z820,z9,z6,z102]),(0,[z0,z2219,z1,z3,z5,z9]),(0,[z0,z1,z3,z197,z9,z6])],[(0,[z74,z19,z3,z9,z6,z56]),(0,[z0,z1,z3,z9,z6,z2220]),(0,[z0,z1,z3,z2221,z9,z6]),(0,[z0,z1,z3,z60,z9,z149]),(0,[z0,z1,z3,z176,z32,z6]),(0,[z0,z1,z49,z20,z65,z6])],[(0,[z0,z2222,z1,z3,z9,z6]),(0,[z0,z1,z3,z5,z9,z441]),(0,[z0,z1,z3,z9,z103,z56])],[(0,[z0,z644,z1,z403,z5,z6]),(0,[z7,z0,z509,z1,z3,z9]),(0,[z0,z133,z82,z3,z9,z61])],[(0,[z74,z19,z3,z13,z9,z6]),(0,[z25,z0,z1,z3,z1065,z6]),(1,[z0,z3,z5,z1199,z6])],[(0,[z0,z1,z427,z3,z35,z9]),(0,[z0,z1,z3,z2223,z9,z6])],[(0,[z0,z1,z403,z60,z9,z6]),(0,[z28,z126,z1,z3,z9,z6]),(0,[z7,z1,z3,z616,z9,z6]),(0,[z184,z0,z1,z3,z5,z89]),(0,[z2224,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z348,z9,z6]),(0,[z7,z0,z118,z1,z3,z9]),(0,[z0,z1,z3,z5,z350,z6]),(0,[z0,z1,z3,z9,z6,z2225]),(0,[z2226,z0,z1,z3,z9,z6])],[(1,[z0,z1,z3,z1037,z6])],[(0,[z0,z1,z5,z9,z2227,z6]),(0,[z0,z1,z3,z2228,z9,z6])],[(0,[z0,z644,z1,z3,z35,z6]),(0,[z0,z1,z3,z84,z296,z6])],[(0,[z0,z1,z3,z2229,z9,z6])],[(0,[z0,z1,z3,z5,z9,z453]),(0,[z0,z100,z186,z112,z9,z6])],[(0,[z7,z0,z1,z83,z9,z6]),(0,[z307,z0,z1,z35,z9,z6]),(0,[z0,z1,z3,z2230,z9,z6]),(0,[z0,z1,z2231,z3,z9,z6])],[(0,[z7,z0,z1,z427,z3,z9])],[(0,[z0,z2232,z1,z3,z5,z6]),(0,[z0,z2233,z1,z5,z9,z6]),(0,[z0,z1,z3,z5,z9,z1992]),(0,[z0,z1,z3,z5,z2234,z6]),(0,[z0,z1,z3,z35,z351,z6]),(1,[z0,z1,z1209,z9,z6])],[(0,[z0,z1,z2235,z3,z9,z6]),(0,[z0,z1,z3,z35,z344,z6]),(0,[z18,z0,z107,z3,z26,z6])],[(0,[z0,z1,z78,z219,z9,z6]),(0,[z2236,z0,z1,z3,z9,z6]),(0,[z0,z1,z2237,z3,z9,z6]),(0,[z18,z0,z1,z433,z9,z6]),(0,[z18,z0,z154,z1,z3,z6])],[(0,[z0,z1,z3,z2238,z9,z6]),(0,[z0,z1,z3,z84,z361,z6])],[(0,[z22,z0,z1,z3,z254,z6]),(0,[z7,z0,z1,z3,z9,z524]),(0,[z7,z1,z3,z274,z9,z6]),(0,[z63,z1,z3,z58,z85,z6]),(0,[z0,z1,z331,z367,z9,z6]),(0,[z0,z1,z3,z2239,z9,z6]),(0,[z0,z1,z2240,z3,z9,z6]),(0,[z0,z1,z3,z155,z111,z156])],[(0,[z0,z325,z1,z3,z20,z6]),(0,[z0,z326,z1,z3,z20,z9]),(0,[z0,z100,z1,z219,z9,z6]),(0,[z0,z1,z3,z2241,z9,z6]),(0,[z0,z1,z3,z788,z248,z6])],[(0,[z63,z0,z1,z3,z190,z6]),(0,[z114,z1,z3,z32,z122,z6]),(0,[z184,z1,z3,z9,z57,z160]),(0,[z0,z1,z3,z2242,z9,z6]),(0,[z0,z1,z3,z111,z361,z6]),(0,[z0,z1,z3,z2243,z9,z6])],[(0,[z0,z1,z3,z2244,z5,z9]),(0,[z0,z1,z3,z2245,z9,z6]),(0,[z0,z100,z112,z5,z9,z182])],[(0,[z22,z0,z1,z3,z2050,z6]),(0,[z7,z0,z1,z9,z6,z121]),(0,[z114,z1,z3,z207,z122,z6]),(0,[z184,z0,z1,z1014,z9,z6]),(0,[z0,z1,z3,z2246,z9,z6]),(0,[z0,z1,z3,z2247,z9,z6])],[(0,[z0,z326,z1,z3,z60,z9]),(0,[z0,z1,z3,z2248,z9,z6]),(0,[z0,z1,z3,z40,z9,z6]),(0,[z0,z1,z3,z9,z138,z51])],[(0,[z0,z1,z3,z5,z1160,z6]),(0,[z7,z0,z1,z3,z9,z108])],[(0,[z0,z1,z3,z32,z254,z6]),(0,[z0,z1,z3,z2249,z9,z6]),(0,[z22,z0,z59,z1,z9,z38]),(0,[z7,z0,z1,z3,z1065,z6]),(0,[z0,z1,z3,z1254,z9,z6]),(0,[z0,z3,z163,z35,z9,z6]),(0,[z0,z172,z3,z60,z50,z6]),(0,[z0,z1,z3,z9,z52,z51])]],
   [[(0,[z0,z1,z3,z30,z9,z6]),(0,[z193,z0,z1,z131,z9,z6]),(0,[z0,z509,z1,z3,z2007,z9])],[(0,[z455,z22,z1,z3,z9,z6]),(0,[z7,z0,z172,z3,z50,z6]),(0,[z0,z1,z3,z2250,z9,z6]),(0,[z0,z1,z3,z2251,z9,z6])],[(0,[z74,z19,z3,z35,z9,z6]),(0,[z1,z3,z5,z9,z942,z53]),(0,[z18,z0,z1,z338,z9,z6]),(0,[z0,z1,z3,z2252,z9,z6])],[(0,[z0,z1,z3,z9,z52,z55]),(0,[z0,z141,z1,z219,z9,z6]),(0,[z0,z1,z3,z20,z9,z965]),(0,[z0,z62,z3,z106,z9,z6])],[(0,[z7,z0,z1,z375,z9,z6]),(0,[z1798,z0,z644,z1,z3,z6]),(0,[z76,z0,z1,z3,z9,z51]),(0,[z0,z1,z3,z5,z2253,z6]),(0,[z0,z1,z3,z2254,z9,z6]),(0,[z0,z227,z1,z472,z9,z6]),(0,[z0,z1,z3,z9,z271,z56])],[(0,[z0,z1,z3,z2255,z9,z6]),(0,[z0,z3,z974,z321,z9,z6]),(0,[z0,z1,z3,z2256,z9,z6])],[(0,[z0,z1,z3,z20,z148,z6]),(0,[z18,z0,z1,z3,z2192,z6]),(0,[z0,z1,z60,z9,z6,z121])],[(0,[z0,z1,z3,z2257,z9,z6]),(0,[z0,z1,z2258,z3,z9,z6])],[(0,[z0,z1,z3,z5,z9,z2072]),(0,[z76,z0,z1,z3,z9,z55]),(0,[z0,z1,z1871,z13,z9,z6]),(0,[z0,z1,z3,z2259,z9,z6]),(0,[z2260,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z263,z9,z6]),(0,[z0,z1,z3,z2261,z9,z6]),(0,[z0,z627,z3,z35,z9,z6]),(0,[z0,z1,z3,z2262,z9,z6]),(0,[z0,z59,z1,z60,z9,z38]),(0,[z0,z1,z3,z5,z9,z736])],[(0,[z0,z1,z3,z5,z6,z2263]),(0,[z0,z1,z3,z60,z9,z441])],[(0,[z0,z1,z3,z2264,z9,z6])],[(0,[z0,z1,z2265,z5,z9,z6]),(0,[z2266,z0,z1,z3,z9,z6]),(0,[z0,z1,z427,z3,z9,z56])],[(0,[z0,z59,z1,z331,z9,z6]),(0,[z0,z1,z3,z329,z32,z6])],[(0,[z0,z644,z1,z3,z6,z56]),(0,[z168,z1,z78,z3,z9,z6]),(0,[z0,z1,z1144,z5,z9,z6]),(0,[z0,z1,z3,z20,z9,z181]),(0,[z0,z1,z3,z2267,z9,z6]),(0,[z0,z1,z3,z344,z6,z56])],[(0,[z0,z1,z3,z60,z9,z182]),(0,[z0,z2268,z1,z3,z9,z6]),(1,[z0,z141,z509,z1,z5])],[(0,[z7,z0,z325,z1,z3,z6]),(0,[z0,z1,z3,z2269,z9,z6]),(0,[z0,z1,z110,z20,z9,z138])],[(0,[z0,z118,z1,z403,z5,z9]),(0,[z7,z71,z88,z3,z9,z6]),(0,[z0,z1,z2,z3,z1399,z6]),(0,[z0,z1,z3,z9,z6,z2270])],[(0,[z2271,z0,z1,z3,z9,z6]),(0,[z0,z1,z3,z2272,z9,z6]),(0,[z0,z1,z3,z2273,z9,z6]),(0,[z0,z1,z219,z367,z9,z6]),(0,[z0,z39,z1,z3,z278,z14])],[(0,[z0,z172,z82,z3,z50,z6]),(0,[z0,z1,z472,z3,z9,z6])],[(0,[z0,z1,z3,z2274,z9,z6]),(0,[z114,z0,z1,z3,z329,z6]),(0,[z0,z1,z3,z60,z9,z453]),(0,[z2275,z0,z1,z3,z9,z6])],[(0,[z0,z1,z3,z9,z6,z2276])],[(0,[z114,z0,z1,z3,z68,z6]),(0,[z0,z1,z3,z13,z9,z181]),(0,[z0,z1,z3,z106,z9,z6]),(0,[z0,z1,z3,z2277,z9,z6])],[(0,[z0,z1,z3,z5,z2278,z6]),(0,[z0,z1,z3,z9,z2279,z6])],[(0,[z0,z1,z2280,z5,z9,z6]),(0,[z0,z118,z1,z3,z35,z9]),(0,[z63,z0,z1,z3,z5,z453]),(0,[z0,z1,z3,z111,z9,z51]),(0,[z0,z319,z1,z5,z156,z6])],[(0,[z0,z1,z3,z2281,z9,z6]),(0,[z63,z1,z3,z20,z85,z6]),(0,[z0,z1,z3,z2282,z9,z6])],[(0,[z0,z1,z3,z9,z156,z149])],[(0,[z0,z1,z3,z9,z6,z425]),(0,[z0,z1,z3,z2283,z9,z6]),(0,[z0,z1,z3,z20,z788,z6])],[(0,[z0,z1,z3,z2284,z9,z6]),(0,[z18,z0,z1,z3,z9,z441]),(0,[z0,z1,z3,z1756,z9,z6]),(0,[z0,z1,z3,z111,z9,z55])],[(0,[z0,z1,z3,z1610,z180,z6]),(0,[z0,z1,z3,z2285,z9,z6])],[(0,[z0,z1,z3,z5,z949,z6]),(0,[z0,z1,z82,z3,z9,z441]),(0,[z0,z1,z3,z2286,z9,z6]),(0,[z0,z1,z3,z2287,z9,z6])],[(0,[z0,z1,z3,z9,z6,z2288]),(0,[z0,z1,z2289,z3,z5,z6]),(0,[z0,z1,z3,z327,z9,z51])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 32 1024 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 454) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 454).take 445) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 899).take 458) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1357).take 453) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1810).take 128) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1938)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [454, 445, 458, 453, 128] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 137).take 141).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 278).take 144).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 422).take 140).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 562).take 138).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 700).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 832).take 154).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 986).take 38).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [137, 141, 144, 140, 138, 132, 154, 38] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_nil pcend))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83641

theorem PEqualNP.Outside.L_meta_83641 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132424 * 2 ^ 32 + 3939035272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3939035272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83641.solve