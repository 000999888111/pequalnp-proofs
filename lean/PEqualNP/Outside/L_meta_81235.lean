import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81235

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
  Nat.testBit (3936938152 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0407286d6c36b7c2#64 ++ 0x0080e50dad86d6f8#64 ++ 0xee3ff8fffc7fffc5#64 ++ 0xfdc7ff1fff8ffff8#64 : BitVec 256),
   (0x00d09317158b8ad9#64 ++ 0x001a1262e2b1715b#64 ++ 0xffd09f1f1f8f8ffe#64 ++ 0xfffa13e3e3f1f1ff#64 : BitVec 256),
   (0x0360c5a3a2d1d168#64 ++ 0x806c18b4745a3a2d#64 ++ 0x7fe0e7e3e3f1f1ff#64 ++ 0x6ffc1cfc7c7e3e3f#64 : BitVec 256),
   (0xafbb06fc037e01b0#64 ++ 0x55f760df806fc036#64 ++ 0xbfff07fc03fe01ff#64 ++ 0xb7ffe0ff807fc03f#64 : BitVec 256),
   (0x99fdf80003ed6c00#64 ++ 0x333fbf00007dad80#64 ++ 0xcdfff80003fffe00#64 ++ 0x39bfff00007fffc0#64 : BitVec 256),
   (0x7bfeffdad8000000#64 ++ 0x0f7fdffb5b000000#64 ++ 0x0bfffffffc000007#64 ++ 0xc17fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0000000001890819 0x0000000000312103 0x1000000003800038 0x0200000000700007

def z1 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z2 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z3 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z4 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z5 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z6 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z7 : W := mkw 0x0000002120109140 0x0000000424021228 0x6e20e0e3e071f1c5 0x6dc41c1c7c0e3e38

def z8 : W := mkw 0x0767edefeef7f7ea 0x80ecfdbdfddefefd 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x020004a000100120 0x0040009400020024 0x320007e0000001ff 0x064000fc0000003f

def z10 : W := mkw 0x0004280000000000 0x0000850000000000 0x083ff80000000000 0x0107ff0000000000

def z11 : W := mkw 0x0006284848000000 0x0000c50909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z12 : W := mkw 0x00000317158b8ad9 0x00000062e2b1715b 0xf600071f1f8f8ffe 0xfec000e3e3f1f1ff

def z13 : W := mkw 0x00409107158b8ad9 0x00081220e2b1715b 0xf40098031f8f8ff8 0x7e80130063f1f1ff

def z14 : W := mkw 0x00000005040282c0 0x00000000a0805058 0xee10981f1c0f8fc4 0xfdc21303e381f1f8

def z15 : W := mkw 0x00d6bb5a58000000 0x001ad76b4b000000 0x0bfffffffc000007 0xc17fffffff800000

def z16 : W := mkw 0x032004a002500120 0x00640094004a0024 0x3fe007e003f001ff 0x27fc00fc007e003f

def z17 : W := mkw 0xaffb97ff17ff8bf9 0x55ff72ffe2fff17f 0xffff9fff1fff8fff 0xfffff3ffe3fff1ff

def z18 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xe4000000007fffc0 0x3c800000000ffff8

def z19 : W := mkw 0x7bfefffbfad1d168 0x8f7fdfff7f5a3a2d 0x7ffffffffff1f1ff 0xeffffffffffe3e3f

def z20 : W := mkw 0x98ddf80001ad6c00 0x331bbf000035ad80 0xc01ff800000ffe00 0x1803ff000001ffc0

def z21 : W := mkw 0xfb2f6cc8ca646400 0x3f65ed99194c8c80 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z22 : W := mkw 0x0000002022505120 0x80000004044a0a24 0x0000000000707000 0x00000000000e0e00

def z23 : W := mkw 0x04d7bb7f7dbfbfdb 0x009af76fefb7f7fb 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x00000005058b8ad9 0x00000000a0b1715b 0xf4000000038f8ff8 0x3e8000000071f1ff

def z25 : W := mkw 0x0005280000242400 0x0000a50000048480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z26 : W := mkw 0x0000000001890800 0x0000000000312100 0xc4000000038f8e00 0x388000000071f1c0

def z27 : W := mkw 0x0160c00002c14000 0x002c180000582800 0x4de0e00003f1f000 0x29bc1c00007e3e00

def z28 : W := mkw 0xfbffffdadbed6c00 0x3f7ffffb5b7dad80 0xcffffffffffffe07 0xf9ffffffffffffc0

def z29 : W := mkw 0x0366edcac8000000 0x006cddb959000000 0x0bfffffffc000007 0xc17fffffff800000

def z30 : W := mkw 0x989d380003ed6c00 0x3313a700007dad80 0xc41f180003fffe00 0x3883e300007fffc0

def z31 : W := mkw 0x00000103a0009048 0x8000002074001209 0x00000003e0000000 0x400000007c000000

def z32 : W := mkw 0x0040c103a081d048 0x8008182074103a09 0x4000e003e001f000 0x48001c007c003e00

def z33 : W := mkw 0x0403006c00360180 0x0080600d8006c030 0xae3f00fc007e01c5 0xb5c7e01f800fc038

def z34 : W := mkw 0x0000002120109140 0x0000000424021228 0x220000e3e00001c5 0x4440001c7c000038

def z35 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x220000fffc0001c5 0xc440001fff800038

def z36 : W := mkw 0x032044a0a2505120 0x80640894144a0a24 0x002060e0e0707001 0x00040c1c1c0e0e00

def z37 : W := mkw 0x03f0d7b7b7dbdbf9 0x807e1af6f6fb7b7f 0xfff0ffffffffffff 0xfffe1fffffffffff

def z38 : W := mkw 0x032004a002500120 0x00640094004a0024 0x002000e000700001 0x0004001c000e0000

def z39 : W := mkw 0x0040812320919148 0x0008102464123229 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z40 : W := mkw 0x0040812322d1d168 0x80081024645a3a2d 0x7fc0870303f1f1fe 0x6ff810e0607e3e3f

def z41 : W := mkw 0x0407286c68363582 0x0080e50d8d06c6b0 0xae3f60fce07e71c5 0xb5c7ec1f9c0fce38

def z42 : W := mkw 0x020005a3a0109168 0x804000b47402122d 0x320007e3e00001ff 0x464000fc7c00003f

def z43 : W := mkw 0x989d3800012c2c00 0x3313a70000258580 0x801f1800000e0e00 0x1003e3000001c1c0

def z44 : W := mkw 0x99fcf80003c94800 0x333f9f0000792900 0x09fff80003800000 0x013fff0000700000

def z45 : W := mkw 0x620207dad8000000 0x0c4040fb5b000000 0x020007fffc000007 0xc04000ffff800000

def z46 : W := mkw 0x260306fc003601b0 0x44c060df8006c036 0xbe3f07fc007e01ff 0xb7c7e0ff800fc03f

def z47 : W := mkw 0x0407286868343502 0x0080e50d0d0686a0 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z48 : W := mkw 0xaffb96fc03ff09b0 0x55ff72df807fe136 0xffff9ffc03ff8fff 0xbffff3ff807ff1ff

def z49 : W := mkw 0x0040c10280814008 0x8008182050102801 0x0000000000000000 0x0000000000000000

def z50 : W := mkw 0x19fcf80002c14000 0x033f9f0000582800 0x4dfff80003f1f000 0x29bfff00007e3e00

def z51 : W := mkw 0x84010004012e0090 0x508020008025c012 0x80000000000e0000 0x100000000001c000

def z52 : W := mkw 0x000528212034b540 0x0000a504240696a8 0xee3ff8e3e07fffc5 0x7dc7ff1c7c0ffff8

def z53 : W := mkw 0xac9b025c012e0090 0x5593604b8025c012 0x801f001c000e0000 0x9003e0038001c000

def z54 : W := mkw 0x2bba06d800000000 0x057740db00000000 0x0bff07fc00000007 0x817fe0ff80000000

def z55 : W := mkw 0xfc9f3a5c592e0090 0x5f93e74b8b25c012 0x801f181c1c0e0000 0x9003e3038381c000

def z56 : W := mkw 0x59fcf902d8000000 0x0b3f9f205b000000 0x09fff803fc000000 0x413fff007f800000

def z57 : W := mkw 0x00901214150a0a91 0x0012024282a14152 0x8010181c1c0e0e00 0x900203038381c1c0

def z58 : W := mkw 0xaf2b04e802740120 0x55e5609d004e8024 0x3fef07e003f001ff 0x27fde0fc007e003f

def z59 : W := mkw 0xaf2b04e802740120 0x55e5609d004e8024 0x002f00e000700001 0x0005e01c000e0000

def z60 : W := mkw 0x1044f80000816c00 0x22089f0000102d80 0x4000f8000001fe00 0x08001f0000003fc0

def z61 : W := mkw 0x260206fc001201b0 0x44c040df80024036 0x320007fc000001ff 0x864000ff8000003f

def z62 : W := mkw 0x04d7bb7f7c36b7c2 0x009af76fef86d6f8 0xeffffffffc7fffc7 0xfdffffffff8ffff8

def z63 : W := mkw 0x0044e903ec81f64a 0x80089d207d903ec9 0x4000f803fc01fe00 0x48001f007f803fc0

def z64 : W := mkw 0x0407284c4c262682 0x0080e5098984c4d0 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z65 : W := mkw 0x26072efd6c36b7f2 0x44c0e5dfad86d6fe 0xfe3ffffffc7fffff 0xffc7ffffff8fffff

def z66 : W := mkw 0x7bfeffdfdc0282c0 0x0f7fdffbfb805058 0xeffffffffc0f8fc7 0xfdffffffff81f1f8

def z67 : W := mkw 0x7a9e3fdad8000000 0x0f53c7fb5b000000 0x021f1ffffc000007 0xc043e3ffff800000

def z68 : W := mkw 0x780e284848000000 0x0f01c50909000000 0x000f000000000000 0x0001e00000000000

def z69 : W := mkw 0x0360c58380818048 0x006c18b070103009 0x7fe0e7e3e38181ff 0x6ffc1cfc7c70303f

def z70 : W := mkw 0x992d680002646400 0x3325ad00004c8c80 0x002f600000707000 0x0005ec00000e0e00

def z71 : W := mkw 0x789e3a5858000000 0x0f13c74b0b000000 0x001f181c1c000000 0x8003e30383800000

def z72 : W := mkw 0x0160c02122d1d140 0x002c1804245a3a28 0x6fe0e0e3e3f1f1c5 0x6dfc1c1c7c7e3e38

def z73 : W := mkw 0x000428016c00b642 0x000085002d8016c8 0x4000f803fc01fe00 0x48001f007f803fc0

def z74 : W := mkw 0xabb8069003480030 0x557700d200690006 0x11c007000380003a 0x023800e000700007

def z75 : W := mkw 0x07f7fffffffffffb 0x80feffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z76 : W := mkw 0x0360c58280000000 0x006c18b050000000 0x0be0e7e3e0000007 0x417c1cfc7c000000

def z77 : W := mkw 0xafbf2efc4f7e27b2 0x55f7e5df89efc4f6 0xbfff1ffc1ffe0fff 0xb7ffe3ff83ffc1ff

def z78 : W := mkw 0x020004a0a0101120 0x8040009414020224 0x000000e0e0000001 0x0000001c1c000000

def z79 : W := mkw 0x7ffffffaf8343502 0x0fffffff5f0686a0 0x0bfffffffc707007 0xc17fffffff8e0e00

def z80 : W := mkw 0x00d0931210000000 0x001a126242000000 0x0bd09f1f1c000006 0xc17a13e3e3800000

def z81 : W := mkw 0x99fdfb1213ed6c00 0x333fbf62427dad80 0xcfffff1f1ffffe06 0xf9ffffe3e3ffffc0

def z82 : W := mkw 0x19fcf80001890800 0x033f9f0000312100 0xcdfff800038f8e00 0x39bfff000071f1c0

def z83 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xee10981f1c7fffc4 0xfdc21303e38ffff8

def z84 : W := mkw 0x9bfdfda3a3fdfd68 0xb37fbfb4747fbfad 0xffffffe3e3ffffff 0x7ffffffc7c7fffff

def z85 : W := mkw 0x78defb5ad8000000 0x0f1bdf6b5b000000 0x001ff81ffc000000 0xc003ff03ff800000

def z86 : W := mkw 0x84010024037e01b0 0x50802004806fc036 0xb400000003fe01f8 0x36800000007fc03f

def z87 : W := mkw 0x8401002527ffffc2 0x30802004a4fffff8 0xe400000003ffffc0 0x3c800000007ffff8

def z88 : W := mkw 0x7bf8d79290000000 0x0f7f1af252000000 0x01c0070000000002 0x003800e000000000

def z89 : W := mkw 0x0005280000242400 0x0000a50000048480 0x002f600000707000 0x0005ec00000e0e00

def z90 : W := mkw 0x0004280068003402 0x000085000d000680 0x00006000e0007000 0x00000c001c000e00

def z91 : W := mkw 0x00900214010a0090 0x0012004280214012 0xbfd0071c038e01fe 0xb7fa00e38071c03f

def z92 : W := mkw 0x2bba06f802500120 0x057740df004a0024 0x3fff07fc03f001ff 0xa7ffe0ff807e003f

def z93 : W := mkw 0x19f8d00000000000 0x033f1a0000000000 0x01c0000000000000 0x0038000000000000

def z94 : W := mkw 0xafbf2efc037e25b0 0x55f7e5df806fc4b6 0xfffffffc03ffffff 0xbfffffff807fffff

def z95 : W := mkw 0x8dbf286d6f7eb7c2 0x11b7e50dadefd6f8 0xeffff8ffffffffc5 0xfdffff1ffffffff8

def z96 : W := mkw 0xaf6bc5eba2f5d168 0xd5ed78bd745eba2d 0x7fefe7e3e3f1f1ff 0x6ffdfcfc7c7e3e3f

def z97 : W := mkw 0x7bfcff9290000000 0x0f7f9ff252000000 0x09ffff0000000002 0x013fffe000000000

def z98 : W := mkw 0x89b90000036c0000 0x11372000006d8000 0x8dff000003fe0000 0x31bfe000007fc000

def z99 : W := mkw 0x8401002403ff6db0 0x70802004807fedb6 0xf400000003fffff8 0x3e800000007fffff

def z100 : W := mkw 0xbffffefc03ff6db0 0x77ffffdf807fedb6 0xfffffffc03ffffff 0xbfffffff807fffff

def z101 : W := mkw 0x0000002122d1d168 0x80000004245a3a2d 0x7400000003f1f1f8 0x2e800000007e3e3f

def z102 : W := mkw 0x0407286c4c362782 0x0080e50d8986c4f0 0xae3f18fc1c7e0fc5 0xb5c7e31f838fc1f8

def z103 : W := mkw 0x0007284848242400 0x0000e50909048480 0xce3ff8fffc7ffe05 0xf9c7ff1fff8fffc0

def z104 : W := mkw 0x04973a5c5d2e2e93 0x0092e74b8ba5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z105 : W := mkw 0xa898021001080010 0x5513004200210002 0x0000000000000000 0x0000000000000000

def z106 : W := mkw 0xf9fffa585bed6c00 0x3f3fff4b0b7dad80 0xcdfff81c1ffffe00 0xb9bfff0383ffffc0

def z107 : W := mkw 0x9c9f386d6d3ebfc2 0x3393e70dada7d7f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z108 : W := mkw 0xaf2b44e8a2745120 0xd5e5689d144e8a24 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z109 : W := mkw 0xfffffffedb7e01b0 0x5fffffffdb6fc036 0xbffffffffffe01ff 0xf7ffffffffffc03f

def z110 : W := mkw 0x00d0931211890819 0x001a126242312103 0x11c007000380003a 0x023800e000700007

def z111 : W := mkw 0xabb80694034a00b0 0x557700d280694016 0xbfd0071c038e01fe 0xb7fa00e38071c03f

def z112 : W := mkw 0x0040910314818a49 0x0008122062903149 0x400098031c018e00 0x48001300638031c0

def z113 : W := mkw 0x8001000003ed6c00 0x30002000007dad80 0xc400000003fffe00 0x38800000007fffc0

def z114 : W := mkw 0x04d3937f15bf8bd9 0x009a726fe2b7f17b 0xffff9fff1fff8fff 0xfffff3ffe3fff1ff

def z115 : W := mkw 0x0000000100818048 0x0000000020103009 0x74000000038181f8 0x2e8000000070303f

def z116 : W := mkw 0x992d680003ed6c00 0x3325ad00007dad80 0xc42f600003fffe00 0x3885ec00007fffc0

def z117 : W := mkw 0x99fdfb1717efeed9 0x333fbf62e2fdfddb 0xffffff1f1ffffffe 0xffffffe3e3ffffff

def z118 : W := mkw 0x7898121010000000 0x0f13024202000000 0x0000000000000000 0x0000000000000000

def z119 : W := mkw 0x0004280048000000 0x0000850009000000 0x0000f803fc000000 0x40001f007f800000

def z120 : W := mkw 0x7ffffffffc36b7c2 0x0fffffffff86d6f8 0xeffffffffc7fffc7 0xfdffffffff8ffff8

def z121 : W := mkw 0x8db90024037e01b0 0x51b72004806fc036 0xbdff000003fe01f8 0x37bfe000007fc03f

def z122 : W := mkw 0x7bfeffdad8816c00 0x2f7fdffb5b102d80 0x4bfffffffc01fe07 0xc97fffffff803fc0

def z123 : W := mkw 0x992d680002646400 0x3325ad00004c8c80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z124 : W := mkw 0x00901215150a8ad1 0x00120242a2a1515a 0xee10981f1c0f8fc4 0xfdc21303e381f1f8

def z125 : W := mkw 0x5044f903f881d048 0x8a089f207f103a09 0x4000f803fc01f000 0x48001f007f803e00

def z126 : W := mkw 0x7bf8d797958b8ad9 0x0f7f1af2f2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z127 : W := mkw 0x19fef84848000000 0x033fdf0909000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z128 : W := mkw 0xabf8979213c90839 0x557f12f242792107 0x11c007000380003a 0x023800e000700007

def z129 : W := mkw 0x02d097b7b59b9bf9 0x805a12f6f6b3737f 0xffd09fffff8f8fff 0xfffa13fffff1f1ff

def z130 : W := mkw 0x0004280000002400 0x0000850000000480 0x4000f8000001fe00 0x08001f0000003fc0

def z131 : W := mkw 0x0407286c00362580 0x0080e50d8006c4b0 0xee3ff8fc007fffc5 0xbdc7ff1f800ffff8

def z132 : W := mkw 0xaffbc7ffa3ffd1f8 0xd5ff78fff47ffa3f 0xffffe7ffe3fff1ff 0xfffffcfffc7ffe3f

def z133 : W := mkw 0x99f8d00003c94800 0x333f1a0000792900 0x01c0000003800000 0x0038000000700000

def z134 : W := mkw 0xfbfeffdadbc94800 0x3f7fdffb5b792900 0x0bffffffff800007 0xc17ffffffff00000

def z135 : W := mkw 0xd9fdf902dbed6c00 0x3b3fbf205b7dad80 0xcdfff803fffffe00 0x79bfff007fffffc0

def z136 : W := mkw 0x032044a1a2d1d168 0x80640894345a3a2d 0x742060e0e3f1f1f9 0x2e840c1c1c7e3e3f

def z137 : W := mkw 0xffffffded92e0090 0x5ffffffbdb25c012 0x8bfffffffc0e0007 0xd17fffffff81c000

def z138 : W := mkw 0x89b8000003480000 0x1137000000690000 0x01c0000003800000 0x0038000000700000

def z139 : W := mkw 0x0360c58282c14028 0x806c18b050582805 0x11c007000380003a 0x023800e000700007

def z140 : W := mkw 0x989d3800012c2c00 0x3313a70000258580 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z141 : W := mkw 0x0365eda3a2f5f568 0x806cbdb4745ebead 0xffffffe3e3ffffff 0x7ffffffc7c7fffff

def z142 : W := mkw 0x7b6eedcac8000000 0x0f6dddb959000000 0x0befe7e3e0000007 0x417dfcfc7c000000

def z143 : W := mkw 0x032044a0a2505120 0x80640894144a0a24 0x3fe067e0e3f071ff 0x27fc0cfc1c7e0e3f

def z144 : W := mkw 0x9898100001080800 0x3313020000210100 0x0000000000000000 0x0000000000000000

def z145 : W := mkw 0x1044f903a081fc48 0xa2089f2074103f89 0x4000f803e001fe00 0x48001f007c003fc0

def z146 : W := mkw 0x0000002122d1d168 0x80000004245a3a2d 0x7e20e0e3e3f1f1fd 0x6fc41c1c7c7e3e3f

def z147 : W := mkw 0x0000002020101100 0x0000000404020220 0x002060e0e0707001 0x00040c1c1c0e0e00

def z148 : W := mkw 0x7bfeffdfdd8b8ad9 0x0f7fdffbfbb1715b 0xffffffffff8f8fff 0xfffffffffff1f1ff

def z149 : W := mkw 0xafbb04e8037c0120 0x55f7609d006f8024 0x8dff00e003fe0001 0x31bfe01c007fc000

def z150 : W := mkw 0x62d297dad8000000 0x0c5a52fb5b000000 0x0bd09ffffc000007 0xc17a13ffff800000

def z151 : W := mkw 0x660207fffc1293c2 0x0cc040ffff825278 0x220007fffc0001c7 0xc44000ffff800038

def z152 : W := mkw 0x7ffefffffc1293c2 0x0fffdfffff825278 0x2bfffffffc0001c7 0xc57fffffff800038

def z153 : W := mkw 0xbbfffed803ed6c00 0x377fffdb007dad80 0xcffffffc03fffe07 0xb9ffffff807fffc0

def z154 : W := mkw 0x8407286d6f7eb7f2 0x5080e50dadefd6fe 0xfe3ff8fffffffffd 0xffc7ff1fffffffff

def z155 : W := mkw 0x060205efec1293ea 0x80c040bdfd82527d 0x320007fffc0001ff 0xc64000ffff80003f

def z156 : W := mkw 0x0402006868101102 0x0080400d0d020220 0x000000e0e0000001 0x0000001c1c000000

def z157 : W := mkw 0x7bfad7da90000000 0x0f7f5afb52000000 0x0bff07fc00000007 0x817fe0ff80000000

def z158 : W := mkw 0x19fcf80000000000 0x033f9f0000000000 0x09fff80000000000 0x013fff0000000000

def z159 : W := mkw 0xafbf2efd6f7eb7f2 0x55f7e5dfadefd6fe 0xffffffffffffffff 0xffffffffffffffff

def z160 : W := mkw 0x0000000000816c00 0x2000000000102d80 0x400000000001fe00 0x0800000000003fc0

def z161 : W := mkw 0x7ffefffed81201b0 0x4fffdfffdb024036 0x3bfffffffc0001ff 0xc77fffffff80003f

def z162 : W := mkw 0x0320448082404020 0x8064089010480804 0x0000000000000000 0x0000000000000000

def z163 : W := mkw 0x50d4fb12d8000000 0x0a1a9f625b000000 0x0bd0ff1ffc000006 0xc17a1fe3ff800000

def z164 : W := mkw 0x8bb904a0037c0120 0x11772094006f8024 0xbfff07e003fe01ff 0x37ffe0fc007fc03f

def z165 : W := mkw 0x040728696834b542 0x0080e50d2d0696a8 0x6e2fe0e3e071f1c5 0x6dc5fc1c7c0e3e38

def z166 : W := mkw 0x00d0d317b58bdad9 0x801a1a62f6b17b5b 0xffd0ff1fff8ffffe 0xfffa1fe3fff1ffff

def z167 : W := mkw 0x8000000003480030 0x5000000000690006 0x1000000003800038 0x0200000000700007

def z168 : W := mkw 0x5044f902d8000000 0x0a089f205b000000 0x0000f803fc000000 0x40001f007f800000

def z169 : W := mkw 0xafbb06fd23ffd1f8 0xd5f760dfa47ffa3f 0xffff07fc03fff1ff 0xbfffe0ff807ffe3f

def z170 : W := mkw 0xfbffffdad92c2c00 0x3f7ffffb5b258580 0x8bfffffffc0e0e07 0xd17fffffff81c1c0

def z171 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xf5c00700038f8ffa 0x3eb800e00071f1ff

def z172 : W := mkw 0x0360c5a282d14128 0x806c18b4505a2825 0x3fe007e003f001ff 0x27fc00fc007e003f

def z173 : W := mkw 0x0360c5a2a2505120 0x806c18b4544a0a24 0x0be0e7e3e0707007 0x417c1cfc7c0e0e00

def z174 : W := mkw 0x7b2e6cc8c8000000 0x0f65cd9919000000 0x002f60e0e0000001 0x0005ec1c1c000000

def z175 : W := mkw 0x0165e80002e56400 0x002cbd00005cac80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z176 : W := mkw 0x0000000000000000 0x0000000000000000 0x0a10981f1c000004 0xc1421303e3800000

def z177 : W := mkw 0x7f2f6ce8e8343502 0x0fe5ed9d1d0686a0 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z178 : W := mkw 0x9dfff86d6fffffc2 0x33bfff0dadfffff8 0xeffff8ffffffffc5 0xfdffff1ffffffff8

def z179 : W := mkw 0x2bbe2ed848000000 0x0577c5db09000000 0x0bfffffffc000007 0xc17fffffff800000

def z180 : W := mkw 0x0040800000810000 0x0008100000102000 0x4dc0800003818000 0x29b8100000703000

def z181 : W := mkw 0xac9b025c012e0090 0x5593604b8025c012 0xbfdf071c038e01fe 0xb7fbe0e38071c03f

def z182 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x01df1f1c1c000002 0x803be3e383800000

def z183 : W := mkw 0x99f8d00003c94800 0x333f1a0000792900 0x4de0e00003f1f000 0x29bc1c00007e3e00

def z184 : W := mkw 0x9bf8d58283c94828 0xb37f1ab050792905 0x11c007000380003a 0x023800e000700007

def z185 : W := mkw 0x01f0d00003c94800 0x003e1a0000792900 0xcdf0f80003fffe00 0x39be1f00007fffc0

def z186 : W := mkw 0x9dfff8686bfd7d02 0x33bfff0d0d7fafa0 0xcdfff8e0e3fffe01 0x39bfff1c1c7fffc0

def z187 : W := mkw 0x99f8d31213c94819 0x333f1a6242792903 0x11c007000380003a 0x023800e000700007

def z188 : W := mkw 0x0360c4a0a2d15120 0x806c1894145a2a24 0x4de0e0e0e3f1f001 0x29bc1c1c1c7e3e00

def z189 : W := mkw 0x0040931714838ad9 0x00081262e290715b 0x72009f1f1c018ffe 0xce4013e3e38031ff

def z190 : W := mkw 0x5044f903dc818a49 0x0a089f207b903149 0x4000f803fc018e00 0x48001f007f8031c0

def z191 : W := mkw 0x07276ce8ea747522 0x80e4ed9d1d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z192 : W := mkw 0x04000025241293c2 0x00800004a4825278 0x20000000000001c0 0x0400000000000038

def z193 : W := mkw 0x7bfad7dad8000000 0x0f7f5afb5b000000 0x03c007fffc000007 0xc07800ffff800000

def z194 : W := mkw 0x0762c5efeed3d3ea 0x80ec58bdfdda7a7d 0x7fe0e7fffff1f1ff 0xeffc1cfffffe3e3f

def z195 : W := mkw 0x0040810300818048 0x0008102060103009 0x7fc08703038181fe 0x6ff810e06070303f

def z196 : W := mkw 0x7bfeffdad9890819 0x0f7fdffb5b312103 0x1bffffffff80003f 0xc37ffffffff00007

def z197 : W := mkw 0x0000000104818a49 0x0000000020903149 0x4000000000018e00 0x08000000000031c0

def z198 : W := mkw 0xfffffffedbff6db0 0x7fffffffdb7fedb6 0xffffffffffffffff 0xffffffffffffffff

def z199 : W := mkw 0x0040d103b481da49 0x80081a2076903b49 0x4000f803fc01fe00 0x48001f007f803fc0

def z200 : W := mkw 0x99f8d00003c94800 0x333f1a0000792900 0xcdd09800038f8e00 0x39ba13000071f1c0

def z201 : W := mkw 0x00d09214018b0890 0x001a124280316112 0xffd09f1c038f8ffe 0xbffa13e38071f1ff

def z202 : W := mkw 0x9928400002404000 0x3325080000480800 0x0000000000000000 0x0000000000000000

def z203 : W := mkw 0x0000100014000a01 0x0000020002800140 0x000018001c000e00 0x00000300038001c0

def z204 : W := mkw 0x5044f902d8816c00 0x2a089f205b102d80 0x4000f803fc01fe00 0x48001f007f803fc0

def z205 : W := mkw 0x03f0d5a3a3d9d968 0x807e1ab4747b3b2d 0xfff0ffe3e3ffffff 0x7ffe1ffc7c7fffff

def z206 : W := mkw 0xfffbd7fe937e01b0 0x5fff7affd26fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z207 : W := mkw 0x00d09316118b0899 0x001a1262c2316113 0xbfd0071c038e01fe 0xb7fa00e38071c03f

def z208 : W := mkw 0x99fdf80002646400 0x333fbf00004c8c80 0x09fff80000707000 0x013fff00000e0e00

def z209 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0x222f60fffc7071c5 0xc445ec1fff8e0e38

def z210 : W := mkw 0x7bf8d79292c14028 0x8f7f1af252582805 0x11c007000380003a 0x023800e000700007

def z211 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xc010981f1c0f8e00 0xd8021303e381f1c0

def z212 : W := mkw 0x40000102d8000000 0x080000205b000000 0x00000003fc000000 0x400000007f800000

def z213 : W := mkw 0x0403006d2436b7c2 0x0080600da486d6f8 0xee3f00fc007fffc5 0xbdc7e01f800ffff8

def z214 : W := mkw 0x9bfdfd8283ed6c00 0x337fbfb0507dad80 0xcfffffe3e3fffe07 0x79fffffc7c7fffc0

def z215 : W := mkw 0x0040910314818a49 0x0008122062903149 0x7fc09f031f818ffe 0x6ff813e063f031ff

def z216 : W := mkw 0x0401000404262682 0x008020008084c4d0 0x80000000000e0e00 0x100000000001c1c0

def z217 : W := mkw 0x0407286868343502 0x0080e50d0d0686a0 0x0a3ff8fffc707005 0xc147ff1fff8e0e00

def z218 : W := mkw 0x8dbb006c037e0180 0x11b7600d806fc030 0xafff00fc03fe01c5 0xb5ffe01f807fc038

def z219 : W := mkw 0x00d0931210000000 0x001a126242000000 0x01c0070000000002 0x003800e000000000

def z220 : W := mkw 0xafbb06f802740120 0x55f760df004e8024 0x0bff07fc00700007 0x817fe0ff800e0000

def z221 : W := mkw 0x99fdf82123fdfd40 0x333fbf04247fbfa8 0xeffff8e3e3ffffc5 0x7dffff1c7c7ffff8

def z222 : W := mkw 0x0403006d6c36b7c2 0x0080600dad86d6f8 0xe60000fffc7fffc5 0xfcc0001fff8ffff8

def z223 : W := mkw 0x89b90214036e0090 0x11372042806dc012 0xbfff071c03fe01fe 0xb7ffe0e3807fc03f

def z224 : W := mkw 0x000428216c10b742 0x000085042d8216e8 0x6e20f8e3fc71ffc5 0x6dc41f1c7f8e3ff8

def z225 : W := mkw 0xffffffffff7eb7f2 0x5fffffffffefd6fe 0xffffffffffffffff 0xffffffffffffffff

def z226 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x6e20e0fffc71f1c5 0xedc41c1fff8e3e38

def z227 : W := mkw 0x0360c58282c14000 0x006c18b050582800 0x4fe0e7e3e3f1f007 0x69fc1cfc7c7e3e00

def z228 : W := mkw 0x00d0931211890819 0x001a126242312103 0x1bd09f1f1f80003e 0xc37a13e3e3f00007

def z229 : W := mkw 0x0402006c00120180 0x0080400d80024030 0x220000fc000001c5 0x8440001f80000038

def z230 : W := mkw 0x032004a122d1d168 0x80640094245a3a2d 0x7fe007e003f1f1ff 0x2ffc00fc007e3e3f

def z231 : W := mkw 0x99fdfb1213ed6c19 0x333fbf62427dad83 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z232 : W := mkw 0x9d2f686d6e76f7c2 0x33a5ed0dadcedef8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z233 : W := mkw 0x7bfeffdadac14028 0x8f7fdffb5b582805 0x1bffffffff80003f 0xc37ffffffff00007

def z234 : W := mkw 0x00901215158b8ad9 0x00120242a2b1715b 0xf410181c1f8f8ff8 0xbe82030383f1f1ff

def z235 : W := mkw 0x0447e96fecb7f7ca 0x8088fd2dfd96fef9 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z236 : W := mkw 0xfbfdff9293ed6c00 0x3f7fbff2527dad80 0xcdffff0003fffe02 0x39bfffe0007fffc0

def z237 : W := mkw 0x2402025c00020090 0x4480404b80004012 0x0000001c00000000 0x8000000380000000

def z238 : W := mkw 0xbdfffa5c03ef6c90 0x77bfff4b807ded92 0xcdfff81c03fffe00 0xb9bfff03807fffc0

def z239 : W := mkw 0x19fdf80000242400 0x033fbf0000048480 0xcdfff800007ffe00 0x39bfff00000fffc0

def z240 : W := mkw 0x0001000000242400 0x0000200000048480 0xc4000000007ffe00 0x38800000000fffc0

def z241 : W := mkw 0x19fcfb17158b8ad9 0x033f9f62e2b1715b 0xffffff1f1f8f8ffe 0xffffffe3e3f1f1ff

def z242 : W := mkw 0x00d0910315898a49 0x001a122062b13149 0xcdd098031f8f8e00 0x79ba130063f1f1c0

def z243 : W := mkw 0x0000000404020280 0x0000000080804050 0x8010181c1c0e0e00 0x900203038381c1c0

def z244 : W := mkw 0x789e3a5858000000 0x0f13c74b0b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z245 : W := mkw 0x99f9d00003ed4800 0x333f3a00007da900 0x8dff000003fe0000 0x31bfe000007fc000

def z246 : W := mkw 0x00d0931211890800 0x001a126242312100 0xcfd09f1f1f8f8e06 0xf9fa13e3e3f1f1c0

def z247 : W := mkw 0xafbb06fc03ff6db0 0x75f760df807fedb6 0xffff07fc03ffffff 0xbfffe0ff807fffff

def z248 : W := mkw 0x0320448080000000 0x0064089010000000 0x002060e0e0000001 0x00040c1c1c000000

def z249 : W := mkw 0x8005280003ed6c00 0x3000a500007dad80 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z250 : W := mkw 0x99fdf82123fdfd68 0xb33fbf04247fbfad 0xfdfff80003fffff8 0x3fbfff00007fffff

def z251 : W := mkw 0xbffffefc037e01b0 0x57ffffdf806fc036 0xbffffffc03fe01ff 0xb7ffffff807fc03f

def z252 : W := mkw 0x66072ffffc36b7c2 0x0cc0e5ffff86d6f8 0xee3ffffffc7fffc7 0xfdc7ffffff8ffff8

def z253 : W := mkw 0x06072defec36b7ea 0x80c0e5bdfd86d6fd 0xfe3ffffffc7fffff 0xffc7ffffff8fffff

def z254 : W := mkw 0x00901214150a0a91 0x0012024282a14152 0xbfd01f1c1f8e0ffe 0xb7fa03e383f1c1ff

def z255 : W := mkw 0xabba06d803480030 0x557740db00690006 0x1bff07fc0380003f 0x837fe0ff80700007

def z256 : W := mkw 0x9b6deda3a2f5f568 0xb36dbdb4745ebead 0x7fefe7e3e3f1f1ff 0x6ffdfcfc7c7e3e3f

def z257 : W := mkw 0x0002004800000000 0x0000400900000000 0x0a3f00fc00000005 0x8147e01f80000000

def z258 : W := mkw 0x0360c58282c14028 0x806c18b050582805 0x1be0e7e3e380003f 0x437c1cfc7c700007

def z259 : W := mkw 0x8403006c037e01b0 0x5080600d806fc036 0xbe3f00fc03fe01fd 0xb7c7e01f807fc03f

def z260 : W := mkw 0x1045f80000a56c00 0x2208bf000014ad80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z261 : W := mkw 0x9b2d6ca0a2747520 0xb365ad94144e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z262 : W := mkw 0x0090021001080010 0x0012004200210002 0x11c007000380003a 0x023800e000700007

def z263 : W := mkw 0x03f0d79290000000 0x007e1af252000000 0x0bf0fffffc000007 0xc17e1fffff800000

def z264 : W := mkw 0x8401002002740120 0x50802004004e8024 0x0000000000700000 0x00000000000e0000

def z265 : W := mkw 0x00d0900001890800 0x001a120000312100 0xcdd09800038f8e00 0x39ba13000071f1c0

def z266 : W := mkw 0x0000021400020090 0x0000004280004012 0x3200071c000001fe 0x864000e38000003f

def z267 : W := mkw 0x8401002507ff8bf9 0x50802004a0fff17f 0xf400000003ff8ff8 0x3e800000007ff1ff

def z268 : W := mkw 0xafbb06fd277eb7f2 0x55f760dfa4efd6fe 0xffff07fc03ffffff 0xbfffe0ff807fffff

def z269 : W := mkw 0x7b28448080000000 0x0f65089010000000 0x0000000000000000 0x0000000000000000

def z270 : W := mkw 0xafbb07ff177e83f9 0x55f760ffe2efd07f 0xbfff07ff1ffe01ff 0xf7ffe0ffe3ffc03f

def z271 : W := mkw 0x01f0d31717cbcad9 0x003e1a62e2f9795b 0xfff0ff1f1ffffffe 0xfffe1fe3e3ffffff

def z272 : W := mkw 0xbbfdfe9003ed6c30 0x777fbfd2007dad86 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z273 : W := mkw 0x6362c7fbfad1d168 0x8c6c58ff7f5a3a2d 0x7fe0e7fffff1f1ff 0xeffc1cfffffe3e3f

def z274 : W := mkw 0x0040c103a081d048 0x8008182074103a09 0x7fc0e703e381f1fe 0x6ff81ce07c703e3f

def z275 : W := mkw 0x0090121010000000 0x0012024202000000 0x0010181c1c000000 0x8002030383800000

def z276 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xe41f181c1c7fffc0 0xbc83e303838ffff8

def z277 : W := mkw 0x0000000000000000 0x0000000000000000 0x3fc00700038001fe 0x27f800e00070003f

def z278 : W := mkw 0x03f0c7b7a3dbd1f8 0x807e18f6f47b7a3f 0xfff0e7ffe3fff1ff 0xfffe1cfffc7ffe3f

def z279 : W := mkw 0x0000002120109168 0x800000042402122d 0x30000000000001f8 0x060000000000003f

def z280 : W := mkw 0x0040810300818048 0x0008102060103009 0x4000800300018000 0x4800100060003000

def z281 : W := mkw 0x7fffffdedc262682 0x0ffffffbdb84c4d0 0x8bfffffffc0e0e07 0xd17fffffff81c1c0

def z282 : W := mkw 0x00d0931310818048 0x001a126262103009 0x7fd09f1f1f8181fe 0xeffa13e3e3f0303f

def z283 : W := mkw 0x00d08317018b80d8 0x001a1062e031701b 0xffd0871f038f81fe 0xfffa10e3e071f03f

def z284 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0x33c0071f1f8001fe 0xc67800e3e3f0003f

def z285 : W := mkw 0x1364fda3a2d1fd68 0xa26c9fb4745a3fad 0x7fe0ffe3e3f1ffff 0x6ffc1ffc7c7e3fff

def z286 : W := mkw 0x00d09214158b0a91 0x001a124282b16152 0xcdd0981c1f8f8e00 0xb9ba130383f1f1c0

def z287 : W := mkw 0x0401002020343502 0x00802004040686a0 0x0000000000707000 0x00000000000e0e00

def z288 : W := mkw 0x00000317140282d9 0x00000062e280505b 0x3200071f1c0001fe 0xc64000e3e380003f

def z289 : W := mkw 0x6200079290000000 0x0c4000f252000000 0x0000070000000002 0x000000e000000000

def z290 : W := mkw 0x26d297ff159b8bf9 0x44da52ffe2b3717f 0xffd09fff1f8f8fff 0xfffa13ffe3f1f1ff

def z291 : W := mkw 0x0000031210000000 0x0000006242000000 0x0200071f1c000006 0xc04000e3e3800000

def z292 : W := mkw 0x0040910210000000 0x0008122042000000 0x000098031c000000 0x4000130063800000

def z293 : W := mkw 0xabf8c7b3a3d9d178 0xd57f18f6747b3a2f 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z294 : W := mkw 0x2bba06dc010a0090 0x057740db80214012 0xbfff07fc038e01ff 0xb7ffe0ff8071c03f

def z295 : W := mkw 0x99fdf80507efeed9 0x333fbf00a0fdfddb 0xfdfff80003fffff8 0x3fbfff00007fffff

def z296 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z297 : W := mkw 0x7bfeffdbfc00b642 0x0f7fdffb7f8016c8 0x4bfffffffc01fe07 0xc97fffffff803fc0

def z298 : W := mkw 0xf89f3a58592c2c00 0x3f13e74b0b258580 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z299 : W := mkw 0x7bfeffffffdbdbf9 0x8f7fdffffffb7b7f 0xffffffffffffffff 0xffffffffffffffff

def z300 : W := mkw 0xafbb16fc177e0bb1 0x55f762df82efc176 0xbfff1ffc1ffe0fff 0xb7ffe3ff83ffc1ff

def z301 : W := mkw 0x989d3a14152e2e91 0x3313a74282a5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z302 : W := mkw 0x1004680000006400 0x22008d0000000c80 0x0000600000007000 0x00000c0000000e00

def z303 : W := mkw 0x00d0931211890819 0x001a126242312103 0xddd09f00038f8e3a 0x3bba13e00071f1c7

def z304 : W := mkw 0x3bfefed800000000 0x077fdfdb00000000 0x0bfffffc00000007 0x817fffff80000000

def z305 : W := mkw 0x260206fd6c1293f2 0x44c040dfad82527e 0x320007fffc0001ff 0xc64000ffff80003f

def z306 : W := mkw 0xaffb97fe137e01b0 0x55ff72ffc26fc036 0xbfff9fff1ffe01ff 0xf7fff3ffe3ffc03f

def z307 : W := mkw 0x0002004848000000 0x0000400909000000 0x020000fffc000005 0xc040001fff800000

def z308 : W := mkw 0x5364fda3fad1d168 0x8a6c9fb47f5a3a2d 0x7fe0ffe3fff1f1ff 0x6ffc1ffc7ffe3e3f

def z309 : W := mkw 0x89f9c00003ed4000 0x113f3800007da800 0xcdffe00003fff000 0x39bffc00007ffe00

def z310 : W := mkw 0x00d09005058b8ac0 0x001a1200a0b17158 0xefd0981f1f8f8fc4 0xfdfa1303e3f1f1f8

def z311 : W := mkw 0x0407286c48360180 0x0080e50d8906c030 0xae3ff8fffc7e01c5 0xf5c7ff1fff8fc038

def z312 : W := mkw 0x00d5b80001ad2c00 0x001ab7000035a580 0xcdfff80003fffe00 0x39bfff00007fffc0

def z313 : W := mkw 0x00000004010a0090 0x0000000080214012 0xb4000000038e01f8 0x368000000071c03f

def z314 : W := mkw 0x7b2e6ce8ea505120 0x8f65cd9d1d4a0a24 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z315 : W := mkw 0x7bbe3ed858000000 0x0f77c7db0b000000 0x0bff1ffc1c000007 0x817fe3ff83800000

def z316 : W := mkw 0x0366edebead1d168 0x806cddbd7d5a3a2d 0x7ffffffffff1f1ff 0xeffffffffffe3e3f

def z317 : W := mkw 0x0360c58282c14028 0x806c18b050582805 0x5de0e70003f1f03a 0x2bbc1ce0007e3e07

def z318 : W := mkw 0x00900215050a82d0 0x00120042a0a1505a 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z319 : W := mkw 0x0040c123a2d1d168 0x80081824745a3a2d 0x7400e003e3f1f1f8 0x6e801c007c7e3e3f

def z320 : W := mkw 0xaffbd7ffb7ffdbf9 0xd5ff7afff6fffb7f 0xffffffffffffffff 0xffffffffffffffff

def z321 : W := mkw 0x0090100001080800 0x0012020000210100 0x80101800000e0e00 0x100203000001c1c0

def z322 : W := mkw 0xfbffffdada646400 0x3f7ffffb5b4c8c80 0x0bfffffffc707007 0xc17fffffff8e0e00

def z323 : W := mkw 0xfffffffffbffd1f8 0xdfffffffff7ffa3f 0xfffffffffffff1ff 0xfffffffffffffe3f

def z324 : W := mkw 0x98ddbb1715afaed9 0x331bb762e2b5f5db 0xffdf9f1f1f8f8ffe 0xfffbf3e3e3f1f1ff

def z325 : W := mkw 0x03f097b717db8bf9 0x007e12f6e2fb717f 0xfff09fff1fff8fff 0xfffe13ffe3fff1ff

def z326 : W := mkw 0xfbf8d79293480030 0x5f7f1af252690006 0x11c007000380003a 0x023800e000700007

def z327 : W := mkw 0x7bfeffded90a0090 0x0f7fdffbdb214012 0xbfffffffff8e01ff 0xf7fffffffff1c03f

def z328 : W := mkw 0x0000002002500120 0x00000004004a0024 0x3400000003f001f8 0x26800000007e003f

def z329 : W := mkw 0xefbb07fedb7e01b0 0x5df760ffdb6fc036 0xbfff07fffffe01ff 0xf7ffe0ffffffc03f

def z330 : W := mkw 0x00d0910301898848 0x001a122060313109 0xffd09f03038f8ffe 0x7ffa13e06071f1ff

def z331 : W := mkw 0xabb90690036c0030 0x557720d2006d8006 0x9dff070003fe003a 0x33bfe0e0007fc007

def z332 : W := mkw 0x79fefa5858000000 0x0f3fdf4b0b000000 0x09fff81c1c000000 0x813fff0383800000

def z333 : W := mkw 0x0000000000000000 0x0000000000000000 0x4c20e0000071f000 0x29841c00000e3e00

def z334 : W := mkw 0x80d1931717efeed9 0x301a3262e2fdfddb 0xffd09f1f1ffffffe 0xfffa13e3e3ffffff

def z335 : W := mkw 0x6bba07dad8000000 0x0d7740fb5b000000 0x0bff07fffc000007 0xc17fe0ffff800000

def z336 : W := mkw 0x7b2e6cc8c8000000 0x0f65cd9919000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z337 : W := mkw 0x0407284d4c26a6c2 0x0080e509a984d4d8 0xee1f981f1c0f8fc4 0xfdc3f303e381f1f8

def z338 : W := mkw 0x9dfffb7f7fffffdb 0x33bfff6feffffffb 0xffffffffffffffff 0xffffffffffffffff

def z339 : W := mkw 0x7bfeffdbf881d048 0x8f7fdffb7f103a09 0x4bfffffffc01f007 0xc97fffffff803e00

def z340 : W := mkw 0x5040d10290000000 0x0a081a2052000000 0x0000000000000000 0x0000000000000000

def z341 : W := mkw 0x0407286d6dbfbfdb 0x0080e50dadb7f7fb 0xfe3ff8fffffffffd 0xffc7ff1fffffffff

def z342 : W := mkw 0xaffbc6fc03ff41b0 0x55ff78df807fe836 0xffffe7fc03fff1ff 0xbffffcff807ffe3f

def z343 : W := mkw 0x0360c4a002d14120 0x006c1894005a2824 0x7fe0e7e003f1f1ff 0x2ffc1cfc007e3e3f

def z344 : W := mkw 0x9c9f384c4d2e2e82 0x3393e70989a5c5d0 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z345 : W := mkw 0x62062fdad8000000 0x0c40c5fb5b000000 0x0a3ffffffc000007 0xc147ffffff800000

def z346 : W := mkw 0x0763c5efa2f7d1e8 0x80ec78bdf45efa3d 0xffffe7ffe3fff1ff 0xfffffcfffc7ffe3f

def z347 : W := mkw 0x04000024001201b0 0x4080000480024036 0x30000000000001f8 0x060000000000003f

def z348 : W := mkw 0x5044f903fc00b642 0x0a089f207f8016c8 0x4000f803fc01fe00 0x48001f007f803fc0

def z349 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0xee1098fffc0f8fc5 0xfdc2131fff81f1f8

def z350 : W := mkw 0x99f9d00003ed6c00 0x333f3a00007dad80 0xc5c0000003fffe00 0x38b80000007fffc0

def z351 : W := mkw 0xffffffffffffffc2 0x3ffffffffffffff8 0xefffffffffffffc7 0xfdfffffffffffff8

def z352 : W := mkw 0x7bfeffdbd8818048 0x0f7fdffb7b103009 0x7fffffffff8181ff 0xeffffffffff0303f

def z353 : W := mkw 0x0000021414020291 0x0000004282804052 0x0000001c1c000000 0x8000000383800000

def z354 : W := mkw 0xafbf2efc6b7e35b2 0x55f7e5df8d6fc6b6 0xbfff67fce3fe71ff 0xb7ffecff9c7fce3f

def z355 : W := mkw 0x2b2a04c800000000 0x0565409900000000 0x002f00e000000001 0x0005e01c00000000

def z356 : W := mkw 0x00408107048382c8 0x00081020e0907059 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z357 : W := mkw 0x04d1933735bfbfdb 0x009a3266e6b7f7fb 0xffd09f1f1ffffffe 0xfffa13e3e3ffffff

def z358 : W := mkw 0xafba06fc035a01b0 0x55f740df806b4036 0x33c007fc038001ff 0x867800ff8070003f

def z359 : W := mkw 0x0364eda3eed1f76a 0x806c9db47dda3eed 0x7fe0ffe3fff1ffff 0x6ffc1ffc7ffe3fff

def z360 : W := mkw 0x0406286d6c12b7c2 0x0080c50dad8256f8 0x6200f8fffc01ffc5 0xcc401f1fff803ff8

def z361 : W := mkw 0x0000002120109140 0x0000000424021228 0x640000000071f1c0 0x2c800000000e3e38

def z362 : W := mkw 0x8407286d6fffffc2 0x3080e50dadfffff8 0xee3ff8ffffffffc5 0xfdc7ff1ffffffff8

def z363 : W := mkw 0xaffb87ff03ff81f8 0x55ff70ffe07ff03f 0xffff87ff03ff81ff 0xfffff0ffe07ff03f

def z364 : W := mkw 0x00000025241293c0 0x00000004a4825278 0xee30f8fffc7fffc5 0xfdc61f1fff8ffff8

def z365 : W := mkw 0xfbfffffbfbfdfd68 0xbf7fffff7f7fbfad 0xffffffffffffffff 0xffffffffffffffff

def z366 : W := mkw 0xaf2f2ced6e76b7e2 0x55e5e59dadced6fc 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z367 : W := mkw 0x00408317148382d9 0x00081062e290705b 0x7fc0871f1f8181fe 0xeff810e3e3f0303f

def z368 : W := mkw 0xafb906b4037e01b0 0x55f720d6806fc036 0xb5c0070003fe01fa 0x36b800e0007fc03f

def z369 : W := mkw 0x9d2f68686a747502 0x33a5ed0d0d4e8ea0 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z370 : W := mkw 0x7c9f3a7d7c36b7c2 0x0f93e74faf86d6f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z371 : W := mkw 0x8001002123fdfd68 0xb0002004247fbfad 0xf400000003fffff8 0x3e800000007fffff

def z372 : W := mkw 0x00d0931314818a49 0x001a126262903149 0x4bd09f1f1c018e06 0xc97a13e3e38031c0

def z373 : W := mkw 0x0000031210000019 0x0000006242000003 0x100007000000003a 0x020000e000000007

def z374 : W := mkw 0x0040810200810008 0x0008102040102001 0x11c007000380003a 0x023800e000700007

def z375 : W := mkw 0x789e3a5c5d0a0a91 0x0f13c74b8ba14152 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z376 : W := mkw 0x192c680000000000 0x03258d0000000000 0x002f600000000000 0x0005ec0000000000

def z377 : W := mkw 0x04072b7f7c36b7db 0x0080e56fef86d6fb 0xfe3ffffffc7fffff 0xffc7ffffff8fffff

def z378 : W := mkw 0x0006284848000000 0x0000c50909000000 0x001f181c1c000000 0x8003e30383800000

def z379 : W := mkw 0xafbb46fca37e51b0 0xd5f768df946fca36 0xbfff67fce3fe71ff 0xb7ffecff9c7fce3f

def z380 : W := mkw 0x00000005040282c0 0x00000000a0805058 0x2200001f1c0001c4 0xc4400003e3800038

def z381 : W := mkw 0x7bfeffdadac14000 0x0f7fdffb5b582800 0x4ffffffffff1f007 0xe9fffffffffe3e00

def z382 : W := mkw 0xbffbd6fc03ff49b0 0x77ff7adf807fe936 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z383 : W := mkw 0x0006284848000000 0x0000c50909000000 0x002f60e0e0000001 0x0005ec1c1c000000

def z384 : W := mkw 0x7c9f3a5c5c262682 0x0f93e74b8b84c4d0 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z385 : W := mkw 0x8000000003c94800 0x3000000000792900 0x0000000003800000 0x0000000000700000

def z386 : W := mkw 0x00d09005058b8ad9 0x001a1200a0b1715b 0xfdd09800038f8ff8 0x3fba13000071f1ff

def z387 : W := mkw 0x00900215058b8ad9 0x00120042a0b1715b 0xffd0071c038f8ffe 0xbffa00e38071f1ff

def z388 : W := mkw 0x032044a1a250d160 0x80640894344a1a2c 0x6e20e0e3e071f1c5 0x6dc41c1c7c0e3e38

def z389 : W := mkw 0x0040c123a091d148 0x8008182474123a29 0x6e20e0e3e071f1c5 0x6dc41c1c7c0e3e38

def z390 : W := mkw 0x0000010300008048 0x0000002060001009 0x32000703000001fe 0x464000e06000003f

def z391 : W := mkw 0xbffffefd6ffffff2 0x77ffffdfadfffffe 0xffffffffffffffff 0xffffffffffffffff

def z392 : W := mkw 0xfbf8d79293c94800 0x3f7f1af252792900 0x01c0070003800002 0x003800e000700000

def z393 : W := mkw 0x00000004050a0a91 0x0000000080a14152 0x80000000000e0e00 0x100000000001c1c0

def z394 : W := mkw 0x0402037f7c1293db 0x0080406fef82527b 0x320007fffc0001ff 0xc64000ffff80003f

def z395 : W := mkw 0x0493027c013e0190 0x0092604f8027c032 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z396 : W := mkw 0x0000002000100100 0x0000000400020020 0x2e2000e0007001c5 0x25c4001c000e0038

def z397 : W := mkw 0x0401002400360180 0x008020048006c030 0xa4000000007e01c0 0x34800000000fc038

def z398 : W := mkw 0xac9f2a5c4d2e2692 0x5593e54b89a5c4d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z399 : W := mkw 0x0401002525bfbfdb 0x00802004a4b7f7fb 0xf400000003fffff8 0x3e800000007fffff

def z400 : W := mkw 0xa60306fc037e01b0 0x54c060df806fc036 0xb60007fc03fe01ff 0xb6c000ff807fc03f

def z401 : W := mkw 0x0403006d6c3693c2 0x0080600dad86d278 0xae3f00fffc7e01c5 0xf5c7e01fff8fc038

def z402 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x75c0070003f1f1fa 0x2eb800e0007e3e3f

def z403 : W := mkw 0x00408107058b8ad9 0x00081020e0b1715b 0xffc08703038f8ffe 0x7ff810e06071f1ff

def z404 : W := mkw 0x04972a7d6d3eb7d2 0x0092e54fada7d6fa 0xffffffffffffffff 0xffffffffffffffff

def z405 : W := mkw 0x0402004c4c020282 0x0080400989804050 0x0000001c1c000000 0x8000000383800000

def z406 : W := mkw 0xfbfeffdadb480030 0x5f7fdffb5b690006 0x1bffffffff80003f 0xc37ffffffff00007

def z407 : W := mkw 0x62d297dfdd8b8ad9 0x0c5a52fbfbb1715b 0xffd09fffff8f8fff 0xfffa13fffff1f1ff

def z408 : W := mkw 0x78debb5a58000000 0x0f1bd76b4b000000 0x0bdf9f1f1c000006 0xc17bf3e3e3800000

def z409 : W := mkw 0xbfbf6efc037e65b0 0x77f7eddf806fccb6 0xbfff67fc03fe71ff 0xb7ffecff807fce3f

def z410 : W := mkw 0x7bfefffbf8109168 0x8f7fdfff7f02122d 0x3bfffffffc0001ff 0xc77fffffff80003f

def z411 : W := mkw 0x7bfefcc8c8000000 0x0f7fdf9919000000 0x09fff8e0e0000001 0x013fff1c1c000000

def z412 : W := mkw 0x0005280000242400 0x0000a50000048480 0x801f1800000e0e00 0x1003e3000001c1c0

def z413 : W := mkw 0x0403006d203691c0 0x0080600da406d238 0xee3fe0ffe07ff1c5 0xfdc7fc1ffc0ffe38

def z414 : W := mkw 0x99bd3800036c2c00 0x3337a700006d8580 0x8dff180003fe0e00 0x31bfe300007fc1c0

def z415 : W := mkw 0xaffbc7fe83ff41b8 0xd5ff78ffd07fe837 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z416 : W := mkw 0x0767edefec36b7c2 0x00ecfdbdfd86d6f8 0xeffffffffc7fffc7 0xfdffffffff8ffff8

def z417 : W := mkw 0x89b9000003ed6c00 0x31372000007dad80 0xcdff000003fffe00 0x39bfe000007fffc0

def z418 : W := mkw 0xfbffffdadb6c0000 0x1f7ffffb5b6d8000 0x8ffffffffffe0007 0xf1ffffffffffc000

def z419 : W := mkw 0x0447a96f6cb7b7ca 0x0088f52ded96f6f9 0xffffffffffffffff 0xffffffffffffffff

def z420 : W := mkw 0x99fdfa1403ef6c90 0x333fbf42807ded92 0xffffff1c03fffffe 0xbfffffe3807fffff

def z421 : W := mkw 0xbc9f3a5c012e2c90 0x7793e74b8025c592 0x801f181c000e0e00 0x9003e3038001c1c0

def z422 : W := mkw 0x0040910714838ac9 0x00081220e2907159 0xee10981f1c0f8fc4 0xfdc21303e381f1f8

def z423 : W := mkw 0xabb806b003580130 0x557700d6006b0026 0x3fe007e003f001ff 0x27fc00fc007e003f

def z424 : W := mkw 0xacdb935f15af8ad9 0x559b726be2b5f15b 0xffdf9f1f1f8f8ffe 0xfffbf3e3e3f1f1ff

def z425 : W := mkw 0x80010000036c0000 0x10002000006d8000 0x8400000003fe0000 0x30800000007fc000

def z426 : W := mkw 0x00d0900000000000 0x001a120000000000 0x09d0980000000000 0x013a130000000000

def z427 : W := mkw 0x0090021000000000 0x0012004200000000 0x0bd0071c00000006 0x817a00e380000000

def z428 : W := mkw 0x260204e800100120 0x44c0409d00020024 0x000000e000000001 0x0000001c00000000

def z429 : W := mkw 0x0090121011080811 0x0012024202210102 0x0000000000000000 0x0000000000000000

def z430 : W := mkw 0xac9b125c152e0a91 0x5593624b82a5c152 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z431 : W := mkw 0x0200058280000028 0x804000b050000005 0x100007000000003a 0x020000e000000007

def z432 : W := mkw 0x220206d800000000 0x044040db00000000 0x020007fc00000007 0x804000ff80000000

def z433 : W := mkw 0xafbb06dc036e00b0 0x55f760db806dc016 0x91df071c038e003a 0x923be0e38071c007

def z434 : W := mkw 0x00000005040282d9 0x00000000a080505b 0x30000000000001f8 0x060000000000003f

def z435 : W := mkw 0xffbf6efccb7e01b0 0x5ff7eddf996fc036 0xbfff67fce3fe01ff 0xb7ffecff9c7fc03f

def z436 : W := mkw 0x00d0931311898859 0x001a12626231310b 0x7fc08703038181fe 0x6ff810e06070303f

def z437 : W := mkw 0x0761c5a7a6f7f7ea 0x80ec38b4f4defefd 0xffe0e7e3e3ffffff 0x7ffc1cfc7c7fffff

def z438 : W := mkw 0x00d4bb177d8bbedb 0x001a9762efb177db 0xffd0ff1fff8ffffe 0xfffa1fe3fff1ffff

def z439 : W := mkw 0x0360c583a081d048 0x806c18b074103a09 0x4be0e7e3e001f007 0x497c1cfc7c003e00

def z440 : W := mkw 0x0407286868343502 0x0080e50d0d0686a0 0xcc3ff8e0e07ffe01 0x3987ff1c1c0fffc0

def z441 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xee20e0e3e07fffc5 0x7dc41c1c7c0ffff8

def z442 : W := mkw 0x99fdf903a3edfc48 0xb33fbf20747dbf89 0xcdfff803e3fffe00 0x79bfff007c7fffc0

def z443 : W := mkw 0x9dfdf82403ff6db0 0x73bfbf04807fedb6 0xfdfff80003fffff8 0x3fbfff00007fffff

def z444 : W := mkw 0x0040810200000000 0x0008102040000000 0x0bc0870300000006 0x417810e060000000

def z445 : W := mkw 0x036085a302d18168 0x006c10b4605a302d 0x7fe087e303f181ff 0x6ffc10fc607e303f

def z446 : W := mkw 0x0403006d043683c0 0x0080600da086d078 0xee3f98ff1c7f8fc5 0xfdc7f31fe38ff1f8

def z447 : W := mkw 0x8401002523ffd1f8 0xd0802004a47ffa3f 0xf400000003fff1f8 0x3e800000007ffe3f

def z448 : W := mkw 0x000000016c009242 0x000000002d801248 0x00000003fc000000 0x400000007f800000

def z449 : W := mkw 0x00000005040282c0 0x00000000a0805058 0xe4000000000f8fc0 0x3c8000000001f1f8

def z450 : W := mkw 0x0044b9037c81be4b 0x000897206f9037c9 0x4000f803fc01fe00 0x48001f007f803fc0

def z451 : W := mkw 0x7bfeffdfdc0282d9 0x0f7fdffbfb80505b 0x3bfffffffc0001ff 0xc77fffffff80003f

def z452 : W := mkw 0xfffffffada740120 0x5fffffff5b4e8024 0x0bfffffffc700007 0xc17fffffff8e0000

def z453 : W := mkw 0xac9f2a7d6d3eb7d2 0x5593e54fada7d6fa 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z454 : W := mkw 0x7bf8d7b3b2d1d168 0x8f7f1af6765a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z455 : W := mkw 0x99fcf80003c96c00 0x333f9f0000792d80 0x41c0f8000381fe00 0x08381f0000703fc0

def z456 : W := mkw 0x00004000a0005000 0x8000080014000a00 0x00006000e0007000 0x00000c001c000e00

def z457 : W := mkw 0x89f9931717ef8ad9 0x113f3262e2fdf15b 0xffff9f1f1fff8ffe 0xfffff3e3e3fff1ff

def z458 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0x803f00fc007e0001 0x9007e01f800fc000

def z459 : W := mkw 0xafbb06fd077e83f0 0x55f760dfa0efd07e 0xffff9fff1fff8fff 0xfffff3ffe3fff1ff

def z460 : W := mkw 0x7b2e6fdad8000000 0x0f65cdfb5b000000 0x022f67fffc000007 0xc045ecffff800000

def z461 : W := mkw 0x88990000012c0000 0x1113200000258000 0x801f0000000e0000 0x1003e0000001c000

def z462 : W := mkw 0x9dfdf82527ffffc2 0x33bfbf04a4fffff8 0xedfff80003ffffc0 0x3dbfff00007ffff8

def z463 : W := mkw 0x000000012400b642 0x00000000248016c8 0x400000000001fe00 0x0800000000003fc0

def z464 : W := mkw 0x8361c5a3a3fdfd68 0xb06c38b4747fbfad 0xffe0e7e3e3ffffff 0x7ffc1cfc7c7fffff

def z465 : W := mkw 0x00000005058b8ad9 0x00000000a0b1715b 0xfe10981f1f8f8ffc 0xffc21303e3f1f1ff

def z466 : W := mkw 0x6002025858000000 0x0c00404b0b000000 0x0000001c1c000000 0x8000000383800000

def z467 : W := mkw 0x2fba06fc001201b0 0x45f740df80024036 0x3bff07fc000001ff 0x877fe0ff8000003f

def z468 : W := mkw 0x00900214010a0090 0x0012004280214012 0x8010001c000e0000 0x900200038001c000

def z469 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x33c007e3e38001ff 0x467800fc7c70003f

def z470 : W := mkw 0x0160c103a2c1d048 0x802c182074583a09 0x4de0e003e3f1f000 0x69bc1c007c7e3e00

def z471 : W := mkw 0x0000000104008240 0x0000000020801048 0x400098031c018e00 0x48001300638031c0

def z472 : W := mkw 0x0360c583a2c1d068 0x806c18b074583a0d 0x51c0e703e381f03a 0x4a381ce07c703e07

def z473 : W := mkw 0x5447f96ffc36b7c2 0x0a88ff2dff86d6f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z474 : W := mkw 0x024085a3a0919168 0x804810b47412322d 0x7fc087e3e38181ff 0x6ff810fc7c70303f

def z475 : W := mkw 0xbfffffffa3fffdf8 0xf7fffffff47fffbf 0xffffffffe3ffffff 0xfffffffffc7fffff

def z476 : W := mkw 0x1040d00000814800 0x22081a0000102900 0x0000000000000000 0x0000000000000000

def z477 : W := mkw 0x00d09316158b0a99 0x001a1262c2b16153 0x91d01f1c1f8e0e3a 0x923a03e383f1c1c7

def z478 : W := mkw 0x2bfac7fba2d1d168 0x857f58ff745a3a2d 0x7fffe7ffe3f1f1ff 0xeffffcfffc7e3e3f

def z479 : W := mkw 0x0000010314008249 0x0000002062801049 0x000000031c000000 0x4000000063800000

def z480 : W := mkw 0x2bfa97da10000000 0x057f52fb42000000 0x0bff9fff1c000007 0xc17ff3ffe3800000

def z481 : W := mkw 0x0000000120009040 0x0000000024001208 0x4000e003e001f000 0x48001c007c003e00

def z482 : W := mkw 0x00900317150a82d9 0x00120062e2a1505b 0xbfd0071f1f8e01fe 0xf7fa00e3e3f1c03f

def z483 : W := mkw 0xaf2b04ec037e01b0 0x55e5609d806fc036 0xb42f00e003fe01f9 0x3685e01c007fc03f

def z484 : W := mkw 0x7bfeffdad9890800 0x0f7fdffb5b312100 0xcfffffffff8f8e07 0xf9fffffffff1f1c0

def z485 : W := mkw 0x1004380000002c00 0x2200870000000580 0x0000180000000e00 0x00000300000001c0

def z486 : W := mkw 0x00d09316110a0090 0x001a1262c2214012 0xbfd09f1f1f8e01fe 0xf7fa13e3e3f1c03f

def z487 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x01ef67e0e0000003 0x003decfc1c000000

def z488 : W := mkw 0x0040c00000814000 0x0008180000102800 0x4000e0000001f000 0x08001c0000003e00

def z489 : W := mkw 0x7bffffdad8242400 0x0f7ffffb5b048480 0xcffffffffc7ffe07 0xf9ffffffff8fffc0

def z490 : W := mkw 0x1044f8016c81fe42 0x22089f002d903fc8 0x4000f803fc01fe00 0x48001f007f803fc0

def z491 : W := mkw 0xbbf8d69003c94830 0x777f1ad200792906 0x11c007000380003a 0x023800e000700007

def z492 : W := mkw 0x7bfefffafa505120 0x8f7fdfff5f4a0a24 0x0bfffffffc707007 0xc17fffffff8e0e00

def z493 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0x01ef600003f07000 0x003dec00007e0e00

def z494 : W := mkw 0xfbfffcc8cbed6c00 0x3f7fff99197dad80 0xcdfff8e0e3fffe01 0x39bfff1c1c7fffc0

def z495 : W := mkw 0x0090000001080000 0x0012000000210000 0x8dd00000038e0000 0x31ba00000071c000

def z496 : W := mkw 0x032004a122509160 0x00640094244a122c 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z497 : W := mkw 0x89bd2800036c2400 0x1137a500006d8480 0xcdfff80003fffe00 0x39bfff00007fffc0

def z498 : W := mkw 0x0000000400020080 0x0000000080004010 0xae10001c000e01c4 0xb5c200038001c038

def z499 : W := mkw 0x0407284c4c262682 0x0080e5098984c4d0 0xcc3ff81c1c7ffe00 0xb987ff03838fffc0

def z500 : W := mkw 0x7b6efdcad8000000 0x0f6ddfb95b000000 0x002ff8e3fc000001 0x4005ff1c7f800000

def z501 : W := mkw 0x1044f80000000000 0x02089f0000000000 0x0000f80000000000 0x00001f0000000000

def z502 : W := mkw 0x00901317150a8ad9 0x00120262e2a1515b 0xb2101f1f1c0e0ffe 0xd64203e3e381c1ff

def z503 : W := mkw 0x0360c58280000000 0x006c18b050000000 0x01c0070000000002 0x003800e000000000

def z504 : W := mkw 0x07276cedee76f7e2 0x80e4ed9dbdcedefc 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z505 : W := mkw 0x03f0d7b3b2d1d168 0x807e1af6765a3a2d 0x7ff0fffffff1f1ff 0xeffe1ffffffe3e3f

def z506 : W := mkw 0x99fdf800012c2c00 0x333fbf0000258580 0x89fff800000e0e00 0x113fff000001c1c0

def z507 : W := mkw 0x5004380058000000 0x0a0087000b000000 0x000018001c000000 0x0000030003800000

def z508 : W := mkw 0x7bfefffada500120 0x0f7fdfff5b4a0024 0x3ffffffffff001ff 0xe7fffffffffe003f

def z509 : W := mkw 0x000528050426a6c0 0x0000a500a084d4d8 0xee3ff81f1c7fffc4 0xfdc7ff03e38ffff8

def z510 : W := mkw 0x000428056c02b6c2 0x00008500ad8056d8 0xee10f81ffc0fffc4 0xfdc21f03ff81fff8

def z511 : W := mkw 0x0407286d6ef7f7ea 0x8080e50daddefefd 0xfe3ff8fffffffffd 0xffc7ff1fffffffff

def z512 : W := mkw 0x04d2937f7d9b9bdb 0x009a526fefb3737b 0xffd09fffff8f8fff 0xfffa13fffff1f1ff

def z513 : W := mkw 0x040528252436b7c2 0x0080a504a486d6f8 0xec3ff800007fffc0 0x3d87ff00000ffff8

def z514 : W := mkw 0x996df80002e56c00 0x332dbf00005cad80 0x402ff8000071fe00 0x0805ff00000e3fc0

def z515 : W := mkw 0x00d5bb1715afaed9 0x001ab762e2b5f5db 0xffffff1f1ffffffe 0xffffffe3e3ffffff

def z516 : W := mkw 0xafbb06fd6f7e93f2 0x55f760dfadefd27e 0xbfff07fffffe01ff 0xf7ffe0ffffffc03f

def z517 : W := mkw 0x03f0d797958b8ad9 0x007e1af2f2b1715b 0xfff0ffffff8f8fff 0xfffe1ffffff1f1ff

def z518 : W := mkw 0xffbf3efc5b7e01b0 0x5ff7e7df8b6fc036 0xbfff1ffc1ffe01ff 0xb7ffe3ff83ffc03f

def z519 : W := mkw 0x6362c7dad8000000 0x0c6c58fb5b000000 0x0be0e7fffc000007 0xc17c1cffff800000

def z520 : W := mkw 0x0000000000000000 0x0000000000000000 0x0a20e0e3e0000005 0x41441c1c7c000000

def z521 : W := mkw 0x0000000000000000 0x0000000000000000 0xcc109800000f8e00 0x398213000001f1c0

def z522 : W := mkw 0x040528256c36b7c2 0x0080a504ad86d6f8 0xe400f803fc7fffc0 0x7c801f007f8ffff8

def z523 : W := mkw 0x0320048000000000 0x0064009000000000 0x0be007e000000007 0x017c00fc00000000

def z524 : W := mkw 0x5046f94ad8000000 0x0a08df295b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z525 : W := mkw 0x1bfcfda3a2d1d168 0x837f9fb4745a3a2d 0x7fffffe3e3f1f1ff 0x6ffffffc7c7e3e3f

def z526 : W := mkw 0x0360d5a3b6d1db69 0x806c1ab476da3b6d 0x7fe0ffe3fff1ffff 0x6ffc1ffc7ffe3fff

def z527 : W := mkw 0x9ffffdefefffffea 0xb3ffffbdfdfffffd 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xa21f18fffc0e0fc5 0xd443e31fff81c1f8

def z529 : W := mkw 0xabf8c79283c94038 0xd57f18f250792807 0x11c007000380003a 0x023800e000700007

def z530 : W := mkw 0x0767edebeaf5f56a 0x80ecfdbd7d5ebead 0x7fefe7e3e3f1f1ff 0x6ffdfcfc7c7e3e3f

def z531 : W := mkw 0xabf8979717cb8af9 0x557f12f2e2f9715f 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z532 : W := mkw 0x99fff8484bed6c00 0x333fff09097dad80 0xcffff8fffffffe05 0xf9ffff1fffffffc0

def z533 : W := mkw 0x0406286d6c1293c2 0x0080c50dad825278 0x2a3ff8fffc0001c5 0xc547ff1fff800038

def z534 : W := mkw 0x0407284848242402 0x0080e50909048480 0x000f000000000000 0x0001e00000000000

def z535 : W := mkw 0x04973a7d7d3ebfd3 0x0092e74fafa7d7fa 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z536 : W := mkw 0x03f0d7b3b3d9d979 0x807e1af6767b3b2f 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z537 : W := mkw 0x0360c5a282500120 0x006c18b4504a0024 0x3fe0e7e3e3f001ff 0x67fc1cfc7c7e003f

def z538 : W := mkw 0x620204c8c8000000 0x0c40409919000000 0x000000e0e0000001 0x0000001c1c000000

def z539 : W := mkw 0x0120000002400000 0x0024000000480000 0x0de0000003f00000 0x21bc0000007e0000

def z540 : W := mkw 0x84010025277eb7f2 0x50802004a4efd6fe 0xf400000003fffff8 0x3e800000007fffff

def z541 : W := mkw 0x0000000002c14028 0x8000000000582805 0x1000000003800038 0x0200000000700007

def z542 : W := mkw 0x9bfdfd8283ed6c28 0xb37fbfb0507dad85 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z543 : W := mkw 0x8761c5a7a3ffd1f8 0xd0ec38b4f47ffa3f 0xffe0e7e3e3fff1ff 0x7ffc1cfc7c7ffe3f

def z544 : W := mkw 0x0320048002400020 0x0064009000480004 0x11c007000380003a 0x023800e000700007

def z545 : W := mkw 0x0407284c4c262682 0x0080e5098984c4d0 0x8a3ff8fffc0e0e05 0xd147ff1fff81c1c0

def z546 : W := mkw 0xafbf2efc4b7e01b0 0x55f7e5df896fc036 0xbffffffffffe01ff 0xf7ffffffffffc03f

def z547 : W := mkw 0xaf2f2ce86a743522 0x55e5e59d0d4e86a4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z548 : W := mkw 0xadbb025c036e0090 0x55b7604b806dc012 0x8dff001c03fe0000 0xb1bfe003807fc000

def z549 : W := mkw 0x020005a3a2d1d168 0x804000b4745a3a2d 0x760007e3e3f1f1ff 0x6ec000fc7c7e3e3f

def z550 : W := mkw 0x1044f9031481ee49 0x22089f2062903dc9 0x4000f8031c01fe00 0x48001f0063803fc0

def z551 : W := mkw 0x5364fd82d8000000 0x0a6c9fb05b000000 0x0be0ffe3fc000007 0x417c1ffc7f800000

def z552 : W := mkw 0x99fdf90303edec48 0x333fbf20607dbd89 0xffffff0303fffffe 0x7fffffe0607fffff

def z553 : W := mkw 0xaf2b06fc027601b0 0x55e560df804ec036 0x322f07fc007001ff 0x8645e0ff800e003f

def z554 : W := mkw 0x7bbe6ed8c8000000 0x0f77cddb19000000 0x0bff67fce0000007 0x817fecff9c000000

def z555 : W := mkw 0x00d09316150a0a91 0x001a1262c2a14152 0x8bd09f1f1c0e0e06 0xd17a13e3e381c1c0

def z556 : W := mkw 0x072304ec027601a0 0x00e4609d804ec034 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z557 : W := mkw 0x00d6bb5f5d8b8ad9 0x001ad76bebb1715b 0xffffffffff8f8fff 0xfffffffffff1f1ff

def z558 : W := mkw 0x269206fc011a01b0 0x44d240df80234036 0xbfd007fc038e01ff 0xb7fa00ff8071c03f

def z559 : W := mkw 0x260207ff141283f9 0x44c040ffe282507f 0x320007ff1c0001ff 0xc64000ffe380003f

def z560 : W := mkw 0x272206fc025201b0 0x44e440df804a4036 0x3fe007fc03f001ff 0xa7fc00ff807e003f

def z561 : W := mkw 0xfbffffdfdfefeed9 0x3f7ffffbfbfdfddb 0xffffffffffffffff 0xffffffffffffffff

def z562 : W := mkw 0x04d7b86d6dbfbfc2 0x009af70dadb7f7f8 0xeffff8ffffffffc5 0xfdffff1ffffffff8

def z563 : W := mkw 0x000000012081d048 0x8000000024103a09 0x400000000001f000 0x0800000000003e00

def z564 : W := mkw 0xafbb06dc012e0090 0x55f760db8025c012 0x8bff07fc000e0007 0x917fe0ff8001c000

def z565 : W := mkw 0x98ddb80001ad2c00 0x331bb7000035a580 0xcddf9800038f8e00 0x39bbf3000071f1c0

def z566 : W := mkw 0x7bf8d79290000000 0x0f7f1af252000000 0x0bd09f1f1c000006 0xc17a13e3e3800000

def z567 : W := mkw 0x04d7bb5f5dafaedb 0x009af76bebb5f5db 0xffdf9f1f1f8f8ffe 0xfffbf3e3e3f1f1ff

def z568 : W := mkw 0x9dfff84c4fef6e82 0x33bfff0989fdedd0 0xcdfff81c1ffffe00 0xb9bfff0383ffffc0

def z569 : W := mkw 0x0160c02122d1d168 0x802c1804245a3a2d 0x7de0e00003f1f1f8 0x2fbc1c00007e3e3f

def z570 : W := mkw 0x7246ffdad8000000 0x0e48dffb5b000000 0x0200fffffc000007 0xc0401fffff800000

def z571 : W := mkw 0x980d280000242400 0x3301a50000048480 0x000f000000000000 0x0001e00000000000

def z572 : W := mkw 0xbffffce803fd6d20 0x77ffff9d007fada4 0xcdfff8e003fffe01 0x39bfff1c007fffc0

def z573 : W := mkw 0x000528016c24b642 0x0000a5002d8496c8 0xcc3ff803fc7ffe00 0x7987ff007f8fffc0

def z574 : W := mkw 0x0403004c00260080 0x008060098004c010 0x801f001c000e0000 0x9003e0038001c000

def z575 : W := mkw 0x0006284d4c0282c0 0x0000c509a9805058 0xee3ff8fffc0f8fc5 0xfdc7ff1fff81f1f8

def z576 : W := mkw 0x80d1900003ed6c00 0x301a3200007dad80 0xcdd0980003fffe00 0x39ba1300007fffc0

def z577 : W := mkw 0x2bb8069000000000 0x057700d200000000 0x01c0070000000002 0x003800e000000000

def z578 : W := mkw 0x8001000002646400 0x30002000004c8c80 0x0000000000707000 0x00000000000e0e00

def z579 : W := mkw 0x0360c5a7a6d3d3e8 0x806c18b4f4da7a7d 0xfff0ffffffffffff 0xfffe1fffffffffff

def z580 : W := mkw 0x8001000507efeed9 0x30002000a0fdfddb 0xf400000003fffff8 0x3e800000007fffff

def z581 : W := mkw 0x7ffffffed8360180 0x0fffffffdb06c030 0xaffffffffc7e01c7 0xf5ffffffff8fc038

def z582 : W := mkw 0x000628496c00b642 0x0000c5092d8016c8 0x4a3ff8fffc01fe05 0xc947ff1fff803fc0

def z583 : W := mkw 0xaffb97fe13ff09b9 0x55ff72ffc27fe137 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z584 : W := mkw 0xafbb07ffa37e91f8 0xd5f760fff46fd23f 0xbfff07ffe3fe01ff 0xf7ffe0fffc7fc03f

def z585 : W := mkw 0x99bd7800036c6c00 0x3337af00006d8d80 0x803f7800007e7e00 0x1007ef00000fcfc0

def z586 : W := mkw 0x99fdf80507efeec0 0x333fbf00a0fdfdd8 0xeffff81f1fffffc4 0xfdffff03e3fffff8

def z587 : W := mkw 0x7b6eedebead1d168 0x8f6dddbd7d5a3a2d 0x7fefe7e3e3f1f1ff 0x6ffdfcfc7c7e3e3f

def z588 : W := mkw 0x50d4fb17dd8b8ad9 0x0a1a9f62fbb1715b 0xffd0ff1fff8f8ffe 0xfffa1fe3fff1f1ff

def z589 : W := mkw 0x9bfdfca0a3fd7d20 0xb37fbf94147fafa4 0xcdfff8e0e3fffe01 0x39bfff1c1c7fffc0

def z590 : W := mkw 0x7bfefffbf8109140 0x0f7fdfff7f021228 0x6ffffffffc71f1c7 0xedffffffff8e3e38

def z591 : W := mkw 0x00d09317140282d9 0x001a1262e280505b 0x3bd09f1f1c0001fe 0xc77a13e3e380003f

def z592 : W := mkw 0x1447f86d6cb7ffc2 0x2288ff0dad96fff8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z593 : W := mkw 0xafffbfff7fffbffb 0x55fff7ffeffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z594 : W := mkw 0x0160c10302c1c048 0x002c182060583809 0x7fe0e70303f1f1fe 0x6ffc1ce0607e3e3f

def z595 : W := mkw 0xafffefffeffff7fa 0xd5fffdfffdfffeff 0xffffffffffffffff 0xffffffffffffffff

def z596 : W := mkw 0x0000000002c14000 0x0000000000582800 0x4400000003f1f000 0x28800000007e3e00

def z597 : W := mkw 0x032005a3a2509168 0x806400b4744a122d 0x3fe007e3e3f001ff 0x67fc00fc7c7e003f

def z598 : W := mkw 0xac9b027c037e01b0 0x5593604f806fc036 0xb41f001c03fe01f8 0xb683e003807fc03f

def z599 : W := mkw 0x00d09317140282c0 0x001a1262e2805058 0xefd09f1f1c0f8fc6 0xfdfa13e3e381f1f8

def z600 : W := mkw 0x0360c5a7a7dbdbf9 0x806c18b4f4fb7b7f 0xffe0e7e3e3ffffff 0x7ffc1cfc7c7fffff

def z601 : W := mkw 0x996de80002e56400 0x332dbd00005cac80 0x4defe00003f1f000 0x29bdfc00007e3e00

def z602 : W := mkw 0x00d0900001890800 0x001a120000312100 0x01c0000003800000 0x0038000000700000

def z603 : W := mkw 0x000428004c002602 0x00008500098004c0 0x000018001c000e00 0x00000300038001c0

def z604 : W := mkw 0x99fdfa1417ef6e91 0x333fbf4282fdedd2 0xcdfff81c1ffffe00 0xb9bfff0383ffffc0

def z605 : W := mkw 0x7ffffffffdbfbfdb 0x0fffffffffb7f7fb 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xe42f60e0e07fffc1 0x3c85ec1c1c0ffff8

def z607 : W := mkw 0x7f2f6cedec36b7c2 0x0fe5ed9dbd86d6f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z608 : W := mkw 0xac0b004800240000 0x5581600900048000 0x000f000000000000 0x0001e00000000000

def z609 : W := mkw 0x0360c5a2a2d15128 0x806c18b4545a2a25 0x11e067e0e3f0703b 0x023c0cfc1c7e0e07

def z610 : W := mkw 0xae9b06fc013e01b0 0x55d360df8027c036 0xb21f07fc000e01ff 0x9643e0ff8001c03f

def z611 : W := mkw 0xabbb06d8036c0000 0x157760db006d8000 0x8fff07fc03fe0007 0xb1ffe0ff807fc000

def z612 : W := mkw 0x19fcf80000816c00 0x233f9f0000102d80 0x49fff8000001fe00 0x093fff0000003fc0

def z613 : W := mkw 0x7bfeffdedd0a0a91 0x0f7fdffbdba14152 0x8bfffffffc0e0e07 0xd17fffffff81c1c0

def z614 : W := mkw 0x0403006800340100 0x0080600d00068020 0x002f00e000700001 0x0005e01c000e0000

def z615 : W := mkw 0x09b8000000000000 0x0137000000000000 0x09ff000000000000 0x013fe00000000000

def z616 : W := mkw 0x03b006b4035a01b0 0x007600d6806b4036 0xbff007fc03fe01ff 0xb7fe00ff807fc03f

def z617 : W := mkw 0x032045a3a250d168 0x806408b4744a1a2d 0x322067e3e07071ff 0x46440cfc7c0e0e3f

def z618 : W := mkw 0x872104a4037e01b0 0x50e42094806fc036 0xbfe007e003fe01ff 0x37fc00fc007fc03f

def z619 : W := mkw 0x99f8d31717cbcad9 0x333f1a62e2f9795b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z620 : W := mkw 0x00d0933737dbdbf9 0x801a1266e6fb7b7f 0xffd09f1f1ffffffe 0xfffa13e3e3ffffff

def z621 : W := mkw 0x0200058280000000 0x004000b050000000 0x020007e3e0000007 0x404000fc7c000000

def z622 : W := mkw 0xaf2b04ec027601a0 0x55e5609d804ec034 0xae3f00fc007e01c5 0xb5c7e01f800fc038

def z623 : W := mkw 0x7ffffffffef7f7ea 0x8fffffffffdefefd 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x2200069000000030 0x444000d200000006 0x100007000000003a 0x020000e000000007

def z625 : W := mkw 0x78debb5f5d8b8ad9 0x0f1bd76bebb1715b 0xffdf9f1f1f8f8ffe 0xfffbf3e3e3f1f1ff

def z626 : W := mkw 0xbfffffff17ffeff9 0x77ffffffe2fffdff 0xffffffff1fffffff 0xffffffffe3ffffff

def z627 : W := mkw 0x020005a3a0109168 0x804000b47402122d 0x7e20e7e3e071f1ff 0x6fc41cfc7c0e3e3f

def z628 : W := mkw 0xbfbf3efc037e2db0 0x77f7e7df806fc5b6 0xbfff1ffc03fe0fff 0xb7ffe3ff807fc1ff

def z629 : W := mkw 0x289a025800000000 0x0513404b00000000 0x001f001c00000000 0x8003e00380000000

def z630 : W := mkw 0x9bf8d5a3a3d9d968 0xb37f1ab4747b3b2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z631 : W := mkw 0x620207dfdc0282d9 0x0c4040fbfb80505b 0x320007fffc0001ff 0xc64000ffff80003f

def z632 : W := mkw 0x7bfeffdbdc818a49 0x0f7fdffb7b903149 0x4bfffffffc018e07 0xc97fffffff8031c0

def z633 : W := mkw 0x260207ffa01291f8 0xc4c040fff402523f 0x320007ffe00001ff 0xc64000fffc00003f

def z634 : W := mkw 0x0407286c6c363782 0x0080e50d8d86c6f0 0x803f78fcfc7e7e01 0x9007ef1f9f8fcfc0

def z635 : W := mkw 0x0567e86d6ef7f7c2 0x00acfd0daddefef8 0xeffff8ffffffffc5 0xfdffff1ffffffff8

def z636 : W := mkw 0x0006286968109140 0x0000c50d2d021228 0x6e3ff8fffc71f1c5 0xedc7ff1fff8e3e38

def z637 : W := mkw 0x0001000000240000 0x0000200000048000 0x8c3f0000007e0000 0x3187e000000fc000

def z638 : W := mkw 0x0401002526f7f7ea 0x80802004a4defefd 0xf400000003fffff8 0x3e800000007fffff

def z639 : W := mkw 0xbf2f6ce802746520 0x77e5ed9d004e8ca4 0x002f60e000707001 0x0005ec1c000e0e00

def z640 : W := mkw 0x19fcfb1210000000 0x033f9f6242000000 0x0bffff1f1c000006 0xc17fffe3e3800000

def z641 : W := mkw 0x0160c00000000000 0x002c180000000000 0x09e0e00000000000 0x013c1c0000000000

def z642 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0x81df1800038e0e00 0x103be3000071c1c0

def z643 : W := mkw 0x0040c10280000000 0x0008182050000000 0x0000e003e0000000 0x40001c007c000000

def z644 : W := mkw 0x10d4fb17158beed9 0x221a9f62e2b17ddb 0xffd0ff1f1f8ffffe 0xfffa1fe3e3f1ffff

def z645 : W := mkw 0x07272ced6e76b7e2 0x00e4e59dadced6fc 0xffffffffffffffff 0xffffffffffffffff

def z646 : W := mkw 0x7bf8d79290000000 0x0f7f1af252000000 0x0be0e7e3e0000007 0x417c1cfc7c000000

def z647 : W := mkw 0x0240c5a3a091d168 0x804818b474123a2d 0x7200e7e3e001f1ff 0x4e401cfc7c003e3f

def z648 : W := mkw 0x03f0d79797cbcaf9 0x807e1af2f2f9795f 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z649 : W := mkw 0x020007b7b41293f9 0x804000f6f682527f 0x320007fffc0001ff 0xc64000ffff80003f

def z650 : W := mkw 0x80010000012c2c00 0x3000200000258580 0x80000000000e0e00 0x100000000001c1c0

def z651 : W := mkw 0xffffffffdfff8bf9 0x5ffffffffbfff17f 0xffffffffffff8fff 0xfffffffffffff1ff

def z652 : W := mkw 0x03f0d79293c94839 0x807e1af252792907 0x11c007000380003a 0x023800e000700007

def z653 : W := mkw 0x84d1933717ff8bf9 0x509a3266e2fff17f 0xffd09f1f1fff8ffe 0xfffa13e3e3fff1ff

def z654 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x4020e0e3e071f001 0x48041c1c7c0e3e00

def z655 : W := mkw 0xafbb06fd237e91f0 0x55f760dfa46fd23e 0xffffe7ffe3fff1ff 0xfffffcfffc7ffe3f

def z656 : W := mkw 0x189c380000000000 0x0313870000000000 0x001f180000000000 0x0003e30000000000

def z657 : W := mkw 0x0407284d6c26b6c2 0x0080e509ad84d6d8 0xc01ff81ffc0ffe00 0xd803ff03ff81ffc0

def z658 : W := mkw 0x00d0931315898a59 0x001a126262b1314b 0x51c09f031f818e3a 0x4a3813e063f031c7

def z659 : W := mkw 0x0360c58382c1c068 0x806c18b07058380d 0x7fc08703038181fe 0x6ff810e06070303f

def z660 : W := mkw 0x89f9900003ed0800 0x113f3200007da100 0xcdff980003ff8e00 0x39bff300007ff1c0

def z661 : W := mkw 0x2fbb06fc00360180 0x05f760df8006c030 0xafff07fc007e01c7 0xb5ffe0ff800fc038

def z662 : W := mkw 0x8929000002640000 0x11252000004c8000 0x002f000000700000 0x0005e000000e0000

def z663 : W := mkw 0x99bd6800036c6400 0x3337ad00006d8c80 0x8dff600003fe7000 0x31bfec00007fce00

def z664 : W := mkw 0x620207fbf8109168 0x8c4040ff7f02122d 0x320007fffc0001ff 0xc64000ffff80003f

def z665 : W := mkw 0x9bfdfca003fd6d20 0x337fbf94007fada4 0xffffffe003ffffff 0x3ffffffc007fffff

def z666 : W := mkw 0x2bfac7da80000000 0x057f58fb50000000 0x0bffe7ffe0000007 0xc17ffcfffc000000

def z667 : W := mkw 0xff2f6ce8ca740120 0x5fe5ed9d194e8024 0x002f60e0e0700001 0x0005ec1c1c0e0000

def z668 : W := mkw 0x7bbe7ed8d8000000 0x0f77cfdb1b000000 0x003f78fcfc000001 0x8007ef1f9f800000

def z669 : W := mkw 0x0040900000810800 0x0008120000102100 0x4000980000018e00 0x08001300000031c0

def z670 : W := mkw 0x0000000100008040 0x0000000020001008 0x6e008003000181c4 0x6dc0100060003038

def z671 : W := mkw 0x0000002527dbdbf9 0x80000004a4fb7b7f 0xf400000003fffff8 0x3e800000007fffff

def z672 : W := mkw 0x2fbf2efd6c36b7c2 0x05f7e5dfad86d6f8 0xeffffffffc7fffc7 0xfdffffffff8ffff8

def z673 : W := mkw 0x0040910210810809 0x0008122042102101 0x0000000000000000 0x0000000000000000

def z674 : W := mkw 0x0360c7b7b6d3d3f9 0x806c18f6f6da7a7f 0x7fe0e7fffff1f1ff 0xeffc1cfffffe3e3f

def z675 : W := mkw 0x0447b96f7cb7bfcb 0x0088f72def96f7f9 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z676 : W := mkw 0x0360c5a3a0109140 0x006c18b474021228 0x6fe0e7e3e071f1c7 0x6dfc1cfc7c0e3e38

def z677 : W := mkw 0x7bfcff92d8000000 0x0f7f9ff25b000000 0x01c0ff03fc000002 0x40381fe07f800000

def z678 : W := mkw 0xab28048002400020 0x5565009000480004 0x0000000000000000 0x0000000000000000

def z679 : W := mkw 0x00d09337359b9bd9 0x001a1266e6b3737b 0xfff0ffffffffffff 0xfffe1fffffffffff

def z680 : W := mkw 0x2bfa97df158b8ad9 0x057f52fbe2b1715b 0xffff9fff1f8f8fff 0xfffff3ffe3f1f1ff

def z681 : W := mkw 0x660207fed81201b0 0x4cc040ffdb024036 0x320007fffc0001ff 0xc64000ffff80003f

def z682 : W := mkw 0x8bf9c5a3a3fdd168 0x917f38b4747fba2d 0xffffe7e3e3fff1ff 0x7ffffcfc7c7ffe3f

def z683 : W := mkw 0x10d4f80001896c00 0x221a9f0000312d80 0xcdd0f800038ffe00 0x39ba1f000071ffc0

def z684 : W := mkw 0x8161c00003ed6c00 0x302c3800007dad80 0xcde0e00003fffe00 0x39bc1c00007fffc0

def z685 : W := mkw 0x1164f80002c16c00 0x222c9f0000582d80 0x4de0f80003f1fe00 0x29bc1f00007e3fc0

def z686 : W := mkw 0xafbb06fd07ff8bf9 0x55f760dfa0fff17f 0xffff07fc03ff8fff 0xbfffe0ff807ff1ff

def z687 : W := mkw 0x50046800c8000000 0x0a008d0019000000 0x00006000e0000000 0x00000c001c000000

def z688 : W := mkw 0x9045f80003ed6c00 0x3208bf00007dad80 0xc400f80003fffe00 0x38801f00007fffc0

def z689 : W := mkw 0x2762c7ffa2d3d1f8 0xc4ec58fff45a7a3f 0x7fe0e7ffe3f1f1ff 0xeffc1cfffc7e3e3f

def z690 : W := mkw 0xafbb06f8037c0130 0x55f760df006f8026 0x11ef07e003f0003b 0x023de0fc007e0007

def z691 : W := mkw 0x7bf8d79291890819 0x0f7f1af252312103 0x11c007000380003a 0x023800e000700007

def z692 : W := mkw 0xac9b027c013e0190 0x5593604f8027c032 0xae3f00fc007e01c5 0xb5c7e01f800fc038

def z693 : W := mkw 0x9bfdffb7b7fffff9 0xb37fbff6f6ffffff 0xffffffffffffffff 0xffffffffffffffff

def z694 : W := mkw 0x9dfff86c03ff6d80 0x33bfff0d807fedb0 0xeffff8fc03ffffc5 0xbdffff1f807ffff8

def z695 : W := mkw 0x99fdf8016fedfe42 0x333fbf002dfdbfc8 0xcdfff803fffffe00 0x79bfff007fffffc0

def z696 : W := mkw 0x0160c00002c14000 0x002c180000582800 0x01c0000003800000 0x0038000000700000

def z697 : W := mkw 0x0360c5a3a0109168 0x806c18b47402122d 0x3be0e7e3e00001ff 0x477c1cfc7c00003f

def z698 : W := mkw 0x99fdf800036c0000 0x133fbf00006d8000 0x8dfff80003fe0000 0x31bfff00007fc000

def z699 : W := mkw 0x0120400002404000 0x0024080000480800 0x0020600000707000 0x00040c00000e0e00

def z700 : W := mkw 0x1bfcfd8280000000 0x037f9fb050000000 0x0bffffe3e0000007 0x417ffffc7c000000

def z701 : W := mkw 0x99fdf90317edee49 0x333fbf2062fdbdc9 0xcdfff8031ffffe00 0x79bfff0063ffffc0

def z702 : W := mkw 0xaffbc7fe837e01b0 0x55ff78ffd06fc036 0xbfffe7ffe3fe01ff 0xf7fffcfffc7fc03f

def z703 : W := mkw 0x00000317140282d9 0x00000062e280505b 0xfe109f1f1c0f8ffe 0xffc213e3e381f1ff

def z704 : W := mkw 0x84910234037e01b0 0x50922046806fc036 0xbfd0071c03fe01fe 0xb7fa00e3807fc03f

def z705 : W := mkw 0x040728696c34b742 0x0080e50d2d8696e8 0x402ff8e3fc71fe01 0x4805ff1c7f8e3fc0

def z706 : W := mkw 0x1dfff86d6c36b7c2 0x03bfff0dad86d6f8 0xeffff8fffc7fffc5 0xfdffff1fff8ffff8

def z707 : W := mkw 0x7bbe7fdad8000000 0x0f77cffb5b000000 0x023f7ffffc000007 0xc047efffff800000

def z708 : W := mkw 0xafbb16fc037e09b0 0x55f762df806fc136 0xbfff1ffc03fe0fff 0xb7ffe3ff807fc1ff

def z709 : W := mkw 0x7bbe6fdad8000000 0x0f77cdfb5b000000 0x0bff67fffc000007 0xc17fecffff800000

def z710 : W := mkw 0x9a9d3da3a13cbd68 0xb353a7b4742797ad 0xb21f1fe3e00e0fff 0x5643e3fc7c01c1ff

def z711 : W := mkw 0xaf6b95eb16f58b69 0x55ed72bd62deb16d 0x402f98e31c718e01 0x4805f31c638e31c0

def z712 : W := mkw 0xfb2f6ce8ea747520 0xbf65ed9d1d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z713 : W := mkw 0x9bfdfc8083ed6c00 0x337fbf90107dad80 0xcdfff8e0e3fffe01 0x39bfff1c1c7fffc0

def z714 : W := mkw 0x189e384848000000 0x0313c70909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z715 : W := mkw 0x00d0d317958bcad9 0x801a1a62f2b1795b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z716 : W := mkw 0x8899000003ed6c00 0x31132000007dad80 0xc41f000003fffe00 0x3883e000007fffc0

def z717 : W := mkw 0x9dfad06d6fdbdbc2 0x33bf5a0dadfb7b78 0x23c000ffff8001c5 0xc478001ffff00038

def z718 : W := mkw 0x192e684848000000 0x0325cd0909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z719 : W := mkw 0x03b056b4b75a5bb1 0x80760ad696eb4b76 0x803078fcfc7e7e01 0x90060f1f9f8fcfc0

def z720 : W := mkw 0xafbb06fc037e25b0 0x55f760df806fc4b6 0xffff07fc03ffffff 0xbfffe0ff807fffff

def z721 : W := mkw 0x0005280000242400 0x0000a50000048480 0xce3ff81f1c7ffe04 0xf9c7ff03e38fffc0

def z722 : W := mkw 0x99fdfb1213ed6c19 0x333fbf62427dad83 0xdfffff1f1ffffe3e 0xfbffffe3e3ffffc7

def z723 : W := mkw 0x89f9900003ed6c00 0x313f3200007dad80 0xcdff980003fffe00 0x39bff300007fffc0

def z724 : W := mkw 0x8401002527ffffea 0xb0802004a4fffffd 0xf400000003fffff8 0x3e800000007fffff

def z725 : W := mkw 0x0360c5a2a2d15128 0x806c18b4545a2a25 0x3fe067e0e3f071ff 0x27fc0cfc1c7e0e3f

def z726 : W := mkw 0x04d7bb7a79bd3d1b 0x009af76f4f37a7a3 0x11ef67e0e3f0703b 0x023decfc1c7e0e07

def z727 : W := mkw 0x072304e802740120 0x00e4609d004e8024 0x3fef07e003f001ff 0x27fde0fc007e003f

def z728 : W := mkw 0x992d6b171666e6d9 0x3325ad62e2ccdcdb 0x322f671f1c7071fe 0xc645ece3e38e0e3f

def z729 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xbfff9fff1ffe01ff 0xf7fff3ffe3ffc03f

def z730 : W := mkw 0x7b2e6ccdcd8b8ad9 0x0f65cd99b9b1715b 0xf42f60e0e38f8ff9 0x3e85ec1c1c71f1ff

def z731 : W := mkw 0x99fdf90283ed6c08 0xb33fbf20507dad81 0xcdfff80003fffe00 0x39bfff00007fffc0

def z732 : W := mkw 0x8401002527ffffdb 0x30802004a4fffffb 0xf400000003fffff8 0x3e800000007fffff

def z733 : W := mkw 0xabb90694036e00b0 0x557720d2806dc016 0xbfff071c03fe01fe 0xb7ffe0e3807fc03f

def z734 : W := mkw 0xabbb06f8037c0120 0x157760df006f8024 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z735 : W := mkw 0x269306fc013e01b0 0x44d260df8027c036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z736 : W := mkw 0xabba06dc034a00b0 0x557740db80694016 0xbfff07fc038e01ff 0xb7ffe0ff8071c03f

def z737 : W := mkw 0xfbfeffdada404000 0x3f7fdffb5b480800 0x0bfffffffc000007 0xc17fffffff800000

def z738 : W := mkw 0x02062dcac8000000 0x0040c5b959000000 0x0a3ffffffc000007 0xc147ffffff800000

def z739 : W := mkw 0xff2f6ce8ea743522 0x5fe5ed9d1d4e86a4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z740 : W := mkw 0x0040812322d1d168 0x80081024645a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z741 : W := mkw 0x5044f903f881fc48 0xaa089f207f103f89 0x4000f803fc01fe00 0x48001f007f803fc0

def z742 : W := mkw 0x79fefa5858000000 0x0f3fdf4b0b000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z743 : W := mkw 0x2b2e2cc848000000 0x0565c59909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z744 : W := mkw 0x0044b9035c818a49 0x000897206b903149 0x4000f803fc018e00 0x48001f007f8031c0

def z745 : W := mkw 0xd445f926db7e01b0 0x5a88bf24db6fc036 0xb400f803fffe01f8 0x76801f007fffc03f

def z746 : W := mkw 0x7ff9d7b7b436b7c2 0x0fff3af6f686d6f8 0xe5c00700007fffc2 0x3cb800e0000ffff8

def z747 : W := mkw 0x99f9d00003ed6c00 0x333f3a00007dad80 0xcdff000003fffe00 0x39bfe000007fffc0

def z748 : W := mkw 0x00d09317150a82d0 0x001a1262e2a1505a 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z749 : W := mkw 0x980d280000242400 0x3301a50000048480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z750 : W := mkw 0xae9b06fc013e01b0 0x55d360df8027c036 0xbfdf07fc038e01ff 0xb7fbe0ff8071c03f

def z751 : W := mkw 0x62062fdad8000000 0x0c40c5fb5b000000 0x022f67fffc000007 0xc045ecffff800000

def z752 : W := mkw 0x1044f903ec81fe4a 0xa2089f207d903fc9 0x4000f803fc01fe00 0x48001f007f803fc0

def z753 : W := mkw 0x04010025253ebfd3 0x00802004a4a7d7fa 0xe4000000007fffc0 0x3c800000000ffff8

def z754 : W := mkw 0x0bb804a002500120 0x01770094004a0024 0x3fff07e003f001ff 0x27ffe0fc007e003f

def z755 : W := mkw 0x09be284848000000 0x0137c50909000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z756 : W := mkw 0x7adeffdad8000000 0x0f5bdffb5b000000 0x021ffffffc000007 0xc043ffffff800000

def z757 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xf5d01f1c1f8f8ffa 0xbeba03e383f1f1ff

def z758 : W := mkw 0x99fdf80003ed6c30 0x733fbf00007dad86 0xddfff80003fffe38 0x3bbfff00007fffc7

def z759 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xcffff8e3e3fffe05 0x79ffff1c7c7fffc0

def z760 : W := mkw 0x7b6eedcac8000000 0x0f6dddb959000000 0x0bfffffffc000007 0xc17fffffff800000

def z761 : W := mkw 0x00901317150a8ad9 0x00120262e2a1515b 0xbfd01f1f1f8e0ffe 0xf7fa03e3e3f1c1ff

def z762 : W := mkw 0x7bfeffdadac14028 0x8f7fdffb5b582805 0x5ffffffffff1f03f 0xebfffffffffe3e07

def z763 : W := mkw 0x8401002527fffff2 0x70802004a4fffffe 0xf400000003fffff8 0x3e800000007fffff

def z764 : W := mkw 0xd9fdf8005bed6c00 0x3b3fbf000b7dad80 0xcdfff8001ffffe00 0x39bfff0003ffffc0

def z765 : W := mkw 0xafbb06dc012e0090 0x55f760db8025c012 0xbfff07fc038e01ff 0xb7ffe0ff8071c03f

def z766 : W := mkw 0x7bfeffdad8810008 0x0f7fdffb5b102001 0x1bffffffff80003f 0xc37ffffffff00007

def z767 : W := mkw 0xadbb025c036e0090 0x55b7604b806dc012 0xbfff071c03fe01fe 0xb7ffe0e3807fc03f

def z768 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xc5ef600003fffe00 0x38bdec00007fffc0

def z769 : W := mkw 0x0360c5a2a2505120 0x806c18b4544a0a24 0x3fe0e7e3e3f071ff 0x67fc1cfc7c7e0e3f

def z770 : W := mkw 0x99fdf90283ed6c00 0x333fbf20507dad80 0xcdfff803e3fffe00 0x79bfff007c7fffc0

def z771 : W := mkw 0x0006284848000000 0x0000c50909000000 0x022f60fffc000005 0xc045ec1fff800000

def z772 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x75e067e0e3f1f1fb 0x2ebc0cfc1c7e3e3f

def z773 : W := mkw 0x04d2937f7c1293c2 0x009a526fef825278 0x2bd09ffffc0001c7 0xc57a13ffff800038

def z774 : W := mkw 0xacdb935f15af8ad9 0x559b726be2b5f15b 0xc01f981f1c0f8e00 0xd803f303e381f1c0

def z775 : W := mkw 0x3646fefc00936db0 0x66c8dfdf80126db6 0x7200fffc0001ffff 0x8e401fff80003fff

def z776 : W := mkw 0x0045a80000a52400 0x0008b5000014a480 0xcdfff80003fffe00 0x39bfff00007fffc0

def z777 : W := mkw 0x89b90000036c2400 0x11372000006d8480 0xcdff000003fffe00 0x39bfe000007fffc0

def z778 : W := mkw 0x00900215058b8ad9 0x00120042a0b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z779 : W := mkw 0x260207ff7c1293fb 0x44c040ffef82527f 0x320007fffc0001ff 0xc64000ffff80003f

def z780 : W := mkw 0xaf2b04ec027601a0 0x55e5609d804ec034 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z781 : W := mkw 0x80052800036c2400 0x1000a500006d8480 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z782 : W := mkw 0x996de80002e56400 0x332dbd00005cac80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z783 : W := mkw 0x9df9d02527ffffc2 0x33bf3a04a4fffff8 0xe5c0000003ffffc0 0x3cb80000007ffff8

def z784 : W := mkw 0x7bfeffdada400020 0x0f7fdffb5b480004 0x1bffffffff80003f 0xc37ffffffff00007

def z785 : W := mkw 0x99fdfa1013ed6c11 0x333fbf42027dad82 0xcdfff80003fffe00 0x39bfff00007fffc0

def z786 : W := mkw 0x5044f903fc81f64a 0x8a089f207f903ec9 0x4000f803fc01fe00 0x48001f007f803fc0

def z787 : W := mkw 0x0561c02526f7f7c2 0x00ac3804a4defef8 0xede0e00003ffffc0 0x3dbc1c00007ffff8

def z788 : W := mkw 0xe20307dadbed6c00 0x3c4060fb5b7dad80 0xc60007fffffffe07 0xf8c000ffffffffc0

def z789 : W := mkw 0x1046f84848000000 0x0208df0909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z790 : W := mkw 0xfbfeffdadb480000 0x1f7fdffb5b690000 0x0bffffffff800007 0xc17ffffffff00000

def z791 : W := mkw 0x6b2a07dad8000000 0x0d6540fb5b000000 0x022f07fffc000007 0xc045e0ffff800000

def z792 : W := mkw 0x7a0e2fdad8000000 0x0f41c5fb5b000000 0x020f07fffc000007 0xc041e0ffff800000

def z793 : W := mkw 0x00d09317358bdad9 0x801a1262e6b17b5b 0xffd09f1f1f8ffffe 0xfffa13e3e3f1ffff

def z794 : W := mkw 0x60062a5858000000 0x0c00c54b0b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z795 : W := mkw 0x00901215158b8ad9 0x00120242a2b1715b 0xffd01f1c1f8f8ffe 0xbffa03e383f1f1ff

def z796 : W := mkw 0x060204edec1293e2 0x80c0409dbd82527c 0x220000fffc0001c5 0xc440001fff800038

def z797 : W := mkw 0x1005680000246400 0x2200ad0000048c80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z798 : W := mkw 0x89f9c00003ed6c00 0x313f3800007dad80 0xcdffe00003fffe00 0x39bffc00007fffc0

def z799 : W := mkw 0x260206fd241293f2 0x44c040dfa482527e 0x320007fc000001ff 0x864000ff8000003f

def z800 : W := mkw 0xafbb06fc6b7e11b2 0x55f760df8d6fc236 0xbfff07fce3fe01ff 0xb7ffe0ff9c7fc03f

def z801 : W := mkw 0x99fef8484bc94800 0x333fdf0909792900 0x0bfff8ffff800005 0xc17fff1ffff00000

def z802 : W := mkw 0xafba06fc035a01b0 0x55f740df806b4036 0x3bff07fc038001ff 0x877fe0ff8070003f

def z803 : W := mkw 0x01f5f80003ed6c00 0x003ebf00007dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z804 : W := mkw 0x040100252676b7e2 0x00802004a4ced6fc 0xf400000003fffff8 0x3e800000007fffff

def z805 : W := mkw 0x7bfeffdad9890800 0x0f7fdffb5b312100 0x0bffffffff800007 0xc17ffffffff00000

def z806 : W := mkw 0x7bfeffdad8002c00 0x2f7fdffb5b000580 0x0bfffffffc000e07 0xc17fffffff8001c0

def z807 : W := mkw 0x289e2a5848000000 0x0513c54b09000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z808 : W := mkw 0x7bfeffdad9080010 0x0f7fdffb5b210002 0x1bffffffff80003f 0xc37ffffffff00007

def z809 : W := mkw 0x8929000003ed6c00 0x31252000007dad80 0xc42f000003fffe00 0x3885e000007fffc0

def z810 : W := mkw 0x0092025c010a0090 0x0012404b80214012 0xbfff07fc038e01ff 0xb7ffe0ff8071c03f

def z811 : W := mkw 0x9bf8d79293c94839 0xb37f1af252792907 0x11c007000380003a 0x023800e000700007

def z812 : W := mkw 0x0407286d6c36b7db 0x0080e50dad86d6fb 0xfe3ff8fffc7ffffd 0xffc7ff1fff8fffff

def z813 : W := mkw 0x660204edec1293c2 0x0cc0409dbd825278 0x220000fffc0001c5 0xc440001fff800038

def z814 : W := mkw 0x260206fd6c1293c2 0x04c040dfad825278 0x220007fffc0001c7 0xc44000ffff800038

def z815 : W := mkw 0x7bfeffdadbc94800 0x0f7fdffb5b792900 0xcffffffffffffe07 0xf9ffffffffffffc0

def z816 : W := mkw 0x7bfeffdad9080000 0x0f7fdffb5b210000 0x8fffffffff8e0007 0xf1fffffffff1c000

def z817 : W := mkw 0x0044a9036c81b64a 0x000895206d9036c9 0x4000f803fc01fe00 0x48001f007f803fc0

def z818 : W := mkw 0x00910214012e0090 0x001220428025c012 0xbfff071c03fe01fe 0xb7ffe0e3807fc03f

def z819 : W := mkw 0x00d09215058b8ad0 0x001a1242a0b1715a 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z820 : W := mkw 0xfc9f3a5c592e2c90 0x7f93e74b8b25c592 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z821 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0x33ef07fc03f001ff 0x867de0ff807e003f

def z822 : W := mkw 0x789e3a5858000000 0x0f13c74b0b000000 0x021f18fffc000005 0xc043e31fff800000

def z823 : W := mkw 0xfbfeffdadbc94819 0x3f7fdffb5b792903 0x1bffffffff80003f 0xc37ffffffff00007

def z824 : W := mkw 0x7bfad7dad8000000 0x0f7f5afb5b000000 0x0bff07fffc000007 0xc17fe0ffff800000

def z825 : W := mkw 0xfbfeffdadbc94800 0x3f7fdffb5b792900 0xcfffffffff8f8e07 0xf9fffffffff1f1c0

def z826 : W := mkw 0x00d6b84849890800 0x001ad70909312100 0xcffff8ffff8f8e05 0xf9ffff1ffff1f1c0

def z827 : W := mkw 0x0366edcacac14028 0x806cddb959582805 0x1bffffffff80003f 0xc37ffffffff00007

def z828 : W := mkw 0x0007284d4c26a6c0 0x0000e509a984d4d8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z829 : W := mkw 0x0360c4a0a2d15120 0x806c1894145a2a24 0x7fe0e7e0e3f1f1ff 0x2ffc1cfc1c7e3e3f

def z830 : W := mkw 0xacdbc35fa1afd0d8 0xd59b786bf435fa1b 0xc01fe01fe00ff000 0xd803fc03fc01fe00

def z831 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xbfffe7ffe3fe01ff 0xf7fffcfffc7fc03f

def z832 : W := mkw 0x7f2f6ce8ea747522 0x8fe5ed9d1d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z833 : W := mkw 0xafbb06fc4b7e01b0 0x55f760df896fc036 0xbfff07fffffe01ff 0xf7ffe0ffffffc03f

def z834 : W := mkw 0x0360c5a3a6d1d368 0x806c18b474da3a6d 0x7fe0ffe3fff1ffff 0x6ffc1ffc7ffe3fff

def z835 : W := mkw 0x07272ce86a743522 0x00e4e59d0d4e86a4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z836 : W := mkw 0xafbb04e8037c0120 0x55f7609d006f8024 0xbfff07e003fe01ff 0x37ffe0fc007fc03f

def z837 : W := mkw 0x2402027d6c1293d2 0x4480404fad82527a 0x220000fffc0001c5 0xc440001fff800038

def z838 : W := mkw 0xafbb06fc4f7e03b2 0x55f760df89efc076 0xbfff07fc1ffe01ff 0xb7ffe0ff83ffc03f

def z839 : W := mkw 0xabb906b0037c0130 0x557720d6006f8026 0xbfff07e003fe01ff 0x37ffe0fc007fc03f

def z840 : W := mkw 0xfbfeffdadbc94800 0x3f7fdffb5b792900 0x4ffffffffff1f007 0xe9fffffffffe3e00

def z841 : W := mkw 0x0401002524b7f7ca 0x80802004a496fef9 0xe4000000007fffc0 0x3c800000000ffff8

def z842 : W := mkw 0x0407286d6c36b7ea 0x8080e50dad86d6fd 0xfe3ff8fffc7ffffd 0xffc7ff1fff8fffff

def z843 : W := mkw 0x0045e80000a56400 0x0008bd000014ac80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z844 : W := mkw 0x0360c5a3a6d1db69 0x806c18b474da3b6d 0x7fe0e7e3e3f1ffff 0x6ffc1cfc7c7e3fff

def z845 : W := mkw 0x1044f9037c81fe4b 0x22089f206f903fc9 0x4000f803fc01fe00 0x48001f007f803fc0

def z846 : W := mkw 0xafbb06dc036e00b0 0x55f760db806dc016 0xbfdf071c038e01fe 0xb7fbe0e38071c03f

def z847 : W := mkw 0x0040910714838ac9 0x00081220e2907159 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z848 : W := mkw 0x9bfdfd8283ed6c00 0x337fbfb0507dad80 0xcdffff0003fffe02 0x39bfffe0007fffc0

def z849 : W := mkw 0x7c9f3a5c5d2e2e93 0x0f93e74b8ba5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z850 : W := mkw 0x99fdfa1003ed6c10 0x333fbf42007dad82 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z851 : W := mkw 0x996df80002e56c00 0x332dbf00005cad80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z852 : W := mkw 0x0401002524b7ffc2 0x20802004a496fff8 0xe4000000007fffc0 0x3c800000000ffff8

def z853 : W := mkw 0x0402016f6c1293ca 0x0080402ded825279 0x320007fffc0001ff 0xc64000ffff80003f

def z854 : W := mkw 0x992d680003ed6c00 0x3325ad00007dad80 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z855 : W := mkw 0x99fdf8004bed6c00 0x333fbf00097dad80 0xcdfff803fffffe00 0x79bfff007fffffc0

def z856 : W := mkw 0x7bfdff9290242400 0x0f7fbff252048480 0xcdffff00007ffe02 0x39bfffe0000fffc0

def z857 : W := mkw 0x192d680000242400 0x0325ad0000048480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z858 : W := mkw 0x00408317148382d9 0x00081062e290705b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z859 : W := mkw 0xabbc2e916f48b672 0x557785d22de916ce 0x51c0ff03ff81fe3a 0x4a381fe07ff03fc7

def z860 : W := mkw 0x7bfeffdadac16c00 0x2f7fdffb5b582d80 0x4ffffffffff1fe07 0xe9fffffffffe3fc0

def z861 : W := mkw 0x00d5bb1210242400 0x001ab76242048480 0xcfffff1f1c7ffe06 0xf9ffffe3e38fffc0

def z862 : W := mkw 0x88990214012e0090 0x111320428025c012 0xbfdf071c038e01fe 0xb7fbe0e38071c03f

def z863 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xb3df07fc038e01ff 0x967be0ff8071c03f

def z864 : W := mkw 0x040100252436b7db 0x00802004a486d6fb 0xf4000000007ffff8 0x3e800000000fffff

def z865 : W := mkw 0x1165f80002e56c00 0x222cbf00005cad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z866 : W := mkw 0x0401002525bfbfc2 0x00802004a4b7f7f8 0xe400000003ffffc0 0x3c800000007ffff8

def z867 : W := mkw 0x7bfefcc8c8000000 0x0f7fdf9919000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z868 : W := mkw 0x7bbe3ed858000000 0x0f77c7db0b000000 0x0bfffffffc000007 0xc17fffffff800000

def z869 : W := mkw 0xfbfdff9293ed6c28 0xbf7fbff2527dad85 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z870 : W := mkw 0xafb906b4037e01b0 0x55f720d6806fc036 0xbdff070003fe01fa 0x37bfe0e0007fc03f

def z871 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xfff0ffffff8f8fff 0xfffe1ffffff1f1ff

def z872 : W := mkw 0x5044f903fc81da49 0x8a089f207f903b49 0x4000f803fc01fe00 0x48001f007f803fc0

def z873 : W := mkw 0x00901215150a8ad1 0x00120242a2a1515a 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z874 : W := mkw 0x7bfeffdad8814008 0x8f7fdffb5b102801 0x0bfffffffc000007 0xc17fffffff800000

def z875 : W := mkw 0x0160c12322d1d148 0x002c1824645a3a29 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z876 : W := mkw 0x4402016ffc1293c2 0x0880402dff825278 0x220000fffc0001c5 0xc440001fff800038

def z877 : W := mkw 0x889d2800012c2400 0x1113a50000258480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z878 : W := mkw 0xff2f6ce8ca746520 0x7fe5ed9d194e8ca4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z879 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xffff9ffc03ff8fff 0xbffff3ff807ff1ff

def z880 : W := mkw 0xafbb06fc077e0bb1 0x55f760df80efc176 0xbfff07fc03fe0fff 0xb7ffe0ff807fc1ff

def z881 : W := mkw 0x0044f903fc81fe4b 0x80089f207f903fc9 0x4000f803fc01fe00 0x48001f007f803fc0

def z882 : W := mkw 0x00408107058b8ad9 0x00081020e0b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z883 : W := mkw 0x2fba06fc025201b0 0x45f740df804a4036 0x3fff07fc03f001ff 0xa7ffe0ff807e003f

def z884 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x33e067e3e3f071ff 0x467c0cfc7c7e0e3f

def z885 : W := mkw 0x620207dad8000000 0x0c4040fb5b000000 0x0a3f07fffc000007 0xc147e0ffff800000

def z886 : W := mkw 0x0125680002646400 0x0024ad00004c8c80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z887 : W := mkw 0xd9fdf90293ed6c00 0x3b3fbf20527dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z888 : W := mkw 0x2fbb06fc013e0190 0x05f760df8027c032 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z889 : W := mkw 0xab68c5a3a2d1d168 0xd56d18b4745a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z890 : W := mkw 0x1360d5a3a2d1d968 0xa26c1ab4745a3b2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z891 : W := mkw 0xaf6bc5eba2f5d168 0xd5ed78bd745eba2d 0x402fe0e3e071f001 0x4805fc1c7c0e3e00

def z892 : W := mkw 0x7bfeffdad8006400 0x2f7fdffb5b000c80 0x0bfffffffc007007 0xc17fffffff800e00

def z893 : W := mkw 0x036085a322d19168 0x006c10b4645a322d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z894 : W := mkw 0x1044e903a081f448 0xa2089d2074103e89 0x4000e003e001f000 0x48001c007c003e00

def z895 : W := mkw 0x7bfeffdada404020 0x8f7fdffb5b480804 0x0bfffffffc000007 0xc17fffffff800000

def z896 : W := mkw 0x80052800012c2c00 0x3000a50000258580 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z897 : W := mkw 0x1005380000242c00 0x2200a70000048580 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z898 : W := mkw 0x50066848c8000000 0x0a00cd0919000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z899 : W := mkw 0xfbfeffdad9080010 0x5f7fdffb5b210002 0x0bfffffffc000007 0xc17fffffff800000

def z900 : W := mkw 0xabba06f803580130 0x557740df006b0026 0x3fff07fc03f001ff 0xa7ffe0ff807e003f

def z901 : W := mkw 0x040100252436b7ea 0x80802004a486d6fd 0xf4000000007ffff8 0x3e800000000fffff

def z902 : W := mkw 0x1044f9030081ec48 0x22089f2060103d89 0x4000f8030001fe00 0x48001f0060003fc0

def z903 : W := mkw 0xafbb06fc037e2db0 0x75f760df806fc5b6 0xbfff07fc03fe0fff 0xb7ffe0ff807fc1ff

def z904 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x03df1ffffc000007 0xc07be3ffff800000

def z905 : W := mkw 0x260207ffb41293f9 0xc4c040fff682527f 0x320007fffc0001ff 0xc64000ffff80003f

def z906 : W := mkw 0x89fde80003ed6400 0x113fbd00007dac80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z907 : W := mkw 0x9045f80003ed6c00 0x3208bf00007dad80 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z908 : W := mkw 0x620207fffc1293f9 0x8c4040ffff82527f 0x320007fffc0001ff 0xc64000ffff80003f

def z909 : W := mkw 0x19fdf80002e56400 0x033fbf00005cac80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z910 : W := mkw 0x0005280002e56400 0x0000a500005cac80 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z911 : W := mkw 0x04010025243693c2 0x00802004a486d278 0xa4000000007e01c0 0x34800000000fc038

def z912 : W := mkw 0xafbb46fc837e41b0 0xd5f768df906fc836 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z913 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xcffff81f1ffffe04 0xf9ffff03e3ffffc0

def z914 : W := mkw 0x89f9d00003ed4800 0x113f3a00007da900 0xcdfff80003fffe00 0x39bfff00007fffc0

def z915 : W := mkw 0xffbb46fc837e01b0 0x5ff768df906fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z916 : W := mkw 0x0005280000a56c00 0x2000a5000014ad80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z917 : W := mkw 0xaf2b06fc027601b0 0x55e560df804ec036 0x3fef07fc03f001ff 0xa7fde0ff807e003f

def z918 : W := mkw 0x7b6efdcad8000000 0x0f6ddfb95b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z919 : W := mkw 0x1445f82524b7ffc2 0x2288bf04a496fff8 0xe400f800007fffc0 0x3c801f00000ffff8

def z920 : W := mkw 0x9bfdff9293ed6c00 0x337fbff2527dad80 0xcffffffffffffe07 0xf9ffffffffffffc0

def z921 : W := mkw 0x99fdf80003ed6c28 0xb33fbf00007dad85 0xddfff80003fffe38 0x3bbfff00007fffc7

def z922 : W := mkw 0x8005280003ed6c00 0x3000a500007dad80 0xc41f180003fffe00 0x3883e300007fffc0

def z923 : W := mkw 0x62062cc8c8000000 0x0c40c59919000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z924 : W := mkw 0x00900214050a0290 0x0012004280a14052 0xbfd01f1c1f8e0ffe 0xb7fa03e383f1c1ff

def z925 : W := mkw 0xfbfeffdad9080800 0x3f7fdffb5b210100 0x0bfffffffc000007 0xc17fffffff800000

def z926 : W := mkw 0x59fef94ad8000000 0x0b3fdf295b000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z927 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0x20000000007071c0 0x04000000000e0e38

def z928 : W := mkw 0x1045f80000242400 0x0208bf0000048480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z929 : W := mkw 0xabbd2e90036c2430 0x5577a5d2006d8486 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z930 : W := mkw 0xb9fdfa1003ed6c10 0x773fbf42007dad82 0xcdfff80003fffe00 0x39bfff00007fffc0

def z931 : W := mkw 0x840100252676b7e2 0x50802004a4ced6fc 0xe4000000007fffc0 0x3c800000000ffff8

def z932 : W := mkw 0x0005280000242400 0x0000a50000048480 0xce3ff8e3e07ffe05 0x79c7ff1c7c0fffc0

def z933 : W := mkw 0x0493025c012e0090 0x0092604b8025c012 0xbfdf071c038e01fe 0xb7fbe0e38071c03f

def z934 : W := mkw 0x189d380000242400 0x0313a70000048480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z935 : W := mkw 0xfbf8d79293c94828 0xbf7f1af252792905 0x11c007000380003a 0x023800e000700007

def z936 : W := mkw 0x7b68c5a3a2d1d168 0x8f6d18b4745a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z937 : W := mkw 0xefbb06fccb7e01b0 0x5df760df996fc036 0xbfff07fce3fe01ff 0xb7ffe0ff9c7fc03f

def z938 : W := mkw 0x9bfdff9293ed6c39 0xb37fbff2527dad87 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z939 : W := mkw 0xfbfdfc8083ed6c00 0x3f7fbf90107dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z940 : W := mkw 0xdbfdfd82dbed6c00 0x3b7fbfb05b7dad80 0xcfffffe3fffffe07 0x79fffffc7fffffc0

def z941 : W := mkw 0x2fbb06fc027601a0 0x05f760df804ec034 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z942 : W := mkw 0x3bfefed848000000 0x077fdfdb09000000 0x0bfffffffc000007 0xc17fffffff800000

def z943 : W := mkw 0x789e3a797ad1d168 0x8f13c74f2f5a3a2d 0x741f181c1ff1f1f8 0xae83e30383fe3e3f

def z944 : W := mkw 0x0402006d6c1293db 0x0080400dad82527b 0x320000fffc0001fd 0xc640001fff80003f

def z945 : W := mkw 0xfbfdff9293ed6c30 0x7f7fbff2527dad86 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z946 : W := mkw 0x84010025253eb7d2 0x50802004a4a7d6fa 0xe4000000007fffc0 0x3c800000000ffff8

def z947 : W := mkw 0x032204e802500120 0x0064409d004a0024 0x3fff07fc03f001ff 0xa7ffe0ff807e003f

def z948 : W := mkw 0xbfbb16fc037e09b0 0x77f762df806fc136 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z949 : W := mkw 0xabbb06dc036e0090 0x157760db806dc012 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z950 : W := mkw 0x8493027c037e01b0 0x5092604f806fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z951 : W := mkw 0xfbfdff9293ed6c00 0x3f7fbff2527dad80 0xcfffff1f1ffffe06 0xf9ffffe3e3ffffc0

def z952 : W := mkw 0x0005280048242400 0x0000a50009048480 0xcc3ff803fc7ffe00 0x7987ff007f8fffc0

def z953 : W := mkw 0xafbb46fc837e01b0 0x55f768df906fc036 0xbfff67fce3fe01ff 0xb7ffecff9c7fc03f

def z954 : W := mkw 0x0360d5a3a2d1d968 0x806c1ab4745a3b2d 0x7fe0ffe3e3f1ffff 0x6ffc1ffc7c7e3fff

def z955 : W := mkw 0x0005280001ad2c00 0x0000a5000035a580 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z956 : W := mkw 0x1046f84848816c00 0x2208df0909102d80 0x4a3ff8fffc01fe05 0xc947ff1fff803fc0

def z957 : W := mkw 0x0407284c4c262682 0x0080e5098984c4d0 0xce3ff8fffc7ffe05 0xf9c7ff1fff8fffc0

def z958 : W := mkw 0x7b2e6cc8c8000000 0x0f65cd9919000000 0x022f60fffc000005 0xc045ec1fff800000

def z959 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xb5df071c03fe01fa 0xb6bbe0e3807fc03f

def z960 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0xfff0ffe3e3ffffff 0x7ffe1ffc7c7fffff

def z961 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xb5ef07e003fe01fb 0x36bde0fc007fc03f

def z962 : W := mkw 0xfbfeffdadbc94038 0xdf7fdffb5b792807 0x1bffffffff80003f 0xc37ffffffff00007

def z963 : W := mkw 0x9b68c5a3a2d1d168 0xb36d18b4745a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z964 : W := mkw 0x0761c5a7a6f7f7ea 0x80ec38b4f4defefd 0xf5c0070003fffffa 0x3eb800e0007fffff

def z965 : W := mkw 0x289a025c010a0090 0x0513404b80214012 0xbfdf071c038e01fe 0xb7fbe0e38071c03f

def z966 : W := mkw 0x09bd280000242400 0x0137a50000048480 0xcdfff800007ffe00 0x39bfff00000fffc0

def z967 : W := mkw 0x78defb5ad8000000 0x0f1bdf6b5b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z968 : W := mkw 0x2bba06d800000000 0x057740db00000000 0x3fff07fc038001ff 0xa7ffe0ff8070003f

def z969 : W := mkw 0x04972a5c4d2e2692 0x0092e54b89a5c4d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z970 : W := mkw 0x4006294ad8000000 0x0800c5295b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z971 : W := mkw 0x0044e903e881f44a 0x80089d207d103e89 0x4000e003e001f000 0x48001c007c003e00

def z972 : W := mkw 0x7bfeffdad8810800 0x0f7fdffb5b102100 0x4bfffffffc018e07 0xc97fffffff8031c0

def z973 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xb3d01f1f1f8e0ffe 0xd67a03e3e3f1c1ff

def z974 : W := mkw 0x0402006d6c1293ea 0x8080400dad82527d 0x320000fffc0001fd 0xc640001fff80003f

def z975 : W := mkw 0x780e284848000000 0x0f01c50909000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z976 : W := mkw 0x8401002527ffdbf9 0xd0802004a4fffb7f 0xf400000003fffff8 0x3e800000007fffff

def z977 : W := mkw 0x7bfeffdad9896c00 0x2f7fdffb5b312d80 0xcfffffffff8ffe07 0xf9fffffffff1ffc0

def z978 : W := mkw 0x8fb904a4037e01b0 0x51f72094806fc036 0xbfff07e003fe01ff 0x37ffe0fc007fc03f

def z979 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0xcffffffffc0f8e07 0xf9ffffffff81f1c0

def z980 : W := mkw 0x8401002527fff7fa 0xd0802004a4fffeff 0xf400000003fffff8 0x3e800000007fffff

def z981 : W := mkw 0x98ddf80001ad6c00 0x331bbf000035ad80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z982 : W := mkw 0x0005280000242400 0x0000a50000048480 0xc41f1800007ffe00 0x3883e300000fffc0

def z983 : W := mkw 0x989d380003ed6c00 0x3313a700007dad80 0xcc3ff80003fffe00 0x3987ff00007fffc0

def z984 : W := mkw 0x0360c5a3a2509160 0x006c18b4744a122c 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z985 : W := mkw 0x22062ed848000000 0x0440c5db09000000 0x0a3ffffffc000007 0xc147ffffff800000

def z986 : W := mkw 0x7b6eefdad8000000 0x0f6dddfb5b000000 0x0befe7fffc000007 0xc17dfcffff800000

def z987 : W := mkw 0x8165e80003ed6c00 0x302cbd00007dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z988 : W := mkw 0x62062fdad8000000 0x0c40c5fb5b000000 0x021f1ffffc000007 0xc043e3ffff800000

def z989 : W := mkw 0x19fefb5a58000000 0x033fdf6b4b000000 0x0bfffffffc000007 0xc17fffffff800000

def z990 : W := mkw 0xbc9f3a5c4d2e2e92 0x7793e74b89a5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z991 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xec109800007fffc0 0x3d821300000ffff8

def z992 : W := mkw 0x000528252436b7c0 0x0000a504a486d6f8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z993 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x2a1098fffc0001c5 0xc542131fff800038

def z994 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xc5df180003fffe00 0x38bbe300007fffc0

def z995 : W := mkw 0x99fdf80002646400 0x333fbf00004c8c80 0xcdfff800007ffe00 0x39bfff00000fffc0

def z996 : W := mkw 0x99bd780003ed6c00 0x3337af00007dad80 0xc43f780003fffe00 0x3887ef00007fffc0

def z997 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x3fffffffff8001ff 0xe7fffffffff0003f

def z998 : W := mkw 0xafbb06fc037e01b0 0x55f760df806fc036 0xffffe7fc03fff1ff 0xbffffcff807ffe3f

def z999 : W := mkw 0x89bd280003ed6c00 0x3137a500007dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1000 : W := mkw 0xfbf8d79293c94830 0x7f7f1af252792906 0x11c007000380003a 0x023800e000700007

def z1001 : W := mkw 0x89fdb80003ed2c00 0x113fb700007da580 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1002 : W := mkw 0x032045a3a250d168 0x806408b4744a1a2d 0x3fe067e3e3f071ff 0x67fc0cfc7c7e0e3f

def z1003 : W := mkw 0x2bba06fc035a01b0 0x057740df806b4036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1004 : W := mkw 0x19fdf80000a56c00 0x233fbf000014ad80 0xcdfff800007ffe00 0x39bfff00000fffc0

def z1005 : W := mkw 0x7bfeffdad8810000 0x0f7fdffb5b102000 0x4fffffffff818007 0xe9fffffffff03000

def z1006 : W := mkw 0x2bfebfda58000000 0x057fd7fb4b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1007 : W := mkw 0x9bfdfc8003ed6c20 0x337fbf90007dad84 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1008 : W := mkw 0xbbfdfc8003ed6c20 0x777fbf90007dad84 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1009 : W := mkw 0x260204ed6c1293e2 0x44c0409dad82527c 0x220000fffc0001c5 0xc440001fff800038

def z1010 : W := mkw 0x660207fffc1293f2 0x4cc040ffff82527e 0x320007fffc0001ff 0xc64000ffff80003f

def z1011 : W := mkw 0x00962a5848000000 0x0012c54b09000000 0x0bfffffffc000007 0xc17fffffff800000

def z1012 : W := mkw 0x00953800012c2c00 0x0012a70000258580 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z1013 : W := mkw 0x7bbe6ed8c8000000 0x0f77cddb19000000 0x0bfffffffc000007 0xc17fffffff800000

def z1014 : W := mkw 0xffbb16fc137e01b0 0x5ff762df826fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1015 : W := mkw 0x0402037f7c1293c2 0x0080406fef825278 0x220007fffc0001c7 0xc44000ffff800038

def z1016 : W := mkw 0x98ddf80003ed6c00 0x331bbf00007dad80 0xc41ff80003fffe00 0x3883ff00007fffc0

def z1017 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x03ef67fffc000007 0xc07decffff800000

def z1018 : W := mkw 0x0401002524b7b7ca 0x00802004a496f6f9 0xf400000003fffff8 0x3e800000007fffff

def z1019 : W := mkw 0x1044f903b481fe49 0xa2089f2076903fc9 0x4000f803fc01fe00 0x48001f007f803fc0

def z1020 : W := mkw 0x0402016fec1293ca 0x8080402dfd825279 0x220000fffc0001c5 0xc440001fff800038

def z1021 : W := mkw 0xf9fdfa1013ed6c00 0x3f3fbf42027dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1022 : W := mkw 0x0044e903e881d048 0x80089d207d103a09 0x4000f803fc01f000 0x48001f007f803e00

def z1023 : W := mkw 0x9bfdfd8283ed6c28 0xb37fbfb0507dad85 0xdfffffe3e3fffe3f 0x7bfffffc7c7fffc7

def z1024 : W := mkw 0xafbb06f8037c0130 0x55f760df006f8026 0x3fef07e003f001ff 0x27fde0fc007e003f

def z1025 : W := mkw 0x00d6bb5a59890819 0x001ad76b4b312103 0x1bffffffff80003f 0xc37ffffffff00007

def z1026 : W := mkw 0x0360c4a122d1d160 0x006c1894245a3a2c 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1027 : W := mkw 0x996df80003ed6c00 0x332dbf00007dad80 0xc42ff80003fffe00 0x3885ff00007fffc0

def z1028 : W := mkw 0x0044e903a081f448 0x80089d2074103e89 0x4000f803e001fe00 0x48001f007c003fc0

def z1029 : W := mkw 0xac9f3a5c5d2e2e93 0x5593e74b8ba5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z1030 : W := mkw 0xfbfeffdada400020 0x5f7fdffb5b480004 0x0bfffffffc000007 0xc17fffffff800000

def z1031 : W := mkw 0x7bfeffdad8814000 0x0f7fdffb5b102800 0x4bfffffffc01f007 0xc97fffffff803e00

def z1032 : W := mkw 0x7ffad7fffc1293c2 0x0fff5affff825278 0x23c007fffc0001c7 0xc47800ffff800038

def z1033 : W := mkw 0x0402027d7c1293d3 0x0080404faf82527a 0x220000fffc0001c5 0xc440001fff800038

def z1034 : W := mkw 0x99fdf90213ed6c09 0x333fbf20427dad81 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1035 : W := mkw 0x7bfeffdad8002400 0x0f7fdffb5b000480 0x4bfffffffc01fe07 0xc97fffffff803fc0

def z1036 : W := mkw 0x1bfcff9290000000 0x037f9ff252000000 0x0bfffffffc000007 0xc17fffffff800000

def z1037 : W := mkw 0x80d5b80003ed6c00 0x301ab700007dad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1038 : W := mkw 0x9bfdfc8003ed6c00 0x337fbf90007dad80 0xcfffffe003fffe07 0x39fffffc007fffc0

def z1039 : W := mkw 0x5044f903fc81be4b 0x0a089f207f9037c9 0x4000f803fc01fe00 0x48001f007f803fc0

def z1040 : W := mkw 0x8005280003ed6c00 0x3000a500007dad80 0xc42f600003fffe00 0x3885ec00007fffc0

def z1041 : W := mkw 0x060205efec1293c2 0x00c040bdfd825278 0x220007fffc0001c7 0xc44000ffff800038

def z1042 : W := mkw 0x07b306fc037e01b0 0x00f660df806fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1043 : W := mkw 0x0767edcecee766aa 0x80ecfdb9d9dcecd5 0x91df1f1c1f8e0e3a 0x923be3e383f1c1c7

def z1044 : W := mkw 0xafbb16fc137e01b0 0x55f762df826fc036 0xbfff1ffc1ffe01ff 0xb7ffe3ff83ffc03f

def z1045 : W := mkw 0x000728496c24b642 0x0000e5092d8496c8 0xce3ff8fffc7ffe05 0xf9c7ff1fff8fffc0

def z1046 : W := mkw 0xfbfeffdadbc94828 0xbf7fdffb5b792905 0x1bffffffff80003f 0xc37ffffffff00007

def z1047 : W := mkw 0x0166e84848000000 0x002cdd0909000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z1048 : W := mkw 0x99bd7800036c6c00 0x3337af00006d8d80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z1049 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x200000e0e00001c1 0x0400001c1c000038

def z1050 : W := mkw 0x7b6effdad8000000 0x0f6ddffb5b000000 0x022ffffffc000007 0xc045ffffff800000

def z1051 : W := mkw 0x0360c5a3a2d1d168 0x806c18b4745a3a2d 0x7ff0fffffff1f1ff 0xeffe1ffffffe3e3f

def z1052 : W := mkw 0x0365ed8282e56428 0x806cbdb0505cac85 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1053 : W := mkw 0x660207fffc1293ea 0x8cc040ffff82527d 0x320007fffc0001ff 0xc64000ffff80003f

def z1054 : W := mkw 0x272306fc027601b0 0x44e460df804ec036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1055 : W := mkw 0x0360c5a282d14120 0x006c18b4505a2824 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1056 : W := mkw 0x060207fffc1293fb 0x80c040ffff82527f 0x320007fffc0001ff 0xc64000ffff80003f

def z1057 : W := mkw 0x2fba06fc011a01b0 0x45f740df80234036 0xbfff07fc038e01ff 0xb7ffe0ff8071c03f

def z1058 : W := mkw 0x00d09316158b0a99 0x001a1262c2b16153 0xbfd01f1c1f8e0ffe 0xb7fa03e383f1c1ff

def z1059 : W := mkw 0x040528252436b7c2 0x0080a504a486d6f8 0xe400f800007fffc0 0x3c801f00000ffff8

def z1060 : W := mkw 0x7a9e3fdad8000000 0x0f53c7fb5b000000 0x0a3ffffffc000007 0xc147ffffff800000

def z1061 : W := mkw 0x660207fffc1293db 0x0cc040ffff82527b 0x320007fffc0001ff 0xc64000ffff80003f

def z1062 : W := mkw 0x7bfeffdad8000030 0x4f7fdffb5b000006 0x1bfffffffc00003f 0xc37fffffff800007

def z1063 : W := mkw 0x00d6b84848000000 0x001ad70909000000 0x0bfff8fffc000005 0xc17fff1fff800000

def z1064 : W := mkw 0x04010025253eb7d2 0x00802004a4a7d6fa 0xf400000003fffff8 0x3e800000007fffff

def z1065 : W := mkw 0x7b2e6fdad8000000 0x0f65cdfb5b000000 0x0a3ffffffc000007 0xc147ffffff800000

def z1066 : W := mkw 0x0762c5efeed3d3ea 0x80ec58bdfdda7a7d 0x33c007ffff8001ff 0xc67800fffff0003f

def z1067 : W := mkw 0x99bd6800036c6400 0x3337ad00006d8c80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1068 : W := mkw 0xfc9f3a5c5d2e2692 0x5f93e74b8ba5c4d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z1069 : W := mkw 0x992d680002646400 0x3325ad00004c8c80 0xc42f6000007ffe00 0x3885ec00000fffc0

def z1070 : W := mkw 0x00d09317158b8ad9 0x001a1262e2b1715b 0xfff0ff1f1ffffffe 0xfffe1fe3e3ffffff

def z1071 : W := mkw 0x0402006d241293c2 0x0080400da4825278 0x220000fc000001c5 0x8440001f80000038

def z1072 : W := mkw 0x6a9a07dad8000000 0x0d5340fb5b000000 0x021f07fffc000007 0xc043e0ffff800000

def z1073 : W := mkw 0x032004a122d1d168 0x80640094245a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1074 : W := mkw 0x99fdf800036c2400 0x133fbf00006d8480 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1075 : W := mkw 0x840100252676f7c2 0x30802004a4cedef8 0xe4000000007fffc0 0x3c800000000ffff8

def z1076 : W := mkw 0x0006284848000000 0x0000c50909000000 0x021f18fffc000005 0xc043e31fff800000

def z1077 : W := mkw 0xafba06fd6f5a93f2 0x55f740dfadeb527e 0x33c007ffff8001ff 0xc67800fffff0003f

def z1078 : W := mkw 0x5366fdcad8000000 0x0a6cdfb95b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1079 : W := mkw 0x5044b9035c818a49 0x0a0897206b903149 0x400098031c018e00 0x48001300638031c0

def z1080 : W := mkw 0x99fdf90203ed6c00 0x333fbf20407dad80 0xcfffff0303fffe06 0x79ffffe0607fffc0

def z1081 : W := mkw 0x1bfefdcac8000000 0x037fdfb959000000 0x0bfffffffc000007 0xc17fffffff800000

def z1082 : W := mkw 0x99fdf90203ed6c08 0x333fbf20407dad81 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1083 : W := mkw 0x00d0d317958b8ad9 0x001a1a62f2b1715b 0xffd0ff1fff8f8ffe 0xfffa1fe3fff1f1ff

def z1084 : W := mkw 0x989d3800012c2c00 0x3313a70000258580 0xc41f1800007ffe00 0x3883e300000fffc0

def z1085 : W := mkw 0x032005a3a2509168 0x806400b4744a122d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1086 : W := mkw 0x98ddb80001ad2c00 0x331bb7000035a580 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1087 : W := mkw 0x0044b9031481ae49 0x00089720629035c9 0x4000f8031c01fe00 0x48001f0063803fc0

def z1088 : W := mkw 0x8db90234037e01b0 0x51b72046806fc036 0xbfff071c03fe01fe 0xb7ffe0e3807fc03f

def z1089 : W := mkw 0xfbfdff92dbed6c00 0x3f7fbff25b7dad80 0xcdffff03fffffe02 0x79bfffe07fffffc0

def z1090 : W := mkw 0x0407286d6c36b7f2 0x4080e50dad86d6fe 0xfe3ff8fffc7ffffd 0xffc7ff1fff8fffff

def z1091 : W := mkw 0x00963a5858000000 0x0012c74b0b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z1092 : W := mkw 0x7bfeffdad8000028 0x8f7fdffb5b000005 0x1bfffffffc00003f 0xc37fffffff800007

def z1093 : W := mkw 0x8bb906b4037e01b0 0x117720d6806fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1094 : W := mkw 0x84010025277e93f2 0x50802004a4efd27e 0xb400000003fe01f8 0x36800000007fc03f

def z1095 : W := mkw 0x98ddb80003ed6c00 0x331bb700007dad80 0xcddf980003fffe00 0x39bbf300007fffc0

def z1096 : W := mkw 0xafbb46fc037e41b0 0x55f768df806fc836 0xbfff67fc03fe71ff 0xb7ffecff807fce3f

def z1097 : W := mkw 0xefbb06fc5b7e01b0 0x5df760df8b6fc036 0xbfff07fc1ffe01ff 0xb7ffe0ff83ffc03f

def z1098 : W := mkw 0x9c9f3a5c5d2e2e93 0x3393e74b8ba5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z1099 : W := mkw 0x10d5f80001ad6c00 0x221abf000035ad80 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1100 : W := mkw 0x03262cc848000000 0x0064c59909000000 0x0bfffffffc000007 0xc17fffffff800000

def z1101 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xffffffffffffffff 0xffffffffffffffff

def z1102 : W := mkw 0x7bfeffdadac14000 0x0f7fdffb5b582800 0x0bffffffff800007 0xc17ffffffff00000

def z1103 : W := mkw 0x7bfeffdadbc94839 0x8f7fdffb5b792907 0x1bffffffff80003f 0xc37ffffffff00007

def z1104 : W := mkw 0x024085a3a0919168 0x804810b47412322d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1105 : W := mkw 0x7bfeffdad8810809 0x0f7fdffb5b102101 0x0bfffffffc000007 0xc17fffffff800000

def z1106 : W := mkw 0xbf2f6ce86a747522 0x77e5ed9d0d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z1107 : W := mkw 0x04d1933735bfbfdb 0x009a3266e6b7f7fb 0xf5c0070003fffffa 0x3eb800e0007fffff

def z1108 : W := mkw 0x7bfeffdad8000019 0x0f7fdffb5b000003 0x1bfffffffc00003f 0xc37fffffff800007

def z1109 : W := mkw 0x0046a94a48000000 0x0008d52949000000 0x0bfffffffc000007 0xc17fffffff800000

def z1110 : W := mkw 0x0360c5a3b6d1d369 0x806c18b476da3a6d 0x7fe0e7e3fff1f1ff 0x6ffc1cfc7ffe3e3f

def z1111 : W := mkw 0x0401002527fffffb 0x80802004a4ffffff 0xf400000003fffff8 0x3e800000007fffff

def z1112 : W := mkw 0xafbb06fca37e11b0 0xd5f760df946fc236 0xbfff07fce3fe01ff 0xb7ffe0ff9c7fc03f

def z1113 : W := mkw 0xfbfeffdadbc96c00 0x3f7fdffb5b792d80 0x4bffffffff81fe07 0xc97ffffffff03fc0

def z1114 : W := mkw 0x032104a002740120 0x00642094004e8024 0xbfff07e003fe01ff 0x37ffe0fc007fc03f

def z1115 : W := mkw 0x5446f96ffc1293c2 0x0a88df2dff825278 0x2200f8fffc0001c5 0xc4401f1fff800038

def z1116 : W := mkw 0x00d09316150a0a91 0x001a1262c2a14152 0xbfd09f1f1f8e0ffe 0xf7fa13e3e3f1c1ff

def z1117 : W := mkw 0xfbfeffdadbc94830 0x7f7fdffb5b792906 0x1bffffffff80003f 0xc37ffffffff00007

def z1118 : W := mkw 0x7246ffdad8000000 0x0e48dffb5b000000 0x0a3ffffffc000007 0xc147ffffff800000

def z1119 : W := mkw 0x0407286d6c36b7c2 0x0080e50dad86d6f8 0xc03ff8fffc7ffe01 0xd807ff1fff8fffc0

def z1120 : W := mkw 0x0166e8484ac14000 0x002cdd0909582800 0x4ffff8fffff1f005 0xe9ffff1ffffe3e00

def z1121 : W := mkw 0x5044f903d8818048 0x0a089f207b103009 0x4000f803fc018000 0x48001f007f803000

def z1122 : W := mkw 0x03266cc8c8000000 0x0064cd9919000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z1123 : W := mkw 0x1044f90314818a49 0x02089f2062903149 0x4000f8031c018e00 0x48001f00638031c0

def z1124 : W := mkw 0x00952800012c2400 0x0012a50000258480 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1125 : W := mkw 0x032044a1a2d1d168 0x80640894345a3a2d 0x7fe067e0e3f1f1ff 0x2ffc0cfc1c7e3e3f

def z1126 : W := mkw 0xaf2f2ce84a742522 0x55e5e59d094e84a4 0x002f00e000700001 0x0005e01c000e0000

def z1127 : W := mkw 0x50d6fb5ad8000000 0x0a1adf6b5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1128 : W := mkw 0xafb906b5277eb7f2 0x55f720d6a4efd6fe 0xf5c0070003fffffa 0x3eb800e0007fffff

def z1129 : W := mkw 0xafbb06fc077e27b2 0x55f760df80efc4f6 0xbfff07fc03fe0fff 0xb7ffe0ff807fc1ff

def z1130 : W := mkw 0x0406286d6c1293c2 0x0080c50dad825278 0x2200f8fffc0001c5 0xc4401f1fff800038

def z1131 : W := mkw 0x00d0931311898848 0x001a126262313109 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1132 : W := mkw 0x040100252436b7f2 0x40802004a486d6fe 0xf4000000007ffff8 0x3e800000000fffff

def z1133 : W := mkw 0xafbb06fc237e35b2 0x55f760df846fc6b6 0xbfff07fc03fe71ff 0xb7ffe0ff807fce3f

def z1134 : W := mkw 0xd9fdf800cbed6c00 0x3b3fbf00197dad80 0xcdfff800e3fffe00 0x39bfff001c7fffc0

def z1135 : W := mkw 0x7bfeffdad8814800 0x2f7fdffb5b102900 0x0bfffffffc000007 0xc17fffffff800000

def z1136 : W := mkw 0x7bfeffdad9080811 0x0f7fdffb5b210102 0x0bfffffffc000007 0xc17fffffff800000

def z1137 : W := mkw 0x0360d5a3b2d1d969 0x806c1ab4765a3b2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1138 : W := mkw 0x99bd680003ed6c00 0x3337ad00007dad80 0xcdff600003fffe00 0x39bfec00007fffc0

def z1139 : W := mkw 0x0006284848000000 0x0000c50909000000 0xce3ff8fffc0f8e05 0xf9c7ff1fff81f1c0

def z1140 : W := mkw 0x99bd380003ed6c00 0x3337a700007dad80 0xcdff180003fffe00 0x39bfe300007fffc0

def z1141 : W := mkw 0x89b90000036c0000 0x11372000006d8000 0xbfff070003fe01fe 0x37ffe0e0007fc03f

def z1142 : W := mkw 0x19fdf80001ad2c00 0x033fbf000035a580 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1143 : W := mkw 0xabbe2ed84b480030 0x5577c5db09690006 0x1bffffffff80003f 0xc37ffffffff00007

def z1144 : W := mkw 0x00d09316118b0890 0x001a1262c2316112 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1145 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xc03ff800007ffe00 0x1807ff00000fffc0

def z1146 : W := mkw 0x00d09107058b8ac8 0x001a1220e0b17159 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1147 : W := mkw 0x0044b9035c81ae4b 0x000897206b9035c9 0x400098031c018e00 0x48001300638031c0

def z1148 : W := mkw 0x00d09214158b0a91 0x001a124282b16152 0xffd09f1c1f8f8ffe 0xbffa13e383f1f1ff

def z1149 : W := mkw 0x7bbe7ed8d8000000 0x0f77cfdb1b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z1150 : W := mkw 0xd9fdfb12dbed6c00 0x3b3fbf625b7dad80 0xcfffff1ffffffe06 0xf9ffffe3ffffffc0

def z1151 : W := mkw 0x62d6bfdad8000000 0x0c5ad7fb5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1152 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x4ffffffffc71f007 0xe9ffffffff8e3e00

def z1153 : W := mkw 0x6366efdad8000000 0x0c6cddfb5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1154 : W := mkw 0x00d09317358b9ad9 0x001a1262e6b1735b 0xffd0ff1fff8ffffe 0xfffa1fe3fff1ffff

def z1155 : W := mkw 0xaf2f6ce8ea747522 0xd5e5ed9d1d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z1156 : W := mkw 0x032004a022501120 0x00640094044a0224 0x3fe067e0e3f071ff 0x27fc0cfc1c7e0e3f

def z1157 : W := mkw 0x032044a1a250d160 0x80640894344a1a2c 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1158 : W := mkw 0x2bfeefdac8000000 0x057fddfb59000000 0x0bfffffffc000007 0xc17fffffff800000

def z1159 : W := mkw 0x0001000000242400 0x0000200000048480 0xcc3f0000007ffe00 0x3987e000000fffc0

def z1160 : W := mkw 0x6bbe2fdad8000000 0x0d77c5fb5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1161 : W := mkw 0x99fdf800012c2c00 0x333fbf0000258580 0xcdfff800007ffe00 0x39bfff00000fffc0

def z1162 : W := mkw 0x8dbb027c037e0190 0x11b7604f806fc032 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1163 : W := mkw 0x98d89317158b8ad9 0x331b1262e2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1164 : W := mkw 0x99fdfa1003ed6c00 0x333fbf42007dad80 0xcfffff1c03fffe06 0xb9ffffe3807fffc0

def z1165 : W := mkw 0x7bfeffdad8000000 0x0f7fdffb5b000000 0x003ff8fffc000001 0xc007ff1fff800000

def z1166 : W := mkw 0xafbb06f802740120 0x55f760df004e8024 0x3fff07fc03f001ff 0xa7ffe0ff807e003f

def z1167 : W := mkw 0x00d5bb1211ad2c19 0x001ab7624235a583 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1168 : W := mkw 0x99bd3800036c2c00 0x3337a700006d8580 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1169 : W := mkw 0x980d280003ed6c00 0x3301a500007dad80 0xc40f000003fffe00 0x3881e000007fffc0

def z1170 : W := mkw 0x040100252676f7e2 0x80802004a4cedefc 0xe4000000007fffc0 0x3c800000000ffff8

def z1171 : W := mkw 0xfbfeffdadbc90839 0x5f7fdffb5b792107 0x1bffffffff80003f 0xc37ffffffff00007

def z1172 : W := mkw 0x99fdf90213ed6c00 0x333fbf20427dad80 0xcdfff8031ffffe00 0x79bfff0063ffffc0

def z1173 : W := mkw 0x2bba06d848000000 0x057740db09000000 0x0bff07fffc000007 0xc17fe0ffff800000

def z1174 : W := mkw 0xfbfdff9293ed6c00 0x3f7fbff2527dad80 0xcfffffe3e3fffe07 0x79fffffc7c7fffc0

def z1175 : W := mkw 0xafbb06fc037e65b0 0x75f760df806fccb6 0xbfff07fc03fe71ff 0xb7ffe0ff807fce3f

def z1176 : W := mkw 0x0407286c48362580 0x0080e50d8906c4b0 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z1177 : W := mkw 0x99fdf80003ed6c19 0x333fbf00007dad83 0xddfff80003fffe38 0x3bbfff00007fffc7

def z1178 : W := mkw 0x7bfeffdada400000 0x0f7fdffb5b480000 0x0ffffffffff00007 0xe1fffffffffe0000

def z1179 : W := mkw 0xafbb06fc177e03b1 0x55f760df82efc076 0xbfff07fc1ffe01ff 0xb7ffe0ff83ffc03f

def z1180 : W := mkw 0x6402027d7c1293c2 0x0c80404faf825278 0x220000fffc0001c5 0xc440001fff800038

def z1181 : W := mkw 0x0360c58382c1c048 0x006c18b070583809 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1182 : W := mkw 0xfbfdff9293ed6c19 0x3f7fbff2527dad83 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1183 : W := mkw 0x19fcf80003c94800 0x033f9f0000792900 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1184 : W := mkw 0x00d09317b58b9ad9 0x801a1262f6b1735b 0xffd09f1fff8f8ffe 0xfffa13e3fff1f1ff

def z1185 : W := mkw 0x7bfeffdad9890819 0x0f7fdffb5b312103 0xdfffffffff8f8e3f 0xfbfffffffff1f1c7

def z1186 : W := mkw 0xaf2b04ec037e01b0 0x55e5609d806fc036 0xbfef07e003fe01ff 0x37fde0fc007fc03f

def z1187 : W := mkw 0x0165e80000242400 0x002cbd0000048480 0xcdfff800007ffe00 0x39bfff00000fffc0

def z1188 : W := mkw 0x6bfa97dad8000000 0x0d7f52fb5b000000 0x0bff9ffffc000007 0xc17ff3ffff800000

def z1189 : W := mkw 0xf89f3a5c5d2e2e91 0x3f13e74b8ba5c5d2 0x801f181c1c0e0e00 0x9003e3038381c1c0

def z1190 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xec20e000007fffc0 0x3d841c00000ffff8

def z1191 : W := mkw 0x00d09317148382c8 0x001a1262e2907059 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1192 : W := mkw 0x00900317150a82d9 0x00120062e2a1505b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1193 : W := mkw 0x8001002527fffff9 0xb0002004a4ffffff 0xf400000003fffff8 0x3e800000007fffff

def z1194 : W := mkw 0x872304ec037e01b0 0x50e4609d806fc036 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1195 : W := mkw 0x0401002524b7bfcb 0x00802004a496f7f9 0xe4000000007fffc0 0x3c800000000ffff8

def z1196 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x2a20e0fffc0001c5 0xc5441c1fff800038

def z1197 : W := mkw 0x00d5b80000242400 0x001ab70000048480 0xcdfff800007ffe00 0x39bfff00000fffc0

def z1198 : W := mkw 0x0040c123a091d148 0x8008182474123a29 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1199 : W := mkw 0x0407286868343502 0x0080e50d0d0686a0 0xce3ff8fffc7ffe05 0xf9c7ff1fff8fffc0

def z1200 : W := mkw 0x7bfeffdada404000 0x0f7fdffb5b480800 0x0bfffffffc707007 0xc17fffffff8e0e00

def z1201 : W := mkw 0x0365ed8280242400 0x006cbdb050048480 0xcfffffe3e07ffe07 0x79fffffc7c0fffc0

def z1202 : W := mkw 0x0360d5a3b2d1d168 0x806c1ab4765a3a2d 0x7fe0ffe3fff1f1ff 0x6ffc1ffc7ffe3e3f

def z1203 : W := mkw 0x060204ed6c1293e2 0x00c0409dad82527c 0x320007fffc0001ff 0xc64000ffff80003f

def z1204 : W := mkw 0x78debb5a58000000 0x0f1bd76b4b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1205 : W := mkw 0x9bfdfc8083ed6c20 0xb37fbf90107dad84 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1206 : W := mkw 0x8401002527ffbffb 0x50802004a4fff7ff 0xf400000003fffff8 0x3e800000007fffff

def z1207 : W := mkw 0x8b2904a002740120 0x11652094004e8024 0x3fef07e003f001ff 0x27fde0fc007e003f

def z1208 : W := mkw 0xabf8d79293c94839 0xd57f1af252792907 0x11c007000380003a 0x023800e000700007

def z1209 : W := mkw 0xafbb06fc077e03b0 0x55f760df80efc076 0xbfff1ffc1ffe0fff 0xb7ffe3ff83ffc1ff

def z1210 : W := mkw 0x0762c5efec1293c2 0x00ec58bdfd825278 0x2be0e7fffc0001c7 0xc57c1cffff800038

def z1211 : W := mkw 0x0402006d6c1293f2 0x4080400dad82527e 0x320000fffc0001fd 0xc640001fff80003f

def z1212 : W := mkw 0x84010025277eb7c2 0x10802004a4efd6f8 0xe400000003ffffc0 0x3c800000007ffff8

def z1213 : W := mkw 0x0045b80000a52c00 0x0008b7000014a580 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z1214 : W := mkw 0x04d2937f7d9b9bdb 0x009a526fefb3737b 0x33c007ffff8001ff 0xc67800fffff0003f

def z1215 : W := mkw 0x892d280002642400 0x1125a500004c8480 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z1216 : W := mkw 0x0402006d6c1293c2 0x0080400dad825278 0x2000001c1c0001c0 0x8400000383800038

def z1217 : W := mkw 0x0005280000242400 0x0000a50000048480 0xc42f6000007ffe00 0x3885ec00000fffc0

def z1218 : W := mkw 0x000728696834b540 0x0000e50d2d0696a8 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z1219 : W := mkw 0x0006286d6c1293c0 0x0000c50dad825278 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z1220 : W := mkw 0xbbfdfe9003ed6c00 0x377fbfd2007dad80 0xcdffff0003fffe02 0x39bfffe0007fffc0

def z1221 : W := mkw 0x8001000003ed6c00 0x30002000007dad80 0xcc3f000003fffe00 0x3987e000007fffc0

def z1222 : W := mkw 0x7bf8d79293c94839 0x8f7f1af252792907 0x11c007000380003a 0x023800e000700007

def z1223 : W := mkw 0x7bbe3fdad8000000 0x0f77c7fb5b000000 0x0bff1ffffc000007 0xc17fe3ffff800000

def z1224 : W := mkw 0x0403006d243693c0 0x0080600da486d278 0xee3ff8fffc7fffc5 0xfdc7ff1fff8ffff8

def z1225 : W := mkw 0xbbfdff9283ed6c38 0xf77fbff2507dad87 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1226 : W := mkw 0x09b80214010a0090 0x0137004280214012 0xbfff071c038e01fe 0xb7ffe0e38071c03f

def z1227 : W := mkw 0x00d08317058b82d8 0x001a1062e0b1705b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1228 : W := mkw 0x99fdf80003ed6c00 0x333fbf00007dad80 0xffffff0003fffffe 0x3fffffe0007fffff

def z1229 : W := mkw 0x5044f903dc81ee49 0x2a089f207b903dc9 0x4000f803fc01fe00 0x48001f007f803fc0

def z1230 : W := mkw 0x0046e94ac8000000 0x0008dd2959000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z1231 : W := mkw 0x040100252436b7c2 0x00802004a486d6f8 0xa0000000000e0fc0 0x140000000001c1f8

def z1232 : W := mkw 0x9f2f6ce8ea747522 0xb3e5ed9d1d4e8ea4 0x002f60e0e0707001 0x0005ec1c1c0e0e00

def z1233 : W := mkw 0x50d0d317958b8ad9 0x0a1a1a62f2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1234 : W := mkw 0x0125280002642400 0x0024a500004c8480 0xcdfff80003fffe00 0x39bfff00007fffc0

def z1235 : W := mkw 0x03f6ffdad8000000 0x007edffb5b000000 0x0bfffffffc000007 0xc17fffffff800000

def z1236 : W := mkw 0x2bfad7da90000000 0x057f5afb52000000 0x0bfffffffc000007 0xc17fffffff800000

def z1237 : W := mkw 0xac9b027c013e0190 0x5593604f8027c032 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1238 : W := mkw 0xac9b027c037e01b0 0x5593604f806fc036 0xbfdf071c03fe01fe 0xb7fbe0e3807fc03f

def z1239 : W := mkw 0x0401002526f7f7c2 0x00802004a4defef8 0xe400000003ffffc0 0x3c800000007ffff8

def z1240 : W := mkw 0xafbb06fc237e11b0 0x55f760df846fc236 0xbfff67fce3fe71ff 0xb7ffecff9c7fce3f

def z1241 : W := mkw 0x6bfac7dad8000000 0x0d7f58fb5b000000 0x0bffe7fffc000007 0xc17ffcffff800000

def z1242 : W := mkw 0x00000005040282c0 0x00000000a0805058 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1243 : W := mkw 0xafbb16fc137e09b1 0x55f762df826fc136 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1244 : W := mkw 0x1044b9031481ae49 0x22089720629035c9 0x400098031c018e00 0x48001300638031c0

def z1245 : W := mkw 0x00062b5a58000000 0x0000c56b4b000000 0x0a3ffffffc000007 0xc147ffffff800000

def z1246 : W := mkw 0x99fdfb1213ed6c00 0x333fbf62427dad80 0xcdffff0003fffe02 0x39bfffe0007fffc0

def z1247 : W := mkw 0x0402016f7c1293cb 0x0080402def825279 0x220000fffc0001c5 0xc440001fff800038

def z1248 : W := mkw 0x996de80003ed6c00 0x332dbd00007dad80 0xcdefe00003fffe00 0x39bdfc00007fffc0

def z1249 : W := mkw 0x7bfeffdad9080800 0x0f7fdffb5b210100 0x8bfffffffc0e0e07 0xd17fffffff81c1c0

def z1250 : W := mkw 0xfbf8d79293c94819 0x3f7f1af252792903 0x11c007000380003a 0x023800e000700007

def z1251 : W := mkw 0x00d0d317158bcad9 0x001a1a62e2b1795b 0xffd0ff1f1f8ffffe 0xfffa1fe3e3f1ffff

def z1252 : W := mkw 0x2b2a04e802500120 0x0565409d004a0024 0x3fef07e003f001ff 0x27fde0fc007e003f

def z1253 : W := mkw 0x260207ffec1293fa 0xc4c040fffd82527f 0x320007fffc0001ff 0xc64000ffff80003f

def z1254 : W := mkw 0x84010025253ebfc2 0x30802004a4a7d7f8 0xe4000000007fffc0 0x3c800000000ffff8

def z1255 : W := mkw 0x0402027d6c1293d2 0x0080404fad82527a 0x320007fffc0001ff 0xc64000ffff80003f

def z1256 : W := mkw 0x5045f902d8242400 0x0a08bf205b048480 0xcc3ff803fc7ffe00 0x7987ff007f8fffc0

def z1257 : W := mkw 0xbfbb46fc037e41b0 0x77f768df806fc836 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1258 : W := mkw 0x8fbb04ec037e01a0 0x11f7609d806fc034 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1259 : W := mkw 0xa8d89317158b8ad9 0x551b1262e2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1260 : W := mkw 0x10d0d317158bcad9 0x221a1a62e2b1795b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1261 : W := mkw 0x8005280002646400 0x3000a500004c8c80 0xcc3ff800007ffe00 0x3987ff00000fffc0

def z1262 : W := mkw 0x0360c5a3a0919148 0x006c18b474123229 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1263 : W := mkw 0x0046b94a58000000 0x0008d7294b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

def z1264 : W := mkw 0x0006284848002400 0x0000c50909000480 0x4a3ff8fffc01fe05 0xc947ff1fff803fc0

def z1265 : W := mkw 0x99fdfa1013ed6c00 0x333fbf42027dad80 0xcdfff81c1ffffe00 0xb9bfff0383ffffc0

def z1266 : W := mkw 0x1044f903a081d048 0x82089f2074103a09 0x4000f803e001f000 0x48001f007c003e00

def z1267 : W := mkw 0x0403006c00360180 0x0080600d8006c030 0xbfff07fc03fe01ff 0xb7ffe0ff807fc03f

def z1268 : W := mkw 0x04d1902525bfbfc2 0x009a3204a4b7f7f8 0xedd0980003ffffc0 0x3dba1300007ffff8

def z1269 : W := mkw 0x0000002120109140 0x0000000424021228 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1270 : W := mkw 0x7adebfdad8000000 0x0f5bd7fb5b000000 0x0bdf9ffffc000007 0xc17bf3ffff800000

def z1271 : W := mkw 0x5360d5a3b2d1d168 0x8a6c1ab4765a3a2d 0x7fe0e7e3e3f1f1ff 0x6ffc1cfc7c7e3e3f

def z1272 : W := mkw 0x5044e903e881d048 0x8a089d207d103a09 0x4000e003e001f000 0x48001c007c003e00

def z1273 : W := mkw 0x0002004848000000 0x0000400909000000 0x0a3f00fffc000005 0xc147e01fff800000

def z1274 : W := mkw 0xac9f2a5c492e2492 0x5593e54b8925c492 0x801f001c000e0000 0x9003e0038001c000

def z1275 : W := mkw 0x78d89317158b8ad9 0x0f1b1262e2b1715b 0xffd09f1f1f8f8ffe 0xfffa13e3e3f1f1ff

def z1276 : W := mkw 0xafbb06fc237e51b0 0xd5f760df846fca36 0xbfff07fc03fe71ff 0xb7ffe0ff807fce3f

def z1277 : W := mkw 0x0006284848000000 0x0000c50909000000 0x4e3ff8fffc71f005 0xe9c7ff1fff8e3e00

def z1278 : W := mkw 0xbbfdff9213ed6c39 0x777fbff2427dad87 0xddffff0003fffe3a 0x3bbfffe0007fffc7

def z1279 : W := mkw 0x5006384858000000 0x0a00c7090b000000 0x0a3ff8fffc000005 0xc147ff1fff800000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z8,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z10,z11,z1,z2,z3,z5,z6]),(0,[z12,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z6])],[(0,[z14,z1,z2,z3,z4,z5,z6]),(1,[z1,z15,z2,z3,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z17]),(0,[z1,z2,z18,z3,z19,z5,z6]),(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z21])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z1,z15,z2,z3,z23,z5,z6]),(0,[z24,z25,z1,z2,z3,z4,z6])],[(0,[z26,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z27,z2,z3,z4,z6]),(0,[z1,z2,z18,z3,z5,z6,z28])],[(0,[z1,z2,z29,z3,z8,z5,z6]),(1,[z1,z2,z3,z4,z30,z6]),(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z33,z3,z4,z5]),(0,[z34,z1,z2,z35,z3,z4,z6])],[(0,[z36,z2,z37,z3,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z5,z6]),(1,[z39,z1,z3,z4,z5,z6]),(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z3,z4,z5,z6]),(1,[z1,z42,z3,z4,z43,z6]),(0,[z1,z2,z18,z3,z44,z5,z6]),(0,[z1,z2,z18,z3,z45,z5,z6]),(0,[z1,z2,z3,z46,z4,z5,z6])],[(0,[z2,z47,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z48]),(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z51,z5,z6]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z53]),(0,[z25,z1,z2,z3,z54,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z55]),(0,[z1,z2,z3,z56,z4,z5,z6])],[(0,[z57,z1,z2,z3,z4,z5,z58]),(0,[z1,z16,z2,z3,z4,z5,z59])]],
   [[(0,[z1,z2,z3,z60,z61,z4,z6])],[(0,[z57,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z62,z4,z5,z6]),(0,[z7,z1,z2,z18,z3,z5,z6]),(1,[z63,z1,z2,z3,z4,z5]),(0,[z1,z2,z35,z64,z3,z4,z6]),(0,[z1,z2,z3,z65,z4,z5,z6])],[(0,[z1,z2,z3,z4,z66,z5,z6]),(0,[z1,z64,z3,z4,z5,z53,z6]),(0,[z1,z2,z3,z67,z4,z5,z6])],[(0,[z1,z2,z3,z68,z4,z5,z6]),(0,[z1,z2,z37,z18,z3,z5,z6]),(0,[z1,z69,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z70,z5,z6]),(0,[z2,z3,z4,z5,z59,z6,z17]),(0,[z25,z1,z2,z3,z71,z4,z6]),(0,[z1,z72,z2,z3,z4,z5,z6]),(0,[z73,z1,z2,z4,z5,z74,z6])],[(0,[z1,z2,z3,z75,z4,z5,z6]),(0,[z1,z2,z18,z3,z23,z5,z6]),(0,[z1,z76,z3,z4,z19,z5,z6]),(0,[z1,z2,z18,z33,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z77]),(0,[z25,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z61,z4,z6,z28])],[(0,[z1,z78,z2,z3,z4,z5,z6]),(0,[z25,z1,z36,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z79,z5,z6]),(0,[z80,z1,z2,z3,z4,z81,z6]),(0,[z1,z2,z3,z82,z4,z5,z6]),(0,[z1,z2,z83,z3,z4,z5,z6])],[(0,[z1,z42,z2,z3,z4,z84,z6]),(0,[z1,z2,z3,z85,z4,z5,z6]),(0,[z11,z1,z2,z18,z3,z5,z6]),(0,[z11,z1,z2,z3,z86,z5,z6]),(0,[z1,z2,z3,z4,z87,z5,z6])]],
   [[(0,[z1,z2,z18,z3,z5,z84,z6]),(0,[z1,z2,z18,z3,z3,z5,z6]),(0,[z1,z2,z18,z88,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z74,z6])],[(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z90,z1,z2,z3,z4,z5,z6]),(1,[z91,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z92,z4,z5,z6]),(0,[z1,z2,z3,z93,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z94]),(0,[z1,z2,z3,z4,z95,z5,z6])],[(0,[z91,z1,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z4,z5,z96,z6]),(0,[z25,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z35,z3,z97,z4,z6]),(0,[z1,z2,z3,z4,z98,z5,z6]),(0,[z1,z2,z3,z4,z99,z5,z6]),(0,[z1,z2,z3,z61,z4,z6,z100])],[(0,[z101,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z102,z3,z4,z5,z6]),(0,[z103,z1,z2,z4,z5,z6,z28])],[(1,[z1,z3,z104,z4,z5,z6]),(0,[z25,z91,z1,z2,z3,z4,z6]),(0,[z1,z2,z18,z3,z5,z59,z6]),(0,[z1,z2,z3,z4,z5,z105,z6]),(0,[z1,z2,z3,z4,z5,z6,z106]),(0,[z1,z2,z3,z4,z5,z107,z6]),(0,[z1,z16,z2,z35,z3,z4,z6]),(0,[z1,z16,z2,z3,z4,z98,z5]),(0,[z1,z2,z3,z4,z5,z108,z6]),(0,[z11,z1,z2,z35,z3,z4,z6]),(1,[z1,z2,z3,z54,z5,z109])],[(0,[z110,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z111,z6]),(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z113,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(1,[z1,z2,z3,z4,z98,z100])],[(0,[z115,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z116,z5,z6]),(0,[z1,z2,z18,z3,z5,z117,z6]),(0,[z1,z2,z3,z118,z4,z5,z6]),(0,[z1,z2,z18,z3,z43,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z120,z5,z6]),(0,[z1,z2,z3,z4,z121,z5,z6]),(1,[z1,z2,z3,z122,z5,z6])],[(1,[z1,z2,z3,z4,z123,z6]),(0,[z91,z1,z2,z3,z4,z5,z53]),(0,[z124,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z125,z4,z5])]],
   [[(0,[z57,z1,z36,z3,z4,z5,z6]),(0,[z91,z1,z2,z3,z4,z5,z59]),(0,[z1,z2,z3,z126,z4,z5,z6]),(1,[z1,z2,z3,z127,z5,z6])],[(0,[z11,z1,z2,z47,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z128,z6]),(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z25,z1,z42,z2,z3,z4,z6]),(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z131,z3,z4,z5,z6])],[(0,[z7,z1,z3,z8,z4,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z132]),(0,[z73,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z133,z5,z6,z134]),(0,[z1,z2,z3,z4,z5,z6,z135])],[(0,[z1,z136,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z137]),(0,[z1,z2,z35,z3,z61,z4,z6]),(0,[z1,z2,z3,z4,z138,z5,z6])],[(0,[z24,z1,z2,z3,z4,z5,z6]),(0,[z1,z139,z2,z3,z4,z140,z6]),(0,[z25,z1,z2,z141,z3,z4,z6])],[(0,[z1,z2,z3,z142,z4,z5,z6]),(0,[z112,z1,z143,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z144,z5,z6]),(0,[z1,z2,z3,z145,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z5,z6])],[(0,[z147,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z148,z5,z6]),(0,[z1,z2,z3,z4,z5,z149,z6]),(0,[z1,z2,z3,z150,z4,z5,z6]),(1,[z1,z2,z3,z151,z4,z6]),(0,[z1,z2,z3,z4,z152,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z153]),(0,[z1,z2,z3,z54,z4,z5,z109]),(0,[z1,z2,z3,z4,z154,z5,z6])],[(0,[z1,z2,z3,z155,z8,z4,z6]),(0,[z1,z76,z2,z35,z3,z4,z6]),(0,[z1,z2,z156,z35,z3,z4,z6]),(0,[z1,z2,z3,z157,z4,z5,z6]),(0,[z1,z2,z3,z158,z4,z6,z28])]],
   [[(0,[z7,z1,z139,z3,z4,z5,z6]),(0,[z7,z1,z16,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z88,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z159]),(0,[z160,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z161,z5,z6])],[(0,[z1,z162,z2,z3,z4,z5,z6]),(0,[z1,z3,z104,z23,z4,z5,z6]),(0,[z1,z27,z2,z35,z3,z4,z6])],[(0,[z1,z16,z36,z3,z4,z5,z6]),(0,[z1,z2,z3,z45,z4,z113,z6])],[(0,[z25,z57,z1,z2,z3,z4,z6]),(0,[z1,z42,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z97,z4,z5,z6])],[(0,[z91,z1,z2,z3,z4,z98,z5]),(0,[z1,z2,z3,z163,z4,z5,z6]),(0,[z1,z2,z3,z125,z4,z5,z6]),(1,[z1,z2,z3,z4,z164,z5])],[(0,[z11,z1,z2,z37,z3,z5,z6]),(0,[z1,z2,z165,z3,z4,z5,z6]),(0,[z7,z11,z1,z2,z3,z5,z6])],[(0,[z14,z91,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z6,z109])]],
   [[(0,[z1,z2,z3,z4,z5,z81,z6]),(0,[z32,z166,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z167,z5,z6]),(0,[z1,z2,z35,z4,z133,z5,z6]),(1,[z1,z2,z3,z168,z86,z5])],[(0,[z11,z1,z2,z3,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z169]),(0,[z1,z2,z3,z4,z5,z6,z170]),(0,[z11,z171,z1,z2,z3,z5,z6]),(0,[z1,z172,z2,z3,z4,z5,z6])],[(0,[z1,z36,z2,z18,z3,z5,z6]),(0,[z14,z1,z2,z18,z3,z5,z6]),(0,[z112,z1,z2,z3,z60,z4,z5]),(0,[z1,z16,z2,z3,z168,z4,z5]),(1,[z32,z1,z3,z4,z5,z53])],[(0,[z1,z173,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z174,z4,z6]),(0,[z91,z1,z2,z3,z4,z5,z132]),(0,[z1,z175,z2,z3,z8,z4,z6]),(0,[z176,z11,z1,z2,z3,z5,z6]),(0,[z11,z1,z2,z3,z5,z6,z28]),(0,[z1,z2,z3,z4,z177,z5,z6]),(0,[z1,z2,z35,z3,z4,z178,z6]),(0,[z1,z2,z3,z179,z4,z5,z6])],[(0,[z180,z1,z2,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z182,z4,z5,z6]),(1,[z1,z2,z3,z155,z4,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z2,z3,z4,z164,z5,z84]),(0,[z1,z2,z35,z3,z4,z43,z6])],[(0,[z25,z1,z2,z3,z8,z4,z6]),(0,[z101,z1,z2,z3,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z184,z6]),(0,[z11,z1,z2,z3,z45,z5,z6])],[(0,[z25,z1,z2,z3,z4,z6,z94])],[(0,[z1,z185,z2,z3,z4,z5,z6]),(0,[z1,z36,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z186,z6]),(0,[z1,z2,z3,z4,z187,z5,z6]),(0,[z1,z188,z2,z3,z4,z5,z6]),(0,[z189,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z61,z4,z5,z6])]],
   [[(0,[z80,z2,z3,z4,z148,z5,z6]),(0,[z1,z2,z3,z190,z4,z148,z5]),(1,[z2,z3,z191,z4,z5,z6]),(0,[z101,z11,z1,z2,z3,z5,z6]),(1,[z1,z27,z3,z4,z84,z6]),(0,[z11,z1,z2,z3,z5,z6,z100]),(0,[z1,z2,z192,z18,z3,z5,z6]),(1,[z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z193,z4,z5,z6]),(0,[z1,z2,z35,z3,z194,z4,z6]),(0,[z73,z1,z2,z33,z4,z5,z6])],[(0,[z195,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z196,z5,z6]),(0,[z197,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z140,z6]),(0,[z1,z2,z3,z4,z5,z6,z198])],[(0,[z199,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z200,z5,z6]),(0,[z1,z2,z33,z3,z4,z5,z6]),(0,[z201,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z202,z5,z6]),(0,[z1,z2,z3,z4,z98,z6,z28])],[(0,[z203,z1,z2,z3,z4,z5,z6]),(0,[z110,z1,z2,z23,z4,z5,z6]),(0,[z11,z1,z2,z3,z23,z5,z6]),(0,[z110,z1,z2,z18,z3,z5,z6]),(0,[z2,z47,z3,z4,z5,z59,z6]),(0,[z1,z2,z35,z3,z4,z6,z17]),(0,[z1,z76,z2,z3,z19,z5,z6]),(0,[z11,z1,z2,z33,z3,z5,z6]),(0,[z25,z1,z2,z35,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z113,z6]),(0,[z1,z2,z4,z133,z5,z178,z6]),(0,[z73,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z204,z4,z5,z6])],[(0,[z1,z2,z205,z3,z4,z5,z6]),(0,[z112,z1,z2,z3,z54,z4,z5]),(0,[z1,z139,z2,z3,z4,z5,z6]),(1,[z11,z1,z2,z18,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z206]),(0,[z1,z2,z192,z35,z3,z4,z6]),(0,[z207,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z208,z5,z6]),(0,[z1,z2,z209,z3,z4,z5,z6]),(0,[z25,z1,z76,z2,z3,z4,z6]),(0,[z1,z2,z3,z210,z4,z5,z6]),(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z88,z4,z5,z6]),(0,[z1,z2,z3,z212,z4,z5,z6]),(0,[z1,z2,z213,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z214,z6]),(0,[z215,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z216,z18,z3,z5,z6])]],
   [[(0,[z1,z2,z217,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z84,z6]),(0,[z1,z16,z2,z33,z3,z4,z5]),(0,[z11,z1,z2,z3,z3,z5,z6]),(0,[z1,z2,z3,z4,z218,z5,z6])],[(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z110,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z18,z3,z148,z5,z6]),(0,[z1,z2,z3,z4,z5,z220,z6]),(0,[z24,z1,z2,z3,z174,z5,z6]),(0,[z1,z2,z3,z4,z5,z221,z6]),(0,[z1,z2,z222,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z223,z5,z117]),(0,[z224,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z225]),(0,[z89,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z127,z4,z5,z6])],[(0,[z91,z1,z2,z3,z168,z4,z5]),(0,[z1,z2,z226,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z6,z159]),(0,[z1,z227,z2,z3,z4,z5,z6])],[(0,[z11,z1,z2,z3,z5,z59,z6]),(0,[z1,z2,z3,z4,z113,z84,z6]),(0,[z228,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z229,z3,z4,z5,z6]),(0,[z1,z230,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z231,z6]),(0,[z1,z2,z3,z4,z5,z232,z6]),(0,[z1,z2,z3,z4,z233,z5,z6]),(0,[z234,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z235,z4,z5,z6]),(1,[z1,z2,z3,z4,z6,z236]),(1,[z1,z2,z3,z158,z6,z28])],[(0,[z11,z1,z2,z3,z5,z117,z6]),(0,[z1,z2,z3,z191,z4,z5,z6]),(0,[z1,z2,z3,z237,z4,z5,z6]),(0,[z11,z1,z2,z3,z43,z5,z6]),(0,[z11,z32,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z238]),(0,[z11,z1,z2,z3,z120,z5,z6]),(0,[z1,z2,z3,z239,z4,z120,z6]),(0,[z240,z25,z1,z2,z3,z4,z6]),(0,[z25,z1,z2,z3,z60,z4,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(0,[z242,z1,z2,z3,z4,z5,z6])],[(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z244,z4,z5,z6]),(0,[z11,z1,z2,z4,z120,z5,z6]),(0,[z1,z2,z3,z4,z245,z5,z6]),(0,[z246,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z25,z1,z2,z88,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z247])],[(0,[z1,z248,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z47,z3,z4,z6]),(0,[z1,z2,z18,z3,z168,z5,z6]),(1,[z1,z2,z3,z4,z249,z6]),(0,[z25,z1,z2,z3,z4,z86,z6])],[(0,[z1,z2,z3,z4,z5,z58,z6]),(0,[z1,z2,z3,z4,z113,z117,z6]),(0,[z1,z2,z3,z4,z5,z250,z6]),(0,[z1,z2,z35,z3,z4,z120,z6]),(0,[z1,z2,z3,z4,z5,z6,z251]),(0,[z1,z2,z3,z252,z4,z5,z6])],[(1,[z57,z36,z3,z4,z5,z6]),(0,[z1,z2,z3,z253,z4,z5,z6]),(0,[z32,z254,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z255,z6])],[(0,[z1,z2,z3,z4,z5,z256,z6]),(0,[z11,z1,z139,z2,z3,z5,z6]),(1,[z1,z16,z3,z4,z5,z132]),(0,[z11,z1,z16,z2,z3,z5,z6]),(0,[z257,z11,z1,z2,z3,z5,z6]),(0,[z1,z258,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z148,z5,z6,z28]),(0,[z24,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z4,z259,z5,z6]),(0,[z1,z2,z3,z260,z4,z5,z6]),(0,[z1,z2,z3,z54,z4,z86,z5])],[(0,[z7,z1,z2,z64,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z261,z6]),(1,[z166,z2,z3,z4,z5,z6])],[(0,[z14,z11,z1,z2,z3,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z29,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z263,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z264,z5,z6]),(0,[z11,z265,z1,z2,z3,z5,z6]),(0,[z266,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z88,z5,z6]),(0,[z1,z2,z3,z4,z133,z5,z6]),(1,[z1,z2,z3,z60,z61,z4])],[(1,[z14,z2,z23,z4,z5,z6]),(0,[z91,z1,z2,z33,z3,z4,z5]),(0,[z1,z2,z3,z4,z267,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z268])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z269,z4,z5,z6]),(0,[z25,z1,z2,z3,z174,z4,z6]),(0,[z25,z1,z2,z3,z4,z178,z6]),(0,[z1,z2,z3,z127,z5,z178,z6]),(0,[z1,z2,z3,z4,z113,z98,z6])],[(0,[z1,z2,z3,z4,z5,z6,z270]),(0,[z1,z271,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z43,z6]),(1,[z1,z2,z3,z4,z6,z272]),(0,[z1,z2,z3,z273,z4,z5,z6])],[(0,[z265,z1,z2,z3,z4,z117,z6]),(0,[z32,z1,z2,z3,z54,z4,z5])],[(0,[z1,z2,z3,z19,z5,z6,z28]),(0,[z1,z42,z2,z18,z3,z5,z6]),(0,[z1,z2,z35,z3,z4,z6,z132])],[(0,[z1,z2,z3,z45,z148,z5,z6]),(0,[z274,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z71,z4,z5,z6])],[(0,[z275,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z276,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z6,z109])]],
   [[(0,[z277,z1,z2,z3,z4,z5,z6]),(0,[z25,z110,z1,z2,z3,z4,z6])],[(0,[z1,z2,z278,z3,z4,z5,z6]),(0,[z7,z1,z2,z35,z3,z4,z6]),(0,[z279,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z74,z6]),(0,[z1,z2,z3,z4,z113,z5,z6])],[(0,[z280,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z104,z4,z5,z6]),(1,[z1,z143,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z281,z5,z6]),(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z25,z11,z1,z2,z4,z5,z6]),(0,[z25,z284,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z285,z4,z5,z6])],[(0,[z1,z2,z37,z35,z3,z4,z6]),(0,[z25,z1,z2,z3,z4,z6,z17]),(0,[z286,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z287,z3,z4,z5,z6]),(0,[z288,z25,z1,z2,z3,z4,z6]),(0,[z1,z166,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z54,z5,z6]),(0,[z1,z2,z3,z289,z4,z5,z6]),(0,[z1,z2,z3,z290,z4,z5,z6])],[(0,[z57,z1,z2,z3,z4,z5,z6]),(0,[z291,z1,z2,z3,z4,z5,z6]),(0,[z292,z1,z2,z3,z4,z5,z6]),(1,[z7,z1,z8,z4,z5,z6]),(0,[z1,z139,z2,z3,z233,z5,z6]),(0,[z1,z2,z35,z3,z45,z4,z6]),(0,[z1,z2,z3,z4,z5,z293,z6])],[(0,[z1,z2,z3,z294,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z19,z6]),(0,[z25,z1,z2,z18,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z295,z6]),(1,[z101,z1,z3,z71,z5,z6]),(0,[z296,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z297,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z298])]],
   [[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z299,z5,z6]),(1,[z1,z2,z3,z4,z5,z300]),(0,[z1,z2,z3,z4,z301,z5,z6]),(0,[z1,z2,z3,z302,z4,z5,z6]),(0,[z240,z1,z2,z3,z4,z5,z6]),(0,[z303,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z304,z4,z5,z6])],[(0,[z1,z2,z18,z3,z71,z5,z6]),(0,[z1,z2,z3,z305,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z306]),(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z33,z3,z4,z5,z74]),(0,[z1,z2,z3,z308,z4,z5,z6])],[(0,[z265,z1,z2,z3,z4,z5,z6]),(0,[z101,z1,z2,z35,z3,z4,z6]),(0,[z1,z27,z2,z3,z4,z43,z6]),(0,[z1,z2,z3,z4,z309,z5,z6]),(0,[z310,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z311,z3,z4,z5,z6])],[(0,[z1,z2,z35,z3,z23,z4,z6]),(1,[z1,z312,z2,z3,z4,z6]),(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z1,z143,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z314,z4,z5,z6]),(0,[z1,z2,z3,z315,z4,z5,z6]),(0,[z119,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z316,z3,z4,z5,z6]),(0,[z1,z317,z2,z35,z3,z4,z6]),(0,[z1,z2,z35,z33,z3,z4,z6]),(0,[z318,z2,z3,z4,z5,z6,z159]),(0,[z73,z1,z2,z3,z4,z5,z74]),(0,[z319,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z320]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z322]),(0,[z1,z2,z3,z4,z5,z6,z323]),(0,[z1,z2,z3,z4,z164,z5,z6]),(0,[z1,z2,z3,z4,z324,z5,z6]),(0,[z1,z2,z325,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z326])],[(1,[z1,z2,z3,z196,z5,z6]),(0,[z1,z2,z3,z4,z327,z5,z6]),(0,[z1,z139,z2,z18,z3,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z14,z2,z3,z4,z5,z59,z6]),(0,[z1,z2,z3,z4,z5,z6,z329])]],
   [[(0,[z2,z37,z3,z4,z5,z59,z6]),(0,[z25,z1,z2,z47,z3,z4,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z3,z4,z6]),(0,[z1,z2,z35,z3,z4,z331,z6]),(0,[z1,z2,z35,z3,z4,z6,z28])],[(0,[z1,z2,z3,z4,z223,z5,z6]),(0,[z1,z76,z2,z3,z4,z214,z6]),(0,[z1,z2,z3,z332,z4,z5,z6]),(1,[z254,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z120,z6]),(0,[z333,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z334,z5,z6]),(0,[z1,z2,z3,z168,z4,z5,z6]),(1,[z1,z2,z3,z335,z5,z6])],[(1,[z1,z2,z3,z336,z5,z6]),(0,[z1,z2,z35,z3,z4,z148,z6]),(0,[z24,z11,z1,z2,z3,z5,z6]),(1,[z265,z2,z3,z4,z117,z6]),(0,[z73,z91,z1,z2,z3,z4,z5])],[(1,[z195,z37,z3,z4,z5,z6]),(0,[z57,z1,z2,z3,z4,z5,z300]),(0,[z1,z2,z337,z3,z4,z5,z6]),(0,[z14,z110,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z338,z6]),(0,[z1,z2,z3,z4,z339,z5,z6]),(0,[z1,z2,z18,z3,z133,z5,z6]),(0,[z1,z2,z3,z340,z4,z5,z6])],[(0,[z39,z1,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z341,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z342]),(0,[z1,z343,z2,z3,z4,z5,z6])],[(0,[z1,z64,z3,z8,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z53,z6]),(0,[z228,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z344,z6]),(0,[z1,z2,z35,z3,z4,z6,z100]),(0,[z1,z2,z3,z345,z133,z5,z6]),(0,[z1,z2,z3,z346,z4,z5,z6])],[(0,[z1,z2,z347,z3,z4,z5,z6])],[(0,[z14,z36,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z70,z5,z117,z6]),(0,[z1,z2,z3,z348,z4,z5,z6]),(1,[z1,z2,z3,z45,z113,z6])]],
   [[(1,[z1,z2,z3,z294,z4,z5]),(0,[z1,z2,z349,z3,z4,z5,z6]),(0,[z1,z76,z2,z3,z4,z30,z6]),(0,[z11,z1,z2,z3,z350,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z351]),(0,[z1,z2,z3,z60,z4,z98,z6])],[(0,[z1,z2,z3,z4,z352,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z354]),(0,[z1,z2,z3,z355,z4,z5,z6]),(0,[z356,z2,z3,z8,z4,z5,z6]),(0,[z11,z1,z2,z3,z168,z5,z6]),(0,[z1,z2,z18,z3,z357,z5,z6]),(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z358,z6]),(0,[z1,z2,z359,z3,z4,z5,z6]),(0,[z1,z2,z360,z3,z4,z5,z6])],[(0,[z25,z195,z1,z2,z3,z4,z6]),(0,[z361,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z233,z5,z6]),(0,[z1,z2,z3,z4,z362,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z363]),(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z148,z5,z6]),(0,[z25,z1,z2,z64,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z365])],[(0,[z1,z2,z3,z4,z5,z366,z6]),(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z6,z132]),(0,[z11,z1,z2,z3,z5,z368,z6]),(0,[z1,z2,z18,z3,z113,z5,z6]),(0,[z1,z2,z3,z4,z5,z369,z6])],[(0,[z14,z1,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z370,z5,z6]),(0,[z1,z2,z35,z3,z4,z84,z6]),(0,[z1,z2,z3,z4,z371,z5,z6]),(0,[z1,z258,z2,z18,z3,z5,z6]),(0,[z372,z1,z2,z3,z4,z5,z6])],[(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z288,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z45,z71,z5,z6]),(0,[z1,z2,z3,z45,z4,z6,z28])],[(0,[z374,z1,z2,z3,z4,z5,z6]),(0,[z25,z80,z1,z2,z3,z4,z6]),(0,[z32,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z60,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z375,z4,z5,z6]),(0,[z1,z2,z3,z376,z4,z5,z6]),(0,[z1,z2,z3,z377,z4,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z98,z5,z6]),(0,[z1,z2,z35,z3,z88,z4,z6]),(0,[z1,z2,z3,z4,z5,z178,z6])],[(0,[z296,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z379]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z1,z15,z2,z3,z4,z5,z6]),(0,[z91,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z381,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z382]),(0,[z1,z2,z3,z86,z5,z6,z28])],[(0,[z14,z1,z2,z35,z3,z4,z6]),(0,[z383,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z54,z5,z6,z28])],[(0,[z1,z2,z35,z3,z4,z117,z6]),(0,[z25,z11,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z384,z5,z6]),(0,[z1,z2,z4,z5,z74,z6,z159])],[(0,[z14,z2,z3,z23,z4,z5,z6]),(1,[z25,z11,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z385,z5,z6]),(0,[z386,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z54,z45,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6])],[(0,[z1,z388,z2,z3,z4,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6])],[(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z7,z57,z1,z3,z4,z5,z6]),(1,[z1,z139,z64,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z391]),(1,[z1,z2,z3,z345,z5,z6]),(1,[z1,z2,z4,z5,z6,z392])],[(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z394,z3,z23,z4,z6]),(0,[z1,z2,z3,z395,z4,z5,z6]),(0,[z1,z2,z3,z174,z5,z6,z28]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z254,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z236]),(0,[z1,z3,z4,z5,z398,z6,z159]),(1,[z1,z2,z3,z305,z4,z6])]],
   [[(1,[z1,z2,z399,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z400,z6]),(0,[z1,z2,z401,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z17]),(0,[z11,z1,z2,z3,z5,z74,z6]),(0,[z1,z402,z2,z3,z4,z5,z6])],[(0,[z25,z112,z1,z2,z3,z4,z6]),(0,[z403,z1,z2,z3,z4,z5,z6]),(0,[z73,z11,z1,z2,z3,z5,z6]),(0,[z11,z1,z2,z18,z4,z5,z6]),(0,[z1,z2,z33,z3,z4,z5,z159])],[(0,[z1,z2,z3,z404,z4,z5,z6]),(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z8,z5,z6]),(0,[z1,z2,z405,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z98,z6]),(0,[z1,z2,z3,z5,z74,z6,z406]),(0,[z1,z2,z3,z407,z4,z5,z6])],[(0,[z1,z2,z3,z408,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z409]),(0,[z1,z2,z3,z4,z410,z5,z6]),(0,[z11,z1,z2,z3,z54,z5,z6]),(0,[z73,z1,z2,z3,z4,z5,z159])],[(0,[z14,z195,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z411,z4,z5,z6]),(1,[z112,z2,z3,z4,z5,z59]),(0,[z1,z2,z287,z18,z3,z5,z6]),(0,[z412,z25,z1,z2,z3,z4,z6]),(0,[z25,z1,z2,z3,z61,z4,z6]),(0,[z1,z2,z3,z345,z4,z5,z6])],[(0,[z195,z2,z47,z3,z4,z5,z6]),(0,[z112,z91,z2,z3,z4,z5,z6]),(0,[z1,z2,z413,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z414,z5,z6]),(0,[z1,z2,z3,z239,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z415]),(0,[z1,z27,z42,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z416,z4,z5,z6]),(0,[z1,z16,z2,z3,z54,z4,z5]),(0,[z1,z2,z88,z4,z120,z5,z6]),(1,[z1,z2,z3,z4,z417,z6]),(0,[z1,z2,z3,z4,z5,z6,z418]),(0,[z1,z2,z3,z60,z61,z4,z5])],[(0,[z1,z2,z3,z419,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z148,z6]),(0,[z1,z2,z3,z4,z5,z420,z6]),(0,[z112,z1,z2,z18,z3,z5,z6]),(0,[z11,z1,z2,z3,z71,z5,z6]),(0,[z1,z2,z3,z4,z84,z6,z28]),(0,[z240,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z45,z113,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z421])],[(0,[z1,z2,z35,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6])],[(0,[z7,z25,z1,z2,z3,z4,z6]),(1,[z1,z2,z18,z88,z5,z6])],[(0,[z11,z1,z36,z2,z3,z5,z6]),(0,[z265,z1,z2,z18,z3,z5,z6]),(0,[z32,z1,z2,z3,z60,z4,z5]),(0,[z25,z1,z2,z3,z4,z53,z6]),(0,[z25,z1,z2,z3,z4,z6,z100]),(0,[z1,z2,z35,z3,z4,z6,z109])],[(0,[z36,z2,z47,z3,z4,z5,z6]),(0,[z73,z112,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z25,z32,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z424,z6]),(1,[z1,z2,z3,z239,z4,z6]),(0,[z1,z2,z3,z4,z425,z5,z6])],[(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z427,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z428,z4,z5,z6]),(0,[z91,z1,z2,z3,z60,z4,z5]),(0,[z112,z1,z2,z35,z3,z4,z6]),(0,[z25,z1,z2,z3,z4,z358,z6]),(0,[z1,z2,z3,z158,z5,z6,z28]),(0,[z1,z2,z3,z60,z335,z5,z6])],[(0,[z429,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z430,z6]),(0,[z1,z431,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z381,z5,z6]),(0,[z25,z25,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z158,z45,z5,z6]),(0,[z1,z2,z3,z432,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z3,z4,z86,z5,z6])],[(0,[z434,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z435]),(0,[z1,z2,z3,z4,z117,z6,z28]),(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z437,z4,z5,z6]),(0,[z1,z438,z2,z3,z4,z5,z6]),(0,[z1,z439,z2,z3,z4,z5,z6])],[(0,[z195,z1,z64,z3,z4,z5,z6]),(0,[z1,z2,z440,z3,z4,z5,z6]),(0,[z25,z1,z139,z2,z3,z4,z6]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z25,z1,z16,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z442,z6]),(0,[z11,z1,z2,z3,z133,z5,z6]),(0,[z1,z2,z18,z3,z5,z178,z6]),(0,[z25,z1,z2,z3,z193,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z392]),(0,[z1,z2,z3,z4,z5,z443,z6])],[(0,[z444,z1,z2,z3,z4,z5,z6]),(0,[z1,z445,z2,z3,z4,z5,z6]),(0,[z1,z2,z446,z3,z4,z5,z6]),(0,[z1,z76,z2,z3,z71,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z11,z1,z2,z4,z133,z5,z6]),(0,[z1,z2,z18,z3,z60,z5,z6]),(0,[z448,z1,z2,z3,z4,z5,z6])],[(0,[z449,z1,z2,z3,z4,z5,z6]),(0,[z450,z1,z2,z3,z23,z4,z5]),(0,[z24,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z451,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z452]),(0,[z1,z2,z3,z4,z5,z453,z6]),(0,[z1,z2,z3,z454,z4,z5,z6]),(0,[z1,z2,z3,z4,z455,z5,z6])],[(0,[z456,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z113,z70,z6]),(1,[z1,z2,z33,z4,z5,z159]),(0,[z1,z2,z3,z4,z457,z5,z6])],[(0,[z1,z2,z3,z4,z5,z458,z6]),(0,[z1,z2,z3,z4,z5,z6,z459]),(0,[z1,z2,z3,z460,z4,z5,z6]),(0,[z1,z139,z64,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z461,z5,z6]),(0,[z1,z2,z3,z4,z5,z462,z6]),(0,[z463,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z88,z4,z6]),(0,[z1,z2,z3,z4,z464,z5,z6])]],
   [[(1,[z11,z1,z2,z3,z5,z6]),(1,[z1,z2,z18,z35,z3,z6]),(0,[z1,z2,z18,z3,z158,z5,z6]),(0,[z465,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z45,z4,z5,z6])],[(0,[z91,z1,z2,z3,z54,z4,z5]),(0,[z1,z2,z3,z466,z4,z5,z6]),(0,[z32,z1,z3,z4,z5,z53,z6]),(0,[z1,z2,z35,z3,z168,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z406]),(0,[z1,z2,z3,z158,z4,z113,z6]),(0,[z1,z2,z3,z467,z4,z5,z6])],[(0,[z468,z1,z2,z3,z4,z5,z6]),(0,[z91,z2,z3,z4,z5,z6,z17]),(0,[z101,z1,z76,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z132]),(0,[z25,z1,z469,z2,z3,z4,z6]),(0,[z1,z2,z4,z5,z6,z392,z28]),(0,[z1,z470,z2,z3,z4,z5,z6])],[(0,[z34,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z155,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z152,z6])],[(0,[z471,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z6,z17]),(0,[z11,z1,z2,z3,z113,z5,z6]),(0,[z1,z472,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z473,z4,z5,z6])],[(0,[z110,z1,z2,z3,z4,z123,z6]),(0,[z1,z2,z3,z190,z4,z5,z6]),(0,[z288,z265,z2,z3,z4,z5,z6]),(0,[z1,z474,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z475]),(0,[z1,z42,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z151,z4,z120,z6]),(0,[z1,z2,z3,z476,z4,z5,z6]),(0,[z1,z2,z3,z168,z4,z5,z109]),(0,[z1,z2,z3,z86,z5,z6,z109])],[(0,[z477,z1,z2,z3,z4,z5,z6]),(1,[z11,z1,z2,z120,z5,z6]),(0,[z1,z2,z3,z478,z4,z5,z6]),(0,[z1,z2,z3,z54,z5,z6,z109])],[(0,[z479,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z480,z4,z5,z6]),(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z412,z1,z2,z3,z4,z5,z6]),(0,[z1,z42,z3,z4,z43,z5,z6]),(0,[z1,z2,z3,z168,z4,z417,z6]),(0,[z482,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z483,z6]),(1,[z24,z2,z3,z174,z5,z6]),(0,[z1,z2,z18,z3,z174,z5,z6]),(1,[z1,z2,z3,z484,z5,z6]),(0,[z265,z1,z2,z3,z4,z70,z6]),(1,[z288,z2,z3,z4,z70,z6]),(0,[z1,z139,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z485,z4,z5,z6]),(0,[z32,z1,z2,z18,z3,z5,z6]),(0,[z11,z1,z2,z3,z98,z5,z6]),(0,[z486,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z487,z4,z5,z6]),(1,[z1,z2,z3,z460,z5,z6]),(0,[z488,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z489,z6]),(0,[z1,z2,z3,z490,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z491])],[(0,[z11,z57,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z4,z493,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z494]),(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z296,z1,z2,z18,z3,z5,z6]),(0,[z1,z496,z3,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z497,z5,z6])],[(0,[z498,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z499,z3,z4,z5,z6])],[(0,[z1,z2,z3,z500,z4,z5,z6]),(0,[z2,z3,z191,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z140,z5,z6]),(0,[z1,z27,z2,z3,z4,z84,z6]),(0,[z1,z2,z3,z501,z4,z5,z6])],[(0,[z195,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z394,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z6,z135])],[],[(0,[z14,z1,z2,z47,z4,z5,z6]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z1,z503,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z504,z4,z5,z6]),(0,[z1,z2,z505,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z4,z19,z5]),(0,[z1,z2,z3,z4,z506,z5,z6]),(0,[z1,z2,z3,z507,z4,z5,z6]),(0,[z1,z2,z3,z4,z508,z5,z6]),(0,[z307,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z397,z18,z3,z5,z6]),(0,[z73,z1,z2,z18,z3,z5,z6]),(0,[z10,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z61,z4,z98,z5])],[(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z510,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z511,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(0,[z1,z2,z513,z3,z4,z5,z6])],[(0,[z195,z1,z2,z35,z3,z4,z6]),(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z288,z1,z2,z3,z4,z117,z6]),(0,[z1,z2,z3,z4,z514,z5,z6]),(1,[z25,z1,z2,z18,z3,z6]),(0,[z25,z1,z515,z2,z3,z4,z6]),(0,[z1,z2,z35,z3,z4,z6,z516])],[(0,[z11,z1,z2,z3,z8,z5,z6]),(0,[z1,z2,z517,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z518]),(0,[z1,z2,z3,z519,z4,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z35,z3,z5,z6])],[(0,[z11,z1,z2,z3,z148,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z86,z5,z6]),(0,[z521,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z35,z3,z54,z4,z6]),(0,[z1,z2,z522,z3,z4,z5,z6])],[(0,[z1,z2,z47,z3,z4,z5,z6]),(0,[z1,z523,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z67,z5,z6]),(0,[z73,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z331,z6]),(0,[z1,z2,z3,z524,z5,z74,z6]),(0,[z1,z2,z3,z525,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z28])],[(0,[z1,z2,z3,z4,z70,z6,z28]),(0,[z112,z1,z526,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z527,z6]),(0,[z1,z139,z2,z35,z3,z4,z6]),(0,[z1,z2,z528,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z529,z6]),(0,[z11,z1,z2,z3,z5,z6,z159])],[(0,[z1,z2,z3,z530,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z6,z268]),(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z1,z2,z3,z4,z74,z6,z272])]],
   [[(0,[z1,z2,z3,z4,z5,z532,z6]),(0,[z1,z2,z533,z3,z4,z5,z6])],[(0,[z1,z2,z534,z3,z4,z5,z6]),(0,[z1,z2,z3,z535,z4,z5,z6]),(0,[z1,z2,z536,z3,z4,z5,z6]),(0,[z110,z1,z2,z47,z4,z5,z6]),(0,[z265,z1,z2,z3,z484,z5,z6])],[(0,[z195,z57,z2,z3,z4,z5,z6]),(0,[z265,z1,z2,z3,z460,z5,z6]),(0,[z112,z1,z2,z33,z3,z4,z5]),(1,[z1,z2,z3,z92,z4,z5]),(0,[z1,z2,z3,z4,z5,z53,z6]),(0,[z1,z2,z18,z3,z5,z462,z6]),(0,[z1,z2,z3,z4,z5,z6,z100])],[(0,[z288,z1,z2,z3,z4,z70,z6])],[(0,[z11,z1,z76,z2,z3,z5,z6]),(0,[z1,z2,z141,z3,z4,z5,z6]),(0,[z1,z537,z2,z3,z4,z5,z6])],[(0,[z80,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z538,z4,z5,z6]),(0,[z1,z2,z3,z45,z174,z5,z6]),(0,[z1,z539,z2,z3,z4,z5,z6]),(0,[z1,z16,z3,z4,z5,z6,z132]),(0,[z1,z2,z18,z3,z5,z6,z132]),(1,[z11,z1,z2,z35,z3,z6]),(0,[z1,z2,z3,z87,z5,z178,z6]),(0,[z1,z2,z229,z35,z3,z4,z6]),(1,[z1,z2,z3,z540,z5,z6])],[(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z1,z2,z18,z47,z3,z5,z6]),(0,[z80,z1,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z294,z4,z148,z5]),(0,[z1,z2,z3,z4,z484,z5,z6]),(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z1,z139,z2,z3,z4,z542,z6]),(0,[z1,z76,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z4,z74,z6]),(0,[z1,z2,z3,z4,z543,z5,z6])],[(0,[z57,z1,z64,z3,z4,z5,z6]),(0,[z1,z2,z399,z3,z4,z5,z6]),(0,[z1,z544,z2,z3,z4,z5,z6]),(0,[z1,z2,z545,z3,z4,z5,z6]),(0,[z32,z1,z16,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z546]),(0,[z1,z2,z3,z540,z5,z6,z159])]],
   [[(0,[z25,z1,z2,z37,z3,z4,z6]),(0,[z101,z1,z3,z71,z4,z5,z6]),(0,[z25,z1,z2,z3,z168,z4,z6]),(0,[z2,z3,z4,z5,z547,z6,z159]),(0,[z1,z2,z3,z54,z168,z5,z6])],[(0,[z1,z27,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z548,z6]),(1,[z25,z1,z2,z35,z4,z6]),(0,[z1,z549,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z123,z5,z6]),(1,[z1,z2,z3,z550,z4,z5]),(0,[z1,z2,z3,z4,z5,z84,z6]),(0,[z1,z2,z3,z551,z4,z5,z6]),(0,[z25,z1,z2,z4,z5,z178,z6]),(0,[z1,z2,z35,z3,z4,z133,z6]),(0,[z1,z2,z3,z305,z4,z6,z159])],[(0,[z1,z2,z3,z4,z5,z552,z6]),(0,[z24,z2,z3,z174,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z553,z6]),(0,[z1,z2,z3,z554,z4,z5,z6]),(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z178,z6])],[(1,[z1,z2,z3,z395,z4,z5]),(0,[z288,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z35,z3,z4,z59,z6]),(0,[z1,z2,z3,z125,z4,z19,z5]),(0,[z11,z1,z2,z3,z60,z5,z6]),(0,[z1,z2,z18,z3,z437,z5,z6]),(0,[z1,z2,z3,z260,z4,z74,z6])],[(1,[z1,z2,z3,z556,z4,z5]),(0,[z11,z1,z557,z2,z3,z5,z6])],[(0,[z1,z2,z3,z336,z4,z5,z6]),(0,[z1,z2,z3,z558,z4,z5,z6]),(0,[z112,z1,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z559,z4,z5,z6]),(0,[z112,z2,z3,z4,z5,z59,z6]),(0,[z1,z2,z3,z560,z4,z5,z6]),(0,[z378,z11,z1,z2,z3,z5,z6]),(1,[z1,z2,z18,z3,z5,z6]),(0,[z449,z1,z2,z18,z3,z5,z6])],[(0,[z296,z11,z1,z2,z3,z5,z6]),(0,[z25,z1,z2,z3,z45,z4,z6])]],
   [[(1,[z1,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z4,z5,z6,z561]),(0,[z1,z2,z3,z4,z5,z117,z6]),(1,[z1,z2,z3,z4,z223,z5]),(0,[z25,z1,z2,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z43,z5,z6]),(0,[z1,z16,z2,z3,z60,z4,z5]),(0,[z383,z11,z1,z2,z3,z5,z6]),(2,[z25,z11,z1,z2,z6]),(0,[z11,z1,z2,z3,z158,z5,z6]),(0,[z463,z1,z2,z18,z3,z5,z6])],[(0,[z1,z2,z18,z64,z3,z5,z6]),(0,[z1,z2,z3,z45,z86,z5,z6])],[(0,[z1,z2,z3,z4,z5,z231,z6]),(0,[z1,z2,z3,z562,z4,z5,z6]),(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z564,z6]),(0,[z10,z1,z2,z3,z4,z5,z6])],[(0,[z195,z2,z37,z3,z4,z5,z6]),(0,[z57,z36,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z565,z5,z6]),(0,[z110,z1,z2,z3,z4,z231,z6]),(0,[z1,z2,z3,z566,z4,z5,z6]),(0,[z265,z2,z3,z4,z5,z117,z6]),(0,[z112,z1,z2,z3,z4,z5,z53]),(0,[z1,z2,z3,z567,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z568,z6]),(1,[z1,z76,z3,z19,z5,z6]),(1,[z1,z2,z35,z3,z4,z6]),(0,[z1,z569,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z570,z4,z5,z6])],[(0,[z7,z195,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z571,z5,z6]),(0,[z11,z1,z2,z3,z5,z6,z17]),(0,[z112,z1,z2,z3,z4,z5,z59]),(0,[z1,z2,z3,z4,z5,z6,z572]),(0,[z11,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z168,z4,z86,z5]),(0,[z573,z1,z2,z3,z4,z5,z6])],[(1,[z25,z11,z1,z2,z4,z6]),(1,[z318,z2,z3,z4,z5,z6])],[(0,[z1,z36,z2,z3,z4,z5,z6]),(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z23,z4,z6]),(0,[z91,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z574,z3,z4,z5,z6]),(0,[z1,z3,z4,z43,z5,z84,z6]),(0,[z25,z1,z2,z33,z3,z4,z6]),(1,[z1,z2,z3,z5,z6,z406])],[(0,[z575,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z576,z5,z6]),(0,[z1,z2,z35,z3,z4,z70,z6]),(0,[z7,z1,z3,z4,z5,z53,z6]),(0,[z1,z2,z3,z577,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z134]),(0,[z1,z496,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z578,z5,z6]),(0,[z11,z1,z2,z3,z174,z5,z6])],[(0,[z57,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z579,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z580,z5,z6]),(0,[z1,z2,z3,z4,z581,z5,z6]),(0,[z582,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z583]),(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z25,z1,z2,z3,z3,z4,z6]),(0,[z25,z1,z2,z3,z4,z6,z28]),(1,[z1,z2,z3,z179,z5,z6]),(0,[z1,z2,z3,z61,z4,z113,z6])],[(1,[z1,z2,z3,z4,z542,z6]),(0,[z1,z2,z3,z4,z5,z6,z584]),(0,[z1,z2,z3,z4,z540,z5,z6])],[(0,[z1,z2,z3,z4,z585,z5,z6]),(0,[z1,z2,z192,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z586,z6]),(0,[z1,z2,z3,z587,z4,z5,z6]),(0,[z1,z2,z18,z3,z5,z53,z6]),(0,[z1,z2,z18,z3,z5,z6,z100]),(0,[z1,z2,z3,z588,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z589,z6]),(0,[z11,z110,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z590,z5,z6]),(0,[z591,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z592,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z593]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z594,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z595]),(0,[z596,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z512,z4,z6]),(0,[z1,z597,z2,z3,z4,z5,z6])]],
   [[(0,[z110,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z101,z1,z2,z3,z71,z5,z6]),(0,[z284,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z272])],[(0,[z1,z2,z3,z395,z23,z4,z5]),(0,[z112,z1,z2,z3,z4,z98,z5]),(0,[z63,z1,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z67,z5,z6]),(0,[z599,z1,z2,z3,z4,z5,z6]),(0,[z303,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z109])],[(0,[z1,z312,z2,z3,z4,z5,z6]),(0,[z80,z1,z2,z3,z174,z5,z6]),(0,[z1,z2,z600,z3,z4,z5,z6]),(1,[z1,z2,z35,z4,z133,z6])],[(0,[z1,z2,z3,z4,z601,z5,z6]),(0,[z1,z2,z3,z23,z4,z5,z6]),(0,[z602,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z8,z4,z6]),(0,[z1,z2,z216,z3,z4,z5,z6]),(0,[z603,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z35,z3,z5,z6]),(0,[z1,z2,z18,z3,z61,z5,z6]),(0,[z307,z1,z2,z35,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z604,z6]),(0,[z1,z2,z3,z4,z605,z5,z6]),(1,[z1,z2,z394,z3,z4,z6]),(0,[z1,z2,z606,z3,z4,z5,z6]),(1,[z80,z2,z3,z148,z5,z6]),(0,[z265,z1,z2,z35,z3,z4,z6]),(0,[z1,z16,z2,z18,z3,z5,z6]),(1,[z1,z2,z3,z524,z5,z6])],[(1,[z450,z1,z2,z3,z4,z5]),(0,[z11,z91,z1,z2,z3,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z17]),(0,[z63,z1,z2,z3,z8,z4,z5]),(1,[z25,z11,z1,z2,z3,z6]),(0,[z1,z2,z88,z4,z133,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z168,z86,z5,z6])],[(0,[z195,z1,z37,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z43,z6])],[(0,[z1,z2,z3,z550,z4,z5,z117]),(0,[z112,z1,z2,z3,z4,z5,z132]),(0,[z25,z1,z2,z3,z4,z84,z6]),(1,[z73,z1,z2,z4,z5,z74]),(0,[z1,z2,z3,z524,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z607,z5,z6]),(1,[z1,z175,z2,z3,z4,z6]),(0,[z101,z25,z1,z2,z3,z4,z6]),(1,[z2,z3,z4,z5,z547,z6])],[(0,[z1,z2,z3,z4,z5,z608,z6]),(0,[z1,z609,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z610,z6]),(0,[z25,z1,z2,z3,z4,z133,z6]),(0,[z1,z2,z3,z4,z5,z611,z6]),(0,[z1,z2,z3,z612,z4,z5,z6])],[(0,[z1,z2,z3,z4,z613,z5,z6]),(0,[z1,z2,z614,z3,z4,z5,z6]),(0,[z25,z265,z1,z2,z3,z4,z6]),(0,[z11,z1,z42,z2,z3,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z53]),(0,[z1,z469,z2,z3,z4,z5,z6])],[(0,[z32,z1,z2,z3,z4,z5,z59]),(0,[z25,z1,z2,z3,z4,z59,z6]),(0,[z1,z2,z3,z45,z19,z5,z6]),(0,[z73,z32,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z615,z4,z5,z6])],[(0,[z1,z2,z616,z3,z4,z5,z6]),(1,[z1,z2,z3,z190,z4,z5]),(0,[z1,z617,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z618,z5,z6]),(0,[z1,z2,z3,z4,z619,z5,z6])],[(0,[z25,z1,z2,z3,z4,z117,z6]),(0,[z1,z620,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z6,z132]),(0,[z1,z2,z3,z151,z4,z5,z6])],[(0,[z80,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z526,z3,z4,z5,z6]),(0,[z1,z2,z3,z71,z5,z6,z28]),(0,[z361,z1,z2,z18,z3,z5,z6]),(1,[z1,z496,z3,z4,z5,z6])],[(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z1,z76,z2,z18,z3,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z622,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z623,z5,z6]),(0,[z1,z27,z2,z3,z381,z5,z6]),(0,[z1,z2,z3,z624,z4,z5,z6])],[(0,[z1,z2,z3,z625,z4,z5,z6]),(0,[z1,z2,z3,z4,z43,z6,z28]),(0,[z73,z1,z16,z2,z3,z4,z5])],[(0,[z24,z1,z2,z3,z148,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z288,z1,z2,z18,z3,z5,z6]),(0,[z1,z27,z2,z18,z3,z5,z6]),(0,[z1,z627,z2,z3,z4,z5,z6])],[(1,[z1,z526,z3,z4,z5,z6]),(0,[z1,z27,z3,z4,z5,z84,z6]),(0,[z1,z2,z3,z4,z5,z6,z628]),(0,[z1,z2,z35,z3,z4,z6,z159])],[(0,[z110,z1,z2,z3,z196,z5,z6]),(0,[z1,z2,z3,z629,z4,z5,z6]),(0,[z1,z2,z35,z3,z60,z4,z6]),(0,[z1,z2,z3,z4,z5,z630,z6])],[(0,[z1,z2,z3,z631,z4,z5,z6]),(0,[z91,z1,z2,z18,z3,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z1,z2,z3,z633,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z98,z6])],[(0,[z1,z2,z634,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z288,z2,z3,z4,z70,z5,z6]),(0,[z25,z1,z2,z3,z4,z70,z6]),(0,[z1,z139,z2,z64,z4,z5,z6]),(0,[z1,z2,z3,z635,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z547,z6]),(0,[z1,z2,z3,z4,z5,z398,z6]),(1,[z1,z2,z3,z260,z4,z6]),(0,[z1,z2,z3,z4,z417,z5,z6])],[(0,[z288,z1,z2,z35,z3,z4,z6]),(0,[z112,z1,z2,z3,z168,z4,z5]),(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z636,z1,z2,z3,z4,z5,z6]),(0,[z637,z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z35,z3,z4,z86,z6])]],
   [[(0,[z11,z195,z1,z2,z3,z5,z6]),(0,[z1,z36,z3,z4,z5,z53,z6]),(0,[z110,z1,z2,z3,z336,z5,z6]),(0,[z24,z80,z2,z3,z4,z5,z6]),(0,[z1,z2,z638,z3,z8,z5,z6]),(0,[z1,z2,z638,z3,z4,z5,z6]),(0,[z1,z2,z3,z556,z4,z5,z6]),(0,[z1,z3,z71,z4,z19,z5,z6]),(0,[z32,z1,z2,z35,z3,z4,z6]),(0,[z32,z1,z2,z3,z4,z98,z5]),(0,[z1,z2,z35,z3,z158,z4,z6]),(0,[z1,z2,z3,z113,z5,z6,z28]),(0,[z1,z2,z3,z4,z5,z6,z639])],[(0,[z2,z3,z174,z4,z148,z5,z6]),(0,[z1,z2,z3,z640,z4,z5,z6]),(0,[z11,z1,z2,z64,z3,z5,z6]),(0,[z1,z641,z2,z3,z4,z5,z6])],[(0,[z1,z2,z37,z3,z4,z5,z6]),(0,[z91,z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z64,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z380,z1,z2,z35,z3,z4,z6]),(0,[z296,z1,z2,z35,z3,z4,z6])],[(0,[z1,z2,z18,z3,z70,z5,z6]),(0,[z1,z2,z3,z4,z642,z5,z6]),(0,[z643,z1,z2,z3,z4,z5,z6]),(1,[z11,z1,z2,z133,z5,z6]),(1,[z1,z3,z4,z5,z398,z6]),(0,[z1,z2,z3,z644,z4,z5,z6])],[(0,[z1,z2,z3,z556,z8,z4,z5]),(0,[z1,z2,z3,z645,z4,z5,z6]),(0,[z171,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z98,z5,z100])],[(0,[z1,z36,z2,z3,z4,z5,z379]),(0,[z11,z80,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z646,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z255,z6]),(0,[z1,z647,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z300]),(0,[z1,z2,z648,z3,z4,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z132]),(0,[z1,z2,z3,z4,z5,z368,z6]),(0,[z25,z1,z2,z3,z4,z6,z109]),(0,[z1,z515,z2,z3,z4,z5,z6])],[(0,[z1,z649,z2,z3,z4,z5,z6]),(0,[z14,z25,z1,z2,z3,z4,z6]),(0,[z1,z312,z2,z3,z23,z4,z6]),(0,[z1,z2,z3,z4,z650,z5,z6]),(0,[z1,z3,z4,z5,z53,z6,z132]),(0,[z25,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z18,z18,z3,z5,z6]),(0,[z1,z2,z3,z88,z4,z6,z236]),(0,[z1,z2,z3,z4,z5,z6,z516]),(1,[z1,z2,z3,z4,z497,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z651])],[(0,[z1,z2,z652,z3,z4,z5,z6]),(0,[z11,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z653,z5,z6]),(0,[z1,z2,z3,z4,z122,z5,z6])],[(0,[z91,z57,z2,z3,z4,z5,z6]),(0,[z1,z654,z2,z3,z4,z5,z6]),(0,[z1,z139,z2,z3,z244,z5,z6]),(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z520,z11,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z54,z4,z5,z6])],[(0,[z1,z37,z3,z4,z5,z53,z6]),(0,[z1,z2,z3,z4,z5,z6,z655]),(0,[z1,z2,z3,z656,z4,z5,z6]),(0,[z1,z2,z657,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z532,z6]),(0,[z1,z2,z3,z88,z4,z249,z6]),(0,[z1,z317,z2,z3,z4,z5,z6]),(0,[z658,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z179,z5,z6,z159])],[(0,[z1,z659,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z660,z5,z6]),(0,[z1,z2,z35,z3,z71,z4,z6]),(0,[z1,z2,z3,z145,z4,z5,z84]),(0,[z1,z2,z3,z661,z4,z5,z6]),(0,[z1,z2,z18,z35,z3,z4,z6]),(0,[z1,z2,z405,z35,z3,z4,z6]),(1,[z1,z2,z3,z5,z6,z134])],[(0,[z1,z2,z3,z4,z662,z5,z6]),(0,[z1,z2,z3,z4,z663,z5,z6]),(0,[z1,z2,z3,z664,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z53,z6]),(1,[z103,z1,z2,z4,z5,z6])],[(1,[z1,z2,z3,z4,z81,z6]),(0,[z1,z2,z3,z4,z5,z665,z6]),(0,[z1,z2,z3,z666,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z667])],[(0,[z1,z2,z3,z668,z4,z5,z6]),(0,[z1,z2,z3,z174,z4,z5,z6]),(0,[z669,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z671,z1,z2,z3,z4,z5,z6]),(0,[z11,z112,z1,z2,z3,z5,z6]),(1,[z356,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z145,z4,z5]),(0,[z1,z557,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z672,z4,z5,z6])],[(0,[z1,z2,z3,z194,z4,z5,z6])],[(0,[z57,z1,z37,z3,z4,z5,z6]),(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z674,z3,z4,z5,z6]),(0,[z1,z2,z3,z675,z4,z5,z6]),(0,[z11,z1,z2,z3,z5,z6,z546]),(0,[z1,z676,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z677,z4,z5,z6]),(0,[z1,z2,z3,z335,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z181,z6]),(0,[z1,z2,z3,z4,z5,z678,z6]),(0,[z11,z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z3,z4,z249,z5,z6]),(0,[z1,z2,z35,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z74,z6]),(0,[z1,z2,z33,z4,z5,z6,z159]),(0,[z1,z2,z3,z4,z497,z6,z159])],[(0,[z195,z1,z36,z3,z4,z5,z6]),(0,[z1,z679,z2,z3,z4,z5,z6]),(0,[z11,z1,z402,z2,z3,z5,z6]),(0,[z1,z2,z3,z88,z4,z5,z6]),(0,[z1,z2,z3,z680,z4,z5,z6]),(0,[z1,z2,z3,z681,z4,z5,z6]),(0,[z1,z2,z3,z4,z682,z5,z6])],[(0,[z1,z2,z3,z4,z98,z6,z100])],[(0,[z57,z2,z3,z4,z5,z59,z6]),(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z2,z3,z683,z4,z5,z6]),(0,[z1,z2,z3,z4,z684,z5,z6]),(0,[z32,z1,z2,z3,z168,z4,z5]),(0,[z1,z2,z3,z685,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z686]),(0,[z1,z2,z3,z687,z4,z5,z6]),(0,[z1,z2,z3,z4,z688,z5,z6]),(0,[z1,z2,z3,z168,z4,z6,z135])]],
   [[(0,[z450,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z29,z3,z5,z6]),(1,[z1,z2,z638,z3,z5,z6]),(0,[z1,z2,z3,z60,z122,z5,z6]),(0,[z1,z2,z3,z689,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z690,z6]),(0,[z1,z2,z3,z691,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z59,z6]),(0,[z1,z2,z3,z4,z5,z692,z6]),(0,[z11,z1,z2,z316,z3,z5,z6]),(0,[z637,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z87,z5,z6])],[(0,[z1,z2,z3,z4,z5,z693,z6]),(0,[z25,z1,z2,z3,z4,z6,z159]),(0,[z1,z2,z3,z4,z489,z5,z6]),(0,[z1,z2,z3,z4,z5,z694,z6]),(0,[z1,z2,z3,z4,z5,z695,z6])],[(0,[z91,z2,z37,z3,z4,z5,z6]),(0,[z1,z696,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z113,z43,z6]),(0,[z1,z2,z3,z4,z120,z5,z6]),(1,[z25,z1,z2,z4,z178,z6]),(0,[z1,z697,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z698,z5,z6])],[(1,[z1,z2,z3,z4,z5,z58])],[(0,[z1,z16,z37,z3,z4,z5,z6]),(0,[z1,z699,z2,z3,z4,z5,z6]),(0,[z1,z2,z399,z3,z23,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z1,z16,z64,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z214,z6]),(0,[z1,z2,z3,z700,z4,z5,z6]),(0,[z448,z1,z2,z35,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z701,z6]),(0,[z1,z2,z3,z4,z5,z6,z702]),(0,[z257,z1,z2,z3,z4,z5,z6]),(0,[z703,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z158,z4,z5,z6]),(0,[z1,z2,z3,z60,z4,z5,z100])],[(0,[z1,z2,z3,z4,z5,z6,z379]),(0,[z1,z2,z3,z4,z704,z5,z6]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z356,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z244,z5,z6]),(0,[z130,z25,z1,z2,z3,z4,z6]),(0,[z25,z1,z2,z3,z158,z4,z6]),(0,[z1,z2,z3,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z143,z3,z168,z4,z5])],[(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z2,z3,z4,z5,z708]),(0,[z1,z2,z3,z709,z5,z6]),(0,[z1,z27,z3,z4,z710,z6])],[(0,[z2,z3,z4,z5,z711,z17]),(0,[z11,z1,z2,z416,z5,z6]),(0,[z2,z3,z4,z5,z6,z712])],[(0,[z32,z1,z2,z3,z335,z5])],[(0,[z1,z2,z3,z4,z713,z6]),(0,[z14,z450,z2,z23,z4,z5]),(0,[z80,z557,z2,z3,z5,z6]),(0,[z1,z175,z2,z3,z556,z4]),(0,[z1,z76,z3,z92,z19,z5])],[(0,[z103,z1,z2,z4,z117,z6]),(0,[z1,z2,z3,z714,z5,z6])],[(0,[z14,z39,z3,z4,z5,z6]),(0,[z715,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z710,z6]),(0,[z1,z2,z3,z4,z716,z6]),(0,[z1,z2,z18,z154,z5,z6]),(0,[z25,z1,z2,z3,z6,z134])],[(0,[z1,z2,z3,z4,z717,z6]),(0,[z103,z1,z2,z158,z6,z28])],[(0,[z1,z2,z18,z3,z223,z5]),(0,[z1,z2,z3,z718,z5,z6]),(0,[z1,z2,z18,z3,z305,z6])],[(0,[z1,z312,z2,z399,z3,z6])],[(0,[z195,z719,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z720]),(0,[z1,z2,z4,z133,z6,z236])],[(0,[z721,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z722,z6])],[(0,[z1,z2,z3,z4,z723,z6]),(0,[z1,z2,z3,z724,z5,z6])],[(0,[z1,z725,z3,z4,z5,z6]),(0,[z14,z25,z2,z23,z4,z6]),(0,[z11,z112,z2,z3,z5,z59]),(0,[z2,z18,z3,z191,z5,z6])],[(0,[z195,z534,z3,z4,z5,z6]),(0,[z14,z2,z726,z4,z5,z6]),(0,[z1,z2,z3,z727,z4,z5]),(0,[z32,z1,z3,z4,z5,z53])],[(0,[z2,z3,z4,z70,z728,z6]),(0,[z25,z2,z3,z191,z4,z6]),(0,[z1,z139,z64,z244,z5,z6]),(0,[z254,z2,z3,z168,z4,z5]),(0,[z11,z1,z2,z3,z5,z729])]],
   [[(0,[z1,z2,z35,z3,z395,z4]),(0,[z80,z2,z3,z730,z5,z6])],[(0,[z1,z2,z3,z4,z731,z6]),(0,[z25,z1,z2,z3,z67,z6]),(0,[z11,z1,z2,z3,z497,z6])],[(0,[z2,z18,z3,z5,z547,z6])],[(0,[z1,z2,z3,z732,z5,z6]),(0,[z1,z143,z3,z54,z4,z5]),(0,[z1,z2,z18,z3,z542,z6])],[(0,[z1,z2,z3,z4,z5,z733]),(0,[z11,z1,z2,z83,z5,z6])],[(0,[z57,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z294,z5,z28]),(0,[z112,z2,z35,z3,z4,z59]),(0,[z11,z63,z1,z2,z3,z5])],[(0,[z11,z1,z2,z3,z556,z5]),(0,[z1,z2,z3,z4,z5,z734])],[(0,[z1,z2,z3,z735,z4,z5]),(0,[z25,z1,z2,z4,z532,z6]),(0,[z1,z2,z18,z3,z5,z736])],[(0,[z1,z2,z3,z5,z6,z737]),(0,[z1,z738,z2,z3,z5,z6]),(0,[z25,z11,z1,z2,z120,z6]),(0,[z1,z2,z33,z540,z5,z159])],[(0,[z1,z18,z3,z104,z5,z6]),(0,[z2,z3,z4,z5,z6,z739]),(0,[z1,z2,z3,z61,z4,z516])],[(0,[z740,z1,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z244,z6])],[(0,[z1,z312,z15,z2,z3,z6]),(0,[z25,z1,z2,z3,z484,z6]),(0,[z307,z1,z2,z3,z350,z6])],[(0,[z1,z2,z3,z741,z4,z5])],[(0,[z1,z2,z3,z742,z5,z6]),(0,[z25,z11,z1,z2,z33,z6]),(0,[z25,z1,z2,z360,z4,z6]),(0,[z25,z1,z2,z311,z4,z6]),(0,[z1,z2,z35,z345,z133,z6])],[(0,[z25,z450,z1,z2,z3,z4]),(0,[z1,z2,z3,z743,z5,z6]),(0,[z744,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z745,z109])],[(0,[z32,z1,z3,z285,z4,z5]),(0,[z11,z1,z2,z746,z5,z6])]],
   [[(0,[z11,z1,z2,z3,z747,z6]),(0,[z1,z2,z3,z87,z5,z6]),(0,[z748,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z524,z6])],[(0,[z1,z2,z394,z3,z395,z4]),(0,[z1,z2,z29,z3,z155,z6]),(0,[z1,z2,z3,z92,z45,z5]),(0,[z1,z2,z3,z4,z6,z236]),(0,[z25,z2,z3,z4,z547,z6])],[(0,[z254,z2,z3,z54,z4,z5])],[(0,[z1,z2,z3,z4,z749,z6]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z1,z2,z3,z751,z5,z6]),(0,[z25,z11,z1,z2,z47,z6]),(0,[z2,z3,z730,z148,z5,z6]),(0,[z11,z1,z139,z64,z5,z6]),(0,[z25,z11,z1,z2,z6,z132]),(0,[z11,z1,z2,z131,z5,z6])],[(0,[z1,z2,z3,z752,z4,z5]),(0,[z11,z1,z2,z3,z92,z5]),(0,[z1,z2,z3,z158,z532,z6])],[(0,[z1,z2,z753,z3,z5,z6]),(0,[z11,z1,z2,z3,z5,z181]),(0,[z1,z18,z3,z5,z398,z6]),(0,[z1,z2,z3,z754,z4,z5]),(0,[z1,z2,z3,z755,z5,z6])],[(0,[z195,z579,z3,z4,z5,z6]),(0,[z1,z2,z3,z244,z5,z6]),(0,[z25,z1,z2,z3,z87,z6])],[(0,[z1,z2,z3,z756,z5,z6]),(0,[z11,z757,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z758,z6])],[(0,[z91,z526,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z145,z4]),(0,[z1,z16,z3,z4,z5,z132]),(0,[z11,z1,z2,z3,z759,z6]),(0,[z25,z318,z2,z3,z4,z6])],[(0,[z1,z2,z3,z760,z5,z6]),(0,[z761,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z762,z6]),(0,[z1,z2,z35,z513,z4,z6])],[(0,[z166,z2,z3,z4,z5,z6]),(0,[z32,z1,z359,z3,z4,z5]),(0,[z11,z1,z2,z151,z120,z6]),(0,[z1,z2,z3,z113,z462,z6]),(0,[z1,z2,z3,z5,z255,z109]),(0,[z1,z2,z3,z763,z5,z6])],[(0,[z14,z2,z3,z395,z4,z5]),(0,[z1,z2,z3,z4,z6,z764]),(0,[z520,z1,z316,z3,z5,z6]),(0,[z25,z1,z2,z706,z4,z6])],[(0,[z1,z2,z3,z4,z5,z765]),(0,[z73,z254,z2,z3,z4,z5]),(0,[z1,z2,z3,z60,z61,z4])],[(0,[z1,z2,z3,z766,z5,z6]),(0,[z1,z2,z3,z4,z5,z767]),(0,[z14,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z768,z6]),(0,[z1,z769,z3,z4,z5,z6])],[(0,[z25,z11,z1,z2,z71,z6]),(0,[z496,z3,z4,z5,z547,z6])],[(0,[z14,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z4,z770,z6]),(0,[z1,z2,z3,z4,z6,z272])]],
   [[(0,[z364,z25,z1,z2,z4,z6]),(0,[z771,z1,z2,z3,z5,z6]),(0,[z25,z11,z1,z2,z168,z6])],[(0,[z11,z1,z772,z3,z5,z6])],[(0,[z1,z2,z3,z773,z4,z6]),(0,[z1,z2,z3,z4,z5,z774]),(0,[z7,z1,z29,z8,z5,z6]),(0,[z52,z1,z2,z35,z4,z6])],[(0,[z1,z2,z3,z519,z113,z6]),(0,[z1,z2,z18,z3,z5,z720]),(0,[z1,z2,z3,z60,z775,z4])],[(0,[z776,z1,z2,z3,z4,z6]),(0,[z25,z1,z2,z511,z4,z6]),(0,[z1,z2,z18,z545,z5,z6]),(0,[z1,z2,z3,z4,z777,z6]),(0,[z1,z2,z127,z133,z5,z6]),(0,[z1,z2,z3,z570,z113,z6])],[(0,[z778,z2,z3,z4,z5,z6])],[(0,[z1,z143,z3,z4,z5,z6]),(0,[z1,z2,z3,z779,z4,z6]),(0,[z25,z11,z1,z76,z2,z6]),(0,[z1,z2,z3,z122,z98,z6])],[(0,[z11,z1,z2,z3,z395,z5]),(0,[z211,z2,z3,z4,z5,z59]),(0,[z1,z2,z4,z717,z178,z6]),(0,[z1,z2,z35,z3,z540,z6])],[(0,[z1,z2,z3,z4,z5,z780]),(0,[z25,z1,z2,z691,z4,z6]),(0,[z91,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z4,z781,z6])],[(0,[z25,z11,z1,z2,z532,z6])],[(0,[z1,z64,z3,z4,z5,z58])],[(0,[z1,z3,z104,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z379]),(0,[z1,z2,z638,z3,z556,z5]),(0,[z25,z11,z1,z2,z53,z6]),(0,[z25,z11,z1,z2,z6,z100]),(0,[z1,z2,z3,z54,z5,z109])],[(0,[z1,z2,z3,z4,z5,z300]),(0,[z1,z2,z3,z4,z782,z6]),(0,[z1,z16,z3,z4,z5,z108]),(0,[z1,z2,z3,z5,z783,z6]),(0,[z1,z2,z3,z4,z98,z100])],[(0,[z1,z2,z35,z3,z179,z6])],[(0,[z1,z2,z3,z4,z123,z6]),(0,[z1,z2,z18,z3,z81,z6]),(0,[z318,z2,z3,z4,z497,z6])],[(0,[z356,z2,z3,z556,z4,z5]),(0,[z1,z2,z3,z784,z5,z6]),(0,[z1,z402,z3,z71,z5,z6]),(0,[z25,z1,z2,z635,z4,z6]),(0,[z25,z11,z1,z2,z60,z6])]],
   [[(0,[z1,z2,z3,z4,z785,z6]),(0,[z2,z3,z4,z728,z5,z6]),(0,[z1,z2,z3,z54,z5,z745])],[(0,[z7,z1,z3,z556,z4,z5]),(0,[z1,z2,z3,z786,z4,z5]),(0,[z1,z2,z3,z787,z5,z6])],[(0,[z1,z2,z3,z196,z5,z6]),(0,[z1,z2,z3,z381,z43,z6]),(0,[z1,z2,z3,z45,z6,z788]),(0,[z1,z2,z3,z789,z5,z6])],[(0,[z25,z378,z11,z1,z2,z6]),(0,[z1,z2,z3,z179,z497,z6])],[(0,[z1,z2,z3,z5,z6,z790])],[(0,[z254,z2,z3,z4,z5,z6]),(0,[z7,z25,z1,z8,z4,z6]),(0,[z25,z11,z1,z2,z64,z6])],[(0,[z1,z2,z3,z336,z5,z6]),(0,[z11,z1,z27,z3,z84,z6]),(0,[z32,z1,z3,z308,z4,z5])],[(0,[z195,z37,z3,z4,z5,z6]),(0,[z288,z11,z2,z3,z70,z6]),(0,[z1,z2,z3,z791,z5,z6]),(0,[z1,z258,z3,z19,z5,z6])],[(0,[z1,z2,z3,z792,z5,z6]),(0,[z450,z1,z3,z104,z4,z5]),(0,[z793,z2,z3,z4,z5,z6]),(0,[z1,z2,z397,z3,z5,z268])],[(0,[z1,z2,z3,z794,z5,z6]),(0,[z25,z1,z16,z3,z4,z132])],[(0,[z795,z2,z3,z4,z5,z6]),(0,[z25,z11,z1,z515,z2,z6])],[(0,[z1,z2,z3,z796,z4,z6]),(0,[z1,z2,z3,z797,z4,z6]),(0,[z1,z2,z18,z35,z133,z6])],[(0,[z1,z2,z18,z3,z5,z58]),(0,[z25,z11,z57,z1,z2,z6]),(0,[z1,z2,z3,z4,z798,z6]),(0,[z1,z2,z18,z3,z799,z6]),(0,[z1,z2,z35,z3,z4,z800])],[(0,[z11,z1,z2,z3,z550,z5]),(0,[z1,z2,z18,z3,z214,z6]),(0,[z1,z2,z3,z5,z801,z6]),(0,[z11,z1,z2,z5,z6,z392]),(0,[z1,z2,z18,z3,z5,z802])],[(0,[z1,z803,z2,z3,z4,z6]),(0,[z57,z36,z3,z4,z5,z379]),(0,[z1,z2,z804,z3,z5,z6]),(0,[z1,z2,z3,z4,z98,z665]),(0,[z3,z4,z5,z398,z547,z6]),(0,[z1,z2,z3,z775,z4,z100])],[(0,[z1,z2,z3,z805,z5,z6]),(0,[z91,z1,z2,z3,z335,z5]),(0,[z1,z2,z3,z806,z5,z6]),(0,[z1,z2,z3,z807,z5,z6]),(0,[z25,z11,z1,z2,z141,z6])]],
   [[(0,[z1,z2,z35,z3,z196,z6]),(0,[z1,z2,z3,z808,z5,z6]),(0,[z1,z2,z3,z4,z809,z6]),(0,[z11,z810,z1,z2,z3,z5])],[(0,[z1,z2,z4,z5,z811,z6]),(0,[z1,z2,z35,z3,z4,z58]),(0,[z1,z2,z812,z4,z5,z6]),(0,[z1,z2,z3,z813,z4,z6]),(0,[z1,z2,z3,z814,z4,z6])],[(0,[z1,z76,z3,z19,z214,z6]),(0,[z1,z2,z18,z362,z5,z6])],[(0,[z1,z2,z3,z815,z5,z6]),(0,[z11,z356,z2,z3,z5,z6]),(0,[z1,z2,z18,z3,z239,z6])],[(0,[z80,z2,z3,z148,z81,z6]),(0,[z1,z2,z3,z45,z350,z6]),(0,[z1,z2,z3,z168,z5,z368]),(0,[z1,z2,z3,z241,z6,z28])],[(0,[z1,z2,z3,z816,z5,z6]),(0,[z284,z2,z3,z4,z70,z6]),(0,[z810,z1,z2,z3,z4,z5])],[(0,[z265,z515,z2,z3,z4,z6])],[(0,[z25,z1,z2,z3,z4,z6]),(0,[z1,z2,z18,z3,z125,z5]),(0,[z103,z1,z2,z19,z5,z6]),(0,[z240,z25,z11,z1,z2,z6]),(0,[z1,z496,z3,z4,z497,z6])],[(0,[z817,z1,z2,z3,z4,z5]),(0,[z25,z1,z2,z3,z460,z6]),(0,[z112,z1,z2,z3,z4,z417]),(0,[z25,z11,z1,z557,z2,z6]),(0,[z25,z11,z1,z2,z5,z6]),(0,[z25,z818,z1,z2,z3,z4]),(0,[z819,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z820]),(0,[z1,z2,z3,z45,z688,z6])],[(0,[z1,z2,z3,z4,z5,z821])],[(0,[z1,z2,z4,z5,z6,z392]),(0,[z1,z2,z35,z3,z822,z6])],[(0,[z7,z1,z556,z8,z4,z5]),(0,[z7,z1,z645,z4,z5,z6]),(0,[z11,z1,z2,z3,z140,z6]),(0,[z11,z1,z2,z5,z6,z491]),(0,[z1,z2,z3,z305,z4,z6])],[(0,[z1,z2,z3,z244,z542,z6]),(0,[z25,z1,z2,z4,z154,z6]),(0,[z318,z2,z3,z179,z5,z6])],[(0,[z199,z2,z3,z4,z5,z59]),(0,[z1,z143,z3,z4,z5,z379]),(0,[z2,z35,z3,z191,z4,z6]),(0,[z11,z1,z2,z239,z4,z6]),(0,[z1,z2,z18,z3,z777,z6])],[(0,[z1,z2,z3,z4,z164,z28]),(0,[z130,z25,z11,z1,z2,z6]),(0,[z1,z2,z18,z3,z60,z61])],[(0,[z91,z2,z3,z4,z5,z320]),(0,[z1,z2,z3,z5,z6,z823]),(0,[z1,z2,z3,z824,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z59,z354]),(0,[z1,z2,z3,z5,z6,z825]),(0,[z1,z826,z2,z3,z5,z6]),(0,[z7,z1,z175,z8,z4,z6]),(0,[z356,z63,z2,z3,z4,z5])],[(0,[z91,z2,z18,z3,z5,z17]),(0,[z1,z2,z827,z3,z5,z6])],[(0,[z11,z1,z2,z3,z294,z5]),(0,[z828,z1,z2,z4,z5,z6]),(0,[z1,z469,z3,z4,z43,z6])],[(0,[z1,z829,z3,z4,z5,z6]),(0,[z25,z63,z1,z2,z3,z4]),(0,[z1,z3,z4,z5,z830,z6])],[(0,[z1,z2,z3,z4,z231,z6]),(0,[z80,z2,z3,z294,z148,z5]),(0,[z25,z1,z2,z3,z556,z4]),(0,[z11,z1,z2,z3,z5,z831]),(0,[z1,z2,z3,z158,z6,z28]),(0,[z1,z2,z3,z4,z417,z6])],[(0,[z2,z3,z730,z4,z5,z6]),(0,[z2,z3,z4,z832,z5,z6]),(0,[z1,z2,z3,z168,z339,z5]),(0,[z296,z25,z11,z1,z2,z6]),(0,[z1,z2,z3,z4,z5,z833]),(0,[z1,z2,z18,z3,z98,z100]),(0,[z1,z2,z3,z775,z4,z98])],[(0,[z450,z1,z2,z18,z3,z5])],[(0,[z1,z834,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z123,z6]),(0,[z2,z3,z835,z4,z5,z6]),(0,[z1,z2,z192,z3,z158,z6]),(0,[z1,z2,z3,z4,z5,z745])],[(0,[z1,z2,z3,z4,z5,z836]),(0,[z386,z2,z3,z174,z5,z6]),(0,[z591,z2,z3,z4,z70,z6]),(0,[z1,z3,z4,z710,z84,z6]),(0,[z1,z2,z3,z837,z4,z6]),(0,[z1,z2,z3,z4,z249,z6]),(0,[z1,z2,z35,z3,z4,z838]),(0,[z1,z2,z35,z3,z4,z839])],[(0,[z2,z37,z3,z4,z5,z181]),(0,[z1,z35,z3,z104,z4,z6]),(0,[z1,z2,z35,z3,z550,z4]),(0,[z112,z143,z3,z4,z5,z59]),(0,[z1,z175,z2,z18,z3,z6]),(0,[z25,z1,z2,z3,z4,z164]),(0,[z1,z16,z2,z3,z4,z417])],[(0,[z57,z36,z3,z4,z5,z6]),(0,[z1,z2,z35,z4,z184,z6]),(0,[z166,z16,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z840]),(0,[z1,z2,z841,z3,z5,z6])],[(0,[z246,z2,z3,z4,z117,z6]),(0,[z1,z2,z842,z4,z5,z6]),(0,[z1,z2,z3,z54,z508,z5]),(0,[z843,z1,z2,z3,z4,z6]),(0,[z25,z11,z32,z1,z2,z6])],[(0,[z11,z39,z1,z3,z5,z6]),(0,[z1,z2,z35,z3,z336,z6]),(0,[z1,z844,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z53,z830]),(0,[z1,z2,z35,z65,z4,z6])],[(0,[z25,z57,z36,z3,z4,z6]),(0,[z2,z3,z155,z191,z4,z6]),(0,[z1,z2,z3,z746,z5,z6])],[(0,[z1,z2,z3,z845,z4,z5]),(0,[z11,z2,z3,z191,z5,z6]),(0,[z1,z27,z3,z67,z84,z6]),(0,[z1,z2,z4,z746,z5,z6]),(0,[z2,z35,z3,z4,z547,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z846]),(0,[z847,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z848,z6]),(0,[z176,z557,z2,z3,z5,z6]),(0,[z318,z496,z3,z4,z5,z6])],[(0,[z1,z3,z4,z849,z5,z6]),(0,[z11,z1,z2,z3,z30,z6]),(0,[z1,z76,z3,z125,z19,z5])],[(0,[z25,z11,z1,z2,z37,z6]),(0,[z1,z2,z3,z4,z850,z6]),(0,[z1,z2,z3,z4,z851,z6]),(0,[z2,z638,z3,z191,z5,z6]),(0,[z25,z1,z2,z3,z92,z4]),(0,[z11,z1,z2,z370,z5,z6]),(0,[z25,z1,z2,z222,z4,z6]),(0,[z1,z2,z3,z6,z272,z406]),(0,[z103,z1,z2,z158,z4,z6]),(0,[z1,z2,z852,z3,z5,z6])],[(0,[z1,z2,z853,z3,z4,z6]),(0,[z1,z2,z3,z4,z854,z6]),(0,[z11,z1,z2,z3,z855,z6]),(0,[z1,z2,z88,z856,z4,z6]),(0,[z1,z2,z3,z6,z788,z28])],[(0,[z520,z25,z11,z1,z2,z6]),(0,[z1,z2,z18,z35,z3,z6]),(0,[z11,z2,z3,z5,z547,z6])],[(0,[z1,z2,z3,z857,z4,z6]),(0,[z858,z2,z3,z4,z5,z6]),(0,[z1,z496,z3,z179,z5,z6]),(0,[z1,z2,z4,z5,z74,z859])],[(0,[z2,z3,z556,z191,z4,z5]),(0,[z1,z2,z3,z860,z5,z6]),(1,[z1,z2,z3,z6,z788])],[(0,[z1,z3,z4,z5,z53,z379]),(0,[z25,z11,z1,z2,z45,z6]),(0,[z1,z2,z18,z3,z722,z6])],[(0,[z11,z1,z2,z394,z3,z6]),(0,[z73,z1,z2,z524,z5,z74])],[(0,[z1,z2,z399,z35,z3,z6]),(0,[z1,z861,z2,z3,z4,z6]),(0,[z1,z3,z4,z43,z710,z6]),(0,[z1,z2,z3,z4,z862,z5]),(0,[z25,z11,z1,z2,z6,z28]),(0,[z25,z1,z2,z3,z4,z863])],[(0,[z1,z2,z864,z3,z5,z6]),(0,[z91,z2,z446,z3,z4,z5]),(0,[z1,z2,z3,z865,z4,z6]),(0,[z32,z1,z18,z3,z5,z53]),(0,[z25,z1,z2,z533,z4,z6])],[(0,[z2,z719,z3,z4,z5,z6]),(0,[z1,z2,z726,z4,z5,z6])],[(0,[z1,z15,z3,z104,z5,z6]),(0,[z1,z2,z866,z3,z5,z6]),(0,[z25,z1,z2,z4,z95,z6])],[(0,[z1,z2,z3,z867,z5,z6]),(0,[z1,z2,z3,z868,z5,z6]),(0,[z1,z2,z3,z4,z6,z869]),(0,[z11,z1,z2,z3,z5,z870])],[(0,[z1,z2,z35,z3,z294,z4]),(0,[z871,z2,z3,z4,z5,z6]),(0,[z1,z2,z29,z3,z556,z5])],[(0,[z1,z2,z3,z872,z4,z5]),(0,[z32,z1,z35,z3,z4,z53])]],
   [[(0,[z873,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z874,z5,z6])],[(0,[z1,z875,z3,z4,z5,z6]),(0,[z1,z16,z3,z4,z5,z655]),(0,[z7,z63,z1,z8,z4,z5]),(0,[z1,z2,z18,z3,z151,z6]),(0,[z1,z2,z3,z876,z4,z6])],[(0,[z2,z3,z726,z4,z5,z6]),(0,[z356,z2,z29,z3,z5,z6]),(0,[z356,z2,z638,z3,z5,z6]),(0,[z1,z2,z3,z4,z877,z6]),(0,[z1,z35,z3,z4,z398,z6]),(0,[z2,z3,z4,z5,z6,z878])],[(0,[z1,z2,z3,z4,z5,z879]),(0,[z1,z312,z2,z3,z4,z6]),(0,[z603,z1,z16,z3,z4,z5])],[(0,[z25,z11,z1,z2,z174,z6]),(0,[z25,z1,z2,z592,z4,z6])],[(0,[z25,z1,z2,z3,z395,z4]),(0,[z1,z2,z35,z3,z4,z733])],[(0,[z25,z11,z1,z2,z84,z6]),(0,[z1,z2,z3,z260,z6,z406])],[(0,[z1,z2,z3,z4,z5,z880]),(0,[z1,z2,z18,z210,z5,z6])],[(0,[z25,z11,z1,z2,z133,z6]),(0,[z11,z318,z2,z3,z5,z6]),(0,[z1,z2,z3,z335,z5,z6])],[(0,[z881,z1,z2,z3,z4,z5]),(0,[z1,z175,z2,z638,z3,z6]),(0,[z1,z2,z3,z67,z5,z6]),(0,[z1,z2,z35,z499,z4,z6]),(0,[z73,z1,z496,z3,z4,z5])],[(0,[z73,z1,z2,z260,z4,z74])],[(1,[z719,z3,z4,z5,z6]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z6,z28]),(0,[z1,z2,z3,z883,z4,z5]),(0,[z11,z1,z2,z706,z5,z6]),(0,[z25,z1,z884,z3,z4,z6]),(0,[z1,z2,z3,z885,z5,z6])],[(0,[z1,z886,z2,z3,z4,z6])],[(0,[z1,z2,z18,z3,z231,z6]),(0,[z1,z2,z18,z3,z6,z236]),(0,[z1,z2,z18,z3,z417,z6]),(0,[z1,z2,z3,z4,z6,z887])],[(0,[z1,z719,z3,z4,z5,z6]),(0,[z1,z2,z3,z888,z4,z5]),(0,[z1,z3,z4,z5,z889,z6]),(0,[z1,z2,z3,z92,z4,z5]),(0,[z1,z227,z3,z4,z84,z6]),(0,[z1,z3,z890,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z891]),(0,[z25,z1,z2,z3,z244,z6])]],
   [[(0,[z24,z2,z3,z357,z5,z6]),(0,[z1,z2,z3,z892,z5,z6]),(0,[z1,z2,z3,z86,z5,z745])],[(0,[z1,z893,z3,z4,z5,z6]),(0,[z90,z91,z2,z3,z4,z5]),(0,[z1,z2,z3,z894,z4,z5]),(0,[z1,z2,z18,z3,z249,z6])],[(0,[z1,z2,z3,z895,z5,z6]),(0,[z24,z25,z2,z3,z174,z6]),(0,[z1,z2,z3,z4,z896,z6]),(0,[z11,z1,z2,z3,z164,z5]),(0,[z1,z2,z3,z897,z4,z6]),(0,[z307,z103,z1,z2,z4,z6])],[(0,[z57,z36,z18,z3,z5,z6]),(0,[z1,z2,z3,z898,z5,z6]),(0,[z1,z2,z3,z5,z6,z899]),(0,[z1,z2,z3,z168,z86,z135])],[(0,[z1,z16,z18,z3,z5,z132]),(0,[z25,z11,z1,z2,z98,z6])],[(0,[z1,z2,z3,z4,z5,z900]),(0,[z1,z2,z901,z3,z5,z6]),(0,[z25,z1,z2,z35,z4,z6]),(0,[z25,z1,z2,z3,z524,z6])],[(0,[z39,z1,z3,z395,z4,z5]),(0,[z1,z2,z3,z640,z6,z28]),(0,[z7,z1,z155,z8,z4,z6]),(0,[z166,z2,z18,z3,z5,z6]),(0,[z412,z25,z11,z1,z2,z6])],[(0,[z1,z2,z3,z902,z4,z5]),(0,[z1,z2,z3,z4,z5,z903]),(0,[z25,z1,z2,z3,z904,z6])],[(0,[z1,z2,z3,z4,z113,z223])],[(0,[z1,z2,z3,z556,z4,z5]),(0,[z1,z16,z35,z3,z4,z132])],[(0,[z1,z2,z3,z905,z4,z6]),(0,[z1,z2,z35,z4,z717,z6]),(0,[z1,z2,z33,z4,z5,z859])],[(0,[z11,z1,z2,z3,z5,z379]),(0,[z1,z2,z3,z4,z906,z6]),(0,[z166,z2,z35,z3,z4,z6]),(0,[z25,z103,z1,z2,z4,z6]),(0,[z1,z2,z18,z3,z6,z272]),(0,[z1,z2,z3,z4,z907,z6])],[(0,[z1,z2,z18,z3,z155,z6])],[(0,[z1,z2,z3,z908,z4,z6]),(0,[z1,z2,z3,z909,z4,z6]),(0,[z63,z1,z2,z3,z155,z4]),(0,[z25,z11,z1,z2,z6,z109])],[(0,[z1,z772,z3,z4,z5,z6]),(0,[z1,z884,z3,z4,z5,z6])],[(0,[z910,z1,z2,z3,z4,z6]),(0,[z1,z2,z911,z3,z5,z6]),(0,[z1,z2,z33,z305,z4,z159])]],
   [[],[(0,[z1,z2,z3,z4,z5,z912]),(0,[z11,z1,z2,z3,z913,z6])],[(0,[z1,z143,z18,z3,z5,z6])],[(0,[z25,z1,z2,z652,z4,z6]),(0,[z1,z2,z3,z4,z914,z6]),(0,[z25,z1,z2,z856,z4,z6]),(0,[z1,z2,z3,z4,z98,z94])],[(0,[z1,z2,z3,z4,z5,z915]),(0,[z2,z3,z4,z5,z711,z6])],[(0,[z63,z2,z3,z191,z4,z5]),(0,[z916,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z917]),(0,[z450,z1,z2,z394,z3,z4]),(0,[z1,z2,z3,z918,z5,z6]),(1,[z1,z3,z4,z710,z6])],[(0,[z1,z143,z35,z3,z4,z6]),(0,[z1,z2,z3,z919,z5,z6])],[(0,[z1,z2,z3,z4,z920,z6]),(0,[z1,z2,z18,z3,z5,z300]),(0,[z1,z2,z3,z4,z921,z6]),(0,[z1,z2,z3,z4,z922,z6]),(0,[z1,z16,z3,z478,z4,z5])],[(0,[z1,z2,z3,z923,z5,z6]),(0,[z91,z2,z35,z3,z4,z17]),(0,[z924,z2,z3,z4,z5,z6]),(0,[z11,z1,z16,z3,z5,z132])],[(0,[z1,z2,z18,z88,z5,z6])],[(0,[z25,z1,z3,z104,z4,z6]),(0,[z101,z25,z1,z3,z71,z6])],[(0,[z1,z2,z3,z5,z6,z925]),(0,[z1,z2,z35,z3,z233,z6]),(0,[z11,z1,z2,z44,z5,z6]),(0,[z1,z2,z3,z239,z4,z6]),(0,[z25,z1,z2,z3,z540,z6])],[(0,[z1,z2,z18,z217,z5,z6]),(0,[z7,z1,z18,z8,z5,z6]),(0,[z25,z11,z1,z42,z2,z6]),(0,[z582,z1,z2,z18,z5,z6]),(0,[z1,z2,z3,z926,z5,z6])],[(0,[z1,z2,z18,z341,z5,z6])],[(0,[z1,z2,z927,z3,z5,z6]),(0,[z1,z2,z3,z928,z4,z6])]],
   [[(0,[z25,z1,z2,z3,z294,z4]),(0,[z1,z2,z3,z484,z117,z6]),(0,[z288,z2,z3,z4,z728,z6]),(0,[z1,z2,z3,z524,z5,z6]),(0,[z1,z2,z3,z4,z929,z6])],[(0,[z1,z312,z2,z3,z395,z4]),(0,[z1,z2,z3,z4,z6,z930]),(0,[z254,z2,z18,z3,z5,z6]),(0,[z25,z11,z1,z2,z6,z159])],[(0,[z1,z2,z3,z82,z6,z28]),(0,[z1,z2,z3,z931,z5,z6]),(0,[z757,z2,z3,z4,z5,z6]),(0,[z932,z1,z2,z3,z4,z6]),(0,[z240,z1,z2,z3,z45,z6]),(0,[z25,z1,z2,z3,z179,z6])],[(0,[z195,z37,z18,z3,z5,z6]),(0,[z1,z2,z3,z376,z6,z28]),(0,[z1,z16,z3,z346,z4,z5])],[(0,[z1,z2,z3,z933,z4,z5]),(0,[z25,z32,z1,z3,z4,z53])],[(0,[z719,z37,z3,z4,z5,z6]),(0,[z112,z1,z2,z3,z335,z5]),(0,[z7,z356,z3,z4,z5,z6]),(0,[z1,z2,z3,z934,z4,z6]),(0,[z11,z1,z2,z35,z120,z6])],[(0,[z356,z2,z3,z155,z4,z6]),(0,[z1,z2,z4,z5,z6,z935]),(0,[z254,z2,z35,z3,z4,z6])],[(0,[z11,z1,z2,z3,z5,z6]),(0,[z1,z3,z936,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z937]),(0,[z1,z175,z2,z29,z3,z6]),(0,[z378,z1,z402,z3,z5,z6])],[(0,[z195,z37,z35,z3,z4,z6]),(0,[z11,z1,z2,z3,z116,z6]),(0,[z1,z2,z3,z190,z4,z5]),(0,[z112,z2,z3,z588,z4,z5]),(0,[z7,z25,z11,z1,z2,z6]),(0,[z63,z1,z2,z35,z3,z4]),(0,[z11,z1,z2,z522,z5,z6])],[(0,[z1,z2,z3,z4,z938,z6])],[(0,[z25,z11,z1,z2,z368,z6])],[(0,[z450,z1,z312,z2,z3,z4])],[(0,[z1,z2,z3,z4,z6,z939]),(0,[z11,z1,z2,z3,z190,z5]),(0,[z1,z2,z3,z4,z6,z940])],[(0,[z175,z2,z3,z191,z4,z6]),(0,[z1,z2,z18,z3,z145,z5])],[],[(0,[z1,z526,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z941,z4,z5]),(0,[z25,z383,z11,z1,z2,z6]),(0,[z1,z2,z3,z942,z5,z6]),(1,[z103,z1,z2,z158,z6])],[(0,[z101,z1,z3,z943,z5,z6]),(0,[z303,z2,z156,z3,z4,z6])],[(0,[z1,z2,z944,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z945])],[(0,[z1,z2,z3,z904,z5,z6]),(0,[z1,z2,z3,z946,z5,z6])],[(0,[z1,z947,z2,z3,z4,z5]),(0,[z11,z1,z2,z5,z6,z134]),(0,[z25,z1,z3,z4,z398,z6])],[(0,[z25,z1,z2,z3,z196,z6]),(0,[z1,z2,z3,z4,z5,z948]),(0,[z1,z2,z192,z3,z97,z6])],[(0,[z25,z1,z2,z3,z4,z58]),(0,[z1,z2,z3,z4,z5,z949]),(0,[z25,z1,z2,z4,z107,z6])],[(0,[z1,z2,z3,z4,z950,z5]),(0,[z1,z2,z3,z4,z6,z951]),(0,[z288,z2,z3,z512,z4,z6]),(0,[z1,z258,z216,z3,z5,z6]),(0,[z25,z1,z2,z3,z4,z802]),(1,[z1,z2,z4,z5,z859])],[(0,[z25,z11,z112,z1,z2,z6]),(0,[z1,z3,z4,z5,z53,z77]),(0,[z32,z1,z3,z4,z5,z830]),(0,[z952,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z729]),(0,[z1,z2,z35,z377,z4,z6]),(0,[z25,z1,z2,z18,z3,z6])],[(0,[z1,z2,z3,z4,z5,z953]),(0,[z1,z954,z3,z4,z5,z6])],[(0,[z955,z1,z2,z3,z4,z6]),(0,[z1,z143,z33,z3,z4,z5]),(0,[z1,z2,z3,z956,z5,z6]),(0,[z1,z2,z3,z4,z497,z6])],[(0,[z228,z2,z3,z148,z5,z6]),(0,[z1,z2,z957,z4,z5,z6]),(0,[z1,z2,z3,z958,z5,z6])],[(0,[z11,z1,z2,z3,z5,z959]),(0,[z1,z2,z3,z158,z6,z788])],[(0,[z11,z57,z36,z3,z5,z6]),(0,[z25,z1,z960,z3,z4,z6]),(0,[z1,z2,z158,z6,z392,z28])],[(0,[z11,z1,z2,z3,z5,z961]),(0,[z25,z1,z2,z401,z4,z6]),(0,[z2,z33,z4,z5,z547,z159])]],
   [[(0,[z11,z1,z312,z2,z3,z6]),(0,[z1,z2,z3,z5,z6,z962]),(0,[z1,z2,z3,z5,z6,z134])],[(0,[z103,z1,z2,z4,z5,z6]),(0,[z10,z1,z2,z3,z489,z6]),(0,[z1,z2,z3,z54,z5,z329])],[(0,[z1,z64,z535,z4,z5,z6]),(0,[z103,z1,z2,z148,z5,z6]),(0,[z1,z2,z3,z4,z98,z247])],[(0,[z1,z3,z4,z5,z963,z6]),(0,[z1,z2,z3,z964,z5,z6]),(0,[z25,z11,z103,z1,z2,z6]),(0,[z307,z1,z2,z3,z152,z6])],[(0,[z356,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z29,z3,z6]),(0,[z1,z2,z3,z965,z4,z5]),(0,[z1,z2,z3,z145,z4,z5]),(0,[z307,z25,z1,z2,z4,z6])],[(0,[z11,z1,z2,z607,z5,z6]),(0,[z1,z2,z3,z943,z5,z6]),(0,[z1,z2,z35,z3,z335,z6]),(0,[z1,z2,z3,z966,z4,z6])],[(0,[z1,z3,z395,z104,z4,z5]),(0,[z32,z166,z3,z4,z5,z53]),(0,[z1,z2,z35,z3,z4,z833])],[(0,[z1,z312,z3,z104,z4,z6]),(0,[z25,z11,z1,z2,z23,z6]),(0,[z1,z2,z3,z967,z5,z6])],[(0,[z1,z2,z3,z968,z4,z5]),(0,[z1,z2,z35,z3,z190,z4]),(0,[z25,z11,z1,z2,z70,z6]),(0,[z25,z11,z1,z469,z2,z6])],[(0,[z57,z36,z3,z4,z5,z58]),(0,[z1,z2,z3,z550,z4,z5]),(0,[z1,z3,z969,z4,z5,z6]),(0,[z112,z2,z3,z644,z4,z5]),(0,[z1,z2,z35,z3,z345,z6]),(0,[z1,z2,z3,z970,z5,z6])],[(0,[z1,z16,z3,z4,z5,z96]),(0,[z1,z3,z4,z5,z830,z132]),(0,[z254,z2,z33,z3,z4,z5]),(0,[z1,z2,z3,z4,z747,z6])],[(0,[z57,z36,z35,z3,z4,z6]),(0,[z1,z2,z3,z395,z4,z5]),(0,[z971,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z972,z5,z6]),(0,[z25,z1,z143,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z1,z2,z35,z3,z54,z109])],[(0,[z1,z2,z399,z3,z395,z5]),(0,[z1,z2,z638,z3,z5,z6]),(0,[z25,z166,z2,z3,z4,z6]),(0,[z1,z2,z35,z3,z122,z6]),(0,[z1,z2,z4,z5,z859,z6])],[(0,[z2,z3,z4,z5,z59,z300]),(0,[z14,z2,z404,z4,z5,z6]),(0,[z1,z143,z3,z4,z5,z59]),(0,[z973,z2,z3,z4,z5,z6]),(0,[z1,z2,z974,z3,z4,z6])],[(0,[z1,z2,z3,z975,z5,z6]),(0,[z1,z2,z3,z976,z5,z6]),(0,[z25,z1,z2,z3,z550,z4]),(0,[z1,z2,z3,z977,z5,z6]),(0,[z1,z2,z3,z4,z978,z5]),(0,[z1,z2,z3,z54,z5,z546])],[(0,[z1,z2,z3,z4,z5,z181]),(0,[z1,z2,z3,z294,z45,z5]),(1,[z2,z3,z4,z728,z6]),(0,[z91,z2,z3,z4,z5,z711]),(0,[z228,z2,z287,z3,z5,z6]),(0,[z25,z1,z2,z4,z178,z6]),(0,[z1,z2,z3,z5,z6,z745])]],
   [[(0,[z25,z11,z1,z27,z2,z6])],[(0,[z1,z2,z3,z979,z5,z6]),(0,[z265,z2,z3,z4,z223,z117])],[(0,[z25,z1,z2,z3,z336,z6]),(0,[z1,z2,z3,z4,z728,z6]),(0,[z1,z2,z3,z4,z759,z6]),(0,[z11,z1,z2,z3,z305,z6]),(0,[z1,z33,z4,z5,z398,z159]),(1,[z1,z2,z3,z5,z745])],[(0,[z1,z2,z3,z980,z5,z6]),(0,[z1,z27,z3,z145,z4,z84]),(0,[z176,z25,z11,z1,z2,z6]),(1,[z25,z1,z2,z127,z6])],[(0,[z318,z2,z3,z4,z5,z6]),(0,[z39,z450,z1,z3,z4,z5]),(0,[z1,z2,z35,z4,z187,z6]),(0,[z73,z25,z11,z1,z2,z6]),(0,[z25,z11,z1,z2,z4,z6])],[(0,[z1,z2,z3,z4,z981,z6]),(0,[z25,z11,z1,z402,z2,z6]),(0,[z25,z11,z1,z2,z6,z94]),(0,[z1,z2,z3,z5,z6,z406])],[(0,[z14,z2,z18,z23,z5,z6]),(0,[z982,z1,z2,z3,z4,z6])],[],[(0,[z25,z11,z1,z2,z158,z6])],[(0,[z39,z1,z3,z4,z5,z6]),(0,[z25,z1,z2,z638,z3,z6]),(0,[z1,z42,z3,z4,z43,z6]),(0,[z1,z2,z3,z179,z5,z6])],[(0,[z1,z2,z33,z179,z5,z159]),(0,[z73,z1,z2,z4,z74,z272])],[(0,[z14,z104,z23,z4,z5,z6]),(0,[z14,z2,z399,z23,z5,z6]),(0,[z1,z2,z3,z4,z983,z6]),(0,[z1,z984,z3,z4,z5,z6])],[(0,[z254,z2,z3,z4,z5,z59]),(0,[z25,z11,z1,z2,z54,z6]),(0,[z1,z2,z3,z985,z5,z6])],[(0,[z1,z2,z3,z986,z5,z6]),(0,[z1,z2,z3,z54,z327,z5]),(0,[z63,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z542,z6]),(0,[z1,z42,z3,z194,z4,z6]),(0,[z73,z1,z2,z18,z5,z74]),(0,[z103,z1,z2,z54,z5,z6])],[(0,[z1,z2,z3,z4,z987,z6])],[(0,[z1,z2,z3,z988,z5,z6]),(0,[z11,z1,z2,z5,z184,z6])]],
   [[(0,[z1,z2,z35,z3,z4,z300]),(0,[z1,z2,z3,z989,z5,z6]),(0,[z1,z143,z3,z4,z5,z132]),(0,[z25,z1,z2,z3,z4,z720]),(0,[z1,z3,z4,z5,z6,z990]),(0,[z380,z2,z3,z512,z4,z6])],[(0,[z1,z2,z3,z4,z223,z28]),(0,[z25,z1,z2,z545,z4,z6])],[(0,[z1,z2,z991,z3,z5,z6]),(0,[z112,z526,z3,z4,z5,z59]),(0,[z103,z1,z2,z71,z5,z6]),(0,[z1,z2,z35,z3,z381,z6])],[(0,[z1,z64,z3,z556,z4,z5]),(0,[z1,z2,z3,z305,z540,z6])],[(0,[z7,z191,z8,z4,z5,z6]),(0,[z11,z871,z2,z3,z5,z6]),(0,[z25,z11,z1,z2,z3,z6]),(0,[z25,z11,z1,z2,z350,z6])],[(0,[z992,z1,z2,z4,z5,z6]),(0,[z1,z312,z2,z18,z3,z6]),(0,[z7,z1,z35,z8,z4,z6])],[(0,[z73,z1,z2,z4,z5,z74]),(0,[z103,z1,z2,z3,z158,z6])],[(0,[z1,z2,z993,z3,z4,z6]),(0,[z11,z1,z2,z3,z994,z6]),(0,[z1,z2,z222,z3,z6,z28])],[(0,[z25,z11,z1,z2,z86,z6])],[(0,[z1,z2,z3,z4,z995,z6]),(0,[z1,z2,z18,z3,z556,z5]),(0,[z1,z64,z4,z5,z453,z6]),(0,[z25,z1,z2,z18,z35,z6]),(0,[z1,z2,z3,z305,z179,z6])],[(0,[z1,z2,z3,z4,z996,z6]),(0,[z80,z2,z35,z3,z148,z6])],[(0,[z1,z2,z3,z997,z5,z6]),(0,[z1,z2,z3,z4,z5,z998]),(0,[z11,z103,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z999,z6]),(0,[z1,z2,z4,z5,z6,z1000])],[(0,[z11,z265,z2,z3,z117,z6]),(0,[z1,z2,z3,z150,z113,z6])],[(0,[z1,z496,z3,z4,z5,z6]),(0,[z356,z2,z18,z3,z5,z6])],[(0,[z11,z1,z2,z513,z5,z6]),(0,[z1,z496,z33,z4,z5,z159])],[(0,[z1,z2,z3,z4,z1001,z6]),(0,[z103,z1,z2,z4,z84,z6]),(0,[z254,z2,z3,z4,z5,z132]),(0,[z11,z1,z2,z489,z5,z6])]],
   [[],[(0,[z1,z1002,z3,z4,z5,z6]),(0,[z25,z11,z1,z2,z178,z6]),(0,[z1,z2,z18,z3,z5,z900])],[(0,[z1,z2,z3,z1003,z4,z5]),(0,[z1,z15,z2,z35,z3,z6]),(0,[z112,z2,z3,z4,z5,z711]),(0,[z1,z2,z3,z151,z4,z6]),(0,[z1,z2,z3,z1004,z4,z6])],[(0,[z14,z25,z11,z1,z2,z6]),(0,[z1,z2,z88,z746,z5,z6])],[(0,[z1,z2,z3,z1005,z5,z6]),(0,[z25,z1,z2,z127,z5,z6]),(0,[z1,z2,z3,z61,z122,z6])],[(0,[z1,z2,z3,z260,z4,z6]),(0,[z103,z1,z2,z113,z5,z6]),(0,[z1,z2,z3,z60,z61,z335])],[(0,[z1,z2,z3,z1006,z5,z6])],[(0,[z2,z726,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z1007,z6]),(0,[z1,z2,z18,z3,z92,z5])],[(0,[z1,z2,z18,z3,z5,z181]),(0,[z91,z2,z3,z4,z5,z430])],[(0,[z1,z2,z3,z4,z6,z1008]),(0,[z1,z16,z2,z3,z335,z5]),(0,[z1,z2,z18,z33,z5,z159]),(0,[z25,z1,z2,z97,z4,z6])],[(0,[z1,z399,z3,z104,z5,z6]),(0,[z25,z1,z2,z3,z190,z4]),(0,[z25,z11,z1,z2,z6,z17]),(0,[z11,z1,z2,z133,z5,z6]),(0,[z11,z1,z2,z3,z6,z135])],[(0,[z11,z1,z3,z104,z5,z6]),(0,[z25,z575,z1,z2,z4,z6]),(0,[z103,z1,z2,z18,z5,z6]),(0,[z1,z2,z3,z86,z5,z268])],[(0,[z1,z2,z3,z1009,z4,z6]),(0,[z1,z2,z3,z1010,z4,z6]),(0,[z1,z2,z3,z45,z152,z6]),(0,[z1,z2,z3,z168,z86,z5])],[(0,[z11,z1,z2,z3,z260,z6]),(0,[z318,z2,z18,z3,z5,z6]),(0,[z103,z1,z2,z4,z98,z6])],[(0,[z1,z2,z35,z33,z4,z159])],[(0,[z1,z2,z3,z196,z123,z6]),(0,[z1011,z1,z2,z3,z5,z6]),(0,[z25,z1,z2,z4,z717,z6]),(0,[z1,z2,z33,z4,z497,z159])]],
   [[(0,[z1012,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z155,z4,z6])],[(0,[z1,z2,z3,z1013,z5,z6]),(0,[z34,z1,z3,z194,z4,z6])],[(0,[z1,z2,z3,z4,z5,z1014]),(0,[z307,z1,z2,z3,z113,z6])],[(0,[z1,z2,z1015,z3,z4,z6]),(0,[z1,z2,z3,z4,z1016,z6]),(0,[z25,z1,z2,z3,z1017,z6])],[(0,[z1,z2,z1018,z3,z5,z6]),(0,[z1,z27,z3,z4,z84,z6]),(0,[z11,z32,z1,z3,z5,z53]),(0,[z448,z1,z2,z3,z4,z331]),(0,[z1,z2,z35,z252,z4,z6])],[(0,[z1,z2,z3,z4,z140,z6]),(0,[z1,z76,z35,z3,z19,z6]),(0,[z11,z1,z2,z222,z5,z6])],[(0,[z1,z2,z3,z1019,z4,z5]),(0,[z1,z2,z3,z4,z113,z164]),(0,[z32,z254,z3,z4,z5,z53]),(0,[z1,z2,z1020,z3,z4,z6])],[(0,[z39,z1,z399,z3,z5,z6]),(0,[z25,z11,z91,z1,z2,z6]),(0,[z1,z2,z3,z4,z6,z1021]),(0,[z1,z42,z3,z4,z710,z6]),(0,[z11,z1022,z1,z2,z3,z5]),(0,[z11,z1,z3,z5,z398,z6])],[(0,[z1,z2,z3,z4,z913,z6]),(0,[z11,z1,z2,z3,z81,z6]),(0,[z7,z356,z8,z4,z5,z6]),(0,[z101,z1,z35,z3,z71,z6]),(0,[z11,z1,z2,z213,z5,z6]),(0,[z73,z11,z1,z2,z5,z74]),(0,[z1,z2,z3,z4,z1023,z6]),(0,[z1,z2,z3,z60,z4,z358])],[(0,[z1,z2,z3,z4,z5,z1024]),(0,[z1,z1025,z2,z3,z5,z6]),(0,[z11,z1,z2,z18,z5,z6]),(0,[z25,z1,z2,z18,z178,z6]),(0,[z1,z1026,z3,z4,z5,z6])],[(0,[z1,z2,z18,z3,z395,z5]),(0,[z1,z2,z3,z4,z1027,z6]),(0,[z1028,z1,z2,z3,z4,z5]),(0,[z240,z103,z1,z2,z5,z6])],[(0,[z1,z3,z4,z5,z1029,z6]),(0,[z1,z2,z3,z5,z6,z1030]),(0,[z63,z1,z175,z2,z3,z4]),(0,[z333,z25,z11,z1,z2,z6])],[(0,[z32,z1,z3,z4,z5,z430]),(0,[z1,z2,z3,z1031,z5,z6]),(0,[z25,z254,z2,z3,z4,z6]),(0,[z1,z2,z3,z44,z6,z28])],[(0,[z57,z3,z567,z4,z5,z6]),(0,[z303,z2,z3,z4,z117,z6])],[(0,[z1,z2,z3,z4,z1032,z6])],[(0,[z25,z195,z37,z3,z4,z6]),(0,[z1,z2,z1033,z3,z4,z6]),(0,[z1,z2,z29,z3,z5,z6]),(0,[z1,z2,z3,z193,z113,z6]),(0,[z1,z2,z3,z5,z6,z788])]],
   [[(0,[z1,z2,z3,z4,z1034,z6])],[(0,[z25,z1,z2,z3,z233,z6]),(0,[z573,z11,z1,z2,z5,z6]),(0,[z25,z1,z2,z3,z1035,z6])],[(0,[z25,z1,z2,z3,z4,z300]),(0,[z1,z3,z943,z19,z5,z6]),(0,[z1,z2,z35,z253,z4,z6])],[(0,[z1,z2,z3,z1036,z5,z6]),(0,[z1,z2,z3,z4,z1037,z6]),(0,[z1,z2,z3,z4,z1038,z6])],[(0,[z1,z2,z3,z1039,z4,z5]),(0,[z1,z2,z3,z4,z1040,z6]),(0,[z1,z2,z3,z1041,z4,z6]),(0,[z25,z11,z1,z2,z35,z6]),(0,[z25,z1,z2,z88,z4,z6]),(0,[z1,z2,z3,z525,z6,z28])],[(0,[z1,z2,z3,z1042,z4,z5]),(0,[z11,z1,z2,z3,z223,z5]),(0,[z7,z1,z1043,z4,z5,z6]),(0,[z11,z1,z2,z35,z133,z6])],[(0,[z14,z2,z419,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1044]),(0,[z11,z1,z2,z3,z5,z58]),(0,[z1,z496,z18,z3,z5,z6])],[(0,[z1,z2,z35,z440,z4,z6]),(0,[z11,z1,z2,z3,z214,z6]),(0,[z73,z1,z2,z235,z4,z5])],[(0,[z25,z1,z2,z341,z4,z6]),(0,[z318,z2,z33,z4,z5,z159])],[(0,[z25,z1,z2,z562,z4,z6]),(0,[z25,z1,z2,z4,z6,z236]),(0,[z1,z2,z35,z3,z958,z6]),(0,[z1045,z1,z2,z4,z5,z6])],[(0,[z25,z1,z2,z209,z4,z6])],[(0,[z1,z526,z18,z3,z5,z6]),(0,[z1,z2,z3,z4,z30,z6])],[(0,[z25,z91,z2,z3,z4,z17]),(0,[z1,z2,z3,z5,z6,z1046])],[(0,[z1,z2,z3,z4,z855,z6])],[(0,[z14,z2,z35,z23,z4,z6]),(0,[z91,z2,z3,z114,z4,z5]),(0,[z356,z64,z3,z4,z5,z6]),(0,[z1,z2,z3,z540,z497,z6])],[(0,[z1,z1047,z2,z3,z5,z6]),(0,[z119,z1,z2,z3,z5,z368])]],
   [[(0,[z1,z2,z3,z4,z1048,z6]),(0,[z1,z2,z1049,z3,z4,z6]),(0,[z1,z2,z3,z1050,z5,z6]),(0,[z1,z526,z35,z3,z4,z6]),(0,[z1,z2,z18,z5,z6,z392]),(0,[z130,z1,z2,z3,z4,z358]),(1,[z1,z2,z4,z717,z6]),(0,[z1,z2,z3,z612,z6,z28])],[(0,[z1,z1051,z3,z4,z5,z6]),(0,[z103,z1,z2,z174,z5,z6]),(0,[z1,z2,z1052,z3,z4,z6]),(0,[z1,z2,z3,z1053,z4,z6]),(0,[z1,z2,z3,z1054,z4,z5]),(0,[z1,z1055,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1056,z4,z6]),(1,[z1,z3,z943,z5,z6])],[(0,[z1,z2,z35,z3,z168,z86])],[],[(0,[z1,z2,z3,z196,z231,z6]),(0,[z1,z2,z3,z233,z140,z6]),(0,[z11,z1,z2,z672,z5,z6]),(0,[z1,z2,z3,z822,z5,z6])],[(0,[z1,z16,z3,z4,z5,z320]),(0,[z1,z2,z3,z1057,z4,z5]),(0,[z1058,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z385,z5,z6]),(0,[z25,z1,z496,z3,z4,z6]),(0,[z1,z2,z1059,z3,z5,z6])],[(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z2,z3,z4,z5,z870]),(0,[z1,z2,z18,z3,z497,z6]),(0,[z1,z2,z3,z775,z4,z5])],[(0,[z1,z2,z3,z1061,z4,z6]),(0,[z25,z11,z1,z2,z148,z6]),(0,[z1,z2,z3,z1062,z5,z6]),(0,[z73,z318,z2,z3,z4,z5])],[(0,[z1,z2,z3,z336,z231,z6]),(0,[z246,z2,z3,z148,z5,z6]),(0,[z1,z1063,z2,z3,z5,z6]),(0,[z1,z2,z1064,z3,z5,z6])],[(0,[z1,z2,z3,z1065,z5,z6]),(0,[z25,z1,z76,z3,z19,z6]),(0,[z318,z3,z4,z5,z398,z6])],[(0,[z7,z1,z419,z4,z5,z6]),(0,[z11,z1,z143,z3,z5,z6]),(0,[z1,z2,z3,z1066,z4,z6]),(0,[z1,z2,z3,z158,z489,z6])],[(0,[z11,z166,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z1067,z6]),(0,[z25,z11,z1,z2,z358,z6]),(0,[z1,z3,z4,z5,z6,z1068]),(0,[z1,z2,z3,z4,z1069,z6]),(0,[z25,z1070,z2,z3,z4,z6]),(0,[z1,z2,z1071,z3,z4,z6]),(0,[z103,z1,z2,z86,z5,z6])],[(0,[z1,z2,z3,z125,z4,z5]),(0,[z1,z2,z3,z1072,z5,z6])],[(0,[z14,z2,z394,z23,z4,z6]),(0,[z101,z25,z11,z1,z2,z6]),(0,[z11,z1,z2,z473,z5,z6]),(0,[z25,z1,z2,z3,z4,z821])]],
   [[(0,[z25,z11,z1,z2,z6,z546]),(0,[z1,z1073,z3,z4,z5,z6])],[(0,[z1,z139,z64,z4,z140,z6]),(0,[z1,z2,z3,z4,z1074,z6])],[(0,[z1,z2,z3,z1075,z5,z6]),(0,[z11,z1,z2,z65,z5,z6])],[(0,[z274,z37,z3,z4,z5,z6]),(0,[z307,z25,z11,z1,z2,z6]),(0,[z361,z1,z3,z437,z5,z6]),(0,[z2,z3,z540,z5,z547,z6]),(0,[z1,z2,z3,z260,z524,z6])],[(0,[z25,z1,z2,z210,z4,z6])],[(0,[z1,z2,z18,z3,z294,z5]),(0,[z356,z2,z35,z3,z4,z6]),(0,[z1,z3,z4,z5,z710,z6]),(0,[z25,z11,z1,z2,z43,z6]),(0,[z1,z2,z18,z746,z5,z6]),(0,[z1,z2,z18,z5,z6,z326]),(0,[z1,z2,z3,z61,z204,z4])],[(0,[z11,z1,z2,z652,z5,z6]),(0,[z1076,z1,z2,z3,z5,z6]),(0,[z11,z1,z42,z3,z43,z6]),(0,[z1,z2,z3,z4,z1077,z6])],[(0,[z318,z2,z3,z540,z5,z6])],[],[(1,[z2,z3,z730,z5,z6])],[(0,[z1,z2,z3,z45,z576,z6]),(0,[z1,z2,z3,z1078,z5,z6]),(0,[z25,z1,z2,z3,z335,z6])],[(0,[z1,z143,z3,z60,z4,z5]),(0,[z1,z2,z3,z4,z5,z830])],[(0,[z1,z2,z3,z730,z5,z6]),(0,[z1,z2,z3,z294,z4,z5]),(0,[z1,z2,z3,z4,z164,z5]),(0,[z166,z3,z4,z5,z53,z6]),(0,[z25,z25,z11,z1,z2,z6])],[(0,[z1,z2,z35,z3,z125,z4]),(0,[z1,z2,z3,z1079,z4,z5]),(0,[z257,z25,z11,z1,z2,z6])],[(0,[z1,z2,z3,z4,z1080,z6]),(0,[z91,z2,z3,z4,z5,z459]),(0,[z1,z2,z3,z233,z5,z6]),(0,[z25,z1,z2,z3,z345,z6]),(0,[z1,z2,z35,z131,z4,z6])],[]],
   [[(0,[z25,z11,z195,z1,z2,z6]),(0,[z1,z2,z35,z3,z4,z181]),(0,[z25,z80,z2,z3,z148,z6]),(0,[z1,z2,z3,z1081,z5,z6]),(0,[z25,z11,z1,z2,z489,z6]),(0,[z25,z1,z2,z289,z4,z6]),(0,[z25,z1,z2,z3,z54,z109])],[(0,[z103,z1,z2,z4,z70,z6]),(0,[z25,z1,z2,z3,z122,z6])],[(0,[z1,z2,z3,z4,z1082,z6]),(0,[z112,z438,z2,z3,z4,z5])],[(0,[z254,z2,z3,z4,z5,z300]),(0,[z211,z36,z3,z4,z5,z6]),(0,[z25,z11,z110,z1,z2,z6]),(0,[z171,z2,z3,z174,z5,z6]),(0,[z1083,z2,z3,z4,z5,z6]),(0,[z25,z11,z11,z1,z2,z6])],[(0,[z1,z3,z1043,z4,z5,z6]),(0,[z1,z2,z18,z3,z30,z6])],[(0,[z1,z2,z3,z4,z5,z379]),(0,[z39,z1,z18,z3,z5,z6]),(0,[z1,z42,z18,z3,z43,z6]),(0,[z1,z2,z3,z4,z1084,z6]),(0,[z818,z1,z2,z3,z4,z5]),(0,[z318,z2,z35,z3,z4,z6]),(0,[z73,z1,z2,z35,z4,z74]),(0,[z1,z1085,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1086,z6]),(0,[z1,z2,z3,z336,z123,z6]),(0,[z1,z3,z540,z5,z398,z6])],[(0,[z2,z3,z191,z4,z5,z6]),(0,[z1,z2,z3,z92,z5,z28]),(0,[z1087,z1,z2,z3,z4,z5])],[(0,[z25,z11,z80,z1,z2,z6]),(0,[z1,z2,z3,z4,z1088,z5]),(0,[z1,z2,z3,z4,z6,z1089]),(0,[z1,z2,z1090,z4,z5,z6])],[],[(0,[z1091,z1,z2,z3,z5,z6]),(0,[z1,z139,z64,z4,z5,z6]),(0,[z356,z175,z2,z3,z4,z6]),(0,[z254,z2,z3,z60,z4,z5]),(0,[z1,z2,z18,z88,z6,z236])],[(0,[z1,z27,z3,z4,z164,z84]),(0,[z11,z1,z2,z3,z151,z6])],[(0,[z1,z16,z3,z4,z682,z5])],[(0,[z1,z2,z3,z1092,z5,z6]),(0,[z636,z1,z2,z18,z5,z6]),(0,[z73,z1,z2,z5,z74,z406]),(0,[z1,z2,z513,z3,z113,z6])],[(0,[z277,z37,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1093,z5]),(0,[z11,z1,z2,z499,z5,z6]),(0,[z573,z1,z2,z35,z4,z6]),(0,[z1,z2,z3,z1094,z5,z6])],[(0,[z1,z2,z3,z4,z1095,z6]),(0,[z1,z2,z3,z4,z5,z1096]),(0,[z63,z1,z2,z18,z3,z5]),(0,[z1,z2,z3,z4,z5,z1097])]],
   [[(0,[z1,z2,z399,z394,z3,z6]),(0,[z1,z3,z4,z5,z1098,z6]),(0,[z1,z2,z3,z1099,z4,z6]),(0,[z1,z2,z3,z155,z556,z4]),(0,[z1,z1100,z2,z3,z5,z6]),(0,[z257,z1,z2,z3,z5,z546]),(0,[z1,z2,z18,z311,z5,z6]),(0,[z1,z496,z3,z540,z5,z6])],[(0,[z112,z2,z3,z4,z5,z59])],[(0,[z1,z2,z1101,z4,z5,z6]),(0,[z57,z654,z3,z4,z5,z6]),(0,[z1,z2,z3,z1102,z5,z6]),(0,[z1,z2,z18,z35,z88,z6]),(0,[z1,z2,z533,z3,z45,z6])],[(0,[z1,z2,z3,z1103,z5,z6]),(0,[z39,z1,z15,z3,z5,z6]),(0,[z1,z1104,z3,z4,z5,z6]),(0,[z1,z2,z3,z1105,z5,z6]),(0,[z32,z1,z2,z3,z4,z417]),(0,[z240,z11,z1,z2,z5,z6]),(0,[z2,z3,z4,z5,z6,z1106]),(0,[z1,z317,z405,z3,z4,z6]),(0,[z1,z2,z35,z3,z6,z406])],[(0,[z1,z2,z3,z1107,z5,z6]),(0,[z1,z2,z3,z1108,z5,z6])],[(0,[z1109,z1,z2,z3,z5,z6]),(0,[z1,z15,z2,z3,z395,z5]),(0,[z1,z2,z88,z5,z6,z134])],[(0,[z1,z1110,z3,z4,z5,z6]),(0,[z1,z2,z133,z5,z801,z6]),(0,[z1,z2,z746,z120,z5,z6]),(0,[z1,z2,z18,z3,z1069,z6])],[(0,[z1,z2,z1111,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1112]),(0,[z1,z2,z3,z19,z214,z6]),(0,[z25,z1,z2,z3,z381,z6]),(0,[z11,z1,z2,z3,z6,z236])],[(0,[z1,z2,z3,z400,z6,z28])],[(0,[z25,z1,z2,z3,z4,z879]),(0,[z1,z2,z3,z5,z6,z1113])],[(0,[z25,z1,z2,z217,z4,z6]),(0,[z25,z1,z1114,z2,z3,z4]),(0,[z1,z2,z3,z1115,z4,z6])],[],[(0,[z1116,z2,z3,z4,z5,z6])],[(0,[z1,z2,z35,z3,z1094,z6])],[(0,[z14,z2,z395,z23,z4,z5]),(0,[z1,z2,z33,z645,z4,z5]),(0,[z1,z496,z35,z3,z4,z6])],[(0,[z25,z11,z1,z2,z19,z6]),(0,[z1,z2,z4,z5,z717,z6])]],
   [[(0,[z11,z1,z2,z3,z239,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z60,z4,z442]),(0,[z1,z2,z3,z5,z6,z1117])],[(0,[z14,z39,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z116,z6]),(0,[z25,z11,z284,z1,z2,z6]),(0,[z1,z2,z33,z4,z5,z159]),(0,[z1,z2,z3,z61,z775,z4])],[(0,[z1,z2,z18,z3,z550,z5]),(1,[z2,z3,z4,z5,z711]),(0,[z25,z1,z2,z528,z4,z6]),(0,[z11,z1,z2,z3,z768,z6]),(0,[z103,z1,z2,z35,z4,z6])],[(0,[z25,z11,z1,z36,z2,z6]),(0,[z14,z15,z2,z23,z5,z6]),(0,[z2,z3,z4,z728,z117,z6]),(0,[z11,z1,z2,z3,z125,z5]),(0,[z449,z2,z3,z357,z5,z6]),(0,[z25,z1,z2,z18,z88,z6]),(0,[z1,z2,z3,z1118,z5,z6])],[(0,[z1,z2,z1119,z4,z5,z6]),(0,[z1,z2,z18,z3,z164,z5]),(1,[z11,z1,z2,z239,z6])],[(0,[z1,z2,z35,z3,z4,z223]),(0,[z1,z2,z3,z4,z5,z711]),(0,[z1,z1120,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1121,z4,z5]),(0,[z1,z1122,z2,z3,z5,z6]),(0,[z1,z2,z3,z1123,z4,z5])],[(0,[z57,z36,z3,z4,z5,z300])],[(0,[z1124,z1,z2,z3,z4,z6]),(0,[z25,z1,z526,z3,z4,z6]),(0,[z318,z2,z33,z3,z4,z5])],[(0,[z16,z37,z3,z4,z5,z59]),(0,[z450,z1,z2,z399,z3,z5]),(0,[z1,z1125,z3,z4,z5,z6]),(0,[z1,z139,z64,z233,z5,z6]),(0,[z2,z3,z4,z5,z1126,z6])],[(0,[z1,z2,z3,z1127,z5,z6]),(0,[z1,z2,z18,z691,z5,z6]),(0,[z1,z2,z3,z5,z1128,z6]),(0,[z11,z1,z2,z3,z60,z61]),(0,[z1,z2,z3,z615,z6,z28])],[(0,[z450,z1,z2,z35,z3,z4]),(0,[z575,z1,z2,z18,z5,z6]),(0,[z288,z2,z3,z4,z70,z6]),(0,[z7,z1,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1129]),(0,[z11,z254,z2,z3,z5,z6])],[(0,[z1,z37,z3,z4,z5,z58]),(0,[z24,z2,z3,z730,z5,z6]),(0,[z526,z3,z4,z5,z59,z6]),(0,[z1,z2,z1043,z4,z5,z6]),(0,[z1,z76,z3,z943,z5,z6])],[(0,[z101,z1,z3,z71,z5,z6]),(0,[z1,z27,z3,z381,z84,z6]),(0,[z1,z2,z239,z88,z4,z6]),(0,[z1,z2,z1130,z3,z4,z6])],[(0,[z11,z195,z37,z3,z5,z6]),(0,[z63,z1,z2,z638,z3,z5]),(0,[z25,z11,z1,z139,z2,z6])]],
   [[(0,[z1,z27,z18,z3,z84,z6]),(0,[z25,z11,z1,z2,z193,z6])],[(0,[z288,z25,z11,z1,z2,z6]),(0,[z1,z2,z18,z3,z140,z6]),(0,[z1131,z2,z3,z4,z5,z6]),(0,[z1,z2,z1132,z3,z5,z6])],[(0,[z11,z1,z2,z3,z98,z100])],[(0,[z1,z2,z3,z4,z5,z1133]),(0,[z1,z2,z3,z4,z6,z1134]),(0,[z1,z2,z3,z381,z84,z6]),(0,[z25,z1,z2,z33,z4,z159])],[(0,[z1,z394,z3,z104,z4,z6]),(0,[z11,z1,z2,z3,z123,z6]),(0,[z1,z2,z18,z3,z1023,z6]),(0,[z25,z973,z2,z3,z4,z6]),(0,[z1,z2,z35,z3,z127,z6]),(0,[z1,z2,z229,z3,z4,z516]),(0,[z1,z2,z3,z762,z5,z6]),(0,[z1,z2,z3,z1135,z5,z6])],[(0,[z25,z11,z265,z1,z2,z6]),(0,[z1,z2,z35,z4,z6,z392])],[(0,[z1,z2,z3,z1136,z5,z6]),(0,[z1,z1137,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1138,z6]),(0,[z25,z11,z1,z2,z8,z6])],[(0,[z1,z2,z3,z4,z5,z959]),(0,[z2,z3,z4,z497,z547,z6])],[(0,[z7,z1,z3,z4,z5,z58]),(0,[z14,z11,z2,z23,z5,z6]),(0,[z112,z2,z3,z4,z5,z108])],[(0,[z1,z2,z3,z4,z5,z961]),(0,[z265,z2,z3,z4,z117,z6]),(0,[z1139,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1140,z6]),(0,[z2,z3,z305,z4,z547,z6])],[(0,[z1,z2,z3,z4,z1141,z5]),(0,[z1,z2,z3,z1142,z4,z6]),(0,[z25,z11,z1,z2,z59,z6])],[],[(0,[z195,z679,z3,z4,z5,z6]),(0,[z450,z1,z15,z2,z3,z5]),(0,[z25,z11,z1,z2,z117,z6]),(0,[z11,z91,z2,z3,z5,z17]),(0,[z1,z2,z3,z5,z1143,z6]),(0,[z1144,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1145,z6]),(0,[z1146,z2,z3,z4,z5,z6]),(0,[z1147,z1,z2,z3,z4,z5]),(0,[z1148,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1149,z5,z6]),(0,[z1,z2,z3,z4,z6,z1150]),(0,[z25,z1,z2,z87,z178,z6]),(0,[z1,z2,z3,z45,z113,z6])],[(0,[z1,z654,z3,z4,z5,z53])]],
   [[(0,[z1,z2,z3,z148,z81,z6]),(0,[z25,z1,z2,z127,z4,z6])],[(0,[z1,z2,z3,z1151,z5,z6]),(0,[z1,z2,z3,z45,z684,z6]),(0,[z11,z1,z2,z35,z3,z6]),(0,[z11,z1,z2,z239,z120,z6]),(0,[z25,z1,z2,z3,z1152,z6]),(0,[z1,z2,z35,z3,z6,z134])],[(0,[z1,z496,z33,z3,z4,z5]),(0,[z1,z3,z179,z5,z398,z6])],[(0,[z1070,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z863]),(0,[z119,z25,z11,z1,z2,z6]),(0,[z25,z11,z1,z2,z61,z6]),(0,[z1,z2,z35,z4,z6,z491])],[(0,[z1,z2,z3,z1153,z5,z6]),(0,[z25,z636,z1,z2,z4,z6]),(0,[z1,z2,z3,z60,z61,z122])],[(0,[z1154,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1155,z6])],[(0,[z2,z29,z3,z191,z5,z6]),(0,[z637,z25,z11,z1,z2,z6]),(0,[z1,z2,z3,z97,z6,z28])],[(0,[z91,z37,z3,z4,z5,z53]),(1,[z1,z2,z746,z5,z6]),(0,[z637,z1,z2,z3,z4,z94])],[(0,[z1,z2,z3,z381,z5,z6]),(0,[z1,z317,z3,z4,z84,z6])],[(0,[z1,z1156,z3,z4,z5,z6]),(0,[z1,z143,z3,z4,z5,z53])],[(0,[z1,z2,z18,z3,z5,z6]),(0,[z1,z1157,z3,z4,z5,z6]),(0,[z1,z2,z3,z1158,z5,z6]),(0,[z1159,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1160,z5,z6]),(0,[z1,z3,z4,z497,z398,z6])],[(0,[z1,z2,z3,z4,z1161,z6]),(0,[z1,z3,z71,z943,z5,z6])],[(0,[z1,z2,z3,z4,z1162,z5]),(0,[z2,z3,z4,z1163,z5,z6]),(0,[z1,z76,z3,z19,z30,z6]),(0,[z1,z2,z35,z3,z67,z6]),(0,[z1,z3,z305,z4,z398,z6])],[(0,[z39,z1,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z1164,z6]),(0,[z509,z11,z1,z2,z5,z6]),(0,[z10,z25,z11,z1,z2,z6]),(0,[z1,z2,z3,z345,z5,z6]),(0,[z73,z25,z1,z2,z4,z74]),(0,[z1,z2,z3,z54,z6,z135])],[(0,[z1,z2,z3,z1165,z5,z6]),(0,[z1,z2,z3,z4,z5,z1166]),(0,[z1,z2,z18,z394,z3,z6]),(0,[z1,z1167,z2,z3,z4,z6]),(0,[z11,z1,z2,z377,z5,z6]),(0,[z240,z1,z2,z3,z462,z6]),(0,[z1,z2,z3,z4,z5,z859])],[(0,[z1,z2,z399,z3,z5,z6]),(0,[z11,z1,z2,z62,z5,z6]),(0,[z1,z76,z3,z19,z5,z6]),(0,[z25,z11,z1,z2,z88,z6])]],
   [[],[(0,[z1,z2,z3,z4,z1168,z6]),(0,[z1,z2,z18,z88,z249,z6])],[(0,[z1,z2,z3,z56,z6,z28]),(0,[z1,z2,z3,z168,z86,z417])],[(0,[z1,z2,z3,z4,z1169,z6]),(0,[z1,z36,z3,z4,z5,z58]),(0,[z11,z1,z947,z2,z3,z5]),(0,[z25,z1,z2,z3,z979,z6])],[(0,[z1,z27,z141,z3,z4,z6]),(0,[z1,z2,z3,z1035,z5,z6])],[(0,[z91,z2,z3,z4,z5,z300]),(0,[z1,z2,z1170,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1171]),(0,[z1,z1043,z8,z4,z5,z6])],[(0,[z364,z195,z3,z4,z5,z6]),(0,[z39,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1172,z6]),(0,[z1,z2,z35,z3,z484,z6]),(0,[z91,z2,z3,z4,z5,z424]),(0,[z1,z2,z35,z3,z1173,z6])],[(0,[z1,z2,z3,z4,z542,z6]),(0,[z1,z2,z3,z1152,z5,z6])],[(0,[z1,z2,z3,z4,z6,z1174]),(0,[z254,z2,z3,z4,z5,z53]),(0,[z25,z1,z2,z3,z168,z86]),(0,[z1,z2,z35,z3,z4,z870])],[(0,[z1,z2,z3,z4,z5,z1175]),(0,[z1,z2,z1176,z4,z5,z6]),(0,[z1,z2,z3,z113,z6,z788])],[(0,[z1,z2,z3,z4,z1177,z6]),(0,[z11,z1,z2,z3,z231,z6]),(0,[z1,z2,z3,z1178,z5,z6]),(0,[z11,z1,z2,z3,z417,z6])],[(0,[z364,z11,z1,z2,z5,z6]),(0,[z11,z1,z2,z3,z5,z833])],[(0,[z1,z2,z3,z4,z5,z1179]),(0,[z25,z1,z2,z4,z232,z6]),(0,[z1,z2,z18,z3,z5,z1133]),(0,[z25,z1028,z1,z2,z3,z4])],[(0,[z1,z2,z3,z168,z632,z5]),(0,[z25,z112,z2,z3,z4,z59]),(0,[z63,z1,z2,z29,z3,z5]),(0,[z25,z1,z2,z127,z178,z6]),(0,[z103,z1,z2,z61,z4,z6])],[(0,[z39,z1,z394,z3,z4,z6]),(0,[z1,z2,z3,z1180,z4,z6]),(0,[z11,z1,z2,z3,z249,z6]),(0,[z1,z2,z192,z3,z44,z6])],[(0,[z1,z1181,z3,z4,z5,z6]),(0,[z25,z11,z1,z2,z18,z6])]],
   [[(0,[z80,z2,z3,z148,z5,z6]),(0,[z1,z2,z3,z4,z6,z1182]),(0,[z1,z2,z33,z404,z4,z5]),(1,[z25,z11,z1,z2,z6])],[(0,[z1,z2,z3,z1183,z4,z6]),(0,[z1,z2,z3,z4,z994,z6]),(0,[z1184,z2,z3,z4,z5,z6]),(0,[z1,z2,z35,z3,z87,z6]),(0,[z1,z2,z3,z524,z6,z272])],[(0,[z265,z2,z18,z3,z117,z6]),(0,[z1,z76,z316,z3,z5,z6]),(0,[z1,z2,z3,z1185,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1186]),(0,[z24,z2,z35,z3,z174,z6])],[(0,[z1,z2,z3,z1017,z5,z6]),(0,[z2,z3,z4,z5,z547,z6]),(0,[z1,z1187,z2,z3,z4,z6])],[(0,[z1,z2,z3,z1188,z5,z6])],[(0,[z1,z2,z3,z60,z4,z701])],[],[(0,[z1,z3,z4,z5,z6,z1189]),(0,[z1,z2,z1190,z3,z5,z6]),(0,[z11,z1,z2,z3,z6,z272]),(0,[z1,z2,z3,z4,z6,z788])],[(0,[z73,z1,z2,z675,z4,z5]),(0,[z11,z1,z2,z3,z155,z6])],[(0,[z1191,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z511,z5,z6]),(0,[z10,z1,z2,z3,z532,z6]),(0,[z1192,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1193,z5,z6]),(0,[z1,z2,z3,z4,z1194,z5]),(0,[z240,z1,z2,z3,z193,z6])],[(0,[z199,z1,z3,z4,z5,z53]),(0,[z11,z1,z2,z606,z5,z6]),(0,[z25,z1,z2,z226,z4,z6])],[(0,[z1,z2,z1195,z3,z5,z6]),(0,[z1,z139,z1043,z4,z5,z6]),(0,[z1,z2,z1196,z3,z4,z6]),(0,[z11,z1,z2,z120,z5,z6]),(0,[z1,z2,z18,z533,z5,z6])],[(0,[z1,z1197,z2,z3,z4,z6]),(0,[z103,z1,z2,z4,z43,z6]),(0,[z521,z25,z11,z1,z2,z6])],[(0,[z24,z2,z3,z174,z5,z6]),(0,[z1,z2,z3,z484,z5,z6]),(0,[z1,z2,z3,z71,z214,z6]),(0,[z1,z2,z3,z656,z6,z28]),(0,[z1,z2,z4,z6,z392,z236]),(0,[z1,z2,z3,z775,z4,z6])]],
   [[(0,[z1,z2,z3,z460,z5,z6]),(0,[z7,z11,z1,z8,z5,z6]),(0,[z521,z515,z2,z3,z4,z6]),(0,[z25,z1,z2,z3,z824,z6])],[(0,[z1,z2,z18,z3,z5,z379]),(0,[z1198,z1,z3,z4,z5,z6]),(0,[z1,z2,z1199,z4,z5,z6]),(0,[z1,z2,z18,z3,z1084,z6])],[(0,[z1,z2,z3,z1200,z5,z6]),(0,[z25,z1,z2,z349,z4,z6]),(0,[z1,z2,z1201,z3,z4,z6]),(0,[z25,z1,z2,z3,z125,z4]),(0,[z412,z1,z469,z3,z4,z6]),(0,[z2,z3,z179,z5,z547,z6])],[(0,[z1,z1202,z3,z4,z5,z6]),(0,[z25,z1,z139,z64,z4,z6]),(0,[z1,z2,z3,z1203,z4,z6]),(0,[z11,z744,z1,z2,z3,z5])],[(0,[z57,z719,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z135])],[(0,[z11,z1,z2,z3,z5,z300]),(0,[z25,z1,z2,z3,z4,z181])],[(0,[z1,z2,z3,z1204,z5,z6]),(0,[z1,z2,z3,z4,z1205,z6]),(0,[z1,z2,z35,z3,z4,z379]),(0,[z1,z2,z3,z1206,z5,z6]),(0,[z265,z2,z3,z4,z728,z6])],[(0,[z1,z960,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z398,z6]),(0,[z1,z2,z3,z233,z542,z6]),(0,[z25,z11,z1,z2,z74,z6])],[(0,[z1,z2,z3,z4,z1207,z5])],[(0,[z1,z2,z4,z5,z1208,z6]),(0,[z1,z2,z3,z4,z5,z1209]),(0,[z1,z2,z3,z1210,z4,z6]),(0,[z1,z2,z1211,z3,z4,z6])],[(0,[z25,z39,z1,z3,z4,z6]),(0,[z1,z2,z3,z244,z140,z6]),(0,[z1,z2,z3,z1212,z5,z6])],[(0,[z1213,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z1214,z4,z6]),(0,[z1,z2,z3,z4,z1215,z6]),(0,[z1,z2,z1216,z3,z4,z6]),(0,[z25,z1,z2,z4,z6,z326])],[(0,[z112,z2,z18,z3,z5,z59]),(0,[z1,z1114,z2,z3,z4,z5])],[(0,[z1,z16,z3,z4,z5,z830]),(0,[z1,z2,z3,z799,z4,z6]),(0,[z318,z2,z3,z305,z4,z6])],[(0,[z14,z312,z2,z23,z4,z6]),(0,[z1,z2,z5,z6,z392,z134])]],
   [[(0,[z11,z450,z1,z2,z3,z5]),(0,[z1217,z1,z2,z3,z4,z6]),(0,[z80,z2,z3,z190,z148,z5]),(0,[z1,z2,z3,z4,z98,z420]),(0,[z1218,z1,z2,z4,z5,z6]),(0,[z25,z11,z1,z2,z316,z6]),(0,[z1022,z1,z2,z3,z4,z5])],[(0,[z1219,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z239,z5,z6]),(0,[z1,z2,z3,z4,z6,z1220]),(0,[z1,z2,z3,z4,z1221,z6])],[(0,[z1,z2,z3,z4,z81,z6])],[(0,[z1,z2,z1222,z4,z5,z6]),(0,[z1,z139,z64,z4,z542,z6]),(0,[z1,z2,z3,z1223,z5,z6])],[(0,[z1,z2,z1224,z4,z5,z6]),(0,[z2,z3,z4,z5,z59,z711]),(0,[z1,z697,z3,z4,z43,z6]),(0,[z1,z2,z3,z4,z6,z1225]),(0,[z1,z2,z3,z540,z5,z6]),(0,[z1,z2,z3,z1226,z4,z5])],[(0,[z1227,z2,z3,z4,z5,z6]),(0,[z1,z569,z3,z71,z5,z6]),(0,[z89,z284,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1228,z6]),(0,[z25,z1,z2,z4,z362,z6])],[(0,[z1,z2,z3,z1229,z4,z5]),(0,[z265,z2,z3,z484,z117,z6]),(0,[z1,z143,z3,z4,z5,z17]),(0,[z1,z64,z1043,z4,z5,z6]),(0,[z1,z2,z3,z1173,z5,z6])],[(0,[z57,z36,z3,z4,z5,z181]),(0,[z1,z16,z3,z4,z5,z379]),(0,[z265,z2,z3,z460,z117,z6]),(0,[z1230,z1,z2,z3,z5,z6]),(0,[z25,z1,z2,z3,z6,z406]),(0,[z1,z2,z3,z204,z86,z5])],[(0,[z11,z1,z526,z3,z5,z6]),(0,[z101,z1,z3,z437,z5,z6]),(0,[z1,z2,z1231,z3,z5,z6]),(0,[z11,z1,z496,z3,z5,z6])],[(0,[z509,z1,z2,z35,z4,z6]),(0,[z91,z2,z3,z4,z457,z5]),(1,[z1,z1043,z4,z5,z6]),(0,[z2,z3,z4,z5,z1232,z6]),(0,[z11,z1,z2,z3,z145,z5]),(0,[z2,z3,z1233,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z800]),(0,[z265,z2,z3,z550,z4,z117]),(0,[z1,z1234,z2,z3,z4,z6])],[],[(0,[z25,z1,z2,z399,z3,z6])],[(0,[z1,z2,z1235,z3,z5,z6]),(0,[z1,z2,z18,z3,z116,z6]),(0,[z1,z2,z638,z3,z155,z6]),(0,[z1,z2,z3,z856,z4,z6]),(0,[z1,z2,z3,z4,z331,z100])],[(0,[z1,z2,z3,z1236,z5,z6]),(0,[z1,z2,z3,z4,z223,z5]),(0,[z1,z3,z943,z4,z5,z6]),(0,[z1,z2,z35,z3,z1185,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z58]),(0,[z1,z2,z3,z4,z5,z1237]),(0,[z1,z139,z18,z64,z5,z6]),(0,[z11,z1,z2,z276,z5,z6]),(1,[z1,z2,z3,z775,z4])],[(0,[z1,z2,z3,z4,z5,z1238]),(0,[z1,z2,z3,z4,z214,z6]),(0,[z1,z2,z1239,z3,z5,z6]),(0,[z1,z2,z3,z700,z6,z28]),(0,[z1,z2,z3,z4,z5,z802]),(0,[z25,z1,z2,z3,z4,z998]),(0,[z1,z2,z4,z5,z859,z159])],[(0,[z1,z2,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1240]),(0,[z1,z2,z18,z3,z190,z5]),(0,[z91,z2,z3,z680,z4,z5]),(0,[z25,z11,z1,z16,z2,z6])],[(0,[z2,z3,z174,z730,z5,z6]),(0,[z1,z2,z35,z3,z460,z6]),(0,[z1,z2,z3,z1241,z5,z6]),(0,[z1242,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z33,z5,z159])],[(0,[z1,z2,z3,z4,z5,z1243]),(0,[z39,z1,z312,z3,z4,z6]),(0,[z24,z25,z11,z1,z2,z6]),(0,[z1,z2,z3,z1244,z4,z5]),(0,[z1,z2,z35,z133,z6,z134])],[(0,[z2,z47,z3,z395,z4,z5]),(0,[z1,z15,z2,z3,z5,z6]),(0,[z1,z139,z35,z64,z4,z6]),(0,[z11,z1,z2,z18,z35,z6])],[(0,[z1245,z1,z2,z3,z5,z6]),(0,[z254,z2,z3,z4,z5,z17]),(0,[z1,z227,z3,z19,z5,z6]),(0,[z103,z1,z2,z158,z5,z6])],[(0,[z1,z496,z3,z305,z4,z6]),(0,[z103,z1,z2,z45,z4,z6])],[(0,[z1,z2,z3,z4,z1246,z6]),(0,[z288,z2,z18,z3,z70,z6]),(0,[z1,z2,z1247,z3,z4,z6]),(0,[z1,z2,z18,z3,z5,z1129]),(0,[z25,z582,z1,z2,z4,z6])],[(0,[z37,z3,z4,z5,z458,z6]),(0,[z1,z2,z3,z4,z1248,z6]),(0,[z1,z2,z3,z1249,z5,z6]),(0,[z2,z47,z3,z4,z5,z181]),(0,[z1,z15,z2,z394,z3,z6]),(0,[z1,z2,z4,z5,z6,z1250]),(0,[z383,z171,z2,z3,z5,z6]),(0,[z11,z1,z2,z252,z5,z6])],[(0,[z1,z143,z3,z4,z98,z5]),(0,[z1251,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z168,z5,z745])],[(0,[z1,z2,z3,z1252,z4,z5]),(0,[z25,z1,z2,z3,z4,z223]),(0,[z73,z1,z143,z3,z4,z5]),(0,[z1,z2,z3,z1253,z4,z6]),(1,[z1,z3,z4,z5,z830]),(0,[z25,z11,z1,z2,z113,z6])],[(0,[z1,z2,z3,z1254,z5,z6])],[(0,[z1,z2,z1255,z3,z4,z6]),(0,[z1,z16,z413,z3,z4,z5]),(0,[z1,z2,z18,z3,z6,z135]),(0,[z1,z2,z3,z1256,z4,z6]),(0,[z1,z2,z3,z86,z6,z135])],[(0,[z1,z2,z3,z4,z5,z1257]),(0,[z1,z2,z3,z4,z5,z736]),(0,[z1,z2,z3,z4,z1258,z5]),(0,[z2,z3,z4,z5,z1259,z6]),(0,[z25,z11,z171,z1,z2,z6])],[(0,[z25,z1,z15,z2,z3,z6]),(0,[z1,z2,z3,z174,z81,z6]),(0,[z7,z1,z638,z8,z5,z6]),(0,[z1,z2,z35,z3,z556,z4]),(0,[z2,z3,z1260,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z1261,z6]),(0,[z11,z1,z2,z441,z5,z6]),(0,[z1,z2,z18,z3,z260,z6]),(0,[z1,z2,z4,z133,z717,z6])],[(0,[z1,z1262,z3,z4,z5,z6]),(0,[z11,z1,z2,z187,z5,z6]),(0,[z1,z2,z35,z4,z133,z6])],[(0,[z91,z1,z2,z3,z4,z417])],[(0,[z1,z2,z394,z3,z4,z6]),(0,[z1263,z1,z2,z3,z5,z6]),(0,[z25,z356,z2,z3,z4,z6]),(0,[z89,z25,z11,z1,z2,z6]),(0,[z1264,z1,z2,z3,z5,z6])],[(0,[z36,z719,z3,z4,z5,z6]),(0,[z450,z1,z2,z3,z4,z5]),(0,[z80,z2,z3,z148,z116,z6]),(0,[z11,z1,z175,z2,z3,z6]),(0,[z1,z2,z35,z3,z4,z164])],[(0,[z215,z37,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1265,z6]),(0,[z52,z11,z1,z2,z5,z6])],[(0,[z36,z3,z530,z4,z5,z6]),(0,[z1,z2,z35,z3,z145,z4]),(0,[z1,z2,z3,z1266,z4,z5])],[(0,[z1,z2,z1267,z3,z4,z5]),(0,[z1,z2,z3,z1268,z5,z6]),(0,[z1,z175,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z838]),(0,[z1,z2,z3,z4,z5,z839]),(0,[z11,z1,z2,z253,z5,z6]),(0,[z333,z1,z141,z3,z4,z6])],[(0,[z1269,z1,z3,z4,z5,z6]),(0,[z11,z1,z1051,z3,z5,z6])],[(0,[z1,z2,z3,z1270,z5,z6]),(0,[z1,z2,z29,z35,z3,z6]),(0,[z1,z2,z638,z35,z3,z6]),(0,[z254,z2,z3,z4,z98,z5]),(0,[z1,z3,z1271,z4,z5,z6]),(0,[z25,z1,z2,z3,z127,z6])],[(0,[z1,z2,z3,z1272,z4,z5]),(0,[z1273,z1,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z6,z28]),(0,[z25,z1,z2,z4,z6,z392]),(0,[z1,z2,z3,z122,z5,z6])],[(0,[z1,z3,z4,z5,z1274,z6]),(0,[z2,z3,z1275,z4,z5,z6]),(0,[z73,z1,z2,z4,z5,z859])],[(0,[z1,z2,z3,z4,z5,z1276]),(0,[z1,z2,z3,z484,z70,z6]),(0,[z11,z1,z2,z440,z5,z6]),(0,[z1277,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z127,z5,z6])],[(0,[z1,z2,z3,z4,z6,z1278]),(0,[z1,z2,z35,z3,z92,z4]),(0,[z463,z1,z2,z3,z5,z255]),(0,[z25,z1087,z1,z2,z3,z4])],[(0,[z11,z1,z2,z5,z801,z6])],[(0,[z1,z2,z3,z1279,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 501) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 501).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1000).take 406) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1406)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [501, 499, 406] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 116).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 116).take 128).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 244).take 127).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 371).take 117).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 488).take 24).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [116, 128, 127, 117, 24] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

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

end PEqualNP.Outside.L_meta_81235

theorem PEqualNP.Outside.L_meta_81235 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936938152 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936938152 * 2 ^ 32 + 3903373312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81235.solve