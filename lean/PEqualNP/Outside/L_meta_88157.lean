import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88157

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
  Nat.testBit (4008241320 * 2 ^ 32 + 3936411808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00182c2cb06d6150#64 ++ 0x000182c2cb06d615#64 ++ 0xe4387c7ff1ffe3ff#64 ++ 0xde4387c7ff1ffe3f#64 : BitVec 256),
   (0x51c3959656e32cc4#64 ++ 0x051c3959656e32cc#64 ++ 0xfbc79f9e7ee33cc5#64 ++ 0x7fbc79f9e7ee33cc#64 : BitVec 256),
   (0xac05c2c30b0296a0#64 ++ 0x0ac05c2c30b0296a#64 ++ 0xec07e3e38f03ffff#64 ++ 0xeec07e3e38f03fff#64 : BitVec 256),
   (0x0ee8037c0db43b02#64 ++ 0x30ee8037c0db43b0#64 ++ 0x7ff803fc0ffc3f06#64 ++ 0x77ff803fc0ffc3f0#64 : BitVec 256),
   (0x3f76fc000fdbc001#64 ++ 0x53f76fc000fdbc00#64 ++ 0xbffffc000fffc008#64 ++ 0x7bffffc000fffc00#64 : BitVec 256),
   (0xcfbf7bfbe0000000#64 ++ 0xecfbf7bfbe000000#64 ++ 0xdffffffff0000000#64 ++ 0x7dffffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00182828a0000000 0x000182828a000000 0x00381c1c70000000 0x100381c1c7000000

def z1 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z2 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z3 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z4 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z5 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z6 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdffffffff0000000 0x7dffffffff000000

def z7 : W := mkw 0x02e8013c04b42902 0x302e8013c04b4290 0x13f8001c00fc0000 0x113f8001c00fc000

def z8 : W := mkw 0xaeedc3ff0fb6bfa2 0x3aeedc3ff0fb6bfa 0xffffe3ff8fffffff 0xfffffe3ff8ffffff

def z9 : W := mkw 0xbc45c6c30fdbd6a1 0x1bc45c6c30fdbd6a 0xec07e3e38fffffff 0xeec07e3e38ffffff

def z10 : W := mkw 0xec8dc3fbeb0296a0 0xaec8dc3fbeb0296a 0xec07e3ffff03ffff 0xeec07e3ffff03fff

def z11 : W := mkw 0x0080011000000000 0x0008001100000000 0x5bc0039c00000000 0x75bc0039c0000000

def z12 : W := mkw 0x4183119240000000 0x0418311924000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z13 : W := mkw 0x00182828a00c4110 0x000182828a00c411 0xc4387c7ff11cc33a 0xdc4387c7ff11cc33

def z14 : W := mkw 0x51c3919656a22cc4 0x051c3919656a22cc 0x5bc7839e7e003cc5 0x25bc7839e7e003cc

def z15 : W := mkw 0x0010280000000000 0x0001028000000000 0x84387c0000000000 0x584387c000000000

def z16 : W := mkw 0x13723c0004d94001 0x513723c0004d9400 0x13f81c0000fc0000 0x113f81c0000fc000

def z17 : W := mkw 0x3f7efc2cbfffe151 0x53f7efc2cbfffe15 0xfffffc7fffffe3ff 0xffffffc7fffffe3f

def z18 : W := mkw 0x1040840416ef6dd4 0x01040840416ef6dd 0x200000000fffffff 0x8200000000ffffff

def z19 : W := mkw 0x00182828a0000000 0x000182828a000000 0xc4387c7ff0000000 0x5c4387c7ff000000

def z20 : W := mkw 0x8005408300000000 0x0800540830000000 0x8007e00380000000 0x08007e0038000000

def z21 : W := mkw 0x3156fc000fdbc001 0x53156fc000fdbc00 0xa007fc000fffc008 0x0a007fc000fffc00

def z22 : W := mkw 0xc18b13fbe0000000 0xac18b13fbe000000 0xdbc79ffff0000000 0x7dbc79ffff000000

def z23 : W := mkw 0x1372bc0006db4001 0x51372bc0006db400 0xbbff9c000eff0000 0x7bbff9c000eff000

def z24 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0x200000000ee33cc5 0x0200000000ee33cc

def z25 : W := mkw 0xefbffbfbeb0296a0 0xeefbffbfbeb0296a 0xffffffffff03ffff 0xfffffffffff03fff

def z26 : W := mkw 0x0000040410612040 0x0000004041061204 0xe0001c1e70e320c5 0x5e0001c1e70e320c

def z27 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0xfff863ff8fffffff 0xffff863ff8ffffff

def z28 : W := mkw 0x0ef82f7cbdfd7b52 0x30ef82f7cbdfd7b5 0x7ff81ffc7ffc3f06 0x77ff81ffc7ffc3f0

def z29 : W := mkw 0x0088037c00243b02 0x20088037c00243b0 0x400003fc00003f06 0x0400003fc00003f0

def z30 : W := mkw 0x2c04c0000b028000 0x02c04c0000b02800 0xac07e0000f03c008 0x6ac07e0000f03c00

def z31 : W := mkw 0x304084000fdbc001 0x1304084000fdbc00 0x200000000fffc008 0x0200000000fffc00

def z32 : W := mkw 0x1f767c0004d94001 0x51f767c0004d9400 0x9ffffc0000fc0000 0x79ffffc0000fc000

def z33 : W := mkw 0x200080000b0296a0 0x0200080000b0296a 0x200000000f03ffff 0x8200000000f03fff

def z34 : W := mkw 0x00000404106d6150 0x000000404106d615 0x2000000001ffe3ff 0x82000000001ffe3f

def z35 : W := mkw 0x43ba3d3cf06d6150 0xe43ba3d3cf06d615 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z36 : W := mkw 0xc1177883e0000000 0xcc1177883e000000 0x8007fc03f0000000 0x08007fc03f000000

def z37 : W := mkw 0xae3c6a69a918c001 0xfae3c6a69a918c00 0x04386061811cc008 0x004386061811cc00

def z38 : W := mkw 0x1142940416e32cc4 0x01142940416e32cc 0xbbc79c000ee33cc5 0x7bbc79c000ee33cc

def z39 : W := mkw 0x51da3d3cf4ed6954 0x051da3d3cf4ed695 0xf7f87c7ff1ffe3ff 0xdf7f87c7ff1ffe3f

def z40 : W := mkw 0x0008002cb0242150 0x00008002cb024215 0x4000007ff00023f7 0x84000007ff00023f

def z41 : W := mkw 0xc08903fff0242150 0xac08903fff024215 0x400003fff00023f7 0x8400003fff00023f

def z42 : W := mkw 0xcfbf7bfbe9141302 0xfcfbf7bfbe914130 0xdffffffff11c0302 0x7dffffffff11c030

def z43 : W := mkw 0x8c0542c3000016a0 0x08c0542c3000016a 0xcc07e3e380003ff7 0xecc07e3e380003ff

def z44 : W := mkw 0x0ee003500d901a02 0x30ee003500d901a0 0x1bc003800e001c00 0x21bc003800e001c0

def z45 : W := mkw 0x3116fc00024bc001 0x43116fc00024bc00 0x8007fc000003c008 0x08007fc000003c00

def z46 : W := mkw 0xcfa753d340000000 0xecfa753d34000000 0x1bc7838000000000 0x21bc783800000000

def z47 : W := mkw 0x0c00024009001200 0x00c0002400900120 0x6c0003e00f003f06 0x66c0003e00f003f0

def z48 : W := mkw 0x3f76fe400fdbd201 0x53f76fe400fdbd20 0xffffffe00fffff0e 0x7ffffffe00fffff0

def z49 : W := mkw 0xa005c083020284a0 0x0a005c083020284a 0x8007e0038003c0f9 0x88007e0038003c0f

def z50 : W := mkw 0x43fa393ce4b42902 0xf43fa393ce4b4290 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z51 : W := mkw 0x4fbe7938e0000000 0xe4fbe7938e000000 0x9ffffc1c70000000 0x79ffffc1c7000000

def z52 : W := mkw 0xae3c6a69a9009220 0xeae3c6a69a900922 0x043860618100c33a 0x8043860618100c33

def z53 : W := mkw 0xcfbf7bfbe9001200 0xecfbf7bfbe900120 0xffffffffff003f06 0x7ffffffffff003f0

def z54 : W := mkw 0x0000040410612040 0x0000004041061204 0x00001c1c70e00000 0x100001c1c70e0000

def z55 : W := mkw 0x51c2151454e12844 0x051c2151454e1284 0x13c01c1c70e00000 0x113c01c1c70e0000

def z56 : W := mkw 0x51dbbdbef6ef6dd4 0x051dbbdbef6ef6dd 0xffffffffffffffff 0xffffffffffffffff

def z57 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x080783800e001c00 0x2080783800e001c0

def z58 : W := mkw 0x004000000d900000 0x1004000000d90000 0x200000000ffc0000 0x0200000000ffc000

def z59 : W := mkw 0x00102c0000494000 0x000102c000049400 0xa4387c0001ffc008 0x5a4387c0001ffc00

def z60 : W := mkw 0x3f66d0000f928001 0x53f66d0000f92800 0x1bc780000e000000 0x21bc780000e00000

def z61 : W := mkw 0x02f82d3cb4fd6952 0x302f82d3cb4fd695 0xf7f87c7ff1ffe3ff 0xdf7f87c7ff1ffe3f

def z62 : W := mkw 0x0f36780000000000 0x40f3678000000000 0x9ffffc0000000000 0x79ffffc000000000

def z63 : W := mkw 0x0c4002440db43b02 0x10c4002440db43b0 0x6c0003e00ffc3f06 0x66c0003e00ffc3f0

def z64 : W := mkw 0x0008002c00242100 0x00008002c0024210 0x6438007c01fc2306 0x56438007c01fc230

def z65 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z66 : W := mkw 0x0000000410242150 0x0000000041024215 0x00000000000023f7 0x800000000000023f

def z67 : W := mkw 0xefbf7bfbe918c001 0xfefbf7bfbe918c00 0xdffffffff11cc008 0x7dffffffff11cc00

def z68 : W := mkw 0x00c0011404a02800 0x000c0011404a0280 0x7bc0039c0ee03c04 0x77bc0039c0ee03c0

def z69 : W := mkw 0x8e3c6a69a0000000 0xe8e3c6a69a000000 0x0438606180000000 0x0043860618000000

def z70 : W := mkw 0x5feb97fe5ff73fc6 0x35feb97fe5ff73fc 0xffff9ffe7fff3fc7 0x7ffff9ffe7fff3fc

def z71 : W := mkw 0x02f82d3cb4fd6952 0x302f82d3cb4fd695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z72 : W := mkw 0xc11f78abe0000000 0xcc11f78abe000000 0xc43ffc7ff0000000 0x5c43ffc7ff000000

def z73 : W := mkw 0xffffffffeffffb03 0xfffffffffeffffb0 0xffffffffffffff0e 0x7ffffffffffffff0

def z74 : W := mkw 0x00182c28a04d4110 0x000182c28a04d411 0xa4387c6181ffc33a 0xda4387c6181ffc33

def z75 : W := mkw 0x0c04400000000000 0x00c0440000000000 0x8c07e00000000000 0x68c07e0000000000

def z76 : W := mkw 0xdffffffff6e32cc4 0xedffffffff6e32cc 0xfffffffffee33cc5 0x7fffffffffee33cc

def z77 : W := mkw 0x51c3919246820c84 0x051c3919246820c8 0x1bc783800e001c00 0x21bc783800e001c0

def z78 : W := mkw 0xfdc7d7d75fe3bee4 0x0fdc7d7d75fe3bee 0xffc7ffffffe3ffff 0xfffc7ffffffe3fff

def z79 : W := mkw 0xaeec437d0db4bb22 0x3aeec437d0db4bb2 0x7ff863fd8ffcff3e 0xf7ff863fd8ffcff3

def z80 : W := mkw 0xc11f7caff06d6150 0xcc11f7caff06d615 0xe43ffc7ff1ffe3ff 0xde43ffc7ff1ffe3f

def z81 : W := mkw 0x0019acaeb26f65d0 0x00019acaeb26f65d 0xec3fffffffffffff 0xfec3ffffffffffff

def z82 : W := mkw 0x0001808202020480 0x0000180820202048 0xe80783820e033cc5 0x6e80783820e033cc

def z83 : W := mkw 0x0e6000000d900000 0x10e6000000d90000 0x1bc000000e000000 0x21bc000000e00000

def z84 : W := mkw 0x00000000000c4110 0x000000000000c411 0x00000000011cc33a 0x800000000011cc33

def z85 : W := mkw 0x0000000000000000 0x0000000000000000 0xe40060638103e3ff 0xce40060638103e3f

def z86 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffff103e3ff 0xffffffffff103e3f

def z87 : W := mkw 0x43a2111040000000 0xe43a211104000000 0x13c0000000000000 0x013c000000000000

def z88 : W := mkw 0x0e6000000d900000 0x10e6000000d90000 0x3ff800000ffc0000 0x73ff800000ffc000

def z89 : W := mkw 0x00c1819606a22c80 0x000c1819606a22c8 0xfbc7839e0ee33cc5 0x7fbc7839e0ee33cc

def z90 : W := mkw 0x1040840006c30000 0x01040840006c3000 0x200000000ee30000 0x0200000000ee3000

def z91 : W := mkw 0x3d46d4000fc38000 0x03d46d4000fc3800 0xbfc7fc000fe3c008 0x7bfc7fc000fe3c00

def z92 : W := mkw 0x00080028a0000000 0x000080028a000000 0x4000007ff0000000 0x04000007ff000000

def z93 : W := mkw 0xcfff7bffe4a02800 0xecfff7bffe4a0280 0xfffffffffee03c04 0x7fffffffffee03c0

def z94 : W := mkw 0xff77fc83efdbc001 0xdff77fc83efdbc00 0xbffffc03ffffc008 0x7bffffc03ffffc00

def z95 : W := mkw 0x0ea8037c09343b02 0x30ea8037c09343b0 0x443803fc011c3f06 0x0443803fc011c3f0

def z96 : W := mkw 0x4080011450202844 0x0408001145020284 0x0000001c70000000 0x00000001c7000000

def z97 : W := mkw 0xcee903ffedb43b02 0xbcee903ffedb43b0 0x7ff803fffffc3f06 0x77ff803fffffc3f0

def z98 : W := mkw 0x0ef82f7cbdfd7b52 0x30ef82f7cbdfd7b5 0xfff87fffffffffff 0xffff87ffffffffff

def z99 : W := mkw 0x0000000000000000 0x0000000000000000 0xc400606380000000 0x4c40060638000000

def z100 : W := mkw 0xa00182c30b0296a0 0x0a00182c30b0296a 0x600003e38f03ffff 0x8600003e38f03fff

def z101 : W := mkw 0x51c3959246c30000 0x051c3959246c3000 0xfbc79f9e7ee30000 0x7fbc79f9e7ee3000

def z102 : W := mkw 0x51c2951456e32cc4 0x051c2951456e32cc 0x33c01c1c7ee33cc5 0x133c01c1c7ee33cc

def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0xc0001c1e70000000 0x5c0001c1e7000000

def z104 : W := mkw 0xeffffbffefb6bfa2 0xfeffffbffefb6bfa 0xffffffffffffffff 0xffffffffffffffff

def z105 : W := mkw 0x7ff7fd965ffbecc5 0x57ff7fd965ffbecc 0xffffff9e7ffffccd 0x7ffffff9e7ffffcc

def z106 : W := mkw 0x10008400124304c4 0x010008400124304c 0x00000000000300c1 0x000000000000300c

def z107 : W := mkw 0xefbffffffb6ff7f0 0xeefbffffffb6ff7f 0xffffffffffffffff 0xffffffffffffffff

def z108 : W := mkw 0x53f23d1454f96845 0x553f23d1454f9684 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z109 : W := mkw 0xac04424109009220 0x0ac0442410900922 0x040060618100c33a 0x8040060618100c33

def z110 : W := mkw 0x8c0542c300000000 0x08c0542c30000000 0xcc07e3e380000000 0x6cc07e3e38000000

def z111 : W := mkw 0x5113bc82f24b44d4 0x05113bc82f24b44d 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z112 : W := mkw 0xcfef53ff4db43b02 0xfcfef53ff4db43b0 0x7fff83fc0ffc3f06 0x77fff83fc0ffc3f0

def z113 : W := mkw 0xbf76fe410fdbd221 0x5bf76fe410fdbd22 0xbffffc618fffc33a 0xfbffffc618fffc33

def z114 : W := mkw 0x0ee8037c04b42902 0x30ee8037c04b4290 0x5ff803fc00fc0000 0x75ff803fc00fc000

def z115 : W := mkw 0xaefdefffbffffff2 0x3aefdefffbffffff 0xffffffffffffffff 0xffffffffffffffff

def z116 : W := mkw 0x00102800a0084010 0x000102800a008401 0x000060018000c038 0x8000060018000c03

def z117 : W := mkw 0x0e20024009101202 0x30e2002400910120 0x0000000000000000 0x0000000000000000

def z118 : W := mkw 0x51039486526324c4 0x051039486526324c 0xe0079c1e70e320c5 0x5e0079c1e70e320c

def z119 : W := mkw 0x02e8013c04b42902 0x302e8013c04b4290 0x7bf8039c0efc3c04 0x77bf8039c0efc3c0

def z120 : W := mkw 0x8c1d6eefb06d6150 0x08c1d6eefb06d615 0xec3ffffff1ffe3ff 0xfec3ffffff1ffe3f

def z121 : W := mkw 0x2e3c6828a91cc111 0x52e3c6828a91cc11 0x04386061811cc33a 0x804386061811cc33

def z122 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xffc7ffffffe3ffff 0xfffc7ffffffe3fff

def z123 : W := mkw 0xc3bf79bbe0000000 0xec3bf79bbe000000 0x93fffc1ff0000000 0x193fffc1ff000000

def z124 : W := mkw 0x1ffa3f7c0dfd7b03 0x71ffa3f7c0dfd7b0 0x7ff81ffc0ffc3f06 0x77ff81ffc0ffc3f0

def z125 : W := mkw 0x8e3c6e6db06d6150 0xe8e3c6e6db06d615 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z126 : W := mkw 0xcd177ac3e0000000 0xccd177ac3e000000 0xcc07ffe3f0000000 0x6cc07ffe3f000000

def z127 : W := mkw 0xdfff7ffff4e12844 0xedfff7ffff4e1284 0xdffffffff0e00000 0x7dffffffff0e0000

def z128 : W := mkw 0x43ba3938e0000000 0xe43ba3938e000000 0x13f81c1c70000000 0x113f81c1c7000000

def z129 : W := mkw 0x0e28026800000000 0x20e2802680000000 0x0438006000000000 0x0043800600000000

def z130 : W := mkw 0x4081019650202cc4 0x04081019650202cc 0x4000039e70003cc5 0x04000039e70003cc

def z131 : W := mkw 0x2e34e8000b1ac001 0x52e34e8000b1ac00 0xac3fe0000f1fc008 0x6ac3fe0000f1fc00

def z132 : W := mkw 0x3ff6ff500fdbda03 0x73ff6ff500fdbda0 0xbfffff800fffdc08 0x7bfffff800fffdc0

def z133 : W := mkw 0xac1c6a69a90cd330 0x0ac1c6a69a90cd33 0x04386061811cc33a 0x804386061811cc33

def z134 : W := mkw 0x0008042cb0652150 0x00008042cb065215 0xe0001c7ff0e323f7 0xde0001c7ff0e323f

def z135 : W := mkw 0x304084041fe3bee4 0x0304084041fe3bee 0x200000000fe3ffff 0x8200000000fe3fff

def z136 : W := mkw 0x0ea8037c00243b02 0x20ea8037c00243b0 0x5ff803fc00003f06 0x75ff803fc00003f0

def z137 : W := mkw 0xcfbf7ffff06d6150 0xecfbf7ffff06d615 0xfffffffff1ffe3ff 0xffffffffff1ffe3f

def z138 : W := mkw 0x7fe7d1924f928c85 0x57fe7d1924f928c8 0x1bc783800e001c00 0x21bc783800e001c0

def z139 : W := mkw 0x00182828a00c4110 0x000182828a00c411 0x04386061811cc33a 0x804386061811cc33

def z140 : W := mkw 0x0fbe7b7800000000 0x60fbe7b780000000 0xdffffffc00000000 0x7dffffffc0000000

def z141 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x8407e0638103c3fb 0x88407e0638103c3f

def z142 : W := mkw 0x408903fe50243fc6 0x2408903fe50243fc 0x400003fe70003fc7 0x0400003fe70003fc

def z143 : W := mkw 0xbf7efe69afdbc001 0xfbf7efe69afdbc00 0xbffffc618fffc008 0x7bffffc618fffc00

def z144 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x00381c1c70fc0000 0x100381c1c70fc000

def z145 : W := mkw 0x7ffffffe5fffffc7 0x77ffffffe5fffffc 0xfffffffe7fffffcf 0x7fffffffe7fffffc

def z146 : W := mkw 0x53eb95be56f72dc6 0x353eb95be56f72dc 0xfbff9f9e7eff3cc5 0x7fbff9f9e7eff3cc

def z147 : W := mkw 0xbf77fec30fdbd6a1 0x5bf77fec30fdbd6a 0xffffffe38fffffff 0xfffffffe38ffffff

def z148 : W := mkw 0xbf77fec30fdbd6a1 0x5bf77fec30fdbd6a 0xbfffff800fffdc08 0x7bfffff800fffdc0

def z149 : W := mkw 0x5dc397d65fe33ec4 0x05dc397d65fe33ec 0xffc79ffe7fe33fc7 0x7ffc79ffe7fe33fc

def z150 : W := mkw 0x0000040000410000 0x0000004000041000 0xa0001c0000e30000 0x5a0001c0000e3000

def z151 : W := mkw 0x1142940006c30000 0x01142940006c3000 0xbbc79c000ee30000 0x7bbc79c000ee3000

def z152 : W := mkw 0x2e3468000918c001 0x52e3468000918c00 0x04386000011cc008 0x004386000011cc00

def z153 : W := mkw 0x3106d00002028001 0x43106d0000202800 0x0007800000000000 0x0000780000000000

def z154 : W := mkw 0x0ea8037800000000 0x20ea803780000000 0x5ff803fc00000000 0x75ff803fc0000000

def z155 : W := mkw 0xcfff7bffedb43b02 0xfcfff7bffedb43b0 0xfffffffffffc3f06 0x7fffffffffffc3f0

def z156 : W := mkw 0xc08903ffe0243b02 0xac08903ffe0243b0 0x400003fff0003f06 0x0400003fff0003f0

def z157 : W := mkw 0x00102c0000494000 0x000102c000049400 0xe4387c6381ffe3ff 0xde4387c6381ffe3f

def z158 : W := mkw 0x00102800a0000000 0x000102800a000000 0x80007c03f0000000 0x080007c03f000000

def z159 : W := mkw 0x0ea0035000000000 0x20ea003500000000 0x1bc0038000000000 0x21bc003800000000

def z160 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x1bff9c000efc0000 0x31bff9c000efc000

def z161 : W := mkw 0x0008002c00242100 0x00008002c0024210 0x4000007c00002306 0x04000007c0000230

def z162 : W := mkw 0x800102c3000016a0 0x0800102c3000016a 0x400003e380003ff7 0x8400003e380003ff

def z163 : W := mkw 0x40c1019654a02cc4 0x040c1019654a02cc 0x7bc0039e7ee03cc5 0x77bc0039e7ee03cc

def z164 : W := mkw 0x0f7678000d900000 0x50f7678000d90000 0xbffffc000ffc0000 0x7bffffc000ffc000

def z165 : W := mkw 0xc08903fbe0000000 0xac08903fbe000000 0x400003fff0000000 0x0400003fff000000

def z166 : W := mkw 0xdffffbfbe6820c84 0xedffffbfbe6820c8 0xdffffffffe001c00 0x7dffffffffe001c0

def z167 : W := mkw 0xbfffffff0fffffa3 0x7bfffffff0fffffa 0xffffffff8fffffff 0xfffffffff8ffffff

def z168 : W := mkw 0x0008042c106d6150 0x00008042c106d615 0x6438007c01ffe3ff 0xd6438007c01ffe3f

def z169 : W := mkw 0x51039482524304c4 0x051039482524304c 0x80079c02700300c1 0x080079c02700300c

def z170 : W := mkw 0xcfa753d340000000 0xecfa753d34000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z171 : W := mkw 0x004000040db43b02 0x1004000040db43b0 0x200000000ffc3f06 0x0200000000ffc3f0

def z172 : W := mkw 0x0040000404a02800 0x00040000404a0280 0x200000000ee03c04 0x0200000000ee03c0

def z173 : W := mkw 0x0018282cb02c6150 0x00018282cb02c615 0x4438607ff11ce3ff 0x84438607ff11ce3f

def z174 : W := mkw 0xd117fc83f24304c4 0xcd117fc83f24304c 0x8007fc03f00300c1 0x08007fc03f00300c

def z175 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xe80783820e033cc5 0x6e80783820e033cc

def z176 : W := mkw 0x200080000b0296a0 0x0200080000b0296a 0x000000000e001c00 0x0000000000e001c0

def z177 : W := mkw 0xfffffffbefdbc001 0xffffffffbefdbc00 0xffffffffffffc008 0x7ffffffffffffc00

def z178 : W := mkw 0xffe7d3d34f928001 0xfffe7d3d34f92800 0x1bc783800e000000 0x21bc783800e00000

def z179 : W := mkw 0xefbf7bfbe9009220 0xeefbf7bfbe900922 0xdffffffff100c33a 0xfdffffffff100c33

def z180 : W := mkw 0x3f76fc00bfdbc051 0x53f76fc00bfdbc05 0xbffffc03ffffc0f9 0xfbffffc03ffffc0f

def z181 : W := mkw 0x0ee003500d901a02 0x30ee003500d901a0 0x3ff803800ffc1c00 0x73ff803800ffc1c0

def z182 : W := mkw 0x1f6294000fd30000 0x11f6294000fd3000 0xbfff9c000fff0000 0x7bfff9c000fff000

def z183 : W := mkw 0x808903ff00243fa2 0x2808903ff00243fa 0x400003ff80003ff7 0x8400003ff80003ff

def z184 : W := mkw 0x2ee8837c0fb6bfa2 0x32ee8837c0fb6bfa 0x7ff803fc0fffffff 0xf7ff803fc0ffffff

def z185 : W := mkw 0x200084041b6ff7f0 0x0200084041b6ff7f 0x200000000fffffff 0x8200000000ffffff

def z186 : W := mkw 0xac1deaebab0296a0 0x0ac1deaebab0296a 0xec3fffffff03ffff 0xfec3fffffff03fff

def z187 : W := mkw 0x0e782c2cbdfd6150 0x10e782c2cbdfd615 0xfff87c7fffffe3ff 0xffff87c7fffffe3f

def z188 : W := mkw 0x3f76fc041ffbe041 0x53f76fc041ffbe04 0xfffffc1e7fffe0cd 0x7fffffc1e7fffe0c

def z189 : W := mkw 0xac1deeefbb6ff7f0 0x0ac1deeefbb6ff7f 0xec3fffffffffffff 0xfec3ffffffffffff

def z190 : W := mkw 0x304084041ffbecc5 0x1304084041ffbecc 0x200000000ffffccd 0x0200000000ffffcc

def z191 : W := mkw 0x51c2951456e32844 0x051c2951456e3284 0xbbc79c1c7ee30000 0x7bbc79c1c7ee3000

def z192 : W := mkw 0x0f3e7828a0000000 0x40f3e7828a000000 0xdffffc7ff0000000 0x7dffffc7ff000000

def z193 : W := mkw 0xc1177c83f0494050 0xcc1177c83f049405 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z194 : W := mkw 0x0001808202020480 0x0000180820202048 0x80078002000300c1 0x080078002000300c

def z195 : W := mkw 0xa005c083020284a0 0x0a005c083020284a 0x0007800000000000 0x0000780000000000

def z196 : W := mkw 0x0010280000084000 0x0001028000008400 0x04386000011cc008 0x004386000011cc00

def z197 : W := mkw 0x0ef82b7cadbc7b12 0x30ef82b7cadbc7b1 0x7ff863fd8ffcff3e 0xf7ff863fd8ffcff3

def z198 : W := mkw 0x0ee8077c1dfd7b52 0x30ee8077c1dfd7b5 0x7ff803fc0fffffff 0xf7ff803fc0ffffff

def z199 : W := mkw 0x0e28026809141302 0x30e2802680914130 0x04380060011c0302 0x004380060011c030

def z200 : W := mkw 0x3e74ec000fdbc001 0x53e74ec000fdbc00 0x243860000fffc008 0x0243860000fffc00

def z201 : W := mkw 0xbc45c6c71fe3bee4 0x0bc45c6c71fe3bee 0xec07e3e38fe3ffff 0xeec07e3e38fe3fff

def z202 : W := mkw 0x00102c00b0494050 0x000102c00b049405 0x80007c03f003c0f9 0x880007c03f003c0f

def z203 : W := mkw 0xac0dc2efbb26b7f0 0x0ac0dc2efbb26b7f 0xec07e3ffff03ffff 0xeec07e3ffff03fff

def z204 : W := mkw 0xb117fc83024bc4a1 0x4b117fc83024bc4a 0x8007fc038003c0f9 0x88007fc038003c0f

def z205 : W := mkw 0x800902efb02437f0 0x0800902efb02437f 0x400003fff0003ff7 0x8400003fff0003ff

def z206 : W := mkw 0xcfaf53fb40000000 0xecfaf53fb4000000 0x5fff83fc00000000 0x75fff83fc0000000

def z207 : W := mkw 0x0e382e6cb97d7352 0x30e382e6cb97d735 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z208 : W := mkw 0x800102c300000000 0x0800102c30000000 0x400003e380000000 0x0400003e38000000

def z209 : W := mkw 0x0001808202020480 0x0000180820202048 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z210 : W := mkw 0xffbffffbe24bc001 0xeffbffffbe24bc00 0xdffffffff003c008 0x7dffffffff003c00

def z211 : W := mkw 0x304084000fdbd6a1 0x1304084000fdbd6a 0x200000000fffffff 0x8200000000ffffff

def z212 : W := mkw 0xac0dc2ef0b26b7a0 0x0ac0dc2ef0b26b7a 0xec3fe3ff8fffffff 0xfec3fe3ff8ffffff

def z213 : W := mkw 0x8c0102c3090016a0 0x08c0102c3090016a 0x6c0003e38f003ff7 0xe6c0003e38f003ff

def z214 : W := mkw 0x0000000000000000 0x0000000000000000 0x680003800e003c04 0x6680003800e003c0

def z215 : W := mkw 0x0008042c10652140 0x00008042c1065214 0xe4381c7e71ff23c7 0x5e4381c7e71ff23c

def z216 : W := mkw 0xac04424109009220 0x0ac0442410900922 0x6c0063e18f00ff3e 0xe6c0063e18f00ff3

def z217 : W := mkw 0xfff7ffd34fdbc001 0xffff7ffd34fdbc00 0xbfffff800fffc008 0x7bfffff800fffc00

def z218 : W := mkw 0x0260000004900000 0x1026000000490000 0x13f8000000fc0000 0x113f8000000fc000

def z219 : W := mkw 0x2e3c6c2cb97de151 0x52e3c6c2cb97de15 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z220 : W := mkw 0x3116fc00b24bc051 0x43116fc00b24bc05 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z221 : W := mkw 0x4183119240000000 0x0418311924000000 0x1bc7838000000000 0x21bc783800000000

def z222 : W := mkw 0x0c88037c09243b02 0x20c88037c09243b0 0x6c0003fc0f003f06 0x66c0003fc0f003f0

def z223 : W := mkw 0x0c08026c09243300 0x00c08026c0924330 0x6c3803fc0ffc3f06 0x76c3803fc0ffc3f0

def z224 : W := mkw 0x41c3119644a02800 0x041c3119644a0280 0xfbc79f9e7ee03c04 0x7fbc79f9e7ee03c0

def z225 : W := mkw 0xd1d7fd97f6e32cc4 0xcd1d7fd97f6e32cc 0xfbc7ff9ffee33cc5 0x7fbc7ff9ffee33cc

def z226 : W := mkw 0x800182c3020216a0 0x0800182c3020216a 0xe80783e38e033ff7 0xee80783e38e033ff

def z227 : W := mkw 0xc0992ffff06d6150 0xac0992ffff06d615 0xe4387ffff1ffe3ff 0xde4387ffff1ffe3f

def z228 : W := mkw 0x0ef82b7cadb43b02 0x30ef82b7cadb43b0 0xfff87ffffffc3f06 0x7fff87ffffffc3f0

def z229 : W := mkw 0x8c0542c309001200 0x08c0542c30900120 0xec07e3e38f003f06 0x6ec07e3e38f003f0

def z230 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x04387c7df1fcc33a 0x904387c7df1fcc33

def z231 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x20381c1c71ffe3ff 0x920381c1c71ffe3f

def z232 : W := mkw 0xefbffbfbe20284a0 0xeefbffbfbe20284a 0xdffffffff003c0f9 0xfdffffffff003c0f

def z233 : W := mkw 0x00102c04106d6150 0x000102c04106d615 0xa4387c0001ffe3ff 0xda4387c0001ffe3f

def z234 : W := mkw 0x3f76f8000f928001 0x53f76f8000f92800 0x9ffffc000e000000 0x79ffffc000e00000

def z235 : W := mkw 0x0ea8037809141302 0x30ea803780914130 0x5ff803fc011c0302 0x75ff803fc011c030

def z236 : W := mkw 0x00000000b0000050 0x000000000b000005 0x00000003f00000f1 0x800000003f00000f

def z237 : W := mkw 0x0000000410202040 0x0000000041020204 0x4000001e700020c5 0x04000001e700020c

def z238 : W := mkw 0xdfe7d7d756e32cc4 0xedfe7d7d756e32cc 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z239 : W := mkw 0x3ffeff7c0ffffb03 0x73ffeff7c0ffffb0 0xfffffffc0fffff0e 0x7fffffffc0fffff0

def z240 : W := mkw 0xbd47d6c30fc396a0 0x0bd47d6c30fc396a 0xffc7ffe38fe3ffff 0xfffc7ffe38fe3fff

def z241 : W := mkw 0x1142140004c10000 0x01142140004c1000 0x13c01c0000e00000 0x113c01c0000e0000

def z242 : W := mkw 0xaee5c3d30f929ea2 0x3aee5c3d30f929ea 0xffc7e3e38f03ffff 0xeffc7e3e38f03fff

def z243 : W := mkw 0x0eb82f7cb06d6150 0x20eb82f7cb06d615 0xfff87ffff1ffe3ff 0xffff87ffff1ffe3f

def z244 : W := mkw 0x00182c28a0494000 0x000182c28a049400 0xe4387c7ff1ffc008 0x5e4387c7ff1ffc00

def z245 : W := mkw 0xcfbf7ffbf0494050 0xecfbf7ffbf049405 0xdffffffff003c0f9 0xfdffffffff003c0f

def z246 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x1bff9f9c70000000 0x31bff9f9c7000000

def z247 : W := mkw 0xefbffbfbeb0296a0 0xeefbffbfbeb0296a 0xdffffffffe001c00 0x7dffffffffe001c0

def z248 : W := mkw 0x2eecc37c0fb6bb02 0x32eecc37c0fb6bb0 0xffffe3fc0fffff0e 0x7ffffe3fc0fffff0

def z249 : W := mkw 0x80080269a0000000 0xa80080269a000000 0x0000006180000000 0x0000000618000000

def z250 : W := mkw 0x0e68026c0db43b02 0x30e68026c0db43b0 0x243800600ffc3f06 0x0243800600ffc3f0

def z251 : W := mkw 0x4103108240000000 0x0410310824000000 0x80079c0270000000 0x080079c027000000

def z252 : W := mkw 0x3f66d0000f928001 0x53f66d0000f92800 0x3fff80000ffc0000 0x73fff80000ffc000

def z253 : W := mkw 0x2c04c0000b028000 0x02c04c0000b02800 0x080780000e000000 0x2080780000e00000

def z254 : W := mkw 0x00182828a0000000 0x000182828a000000 0x0438606180000000 0x0043860618000000

def z255 : W := mkw 0x1040800006820c84 0x01040800006820c8 0x000000000e001c00 0x0000000000e001c0

def z256 : W := mkw 0x00182828a00c4110 0x000182828a00c411 0xe4386063811fe3ff 0xce4386063811fe3f

def z257 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x1bf8039c0efc1c00 0x31bf8039c0efc1c0

def z258 : W := mkw 0x00c8037c0db43b02 0x300c8037c0db43b0 0x600003fc0ffc3f06 0x0600003fc0ffc3f0

def z259 : W := mkw 0x8c05c2c302020480 0x08c05c2c30202048 0xec07e3e38e033cc5 0x6ec07e3e38e033cc

def z260 : W := mkw 0x0000040410612040 0x0000004041061204 0x2000000000e320c5 0x02000000000e320c

def z261 : W := mkw 0x0008002c00242100 0x00008002c0024210 0x0038001c00fc0000 0x10038001c00fc000

def z262 : W := mkw 0x800102c3000016a0 0x0800102c3000016a 0xe40063e38103ffff 0xce40063e38103fff

def z263 : W := mkw 0x3f7efc28afdfc111 0x53f7efc28afdfc11 0xbffffc618fffc33a 0xfbffffc618fffc33

def z264 : W := mkw 0x0048002c0db43b02 0x10048002c0db43b0 0x6438007c0ffc3f06 0x56438007c0ffc3f0

def z265 : W := mkw 0x104084041ff73fc6 0x1104084041ff73fc 0x200000000fff3fc7 0x0200000000fff3fc

def z266 : W := mkw 0x80146801a0000000 0xc80146801a000000 0x0000600180000000 0x0000060018000000

def z267 : W := mkw 0xdfff7ffbe4d94001 0xfdfff7ffbe4d9400 0xdffffffff0fc0000 0x7dffffffff0fc000

def z268 : W := mkw 0xc08903fff0202cc4 0xac08903fff0202cc 0x400003fff0003cc5 0x0400003fff0003cc

def z269 : W := mkw 0x2f3678000918c001 0x52f3678000918c00 0x9ffffc00011cc008 0x79ffffc00011cc00

def z270 : W := mkw 0x3f7efc2c0fffe101 0x53f7efc2c0fffe10 0xfffffc7c0fffe30e 0x7fffffc7c0fffe30

def z271 : W := mkw 0x8c1d6aeba0000000 0x08c1d6aeba000000 0xcc3ffffff0000000 0x7cc3ffffff000000

def z272 : W := mkw 0xbf77fec30fdbc001 0x5bf77fec30fdbc00 0xffffffe38fffc008 0x7ffffffe38fffc00

def z273 : W := mkw 0x2f36f8000b028000 0x42f36f8000b02800 0xbffffc000f03c008 0x7bffffc000f03c00

def z274 : W := mkw 0x4183919242020480 0x0418391924202048 0xfbc79f9e7e033cc5 0x7fbc79f9e7e033cc

def z275 : W := mkw 0x8e3c6a69a0000000 0xe8e3c6a69a000000 0xc4387c7ff0000000 0x5c4387c7ff000000

def z276 : W := mkw 0x00102c00b0494050 0x000102c00b049405 0xe4007c63f103e3ff 0xce4007c63f103e3f

def z277 : W := mkw 0x10c0851416e32cc4 0x010c0851416e32cc 0x7bc0039c0ee33cc5 0x77bc0039c0ee33cc

def z278 : W := mkw 0x0008042cb06d6150 0x00008042cb06d615 0x6000007ff1ffe3ff 0x86000007ff1ffe3f

def z279 : W := mkw 0x0ffe7b7c0db43b02 0x70ffe7b7c0db43b0 0xfffffffc0ffc3f06 0x7fffffffc0ffc3f0

def z280 : W := mkw 0xcfa753d340000000 0xecfa753d34000000 0xdfc7e3e380000000 0x6dfc7e3e38000000

def z281 : W := mkw 0x00000404106d6150 0x000000404106d615 0xe400606381ffe3ff 0xce400606381ffe3f

def z282 : W := mkw 0x00c0051414e12840 0x000c0051414e1284 0xfbc01f9e7ee33cc5 0x7fbc01f9e7ee33cc

def z283 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x5bc003fc0e003f06 0x25bc003fc0e003f0

def z284 : W := mkw 0x137a3c2cb4fd6151 0x5137a3c2cb4fd615 0xf7f87c7ff1ffe3ff 0xdf7f87c7ff1ffe3f

def z285 : W := mkw 0x00000404106d6150 0x000000404106d615 0xe0001c1e71ffe3ff 0xde0001c1e71ffe3f

def z286 : W := mkw 0x0001808202020480 0x0000180820202048 0x080783800e001c00 0x2080783800e001c0

def z287 : W := mkw 0x8e3c6a69a9141302 0xf8e3c6a69a914130 0x04386061811c0302 0x004386061811c030

def z288 : W := mkw 0x2c04400009008000 0x02c0440000900800 0x040060000100c008 0x0040060000100c00

def z289 : W := mkw 0x1102940002430000 0x0110294000243000 0x80079c0000030000 0x080079c000003000

def z290 : W := mkw 0x0000040000494000 0x0000004000049400 0x2000000001ffc008 0x02000000001ffc00

def z291 : W := mkw 0xcfbf7ffff0612040 0xecfbf7ffff061204 0xfffffffff0e320c5 0x7fffffffff0e320c

def z292 : W := mkw 0x00c001140db43b02 0x100c001140db43b0 0x7bc0039c0ffc3f06 0x77bc0039c0ffc3f0

def z293 : W := mkw 0x53fbbdbef6e32cc4 0xe53fbbdbef6e32cc 0xfbff9f9e7ee33cc5 0x7fbff9f9e7ee33cc

def z294 : W := mkw 0x5ffbbffeffff7fd6 0x35ffbbffeffff7fd 0xffffffffffffffff 0xffffffffffffffff

def z295 : W := mkw 0xc1977993e0000000 0xcc1977993e000000 0xdbc7ff9ff0000000 0x7dbc7ff9ff000000

def z296 : W := mkw 0xf1c7d59756e3ace4 0x0f1c7d59756e3ace 0xfbc7ff9ffee3fcfd 0xffbc7ff9ffee3fcf

def z297 : W := mkw 0x00182c2c006d6100 0x000182c2c006d610 0xe4387c7c01ffe30e 0x5e4387c7c01ffe30

def z298 : W := mkw 0x4fab13fa40000000 0x24fab13fa4000000 0xdfff9ffe70000000 0x7dfff9ffe7000000

def z299 : W := mkw 0x00102c04b0696050 0x000102c04b069605 0xe0007c1ff0e3e0fd 0xde0007c1ff0e3e0f

def z300 : W := mkw 0x00c8013c04a42900 0x000c8013c04a4290 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z301 : W := mkw 0x51da3d3cf4ed6954 0x051da3d3cf4ed695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z302 : W := mkw 0x3ee8877c0ffffb03 0x33ee8877c0ffffb0 0x7ff803fc0fffff0e 0x77ff803fc0fffff0

def z303 : W := mkw 0x5103908242020484 0x0510390824202048 0x0007800000000000 0x0000780000000000

def z304 : W := mkw 0x7ff7fd924fdbcc85 0x57ff7fd924fdbcc8 0xbfffff800fffdc08 0x7bfffff800fffdc0

def z305 : W := mkw 0x51039482524304c4 0x051039482524304c 0xe8079f827e033cc5 0x6e8079f827e033cc

def z306 : W := mkw 0xcfb77bd3e0000000 0xecfb77bd3e000000 0x9bc7ff83f0000000 0x29bc7ff83f000000

def z307 : W := mkw 0x3ffeff7cbffffb53 0x73ffeff7cbffffb5 0xffffffffffffffff 0xffffffffffffffff

def z308 : W := mkw 0x137a3c2cb4fd6151 0x5137a3c2cb4fd615 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z309 : W := mkw 0x408901bef0242dd4 0x0408901bef0242dd 0x400003fff0003ff7 0x8400003fff0003ff

def z310 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0000002000320c5 0x4e0000002000320c

def z311 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x40381c7ff0fc23f7 0x940381c7ff0fc23f

def z312 : W := mkw 0x0040000004800000 0x0004000000480000 0x3bc000000ee00000 0x73bc000000ee0000

def z313 : W := mkw 0x0088037c00243b02 0x20088037c00243b0 0x643803fc01fc3f06 0x5643803fc01fc3f0

def z314 : W := mkw 0xae35eac30b1ad6a1 0x5ae35eac30b1ad6a 0xec3fe3e38f1fffff 0xeec3fe3e38f1ffff

def z315 : W := mkw 0x1142900006820000 0x0114290000682000 0x1bc780000e000000 0x21bc780000e00000

def z316 : W := mkw 0x71c395965fe3bee4 0x071c395965fe3bee 0xfbc79f9e7fe3ffff 0xffbc79f9e7fe3fff

def z317 : W := mkw 0xfddfffffffeffff4 0x0fddfffffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x0ee003540db03a02 0x30ee003540db03a0 0x7bc0039c0ee03c04 0x77bc0039c0ee03c0

def z319 : W := mkw 0x3f767c000dd9c001 0x53f767c000dd9c00 0x17f87c0001fcc008 0x117f87c0001fcc00

def z320 : W := mkw 0x00102c04b06d6150 0x000102c04b06d615 0xa0007c03f1ffe3ff 0x8a0007c03f1ffe3f

def z321 : W := mkw 0x3f36fc00024bc001 0x43f36fc00024bc00 0x9ffffc000003c008 0x79ffffc000003c00

def z322 : W := mkw 0x00102c0000494000 0x000102c000049400 0x00381c0000fc0000 0x100381c0000fc000

def z323 : W := mkw 0x3d16fc000b4bc001 0x43d16fc000b4bc00 0xac07fc000f03c008 0x6ac07fc000f03c00

def z324 : W := mkw 0xaeadc3fb0b0296a0 0x2aeadc3fb0b0296a 0xffffe3ff8f03ffff 0xfffffe3ff8f03fff

def z325 : W := mkw 0xec85c3d75b22bee4 0x0ec85c3d75b22bee 0xec07e3ffff03ffff 0xeec07e3ffff03fff

def z326 : W := mkw 0xcfbffbfbe2020480 0xecfbffbfbe202048 0xfffffffffe033cc5 0x7fffffffffe033cc

def z327 : W := mkw 0xcfff7ffffdfd7b52 0xfcfff7ffffdfd7b5 0xffffffffffffffff 0xffffffffffffffff

def z328 : W := mkw 0x0f26500000000000 0x40f2650000000000 0x1bc7800000000000 0x21bc780000000000

def z329 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0xe0001c1e7ee33cc5 0x5e0001c1e7ee33cc

def z330 : W := mkw 0x0ee001140db02800 0x10ee001140db0280 0x7ff8039c0ffc3c04 0x77ff8039c0ffc3c0

def z331 : W := mkw 0x0000800002020480 0x0000080000202048 0x200000000e033cc5 0x0200000000e033cc

def z332 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x1fffe3e180000000 0x21fffe3e18000000

def z333 : W := mkw 0x53ea153c54f52946 0x353ea153c54f5294 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z334 : W := mkw 0x02a8013800000000 0x202a801380000000 0x13f8001c00000000 0x113f8001c0000000

def z335 : W := mkw 0x0e34680000000000 0x40e3468000000000 0x0438600000000000 0x0043860000000000

def z336 : W := mkw 0x3f76fc000fdbd6a1 0x53f76fc000fdbd6a 0xbffffc000fffffff 0xfbffffc000ffffff

def z337 : W := mkw 0x304084041fffe151 0x1304084041fffe15 0x200000000fffe3ff 0x8200000000fffe3f

def z338 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x0c07e3e18f00df3a 0xa0c07e3e18f00df3

def z339 : W := mkw 0x1040040414e12844 0x01040040414e1284 0x0000000000e00000 0x00000000000e0000

def z340 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xfffffc638fffe3ff 0xffffffc638fffe3f

def z341 : W := mkw 0xac8dc3ff0b26bfa2 0x2ac8dc3ff0b26bfa 0xec07e3ff8f03ffff 0xeec07e3ff8f03fff

def z342 : W := mkw 0xdfbffffbf24304c4 0xedfbffffbf24304c 0xdffffffff00300c1 0x7dffffffff00300c

def z343 : W := mkw 0x51dbbdbef6e32cc4 0x051dbbdbef6e32cc 0xfffffffffee33cc5 0x7fffffffffee33cc

def z344 : W := mkw 0x1f723c000dd94001 0x51f723c000dd9400 0x3ff81c000ffc0000 0x73ff81c000ffc000

def z345 : W := mkw 0x0102100000000000 0x0010210000000000 0x9bc79c0000000000 0x79bc79c000000000

def z346 : W := mkw 0xac04c2410b0296a0 0x0ac04c2410b0296a 0x240060618f03ffff 0x8240060618f03fff

def z347 : W := mkw 0x4081019240000000 0x0408101924000000 0x4000039e70000000 0x04000039e7000000

def z348 : W := mkw 0x7dc7d5965fe3acc4 0x07dc7d5965fe3acc 0xffc7ff9e7fe3fccd 0x7ffc7ff9e7fe3fcc

def z349 : W := mkw 0x80192eefb06d77f0 0x080192eefb06d77f 0xe4387ffff1ffffff 0xde4387ffff1fffff

def z350 : W := mkw 0xcfbf7ffff06d6150 0xecfbf7ffff06d615 0xdffffffff0fc0000 0x7dffffffff0fc000

def z351 : W := mkw 0xac04424109009220 0x0ac0442410900922 0x0000000000000000 0x0000000000000000

def z352 : W := mkw 0x00102c00b0494050 0x000102c00b049405 0xa4387c03f1ffc0f9 0xda4387c03f1ffc0f

def z353 : W := mkw 0x00102c0410696040 0x000102c041069604 0xe4387c1e71ffe0cd 0x5e4387c1e71ffe0c

def z354 : W := mkw 0x71c395965ffbecc5 0x171c395965ffbecc 0xfbc79f9e7ffffccd 0x7fbc79f9e7ffffcc

def z355 : W := mkw 0x0008002cb0242150 0x00008002cb024215 0x0000001c70000000 0x00000001c7000000

def z356 : W := mkw 0x3f66d4000fd38001 0x53f66d4000fd3800 0xbbc79c000ee30000 0x7bbc79c000ee3000

def z357 : W := mkw 0x0080011400202800 0x0008001140020280 0x4000039c00003c04 0x04000039c00003c0

def z358 : W := mkw 0x3f36fc000b5bc001 0x53f36fc000b5bc00 0x843ffc00011fc008 0x0843ffc00011fc00

def z359 : W := mkw 0x1143948206c30480 0x01143948206c3048 0xfbc79f820ee33cc5 0x7fbc79f820ee33cc

def z360 : W := mkw 0x0000000000000000 0x0000000000000000 0x6400006001002306 0x4640000600100230

def z361 : W := mkw 0x5183959652632cc4 0x05183959652632cc 0xc0079f9e70033cc5 0x0c0079f9e70033cc

def z362 : W := mkw 0xed87d3d34b0296a0 0x0ed87d3d34b0296a 0xffc7ffffff03ffff 0xfffc7ffffff03fff

def z363 : W := mkw 0xefa7d3d34b0296a0 0xeefa7d3d34b0296a 0x1bc783800e001c00 0x21bc783800e001c0

def z364 : W := mkw 0x1152bc0006cb4000 0x01152bc0006cb400 0xbffffc000fffc008 0x7bffffc000fffc00

def z365 : W := mkw 0x0018282ca0242100 0x00018282ca024210 0xe4387c7ff1fc2306 0x5e4387c7ff1fc230

def z366 : W := mkw 0x02e8037c04b43b02 0x302e8037c04b43b0 0x53f803fc00fc3f06 0x153f803fc00fc3f0

def z367 : W := mkw 0xae2dc2eb0b1697a2 0x3ae2dc2eb0b1697a 0xec3fe3e38f1fffff 0xeec3fe3e38f1ffff

def z368 : W := mkw 0x3376fc0006dbc001 0x53376fc0006dbc00 0x93fffc0000ffc008 0x193fffc0000ffc00

def z369 : W := mkw 0xac04c2410b029220 0x0ac04c2410b02922 0xac07e0618f03c33a 0xeac07e0618f03c33

def z370 : W := mkw 0x8efc6b7dadb43b02 0xf8efc6b7dadb43b0 0x7ff863fd8ffc3f06 0x77ff863fd8ffc3f0

def z371 : W := mkw 0x3f7efe680fdfd303 0x73f7efe680fdfd30 0xbffffc600fffc30a 0x7bffffc600fffc30

def z372 : W := mkw 0x3ffeff780fdbc001 0x73ffeff780fdbc00 0xfffffffc0fffc008 0x7fffffffc0fffc00

def z373 : W := mkw 0x314294000fdbc001 0x1314294000fdbc00 0xbbc79c000fffc008 0x7bbc79c000fffc00

def z374 : W := mkw 0x51c3919646a22c84 0x051c3919646a22c8 0x7bc7839c0ee03c04 0x77bc7839c0ee03c0

def z375 : W := mkw 0x3f76fc041ffbecc5 0x53f76fc041ffbecc 0xbffffc000ffffccd 0x7bffffc000ffffcc

def z376 : W := mkw 0x51c395965ff73fc6 0x151c395965ff73fc 0xfbc79f9e7fff3fc7 0x7fbc79f9e7fff3fc

def z377 : W := mkw 0x7117fc82524bc4c5 0x47117fc82524bc4c 0x8007fc027003c0c9 0x08007fc027003c0c

def z378 : W := mkw 0xfd07d6c35b4396e4 0x0fd07d6c35b4396e 0xec07ffe3ff03ffff 0xeec07ffe3ff03fff

def z379 : W := mkw 0x8ead43fb00000000 0x28ead43fb0000000 0xdfffe3ff80000000 0x7dfffe3ff8000000

def z380 : W := mkw 0x1058ac2cb6ef6dd4 0x01058ac2cb6ef6dd 0xe4387c7fffffffff 0xde4387c7ffffffff

def z381 : W := mkw 0x0000000400202000 0x0000000040020200 0x6000001c00e02004 0x56000001c00e0200

def z382 : W := mkw 0x1142940416e32040 0x01142940416e3204 0xfbc79c1e7ee320c5 0x7fbc79c1e7ee320c

def z383 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x17f8007c01fc0302 0x117f8007c01fc030

def z384 : W := mkw 0x3feed37c0fb6bb03 0x73feed37c0fb6bb0 0x7fff83fc0ffc3f06 0x77fff83fc0ffc3f0

def z385 : W := mkw 0x3f76f8000f9ac001 0x53f76f8000f9ac00 0x1fffe0000f1cc008 0x21fffe0000f1cc00

def z386 : W := mkw 0x51d3bd96f6eb6cd4 0x051d3bd96f6eb6cd 0xfbc7ff9ffee3fcfd 0xffbc7ff9ffee3fcf

def z387 : W := mkw 0x0cc003540da03a00 0x00cc003540da03a0 0x7fc003fc0fe03f06 0x77fc003fc0fe03f0

def z388 : W := mkw 0x0000000009141302 0x1000000000914130 0x00000000011c0302 0x000000000011c030

def z389 : W := mkw 0x4fba3b78e0000000 0xe4fba3b78e000000 0x5ff81ffc70000000 0x75ff81ffc7000000

def z390 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x2438606181ffe3ff 0x82438606181ffe3f

def z391 : W := mkw 0x51cb95be56e72dc4 0x051cb95be56e72dc 0xffff9ffe7fff3fc7 0x7ffff9ffe7fff3fc

def z392 : W := mkw 0x2efc6b7c0dbcfb03 0x72efc6b7c0dbcfb0 0x7ff863fc0ffcff0e 0x77ff863fc0ffcff0

def z393 : W := mkw 0x3116fc00024bc001 0x43116fc00024bc00 0xa43ffc0001ffc008 0x5a43ffc0001ffc00

def z394 : W := mkw 0x00182828a00c4110 0x000182828a00c411 0x00380000001c0000 0x000380000001c000

def z395 : W := mkw 0x11c2951406e32800 0x011c2951406e3280 0xfbc79f9c0ee33c04 0x7fbc79f9c0ee33c0

def z396 : W := mkw 0xc0010083e0000000 0x8c0010083e000000 0x00000003f0000000 0x000000003f000000

def z397 : W := mkw 0xa005c083020284a0 0x0a005c083020284a 0xe807e3838e03fcfd 0xee807e3838e03fcf

def z398 : W := mkw 0x2c05c0820b028480 0x02c05c0820b02848 0xec07e3820f03fccd 0x6ec07e3820f03fcc

def z399 : W := mkw 0x0ee803780d900000 0x30ee803780d90000 0x7ff803fc0ffc0000 0x77ff803fc0ffc000

def z400 : W := mkw 0xcfbf7bffe0243b02 0xecfbf7bffe0243b0 0xdffffffff0003f06 0x7dffffffff0003f0

def z401 : W := mkw 0x0e6002400d901200 0x10e6002400d90120 0x7ff803e00ffc3f06 0x77ff803e00ffc3f0

def z402 : W := mkw 0xcd8753d340000000 0x0cd8753d34000000 0xdfc7fffff0000000 0x7dfc7fffff000000

def z403 : W := mkw 0x00182c2cb0612040 0x000182c2cb061204 0xe4387c7ff0e320c5 0x5e4387c7ff0e320c

def z404 : W := mkw 0x0e702c000dd94000 0x10e702c000dd9400 0xbff87c000fffc008 0x7bff87c000fffc00

def z405 : W := mkw 0x0e382a68a91c5312 0x30e382a68a91c531 0x04386061811cc33a 0x804386061811cc33

def z406 : W := mkw 0x51dbbdbef6ef6dd4 0x051dbbdbef6ef6dd 0xfbff9f9e7eff3cc5 0x7fbff9f9e7eff3cc

def z407 : W := mkw 0x43ba3d3cf06d6150 0xe43ba3d3cf06d615 0xf7f87c7ff1ffe3ff 0xdf7f87c7ff1ffe3f

def z408 : W := mkw 0x0000000400242100 0x0000000040024210 0x2000000001fc2306 0x02000000001fc230

def z409 : W := mkw 0x0000000000000000 0x0000000000000000 0x800060038003c0f9 0x8800060038003c0f

def z410 : W := mkw 0x0ee8013c0db42902 0x30ee8013c0db4290 0x3ff8001c0ffc0000 0x73ff8001c0ffc000

def z411 : W := mkw 0xcfbf7bfbe00016a0 0xecfbf7bfbe00016a 0xdffffffff0003ff7 0xfdffffffff0003ff

def z412 : W := mkw 0xd1cb97fff6e32cc4 0xad1cb97fff6e32cc 0xfbc79ffffee33cc5 0x7fbc79ffffee33cc

def z413 : W := mkw 0x00102c00b0494050 0x000102c00b049405 0x00001c0070000000 0x000001c007000000

def z414 : W := mkw 0x0ee8037cbdb43b52 0x30ee8037cbdb43b5 0x7ff803fffffc3ff7 0xf7ff803fffffc3ff

def z415 : W := mkw 0x51c3919246820c84 0x051c3919246820c8 0xfbc783820e033cc5 0x6fbc783820e033cc

def z416 : W := mkw 0xae2c426909149322 0x3ae2c42690914932 0x04386061811cc33a 0x804386061811cc33

def z417 : W := mkw 0x0ee803780d941b02 0x30ee803780d941b0 0x1ff803e00f1c1f02 0x21ff803e00f1c1f0

def z418 : W := mkw 0xefa7d3d34b0296a0 0xeefa7d3d34b0296a 0xffc7e3e38f03ffff 0xeffc7e3e38f03fff

def z419 : W := mkw 0xdffffffffff73fc6 0xfdffffffffff73fc 0xffffffffffff3fc7 0x7ffffffffffff3fc

def z420 : W := mkw 0x8c04424100000000 0x08c0442410000000 0x0400606180000000 0x0040060618000000

def z421 : W := mkw 0x00000404106d6150 0x000000404106d615 0x0000000000fc0000 0x00000000000fc000

def z422 : W := mkw 0xffffffffffe3bee4 0xeffffffffffe3bee 0xffffffffffe3ffff 0xfffffffffffe3fff

def z423 : W := mkw 0xbd17fec30b4bd6a1 0x4bd17fec30b4bd6a 0xec07ffe38f03ffff 0xeec07ffe38f03fff

def z424 : W := mkw 0xf107d483524384e4 0x0f107d483524384e 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z425 : W := mkw 0x7ffffdbeffffedd5 0x57ffffdbeffffedd 0xffffffffffffffff 0xffffffffffffffff

def z426 : W := mkw 0x0008002cb0242150 0x00008002cb024215 0x6438007ff1fc23f7 0xd6438007ff1fc23f

def z427 : W := mkw 0x419b39bae0000000 0x0419b39bae000000 0xdffffffff0000000 0x7dffffffff000000

def z428 : W := mkw 0x00018486126324c0 0x000018486126324c 0xe8079f9e7ee33cc5 0x7e8079f9e7ee33cc

def z429 : W := mkw 0x51c3959656ef6dd4 0x051c3959656ef6dd 0xfbc79f9e7fffffff 0xffbc79f9e7ffffff

def z430 : W := mkw 0xcf377883e0000000 0xccf377883e000000 0x9ffffc03f0000000 0x79ffffc03f000000

def z431 : W := mkw 0x51c3159654e12cc4 0x051c3159654e12cc 0x53c01f9e70e03cc5 0x153c01f9e70e03cc

def z432 : W := mkw 0x0e68002c0db42100 0x10e68002c0db4210 0x7ff8007c0ffc2306 0x77ff8007c0ffc230

def z433 : W := mkw 0x11123c0000494001 0x411123c000049400 0x00001c0000000000 0x000001c000000000

def z434 : W := mkw 0x3ffefd3c0fffe903 0x73ffefd3c0fffe90 0xbffffc1c0fffc008 0x7bffffc1c0fffc00

def z435 : W := mkw 0xcfff7bfbed901a02 0xfcfff7bfbed901a0 0xdffffffffe001c00 0x7dffffffffe001c0

def z436 : W := mkw 0x0000000009001200 0x0000000000900120 0x200000000f003f06 0x0200000000f003f0

def z437 : W := mkw 0xfffffffffffbecc5 0xffffffffffffbecc 0xfffffffffffffccd 0x7fffffffffffffcc

def z438 : W := mkw 0x4081019240000c84 0x04081019240000c8 0x0000038000001c00 0x00000038000001c0

def z439 : W := mkw 0x71d7fd9656ebecc5 0x471d7fd9656ebecc 0xfbc7ff9e7ee3fccd 0x7fbc7ff9e7ee3fcc

def z440 : W := mkw 0x0000000000000000 0x0000000000000000 0x2438000001fc0000 0x52438000001fc000

def z441 : W := mkw 0x2e64c0000f928000 0x12e64c0000f92800 0xbfffe0000fffc008 0x7bfffe0000fffc00

def z442 : W := mkw 0x7ff7fd924fdbc001 0x57ff7fd924fdbc00 0xffffff9e7fffc008 0x7ffffff9e7fffc00

def z443 : W := mkw 0xffffffffffffe151 0xfffffffffffffe15 0xffffffffffffe3ff 0xfffffffffffffe3f

def z444 : W := mkw 0x0e28026c09343302 0x30e28026c0934330 0x6438007c01fc2306 0x56438007c01fc230

def z445 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x1bc79f9c7ee01c00 0x31bc79f9c7ee01c0

def z446 : W := mkw 0x0088037cb0243b52 0x20088037cb0243b5 0x400003fff0003ff7 0x8400003fff0003ff

def z447 : W := mkw 0x51cb97fe56e73fc6 0x251cb97fe56e73fc 0xfbc79ffe7ee33fc7 0x7fbc79ffe7ee33fc

def z448 : W := mkw 0x0000800002020000 0x0000080000202000 0xa80780000e030000 0x6a80780000e03000

def z449 : W := mkw 0x4081059650612cc4 0x04081059650612cc 0xe0001f9e70e33cc5 0x5e0001f9e70e33cc

def z450 : W := mkw 0x0f367c0000494000 0x40f367c000049400 0xbffffc0001ffc008 0x7bffffc0001ffc00

def z451 : W := mkw 0x2e3c6a68091cd303 0x72e3c6a68091cd30 0x04386060011cc30a 0x004386060011cc30

def z452 : W := mkw 0xcfbe7b79e0000000 0xecfbe7b79e000000 0x17f87c7df0000000 0x117f87c7df000000

def z453 : W := mkw 0xcfbf7bfbe00c4110 0xecfbf7bfbe00c411 0xdffffffff11cc33a 0xfdffffffff11cc33

def z454 : W := mkw 0x3f66d0000f928001 0x53f66d0000f92800 0xbfc7e0000f03c008 0x6bfc7e0000f03c00

def z455 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x280783800f03ffff 0xa280783800f03fff

def z456 : W := mkw 0x00c8037c04a43b02 0x200c8037c04a43b0 0x7bc003fc0ee03f06 0x77bc003fc0ee03f0

def z457 : W := mkw 0x0c00024000000000 0x00c0002400000000 0x4c0003e000000000 0x64c0003e00000000

def z458 : W := mkw 0x4182111040000000 0x0418211104000000 0x13c01c1c70000000 0x113c01c1c7000000

def z459 : W := mkw 0x0000000000000000 0x0000000000000000 0x040060618100c33a 0x8040060618100c33

def z460 : W := mkw 0x7f77fc825fdbc4c5 0x57f77fc825fdbc4c 0xbffffc027fffc0c9 0x7bffffc027fffc0c

def z461 : W := mkw 0xaf37fac30b0296a0 0x4af37fac30b0296a 0xffffffe38f03ffff 0xfffffffe38f03fff

def z462 : W := mkw 0x5fea177c5df53b46 0x35fea177c5df53b4 0x7ff81ffc7ffc3f06 0x77ff81ffc7ffc3f0

def z463 : W := mkw 0x1041848616e32cc4 0x01041848616e32cc 0xe80783820ee33cc5 0x6e80783820ee33cc

def z464 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xa4387c1c71ffc008 0x5a4387c1c71ffc00

def z465 : W := mkw 0xdfe7d3d346820c84 0xedfe7d3d346820c8 0x1bc783800e001c00 0x21bc783800e001c0

def z466 : W := mkw 0x0ee003500d901a02 0x30ee003500d901a0 0x7fc003e00f003f06 0x67fc003e00f003f0

def z467 : W := mkw 0x5143948656e32cc4 0x05143948656e32cc 0xa0079c027ee33cc5 0x0a0079c027ee33cc

def z468 : W := mkw 0x2c14ec000b4bc000 0x02c14ec000b4bc00 0xac3ffc000fffc008 0x7ac3ffc000fffc00

def z469 : W := mkw 0x20008000020284a0 0x020008000020284a 0x000000000003c0f9 0x8000000000003c0f

def z470 : W := mkw 0x40880138e0000000 0xa40880138e000000 0x0000001c70000000 0x00000001c7000000

def z471 : W := mkw 0xfdc7d7d75fe3bee4 0x0fdc7d7d75fe3bee 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z472 : W := mkw 0x0ea8037c00242100 0x20ea8037c0024210 0x7ff803fc01fc2306 0x77ff803fc01fc230

def z473 : W := mkw 0x0e28026809141302 0x30e2802680914130 0x6c3803e00f1c3f06 0x66c3803e00f1c3f0

def z474 : W := mkw 0x5feb93fe4fb63f86 0x35feb93fe4fb63f8 0x7fff83fc0ffc3f06 0x77fff83fc0ffc3f0

def z475 : W := mkw 0xffefd7ff5ff7bfe6 0x3ffefd7ff5ff7bfe 0xffffffffffffffff 0xffffffffffffffff

def z476 : W := mkw 0x0ee983fe0fb63f82 0x30ee983fe0fb63f8 0xffff83fe0fff3fc7 0x7ffff83fe0fff3fc

def z477 : W := mkw 0x4ffa3b7cedb43b02 0xf4ffa3b7cedb43b0 0x7ff81ffc7ffc3f06 0x77ff81ffc7ffc3f0

def z478 : W := mkw 0x0116780000000000 0x4011678000000000 0x8007fc0000000000 0x08007fc000000000

def z479 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x9bc7fc000e03c008 0x29bc7fc000e03c00

def z480 : W := mkw 0x3e6084000fdbc001 0x13e6084000fdbc00 0x3ff800000fffc008 0x73ff800000fffc00

def z481 : W := mkw 0x0e6000040db43b02 0x10e6000040db43b0 0x3ff800000ffc3f06 0x73ff800000ffc3f0

def z482 : W := mkw 0x3f76fc041fffe151 0x53f76fc041fffe15 0xbffffc000fffe3ff 0xfbffffc000fffe3f

def z483 : W := mkw 0x5102140050410044 0x0510214005041004 0x00001c0070000000 0x000001c007000000

def z484 : W := mkw 0xac0542c3090096a0 0x0ac0542c3090096a 0x440063e38100ffff 0x8440063e38100fff

def z485 : W := mkw 0x4fb7799240000000 0x44fb779924000000 0xdfffff9e70000000 0x7dfffff9e7000000

def z486 : W := mkw 0xc08103d340000000 0xac08103d34000000 0x0000038000000000 0x0000003800000000

def z487 : W := mkw 0x0ee8037c04a02800 0x20ee8037c04a0280 0x7ff803fc0ee03c04 0x77ff803fc0ee03c0

def z488 : W := mkw 0x51c3159654e12844 0x051c3159654e1284 0xdbc79f9e70e00000 0x7dbc79f9e70e0000

def z489 : W := mkw 0x7ffefd38efdbc001 0xf7ffefd38efdbc00 0xbffffc1c7fffc008 0x7bffffc1c7fffc00

def z490 : W := mkw 0x304080000f928001 0x1304080000f92800 0x000000000e000000 0x0000000000e00000

def z491 : W := mkw 0xbf67d2c30f9296a1 0x5bf67d2c30f9296a 0x1bc783800e001c00 0x21bc783800e001c0

def z492 : W := mkw 0x8e3d6aeba0000000 0xe8e3d6aeba000000 0xcc3fe3e380000000 0x6cc3fe3e38000000

def z493 : W := mkw 0x419b3dbef06d6150 0x0419b3dbef06d615 0xfffffffff1ffe3ff 0xffffffffff1ffe3f

def z494 : W := mkw 0x51c3959246c30c84 0x051c3959246c30c8 0xbbc79f800ee31c00 0x7bbc79f800ee31c0

def z495 : W := mkw 0x0018282ca02c6110 0x00018282ca02c611 0x6438607d81fce33e 0xd6438607d81fce33

def z496 : W := mkw 0x0040000404b42902 0x10040000404b4290 0x0000000000fc0000 0x00000000000fc000

def z497 : W := mkw 0x115abc2cb6ef6150 0x0115abc2cb6ef615 0xfffffc7fffffe3ff 0xffffffc7fffffe3f

def z498 : W := mkw 0x3f77fc820fdbc481 0x53f77fc820fdbc48 0xffffff820ffffccd 0x7ffffff820ffffcc

def z499 : W := mkw 0xc08903fbe00016a0 0xac08903fbe00016a 0x400003fff0003ff7 0x8400003fff0003ff

def z500 : W := mkw 0x0ef82f7c0dfd7b02 0x30ef82f7c0dfd7b0 0xfff87ffc0fffff0e 0x7fff87ffc0fffff0

def z501 : W := mkw 0x5fe393d24f921e86 0x35fe393d24f921e8 0x1bc783800e001c00 0x21bc783800e001c0

def z502 : W := mkw 0x53fa3d38e4d94001 0xf53fa3d38e4d9400 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z503 : W := mkw 0x2e24400009108001 0x52e2440000910800 0x0000000000000000 0x0000000000000000

def z504 : W := mkw 0x3f66d4000fdbc001 0x53f66d4000fdbc00 0x3bc780000fffc008 0x23bc780000fffc00

def z505 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x6c0783e00f003f06 0x66c0783e00f003f0

def z506 : W := mkw 0xaeedc3ff0fb6bfa2 0x3aeedc3ff0fb6bfa 0x7fff83fc0ffc3f06 0x77fff83fc0ffc3f0

def z507 : W := mkw 0xae3deaebab0296a0 0xeae3deaebab0296a 0xec3fe3e38f03ffff 0xeec3fe3e38f03fff

def z508 : W := mkw 0x304084040ffffb03 0x1304084040ffffb0 0x200000000fffff0e 0x0200000000fffff0

def z509 : W := mkw 0xcfff7bffe4b42902 0xfcfff7bffe4b4290 0xdffffffff0fc0000 0x7dffffffff0fc000

def z510 : W := mkw 0xefbffbfbeb028000 0xeefbffbfbeb02800 0xffffffffff03c008 0x7ffffffffff03c00

def z511 : W := mkw 0x02e8013c04b42902 0x302e8013c04b4290 0x77f8007c01fc2306 0x577f8007c01fc230

def z512 : W := mkw 0x4ee903fe5db43fc6 0x34ee903fe5db43fc 0x7ff803fe7ffc3fc7 0x77ff803fe7ffc3fc

def z513 : W := mkw 0x8f377ac300000000 0x48f377ac30000000 0xdfffffe380000000 0x7dfffffe38000000

def z514 : W := mkw 0x0001008200000000 0x0000100820000000 0xc807838200000000 0x6c80783820000000

def z515 : W := mkw 0x1f76fc0006c30000 0x41f76fc0006c3000 0xbffffc000ee30000 0x7bffffc000ee3000

def z516 : W := mkw 0x1ee8877c1ff73fc6 0x31ee8877c1ff73fc 0x7ff803fc0fff3fc7 0x77ff803fc0fff3fc

def z517 : W := mkw 0xac0542c309009220 0x0ac0542c30900922 0xcc07e3e38100c33a 0xecc07e3e38100c33

def z518 : W := mkw 0xae346a410918d221 0x5ae346a410918d22 0x04386061811cc33a 0x804386061811cc33

def z519 : W := mkw 0x200000000918c001 0x1200000000918c00 0x00000000011cc008 0x000000000011cc00

def z520 : W := mkw 0x3156fc0006cbc001 0x43156fc0006cbc00 0xbbc7fc000ee3c008 0x7bbc7fc000ee3c00

def z521 : W := mkw 0x200080000b028000 0x0200080000b02800 0x200000000f03c008 0x0200000000f03c00

def z522 : W := mkw 0x8c0542c300000000 0x08c0542c30000000 0x0807838000000000 0x2080783800000000

def z523 : W := mkw 0xcfbf7bffe0242100 0xecfbf7bffe024210 0xfffffffff1fc2306 0x7fffffffff1fc230

def z524 : W := mkw 0x8e24424100000000 0xe8e2442410000000 0x0000000000000000 0x0000000000000000

def z525 : W := mkw 0x2004c00002028000 0x02004c0000202800 0x8007e0000003c008 0x08007e0000003c00

def z526 : W := mkw 0x311efc2cb26fe151 0x4311efc2cb26fe15 0xe43ffc7ff1ffe3ff 0xde43ffc7ff1ffe3f

def z527 : W := mkw 0x51839592524304c4 0x051839592524304c 0xdbc79f9e700300c1 0x7dbc79f9e700300c

def z528 : W := mkw 0xfffffffbefdbd6a1 0xffffffffbefdbd6a 0xffffffffffffffff 0xffffffffffffffff

def z529 : W := mkw 0x5fe395965ff32cc4 0x15fe395965ff32cc 0xffff9f9e7fff3cc5 0x7ffff9f9e7fff3cc

def z530 : W := mkw 0x0000000000000000 0x0000000000000000 0x40000063800023f7 0x840000063800023f

def z531 : W := mkw 0xcfbf7bfff0202cc4 0xecfbf7bfff0202cc 0xdffffffff0003cc5 0x7dffffffff0003cc

def z532 : W := mkw 0xac05c0830b0284a0 0x0ac05c0830b0284a 0xac07e0038f03c0f9 0xeac07e0038f03c0f

def z533 : W := mkw 0x0332380000000000 0x4033238000000000 0x13f81c0000000000 0x113f81c000000000

def z534 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xe0381c1e70ff20c5 0x5e0381c1e70ff20c

def z535 : W := mkw 0x43bb39bae0000000 0xe43bb39bae000000 0xdbff9f9e70000000 0x7dbff9f9e7000000

def z536 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xc4387c7ff0fc0000 0x5c4387c7ff0fc000

def z537 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xac07e3800f03dc08 0x6ac07e3800f03dc0

def z538 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x3bc783800ee33cc5 0x23bc783800ee33cc

def z539 : W := mkw 0x3050ac000fdbc001 0x13050ac000fdbc00 0xa4387c000fffc008 0x5a4387c000fffc00

def z540 : W := mkw 0x41123800e0000000 0xc41123800e000000 0x00001c0070000000 0x000001c007000000

def z541 : W := mkw 0xcfe753d34d901a02 0xfcfe753d34d901a0 0x1bc783800e001c00 0x21bc783800e001c0

def z542 : W := mkw 0xddc7d7d756e32cc4 0x0ddc7d7d756e32cc 0xffc7fffffee33cc5 0x7ffc7fffffee33cc

def z543 : W := mkw 0x51c3919246820c84 0x051c3919246820c8 0xdbc79f9e7e001c00 0x7dbc79f9e7e001c0

def z544 : W := mkw 0xac05c2c3020284a0 0x0ac05c2c3020284a 0xcc07e3e38003c0f9 0xecc07e3e38003c0f

def z545 : W := mkw 0x2018ac2cbb6ff7f0 0x02018ac2cbb6ff7f 0xe4387c7fffffffff 0xde4387c7ffffffff

def z546 : W := mkw 0xa005c083020284a0 0x0a005c083020284a 0xe407e0638103e3ff 0xce407e0638103e3f

def z547 : W := mkw 0x8000024100001220 0x0800002410000122 0x0000006180000332 0x8000000618000033

def z548 : W := mkw 0xac15eec3bb4bd6f0 0x0ac15eec3bb4bd6f 0xec07ffe3ff03ffff 0xeec07ffe3ff03fff

def z549 : W := mkw 0xcfbf7bfff0242150 0xecfbf7bfff024215 0xdffffffff00023f7 0xfdffffffff00023f

def z550 : W := mkw 0xfffffbfbef928001 0xffffffbfbef92800 0xdffffffffe000000 0x7dffffffffe00000

def z551 : W := mkw 0x8ebc6b79a0000000 0xe8ebc6b79a000000 0x5ff863fd80000000 0x75ff863fd8000000

def z552 : W := mkw 0x8f3e7a69a0000000 0xe8f3e7a69a000000 0x9ffffc6180000000 0x79ffffc618000000

def z553 : W := mkw 0xe117f883e20284a0 0xce117f883e20284a 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z554 : W := mkw 0x0c00024009001200 0x00c0002400900120 0xec0063e38f03ffff 0xeec0063e38f03fff

def z555 : W := mkw 0x3372bc000fdbc001 0x53372bc000fdbc00 0x33f81c000fffc008 0x133f81c000fffc00

def z556 : W := mkw 0xc107508340000000 0xcc10750834000000 0x0007800000000000 0x0000780000000000

def z557 : W := mkw 0xac15eec30b4bd6a0 0x0ac15eec30b4bd6a 0xec3fffe38fffffff 0xfec3fffe38ffffff

def z558 : W := mkw 0x1362100004900001 0x5136210000490000 0x13c0000000000000 0x013c000000000000

def z559 : W := mkw 0xcfff7bfbed900000 0xfcfff7bfbed90000 0xfffffffffffc0000 0x7fffffffffffc000

def z560 : W := mkw 0x51c2151454e12844 0x051c2151454e1284 0x7bc01f9c7ee03c04 0x77bc01f9c7ee03c0

def z561 : W := mkw 0x50c1859656e32cc4 0x050c1859656e32cc 0x6000039e7ee33cc5 0x06000039e7ee33cc

def z562 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xc0007c7ff003e3ff 0x8c0007c7ff003e3f

def z563 : W := mkw 0xacc5c3d70fa2bea0 0x0acc5c3d70fa2bea 0xffc7e3ff8fe3ffff 0xfffc7e3ff8fe3fff

def z564 : W := mkw 0x2c04c0000b0296a0 0x02c04c0000b0296a 0xac07e0000f03ffff 0xeac07e0000f03fff

def z565 : W := mkw 0x0c00024009001200 0x00c0002400900120 0x080003800e001c00 0x2080003800e001c0

def z566 : W := mkw 0x0000000410202cc4 0x00000000410202cc 0x0000000000003cc5 0x00000000000003cc

def z567 : W := mkw 0xac05c6c71b6ff7f0 0x0ac05c6c71b6ff7f 0xec07e3e38fffffff 0xeec07e3e38ffffff

def z568 : W := mkw 0x511bbcaef26f65d4 0x0511bbcaef26f65d 0xe43ffc7ff1ffe3ff 0xde43ffc7ff1ffe3f

def z569 : W := mkw 0xdffffffbe6c30000 0xedffffffbe6c3000 0xfffffffffee30000 0x7fffffffffee3000

def z570 : W := mkw 0xd1c397d756e33ee4 0x0d1c397d756e33ee 0xfbc79ffffee33ff7 0xffbc79ffffee33ff

def z571 : W := mkw 0x30008400024bc001 0x030008400024bc00 0x000000000003c008 0x0000000000003c00

def z572 : W := mkw 0x00102c0000494000 0x000102c000049400 0x80007c000003c008 0x080007c000003c00

def z573 : W := mkw 0x40010082500004c4 0x040010082500004c 0x00000002700000c1 0x000000002700000c

def z574 : W := mkw 0xaee5c3d30f929ea2 0x3aee5c3d30f929ea 0x1bc783800e001c00 0x21bc783800e001c0

def z575 : W := mkw 0x204080040fb6bfa2 0x1204080040fb6bfa 0x200000000fffffff 0x8200000000ffffff

def z576 : W := mkw 0x0ea8037809001200 0x20ea803780900120 0x7ff803fc0f003f06 0x77ff803fc0f003f0

def z577 : W := mkw 0x2e7468000d98c001 0x52e7468000d98c00 0x3ff860000ffcc008 0x73ff860000ffcc00

def z578 : W := mkw 0x5fe397d65ff33ec6 0x35fe397d65ff33ec 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z579 : W := mkw 0xfdc7d3d34f829ea4 0x0fdc7d3d34f829ea 0xffc7e3e38f03ffff 0xeffc7e3e38f03fff

def z580 : W := mkw 0x4081819652222cc4 0x04081819652222cc 0xe807839e7e033cc5 0x6e807839e7e033cc

def z581 : W := mkw 0x00182828a0000000 0x000182828a000000 0xe4387c7ff103e3ff 0xde4387c7ff103e3f

def z582 : W := mkw 0xac1deaebab0ed7b0 0x0ac1deaebab0ed7b 0xec3fe3e38f1fffff 0xeec3fe3e38f1ffff

def z583 : W := mkw 0x0008002c00242100 0x00008002c0024210 0xe438607f81ffe3ff 0xde438607f81ffe3f

def z584 : W := mkw 0xcebd6bfbe0000000 0xecebd6bfbe000000 0x443863fff0000000 0x0443863fff000000

def z585 : W := mkw 0xfff7ffd75ffbfee5 0x5fff7ffd75ffbfee 0xffffffffffffffff 0xffffffffffffffff

def z586 : W := mkw 0x0088037800000000 0x2008803780000000 0x400003fc00000000 0x0400003fc0000000

def z587 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x64381c7c71fc2306 0x564381c7c71fc230

def z588 : W := mkw 0x00182c28b0494050 0x000182c28b049405 0xc4387c7ff003c0f9 0xdc4387c7ff003c0f

def z589 : W := mkw 0x51c2111044800804 0x051c211104480080 0x13c0000000000000 0x013c000000000000

def z590 : W := mkw 0x3f7efc2cbfffe151 0x53f7efc2cbfffe15 0xbffffc1c7fffc008 0x7bffffc1c7fffc00

def z591 : W := mkw 0xae65c2c30f9296a0 0x1ae65c2c30f9296a 0xffffe3e38fffffff 0xfffffe3e38ffffff

def z592 : W := mkw 0xbf77fc830fdbc4a1 0x5bf77fc830fdbc4a 0xbffffc038fffc0f9 0xfbffffc038fffc0f

def z593 : W := mkw 0x1040040004d94001 0x11040040004d9400 0x0000000000fc0000 0x00000000000fc000

def z594 : W := mkw 0x7ff6fd145ffbe845 0x57ff6fd145ffbe84 0xbffffc1c7fffc008 0x7bffffc1c7fffc00

def z595 : W := mkw 0x004000000d901a02 0x1004000000d901a0 0x000000000e001c00 0x0000000000e001c0

def z596 : W := mkw 0x00c0011404a02800 0x000c0011404a0280 0x13c0001c00e00000 0x113c0001c00e0000

def z597 : W := mkw 0x5feb97fe56e32cc4 0x25feb97fe56e32cc 0xffff9ffe7ee33cc5 0x7ffff9ffe7ee33cc

def z598 : W := mkw 0x0088013c00242902 0x20088013c0024290 0x0000001c00000000 0x00000001c0000000

def z599 : W := mkw 0x0230280000184001 0x5023028000018400 0x00380000001c0000 0x000380000001c000

def z600 : W := mkw 0x0000040410612040 0x0000004041061204 0xe4007c7ff1e3e3ff 0xde4007c7ff1e3e3f

def z601 : W := mkw 0x004004041dfd7b52 0x1004004041dfd7b5 0x200000000fffffff 0x8200000000ffffff

def z602 : W := mkw 0x2c0082400b0296a0 0x02c0082400b0296a 0x6c0003e00f03ffff 0xe6c0003e00f03fff

def z603 : W := mkw 0x2c1cec2cbb6fe150 0x02c1cec2cbb6fe15 0xec3ffc7fffffe3ff 0xfec3ffc7fffffe3f

def z604 : W := mkw 0x0001008200000480 0x0000100820000048 0x4000038200003cc5 0x04000038200003cc

def z605 : W := mkw 0x53fa3d3cf4e12844 0xe53fa3d3cf4e1284 0x13f81c1c70e00000 0x113f81c1c70e0000

def z606 : W := mkw 0x13723c0004d94001 0x513723c0004d9400 0xb7f87c0001ffc008 0x5b7f87c0001ffc00

def z607 : W := mkw 0x51c2151454e12844 0x051c2151454e1284 0xf3c01c1e70e320c5 0x5f3c01c1e70e320c

def z608 : W := mkw 0x3f7efc28afdbc001 0x53f7efc28afdbc00 0xfffffc7fffffc008 0x7fffffc7fffffc00

def z609 : W := mkw 0xac45c2c70fb6bfa2 0x1ac45c2c70fb6bfa 0xec07e3e38fffffff 0xeec07e3e38ffffff

def z610 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x480783e38e003ff7 0xa480783e38e003ff

def z611 : W := mkw 0x5ff7fd9656e32cc4 0x45ff7fd9656e32cc 0xffffff9e7ee33cc5 0x7ffffff9e7ee33cc

def z612 : W := mkw 0x4183119650202cc4 0x04183119650202cc 0xdbc79f9e70003cc5 0x7dbc79f9e70003cc

def z613 : W := mkw 0x00182c28b04d4150 0x000182c28b04d415 0x84387c63f11fc3fb 0x884387c63f11fc3f

def z614 : W := mkw 0x00000000000016a0 0x000000000000016a 0x0000000000003ff7 0x80000000000003ff

def z615 : W := mkw 0x53f3bd9656fb6cc5 0x553f3bd9656fb6cc 0xfbff9f9e7eff3cc5 0x7fbff9f9e7eff3cc

def z616 : W := mkw 0xcf3f7aebe0000000 0xecf3f7aebe000000 0x843ffc63f0000000 0x0843ffc63f000000

def z617 : W := mkw 0x02e8013c0db43b02 0x302e8013c0db43b0 0x33f8001c0ffc3f06 0x133f8001c0ffc3f0

def z618 : W := mkw 0xbf67d2c30f9296a1 0x5bf67d2c30f9296a 0xffc7e3e38f03ffff 0xeffc7e3e38f03fff

def z619 : W := mkw 0x0000000000000000 0x0000000000000000 0x200000000103e3ff 0x8200000000103e3f

def z620 : W := mkw 0x0e20000009100000 0x10e2000000910000 0x04380000011c0000 0x004380000011c000

def z621 : W := mkw 0x0c182e6cb96d7350 0x00c182e6cb96d735 0xec387fffffffffff 0xfec387ffffffffff

def z622 : W := mkw 0xa01decafb26fe5f0 0x0a01decafb26fe5f 0xe43ffc7ff1ffe3ff 0xde43ffc7ff1ffe3f

def z623 : W := mkw 0xcfaf53fbe0000000 0xecfaf53fbe000000 0x5bc783fff0000000 0x25bc783fff000000

def z624 : W := mkw 0x00c0011004800800 0x000c001100480080 0x1bc003800e001c00 0x21bc003800e001c0

def z625 : W := mkw 0x0000000400243b02 0x00000000400243b0 0x0000000000003f06 0x00000000000003f0

def z626 : W := mkw 0x0000040010494050 0x0000004001049405 0x000000000003c0f9 0x8000000000003c0f

def z627 : W := mkw 0x200080000b0296a0 0x0200080000b0296a 0xe40060638f03ffff 0xce40060638f03fff

def z628 : W := mkw 0xc19f7bfbe0000000 0xec19f7bfbe000000 0xc007fffff0000000 0x0c007fffff000000

def z629 : W := mkw 0x200180820b0296a0 0x0200180820b0296a 0xe80783820f03ffff 0xee80783820f03fff

def z630 : W := mkw 0x5143948256c304c4 0x05143948256c304c 0xbbc79c027ee300c1 0x7bbc79c027ee300c

def z631 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x80387c1ff0ffc0f9 0x980387c1ff0ffc0f

def z632 : W := mkw 0x1fea977c0ff73b02 0x31fea977c0ff73b0 0xffff9ffc0fff3f06 0x7ffff9ffc0fff3f0

def z633 : W := mkw 0x0ee003540db43b02 0x30ee003540db43b0 0x3bc003800ffc3f06 0x23bc003800ffc3f0

def z634 : W := mkw 0xcc8d43fbe0000000 0xacc8d43fbe000000 0xcc07e3fff0000000 0x6cc07e3fff000000

def z635 : W := mkw 0x0080035000001a02 0x20080035000001a0 0x0000038000001c00 0x00000038000001c0

def z636 : W := mkw 0xac05c6c71b63b6e0 0x0ac05c6c71b63b6e 0xec07ffffffe3ffff 0xfec07ffffffe3fff

def z637 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x8807e3838e03dcf9 0xa8807e3838e03dcf

def z638 : W := mkw 0x00080028a0040110 0x000080028a004011 0x0000006180000332 0x8000000618000033

def z639 : W := mkw 0xa015ec83b24bc4f0 0x0a015ec83b24bc4f 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z640 : W := mkw 0x13fa3d3c04fd6903 0x713fa3d3c04fd690 0x13f81c1c00fc0000 0x113f81c1c00fc000

def z641 : W := mkw 0x0e20000000000000 0x00e2000000000000 0x1ff8000000000000 0x71ff800000000000

def z642 : W := mkw 0xa005c0830b0296a0 0x0a005c0830b0296a 0xa007e0038f03ffff 0x8a007e0038f03fff

def z643 : W := mkw 0x8ee903ff0db43fa2 0x38ee903ff0db43fa 0x7ff803ff8ffc3ff7 0xf7ff803ff8ffc3ff

def z644 : W := mkw 0x3c44c4000fdbc001 0x13c44c4000fdbc00 0xac07e0000fffc008 0x6ac07e0000fffc00

def z645 : W := mkw 0xa005c2c3020296a0 0x0a005c2c3020296a 0xc007e3e38003ffff 0x8c007e3e38003fff

def z646 : W := mkw 0x0000024000001200 0x0000002400000120 0x400003e000003f06 0x0400003e000003f0

def z647 : W := mkw 0x2c04c2400b029200 0x02c04c2400b02920 0xec07e3e00f03ff0e 0x6ec07e3e00f03ff0

def z648 : W := mkw 0x3fe6d3500f929a03 0x73fe6d3500f929a0 0x1bc783800e001c00 0x21bc783800e001c0

def z649 : W := mkw 0x00582c2cbdfd7b52 0x100582c2cbdfd7b5 0xe4387c7fffffffff 0xde4387c7ffffffff

def z650 : W := mkw 0x8eed43ff0db43b02 0x38eed43ff0db43b0 0xffffe3ff8ffc3f06 0x7ffffe3ff8ffc3f0

def z651 : W := mkw 0x0000040010410040 0x0000004001041004 0x80001c02700300c1 0x080001c02700300c

def z652 : W := mkw 0xac05c2c30b028000 0x0ac05c2c30b02800 0xec07e3e38f03c008 0x6ec07e3e38f03c00

def z653 : W := mkw 0x201468000008c001 0x4201468000008c00 0x000060000000c008 0x0000060000000c00

def z654 : W := mkw 0x4feb13fe4db43b02 0x34feb13fe4db43b0 0xffff9ffe7ffc3f06 0x7ffff9ffe7ffc3f0

def z655 : W := mkw 0xc3bb3bfbe0000000 0xec3bb3bfbe000000 0x53f81ffff0000000 0x153f81ffff000000

def z656 : W := mkw 0x43ba3938e0000000 0xe43ba3938e000000 0xd7f87c7ff0000000 0x5d7f87c7ff000000

def z657 : W := mkw 0xed17fac3eb0296a0 0xced17fac3eb0296a 0xec07ffe3ff03ffff 0xeec07ffe3ff03fff

def z658 : W := mkw 0x0f3e7c2cb06d6150 0x40f3e7c2cb06d615 0xfffffc7ff1ffe3ff 0xffffffc7ff1ffe3f

def z659 : W := mkw 0x3058ac2cbfffe151 0x13058ac2cbfffe15 0xe4387c7fffffe3ff 0xde4387c7fffffe3f

def z660 : W := mkw 0x02382828a0000000 0xe02382828a000000 0x0038000000000000 0x0003800000000000

def z661 : W := mkw 0x0008002cb0242150 0x00008002cb024215 0xe400607ff103e3ff 0xce400607ff103e3f

def z662 : W := mkw 0xc08103d750203ee4 0x0c08103d750203ee 0x400003fff0003ff7 0x8400003fff0003ff

def z663 : W := mkw 0x0008002800000000 0x0000800280000000 0x4438007c00000000 0x54438007c0000000

def z664 : W := mkw 0xcfb77bd340000000 0xecfb77bd34000000 0x9fffff8000000000 0x79fffff800000000

def z665 : W := mkw 0xcea903fbe0000000 0xacea903fbe000000 0x5ff803fff0000000 0x75ff803fff000000

def z666 : W := mkw 0x51c3959256c30cc4 0x051c3959256c30cc 0x9bc79f827e031cc1 0x29bc79f827e031cc

def z667 : W := mkw 0x02e0011004900802 0x302e001100490080 0x13c0000000000000 0x013c000000000000

def z668 : W := mkw 0xc0992bfbe0000000 0xac0992bfbe000000 0xc4387ffff0000000 0x5c4387ffff000000

def z669 : W := mkw 0x0c0182c20b021680 0x00c0182c20b02168 0xec0783e20f033fc7 0x6ec0783e20f033fc

def z670 : W := mkw 0x0c00024009001200 0x00c0002400900120 0x0400006001000302 0x0040000600100030

def z671 : W := mkw 0x2000000009009220 0x0200000000900922 0x000000000100c33a 0x8000000000100c33

def z672 : W := mkw 0xac04424109009220 0x0ac0442410900922 0xe40060638103e3ff 0xce40060638103e3f

def z673 : W := mkw 0x3ff6fd140ffbe801 0x53ff6fd140ffbe80 0xffffff9c0ffffc0c 0x7ffffff9c0ffffc0

def z674 : W := mkw 0x0228002800140102 0x3022800280014010 0x00380000001c0000 0x000380000001c000

def z675 : W := mkw 0x3f76fc040ffffb03 0x53f76fc040ffffb0 0xbffffc000fffff0e 0x7bffffc000fffff0

def z676 : W := mkw 0xcfbf7ffbe0494000 0xecfbf7ffbe049400 0xfffffffff1ffc008 0x7fffffffff1ffc00

def z677 : W := mkw 0x0000000000000000 0x0000000000000000 0xa40060000103c008 0x4a40060000103c00

def z678 : W := mkw 0xbf7ffeefbffff7f1 0x5bf7ffeefbffff7f 0xffffffffffffffff 0xffffffffffffffff

def z679 : W := mkw 0x0ee8077c1df53b42 0x30ee8077c1df53b4 0xfff81ffe7fff3fc7 0x7fff81ffe7fff3fc

def z680 : W := mkw 0x2c04c0000b028000 0x02c04c0000b02800 0xec07e0638f03e3ff 0xeec07e0638f03e3f

def z681 : W := mkw 0x51cb95bef6e72dd4 0x051cb95bef6e72dd 0xfbc79ffffee33ff7 0xffbc79ffffee33ff

def z682 : W := mkw 0x00d82d3cb4ed6950 0x000d82d3cb4ed695 0xfff87fffffffffff 0xffff87ffffffffff

def z683 : W := mkw 0xfdc7d3d34f829ea4 0x0fdc7d3d34f829ea 0x1bc783800e001c00 0x21bc783800e001c0

def z684 : W := mkw 0x8e3c6a69a00c4110 0xe8e3c6a69a00c411 0x04386061811cc33a 0x804386061811cc33

def z685 : W := mkw 0x8c0542c300000000 0x08c0542c30000000 0xec07e3e38103e3ff 0xeec07e3e38103e3f

def z686 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x93c79c1e70e300c1 0x193c79c1e70e300c

def z687 : W := mkw 0x40992dbef06d6dd4 0x040992dbef06d6dd 0xe4387ffff1ffffff 0xde4387ffff1fffff

def z688 : W := mkw 0xf117fc83e24bc001 0xcf117fc83e24bc00 0x8007fc03f003c008 0x08007fc03f003c00

def z689 : W := mkw 0x4183159650612040 0x0418315965061204 0xfbc79f9e70e320c5 0x7fbc79f9e70e320c

def z690 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xcc07e3e38e001c00 0x6cc07e3e38e001c0

def z691 : W := mkw 0x0008002800040100 0x0000800280004010 0x04380060011c0302 0x004380060011c030

def z692 : W := mkw 0x0eb82b78a0000000 0x20eb82b78a000000 0xdff87ffff0000000 0x7dff87ffff000000

def z693 : W := mkw 0xdffffffff6ef6dd4 0xedffffffff6ef6dd 0xffffffffffffffff 0xffffffffffffffff

def z694 : W := mkw 0x0c00000009000000 0x00c0000000900000 0x2c0000000f000000 0x62c0000000f00000

def z695 : W := mkw 0x00982f7cb06d7b52 0x200982f7cb06d7b5 0xe4387ffff1ffffff 0xde4387ffff1fffff

def z696 : W := mkw 0x0018282cb0242150 0x00018282cb024215 0xc4387c7ff00023f7 0xdc4387c7ff00023f

def z697 : W := mkw 0x51d3bd9656eb6cc4 0x051d3bd9656eb6cc 0xffffff9e7ffffccd 0x7ffffff9e7ffffcc

def z698 : W := mkw 0x0008026800041302 0x2000802680004130 0x0000006000000302 0x0000000600000030

def z699 : W := mkw 0x7fe7d5965ff3acc5 0x57fe7d5965ff3acc 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z700 : W := mkw 0x0ee803780d901a02 0x30ee803780d901a0 0x5ff803fc0e001c00 0x75ff803fc0e001c0

def z701 : W := mkw 0x80010083000004a0 0x080010083000004a 0x00000003800000f1 0x800000003800000f

def z702 : W := mkw 0xa004400100008020 0x0a00440010000802 0x000060018000c038 0x8000060018000c03

def z703 : W := mkw 0x800102c3000016a0 0x0800102c3000016a 0x0000038000001c00 0x00000038000001c0

def z704 : W := mkw 0x2e346c000959c001 0x52e346c000959c00 0xa4387c0001ffc008 0x5a4387c0001ffc00

def z705 : W := mkw 0x0e6802680d941302 0x30e6802680d94130 0x3ff800600ffc0302 0x73ff800600ffc030

def z706 : W := mkw 0xac1c6e6db96df370 0x0ac1c6e6db96df37 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z707 : W := mkw 0xae25c2c30b1296a1 0x5ae25c2c30b1296a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z708 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0x000000000ee01c00 0x0000000000ee01c0

def z709 : W := mkw 0x5113bc82524b44c5 0x45113bc82524b44c 0x80079c02700300c1 0x080079c02700300c

def z710 : W := mkw 0x51c3959656eb6cc4 0x051c3959656eb6cc 0xfbc79f9e7ffffccd 0x7fbc79f9e7ffffcc

def z711 : W := mkw 0x4fa7519240000000 0x44fa751924000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z712 : W := mkw 0xa2edc1bf06b6ada2 0x3a2edc1bf06b6ada 0x93ffe01f80ffc0f9 0x993ffe01f80ffc0f

def z713 : W := mkw 0x00102c0410696040 0x000102c041069604 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z714 : W := mkw 0x011a3828a0000000 0x0011a3828a000000 0xdffffc7ff0000000 0x7dffffc7ff000000

def z715 : W := mkw 0x3d56fc000fcbc000 0x03d56fc000fcbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z716 : W := mkw 0x51c3959656ef6dd4 0x051c3959656ef6dd 0xfbc79f9e7eff3cc5 0x7fbc79f9e7eff3cc

def z717 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xfffffc1e7fffc008 0x7fffffc1e7fffc00

def z718 : W := mkw 0x02e8013c04b42902 0x302e8013c04b4290 0x1bf8039c0efc1c00 0x31bf8039c0efc1c0

def z719 : W := mkw 0x4183119240000c84 0x04183119240000c8 0xdbc79f9e70001c00 0x7dbc79f9e70001c0

def z720 : W := mkw 0x419b39bae00c4110 0x0419b39bae00c411 0xdffffffff11cc33a 0xfdffffffff11cc33

def z721 : W := mkw 0x4d8313d240000000 0x04d8313d24000000 0xdfc79ffe70000000 0x7dfc79ffe7000000

def z722 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xdbc79f9e7ee01c00 0x7dbc79f9e7ee01c0

def z723 : W := mkw 0xcd8f53fbe0000000 0xacd8f53fbe000000 0xdfc7fffff0000000 0x7dfc7fffff000000

def z724 : W := mkw 0x0ee8037cadb43b02 0x30ee8037cadb43b0 0x7ff803fffffc3f06 0x77ff803fffffc3f0

def z725 : W := mkw 0xc08903ffe0242902 0xac08903ffe024290 0x400003fff0000000 0x0400003fff000000

def z726 : W := mkw 0x1143948616e324c0 0x01143948616e324c 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z727 : W := mkw 0x4183119240000000 0x0418311924000000 0xffc7fffff103e3ff 0xfffc7fffff103e3f

def z728 : W := mkw 0x0f767c000dd94000 0x50f767c000dd9400 0xbffffc000fffc008 0x7bffffc000fffc00

def z729 : W := mkw 0x1372bc0006db4001 0x51372bc0006db400 0xbffffc000fffc008 0x7bffffc000fffc00

def z730 : W := mkw 0x304084041ffbfee5 0x1304084041ffbfee 0x200000000fffffff 0x8200000000ffffff

def z731 : W := mkw 0x2eec437c0db4bb02 0x32eec437c0db4bb0 0x7ff863fc0ffcff0e 0x77ff863fc0ffcff0

def z732 : W := mkw 0xf0c987fbefdbc001 0xbf0c987fbefdbc00 0x600003ffffffc008 0x0600003ffffffc00

def z733 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xec07ffffff03ffff 0xfec07ffffff03fff

def z734 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x5bf803fc0efc3f06 0x35bf803fc0efc3f0

def z735 : W := mkw 0xc3bf79bbe0000000 0xec3bf79bbe000000 0x13ff9c1c70000000 0x113ff9c1c7000000

def z736 : W := mkw 0x3f76fe400fdbd203 0x73f76fe400fdbd20 0xbffffc000fffc008 0x7bffffc000fffc00

def z737 : W := mkw 0xcfbf7bfbe0000c84 0xecfbf7bfbe0000c8 0xdffffffff0001c00 0x7dffffffff0001c0

def z738 : W := mkw 0x0ee803780d941b02 0x30ee803780d941b0 0x3ff803e00ffc1f02 0x73ff803e00ffc1f0

def z739 : W := mkw 0x0ee003540db03a02 0x30ee003540db03a0 0x7ff8039c0ffc3c04 0x77ff8039c0ffc3c0

def z740 : W := mkw 0xb117fc83b24bc4f1 0x4b117fc83b24bc4f 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z741 : W := mkw 0xbf76fe410fdbc001 0xfbf76fe410fdbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z742 : W := mkw 0x319eff7c026ffb03 0x6319eff7c026ffb0 0xc007fffc0003ff0e 0x0c007fffc0003ff0

def z743 : W := mkw 0x3f76fc001fdbc041 0x53f76fc001fdbc04 0xbffffc027fffc0c9 0x7bffffc027fffc0c

def z744 : W := mkw 0xcfa757d7506d6150 0xecfa757d7506d615 0x3bc7838001ffe3ff 0xa3bc7838001ffe3f

def z745 : W := mkw 0x1f72bc000fdb4001 0x51f72bc000fdb400 0xbfff9c000fff0000 0x7bfff9c000fff000

def z746 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x9bfffc000effc008 0x39bfffc000effc00

def z747 : W := mkw 0xcfbf7bfbe0040110 0xecfbf7bfbe004011 0xdffffffff0000332 0xfdffffffff000033

def z748 : W := mkw 0xc19b3bfbe0000000 0xac19b3bfbe000000 0xdffffffff0000000 0x7dffffffff000000

def z749 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x3bc79f9c7ee33cc5 0x33bc79f9c7ee33cc

def z750 : W := mkw 0x408903fe40243b02 0x2408903fe40243b0 0x400003fe70003f06 0x0400003fe70003f0

def z751 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x97fffc7ff0000000 0x197fffc7ff000000

def z752 : W := mkw 0x1040840416fb6cc5 0x11040840416fb6cc 0x200000000eff3cc5 0x0200000000eff3cc

def z753 : W := mkw 0x3f6ed02cbfb6a151 0x53f6ed02cbfb6a15 0x5bc7807ffe0023f7 0xa5bc7807ffe0023f

def z754 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0xfff81ffe7ffc3f06 0x7fff81ffe7ffc3f0

def z755 : W := mkw 0x02e8013c0db43b02 0x302e8013c0db43b0 0x7bf8039c0ffc3f06 0x77bf8039c0ffc3f0

def z756 : W := mkw 0xc19f7bfbe0000000 0xec19f7bfbe000000 0xdbc7fffff0000000 0x7dbc7fffff000000

def z757 : W := mkw 0x1f767c000dd94001 0x51f767c000dd9400 0xbffffc000ffc0000 0x7bffffc000ffc000

def z758 : W := mkw 0x43be7938e0000000 0xe43be7938e000000 0x93fffc1c70000000 0x193fffc1c7000000

def z759 : W := mkw 0x0ee003540db03a00 0x10ee003540db03a0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z760 : W := mkw 0x51c3959656e72dc4 0x051c3959656e72dc 0xfbc79f9e7fff3fc7 0x7fbc79f9e7fff3fc

def z761 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x3fffe0000fffc008 0x23fffe0000fffc00

def z762 : W := mkw 0x4183919652222cc4 0x04183919652222cc 0xfbc79f9e7e033cc5 0x7fbc79f9e7e033cc

def z763 : W := mkw 0x9e7cee6db6e32cc4 0xe9e7cee6db6e32cc 0x243860618ee33cc5 0x0243860618ee33cc

def z764 : W := mkw 0x51c3959646e32800 0x051c3959646e3280 0xfbc79f9e7ee33c04 0x7fbc79f9e7ee33c0

def z765 : W := mkw 0x53fa3d3cf4ed6954 0xe53fa3d3cf4ed695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z766 : W := mkw 0x0e6002400d901200 0x10e6002400d90120 0x3ff803800ffc1c00 0x73ff803800ffc1c0

def z767 : W := mkw 0x3e74ec041ffbecc5 0x53e74ec041ffbecc 0x243860000ffffccd 0x0243860000ffffcc

def z768 : W := mkw 0xcfbf7bfbe0001a02 0xecfbf7bfbe0001a0 0xdffffffff0001c00 0x7dffffffff0001c0

def z769 : W := mkw 0xcfbf7bfbe9001200 0xecfbf7bfbe900120 0xdffffffffe001c00 0x7dffffffffe001c0

def z770 : W := mkw 0x8ebd6bfba0000000 0x28ebd6bfba000000 0xdffffffff0000000 0x7dffffffff000000

def z771 : W := mkw 0x5f2b96ea5b5717c6 0x35f2b96ea5b5717c 0x843f9c62711f03c3 0x0843f9c62711f03c

def z772 : W := mkw 0x8e3c6a69a9001200 0xe8e3c6a69a900120 0x0438606181000302 0x0043860618100030

def z773 : W := mkw 0x51c3959246c30c84 0x051c3959246c30c8 0xfbc79f9e7ee31c00 0x7fbc79f9e7ee31c0

def z774 : W := mkw 0x1f767c0004d94001 0x51f767c0004d9400 0xbffffc0001ffc008 0x7bffffc0001ffc00

def z775 : W := mkw 0xcfab13fbe0000000 0xacfab13fbe000000 0xdfff9ffff0000000 0x7dfff9ffff000000

def z776 : W := mkw 0x1058ac2cb6ef6dd4 0x01058ac2cb6ef6dd 0x243860618fffffff 0x8243860618ffffff

def z777 : W := mkw 0x2c04c2400b029200 0x02c04c2400b02920 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z778 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0x2c07e3e18f03ffff 0xa2c07e3e18f03fff

def z779 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xffffff800ffffc0c 0x7ffffff800ffffc0

def z780 : W := mkw 0xc08903ff50243fe6 0x2c08903ff50243fe 0x400003fff0003ff7 0x8400003fff0003ff

def z781 : W := mkw 0x3376fc0006dbc001 0x53376fc0006dbc00 0xbbfffc000effc008 0x7bbfffc000effc00

def z782 : W := mkw 0xc187519340000000 0xcc18751934000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z783 : W := mkw 0xcfaf53fbe0000000 0xecfaf53fbe000000 0xdbc79ffff0000000 0x7dbc79ffff000000

def z784 : W := mkw 0x0cc8037c0da43b00 0x00cc8037c0da43b0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z785 : W := mkw 0xcfa753d340000000 0xecfa753d34000000 0xdfc7fffff0000000 0x7dfc7fffff000000

def z786 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x7bf8039c0efc3c04 0x77bf8039c0efc3c0

def z787 : W := mkw 0x01123c0000494000 0x001123c000049400 0xbffffc0001ffc008 0x7bffffc0001ffc00

def z788 : W := mkw 0x43fa3d3cf4fd6952 0xf43fa3d3cf4fd695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z789 : W := mkw 0x3f76fc000fdbcc85 0x53f76fc000fdbcc8 0xbffffc000fffdc08 0x7bffffc000fffdc0

def z790 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffff103c008 0x7fffffffff103c00

def z791 : W := mkw 0x8eec437d0db43b02 0x38eec437d0db43b0 0x7ff863fd8ffc3f06 0x77ff863fd8ffc3f0

def z792 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x9bc79f9e7ee31cc1 0x39bc79f9e7ee31cc

def z793 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xbbff9c000eff0000 0x7bbff9c000eff000

def z794 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0xec387fffffffffff 0xfec387ffffffffff

def z795 : W := mkw 0x4fab13fa49141302 0x34fab13fa4914130 0xdfff9ffe711c0302 0x7dfff9ffe711c030

def z796 : W := mkw 0x3f76fc000fdbd201 0x53f76fc000fdbd20 0xbffffc000fffff0e 0x7bffffc000fffff0

def z797 : W := mkw 0x8f3e7a69a0000000 0xe8f3e7a69a000000 0xdffffc7ff0000000 0x7dffffc7ff000000

def z798 : W := mkw 0x0ee003540db43b02 0x30ee003540db43b0 0x3ff803800ffc3f06 0x73ff803800ffc3f0

def z799 : W := mkw 0x4fbf79bae0000000 0x44fbf79bae000000 0xdffffffff0000000 0x7dffffffff000000

def z800 : W := mkw 0x93733ec304d956a1 0x593733ec304d956a 0x53f81fe380fc3ff7 0x953f81fe380fc3ff

def z801 : W := mkw 0xfdc657555de1ba64 0x0fdc657555de1ba6 0x17c07c7df1e0c33a 0x917c07c7df1e0c33

def z802 : W := mkw 0x0ee803780d901200 0x30ee803780d90120 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z803 : W := mkw 0xf117fc83e24bc4a1 0xcf117fc83e24bc4a 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z804 : W := mkw 0x0ee803780d901a02 0x30ee803780d901a0 0x7ff803fc0ffc1c00 0x77ff803fc0ffc1c0

def z805 : W := mkw 0xffe7d3d34f929ea6 0x3ffe7d3d34f929ea 0x1bc783800e001c00 0x21bc783800e001c0

def z806 : W := mkw 0x2f7678000d98c001 0x52f7678000d98c00 0xbffffc000ffcc008 0x7bffffc000ffcc00

def z807 : W := mkw 0x0ef02f50bdd95a52 0x30ef02f50bdd95a5 0x9bc07f83fe03dcf9 0xa9bc07f83fe03dcf

def z808 : W := mkw 0x3f66d0000f928001 0x53f66d0000f92800 0xbfffe0000fffc008 0x7bfffe0000fffc00

def z809 : W := mkw 0xefbf7bfbe91cc111 0xfefbf7bfbe91cc11 0xdffffffff11cc33a 0xfdffffffff11cc33

def z810 : W := mkw 0x3f76fc000fdbc481 0x53f76fc000fdbc48 0xbffffc000ffffccd 0x7bffffc000ffffcc

def z811 : W := mkw 0x408903fef0243fd6 0x2408903fef0243fd 0x400003fff0003ff7 0x8400003fff0003ff

def z812 : W := mkw 0x02e8037c04b43b02 0x302e8037c04b43b0 0x7bf803fc0efc3f06 0x77bf803fc0efc3f0

def z813 : W := mkw 0x13fa3d3cb4fd6953 0x713fa3d3cb4fd695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z814 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x3ff8039c0ffc1c00 0x73ff8039c0ffc1c0

def z815 : W := mkw 0xa005c2c3020296a0 0x0a005c2c3020296a 0xe807e3e38e03ffff 0xee807e3e38e03fff

def z816 : W := mkw 0x0e6000000d900000 0x10e6000000d90000 0x7ff803800ffc3c04 0x77ff803800ffc3c0

def z817 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x9ffffc000efc0000 0x79ffffc000efc000

def z818 : W := mkw 0x41c3119654a02cc4 0x041c3119654a02cc 0xfbc79f9e7ee03cc5 0x7fbc79f9e7ee03cc

def z819 : W := mkw 0x3f76fe400fdbd6a1 0x53f76fe400fdbd6a 0xffffffe00fffffff 0xfffffffe00ffffff

def z820 : W := mkw 0x51dbb9bae68e4d94 0x051dbb9bae68e4d9 0x1fffe3e18f1cdf3a 0xa1fffe3e18f1cdf3

def z821 : W := mkw 0x00c8013c0db43b02 0x100c8013c0db43b0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z822 : W := mkw 0x0f3e7828a0000000 0x40f3e7828a000000 0x9ffffc1c70000000 0x79ffffc1c7000000

def z823 : W := mkw 0x408901be50242dc6 0x2408901be50242dc 0x4000039e70003cc5 0x04000039e70003cc

def z824 : W := mkw 0xcfbf7bfbe0000480 0xecfbf7bfbe000048 0xdffffffff0003cc5 0x7dffffffff0003cc

def z825 : W := mkw 0xbc44c6451fe3bee4 0x0bc44c6451fe3bee 0x240060618fe3ffff 0x8240060618fe3fff

def z826 : W := mkw 0x200180820b0296a0 0x0200180820b0296a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z827 : W := mkw 0x104084041ff33ec6 0x1104084041ff33ec 0x200000000ee33cc5 0x0200000000ee33cc

def z828 : W := mkw 0x4183119240000000 0x0418311924000000 0x93c79c1e70000000 0x193c79c1e7000000

def z829 : W := mkw 0x4183119240000000 0x0418311924000000 0xfbc79f9e7e003c04 0x7fbc79f9e7e003c0

def z830 : W := mkw 0x3f66d4000fd38001 0x53f66d4000fd3800 0xbfff9c000fff0000 0x7bfff9c000fff000

def z831 : W := mkw 0x0102100000000000 0x0010210000000000 0xdbc79c1e70000000 0x7dbc79c1e7000000

def z832 : W := mkw 0x1040840416ef6150 0x01040840416ef615 0x200000000fffe3ff 0x8200000000fffe3f

def z833 : W := mkw 0xbf76fe410fdbd6a1 0x5bf76fe410fdbd6a 0xbffffc618fffffff 0xfbffffc618ffffff

def z834 : W := mkw 0x304084041ff3acc5 0x1304084041ff3acc 0x200000000ee33cc5 0x0200000000ee33cc

def z835 : W := mkw 0x008903fe00243f82 0x2008903fe00243f8 0x400003fe00003fc7 0x0400003fe00003fc

def z836 : W := mkw 0x4fbf7bfa40000000 0x64fbf7bfa4000000 0xdffffffe70000000 0x7dffffffe7000000

def z837 : W := mkw 0x3e64c4000fdbc001 0x13e64c4000fdbc00 0xbfffe0000fffc008 0x7bfffe0000fffc00

def z838 : W := mkw 0x8eec437d0db43b02 0xf8eec437d0db43b0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z839 : W := mkw 0x2e74e8000f9ac001 0x52e74e8000f9ac00 0xbfffe0000fffc008 0x7bfffe0000fffc00

def z840 : W := mkw 0x51c3959656ef6dd4 0x051c3959656ef6dd 0xffc7ffffffffffff 0xfffc7fffffffffff

def z841 : W := mkw 0x2f3e7828a91cc111 0x52f3e7828a91cc11 0xdffffc7ff11cc33a 0xfdffffc7ff11cc33

def z842 : W := mkw 0x3f76fc0006dbc001 0x53f76fc0006dbc00 0x9ffffc0000ffc008 0x79ffffc0000ffc00

def z843 : W := mkw 0x3376fc0006dbc001 0x53376fc0006dbc00 0x13ff9c0000fc0000 0x113ff9c0000fc000

def z844 : W := mkw 0x8f3f7aeba0000000 0x48f3f7aeba000000 0xdffffffff0000000 0x7dffffffff000000

def z845 : W := mkw 0x51c3959256c30cc4 0x051c3959256c30cc 0xdbc79f9e7e031cc1 0x7dbc79f9e7e031cc

def z846 : W := mkw 0xefbf7bfbe91cd303 0xfefbf7bfbe91cd30 0xdffffffff11cc30a 0x7dffffffff11cc30

def z847 : W := mkw 0x304084041ffbe845 0x1304084041ffbe84 0x200000000fffc008 0x0200000000fffc00

def z848 : W := mkw 0x11c2951416e32840 0x011c2951416e3284 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z849 : W := mkw 0x204084041ffffff2 0x1204084041ffffff 0x200000000fffffff 0x8200000000ffffff

def z850 : W := mkw 0x0ee8037c1db43b42 0x30ee8037c1db43b4 0x7ff803fe7ffc3fc7 0x77ff803fe7ffc3fc

def z851 : W := mkw 0xd1c3959756e32ce4 0x0d1c3959756e32ce 0xfbc79f9ffee33cf5 0xffbc79f9ffee33cf

def z852 : W := mkw 0x53fa3d3cf4fd6956 0x353fa3d3cf4fd695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z853 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdffffffff100c33a 0xfdffffffff100c33

def z854 : W := mkw 0x104084041fe33ec4 0x0104084041fe33ec 0x200000000fe33fc7 0x0200000000fe33fc

def z855 : W := mkw 0x0ee003500d901a02 0x30ee003500d901a0 0x1bf803800efc1c00 0x31bf803800efc1c0

def z856 : W := mkw 0x8e3c6a69a91c5312 0xf8e3c6a69a91c531 0x04386061811cc33a 0x804386061811cc33

def z857 : W := mkw 0x13723c0004d94001 0x513723c0004d9400 0x9bff9c0000fc0000 0x79bff9c0000fc000

def z858 : W := mkw 0x3f76fc00bfdbc051 0x53f76fc00bfdbc05 0xbffffc007fffc008 0x7bffffc007fffc00

def z859 : W := mkw 0x3156fc0006cbc001 0x43156fc0006cbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z860 : W := mkw 0xf117fc83f24bc4c5 0xcf117fc83f24bc4c 0x8007fc03f003c0c9 0x08007fc03f003c0c

def z861 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x3ff803e00ffc3f06 0x23ff803e00ffc3f0

def z862 : W := mkw 0x4fb6791040000000 0x44fb679104000000 0x9ffffc1c70000000 0x79ffffc1c7000000

def z863 : W := mkw 0x3f76f8000f9ac001 0x53f76f8000f9ac00 0x3fffe0000ffcc008 0x73fffe0000ffcc00

def z864 : W := mkw 0x0ee8037cadb43b12 0x30ee8037cadb43b1 0x7ff803fd8ffc3f36 0xf7ff803fd8ffc3f3

def z865 : W := mkw 0x1f76fc0006db4001 0x51f76fc0006db400 0xbffffc000eff0000 0x7bffffc000eff000

def z866 : W := mkw 0x63bab938eb0296a0 0xe63bab938eb0296a 0x33f81c1c7f03ffff 0x933f81c1c7f03fff

def z867 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x5bc79f9e7ee03cc5 0x35bc79f9e7ee03cc

def z868 : W := mkw 0x53fa3d3cf4fd6955 0x553fa3d3cf4fd695 0x13f81c1c70fc0000 0x113f81c1c70fc000

def z869 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0xe00000020ee33cc5 0x4e00000020ee33cc

def z870 : W := mkw 0xc19f79bbe0000000 0xcc19f79bbe000000 0xdffffffff0000000 0x7dffffffff000000

def z871 : W := mkw 0x3f76fc000fdbd6a1 0x53f76fc000fdbd6a 0xbffffc000fffdc08 0x7bffffc000fffdc0

def z872 : W := mkw 0x0e6080000f920000 0x10e6080000f92000 0xbfff80000fff0000 0x7bfff80000fff000

def z873 : W := mkw 0xc08903ffe0242100 0xac08903ffe024210 0x400003fff0002306 0x0400003fff000230

def z874 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffff00320c5 0x7fffffffff00320c

def z875 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xbffffc618fffc33a 0xfbffffc618fffc33

def z876 : W := mkw 0x1372bc0006db4001 0x51372bc0006db400 0x1bff9c000efc0000 0x31bff9c000efc000

def z877 : W := mkw 0x3f76fc00bfdbc051 0x53f76fc00bfdbc05 0xfffffc63ffffe3ff 0xffffffc63ffffe3f

def z878 : W := mkw 0x6fb779924918c001 0x56fb779924918c00 0xdfffff9e711cc008 0x7dfffff9e711cc00

def z879 : W := mkw 0x4183119240000000 0x0418311924000000 0xdfc7fffff0000000 0x7dfc7fffff000000

def z880 : W := mkw 0xae25c2c30b1296a0 0x1ae25c2c30b1296a 0xec3fe3e38f1fffff 0xeec3fe3e38f1ffff

def z881 : W := mkw 0xefbf7bfbe90096a0 0xeefbf7bfbe90096a 0xdffffffff100ffff 0xfdffffffff100fff

def z882 : W := mkw 0xcfbf7bfbe0040100 0xecfbf7bfbe004010 0xdffffffff11c0302 0x7dffffffff11c030

def z883 : W := mkw 0xcfbf7bfbe9001200 0xecfbf7bfbe900120 0xffffffffff03ffff 0xfffffffffff03fff

def z884 : W := mkw 0xaeec437d0db4bb22 0x3aeec437d0db4bb2 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z885 : W := mkw 0x4183119240000000 0x0418311924000000 0x1bc79f9c70000000 0x31bc79f9c7000000

def z886 : W := mkw 0x00182c2cb06d6150 0x000182c2cb06d615 0x84387c7ff1ffc3fb 0x984387c7ff1ffc3f

def z887 : W := mkw 0x8ee8037d0db43b22 0x38ee8037d0db43b2 0x7ff803fd8ffc3f36 0xf7ff803fd8ffc3f3

def z888 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0xfff863fc0fffff0e 0x7fff863fc0fffff0

def z889 : W := mkw 0x43bb39bae0000000 0xe43bb39bae000000 0x93ff9c1e70000000 0x193ff9c1e7000000

def z890 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xc807e3e38e03ffff 0xac807e3e38e03fff

def z891 : W := mkw 0xcfb77bd3e0000000 0xecfb77bd3e000000 0xdbc7ff9ff0000000 0x7dbc7ff9ff000000

def z892 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x3fff9c000ffc0000 0x73fff9c000ffc000

def z893 : W := mkw 0x0ee8013c0db42900 0x10ee8013c0db4290 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z894 : W := mkw 0x3f76fc000fdbd6a1 0x53f76fc000fdbd6a 0xfffffc638fffffff 0xffffffc638ffffff

def z895 : W := mkw 0x418b11bae0000000 0xa418b11bae000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z896 : W := mkw 0x304084041fffffc7 0x1304084041fffffc 0x200000000fffffcf 0x0200000000fffffc

def z897 : W := mkw 0xcfbf7bfbe0140102 0xfcfbf7bfbe014010 0xdffffffff01c0000 0x7dffffffff01c000

def z898 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xdbc79f9e7e033cc5 0x2dbc79f9e7e033cc

def z899 : W := mkw 0x1040840416eb6cc4 0x01040840416eb6cc 0x200000000ffffccd 0x0200000000ffffcc

def z900 : W := mkw 0x3f6294000fdbc001 0x13f6294000fdbc00 0xbfff9c000fffc008 0x7bfff9c000fffc00

def z901 : W := mkw 0x0f36780000000000 0x40f3678000000000 0xbffffc0001fc0000 0x7bffffc0001fc000

def z902 : W := mkw 0xcfbf7bfbe0084010 0xecfbf7bfbe008401 0xdffffffff000c038 0xfdffffffff000c03

def z903 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x1ff803fc0ffc1f02 0x31ff803fc0ffc1f0

def z904 : W := mkw 0xefbf7bfbe0008020 0xeefbf7bfbe000802 0xdffffffff000c038 0xfdffffffff000c03

def z905 : W := mkw 0xc3bf79bbe0000000 0xec3bf79bbe000000 0xdbffff9ff0000000 0x7dbffff9ff000000

def z906 : W := mkw 0x0018282ca0242100 0x00018282ca024210 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z907 : W := mkw 0xc1577887edb43b02 0xdc1577887edb43b0 0xa007fc03fffc3f06 0x0a007fc03fffc3f0

def z908 : W := mkw 0xa005c083020284a0 0x0a005c083020284a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z909 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x7ff863fd8ffcff3e 0xf7ff863fd8ffcff3

def z910 : W := mkw 0xcd8753d340000000 0x0cd8753d34000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z911 : W := mkw 0x1f76fc000fd30000 0x51f76fc000fd3000 0xbffffc000fff0000 0x7bffffc000fff000

def z912 : W := mkw 0x3f76fc001fdbc4c5 0x53f76fc001fdbc4c 0xbffffc000fffc0c9 0x7bffffc000fffc0c

def z913 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0x0000000000e300c1 0x00000000000e300c

def z914 : W := mkw 0xae3c6a69a918d221 0xfae3c6a69a918d22 0x04386061811cc33a 0x804386061811cc33

def z915 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xbffffc038fffc0f9 0xfbffffc038fffc0f

def z916 : W := mkw 0x00182c28a0494000 0x000182c28a049400 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z917 : W := mkw 0x408901bef0242150 0x0408901bef024215 0x400003fff00023f7 0x8400003fff00023f

def z918 : W := mkw 0x51c3919646a22c84 0x051c3919646a22c8 0xfbc79f9e7ee03c04 0x7fbc79f9e7ee03c0

def z919 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x7ff803fc0fffffff 0xf7ff803fc0ffffff

def z920 : W := mkw 0x3f76fc00afdbc001 0x53f76fc00afdbc00 0xbffffc03ffffc008 0x7bffffc03ffffc00

def z921 : W := mkw 0x8c05c2c302020480 0x08c05c2c30202048 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z922 : W := mkw 0x2e64c0000f928000 0x12e64c0000f92800 0x3fff80000ffc0000 0x73fff80000ffc000

def z923 : W := mkw 0xcfbf7bfbe0041302 0xecfbf7bfbe004130 0xdffffffff0000302 0x7dffffffff000030

def z924 : W := mkw 0x0f6210000d900000 0x10f6210000d90000 0xbfff9c000ffc0000 0x7bfff9c000ffc000

def z925 : W := mkw 0x1040840416f72dc6 0x11040840416f72dc 0x200000000eff3cc5 0x0200000000eff3cc

def z926 : W := mkw 0xcfbf7bfbe00c4110 0xecfbf7bfbe00c411 0xdffffffff01c0000 0x7dffffffff01c000

def z927 : W := mkw 0xf117fc83f24bc4f4 0x0f117fc83f24bc4f 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z928 : W := mkw 0xa005c2c30b0296a0 0x0a005c2c30b0296a 0xe007e3e38f03ffff 0x8e007e3e38f03fff

def z929 : W := mkw 0x1f767c0004d94001 0x51f767c0004d9400 0x1bff9c0000fc0000 0x31bff9c0000fc000

def z930 : W := mkw 0xae3c6a69a90cd330 0xeae3c6a69a90cd33 0x04386061811cc33a 0x804386061811cc33

def z931 : W := mkw 0xffe7d3d34f9296a1 0xfffe7d3d34f9296a 0x1bc783800e001c00 0x21bc783800e001c0

def z932 : W := mkw 0x808903ffb0243ff2 0x2808903ffb0243ff 0x400003fff0003ff7 0x8400003fff0003ff

def z933 : W := mkw 0x41933992e0000000 0x041933992e000000 0xdbc7ff9ff0000000 0x7dbc7ff9ff000000

def z934 : W := mkw 0xefbf7bfbe9009220 0xeefbf7bfbe900922 0xfffffffff103e3ff 0xffffffffff103e3f

def z935 : W := mkw 0xefbf7bfbe008c001 0xeefbf7bfbe008c00 0xdffffffff000c008 0x7dffffffff000c00

def z936 : W := mkw 0x43bb39bae0000000 0xe43bb39bae000000 0xdffffffff0000000 0x7dffffffff000000

def z937 : W := mkw 0x0fbe7b78a0000000 0x60fbe7b78a000000 0xdffffffff0000000 0x7dffffffff000000

def z938 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdffffffff00023f7 0xfdffffffff00023f

def z939 : W := mkw 0x0f6650000d900000 0x50f6650000d90000 0x3fff80000ffc0000 0x73fff80000ffc000

def z940 : W := mkw 0x3f76fe400fdbc001 0x53f76fe400fdbc00 0xffffffe00fffc008 0x7ffffffe00fffc00

def z941 : W := mkw 0xc3bb3bfbe0000000 0xec3bb3bfbe000000 0xdbff9ffff0000000 0x7dbff9ffff000000

def z942 : W := mkw 0x51c3959656fb6cc5 0x151c3959656fb6cc 0xfbc79f9e7eff3cc5 0x7fbc79f9e7eff3cc

def z943 : W := mkw 0x1040840416e72dc4 0x01040840416e72dc 0x200000000fff3fc7 0x0200000000fff3fc

def z944 : W := mkw 0xaeec437d0db4bb22 0x3aeec437d0db4bb2 0xfff863ff8fffffff 0xffff863ff8ffffff

def z945 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x3bff9c000fffc008 0x33bff9c000fffc00

def z946 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xfbc79f9e7fe3ffff 0xffbc79f9e7fe3fff

def z947 : W := mkw 0xc08903ff40243b02 0xac08903ff40243b0 0x400003fc00003f06 0x0400003fc00003f0

def z948 : W := mkw 0x3f767c000dd9c001 0x53f767c000dd9c00 0x9ffffc0001fcc008 0x79ffffc0001fcc00

def z949 : W := mkw 0xcfbf7bfbe91c5312 0xfcfbf7bfbe91c531 0xdffffffff11cc33a 0xfdffffffff11cc33

def z950 : W := mkw 0xefbf7bfbe9149322 0xfefbf7bfbe914932 0xdffffffff11cc33a 0xfdffffffff11cc33

def z951 : W := mkw 0x6eb569965938ecc5 0x56eb569965938ecc 0x4438639e711cfccd 0x04438639e711cfcc

def z952 : W := mkw 0xbf76fe410fdbc001 0x5bf76fe410fdbc00 0xbffffc618fffc008 0x7bffffc618fffc00

def z953 : W := mkw 0xed8753d349009220 0x0ed8753d34900922 0xdfc7fffff100c33a 0xfdfc7fffff100c33

def z954 : W := mkw 0x1040840416e32844 0x01040840416e3284 0x200000000ee30000 0x0200000000ee3000

def z955 : W := mkw 0x51c3959656e72dd4 0x051c3959656e72dd 0xfbc79f9e7ee33ff7 0xffbc79f9e7ee33ff

def z956 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xfbc79ffffee33ff7 0xffbc79ffffee33ff

def z957 : W := mkw 0x51c2951456e32844 0x051c2951456e3284 0xfbc79f9c7ee33c04 0x7fbc79f9c7ee33c0

def z958 : W := mkw 0x808903ff00243b02 0x2808903ff00243b0 0x400003ff80003f06 0x0400003ff80003f0

def z959 : W := mkw 0x02e0011404b02800 0x102e0011404b0280 0x7bf8039c0efc3c04 0x77bf8039c0efc3c0

def z960 : W := mkw 0x1f72bc000fdb4000 0x11f72bc000fdb400 0xbffffc000fffc008 0x7bffffc000fffc00

def z961 : W := mkw 0xd117fc83f24b44d4 0xcd117fc83f24b44d 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z962 : W := mkw 0x3f76fe400fdbd201 0x53f76fe400fdbd20 0xbffffc600fffc30a 0x7bffffc600fffc30

def z963 : W := mkw 0x3f66d0000f928001 0x53f66d0000f92800 0x1bff80000efc0000 0x31bff80000efc000

def z964 : W := mkw 0x1040840416e33ee4 0x01040840416e33ee 0x200000000ee33ff7 0x8200000000ee33ff

def z965 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x1ffffc000ffcc008 0x31ffffc000ffcc00

def z966 : W := mkw 0x1041848616e32cc4 0x01041848616e32cc 0x600003820ee33cc5 0x0600003820ee33cc

def z967 : W := mkw 0x43a3119240000000 0xe43a311924000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z968 : W := mkw 0xcfbf79bbe0000000 0xecfbf79bbe000000 0x9ffffc1ff0000000 0x79ffffc1ff000000

def z969 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffff1002306 0x7fffffffff100230

def z970 : W := mkw 0xcfbf7bfbe00004a0 0xecfbf7bfbe00004a 0xdffffffff00000f1 0xfdffffffff00000f

def z971 : W := mkw 0x304084041ffffb53 0x1304084041ffffb5 0x200000000fffffff 0x8200000000ffffff

def z972 : W := mkw 0xae25c2c30b0296a0 0xeae25c2c30b0296a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z973 : W := mkw 0x4183119240000000 0x0418311924000000 0xfbc79f9e700320c5 0x7fbc79f9e700320c

def z974 : W := mkw 0x41933992e0000000 0xc41933992e000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z975 : W := mkw 0xefbf7bfbe9008000 0xeefbf7bfbe900800 0xdffffffff100c008 0x7dffffffff100c00

def z976 : W := mkw 0x3f76fc000fdbd221 0x53f76fc000fdbd22 0xbffffc000fffc33a 0xfbffffc000fffc33

def z977 : W := mkw 0xefbf7bfbe90cd330 0xeefbf7bfbe90cd33 0xdffffffff11cc33a 0xfdffffffff11cc33

def z978 : W := mkw 0x104084041fff7fd6 0x1104084041fff7fd 0x200000000fffffff 0x8200000000ffffff

def z979 : W := mkw 0x7117fc82424bc485 0x47117fc82424bc48 0x8007fc000003c008 0x08007fc000003c00

def z980 : W := mkw 0x3f76fc001fdbc051 0x53f76fc001fdbc05 0xbffffc000fffc0f9 0xfbffffc000fffc0f

def z981 : W := mkw 0xcd9f7bfbe0000000 0x0cd9f7bfbe000000 0xdffffffff0000000 0x7dffffffff000000

def z982 : W := mkw 0xcfa753d340000000 0xecfa753d34000000 0x1bc79f9c70000000 0x31bc79f9c7000000

def z983 : W := mkw 0x304084041fffedd5 0x1304084041fffedd 0x200000000fffffff 0x8200000000ffffff

def z984 : W := mkw 0x43ab11ba40000000 0x243ab11ba4000000 0xdbff9f9e70000000 0x7dbff9f9e7000000

def z985 : W := mkw 0x0ee8037c1db43b52 0x30ee8037c1db43b5 0x7ff803fc0ffc3ff7 0xf7ff803fc0ffc3ff

def z986 : W := mkw 0x0eec437c0db43b02 0x30eec437c0db43b0 0xffffe3fc0ffc3f06 0x7ffffe3fc0ffc3f0

def z987 : W := mkw 0x418b11bae0000000 0x0418b11bae000000 0xdbc79ffff0000000 0x7dbc79ffff000000

def z988 : W := mkw 0x0ee001140db43b02 0x10ee001140db43b0 0x7ff8039c0ffc3f06 0x77ff8039c0ffc3f0

def z989 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xbffffc000fffe3ff 0xfbffffc000fffe3f

def z990 : W := mkw 0xcd977bd3e0000000 0xccd977bd3e000000 0xdfc7fffff0000000 0x7dfc7fffff000000

def z991 : W := mkw 0x904186c716e33ee4 0x0904186c716e33ee 0x600003e38ee33ff7 0x8600003e38ee33ff

def z992 : W := mkw 0x2e3c6a68a91cd313 0x72e3c6a68a91cd31 0x04386061811cc33a 0x804386061811cc33

def z993 : W := mkw 0xc18313d3400016a0 0x0c18313d3400016a 0xdbc79ffff0003ff7 0xfdbc79ffff0003ff

def z994 : W := mkw 0x0e6440000d900000 0x10e6440000d90000 0xbfffe0000ffc0000 0x7bfffe0000ffc000

def z995 : W := mkw 0xffe7d3d34f929ea5 0x5ffe7d3d34f929ea 0x1bc783800e001c00 0x21bc783800e001c0

def z996 : W := mkw 0x0ee8013c0db42902 0x30ee8013c0db4290 0x7ff8039c0ffc3c04 0x77ff8039c0ffc3c0

def z997 : W := mkw 0x0e6002440db43b02 0x10e6002440db43b0 0x7ff803e00ffc3f06 0x77ff803e00ffc3f0

def z998 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffff1fc0000 0x7fffffffff1fc000

def z999 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xfffffc638fffc008 0x7fffffc638fffc00

def z1000 : W := mkw 0x3117fc82024bc481 0x43117fc82024bc48 0x8007fc020003c0c9 0x08007fc020003c0c

def z1001 : W := mkw 0x4193399240000000 0x0419339924000000 0xdfffff9e70000000 0x7dfffff9e7000000

def z1002 : W := mkw 0xc08903fff0243b52 0xac08903fff0243b5 0x400003fff0003ff7 0x8400003fff0003ff

def z1003 : W := mkw 0x0ee001100d900800 0x10ee001100d90080 0x3ff803800ffc1c00 0x73ff803800ffc1c0

def z1004 : W := mkw 0x43bb39bae0000000 0xe43bb39bae000000 0x1bff9f9c70000000 0x31bff9f9c7000000

def z1005 : W := mkw 0xc08903fff02437f0 0xac08903fff02437f 0x400003fff0003ff7 0x8400003fff0003ff

def z1006 : W := mkw 0x0008042c10652140 0x00008042c1065214 0xe4387c7ff1ffe3ff 0xde4387c7ff1ffe3f

def z1007 : W := mkw 0xae3c6a69a91cd332 0x3ae3c6a69a91cd33 0x04386061811cc33a 0x804386061811cc33

def z1008 : W := mkw 0x2eec437c0db4bb03 0x72eec437c0db4bb0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1009 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0x200000000fe3ffff 0x8200000000fe3fff

def z1010 : W := mkw 0x5113bc82f24b44d4 0x05113bc82f24b44d 0x80079c02700300c1 0x080079c02700300c

def z1011 : W := mkw 0x0f367c0000494000 0x40f367c000049400 0x9ffffc0000fc0000 0x79ffffc0000fc000

def z1012 : W := mkw 0xcfaf53fb40000000 0xecfaf53fb4000000 0xdfff9ffe70000000 0x7dfff9ffe7000000

def z1013 : W := mkw 0x51c3919246820c84 0x051c3919246820c8 0x1bc79f9c7e001c00 0x31bc79f9c7e001c0

def z1014 : W := mkw 0x8c0542c309001200 0x08c0542c30900120 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z1015 : W := mkw 0xae25c2c30b0296a0 0x0ae25c2c30b0296a 0xffffe3e38f03ffff 0xfffffe3e38f03fff

def z1016 : W := mkw 0x4fbe7b78e0000000 0xe4fbe7b78e000000 0xdffffffc70000000 0x7dffffffc7000000

def z1017 : W := mkw 0x3f76fc00afdbc011 0x53f76fc00afdbc01 0xbffffc018fffc038 0xfbffffc018fffc03

def z1018 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0x680003800ee33cc5 0x6680003800ee33cc

def z1019 : W := mkw 0xefbf7bfbe9108001 0xfefbf7bfbe910800 0xdffffffff0000000 0x7dffffffff000000

def z1020 : W := mkw 0x02e8013c04b42902 0x302e8013c04b4290 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1021 : W := mkw 0xbf76fe410fdbd221 0x5bf76fe410fdbd22 0xfffffc638fffe3ff 0xffffffc638fffe3f

def z1022 : W := mkw 0x51c3159654e12844 0x051c3159654e1284 0xfbc79f9e7ee03c04 0x7fbc79f9e7ee03c0

def z1023 : W := mkw 0xcfbf7bfbe0084000 0xecfbf7bfbe008400 0xdffffffff11cc008 0x7dffffffff11cc00

def z1024 : W := mkw 0xae3c6a69a9009220 0xeae3c6a69a900922 0x0438606180000000 0x0043860618000000

def z1025 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x9fffff9c70000000 0x79fffff9c7000000

def z1026 : W := mkw 0x304084041ff7bfe6 0x1304084041ff7bfe 0x200000000fffffff 0x8200000000ffffff

def z1027 : W := mkw 0x51c3959656eb6cd4 0x051c3959656eb6cd 0xfbc79f9e7ee3fcfd 0xffbc79f9e7ee3fcf

def z1028 : W := mkw 0xae3c6a69a91cd331 0x5ae3c6a69a91cd33 0x04386061811cc33a 0x804386061811cc33

def z1029 : W := mkw 0x2f36fc000b4bc000 0x42f36fc000b4bc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z1030 : W := mkw 0x3372bc000fdbc001 0x53372bc000fdbc00 0xbbff9c000fffc008 0x7bbff9c000fffc00

def z1031 : W := mkw 0x1040840416eb6cd4 0x01040840416eb6cd 0x200000000ee3fcfd 0x8200000000ee3fcf

def z1032 : W := mkw 0xc3bf79bbe0000000 0xec3bf79bbe000000 0xd7fffc7ff0000000 0x5d7fffc7ff000000

def z1033 : W := mkw 0x408903fe40243f86 0x2408903fe40243f8 0x400003fc00003f06 0x0400003fc00003f0

def z1034 : W := mkw 0x4183119240000480 0x0418311924000048 0xdbc79f9e70003cc5 0x7dbc79f9e70003cc

def z1035 : W := mkw 0xbf76fc01afdbc001 0xdbf76fc01afdbc00 0xbffffc018fffc008 0x7bffffc018fffc00

def z1036 : W := mkw 0x408901be50242dc4 0x0408901be50242dc 0x400003fe70003fc7 0x0400003fe70003fc

def z1037 : W := mkw 0x3f66d4000fd38000 0x13f66d4000fd3800 0xbffffc000fffc008 0x7bffffc000fffc00

def z1038 : W := mkw 0xc08903ffe0243fa2 0xac08903ffe0243fa 0x400003fff0003ff7 0x8400003fff0003ff

def z1039 : W := mkw 0xc187519340000000 0x0c18751934000000 0xdbc7ff9ff0000000 0x7dbc7ff9ff000000

def z1040 : W := mkw 0xcfb77bd340000000 0x4cfb77bd34000000 0xdffffffff0000000 0x7dffffffff000000

def z1041 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xfbc7ff9ffee3fcfd 0xffbc7ff9ffee3fcf

def z1042 : W := mkw 0x5113bc82524b44c4 0x05113bc82524b44c 0x8007fc027003c0c9 0x08007fc027003c0c

def z1043 : W := mkw 0x4fa3119240000000 0x04fa311924000000 0xdfff9f9e70000000 0x7dfff9f9e7000000

def z1044 : W := mkw 0xcfbf7bfbe0001200 0xecfbf7bfbe000120 0xdffffffff0003f06 0x7dffffffff0003f0

def z1045 : W := mkw 0x02e8037c0db43b02 0x302e8037c0db43b0 0x73f803fc0ffc3f06 0x173f803fc0ffc3f0

def z1046 : W := mkw 0x4182111040000000 0x0418211104000000 0x9bc79c1c70000000 0x79bc79c1c7000000

def z1047 : W := mkw 0x3e7cec2cbfffe151 0x53e7cec2cbfffe15 0x243860618fffe3ff 0x8243860618fffe3f

def z1048 : W := mkw 0x00c8037c04a43b02 0x200c8037c04a43b0 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1049 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x5ff803fc0efc1c00 0x75ff803fc0efc1c0

def z1050 : W := mkw 0x304084041fe3bee4 0x0304084041fe3bee 0x200000000ee33cc5 0x0200000000ee33cc

def z1051 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xffc79ffe7fe33fc7 0x7ffc79ffe7fe33fc

def z1052 : W := mkw 0xf117fc83524bc4e5 0x4f117fc83524bc4e 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z1053 : W := mkw 0x0ee8037c04b42902 0x30ee8037c04b4290 0x7ff803fc0efc3c04 0x77ff803fc0efc3c0

def z1054 : W := mkw 0xc08903fff0242150 0xac08903fff024215 0x400003fff0000000 0x0400003fff000000

def z1055 : W := mkw 0x7f76fc00efdbc001 0xd7f76fc00efdbc00 0xbffffc007fffc008 0x7bffffc007fffc00

def z1056 : W := mkw 0xae3c6a69a9149322 0xfae3c6a69a914932 0x04386061811cc33a 0x804386061811cc33

def z1057 : W := mkw 0x0ee8037cbdb43b52 0x30ee8037cbdb43b5 0x7ff803fc7ffc3f06 0x77ff803fc7ffc3f0

def z1058 : W := mkw 0x4d8313d249001200 0x04d8313d24900120 0xffc79ffe7f003f06 0x7ffc79ffe7f003f0

def z1059 : W := mkw 0x3f76fc000fdbc4a1 0x53f76fc000fdbc4a 0xbffffc000fffc0f9 0xfbffffc000fffc0f

def z1060 : W := mkw 0x7f76fc005fdbc045 0x57f76fc005fdbc04 0xbffffc007fffc008 0x7bffffc007fffc00

def z1061 : W := mkw 0x3f76f8000f928001 0x53f76f8000f92800 0xbffffc000ffc0000 0x7bffffc000ffc000

def z1062 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x1ffffffdf0000000 0x31ffffffdf000000

def z1063 : W := mkw 0x418b11ba40000000 0x0418b11ba4000000 0xdfff9ffe70000000 0x7dfff9ffe7000000

def z1064 : W := mkw 0x800182c3020216a0 0x0800182c3020216a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z1065 : W := mkw 0x43b3399240000000 0x443b339924000000 0xdbff9f9e70000000 0x7dbff9f9e7000000

def z1066 : W := mkw 0x3040840416ebecc5 0x03040840416ebecc 0x200000000ee3fccd 0x0200000000ee3fcc

def z1067 : W := mkw 0x1372bc0006db4001 0x51372bc0006db400 0x93ff9c0000ff0000 0x193ff9c0000ff000

def z1068 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x5fff9ffc70000000 0x75fff9ffc7000000

def z1069 : W := mkw 0x1040840416e32cc4 0x01040840416e32cc 0xe40060638fe3ffff 0xce40060638fe3fff

def z1070 : W := mkw 0xcfbf7bfbe0184001 0xfcfbf7bfbe018400 0xdffffffff01c0000 0x7dffffffff01c000

def z1071 : W := mkw 0x41c3119244800800 0x041c311924480080 0xdbc79f9e7e001c00 0x7dbc79f9e7e001c0

def z1072 : W := mkw 0x3f36fc00024bc001 0x43f36fc00024bc00 0xbffffc0001ffc008 0x7bffffc0001ffc00

def z1073 : W := mkw 0x304084041ffbe041 0x1304084041ffbe04 0x200000000fffe0cd 0x0200000000fffe0c

def z1074 : W := mkw 0x3040840416e3ace4 0x03040840416e3ace 0x200000000ee3fcfd 0x8200000000ee3fcf

def z1075 : W := mkw 0x808903ff00243fa2 0x2808903ff00243fa 0x400003fc00003f06 0x0400003fc00003f0

def z1076 : W := mkw 0x13767c0004d94001 0x513767c0004d9400 0x93fffc0000fc0000 0x193fffc0000fc000

def z1077 : W := mkw 0x4ee8037c5db43b46 0x34ee8037c5db43b4 0x7ff803fc7ffc3f06 0x77ff803fc7ffc3f0

def z1078 : W := mkw 0xcfbf7bfbe00016a0 0xecfbf7bfbe00016a 0xdffffffff0001c00 0x7dffffffff0001c0

def z1079 : W := mkw 0x1040840416e72dd4 0x01040840416e72dd 0x200000000ee33ff7 0x8200000000ee33ff

def z1080 : W := mkw 0xc08903fff0243ff4 0x0c08903fff0243ff 0x400003fff0003ff7 0x8400003fff0003ff

def z1081 : W := mkw 0x1362940006d30000 0x11362940006d3000 0xbbff9c000eff0000 0x7bbff9c000eff000

def z1082 : W := mkw 0x4183919242020480 0x0418391924202048 0xdbc79f9e7e001c00 0x7dbc79f9e7e001c0

def z1083 : W := mkw 0x51c3959246c30480 0x051c3959246c3048 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z1084 : W := mkw 0x8e6102c30d9016a0 0x18e6102c30d9016a 0x7ff803e38ffc3ff7 0xf7ff803e38ffc3ff

def z1085 : W := mkw 0xc18313d340000000 0x0c18313d34000000 0xdbc79ffff0000000 0x7dbc79ffff000000

def z1086 : W := mkw 0xcfbf7bfbe90016a0 0xecfbf7bfbe90016a 0xffffffffff003ff7 0xfffffffffff003ff

def z1087 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xfffffffffe003c04 0x7fffffffffe003c0

def z1088 : W := mkw 0x2f367c000959c001 0x52f367c000959c00 0xbffffc0001ffc008 0x7bffffc0001ffc00

def z1089 : W := mkw 0x1040840416ef6dd4 0x01040840416ef6dd 0x200000000eff3cc5 0x0200000000eff3cc

def z1090 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xfffffc600fffe30e 0x7fffffc600fffe30

def z1091 : W := mkw 0x4fbb3bfae0000000 0x24fbb3bfae000000 0xdffffffff0000000 0x7dffffffff000000

def z1092 : W := mkw 0x8ee8037dadb43b02 0xb8ee8037dadb43b0 0x7ff803fd8ffc3f06 0x77ff803fd8ffc3f0

def z1093 : W := mkw 0x3376fc000fdbc001 0x53376fc000fdbc00 0xb3fffc000fffc008 0x1b3fffc000fffc00

def z1094 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xbbc79f9c7ee31c00 0x7bbc79f9c7ee31c0

def z1095 : W := mkw 0x43ba3938e0000000 0xe43ba3938e000000 0x9bff9c1c70000000 0x79bff9c1c7000000

def z1096 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x9bffff9ff0000000 0x39bffff9ff000000

def z1097 : W := mkw 0x51c3919656a22cc4 0x051c3919656a22cc 0xdbc79f9e7e003cc5 0x7dbc79f9e7e003cc

def z1098 : W := mkw 0x304084041fe3acc4 0x0304084041fe3acc 0x200000000fe3fccd 0x0200000000fe3fcc

def z1099 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdbc7fffff0000000 0x2dbc7fffff000000

def z1100 : W := mkw 0x00c8013c04a42900 0x000c8013c04a4290 0x7bf8039c0efc3c04 0x77bf8039c0efc3c0

def z1101 : W := mkw 0x0ee8037cbdb43b52 0x30ee8037cbdb43b5 0xfff863ffffffffff 0xffff863fffffffff

def z1102 : W := mkw 0xcfb77bd340000000 0xecfb77bd34000000 0xdfffff9e70000000 0x7dfffff9e7000000

def z1103 : W := mkw 0x0f36780000000000 0x40f3678000000000 0xdffffc1e70000000 0x7dffffc1e7000000

def z1104 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdbff9f9e70000000 0x7dbff9f9e7000000

def z1105 : W := mkw 0xac05c2c30b0296a0 0x0ac05c2c30b0296a 0xec3fe3e38fffffff 0xfec3fe3e38ffffff

def z1106 : W := mkw 0x00c1859616e32cc0 0x000c1859616e32cc 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z1107 : W := mkw 0x0ee8037c04a42900 0x20ee8037c04a4290 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1108 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xffff9f9e7fff3cc5 0x7ffff9f9e7fff3cc

def z1109 : W := mkw 0x1040840416e73fc6 0x01040840416e73fc 0x200000000ee33fc7 0x0200000000ee33fc

def z1110 : W := mkw 0x1e68866c1ff73fc6 0x31e68866c1ff73fc 0x243800600fff3fc7 0x0243800600fff3fc

def z1111 : W := mkw 0xbf76fc010fdbc021 0x5bf76fc010fdbc02 0xbffffc018fffc038 0xfbffffc018fffc03

def z1112 : W := mkw 0x71c3959656e3ace4 0x071c3959656e3ace 0xfbc79f9e7ee3fcfd 0xffbc79f9e7ee3fcf

def z1113 : W := mkw 0xcfbf7bfbe9100000 0xfcfbf7bfbe910000 0xdffffffff11c0000 0x7dffffffff11c000

def z1114 : W := mkw 0x419b39bae0000000 0x0419b39bae000000 0xdbff9f9e70000000 0x7dbff9f9e7000000

def z1115 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0xdffffffff003c0f9 0xfdffffffff003c0f

def z1116 : W := mkw 0x3f66d4000fdbc001 0x53f66d4000fdbc00 0x3fff80000fffc008 0x73fff80000fffc00

def z1117 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0xfffffc020fffe0cd 0x7fffffc020fffe0c

def z1118 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0xfff863ff8ffc3f06 0x7fff863ff8ffc3f0

def z1119 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x3bf8039c0ffc3f06 0x33bf8039c0ffc3f0

def z1120 : W := mkw 0x4ee8037cedb43b02 0xb4ee8037cedb43b0 0x7ff803fc7ffc3f06 0x77ff803fc7ffc3f0

def z1121 : W := mkw 0x1152bc0006cb4000 0x01152bc0006cb400 0xbbff9c000eff0000 0x7bbff9c000eff000

def z1122 : W := mkw 0xbf76fe410fdbd221 0x5bf76fe410fdbd22 0xbffffc000fffc008 0x7bffffc000fffc00

def z1123 : W := mkw 0xac1deeefbb6ff7f0 0x0ac1deeefbb6ff7f 0x083f9f9c7efc1c00 0x3083f9f9c7efc1c0

def z1124 : W := mkw 0xefbf7bfbe918d221 0xfefbf7bfbe918d22 0xdffffffff11cc33a 0xfdffffffff11cc33

def z1125 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0xfff803fe0fff3fc7 0x7fff803fe0fff3fc

def z1126 : W := mkw 0xcfb77993e0000000 0xccfb77993e000000 0xdfffff9ff0000000 0x7dfffff9ff000000

def z1127 : W := mkw 0x0ee8037c0db02800 0x30ee8037c0db0280 0x7ff803fc0ffc3c04 0x77ff803fc0ffc3c0

def z1128 : W := mkw 0x4fa313d240000000 0x24fa313d24000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z1129 : W := mkw 0x4fbe7938e0000000 0xe4fbe7938e000000 0x1bff9c1c70000000 0x31bff9c1c7000000

def z1130 : W := mkw 0x1f76fc0006cb4000 0x41f76fc0006cb400 0xbffffc000fffc008 0x7bffffc000fffc00

def z1131 : W := mkw 0x3f76fe400fdbd201 0x53f76fe400fdbd20 0xbfffff800fffdc08 0x7bfffff800fffdc0

def z1132 : W := mkw 0x0e68026c0db43300 0x10e68026c0db4330 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1133 : W := mkw 0xcfaf53fb40000000 0x2cfaf53fb4000000 0xdffffffff0000000 0x7dffffffff000000

def z1134 : W := mkw 0x4fbb3bfae0000000 0xe4fbb3bfae000000 0xdfff9ffe70000000 0x7dfff9ffe7000000

def z1135 : W := mkw 0x3f76fc000fdbda03 0x53f76fc000fdbda0 0xbffffc000fffdc08 0x7bffffc000fffdc0

def z1136 : W := mkw 0xae3c6a69a91cd303 0xfae3c6a69a91cd30 0x04386061811cc30a 0x004386061811cc30

def z1137 : W := mkw 0x4d87519240000000 0x04d8751924000000 0xdfc7ff9e70000000 0x7dfc7ff9e7000000

def z1138 : W := mkw 0xcfbf7bfbe9141302 0xfcfbf7bfbe914130 0xffffffffff1c3f06 0x7ffffffffff1c3f0

def z1139 : W := mkw 0x2c05c0820b028480 0x02c05c0820b02848 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z1140 : W := mkw 0x50c1859656e32cc4 0x050c1859656e32cc 0x200003800ee33cc5 0x0200003800ee33cc

def z1141 : W := mkw 0x0ee8037c0db43b02 0x30ee8037c0db43b0 0x7ff803ff8ffc3ff7 0xf7ff803ff8ffc3ff

def z1142 : W := mkw 0xcfbf7bfbe9001200 0xecfbf7bfbe900120 0xdffffffff1000302 0x7dffffffff100030

def z1143 : W := mkw 0xefbf7bfbe9009220 0xeefbf7bfbe900922 0xffffffffff00ff3e 0xfffffffffff00ff3

def z1144 : W := mkw 0x104084041ff32cc4 0x1104084041ff32cc 0x200000000fff3cc5 0x0200000000fff3cc

def z1145 : W := mkw 0xc1977993e0000000 0xcc1977993e000000 0x93c7fc1ff0000000 0x193c7fc1ff000000

def z1146 : W := mkw 0x3f76fe400fdbd201 0x53f76fe400fdbd20 0xffffffe38fffffff 0xfffffffe38ffffff

def z1147 : W := mkw 0xcfbf7bfbe9101202 0xfcfbf7bfbe910120 0xdffffffff0000000 0x7dffffffff000000

def z1148 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xffc7ff9e7fe3fccd 0x7ffc7ff9e7fe3fcc

def z1149 : W := mkw 0xcfbf7bfbe0000000 0xecfbf7bfbe000000 0x5bff9ffff0000000 0x35bff9ffff000000

def z1150 : W := mkw 0x0c0182c20b021680 0x00c0182c20b02168 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z1151 : W := mkw 0x418b13fa40000000 0x2418b13fa4000000 0xdbc79ffe70000000 0x7dbc79ffe7000000

def z1152 : W := mkw 0x0f76780004900000 0x50f7678000490000 0x9ffffc0000fc0000 0x79ffffc0000fc000

def z1153 : W := mkw 0x51839592524304c4 0x051839592524304c 0xfbc79f9e7e033cc5 0x7fbc79f9e7e033cc

def z1154 : W := mkw 0xc18313d340000000 0xac18313d34000000 0xdbc79f9e70000000 0x7dbc79f9e7000000

def z1155 : W := mkw 0x0ee003500d901a02 0x30ee003500d901a0 0x7ff803e00ffc3f06 0x77ff803e00ffc3f0

def z1156 : W := mkw 0x51c3919246820c84 0x051c3919246820c8 0xfbc79f9e7e033cc5 0x7fbc79f9e7e033cc

def z1157 : W := mkw 0x2c8cc37c0b26bb02 0x22c8cc37c0b26bb0 0xec07e3fc0f03ff0e 0x6ec07e3fc0f03ff0

def z1158 : W := mkw 0xcfbf7bfbe00c4110 0xecfbf7bfbe00c411 0xfffffffff11fe3ff 0xffffffffff11fe3f

def z1159 : W := mkw 0x1142940006c30000 0x01142940006c3000 0xbfff9c000fff0000 0x7bfff9c000fff000

def z1160 : W := mkw 0x0ea8037c09243300 0x20ea8037c0924330 0x7ff803fc0ffc3f06 0x77ff803fc0ffc3f0

def z1161 : W := mkw 0x3f76fc000fdbc001 0x53f76fc000fdbc00 0x97fffc0001ffc008 0x197fffc0001ffc00

def z1162 : W := mkw 0x2ee8037c0db4bb22 0x32ee8037c0db4bb2 0x7ff803fc0ffcff3e 0xf7ff803fc0ffcff3

def z1163 : W := mkw 0x1f6290000f920000 0x11f6290000f92000 0x3fff80000ffc0000 0x73fff80000ffc000

def z1164 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0xffc7fffffee33cc5 0x7ffc7fffffee33cc

def z1165 : W := mkw 0x4197799240000000 0x4419779924000000 0xdbc7ff9e70000000 0x7dbc7ff9e7000000

def z1166 : W := mkw 0xcfbe7b79e0000000 0xecfbe7b79e000000 0x9ffffc7df0000000 0x79ffffc7df000000

def z1167 : W := mkw 0x51c3959656f72dc6 0x151c3959656f72dc 0xfbc79f9e7eff3cc5 0x7fbc79f9e7eff3cc

def z1168 : W := mkw 0x51c3959656e32cc4 0x051c3959656e32cc 0x7bc79f9c7ee03c04 0x77bc79f9c7ee03c0

def z1169 : W := mkw 0xb117fc83024bc4a1 0x4b117fc83024bc4a 0x8007fc000003c008 0x08007fc000003c00

def z1170 : W := mkw 0xe117fc83f24bc4f0 0xce117fc83f24bc4f 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z1171 : W := mkw 0xc3bf7bfbe0000000 0xec3bf7bfbe000000 0xd3fffffff0000000 0x1d3fffffff000000

def z1172 : W := mkw 0xbf76fe410fdbd221 0x5bf76fe410fdbd22 0xffffffe18fffff3e 0xfffffffe18fffff3

def z1173 : W := mkw 0x2f76f8000f928000 0x52f76f8000f92800 0xbffffc000fffc008 0x7bffffc000fffc00

def z1174 : W := mkw 0x0e6802680d941302 0x30e6802680d94130 0x7ff803e00ffc3f06 0x77ff803e00ffc3f0

def z1175 : W := mkw 0x41c3159654e12840 0x041c3159654e1284 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z1176 : W := mkw 0x3152bc000fdbc001 0x13152bc000fdbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z1177 : W := mkw 0xc1831193e0000000 0x8c1831193e000000 0xdbc79f9ff0000000 0x7dbc79f9ff000000

def z1178 : W := mkw 0x1040840416e32040 0x01040840416e3204 0x200000000ee320c5 0x0200000000ee320c

def z1179 : W := mkw 0x8e3c6a69a9101202 0xf8e3c6a69a910120 0x0438606180000000 0x0043860618000000

def z1180 : W := mkw 0x4fbe7938e0000000 0xe4fbe7938e000000 0xdffffc7ff0000000 0x7dffffc7ff000000

def z1181 : W := mkw 0x408901bef0242dd4 0x0408901bef0242dd 0x4000039e70003cc5 0x04000039e70003cc

def z1182 : W := mkw 0xefbf7bfbe9009220 0xeefbf7bfbe900922 0xdffffffff0000000 0x7dffffffff000000

def z1183 : W := mkw 0x304084041fffe151 0x1304084041fffe15 0x200000000fffc008 0x0200000000fffc00

def z1184 : W := mkw 0xae25c2c30b1296a2 0x3ae25c2c30b1296a 0xec07e3e38f03ffff 0xeec07e3e38f03fff

def z1185 : W := mkw 0x41839596526324c0 0x041839596526324c 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z1186 : W := mkw 0xcfbf7bfbe9000000 0xecfbf7bfbe900000 0xffffffffff000000 0x7ffffffffff00000

def z1187 : W := mkw 0xefe7d3d34f929ea2 0xfefe7d3d34f929ea 0x1bc783800e001c00 0x21bc783800e001c0

def z1188 : W := mkw 0x1c4086441fe33ec4 0x01c4086441fe33ec 0x6c0003e00fe33fc7 0x66c0003e00fe33fc

def z1189 : W := mkw 0x41c3919646a22c80 0x041c3919646a22c8 0xfbc79f9e7ee33cc5 0x7fbc79f9e7ee33cc

def z1190 : W := mkw 0x00c0011404a02800 0x000c0011404a0280 0x7ff8039c0ffc3c04 0x77ff8039c0ffc3c0

def z1191 : W := mkw 0x7117fc82f24bc4d5 0x47117fc82f24bc4d 0x8007fc03f003c0f9 0x88007fc03f003c0f

def z1192 : W := mkw 0xcfbf7bfbe00016a0 0xecfbf7bfbe00016a 0xfffffffff103ffff 0xffffffffff103fff

def z1193 : W := mkw 0xc08903fff0242dd4 0xac08903fff0242dd 0x400003fff0003ff7 0x8400003fff0003ff

def z1194 : W := mkw 0x71c3959656ebecc5 0x071c3959656ebecc 0xfbc79f9e7ee3fccd 0x7fbc79f9e7ee3fcc

def z1195 : W := mkw 0xcfbf7bfbe0001220 0xecfbf7bfbe000122 0xdffffffff0000332 0xfdffffffff000033

def z1196 : W := mkw 0x4fbf79bae0000000 0xe4fbf79bae000000 0xdfffff9e70000000 0x7dfffff9e7000000

def z1197 : W := mkw 0x3376fc0006dbc001 0x53376fc0006dbc00 0xb7fffc0001ffc008 0x5b7fffc0001ffc00

def z1198 : W := mkw 0x304084041ffff7f1 0x1304084041ffff7f 0x200000000fffffff 0x8200000000ffffff

def z1199 : W := mkw 0xc08903fff0243fc6 0xac08903fff0243fc 0x400003fff0003fc7 0x0400003fff0003fc

def z1200 : W := mkw 0x2e74ec000fdbc000 0x12e74ec000fdbc00 0xbffffc000fffc008 0x7bffffc000fffc00

def z1201 : W := mkw 0xcf3f78abe0000000 0xccf3f78abe000000 0xdffffc7ff0000000 0x7dffffc7ff000000

def z1202 : W := mkw 0x304084041feffff4 0x0304084041feffff 0x200000000fffffff 0x8200000000ffffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z8,z6]),(0,[z1,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z6,z10]),(0,[z1,z11,z2,z3,z12,z4,z5]),(0,[z13,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z14,z4,z5,z6]),(0,[z15,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z16,z17,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z1,z2,z21,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z22,z6]),(1,[z1,z2,z23,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z25])],[(0,[z26,z1,z2,z24,z3,z4,z5]),(1,[z1,z27,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z12,z4,z5])],[(0,[z1,z2,z28,z3,z4,z5,z6]),(0,[z1,z29,z2,z30,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z6]),(0,[z1,z2,z32,z33,z4,z5,z6])],[(0,[z34,z19,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z35,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z36,z25]),(0,[z1,z2,z3,z4,z5,z37,z6]),(0,[z1,z2,z38,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z39,z5,z6]),(0,[z1,z2,z24,z3,z4,z4,z5])],[(0,[z40,z1,z2,z24,z3,z4,z5]),(1,[z1,z2,z4,z5,z41,z6]),(1,[z1,z2,z3,z4,z5,z42]),(0,[z1,z2,z3,z4,z43,z5,z6])],[(0,[z1,z44,z45,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z46]),(0,[z1,z47,z2,z48,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z49,z5]),(0,[z1,z2,z3,z50,z4,z5,z6]),(1,[z1,z2,z3,z51,z4,z5]),(0,[z1,z2,z3,z5,z52,z6,z25])],[(0,[z1,z47,z2,z3,z4,z5,z53])]],
   [[(0,[z54,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z55,z56,z5,z6]),(0,[z1,z2,z3,z12,z4,z57,z5])],[(0,[z1,z58,z2,z3,z4,z5,z6])],[(0,[z59,z1,z2,z60,z4,z5,z6]),(1,[z1,z2,z3,z12,z56,z5]),(0,[z1,z61,z2,z3,z4,z5,z6]),(0,[z1,z2,z62,z24,z3,z4,z5]),(0,[z1,z63,z2,z3,z4,z5,z6])],[(0,[z64,z1,z2,z3,z12,z4,z5]),(0,[z65,z1,z2,z24,z3,z4,z5])],[(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z67])],[(1,[z26,z2,z3,z56,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z16,z45,z4,z5,z6]),(0,[z1,z68,z2,z3,z69,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z6])],[(0,[z1,z71,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z73]),(0,[z1,z7,z2,z3,z12,z4,z5]),(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z1,z75,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z76])],[(0,[z1,z2,z3,z77,z5,z6,z78]),(0,[z1,z2,z62,z31,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6])]],
   [[(0,[z1,z68,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z80,z6]),(0,[z1,z81,z2,z3,z4,z5,z6]),(1,[z82,z1,z2,z3,z12,z5])],[(0,[z1,z83,z2,z3,z4,z5,z6]),(0,[z59,z1,z2,z62,z4,z5,z6]),(0,[z84,z1,z2,z3,z4,z5,z6]),(0,[z85,z1,z2,z3,z4,z5,z86]),(0,[z1,z2,z3,z87,z4,z5,z6]),(0,[z1,z88,z2,z3,z4,z5,z6]),(0,[z1,z89,z2,z3,z4,z5,z6]),(0,[z1,z2,z90,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z2,z60,z3,z17,z4,z5,z6]),(0,[z92,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z93]),(0,[z1,z2,z3,z4,z5,z6,z94]),(0,[z1,z95,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z96,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z97,z6])],[(0,[z1,z2,z98,z24,z3,z4,z5]),(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z47,z88,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z100,z5,z6]),(0,[z1,z2,z3,z101,z4,z5,z6]),(0,[z1,z2,z3,z102,z4,z5,z6])],[(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z104]),(0,[z1,z2,z3,z12,z4,z105,z5]),(0,[z1,z2,z106,z24,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z107]),(0,[z1,z2,z3,z4,z108,z5,z6]),(0,[z1,z2,z23,z4,z109,z5,z6]),(0,[z1,z2,z24,z3,z4,z110,z5])],[(1,[z1,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z112]),(1,[z1,z2,z4,z5,z113,z6]),(0,[z1,z114,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z115,z6]),(0,[z116,z1,z2,z3,z4,z5,z6]),(0,[z1,z117,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z118,z4,z5,z6]),(0,[z1,z119,z3,z4,z109,z5,z6]),(0,[z1,z2,z3,z4,z120,z5,z6])]],
   [[(0,[z1,z2,z121,z3,z4,z5,z6]),(0,[z40,z2,z60,z3,z4,z5,z6]),(0,[z85,z1,z2,z3,z122,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z123]),(0,[z1,z2,z124,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z125,z5,z6])],[(0,[z1,z68,z45,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z126,z6]),(0,[z1,z2,z3,z4,z5,z6,z127]),(0,[z1,z2,z24,z3,z128,z4,z5])],[(0,[z1,z2,z98,z3,z4,z5,z6]),(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z130,z4,z5,z6]),(0,[z1,z2,z131,z3,z4,z5,z6])],[(0,[z1,z2,z106,z3,z4,z5,z6])],[(0,[z1,z2,z3,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z133,z6]),(0,[z134,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z135,z3,z4,z5])],[(0,[z1,z136,z2,z3,z4,z5,z6])],[(0,[z34,z1,z2,z3,z4,z5,z137]),(1,[z1,z68,z3,z70,z5,z6]),(0,[z1,z2,z3,z4,z138,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z25])],[(0,[z139,z1,z2,z3,z77,z5,z6]),(0,[z1,z2,z27,z3,z4,z5,z6]),(0,[z1,z2,z140,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z141,z5,z6]),(0,[z1,z2,z142,z4,z70,z5,z6]),(0,[z1,z2,z3,z12,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z143,z6])]],
   [[(0,[z1,z98,z45,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z145,z5,z6]),(0,[z1,z2,z3,z4,z146,z5,z6]),(0,[z1,z2,z30,z4,z5,z147,z6])],[(0,[z1,z2,z3,z4,z57,z5,z6]),(0,[z1,z2,z3,z4,z5,z148,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z1,z2,z4,z109,z5,z113,z6]),(0,[z1,z2,z3,z12,z4,z4,z5])],[(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z56,z5]),(0,[z1,z2,z151,z152,z4,z5,z6])],[(0,[z1,z2,z153,z3,z4,z5,z6]),(1,[z1,z154,z3,z4,z5,z155]),(1,[z1,z2,z4,z5,z156,z6]),(0,[z157,z1,z2,z3,z4,z5,z6])],[(0,[z158,z1,z2,z3,z4,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z60,z4,z5,z6]),(0,[z85,z1,z2,z160,z4,z5,z6])],[(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z1,z88,z2,z4,z162,z5,z6]),(0,[z1,z2,z3,z163,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z8,z6]),(0,[z1,z2,z164,z4,z5,z6,z155]),(0,[z1,z2,z31,z4,z5,z165,z6]),(1,[z1,z2,z32,z4,z5,z6])],[(0,[z1,z7,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z166]),(0,[z1,z2,z3,z4,z5,z167,z6]),(0,[z168,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z109,z5,z6])],[(0,[z64,z1,z3,z169,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z3,z4,z5,z46,z25]),(0,[z1,z2,z3,z4,z5,z6,z42]),(0,[z1,z171,z3,z4,z5,z36,z6]),(0,[z1,z2,z3,z69,z109,z5,z6]),(0,[z1,z172,z2,z24,z3,z4,z5])]],
   [[(0,[z173,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z174])],[(0,[z59,z1,z2,z151,z4,z5,z6]),(0,[z1,z2,z3,z4,z175,z5,z6]),(0,[z1,z2,z176,z3,z4,z5,z6]),(0,[z1,z2,z62,z3,z4,z5,z177]),(0,[z1,z2,z3,z4,z5,z6,z178]),(0,[z1,z2,z3,z4,z5,z6,z179])],[(0,[z1,z2,z3,z180,z4,z5,z6]),(1,[z1,z181,z3,z4,z5,z6]),(0,[z26,z1,z2,z3,z77,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z6]),(0,[z1,z2,z4,z183,z5,z8,z6]),(1,[z1,z2,z152,z130,z5,z6]),(0,[z1,z2,z184,z3,z4,z5,z6])],[(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z186,z6]),(0,[z1,z187,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z62,z4,z5,z6])],[(0,[z1,z2,z24,z3,z17,z4,z5]),(0,[z1,z2,z3,z188,z4,z5,z6]),(1,[z85,z2,z3,z4,z189,z6]),(0,[z1,z2,z45,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z155]),(0,[z1,z2,z190,z3,z4,z105,z5]),(0,[z1,z2,z3,z191,z4,z5,z6]),(0,[z1,z2,z3,z55,z4,z6,z78])],[(0,[z1,z2,z192,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z193,z6]),(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z147,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z195,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z197,z3,z4,z5,z6]),(0,[z1,z2,z198,z3,z4,z5,z6]),(0,[z1,z172,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z69,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z67]),(0,[z1,z2,z200,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z201])],[(0,[z202,z1,z44,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z203,z6]),(1,[z1,z3,z4,z5,z204,z6]),(0,[z82,z1,z2,z3,z5,z6,z78])]],
   [[(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z1,z2,z16,z30,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z206,z6]),(0,[z1,z207,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z12,z4,z5]),(0,[z1,z2,z152,z3,z130,z5,z6]),(0,[z1,z2,z3,z4,z208,z5,z6])],[(1,[z209,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z210]),(0,[z1,z2,z3,z4,z49,z5,z6]),(0,[z1,z2,z211,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z110,z5])],[(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z1,z88,z2,z4,z5,z165,z6]),(0,[z1,z2,z3,z4,z213,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z6]),(0,[z215,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z216,z5,z6]),(0,[z1,z47,z2,z3,z12,z4,z5])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z217]),(0,[z1,z218,z2,z3,z4,z5,z6]),(0,[z1,z2,z219,z3,z4,z5,z6]),(0,[z1,z2,z16,z3,z12,z4,z5])],[(0,[z1,z2,z220,z3,z4,z5,z6]),(0,[z1,z2,z3,z221,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z36]),(0,[z1,z222,z2,z3,z4,z5,z6])],[(0,[z1,z223,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z224,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z225]),(0,[z1,z2,z3,z4,z226,z5,z6]),(0,[z1,z2,z3,z4,z5,z227,z6]),(0,[z1,z2,z3,z12,z128,z4,z5])],[(0,[z59,z1,z2,z24,z3,z4,z5]),(0,[z139,z2,z3,z77,z4,z5,z6]),(0,[z1,z2,z228,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z229,z5,z6]),(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z231,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z232]),(0,[z233,z1,z2,z3,z4,z5,z6])],[],[(0,[z144,z1,z2,z3,z4,z57,z6]),(0,[z1,z2,z234,z3,z4,z5,z6]),(0,[z1,z68,z2,z3,z70,z5,z6]),(0,[z1,z2,z24,z3,z4,z105,z5]),(0,[z1,z2,z24,z3,z4,z5,z165])],[(0,[z1,z235,z2,z3,z4,z5,z6])],[(0,[z236,z1,z2,z3,z4,z5,z6]),(0,[z237,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z238]),(0,[z1,z88,z2,z239,z4,z5,z6]),(0,[z1,z47,z45,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z123]),(0,[z1,z2,z151,z3,z4,z5,z6]),(0,[z1,z2,z16,z3,z4,z162,z6])],[(0,[z1,z2,z3,z4,z5,z240,z6]),(0,[z1,z2,z241,z3,z4,z5,z6])],[(0,[z64,z2,z98,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z242,z6]),(0,[z59,z1,z2,z3,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5,z6]),(0,[z244,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z245]),(0,[z85,z1,z2,z3,z4,z5,z246])]],
   [[(0,[z1,z44,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z247]),(0,[z1,z2,z248,z3,z4,z5,z6])],[(0,[z1,z2,z3,z17,z12,z4,z5]),(0,[z1,z2,z3,z4,z249,z5,z6]),(0,[z1,z250,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z251,z12,z4,z5])],[(0,[z1,z2,z252,z3,z4,z5,z6]),(0,[z1,z2,z253,z3,z4,z5,z6]),(0,[z254,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z255,z3,z4,z5,z6]),(0,[z34,z1,z2,z24,z3,z4,z5]),(0,[z1,z47,z3,z4,z5,z8,z6]),(0,[z256,z1,z2,z3,z4,z5,z6])],[(0,[z1,z257,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z151,z4,z5,z6]),(0,[z1,z3,z169,z4,z5,z8,z6]),(0,[z1,z258,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z259,z5,z6]),(0,[z260,z1,z2,z24,z3,z4,z5])],[(0,[z1,z2,z60,z3,z4,z5,z6]),(0,[z1,z2,z152,z3,z12,z4,z5])],[(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z2,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z262,z5,z6]),(0,[z1,z2,z3,z263,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z86]),(0,[z85,z1,z2,z3,z12,z4,z5]),(0,[z1,z264,z2,z3,z4,z5,z6]),(0,[z1,z2,z265,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z171,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z12,z4,z5,z177])],[(0,[z1,z2,z3,z4,z266,z5,z6]),(1,[z1,z2,z3,z4,z5,z22]),(0,[z1,z2,z16,z130,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z162,z6]),(0,[z1,z2,z3,z4,z5,z6,z267]),(0,[z1,z2,z3,z4,z5,z268,z6]),(0,[z1,z2,z269,z3,z4,z5,z6])],[(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z202,z44,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z69,z5,z6]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z82,z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z272,z6]),(0,[z1,z2,z273,z3,z4,z5,z6]),(0,[z1,z2,z3,z274,z4,z5,z6])]],
   [[(0,[z202,z1,z68,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z275,z5,z6]),(0,[z1,z7,z47,z3,z4,z5,z6]),(0,[z276,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z277,z3,z4,z5,z6])],[(0,[z34,z1,z2,z3,z4,z5,z6]),(0,[z278,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z279,z3,z4,z5,z6])],[(0,[z1,z88,z2,z17,z4,z5,z6]),(0,[z260,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z280,z6]),(0,[z1,z2,z3,z4,z5,z123,z6]),(0,[z1,z2,z24,z3,z4,z5,z8]),(0,[z1,z2,z16,z3,z4,z147,z6]),(1,[z1,z2,z3,z4,z5,z179]),(0,[z1,z2,z3,z128,z4,z110,z5]),(0,[z281,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z282,z2,z3,z4,z5,z6]),(0,[z1,z283,z2,z3,z4,z5,z6]),(0,[z40,z1,z181,z3,z4,z5,z6]),(1,[z40,z2,z60,z4,z5,z6]),(0,[z1,z2,z284,z3,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6])],[(0,[z26,z1,z2,z3,z4,z5,z6]),(0,[z85,z82,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z204,z6]),(0,[z82,z1,z2,z3,z12,z5,z6])],[(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z287,z5,z6,z155]),(0,[z1,z2,z3,z128,z4,z5,z36]),(0,[z1,z2,z288,z3,z4,z5,z6])],[(0,[z1,z2,z289,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z4,z5,z6])],[(0,[z1,z44,z3,z4,z5,z8,z6]),(0,[z290,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z291]),(1,[z1,z257,z3,z4,z5,z6]),(0,[z1,z2,z160,z3,z4,z5,z6]),(0,[z1,z292,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z293,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z294,z5,z6]),(0,[z1,z2,z24,z3,z4,z70,z5]),(0,[z1,z199,z2,z3,z4,z5,z295]),(0,[z1,z2,z3,z4,z5,z6,z296])],[(0,[z1,z2,z16,z60,z4,z5,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z24,z3,z4,z5]),(0,[z1,z2,z45,z4,z5,z147,z6]),(0,[z1,z2,z3,z298,z4,z70,z5]),(0,[z299,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z109,z5,z6,z78])],[(0,[z1,z88,z44,z3,z4,z5,z6]),(0,[z1,z300,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z301,z56,z6]),(0,[z1,z2,z302,z3,z4,z5,z6])],[(0,[z1,z68,z2,z3,z169,z5,z6])],[(0,[z1,z2,z3,z303,z4,z5,z6]),(0,[z1,z2,z3,z4,z304,z5,z6]),(0,[z1,z2,z3,z305,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z147,z6]),(0,[z1,z2,z62,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z306,z6]),(0,[z64,z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z307,z4,z5,z6]),(0,[z1,z2,z308,z3,z4,z5,z6]),(1,[z1,z2,z309,z4,z5,z6]),(0,[z1,z154,z2,z3,z4,z5,z36])],[(0,[z310,z1,z2,z3,z4,z5,z6]),(0,[z1,z88,z2,z45,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z36,z6]),(0,[z1,z2,z152,z130,z4,z5,z6]),(0,[z311,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z309,z4,z56,z5,z6]),(0,[z1,z312,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z165])]],
   [[(0,[z1,z313,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z314,z6])],[(0,[z1,z2,z315,z3,z4,z5,z6]),(1,[z139,z2,z3,z77,z5,z6]),(0,[z1,z2,z3,z4,z316,z5,z6])],[(1,[z64,z98,z3,z4,z5,z6]),(0,[z202,z1,z2,z252,z4,z5,z6]),(0,[z202,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z317]),(0,[z1,z318,z2,z3,z4,z5,z6]),(0,[z144,z2,z3,z4,z57,z5,z6]),(0,[z1,z2,z319,z3,z4,z5,z6])],[(0,[z1,z199,z2,z3,z70,z5,z6]),(0,[z320,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z321,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z36]),(1,[z1,z2,z30,z4,z147,z6]),(0,[z1,z2,z24,z3,z4,z5,z78])],[(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z323,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z324,z6]),(0,[z1,z2,z3,z4,z5,z6,z325]),(0,[z1,z2,z3,z4,z5,z6,z326])],[(0,[z1,z2,z3,z55,z77,z5,z6]),(0,[z1,z2,z24,z3,z130,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z327]),(0,[z40,z59,z2,z3,z4,z5,z6]),(0,[z1,z2,z328,z3,z4,z5,z6]),(0,[z1,z2,z329,z3,z4,z5,z6]),(0,[z1,z330,z2,z3,z4,z5,z6]),(0,[z331,z1,z2,z24,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z332,z6]),(0,[z85,z1,z2,z3,z4,z57,z6]),(0,[z1,z2,z3,z4,z333,z5,z6]),(0,[z1,z334,z2,z3,z4,z5,z6]),(0,[z1,z335,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z336,z4,z5,z6])]],
   [[(0,[z1,z2,z337,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z338,z5,z6]),(0,[z1,z3,z111,z4,z56,z5,z6]),(0,[z1,z2,z3,z12,z55,z4,z5]),(0,[z1,z2,z339,z24,z3,z4,z5])],[(0,[z1,z2,z3,z340,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z341,z6]),(1,[z1,z2,z3,z224,z5,z6])],[(0,[z1,z68,z3,z4,z5,z8,z6]),(0,[z1,z2,z130,z4,z105,z5,z6]),(0,[z1,z2,z4,z162,z5,z147,z6])],[(0,[z1,z2,z17,z4,z5,z147,z6]),(0,[z19,z1,z2,z31,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z342]),(0,[z1,z2,z24,z16,z3,z4,z5])],[(0,[z1,z2,z3,z4,z343,z5,z6]),(0,[z1,z2,z344,z3,z4,z5,z6]),(0,[z1,z345,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z346,z5,z6])],[(0,[z331,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z347,z12,z4,z5])],[(0,[z209,z1,z2,z3,z4,z56,z6]),(1,[z1,z2,z3,z4,z5,z86]),(0,[z1,z68,z3,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z348,z5,z6]),(0,[z1,z2,z3,z4,z349,z5,z6]),(0,[z1,z2,z32,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z350]),(0,[z1,z2,z3,z12,z4,z5,z8]),(1,[z1,z2,z151,z105,z5,z6]),(0,[z1,z2,z339,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z77,z4,z56,z5,z6]),(0,[z1,z2,z3,z4,z351,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z352,z1,z2,z3,z4,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z76])],[(0,[z1,z98,z3,z4,z5,z8,z6]),(0,[z1,z7,z2,z3,z4,z49,z6]),(0,[z1,z2,z152,z3,z105,z5,z6]),(0,[z1,z2,z3,z4,z354,z5,z6])],[(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z356,z3,z4,z5,z6]),(0,[z144,z1,z2,z24,z3,z4,z5])],[(0,[z1,z2,z24,z3,z4,z5,z137]),(0,[z1,z357,z2,z3,z4,z5,z6]),(0,[z1,z2,z358,z3,z4,z5,z6]),(0,[z1,z2,z359,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z177])],[(0,[z360,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z361,z4,z5,z6]),(0,[z1,z29,z2,z4,z162,z5,z6]),(1,[z82,z1,z2,z3,z6,z78]),(0,[z1,z2,z3,z12,z4,z5,z362])],[(1,[z1,z2,z3,z122,z5,z6]),(0,[z19,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z12,z4,z70,z5]),(0,[z1,z7,z3,z169,z4,z5,z6]),(1,[z1,z2,z48,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z363])],[(0,[z64,z1,z98,z3,z4,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6]),(0,[z1,z68,z7,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z53]),(0,[z365,z1,z2,z3,z4,z5,z6]),(0,[z1,z366,z2,z3,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z25])],[(0,[z1,z2,z31,z3,z12,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z367,z6]),(0,[z1,z47,z2,z368,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6]),(0,[z1,z2,z3,z4,z370,z5,z6])],[(0,[z1,z7,z98,z3,z4,z5,z6]),(0,[z40,z1,z2,z4,z5,z165,z6]),(0,[z1,z2,z3,z77,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z5,z46]),(0,[z1,z2,z3,z371,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6]),(0,[z1,z154,z3,z4,z5,z6,z155]),(0,[z1,z2,z373,z3,z4,z5,z6])],[(0,[z1,z2,z3,z374,z4,z5,z6]),(0,[z1,z2,z24,z3,z375,z4,z5])],[(0,[z1,z2,z3,z4,z122,z5,z6]),(0,[z1,z2,z3,z4,z5,z41,z6]),(0,[z1,z2,z3,z4,z376,z5,z6]),(0,[z1,z3,z4,z377,z105,z5,z6])],[(1,[z1,z2,z18,z3,z4,z5]),(0,[z1,z199,z2,z3,z169,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z378]),(0,[z1,z2,z3,z4,z379,z5,z6]),(0,[z1,z2,z24,z380,z3,z4,z5])],[(0,[z381,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z382,z3,z4,z5,z6]),(0,[z1,z383,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z384,z4,z5,z6]),(0,[z1,z2,z385,z3,z4,z5,z6]),(0,[z1,z2,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z239,z12,z4,z5]),(1,[z1,z330,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z109,z5])],[(0,[z1,z2,z3,z4,z386,z5,z6]),(0,[z59,z1,z2,z17,z4,z5,z6]),(0,[z2,z3,z4,z5,z46,z6,z137]),(0,[z1,z387,z2,z3,z4,z5,z6])]],
   [[(0,[z40,z1,z2,z3,z12,z4,z5]),(0,[z388,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z389,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z78]),(0,[z1,z119,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z25])],[(1,[z1,z2,z160,z4,z5,z6]),(0,[z1,z88,z2,z30,z4,z5,z6]),(0,[z390,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z391,z5,z6]),(0,[z1,z2,z3,z4,z5,z137,z25]),(0,[z1,z2,z392,z3,z4,z5,z6]),(0,[z1,z2,z62,z16,z4,z5,z6])],[(0,[z1,z2,z393,z3,z4,z5,z6]),(0,[z394,z1,z2,z3,z4,z5,z6]),(0,[z19,z1,z2,z62,z3,z4,z5]),(0,[z1,z2,z395,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z396,z6]),(0,[z1,z2,z3,z4,z397,z5,z6]),(0,[z1,z199,z2,z24,z3,z4,z5]),(0,[z1,z2,z398,z3,z4,z5,z6]),(0,[z1,z399,z2,z3,z4,z5,z6])],[(0,[z202,z1,z2,z180,z4,z5,z6]),(0,[z1,z2,z3,z56,z5,z6,z78]),(0,[z1,z2,z3,z4,z5,z6,z400]),(0,[z1,z401,z3,z4,z5,z147,z6]),(1,[z1,z2,z3,z4,z5,z402]),(0,[z403,z1,z2,z3,z4,z5,z6])],[(0,[z1,z404,z2,z3,z4,z5,z6]),(0,[z1,z88,z2,z3,z12,z4,z5]),(0,[z1,z47,z2,z24,z3,z4,z5])],[(0,[z1,z405,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z406,z5,z6]),(0,[z65,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z407,z4,z5,z6])],[(0,[z408,z1,z2,z3,z4,z5,z6]),(0,[z409,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z246,z6]),(0,[z1,z410,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z162,z5,z411]),(0,[z1,z2,z3,z55,z4,z5,z6])]],
   [[(0,[z34,z1,z2,z62,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z412]),(0,[z103,z1,z2,z3,z12,z4,z5])],[(0,[z413,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z414,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z301,z6]),(0,[z1,z2,z3,z415,z4,z5,z6]),(1,[z1,z2,z142,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z416,z6])],[(0,[z1,z417,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z418]),(0,[z1,z2,z24,z45,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z419]),(0,[z1,z2,z3,z4,z420,z5,z6])],[(0,[z421,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z189,z6]),(0,[z1,z2,z3,z4,z5,z6,z422]),(0,[z1,z2,z3,z4,z5,z113,z6])],[(0,[z1,z2,z24,z3,z239,z4,z5]),(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z1,z2,z3,z4,z5,z6,z424])],[(0,[z1,z2,z98,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z425,z5,z6]),(1,[z34,z2,z3,z4,z5,z46]),(0,[z426,z1,z2,z3,z4,z5,z6]),(1,[z1,z68,z2,z3,z12,z5]),(0,[z1,z2,z3,z130,z12,z4,z5]),(0,[z1,z2,z31,z3,z128,z4,z5]),(0,[z1,z2,z24,z3,z55,z4,z5]),(0,[z1,z2,z3,z4,z110,z5,z6])],[(0,[z139,z1,z2,z3,z56,z5,z6]),(1,[z1,z2,z3,z427,z4,z5]),(0,[z428,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z429,z5,z6]),(0,[z1,z2,z3,z4,z5,z430,z6]),(0,[z1,z2,z130,z4,z5,z147,z6]),(0,[z1,z2,z3,z431,z4,z5,z6]),(1,[z1,z2,z3,z12,z5,z76])]],
   [[(0,[z1,z432,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z137]),(0,[z1,z2,z433,z3,z4,z5,z6]),(0,[z1,z2,z3,z434,z4,z5,z6]),(0,[z1,z2,z190,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z435]),(0,[z1,z2,z4,z5,z41,z6,z137]),(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z49,z5,z6]),(0,[z1,z154,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z437])],[(0,[z1,z44,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z438,z4,z5,z6]),(0,[z40,z1,z2,z130,z4,z5,z6]),(0,[z1,z2,z3,z4,z439,z5,z6]),(0,[z1,z3,z169,z4,z70,z5,z6])],[(0,[z1,z2,z3,z274,z5,z6,z25]),(0,[z1,z2,z33,z3,z4,z5,z25])],[(0,[z440,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z442,z5]),(0,[z1,z2,z33,z3,z12,z4,z5]),(1,[z1,z2,z3,z4,z110,z25])],[(0,[z1,z2,z3,z4,z429,z5,z6]),(0,[z1,z88,z3,z239,z4,z5,z6]),(0,[z1,z2,z380,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z443]),(0,[z26,z2,z3,z4,z56,z5,z6]),(0,[z1,z444,z2,z3,z4,z5,z6]),(0,[z85,z1,z2,z3,z445,z5,z6]),(0,[z1,z47,z2,z3,z4,z49,z6])],[(0,[z1,z446,z2,z3,z4,z5,z6]),(0,[z1,z2,z364,z4,z56,z5,z6]),(0,[z85,z1,z2,z24,z3,z4,z5]),(0,[z1,z88,z2,z130,z4,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z155]),(0,[z448,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z30,z3,z4,z5,z6]),(0,[z1,z2,z24,z24,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z449,z4,z5,z6]),(1,[z1,z2,z450,z4,z5,z6]),(0,[z1,z2,z451,z3,z4,z5,z6]),(0,[z1,z199,z3,z169,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z53]),(0,[z1,z154,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z147,z165,z6]),(0,[z1,z2,z3,z4,z5,z452,z6]),(0,[z1,z2,z3,z4,z442,z5,z6])],[(0,[z1,z44,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z17,z4,z5,z6]),(0,[z1,z181,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z56,z5]),(0,[z139,z1,z2,z3,z4,z5,z453]),(0,[z1,z2,z3,z12,z77,z5,z6]),(0,[z1,z2,z454,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z455,z5,z6]),(0,[z1,z2,z3,z4,z5,z156,z6]),(0,[z1,z456,z2,z3,z4,z5,z6]),(0,[z1,z2,z135,z3,z4,z5,z78])],[(0,[z26,z1,z2,z3,z56,z5,z6]),(0,[z1,z457,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z458,z4,z5,z6]),(1,[z1,z119,z3,z4,z5,z6])],[(1,[z1,z2,z337,z3,z4,z5]),(1,[z1,z2,z62,z4,z5,z177]),(0,[z1,z2,z3,z4,z5,z402,z78]),(0,[z1,z2,z3,z12,z4,z109,z5])],[(1,[z1,z2,z3,z4,z5,z246]),(0,[z1,z11,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z12,z5,z6])],[(0,[z459,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z460,z5,z6]),(0,[z1,z2,z164,z3,z4,z5,z6]),(0,[z1,z2,z151,z3,z130,z5,z6]),(0,[z1,z2,z3,z4,z5,z461,z6]),(0,[z1,z2,z3,z4,z462,z5,z6]),(0,[z1,z2,z463,z3,z4,z5,z6])],[(0,[z464,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z465]),(0,[z1,z2,z3,z4,z110,z6,z25])],[(1,[z1,z29,z45,z4,z5,z6]),(0,[z1,z2,z3,z298,z4,z5,z6]),(0,[z1,z2,z24,z33,z3,z4,z5])]],
   [[],[(0,[z26,z139,z2,z3,z4,z5,z6]),(0,[z1,z466,z2,z3,z4,z5,z6]),(0,[z1,z88,z3,z169,z4,z5,z6]),(0,[z1,z2,z3,z467,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z201,z6])],[(1,[z1,z2,z252,z4,z5,z6]),(0,[z1,z2,z468,z3,z4,z5,z6]),(0,[z1,z2,z469,z3,z4,z5,z6]),(0,[z1,z401,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z470,z4,z5,z6]),(0,[z1,z2,z62,z4,z5,z6,z177]),(0,[z1,z2,z200,z3,z12,z4,z5]),(1,[z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z24,z269,z3,z4,z5])],[(1,[z1,z2,z192,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z471]),(0,[z1,z472,z2,z3,z4,z5,z6]),(0,[z1,z2,z182,z4,z70,z5,z6]),(0,[z1,z7,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z155,z25]),(0,[z1,z473,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z474,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z475]),(0,[z1,z2,z3,z51,z4,z5,z6]),(0,[z1,z2,z476,z3,z4,z5,z6]),(0,[z1,z2,z3,z477,z4,z5,z6])],[(0,[z1,z29,z2,z45,z4,z5,z6]),(0,[z1,z478,z2,z3,z4,z5,z6]),(0,[z1,z68,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z69,z5,z6])],[(0,[z1,z2,z479,z3,z4,z5,z6]),(0,[z85,z1,z2,z340,z4,z5,z6]),(0,[z1,z2,z239,z4,z5,z147,z6]),(0,[z1,z171,z2,z3,z4,z5,z36]),(0,[z1,z2,z480,z3,z4,z5,z6]),(0,[z1,z481,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z482,z4,z5,z6]),(0,[z1,z2,z3,z483,z4,z5,z6]),(0,[z1,z2,z3,z4,z484,z5,z6]),(0,[z1,z2,z3,z485,z4,z105,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z1,z2,z3,z4,z5,z6,z453]),(0,[z1,z2,z3,z128,z4,z5,z137]),(0,[z1,z487,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z488,z4,z5,z6]),(0,[z1,z2,z3,z4,z489,z5,z6])],[(0,[z1,z2,z490,z3,z4,z5,z6]),(0,[z1,z88,z2,z62,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z491,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z221,z12,z4,z5])],[(0,[z34,z1,z2,z3,z429,z5,z6]),(0,[z1,z68,z2,z3,z12,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z4,z109,z6]),(0,[z1,z2,z3,z493,z4,z5,z6])],[(0,[z59,z1,z2,z4,z5,z165,z6]),(1,[z1,z414,z3,z4,z5,z6]),(0,[z1,z45,z3,z239,z4,z5,z6]),(0,[z1,z2,z33,z3,z128,z4,z5])],[(0,[z202,z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z494,z4,z5,z6]),(0,[z1,z29,z88,z3,z4,z5,z6]),(0,[z1,z68,z2,z3,z4,z5,z6]),(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z1,z496,z2,z3,z4,z5,z6]),(0,[z1,z2,z497,z3,z4,z5,z6]),(0,[z1,z2,z3,z498,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z499,z6])],[(0,[z1,z2,z500,z3,z4,z5,z6]),(1,[z1,z88,z239,z4,z5,z6]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z2,z151,z16,z4,z5,z6]),(0,[z1,z2,z24,z30,z3,z4,z5]),(0,[z1,z2,z3,z4,z502,z5,z6])],[(0,[z1,z2,z503,z3,z4,z5,z6]),(0,[z1,z2,z504,z3,z4,z5,z6]),(1,[z1,z2,z3,z274,z5,z6])],[(0,[z1,z2,z3,z4,z505,z5,z6]),(0,[z1,z2,z3,z4,z5,z506,z6]),(0,[z1,z2,z3,z128,z4,z5,z155]),(0,[z1,z2,z31,z3,z4,z5,z165]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z2,z3,z4,z5,z507,z6])]],
   [[(0,[z1,z2,z151,z4,z105,z5,z6])],[(0,[z1,z2,z508,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z509]),(0,[z1,z2,z3,z4,z5,z6,z510])],[(0,[z59,z1,z2,z3,z12,z4,z5]),(0,[z1,z511,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(0,[z1,z2,z3,z4,z513,z5,z6]),(0,[z514,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z515,z3,z4,z5,z6])],[(0,[z19,z2,z3,z4,z5,z6,z137]),(0,[z34,z1,z2,z31,z3,z4,z5]),(0,[z1,z2,z516,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z517,z5,z6])],[(0,[z1,z2,z4,z5,z156,z6,z155]),(0,[z1,z2,z3,z4,z5,z518,z6])],[(0,[z139,z1,z2,z3,z12,z4,z5]),(0,[z85,z1,z27,z3,z4,z5,z6]),(0,[z1,z2,z519,z3,z4,z5,z6])],[(0,[z1,z2,z520,z3,z4,z5,z6]),(0,[z1,z2,z521,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z522,z5,z6]),(0,[z1,z45,z3,z169,z4,z5,z6]),(0,[z1,z171,z154,z3,z4,z5,z6]),(0,[z1,z154,z2,z3,z4,z5,z155])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z523]),(0,[z1,z2,z60,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z524,z5,z6]),(0,[z1,z2,z525,z3,z4,z5,z6]),(1,[z1,z199,z3,z169,z5,z6]),(0,[z1,z2,z3,z4,z162,z5,z6])],[(0,[z1,z2,z526,z3,z4,z5,z6]),(0,[z1,z2,z3,z527,z4,z5,z6]),(1,[z1,z2,z190,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z1,z2,z3,z12,z4,z69,z5])],[(0,[z1,z2,z3,z4,z529,z5,z6]),(1,[z1,z2,z3,z5,z52,z6])],[(0,[z1,z2,z24,z3,z169,z4,z5]),(0,[z1,z2,z3,z12,z4,z5,z6])],[(0,[z530,z1,z2,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z531])],[(0,[z34,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z532,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z155]),(0,[z1,z533,z2,z3,z4,z5,z6]),(0,[z534,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z535,z4,z5]),(0,[z536,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z537,z5,z6]),(0,[z1,z2,z3,z538,z4,z5,z6]),(0,[z1,z2,z450,z3,z4,z5,z6]),(0,[z1,z2,z539,z3,z4,z5,z6]),(0,[z1,z2,z3,z540,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z541]),(0,[z1,z2,z3,z4,z5,z6,z542]),(1,[z1,z2,z33,z3,z128,z4])],[(0,[z1,z2,z24,z3,z4,z56,z5]),(1,[z1,z2,z3,z12,z77,z5]),(1,[z1,z2,z3,z543,z5,z6]),(0,[z1,z2,z3,z4,z544,z5,z6]),(1,[z1,z2,z24,z3,z69,z5]),(0,[z1,z2,z545,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z546,z5,z6]),(0,[z26,z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z547,z5,z6]),(0,[z1,z2,z3,z4,z5,z52,z6])],[(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z202,z1,z3,z169,z4,z5,z6]),(1,[z59,z2,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z549]),(0,[z1,z2,z3,z4,z5,z6,z550]),(0,[z34,z1,z2,z3,z4,z5,z46]),(0,[z1,z88,z2,z151,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z295]),(0,[z1,z2,z3,z4,z551,z5,z6])],[(0,[z1,z68,z199,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z552,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z553])],[(0,[z1,z554,z2,z3,z4,z5,z6]),(0,[z1,z2,z555,z3,z4,z5,z6])],[(1,[z1,z2,z180,z4,z5,z6]),(0,[z59,z1,z2,z130,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z46,z6])],[(0,[z202,z1,z98,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z556,z6]),(0,[z1,z2,z3,z4,z5,z557,z6]),(0,[z1,z2,z558,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z56,z5,z6]),(0,[z1,z2,z3,z4,z301,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z559]),(0,[z1,z29,z2,z4,z5,z165,z6]),(0,[z1,z2,z368,z3,z4,z5,z6]),(0,[z1,z2,z3,z560,z4,z5,z6]),(0,[z1,z2,z3,z561,z4,z5,z6]),(0,[z1,z2,z3,z375,z4,z5,z6])],[(1,[z19,z2,z3,z4,z5,z137]),(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z563,z6]),(0,[z1,z2,z3,z4,z5,z165,z6]),(0,[z1,z2,z564,z3,z4,z5,z6])],[(0,[z1,z565,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z170]),(1,[z1,z7,z3,z4,z49,z6]),(0,[z1,z2,z62,z3,z4,z5,z25]),(0,[z566,z1,z2,z24,z3,z4,z5])]],
   [[(0,[z1,z2,z414,z3,z4,z5,z6]),(0,[z1,z2,z45,z3,z4,z5,z6]),(0,[z1,z2,z62,z3,z12,z4,z5])],[(1,[z1,z2,z3,z4,z5,z453]),(0,[z1,z2,z3,z4,z5,z567,z6]),(0,[z1,z2,z3,z568,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z569]),(0,[z1,z2,z3,z4,z5,z6,z570]),(1,[z1,z2,z3,z55,z109,z6])],[(0,[z2,z3,z4,z57,z5,z189,z6]),(0,[z1,z2,z571,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z346,z5])],[(0,[z1,z2,z192,z3,z17,z4,z5]),(0,[z1,z2,z3,z309,z4,z5,z6]),(0,[z1,z199,z2,z3,z12,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z179])],[(0,[z572,z1,z2,z3,z4,z5,z6]),(0,[z1,z300,z3,z4,z56,z5,z6]),(0,[z1,z2,z3,z573,z4,z5,z6]),(0,[z1,z29,z2,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z574,z6]),(0,[z1,z2,z575,z3,z4,z5,z6])],[(0,[z1,z199,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z105,z5,z6]),(0,[z1,z576,z2,z3,z4,z5,z6])],[(0,[z1,z2,z24,z60,z3,z4,z5]),(0,[z1,z29,z2,z239,z4,z5,z6]),(0,[z1,z2,z577,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z8,z6]),(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z362])],[(0,[z1,z2,z3,z4,z578,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z579]),(0,[z1,z88,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z239,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6]),(0,[z1,z2,z23,z3,z4,z5,z6]),(1,[z1,z2,z24,z3,z12,z5]),(0,[z1,z2,z90,z24,z3,z4,z5]),(0,[z581,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z582,z6]),(1,[z1,z2,z265,z3,z4,z5]),(0,[z1,z2,z16,z3,z4,z5,z6]),(1,[z1,z2,z16,z4,z162,z6])],[(1,[z1,z2,z182,z4,z5,z6]),(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z36,z6,z155]),(1,[z1,z2,z3,z12,z109,z5])],[(0,[z1,z2,z3,z4,z5,z584,z6]),(0,[z1,z2,z3,z4,z5,z6,z585])],[(0,[z1,z586,z2,z3,z4,z5,z6]),(0,[z1,z45,z3,z4,z49,z5,z6]),(0,[z1,z3,z4,z49,z5,z8,z6]),(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z128,z4,z5,z6])],[(0,[z1,z2,z3,z589,z4,z5,z6]),(0,[z1,z2,z135,z3,z4,z5,z6]),(0,[z1,z2,z3,z535,z4,z109,z5])],[(0,[z1,z2,z3,z427,z4,z5,z6]),(0,[z1,z2,z3,z590,z4,z5,z6]),(0,[z34,z2,z3,z4,z5,z46,z6]),(0,[z1,z2,z3,z4,z5,z591,z6]),(0,[z1,z29,z45,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z592,z6]),(0,[z1,z2,z151,z3,z105,z5,z6]),(0,[z1,z2,z151,z4,z5,z147,z6]),(0,[z1,z2,z593,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z594,z5,z6])],[(0,[z1,z595,z2,z3,z4,z5,z6]),(0,[z1,z596,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z597,z5,z6]),(0,[z1,z2,z3,z4,z5,z402,z6])],[(0,[z1,z598,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z295,z6]),(1,[z1,z2,z164,z4,z5,z6]),(0,[z1,z599,z2,z3,z4,z5,z6]),(0,[z600,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z601,z2,z3,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z189,z6]),(0,[z1,z2,z3,z12,z169,z4,z5]),(0,[z1,z2,z602,z3,z4,z5,z6]),(0,[z1,z2,z603,z3,z4,z5,z6]),(1,[z1,z2,z31,z4,z5,z165]),(0,[z82,z1,z2,z3,z55,z5,z6]),(0,[z1,z345,z2,z3,z12,z4,z5]),(0,[z1,z2,z33,z3,z4,z110,z6])],[(0,[z209,z1,z2,z3,z4,z5,z6]),(0,[z604,z1,z2,z3,z4,z5,z6]),(1,[z1,z401,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z605,z5,z6])],[(0,[z139,z1,z2,z3,z4,z5,z170]),(0,[z1,z2,z3,z12,z4,z5,z189]),(0,[z1,z2,z606,z3,z4,z5,z6]),(0,[z1,z2,z3,z607,z4,z5,z6]),(0,[z1,z2,z3,z608,z4,z5,z6]),(0,[z34,z1,z2,z3,z543,z5,z6]),(0,[z1,z2,z3,z4,z5,z609,z6]),(0,[z1,z171,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z78])],[(0,[z1,z2,z3,z4,z610,z5,z6]),(0,[z1,z2,z3,z169,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z147]),(0,[z1,z2,z3,z4,z611,z5,z6]),(0,[z1,z2,z3,z55,z4,z109,z6])],[(1,[z1,z300,z3,z4,z5,z6]),(0,[z1,z2,z3,z612,z4,z5,z6]),(0,[z1,z2,z33,z3,z128,z4,z6])],[(0,[z1,z2,z3,z17,z4,z5,z6]),(0,[z1,z2,z60,z4,z5,z147,z6]),(0,[z144,z1,z2,z3,z55,z4,z6]),(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z251,z4,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z250,z2,z3,z4,z5,z6])],[(0,[z19,z1,z2,z3,z4,z5,z137]),(0,[z1,z29,z2,z130,z4,z5,z6]),(1,[z1,z2,z3,z287,z5,z6]),(0,[z1,z2,z3,z4,z615,z5,z6])],[(1,[z1,z2,z364,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z616,z6]),(1,[z1,z2,z368,z4,z5,z6]),(1,[z1,z2,z4,z183,z5,z6]),(0,[z1,z2,z62,z3,z128,z4,z5]),(0,[z1,z2,z24,z3,z4,z69,z5]),(0,[z1,z617,z2,z3,z4,z5,z6])]],
   [[(0,[z40,z1,z2,z60,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z618,z6]),(0,[z619,z1,z2,z3,z4,z5,z6]),(0,[z1,z620,z2,z3,z4,z5,z6]),(0,[z1,z2,z152,z3,z4,z5,z6]),(0,[z1,z330,z3,z4,z105,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z177])],[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z622,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z377,z5,z6]),(0,[z1,z2,z24,z3,z4,z162,z5])],[(0,[z1,z2,z3,z4,z5,z623,z6]),(0,[z1,z2,z3,z77,z69,z5,z6])],[(0,[z1,z624,z2,z3,z4,z5,z6]),(0,[z59,z2,z3,z17,z4,z5,z6]),(0,[z625,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z48,z4,z5,z6]),(0,[z1,z2,z3,z128,z4,z6,z25])],[(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z627,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z628,z6]),(0,[z1,z2,z3,z4,z287,z5,z6]),(0,[z1,z2,z16,z4,z162,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z411]),(0,[z1,z2,z3,z12,z493,z4,z5]),(0,[z1,z2,z629,z3,z4,z5,z6])],[(0,[z1,z88,z2,z60,z4,z5,z6]),(0,[z85,z144,z2,z3,z4,z5,z6]),(0,[z1,z2,z33,z3,z4,z5,z6])],[(0,[z1,z2,z3,z630,z4,z5,z6]),(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z632,z3,z4,z5,z6])],[(0,[z40,z1,z2,z62,z4,z5,z6]),(0,[z82,z144,z1,z2,z3,z4,z6]),(0,[z1,z633,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z4,z5,z42]),(0,[z1,z2,z3,z51,z4,z162,z5])]],
   [[(0,[z64,z1,z44,z3,z4,z5,z6]),(0,[z1,z88,z98,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z46]),(0,[z1,z2,z24,z152,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z634,z6])],[(0,[z1,z635,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z636,z6]),(0,[z1,z2,z3,z445,z4,z5,z6])],[(0,[z1,z2,z3,z4,z637,z5,z6]),(0,[z638,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z77,z4,z5]),(0,[z85,z2,z3,z4,z5,z189,z6]),(0,[z1,z2,z3,z4,z639,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z137]),(0,[z1,z2,z640,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z177])],[(1,[z1,z2,z3,z445,z5,z6]),(0,[z1,z641,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z642,z5,z6]),(0,[z1,z2,z33,z336,z4,z5,z6])],[(0,[z1,z2,z3,z4,z643,z5,z6]),(1,[z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z644,z3,z4,z5,z6])],[(0,[z64,z202,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z645,z5,z6]),(0,[z646,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z151,z3,z4,z5]),(0,[z1,z2,z62,z4,z5,z147,z6]),(0,[z390,z1,z2,z3,z12,z4,z5])],[(0,[z1,z2,z647,z3,z4,z5,z6])],[(0,[z1,z2,z3,z12,z5,z6,z76])]],
   [[(0,[z1,z2,z3,z648,z4,z5,z6]),(0,[z1,z649,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z69,z5,z6,z76]),(0,[z1,z2,z3,z4,z650,z5,z6])],[(0,[z651,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z49,z5]),(0,[z1,z2,z3,z4,z652,z5,z6])],[(0,[z1,z2,z653,z3,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z165,z6]),(0,[z1,z2,z3,z12,z654,z4,z5])],[(0,[z1,z2,z24,z3,z4,z57,z5]),(0,[z1,z2,z3,z224,z5,z6,z155]),(0,[z1,z2,z151,z3,z12,z4,z5]),(0,[z1,z2,z3,z4,z5,z655,z6])],[(0,[z1,z2,z3,z656,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z657]),(0,[z1,z2,z658,z3,z4,z5,z6]),(0,[z1,z2,z659,z3,z4,z5,z6]),(0,[z1,z660,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z535,z4,z5,z6])],[(0,[z44,z2,z98,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z165,z6,z177])],[(0,[z202,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z427,z4,z56,z5]),(0,[z661,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z662,z6])],[(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z664,z6]),(0,[z1,z2,z3,z543,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z665,z6]),(0,[z1,z2,z3,z142,z4,z5,z6]),(1,[z1,z47,z3,z4,z8,z6])]],
   [[(0,[z1,z2,z3,z666,z4,z5,z6]),(0,[z1,z667,z2,z3,z4,z5,z6]),(0,[z1,z68,z88,z3,z4,z5,z6]),(0,[z1,z2,z152,z3,z4,z5,z22]),(0,[z1,z2,z3,z12,z4,z5,z147])],[(0,[z1,z2,z3,z4,z5,z668,z6]),(0,[z1,z669,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z298,z4,z5]),(0,[z1,z670,z2,z3,z4,z5,z6]),(0,[z1,z2,z671,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z76]),(0,[z1,z235,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z110,z5,z25]),(1,[z1,z2,z336,z4,z5,z6])],[(0,[z1,z2,z3,z4,z672,z5,z6]),(0,[z1,z2,z3,z673,z4,z5,z6]),(0,[z1,z674,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z675,z4,z5,z6]),(0,[z1,z2,z3,z55,z109,z5,z6]),(1,[z1,z3,z4,z5,z79,z6]),(0,[z1,z2,z24,z516,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z676]),(1,[z1,z2,z340,z4,z5,z6]),(0,[z1,z2,z16,z239,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z517,z5])],[(0,[z677,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z678,z6]),(0,[z1,z2,z679,z3,z4,z5,z6])],[(0,[z1,z2,z680,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z681,z5,z6]),(0,[z85,z1,z2,z3,z4,z189,z6]),(0,[z1,z682,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z683]),(0,[z1,z3,z4,z109,z5,z79,z6])],[(0,[z1,z2,z337,z3,z17,z4,z5]),(0,[z1,z2,z3,z4,z684,z5,z6]),(0,[z1,z2,z3,z4,z685,z5,z6]),(0,[z1,z2,z3,z686,z4,z5,z6]),(0,[z1,z2,z3,z4,z377,z5,z6]),(1,[z1,z2,z3,z485,z4,z5]),(0,[z1,z3,z4,z5,z204,z147,z6]),(0,[z1,z2,z3,z12,z4,z162,z5])],[(0,[z40,z1,z2,z151,z4,z5,z6]),(0,[z139,z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z687,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z688])]],
   [[(1,[z202,z44,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z189]),(0,[z1,z2,z3,z689,z4,z5,z6]),(0,[z1,z2,z3,z4,z690,z5,z6]),(0,[z1,z2,z3,z128,z4,z5,z46]),(0,[z1,z88,z3,z4,z49,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z155]),(0,[z1,z2,z62,z3,z4,z5,z165]),(0,[z1,z2,z24,z31,z3,z4,z5]),(0,[z1,z2,z255,z24,z3,z4,z5])],[(0,[z691,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z68,z3,z4,z5,z6]),(0,[z1,z692,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z56,z5,z6]),(0,[z1,z2,z441,z4,z5,z8,z6]),(0,[z1,z2,z152,z3,z4,z5,z67]),(0,[z1,z2,z3,z347,z4,z5,z6]),(0,[z13,z1,z2,z24,z3,z4,z5])],[(0,[z85,z1,z257,z3,z4,z5,z6]),(0,[z85,z1,z2,z3,z55,z4,z6]),(0,[z19,z1,z2,z24,z3,z4,z5]),(1,[z1,z2,z441,z4,z5,z6]),(0,[z82,z1,z2,z3,z69,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z693]),(0,[z1,z694,z2,z3,z4,z5,z6]),(0,[z1,z695,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z485,z4,z5,z6]),(0,[z1,z2,z30,z3,z12,z4,z5]),(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z4,z6,z78])],[(0,[z1,z2,z3,z4,z697,z5,z6]),(0,[z1,z2,z450,z4,z5,z6,z137]),(0,[z698,z1,z2,z3,z4,z5,z6]),(0,[z1,z154,z2,z3,z12,z4,z5])],[(0,[z1,z2,z3,z4,z699,z5,z6]),(0,[z1,z700,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z701,z5,z6]),(0,[z1,z2,z3,z4,z702,z5,z6]),(1,[z1,z2,z3,z4,z5,z411]),(0,[z82,z1,z2,z3,z12,z4,z5])],[(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z704,z3,z4,z5,z6]),(0,[z1,z705,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z458,z12,z4,z5]),(0,[z1,z2,z3,z654,z4,z5,z6])],[(0,[z1,z2,z3,z12,z77,z4,z5]),(0,[z1,z2,z265,z3,z4,z70,z5]),(1,[z1,z199,z2,z3,z12,z5]),(0,[z1,z2,z3,z4,z5,z706,z6]),(0,[z1,z2,z24,z3,z69,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z707,z6]),(0,[z1,z2,z708,z3,z4,z5]),(0,[z1,z3,z4,z377,z5,z6]),(0,[z1,z2,z48,z12,z4,z5]),(0,[z1,z3,z709,z4,z5,z6])],[(0,[z1,z2,z3,z710,z5,z6]),(0,[z40,z2,z687,z4,z5,z6]),(0,[z1,z2,z3,z711,z4,z5]),(0,[z1,z7,z3,z4,z712,z6]),(0,[z1,z2,z23,z4,z5,z179]),(0,[z1,z2,z3,z12,z102,z5])],[(0,[z1,z44,z252,z4,z5,z6]),(0,[z713,z2,z3,z4,z5,z6]),(0,[z1,z2,z564,z4,z147,z6])],[(0,[z1,z2,z24,z3,z224,z5]),(0,[z1,z24,z3,z4,z5,z79])],[(0,[z1,z714,z2,z3,z4,z5])],[(0,[z1,z2,z715,z4,z5,z6]),(0,[z1,z2,z3,z12,z415,z5]),(0,[z1,z2,z3,z716,z5,z6]),(0,[z1,z2,z717,z12,z4,z5])],[(0,[z1,z718,z3,z4,z5,z6]),(0,[z1,z2,z160,z4,z5,z246]),(0,[z1,z199,z3,z12,z169,z5])],[(0,[z1,z2,z24,z252,z4,z5]),(0,[z1,z2,z3,z719,z4,z5]),(0,[z1,z181,z24,z3,z4,z5]),(0,[z1,z2,z3,z720,z4,z5]),(0,[z1,z2,z4,z5,z156,z6]),(0,[z1,z2,z3,z721,z4,z5]),(0,[z1,z154,z3,z4,z5,z155])]],
   [[(0,[z85,z2,z3,z445,z189,z6]),(0,[z1,z2,z3,z722,z5,z6]),(0,[z1,z2,z3,z4,z5,z723]),(0,[z1,z2,z130,z5,z518,z6])],[(0,[z1,z405,z2,z3,z12,z5]),(0,[z1,z29,z220,z4,z5,z6]),(0,[z1,z724,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z725,z6]),(0,[z1,z2,z224,z5,z156,z6]),(0,[z1,z330,z3,z12,z4,z5]),(0,[z1,z2,z32,z4,z5,z6])],[(0,[z1,z2,z726,z3,z5,z6]),(0,[z1,z2,z3,z445,z5,z6]),(0,[z1,z2,z3,z727,z4,z5])],[(0,[z1,z2,z24,z3,z4,z5]),(0,[z1,z2,z728,z4,z5,z6]),(0,[z1,z2,z729,z4,z5,z6]),(0,[z1,z2,z3,z543,z5,z46]),(0,[z1,z2,z16,z4,z213,z6]),(0,[z1,z2,z730,z3,z4,z5]),(0,[z1,z731,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z732,z177]),(0,[z1,z2,z3,z458,z4,z346])],[(0,[z1,z2,z180,z12,z4,z5]),(0,[z1,z2,z3,z4,z733,z6]),(0,[z1,z2,z160,z12,z4,z5]),(0,[z1,z2,z368,z4,z5,z123]),(0,[z1,z2,z3,z12,z5,z706])],[(0,[z1,z734,z3,z4,z5,z6]),(0,[z1,z235,z106,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z735]),(0,[z1,z2,z152,z130,z5,z6])],[(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z737]),(0,[z1,z364,z111,z4,z5,z6])]],
   [[(0,[z1,z738,z3,z4,z5,z6]),(0,[z1,z739,z3,z4,z5,z6]),(0,[z85,z2,z3,z4,z189,z6]),(0,[z1,z2,z31,z482,z4,z5]),(0,[z1,z441,z169,z4,z5,z6]),(0,[z1,z172,z2,z3,z224,z5])],[(0,[z202,z3,z568,z4,z5,z6]),(0,[z1,z3,z4,z5,z740,z6]),(0,[z1,z2,z4,z5,z741,z6]),(0,[z1,z88,z742,z4,z5,z6]),(0,[z82,z1,z2,z3,z402,z78])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z743,z4,z5,z6]),(0,[z1,z2,z340,z445,z5,z6]),(0,[z19,z2,z3,z4,z5,z744])],[(0,[z139,z2,z3,z77,z5,z453]),(0,[z1,z2,z3,z12,z538,z5]),(0,[z1,z2,z745,z4,z5,z6]),(0,[z331,z1,z2,z3,z12,z5])],[(0,[z1,z2,z746,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z747]),(0,[z1,z2,z3,z4,z5,z748]),(0,[z26,z2,z24,z3,z56,z5]),(0,[z1,z2,z3,z749,z5,z6]),(0,[z1,z2,z62,z3,z543,z5]),(0,[z1,z2,z451,z3,z12,z5]),(0,[z1,z2,z142,z12,z4,z5])],[(0,[z1,z2,z3,z12,z5,z93]),(0,[z1,z2,z3,z224,z128,z5]),(0,[z1,z30,z4,z204,z147,z6]),(0,[z82,z1,z2,z24,z3,z78]),(0,[z1,z2,z750,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z751]),(0,[z1,z47,z3,z4,z8,z6]),(0,[z1,z2,z752,z3,z4,z5]),(0,[z1,z2,z16,z4,z100,z6])],[(0,[z1,z2,z753,z4,z5,z6]),(0,[z1,z754,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z672,z5]),(0,[z1,z2,z12,z4,z5,z113]),(0,[z1,z755,z3,z4,z5,z6])]],
   [[(0,[z26,z2,z309,z56,z5,z6]),(0,[z85,z2,z340,z4,z189,z6]),(0,[z1,z2,z3,z4,z5,z756]),(0,[z1,z2,z3,z298,z4,z5]),(0,[z1,z2,z757,z4,z5,z6])],[(0,[z1,z2,z182,z12,z4,z5]),(0,[z1,z4,z5,z79,z113,z6]),(0,[z1,z2,z33,z336,z128,z4])],[(0,[z1,z2,z340,z4,z5,z6]),(0,[z1,z2,z3,z758,z4,z5]),(0,[z1,z759,z3,z4,z5,z6]),(0,[z1,z401,z4,z5,z165,z6])],[(0,[z1,z2,z3,z760,z5,z6]),(0,[z1,z68,z252,z4,z5,z6]),(0,[z1,z2,z761,z4,z5,z6]),(0,[z1,z2,z24,z3,z122,z5]),(0,[z34,z2,z380,z3,z4,z5]),(0,[z1,z330,z130,z4,z5,z6]),(0,[z1,z2,z3,z762,z5,z6])],[(0,[z26,z3,z111,z56,z5,z6]),(0,[z1,z68,z3,z12,z654,z5]),(0,[z1,z2,z3,z12,z287,z5]),(0,[z1,z2,z3,z69,z763,z5])],[(0,[z1,z181,z60,z4,z5,z6]),(0,[z1,z47,z3,z4,z591,z6]),(0,[z1,z2,z3,z764,z5,z6]),(0,[z1,z2,z3,z485,z4,z5])],[(0,[z1,z2,z3,z4,z765,z6]),(0,[z1,z766,z3,z4,z5,z6]),(0,[z1,z3,z4,z49,z712,z6]),(0,[z1,z2,z164,z4,z5,z25]),(0,[z1,z2,z62,z4,z5,z267])],[(0,[z1,z2,z4,z162,z341,z6]),(0,[z1,z2,z164,z12,z4,z5]),(0,[z1,z2,z671,z3,z12,z5]),(0,[z1,z2,z90,z375,z4,z5]),(0,[z1,z2,z33,z3,z4,z201])]],
   [[(0,[z1,z3,z169,z386,z5,z6]),(0,[z1,z330,z190,z3,z4,z5]),(0,[z1,z2,z767,z3,z4,z5]),(0,[z1,z3,z12,z4,z5,z79])],[(0,[z1,z88,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z768]),(0,[z1,z2,z3,z4,z5,z769]),(0,[z1,z27,z3,z445,z5,z6]),(0,[z1,z2,z3,z12,z406,z5]),(0,[z1,z2,z441,z4,z5,z6]),(0,[z1,z199,z3,z370,z5,z6]),(0,[z1,z401,z3,z12,z4,z5]),(0,[z82,z1,z2,z3,z12,z362])],[(0,[z1,z2,z3,z4,z770,z5]),(0,[z1,z300,z309,z4,z5,z6]),(0,[z1,z27,z24,z3,z4,z5]),(0,[z1,z2,z62,z608,z4,z5]),(0,[z1,z2,z450,z4,z5,z25]),(0,[z1,z2,z30,z4,z591,z6]),(0,[z1,z3,z169,z771,z5,z6]),(0,[z1,z2,z3,z772,z5,z6]),(0,[z1,z119,z3,z69,z5,z6])],[(0,[z1,z2,z4,z5,z165,z549]),(0,[z1,z2,z3,z773,z5,z6]),(0,[z2,z60,z753,z4,z5,z6]),(0,[z1,z2,z255,z3,z12,z5]),(0,[z1,z2,z450,z12,z4,z5]),(0,[z1,z401,z239,z4,z5,z6]),(1,[z1,z3,z4,z712,z6])],[(0,[z1,z181,z62,z4,z5,z6]),(0,[z1,z2,z774,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z775]),(0,[z1,z2,z16,z12,z4,z162])],[(0,[z1,z2,z776,z3,z56,z5]),(0,[z1,z2,z18,z3,z429,z5]),(0,[z1,z207,z2,z3,z12,z5]),(0,[z1,z47,z441,z4,z8,z6]),(0,[z1,z119,z3,z12,z4,z5])],[(0,[z1,z2,z777,z3,z4,z6]),(0,[z40,z2,z24,z60,z4,z5]),(0,[z1,z2,z3,z12,z4,z778]),(0,[z1,z2,z3,z128,z4,z346])],[(0,[z64,z682,z3,z4,z5,z6]),(0,[z85,z27,z3,z4,z189,z6]),(0,[z1,z2,z779,z4,z5,z6]),(0,[z1,z2,z265,z142,z4,z5]),(0,[z1,z2,z4,z5,z780,z6]),(0,[z1,z2,z781,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z782]),(0,[z1,z2,z3,z4,z5,z783]),(0,[z1,z18,z3,z111,z4,z5]),(0,[z1,z784,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z785]),(0,[z1,z2,z3,z12,z305,z5]),(0,[z1,z2,z287,z5,z156,z6])],[(0,[z1,z27,z3,z4,z5,z6]),(0,[z285,z2,z3,z56,z5,z6]),(0,[z1,z786,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z5,z166]),(0,[z1,z2,z329,z3,z12,z5]),(0,[z1,z2,z3,z4,z229,z25]),(0,[z1,z787,z2,z4,z5,z6])],[(0,[z1,z2,z3,z788,z4,z6]),(0,[z1,z2,z789,z4,z5,z6]),(0,[z1,z2,z3,z12,z5,z42]),(0,[z1,z3,z169,z5,z416,z6]),(0,[z1,z2,z3,z4,z5,z22])],[(0,[z1,z2,z3,z4,z5,z790]),(0,[z1,z2,z18,z3,z69,z5]),(0,[z139,z2,z3,z12,z77,z5]),(0,[z1,z257,z3,z445,z5,z6]),(0,[z1,z2,z3,z274,z110,z25])],[(0,[z1,z2,z3,z56,z5,z170]),(0,[z1,z257,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z42]),(0,[z1,z441,z4,z49,z5,z6]),(0,[z1,z2,z3,z12,z5,z179])],[(0,[z1,z554,z3,z4,z8,z6]),(0,[z82,z1,z2,z3,z12,z78]),(0,[z1,z3,z4,z791,z5,z6]),(0,[z390,z2,z3,z221,z4,z5])],[(0,[z1,z2,z3,z792,z5,z6]),(1,[z1,z2,z4,z5,z732]),(0,[z1,z2,z3,z4,z5,z179])],[(0,[z1,z2,z793,z4,z5,z6]),(0,[z794,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z795,z5]),(0,[z1,z2,z796,z4,z5,z6]),(0,[z1,z2,z152,z130,z5,z67])]],
   [[(0,[z1,z2,z3,z4,z797,z5]),(0,[z1,z798,z3,z4,z5,z6]),(0,[z1,z88,z2,z51,z4,z5])],[(0,[z1,z2,z3,z799,z4,z5]),(0,[z1,z2,z3,z12,z56,z5]),(0,[z1,z27,z340,z4,z5,z6]),(1,[z1,z2,z4,z800,z6]),(0,[z1,z2,z3,z109,z6,z801])],[(0,[z1,z802,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z803])],[(0,[z1,z804,z3,z4,z5,z6]),(0,[z1,z2,z24,z160,z4,z5]),(0,[z2,z3,z4,z5,z6,z805]),(0,[z1,z2,z3,z4,z5,z67]),(0,[z1,z2,z24,z3,z612,z5]),(0,[z1,z383,z2,z3,z12,z5]),(0,[z1,z2,z24,z806,z4,z5])],[(0,[z85,z81,z2,z3,z4,z6]),(0,[z82,z1,z2,z3,z5,z402])],[(0,[z2,z807,z3,z4,z5,z6]),(0,[z1,z2,z808,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z809]),(0,[z1,z2,z24,z810,z4,z5])],[(0,[z1,z2,z811,z4,z5,z6]),(0,[z34,z2,z3,z543,z5,z46]),(0,[z1,z2,z164,z128,z4,z5]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z12,z109])],[(0,[z64,z98,z24,z3,z4,z5]),(0,[z1,z401,z48,z4,z5,z6]),(0,[z1,z2,z3,z4,z712,z6])]],
   [[(0,[z1,z2,z813,z3,z4,z6]),(0,[z1,z2,z3,z12,z386,z5]),(0,[z1,z814,z3,z4,z5,z6]),(0,[z1,z88,z384,z4,z5,z6]),(0,[z390,z2,z3,z12,z77,z5]),(0,[z1,z2,z3,z4,z815,z6]),(0,[z1,z88,z239,z12,z4,z5]),(0,[z1,z816,z3,z4,z5,z6])],[(0,[z1,z2,z309,z4,z5,z6]),(0,[z1,z2,z18,z309,z4,z5]),(0,[z19,z2,z3,z493,z4,z5]),(0,[z1,z2,z3,z12,z5,z225])],[(0,[z1,z624,z2,z3,z12,z5]),(0,[z1,z2,z817,z4,z5,z6]),(0,[z1,z2,z450,z128,z4,z5]),(0,[z34,z2,z659,z3,z4,z5]),(0,[z1,z45,z742,z4,z5,z6]),(0,[z1,z2,z3,z818,z5,z6]),(0,[z1,z154,z3,z224,z5,z155]),(0,[z1,z2,z819,z4,z5,z6]),(0,[z82,z1,z2,z135,z3,z78])],[(0,[z2,z3,z820,z56,z5,z6]),(0,[z1,z821,z3,z4,z5,z6]),(0,[z1,z2,z822,z3,z4,z5]),(0,[z1,z742,z3,z4,z5,z6]),(0,[z1,z68,z45,z3,z12,z5]),(0,[z1,z3,z771,z70,z5,z6]),(0,[z1,z2,z823,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z824]),(0,[z1,z2,z3,z12,z561,z5]),(0,[z1,z2,z3,z4,z5,z825])],[(0,[z1,z181,z151,z4,z5,z6]),(0,[z428,z1,z2,z3,z12,z5]),(0,[z1,z2,z12,z4,z5,z156])],[(0,[z1,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z274,z5,z46]),(0,[z1,z2,z4,z5,z113,z6])],[(0,[z1,z2,z826,z3,z4,z6]),(0,[z1,z2,z368,z4,z5,z53]),(0,[z1,z154,z2,z3,z224,z5])],[(0,[z1,z2,z827,z3,z4,z5]),(0,[z1,z2,z31,z3,z543,z5]),(0,[z34,z2,z3,z4,z5,z744]),(0,[z1,z2,z3,z12,z5,z238]),(0,[z1,z68,z88,z3,z12,z5]),(0,[z1,z2,z3,z828,z4,z5]),(0,[z1,z47,z2,z3,z829,z5]),(0,[z1,z2,z30,z4,z147,z6]),(0,[z1,z2,z200,z4,z5,z165])]],
   [[(0,[z1,z2,z830,z4,z5,z6]),(0,[z1,z831,z2,z3,z4,z5]),(0,[z1,z2,z3,z12,z681,z5]),(0,[z40,z2,z4,z5,z227,z6]),(0,[z1,z2,z832,z3,z4,z5]),(0,[z1,z119,z3,z535,z4,z5]),(0,[z1,z2,z12,z4,z5,z833])],[(0,[z1,z300,z18,z3,z4,z5]),(0,[z1,z2,z336,z12,z4,z5])],[(0,[z59,z2,z658,z4,z5,z6]),(0,[z1,z2,z834,z3,z4,z5]),(0,[z1,z2,z24,z364,z4,z5]),(0,[z1,z2,z3,z445,z5,z86]),(0,[z1,z2,z3,z580,z12,z5]),(0,[z1,z835,z2,z4,z5,z6]),(0,[z331,z1,z2,z3,z274,z5])],[(0,[z1,z2,z3,z836,z4,z5]),(1,[z1,z3,z771,z5,z6]),(0,[z1,z2,z837,z4,z5,z6]),(0,[z1,z2,z135,z3,z4,z5])],[(0,[z1,z3,z4,z838,z5,z6]),(0,[z1,z2,z839,z4,z5,z6]),(0,[z1,z2,z269,z4,z5,z177]),(0,[z82,z1,z2,z3,z6,z362]),(0,[z1,z23,z4,z5,z79,z6]),(0,[z1,z2,z3,z840,z5,z6])],[(1,[z2,z3,z4,z5,z744]),(0,[z1,z68,z3,z70,z5,z6]),(0,[z1,z2,z3,z224,z5,z6]),(0,[z1,z330,z151,z4,z5,z6])],[(0,[z59,z2,z192,z17,z4,z5]),(0,[z1,z2,z841,z3,z4,z5]),(0,[z1,z2,z842,z4,z5,z6]),(0,[z1,z190,z3,z4,z377,z5])],[(0,[z1,z2,z843,z4,z5,z6]),(0,[z1,z2,z680,z4,z147,z6]),(0,[z1,z2,z3,z4,z844,z5]),(0,[z1,z2,z18,z3,z4,z301]),(0,[z19,z2,z450,z4,z5,z137]),(0,[z1,z2,z602,z3,z128,z4]),(0,[z1,z2,z24,z336,z4,z5])]],
   [[(0,[z1,z2,z3,z845,z5,z6]),(0,[z202,z44,z252,z4,z5,z6]),(0,[z202,z44,z3,z12,z4,z5]),(1,[z2,z753,z4,z5,z6]),(0,[z85,z2,z3,z4,z189,z86]),(0,[z1,z88,z647,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z846]),(0,[z1,z2,z3,z12,z467,z5]),(0,[z244,z1,z2,z62,z4,z5]),(0,[z1,z2,z847,z3,z4,z5])],[(0,[z1,z2,z848,z3,z5,z6]),(0,[z1,z2,z849,z3,z4,z5]),(0,[z1,z850,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z543,z5]),(0,[z1,z2,z3,z5,z6,z851]),(0,[z1,z2,z24,z152,z130,z5])],[(0,[z1,z2,z3,z4,z852,z6]),(0,[z1,z2,z3,z4,z5,z853]),(0,[z1,z2,z3,z4,z5,z86]),(0,[z1,z68,z182,z4,z5,z6]),(0,[z1,z576,z3,z4,z5,z155])],[(0,[z1,z2,z3,z12,z429,z5]),(0,[z1,z2,z854,z3,z4,z5]),(0,[z1,z3,z4,z712,z8,z6]),(0,[z1,z2,z3,z4,z800,z6])],[(0,[z59,z2,z17,z12,z4,z5]),(0,[z1,z68,z199,z3,z12,z5]),(0,[z1,z47,z3,z12,z4,z8]),(0,[z1,z2,z359,z3,z12,z5]),(0,[z1,z855,z3,z4,z5,z6]),(0,[z1,z119,z3,z55,z109,z6]),(1,[z1,z2,z3,z763,z5]),(0,[z1,z2,z3,z274,z110,z5])],[(0,[z1,z98,z252,z4,z5,z6]),(0,[z1,z2,z3,z856,z5,z6]),(0,[z1,z2,z62,z4,z502,z5]),(0,[z1,z2,z857,z12,z4,z5])],[(0,[z1,z2,z858,z4,z5,z6]),(0,[z1,z2,z859,z4,z5,z6]),(0,[z1,z300,z3,z4,z301,z6]),(0,[z1,z2,z255,z3,z543,z5]),(0,[z1,z3,z4,z5,z6,z860]),(0,[z1,z2,z3,z4,z517,z25])],[(0,[z1,z861,z3,z4,z5,z6]),(0,[z85,z2,z3,z122,z189,z6]),(0,[z1,z2,z51,z4,z5,z147]),(0,[z1,z2,z3,z862,z4,z5])]],
   [[(0,[z1,z2,z863,z4,z5,z6]),(0,[z1,z864,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z6,z78]),(0,[z1,z2,z535,z4,z5,z113]),(0,[z1,z2,z865,z4,z5,z6]),(0,[z1,z2,z3,z128,z4,z866])],[(0,[z1,z181,z3,z4,z5,z6]),(0,[z1,z2,z3,z867,z5,z6]),(0,[z1,z2,z130,z681,z5,z6]),(0,[z1,z2,z364,z4,z301,z6]),(0,[z1,z2,z3,z122,z5,z6]),(0,[z1,z2,z24,z789,z4,z5])],[(0,[z1,z2,z340,z4,z5,z86]),(0,[z19,z2,z658,z3,z4,z5]),(0,[z1,z2,z24,z4,z5,z113])],[(1,[z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z2,z869,z3,z4,z5]),(0,[z1,z2,z3,z12,z5,z296]),(0,[z1,z2,z151,z190,z105,z5]),(0,[z1,z330,z24,z3,z4,z5]),(0,[z1,z2,z16,z51,z4,z5])],[(0,[z1,z2,z3,z4,z5,z870]),(0,[z1,z300,z3,z427,z4,z5]),(0,[z139,z2,z3,z77,z5,z170]),(0,[z1,z2,z871,z4,z5,z6]),(0,[z1,z24,z3,z4,z377,z5]),(0,[z1,z24,z3,z4,z5,z204]),(0,[z1,z872,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z873,z6]),(0,[z1,z2,z3,z4,z5,z874]),(0,[z1,z2,z776,z3,z12,z5]),(0,[z1,z2,z160,z445,z5,z6])],[(0,[z1,z282,z2,z3,z12,z5]),(0,[z1,z2,z875,z4,z5,z6]),(0,[z1,z444,z2,z3,z12,z5]),(0,[z1,z2,z876,z4,z5,z6]),(0,[z1,z3,z4,z5,z204,z6]),(0,[z1,z2,z877,z4,z5,z6]),(0,[z1,z2,z3,z4,z878,z5]),(0,[z1,z2,z3,z4,z43,z25])],[(0,[z1,z2,z364,z427,z4,z5]),(0,[z1,z2,z3,z879,z4,z5]),(0,[z1,z2,z3,z12,z445,z5]),(0,[z1,z2,z3,z4,z5,z744]),(0,[z1,z2,z3,z4,z880,z6]),(0,[z1,z2,z3,z771,z5,z6]),(0,[z1,z2,z3,z795,z4,z5]),(0,[z1,z2,z3,z4,z5,z881]),(1,[z1,z2,z3,z6,z801])]],
   [[(0,[z1,z2,z3,z4,z5,z882]),(0,[z1,z2,z192,z4,z5,z147]),(0,[z1,z2,z18,z3,z4,z5]),(0,[z1,z2,z309,z12,z56,z5]),(0,[z1,z68,z3,z146,z5,z6]),(0,[z1,z3,z4,z216,z8,z6])],[(0,[z1,z2,z3,z4,z5,z883]),(0,[z209,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z12,z301,z56]),(0,[z1,z3,z4,z5,z884,z6]),(0,[z1,z2,z340,z122,z5,z6]),(0,[z1,z2,z3,z885,z445,z5]),(0,[z1,z3,z4,z49,z423,z6]),(0,[z886,z2,z3,z4,z5,z6]),(0,[z1,z7,z3,z12,z4,z49]),(0,[z1,z3,z4,z887,z5,z6]),(0,[z1,z3,z535,z4,z5,z79]),(0,[z1,z2,z4,z5,z113,z179])],[(0,[z1,z88,z307,z4,z5,z6]),(0,[z1,z888,z3,z4,z5,z6]),(0,[z1,z2,z3,z427,z4,z301]),(0,[z1,z330,z3,z4,z5,z6]),(0,[z1,z222,z45,z4,z5,z6]),(0,[z1,z2,z3,z889,z4,z5])],[(0,[z1,z2,z3,z4,z890,z6]),(0,[z1,z2,z3,z4,z5,z891]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z209,z1,z3,z111,z4,z6]),(0,[z85,z2,z160,z4,z189,z6]),(0,[z1,z2,z164,z287,z5,z6]),(0,[z1,z2,z62,z3,z274,z5])],[(0,[z1,z893,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z685,z25]),(0,[z1,z2,z894,z4,z5,z6]),(0,[z1,z2,z151,z12,z105,z5]),(0,[z1,z2,z151,z615,z5,z6]),(0,[z1,z2,z3,z895,z4,z5])],[(0,[z1,z2,z160,z4,z5,z6]),(0,[z1,z2,z16,z4,z262,z6]),(0,[z1,z2,z896,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z897]),(0,[z1,z2,z3,z829,z5,z6])],[(0,[z1,z2,z3,z898,z5,z6]),(0,[z1,z2,z899,z3,z4,z5]),(0,[z1,z2,z900,z4,z5,z6]),(0,[z1,z2,z62,z4,z5,z732]),(0,[z1,z2,z24,z3,z55,z109])],[(0,[z1,z2,z901,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z902]),(0,[z1,z903,z3,z4,z5,z6]),(0,[z82,z144,z1,z2,z3,z12]),(0,[z1,z2,z3,z4,z5,z904]),(0,[z1,z2,z3,z4,z5,z905]),(0,[z906,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z907,z155]),(0,[z1,z2,z152,z130,z12,z5]),(0,[z1,z2,z3,z12,z5,z326]),(0,[z1,z2,z810,z4,z5,z6]),(0,[z1,z2,z4,z5,z833,z6])]],
   [[(0,[z1,z401,z30,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z402])],[(0,[z1,z2,z3,z4,z908,z6]),(0,[z26,z2,z18,z3,z56,z5]),(0,[z1,z909,z3,z4,z5,z6]),(0,[z1,z27,z3,z4,z5,z86]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z1,z68,z3,z12,z5,z8]),(0,[z1,z2,z911,z4,z5,z6]),(0,[z1,z487,z2,z3,z12,z5])],[(0,[z1,z44,z441,z4,z5,z6]),(0,[z1,z199,z3,z169,z5,z295]),(0,[z1,z2,z912,z4,z5,z6]),(0,[z1,z2,z913,z3,z4,z5]),(0,[z1,z2,z3,z772,z5,z53]),(0,[z1,z154,z3,z654,z4,z5]),(0,[z514,z1,z2,z3,z4,z362]),(0,[z1,z2,z3,z110,z52,z25])],[(0,[z1,z2,z3,z4,z5,z123]),(0,[z1,z2,z3,z5,z914,z6]),(0,[z1,z2,z3,z4,z866,z6])],[(0,[z1,z2,z915,z4,z5,z6]),(0,[z1,z300,z3,z69,z5,z6]),(0,[z1,z2,z3,z12,z343,z5]),(0,[z1,z199,z2,z3,z298,z5]),(0,[z1,z2,z806,z4,z5,z6]),(0,[z916,z2,z3,z4,z5,z6]),(0,[z1,z2,z917,z4,z5,z6])],[(0,[z1,z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z918,z5,z6]),(0,[z1,z919,z3,z4,z5,z6]),(0,[z1,z2,z12,z4,z183,z5]),(0,[z1,z330,z3,z485,z4,z5]),(0,[z1,z2,z38,z3,z12,z5])],[(0,[z1,z2,z3,z12,z5,z133]),(0,[z1,z742,z239,z4,z5,z6])],[(1,[z2,z3,z820,z5,z6]),(0,[z1,z300,z3,z12,z4,z5]),(0,[z1,z88,z632,z4,z5,z6]),(0,[z1,z68,z3,z12,z70,z5]),(0,[z1,z47,z3,z4,z8,z123])]],
   [[(0,[z1,z2,z920,z4,z5,z6]),(0,[z1,z27,z3,z122,z5,z6]),(0,[z1,z2,z24,z3,z684,z5])],[(0,[z59,z2,z753,z4,z5,z6]),(0,[z209,z1,z2,z3,z122,z6]),(0,[z1,z2,z152,z130,z5,z22])],[(0,[z202,z44,z180,z4,z5,z6]),(0,[z1,z2,z364,z12,z4,z5]),(0,[z209,z1,z2,z3,z55,z6]),(0,[z1,z2,z3,z4,z921,z6]),(0,[z1,z2,z922,z4,z5,z6]),(0,[z34,z2,z3,z4,z5,z46]),(0,[z1,z2,z3,z4,z5,z923]),(0,[z1,z2,z3,z12,z795,z5]),(0,[z1,z2,z368,z12,z4,z5])],[(0,[z1,z29,z2,z192,z4,z5]),(0,[z1,z2,z3,z429,z5,z6]),(0,[z85,z82,z1,z2,z3,z12]),(0,[z1,z182,z169,z4,z5,z6]),(0,[z1,z2,z142,z298,z4,z5]),(0,[z1,z2,z4,z800,z147,z6]),(0,[z1,z2,z924,z12,z4,z5]),(0,[z1,z2,z3,z12,z5,z76])],[(0,[z1,z2,z925,z3,z4,z5]),(0,[z1,z2,z23,z535,z4,z5])],[(0,[z1,z2,z3,z12,z4,z301]),(0,[z1,z2,z3,z4,z5,z926]),(0,[z2,z3,z4,z5,z744,z137]),(0,[z1,z88,z279,z4,z5,z6]),(0,[z1,z199,z3,z771,z5,z6]),(0,[z1,z2,z24,z151,z105,z5]),(0,[z1,z2,z3,z12,z517,z5])],[(0,[z40,z181,z60,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z927]),(0,[z1,z2,z3,z4,z928,z6]),(0,[z1,z2,z3,z12,z615,z5])],[(0,[z1,z2,z3,z12,z697,z5]),(0,[z2,z3,z77,z820,z5,z6]),(0,[z1,z2,z929,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z445,z5,z246]),(0,[z1,z2,z3,z5,z930,z6]),(0,[z1,z2,z3,z543,z5,z137]),(0,[z2,z3,z4,z5,z6,z931]),(0,[z1,z2,z3,z4,z110,z25])],[(0,[z1,z2,z4,z932,z5,z6]),(0,[z1,z2,z3,z933,z4,z5]),(0,[z1,z2,z3,z4,z5,z934]),(0,[z1,z2,z3,z4,z5,z935]),(0,[z1,z3,z12,z4,z377,z5]),(0,[z1,z3,z12,z4,z5,z204])],[(0,[z40,z2,z60,z4,z5,z6]),(0,[z1,z2,z776,z3,z4,z5]),(0,[z1,z2,z3,z936,z4,z5])],[(0,[z1,z181,z4,z5,z165,z6])],[(0,[z1,z2,z937,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z938]),(0,[z1,z27,z160,z4,z5,z6]),(0,[z85,z257,z3,z4,z189,z6])],[(0,[z426,z98,z3,z4,z5,z6]),(0,[z583,z98,z3,z4,z5,z6]),(0,[z2,z3,z4,z820,z5,z6])],[(0,[z1,z257,z3,z4,z5,z6]),(0,[z85,z2,z3,z4,z189,z246]),(0,[z1,z2,z3,z12,z224,z5]),(0,[z1,z401,z130,z4,z5,z6]),(0,[z13,z2,z255,z3,z4,z5])],[(0,[z1,z2,z3,z12,z391,z5]),(0,[z1,z2,z337,z3,z4,z5]),(0,[z1,z2,z939,z4,z5,z6]),(0,[z1,z2,z940,z4,z5,z6]),(0,[z1,z2,z24,z4,z5,z156]),(0,[z1,z2,z3,z4,z5,z941]),(0,[z1,z2,z211,z4,z5,z165]),(0,[z1,z2,z3,z942,z5,z6])]],
   [[(0,[z1,z2,z943,z3,z4,z5]),(0,[z1,z2,z24,z180,z4,z5]),(0,[z1,z3,z4,z5,z944,z6]),(0,[z1,z2,z3,z4,z5,z246]),(0,[z1,z2,z945,z4,z5,z6]),(0,[z1,z2,z3,z946,z5,z6]),(0,[z1,z2,z4,z5,z947,z6]),(0,[z1,z68,z3,z654,z5,z6]),(0,[z1,z2,z3,z6,z801,z78]),(0,[z1,z2,z23,z55,z109,z6]),(0,[z1,z2,z24,z948,z4,z5])],[(0,[z1,z2,z3,z4,z5,z949]),(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z2,z3,z4,z5,z950]),(0,[z1,z2,z951,z105,z5,z6]),(0,[z1,z2,z4,z5,z952,z6])],[(0,[z1,z2,z130,z951,z5,z6]),(0,[z1,z2,z3,z12,z5,z953])],[(0,[z1,z29,z45,z4,z5,z6]),(0,[z1,z2,z151,z529,z5,z6]),(0,[z1,z68,z441,z4,z5,z6]),(0,[z1,z2,z954,z3,z4,z5])],[(0,[z1,z2,z3,z955,z5,z6]),(0,[z1,z2,z3,z4,z5,z953])],[(0,[z1,z2,z3,z956,z5,z6]),(0,[z1,z2,z3,z957,z5,z6]),(0,[z1,z2,z3,z763,z5,z6]),(0,[z1,z2,z4,z958,z5,z6])],[(0,[z1,z2,z3,z12,z4,z5]),(0,[z1,z2,z252,z4,z5,z6]),(1,[z1,z300,z3,z12,z5]),(0,[z1,z257,z340,z4,z5,z6]),(0,[z1,z29,z4,z643,z5,z6]),(0,[z1,z959,z3,z4,z5,z6])],[(0,[z1,z2,z960,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z961]),(0,[z1,z2,z962,z4,z5,z6]),(0,[z331,z1,z2,z3,z4,z201])]],
   [[(0,[z1,z414,z24,z3,z4,z5]),(0,[z139,z2,z3,z77,z5,z6]),(0,[z26,z209,z2,z3,z56,z6]),(0,[z1,z2,z340,z4,z5,z246]),(0,[z1,z2,z3,z885,z4,z5]),(0,[z85,z2,z24,z3,z4,z189]),(0,[z1,z45,z4,z460,z5,z6]),(0,[z1,z2,z963,z4,z5,z6])],[(0,[z64,z98,z3,z4,z5,z6]),(0,[z1,z401,z60,z4,z5,z6]),(0,[z1,z2,z3,z77,z5,z402]),(0,[z1,z2,z964,z3,z4,z5])],[(0,[z600,z2,z3,z56,z5,z6])],[(0,[z1,z252,z169,z4,z5,z6]),(0,[z1,z2,z965,z4,z5,z6]),(0,[z1,z3,z4,z771,z5,z6]),(0,[z1,z3,z4,z5,z907,z6]),(0,[z1,z2,z966,z3,z4,z5]),(0,[z1,z2,z24,z3,z101,z5]),(0,[z1,z2,z31,z4,z5,z499]),(0,[z1,z2,z3,z12,z5,z412]),(0,[z1,z754,z3,z12,z4,z5])],[(0,[z1,z47,z441,z4,z5,z6]),(0,[z1,z2,z3,z4,z866,z110])],[(0,[z209,z1,z2,z3,z12,z5]),(0,[z1,z2,z3,z967,z4,z5]),(0,[z1,z2,z3,z4,z5,z968]),(0,[z82,z1,z2,z3,z12,z346])],[(0,[z1,z2,z3,z4,z5,z969]),(0,[z26,z2,z3,z301,z56,z6]),(0,[z1,z2,z340,z12,z4,z5]),(0,[z1,z2,z3,z55,z122,z6]),(0,[z1,z88,z573,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z970]),(0,[z1,z2,z24,z142,z4,z5]),(0,[z1,z2,z3,z12,z146,z5]),(0,[z1,z2,z31,z3,z274,z5])],[(0,[z1,z414,z3,z4,z5,z6]),(0,[z26,z2,z3,z12,z56,z5]),(0,[z1,z29,z512,z4,z5,z6]),(0,[z1,z2,z761,z12,z4,z5])]],
   [[(0,[z1,z2,z971,z3,z4,z5]),(0,[z1,z2,z3,z4,z972,z6]),(0,[z1,z2,z3,z973,z4,z5]),(0,[z1,z2,z24,z368,z4,z5]),(0,[z1,z2,z3,z974,z4,z5]),(0,[z1,z2,z3,z4,z5,z975]),(0,[z1,z401,z62,z4,z5,z6]),(0,[z1,z2,z976,z4,z5,z6])],[(0,[z59,z2,z497,z4,z5,z6]),(0,[z286,z1,z2,z3,z12,z5]),(0,[z1,z2,z3,z4,z5,z977]),(0,[z1,z2,z277,z3,z12,z5]),(0,[z1,z2,z62,z4,z5,z528]),(0,[z1,z2,z31,z4,z5,z732])],[(0,[z1,z181,z17,z4,z5,z6]),(0,[z1,z2,z3,z12,z611,z5]),(0,[z1,z2,z12,z109,z5,z113]),(0,[z1,z2,z3,z12,z4,z733])],[(0,[z1,z2,z3,z4,z5,z732]),(0,[z1,z2,z33,z3,z4,z866])],[(0,[z1,z2,z978,z3,z4,z5]),(0,[z2,z3,z12,z77,z56,z5]),(0,[z1,z3,z4,z979,z5,z6]),(0,[z1,z119,z23,z4,z5,z6])],[(0,[z1,z2,z980,z4,z5,z6]),(0,[z1,z3,z12,z111,z56,z5]),(0,[z1,z2,z3,z4,z5,z981]),(0,[z390,z2,z3,z77,z5,z6]),(0,[z1,z2,z441,z12,z4,z5])],[(0,[z1,z2,z3,z12,z122,z5]),(0,[z281,z2,z3,z4,z5,z46]),(0,[z1,z2,z151,z105,z5,z6]),(0,[z1,z2,z3,z4,z5,z982])],[(0,[z59,z2,z24,z17,z4,z5]),(0,[z1,z2,z983,z3,z4,z5]),(0,[z1,z2,z18,z364,z4,z5]),(0,[z1,z27,z3,z4,z5,z246]),(0,[z1,z2,z3,z984,z4,z5])]],
   [[(0,[z1,z985,z3,z4,z5,z6]),(0,[z209,z1,z2,z364,z4,z6]),(0,[z209,z1,z2,z3,z427,z4]),(0,[z1,z29,z24,z45,z4,z5]),(0,[z1,z2,z24,z16,z4,z162]),(0,[z1,z2,z3,z12,z274,z5]),(0,[z1,z2,z3,z12,z5,z52])],[(0,[z1,z986,z3,z4,z5,z6])],[(0,[z1,z2,z3,z987,z4,z5]),(0,[z209,z1,z2,z24,z3,z4]),(0,[z1,z2,z3,z274,z5,z36]),(0,[z1,z988,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z6,z801])],[(0,[z1,z88,z2,z192,z4,z5]),(0,[z1,z2,z989,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z990]),(0,[z1,z199,z24,z3,z169,z5]),(0,[z1,z2,z3,z4,z991,z5]),(0,[z1,z3,z12,z109,z5,z79])],[(0,[z1,z2,z3,z12,z666,z5]),(0,[z1,z2,z992,z3,z5,z6]),(0,[z1,z2,z48,z4,z5,z6]),(0,[z1,z199,z3,z169,z5,z6]),(0,[z1,z2,z4,z951,z5,z6]),(0,[z1,z2,z3,z4,z5,z993]),(0,[z1,z2,z23,z12,z4,z5]),(0,[z1,z994,z2,z4,z5,z6])],[(0,[z1,z27,z3,z12,z4,z5]),(0,[z1,z2,z62,z4,z5,z559]),(0,[z1,z2,z3,z12,z439,z5]),(0,[z1,z68,z265,z3,z70,z5]),(0,[z1,z2,z3,z69,z5,z42]),(0,[z1,z2,z3,z4,z5,z53]),(0,[z1,z2,z190,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z995]),(0,[z1,z996,z3,z4,z5,z6]),(0,[z1,z997,z3,z4,z5,z6]),(0,[z1,z787,z2,z12,z4,z5]),(0,[z1,z235,z2,z3,z12,z5])],[(0,[z562,z44,z3,z4,z5,z6]),(0,[z40,z1,z2,z192,z4,z5]),(0,[z1,z2,z62,z4,z489,z5]),(0,[z1,z2,z3,z5,z52,z6])],[(0,[z59,z1,z2,z192,z4,z5]),(0,[z2,z753,z3,z4,z5,z6]),(0,[z1,z2,z30,z12,z4,z147]),(0,[z1,z119,z3,z12,z109,z5]),(0,[z1,z2,z3,z69,z5,z179])]],
   [[(0,[z1,z2,z3,z4,z5,z998]),(0,[z209,z1,z300,z3,z4,z6]),(0,[z2,z3,z4,z5,z744,z6]),(0,[z2,z3,z4,z5,z46,z744]),(0,[z1,z47,z48,z4,z8,z6])],[(0,[z1,z2,z717,z4,z5,z6]),(0,[z1,z2,z999,z4,z5,z6]),(0,[z1,z2,z265,z182,z4,z5]),(0,[z1,z47,z3,z4,z8,z53]),(0,[z1,z1000,z3,z4,z5,z6]),(0,[z1,z2,z3,z535,z4,z5]),(0,[z1,z2,z3,z12,z5,z465])],[(0,[z1,z2,z3,z1001,z4,z5]),(0,[z26,z2,z364,z56,z5,z6]),(0,[z1,z2,z395,z3,z12,z5]),(0,[z1,z2,z3,z163,z12,z5]),(0,[z1,z2,z33,z3,z128,z4])],[(0,[z1,z2,z4,z5,z1002,z6]),(0,[z1,z2,z3,z543,z5,z6]),(0,[z1,z1003,z3,z4,z5,z6]),(0,[z1,z2,z3,z1004,z4,z5]),(0,[z1,z2,z4,z5,z1005,z6]),(0,[z1006,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z12,z397,z5]),(0,[z1,z2,z24,z3,z69,z5])],[(0,[z1,z2,z3,z5,z1007,z6]),(0,[z1,z1008,z3,z4,z5,z6]),(0,[z1,z2,z160,z122,z5,z6]),(0,[z1,z2,z1009,z3,z4,z5]),(0,[z1,z3,z1010,z4,z5,z6]),(0,[z1,z2,z1011,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1012]),(0,[z1,z2,z3,z829,z5,z53]),(0,[z1,z2,z3,z1013,z5,z6])],[(0,[z1,z2,z3,z4,z1014,z6]),(0,[z19,z1,z2,z450,z4,z5])],[(0,[z1,z2,z3,z4,z1015,z6]),(0,[z1,z88,z395,z4,z5,z6]),(0,[z1,z2,z3,z1016,z4,z5]),(0,[z388,z1,z2,z3,z12,z5]),(1,[z1,z2,z951,z5,z6]),(0,[z1,z2,z152,z951,z5,z6])]],
   [[(0,[z1,z2,z180,z4,z5,z6]),(0,[z1,z2,z1017,z4,z5,z6]),(0,[z1,z2,z1018,z3,z4,z5]),(0,[z1,z2,z24,z4,z183,z5]),(0,[z1,z401,z151,z4,z5,z6])],[(0,[z157,z2,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z778,z6])],[(0,[z1,z2,z3,z4,z5,z1019]),(0,[z1,z1020,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1021,z6]),(0,[z19,z2,z3,z4,z5,z137]),(0,[z1,z2,z3,z274,z5,z137]),(0,[z1,z2,z48,z4,z5,z123]),(0,[z1,z2,z3,z1022,z5,z6]),(0,[z1,z2,z4,z162,z800,z6])],[(0,[z64,z1,z68,z3,z12,z5]),(0,[z1,z2,z3,z4,z5,z1023]),(0,[z1,z2,z3,z5,z1024,z6]),(0,[z1,z2,z4,z5,z165,z400]),(0,[z1,z7,z3,z4,z49,z6]),(0,[z1,z7,z24,z3,z4,z49]),(0,[z1,z3,z55,z109,z79,z6])],[(0,[z1,z2,z3,z4,z5,z1025]),(0,[z1,z300,z364,z4,z5,z6]),(0,[z1,z2,z1026,z3,z4,z5]),(1,[z1,z119,z3,z12,z5])],[(0,[z1,z2,z3,z1027,z5,z6]),(0,[z1,z2,z3,z5,z1028,z6]),(0,[z1,z2,z3,z4,z5,z453]),(0,[z1,z2,z1029,z4,z5,z6]),(0,[z1,z2,z3,z55,z109,z6])],[(0,[z1,z2,z4,z800,z5,z6])],[(0,[z1,z2,z3,z12,z141,z5]),(0,[z1,z2,z24,z441,z4,z5]),(0,[z1,z2,z1030,z4,z5,z6])]],
   [[(0,[z1,z2,z1031,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1032]),(0,[z1,z2,z3,z4,z301,z6]),(0,[z1,z2,z1033,z4,z5,z6]),(0,[z1,z2,z142,z4,z5,z6]),(0,[z1,z2,z3,z12,z5,z416]),(0,[z1,z154,z164,z4,z5,z155]),(0,[z1,z2,z3,z1034,z4,z5]),(0,[z1,z2,z24,z32,z4,z5])],[(0,[z1,z2,z4,z5,z1035,z6]),(0,[z1,z2,z24,z3,z287,z5])],[(0,[z1,z2,z3,z879,z122,z5])],[(0,[z1,z2,z1036,z4,z5,z6]),(0,[z202,z807,z3,z4,z5,z6]),(0,[z40,z2,z753,z4,z5,z6]),(0,[z1,z2,z4,z369,z147,z6]),(0,[z1,z2,z24,z3,z12,z5])],[(0,[z1,z2,z3,z12,z14,z5]),(0,[z209,z1,z2,z3,z12,z56]),(0,[z1,z2,z1009,z3,z122,z5]),(0,[z1,z29,z4,z5,z97,z6]),(0,[z1,z2,z265,z3,z4,z5]),(0,[z1,z2,z1037,z4,z5,z6]),(0,[z1,z2,z4,z5,z1038,z6])],[(0,[z661,z2,z60,z4,z5,z6]),(0,[z1,z2,z182,z4,z5,z6]),(0,[z1,z68,z2,z3,z12,z5]),(0,[z1,z2,z3,z4,z5,z1039]),(0,[z1,z2,z3,z4,z5,z1040])],[(0,[z1,z2,z3,z427,z4,z5]),(0,[z1,z257,z3,z4,z5,z86]),(0,[z1,z199,z3,z169,z5,z42]),(0,[z1,z401,z24,z3,z4,z5]),(0,[z1,z11,z3,z654,z4,z5])],[(0,[z1,z2,z3,z1041,z5,z6]),(0,[z1,z3,z1042,z4,z5,z6]),(0,[z1,z2,z3,z1043,z4,z5]),(0,[z1,z154,z3,z287,z5,z155])]],
   [[(0,[z1,z2,z3,z12,z494,z5]),(0,[z1,z2,z3,z4,z5,z1044]),(0,[z1,z1045,z3,z4,z5,z6]),(0,[z1,z2,z3,z1046,z4,z5])],[(0,[z1,z2,z1047,z3,z4,z5]),(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z300,z24,z3,z4,z5]),(0,[z1,z1049,z3,z4,z5,z6]),(1,[z1,z742,z4,z5,z6]),(0,[z1,z68,z24,z3,z70,z5]),(0,[z1,z2,z3,z128,z4,z100]),(0,[z1,z2,z3,z12,z763,z5])],[(0,[z1,z68,z3,z391,z5,z6]),(0,[z1,z2,z1050,z3,z4,z5]),(0,[z1,z119,z24,z3,z4,z5]),(0,[z1,z2,z3,z5,z52,z179])],[(0,[z1,z2,z164,z4,z5,z6]),(0,[z1,z2,z182,z298,z4,z5]),(0,[z1,z2,z24,z3,z527,z5]),(0,[z1,z2,z3,z4,z763,z5])],[(0,[z1,z2,z3,z1051,z5,z6]),(0,[z1,z88,z673,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1052]),(0,[z1,z2,z16,z4,z800,z6]),(0,[z1,z2,z31,z4,z5,z165]),(0,[z1,z1053,z3,z4,z5,z6])],[(0,[z1,z257,z3,z122,z5,z6]),(0,[z1,z2,z4,z5,z1054,z6]),(0,[z1,z401,z3,z4,z5,z6]),(0,[z1,z2,z24,z182,z4,z5]),(0,[z1,z2,z4,z1055,z5,z6])],[(0,[z1,z235,z3,z4,z5,z155]),(0,[z1,z151,z377,z105,z5,z6])],[(0,[z1,z2,z450,z4,z5,z6]),(0,[z26,z2,z3,z427,z56,z5]),(0,[z1,z2,z24,z3,z4,z301]),(0,[z1,z2,z3,z122,z5,z246]),(0,[z1,z2,z3,z5,z1056,z6]),(0,[z1,z119,z3,z12,z5,z6]),(0,[z1,z119,z2,z3,z12,z5]),(0,[z1,z2,z32,z4,z5,z25])]],
   [[(0,[z1,z1057,z3,z4,z5,z6]),(0,[z1,z45,z4,z5,z592,z6]),(0,[z1,z2,z3,z1058,z4,z5]),(0,[z1,z2,z1059,z4,z5,z6]),(0,[z1,z2,z32,z12,z4,z5])],[(0,[z66,z1,z2,z62,z4,z5]),(0,[z1,z119,z3,z4,z5,z6]),(0,[z1,z2,z4,z1060,z5,z6]),(0,[z1,z2,z3,z12,z5,z542])],[(0,[z1,z2,z1061,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1062]),(0,[z1,z2,z3,z287,z5,z6]),(0,[z1,z2,z62,z4,z5,z177])],[(0,[z1,z2,z3,z1063,z4,z5]),(0,[z1,z2,z364,z4,z5,z6]),(0,[z1,z2,z3,z4,z1064,z6]),(0,[z1,z2,z627,z3,z128,z4]),(0,[z1,z2,z3,z1065,z4,z5]),(0,[z1,z861,z3,z12,z4,z5])],[(0,[z19,z2,z4,z5,z41,z137]),(0,[z1,z2,z12,z4,z5,z41]),(0,[z1,z2,z1066,z3,z4,z5]),(0,[z1,z2,z1067,z4,z5,z6]),(0,[z1,z2,z3,z12,z597,z5])],[(0,[z1,z2,z3,z4,z5,z1068]),(0,[z1,z181,z3,z12,z4,z5]),(0,[z1,z24,z3,z111,z4,z5]),(0,[z1,z2,z24,z340,z4,z5]),(0,[z1,z2,z1069,z3,z4,z5]),(0,[z581,z2,z3,z4,z5,z137]),(0,[z1,z2,z3,z4,z5,z1070]),(0,[z1,z2,z3,z12,z293,z5]),(0,[z1,z2,z24,z912,z4,z5])],[(0,[z44,z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z2,z1072,z4,z5,z6]),(0,[z1,z68,z3,z298,z70,z5]),(0,[z1,z2,z24,z48,z4,z5]),(0,[z1,z2,z16,z4,z162,z411]),(0,[z1,z2,z62,z4,z442,z5]),(0,[z1,z2,z3,z4,z6,z801]),(0,[z1,z2,z3,z4,z110,z362]),(0,[z1,z2,z3,z12,z259,z5])],[(0,[z1,z88,z4,z701,z5,z6]),(0,[z1,z47,z368,z4,z8,z6]),(0,[z1,z47,z4,z183,z8,z6]),(0,[z1,z171,z2,z3,z224,z5])]],
   [[(0,[z1,z2,z1073,z3,z4,z5]),(0,[z1,z2,z1074,z3,z4,z5])],[(0,[z1,z257,z160,z4,z5,z6]),(0,[z1,z2,z4,z1075,z5,z6]),(0,[z1,z2,z647,z4,z147,z6]),(0,[z1,z2,z1076,z4,z5,z6]),(0,[z1,z3,z1077,z4,z5,z6]),(0,[z1,z81,z2,z3,z12,z5]),(0,[z1,z2,z3,z55,z109,z179])],[(0,[z64,z807,z3,z4,z5,z6]),(0,[z1,z2,z192,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1078]),(0,[z1,z2,z1079,z3,z4,z5]),(0,[z1,z2,z4,z5,z1080,z6]),(0,[z1,z2,z1081,z4,z5,z6])],[(0,[z1,z2,z3,z1082,z5,z6]),(0,[z34,z2,z3,z429,z5,z46]),(0,[z1,z2,z23,z12,z109,z5]),(0,[z1,z345,z2,z4,z442,z5])],[(0,[z1,z2,z3,z77,z5,z170]),(0,[z1,z2,z3,z1083,z5,z6]),(0,[z1,z2,z3,z109,z507,z6]),(0,[z1,z2,z750,z12,z4,z5])],[(0,[z1,z2,z151,z697,z5,z6]),(0,[z1,z2,z742,z4,z5,z6]),(0,[z1,z2,z4,z1084,z5,z6]),(0,[z1,z29,z2,z51,z4,z5]),(0,[z1,z2,z3,z4,z5,z1085])],[(0,[z139,z2,z3,z820,z5,z6]),(0,[z1,z45,z48,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1086]),(0,[z1,z2,z3,z4,z5,z1087]),(0,[z1,z2,z24,z1088,z4,z5]),(0,[z566,z1,z2,z269,z4,z5])],[(0,[z1,z2,z192,z16,z4,z5]),(0,[z1,z2,z1089,z3,z4,z5]),(0,[z1,z2,z3,z12,z560,z5]),(0,[z1,z2,z55,z109,z113,z6]),(0,[z103,z2,z3,z493,z4,z5])]],
   [[(0,[z1,z2,z1090,z4,z5,z6]),(0,[z1,z2,z3,z1091,z4,z5]),(0,[z1,z2,z3,z12,z374,z5]),(0,[z1,z682,z2,z3,z12,z5]),(1,[z1,z2,z3,z829,z5])],[(0,[z1,z3,z4,z1092,z5,z6]),(0,[z1,z401,z4,z162,z5,z6])],[(0,[z214,z1,z2,z3,z12,z5]),(0,[z1,z2,z1093,z4,z5,z6])],[(0,[z1,z2,z62,z4,z5,z676]),(0,[z1,z2,z3,z1094,z5,z6]),(0,[z34,z1,z2,z450,z4,z5]),(0,[z1,z2,z3,z829,z4,z5]),(0,[z1,z2,z3,z1095,z4,z5]),(0,[z1,z2,z948,z4,z5,z6])],[(0,[z1,z2,z3,z55,z672,z6]),(0,[z1,z2,z3,z122,z5,z86]),(0,[z1,z88,z239,z4,z5,z6]),(0,[z1,z154,z3,z4,z5,z907]),(0,[z1,z2,z463,z3,z12,z5])],[(0,[z1,z2,z3,z4,z5,z1096]),(0,[z1,z2,z3,z1097,z5,z6]),(0,[z1,z2,z1098,z3,z4,z5]),(0,[z1,z2,z3,z274,z5,z6])],[(0,[z1,z2,z3,z4,z866,z25])],[(0,[z1,z2,z3,z4,z5,z1099]),(0,[z202,z1,z68,z3,z12,z5]),(0,[z1,z181,z130,z4,z5,z6]),(0,[z26,z2,z3,z820,z5,z6]),(0,[z1,z2,z309,z4,z301,z6]),(0,[z1,z1100,z3,z4,z5,z6]),(0,[z1,z68,z250,z3,z12,z5]),(0,[z1,z1101,z3,z4,z5,z6]),(0,[z1,z2,z32,z128,z4,z5])]],
   [[(0,[z2,z753,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1102]),(0,[z1,z2,z1103,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1104]),(0,[z1,z2,z917,z12,z4,z5])],[(0,[z1,z2,z3,z4,z1105,z6]),(0,[z1,z1106,z2,z3,z5,z6]),(0,[z1,z2,z3,z12,z55,z109])],[(0,[z1,z1107,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1108,z5,z6]),(0,[z1,z3,z111,z4,z301,z6]),(0,[z2,z3,z12,z493,z77,z5]),(0,[z1,z2,z1109,z3,z4,z5]),(0,[z1,z2,z1110,z3,z4,z5]),(0,[z1,z2,z4,z5,z1111,z6]),(0,[z1,z2,z3,z1112,z5,z6]),(0,[z1,z2,z16,z51,z4,z162]),(0,[z1,z2,z3,z109,z5,z402]),(0,[z1,z2,z380,z3,z12,z5])],[(0,[z352,z2,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1113]),(0,[z1,z68,z7,z3,z12,z5]),(0,[z1,z2,z3,z287,z5,z42]),(0,[z1,z2,z48,z4,z5,z53]),(1,[z1,z2,z3,z4,z866])],[(0,[z202,z44,z24,z3,z4,z5]),(0,[z1,z2,z309,z427,z4,z5]),(0,[z1,z2,z3,z1114,z4,z5]),(0,[z1,z2,z336,z4,z5,z6]),(0,[z1,z119,z3,z4,z5,z179])],[(0,[z1,z2,z3,z4,z5,z1115]),(0,[z1,z2,z1116,z4,z5,z6]),(0,[z1,z2,z1117,z4,z5,z6]),(0,[z1,z1118,z3,z4,z5,z6]),(0,[z1,z2,z3,z55,z406,z6]),(0,[z1,z2,z24,z3,z543,z5]),(0,[z1,z3,z4,z5,z79,z6]),(0,[z1,z2,z24,z3,z376,z5]),(0,[z1,z330,z151,z105,z5,z6]),(0,[z1,z2,z3,z12,z5,z518])],[(0,[z1,z300,z3,z12,z56,z5]),(0,[z1,z309,z111,z4,z5,z6]),(0,[z1,z1119,z3,z4,z5,z6]),(0,[z1,z3,z1120,z4,z5,z6])]],
   [[(0,[z1,z2,z160,z4,z5,z86]),(0,[z82,z1,z2,z3,z122,z6]),(0,[z1,z2,z1121,z4,z5,z6]),(0,[z1,z2,z24,z3,z429,z5]),(0,[z1,z2,z3,z763,z5,z76])],[(0,[z1,z2,z4,z5,z1122,z6]),(0,[z1,z2,z708,z3,z445,z5]),(0,[z85,z2,z3,z4,z1123,z6]),(0,[z1,z670,z2,z3,z12,z5]),(0,[z1,z47,z24,z3,z4,z8]),(0,[z1,z2,z3,z4,z5,z1124]),(0,[z1,z2,z24,z23,z4,z5])],[(0,[z1,z117,z2,z3,z12,z5]),(0,[z1,z1125,z3,z4,z5,z6]),(0,[z26,z300,z3,z56,z5,z6]),(0,[z1,z3,z12,z111,z4,z5]),(0,[z1,z2,z364,z12,z56,z5]),(0,[z13,z2,z3,z4,z5,z137]),(0,[z1,z2,z3,z4,z5,z1126]),(0,[z1,z1127,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z274,z5]),(0,[z1,z2,z24,z3,z5,z52])],[(0,[z1,z2,z3,z1128,z4,z5]),(0,[z1,z2,z3,z1129,z4,z5]),(0,[z1,z2,z1130,z4,z5,z6]),(0,[z1,z88,z248,z4,z5,z6]),(0,[z1,z68,z142,z70,z5,z6])],[(0,[z202,z44,z3,z4,z5,z6]),(0,[z1,z257,z3,z4,z5,z246]),(0,[z390,z2,z3,z4,z5,z46]),(0,[z1,z2,z24,z3,z488,z5])],[(0,[z807,z98,z3,z4,z5,z6]),(0,[z1,z47,z3,z4,z712,z6])],[(0,[z1,z2,z1131,z4,z5,z6]),(0,[z40,z2,z60,z12,z4,z5]),(0,[z562,z2,z60,z4,z5,z6]),(0,[z1,z2,z3,z12,z77,z5])],[(0,[z1,z1132,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1133]),(0,[z1,z2,z3,z1134,z4,z5]),(0,[z1,z2,z24,z3,z5,z37])]],
   [[(0,[z1,z2,z1135,z4,z5,z6]),(0,[z59,z2,z17,z4,z5,z6]),(0,[z1,z2,z3,z12,z351,z5]),(0,[z1,z2,z24,z3,z689,z5]),(0,[z1,z88,z48,z4,z5,z6]),(0,[z1,z2,z3,z5,z1136,z6]),(0,[z1,z2,z3,z4,z5,z295]),(0,[z1,z68,z182,z70,z5,z6]),(0,[z1,z2,z3,z1137,z4,z5]),(0,[z1,z2,z3,z4,z5,z1138])],[(0,[z1,z2,z1139,z3,z4,z6]),(0,[z1,z2,z3,z1140,z4,z5]),(0,[z1,z1141,z3,z4,z5,z6]),(0,[z209,z1,z2,z3,z6,z78]),(0,[z1,z2,z3,z4,z5,z1142]),(0,[z1,z2,z164,z24,z4,z5]),(0,[z1,z2,z3,z4,z5,z411]),(0,[z1,z2,z857,z4,z5,z6]),(0,[z1,z2,z32,z33,z128,z4])],[(0,[z1,z257,z3,z12,z4,z5]),(0,[z1,z88,z24,z239,z4,z5]),(0,[z1,z2,z3,z4,z5,z1143]),(0,[z1,z401,z30,z4,z147,z6]),(0,[z1,z2,z33,z3,z274,z5])],[(0,[z144,z2,z3,z4,z39,z6]),(0,[z1,z199,z2,z3,z12,z5]),(0,[z260,z2,z380,z3,z4,z5])],[(0,[z276,z44,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z445,z5]),(0,[z2,z3,z4,z5,z1123,z6]),(0,[z1,z2,z1144,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1145]),(0,[z1,z119,z4,z5,z113,z6])],[(0,[z1,z2,z450,z24,z4,z5]),(0,[z1,z2,z23,z4,z5,z6]),(0,[z1,z2,z339,z3,z4,z517])],[(0,[z1,z2,z1146,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1147]),(0,[z1,z2,z3,z1148,z5,z6]),(0,[z1,z2,z3,z4,z5,z1149]),(0,[z1,z2,z3,z4,z5,z170]),(0,[z1,z2,z164,z224,z5,z6])],[(0,[z1,z1150,z2,z3,z4,z6]),(0,[z40,z414,z60,z4,z5,z6]),(0,[z1,z2,z3,z1151,z4,z5]),(0,[z1,z29,z45,z12,z4,z5]),(0,[z1,z7,z3,z4,z141,z6]),(0,[z1,z2,z1152,z4,z5,z6]),(0,[z1,z2,z3,z1153,z5,z6]),(0,[z1,z2,z151,z951,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1154]),(0,[z1,z1155,z3,z4,z5,z6]),(0,[z1,z2,z309,z12,z4,z5]),(0,[z1,z2,z3,z1156,z5,z6]),(0,[z1,z2,z1157,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1158])],[(0,[z1,z2,z1159,z4,z5,z6]),(0,[z1,z2,z4,z5,z41,z6]),(0,[z1,z2,z3,z56,z5,z402]),(0,[z209,z1,z2,z3,z69,z6]),(0,[z1,z1160,z3,z4,z5,z6]),(0,[z1,z29,z742,z4,z5,z6]),(0,[z1,z2,z1161,z4,z5,z6]),(0,[z1,z2,z24,z3,z316,z5])],[(0,[z1,z2,z252,z12,z4,z5]),(0,[z1,z68,z3,z529,z5,z6]),(0,[z1,z2,z3,z51,z4,z5]),(0,[z1,z1162,z3,z4,z5,z6]),(0,[z1,z2,z200,z347,z4,z5])],[(0,[z209,z1,z2,z18,z3,z4]),(0,[z1,z2,z1163,z4,z5,z6]),(0,[z256,z2,z3,z77,z5,z6]),(0,[z1,z2,z3,z1164,z5,z6]),(0,[z1,z2,z130,z447,z5,z6]),(0,[z1,z68,z2,z3,z298,z5])],[(0,[z1,z2,z24,z309,z4,z5]),(0,[z1,z2,z3,z1165,z4,z5]),(0,[z1,z2,z3,z274,z5,z155]),(0,[z1,z2,z3,z4,z5,z1166]),(0,[z1,z2,z31,z375,z4,z5]),(0,[z1,z2,z3,z535,z55,z109])],[(0,[z64,z98,z3,z12,z4,z5]),(0,[z209,z1,z2,z3,z12,z4]),(0,[z1,z88,z648,z4,z5,z6]),(0,[z1,z3,z4,z712,z5,z6]),(0,[z1,z2,z3,z1167,z5,z6])],[(0,[z1,z2,z3,z1168,z5,z6]),(0,[z1,z401,z17,z4,z5,z6]),(0,[z1,z2,z1088,z4,z5,z6]),(0,[z1,z3,z4,z5,z1169,z6])],[(0,[z1,z3,z4,z5,z6,z1170]),(0,[z1,z2,z16,z4,z162,z6]),(0,[z1,z2,z3,z109,z5,z953]),(0,[z1,z2,z3,z4,z866,z5])]],
   [[(0,[z1,z446,z45,z4,z5,z6]),(0,[z1,z98,z441,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1171]),(0,[z1,z3,z169,z439,z5,z6]),(0,[z1,z2,z4,z5,z1172,z6]),(0,[z1,z2,z1173,z4,z5,z6]),(0,[z1,z1174,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z165,z732]),(0,[z1,z2,z3,z12,z109,z5])],[(0,[z26,z2,z3,z56,z5,z6])],[(0,[z1,z2,z3,z1175,z5,z6]),(1,[z209,z1,z2,z3,z12]),(0,[z1,z2,z1176,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1177]),(0,[z1,z2,z16,z4,z484,z6]),(0,[z1,z2,z24,z3,z354,z5]),(0,[z1,z2,z3,z5,z6,z801]),(0,[z1,z3,z4,z5,z79,z179])],[(0,[z1,z2,z1178,z3,z4,z5]),(0,[z1,z414,z3,z12,z4,z5]),(0,[z85,z2,z3,z12,z4,z189]),(0,[z1,z2,z3,z224,z5,z25])],[(0,[z1,z2,z3,z1179,z5,z6]),(0,[z1,z3,z427,z111,z4,z5]),(0,[z1,z68,z3,z771,z5,z6]),(0,[z82,z1,z2,z3,z12,z5])],[(0,[z1,z2,z3,z1180,z4,z5]),(0,[z2,z3,z4,z1123,z189,z6]),(0,[z1,z2,z1181,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1182]),(0,[z1,z2,z1183,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z907]),(0,[z1,z2,z30,z4,z800,z6])],[(0,[z1,z2,z3,z4,z1184,z6]),(0,[z209,z1,z2,z309,z4,z6]),(0,[z1,z2,z3,z4,z1123,z6]),(0,[z1,z2,z3,z1185,z5,z6]),(0,[z1,z2,z24,z4,z5,z41]),(0,[z1,z2,z3,z4,z5,z1186]),(0,[z2,z3,z4,z5,z6,z1187])]],
   [[(0,[z1,z2,z18,z3,z12,z5]),(0,[z1,z2,z1188,z3,z4,z5]),(0,[z1,z2,z3,z1189,z5,z6])],[(0,[z1,z1190,z3,z4,z5,z6]),(0,[z1,z3,z4,z1191,z5,z6]),(0,[z1,z300,z3,z12,z5,z6]),(0,[z1,z300,z2,z3,z12,z5]),(0,[z209,z1,z2,z3,z12,z6]),(0,[z1,z2,z24,z30,z4,z147])],[(0,[z1,z2,z3,z4,z5,z1192]),(0,[z1,z2,z4,z5,z1193,z6]),(0,[z1,z2,z3,z1194,z5,z6]),(0,[z1,z401,z45,z4,z5,z6])],[(0,[z1,z300,z3,z4,z5,z6]),(0,[z59,z2,z337,z17,z4,z5]),(0,[z1,z172,z2,z3,z12,z5]),(0,[z1,z2,z151,z485,z105,z5]),(0,[z1,z2,z3,z4,z5,z1195]),(0,[z1,z2,z3,z1196,z4,z5]),(0,[z1,z2,z24,z3,z763,z5])],[(0,[z1,z2,z1197,z4,z5,z6]),(0,[z1,z2,z1198,z3,z4,z5]),(0,[z1,z154,z4,z5,z156,z155]),(0,[z1,z2,z3,z951,z5,z6]),(0,[z1,z3,z485,z4,z377,z5]),(0,[z1,z2,z4,z5,z6,z732])],[(0,[z1,z2,z4,z5,z1199,z6]),(0,[z1,z2,z3,z55,z6,z801])],[(0,[z1,z2,z1200,z4,z5,z6]),(0,[z1,z7,z3,z4,z546,z6]),(0,[z1,z2,z3,z12,z5,z693]),(0,[z1,z2,z368,z4,z5,z6]),(0,[z1,z2,z4,z183,z5,z6]),(0,[z1,z89,z2,z3,z12,z5])],[(0,[z1,z2,z3,z4,z5,z1201]),(0,[z1,z2,z1202,z3,z4,z5]),(0,[z1,z2,z924,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 518) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1043).take 205) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1248)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 518, 205] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 99).take 98).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 197).take 59).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [99, 98, 59] = true :=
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

end PEqualNP.Outside.L_meta_88157

theorem PEqualNP.Outside.L_meta_88157 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3936411808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3936411808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88157.solve