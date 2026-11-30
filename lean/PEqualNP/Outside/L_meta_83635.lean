import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83635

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
  Nat.testBit (3941132288 * 2 ^ 32 + 3939035136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x001c3b86c4f0e1b4#64 ++ 0x1001c3b86c4f0e1b#64 ++ 0xbcfc7f8fcff1e3fe#64 ++ 0xdbcfc7f8fcff1e3f#64 : BitVec 256),
   (0x854585b152176c52#64 ++ 0x0854585b152176c5#64 ++ 0xdf4787f1f23ffc77#64 ++ 0x7df4787f1f23ffc7#64 : BitVec 256),
   (0x4286d8da2c3a3681#64 ++ 0x04286d8da2c3a368#64 ++ 0xef87f8fe3c3e3f8b#64 ++ 0xaef87f8fe3c3e3f8#64 : BitVec 256),
   (0x2be8006dbb401b60#64 ++ 0x82be8006dbb401b6#64 ++ 0xfff800ffffc03fff#64 ++ 0xcfff800ffffc03ff#64 : BitVec 256),
   (0x1ff36e003fad8000#64 ++ 0x41ff36e003fad800#64 ++ 0x0fffff003fffc003#64 ++ 0xf0fffff003fffc00#64 : BitVec 256),
   (0xfbfff7ffc0000000#64 ++ 0x3fbfff7ffc000000#64 ++ 0x0bffffffc000000c#64 ++ 0x00bffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00183a0684e081a4 0x100183a0684e081a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z2 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z3 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z4 : W := mkw 0x8541843112070c42 0x08541843112070c4 0x43038070300e1c01 0x243038070300e1c0

def z5 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z6 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z7 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z8 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z9 : W := mkw 0x3ffb6e6dbfed9b60 0xc3ffb6e6dbfed9b6 0xffffffffffffffff 0xffffffffffffffff

def z10 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x0bffff0000000000 0x00bffff000000000

def z11 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z12 : W := mkw 0x00000000280a1601 0x000000000280a160 0x40000000300e1c01 0x240000000300e1c0

def z13 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0xe40000003c3e3f83 0xae40000003c3e3f8

def z14 : W := mkw 0x0be000003b000000 0x00be000003b00000 0x0ff800003fc00003 0xc0ff800003fc0000

def z15 : W := mkw 0xfffff7ffd2176c52 0x3fffff7ffd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z16 : W := mkw 0xd017f79240000000 0x3d017f7924000000 0x0007ff0000000000 0x00007ff000000000

def z17 : W := mkw 0xfbffffffec3a3681 0x3fbffffffec3a368 0xeffffffffc3e3f8f 0xaeffffffffc3e3f8

def z18 : W := mkw 0xfffffffffe3f7ed3 0x3fffffffffe3f7ed 0xfffffffffe3fffff 0xffffffffffe3ffff

def z19 : W := mkw 0x1bf36e002da88000 0x41bf36e002da8800 0x0bffff000dc00000 0x80bffff000dc0000

def z20 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z21 : W := mkw 0x1fe34c003fad8000 0x41fe34c003fad800 0x070380003fffc003 0xf070380003fffc00

def z22 : W := mkw 0xc547ddb3563f6cd3 0x0c547ddb3563f6cd 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z23 : W := mkw 0xc3c7d5fb40000000 0x0c3c7d5fb4000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z24 : W := mkw 0x14136e0004ad8000 0x414136e0004ad800 0x0007ff00003fc000 0x30007ff00003fc00

def z25 : W := mkw 0x0541042112050840 0x0054104211205084 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z26 : W := mkw 0x1d71260013858000 0x41d7126001385800 0x0078070003c1c000 0x50078070003c1c00

def z27 : W := mkw 0x7aba7a4eada88000 0x77aba7a4eada8800 0x00b8780e0dc00008 0x800b8780e0dc0000

def z28 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0x10478701c23fc074 0x710478701c23fc07

def z29 : W := mkw 0x00142b8044b0e010 0x000142b8044b0e01 0x9cfc7f81cff1e076 0xd9cfc7f81cff1e07

def z30 : W := mkw 0xc7c7d5fb52176c52 0x0c7c7d5fb52176c5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z31 : W := mkw 0x1fff7f86fffde1b4 0x51fff7f86fffde1b 0xbfffff8fffffe3ff 0xfbfffff8fffffe3f

def z32 : W := mkw 0x2aa8004ca9401320 0x82aa8004ca940132 0xbcf8008fcfc023fe 0xcbcf8008fcfc023f

def z33 : W := mkw 0xfffff7ffd2070c42 0x3fffff7ffd2070c4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z34 : W := mkw 0x00143a8204b0a080 0x000143a8204b0a08 0xacfc7f8e0ff1e38a 0xdacfc7f8e0ff1e38

def z35 : W := mkw 0x00102a0004a08000 0x000102a0004a0800 0x0cfc7f000ff1c002 0xd0cfc7f000ff1c00

def z36 : W := mkw 0xfbfff7fffb401b60 0xbfbfff7fffb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z37 : W := mkw 0x00081006804001a4 0x100081006804001a 0x2000000e00000388 0x02000000e0000038

def z38 : W := mkw 0x0541040012050000 0x0054104001205000 0x03038000300e0001 0x203038000300e000

def z39 : W := mkw 0x0545849012172400 0x0054584901217240 0xcf4787f0323ffc03 0x7cf4787f0323ffc0

def z40 : W := mkw 0x028008482c3a3681 0x0028008482c3a368 0xef8000fe3c3e3f8b 0xaef8000fe3c3e3f8

def z41 : W := mkw 0x7abef2de80000000 0x37abef2de8000000 0x0bbff8fe00000008 0x00bbff8fe0000000

def z42 : W := mkw 0x85459db356376cd2 0x085459db356376cd 0xffc7fffffe3fffff 0xfffc7fffffe3ffff

def z43 : W := mkw 0x2bfc33effb401b60 0x92bfc33effb401b6 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z44 : W := mkw 0x2008006d80401b60 0x82008006d80401b6 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z45 : W := mkw 0x2be8086dbf7a3fe1 0x82be8086dbf7a3fe 0xfff800fffffe3fff 0xefff800fffffe3ff

def z46 : W := mkw 0x1fe344003b0d0000 0x41fe344003b0d000 0x03038000300e0001 0x203038000300e000

def z47 : W := mkw 0x3feb446dbb4d1b60 0xc3feb446dbb4d1b6 0xfffb80ffffce3fff 0xefffb80ffffce3ff

def z48 : W := mkw 0x2be8086dbff0fbf4 0x82be8086dbff0fbf 0xfff800fffff1ffff 0xdfff800fffff1fff

def z49 : W := mkw 0x1ab2620000000000 0x01ab262000000000 0x00b8780000000000 0x000b878000000000

def z50 : W := mkw 0x1ab26a002da88000 0x41ab26a002da8800 0x00b878000dc00000 0x800b878000dc0000

def z51 : W := mkw 0x0280004828001200 0x0028000482800120 0xef8000fe3c003f8b 0x8ef8000fe3c003f8

def z52 : W := mkw 0x1d736e0017ad8000 0x41d736e0017ad800 0x007fff0003ffc000 0x7007fff0003ffc00

def z53 : W := mkw 0x2aa8004ca9401320 0x82aa8004ca940132 0x20b8000e0dc00388 0x820b8000e0dc0038

def z54 : W := mkw 0xfbfff7ffe9401320 0xbfbfff7ffe940132 0x2bffffffcdc0038c 0x82bffffffcdc0038

def z55 : W := mkw 0x00143b8244f0e1b4 0x100143b8244f0e1b 0xb4047f000ff1e3f2 0xdb4047f000ff1e3f

def z56 : W := mkw 0x00000800043a2481 0x000000800043a248 0x00000000003e0000 0x200000000003e000

def z57 : W := mkw 0x9d7127215385c852 0x49d7127215385c85 0x10780701c3c1c074 0x510780701c3c1c07

def z58 : W := mkw 0x0000000029401320 0x8000000002940132 0x200000000dc00380 0x8200000000dc0038

def z59 : W := mkw 0x429efbdeecfaf7b5 0x1429efbdeecfaf7b 0xffffffffffffffff 0xffffffffffffffff

def z60 : W := mkw 0x7aba724e80000000 0x37aba724e8000000 0x00b8780e00000008 0x000b8780e0000000

def z61 : W := mkw 0x6beed8ffbf7a3fe1 0x86beed8ffbf7a3fe 0xfffff8fffffe3fff 0xefffff8fffffe3ff

def z62 : W := mkw 0x0004809000000000 0x0000480900000000 0x0b0780f000000000 0x00b0780f00000000

def z63 : W := mkw 0xd417f79240176412 0x3d417f7924017641 0x0007ff00003fc000 0x30007ff00003fc00

def z64 : W := mkw 0x0140002112000840 0x0014000211200084 0xdf4000f1f2003c77 0x4df4000f1f2003c7

def z65 : W := mkw 0x400490da00123681 0x0400490da0012368 0xe00000fe00003f88 0x0e00000fe00003f8

def z66 : W := mkw 0x800481b140126c52 0x0800481b140126c5 0xd00000f1c0003c74 0x0d00000f1c0003c7

def z67 : W := mkw 0xafe9056dfb455b72 0x8afe9056dfb455b7 0xfff807ffffc1ffff 0xdfff807ffffc1fff

def z68 : W := mkw 0x428ed9deec7a77b5 0x1428ed9deec7a77b 0xff87f8fffc3e3fff 0xaff87f8fffc3e3ff

def z69 : W := mkw 0x000c1186c05061b4 0x1000c1186c05061b 0xb000008fc00023fc 0x0b000008fc00023f

def z70 : W := mkw 0x05512e0016a58000 0x005512e0016a5800 0x0fffff003fffc003 0xf0fffff003fffc00

def z71 : W := mkw 0x8405859040176412 0x0840585904017641 0x00078700003fc000 0x300078700003fc00

def z72 : W := mkw 0xfbffffffc4f0e1b4 0x3fbffffffc4f0e1b 0xbfffffffcff1e3fe 0xdbfffffffcff1e3f

def z73 : W := mkw 0x4286d0da00123681 0x04286d0da0012368 0xeb87f8fe00003f88 0x0eb87f8fe00003f8

def z74 : W := mkw 0x4286d0da281a3681 0x04286d0da281a368 0xe30380fe300e3f89 0x2e30380fe300e3f8

def z75 : W := mkw 0x2bfc3beffff0fbf4 0x92bfc3beffff0fbf 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z76 : W := mkw 0xc286d9fb6c3a7ed3 0x0c286d9fb6c3a7ed 0xff87f8fffc3e3fff 0xaff87f8fffc3e3ff

def z77 : W := mkw 0x4006d892043a2481 0x04006d892043a248 0x0007f800003e0000 0x20007f800003e000

def z78 : W := mkw 0xfbfff7ffd2000840 0x3fbfff7ffd200084 0xdffffffff2003c7f 0x4dffffffff2003c7

def z79 : W := mkw 0x8541052152054852 0x0854105215205485 0x10400701c201c074 0x510400701c201c07

def z80 : W := mkw 0x4282584a2c281281 0x04282584a2c28128 0x2080780e0c000388 0x82080780e0c00038

def z81 : W := mkw 0x8541843112070c42 0x08541843112070c4 0x4f478770323fdc03 0x74f478770323fdc0

def z82 : W := mkw 0x00182304c0c0c134 0x100182304c0c0c13 0x10780701c3c1c074 0x510780701c3c1c07

def z83 : W := mkw 0xafed85fdfb577f72 0x8afed85fdfb577f7 0xffff87ffffffffff 0xfffff87fffffffff

def z84 : W := mkw 0xfbfff7ffc05061b4 0x3fbfff7ffc05061b 0xbbffffffc00023fc 0x0bbffffffc00023f

def z85 : W := mkw 0xfbffffffc4302080 0x3fbffffffc430208 0xafffffffcc30238e 0x8afffffffcc30238

def z86 : W := mkw 0x10126a0004a88000 0x410126a0004a8800 0x0000780000000000 0x0000078000000000

def z87 : W := mkw 0x2fe9046dbb451b60 0x82fe9046dbb451b6 0xffff87ffffffffff 0xfffff87fffffffff

def z88 : W := mkw 0x6beed0ffbb401b60 0x86beed0ffbb401b6 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z89 : W := mkw 0x0288004ca8401320 0x00288004ca840132 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z90 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x040000003fffc003 0xf040000003fffc00

def z91 : W := mkw 0xe00c91ffc0000000 0x3e00c91ffc000000 0x000000ffc000000c 0x0000000ffc000000

def z92 : W := mkw 0x2be8006d80000000 0x02be8006d8000000 0x0bf800ffc000000c 0x00bf800ffc000000

def z93 : W := mkw 0x85592725d2c5c976 0x185592725d2c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z94 : W := mkw 0x2fe8086dbfed9b60 0xc2fe8086dbfed9b6 0xfff800ffffffffff 0xffff800fffffffff

def z95 : W := mkw 0x4286d8da3f7a3fe1 0x84286d8da3f7a3fe 0xff87f8fe3ffe3ffb 0xeff87f8fe3ffe3ff

def z96 : W := mkw 0xd01fff96c4f0e1b4 0x3d01fff96c4f0e1b 0xbcffff8fcff1e3fe 0xdbcffff8fcff1e3f

def z97 : W := mkw 0x000c1186c0000000 0x1000c1186c000000 0x0000008fc000000c 0x00000008fc000000

def z98 : W := mkw 0x0000080004e081a4 0x00000080004e081a 0x200000000dc00380 0x8200000000dc0038

def z99 : W := mkw 0x07c34c003e2d0000 0x007c34c003e2d000 0x0fc7ff003e3fc003 0xf0fc7ff003e3fc00

def z100 : W := mkw 0x1aa2400029080000 0x41aa240002908000 0x0000000000000000 0x0000000000000000

def z101 : W := mkw 0x14136e003fad8000 0x414136e003fad800 0x0407ff003fffc003 0xf0407ff003fffc00

def z102 : W := mkw 0x85458db17e3f7ed3 0x085458db17e3f7ed 0xff4787f1fe3ffff7 0xfff4787f1fe3ffff

def z103 : W := mkw 0x0010220000000000 0x0001022000000000 0x08fc7f0000000000 0x008fc7f000000000

def z104 : W := mkw 0x02926a002ca88000 0x002926a002ca8800 0x0fffff003fffc003 0xf0fffff003fffc00

def z105 : W := mkw 0x4282c058280a1601 0x04282c058280a160 0x43038070300e1c01 0x243038070300e1c0

def z106 : W := mkw 0x8405859040176412 0x0840585904017641 0xcf0787f0303ffc03 0x3cf0787f0303ffc0

def z107 : W := mkw 0x2bec01edfb507b70 0x82bec01edfb507b7 0xfffc07fffff1ffff 0xdfffc07fffff1fff

def z108 : W := mkw 0x00182304c0000000 0x100182304c000000 0x00780701c0000004 0x000780701c000000

def z109 : W := mkw 0x7bfb764e80000000 0x37bfb764e8000000 0x0bffff0e00000008 0x00bffff0e0000000

def z110 : W := mkw 0x014480b112122c40 0x0014480b112122c4 0xdf4780f1f23e3c77 0x6df4780f1f23e3c7

def z111 : W := mkw 0x5ff7feda3fad8000 0x45ff7feda3fad800 0x0ffffffe3fffc00b 0xf0ffffffe3fffc00

def z112 : W := mkw 0xfffff7fffb0d0000 0x7fffff7fffb0d000 0x0bfffffff00e000d 0x20bfffffff00e000

def z113 : W := mkw 0x0004188204302080 0x0000418820430208 0xac84788e0c30238a 0x8ac84788e0c30238

def z114 : W := mkw 0x1bff7786c0000000 0x11bff7786c000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z115 : W := mkw 0xd003c41000000000 0x2d003c4100000000 0x0003800000000000 0x0000380000000000

def z116 : W := mkw 0xfbfff7ffc0126c52 0x3fbfff7ffc0126c5 0xdbffffffc0003c7c 0x0dbffffffc0003c7

def z117 : W := mkw 0x0400000012176c52 0x00400000012176c5 0xd4000000323ffc73 0x7d4000000323ffc7

def z118 : W := mkw 0x0148002592400960 0x0014800259240096 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z119 : W := mkw 0x855dbfb7d6f7edf6 0x1855dbfb7d6f7edf 0xffffffffffffffff 0xffffffffffffffff

def z120 : W := mkw 0x6aaa584ead6813a1 0x86aaa584ead6813a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z121 : W := mkw 0xd557f7b352176c52 0x3d557f7b352176c5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z122 : W := mkw 0x0960000013000000 0x0096000001300000 0x0078000003c00000 0x40078000003c0000

def z123 : W := mkw 0xb9792725c0000000 0x3b9792725c000000 0x00780701c0000004 0x000780701c000000

def z124 : W := mkw 0x0004989204322480 0x0000498920432248 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z125 : W := mkw 0xdbf7f79240000000 0x3dbf7f7924000000 0x0bffff0000000000 0x00bffff000000000

def z126 : W := mkw 0xf97ff7b7c0000000 0x3f97ff7b7c000000 0x007fff01c0000004 0x0007fff01c000000

def z127 : W := mkw 0x8405859040176412 0x0840585904017641 0x9c478781c23fe076 0x79c478781c23fe07

def z128 : W := mkw 0x000000003b401b60 0x8000000003b401b6 0xf40000003fc03ff3 0xcf40000003fc03ff

def z129 : W := mkw 0xffe3c47912070c42 0x2ffe3c47912070c4 0x43038070300e1c01 0x243038070300e1c0

def z130 : W := mkw 0xafed85fdd2176c52 0x0afed85fdd2176c5 0xdfff87fff23ffc7f 0x7dfff87fff23ffc7

def z131 : W := mkw 0x03c000693a001a40 0x003c000693a001a4 0xffc000fffe003fff 0xcffc000fffe003ff

def z132 : W := mkw 0x028248002c280000 0x0028248002c28000 0x0f87f8003c3e0003 0xa0f87f8003c3e000

def z133 : W := mkw 0xc7c7ddfb7e3f7ed3 0x0c7c7ddfb7e3f7ed 0xffc7fffffe3fffff 0xfffc7fffffe3ffff

def z134 : W := mkw 0xc00491fb40127ed3 0x0c00491fb40127ed 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z135 : W := mkw 0x854d85b5d2576d72 0x0854d85b5d2576d7 0xffff87ffffffffff 0xfffff87fffffffff

def z136 : W := mkw 0x4282404828081201 0x0428240482808120 0x0000000000000000 0x0000000000000000

def z137 : W := mkw 0x0004018040106010 0x0000401804010601 0x9c440781c231e076 0x59c440781c231e07

def z138 : W := mkw 0x814585b140000000 0x0814585b14000000 0x0b4787f1c0000004 0x00b4787f1c000000

def z139 : W := mkw 0x0541040012050000 0x0054104001205000 0x0f478700323fc003 0x70f478700323fc00

def z140 : W := mkw 0x9ff7efb17fbfec52 0x49ff7efb17fbfec5 0xdffffff1fffffc77 0xfdffffff1fffffc7

def z141 : W := mkw 0x000008002c281281 0x0000008002c28128 0x200000000c000380 0x8200000000c00038

def z142 : W := mkw 0x00102a0004a08000 0x000102a0004a0800 0x00047f000031c000 0x100047f000031c00

def z143 : W := mkw 0x2be000693b001a40 0x82be000693b001a4 0x4300007030001c01 0x04300007030001c0

def z144 : W := mkw 0x815db7b7c0000000 0x1815db7b7c000000 0x0bffffffc000000c 0x00bffffffc000000

def z145 : W := mkw 0x0000000000c0c134 0x00000000000c0c13 0x1000000003c1c070 0x51000000003c1c07

def z146 : W := mkw 0xf01ff7ffc0000000 0x3f01ff7ffc000000 0x0007ffffc000000c 0x00007ffffc000000

def z147 : W := mkw 0x0004809000122400 0x0000480900012240 0xcf0780f0303e3c03 0x2cf0780f0303e3c0

def z148 : W := mkw 0x4282c05800000000 0x04282c0580000000 0x0303807000000000 0x0030380700000000

def z149 : W := mkw 0x7abe73cec0000000 0x37abe73cec000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z150 : W := mkw 0xfbffffffec280000 0x3fbffffffec28000 0x0ffffffffc3e000f 0xa0ffffffffc3e000

def z151 : W := mkw 0x0540002112176c52 0x00540002112176c5 0xdf4000f1f23ffc77 0x7df4000f1f23ffc7

def z152 : W := mkw 0xe00c91ffc0126c52 0x3e00c91ffc0126c5 0xd00000ffc0003c7c 0x0d00000ffc0003c7

def z153 : W := mkw 0xfffff7ffd3858000 0x7fffff7ffd385800 0x0bffffffc3c1c00c 0x50bffffffc3c1c00

def z154 : W := mkw 0x4006d8922c3a3681 0x04006d8922c3a368 0xe407f8003c3e3f83 0xae407f8003c3e3f8

def z155 : W := mkw 0x1ff36e003fed9b60 0xc1ff36e003fed9b6 0xffffff003ffffff3 0xfffffff003ffffff

def z156 : W := mkw 0x4286d8da043a2481 0x04286d8da043a248 0x0b87f8fe003e0008 0x20b87f8fe003e000

def z157 : W := mkw 0xfffff7ffd2054852 0x3fffff7ffd205485 0x1bffffffc201c07c 0x51bffffffc201c07

def z158 : W := mkw 0x8541052152054852 0x0854105215205485 0x1f478701f23fc077 0x71f478701f23fc07

def z159 : W := mkw 0xfffff7fffb577f72 0xbfffff7fffb577f7 0xffffffffffffffff 0xffffffffffffffff

def z160 : W := mkw 0x001c3386c0c0c134 0x1001c3386c0c0c13 0x18fc7f8fc3c1c07c 0x518fc7f8fc3c1c07

def z161 : W := mkw 0x1ff3660012050000 0x01ff366001205000 0x0fffff00323fc003 0x70fffff00323fc00

def z162 : W := mkw 0xb97d37a7c0000000 0x3b97d37a7c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z163 : W := mkw 0xfbe3c47900000000 0x2fbe3c4790000000 0x0303807000000000 0x0030380700000000

def z164 : W := mkw 0x000c1186c05061b4 0x1000c1186c05061b 0xbc44078fc231e3fe 0x5bc44078fc231e3f

def z165 : W := mkw 0x5bf7feda2c3a3681 0x05bf7feda2c3a368 0xeffffffe3c3e3f8b 0xaeffffffe3c3e3f8

def z166 : W := mkw 0x040000003b0d0000 0x4040000003b0d000 0x00000000300e0001 0x200000000300e000

def z167 : W := mkw 0x4000104a00001281 0x04000104a0000128 0x2000000e00000388 0x02000000e0000038

def z168 : W := mkw 0x6beed0ff80000000 0x06beed0ff8000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z169 : W := mkw 0x00143b8244b0e094 0x100143b8244b0e09 0x00047f000031c000 0x100047f000031c00

def z170 : W := mkw 0xfbfff7ffc0106010 0x3fbfff7ffc010601 0x9fffffffc231e07e 0x59fffffffc231e07

def z171 : W := mkw 0x00182a0484e08120 0x000182a0484e0812 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z172 : W := mkw 0x854585b152070c42 0x0854585b152070c4 0x4b4787f1f00e1c05 0x24b4787f1f00e1c0

def z173 : W := mkw 0x2bea486dbf681b60 0x82bea486dbf681b6 0xfffff8fffffe3fff 0xefffff8fffffe3ff

def z174 : W := mkw 0x028248482c281200 0x0028248482c28120 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z175 : W := mkw 0x5fe3c4583b0f1601 0x45fe3c4583b0f160 0x43038070300e1c01 0x243038070300e1c0

def z176 : W := mkw 0xfbfff7ffd3400960 0xbfbfff7ffd340096 0x1bffffffc3c0007c 0x41bffffffc3c0007

def z177 : W := mkw 0x1ffb6f04ffedc134 0x51ffb6f04ffedc13 0x1fffff01ffffc077 0xf1fffff01ffffc07

def z178 : W := mkw 0x040008003fbfb681 0x4040008003fbfb68 0xe40000003fffff83 0xfe40000003fffff8

def z179 : W := mkw 0x5ff7feda3fbfb681 0x45ff7feda3fbfb68 0xeffffffe3fffff8b 0xfeffffffe3fffff8

def z180 : W := mkw 0x00102a0004f0e1b4 0x000102a0004f0e1b 0xbcfc7f000ff1e3f2 0xdbcfc7f000ff1e3f

def z181 : W := mkw 0x2be000693b001a40 0x82be000693b001a4 0x4ff800703fc01c03 0xc4ff800703fc01c0

def z182 : W := mkw 0x000008002c280000 0x0000008002c28000 0x040000003c3e0003 0xa040000003c3e000

def z183 : W := mkw 0xfbfff7ffc0123681 0x3fbfff7ffc012368 0xebffffffc0003f8c 0x0ebffffffc0003f8

def z184 : W := mkw 0x0000080004a08000 0x00000080004a0800 0x040000000ff1c002 0xd040000000ff1c00

def z185 : W := mkw 0x0014338240000000 0x1001433824000000 0x00047f0000000000 0x000047f000000000

def z186 : W := mkw 0xfbebc47d80000000 0x2fbebc47d8000000 0x0bfb80ffc000000c 0x00bfb80ffc000000

def z187 : W := mkw 0x000008002da88000 0x4000008002da8800 0x000000000dc00000 0x8000000000dc0000

def z188 : W := mkw 0xe28ed9ffec3a3681 0x3e28ed9ffec3a368 0xef87f8fffc3e3f8f 0xaef87f8fffc3e3f8

def z189 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0x20bc7f0e0df1c388 0x920bc7f0e0df1c38

def z190 : W := mkw 0xfbffffffc4a08000 0x3fbffffffc4a0800 0x0fffffffcff1c00e 0xd0fffffffcff1c00

def z191 : W := mkw 0x4296fbda6cbaf695 0x14296fbda6cbaf69 0xef87fffe3c3fff8b 0xbef87fffe3c3fff8

def z192 : W := mkw 0x0bfc3b86fff0e1b4 0x10bfc3b86fff0e1b 0xbffc7f8ffff1e3ff 0xdbffc7f8ffff1e3f

def z193 : W := mkw 0xfabff7dec0000000 0x3fabff7dec000000 0x00bfff0e00000008 0x000bfff0e0000000

def z194 : W := mkw 0xfbfff7ffe8001200 0x3fbfff7ffe800120 0xeffffffffc003f8f 0x8effffffffc003f8

def z195 : W := mkw 0x0bf02a003fa08000 0x00bf02a003fa0800 0x0ffc7f003ff1c003 0xd0ffc7f003ff1c00

def z196 : W := mkw 0x0141040000000000 0x0014104000000000 0x0b47870000000000 0x00b4787000000000

def z197 : W := mkw 0x2abc3bceedf0f3b4 0x92abc3bceedf0f3b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z198 : W := mkw 0xc3c7ddfb6c3a3681 0x0c3c7ddfb6c3a368 0xefc7fffffc3e3f8f 0xaefc7fffffc3e3f8

def z199 : W := mkw 0x5012720200000000 0x3501272020000000 0x0000780000000000 0x0000078000000000

def z200 : W := mkw 0x028248002c280000 0x0028248002c28000 0x008078000c000000 0x8008078000c00000

def z201 : W := mkw 0x7ffb7e4ebfad8000 0x77ffb7e4ebfad800 0x0fffff0e3fffc00b 0xf0fffff0e3fffc00

def z202 : W := mkw 0x014000213b401b60 0x8014000213b401b6 0xff4000f1ffc03ff7 0xcff4000f1ffc03ff

def z203 : W := mkw 0x8405859052176c52 0x08405859052176c5 0xd4078700323ffc73 0x7d4078700323ffc7

def z204 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z205 : W := mkw 0x000008002cfaf7b5 0x0000008002cfaf7b 0xf40000003ffffff3 0xff40000003ffffff

def z206 : W := mkw 0x87c7cdb17e3f6c52 0x087c7cdb17e3f6c5 0xdfc7fff1fe3ffc77 0xfdfc7fff1fe3ffc7

def z207 : W := mkw 0x0008000480000000 0x0000800048000000 0x08f8008fc000000c 0x008f8008fc000000

def z208 : W := mkw 0x6aaed8dead7a37a1 0x86aaed8dead7a37a 0xefbff8fe3dfe3f8b 0xaefbff8fe3dfe3f8

def z209 : W := mkw 0x0000000000000000 0x0000000000000000 0xac80008e0c00238a 0x8ac80008e0c00238

def z210 : W := mkw 0x2bf8236dfbc0db74 0x92bf8236dfbc0db7 0xfff807ffffc1ffff 0xdfff807ffffc1fff

def z211 : W := mkw 0x2aa8004ca9401320 0x82aa8004ca940132 0xefb800fe3dc03f8b 0x8efb800fe3dc03f8

def z212 : W := mkw 0x00080104c0404134 0x100080104c040413 0x10000001c0000074 0x010000001c000007

def z213 : W := mkw 0x0282400000000000 0x0028240000000000 0x0b87f80000000000 0x00b87f8000000000

def z214 : W := mkw 0x0004098044f0e1b4 0x00004098044f0e1b 0xbc440781cff1e3f6 0xdbc440781cff1e3f

def z215 : W := mkw 0x400498da04323681 0x0400498da0432368 0xec8478fe0c303f8a 0x8ec8478fe0c303f8

def z216 : W := mkw 0x0008000480400120 0x0000800048040012 0xbcf8008fcfc023fe 0xcbcf8008fcfc023f

def z217 : W := mkw 0x040008003fed9b60 0xc040008003fed9b6 0xf40000003ffffff3 0xff40000003ffffff

def z218 : W := mkw 0x400490da00000000 0x0400490da0000000 0x000000fe00000008 0x0000000fe0000000

def z219 : W := mkw 0x7bfa726f80000000 0x37bfa726f8000000 0x0bf878ffc000000c 0x00bf878ffc000000

def z220 : W := mkw 0x1ff36e213fad8840 0x41ff36e213fad884 0xdffffff1fffffc77 0xfdffffff1fffffc7

def z221 : W := mkw 0x600c90ff80523fe1 0x8600c90ff80523fe 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z222 : W := mkw 0xfbe3c4793b001a40 0xafbe3c4793b001a4 0x4303807030001c01 0x04303807030001c0

def z223 : W := mkw 0x028418ca2c303280 0x0028418ca2c30328 0xef8478fe3c303f8b 0x8ef8478fe3c303f8

def z224 : W := mkw 0x3bfb666dbb401b60 0x83bfb666dbb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z225 : W := mkw 0x014401a152106850 0x0014401a15210685 0xdf4407f1f231fc77 0x5df4407f1f231fc7

def z226 : W := mkw 0xfbe7d4fb00000000 0x2fbe7d4fb0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z227 : W := mkw 0xfbfff7ffe80a1601 0x3fbfff7ffe80a160 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z228 : W := mkw 0x4006d09200000000 0x04006d0920000000 0x0007f80000000000 0x00007f8000000000

def z229 : W := mkw 0xe00c91ffc0123681 0x3e00c91ffc012368 0xe00000ffc0003f8c 0x0e00000ffc0003f8

def z230 : W := mkw 0x001c3386c05061b4 0x1001c3386c05061b 0xb8fc7f8fc00023fc 0x0b8fc7f8fc00023f

def z231 : W := mkw 0x1d71260013858000 0x41d7126001385800 0x0f7f870033ffc003 0x70f7f870033ffc00

def z232 : W := mkw 0x0280000028000000 0x0028000002800000 0x0f8000003c000003 0x80f8000003c00000

def z233 : W := mkw 0xfbf3e67900000000 0x2fbf3e6790000000 0x0bffff7000000000 0x00bffff700000000

def z234 : W := mkw 0xa00c81fdc0527f72 0x8a00c81fdc0527f7 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z235 : W := mkw 0x1ff3660013858000 0x41ff366001385800 0x0bffff0003c1c000 0x50bffff0003c1c00

def z236 : W := mkw 0x00000000005061b4 0x000000000005061b 0xb0000000000023f0 0x0b0000000000023f

def z237 : W := mkw 0x2968002593400960 0x8296800259340096 0x10780001c3c00074 0x410780001c3c0007

def z238 : W := mkw 0x2be8006d93400960 0x82be8006d9340096 0x1bf800ffc3c0007c 0x41bf800ffc3c0007

def z239 : W := mkw 0x0000000000122400 0x0000000000012240 0xc4000000303e3c03 0x2c4000000303e3c0

def z240 : W := mkw 0x3838220480000000 0x3383822048000000 0x0038000000000000 0x0003800000000000

def z241 : W := mkw 0x041c3b86d6f7edf6 0x1041c3b86d6f7edf 0xfcfc7f8fffffffff 0xffcfc7f8ffffffff

def z242 : W := mkw 0x14136e0004ad8000 0x414136e0004ad800 0x0cffff000fffc002 0xf0cffff000fffc00

def z243 : W := mkw 0xfbe7c5f940000000 0x2fbe7c5f94000000 0x0b4787f1c0000004 0x00b4787f1c000000

def z244 : W := mkw 0x2288006da8401b60 0x82288006da8401b6 0xff8000fffc003fff 0x8ff8000fffc003ff

def z245 : W := mkw 0x028480d828123600 0x0028480d82812360 0xef8780fe3c3e3f8b 0xaef8780fe3c3e3f8

def z246 : W := mkw 0xbd792725d2054852 0x3bd792725d205485 0x10780701c201c074 0x510780701c201c07

def z247 : W := mkw 0x029e7b86ecf8e1b4 0x1029e7b86ecf8e1b 0xbfffff8fffffe3ff 0xfbfffff8fffffe3f

def z248 : W := mkw 0x0008000480400120 0x0000800048040012 0x10780001c3c00074 0x410780001c3c0007

def z249 : W := mkw 0x0000000000400120 0x0000000000040012 0xb40000000fc023f2 0xcb40000000fc023f

def z250 : W := mkw 0x2be8006da8001200 0x02be8006da800120 0xeff800fffc003f8f 0x8eff800fffc003f8

def z251 : W := mkw 0x0008080484f0e1b4 0x00008080484f0e1b 0xbcf8008fcff1e3fe 0xdbcf8008fcff1e3f

def z252 : W := mkw 0xbffb6f25ffad8000 0x7bffb6f25ffad800 0x0fffff01ffffc007 0xf0fffff01ffffc00

def z253 : W := mkw 0x1ff36e003fbfec52 0x41ff36e003fbfec5 0xdfffff003ffffc73 0xfdfffff003ffffc7

def z254 : W := mkw 0x0280004828001200 0x0028000482800120 0x4300007030001c01 0x04300007030001c0

def z255 : W := mkw 0x8004819040126412 0x0800481904012641 0x0000000000000000 0x0000000000000000

def z256 : W := mkw 0x1013660000000000 0x0101366000000000 0x0007ff0000000000 0x00007ff000000000

def z257 : W := mkw 0x04102a003fad8000 0x404102a003fad800 0x0cfc7f003fffc003 0xf0cfc7f003fffc00

def z258 : W := mkw 0x00183b06c4e0c1b4 0x100183b06c4e0c1b 0x30f87f0fcfc1c3fc 0xd30f87f0fcfc1c3f

def z259 : W := mkw 0xaffdbffffff7fff6 0x9affdbffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0x85458db17fbfec52 0x485458db17fbfec5 0xdf4787f1fffffc77 0xfdf4787f1fffffc7

def z261 : W := mkw 0x3bfb666d80000000 0x03bfb666d8000000 0x0bffffffc000000c 0x00bffffffc000000

def z262 : W := mkw 0x2bec80fdbb523f60 0x82bec80fdbb523f6 0xffff80fffffe3fff 0xeffff80fffffe3ff

def z263 : W := mkw 0x000008003ff0fbf4 0x8000008003ff0fbf 0xf40000003ff1fff3 0xdf40000003ff1fff

def z264 : W := mkw 0x001023004080c014 0x1001023004080c01 0x000007000001c000 0x1000007000001c00

def z265 : W := mkw 0x9417ef9044bfe412 0x49417ef9044bfe41 0x0007ff00003fc000 0x30007ff00003fc00

def z266 : W := mkw 0xffffffffffed9b60 0xfffffffffffed9b6 0xffffffffffffffff 0xffffffffffffffff

def z267 : W := mkw 0x8541052152176c52 0x08541052152176c5 0xd4400701f23ffc77 0x7d4400701f23ffc7

def z268 : W := mkw 0x3ff36e693fad9a40 0xc3ff36e693fad9a4 0x4fffff703fffdc03 0xf4fffff703fffdc0

def z269 : W := mkw 0x2008006d80401b60 0x82008006d80401b6 0xfcf800ffcfc03ffe 0xcfcf800ffcfc03ff

def z270 : W := mkw 0x1be3440000000000 0x01be344000000000 0x0303800000000000 0x0030380000000000

def z271 : W := mkw 0xafe585f97b177e52 0x8afe585f97b177e5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z272 : W := mkw 0x9ff3ee313faf8c42 0x49ff3ee313faf8c4 0x4fffff703fffdc03 0xf4fffff703fffdc0

def z273 : W := mkw 0x1ff366003b0d0000 0x41ff366003b0d000 0x0bffff00300e0001 0x20bffff00300e000

def z274 : W := mkw 0xffffffffffad8000 0x7ffffffffffad800 0x0fffffffffffc00f 0xf0fffffffffffc00

def z275 : W := mkw 0xafe184793b071e42 0x8afe184793b071e4 0x43038070300e1c01 0x243038070300e1c0

def z276 : W := mkw 0x16936e002cad8000 0x416936e002cad800 0x0f87ff003c3fc003 0xb0f87ff003c3fc00

def z277 : W := mkw 0x854585b17b577f72 0x8854585b17b577f7 0xff4787f1fffffff7 0xfff4787f1fffffff

def z278 : W := mkw 0x43c6d8fb3e3a3ec1 0x043c6d8fb3e3a3ec 0xffc7f8fffe3e3fff 0xeffc7f8fffe3e3ff

def z279 : W := mkw 0xfbfb776fc0000000 0x3fbfb776fc000000 0x00f87f0fc000000c 0x000f87f0fc000000

def z280 : W := mkw 0xe01cbbffc4f0e1b4 0x3e01cbbffc4f0e1b 0xbcfc7fffcff1e3fe 0xdbcfc7fffcff1e3f

def z281 : W := mkw 0x00182304c0c0c134 0x100182304c0c0c13 0xbcf8078fcfc1e3fe 0xdbcf8078fcfc1e3f

def z282 : W := mkw 0xd01ff796c0000000 0x3d01ff796c000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z283 : W := mkw 0x6008104e80000000 0x36008104e8000000 0x0000000e00000008 0x00000000e0000000

def z284 : W := mkw 0x2000006900001a40 0x82000006900001a4 0x4000007000001c00 0x04000007000001c0

def z285 : W := mkw 0x0004819040126410 0x0000481904012641 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z286 : W := mkw 0xbd792725d3858000 0x7bd792725d385800 0x00780701c3c1c004 0x500780701c3c1c00

def z287 : W := mkw 0x7abefadeac3a3681 0x37abefadeac3a368 0xefbff8fe3c3e3f8b 0xaefbff8fe3c3e3f8

def z288 : W := mkw 0x0400000013858000 0x4040000001385800 0x0000000003c1c000 0x50000000003c1c00

def z289 : W := mkw 0x8005859040000000 0x0800585904000000 0x0007870000000000 0x0000787000000000

def z290 : W := mkw 0xfbfff7fffb001a40 0xbfbfff7fffb001a4 0x4bfffffff0001c0d 0x04bfffffff0001c0

def z291 : W := mkw 0x1fff7f86ffad8000 0x51fff7f86ffad800 0x0fffff8fffffc00f 0xf0fffff8fffffc00

def z292 : W := mkw 0x0be0000000000000 0x00be000000000000 0x0bf8000000000000 0x00bf800000000000

def z293 : W := mkw 0x1830220001808000 0x4183022000180800 0x0038000001c00000 0x00038000001c0000

def z294 : W := mkw 0x2008006dbb401b60 0x82008006dbb401b6 0xf40000ffffc03fff 0xcf40000ffffc03ff

def z295 : W := mkw 0x0400000012054852 0x0040000001205485 0x100000000201c070 0x5100000000201c07

def z296 : W := mkw 0xffe7c5f952176c52 0x2ffe7c5f952176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z297 : W := mkw 0x0be000003b401b60 0x80be000003b401b6 0xfff800003fc03ff3 0xcfff800003fc03ff

def z298 : W := mkw 0x040008003ffde1b4 0x4040008003ffde1b 0xb40000003fffe3f3 0xfb40000003fffe3f

def z299 : W := mkw 0xfffff7ffc0176412 0x3fffff7ffc017641 0x0bffffffc03fc00c 0x30bffffffc03fc00

def z300 : W := mkw 0x0010220000808000 0x0001022000080800 0x0078070003c1c000 0x50078070003c1c00

def z301 : W := mkw 0x8555afb156b7ec52 0x08555afb156b7ec5 0xdffffff1fffffc77 0xfdffffff1fffffc7

def z302 : W := mkw 0x040008003fbfec52 0x4040008003fbfec5 0xd40000003ffffc73 0xfd40000003ffffc7

def z303 : W := mkw 0x1ff36e483fad9200 0x41ff36e483fad920 0xeffffffe3fffff8b 0xfeffffffe3fffff8

def z304 : W := mkw 0xc004919240000000 0x3c00491924000000 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x1ff36e003fbfb681 0x41ff36e003fbfb68 0xefffff003fffff83 0xfefffff003fffff8

def z306 : W := mkw 0x7aa2404800000000 0x27aa240480000000 0x0000000000000000 0x0000000000000000

def z307 : W := mkw 0xfbf7f7fb40000000 0x3fbf7f7fb4000000 0x0307ff7000000000 0x00307ff700000000

def z308 : W := mkw 0x3d79262593c58960 0xc3d79262593c5896 0x10780701c3c1c074 0x510780701c3c1c07

def z309 : W := mkw 0x9ff7e7b152176c52 0x09ff7e7b152176c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z310 : W := mkw 0xd297f7da40000000 0x3d297f7da4000000 0x0b87fffe00000008 0x00b87fffe0000000

def z311 : W := mkw 0x7abe7bcec4f0e1b4 0x37abe7bcec4f0e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z312 : W := mkw 0xf97db7ffc0000000 0x3f97db7ffc000000 0x007807ffc000000c 0x0007807ffc000000

def z313 : W := mkw 0x041c3b86fffde1b4 0x5041c3b86fffde1b 0xbcfc7f8fffffe3ff 0xfbcfc7f8fffffe3f

def z314 : W := mkw 0xe28ed1ffc0000000 0x3e28ed1ffc000000 0x0b87f8ffc000000c 0x00b87f8ffc000000

def z315 : W := mkw 0x4282504a00000000 0x04282504a0000000 0x0080780e00000008 0x00080780e0000000

def z316 : W := mkw 0xfbffffffec281281 0x3fbffffffec28128 0x2bffffffcc00038c 0x82bffffffcc00038

def z317 : W := mkw 0x1d712e003fad8000 0x41d712e003fad800 0x047807003fffc003 0xf047807003fffc00

def z318 : W := mkw 0x00143b8244b0e094 0x100143b8244b0e09 0x0cfc7f000ff1c002 0xd0cfc7f000ff1c00

def z319 : W := mkw 0xb97d3fa7c4f0e1b4 0x3b97d3fa7c4f0e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z320 : W := mkw 0x0000080004200000 0x0000008000420000 0x0c8478000c300002 0x80c8478000c30000

def z321 : W := mkw 0x000008003f7a3fe1 0x8000008003f7a3fe 0xf40000003ffe3ff3 0xef40000003ffe3ff

def z322 : W := mkw 0x2bf82a6dbfe09b60 0x82bf82a6dbfe09b6 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z323 : W := mkw 0x0000180204200080 0x0000018020420008 0x2080780e0c000388 0x82080780e0c00038

def z324 : W := mkw 0x0004108200000000 0x0000410820000000 0x0884788e00000008 0x00884788e0000000

def z325 : W := mkw 0x400498da2c3a3681 0x0400498da2c3a368 0xe40000fe3c3e3f8b 0xae40000fe3c3e3f8

def z326 : W := mkw 0x2aa8004cbb401b60 0x82aa8004cbb401b6 0xf4b8000e3fc03ffb 0xcf4b8000e3fc03ff

def z327 : W := mkw 0x000000003b000000 0x0000000003b00000 0x040000003fc00003 0xc040000003fc0000

def z328 : W := mkw 0x6bec90ffbb523fe1 0x86bec90ffbb523fe 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z329 : W := mkw 0x7aba7a4eac281281 0x37aba7a4eac28128 0x20b8780e0c000388 0x820b8780e0c00038

def z330 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xd30380f1f00e3c75 0x2d30380f1f00e3c7

def z331 : W := mkw 0xb961042100000000 0x2b96104210000000 0x0000000000000000 0x0000000000000000

def z332 : W := mkw 0x4282d85a2c2a1681 0x04282d85a2c2a168 0x6383f87e3c0e1f89 0xa6383f87e3c0e1f8

def z333 : W := mkw 0xfbfff7ffc0122400 0x3fbfff7ffc012240 0xcffffffff03e3c0f 0x2cffffffff03e3c0

def z334 : W := mkw 0x001c3a8684f0a1a4 0x1001c3a8684f0a1a 0xacbc788e0df0238a 0x8acbc788e0df0238

def z335 : W := mkw 0x14034400000d0000 0x414034400000d000 0x00038000000e0000 0x200038000000e000

def z336 : W := mkw 0x400c91dec05277b5 0x1400c91dec05277b 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z337 : W := mkw 0x840481b152176c52 0x0840481b152176c5 0xd40000f1f23ffc77 0x7d40000f1f23ffc7

def z338 : W := mkw 0x4286d0da28001200 0x04286d0da2800120 0xef87f8fe3c003f8b 0x8ef87f8fe3c003f8

def z339 : W := mkw 0x3fe344693b0d1a40 0xc3fe344693b0d1a4 0x43038070300e1c01 0x243038070300e1c0

def z340 : W := mkw 0xfbfffffffff0fbf4 0xbfbfffffffff0fbf 0xfffffffffff1ffff 0xdfffffffffff1fff

def z341 : W := mkw 0xfbfbf67f80000000 0x3fbfbf67f8000000 0x03bbf87e00000008 0x003bbf87e0000000

def z342 : W := mkw 0x0000000000000000 0x0000000000000000 0x0f078000303e0003 0x20f078000303e000

def z343 : W := mkw 0x4006d892043a2481 0x04006d892043a248 0xac87f88e0c3e238a 0xaac87f88e0c3e238

def z344 : W := mkw 0xfbfff7ffc0c0c134 0x3fbfff7ffc0c0c13 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z345 : W := mkw 0x1eb36e002dad8000 0x41eb36e002dad800 0x00bfff000dffc000 0xb00bfff000dffc00

def z346 : W := mkw 0x6beed8ffac3a3681 0x06beed8ffac3a368 0xeffff8fffc3e3f8f 0xaeffff8fffc3e3f8

def z347 : W := mkw 0x05410c003fad8000 0x405410c003fad800 0x0f4787003fffc003 0xf0f4787003fffc00

def z348 : W := mkw 0x1ff77e823fbda080 0x41ff77e823fbda08 0xafffff8e3fffe38b 0xfafffff8e3fffe38

def z349 : W := mkw 0x6beac07dbb4a1f61 0x86beac07dbb4a1f6 0xfffb80ffffce3fff 0xefffb80ffffce3ff

def z350 : W := mkw 0x4016fb9244bae495 0x14016fb9244bae49 0x0007ff00003fc000 0x30007ff00003fc00

def z351 : W := mkw 0x429a7a4eace893a5 0x1429a7a4eace893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z352 : W := mkw 0x00183a0684f0e1b4 0x100183a0684f0e1b 0xb4b8780e0ff1e3fa 0xdb4b8780e0ff1e3f

def z353 : W := mkw 0x0aa0000029000000 0x00aa000002900000 0x00b800000dc00000 0x800b800000dc0000

def z354 : W := mkw 0x0000004800001200 0x0000000480000120 0xe00000fe00003f88 0x0e00000fe00003f8

def z355 : W := mkw 0x0400080016f7edf6 0x00400080016f7edf 0xf40000003ffffff3 0xff40000003ffffff

def z356 : W := mkw 0xabed85fdfb401b60 0x8abed85fdfb401b6 0xffff87ffffc03fff 0xcffff87ffffc03ff

def z357 : W := mkw 0xc407dd92443f6493 0x0c407dd92443f649 0x0007ff00003fc000 0x30007ff00003fc00

def z358 : W := mkw 0xfbfff7fffb000000 0x3fbfff7fffb00000 0x0fffffffffc0000f 0xc0fffffffffc0000

def z359 : W := mkw 0x9bf7e7b140000000 0x09bf7e7b14000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z360 : W := mkw 0x4286d8922c3a2481 0x04286d8922c3a248 0x0f87f8003c3e0003 0xa0f87f8003c3e000

def z361 : W := mkw 0xd157f7b340000000 0x3d157f7b34000000 0x0b47fff1c0000004 0x00b47fff1c000000

def z362 : W := mkw 0x7bfa726fbb401b60 0xb7bfa726fbb401b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z363 : W := mkw 0x428490da28123681 0x0428490da2812368 0xef8000fe3c003f8b 0x8ef8000fe3c003f8

def z364 : W := mkw 0x4286d0da00122400 0x04286d0da0012240 0xcf87f8fe303e3c0b 0x2cf87f8fe303e3c0

def z365 : W := mkw 0x429ef3dec0000000 0x1429ef3dec000000 0x0bffffffc000000c 0x00bffffffc000000

def z366 : W := mkw 0x29680025bb401b60 0x829680025bb401b6 0xf4780001ffc03ff7 0xcf4780001ffc03ff

def z367 : W := mkw 0x0000080004302080 0x0000008000430208 0xa40000000c302382 0x8a40000000c30238

def z368 : W := mkw 0xfbffffffecfaf7b5 0x3fbffffffecfaf7b 0xffffffffffffffff 0xffffffffffffffff

def z369 : W := mkw 0x4002580204280081 0x0400258020428008 0x0000780000000000 0x0000078000000000

def z370 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0x2087f80e0c3e0388 0xa2087f80e0c3e038

def z371 : W := mkw 0xad690525d3454972 0x8ad690525d345497 0x10780701c3c1c074 0x510780701c3c1c07

def z372 : W := mkw 0xfbffffffc4b0e094 0x3fbffffffc4b0e09 0x0bffffffc031c00c 0x10bffffffc031c00

def z373 : W := mkw 0x1bf26a003fa88000 0x41bf26a003fa8800 0x0ff878003fc00003 0xc0ff878003fc0000

def z374 : W := mkw 0x3aba6a4cade89320 0xc3aba6a4cade8932 0x20b8780e0dc00388 0x820b8780e0dc0038

def z375 : W := mkw 0x000c1986c4f0e1b4 0x1000c1986c4f0e1b 0xb400008fcff1e3fe 0xdb400008fcff1e3f

def z376 : W := mkw 0x4282584a2c281281 0x04282584a2c28128 0xef8078fe3c003f8b 0x8ef8078fe3c003f8

def z377 : W := mkw 0x854d95b7d2576df6 0x1854d95b7d2576df 0xff4787fff23fffff 0x7ff4787fff23ffff

def z378 : W := mkw 0x2148006d92401b60 0x82148006d92401b6 0xff4000fff2003fff 0x4ff4000fff2003ff

def z379 : W := mkw 0x0004198244306090 0x0000419824430609 0xbcc47f8fce31e3fe 0xdbcc47f8fce31e3f

def z380 : W := mkw 0x2aa8004c80000000 0x02aa8004c8000000 0x00b8000e00000008 0x000b8000e0000000

def z381 : W := mkw 0x1d61040013050000 0x41d6104001305000 0x0000000000000000 0x0000000000000000

def z382 : W := mkw 0x00183a0684e081a4 0x100183a0684e081a 0x2cfc7f0e0ff1c38a 0xd2cfc7f0e0ff1c38

def z383 : W := mkw 0xe000807900000000 0x2e00080790000000 0x0000007000000000 0x0000000700000000

def z384 : W := mkw 0x040008003e3f7ed3 0x0040008003e3f7ed 0xf40000003e3ffff3 0xff40000003e3ffff

def z385 : W := mkw 0x2960002113000840 0x8296000211300084 0x0000000000000000 0x0000000000000000

def z386 : W := mkw 0x0140002112000840 0x0014000211200084 0x10400001c2000074 0x410400001c200007

def z387 : W := mkw 0x0004809000122400 0x0000480900012240 0x00078000003e0000 0x200078000003e000

def z388 : W := mkw 0x001c3b86ecfaf7b5 0x1001c3b86ecfaf7b 0xfcfc7f8fffffffff 0xffcfc7f8ffffffff

def z389 : W := mkw 0x0fe104003b050000 0x00fe104003b05000 0x0fff87003fffc003 0xf0fff87003fffc00

def z390 : W := mkw 0x4282c8582c2a1601 0x04282c8582c2a160 0x4f87f8703c3e1c03 0xa4f87f8703c3e1c0

def z391 : W := mkw 0x0000080004b0e094 0x00000080004b0e09 0x000000000031c000 0x1000000000031c00

def z392 : W := mkw 0xfbfff7ffc0401b60 0xbfbfff7ffc0401b6 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z393 : W := mkw 0xd297ffda6c3a3681 0x3d297ffda6c3a368 0xef87fffe3c3e3f8b 0xaef87fffe3c3e3f8

def z394 : W := mkw 0x855d3fa7d6f5e9f6 0x1855d3fa7d6f5e9f 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z395 : W := mkw 0x8541042112050842 0x0854104211205084 0x0000000000000000 0x0000000000000000

def z396 : W := mkw 0x028248002c3a3681 0x0028248002c3a368 0xef87f8003c3e3f83 0xaef87f8003c3e3f8

def z397 : W := mkw 0x87c585f97a177e52 0x087c585f97a177e5 0xffc787fffe3fffff 0xfffc787fffe3ffff

def z398 : W := mkw 0x001cbb96c4f2e5b4 0x1001cbb96c4f2e5b 0xffffffffffffffff 0xffffffffffffffff

def z399 : W := mkw 0x2be8006d92000840 0x02be8006d9200084 0xdff800fff2003c7f 0x4dff800fff2003c7

def z400 : W := mkw 0x0140002112000840 0x0014000211200084 0x4300007030001c01 0x04300007030001c0

def z401 : W := mkw 0xc54595fb52177ed3 0x0c54595fb52177ed 0xff4787fff23fffff 0x7ff4787fff23ffff

def z402 : W := mkw 0x5fe7dcda3f3f3681 0x45fe7dcda3f3f368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z403 : W := mkw 0x5697feda2cbfb681 0x45697feda2cbfb68 0xef87fffe3c3fff8b 0xbef87fffe3c3fff8

def z404 : W := mkw 0x2bfc33efc0000000 0x12bfc33efc000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z405 : W := mkw 0x1abe7b86edf8e1b4 0x51abe7b86edf8e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z406 : W := mkw 0x001c3b86c4a08000 0x1001c3b86c4a0800 0x0cfc7f8fcff1c00e 0xd0cfc7f8fcff1c00

def z407 : W := mkw 0x85458db156f7edf6 0x085458db156f7edf 0xff4787f1fffffff7 0xfff4787f1fffffff

def z408 : W := mkw 0x2be8004cbb401320 0x82be8004cbb40132 0x2ff8000e3fc0038b 0xc2ff8000e3fc0038

def z409 : W := mkw 0x1ab26a002da88000 0x41ab26a002da8800 0x0cfc7f000ff1c002 0xd0cfc7f000ff1c00

def z410 : W := mkw 0x9ff7ef907fbfe412 0x49ff7ef907fbfe41 0x0fffff003fffc003 0xf0fffff003fffc00

def z411 : W := mkw 0xfbe3c479280a1601 0x2fbe3c479280a160 0x43038070300e1c01 0x243038070300e1c0

def z412 : W := mkw 0xbbf9276dfb401b60 0xbbbf9276dfb401b6 0xfff807ffffc03fff 0xcfff807ffffc03ff

def z413 : W := mkw 0x429efbdec4f0e1b4 0x1429efbdec4f0e1b 0xbfffffffcff1e3fe 0xdbfffffffcff1e3f

def z414 : W := mkw 0x0400000012050000 0x0040000001205000 0x04000000323fc003 0x704000000323fc00

def z415 : W := mkw 0x000488902c3a3681 0x0000488902c3a368 0xef0780f03c3e3f83 0xaef0780f03c3e3f8

def z416 : W := mkw 0x4286c0d8281a3601 0x04286c0d8281a360 0xcf0780f0303e3c03 0x2cf0780f0303e3c0

def z417 : W := mkw 0x2be8006d80401b60 0x82be8006d80401b6 0xfbf800ffc0003ffc 0x0fbf800ffc0003ff

def z418 : W := mkw 0x0008000480400120 0x0000800048040012 0x20b8000e0dc00388 0x820b8000e0dc0038

def z419 : W := mkw 0x7aba7a4e84e081a4 0x37aba7a4e84e081a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z420 : W := mkw 0x8545859052176412 0x0854585905217641 0x0f478700323fc003 0x70f478700323fc00

def z421 : W := mkw 0x1971260000000000 0x0197126000000000 0x0078070000000000 0x0007807000000000

def z422 : W := mkw 0x0018320680000000 0x1001832068000000 0x00b8780e00000008 0x000b8780e0000000

def z423 : W := mkw 0x201c3befc4f0fbf4 0x9201c3befc4f0fbf 0xfcfc7fffcff1fffe 0xdfcfc7fffcff1fff

def z424 : W := mkw 0x6bfefbfffffafff5 0x96bfefbfffffafff 0xffffffffffffffff 0xffffffffffffffff

def z425 : W := mkw 0x0000000000123681 0x0000000000012368 0xe000000000003f80 0x0e000000000003f8

def z426 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xb0b8788fcdc023fc 0x8b0b8788fcdc023f

def z427 : W := mkw 0xdff7ff927fad8000 0x7dff7ff927fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z428 : W := mkw 0x1ff36e0004ad8000 0x41ff36e0004ad800 0x0bffff00003fc000 0x30bffff00003fc00

def z429 : W := mkw 0x1bf36e002c280000 0x01bf36e002c28000 0x0fffff003c3e0003 0xa0fffff003c3e000

def z430 : W := mkw 0x400490da00123681 0x0400490da0012368 0xef0780fe303e3f8b 0x2ef0780fe303e3f8

def z431 : W := mkw 0xfffff7ffd2050000 0x3fffff7ffd205000 0x0ffffffff23fc00f 0x70ffffffff23fc00

def z432 : W := mkw 0x9fffffb7ffffedf6 0x59fffffb7ffffedf 0xffffffffffffffff 0xffffffffffffffff

def z433 : W := mkw 0x001c3b86fff0fbf4 0x9001c3b86fff0fbf 0xfcfc7f8ffff1ffff 0xdfcfc7f8ffff1fff

def z434 : W := mkw 0x0000801000020400 0x0000080100002040 0x43038070300e1c01 0x243038070300e1c0

def z435 : W := mkw 0x401cbbdec4f2f7b5 0x1401cbbdec4f2f7b 0xfcfc7fffcff1fffe 0xdfcfc7fffcff1fff

def z436 : W := mkw 0x800c91b7c0526df6 0x1800c91b7c0526df 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z437 : W := mkw 0x429efbdeec3a3681 0x1429efbdeec3a368 0xeffffffffc3e3f8f 0xaeffffffffc3e3f8

def z438 : W := mkw 0x9fe7c5b17b1f6c52 0x49fe7c5b17b1f6c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z439 : W := mkw 0x815dbfb7c4f0e1b4 0x1815dbfb7c4f0e1b 0xbfffffffcff1e3fe 0xdbfffffffcff1e3f

def z440 : W := mkw 0x854584b112172c42 0x0854584b112172c4 0xcf0780f0303e3c03 0x2cf0780f0303e3c0

def z441 : W := mkw 0x0404018052176c52 0x00404018052176c5 0xdc440781f23ffc77 0x7dc440781f23ffc7

def z442 : W := mkw 0x814585b140126c52 0x0814585b140126c5 0xdb4787f1c0003c74 0x0db4787f1c0003c7

def z443 : W := mkw 0x4286d9da6c3a7691 0x04286d9da6c3a769 0xffc7fffffe3fffff 0xfffc7fffffe3ffff

def z444 : W := mkw 0x4004909200122481 0x0400490920012248 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xd04007f1c201fc74 0x5d04007f1c201fc7

def z446 : W := mkw 0x0541040012050000 0x0054104001205000 0x004007000201c000 0x5004007000201c00

def z447 : W := mkw 0x2be0006900000000 0x02be000690000000 0x0300007000000000 0x0030000700000000

def z448 : W := mkw 0x47c7dcda3e3f3681 0x047c7dcda3e3f368 0xefc7fffe3e3fff8b 0xfefc7fffe3e3fff8

def z449 : W := mkw 0xffffffffd6f7edf6 0x3ffffffffd6f7edf 0xffffffffffffffff 0xffffffffffffffff

def z450 : W := mkw 0xdff7fffb7fbffed3 0x4dff7fffb7fbffed 0xffffffffffffffff 0xffffffffffffffff

def z451 : W := mkw 0x5ab27a4a2da89281 0x45ab27a4a2da8928 0x20b8780e0dc00388 0x820b8780e0dc0038

def z452 : W := mkw 0x8541843112070c42 0x08541843112070c4 0xdf4380f1f20e3c77 0x6df4380f1f20e3c7

def z453 : W := mkw 0x001c3b86c4e081a4 0x1001c3b86c4e081a 0x28fc7f8fcdc0038c 0x828fc7f8fcdc0038

def z454 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x03bbf8003dce0001 0xa03bbf8003dce000

def z455 : W := mkw 0xffffffffffbfec52 0x7ffffffffffbfec5 0xdffffffffffffc7f 0xfdffffffffffffc7

def z456 : W := mkw 0xa54d85fdd2577f72 0x8a54d85fdd2577f7 0xff4787fff23fffff 0x7ff4787fff23ffff

def z457 : W := mkw 0x0400080004ad8000 0x40400080004ad800 0x00000000003fc000 0x300000000003fc00

def z458 : W := mkw 0x0004018040106010 0x0000401804010601 0x000407000031c000 0x1000407000031c00

def z459 : W := mkw 0x000418822c3a3681 0x0000418822c3a368 0xec84788e3c3e3f8b 0xaec84788e3c3e3f8

def z460 : W := mkw 0x1ff366003b8d8000 0x41ff366003b8d800 0x037b870033cfc001 0x7037b870033cfc00

def z461 : W := mkw 0xabec81fdfb527f72 0x8abec81fdfb527f7 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z462 : W := mkw 0x0280004828001200 0x0028000482800120 0x2080000e0c000388 0x82080000e0c00038

def z463 : W := mkw 0xc7dffffffefffff7 0x1c7dffffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z464 : W := mkw 0x00182b04c4e0c134 0x100182b04c4e0c13 0x1cfc7f01cff1c076 0xd1cfc7f01cff1c07

def z465 : W := mkw 0x055d3f86d6f5e1b4 0x1055d3f86d6f5e1b 0xbfffff8fffffe3ff 0xfbfffff8fffffe3f

def z466 : W := mkw 0x000c0184c0506130 0x0000c0184c050613 0xbcfc078fcff1e3fe 0xdbcfc078fcff1e3f

def z467 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xf30000fff0003ffd 0x0f30000fff0003ff

def z468 : W := mkw 0xfbfbe77dc0000000 0x3fbfbe77dc000000 0x037b8771c0000004 0x0037b8771c000000

def z469 : W := mkw 0x4000805800021601 0x0400080580002160 0x4000007000001c00 0x04000007000001c0

def z470 : W := mkw 0xe14d95ffc0000000 0x3e14d95ffc000000 0x0b4787ffc000000c 0x00b4787ffc000000

def z471 : W := mkw 0xc7c7c5f97a1f7e53 0x0c7c7c5f97a1f7e5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z472 : W := mkw 0x840585b140176c52 0x0840585b140176c5 0xd00787f1c03ffc74 0x3d00787f1c03ffc7

def z473 : W := mkw 0xc7c3c4793a0f1e43 0x0c7c3c4793a0f1e4 0x43038070300e1c01 0x243038070300e1c0

def z474 : W := mkw 0x040000003b577f72 0x8040000003b577f7 0xf40000003ffffff3 0xff40000003ffffff

def z475 : W := mkw 0xfffffffffffde1b4 0x7fffffffffffde1b 0xbfffffffffffe3ff 0xfbfffffffffffe3f

def z476 : W := mkw 0x428ed8deac7a37a1 0x0428ed8deac7a37a 0xfffff8fffffe3fff 0xefffff8fffffe3ff

def z477 : W := mkw 0x0000000028001200 0x0000000002800120 0xe40000003c003f83 0x8e40000003c003f8

def z478 : W := mkw 0xffffffffffbfb681 0x7ffffffffffbfb68 0xefffffffffffff8f 0xfefffffffffffff8

def z479 : W := mkw 0x2008004c80401320 0x82008004c8040132 0x2000000e00000388 0x02000000e0000038

def z480 : W := mkw 0x7aba724ea9401320 0xb7aba724ea940132 0x20b8780e0dc00388 0x820b8780e0dc0038

def z481 : W := mkw 0x001c3386c0106010 0x1001c3386c010601 0x9cfc7f8fc231e07e 0x59cfc7f8fc231e07

def z482 : W := mkw 0x3fff7feffffdfbf4 0xd3fff7feffffdfbf 0xffffffffffffffff 0xffffffffffffffff

def z483 : W := mkw 0x8555bfb356b7ecd6 0x18555bfb356b7ecd 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z484 : W := mkw 0xfbebc47dbb401b60 0xafbebc47dbb401b6 0xfffb80ffffc03fff 0xcfffb80ffffc03ff

def z485 : W := mkw 0xfbffffffff7a3fe1 0xbfbffffffff7a3fe 0xfffffffffffe3fff 0xefffffffffffe3ff

def z486 : W := mkw 0x0fe008003fad8000 0x40fe008003fad800 0x0ff800003fffc003 0xf0ff800003fffc00

def z487 : W := mkw 0x5ab6fada2dbab681 0x45ab6fada2dbab68 0xefbff8fe3dfe3f8b 0xaefbff8fe3dfe3f8

def z488 : W := mkw 0xe54d95ffd2176c52 0x3e54d95ffd2176c5 0xdf4787fff23ffc7f 0x7df4787fff23ffc7

def z489 : W := mkw 0x4282c058280a1601 0x04282c058280a160 0xef8380fe3c0e3f8b 0xaef8380fe3c0e3f8

def z490 : W := mkw 0x2968002593400960 0x8296800259340096 0xdf7800f1f3c03c77 0x4df7800f1f3c03c7

def z491 : W := mkw 0x8541052152054852 0x0854105215205485 0xdf4007f1f201fc77 0x5df4007f1f201fc7

def z492 : W := mkw 0x029c3bceecf0f3b4 0x1029c3bceecf0f3b 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z493 : W := mkw 0x4686d8da3e3f7ed3 0x04686d8da3e3f7ed 0xff87f8fe3e3ffffb 0xfff87f8fe3e3ffff

def z494 : W := mkw 0x0000000000106010 0x0000000000010601 0x940000000231e072 0x5940000000231e07

def z495 : W := mkw 0xbfffeffdffffff72 0xcbfffeffdffffff7 0xffffffffffffffff 0xffffffffffffffff

def z496 : W := mkw 0x1bf366003b000000 0x01bf366003b00000 0x0fffff003fc00003 0xc0fffff003fc0000

def z497 : W := mkw 0x801cbbb7c4f2edf6 0x1801cbbb7c4f2edf 0xfcfc7fffcff1fffe 0xdfcfc7fffcff1fff

def z498 : W := mkw 0x297c3ba7d7f0e9f4 0x9297c3ba7d7f0e9f 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z499 : W := mkw 0x1ff36e003ffde1b4 0x41ff36e003ffde1b 0xbfffff003fffe3f3 0xfbfffff003fffe3f

def z500 : W := mkw 0xebec91ffc0000000 0x3ebec91ffc000000 0x0bf800ffc000000c 0x00bf800ffc000000

def z501 : W := mkw 0x1bf36e0004a08000 0x01bf36e0004a0800 0x0fffff000ff1c002 0xd0fffff000ff1c00

def z502 : W := mkw 0x7ffffeffbfffbfe1 0xc7ffffeffbfffbfe 0xffffffffffffffff 0xffffffffffffffff

def z503 : W := mkw 0x9d75a7b15397ec52 0x49d75a7b15397ec5 0xdf7f87f1f3fffc77 0x7df7f87f1f3fffc7

def z504 : W := mkw 0x1ffb7e06bfed81a4 0x51ffb7e06bfed81a 0x2fffff0e3fffc38b 0xf2fffff0e3fffc38

def z505 : W := mkw 0x0000000000000000 0x0000000000000000 0x0cf800000fc00002 0xc0cf800000fc0000

def z506 : W := mkw 0x2ab83a4eade093a4 0x92ab83a4eade093a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z507 : W := mkw 0x3ffb6e4cbfed9320 0xc3ffb6e4cbfed932 0x2fffff0e3fffc38b 0xf2fffff0e3fffc38

def z508 : W := mkw 0x0004018040000000 0x0000401804000000 0x08440781c0000004 0x008440781c000000

def z509 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xb0047f8fc031e3fc 0x1b0047f8fc031e3f

def z510 : W := mkw 0x2aa8006da9401b60 0x82aa8006da9401b6 0xf0b800ffcdc03ffc 0x8f0b800ffcdc03ff

def z511 : W := mkw 0x0400000000176412 0x0040000000017641 0x00000000003fc000 0x300000000003fc00

def z512 : W := mkw 0x2968002593400960 0x8296800259340096 0xbcf8008fcfc023fe 0xcbcf8008fcfc023f

def z513 : W := mkw 0x9fe3c4313b0f0c42 0x49fe3c4313b0f0c4 0x43038070300e1c01 0x243038070300e1c0

def z514 : W := mkw 0xfbfff7ffc0400120 0x3fbfff7ffc040012 0xbfffffffcfc023fe 0xcbfffffffcfc023f

def z515 : W := mkw 0x001c3386c0400120 0x1001c3386c040012 0xbcfc7f8fcfc023fe 0xcbcfc7f8fcfc023f

def z516 : W := mkw 0xe00c91ffc05061b4 0x3e00c91ffc05061b 0xb00000ffc00023fc 0x0b00000ffc00023f

def z517 : W := mkw 0xfbffffffc43a2481 0x3fbffffffc43a248 0x0bffffffc03e000c 0x20bffffffc03e000

def z518 : W := mkw 0x0000000000000000 0x0000000000000000 0xcf0000f030003c03 0x0cf0000f030003c0

def z519 : W := mkw 0x855da7b5d2d7ed76 0x1855da7b5d2d7ed7 0xdf7f87f1f3fffc77 0x7df7f87f1f3fffc7

def z520 : W := mkw 0x401efb96c4fae5b5 0x1401efb96c4fae5b 0xbcffff8fcfffe3fe 0xfbcffff8fcfffe3f

def z521 : W := mkw 0x8541843112176c52 0x08541843112176c5 0xd7038070323ffc73 0x7d7038070323ffc7

def z522 : W := mkw 0x4296fada2cbab681 0x04296fada2cbab68 0xeffffffe3fffff8b 0xfeffffffe3fffff8

def z523 : W := mkw 0x1fe344003b0d0000 0x41fe344003b0d000 0x0ffb80003fce0003 0xe0ffb80003fce000

def z524 : W := mkw 0x4be6d8da3f3a3681 0x04be6d8da3f3a368 0xeffff8fe3ffe3f8b 0xeeffff8fe3ffe3f8

def z525 : W := mkw 0xe00c91ffc0401b60 0xbe00c91ffc0401b6 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z526 : W := mkw 0x8415bf9244b7e496 0x18415bf9244b7e49 0x0007ff00003fc000 0x30007ff00003fc00

def z527 : W := mkw 0x2be80025bb400960 0x82be80025bb40096 0x1ff80001ffc00077 0xc1ff80001ffc0007

def z528 : W := mkw 0x0be80004bb400120 0x00be80004bb40012 0xbff8008fffc023ff 0xcbff8008fffc023f

def z529 : W := mkw 0x00182b04c4f0e1b4 0x100182b04c4f0e1b 0xb4780701cff1e3f6 0xdb4780701cff1e3f

def z530 : W := mkw 0x2bec11effb507bf4 0x92bec11effb507bf 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z531 : W := mkw 0x855db7b7d2176c52 0x1855db7b7d2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z532 : W := mkw 0x3ff9266dbbc59b60 0xc3ff9266dbbc59b6 0xfff807ffffc1ffff 0xdfff807ffffc1fff

def z533 : W := mkw 0x6bea586fbf681be1 0x86bea586fbf681be 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z534 : W := mkw 0xe01cb3ffc0000000 0x3e01cb3ffc000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z535 : W := mkw 0x4282c8582c3a3681 0x04282c8582c3a368 0xe70380703c3e3f83 0xae70380703c3e3f8

def z536 : W := mkw 0xfff3ee793fad8000 0x6fff3ee793fad800 0x0fffff703fffc003 0xf0fffff703fffc00

def z537 : W := mkw 0xfbefd5ffc0000000 0x3fbefd5ffc000000 0x030380ffc000000c 0x0030380ffc000000

def z538 : W := mkw 0x1411260000858000 0x4141126000085800 0x000007000001c000 0x1000007000001c00

def z539 : W := mkw 0xbbfb6725c0000000 0x3bbfb6725c000000 0x0bffff01c0000004 0x00bffff01c000000

def z540 : W := mkw 0x4686d8da3fbfb681 0x44686d8da3fbfb68 0xef87f8fe3fffff8b 0xfef87f8fe3fffff8

def z541 : W := mkw 0x1aba7a06ade881a4 0x51aba7a06ade881a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z542 : W := mkw 0x2be000693b001a40 0x82be000693b001a4 0xdf4000f1f2003c77 0x4df4000f1f2003c7

def z543 : W := mkw 0x0280004800000000 0x0028000480000000 0x0b8000fe00000008 0x00b8000fe0000000

def z544 : W := mkw 0x0000000013400960 0x8000000001340096 0x1000000003c00070 0x41000000003c0007

def z545 : W := mkw 0x29782325d3c0c974 0x929782325d3c0c97 0x10780701c3c1c074 0x510780701c3c1c07

def z546 : W := mkw 0x028000483b401b60 0x8028000483b401b6 0xff8000fe3fc03ffb 0xcff8000fe3fc03ff

def z547 : W := mkw 0x841dbf96c4f7e5b6 0x1841dbf96c4f7e5b 0xbcffff8fcfffe3fe 0xfbcffff8fcfffe3f

def z548 : W := mkw 0xfabef3ffc0000000 0x3fabef3ffc000000 0x00b878ffc000000c 0x000b878ffc000000

def z549 : W := mkw 0x2be8006dbb000000 0x02be8006dbb00000 0x0ff800ffffc0000f 0xc0ff800ffffc0000

def z550 : W := mkw 0x0004008000102000 0x0000400800010200 0x8c04008000302002 0x08c0400800030200

def z551 : W := mkw 0x1ff77f827fbde094 0x51ff77f827fbde09 0x0fffff003fffc003 0xf0fffff003fffc00

def z552 : W := mkw 0x00103a0204a08084 0x100103a0204a0808 0x0000780000000000 0x0000078000000000

def z553 : W := mkw 0x0004018040106010 0x0000401804010601 0x90000081c0002074 0x090000081c000207

def z554 : W := mkw 0x0004108200102080 0x0000410820010208 0xa000008e00002388 0x0a000008e0000238

def z555 : W := mkw 0x0018220480c08124 0x10018220480c0812 0x0038000001c00000 0x00038000001c0000

def z556 : W := mkw 0x4002c010000a0401 0x04002c010000a040 0x00038000000e0000 0x200038000000e000

def z557 : W := mkw 0xa0080125c0000000 0x3a0080125c000000 0x00000001c0000004 0x000000001c000000

def z558 : W := mkw 0x00183a0684e081a4 0x100183a0684e081a 0xbcf8788fcfc023fe 0xcbcf8788fcfc023f

def z559 : W := mkw 0x9011270040000000 0x3901127004000000 0x0000070000000000 0x0000007000000000

def z560 : W := mkw 0xafe9847dbb471f62 0x8afe9847dbb471f6 0xfffb80ffffce3fff 0xefffb80ffffce3ff

def z561 : W := mkw 0x2be8006d80400120 0x02be8006d8040012 0xbff800ffcfc023fe 0xcbff800ffcfc023f

def z562 : W := mkw 0xefefddffff7f7ff3 0x8efefddffff7f7ff 0xffffffffffffffff 0xffffffffffffffff

def z563 : W := mkw 0x0000000000126c52 0x00000000000126c5 0xd000000000003c70 0x0d000000000003c7

def z564 : W := mkw 0x854505a152156852 0x0854505a15215685 0x9c440781c231e076 0x59c440781c231e07

def z565 : W := mkw 0x0286c8902c3a2400 0x00286c8902c3a240 0xcf87f8f03c3e3c03 0xacf87f8f03c3e3c0

def z566 : W := mkw 0x6be2c0793b0a1e41 0x86be2c0793b0a1e4 0x43038070300e1c01 0x243038070300e1c0

def z567 : W := mkw 0xb9792725d3400960 0xbb9792725d340096 0x10780701c3c00074 0x410780701c3c0007

def z568 : W := mkw 0x2be8006dbb001a40 0x82be8006dbb001a4 0x4bf800fff0001c0d 0x04bf800fff0001c0

def z569 : W := mkw 0x429efadeacfab7a5 0x1429efadeacfab7a 0xefbff8fe3dfe3f8b 0xaefbff8fe3dfe3f8

def z570 : W := mkw 0x3bfa6a6dbfe89b60 0xc3bfa6a6dbfe89b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z571 : W := mkw 0x0400000012070c42 0x00400000012070c4 0x40000000300e1c01 0x240000000300e1c0

def z572 : W := mkw 0x0000002100000840 0x0000000210000084 0xd00000f1c0003c74 0x0d00000f1c0003c7

def z573 : W := mkw 0x1bff7f86c4f0e1b4 0x11bff7f86c4f0e1b 0xbfffff8fcff1e3fe 0xdbfffff8fcff1e3f

def z574 : W := mkw 0x0282400028080000 0x0028240002808000 0x03038000300e0001 0x203038000300e000

def z575 : W := mkw 0x2be8006da9401320 0x82be8006da940132 0x2bf800ffcdc0038c 0x82bf800ffcdc0038

def z576 : W := mkw 0x2828000481400120 0x8282800048140012 0x0038000001c00000 0x00038000001c0000

def z577 : W := mkw 0x068248003fad8000 0x4068248003fad800 0x0f87f8003fffc003 0xf0f87f8003fffc00

def z578 : W := mkw 0x8141843100000000 0x0814184310000000 0x0303807000000000 0x0030380700000000

def z579 : W := mkw 0xd017ff92443a2481 0x3d017ff92443a248 0x0007ff00003e0000 0x20007ff00003e000

def z580 : W := mkw 0xd417ff9244ad8000 0x7d417ff9244ad800 0x0007ff00003fc000 0x30007ff00003fc00

def z581 : W := mkw 0x0140002100000000 0x0014000210000000 0x0b4000f1c0000004 0x00b4000f1c000000

def z582 : W := mkw 0x4006d8da043a3681 0x04006d8da043a368 0xe007f8fe003e3f88 0x2e007f8fe003e3f8

def z583 : W := mkw 0x1d7d3f86d7f5e1b4 0x51d7d3f86d7f5e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z584 : W := mkw 0x1d712e0017a58000 0x41d712e0017a5800 0x0cfc7f000ff1c002 0xd0cfc7f000ff1c00

def z585 : W := mkw 0x428658ca2c383281 0x0428658ca2c38328 0xac84788e0c30238a 0x8ac84788e0c30238

def z586 : W := mkw 0xd017ff9244b0e094 0x3d017ff9244b0e09 0x0007ff000031c000 0x10007ff000031c00

def z587 : W := mkw 0x200c11efc0507bf4 0x9200c11efc0507bf 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z588 : W := mkw 0x814585b140122400 0x0814585b14012240 0xcf4787f1f03e3c07 0x2cf4787f1f03e3c0

def z589 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c4407000231c002 0x50c4407000231c00

def z590 : W := mkw 0x4286d8da04302080 0x04286d8da0430208 0xaf87f8fe0c30238a 0x8af87f8fe0c30238

def z591 : W := mkw 0x0000010040004010 0x0000001004000401 0x10400701c201c074 0x510400701c201c07

def z592 : W := mkw 0xfbffffffc4e081a4 0x3fbffffffc4e081a 0x2bffffffcdc0038c 0x82bffffffcdc0038

def z593 : W := mkw 0xfbe7dcfb2c3a3681 0x2fbe7dcfb2c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z594 : W := mkw 0x00143b8244b0e094 0x100143b8244b0e09 0x9c447f81c231e076 0x59c447f81c231e07

def z595 : W := mkw 0x9ff7efb17fad8000 0x49ff7efb17fad800 0x0ffffff1ffffc007 0xf0ffffff1ffffc00

def z596 : W := mkw 0x2008002580400960 0x8200800258040096 0x10000001c0000074 0x010000001c000007

def z597 : W := mkw 0xfbffffffeda88000 0x7fbffffffeda8800 0x0bffffffcdc0000c 0x80bffffffcdc0000

def z598 : W := mkw 0x001c2384c0d0e134 0x1001c2384c0d0e13 0x9c7c0781c3f1e076 0x59c7c0781c3f1e07

def z599 : W := mkw 0x800481b140000000 0x0800481b14000000 0x000000f1c0000004 0x0000000f1c000000

def z600 : W := mkw 0x814585b152000840 0x0814585b15200084 0xdf4787f1f2003c77 0x4df4787f1f2003c7

def z601 : W := mkw 0x001c3386c0d0e1b4 0x1001c3386c0d0e1b 0xb078078fc3c1e3fc 0x5b078078fc3c1e3f

def z602 : W := mkw 0x0008000480400120 0x0000800048040012 0xb000008fc00023fc 0x0b000008fc00023f

def z603 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xe08078fe0c003f88 0x8e08078fe0c003f8

def z604 : W := mkw 0x628ed8ffac7a3fe1 0x8628ed8ffac7a3fe 0xff87f8fffc3e3fff 0xaff87f8fffc3e3ff

def z605 : W := mkw 0x5bf7f6da00000000 0x05bf7f6da0000000 0x0bfffffe00000008 0x00bfffffe0000000

def z606 : W := mkw 0x2968002580000000 0x0296800258000000 0x00780001c0000004 0x000780001c000000

def z607 : W := mkw 0x1d792704d3c5c134 0x51d792704d3c5c13 0x10780701c3c1c074 0x510780701c3c1c07

def z608 : W := mkw 0x3ffb6e25bfed8960 0xc3ffb6e25bfed896 0x1fffff01ffffc077 0xf1fffff01ffffc07

def z609 : W := mkw 0x814481b152126c52 0x0814481b152126c5 0xdf4000f1f2003c77 0x4df4000f1f2003c7

def z610 : W := mkw 0x1ffb6e04bfed8120 0x41ffb6e04bfed812 0xbfffff8fffffe3ff 0xfbfffff8fffffe3f

def z611 : W := mkw 0x2968006d93401b60 0x82968006d93401b6 0xf07800ffc3c03ffc 0x4f07800ffc3c03ff

def z612 : W := mkw 0x0be000483b001200 0x00be000483b00120 0xeff800fe3fc03f8b 0xceff800fe3fc03f8

def z613 : W := mkw 0x0be000003b000000 0x00be000003b00000 0x0300000030000001 0x0030000003000000

def z614 : W := mkw 0x4286d8da2c281281 0x04286d8da2c28128 0x2b87f8fe0c000388 0x82b87f8fe0c00038

def z615 : W := mkw 0x141f7f86c4fde1b4 0x5141f7f86c4fde1b 0xbcffff8fcfffe3fe 0xfbcffff8fcfffe3f

def z616 : W := mkw 0x5417fe9204bfa481 0x45417fe9204bfa48 0x0007ff00003fc000 0x30007ff00003fc00

def z617 : W := mkw 0x000c1986c47061b4 0x1000c1986c47061b 0xbc84788fcc3023fe 0x8bc84788fcc3023f

def z618 : W := mkw 0x2008006d80000000 0x02008006d8000000 0x000000ffc000000c 0x0000000ffc000000

def z619 : W := mkw 0x0545058052156010 0x0054505805215601 0x9f478781f23fe077 0x79f478781f23fe07

def z620 : W := mkw 0x4286d0da280a1601 0x04286d0da280a160 0x4b87f8fe300e1c09 0x24b87f8fe300e1c0

def z621 : W := mkw 0x8141052140000000 0x0814105214000000 0x00400701c0000004 0x000400701c000000

def z622 : W := mkw 0x0be248003f280000 0x00be248003f28000 0x0ffff8003ffe0003 0xe0ffff8003ffe000

def z623 : W := mkw 0x028658822c382080 0x0028658822c38208 0xaf87f88e3c3e238b 0xaaf87f88e3c3e238

def z624 : W := mkw 0x0541040012176c52 0x00541040012176c5 0xdf478700323ffc73 0x7df478700323ffc7

def z625 : W := mkw 0x0404809012176c52 0x00404809012176c5 0xdf0780f0323ffc73 0x7df0780f0323ffc7

def z626 : W := mkw 0x0004809000122400 0x0000480900012240 0xc00000f000003c00 0x0c00000f000003c0

def z627 : W := mkw 0x0004188204302080 0x0000418820430208 0x0004780000300000 0x0000478000030000

def z628 : W := mkw 0x854585b140176412 0x0854585b14017641 0x0b4787f1c03fc004 0x30b4787f1c03fc00

def z629 : W := mkw 0x2aa0004829001200 0x82aa000482900120 0x0000000000000000 0x0000000000000000

def z630 : W := mkw 0x2be000693b001a40 0x82be000693b001a4 0xef8000fe3c003f8b 0x8ef8000fe3c003f8

def z631 : W := mkw 0x800481b140126c52 0x0800481b140126c5 0xdf0780f1f03e3c77 0x2df0780f1f03e3c7

def z632 : W := mkw 0x8000803100020c42 0x08000803100020c4 0x4000007000001c00 0x04000007000001c0

def z633 : W := mkw 0x000c1886847021a0 0x0000c1886847021a 0xbcfc788fcff023fe 0xcbcfc788fcff023f

def z634 : W := mkw 0x4282584a2c3a3681 0x04282584a2c3a368 0xe480780e3c3e3f8b 0xae480780e3c3e3f8

def z635 : W := mkw 0x8fe585b17b176c52 0x08fe585b17b176c5 0xdfff87f1fffffc77 0xfdfff87f1fffffc7

def z636 : W := mkw 0x5ff37e4a3fad9281 0x45ff37e4a3fad928 0x2fffff0e3fffc38b 0xf2fffff0e3fffc38

def z637 : W := mkw 0x4006d892043a2481 0x04006d892043a248 0xcf07f8f0303e3c03 0x2cf07f8f0303e3c0

def z638 : W := mkw 0xb97da7b5c0000000 0x3b97da7b5c000000 0x0b7f87f1c0000004 0x00b7f87f1c000000

def z639 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x0307ff00303fc001 0x30307ff00303fc00

def z640 : W := mkw 0x001c3b86c4b0e094 0x1001c3b86c4b0e09 0x08fc7f8fc031c00c 0x108fc7f8fc031c00

def z641 : W := mkw 0xc7c7dcfb3e3f3ec3 0x0c7c7dcfb3e3f3ec 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z642 : W := mkw 0x6be6d8fb3f3a3ec1 0x86be6d8fb3f3a3ec 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z643 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0x30f8000fcfc003fc 0xc30f8000fcfc003f

def z644 : W := mkw 0xffffffffc4ad8000 0x7ffffffffc4ad800 0x0bffffffc03fc00c 0x30bffffffc03fc00

def z645 : W := mkw 0x5fffffdefffff7b5 0x55fffffdefffff7b 0xffffffffffffffff 0xffffffffffffffff

def z646 : W := mkw 0x0004188204f0e1b4 0x00004188204f0e1b 0xbc84788e0ff1e3fa 0xdbc84788e0ff1e3f

def z647 : W := mkw 0x1ff76f807fbde010 0x41ff76f807fbde01 0x9fffff81ffffe077 0xf9fffff81ffffe07

def z648 : W := mkw 0x4286d8da2cfaf7b5 0x04286d8da2cfaf7b 0xff87f8fe3ffffffb 0xfff87f8fe3ffffff

def z649 : W := mkw 0x8000012140004852 0x0800001214000485 0x10000001c0000074 0x010000001c000007

def z650 : W := mkw 0x0000000012000840 0x0000000001200084 0xd400000032003c73 0x4d400000032003c7

def z651 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0x4307f870303e1c01 0x24307f870303e1c0

def z652 : W := mkw 0x8541853152074c52 0x08541853152074c5 0x53438771f20fdc75 0x753438771f20fdc7

def z653 : W := mkw 0x0000000000401b60 0x80000000000401b6 0xf000000000003ff0 0x0f000000000003ff

def z654 : W := mkw 0x015c3ba7d6f0e9f4 0x1015c3ba7d6f0e9f 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z655 : W := mkw 0x3ffb6e6dbfad8000 0x43ffb6e6dbfad800 0x0fffffffffffc00f 0xf0fffffffffffc00

def z656 : W := mkw 0x854585b152054852 0x0854585b15205485 0x1b4787f1c201c074 0x51b4787f1c201c07

def z657 : W := mkw 0x1eb26a003fad8000 0x41eb26a003fad800 0x04b878003fffc003 0xf04b878003fffc00

def z658 : W := mkw 0x814585b140106010 0x0814585b14010601 0x9f4787f1c231e076 0x59f4787f1c231e07

def z659 : W := mkw 0x2be000693b401b60 0x82be000693b401b6 0xf70000703fc03ff3 0xcf70000703fc03ff

def z660 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0x107c7f01c3f1c074 0x5107c7f01c3f1c07

def z661 : W := mkw 0x9557efb156bfec52 0x49557efb156bfec5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z662 : W := mkw 0x1ff7ee903fbfa400 0x41ff7ee903fbfa40 0xcffffff03ffffc03 0xfcffffff03ffffc0

def z663 : W := mkw 0x2bec18efbf703be0 0x82bec18efbf703be 0xfffc78fffff03fff 0xcfffc78fffff03ff

def z664 : W := mkw 0x5ff3ee583faf9601 0x45ff3ee583faf960 0x4fffff703fffdc03 0xf4fffff703fffdc0

def z665 : W := mkw 0x8401841000070402 0x0840184100007040 0x00038000000e0000 0x200038000000e000

def z666 : W := mkw 0x0140000012000000 0x0014000001200000 0x0f40000032000003 0x40f4000003200000

def z667 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c400081c2002076 0x49c400081c200207

def z668 : W := mkw 0x0be000213b000840 0x00be000213b00084 0xdff800f1ffc03c77 0xcdff800f1ffc03c7

def z669 : W := mkw 0xabed85fdc0000000 0x0abed85fdc000000 0x0bff87ffc000000c 0x00bff87ffc000000

def z670 : W := mkw 0xad6d85b5d3576d72 0x8ad6d85b5d3576d7 0xdf7f87f1f3fffc77 0x7df7f87f1f3fffc7

def z671 : W := mkw 0x5ff7fe923fbfa481 0x45ff7fe923fbfa48 0x0fffff003fffc003 0xf0fffff003fffc00

def z672 : W := mkw 0x429e7bceecf8f3b5 0x1429e7bceecf8f3b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z673 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x00f87f000fc1c000 0xd00f87f000fc1c00

def z674 : W := mkw 0x4286d8da2c280000 0x04286d8da2c28000 0x0f87f8fe3c3e000b 0xa0f87f8fe3c3e000

def z675 : W := mkw 0x0004118240106094 0x1000411824010609 0x0000000000000000 0x0000000000000000

def z676 : W := mkw 0x14177f8244bde094 0x514177f8244bde09 0x0007ff00003fc000 0x30007ff00003fc00

def z677 : W := mkw 0x2bfc3befc4f0e1b4 0x12bfc3befc4f0e1b 0xbffc7fffcff1e3fe 0xdbffc7fffcff1e3f

def z678 : W := mkw 0x0401040000050000 0x0040104000005000 0x00078700003fc000 0x300078700003fc00

def z679 : W := mkw 0x00102a0004a08000 0x000102a0004a0800 0x00b878000dc00000 0x800b878000dc0000

def z680 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0x53780071f3c01c75 0x453780071f3c01c7

def z681 : W := mkw 0x001c3b86c4302080 0x1001c3b86c430208 0xacfc7f8fcc30238e 0x8acfc7f8fcc30238

def z682 : W := mkw 0x000c1186c05061b4 0x1000c1186c05061b 0xbcf8008fcfc023fe 0xcbcf8008fcfc023f

def z683 : W := mkw 0xb9792725c0c0c134 0x3b9792725c0c0c13 0x10780701c3c1c074 0x510780701c3c1c07

def z684 : W := mkw 0x1ff126003b858000 0x41ff126003b85800 0x0ff807003fc1c003 0xd0ff807003fc1c00

def z685 : W := mkw 0x1fe34c003f2d0000 0x41fe34c003f2d000 0x0f87f8003c3e0003 0xa0f87f8003c3e000

def z686 : W := mkw 0x1ab26a002da88000 0x41ab26a002da8800 0x0fbff8003dfe0003 0xa0fbff8003dfe000

def z687 : W := mkw 0x15536e0016ad8000 0x415536e0016ad800 0x0f47ff00323fc003 0x70f47ff00323fc00

def z688 : W := mkw 0x854585b152050000 0x0854585b15205000 0x0f4787f1f23fc007 0x70f4787f1f23fc00

def z689 : W := mkw 0x4282584a2c281281 0x04282584a2c28128 0x2f87f80e3c3e038b 0xa2f87f80e3c3e038

def z690 : W := mkw 0x000000003b001a40 0x8000000003b001a4 0x4000000030001c01 0x04000000030001c0

def z691 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0x63b8007e3dc01f89 0x863b8007e3dc01f8

def z692 : W := mkw 0x1fe344003b0d0000 0x41fe344003b0d000 0x0f478700323fc003 0x70f478700323fc00

def z693 : W := mkw 0xffe3c4793b0d0000 0x6ffe3c4793b0d000 0x03038070300e0001 0x203038070300e000

def z694 : W := mkw 0x00143b8244b0e094 0x100143b8244b0e09 0xac847f8e0c31e38a 0x9ac847f8e0c31e38

def z695 : W := mkw 0x2bf83a6fbfe09be4 0x92bf83a6fbfe09be 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z696 : W := mkw 0x8401050040054012 0x0840105004005401 0x000007000001c000 0x1000007000001c00

def z697 : W := mkw 0x9ff36f217fadc852 0x49ff36f217fadc85 0x1fffff01ffffc077 0xf1fffff01ffffc07

def z698 : W := mkw 0x800481b140126c52 0x0800481b140126c5 0xdc4407f1c231fc76 0x5dc4407f1c231fc7

def z699 : W := mkw 0xbbf9276dc0000000 0x3bbf9276dc000000 0x0bf807ffc000000c 0x00bf807ffc000000

def z700 : W := mkw 0x00080004bb401b60 0x800080004bb401b6 0xfcf8008fffc03fff 0xcfcf8008fffc03ff

def z701 : W := mkw 0x0002480004280000 0x0000248000428000 0x0007f800003e0000 0x20007f800003e000

def z702 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0x43078770303fdc01 0x343078770303fdc0

def z703 : W := mkw 0xebec91fffb401b60 0xbebec91fffb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z704 : W := mkw 0x2fe8006dbb577f72 0x82fe8006dbb577f7 0xfff800ffffffffff 0xffff800fffffffff

def z705 : W := mkw 0xc687ddda6c3f7693 0x0c687ddda6c3f769 0xef87fffe3c3fff8b 0xbef87fffe3c3fff8

def z706 : W := mkw 0xbd7da7b5d2176c52 0x3bd7da7b5d2176c5 0xdf7f87f1f23ffc77 0x7df7f87f1f23ffc7

def z707 : W := mkw 0x0541042112176c52 0x00541042112176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z708 : W := mkw 0x000c9196c05265b4 0x1000c9196c05265b 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z709 : W := mkw 0x7bea406dbb401b60 0xa7bea406dbb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z710 : W := mkw 0x2bfc33effb507b70 0x92bfc33effb507b7 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z711 : W := mkw 0x0002400000000000 0x0000240000000000 0x0007f80000000000 0x00007f8000000000

def z712 : W := mkw 0x3bfb662580000000 0x03bfb66258000000 0x0bffff01c0000004 0x00bffff01c000000

def z713 : W := mkw 0x85458db1563f6cd3 0x085458db1563f6cd 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z714 : W := mkw 0xfbfbf67f80000000 0x3fbfbf67f8000000 0x0bfbf8ffc000000c 0x00bfbf8ffc000000

def z715 : W := mkw 0x696ed8b7977a2de1 0x8696ed8b7977a2de 0x107ff801c3fe0074 0x6107ff801c3fe007

def z716 : W := mkw 0xfbfff7ffe9401320 0xbfbfff7ffe940132 0xeffffffffdc03f8f 0x8effffffffdc03f8

def z717 : W := mkw 0x6beed0ffbb523f60 0x86beed0ffbb523f6 0xfffff8fffffe3fff 0xefffff8fffffe3ff

def z718 : W := mkw 0x1d7d3786d3858000 0x51d7d3786d385800 0x08fc7f8fc3c1c00c 0x508fc7f8fc3c1c00

def z719 : W := mkw 0x2aa8084cade093a4 0x82aa8084cade093a 0x20b8000e0dc00388 0x820b8000e0dc0038

def z720 : W := mkw 0x3bfa626dbb401b60 0x83bfa626dbb401b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z721 : W := mkw 0x2aa8084cadf0f3b4 0x82aa8084cadf0f3b 0xb4b8000e0ff1e3fa 0xdb4b8000e0ff1e3f

def z722 : W := mkw 0xfabff7dee9401320 0xbfabff7dee940132 0x20bfff0e0dc00388 0x820bfff0e0dc0038

def z723 : W := mkw 0x855db7b7d2d7ed76 0x1855db7b7d2d7ed7 0xdffffffff3fffc7f 0x7dffffffff3fffc7

def z724 : W := mkw 0x2bfc33effb001a40 0x92bfc33effb001a4 0x4bfc7ffff0001c0d 0x04bfc7ffff0001c0

def z725 : W := mkw 0x001c3386c0404134 0x1001c3386c040413 0x18fc7f8fc000007c 0x018fc7f8fc000007

def z726 : W := mkw 0x000008003fa88000 0x4000008003fa8800 0x040000003fc00003 0xc040000003fc0000

def z727 : W := mkw 0x7aba724e80000000 0x37aba724e8000000 0x08f8788fc000000c 0x008f8788fc000000

def z728 : W := mkw 0xfbfff7ffe8080000 0x3fbfff7ffe808000 0x0bfffffff00e000d 0x20bfffffff00e000

def z729 : W := mkw 0x40049892043a2481 0x040049892043a248 0x00000000003e0000 0x200000000003e000

def z730 : W := mkw 0x040008003fad8840 0x4040008003fad884 0xd40000003ffffc73 0xfd40000003ffffc7

def z731 : W := mkw 0x068248003fad8000 0x4068248003fad800 0x070380003fffc003 0xf070380003fffc00

def z732 : W := mkw 0x1d71260013858000 0x41d7126001385800 0x08fc7f0003c1c000 0x508fc7f0003c1c00

def z733 : W := mkw 0xfbfff7ffd2122c40 0x3fbfff7ffd2122c4 0xdffffffff23e3c7f 0x6dffffffff23e3c7

def z734 : W := mkw 0x7eba724e92176c52 0x37eba724e92176c5 0xd4b8780e323ffc7b 0x7d4b8780e323ffc7

def z735 : W := mkw 0x814585b140126410 0x0814585b14012641 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z736 : W := mkw 0xbd792f25ffad8000 0x7bd792f25ffad800 0x04780701ffffc007 0xf04780701ffffc00

def z737 : W := mkw 0x400490da00000000 0x0400490da0000000 0x088478fe00000008 0x0088478fe0000000

def z738 : W := mkw 0xfffff7ffd2576d72 0x3fffff7ffd2576d7 0xffffffffffffffff 0xffffffffffffffff

def z739 : W := mkw 0x1d712e0017a58000 0x41d712e0017a5800 0x047807000ff1c002 0xd047807000ff1c00

def z740 : W := mkw 0x3ffb666dbbc59b60 0xc3ffb666dbbc59b6 0xffffffffffc1ffff 0xdffffffffffc1fff

def z741 : W := mkw 0xf017f7fb40000000 0x3f017f7fb4000000 0x0007ff7000000000 0x00007ff700000000

def z742 : W := mkw 0xfabb774ec0000000 0x3fabb774ec000000 0x00b87f0e00000008 0x000b87f0e0000000

def z743 : W := mkw 0xf977f7b340000000 0x3f977f7b34000000 0x0007ff0000000000 0x00007ff000000000

def z744 : W := mkw 0xd417ff9244b7e496 0x3d417ff9244b7e49 0x0007ff00003fc000 0x30007ff00003fc00

def z745 : W := mkw 0x00182b04c4e0c134 0x100182b04c4e0c13 0x14780701cff1c076 0xd14780701cff1c07

def z746 : W := mkw 0x001c3386c0c0c134 0x1001c3386c0c0c13 0xbcfc7f8fcfc1e3fe 0xdbcfc7f8fcfc1e3f

def z747 : W := mkw 0x4286d09200000000 0x04286d0920000000 0x0b87f80000000000 0x00b87f8000000000

def z748 : W := mkw 0x2be8006d92400960 0x02be8006d9240096 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z749 : W := mkw 0xfbfff7ffd3400960 0xbfbfff7ffd340096 0xdffffffff3c03c7f 0x4dffffffff3c03c7

def z750 : W := mkw 0x040008003f3f3681 0x4040008003f3f368 0xe40000003c3e3f83 0xae40000003c3e3f8

def z751 : W := mkw 0xfbfff7ffd2401b60 0xbfbfff7ffd2401b6 0xfffffffff2003fff 0x4fffffffff2003ff

def z752 : W := mkw 0x9ab6ebb16dbaec52 0x49ab6ebb16dbaec5 0xd0b878f1cdc03c74 0x8d0b878f1cdc03c7

def z753 : W := mkw 0xc7c35d6b7e2d5ad3 0x0c7c35d6b7e2d5ad 0x30c07f0fce01c3fc 0xd30c07f0fce01c3f

def z754 : W := mkw 0x429ae35ce8cad735 0x1429ae35ce8cad73 0x537b8771f3cfdc75 0x7537b8771f3cfdc7

def z755 : W := mkw 0xfbfff7ffe8081201 0x3fbfff7ffe808120 0x0bffffffc000000c 0x00bffffffc000000

def z756 : W := mkw 0xfabef3dec0000000 0x3fabef3dec000000 0x00b8780e00000008 0x000b8780e0000000

def z757 : W := mkw 0xafe9046dbb451b62 0x8afe9046dbb451b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z758 : W := mkw 0xf41ff7ffc0176c52 0x3f41ff7ffc0176c5 0xd007ffffc03ffc7c 0x3d007ffffc03ffc7

def z759 : W := mkw 0x4286d0da00123681 0x04286d0da0012368 0xef87f8fe303e3f8b 0x2ef87f8fe303e3f8

def z760 : W := mkw 0x028008482cf0f3b4 0x0028008482cf0f3b 0xff8000fe3ff1fffb 0xdff8000fe3ff1fff

def z761 : W := mkw 0xffe3c4793b0d1a40 0xeffe3c4793b0d1a4 0x43038070300e1c01 0x243038070300e1c0

def z762 : W := mkw 0x040008003fbffed3 0x4040008003fbffed 0xf40000003ffffff3 0xff40000003ffffff

def z763 : W := mkw 0x1ff366003b050000 0x01ff366003b05000 0x0fffff003fffc003 0xf0fffff003fffc00

def z764 : W := mkw 0x028658ca2c383280 0x0028658ca2c38328 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z765 : W := mkw 0x040008003fffedf6 0x4040008003fffedf 0xf40000003ffffff3 0xff40000003ffffff

def z766 : W := mkw 0x0004098044b0e094 0x00004098044b0e09 0x000407000031c000 0x1000407000031c00

def z767 : W := mkw 0xfbf7e7f940000000 0x2fbf7e7f94000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z768 : W := mkw 0x428ed1dec05061b4 0x1428ed1dec05061b 0xbb87f8ffc00023fc 0x0bb87f8ffc00023f

def z769 : W := mkw 0x7aba724ea8001200 0x37aba724ea800120 0xefb878fe3c003f8b 0x8efb878fe3c003f8

def z770 : W := mkw 0xfffff7fffb0f0c42 0x7fffff7fffb0f0c4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z771 : W := mkw 0x000008002c280000 0x0000008002c28000 0x0f0780003c3e0003 0xa0f0780003c3e000

def z772 : W := mkw 0xfffff7ffd3858000 0x7fffff7ffd385800 0x0ffffffff3ffc00f 0x70ffffffff3ffc00

def z773 : W := mkw 0x1d712e0017a58000 0x41d712e0017a5800 0x0fffff003fffc003 0xf0fffff003fffc00

def z774 : W := mkw 0x5bf7f6da3b001200 0x05bf7f6da3b00120 0xeffffffe3fc03f8b 0xceffffffe3fc03f8

def z775 : W := mkw 0x7abef2de80123681 0x37abef2de8012368 0xe0b878fe00003f88 0x0e0b878fe00003f8

def z776 : W := mkw 0x000488902c3a2400 0x0000488902c3a240 0xcf0780f03c3e3c03 0xacf0780f03c3e3c0

def z777 : W := mkw 0x1d736e0017ad8000 0x41d736e0017ad800 0x0cffff000fffc002 0xf0cffff000fffc00

def z778 : W := mkw 0x29680825bf7a3fe1 0x829680825bf7a3fe 0xf4780001fffe3ff7 0xef4780001fffe3ff

def z779 : W := mkw 0x9417e79040176412 0x09417e7904017641 0x0007ff00003fc000 0x30007ff00003fc00

def z780 : W := mkw 0xfbfff7ffd2000840 0x3fbfff7ffd200084 0x4bfffffff0001c0d 0x04bfffffff0001c0

def z781 : W := mkw 0xb97d37a7d3400960 0xbb97d37a7d340096 0xbcfc7f8fcfc023fe 0xcbcfc7f8fcfc023f

def z782 : W := mkw 0xe28ed1ffc0000000 0x3e28ed1ffc000000 0x008078ffc000000c 0x0008078ffc000000

def z783 : W := mkw 0x0004098044b0e010 0x00004098044b0e01 0x9c440781cff1e076 0xd9c440781cff1e07

def z784 : W := mkw 0x3d792725d3c5c974 0xd3d792725d3c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z785 : W := mkw 0x054505a152156850 0x0054505a15215685 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z786 : W := mkw 0x9bf3e63100000000 0x09bf3e6310000000 0x0bffff7000000000 0x00bffff700000000

def z787 : W := mkw 0x4286d8da2c281200 0x04286d8da2c28120 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z788 : W := mkw 0x1017778240000000 0x1101777824000000 0x0007ff0000000000 0x00007ff000000000

def z789 : W := mkw 0xfbfff7ffc0126412 0x3fbfff7ffc012641 0x0bffffffc000000c 0x00bffffffc000000

def z790 : W := mkw 0x901d3786c0000000 0x3901d3786c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z791 : W := mkw 0x814595b340000000 0x0814595b34000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z792 : W := mkw 0x7aba726f80000000 0x37aba726f8000000 0x00b878ffc000000c 0x000b878ffc000000

def z793 : W := mkw 0x0282400028080000 0x0028240002808000 0x0b87f800300e0001 0x20b87f800300e000

def z794 : W := mkw 0xfff7f7fb52176c52 0x3fff7f7fb52176c5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z795 : W := mkw 0x428ed1dec0000000 0x1428ed1dec000000 0x0b87f8ffc000000c 0x00b87f8ffc000000

def z796 : W := mkw 0x4286d0da281a3681 0x04286d0da281a368 0xeb87f8fe300e3f89 0x2eb87f8fe300e3f8

def z797 : W := mkw 0x3ffb666d93c58960 0xc3ffb666d93c5896 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z798 : W := mkw 0xfabaf27f80000000 0x3fabaf27f8000000 0x00b8787e00000008 0x000b8787e0000000

def z799 : W := mkw 0x1971260000000000 0x0197126000000000 0x08fc7f0000000000 0x008fc7f000000000

def z800 : W := mkw 0x4286d0da280a1601 0x04286d0da280a160 0xef87f8fe3c0e3f8b 0xaef87f8fe3c0e3f8

def z801 : W := mkw 0xbbfb6725fb400960 0xbbbfb6725fb40096 0x1fffff01ffc00077 0xc1fffff01ffc0007

def z802 : W := mkw 0xb9792f25ec3a3681 0x3b9792f25ec3a368 0xe4780701fc3e3f87 0xae4780701fc3e3f8

def z803 : W := mkw 0x4282c8582cfaf7b5 0x04282c8582cfaf7b 0xf70380703ffffff3 0xff70380703ffffff

def z804 : W := mkw 0x2bf43beb7fb0fad4 0x92bf43beb7fb0fad 0x43047f703031dc01 0x143047f703031dc0

def z805 : W := mkw 0xfbfff7ffd3401b60 0xbfbfff7ffd3401b6 0xfbffffffc3c03ffc 0x4fbffffffc3c03ff

def z806 : W := mkw 0xfffff7ffd2070c42 0x3fffff7ffd2070c4 0xdffffffff20e3c7f 0x6dffffffff20e3c7

def z807 : W := mkw 0x1ff36e003fad9281 0x41ff36e003fad928 0x2fffff003fffc383 0xf2fffff003fffc38

def z808 : W := mkw 0x1fe34c003ffde1b4 0x41fe34c003ffde1b 0xb70380003fffe3f3 0xfb70380003fffe3f

def z809 : W := mkw 0x001cb396c0000000 0x1001cb396c000000 0x0bffffffc000000c 0x00bffffffc000000

def z810 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xefc7fffe3e3fff8b 0xfefc7fffe3e3fff8

def z811 : W := mkw 0x854595b352176c52 0x0854595b352176c5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z812 : W := mkw 0x040008003fbde010 0x4040008003fbde01 0x940000003fffe073 0xf940000003fffe07

def z813 : W := mkw 0x2ab8324e80000000 0x12ab8324e8000000 0x00b8780e00000008 0x000b8780e0000000

def z814 : W := mkw 0x2fe008693fad9a40 0xc2fe008693fad9a4 0x470000703fffdc03 0xf470000703fffdc0

def z815 : W := mkw 0x05410c0016f5e1b4 0x005410c0016f5e1b 0xbf4787003fffe3f3 0xfbf4787003fffe3f

def z816 : W := mkw 0x628a504e80000000 0x3628a504e8000000 0x0080780e00000008 0x00080780e0000000

def z817 : W := mkw 0x000008002df0f3b4 0x8000008002df0f3b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z818 : W := mkw 0x5bf3764a00000000 0x05bf3764a0000000 0x0bffff0e00000008 0x00bffff0e0000000

def z819 : W := mkw 0xbff36e213fad8000 0x6bff36e213fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z820 : W := mkw 0x01480025bb401b60 0x801480025bb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z821 : W := mkw 0x3ffb666d92050840 0x03ffb666d9205084 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z822 : W := mkw 0x7aba726f80401b60 0xb7aba726f80401b6 0xf0b878ffc0003ffc 0x0f0b878ffc0003ff

def z823 : W := mkw 0x428650ca00000000 0x0428650ca0000000 0x0884788e00000008 0x00884788e0000000

def z824 : W := mkw 0xbfffe7b5d2176c52 0x3bfffe7b5d2176c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z825 : W := mkw 0xfbfff7ffd3400960 0xbfbfff7ffd340096 0xbfffffffcfc023fe 0xcbfffffffcfc023f

def z826 : W := mkw 0x400498da04323681 0x0400498da0432368 0xe40000fe0c303f8a 0x8e40000fe0c303f8

def z827 : W := mkw 0x001c3386c0106010 0x1001c3386c010601 0x98fc7f8fc000207c 0x098fc7f8fc000207

def z828 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x00bc7f0e00000008 0x000bc7f0e0000000

def z829 : W := mkw 0xfbfff7ffc0000840 0x3fbfff7ffc000084 0xdbffffffc0003c7c 0x0dbffffffc0003c7

def z830 : W := mkw 0xfffbf67f92070c42 0x3fffbf67f92070c4 0x43bbf87e300e1c09 0x243bbf87e300e1c0

def z831 : W := mkw 0x0008080484e081a4 0x00008080484e081a 0x20b8000e0dc00388 0x820b8000e0dc0038

def z832 : W := mkw 0xc3c7d4fb00000000 0x0c3c7d4fb0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z833 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x03bbf8ffc000000c 0x003bbf8ffc000000

def z834 : W := mkw 0xfffff7ffd3576d72 0xbfffff7ffd3576d7 0xdffffffff3fffc7f 0x7dffffffff3fffc7

def z835 : W := mkw 0x1ff3660013858000 0x41ff366001385800 0x0fffff0033ffc003 0x70fffff0033ffc00

def z836 : W := mkw 0x0be008003fa88000 0x40be008003fa8800 0x0ff800003fc00003 0xc0ff800003fc0000

def z837 : W := mkw 0x06926a003fad8000 0x406926a003fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z838 : W := mkw 0x3aba7a4eade893a4 0xd3aba7a4eade893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z839 : W := mkw 0xfbfef3fffb401b60 0xbfbfef3fffb401b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z840 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x9cfc7f8fc200207e 0x49cfc7f8fc200207

def z841 : W := mkw 0x7bfe73efc0000000 0x37bfe73efc000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z842 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xb478078fcff1e3fe 0xdb478078fcff1e3f

def z843 : W := mkw 0x068008483fad9200 0x4068008483fad920 0xef8000fe3fffff8b 0xfef8000fe3fffff8

def z844 : W := mkw 0xfbfff7ffc0526df6 0x3fbfff7ffc0526df 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z845 : W := mkw 0xfbfff7ffe9401b60 0xbfbfff7ffe9401b6 0xfbffffffcdc03ffc 0x8fbffffffcdc03ff

def z846 : W := mkw 0x001c3386c05061b4 0x1001c3386c05061b 0xbcfc7f8fc231e3fe 0x5bcfc7f8fc231e3f

def z847 : W := mkw 0x4286d0da28123600 0x04286d0da2812360 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z848 : W := mkw 0xfffff7ffd2050842 0x3fffff7ffd205084 0x0bffffffc000000c 0x00bffffffc000000

def z849 : W := mkw 0x001c3386c05061b4 0x1001c3386c05061b 0xb0047f8fc00023fc 0x0b0047f8fc00023f

def z850 : W := mkw 0x0010220000000000 0x0001022000000000 0x0cfc7f000231c002 0x50cfc7f000231c00

def z851 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xb00000000dc023f0 0x8b00000000dc023f

def z852 : W := mkw 0xafed8dfdffffff72 0xcafed8dfdffffff7 0xffff87ffffffffff 0xfffff87fffffffff

def z853 : W := mkw 0x85451da3563568d2 0x085451da3563568d 0xbcc47f8fce31e3fe 0xdbcc47f8fce31e3f

def z854 : W := mkw 0x000409806c3a7691 0x0000409806c3a769 0xfc440781fe3ffff7 0xffc440781fe3ffff

def z855 : W := mkw 0x9bf3672140000000 0x09bf367214000000 0x0bffff01c0000004 0x00bffff01c000000

def z856 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xe383f8fe3c0e3f89 0xae383f8fe3c0e3f8

def z857 : W := mkw 0xfbfff7ffc0400120 0x3fbfff7ffc040012 0xbbffffffc00023fc 0x0bbffffffc00023f

def z858 : W := mkw 0xc014b39240000000 0x3c014b3924000000 0x00047f0000000000 0x000047f000000000

def z859 : W := mkw 0x9bf7e79040000000 0x09bf7e7904000000 0x0bffff0000000000 0x00bffff000000000

def z860 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x00ffff0fc000000c 0x000ffff0fc000000

def z861 : W := mkw 0x1fef5586fb5d61b4 0x51fef5586fb5d61b 0xb303808ff00e23fd 0x2b303808ff00e23f

def z862 : W := mkw 0xd157f79240000000 0x3d157f7924000000 0x0b47ff0000000000 0x00b47ff000000000

def z863 : W := mkw 0x014008213e3a3ec1 0x0014008213e3a3ec 0xff4000f1fe3e3ff7 0xeff4000f1fe3e3ff

def z864 : W := mkw 0x001c3386c0506130 0x1001c3386c050613 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z865 : W := mkw 0xfbfbe67d80000000 0x2fbfbe67d8000000 0x0bffffffc000000c 0x00bffffffc000000

def z866 : W := mkw 0x1bf7e69000122400 0x01bf7e6900012240 0xcffffff0303e3c03 0x2cffffff0303e3c0

def z867 : W := mkw 0x1ff36e0017ad8000 0x41ff36e0017ad800 0x0bffff0003ffc000 0x70bffff0003ffc00

def z868 : W := mkw 0x1bfb660480400120 0x01bfb66048040012 0xbfffff8fcfc023fe 0xcbfffff8fcfc023f

def z869 : W := mkw 0xe40c99ffffad8000 0x7e40c99ffffad800 0x040000ffffffc00f 0xf040000ffffffc00

def z870 : W := mkw 0x040008002cbfb681 0x4040008002cbfb68 0xe40000003c3fff83 0xbe40000003c3fff8

def z871 : W := mkw 0xd41ff796c0176412 0x3d41ff796c017641 0x9cffff8fc23fe07e 0x79cffff8fc23fe07

def z872 : W := mkw 0x8015b79240000000 0x18015b7924000000 0x0007ff0000000000 0x00007ff000000000

def z873 : W := mkw 0x85458db17fffedf6 0x485458db17fffedf 0xff4787f1fffffff7 0xfff4787f1fffffff

def z874 : W := mkw 0xbbfb6725c0000000 0x3bbfb6725c000000 0x00f87f01c0000004 0x000f87f01c000000

def z875 : W := mkw 0x1bfb760680000000 0x11bfb76068000000 0x0bffff0e00000008 0x00bffff0e0000000

def z876 : W := mkw 0xf97ff7ffc0000000 0x3f97ff7ffc000000 0x007fffffc000000c 0x0007fffffc000000

def z877 : W := mkw 0xfaba736fc0000000 0x3faba736fc000000 0x00b8780fc000000c 0x000b8780fc000000

def z878 : W := mkw 0x0008180684f0e1b4 0x10008180684f0e1b 0xb400000e0ff1e3fa 0xdb400000e0ff1e3f

def z879 : W := mkw 0xbbffe7fdfb401b60 0x8bbffe7fdfb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z880 : W := mkw 0xfbfff7fffb507bf4 0xbfbfff7fffb507bf 0xffffffffffc03fff 0xcffffffffffc03ff

def z881 : W := mkw 0xfffff7ffd2176c52 0x3fffff7ffd2176c5 0x4bfffffff03fdc0d 0x34bfffffff03fdc0

def z882 : W := mkw 0x0bfc3386fb000000 0x10bfc3386fb00000 0x0ffc7f8fffc0000f 0xc0ffc7f8fffc0000

def z883 : W := mkw 0x3fe9046dbb451b60 0xc3fe9046dbb451b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z884 : W := mkw 0xdbf7f7da40000000 0x3dbf7f7da4000000 0x0bfffffe00000008 0x00bfffffe0000000

def z885 : W := mkw 0xfbfff7ffc0808000 0x3fbfff7ffc080800 0x0bffffffc3c1c00c 0x50bffffffc3c1c00

def z886 : W := mkw 0x7aba724e80c08124 0x37aba724e80c0812 0x00b8780e01c00008 0x000b8780e01c0000

def z887 : W := mkw 0xaead85dce9577732 0x8aead85dce957773 0x20bf870e0dffc388 0xb20bf870e0dffc38

def z888 : W := mkw 0x1ff36e003fad9a40 0xc1ff36e003fad9a4 0x4fffff003fffdc03 0xf4fffff003fffdc0

def z889 : W := mkw 0x040008003fbde094 0x4040008003fbde09 0x040000003fffc003 0xf040000003fffc00

def z890 : W := mkw 0x428248482c281281 0x0428248482c28128 0x200000000c000380 0x8200000000c00038

def z891 : W := mkw 0x1ff36e002dad8000 0x41ff36e002dad800 0x0bffff000dffc000 0xb0bffff000dffc00

def z892 : W := mkw 0x43c6d0fb00000000 0x043c6d0fb0000000 0x0bc7f8ffc000000c 0x00bc7f8ffc000000

def z893 : W := mkw 0xe01cb3ffc0000000 0x3e01cb3ffc000000 0x00047fffc000000c 0x000047fffc000000

def z894 : W := mkw 0xf97ff7b7c0000000 0x3f97ff7b7c000000 0x0b7ffff1c0000004 0x00b7ffff1c000000

def z895 : W := mkw 0x0400080016f5e1b4 0x00400080016f5e1b 0xb40000003fffe3f3 0xfb40000003fffe3f

def z896 : W := mkw 0x1d736e003fad8000 0x41d736e003fad800 0x047fff003fffc003 0xf047fff003fffc00

def z897 : W := mkw 0xfbfff7ffc00a0401 0x3fbfff7ffc00a040 0x0bffffffc00e000c 0x20bffffffc00e000

def z898 : W := mkw 0x1fff7786fb0d0000 0x51fff7786fb0d000 0x0bffff8ff00e000d 0x20bffff8ff00e000

def z899 : W := mkw 0x000008002c3a7691 0x0000008002c3a769 0xf40000003e3ffff3 0xff40000003e3ffff

def z900 : W := mkw 0x7aba724e80401320 0xb7aba724e8040132 0x20b8780e00000388 0x020b8780e0000038

def z901 : W := mkw 0x1d712e0017ad8000 0x41d712e0017ad800 0x0078070003ffc000 0x70078070003ffc00

def z902 : W := mkw 0x0404819052176c52 0x00404819052176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z903 : W := mkw 0x2968082597f0e9f4 0x82968082597f0e9f 0xb4780001cff1e3f6 0xdb4780001cff1e3f

def z904 : W := mkw 0x1fff7786d2156010 0x11fff7786d215601 0x9fffff8ff23fe07f 0x79fffff8ff23fe07

def z905 : W := mkw 0x0004889004f2e5b4 0x00004889004f2e5b 0xff0780f03ffffff3 0xfff0780f03ffffff

def z906 : W := mkw 0x07c008693e3f7ed3 0x007c008693e3f7ed 0xffc000fffe3fffff 0xfffc000fffe3ffff

def z907 : W := mkw 0x001c3b86c4e08120 0x1001c3b86c4e0812 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z908 : W := mkw 0xf01ff7dec0000000 0x3f01ff7dec000000 0x0007ff0e00000008 0x00007ff0e0000000

def z909 : W := mkw 0x04000800163f6cd3 0x004000800163f6cd 0xd4000000323ffc73 0x7d4000000323ffc7

def z910 : W := mkw 0xfbf7f7fb40000000 0x3fbf7f7fb4000000 0x0bffff7000000000 0x00bffff700000000

def z911 : W := mkw 0x3ff36e693fad8000 0x43ff36e693fad800 0x0fffff703fffc003 0xf0fffff703fffc00

def z912 : W := mkw 0x0000080004fae5b5 0x00000080004fae5b 0xb40000000fffe3f2 0xfb40000000fffe3f

def z913 : W := mkw 0x383c3386c0000000 0x3383c3386c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z914 : W := mkw 0x7ab2624800000000 0x27ab262480000000 0x00b8780000000000 0x000b878000000000

def z915 : W := mkw 0x000008003ffafff5 0x8000008003ffafff 0xf40000003ffffff3 0xff40000003ffffff

def z916 : W := mkw 0x2bf8326fbb401b60 0x92bf8326fbb401b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z917 : W := mkw 0xd157f7b340000000 0x3d157f7b34000000 0x0307ff7000000000 0x00307ff700000000

def z918 : W := mkw 0x0000080004302080 0x0000008000430208 0xac80008e0c30238a 0x8ac80008e0c30238

def z919 : W := mkw 0xfbe7d4fb3b001a40 0xafbe7d4fb3b001a4 0xef87f8fe3c003f8b 0x8ef87f8fe3c003f8

def z920 : W := mkw 0x0018320680000000 0x1001832068000000 0x08fc7f0e00000008 0x008fc7f0e0000000

def z921 : W := mkw 0x4286d0da00122400 0x04286d0da0012240 0x0b87f8fe003e0008 0x20b87f8fe003e000

def z922 : W := mkw 0x5016738240000000 0x3501673824000000 0x00047f0000000000 0x000047f000000000

def z923 : W := mkw 0x028008002c3a3681 0x0028008002c3a368 0xef8000003c3e3f83 0xaef8000003c3e3f8

def z924 : W := mkw 0x84058d9044bfe412 0x484058d9044bfe41 0x00078700003fc000 0x300078700003fc00

def z925 : W := mkw 0x1ff366003b0d0000 0x41ff366003b0d000 0x0fffff003fce0003 0xe0fffff003fce000

def z926 : W := mkw 0xd01ff796c0c0c134 0x3d01ff796c0c0c13 0x107fff01c3c1c074 0x5107fff01c3c1c07

def z927 : W := mkw 0xfffff7ffc0176c52 0x3fffff7ffc0176c5 0xdbffffffc03ffc7c 0x3dbffffffc03ffc7

def z928 : W := mkw 0x000008002da88000 0x4000008002da8800 0x040000003dfe0003 0xa040000003dfe000

def z929 : W := mkw 0xd977f79240000000 0x3d977f7924000000 0x007fff0000000000 0x0007fff000000000

def z930 : W := mkw 0x000008002cbaf695 0x0000008002cbaf69 0xe40000003c3fff83 0xbe40000003c3fff8

def z931 : W := mkw 0x29782b25fff0fbf4 0x929782b25fff0fbf 0xf4780701fff1fff7 0xdf4780701fff1fff

def z932 : W := mkw 0xfbe3cc7904f0e1b4 0x2fbe3cc7904f0e1b 0xb70380700ff1e3f2 0xdb70380700ff1e3f

def z933 : W := mkw 0x4282d05a00000000 0x04282d05a0000000 0x0383f87e00000008 0x00383f87e0000000

def z934 : W := mkw 0x7aba724e80000000 0x37aba724e8000000 0x0bbff80e00000008 0x00bbff80e0000000

def z935 : W := mkw 0x0004098044f0e1b4 0x00004098044f0e1b 0xb4000081cff1e3f6 0xdb4000081cff1e3f

def z936 : W := mkw 0x001c3386c0c0c134 0x1001c3386c0c0c13 0x107c7f01c3c1c074 0x5107c7f01c3c1c07

def z937 : W := mkw 0x000498922c3a3681 0x0000498922c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z938 : W := mkw 0x4286d0da28123681 0x04286d0da2812368 0xef87f8fe3c003f8b 0x8ef87f8fe3c003f8

def z939 : W := mkw 0xd017f7927b401b60 0xbd017f7927b401b6 0xf407ff003fc03ff3 0xcf407ff003fc03ff

def z940 : W := mkw 0x4002c8102c3a3681 0x04002c8102c3a368 0xe40380003c3e3f83 0xae40380003c3e3f8

def z941 : W := mkw 0x040008003f2d0000 0x4040008003f2d000 0x040000003c3e0003 0xa040000003c3e000

def z942 : W := mkw 0xfbfb766f80000000 0x3fbfb766f8000000 0x00b8780e00000008 0x000b8780e0000000

def z943 : W := mkw 0xfbfff7ffc1808000 0x7fbfff7ffc180800 0x0bffffffc1c0000c 0x00bffffffc1c0000

def z944 : W := mkw 0x1aba720680000000 0x11aba72068000000 0x00b8780e00000008 0x000b8780e0000000

def z945 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0xef0000f03c3e3f83 0xaef0000f03c3e3f8

def z946 : W := mkw 0x0000080004f2edf6 0x00000080004f2edf 0xf40000000ff1fff2 0xdf40000000ff1fff

def z947 : W := mkw 0x040008003fadc852 0x4040008003fadc85 0x140000003fffc073 0xf140000003fffc07

def z948 : W := mkw 0x07d36e003ead8000 0x007d36e003ead800 0x0fffff003fffc003 0xf0fffff003fffc00

def z949 : W := mkw 0x5ab2724a00000000 0x05ab2724a0000000 0x00b8780e00000008 0x000b8780e0000000

def z950 : W := mkw 0x6beed0ffbb4a1f61 0x86beed0ffbb4a1f6 0xfffff8ffffce3fff 0xefffff8ffffce3ff

def z951 : W := mkw 0x4282c058280a1601 0x04282c058280a160 0x4b87f870300e1c01 0x24b87f870300e1c0

def z952 : W := mkw 0x2288006da8401b60 0x82288006da8401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z953 : W := mkw 0x040008003fffbfe1 0xc040008003fffbfe 0xf40000003ffffff3 0xff40000003ffffff

def z954 : W := mkw 0x9bf7e7b140126c52 0x09bf7e7b140126c5 0xdbfffff1c0003c74 0x0dbfffff1c0003c7

def z955 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xd30787f1f03ffc75 0x3d30787f1f03ffc7

def z956 : W := mkw 0x054008003fad8000 0x4054008003fad800 0x0f4000003fffc003 0xf0f4000003fffc00

def z957 : W := mkw 0xd017f79240122400 0x3d017f7924012240 0x0007ff00003e0000 0x20007ff00003e000

def z958 : W := mkw 0x85592f25d6f7edf6 0x185592f25d6f7edf 0xf4780701fffffff7 0xff4780701fffffff

def z959 : W := mkw 0x1bff7786fb400120 0x11bff7786fb40012 0xbfffff8fffc023ff 0xcbfffff8fffc023f

def z960 : W := mkw 0xfbfff7fffb4a1f61 0xbfbfff7fffb4a1f6 0xffffffffffce3fff 0xeffffffffffce3ff

def z961 : W := mkw 0xfffff7ffd2156010 0x3fffff7ffd215601 0x9ffffffff23fe07f 0x79ffffffff23fe07

def z962 : W := mkw 0xfbfff7ffd3000840 0xbfbfff7ffd300084 0x0bffffffc000000c 0x00bffffffc000000

def z963 : W := mkw 0x040008003fed9320 0xc040008003fed932 0x240000003fffc383 0xf240000003fffc38

def z964 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xb0f87f8fcfc1e3fc 0xdb0f87f8fcfc1e3f

def z965 : W := mkw 0x2aa8006dbb401b60 0x82aa8006dbb401b6 0xf4b800ffffc03fff 0xcf4b800ffffc03ff

def z966 : W := mkw 0x1ff36e213fad8000 0x41ff36e213fad800 0x0ffffff1ffffc007 0xf0ffffff1ffffc00

def z967 : W := mkw 0xfabef3ffc0126c52 0x3fabef3ffc0126c5 0xd0b878ffc0003c7c 0x0d0b878ffc0003c7

def z968 : W := mkw 0x7bfff6de80000000 0x37bfff6de8000000 0x0bfffffe00000008 0x00bfffffe0000000

def z969 : W := mkw 0x4282504a00000000 0x04282504a0000000 0x0b87f80e00000008 0x00b87f80e0000000

def z970 : W := mkw 0x1eb36e003fad8000 0x41eb36e003fad800 0x04bfff003fffc003 0xf04bfff003fffc00

def z971 : W := mkw 0x00182b04c4f0e1b4 0x100182b04c4f0e1b 0x10780701c3f1c074 0x510780701c3f1c07

def z972 : W := mkw 0x001c3386c05061b4 0x1001c3386c05061b 0xb0b8788fc00023fc 0x0b0b8788fc00023f

def z973 : W := mkw 0x03c3440000000000 0x003c344000000000 0x0bc7ff0000000000 0x00bc7ff000000000

def z974 : W := mkw 0x0be240003b000000 0x00be240003b00000 0x0ffff8003fc00003 0xc0ffff8003fc0000

def z975 : W := mkw 0x840c99b7d6f7edf6 0x1840c99b7d6f7edf 0xf40000ffffffffff 0xff40000fffffffff

def z976 : W := mkw 0x3beb446dbb401b60 0x83beb446dbb401b6 0xfffb80ffffc03fff 0xcfffb80ffffc03ff

def z977 : W := mkw 0xfbf3e6793b001a40 0xafbf3e6793b001a4 0x4fffff703fc01c03 0xc4fffff703fc01c0

def z978 : W := mkw 0x001c3386c0400120 0x1001c3386c040012 0x18fc7f8fc3c0007c 0x418fc7f8fc3c0007

def z979 : W := mkw 0xfffff7fffa0f1e43 0x3fffff7fffa0f1e4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z980 : W := mkw 0xfbfff7ffc0400120 0x3fbfff7ffc040012 0x2bffffffcdc0038c 0x82bffffffcdc0038

def z981 : W := mkw 0x0ff12e003fa58000 0x00ff12e003fa5800 0x0fffff003fffc003 0xf0fffff003fffc00

def z982 : W := mkw 0x05512e003fad8000 0x405512e003fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z983 : W := mkw 0x8d6585b153176c52 0x08d6585b153176c5 0xdf7f87f1f3fffc77 0x7df7f87f1f3fffc7

def z984 : W := mkw 0x855db7b7d2576df6 0x1855db7b7d2576df 0xfffffffff23fffff 0x7fffffffff23ffff

def z985 : W := mkw 0x854d8db5d6f7edf6 0x0854d8db5d6f7edf 0xffff87ffffffffff 0xfffff87fffffffff

def z986 : W := mkw 0x5bf7f69200000000 0x05bf7f6920000000 0x0bffff0000000000 0x00bffff000000000

def z987 : W := mkw 0x7ffb764ebb0d0000 0x77ffb764ebb0d000 0x03bbf80e300e0009 0x203bbf80e300e000

def z988 : W := mkw 0x4286d9da6c3a3681 0x04286d9da6c3a368 0xefc7fffffc3e3f8f 0xaefc7fffffc3e3f8

def z989 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x0cfc7f8fc231c00e 0x50cfc7f8fc231c00

def z990 : W := mkw 0xbd792725d3454972 0xbbd792725d345497 0x10780701c3c1c074 0x510780701c3c1c07

def z991 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x00047f8fc000000c 0x000047f8fc000000

def z992 : W := mkw 0x401cbb96c4f2e5b5 0x1401cbb96c4f2e5b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z993 : W := mkw 0xfffff7ffc0050000 0x3fffff7ffc005000 0x0bffffffc03fc00c 0x30bffffffc03fc00

def z994 : W := mkw 0x0000080004a08000 0x00000080004a0800 0x000000000dc00000 0x8000000000dc0000

def z995 : W := mkw 0x0014338240106010 0x1001433824010601 0x00047f000031c000 0x100047f000031c00

def z996 : W := mkw 0x0000080004bae495 0x00000080004bae49 0x00000000003fc000 0x300000000003fc00

def z997 : W := mkw 0x815db7b7c0526df6 0x1815db7b7c0526df 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z998 : W := mkw 0x4286d0da00122481 0x04286d0da0012248 0x0b87f8fe00000008 0x00b87f8fe0000000

def z999 : W := mkw 0x0000000000000000 0x0000000000000000 0x0884780000000000 0x0088478000000000

def z1000 : W := mkw 0x4002c810043a2481 0x04002c810043a248 0x00038000003e0000 0x200038000003e000

def z1001 : W := mkw 0x05410c003fad8000 0x405410c003fad800 0x044007003fffc003 0xf044007003fffc00

def z1002 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0x200000000df1c380 0x9200000000df1c38

def z1003 : W := mkw 0x1ff366003b0d0000 0x41ff366003b0d000 0x0307ff00300e0001 0x20307ff00300e000

def z1004 : W := mkw 0x040008003ff7fff6 0x8040008003ff7fff 0xf40000003ffffff3 0xff40000003ffffff

def z1005 : W := mkw 0xfbfbf67f80000000 0x3fbfbf67f8000000 0x0bffff7e00000008 0x00bffff7e0000000

def z1006 : W := mkw 0xabfdb7fffb401b60 0x9abfdb7fffb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1007 : W := mkw 0x4286d8da2cbaf695 0x04286d8da2cbaf69 0xef87f8fe3c3fff8b 0xbef87f8fe3c3fff8

def z1008 : W := mkw 0x2be8086dbf703be0 0x82be8086dbf703be 0xfff800fffff03fff 0xcfff800fffff03ff

def z1009 : W := mkw 0xfbe7d4fb00000000 0x2fbe7d4fb0000000 0x0307f87000000000 0x00307f8700000000

def z1010 : W := mkw 0xc7c7d5fb52054852 0x0c7c7d5fb5205485 0x1bc7ffffc201c07c 0x51bc7ffffc201c07

def z1011 : W := mkw 0x04112e0004a58000 0x004112e0004a5800 0x0cffff000fffc002 0xf0cffff000fffc00

def z1012 : W := mkw 0x0014338240106010 0x1001433824010601 0x9c447f81c231e076 0x59c447f81c231e07

def z1013 : W := mkw 0x7bfb764ebb401320 0xb7bfb764ebb40132 0x2fffff0e3fc0038b 0xc2fffff0e3fc0038

def z1014 : W := mkw 0x1ff366003b858000 0x41ff366003b85800 0x0fffff003fc1c003 0xd0fffff003fc1c00

def z1015 : W := mkw 0x040409807fbde010 0x4040409807fbde01 0x9c440781ffffe077 0xf9c440781ffffe07

def z1016 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xbc400081cff1e3f6 0xdbc400081cff1e3f

def z1017 : W := mkw 0x001c3386fb401b60 0x9001c3386fb401b6 0xfcfc7f8fffc03fff 0xcfcfc7f8fffc03ff

def z1018 : W := mkw 0xfbfff7fffb001200 0x3fbfff7fffb00120 0xefffffffffc03f8f 0xcefffffffffc03f8

def z1019 : W := mkw 0x9ff3e63112070c42 0x09ff3e63112070c4 0x4bffff70300e1c01 0x24bffff70300e1c0

def z1020 : W := mkw 0x1ff36e693fad9a40 0x41ff36e693fad9a4 0xffffffffffffffff 0xffffffffffffffff

def z1021 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x0fffff000231c002 0x50fffff000231c00

def z1022 : W := mkw 0x0bfc3386c0000000 0x10bfc3386c000000 0x0bfc7f8fc000000c 0x00bfc7f8fc000000

def z1023 : W := mkw 0x2fe9046dbb451b60 0x82fe9046dbb451b6 0xfff807ffffc1ffff 0xdfff807ffffc1fff

def z1024 : W := mkw 0x5ff7f6da13858000 0x45ff7f6da1385800 0x0bfffffe03c1c008 0x50bfffffe03c1c00

def z1025 : W := mkw 0x440498da3fbfb681 0x4440498da3fbfb68 0xe40000fe3fffff8b 0xfe40000fe3fffff8

def z1026 : W := mkw 0x001cbb96c4f0e1b4 0x1001cbb96c4f0e1b 0xbfffffffcff1e3fe 0xdbfffffffcff1e3f

def z1027 : W := mkw 0x9ff36e213fad8842 0x49ff36e213fad884 0x0fffff003fffc003 0xf0fffff003fffc00

def z1028 : W := mkw 0x028248482c3a3681 0x0028248482c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1029 : W := mkw 0xd697f7da40176412 0x3d697f7da4017641 0xcf87fffe303ffc0b 0x3cf87fffe303ffc0

def z1030 : W := mkw 0x0000080004323681 0x0000008000432368 0xe40000000c303f82 0x8e40000000c303f8

def z1031 : W := mkw 0x068008003fad8000 0x4068008003fad800 0x0f8000003fffc003 0xf0f8000003fffc00

def z1032 : W := mkw 0x7bff77cec0000000 0x37bff77cec000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1033 : W := mkw 0x5fe7d4da3b0d0000 0x45fe7d4da3b0d000 0x0b87f8fe300e0009 0x20b87f8fe300e000

def z1034 : W := mkw 0x7aba7a4eade893a1 0xc7aba7a4eade893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1035 : W := mkw 0x2be8086dbffafff5 0x82be8086dbffafff 0xfff800ffffffffff 0xffff800fffffffff

def z1036 : W := mkw 0xffe3c4793b071e42 0xaffe3c4793b071e4 0x43038070300e1c01 0x243038070300e1c0

def z1037 : W := mkw 0x0bf0220000000000 0x00bf022000000000 0x0bfc7f0000000000 0x00bfc7f000000000

def z1038 : W := mkw 0x601c33cec0000000 0x3601c33cec000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1039 : W := mkw 0x2fe8086dbff7fff6 0x82fe8086dbff7fff 0xfff800ffffffffff 0xffff800fffffffff

def z1040 : W := mkw 0x7bfef2ffbb401b60 0xb7bfef2ffbb401b6 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z1041 : W := mkw 0xf97db7ffc0000000 0x3f97db7ffc000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z1042 : W := mkw 0x0282400000000000 0x0028240000000000 0x0080780000000000 0x0008078000000000

def z1043 : W := mkw 0x7aa6d8da2c3a3681 0x27aa6d8da2c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1044 : W := mkw 0xfbf7f7fb40000000 0x3fbf7f7fb4000000 0x0b47fff1c0000004 0x00b47fff1c000000

def z1045 : W := mkw 0x2fe9046dbb451b60 0x82fe9046dbb451b6 0xfffb80ffffce3fff 0xefffb80ffffce3ff

def z1046 : W := mkw 0x85458db156b7ecd6 0x085458db156b7ecd 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1047 : W := mkw 0x0018320680c08124 0x10018320680c0812 0x00b8780e01c00008 0x000b8780e01c0000

def z1048 : W := mkw 0xf97ff7b7c0000000 0x3f97ff7b7c000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z1049 : W := mkw 0x5017f69200000000 0x05017f6920000000 0x0007ff0000000000 0x00007ff000000000

def z1050 : W := mkw 0x040008002cad8000 0x4040008002cad800 0x040000003c3fc003 0xb040000003c3fc00

def z1051 : W := mkw 0x2968006dbb401b60 0x82968006dbb401b6 0xf47800ffffc03fff 0xcf47800ffffc03ff

def z1052 : W := mkw 0x040008003fbfe412 0x4040008003fbfe41 0x040000003fffc003 0xf040000003fffc00

def z1053 : W := mkw 0x1be3440000000000 0x01be344000000000 0x0b87f80000000000 0x00b87f8000000000

def z1054 : W := mkw 0x0282400000000000 0x0028240000000000 0x0f87f800303e0003 0x20f87f800303e000

def z1055 : W := mkw 0x00183206804001a4 0x100183206804001a 0x20b8780e00000388 0x020b8780e0000038

def z1056 : W := mkw 0xfbfff7ffc05277b5 0x3fbfff7ffc05277b 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1057 : W := mkw 0xfbfff7ffe8401320 0x3fbfff7ffe840132 0xffffffffffc03fff 0xcffffffffffc03ff

def z1058 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x000000000fc1c000 0xd000000000fc1c00

def z1059 : W := mkw 0x5d75b6da1397b681 0x45d75b6da1397b68 0xe07807fe03c1ff88 0x5e07807fe03c1ff8

def z1060 : W := mkw 0x1ff36e483fad8000 0x41ff36e483fad800 0x0ffffffe3fffc00b 0xf0ffffffe3fffc00

def z1061 : W := mkw 0x000008002c2a1681 0x0000008002c2a168 0x600000003c0e1f81 0xa600000003c0e1f8

def z1062 : W := mkw 0x1ff36600000d0000 0x41ff36600000d000 0x0bffff00000e0000 0x20bffff00000e000

def z1063 : W := mkw 0xbbffe7b5c0000000 0x3bbffe7b5c000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z1064 : W := mkw 0x1bf7678040000000 0x01bf767804000000 0x0bffff81c0000004 0x00bffff81c000000

def z1065 : W := mkw 0x0018320680400120 0x1001832068040012 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1066 : W := mkw 0xfabef3ffc0000000 0x3fabef3ffc000000 0x0bbff8ffc000000c 0x00bbff8ffc000000

def z1067 : W := mkw 0xfbfb776fc0000000 0x3fbfb776fc000000 0x0bffff0fc000000c 0x00bffff0fc000000

def z1068 : W := mkw 0x4286d8da2c2a1681 0x04286d8da2c2a168 0x6b87f8fe3c0e1f89 0xa6b87f8fe3c0e1f8

def z1069 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0xaf87f8fe0c00238a 0x8af87f8fe0c00238

def z1070 : W := mkw 0x00183b06c4e0c1b4 0x100183b06c4e0c1b 0xbcf87f8fcfc1e3fe 0xdbcf87f8fcfc1e3f

def z1071 : W := mkw 0xfbfff7ffc0020400 0x3fbfff7ffc002040 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1072 : W := mkw 0xfbfff7ffc0126410 0x3fbfff7ffc012641 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1073 : W := mkw 0x1d610c003fad8000 0x41d610c003fad800 0x040000003fffc003 0xf040000003fffc00

def z1074 : W := mkw 0xfbfff7ffc1400120 0xbfbfff7ffc140012 0x0bffffffc1c0000c 0x00bffffffc1c0000

def z1075 : W := mkw 0x85458db17efffff7 0x085458db17efffff 0xff4787f1fffffff7 0xfff4787f1fffffff

def z1076 : W := mkw 0x0018320680400120 0x1001832068040012 0xbcf8788fcfc023fe 0xcbcf8788fcfc023f

def z1077 : W := mkw 0x001c2b84c4f0e130 0x0001c2b84c4f0e13 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1078 : W := mkw 0x1bf3660028000000 0x01bf366002800000 0x0fffff003c000003 0x80fffff003c00000

def z1079 : W := mkw 0x000008002c7a77b5 0x0000008002c7a77b 0xf40000003c3e3ff3 0xaf40000003c3e3ff

def z1080 : W := mkw 0x4282504a00001281 0x04282504a0000128 0x2080780e00000388 0x02080780e0000038

def z1081 : W := mkw 0xffe7d4fb12172c42 0x2ffe7d4fb12172c4 0xcf87f8fe303e3c0b 0x2cf87f8fe303e3c0

def z1082 : W := mkw 0x7abef2de80000000 0x37abef2de8000000 0x00b878fe00000008 0x000b878fe0000000

def z1083 : W := mkw 0x000488902c3a3681 0x0000488902c3a368 0xe40000f03c3e3f83 0xae40000f03c3e3f8

def z1084 : W := mkw 0x1ff3660012176c52 0x01ff3660012176c5 0xdfffff00323ffc73 0x7dfffff00323ffc7

def z1085 : W := mkw 0x2bf82b6dfff0fbf4 0x92bf82b6dfff0fbf 0xfff807fffff1ffff 0xdfff807fffff1fff

def z1086 : W := mkw 0xbbe9046dbb401b60 0xabbe9046dbb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1087 : W := mkw 0x85458db17e3f6c52 0x085458db17e3f6c5 0xdf4787f1fe3ffc77 0xfdf4787f1fe3ffc7

def z1088 : W := mkw 0x3ff92e6dbfed9b60 0xc3ff92e6dbfed9b6 0xfff807ffffffffff 0xffff807fffffffff

def z1089 : W := mkw 0xd017f79240000000 0x3d017f7924000000 0x08ffff0000000000 0x008ffff000000000

def z1090 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xfffc07fffff1ffff 0xdfffc07fffff1fff

def z1091 : W := mkw 0x040008003fad9a40 0xc040008003fad9a4 0x440000003fffdc03 0xf440000003fffdc0

def z1092 : W := mkw 0x0004108200102080 0x0000410820010208 0xa884788e00002388 0x0a884788e0000238

def z1093 : W := mkw 0x801cb3b7c0126c52 0x1801cb3b7c0126c5 0xd8fc7fffc0003c7c 0x0d8fc7fffc0003c7

def z1094 : W := mkw 0x028008002c280000 0x0028008002c28000 0x0f8000003c3e0003 0xa0f8000003c3e000

def z1095 : W := mkw 0x429ef3dec0c0c134 0x1429ef3dec0c0c13 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1096 : W := mkw 0xfffff7ffd2176c52 0x3fffff7ffd2176c5 0xdbffffffc201fc7c 0x5dbffffffc201fc7

def z1097 : W := mkw 0x040008002dad8000 0x4040008002dad800 0x000000000dffc000 0xb000000000dffc00

def z1098 : W := mkw 0x1bfb660480000000 0x01bfb66048000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1099 : W := mkw 0x4286d0da00122400 0x04286d0da0012240 0xcb87f8fe00003c08 0x0cb87f8fe00003c0

def z1100 : W := mkw 0x3aba624ca9401320 0x83aba624ca940132 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1101 : W := mkw 0x0000100200000000 0x0000010020000000 0x0080780e00000008 0x00080780e0000000

def z1102 : W := mkw 0xc54595b352176cd3 0x0c54595b352176cd 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1103 : W := mkw 0x7aba724e81808000 0x77aba724e8180800 0x00b8780e01c00008 0x000b8780e01c0000

def z1104 : W := mkw 0x4286d8da2cbab681 0x04286d8da2cbab68 0xef87f8fe3fffff8b 0xfef87f8fe3fffff8

def z1105 : W := mkw 0xfffb776fd2054852 0x3fffb776fd205485 0x10f87f0fc201c07c 0x510f87f0fc201c07

def z1106 : W := mkw 0x05410c003e3f3681 0x005410c003e3f368 0xef4787003e3fff83 0xfef4787003e3fff8

def z1107 : W := mkw 0x4286d1da40000000 0x04286d1da4000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z1108 : W := mkw 0x0000080004f0fbf4 0x80000080004f0fbf 0xf40000000ff1fff2 0xdf40000000ff1fff

def z1109 : W := mkw 0x85458db17f7f7ff3 0x885458db17f7f7ff 0xff4787f1fffffff7 0xfff4787f1fffffff

def z1110 : W := mkw 0x05410c0016ad8000 0x405410c0016ad800 0x0f478700323fc003 0x70f478700323fc00

def z1111 : W := mkw 0x4282504a28001200 0x04282504a2800120 0xef8078fe3c003f8b 0x8ef8078fe3c003f8

def z1112 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x00b8788fc000000c 0x000b8788fc000000

def z1113 : W := mkw 0x0000080004b0a080 0x00000080004b0a08 0xa40000000ff1e382 0xda40000000ff1e38

def z1114 : W := mkw 0x8541052152054852 0x0854105215205485 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1115 : W := mkw 0x000008002cf8f3b5 0x0000008002cf8f3b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1116 : W := mkw 0xfffff7ffd2c5c976 0x3fffff7ffd2c5c97 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1117 : W := mkw 0x4286d0da28000000 0x04286d0da2800000 0x0f87f8fe3c00000b 0x80f87f8fe3c00000

def z1118 : W := mkw 0xebfcb3fffb401b60 0xbebfcb3fffb401b6 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z1119 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xeffff8fe3ffe3f8b 0xeeffff8fe3ffe3f8

def z1120 : W := mkw 0x1413660000858000 0x4141366000085800 0x0007ff000001c000 0x10007ff000001c00

def z1121 : W := mkw 0x2bea406dbb401b60 0x82bea406dbb401b6 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z1122 : W := mkw 0x040c1986fffde1b4 0x5040c1986fffde1b 0xb400008fffffe3ff 0xfb400008fffffe3f

def z1123 : W := mkw 0x2be8006d80401b60 0x82be8006d80401b6 0xfff800ffcfc03ffe 0xcfff800ffcfc03ff

def z1124 : W := mkw 0x5bf3e65800000000 0x05bf3e6580000000 0x0bffff7000000000 0x00bffff700000000

def z1125 : W := mkw 0xfbfff7ffc0106010 0x3fbfff7ffc010601 0x9bffffffc000207c 0x09bffffffc000207

def z1126 : W := mkw 0x0151260000000000 0x0015126000000000 0x0bffff0000000000 0x00bffff000000000

def z1127 : W := mkw 0x1d736e0017ad8000 0x41d736e0017ad800 0x0f7fff0033ffc003 0x70f7fff0033ffc00

def z1128 : W := mkw 0xad6585b153176c52 0x8ad6585b153176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1129 : W := mkw 0x400088582c3a3681 0x0400088582c3a368 0xe40000703c3e3f83 0xae40000703c3e3f8

def z1130 : W := mkw 0x4006d892043a2481 0x04006d892043a248 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1131 : W := mkw 0x0548082596f7edf6 0x00548082596f7edf 0xfff800ffffffffff 0xffff800fffffffff

def z1132 : W := mkw 0x040008003fed8960 0xc040008003fed896 0x140000003fffc073 0xf140000003fffc07

def z1133 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x9fffff81ffffe077 0xf9fffff81ffffe07

def z1134 : W := mkw 0xfbfff6ff80000000 0x3fbfff6ff8000000 0x0bbff8fe00000008 0x00bbff8fe0000000

def z1135 : W := mkw 0x1abe7386c0000000 0x11abe7386c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1136 : W := mkw 0xfbfff7fffb523f60 0xbfbfff7fffb523f6 0xfffffffffffe3fff 0xefffffffffffe3ff

def z1137 : W := mkw 0x429ef3dec05277b5 0x1429ef3dec05277b 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1138 : W := mkw 0x9fe7cdb17fbfec52 0x49fe7cdb17fbfec5 0xdf4787f1fffffc77 0xfdf4787f1fffffc7

def z1139 : W := mkw 0x05410c0016a58000 0x005410c0016a5800 0x0f4787003fffc003 0xf0f4787003fffc00

def z1140 : W := mkw 0xfffff7ffd2176c52 0x3fffff7ffd2176c5 0x1bffffffc23fc07c 0x71bffffffc23fc07

def z1141 : W := mkw 0xfffff7ffc0070402 0x3fffff7ffc007040 0x0bffffffc00e000c 0x20bffffffc00e000

def z1142 : W := mkw 0x2be008693f3a3ec1 0x82be008693f3a3ec 0xe70000703c3e3f83 0xae70000703c3e3f8

def z1143 : W := mkw 0xfffff7fffb8d8000 0x7fffff7fffb8d800 0x0bfffffff3cfc00d 0x70bfffffff3cfc00

def z1144 : W := mkw 0xad792725d3c5c976 0x9ad792725d3c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z1145 : W := mkw 0x9013670040000000 0x3901367004000000 0x0007ff0000000000 0x00007ff000000000

def z1146 : W := mkw 0x1ab2620000000000 0x01ab262000000000 0x08fc7f0000000000 0x008fc7f000000000

def z1147 : W := mkw 0x3feb4c6dbfed9b60 0xc3feb4c6dbfed9b6 0xfffb80ffffffffff 0xffffb80fffffffff

def z1148 : W := mkw 0x0000080004e08120 0x00000080004e0812 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1149 : W := mkw 0x7abe73cec0000000 0x37abe73cec000000 0x00b8788fc000000c 0x000b8788fc000000

def z1150 : W := mkw 0xfffff7ffd3c58960 0xffffff7ffd3c5896 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1151 : W := mkw 0xd287d4da00000000 0x2d287d4da0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1152 : W := mkw 0x14136e0004ad8000 0x414136e0004ad800 0x007fff0003ffc000 0x7007fff0003ffc00

def z1153 : W := mkw 0x0fe10c003fad8000 0x40fe10c003fad800 0x0fff87003fffc003 0xf0fff87003fffc00

def z1154 : W := mkw 0x0000080004280000 0x0000008000428000 0x00000000003e0000 0x200000000003e000

def z1155 : W := mkw 0x4282d85a2c3a3681 0x04282d85a2c3a368 0xe783f87e3c3e3f8b 0xae783f87e3c3e3f8

def z1156 : W := mkw 0x1ff3660000858000 0x41ff366000085800 0x0bffff000001c000 0x10bffff000001c00

def z1157 : W := mkw 0x5bf3e658280a1601 0x05bf3e658280a160 0x4bffff70300e1c01 0x24bffff70300e1c0

def z1158 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0xacfc7f8fcc00238e 0x8acfc7f8fcc00238

def z1159 : W := mkw 0xfbfff7ffc0400120 0x3fbfff7ffc040012 0x1bffffffc3c0007c 0x41bffffffc3c0007

def z1160 : W := mkw 0xfffff7ffd2054852 0x3fffff7ffd205485 0xdffffffff201fc7f 0x5dffffffff201fc7

def z1161 : W := mkw 0x1ff3660012050000 0x01ff366001205000 0x0bffff00300e0001 0x20bffff00300e000

def z1162 : W := mkw 0x000008002cf8e1b4 0x0000008002cf8e1b 0xb40000003fffe3f3 0xfb40000003fffe3f

def z1163 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x077b87003fffc003 0xf077b87003fffc00

def z1164 : W := mkw 0xfffff7ffd2177ed3 0x3fffff7ffd2177ed 0xfffffffff23fffff 0x7fffffffff23ffff

def z1165 : W := mkw 0x0014bb9244b2e494 0x10014bb9244b2e49 0x0007ff00003fc000 0x30007ff00003fc00

def z1166 : W := mkw 0x8559be3796e78de6 0x18559be3796e78de 0x63bbf87e3dce1f89 0xa63bbf87e3dce1f8

def z1167 : W := mkw 0x000008002c280000 0x0000008002c28000 0x000000000c000000 0x8000000000c00000

def z1168 : W := mkw 0xfffff7ffd2050000 0x3fffff7ffd205000 0x0bffffffc201c00c 0x50bffffffc201c00

def z1169 : W := mkw 0x4282c8582c2a1601 0x04282c8582c2a160 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1170 : W := mkw 0x04182b04ffedc134 0x504182b04ffedc13 0x14780701ffffc077 0xf14780701ffffc07

def z1171 : W := mkw 0x4282504a00000000 0x04282504a0000000 0x0b8078fe00000008 0x00b8078fe0000000

def z1172 : W := mkw 0xbd792725d3c5c972 0xcbd792725d3c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z1173 : W := mkw 0x040008003e3f3681 0x0040008003e3f368 0xe40000003e3fff83 0xfe40000003e3fff8

def z1174 : W := mkw 0x0400080016ad8000 0x40400080016ad800 0x04000000323fc003 0x704000000323fc00

def z1175 : W := mkw 0xfd7ff7b7d2176c52 0x3fd7ff7b7d2176c5 0x107fff01c23fc074 0x7107fff01c23fc07

def z1176 : W := mkw 0xc286d9da6c3a3681 0x3c286d9da6c3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1177 : W := mkw 0x7aba724ea8001200 0x37aba724ea800120 0x20b8780e0c000388 0x820b8780e0c00038

def z1178 : W := mkw 0x8155b7b340000000 0x18155b7b34000000 0x0b47fff1c0000004 0x00b47fff1c000000

def z1179 : W := mkw 0xfbf3f67b00000000 0x3fbf3f67b0000000 0x0303f87000000000 0x00303f8700000000

def z1180 : W := mkw 0x000008003f280000 0x0000008003f28000 0x040000003ffe0003 0xe040000003ffe000

def z1181 : W := mkw 0x81458db144f0e1b4 0x081458db144f0e1b 0xbf4787f1cff1e3f6 0xdbf4787f1cff1e3f

def z1182 : W := mkw 0x0fe34c003f2d0000 0x00fe34c003f2d000 0x0fffff003fffc003 0xf0fffff003fffc00

def z1183 : W := mkw 0xefe3c4793b0f1e43 0x8efe3c4793b0f1e4 0x43038070300e1c01 0x243038070300e1c0

def z1184 : W := mkw 0x7bfa726f80000000 0x37bfa726f8000000 0x00f8780fc000000c 0x000f8780fc000000

def z1185 : W := mkw 0x0400080016b7ec52 0x00400080016b7ec5 0xd40000003ffffc73 0xfd40000003ffffc7

def z1186 : W := mkw 0xd007d49200000000 0x2d007d4920000000 0x0007f80000000000 0x00007f8000000000

def z1187 : W := mkw 0x0018320680000000 0x1001832068000000 0x08f8788fc000000c 0x008f8788fc000000

def z1188 : W := mkw 0x2bec10ef80000000 0x02bec10ef8000000 0x0bfc78ffc000000c 0x00bfc78ffc000000

def z1189 : W := mkw 0xfffff7ffd2054852 0x3fffff7ffd205485 0x1ffffffff23fc07f 0x71ffffffff23fc07

def z1190 : W := mkw 0x85410d217e3f7ed3 0x085410d217e3f7ed 0xf4400701fe3ffff7 0xff4400701fe3ffff

def z1191 : W := mkw 0x1ff36e213fad8840 0x41ff36e213fad884 0x1fffff01ffffc077 0xf1fffff01ffffc07

def z1192 : W := mkw 0xe00c91ffc0526df6 0x3e00c91ffc0526df 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1193 : W := mkw 0x6018324e80000000 0x36018324e8000000 0x00b8780e00000008 0x000b8780e0000000

def z1194 : W := mkw 0x7aba724ebb401b60 0xb7aba724ebb401b6 0xf4b8780e3fc03ffb 0xcf4b8780e3fc03ff

def z1195 : W := mkw 0x07c3440012050000 0x007c344001205000 0x0fc7ff00323fc003 0x70fc7ff00323fc00

def z1196 : W := mkw 0x3bfb660480000000 0x33bfb66048000000 0x0bffff0000000000 0x00bffff000000000

def z1197 : W := mkw 0x4282c05800000000 0x04282c0580000000 0x0b87f87000000000 0x00b87f8700000000

def z1198 : W := mkw 0xdff7f7b352176c52 0x3dff7f7b352176c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z1199 : W := mkw 0x0fe008213fbfec52 0x40fe008213fbfec5 0xdff800f1fffffc77 0xfdff800f1fffffc7

def z1200 : W := mkw 0x8555a7b152176c52 0x08555a7b152176c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z1201 : W := mkw 0x0286508200000000 0x0028650820000000 0x0b87f88e00000008 0x00b87f88e0000000

def z1202 : W := mkw 0x1bf366003b000000 0x01bf366003b00000 0x0bffff0030000001 0x00bffff003000000

def z1203 : W := mkw 0x0010320200000000 0x1001032020000000 0x0000780000000000 0x0000078000000000

def z1204 : W := mkw 0x428248482c3a3681 0x0428248482c3a368 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1205 : W := mkw 0xc7c7d5fb7a1f7e53 0x0c7c7d5fb7a1f7e5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z1206 : W := mkw 0xe00c99ffec3a3681 0x3e00c99ffec3a368 0xe40000fffc3e3f8f 0xae40000fffc3e3f8

def z1207 : W := mkw 0x854595b352176cd6 0x1854595b352176cd 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1208 : W := mkw 0x0400080016b7ecd6 0x00400080016b7ecd 0xd4000000323ffc73 0x7d4000000323ffc7

def z1209 : W := mkw 0x0ea008003fad8000 0x40ea008003fad800 0x04b800003fffc003 0xf04b800003fffc00

def z1210 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xf3b800fffdc03ffd 0x8f3b800fffdc03ff

def z1211 : W := mkw 0x000008002c2a1601 0x0000008002c2a160 0x440000003c3e1c03 0xa440000003c3e1c0

def z1212 : W := mkw 0x101f7786c0000000 0x1101f7786c000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z1213 : W := mkw 0x5296f2da00000000 0x35296f2da0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1214 : W := mkw 0xfffff7ffd3050000 0x7fffff7ffd305000 0x0bffffffc000000c 0x00bffffffc000000

def z1215 : W := mkw 0x2fe8006dbb4d1b60 0xc2fe8006dbb4d1b6 0xfff800ffffce3fff 0xefff800ffffce3ff

def z1216 : W := mkw 0x0400080004f7e5b6 0x00400080004f7e5b 0xb40000000fffe3f2 0xfb40000000fffe3f

def z1217 : W := mkw 0x1bf3660028080000 0x01bf366002808000 0x0bffff00300e0001 0x20bffff00300e000

def z1218 : W := mkw 0x6beed0ff93400960 0x86beed0ff9340096 0x1bfff8ffc3c0007c 0x41bfff8ffc3c0007

def z1219 : W := mkw 0x0004198244f0e1b4 0x10004198244f0e1b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1220 : W := mkw 0x1973660000000000 0x0197366000000000 0x007fff0000000000 0x0007fff000000000

def z1221 : W := mkw 0x1013660000000000 0x0101366000000000 0x08ffff0000000000 0x008ffff000000000

def z1222 : W := mkw 0x0be008003f3a3681 0x00be008003f3a368 0xeff800003ffe3f83 0xeeff800003ffe3f8

def z1223 : W := mkw 0xc01cb396c0000000 0x3c01cb396c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1224 : W := mkw 0xc40499fb7e3f7ed3 0x0c40499fb7e3f7ed 0xf40000fffe3fffff 0xff40000fffe3ffff

def z1225 : W := mkw 0xc54595b352176c52 0x3c54595b352176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1226 : W := mkw 0x029c33cec0000000 0x1029c33cec000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z1227 : W := mkw 0x2be8086dbfe89b60 0xc2be8086dbfe89b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1228 : W := mkw 0x2bf8226dbb401b60 0x82bf8226dbb401b6 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z1229 : W := mkw 0x000008002ce893a5 0x0000008002ce893a 0x200000000dc00380 0x8200000000dc0038

def z1230 : W := mkw 0xa01c33a7c0000000 0x3a01c33a7c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1231 : W := mkw 0x6be2c8793f7a3fe1 0x86be2c8793f7a3fe 0xf70380703ffe3ff3 0xef70380703ffe3ff

def z1232 : W := mkw 0x0282404800000000 0x0028240480000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1233 : W := mkw 0x000008002c3a2400 0x0000008002c3a240 0xc40000003c3e3c03 0xac40000003c3e3c0

def z1234 : W := mkw 0x0000080004b0e094 0x00000080004b0e09 0x040000000ff1c002 0xd040000000ff1c00

def z1235 : W := mkw 0x00080804847021a0 0x000080804847021a 0xbcf8008fcff023fe 0xcbcf8008fcff023f

def z1236 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x0307ffffc000000c 0x00307ffffc000000

def z1237 : W := mkw 0x00102a0004a08000 0x000102a0004a0800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1238 : W := mkw 0x8155a7b140000000 0x08155a7b14000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z1239 : W := mkw 0x000008002de093a4 0x8000008002de093a 0x200000000dc00380 0x8200000000dc0038

def z1240 : W := mkw 0x2fe8086dbffdfbf4 0xc2fe8086dbffdfbf 0xfff800ffffffffff 0xffff800fffffffff

def z1241 : W := mkw 0x0004108200102000 0x0000410820010200 0x8c84788e0030200a 0x08c84788e0030200

def z1242 : W := mkw 0x9015378240000000 0x3901537824000000 0x00047f0000000000 0x000047f000000000

def z1243 : W := mkw 0x04010c0004ad8000 0x404010c0004ad800 0x00078700003fc000 0x300078700003fc00

def z1244 : W := mkw 0x00183306c0000000 0x100183306c000000 0x00f87f0fc000000c 0x000f87f0fc000000

def z1245 : W := mkw 0x854d9db7d6f7edf6 0x1854d9db7d6f7edf 0xff4787ffffffffff 0xfff4787fffffffff

def z1246 : W := mkw 0x000008002de89320 0xc000008002de8932 0x200000000dc00380 0x8200000000dc0038

def z1247 : W := mkw 0xe00c91ffc0527f72 0xbe00c91ffc0527f7 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1248 : W := mkw 0x3fe34c693fed9b60 0xc3fe34c693fed9b6 0xf70380703ffffff3 0xff70380703ffffff

def z1249 : W := mkw 0x00000800047021a0 0x000000800047021a 0xb40000000ff023f2 0xcb40000000ff023f

def z1250 : W := mkw 0x2be9046dbb401b60 0x82be9046dbb401b6 0xffff87ffffc03fff 0xcffff87ffffc03ff

def z1251 : W := mkw 0x2fe8086dbfad8000 0x42fe8086dbfad800 0x0ff800ffffffc00f 0xf0ff800ffffffc00

def z1252 : W := mkw 0x2d680825bfed8960 0xc2d680825bfed896 0x14780001ffffc077 0xf14780001ffffc07

def z1253 : W := mkw 0x040008003fbfa481 0x4040008003fbfa48 0x040000003fffc003 0xf040000003fffc00

def z1254 : W := mkw 0x1c336e0005ad8000 0x41c336e0005ad800 0x003fff0001ffc000 0x3003fff0001ffc00

def z1255 : W := mkw 0xf01ff7ffc0401b60 0xbf01ff7ffc0401b6 0xf007ffffc0003ffc 0x0f007ffffc0003ff

def z1256 : W := mkw 0x0014338240000000 0x1001433824000000 0x08fc7f0000000000 0x008fc7f000000000

def z1257 : W := mkw 0xfbfff7ffc0122481 0x3fbfff7ffc012248 0x0bffffffc000000c 0x00bffffffc000000

def z1258 : W := mkw 0x428498da2c3a3681 0x0428498da2c3a368 0xef8000fe3c3e3f8b 0xaef8000fe3c3e3f8

def z1259 : W := mkw 0x001c3386c04001a4 0x1001c3386c04001a 0x28fc7f8fc000038c 0x028fc7f8fc000038

def z1260 : W := mkw 0xe29ef3ffc0000000 0x3e29ef3ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1261 : W := mkw 0xd01ff796c0400120 0x3d01ff796c040012 0xbcffff8fcfc023fe 0xcbcffff8fcfc023f

def z1262 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xb00000000031e3f0 0x1b00000000031e3f

def z1263 : W := mkw 0x05410c003e2d0000 0x005410c003e2d000 0x0f4787003e3fc003 0xf0f4787003e3fc00

def z1264 : W := mkw 0x1bfb6704c0c0c134 0x11bfb6704c0c0c13 0x1bffff01c3c1c074 0x51bffff01c3c1c07

def z1265 : W := mkw 0x0000080004e0c1b4 0x00000080004e0c1b 0x300000000fc1c3f0 0xd300000000fc1c3f

def z1266 : W := mkw 0x4006d09200122400 0x04006d0920012240 0x0007f800003e0000 0x20007f800003e000

def z1267 : W := mkw 0x0008080484e08120 0x00008080484e0812 0xbcf8008fcff1e3fe 0xdbcf8008fcff1e3f

def z1268 : W := mkw 0x3bf3666900000000 0x03bf366690000000 0x0bffff7000000000 0x00bffff700000000

def z1269 : W := mkw 0xd017f79240106010 0x3d017f7924010601 0x0007ff000031c000 0x10007ff000031c00

def z1270 : W := mkw 0xd013770240000000 0x3d01377024000000 0x00007f0000000000 0x000007f000000000

def z1271 : W := mkw 0x0fe008003fad8000 0x40fe008003fad800 0x070000003fffc003 0xf070000003fffc00

def z1272 : W := mkw 0xd297f7da40000000 0x3d297f7da4000000 0x0307ff7000000000 0x00307ff700000000

def z1273 : W := mkw 0x0400080017a58000 0x40400080017a5800 0x040000000ff1c002 0xd040000000ff1c00

def z1274 : W := mkw 0x000008002ca88000 0x0000008002ca8800 0x040000003fffc003 0xf040000003fffc00

def z1275 : W := mkw 0x9bf3670040000000 0x39bf367004000000 0x0bffff0000000000 0x00bffff000000000

def z1276 : W := mkw 0x429a724e80000000 0x1429a724e8000000 0x00b8780e00000008 0x000b8780e0000000

def z1277 : W := mkw 0xd01ff796c0000000 0x3d01ff796c000000 0x00bfff0e00000008 0x000bfff0e0000000

def z1278 : W := mkw 0x815db7b7d2400960 0x1815db7b7d240096 0xffffffffffc03fff 0xcffffffffffc03ff

def z1279 : W := mkw 0xfbfff7ffc0102000 0x3fbfff7ffc010200 0x8fffffffc030200e 0x08fffffffc030200

def z1280 : W := mkw 0x8541853152176c52 0x08541853152176c5 0xd7438771f23ffc77 0x7d7438771f23ffc7

def z1281 : W := mkw 0x001c3a8684f0a1a0 0x0001c3a8684f0a1a 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1282 : W := mkw 0x3bfb664c80000000 0x03bfb664c8000000 0x0bffff0e00000008 0x00bffff0e0000000

def z1283 : W := mkw 0x7abef2de80122400 0x37abef2de8012240 0xcfbff8fe303e3c0b 0x2cfbff8fe303e3c0

def z1284 : W := mkw 0xfbfbf67fbb401b60 0xbfbfbf67fbb401b6 0x63bbf87e3dc01f89 0x863bbf87e3dc01f8

def z1285 : W := mkw 0x855d37a7d2054852 0x1855d37a7d205485 0x18fc7f8fc201c07c 0x518fc7f8fc201c07

def z1286 : W := mkw 0x6beed0ffbb0a1e41 0x86beed0ffbb0a1e4 0x4bfff8fff00e1c0d 0x24bfff8fff00e1c0

def z1287 : W := mkw 0x001c3b86c4f2e5b4 0x1001c3b86c4f2e5b 0xfcfc7f8fffffffff 0xffcfc7f8ffffffff

def z1288 : W := mkw 0x000008003fe09b60 0x8000008003fe09b6 0xf40000003ff1fff3 0xdf40000003ff1fff

def z1289 : W := mkw 0xbd792725d3c58960 0xfbd792725d3c5896 0x10780701c3c1c074 0x510780701c3c1c07

def z1290 : W := mkw 0xafed8dfdff7f7ff3 0x8afed8dfdff7f7ff 0xffff87ffffffffff 0xfffff87fffffffff

def z1291 : W := mkw 0x000008003ff0e1b4 0x0000008003ff0e1b 0xb40000003ff1e3f3 0xdb40000003ff1e3f

def z1292 : W := mkw 0x000418822c3a3681 0x0000418822c3a368 0xe400008e3c3e3f8b 0xae400008e3c3e3f8

def z1293 : W := mkw 0xfbf3e67900000000 0x2fbf3e6790000000 0x0307ff7000000000 0x00307ff700000000

def z1294 : W := mkw 0xbbfb676dfb401b60 0xbbbfb676dfb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1295 : W := mkw 0x400498da04323681 0x0400498da0432368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1296 : W := mkw 0x6beed0ff80523fe1 0x86beed0ff80523fe 0xfbfff8ffc0003ffc 0x0fbfff8ffc0003ff

def z1297 : W := mkw 0x4006d0da00123681 0x04006d0da0012368 0xe007f8fe00003f88 0x0e007f8fe00003f8

def z1298 : W := mkw 0x7abaf25e80000000 0x37abaf25e8000000 0x03bbf87e00000008 0x003bbf87e0000000

def z1299 : W := mkw 0x2aa8006da9401b60 0x82aa8006da9401b6 0xffb800fffdc03fff 0x8ffb800fffdc03ff

def z1300 : W := mkw 0x9ff7e7b17b176c52 0x09ff7e7b17b176c5 0xdffffff1fffffc77 0xfdffffff1fffffc7

def z1301 : W := mkw 0x000008002c7a37a1 0x0000008002c7a37a 0xf40000003ffe3ff3 0xef40000003ffe3ff

def z1302 : W := mkw 0xdd77f79253858000 0x7dd77f7925385800 0x007fff0003c1c000 0x5007fff0003c1c00

def z1303 : W := mkw 0x1bf3662112000840 0x01bf366211200084 0xdffffff1f2003c77 0x4dffffff1f2003c7

def z1304 : W := mkw 0xfbfff7ffc0127ed3 0x3fbfff7ffc0127ed 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1305 : W := mkw 0xfffff7fffb4d1b60 0xffffff7fffb4d1b6 0xffffffffffce3fff 0xeffffffffffce3ff

def z1306 : W := mkw 0x1ff366003b0d0000 0x41ff366003b0d000 0x0fffff00323fc003 0x70fffff00323fc00

def z1307 : W := mkw 0xbd7d37a7d2156852 0x3bd7d37a7d215685 0x9cfc7f8fc231e07e 0x59cfc7f8fc231e07

def z1308 : W := mkw 0x055d3786d2050000 0x1055d3786d205000 0x0fffff8ff23fc00f 0x70fffff8ff23fc00

def z1309 : W := mkw 0x4006d8da043a3681 0x04006d8da043a368 0xef07f8fe303e3f8b 0x2ef07f8fe303e3f8

def z1310 : W := mkw 0x801cb3b7c0000000 0x1801cb3b7c000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z1311 : W := mkw 0x000008002d6813a1 0x8000008002d6813a 0x200000000dc00380 0x8200000000dc0038

def z1312 : W := mkw 0xfffff7ffd2176c52 0x3fffff7ffd2176c5 0xdbfffffff00e3c7d 0x2dbfffffff00e3c7

def z1313 : W := mkw 0x00183b06c4e0c1b4 0x100183b06c4e0c1b 0x3cfc7f0fcff1c3fe 0xd3cfc7f0fcff1c3f

def z1314 : W := mkw 0xc547d5b352176c52 0x0c547d5b352176c5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z1315 : W := mkw 0xfffff7ffc00d0000 0x7fffff7ffc00d000 0x0bffffffc00e000c 0x20bffffffc00e000

def z1316 : W := mkw 0xe00c99ffc4f0e1b4 0x3e00c99ffc4f0e1b 0xb40000ffcff1e3fe 0xdb40000ffcff1e3f

def z1317 : W := mkw 0x0004198244b0e094 0x10004198244b0e09 0x000000000031c000 0x1000000000031c00

def z1318 : W := mkw 0x9557e7b152176c52 0x09557e7b152176c5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z1319 : W := mkw 0x0551260012050000 0x0055126001205000 0x0fffff00323fc003 0x70fffff00323fc00

def z1320 : W := mkw 0x001cbb96c4f2e5b4 0x1001cbb96c4f2e5b 0xfcfc7fffcff1fffe 0xdfcfc7fffcff1fff

def z1321 : W := mkw 0x1bf7678040106010 0x01bf767804010601 0x9fffff81c231e076 0x59fffff81c231e07

def z1322 : W := mkw 0x040008003e2d0000 0x0040008003e2d000 0x040000003e3fc003 0xf040000003e3fc00

def z1323 : W := mkw 0x4296f2da00000000 0x04296f2da0000000 0x0bfffffe00000008 0x00bfffffe0000000

def z1324 : W := mkw 0x5bfff7dec0000000 0x15bfff7dec000000 0x0bffffffc000000c 0x00bffffffc000000

def z1325 : W := mkw 0x3ff36e693fad9a40 0xc3ff36e693fad9a4 0xdffffff1fffffc77 0xfdffffff1fffffc7

def z1326 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x0fffff000fc00002 0xc0fffff000fc0000

def z1327 : W := mkw 0xfbfff7ffc0004852 0x3fbfff7ffc000485 0x1bffffffc000007c 0x01bffffffc000007

def z1328 : W := mkw 0x04080804bfed8120 0x404080804bfed812 0xbcf8008fffffe3ff 0xfbcf8008fffffe3f

def z1329 : W := mkw 0xfbfff7fffb001a40 0xbfbfff7fffb001a4 0xeffffffffc003f8f 0x8effffffffc003f8

def z1330 : W := mkw 0xd3d7f7fb40000000 0x3d3d7f7fb4000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z1331 : W := mkw 0x341b6e6d84ed9b60 0xc341b6e6d84ed9b6 0xf007ffffc03ffffc 0x3f007ffffc03ffff

def z1332 : W := mkw 0xd013f61200000000 0x3d013f6120000000 0x0003f80000000000 0x00003f8000000000

def z1333 : W := mkw 0x040008002c3f7693 0x0040008002c3f769 0xe40000003c3fff83 0xbe40000003c3fff8

def z1334 : W := mkw 0xfbefd4ffbb401b60 0xafbefd4ffbb401b6 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z1335 : W := mkw 0x1fe344003b0d0000 0x41fe344003b0d000 0x0b87f800300e0001 0x20b87f800300e000

def z1336 : W := mkw 0x855db7b7d2070c42 0x1855db7b7d2070c4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1337 : W := mkw 0x0000080004f2e5b4 0x00000080004f2e5b 0xf40000003ffffff3 0xff40000003ffffff

def z1338 : W := mkw 0x7aba724ea8081201 0x37aba724ea808120 0x00b8780e00000008 0x000b8780e0000000

def z1339 : W := mkw 0xc286d9da6c3a7693 0x0c286d9da6c3a769 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1340 : W := mkw 0x4006d09200122481 0x04006d0920012248 0x0007f80000000000 0x00007f8000000000

def z1341 : W := mkw 0x03c8006dba401b60 0x003c8006dba401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1342 : W := mkw 0x4286d8da04322480 0x04286d8da0432248 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1343 : W := mkw 0x7aba724ea9080000 0x77aba724ea908000 0x00b8780e00000008 0x000b8780e0000000

def z1344 : W := mkw 0x1bf366003b401b60 0x81bf366003b401b6 0xffffff003fc03ff3 0xcffffff003fc03ff

def z1345 : W := mkw 0x0000080004302080 0x0000008000430208 0x0000000000300000 0x0000000000030000

def z1346 : W := mkw 0xe00c91ffc0000000 0x3e00c91ffc000000 0x088478ffc000000c 0x0088478ffc000000

def z1347 : W := mkw 0x0004088004302080 0x0000408800430208 0xac0400800c302382 0x8ac0400800c30238

def z1348 : W := mkw 0x400c99deecfaf7b5 0x1400c99deecfaf7b 0xf40000ffffffffff 0xff40000fffffffff

def z1349 : W := mkw 0x4286d0da3b401b60 0x84286d0da3b401b6 0xff87f8fe3fc03ffb 0xcff87f8fe3fc03ff

def z1350 : W := mkw 0x2abc33cee9401320 0x92abc33cee940132 0x28fc7f8fcdc0038c 0x828fc7f8fcdc0038

def z1351 : W := mkw 0x041c3386d2176c52 0x1041c3386d2176c5 0xdcfc7f8ff23ffc7f 0x7dcfc7f8ff23ffc7

def z1352 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0xcffffff03ffffc03 0xfcffffff03ffffc0

def z1353 : W := mkw 0x4282d85a2c2a1681 0x04282d85a2c2a168 0x6f87f87e3c3e1f8b 0xa6f87f87e3c3e1f8

def z1354 : W := mkw 0x000c1986c47061b4 0x1000c1986c47061b 0xb400008fcc3023fe 0x8b400008fcc3023f

def z1355 : W := mkw 0x05410c003fad8000 0x405410c003fad800 0x070380003fffc003 0xf070380003fffc00

def z1356 : W := mkw 0x000008002de881a4 0x4000008002de881a 0x200000000dc00380 0x8200000000dc0038

def z1357 : W := mkw 0x43c6d0fb12000840 0x043c6d0fb1200084 0xdfc7f8fff2003c7f 0x4dfc7f8fff2003c7

def z1358 : W := mkw 0x5ff7f6da3b0f1601 0x45ff7f6da3b0f160 0x4bfffffe300e1c09 0x24bfffffe300e1c0

def z1359 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0xef0780003c3e3f83 0xaef0780003c3e3f8

def z1360 : W := mkw 0x0008080484f0e1b4 0x00008080484f0e1b 0xb4b8000e0ff1e3fa 0xdb4b8000e0ff1e3f

def z1361 : W := mkw 0xdbf7f79240000000 0x3dbf7f7924000000 0x0307ff0000000000 0x00307ff000000000

def z1362 : W := mkw 0x0008004c80401320 0x00008004c8040132 0xfcf800ffcfc03ffe 0xcfcf800ffcfc03ff

def z1363 : W := mkw 0xfbfff7ffc0001281 0x3fbfff7ffc000128 0x2bffffffc000038c 0x02bffffffc000038

def z1364 : W := mkw 0x4286d0da00021601 0x04286d0da0002160 0x4b87f8fe00001c08 0x04b87f8fe00001c0

def z1365 : W := mkw 0xd01ff796c05061b4 0x3d01ff796c05061b 0xb007ff8fc00023fc 0x0b007ff8fc00023f

def z1366 : W := mkw 0x85458db17fffff72 0xc85458db17fffff7 0xff4787f1fffffff7 0xfff4787f1fffffff

def z1367 : W := mkw 0x028008482c3a3681 0x0028008482c3a368 0xe70000703c3e3f83 0xae70000703c3e3f8

def z1368 : W := mkw 0x001cbb96c4f2e5b4 0x1001cbb96c4f2e5b 0xbcffff8fcfffe3fe 0xfbcffff8fcfffe3f

def z1369 : W := mkw 0xd157f7b340000000 0x3d157f7b34000000 0x0047ff01c0000004 0x00047ff01c000000

def z1370 : W := mkw 0xbd792725d2c5c976 0x3bd792725d2c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z1371 : W := mkw 0xfebff7dec0176412 0x3febff7dec017641 0x00bfff0e003fc008 0x300bfff0e003fc00

def z1372 : W := mkw 0x0400080004bfa481 0x40400080004bfa48 0x00000000003fc000 0x300000000003fc00

def z1373 : W := mkw 0xfffff7ffd2050000 0x3fffff7ffd205000 0x0bfffffff00e000d 0x20bfffffff00e000

def z1374 : W := mkw 0x0be008003f280000 0x00be008003f28000 0x0ff800003ffe0003 0xe0ff800003ffe000

def z1375 : W := mkw 0xe55db7ffd2176c52 0x3e55db7ffd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1376 : W := mkw 0x0400080004ad8000 0x40400080004ad800 0x040000000fffc002 0xf040000000fffc00

def z1377 : W := mkw 0x8014bb9244b2e496 0x18014bb9244b2e49 0x00047f000031c000 0x100047f000031c00

def z1378 : W := mkw 0x6bec98ffbf7a3fe1 0x86bec98ffbf7a3fe 0xfff800fffffe3fff 0xefff800fffffe3ff

def z1379 : W := mkw 0x4016f39240000000 0x14016f3924000000 0x0007ff0000000000 0x00007ff000000000

def z1380 : W := mkw 0x0286c09000122400 0x00286c0900012240 0xcf87f8f0303e3c03 0x2cf87f8f0303e3c0

def z1381 : W := mkw 0x1bf2620000000000 0x01bf262000000000 0x0bf8780000000000 0x00bf878000000000

def z1382 : W := mkw 0x855db7b7d2576d72 0x1855db7b7d2576d7 0xffffffffffffffff 0xffffffffffffffff

def z1383 : W := mkw 0x000008002d7a37a1 0x8000008002d7a37a 0xe40000003dfe3f83 0xae40000003dfe3f8

def z1384 : W := mkw 0x040008003e3f3ec3 0x0040008003e3f3ec 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1385 : W := mkw 0x4282504a28081201 0x04282504a2808120 0x0080780e00000008 0x00080780e0000000

def z1386 : W := mkw 0xf29ff7ffc0000000 0x3f29ff7ffc000000 0x0b87ffffc000000c 0x00b87ffffc000000

def z1387 : W := mkw 0x0018220480000000 0x0001822048000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1388 : W := mkw 0x0000080004a08000 0x00000080004a0800 0x000000000031c000 0x1000000000031c00

def z1389 : W := mkw 0xfabef3ffc0000000 0x3fabef3ffc000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z1390 : W := mkw 0x040008003efffff7 0x0040008003efffff 0xf40000003ffffff3 0xff40000003ffffff

def z1391 : W := mkw 0xe01cb3ffc0126c52 0x3e01cb3ffc0126c5 0xdcfc7fffc231fc7e 0x5dcfc7fffc231fc7

def z1392 : W := mkw 0xb9792f25c4f0e1b4 0x3b9792f25c4f0e1b 0xb4780701cff1e3f6 0xdb4780701cff1e3f

def z1393 : W := mkw 0xc5459dfb7e3f7ed3 0x0c5459dfb7e3f7ed 0xff4787fffe3fffff 0xfff4787fffe3ffff

def z1394 : W := mkw 0xfbfff7ffc0c0c134 0x3fbfff7ffc0c0c13 0xbfffffffcfc1e3fe 0xdbfffffffcfc1e3f

def z1395 : W := mkw 0xbbfd37effb401b60 0xbbbfd37effb401b6 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z1396 : W := mkw 0x4286d0da00020400 0x04286d0da0002040 0x4b87f8fe300e1c09 0x24b87f8fe300e1c0

def z1397 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x0307ff0000000000 0x00307ff000000000

def z1398 : W := mkw 0xfbfff7ffe81a3601 0x3fbfff7ffe81a360 0xcffffffff03e3c0f 0x2cffffffff03e3c0

def z1399 : W := mkw 0xc286d1da40000000 0x3c286d1da4000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1400 : W := mkw 0x001c3386c0d0e1b4 0x1001c3386c0d0e1b 0xb8fc7f8fc3c1e3fc 0x5b8fc7f8fc3c1e3f

def z1401 : W := mkw 0x815d37a7c0000000 0x1815d37a7c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1402 : W := mkw 0x0010220000808000 0x0001022000080800 0x08fc7f0003c1c000 0x508fc7f0003c1c00

def z1403 : W := mkw 0x628ed0ff80401b60 0x8628ed0ff80401b6 0xfb87f8ffc0003ffc 0x0fb87f8ffc0003ff

def z1404 : W := mkw 0x4286d0da280a1601 0x04286d0da280a160 0x4307f870300e1c01 0x24307f870300e1c0

def z1405 : W := mkw 0xdff7f79252176412 0x3dff7f7925217641 0x0fffff00323fc003 0x70fffff00323fc00

def z1406 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xffc7f8fffe3e3fff 0xeffc7f8fffe3e3ff

def z1407 : W := mkw 0x029e7386c0000000 0x1029e7386c000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1408 : W := mkw 0xd017f79240126412 0x3d017f7924012641 0x0007ff0000000000 0x00007ff000000000

def z1409 : W := mkw 0x7aa2504a00000000 0x27aa2504a0000000 0x0080780e00000008 0x00080780e0000000

def z1410 : W := mkw 0x00183306c0c0c134 0x100183306c0c0c13 0x10f87f0fc3c1c07c 0x510f87f0fc3c1c07

def z1411 : W := mkw 0xfbfff7fffb000840 0x3fbfff7fffb00084 0xdfffffffffc03c7f 0xcdfffffffffc03c7

def z1412 : W := mkw 0xfbfff7fffa001a40 0x3fbfff7fffa001a4 0xfffffffffe003fff 0xcfffffffffe003ff

def z1413 : W := mkw 0x6aaed0dea9401320 0x86aaed0dea940132 0x2bbff8fe0dc00388 0x82bbff8fe0dc0038

def z1414 : W := mkw 0x0000080004e0c134 0x00000080004e0c13 0x140000000ff1c072 0xd140000000ff1c07

def z1415 : W := mkw 0x00182b04c4e0c134 0x100182b04c4e0c13 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1416 : W := mkw 0x2bea406d80000000 0x02bea406d8000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z1417 : W := mkw 0x000008003fa08000 0x0000008003fa0800 0x040000003ff1c003 0xd040000003ff1c00

def z1418 : W := mkw 0x0282404828001200 0x0028240482800120 0xef87f8fe3c003f8b 0x8ef87f8fe3c003f8

def z1419 : W := mkw 0xe01cb3ffc0000000 0x3e01cb3ffc000000 0x00b878ffc000000c 0x000b878ffc000000

def z1420 : W := mkw 0x7bfa726f93400960 0xb7bfa726f9340096 0x10f8780fc3c0007c 0x410f8780fc3c0007

def z1421 : W := mkw 0xd297f7da40000000 0x3d297f7da4000000 0x0087ff0e00000008 0x00087ff0e0000000

def z1422 : W := mkw 0x001c3b86c4fae5b5 0x1001c3b86c4fae5b 0xbcfc7f8fcfffe3fe 0xfbcfc7f8fcfffe3f

def z1423 : W := mkw 0x000008002da89281 0x4000008002da8928 0x200000000dc00380 0x8200000000dc0038

def z1424 : W := mkw 0x7bfff6ffbb401b60 0x87bfff6ffbb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1425 : W := mkw 0x2fe8006dbb451b60 0x82fe8006dbb451b6 0xfff800ffffffffff 0xffff800fffffffff

def z1426 : W := mkw 0x2bec88fdbf7a3fe1 0x82bec88fdbf7a3fe 0xffff80fffffe3fff 0xeffff80fffffe3ff

def z1427 : W := mkw 0xb9792725c0000000 0x3b9792725c000000 0x08fc7f01c0000004 0x008fc7f01c000000

def z1428 : W := mkw 0x6bfef3fffb401b60 0x96bfef3fffb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1429 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x00f87f0000000000 0x000f87f000000000

def z1430 : W := mkw 0x0400080004b7e496 0x00400080004b7e49 0x00000000003fc000 0x300000000003fc00

def z1431 : W := mkw 0x00102a0004f0e1b4 0x000102a0004f0e1b 0xb47807000ff1e3f2 0xdb47807000ff1e3f

def z1432 : W := mkw 0xf01ff7b7c0000000 0x3f01ff7b7c000000 0x0007ff01c0000004 0x00007ff01c000000

def z1433 : W := mkw 0x0288004cbb401b60 0x80288004cbb401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1434 : W := mkw 0xfbfff7fffb507b70 0xbfbfff7fffb507b7 0xfffffffffff1ffff 0xdfffffffffff1fff

def z1435 : W := mkw 0xd017f7da40000000 0x3d017f7da4000000 0x0007fffe00000008 0x00007fffe0000000

def z1436 : W := mkw 0x2be8086dbfe09b60 0x82be8086dbfe09b6 0xfff800fffff1ffff 0xdfff800fffff1fff

def z1437 : W := mkw 0x6aaed0de80000000 0x06aaed0de8000000 0x0bbff8fe00000008 0x00bbff8fe0000000

def z1438 : W := mkw 0xd557f7b352054852 0x3d557f7b35205485 0x1047ff01c201c074 0x51047ff01c201c07

def z1439 : W := mkw 0xd297f7da68001200 0x3d297f7da6800120 0xef87fffe3c003f8b 0x8ef87fffe3c003f8

def z1440 : W := mkw 0x0018220480400120 0x0001822048040012 0xbcfc7f8fcfc023fe 0xcbcfc7f8fcfc023f

def z1441 : W := mkw 0x84058d90443f6493 0x084058d90443f649 0x00078700003fc000 0x300078700003fc00

def z1442 : W := mkw 0x85458db156b7ec52 0x085458db156b7ec5 0xdf4787f1fffffc77 0xfdf4787f1fffffc7

def z1443 : W := mkw 0x9bfff7b7c0000000 0x19bfff7b7c000000 0x0bffffffc000000c 0x00bffffffc000000

def z1444 : W := mkw 0x8555b7b352176c52 0x18555b7b352176c5 0xdf47fff1f23ffc77 0x7df47fff1f23ffc7

def z1445 : W := mkw 0x04102a003fad8000 0x404102a003fad800 0x047807003fffc003 0xf047807003fffc00

def z1446 : W := mkw 0x2008086dac7a3fe1 0x82008086dac7a3fe 0xf40000fffc3e3fff 0xaf40000fffc3e3ff

def z1447 : W := mkw 0xfbfff7ffc0523fe1 0xbfbfff7ffc0523fe 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1448 : W := mkw 0xfffff7ffc0054012 0x3fffff7ffc005401 0x0bffffffc001c00c 0x10bffffffc001c00

def z1449 : W := mkw 0x1d712e003fad8000 0x41d712e003fad800 0x007807000fc1c000 0xd007807000fc1c00

def z1450 : W := mkw 0xfabff7ffc0000000 0x3fabff7ffc000000 0x00bfffffc000000c 0x000bfffffc000000

def z1451 : W := mkw 0x1bf3660013000000 0x01bf366001300000 0x0bffff0003c00000 0x40bffff0003c0000

def z1452 : W := mkw 0xd017f79240000000 0x3d017f7924000000 0x0b07fff000000000 0x00b07fff00000000

def z1453 : W := mkw 0x4286d0da281a3601 0x04286d0da281a360 0xcf87f8fe303e3c0b 0x2cf87f8fe303e3c0

def z1454 : W := mkw 0x4282c8582c2a1681 0x04282c8582c2a168 0x630380703c0e1f81 0xa630380703c0e1f8

def z1455 : W := mkw 0xfffff7fffb451b60 0xbfffff7fffb451b6 0xffffffffffffffff 0xffffffffffffffff

def z1456 : W := mkw 0x8415b79240176412 0x18415b7924017641 0x0007ff00003fc000 0x30007ff00003fc00

def z1457 : W := mkw 0x15536e0016ad8000 0x415536e0016ad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1458 : W := mkw 0x7aba7a4eace893a5 0x37aba7a4eace893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1459 : W := mkw 0xfffff7ffc0858000 0x7fffff7ffc085800 0x0bffffffc001c00c 0x10bffffffc001c00

def z1460 : W := mkw 0x7aba724ea9000000 0x37aba724ea900000 0x00b8780e0dc00008 0x800b8780e0dc0000

def z1461 : W := mkw 0x00182a0484f0e1b4 0x100182a0484f0e1b 0xb43800000ff1e3f2 0xdb43800000ff1e3f

def z1462 : W := mkw 0x9d6585b153176c52 0x49d6585b153176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1463 : W := mkw 0x4006d0da00000000 0x04006d0da0000000 0x0007f8fe00000008 0x00007f8fe0000000

def z1464 : W := mkw 0xe28ed1ffe8401b60 0xbe28ed1ffe8401b6 0xff87f8fffc003fff 0x8ff87f8fffc003ff

def z1465 : W := mkw 0x0400080016376cd2 0x00400080016376cd 0xf40000003e3ffff3 0xff40000003e3ffff

def z1466 : W := mkw 0xd013e61000000000 0x2d013e6100000000 0x0007ff0000000000 0x00007ff000000000

def z1467 : W := mkw 0xfbfbe77dc0000000 0x3fbfbe77dc000000 0x0bffff71c0000004 0x00bffff71c000000

def z1468 : W := mkw 0x0be008003fa08000 0x00be008003fa0800 0x0ff800003ff1c003 0xd0ff800003ff1c00

def z1469 : W := mkw 0xfbfff7ffc0400960 0xbfbfff7ffc040096 0x1bffffffc000007c 0x01bffffffc000007

def z1470 : W := mkw 0x5013760200000000 0x3501376020000000 0x0007ff0000000000 0x00007ff000000000

def z1471 : W := mkw 0x000008003e3a3ec1 0x0000008003e3a3ec 0xf40000003e3e3ff3 0xef40000003e3e3ff

def z1472 : W := mkw 0x028008482c303280 0x0028008482c30328 0xef8000fe3c303f8b 0x8ef8000fe3c303f8

def z1473 : W := mkw 0x9d792725d3c5c976 0x59d792725d3c5c97 0x10780701c3c1c074 0x510780701c3c1c07

def z1474 : W := mkw 0x3bff77effb401b60 0x93bff77effb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1475 : W := mkw 0x7abe73cec0000000 0x37abe73cec000000 0x00bc7f0e00000008 0x000bc7f0e0000000

def z1476 : W := mkw 0x87c7c5b152176c52 0x087c7c5b152176c5 0xdfc7fff1f23ffc77 0x7dfc7fff1f23ffc7

def z1477 : W := mkw 0x1bff7786c05061b4 0x11bff7786c05061b 0xbbffff8fc00023fc 0x0bbffff8fc00023f

def z1478 : W := mkw 0x801db796c0000000 0x1801db796c000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z1479 : W := mkw 0xd017f79240106010 0x3d017f7924010601 0x9c47ff81c231e076 0x59c47ff81c231e07

def z1480 : W := mkw 0x0014238040106010 0x0001423804010601 0x9cfc7f81c231e076 0x59cfc7f81c231e07

def z1481 : W := mkw 0xfffff7ffd2172c42 0x3fffff7ffd2172c4 0xcffffffff03e3c0f 0x2cffffffff03e3c0

def z1482 : W := mkw 0xd017f792400a0401 0x3d017f792400a040 0x0007ff00000e0000 0x20007ff00000e000

def z1483 : W := mkw 0xfffff7fffb176c52 0x3fffff7fffb176c5 0xdffffffffffffc7f 0xfdffffffffffffc7

def z1484 : W := mkw 0x1fe34c003fad8000 0x41fe34c003fad800 0x0ffb80003fffc003 0xf0ffb80003fffc00

def z1485 : W := mkw 0xfffff7fffa177e52 0x3fffff7fffa177e5 0xfffffffffe3fffff 0xffffffffffe3ffff

def z1486 : W := mkw 0x000488902c3a3681 0x0000488902c3a368 0xe40780003c3e3f83 0xae40780003c3e3f8

def z1487 : W := mkw 0x0000080004b0e094 0x00000080004b0e09 0x940000000231e072 0x5940000000231e07

def z1488 : W := mkw 0x3aba624c80000000 0x03aba624c8000000 0x00b8780e00000008 0x000b8780e0000000

def z1489 : W := mkw 0x7bfef2ff80000000 0x37bfef2ff8000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z1490 : W := mkw 0x2968002593400960 0x8296800259340096 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1491 : W := mkw 0x000008002dbab681 0x4000008002dbab68 0xe40000003dfe3f83 0xae40000003dfe3f8

def z1492 : W := mkw 0x040008003ffdfbf4 0xc040008003ffdfbf 0xf40000003ffffff3 0xff40000003ffffff

def z1493 : W := mkw 0xe01cb3ffc0401b60 0xbe01cb3ffc0401b6 0xfcfc7fffcfc03ffe 0xcfcfc7fffcfc03ff

def z1494 : W := mkw 0x7aba724e80000000 0x37aba724e8000000 0x0bb878fe00000008 0x00bb878fe0000000

def z1495 : W := mkw 0xfbfbf67fbb401b60 0xbfbfbf67fbb401b6 0xfffbf8ffffc03fff 0xcfffbf8ffffc03ff

def z1496 : W := mkw 0x0400080016a58000 0x00400080016a5800 0x040000003fffc003 0xf040000003fffc00

def z1497 : W := mkw 0xfbfff7fffb001a40 0xbfbfff7fffb001a4 0xdffffffff2003c7f 0x4dffffffff2003c7

def z1498 : W := mkw 0x4686d0da12176c52 0x04686d0da12176c5 0xdf87f8fe323ffc7b 0x7df87f8fe323ffc7

def z1499 : W := mkw 0x854585b152050840 0x0854585b15205084 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1500 : W := mkw 0xfffff7fffb455b72 0xbfffff7fffb455b7 0xffffffffffc1ffff 0xdffffffffffc1fff

def z1501 : W := mkw 0x2be008693ff0fbf4 0x82be008693ff0fbf 0xf70000703ff1fff3 0xdf70000703ff1fff

def z1502 : W := mkw 0x0000080004b0e010 0x00000080004b0e01 0x940000000ff1e072 0xd940000000ff1e07

def z1503 : W := mkw 0x2be8086d84f0e1b4 0x02be8086d84f0e1b 0xbff800ffcff1e3fe 0xdbff800ffcff1e3f

def z1504 : W := mkw 0x0004188204f0e1b4 0x00004188204f0e1b 0xb400008e0ff1e3fa 0xdb400008e0ff1e3f

def z1505 : W := mkw 0x9ff7e7b15385c852 0x49ff7e7b15385c85 0x1bfffff1c3c1c074 0x51bfffff1c3c1c07

def z1506 : W := mkw 0x6beed0ffbb523fe1 0x86beed0ffbb523fe 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z1507 : W := mkw 0x4002500200000000 0x0400250020000000 0x0000780000000000 0x0000078000000000

def z1508 : W := mkw 0x2bfc33efc0507bf4 0x92bfc33efc0507bf 0xfbfc7fffc0003ffc 0x0fbfc7fffc0003ff

def z1509 : W := mkw 0xefefd5ffd2176c52 0x0efefd5ffd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1510 : W := mkw 0xfbff77efc0000000 0x3fbff77efc000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1511 : W := mkw 0x429ef3dee80a1601 0x1429ef3dee80a160 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1512 : W := mkw 0x0000080004306090 0x0000008000430609 0xb40000000e31e3f2 0xdb40000000e31e3f

def z1513 : W := mkw 0xbfffe7fdd2176c52 0x0bfffe7fdd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1514 : W := mkw 0xfbfff7ffc080c014 0x3fbfff7ffc080c01 0x0bffffffc001c00c 0x10bffffffc001c00

def z1515 : W := mkw 0x4286d9da6c3a7695 0x14286d9da6c3a769 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1516 : W := mkw 0x0000080004f0a1a4 0x00000080004f0a1a 0xa40000000df02382 0x8a40000000df0238

def z1517 : W := mkw 0xf55ff7ffd2176c52 0x3f55ff7ffd2176c5 0xdf47fffff23ffc7f 0x7df47fffff23ffc7

def z1518 : W := mkw 0xdff7f7927b0d0000 0x7dff7f7927b0d000 0x0307ff00300e0001 0x20307ff00300e000

def z1519 : W := mkw 0x2008086d84f0fbf4 0x82008086d84f0fbf 0xf40000ffcff1fffe 0xdf40000ffcff1fff

def z1520 : W := mkw 0xdfe3c4793b0f1e43 0x4dfe3c4793b0f1e4 0x43038070300e1c01 0x243038070300e1c0

def z1521 : W := mkw 0x7aba734ec0000000 0x37aba734ec000000 0x00f87f0fc000000c 0x000f87f0fc000000

def z1522 : W := mkw 0x5ab2720200000000 0x35ab272020000000 0x00b8780000000000 0x000b878000000000

def z1523 : W := mkw 0xfbfff7ffc0102080 0x3fbfff7ffc010208 0xabffffffc000238c 0x0abffffffc000238

def z1524 : W := mkw 0x4286d1da40106010 0x04286d1da4010601 0x9fc7ffffc231e07e 0x59fc7ffffc231e07

def z1525 : W := mkw 0x028008482c3a3681 0x0028008482c3a368 0xe480000e3c3e3f8b 0xae480000e3c3e3f8

def z1526 : W := mkw 0x000008002cf0f3b4 0x0000008002cf0f3b 0xf40000003ff1fff3 0xdf40000003ff1fff

def z1527 : W := mkw 0xfabbf65e80000000 0x3fabbf65e8000000 0x00bbf80e00000008 0x000bbf80e0000000

def z1528 : W := mkw 0x4286d0da00001281 0x04286d0da0000128 0x2b87f8fe00000388 0x02b87f8fe0000038

def z1529 : W := mkw 0x00183b06c4f0e1b4 0x100183b06c4f0e1b 0xb4f87f0fcff1e3fe 0xdb4f87f0fcff1e3f

def z1530 : W := mkw 0x001c3386c0808000 0x1001c3386c080800 0x08fc7f8fc3c1c00c 0x508fc7f8fc3c1c00

def z1531 : W := mkw 0x2008006dbb401b60 0x82008006dbb401b6 0xfcf800ffffc03fff 0xcfcf800ffffc03ff

def z1532 : W := mkw 0xc147d5b340000000 0x0c147d5b34000000 0x0b47fff1c0000004 0x00b47fff1c000000

def z1533 : W := mkw 0x1bf3662100000000 0x01bf366210000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z1534 : W := mkw 0x9157e7b140000000 0x09157e7b14000000 0x0b47fff1c0000004 0x00b47fff1c000000

def z1535 : W := mkw 0x7abe73cec0106010 0x37abe73cec010601 0x9cfc7f8fc231e07e 0x59cfc7f8fc231e07

def z1536 : W := mkw 0xe286d0fb00000000 0x2e286d0fb0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1537 : W := mkw 0x0014328200000000 0x0001432820000000 0x08fc7f8e00000008 0x008fc7f8e0000000

def z1538 : W := mkw 0x0004889004322480 0x0000488900432248 0xef0780f03c3e3f83 0xaef0780f03c3e3f8

def z1539 : W := mkw 0xd29ff7dec0000000 0x3d29ff7dec000000 0x0bffffffc000000c 0x00bffffffc000000

def z1540 : W := mkw 0x001c3386c0d0e134 0x1001c3386c0d0e13 0x9cfc7f8fc3f1e07e 0x59cfc7f8fc3f1e07

def z1541 : W := mkw 0x2aa8084cad6813a1 0x82aa8084cad6813a 0x20b8000e0dc00388 0x820b8000e0dc0038

def z1542 : W := mkw 0xdbfff796c0000000 0x3dbfff796c000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1543 : W := mkw 0x1bf3660000808000 0x01bf366000080800 0x0bffff0003c1c000 0x50bffff0003c1c00

def z1544 : W := mkw 0x0000080016f0e9f4 0x00000080016f0e9f 0xf40000003ff1fff3 0xdf40000003ff1fff

def z1545 : W := mkw 0x00000800043a2481 0x000000800043a248 0xa40000000c3e2382 0xaa40000000c3e238

def z1546 : W := mkw 0xbbff77a7c0000000 0x3bbff77a7c000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1547 : W := mkw 0x000c1986c47061b0 0x0000c1986c47061b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1548 : W := mkw 0x87c58df97e3f7ed3 0x087c58df97e3f7ed 0xffc787fffe3fffff 0xfffc787fffe3ffff

def z1549 : W := mkw 0x00102a0004a08000 0x000102a0004a0800 0x047807000ff1c002 0xd047807000ff1c00

def z1550 : W := mkw 0x000008003f3a3ec1 0x8000008003f3a3ec 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1551 : W := mkw 0xfffff7fffb050000 0x3fffff7fffb05000 0x0fffffffffffc00f 0xf0fffffffffffc00

def z1552 : W := mkw 0x3bfb662593400960 0x83bfb66259340096 0x1bffff01c3c00074 0x41bffff01c3c0007

def z1553 : W := mkw 0x6bea406dbb481b61 0x86bea406dbb481b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1554 : W := mkw 0x0010220000000000 0x0001022000000000 0x00047f0000000000 0x000047f000000000

def z1555 : W := mkw 0xbd7db7b7d2176c52 0x3bd7db7b7d2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1556 : W := mkw 0x9d712f217fbfec52 0x49d712f217fbfec5 0xd4780701fffffc77 0xfd4780701fffffc7

def z1557 : W := mkw 0x028248002c3a3681 0x0028248002c3a368 0xe70380003c3e3f83 0xae70380003c3e3f8

def z1558 : W := mkw 0x1ff36e483fad9200 0x41ff36e483fad920 0x4fffff703fffdc03 0xf4fffff703fffdc0

def z1559 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x03bfff003dffc001 0xb03bfff003dffc00

def z1560 : W := mkw 0x1ff36e003fad8840 0x41ff36e003fad884 0xdfffff003ffffc73 0xfdfffff003ffffc7

def z1561 : W := mkw 0x1fe34c003fad8000 0x41fe34c003fad800 0x03038000303fc001 0x303038000303fc00

def z1562 : W := mkw 0xbffb6725d2054852 0x3bffb6725d205485 0x1fffff01f23fc077 0x71fffff01f23fc07

def z1563 : W := mkw 0xfbfff7fffb527f72 0xbfbfff7fffb527f7 0xffffffffffc03fff 0xcffffffffffc03ff

def z1564 : W := mkw 0x001c328680000000 0x1001c32868000000 0x08bc788e00000008 0x008bc788e0000000

def z1565 : W := mkw 0x4286d8da2dbab681 0x44286d8da2dbab68 0xef87f8fe3dfe3f8b 0xaef87f8fe3dfe3f8

def z1566 : W := mkw 0xbd6585b152176c52 0x2bd6585b152176c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1567 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x007c7f01c0000004 0x0007c7f01c000000

def z1568 : W := mkw 0x85458db17fad8000 0x485458db17fad800 0x0f4787f1ffffc007 0xf0f4787f1ffffc00

def z1569 : W := mkw 0x5292724a00000000 0x35292724a0000000 0x0080780e00000008 0x00080780e0000000

def z1570 : W := mkw 0x001ca394c0d2e534 0x1001ca394c0d2e53 0xdf7f87f1f3fffc77 0x7df7f87f1f3fffc7

def z1571 : W := mkw 0xffe7d5fb52176c52 0x2ffe7d5fb52176c5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z1572 : W := mkw 0x4286d0da000a0401 0x04286d0da000a040 0x0b87f8fe000e0008 0x20b87f8fe000e000

def z1573 : W := mkw 0xfbfff7b7c0000000 0x3fbfff7b7c000000 0x0bffff01c0000004 0x00bffff01c000000

def z1574 : W := mkw 0x2fe8086dbfffff72 0xc2fe8086dbfffff7 0xfff800ffffffffff 0xffff800fffffffff

def z1575 : W := mkw 0x3bfb664ca9401320 0x83bfb664ca940132 0x2bffff0e0dc00388 0x82bffff0e0dc0038

def z1576 : W := mkw 0x2bfc33effb507bf4 0x92bfc33effb507bf 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z1577 : W := mkw 0x5aa6d8da2d3a3681 0x45aa6d8da2d3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1578 : W := mkw 0xfffff7fffb177e52 0xbfffff7fffb177e5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1579 : W := mkw 0x1bf7768200000000 0x01bf776820000000 0x0bffff8e00000008 0x00bffff8e0000000

def z1580 : W := mkw 0x83c7c5b140000000 0x083c7c5b14000000 0x0bc7fff1c0000004 0x00bc7fff1c000000

def z1581 : W := mkw 0xd417f79240050000 0x3d417f7924005000 0x0007ff00003fc000 0x30007ff00003fc00

def z1582 : W := mkw 0x00048890043a2481 0x000048890043a248 0x00078000003e0000 0x200078000003e000

def z1583 : W := mkw 0x0286c8d82c3a3600 0x00286c8d82c3a360 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1584 : W := mkw 0x0282400028000000 0x0028240002800000 0x0f87f8003c000003 0x80f87f8003c00000

def z1585 : W := mkw 0xd417f79252176c52 0x3d417f79252176c5 0xd407ff00323ffc73 0x7d407ff00323ffc7

def z1586 : W := mkw 0x2be8086dbf681b60 0x82be8086dbf681b6 0xfff800fffffe3fff 0xefff800fffffe3ff

def z1587 : W := mkw 0x5bf7f6da00123681 0x05bf7f6da0012368 0xebfffffe00003f88 0x0ebfffffe00003f8

def z1588 : W := mkw 0x3bfa626d80000000 0x03bfa626d8000000 0x0bf878ffc000000c 0x00bf878ffc000000

def z1589 : W := mkw 0xd01ff796c0000000 0x3d01ff796c000000 0x007fff01c0000004 0x0007fff01c000000

def z1590 : W := mkw 0x14136e0004ad8000 0x414136e0004ad800 0x00bfff000dffc000 0xb00bfff000dffc00

def z1591 : W := mkw 0x14034c0004ad8000 0x414034c0004ad800 0x00038000003fc000 0x300038000003fc00

def z1592 : W := mkw 0xfbe3cc792c3a3681 0x2fbe3cc792c3a368 0xe70380703c3e3f83 0xae70380703c3e3f8

def z1593 : W := mkw 0x0bf022003b000000 0x00bf022003b00000 0x0ffc7f003fc00003 0xc0ffc7f003fc0000

def z1594 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0xafffff8e3fffe38b 0xfafffff8e3fffe38

def z1595 : W := mkw 0xd017f79240000000 0x3d017f7924000000 0x0887ff8e00000008 0x00887ff8e0000000

def z1596 : W := mkw 0x4296f3da40000000 0x14296f3da4000000 0x0b87fffe00000008 0x00b87fffe0000000

def z1597 : W := mkw 0xe15db7ffc0000000 0x3e15db7ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1598 : W := mkw 0x3ff36e693fad9a40 0xc3ff36e693fad9a4 0xeffffffe3fffff8b 0xfeffffffe3fffff8

def z1599 : W := mkw 0xb9793727c0000000 0x3b9793727c000000 0x00f87f0fc000000c 0x000f87f0fc000000

def z1600 : W := mkw 0xc417ff9244bfe497 0x1c417ff9244bfe49 0x0007ff00003fc000 0x30007ff00003fc00

def z1601 : W := mkw 0x429ef2de80000000 0x1429ef2de8000000 0x0bbff8fe00000008 0x00bbff8fe0000000

def z1602 : W := mkw 0x0004118240106010 0x0000411824010601 0x9cc47f8fc231e07e 0x59cc47f8fc231e07

def z1603 : W := mkw 0x400498922c3a3681 0x0400498922c3a368 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1604 : W := mkw 0x2fe90c6dbfed9b60 0xc2fe90c6dbfed9b6 0xffff87ffffffffff 0xfffff87fffffffff

def z1605 : W := mkw 0xfbfff7ffc05061b4 0x3fbfff7ffc05061b 0xbfffffffcfc023fe 0xcbfffffffcfc023f

def z1606 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0x200000000c3e0380 0xa200000000c3e038

def z1607 : W := mkw 0xfbfff7fffb001a40 0xbfbfff7fffb001a4 0x4fffffffffc01c0f 0xc4fffffffffc01c0

def z1608 : W := mkw 0xc01cbb96c4f0e1b4 0x3c01cbb96c4f0e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1609 : W := mkw 0x00048890043a2481 0x000048890043a248 0xcf0780f0303e3c03 0x2cf0780f0303e3c0

def z1610 : W := mkw 0xdbf3e61000000000 0x2dbf3e6100000000 0x0bffff0000000000 0x00bffff000000000

def z1611 : W := mkw 0x297c33a7d3400960 0x9297c33a7d340096 0x18fc7f8fc3c0007c 0x418fc7f8fc3c0007

def z1612 : W := mkw 0x400498da043a3681 0x0400498da043a368 0xe00000fe003e3f88 0x2e00000fe003e3f8

def z1613 : W := mkw 0xc7c7d5fb7a0f1e43 0x0c7c7d5fb7a0f1e4 0x4bc7fffff00e1c0d 0x24bc7fffff00e1c0

def z1614 : W := mkw 0xbbf3662100000000 0x2bbf366210000000 0x0bffff0000000000 0x00bffff000000000

def z1615 : W := mkw 0xfbfff7ffc0004010 0x3fbfff7ffc000401 0x1bffffffc201c07c 0x51bffffffc201c07

def z1616 : W := mkw 0x2148006d92401b60 0x82148006d92401b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1617 : W := mkw 0x9ff3672152054852 0x09ff367215205485 0x1bffff01c201c074 0x51bffff01c201c07

def z1618 : W := mkw 0x4aa6d8da2d3a3681 0x04aa6d8da2d3a368 0xefbff8fe3dfe3f8b 0xaefbff8fe3dfe3f8

def z1619 : W := mkw 0xfbfff7ffe8123681 0x3fbfff7ffe812368 0xeffffffffc003f8f 0x8effffffffc003f8

def z1620 : W := mkw 0x4286d0da00001200 0x04286d0da0000120 0xeb87f8fe00003f88 0x0eb87f8fe00003f8

def z1621 : W := mkw 0xfbfbe67dbb401b60 0xafbfbe67dbb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1622 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0x53478771f23fdc75 0x753478771f23fdc7

def z1623 : W := mkw 0x2be8006da9401b60 0x82be8006da9401b6 0xfbf800ffcdc03ffc 0x8fbf800ffcdc03ff

def z1624 : W := mkw 0x00183a0684e081a4 0x100183a0684e081a 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1625 : W := mkw 0xc286d1fb40126c52 0x0c286d1fb40126c5 0xdb87f8ffc0003c7c 0x0db87f8ffc0003c7

def z1626 : W := mkw 0xd417ff9244bfe493 0x4d417ff9244bfe49 0x0007ff00003fc000 0x30007ff00003fc00

def z1627 : W := mkw 0xaffdb7ffd2176c52 0x1affdb7ffd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1628 : W := mkw 0x6bea506fbb401b60 0x86bea506fbb401b6 0xfff878ffffc03fff 0xcfff878ffffc03ff

def z1629 : W := mkw 0x1d712e003fbfb681 0x41d712e003fbfb68 0xe47807003fffff83 0xfe47807003fffff8

def z1630 : W := mkw 0xf97ff7b7d3400960 0xbf97ff7b7d340096 0x107fff01c3c00074 0x4107fff01c3c0007

def z1631 : W := mkw 0xfbfff7fffb401320 0xbfbfff7fffb40132 0x2fffffffffc0038f 0xc2fffffffffc0038

def z1632 : W := mkw 0xfbfff7ffe81a3681 0x3fbfff7ffe81a368 0xebfffffff00e3f8d 0x2ebfffffff00e3f8

def z1633 : W := mkw 0xfbfff7ffe8001200 0x3fbfff7ffe800120 0x4bfffffff0001c0d 0x04bfffffff0001c0

def z1634 : W := mkw 0x040008003fed8120 0x4040008003fed812 0xb40000003fffe3f3 0xfb40000003fffe3f

def z1635 : W := mkw 0xfabff7dec0000000 0x3fabff7dec000000 0x0bbffffe00000008 0x00bbffffe0000000

def z1636 : W := mkw 0xfbfbf77fc0000000 0x3fbfbf77fc000000 0x03fbff7fc000000c 0x003fbff7fc000000

def z1637 : W := mkw 0x4282584a2c281281 0x04282584a2c28128 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1638 : W := mkw 0x00182a0484f0e1b4 0x000182a0484f0e1b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1639 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0x0307f87000000000 0x00307f8700000000

def z1640 : W := mkw 0x4286c8d82c3a3681 0x04286c8d82c3a368 0xef0780f03c3e3f83 0xaef0780f03c3e3f8

def z1641 : W := mkw 0x001cb396c0122400 0x1001cb396c012240 0xcffffffff03e3c0f 0x2cffffffff03e3c0

def z1642 : W := mkw 0x16936e002cad8000 0x416936e002cad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1643 : W := mkw 0x7aba724ea9001200 0xb7aba724ea900120 0x00b8780e00000008 0x000b8780e0000000

def z1644 : W := mkw 0x2aa8084cad7a37a1 0x82aa8084cad7a37a 0xe4b8000e3dfe3f8b 0xae4b8000e3dfe3f8

def z1645 : W := mkw 0xfbfff7ffe8000000 0x3fbfff7ffe800000 0x0ffffffffc00000f 0x80ffffffffc00000

def z1646 : W := mkw 0x040008003fffff72 0xc040008003fffff7 0xf40000003ffffff3 0xff40000003ffffff

def z1647 : W := mkw 0x6be6d0fb3b001a40 0x86be6d0fb3b001a4 0x4b87f8fe30001c09 0x04b87f8fe30001c0

def z1648 : W := mkw 0xe00c91ffc0527ff3 0x8e00c91ffc0527ff 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1649 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xbc4407000ff1e3f2 0xdbc4407000ff1e3f

def z1650 : W := mkw 0x014409a17ff0fbf4 0x8014409a17ff0fbf 0xff4407f1fff1fff7 0xdff4407f1fff1fff

def z1651 : W := mkw 0xc687d5da40176412 0x0c687d5da4017641 0x0b87fffe003fc008 0x30b87fffe003fc00

def z1652 : W := mkw 0x1bf7e69000000000 0x01bf7e6900000000 0x0bfffff000000000 0x00bfffff00000000

def z1653 : W := mkw 0x4286d0da28001200 0x04286d0da2800120 0x4b87f8fe30001c09 0x04b87f8fe30001c0

def z1654 : W := mkw 0x2be8086dbf681be1 0x82be8086dbf681be 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1655 : W := mkw 0x001c2b84c4f0e1b4 0x1001c2b84c4f0e1b 0xbc7c0781cff1e3f6 0xdbc7c0781cff1e3f

def z1656 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0xec80008e3c3e3f8b 0xaec80008e3c3e3f8

def z1657 : W := mkw 0x85458db17fbffed3 0x485458db17fbffed 0xff4787f1fffffff7 0xfff4787f1fffffff

def z1658 : W := mkw 0x2bea406dbb481b60 0x82bea406dbb481b6 0xfffb80ffffce3fff 0xefffb80ffffce3ff

def z1659 : W := mkw 0x1ff3660000050000 0x01ff366000005000 0x0bffff00003fc000 0x30bffff00003fc00

def z1660 : W := mkw 0x0010220000000000 0x0001022000000000 0x00b8780000000000 0x000b878000000000

def z1661 : W := mkw 0xe7cfd5ffd2176c52 0x3e7cfd5ffd2176c5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z1662 : W := mkw 0x6beed0ff92122c40 0x06beed0ff92122c4 0xdffff8fff23e3c7f 0x6dffff8fff23e3c7

def z1663 : W := mkw 0x001c3386c0106010 0x1001c3386c010601 0x08fc7f8fc031c00c 0x108fc7f8fc031c00

def z1664 : W := mkw 0x501a720680000000 0x3501a72068000000 0x00b8780e00000008 0x000b8780e0000000

def z1665 : W := mkw 0x2ab8324ea9401320 0x92ab8324ea940132 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1666 : W := mkw 0x1ff36e0016a58000 0x01ff36e0016a5800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1667 : W := mkw 0x85458db156376cd2 0x085458db156376cd 0xff4787f1fe3ffff7 0xfff4787f1fe3ffff

def z1668 : W := mkw 0xfbfff7ffe9401320 0xbfbfff7ffe940132 0xbfffffffcfc023fe 0xcbfffffffcfc023f

def z1669 : W := mkw 0x040008003ffff7b5 0x4040008003ffff7b 0xf40000003ffffff3 0xff40000003ffffff

def z1670 : W := mkw 0xf83ff796c0000000 0x3f83ff796c000000 0x003fff0000000000 0x0003fff000000000

def z1671 : W := mkw 0xfbefd5ffc0000000 0x3fbefd5ffc000000 0x0b87f8ffc000000c 0x00b87f8ffc000000

def z1672 : W := mkw 0x4286d0da00102000 0x04286d0da0010200 0x8f87f8fe0030200a 0x08f87f8fe0030200

def z1673 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xf0f800ffcfc03ffc 0xcf0f800ffcfc03ff

def z1674 : W := mkw 0x0400080017f5e1b4 0x40400080017f5e1b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1675 : W := mkw 0x040008003fad9281 0x4040008003fad928 0x240000003fffc383 0xf240000003fffc38

def z1676 : W := mkw 0x6aba7a4eade893a5 0x96aba7a4eade893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1677 : W := mkw 0x040008003fed81a4 0x4040008003fed81a 0x240000003fffc383 0xf240000003fffc38

def z1678 : W := mkw 0xc286d1fb40000000 0x0c286d1fb4000000 0x0b87f8ffc000000c 0x00b87f8ffc000000

def z1679 : W := mkw 0x1d792f04fffde1b4 0x51d792f04fffde1b 0xb4780701ffffe3f7 0xfb4780701ffffe3f

def z1680 : W := mkw 0x000008002c3a7ed3 0x0000008002c3a7ed 0xf40000003c3e3ff3 0xaf40000003c3e3ff

def z1681 : W := mkw 0xfffff7ffd385c852 0x7fffff7ffd385c85 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1682 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x00ffff000fffc000 0xf00ffff000fffc00

def z1683 : W := mkw 0xfbfef3ffc0000000 0x3fbfef3ffc000000 0x0bf878ffc000000c 0x00bf878ffc000000

def z1684 : W := mkw 0x0004098044b0e094 0x00004098044b0e09 0x9c440781c231e076 0x59c440781c231e07

def z1685 : W := mkw 0xc407d59240176412 0x0c407d5924017641 0x0007ff00003fc000 0x30007ff00003fc00

def z1686 : W := mkw 0xfab7f7da40000000 0x3fab7f7da4000000 0x0007ff0000000000 0x00007ff000000000

def z1687 : W := mkw 0xc7c3cc793e3f7ed3 0x0c7c3cc793e3f7ed 0xf70380703e3ffff3 0xff70380703e3ffff

def z1688 : W := mkw 0xfbfff7ffe9000000 0x3fbfff7ffe900000 0x0bffffffcdc0000c 0x80bffffffcdc0000

def z1689 : W := mkw 0x05410c213fed9b60 0xc05410c213fed9b6 0xff4787f1fffffff7 0xfff4787f1fffffff

def z1690 : W := mkw 0x4282504a28001200 0x04282504a2800120 0x2080780e0c000388 0x82080780e0c00038

def z1691 : W := mkw 0x00000800043a3681 0x000000800043a368 0xe0000000003e3f80 0x2e0000000003e3f8

def z1692 : W := mkw 0x0400080004fde1b4 0x40400080004fde1b 0xb40000000fffe3f2 0xfb40000000fffe3f

def z1693 : W := mkw 0xfbfff7ffe8001200 0x3fbfff7ffe800120 0x2bffffffcc00038c 0x82bffffffcc00038

def z1694 : W := mkw 0x7bf3664800000000 0x27bf366480000000 0x0bffff0000000000 0x00bffff000000000

def z1695 : W := mkw 0x197d3786c0000000 0x1197d3786c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1696 : W := mkw 0x7abef2dea9401320 0xb7abef2dea940132 0xefbff8fe3dc03f8b 0x8efbff8fe3dc03f8

def z1697 : W := mkw 0x14136600000d0000 0x414136600000d000 0x0007ff00000e0000 0x20007ff00000e000

def z1698 : W := mkw 0xfabef3ffe9401b60 0xbfabef3ffe9401b6 0xf0b878ffcdc03ffc 0x8f0b878ffcdc03ff

def z1699 : W := mkw 0x0004098044306090 0x0000409804430609 0xbc440781ce31e3f6 0xdbc440781ce31e3f

def z1700 : W := mkw 0xd417f79240070402 0x3d417f7924007040 0x0007ff00000e0000 0x20007ff00000e000

def z1701 : W := mkw 0x855db7b7d2c5c976 0x1855db7b7d2c5c97 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1702 : W := mkw 0xebefd5ffc0000000 0x0ebefd5ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1703 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0xe00000000c003f80 0x8e00000000c003f8

def z1704 : W := mkw 0xfbfff7ffc0126c52 0x3fbfff7ffc0126c5 0xdfffffffc231fc7e 0x5dfffffffc231fc7

def z1705 : W := mkw 0xbbffe7fdc0000000 0x0bbffe7fdc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1706 : W := mkw 0x1ff36e003fad9200 0x41ff36e003fad920 0xefffff003fffff83 0xfefffff003fffff8

def z1707 : W := mkw 0xfbfff7ffc0106094 0x3fbfff7ffc010609 0x0bffffffc000000c 0x00bffffffc000000

def z1708 : W := mkw 0xfffff7ffd2d7ed76 0x3fffff7ffd2d7ed7 0xdffffffff3fffc7f 0x7dffffffff3fffc7

def z1709 : W := mkw 0x028248002c280000 0x0028248002c28000 0x070380003c3e0003 0xa070380003c3e000

def z1710 : W := mkw 0x7aa6d0da00000000 0x27aa6d0da0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1711 : W := mkw 0xf15ff7ffc0000000 0x3f15ff7ffc000000 0x0b47ffffc000000c 0x00b47ffffc000000

def z1712 : W := mkw 0x9417ff9244bfe496 0x59417ff9244bfe49 0x0007ff00003fc000 0x30007ff00003fc00

def z1713 : W := mkw 0xfbfff7ffd2000840 0x3fbfff7ffd200084 0x1bffffffc200007c 0x41bffffffc200007

def z1714 : W := mkw 0x001c3b86c4e0c1b4 0x1001c3b86c4e0c1b 0x38fc7f8fcfc1c3fc 0xd38fc7f8fcfc1c3f

def z1715 : W := mkw 0x000008003f3a3681 0x0000008003f3a368 0xe40000003ffe3f83 0xee40000003ffe3f8

def z1716 : W := mkw 0x9d75afb17fbfec52 0x49d75afb17fbfec5 0xdf7f87f1fffffc77 0xfdf7f87f1fffffc7

def z1717 : W := mkw 0x000008002c383281 0x0000008002c38328 0xa40000000c302382 0x8a40000000c30238

def z1718 : W := mkw 0xfbfff7fffb401b60 0xbfbfff7fffb401b6 0xfbfffffff0003ffd 0x0fbfffffff0003ff

def z1719 : W := mkw 0x00182b04ecfaf7b5 0x100182b04ecfaf7b 0xf4780701fffffff7 0xff4780701fffffff

def z1720 : W := mkw 0xfbe3c47900000000 0x2fbe3c4790000000 0x0b87f87000000000 0x00b87f8700000000

def z1721 : W := mkw 0x4286d9da6c3a7691 0x04286d9da6c3a769 0xef87fffe3c3fff8b 0xbef87fffe3c3fff8

def z1722 : W := mkw 0x1bf7778240000000 0x11bf777824000000 0x0bffff0000000000 0x00bffff000000000

def z1723 : W := mkw 0x0be80025bb400960 0x00be80025bb40096 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1724 : W := mkw 0x028488d82c3a3681 0x0028488d82c3a368 0xef8780fe3c3e3f8b 0xaef8780fe3c3e3f8

def z1725 : W := mkw 0x7ab2724a00000000 0x37ab2724a0000000 0x0000780000000000 0x0000078000000000

def z1726 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x0f0780003fffc003 0xf0f0780003fffc00

def z1727 : W := mkw 0xa00c91ffc0527ff6 0x9a00c91ffc0527ff 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1728 : W := mkw 0xfffff7ffd2577f72 0xbfffff7ffd2577f7 0xfffffffff23fffff 0x7fffffffff23ffff

def z1729 : W := mkw 0x2bf8326f80000000 0x12bf8326f8000000 0x0bf878ffc000000c 0x00bf878ffc000000

def z1730 : W := mkw 0xfbfff7ffc0d0e1b4 0x3fbfff7ffc0d0e1b 0xbbffffffc3c1e3fc 0x5bbffffffc3c1e3f

def z1731 : W := mkw 0xfbfff7ffc05061b4 0x3fbfff7ffc05061b 0xbfffffffc231e3fe 0x5bfffffffc231e3f

def z1732 : W := mkw 0x054008213fad8840 0x4054008213fad884 0xdf4000f1fffffc77 0xfdf4000f1fffffc7

def z1733 : W := mkw 0x1eb36e002dad8000 0x41eb36e002dad800 0x0fbfff003dffc003 0xb0fbfff003dffc00

def z1734 : W := mkw 0x2968006d93401b60 0x82968006d93401b6 0xfcf800ffcfc03ffe 0xcfcf800ffcfc03ff

def z1735 : W := mkw 0x000008002c281281 0x0000008002c28128 0x240000003c3e0383 0xa240000003c3e038

def z1736 : W := mkw 0x840585b140176c52 0x0840585b140176c5 0xdf0787f1f03ffc77 0x3df0787f1f03ffc7

def z1737 : W := mkw 0x0008080484e081a4 0x00008080484e081a 0xbcf8008fcfc023fe 0xcbcf8008fcfc023f

def z1738 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xbcf800000ff1e3f2 0xdbcf800000ff1e3f

def z1739 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xdfff87f1fffffc77 0xfdfff87f1fffffc7

def z1740 : W := mkw 0x0000080017f0e9f4 0x80000080017f0e9f 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1741 : W := mkw 0xfbfff7ffc0404134 0x3fbfff7ffc040413 0x1bffffffc000007c 0x01bffffffc000007

def z1742 : W := mkw 0xfbfff7fffb0a1e41 0xbfbfff7fffb0a1e4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1743 : W := mkw 0x9ff7e7b17b1f6c52 0x49ff7e7b17b1f6c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z1744 : W := mkw 0x0140082116f0e9f4 0x00140082116f0e9f 0xff4000f1fff1fff7 0xdff4000f1fff1fff

def z1745 : W := mkw 0xb97db7b7c0000000 0x3b97db7b7c000000 0x0bffffffc000000c 0x00bffffffc000000

def z1746 : W := mkw 0xfbfff7ffc0021601 0x3fbfff7ffc002160 0x4bffffffc0001c0c 0x04bffffffc0001c0

def z1747 : W := mkw 0x6be6d0fb00000000 0x06be6d0fb0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1748 : W := mkw 0x0000080004b0e094 0x00000080004b0e09 0xa40000000c31e382 0x9a40000000c31e38

def z1749 : W := mkw 0xfffff7ffd2172400 0x3fffff7ffd217240 0xcffffffff23ffc0f 0x7cffffffff23ffc0

def z1750 : W := mkw 0xebefd5fffb401b60 0x8ebefd5fffb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1751 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x0cf800003fffc003 0xf0cf800003fffc00

def z1752 : W := mkw 0x0000080004e081a4 0x00000080004e081a 0xb40000000fc023f2 0xcb40000000fc023f

def z1753 : W := mkw 0x000c1986c4f0e1b4 0x1000c1986c4f0e1b 0xbc44078fcff1e3fe 0xdbc44078fcff1e3f

def z1754 : W := mkw 0x0000080004a08000 0x00000080004a0800 0x0c4407000ff1c002 0xd0c4407000ff1c00

def z1755 : W := mkw 0x2aa8006da9401b60 0x82aa8006da9401b6 0xfcf800ffcfc03ffe 0xcfcf800ffcfc03ff

def z1756 : W := mkw 0x000008003fe09be4 0x8000008003fe09be 0xf40000003fc03ff3 0xcf40000003fc03ff

def z1757 : W := mkw 0x6aaa504ea9401320 0x86aaa504ea940132 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1758 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x03bbf80000000000 0x003bbf8000000000

def z1759 : W := mkw 0xc7c7d5fb52177ed3 0x0c7c7d5fb52177ed 0xffc7fffff23fffff 0x7ffc7fffff23ffff

def z1760 : W := mkw 0x000008002c382080 0x0000008002c38208 0xa40000003c3e2383 0xaa40000003c3e238

def z1761 : W := mkw 0x0004108200000000 0x0000410820000000 0xac84788e0c00238a 0x8ac84788e0c00238

def z1762 : W := mkw 0x7bfa726fbb001a40 0xb7bfa726fbb001a4 0x43b8787e30001c09 0x043b8787e30001c0

def z1763 : W := mkw 0x84058d9044f7e5b6 0x084058d9044f7e5b 0xb40787000fffe3f2 0xfb40787000fffe3f

def z1764 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x0fffffffc231c00e 0x50fffffffc231c00

def z1765 : W := mkw 0xe00c91ffc05277b5 0x3e00c91ffc05277b 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1766 : W := mkw 0xfbe7d5fb40000000 0x2fbe7d5fb4000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z1767 : W := mkw 0x2bec19effff0fbf4 0x92bec19effff0fbf 0xfff800fffff1ffff 0xdfff800fffff1fff

def z1768 : W := mkw 0x7aba724e80000000 0x37aba724e8000000 0x08fc7f0e00000008 0x008fc7f0e0000000

def z1769 : W := mkw 0xfbfff7ffe9001200 0xbfbfff7ffe900120 0x0bffffffc000000c 0x00bffffffc000000

def z1770 : W := mkw 0x1ff36e0004ad8000 0x41ff36e0004ad800 0x0fffff000fffc002 0xf0fffff000fffc00

def z1771 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xe307f8fe303e3f89 0x2e307f8fe303e3f8

def z1772 : W := mkw 0x6aa6d8da2d3a3681 0x86aa6d8da2d3a368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1773 : W := mkw 0x04010c003fad8000 0x404010c003fad800 0x040787003fffc003 0xf040787003fffc00

def z1774 : W := mkw 0x201c33efc0401b60 0x9201c33efc0401b6 0xf8fc7fffc0003ffc 0x0f8fc7fffc0003ff

def z1775 : W := mkw 0x0286d8922c3a2480 0x00286d8922c3a248 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z1776 : W := mkw 0x4000184a2c3a3681 0x04000184a2c3a368 0xe400000e3c3e3f8b 0xae400000e3c3e3f8

def z1777 : W := mkw 0x5417ff9244bfe495 0x55417ff9244bfe49 0x0007ff00003fc000 0x30007ff00003fc00

def z1778 : W := mkw 0x1ff36e483fad9200 0x41ff36e483fad920 0x2fffff0e3fffc38b 0xf2fffff0e3fffc38

def z1779 : W := mkw 0xfbf7f7fb7b001a40 0xbfbf7f7fb7b001a4 0x4307ff7030001c01 0x04307ff7030001c0

def z1780 : W := mkw 0x6aaa504e80000000 0x06aaa504e8000000 0x00b8780e00000008 0x000b8780e0000000

def z1781 : W := mkw 0x7aba724e804001a4 0x37aba724e804001a 0x20b8780e00000388 0x020b8780e0000038

def z1782 : W := mkw 0x428ed0de80400120 0x0428ed0de8040012 0xbffff8ffcfc023fe 0xcbffff8ffcfc023f

def z1783 : W := mkw 0x1bf3664828001200 0x01bf366482800120 0xeffffffe3c003f8b 0x8effffffe3c003f8

def z1784 : W := mkw 0x000008002c7a3fe1 0x8000008002c7a3fe 0xf40000003c3e3ff3 0xaf40000003c3e3ff

def z1785 : W := mkw 0x85410d217fadc852 0x485410d217fadc85 0x14400701ffffc077 0xf14400701ffffc07

def z1786 : W := mkw 0xfbf3e67900000000 0x2fbf3e6790000000 0x03bbf87000000000 0x003bbf8700000000

def z1787 : W := mkw 0xdbf7f7927b000000 0x3dbf7f7927b00000 0x0fffff003fc00003 0xc0fffff003fc0000

def z1788 : W := mkw 0x3ffb666dbb4d1b60 0xc3ffb666dbb4d1b6 0xffffffffffce3fff 0xeffffffffffce3ff

def z1789 : W := mkw 0xfffff7ffd2074c52 0x3fffff7ffd2074c5 0x5bfffffff20fdc7d 0x75bfffffff20fdc7

def z1790 : W := mkw 0x6beac87dbf7a3fe1 0x86beac87dbf7a3fe 0xfffb80fffffe3fff 0xefffb80fffffe3ff

def z1791 : W := mkw 0x429e73cec0000000 0x1429e73cec000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z1792 : W := mkw 0xfffff7ffd3454972 0xbfffff7ffd345497 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1793 : W := mkw 0x7aba734ec0c0c134 0x37aba734ec0c0c13 0x10f87f0fc3c1c07c 0x510f87f0fc3c1c07

def z1794 : W := mkw 0x7fe3c4793b0f1e41 0xc7fe3c4793b0f1e4 0x43038070300e1c01 0x243038070300e1c0

def z1795 : W := mkw 0x028008482c281200 0x0028008482c28120 0xef8000fe3c3e3f8b 0xaef8000fe3c3e3f8

def z1796 : W := mkw 0x855dafb5d6f7edf6 0x1855dafb5d6f7edf 0xff7f87f1fffffff7 0xfff7f87f1fffffff

def z1797 : W := mkw 0x8541853152074c52 0x08541853152074c5 0x5f478771f23fdc77 0x75f478771f23fdc7

def z1798 : W := mkw 0xfbfff7ffc0401b60 0xbfbfff7ffc0401b6 0xffffffffcfc03ffe 0xcffffffffcfc03ff

def z1799 : W := mkw 0xfbfff7ffe8401b60 0xbfbfff7ffe8401b6 0xfffffffffc003fff 0x8fffffffffc003ff

def z1800 : W := mkw 0x04000800043f6493 0x004000800043f649 0x00000000003fc000 0x300000000003fc00

def z1801 : W := mkw 0x7abef3dec0000000 0x37abef3dec000000 0x0bffffffc000000c 0x00bffffffc000000

def z1802 : W := mkw 0x85418c313faf8c42 0x485418c313faf8c4 0x470380703fffdc03 0xf470380703fffdc0

def z1803 : W := mkw 0x1ff366003b8d8000 0x41ff366003b8d800 0x0bffff0033cfc001 0x70bffff0033cfc00

def z1804 : W := mkw 0x4286d0da28081201 0x04286d0da2808120 0x0b87f8fe00000008 0x00b87f8fe0000000

def z1805 : W := mkw 0x3ff36e213fad8840 0xc3ff36e213fad884 0x0fffff003fffc003 0xf0fffff003fffc00

def z1806 : W := mkw 0x040008003fedc134 0x4040008003fedc13 0x140000003fffc073 0xf140000003fffc07

def z1807 : W := mkw 0xd017f79240122481 0x3d017f7924012248 0x0007ff0000000000 0x00007ff000000000

def z1808 : W := mkw 0xabfdb7ffc0000000 0x1abfdb7ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1809 : W := mkw 0x7bfb766fbb401b60 0xb7bfb766fbb401b6 0xffffffffffc03fff 0xcffffffffffc03ff

def z1810 : W := mkw 0x000008002cbab681 0x0000008002cbab68 0xe40000003fffff83 0xfe40000003fffff8

def z1811 : W := mkw 0x0400080016bfec52 0x40400080016bfec5 0xd4000000323ffc73 0x7d4000000323ffc7

def z1812 : W := mkw 0x00182a0484e081a4 0x100182a0484e081a 0x203800000dc00380 0x8203800000dc0038

def z1813 : W := mkw 0x7abe73cee9401320 0xb7abe73cee940132 0xbcfc7f8fcfc023fe 0xcbcfc7f8fcfc023f

def z1814 : W := mkw 0x4be6d0da00000000 0x04be6d0da0000000 0x0bfff8fe00000008 0x00bfff8fe0000000

def z1815 : W := mkw 0x7bfa724e80000000 0x37bfa724e8000000 0x0bf8780e00000008 0x00bf8780e0000000

def z1816 : W := mkw 0x783a720680000000 0x3783a72068000000 0x0038780000000000 0x0003878000000000

def z1817 : W := mkw 0x0bf26a003fa88000 0x00bf26a003fa8800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1818 : W := mkw 0xfbfff7fffb401b60 0xbfbfff7fffb401b6 0x6bfffffffdc01f8d 0x86bfffffffdc01f8

def z1819 : W := mkw 0x5fe3cc583fbfb681 0x45fe3cc583fbfb68 0xe70380703fffff83 0xfe70380703fffff8

def z1820 : W := mkw 0x9ff7e79040176412 0x09ff7e7904017641 0x0bffff00003fc000 0x30bffff00003fc00

def z1821 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x00000000303fc001 0x300000000303fc00

def z1822 : W := mkw 0xdff7f7fb52176c52 0x0dff7f7fb52176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1823 : W := mkw 0x1ab26a002da88000 0x41ab26a002da8800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1824 : W := mkw 0x429ef3dec0126410 0x1429ef3dec012641 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1825 : W := mkw 0x1bf3660001808000 0x41bf366000180800 0x0bffff0001c00000 0x00bffff0001c0000

def z1826 : W := mkw 0x1aa248002da88000 0x41aa248002da8800 0x000000000dc00000 0x8000000000dc0000

def z1827 : W := mkw 0x0400080017ad8000 0x40400080017ad800 0x0000000003ffc000 0x70000000003ffc00

def z1828 : W := mkw 0xefefd5fffb577f72 0x8efefd5fffb577f7 0xffffffffffffffff 0xffffffffffffffff

def z1829 : W := mkw 0x040008003fbfa400 0x4040008003fbfa40 0xc40000003ffffc03 0xfc40000003ffffc0

def z1830 : W := mkw 0x401ef396c0000000 0x1401ef396c000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z1831 : W := mkw 0x0000080004322480 0x0000008000432248 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1832 : W := mkw 0xbfffe7fdfb577f72 0x8bfffe7fdfb577f7 0xffffffffffffffff 0xffffffffffffffff

def z1833 : W := mkw 0x000008003f681be1 0x8000008003f681be 0xf40000003fc03ff3 0xcf40000003fc03ff

def z1834 : W := mkw 0x000008002df8e1b4 0x4000008002df8e1b 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z1835 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0x0087f80e00000008 0x00087f80e0000000

def z1836 : W := mkw 0x4286d0da28080000 0x04286d0da2808000 0x0b87f8fe300e0009 0x20b87f8fe300e000

def z1837 : W := mkw 0x401cb3dec0123681 0x1401cb3dec012368 0xe8fc7fffc0003f8c 0x0e8fc7fffc0003f8

def z1838 : W := mkw 0x0014238040000000 0x0001423804000000 0x08fc7f81c0000004 0x008fc7f81c000000

def z1839 : W := mkw 0x0be008003ff0e1b4 0x00be008003ff0e1b 0xbff800003ff1e3f3 0xdbff800003ff1e3f

def z1840 : W := mkw 0x014488b13f7a3fe1 0x8014488b13f7a3fe 0xff4780f1fffe3ff7 0xeff4780f1fffe3ff

def z1841 : W := mkw 0x000008002c281281 0x0000008002c28128 0xe40000003c003f83 0x8e40000003c003f8

def z1842 : W := mkw 0x1fe34c003fad8000 0x41fe34c003fad800 0x030380003dce0001 0xa030380003dce000

def z1843 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0xbc80008e0ff1e3fa 0xdbc80008e0ff1e3f

def z1844 : W := mkw 0xd55ff7b7d2176c52 0x3d55ff7b7d2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1845 : W := mkw 0xfffff7fffb471f62 0xbfffff7fffb471f6 0xffffffffffce3fff 0xeffffffffffce3ff

def z1846 : W := mkw 0x0000090044f0e1b4 0x00000090044f0e1b 0xb4400701cff1e3f6 0xdb4400701cff1e3f

def z1847 : W := mkw 0xfffff7fffb0d0000 0x7fffff7fffb0d000 0x0fffffffffce000f 0xe0fffffffffce000

def z1848 : W := mkw 0x7bfff6ff80000000 0x07bfff6ff8000000 0x0bffffffc000000c 0x00bffffffc000000

def z1849 : W := mkw 0xd017f7b340126c52 0x3d017f7b340126c5 0xd007fff1c0003c74 0x0d007fff1c0003c7

def z1850 : W := mkw 0xe3cfd5ffc0000000 0x3e3cfd5ffc000000 0x0bc7ffffc000000c 0x00bc7ffffc000000

def z1851 : W := mkw 0x4282c8582c2a1601 0x04282c8582c2a160 0x470380703c3e1c03 0xa470380703c3e1c0

def z1852 : W := mkw 0x0000080004a08084 0x00000080004a0808 0x0000000000000000 0x0000000000000000

def z1853 : W := mkw 0x6bfef3ffc0000000 0x16bfef3ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z1854 : W := mkw 0x1ab3660000000000 0x01ab366000000000 0x00bfff0000000000 0x000bfff000000000

def z1855 : W := mkw 0x000c1986c4f0e1b4 0x1000c1986c4f0e1b 0xbcf8008fcff1e3fe 0xdbcf8008fcff1e3f

def z1856 : W := mkw 0x0aa008002da88000 0x40aa008002da8800 0x00b800000dc00000 0x800b800000dc0000

def z1857 : W := mkw 0x1eb36e002dad8000 0x41eb36e002dad800 0x0cffff000fffc002 0xf0cffff000fffc00

def z1858 : W := mkw 0x8fe58db17fbfec52 0x48fe58db17fbfec5 0xdfff87f1fffffc77 0xfdfff87f1fffffc7

def z1859 : W := mkw 0x000c1986c4f0e1b4 0x1000c1986c4f0e1b 0xb000008fcdc023fc 0x8b000008fcdc023f

def z1860 : W := mkw 0x4286d0da00123681 0x04286d0da0012368 0xe08078fe00003f88 0x0e08078fe00003f8

def z1861 : W := mkw 0x0000080004a08000 0x00000080004a0800 0x0cf800000ff1c002 0xd0cf800000ff1c00

def z1862 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0x6387f87e3c3e1f89 0xa6387f87e3c3e1f8

def z1863 : W := mkw 0xfbfff7ffd3c0c974 0xbfbfff7ffd3c0c97 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z1864 : W := mkw 0x3ffb666dbb0d1a40 0xc3ffb666dbb0d1a4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1865 : W := mkw 0x7ffb764e92050000 0x37ffb764e9205000 0x0fffff0e323fc00b 0x70fffff0e323fc00

def z1866 : W := mkw 0x000c1186c05061b4 0x1000c1186c05061b 0xb884788fc00023fc 0x0b884788fc00023f

def z1867 : W := mkw 0xd017f79240000000 0x3d017f7924000000 0x0847ff81c0000004 0x00847ff81c000000

def z1868 : W := mkw 0x0be8004cbb401320 0x00be8004cbb40132 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1869 : W := mkw 0x028410ca00000000 0x0028410ca0000000 0x0b8478fe00000008 0x00b8478fe0000000

def z1870 : W := mkw 0x0000080004200080 0x0000008000420008 0x200000000c000380 0x8200000000c00038

def z1871 : W := mkw 0xd017ff9244bae495 0x3d017ff9244bae49 0x0007ff00003fc000 0x30007ff00003fc00

def z1872 : W := mkw 0x701a724e80000000 0x3701a724e8000000 0x0000780e00000008 0x00000780e0000000

def z1873 : W := mkw 0xfbfff7ffc0527f72 0xbfbfff7ffc0527f7 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1874 : W := mkw 0xd417f792400d0000 0x7d417f792400d000 0x0007ff00000e0000 0x20007ff00000e000

def z1875 : W := mkw 0x00080904c4f0e1b4 0x100080904c4f0e1b 0xb4000001cff1e3f6 0xdb4000001cff1e3f

def z1876 : W := mkw 0x9bf7e7b17b000840 0x09bf7e7b17b00084 0xdffffff1ffc03c77 0xcdffffff1ffc03c7

def z1877 : W := mkw 0x7bfa726f80000000 0x37bfa726f8000000 0x03b8787e00000008 0x003b8787e0000000

def z1878 : W := mkw 0xfbfb776ffb401b60 0xbfbfb776ffb401b6 0x30f87f0fcfc003fc 0xc30f87f0fcfc003f

def z1879 : W := mkw 0x0000080004e081a4 0x00000080004e081a 0x240000000ff1c382 0xd240000000ff1c38

def z1880 : W := mkw 0xfbfff7ffc0507bf4 0xbfbfff7ffc0507bf 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1881 : W := mkw 0x3feb446dbb4d1b60 0xc3feb446dbb4d1b6 0xffff87ffffffffff 0xfffff87fffffffff

def z1882 : W := mkw 0x85458db156bfec52 0x485458db156bfec5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1883 : W := mkw 0xfbf7f6fb00000000 0x2fbf7f6fb0000000 0x0bfffffe00000008 0x00bfffffe0000000

def z1884 : W := mkw 0x1ab2620001808000 0x41ab262000180800 0x00b8780001c00000 0x000b8780001c0000

def z1885 : W := mkw 0x400c9196c05265b5 0x1400c9196c05265b 0xb000008fc00023fc 0x0b000008fc00023f

def z1886 : W := mkw 0xfbe3d47b00000000 0x2fbe3d47b0000000 0x0383f87e00000008 0x00383f87e0000000

def z1887 : W := mkw 0x00000800047061b4 0x000000800047061b 0xb40000000c3023f2 0x8b40000000c3023f

def z1888 : W := mkw 0x0400080004bde094 0x40400080004bde09 0x00000000003fc000 0x300000000003fc00

def z1889 : W := mkw 0x4282d85a2c2a1681 0x04282d85a2c2a168 0xef83f8fe3c0e3f8b 0xaef83f8fe3c0e3f8

def z1890 : W := mkw 0x4006d092000a0401 0x04006d092000a040 0x0007f800000e0000 0x20007f800000e000

def z1891 : W := mkw 0x4014bb9244b2e495 0x14014bb9244b2e49 0x00047f000031c000 0x100047f000031c00

def z1892 : W := mkw 0xfbfff7ffc0122400 0x3fbfff7ffc012240 0xcbffffffc0003c0c 0x0cbffffffc0003c0

def z1893 : W := mkw 0x854595b352176cd2 0x0854595b352176cd 0xff4787fff23fffff 0x7ff4787fff23ffff

def z1894 : W := mkw 0x2bec10efbb401b60 0x82bec10efbb401b6 0xfffc78ffffc03fff 0xcfffc78ffffc03ff

def z1895 : W := mkw 0x000088102c3a3681 0x0000088102c3a368 0xe70380703c3e3f83 0xae70380703c3e3f8

def z1896 : W := mkw 0xc3c7d5fb40127ed3 0x0c3c7d5fb40127ed 0xfbc7ffffc0003ffc 0x0fbc7ffffc0003ff

def z1897 : W := mkw 0x1ff3660013050000 0x41ff366001305000 0x0bffff0000000000 0x00bffff000000000

def z1898 : W := mkw 0x001c3386c0004010 0x1001c3386c000401 0x18fc7f8fc201c07c 0x518fc7f8fc201c07

def z1899 : W := mkw 0x000008003f681b60 0x8000008003f681b6 0xf40000003ffe3ff3 0xef40000003ffe3ff

def z1900 : W := mkw 0x05450d807ffde1b4 0x405450d807ffde1b 0xbf478781ffffe3f7 0xfbf478781ffffe3f

def z1901 : W := mkw 0x001c3386c0c08124 0x1001c3386c0c0812 0x08fc7f8fc1c0000c 0x008fc7f8fc1c0000

def z1902 : W := mkw 0xfbfff7ffc0c08124 0x3fbfff7ffc0c0812 0x0bffffffc1c0000c 0x00bffffffc1c0000

def z1903 : W := mkw 0x000008002c3a2481 0x0000008002c3a248 0x040000003c3e0003 0xa040000003c3e000

def z1904 : W := mkw 0x4286d0da00102080 0x04286d0da0010208 0xab87f8fe00002388 0x0ab87f8fe0000238

def z1905 : W := mkw 0xf01ff7ffc0000000 0x3f01ff7ffc000000 0x08ffffffc000000c 0x008ffffffc000000

def z1906 : W := mkw 0x3bfb666d80401b60 0x83bfb666d80401b6 0xfbffffffc0003ffc 0x0fbffffffc0003ff

def z1907 : W := mkw 0x4282d05a280a1601 0x04282d05a280a160 0x4383f87e300e1c09 0x24383f87e300e1c0

def z1908 : W := mkw 0xebfcb3ffc0000000 0x3ebfcb3ffc000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z1909 : W := mkw 0x00182304c0000000 0x100182304c000000 0x08fc7f01c0000004 0x008fc7f01c000000

def z1910 : W := mkw 0x800489b144f2edf6 0x0800489b144f2edf 0xf40000f1cff1fff6 0xdf40000f1cff1fff

def z1911 : W := mkw 0x1bf262003b000000 0x01bf262003b00000 0x0ff878003fc00003 0xc0ff878003fc0000

def z1912 : W := mkw 0x4286d8da2c3a3681 0x04286d8da2c3a368 0xe70380fe3c3e3f8b 0xae70380fe3c3e3f8

def z1913 : W := mkw 0xfbfff7ffc0001a40 0xbfbfff7ffc0001a4 0x4bffffffc0001c0c 0x04bffffffc0001c0

def z1914 : W := mkw 0xd017f7b340000000 0x3d017f7b34000000 0x0007fff1c0000004 0x00007fff1c000000

def z1915 : W := mkw 0xc7dff7ffd2176c52 0x1c7dff7ffd2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1916 : W := mkw 0x1bf36e002ca88000 0x01bf36e002ca8800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1917 : W := mkw 0x000008002c281200 0x0000008002c28120 0xe40000003c3e3f83 0xae40000003c3e3f8

def z1918 : W := mkw 0xfbfff7ffc0126c52 0x3fbfff7ffc0126c5 0xdffffffff03e3c7f 0x2dffffffff03e3c7

def z1919 : W := mkw 0x1bfb6704c0000000 0x11bfb6704c000000 0x0bffff01c0000004 0x00bffff01c000000

def z1920 : W := mkw 0xc7c7d4fb12070c42 0x0c7c7d4fb12070c4 0x4b87f8fe300e1c09 0x24b87f8fe300e1c0

def z1921 : W := mkw 0x4006d09200000000 0x04006d0920000000 0x0b07f8f000000000 0x00b07f8f00000000

def z1922 : W := mkw 0x001c3386c0400120 0x1001c3386c040012 0x28fc7f8fcdc0038c 0x828fc7f8fcdc0038

def z1923 : W := mkw 0x028008482c281281 0x0028008482c28128 0xef8000fe3c003f8b 0x8ef8000fe3c003f8

def z1924 : W := mkw 0x040008003faf9601 0x4040008003faf960 0x440000003fffdc03 0xf440000003fffdc0

def z1925 : W := mkw 0xfbfff7ffc0122400 0x3fbfff7ffc012240 0x0bffffffc03e000c 0x20bffffffc03e000

def z1926 : W := mkw 0xfffff7ffd2576df6 0x3fffff7ffd2576df 0xfffffffff23fffff 0x7fffffffff23ffff

def z1927 : W := mkw 0x4682c8583faf9601 0x44682c8583faf960 0x470380703fffdc03 0xf470380703fffdc0

def z1928 : W := mkw 0xfbfff7dec0000000 0x3fbfff7dec000000 0x0bffff0e00000008 0x00bffff0e0000000

def z1929 : W := mkw 0xfffff7fffb1f6c52 0x7fffff7fffb1f6c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z1930 : W := mkw 0x05458c903fbfb681 0x405458c903fbfb68 0xef4787f03fffff83 0xfef4787f03fffff8

def z1931 : W := mkw 0x43c7d4da00000000 0x043c7d4da0000000 0x0bc7fffe00000008 0x00bc7fffe0000000

def z1932 : W := mkw 0x0000080004280081 0x0000008000428008 0x0000000000000000 0x0000000000000000

def z1933 : W := mkw 0x0008180684e081a4 0x10008180684e081a 0x2000000e0dc00388 0x82000000e0dc0038

def z1934 : W := mkw 0x0288084cacfaf7b5 0x00288084cacfaf7b 0xfff800ffffffffff 0xffff800fffffffff

def z1935 : W := mkw 0xc00c91ffc0527ff7 0x1c00c91ffc0527ff 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z1936 : W := mkw 0x040008003faf8c42 0x4040008003faf8c4 0x440000003fffdc03 0xf440000003fffdc0

def z1937 : W := mkw 0xfbfff7ffc0401320 0xbfbfff7ffc040132 0x2bffffffc000038c 0x02bffffffc000038

def z1938 : W := mkw 0x801cbb96c4f2e5b6 0x1801cbb96c4f2e5b 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1939 : W := mkw 0x00080804ac7a37a1 0x000080804ac7a37a 0xfcf8008ffffe3fff 0xefcf8008ffffe3ff

def z1940 : W := mkw 0x0545859052176410 0x0054585905217641 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1941 : W := mkw 0xfbfff7ffd2106850 0x3fbfff7ffd210685 0xdffffffff231fc7f 0x5dffffffff231fc7

def z1942 : W := mkw 0x0000080004f2f7b5 0x00000080004f2f7b 0xf40000000ff1fff2 0xdf40000000ff1fff

def z1943 : W := mkw 0x2408086dbfed9b60 0xc2408086dbfed9b6 0xf40000ffffffffff 0xff40000fffffffff

def z1944 : W := mkw 0x1153660000000000 0x0115366000000000 0x0b47ff0000000000 0x00b47ff000000000

def z1945 : W := mkw 0xaffdb7fffb577f72 0x9affdb7fffb577f7 0xffffffffffffffff 0xffffffffffffffff

def z1946 : W := mkw 0xffe3cc793fad8000 0x6ffe3cc793fad800 0x070380703fffc003 0xf070380703fffc00

def z1947 : W := mkw 0x85410d2156f5e9f6 0x085410d2156f5e9f 0xb4400701cff1e3f6 0xdb4400701cff1e3f

def z1948 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0xcffffffff0003c0f 0x0cffffffff0003c0

def z1949 : W := mkw 0x015c33a7d2000840 0x1015c33a7d200084 0xdffc7ffff2003c7f 0x4dffc7ffff2003c7

def z1950 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0x0f87f8fe303e000b 0x20f87f8fe303e000

def z1951 : W := mkw 0xfbfff7ffc0123681 0x3fbfff7ffc012368 0xeffffffff03e3f8f 0x2effffffff03e3f8

def z1952 : W := mkw 0x7bfe73effb401b60 0xb7bfe73effb401b6 0xfffc7fffffc03fff 0xcfffc7fffffc03ff

def z1953 : W := mkw 0x0004118240000000 0x0000411824000000 0x08c47f8fc000000c 0x008c47f8fc000000

def z1954 : W := mkw 0xfffff7ffd2070c42 0x3fffff7ffd2070c4 0x4ffffffff23fdc0f 0x74ffffffff23fdc0

def z1955 : W := mkw 0x000008002da88000 0x4000008002da8800 0x040000000ff1c002 0xd040000000ff1c00

def z1956 : W := mkw 0xd016f39240000000 0x3d016f3924000000 0x0000780000000000 0x0000078000000000

def z1957 : W := mkw 0x7abe73cec05061b4 0x37abe73cec05061b 0xb0b8788fc00023fc 0x0b0b8788fc00023f

def z1958 : W := mkw 0x18302a002da88000 0x418302a002da8800 0x003800000dc00000 0x8003800000dc0000

def z1959 : W := mkw 0xfffff7fffb071e42 0xbfffff7fffb071e4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1960 : W := mkw 0x1bf3660029080000 0x41bf366002908000 0x0bffff0000000000 0x00bffff000000000

def z1961 : W := mkw 0x3838320680000000 0x3383832068000000 0x00b8780e00000008 0x000b8780e0000000

def z1962 : W := mkw 0x015d3786c0000000 0x1015d3786c000000 0x0bffff8fc000000c 0x00bffff8fc000000

def z1963 : W := mkw 0x2aa8004ca9401320 0x82aa8004ca940132 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1964 : W := mkw 0xfbfff7fffb523fe1 0xbfbfff7fffb523fe 0xffffffffffc03fff 0xcffffffffffc03ff

def z1965 : W := mkw 0x1fe34c003fad8000 0x41fe34c003fad800 0x0f4787003fffc003 0xf0f4787003fffc00

def z1966 : W := mkw 0x0be2400000000000 0x00be240000000000 0x0bfff80000000000 0x00bfff8000000000

def z1967 : W := mkw 0x2bfc33effbc0db74 0x92bfc33effbc0db7 0xfffc7fffffc1ffff 0xdfffc7fffffc1fff

def z1968 : W := mkw 0x8405859040176412 0x0840585904017641 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z1969 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x03bfff7e00000008 0x003bfff7e0000000

def z1970 : W := mkw 0x040008003e3f6c52 0x0040008003e3f6c5 0xd40000003e3ffc73 0xfd40000003e3ffc7

def z1971 : W := mkw 0x7aba724e80001281 0x37aba724e8000128 0x20b8780e00000388 0x020b8780e0000038

def z1972 : W := mkw 0x1ff36e003fad8000 0x41ff36e003fad800 0x037fff0033ffc001 0x7037fff0033ffc00

def z1973 : W := mkw 0x4286d8da2c3a7691 0x04286d8da2c3a769 0xff87f8fe3e3ffffb 0xfff87f8fe3e3ffff

def z1974 : W := mkw 0x7aba724e80400120 0x37aba724e8040012 0xbcf8788fcfc023fe 0xcbcf8788fcfc023f

def z1975 : W := mkw 0x2be8006dbb401b60 0x82be8006dbb401b6 0xffff80fffffe3fff 0xeffff80fffffe3ff

def z1976 : W := mkw 0x0be000693b001a40 0x00be000693b001a4 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z1977 : W := mkw 0xfbfff7fffb401b60 0xbfbfff7fffb401b6 0x5bfffffff3c01c7d 0x45bfffffff3c01c7

def z1978 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x0ffffffff03e000f 0x20ffffffff03e000

def z1979 : W := mkw 0xfffff7fffb0f1601 0x7fffff7fffb0f160 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z1980 : W := mkw 0x0fe008483fbfb681 0x40fe008483fbfb68 0xeff800fe3fffff8b 0xfeff800fe3fffff8

def z1981 : W := mkw 0xd7d7f7fb52176c52 0x3d7d7f7fb52176c5 0xdfc7fffff23ffc7f 0x7dfc7fffff23ffc7

def z1982 : W := mkw 0xfffff7fffb858000 0x7fffff7fffb85800 0x0fffffffffc1c00f 0xd0fffffffffc1c00

def z1983 : W := mkw 0x2fe8086dbf7f7ff3 0x82fe8086dbf7f7ff 0xfff800ffffffffff 0xffff800fffffffff

def z1984 : W := mkw 0x7abb764e80000000 0x37abb764e8000000 0x00bfff0e00000008 0x000bfff0e0000000

def z1985 : W := mkw 0x1bf3660029000000 0x01bf366002900000 0x0bffff000dc00000 0x80bffff000dc0000

def z1986 : W := mkw 0x7abaf25ea80a1601 0x37abaf25ea80a160 0x43bbf87e300e1c09 0x243bbf87e300e1c0

def z1987 : W := mkw 0x000c1186c0000000 0x1000c1186c000000 0x0884788fc000000c 0x00884788fc000000

def z1988 : W := mkw 0x7ff36e483fad8000 0x67ff36e483fad800 0x0fffff003fffc003 0xf0fffff003fffc00

def z1989 : W := mkw 0xd557f7b352070c42 0x3d557f7b352070c4 0x4307ff70300e1c01 0x24307ff70300e1c0

def z1990 : W := mkw 0x00143b8244b0e090 0x000143b8244b0e09 0xbcfc7f8fcff1e3fe 0xdbcfc7f8fcff1e3f

def z1991 : W := mkw 0x0d6008003fad8000 0x40d6008003fad800 0x047800003fffc003 0xf047800003fffc00

def z1992 : W := mkw 0xfffff7fffb0d0000 0x7fffff7fffb0d000 0x0ffffffff23fc00f 0x70ffffffff23fc00

def z1993 : W := mkw 0xfbfff7fffb400960 0xbfbfff7fffb40096 0x1fffffffffc0007f 0xc1fffffffffc0007

def z1994 : W := mkw 0xd417f79240054012 0x3d417f7924005401 0x0007ff000001c000 0x10007ff000001c00

def z1995 : W := mkw 0x5aba7a4eade893a5 0x55aba7a4eade893a 0x20b8780e0dc00388 0x820b8780e0dc0038

def z1996 : W := mkw 0x84058d907fbfe412 0x484058d907fbfe41 0x040787003fffc003 0xf040787003fffc00

def z1997 : W := mkw 0x3ffb666dbb451b60 0x83ffb666dbb451b6 0xffffffffffffffff 0xffffffffffffffff

def z1998 : W := mkw 0x001c3386c0102080 0x1001c3386c010208 0xa8fc7f8fc000238c 0x0a8fc7f8fc000238

def z1999 : W := mkw 0xfffff7ffd2156852 0x3fffff7ffd215685 0x9fffffffc231e07e 0x59fffffffc231e07

def z2000 : W := mkw 0x401cb3dec0000000 0x1401cb3dec000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z2001 : W := mkw 0x00000800043a2481 0x000000800043a248 0xc4000000303e3c03 0x2c4000000303e3c0

def z2002 : W := mkw 0xfbfff7ffc0001200 0x3fbfff7ffc000120 0xebffffffc0003f8c 0x0ebffffffc0003f8

def z2003 : W := mkw 0x2bfc33efd2106850 0x12bfc33efd210685 0xdffc7ffff231fc7f 0x5dffc7ffff231fc7

def z2004 : W := mkw 0x1012620000000000 0x0101262000000000 0x0000780000000000 0x0000078000000000

def z2005 : W := mkw 0xc3c7d5fb7a001a40 0x0c3c7d5fb7a001a4 0xffc7fffffe003fff 0xcffc7fffffe003ff

def z2006 : W := mkw 0xd417f79240858000 0x7d417f7924085800 0x0007ff000001c000 0x10007ff000001c00

def z2007 : W := mkw 0x854585b152176c52 0x0854585b152176c5 0xffc787fffe3fffff 0xfffc787fffe3ffff

def z2008 : W := mkw 0x0000080004200000 0x0000008000420000 0x040000000c300002 0x8040000000c30000

def z2009 : W := mkw 0x841db796c0176412 0x1841db796c017641 0x08ffff8fc03fc00c 0x308ffff8fc03fc00

def z2010 : W := mkw 0x1293660000000000 0x0129366000000000 0x0b87ff0000000000 0x00b87ff000000000

def z2011 : W := mkw 0x040008003fad9200 0x4040008003fad920 0xe40000003fffff83 0xfe40000003fffff8

def z2012 : W := mkw 0x1ff3660013858000 0x41ff366001385800 0x00f87f0003c1c000 0x500f87f0003c1c00

def z2013 : W := mkw 0xfff3e67912070c42 0x2fff3e67912070c4 0x4fffff70323fdc03 0x74fffff70323fdc0

def z2014 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0xafffffffcc00238e 0x8afffffffcc00238

def z2015 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0x008078fe00000008 0x0008078fe0000000

def z2016 : W := mkw 0x2ea8084cbfed9320 0xc2ea8084cbfed932 0x24b8000e3fffc38b 0xf24b8000e3fffc38

def z2017 : W := mkw 0x2bf8226d80000000 0x02bf8226d8000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z2018 : W := mkw 0x8541843112070c42 0x08541843112070c4 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z2019 : W := mkw 0x1ab2620029080000 0x41ab262002908000 0x00b8780000000000 0x000b878000000000

def z2020 : W := mkw 0x4be6d0da3b000000 0x04be6d0da3b00000 0x0ffff8fe3fc0000b 0xc0ffff8fe3fc0000

def z2021 : W := mkw 0x7bfa724ebb000000 0x37bfa724ebb00000 0x0ff8780e3fc0000b 0xc0ff8780e3fc0000

def z2022 : W := mkw 0x001c3386c05061b4 0x1001c3386c05061b 0xbcfc7f8fcfc023fe 0xcbcfc7f8fcfc023f

def z2023 : W := mkw 0x628ed0de80000000 0x3628ed0de8000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z2024 : W := mkw 0x0010220000000000 0x0001022000000000 0x0cfc7f000fc00002 0xc0cfc7f000fc0000

def z2025 : W := mkw 0x2bfc33efd3c0c974 0x92bfc33efd3c0c97 0x1bfc7fffc3c1c07c 0x51bfc7fffc3c1c07

def z2026 : W := mkw 0x1bf3664800000000 0x01bf366480000000 0x0bfffffe00000008 0x00bfffffe0000000

def z2027 : W := mkw 0xfffff7ffc0176412 0x3fffff7ffc017641 0xcffffffff03ffc0f 0x3cffffffff03ffc0

def z2028 : W := mkw 0x0fe80804bffde1b4 0x40fe80804bffde1b 0xbff8008fffffe3ff 0xfbff8008fffffe3f

def z2029 : W := mkw 0x1ea248003fad8000 0x41ea248003fad800 0x040000003fffc003 0xf040000003fffc00

def z2030 : W := mkw 0x297c33a7c0000000 0x1297c33a7c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z2031 : W := mkw 0x4282c8582c3a3681 0x04282c8582c3a368 0x43038070303e1c01 0x243038070303e1c0

def z2032 : W := mkw 0xdbf7f7fb40000000 0x0dbf7f7fb4000000 0x0bffffffc000000c 0x00bffffffc000000

def z2033 : W := mkw 0xd017f79240122400 0x3d017f7924012240 0xcf07fff0303e3c03 0x2cf07fff0303e3c0

def z2034 : W := mkw 0x200c19effff0fbf4 0x9200c19effff0fbf 0xf40000fffff1ffff 0xdf40000fffff1fff

def z2035 : W := mkw 0x628ed0ff80000000 0x0628ed0ff8000000 0x0b87f8ffc000000c 0x00b87f8ffc000000

def z2036 : W := mkw 0x14112e003fad8000 0x414112e003fad800 0x040007003fffc003 0xf040007003fffc00

def z2037 : W := mkw 0x2be8086dac3a3681 0x02be8086dac3a368 0xeff800fffc3e3f8f 0xaeff800fffc3e3f8

def z2038 : W := mkw 0x1d712e0017f5e1b4 0x41d712e0017f5e1b 0xb47807000ff1e3f2 0xdb47807000ff1e3f

def z2039 : W := mkw 0x0400080004bfe412 0x40400080004bfe41 0x00000000003fc000 0x300000000003fc00

def z2040 : W := mkw 0x1ff366003b0d0000 0x41ff366003b0d000 0x03bbf800300e0001 0x203bbf800300e000

def z2041 : W := mkw 0x7bfb764e80000000 0x37bfb764e8000000 0x03bbf80e00000008 0x003bbf80e0000000

def z2042 : W := mkw 0x1fe34c003f3f3681 0x41fe34c003f3f368 0xe70380003c3e3f83 0xae70380003c3e3f8

def z2043 : W := mkw 0xd297f7da680a1601 0x3d297f7da680a160 0x4307ff70300e1c01 0x24307ff70300e1c0

def z2044 : W := mkw 0x1ab2620029000000 0x01ab262002900000 0x00b878000dc00000 0x800b878000dc0000

def z2045 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x00f87fffc000000c 0x000f87fffc000000

def z2046 : W := mkw 0x7ffb764e93858000 0x77ffb764e9385800 0x00f87f0e03c1c008 0x500f87f0e03c1c00

def z2047 : W := mkw 0x0008080484f0e1b4 0x00008080484f0e1b 0xb4780001cff1e3f6 0xdb4780001cff1e3f

def z2048 : W := mkw 0xfbfff7fffb401b60 0xbfbfff7fffb401b6 0x3bffffffcfc003fc 0xc3bffffffcfc003f

def z2049 : W := mkw 0x85458db17ff7fff6 0x885458db17ff7fff 0xff4787f1fffffff7 0xfff4787f1fffffff

def z2050 : W := mkw 0xfabff7dec0000000 0x3fabff7dec000000 0x08ffff8fc000000c 0x008ffff8fc000000

def z2051 : W := mkw 0x0014338240000000 0x1001433824000000 0x08447f81c0000004 0x008447f81c000000

def z2052 : W := mkw 0x1bf3660012000000 0x01bf366001200000 0x0fffff0032000003 0x40fffff003200000

def z2053 : W := mkw 0x6bea506f80000000 0x06bea506f8000000 0x0bf878ffc000000c 0x00bf878ffc000000

def z2054 : W := mkw 0x040488903fbfa400 0x4040488903fbfa40 0xcf0780f03ffffc03 0xfcf0780f03ffffc0

def z2055 : W := mkw 0x1d73660013858000 0x41d7366001385800 0x007fff0003c1c000 0x5007fff0003c1c00

def z2056 : W := mkw 0x2bec09edfff0fbf4 0x82bec09edfff0fbf 0xfffc07fffff1ffff 0xdfffc07fffff1fff

def z2057 : W := mkw 0xd01ff796c0000000 0x3d01ff796c000000 0x0007ff8fc000000c 0x00007ff8fc000000

def z2058 : W := mkw 0xd15ff7b7c0000000 0x3d15ff7b7c000000 0x0bffffffc000000c 0x00bffffffc000000

def z2059 : W := mkw 0x028410ca28001200 0x0028410ca2800120 0xef8478fe3c003f8b 0x8ef8478fe3c003f8

def z2060 : W := mkw 0x0008000480400120 0x0000800048040012 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z2061 : W := mkw 0x000008002c3a3681 0x0000008002c3a368 0x40000000303e1c01 0x240000000303e1c0

def z2062 : W := mkw 0x000408802c3a3681 0x0000408802c3a368 0xec0400803c3e3f83 0xaec0400803c3e3f8

def z2063 : W := mkw 0xdbf7f7b340000000 0x3dbf7f7b34000000 0x0bfffff1c0000004 0x00bfffff1c000000

def z2064 : W := mkw 0x000c108680400120 0x0000c10868040012 0xbcfc788fcfc023fe 0xcbcfc788fcfc023f

def z2065 : W := mkw 0x3bf366693b001a40 0x83bf366693b001a4 0x4bffff7030001c01 0x04bffff7030001c0

def z2066 : W := mkw 0x85418c3116f7edf6 0x085418c3116f7edf 0xf70380703ffffff3 0xff70380703ffffff

def z2067 : W := mkw 0xe00ed1ffc0000000 0x3e00ed1ffc000000 0x0007f8ffc000000c 0x00007f8ffc000000

def z2068 : W := mkw 0x000c1986ec7a77b5 0x1000c1986ec7a77b 0xf400008ffc3e3fff 0xaf400008ffc3e3ff

def z2069 : W := mkw 0x7aba724e81400120 0xb7aba724e8140012 0x00b8780e01c00008 0x000b8780e01c0000

def z2070 : W := mkw 0xd017f7924080c014 0x3d017f7924080c01 0x0007ff000001c000 0x10007ff000001c00

def z2071 : W := mkw 0x1ff36e213fad8840 0x41ff36e213fad884 0x4fffff703fffdc03 0xf4fffff703fffdc0

def z2072 : W := mkw 0x1ff12e003fad8000 0x41ff12e003fad800 0x0ff807003fffc003 0xf0ff807003fffc00

def z2073 : W := mkw 0x7abef2de80000000 0x37abef2de8000000 0x00bff80e00000008 0x000bff80e0000000

def z2074 : W := mkw 0x2abc33cec0000000 0x12abc33cec000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z2075 : W := mkw 0x0292620000000000 0x0029262000000000 0x0bffff0000000000 0x00bffff000000000

def z2076 : W := mkw 0xfbfff7ffd2126c52 0x3fbfff7ffd2126c5 0xdffffffff2003c7f 0x4dffffffff2003c7

def z2077 : W := mkw 0x2aa8084cade89320 0xc2aa8084cade8932 0x20b8000e0dc00388 0x820b8000e0dc0038

def z2078 : W := mkw 0x5be7d4da00000000 0x05be7d4da0000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z2079 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0x30fc7f0fcff1c3fc 0xd30fc7f0fcff1c3f

def z2080 : W := mkw 0x800489b16c3a7ed3 0x0800489b16c3a7ed 0xf40000f1fc3e3ff7 0xaf40000f1fc3e3ff

def z2081 : W := mkw 0x3d792e25bfed9b60 0xc3d792e25bfed9b6 0xf4780701fffffff7 0xff4780701fffffff

def z2082 : W := mkw 0xfbfff7fffb400120 0x3fbfff7fffb40012 0xbfffffffffc023ff 0xcbfffffffffc023f

def z2083 : W := mkw 0xc7c7d5fb7a177e52 0x0c7c7d5fb7a177e5 0xffc7fffffe3fffff 0xfffc7fffffe3ffff

def z2084 : W := mkw 0x9ffff7b7d2176c52 0x19ffff7b7d2176c5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z2085 : W := mkw 0x84058d9044b7e496 0x084058d9044b7e49 0x00078700003fc000 0x300078700003fc00

def z2086 : W := mkw 0xd297f79240000000 0x3d297f7924000000 0x0b87ff0000000000 0x00b87ff000000000

def z2087 : W := mkw 0x9ff7e7b15397ec52 0x49ff7e7b15397ec5 0xdffffff1f3fffc77 0x7dffffff1f3fffc7

def z2088 : W := mkw 0x1bf3660000000000 0x01bf366000000000 0x0fffff00303e0003 0x20fffff00303e000

def z2089 : W := mkw 0x600c98ffbf7a3fe1 0x8600c98ffbf7a3fe 0xf40000fffffe3fff 0xef40000fffffe3ff

def z2090 : W := mkw 0xbbfb676dc0000000 0x3bbfb676dc000000 0x0bffffffc000000c 0x00bffffffc000000

def z2091 : W := mkw 0x00182b04c4f0e1b4 0x100182b04c4f0e1b 0xbcf8078fcff1e3fe 0xdbcf8078fcff1e3f

def z2092 : W := mkw 0xfffff7ffd3c5c134 0x7fffff7ffd3c5c13 0x1bffffffc3c1c07c 0x51bffffffc3c1c07

def z2093 : W := mkw 0x0004188204302080 0x0000418820430208 0xa400008e0c30238a 0x8a400008e0c30238

def z2094 : W := mkw 0x2be8006da8401320 0x02be8006da840132 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z2095 : W := mkw 0xfbfff7ffc0020c42 0x3fbfff7ffc0020c4 0x4bffffffc0001c0c 0x04bffffffc0001c0

def z2096 : W := mkw 0xc006d19240000000 0x3c006d1924000000 0x0007f80000000000 0x00007f8000000000

def z2097 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xfffc7ffffff1ffff 0xdfffc7ffffff1fff

def z2098 : W := mkw 0x1d712e003fad8000 0x41d712e003fad800 0x0f7f87003fffc003 0xf0f7f87003fffc00

def z2099 : W := mkw 0x428ed0de80000000 0x0428ed0de8000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z2100 : W := mkw 0x0004909200000000 0x0000490920000000 0x0b87f8fe00000008 0x00b87f8fe0000000

def z2101 : W := mkw 0x800481b140126c52 0x0800481b140126c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z2102 : W := mkw 0x000008003f703be0 0x8000008003f703be 0xf40000003ff03ff3 0xcf40000003ff03ff

def z2103 : W := mkw 0x9fe3cc313fbfec52 0x49fe3cc313fbfec5 0xd70380703ffffc73 0xfd70380703ffffc7

def z2104 : W := mkw 0x14034c003fad8000 0x414034c003fad800 0x040380003fffc003 0xf040380003fffc00

def z2105 : W := mkw 0x7aba7a4eade89320 0xf7aba7a4eade8932 0x20b8780e0dc00388 0x820b8780e0dc0038

def z2106 : W := mkw 0x00102b0044f0e1b4 0x100102b0044f0e1b 0xb40007000ff1e3f2 0xdb40007000ff1e3f

def z2107 : W := mkw 0xfffff7fffa1f7e53 0x3fffff7fffa1f7e5 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z2108 : W := mkw 0xfbfff7ffc0506130 0x3fbfff7ffc050613 0xbfffffffcff1e3fe 0xdbfffffffcff1e3f

def z2109 : W := mkw 0x4286d0da28001200 0x04286d0da2800120 0x2b87f8fe0c000388 0x82b87f8fe0c00038

def z2110 : W := mkw 0x000008002c303280 0x0000008002c30328 0xe40000003c303f83 0x8e40000003c303f8

def z2111 : W := mkw 0xc3dff7ffc0000000 0x1c3dff7ffc000000 0x0bffffffc000000c 0x00bffffffc000000

def z2112 : W := mkw 0xfbfff7ffd2400960 0x3fbfff7ffd240096 0xffffffffffc03fff 0xcffffffffffc03ff

def z2113 : W := mkw 0x001c3386c0106094 0x1001c3386c010609 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z2114 : W := mkw 0x4286d0da00000000 0x04286d0da0000000 0xcf87f8fe30003c0b 0x0cf87f8fe30003c0

def z2115 : W := mkw 0xfff7e7f952176c52 0x2fff7e7f952176c5 0xdffffff1f23ffc77 0x7dffffff1f23ffc7

def z2116 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x000000003dce0001 0xa000000003dce000

def z2117 : W := mkw 0x600c91ffc0527ff5 0x9600c91ffc0527ff 0xf00000ffc0003ffc 0x0f00000ffc0003ff

def z2118 : W := mkw 0x0286c09000000000 0x00286c0900000000 0x0b87f8f000000000 0x00b87f8f00000000

def z2119 : W := mkw 0x5ab6f2da00000000 0x05ab6f2da0000000 0x0bbff8fe00000008 0x00bbff8fe0000000

def z2120 : W := mkw 0xfbfff7ffe80a1601 0x3fbfff7ffe80a160 0xeffffffffc0e3f8f 0xaeffffffffc0e3f8

def z2121 : W := mkw 0xb97b6725c0000000 0x3b97b6725c000000 0x007fff01c0000004 0x0007fff01c000000

def z2122 : W := mkw 0xfbfff7ffc04001a4 0x3fbfff7ffc04001a 0x2bffffffc000038c 0x02bffffffc000038

def z2123 : W := mkw 0xfbfff7ffe9080000 0x7fbfff7ffe908000 0x0bffffffc000000c 0x00bffffffc000000

def z2124 : W := mkw 0xfbefd4ff80000000 0x2fbefd4ff8000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z2125 : W := mkw 0xfbfff7ffd2000000 0x3fbfff7ffd200000 0x0ffffffff200000f 0x40ffffffff200000

def z2126 : W := mkw 0x0014338240106094 0x1001433824010609 0x00047f0000000000 0x000047f000000000

def z2127 : W := mkw 0x7bfa726f92000840 0x37bfa726f9200084 0xdff878fff2003c7f 0x4dff878fff2003c7

def z2128 : W := mkw 0x4006d09200000000 0x04006d0920000000 0x0887f88e00000008 0x00887f88e0000000

def z2129 : W := mkw 0x85418c313e3f3ec3 0x085418c313e3f3ec 0xe70380703c3e3f83 0xae70380703c3e3f8

def z2130 : W := mkw 0xfffff7ffd2050840 0x3fffff7ffd205084 0xdffffffff23ffc7f 0x7dffffffff23ffc7

def z2131 : W := mkw 0xdab7f79240000000 0x3dab7f7924000000 0x00bfff0000000000 0x000bfff000000000

def z2132 : W := mkw 0x1ab2620000000000 0x01ab262000000000 0x0bbff80000000000 0x00bbff8000000000

def z2133 : W := mkw 0x001c3386c0102000 0x1001c3386c010200 0x8cfc7f8fc030200e 0x08cfc7f8fc030200

def z2134 : W := mkw 0x4282c8582c3a3681 0x04282c8582c3a368 0xef8380fe3c3e3f8b 0xaef8380fe3c3e3f8

def z2135 : W := mkw 0x2008006d80401b60 0x82008006d80401b6 0xf0b800ffcdc03ffc 0x8f0b800ffcdc03ff

def z2136 : W := mkw 0x001c3386c0000000 0x1001c3386c000000 0x0cfc7f8fcfc0000e 0xc0cfc7f8fcfc0000

def z2137 : W := mkw 0xfffff7fffb0d1a40 0xffffff7fffb0d1a4 0x4bfffffff00e1c0d 0x24bfffffff00e1c0

def z2138 : W := mkw 0x5ff36e483fad9201 0x45ff36e483fad920 0x0fffff003fffc003 0xf0fffff003fffc00

def z2139 : W := mkw 0x9ff7e7b17b0f0c42 0x49ff7e7b17b0f0c4 0x4bfffff1f00e1c05 0x24bfffff1f00e1c0

def z2140 : W := mkw 0x4000184a2c281281 0x04000184a2c28128 0x2000000e0c000388 0x82000000e0c00038

def z2141 : W := mkw 0x1553660012050000 0x0155366001205000 0x0f47ff00323fc003 0x70f47ff00323fc00

def z2142 : W := mkw 0x000489906cfaf7b5 0x0000489906cfaf7b 0xff4787f1fffffff7 0xfff4787f1fffffff

def z2143 : W := mkw 0x400490da00123681 0x0400490da0012368 0xe88478fe00003f88 0x0e88478fe00003f8

def z2144 : W := mkw 0x001c3b86c4f0e1b4 0x1001c3b86c4f0e1b 0xbfffff8fffffe3ff 0xfbfffff8fffffe3f

def z2145 : W := mkw 0x0008080484f0e1b4 0x00008080484f0e1b 0xb400008fcff1e3fe 0xdb400008fcff1e3f

def z2146 : W := mkw 0x000c108680000000 0x0000c10868000000 0x08fc788fc000000c 0x008fc788fc000000

def z2147 : W := mkw 0x054584b112172c40 0x0054584b112172c4 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z2148 : W := mkw 0xfff7f7fb52176c52 0x3fff7f7fb52176c5 0x4307ff70303fdc01 0x34307ff70303fdc0

def z2149 : W := mkw 0xbfe3c4793b0f1e42 0xcbfe3c4793b0f1e4 0x43038070300e1c01 0x243038070300e1c0

def z2150 : W := mkw 0x001c3386c080c014 0x1001c3386c080c01 0x08fc7f8fc001c00c 0x108fc7f8fc001c00

def z2151 : W := mkw 0x14112e0004ad8000 0x414112e0004ad800 0x00000700003fc000 0x300000700003fc00

def z2152 : W := mkw 0x1c302a003fad8000 0x41c302a003fad800 0x043800003fffc003 0xf043800003fffc00

def z2153 : W := mkw 0x3bea406dbb481b60 0xc3bea406dbb481b6 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z2154 : W := mkw 0xfffff7fffbc59b60 0xffffff7fffbc59b6 0xffffffffffc1ffff 0xdffffffffffc1fff

def z2155 : W := mkw 0x00182304c0c0c134 0x100182304c0c0c13 0x18fc7f01c3c1c074 0x518fc7f01c3c1c07

def z2156 : W := mkw 0x00126a0004a88000 0x000126a0004a8800 0x0cffff000fffc002 0xf0cffff000fffc00

def z2157 : W := mkw 0x501e7386c0000000 0x3501e7386c000000 0x08fc7f8fc000000c 0x008fc7f8fc000000

def z2158 : W := mkw 0xfbfff7ffc0d0e134 0x3fbfff7ffc0d0e13 0x9fffffffc3f1e07e 0x59fffffffc3f1e07

def z2159 : W := mkw 0x00182b04c4e0c1b4 0x100182b04c4e0c1b 0x30780701cfc1c3f4 0xd30780701cfc1c3f

def z2160 : W := mkw 0x0004108200000000 0x0000410820000000 0x0004780000000000 0x0000478000000000

def z2161 : W := mkw 0x800c9196c05265b6 0x1800c9196c05265b 0xb000008fc00023fc 0x0b000008fc00023f

def z2162 : W := mkw 0x000008003fe89b60 0xc000008003fe89b6 0xf40000003fc03ff3 0xcf40000003fc03ff

def z2163 : W := mkw 0x015c33a7c0000000 0x1015c33a7c000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z2164 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x9fffffffc200207e 0x49fffffffc200207

def z2165 : W := mkw 0x001433824080c014 0x1001433824080c01 0x00047f000001c000 0x100047f000001c00

def z2166 : W := mkw 0x001c3386c0400120 0x1001c3386c040012 0xb8fc7f8fc00023fc 0x0b8fc7f8fc00023f

def z2167 : W := mkw 0x0008002580400960 0x0000800258040096 0xfcf800ffcfc03ffe 0xcfcf800ffcfc03ff

def z2168 : W := mkw 0x000008482c3a3681 0x0000008482c3a368 0xe40000fe3c3e3f8b 0xae40000fe3c3e3f8

def z2169 : W := mkw 0xfbfff7ffd3000000 0x3fbfff7ffd300000 0x0bffffffc3c0000c 0x40bffffffc3c0000

def z2170 : W := mkw 0x201c33efc0000000 0x1201c33efc000000 0x08fc7fffc000000c 0x008fc7fffc000000

def z2171 : W := mkw 0xbbfd37efc0000000 0x3bbfd37efc000000 0x0bfc7fffc000000c 0x00bfc7fffc000000

def z2172 : W := mkw 0x7bfb764e80000000 0x37bfb764e8000000 0x00f87f0e00000008 0x000f87f0e0000000

def z2173 : W := mkw 0xfbfff7fffb000000 0x3fbfff7fffb00000 0x0bfffffff000000d 0x00bfffffff000000

def z2174 : W := mkw 0xf01ef3ffc0000000 0x3f01ef3ffc000000 0x000078ffc000000c 0x0000078ffc000000

def z2175 : W := mkw 0x1fe34c003f2d0000 0x41fe34c003f2d000 0x070380003c3e0003 0xa070380003c3e000

def z2176 : W := mkw 0x14136e003fad8000 0x414136e003fad800 0x0cffff003fffc003 0xf0cffff003fffc00

def z2177 : W := mkw 0xebeed1ffc0000000 0x3ebeed1ffc000000 0x0bfff8ffc000000c 0x00bfff8ffc000000

def z2178 : W := mkw 0x5016f29200000000 0x35016f2920000000 0x0007f80000000000 0x00007f8000000000

def z2179 : W := mkw 0x400498da2c3a3681 0x0400498da2c3a368 0xef0780fe3c3e3f8b 0xaef0780fe3c3e3f8

def z2180 : W := mkw 0x00102b0044b0e094 0x100102b0044b0e09 0x000007000031c000 0x1000007000031c00

def z2181 : W := mkw 0x4006d09200122400 0x04006d0920012240 0xcf07f8f0303e3c03 0x2cf07f8f0303e3c0

def z2182 : W := mkw 0x000c0984c4f0e1b4 0x0000c0984c4f0e1b 0xbcfc078fcff1e3fe 0xdbcfc078fcff1e3f

def z2183 : W := mkw 0x000008002cfab7a5 0x0000008002cfab7a 0xe40000003dfe3f83 0xae40000003dfe3f8

def z2184 : W := mkw 0xfffff7ffd2176412 0x3fffff7ffd217641 0x0ffffffff23fc00f 0x70ffffffff23fc00

def z2185 : W := mkw 0xfbfff7fffbc0db74 0xbfbfff7fffbc0db7 0xffffffffffc1ffff 0xdffffffffffc1fff

def z2186 : W := mkw 0x0014338240000000 0x1001433824000000 0x08847f8e00000008 0x008847f8e0000000

def z2187 : W := mkw 0xe28ed1ffc0126c52 0x3e28ed1ffc0126c5 0xdf87f8fff03e3c7f 0x2df87f8fff03e3c7

def z2188 : W := mkw 0x2be8086dbfe09be4 0x82be8086dbfe09be 0xfff800ffffc03fff 0xcfff800ffffc03ff

def z2189 : W := mkw 0xc7c7cdf97e3f7ed3 0x0c7c7cdf97e3f7ed 0xff4787f1fe3ffff7 0xfff4787f1fe3ffff

def z2190 : W := mkw 0x5ff7f6da12172400 0x05ff7f6da1217240 0xcffffffe323ffc0b 0x7cffffffe323ffc0

def z2191 : W := mkw 0xc287d5da40000000 0x0c287d5da4000000 0x0b87fffe00000008 0x00b87fffe0000000

def z2192 : W := mkw 0xfbfff7ffc0106010 0x3fbfff7ffc010601 0x0bffffffc031c00c 0x10bffffffc031c00

def z2193 : W := mkw 0xfbfb776fc0000000 0x3fbfb776fc000000 0x0bf87fffc000000c 0x00bf87fffc000000

def z2194 : W := mkw 0x0004098044f0e1b4 0x00004098044f0e1b 0xb40407000ff1e3f2 0xdb40407000ff1e3f

def z2195 : W := mkw 0xfd7ff7b7d2176c52 0x3fd7ff7b7d2176c5 0xdf7ffff1f23ffc77 0x7df7ffff1f23ffc7

def z2196 : W := mkw 0xb97d37a7c0000000 0x3b97d37a7c000000 0x007c7f01c0000004 0x0007c7f01c000000

def z2197 : W := mkw 0xafed8dfdfff7fff6 0x8afed8dfdfff7fff 0xffff87ffffffffff 0xfffff87fffffffff

def z2198 : W := mkw 0x81458db16c3a3681 0x081458db16c3a368 0xef4787f1fc3e3f87 0xaef4787f1fc3e3f8

def z2199 : W := mkw 0x040008003fbda080 0x4040008003fbda08 0xa40000003fffe383 0xfa40000003fffe38

def z2200 : W := mkw 0x5297f6da00000000 0x05297f6da0000000 0x0b87fffe00000008 0x00b87fffe0000000

def z2201 : W := mkw 0x840489b17fbfec52 0x4840489b17fbfec5 0xd40000f1fffffc77 0xfd40000f1fffffc7

def z2202 : W := mkw 0x000c1986c4f0e1b4 0x1000c1986c4f0e1b 0xb000008fc031e3fc 0x1b000008fc031e3f

def z2203 : W := mkw 0x3aba620480000000 0x33aba62048000000 0x00b8780000000000 0x000b878000000000

def z2204 : W := mkw 0x040008003fad8000 0x4040008003fad800 0x0c4407003fffc003 0xf0c4407003fffc00

def z2205 : W := mkw 0x0400080016f5e9f6 0x00400080016f5e9f 0xb40000000ff1e3f2 0xdb40000000ff1e3f

def z2206 : W := mkw 0xfffff7ffc0176412 0x3fffff7ffc017641 0x9fffffffc23fe07e 0x79fffffffc23fe07

def z2207 : W := mkw 0x028008482c281281 0x0028008482c28128 0x2080000e0c000388 0x82080000e0c00038

def z2208 : W := mkw 0x7bfb766f80000000 0x37bfb766f8000000 0x0bffffffc000000c 0x00bffffffc000000

def z2209 : W := mkw 0xebeed1fffb401b60 0xbebeed1fffb401b6 0xfffff8ffffc03fff 0xcfffff8ffffc03ff

def z2210 : W := mkw 0x0000080004f0e1b4 0x00000080004f0e1b 0x1000000003f1c070 0x51000000003f1c07

def z2211 : W := mkw 0x0004088004f0e1b4 0x00004088004f0e1b 0xbc0400800ff1e3f2 0xdbc0400800ff1e3f

def z2212 : W := mkw 0x7abe72ce80000000 0x37abe72ce8000000 0x08bc788e00000008 0x008bc788e0000000

def z2213 : W := mkw 0xd017f7da40123681 0x3d017f7da4012368 0xe007fffe00003f88 0x0e007fffe00003f8

def z2214 : W := mkw 0x7aba724e80400120 0x37aba724e8040012 0x20b8780e0dc00388 0x820b8780e0dc0038

def z2215 : W := mkw 0x029c33cee8001200 0x1029c33cee800120 0xeffc7ffffc003f8f 0x8effc7ffffc003f8

def z2216 : W := mkw 0x040008003f7f7ff3 0x8040008003f7f7ff 0xf40000003ffffff3 0xff40000003ffffff

def z2217 : W := mkw 0xc007d59240000000 0x0c007d5924000000 0x0007ff0000000000 0x00007ff000000000

def z2218 : W := mkw 0x5bf3760200000000 0x35bf376020000000 0x0bffff0000000000 0x00bffff000000000

def z2219 : W := mkw 0x3bff77efc0000000 0x13bff77efc000000 0x0bffffffc000000c 0x00bffffffc000000

def z2220 : W := mkw 0x9017e79040000000 0x09017e7904000000 0x0007ff0000000000 0x00007ff000000000

def z2221 : W := mkw 0xf97b7727c0000000 0x3f97b7727c000000 0x00787f01c0000004 0x000787f01c000000

def z2222 : W := mkw 0xd017f79240106094 0x3d017f7924010609 0x0007ff0000000000 0x00007ff000000000

def z2223 : W := mkw 0xd557f79252050000 0x3d557f7925205000 0x0f47ff00323fc003 0x70f47ff00323fc00

def z2224 : W := mkw 0x400498da2c3a3681 0x0400498da2c3a368 0xe00000fe0c003f88 0x8e00000fe0c003f8

def z2225 : W := mkw 0x4286d9da6c3a7691 0x04286d9da6c3a769 0xff87f8fffc3e3fff 0xaff87f8fffc3e3ff

def z2226 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x037fff71c0000004 0x0037fff71c000000

def z2227 : W := mkw 0xd157f7b352000840 0x3d157f7b35200084 0xdf47fff1f2003c77 0x4df47fff1f2003c7

def z2228 : W := mkw 0x429ef3dee8401320 0x1429ef3dee840132 0xffffffffffc03fff 0xcffffffffffc03ff

def z2229 : W := mkw 0x400498da04f2f7b5 0x0400498da04f2f7b 0xf40000fe0ff1fffa 0xdf40000fe0ff1fff

def z2230 : W := mkw 0x0000080004a88000 0x40000080004a8800 0x0000000000000000 0x0000000000000000

def z2231 : W := mkw 0xfffff7ffd397ec52 0x7fffff7ffd397ec5 0xdffffffff3fffc7f 0x7dffffffff3fffc7

def z2232 : W := mkw 0x1ff3660012050000 0x01ff366001205000 0x0bffff000201c000 0x50bffff000201c00

def z2233 : W := mkw 0xfbf7f7fb40000000 0x3fbf7f7fb4000000 0x0b87fffe00000008 0x00b87fffe0000000

def z2234 : W := mkw 0x014481b152126c50 0x0014481b152126c5 0xdf4787f1f23ffc77 0x7df4787f1f23ffc7

def z2235 : W := mkw 0x47c7d4da12050000 0x047c7d4da1205000 0x0fc7fffe323fc00b 0x70fc7fffe323fc00

def z2236 : W := mkw 0x84058d906c3f7693 0x084058d906c3f769 0xe40787003c3fff83 0xbe40787003c3fff8

def z2237 : W := mkw 0x1fff7786d3c5c134 0x51fff7786d3c5c13 0x1bffff8fc3c1c07c 0x51bffff8fc3c1c07

def z2238 : W := mkw 0x028498da2c323680 0x0028498da2c32368 0xef87f8fe3c3e3f8b 0xaef87f8fe3c3e3f8

def z2239 : W := mkw 0x3ff36e483fad9200 0xc3ff36e483fad920 0x0fffff003fffc003 0xf0fffff003fffc00

def z2240 : W := mkw 0x1413660000050000 0x0141366000005000 0x0007ff00003fc000 0x30007ff00003fc00

def z2241 : W := mkw 0x2fe8086dbfffbfe1 0xc2fe8086dbfffbfe 0xfff800ffffffffff 0xffff800fffffffff

def z2242 : W := mkw 0xfbfff7ffe8123600 0x3fbfff7ffe812360 0xeffffffffc3e3f8f 0xaeffffffffc3e3f8

def z2243 : W := mkw 0x0004909200122400 0x0000490920012240 0xcf87f8fe303e3c0b 0x2cf87f8fe303e3c0

def z2244 : W := mkw 0xfbfff7ffc0000000 0x3fbfff7ffc000000 0x0fffffffcfc0000e 0xc0fffffffcfc0000

def z2245 : W := mkw 0xfbfb776ffb401b60 0xbfbfb776ffb401b6 0xfff87fffffc03fff 0xcfff87fffffc03ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z1,z2,z9,z3,z5]),(0,[z8,z10,z1,z2,z11,z3,z5]),(0,[z12,z13,z8,z1,z2,z3,z5])],[(0,[z8,z14,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z3,z5,z16,z17]),(0,[z8,z1,z2,z3,z5,z6,z18]),(0,[z8,z19,z1,z2,z3,z5,z6])],[(0,[z20,z8,z21,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z22,z6]),(0,[z8,z1,z2,z3,z5,z23,z6])],[(0,[z20,z8,z24,z1,z2,z3,z5]),(1,[z8,z25,z1,z2,z3,z6]),(0,[z13,z8,z26,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z27,z5,z6]),(0,[z8,z1,z2,z3,z28,z5,z6])],[(0,[z29,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z30])],[(0,[z20,z8,z1,z31,z2,z3,z5]),(0,[z8,z1,z32,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z33]),(0,[z8,z14,z1,z2,z3,z5,z16]),(0,[z34,z8,z1,z2,z3,z5,z6])],[(0,[z35,z8,z1,z2,z3,z5,z36]),(0,[z37,z8,z1,z2,z3,z5,z6]),(0,[z8,z38,z1,z2,z3,z5,z6]),(0,[z8,z39,z1,z2,z3,z5,z6]),(0,[z8,z40,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z41,z5,z6])],[(0,[z8,z1,z2,z3,z5,z42,z6]),(0,[z8,z1,z2,z43,z3,z5,z6]),(0,[z7,z8,z1,z44,z2,z3,z5]),(0,[z8,z24,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z45,z3,z5,z6])],[(0,[z8,z46,z1,z47,z3,z5,z6]),(0,[z8,z1,z2,z48,z3,z5,z6]),(0,[z8,z49,z50,z1,z2,z3,z5]),(0,[z8,z51,z52,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z54]),(0,[z55,z8,z1,z2,z3,z5,z6]),(0,[z56,z13,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z57,z6]),(0,[z8,z49,z10,z1,z2,z3,z5]),(0,[z58,z8,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z3,z59,z60,z5]),(0,[z7,z8,z1,z2,z3,z61,z5]),(0,[z62,z8,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z63,z15])],[(0,[z8,z1,z2,z3,z4,z5,z36]),(0,[z20,z8,z64,z1,z2,z3,z5]),(0,[z8,z1,z2,z65,z3,z5,z6]),(0,[z8,z1,z2,z3,z66,z5,z6])],[(1,[z8,z21,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z67,z6]),(1,[z8,z1,z2,z3,z60,z15])],[(0,[z8,z1,z2,z3,z68,z5,z6]),(0,[z69,z8,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z3,z5,z6])],[]],
   [[(1,[z8,z70,z2,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z60,z71,z5])],[(0,[z8,z1,z31,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z60,z5,z72]),(1,[z8,z1,z2,z73,z3,z5])],[(0,[z8,z1,z2,z74,z3,z5,z6]),(0,[z8,z1,z2,z75,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z76,z6]),(0,[z8,z51,z1,z2,z77,z5,z6]),(0,[z8,z64,z1,z2,z3,z5,z78]),(0,[z8,z1,z2,z3,z79,z5,z15])],[(0,[z13,z8,z1,z2,z80,z3,z5])],[(0,[z8,z1,z2,z3,z81,z5,z6]),(0,[z82,z0,z1,z2,z3,z5,z6]),(0,[z8,z1,z44,z3,z5,z83,z6])],[],[(0,[z69,z8,z1,z2,z3,z5,z84]),(0,[z8,z1,z2,z3,z5,z6,z85]),(0,[z8,z86,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z87,z3,z5,z6]),(0,[z8,z64,z1,z3,z5,z83,z6]),(0,[z8,z1,z2,z3,z88,z5,z6]),(0,[z8,z1,z2,z3,z5,z30,z6])],[(0,[z8,z89,z1,z2,z3,z5,z6]),(1,[z8,z90,z2,z3,z5,z91]),(0,[z8,z1,z92,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z79,z5,z16])],[(0,[z8,z1,z2,z3,z5,z93,z6]),(1,[z8,z1,z2,z94,z3,z5]),(0,[z8,z1,z2,z3,z95,z5,z6]),(0,[z8,z1,z2,z3,z5,z96,z6])],[(0,[z97,z8,z1,z2,z3,z5,z6]),(1,[z98,z8,z1,z2,z3,z5]),(0,[z8,z99,z1,z2,z3,z5,z6])],[(0,[z8,z100,z1,z2,z3,z5,z6]),(0,[z82,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z9,z3,z5,z15]),(0,[z8,z101,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z102])],[(0,[z103,z35,z8,z1,z2,z3,z5]),(0,[z8,z46,z1,z2,z3,z5,z36]),(0,[z8,z104,z1,z2,z3,z5,z6]),(0,[z7,z8,z1,z2,z105,z3,z5]),(0,[z8,z1,z2,z3,z106,z5,z6])],[(0,[z8,z1,z2,z107,z3,z5,z6]),(0,[z108,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z109,z5,z6]),(0,[z8,z110,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z111,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z112]),(0,[z113,z8,z1,z2,z105,z5,z6]),(0,[z13,z8,z1,z2,z3,z4,z5]),(0,[z8,z1,z2,z3,z5,z6,z17])],[(0,[z8,z114,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z115,z6]),(0,[z8,z1,z2,z9,z3,z5,z16]),(1,[z8,z1,z2,z3,z5,z116]),(0,[z8,z117,z1,z2,z3,z5,z15])]],
   [[(0,[z35,z8,z24,z2,z3,z5,z6]),(0,[z8,z118,z1,z3,z5,z119,z6]),(0,[z20,z8,z14,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z120,z5,z6]),(0,[z8,z1,z2,z3,z61,z5,z15])],[(0,[z8,z1,z2,z3,z60,z5,z119]),(0,[z98,z8,z1,z2,z3,z5,z6]),(0,[z0,z8,z10,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z5,z91]),(0,[z8,z1,z2,z3,z5,z16,z121])],[(0,[z20,z8,z1,z2,z3,z5,z83]),(0,[z20,z8,z1,z2,z3,z5,z36]),(0,[z8,z122,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z5,z123,z6])],[(1,[z124,z8,z1,z2,z5,z6]),(0,[z20,z8,z1,z2,z3,z66,z5]),(1,[z8,z1,z2,z3,z5,z125]),(0,[z8,z1,z2,z3,z5,z126,z6])],[(0,[z8,z1,z2,z3,z127,z5,z6]),(0,[z8,z51,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z6,z54]),(0,[z8,z117,z1,z2,z3,z5,z16])],[(0,[z8,z1,z2,z3,z61,z5,z16]),(0,[z128,z8,z1,z92,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z129,z15])],[(0,[z8,z1,z2,z3,z5,z130,z6]),(0,[z8,z131,z1,z2,z3,z5,z6])],[(0,[z8,z132,z1,z2,z65,z5,z6]),(0,[z8,z10,z1,z2,z3,z5,z133]),(0,[z8,z1,z2,z3,z5,z134,z6])],[(0,[z8,z1,z2,z3,z5,z135,z6]),(0,[z8,z1,z2,z136,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z60,z5])],[(0,[z113,z8,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z137,z8,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z72,z15]),(0,[z8,z1,z2,z3,z138,z5,z15])],[(0,[z8,z139,z1,z2,z3,z140,z6]),(0,[z141,z8,z1,z2,z3,z5,z6])],[(0,[z69,z8,z1,z2,z3,z5,z6]),(0,[z142,z8,z1,z2,z3,z5,z6]),(0,[z20,z8,z1,z143,z2,z3,z5]),(0,[z8,z1,z2,z3,z144,z5,z6])],[(0,[z145,z8,z1,z2,z3,z5,z6]),(0,[z0,z8,z1,z2,z3,z5,z15]),(0,[z7,z8,z117,z1,z2,z3,z5]),(0,[z8,z14,z1,z2,z3,z5,z146]),(0,[z8,z132,z1,z2,z3,z60,z5]),(0,[z147,z8,z10,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z36])],[(0,[z8,z1,z2,z148,z3,z5,z6]),(0,[z8,z1,z2,z3,z149,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z150]),(0,[z8,z1,z2,z3,z5,z133,z36]),(0,[z8,z151,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z41,z5]),(0,[z8,z1,z2,z3,z5,z152,z15])],[(0,[z113,z8,z1,z2,z3,z5,z16]),(1,[z20,z1,z2,z3,z5,z72]),(0,[z8,z24,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z6,z153]),(0,[z8,z1,z2,z154,z3,z5,z6]),(0,[z8,z1,z155,z2,z3,z5,z6]),(0,[z8,z1,z2,z156,z3,z5,z6]),(0,[z8,z1,z2,z3,z138,z5,z16]),(1,[z8,z1,z2,z3,z5,z157])],[(1,[z69,z46,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z158,z5,z6]),(0,[z8,z1,z2,z3,z5,z83,z159]),(1,[z160,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z5,z123]),(0,[z8,z161,z1,z2,z3,z5,z15])]],
   [[(1,[z8,z1,z2,z3,z5,z162]),(0,[z8,z1,z2,z3,z5,z163,z15]),(0,[z164,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z165,z5,z6]),(0,[z8,z166,z90,z1,z2,z3,z5])],[(0,[z7,z8,z46,z1,z2,z3,z5]),(0,[z0,z8,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z167,z3,z5,z6]),(0,[z8,z1,z2,z3,z168,z5,z6]),(0,[z8,z1,z2,z77,z3,z5,z36])],[(0,[z113,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z65,z3,z5,z36]),(0,[z8,z50,z1,z2,z3,z66,z6]),(0,[z8,z1,z2,z3,z5,z121,z6]),(0,[z13,z8,z1,z2,z3,z5,z17])],[(0,[z169,z8,z51,z1,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z170]),(1,[z8,z14,z9,z3,z5,z6]),(0,[z171,z8,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z3,z71,z5])],[(1,[z8,z1,z2,z3,z5,z84]),(0,[z8,z90,z1,z2,z3,z5,z72]),(0,[z7,z8,z1,z2,z3,z172,z5]),(0,[z8,z1,z2,z173,z3,z5,z6]),(0,[z8,z1,z2,z80,z3,z60,z5])],[(0,[z0,z20,z8,z1,z2,z3,z5]),(1,[z8,z174,z1,z2,z5,z6]),(0,[z8,z1,z2,z3,z175,z5,z6]),(0,[z8,z139,z1,z2,z11,z3,z5]),(0,[z8,z50,z2,z3,z66,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z176])],[(0,[z8,z1,z177,z2,z3,z5,z6]),(0,[z8,z178,z1,z2,z3,z179,z5]),(0,[z180,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z92,z3,z5,z6,z36])],[(0,[z8,z1,z181,z2,z3,z5,z6]),(0,[z20,z8,z1,z44,z2,z3,z5]),(0,[z182,z13,z8,z1,z2,z3,z5])],[],[(1,[z8,z1,z2,z3,z5,z183]),(0,[z184,z8,z90,z1,z2,z3,z5])],[(0,[z185,z169,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z186,z6]),(0,[z8,z89,z1,z3,z59,z5,z6]),(0,[z20,z8,z1,z2,z3,z61,z5]),(0,[z187,z8,z90,z1,z2,z3,z5])],[(0,[z8,z1,z2,z105,z3,z5,z15]),(0,[z8,z64,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z188,z6]),(0,[z8,z1,z53,z2,z3,z60,z5])],[(1,[z8,z1,z2,z45,z3,z5])],[(0,[z189,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z190]),(0,[z8,z1,z2,z3,z191,z5,z6]),(0,[z8,z192,z1,z2,z3,z5,z6]),(0,[z8,z50,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z16,z91]),(1,[z8,z1,z2,z3,z5,z193]),(0,[z8,z1,z2,z3,z5,z36,z36])],[(0,[z20,z8,z1,z2,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z138,z5]),(0,[z8,z1,z2,z65,z3,z5,z183]),(0,[z8,z51,z1,z2,z3,z5,z194])]],
   [[(0,[z184,z35,z8,z1,z2,z3,z5]),(0,[z8,z195,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z105,z3,z5,z16]),(1,[z8,z26,z2,z65,z5,z6]),(0,[z8,z196,z10,z1,z2,z3,z5]),(0,[z8,z1,z197,z2,z3,z5,z6]),(0,[z13,z147,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z88,z5]),(0,[z8,z1,z2,z3,z5,z198,z6])],[(1,[z8,z51,z1,z61,z5,z6]),(0,[z8,z1,z2,z3,z199,z60,z5])],[(0,[z169,z8,z10,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z11,z3,z5]),(0,[z8,z2,z9,z3,z5,z140,z6]),(0,[z8,z200,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z60,z201,z5]),(0,[z8,z202,z1,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z109,z66,z5]),(0,[z8,z1,z2,z3,z203,z5,z6]),(0,[z204,z8,z1,z2,z3,z60,z5])],[(0,[z205,z8,z1,z2,z3,z59,z5]),(0,[z8,z90,z1,z2,z3,z5,z119]),(0,[z204,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z206,z6])],[],[(0,[z207,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z208,z5,z6])],[(0,[z209,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z210,z3,z5,z6]),(0,[z8,z24,z2,z3,z5,z140,z6]),(0,[z13,z8,z1,z2,z3,z5,z140]),(0,[z8,z1,z2,z80,z3,z79,z6]),(0,[z8,z1,z211,z2,z3,z5,z6])],[(0,[z8,z1,z2,z80,z59,z5,z6])],[(1,[z8,z1,z2,z3,z5,z6]),(0,[z212,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z143,z2,z3,z5,z36]),(0,[z137,z8,z1,z2,z3,z5,z170]),(0,[z8,z50,z1,z2,z3,z5,z15]),(0,[z8,z10,z1,z2,z80,z3,z5])],[(0,[z20,z8,z1,z2,z105,z3,z5]),(0,[z8,z213,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z133,z6]),(0,[z214,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z215,z3,z5,z6]),(0,[z216,z8,z1,z2,z3,z60,z5]),(1,[z8,z217,z1,z2,z3,z5]),(0,[z8,z26,z1,z2,z65,z5,z6]),(0,[z128,z8,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z218,z11,z3,z5])],[(0,[z7,z8,z139,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z219,z71,z5])],[(0,[z169,z8,z1,z2,z3,z5,z15]),(1,[z187,z8,z1,z2,z3,z5]),(1,[z8,z220,z2,z3,z5,z6]),(0,[z8,z1,z2,z2,z3,z5,z16])],[(0,[z8,z50,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z77,z3,z5,z6]),(0,[z8,z1,z2,z3,z221,z5,z6]),(0,[z8,z1,z2,z3,z5,z222,z36])],[(0,[z8,z223,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z224,z3,z5])]],
   [[(0,[z8,z225,z1,z2,z3,z5,z6]),(0,[z82,z8,z1,z2,z3,z5,z226]),(1,[z8,z1,z2,z3,z5,z227]),(0,[z8,z26,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z228,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z229,z6])],[(0,[z8,z1,z2,z3,z5,z16,z72]),(0,[z230,z8,z1,z2,z3,z5,z6]),(0,[z8,z231,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z123,z15])],[(0,[z169,z8,z1,z2,z3,z5,z16]),(0,[z8,z232,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z3,z5,z123])],[(0,[z69,z8,z1,z2,z3,z5,z233]),(0,[z169,z8,z1,z77,z3,z5,z6]),(1,[z8,z1,z2,z5,z93,z6]),(0,[z8,z10,z1,z2,z3,z4,z5]),(0,[z13,z8,z51,z1,z2,z3,z5]),(0,[z8,z117,z1,z2,z3,z138,z6])],[(0,[z205,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z234,z6]),(0,[z13,z8,z235,z1,z2,z3,z5])],[(0,[z8,z90,z1,z53,z2,z3,z5])],[(0,[z35,z8,z1,z2,z11,z3,z5]),(0,[z169,z20,z8,z1,z2,z3,z5]),(0,[z20,z8,z1,z2,z3,z5,z163]),(0,[z236,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z123,z16])],[(0,[z8,z132,z1,z237,z2,z5,z6]),(0,[z8,z1,z238,z2,z3,z5,z6])],[(0,[z8,z174,z1,z2,z3,z5,z6]),(0,[z239,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z240,z3,z5,z6]),(1,[z13,z8,z1,z2,z11,z5]),(0,[z8,z1,z2,z3,z5,z15,z18]),(0,[z8,z241,z1,z2,z3,z5,z6])],[(1,[z8,z242,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z243,z6]),(0,[z8,z1,z244,z2,z3,z5,z6])],[(0,[z8,z245,z1,z2,z3,z5,z6])],[(0,[z20,z8,z117,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z246,z15]),(0,[z8,z1,z2,z3,z60,z5,z15])],[(0,[z7,z13,z8,z1,z2,z3,z5]),(0,[z8,z247,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z23,z133])],[(0,[z69,z8,z1,z2,z11,z3,z5]),(1,[z8,z1,z47,z3,z5,z6]),(0,[z8,z14,z1,z9,z3,z5,z6]),(1,[z8,z178,z1,z2,z3,z5])],[(0,[z248,z8,z1,z2,z3,z5,z6]),(0,[z169,z1,z143,z2,z3,z5,z6]),(1,[z147,z8,z1,z2,z133,z6])],[(0,[z249,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z140,z15]),(0,[z8,z1,z2,z148,z11,z3,z5])]],
   [[(0,[z8,z1,z31,z2,z11,z3,z5]),(0,[z20,z8,z46,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z5,z16]),(0,[z8,z1,z250,z2,z3,z5,z6])],[(0,[z8,z132,z2,z3,z179,z5,z6]),(0,[z251,z8,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z252,z6])],[],[(1,[z8,z1,z2,z3,z5,z126]),(0,[z8,z1,z2,z11,z3,z79,z5]),(0,[z8,z1,z253,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z140,z16])],[(0,[z8,z254,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z255,z5,z6])],[(0,[z8,z1,z143,z2,z3,z5,z6]),(0,[z8,z104,z2,z3,z59,z5,z6]),(0,[z8,z256,z10,z1,z2,z3,z5]),(1,[z141,z8,z1,z2,z3,z5])],[(1,[z113,z1,z2,z59,z5,z6]),(0,[z8,z257,z1,z2,z3,z5,z6]),(0,[z147,z258,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z259,z6]),(0,[z124,z8,z1,z2,z3,z5,z6]),(0,[z8,z10,z1,z2,z3,z5,z17]),(0,[z8,z1,z2,z3,z5,z260,z6])],[(0,[z13,z169,z8,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z3,z5,z133]),(0,[z182,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z237,z2,z11,z3,z5]),(0,[z8,z64,z1,z2,z3,z83,z6])],[(0,[z69,z8,z24,z2,z3,z5,z6]),(0,[z8,z46,z1,z2,z11,z3,z5]),(1,[z8,z1,z2,z261,z3,z5]),(0,[z8,z1,z2,z262,z3,z5,z6])],[(0,[z263,z8,z1,z2,z75,z3,z5]),(0,[z264,z8,z1,z2,z3,z5,z6]),(0,[z8,z26,z1,z2,z3,z5,z153]),(0,[z8,z1,z2,z3,z5,z222,z6])],[(0,[z8,z1,z2,z3,z5,z6,z72]),(0,[z8,z1,z2,z3,z5,z265,z6]),(0,[z8,z1,z2,z3,z5,z36,z266]),(0,[z8,z1,z2,z11,z3,z267,z5])],[],[(1,[z8,z2,z268,z3,z5,z6]),(0,[z20,z8,z1,z2,z3,z138,z5]),(1,[z7,z1,z2,z3,z5,z163]),(0,[z13,z8,z1,z2,z3,z5,z91]),(0,[z8,z1,z2,z11,z3,z5,z15])],[(0,[z8,z46,z1,z269,z3,z5,z6]),(0,[z8,z270,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z271,z6]),(0,[z82,z8,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z272,z6]),(1,[z8,z273,z1,z2,z3,z5]),(0,[z8,z24,z44,z2,z3,z5,z6]),(0,[z8,z2,z3,z5,z91,z6,z274]),(0,[z8,z1,z2,z3,z168,z61,z5]),(0,[z8,z1,z2,z3,z5,z275,z6])]],
   [[(0,[z8,z1,z2,z3,z59,z5,z16]),(0,[z8,z25,z1,z2,z9,z3,z6])],[(1,[z8,z1,z2,z3,z5,z233]),(0,[z20,z8,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z194]),(0,[z8,z276,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z277,z6])],[(0,[z20,z8,z1,z2,z9,z3,z5]),(0,[z8,z90,z50,z1,z2,z3,z5]),(0,[z8,z10,z1,z92,z2,z3,z5]),(0,[z8,z1,z2,z3,z278,z5,z6]),(0,[z8,z1,z2,z3,z5,z36,z159]),(0,[z8,z1,z2,z3,z5,z279,z6])],[(1,[z7,z20,z1,z2,z3,z5]),(0,[z8,z90,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z280,z6]),(0,[z281,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z16])],[(1,[z8,z1,z2,z3,z5,z282]),(0,[z8,z1,z2,z3,z5,z152,z6]),(0,[z8,z1,z2,z3,z283,z60,z5])],[(0,[z8,z178,z1,z2,z3,z5,z6])],[(0,[z8,z1,z284,z2,z3,z5,z6]),(0,[z285,z8,z1,z2,z3,z59,z6]),(0,[z8,z1,z2,z11,z3,z179,z5]),(0,[z8,z1,z2,z3,z5,z286,z6]),(0,[z8,z256,z1,z2,z3,z5,z16]),(0,[z141,z13,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z287,z5,z6])],[(0,[z8,z90,z1,z2,z65,z3,z5]),(0,[z8,z288,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z289,z5,z6]),(0,[z8,z1,z2,z3,z201,z5,z6])],[(1,[z8,z1,z2,z3,z5,z290]),(0,[z8,z1,z2,z3,z5,z119,z6])],[(0,[z20,z8,z1,z291,z2,z3,z5]),(0,[z8,z292,z1,z2,z3,z5,z6]),(0,[z8,z51,z10,z1,z2,z3,z5])],[(0,[z8,z118,z1,z2,z3,z5,z6]),(0,[z8,z293,z1,z2,z3,z5,z6]),(0,[z8,z1,z294,z2,z3,z5,z6]),(0,[z8,z1,z2,z228,z77,z3,z5]),(0,[z147,z8,z1,z2,z3,z5,z15]),(0,[z8,z295,z1,z2,z3,z5,z6])],[(0,[z20,z8,z139,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z296]),(0,[z8,z26,z1,z237,z2,z5,z6]),(0,[z8,z297,z1,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z83,z6]),(1,[z8,z1,z2,z11,z3,z5])],[(0,[z8,z213,z1,z2,z11,z3,z5])],[(0,[z8,z298,z1,z31,z2,z3,z5]),(0,[z8,z24,z1,z2,z11,z3,z5]),(0,[z8,z10,z26,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z299])],[(0,[z8,z90,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z3,z5,z5,z6]),(1,[z8,z1,z3,z5,z16,z36]),(0,[z8,z1,z2,z3,z79,z5,z36]),(0,[z147,z8,z1,z2,z3,z5,z16])]],
   [[(0,[z300,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z301,z6]),(1,[z8,z1,z269,z3,z5,z6]),(1,[z8,z302,z1,z2,z3,z5]),(0,[z8,z1,z2,z77,z11,z3,z5]),(0,[z13,z8,z1,z2,z3,z71,z5])],[(0,[z13,z8,z1,z2,z3,z5,z72]),(0,[z8,z1,z2,z65,z11,z3,z5]),(0,[z8,z1,z2,z3,z79,z5,z157])],[(0,[z8,z132,z26,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z78])],[(0,[z82,z8,z1,z2,z59,z5,z6]),(0,[z147,z20,z8,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z5,z16]),(0,[z8,z1,z303,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z304,z16]),(0,[z8,z1,z305,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z306,z60,z5])],[(0,[z8,z52,z1,z2,z3,z5,z6])],[(0,[z216,z8,z1,z2,z3,z5,z307]),(0,[z8,z14,z2,z9,z3,z5,z6]),(1,[z8,z1,z2,z308,z5,z6]),(0,[z8,z10,z1,z2,z3,z5,z309]),(0,[z8,z1,z2,z3,z5,z310,z6])],[(0,[z113,z82,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z9,z3,z5,z36]),(0,[z8,z1,z44,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z60,z311,z5])],[(0,[z8,z139,z1,z53,z2,z3,z6])],[(0,[z8,z1,z2,z3,z5,z312,z6]),(0,[z8,z90,z313,z1,z2,z3,z5]),(0,[z8,z64,z1,z2,z3,z5,z15])],[(0,[z8,z70,z2,z3,z5,z119,z6]),(0,[z8,z26,z1,z2,z3,z5,z314])],[(0,[z7,z8,z1,z2,z80,z3,z5]),(0,[z8,z14,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z315,z3,z5,z6])],[(0,[z8,z1,z44,z2,z3,z5,z16]),(0,[z8,z117,z1,z2,z3,z5,z36]),(0,[z147,z8,z1,z2,z3,z133,z6]),(0,[z8,z1,z2,z3,z5,z6,z316]),(0,[z8,z317,z1,z2,z3,z5,z6])],[(0,[z318,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z61,z5,z36]),(0,[z8,z1,z2,z3,z5,z319,z6])],[(0,[z320,z8,z1,z2,z3,z5,z6]),(0,[z46,z1,z31,z2,z3,z5,z6]),(0,[z216,z46,z1,z2,z3,z5,z6]),(0,[z7,z8,z90,z1,z2,z3,z5]),(1,[z321,z8,z1,z2,z3,z5]),(0,[z8,z64,z1,z2,z3,z5,z16])],[(0,[z13,z8,z132,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z322,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z274]),(0,[z8,z1,z237,z2,z61,z5,z6])],[(0,[z263,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z143,z2,z3,z5,z282]),(0,[z323,z8,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z5,z119]),(0,[z324,z20,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z325,z3,z5]),(0,[z8,z1,z326,z2,z3,z5,z6])],[(0,[z327,z8,z1,z2,z3,z5,z6])],[(0,[z13,z0,z8,z1,z2,z3,z5]),(0,[z7,z8,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z328,z5,z6]),(0,[z147,z8,z1,z2,z3,z5,z279]),(0,[z8,z1,z2,z3,z60,z79,z5]),(0,[z8,z1,z2,z3,z329,z5,z6])],[(0,[z8,z1,z2,z3,z330,z5,z6]),(0,[z8,z1,z2,z3,z5,z331,z6]),(0,[z58,z8,z1,z2,z3,z5,z6])],[(0,[z7,z35,z8,z1,z2,z3,z5]),(0,[z8,z1,z143,z2,z3,z5,z290]),(0,[z137,z8,z1,z2,z332,z5,z6]),(0,[z7,z8,z1,z2,z3,z4,z5]),(0,[z147,z8,z1,z2,z3,z5,z333]),(0,[z334,z8,z1,z2,z3,z5,z6]),(1,[z13,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z5,z123,z6,z17]),(0,[z8,z1,z2,z3,z5,z63,z6])],[(0,[z8,z335,z1,z2,z3,z5,z6]),(0,[z113,z8,z1,z2,z3,z5,z36]),(0,[z8,z2,z336,z3,z59,z5,z6]),(0,[z8,z1,z2,z3,z138,z5,z36])],[],[(0,[z1,z143,z2,z75,z3,z5,z6]),(0,[z8,z1,z143,z2,z11,z3,z5]),(0,[z20,z8,z1,z2,z3,z5,z133]),(0,[z204,z8,z10,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z3,z337,z5])],[(0,[z0,z8,z1,z2,z3,z5,z36]),(1,[z8,z1,z2,z338,z3,z5]),(0,[z128,z8,z1,z2,z3,z5,z15])],[(1,[z1,z2,z339,z3,z5,z6]),(1,[z8,z1,z53,z3,z71,z6])],[(0,[z8,z1,z2,z3,z5,z6,z340]),(1,[z8,z1,z2,z3,z5,z341]),(0,[z342,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z15]),(0,[z8,z1,z2,z79,z5,z133,z6])],[(0,[z8,z1,z2,z3,z79,z5,z6])],[(0,[z108,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z119,z36]),(0,[z7,z8,z1,z2,z48,z3,z5]),(0,[z128,z8,z1,z2,z3,z5,z16])],[(0,[z8,z1,z2,z343,z3,z5,z6]),(1,[z8,z2,z336,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z344]),(0,[z8,z49,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z5,z123])]],
   [[(0,[z216,z8,z10,z1,z2,z3,z5]),(1,[z8,z345,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z346,z5,z6]),(0,[z8,z1,z2,z3,z5,z16,z16]),(1,[z8,z347,z1,z2,z3,z5])],[(0,[z8,z24,z1,z44,z3,z5,z6]),(0,[z8,z10,z1,z2,z3,z60,z5]),(0,[z185,z8,z1,z2,z3,z5,z16])],[(0,[z35,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z348,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z349,z5,z6]),(0,[z128,z20,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z53,z2,z3,z5])],[(1,[z8,z1,z2,z3,z5,z159]),(0,[z204,z8,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z9,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z282,z6]),(0,[z8,z1,z350,z3,z59,z5,z6]),(0,[z8,z1,z2,z11,z3,z59,z5]),(0,[z8,z1,z2,z3,z351,z59,z6]),(0,[z352,z8,z1,z2,z3,z5,z6])],[(0,[z8,z353,z1,z2,z3,z5,z6])],[(0,[z20,z8,z1,z2,z43,z3,z5]),(0,[z354,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z105,z3,z5,z36]),(1,[z8,z355,z1,z2,z3,z5]),(0,[z8,z313,z1,z2,z3,z5,z6]),(0,[z204,z8,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z356,z6])],[(0,[z69,z8,z90,z1,z2,z3,z5]),(0,[z169,z8,z1,z9,z3,z5,z6]),(0,[z7,z82,z8,z1,z2,z3,z5]),(0,[z8,z355,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z357,z6]),(0,[z8,z117,z1,z2,z3,z5,z6])],[(0,[z7,z8,z1,z2,z3,z5,z17]),(0,[z8,z1,z2,z3,z5,z6,z358]),(0,[z8,z1,z2,z3,z5,z359,z6]),(0,[z8,z90,z10,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z61,z5,z6])],[(0,[z216,z8,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z360,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z361]),(1,[z8,z1,z2,z3,z362,z5])],[(0,[z8,z1,z2,z105,z3,z5,z162]),(0,[z0,z8,z1,z2,z80,z3,z6]),(0,[z8,z1,z2,z3,z4,z5,z33]),(0,[z8,z1,z2,z363,z3,z5,z6])],[(0,[z13,z137,z8,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z77,z3,z5])],[(0,[z8,z1,z2,z3,z59,z5,z15]),(0,[z8,z1,z2,z364,z3,z5,z15])],[(0,[z0,z8,z1,z2,z3,z119,z6])]],
   [[(0,[z216,z8,z1,z2,z3,z5,z16])],[(0,[z216,z8,z1,z77,z3,z5,z6]),(1,[z8,z1,z2,z3,z365,z5]),(1,[z8,z1,z2,z43,z3,z5]),(0,[z8,z14,z1,z2,z3,z5,z36])],[(0,[z8,z1,z366,z2,z3,z5,z6])],[(0,[z113,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z102,z6]),(0,[z8,z1,z2,z3,z138,z5,z6])],[(0,[z7,z8,z1,z92,z2,z3,z5])],[(0,[z8,z1,z2,z75,z3,z5,z15]),(0,[z8,z217,z1,z2,z3,z5,z6]),(0,[z8,z1,z237,z2,z77,z5,z6]),(0,[z8,z1,z2,z2,z3,z5,z36])],[(0,[z8,z298,z1,z2,z3,z5,z6]),(1,[z367,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z368]),(0,[z0,z8,z1,z2,z3,z5,z6]),(0,[z0,z8,z1,z2,z3,z4,z6]),(0,[z8,z10,z1,z2,z3,z71,z5]),(0,[z8,z90,z1,z2,z3,z79,z5]),(0,[z8,z1,z2,z369,z3,z5,z6]),(0,[z8,z1,z2,z370,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z15])],[(0,[z8,z10,z1,z2,z3,z5,z72]),(0,[z8,z1,z2,z3,z5,z371,z6]),(1,[z8,z1,z2,z11,z5,z17])],[(0,[z8,z1,z2,z3,z5,z6,z372]),(0,[z8,z373,z1,z2,z3,z5,z6]),(0,[z8,z1,z92,z2,z3,z60,z5])],[(0,[z8,z1,z2,z374,z9,z3,z6]),(1,[z8,z213,z1,z2,z3,z5]),(0,[z375,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z376,z3,z5,z6]),(0,[z8,z161,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z377,z6]),(0,[z8,z1,z2,z75,z3,z5,z16]),(0,[z169,z8,z1,z2,z3,z5,z36]),(0,[z20,z8,z1,z2,z80,z3,z5]),(0,[z8,z1,z2,z3,z5,z163,z6]),(1,[z171,z1,z2,z3,z5,z6]),(0,[z8,z1,z378,z2,z3,z5,z6]),(0,[z379,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z380,z2,z3,z60,z5])],[(0,[z8,z381,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z149,z5]),(0,[z382,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z338,z3,z5,z36])],[(0,[z8,z70,z1,z2,z3,z5,z6]),(0,[z8,z1,z44,z53,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z383,z6]),(0,[z20,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z91,z15]),(1,[z8,z384,z1,z2,z3,z5]),(0,[z8,z1,z2,z315,z11,z3,z5])],[(0,[z8,z1,z31,z2,z3,z60,z5]),(0,[z8,z1,z385,z2,z3,z5,z6]),(0,[z103,z8,z10,z1,z2,z3,z5]),(0,[z8,z386,z1,z2,z3,z5,z6]),(0,[z387,z8,z1,z2,z3,z5,z6]),(0,[z8,z64,z1,z53,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z123,z36]),(0,[z8,z388,z1,z2,z3,z5,z6])],[(0,[z35,z8,z46,z2,z3,z5,z6]),(0,[z7,z8,z26,z1,z2,z3,z5]),(0,[z13,z8,z50,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z16,z96])]],
   [[(0,[z8,z10,z1,z2,z3,z5,z140]),(0,[z13,z8,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z5,z274]),(0,[z8,z389,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z390,z3,z5,z6]),(0,[z8,z1,z2,z3,z365,z59,z5]),(0,[z137,z8,z10,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z4,z6]),(0,[z391,z8,z1,z2,z3,z5,z36])],[(0,[z20,z8,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z392]),(0,[z8,z1,z2,z3,z5,z393,z6]),(0,[z8,z1,z2,z3,z5,z394,z6])],[(0,[z8,z1,z2,z224,z3,z5,z6])],[(0,[z8,z242,z143,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z395,z5,z6]),(0,[z82,z8,z10,z1,z2,z3,z5]),(0,[z8,z132,z10,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z65,z3,z5])],[(0,[z8,z1,z2,z105,z3,z5,z6])],[(0,[z69,z8,z46,z2,z3,z5,z6]),(0,[z8,z396,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z397,z6])],[(0,[z8,z10,z1,z2,z3,z5,z119]),(1,[z8,z90,z1,z2,z3,z5]),(0,[z8,z51,z1,z2,z3,z5,z15]),(0,[z8,z1,z237,z2,z3,z60,z5]),(1,[z398,z1,z2,z3,z5,z6]),(0,[z8,z1,z399,z2,z3,z5,z15])],[(0,[z8,z400,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z179,z60,z5]),(0,[z8,z1,z2,z3,z5,z401,z6]),(0,[z8,z1,z2,z3,z60,z5,z83])],[(0,[z113,z1,z2,z3,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z119,z6]),(0,[z7,z20,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z3,z179,z5])],[(0,[z8,z14,z24,z2,z3,z5,z6]),(0,[z8,z64,z139,z1,z2,z3,z6])],[(0,[z8,z1,z2,z3,z402,z5,z6]),(0,[z367,z113,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z80,z105,z5,z6]),(0,[z8,z1,z2,z3,z403,z5,z6]),(0,[z13,z8,z1,z2,z3,z5,z15])],[(1,[z8,z1,z2,z404,z3,z5]),(0,[z324,z113,z8,z1,z2,z3,z5]),(0,[z137,z8,z1,z2,z3,z5,z15]),(1,[z8,z1,z2,z3,z5,z33]),(0,[z8,z1,z2,z11,z3,z5,z163]),(0,[z8,z1,z2,z3,z5,z140,z36]),(0,[z8,z51,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z193,z6])],[(0,[z8,z50,z2,z9,z3,z5,z6]),(0,[z8,z405,z1,z2,z3,z5,z6]),(0,[z406,z8,z1,z2,z3,z5,z6])],[(0,[z7,z8,z1,z2,z3,z5,z407]),(0,[z8,z1,z408,z2,z3,z5,z6]),(1,[z8,z90,z10,z2,z3,z5])],[(0,[z8,z90,z1,z31,z2,z3,z5]),(0,[z324,z8,z1,z2,z3,z5,z6]),(0,[z8,z409,z1,z2,z3,z5,z6]),(0,[z8,z132,z1,z2,z3,z5,z15]),(0,[z230,z8,z90,z1,z2,z3,z5]),(1,[z56,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z410,z6]),(0,[z8,z1,z2,z3,z5,z411,z6])]],
   [[(0,[z13,z8,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z412,z6])],[(0,[z8,z1,z2,z3,z365,z5,z6]),(0,[z137,z8,z1,z2,z3,z5,z16]),(0,[z8,z90,z1,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z333])],[(0,[z8,z46,z1,z2,z3,z5,z112]),(0,[z8,z1,z2,z2,z3,z5,z6]),(0,[z124,z8,z1,z2,z5,z119,z6]),(0,[z184,z7,z8,z1,z2,z3,z5])],[(0,[z8,z50,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z71,z5,z15]),(0,[z8,z1,z2,z11,z3,z413,z5])],[(0,[z216,z8,z51,z1,z3,z5,z6]),(1,[z137,z1,z2,z3,z119,z6]),(0,[z13,z20,z8,z1,z2,z3,z5]),(0,[z8,z132,z1,z2,z3,z5,z16]),(0,[z8,z414,z1,z2,z3,z5,z6]),(0,[z415,z8,z1,z2,z3,z60,z5])],[(0,[z137,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z416,z3,z5,z6]),(0,[z8,z196,z1,z2,z3,z5,z6]),(0,[z8,z10,z1,z2,z3,z5,z123]),(0,[z8,z90,z1,z417,z2,z3,z5]),(0,[z8,z1,z2,z228,z3,z5,z6])],[(0,[z418,z8,z1,z2,z3,z5,z6]),(0,[z8,z139,z1,z2,z3,z60,z5])],[(0,[z169,z8,z1,z2,z3,z5,z6]),(0,[z13,z216,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z419,z5,z6]),(1,[z8,z1,z2,z3,z109,z5]),(0,[z8,z90,z1,z2,z94,z3,z5]),(0,[z8,z1,z2,z80,z3,z5,z15])],[(0,[z8,z1,z2,z3,z420,z5,z6]),(0,[z8,z421,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z71,z5,z16]),(0,[z8,z1,z2,z338,z3,z5,z6]),(0,[z422,z8,z1,z2,z3,z60,z5])],[(0,[z8,z1,z423,z2,z3,z5,z6])],[(0,[z35,z8,z139,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z424,z5,z6]),(0,[z425,z8,z1,z2,z3,z5,z6]),(0,[z426,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z16,z427])],[(0,[z8,z1,z2,z11,z3,z5,z83]),(0,[z8,z1,z2,z11,z3,z5,z36]),(0,[z8,z428,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z123,z6]),(0,[z8,z117,z1,z2,z11,z3,z5])],[(0,[z8,z1,z2,z11,z3,z66,z5]),(0,[z8,z1,z2,z80,z3,z5,z16])],[(0,[z8,z302,z1,z2,z3,z5,z6]),(0,[z8,z429,z1,z2,z3,z5,z6])],[(0,[z391,z8,z1,z2,z3,z5,z6]),(1,[z8,z24,z44,z3,z5,z6]),(0,[z8,z1,z2,z430,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z16,z15]),(0,[z147,z8,z1,z2,z80,z5,z6])],[(0,[z8,z8,z1,z2,z3,z5,z6]),(0,[z8,z26,z2,z65,z3,z5,z6])]],
   [[(0,[z8,z1,z2,z3,z5,z163,z36]),(0,[z8,z1,z2,z3,z5,z6,z431])],[(0,[z8,z1,z2,z3,z5,z432,z6]),(0,[z69,z8,z139,z2,z3,z5,z6]),(1,[z169,z1,z143,z3,z5,z6]),(0,[z7,z169,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z59,z5,z133,z6]),(0,[z8,z14,z1,z44,z3,z5,z6]),(0,[z8,z433,z1,z2,z3,z5,z6])],[(0,[z8,z1,z269,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z75,z3,z5]),(0,[z434,z8,z1,z2,z3,z5,z6]),(0,[z182,z8,z132,z1,z2,z3,z5]),(0,[z8,z1,z2,z435,z3,z5,z6])],[(1,[z8,z1,z2,z3,z5,z112]),(1,[z8,z2,z3,z436,z5,z6]),(0,[z20,z8,z1,z92,z2,z3,z5]),(0,[z7,z8,z1,z2,z3,z60,z5]),(0,[z8,z90,z1,z2,z3,z5,z274])],[(0,[z8,z1,z2,z404,z75,z3,z5]),(0,[z20,z8,z1,z2,z3,z437,z5]),(0,[z8,z1,z291,z2,z3,z5,z6]),(0,[z7,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z366,z2,z11,z3,z5])],[(0,[z113,z8,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z5,z93,z119,z6]),(0,[z8,z1,z2,z3,z60,z5,z6]),(0,[z8,z1,z2,z3,z5,z246,z6])],[(0,[z8,z1,z2,z47,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z5,z91]),(0,[z8,z51,z1,z3,z61,z5,z6]),(0,[z251,z8,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z11,z5,z6])],[(0,[z8,z10,z1,z2,z3,z5,z91]),(0,[z8,z51,z303,z2,z3,z5,z6]),(0,[z147,z8,z1,z2,z3,z5,z36]),(0,[z239,z13,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z438,z6]),(0,[z0,z8,z1,z2,z11,z3,z5]),(0,[z185,z20,z8,z1,z2,z3,z5]),(0,[z8,z217,z1,z2,z9,z3,z5]),(0,[z141,z8,z1,z2,z80,z3,z5]),(0,[z8,z1,z2,z3,z439,z5,z6])],[(0,[z8,z90,z14,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z140,z6]),(0,[z8,z1,z237,z2,z3,z5,z176]),(1,[z8,z40,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z199,z5,z16]),(0,[z8,z1,z2,z80,z3,z133,z6])],[(0,[z8,z1,z2,z3,z440,z5,z6]),(0,[z8,z441,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z3,z442,z5]),(0,[z8,z90,z1,z237,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z54]),(0,[z8,z1,z2,z3,z138,z6,z15])],[(0,[z137,z8,z1,z2,z443,z5,z6]),(0,[z8,z1,z44,z2,z3,z5,z125]),(0,[z8,z90,z1,z2,z3,z5,z83]),(0,[z8,z90,z1,z2,z3,z5,z36])],[(0,[z8,z1,z2,z444,z3,z5,z6]),(0,[z8,z1,z2,z3,z445,z5,z6]),(0,[z8,z446,z1,z2,z3,z5,z6])],[(0,[z8,z1,z1,z2,z3,z5,z6]),(0,[z8,z1,z447,z2,z3,z5,z6])],[(0,[z20,z8,z26,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z448,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z449]),(0,[z204,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z450,z6]),(0,[z8,z1,z2,z3,z451,z5,z6]),(0,[z8,z1,z2,z11,z3,z88,z5])]],
   [[(0,[z8,z1,z2,z3,z452,z5,z6]),(0,[z453,z8,z1,z2,z3,z5,z6])],[(0,[z8,z454,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z455]),(0,[z8,z1,z220,z2,z3,z5,z6])],[],[(0,[z8,z26,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z11,z3,z61,z5])],[(0,[z8,z90,z1,z143,z2,z3,z5]),(0,[z8,z1,z44,z2,z3,z5,z36])],[(0,[z8,z1,z2,z3,z59,z5,z6]),(0,[z8,z1,z2,z3,z149,z4,z5]),(0,[z98,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z456,z6]),(0,[z8,z1,z2,z3,z5,z36,z17])],[(0,[z8,z457,z1,z2,z3,z5,z6]),(0,[z8,z10,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z94,z3,z5,z6]),(0,[z8,z64,z1,z2,z3,z5,z36]),(0,[z8,z384,z1,z2,z3,z5,z6])],[(0,[z35,z8,z1,z2,z3,z60,z5]),(0,[z216,z20,z8,z1,z2,z3,z5]),(0,[z458,z8,z1,z2,z3,z5,z6]),(1,[z8,z1,z350,z3,z5,z6]),(0,[z8,z1,z2,z105,z11,z3,z5]),(0,[z459,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z53,z9,z3,z5,z6]),(0,[z8,z117,z1,z2,z3,z60,z6])],[(0,[z8,z90,z1,z2,z3,z59,z5]),(0,[z7,z8,z1,z2,z3,z71,z5]),(0,[z8,z26,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z11,z3,z5,z6]),(1,[z8,z117,z1,z2,z3,z60])],[(0,[z8,z1,z2,z3,z5,z233,z6]),(0,[z7,z8,z1,z2,z3,z5,z72]),(0,[z8,z2,z3,z66,z5,z140,z6]),(0,[z8,z50,z1,z2,z3,z5,z36])],[(0,[z8,z460,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z461,z6]),(0,[z13,z8,z1,z2,z77,z3,z5])],[(0,[z7,z147,z8,z1,z2,z3,z5]),(0,[z8,z256,z1,z2,z3,z5,z6])],[(1,[z205,z8,z1,z2,z3,z5]),(0,[z147,z82,z8,z1,z2,z5,z6]),(0,[z8,z1,z2,z3,z60,z5,z163]),(0,[z8,z462,z1,z2,z3,z5,z6])],[(0,[z113,z147,z8,z1,z2,z5,z6]),(1,[z8,z104,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z463,z6]),(1,[z8,z1,z2,z3,z5,z226]),(0,[z8,z132,z1,z2,z179,z5,z6]),(0,[z464,z8,z1,z2,z3,z5,z6]),(0,[z8,z465,z1,z2,z3,z5,z6]),(0,[z147,z8,z1,z2,z5,z133,z6])],[(0,[z69,z8,z1,z2,z3,z60,z5]),(0,[z113,z8,z1,z2,z79,z5,z6]),(0,[z8,z457,z24,z1,z2,z3,z5])],[(0,[z466,z8,z1,z2,z3,z5,z6])]],
   [[(0,[z8,z1,z2,z336,z3,z5,z6]),(0,[z422,z0,z8,z1,z2,z3,z5]),(0,[z8,z14,z1,z2,z11,z3,z5]),(0,[z8,z90,z1,z44,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z309,z6]),(0,[z8,z1,z2,z3,z5,z16,z274]),(0,[z258,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z467,z2,z3,z5,z6]),(0,[z169,z8,z1,z75,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z468,z6]),(0,[z8,z1,z2,z105,z5,z133,z6]),(1,[z8,z52,z2,z3,z5,z6]),(0,[z8,z317,z1,z2,z11,z3,z5])],[(0,[z8,z1,z2,z469,z3,z5,z6]),(0,[z169,z8,z64,z1,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z5,z140]),(0,[z8,z1,z2,z3,z5,z470,z6])],[(0,[z8,z256,z24,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z3,z79,z5])],[(0,[z8,z1,z2,z3,z5,z471,z6]),(0,[z8,z1,z2,z3,z472,z5,z6]),(0,[z8,z139,z1,z87,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z91,z6]),(0,[z8,z1,z77,z3,z61,z5,z6]),(0,[z147,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z473,z6]),(0,[z8,z1,z2,z3,z5,z15,z455])],[(0,[z8,z25,z1,z2,z3,z5,z6]),(0,[z8,z474,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z475]),(0,[z82,z8,z1,z2,z105,z5,z6]),(0,[z128,z8,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z315,z80,z3,z5]),(0,[z8,z1,z2,z3,z60,z287,z5]),(0,[z8,z1,z2,z3,z362,z5,z6])],[(0,[z216,z8,z1,z9,z3,z5,z6]),(0,[z20,z8,z1,z2,z3,z4,z5]),(1,[z8,z1,z2,z3,z5,z407]),(0,[z7,z8,z132,z1,z2,z3,z5]),(0,[z8,z1,z2,z11,z5,z6,z17])],[(0,[z8,z1,z2,z3,z476,z5,z6]),(0,[z8,z1,z2,z3,z5,z304,z6]),(0,[z8,z90,z1,z2,z3,z5,z6]),(0,[z477,z8,z1,z2,z3,z5,z6]),(0,[z8,z345,z1,z2,z3,z5,z6]),(0,[z8,z64,z1,z2,z3,z5,z193])],[(0,[z46,z1,z143,z2,z3,z5,z6]),(0,[z169,z8,z1,z2,z11,z3,z5]),(0,[z7,z8,z1,z2,z3,z5,z119]),(1,[z8,z1,z2,z3,z5,z260]),(1,[z8,z1,z2,z80,z79,z6])],[(0,[z8,z1,z2,z404,z3,z5,z6]),(0,[z8,z347,z1,z2,z3,z60,z5])],[(0,[z8,z46,z1,z2,z3,z60,z5]),(0,[z285,z8,z1,z2,z3,z5,z6]),(0,[z7,z0,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z478]),(0,[z8,z1,z2,z3,z60,z5,z36])],[(0,[z8,z1,z2,z3,z60,z66,z5]),(0,[z8,z1,z2,z3,z5,z15,z15])],[(0,[z8,z1,z479,z2,z3,z5,z6])],[(0,[z7,z8,z51,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z480,z5])],[(0,[z0,z1,z2,z3,z59,z5,z6]),(0,[z8,z1,z2,z105,z3,z5,z227]),(1,[z481,z8,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z482,z3,z5,z6]),(0,[z8,z24,z2,z3,z179,z5,z6]),(0,[z8,z90,z24,z1,z2,z3,z5]),(0,[z327,z8,z90,z1,z2,z3,z5])],[(0,[z367,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z44,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z483,z6]),(0,[z8,z1,z2,z268,z3,z5,z6]),(0,[z82,z8,z1,z2,z3,z5,z15]),(0,[z20,z8,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z484,z6]),(0,[z8,z1,z2,z3,z5,z6,z485]),(1,[z251,z8,z1,z2,z3,z5])],[(0,[z8,z90,z1,z2,z73,z3,z5]),(0,[z8,z64,z1,z2,z3,z5,z6]),(0,[z8,z486,z1,z2,z3,z5,z16])],[(0,[z8,z143,z2,z268,z3,z5,z6]),(0,[z8,z1,z2,z308,z9,z5,z6])],[(0,[z103,z20,z8,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z163,z6,z72]),(0,[z8,z1,z2,z3,z487,z5,z6]),(0,[z8,z1,z2,z3,z5,z488,z6])],[(0,[z8,z1,z2,z489,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z179,z5]),(0,[z8,z1,z2,z3,z5,z6,z116]),(0,[z8,z1,z490,z2,z3,z5,z6])],[(0,[z82,z8,z1,z2,z3,z5,z16]),(0,[z7,z8,z1,z2,z3,z5,z123]),(0,[z8,z1,z2,z3,z491,z5,z6]),(0,[z8,z64,z220,z2,z3,z5,z6]),(0,[z13,z8,z1,z238,z2,z3,z5])],[(0,[z8,z492,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z9,z11,z3,z5]),(0,[z8,z1,z2,z3,z493,z5,z6])],[(0,[z8,z1,z2,z3,z5,z162,z6]),(1,[z8,z1,z2,z48,z3,z5])],[(0,[z8,z1,z2,z3,z59,z5,z36]),(0,[z82,z20,z8,z1,z2,z3,z5]),(0,[z8,z10,z1,z53,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z274])],[(0,[z13,z8,z1,z31,z2,z3,z5]),(0,[z494,z8,z1,z2,z3,z5,z6]),(0,[z20,z8,z1,z2,z3,z5,z17]),(0,[z8,z1,z2,z3,z5,z495,z6]),(0,[z8,z457,z1,z2,z3,z5,z36]),(1,[z8,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z60,z6,z15])],[(1,[z7,z8,z1,z2,z3,z5]),(1,[z8,z496,z1,z2,z3,z5]),(0,[z214,z8,z1,z2,z3,z60,z5])],[(1,[z8,z89,z1,z3,z5,z6]),(0,[z8,z24,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z497,z5,z6])],[(1,[z263,z8,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z5,z163]),(0,[z8,z139,z1,z2,z3,z66,z6]),(0,[z56,z8,z1,z2,z77,z3,z5]),(1,[z8,z486,z1,z2,z3,z5])]],
   [[],[(0,[z169,z8,z1,z143,z3,z5,z6]),(0,[z8,z26,z1,z2,z179,z5,z6]),(0,[z8,z1,z498,z2,z3,z5,z6]),(0,[z8,z1,z2,z77,z3,z60,z5]),(0,[z8,z1,z2,z3,z219,z5,z6])],[(0,[z35,z8,z31,z2,z3,z5,z6]),(0,[z8,z1,z2,z75,z3,z5,z36]),(0,[z8,z1,z2,z65,z3,z60,z5]),(0,[z13,z8,z64,z1,z2,z3,z5])],[(0,[z7,z8,z1,z499,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z500,z6]),(0,[z128,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z144,z5,z119]),(0,[z8,z501,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z502,z5,z6]),(0,[z8,z1,z2,z3,z5,z503,z6])],[(0,[z7,z137,z8,z1,z2,z3,z5]),(0,[z8,z1,z504,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z16,z6]),(0,[z8,z1,z2,z3,z5,z6,z157])],[(0,[z505,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z506,z2,z3,z5,z6]),(0,[z185,z8,z1,z2,z3,z5,z6]),(1,[z8,z139,z2,z3,z140,z6]),(0,[z187,z8,z50,z1,z2,z3,z5]),(0,[z425,z13,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z3,z5,z102])],[(0,[z20,z8,z1,z2,z3,z71,z5]),(0,[z8,z117,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z11,z3,z138,z5])],[(0,[z20,z8,z1,z2,z3,z5,z72]),(1,[z182,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z507,z3,z5,z6])],[(0,[z69,z8,z31,z2,z3,z5,z6]),(0,[z508,z20,z8,z1,z2,z3,z5]),(0,[z509,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z510,z2,z3,z5,z6]),(0,[z8,z511,z1,z2,z3,z5,z36])],[(0,[z8,z1,z512,z2,z3,z5,z6]),(0,[z8,z139,z1,z510,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z91,z36]),(0,[z8,z1,z2,z11,z3,z111,z5]),(0,[z8,z1,z2,z11,z11,z3,z5])],[(0,[z8,z139,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z513,z6]),(0,[z8,z1,z2,z240,z3,z60,z5])],[(0,[z216,z8,z1,z2,z3,z5,z514])],[(0,[z204,z8,z1,z2,z3,z5,z6]),(0,[z169,z8,z1,z44,z3,z5,z6]),(0,[z8,z1,z2,z3,z179,z5,z16]),(0,[z8,z1,z2,z3,z311,z5,z6])],[(0,[z8,z1,z2,z3,z5,z15,z274]),(0,[z8,z1,z2,z73,z3,z5,z6]),(1,[z8,z1,z92,z3,z5,z36]),(0,[z515,z8,z1,z2,z3,z5,z6])],[(1,[z216,z1,z75,z3,z5,z6]),(0,[z13,z8,z1,z2,z75,z3,z5]),(0,[z8,z1,z2,z3,z5,z516,z6]),(0,[z8,z90,z1,z2,z3,z66,z5]),(0,[z8,z1,z2,z325,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z517])]],
   [[(0,[z35,z1,z31,z2,z3,z5,z6]),(0,[z8,z1,z2,z339,z3,z5,z6]),(0,[z8,z10,z1,z2,z77,z3,z5]),(0,[z13,z8,z1,z2,z3,z5,z274]),(0,[z518,z8,z1,z2,z3,z5,z6])],[(0,[z113,z8,z90,z1,z2,z3,z5]),(0,[z20,z8,z1,z2,z3,z5,z140]),(0,[z8,z24,z26,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z519,z6]),(0,[z137,z1,z2,z3,z5,z119,z6]),(0,[z187,z8,z1,z2,z3,z5,z15])],[(0,[z249,z7,z8,z1,z2,z3,z5])],[(0,[z0,z8,z90,z1,z2,z3,z5]),(0,[z8,z26,z2,z9,z3,z5,z6]),(0,[z8,z51,z1,z2,z3,z5,z36])],[(0,[z216,z8,z1,z2,z3,z5,z6]),(0,[z82,z1,z2,z3,z5,z119,z6])],[(0,[z20,z8,z132,z1,z2,z3,z5]),(0,[z13,z8,z14,z1,z2,z3,z5]),(0,[z8,z139,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z520,z3,z5,z6]),(0,[z147,z8,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z17,z15])],[(0,[z216,z35,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z514]),(0,[z8,z1,z2,z3,z521,z5,z6]),(0,[z7,z8,z50,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z153]),(1,[z8,z1,z2,z3,z5,z194]),(0,[z13,z8,z1,z237,z2,z3,z5])],[(0,[z8,z1,z2,z3,z522,z5,z6]),(0,[z8,z523,z1,z2,z3,z5,z6]),(0,[z7,z8,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z524,z5,z6]),(0,[z13,z8,z1,z2,z3,z5,z83]),(0,[z8,z1,z2,z3,z5,z525,z36]),(0,[z13,z8,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z364,z3,z5,z6])],[(0,[z8,z1,z143,z2,z3,z60,z5]),(0,[z137,z8,z1,z2,z3,z5,z36]),(0,[z8,z10,z1,z2,z3,z79,z5])],[(1,[z8,z1,z3,z526,z5,z6])],[(0,[z8,z90,z1,z2,z9,z3,z5]),(0,[z8,z139,z1,z2,z3,z5,z16]),(0,[z13,z160,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z226,z6]),(1,[z8,z1,z2,z3,z5,z170]),(0,[z8,z1,z2,z3,z5,z16,z163]),(0,[z8,z132,z1,z2,z3,z5,z36]),(0,[z8,z1,z527,z2,z3,z5,z6])],[(0,[z8,z528,z1,z2,z3,z5,z6]),(0,[z20,z8,z51,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z65,z3,z5]),(0,[z8,z50,z1,z2,z3,z140,z6]),(0,[z529,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z530,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z176]),(0,[z8,z1,z2,z3,z60,z5,z133]),(0,[z160,z8,z1,z2,z3,z5,z6]),(1,[z13,z8,z1,z2,z5,z123])],[(0,[z8,z1,z2,z75,z3,z5,z6])]],
   [[(0,[z8,z1,z2,z3,z437,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z6])],[(0,[z69,z46,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z143,z2,z3,z5]),(0,[z8,z213,z132,z1,z2,z3,z5])],[(0,[z20,z8,z1,z2,z3,z5,z531]),(0,[z8,z1,z2,z532,z3,z5,z6]),(0,[z8,z1,z2,z3,z533,z5,z6])],[(0,[z35,z8,z2,z65,z3,z5,z6]),(0,[z35,z8,z2,z3,z66,z5,z6]),(0,[z8,z1,z2,z3,z5,z534,z6]),(0,[z8,z1,z2,z535,z3,z5,z6]),(0,[z145,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z536]),(1,[z8,z1,z2,z3,z5,z309]),(0,[z8,z1,z2,z3,z442,z5,z6])],[(0,[z8,z1,z2,z3,z5,z537,z6]),(0,[z8,z1,z2,z3,z5,z36,z72]),(0,[z8,z538,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z125,z6]),(1,[z8,z1,z2,z3,z5,z539]),(0,[z8,z10,z1,z2,z3,z5,z15]),(0,[z8,z90,z1,z2,z3,z540,z5]),(0,[z8,z1,z2,z80,z3,z5,z36]),(0,[z324,z8,z1,z2,z11,z3,z5])],[(0,[z8,z541,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z59,z5]),(0,[z8,z64,z1,z2,z11,z3,z5]),(1,[z8,z1,z2,z3,z5,z121]),(0,[z8,z1,z2,z3,z5,z15,z449])],[(0,[z20,z8,z1,z2,z3,z5,z123]),(0,[z8,z90,z1,z2,z3,z61,z5]),(0,[z8,z511,z1,z2,z3,z5,z6])],[(0,[z8,z1,z542,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z60,z362,z5])],[(0,[z8,z50,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z337,z5,z6]),(0,[z8,z543,z1,z2,z3,z5,z6]),(0,[z544,z8,z1,z2,z3,z5,z6]),(1,[z8,z235,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z45,z3,z5])],[(1,[z35,z31,z2,z3,z5,z6]),(1,[z8,z50,z2,z3,z66,z6]),(0,[z8,z10,z1,z2,z3,z5,z16])],[(0,[z69,z8,z2,z3,z66,z5,z6]),(0,[z8,z1,z545,z2,z3,z5,z6]),(0,[z8,z1,z2,z65,z3,z5,z539]),(1,[z8,z1,z237,z77,z5,z6]),(0,[z8,z1,z2,z228,z11,z3,z5]),(0,[z8,z546,z1,z2,z3,z5,z6])],[(0,[z8,z242,z1,z2,z3,z5,z6]),(0,[z8,z1,z53,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z547,z5,z6]),(0,[z8,z1,z2,z3,z5,z16,z36])],[(0,[z35,z8,z10,z1,z2,z3,z5]),(0,[z137,z8,z1,z2,z80,z3,z6]),(1,[z8,z1,z2,z3,z5,z531]),(0,[z8,z10,z1,z2,z3,z179,z5])],[(0,[z13,z8,z1,z44,z2,z3,z5])],[(0,[z8,z2,z3,z436,z5,z119,z6]),(0,[z8,z2,z9,z3,z179,z5,z6]),(0,[z8,z1,z2,z374,z3,z5,z6]),(0,[z8,z139,z1,z2,z3,z5,z548]),(0,[z8,z1,z549,z2,z3,z5,z6]),(0,[z8,z51,z1,z237,z3,z5,z6])],[(0,[z7,z216,z8,z1,z2,z3,z5]),(0,[z550,z8,z1,z2,z3,z5,z6]),(0,[z137,z8,z1,z2,z3,z119,z6]),(0,[z8,z384,z1,z2,z3,z5,z133])]],
   [[(0,[z8,z1,z551,z2,z3,z5,z6]),(0,[z552,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z83,z16])],[(0,[z553,z8,z1,z2,z3,z5,z6]),(0,[z8,z51,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z199,z5,z83]),(0,[z8,z1,z2,z11,z3,z5,z133]),(0,[z8,z1,z399,z2,z3,z5,z6])],[(0,[z35,z8,z132,z2,z3,z5,z6]),(0,[z554,z8,z1,z2,z3,z5,z6]),(0,[z13,z113,z8,z1,z2,z3,z5]),(0,[z555,z8,z1,z2,z3,z5,z6]),(0,[z20,z8,z1,z2,z535,z3,z5]),(0,[z8,z414,z90,z1,z2,z3,z5])],[(0,[z69,z8,z10,z1,z2,z3,z5]),(0,[z204,z8,z1,z2,z3,z5,z36])],[(0,[z8,z273,z1,z2,z3,z5,z6]),(0,[z1,z2,z339,z9,z3,z5,z6]),(0,[z8,z10,z1,z1,z2,z3,z5]),(0,[z515,z8,z1,z2,z3,z5,z36]),(0,[z13,z8,z1,z305,z2,z3,z5]),(0,[z477,z13,z8,z1,z2,z3,z5])],[(0,[z169,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z237,z2,z3,z5,z310]),(0,[z8,z1,z2,z3,z5,z525,z6]),(0,[z128,z8,z1,z2,z11,z3,z5]),(0,[z13,z8,z1,z2,z3,z5,z6])],[(1,[z8,z1,z2,z3,z5,z307]),(0,[z8,z1,z2,z556,z3,z5,z6]),(0,[z8,z90,z1,z2,z105,z3,z5]),(0,[z137,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z557,z6]),(1,[z8,z1,z2,z3,z5,z314]),(1,[z8,z1,z2,z3,z5,z30])],[(0,[z8,z1,z2,z3,z60,z138,z5])],[(0,[z20,z8,z1,z2,z3,z5,z91]),(0,[z558,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z559,z16])],[(0,[z8,z1,z2,z3,z5,z560,z6]),(0,[z8,z1,z561,z2,z3,z5,z6]),(0,[z8,z132,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z562,z6]),(1,[z8,z1,z2,z315,z3,z5])],[(0,[z563,z8,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z228,z3,z5])],[(0,[z216,z8,z1,z2,z3,z5,z36]),(0,[z8,z1,z92,z2,z3,z5,z15])],[(0,[z35,z8,z1,z2,z3,z5,z16]),(1,[z8,z1,z2,z535,z3,z5]),(1,[z8,z256,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z564,z5,z6]),(0,[z7,z8,z1,z53,z2,z3,z5]),(0,[z13,z8,z24,z1,z2,z3,z5]),(0,[z8,z565,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z566,z5,z6]),(0,[z8,z1,z2,z3,z71,z5,z6]),(0,[z8,z1,z2,z3,z5,z567,z36]),(0,[z8,z398,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z267,z5,z6]),(0,[z367,z13,z8,z1,z2,z3,z5])],[(0,[z8,z1,z568,z2,z3,z5,z6]),(0,[z8,z14,z1,z2,z3,z60,z5]),(1,[z8,z457,z1,z2,z3,z5]),(1,[z8,z132,z2,z179,z5,z6]),(0,[z8,z1,z2,z315,z3,z60,z5])],[(0,[z98,z0,z8,z1,z2,z3,z5]),(0,[z8,z51,z26,z1,z2,z5,z6])]],
   [[(0,[z216,z8,z64,z1,z3,z5,z6]),(1,[z391,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z569,z5,z6]),(0,[z8,z26,z1,z2,z3,z5,z36]),(0,[z8,z139,z1,z2,z3,z5,z431]),(0,[z8,z1,z2,z570,z3,z5,z6]),(0,[z8,z1,z92,z2,z3,z5,z16])],[(0,[z8,z1,z31,z2,z3,z5,z15]),(0,[z1,z2,z105,z3,z59,z5,z6]),(0,[z8,z90,z1,z2,z3,z5,z133]),(0,[z8,z1,z2,z80,z3,z5,z6]),(0,[z481,z8,z1,z2,z3,z5,z15])],[(0,[z8,z46,z1,z2,z3,z5,z534]),(0,[z169,z8,z1,z3,z71,z5,z6]),(0,[z8,z571,z1,z2,z3,z5,z6]),(0,[z8,z90,z2,z3,z5,z91,z6])],[(0,[z8,z1,z2,z3,z5,z16,z393])],[(0,[z8,z1,z2,z3,z5,z146,z6]),(0,[z572,z8,z1,z2,z3,z5,z6])],[(0,[z8,z10,z1,z2,z75,z3,z5]),(0,[z8,z573,z1,z2,z3,z5,z6])],[(0,[z8,z1,z31,z2,z3,z5,z16]),(0,[z13,z69,z8,z1,z2,z3,z5]),(0,[z8,z574,z1,z2,z3,z5,z6]),(1,[z324,z8,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z3,z5,z274]),(0,[z8,z1,z2,z3,z5,z6,z36]),(0,[z8,z1,z575,z2,z3,z5,z6])],[(0,[z20,z8,z10,z1,z2,z3,z5])],[(0,[z35,z1,z143,z2,z3,z5,z6]),(0,[z20,z8,z1,z2,z3,z521,z5]),(1,[z8,z1,z2,z3,z168,z5])],[(0,[z8,z1,z417,z2,z3,z5,z6]),(0,[z8,z1,z576,z2,z3,z5,z6]),(0,[z8,z577,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z138,z15])],[(0,[z8,z1,z237,z2,z3,z5,z15]),(0,[z8,z64,z345,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z578,z5,z6]),(0,[z8,z1,z2,z3,z179,z5,z15]),(0,[z8,z51,z1,z2,z3,z5,z126])],[(0,[z8,z90,z46,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z3,z5,z163]),(0,[z8,z1,z2,z3,z5,z579,z6])],[(0,[z8,z421,z1,z2,z3,z5,z6]),(0,[z8,z10,z1,z237,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z580,z6]),(0,[z8,z581,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z84]),(0,[z8,z1,z2,z582,z3,z5,z6]),(0,[z8,z583,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z199,z5,z6])],[(1,[z184,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z290]),(0,[z8,z1,z237,z2,z3,z5,z16]),(0,[z128,z13,z8,z1,z2,z3,z5]),(0,[z529,z8,z1,z2,z11,z3,z5]),(0,[z8,z202,z1,z2,z3,z5,z6])]],
   [[(0,[z8,z46,z1,z2,z3,z5,z16]),(0,[z8,z584,z1,z2,z3,z5,z6]),(1,[z8,z1,z510,z3,z5,z6]),(0,[z321,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z237,z77,z3,z5,z6])],[(0,[z8,z1,z2,z75,z11,z3,z5]),(0,[z8,z1,z2,z585,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z586,z6]),(0,[z8,z1,z2,z3,z172,z5,z6]),(1,[z8,z10,z1,z2,z3,z5])],[(0,[z7,z8,z1,z2,z77,z3,z5]),(0,[z8,z213,z10,z1,z2,z3,z5])],[(1,[z8,z1,z2,z3,z5,z534]),(0,[z8,z24,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z183]),(0,[z8,z1,z2,z3,z5,z36,z340])],[(0,[z8,z1,z587,z2,z3,z5,z6]),(0,[z8,z457,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z588,z5,z6])],[(0,[z589,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z590,z3,z5,z6]),(1,[z230,z8,z1,z2,z3,z5]),(0,[z8,z64,z1,z2,z3,z71,z6]),(0,[z128,z8,z1,z3,z5,z16,z6])],[(0,[z591,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z9,z3,z60,z5])],[(1,[z103,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z6,z592]),(0,[z8,z1,z2,z3,z5,z593,z6]),(0,[z594,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z595,z6])],[(0,[z147,z0,z8,z1,z2,z3,z6]),(0,[z8,z90,z1,z2,z3,z138,z5]),(0,[z8,z1,z2,z3,z5,z567,z6])],[(0,[z8,z10,z1,z2,z3,z59,z5]),(0,[z20,z8,z1,z2,z3,z5,z119]),(0,[z7,z8,z1,z2,z3,z79,z5]),(0,[z8,z1,z596,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z597]),(0,[z598,z8,z1,z2,z3,z5,z6])],[(0,[z13,z8,z1,z2,z3,z66,z5]),(0,[z8,z1,z2,z3,z599,z5,z6]),(0,[z8,z1,z2,z3,z600,z5,z36]),(0,[z8,z117,z1,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z351,z5,z6]),(0,[z8,z1,z2,z11,z3,z4,z5]),(0,[z8,z26,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z61,z60,z5])],[(0,[z601,z8,z1,z2,z3,z5,z6])],[(0,[z602,z8,z1,z2,z3,z5,z6]),(0,[z82,z8,z1,z2,z3,z5,z36]),(0,[z7,z8,z1,z2,z65,z3,z5]),(0,[z8,z1,z2,z603,z3,z5,z6]),(1,[z529,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z364,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z604,z5,z6])],[(1,[z415,z8,z1,z2,z3,z5])],[(0,[z236,z8,z1,z2,z3,z5,z6]),(0,[z82,z1,z2,z105,z3,z5,z6]),(0,[z8,z1,z2,z308,z3,z5,z6]),(0,[z8,z1,z2,z3,z605,z179,z5]),(0,[z8,z1,z2,z3,z66,z5,z15]),(0,[z147,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z606,z2,z3,z5,z6]),(0,[z8,z40,z1,z2,z3,z5,z16]),(0,[z147,z398,z1,z2,z3,z5,z6])],[(0,[z216,z169,z1,z2,z3,z5,z6]),(0,[z8,z24,z1,z2,z3,z5,z16]),(1,[z8,z10,z2,z3,z5,z274]),(0,[z8,z51,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z71,z5,z36])],[(0,[z8,z607,z1,z2,z3,z5,z6]),(0,[z422,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z608,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z548,z6]),(1,[z515,z8,z1,z2,z3,z5])],[(0,[z113,z8,z1,z2,z3,z60,z5]),(0,[z7,z8,z1,z2,z3,z5,z15]),(0,[z8,z1,z44,z2,z11,z3,z5]),(0,[z8,z90,z90,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z436,z5,z6]),(1,[z422,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z609,z5,z6]),(0,[z8,z1,z2,z65,z3,z5,z16]),(0,[z8,z90,z139,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z66,z5,z16])],[(0,[z8,z1,z610,z2,z3,z5,z6]),(1,[z8,z1,z2,z332,z5,z6]),(0,[z13,z8,z1,z2,z9,z3,z5])],[(0,[z0,z8,z1,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z5,z6,z227]),(0,[z8,z1,z611,z2,z3,z5,z6]),(0,[z8,z612,z1,z2,z3,z5,z6])],[(0,[z8,z613,z1,z2,z3,z5,z6]),(0,[z216,z8,z1,z44,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z5,z16]),(0,[z8,z132,z1,z2,z11,z3,z5]),(1,[z8,z1,z2,z3,z5,z78]),(0,[z8,z1,z3,z5,z16,z6,z36]),(0,[z8,z1,z2,z614,z3,z5,z6])],[(0,[z20,z8,z1,z53,z2,z3,z5]),(0,[z8,z615,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z616,z5,z6]),(0,[z617,z8,z1,z2,z3,z5,z6])],[(0,[z69,z8,z2,z65,z3,z5,z6]),(0,[z8,z1,z618,z2,z3,z5,z6]),(1,[z8,z1,z87,z3,z5,z6])],[(0,[z8,z21,z1,z2,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z179,z5]),(0,[z8,z1,z2,z3,z5,z83,z15]),(0,[z8,z1,z2,z3,z5,z36,z15])],[(0,[z8,z619,z1,z2,z3,z5,z6]),(0,[z7,z20,z8,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z620,z3,z5,z6]),(0,[z8,z1,z2,z3,z540,z5,z6])],[(0,[z8,z1,z2,z3,z5,z407,z6]),(0,[z8,z64,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z621,z5,z6])],[(0,[z8,z1,z2,z3,z5,z539,z6]),(0,[z8,z622,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z17])],[(0,[z8,z623,z1,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z3,z61,z5]),(0,[z8,z1,z2,z80,z11,z3,z5])],[(0,[z8,z1,z2,z3,z5,z6,z266]),(1,[z8,z1,z2,z3,z5,z548])],[(0,[z8,z10,z1,z31,z2,z3,z5]),(0,[z216,z1,z2,z75,z3,z5,z6]),(0,[z1,z2,z3,z59,z5,z119,z6]),(0,[z8,z624,z1,z2,z3,z5,z6]),(0,[z8,z625,z1,z2,z3,z5,z6])],[(0,[z103,z8,z1,z2,z3,z5,z6]),(0,[z626,z8,z1,z2,z3,z5,z6])],[(0,[z8,z10,z573,z1,z2,z3,z5]),(0,[z8,z270,z10,z1,z2,z3,z5]),(0,[z98,z8,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z105,z3,z60,z5]),(0,[z97,z20,z8,z1,z2,z3,z5]),(0,[z8,z486,z1,z2,z3,z5,z6])],[(0,[z627,z8,z1,z2,z3,z5,z6]),(0,[z137,z8,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z600,z5,z6]),(0,[z8,z1,z2,z3,z628,z5,z6]),(0,[z8,z1,z2,z11,z3,z3,z5])],[(0,[z35,z8,z1,z2,z3,z5,z15]),(0,[z8,z1,z629,z2,z3,z5,z6]),(0,[z113,z8,z1,z2,z59,z5,z6]),(1,[z285,z8,z1,z2,z3,z6]),(0,[z7,z8,z64,z1,z2,z3,z5]),(1,[z8,z1,z2,z374,z3,z6]),(0,[z8,z1,z2,z3,z5,z6,z159]),(0,[z8,z1,z53,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z115,z16])],[(0,[z8,z50,z1,z53,z2,z3,z6]),(0,[z8,z10,z1,z294,z2,z3,z5]),(0,[z8,z235,z1,z2,z3,z5,z6])],[(0,[z69,z8,z132,z2,z3,z5,z6]),(0,[z82,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z630,z2,z3,z5,z6])],[(0,[z8,z496,z1,z2,z3,z5,z6])],[],[(0,[z8,z1,z2,z3,z4,z5,z15]),(0,[z8,z1,z2,z3,z631,z5,z6])]],
   [[(0,[z56,z8,z1,z2,z3,z5,z36]),(0,[z141,z8,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z3,z632,z5,z6]),(0,[z69,z8,z1,z2,z3,z5,z15]),(0,[z20,z8,z1,z2,z77,z3,z5]),(0,[z8,z1,z2,z3,z283,z5,z6]),(0,[z128,z8,z90,z1,z2,z3,z5]),(0,[z633,z8,z1,z2,z3,z5,z6]),(0,[z13,z13,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z634,z3,z5,z6]),(1,[z214,z8,z1,z2,z3,z5])],[(0,[z216,z8,z1,z75,z3,z5,z6]),(1,[z8,z1,z2,z3,z144,z5]),(0,[z8,z10,z1,z2,z3,z5,z163]),(0,[z8,z1,z2,z3,z5,z635,z6]),(0,[z204,z8,z1,z2,z11,z3,z5])],[(0,[z35,z20,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z105,z3,z5]),(0,[z8,z1,z2,z3,z443,z5,z6])],[(0,[z8,z1,z2,z3,z4,z5,z16]),(0,[z8,z139,z50,z2,z3,z5,z6]),(0,[z8,z1,z380,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z636,z5,z6])],[(0,[z69,z8,z1,z2,z3,z5,z16]),(0,[z8,z1,z2,z637,z3,z5,z6])],[(0,[z7,z8,z1,z2,z75,z3,z5]),(0,[z8,z174,z1,z2,z9,z5,z6]),(0,[z8,z51,z132,z1,z2,z5,z6])],[(0,[z7,z8,z1,z2,z3,z5,z274]),(0,[z182,z8,z1,z2,z3,z5,z6]),(0,[z8,z151,z1,z2,z3,z5,z16])],[(0,[z20,z8,z50,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z531,z6]),(0,[z7,z8,z1,z2,z620,z3,z5]),(0,[z8,z1,z2,z3,z5,z638,z6])],[(0,[z69,z20,z8,z1,z2,z3,z5]),(0,[z8,z639,z1,z2,z3,z5,z6]),(0,[z216,z8,z1,z2,z11,z3,z5]),(0,[z169,z8,z1,z2,z3,z60,z5]),(0,[z508,z8,z1,z2,z3,z5,z6]),(0,[z20,z8,z1,z2,z3,z79,z5]),(0,[z8,z51,z1,z2,z61,z5,z6]),(1,[z8,z1,z2,z3,z5,z310])],[(1,[z8,z114,z1,z2,z3,z5]),(0,[z204,z8,z90,z1,z2,z3,z5])],[(0,[z8,z90,z1,z92,z2,z3,z5]),(1,[z258,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z80,z79,z5,z6])],[(0,[z8,z1,z2,z3,z60,z4,z5]),(0,[z640,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z60,z5,z5])],[(0,[z8,z46,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z5,z641,z6]),(0,[z20,z8,z1,z2,z65,z3,z5]),(0,[z321,z8,z1,z2,z3,z61,z5]),(0,[z13,z8,z1,z2,z3,z5,z133])],[(0,[z7,z8,z1,z237,z2,z3,z5]),(0,[z8,z26,z1,z2,z11,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z642,z5,z6]),(0,[z8,z1,z2,z3,z306,z5,z6]),(1,[z375,z8,z1,z2,z3,z5]),(0,[z8,z1,z53,z3,z71,z5,z6]),(0,[z8,z1,z643,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z6,z644]),(0,[z8,z10,z1,z2,z3,z165,z5]),(0,[z8,z10,z1,z2,z3,z5,z83]),(0,[z8,z10,z1,z2,z3,z5,z36]),(1,[z128,z8,z1,z3,z5,z16])],[(0,[z8,z1,z2,z3,z645,z5,z6]),(0,[z8,z166,z1,z2,z3,z5,z6]),(0,[z391,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z179,z5,z6]),(0,[z8,z10,z1,z2,z3,z66,z5]),(0,[z646,z8,z1,z2,z3,z5,z6])],[(0,[z216,z8,z90,z1,z2,z3,z5]),(0,[z8,z1,z647,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z358])],[(0,[z12,z8,z1,z2,z3,z5,z6]),(0,[z13,z8,z117,z1,z2,z3,z5])],[(0,[z20,z8,z1,z2,z3,z5,z15]),(0,[z8,z64,z50,z1,z2,z3,z6]),(0,[z8,z1,z2,z3,z41,z79,z5]),(0,[z8,z49,z1,z2,z3,z60,z5])],[(0,[z8,z44,z2,z9,z3,z5,z6])],[(0,[z8,z90,z26,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z299])],[(1,[z8,z1,z2,z3,z199,z5]),(0,[z8,z1,z2,z3,z60,z60,z5])],[(0,[z13,z8,z46,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z3,z648,z5])],[(0,[z8,z10,z1,z143,z2,z3,z5]),(0,[z20,z8,z1,z2,z3,z5,z16])],[(0,[z184,z8,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z351,z6])],[(0,[z137,z147,z8,z1,z2,z3,z6]),(0,[z8,z1,z2,z3,z649,z5,z6]),(0,[z8,z139,z2,z3,z5,z140,z6]),(0,[z187,z8,z1,z2,z3,z5,z6]),(0,[z650,z8,z1,z2,z3,z5,z6]),(0,[z204,z13,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z651,z3,z5,z6]),(0,[z7,z8,z1,z2,z3,z59,z5]),(0,[z20,z8,z1,z2,z3,z179,z5]),(0,[z8,z1,z9,z3,z5,z83,z6]),(0,[z56,z8,z1,z2,z3,z5,z6]),(0,[z8,z543,z1,z2,z11,z3,z5])],[(0,[z8,z1,z2,z3,z652,z5,z6]),(0,[z20,z20,z8,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z9,z3,z5]),(0,[z653,z8,z1,z2,z3,z5,z6]),(0,[z8,z654,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z655,z3,z5,z6]),(0,[z8,z1,z2,z3,z656,z5,z6]),(0,[z8,z657,z1,z2,z3,z5,z6]),(0,[z415,z8,z1,z2,z3,z5,z6])],[(0,[z8,z1,z3,z526,z5,z119,z6]),(1,[z8,z1,z2,z3,z5,z15])]],
   [[(0,[z8,z1,z2,z3,z5,z307,z6]),(0,[z216,z8,z1,z3,z71,z5,z6]),(0,[z8,z139,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z133,z15])],[(0,[z8,z1,z2,z3,z658,z5,z6]),(0,[z8,z24,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z605,z5,z6])],[(0,[z216,z8,z1,z143,z3,z5,z6]),(0,[z422,z8,z1,z2,z3,z5,z6]),(1,[z8,z317,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z5,z17])],[(0,[z8,z1,z2,z350,z3,z5,z6]),(0,[z8,z1,z2,z3,z526,z5,z6]),(0,[z8,z1,z2,z3,z648,z5,z6]),(0,[z8,z496,z1,z2,z3,z5,z36])],[(0,[z20,z8,z1,z659,z2,z3,z5]),(0,[z8,z1,z2,z77,z3,z5,z15]),(1,[z8,z1,z2,z3,z5,z16])],[(0,[z207,z20,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z261,z3,z5,z6]),(0,[z8,z1,z2,z65,z3,z5,z15]),(0,[z660,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z133,z16])],[(0,[z8,z1,z2,z3,z5,z661,z6]),(0,[z8,z10,z1,z44,z2,z3,z5]),(0,[z8,z90,z1,z2,z80,z3,z5]),(0,[z8,z1,z662,z2,z3,z5,z6])],[(0,[z8,z2,z65,z3,z179,z5,z6]),(0,[z8,z1,z2,z3,z480,z5,z36]),(0,[z13,z8,z1,z2,z3,z138,z5])],[(1,[z20,z8,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z5,z260]),(0,[z8,z1,z92,z2,z3,z5,z36])],[(1,[z82,z1,z2,z105,z5,z6]),(0,[z8,z10,z1,z2,z3,z61,z5]),(0,[z8,z1,z2,z77,z3,z5,z16])],[(0,[z8,z1,z2,z663,z3,z5,z6]),(0,[z7,z113,z8,z1,z2,z3,z5]),(1,[z8,z64,z1,z3,z83,z6]),(0,[z13,z8,z1,z2,z11,z3,z5])],[(0,[z137,z8,z1,z2,z11,z3,z5]),(0,[z8,z1,z53,z2,z3,z71,z6]),(0,[z8,z1,z2,z11,z3,z60,z5])],[(0,[z8,z1,z2,z3,z664,z5,z6]),(0,[z20,z1,z2,z3,z5,z6,z72])],[(0,[z8,z1,z44,z2,z3,z5,z392]),(1,[z8,z1,z2,z3,z5,z359])],[(1,[z8,z298,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z665,z5,z6]),(0,[z82,z8,z1,z2,z11,z3,z5]),(0,[z137,z0,z1,z2,z3,z5,z6]),(0,[z8,z666,z1,z2,z3,z5,z6]),(0,[z8,z10,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z91])],[(0,[z667,z8,z1,z2,z3,z5,z6]),(0,[z8,z302,z1,z2,z3,z5,z140]),(0,[z8,z51,z90,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z5,z361])]],
   [[(0,[z8,z90,z1,z2,z3,z4,z5]),(0,[z8,z668,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z669,z6]),(0,[z8,z1,z2,z3,z5,z427,z6])],[(0,[z8,z117,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z670,z6]),(0,[z8,z1,z2,z3,z671,z5,z6]),(0,[z8,z1,z2,z3,z413,z5,z6]),(0,[z13,z8,z1,z2,z3,z656,z5])],[(0,[z13,z8,z388,z1,z2,z3,z5])],[(1,[z185,z8,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z325,z3,z5]),(0,[z13,z8,z90,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z219,z5]),(0,[z8,z1,z2,z3,z672,z5,z6])],[(0,[z137,z8,z90,z1,z2,z3,z5]),(0,[z13,z8,z139,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z224,z3,z5]),(0,[z8,z1,z2,z3,z71,z5,z299])],[(0,[z7,z8,z24,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z83,z6])],[(0,[z20,z8,z1,z2,z75,z3,z5]),(0,[z7,z8,z1,z568,z2,z3,z5]),(0,[z8,z1,z2,z218,z3,z5,z6]),(0,[z8,z673,z1,z2,z3,z5,z6])],[(0,[z7,z8,z1,z31,z2,z3,z5]),(0,[z20,z8,z1,z2,z3,z5,z274]),(0,[z8,z132,z90,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z5,z140]),(0,[z8,z1,z237,z2,z3,z5,z36]),(0,[z147,z8,z1,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z179,z5,z36]),(0,[z8,z1,z2,z674,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z279])],[(0,[z675,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z6,z344]),(0,[z8,z10,z1,z2,z105,z3,z5]),(0,[z62,z8,z1,z2,z3,z5,z6])],[(0,[z13,z35,z8,z1,z2,z3,z5]),(0,[z8,z676,z1,z2,z3,z5,z6]),(0,[z8,z1,z659,z2,z3,z5,z6]),(0,[z8,z24,z1,z9,z3,z5,z6]),(0,[z8,z1,z2,z677,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z333]),(0,[z8,z1,z2,z3,z5,z6,z129])],[(0,[z35,z8,z2,z9,z3,z5,z6]),(0,[z113,z8,z10,z1,z2,z3,z5]),(0,[z8,z678,z1,z2,z3,z5,z6]),(1,[z8,z49,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z60,z5])],[(0,[z679,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z143,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z5,z361,z6])],[(0,[z8,z1,z2,z3,z5,z559,z6])],[(0,[z7,z69,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z443,z5,z6]),(0,[z20,z8,z1,z237,z2,z3,z5])],[(0,[z8,z1,z680,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z359,z140]),(1,[z8,z303,z2,z3,z5,z6])]],
   [[(0,[z8,z1,z2,z11,z3,z71,z5]),(1,[z8,z1,z2,z3,z5,z23]),(0,[z681,z8,z1,z2,z3,z5,z6])],[(0,[z35,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z143,z2,z3,z5,z16]),(0,[z8,z1,z2,z11,z3,z5,z72]),(0,[z682,z8,z1,z2,z3,z5,z6]),(0,[z375,z8,z10,z1,z2,z3,z5])],[(0,[z69,z8,z2,z9,z3,z5,z6]),(1,[z8,z1,z2,z620,z3,z5]),(0,[z8,z1,z2,z3,z66,z5,z116])],[(0,[z8,z1,z2,z3,z5,z683,z6])],[(0,[z8,z1,z2,z3,z5,z341,z6]),(0,[z7,z8,z1,z2,z3,z5,z163]),(0,[z8,z1,z44,z2,z3,z60,z5]),(0,[z8,z292,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z480,z5,z6])],[(0,[z8,z114,z1,z31,z2,z3,z5]),(0,[z8,z355,z1,z2,z3,z5,z119]),(0,[z367,z7,z8,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z5,z17]),(0,[z8,z1,z92,z2,z3,z5,z6])],[(0,[z8,z139,z1,z2,z3,z5,z36]),(0,[z8,z684,z1,z2,z3,z5,z6]),(0,[z8,z64,z1,z2,z3,z60,z5])],[(0,[z82,z8,z1,z2,z79,z5,z6])],[(0,[z8,z685,z1,z2,z3,z5,z6])],[(1,[z8,z1,z2,z3,z5,z431]),(0,[z8,z50,z1,z2,z3,z60,z5])],[(0,[z69,z35,z1,z2,z3,z5,z6]),(1,[z8,z1,z2,z3,z5,z146]),(0,[z8,z1,z2,z11,z3,z5,z140]),(0,[z8,z1,z2,z3,z5,z36,z485]),(0,[z147,z8,z1,z2,z3,z79,z6]),(0,[z8,z686,z1,z2,z3,z5,z6])],[(0,[z8,z1,z31,z2,z3,z5,z6]),(0,[z137,z8,z1,z2,z3,z5,z341]),(0,[z7,z1,z2,z3,z5,z163,z6]),(0,[z481,z8,z1,z2,z3,z5,z6])],[(0,[z20,z8,z1,z2,z3,z59,z5]),(0,[z8,z24,z50,z2,z3,z5,z6])],[(0,[z8,z687,z1,z2,z3,z5,z6])],[(0,[z13,z82,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z119,z15])],[(0,[z8,z10,z46,z1,z2,z3,z5]),(1,[z8,z1,z2,z3,z605,z5]),(0,[z8,z1,z2,z3,z66,z5,z36]),(0,[z8,z1,z2,z3,z688,z5,z6])]],
   [[(0,[z494,z7,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z689,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z15,z159])],[(0,[z690,z8,z1,z2,z3,z5,z6]),(0,[z8,z1,z691,z2,z3,z5,z6]),(0,[z8,z1,z2,z11,z3,z5,z119]),(0,[z8,z692,z1,z2,z3,z5,z6]),(0,[z7,z8,z14,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z693]),(0,[z694,z8,z1,z2,z3,z5,z6])],[(0,[z391,z169,z8,z1,z2,z3,z5]),(0,[z82,z8,z1,z2,z3,z5,z344]),(0,[z8,z1,z2,z3,z289,z5,z16])],[(0,[z8,z1,z2,z3,z5,z119,z16]),(0,[z7,z8,z273,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z3,z5,z83]),(0,[z7,z8,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z36,z274])],[(0,[z7,z8,z1,z2,z3,z66,z5]),(0,[z8,z1,z499,z2,z3,z5,z6]),(0,[z8,z1,z237,z2,z3,z5,z6]),(0,[z8,z347,z1,z2,z3,z5,z6])],[(0,[z8,z46,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z695,z3,z5,z6]),(0,[z8,z14,z1,z2,z3,z5,z358]),(0,[z8,z1,z2,z3,z696,z5,z6]),(0,[z8,z1,z2,z3,z5,z697,z6]),(0,[z8,z1,z2,z3,z5,z5,z15])],[(0,[z8,z14,z10,z1,z2,z3,z5]),(0,[z128,z8,z1,z2,z3,z60,z5]),(0,[z13,z8,z1,z2,z3,z3,z5])],[(0,[z8,z1,z2,z3,z698,z5,z6]),(0,[z128,z7,z8,z1,z2,z3,z5]),(1,[z8,z161,z1,z2,z3,z5])],[(0,[z171,z1,z2,z9,z3,z5,z6]),(0,[z8,z1,z2,z261,z9,z3,z5]),(0,[z8,z1,z2,z3,z5,z699,z6]),(1,[z8,z1,z2,z3,z5,z63])],[(0,[z700,z8,z1,z2,z3,z5,z6]),(0,[z8,z288,z1,z2,z3,z5,z6]),(0,[z8,z1,z3,z71,z5,z83,z6]),(0,[z13,z8,z1,z92,z2,z3,z5])],[(0,[z701,z8,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z2,z3,z5,z140])],[(0,[z8,z1,z2,z3,z702,z5,z6]),(0,[z8,z1,z2,z3,z5,z703,z6]),(0,[z8,z1,z2,z3,z5,z83,z36]),(0,[z8,z1,z2,z704,z3,z5,z6])],[(0,[z7,z8,z1,z143,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z6,z392]),(0,[z8,z10,z2,z3,z5,z6,z274])],[(1,[z8,z1,z2,z3,z5,z514]),(0,[z8,z10,z1,z2,z3,z138,z5])],[(0,[z8,z1,z2,z332,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z314,z6]),(0,[z8,z1,z2,z3,z60,z5,z91])],[(1,[z8,z118,z1,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z705,z6]),(0,[z8,z1,z2,z11,z3,z5,z123]),(0,[z8,z1,z2,z3,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z8,z1,z269,z3,z5]),(0,[z7,z681,z1,z2,z3,z5]),(0,[z8,z707,z1,z2,z3,z6]),(0,[z708,z8,z2,z3,z5,z6])],[(0,[z69,z10,z46,z2,z3,z5]),(0,[z8,z1,z3,z144,z526,z5]),(0,[z8,z1,z3,z709,z5,z6]),(0,[z8,z496,z1,z2,z3,z5]),(0,[z8,z1,z2,z710,z3,z5])],[(0,[z8,z89,z1,z3,z5,z6]),(0,[z169,z8,z303,z3,z5,z6]),(0,[z711,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z73,z79,z5]),(0,[z8,z1,z2,z712,z3,z5]),(0,[z8,z1,z2,z3,z5,z713])],[(0,[z8,z1,z2,z3,z5,z714]),(0,[z8,z486,z1,z2,z3,z5]),(0,[z8,z10,z1,z237,z77,z5]),(1,[z8,z1,z715,z5,z6]),(0,[z8,z1,z2,z3,z5,z716]),(0,[z8,z1,z2,z3,z717,z5])],[(0,[z8,z718,z1,z2,z3,z5]),(0,[z8,z1,z719,z2,z3,z5]),(0,[z8,z1,z2,z720,z3,z5])],[(0,[z8,z1,z721,z2,z3,z5])],[(0,[z8,z1,z77,z715,z5,z6]),(0,[z8,z1,z2,z3,z5,z722]),(0,[z8,z1,z2,z3,z5,z723])],[(0,[z8,z1,z2,z724,z3,z5]),(0,[z391,z1,z2,z3,z5,z222])],[(0,[z169,z1,z143,z3,z5,z6]),(0,[z8,z1,z45,z77,z3,z5])],[(0,[z8,z25,z1,z53,z3,z6]),(0,[z725,z8,z1,z2,z3,z5]),(0,[z726,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z112]),(0,[z8,z1,z2,z3,z727,z5]),(0,[z8,z70,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z5,z728]),(0,[z324,z8,z1,z2,z535,z5]),(0,[z8,z1,z2,z729,z3,z5]),(0,[z8,z52,z2,z3,z5,z36]),(0,[z8,z730,z220,z2,z3,z5])],[],[(0,[z8,z731,z1,z2,z3,z5]),(0,[z8,z732,z1,z2,z3,z5])],[(0,[z8,z90,z161,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z733]),(1,[z8,z1,z2,z3,z734])],[(0,[z8,z1,z2,z3,z735,z6]),(0,[z8,z1,z2,z3,z5,z736])],[(0,[z8,z1,z2,z737,z3,z5]),(0,[z8,z1,z2,z3,z5,z738]),(0,[z8,z242,z2,z3,z60,z5]),(0,[z8,z739,z1,z2,z3,z5]),(0,[z8,z40,z1,z2,z3,z5]),(0,[z8,z1,z2,z740,z3,z5])],[(0,[z8,z1,z2,z3,z5,z741]),(0,[z8,z1,z87,z3,z5,z431]),(0,[z8,z1,z2,z3,z5,z742])],[(0,[z8,z1,z2,z3,z5,z743]),(0,[z8,z355,z1,z2,z5,z93]),(0,[z8,z1,z3,z5,z744,z6]),(0,[z8,z24,z235,z2,z3,z5]),(0,[z8,z132,z2,z605,z179,z5]),(0,[z8,z1,z510,z3,z5,z16]),(0,[z745,z8,z1,z2,z3,z5]),(0,[z13,z746,z1,z2,z3,z5])],[(0,[z8,z104,z2,z11,z3,z5]),(0,[z205,z8,z1,z350,z3,z5]),(0,[z8,z1,z2,z747,z3,z5]),(0,[z8,z64,z90,z1,z3,z83]),(0,[z8,z1,z748,z3,z5,z15])],[(0,[z8,z10,z220,z2,z3,z5]),(0,[z8,z457,z1,z417,z3,z5]),(0,[z8,z1,z2,z3,z5,z749])],[(0,[z8,z750,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z751]),(0,[z8,z2,z3,z66,z752,z6]),(1,[z8,z1,z2,z753,z6])],[(1,[z1,z2,z754,z5,z6]),(0,[z8,z1,z2,z3,z5,z755]),(0,[z20,z8,z345,z2,z3,z5])],[(0,[z8,z25,z1,z2,z3,z756]),(0,[z8,z1,z2,z3,z600,z159])],[(0,[z169,z242,z143,z3,z5,z6]),(0,[z8,z1,z3,z5,z757,z6]),(0,[z8,z1,z2,z3,z5,z758]),(0,[z8,z1,z2,z759,z5,z6])],[(0,[z8,z760,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z6,z761]),(0,[z8,z762,z1,z2,z3,z5]),(0,[z8,z763,z2,z3,z5,z36])],[(0,[z0,z1,z2,z3,z60,z4])],[(0,[z8,z764,z1,z2,z5,z6]),(0,[z8,z174,z14,z9,z5,z6]),(0,[z8,z174,z2,z179,z5,z6]),(0,[z8,z1,z2,z80,z60,z79])],[(0,[z8,z765,z1,z2,z3,z5]),(0,[z766,z8,z1,z2,z3,z5]),(0,[z171,z90,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z767]),(0,[z8,z1,z2,z3,z768,z5]),(0,[z7,z8,z1,z3,z526,z5]),(0,[z8,z1,z2,z3,z138,z531]),(0,[z171,z1,z2,z308,z5,z6]),(0,[z8,z151,z1,z2,z3,z60])],[(0,[z8,z1,z350,z3,z5,z6]),(0,[z8,z1,z2,z325,z5,z123]),(0,[z8,z1,z2,z3,z769,z5]),(0,[z147,z8,z1,z2,z60,z133])],[(0,[z8,z1,z2,z3,z5,z770])]],
   [[(0,[z8,z1,z2,z3,z5,z170]),(0,[z771,z8,z1,z2,z3,z5]),(0,[z398,z1,z2,z11,z3,z5])],[(0,[z8,z139,z1,z2,z3,z309]),(0,[z8,z1,z2,z3,z5,z772])],[(0,[z13,z8,z1,z2,z5,z123])],[(0,[z205,z8,z1,z2,z3,z5]),(0,[z82,z1,z2,z105,z5,z15]),(0,[z8,z773,z2,z3,z5,z6]),(0,[z8,z25,z1,z87,z3,z6]),(0,[z8,z1,z2,z3,z774,z5]),(0,[z8,z1,z2,z3,z775,z5])],[(0,[z8,z1,z2,z3,z5,z226]),(0,[z776,z8,z1,z2,z3,z5]),(0,[z8,z90,z305,z2,z3,z5])],[(0,[z8,z90,z242,z2,z3,z5]),(0,[z8,z777,z2,z3,z5,z6]),(0,[z8,z1,z2,z332,z5,z15]),(0,[z8,z1,z778,z2,z3,z5])],[],[(0,[z8,z104,z90,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z309]),(0,[z8,z1,z2,z3,z5,z779]),(0,[z8,z1,z2,z3,z138,z30])],[(0,[z8,z1,z2,z3,z5,z780]),(0,[z8,z89,z1,z3,z5,z36]),(0,[z147,z8,z1,z2,z753,z6])],[(0,[z8,z1,z2,z3,z5,z781]),(0,[z8,z1,z2,z3,z5,z121]),(0,[z8,z1,z2,z3,z5,z782])],[(0,[z8,z1,z549,z3,z5,z36]),(0,[z783,z8,z1,z2,z3,z5]),(0,[z8,z1,z575,z3,z5,z36]),(0,[z398,z1,z2,z5,z133,z6])],[(0,[z8,z89,z104,z3,z5,z6])],[(0,[z8,z1,z2,z784,z5,z6]),(0,[z8,z785,z1,z2,z3,z6]),(0,[z8,z10,z1,z2,z3,z351]),(0,[z1,z2,z443,z5,z119,z6]),(0,[z8,z1,z2,z3,z5,z786]),(0,[z8,z1,z2,z787,z5,z6]),(0,[z8,z235,z1,z2,z3,z5]),(0,[z8,z256,z2,z3,z5,z427])],[(0,[z20,z8,z1,z47,z3,z5]),(0,[z285,z8,z1,z2,z133,z6]),(0,[z8,z14,z9,z3,z60,z5])],[(0,[z529,z1,z2,z105,z3,z5]),(0,[z8,z1,z2,z3,z5,z407]),(0,[z8,z10,z2,z3,z5,z595])],[(0,[z147,z8,z1,z2,z443,z6]),(0,[z8,z1,z3,z88,z5,z16])],[(0,[z8,z788,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z789]),(0,[z8,z139,z2,z3,z140,z36]),(0,[z8,z1,z2,z3,z5,z790]),(0,[z8,z1,z2,z80,z79,z6])],[(0,[z113,z90,z1,z2,z59,z5]),(0,[z8,z26,z2,z65,z5,z314]),(0,[z8,z1,z3,z60,z709,z5])],[(0,[z8,z1,z2,z3,z791,z5]),(0,[z7,z285,z8,z1,z2,z3]),(0,[z8,z1,z2,z3,z792,z5])],[(0,[z8,z1,z2,z3,z119,z30]),(0,[z8,z793,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z794])],[(0,[z8,z1,z2,z3,z795,z5]),(0,[z20,z573,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z796,z5]),(0,[z8,z1,z2,z797,z3,z5]),(0,[z8,z1,z250,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z798]),(0,[z8,z799,z1,z2,z3,z5])],[(0,[z8,z1,z2,z800,z3,z5]),(0,[z8,z1,z2,z3,z5,z801]),(0,[z8,z1,z2,z5,z802,z6])],[(0,[z8,z1,z2,z803,z3,z5]),(0,[z8,z25,z1,z2,z261,z3]),(0,[z8,z1,z2,z3,z60,z203])],[(1,[z1,z804,z3,z5,z6]),(0,[z216,z1,z75,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z805]),(0,[z8,z317,z2,z3,z5,z91])],[(0,[z8,z1,z2,z3,z5,z806]),(0,[z169,z1,z143,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z314]),(0,[z8,z51,z1,z2,z364,z5]),(0,[z8,z1,z2,z753,z133,z6]),(0,[z141,z8,z807,z2,z3,z5])],[(0,[z8,z808,z1,z2,z3,z5]),(0,[z230,z46,z1,z2,z3,z5])],[(0,[z7,z258,z1,z2,z3,z5]),(0,[z8,z809,z1,z2,z3,z5])],[(0,[z8,z1,z2,z810,z5,z6]),(0,[z324,z8,z1,z2,z3,z811]),(0,[z8,z812,z1,z2,z3,z5])],[(0,[z8,z1,z813,z2,z3,z5]),(0,[z8,z1,z2,z814,z3,z5]),(0,[z8,z1,z2,z11,z443,z5]),(0,[z8,z815,z1,z2,z3,z5])],[(0,[z8,z26,z2,z363,z5,z6]),(0,[z8,z1,z2,z3,z816,z5]),(0,[z8,z26,z161,z2,z3,z5]),(0,[z817,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z818,z5])]],
   [[(0,[z35,z8,z47,z3,z5,z6]),(0,[z8,z2,z3,z5,z819,z6]),(0,[z8,z118,z90,z1,z3,z5]),(0,[z8,z820,z1,z3,z5,z6]),(0,[z8,z256,z1,z2,z3,z5]),(0,[z8,z1,z2,z821,z3,z5]),(0,[z8,z1,z2,z3,z822,z5])],[(0,[z8,z1,z269,z3,z5,z112]),(0,[z8,z1,z2,z823,z3,z5]),(0,[z8,z1,z2,z3,z5,z824]),(0,[z13,z8,z1,z510,z3,z5])],[(0,[z8,z1,z2,z3,z5,z825]),(0,[z8,z1,z2,z826,z3,z5]),(0,[z8,z457,z1,z2,z3,z5]),(0,[z827,z8,z1,z2,z3,z5])],[(0,[z69,z8,z174,z2,z5,z6]),(0,[z828,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z829])],[(0,[z8,z1,z2,z73,z59,z5]),(0,[z285,z8,z90,z1,z2,z3]),(0,[z13,z8,z70,z2,z3,z5]),(0,[z8,z90,z2,z3,z436,z5]),(0,[z13,z0,z1,z2,z3,z4]),(0,[z7,z481,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z830])],[(0,[z831,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z832])],[(0,[z8,z1,z2,z3,z5,z833]),(0,[z8,z1,z2,z105,z73,z5]),(0,[z8,z1,z48,z3,z5,z36]),(0,[z8,z1,z2,z11,z487,z5]),(0,[z8,z220,z2,z3,z60,z5]),(0,[z8,z1,z2,z338,z79,z5])],[(0,[z8,z1,z2,z3,z5,z834]),(0,[z8,z835,z2,z80,z3,z5]),(0,[z8,z543,z1,z3,z88,z5]),(0,[z8,z836,z1,z2,z3,z5]),(0,[z8,z202,z1,z3,z199,z5])],[(0,[z505,z8,z9,z3,z5,z6]),(0,[z8,z181,z9,z3,z5,z6]),(0,[z8,z837,z2,z3,z5,z6]),(0,[z8,z90,z25,z1,z2,z3]),(0,[z258,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z838,z3,z6]),(0,[z515,z46,z1,z2,z3,z5]),(0,[z324,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z839])],[(0,[z840,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z841,z5]),(0,[z205,z8,z104,z2,z3,z5]),(0,[z842,z8,z1,z2,z3,z5]),(0,[z8,z843,z1,z2,z3,z5]),(0,[z56,z746,z1,z2,z3,z5])],[(0,[z8,z2,z3,z436,z5,z844]),(0,[z8,z763,z2,z3,z5,z159])],[(0,[z8,z1,z510,z3,z5,z845]),(0,[z846,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z847,z3,z5])],[(0,[z8,z1,z2,z3,z5,z848]),(0,[z20,z8,z52,z2,z3,z5]),(0,[z182,z8,z1,z2,z3,z5]),(0,[z849,z8,z1,z2,z3,z5])],[(0,[z850,z8,z1,z2,z3,z5]),(0,[z8,z1,z350,z11,z3,z5]),(0,[z851,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z852]),(0,[z8,z347,z2,z3,z283,z5])],[(0,[z8,z1,z2,z853,z5,z6]),(0,[z854,z8,z1,z2,z3,z5]),(0,[z8,z25,z2,z3,z140,z6]),(0,[z8,z256,z24,z44,z3,z5]),(0,[z8,z1,z2,z3,z5,z855])],[(0,[z8,z1,z2,z856,z5,z6]),(0,[z35,z230,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z857]),(0,[z8,z1,z47,z3,z5,z858]),(0,[z8,z1,z2,z3,z5,z859])],[(0,[z8,z457,z24,z44,z3,z5]),(0,[z8,z50,z2,z3,z66,z36]),(0,[z8,z1,z2,z3,z5,z860])],[(0,[z69,z861,z2,z3,z5,z6]),(0,[z8,z10,z1,z269,z3,z5]),(0,[z251,z185,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z862]),(0,[z8,z863,z1,z2,z3,z5]),(0,[z864,z8,z1,z2,z3,z5]),(0,[z8,z202,z1,z3,z5,z16])],[(0,[z8,z1,z2,z3,z5,z865]),(0,[z8,z866,z1,z2,z3,z5]),(0,[z8,z1,z92,z3,z5,z36]),(0,[z13,z8,z867,z2,z3,z5])],[(0,[z8,z868,z1,z2,z3,z5]),(0,[z8,z24,z317,z2,z3,z5]),(0,[z8,z2,z3,z5,z869,z6]),(0,[z8,z51,z1,z61,z5,z194]),(0,[z8,z1,z2,z3,z734,z5])],[(0,[z285,z82,z8,z1,z2,z6]),(0,[z7,z8,z26,z2,z65,z5])],[(0,[z8,z1,z2,z3,z351,z15]),(0,[z13,z8,z1,z2,z332,z5]),(0,[z8,z870,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z871]),(0,[z8,z1,z2,z3,z872,z5]),(0,[z481,z1,z2,z3,z5,z72])],[(0,[z8,z1,z2,z3,z5,z873]),(0,[z147,z555,z8,z1,z2,z6]),(0,[z8,z1,z2,z3,z5,z874])],[(0,[z8,z875,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z876]),(0,[z8,z1,z2,z3,z5,z877]),(0,[z878,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z879])],[(0,[z8,z1,z2,z3,z5,z880]),(0,[z8,z1,z2,z3,z5,z881]),(0,[z8,z882,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z756])],[(0,[z367,z113,z1,z2,z59,z5]),(0,[z8,z1,z2,z11,z346,z5])],[(0,[z8,z1,z883,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z884]),(0,[z8,z1,z2,z3,z5,z194]),(0,[z8,z1,z366,z228,z3,z5])],[(0,[z8,z1,z2,z3,z5,z885]),(0,[z8,z1,z2,z3,z886,z5]),(0,[z8,z217,z1,z2,z374,z3]),(0,[z8,z496,z2,z3,z66,z5]),(1,[z8,z1,z3,z887,z6])]],
   [[(0,[z8,z888,z2,z3,z5,z6])],[(0,[z8,z1,z3,z526,z5,z6]),(0,[z8,z889,z1,z2,z3,z5]),(0,[z113,z1,z2,z59,z60,z5]),(0,[z8,z1,z2,z890,z3,z5]),(0,[z8,z457,z496,z2,z3,z5])],[(0,[z8,z24,z244,z3,z5,z6]),(0,[z8,z26,z2,z65,z5,z539]),(0,[z8,z891,z2,z3,z5,z6]),(0,[z258,z1,z2,z3,z5,z279])],[(0,[z8,z1,z2,z3,z892,z5]),(0,[z8,z1,z2,z364,z3,z5])],[(0,[z8,z1,z2,z3,z5,z893]),(0,[z8,z1,z2,z3,z5,z894])],[(0,[z8,z895,z1,z2,z3,z5]),(0,[z8,z896,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z897])],[(0,[z8,z1,z898,z2,z3,z5]),(0,[z285,z8,z2,z336,z3,z6])],[],[(0,[z899,z8,z1,z2,z443,z5]),(0,[z25,z1,z2,z339,z3,z6]),(0,[z8,z1,z2,z3,z900,z5]),(0,[z8,z901,z1,z2,z3,z5]),(0,[z13,z8,z807,z2,z3,z5])],[(0,[z8,z902,z1,z2,z3,z6]),(0,[z8,z1,z903,z2,z3,z5]),(0,[z8,z50,z53,z9,z3,z6])],[(0,[z422,z8,z1,z2,z3,z5]),(0,[z0,z481,z1,z2,z3,z5]),(0,[z8,z14,z261,z9,z3,z5]),(0,[z8,z1,z2,z3,z5,z539]),(0,[z8,z297,z1,z3,z5,z16])],[(0,[z8,z1,z904,z2,z3,z5]),(0,[z905,z8,z1,z2,z3,z5]),(0,[z398,z90,z1,z2,z3,z5]),(0,[z8,z64,z1,z3,z83,z16]),(0,[z8,z906,z1,z2,z3,z5]),(0,[z8,z1,z2,z79,z753,z6])],[(0,[z8,z64,z220,z3,z83,z6]),(0,[z907,z1,z2,z3,z5,z36])],[],[(0,[z35,z8,z273,z2,z3,z5]),(0,[z8,z457,z1,z94,z3,z5]),(0,[z8,z1,z2,z3,z5,z908]),(0,[z8,z909,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z78]),(0,[z8,z1,z2,z634,z11,z5])],[(0,[z8,z1,z2,z3,z5,z910]),(0,[z216,z8,z303,z3,z5,z6]),(0,[z8,z2,z911,z3,z5,z6]),(0,[z912,z8,z1,z2,z3,z5])],[(0,[z8,z10,z1,z3,z526,z5]),(0,[z8,z1,z87,z3,z5,z6]),(0,[z8,z1,z2,z913,z3,z5]),(0,[z141,z8,z1,z2,z80,z79]),(0,[z62,z8,z1,z2,z3,z30])],[(0,[z8,z1,z2,z3,z914,z5]),(0,[z915,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z916,z3,z5]),(0,[z8,z1,z2,z3,z5,z917])],[(0,[z918,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z919]),(0,[z920,z8,z1,z2,z3,z5]),(0,[z8,z40,z1,z2,z228,z5]),(0,[z8,z1,z2,z921,z3,z5]),(0,[z8,z1,z2,z80,z3,z30])],[(0,[z8,z1,z2,z3,z922,z5])],[(0,[z13,z69,z46,z2,z3,z5]),(0,[z8,z923,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z309]),(0,[z8,z1,z2,z3,z924,z5])],[(0,[z8,z925,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z926]),(0,[z12,z160,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z927]),(0,[z928,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z121])],[(0,[z8,z1,z2,z3,z5,z929]),(0,[z8,z1,z92,z224,z3,z5])],[(0,[z930,z8,z1,z2,z3,z5]),(0,[z20,z8,z1,z2,z308,z5])],[(0,[z8,z1,z510,z3,z5,z36])],[(0,[z8,z1,z931,z2,z3,z5]),(0,[z0,z398,z1,z2,z3,z6]),(0,[z1,z2,z3,z5,z932,z6]),(0,[z8,z2,z3,z5,z91,z869])],[(0,[z35,z515,z1,z2,z3,z5]),(0,[z160,z1,z143,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z307]),(0,[z8,z1,z2,z933,z332,z5]),(0,[z8,z1,z2,z3,z934,z5]),(0,[z935,z8,z1,z2,z3,z5]),(0,[z936,z8,z1,z2,z3,z5]),(0,[z937,z8,z1,z2,z60,z5])],[(0,[z8,z1,z2,z11,z522,z5]),(0,[z285,z8,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z932]),(0,[z8,z1,z2,z938,z3,z5]),(0,[z8,z1,z3,z5,z939,z36]),(0,[z8,z1,z3,z5,z356,z16])],[(0,[z8,z1,z2,z940,z3,z5]),(0,[z8,z941,z1,z2,z3,z5]),(0,[z8,z118,z1,z3,z144,z5]),(0,[z20,z1,z2,z3,z5,z280]),(0,[z8,z1,z2,z308,z60,z5])]],
   [[(0,[z8,z1,z2,z443,z5,z16])],[(0,[z8,z1,z2,z3,z5,z858]),(0,[z8,z1,z2,z3,z5,z942]),(0,[z415,z82,z8,z1,z2,z5]),(0,[z8,z1,z2,z3,z5,z943]),(0,[z8,z303,z2,z3,z5,z16])],[(0,[z8,z944,z1,z2,z3,z5]),(0,[z124,z8,z1,z2,z5,z16]),(0,[z945,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z535,z3,z5]),(0,[z946,z8,z1,z2,z3,z5]),(0,[z8,z947,z1,z2,z3,z5])],[(0,[z8,z948,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z949,z5]),(0,[z8,z1,z2,z364,z5,z18])],[(0,[z214,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z950,z5]),(0,[z8,z132,z2,z179,z5,z6]),(0,[z8,z1,z2,z951,z3,z5]),(0,[z182,z8,z305,z2,z3,z5])],[],[(0,[z184,z8,z1,z2,z796,z5]),(0,[z8,z2,z3,z66,z377,z6]),(0,[z8,z1,z952,z3,z5,z6]),(0,[z7,z8,z1,z2,z5,z93]),(0,[z8,z953,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z954])],[(0,[z8,z1,z2,z3,z955,z6]),(0,[z13,z8,z1,z2,z73,z5]),(0,[z8,z51,z303,z61,z5,z6])],[(0,[z69,z46,z2,z3,z5,z15]),(0,[z8,z956,z1,z2,z3,z5]),(0,[z8,z1,z45,z3,z5,z36])],[(0,[z8,z161,z2,z3,z5,z140]),(0,[z8,z235,z2,z3,z66,z5]),(0,[z8,z1,z2,z3,z5,z957])],[(0,[z8,z1,z2,z3,z5,z958])],[(0,[z8,z959,z1,z2,z3,z5]),(0,[z8,z104,z2,z3,z365,z5]),(0,[z8,z1,z2,z3,z5,z960]),(0,[z8,z1,z2,z3,z260,z15])],[],[(0,[z8,z1,z2,z3,z5,z961]),(0,[z8,z1,z2,z3,z5,z962]),(0,[z8,z963,z1,z2,z3,z5])],[(0,[z8,z104,z350,z3,z5,z6]),(0,[z964,z1,z2,z3,z5,z6]),(0,[z8,z317,z2,z65,z3,z5]),(0,[z8,z1,z2,z3,z168,z5])],[(0,[z8,z10,z1,z965,z3,z5]),(0,[z8,z966,z2,z3,z5,z6])],[(0,[z169,z8,z1,z3,z5,z63]),(0,[z324,z8,z1,z2,z437,z5]),(0,[z13,z1,z2,z339,z3,z5]),(0,[z8,z1,z2,z3,z5,z967]),(0,[z321,z8,z51,z1,z61,z5])],[(0,[z137,z20,z1,z2,z3,z119]),(0,[z8,z1,z2,z3,z968,z5]),(0,[z8,z1,z2,z969,z3,z5]),(0,[z8,z970,z2,z3,z5,z6])],[(0,[z69,z8,z25,z2,z3,z6]),(0,[z971,z8,z1,z2,z3,z5])],[],[(0,[z137,z2,z3,z436,z119,z6]),(0,[z137,z398,z1,z2,z3,z6]),(0,[z8,z1,z2,z3,z277,z15]),(0,[z708,z398,z2,z3,z5,z6]),(0,[z972,z8,z1,z2,z3,z5])],[(0,[z8,z973,z1,z2,z3,z5]),(0,[z8,z974,z1,z2,z3,z5]),(0,[z8,z49,z2,z3,z201,z5])],[(0,[z8,z1,z2,z3,z975,z5]),(0,[z8,z1,z87,z3,z5,z36]),(0,[z8,z10,z1,z976,z3,z5]),(0,[z8,z1,z715,z61,z5,z6]),(0,[z8,z896,z2,z11,z3,z5])],[],[(0,[z8,z1,z2,z3,z5,z977]),(0,[z978,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z979])],[(0,[z8,z1,z2,z3,z5,z980]),(0,[z8,z981,z2,z3,z5,z6]),(0,[z8,z26,z2,z65,z5,z15]),(0,[z8,z1,z2,z3,z656,z15]),(0,[z8,z982,z2,z3,z60,z5])],[(0,[z8,z24,z378,z3,z5,z6]),(0,[z8,z51,z1,z11,z61,z5])],[(0,[z8,z1,z2,z3,z983,z6])],[(0,[z230,z8,z1,z2,z3,z5]),(0,[z8,z1,z748,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z984]),(0,[z8,z1,z2,z3,z5,z985])],[(0,[z8,z174,z25,z1,z2,z6]),(0,[z8,z1,z2,z3,z986,z5])],[(0,[z8,z1,z2,z3,z987,z5]),(0,[z216,z90,z1,z75,z3,z5]),(0,[z20,z8,z1,z2,z988,z5])]],
   [[(0,[z989,z8,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z3,z30]),(0,[z13,z8,z1,z2,z80,z79]),(0,[z8,z1,z2,z5,z990,z15])],[(0,[z8,z118,z1,z3,z5,z16]),(0,[z991,z8,z1,z2,z3,z5]),(0,[z7,z230,z1,z2,z3,z5]),(0,[z1,z2,z992,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z993])],[(0,[z994,z8,z1,z2,z3,z5]),(0,[z35,z31,z2,z11,z3,z5]),(0,[z995,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z15]),(0,[z205,z113,z1,z2,z59,z5]),(0,[z996,z8,z1,z350,z3,z5]),(0,[z8,z1,z2,z3,z997,z5]),(0,[z8,z1,z2,z998,z3,z5])],[(0,[z999,z8,z1,z2,z3,z5]),(0,[z8,z89,z1,z3,z5,z743]),(0,[z285,z8,z1,z2,z3,z36]),(0,[z0,z8,z1,z2,z3,z407]),(0,[z8,z1,z2,z1000,z3,z5]),(0,[z8,z1,z237,z2,z620,z5]),(0,[z8,z256,z1,z224,z3,z5]),(0,[z8,z1001,z1,z2,z3,z5])],[(0,[z1002,z8,z1,z2,z3,z5]),(0,[z8,z101,z10,z2,z3,z5]),(0,[z8,z1003,z1,z2,z3,z5])],[(0,[z8,z1004,z1,z2,z3,z5]),(0,[z529,z8,z1,z2,z3,z5]),(0,[z8,z25,z1,z2,z3,z16]),(0,[z8,z1,z3,z5,z412,z16])],[(0,[z285,z8,z104,z2,z3,z6]),(0,[z285,z8,z1,z2,z3,z365]),(0,[z8,z25,z220,z2,z3,z6]),(0,[z8,z1,z53,z94,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1005]),(0,[z124,z8,z118,z1,z5,z6]),(0,[z8,z1,z2,z3,z5,z1006]),(0,[z8,z1,z2,z1007,z5,z36]),(0,[z415,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1008,z3,z5]),(0,[z13,z8,z1,z2,z374,z3]),(0,[z8,z1,z2,z3,z5,z1009]),(0,[z8,z1,z2,z3,z5,z1010])],[(0,[z8,z10,z2,z3,z5,z274]),(0,[z8,z1011,z2,z3,z5,z6]),(0,[z1012,z8,z1,z2,z3,z5])],[(0,[z8,z10,z26,z2,z65,z5]),(0,[z8,z1,z2,z65,z364,z5]),(0,[z8,z1,z2,z3,z1013,z5])],[(0,[z515,z8,z1,z2,z3,z5]),(0,[z8,z1014,z1,z2,z3,z5]),(0,[z8,z220,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z60,z706])],[(0,[z82,z1,z2,z105,z5,z6]),(0,[z8,z89,z1,z3,z365,z5]),(0,[z8,z1015,z1,z2,z3,z5]),(0,[z8,z70,z2,z3,z5,z15]),(0,[z8,z1,z2,z5,z93,z15]),(0,[z8,z90,z14,z9,z3,z5]),(0,[z1016,z8,z1,z2,z3,z5])],[(0,[z8,z1,z47,z3,z5,z534]),(0,[z1017,z8,z1,z2,z3,z5]),(0,[z8,z496,z2,z9,z3,z5]),(0,[z8,z1,z2,z3,z5,z1018])],[(0,[z216,z481,z1,z2,z3,z5]),(0,[z8,z1,z2,z332,z5,z6]),(0,[z8,z1,z2,z3,z5,z1019]),(0,[z8,z1020,z2,z3,z5,z6])],[(0,[z8,z1021,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z531,z133]),(0,[z8,z1022,z1,z2,z3,z5]),(0,[z8,z486,z2,z9,z3,z5]),(0,[z8,z1,z1023,z3,z5,z6])],[(0,[z8,z1,z2,z3,z1024,z5]),(0,[z8,z1,z2,z3,z5,z359])],[(0,[z8,z1,z2,z3,z1025,z5]),(0,[z1026,z1,z2,z3,z5,z6])],[(0,[z8,z242,z2,z3,z5,z15]),(0,[z996,z8,z1,z2,z3,z5]),(0,[z8,z2,z3,z5,z1027,z6]),(0,[z8,z1,z611,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z361])],[(0,[z169,z90,z1,z143,z3,z5]),(0,[z8,z1,z2,z988,z5,z6]),(0,[z8,z1028,z1,z2,z5,z6]),(0,[z8,z1,z2,z3,z5,z1029]),(0,[z8,z625,z1,z2,z3,z60])],[],[(0,[z1030,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z296]),(0,[z8,z1031,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1032,z5]),(0,[z8,z1,z2,z3,z1033,z5]),(0,[z8,z1,z2,z3,z1034,z6]),(0,[z8,z1,z2,z3,z219,z5])],[(0,[z8,z1,z2,z1035,z3,z5]),(0,[z1,z2,z3,z5,z1036,z15])],[(0,[z69,z8,z87,z3,z5,z6]),(0,[z8,z1037,z1,z2,z3,z5]),(0,[z8,z90,z139,z2,z3,z140])],[(0,[z8,z1,z2,z3,z1038,z5])],[(0,[z8,z1,z2,z1039,z3,z5]),(0,[z13,z8,z1,z2,z5,z683]),(0,[z8,z1,z2,z3,z5,z548]),(0,[z8,z1,z2,z3,z1040,z5])],[(0,[z13,z35,z31,z2,z3,z5]),(0,[z8,z1,z47,z3,z5,z16])],[(0,[z8,z1,z2,z3,z5,z1041]),(0,[z8,z1042,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z133,z16]),(0,[z8,z1,z2,z1043,z60,z5])],[(0,[z8,z1,z2,z3,z5,z1044]),(0,[z137,z8,z1,z2,z3,z407]),(0,[z8,z213,z317,z2,z3,z5])],[(0,[z113,z8,z1,z2,z620,z5])]],
   [[(0,[z8,z1,z1045,z3,z5,z6]),(0,[z20,z8,z50,z2,z3,z66])],[(0,[z8,z1,z2,z3,z5,z1046]),(0,[z1047,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1048]),(0,[z8,z1,z2,z3,z1049,z5]),(0,[z8,z1050,z1,z2,z3,z5])],[(0,[z8,z10,z1,z1051,z3,z5]),(0,[z8,z51,z1,z3,z88,z5]),(0,[z8,z1052,z1,z2,z3,z5])],[(0,[z113,z160,z1,z2,z3,z5]),(0,[z8,z1053,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z648,z5]),(0,[z8,z1054,z1,z2,z3,z5])],[],[(0,[z8,z1,z2,z620,z3,z5]),(0,[z113,z1,z2,z59,z5,z16]),(0,[z1055,z8,z1,z2,z3,z5]),(0,[z8,z345,z2,z3,z5,z78])],[(0,[z861,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1056]),(0,[z8,z89,z1,z3,z5,z1057]),(0,[z205,z8,z89,z1,z3,z5]),(0,[z8,z1058,z1,z2,z3,z5]),(0,[z529,z1,z2,z148,z3,z5])],[(0,[z1,z143,z47,z3,z5,z6]),(0,[z8,z26,z2,z1059,z5,z6]),(0,[z8,z1060,z2,z3,z5,z6]),(0,[z8,z1,z366,z3,z5,z16])],[(0,[z1061,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z144,z5]),(0,[z7,z8,z1,z510,z3,z5])],[(0,[z8,z1062,z1,z2,z3,z5]),(0,[z1,z2,z308,z339,z5,z6]),(0,[z13,z8,z139,z2,z3,z140]),(0,[z8,z1,z237,z715,z5,z6])],[(0,[z8,z1,z976,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1063]),(0,[z8,z2,z3,z5,z752,z6])],[(0,[z8,z1064,z1,z2,z3,z5]),(0,[z7,z8,z70,z2,z3,z5]),(0,[z7,z0,z1,z2,z3,z4]),(0,[z1065,z8,z1,z2,z3,z5]),(0,[z459,z8,z1,z2,z11,z5]),(0,[z8,z1,z2,z3,z5,z1066]),(0,[z8,z139,z235,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1067]),(0,[z8,z1,z2,z3,z5,z431]),(0,[z8,z1,z2,z715,z5,z6])],[(0,[z8,z1,z11,z3,z526,z5]),(0,[z8,z1,z2,z3,z5,z146]),(0,[z8,z1,z2,z77,z338,z5])],[(0,[z7,z8,z1,z2,z1068,z5]),(0,[z8,z496,z2,z3,z5,z266])],[(0,[z8,z1,z2,z1069,z3,z5]),(0,[z8,z14,z9,z3,z5,z15]),(0,[z1070,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1071])],[(0,[z285,z8,z1,z2,z3,z1072]),(0,[z8,z1073,z1,z2,z3,z5]),(0,[z8,z10,z2,z3,z5,z536]),(0,[z8,z1,z2,z3,z5,z1074])],[(0,[z258,z1,z2,z3,z5,z6]),(0,[z8,z1,z3,z5,z63,z36]),(0,[z147,z8,z1,z2,z133,z333])],[(0,[z8,z1,z2,z3,z5,z1075]),(0,[z8,z64,z1,z3,z83,z36]),(0,[z1076,z8,z1,z2,z3,z5])],[(0,[z137,z355,z1,z2,z3,z119]),(0,[z1077,z1,z2,z3,z5,z6]),(0,[z8,z90,z429,z2,z3,z5]),(0,[z8,z1078,z1,z2,z3,z5])],[(0,[z1079,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1080,z3,z5]),(0,[z8,z1,z3,z5,z887,z6])],[(0,[z8,z1,z2,z3,z5,z1081]),(0,[z8,z174,z1,z2,z5,z16]),(0,[z8,z1,z2,z3,z1082,z5]),(0,[z1083,z8,z1,z2,z3,z5]),(0,[z8,z1084,z1,z2,z3,z5])],[(0,[z8,z1,z2,z261,z308,z5]),(0,[z8,z24,z44,z3,z60,z5]),(0,[z128,z8,z1,z3,z5,z16]),(0,[z8,z117,z1,z2,z3,z102])],[(0,[z1,z339,z47,z3,z5,z6]),(0,[z324,z529,z1,z2,z3,z5]),(0,[z8,z235,z2,z9,z3,z5]),(0,[z141,z8,z1,z2,z3,z102]),(0,[z8,z1,z2,z1085,z3,z5])],[(0,[z8,z1,z3,z5,z1086,z6]),(0,[z8,z1,z2,z3,z27,z15]),(0,[z8,z1,z2,z11,z5,z371])],[(0,[z8,z10,z1,z2,z5,z93])],[(0,[z8,z1,z2,z3,z5,z1087]),(0,[z8,z1,z3,z362,z5,z16]),(0,[z8,z1,z2,z1088,z3,z5]),(0,[z481,z1,z2,z3,z5,z449])],[],[(0,[z8,z1,z2,z3,z5,z1089]),(0,[z8,z1,z1090,z3,z5,z6]),(0,[z8,z1091,z1,z2,z3,z5]),(0,[z1092,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1093,z5])],[(0,[z20,z8,z1,z350,z3,z5]),(0,[z8,z1094,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z1095,z5]),(0,[z7,z8,z1,z2,z332,z5]),(0,[z8,z1,z2,z3,z5,z1096]),(0,[z8,z139,z1,z2,z3,z480]),(0,[z8,z1097,z1,z2,z3,z5]),(1,[z8,z1,z2,z847,z5]),(0,[z8,z1,z2,z3,z734,z138])],[(0,[z35,z247,z2,z3,z5,z6])],[(0,[z69,z8,z21,z2,z3,z5]),(0,[z8,z1098,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z351,z6]),(0,[z8,z118,z355,z1,z3,z5]),(0,[z8,z1,z2,z1099,z3,z5]),(0,[z8,z1,z2,z1100,z3,z5])],[(0,[z1101,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1102,z6]),(0,[z13,z8,z345,z2,z3,z5]),(0,[z8,z1,z2,z3,z480,z15])],[(0,[z8,z1,z2,z3,z1103,z5]),(0,[z8,z1,z2,z11,z165,z5]),(0,[z8,z90,z1,z2,z1104,z5]),(0,[z8,z1,z2,z3,z5,z1105]),(0,[z1026,z1,z2,z11,z3,z5])],[(0,[z8,z1106,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1107,z3,z5]),(0,[z1108,z8,z1,z2,z3,z5]),(0,[z8,z132,z303,z2,z5,z6]),(0,[z8,z90,z1,z87,z3,z5]),(0,[z8,z1,z2,z3,z5,z1109]),(0,[z8,z64,z1,z3,z83,z193]),(0,[z8,z1110,z1,z2,z3,z5]),(0,[z8,z1,z2,z1111,z3,z5])],[(0,[z646,z20,z1,z2,z3,z5]),(0,[z1112,z8,z1,z2,z3,z5]),(0,[z1113,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1114,z6]),(0,[z1115,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z443,z5,z36]),(0,[z8,z1,z2,z3,z5,z1116]),(0,[z8,z1,z2,z1117,z3,z5]),(0,[z8,z1,z2,z3,z480,z71])],[(0,[z8,z1,z2,z3,z5,z1118]),(0,[z8,z89,z10,z1,z3,z5]),(0,[z0,z8,z1,z2,z3,z531]),(0,[z8,z303,z2,z3,z5,z36])],[(0,[z8,z1,z2,z1119,z5,z6]),(0,[z0,z1,z2,z80,z59,z6]),(0,[z8,z220,z2,z3,z5,z15])],[(0,[z8,z1120,z1,z2,z3,z5]),(0,[z8,z132,z1,z1121,z3,z5])],[(0,[z8,z1122,z1,z2,z3,z5])],[(0,[z8,z1,z1123,z3,z5,z6]),(0,[z1,z2,z59,z5,z42,z6]),(0,[z8,z1,z2,z3,z1124,z5])],[(0,[z8,z1,z2,z3,z5,z1125])],[(0,[z20,z8,z1,z2,z3,z5]),(0,[z8,z1126,z1,z2,z3,z5]),(0,[z171,z1,z2,z374,z3,z6]),(0,[z8,z1127,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z1128,z6]),(0,[z8,z612,z9,z3,z5,z6])],[(0,[z8,z1,z2,z1129,z3,z5]),(0,[z8,z1,z2,z1130,z5,z6]),(0,[z124,z20,z8,z1,z2,z5]),(0,[z8,z1131,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z658,z15]),(0,[z90,z1,z2,z339,z3,z5]),(0,[z8,z1132,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z15])],[(0,[z8,z1133,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1134]),(0,[z8,z1,z2,z5,z93,z1116]),(0,[z8,z1135,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1136])],[(0,[z184,z230,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1137,z5])],[(0,[z8,z1,z2,z3,z5,z1138]),(0,[z8,z1139,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1140])],[(0,[z35,z298,z31,z2,z3,z5]),(0,[z8,z298,z1,z2,z3,z5]),(0,[z20,z1,z2,z3,z439,z5])],[],[(0,[z82,z1,z2,z105,z5,z227]),(0,[z8,z24,z10,z44,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1141]),(0,[z113,z1,z2,z754,z5,z6])],[(0,[z8,z1,z1142,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1143]),(0,[z8,z2,z336,z3,z5,z15]),(0,[z8,z317,z2,z218,z3,z5])],[(0,[z35,z8,z174,z2,z5,z6]),(0,[z13,z8,z1,z47,z3,z5]),(0,[z185,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z5,z1144,z6]),(0,[z8,z1,z2,z3,z5,z1145]),(0,[z8,z1060,z2,z11,z3,z5])],[(0,[z8,z1146,z1,z2,z3,z5]),(0,[z8,z1,z2,z1147,z3,z5]),(0,[z8,z14,z9,z3,z5,z146]),(0,[z1148,z171,z1,z2,z3,z5]),(0,[z8,z52,z2,z3,z60,z5])],[(0,[z8,z1,z2,z3,z1149,z5]),(0,[z8,z1,z2,z308,z5,z1150])],[(0,[z7,z69,z46,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1151]),(0,[z113,z285,z1,z2,z59,z6]),(0,[z8,z1152,z2,z3,z5,z6]),(0,[z98,z8,z1,z2,z3,z5])],[(0,[z69,z2,z339,z3,z5,z6]),(0,[z8,z1153,z1,z2,z3,z5])],[(0,[z216,z8,z1,z3,z5,z63]),(0,[z1154,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z5,z802])]],
   [[(0,[z147,z8,z1,z2,z42,z6]),(0,[z20,z8,z1,z2,z1155,z5]),(0,[z20,z8,z24,z44,z3,z5]),(0,[z8,z1156,z1,z2,z3,z5])],[(0,[z8,z1,z2,z332,z5,z341]),(0,[z8,z1,z224,z3,z5,z83])],[(0,[z8,z1,z2,z3,z1157,z5]),(0,[z1158,z8,z1,z2,z3,z5])],[(0,[z137,z8,z1,z2,z3,z531]),(0,[z230,z1,z2,z3,z5,z72]),(0,[z8,z1,z2,z3,z5,z116])],[(0,[z8,z1,z2,z3,z5,z1159]),(0,[z113,z1,z2,z59,z5,z15]),(0,[z8,z1,z2,z3,z5,z1160]),(0,[z8,z1,z53,z3,z71,z361])],[(0,[z258,z1,z2,z11,z3,z5])],[(0,[z185,z169,z1,z143,z3,z5]),(0,[z8,z1161,z1,z2,z3,z5]),(0,[z8,z161,z2,z3,z5,z455])],[(0,[z1162,z8,z1,z2,z3,z5])],[(0,[z8,z1163,z1,z2,z3,z5]),(0,[z352,z20,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1164]),(0,[z8,z64,z1,z3,z83,z159]),(0,[z1165,z8,z1,z3,z5,z6])],[(0,[z8,z861,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1166,z6]),(0,[z8,z118,z1,z3,z5,z36]),(0,[z171,z10,z1,z2,z3,z5]),(0,[z1167,z8,z1,z2,z3,z5]),(0,[z809,z398,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1168])],[(0,[z8,z1,z2,z1169,z5,z6]),(0,[z8,z1,z2,z3,z351,z365]),(0,[z8,z1170,z1,z2,z3,z5]),(0,[z8,z1,z2,z1171,z3,z5])],[(0,[z8,z1,z2,z5,z1172,z6]),(0,[z8,z1173,z1,z2,z3,z5]),(0,[z8,z50,z1,z2,z3,z309]),(0,[z128,z8,z1,z3,z5,z63])],[(0,[z8,z1174,z1,z2,z3,z5])],[(0,[z8,z25,z1,z2,z3,z36]),(0,[z8,z50,z1,z2,z3,z121]),(0,[z8,z90,z303,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1175]),(0,[z8,z1,z2,z5,z1176,z16])],[(0,[z8,z1,z2,z3,z1177,z5])],[(0,[z8,z1,z2,z3,z1178,z5]),(0,[z103,z8,z291,z2,z3,z5]),(0,[z8,z317,z2,z9,z3,z5]),(0,[z13,z8,z1,z2,z5,z286]),(0,[z8,z1,z2,z3,z5,z1179])],[(0,[z1180,z8,z1,z2,z3,z5])],[(0,[z515,z1,z2,z3,z5,z72]),(0,[z8,z1,z2,z3,z1181,z5])],[(0,[z69,z46,z2,z3,z5,z6]),(0,[z8,z1,z2,z332,z11,z5]),(0,[z8,z1182,z2,z3,z5,z6])],[(0,[z8,z90,z2,z268,z3,z5]),(0,[z8,z1,z2,z5,z802,z17])],[(0,[z1,z2,z3,z5,z1183,z6]),(0,[z8,z1,z2,z3,z1184,z5])],[(0,[z8,z1,z2,z11,z191,z5]),(0,[z8,z1,z2,z3,z605,z5]),(0,[z8,z161,z2,z3,z179,z5])],[(0,[z8,z1185,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1186]),(0,[z1187,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z5,z567])],[(0,[z8,z1,z2,z1188,z3,z5]),(0,[z20,z8,z104,z2,z3,z5]),(0,[z8,z89,z1,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z1189]),(0,[z8,z1,z2,z3,z1190,z5])],[(0,[z7,z1,z2,z339,z3,z5]),(0,[z171,z1,z2,z3,z5,z16]),(0,[z8,z2,z3,z752,z140,z6]),(0,[z8,z1,z224,z3,z61,z5]),(0,[z8,z1191,z2,z3,z5,z6])],[(0,[z285,z8,z1,z2,z443,z6]),(0,[z8,z2,z3,z5,z1192,z15])],[(0,[z8,z1,z2,z3,z1193,z5]),(0,[z8,z1,z2,z3,z1194,z5])],[(0,[z8,z10,z1,z1121,z3,z5]),(0,[z13,z8,z52,z2,z3,z5]),(0,[z8,z1195,z1,z2,z3,z5])],[(0,[z8,z10,z1,z510,z3,z5]),(0,[z8,z1,z2,z1196,z3,z5])],[(0,[z8,z1,z2,z1197,z3,z5]),(0,[z8,z1,z3,z5,z16,z703])],[(0,[z8,z1,z2,z3,z5,z1198]),(0,[z8,z1199,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z63])]],
   [[(0,[z8,z1,z2,z3,z5,z1200]),(0,[z8,z1201,z1,z2,z3,z5]),(0,[z108,z8,z1,z2,z535,z5])],[(0,[z8,z1202,z1,z2,z3,z5])],[(0,[z8,z1,z269,z3,z5,z16]),(0,[z1203,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1204,z3,z5]),(0,[z8,z1,z2,z308,z5,z15]),(0,[z8,z213,z1,z2,z165,z5]),(0,[z8,z1,z2,z11,z287,z5])],[(0,[z8,z1,z2,z3,z5,z1205]),(0,[z8,z1,z2,z3,z5,z1206]),(0,[z8,z1,z2,z847,z5,z15])],[(0,[z8,z1,z47,z3,z5,z36]),(0,[z8,z26,z2,z65,z5,z6])],[(0,[z8,z1,z2,z3,z1207,z6]),(0,[z8,z1208,z1,z2,z3,z5]),(0,[z13,z8,z2,z268,z3,z5]),(0,[z8,z51,z1,z61,z5,z6]),(0,[z8,z1209,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z133,z36])],[(0,[z8,z1,z1210,z3,z5,z6]),(0,[z20,z8,z242,z2,z3,z5])],[],[(0,[z1211,z8,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z80,z79]),(0,[z8,z1212,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1213,z5])],[(0,[z216,z1,z75,z3,z60,z5]),(0,[z8,z1,z2,z3,z887,z6])],[(0,[z8,z1,z2,z5,z990,z6])],[(0,[z8,z1,z2,z60,z5,z93])],[(0,[z8,z1,z2,z3,z5,z1214])],[(0,[z8,z1,z2,z3,z5,z6]),(0,[z8,z90,z1,z1215,z3,z5]),(0,[z8,z51,z1,z168,z61,z5]),(0,[z8,z1216,z1,z2,z3,z5])],[(0,[z8,z1217,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1218,z5])],[],[(0,[z1219,z8,z1,z2,z3,z5]),(0,[z8,z1,z53,z87,z3,z6]),(0,[z8,z161,z2,z3,z5,z274]),(0,[z8,z1220,z52,z2,z3,z5])],[(0,[z8,z1221,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z374,z3]),(0,[z8,z1222,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1223]),(0,[z187,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1224]),(0,[z8,z1,z2,z3,z1225,z16])],[(0,[z8,z1226,z1,z2,z3,z5]),(0,[z8,z1,z2,z11,z5,z198])],[(0,[z137,z1,z2,z3,z119,z16]),(0,[z8,z132,z1,z2,z73,z5]),(0,[z8,z1,z2,z1227,z3,z5]),(0,[z8,z1,z2,z3,z688,z15])],[(0,[z8,z1,z2,z1228,z3,z5]),(0,[z169,z143,z268,z3,z5,z6]),(0,[z1229,z8,z1,z2,z3,z351]),(0,[z8,z10,z1,z2,z332,z5]),(0,[z97,z8,z21,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1230]),(0,[z8,z1,z94,z3,z5,z36])],[],[(0,[z8,z1,z2,z11,z3,z351]),(0,[z8,z1,z2,z3,z1231,z5])],[(0,[z8,z70,z2,z3,z5,z6]),(0,[z8,z1,z2,z5,z93,z6]),(0,[z8,z1,z2,z80,z3,z102])],[(0,[z8,z2,z336,z3,z351,z6]),(0,[z8,z90,z501,z2,z3,z5]),(0,[z8,z90,z499,z2,z3,z5]),(0,[z8,z1232,z1,z2,z3,z5]),(0,[z1233,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z325,z11,z5])],[(0,[z69,z46,z2,z3,z5,z36]),(0,[z1234,z8,z1,z2,z3,z5]),(0,[z1235,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1236]),(0,[z8,z1,z53,z3,z362,z5]),(0,[z1237,z398,z2,z3,z5,z6]),(0,[z147,z258,z1,z2,z133,z6])],[(0,[z8,z1,z2,z3,z1238,z5]),(0,[z1239,z8,z1,z2,z3,z5])],[(0,[z20,z1,z2,z3,z5,z319]),(0,[z1,z2,z339,z3,z5,z16])],[(0,[z8,z242,z2,z3,z5,z6]),(0,[z8,z1,z2,z1240,z3,z5]),(0,[z1241,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1242]),(0,[z8,z1243,z1,z2,z3,z5]),(0,[z1244,z258,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1245])],[(0,[z8,z1,z2,z1104,z5,z6]),(0,[z8,z174,z1,z2,z5,z36]),(0,[z147,z8,z10,z1,z2,z133]),(0,[z8,z51,z1,z61,z5,z126])]],
   [[(0,[z1246,z8,z1,z2,z374,z3])],[(0,[z8,z70,z2,z5,z93,z6]),(0,[z8,z178,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z102])],[(0,[z8,z345,z2,z3,z5,z16])],[(0,[z185,z8,z1,z659,z3,z5]),(0,[z8,z213,z132,z2,z179,z5]),(1,[z8,z1,z2,z759,z5]),(0,[z8,z2,z3,z5,z1247,z36])],[(0,[z7,z35,z31,z2,z3,z5]),(0,[z8,z1,z2,z1248,z3,z5]),(0,[z1249,z8,z1,z2,z3,z5]),(0,[z8,z132,z235,z2,z3,z5]),(0,[z8,z10,z2,z3,z111,z5])],[(0,[z20,z8,z2,z3,z436,z5]),(0,[z8,z1,z1250,z3,z5,z6]),(0,[z8,z1,z2,z1251,z3,z5])],[(0,[z82,z1,z2,z105,z5,z344]),(0,[z13,z8,z1,z2,z308,z5]),(0,[z8,z1,z2,z1252,z3,z5]),(0,[z8,z1253,z1,z2,z3,z5]),(0,[z8,z1254,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1255]),(0,[z8,z1,z2,z3,z5,z126]),(0,[z8,z1,z2,z3,z734,z15])],[(0,[z1256,z8,z1,z2,z3,z5]),(0,[z8,z1,z1121,z11,z3,z5])],[(0,[z137,z1,z2,z3,z60,z119]),(0,[z8,z1,z2,z3,z5,z1257])],[(0,[z35,z8,z25,z2,z3,z6]),(0,[z20,z8,z25,z1,z2,z3]),(0,[z8,z1,z2,z3,z5,z125]),(0,[z8,z1,z2,z1258,z3,z5]),(0,[z1259,z8,z1,z2,z3,z5])],[(0,[z8,z132,z10,z2,z179,z5]),(0,[z8,z51,z1,z61,z5,z36])],[(0,[z8,z10,z291,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1260])],[(0,[z8,z1,z2,z261,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1261]),(0,[z1262,z8,z1,z2,z3,z5]),(0,[z8,z1263,z1,z2,z3,z5])],[(0,[z8,z1264,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z480,z83]),(0,[z8,z1,z2,z5,z990,z36]),(0,[z128,z8,z1,z45,z3,z5])],[(0,[z1265,z8,z1,z2,z3,z5]),(0,[z13,z8,z1,z2,z620,z5]),(0,[z258,z90,z1,z2,z3,z5]),(0,[z56,z8,z1,z2,z5,z567])],[(0,[z8,z2,z268,z3,z5,z6]),(0,[z7,z8,z139,z2,z3,z140]),(0,[z8,z1,z2,z1266,z3,z5]),(0,[z8,z1,z2,z11,z3,z811])],[(0,[z8,z1,z2,z3,z5,z36]),(0,[z8,z132,z2,z1059,z5,z6]),(0,[z1267,z8,z1,z2,z3,z5])],[(0,[z35,z2,z268,z3,z5,z6]),(0,[z8,z1,z2,z1268,z3,z5]),(0,[z8,z1,z2,z3,z5,z1269]),(0,[z8,z1,z2,z3,z5,z1270]),(0,[z8,z1,z2,z3,z5,z802])],[(0,[z8,z1271,z1,z2,z3,z5]),(0,[z20,z1,z2,z3,z5,z72]),(0,[z8,z1,z2,z3,z5,z157])],[(0,[z8,z1,z2,z3,z5,z1272])],[(0,[z69,z90,z46,z2,z3,z5]),(0,[z8,z2,z11,z3,z436,z5]),(0,[z13,z8,z1,z2,z540,z5]),(0,[z477,z8,z1,z45,z3,z5])],[(0,[z8,z1273,z1,z2,z3,z5]),(0,[z8,z807,z2,z3,z5,z15])],[(0,[z1274,z8,z1,z2,z3,z5]),(0,[z13,z171,z1,z2,z3,z5]),(0,[z8,z90,z1,z237,z77,z5]),(0,[z8,z1,z2,z3,z5,z1275])],[(0,[z8,z1,z2,z3,z1276,z5]),(0,[z8,z1,z2,z3,z5,z1277]),(0,[z8,z14,z9,z3,z5,z6]),(0,[z8,z174,z26,z2,z5,z6]),(0,[z8,z40,z26,z1,z2,z5])],[],[(0,[z103,z35,z31,z2,z3,z5]),(0,[z8,z104,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z1278,z5])],[(0,[z8,z1,z2,z3,z5,z1279]),(0,[z324,z8,z1,z2,z3,z1280]),(0,[z8,z1,z2,z5,z93,z36]),(0,[z1281,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z1282,z3,z5]),(0,[z8,z1,z2,z3,z1283,z5])],[(0,[z113,z285,z8,z1,z2,z6]),(0,[z8,z1,z2,z3,z5,z1284]),(0,[z0,z1,z2,z3,z4,z15]),(0,[z8,z1,z2,z3,z5,z1285]),(0,[z1148,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1286,z5]),(0,[z13,z1287,z1,z2,z3,z5])],[(0,[z8,z1,z2,z332,z5,z170]),(0,[z8,z1,z2,z3,z289,z121])]],
   [[(0,[z1288,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z5,z1289,z6]),(0,[z8,z1,z2,z3,z5,z1290])],[(0,[z1291,z8,z1,z2,z3,z5])],[(0,[z1292,z8,z1,z2,z3,z5]),(1,[z8,z1,z2,z800,z5]),(0,[z8,z1,z2,z3,z5,z1293]),(0,[z8,z24,z1,z94,z3,z5]),(0,[z8,z1,z2,z3,z5,z1294])],[(0,[z8,z1,z2,z1295,z5,z6]),(0,[z8,z1,z2,z3,z1296,z5]),(0,[z8,z1,z2,z45,z3,z5]),(0,[z8,z1,z2,z1297,z3,z5])],[(0,[z285,z8,z1,z2,z80,z6]),(0,[z8,z25,z1,z3,z83,z6]),(0,[z147,z8,z1,z2,z3,z102]),(0,[z8,z1,z2,z315,z80,z79])],[(0,[z8,z1,z2,z3,z1298,z5]),(0,[z8,z273,z2,z3,z5,z274]),(0,[z8,z1,z1299,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z193]),(0,[z8,z1,z2,z3,z5,z1300]),(0,[z8,z1,z380,z3,z362,z5])],[(0,[z1301,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1302]),(0,[z8,z139,z2,z3,z60,z140])],[(0,[z7,z8,z1,z2,z1007,z5]),(0,[z8,z1303,z1,z2,z3,z5])],[(0,[z8,z1221,z242,z2,z3,z5]),(0,[z8,z3,z436,z526,z5,z6]),(0,[z8,z10,z231,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1304])],[(0,[z8,z1,z47,z3,z5,z1305]),(0,[z8,z70,z2,z11,z3,z5]),(0,[z398,z1,z2,z3,z5,z16])],[(0,[z8,z1,z510,z3,z60,z5]),(0,[z8,z40,z1,z2,z61,z5])],[(0,[z8,z523,z9,z3,z5,z6]),(0,[z214,z422,z1,z2,z3,z5]),(0,[z8,z1306,z1,z2,z3,z5]),(0,[z7,z8,z345,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1307]),(0,[z8,z1308,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1309,z5,z6]),(0,[z8,z132,z1,z2,z325,z5])],[(0,[z8,z1,z2,z3,z1310,z5])],[(0,[z1311,z8,z1,z2,z3,z5])],[(0,[z35,z8,z87,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1312]),(0,[z137,z1,z2,z3,z119,z15]),(0,[z124,z8,z90,z1,z2,z5]),(0,[z8,z14,z161,z2,z3,z5]),(0,[z1313,z1,z2,z3,z5,z6]),(0,[z8,z90,z2,z3,z5,z229]),(0,[z8,z1,z2,z3,z5,z1314]),(0,[z864,z1,z2,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z1315]),(0,[z8,z1,z2,z3,z5,z1316])],[(0,[z1317,z8,z1,z2,z3,z5]),(0,[z8,z1,z237,z224,z3,z5]),(1,[z8,z2,z3,z5,z869])],[(0,[z8,z1,z2,z3,z5,z1318]),(0,[z8,z139,z510,z3,z140,z6]),(0,[z8,z1,z2,z73,z5,z17])],[(0,[z13,z124,z8,z1,z2,z5]),(0,[z8,z1319,z1,z2,z3,z5]),(0,[z1320,z1,z2,z3,z5,z6])],[(0,[z8,z1321,z1,z2,z3,z5]),(0,[z8,z1322,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z600,z15])],[(0,[z8,z1,z2,z3,z1323,z5]),(0,[z8,z1,z2,z3,z1324,z5]),(0,[z8,z1,z2,z3,z5,z227]),(0,[z8,z1,z2,z105,z338,z5]),(0,[z8,z2,z1325,z3,z5,z6]),(0,[z8,z1,z568,z3,z5,z36]),(0,[z375,z270,z1,z2,z3,z5]),(0,[z8,z2,z3,z5,z1247,z159])],[(0,[z8,z1326,z1,z2,z3,z5]),(0,[z8,z2,z268,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z1327])],[],[(0,[z8,z1328,z1,z2,z3,z5]),(0,[z379,z147,z8,z1,z2,z6])],[(0,[z8,z24,z44,z3,z5,z15]),(0,[z8,z707,z1,z2,z3,z16])],[(0,[z69,z8,z347,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1329]),(0,[z8,z90,z50,z2,z3,z66]),(0,[z8,z10,z1,z2,z80,z79]),(0,[z8,z1,z2,z3,z5,z1330]),(0,[z8,z1,z326,z3,z5,z16])],[(0,[z8,z89,z1,z3,z5,z16]),(0,[z8,z2,z1331,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1332]),(0,[z8,z1,z53,z3,z71,z6]),(0,[z8,z1333,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1334]),(0,[z8,z1,z2,z3,z83,z121]),(0,[z398,z1,z2,z3,z5,z333]),(0,[z8,z1335,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z5,z1336]),(0,[z8,z2,z3,z436,z5,z15]),(0,[z8,z1,z2,z80,z620,z5]),(0,[z1337,z8,z1,z2,z3,z5])],[(0,[z285,z20,z8,z1,z2,z3]),(0,[z8,z1,z2,z3,z5,z1072]),(0,[z8,z1,z2,z3,z1338,z5]),(0,[z171,z1,z2,z3,z5,z36])],[(0,[z7,z8,z1,z47,z3,z5]),(0,[z8,z1,z2,z3,z652,z15]),(0,[z1274,z8,z104,z2,z3,z5]),(0,[z8,z90,z1,z2,z3,z351]),(0,[z8,z1,z2,z1107,z443,z5]),(0,[z8,z1,z2,z5,z1339,z6]),(0,[z8,z1,z2,z1340,z3,z5])],[(0,[z8,z2,z336,z3,z5,z6]),(0,[z169,z1,z143,z3,z5,z16]),(0,[z8,z1341,z1,z3,z5,z6]),(0,[z8,z51,z90,z1,z61,z5]),(0,[z8,z1,z2,z1342,z5,z15])],[(0,[z8,z1,z2,z3,z1343,z5]),(0,[z20,z398,z1,z2,z3,z5]),(0,[z8,z1,z965,z3,z5,z6]),(0,[z8,z347,z1,z2,z3,z5]),(0,[z8,z117,z1,z2,z3,z260]),(0,[z8,z1,z2,z5,z990,z159])],[(0,[z8,z10,z1,z2,z374,z3]),(0,[z8,z1344,z1,z2,z3,z5])],[],[(0,[z1345,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1346]),(0,[z1347,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1348,z3,z5]),(0,[z8,z1,z87,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z159]),(0,[z8,z1,z2,z1349,z3,z5])],[(0,[z8,z1,z1350,z2,z3,z5]),(0,[z8,z1351,z1,z2,z3,z5]),(0,[z8,z132,z317,z2,z3,z5]),(0,[z8,z26,z2,z65,z11,z5]),(0,[z8,z139,z496,z2,z3,z5]),(0,[z8,z1352,z2,z3,z5,z6])],[],[(0,[z8,z1,z2,z1353,z5,z6]),(0,[z8,z1,z269,z3,z5,z36]),(0,[z251,z1,z2,z3,z5,z163]),(0,[z425,z8,z235,z2,z3,z5]),(0,[z1354,z8,z1,z2,z3,z5]),(0,[z422,z1,z2,z3,z311,z5])],[(0,[z20,z8,z1,z2,z443,z5]),(0,[z8,z1355,z1,z2,z3,z5])],[(0,[z1356,z8,z1,z2,z3,z5]),(0,[z216,z10,z1,z75,z3,z5]),(0,[z8,z14,z9,z11,z3,z5]),(0,[z8,z1,z2,z3,z1357,z5])],[(0,[z8,z1,z2,z3,z1358,z5]),(0,[z1359,z8,z1,z2,z3,z5]),(0,[z8,z50,z2,z3,z109,z66]),(0,[z1360,z8,z1,z2,z3,z5]),(0,[z141,z8,z1,z2,z3,z5])],[(0,[z8,z1,z269,z3,z5,z1361]),(0,[z8,z1,z53,z570,z3,z6]),(0,[z415,z8,z1,z2,z80,z5])],[(0,[z124,z8,z70,z2,z5,z6]),(0,[z20,z1,z2,z3,z5,z275])],[(0,[z8,z1,z350,z3,z351,z6]),(0,[z137,z1,z2,z443,z119,z6])],[(0,[z1362,z8,z1,z3,z5,z6]),(0,[z8,z139,z87,z3,z140,z6]),(0,[z8,z421,z1,z2,z325,z5]),(0,[z187,z8,z1,z2,z3,z442])],[(0,[z8,z1,z2,z3,z5,z1363]),(0,[z8,z50,z1,z2,z759,z5])],[(0,[z8,z1,z2,z1364,z3,z5]),(0,[z8,z1,z2,z3,z5,z1365]),(0,[z20,z8,z89,z1,z3,z5]),(0,[z8,z1,z2,z3,z5,z1366])],[(0,[z8,z90,z2,z336,z3,z5]),(0,[z8,z1,z2,z80,z564,z6]),(0,[z367,z388,z1,z2,z3,z5])],[(0,[z7,z1,z2,z3,z5,z163])],[(0,[z375,z35,z1,z2,z3,z5]),(0,[z184,z35,z31,z2,z3,z5]),(0,[z8,z1,z2,z800,z5,z6]),(0,[z8,z1367,z1,z2,z3,z5]),(0,[z285,z8,z1,z2,z3,z60]),(0,[z8,z486,z2,z3,z5,z91]),(0,[z1368,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1369]),(0,[z8,z1,z2,z5,z1370,z15])],[],[(0,[z137,z1,z2,z93,z119,z6]),(0,[z8,z1,z1331,z3,z5,z6])],[(0,[z8,z1,z350,z3,z5,z16]),(0,[z8,z24,z1,z224,z3,z5]),(0,[z8,z1,z2,z3,z5,z1371])],[(0,[z7,z453,z1,z2,z3,z5]),(0,[z8,z1372,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1373]),(0,[z8,z1,z2,z3,z5,z282]),(0,[z8,z1374,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1375]),(0,[z8,z1376,z242,z2,z3,z5]),(0,[z8,z1,z3,z1377,z5,z6]),(0,[z8,z1,z2,z3,z1378,z5])],[(0,[z8,z1,z1379,z350,z3,z5]),(0,[z8,z213,z1,z2,z3,z5]),(0,[z8,z1380,z1,z2,z3,z5]),(0,[z8,z64,z10,z1,z3,z83]),(0,[z8,z1381,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1382])],[(0,[z82,z8,z1,z2,z620,z5]),(0,[z8,z52,z2,z3,z5,z15]),(0,[z1383,z8,z1,z2,z3,z5])],[]],
   [[(0,[z8,z1384,z1,z2,z3,z5]),(0,[z8,z1,z2,z1385,z3,z5]),(0,[z8,z1,z2,z3,z5,z1386]),(0,[z1387,z171,z1,z2,z3,z5]),(0,[z171,z217,z1,z2,z3,z5]),(0,[z174,z1,z2,z339,z5,z6])],[(0,[z1388,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1389]),(0,[z169,z10,z1,z143,z3,z5]),(0,[z8,z1390,z1,z2,z3,z5]),(0,[z8,z51,z1,z173,z5,z6]),(0,[z8,z90,z253,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1391]),(0,[z103,z573,z1,z2,z3,z5])],[(0,[z35,z8,z1,z2,z796,z5]),(0,[z8,z1,z2,z3,z5,z1392]),(0,[z8,z1,z2,z3,z5,z1393]),(0,[z8,z1,z2,z3,z5,z1394])],[(0,[z8,z2,z3,z5,z1192,z6]),(0,[z7,z8,z52,z2,z3,z5]),(0,[z1,z2,z339,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z1395]),(0,[z8,z10,z2,z3,z5,z252]),(0,[z864,z1,z2,z3,z5,z159])],[(0,[z8,z1,z2,z1396,z3,z5]),(0,[z8,z1,z2,z11,z437,z5]),(0,[z8,z220,z2,z11,z3,z5]),(0,[z8,z1,z3,z5,z16,z36])],[(0,[z8,z1397,z1,z2,z3,z5]),(0,[z285,z0,z1,z2,z3,z6]),(0,[z1,z2,z105,z754,z5,z6]),(0,[z8,z1,z2,z3,z5,z1398]),(0,[z1,z2,z3,z5,z932,z72]),(0,[z13,z8,z1,z2,z590,z5]),(0,[z8,z1,z2,z308,z5,z1399]),(0,[z1400,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1401,z5])],[],[(0,[z1402,z8,z1,z2,z3,z5]),(0,[z8,z2,z1268,z268,z3,z5]),(0,[z8,z2,z336,z3,z5,z36]),(0,[z8,z1,z2,z3,z1403,z5]),(0,[z8,z1,z2,z1404,z3,z5])],[(0,[z8,z90,z1,z269,z3,z5]),(0,[z391,z8,z1,z2,z1007,z5]),(0,[z937,z8,z1,z2,z5,z6]),(0,[z8,z1,z2,z3,z5,z1405]),(0,[z8,z345,z2,z3,z5,z36]),(0,[z8,z1,z3,z5,z579,z36])],[(0,[z8,z90,z1,z2,z3,z5]),(0,[z35,z90,z31,z2,z3,z5]),(0,[z8,z1,z2,z1406,z5,z6]),(0,[z8,z242,z2,z3,z5,z282]),(0,[z8,z1407,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1408]),(0,[z8,z1,z2,z80,z79,z16]),(0,[z214,z1,z2,z3,z306,z5])],[(0,[z13,z8,z1,z350,z3,z5]),(0,[z8,z1,z2,z3,z1409,z5]),(0,[z8,z1,z2,z80,z535,z5]),(0,[z8,z1,z2,z308,z5,z6]),(0,[z8,z139,z2,z3,z752,z6]),(0,[z8,z1,z2,z80,z11,z79]),(0,[z8,z763,z2,z3,z5,z15]),(0,[z1410,z8,z1,z2,z3,z5])],[(0,[z7,z8,z2,z268,z3,z5]),(0,[z8,z1,z2,z3,z5,z1411]),(0,[z8,z1,z2,z847,z5,z6])],[(0,[z8,z118,z70,z3,z5,z6]),(0,[z20,z8,z14,z9,z3,z5]),(0,[z1,z2,z261,z339,z3,z5]),(0,[z8,z1,z2,z3,z5,z1412])],[(0,[z8,z1,z2,z3,z1413,z5]),(0,[z147,z8,z1,z2,z11,z133])],[(0,[z1414,z8,z1,z2,z3,z5]),(0,[z8,z64,z1,z87,z3,z6])],[(0,[z8,z104,z10,z2,z3,z5]),(0,[z137,z118,z1,z3,z119,z6]),(0,[z8,z353,z9,z3,z5,z6]),(0,[z1415,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z1416,z3,z5])],[(0,[z182,z8,z132,z2,z179,z5]),(0,[z8,z1,z53,z3,z71,z299])],[(0,[z1417,z8,z1,z2,z3,z5]),(0,[z8,z1418,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1419]),(0,[z8,z1,z2,z3,z1420,z5]),(0,[z8,z1,z3,z71,z887,z6]),(0,[z8,z1,z2,z3,z5,z1421]),(0,[z13,z1422,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z407,z15]),(0,[z8,z14,z1,z224,z3,z5]),(0,[z1423,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1424,z5]),(0,[z8,z624,z1,z2,z3,z60]),(0,[z321,z8,z1,z2,z3,z5])],[(0,[z8,z1,z47,z11,z3,z5])],[(0,[z205,z8,z1,z2,z3,z351]),(0,[z8,z90,z1,z1425,z3,z5]),(0,[z8,z1,z2,z1426,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1427]),(0,[z8,z1,z2,z3,z1428,z5]),(0,[z8,z1429,z1,z2,z3,z5])],[(0,[z8,z1430,z1,z2,z3,z5]),(0,[z1431,z8,z1,z2,z3,z5]),(0,[z8,z10,z317,z2,z3,z5]),(0,[z8,z1,z2,z338,z5,z17])],[(0,[z216,z35,z9,z3,z5,z6]),(0,[z13,z216,z1,z75,z3,z5]),(0,[z171,z20,z1,z2,z3,z5]),(0,[z20,z8,z139,z2,z3,z140]),(0,[z8,z1,z2,z3,z5,z1432])],[],[(0,[z13,z8,z1,z2,z3,z5]),(0,[z8,z1433,z1,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1434]),(0,[z8,z44,z1331,z3,z5,z6]),(0,[z8,z90,z24,z44,z3,z5]),(0,[z8,z1,z2,z3,z5,z1435]),(0,[z8,z345,z2,z3,z5,z193])],[(0,[z8,z1,z2,z1436,z3,z5]),(0,[z7,z433,z1,z2,z3,z5]),(0,[z8,z1,z44,z3,z88,z5]),(0,[z8,z1,z2,z3,z1437,z5]),(0,[z8,z1,z2,z3,z628,z15]),(0,[z8,z1,z2,z315,z287,z5])],[(0,[z8,z1,z510,z3,z5,z862]),(0,[z8,z1,z2,z3,z5,z1438])],[(0,[z8,z1,z2,z80,z443,z6]),(0,[z8,z10,z345,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1439])]],
   [[(0,[z8,z2,z268,z3,z5,z282]),(0,[z1440,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1441,z5])],[(0,[z8,z1,z2,z3,z5,z1442]),(0,[z8,z1,z2,z3,z5,z1443]),(0,[z8,z1,z2,z3,z5,z1444]),(0,[z8,z1,z2,z754,z5,z6])],[(0,[z8,z1445,z1,z2,z3,z5]),(0,[z8,z1,z1446,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1447]),(0,[z8,z1,z2,z3,z5,z1448]),(0,[z8,z1449,z1,z2,z3,z5])],[(0,[z8,z139,z2,z3,z140,z15])],[(0,[z8,z104,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z1450]),(0,[z8,z26,z2,z608,z5,z6]),(0,[z8,z1451,z1,z2,z3,z5])],[(0,[z861,z31,z2,z3,z5,z6]),(0,[z0,z90,z1,z2,z3,z4]),(0,[z8,z1,z2,z3,z5,z1452])],[(0,[z8,z1,z2,z3,z5,z344]),(0,[z8,z1,z2,z1453,z3,z5]),(0,[z8,z174,z90,z1,z2,z5]),(0,[z8,z1,z3,z715,z5,z6]),(0,[z8,z1,z2,z1454,z3,z5])],[(0,[z8,z90,z1,z3,z526,z5]),(0,[z8,z982,z2,z3,z5,z6]),(0,[z8,z10,z1,z1250,z3,z5]),(0,[z8,z1,z2,z3,z480,z159])],[(0,[z8,z132,z2,z522,z5,z6]),(0,[z13,z169,z1,z143,z3,z5]),(0,[z8,z1,z87,z3,z5,z1455])],[(0,[z205,z8,z2,z336,z3,z5]),(0,[z8,z1,z2,z3,z1456,z5])],[(0,[z35,z610,z2,z3,z5,z6]),(0,[z8,z1457,z2,z3,z5,z6]),(0,[z8,z118,z10,z1,z3,z5]),(0,[z8,z90,z496,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1458,z6]),(0,[z8,z1,z2,z3,z5,z1459]),(0,[z8,z50,z1,z2,z3,z480]),(0,[z8,z389,z10,z2,z3,z5])],[(0,[z216,z1,z75,z3,z5,z15]),(0,[z160,z1,z2,z3,z5,z119]),(0,[z8,z1,z2,z3,z1460,z5]),(0,[z8,z64,z1,z3,z60,z83]),(0,[z1461,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1462,z6]),(0,[z8,z1,z2,z1463,z3,z5]),(0,[z171,z174,z1,z2,z5,z6]),(0,[z8,z217,z25,z1,z2,z3]),(0,[z13,z8,z24,z44,z3,z5]),(0,[z8,z1,z2,z3,z5,z1464])],[(0,[z7,z8,z1,z2,z308,z5]),(0,[z8,z1,z2,z374,z261,z3])],[(0,[z8,z1465,z1,z2,z3,z5]),(0,[z113,z20,z1,z2,z59,z5])],[(0,[z8,z1,z2,z3,z5,z1466]),(0,[z8,z1220,z1,z2,z3,z5]),(0,[z8,z1,z92,z3,z5,z939])],[(0,[z8,z1,z2,z3,z5,z1467]),(0,[z8,z1468,z1,z2,z3,z5]),(0,[z398,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z734,z6])],[(0,[z8,z1,z2,z3,z5,z1469]),(0,[z8,z50,z2,z3,z60,z66]),(0,[z8,z1,z2,z3,z1470,z5]),(0,[z8,z1,z2,z3,z60,z267])],[(0,[z8,z10,z1,z87,z3,z5]),(0,[z1471,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z847,z5,z36]),(0,[z8,z40,z1,z2,z11,z5])],[],[(0,[z8,z1430,z1,z3,z526,z5]),(0,[z8,z1472,z1,z2,z3,z5])],[(0,[z8,z10,z1,z47,z3,z5]),(0,[z515,z1,z2,z3,z59,z5]),(0,[z8,z90,z428,z2,z3,z5])],[(0,[z8,z1,z2,z5,z1473,z6]),(0,[z8,z1,z2,z1474,z3,z5]),(0,[z82,z1,z2,z754,z5,z6])],[(0,[z8,z1,z2,z3,z1475,z5]),(0,[z8,z1,z2,z3,z365,z5]),(0,[z8,z1,z2,z443,z60,z5]),(0,[z8,z1,z2,z3,z5,z1476]),(0,[z8,z26,z1,z2,z338,z5]),(0,[z141,z8,z1,z2,z5,z246])],[(0,[z8,z1477,z1,z2,z3,z5]),(0,[z8,z303,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z1478,z5])],[(0,[z124,z8,z1,z2,z60,z5])],[(0,[z214,z20,z1,z2,z3,z5]),(0,[z8,z1,z2,z228,z5,z393])],[(0,[z8,z1,z2,z3,z5,z1479]),(0,[z8,z1,z3,z526,z5,z16]),(0,[z1480,z8,z1,z2,z3,z5]),(0,[z8,z117,z1,z2,z3,z60])],[],[(0,[z8,z1,z43,z3,z5,z16]),(0,[z7,z160,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z753,z6]),(0,[z8,z1,z2,z11,z5,z17])],[(0,[z169,z1,z520,z3,z5,z6]),(0,[z124,z398,z1,z2,z5,z6]),(0,[z8,z10,z2,z3,z636,z5])]],
   [[(0,[z8,z1,z2,z3,z5,z1481]),(0,[z8,z139,z1,z2,z3,z121])],[(0,[z8,z1,z2,z3,z5,z1482]),(0,[z20,z8,z174,z1,z2,z5]),(0,[z7,z171,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1483])],[(0,[z8,z1484,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1485]),(0,[z1486,z8,z1,z2,z3,z5]),(0,[z8,z807,z2,z3,z5,z6])],[(0,[z1487,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1488,z3,z5]),(0,[z8,z1,z2,z3,z1489,z5])],[(0,[z8,z139,z2,z3,z301,z6]),(0,[z8,z1,z804,z3,z5,z6]),(0,[z8,z1,z1490,z3,z5,z6]),(0,[z1491,z8,z1,z2,z3,z5])],[(0,[z8,z1492,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1493]),(0,[z13,z8,z104,z2,z3,z5]),(0,[z8,z1,z2,z11,z5,z93]),(0,[z375,z1,z2,z3,z5,z163]),(0,[z8,z1,z2,z3,z1494,z5])],[(0,[z8,z1,z2,z3,z5,z1495]),(0,[z137,z124,z1,z2,z119,z6]),(0,[z8,z1496,z70,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1497])],[(0,[z20,z8,z1,z87,z3,z5]),(0,[z8,z1,z2,z3,z1498,z5])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z1499,z6]),(0,[z8,z1,z3,z199,z362,z5]),(0,[z8,z1,z2,z3,z5,z1500])],[(0,[z8,z1,z1501,z2,z3,z5]),(0,[z1502,z8,z1,z2,z3,z5])],[(0,[z216,z1,z322,z3,z5,z6]),(0,[z8,z1,z2,z1043,z5,z6]),(0,[z8,z1,z2,z1503,z3,z5]),(0,[z1504,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1505]),(0,[z8,z1,z2,z3,z1506,z5]),(0,[z8,z1,z2,z1507,z3,z5])],[(0,[z8,z1,z2,z1508,z3,z5]),(0,[z169,z1,z143,z3,z5,z36]),(0,[z8,z1,z2,z3,z5,z1509])],[(0,[z8,z1,z2,z3,z5,z1510]),(0,[z8,z1,z87,z3,z5,z16])],[(0,[z8,z1,z2,z3,z1511,z5]),(0,[z8,z139,z2,z3,z140,z431]),(0,[z8,z1,z2,z3,z5,z260])],[(0,[z8,z1,z561,z3,z5,z36]),(0,[z1512,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1513]),(0,[z56,z1422,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1514])],[(0,[z8,z1,z2,z1515,z5,z6]),(0,[z8,z1,z3,z872,z526,z5]),(0,[z1516,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1517]),(0,[z8,z2,z1059,z179,z5,z6]),(0,[z8,z132,z2,z11,z179,z5]),(0,[z8,z288,z1,z2,z73,z5])],[(0,[z8,z1,z2,z3,z5,z1518]),(0,[z8,z1,z1519,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1057]),(0,[z1,z2,z3,z5,z1520,z6])],[(0,[z8,z1,z2,z404,z3,z5]),(0,[z13,z8,z242,z2,z3,z5]),(0,[z8,z1,z2,z3,z1521,z5]),(0,[z8,z1,z2,z3,z1522,z5])],[(0,[z8,z1,z2,z3,z5,z1523]),(0,[z169,z1,z3,z547,z5,z6]),(0,[z8,z1,z2,z1524,z3,z5]),(0,[z8,z1,z2,z374,z3,z15]),(0,[z8,z1,z1051,z3,z5,z6]),(0,[z8,z1525,z1,z2,z3,z5])],[(0,[z8,z639,z44,z3,z5,z6]),(0,[z8,z90,z10,z2,z3,z5])],[(0,[z147,z82,z0,z1,z2,z6])],[(0,[z82,z1,z2,z5,z394,z6]),(0,[z1526,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1527]),(1,[z8,z1,z2,z3,z811]),(0,[z8,z1,z2,z443,z5,z170]),(0,[z8,z1,z2,z1528,z3,z5]),(0,[z8,z10,z52,z2,z3,z5]),(0,[z1529,z1,z2,z11,z3,z5])],[(0,[z285,z8,z1,z2,z3,z16]),(0,[z8,z118,z1,z3,z60,z5]),(0,[z1530,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z351,z60])],[(0,[z69,z8,z273,z2,z3,z5]),(0,[z8,z1,z2,z374,z11,z3]),(0,[z8,z10,z1,z1531,z3,z5]),(0,[z8,z10,z303,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1532]),(0,[z8,z1533,z1,z2,z3,z5])],[(0,[z529,z20,z1,z2,z3,z5])],[(0,[z7,z124,z8,z1,z2,z5])],[(0,[z8,z1,z2,z3,z5,z1534]),(0,[z8,z1,z2,z3,z109,z5])],[(0,[z113,z104,z2,z59,z5,z6])]],
   [[(0,[z103,z8,z21,z2,z3,z5]),(0,[z8,z1,z2,z3,z1535,z5]),(0,[z8,z25,z1,z2,z3,z60]),(0,[z8,z132,z2,z179,z5,z16]),(0,[z8,z1,z2,z3,z442,z15])],[(0,[z8,z1,z2,z3,z5,z1536]),(0,[z8,z10,z2,z268,z3,z5]),(0,[z8,z1,z350,z3,z5,z36]),(0,[z8,z90,z26,z2,z65,z5])],[(0,[z1537,z8,z1,z2,z3,z5]),(0,[z8,z577,z10,z2,z3,z5])],[(0,[z185,z8,z1,z43,z3,z5]),(0,[z1387,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z419,z15]),(0,[z8,z51,z1,z2,z620,z5])],[(0,[z8,z1091,z2,z268,z3,z5]),(0,[z20,z1,z2,z3,z413,z5]),(1,[z8,z1,z3,z5,z939])],[(0,[z0,z160,z1,z2,z3,z5]),(0,[z1538,z8,z1,z2,z3,z5]),(0,[z8,z24,z44,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1539]),(0,[z1540,z8,z1,z2,z3,z5]),(0,[z8,z1,z1541,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1542]),(0,[z8,z1543,z1,z2,z3,z5]),(0,[z8,z1,z2,z847,z5,z159]),(0,[z13,z8,z1,z2,z5,z246])],[(0,[z8,z1,z2,z374,z308,z6]),(0,[z1544,z8,z1,z2,z3,z5])],[(0,[z1545,z8,z1,z2,z3,z5]),(0,[z8,z292,z1,z224,z3,z5]),(0,[z8,z1,z2,z3,z60,z734])],[(0,[z8,z1,z2,z3,z5,z1546]),(0,[z8,z2,z3,z436,z5,z6]),(0,[z216,z1,z75,z3,z5,z514]),(0,[z98,z8,z1,z2,z3,z172]),(0,[z8,z486,z10,z2,z3,z5]),(0,[z1547,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1548])],[(0,[z1549,z8,z1,z2,z3,z5]),(0,[z1550,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1551])],[(0,[z124,z1,z2,z59,z5,z6]),(0,[z8,z1,z2,z1552,z3,z5])],[(0,[z8,z1,z3,z1553,z5,z6]),(0,[z8,z1,z2,z1342,z5,z6]),(0,[z8,z1,z510,z3,z5,z15])],[(0,[z1554,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1555]),(0,[z20,z8,z51,z1,z61,z5]),(0,[z8,z1,z2,z3,z5,z1556]),(0,[z8,z414,z1,z2,z3,z260])],[(0,[z8,z1557,z1,z2,z3,z5]),(0,[z20,z8,z303,z2,z3,z5]),(0,[z8,z1,z2,z787,z5,z36]),(0,[z8,z1,z2,z315,z3,z267])],[(0,[z8,z1558,z2,z3,z5,z6]),(0,[z899,z8,z1,z2,z3,z5]),(0,[z8,z389,z9,z3,z5,z6]),(0,[z8,z1,z2,z308,z11,z5])],[(0,[z8,z1559,z2,z3,z5,z6]),(0,[z205,z285,z8,z1,z2,z3]),(0,[z8,z1,z2,z3,z5,z54]),(0,[z8,z1560,z2,z3,z5,z6]),(0,[z8,z1561,z1,z2,z3,z5])],[(0,[z13,z8,z2,z3,z436,z5]),(0,[z8,z26,z2,z65,z5,z153])],[(0,[z124,z8,z355,z1,z2,z5]),(0,[z171,z1,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z1562]),(0,[z8,z1,z2,z3,z5,z1563]),(0,[z8,z496,z2,z3,z5,z274]),(0,[z8,z1,z2,z80,z79,z36])],[(0,[z8,z1,z47,z3,z60,z5]),(0,[z8,z355,z70,z2,z3,z5]),(0,[z8,z1,z2,z3,z138,z309]),(0,[z147,z8,z1,z2,z338,z5])],[(0,[z35,z8,z161,z2,z3,z5]),(0,[z20,z8,z2,z268,z3,z5]),(0,[z1564,z8,z1,z2,z3,z5]),(0,[z7,z8,z50,z2,z3,z66]),(0,[z8,z235,z2,z65,z3,z5]),(0,[z187,z8,z1,z2,z1565,z5]),(0,[z1337,z398,z1,z2,z3,z5]),(0,[z8,z1,z2,z80,z79,z157])],[(0,[z8,z1,z2,z3,z1566,z6]),(0,[z1567,z8,z1,z2,z3,z5])],[(0,[z13,z8,z25,z1,z2,z3]),(0,[z8,z1,z2,z3,z5,z1568]),(0,[z8,z1,z2,z3,z1569,z5])],[(0,[z8,z1570,z1,z2,z5,z6]),(0,[z8,z1,z2,z3,z5,z1571]),(0,[z7,z1,z2,z3,z5,z129]),(0,[z8,z64,z345,z3,z83,z6])],[(0,[z8,z1,z2,z1572,z3,z5]),(0,[z8,z1,z2,z3,z5,z1573]),(0,[z8,z1,z2,z1574,z3,z5]),(0,[z8,z1,z2,z1575,z3,z5]),(0,[z8,z1,z2,z1576,z3,z5]),(0,[z8,z763,z2,z3,z5,z83])],[(0,[z8,z1,z2,z1577,z5,z6]),(0,[z8,z1,z2,z3,z5,z1578]),(0,[z147,z398,z1,z2,z133,z6])],[(0,[z169,z8,z220,z3,z5,z6]),(0,[z8,z1579,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z153]),(0,[z8,z1,z2,z364,z5,z133])],[(0,[z8,z1,z2,z3,z1580,z5]),(0,[z8,z1,z2,z3,z5,z1581]),(0,[z1582,z8,z1,z2,z3,z5])],[(0,[z8,z1583,z1,z2,z5,z6]),(0,[z8,z1584,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1585])],[(0,[z8,z1,z2,z1586,z3,z5]),(0,[z8,z1,z2,z3,z1587,z5]),(0,[z8,z1,z2,z1588,z3,z5])]],
   [[(0,[z113,z89,z1,z59,z5,z6]),(0,[z8,z1,z2,z3,z5,z1589]),(0,[z8,z1,z2,z5,z1370,z6]),(0,[z8,z139,z10,z2,z3,z140])],[(0,[z8,z1590,z2,z3,z5,z6]),(0,[z8,z1591,z1,z2,z3,z5]),(0,[z20,z8,z64,z1,z3,z83]),(0,[z8,z1,z2,z3,z5,z1592]),(0,[z8,z1,z2,z3,z5,z869]),(0,[z8,z1,z2,z5,z123,z802])],[(0,[z8,z1593,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z308,z5]),(0,[z8,z1,z2,z3,z5,z176]),(0,[z8,z1,z3,z5,z83,z63])],[(0,[z8,z1594,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1595]),(0,[z184,z8,z499,z2,z3,z5])],[],[(0,[z8,z1,z2,z3,z1596,z5]),(0,[z8,z355,z2,z3,z436,z5]),(0,[z8,z64,z1,z3,z199,z83])],[(0,[z8,z1,z2,z3,z5,z1597]),(0,[z8,z2,z1598,z3,z5,z6]),(0,[z8,z1,z1051,z11,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1599])],[(0,[z8,z1,z3,z5,z1600,z6]),(0,[z8,z70,z3,z526,z5,z6]),(0,[z8,z1,z2,z3,z1601,z5]),(0,[z8,z52,z2,z3,z5,z6]),(0,[z1602,z8,z1,z2,z3,z5])],[(0,[z69,z46,z2,z3,z60,z5]),(0,[z8,z1,z2,z1603,z3,z5]),(0,[z8,z256,z1,z294,z3,z5]),(0,[z8,z51,z1,z715,z5,z6])],[(0,[z8,z1,z2,z332,z5,z16]),(0,[z8,z1232,z174,z1,z2,z5])],[(0,[z8,z1,z2,z1604,z3,z5])],[(0,[z8,z1,z2,z3,z42,z15]),(0,[z249,z8,z1,z48,z3,z5]),(0,[z187,z8,z1,z2,z759,z5]),(0,[z8,z10,z2,z3,z201,z5])],[(0,[z35,z31,z2,z3,z5,z6]),(0,[z375,z20,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1605]),(0,[z1606,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1607]),(0,[z8,z2,z336,z3,z365,z5]),(0,[z8,z1,z2,z144,z5,z93]),(0,[z128,z8,z1,z48,z3,z5]),(0,[z1,z2,z3,z5,z1608,z6]),(0,[z8,z1,z237,z77,z5,z6]),(0,[z1609,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1610]),(0,[z8,z1,z1611,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z693]),(0,[z8,z174,z1,z2,z60,z5]),(0,[z8,z1,z2,z1612,z3,z5]),(0,[z8,z1028,z1,z2,z5,z16])],[(0,[z8,z1,z2,z3,z5,z531]),(0,[z8,z1,z2,z3,z5,z1613])],[(0,[z8,z90,z1,z2,z5,z93])],[(0,[z375,z46,z1,z2,z3,z5]),(0,[z169,z1,z804,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1614])],[(0,[z35,z8,z347,z2,z3,z5]),(0,[z169,z1,z143,z3,z5,z282]),(0,[z8,z1,z2,z3,z5,z1615])],[(0,[z7,z8,z1,z350,z3,z5])],[(0,[z8,z1,z2,z430,z11,z5])],[(0,[z8,z1,z1616,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1617]),(0,[z8,z763,z2,z3,z5,z6])],[(0,[z35,z465,z2,z3,z5,z6]),(0,[z169,z1,z143,z3,z5,z290]),(0,[z8,z1,z2,z1618,z5,z6]),(0,[z8,z1,z2,z3,z5,z1619]),(0,[z8,z24,z44,z11,z3,z5]),(0,[z8,z1,z2,z1620,z3,z5]),(0,[z8,z1,z510,z3,z5,z431])],[(0,[z8,z1,z2,z3,z5,z1621]),(0,[z8,z1,z2,z3,z1622,z6]),(0,[z8,z25,z10,z1,z2,z3]),(0,[z8,z90,z1,z1623,z3,z5])],[(0,[z251,z8,z1,z2,z3,z5]),(0,[z1624,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1625]),(0,[z8,z1,z704,z3,z5,z36])],[(0,[z8,z132,z178,z2,z179,z5]),(0,[z8,z1,z3,z5,z1626,z6]),(0,[z8,z1,z2,z3,z5,z30])],[(0,[z8,z1,z2,z3,z5,z1627]),(0,[z8,z1,z2,z535,z5,z133]),(0,[z8,z51,z1,z61,z60,z5]),(0,[z8,z1,z2,z3,z1628,z5])],[(0,[z113,z1,z350,z59,z5,z6]),(0,[z13,z113,z1,z2,z59,z5]),(0,[z8,z10,z21,z2,z3,z5]),(0,[z8,z1629,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1630])],[(0,[z35,z615,z2,z3,z5,z6]),(0,[z216,z20,z1,z75,z3,z5]),(0,[z8,z1,z2,z3,z5,z1631])],[(0,[z8,z1,z2,z3,z5,z1632]),(0,[z8,z1,z2,z3,z5,z1633]),(0,[z8,z235,z2,z3,z5,z274]),(0,[z8,z1,z2,z228,z3,z5])],[(0,[z8,z1634,z1,z2,z3,z5]),(0,[z8,z1,z526,z5,z93,z6]),(0,[z8,z1,z2,z3,z5,z1635])]],
   [[(0,[z8,z1,z2,z3,z5,z1636]),(0,[z8,z1,z2,z1637,z5,z6]),(0,[z8,z1,z1623,z3,z5,z6])],[(0,[z1638,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z1639,z3,z5]),(0,[z7,z216,z1,z75,z3,z5]),(0,[z8,z2,z436,z5,z93,z6]),(0,[z8,z1,z2,z3,z172,z15])],[(0,[z8,z1,z2,z3,z60,z5])],[(0,[z7,z8,z1,z2,z3,z5]),(0,[z263,z216,z1,z75,z3,z5]),(0,[z8,z1,z3,z526,z5,z36]),(0,[z8,z1,z2,z1640,z3,z5]),(0,[z8,z1641,z1,z2,z3,z5])],[(0,[z8,z1642,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z1643,z5])],[(0,[z263,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z535,z11,z5]),(0,[z8,z50,z2,z3,z66,z116]),(0,[z8,z1,z1644,z2,z3,z5])],[(0,[z8,z90,z1,z2,z443,z5]),(0,[z8,z1,z2,z3,z5,z1645]),(0,[z8,z1646,z1,z2,z3,z5]),(0,[z8,z90,z1,z1123,z3,z5]),(0,[z56,z8,z1,z45,z3,z5])],[(1,[z8,z2,z3,z752,z6]),(0,[z746,z1,z2,z77,z3,z5])],[(0,[z216,z160,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1647,z5]),(0,[z8,z2,z3,z5,z1648,z6]),(0,[z8,z1097,z345,z2,z3,z5])],[(0,[z8,z1,z3,z71,z483,z6]),(0,[z281,z20,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z163,z932])],[(0,[z8,z89,z336,z3,z5,z6]),(0,[z8,z441,z1,z2,z3,z60]),(0,[z1649,z8,z1,z2,z3,z5])],[(0,[z8,z1650,z1,z2,z3,z5]),(0,[z137,z1,z2,z3,z119,z341]),(0,[z8,z139,z2,z3,z140,z6]),(0,[z8,z49,z1,z2,z3,z337]),(0,[z8,z1,z2,z3,z5,z1651]),(0,[z8,z1652,z1,z2,z3,z5])],[(0,[z8,z457,z2,z3,z5,z525]),(0,[z258,z1,z2,z3,z5,z16])],[(0,[z8,z1,z2,z1653,z3,z5]),(0,[z8,z1,z2,z5,z753,z6]),(0,[z8,z1,z2,z1654,z3,z5])],[(0,[z7,z169,z1,z143,z3,z5]),(0,[z1655,z8,z1,z2,z3,z5])],[(0,[z13,z398,z1,z2,z3,z5])],[(0,[z1656,z8,z1,z2,z3,z5]),(0,[z169,z20,z1,z143,z3,z5]),(0,[z20,z8,z132,z2,z179,z5]),(0,[z8,z1,z2,z3,z5,z1657])],[(0,[z35,z31,z2,z3,z5,z36]),(0,[z8,z1,z1658,z3,z5,z6]),(0,[z1246,z8,z1,z2,z3,z5]),(0,[z8,z1659,z1,z2,z3,z5])],[(0,[z1660,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1661]),(0,[z8,z1,z2,z3,z1662,z5]),(0,[z8,z1,z237,z77,z5,z36]),(0,[z1663,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1664,z5]),(0,[z7,z8,z24,z44,z3,z5]),(0,[z8,z50,z87,z3,z5,z6])],[(0,[z216,z1,z75,z3,z5,z6]),(0,[z8,z1,z1665,z2,z3,z5]),(0,[z8,z1666,z2,z3,z5,z15])],[],[(0,[z8,z1,z2,z3,z5,z1667]),(0,[z13,z8,z1,z2,z443,z5]),(0,[z8,z1,z2,z3,z5,z1668])],[(0,[z8,z1669,z1,z2,z3,z5]),(0,[z8,z486,z24,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1670])],[(0,[z20,z8,z1,z237,z77,z5]),(0,[z8,z52,z2,z11,z3,z5])],[(0,[z13,z8,z1,z2,z95,z5])],[(0,[z103,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1671]),(0,[z8,z1,z2,z3,z351,z16])],[],[(0,[z8,z1,z2,z1672,z3,z5]),(0,[z8,z1,z1673,z3,z5,z6]),(0,[z8,z1674,z1,z2,z3,z5])]],
   [[(0,[z13,z8,z89,z1,z3,z5]),(0,[z415,z8,z1,z2,z5,z133]),(0,[z8,z1675,z1,z2,z3,z5])],[],[(0,[z46,z861,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z1676,z6]),(0,[z8,z1,z53,z3,z71,z54]),(0,[z1237,z8,z2,z3,z5,z6]),(1,[z8,z835,z2,z3,z5])],[(0,[z8,z1677,z1,z2,z3,z5]),(0,[z8,z132,z1,z2,z338,z5]),(0,[z8,z1,z2,z3,z5,z1678])],[(0,[z8,z1679,z1,z2,z3,z5]),(0,[z8,z213,z1,z1121,z3,z5]),(0,[z258,z1,z2,z3,z5,z333])],[(0,[z1680,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1681]),(0,[z8,z1682,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1683]),(0,[z8,z64,z1,z3,z83,z15]),(0,[z1684,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1685])],[(0,[z8,z2,z268,z3,z60,z5]),(0,[z8,z90,z273,z2,z3,z5]),(0,[z8,z132,z2,z179,z5,z36])],[(0,[z8,z118,z1,z3,z5,z1686]),(0,[z481,z1,z2,z3,z5,z119]),(0,[z8,z1,z92,z3,z88,z5])],[],[(0,[z8,z1,z2,z796,z3,z5]),(0,[z0,z1,z2,z3,z4,z33]),(0,[z20,z8,z220,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1687]),(0,[z8,z1,z2,z3,z5,z1688]),(0,[z8,z1689,z1,z2,z3,z5]),(0,[z8,z1,z2,z1690,z3,z5]),(0,[z415,z8,z1,z2,z11,z5])],[(0,[z1691,z8,z1,z2,z3,z5]),(0,[z8,z1692,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1693]),(1,[z864,z1,z2,z3,z5])],[(0,[z7,z8,z104,z2,z3,z5]),(0,[z8,z1,z3,z5,z16,z484])],[(0,[z169,z8,z1,z94,z3,z5]),(0,[z8,z1,z2,z79,z519,z6])],[(0,[z1,z2,z374,z339,z3,z6])],[(0,[z8,z1,z2,z1068,z5,z6]),(0,[z8,z1,z2,z3,z1694,z5]),(0,[z8,z1,z2,z3,z5,z932]),(0,[z8,z1695,z1,z2,z3,z5]),(0,[z8,z50,z2,z3,z66,z6]),(0,[z13,z8,z1,z2,z674,z5]),(0,[z8,z1,z2,z154,z11,z5]),(0,[z8,z1,z2,z3,z1696,z5])],[(0,[z171,z1,z2,z3,z60,z5])],[(0,[z8,z1697,z1,z2,z3,z5]),(0,[z8,z302,z139,z2,z3,z140]),(0,[z8,z1,z2,z3,z5,z1698]),(0,[z8,z1,z2,z11,z3,z1280]),(0,[z1699,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1700]),(0,[z8,z90,z1,z510,z3,z5]),(0,[z8,z220,z2,z3,z5,z78])],[(0,[z8,z1,z2,z65,z620,z5])],[(0,[z8,z1,z2,z3,z5,z1701]),(0,[z8,z1,z2,z3,z5,z1702])],[(0,[z8,z90,z70,z2,z3,z5]),(0,[z1703,z8,z1,z2,z3,z5]),(0,[z8,z40,z1,z2,z5,z123]),(0,[z8,z546,z1,z3,z5,z16])],[(0,[z8,z89,z1,z11,z3,z5]),(0,[z8,z220,z3,z5,z83,z6]),(0,[z1,z2,z3,z5,z36,z1036])],[(0,[z8,z1,z2,z3,z5,z1704]),(0,[z14,z339,z9,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1705]),(0,[z8,z486,z256,z2,z3,z5]),(0,[z13,z8,z1706,z2,z3,z5]),(0,[z239,z8,z1,z2,z3,z102])],[(0,[z8,z1,z2,z3,z5,z1707]),(0,[z285,z1,z2,z3,z119,z6]),(0,[z379,z1,z2,z59,z5,z6]),(0,[z8,z1,z2,z3,z5,z1708]),(0,[z8,z1709,z1,z2,z3,z5])],[(0,[z8,z1,z269,z3,z60,z5]),(0,[z8,z1,z2,z3,z1710,z5]),(0,[z8,z1,z2,z3,z5,z1711])],[(0,[z7,z8,z242,z2,z3,z5]),(0,[z8,z1,z2,z443,z5,z15]),(0,[z13,z8,z14,z9,z3,z5])],[(0,[z8,z1,z3,z5,z1712,z6]),(0,[z8,z303,z2,z3,z5,z15])],[(0,[z124,z8,z1,z2,z5,z15]),(0,[z8,z1,z2,z3,z4,z30]),(0,[z494,z8,z1,z2,z3,z407]),(0,[z8,z1,z2,z3,z5,z1713]),(0,[z1714,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z60,z531]),(0,[z8,z1,z2,z620,z5,z133]),(0,[z1715,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z374,z3,z6]),(0,[z8,z24,z44,z3,z5,z392])],[(0,[z8,z1,z2,z3,z5,z1716])]],
   [[(0,[z69,z46,z2,z3,z5,z534]),(0,[z1717,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z315,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1718]),(0,[z8,z10,z2,z336,z3,z5])],[(1,[z1,z2,z3,z5,z932])],[(0,[z20,z8,z1,z2,z3,z351])],[(0,[z169,z8,z174,z1,z5,z6]),(0,[z8,z21,z2,z3,z5,z91]),(0,[z8,z1,z2,z3,z5,z1455]),(0,[z8,z10,z2,z3,z5,z427])],[(0,[z1719,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1720])],[(0,[z8,z1,z350,z3,z365,z5])],[(0,[z391,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1721,z5,z6])],[(0,[z216,z1,z75,z11,z3,z5]),(0,[z8,z1722,z1,z2,z3,z5]),(0,[z8,z2,z336,z3,z5,z1614]),(0,[z8,z10,z1,z350,z3,z5]),(0,[z8,z1,z2,z3,z60,z30])],[(0,[z8,z1723,z1,z3,z5,z6]),(0,[z216,z8,z220,z3,z5,z6]),(0,[z8,z1724,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1725,z5]),(0,[z216,z1,z339,z3,z5,z6]),(0,[z8,z90,z1,z2,z332,z5]),(0,[z700,z8,z1,z3,z5,z16]),(0,[z907,z1,z2,z3,z5,z6])],[(0,[z8,z1726,z1,z2,z3,z5])],[(0,[z8,z2,z3,z5,z1727,z6]),(0,[z8,z1,z2,z3,z5,z1728]),(0,[z8,z213,z2,z3,z111,z5])],[(0,[z216,z1,z423,z3,z5,z6]),(0,[z8,z1,z2,z1729,z3,z5]),(0,[z8,z1,z2,z3,z5,z1730]),(0,[z8,z1,z2,z3,z5,z1731]),(0,[z8,z1732,z1,z2,z3,z5])],[(0,[z69,z46,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z5,z310]),(0,[z8,z1733,z2,z3,z5,z6])],[(0,[z35,z114,z31,z2,z3,z5]),(0,[z8,z114,z1,z2,z3,z5]),(0,[z8,z2,z65,z68,z5,z6]),(0,[z8,z90,z1,z2,z1565,z5]),(0,[z8,z730,z1,z2,z3,z5])],[(0,[z8,z1,z1734,z3,z5,z6]),(0,[z20,z8,z118,z1,z3,z5]),(0,[z8,z70,z2,z3,z144,z5]),(0,[z1735,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z138,z15])],[(0,[z8,z1,z2,z3,z1736,z6]),(0,[z8,z1,z92,z3,z362,z5]),(0,[z1737,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z332,z5,z36]),(0,[z8,z1,z2,z11,z5,z593]),(0,[z1738,z8,z1,z2,z3,z5]),(0,[z8,z1,z237,z77,z11,z5])],[(0,[z8,z1,z2,z3,z1739,z6]),(0,[z391,z169,z1,z143,z3,z5]),(0,[z1740,z8,z1,z2,z3,z5])],[(0,[z375,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1741]),(0,[z1,z2,z339,z3,z60,z5])],[(0,[z20,z8,z2,z336,z3,z5]),(0,[z8,z1,z2,z3,z60,z521]),(0,[z8,z1,z2,z3,z5,z1742])],[(0,[z184,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1743])],[(0,[z8,z1744,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z358]),(0,[z8,z1,z510,z3,z5,z6]),(0,[z8,z50,z2,z3,z752,z6])],[(0,[z8,z10,z1,z2,z3,z5]),(0,[z35,z10,z31,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1745])],[(0,[z8,z1,z2,z3,z5,z1746]),(0,[z8,z1,z2,z3,z1747,z5]),(0,[z8,z2,z336,z3,z60,z5]),(0,[z8,z1,z224,z3,z5,z16]),(0,[z8,z1,z2,z3,z588,z15])],[(0,[z8,z1,z2,z3,z5,z534]),(0,[z7,z8,z2,z3,z436,z5]),(0,[z1748,z8,z1,z2,z3,z5]),(0,[z8,z345,z2,z3,z60,z5]),(0,[z187,z8,z2,z3,z5,z152])],[(0,[z8,z1,z2,z3,z5,z1749]),(0,[z8,z1,z3,z5,z939,z6]),(0,[z8,z1,z2,z3,z5,z1750])],[(0,[z8,z1751,z1,z2,z3,z5]),(0,[z8,z118,z1,z3,z5,z15]),(0,[z1752,z8,z1,z2,z3,z5]),(0,[z8,z1,z1425,z3,z5,z6]),(0,[z1753,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z199,z5])],[],[(0,[z1754,z8,z1,z2,z3,z5]),(0,[z8,z1,z1755,z3,z5,z6]),(0,[z1756,z8,z1,z2,z3,z5]),(0,[z8,z26,z303,z2,z5,z6]),(1,[z746,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1757,z5])],[(0,[z8,z1758,z1,z2,z3,z5]),(0,[z20,z8,z1,z2,z3,z811]),(0,[z7,z8,z25,z1,z2,z3]),(0,[z8,z26,z2,z65,z5,z16]),(0,[z8,z1,z2,z3,z5,z1759]),(0,[z8,z1,z2,z364,z5,z17])]],
   [[(0,[z1760,z8,z1,z2,z3,z5]),(0,[z216,z1,z804,z3,z5,z6]),(0,[z1761,z8,z1,z2,z3,z5]),(0,[z8,z51,z1,z61,z5,z16]),(0,[z8,z1,z77,z3,z88,z5])],[(0,[z8,z1,z2,z3,z1762,z5]),(0,[z8,z1,z2,z3,z1763,z5]),(0,[z8,z25,z1,z2,z3,z15]),(0,[z147,z8,z384,z1,z2,z133])],[(0,[z8,z1,z2,z3,z5,z1764]),(0,[z8,z2,z3,z5,z1765,z6]),(0,[z8,z1,z2,z3,z5,z1766]),(0,[z8,z1,z2,z1710,z5,z93]),(0,[z8,z1,z2,z1767,z3,z5])],[(0,[z8,z1,z2,z3,z1768,z5]),(0,[z124,z8,z1,z2,z144,z5]),(0,[z8,z139,z220,z2,z3,z6]),(0,[z746,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1769]),(0,[z8,z1770,z2,z3,z5,z6]),(0,[z13,z137,z1,z2,z3,z119]),(0,[z8,z1,z2,z374,z3,z36])],[(0,[z169,z8,z1,z224,z3,z5])],[(0,[z8,z1,z2,z1771,z5,z6]),(0,[z8,z1,z2,z1772,z5,z6]),(0,[z8,z317,z1,z2,z3,z5]),(0,[z8,z90,z1,z2,z759,z5]),(0,[z8,z1773,z1,z2,z3,z5])],[(0,[z8,z1,z1774,z2,z3,z5]),(1,[z8,z1331,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z16]),(0,[z8,z1775,z1,z2,z5,z6]),(0,[z113,z8,z1,z2,z535,z5]),(0,[z137,z1,z2,z11,z3,z119]),(0,[z8,z25,z1,z2,z11,z3]),(0,[z8,z1,z2,z1776,z3,z5]),(0,[z8,z1,z2,z11,z5,z188])],[(0,[z69,z2,z3,z497,z5,z6])],[(0,[z8,z1,z3,z1777,z5,z6])],[(0,[z46,z2,z268,z3,z5,z6]),(0,[z20,z8,z1,z269,z3,z5]),(0,[z137,z1,z2,z3,z119,z170]),(0,[z8,z1778,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1779]),(0,[z8,z1,z2,z3,z1780,z5]),(0,[z1287,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z3,z1781,z5]),(0,[z8,z1,z2,z1565,z5,z15])],[(0,[z8,z1,z2,z3,z1782,z5]),(0,[z515,z1,z2,z3,z4,z5]),(0,[z13,z8,z174,z1,z2,z5]),(0,[z8,z1783,z1,z2,z3,z5]),(0,[z8,z1,z2,z338,z5,z485])],[(0,[z8,z10,z2,z3,z5,z234])],[(0,[z69,z2,z435,z3,z5,z6]),(0,[z1784,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1785,z5])],[(0,[z285,z8,z1,z350,z3,z6])],[(0,[z8,z70,z2,z3,z5,z16]),(0,[z8,z1,z2,z5,z93,z16]),(0,[z0,z10,z1,z2,z3,z4]),(0,[z8,z1,z2,z3,z5,z1786]),(0,[z230,z166,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1686]),(0,[z1,z2,z3,z4,z1166,z6])],[(0,[z8,z104,z2,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z1787]),(0,[z13,z8,z1,z87,z3,z5])],[(0,[z8,z1,z2,z1788,z3,z5]),(0,[z8,z25,z1,z2,z308,z6]),(0,[z8,z1,z173,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z1789]),(0,[z8,z1,z2,z3,z1790,z5]),(0,[z391,z8,z1,z568,z3,z5]),(0,[z258,z1,z2,z3,z5,z36]),(0,[z8,z1,z2,z3,z1791,z5])],[(0,[z8,z1,z47,z3,z5,z15]),(0,[z8,z1,z2,z3,z5,z1792])],[(0,[z169,z8,z268,z3,z5,z6]),(0,[z8,z242,z2,z3,z5,z16]),(0,[z8,z1,z2,z3,z1793,z5]),(0,[z1,z2,z3,z1794,z5,z6]),(0,[z8,z1795,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z133,z15])],[(0,[z2,z339,z268,z3,z5,z6]),(0,[z8,z217,z1,z2,z308,z5]),(0,[z8,z1,z2,z759,z3,z5]),(0,[z8,z1,z2,z3,z5,z1796])],[(0,[z8,z40,z1,z2,z77,z5])],[(0,[z8,z1,z2,z3,z1797,z6]),(0,[z8,z1,z2,z3,z5,z1798]),(0,[z128,z8,z1,z3,z5,z939])],[],[(0,[z8,z1,z2,z3,z60,z130])],[(0,[z8,z1,z2,z3,z5,z333])],[(0,[z8,z174,z303,z2,z5,z6]),(0,[z8,z49,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z60,z488]),(0,[z8,z51,z1,z45,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z5,z1150]),(0,[z8,z1,z2,z3,z5,z1799]),(0,[z8,z1800,z1,z2,z3,z5]),(0,[z8,z117,z1,z2,z3,z480])],[(0,[z8,z1,z2,z3,z1801,z5]),(0,[z8,z1,z2,z3,z1802,z5]),(0,[z398,z1,z2,z3,z60,z5])],[(0,[z8,z1803,z1,z2,z3,z5]),(0,[z8,z1,z2,z1804,z3,z5])],[(0,[z8,z2,z1805,z3,z5,z6]),(0,[z8,z1806,z1,z2,z3,z5])],[(0,[z7,z113,z1,z2,z59,z5]),(0,[z8,z14,z9,z3,z5,z358]),(0,[z8,z1,z2,z3,z5,z1807]),(0,[z8,z1,z2,z3,z5,z23])],[(0,[z8,z1,z2,z3,z5,z1808]),(0,[z8,z1,z2,z1007,z5,z6]),(0,[z8,z1,z2,z3,z351,z36]),(0,[z8,z139,z2,z11,z3,z140]),(0,[z8,z1,z2,z3,z1809,z5]),(0,[z8,z1,z2,z315,z3,z30])],[(0,[z1810,z8,z1,z2,z3,z5]),(0,[z8,z1811,z1,z2,z3,z5])],[],[(0,[z35,z861,z2,z3,z5,z6]),(0,[z20,z8,z1,z3,z526,z5]),(0,[z1812,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1813,z5]),(0,[z8,z1,z2,z3,z1814,z5]),(0,[z8,z1,z2,z3,z1815,z5]),(0,[z8,z51,z52,z61,z5,z6]),(0,[z8,z1,z2,z3,z1816,z5])],[(0,[z8,z1817,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1818]),(0,[z8,z1,z2,z3,z1819,z5]),(0,[z8,z1,z510,z11,z3,z5]),(0,[z8,z1,z2,z3,z5,z1820]),(0,[z746,z1,z2,z3,z5,z36])],[(0,[z8,z1,z53,z3,z5,z63])],[(0,[z8,z1821,z1,z2,z3,z5]),(0,[z8,z90,z235,z2,z3,z5])],[(0,[z8,z1,z2,z338,z59,z5]),(1,[z8,z1,z1121,z3,z5]),(0,[z8,z1,z2,z3,z5,z1822])],[(0,[z8,z2,z268,z3,z5,z16]),(0,[z8,z1823,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z1824,z5]),(0,[z8,z1825,z1,z2,z3,z5])],[(0,[z8,z1826,z1,z2,z3,z5]),(0,[z8,z1,z659,z3,z5,z16]),(0,[z8,z1827,z52,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z939])],[(0,[z8,z1,z2,z3,z5,z1828]),(0,[z8,z1,z2,z3,z71,z121]),(0,[z8,z1829,z1,z2,z3,z5])],[(0,[z7,z640,z1,z2,z3,z5]),(0,[z8,z1,z2,z1830,z3,z5])],[(0,[z8,z1,z269,z3,z5,z534]),(0,[z147,z8,z1,z2,z133,z279])],[(0,[z1831,z124,z8,z1,z2,z5]),(0,[z8,z174,z1,z2,z5,z15]),(0,[z8,z50,z1,z2,z3,z260]),(0,[z8,z1,z2,z3,z5,z1832]),(0,[z8,z90,z1,z2,z80,z79]),(0,[z1833,z8,z1,z2,z3,z5])],[(0,[z82,z515,z1,z2,z3,z5]),(0,[z8,z1,z1121,z3,z5,z6]),(0,[z1834,z8,z1,z2,z3,z5])],[(0,[z169,z8,z25,z1,z3,z6]),(0,[z1,z2,z754,z59,z5,z6]),(0,[z8,z90,z155,z2,z3,z5]),(0,[z8,z1,z2,z1835,z3,z5]),(0,[z8,z1,z53,z3,z887,z6])],[(0,[z8,z1,z2,z1836,z3,z5]),(0,[z8,z14,z9,z3,z5,z16]),(0,[z8,z50,z2,z507,z3,z6])],[(0,[z8,z90,z2,z3,z5,z869]),(0,[z8,z2,z3,z5,z1247,z15])],[(0,[z82,z1,z2,z105,z5,z162]),(0,[z8,z10,z657,z2,z3,z5]),(0,[z8,z1,z2,z3,z102,z15])],[(0,[z8,z1,z2,z1837,z3,z5]),(0,[z1838,z8,z1,z2,z3,z5]),(0,[z8,z1839,z1,z2,z3,z5])],[(0,[z8,z1,z77,z191,z5,z6]),(0,[z7,z398,z1,z2,z3,z5]),(0,[z8,z1840,z1,z2,z3,z5]),(0,[z1841,z8,z1,z2,z3,z5]),(0,[z8,z1842,z1,z2,z3,z5])],[(0,[z113,z8,z1,z2,z3,z811]),(0,[z8,z2,z336,z3,z5,z1056]),(0,[z8,z1,z92,z43,z3,z5]),(0,[z1843,z8,z1,z2,z3,z5])],[(0,[z169,z1,z143,z3,z60,z5]),(0,[z8,z1,z2,z3,z5,z1844]),(0,[z113,z10,z1,z2,z59,z5]),(0,[z8,z1,z2,z3,z5,z1845]),(0,[z8,z90,z1,z2,z374,z3]),(0,[z13,z8,z51,z1,z61,z5]),(0,[z8,z1,z237,z2,z364,z5]),(0,[z1846,z8,z1,z2,z3,z5])],[(0,[z216,z8,z1,z94,z3,z5]),(0,[z8,z1,z2,z3,z5,z1847]),(0,[z13,z8,z303,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1848,z5]),(0,[z8,z1,z2,z3,z5,z1849])],[(0,[z160,z1,z2,z105,z3,z5]),(0,[z8,z1,z2,z3,z5,z1850]),(0,[z8,z1,z2,z1851,z3,z5]),(0,[z8,z51,z1,z61,z5,z15])],[(0,[z1852,z8,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z3,z1853,z5]),(0,[z7,z8,z1,z2,z443,z5]),(0,[z8,z1666,z2,z3,z5,z6])],[(0,[z217,z1,z2,z339,z3,z5]),(0,[z8,z1854,z345,z2,z3,z5])],[(0,[z1855,z8,z1,z2,z3,z5]),(0,[z8,z1856,z1,z2,z3,z5])],[(0,[z8,z1857,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1858]),(0,[z1859,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1860,z3,z5])],[(0,[z1861,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z1862,z5,z6]),(0,[z8,z1,z2,z3,z5,z1863]),(0,[z8,z1,z2,z1864,z3,z5]),(0,[z8,z1,z2,z3,z5,z845]),(0,[z8,z1,z2,z3,z1865,z5])],[(0,[z367,z8,z1,z2,z648,z5]),(0,[z1866,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z11,z5,z802])],[(0,[z8,z213,z1,z2,z325,z5]),(0,[z8,z1,z87,z11,z3,z5])],[],[(0,[z7,z8,z89,z1,z3,z5]),(0,[z8,z1,z237,z532,z5,z6])],[(0,[z8,z1,z2,z3,z5,z1867]),(0,[z422,z8,z1,z2,z3,z531]),(0,[z8,z1,z2,z535,z5,z123]),(0,[z128,z8,z1,z94,z3,z5])],[(0,[z8,z1868,z1,z3,z5,z6]),(0,[z8,z1869,z1,z2,z3,z5]),(0,[z1870,z8,z1,z2,z3,z5]),(0,[z8,z1,z3,z5,z1871,z6])],[(0,[z8,z26,z1,z2,z73,z5])],[(0,[z137,z1,z3,z526,z119,z6]),(0,[z8,z1,z2,z3,z1872,z5]),(0,[z8,z1,z2,z3,z5,z1873])],[(0,[z8,z1,z2,z3,z5,z1874])],[(0,[z8,z1,z2,z3,z1276,z351]),(0,[z8,z10,z2,z3,z436,z5]),(0,[z1875,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1876]),(0,[z13,z8,z64,z1,z3,z83])],[(0,[z258,z20,z1,z2,z3,z5]),(0,[z8,z174,z217,z1,z2,z5])],[(0,[z8,z1,z2,z3,z1877,z5]),(0,[z1,z2,z3,z754,z5,z6]),(0,[z8,z347,z2,z3,z5,z140]),(0,[z8,z867,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1878])],[(0,[z323,z1,z2,z59,z5,z6]),(0,[z8,z1,z350,z3,z60,z5]),(0,[z1879,z8,z1,z2,z3,z5]),(0,[z8,z64,z1,z3,z83,z6]),(0,[z1,z2,z3,z5,z36,z761])],[(0,[z8,z1,z269,z3,z5,z1798]),(0,[z216,z8,z174,z1,z5,z6]),(0,[z8,z1,z2,z3,z5,z1880]),(0,[z8,z1,z1881,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1882])],[(0,[z422,z0,z1,z2,z3,z4])],[(0,[z8,z1,z2,z3,z5,z1883]),(0,[z137,z90,z1,z2,z3,z119]),(0,[z8,z1884,z1,z2,z3,z5]),(0,[z8,z2,z1885,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z1886])],[(0,[z69,z20,z46,z2,z3,z5])],[(0,[z113,z8,z1,z2,z364,z5]),(0,[z8,z1,z2,z3,z752,z6])],[(0,[z1887,z8,z1,z2,z3,z5])],[(0,[z251,z35,z1,z2,z3,z5]),(0,[z8,z1888,z1,z2,z3,z5]),(0,[z216,z492,z1,z3,z5,z6]),(0,[z8,z1,z2,z1889,z5,z6]),(0,[z13,z82,z1,z2,z105,z5]),(0,[z8,z1,z2,z1890,z3,z5]),(0,[z8,z1,z1891,z3,z5,z6])],[(0,[z180,z20,z1,z2,z3,z5])],[(0,[z7,z406,z1,z2,z3,z5]),(0,[z8,z50,z161,z2,z3,z5])],[(0,[z113,z1,z2,z351,z59,z6]),(0,[z124,z8,z10,z1,z2,z5]),(0,[z214,z1,z2,z3,z5,z119]),(0,[z8,z1,z2,z3,z5,z1892])],[(0,[z509,z8,z9,z3,z5,z6]),(0,[z8,z1,z2,z94,z3,z5])],[(0,[z8,z1,z2,z3,z1893,z6]),(0,[z8,z1,z2,z1894,z3,z5]),(0,[z98,z481,z1,z2,z3,z5])],[(0,[z8,z2,z336,z3,z5,z16]),(0,[z8,z1,z3,z60,z526,z5]),(0,[z1895,z8,z1,z2,z3,z5])],[(0,[z7,z313,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1896]),(0,[z8,z1,z2,z3,z5,z279])]],
   [[(0,[z8,z1897,z1,z2,z3,z5]),(0,[z422,z8,z1,z2,z3,z521]),(0,[z20,z1,z2,z520,z3,z5]),(0,[z1898,z8,z1,z2,z3,z5]),(0,[z8,z835,z2,z3,z5,z15])],[(0,[z8,z64,z1,z3,z135,z6]),(0,[z169,z8,z1,z3,z362,z5]),(0,[z8,z1,z53,z3,z420,z6]),(0,[z1899,z8,z1,z2,z3,z5])],[(0,[z8,z1900,z1,z2,z3,z5]),(0,[z20,z8,z26,z2,z65,z5]),(0,[z8,z1,z2,z620,z5,z17]),(0,[z1901,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1902]),(0,[z7,z8,z14,z9,z3,z5]),(0,[z1903,z8,z1,z2,z3,z5]),(0,[z8,z2,z3,z1059,z5,z6])],[(0,[z8,z1,z2,z1904,z3,z5]),(0,[z8,z1,z2,z3,z5,z1905]),(0,[z864,z1,z2,z3,z5,z15])],[(0,[z8,z1,z2,z443,z5,z6]),(0,[z8,z1,z2,z1906,z3,z5]),(0,[z8,z1,z2,z1907,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1908]),(0,[z1909,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1910,z5]),(0,[z8,z303,z2,z3,z5,z6]),(0,[z8,z1911,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1912,z3,z5]),(0,[z8,z1,z2,z3,z5,z1913]),(0,[z124,z8,z1,z2,z5,z6]),(0,[z8,z70,z10,z2,z3,z5]),(0,[z8,z26,z2,z65,z5,z36]),(0,[z8,z1,z2,z3,z5,z1914])],[(0,[z8,z1,z2,z3,z5,z1915]),(0,[z8,z1916,z2,z3,z5,z6]),(0,[z1917,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1918])],[(0,[z251,z1,z2,z75,z3,z5])],[(0,[z169,z515,z1,z2,z3,z5]),(0,[z8,z2,z268,z3,z5,z15]),(0,[z8,z1331,z9,z3,z5,z6])],[(0,[z8,z1919,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1920]),(0,[z8,z1,z2,z1921,z3,z5])],[(0,[z8,z242,z10,z2,z3,z5]),(0,[z324,z113,z1,z2,z59,z5]),(0,[z8,z51,z10,z1,z61,z5]),(0,[z1922,z8,z1,z2,z3,z5])],[(0,[z7,z515,z1,z2,z3,z5]),(0,[z8,z25,z50,z2,z3,z6]),(0,[z415,z8,z1,z2,z5,z123]),(0,[z8,z1923,z1,z2,z3,z5])],[(0,[z8,z1924,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1925])],[(0,[z8,z1,z2,z3,z5,z1926])],[(0,[z8,z1,z2,z3,z1927,z5]),(0,[z8,z24,z496,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1928]),(0,[z8,z1,z2,z3,z41,z5])],[(0,[z8,z1,z2,z3,z5,z1929]),(0,[z8,z1930,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1931,z5])],[(0,[z216,z8,z1,z224,z3,z5]),(0,[z8,z1,z2,z1488,z374,z3]),(0,[z1932,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z199,z121]),(0,[z8,z820,z1,z3,z60,z5])],[(0,[z8,z1,z2,z3,z5,z1361]),(0,[z1933,z8,z1,z2,z3,z5]),(0,[z171,z1,z2,z3,z5,z15]),(0,[z8,z90,z2,z3,z5,z152]),(0,[z98,z1,z2,z3,z5,z129])],[(0,[z8,z1934,z1,z2,z3,z5]),(0,[z8,z2,z3,z5,z1935,z6]),(0,[z8,z1936,z1,z2,z3,z5]),(0,[z8,z90,z345,z2,z3,z5])],[(0,[z8,z1,z2,z3,z79,z531]),(0,[z8,z1,z2,z3,z5,z1937]),(0,[z398,z10,z1,z2,z3,z5]),(0,[z8,z1,z294,z3,z5,z16]),(0,[z8,z52,z2,z3,z5,z194])],[(0,[z113,z1,z2,z365,z59,z5]),(0,[z1,z2,z3,z1938,z5,z6]),(0,[z8,z347,z2,z3,z5,z91])],[(0,[z1,z804,z75,z3,z5,z6]),(0,[z1939,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1379,z3,z5]),(0,[z1831,z8,z1,z2,z3,z5])],[(0,[z8,z1940,z1,z2,z3,z6]),(0,[z8,z70,z2,z3,z5,z36]),(0,[z8,z1,z2,z338,z61,z5])],[(0,[z8,z1,z2,z3,z5,z1941]),(0,[z182,z8,z1,z2,z73,z5])],[(0,[z529,z1,z2,z3,z5,z119])],[(0,[z8,z1,z269,z3,z5,z15]),(0,[z1942,z8,z1,z2,z3,z5])],[(0,[z113,z398,z1,z2,z5,z6]),(0,[z8,z1,z1943,z2,z3,z5]),(0,[z8,z161,z1,z2,z3,z5]),(0,[z8,z1944,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1945]),(0,[z8,z1,z2,z3,z5,z1946]),(0,[z8,z1,z2,z3,z1947,z5]),(0,[z13,z8,z132,z2,z179,z5]),(0,[z8,z1,z2,z3,z5,z1948]),(0,[z8,z220,z53,z3,z5,z6])]],
   [[(0,[z8,z242,z2,z3,z5,z36]),(0,[z8,z303,z2,z3,z5,z126])],[(0,[z8,z1,z53,z224,z3,z5]),(0,[z8,z1,z3,z5,z16,z939])],[(0,[z8,z1376,z1,z2,z3,z5]),(0,[z8,z1949,z1,z2,z3,z5])],[(0,[z8,z1,z2,z1950,z3,z5]),(0,[z8,z1,z2,z3,z5,z1951]),(0,[z8,z1,z237,z77,z5,z176])],[(0,[z8,z1,z2,z3,z5,z514]),(0,[z8,z1,z2,z3,z1952,z5]),(0,[z1953,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z1954]),(0,[z1955,z8,z1,z2,z3,z5]),(0,[z8,z26,z1,z2,z325,z5]),(0,[z8,z1,z2,z3,z329,z15])],[(0,[z216,z8,z268,z3,z5,z6]),(0,[z8,z118,z1,z3,z5,z6]),(0,[z8,z1,z87,z3,z5,z1956])],[(0,[z69,z46,z47,z3,z5,z6]),(0,[z8,z1,z2,z3,z1957,z5]),(0,[z8,z1,z2,z308,z5,z16]),(0,[z8,z1958,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z73,z5]),(0,[z8,z90,z220,z2,z3,z5]),(0,[z13,z8,z1,z237,z77,z5]),(0,[z8,z1,z2,z3,z5,z1959])],[(0,[z8,z1960,z1,z2,z3,z5]),(0,[z8,z1,z237,z228,z77,z5])],[(0,[z113,z415,z8,z1,z2,z5]),(0,[z8,z1,z2,z1961,z3,z5]),(0,[z20,z1,z2,z3,z5,z932]),(0,[z8,z90,z2,z3,z5,z516]),(0,[z8,z1962,z1,z2,z3,z5])],[(0,[z8,z1,z1963,z3,z5,z6])],[(0,[z8,z25,z1,z2,z3,z6]),(0,[z8,z64,z1,z11,z3,z83])],[(0,[z8,z90,z1,z47,z3,z5]),(0,[z7,z137,z1,z2,z3,z119]),(0,[z182,z8,z235,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1964]),(0,[z8,z1,z2,z80,z41,z79])],[(0,[z124,z8,z1,z2,z5,z36]),(0,[z8,z1965,z1,z2,z3,z5]),(0,[z8,z1966,z1,z2,z3,z5]),(0,[z8,z1,z2,z1967,z3,z5])],[(0,[z8,z1,z2,z3,z1968,z6])],[(0,[z8,z1,z2,z3,z5,z1969]),(0,[z8,z217,z1,z2,z3,z5]),(0,[z8,z1970,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1971,z5])],[(0,[z8,z1972,z2,z3,z5,z6]),(0,[z124,z82,z1,z2,z5,z6]),(0,[z8,z118,z1,z5,z93,z6]),(0,[z7,z8,z1,z2,z1973,z5]),(0,[z8,z174,z1,z2,z374,z6]),(0,[z8,z1,z238,z3,z5,z36])],[(0,[z8,z1,z2,z3,z1974,z5]),(0,[z8,z220,z2,z3,z5,z6]),(0,[z8,z1,z1975,z3,z5,z6]),(0,[z8,z1976,z1,z3,z5,z6])],[(0,[z20,z8,z1,z2,z5,z93])],[(0,[z8,z1,z2,z3,z5,z1977]),(0,[z8,z1,z2,z224,z3,z5]),(0,[z8,z1,z2,z3,z5,z1978]),(0,[z8,z1,z2,z3,z5,z1979])],[(0,[z8,z21,z1,z2,z3,z5]),(0,[z8,z10,z1,z2,z443,z5]),(1,[z8,z2,z1059,z5,z6]),(0,[z8,z1980,z1,z2,z3,z5]),(0,[z8,z49,z1,z2,z3,z309]),(0,[z8,z1,z94,z3,z5,z83])],[(0,[z147,z20,z8,z1,z2,z133]),(0,[z8,z1,z2,z3,z5,z1981]),(0,[z8,z1,z2,z3,z5,z1982]),(0,[z8,z1,z2,z1983,z3,z5])],[(0,[z98,z8,z1,z2,z3,z407]),(0,[z7,z8,z174,z1,z2,z5]),(0,[z8,z1,z2,z3,z1984,z5]),(0,[z8,z1985,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z1986,z5]),(0,[z1987,z8,z1,z2,z3,z5]),(0,[z1,z2,z339,z3,z5,z15]),(0,[z8,z1,z2,z1565,z5,z6]),(0,[z13,z147,z8,z1,z2,z133]),(0,[z8,z2,z3,z60,z1988,z5])],[(0,[z8,z1,z2,z3,z5,z1989]),(0,[z8,z1,z2,z73,z3,z5]),(0,[z8,z303,z2,z11,z3,z5]),(0,[z13,z8,z220,z2,z3,z5])],[(0,[z8,z1,z9,z3,z88,z5]),(0,[z1990,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2,z11,z74,z5]),(0,[z137,z1,z2,z332,z119,z6]),(0,[z7,z8,z1,z2,z1104,z5])],[(0,[z8,z14,z1,z94,z3,z5]),(0,[z8,z1,z417,z3,z5,z36]),(0,[z8,z1991,z1,z2,z3,z5]),(0,[z8,z1,z399,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z1992]),(0,[z145,z8,z1,z2,z620,z5]),(0,[z7,z8,z1,z87,z3,z5]),(0,[z8,z1,z2,z3,z5,z1993]),(0,[z327,z8,z1,z94,z3,z5])],[(0,[z8,z2,z3,z1694,z436,z5]),(0,[z8,z14,z9,z3,z5,z36]),(0,[z8,z345,z2,z3,z5,z15]),(0,[z8,z1,z2,z3,z5,z1994])],[(0,[z8,z90,z2,z3,z5,z91])],[(0,[z8,z1,z2,z3,z1995,z6]),(0,[z8,z1,z2,z3,z1996,z5]),(0,[z8,z1,z2,z11,z5,z393]),(0,[z8,z1,z2,z1997,z3,z5])]],
   [[(0,[z1998,z8,z1,z2,z3,z5])],[(0,[z8,z1,z47,z3,z5,z6]),(0,[z69,z46,z2,z3,z5,z84]),(0,[z515,z1,z2,z3,z5,z340])],[(0,[z216,z8,z25,z1,z3,z6]),(0,[z8,z1,z2,z3,z5,z1999]),(0,[z8,z1,z2,z2000,z3,z5]),(0,[z2001,z8,z1,z2,z3,z5]),(0,[z147,z8,z1,z2,z133,z6])],[(0,[z35,z31,z2,z3,z60,z5]),(0,[z8,z139,z2,z3,z359,z140]),(0,[z8,z1,z2,z5,z1289,z36]),(0,[z415,z8,z1,z2,z240,z5])],[(0,[z8,z1,z2,z3,z5,z2002]),(0,[z8,z2,z65,z1059,z5,z6]),(0,[z8,z1,z237,z77,z60,z5]),(0,[z8,z1,z3,z362,z5,z83])],[(0,[z8,z1,z2,z2003,z3,z5]),(0,[z1244,z8,z1,z2,z3,z5]),(0,[z8,z2004,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2005])],[(0,[z8,z1,z2,z3,z5,z2006])],[(0,[z8,z1,z2,z3,z2007,z6])],[],[(0,[z2008,z8,z1,z2,z3,z5]),(0,[z35,z20,z31,z2,z3,z5]),(0,[z8,z1,z2,z3,z2009,z5]),(0,[z1265,z258,z1,z2,z3,z5])],[(0,[z169,z8,z1,z43,z3,z5]),(0,[z598,z1,z2,z105,z5,z6]),(0,[z8,z1,z3,z5,z63,z159])],[(0,[z113,z1,z2,z59,z5,z6]),(0,[z8,z2010,z1,z2,z3,z5]),(0,[z8,z10,z2,z655,z3,z5])],[(0,[z0,z1,z2,z3,z440,z6]),(0,[z8,z2011,z303,z2,z3,z5]),(0,[z8,z2012,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2013]),(0,[z8,z1,z2,z3,z5,z2014]),(0,[z8,z161,z44,z2,z3,z5]),(0,[z8,z1,z2,z2015,z3,z5]),(0,[z8,z1,z2,z2016,z3,z5])],[(0,[z8,z90,z52,z2,z3,z5])],[(0,[z8,z1,z2,z2017,z3,z5]),(0,[z8,z1,z2,z3,z2018,z6]),(0,[z137,z515,z1,z2,z3,z5]),(0,[z8,z2019,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2020,z5]),(0,[z8,z1,z2,z3,z2021,z5]),(0,[z2022,z8,z1,z2,z3,z5])],[(0,[z13,z8,z1,z2,z3,z351]),(0,[z8,z174,z10,z1,z2,z5]),(0,[z8,z1,z2,z3,z2023,z5])],[(0,[z2024,z8,z1,z2,z3,z5]),(0,[z391,z515,z1,z2,z3,z5]),(0,[z184,z313,z1,z2,z3,z5])],[(0,[z8,z1,z2,z2025,z3,z5])],[(0,[z184,z8,z273,z2,z3,z5]),(0,[z8,z273,z1,z2,z3,z5]),(0,[z8,z2026,z303,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2027]),(0,[z8,z835,z1,z2,z3,z5])],[(0,[z8,z2028,z1,z2,z3,z5]),(0,[z8,z2029,z1,z2,z3,z5]),(0,[z55,z20,z1,z2,z3,z5]),(0,[z8,z1,z2030,z2,z3,z5]),(0,[z8,z64,z1,z3,z887,z6]),(0,[z8,z511,z1,z2,z3,z480]),(0,[z147,z8,z1,z2,z23,z133])],[(0,[z8,z1,z2,z3,z5,z1305]),(0,[z8,z1,z2,z2031,z3,z5])],[(0,[z35,z8,z21,z2,z3,z5]),(0,[z160,z8,z1,z2,z3,z5]),(0,[z285,z398,z1,z2,z3,z6]),(0,[z8,z1,z2,z3,z5,z2032]),(0,[z8,z1,z2,z3,z5,z2033]),(0,[z13,z1714,z1,z2,z3,z5])],[(0,[z8,z1,z2034,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z162]),(0,[z8,z104,z2,z3,z5,z15]),(0,[z8,z1,z2,z443,z5,z341]),(0,[z8,z26,z2,z65,z5,z183]),(0,[z8,z220,z2,z3,z5,z36])],[(0,[z8,z118,z1,z11,z3,z5]),(0,[z8,z1,z2,z3,z2035,z5]),(0,[z8,z132,z2,z179,z60,z5]),(0,[z8,z1,z53,z3,z219,z71])],[(0,[z171,z25,z1,z2,z3,z6]),(0,[z8,z2036,z1,z2,z3,z5]),(0,[z1422,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1036,z159]),(0,[z8,z1,z2,z2037,z3,z5]),(0,[z141,z8,z1,z2,z364,z5])],[(0,[z0,z1,z2,z3,z672,z6]),(0,[z8,z2038,z1,z2,z3,z5]),(0,[z8,z2039,z1,z2,z3,z5]),(0,[z415,z8,z1,z2,z315,z5]),(0,[z8,z2040,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z84]),(0,[z8,z1,z2,z3,z2041,z5]),(0,[z8,z2042,z1,z2,z3,z5]),(0,[z169,z8,z1,z2,z800,z5])],[(0,[z8,z1,z2,z3,z5,z290]),(0,[z481,z1,z143,z2,z3,z5]),(0,[z8,z174,z1,z2,z5,z6])],[(0,[z8,z1,z2,z3,z5,z2043]),(0,[z13,z8,z118,z1,z3,z5]),(0,[z8,z2044,z1,z2,z3,z5])],[(1,[z861,z2,z3,z5,z6]),(0,[z8,z1496,z1,z2,z3,z5]),(0,[z7,z8,z1,z2,z800,z5]),(0,[z8,z668,z9,z3,z5,z6])],[(0,[z8,z89,z90,z1,z3,z5]),(0,[z8,z1,z2,z3,z5,z2045]),(0,[z8,z1,z2,z3,z2046,z5])]],
   [[(0,[z8,z1,z2,z3,z5,z183]),(0,[z2047,z8,z1,z2,z3,z5]),(0,[z8,z2,z3,z5,z1247,z6])],[(0,[z56,z8,z1,z237,z77,z5]),(0,[z8,z1,z2,z3,z5,z2048])],[(0,[z8,z1,z2,z3,z5,z2049]),(0,[z13,z8,z2,z336,z3,z5])],[(0,[z216,z1,z75,z3,z5,z307]),(0,[z8,z1,z2,z3,z5,z2050]),(0,[z8,z2,z3,z436,z144,z5]),(0,[z0,z1,z2,z3,z4,z16]),(0,[z0,z20,z1,z2,z3,z4]),(0,[z2051,z8,z1,z2,z3,z5]),(0,[z7,z8,z51,z1,z61,z5]),(0,[z8,z2052,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2053,z5])],[(0,[z7,z8,z303,z2,z3,z5]),(0,[z8,z302,z1,z2,z3,z5]),(0,[z8,z2054,z1,z2,z3,z5]),(0,[z8,z2055,z1,z2,z3,z5]),(0,[z398,z1,z2,z3,z5,z15]),(0,[z8,z1,z2,z2056,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2057]),(0,[z8,z1,z2,z3,z5,z2058]),(0,[z285,z8,z89,z1,z3,z6]),(0,[z1061,z8,z1,z2,z332,z5]),(0,[z8,z2059,z1,z2,z3,z5]),(0,[z2060,z8,z1,z3,z5,z6])],[(0,[z2061,z8,z1,z2,z3,z5]),(0,[z2062,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2063]),(0,[z2064,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z88,z5])],[(0,[z8,z1,z2,z2065,z3,z5]),(0,[z8,z1,z2,z3,z2066,z5]),(0,[z236,z8,z273,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2067])],[(0,[z2068,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z1166,z6]),(0,[z8,z1,z2,z3,z2069,z5]),(0,[z746,z8,z1,z2,z3,z5]),(0,[z8,z220,z2,z3,z5,z193])],[(0,[z8,z1,z2,z3,z5,z2070]),(0,[z8,z1,z228,z3,z88,z5])],[(0,[z1,z143,z804,z3,z5,z6]),(0,[z124,z8,z1,z2,z11,z5]),(0,[z214,z0,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z1399]),(0,[z8,z687,z44,z3,z5,z6]),(0,[z8,z1706,z2,z3,z5,z6])],[(0,[z8,z242,z2,z3,z5,z290]),(0,[z8,z2071,z2,z3,z5,z6]),(0,[z8,z1,z2,z1155,z5,z6]),(0,[z187,z8,z1,z2,z3,z260])],[],[(0,[z82,z1,z2,z416,z5,z6]),(0,[z8,z1827,z1,z2,z3,z5]),(0,[z8,z2072,z1,z2,z3,z5])],[(0,[z216,z8,z1,z3,z362,z5]),(0,[z8,z14,z374,z9,z3,z6]),(0,[z8,z1,z2,z3,z2073,z5]),(0,[z8,z1,z399,z3,z5,z159])],[(0,[z169,z8,z1,z48,z3,z5]),(0,[z8,z1,z2,z3,z5,z844]),(0,[z8,z1,z2074,z2,z3,z5]),(0,[z8,z486,z2,z3,z5,z304]),(0,[z13,z8,z1,z2,z614,z5])],[(0,[z113,z1,z2,z59,z5,z36]),(0,[z8,z2075,z1,z2,z3,z5]),(0,[z864,z1,z2,z3,z5,z83])],[(0,[z35,z2,z339,z3,z5,z6]),(0,[z367,z8,z1,z2,z620,z5]),(0,[z8,z1,z2,z3,z5,z2076]),(0,[z8,z1,z2077,z2,z3,z5])],[(0,[z8,z1,z2,z3,z2078,z5]),(0,[z2079,z1,z2,z3,z5,z6])],[(0,[z20,z8,z1,z510,z3,z5]),(0,[z8,z1,z2,z3,z2080,z5])],[(0,[z8,z1,z2,z325,z3,z5]),(0,[z13,z8,z1,z2,z338,z5])],[(0,[z113,z529,z1,z2,z3,z5]),(0,[z7,z8,z64,z1,z3,z83])],[(0,[z367,z160,z1,z2,z3,z5]),(0,[z20,z8,z70,z2,z3,z5]),(0,[z8,z1126,z70,z2,z3,z5]),(0,[z8,z1533,z220,z2,z3,z5])],[(0,[z13,z8,z1,z269,z3,z5]),(0,[z8,z89,z1,z3,z5,z15]),(0,[z8,z90,z1,z2,z308,z5]),(0,[z8,z1,z2,z2081,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2082]),(0,[z8,z2,z3,z1988,z5,z6]),(0,[z8,z1,z2,z800,z5,z36]),(0,[z8,z1,z2,z3,z5,z2083])],[(0,[z8,z1,z2,z3,z5,z2084]),(0,[z8,z1,z2,z3,z2085,z5]),(0,[z8,z1,z2,z3,z5,z2086])],[(1,[z1,z2,z3,z1166,z6]),(0,[z8,z1,z2,z3,z5,z2087])],[(0,[z8,z2088,z1,z2,z3,z5])],[(0,[z0,z1,z2,z443,z5,z6]),(0,[z8,z1,z2,z3,z2089,z5]),(0,[z8,z1,z2,z338,z3,z5]),(0,[z398,z1,z2,z3,z5,z279])],[(0,[z69,z46,z2,z3,z5,z233]),(0,[z169,z1,z143,z3,z5,z15]),(0,[z8,z1,z2,z1973,z5,z6])],[(0,[z8,z1,z2,z3,z5,z2090]),(0,[z2091,z8,z1,z2,z3,z5]),(0,[z1422,z1,z2,z3,z5,z36]),(0,[z13,z8,z1,z2,z11,z5])]],
   [[(0,[z82,z1,z2,z105,z60,z5]),(0,[z7,z82,z1,z2,z105,z5]),(0,[z20,z1,z2,z3,z5,z96]),(0,[z8,z24,z44,z3,z5,z16])],[(0,[z8,z2,z268,z3,z5,z290]),(0,[z8,z1,z2,z3,z1280,z6])],[(0,[z8,z1,z2,z3,z5,z2092]),(0,[z8,z1,z2,z332,z60,z5])],[(0,[z8,z51,z1,z476,z5,z6]),(0,[z2093,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z364,z179,z5]),(0,[z13,z8,z1,z2,z156,z5]),(0,[z1529,z1,z2,z3,z5,z6])],[(0,[z8,z1,z2094,z3,z5,z6])],[(0,[z8,z1,z2,z3,z5,z2095]),(0,[z8,z2,z3,z436,z5,z16]),(0,[z98,z0,z1,z2,z3,z4]),(0,[z466,z20,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2096]),(0,[z2097,z1,z2,z3,z5,z6])],[(0,[z8,z2098,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z2099,z5]),(0,[z82,z8,z1,z2,z535,z5]),(0,[z8,z2,z3,z60,z436,z5]),(0,[z8,z14,z308,z9,z5,z6])],[(0,[z69,z46,z2,z11,z3,z5]),(0,[z2100,z124,z8,z1,z2,z5]),(0,[z13,z8,z1,z2,z364,z5]),(0,[z8,z1,z3,z5,z744,z15])],[(0,[z69,z8,z47,z3,z5,z6]),(0,[z8,z1,z2,z3,z2101,z6]),(0,[z8,z1,z2,z489,z11,z5]),(0,[z2102,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2103])],[(0,[z8,z2104,z1,z2,z3,z5]),(0,[z251,z169,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2105,z6]),(0,[z2106,z8,z1,z2,z3,z5]),(0,[z8,z835,z2,z3,z5,z6])],[(0,[z8,z24,z467,z3,z5,z6]),(0,[z285,z8,z10,z1,z2,z3]),(0,[z20,z8,z1,z2,z332,z5]),(0,[z8,z347,z10,z2,z3,z5]),(0,[z185,z1,z2,z3,z5,z96]),(1,[z8,z1,z2,z5,z802])],[(0,[z184,z8,z1,z2,z1104,z5]),(0,[z8,z1,z2,z3,z5,z2107]),(0,[z8,z355,z1,z2,z3,z5]),(0,[z529,z0,z1,z2,z3,z5])],[(0,[z69,z46,z269,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z2108]),(0,[z8,z1,z2,z2109,z3,z5])],[(0,[z8,z50,z220,z2,z3,z6]),(0,[z8,z1,z2,z3,z60,z337]),(0,[z864,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z759,z5,z15])],[(0,[z251,z20,z1,z2,z3,z5]),(0,[z8,z1,z2,z308,z5,z36]),(0,[z8,z1,z237,z77,z5,z310]),(0,[z8,z1,z2,z3,z362,z5])],[(0,[z2110,z8,z1,z2,z3,z5])],[],[(0,[z8,z1,z2,z3,z5,z2111]),(0,[z8,z118,z1,z3,z5,z2112]),(0,[z2113,z8,z1,z2,z3,z5]),(0,[z8,z90,z19,z2,z3,z5]),(0,[z8,z1,z2,z2114,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2115]),(0,[z8,z2116,z1,z2,z3,z5]),(0,[z8,z174,z1,z2,z261,z5]),(0,[z8,z1,z2,z5,z1176,z6]),(1,[z8,z763,z2,z3,z5])],[(0,[z251,z46,z1,z2,z3,z5]),(0,[z8,z2,z3,z2117,z5,z6]),(0,[z8,z1,z350,z3,z5,z15]),(0,[z8,z24,z1331,z3,z5,z6]),(0,[z187,z8,z161,z2,z3,z5])],[(0,[z13,z8,z1,z3,z526,z5]),(0,[z8,z2118,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2119,z5]),(0,[z8,z117,z1,z2,z3,z734])],[(0,[z8,z104,z2,z3,z351,z6]),(0,[z8,z1,z2,z374,z3,z60]),(0,[z8,z1,z2,z1121,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2120]),(0,[z1,z2,z3,z1166,z119,z6])],[(0,[z8,z1,z2,z3,z5,z233]),(0,[z8,z139,z2,z3,z140,z548])],[(0,[z8,z1,z2,z3,z5,z2121])],[(0,[z8,z1,z2,z3,z5,z2122]),(0,[z8,z2075,z104,z2,z3,z5]),(0,[z7,z20,z1,z2,z3,z5])],[(0,[z124,z8,z2,z436,z5,z6]),(0,[z8,z196,z1,z2,z3,z309])],[(0,[z8,z1,z2,z3,z5,z2123]),(0,[z8,z1,z2,z3,z5,z2124]),(0,[z7,z1,z2,z3,z5,z411]),(0,[z8,z1,z2,z3,z5,z2125]),(0,[z8,z90,z1,z2,z796,z5])],[(0,[z2126,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2127,z5])],[(0,[z171,z1,z2,z3,z5,z6]),(0,[z8,z1,z2,z2128,z3,z5]),(0,[z8,z1,z2,z933,z3,z5]),(0,[z8,z1,z2,z3,z2129,z5]),(0,[z8,z25,z1,z2,z3,z2130]),(0,[z8,z1,z2,z3,z5,z2131])],[(0,[z8,z1,z2,z3,z149,z5]),(0,[z8,z2132,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z6,z1036]),(0,[z2133,z8,z1,z2,z3,z5])]],
   [[(0,[z8,z1,z2,z2134,z3,z5]),(0,[z1229,z8,z1,z2,z3,z5]),(0,[z8,z1,z2135,z3,z5,z6])],[(0,[z69,z8,z161,z2,z3,z5]),(0,[z391,z8,z1,z2,z800,z5]),(0,[z113,z2,z336,z59,z5,z6]),(0,[z2136,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2137])],[(0,[z8,z1,z2,z11,z3,z5]),(0,[z8,z2,z3,z2138,z5,z6]),(0,[z324,z1,z2,z3,z413,z5])],[(0,[z8,z1,z1215,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z2139]),(0,[z8,z52,z2,z3,z5,z16]),(0,[z8,z151,z1,z2,z3,z199])],[(0,[z82,z1,z2,z105,z5,z226]),(0,[z8,z139,z1,z2,z3,z260]),(0,[z8,z1,z2,z2140,z3,z5]),(0,[z8,z1,z2,z3,z5,z299]),(0,[z8,z2141,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z811])],[(0,[z2142,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z2143,z3,z5]),(0,[z2144,z1,z2,z3,z5,z6]),(0,[z258,z1,z2,z3,z60,z5]),(0,[z8,z1,z2,z80,z79,z15])],[(0,[z8,z1,z269,z3,z5,z6]),(0,[z7,z8,z132,z2,z179,z5]),(0,[z141,z8,z835,z2,z3,z5])],[(0,[z35,z31,z2,z3,z5,z16]),(0,[z8,z355,z1,z3,z526,z5]),(0,[z2145,z8,z1,z2,z3,z5])],[(0,[z2146,z8,z1,z2,z3,z5]),(0,[z8,z2147,z1,z2,z3,z6]),(0,[z8,z1,z237,z77,z5,z16]),(0,[z1,z2,z3,z5,z1608,z16]),(0,[z58,z8,z1,z3,z5,z63])],[(0,[z13,z285,z8,z1,z2,z3]),(0,[z8,z347,z50,z2,z3,z5])],[(0,[z8,z1,z3,z5,z580,z36])],[(0,[z8,z1,z2,z3,z5,z2148]),(0,[z20,z1,z2,z677,z3,z5]),(0,[z1,z2,z3,z5,z2149,z6]),(0,[z2150,z8,z1,z2,z3,z5]),(0,[z8,z245,z1,z2,z11,z5])],[(0,[z8,z2151,z1,z2,z3,z5]),(0,[z8,z2152,z1,z2,z3,z5])],[(0,[z8,z1,z2153,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z2154])],[(0,[z8,z1,z3,z5,z586,z36]),(0,[z7,z8,z1,z237,z77,z5]),(0,[z56,z8,z1,z2,z338,z5])],[(0,[z8,z14,z1331,z3,z5,z6]),(0,[z2155,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z2105,z36])],[(0,[z2156,z8,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z2157,z5])],[(0,[z8,z242,z2,z11,z3,z5])],[(0,[z56,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2158]),(0,[z2159,z8,z1,z2,z3,z5])],[(0,[z2160,z8,z1,z2,z3,z5]),(0,[z8,z118,z3,z436,z5,z6]),(0,[z13,z258,z1,z2,z3,z5])],[(0,[z147,z8,z90,z1,z2,z133]),(0,[z8,z2,z3,z2161,z5,z6]),(0,[z251,z1,z2,z3,z5,z115])],[(0,[z391,z8,z1,z48,z3,z5]),(0,[z8,z1,z2,z3,z1225,z6]),(0,[z2162,z8,z1,z2,z3,z5]),(0,[z8,z2163,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2164]),(0,[z2165,z8,z1,z2,z3,z5]),(0,[z8,z89,z1,z3,z351,z6]),(0,[z8,z257,z10,z2,z3,z5]),(0,[z10,z1,z2,z339,z3,z5]),(0,[z2166,z8,z1,z2,z3,z5]),(0,[z8,z90,z2,z3,z5,z525]),(0,[z8,z1,z2,z80,z364,z5])],[(0,[z216,z8,z1,z43,z3,z5]),(0,[z137,z1,z2,z3,z119,z6])],[(0,[z137,z124,z8,z1,z2,z6]),(0,[z0,z1,z2,z3,z149,z4])],[(0,[z2167,z8,z1,z3,z5,z6]),(0,[z8,z1854,z1,z2,z3,z5])],[],[(0,[z0,z1,z2,z11,z3,z4]),(0,[z508,z8,z1,z2,z3,z531]),(0,[z160,z1,z2,z3,z5,z72]),(0,[z8,z763,z1,z2,z3,z5]),(0,[z1638,z1,z2,z3,z5,z16])],[],[],[(0,[z20,z8,z1,z2,z3,z1280]),(0,[z7,z147,z8,z1,z2,z133]),(0,[z171,z1,z2,z261,z3,z5]),(0,[z2168,z8,z1,z2,z3,z5])]],
   [[(0,[z515,z1,z2,z75,z3,z5]),(0,[z8,z1,z2,z3,z811,z6]),(0,[z7,z8,z220,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2169]),(0,[z8,z174,z1,z2,z11,z5]),(0,[z8,z396,z1,z2,z11,z5])],[(0,[z1,z2,z339,z3,z5,z6]),(0,[z8,z1,z2170,z2,z3,z5]),(0,[z8,z132,z90,z2,z179,z5])],[(0,[z8,z1,z2,z3,z5,z2171]),(0,[z8,z1,z2,z3,z5,z341]),(0,[z137,z70,z2,z3,z119,z6])],[(0,[z8,z10,z2,z3,z5,z869])],[(0,[z20,z1,z2,z339,z3,z5]),(0,[z7,z1,z2,z3,z5,z222]),(0,[z8,z1,z2,z3,z2172,z5])],[(0,[z8,z1,z2,z3,z5,z2173]),(0,[z8,z117,z1,z2,z3,z407]),(0,[z1,z2,z339,z3,z5,z1223]),(0,[z8,z1,z2,z3,z5,z2174]),(0,[z8,z2175,z1,z2,z3,z5])],[(0,[z8,z2176,z2,z3,z5,z6]),(0,[z13,z8,z1,z2,z493,z5])],[(0,[z8,z2,z268,z11,z3,z5]),(0,[z8,z345,z2,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z2177]),(0,[z8,z1,z3,z887,z83,z6])],[(0,[z8,z213,z1,z1051,z3,z5]),(0,[z8,z139,z2,z3,z140,z16]),(0,[z8,z1,z2,z3,z2178,z5]),(0,[z398,z1,z2,z80,z5,z6])],[],[(0,[z8,z1,z2,z796,z5,z6]),(0,[z8,z9,z3,z5,z635,z6]),(0,[z8,z347,z49,z2,z3,z5]),(0,[z8,z1,z2,z2179,z3,z5])],[(0,[z0,z1,z2,z3,z4,z36]),(0,[z20,z1,z2,z3,z311,z5]),(0,[z171,z14,z9,z3,z5,z6]),(0,[z8,z1,z2,z3,z1499,z36])],[],[(0,[z2180,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z2181,z3,z5])],[(0,[z2182,z8,z1,z2,z3,z5])],[(0,[z137,z1,z2,z3,z144,z119]),(0,[z2100,z8,z1,z2,z3,z5]),(0,[z2183,z8,z1,z2,z3,z5]),(0,[z13,z8,z26,z2,z65,z5])],[(0,[z8,z1,z2,z3,z5,z2184])],[(0,[z216,z1,z75,z3,z5,z16])],[(0,[z285,z8,z1,z2,z3,z942]),(0,[z8,z1,z2,z3,z5,z2185])],[(0,[z2186,z8,z1,z2,z3,z5]),(0,[z20,z8,z1,z2,z80,z79]),(0,[z8,z1,z2,z3,z5,z2187]),(0,[z8,z1,z2,z847,z5,z83]),(0,[z8,z1,z2,z3,z138,z121])],[],[(0,[z82,z8,z1,z2,z364,z5]),(0,[z8,z1,z2,z2188,z3,z5])],[(0,[z8,z1,z2,z80,z569,z6]),(0,[z8,z1,z2,z3,z5,z2189]),(0,[z214,z1,z2,z3,z5,z163]),(0,[z8,z1,z2,z3,z2190,z5]),(0,[z8,z1,z2,z3,z5,z2191]),(0,[z13,z8,z835,z2,z3,z5])],[(0,[z1,z2,z804,z3,z5,z6]),(0,[z8,z1,z3,z526,z5,z15]),(0,[z8,z40,z1,z2,z5,z559])],[(0,[z8,z1,z2,z43,z3,z5]),(0,[z7,z8,z1,z2,z3,z351]),(0,[z56,z8,z1,z238,z3,z5])],[(0,[z8,z1,z269,z11,z3,z5]),(0,[z216,z654,z1,z3,z5,z6]),(0,[z8,z1,z2,z3,z5,z2192]),(0,[z169,z1,z339,z3,z5,z6]),(0,[z7,z241,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2193]),(0,[z2194,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2195])],[(0,[z8,z1,z47,z3,z5,z112])],[(0,[z8,z1,z2,z3,z5,z2196]),(0,[z8,z1,z2,z3,z5,z2112]),(0,[z20,z8,z1,z2,z374,z3]),(0,[z8,z1,z2,z3,z5,z2197]),(0,[z8,z1,z2,z3,z2198,z5])],[(0,[z367,z8,z1,z2,z3,z5]),(0,[z8,z2199,z1,z2,z3,z5])],[(0,[z216,z8,z1,z48,z3,z5]),(0,[z8,z90,z1,z350,z3,z5]),(0,[z137,z1,z2,z3,z119,z36])],[(0,[z8,z1,z2,z3,z2200,z5]),(0,[z8,z24,z44,z3,z5,z125]),(0,[z8,z87,z3,z5,z140,z6])]],
   [[(0,[z8,z1,z2,z3,z2201,z5]),(0,[z1165,z398,z1,z3,z5,z6])],[(0,[z8,z104,z2,z3,z5,z6]),(0,[z137,z10,z1,z2,z3,z119]),(0,[z0,z1,z2,z3,z1166,z6])],[(0,[z8,z1,z2,z1059,z5,z6]),(0,[z8,z40,z132,z1,z2,z5]),(0,[z8,z1,z2,z3,z5,z1956]),(0,[z8,z1,z510,z3,z5,z548]),(0,[z2202,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2130])],[(0,[z8,z384,z1,z2,z3,z5])],[(0,[z113,z1,z2,z11,z59,z5]),(0,[z7,z8,z118,z1,z3,z5])],[(0,[z35,z31,z2,z3,z5,z15]),(0,[z8,z1,z2,z620,z179,z5]),(0,[z8,z1,z2,z2203,z3,z5])],[(0,[z8,z1,z1531,z3,z5,z6]),(0,[z8,z2204,z1,z2,z3,z5]),(0,[z8,z1,z87,z3,z5,z15]),(0,[z8,z1,z237,z77,z5,z15])],[(0,[z8,z24,z44,z3,z5,z36])],[(0,[z8,z1,z2,z3,z5,z392]),(0,[z8,z14,z10,z9,z3,z5]),(0,[z8,z2011,z1,z2,z3,z5])],[(0,[z7,z8,z2,z336,z3,z5]),(0,[z8,z25,z14,z9,z3,z6]),(0,[z182,z8,z1,z2,z540,z5]),(0,[z8,z2205,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2206]),(0,[z8,z50,z2,z3,z66,z16])],[(0,[z8,z2207,z1,z2,z3,z5])],[(0,[z8,z2,z3,z436,z5,z36]),(0,[z8,z1,z2,z3,z2208,z5]),(0,[z8,z1,z2,z3,z5,z2209])],[(0,[z398,z1,z2,z3,z5,z6]),(0,[z2210,z8,z1,z2,z3,z5]),(0,[z8,z217,z14,z9,z3,z5]),(0,[z8,z2,z3,z5,z869,z274]),(0,[z2211,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z2212,z5]),(0,[z8,z1,z2,z3,z5,z2213])],[(0,[z69,z46,z2,z3,z5,z112]),(0,[z8,z1,z2,z3,z2214,z5]),(0,[z8,z336,z350,z3,z5,z6]),(0,[z8,z2215,z1,z2,z3,z5]),(0,[z8,z2026,z1,z2,z3,z5]),(0,[z8,z2216,z1,z2,z3,z5]),(0,[z8,z64,z1,z3,z83,z78]),(0,[z8,z1,z2,z3,z5,z2217])],[(0,[z8,z1,z2,z3,z2218,z5])],[(0,[z8,z1,z2,z2219,z3,z5]),(0,[z1,z2,z339,z3,z5,z2137]),(0,[z8,z1,z2,z3,z480,z5])],[(0,[z375,z103,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z33]),(0,[z481,z8,z1,z2,z3,z5]),(0,[z1,z2,z339,z11,z3,z5]),(0,[z8,z50,z2,z3,z609,z6]),(0,[z8,z1,z2,z3,z5,z2220]),(0,[z8,z1,z2,z3,z5,z2221])],[(0,[z8,z1,z2,z3,z5,z2222]),(0,[z285,z8,z1,z2,z3,z15]),(0,[z8,z1,z2,z3,z5,z2223]),(0,[z8,z303,z2,z3,z5,z194]),(0,[z8,z1,z2,z2224,z3,z5])],[(0,[z8,z1,z2,z2225,z5,z6]),(0,[z8,z1,z2,z3,z5,z2226]),(0,[z8,z1,z2,z3,z5,z2227])],[(1,[z8,z1,z2,z796,z5]),(0,[z8,z1,z2,z3,z2228,z5])],[(0,[z8,z1,z2,z2229,z3,z5]),(0,[z529,z1,z2,z3,z5,z163]),(0,[z2230,z8,z1,z2,z3,z5]),(0,[z8,z1,z2,z3,z5,z2231]),(0,[z8,z26,z2,z65,z60,z5]),(0,[z8,z2232,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2233]),(0,[z8,z2234,z1,z2,z3,z6]),(0,[z8,z2,z336,z11,z3,z5]),(0,[z8,z1,z2,z3,z2235,z5])],[(0,[z8,z1,z2,z374,z3,z16]),(0,[z8,z345,z2,z11,z3,z5]),(0,[z8,z1,z2,z3,z2236,z5])],[(0,[z8,z1,z2237,z2,z3,z5]),(0,[z1917,z8,z174,z1,z2,z5]),(0,[z2060,z398,z1,z3,z5,z6])],[(0,[z216,z1,z404,z75,z3,z5]),(0,[z8,z2238,z1,z2,z5,z6]),(0,[z8,z2,z2239,z3,z5,z6]),(0,[z285,z8,z1,z2,z11,z3]),(0,[z137,z1,z2,z3,z1166,z6]),(0,[z207,z8,z1,z43,z3,z5]),(0,[z7,z388,z1,z2,z3,z5]),(0,[z8,z2240,z1,z2,z3,z5]),(0,[z8,z132,z2,z179,z5,z15]),(0,[z258,z10,z1,z2,z3,z5]),(0,[z8,z1,z2,z80,z753,z6])],[(0,[z124,z0,z8,z1,z2,z6]),(0,[z141,z8,z1,z2,z3,z656])],[(0,[z216,z1,z47,z3,z5,z6]),(0,[z82,z398,z1,z2,z5,z6]),(0,[z8,z1,z2,z2241,z3,z5]),(0,[z8,z1,z2,z3,z5,z2242])],[(0,[z8,z1,z2,z48,z3,z5]),(0,[z124,z8,z1,z526,z5,z6]),(0,[z2243,z8,z1,z2,z3,z5])],[(0,[z8,z1,z2,z3,z5,z2244]),(0,[z13,z8,z1,z2,z5,z93]),(0,[z8,z1,z87,z3,z5,z548]),(0,[z8,z52,z2,z3,z5,z126]),(0,[z8,z1,z2,z3,z5,z2245])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 454).take 453) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 907).take 451) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1358).take 459) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1817).take 99) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1916)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [454, 453, 451, 459, 99] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 143).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 143).take 164).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 307).take 147).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 454).take 157).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 611).take 161).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 772).take 139).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 911).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [143, 164, 147, 157, 161, 139, 113] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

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

end PEqualNP.Outside.L_meta_83635

theorem PEqualNP.Outside.L_meta_83635 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132288 * 2 ^ 32 + 3939035136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132288 * 2 ^ 32 + 3939035136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83635.solve