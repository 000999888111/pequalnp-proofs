import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82257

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
  Nat.testBit (3903383688 * 2 ^ 32 + 3902799872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00029b83b6e0ddb4#64 ++ 0x200029b83b6e0ddb#64 ++ 0x77c7ff87ffe1fffd#64 ++ 0xf77c7ff87ffe1fff#64 : BitVec 256),
   (0x205945b85b6e2f82#64 ++ 0x9205945b85b6e2f8#64 ++ 0xbe79c7f87ffe3f8e#64 ++ 0xdbe79c7f87ffe3f8#64 : BitVec 256),
   (0x842c68dd8e3742d1#64 ++ 0x8842c68dd8e3742d#64 ++ 0xedfe78ff8e3fc3f7#64 ++ 0x7edfe78ff8e3fc3f#64 : BitVec 256),
   (0x92f780eef03bf400#64 ++ 0x792f780eef03bf40#64 ++ 0xc97f80fff03ffc07#64 ++ 0x9c97f80fff03ffc0#64 : BitVec 256),
   (0x71fff700001dbb60#64 ++ 0x071fff700001dbb6#64 ++ 0xf1ffff00003ffff7#64 ++ 0xff1ffff00003ffff#64 : BitVec 256),
   (0x0fbffe776d800000#64 ++ 0x00fbffe776d80000#64 ++ 0xfe7fffffffc00008#64 ++ 0x1fe7fffffffc0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [8, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00029b83b6e0ddb4 0x200029b83b6e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1 : W := mkw 0x0b93962261800000 0x00b9396226180000 0x1201870071c00008 0x01201870071c0000

def z2 : W := mkw 0x0fbffe776d800000 0x00fbffe776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z3 : W := mkw 0x205945b85b6e2f82 0x9205945b85b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z4 : W := mkw 0x71d397000008b920 0x071d397000008b92 0x1001870000003c00 0x81001870000003c0

def z5 : W := mkw 0x71fff700001dbb60 0x071fff700001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z6 : W := mkw 0x92f780eef03bf400 0x792f780eef03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z7 : W := mkw 0x0200002270000400 0x7020000227000040 0x0000000070000000 0x0000000007000000

def z8 : W := mkw 0x842c68dd8e3742d1 0x8842c68dd8e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z9 : W := mkw 0x205105a8516a2d02 0x1205105a8516a2d0 0x9a7987f871fe3c0e 0x99a7987f871fe3c0

def z10 : W := mkw 0x71ffe400001db240 0x071ffe400001db24 0xc17f8000003ffc07 0x9c17f8000003ffc0

def z11 : W := mkw 0x001bdfb3ffe0ddb4 0x2001bdfb3ffe0ddb 0xffffffffffe1fffd 0xfffffffffffe1fff

def z12 : W := mkw 0x21fff700000c2b00 0x021fff700000c2b0 0xf07fff00003e3f86 0xdf07fff00003e3f8

def z13 : W := mkw 0x005100a8502a2400 0x1005100a8502a240 0x887980f8703e3c06 0x9887980f8703e3c0

def z14 : W := mkw 0xb2ffc5fefb7fff82 0xfb2ffc5fefb7fff8 0xff7fc7ffffffff8f 0xdff7fc7ffffffff8

def z15 : W := mkw 0x0002930000009920 0x0000293000000992 0x71c7ff000021fff5 0xf71c7ff000021fff

def z16 : W := mkw 0x71ffff83b6fdfff4 0x271ffff83b6fdfff 0xf7ffff87ffffffff 0xff7ffff87fffffff

def z17 : W := mkw 0x92f788eff63bf490 0x792f788eff63bf49 0xedfff8fffe3ffff7 0xfedfff8fffe3ffff

def z18 : W := mkw 0x042c68550c000000 0x0042c68550c00000 0xec7e78ff8e000000 0x1ec7e78ff8e00000

def z19 : W := mkw 0x20400188126e2f82 0x920400188126e2f8 0x00000000003e3f86 0xc00000000003e3f8

def z20 : W := mkw 0x0108760000000000 0x0010876000000000 0x30007f0000000000 0x030007f000000000

def z21 : W := mkw 0xa05945b8db7f6fd3 0x9a05945b8db7f6fd 0xbff9c7f87fffffff 0xfbff9c7f87ffffff

def z22 : W := mkw 0x8400084584004011 0x0840008458400401 0x0000000780000000 0x0000000078000000

def z23 : W := mkw 0x842efbdd8e37dbf1 0x8842efbdd8e37dbf 0xfdffffff8e3ffff7 0xffdffffff8e3ffff

def z24 : W := mkw 0x20594500000c2b00 0x020594500000c2b0 0xb079c700003e3f86 0xdb079c700003e3f8

def z25 : W := mkw 0x71fff7b85b7fbfe2 0x971fff7b85b7fbfe 0xfffffff87fffffff 0xffffffff87ffffff

def z26 : W := mkw 0x30ffc500001dbb00 0x030ffc500001dbb0 0xf17fc700003fff87 0xdf17fc700003fff8

def z27 : W := mkw 0x205945100b4c2b82 0x8205945100b4c2b8 0xb679c7000ffe3f8e 0xdb679c7000ffe3f8

def z28 : W := mkw 0x040868110e0402d1 0x8040868110e0402d 0x248078000e0003f0 0x6248078000e0003f

def z29 : W := mkw 0x12d380227008b400 0x712d380227008b40 0x0001800070003c00 0x80001800070003c0

def z30 : W := mkw 0x0000018012600d80 0x00000018012600d8 0x3641c7807fe03f8c 0xd3641c7807fe03f8

def z31 : W := mkw 0x20594438490e2202 0x920594438490e220 0x88380078001e0002 0x088380078001e000

def z32 : W := mkw 0x001944b85b620482 0x9001944b85b62048 0xbe79c7f87fc00008 0x1be79c7f87fc0000

def z33 : W := mkw 0x00029b03a6c0d9b4 0x200029b03a6c0d9b 0x77867f078fc1c3f9 0x677867f078fc1c3f

def z34 : W := mkw 0x30ffc5b85b7fbf82 0x930ffc5b85b7fbf8 0xff7fc7f87fffff8f 0xdff7fc7f87fffff8

def z35 : W := mkw 0x0e0008f7ffe04494 0x20e0008f7ffe0449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z36 : W := mkw 0x205bd7b85b6ebfa2 0x9205bd7b85b6ebfa 0xfffffff87fffffff 0xffffffff87ffffff

def z37 : W := mkw 0x0e0008776d800000 0x00e0008776d80000 0x0e0000ffffc00008 0x00e0000ffffc0000

def z38 : W := mkw 0x042efbd7bee0ddb4 0x2042efbd7bee0ddb 0xffffffffffe1fffd 0xfffffffffffe1fff

def z39 : W := mkw 0x862c68fffe3746d1 0xf862c68fffe3746d 0xedfe78fffe3fc3f7 0x7edfe78fffe3fc3f

def z40 : W := mkw 0x0019443049000000 0x0001944304900000 0x8838007800000000 0x0883800780000000

def z41 : W := mkw 0x0002800230009400 0x2000280023000940 0x0001800070003c00 0x80001800070003c0

def z42 : W := mkw 0xf3fff76c401fbb60 0x5f3fff76c401fbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z43 : W := mkw 0x70429b83b6fdfff4 0x270429b83b6fdfff 0x77c7ff87ffffffff 0xf77c7ff87fffffff

def z44 : W := mkw 0x0d087e110d800000 0x00d087e110d80000 0x36007f000fc00008 0x036007f000fc0000

def z45 : W := mkw 0x2051042041082002 0x1205104204108200 0x0000000000000000 0x0000000000000000

def z46 : W := mkw 0x842c68dfbef746d5 0xa842c68dfbef746d 0xeffe78ffffffc3ff 0x7effe78ffffffc3f

def z47 : W := mkw 0x20594538594e2f02 0x920594538594e2f0 0x9a39877871de3c0a 0x89a39877871de3c0

def z48 : W := mkw 0x0fbfff776fc009b4 0x00fbfff776fc009b 0xfeffffffffc003f8 0x7feffffffffc003f

def z49 : W := mkw 0x842428dd8e3340d1 0x8842428dd8e3340d 0x4d8638ff8e01c071 0x24d8638ff8e01c07

def z50 : W := mkw 0x71d39f83b6e8fdb4 0x271d39f83b6e8fdb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z51 : W := mkw 0x10f780000019b000 0x010f780000019b00 0xc17f8000003ffc07 0x9c17f8000003ffc0

def z52 : W := mkw 0xf3fff7eef03fff60 0x7f3fff7eef03fff6 0xf9fffffff03ffff7 0xff9fffffff03ffff

def z53 : W := mkw 0x0d2c7e550d800000 0x00d2c7e550d80000 0xfe7e7fff8fc00008 0x1fe7e7fff8fc0000

def z54 : W := mkw 0x7ffff774491dbb60 0x07ffff774491dbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z55 : W := mkw 0x042c605408000000 0x0042c60540800000 0x8838007800000000 0x0883800780000000

def z56 : W := mkw 0x10f793000019b920 0x010f793000019b92 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z57 : W := mkw 0x92f79beff6fbfdb4 0x792f79beff6fbfdb 0xffffffffffffffff 0xffffffffffffffff

def z58 : W := mkw 0x842428cd84334051 0x0842428cd8433405 0xc9fe38ff803fc077 0x3c9fe38ff803fc07

def z59 : W := mkw 0x001945b05b600d80 0x0001945b05b600d8 0xbe79c7f87fe03f8c 0xdbe79c7f87fe03f8

def z60 : W := mkw 0x0fa6ba4724800000 0x00fa6ba472480000 0x4006380780000000 0x0400638078000000

def z61 : W := mkw 0x042c68550c150240 0x0042c68550c15024 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z62 : W := mkw 0x7fffff776d9dbb60 0x07fffff776d9dbb6 0xffffffffffffffff 0xffffffffffffffff

def z63 : W := mkw 0x200845100b440b82 0x8200845100b440b8 0x360047000fc00388 0x4360047000fc0038

def z64 : W := mkw 0x92a68046a011d000 0x692a68046a011d00 0x410600078001c001 0x0410600078001c00

def z65 : W := mkw 0x8000000800170241 0x8800000080017024 0x00000000001e0002 0x000000000001e000

def z66 : W := mkw 0x92f7806e601b2000 0x592f7806e601b200 0xc87f80fff01e0002 0x1c87f80fff01e000

def z67 : W := mkw 0x0fbd647449000000 0x00fbd64744900000 0x8838007800000000 0x0883800780000000

def z68 : W := mkw 0x0fbffe77ed80d034 0x20fbffe77ed80d03 0xffffffffffc1c079 0x3ffffffffffc1c07

def z69 : W := mkw 0x0fbd647449000000 0x00fbd64744900000 0xbe79c7f87fc00008 0x1be79c7f87fc0000

def z70 : W := mkw 0x71fd6400001d2240 0x071fd6400001d224 0x80380000001e0002 0x080380000001e000

def z71 : W := mkw 0x12d3932270c8bd24 0x712d3932270c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z72 : W := mkw 0x00001b0106c009b4 0x000001b0106c009b 0x36807f000fc003f8 0x636807f000fc003f

def z73 : W := mkw 0x11fff6000019b000 0x011fff6000019b00 0xf17fff00003ffc07 0x9f17fff00003ffc0

def z74 : W := mkw 0x92f78046a019f000 0x692f78046a019f00 0xc17f8007803ffc07 0x9c17f8007803ffc0

def z75 : W := mkw 0x802c60cc80374240 0x0802c60cc8037424 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z76 : W := mkw 0x0b9bd63269800000 0x00b9bd6326980000 0xbe79c7f87fc00008 0x1be79c7f87fc0000

def z77 : W := mkw 0x02b79a6764800000 0x002b79a676480000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z78 : W := mkw 0x002c600000150240 0x0002c60000015024 0xe1fe7800003fc3f7 0x7e1fe7800003fc3f

def z79 : W := mkw 0x00029a03a480d034 0x200029a03a480d03 0x418638078001c071 0x2418638078001c07

def z80 : W := mkw 0x0000008010200400 0x0000000801020040 0x0041808070203c04 0x90041808070203c0

def z81 : W := mkw 0x2fffffff7fee2f82 0x92fffffff7fee2f8 0xfe7ffffffffe3f8e 0xdfe7ffffffffe3f8

def z82 : W := mkw 0x01bff60000000000 0x001bff6000000000 0xf07fff0000000000 0x1f07fff000000000

def z83 : W := mkw 0x205bdf83b6ecffb4 0x2205bdf83b6ecffb 0xf7ffff87ffffffff 0xff7ffff87fffffff

def z84 : W := mkw 0x1ffffe776d99b000 0x01ffffe776d99b00 0xff7ffffffffffc0f 0x9ff7ffffffffffc0

def z85 : W := mkw 0x900000008011d000 0x6900000008011d00 0x010000000001c001 0x0010000000001c00

def z86 : W := mkw 0x0e00084724800000 0x00e0008472480000 0x0000000780000000 0x0000000078000000

def z87 : W := mkw 0x71fd6438491f2242 0x971fd6438491f224 0x88380078001e0002 0x088380078001e000

def z88 : W := mkw 0x82000046a0004000 0x682000046a000400 0x0000000780000000 0x0000000078000000

def z89 : W := mkw 0x000adb9bbee6dfb4 0xa000adb9bbee6dfb 0xffffffffffffffff 0xffffffffffffffff

def z90 : W := mkw 0x0000098196604d90 0x00000098196604d9 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z91 : W := mkw 0xa47d6dfddf7f6fd3 0x9a47d6dfddf7f6fd 0xffffffffffffffff 0xffffffffffffffff

def z92 : W := mkw 0x61597700000c2b60 0x061597700000c2b6 0xb0f9ff00003e3ff6 0xfb0f9ff00003e3ff

def z93 : W := mkw 0x96ffe8fffe3ff6d1 0xf96ffe8fffe3ff6d 0xedfff8fffe3ffff7 0xfedfff8fffe3ffff

def z94 : W := mkw 0x92f500ec503b2400 0x592f500ec503b240 0x887980f8703e3c06 0x9887980f8703e3c0

def z95 : W := mkw 0x92ffc4fef93bf400 0x792ffc4fef93bf40 0xff7fc7fffffffc0f 0x9ff7fc7fffffffc0

def z96 : W := mkw 0x00b7800000000000 0x000b780000000000 0xc07f800000000000 0x1c07f80000000000

def z97 : W := mkw 0x2000050001400902 0x0200005000140090 0x1200070001c00008 0x01200070001c0000

def z98 : W := mkw 0xf5ffffdd8e3ffbf1 0x8f5ffffdd8e3ffbf 0xfdffffff8e3ffff7 0xffdffffff8e3ffff

def z99 : W := mkw 0x92f7806c401bb000 0x592f7806c401bb00 0xc97f8078003ffc07 0x9c97f8078003ffc0

def z100 : W := mkw 0x00028082b020d400 0x200028082b020d40 0x41478087f021fc05 0x941478087f021fc0

def z101 : W := mkw 0x70594500001dbb60 0x070594500001dbb6 0xb1f9c700003ffff7 0xfb1f9c700003ffff

def z102 : W := mkw 0x0000008802260280 0x8000000880226028 0x00000000003e0386 0x400000000003e038

def z103 : W := mkw 0x104000001008b400 0x7104000001008b40 0x0000000000003c00 0x80000000000003c0

def z104 : W := mkw 0x000840100a040280 0x8000840100a04028 0x240040000e000380 0x4240040000e00038

def z105 : W := mkw 0x0008600000040240 0x0000860000004024 0x20807800000003f0 0x620807800000003f

def z106 : W := mkw 0x8424284584114051 0x0842428458411405 0x418638078001c071 0x2418638078001c07

def z107 : W := mkw 0x7bd397226188b920 0x07bd397226188b92 0x1201870071c03c08 0x81201870071c03c0

def z108 : W := mkw 0x705945b85b7fbfe2 0x9705945b85b7fbfe 0xbff9c7f87fffffff 0xfbff9c7f87ffffff

def z109 : W := mkw 0x820000eef0224400 0x7820000eef022440 0x080000fff0000000 0x0080000fff000000

def z110 : W := mkw 0x96fd68fdce3f62d1 0xd96fd68fdce3f62d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z111 : W := mkw 0xf5ffff45841dfb71 0x0f5ffff45841dfb7 0xf1ffff07803ffff7 0xff1ffff07803ffff

def z112 : W := mkw 0xf3fd646c401f2240 0x5f3fd646c401f224 0x88380078001e0002 0x088380078001e000

def z113 : W := mkw 0xa25945fefb6e6f82 0xfa25945fefb6e6f8 0xbe79c7fffffe3f8e 0xdbe79c7fffffe3f8

def z114 : W := mkw 0x0fbffff7ffe0ddb4 0x20fbffff7ffe0ddb 0xffffffffffe1fffd 0xfffffffffffe1fff

def z115 : W := mkw 0x0008401808060200 0x8000840180806020 0x88380078001e0002 0x088380078001e000

def z116 : W := mkw 0x0fbffeff6fa60280 0x80fbffeff6fa6028 0xfe7ffffffffe038e 0x5fe7ffffffffe038

def z117 : W := mkw 0x0002938232e09da4 0x20002938232e09da 0x3641c7807fe03f8c 0xd3641c7807fe03f8

def z118 : W := mkw 0x6108770000040b60 0x06108770000040b6 0x30807f00000003f0 0x630807f00000003f

def z119 : W := mkw 0x610aff83b6e4dff4 0x2610aff83b6e4dff 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z120 : W := mkw 0x002c60980a3702c0 0x8002c60980a3702c 0xedfe78f80e3fc3f7 0x7edfe78f80e3fc3f

def z121 : W := mkw 0x24086d110f440bd3 0x824086d110f440bd 0x36807f000fc003f8 0x636807f000fc003f

def z122 : W := mkw 0x61087f0106c40bf4 0x061087f0106c40bf 0x36807f000fc003f8 0x636807f000fc003f

def z123 : W := mkw 0x802400cc80334000 0x0802400cc8033400 0xc97e00ff803fc007 0x1c97e00ff803fc00

def z124 : W := mkw 0x9ffffefffdbbf400 0x79ffffefffdbbf40 0xff7ffffffffffc0f 0x9ff7ffffffffffc0

def z125 : W := mkw 0x205945384b4e2b82 0x9205945384b4e2b8 0xbe3847780fde038a 0x4be3847780fde038

def z126 : W := mkw 0x0051000000082000 0x0005100000008200 0x80798000003e3c06 0x980798000003e3c0

def z127 : W := mkw 0x90400188927bfdb4 0x790400188927bfdb 0x01800000003ffff7 0xe01800000003ffff

def z128 : W := mkw 0x2e594dff7fee2f82 0x92e594dff7fee2f8 0xbe79c7fffffe3f8e 0xdbe79c7fffffe3f8

def z129 : W := mkw 0x000840980a260280 0x8000840980a26028 0xac7840f80e3e0386 0x5ac7840f80e3e038

def z130 : W := mkw 0x20594520514c2f02 0x120594520514c2f0 0xb279c70071fe3f8e 0xdb279c70071fe3f8

def z131 : W := mkw 0x00029a0324800000 0x000029a032480000 0x7647ff87ffc00008 0x17647ff87ffc0000

def z132 : W := mkw 0x842c69dd9e77dff5 0xa842c69dd9e77dff 0xedfe78ff8e3ffff7 0xfedfe78ff8e3ffff

def z133 : W := mkw 0x0fbd6c776d800000 0x00fbd6c776d80000 0x8e3800ffffc00008 0x08e3800ffffc0000

def z134 : W := mkw 0x0000008080204000 0x0000000808020400 0x414600878021c005 0x1414600878021c00

def z135 : W := mkw 0x51a6b20000119060 0x051a6b2000011906 0x418638000001c071 0x2418638000001c07

def z136 : W := mkw 0x0000088186204090 0x0000008818620409 0x65c678878e21c3f5 0x765c678878e21c3f

def z137 : W := mkw 0x0002930230c09d24 0x20002930230c09d2 0x1201870071c03c08 0x81201870071c03c0

def z138 : W := mkw 0x2053972271c8bd26 0x32053972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z139 : W := mkw 0x205bdfbbffeeffb6 0xb205bdfbbffeeffb 0xffffffffffffffff 0xffffffffffffffff

def z140 : W := mkw 0x6108640000040240 0x0610864000004024 0x0000000000000000 0x0000000000000000

def z141 : W := mkw 0x205944b8592e2602 0x9205944b8592e260 0x887980f8703e3c06 0x9887980f8703e3c0

def z142 : W := mkw 0x90400088903bf400 0x790400088903bf40 0x01000000003ffc07 0x801000000003ffc0

def z143 : W := mkw 0x90400008001b2000 0x590400008001b200 0x00000000001e0002 0x000000000001e000

def z144 : W := mkw 0x20085f110fc40bb6 0x820085f110fc40bb 0x36807f000fc003f8 0x636807f000fc003f

def z145 : W := mkw 0x71fff7a8503fbf60 0x171fff7a8503fbf6 0xf9fffff8703ffff7 0xff9fffff8703ffff

def z146 : W := mkw 0xf0400188823ffbf1 0x8f0400188823ffbf 0x01800000003ffff7 0xe01800000003ffff

def z147 : W := mkw 0x00000883b6e04494 0x200000883b6e0449 0x06000087ffc00008 0x006000087ffc0000

def z148 : W := mkw 0x80000088823742d1 0x880000088823742d 0x01800000003fc3f7 0x601800000003fc3f

def z149 : W := mkw 0x96ffe8fffc3bf400 0x796ffe8fffc3bf40 0xed7ff8fffe3ffc07 0x9ed7ff8fffe3ffc0

def z150 : W := mkw 0x8d2c7edd8fb742d1 0x88d2c7edd8fb742d 0xfffe7fff8fffc3ff 0x7fffe7fff8fffc3f

def z151 : W := mkw 0x000848998e264290 0x8000848998e26429 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z152 : W := mkw 0x800001889277dff5 0xa800001889277dff 0x01800000003ffff7 0xe01800000003ffff

def z153 : W := mkw 0x842efbdfbef7dff5 0xa842efbdfbef7dff 0xffffffffffffffff 0xffffffffffffffff

def z154 : W := mkw 0x5fa6ba4724919060 0x05fa6ba472491906 0x418638078001c071 0x2418638078001c07

def z155 : W := mkw 0x842c68dd8e3742d1 0x8842c68dd8e3742d 0x8c3800ff8e1e0002 0x08c3800ff8e1e000

def z156 : W := mkw 0x93fff6eef03bf400 0x793fff6eef03bf40 0xf97ffffff03ffc07 0x9f97ffffff03ffc0

def z157 : W := mkw 0x0c0008110d800000 0x00c0008110d80000 0x060000000fc00008 0x0060000000fc0000

def z158 : W := mkw 0x51a6b30000119960 0x051a6b3000011996 0x71c7ff000021fff5 0xf71c7ff000021fff

def z159 : W := mkw 0x000841981a660f80 0x8000841981a660f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z160 : W := mkw 0x02b7806660000000 0x002b780666000000 0xc87f80fff0000000 0x1c87f80fff000000

def z161 : W := mkw 0x92f5006c401b2000 0x592f5006c401b200 0x88380078001e0002 0x088380078001e000

def z162 : W := mkw 0x00001b83b6e04db4 0x200001b83b6e04db 0x36807f87ffc003f8 0x636807f87ffc003f

def z163 : W := mkw 0x2040010010482d02 0x12040010010482d0 0x0000000000003c00 0x80000000000003c0

def z164 : W := mkw 0x9bf796eef1bbf400 0x79bf796eef1bbf40 0xdb7f87fff1fffc0f 0x9db7f87fff1fffc0

def z165 : W := mkw 0x9fa6ba47a491d000 0x69fa6ba47a491d00 0x410638078001c001 0x0410638078001c00

def z166 : W := mkw 0x80269bcfb6f3ddb4 0x280269bcfb6f3ddb 0xffffffffffffffff 0xffffffffffffffff

def z167 : W := mkw 0x205bdfbb7fee2f82 0x9205bdfbb7fee2f8 0xfe7ffffffffe3f8e 0xdfe7ffffffffe3f8

def z168 : W := mkw 0x6d087f110d840b60 0x06d087f110d840b6 0x36807f000fc003f8 0x636807f000fc003f

def z169 : W := mkw 0x840008dd8e224091 0x8840008dd8e22409 0x0c0000ff8e000000 0x00c0000ff8e00000

def z170 : W := mkw 0x000001809260ddb4 0x2000001809260ddb 0x018000000021fff5 0xe018000000021fff

def z171 : W := mkw 0x842c605c08170241 0x8842c605c0817024 0x88380078001e0002 0x088380078001e000

def z172 : W := mkw 0x02a6804620000000 0x002a680462000000 0x4006000780000000 0x0400600078000000

def z173 : W := mkw 0x802400cc823742d1 0x8802400cc823742d 0xc9fe00ff803fc3f7 0x7c9fe00ff803fc3f

def z174 : W := mkw 0x0011002040000000 0x0001100204000000 0x887980f870000000 0x1887980f87000000

def z175 : W := mkw 0x0193960000000000 0x0019396000000000 0x1001870000000000 0x0100187000000000

def z176 : W := mkw 0x71487700001dbb60 0x071487700001dbb6 0x31807f00003ffff7 0xe31807f00003ffff

def z177 : W := mkw 0x042c68110e1502d1 0x8042c68110e1502d 0xe5fe78000e3fc3f7 0x7e5fe78000e3fc3f

def z178 : W := mkw 0x205bd7ba7beebfa6 0xb205bd7ba7beebfa 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z179 : W := mkw 0x0e029bf7ffe0ddb4 0x20e029bf7ffe0ddb 0x7fc7ffffffe1fffd 0xf7fc7ffffffe1fff

def z180 : W := mkw 0x70400100001dbb60 0x070400100001dbb6 0x01800000003ffff7 0xe01800000003ffff

def z181 : W := mkw 0x000000b85b620482 0x9000000b85b62048 0x0e0000f87fc00008 0x00e0000f87fc0000

def z182 : W := mkw 0x96f788fffe3bf491 0xf96f788fffe3bf49 0xcd7f80fffe3ffc07 0x9cd7f80fffe3ffc0

def z183 : W := mkw 0x20594580126c2f80 0x020594580126c2f8 0xb679c7807ffe3f8e 0xdb679c7807ffe3f8

def z184 : W := mkw 0x7ffffe776d9d2240 0x07ffffe776d9d224 0xfe7fffffffde000a 0x1fe7fffffffde000

def z185 : W := mkw 0x71fff70230ddbf64 0x271fff70230ddbf6 0xf3ffff0071ffffff 0xff3ffff0071fffff

def z186 : W := mkw 0x201945304b440b82 0x8201945304b440b8 0xbe79c7f87fc00388 0x5be79c7f87fc0038

def z187 : W := mkw 0x0fbffe776d950240 0x00fbffe776d95024 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z188 : W := mkw 0x10d380000008b000 0x010d380000008b00 0x0001800000003c00 0x80001800000003c0

def z189 : W := mkw 0xa47ffffffffffff7 0xba47ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z190 : W := mkw 0xa42c6ddd8f774bd3 0x8a42c6ddd8f774bd 0xfffe7fff8fffc3ff 0x7fffe7fff8fffc3f

def z191 : W := mkw 0x802680ceb033d400 0x2802680ceb033d40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z192 : W := mkw 0x0002920000000000 0x0000292000000000 0x7047ff0000000000 0x17047ff000000000

def z193 : W := mkw 0x000008bbffe24496 0xb000008bbffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z194 : W := mkw 0x51a6ba03a491d074 0x251a6ba03a491d07 0x418638078001c071 0x2418638078001c07

def z195 : W := mkw 0x802408cd86334090 0x0802408cd8633409 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z196 : W := mkw 0x20594530490c2b00 0x020594530490c2b0 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z197 : W := mkw 0xa47d647c491f2243 0x9a47d647c491f224 0x88380078001e0002 0x088380078001e000

def z198 : W := mkw 0x0e00007449000000 0x00e0000744900000 0x0800007800000000 0x0080000780000000

def z199 : W := mkw 0x2008441009040202 0x8200844100904020 0x0000000000000000 0x0000000000000000

def z200 : W := mkw 0x205944b84b2e2282 0x9205944b84b2e228 0xac7840f80e3e0386 0x5ac7840f80e3e038

def z201 : W := mkw 0x040008550c000000 0x0040008550c00000 0x0c0000ff8e000000 0x00c0000ff8e00000

def z202 : W := mkw 0x0e194c776d800000 0x00e194c776d80000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z203 : W := mkw 0x807500ecd03b6400 0x1807500ecd03b640 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z204 : W := mkw 0x706c6100001dbb60 0x0706c6100001dbb6 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z205 : W := mkw 0x8426ba47a491d075 0x28426ba47a491d07 0x418638078001c071 0x2418638078001c07

def z206 : W := mkw 0xbfffffffffffff82 0xfbfffffffffffff8 0xff7fffffffffff8f 0xdff7fffffffffff8

def z207 : W := mkw 0x12f780667008b400 0x712f780667008b40 0xc87f80fff0003c00 0x9c87f80fff0003c0

def z208 : W := mkw 0x0d0aff93bfe0ddb4 0x20d0aff93bfe0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z209 : W := mkw 0x847d68fdde3f66d1 0x9847d68fdde3f66d 0xedfff8fffe3ffff7 0xfedfff8fffe3ffff

def z210 : W := mkw 0xf1fff788823ffbf1 0x8f1fff788823ffbf 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z211 : W := mkw 0x207d6500001d2b40 0x0207d6500001d2b4 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z212 : W := mkw 0x00028883b620d490 0x200028883b620d49 0x65c7f887fe21fff5 0xf65c7f887fe21fff

def z213 : W := mkw 0x9ff7baeff4bbf400 0x79ff7baeff4bbf40 0xc97fb8fff03ffc07 0x9c97fb8fff03ffc0

def z214 : W := mkw 0x0fbffeff7fe20482 0x90fbffeff7fe2048 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z215 : W := mkw 0x0400280104000051 0x0040028010400005 0x0080380000000070 0x2008038000000007

def z216 : W := mkw 0x207d65b85b7f2fc2 0x9207d65b85b7f2fc 0xfffffff87fffffff 0xffffffff87ffffff

def z217 : W := mkw 0x040008110e000091 0x8040008110e00009 0x040000000e000000 0x0040000000e00000

def z218 : W := mkw 0x71dbf700000cbb60 0x071dbf700000cbb6 0x3081ff0000003ff0 0xe3081ff0000003ff

def z219 : W := mkw 0x20400188926effb6 0xb20400188926effb 0x01800000003ffff7 0xe01800000003ffff

def z220 : W := mkw 0x0d087e110f8402d1 0x80d087e110f8402d 0x36807f000fc003f8 0x636807f000fc003f

def z221 : W := mkw 0x2051052051482d02 0x12051052051482d0 0x1201870071c03c08 0x81201870071c03c0

def z222 : W := mkw 0x205945b85b6e2f82 0x9205945b85b6e2f8 0x88380078003e3f86 0xc88380078003e3f8

def z223 : W := mkw 0x0d08641009000000 0x00d0864100900000 0x0000000000000000 0x0000000000000000

def z224 : W := mkw 0x0fbffff77fe00d80 0x00fbffff77fe00d8 0xfe7fffffffe03f8c 0xdfe7fffffffe03f8

def z225 : W := mkw 0x00001b8196e0ddb4 0x200001b8196e0ddb 0x37807f000fe1fffd 0xe37807f000fe1fff

def z226 : W := mkw 0x0e029a776d800000 0x00e029a776d80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z227 : W := mkw 0x0000003849020002 0x9000000384902000 0x0800007800000000 0x0080000780000000

def z228 : W := mkw 0xa0400188927f6fd3 0x9a0400188927f6fd 0x01800000003ffff7 0xe01800000003ffff

def z229 : W := mkw 0x200845980b660b82 0x8200845980b660b8 0xbe7847f80ffe038e 0x5be7847f80ffe038

def z230 : W := mkw 0x5000000000119060 0x0500000000011906 0x018000000001c071 0x2018000000001c07

def z231 : W := mkw 0x0fbffe776f8402d1 0x80fbffe776f8402d 0xfeffffffffc003f8 0x7feffffffffc003f

def z232 : W := mkw 0x8fbffeffefb742d1 0x88fbffeffefb742d 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z233 : W := mkw 0x92a69a47a491d034 0x692a69a47a491d03 0x418638078001c071 0x2418638078001c07

def z234 : W := mkw 0x842c60dc88374241 0x8842c60dc8837424 0xc97e00ff803fc007 0x1c97e00ff803fc00

def z235 : W := mkw 0x86bfe8ffee3742d1 0x886bfe8ffee3742d 0xedfff8fffe3fc3f7 0x7edfff8fffe3fc3f

def z236 : W := mkw 0x01a6b20000000000 0x001a6b2000000000 0x4006380000000000 0x0400638000000000

def z237 : W := mkw 0x0bbff62261800000 0x00bbff6226180000 0xf27fff0071c00008 0x1f27fff0071c0000

def z238 : W := mkw 0x0f087e776d800000 0x00f087e776d80000 0x3e007fffffc00008 0x03e007fffffc0000

def z239 : W := mkw 0x00029a83a6a04090 0x000029a83a6a0409 0x77c7ff87ffe1c3fd 0x777c7ff87ffe1c3f

def z240 : W := mkw 0x860008fffe224491 0xf860008fffe22449 0x0c0000fffe000000 0x00c0000fffe00000

def z241 : W := mkw 0x0fbd6c754d000000 0x00fbd6c754d00000 0xec7e78ff8e000000 0x1ec7e78ff8e00000

def z242 : W := mkw 0x0200006660000000 0x0020000666000000 0x080000fff0000000 0x0080000fff000000

def z243 : W := mkw 0x8fa6ba47a4914051 0x08fa6ba47a491405 0x418638078001c071 0x2418638078001c07

def z244 : W := mkw 0x5fbffe776d919060 0x05fbffe776d91906 0xffffffffffc1c079 0x3ffffffffffc1c07

def z245 : W := mkw 0x0002930230c09d24 0x20002930230c09d2 0x73c7ff0071e1fffd 0xf73c7ff0071e1fff

def z246 : W := mkw 0x00001a0104800000 0x000001a010480000 0x36007f000fc00008 0x036007f000fc0000

def z247 : W := mkw 0x92f7806e701bb400 0x792f7806e701bb40 0x88398078701e3c02 0x888398078701e3c0

def z248 : W := mkw 0x92d380aaf03bf400 0x792d380aaf03bf40 0x01018000703ffc07 0x801018000703ffc0

def z249 : W := mkw 0x73fff766601dbb60 0x073fff766601dbb6 0xf9fffffff03ffff7 0xff9fffffff03ffff

def z250 : W := mkw 0x842c68558e1542d1 0x8842c68558e1542d 0x658678078e01c3f1 0x6658678078e01c3f

def z251 : W := mkw 0x247d6dfd5f6e2f82 0x9247d6dfd5f6e2f8 0xfe7ffffffffe3f8e 0xdfe7ffffffffe3f8

def z252 : W := mkw 0x94ffe8dd8e3ff2d1 0x894ffe8dd8e3ff2d 0xedfff8ff8e3ffff7 0xfedfff8ff8e3ffff

def z253 : W := mkw 0x820008eff6e24494 0x7820008eff6e2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z254 : W := mkw 0x2fffff776d8c2b00 0x02fffff776d8c2b0 0xfe7ffffffffe3f8e 0xdfe7ffffffffe3f8

def z255 : W := mkw 0x842c684584154251 0x0842c68458415425 0xe1fe7807803fc3f7 0x7e1fe7807803fc3f

def z256 : W := mkw 0x71fff7980a3fbbe0 0x871fff7980a3fbbe 0xfdfffff80e3ffff7 0xffdfffff80e3ffff

def z257 : W := mkw 0x90f780cc803bf000 0x090f780cc803bf00 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z258 : W := mkw 0x842c68dd8c334000 0x0842c68dd8c33400 0xed7e78ff8e3fc007 0x1ed7e78ff8e3fc00

def z259 : W := mkw 0xf3ffffeff6fffff4 0x7f3ffffeff6fffff 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0x2fffff777dc82d02 0x12fffff777dc82d0 0xfe7fffffffc03c08 0x9fe7fffffffc03c0

def z261 : W := mkw 0x043d6c754d000000 0x0043d6c754d00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z262 : W := mkw 0x0019443049000000 0x0001944304900000 0xbe79c7f87fc00008 0x1be79c7f87fc0000

def z263 : W := mkw 0x906400cc903bf400 0x7906400cc903bf40 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z264 : W := mkw 0x0000010002400980 0x0000001000240098 0x360047000fc00388 0x4360047000fc0038

def z265 : W := mkw 0x02bfc47669000000 0x002bfc4766900000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z266 : W := mkw 0x005940b85a2e2680 0x9005940b85a2e268 0xac79c0f87e3e3f86 0xdac79c0f87e3e3f8

def z267 : W := mkw 0x20400008000e2202 0x920400008000e220 0x00000000001e0002 0x000000000001e000

def z268 : W := mkw 0x205bd700000cbb20 0x0205bd700000cbb2 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z269 : W := mkw 0x71d3970230c8bd24 0x271d3970230c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z270 : W := mkw 0x04087b110ec40bf5 0x804087b110ec40bf 0x36807f000fc003f8 0x636807f000fc003f

def z271 : W := mkw 0x00029b0326c009b4 0x000029b0326c009b 0x76c7ff87ffc003f8 0x776c7ff87ffc003f

def z272 : W := mkw 0x0000008082204090 0x0000000808220409 0x018000000021c3f5 0x6018000000021c3f

def z273 : W := mkw 0x0000000230c00404 0x20000000230c0040 0x0200000071c00008 0x00200000071c0000

def z274 : W := mkw 0x20400100000c2b00 0x020400100000c2b0 0x00000000003e3f86 0xc00000000003e3f8

def z275 : W := mkw 0x104000000019b000 0x0104000000019b00 0x01000000003ffc07 0x801000000003ffc0

def z276 : W := mkw 0x84029bdfbee2ddb5 0xa84029bdfbee2ddb 0x7fc7ffffffe1fffd 0xf7fc7ffffffe1fff

def z277 : W := mkw 0xb2f781eef27fff82 0xfb2f781eef27fff8 0xc97f80fff03fff87 0xdc97f80fff03fff8

def z278 : W := mkw 0x00029382b2e0ddb4 0x200029382b2e0ddb 0x1381870071e1fffd 0xe1381870071e1fff

def z279 : W := mkw 0x2d597fb95fee2f82 0x92d597fb95fee2f8 0xbe79fff87ffe3f8e 0xdbe79fff87ffe3f8

def z280 : W := mkw 0x8024004c00130000 0x08024004c0013000 0x88380078001e0002 0x088380078001e000

def z281 : W := mkw 0x0000008812620482 0x9000000881262048 0x0000000000000000 0x0000000000000000

def z282 : W := mkw 0x842c60dc0a3702c1 0x8842c60dc0a3702c 0xac7840f80e3e0386 0x5ac7840f80e3e038

def z283 : W := mkw 0x00001a0104800034 0x000001a010480003 0x0080380000000070 0x2008038000000007

def z284 : W := mkw 0x90f78088903bf400 0x790f78088903bf40 0xc17f8000003ffc07 0x9c17f8000003ffc0

def z285 : W := mkw 0x7fffff776d88b920 0x07fffff776d88b92 0xfe7fffffffc03c08 0x9fe7fffffffc03c0

def z286 : W := mkw 0x610af70000049b60 0x0610af70000049b6 0x71c7ff000021fff5 0xf71c7ff000021fff

def z287 : W := mkw 0x800000cc80224000 0x0800000cc8022400 0x080000ff80000000 0x0080000ff8000000

def z288 : W := mkw 0x71fff738491fbb62 0x971fff738491fbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z289 : W := mkw 0xf46c69dd8e3ffbf1 0x8f46c69dd8e3ffbf 0xedfe78ff8e3ffff7 0xfedfe78ff8e3ffff

def z290 : W := mkw 0x8fbffe77ed914051 0x08fbffe77ed91405 0xffffffffffc1c079 0x3ffffffffffc1c07

def z291 : W := mkw 0x00029b83b6e0ddb4 0x200029b83b6e0ddb 0x16018787ffc03c08 0x816018787ffc03c0

def z292 : W := mkw 0xf1fff7cc803ffb60 0x0f1fff7cc803ffb6 0xf9ffffff803ffff7 0xff9ffffff803ffff

def z293 : W := mkw 0x000840b85b660682 0x9000840b85b66068 0xae7840f87ffe038e 0x5ae7840f87ffe038

def z294 : W := mkw 0x0d087f110fc009b4 0x00d087f110fc009b 0x36807f000fc003f8 0x636807f000fc003f

def z295 : W := mkw 0x840008dd8e224091 0x8840008dd8e22409 0x6dc678ff8e21c3f5 0x76dc678ff8e21c3f

def z296 : W := mkw 0x10a6800000119000 0x010a680000011900 0x410600000001c001 0x0410600000001c00

def z297 : W := mkw 0x0002920220800000 0x0000292022080000 0x1201870071c00008 0x01201870071c0000

def z298 : W := mkw 0x70400188127fbfe2 0x970400188127fbfe 0x01800000003ffff7 0xe01800000003ffff

def z299 : W := mkw 0x0000002051400402 0x1000000205140040 0x0200000071c00008 0x00200000071c0000

def z300 : W := mkw 0x205105b85b6a2d82 0x9205105b85b6a2d8 0x1e0187f87fc03c08 0x81e0187f87fc03c0

def z301 : W := mkw 0x00000100024009b4 0x000000100024009b 0x00800000000003f0 0x600800000000003f

def z302 : W := mkw 0x2ffffe7f6d8e2202 0x92ffffe7f6d8e220 0xfe7fffffffde000a 0x1fe7fffffffde000

def z303 : W := mkw 0x71fff600001db260 0x071fff600001db26 0xc1be3800001fc073 0x2c1be3800001fc07

def z304 : W := mkw 0xa47d6cfdcf3f62d3 0x9a47d6cfdcf3f62d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z305 : W := mkw 0x610877100b440be2 0x8610877100b440be 0x36807f000fc003f8 0x636807f000fc003f

def z306 : W := mkw 0x71fff780127dbfe0 0x071fff780127dbfe 0xf7ffff807fffffff 0xff7ffff807ffffff

def z307 : W := mkw 0x00028002a000d000 0x200028002a000d00 0x410600078001c001 0x0410600078001c00

def z308 : W := mkw 0x71fd6400001d2240 0x071fd6400001d224 0xe1fe7800003fc3f7 0x7e1fe7800003fc3f

def z309 : W := mkw 0x8000008890224400 0x7800000889022440 0x0000000000000000 0x0000000000000000

def z310 : W := mkw 0x00000983b6e04d94 0x200000983b6e04d9 0x3641c787ffe03f8c 0xd3641c787ffe03f8

def z311 : W := mkw 0x840008fddf624493 0x9840008fddf62449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z312 : W := mkw 0x0000008002200080 0x0000000800220008 0x244040800e200384 0x5244040800e20038

def z313 : W := mkw 0x0fbffef7efa04090 0x00fbffef7efa0409 0xffffffffffe1c3fd 0x7ffffffffffe1c3f

def z314 : W := mkw 0x02f780ee702a2400 0x102f780ee702a240 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z315 : W := mkw 0x0002930000009920 0x0000293000000992 0x1001870000003c00 0x81001870000003c0

def z316 : W := mkw 0x71fff730491dbb60 0x071fff730491dbb6 0xfffffff87fffffff 0xffffffff87ffffff

def z317 : W := mkw 0x00029b0106c099b4 0x000029b0106c099b 0x77c7ff000fe1fffd 0xf77c7ff000fe1fff

def z318 : W := mkw 0x0fbff67669800000 0x00fbff6766980000 0x9a39877871c00008 0x09a39877871c0000

def z319 : W := mkw 0x01bff63049000000 0x001bff6304900000 0xfe7ffff87fc00008 0x1fe7ffff87fc0000

def z320 : W := mkw 0x92a4004400110000 0x492a400440011000 0x0000000000000000 0x0000000000000000

def z321 : W := mkw 0xa47d65fc5b7f2fc3 0x9a47d65fc5b7f2fc 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z322 : W := mkw 0x71d39700001dbb60 0x071d39700001dbb6 0x11818700003ffff7 0xe11818700003ffff

def z323 : W := mkw 0x92a69bc7b6f1ddb4 0x692a69bc7b6f1ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z324 : W := mkw 0x65087f110e040bf1 0x865087f110e040bf 0x34807f000e0003f0 0x634807f000e0003f

def z325 : W := mkw 0x00029b83b6e0ddb4 0x200029b83b6e0ddb 0x418638078021fff5 0xe418638078021fff

def z326 : W := mkw 0xafffffffffff6fd3 0x9afffffffffff6fd 0xffffffffffffffff 0xffffffffffffffff

def z327 : W := mkw 0x000000a850220400 0x1000000a85022040 0x080000f870000000 0x0080000f87000000

def z328 : W := mkw 0x92f500ecc03b6000 0x592f500ecc03b600 0xc97e00ff803fc007 0x1c97e00ff803fc00

def z329 : W := mkw 0x0424284504000000 0x0042428450400000 0x4006380780000000 0x0400638078000000

def z330 : W := mkw 0x2fbfff776fc40b82 0x82fbfff776fc40b8 0xfe7fffffffc00388 0x5fe7fffffffc0038

def z331 : W := mkw 0x802c40dc8a374280 0x8802c40dc8a37428 0xed7e40ff8e3fc387 0x5ed7e40ff8e3fc38

def z332 : W := mkw 0x0000010000000900 0x0000001000000090 0x3041c70000203f84 0xd3041c70000203f8

def z333 : W := mkw 0x840008dfbee24495 0xa840008dfbee2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z334 : W := mkw 0x9ffffeffffbff6d1 0xf9ffffeffffbff6d 0xffffffffffffffff 0xffffffffffffffff

def z335 : W := mkw 0x0fbfff776d809920 0x00fbfff776d80992 0xffffffffffe1fffd 0xfffffffffffe1fff

def z336 : W := mkw 0x32dbc5ba7b6ebf82 0xf32dbc5ba7b6ebf8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z337 : W := mkw 0x0293802260000000 0x0029380226000000 0x0001800070000000 0x0000180007000000

def z338 : W := mkw 0x90429b8bb6fbfdb4 0x790429b8bb6fbfdb 0x77c7ff87ffffffff 0xf77c7ff87fffffff

def z339 : W := mkw 0x71fd7700001d2b60 0x071fd7700001d2b6 0xb0b87f00001e03f2 0x6b0b87f00001e03f

def z340 : W := mkw 0x71ffff0106ddbbf4 0x071ffff0106ddbbf 0xf7ffff000fffffff 0xff7ffff000ffffff

def z341 : W := mkw 0x8000008880334000 0x0800000888033400 0x01000000003fc007 0x001000000003fc00

def z342 : W := mkw 0x00000000020402d1 0x800000000020402d 0x00800000000003f0 0x600800000000003f

def z343 : W := mkw 0x00539babf6eafdb4 0x300539babf6eafdb 0xffffffffffffffff 0xffffffffffffffff

def z344 : W := mkw 0xb0400188927fff82 0xfb0400188927fff8 0x01000000003fff87 0xc01000000003fff8

def z345 : W := mkw 0x2051050000082900 0x0205105000008290 0x1001870000003c00 0x81001870000003c0

def z346 : W := mkw 0x71fff720515dbf62 0x171fff720515dbf6 0xf3ffff0071ffffff 0xff3ffff0071fffff

def z347 : W := mkw 0x820000fefb624482 0xf820000fefb62448 0x0e0000ffffc00008 0x00e0000ffffc0000

def z348 : W := mkw 0x73d397227008bd20 0x773d397227008bd2 0x1001870070003c00 0x81001870070003c0

def z349 : W := mkw 0x0000080106c00094 0x00000080106c0009 0x060000000fc00008 0x0060000000fc0000

def z350 : W := mkw 0x000001b85b620d82 0x9000001b85b620d8 0x3e41c7f87fe03f8c 0xd3e41c7f87fe03f8

def z351 : W := mkw 0x002ef30000159b60 0x0002ef30000159b6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z352 : W := mkw 0x9ef788fffdbbf400 0x79ef788fffdbbf40 0xcf7f80fffffffc0f 0x9cf7f80fffffffc0

def z353 : W := mkw 0x7dffff110d9dbb60 0x07dffff110d9dbb6 0xf7ffff000fffffff 0xff7ffff000ffffff

def z354 : W := mkw 0x001944b84b260280 0x8001944b84b26028 0xbe79c7f87ffe038e 0x5be79c7f87ffe038

def z355 : W := mkw 0x00510028400a2000 0x100510028400a200 0x88380078001e0002 0x088380078001e000

def z356 : W := mkw 0x0d003a0104800000 0x00d003a010480000 0x0000380000000000 0x0000038000000000

def z357 : W := mkw 0x12f780666019b000 0x012f780666019b00 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z358 : W := mkw 0x842428cd863742d1 0x8842428cd863742d 0x41863807803fc3f7 0x641863807803fc3f

def z359 : W := mkw 0x92e680ceb03bf400 0x792e680ceb03bf40 0x41060007803ffc07 0x841060007803ffc0

def z360 : W := mkw 0x96a6a847a411d051 0x696a6a847a411d05 0x418638078001c071 0x2418638078001c07

def z361 : W := mkw 0x205bc5bafb6eff82 0xb205bc5bafb6eff8 0xff7fc7ffffffff8f 0xdff7fc7ffffffff8

def z362 : W := mkw 0x000001809260ddb4 0x2000001809260ddb 0x37c1c7807fe1fffd 0xf37c1c7807fe1fff

def z363 : W := mkw 0x7bfff722619dbb60 0x07bfff722619dbb6 0xf3ffff0071ffffff 0xff3ffff0071fffff

def z364 : W := mkw 0x840868998e3742d1 0x8840868998e3742d 0x258078000e3fc3f7 0x6258078000e3fc3f

def z365 : W := mkw 0x042c68d58e204090 0x0042c68d58e20409 0xedfe78ff8e21c3f5 0x7edfe78ff8e21c3f

def z366 : W := mkw 0x800840988a3742d1 0x8800840988a3742d 0xadf840f80e3fc3f7 0x7adf840f80e3fc3f

def z367 : W := mkw 0x00029382b020dd20 0x200029382b020dd2 0x71c7ff87f021fff5 0xf71c7ff87f021fff

def z368 : W := mkw 0x8fbd6cfdcf3742d1 0x88fbd6cfdcf3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z369 : W := mkw 0x71fff7000008b920 0x071fff7000008b92 0xf07fff0000003c00 0x9f07fff0000003c0

def z370 : W := mkw 0x840848dd8e264291 0x8840848dd8e26429 0xac7840ff8e3e0386 0x5ac7840ff8e3e038

def z371 : W := mkw 0x82029beff6e2ddb4 0x782029beff6e2ddb 0x7fc7ffffffe1fffd 0xf7fc7ffffffe1fff

def z372 : W := mkw 0x205945305b4c2f82 0x9205945305b4c2f8 0x3601c7007fc03f88 0xc3601c7007fc03f8

def z373 : W := mkw 0x042efa572c800000 0x0042efa572c80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z374 : W := mkw 0x005944b8592a2400 0x1005944b8592a240 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z375 : W := mkw 0x042c68550e0402d1 0x8042c68550e0402d 0xecfe78ff8e0003f0 0x7ecfe78ff8e0003f

def z376 : W := mkw 0x8400005c08020001 0x88400005c0802000 0x0800007800000000 0x0080000780000000

def z377 : W := mkw 0xf5fffffddf7ffff3 0x9f5fffffddf7ffff 0xffffffffffffffff 0xffffffffffffffff

def z378 : W := mkw 0x9fbffe77ed91d000 0x69fbffe77ed91d00 0xff7fffffffc1c009 0x1ff7fffffffc1c00

def z379 : W := mkw 0x92ffe0eef03ff640 0x792ffe0eef03ff64 0xe9fff8fff03ffff7 0xfe9fff8fff03ffff

def z380 : W := mkw 0x8fbffefffda24400 0x78fbffefffda2440 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z381 : W := mkw 0x040868110c000000 0x0040868110c00000 0x240078000e000000 0x0240078000e00000

def z382 : W := mkw 0x00029a83b6e0d4b4 0x200029a83b6e0d4b 0x47863887ffc1c079 0x247863887ffc1c07

def z383 : W := mkw 0x825100eef02a6400 0x7825100eef02a640 0x887980fff03e3c06 0x9887980fff03e3c0

def z384 : W := mkw 0x0dbffe110d800000 0x00dbffe110d80000 0xf67fff000fc00008 0x1f67fff000fc0000

def z385 : W := mkw 0x0000130000000920 0x0000013000000092 0x30807f00000003f0 0x630807f00000003f

def z386 : W := mkw 0x12d39ba3f6e8fdb4 0x712d39ba3f6e8fdb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z387 : W := mkw 0x0000000000000000 0x0000000000000000 0x3641c7807fc00008 0x13641c7807fc0000

def z388 : W := mkw 0x2d087f110fc40b82 0x82d087f110fc40b8 0x36007f000fc00388 0x436007f000fc0038

def z389 : W := mkw 0x85bffedd8e3742d1 0x885bffedd8e3742d 0xfdffffff8e3fc3f7 0x7fdffffff8e3fc3f

def z390 : W := mkw 0x61bff70000040b60 0x061bff70000040b6 0xf0ffff00000003f0 0x7f0ffff00000003f

def z391 : W := mkw 0x02b79be7f6e0ddb4 0x202b79be7f6e0ddb 0xffffffffffe1fffd 0xfffffffffffe1fff

def z392 : W := mkw 0xf7fffffffe3ffff1 0xff7fffffffe3ffff 0xfdfffffffe3ffff7 0xffdfffffffe3ffff

def z393 : W := mkw 0x040afb93bee4dff5 0xa040afb93bee4dff 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z394 : W := mkw 0x00000082b0204400 0x200000082b020440 0x00000087f0000000 0x000000087f000000

def z395 : W := mkw 0x00000883b6e04494 0x200000883b6e0449 0x67c67887ffe1c3fd 0x767c67887ffe1c3f

def z396 : W := mkw 0x10f79b83b6f9fdb4 0x210f79b83b6f9fdb 0xf7ffff87ffffffff 0xff7ffff87fffffff

def z397 : W := mkw 0x92f793eef03bfd20 0x792f793eef03bfd2 0xf9fffffff03ffff7 0xff9fffffff03ffff

def z398 : W := mkw 0x7ffd6474491d2240 0x07ffd6474491d224 0x88380078001e0002 0x088380078001e000

def z399 : W := mkw 0x92f780eef23ff6d1 0xf92f780eef23ff6d 0xc9ff80fff03ffff7 0xfc9ff80fff03ffff

def z400 : W := mkw 0x02b5006440000000 0x002b500644000000 0x8838007800000000 0x0883800780000000

def z401 : W := mkw 0x0002920000009020 0x0000292000000902 0x418638000001c071 0x2418638000001c07

def z402 : W := mkw 0x20594538490e2b02 0x920594538490e2b0 0xb879c778003e3f86 0xdb879c778003e3f8

def z403 : W := mkw 0x0408601008040241 0x8040860100804024 0x0000000000000000 0x0000000000000000

def z404 : W := mkw 0x71e6b300001dbb60 0x071e6b300001dbb6 0x41863800003ffff7 0xe41863800003ffff

def z405 : W := mkw 0x204845981b6e2f82 0x9204845981b6e2f8 0x360047000ffe3f8e 0xc360047000ffe3f8

def z406 : W := mkw 0x204001b85b6e2f82 0x9204001b85b6e2f8 0x0e0000f87ffe3f8e 0xc0e0000f87ffe3f8

def z407 : W := mkw 0x7fffffff7fffbfe2 0x97fffffff7fffbfe 0xffffffffffffffff 0xffffffffffffffff

def z408 : W := mkw 0x00029a83b4a0d400 0x200029a83b4a0d40 0x7747ff87ffe1fc0d 0x97747ff87ffe1fc0

def z409 : W := mkw 0x0fbff67449000000 0x00fbff6744900000 0xf87fff7800000000 0x1f87fff780000000

def z410 : W := mkw 0x0fbffef7fda0d400 0x20fbffef7fda0d40 0xff7fffffffe1fc0d 0x9ff7fffffffe1fc0

def z411 : W := mkw 0x8e0008fffda24400 0x78e0008fffda2440 0x0e0000ffffc00008 0x00e0000ffffc0000

def z412 : W := mkw 0xa47d6ddd8e3f6bd1 0x8a47d6ddd8e3f6bd 0xfdffffff8e3ffff7 0xffdffffff8e3ffff

def z413 : W := mkw 0xd3f7b2eef03bf460 0x7d3f7b2eef03bf46 0xc9ffb8fff03ffc77 0xbc9ffb8fff03ffc7

def z414 : W := mkw 0xb2fd447c491f2202 0xdb2fd447c491f220 0x88380078001e0002 0x088380078001e000

def z415 : W := mkw 0x05bffe550c000000 0x005bffe550c00000 0xfc7fffff8e000000 0x1fc7fffff8e00000

def z416 : W := mkw 0x612c770000150b60 0x0612c770000150b6 0xf1fe7f00003fc3f7 0x7f1fe7f00003fc3f

def z417 : W := mkw 0x01bffe0324800000 0x001bffe032480000 0xf67fff87ffc00008 0x1f67fff87ffc0000

def z418 : W := mkw 0x32d385227148bd02 0x732d385227148bd0 0x1201870071c03c08 0x81201870071c03c0

def z419 : W := mkw 0x0000000000000000 0x0000000000000000 0x61c678000021c3f5 0x761c678000021c3f

def z420 : W := mkw 0x0e0008ff7fe20482 0x90e0008ff7fe2048 0x0e0000ffffc00008 0x00e0000ffffc0000

def z421 : W := mkw 0x0f939e776d800000 0x00f939e776d80000 0x1e0187ffffc00008 0x01e0187ffffc0000

def z422 : W := mkw 0x10ffe000001db240 0x010ffe000001db24 0xe1fff800003ffff7 0xfe1fff800003ffff

def z423 : W := mkw 0x12d380a2f028f400 0x712d380a2f028f40 0x41478087f021fc05 0x941478087f021fc0

def z424 : W := mkw 0x8fbd647c49170241 0x88fbd647c4917024 0x88380078001e0002 0x088380078001e000

def z425 : W := mkw 0x842c7bdd8ef74bf5 0x8842c7bdd8ef74bf 0xfffe7fff8fffc3ff 0x7fffe7fff8fffc3f

def z426 : W := mkw 0x0b93972271c09d24 0x20b93972271c09d2 0x1201870071c03c08 0x81201870071c03c0

def z427 : W := mkw 0x842c685d8c174251 0x8842c685d8c17425 0xc9be387f801fc073 0x2c9be387f801fc07

def z428 : W := mkw 0xd5aefadd8e37d2f1 0x8d5aefadd8e37d2f 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z429 : W := mkw 0x00028182b260dd80 0x200028182b260dd8 0x7747c787ffe1ff8d 0xd7747c787ffe1ff8

def z430 : W := mkw 0xd3a6b246a011d060 0x6d3a6b246a011d06 0x418638078001c071 0x2418638078001c07

def z431 : W := mkw 0x10f780a8503bb400 0x110f780a8503bb40 0xc97f80f8703ffc07 0x9c97f80f8703ffc0

def z432 : W := mkw 0x10f78082b039f400 0x210f78082b039f40 0xc17f8087f03ffc07 0x9c17f8087f03ffc0

def z433 : W := mkw 0x8fbffe7f6d970241 0x88fbffe7f6d97024 0xfe7fffffffde000a 0x1fe7fffffffde000

def z434 : W := mkw 0x0faefa572c800000 0x00faefa572c80000 0xec7e78ff8e000000 0x1ec7e78ff8e00000

def z435 : W := mkw 0x0faefe572d800000 0x00faefe572d80000 0x76067f078fc00008 0x076067f078fc0000

def z436 : W := mkw 0x71fff7100b5dbbe2 0x871fff7100b5dbbe 0xf7ffff000fffffff 0xff7ffff000ffffff

def z437 : W := mkw 0x0e2c68776d800000 0x00e2c68776d80000 0xee7e78ffffc00008 0x1ee7e78ffffc0000

def z438 : W := mkw 0x00029b0324809920 0x000029b032480992 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z439 : W := mkw 0xf2f781eef03fff60 0x7f2f781eef03fff6 0xc9ff80fff03ffff7 0xfc9ff80fff03ffff

def z440 : W := mkw 0x00029b0334c09d24 0x200029b0334c09d2 0x7647ff87ffc03c08 0x97647ff87ffc03c0

def z441 : W := mkw 0x0d197e314d800000 0x00d197e314d80000 0xbe79fff87fc00008 0x1be79fff87fc0000

def z442 : W := mkw 0x00029b818620d9b0 0x000029b818620d9b 0x75c7ff878e21fff5 0xf75c7ff878e21fff

def z443 : W := mkw 0x000000809020d400 0x2000000809020d40 0x010000000021fc05 0x8010000000021fc0

def z444 : W := mkw 0x8fbffeffefa24091 0x88fbffeffefa2409 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z445 : W := mkw 0xa4594dfddf6e6f93 0x9a4594dfddf6e6f9 0xbe79c7fffffe3f8e 0xdbe79c7fffffe3f8

def z446 : W := mkw 0x842ee8dfbe37d6d1 0xa842ee8dfbe37d6d 0xedfff8fffe3ffff7 0xfedfff8fffe3ffff

def z447 : W := mkw 0x005100b85b6a2482 0x9005100b85b6a248 0x8e7980f87ffe3c0e 0x98e7980f87ffe3c0

def z448 : W := mkw 0x005380aaf02af400 0x3005380aaf02af40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z449 : W := mkw 0x00029a83b4a0d434 0x200029a83b4a0d43 0x41c7b887f021fc75 0xb41c7b887f021fc7

def z450 : W := mkw 0x20594400000c2200 0x020594400000c220 0x80380000001e0002 0x080380000001e000

def z451 : W := mkw 0x205945980a2e2b80 0x8205945980a2e2b8 0xbc79c7f80e3e3f86 0xdbc79c7f80e3e3f8

def z452 : W := mkw 0x03bff66660000000 0x003bff6666000000 0xf87ffffff0000000 0x1f87ffffff000000

def z453 : W := mkw 0x842efadfaeb7d2f5 0xa842efadfaeb7d2f 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z454 : W := mkw 0x71fff788127fbfe2 0x971fff788127fbfe 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z455 : W := mkw 0x205105a8536e2f82 0x9205105a8536e2f8 0x1201870071fe3f8e 0xc1201870071fe3f8

def z456 : W := mkw 0x204841981a6e2f82 0x9204841981a6e2f8 0xac7840f80e3e3f86 0xdac7840f80e3e3f8

def z457 : W := mkw 0x22ffc5fe7b6e2f82 0x922ffc5fe7b6e2f8 0xfe7fc7fffffe3f8e 0xdfe7fc7fffffe3f8

def z458 : W := mkw 0x71fd6500001dbb60 0x071fd6500001dbb6 0x81b80000003ffff7 0xe81b80000003ffff

def z459 : W := mkw 0x51aef20000159260 0x051aef2000015926 0xe1fe7800003fc3f7 0x7e1fe7800003fc3f

def z460 : W := mkw 0x92f500ecd03bf400 0x792f500ecd03bf40 0x89380078003ffc07 0x889380078003ffc0

def z461 : W := mkw 0x71fff600001d2240 0x071fff600001d224 0xf07fff00001e0002 0x1f07fff00001e000

def z462 : W := mkw 0xf5fff75c081fbb61 0x8f5fff75c081fbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z463 : W := mkw 0x00028182b260ddb4 0x200028182b260ddb 0x41c78087f021fff5 0xf41c78087f021fff

def z464 : W := mkw 0x70f78100001dbb60 0x070f78100001dbb6 0xc1ff8000003ffff7 0xfc1ff8000003ffff

def z465 : W := mkw 0x70429300001dbb60 0x070429300001dbb6 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z466 : W := mkw 0x0000088186204090 0x0000008818620409 0x040000878e000000 0x0040000878e00000

def z467 : W := mkw 0x0000010010409d24 0x20000010010409d2 0x0000000000003c00 0x80000000000003c0

def z468 : W := mkw 0x8200006c40020000 0x58200006c4002000 0x0800007800000000 0x0080000780000000

def z469 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z470 : W := mkw 0x8faefadfaeb742d1 0x88faefadfaeb742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z471 : W := mkw 0x71f797000019b920 0x071f797000019b92 0xd17f8700003ffc07 0x9d17f8700003ffc0

def z472 : W := mkw 0x7ffffff7fffdfff4 0x27ffffff7fffdfff 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x842c685d0e1702d1 0x8842c685d0e1702d 0xacb878780e1e03f2 0x6acb878780e1e03f

def z474 : W := mkw 0x82b780eee0334000 0x082b780eee033400 0xc97f80fff03fc007 0x1c97f80fff03fc00

def z475 : W := mkw 0x0024200000110040 0x0002420000011004 0x418638000001c071 0x2418638000001c07

def z476 : W := mkw 0x1ffffe777d88b400 0x71ffffe777d88b40 0xfe7fffffffc03c08 0x9fe7fffffffc03c0

def z477 : W := mkw 0x92d380eef02af400 0x792d380eef02af40 0x080180fff0003c00 0x8080180fff0003c0

def z478 : W := mkw 0x96ffe0fef83ff641 0xf96ffe0fef83ff64 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z479 : W := mkw 0x840868dd8e2642d1 0x8840868dd8e2642d 0x2c8078ff8e0003f0 0x62c8078ff8e0003f

def z480 : W := mkw 0x0002800220000000 0x0000280022000000 0x40478087f0000000 0x140478087f000000

def z481 : W := mkw 0x71ffff03249dbb60 0x071ffff03249dbb6 0xf7ffff87ffffffff 0xff7ffff87fffffff

def z482 : W := mkw 0xb2ffc4fef93ff602 0xfb2ffc4fef93ff60 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z483 : W := mkw 0x02b780e6f020d400 0x202b780e6f020d40 0xc97f80fff021fc05 0x9c97f80fff021fc0

def z484 : W := mkw 0x001bde336d800000 0x0001bde336d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z485 : W := mkw 0x9042808ab03bf400 0x79042808ab03bf40 0x41478087f03ffc07 0x941478087f03ffc0

def z486 : W := mkw 0x0000130000c00924 0x00000130000c0092 0x1200070001c00008 0x01200070001c0000

def z487 : W := mkw 0x92a680eef033d400 0x792a680eef033d40 0x490600fff001c001 0x0490600fff001c00

def z488 : W := mkw 0x0000003049000000 0x0000000304900000 0x0e0000f87fc00008 0x00e0000f87fc0000

def z489 : W := mkw 0xf5fd645c081f2241 0x8f5fd645c081f224 0x88380078001e0002 0x088380078001e000

def z490 : W := mkw 0x71dbd7b85b6ebfa2 0x971dbd7b85b6ebfa 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z491 : W := mkw 0x0fa6ba47a480d034 0x20fa6ba47a480d03 0x418638078001c071 0x2418638078001c07

def z492 : W := mkw 0xf3fff746a01dfb60 0x6f3fff746a01dfb6 0xf1ffff07803ffff7 0xff1ffff07803ffff

def z493 : W := mkw 0xf0400188903fff60 0x7f0400188903fff6 0x01800000003ffff7 0xe01800000003ffff

def z494 : W := mkw 0x00029bbbffe2ddb6 0xb00029bbbffe2ddb 0x7fc7ffffffe1fffd 0xf7fc7ffffffe1fff

def z495 : W := mkw 0x0fbffe4724800000 0x00fbffe472480000 0xf07fff0780000000 0x1f07fff078000000

def z496 : W := mkw 0x71aef70000159b60 0x071aef70000159b6 0x71867f000001c3f1 0x671867f000001c3f

def z497 : W := mkw 0x20594588126e2f82 0x920594588126e2f8 0xb079c700003e3f86 0xdb079c700003e3f8

def z498 : W := mkw 0x200845b85b660f82 0x9200845b85b660f8 0x3e0047f87fc00388 0x43e0047f87fc0038

def z499 : W := mkw 0x205945a8502e2f00 0x1205945a8502e2f0 0xb879c7f8703e3f86 0xdb879c7f8703e3f8

def z500 : W := mkw 0x00028883b6e0d494 0x200028883b6e0d49 0x47478087ffe1fc0d 0x947478087ffe1fc0

def z501 : W := mkw 0x205101a8526e2f82 0x9205101a8526e2f8 0x887980f8703e3f86 0xd887980f8703e3f8

def z502 : W := mkw 0x20400188126e2f82 0x920400188126e2f8 0x3641c7807ffe3f8e 0xd3641c7807ffe3f8

def z503 : W := mkw 0x0b939e2365800000 0x00b939e236580000 0x7647ff87ffc00008 0x17647ff87ffc0000

def z504 : W := mkw 0x0002920220809024 0x2000292022080902 0x0000000000000000 0x0000000000000000

def z505 : W := mkw 0x20594db9df6e6f92 0x920594db9df6e6f9 0xffffffffffffffff 0xffffffffffffffff

def z506 : W := mkw 0x005101a8526a2d80 0x1005101a8526a2d8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z507 : W := mkw 0xb2f785eef17bfd02 0x7b2f785eef17bfd0 0xdb7f87fff1fffc0f 0x9db7f87fff1fffc0

def z508 : W := mkw 0x71fff780927dfff4 0x271fff780927dfff 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z509 : W := mkw 0x704001000008b920 0x0704001000008b92 0x0000000000003c00 0x80000000000003c0

def z510 : W := mkw 0x0024000000110000 0x0002400000011000 0xc17e0000003fc007 0x1c17e0000003fc00

def z511 : W := mkw 0x0fa6ba4724800000 0x00fa6ba472480000 0x7647ff87ffc00008 0x17647ff87ffc0000

def z512 : W := mkw 0x205105a053682d82 0x1205105a053682d8 0x3641c7807fe03f8c 0xd3641c7807fe03f8

def z513 : W := mkw 0x20595fb95fee2fb6 0x920595fb95fee2fb 0xbef9fff87ffe3ffe 0xfbef9fff87ffe3ff

def z514 : W := mkw 0x00029a0324800000 0x000029a032480000 0x4006380780000000 0x0400638078000000

def z515 : W := mkw 0x71ffff03a49dfb74 0x271ffff03a49dfb7 0xf1ffff07803ffff7 0xff1ffff07803ffff

def z516 : W := mkw 0x70400180927dfff4 0x270400180927dfff 0x01800000003ffff7 0xe01800000003ffff

def z517 : W := mkw 0x0024004400000000 0x0002400440000000 0xc87e00ff80000000 0x1c87e00ff8000000

def z518 : W := mkw 0xb2ffc5eef03fff00 0x7b2ffc5eef03fff0 0xf97fc7fff03fff87 0xdf97fc7fff03fff8

def z519 : W := mkw 0xb2ffdfffffffffb6 0xfb2ffdfffffffffb 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x0002800000009000 0x0000280000000900 0x414780000021fc05 0x9414780000021fc0

def z521 : W := mkw 0x0eb788776d800000 0x00eb788776d80000 0xce7f80ffffc00008 0x1ce7f80ffffc0000

def z522 : W := mkw 0x802c6088823742d1 0x8802c6088823742d 0xe1fe7800003fc3f7 0x7e1fe7800003fc3f

def z523 : W := mkw 0x8fbffeffedb34000 0x08fbffeffedb3400 0xff7fffffffffc00f 0x1ff7fffffffffc00

def z524 : W := mkw 0x842c605c08170241 0x8842c605c0817024 0xe9fe7878003fc3f7 0x7e9fe7878003fc3f

def z525 : W := mkw 0x6000010000040b60 0x06000010000040b6 0x00800000000003f0 0x600800000000003f

def z526 : W := mkw 0x20539fa3f7e8fdb6 0x320539fa3f7e8fdb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z527 : W := mkw 0x92f79aeff4bbf434 0x792f79aeff4bbf43 0xc9ffb8fff03ffc77 0xbc9ffb8fff03ffc7

def z528 : W := mkw 0x0fb7be6765800000 0x00fb7be676580000 0x5207bf07f1c00008 0x05207bf07f1c0000

def z529 : W := mkw 0x0fb7ba6764800000 0x00fb7ba676480000 0xc87fb8fff0000000 0x1c87fb8fff000000

def z530 : W := mkw 0x92f793eef0fbfd24 0x792f793eef0fbfd2 0xdb7f87fff1fffc0f 0x9db7f87fff1fffc0

def z531 : W := mkw 0x92f780fefb7bf482 0xf92f780fefb7bf48 0xcf7f80fffffffc0f 0x9cf7f80fffffffc0

def z532 : W := mkw 0x8000008882224091 0x8800000888222409 0x0000000000000000 0x0000000000000000

def z533 : W := mkw 0xfffffffffdbfff60 0x7fffffffffdbfff6 0xffffffffffffffff 0xffffffffffffffff

def z534 : W := mkw 0x9ffd647c491b2000 0x59ffd647c491b200 0x88380078001e0002 0x088380078001e000

def z535 : W := mkw 0x92f78066f019f400 0x792f78066f019f40 0x41078007f001fc01 0x841078007f001fc0

def z536 : W := mkw 0x002efb83b6f5dff4 0x2002efb83b6f5dff 0xf7ffff87ffffffff 0xff7ffff87fffffff

def z537 : W := mkw 0x90400088923ff6d1 0xf90400088923ff6d 0x01800000003ffff7 0xe01800000003ffff

def z538 : W := mkw 0x2ffd65fc5b6e2f82 0x92ffd65fc5b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z539 : W := mkw 0x2008450000040b00 0x02008450000040b0 0x3000470000000380 0x4300047000000038

def z540 : W := mkw 0x6fbfff776d840b60 0x06fbfff776d840b6 0xfeffffffffc003f8 0x7feffffffffc003f

def z541 : W := mkw 0x2000010002440b82 0x82000010002440b8 0x0000000000000380 0x4000000000000038

def z542 : W := mkw 0x0900160001800000 0x0090016000180000 0x1200070001c00008 0x01200070001c0000

def z543 : W := mkw 0xf1fff788903fff60 0x7f1fff788903fff6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z544 : W := mkw 0x00029b0336c09db4 0x200029b0336c09db 0x3681ff007fc03ff8 0xe3681ff007fc03ff

def z545 : W := mkw 0x92ffc0fefa3ff680 0xf92ffc0fefa3ff68 0xed7fc0fffe3fff87 0xded7fc0fffe3fff8

def z546 : W := mkw 0x040868990e2602d1 0x8040868990e2602d 0xacf878f80e3e03f6 0x7acf878f80e3e03f

def z547 : W := mkw 0x002c600000150240 0x0002c60000015024 0x80380000001e0002 0x080380000001e000

def z548 : W := mkw 0x2bd3972271c82d02 0x12bd3972271c82d0 0x1201870071c03c08 0x81201870071c03c0

def z549 : W := mkw 0x92f79aeff4bbf400 0x792f79aeff4bbf40 0xff7ffffffffffc0f 0x9ff7ffffffffffc0

def z550 : W := mkw 0x1bd396227188b400 0x71bd396227188b40 0x1201870071c03c08 0x81201870071c03c0

def z551 : W := mkw 0x0000080184004010 0x0000008018400401 0x418638078001c071 0x2418638078001c07

def z552 : W := mkw 0x12d380aa702ab400 0x712d380aa702ab40 0x887980f8703e3c06 0x9887980f8703e3c0

def z553 : W := mkw 0x0008401008000000 0x0000840100800000 0xac7840f80e000000 0x1ac7840f80e00000

def z554 : W := mkw 0x0008441009000000 0x0000844100900000 0x360047000fc00008 0x0360047000fc0000

def z555 : W := mkw 0x71d397205148bd22 0x171d397205148bd2 0x1201870071c03c08 0x81201870071c03c0

def z556 : W := mkw 0x00029b03b4c0dd34 0x200029b03b4c0dd3 0x5387bf07f1c1fc79 0xa5387bf07f1c1fc7

def z557 : W := mkw 0x96fd607c481f2241 0xd96fd607c481f224 0x88380078001e0002 0x088380078001e000

def z558 : W := mkw 0x205944b85b6e2682 0x9205944b85b6e268 0x8e3800f87fde000a 0x08e3800f87fde000

def z559 : W := mkw 0x8426bbc7b6f1ddf5 0x28426bbc7b6f1ddf 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z560 : W := mkw 0x00001b8116e00db4 0x000001b8116e00db 0x36c1ff807fe03ffc 0xf36c1ff807fe03ff

def z561 : W := mkw 0x20594438490e2202 0x920594438490e220 0xbe79c7f87fde000a 0x1be79c7f87fde000

def z562 : W := mkw 0x8000000080114051 0x0800000008011405 0x018000000001c071 0x2018000000001c07

def z563 : W := mkw 0xa46c69dd9e7f6fd3 0x9a46c69dd9e7f6fd 0xedfe78ff8e3ffff7 0xfedfe78ff8e3ffff

def z564 : W := mkw 0x01bfff83b6e0ddb4 0x201bfff83b6e0ddb 0xf7ffff87ffe1fffd 0xff7ffff87ffe1fff

def z565 : W := mkw 0x21fff7b85b6e2f82 0x921fff7b85b6e2f8 0xfe7ffff87ffe3f8e 0xdfe7ffff87ffe3f8

def z566 : W := mkw 0x92f781eef27bfd80 0x792f781eef27bfd8 0xff7fc7ffffffff8f 0xdff7fc7ffffffff8

def z567 : W := mkw 0x0fbfe47669000000 0x00fbfe4766900000 0xc87f80fff0000000 0x1c87f80fff000000

def z568 : W := mkw 0x000009819660ddb4 0x2000009819660ddb 0x65c678878e21fff5 0xf65c678878e21fff

def z569 : W := mkw 0xe52c7fdd8e374bf1 0x8e52c7fdd8e374bf 0xfdfe7fff8e3fc3f7 0x7fdfe7fff8e3fc3f

def z570 : W := mkw 0x842c69dd9e774fd1 0x8842c69dd9e774fd 0xffffffffffffffff 0xffffffffffffffff

def z571 : W := mkw 0x0f9bfe336d800000 0x00f9bfe336d80000 0x3601ff007fc00008 0x03601ff007fc0000

def z572 : W := mkw 0x946c68dd9e3ff6d1 0xf946c68dd9e3ff6d 0xedfe78ff8e3ffff7 0xfedfe78ff8e3ffff

def z573 : W := mkw 0x8fbffffffff7dff5 0xa8fbffffffff7dff 0xffffffffffffffff 0xffffffffffffffff

def z574 : W := mkw 0x01bd640000000000 0x001bd64000000000 0x8038000000000000 0x0803800000000000

def z575 : W := mkw 0x5182920000009020 0x0518292000000902 0x0000000000000000 0x0000000000000000

def z576 : W := mkw 0x0051002050082400 0x1005100205008240 0x0001800070003c00 0x80001800070003c0

def z577 : W := mkw 0x905100a8d03bf400 0x7905100a8d03bf40 0x897980f8703ffc07 0x9897980f8703ffc0

def z578 : W := mkw 0x842428c5863140d1 0x0842428c5863140d 0x65c678878e21c3f5 0x765c678878e21c3f

def z579 : W := mkw 0x843d6cfdcf3742d1 0x8843d6cfdcf3742d 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z580 : W := mkw 0x822400eef0334400 0x7822400eef033440 0xc97e00fff03fc007 0x1c97e00fff03fc00

def z581 : W := mkw 0x0000080104000000 0x0000008010400000 0x644678878e000000 0x1644678878e00000

def z582 : W := mkw 0x0ffffeff7daa2400 0x10ffffeff7daa240 0xfe7ffffffffe3c0e 0x9fe7ffffffffe3c0

def z583 : W := mkw 0x20594dbbffee6f96 0xb20594dbbffee6f9 0xbe79c7fffffe3f8e 0xdbe79c7fffffe3f8

def z584 : W := mkw 0x00001b8186e049b4 0x000001b8186e049b 0x77c67f878fe1c3fd 0x777c67f878fe1c3f

def z585 : W := mkw 0x71fff700001dbb60 0x071fff700001dbb6 0x90398700001e3c02 0x890398700001e3c0

def z586 : W := mkw 0x12d1002040082000 0x512d100204008200 0x0000000000000000 0x0000000000000000

def z587 : W := mkw 0x82b780eef0224400 0x782b780eef022440 0xc87f80fff0000000 0x1c87f80fff000000

def z588 : W := mkw 0x70400000001d2240 0x070400000001d224 0x00000000001e0002 0x000000000001e000

def z589 : W := mkw 0x71fd6500001d2b40 0x071fd6500001d2b4 0xb079c700003e3f86 0xdb079c700003e3f8

def z590 : W := mkw 0x1282800220009000 0x6128280022000900 0x0000000000000000 0x0000000000000000

def z591 : W := mkw 0xf5ffffdfbefffff5 0xaf5ffffdfbefffff 0xffffffffffffffff 0xffffffffffffffff

def z592 : W := mkw 0x71fd65b85b7f2fc2 0x971fd65b85b7f2fc 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z593 : W := mkw 0x71d1040000082000 0x071d104000008200 0x0000000000000000 0x0000000000000000

def z594 : W := mkw 0x92f500eef03b6400 0x792f500eef03b640 0x883800fff01e0002 0x0883800fff01e000

def z595 : W := mkw 0x615977b85b6e2fe2 0x9615977b85b6e2fe 0xbef9fff87ffe3ffe 0xfbef9fff87ffe3ff

def z596 : W := mkw 0x9fffe4fef93bf400 0x79fffe4fef93bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z597 : W := mkw 0x92f7806ee01bf000 0x792f7806ee01bf00 0xc93e007f801fc003 0x0c93e007f801fc00

def z598 : W := mkw 0x200845901b640f82 0x8200845901b640f8 0x3641c7807fe03f8c 0xd3641c7807fe03f8

def z599 : W := mkw 0x0fbffe776d800000 0x00fbffe776d80000 0xc83e387f80000000 0x0c83e387f8000000

def z600 : W := mkw 0x10f5000000192000 0x010f500000019200 0x80380000001e0002 0x080380000001e000

def z601 : W := mkw 0x000000100b400082 0x8000000100b40008 0x060000000fc00008 0x0060000000fc0000

def z602 : W := mkw 0x00400088102a2400 0x100400088102a240 0x00000000003e3c06 0x800000000003e3c0

def z603 : W := mkw 0x00029a83a6a0d0b4 0x200029a83a6a0d0b 0x65c678878e21c3f5 0x765c678878e21c3f

def z604 : W := mkw 0x842c68dd8e224091 0x8842c68dd8e22409 0xec7e78ff8e000000 0x1ec7e78ff8e00000

def z605 : W := mkw 0x24596db95f6e2fd3 0x924596db95f6e2fd 0xbef9fff87ffe3ffe 0xfbef9fff87ffe3ff

def z606 : W := mkw 0x71ffff81863dfbf0 0x071ffff81863dfbf 0xf5ffff878e3ffff7 0xff5ffff878e3ffff

def z607 : W := mkw 0x002c6881863542d0 0x0002c6881863542d 0xe5fe78878e3fc3f7 0x7e5fe78878e3fc3f

def z608 : W := mkw 0x820280eef022d400 0x7820280eef022d40 0x494780fff021fc05 0x9494780fff021fc0

def z609 : W := mkw 0x75ffff550c1dbb60 0x075ffff550c1dbb6 0xfdffffff8e3ffff7 0xffdffffff8e3ffff

def z610 : W := mkw 0x200adf93bfe4dfb6 0xa200adf93bfe4dfb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z611 : W := mkw 0x00029b8336e00d80 0x000029b8336e00d8 0x7647ff87ffe03f8c 0xd7647ff87ffe03f8

def z612 : W := mkw 0xb05945b8db7fff82 0xfb05945b8db7fff8 0xbf79c7f87fffff8f 0xdbf79c7f87fffff8

def z613 : W := mkw 0x0019440000000000 0x0001944000000000 0xb079c70000000000 0x1b079c7000000000

def z614 : W := mkw 0x0fa6ba776d800000 0x00fa6ba776d80000 0x4e0638ffffc00008 0x04e0638ffffc0000

def z615 : W := mkw 0x51f7b2000019b060 0x051f7b2000019b06 0xc1ffb800003ffc77 0xbc1ffb800003ffc7

def z616 : W := mkw 0x0fbd7e754d800000 0x00fbd7e754d80000 0xbe387f780fc00008 0x0be387f780fc0000

def z617 : W := mkw 0x01bff60000150240 0x001bff6000015024 0xf1ffff00003fc3f7 0x7f1ffff00003fc3f

def z618 : W := mkw 0x8e0008ffefa24091 0x88e0008ffefa2409 0x0e0000ffffc00008 0x00e0000ffffc0000

def z619 : W := mkw 0x92a680c6b031d400 0x692a680c6b031d40 0x41478087f021fc05 0x941478087f021fc0

def z620 : W := mkw 0x000000980a220080 0x8000000980a22008 0x0c0000f80e000000 0x00c0000f80e00000

def z621 : W := mkw 0x00029382b0e0dd24 0x200029382b0e0dd2 0x53478787f1e1fc0d 0x953478787f1e1fc0

def z622 : W := mkw 0x040868918e2442d1 0x8040868918e2442d 0x65c678878e21c3f5 0x765c678878e21c3f

def z623 : W := mkw 0x00029b03a480d934 0x200029b03a480d93 0x71c7ff078021fff5 0xf71c7ff078021fff

def z624 : W := mkw 0xb2fd45fc5b7f2f82 0xdb2fd45fc5b7f2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z625 : W := mkw 0x2bdbd7ba7bee2f82 0x92bdbd7ba7bee2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z626 : W := mkw 0x842408dd8e334091 0x8842408dd8e33409 0xcd7e00ff8e3fc007 0x1cd7e00ff8e3fc00

def z627 : W := mkw 0x842c68fddf7746d3 0x9842c68fddf7746d 0xeffe78ffffffc3ff 0x7effe78ffffffc3f

def z628 : W := mkw 0x71fff782b03dff60 0x271fff782b03dff6 0xf1ffff87f03ffff7 0xff1ffff87f03ffff

def z629 : W := mkw 0x2059453059482d02 0x12059453059482d0 0xbe79c7f87fc03c08 0x9be79c7f87fc03c0

def z630 : W := mkw 0x9ffffffffffbfdb4 0x79ffffffffffbfdb 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x042c68dd0e260280 0x8042c68dd0e26028 0xec7e78ff8e3e0386 0x5ec7e78ff8e3e038

def z632 : W := mkw 0x842c68558c114051 0x0842c68558c11405 0xedfe78ff8e01c071 0x3edfe78ff8e01c07

def z633 : W := mkw 0x71dbd700000cbb20 0x071dbd700000cbb2 0xb079c700003e3f86 0xdb079c700003e3f8

def z634 : W := mkw 0x0fbffef7ffe04494 0x20fbffef7ffe0449 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z635 : W := mkw 0x924000eef03bf400 0x7924000eef03bf40 0x090000fff03ffc07 0x8090000fff03ffc0

def z636 : W := mkw 0x00029a83b6e04494 0x200029a83b6e0449 0x7647ff87ffc00008 0x17647ff87ffc0000

def z637 : W := mkw 0x0008400000040200 0x0000840000004020 0xa0784000003e0386 0x5a0784000003e038

def z638 : W := mkw 0xb6ffedffff7fffd3 0xfb6ffedffff7fffd 0xffffffffffffffff 0xffffffffffffffff

def z639 : W := mkw 0x73fff722701dbf60 0x773fff722701dbf6 0xf1ffff00703ffff7 0xff1ffff00703ffff

def z640 : W := mkw 0x0000018012600d80 0x00000018012600d8 0x0000000000203f84 0xc0000000000203f8

def z641 : W := mkw 0x000293809260ddb4 0x2000293809260ddb 0x71c7ff000021fff5 0xf71c7ff000021fff

def z642 : W := mkw 0x8424204400110041 0x0842420440011004 0x0000000000000000 0x0000000000000000

def z643 : W := mkw 0x840008dd8e3742d1 0x8840008dd8e3742d 0x0d8000ff8e3fc3f7 0x60d8000ff8e3fc3f

def z644 : W := mkw 0x0b939fa3f7e0ddb4 0x20b939fa3f7e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z645 : W := mkw 0x96f7a8eff43bf451 0x796f7a8eff43bf45 0xc9ffb8fff03ffc77 0xbc9ffb8fff03ffc7

def z646 : W := mkw 0x842c60dc8a3742d1 0x8842c60dc8a3742d 0x89b80078003fc3f7 0x689b80078003fc3f

def z647 : W := mkw 0x0011042041000000 0x0001104204100000 0x1201870071c00008 0x01201870071c0000

def z648 : W := mkw 0x7fffff47249dbb60 0x07fffff47249dbb6 0xf1ffff07803ffff7 0xff1ffff07803ffff

def z649 : W := mkw 0x00000983b6e0ddb4 0x200000983b6e0ddb 0x07800087ffe1fffd 0xe07800087ffe1fff

def z650 : W := mkw 0x00000803a4804014 0x200000803a480401 0x0000000780000000 0x0000000078000000

def z651 : W := mkw 0x80029b8bb6f7dff5 0xa80029b8bb6f7dff 0x77c7ff87ffffffff 0xf77c7ff87fffffff

def z652 : W := mkw 0x0fa6bbc7b6e0ddb4 0x20fa6bbc7b6e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z653 : W := mkw 0x8e2c68ffefb742d1 0x88e2c68ffefb742d 0xeffe78ffffffc3ff 0x7effe78ffffffc3f

def z654 : W := mkw 0x71f7b7000019b960 0x071f7b7000019b96 0x5187bf000001fc71 0xa5187bf000001fc7

def z655 : W := mkw 0x01bff70000009920 0x001bff7000000992 0xf1ffff000021fff5 0xff1ffff000021fff

def z656 : W := mkw 0x0b91042041000000 0x00b9104204100000 0x0000000000000000 0x0000000000000000

def z657 : W := mkw 0x0002938012609da0 0x00002938012609da 0x77c7ff807fe1fffd 0xf77c7ff807fe1fff

def z658 : W := mkw 0x842c685d0c170241 0x8842c685d0c17024 0xec7e78ff8e1e0002 0x1ec7e78ff8e1e000

def z659 : W := mkw 0x96fffbfffefffff5 0xf96fffbfffefffff 0xffffffffffffffff 0xffffffffffffffff

def z660 : W := mkw 0x0fbfff777dc09d24 0x20fbfff777dc09d2 0xfe7fffffffc03c08 0x9fe7fffffffc03c0

def z661 : W := mkw 0x002c600000000000 0x0002c60000000000 0xe07e780000000000 0x1e07e78000000000

def z662 : W := mkw 0x51a6bb83b6f1ddf4 0x251a6bb83b6f1ddf 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z663 : W := mkw 0x205945b8db6effb6 0xb205945b8db6effb 0xbff9c7f87fffffff 0xfbff9c7f87ffffff

def z664 : W := mkw 0x0000000000150240 0x0000000000015024 0x01800000003fc3f7 0x601800000003fc3f

def z665 : W := mkw 0xa07d45fcdb7f6f82 0x9a07d45fcdb7f6f8 0xff7fc7ffffffff8f 0xdff7fc7ffffffff8

def z666 : W := mkw 0x0000008092604494 0x2000000809260449 0x0000000000000000 0x0000000000000000

def z667 : W := mkw 0x0fa4204400000000 0x00fa420440000000 0x0000000000000000 0x0000000000000000

def z668 : W := mkw 0x20429b8bb6eeffb6 0xb20429b8bb6eeffb 0x77c7ff87ffffffff 0xf77c7ff87fffffff

def z669 : W := mkw 0xffffffffefbffbf1 0x8ffffffffefbffbf 0xffffffffffffffff 0xffffffffffffffff

def z670 : W := mkw 0x0000080324800000 0x0000008032480000 0x06000087ffc00008 0x006000087ffc0000

def z671 : W := mkw 0x2fffffffffeeffb6 0xb2fffffffffeeffb 0xffffffffffffffff 0xffffffffffffffff

def z672 : W := mkw 0x0b82920220800000 0x00b8292022080000 0x0000000000000000 0x0000000000000000

def z673 : W := mkw 0x00029a03a480d034 0x200029a03a480d03 0x77c7ff87ffc1c079 0x377c7ff87ffc1c07

def z674 : W := mkw 0x0a00002261800000 0x00a0000226180000 0x0200000071c00008 0x00200000071c0000

def z675 : W := mkw 0x842efadfaeb742d1 0x8842efadfaeb742d 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z676 : W := mkw 0x0000010000009920 0x0000001000000992 0x018000000021fff5 0xe018000000021fff

def z677 : W := mkw 0x80000889863742d1 0x880000889863742d 0x65c678878e3fc3f7 0x765c678878e3fc3f

def z678 : W := mkw 0xf3ffe4eef03ff640 0x7f3ffe4eef03ff64 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z679 : W := mkw 0x12f780227019b400 0x712f780227019b40 0xc17f8000703ffc07 0x9c17f8000703ffc0

def z680 : W := mkw 0x0d0afe132d800000 0x00d0afe132d80000 0x7647ff87ffc00008 0x17647ff87ffc0000

def z681 : W := mkw 0x51a4200000110040 0x051a420000011004 0x0000000000000000 0x0000000000000000

def z682 : W := mkw 0x9ffffe7f6d9b2000 0x59ffffe7f6d9b200 0xfe7fffffffde000a 0x1fe7fffffffde000

def z683 : W := mkw 0x4100320000000060 0x0410032000000006 0x0080380000000070 0x2008038000000007

def z684 : W := mkw 0x6100170000000920 0x0610017000000092 0x1000070000000000 0x0100007000000000

def z685 : W := mkw 0x0000008012600480 0x0000000801260048 0x060000807fc00008 0x0060000807fc0000

def z686 : W := mkw 0x8024004480114000 0x0802400448011400 0x410600078001c001 0x0410600078001c00

def z687 : W := mkw 0x96aee8dfae37d2d1 0xe96aee8dfae37d2d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z688 : W := mkw 0x75ffff110e1dbbf1 0x875ffff110e1dbbf 0xf5ffff000e3ffff7 0xff5ffff000e3ffff

def z689 : W := mkw 0xf5fd6cdd8e3f62d1 0x8f5fd6cdd8e3f62d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z690 : W := mkw 0x0000080106000090 0x0000008010600009 0x248078000e0003f0 0x6248078000e0003f

def z691 : W := mkw 0x2ffd647c490e2202 0x92ffd647c490e220 0x88380078001e0002 0x088380078001e000

def z692 : W := mkw 0x0000008800220000 0x0000000880022000 0x887800f8003e0006 0x1887800f8003e000

def z693 : W := mkw 0xd5a6ba458411d071 0x0d5a6ba458411d07 0x418638078001c071 0x2418638078001c07

def z694 : W := mkw 0xf3f797eef03bfd20 0x7f3f797eef03bfd2 0xd97f87fff03ffc07 0x9d97f87fff03ffc0

def z695 : W := mkw 0x92f788eff6fbf494 0x792f788eff6fbf49 0xcf7f80fffffffc0f 0x9cf7f80fffffffc0

def z696 : W := mkw 0x92a680cea033d000 0x692a680cea033d00 0xc97e00ff803fc007 0x1c97e00ff803fc00

def z697 : W := mkw 0x92f781eef27bfdb4 0x792f781eef27bfdb 0xc9ff80fff03ffff7 0xfc9ff80fff03ffff

def z698 : W := mkw 0x000000008000d034 0x2000000008000d03 0x018000000001c071 0x2018000000001c07

def z699 : W := mkw 0x06bfe8776c000000 0x006bfe8776c00000 0xec7ff8fffe000000 0x1ec7ff8fffe00000

def z700 : W := mkw 0xf3fff7fefb7fffe2 0xff3fff7fefb7fffe 0xffffffffffffffff 0xffffffffffffffff

def z701 : W := mkw 0x0bb7966661800000 0x00bb796666180000 0xda7f87fff1c00008 0x1da7f87fff1c0000

def z702 : W := mkw 0x71ffffbbfffffff6 0xb71ffffbbfffffff 0xffffffffffffffff 0xffffffffffffffff

def z703 : W := mkw 0x71d397000008b920 0x071d397000008b92 0x71c7ff000021fff5 0xf71c7ff000021fff

def z704 : W := mkw 0x92b78066e011d000 0x692b78066e011d00 0xc97f80fff001c001 0x1c97f80fff001c00

def z705 : W := mkw 0x0000010010400d00 0x00000010010400d0 0x1201870071c03c08 0x81201870071c03c0

def z706 : W := mkw 0x51bff60000119060 0x051bff6000011906 0xf1ffff000001c071 0x3f1ffff000001c07

def z707 : W := mkw 0x2fe6bbcf36ee2f82 0x92fe6bbcf36ee2f8 0x40063807803e3f86 0xc40063807803e3f8

def z708 : W := mkw 0x6d087f110fc40bf4 0x06d087f110fc40bf 0x36807f000fc003f8 0x636807f000fc003f

def z709 : W := mkw 0x104293000019b920 0x0104293000019b92 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z710 : W := mkw 0x0fbffe776d800000 0x00fbffe776d80000 0x9e3987ffffc00008 0x09e3987ffffc0000

def z711 : W := mkw 0x842ef35e38d79f65 0xa842ef35e38d79f6 0x9a39877871de3c0a 0x89a39877871de3c0

def z712 : W := mkw 0x0bbfd67669800000 0x00bbfd6766980000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z713 : W := mkw 0x820008eff6224490 0x7820008eff622449 0x0c0000fffe000000 0x00c0000fffe00000

def z714 : W := mkw 0x8d2c6cdd8f3742d1 0x88d2c6cdd8f3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z715 : W := mkw 0x802400cc80334000 0x0802400cc8033400 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z716 : W := mkw 0x73d397227148bd22 0x773d397227148bd2 0x1201870071c03c08 0x81201870071c03c0

def z717 : W := mkw 0x7bfff732699dbb60 0x07bfff732699dbb6 0xfffffff87fffffff 0xffffffff87ffffff

def z718 : W := mkw 0x92a69a47a491d000 0x692a69a47a491d00 0x410638078001c001 0x0410638078001c00

def z719 : W := mkw 0x000008b9df624492 0x9000008b9df62449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z720 : W := mkw 0x02f7806660082000 0x002f780666008200 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z721 : W := mkw 0x02029a6764800000 0x002029a676480000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z722 : W := mkw 0x205bde3bed8ef236 0xb205bde3bed8ef23 0xc9be387f801fc073 0x2c9be387f801fc07

def z723 : W := mkw 0x612ef70000159b60 0x0612ef70000159b6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z724 : W := mkw 0x0fbffe776d910040 0x00fbffe776d91004 0xffffffffffc1c079 0x3ffffffffffc1c07

def z725 : W := mkw 0x000ad30000049b20 0x0000ad30000049b2 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z726 : W := mkw 0x73d3972270c8bd24 0x773d3972270c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z727 : W := mkw 0x9d487e999dbbf400 0x79d487e999dbbf40 0x37007f000ffffc0f 0x837007f000ffffc0

def z728 : W := mkw 0x6d087f110fc40be2 0x86d087f110fc40be 0x36807f000fc003f8 0x636807f000fc003f

def z729 : W := mkw 0x0d1bfe336d800000 0x00d1bfe336d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z730 : W := mkw 0x806400cc903b6400 0x1806400cc903b640 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z731 : W := mkw 0x92f780eef23bf490 0x792f780eef23bf49 0xc9ff80fff03ffff7 0xfc9ff80fff03ffff

def z732 : W := mkw 0x7bfff720411dbb60 0x07bfff720411dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z733 : W := mkw 0x51a6b2b85b7394e2 0x951a6b2b85b7394e 0x4f8638f87fc1c079 0x24f8638f87fc1c07

def z734 : W := mkw 0x71fff700001dbb60 0x071fff700001dbb6 0xc1be3800003ffff7 0xec1be3800003ffff

def z735 : W := mkw 0x1bd3972271c8bd24 0x71bd3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z736 : W := mkw 0x92f51b6d46db29b4 0x592f51b6d46db29b 0xbeb87f780fde03fa 0x6beb87f780fde03f

def z737 : W := mkw 0x2bd945b85b6e2f82 0x92bd945b85b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z738 : W := mkw 0x00400188926afdb4 0x300400188926afdb 0x01800000003ffff7 0xe01800000003ffff

def z739 : W := mkw 0x1ffffe776d88b000 0x01ffffe776d88b00 0xfe7fffffffc03c08 0x9fe7fffffffc03c0

def z740 : W := mkw 0x245965b85b6e2fc3 0x9245965b85b6e2fc 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z741 : W := mkw 0x842c68cd84374251 0x0842c68cd8437425 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z742 : W := mkw 0x0fbffe776d800051 0x00fbffe776d80005 0xfeffffffffc00078 0x3feffffffffc0007

def z743 : W := mkw 0x042c68550e1502d1 0x8042c68550e1502d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z744 : W := mkw 0x73fff776691dbb60 0x073fff776691dbb6 0xffffffffffffffff 0xffffffffffffffff

def z745 : W := mkw 0x825380eef02af400 0x7825380eef02af40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z746 : W := mkw 0x001bc43269000000 0x0001bc4326900000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z747 : W := mkw 0x7ffd647c491f2242 0x97ffd647c491f224 0x88380078001e0002 0x088380078001e000

def z748 : W := mkw 0x8b9396aae3b742d1 0x88b9396aae3b742d 0x1381870071ffc3ff 0x61381870071ffc3f

def z749 : W := mkw 0xa4752d65d5596d53 0x1a4752d65d5596d5 0x5387bf07f1c1fc79 0xa5387bf07f1c1fc7

def z750 : W := mkw 0x025100ee702a2400 0x1025100ee702a240 0x887980fff03e3c06 0x9887980fff03e3c0

def z751 : W := mkw 0x70401300001dbb60 0x070401300001dbb6 0x31807f00003ffff7 0xe31807f00003ffff

def z752 : W := mkw 0x0e0008ffffe24496 0xb0e0008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z753 : W := mkw 0x0000088bb6e24496 0xb0000088bb6e2449 0x06000087ffc00008 0x006000087ffc0000

def z754 : W := mkw 0x640869110e040bf1 0x8640869110e040bf 0x248078000e0003f0 0x6248078000e0003f

def z755 : W := mkw 0x00029b83b6e04d90 0x000029b83b6e04d9 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z756 : W := mkw 0x0e0008776d800000 0x00e0008776d80000 0x3e41c7ffffc00008 0x13e41c7ffffc0000

def z757 : W := mkw 0x7ffffe776d882000 0x07ffffe776d88200 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z758 : W := mkw 0x0f0afe776d800000 0x00f0afe776d80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z759 : W := mkw 0x0d087f110fc40bf5 0x80d087f110fc40bf 0x36807f000fc003f8 0x636807f000fc003f

def z760 : W := mkw 0x9fa6ba47a491d051 0x69fa6ba47a491d05 0x418638078001c071 0x2418638078001c07

def z761 : W := mkw 0x0fb79e776d800000 0x00fb79e776d80000 0xde7f87ffffc00008 0x1de7f87ffffc0000

def z762 : W := mkw 0x1fa6ba4724919000 0x01fa6ba472491900 0x410638078001c001 0x0410638078001c00

def z763 : W := mkw 0x01bff70000159b60 0x001bff70000159b6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z764 : W := mkw 0xd5a6ba47a491d075 0x2d5a6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z765 : W := mkw 0x01bffe336d800000 0x001bffe336d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z766 : W := mkw 0x20084d110fc40b96 0x820084d110fc40b9 0x360047000fc00388 0x4360047000fc0038

def z767 : W := mkw 0xaffd647c491f2243 0x9affd647c491f224 0x88380078001e0002 0x088380078001e000

def z768 : W := mkw 0x9ffd647c491f2241 0xd9ffd647c491f224 0x88380078001e0002 0x088380078001e000

def z769 : W := mkw 0x71fff702201dbb60 0x071fff702201dbb6 0xf1ffff87f03ffff7 0xff1ffff87f03ffff

def z770 : W := mkw 0x71fff70000ddbb64 0x071fff70000ddbb6 0xf3ffff0001ffffff 0xff3ffff0001fffff

def z771 : W := mkw 0x716c7700001dbb60 0x0716c7700001dbb6 0xf1fe7f00003ffff7 0xff1fe7f00003ffff

def z772 : W := mkw 0x0053932270c8bd24 0x30053932270c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z773 : W := mkw 0x820008ffffe24496 0xf820008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z774 : W := mkw 0xb0400188927fffd3 0xfb0400188927fffd 0x01800000003ffff7 0xe01800000003ffff

def z775 : W := mkw 0x71e6b300001dbb60 0x071e6b300001dbb6 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z776 : W := mkw 0x706ef300001dbb60 0x0706ef300001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z777 : W := mkw 0x0faefa572c800000 0x00faefa572c80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z778 : W := mkw 0x1ffffe776d882000 0x51ffffe776d88200 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z779 : W := mkw 0xb6fd647c491f2243 0xdb6fd647c491f224 0x88380078001e0002 0x088380078001e000

def z780 : W := mkw 0x92f792eef03bf400 0x792f792eef03bf40 0xf97ffffff03ffc07 0x9f97ffffff03ffc0

def z781 : W := mkw 0x8e0008ffffe24495 0xa8e0008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z782 : W := mkw 0x205944b8592e2602 0x9205944b8592e260 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z783 : W := mkw 0x0fbffe776d950240 0x00fbffe776d95024 0xfe7fffffffde000a 0x1fe7fffffffde000

def z784 : W := mkw 0x840008dfbe224491 0xa840008dfbe22449 0x0c0000fffe000000 0x00c0000fffe00000

def z785 : W := mkw 0x7e4009776d9dbb60 0x07e4009776d9dbb6 0x0f8000ffffffffff 0xe0f8000fffffffff

def z786 : W := mkw 0x842c68dd8ef742d5 0x8842c68dd8ef742d 0xeffe78ff8fffc3ff 0x7effe78ff8fffc3f

def z787 : W := mkw 0x70ffe100001dbb60 0x070ffe100001dbb6 0xe1fff800003ffff7 0xfe1fff800003ffff

def z788 : W := mkw 0x00029b819660ddb0 0x000029b819660ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z789 : W := mkw 0x51fff200001db260 0x051fff200001db26 0xe1fff800003ffff7 0xfe1fff800003ffff

def z790 : W := mkw 0xa0400188927f6f82 0x9a0400188927f6f8 0x01000000003fff87 0xc01000000003fff8

def z791 : W := mkw 0x0f197e776d800000 0x00f197e776d80000 0xbe79ffffffc00008 0x1be79ffffffc0000

def z792 : W := mkw 0x840848dd8e264291 0x8840848dd8e26429 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z793 : W := mkw 0x71dbf700001dbb60 0x071dbf700001dbb6 0x3181ff00003ffff7 0xe3181ff00003ffff

def z794 : W := mkw 0xe30877eef0264f60 0x7e30877eef0264f6 0x38807ffff00003f0 0x638807ffff00003f

def z795 : W := mkw 0x90400188927bfd80 0x790400188927bfd8 0x01000000003fff87 0xc01000000003fff8

def z796 : W := mkw 0x92f784eef13bf400 0x792f784eef13bf40 0xdb7f87fff1fffc0f 0x9db7f87fff1fffc0

def z797 : W := mkw 0x92f780eef03bf451 0x792f780eef03bf45 0xc9ff80fff03ffc77 0xbc9ff80fff03ffc7

def z798 : W := mkw 0x7ffff744001dbb60 0x07ffff744001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z799 : W := mkw 0x71dbd700000cbb20 0x071dbd700000cbb2 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z800 : W := mkw 0x205945b85b6e2f82 0x9205945b85b6e2f8 0x9e3987f87fde3c0a 0x89e3987f87fde3c0

def z801 : W := mkw 0x822680eef033d400 0x7822680eef033d40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z802 : W := mkw 0x0fbffe776d840240 0x00fbffe776d84024 0xfeffffffffc003f8 0x7feffffffffc003f

def z803 : W := mkw 0x240869110e440bd3 0x8240869110e440bd 0x248078000e0003f0 0x6248078000e0003f

def z804 : W := mkw 0x0e2efa776d800000 0x00e2efa776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z805 : W := mkw 0x92f780eef27bf482 0xf92f780eef27bf48 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z806 : W := mkw 0x0219447669000000 0x0021944766900000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z807 : W := mkw 0xd5ac68dd8e3742d1 0x8d5ac68dd8e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z808 : W := mkw 0x51aef30000159b60 0x051aef30000159b6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z809 : W := mkw 0xa05945b8db6e6f82 0xfa05945b8db6e6f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z810 : W := mkw 0x90f780ceb03bf400 0x290f780ceb03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z811 : W := mkw 0x0bb79e6765800000 0x00bb79e676580000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z812 : W := mkw 0x842c68dd8c374240 0x0842c68dd8c37424 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z813 : W := mkw 0x807500cc803b6000 0x0807500cc803b600 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z814 : W := mkw 0x70642100001dbb60 0x070642100001dbb6 0x41863800003ffff7 0xe41863800003ffff

def z815 : W := mkw 0x000841b85b660f82 0x9000841b85b660f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z816 : W := mkw 0x807780eef03bf400 0x3807780eef03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z817 : W := mkw 0x925100eef03bf400 0x7925100eef03bf40 0x897980fff03ffc07 0x9897980fff03ffc0

def z818 : W := mkw 0x71d39700001dbb60 0x071d39700001dbb6 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z819 : W := mkw 0x8e0008ffffa24491 0xf8e0008ffffa2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z820 : W := mkw 0x802408cd863742d1 0x8802408cd863742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z821 : W := mkw 0x70429300001dbb60 0x070429300001dbb6 0x41863800003ffff7 0xe41863800003ffff

def z822 : W := mkw 0x8fac68dd8e3742d1 0x88fac68dd8e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z823 : W := mkw 0x92f7806ee01bf000 0x792f7806ee01bf00 0xc97f807f803ffc07 0x9c97f807f803ffc0

def z824 : W := mkw 0xdfa6ba47a491d071 0x0dfa6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z825 : W := mkw 0x840008dd9e224491 0xf840008dd9e22449 0x0c0000ff8e000000 0x00c0000ff8e00000

def z826 : W := mkw 0x842c68dd8e3742d1 0x8842c68dd8e3742d 0xc9be387f803fc3f7 0x6c9be387f803fc3f

def z827 : W := mkw 0x9ff7a0eef03bf400 0x79ff7a0eef03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z828 : W := mkw 0x71fd6c83b6fd66d4 0x271fd6c83b6fd66d 0x86380087ffde000a 0x086380087ffde000

def z829 : W := mkw 0x1ffffe776d9db240 0x01ffffe776d9db24 0xffffffffffffffff 0xffffffffffffffff

def z830 : W := mkw 0x92f792eef03bf420 0x792f792eef03bf42 0xc9ffb8fff03ffc77 0xbc9ffb8fff03ffc7

def z831 : W := mkw 0x20085f110fc40b82 0x820085f110fc40b8 0x36007f000fc00388 0x436007f000fc0038

def z832 : W := mkw 0x80029b8bb6e2ddb4 0x780029b8bb6e2ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z833 : W := mkw 0xf5d39fdd8e2af9b1 0x8f5d39fdd8e2af9b 0x1c0187ff8e003c00 0x81c0187ff8e003c0

def z834 : W := mkw 0x7ffff774491dbb60 0x07ffff774491dbb6 0xfffffff87fffffff 0xffffffff87ffffff

def z835 : W := mkw 0xf0400188927ffff3 0x9f0400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z836 : W := mkw 0x0e110c776d800000 0x00e110c776d80000 0x1e0187ffffc00008 0x01e0187ffffc0000

def z837 : W := mkw 0x16dbe8337e0cb6d1 0xf16dbe8337e0cb6d 0x2481f8007e003ff0 0xe2481f8007e003ff

def z838 : W := mkw 0x002c610000159b60 0x0002c610000159b6 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z839 : W := mkw 0x2d5965b85b6e2f82 0x92d5965b85b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z840 : W := mkw 0x03bffe6764800000 0x003bffe676480000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z841 : W := mkw 0x20400188926eff82 0xb20400188926eff8 0x01000000003fff87 0xc01000000003fff8

def z842 : W := mkw 0x907500ecd03bf400 0x7907500ecd03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z843 : W := mkw 0x73fff746201dbb60 0x073fff746201dbb6 0xf1ffff07803ffff7 0xff1ffff07803ffff

def z844 : W := mkw 0x007d6000001d2240 0x0007d6000001d224 0xe1fff800003ffff7 0xfe1fff800003ffff

def z845 : W := mkw 0x92f780eef27bf480 0x792f780eef27bf48 0xcf7f80fffffffc0f 0x9cf7f80fffffffc0

def z846 : W := mkw 0x00029b03b6c0ddb4 0x200029b03b6c0ddb 0x7787ff07ffc1fff9 0xe7787ff07ffc1fff

def z847 : W := mkw 0x92f780eef03bf400 0x792f780eef03bf40 0xc93e007f803ffc07 0x8c93e007f803ffc0

def z848 : W := mkw 0x615bf700000cbb60 0x0615bf700000cbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z849 : W := mkw 0x1ffffe776d992000 0x01ffffe776d99200 0xfe7fffffffde000a 0x1fe7fffffffde000

def z850 : W := mkw 0x20594500000c2b00 0x020594500000c2b0 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z851 : W := mkw 0xf3fd647c491f2242 0xdf3fd647c491f224 0x88380078001e0002 0x088380078001e000

def z852 : W := mkw 0x92f780eef03bf400 0x792f780eef03bf40 0x883980fff01e3c02 0x8883980fff01e3c0

def z853 : W := mkw 0x71d945b85b6e2f82 0x971d945b85b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z854 : W := mkw 0x005393000008b920 0x0005393000008b92 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z855 : W := mkw 0x842428cd863340d1 0x0842428cd863340d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z856 : W := mkw 0x10f780440019b000 0x010f780440019b00 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z857 : W := mkw 0x926400eef03bf400 0x7926400eef03bf40 0xc97e00fff03ffc07 0x9c97e00fff03ffc0

def z858 : W := mkw 0x0026930000119920 0x0002693000011992 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z859 : W := mkw 0x21fff700000cbb20 0x021fff700000cbb2 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z860 : W := mkw 0x842c685d8c174251 0x8842c685d8c17425 0xe9fe787f803fc3f7 0x7e9fe787f803fc3f

def z861 : W := mkw 0x0fa6ba776d800000 0x00fa6ba776d80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z862 : W := mkw 0xb2aec556ab55db82 0xeb2aec556ab55db8 0x770647078fc1c389 0x4770647078fc1c38

def z863 : W := mkw 0x0f2c7e776d800000 0x00f2c7e776d80000 0xfe7e7fffffc00008 0x1fe7e7fffffc0000

def z864 : W := mkw 0x04029a572c800000 0x004029a572c80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z865 : W := mkw 0x0000018812620d80 0x00000018812620d8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z866 : W := mkw 0x0fbd65f4db60ddb4 0x20fbd65f4db60ddb 0x89b800780021fff5 0xe89b800780021fff

def z867 : W := mkw 0x92f7806e701bb400 0x792f7806e701bb40 0xc87f80fff01e3c02 0x9c87f80fff01e3c0

def z868 : W := mkw 0x8000018892774fd1 0x88000018892774fd 0x01800000003ffff7 0xe01800000003ffff

def z869 : W := mkw 0xa0400188927ffff7 0xba0400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z870 : W := mkw 0x842c68558c154251 0x0842c68558c15425 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z871 : W := mkw 0x10fff300001dbb60 0x010fff300001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z872 : W := mkw 0x002c604400150240 0x0002c60440015024 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z873 : W := mkw 0x5fa6ba47a491d074 0x25fa6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z874 : W := mkw 0x842c685d0c170241 0x8842c685d0c17024 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z875 : W := mkw 0x5ffffe776d99b060 0x05ffffe776d99b06 0xfffffffffffffc7f 0xbfffffffffffffc7

def z876 : W := mkw 0x207ff700001dbb60 0x0207ff700001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z877 : W := mkw 0x00029b83b4a0dd20 0x200029b83b4a0dd2 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z878 : W := mkw 0x204841981a6e2f82 0x9204841981a6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z879 : W := mkw 0x11fff7000019b920 0x011fff7000019b92 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z880 : W := mkw 0x24087f110fc40bf7 0x824087f110fc40bf 0x36807f000fc003f8 0x636807f000fc003f

def z881 : W := mkw 0x00194c314d000000 0x000194c314d00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z882 : W := mkw 0x842c68dd9e7746d5 0xa842c68dd9e7746d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z883 : W := mkw 0x20594538594e2f02 0x920594538594e2f0 0xbe79c7f87fde3c0a 0x9be79c7f87fde3c0

def z884 : W := mkw 0x21fff700001d2b40 0x021fff700001d2b4 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z885 : W := mkw 0x73d397226008b920 0x073d397226008b92 0x1001870070003c00 0x81001870070003c0

def z886 : W := mkw 0x2d087f110d840b00 0x02d087f110d840b0 0x36007f000fc00388 0x436007f000fc0038

def z887 : W := mkw 0x73fff702201dbb60 0x673fff702201dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z888 : W := mkw 0x00029b8336e09da0 0x000029b8336e09da 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z889 : W := mkw 0x11fff600001db240 0x011fff600001db24 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z890 : W := mkw 0x92f780ecc03bf000 0x592f780ecc03bf00 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z891 : W := mkw 0x00029b8bb6e2ddb6 0xb00029b8bb6e2ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z892 : W := mkw 0x842428cd863742d1 0x8842428cd863742d 0xc9fe38ff803fc3f7 0x7c9fe38ff803fc3f

def z893 : W := mkw 0x92f500eef03b6400 0x792f500eef03b640 0x887980fff03e3c06 0x9887980fff03e3c0

def z894 : W := mkw 0x92f780eef0fbf404 0x792f780eef0fbf40 0xcb7f80fff1fffc0f 0x9cb7f80fff1fffc0

def z895 : W := mkw 0x71fff720411dbb60 0x071fff720411dbb6 0xf3ffff0071ffffff 0xff3ffff0071fffff

def z896 : W := mkw 0x2fbffe776d840202 0x82fbffe776d84020 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z897 : W := mkw 0x92f500ecd03bf400 0x792f500ecd03bf40 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z898 : W := mkw 0x842408dd8e334091 0x8842408dd8e33409 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z899 : W := mkw 0x7bfff766619dbb60 0x07bfff766619dbb6 0xfbfffffff1ffffff 0xffbfffffff1fffff

def z900 : W := mkw 0x040869110e440bd1 0x8040869110e440bd 0x36807f000fc003f8 0x636807f000fc003f

def z901 : W := mkw 0xa0400188926e6f82 0xfa0400188926e6f8 0x00000000003e3f86 0xc00000000003e3f8

def z902 : W := mkw 0x7bd3972271c8bd24 0x27bd3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z903 : W := mkw 0x71fff730491dbb60 0x071fff730491dbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z904 : W := mkw 0xf3fff744001dbb60 0x4f3fff744001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z905 : W := mkw 0x92f780eef17bf402 0x792f780eef17bf40 0xcb7f80fff1fffc0f 0x9cb7f80fff1fffc0

def z906 : W := mkw 0x03bff67669000000 0x003bff6766900000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z907 : W := mkw 0x842c68dd9e7746d1 0x8842c68dd9e7746d 0xeffe78ffffffc3ff 0x7effe78ffffffc3f

def z908 : W := mkw 0x96ac68dd8e3742d1 0xc96ac68dd8e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z909 : W := mkw 0x0fb7ba6764800000 0x00fb7ba676480000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z910 : W := mkw 0x005100a8502a2400 0x1005100a8502a240 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z911 : W := mkw 0x802400cc9033d400 0x2802400cc9033d40 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z912 : W := mkw 0x92f780eef03bf400 0x792f780eef03bf40 0xe9fff8fff03ffff7 0xfe9fff8fff03ffff

def z913 : W := mkw 0x0e084c776d800000 0x00e084c776d80000 0x3e0047ffffc00008 0x03e0047ffffc0000

def z914 : W := mkw 0x82b780eef033d400 0x282b780eef033d40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z915 : W := mkw 0x92f780eef27bf494 0x792f780eef27bf49 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z916 : W := mkw 0x842c6cdd8f3742d1 0x8842c6cdd8f3742d 0xfffe7fff8fffc3ff 0x7fffe7fff8fffc3f

def z917 : W := mkw 0x02b7806660000000 0x002b780666000000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z918 : W := mkw 0x840008fdde224491 0x9840008fdde22449 0x0c0000fffe000000 0x00c0000fffe00000

def z919 : W := mkw 0xfffd647c491f2240 0x5fffd647c491f224 0x88380078001e0002 0x088380078001e000

def z920 : W := mkw 0x71fd6500001dbb60 0x071fd6500001dbb6 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z921 : W := mkw 0x802c60cc823742d1 0x8802c60cc823742d 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z922 : W := mkw 0x005101b85b6a2d82 0x9005101b85b6a2d8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z923 : W := mkw 0xd2f780eef03bf460 0x7d2f780eef03bf46 0xc9ff80fff03ffc77 0xbc9ff80fff03ffc7

def z924 : W := mkw 0x80269a47a491d034 0x280269a47a491d03 0x418638078001c071 0x2418638078001c07

def z925 : W := mkw 0x8e0008ffffe24494 0x78e0008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z926 : W := mkw 0x617d7700001d2b60 0x0617d7700001d2b6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z927 : W := mkw 0x0fb7be776d800000 0x00fb7be776d80000 0x5e07bfffffc00008 0x05e07bfffffc0000

def z928 : W := mkw 0x92f7806ef01bf400 0x792f7806ef01bf40 0xc93f807ff01ffc03 0x8c93f807ff01ffc0

def z929 : W := mkw 0x0e1bde776d800000 0x00e1bde776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z930 : W := mkw 0x0e001a776d800000 0x00e001a776d80000 0x3e007fffffc00008 0x03e007fffffc0000

def z931 : W := mkw 0x205945b8db6e6f92 0x9205945b8db6e6f9 0xbff9c7f87fffffff 0xfbff9c7f87ffffff

def z932 : W := mkw 0x92f500eef03bf400 0x792f500eef03bf40 0x893800fff03ffc07 0x8893800fff03ffc0

def z933 : W := mkw 0x04194c754d000000 0x004194c754d00000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z934 : W := mkw 0x0f9bfe776d800000 0x00f9bfe776d80000 0x3e01ffffffc00008 0x03e01ffffffc0000

def z935 : W := mkw 0x20400188926e6f92 0x920400188926e6f9 0x01800000003ffff7 0xe01800000003ffff

def z936 : W := mkw 0x00029b0334c09d24 0x200029b0334c09d2 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z937 : W := mkw 0x8e0008ffffe24493 0x98e0008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z938 : W := mkw 0xfffd647c491f2241 0x8fffd647c491f224 0x88380078001e0002 0x088380078001e000

def z939 : W := mkw 0x001945b85b660f80 0x8001945b85b660f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z940 : W := mkw 0x20594538490e2b02 0x920594538490e2b0 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z941 : W := mkw 0x6d087f110f840bf1 0x86d087f110f840bf 0x36807f000fc003f8 0x636807f000fc003f

def z942 : W := mkw 0x4fbffe776d800060 0x04fbffe776d80006 0xfeffffffffc00078 0x3feffffffffc0007

def z943 : W := mkw 0x615965b85b6e2fc2 0x9615965b85b6e2fc 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z944 : W := mkw 0x7ffff776691dbb60 0x07ffff776691dbb6 0xf9fffffff03ffff7 0xff9fffffff03ffff

def z945 : W := mkw 0x042c68dd0e3702c0 0x8042c68dd0e3702c 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z946 : W := mkw 0x2d087f110fc40bb6 0x82d087f110fc40bb 0x36807f000fc003f8 0x636807f000fc003f

def z947 : W := mkw 0x0b9bde336d800000 0x00b9bde336d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z948 : W := mkw 0x040868998e2642d1 0x8040868998e2642d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z949 : W := mkw 0x9bf792eef0bbf400 0x79bf792eef0bbf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z950 : W := mkw 0x205945b84b2e2b80 0x8205945b84b2e2b8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z951 : W := mkw 0x75fff754081dbb60 0x075fff754081dbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z952 : W := mkw 0x6fbffe776d840240 0x06fbffe776d84024 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z953 : W := mkw 0x205945385b4e2f82 0x9205945385b4e2f8 0xbe39c7787fde3f8a 0xcbe39c7787fde3f8

def z954 : W := mkw 0x71fff710091dbb60 0x071fff710091dbb6 0xf7ffff000fffffff 0xff7ffff000ffffff

def z955 : W := mkw 0x02bfde776d800000 0x002bfde776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z956 : W := mkw 0x80029b8bb6e2ddb5 0xa80029b8bb6e2ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z957 : W := mkw 0x106c6000001db240 0x0106c6000001db24 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z958 : W := mkw 0x000ada132c800000 0x0000ada132c80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z959 : W := mkw 0x10f780aaf03bf400 0x310f780aaf03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z960 : W := mkw 0x8fbffe776d910041 0x08fbffe776d91004 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z961 : W := mkw 0x24086d110e040bd1 0x824086d110e040bd 0x34807f000e0003f0 0x634807f000e0003f

def z962 : W := mkw 0x71fff720401dbb60 0x071fff720401dbb6 0xf9fffff8703ffff7 0xff9fffff8703ffff

def z963 : W := mkw 0x93f796eef03bf400 0x793f796eef03bf40 0xd97f87fff03ffc07 0x9d97f87fff03ffc0

def z964 : W := mkw 0x65087f110c040b60 0x065087f110c040b6 0x34807f000e0003f0 0x634807f000e0003f

def z965 : W := mkw 0x65087f110f440bf3 0x865087f110f440bf 0x36807f000fc003f8 0x636807f000fc003f

def z966 : W := mkw 0x0b829b83b6e0ddb4 0x20b829b83b6e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z967 : W := mkw 0x92f780eee03bf000 0x092f780eee03bf00 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z968 : W := mkw 0x0002930000159b60 0x00002930000159b6 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z969 : W := mkw 0x0fbffe776d809024 0x20fbffe776d80902 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z970 : W := mkw 0x5fbffe776d959260 0x05fbffe776d95926 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z971 : W := mkw 0x70486100001dbb60 0x070486100001dbb6 0x21807800003ffff7 0xe21807800003ffff

def z972 : W := mkw 0x71fff702209dbb60 0x071fff702209dbb6 0xf3ffff0071ffffff 0xff3ffff0071fffff

def z973 : W := mkw 0x71ffe400001db240 0x071ffe400001db24 0xe1fff800003ffff7 0xfe1fff800003ffff

def z974 : W := mkw 0x8c2c68dd8fb742d1 0x88c2c68dd8fb742d 0xeffe78ff8fffc3ff 0x7effe78ff8fffc3f

def z975 : W := mkw 0x8000088bb6e24495 0xa8000088bb6e2449 0x06000087ffc00008 0x006000087ffc0000

def z976 : W := mkw 0x8000088bb6e24494 0x78000088bb6e2449 0x06000087ffc00008 0x006000087ffc0000

def z977 : W := mkw 0x0f939e776d800000 0x00f939e776d80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z978 : W := mkw 0x802c60dc8a3742c0 0x8802c60dc8a3742c 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z979 : W := mkw 0x205945304b4c2b82 0x8205945304b4c2b8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z980 : W := mkw 0x205101a8526e2f82 0x9205101a8526e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z981 : W := mkw 0x0e029a776d800000 0x00e029a776d80000 0x1e0187ffffc00008 0x01e0187ffffc0000

def z982 : W := mkw 0x5fbffe776d910040 0x05fbffe776d91004 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z983 : W := mkw 0x70400100001dbb60 0x070400100001dbb6 0x61c67800003ffff7 0xf61c67800003ffff

def z984 : W := mkw 0x92f7a0eef03bf440 0x792f7a0eef03bf44 0xc9ffb8fff03ffc77 0xbc9ffb8fff03ffc7

def z985 : W := mkw 0x2bd3972271c8bd26 0x32bd3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z986 : W := mkw 0x2d087f110fc40bd3 0x82d087f110fc40bd 0x36807f000fc003f8 0x636807f000fc003f

def z987 : W := mkw 0x842c68dd8e3742d1 0x8842c68dd8e3742d 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z988 : W := mkw 0x96a6ba47a491d075 0x696a6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z989 : W := mkw 0x0fbd6c776d800000 0x00fbd6c776d80000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z990 : W := mkw 0x0fbffe776d809000 0x00fbffe776d80900 0xff7fffffffe1fc0d 0x9ff7fffffffe1fc0

def z991 : W := mkw 0x24084d110f440b93 0x824084d110f440b9 0x360047000fc00388 0x4360047000fc0038

def z992 : W := mkw 0x00029b83a6a0d9b0 0x000029b83a6a0d9b 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z993 : W := mkw 0x0faefe776d800000 0x00faefe776d80000 0x7e067fffffc00008 0x07e067fffffc0000

def z994 : W := mkw 0x0ebfcc776d800000 0x00ebfcc776d80000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z995 : W := mkw 0x800008cfb6e24494 0x2800008cfb6e2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z996 : W := mkw 0x00085b110ec40bb4 0x800085b110ec40bb 0x36807f000fc003f8 0x636807f000fc003f

def z997 : W := mkw 0x840008dd9e624491 0x8840008dd9e62449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z998 : W := mkw 0x82f780eef02a6400 0x782f780eef02a640 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z999 : W := mkw 0x003d447449000000 0x0003d44744900000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z1000 : W := mkw 0x205945b8db6e6f96 0xb205945b8db6e6f9 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1001 : W := mkw 0x10f780000019b000 0x010f780000019b00 0xe1fff800003ffff7 0xfe1fff800003ffff

def z1002 : W := mkw 0xe52c6cdd8e3742d1 0x8e52c6cdd8e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1003 : W := mkw 0x205945b85b6e2fb6 0x9205945b85b6e2fb 0xbef9c7f87ffe3ffe 0xfbef9c7f87ffe3ff

def z1004 : W := mkw 0x714af700001dbb60 0x0714af700001dbb6 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z1005 : W := mkw 0xdfa6ba47a491d060 0x6dfa6ba47a491d06 0x418638078001c071 0x2418638078001c07

def z1006 : W := mkw 0x9bf784eef13bf400 0x79bf784eef13bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1007 : W := mkw 0x7ffffe776d9db240 0x07ffffe776d9db24 0xff7ffffffffffc0f 0x9ff7ffffffffffc0

def z1008 : W := mkw 0x71eef300001dbb60 0x071eef300001dbb6 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z1009 : W := mkw 0x906400cc803bf000 0x0906400cc803bf00 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z1010 : W := mkw 0x0eb79a776d800000 0x00eb79a776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1011 : W := mkw 0x73fff764401dbb60 0x073fff764401dbb6 0xf9ffff78003ffff7 0xff9ffff78003ffff

def z1012 : W := mkw 0xa42c6cdd8f3742d3 0x8a42c6cdd8f3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1013 : W := mkw 0x8fa6ba47a491d075 0x28fa6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z1014 : W := mkw 0x9fa6ba47a491d034 0x69fa6ba47a491d03 0x418638078001c071 0x2418638078001c07

def z1015 : W := mkw 0x802680cc8033d000 0x0802680cc8033d00 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z1016 : W := mkw 0x92f500ecd03b6400 0x592f500ecd03b640 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1017 : W := mkw 0x842c68dd9e7746d3 0x9842c68dd9e7746d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1018 : W := mkw 0x905380aaf03bf400 0x7905380aaf03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1019 : W := mkw 0x0fbd7e776d800000 0x00fbd7e776d80000 0xbe387fffffc00008 0x0be387fffffc0000

def z1020 : W := mkw 0x71eef700001dbb60 0x071eef700001dbb6 0x71867f00003ffff7 0xe71867f00003ffff

def z1021 : W := mkw 0x20594530594c2f02 0x120594530594c2f0 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1022 : W := mkw 0x842c68dd9e3746d1 0xf842c68dd9e3746d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1023 : W := mkw 0xf0400188927fffe2 0xff0400188927fffe 0x01800000003ffff7 0xe01800000003ffff

def z1024 : W := mkw 0x71fff720411dbb62 0x171fff720411dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1025 : W := mkw 0x71fff710081dbb60 0x071fff710081dbb6 0xfdfffff80e3ffff7 0xffdfffff80e3ffff

def z1026 : W := mkw 0x0000088986224090 0x0000008898622409 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1027 : W := mkw 0x71597700001dbb60 0x071597700001dbb6 0xb1f9ff00003ffff7 0xfb1f9ff00003ffff

def z1028 : W := mkw 0x92f780eef23bf491 0xf92f780eef23bf49 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1029 : W := mkw 0x5fbffe776d809020 0x05fbffe776d80902 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1030 : W := mkw 0x0f001e776d800000 0x00f001e776d80000 0x1e0007ffffc00008 0x01e0007ffffc0000

def z1031 : W := mkw 0x71f797000019b920 0x071f797000019b92 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1032 : W := mkw 0x005944b85b2e2680 0x9005944b85b2e268 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1033 : W := mkw 0x00028983b660dd90 0x200028983b660dd9 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1034 : W := mkw 0x92f780ee703b2400 0x592f780ee703b240 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z1035 : W := mkw 0x32d3972271c8bd26 0x732d3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z1036 : W := mkw 0x0fbffe776d840241 0x80fbffe776d84024 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1037 : W := mkw 0x205945b85b6e2f82 0x9205945b85b6e2f8 0xfffffff87fffffff 0xffffffff87ffffff

def z1038 : W := mkw 0x7bd3972271c8bd22 0x17bd3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z1039 : W := mkw 0x206c6100001d2b40 0x0206c6100001d2b4 0xe1fe7800003ffff7 0xfe1fe7800003ffff

def z1040 : W := mkw 0x605945b85b6e2fe2 0x9605945b85b6e2fe 0xbef9c7f87ffe3ffe 0xfbef9c7f87ffe3ff

def z1041 : W := mkw 0x906680ceb03bf400 0x7906680ceb03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1042 : W := mkw 0x92f792eef0bbf424 0x792f792eef0bbf42 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1043 : W := mkw 0x06bffa776c800000 0x006bffa776c80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1044 : W := mkw 0x7bd397227188bd20 0x77bd397227188bd2 0x1201870071c03c08 0x81201870071c03c0

def z1045 : W := mkw 0x71fff702209dbb64 0x271fff702209dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1046 : W := mkw 0xd3a6ba47a491d074 0x6d3a6ba47a491d07 0x418638078001c071 0x2418638078001c07

def z1047 : W := mkw 0x000008abf6e24494 0x3000008abf6e2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z1048 : W := mkw 0x0000089bbee24494 0xa0000089bbee2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z1049 : W := mkw 0x75fff710081dbb61 0x875fff710081dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1050 : W := mkw 0x00029b03a480d934 0x200029b03a480d93 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1051 : W := mkw 0x0059443049082000 0x0005944304908200 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z1052 : W := mkw 0x92f780eef03bf434 0x792f780eef03bf43 0xc9ff80fff03ffc77 0xbc9ff80fff03ffc7

def z1053 : W := mkw 0x205965b85b6e2fc2 0x9205965b85b6e2fc 0xbef9fff87ffe3ffe 0xfbef9fff87ffe3ff

def z1054 : W := mkw 0x12f780ee703bb400 0x112f780ee703bb40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1055 : W := mkw 0x042c68550c000000 0x0042c68550c00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1056 : W := mkw 0x00029b0326c099b4 0x000029b0326c099b 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1057 : W := mkw 0x92f7806e601bb000 0x592f7806e601bb00 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1058 : W := mkw 0x70f79300001dbb60 0x070f79300001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1059 : W := mkw 0x0fbfe47669000000 0x00fbfe4766900000 0xfe7fc7ffffc00008 0x1fe7fc7ffffc0000

def z1060 : W := mkw 0x0fbffe776d800034 0x00fbffe776d80003 0xfeffffffffc00078 0x3feffffffffc0007

def z1061 : W := mkw 0x042c68dd8e264290 0x8042c68dd8e26429 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1062 : W := mkw 0x005941b85a6e2f80 0x9005941b85a6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1063 : W := mkw 0x205945b85b6e2fd3 0x9205945b85b6e2fd 0xbef9c7f87ffe3ffe 0xfbef9c7f87ffe3ff

def z1064 : W := mkw 0x92f780cea03bf000 0x692f780cea03bf00 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z1065 : W := mkw 0x840008ffffe24497 0xb840008ffffe2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z1066 : W := mkw 0x0ffffe776d882000 0x00ffffe776d88200 0xfe7ffffffffe3c0e 0x9fe7ffffffffe3c0

def z1067 : W := mkw 0x92f780eef03bf400 0x792f780eef03bf40 0xff7fc7fffffffc0f 0x9ff7fc7fffffffc0

def z1068 : W := mkw 0x842c68dd9e3746d1 0x8842c68dd9e3746d 0xedfff8fffe3ffff7 0xfedfff8fffe3ffff

def z1069 : W := mkw 0x005100a8d02a6400 0x1005100a8d02a640 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1070 : W := mkw 0x000001889262ddb6 0xb000001889262ddb 0x018000000021fff5 0xe018000000021fff

def z1071 : W := mkw 0x040869110e440bf5 0x8040869110e440bf 0x248078000e0003f0 0x6248078000e0003f

def z1072 : W := mkw 0x7ffffe776d9d2240 0x07ffffe776d9d224 0xffffffffffffc3ff 0x7ffffffffffffc3f

def z1073 : W := mkw 0x90f780cc903bf400 0x790f780cc903bf40 0xc97f80ff803ffc07 0x9c97f80ff803ffc0

def z1074 : W := mkw 0x840008dd9e624495 0xa840008dd9e62449 0x0c0000ff8e000000 0x00c0000ff8e00000

def z1075 : W := mkw 0x002c610000150b40 0x0002c610000150b4 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1076 : W := mkw 0x0fbffe776d809020 0x00fbffe776d80902 0xffffffffffc1c079 0x3ffffffffffc1c07

def z1077 : W := mkw 0x05bffe572c800000 0x005bffe572c80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1078 : W := mkw 0x0fbffe776d910000 0x00fbffe776d91000 0xff7fffffffffc00f 0x1ff7fffffffffc00

def z1079 : W := mkw 0x800848998e3742d1 0x8800848998e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1080 : W := mkw 0x007500ec502a2400 0x1007500ec502a240 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z1081 : W := mkw 0x70400188927ffff6 0xb70400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z1082 : W := mkw 0x802c68cd863742d0 0x0802c68cd863742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1083 : W := mkw 0x92f792eef0bbf400 0x792f792eef0bbf40 0xdb7f87fff1fffc0f 0x9db7f87fff1fffc0

def z1084 : W := mkw 0x002ee00000159240 0x0002ee0000015924 0xe1fff800003ffff7 0xfe1fff800003ffff

def z1085 : W := mkw 0x005100aaf02a6400 0x3005100aaf02a640 0x887980fff03e3c06 0x9887980fff03e3c0

def z1086 : W := mkw 0x00000983b6e04d94 0x200000983b6e04d9 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1087 : W := mkw 0x92a680ceb033d400 0x692a680ceb033d40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1088 : W := mkw 0xa05945b8db6e6f93 0x9a05945b8db6e6f9 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1089 : W := mkw 0x73fff722601dbb60 0x073fff722601dbb6 0xf1ffff00703ffff7 0xff1ffff00703ffff

def z1090 : W := mkw 0x0fbffe776d800000 0x00fbffe776d80000 0xffffffffffe1c3fd 0x7ffffffffffe1c3f

def z1091 : W := mkw 0x7ffffe776d9db260 0x07ffffe776d9db26 0xffffffffffdfc07b 0x3ffffffffffdfc07

def z1092 : W := mkw 0x92e680ceb03bf400 0x792e680ceb03bf40 0xc97e00ff803ffc07 0x9c97e00ff803ffc0

def z1093 : W := mkw 0x002c68998e3742d0 0x8002c68998e3742d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1094 : W := mkw 0xf5fff744001dbb61 0x0f5fff744001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1095 : W := mkw 0x04087b110e040bf1 0x804087b110e040bf 0x34807f000e0003f0 0x634807f000e0003f

def z1096 : W := mkw 0x12f780667019b400 0x712f780667019b40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1097 : W := mkw 0x65087f110ec40bf5 0x865087f110ec40bf 0x36807f000fc003f8 0x636807f000fc003f

def z1098 : W := mkw 0x79fff700019dbb60 0x079fff700019dbb6 0xf3ffff0001ffffff 0xff3ffff0001fffff

def z1099 : W := mkw 0x90f780ecd03bf400 0x190f780ecd03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1100 : W := mkw 0x000001889266dfb4 0xa000001889266dfb 0x01800000003ffff7 0xe01800000003ffff

def z1101 : W := mkw 0x043ffe776d800000 0x0043ffe776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1102 : W := mkw 0x82f780eef03b6400 0x182f780eef03b640 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1103 : W := mkw 0x005945b85b6a2d80 0x1005945b85b6a2d8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1104 : W := mkw 0x71f7b300001dbb60 0x071f7b300001dbb6 0xc1ffb800003ffff7 0xfc1ffb800003ffff

def z1105 : W := mkw 0x860008ffff624493 0xf860008ffff62449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z1106 : W := mkw 0x93f7b2eef03bf400 0x793f7b2eef03bf40 0xc97fb8fff03ffc07 0x9c97fb8fff03ffc0

def z1107 : W := mkw 0x92f78066e019f000 0x692f78066e019f00 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1108 : W := mkw 0x2ffffe776d8c2200 0x02ffffe776d8c220 0xfe7fffffffde000a 0x1fe7fffffffde000

def z1109 : W := mkw 0x12829b83b6e0ddb4 0x612829b83b6e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1110 : W := mkw 0x860008fffee24495 0xf860008fffee2449 0x0e0000ffffc00008 0x00e0000ffffc0000

def z1111 : W := mkw 0x1fbffe776d919000 0x01fbffe776d91900 0xff7fffffffc1c009 0x1ff7fffffffc1c00

def z1112 : W := mkw 0x30ffe500001dbb40 0x030ffe500001dbb4 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1113 : W := mkw 0x00029382b260dda0 0x200029382b260dda 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1114 : W := mkw 0x842c60dc88374241 0x8842c60dc8837424 0xe9fe78ff803fc3f7 0x7e9fe78ff803fc3f

def z1115 : W := mkw 0x73fff720401dbb60 0x573fff720401dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1116 : W := mkw 0x71f7b700001dbb60 0x071f7b700001dbb6 0x5187bf00003ffff7 0xe5187bf00003ffff

def z1117 : W := mkw 0x000009819660ddb4 0x2000009819660ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1118 : W := mkw 0x71fff700015dbb62 0x071fff700015dbb6 0xf3ffff0001ffffff 0xff3ffff0001fffff

def z1119 : W := mkw 0x042c68d58e3542d0 0x0042c68d58e3542d 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1120 : W := mkw 0x0d3d7e754d800000 0x00d3d7e754d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1121 : W := mkw 0x205945b8592e2f00 0x1205945b8592e2f0 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1122 : W := mkw 0x2c084d110fc40b82 0x82c084d110fc40b8 0x360047000fc00388 0x4360047000fc0038

def z1123 : W := mkw 0x24086d110f440b82 0x824086d110f440b8 0x36007f000fc00388 0x436007f000fc0038

def z1124 : W := mkw 0x205945b8596a2d02 0x1205945b8596a2d0 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z1125 : W := mkw 0x802c48dd8e374290 0x8802c48dd8e37429 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1126 : W := mkw 0xf0400188927ffff4 0x7f0400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z1127 : W := mkw 0x32d945b85b6e2f82 0xd32d945b85b6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1128 : W := mkw 0x842c685d8e1742d1 0x8842c685d8e1742d 0xedbe787f8e1fc3f3 0x6edbe787f8e1fc3f

def z1129 : W := mkw 0x200845981b660f82 0x8200845981b660f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1130 : W := mkw 0x800001889262ddb5 0xa800001889262ddb 0x018000000021fff5 0xe018000000021fff

def z1131 : W := mkw 0x800001889262ddb4 0x7800001889262ddb 0x018000000021fff5 0xe018000000021fff

def z1132 : W := mkw 0x0f9bde776d800000 0x00f9bde776d80000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z1133 : W := mkw 0x0e3d6c776d800000 0x00e3d6c776d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1134 : W := mkw 0x7ffff776699dbb60 0x07ffff776699dbb6 0xfbffff7871ffffff 0xffbffff7871fffff

def z1135 : W := mkw 0x00029a336d800000 0x000029a336d80000 0x7e47ffffffc00008 0x17e47ffffffc0000

def z1136 : W := mkw 0x842c68dd8f7742d3 0x8842c68dd8f7742d 0xeffe78ff8fffc3ff 0x7effe78ff8fffc3f

def z1137 : W := mkw 0x71fff700001dbb60 0x071fff700001dbb6 0xf7ffff807fffffff 0xff7ffff807ffffff

def z1138 : W := mkw 0x51f7b3000019b960 0x051f7b3000019b96 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1139 : W := mkw 0xf3f784eef03bf400 0x7f3f784eef03bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1140 : W := mkw 0x9af780eef1bbf400 0x79af780eef1bbf40 0xcb7f80fff1fffc0f 0x9cb7f80fff1fffc0

def z1141 : W := mkw 0x96f7a0eef03bf441 0x796f7a0eef03bf44 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1142 : W := mkw 0x12d380aaf02af400 0x712d380aaf02af40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1143 : W := mkw 0x205945a8526e2f80 0x1205945a8526e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1144 : W := mkw 0x12f780ee702ab400 0x712f780ee702ab40 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z1145 : W := mkw 0x205945b8db6e6f82 0x9205945b8db6e6f8 0xff7fc7ffffffff8f 0xdff7fc7ffffffff8

def z1146 : W := mkw 0x840008dd9e624493 0x9840008dd9e62449 0x0c0000ff8e000000 0x00c0000ff8e00000

def z1147 : W := mkw 0x0fbffe776d840200 0x00fbffe776d84020 0xfe7ffffffffe038e 0x5fe7ffffffffe038

def z1148 : W := mkw 0x005944b85b6a2482 0x9005944b85b6a248 0xbe79c7f87ffe3c0e 0x9be79c7f87ffe3c0

def z1149 : W := mkw 0x00029a83b6a0d490 0x200029a83b6a0d49 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1150 : W := mkw 0x05bffe754d000000 0x005bffe754d00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1151 : W := mkw 0xb2f784eef13bf402 0x7b2f784eef13bf40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1152 : W := mkw 0x71fff710091dbb62 0x871fff710091dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1153 : W := mkw 0x805100ecd02a6400 0x1805100ecd02a640 0x887980fff03e3c06 0x9887980fff03e3c0

def z1154 : W := mkw 0xf0400188927ffff5 0xaf0400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z1155 : W := mkw 0x7dfff710091dbb60 0x07dfff710091dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1156 : W := mkw 0x71403300001dbb60 0x071403300001dbb6 0x01803800003ffff7 0xe01803800003ffff

def z1157 : W := mkw 0x800001889273ddb4 0x2800001889273ddb 0x01800000003ffff7 0xe01800000003ffff

def z1158 : W := mkw 0x205945b05b6c2f80 0x0205945b05b6c2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1159 : W := mkw 0x842c68dd8e334090 0x0842c68dd8e33409 0xedfe78ff8e3fc3f7 0x7edfe78ff8e3fc3f

def z1160 : W := mkw 0xb0400188927fffb6 0xfb0400188927fffb 0x01800000003ffff7 0xe01800000003ffff

def z1161 : W := mkw 0x00194c336d800000 0x000194c336d80000 0xbe79c7ffffc00008 0x1be79c7ffffc0000

def z1162 : W := mkw 0x707d6500001dbb60 0x0707d6500001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1163 : W := mkw 0x0002808ab022d400 0x20002808ab022d40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1164 : W := mkw 0x205945981a6e2f80 0x8205945981a6e2f8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1165 : W := mkw 0x06bfec776d000000 0x006bfec776d00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1166 : W := mkw 0x9fbffe776d910000 0x49fbffe776d91000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1167 : W := mkw 0x71fd6500001d2b40 0x071fd6500001d2b4 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1168 : W := mkw 0x71fd7700001dbb60 0x071fd7700001dbb6 0xb1b87f00003ffff7 0xeb1b87f00003ffff

def z1169 : W := mkw 0x705bd700001dbb60 0x0705bd700001dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1170 : W := mkw 0x51829b83b6e0ddb4 0x251829b83b6e0ddb 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1171 : W := mkw 0x00269a4724800000 0x000269a472480000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1172 : W := mkw 0x00029b8bb6e2ddb4 0x200029b8bb6e2ddb 0xffffffffffffffff 0xffffffffffffffff

def z1173 : W := mkw 0x20084d110f440b92 0x820084d110f440b9 0x36807f000fc003f8 0x636807f000fc003f

def z1174 : W := mkw 0x90400188927ffff5 0xf90400188927ffff 0x01800000003ffff7 0xe01800000003ffff

def z1175 : W := mkw 0xd3f792eef03bf420 0x7d3f792eef03bf42 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1176 : W := mkw 0x71d3972271c8bd26 0x371d3972271c8bd2 0x1201870071c03c08 0x81201870071c03c0

def z1177 : W := mkw 0x20400188926e6f96 0xb20400188926e6f9 0x00000000003e3f86 0xc00000000003e3f8

def z1178 : W := mkw 0xf5fd647c491f2243 0x9f5fd647c491f224 0x88380078001e0002 0x088380078001e000

def z1179 : W := mkw 0x20429300000cbb20 0x020429300000cbb2 0x71c7ff00003ffff7 0xf71c7ff00003ffff

def z1180 : W := mkw 0x92d380eef02af400 0x792d380eef02af40 0x887980fff03e3c06 0x9887980fff03e3c0

def z1181 : W := mkw 0xa0400188926e6f93 0x9a0400188926e6f9 0x00000000003e3f86 0xc00000000003e3f8

def z1182 : W := mkw 0x12d393227008bd20 0x712d393227008bd2 0x1001870070003c00 0x81001870070003c0

def z1183 : W := mkw 0x0fbd6c754d000000 0x00fbd6c754d00000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1184 : W := mkw 0x12f780e6f039f400 0x212f780e6f039f40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1185 : W := mkw 0x30ffd700001dbb20 0x030ffd700001dbb2 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1186 : W := mkw 0x2ffffe776d882002 0x12ffffe776d88200 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1187 : W := mkw 0x7bfff702209dbb60 0x07bfff702209dbb6 0xf1ffff00003ffff7 0xff1ffff00003ffff

def z1188 : W := mkw 0x71fff744001dbb60 0x071fff744001dbb6 0xf9ffffff803ffff7 0xff9ffffff803ffff

def z1189 : W := mkw 0x005380aa702a2400 0x1005380aa702a240 0xc87f80fff03e3c06 0x9c87f80fff03e3c0

def z1190 : W := mkw 0x802400cc90334400 0x0802400cc9033440 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1191 : W := mkw 0x205105a8536a2d82 0x1205105a8536a2d8 0xbe79c7f87ffe3f8e 0xdbe79c7f87ffe3f8

def z1192 : W := mkw 0x1fbffe776d809000 0x61fbffe776d80900 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1193 : W := mkw 0x827500eef03b6400 0x7827500eef03b640 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1194 : W := mkw 0x00139a2364800000 0x000139a236480000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1195 : W := mkw 0x0d2efe572d800000 0x00d2efe572d80000 0xfe7fffffffc00008 0x1fe7fffffffc0000

def z1196 : W := mkw 0x205105b85b6a2d82 0x9205105b85b6a2d8 0x9e7987f87ffe3c0e 0x99e7987f87ffe3c0

def z1197 : W := mkw 0x92f780eef23bf480 0x792f780eef23bf48 0xed7fc0fffe3fff87 0xded7fc0fffe3fff8

def z1198 : W := mkw 0x61087f110fc40bf6 0x861087f110fc40bf 0x36807f000fc003f8 0x636807f000fc003f

def z1199 : W := mkw 0x00001b8196e04db4 0x000001b8196e04db 0x77c7ff87ffe1fffd 0xf77c7ff87ffe1fff

def z1200 : W := mkw 0x02f780eef02af400 0x302f780eef02af40 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

def z1201 : W := mkw 0xd3f7a0eef03bf440 0x7d3f7a0eef03bf44 0xc97f80fff03ffc07 0x9c97f80fff03ffc0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z0,z7,z2,z3,z5,z8,z6]),(0,[z0,z2,z9,z3,z5,z8,z6])],[(0,[z0,z2,z3,z10,z5,z8,z6]),(0,[z0,z11,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z12,z5,z8,z6]),(1,[z0,z13,z2,z5,z8,z14])],[(0,[z15,z2,z3,z5,z16,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z17]),(0,[z0,z18,z19,z3,z5,z8,z6]),(0,[z0,z20,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z21]),(0,[z0,z2,z3,z5,z22,z8,z6])],[(0,[z0,z2,z3,z5,z8,z23,z6]),(1,[z0,z2,z24,z25,z8,z6]),(0,[z0,z2,z3,z26,z5,z8,z6]),(0,[z0,z2,z27,z3,z5,z8,z6]),(0,[z0,z28,z2,z29,z3,z5,z8])],[(0,[z30,z0,z2,z31,z5,z8,z6]),(0,[z0,z32,z2,z3,z5,z8,z6]),(0,[z33,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z34,z5,z8,z6])],[(0,[z0,z35,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z36,z5,z8,z6]),(0,[z0,z37,z19,z3,z5,z8,z6]),(0,[z0,z38,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z39,z6]),(0,[z0,z28,z2,z3,z5,z8,z6])],[(0,[z0,z40,z2,z3,z5,z8,z6]),(0,[z41,z0,z2,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z6,z42]),(0,[z0,z2,z3,z43,z5,z8,z6]),(0,[z0,z13,z44,z2,z3,z5,z8])],[(0,[z0,z2,z45,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z46,z6]),(0,[z0,z2,z47,z3,z5,z8,z6]),(0,[z0,z2,z48,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z49,z8,z6]),(0,[z0,z2,z3,z50,z5,z8,z6]),(0,[z0,z2,z51,z3,z5,z8,z52])],[(0,[z0,z53,z2,z3,z5,z8,z6])],[(1,[z0,z2,z3,z54,z8,z6]),(0,[z0,z55,z2,z3,z5,z8,z6]),(0,[z0,z2,z56,z3,z8,z6,z57]),(0,[z0,z2,z3,z5,z58,z8,z6])],[(0,[z0,z59,z2,z3,z5,z8,z6]),(0,[z0,z60,z2,z3,z5,z8,z6]),(0,[z0,z61,z2,z3,z5,z62,z6]),(0,[z0,z2,z63,z5,z8,z64,z6])],[(0,[z0,z2,z3,z5,z65,z8,z6]),(0,[z0,z2,z3,z5,z8,z66,z6]),(0,[z0,z67,z2,z3,z54,z8,z6]),(0,[z0,z2,z68,z3,z5,z8,z6]),(0,[z0,z69,z2,z3,z5,z8,z6]),(0,[z2,z3,z70,z5,z16,z8,z6]),(1,[z0,z2,z71,z3,z5,z6]),(0,[z72,z0,z2,z63,z3,z5,z8]),(0,[z0,z2,z73,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z74,z6]),(0,[z0,z2,z3,z5,z75,z6,z52])],[(0,[z0,z76,z2,z3,z5,z8,z6])],[(0,[z0,z77,z3,z5,z8,z6,z57]),(0,[z0,z78,z2,z24,z3,z8,z6])]],
   [[(0,[z79,z0,z2,z3,z5,z8,z6]),(0,[z80,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z81,z5,z8,z6]),(0,[z0,z82,z37,z3,z5,z8,z6]),(0,[z0,z2,z3,z83,z5,z8,z6]),(1,[z0,z84,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z85,z6]),(0,[z0,z86,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z87,z5,z8,z6]),(0,[z0,z2,z3,z5,z88,z8,z6]),(0,[z0,z89,z2,z3,z5,z8,z6]),(0,[z90,z2,z3,z5,z8,z6,z91]),(0,[z0,z2,z3,z92,z5,z8,z6]),(0,[z0,z2,z29,z3,z5,z6,z93])],[(0,[z0,z2,z3,z5,z8,z94,z6]),(0,[z0,z2,z3,z5,z8,z6,z95]),(0,[z0,z96,z2,z3,z5,z8,z6]),(0,[z0,z2,z97,z3,z5,z8,z6]),(0,[z0,z2,z3,z4,z5,z6,z98])],[(0,[z0,z2,z3,z5,z8,z99,z6]),(0,[z100,z2,z3,z5,z8,z6,z57]),(0,[z0,z2,z3,z101,z5,z8,z6]),(0,[z102,z0,z2,z3,z5,z8,z6]),(0,[z0,z1,z37,z3,z5,z8,z6]),(0,[z0,z2,z103,z3,z5,z8,z6]),(0,[z0,z104,z2,z3,z5,z8,z6]),(0,[z0,z105,z2,z3,z5,z8,z6])],[(0,[z79,z0,z2,z5,z106,z8,z6]),(0,[z0,z2,z3,z5,z107,z62,z6]),(0,[z0,z2,z3,z108,z5,z8,z6]),(0,[z0,z78,z2,z3,z109,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z110]),(0,[z0,z2,z3,z5,z8,z6,z111]),(0,[z0,z2,z3,z5,z8,z6,z112]),(0,[z0,z2,z3,z5,z8,z6,z113])],[(0,[z67,z2,z114,z3,z5,z8,z6]),(0,[z0,z115,z2,z3,z5,z8,z6]),(0,[z0,z2,z116,z3,z5,z8,z6]),(0,[z117,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z118,z5,z109,z8])],[(0,[z0,z2,z3,z119,z5,z8,z6])]],
   [[(0,[z67,z2,z3,z70,z5,z8,z6]),(0,[z0,z120,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z121,z5,z8,z6])],[(0,[z0,z2,z114,z3,z5,z8,z6]),(0,[z0,z2,z3,z122,z5,z8,z6]),(0,[z0,z2,z3,z5,z123,z8,z124]),(0,[z0,z2,z63,z3,z5,z123,z8])],[(0,[z0,z2,z125,z3,z5,z8,z6]),(0,[z0,z126,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z70,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z127,z6]),(0,[z0,z2,z3,z128,z5,z8,z6]),(0,[z0,z129,z2,z5,z8,z6,z91]),(0,[z0,z2,z130,z3,z5,z8,z6]),(0,[z0,z51,z84,z3,z5,z8,z6]),(1,[z0,z2,z3,z5,z75,z6])],[(1,[z131,z114,z3,z5,z8,z6]),(0,[z0,z2,z63,z3,z5,z8,z14])],[(0,[z0,z2,z3,z5,z8,z132,z6]),(0,[z0,z133,z2,z3,z5,z8,z6]),(0,[z134,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z135,z62,z8,z6])],[(0,[z136,z137,z2,z3,z5,z8,z6])],[(0,[z0,z2,z138,z3,z139,z5,z6]),(0,[z0,z2,z3,z140,z5,z8,z6]),(0,[z0,z2,z141,z3,z5,z8,z6]),(0,[z0,z28,z2,z3,z5,z8,z142])]],
   [[(0,[z0,z2,z3,z5,z8,z143,z6]),(0,[z0,z2,z144,z3,z5,z8,z6]),(0,[z15,z0,z2,z24,z3,z8,z6]),(0,[z0,z2,z3,z5,z145,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z146])],[(0,[z147,z0,z2,z24,z3,z8,z6]),(0,[z0,z19,z3,z5,z148,z8,z6]),(0,[z0,z44,z37,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z149]),(0,[z0,z2,z3,z5,z8,z150,z6])],[(0,[z131,z2,z114,z3,z5,z8,z6]),(0,[z0,z151,z2,z3,z139,z5,z6]),(0,[z0,z3,z5,z152,z8,z153,z6]),(0,[z137,z0,z129,z2,z3,z5,z6]),(1,[z0,z2,z154,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z91])],[(0,[z0,z2,z3,z5,z155,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z156]),(0,[z0,z157,z2,z3,z5,z8,z6])],[(0,[z131,z2,z3,z70,z5,z8,z6]),(0,[z0,z2,z3,z158,z5,z8,z6]),(0,[z0,z159,z2,z5,z8,z153,z6]),(0,[z0,z78,z2,z3,z62,z8,z6]),(0,[z0,z61,z2,z3,z5,z8,z6]),(0,[z0,z13,z2,z3,z5,z109,z8])],[(0,[z131,z0,z160,z3,z5,z8,z6]),(0,[z72,z0,z2,z3,z5,z8,z161]),(0,[z162,z0,z2,z3,z5,z8,z6])],[(0,[z147,z2,z3,z70,z5,z8,z6]),(0,[z0,z2,z163,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z164]),(0,[z0,z2,z5,z8,z6,z165,z124]),(1,[z0,z129,z2,z5,z6,z91]),(0,[z0,z2,z3,z5,z166,z8,z6])],[(0,[z0,z2,z3,z167,z5,z8,z6]),(0,[z72,z100,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z168,z5,z8,z6]),(1,[z0,z2,z3,z5,z8,z164]),(0,[z0,z2,z63,z3,z5,z8,z52]),(0,[z0,z78,z2,z3,z5,z169,z6])]],
   [[(0,[z170,z0,z160,z3,z5,z8,z6]),(0,[z30,z136,z2,z3,z5,z8,z6]),(0,[z2,z31,z3,z5,z171,z8,z6]),(0,[z0,z172,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z173,z8,z6])],[(0,[z15,z0,z78,z2,z3,z8,z6]),(0,[z0,z174,z2,z3,z5,z8,z6]),(0,[z0,z175,z2,z3,z5,z8,z6]),(0,[z0,z160,z2,z3,z176,z8,z6]),(0,[z0,z2,z135,z5,z25,z8,z6]),(0,[z0,z2,z3,z5,z109,z8,z6]),(0,[z0,z177,z2,z3,z5,z8,z6])],[(0,[z147,z0,z78,z2,z3,z8,z6]),(0,[z0,z2,z3,z178,z5,z8,z6])],[(0,[z0,z2,z2,z3,z5,z8,z6]),(0,[z0,z179,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z118,z180,z8,z6]),(1,[z181,z0,z2,z135,z8,z6]),(1,[z90,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z182])],[(0,[z0,z2,z183,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z184,z8,z6]),(1,[z136,z2,z3,z5,z153,z6]),(0,[z0,z2,z3,z5,z185,z8,z6]),(0,[z0,z2,z3,z5,z107,z8,z6]),(0,[z0,z2,z186,z3,z5,z8,z6]),(0,[z90,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z187,z3,z5,z8,z6]),(0,[z0,z2,z188,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z189]),(0,[z0,z2,z3,z5,z8,z6,z190])],[(0,[z0,z2,z3,z5,z191,z8,z153]),(1,[z0,z2,z3,z118,z109,z8])],[(0,[z192,z0,z2,z3,z5,z8,z6]),(0,[z193,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z194,z5,z8,z6]),(0,[z0,z2,z3,z5,z195,z8,z6]),(0,[z0,z2,z196,z5,z62,z8,z6]),(0,[z0,z2,z3,z135,z5,z8,z6]),(1,[z2,z3,z5,z8,z6,z197])]],
   [[(0,[z0,z198,z2,z3,z5,z8,z6]),(0,[z0,z2,z199,z3,z5,z8,z6]),(0,[z0,z2,z200,z3,z5,z8,z6]),(0,[z0,z201,z2,z3,z5,z8,z6]),(0,[z0,z44,z2,z51,z3,z5,z8]),(0,[z0,z2,z24,z3,z25,z8,z6]),(0,[z0,z202,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z203,z8,z6])],[(0,[z0,z2,z3,z204,z5,z8,z6])],[(1,[z0,z2,z5,z205,z8,z6]),(0,[z0,z2,z3,z5,z8,z161,z6]),(0,[z0,z2,z3,z5,z8,z6,z206]),(0,[z0,z2,z207,z3,z5,z8,z6]),(0,[z0,z208,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z123,z8,z6])],[(0,[z0,z2,z3,z5,z8,z209,z6])],[(0,[z131,z0,z114,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z152,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z210]),(1,[z0,z160,z3,z5,z8,z124]),(0,[z0,z202,z3,z135,z5,z8,z6]),(0,[z0,z2,z3,z211,z5,z8,z6]),(0,[z212,z0,z2,z3,z5,z8,z6])],[(0,[z15,z0,z2,z3,z62,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z213]),(0,[z0,z60,z19,z3,z5,z8,z6]),(0,[z0,z2,z214,z3,z5,z8,z6]),(0,[z0,z215,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z216,z5,z8,z6]),(0,[z0,z217,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z218,z5,z8,z6])],[(0,[z0,z2,z219,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z62,z8,z6]),(0,[z136,z0,z2,z3,z5,z123,z6]),(0,[z0,z2,z3,z180,z8,z6,z52]),(0,[z0,z220,z2,z3,z5,z8,z6]),(1,[z0,z2,z221,z5,z106,z6]),(0,[z0,z78,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z4,z5,z123,z6])],[(0,[z0,z2,z222,z3,z5,z8,z6]),(0,[z170,z0,z114,z3,z5,z8,z6]),(0,[z0,z223,z2,z3,z5,z8,z6]),(0,[z0,z2,z224,z3,z5,z8,z6]),(0,[z0,z2,z71,z3,z5,z8,z6]),(1,[z0,z60,z19,z5,z8,z6]),(0,[z225,z0,z2,z3,z5,z8,z6]),(0,[z0,z78,z187,z3,z5,z8,z6]),(0,[z0,z2,z3,z109,z169,z8,z6])]],
   [[(0,[z15,z0,z2,z3,z16,z8,z6]),(1,[z0,z226,z3,z5,z8,z6]),(0,[z0,z37,z3,z180,z5,z8,z6])],[(0,[z227,z0,z2,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z16,z8,z6]),(0,[z0,z3,z5,z8,z6,z228,z91]),(0,[z0,z2,z229,z3,z5,z8,z6])],[(0,[z136,z0,z2,z29,z3,z5,z6]),(0,[z0,z2,z3,z230,z5,z8,z6]),(0,[z0,z2,z231,z3,z5,z8,z6])],[(0,[z0,z2,z3,z62,z8,z6,z52]),(0,[z0,z1,z2,z3,z5,z232,z6])],[(1,[z0,z2,z5,z8,z233,z6]),(0,[z0,z2,z3,z5,z234,z8,z6]),(0,[z0,z60,z2,z5,z8,z64,z6]),(0,[z0,z2,z3,z5,z8,z235,z6])],[(0,[z72,z0,z2,z3,z5,z123,z8]),(0,[z0,z236,z2,z3,z5,z8,z6]),(1,[z0,z202,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z169,z8,z6]),(0,[z0,z237,z2,z3,z5,z8,z6]),(1,[z0,z238,z3,z5,z8,z6])],[(0,[z239,z0,z2,z3,z5,z8,z6]),(0,[z0,z13,z2,z3,z5,z8,z64]),(0,[z0,z2,z3,z8,z240,z6,z93])],[(0,[z0,z241,z2,z3,z5,z8,z6]),(0,[z0,z242,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z243,z6]),(0,[z0,z2,z3,z176,z5,z8,z6]),(0,[z0,z2,z3,z244,z5,z8,z6]),(0,[z245,z0,z2,z3,z5,z8,z6])]],
   [[(0,[z246,z0,z2,z3,z5,z8,z6]),(0,[z30,z0,z2,z139,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z247,z6]),(0,[z0,z2,z3,z5,z8,z248,z6]),(1,[z0,z2,z3,z249,z8,z6]),(0,[z0,z2,z3,z5,z250,z8,z6])],[(0,[z0,z2,z3,z251,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z252]),(0,[z0,z28,z2,z3,z5,z8,z93])],[(0,[z0,z2,z3,z5,z253,z8,z6]),(0,[z0,z2,z3,z254,z5,z8,z6]),(0,[z0,z2,z3,z5,z255,z8,z6]),(0,[z0,z2,z3,z5,z256,z8,z6]),(0,[z0,z2,z3,z5,z8,z257,z98])],[(0,[z72,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z258,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z259]),(0,[z0,z2,z3,z260,z5,z8,z6])],[(1,[z0,z261,z3,z5,z8,z6])],[(0,[z72,z0,z28,z2,z3,z5,z8]),(0,[z0,z262,z3,z81,z5,z8,z6]),(1,[z0,z2,z3,z5,z8,z263]),(0,[z0,z2,z3,z118,z109,z8,z6])],[(0,[z264,z0,z2,z3,z5,z8,z6]),(0,[z0,z19,z3,z5,z8,z142,z6]),(0,[z0,z18,z2,z3,z4,z5,z6]),(0,[z0,z265,z2,z3,z5,z8,z6]),(0,[z0,z266,z2,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z267,z3,z5,z8,z6]),(0,[z0,z2,z3,z268,z5,z8,z6])],[(0,[z0,z2,z3,z139,z5,z8,z6]),(0,[z0,z2,z3,z269,z5,z8,z6]),(1,[z0,z270,z2,z3,z5,z8]),(0,[z0,z37,z3,z5,z8,z6,z124]),(0,[z271,z0,z2,z3,z5,z8,z6])],[(0,[z15,z131,z2,z3,z5,z8,z6]),(0,[z272,z0,z2,z3,z5,z8,z6]),(0,[z273,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z274,z3,z5,z8,z6]),(0,[z0,z2,z275,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z276,z8,z6])],[(0,[z79,z0,z2,z139,z5,z8,z6]),(0,[z0,z2,z3,z5,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z277]),(0,[z278,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z279,z5,z8,z6]),(0,[z0,z2,z3,z5,z123,z8,z142])],[(0,[z170,z131,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z280,z8,z6]),(0,[z0,z60,z2,z19,z5,z8,z6]),(0,[z0,z1,z2,z3,z5,z8,z164])],[(0,[z15,z0,z2,z3,z180,z8,z6]),(0,[z281,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z282,z8,z6]),(0,[z283,z0,z2,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z180,z8,z6]),(0,[z136,z0,z129,z2,z3,z5,z6]),(0,[z0,z60,z2,z24,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z284,z6]),(0,[z0,z2,z3,z211,z8,z6,z91]),(0,[z0,z2,z221,z3,z5,z106,z6]),(0,[z0,z2,z3,z5,z285,z8,z6])],[(0,[z0,z3,z70,z5,z184,z8,z6]),(0,[z0,z2,z3,z286,z5,z8,z6]),(1,[z0,z1,z3,z5,z148,z6]),(0,[z0,z2,z3,z5,z287,z8,z6])]],
   [[(1,[z193,z0,z2,z3,z8,z6]),(0,[z0,z2,z3,z5,z288,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z289]),(0,[z0,z1,z2,z3,z5,z148,z6]),(0,[z0,z2,z3,z5,z8,z290,z6])],[(0,[z0,z2,z144,z3,z139,z5,z8]),(0,[z0,z60,z2,z81,z5,z8,z6]),(0,[z291,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z292])],[(0,[z0,z2,z56,z3,z5,z8,z6]),(0,[z0,z293,z2,z3,z5,z8,z6])],[(0,[z0,z294,z2,z3,z5,z8,z6]),(0,[z79,z0,z2,z31,z5,z8,z6]),(0,[z0,z2,z3,z5,z295,z8,z6]),(0,[z137,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z296,z3,z5,z8,z6])],[(0,[z297,z0,z2,z3,z5,z8,z6]),(0,[z131,z0,z3,z5,z62,z8,z6]),(0,[z72,z0,z2,z3,z5,z8,z57]),(0,[z0,z2,z19,z3,z5,z8,z6]),(0,[z0,z18,z2,z3,z5,z148,z6]),(0,[z0,z2,z3,z298,z5,z8,z6]),(0,[z299,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z300,z3,z5,z8,z6])],[(0,[z301,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z302,z5,z8,z6])],[(0,[z0,z2,z3,z303,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z304]),(0,[z0,z2,z3,z118,z62,z8,z6]),(0,[z0,z2,z3,z305,z5,z8,z6])],[(0,[z170,z0,z3,z5,z62,z8,z6]),(0,[z0,z2,z3,z5,z306,z8,z6]),(0,[z307,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z308,z5,z8,z6]),(1,[z0,z2,z56,z3,z8,z6]),(0,[z0,z2,z3,z5,z309,z8,z6]),(0,[z310,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z311,z8,z6])]],
   [[(0,[z312,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z313,z3,z5,z8,z6]),(0,[z0,z2,z5,z8,z233,z6,z57]),(0,[z0,z13,z2,z5,z8,z6,z14])],[(0,[z30,z0,z13,z2,z5,z8,z6]),(1,[z0,z2,z144,z3,z5,z8]),(1,[z0,z2,z51,z3,z8,z52])],[(0,[z181,z147,z0,z2,z3,z8,z6]),(1,[z0,z314,z2,z3,z5,z8]),(0,[z0,z2,z3,z5,z148,z8,z6])],[(0,[z315,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z316,z8,z6]),(0,[z0,z2,z154,z5,z62,z8,z6]),(0,[z0,z160,z2,z51,z3,z5,z8]),(0,[z317,z0,z2,z3,z5,z8,z6])],[(0,[z0,z318,z2,z3,z5,z8,z6]),(0,[z0,z314,z2,z3,z5,z8,z6]),(0,[z0,z3,z5,z8,z142,z6,z124]),(0,[z0,z319,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z320,z6]),(0,[z0,z2,z3,z5,z8,z6,z321]),(0,[z0,z2,z3,z322,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z323,z6]),(1,[z0,z2,z3,z324,z5,z8]),(1,[z0,z2,z3,z8,z240,z6])],[(0,[z15,z0,z2,z3,z70,z8,z6]),(0,[z0,z159,z2,z3,z5,z8,z6]),(1,[z0,z3,z5,z8,z127,z6]),(0,[z325,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z326]),(0,[z327,z0,z2,z3,z5,z8,z6])],[(0,[z147,z0,z2,z3,z70,z8,z6]),(0,[z0,z2,z3,z5,z8,z328,z6]),(1,[z0,z77,z3,z5,z8,z6]),(0,[z0,z329,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z330,z5,z8,z6]),(0,[z0,z2,z29,z3,z5,z8,z6])]],
   [[(1,[z147,z2,z3,z70,z8,z6]),(0,[z72,z0,z13,z2,z3,z5,z8]),(0,[z0,z2,z3,z5,z331,z8,z6]),(1,[z0,z2,z3,z5,z123,z93])],[(0,[z332,z0,z2,z3,z5,z8,z6]),(0,[z2,z3,z5,z171,z8,z153,z6]),(0,[z0,z2,z3,z5,z333,z8,z6]),(0,[z0,z262,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z334])],[(0,[z0,z2,z335,z3,z5,z8,z6]),(1,[z0,z2,z3,z5,z203,z8]),(0,[z0,z2,z3,z336,z5,z8,z6])],[(0,[z0,z337,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z338,z6]),(1,[z0,z2,z3,z4,z169,z6])],[(0,[z0,z2,z3,z339,z5,z8,z6]),(0,[z0,z2,z3,z5,z340,z8,z6]),(0,[z0,z2,z3,z5,z341,z8,z6]),(0,[z342,z0,z2,z3,z5,z8,z6]),(0,[z0,z343,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z344])],[(1,[z137,z2,z3,z5,z171,z6]),(0,[z0,z2,z345,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z346,z8,z6]),(0,[z0,z2,z3,z5,z347,z8,z6]),(0,[z0,z2,z3,z5,z348,z6,z52])],[(0,[z349,z0,z2,z3,z5,z8,z6]),(0,[z350,z0,z2,z3,z5,z8,z6]),(0,[z0,z351,z2,z3,z8,z153,z6])],[(0,[z2,z3,z5,z8,z161,z6,z57]),(0,[z0,z2,z3,z5,z8,z6,z352]),(0,[z0,z2,z3,z5,z353,z8,z6])]],
   [[(0,[z15,z0,z2,z3,z109,z8,z6]),(0,[z137,z0,z2,z3,z5,z171,z6]),(0,[z0,z354,z2,z3,z5,z8,z6]),(1,[z0,z44,z3,z5,z8,z142]),(0,[z0,z2,z3,z118,z5,z8,z6])],[(0,[z0,z355,z2,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z109,z8,z6]),(0,[z0,z356,z2,z3,z5,z8,z6]),(0,[z0,z2,z357,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z358,z8,z6]),(0,[z0,z2,z3,z5,z8,z359,z6]),(0,[z0,z2,z3,z5,z8,z6,z360])],[(0,[z0,z2,z3,z361,z5,z8,z6]),(0,[z362,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z363,z8,z6]),(0,[z0,z2,z3,z5,z364,z8,z6])],[(0,[z0,z365,z2,z3,z5,z8,z6]),(0,[z137,z2,z3,z5,z171,z8,z6]),(0,[z0,z2,z3,z5,z366,z8,z6]),(0,[z0,z2,z51,z3,z5,z109,z8]),(0,[z367,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z368,z6]),(0,[z136,z2,z31,z3,z5,z8,z6]),(0,[z0,z2,z3,z369,z5,z8,z6]),(0,[z0,z2,z24,z5,z25,z8,z6]),(0,[z0,z2,z3,z5,z370,z8,z6]),(0,[z0,z2,z3,z5,z123,z8,z93])],[(1,[z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z31,z3,z5,z8,z6]),(0,[z0,z129,z2,z3,z5,z106,z6]),(0,[z0,z2,z51,z3,z8,z6,z52]),(0,[z0,z2,z3,z5,z371,z8,z6]),(0,[z0,z2,z372,z3,z5,z8,z6])],[(0,[z131,z0,z19,z3,z5,z8,z6]),(1,[z0,z3,z5,z184,z8,z6]),(0,[z0,z373,z3,z5,z8,z153,z6]),(0,[z0,z262,z3,z5,z62,z8,z6]),(1,[z0,z18,z3,z5,z232,z6]),(1,[z0,z374,z2,z5,z8,z6]),(0,[z0,z375,z2,z3,z5,z8,z6]),(1,[z0,z187,z3,z5,z8,z6])]],
   [[(0,[z0,z67,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z376,z8,z6]),(0,[z0,z60,z2,z135,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z377]),(0,[z0,z3,z5,z8,z6,z344,z14]),(0,[z0,z2,z3,z5,z8,z6,z378]),(0,[z0,z2,z3,z5,z8,z6,z379]),(0,[z0,z2,z3,z5,z8,z380,z6])],[(0,[z193,z0,z2,z3,z139,z8,z6]),(1,[z0,z373,z3,z5,z8,z6]),(0,[z137,z0,z2,z221,z3,z5,z6]),(1,[z72,z2,z3,z5,z8,z161]),(0,[z0,z381,z2,z3,z5,z8,z6]),(0,[z382,z0,z2,z3,z5,z8,z6]),(1,[z0,z2,z3,z5,z383,z8]),(0,[z0,z384,z2,z3,z5,z8,z6])],[(0,[z170,z0,z19,z3,z5,z8,z6]),(0,[z147,z15,z2,z3,z5,z8,z6]),(0,[z385,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z386,z3,z5,z8,z6])],[(0,[z0,z2,z5,z106,z8,z6,z91]),(0,[z0,z13,z2,z3,z5,z8,z14])],[(0,[z387,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z138,z3,z5,z8,z6]),(0,[z0,z2,z3,z388,z81,z5,z8]),(0,[z0,z2,z3,z5,z8,z389,z6]),(0,[z0,z2,z3,z390,z5,z8,z6]),(1,[z0,z265,z3,z5,z8,z6])],[(0,[z131,z0,z3,z5,z148,z8,z6]),(0,[z0,z261,z3,z5,z8,z6,z91])],[(0,[z0,z391,z2,z3,z5,z8,z6]),(0,[z0,z13,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z392]),(0,[z0,z393,z2,z3,z5,z8,z6])],[(0,[z0,z151,z2,z3,z5,z8,z6]),(0,[z394,z0,z2,z3,z5,z8,z6]),(1,[z0,z3,z5,z152,z8,z6]),(0,[z395,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z396,z3,z5,z8,z6])]],
   [[(0,[z170,z0,z3,z5,z148,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z397]),(1,[z0,z2,z3,z5,z107,z6]),(0,[z0,z2,z3,z180,z169,z8,z6])],[(1,[z0,z219,z3,z5,z8,z6]),(0,[z0,z77,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z398,z8,z6])],[(0,[z15,z67,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z399]),(1,[z0,z2,z63,z5,z8,z64]),(0,[z0,z28,z2,z3,z5,z123,z6])],[(0,[z0,z400,z2,z3,z5,z8,z6]),(0,[z401,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z402,z3,z5,z8,z6]),(0,[z0,z403,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z404,z5,z8,z6]),(0,[z0,z3,z5,z62,z8,z6,z124]),(0,[z0,z2,z405,z3,z5,z8,z6]),(0,[z0,z160,z3,z5,z8,z6,z124]),(0,[z0,z2,z51,z3,z5,z8,z6])],[(0,[z170,z67,z2,z3,z5,z8,z6]),(0,[z15,z0,z2,z3,z169,z8,z6]),(0,[z0,z2,z3,z5,z8,z8,z6]),(0,[z0,z2,z71,z3,z5,z6,z57]),(0,[z0,z2,z406,z3,z5,z8,z6]),(0,[z181,z0,z78,z2,z3,z8,z6])],[(0,[z131,z0,z262,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z169,z8,z6]),(0,[z0,z2,z3,z5,z407,z8,z6]),(0,[z0,z2,z3,z62,z169,z8,z6]),(0,[z408,z0,z2,z3,z5,z8,z6])],[(0,[z0,z409,z2,z3,z5,z8,z6]),(0,[z0,z2,z410,z3,z5,z8,z6]),(1,[z0,z2,z3,z316,z8,z6]),(0,[z0,z82,z2,z3,z62,z8,z6]),(1,[z0,z2,z357,z3,z5,z8]),(0,[z0,z2,z3,z5,z8,z411,z6]),(0,[z0,z2,z3,z5,z8,z6,z412]),(0,[z0,z2,z3,z135,z5,z8,z413]),(0,[z0,z261,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z414]),(0,[z0,z415,z2,z3,z5,z8,z6]),(0,[z0,z28,z2,z29,z3,z5,z6]),(0,[z0,z2,z3,z416,z5,z8,z6])],[(0,[z136,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z154,z5,z8,z6]),(0,[z0,z2,z3,z4,z5,z8,z6])]],
   [[(0,[z0,z0,z2,z3,z5,z8,z6]),(0,[z170,z0,z262,z3,z5,z8,z6]),(0,[z0,z417,z2,z3,z5,z8,z6]),(1,[z0,z2,z3,z388,z5,z8]),(0,[z0,z2,z3,z5,z8,z142,z6]),(0,[z0,z2,z3,z418,z5,z8,z6])],[(0,[z419,z0,z2,z3,z5,z8,z6]),(0,[z0,z420,z2,z3,z5,z8,z6]),(0,[z0,z421,z2,z3,z5,z8,z6]),(1,[z0,z2,z422,z3,z8,z6])],[(0,[z0,z2,z423,z3,z5,z8,z6]),(0,[z0,z18,z2,z3,z5,z232,z6]),(0,[z0,z2,z3,z5,z8,z424,z6]),(1,[z0,z3,z244,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z425,z6])],[(0,[z0,z426,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z427,z8,z6]),(0,[z0,z2,z5,z205,z8,z153,z6]),(1,[z0,z2,z3,z333,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z428]),(0,[z429,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z5,z8,z64,z6,z14]),(0,[z0,z2,z3,z5,z8,z6,z430])],[(0,[z0,z78,z1,z2,z3,z5,z6]),(0,[z0,z2,z431,z3,z5,z8,z6])],[(0,[z0,z2,z3,z180,z5,z8,z6])],[(0,[z0,z2,z432,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z433,z6]),(0,[z0,z434,z2,z3,z5,z8,z6]),(0,[z0,z435,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z436,z8,z6]),(0,[z0,z437,z2,z3,z5,z8,z6])]],
   [[(1,[z438,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z439]),(0,[z440,z0,z2,z3,z5,z8,z6]),(0,[z0,z441,z2,z3,z5,z8,z6]),(0,[z442,z0,z2,z3,z5,z8,z6])],[(0,[z131,z0,z2,z3,z5,z8,z6]),(0,[z443,z0,z2,z3,z5,z8,z6]),(1,[z15,z2,z3,z16,z8,z6]),(0,[z0,z2,z3,z5,z8,z444,z6]),(0,[z0,z2,z3,z5,z8,z6,z445])],[(0,[z0,z2,z3,z268,z139,z8,z6]),(0,[z15,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z333,z8,z153,z6]),(0,[z0,z2,z3,z5,z8,z446,z6]),(0,[z0,z447,z2,z3,z5,z8,z6])],[(0,[z30,z2,z3,z139,z5,z8,z6]),(0,[z0,z448,z2,z3,z5,z8,z6]),(0,[z147,z0,z2,z3,z5,z8,z6]),(1,[z0,z2,z3,z168,z5,z8]),(0,[z449,z0,z2,z3,z5,z8,z6])],[(0,[z170,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z450,z3,z5,z8,z6]),(0,[z181,z0,z2,z3,z169,z8,z6]),(0,[z0,z2,z451,z3,z5,z8,z6])],[(0,[z0,z2,z221,z3,z5,z6,z91]),(0,[z0,z2,z51,z3,z118,z8,z6]),(0,[z0,z452,z2,z3,z5,z8,z6])],[(0,[z131,z0,z67,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z453,z6]),(0,[z0,z2,z3,z5,z191,z8,z6]),(0,[z0,z2,z3,z5,z383,z8,z6]),(0,[z0,z2,z3,z5,z75,z8,z6])],[(0,[z0,z2,z3,z5,z205,z8,z6]),(0,[z100,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z388,z5,z8,z6]),(0,[z0,z2,z3,z5,z454,z8,z6]),(0,[z0,z2,z455,z3,z5,z8,z6]),(0,[z0,z2,z3,z311,z8,z6,z91])]],
   [[(1,[z0,z448,z2,z3,z5,z8]),(0,[z0,z262,z3,z5,z148,z8,z6]),(0,[z0,z18,z3,z5,z8,z232,z6]),(0,[z0,z2,z456,z3,z5,z8,z6]),(0,[z0,z2,z3,z457,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z228])],[(0,[z0,z2,z3,z458,z5,z8,z6]),(0,[z170,z0,z67,z3,z5,z8,z6]),(0,[z30,z0,z129,z2,z5,z8,z6]),(0,[z0,z262,z2,z5,z8,z64,z6]),(0,[z0,z2,z3,z459,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z460,z6]),(0,[z0,z2,z3,z461,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z462]),(0,[z463,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z464,z5,z8,z6])],[(1,[z0,z2,z3,z465,z8,z6]),(0,[z466,z0,z2,z3,z5,z8,z6]),(0,[z0,z37,z3,z5,z8,z232,z6]),(0,[z0,z1,z2,z3,z5,z8,z6])],[(0,[z467,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z468,z8,z6]),(0,[z136,z0,z2,z3,z5,z171,z6]),(0,[z181,z0,z2,z3,z135,z8,z6]),(0,[z0,z78,z421,z3,z5,z8,z6])],[(0,[z469,z0,z2,z3,z5,z8,z6]),(0,[z0,z67,z2,z3,z465,z8,z6]),(0,[z0,z2,z3,z5,z8,z470,z6]),(0,[z0,z2,z3,z168,z5,z62,z8]),(0,[z0,z28,z2,z51,z3,z5,z8]),(1,[z0,z2,z3,z5,z348,z6]),(0,[z0,z2,z3,z471,z5,z8,z6])],[(0,[z0,z2,z3,z5,z472,z8,z6]),(0,[z0,z2,z3,z5,z473,z8,z6]),(0,[z0,z82,z2,z3,z180,z8,z6]),(0,[z0,z2,z3,z5,z474,z8,z6]),(0,[z0,z475,z2,z3,z5,z8,z6]),(0,[z0,z2,z476,z3,z5,z8,z6])],[(0,[z0,z270,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z477,z6])]],
   [[(0,[z0,z226,z3,z70,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z478])],[(0,[z0,z2,z3,z5,z171,z8,z6]),(0,[z0,z2,z3,z5,z8,z233,z6]),(0,[z0,z2,z3,z5,z479,z8,z6]),(1,[z0,z28,z2,z29,z3,z5])],[(0,[z0,z3,z5,z8,z127,z6,z57]),(0,[z181,z0,z2,z3,z5,z8,z6])],[(0,[z480,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z481,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z482]),(0,[z100,z0,z2,z63,z3,z5,z8]),(1,[z0,z82,z3,z62,z8,z6]),(0,[z0,z2,z29,z3,z5,z123,z8])],[(0,[z0,z483,z2,z3,z5,z8,z6]),(0,[z0,z484,z3,z139,z5,z8,z6]),(0,[z136,z0,z2,z221,z3,z5,z6]),(0,[z438,z2,z3,z5,z62,z8,z6])],[(0,[z170,z0,z3,z5,z8,z142,z6]),(0,[z0,z2,z3,z5,z8,z485,z6]),(0,[z486,z0,z2,z3,z5,z8,z6]),(0,[z0,z82,z3,z5,z62,z8,z6]),(0,[z0,z160,z2,z3,z249,z8,z6]),(0,[z0,z2,z3,z5,z8,z487,z6]),(0,[z0,z238,z2,z3,z5,z8,z6])],[(0,[z131,z0,z18,z3,z5,z8,z6]),(0,[z488,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z25,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z489]),(0,[z0,z2,z3,z490,z5,z8,z6])]],
   [[(1,[z0,z2,z3,z5,z195,z6]),(1,[z0,z2,z196,z5,z8,z6]),(0,[z0,z37,z2,z3,z180,z8,z6]),(1,[z0,z2,z5,z8,z6,z165]),(1,[z0,z78,z2,z3,z6,z98])],[(0,[z0,z491,z2,z3,z5,z8,z6]),(0,[z0,z1,z3,z5,z62,z8,z6]),(0,[z0,z44,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z492]),(0,[z0,z2,z3,z5,z8,z6,z493]),(0,[z0,z2,z3,z5,z123,z6,z93])],[(0,[z170,z0,z18,z3,z5,z8,z6]),(0,[z0,z44,z2,z3,z118,z5,z8]),(0,[z0,z494,z2,z3,z5,z8,z6]),(0,[z0,z495,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z496,z5,z8,z6])],[(0,[z0,z262,z2,z24,z5,z8,z6]),(0,[z0,z2,z497,z3,z5,z8,z6]),(0,[z0,z2,z498,z3,z5,z8,z6]),(0,[z0,z2,z499,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z348,z8,z6]),(0,[z500,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z501,z3,z5,z8,z6]),(0,[z0,z2,z221,z3,z5,z8,z6]),(0,[z0,z2,z63,z3,z5,z8,z64])],[(0,[z0,z2,z502,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z54,z8,z6]),(0,[z0,z219,z3,z139,z5,z8,z6]),(0,[z0,z503,z2,z3,z5,z8,z6]),(0,[z0,z262,z2,z3,z404,z8,z6]),(0,[z0,z2,z3,z118,z5,z123,z8])],[(0,[z504,z0,z2,z3,z5,z8,z6]),(1,[z100,z2,z3,z5,z8,z57]),(0,[z0,z262,z2,z81,z5,z8,z6])],[(0,[z79,z0,z13,z2,z5,z8,z6]),(0,[z0,z2,z3,z505,z5,z8,z6]),(0,[z0,z506,z2,z5,z8,z6,z57]),(0,[z0,z2,z3,z5,z8,z6,z507]),(1,[z0,z3,z5,z8,z6,z344])]],
   [[(0,[z0,z2,z3,z5,z508,z8,z6]),(1,[z0,z2,z3,z253,z8,z6]),(0,[z0,z2,z3,z509,z5,z8,z6]),(0,[z0,z2,z221,z5,z106,z8,z6]),(0,[z0,z510,z2,z3,z5,z8,z6])],[(0,[z0,z511,z2,z3,z5,z8,z6]),(0,[z181,z15,z0,z2,z3,z8,z6]),(0,[z0,z2,z512,z3,z5,z8,z6]),(0,[z0,z2,z3,z513,z5,z8,z6])],[(0,[z514,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z515,z8,z6]),(0,[z0,z2,z3,z516,z5,z8,z6]),(1,[z2,z3,z5,z398,z8,z6])],[(0,[z137,z0,z2,z3,z5,z153,z6]),(0,[z0,z517,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z518])],[(0,[z0,z2,z3,z5,z8,z6,z519]),(0,[z520,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z263,z6]),(0,[z0,z160,z44,z3,z5,z8,z6]),(0,[z0,z129,z2,z3,z5,z6,z91]),(0,[z0,z2,z3,z5,z8,z6,z14]),(0,[z0,z521,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z522,z8,z6]),(0,[z0,z1,z2,z3,z5,z8,z263]),(0,[z0,z44,z2,z63,z3,z5,z8]),(0,[z0,z78,z2,z29,z3,z5,z6]),(0,[z0,z2,z3,z5,z8,z523,z6])],[(0,[z0,z2,z3,z5,z524,z8,z6]),(0,[z0,z2,z3,z253,z8,z6,z57]),(0,[z0,z44,z3,z5,z62,z8,z6]),(0,[z0,z2,z3,z525,z5,z8,z6]),(0,[z0,z3,z135,z244,z5,z8,z6]),(0,[z0,z2,z526,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z6,z527]),(0,[z0,z2,z3,z5,z8,z6,z6]),(0,[z0,z528,z2,z3,z5,z8,z6]),(0,[z0,z529,z2,z3,z5,z8,z6]),(0,[z0,z2,z51,z3,z169,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z530]),(1,[z0,z506,z2,z5,z8,z6]),(0,[z0,z506,z2,z3,z5,z8,z6]),(1,[z0,z37,z3,z180,z8,z6]),(0,[z0,z3,z5,z148,z8,z232,z6]),(0,[z0,z2,z3,z5,z8,z6,z531])],[(1,[z0,z2,z3,z404,z8,z6]),(0,[z0,z2,z3,z5,z532,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z533]),(0,[z0,z2,z3,z5,z8,z6,z534]),(0,[z0,z2,z3,z5,z8,z535,z6]),(0,[z0,z2,z422,z3,z8,z6,z93])],[(0,[z0,z13,z2,z3,z5,z123,z8]),(0,[z0,z536,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z4,z5,z169,z6]),(0,[z0,z2,z3,z118,z5,z8,z52]),(0,[z0,z2,z3,z5,z8,z537,z6])],[(0,[z0,z2,z3,z538,z5,z8,z6]),(0,[z100,z0,z2,z3,z5,z8,z161]),(0,[z0,z262,z2,z3,z316,z8,z6]),(0,[z0,z2,z539,z3,z5,z8,z6]),(0,[z0,z2,z3,z4,z169,z8,z6]),(0,[z0,z2,z3,z540,z5,z8,z6])],[(0,[z0,z2,z541,z3,z5,z8,z6]),(0,[z0,z542,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z543]),(0,[z544,z0,z2,z3,z5,z8,z6])],[(1,[z0,z151,z2,z3,z5,z6]),(0,[z0,z262,z3,z5,z8,z142,z6]),(0,[z0,z2,z3,z5,z8,z6,z545])],[(0,[z0,z2,z3,z5,z195,z6,z57]),(0,[z0,z546,z2,z3,z5,z8,z6])]],
   [[(0,[z0,z547,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z548,z5,z8,z6]),(0,[z0,z2,z3,z169,z8,z6,z98]),(0,[z0,z2,z51,z3,z5,z123,z8])],[(1,[z0,z2,z3,z5,z191,z8])],[(0,[z0,z2,z3,z5,z8,z6,z549]),(1,[z0,z2,z3,z268,z8,z6]),(0,[z0,z262,z18,z3,z5,z8,z6]),(0,[z0,z78,z18,z2,z3,z5,z6]),(0,[z0,z2,z550,z3,z5,z8,z6]),(0,[z0,z44,z2,z3,z5,z8,z142]),(0,[z0,z13,z2,z63,z5,z8,z6])],[],[(0,[z0,z448,z2,z3,z139,z5,z8]),(0,[z551,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z552,z3,z5,z8,z6]),(0,[z0,z13,z28,z2,z3,z5,z8])],[(0,[z30,z79,z2,z3,z5,z8,z6]),(0,[z0,z553,z2,z3,z5,z8,z6]),(0,[z0,z554,z2,z3,z5,z8,z6]),(0,[z0,z19,z3,z5,z62,z8,z6]),(0,[z0,z374,z2,z5,z8,z6,z124]),(0,[z0,z2,z3,z555,z5,z8,z6]),(1,[z0,z2,z3,z5,z8,z413]),(0,[z556,z0,z2,z3,z5,z8,z6]),(1,[z0,z2,z3,z311,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z557])],[(0,[z0,z2,z558,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z559,z8,z6]),(0,[z560,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z561,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z562,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z6,z563]),(0,[z0,z564,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z565,z5,z8,z6]),(1,[z0,z2,z3,z211,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z566]),(0,[z0,z2,z3,z5,z8,z6,z57]),(0,[z0,z567,z2,z3,z5,z8,z6]),(0,[z0,z2,z196,z3,z5,z8,z6]),(0,[z568,z0,z2,z3,z5,z8,z6]),(0,[z0,z13,z2,z3,z5,z8,z52]),(0,[z0,z2,z3,z5,z8,z6,z569])],[(0,[z30,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z570,z6]),(0,[z0,z484,z2,z3,z5,z8,z6]),(0,[z0,z1,z3,z5,z148,z8,z6]),(0,[z0,z571,z2,z3,z5,z8,z6])],[(0,[z0,z13,z160,z2,z3,z5,z8]),(0,[z0,z2,z3,z5,z8,z6,z572])],[(0,[z0,z129,z2,z3,z5,z8,z6]),(1,[z0,z2,z3,z5,z8,z257]),(0,[z0,z28,z2,z3,z118,z5,z8])],[(0,[z0,z2,z3,z5,z8,z573,z6]),(0,[z0,z574,z2,z3,z5,z8,z6]),(0,[z0,z262,z2,z135,z5,z8,z6]),(0,[z0,z3,z5,z62,z8,z232,z6]),(0,[z0,z2,z3,z575,z5,z8,z6]),(0,[z0,z576,z2,z3,z5,z8,z6])],[(0,[z131,z0,z37,z3,z5,z8,z6]),(0,[z30,z0,z2,z5,z106,z8,z6]),(0,[z0,z373,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z577,z6])],[(0,[z0,z2,z3,z5,z578,z8,z6]),(0,[z137,z0,z2,z3,z5,z123,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z579,z6]),(1,[z0,z2,z3,z204,z8,z6])],[(0,[z170,z0,z37,z3,z5,z8,z6]),(1,[z0,z484,z3,z5,z8,z6]),(0,[z0,z265,z3,z5,z8,z6,z14]),(0,[z0,z78,z2,z3,z5,z6,z98]),(0,[z0,z2,z3,z5,z580,z8,z6])],[(0,[z581,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z582,z3,z5,z8,z6])],[(0,[z0,z2,z3,z3,z5,z8,z6]),(0,[z0,z2,z3,z583,z5,z8,z6]),(1,[z0,z351,z2,z3,z8,z6]),(0,[z137,z0,z2,z29,z3,z5,z6]),(0,[z0,z37,z2,z3,z62,z8,z6]),(1,[z0,z2,z3,z176,z8,z6]),(0,[z0,z44,z2,z3,z5,z8,z124]),(0,[z2,z3,z5,z8,z6,z197,z91]),(0,[z584,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z585,z5,z8,z6]),(0,[z0,z2,z586,z3,z5,z8,z6]),(0,[z100,z0,z2,z3,z5,z123,z8]),(0,[z0,z2,z3,z5,z587,z8,z6]),(0,[z0,z160,z2,z3,z5,z8,z6]),(1,[z0,z421,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z98]),(0,[z0,z2,z29,z3,z4,z5,z6])],[(0,[z0,z2,z3,z588,z5,z8,z6]),(0,[z0,z2,z3,z589,z5,z8,z6]),(0,[z0,z160,z2,z3,z118,z5,z8]),(0,[z0,z2,z590,z3,z5,z8,z6]),(0,[z0,z2,z3,z121,z5,z8,z91]),(0,[z0,z2,z63,z3,z5,z109,z8]),(0,[z0,z2,z84,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z591]),(0,[z0,z2,z3,z592,z5,z8,z6]),(0,[z0,z2,z3,z593,z5,z8,z6]),(0,[z0,z2,z24,z3,z169,z8,z6])],[(0,[z0,z2,z3,z5,z8,z594,z6]),(0,[z0,z2,z3,z5,z106,z8,z6]),(0,[z0,z2,z3,z595,z5,z8,z6]),(0,[z0,z2,z422,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z6,z596]),(0,[z0,z2,z3,z5,z8,z597,z6]),(0,[z0,z2,z598,z3,z5,z8,z6]),(0,[z0,z28,z2,z63,z3,z5,z8])],[(0,[z0,z599,z2,z3,z5,z8,z6]),(0,[z0,z2,z600,z3,z5,z8,z6]),(1,[z0,z2,z3,z363,z8,z6]),(0,[z601,z0,z2,z3,z5,z8,z6])],[(0,[z0,z602,z2,z3,z5,z8,z6])],[(0,[z136,z2,z3,z5,z8,z153,z6]),(0,[z0,z82,z2,z3,z5,z8,z6]),(1,[z0,z3,z5,z8,z6,z228]),(0,[z603,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z153,z6]),(0,[z0,z2,z3,z5,z604,z8,z6]),(0,[z0,z2,z3,z605,z5,z8,z6])],[(0,[z0,z2,z3,z5,z606,z8,z6]),(0,[z100,z0,z28,z2,z3,z5,z8])],[(0,[z0,z607,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z608,z8,z6]),(0,[z0,z2,z3,z5,z609,z8,z6]),(0,[z0,z2,z24,z3,z135,z8,z6]),(1,[z0,z2,z3,z121,z5,z8]),(0,[z0,z2,z610,z3,z5,z8,z6]),(0,[z0,z78,z2,z51,z3,z8,z6])],[(0,[z136,z0,z2,z3,z5,z153,z6]),(0,[z611,z0,z2,z3,z5,z8,z6]),(0,[z0,z19,z3,z81,z5,z8,z6]),(0,[z0,z3,z180,z5,z62,z8,z6]),(0,[z0,z2,z357,z3,z5,z62,z8]),(0,[z0,z2,z3,z5,z8,z6,z612])]],
   [[(0,[z2,z31,z3,z139,z5,z8,z6]),(1,[z0,z159,z2,z5,z8,z6]),(0,[z0,z613,z2,z3,z5,z8,z6]),(0,[z0,z614,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z615,z5,z8,z6])],[(0,[z0,z160,z2,z63,z3,z5,z8])],[(0,[z0,z616,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z180,z25,z8,z6]),(0,[z0,z18,z2,z3,z5,z8,z6]),(0,[z0,z617,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z618,z6]),(0,[z0,z2,z3,z5,z249,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z124])],[(0,[z30,z2,z3,z5,z171,z8,z6]),(0,[z0,z2,z3,z5,z8,z619,z6]),(0,[z620,z0,z2,z3,z5,z8,z6]),(0,[z621,z0,z2,z3,z5,z8,z6])],[(0,[z0,z622,z2,z3,z5,z8,z6]),(0,[z0,z2,z24,z3,z5,z8,z6]),(0,[z181,z0,z2,z24,z5,z8,z6]),(0,[z623,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z63,z3,z5,z8,z6])],[(0,[z0,z351,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z624]),(0,[z0,z37,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z625,z5,z8,z6]),(0,[z0,z2,z3,z5,z626,z8,z6])],[(0,[z131,z0,z3,z5,z8,z142,z6]),(0,[z0,z2,z3,z5,z8,z627,z6])],[(0,[z79,z0,z129,z2,z5,z8,z6]),(0,[z0,z2,z3,z324,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z628,z8,z6]),(0,[z0,z2,z629,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z630]),(0,[z0,z262,z37,z3,z5,z8,z6]),(0,[z0,z631,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z632,z8,z6]),(0,[z0,z2,z3,z5,z8,z232,z6]),(0,[z0,z2,z3,z633,z5,z8,z6])],[(0,[z0,z2,z634,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z635,z6]),(0,[z636,z0,z2,z3,z5,z8,z6]),(0,[z0,z637,z2,z3,z5,z8,z6]),(0,[z0,z129,z2,z221,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z638]),(0,[z0,z2,z3,z5,z639,z8,z6])],[(0,[z640,z0,z2,z3,z5,z8,z6]),(0,[z100,z0,z2,z3,z5,z8,z57]),(0,[z641,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z257,z6])],[(0,[z0,z2,z3,z5,z642,z8,z6]),(0,[z0,z262,z2,z19,z5,z8,z6]),(0,[z438,z0,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z643,z8,z6]),(0,[z0,z644,z2,z3,z5,z8,z6]),(0,[z0,z160,z2,z3,z5,z8,z142]),(0,[z0,z2,z3,z5,z203,z8,z91]),(0,[z0,z2,z3,z5,z8,z6,z645])],[(0,[z0,z2,z3,z5,z646,z8,z6]),(0,[z0,z647,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z648,z8,z6]),(0,[z649,z0,z2,z3,z5,z8,z6])],[(0,[z650,z0,z2,z3,z5,z8,z6]),(0,[z15,z0,z2,z51,z3,z8,z6]),(0,[z0,z13,z60,z2,z5,z8,z6]),(0,[z0,z2,z3,z5,z651,z8,z6])]],
   [[(0,[z147,z0,z2,z51,z3,z8,z6])],[(0,[z0,z652,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z653,z6]),(0,[z0,z2,z3,z654,z5,z8,z6])],[(0,[z0,z655,z2,z3,z5,z8,z6]),(0,[z0,z656,z2,z3,z5,z8,z6]),(0,[z0,z262,z60,z3,z5,z8,z6]),(1,[z0,z262,z81,z5,z8,z6])],[(1,[z0,z2,z138,z3,z5,z6]),(0,[z0,z226,z2,z3,z5,z8,z6]),(0,[z657,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z93])],[(0,[z0,z2,z3,z5,z658,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z659]),(0,[z0,z2,z660,z3,z5,z8,z6]),(0,[z0,z661,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z662,z5,z8,z6])],[(0,[z0,z2,z3,z663,z5,z8,z6]),(0,[z664,z0,z2,z3,z5,z8,z6]),(0,[z0,z1,z2,z3,z204,z8,z6]),(0,[z0,z28,z2,z3,z5,z8,z124]),(0,[z0,z78,z2,z3,z5,z123,z6]),(0,[z0,z2,z3,z5,z8,z6,z665])],[(0,[z666,z0,z2,z3,z5,z8,z6]),(0,[z0,z667,z2,z3,z5,z8,z6]),(0,[z0,z2,z668,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z669]),(0,[z181,z0,z2,z3,z25,z8,z6]),(0,[z0,z238,z51,z3,z5,z8,z6])],[(0,[z670,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z671,z5,z8,z6]),(0,[z100,z0,z13,z2,z3,z5,z8]),(0,[z0,z672,z2,z3,z5,z8,z6]),(0,[z673,z0,z2,z3,z5,z8,z6]),(0,[z0,z674,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z135,z5,z383,z8])]],
   [[(0,[z0,z2,z3,z5,z8,z675,z6]),(0,[z676,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z677,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z678])],[(0,[z0,z374,z2,z3,z5,z8,z6]),(0,[z0,z2,z679,z3,z5,z8,z6])],[(0,[z30,z0,z2,z5,z8,z64,z6]),(0,[z0,z680,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z135,z180,z8,z6])],[(1,[z0,z61,z2,z3,z5,z6])],[(0,[z0,z2,z3,z681,z5,z8,z6]),(0,[z0,z270,z2,z3,z5,z8,z153])],[(0,[z72,z2,z3,z5,z8,z161,z6]),(0,[z0,z2,z3,z5,z8,z6,z682]),(0,[z0,z160,z19,z3,z5,z8,z6]),(0,[z0,z2,z3,z683,z5,z8,z6]),(0,[z0,z2,z3,z684,z5,z8,z6]),(0,[z0,z2,z3,z109,z8,z6,z52])],[(0,[z685,z0,z2,z3,z5,z8,z6]),(1,[z30,z2,z139,z5,z8,z6]),(0,[z0,z2,z3,z5,z62,z8,z6]),(0,[z0,z1,z2,z3,z363,z8,z6]),(0,[z0,z160,z2,z3,z5,z8,z124]),(0,[z0,z44,z3,z5,z8,z142,z6]),(0,[z0,z2,z3,z5,z686,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z687]),(0,[z0,z2,z3,z5,z688,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z689]),(0,[z690,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z691,z5,z8,z6]),(0,[z2,z3,z5,z398,z62,z8,z6]),(0,[z0,z2,z3,z25,z62,z8,z6]),(0,[z0,z78,z2,z3,z4,z8,z6]),(0,[z0,z2,z3,z5,z8,z240,z6])]],
   [[(0,[z0,z262,z13,z2,z5,z8,z6]),(0,[z692,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z693]),(0,[z0,z2,z3,z5,z8,z6,z694])],[(0,[z0,z2,z3,z5,z16,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z695]),(0,[z0,z78,z2,z3,z180,z8,z6]),(0,[z0,z2,z3,z5,z8,z696,z6])],[(0,[z0,z2,z3,z5,z8,z6,z697]),(0,[z0,z78,z2,z3,z8,z6,z98])],[(0,[z698,z0,z2,z3,z5,z8,z6]),(1,[z170,z67,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z64,z6]),(0,[z0,z2,z3,z324,z5,z8,z98]),(0,[z0,z2,z3,z5,z8,z6,z52]),(0,[z0,z699,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6,z700]),(0,[z0,z701,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z465,z5,z8,z6]),(0,[z79,z0,z2,z5,z8,z64,z6]),(0,[z0,z262,z160,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z165])],[(0,[z0,z2,z3,z5,z702,z8,z6]),(0,[z79,z2,z31,z3,z5,z8,z6]),(0,[z0,z2,z3,z703,z5,z8,z6]),(0,[z0,z314,z2,z3,z81,z5,z8]),(0,[z0,z2,z3,z5,z8,z704,z6]),(0,[z0,z18,z1,z3,z5,z8,z6]),(0,[z181,z0,z2,z135,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z197])],[(0,[z705,z0,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z706,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z6,z413])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z151,z2,z144,z3,z5]),(0,[z0,z262,z254,z5,z8,z6]),(0,[z0,z19,z707,z5,z8,z6]),(0,[z0,z2,z3,z75,z109,z6])],[(0,[z0,z2,z3,z708,z5,z8]),(0,[z0,z351,z270,z2,z3,z8]),(0,[z0,z2,z71,z3,z253,z6]),(0,[z0,z2,z357,z3,z8,z52]),(0,[z0,z2,z709,z3,z8,z6])],[(0,[z0,z710,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z711,z6]),(0,[z0,z78,z2,z51,z3,z123])],[(0,[z131,z38,z3,z5,z8,z6]),(0,[z0,z712,z3,z5,z8,z6])],[(0,[z170,z67,z3,z465,z8,z6]),(0,[z0,z2,z3,z713,z8,z6]),(0,[z72,z393,z2,z3,z5,z8])],[(0,[z0,z2,z3,z5,z714,z6]),(0,[z0,z2,z3,z5,z715,z6]),(0,[z0,z2,z3,z180,z75,z6]),(0,[z0,z44,z3,z249,z8,z6]),(0,[z0,z374,z160,z5,z8,z124]),(0,[z0,z2,z3,z5,z716,z6]),(0,[z0,z2,z3,z717,z8,z6])],[(0,[z0,z2,z5,z8,z718,z6]),(0,[z15,z0,z3,z184,z8,z6]),(0,[z719,z0,z2,z3,z8,z6]),(0,[z0,z2,z154,z5,z8,z6]),(0,[z0,z720,z2,z3,z5,z8]),(0,[z0,z84,z3,z118,z8,z6]),(0,[z0,z721,z3,z5,z8,z6])],[(0,[z2,z722,z139,z5,z8,z6]),(0,[z0,z2,z3,z723,z8,z6]),(0,[z100,z2,z3,z253,z8,z57]),(0,[z0,z2,z5,z8,z64,z213]),(0,[z0,z2,z357,z3,z249,z8]),(0,[z0,z724,z3,z5,z8,z6]),(0,[z0,z725,z2,z3,z8,z6])]],
   [[(0,[z131,z0,z61,z3,z5,z6]),(0,[z0,z2,z3,z5,z726,z6]),(0,[z0,z3,z5,z148,z6,z563]),(0,[z0,z13,z2,z457,z5,z8]),(1,[z0,z3,z5,z8,z727])],[(0,[z0,z2,z135,z316,z8,z6]),(0,[z0,z2,z3,z728,z5,z8]),(0,[z0,z521,z3,z180,z8,z6])],[(0,[z0,z729,z3,z5,z8,z6]),(0,[z0,z506,z2,z5,z195,z6]),(0,[z0,z2,z3,z5,z730,z8]),(0,[z0,z129,z2,z5,z6,z91])],[(0,[z0,z2,z3,z5,z8,z731]),(0,[z0,z2,z3,z732,z8,z6]),(0,[z0,z2,z3,z5,z8,z164]),(0,[z0,z1,z3,z5,z148,z263]),(0,[z0,z2,z733,z25,z8,z6]),(0,[z0,z78,z84,z3,z8,z6])],[(0,[z0,z2,z3,z734,z8,z6]),(0,[z0,z2,z735,z3,z5,z6]),(0,[z2,z3,z5,z8,z736,z6]),(0,[z0,z262,z13,z160,z5,z8]),(0,[z0,z2,z3,z5,z123,z379]),(0,[z0,z238,z51,z3,z8,z52])],[(0,[z170,z0,z3,z316,z8,z6]),(0,[z170,z0,z357,z3,z5,z8]),(0,[z0,z2,z737,z5,z8,z6]),(0,[z0,z738,z3,z5,z8,z6]),(0,[z0,z739,z3,z5,z8,z6])],[(0,[z0,z133,z3,z180,z8,z6]),(0,[z147,z226,z3,z70,z8,z6]),(0,[z0,z2,z29,z3,z5,z530]),(0,[z0,z2,z740,z5,z8,z6]),(0,[z0,z2,z253,z8,z233,z6]),(0,[z0,z262,z707,z5,z8,z6]),(0,[z0,z2,z3,z5,z741,z6]),(0,[z0,z742,z3,z5,z8,z6]),(0,[z0,z28,z2,z422,z3,z8])],[(0,[z30,z89,z2,z5,z8,z6]),(1,[z2,z3,z5,z711,z6]),(0,[z0,z2,z333,z205,z8,z6]),(0,[z0,z202,z3,z62,z8,z6]),(0,[z0,z78,z2,z357,z3,z8]),(0,[z0,z743,z2,z3,z5,z6]),(0,[z181,z0,z2,z135,z8,z6]),(0,[z0,z265,z3,z744,z8,z6])]],
   [[(0,[z15,z2,z3,z481,z8,z6]),(0,[z0,z2,z3,z5,z745,z8]),(0,[z0,z746,z3,z5,z8,z6]),(0,[z100,z506,z2,z5,z8,z57]),(0,[z2,z3,z5,z747,z8,z6]),(0,[z0,z2,z154,z5,z107,z6]),(0,[z0,z18,z3,z5,z748,z6]),(0,[z0,z2,z221,z5,z6,z749]),(0,[z429,z0,z13,z2,z5,z8])],[(0,[z147,z0,z2,z196,z8,z6]),(0,[z0,z77,z5,z8,z233,z6]),(0,[z0,z750,z2,z3,z5,z8]),(1,[z90,z129,z2,z5,z6]),(0,[z0,z2,z3,z169,z39,z6])],[(0,[z151,z2,z31,z3,z5,z6]),(0,[z0,z2,z138,z3,z5,z6]),(0,[z0,z151,z2,z3,z268,z6]),(0,[z0,z506,z2,z253,z8,z6]),(0,[z0,z2,z3,z751,z8,z6]),(0,[z0,z262,z81,z404,z8,z6]),(0,[z181,z0,z2,z135,z383,z8]),(0,[z0,z2,z3,z118,z109,z8])],[(0,[z0,z752,z2,z3,z8,z6]),(0,[z0,z2,z722,z5,z8,z6]),(0,[z2,z3,z5,z8,z6,z197]),(0,[z136,z373,z3,z5,z153,z6]),(0,[z136,z0,z159,z2,z5,z6]),(0,[z753,z0,z2,z3,z8,z6]),(0,[z0,z2,z3,z754,z5,z8])],[(0,[z755,z2,z3,z5,z8,z6]),(0,[z0,z3,z706,z62,z8,z6]),(0,[z0,z13,z2,z3,z249,z8])],[(0,[z131,z0,z3,z54,z8,z6]),(0,[z0,z756,z3,z5,z8,z6]),(0,[z0,z3,z5,z757,z8,z6]),(0,[z0,z758,z3,z5,z8,z6]),(0,[z0,z159,z2,z333,z8,z6]),(0,[z0,z262,z314,z81,z5,z8]),(0,[z0,z2,z3,z4,z5,z257])],[(0,[z0,z2,z5,z195,z233,z6]),(0,[z0,z37,z3,z404,z8,z6])],[(0,[z0,z759,z2,z3,z5,z8]),(0,[z136,z2,z5,z205,z153,z6]),(0,[z0,z2,z5,z8,z6,z760])]],
   [[(0,[z0,z61,z2,z154,z5,z6]),(0,[z0,z160,z3,z5,z8,z124]),(0,[z0,z761,z3,z5,z8,z6]),(0,[z0,z762,z84,z5,z8,z6])],[(0,[z0,z763,z2,z3,z8,z6]),(0,[z15,z2,z3,z54,z8,z6]),(0,[z0,z2,z5,z8,z6,z764]),(0,[z0,z373,z5,z205,z8,z6]),(0,[z72,z2,z610,z3,z5,z8]),(0,[z0,z262,z61,z3,z5,z6]),(0,[z0,z129,z2,z211,z6,z91])],[(0,[z0,z765,z3,z5,z8,z6]),(0,[z0,z2,z766,z3,z5,z8]),(0,[z0,z2,z707,z5,z8,z6]),(0,[z2,z3,z5,z8,z6,z767]),(0,[z0,z3,z5,z8,z6,z727]),(0,[z181,z0,z202,z135,z8,z6])],[(0,[z2,z3,z5,z171,z711,z6]),(0,[z0,z60,z19,z5,z8,z6]),(0,[z0,z2,z196,z25,z8,z6]),(0,[z2,z3,z5,z8,z6,z768]),(0,[z0,z2,z3,z118,z5,z75])],[(0,[z0,z226,z3,z5,z8,z6]),(0,[z0,z2,z3,z769,z8,z6]),(0,[z0,z2,z422,z3,z123,z6])],[(0,[z30,z2,z722,z5,z8,z6]),(0,[z15,z0,z2,z196,z8,z6]),(0,[z136,z2,z3,z5,z191,z153]),(0,[z0,z2,z3,z770,z8,z6]),(0,[z0,z61,z2,z357,z3,z5]),(0,[z0,z2,z3,z771,z8,z6]),(0,[z0,z374,z44,z2,z5,z8]),(0,[z0,z261,z3,z5,z203,z8]),(0,[z0,z772,z2,z3,z5,z6])],[(0,[z0,z2,z3,z773,z8,z6]),(0,[z0,z3,z5,z8,z6,z774])],[(0,[z0,z2,z3,z775,z8,z6]),(0,[z0,z2,z3,z776,z8,z6]),(0,[z82,z3,z398,z62,z8,z6])]],
   [[(0,[z0,z2,z5,z8,z233,z6]),(0,[z0,z777,z3,z5,z8,z6]),(0,[z0,z778,z3,z5,z8,z6]),(0,[z438,z2,z154,z5,z8,z6])],[(0,[z0,z238,z3,z5,z8,z6]),(0,[z0,z82,z357,z3,z62,z8]),(0,[z90,z129,z2,z3,z5,z6]),(0,[z90,z129,z2,z5,z8,z6]),(0,[z2,z3,z5,z8,z6,z779])],[(0,[z0,z2,z3,z5,z8,z780]),(0,[z0,z2,z3,z8,z781,z6]),(0,[z0,z2,z782,z5,z8,z6]),(0,[z79,z2,z5,z8,z323,z6]),(0,[z136,z159,z2,z5,z8,z6]),(0,[z0,z73,z3,z62,z8,z6]),(0,[z0,z2,z422,z29,z3,z6])],[(0,[z0,z783,z3,z5,z8,z6]),(0,[z0,z2,z3,z784,z8,z6]),(0,[z0,z3,z5,z785,z8,z6]),(0,[z0,z2,z154,z168,z5,z8]),(0,[z0,z2,z5,z6,z749,z91]),(0,[z0,z28,z2,z3,z5,z569])],[(0,[z0,z2,z3,z5,z786,z6]),(0,[z0,z2,z3,z249,z8,z6]),(0,[z0,z2,z3,z787,z8,z6]),(0,[z788,z2,z3,z5,z8,z6]),(0,[z0,z202,z3,z5,z383,z8]),(0,[z0,z3,z311,z8,z6,z228]),(0,[z0,z2,z3,z789,z8,z6]),(0,[z0,z3,z5,z8,z6,z790])],[(0,[z0,z506,z77,z5,z8,z6]),(0,[z0,z2,z63,z279,z5,z8]),(0,[z0,z2,z24,z733,z8,z6]),(0,[z0,z791,z3,z5,z8,z6]),(0,[z0,z2,z51,z3,z75,z8])],[(0,[z2,z3,z398,z54,z8,z6]),(0,[z0,z2,z3,z5,z792,z6])],[(0,[z0,z202,z3,z180,z8,z6]),(0,[z0,z2,z3,z793,z8,z6]),(0,[z0,z2,z63,z3,z5,z75]),(0,[z0,z2,z3,z5,z8,z794])]],
   [[(0,[z170,z3,z5,z398,z8,z6]),(0,[z0,z3,z5,z8,z795,z6]),(0,[z0,z2,z3,z5,z8,z796]),(0,[z0,z2,z3,z5,z8,z797])],[(0,[z0,z2,z3,z798,z8,z6]),(0,[z0,z2,z3,z799,z8,z6]),(0,[z0,z2,z800,z5,z8,z6]),(0,[z0,z2,z3,z5,z801,z8]),(0,[z0,z261,z3,z5,z8,z6]),(0,[z0,z13,z2,z5,z8,z14]),(0,[z0,z802,z3,z5,z8,z6]),(0,[z0,z84,z3,z169,z8,z6])],[(0,[z0,z2,z3,z803,z5,z8]),(0,[z3,z5,z8,z6,z228,z197])],[(0,[z30,z343,z2,z5,z8,z6]),(0,[z0,z804,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z805]),(0,[z0,z806,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z6,z807]),(0,[z0,z2,z3,z808,z8,z6]),(0,[z0,z77,z56,z3,z8,z6]),(0,[z0,z2,z5,z8,z6,z809]),(0,[z0,z37,z3,z204,z8,z6]),(0,[z0,z2,z3,z169,z627,z6])],[(0,[z0,z2,z3,z5,z8,z810]),(0,[z0,z270,z2,z3,z5,z8]),(0,[z0,z811,z3,z5,z8,z6]),(0,[z2,z3,z5,z107,z398,z6]),(0,[z0,z2,z357,z3,z169,z8]),(0,[z0,z2,z357,z3,z5,z107]),(0,[z0,z2,z3,z5,z812,z6]),(0,[z0,z3,z5,z8,z142,z727]),(0,[z0,z2,z3,z5,z813,z8]),(0,[z0,z2,z3,z814,z8,z6])],[(0,[z0,z815,z2,z5,z8,z6]),(0,[z137,z2,z526,z3,z5,z6]),(0,[z72,z0,z506,z2,z5,z8]),(0,[z0,z82,z3,z168,z62,z8])],[(0,[z170,z0,z196,z5,z8,z6]),(0,[z0,z144,z219,z3,z5,z8]),(0,[z193,z0,z2,z144,z3,z8]),(0,[z0,z2,z3,z5,z816,z8]),(0,[z0,z2,z3,z5,z8,z817]),(0,[z0,z19,z154,z5,z8,z6]),(0,[z0,z61,z19,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z818,z8,z6]),(0,[z30,z136,z129,z2,z5,z6]),(0,[z15,z2,z3,z398,z8,z6]),(0,[z147,z0,z2,z357,z3,z8]),(0,[z0,z2,z221,z178,z5,z6]),(0,[z0,z262,z314,z5,z8,z6]),(0,[z0,z44,z3,z5,z8,z284]),(0,[z0,z2,z3,z8,z819,z6])],[(0,[z0,z2,z3,z5,z820,z6]),(0,[z0,z2,z3,z821,z8,z6]),(0,[z0,z84,z3,z5,z123,z8])],[(0,[z0,z2,z3,z5,z822,z6]),(0,[z0,z2,z3,z5,z8,z823]),(0,[z0,z262,z388,z81,z5,z8]),(0,[z0,z2,z5,z8,z6,z824]),(0,[z0,z3,z5,z748,z232,z6]),(0,[z0,z374,z160,z2,z5,z8]),(0,[z0,z2,z3,z825,z8,z6]),(0,[z0,z13,z265,z3,z5,z8])],[(0,[z0,z2,z3,z5,z826,z6]),(0,[z0,z351,z373,z3,z8,z6]),(0,[z0,z1,z3,z5,z148,z6])],[(0,[z0,z2,z71,z3,z5,z6]),(0,[z100,z0,z506,z2,z5,z8]),(0,[z0,z82,z154,z62,z8,z6])],[(0,[z0,z2,z3,z5,z8,z827]),(0,[z30,z484,z139,z5,z8,z6]),(0,[z147,z2,z3,z828,z8,z6]),(0,[z0,z2,z56,z8,z233,z6])],[(0,[z0,z78,z2,z3,z5,z257]),(0,[z0,z422,z829,z3,z8,z6])],[(0,[z0,z2,z3,z5,z8,z830]),(0,[z0,z84,z3,z5,z8,z6]),(0,[z0,z13,z2,z3,z5,z75])]],
   [[(0,[z0,z2,z831,z3,z5,z8]),(0,[z15,z0,z84,z3,z8,z6]),(0,[z0,z3,z5,z195,z127,z6]),(0,[z2,z3,z5,z832,z8,z6]),(0,[z0,z37,z3,z464,z8,z6]),(0,[z0,z160,z5,z8,z165,z124]),(0,[z0,z261,z3,z211,z8,z6]),(1,[z0,z13,z265,z5,z8]),(0,[z0,z2,z3,z4,z6,z833])],[(0,[z0,z2,z3,z834,z8,z6]),(0,[z0,z3,z5,z8,z6,z835]),(0,[z0,z836,z3,z5,z8,z6])],[(0,[z0,z18,z3,z5,z579,z6]),(0,[z0,z2,z3,z168,z5,z107]),(0,[z0,z2,z24,z216,z8,z6]),(0,[z0,z2,z837,z3,z5,z6])],[(0,[z0,z160,z3,z5,z8,z549]),(0,[z0,z838,z2,z3,z8,z6]),(0,[z0,z2,z56,z3,z8,z6]),(0,[z0,z129,z261,z5,z6,z91])],[(0,[z0,z2,z839,z5,z8,z6]),(0,[z0,z484,z3,z268,z8,z6]),(0,[z15,z0,z2,z357,z3,z8]),(0,[z0,z840,z3,z5,z8,z6]),(0,[z0,z841,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z842]),(0,[z0,z2,z3,z843,z8,z6]),(0,[z0,z844,z2,z3,z8,z6]),(0,[z0,z78,z2,z3,z6,z252])],[(0,[z0,z2,z3,z5,z8,z845]),(0,[z0,z13,z2,z5,z8,z566]),(0,[z0,z2,z144,z3,z5,z8]),(0,[z0,z159,z5,z152,z8,z6]),(0,[z0,z351,z2,z3,z191,z8]),(0,[z0,z262,z154,z5,z8,z6]),(0,[z846,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z847]),(0,[z0,z2,z3,z848,z8,z6]),(0,[z0,z849,z3,z5,z8,z6]),(0,[z0,z2,z850,z3,z8,z6]),(0,[z0,z78,z2,z3,z107,z6])],[(0,[z15,z0,z187,z3,z8,z6]),(0,[z2,z3,z211,z8,z6,z197]),(0,[z0,z2,z3,z615,z8,z52])]],
   [[(0,[z0,z159,z373,z5,z8,z6]),(0,[z0,z71,z3,z5,z127,z6]),(1,[z0,z374,z160,z5,z8]),(0,[z2,z3,z5,z8,z6,z851])],[(0,[z0,z2,z3,z5,z8,z852]),(0,[z15,z536,z2,z3,z8,z6]),(0,[z147,z3,z70,z184,z8,z6]),(0,[z0,z2,z853,z5,z8,z6]),(0,[z0,z506,z2,z71,z5,z6]),(0,[z0,z854,z2,z3,z8,z6]),(0,[z0,z2,z3,z324,z5,z8]),(0,[z0,z2,z3,z8,z240,z6])],[(0,[z136,z2,z3,z5,z166,z6]),(0,[z0,z61,z2,z3,z168,z5])],[(0,[z131,z114,z3,z5,z8,z6]),(0,[z0,z77,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z855,z6]),(0,[z15,z0,z61,z2,z3,z6]),(0,[z0,z2,z856,z3,z5,z8]),(0,[z0,z78,z2,z3,z324,z98])],[(0,[z147,z2,z3,z70,z8,z6]),(0,[z0,z129,z2,z5,z203,z91])],[(0,[z0,z2,z3,z5,z8,z857]),(0,[z0,z858,z2,z3,z8,z6])],[(0,[z0,z2,z3,z859,z8,z6]),(0,[z0,z2,z3,z5,z860,z6]),(0,[z0,z861,z3,z5,z8,z6]),(0,[z0,z160,z541,z3,z5,z8]),(0,[z0,z2,z3,z785,z8,z6]),(0,[z90,z2,z3,z5,z203,z8]),(0,[z0,z2,z5,z8,z862,z14]),(0,[z0,z863,z3,z5,z8,z6]),(0,[z0,z864,z3,z5,z8,z6]),(0,[z865,z0,z2,z5,z8,z6])],[(0,[z0,z2,z138,z3,z268,z6]),(0,[z0,z2,z135,z733,z8,z6]),(0,[z0,z2,z5,z8,z64,z862]),(0,[z0,z2,z3,z4,z169,z6])]],
   [[(0,[z131,z866,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z867]),(0,[z0,z37,z3,z5,z8,z164]),(0,[z0,z2,z3,z109,z8,z794])],[(0,[z0,z3,z5,z868,z8,z6]),(0,[z79,z0,z448,z2,z5,z8]),(0,[z137,z2,z3,z5,z171,z6]),(0,[z0,z237,z3,z62,z8,z6]),(0,[z0,z1,z3,z5,z285,z6])],[(0,[z131,z0,z3,z249,z8,z6]),(0,[z170,z0,z61,z3,z5,z6]),(0,[z0,z3,z5,z8,z6,z869]),(0,[z0,z159,z2,z5,z191,z8]),(1,[z0,z707,z5,z8,z6]),(0,[z0,z2,z3,z5,z870,z6])],[(0,[z0,z2,z871,z3,z8,z6]),(0,[z0,z61,z1,z3,z5,z6]),(0,[z0,z78,z2,z3,z6,z289]),(0,[z0,z872,z2,z3,z5,z6]),(0,[z0,z129,z5,z6,z228,z91])],[(0,[z0,z2,z873,z5,z8,z6]),(0,[z0,z2,z3,z5,z874,z6]),(0,[z137,z0,z159,z2,z5,z6]),(0,[z0,z2,z3,z744,z8,z6]),(0,[z0,z3,z875,z5,z8,z6]),(0,[z0,z78,z2,z3,z6,z292])],[(0,[z30,z193,z2,z139,z8,z6]),(0,[z0,z2,z3,z876,z8,z6]),(0,[z0,z19,z3,z249,z8,z6]),(0,[z877,z2,z3,z5,z8,z6]),(0,[z0,z78,z2,z3,z363,z6]),(0,[z0,z421,z3,z204,z8,z6]),(1,[z0,z2,z5,z6,z749])],[(0,[z0,z2,z878,z5,z8,z6]),(0,[z181,z0,z2,z583,z8,z6]),(0,[z0,z262,z457,z5,z8,z6]),(0,[z438,z78,z2,z3,z8,z6]),(0,[z90,z0,z129,z2,z5,z6])],[(0,[z0,z2,z879,z3,z8,z6]),(0,[z0,z2,z3,z880,z5,z8]),(0,[z0,z881,z3,z5,z8,z6]),(0,[z0,z129,z2,z505,z5,z6]),(1,[z136,z159,z2,z5,z6]),(0,[z0,z60,z244,z5,z8,z6]),(0,[z0,z20,z3,z62,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z882,z6]),(0,[z0,z2,z883,z5,z8,z6]),(0,[z137,z2,z386,z3,z5,z6]),(0,[z0,z2,z56,z71,z3,z6]),(0,[z0,z2,z3,z884,z8,z6]),(0,[z0,z2,z3,z885,z249,z6]),(0,[z0,z2,z3,z886,z5,z8]),(0,[z0,z2,z3,z887,z8,z6])],[(0,[z3,z5,z398,z184,z8,z6]),(0,[z0,z2,z71,z5,z233,z6])],[(0,[z90,z2,z3,z5,z8,z6]),(0,[z888,z2,z3,z5,z8,z6]),(0,[z0,z2,z889,z3,z8,z6])],[(0,[z170,z3,z5,z651,z8,z6]),(0,[z0,z2,z3,z5,z8,z890]),(0,[z136,z2,z3,z5,z153,z6]),(0,[z0,z374,z2,z5,z8,z6]),(0,[z891,z2,z3,z5,z8,z6]),(0,[z0,z374,z5,z62,z8,z6]),(0,[z0,z18,z3,z5,z232,z6])],[(0,[z0,z2,z3,z5,z892,z6]),(0,[z0,z61,z3,z5,z232,z6])],[(0,[z0,z373,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z893]),(0,[z0,z2,z3,z5,z8,z894]),(0,[z72,z2,z3,z5,z8,z161]),(0,[z0,z2,z3,z895,z8,z6]),(0,[z0,z2,z3,z5,z383,z8]),(0,[z0,z2,z3,z211,z121,z8])],[(0,[z131,z3,z5,z184,z8,z6]),(0,[z0,z3,z896,z5,z8,z6]),(0,[z90,z2,z5,z106,z8,z6])],[(0,[z0,z2,z3,z5,z8,z897]),(0,[z170,z0,z3,z54,z8,z6]),(0,[z0,z2,z3,z169,z46,z6])]],
   [[(0,[z0,z2,z3,z5,z898,z6]),(0,[z0,z265,z3,z5,z8,z6]),(1,[z0,z2,z51,z3,z75]),(0,[z0,z2,z3,z899,z8,z6])],[(0,[z0,z900,z2,z3,z5,z8]),(0,[z0,z2,z5,z205,z8,z6]),(0,[z0,z129,z2,z311,z6,z91]),(0,[z0,z78,z2,z3,z6,z833]),(0,[z0,z3,z5,z8,z6,z901])],[(0,[z0,z2,z3,z5,z902,z6]),(0,[z0,z2,z3,z828,z8,z6]),(0,[z0,z2,z3,z5,z8,z862])],[(0,[z0,z2,z3,z903,z8,z6]),(0,[z0,z2,z3,z8,z6,z904]),(0,[z0,z262,z3,z249,z8,z6]),(0,[z0,z357,z84,z3,z5,z8]),(0,[z0,z2,z3,z5,z8,z905])],[(0,[z0,z2,z3,z5,z123,z17]),(0,[z136,z3,z5,z152,z153,z6]),(0,[z0,z351,z3,z152,z8,z6]),(0,[z0,z906,z3,z5,z8,z6]),(1,[z0,z2,z3,z8,z794]),(0,[z0,z2,z422,z3,z5,z123])],[(0,[z0,z219,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z907,z6]),(0,[z0,z2,z3,z5,z6,z908]),(0,[z0,z909,z3,z5,z8,z6]),(0,[z0,z2,z221,z5,z106,z6])],[(0,[z0,z910,z2,z5,z8,z6]),(0,[z0,z2,z3,z5,z911,z8]),(0,[z30,z2,z268,z139,z8,z6]),(0,[z0,z82,z61,z3,z62,z6]),(0,[z438,z2,z3,z169,z8,z6]),(0,[z0,z3,z180,z785,z8,z6]),(0,[z181,z0,z2,z135,z8,z413]),(0,[z90,z2,z3,z311,z8,z6]),(0,[z0,z2,z63,z5,z8,z64])],[(0,[z0,z151,z448,z2,z3,z5]),(0,[z0,z2,z3,z5,z8,z912]),(0,[z72,z0,z2,z3,z5,z195]),(0,[z0,z2,z3,z5,z123,z572])]],
   [[(0,[z0,z270,z3,z5,z152,z8]),(0,[z2,z3,z5,z8,z736,z57]),(0,[z0,z60,z707,z5,z8,z6]),(0,[z0,z2,z5,z8,z6,z749]),(0,[z0,z913,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z914,z8]),(0,[z0,z2,z3,z5,z8,z915]),(0,[z0,z5,z152,z205,z8,z6]),(0,[z0,z2,z357,z196,z5,z8]),(0,[z90,z2,z3,z211,z8,z6])],[(0,[z0,z18,z3,z5,z675,z6]),(0,[z0,z159,z270,z2,z5,z8]),(0,[z0,z2,z3,z191,z333,z8]),(0,[z0,z2,z63,z513,z5,z8]),(0,[z0,z2,z3,z5,z916,z6]),(0,[z0,z3,z121,z5,z8,z228]),(0,[z0,z78,z187,z3,z6,z98])],[(0,[z0,z917,z3,z5,z8,z6]),(0,[z181,z0,z2,z733,z8,z6]),(0,[z0,z2,z3,z918,z8,z6])],[(0,[z0,z202,z3,z5,z8,z6]),(0,[z2,z3,z5,z8,z6,z919]),(0,[z0,z2,z51,z3,z348,z52])],[(0,[z0,z2,z3,z920,z8,z6]),(0,[z0,z3,z5,z148,z132,z6]),(0,[z136,z159,z2,z3,z5,z6]),(0,[z100,z0,z2,z3,z5,z195]),(0,[z0,z262,z582,z5,z8,z6]),(0,[z0,z2,z3,z204,z8,z164]),(0,[z0,z265,z63,z3,z5,z8])],[(0,[z0,z3,z244,z5,z8,z6]),(0,[z261,z3,z5,z8,z6,z197]),(0,[z0,z2,z3,z8,z794,z52])],[(0,[z0,z129,z2,z5,z570,z6]),(0,[z0,z2,z144,z138,z3,z5]),(1,[z2,z3,z828,z8,z6]),(0,[z0,z2,z3,z5,z921,z6])]],
   [[(0,[z79,z0,z151,z2,z5,z6]),(0,[z0,z922,z2,z5,z8,z6]),(0,[z136,z2,z3,z5,z711,z6]),(0,[z0,z2,z3,z5,z8,z923]),(0,[z0,z2,z5,z924,z8,z6])],[(0,[z0,z2,z3,z8,z925,z6]),(0,[z136,z2,z3,z333,z153,z6]),(0,[z0,z3,z244,z5,z383,z8]),(0,[z0,z2,z3,z926,z8,z6]),(0,[z0,z13,z265,z5,z8,z6]),(0,[z0,z13,z2,z5,z8,z665]),(1,[z0,z2,z3,z6,z833]),(0,[z0,z2,z3,z169,z6,z833])],[(0,[z136,z270,z2,z3,z5,z153]),(0,[z136,z0,z2,z3,z5,z191]),(0,[z0,z927,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z928]),(0,[z193,z0,z219,z3,z8,z6]),(0,[z0,z929,z3,z5,z8,z6]),(0,[z136,z89,z2,z3,z5,z6]),(0,[z0,z373,z3,z333,z8,z6]),(0,[z0,z930,z3,z5,z8,z6]),(0,[z2,z3,z168,z5,z398,z8])],[(0,[z438,z2,z3,z5,z8,z6]),(0,[z0,z2,z931,z5,z8,z6]),(0,[z30,z448,z2,z139,z5,z8]),(0,[z100,z2,z71,z3,z5,z57]),(0,[z0,z78,z2,z3,z609,z6]),(0,[z0,z13,z5,z8,z344,z14])],[(0,[z0,z484,z138,z3,z5,z6]),(0,[z15,z2,z3,z16,z8,z6]),(0,[z0,z2,z56,z3,z195,z6]),(0,[z0,z2,z3,z5,z8,z263])],[(0,[z0,z452,z3,z62,z8,z6]),(0,[z0,z2,z3,z363,z8,z164])],[(0,[z0,z2,z3,z5,z8,z932]),(0,[z0,z2,z3,z4,z363,z6]),(0,[z0,z933,z3,z5,z8,z6]),(0,[z0,z28,z84,z3,z5,z8])]],
   [[(0,[z0,z37,z3,z458,z8,z6]),(0,[z15,z2,z396,z3,z8,z6]),(0,[z0,z2,z3,z118,z353,z8]),(0,[z0,z202,z3,z5,z8,z413]),(0,[z90,z2,z221,z3,z5,z6]),(0,[z0,z934,z3,z5,z8,z6])],[(0,[z0,z935,z3,z5,z8,z6]),(0,[z936,z2,z3,z5,z8,z6])],[(0,[z0,z2,z144,z3,z268,z8]),(0,[z0,z2,z3,z8,z937,z6])],[(0,[z100,z2,z56,z3,z8,z57]),(0,[z0,z3,z253,z8,z127,z6]),(0,[z2,z3,z5,z8,z6,z938]),(0,[z0,z701,z3,z5,z8,z124])],[(0,[z0,z939,z2,z5,z8,z6]),(0,[z0,z2,z940,z5,z8,z6]),(1,[z30,z151,z2,z5,z6]),(0,[z0,z262,z2,z5,z383,z8]),(0,[z0,z160,z3,z5,z8,z727]),(0,[z90,z3,z5,z8,z6,z228]),(0,[z0,z78,z7,z2,z3,z6])],[(0,[z0,z3,z152,z333,z8,z6]),(0,[z0,z77,z3,z5,z195,z6]),(0,[z0,z2,z3,z941,z5,z8]),(0,[z0,z160,z3,z176,z8,z124]),(0,[z0,z3,z942,z5,z8,z6]),(0,[z0,z129,z2,z121,z5,z91]),(0,[z0,z2,z3,z123,z240,z93]),(0,[z0,z2,z837,z3,z5,z93])],[(0,[z192,z0,z3,z62,z8,z6]),(0,[z0,z2,z943,z5,z8,z6]),(0,[z0,z2,z3,z944,z8,z6]),(0,[z0,z945,z2,z3,z5,z6]),(1,[z0,z3,z785,z8,z6]),(0,[z438,z2,z3,z5,z107,z6]),(0,[z0,z160,z84,z3,z5,z8]),(0,[z0,z44,z3,z5,z8,z727])],[(0,[z0,z2,z3,z946,z5,z8]),(0,[z30,z0,z151,z2,z5,z6]),(0,[z193,z0,z2,z3,z8,z6]),(0,[z0,z2,z24,z36,z8,z6]),(0,[z90,z2,z3,z121,z5,z8]),(0,[z0,z2,z3,z5,z6,z833])]],
   [[(0,[z67,z866,z3,z5,z8,z6]),(0,[z0,z947,z3,z5,z8,z6]),(0,[z0,z948,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z8,z949]),(0,[z0,z2,z950,z5,z8,z6]),(0,[z0,z261,z3,z311,z8,z6])],[(0,[z0,z2,z3,z951,z8,z6]),(0,[z193,z0,z2,z138,z3,z6]),(0,[z0,z78,z2,z3,z6,z412])],[(0,[z0,z3,z952,z5,z8,z6]),(0,[z0,z2,z953,z5,z8,z6]),(0,[z0,z2,z3,z954,z8,z6]),(0,[z0,z3,z5,z203,z8,z228])],[(0,[z30,z2,z505,z5,z8,z6]),(0,[z0,z955,z3,z5,z8,z6]),(0,[z2,z3,z5,z956,z8,z6]),(0,[z0,z2,z957,z3,z8,z6]),(0,[z0,z958,z3,z5,z8,z6]),(0,[z0,z2,z63,z605,z5,z8])],[(0,[z170,z67,z3,z54,z8,z6]),(0,[z0,z2,z959,z3,z5,z8]),(0,[z0,z3,z5,z8,z960,z6]),(0,[z438,z2,z357,z3,z5,z8]),(0,[z0,z2,z3,z961,z5,z8])],[(0,[z0,z77,z3,z253,z8,z6]),(0,[z2,z3,z5,z8,z161,z736]),(0,[z0,z2,z3,z962,z8,z6]),(0,[z0,z28,z2,z29,z3,z5])],[(0,[z0,z2,z3,z5,z8,z963]),(0,[z0,z2,z3,z964,z5,z8]),(0,[z0,z129,z2,z5,z6,z749])],[(0,[z0,z1,z187,z3,z5,z6]),(0,[z0,z2,z3,z965,z5,z8])]],
   [[(0,[z966,z2,z3,z5,z8,z6]),(0,[z0,z60,z5,z8,z6,z378]),(0,[z0,z82,z3,z62,z8,z6]),(0,[z0,z2,z3,z5,z8,z967]),(0,[z968,z0,z2,z3,z8,z6]),(0,[z2,z3,z311,z8,z6,z197]),(0,[z0,z2,z51,z3,z8,z52])],[(0,[z0,z969,z3,z5,z8,z6]),(0,[z0,z314,z2,z3,z5,z8]),(0,[z0,z617,z3,z62,z8,z6]),(1,[z0,z2,z733,z8,z6]),(0,[z0,z3,z970,z5,z8,z6]),(0,[z0,z2,z3,z971,z8,z6])],[(0,[z0,z2,z3,z972,z8,z6]),(0,[z0,z2,z5,z8,z64,z527]),(0,[z0,z2,z3,z973,z8,z6]),(0,[z0,z506,z2,z56,z8,z6]),(0,[z0,z3,z249,z8,z6,z124])],[(0,[z0,z37,z3,z785,z8,z6])],[(0,[z15,z2,z3,z828,z8,z6]),(0,[z0,z2,z3,z5,z195,z6]),(0,[z0,z2,z196,z5,z8,z6]),(0,[z0,z2,z5,z8,z6,z165]),(0,[z0,z2,z3,z5,z974,z6]),(0,[z0,z2,z3,z975,z8,z6]),(0,[z0,z2,z3,z976,z8,z6])],[(0,[z0,z3,z5,z8,z127,z6]),(0,[z0,z270,z2,z3,z333,z8]),(0,[z0,z3,z5,z8,z142,z277]),(0,[z0,z2,z837,z3,z5,z123])],[(0,[z67,z3,z5,z184,z8,z6]),(0,[z0,z977,z3,z5,z8,z6]),(0,[z0,z82,z3,z785,z8,z6]),(0,[z0,z44,z357,z3,z5,z8]),(0,[z0,z2,z51,z3,z249,z8]),(0,[z0,z2,z3,z5,z978,z6])],[(0,[z0,z262,z314,z2,z5,z8]),(0,[z0,z19,z5,z8,z6,z612]),(0,[z0,z2,z979,z5,z8,z6]),(0,[z0,z2,z3,z5,z123,z93])]],
   [[(0,[z0,z866,z3,z5,z8,z6]),(0,[z131,z0,z3,z316,z8,z6]),(0,[z131,z0,z357,z3,z5,z8]),(0,[z2,z3,z5,z171,z6,z304]),(0,[z0,z265,z5,z8,z64,z6])],[(0,[z0,z2,z980,z5,z8,z6]),(0,[z0,z981,z3,z5,z8,z6]),(0,[z100,z2,z3,z5,z166,z8]),(0,[z438,z2,z3,z168,z5,z8]),(0,[z0,z3,z204,z62,z8,z6]),(0,[z0,z2,z3,z5,z203,z8])],[(0,[z2,z3,z70,z54,z8,z6]),(0,[z0,z3,z982,z5,z8,z6]),(0,[z0,z2,z3,z983,z8,z6]),(0,[z0,z3,z62,z8,z6,z156]),(0,[z0,z2,z3,z5,z8,z984]),(0,[z0,z78,z2,z3,z8,z257])],[(0,[z100,z343,z2,z3,z5,z8]),(0,[z0,z3,z5,z8,z6,z344])],[(0,[z131,z335,z3,z5,z8,z6]),(0,[z0,z2,z3,z985,z5,z6]),(0,[z170,z0,z3,z249,z8,z6]),(0,[z0,z2,z3,z253,z8,z6]),(0,[z0,z56,z3,z8,z127,z6]),(0,[z0,z2,z3,z986,z5,z8]),(0,[z0,z2,z3,z4,z639,z6])],[(0,[z0,z2,z3,z5,z987,z6]),(0,[z0,z2,z5,z8,z6,z988]),(0,[z0,z1,z3,z204,z148,z6])],[(0,[z193,z0,z484,z3,z8,z6]),(0,[z0,z989,z3,z5,z8,z6]),(0,[z0,z990,z3,z5,z8,z6]),(0,[z0,z13,z2,z5,z8,z95]),(0,[z0,z2,z196,z5,z107,z6]),(0,[z0,z374,z37,z5,z8,z6]),(0,[z0,z2,z3,z991,z5,z8])],[(0,[z0,z2,z3,z62,z8,z413]),(0,[z0,z2,z3,z107,z363,z6]),(0,[z0,z44,z3,z5,z8,z142]),(0,[z0,z28,z2,z3,z5,z190])]],
   [[(0,[z0,z3,z404,z62,z8,z6]),(0,[z0,z78,z1,z3,z62,z6]),(0,[z992,z2,z3,z5,z8,z6]),(0,[z0,z374,z2,z5,z123,z8])],[(0,[z0,z993,z3,z5,z8,z6]),(0,[z0,z994,z3,z5,z8,z6]),(0,[z0,z261,z3,z121,z5,z8]),(0,[z0,z13,z2,z5,z8,z113]),(0,[z0,z2,z3,z995,z8,z6])],[(0,[z30,z151,z2,z139,z5,z6]),(0,[z15,z2,z3,z43,z8,z6]),(0,[z0,z314,z60,z2,z5,z8]),(0,[z0,z996,z2,z3,z5,z8])],[(0,[z147,z2,z3,z371,z8,z6]),(0,[z0,z160,z3,z5,z8,z95]),(0,[z0,z61,z2,z196,z5,z6]),(0,[z0,z160,z582,z3,z5,z8])],[(0,[z0,z2,z3,z997,z8,z6]),(0,[z0,z2,z196,z316,z8,z6]),(0,[z0,z2,z135,z648,z8,z6])],[(0,[z0,z2,z3,z5,z8,z6]),(1,[z866,z3,z5,z8,z6]),(0,[z438,z19,z3,z5,z8,z6]),(0,[z0,z37,z3,z180,z8,z6])],[(0,[z0,z3,z5,z184,z8,z6]),(0,[z0,z314,z19,z3,z5,z8]),(0,[z0,z187,z3,z5,z8,z6]),(0,[z0,z1,z3,z363,z148,z6]),(0,[z181,z0,z2,z8,z6,z445])],[(0,[z0,z2,z3,z5,z998,z8]),(0,[z0,z2,z3,z4,z5,z263]),(0,[z0,z999,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z1000,z5,z8,z6]),(0,[z0,z484,z144,z3,z5,z8]),(0,[z0,z2,z1001,z3,z8,z6]),(0,[z649,z0,z3,z62,z8,z6]),(0,[z0,z2,z3,z211,z203,z8]),(0,[z0,z2,z29,z3,z5,z694])],[(0,[z0,z2,z3,z5,z6,z1002]),(0,[z0,z28,z2,z3,z5,z425]),(0,[z0,z262,z357,z3,z5,z8]),(0,[z0,z357,z19,z3,z5,z8]),(0,[z0,z2,z357,z3,z118,z8])],[(0,[z0,z2,z1003,z5,z8,z6]),(0,[z0,z2,z3,z1004,z8,z6]),(0,[z0,z2,z5,z191,z205,z8]),(0,[z438,z82,z3,z62,z8,z6]),(0,[z0,z2,z5,z8,z6,z1005]),(0,[z0,z2,z422,z3,z123,z93])],[(0,[z0,z2,z3,z5,z8,z1006]),(0,[z30,z0,z448,z2,z5,z8]),(0,[z100,z2,z5,z8,z233,z57]),(0,[z0,z3,z5,z1007,z8,z6]),(0,[z0,z2,z3,z1008,z8,z6]),(0,[z0,z2,z3,z5,z8,z1009])],[(0,[z0,z1010,z3,z5,z8,z6]),(0,[z0,z159,z351,z2,z8,z6])],[(0,[z0,z19,z663,z5,z8,z6]),(0,[z170,z668,z3,z5,z8,z6]),(0,[z0,z2,z3,z1011,z8,z6]),(0,[z0,z13,z2,z361,z5,z8]),(0,[z212,z0,z2,z3,z5,z123])],[(0,[z131,z11,z3,z5,z8,z6]),(0,[z0,z3,z5,z152,z8,z6]),(0,[z0,z2,z3,z5,z6,z1012]),(0,[z0,z82,z3,z107,z62,z6]),(0,[z438,z2,z196,z5,z8,z6]),(0,[z0,z421,z3,z62,z8,z6]),(0,[z0,z2,z63,z5,z8,z862])],[(0,[z0,z2,z5,z8,z1013,z6]),(0,[z0,z2,z5,z8,z6,z1014]),(0,[z0,z2,z3,z5,z1015,z8]),(0,[z0,z2,z3,z5,z107,z6]),(0,[z0,z2,z51,z3,z75,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z1016]),(0,[z0,z373,z3,z5,z191,z8]),(0,[z0,z2,z3,z5,z1017,z6])],[(0,[z0,z2,z3,z5,z8,z1018]),(0,[z2,z3,z722,z5,z8,z6]),(0,[z0,z1019,z3,z5,z8,z6]),(0,[z137,z2,z3,z5,z711,z6]),(0,[z0,z2,z3,z1020,z8,z6]),(0,[z0,z2,z196,z168,z5,z8]),(0,[z0,z2,z1021,z5,z8,z6]),(0,[z0,z2,z3,z5,z1022,z6]),(0,[z0,z2,z3,z5,z8,z413]),(0,[z0,z2,z3,z311,z8,z6]),(0,[z0,z3,z5,z8,z6,z1023]),(0,[z0,z217,z2,z51,z3,z8])],[(0,[z0,z2,z3,z1024,z8,z6]),(0,[z0,z2,z3,z1025,z8,z6]),(0,[z1026,z0,z2,z3,z5,z6]),(0,[z0,z2,z422,z3,z123,z8])],[(0,[z131,z3,z5,z398,z8,z6]),(0,[z137,z0,z2,z3,z5,z191]),(0,[z438,z262,z3,z5,z8,z6]),(0,[z0,z2,z3,z1027,z8,z6]),(0,[z0,z2,z3,z5,z8,z1028]),(0,[z0,z3,z5,z148,z748,z6]),(0,[z0,z3,z1029,z5,z8,z6])],[(0,[z0,z2,z24,z316,z8,z6]),(0,[z0,z374,z160,z3,z5,z8]),(0,[z0,z2,z3,z211,z8,z6]),(0,[z0,z1030,z3,z5,z8,z6])],[(0,[z0,z2,z3,z1031,z8,z6]),(0,[z0,z2,z3,z316,z8,z6]),(0,[z0,z2,z357,z3,z5,z8]),(1,[z0,z2,z837,z3,z5])],[(0,[z0,z1032,z2,z5,z8,z6]),(0,[z1033,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z1034]),(0,[z0,z3,z461,z62,z8,z6]),(0,[z0,z2,z3,z1035,z5,z6]),(0,[z0,z1036,z3,z5,z8,z6]),(0,[z0,z2,z3,z388,z5,z8]),(0,[z0,z2,z3,z180,z8,z413])]],
   [[(0,[z0,z2,z1037,z5,z8,z6]),(0,[z0,z2,z3,z5,z123,z446]),(0,[z0,z202,z3,z404,z8,z6]),(0,[z0,z319,z3,z62,z8,z6]),(0,[z0,z2,z422,z3,z8,z6]),(0,[z0,z2,z3,z8,z6,z833])],[(0,[z0,z219,z3,z268,z8,z6]),(0,[z72,z2,z3,z5,z8,z736]),(0,[z0,z1,z3,z5,z148,z164]),(0,[z0,z13,z265,z5,z8,z14]),(0,[z0,z2,z51,z3,z5,z75])],[(0,[z131,z0,z196,z5,z8,z6]),(0,[z0,z2,z3,z5,z1038,z6]),(0,[z0,z2,z3,z1039,z8,z6]),(0,[z0,z2,z3,z107,z169,z6]),(0,[z0,z2,z1040,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z1041]),(0,[z0,z448,z219,z3,z5,z8]),(0,[z0,z2,z5,z106,z453,z6]),(0,[z0,z2,z3,z5,z8,z1042]),(0,[z0,z2,z3,z333,z8,z6]),(0,[z0,z1043,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z1044,z6])],[(0,[z0,z2,z3,z1045,z8,z6]),(0,[z0,z2,z5,z8,z6,z1046]),(0,[z1047,z0,z2,z3,z8,z6])],[(0,[z193,z0,z151,z2,z3,z6]),(0,[z0,z872,z2,z3,z249,z6]),(0,[z0,z2,z63,z5,z8,z430])],[(0,[z1048,z0,z2,z3,z8,z6]),(0,[z0,z13,z2,z5,z8,z862])],[(0,[z0,z2,z3,z1049,z8,z6]),(0,[z100,z2,z3,z5,z8,z736]),(0,[z1050,z2,z3,z5,z8,z6]),(0,[z0,z1051,z84,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z8,z1052]),(0,[z136,z351,z2,z3,z153,z6]),(0,[z0,z2,z3,z5,z885,z6])],[(0,[z0,z270,z373,z3,z5,z8]),(1,[z0,z2,z422,z3,z123])],[(0,[z147,z2,z3,z276,z8,z6]),(0,[z0,z82,z196,z62,z8,z6]),(0,[z0,z2,z3,z168,z5,z8]),(0,[z0,z2,z1053,z5,z8,z6])],[(0,[z866,z114,z3,z5,z8,z6]),(0,[z0,z5,z8,z127,z233,z6]),(0,[z0,z2,z1054,z3,z5,z8]),(0,[z0,z19,z5,z8,z6,z21]),(0,[z0,z44,z3,z118,z62,z8])],[(0,[z0,z1055,z3,z5,z8,z6]),(0,[z1056,z2,z3,z5,z8,z6]),(0,[z0,z18,z187,z3,z5,z6])],[(0,[z0,z2,z3,z5,z8,z1057]),(0,[z0,z2,z3,z1058,z8,z6]),(0,[z0,z1059,z3,z5,z8,z6]),(0,[z0,z2,z3,z363,z8,z6]),(0,[z0,z61,z187,z3,z5,z6]),(0,[z0,z2,z3,z118,z249,z8]),(0,[z0,z3,z244,z5,z8,z413]),(1,[z0,z2,z5,z8,z862])],[(0,[z0,z1060,z3,z5,z8,z6]),(0,[z0,z262,z314,z3,z5,z8]),(0,[z0,z421,z3,z180,z8,z6])],[(0,[z0,z1061,z2,z3,z5,z6]),(0,[z0,z448,z2,z3,z5,z8]),(0,[z147,z0,z3,z184,z8,z6]),(0,[z0,z1062,z2,z5,z8,z6]),(0,[z0,z3,z5,z8,z6,z228]),(0,[z0,z2,z3,z5,z748,z6]),(0,[z0,z2,z1063,z5,z8,z6]),(0,[z0,z2,z733,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z1064]),(0,[z0,z1030,z422,z3,z8,z6])]],
   [[(0,[z30,z2,z5,z642,z8,z6]),(0,[z0,z2,z3,z1065,z8,z6]),(0,[z0,z32,z2,z135,z8,z6]),(0,[z0,z78,z2,z3,z5,z263])],[(0,[z15,z2,z3,z83,z8,z6]),(0,[z0,z2,z196,z169,z8,z6]),(0,[z0,z1066,z3,z5,z8,z6])],[(0,[z0,z2,z3,z465,z8,z6]),(0,[z0,z2,z3,z5,z8,z1067]),(0,[z0,z2,z3,z5,z1068,z6]),(0,[z0,z3,z707,z5,z8,z6]),(0,[z0,z44,z3,z330,z5,z8]),(0,[z0,z2,z3,z121,z5,z8])],[(0,[z0,z1069,z2,z3,z5,z8]),(0,[z0,z44,z84,z3,z5,z8]),(0,[z1070,z0,z3,z5,z8,z6])],[(0,[z0,z1071,z2,z3,z5,z8]),(0,[z0,z2,z3,z109,z8,z695]),(0,[z0,z2,z3,z5,z348,z6]),(0,[z0,z2,z3,z684,z5,z123])],[(0,[z136,z159,z2,z5,z153,z6]),(0,[z0,z3,z5,z1072,z8,z6]),(0,[z100,z3,z5,z8,z127,z57]),(0,[z0,z2,z3,z5,z8,z1073])],[(0,[z0,z2,z3,z1074,z8,z6]),(0,[z100,z77,z3,z5,z8,z57]),(0,[z2,z3,z121,z5,z8,z197])],[(0,[z0,z1075,z2,z3,z8,z6]),(0,[z0,z1076,z3,z5,z8,z6]),(0,[z0,z1077,z3,z5,z8,z6]),(0,[z0,z1078,z3,z5,z8,z6])]],
   [[(0,[z0,z2,z3,z5,z1079,z6]),(0,[z0,z1080,z2,z3,z5,z8]),(0,[z0,z13,z265,z2,z5,z8]),(0,[z0,z2,z837,z3,z5,z8])],[(0,[z0,z3,z1081,z5,z8,z6]),(0,[z0,z2,z3,z5,z1082,z6]),(0,[z0,z2,z196,z135,z8,z6]),(0,[z0,z2,z63,z3,z249,z8])],[(0,[z0,z2,z3,z5,z8,z1083]),(0,[z0,z1084,z2,z3,z8,z6]),(0,[z0,z2,z29,z837,z3,z5])],[(0,[z0,z1085,z2,z3,z5,z8]),(0,[z1086,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z8,z1087]),(0,[z486,z0,z2,z3,z5,z123]),(0,[z0,z2,z5,z8,z6,z1088]),(0,[z0,z2,z3,z1089,z8,z6])],[(0,[z866,z2,z3,z5,z8,z6]),(0,[z0,z1090,z3,z5,z8,z6]),(0,[z0,z3,z5,z8,z748,z6]),(0,[z0,z44,z3,z540,z5,z8])],[(0,[z0,z3,z5,z1091,z8,z6]),(0,[z0,z2,z3,z5,z8,z1092]),(0,[z0,z60,z2,z5,z383,z8])],[(0,[z30,z2,z138,z139,z5,z6]),(0,[z2,z196,z5,z398,z8,z6]),(0,[z0,z2,z3,z204,z8,z263]),(0,[z90,z129,z2,z5,z6,z91]),(0,[z0,z2,z3,z5,z123,z209]),(0,[z0,z78,z2,z3,z6,z98]),(0,[z0,z2,z51,z3,z8,z794]),(0,[z0,z28,z2,z837,z3,z5])]],
   [[(0,[z0,z1093,z2,z3,z5,z6]),(0,[z0,z2,z3,z8,z6,z1094]),(0,[z0,z1095,z2,z3,z5,z8]),(0,[z0,z2,z1096,z3,z5,z8])],[(0,[z0,z2,z3,z1097,z5,z8]),(0,[z0,z2,z3,z1098,z8,z6]),(0,[z0,z2,z3,z5,z8,z1099]),(0,[z1100,z0,z3,z5,z8,z6]),(0,[z0,z51,z84,z3,z8,z52])],[(0,[z131,z179,z3,z5,z8,z6]),(0,[z0,z1101,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z1102,z8])],[(0,[z0,z2,z3,z5,z8,z736]),(0,[z0,z154,z244,z5,z8,z6]),(0,[z0,z829,z3,z5,z8,z6])],[(0,[z0,z707,z81,z5,z8,z6])],[(0,[z0,z1103,z2,z5,z8,z6]),(0,[z170,z866,z3,z5,z8,z6]),(0,[z100,z2,z3,z5,z8,z57]),(0,[z0,z2,z3,z1104,z8,z6]),(0,[z0,z2,z3,z8,z1105,z6])],[(0,[z0,z262,z81,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z1106]),(0,[z0,z2,z3,z5,z8,z1107])],[(0,[z170,z3,z5,z8,z338,z6]),(0,[z0,z3,z1108,z5,z8,z6]),(0,[z0,z262,z5,z8,z85,z6]),(0,[z0,z3,z5,z8,z727,z124]),(0,[z129,z2,z5,z6,z197,z91]),(0,[z2,z1109,z3,z5,z8,z6]),(0,[z0,z2,z3,z8,z6,z794])]],
   [[(0,[z0,z2,z3,z8,z1110,z6]),(0,[z0,z2,z3,z363,z8,z263]),(0,[z0,z1111,z3,z5,z8,z6]),(0,[z0,z2,z3,z1112,z8,z6])],[(0,[z2,z3,z5,z398,z8,z6]),(0,[z0,z151,z219,z3,z5,z6]),(0,[z193,z0,z448,z2,z3,z8])],[(0,[z0,z409,z3,z62,z8,z6]),(0,[z0,z374,z28,z2,z5,z8]),(0,[z1113,z2,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z1114,z6]),(0,[z0,z2,z3,z1115,z8,z6]),(0,[z0,z2,z3,z1116,z8,z6]),(0,[z1117,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z1118,z8,z6])],[(0,[z0,z1119,z2,z3,z5,z6]),(0,[z0,z1120,z3,z5,z8,z6])],[(0,[z0,z2,z1121,z5,z8,z6]),(0,[z0,z2,z3,z1122,z5,z8]),(0,[z0,z2,z3,z1123,z5,z8]),(0,[z0,z2,z1124,z5,z8,z6])],[(0,[z0,z2,z3,z5,z1125,z6]),(0,[z0,z3,z5,z62,z8,z164]),(0,[z2,z3,z5,z203,z8,z197]),(0,[z0,z2,z51,z3,z8,z292])],[(0,[z283,z0,z13,z2,z5,z8]),(0,[z0,z3,z5,z8,z6,z1126]),(0,[z0,z61,z2,z3,z5,z6])]],
   [[(0,[z0,z506,z2,z5,z8,z6]),(0,[z0,z2,z1127,z5,z8,z6]),(1,[z2,z3,z5,z8,z736]),(0,[z0,z2,z3,z5,z8,z727]),(0,[z0,z1051,z2,z5,z8,z6])],[(0,[z504,z0,z129,z2,z5,z6]),(0,[z0,z2,z3,z404,z8,z6]),(0,[z0,z262,z128,z5,z8,z6]),(0,[z0,z2,z3,z203,z311,z8]),(0,[z0,z78,z421,z3,z6,z98])],[(0,[z30,z2,z139,z5,z8,z6]),(0,[z0,z2,z3,z5,z1128,z6]),(0,[z0,z219,z138,z3,z5,z6]),(0,[z0,z2,z1129,z5,z8,z6]),(0,[z0,z3,z5,z1130,z8,z6]),(0,[z0,z3,z5,z1131,z8,z6])],[(0,[z0,z262,z135,z62,z8,z6]),(0,[z0,z3,z785,z62,z8,z6]),(0,[z0,z1,z3,z5,z748,z6]),(0,[z0,z374,z160,z5,z8,z6]),(0,[z0,z571,z3,z5,z8,z142]),(0,[z0,z1132,z3,z5,z8,z6]),(0,[z0,z1133,z3,z5,z8,z6]),(0,[z0,z2,z3,z6,z833,z98])],[(0,[z0,z2,z3,z1134,z8,z6]),(0,[z1135,z0,z3,z5,z8,z6])],[(0,[z0,z151,z2,z3,z5,z6]),(0,[z0,z374,z5,z8,z142,z6]),(0,[z0,z2,z3,z169,z8,z257]),(0,[z0,z2,z3,z5,z123,z252])],[(0,[z0,z262,z81,z316,z8,z6]),(0,[z0,z2,z3,z5,z1136,z6]),(0,[z0,z2,z3,z496,z109,z8]),(1,[z0,z78,z2,z3,z257]),(0,[z0,z78,z2,z3,z257,z6])],[(0,[z170,z67,z3,z5,z8,z6]),(0,[z0,z2,z3,z1137,z8,z6]),(0,[z0,z2,z3,z1138,z8,z6]),(0,[z0,z2,z3,z5,z8,z1139]),(0,[z0,z2,z3,z5,z8,z1140]),(0,[z0,z28,z2,z550,z3,z5])]],
   [[(0,[z0,z2,z3,z5,z8,z1141]),(0,[z0,z2,z1142,z3,z5,z8]),(0,[z0,z2,z1143,z5,z8,z6]),(0,[z0,z2,z3,z5,z191,z8]),(0,[z0,z2,z1144,z3,z5,z8]),(0,[z0,z2,z3,z118,z587,z8])],[(0,[z0,z2,z3,z268,z8,z6]),(0,[z0,z448,z2,z138,z3,z5]),(0,[z147,z2,z3,z398,z8,z6]),(0,[z0,z2,z1145,z5,z8,z6]),(0,[z0,z2,z3,z1146,z8,z6]),(0,[z0,z1147,z3,z5,z8,z6])],[(0,[z15,z131,z3,z62,z8,z6]),(0,[z0,z351,z2,z205,z8,z6]),(0,[z0,z77,z71,z3,z5,z6]),(0,[z61,z2,z3,z5,z398,z6]),(0,[z0,z1148,z2,z5,z8,z6])],[(0,[z1149,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z733,z8,z6]),(0,[z0,z1150,z3,z5,z8,z6]),(0,[z0,z3,z211,z8,z6,z228])],[(0,[z0,z2,z3,z5,z8,z1151]),(0,[z0,z2,z3,z1152,z8,z6]),(0,[z0,z2,z3,z5,z1153,z8])],[(0,[z0,z262,z167,z5,z8,z6]),(0,[z30,z219,z139,z5,z8,z6])],[(0,[z0,z3,z5,z8,z6,z1154]),(0,[z0,z2,z357,z154,z5,z8]),(0,[z90,z261,z3,z5,z8,z6])],[(0,[z0,z2,z3,z1155,z8,z6]),(0,[z30,z151,z2,z5,z8,z6]),(0,[z30,z151,z2,z3,z5,z6]),(1,[z0,z3,z5,z748,z6]),(0,[z0,z2,z3,z121,z311,z8]),(0,[z0,z2,z3,z1156,z8,z6]),(0,[z0,z84,z3,z8,z6,z52]),(0,[z0,z3,z5,z1157,z8,z6])]],
   [[(0,[z0,z2,z1158,z5,z8,z6]),(0,[z0,z2,z3,z5,z1159,z6]),(0,[z0,z2,z24,z25,z8,z6])],[(0,[z0,z3,z5,z8,z6,z1160]),(0,[z2,z3,z828,z16,z8,z6]),(0,[z0,z1161,z3,z5,z8,z6]),(0,[z147,z0,z84,z3,z8,z6]),(0,[z0,z3,z5,z152,z191,z8]),(0,[z0,z270,z2,z5,z205,z8]),(0,[z0,z2,z3,z1162,z8,z6]),(0,[z1163,z0,z2,z3,z5,z8]),(0,[z0,z2,z3,z118,z688,z8])],[(0,[z0,z2,z1164,z5,z8,z6]),(0,[z0,z1,z3,z5,z522,z6]),(0,[z0,z160,z3,z249,z8,z124]),(0,[z0,z1165,z3,z5,z8,z6]),(0,[z0,z2,z51,z3,z75,z52])],[(0,[z0,z2,z3,z5,z8,z257])],[(0,[z0,z448,z2,z3,z268,z8]),(0,[z0,z3,z5,z8,z6,z1166]),(0,[z0,z2,z3,z1167,z8,z6])],[(0,[z0,z2,z3,z1168,z8,z6]),(0,[z0,z2,z3,z1169,z8,z6]),(1,[z0,z262,z314,z5,z8]),(0,[z0,z2,z3,z62,z75,z6]),(0,[z2,z3,z1170,z5,z8,z6]),(0,[z0,z265,z3,z1156,z8,z6]),(0,[z0,z1171,z3,z5,z8,z6])],[(0,[z1172,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z109,z8,z182])],[(0,[z0,z2,z3,z54,z8,z6]),(0,[z0,z2,z1173,z3,z5,z8]),(0,[z0,z3,z5,z8,z1174,z6]),(0,[z0,z2,z3,z204,z8,z6]),(0,[z0,z2,z3,z5,z8,z1175])]],
   [[(0,[z0,z484,z3,z5,z8,z6]),(0,[z0,z2,z3,z1176,z5,z6]),(0,[z0,z1177,z3,z5,z8,z6]),(0,[z147,z0,z187,z3,z8,z6]),(0,[z2,z357,z3,z5,z398,z8]),(0,[z0,z78,z2,z196,z8,z6]),(0,[z2,z3,z5,z8,z6,z1178])],[(0,[z131,z391,z3,z5,z8,z6]),(0,[z0,z3,z5,z8,z142,z697]),(0,[z0,z2,z1179,z3,z8,z6]),(0,[z438,z61,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z8,z1180]),(0,[z0,z3,z5,z8,z6,z1181]),(0,[z0,z2,z762,z5,z8,z6])],[(0,[z30,z2,z144,z139,z5,z8]),(0,[z0,z351,z2,z3,z8,z6]),(0,[z0,z2,z3,z195,z253,z6]),(0,[z0,z2,z3,z176,z8,z6]),(0,[z181,z0,z135,z244,z8,z6]),(0,[z0,z2,z3,z5,z6,z749])],[(0,[z0,z2,z1182,z3,z5,z6]),(0,[z0,z421,z3,z5,z8,z6]),(0,[z2,z154,z5,z398,z8,z6])],[(0,[z0,z151,z484,z3,z5,z6]),(0,[z0,z1183,z3,z5,z8,z6]),(0,[z147,z0,z61,z2,z3,z6]),(0,[z147,z494,z2,z3,z8,z6])],[(0,[z0,z2,z1184,z3,z5,z8]),(0,[z0,z2,z3,z1185,z8,z6]),(0,[z0,z3,z1186,z5,z8,z6]),(0,[z2,z3,z70,z828,z8,z6]),(0,[z0,z2,z3,z1187,z8,z6]),(0,[z0,z2,z3,z1188,z8,z6]),(0,[z0,z2,z51,z3,z8,z379])],[(0,[z0,z1189,z2,z3,z5,z8]),(0,[z0,z2,z5,z106,z6,z749]),(0,[z0,z2,z3,z118,z8,z794])],[(0,[z0,z2,z3,z5,z1190,z8]),(0,[z0,z2,z1191,z5,z8,z6])]],
   [[(0,[z0,z484,z448,z3,z5,z8]),(0,[z2,z3,z828,z5,z8,z6])],[(0,[z0,z1192,z3,z5,z8,z6])],[(0,[z0,z2,z3,z5,z1193,z8]),(0,[z0,z78,z2,z3,z257,z98])],[(0,[z0,z1194,z3,z5,z8,z6])],[(0,[z0,z1195,z3,z5,z8,z6]),(0,[z0,z2,z5,z8,z6,z862]),(0,[z0,z2,z1196,z5,z8,z6])],[(0,[z136,z2,z45,z3,z5,z6]),(0,[z0,z2,z51,z3,z8,z397]),(0,[z2,z3,z5,z711,z153,z6]),(0,[z0,z506,z5,z8,z127,z6]),(0,[z0,z262,z244,z5,z8,z6]),(0,[z0,z357,z3,z5,z8,z124])],[(0,[z0,z2,z3,z5,z8,z1197]),(0,[z136,z2,z3,z5,z570,z6]),(0,[z0,z2,z3,z1198,z5,z8]),(0,[z2,z3,z5,z8,z711,z6]),(0,[z159,z2,z5,z171,z8,z6]),(0,[z0,z13,z356,z2,z5,z8]),(0,[z1199,z2,z3,z5,z8,z6])],[(0,[z0,z1200,z2,z3,z5,z8]),(0,[z0,z159,z2,z5,z8,z6]),(0,[z0,z2,z3,z5,z8,z1201]),(0,[z0,z78,z2,z3,z23,z6]),(0,[z100,z2,z3,z5,z195,z57]),(0,[z0,z262,z251,z5,z8,z6]),(0,[z0,z2,z3,z5,z75,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 531).take 537) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1068).take 77) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1145)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [531, 537, 77] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 93).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 196).take 60).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [93, 103, 60] = true :=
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

end PEqualNP.Outside.L_meta_82257

theorem PEqualNP.Outside.L_meta_82257 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3902799872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3902799872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82257.solve