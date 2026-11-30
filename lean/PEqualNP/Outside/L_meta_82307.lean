import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82307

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
  Nat.testBit (3936929920 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x020099bc1de0ad6d#64 ++ 0x0080266f07782b5b#64 ++ 0xbbb1fffc3fe1ffff#64 ++ 0xeeec7fff0ff87fff#64 : BitVec 256),
   (0xa1164455eeee6314#64 ++ 0xa84591157bbb98c5#64 ++ 0xd7fe447ffffe631d#64 ++ 0x75ff911fffff98c7#64 : BitVec 256),
   (0x908b868ec37783a0#64 ++ 0x6422e1a3b0dde0e8#64 ++ 0xe5df878fc3ff83e1#64 ++ 0xb977e1e3f0ffe0f8#64 : BitVec 256),
   (0x705de80f743bf400#64 ++ 0x1c177a03dd0efd00#64 ++ 0xfefff80ffc3ffc02#64 ++ 0x3fbffe03ff0fff00#64 : BitVec 256),
   (0x082f7760001d5ad8#64 ++ 0x020bddd8000756b6#64 ++ 0xf8fffff0003fffff#64 ++ 0xfe3ffffc000fffff#64 : BitVec 256),
   (0x07fffffbbb800000#64 ++ 0x01fffffeeee00000#64 ++ 0xff1fffffffc00000#64 ++ 0x3fc7fffffff00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x020099bc1da0a400 0x0080266f07682900 0xbbb1fffc3fe1fc02 0x2eec7fff0ff87f00

def z1 : W := mkw 0x020099bc1de0ad6d 0x0080266f07782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z2 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z3 : W := mkw 0x082f7760001d5ad8 0x020bddd8000756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z4 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z5 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z6 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z7 : W := mkw 0x70000004443bf400 0x1c000001110efd00 0x00e00000003ffc02 0x00380000000fff00

def z8 : W := mkw 0x90000004407783a0 0x64000001101de0e8 0x00c00000003f83e1 0x80300000000fe0f8

def z9 : W := mkw 0x20144005642a6000 0x08051001590a9800 0xd6fe400ffc3e6000 0x35bf9003ff0f9800

def z10 : W := mkw 0x5049a80a10119400 0x14126a0284046500 0x2801b80000019c02 0x0a006e0000006700

def z11 : W := mkw 0x908b860ec2378280 0x6422e183b08de0a0 0xe4df800fc03f8000 0x3937e003f00fe000

def z12 : W := mkw 0x705d6007643b7000 0x1c175801d90edc00 0xd6fe400ffc3e6000 0x35bf9003ff0f9800

def z13 : W := mkw 0x08000000001d5ad8 0x02000000000756b6 0x00e00000003fffff 0xc0380000000fffff

def z14 : W := mkw 0x0000000000150280 0x00000000000540a0 0x00c00000003f83e1 0x80300000000fe0f8

def z15 : W := mkw 0xa1020454ceee6314 0xa840811533bb98c5 0x01e0047003fe631d 0x4078011c00ff98c7

def z16 : W := mkw 0x01164451aa800000 0x004591146aa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z17 : W := mkw 0x211440512c886014 0x884510144b221805 0x122040703c00601c 0x4488101c0f001807

def z18 : W := mkw 0x505de80b30119400 0x14177a02cc046500 0xfe1ff80ffc019c02 0x3f87fe03ff006700

def z19 : W := mkw 0x625479313c887c4d 0x18951e4c4f221f13 0x1a2078703c007c1e 0x46881e1c0f001f07

def z20 : W := mkw 0x0ffffffbbb9d5ad8 0x03fffffeeee756b6 0xffffffffffffffff 0xffffffffffffffff

def z21 : W := mkw 0xf15fec5ffefff714 0xbc57fb17ffbffdc5 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z22 : W := mkw 0xa0000004446e6314 0xa8000001111b98c5 0x00e00000003e631d 0x40380000000f98c7

def z23 : W := mkw 0x0ffffffbbb840ad8 0x03fffffeeee102b6 0xff1fffffffc003fd 0xffc7fffffff000ff

def z24 : W := mkw 0x80820680834403a0 0x602081a020d100e8 0x0100078003c003e1 0x804001e000f000f8

def z25 : W := mkw 0x000000000040096d 0x000000000010025b 0x00000000000003fd 0xc0000000000000ff

def z26 : W := mkw 0x000000040460ad6d 0x0000000101182b5b 0x00a000000021ffff 0xc028000000087fff

def z27 : W := mkw 0x05ff6643a2000000 0x017fd990e8800000 0x440e0003c0000000 0x11038000f0000000

def z28 : W := mkw 0x020019301c802c4d 0x0080064c07200b13 0x1a2078703c007c1e 0x46881e1c0f001f07

def z29 : W := mkw 0x6054680134087400 0x18151a004d021d00 0x1a2078003c007c02 0x06881e000f001f00

def z30 : W := mkw 0x810204508ac40314 0xa040811422b100c5 0x0100047003c0031d 0x4040011c00f000c7

def z31 : W := mkw 0x015fec5bba800000 0x0057fb16eea00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z32 : W := mkw 0x08aff7ea831d5ad8 0x022bfdfaa0c756b6 0xfdffffffc3ffffff 0xff7ffffff0ffffff

def z33 : W := mkw 0x008b868a83000000 0x0022e1a2a0c00000 0xe51f878fc3c00000 0x3947e1e3f0f00000

def z34 : W := mkw 0x97fffffffbf783a0 0x65fffffffefde0e8 0xffdfffffffff83e1 0xbff7ffffffffe0f8

def z35 : W := mkw 0x0000000440220000 0x0000000110088000 0xc4de000fc03e0000 0x31378003f00f8000

def z36 : W := mkw 0x07d0889fbfe0a525 0x01f42227eff82949 0x0700000fffc00000 0x01c00003fff00000

def z37 : W := mkw 0x04e9220200000000 0x013a488080000000 0x0000000000000000 0x0000000000000000

def z38 : W := mkw 0x700000044422a400 0x1c0000011108a900 0x0000000000000000 0x0000000000000000

def z39 : W := mkw 0x8000000000440314 0xa0000000001100c5 0x000000000000031d 0x40000000000000c7

def z40 : W := mkw 0xa7b657f5efee6314 0xa9ed95fd7bfb98c5 0xd7fe47fffffe631d 0x75ff91ffffff98c7

def z41 : W := mkw 0x808b868a834403a0 0x6022e1a2a0d100e8 0xe51f878fc3c003e1 0xb947e1e3f0f000f8

def z42 : W := mkw 0xf05de80f747ff714 0xbc177a03dd1ffdc5 0xfefff80ffc3fff1f 0x7fbffe03ff0fffc7

def z43 : W := mkw 0x1009800e40338000 0x04026003900ce000 0xe4df800fc03f8000 0x3937e003f00fe000

def z44 : W := mkw 0x9000000040170280 0x640000001005c0a0 0x00400000001e0000 0x0010000000078000

def z45 : W := mkw 0x000000040460a525 0x0000000101182949 0x0000000000000000 0x0000000000000000

def z46 : W := mkw 0x0000880c1420a400 0x0000220305082900 0xbab1f80c3c21fc02 0x2eac7e030f087f00

def z47 : W := mkw 0x705d6003601b5000 0x1c175800d806d400 0x444e0003c01e0000 0x11138000f0078000

def z48 : W := mkw 0x082f6640001d5290 0x020bd990000754a4 0xd0fe4470003e631d 0x743f911c000f98c7

def z49 : W := mkw 0x020099a811008c69 0x0080266a0440231a 0x2801bb8000019ce2 0x8a006ee000006738

def z50 : W := mkw 0x07d0889bbb800000 0x01f42226eee00000 0x0700000fffc00000 0x01c00003fff00000

def z51 : W := mkw 0xa1164441e20e4210 0xa845911078839084 0x444e0003c01e0000 0x11138000f0078000

def z52 : W := mkw 0x2000000004086014 0x8800000001021805 0x002000000000601c 0x4008000000001807

def z53 : W := mkw 0x01100011aa800000 0x004400046aa00000 0x0700000fffc00000 0x01c00003fff00000

def z54 : W := mkw 0x0316ddf9bb800000 0x00c5b77e6ee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z55 : W := mkw 0xa316ddfdffeeef7d 0xa8c5b77f7ffbbbdf 0xffffffffffffffff 0xffffffffffffffff

def z56 : W := mkw 0xa1100015eee22104 0xa84400057bb88841 0x0700000fffc00000 0x01c00003fff00000

def z57 : W := mkw 0x787f6643601f5290 0x1e1fd990d807d4a4 0x444e0003c01e0000 0x11138000f0078000

def z58 : W := mkw 0x7054e80f742af400 0x1c153a03dd0abd00 0x1e20780ffc007c02 0x07881e03ff001f00

def z59 : W := mkw 0x9080808ec3628120 0x64202023b0d8a048 0x0500000fc3c00000 0x01400003f0f00000

def z60 : W := mkw 0x98aff7eec37fdbf8 0x662bfdfbb0dff6fe 0xfdffffffc3ffffff 0xff7ffffff0ffffff

def z61 : W := mkw 0xa93f7775eeff7bdc 0xaa4fdddd7bbfdef7 0xffffffffffffffff 0xffffffffffffffff

def z62 : W := mkw 0x70ddea8f753bf4a0 0x5c377aa3dd4efd28 0xfefffb8ffc3ffce2 0xbfbffee3ff0fff38

def z63 : W := mkw 0x020011b009c0096d 0x0080046c0270025b 0x010007f003c003fd 0xc04001fc00f000ff

def z64 : W := mkw 0x787fff6f743ffed8 0x1e1fffdbdd0fffb6 0xfefffffffc3fffff 0xffbfffffff0fffff

def z65 : W := mkw 0xa93f6641e21f5290 0xaa4fd9907887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z66 : W := mkw 0xf0000004447ff714 0xbc000001111ffdc5 0x00e00000003fff1f 0x40380000000fffc7

def z67 : W := mkw 0x020099b819800000 0x0080266e06600000 0xbb11fffc3fc00000 0x2ec47fff0ff00000

def z68 : W := mkw 0x988b868ec37fdbf8 0x6622e1a3b0dff6fe 0xe5ff878fc3ffffff 0xf97fe1e3f0ffffff

def z69 : W := mkw 0xa15fec5ffeee6314 0xa857fb17ffbb98c5 0xfffffc7ffffe631d 0x7fffff1fffff98c7

def z70 : W := mkw 0x008b868a83150280 0x0022e1a2a0c540a0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z71 : W := mkw 0x7049a80e543bf400 0x1c126a03950efd00 0x28e1b800003ffc02 0x0a386e00000fff00

def z72 : W := mkw 0x108b868a831180a0 0x4422e1a2a0c46028 0xe51f878fc3c180e0 0xb947e1e3f0f06038

def z73 : W := mkw 0x07f29ffbbb800000 0x01fca7feeee00000 0x070007ffffc00000 0x01c001fffff00000

def z74 : W := mkw 0xa316ddfdffee6314 0xa8c5b77f7ffb98c5 0xfffffffffffe631d 0x7fffffffffff98c7

def z75 : W := mkw 0x9000808c417783a0 0x64002023105de0e8 0xa1d1878c03ff83e1 0xa87461e300ffe0f8

def z76 : W := mkw 0x98afe6cec37fd3b0 0x662bf9b3b0dff4ec 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z77 : W := mkw 0x000d712000195848 0x00035c4800065612 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z78 : W := mkw 0x725df9bf7dfbfd6d 0x1c977e6fdf7eff5b 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0x2014c80d742ae400 0x080532035d0ab900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z80 : W := mkw 0x5040880a10008400 0x1410220284002100 0x0000000000000000 0x0000000000000000

def z81 : W := mkw 0x01164451aa8c4210 0x004591146aa31084 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z82 : W := mkw 0x2010000564222000 0x0804000159088800 0x0600000ffc000000 0x01800003ff000000

def z83 : W := mkw 0x005de80b30000000 0x00177a02cc000000 0xfe1ff80ffc000000 0x3f87fe03ff000000

def z84 : W := mkw 0x12899baa11118ce9 0x44a266ea8444633a 0x2801bb8000019ce2 0x8a006ee000006738

def z85 : W := mkw 0x87a217f08bc40314 0xa1e885fc22f100c5 0x010007f003c0031d 0x404001fc00f000c7

def z86 : W := mkw 0x96ebbfaed37783a0 0x65baefebb4dde0e8 0xeddfbf8fc3ff83e1 0xbb77efe3f0ffe0f8

def z87 : W := mkw 0xa8000004447f7bdc 0xaa000001111fdef7 0x00e00000003fffff 0xc0380000000fffff

def z88 : W := mkw 0xa7ffffffffe22104 0xa9fffffffff88841 0xff1fffffffc00000 0x3fc7fffffff00000

def z89 : W := mkw 0x07ffeedbbb800000 0x01fffbb6eee00000 0x470e000fffc00000 0x11c38003fff00000

def z90 : W := mkw 0x908b868ac31782a0 0x6422e1a2b0c5e0a8 0x644f8383c01f80e0 0x9913e0e0f007e038

def z91 : W := mkw 0xd0cbae8ed37797a0 0x7432eba3b4dde5e8 0xeddfbf8fc3ff9fe3 0xbb77efe3f0ffe7f8

def z92 : W := mkw 0x0a2f7f701c9d7edd 0x028bdfdc07275fb7 0xfafffff03c3fffff 0xfebffffc0f0fffff

def z93 : W := mkw 0x002f776000000000 0x000bddd800000000 0xf81ffff000000000 0x3e07fffc00000000

def z94 : W := mkw 0x97db8e9ffbf783a0 0x65f6e3a7fefde0e8 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z95 : W := mkw 0x06e9bbbe1de0ad6d 0x01ba6eef87782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z96 : W := mkw 0x000b060000150280 0x0002c180000540a0 0xe0df8780003f83e1 0xb837e1e0000fe0f8

def z97 : W := mkw 0x07fffffbbb950280 0x01fffffeeee540a0 0xffdfffffffff83e1 0xbff7ffffffffe0f8

def z98 : W := mkw 0xf0dfee0ff63ff680 0x7c37fb83fd8ffda0 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z99 : W := mkw 0x07a217f08b800000 0x01e885fc22e00000 0x010007f003c00000 0x004001fc00f00000

def z100 : W := mkw 0x16e9bbaa111180a0 0x45ba6eea84446028 0x2801bb80000180e0 0x8a006ee000006038

def z101 : W := mkw 0x00064440000c4210 0x0001911000031084 0xd0fe4470003e631d 0x743f911c000f98c7

def z102 : W := mkw 0x12899bbe1df1aded 0x44a266ef877c6b7b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z103 : W := mkw 0x020011300880084d 0x0080044c02200213 0x000000700000001c 0x4000001c00000007

def z104 : W := mkw 0xa0000004446eef7d 0xa8000001111bbbdf 0x00e00000003fffff 0xc0380000000fffff

def z105 : W := mkw 0x08293320001118c8 0x020a4cc800044632 0x2801bb8000019ce2 0x8a006ee000006738

def z106 : W := mkw 0x75ff6643e21b5000 0x1d7fd990f886d400 0x444e0003c01e0000 0x11138000f0078000

def z107 : W := mkw 0x0114405128800000 0x004510144a200000 0x120040703c000000 0x0480101c0f000000

def z108 : W := mkw 0x020099bc1de02104 0x0080266f07780841 0xbbb1fffc3fe0631d 0x6eec7fff0ff818c7

def z109 : W := mkw 0xa9367575eeee7b5c 0xaa4d9d5d7bbb9ed7 0xdffe7c7ffffe7f1f 0x77ff9f1fffff9fc7

def z110 : W := mkw 0x000d600000195000 0x0003580000065400 0xf8fff800003ffc02 0x3e3ffe00000fff00

def z111 : W := mkw 0x715de85f7cbbf414 0x9c577a17df2efd05 0xfefff87ffc3ffc1e 0x7fbffe1fff0fff07

def z112 : W := mkw 0x928b9fbedff7afed 0x64a2e7efb7fdebfb 0xffffffffffffffff 0xffffffffffffffff

def z113 : W := mkw 0xa19646d5efee63b4 0xe86591b57bfb98ed 0xd7fe47fffffe63fd 0xf5ff91ffffff98ff

def z114 : W := mkw 0x08001120001d5ad8 0x02000448000756b6 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z115 : W := mkw 0x5049a80e1431b400 0x14126a03850c6d00 0xbab1f80c3c21fc02 0x2eac7e030f087f00

def z116 : W := mkw 0xa7ffffffffee6314 0xa9fffffffffb98c5 0xfffffffffffe631d 0x7fffffffffff98c7

def z117 : W := mkw 0x0200889c1de0a525 0x0080222707782949 0xbbb1f80c3fe1fc02 0x2eec7e030ff87f00

def z118 : W := mkw 0x07d6ccdbbb800000 0x01f5b336eee00000 0xd71e447fffc00000 0x35c7911ffff00000

def z119 : W := mkw 0x082f776000085858 0x020bddd800021616 0xf83ffff000007c1e 0x7e0ffffc00001f07

def z120 : W := mkw 0xa1120455eee62314 0xa84481157bb988c5 0x0700047fffc0031d 0x41c0011ffff000c7

def z121 : W := mkw 0xa0144005646e6314 0xa8051001591b98c5 0xd6fe400ffc3e631d 0x75bf9003ff0f98c7

def z122 : W := mkw 0x020099b819c0096d 0x0080266e0670025b 0xbb11fffc3fc003fd 0xeec47fff0ff000ff

def z123 : W := mkw 0x800b0604c2770380 0x2002c181309dc0e0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z124 : W := mkw 0xf0dfee8ff77ff7a0 0x7c37fba3fddffde8 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z125 : W := mkw 0xf97fff7ffeffffdc 0xbe5fffdfffbffff7 0xffffffffffffffff 0xffffffffffffffff

def z126 : W := mkw 0x1089828a011180a0 0x442260a280446028 0x20018380000180e0 0x880060e000006038

def z127 : W := mkw 0x0024716000000000 0x00091c5800000000 0x1800787000000000 0x06001e1c00000000

def z128 : W := mkw 0x082f7760001118c8 0x020bddd800044632 0xf81ffff000019ce2 0xbe07fffc00006738

def z129 : W := mkw 0x0822176000040ad8 0x020885d8000102b6 0x000007f0000003fd 0xc00001fc000000ff

def z130 : W := mkw 0x013f7771aa800000 0x004fdddc6aa00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z131 : W := mkw 0x0000112000000848 0x0000044800000212 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z132 : W := mkw 0x082f6640001d5290 0x020bd990000754a4 0x404e0000001e0000 0x1013800000078000

def z133 : W := mkw 0x0a2ffffc1dfdfffd 0x028bffff077f7fff 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z134 : W := mkw 0x725df9af753bfc69 0x1c977e6bdd4eff1a 0xfefffb8ffc3ffce2 0xbfbffee3ff0fff38

def z135 : W := mkw 0x7050880f743bf400 0x1c142203dd0efd00 0x06e0000ffc3ffc02 0x01b80003ff0fff00

def z136 : W := mkw 0xf08b868ec77ff7a0 0x7c22e1a3b1dffde8 0xe5ff878fc3ffffe3 0xb97fe1e3f0fffff8

def z137 : W := mkw 0x020099ac1560ad6d 0x0080266b05582b5b 0x28a1bb800021ffff 0xca286ee000087fff

def z138 : W := mkw 0x000f6440001d5210 0x0003d91000075484 0xf8fffc70003fff1f 0x7e3fff1c000fffc7

def z139 : W := mkw 0x019fc6dbab800000 0x0067f1b6eae00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z140 : W := mkw 0x9080808ec37783a0 0x64202023b0dde0e8 0x05c0000fc3ff83e1 0x81700003f0ffe0f8

def z141 : W := mkw 0xa7d0889fffe22104 0xa9f42227fff88841 0x0700000fffc00000 0x01c00003fff00000

def z142 : W := mkw 0x08293320001d5ad8 0x020a4cc8000756b6 0x28e1bb80003fffff 0xca386ee0000fffff

def z143 : W := mkw 0x9089808ec3738120 0x64226023b0dce048 0xe5df800fc3ff8000 0x3977e003f0ffe000

def z144 : W := mkw 0x000011340ce0294c 0x0000044d03380a53 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z145 : W := mkw 0x908b0602c2170280 0x6422c180b085c0a0 0xe4df8783c03f83e1 0xb937e1e0f00fe0f8

def z146 : W := mkw 0x00064440000c4210 0x0001911000031084 0x404e0000001e0000 0x1013800000078000

def z147 : W := mkw 0xb08b868ec77fe3b4 0xec22e1a3b1dff8ed 0xe5ff878fc3ffe3fd 0xf97fe1e3f0fff8ff

def z148 : W := mkw 0x005de80b30195000 0x00177a02cc065400 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z149 : W := mkw 0x6054600120085000 0x1815180048021400 0x0000000000000000 0x0000000000000000

def z150 : W := mkw 0x010204508a800000 0x0040811422a00000 0x0100047003c00000 0x0040011c00f00000

def z151 : W := mkw 0x0000881c1ce0a504 0x0000220707382941 0xbbb1fc7c3fe1ff1f 0x6eec7f1f0ff87fc7

def z152 : W := mkw 0x57fffffbbb919400 0x15fffffeeee46500 0xff1fffffffc19c02 0x3fc7fffffff06700

def z153 : W := mkw 0x60546805742a7400 0x18151a015d0a9d00 0xdefe780ffc3e7c02 0x37bf9e03ff0f9f00

def z154 : W := mkw 0x293f77712c9d7adc 0x8a4fdddc4b275eb7 0xfafffff03c3fffff 0xfebffffc0f0fffff

def z155 : W := mkw 0x082f7760001d5290 0x020bddd8000754a4 0xf85ffff0001e0000 0x3e17fffc00078000

def z156 : W := mkw 0x0dff7763a21d5ad8 0x037fddd8e88756b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z157 : W := mkw 0x000d600000195000 0x0003580000065400 0x404e0000001e0000 0x1013800000078000

def z158 : W := mkw 0xa116cc5dfeeee714 0xa845b3177fbbb9c5 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z159 : W := mkw 0x0200192010000c49 0x0080064804000312 0x0800380000001c02 0x02000e0000000700

def z160 : W := mkw 0x07dde89bbb800000 0x01f77a26eee00000 0xff1ff80fffc00000 0x3fc7fe03fff00000

def z161 : W := mkw 0x0ffffffbbb885858 0x03fffffeeee21616 0xff3fffffffc07c1e 0x7fcffffffff01f07

def z162 : W := mkw 0x0004404000084010 0x0001101000021004 0x102040700000601c 0x4408101c00001807

def z163 : W := mkw 0x201d6005643b7000 0x08075801590edc00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z164 : W := mkw 0x077479713c802c4d 0x01dd1e5c4f200b13 0x1a2078703c007c1e 0x46881e1c0f001f07

def z165 : W := mkw 0x787fee4f743ff690 0x1e1ffb93dd0ffda4 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z166 : W := mkw 0xf150881ffee2a504 0xbc542207ffb8a941 0x0700000fffc00000 0x01c00003fff00000

def z167 : W := mkw 0x0a2ffff8199d5ad8 0x028bfffe066756b6 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z168 : W := mkw 0x01164441a2000000 0x0045911068800000 0x440e0003c0000000 0x11038000f0000000

def z169 : W := mkw 0x00065560000c4a58 0x0001955800031296 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z170 : W := mkw 0x0824716000085858 0x02091c5800021616 0x1820787000007c1e 0x46081e1c00001f07

def z171 : W := mkw 0x77ffffffffbbf400 0x1dffffffffeefd00 0xfffffffffffffc02 0x3fffffffffffff00

def z172 : W := mkw 0x88af77e0835d5bf8 0x622bddf820d756fe 0xf9fffff003ffffff 0xfe7ffffc00ffffff

def z173 : W := mkw 0x0000809c0de0a124 0x0000202703782849 0xb3b1c7fc3fe1e3fd 0xecec71ff0ff878ff

def z174 : W := mkw 0x020011a001000869 0x008004680040021a 0x00000380000000e0 0x800000e000000038

def z175 : W := mkw 0x707fff6f743bf400 0x1c1fffdbdd0efd00 0xfefffffffc3ffc02 0x3fbfffffff0fff00

def z176 : W := mkw 0x07fdfbfb39800000 0x01ff7efece600000 0x3a01fbf03c000000 0x0e807efc0f000000

def z177 : W := mkw 0x07fffffbbb800848 0x01fffffeeee00212 0xffbfffffffe1ffff 0xffeffffffff87fff

def z178 : W := mkw 0x1009880e5433a400 0x04026203950ce900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z179 : W := mkw 0x9089828ec37381a0 0x642260a3b0dce068 0x2501838fc3c180e0 0x894060e3f0f06038

def z180 : W := mkw 0x80820684c36603a0 0x602081a130d980e8 0xc5de078fc3fe03e1 0xb17781e3f0ff80f8

def z181 : W := mkw 0x000000140ce02104 0x0000000503380841 0x93b0447c3fe0631d 0x64ec111f0ff818c7

def z182 : W := mkw 0x000b060000150280 0x0002c180000540a0 0x404e0000001e0000 0x1013800000078000

def z183 : W := mkw 0x0820116000000858 0x0208045800000216 0x000000700000001c 0x4000001c00000007

def z184 : W := mkw 0x892f77708add5bdc 0xa24bdddc22b756f7 0xf9fffff003ffffff 0xfe7ffffc00ffffff

def z185 : W := mkw 0xa1164451ee8e6214 0xa84591147ba39885 0x566e4073fc1e601c 0x559b901cff079807

def z186 : W := mkw 0x80020404c2660300 0x20008101309980c0 0xc5de040fc3fe0301 0x31778103f0ff80c0

def z187 : W := mkw 0xa0020404c66e6314 0xa8008101319b98c5 0xc5fe040fc3fe631d 0x717f8103f0ff98c7

def z188 : W := mkw 0x0ffffffbbb9118c8 0x03fffffeeee44632 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z189 : W := mkw 0x17fffffffbb38000 0x05fffffffeece000 0xffdfffffffff8000 0x3ff7ffffffffe000

def z190 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0918780002183e1 0xa82461e0000860f8

def z191 : W := mkw 0x07fffffbbb808c69 0x01fffffeeee0231a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z192 : W := mkw 0x1000800e40228000 0x040020039008a000 0x0400000fc0000000 0x01000003f0000000

def z193 : W := mkw 0x892217708ac40bdc 0xa24885dc22b102f7 0x010007f003c003fd 0xc04001fc00f000ff

def z194 : W := mkw 0x07ffffffbfe0ad6d 0x01ffffffeff82b5b 0xffbfffffffe1ffff 0xffeffffffff87fff

def z195 : W := mkw 0x002f776000000848 0x000bddd800000212 0xf8bffff00021ffff 0xfe2ffffc00087fff

def z196 : W := mkw 0x87fffffbbbc403a0 0x61fffffeeef100e8 0xff1fffffffc003e1 0xbfc7fffffff000f8

def z197 : W := mkw 0x201440156cea6104 0x080510055b3a9841 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z198 : W := mkw 0x705de00f603bd000 0x1c177803d80ef400 0xe4df800fc03f8000 0x3937e003f00fe000

def z199 : W := mkw 0x0000001008800000 0x0000000402200000 0x9310447c3fc00000 0x24c4111f0ff00000

def z200 : W := mkw 0x000b172000150ac8 0x0002c5c8000542b2 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z201 : W := mkw 0x022ffffc1de0ad6d 0x008bffff07782b5b 0xfbbffffc3fe1ffff 0xfeefffff0ff87fff

def z202 : W := mkw 0x0fa217f08b840ad8 0x03e885fc22e102b6 0x010007f003c003fd 0xc04001fc00f000ff

def z203 : W := mkw 0x0000000000000848 0x0000000000000212 0x00a000000021ffff 0xc028000000087fff

def z204 : W := mkw 0x75ffee4ff63bf400 0x1d7ffb93fd8efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z205 : W := mkw 0x082fff6c143dfed8 0x020bffdb050f7fb6 0xfafffffc3c3fffff 0xfebfffff0f0fffff

def z206 : W := mkw 0x0a2fffe8111ddef9 0x028bfffa044777be 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z207 : W := mkw 0x9ffffffffbffdbf8 0x67fffffffefff6fe 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0x0800000000085858 0x0200000000021616 0x0020000000007c1e 0x4008000000001f07

def z209 : W := mkw 0x98000004407fdbf8 0x66000001101ff6fe 0x00e00000003fffff 0xc0380000000fffff

def z210 : W := mkw 0xa000000444622104 0xa800000111188841 0x0000000000000000 0x0000000000000000

def z211 : W := mkw 0x0000808801000000 0x0000202200400000 0xa111878c03c00000 0x284461e300f00000

def z212 : W := mkw 0xa1164445e66e6314 0xa8459111799b98c5 0x44ee0003c03e631d 0x513b8000f00f98c7

def z213 : W := mkw 0x0829220000111080 0x020a488000044420 0x0000000000000000 0x0000000000000000

def z214 : W := mkw 0x900000044477afed 0x64000001111debfb 0x00e00000003fffff 0xc0380000000fffff

def z215 : W := mkw 0x020099b819c08d6d 0x0080266e0670235b 0x2901bff003c19fff 0xca406ffc00f067ff

def z216 : W := mkw 0x000000040420a400 0x0000000101082900 0x00a000000021fc02 0x0028000000087f00

def z217 : W := mkw 0x0ffffffbbb9d5290 0x03fffffeeee754a4 0xff5fffffffde0000 0x3fd7fffffff78000

def z218 : W := mkw 0x787f7763601f5ad8 0x1e1fddd8d807d6b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z219 : W := mkw 0x07fffffbbf802c4d 0x01fffffeefe00b13 0xff3fffffffc07c1e 0x7fcffffffff01f07

def z220 : W := mkw 0x0ee9bbaa111118c8 0x03ba6eea84444632 0x2801bb8000019ce2 0x8a006ee000006738

def z221 : W := mkw 0x95ff6643e2170280 0x657fd990f885c0a0 0x444e0003c01e0000 0x11138000f0078000

def z222 : W := mkw 0x6050080134002400 0x181402004d000900 0x020000003c000000 0x008000000f000000

def z223 : W := mkw 0x81020454cae60314 0xa040811532b980c5 0xc5de047fc3fe031d 0x7177811ff0ff80c7

def z224 : W := mkw 0x88a217e083440bf8 0x622885f820d102fe 0x010007f003c003fd 0xc04001fc00f000ff

def z225 : W := mkw 0x07db8e9bbb800000 0x01f6e3a6eee00000 0xe71f878fffc00000 0x39c7e1e3fff00000

def z226 : W := mkw 0xf15f6457eeff7314 0xbc57d915fbbfdcc5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z227 : W := mkw 0x908b0602c2170280 0x6422c180b085c0a0 0x444e0003c01e0000 0x11138000f0078000

def z228 : W := mkw 0xf15f6443e21f5210 0xbc57d910f887d484 0x444e0003c01e0000 0x11138000f0078000

def z229 : W := mkw 0xa7d6ccdfffee6314 0xa9f5b337fffb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z230 : W := mkw 0x920099bc5df7afed 0x6480266f177debfb 0xbbf1fffc3fffffff 0xeefc7fff0fffffff

def z231 : W := mkw 0x00dfee8bb3000000 0x0037fba2ecc00000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z232 : W := mkw 0xf1dfeedffffff7b4 0xfc77fbb7fffffded 0xffffffffffffffff 0xffffffffffffffff

def z233 : W := mkw 0xa1100015eee22104 0xa84400057bb88841 0x97b0447fffe0631d 0x65ec111ffff818c7

def z234 : W := mkw 0x0a24f9fc1de8fd7d 0x02893e7f077a3f5f 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z235 : W := mkw 0x0200889819800000 0x0080222606600000 0x0300000c3fc00000 0x00c000030ff00000

def z236 : W := mkw 0x0029332000000000 0x000a4cc800000000 0x2801bb8000000000 0x0a006ee000000000

def z237 : W := mkw 0xb19fc6dfefffe3b4 0xec67f1b7fbfff8ed 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z238 : W := mkw 0x07767d71ba800000 0x01dd9f5c6ea00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z239 : W := mkw 0x1009808e41738120 0x04026023905ce048 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z240 : W := mkw 0x70dfee8ff73bf400 0x1c37fba3fdcefd00 0xffffff8ffffffc02 0x3fffffe3ffffff00

def z241 : W := mkw 0x205de80f742a6000 0x08177a03dd0a9800 0xfefff80ffc3e6000 0x3fbffe03ff0f9800

def z242 : W := mkw 0x06ebbfaa93000000 0x01baefeaa4c00000 0xed1fbf8fc3c00000 0x3b47efe3f0f00000

def z243 : W := mkw 0x98af7762c21f5ad8 0x662bddd8b087d6b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z244 : W := mkw 0x0004600000085000 0x0001180000021400 0x1820780000007c02 0x06081e0000001f00

def z245 : W := mkw 0xa9365775eeee6bdc 0xaa4d95dd7bbb9af7 0xd7fe47fffffe63fd 0xf5ff91ffffff98ff

def z246 : W := mkw 0x98abb7aec3779be8 0x662aedebb0dde6fa 0xeddfbf8fc3ff9fe3 0xbb77efe3f0ffe7f8

def z247 : W := mkw 0x07ebbffa9b800000 0x01faeffea6e00000 0x2901bff003c00000 0x0a406ffc00f00000

def z248 : W := mkw 0x705d6003601b5000 0x1c175800d806d400 0xfcfff803c03ffc02 0x3f3ffe00f00fff00

def z249 : W := mkw 0x9280889edfe2a525 0x64a02227b7f8a949 0x0700000fffc00000 0x01c00003fff00000

def z250 : W := mkw 0x08000000001d5290 0x02000000000754a4 0x00400000001e0000 0x0010000000078000

def z251 : W := mkw 0x7059880f7433a400 0x1c166203dd0ce900 0xe6df800ffc3f8000 0x39b7e003ff0fe000

def z252 : W := mkw 0x705de80b701b5000 0x1c177a02dc06d400 0xfe5ff80ffc1e0000 0x3f97fe03ff078000

def z253 : W := mkw 0xa1100015eeee6314 0xa84400057bbb98c5 0x07e0000ffffe631d 0x41f80003ffff98c7

def z254 : W := mkw 0x0dff6643a21d5290 0x037fd990e88754a4 0x444e0003c01e0000 0x11138000f0078000

def z255 : W := mkw 0x06e9bbaa11000000 0x01ba6eea84400000 0x2801bb8000000000 0x0a006ee000000000

def z256 : W := mkw 0x0f7f7f71389d5ad8 0x03dfdfdc4e2756b6 0xfafffff03c3fffff 0xfebffffc0f0fffff

def z257 : W := mkw 0xa1164451aecc6314 0xa84591146bb318c5 0x132044703fc0631d 0x44c8111c0ff018c7

def z258 : W := mkw 0x0002040082000000 0x0000810020800000 0xc51e040fc3c00000 0x31478103f0f00000

def z259 : W := mkw 0xf0dde88ff77bf520 0x7c377a23fddefd48 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z260 : W := mkw 0x07ff77f3ab800000 0x01ffddfceae00000 0x450e07f3c3c00000 0x114381fcf0f00000

def z261 : W := mkw 0x020099b819800848 0x0080266e06600212 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z262 : W := mkw 0xa11f6455eeff7314 0xa847d9157bbfdcc5 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z263 : W := mkw 0x0000000404602104 0x0000000101180841 0x00a000000020631d 0x40280000000818c7

def z264 : W := mkw 0x10000000001180a0 0x4400000000046028 0x00000000000180e0 0x8000000000006038

def z265 : W := mkw 0x6054e80d3428f400 0x18153a034d0a3d00 0xbab1f80c3c21fc02 0x2eac7e030f087f00

def z266 : W := mkw 0x08247160001d5ad8 0x02091c58000756b6 0x18e07870003fffff 0xc6381e1c000fffff

def z267 : W := mkw 0x08201320000008c8 0x020804c800000232 0x00000380000000e0 0x800000e000000038

def z268 : W := mkw 0x98ab97eec3778bf8 0x662ae5fbb0dde2fe 0xe5df87ffc3ff83fd 0xf977e1fff0ffe0ff

def z269 : W := mkw 0x082f7760001d5ad8 0x020bddd8000756b6 0x586e7870001e7c1e 0x561b9e1c00079f07

def z270 : W := mkw 0x97ab97fecbf783a0 0x65eae5ffb2fde0e8 0xe5df87ffc3ff83e1 0xb977e1fff0ffe0f8

def z271 : W := mkw 0x715fec5ffebbf400 0x1c57fb17ffaefd00 0xfffffc7ffffffc02 0x3fffff1fffffff00

def z272 : W := mkw 0x0200889c1de0a525 0x0080222707782949 0x93b0447c3fe0631d 0x64ec111f0ff818c7

def z273 : W := mkw 0xf0000004447ff7a0 0x7c000001111ffde8 0x00e00000003fffe3 0x80380000000ffff8

def z274 : W := mkw 0xa1164441e20e4210 0xa845911078839084 0xd4fe4473c03e631d 0x753f911cf00f98c7

def z275 : W := mkw 0xb19fc6cfe37fc3b0 0xec67f1b3f8dff0ec 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z276 : W := mkw 0x6874796134087c58 0x1a1d1e584d021f16 0x1a2078703c007c1e 0x46881e1c0f001f07

def z277 : W := mkw 0x95ffe6cfe37783a0 0x657ff9b3f8dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z278 : W := mkw 0x8002848cc3668320 0x2000a12330d9a0c8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z279 : W := mkw 0xa0164405e66e6300 0x28059101799b98c0 0xd7fe440ffffe6301 0x35ff9103ffff98c0

def z280 : W := mkw 0x020099ac11608d69 0x0080266b0458235a 0xa991bf8c03e19fe3 0xaa646fe300f867f8

def z281 : W := mkw 0x0000112000000000 0x0000044800000000 0xb811fff000000000 0x2e047ffc00000000

def z282 : W := mkw 0x785de80f743ffed8 0x1e177a03dd0fffb6 0xfefff80ffc3fffff 0xffbffe03ff0fffff

def z283 : W := mkw 0x108b868a011582a0 0x4422e1a2804560a8 0xe0df8780003f83e1 0xb837e1e0000fe0f8

def z284 : W := mkw 0x07b657f1ab800000 0x01ed95fc6ae00000 0xd71e47ffffc00000 0x35c791fffff00000

def z285 : W := mkw 0x0000880810000000 0x0000220204000000 0xba11f80c3c000000 0x2e847e030f000000

def z286 : W := mkw 0x705df92f743bfc48 0x1c177e4bdd0eff12 0xfefffffffc3fffff 0xffbfffffff0fffff

def z287 : W := mkw 0x80000000004403a0 0x60000000001100e8 0x00000000000003e1 0x80000000000000f8

def z288 : W := mkw 0xa0000000400e4210 0xa800000010039084 0x00400000001e0000 0x0010000000078000

def z289 : W := mkw 0x07ffffffbfa0a400 0x01ffffffefe82900 0xffbfffffffe1fc02 0x3feffffffff87f00

def z290 : W := mkw 0xa1164455eee22104 0xa84591157bb88841 0xd71e447fffc00000 0x35c7911ffff00000

def z291 : W := mkw 0x8000000440660300 0x20000001101980c0 0x00c00000003e0301 0x00300000000f80c0

def z292 : W := mkw 0x211000112c802004 0x884400044b200801 0x020000003c000000 0x008000000f000000

def z293 : W := mkw 0xb0000004447fe3b4 0xec000001111ff8ed 0x00e00000003fe3fd 0xc0380000000ff8ff

def z294 : W := mkw 0x0a2479701c887c5d 0x02891e5c07221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z295 : W := mkw 0x1089020200110080 0x4422408080044020 0x0000000000000000 0x0000000000000000

def z296 : W := mkw 0x1009800a00118000 0x0402600280046000 0x2001800000018000 0x0800600000006000

def z297 : W := mkw 0x0000000004002c4d 0x0000000001000b13 0x0020000000007c1e 0x4008000000001f07

def z298 : W := mkw 0x000d600000000000 0x0003580000000000 0xf81ff80000000000 0x3e07fe0000000000

def z299 : W := mkw 0x7050880f7422a400 0x1c142203dd08a900 0x0600000ffc000000 0x01800003ff000000

def z300 : W := mkw 0x020099bc1de0ad6d 0x0080266f07782b5b 0x2b01bb8c3fc19ce2 0x8ac06ee30ff06738

def z301 : W := mkw 0x7fffffffffbffed8 0x1fffffffffefffb6 0xffffffffffffffff 0xffffffffffffffff

def z302 : W := mkw 0xa116c4ddefeee334 0xa845b1377bfbb8cd 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z303 : W := mkw 0x2014400124086000 0x0805100049021800 0x122040003c006000 0x048810000f001800

def z304 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0x474e000fffde0000 0x11d38003fff78000

def z305 : W := mkw 0x0750081138800000 0x01d402044e200000 0x020000003c000000 0x008000000f000000

def z306 : W := mkw 0x87a217f08bc403a0 0x61e885fc22f100e8 0x010007f003c003e1 0x804001fc00f000f8

def z307 : W := mkw 0x08221760001d5ad8 0x020885d8000756b6 0x00e007f0003fffff 0xc03801fc000fffff

def z308 : W := mkw 0x020011b009c0096d 0x0080046c0270025b 0xb9b1fff003e1ffff 0xee6c7ffc00f87fff

def z309 : W := mkw 0xf15fec4ff63ff610 0xbc57fb13fd8ffd84 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z310 : W := mkw 0xafffffffffff7bdc 0xabffffffffffdef7 0xffffffffffffffff 0xffffffffffffffff

def z311 : W := mkw 0x07f4f9fbbb800000 0x01fd3e7eeee00000 0x1f00787fffc00000 0x07c01e1ffff00000

def z312 : W := mkw 0xa1100001e2020000 0xa844000078808000 0x04000003c0000000 0x01000000f0000000

def z313 : W := mkw 0xf0dfe68fe37fd3a0 0x7c37f9a3f8dff4e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z314 : W := mkw 0x80020414cee62304 0x2000810533b988c1 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z315 : W := mkw 0x120999be5df3ad6d 0x0482666f977ceb5b 0xffffffffffffffff 0xffffffffffffffff

def z316 : W := mkw 0x0000001008c00104 0x0000000402300041 0x0100047003c0031d 0x4040011c00f000c7

def z317 : W := mkw 0x0824716000085858 0x02091c5800021616 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z318 : W := mkw 0x20164445642e6210 0x08059111590b9884 0xd6fe447ffc3e631d 0x75bf911fff0f98c7

def z319 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z320 : W := mkw 0x002f776000195000 0x000bddd800065400 0xf8fffff0003ffc02 0x3e3ffffc000fff00

def z321 : W := mkw 0x0fffffffbffdfffd 0x03ffffffefff7fff 0xffffffffffffffff 0xffffffffffffffff

def z322 : W := mkw 0x025df9bb39800000 0x00977e6ece600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z323 : W := mkw 0x90820684c37783a0 0x642081a130dde0e8 0x01c0078003ff83e1 0x807001e000ffe0f8

def z324 : W := mkw 0x0faf77f08b9d5ad8 0x03ebddfc22e756b6 0xf9fffff003ffffff 0xfe7ffffc00ffffff

def z325 : W := mkw 0x605de80b34087400 0x18177a02cd021d00 0xfe3ff80ffc007c02 0x3f8ffe03ff001f00

def z326 : W := mkw 0xf156cc5ffeeee714 0xbc55b317ffbbb9c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z327 : W := mkw 0x020019b01dc02d6d 0x0080066c07700b5b 0x1b207ff03fc07fff 0xc6c81ffc0ff01fff

def z328 : W := mkw 0xb09fc68fe77fe3a0 0x6c27f1a3f9dff8e8 0xf7ffc78fffffe3e1 0xbdfff1e3fffff8f8

def z329 : W := mkw 0xa310889dffe2a525 0xa8c422277ff8a949 0x0700000fffc00000 0x01c00003fff00000

def z330 : W := mkw 0x0014400120000000 0x0005100048000000 0xd61e400ffc000000 0x35879003ff000000

def z331 : W := mkw 0x08293320001118c8 0x020a4cc800044632 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z332 : W := mkw 0x0000000000195000 0x0000000000065400 0x00e00000003ffc02 0x00380000000fff00

def z333 : W := mkw 0x020019301c802c4d 0x0080064c07200b13 0xbab1fff03c21ffff 0xeeac7ffc0f087fff

def z334 : W := mkw 0xa31099bdffe2ad6d 0xa8c4266f7ff8ab5b 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z335 : W := mkw 0x301dc00f643be000 0x0c077003d90ef800 0xf6ffc00ffc3fe000 0x3dbff003ff0ff800

def z336 : W := mkw 0x18aff7ea011ddaf8 0x462bfdfa804776be 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z337 : W := mkw 0x0082068083000000 0x002081a020c00000 0x0100078003c00000 0x004001e000f00000

def z338 : W := mkw 0x7054c80f742ae400 0x1c153203dd0ab900 0xd6fe400ffc3e6000 0x35bf9003ff0f9800

def z339 : W := mkw 0x67fffffbbf887400 0x19fffffeefe21d00 0xff3fffffffc07c02 0x3fcffffffff01f00

def z340 : W := mkw 0x08265760000c4ad8 0x020995d8000312b6 0xd0fe47f0003e63fd 0xf43f91fc000f98ff

def z341 : W := mkw 0x0000808c01608120 0x0000202300582048 0xa191878c03e183e1 0xa86461e300f860f8

def z342 : W := mkw 0x002f7760000c4210 0x000bddd800031084 0xf8fffff0003e631d 0x7e3ffffc000f98c7

def z343 : W := mkw 0x808b868ec3660300 0x2022e1a3b0d980c0 0xe5df878fc3fe0301 0x3977e1e3f0ff80c0

def z344 : W := mkw 0x07d099bbbb800000 0x01f4266eeee00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z345 : W := mkw 0x0022176000000000 0x000885d800000000 0x000007f000000000 0x000001fc00000000

def z346 : W := mkw 0x9089828e417783a0 0x642260a3905de0e8 0x20c18380003f83e1 0x883060e0000fe0f8

def z347 : W := mkw 0x293471712c88785c 0x8a4d1c5c4b221e17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z348 : W := mkw 0x06c0888a11000000 0x01b0222284400000 0x0000000000000000 0x0000000000000000

def z349 : W := mkw 0x0054680130000000 0x00151a004c000000 0x1a0078003c000000 0x06801e000f000000

def z350 : W := mkw 0x0660392010000000 0x01980e4804000000 0x0800380000000000 0x02000e0000000000

def z351 : W := mkw 0x908b0606c2770380 0x6422c181b09dc0e0 0xc5de040fc3fe0301 0x31778103f0ff80c0

def z352 : W := mkw 0x00000000000c4210 0x0000000000031084 0x00e00000003e631d 0x40380000000f98c7

def z353 : W := mkw 0x020099b81d802c4d 0x0080266e07600b13 0xbb31fffc3fc07c1e 0x6ecc7fff0ff01f07

def z354 : W := mkw 0x77ffffffffa2a400 0x1dffffffffe8a900 0xff1fffffffc00000 0x3fc7fffffff00000

def z355 : W := mkw 0x0200889c1de0a525 0x0080222707782949 0x0300000c3fc00000 0x00c000030ff00000

def z356 : W := mkw 0x700d6004443bf400 0x1c035801110efd00 0xf8fff800003ffc02 0x3e3ffe00000fff00

def z357 : W := mkw 0x0774797138800000 0x01dd1e5c4e200000 0x1a0078703c000000 0x06801e1c0f000000

def z358 : W := mkw 0x020099b819808c69 0x0080266e0660231a 0xbb11fffc3fc19ce2 0xaec47fff0ff06738

def z359 : W := mkw 0x07ffffffbfe0a525 0x01ffffffeff82949 0xff1fffffffc00000 0x3fc7fffffff00000

def z360 : W := mkw 0x07fffffbbb995000 0x01fffffeeee65400 0xfffffffffffffc02 0x3fffffffffffff00

def z361 : W := mkw 0x908b8e8ed777a7a0 0x6422e3a3b5dde9e8 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z362 : W := mkw 0x002f664000000000 0x000bd99000000000 0x400e000000000000 0x1003800000000000

def z363 : W := mkw 0x0a2f77f009dd5bfd 0x028bddfc027756ff 0xf9fffff003ffffff 0xfe7ffffc00ffffff

def z364 : W := mkw 0x082f776000040ad8 0x020bddd8000102b6 0xf81ffff0000003fd 0xfe07fffc000000ff

def z365 : W := mkw 0x0002044000040210 0x0000811000010084 0x000004700000031d 0x4000011c000000c7

def z366 : W := mkw 0x07f67ff1bb800000 0x01fd9ffc6ee00000 0x1b007ff03fc00000 0x06c01ffc0ff00000

def z367 : W := mkw 0x2314d9fd3de8ed7d 0x88c5367f4f7a3b5f 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z368 : W := mkw 0x0000808801008020 0x0000202200402008 0x20018380000180e0 0x880060e000006038

def z369 : W := mkw 0x093f7771aa9d5ad8 0x024fdddc6aa756b6 0xffffffffffffffff 0xffffffffffffffff

def z370 : W := mkw 0x00aff7ea83000000 0x002bfdfaa0c00000 0xfd1fffffc3c00000 0x3f47fffff0f00000

def z371 : W := mkw 0x05ffee4bb2000000 0x017ffb92ec800000 0xfe1ff80ffc000000 0x3f87fe03ff000000

def z372 : W := mkw 0x06fdfbab31000000 0x01bf7eeacc400000 0xfe1ffb8ffc000000 0x3f87fee3ff000000

def z373 : W := mkw 0x0080808a83000000 0x00202022a0c00000 0x0500000fc3c00000 0x01400003f0f00000

def z374 : W := mkw 0xa11f4655eeff6394 0xa847d1957bbfd8e5 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z375 : W := mkw 0x1089828e413380a0 0x442260a3904ce028 0xe4df838fc03f80e0 0xb937e0e3f00fe038

def z376 : W := mkw 0xa82f7764447f7bdc 0xaa0bddd9111fdef7 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z377 : W := mkw 0x80000004c2620100 0x2000000130988040 0x0500000fc3c00000 0x01400003f0f00000

def z378 : W := mkw 0x0000008001400120 0x0000002000500048 0x0100078003c003e1 0x804001e000f000f8

def z379 : W := mkw 0x56e9bbaa11119400 0x15ba6eea84446500 0x2801bb8000019c02 0x0a006ee000006700

def z380 : W := mkw 0xf05de80f747ff7a0 0x7c177a03dd1ffde8 0xfefff80ffc3fffe3 0xbfbffe03ff0ffff8

def z381 : W := mkw 0x70000004447bfd6d 0x1c000001111eff5b 0x00e00000003fffff 0xc0380000000fffff

def z382 : W := mkw 0x828217b08bc40bed 0x60a085ec22f102fb 0x010007f003c003fd 0xc04001fc00f000ff

def z383 : W := mkw 0x705de80f7422a400 0x1c177a03dd08a900 0xfe1ff80ffc000000 0x3f87fe03ff000000

def z384 : W := mkw 0x082f7764047dfffd 0x020bddd9011f7fff 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z385 : W := mkw 0x0000000400600100 0x0000000100180040 0x8190040c03e00301 0x2064010300f800c0

def z386 : W := mkw 0x21164455eeaa6000 0x084591157baa9800 0xd7fe447ffffe6000 0x35ff911fffff9800

def z387 : W := mkw 0x705de80b3419f400 0x1c177a02cd067d00 0x3a21f8003c01fc02 0x0e887e000f007f00

def z388 : W := mkw 0xb39fdfffffffeffd 0xece7f7fffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z389 : W := mkw 0x0720117008800000 0x01c8045c02200000 0x0000007000000000 0x0000001c00000000

def z390 : W := mkw 0x000000140ce0ad6d 0x0000000503382b5b 0x93b0447c3fe1ffff 0xe4ec111f0ff87fff

def z391 : W := mkw 0x0009000000110000 0x0002400000044000 0xe0df8000003f8000 0x3837e000000fe000

def z392 : W := mkw 0x78000004443ffed8 0x1e000001110fffb6 0x00e00000003fffff 0xc0380000000fffff

def z393 : W := mkw 0x077f7f7138800000 0x01dfdfdc4e200000 0xfa1ffff03c000000 0x3e87fffc0f000000

def z394 : W := mkw 0x90800002c2020000 0x64200000b0808000 0x04000003c0000000 0x01000000f0000000

def z395 : W := mkw 0x77fffffbfb9b5000 0x1dfffffefee6d400 0xff5fffffffde0000 0x3fd7fffffff78000

def z396 : W := mkw 0xa0064444446e6314 0xa8019111111b98c5 0xd0fe4470003e631d 0x743f911c000f98c7

def z397 : W := mkw 0x0206ddfc1decef7d 0x0081b77f077b3bdf 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z398 : W := mkw 0xa1144015eeea6104 0xa84510057bba9841 0xd7fe400ffffe6000 0x35ff9003ffff9800

def z399 : W := mkw 0x07ffffffbfe02104 0x01ffffffeff80841 0xffbfffffffe0631d 0x7feffffffff818c7

def z400 : W := mkw 0x808b0680835503a0 0x6022c1a020d540e8 0xe1df878003ff83e1 0xb877e1e000ffe0f8

def z401 : W := mkw 0x9080808ec3628120 0x64202023b0d8a048 0xa591878fc3e183e1 0xa96461e3f0f860f8

def z402 : W := mkw 0x0006444000000000 0x0001911000000000 0xd01e447000000000 0x3407911c00000000

def z403 : W := mkw 0x0f74797138885858 0x03dd1e5c4e221616 0x1a2078703c007c1e 0x46881e1c0f001f07

def z404 : W := mkw 0x908fe68ec37fd3a0 0x6423f9a3b0dff4e8 0xfdffff8fc3ffffe3 0xbf7fffe3f0fffff8

def z405 : W := mkw 0x000000140ce02104 0x0000000503380841 0x0300000c3fc00000 0x00c000030ff00000

def z406 : W := mkw 0xa1165575eeee6b5c 0xa845955d7bbb9ad7 0xffffffffffffffff 0xffffffffffffffff

def z407 : W := mkw 0x0774f9f939800000 0x01dd3e7e4e600000 0xbb11fffc3fc00000 0x2ec47fff0ff00000

def z408 : W := mkw 0x9000000440628120 0x640000011018a048 0x0000000000000000 0x0000000000000000

def z409 : W := mkw 0x0000992c1420ac48 0x0000264b05082b12 0xbab1fffc3c21ffff 0xeeac7fff0f087fff

def z410 : W := mkw 0x020011b009800000 0x0080046c02600000 0x010007f003c00000 0x004001fc00f00000

def z411 : W := mkw 0x81164455eae60300 0x204591157ab980c0 0xd7de447ffffe0301 0x35f7911fffff80c0

def z412 : W := mkw 0x0316ddfdbfe0ad6d 0x00c5b77f6ff82b5b 0xffbfffffffe1ffff 0xffeffffffff87fff

def z413 : W := mkw 0x020091bc09e0896d 0x0080246f0278225b 0xa19187fc03e183fd 0xe86461ff00f860ff

def z414 : W := mkw 0x4040280010001400 0x10100a0004000500 0x0800380000001c02 0x02000e0000000700

def z415 : W := mkw 0xa13f7775eeee6314 0xa84fdddd7bbb98c5 0xfffffffffffe631d 0x7fffffffffff98c7

def z416 : W := mkw 0x720099bc5dfbfd6d 0x1c80266f177eff5b 0xbbf1fffc3fffffff 0xeefc7fff0fffffff

def z417 : W := mkw 0xe1566c55feee7714 0xb8559b157fbb9dc5 0xdffe7c7ffffe7f1f 0x77ff9f1fffff9fc7

def z418 : W := mkw 0x8002040082440300 0x20008100209100c0 0x0100040003c00301 0x0040010000f000c0

def z419 : W := mkw 0x928b8e9edff7a7a5 0x64a2e3a7b7fde9e9 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z420 : W := mkw 0x1000000440338000 0x04000001100ce000 0x00c00000003f8000 0x00300000000fe000

def z421 : W := mkw 0x50c9aa8a111194a0 0x54326aa284446528 0x2801bb8000019ce2 0x8a006ee000006738

def z422 : W := mkw 0x9aaffffedffffffd 0x66abffffb7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z423 : W := mkw 0xf2dfffbfffffffed 0x7cb7ffeffffffffb 0xffffffffffffffff 0xffffffffffffffff

def z424 : W := mkw 0x0800000000040ad8 0x02000000000102b6 0x00000000000003fd 0xc0000000000000ff

def z425 : W := mkw 0x928099bedfe2ad6d 0x64a0266fb7f8ab5b 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z426 : W := mkw 0x020099bc1de0ad6d 0x0080266f07782b5b 0x030007fc3fc003fd 0xc0c001ff0ff000ff

def z427 : W := mkw 0x908fc6cec37fc3b0 0x6423f1b3b0dff0ec 0xf5ffc7ffc3ffe3fd 0xfd7ff1fff0fff8ff

def z428 : W := mkw 0x005de80f3420a400 0x00177a03cd082900 0xfebff80ffc21fc02 0x3faffe03ff087f00

def z429 : W := mkw 0x76fdfbaf753bf400 0x1dbf7eebdd4efd00 0xfefffb8ffc3ffc02 0x3fbffee3ff0fff00

def z430 : W := mkw 0x07fffffbbb8c4210 0x01fffffeeee31084 0xfffffffffffe631d 0x7fffffffffff98c7

def z431 : W := mkw 0x27ffffffffaa6000 0x09ffffffffea9800 0xfffffffffffe6000 0x3fffffffffff9800

def z432 : W := mkw 0x82029dbcdfe6af6d 0x2080a76f37f9abdb 0xffffffffffffffff 0xffffffffffffffff

def z433 : W := mkw 0x80064444c26e4310 0x20019111309b90c4 0xd5fe447fc3fe631d 0x757f911ff0ff98c7

def z434 : W := mkw 0x06e9bbaa11008c69 0x01ba6eea8440231a 0x2801bb8000019ce2 0x8a006ee000006738

def z435 : W := mkw 0x082ff7ec017ddbf8 0x020bfdfb005f76fe 0xf9fffffc03ffffff 0xfe7fffff00ffffff

def z436 : W := mkw 0x87fffffffbe60300 0x21fffffffef980c0 0xffdffffffffe0301 0x3ff7ffffffff80c0

def z437 : W := mkw 0x211440552ce86114 0x884510154b3a1845 0x93b0447c3fe0631d 0x64ec111f0ff818c7

def z438 : W := mkw 0x0a29bbbc1df1bded 0x028a6eef077c6f7b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z439 : W := mkw 0x2214d9bd7deaed6d 0x0885366f5f7abb5b 0xffffffffffffffff 0xffffffffffffffff

def z440 : W := mkw 0x17fffffbbb9180a0 0x45fffffeeee46028 0xff1fffffffc180e0 0xbfc7fffffff06038

def z441 : W := mkw 0x082b372000151ac8 0x020acdc8000546b2 0xe8dfbf80003f9fe3 0xba37efe0000fe7f8

def z442 : W := mkw 0x5049a80e50339400 0x14126a03940ce500 0xecdfb80fc03f9c02 0x3b37ee03f00fe700

def z443 : W := mkw 0x725de89f7dfbf525 0x1c977a27df7efd49 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z444 : W := mkw 0x1080808a01008020 0x4420202280402008 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0x082d716000195858 0x020b5c5800065616 0xf8fff870003ffc1e 0x7e3ffe1c000fff07

def z446 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8b1f8000021fc02 0x2e2c7e0000087f00

def z447 : W := mkw 0x705d6803741b7400 0x1c175a00dd06dd00 0x5e6e7803fc1e7c02 0x179b9e00ff079f00

def z448 : W := mkw 0x908b869ecff7a3a4 0x6422e1a7b3fde8e9 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z449 : W := mkw 0x20000004442a6000 0x08000001110a9800 0x00e00000003e6000 0x00380000000f9800

def z450 : W := mkw 0xb9bff7ffeffffbfc 0xee6ffdfffbfffeff 0xffffffffffffffff 0xffffffffffffffff

def z451 : W := mkw 0x07d099bfbfe0ad6d 0x01f4266feff82b5b 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z452 : W := mkw 0x07ab97fa8b800000 0x01eae5fea2e00000 0xe51f87ffc3c00000 0x3947e1fff0f00000

def z453 : W := mkw 0x05d00003a2000000 0x01740000e8800000 0x04000003c0000000 0x01000000f0000000

def z454 : W := mkw 0x928b97becbf78bed 0x64a2e5efb2fde2fb 0xe5df87ffc3ff83fd 0xf977e1fff0ffe0ff

def z455 : W := mkw 0xf7fffffffffff7a0 0x7dfffffffffffde8 0xffffffffffffffe3 0xbffffffffffffff8

def z456 : W := mkw 0x0000880c1460ad6d 0x0000220305182b5b 0xbab1f80c3c21ffff 0xeeac7e030f087fff

def z457 : W := mkw 0x0200009009c00125 0x0080002402700049 0x0100000003c00000 0x0040000000f00000

def z458 : W := mkw 0x677479713c887400 0x19dd1e5c4f221d00 0x1a2078703c007c02 0x06881e1c0f001f00

def z459 : W := mkw 0x231459713c886c5d 0x88c5165c4f221b17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z460 : W := mkw 0xf0d0888ff762a520 0x7c342223fdd8a948 0x0700000fffc00000 0x01c00003fff00000

def z461 : W := mkw 0x0000112000000848 0x0000044800000212 0x1820787000007c1e 0x46081e1c00001f07

def z462 : W := mkw 0x000b868c017583a0 0x0002e1a3005d60e8 0xe1df878c03ff83e1 0xb877e1e300ffe0f8

def z463 : W := mkw 0xa316ccddffeee735 0xa8c5b3377ffbb9cd 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z464 : W := mkw 0x108b868ec3338000 0x0422e1a3b0cce000 0xe5df878fc3ff8000 0x3977e1e3f0ffe000

def z465 : W := mkw 0x020099a811008c69 0x0080266a0440231a 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z466 : W := mkw 0xf1164455eefff714 0xbc4591157bbffdc5 0xd7fe447fffffff1f 0x75ff911fffffffc7

def z467 : W := mkw 0xa7ffffffffeeef7d 0xa9fffffffffbbbdf 0xffffffffffffffff 0xffffffffffffffff

def z468 : W := mkw 0xab3ffffdfffffffd 0xaacfffff7fffffff 0xffffffffffffffff 0xffffffffffffffff

def z469 : W := mkw 0xb7ffffffffffe3b4 0xedfffffffffff8ed 0xffffffffffffe3fd 0xfffffffffffff8ff

def z470 : W := mkw 0x1009000240130000 0x040240009004c000 0x444e0003c01e0000 0x11138000f0078000

def z471 : W := mkw 0x0200193018800000 0x0080064c06200000 0x1a0078703c000000 0x06801e1c0f000000

def z472 : W := mkw 0x7250889f7de2a525 0x1c942227df78a949 0x0700000fffc00000 0x01c00003fff00000

def z473 : W := mkw 0x000b060000000000 0x0002c18000000000 0xe01f878000000000 0x3807e1e000000000

def z474 : W := mkw 0x908b868ec777afed 0x6422e1a3b1ddebfb 0xe5ff878fc3ffffff 0xf97fe1e3f0ffffff

def z475 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0x454e000fc3de0000 0x11538003f0f78000

def z476 : W := mkw 0x82829fbc9fe4afed 0x60a0a7ef27f92bfb 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z477 : W := mkw 0x928b9fbedbf783a0 0x64a2e7efb6fde0e8 0xffdfffffffff83e1 0xbff7ffffffffe0f8

def z478 : W := mkw 0x020008101c802405 0x0080020407200901 0x020000003c000000 0x008000000f000000

def z479 : W := mkw 0x80020400c2060200 0x2000810030818080 0x444e0003c01e0000 0x11138000f0078000

def z480 : W := mkw 0xb190809fefe2a124 0xec642027fbf8a849 0x0700000fffc00000 0x01c00003fff00000

def z481 : W := mkw 0x020099a811000000 0x0080266a04400000 0x2801bb8000000000 0x0a006ee000000000

def z482 : W := mkw 0x818206d08bc403b4 0xe06081b422f100ed 0x010007f003c003fd 0xc04001fc00f000ff

def z483 : W := mkw 0x90dfee8ff37783a0 0x6437fba3fcdde0e8 0xffdfff8fffff83e1 0xbff7ffe3ffffe0f8

def z484 : W := mkw 0x020099b81d80ac6d 0x0080266e07602b1b 0x3a21fbf03c01fcfe 0xce887efc0f007f3f

def z485 : W := mkw 0x5869bb2a10119cc8 0x161a6eca84046732 0x2801bb8000019ce2 0x8a006ee000006738

def z486 : W := mkw 0x705de80b701bd400 0x1c177a02dc06f500 0x6c4fb803c01f9c02 0x1b13ee00f007e700

def z487 : W := mkw 0x000644540cec6314 0x00019115033b18c5 0xd3fe447c3ffe631d 0x74ff911f0fff98c7

def z488 : W := mkw 0x5000000000119400 0x1400000000046500 0x0000000000019c02 0x0000000000006700

def z489 : W := mkw 0x810644508acc4314 0xa041911422b310c5 0xd1fe447003fe631d 0x747f911c00ff98c7

def z490 : W := mkw 0x830215f08bc40b7d 0xa0c0857c22f102df 0x010007f003c003fd 0xc04001fc00f000ff

def z491 : W := mkw 0x70546805743bf400 0x1c151a015d0efd00 0x1ae078003c3ffc02 0x06b81e000f0fff00

def z492 : W := mkw 0x90020404c27783a0 0x64008101309de0e8 0xc5de040fc3ff83e1 0xb1778103f0ffe0f8

def z493 : W := mkw 0x082b376000151ad8 0x020acdd8000546b6 0x2801bff000019fff 0xca006ffc000067ff

def z494 : W := mkw 0xb19f4657eeff6394 0xec67d195fbbfd8e5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z495 : W := mkw 0x0009800a00000000 0x0002600280000000 0xe41f800fc0000000 0x3907e003f0000000

def z496 : W := mkw 0x0009020000110080 0x0002408000044020 0x20018380000180e0 0x880060e000006038

def z497 : W := mkw 0xb19f4643e21f4290 0xec67d190f887d0a4 0x444e0003c01e0000 0x11138000f0078000

def z498 : W := mkw 0x020019341ce02d4d 0x0080064d07380b53 0x9bb07c7c3fe07f1f 0x66ec1f1f0ff81fc7

def z499 : W := mkw 0x082f7760001d5ad8 0x020bddd8000756b6 0x684fbb80001f9ce2 0x9a13eee00007e738

def z500 : W := mkw 0x082d7320001958c8 0x020b5cc800065632 0xf8fffb80003ffce2 0xbe3ffee0000fff38

def z501 : W := mkw 0x01164455aee02104 0x004591156bb80841 0xd7be447fffe0631d 0x75ef911ffff818c7

def z502 : W := mkw 0x0a29bba811119ce9 0x028a6eea0444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z503 : W := mkw 0x5249b9aa11119c69 0x14926e6a8444671a 0x2801bb8000019ce2 0x8a006ee000006738

def z504 : W := mkw 0x2114404120084010 0x8845101048021004 0x0000000000000000 0x0000000000000000

def z505 : W := mkw 0x928b9faed3778fe9 0x64a2e7ebb4dde3fa 0xeddfbf8fc3ff9fe3 0xbb77efe3f0ffe7f8

def z506 : W := mkw 0x277479713c886014 0x89dd1e5c4f221805 0x1a2078703c00601c 0x46881e1c0f001807

def z507 : W := mkw 0x97fffffffbe28120 0x65fffffffef8a048 0xff1fffffffc00000 0x3fc7fffffff00000

def z508 : W := mkw 0x283f7765643f7ad8 0x0a0fddd9590fdeb6 0xfefffffffc3fffff 0xffbfffffff0fffff

def z509 : W := mkw 0x705d6007643bf400 0x1c175801d90efd00 0x44ee0003c03ffc02 0x113b8000f00fff00

def z510 : W := mkw 0x21164451ae886014 0x884591146ba21805 0xd73e447fffc0601c 0x75cf911ffff01807

def z511 : W := mkw 0x020011b40de0296d 0x0080046d03780a5b 0x93b047fc3fe063fd 0xe4ec11ff0ff818ff

def z512 : W := mkw 0x0822064000040290 0x02088190000100a4 0x0000000000000000 0x0000000000000000

def z513 : W := mkw 0x908b0682c35703a0 0x6422c1a0b0d5c0e8 0x454e0783c3de03e1 0x915381e0f0f780f8

def z514 : W := mkw 0x9009800e407783a0 0x64026003901de0e8 0xe4df800fc03f83e1 0xb937e003f00fe0f8

def z515 : W := mkw 0x100de00e403bd000 0x04037803900ef400 0xfcfff80fc03ffc02 0x3f3ffe03f00fff00

def z516 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0x464e000ffc1e0000 0x11938003ff078000

def z517 : W := mkw 0x0574604120000000 0x015d181048000000 0x0000000000000000 0x0000000000000000

def z518 : W := mkw 0x082f6640001d5290 0x020bd990000754a4 0xe0df8780003f83e1 0xb837e1e0000fe0f8

def z519 : W := mkw 0x0049a80a10000000 0x00126a0284000000 0x2801b80000000000 0x0a006e0000000000

def z520 : W := mkw 0x0000880810008400 0x0000220204002100 0x2801b80000019c02 0x0a006e0000006700

def z521 : W := mkw 0x06efffea11000000 0x01bbfffa84400000 0xf81ffff000000000 0x3e07fffc00000000

def z522 : W := mkw 0x082f77740cfd7bdc 0x020bdddd033f5ef7 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z523 : W := mkw 0x080b0600001d5ad8 0x0202c180000756b6 0xe0ff8780003fffff 0xf83fe1e0000fffff

def z524 : W := mkw 0x787dfb2f743bfcc8 0x1e1f7ecbdd0eff32 0xfefffb8ffc3ffce2 0xbfbffee3ff0fff38

def z525 : W := mkw 0x0a2217f009c40bfd 0x028885fc027102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z526 : W := mkw 0x05ff7763a2000000 0x017fddd8e8800000 0xfc1ffff3c0000000 0x3f07fffcf0000000

def z527 : W := mkw 0x8082060082040280 0x60208180208100a0 0x0000000000000000 0x0000000000000000

def z528 : W := mkw 0x07f9bbbbbb800000 0x01fe6eeeeee00000 0x2f01bb8fffc00000 0x0bc06ee3fff00000

def z529 : W := mkw 0x70144005643bf400 0x1c051001590efd00 0xd6fe400ffc3ffc02 0x35bf9003ff0fff00

def z530 : W := mkw 0x100b860e40378280 0x0402e183900de0a0 0xe4df878fc03f83e1 0xb937e1e3f00fe0f8

def z531 : W := mkw 0xa1164451ea8e4210 0xa84591147aa39084 0xd75e447fffde0000 0x35d7911ffff78000

def z532 : W := mkw 0x000de80c1439f400 0x00037a03050e7d00 0xfafff80c3c3ffc02 0x3ebffe030f0fff00

def z533 : W := mkw 0x605d680134197400 0x18175a004d065d00 0xfafff8003c3ffc02 0x3ebffe000f0fff00

def z534 : W := mkw 0x0000800c00208000 0x0000200300082000 0xa091800c00218000 0x2824600300086000

def z535 : W := mkw 0x908b0606c27783a0 0x6422c181b09de0e8 0x44ce0003c03f83e1 0x91338000f00fe0f8

def z536 : W := mkw 0x908b97aec3778be8 0x6422e5ebb0dde2fa 0xfdffffffc3ffffff 0xff7ffffff0ffffff

def z537 : W := mkw 0x8082868c836483a0 0x6020a1a320d920e8 0xa191878c03e183e1 0xa86461e300f860f8

def z538 : W := mkw 0x97fffffbfb970280 0x65fffffefee5c0a0 0xff5fffffffde0000 0x3fd7fffffff78000

def z539 : W := mkw 0x007fff6b30000000 0x001fffdacc000000 0xfe1ffffffc000000 0x3f87ffffff000000

def z540 : W := mkw 0x020099ac1520ac69 0x0080266b05482b1a 0xbab1fb8c3c21fce2 0xaeac7ee30f087f38

def z541 : W := mkw 0x07a29ff89b800000 0x01e8a7fe26e00000 0xbb11fffc3fc00000 0x2ec47fff0ff00000

def z542 : W := mkw 0x90aff7eec37783a0 0x642bfdfbb0dde0e8 0xfddfffffc3ff83e1 0xbf77fffff0ffe0f8

def z543 : W := mkw 0x0774f9fd3de0ad6d 0x01dd3e7f4f782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z544 : W := mkw 0x020b9fbc1df5afed 0x0082e7ef077d6bfb 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z545 : W := mkw 0x787df96f743bfc58 0x1e1f7e5bdd0eff16 0xfefff87ffc3ffc1e 0x7fbffe1fff0fff07

def z546 : W := mkw 0x918b86decbf783b4 0xe462e1b7b2fde0ed 0xe5df87ffc3ff83fd 0xf977e1fff0ffe0ff

def z547 : W := mkw 0x0000880c1420a400 0x0000220305082900 0x0200000c3c000000 0x008000030f000000

def z548 : W := mkw 0xa1164445e26e4310 0xa8459111789b90c4 0xc5de040fc3fe0301 0x31778103f0ff80c0

def z549 : W := mkw 0x0a0099bc1dfdfffd 0x0280266f077f7fff 0xbbf1fffc3fffffff 0xeefc7fff0fffffff

def z550 : W := mkw 0x0002040000040200 0x0000810000010080 0xc0de0400003e0301 0x30378100000f80c0

def z551 : W := mkw 0x000091ac01608968 0x0000246b0058225a 0xb9b1fffc03e1ffff 0xee6c7fff00f87fff

def z552 : W := mkw 0x705de81f7cfbf504 0x1c177a07df3efd41 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z553 : W := mkw 0x0004400000084000 0x0001100000021000 0xd0fe4000003e6000 0x343f9000000f9800

def z554 : W := mkw 0x27fffffbbf886014 0x89fffffeefe21805 0xff3fffffffc0601c 0x7fcffffffff01807

def z555 : W := mkw 0xa3165d75feee6f5d 0xa8c5975d7fbb9bd7 0xdffe7c7ffffe7f1f 0x77ff9f1fffff9fc7

def z556 : W := mkw 0x0000808c0560ad6d 0x0000202301582b5b 0xa1b1878c03e1ffff 0xe86c61e300f87fff

def z557 : W := mkw 0x0000000000000000 0x0000000000000000 0x90b044700020631d 0x642c111c000818c7

def z558 : W := mkw 0x028b9fba9b800000 0x00a2e7eea6e00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z559 : W := mkw 0x020099bc19e08120 0x0080266f06782048 0xbb91fffc3fe183e1 0xaee47fff0ff860f8

def z560 : W := mkw 0x97fffffffff7afed 0x65fffffffffdebfb 0xffffffffffffffff 0xffffffffffffffff

def z561 : W := mkw 0x5249b9be1df1bd6d 0x14926e6f877c6f5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z562 : W := mkw 0x0200889c1de0a525 0x0080222707782949 0xa391878c3fe183e1 0xa8e461e30ff860f8

def z563 : W := mkw 0x082d7360001958d8 0x020b5cd800065636 0x3821fbf00001fcfe 0xce087efc00007f3f

def z564 : W := mkw 0x020011b40de0ad6d 0x0080046d03782b5b 0x01a007f003e1ffff 0xc06801fc00f87fff

def z565 : W := mkw 0xa1120415eee62304 0xa84481057bb988c1 0xc7de040ffffe0301 0x31f78103ffff80c0

def z566 : W := mkw 0x0089828a01000000 0x002260a280400000 0x2001838000000000 0x080060e000000000

def z567 : W := mkw 0x002f776000150280 0x000bddd8000540a0 0xf8dffff0003f83e1 0xbe37fffc000fe0f8

def z568 : W := mkw 0x0200889c1de0ad6d 0x0080222707782b5b 0x03a0000c3fe1ffff 0xc0e800030ff87fff

def z569 : W := mkw 0xa9164455eeff7bdc 0xaa4591157bbfdef7 0xd7fe447fffffffff 0xf5ff911fffffffff

def z570 : W := mkw 0x000000100c802004 0x0000000403200801 0x122040703c00601c 0x4488101c0f001807

def z571 : W := mkw 0x705fee0f743ff680 0x1c17fb83dd0ffda0 0xfeffff8ffc3fffe3 0xbfbfffe3ff0ffff8

def z572 : W := mkw 0x182ff76e403fdad8 0x060bfddb900ff6b6 0xfcffffffc03fffff 0xff3ffffff00fffff

def z573 : W := mkw 0x0000112000000848 0x0000044800000212 0x2801bb8000019ce2 0x8a006ee000006738

def z574 : W := mkw 0x20144001600a4000 0x0805100058029000 0x444e0003c01e0000 0x11138000f0078000

def z575 : W := mkw 0xf05fec0ff67ff700 0x3c17fb03fd9ffdc0 0xfffffc0fffffff03 0x3fffff03ffffffc0

def z576 : W := mkw 0xa5ff6657eeee6314 0xa97fd995fbbb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z577 : W := mkw 0xa93f6655eeff7394 0xaa4fd9957bbfdce5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z578 : W := mkw 0xf35ffdffffffff7d 0xbcd7ff7fffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z579 : W := mkw 0x05ffe6cba3000000 0x017ff9b2e8c00000 0xe51f878fc3c00000 0x3947e1e3f0f00000

def z580 : W := mkw 0xa5ff6643e20e4210 0xa97fd990f8839084 0x444e0003c01e0000 0x11138000f0078000

def z581 : W := mkw 0xb19b869feff7a3a4 0xec66e1a7fbfde8e9 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z582 : W := mkw 0x7050000360020000 0x1c140000d8008000 0x04000003c0000000 0x01000000f0000000

def z583 : W := mkw 0xa93f7761e21f5ad8 0xaa4fddd87887d6b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z584 : W := mkw 0x00800280010000a0 0x402000a000400028 0x00000380000000e0 0x800000e000000038

def z585 : W := mkw 0x908b868ac3170280 0x6422e1a2b0c5c0a0 0xe55f878fc3de0000 0x3957e1e3f0f78000

def z586 : W := mkw 0x900b0604407783a0 0x6402c181101de0e8 0xe0df8780003f83e1 0xb837e1e0000fe0f8

def z587 : W := mkw 0x77dde89fffbbf400 0x1df77a27ffeefd00 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z588 : W := mkw 0xf8ffffeff77ffff8 0x7e3ffffbfddffffe 0xffffffffffffffff 0xffffffffffffffff

def z589 : W := mkw 0x8080008083400120 0x6020002020d00048 0x0100000003c00000 0x0040000000f00000

def z590 : W := mkw 0x83029dfc9fe4af7d 0xa0c0a77f27f92bdf 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z591 : W := mkw 0x000f4640001d4290 0x0003d190000750a4 0xf0ffc7f0003fe3fd 0xfc3ff1fc000ff8ff

def z592 : W := mkw 0x705fec4f743ff610 0x1c17fb13dd0ffd84 0xfefffc7ffc3fff1f 0x7fbfff1fff0fffc7

def z593 : W := mkw 0x687f7f61341d7ed8 0x1a1fdfd84d075fb6 0xfafffff03c3fffff 0xfebffffc0f0fffff

def z594 : W := mkw 0x082f6640001d5ad8 0x020bd990000756b6 0x40ee0000003fffff 0xd03b8000000fffff

def z595 : W := mkw 0x078000908b800000 0x01e0002422e00000 0x0100000003c00000 0x0040000000f00000

def z596 : W := mkw 0x810000108ac00104 0xa040000422b00041 0x0100000003c00000 0x0040000000f00000

def z597 : W := mkw 0x0820312000001848 0x02080c4800000612 0x0800380000001c02 0x02000e0000000700

def z598 : W := mkw 0x504de80a1019d400 0x14137a0284067500 0xf8fff800003ffc02 0x3e3ffe00000fff00

def z599 : W := mkw 0x08000004047dfffd 0x02000001011f7fff 0x00e00000003fffff 0xc0380000000fffff

def z600 : W := mkw 0x0200888811008421 0x0080222204402108 0x0000000000000000 0x0000000000000000

def z601 : W := mkw 0x07ffffebb3000000 0x01fffffaecc00000 0x6c0fbb83c0000000 0x1b03eee0f0000000

def z602 : W := mkw 0x615468513c887414 0x98551a144f221d05 0x1a2078703c007c1e 0x46881e1c0f001f07

def z603 : W := mkw 0x0050880b30000000 0x00142202cc000000 0x0600000ffc000000 0x01800003ff000000

def z604 : W := mkw 0x0a229ffc1de4affd 0x0288a7ff07792bff 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z605 : W := mkw 0xb196c4dfefeee334 0xec65b137fbfbb8cd 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z606 : W := mkw 0x882f7764c27f5bd8 0x220bddd9309fd6f6 0xfdffffffc3ffffff 0xff7ffffff0ffffff

def z607 : W := mkw 0x008b060282000000 0x0022c180a0800000 0x440e0003c0000000 0x11038000f0000000

def z608 : W := mkw 0x000011240460ad6d 0x0000044901182b5b 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z609 : W := mkw 0x08064440001d5ad8 0x02019110000756b6 0xd0fe4470003fffff 0xf43f911c000fffff

def z610 : W := mkw 0xa1144055eeea6114 0xa84510157bba9845 0x1720407fffc0601c 0x45c8101ffff01807

def z611 : W := mkw 0x0822176000040ad8 0x020885d8000102b6 0xb8b1fff00021ffff 0xee2c7ffc00087fff

def z612 : W := mkw 0x705de88f757bf520 0x1c177a23dd5efd48 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z613 : W := mkw 0x919fc6dfebf783a0 0x6467f1b7fafde0e8 0xf7dfc7ffffff83e1 0xbdf7f1ffffffe0f8

def z614 : W := mkw 0x0000080014002400 0x0000020005000900 0x1a2078003c007c02 0x06881e000f001f00

def z615 : W := mkw 0x777df97f7cbbf400 0x1ddf7e5fdf2efd00 0xfefff87ffc3ffc02 0x3fbffe1fff0fff00

def z616 : W := mkw 0x18a9b3aa011198e8 0x462a6cea8044663a 0x2801bb8000019ce2 0x8a006ee000006738

def z617 : W := mkw 0x028b9fbe9fe0ad6d 0x00a2e7efa7f82b5b 0xffbfffffffe1ffff 0xffeffffffff87fff

def z618 : W := mkw 0x05ff6653aa800000 0x017fd994eaa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z619 : W := mkw 0x08267760000c5ad8 0x02099dd8000316b6 0x18207ff000007fff 0xc6081ffc00001fff

def z620 : W := mkw 0x900b840ec2778300 0x2402e103b09de0c0 0xe5df840fc3ff8301 0x3977e103f0ffe0c0

def z621 : W := mkw 0x0000000404202000 0x0000000101080800 0x92b0400c3c206000 0x24ac10030f081800

def z622 : W := mkw 0x020019341ce0ad6d 0x0080064d07382b5b 0x1aa078703c21ffff 0xc6a81e1c0f087fff

def z623 : W := mkw 0x07ffffffbbe08120 0x01ffffffeef82048 0xff9fffffffe183e1 0xbfe7fffffff860f8

def z624 : W := mkw 0xf15de81ffefbf504 0xbc577a07ffbefd41 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z625 : W := mkw 0x70000000401b5000 0x1c0000001006d400 0x00400000001e0000 0x0010000000078000

def z626 : W := mkw 0x020099bc1de0a525 0x0080266f07782949 0xbb11fffc3fc00000 0x2ec47fff0ff00000

def z627 : W := mkw 0xa7767d75feee6314 0xa9dd9f5d7fbb98c5 0xdffe7c7ffffe631d 0x77ff9f1fffff98c7

def z628 : W := mkw 0x211644512c8c6214 0x884591144b231885 0xd2fe44703c3e631d 0x74bf911c0f0f98c7

def z629 : W := mkw 0x06e9bbba19800000 0x01ba6eee86600000 0xbb11fffc3fc00000 0x2ec47fff0ff00000

def z630 : W := mkw 0x725df9bf7dbbf400 0x1c977e6fdf6efd00 0xfffffffffffffc02 0x3fffffffffffff00

def z631 : W := mkw 0x8102044082040210 0xa040811020810084 0x0000000000000000 0x0000000000000000

def z632 : W := mkw 0x080d6000001d5ad8 0x02035800000756b6 0xf8fff800003fffff 0xfe3ffe00000fffff

def z633 : W := mkw 0x020099bc1de0ad6d 0x0080266f07782b5b 0x1b20787c3fc07c1e 0x46c81e1f0ff01f07

def z634 : W := mkw 0x05a2064082000000 0x0168819020800000 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0xb11fc45feeffe314 0xac47f117fbbff8c5 0xf7ffc47fffffe31d 0x7dfff11ffffff8c7

def z636 : W := mkw 0x000f6600001d5280 0x0003d980000754a0 0xf8ffff80003fffe3 0xbe3fffe0000ffff8

def z637 : W := mkw 0x810204548ee42314 0xa040811523b908c5 0x93b0447c3fe0631d 0x64ec111f0ff818c7

def z638 : W := mkw 0x025df9bf3de0ad6d 0x00977e6fcf782b5b 0xffbfffffffe1ffff 0xffeffffffff87fff

def z639 : W := mkw 0x06a013a001000000 0x01a804e800400000 0x0000038000000000 0x000000e000000000

def z640 : W := mkw 0x81164451aac40314 0xa04591146ab100c5 0xd71e447fffc0031d 0x75c7911ffff000c7

def z641 : W := mkw 0x0eefffea111d5ad8 0x03bbfffa844756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z642 : W := mkw 0x0200993c1ca0ac4d 0x0080264f07282b13 0xbab1f87c3c21fc1e 0x6eac7e1f0f087f07

def z643 : W := mkw 0x782f7764443ffed8 0x1e0bddd9110fffb6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z644 : W := mkw 0x105de80f70338000 0x04177a03dc0ce000 0xfedff80ffc3f8000 0x3fb7fe03ff0fe000

def z645 : W := mkw 0x9082848ec3668320 0x6420a123b0d9a0c8 0xc5de040fc3fe0301 0x31778103f0ff80c0

def z646 : W := mkw 0x08267560000c5a58 0x02099d5800031696 0xd8fe7c70003e7f1f 0x763f9f1c000f9fc7

def z647 : W := mkw 0x7050880f7422a400 0x1c142203dd08a900 0xbeb1f80ffc21fc02 0x2fac7e03ff087f00

def z648 : W := mkw 0xa31655f5efee6b7d 0xa8c5957d7bfb9adf 0xd7fe47fffffe63fd 0xf5ff91ffffff98ff

def z649 : W := mkw 0x0002060000040280 0x00008180000100a0 0x00000780000003e1 0x800001e0000000f8

def z650 : W := mkw 0x586fff6a101dded8 0x161bffda840777b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z651 : W := mkw 0xf7fffffffffff714 0xbdfffffffffffdc5 0xffffffffffffff1f 0x7fffffffffffffc7

def z652 : W := mkw 0x982f7764407fdbf8 0x660bddd9101ff6fe 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z653 : W := mkw 0x082b176000150ad8 0x020ac5d8000542b6 0xe0df87f0003f83fd 0xf837e1fc000fe0ff

def z654 : W := mkw 0x07a217f08bc0096d 0x01e885fc22f0025b 0x010007f003c003fd 0xc04001fc00f000ff

def z655 : W := mkw 0x07af77f08b800000 0x01ebddfc22e00000 0xf91ffff003c00000 0x3e47fffc00f00000

def z656 : W := mkw 0x07a29ffc9fe0ad6d 0x01e8a7ff27f82b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z657 : W := mkw 0x6254f9bd3de8fd6d 0x18953e6f4f7a3f5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z658 : W := mkw 0x0000000400608120 0x0000000100182048 0x00800000002183e1 0x80200000000860f8

def z659 : W := mkw 0x07ff7f73ba800000 0x01ffdfdceea00000 0x5e0e7873fc000000 0x17839e1cff000000

def z660 : W := mkw 0x7059a80f7433b400 0x1c166a03dd0ced00 0x2e01b80ffc019c02 0x0b806e03ff006700

def z661 : W := mkw 0x87fffffbbbc40314 0xa1fffffeeef100c5 0xff1fffffffc0031d 0x7fc7fffffff000c7

def z662 : W := mkw 0xa00000144cee6314 0xa8000005133b98c5 0x93f0447c3ffe631d 0x64fc111f0fff98c7

def z663 : W := mkw 0x0824604000085010 0x0209181000021404 0x0000000000000000 0x0000000000000000

def z664 : W := mkw 0xa20099bc5deeef7d 0xa880266f177bbbdf 0xbbf1fffc3fffffff 0xeefc7fff0fffffff

def z665 : W := mkw 0x082f7760001d5ad8 0x020bddd8000756b6 0x404e07f0001e03fd 0xd01381fc000780ff

def z666 : W := mkw 0x087fff6b301d5ad8 0x021fffdacc0756b6 0xfefffffffc3fffff 0xffbfffffff0fffff

def z667 : W := mkw 0xa1164451eace4314 0xa84591147ab390c5 0x454e0473c3de031d 0x5153811cf0f780c7

def z668 : W := mkw 0x9082868ec36683a0 0x6420a1a3b0d9a0e8 0x0500078fc3c003e1 0x814001e3f0f000f8

def z669 : W := mkw 0x97d0889ffbe28120 0x65f42227fef8a048 0x0700000fffc00000 0x01c00003fff00000

def z670 : W := mkw 0x0000808c01608120 0x0000202300582048 0x0100000c03c00000 0x0040000300f00000

def z671 : W := mkw 0x908b868ec3628120 0x6422e1a3b0d8a048 0xe51f878fc3c00000 0x3947e1e3f0f00000

def z672 : W := mkw 0x0100005008800014 0x8040001402200005 0x000000700000001c 0x4000001c00000007

def z673 : W := mkw 0x008b868e83608120 0x0022e1a3a0d82048 0xe59f878fc3e183e1 0xb967e1e3f0f860f8

def z674 : W := mkw 0x0000112000000848 0x0000044800000212 0x000007f0000003fd 0xc00001fc000000ff

def z675 : W := mkw 0xa1164445e62e6210 0xa8459111798b9884 0xd6fe400ffc3e6000 0x35bf9003ff0f9800

def z676 : W := mkw 0x77d0889fffa2a400 0x1df42227ffe8a900 0x0700000fffc00000 0x01c00003fff00000

def z677 : W := mkw 0xa11440556cee6314 0xa84510155b3b98c5 0x12e040703c3e631d 0x44b8101c0f0f98c7

def z678 : W := mkw 0xf0df6603e21f5280 0x7c37d980f887d4a0 0x444e0003c01e0000 0x11138000f0078000

def z679 : W := mkw 0x0000000000008c69 0x000000000000231a 0x0000000000019ce2 0x8000000000006738

def z680 : W := mkw 0x7a7fffff7dfffffd 0x1e9fffffdf7fffff 0xffffffffffffffff 0xffffffffffffffff

def z681 : W := mkw 0x6000000004087400 0x1800000001021d00 0x0020000000007c02 0x0008000000001f00

def z682 : W := mkw 0x0000888c1560a520 0x0000222305582948 0xbbb1ff8c3fe1ffe3 0xaeec7fe30ff87ff8

def z683 : W := mkw 0x5049200200111000 0x1412480080044400 0x0000000000000000 0x0000000000000000

def z684 : W := mkw 0xa7fffffbfb8e4210 0xa9fffffefee39084 0xff5fffffffde0000 0x3fd7fffffff78000

def z685 : W := mkw 0x1089828e017181a0 0x442260a3805c6068 0xa191878c03e183e1 0xa86461e300f860f8

def z686 : W := mkw 0x705de80f747bfd6d 0x1c177a03dd1eff5b 0xfefff80ffc3fffff 0xffbffe03ff0fffff

def z687 : W := mkw 0x725df93f7cbbfc4d 0x1c977e4fdf2eff13 0xfefff87ffc3ffc1e 0x7fbffe1fff0fff07

def z688 : W := mkw 0x0009200000111000 0x0002480000044400 0x2801b80000019c02 0x0a006e0000006700

def z689 : W := mkw 0x908b868a835583a0 0x6422e1a2a0d560e8 0x2101878003c183e1 0x884061e000f060f8

def z690 : W := mkw 0x022ffff819800000 0x008bfffe06600000 0xfb1ffffc3fc00000 0x3ec7ffff0ff00000

def z691 : W := mkw 0x08000000001118c8 0x0200000000044632 0x0000000000019ce2 0x8000000000006738

def z692 : W := mkw 0xa19fc6dfefee6314 0xa867f1b7fbfb98c5 0xf7ffc7fffffe631d 0x7dfff1ffffff98c7

def z693 : W := mkw 0x020df9bc1df9fd6d 0x00837e6f077e7f5b 0xfbfffffc3fffffff 0xfeffffff0fffffff

def z694 : W := mkw 0x98af6642c21f5290 0x662bd990b087d4a4 0x444e0003c01e0000 0x11138000f0078000

def z695 : W := mkw 0x005d600320000000 0x00175800c8000000 0x440e0003c0000000 0x11038000f0000000

def z696 : W := mkw 0x7000880c543bf400 0x1c002203150efd00 0xbaf1f80c3c3ffc02 0x2ebc7e030f0fff00

def z697 : W := mkw 0x211440556caa6014 0x884510155b2a9805 0xd6fe407ffc3e601c 0x75bf901fff0f9807

def z698 : W := mkw 0xa1164455eeeeef7d 0xa84591157bbbbbdf 0xd7fe447fffffffff 0xf5ff911fffffffff

def z699 : W := mkw 0xb1164455eeffe3b4 0xec4591157bbff8ed 0xd7fe447fffffe3fd 0xf5ff911ffffff8ff

def z700 : W := mkw 0x077df97b38800000 0x01df7e5ece200000 0xfe1ff87ffc000000 0x3f87fe1fff000000

def z701 : W := mkw 0x77fffffffffbfd6d 0x1dfffffffffeff5b 0xffffffffffffffff 0xffffffffffffffff

def z702 : W := mkw 0x7009800e443bf400 0x1c026003910efd00 0xe4ff800fc03ffc02 0x393fe003f00fff00

def z703 : W := mkw 0xf0db8e8ff777a7a0 0x7c36e3a3fddde9e8 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z704 : W := mkw 0x725099bf7de2ad6d 0x1c94266fdf78ab5b 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z705 : W := mkw 0x07fffffbbbc0096d 0x01fffffeeef0025b 0xff1fffffffc003fd 0xffc7fffffff000ff

def z706 : W := mkw 0x082f6640001d5290 0x020bd990000754a4 0xf8fff800003ffc02 0x3e3ffe00000fff00

def z707 : W := mkw 0x21164455eeea6104 0x084591157bba9841 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z708 : W := mkw 0x015fec5bba9d5210 0x0057fb16eea75484 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z709 : W := mkw 0x000f6640001d5290 0x0003d990000754a4 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z710 : W := mkw 0x108b868a831582a0 0x4422e1a2a0c560a8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z711 : W := mkw 0x77a217f4cfbbf400 0x1de885fd33eefd00 0x01e007f003fffc02 0x007801fc00ffff00

def z712 : W := mkw 0x98ab86cec37783b0 0x662ae1b3b0dde0ec 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z713 : W := mkw 0xf350889fffe2a525 0xbcd42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z714 : W := mkw 0x70000004447bf504 0x1c000001111efd41 0x00e00000003fff1f 0x40380000000fffc7

def z715 : W := mkw 0x108b868ec33380a0 0x4422e1a3b0cce028 0xe5df878fc3ff80e0 0xb977e1e3f0ffe038

def z716 : W := mkw 0x0ffffffbbb9958c8 0x03fffffeeee65632 0xfffffffffffffce2 0xbfffffffffffff38

def z717 : W := mkw 0x231451712c88685d 0x88c5145c4b221a17 0x122040703c00601c 0x4488101c0f001807

def z718 : W := mkw 0xb08b868ec777a3a4 0xec22e1a3b1dde8e9 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z719 : W := mkw 0xa000000444662314 0xa8000001111988c5 0x000000000000031d 0x40000000000000c7

def z720 : W := mkw 0xa0000004446a6114 0xa8000001111a9845 0x002000000000601c 0x4008000000001807

def z721 : W := mkw 0xa1166455eeee7314 0xa84599157bbb9cc5 0xdffe7c7ffffe7f1f 0x77ff9f1fffff9fc7

def z722 : W := mkw 0x725d71b369db596d 0x1c975c6cda76d65b 0x454e07f3c3de03fd 0xd15381fcf0f780ff

def z723 : W := mkw 0x57fffffbbb919c69 0x15fffffeeee4671a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z724 : W := mkw 0x01164451aa884010 0x004591146aa21004 0xd73e447fffc0601c 0x75cf911ffff01807

def z725 : W := mkw 0x002f776000195848 0x000bddd800065612 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z726 : W := mkw 0x0ffffffbbb885010 0x03fffffeeee21404 0xff1fffffffc00000 0x3fc7fffffff00000

def z727 : W := mkw 0x07fffffbbb808400 0x01fffffeeee02100 0xff1fffffffc19c02 0x3fc7fffffff06700

def z728 : W := mkw 0x08ffffebb31d5ad8 0x023ffffaecc756b6 0xffffffffffffffff 0xffffffffffffffff

def z729 : W := mkw 0x908b868ac3170280 0x6422e1a2b0c5c0a0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z730 : W := mkw 0x80820680c34603a0 0x602081a030d180e8 0x454e0783c3de03e1 0x915381e0f0f780f8

def z731 : W := mkw 0x07f28edbbb800000 0x01fca3b6eee00000 0x0700000fffc00000 0x01c00003fff00000

def z732 : W := mkw 0x000204108a800000 0x0000810422a00000 0xd71e447fffc00000 0x35c7911ffff00000

def z733 : W := mkw 0x720099bc5de2ad6d 0x1c80266f1778ab5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z734 : W := mkw 0x082b176000150ad8 0x020ac5d8000542b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z735 : W := mkw 0x0316ddf9bb8c4a58 0x00c5b77e6ee31296 0xffffffffffffffff 0xffffffffffffffff

def z736 : W := mkw 0x005de80f3439f400 0x00177a03cd0e7d00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z737 : W := mkw 0x9dff6643e21f5290 0x677fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z738 : W := mkw 0x077ffd7bba800000 0x01dfff5eeea00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z739 : W := mkw 0x01dfeedbbb800000 0x0077fbb6eee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z740 : W := mkw 0x07fffffbbb8c4210 0x01fffffeeee31084 0xff5fffffffde0000 0x3fd7fffffff78000

def z741 : W := mkw 0x7249b9ae557bfd6d 0x1c926e6b955eff5b 0x28e1bb80003fffff 0xca386ee0000fffff

def z742 : W := mkw 0x07f099fbbb800000 0x01fc267eeee00000 0x0700007fffc00000 0x01c0001ffff00000

def z743 : W := mkw 0x0cef7762001d5ad8 0x033bddd8800756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z744 : W := mkw 0xa1164455eeeee735 0xa84591157bbbb9cd 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z745 : W := mkw 0x0ff29ffbbb840ad8 0x03fca7feeee102b6 0x070007ffffc003fd 0xc1c001fffff000ff

def z746 : W := mkw 0x97d0889fffe2a525 0x65f42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z747 : W := mkw 0x093f6651aa9d5290 0x024fd9946aa754a4 0xd75e447fffde0000 0x35d7911ffff78000

def z748 : W := mkw 0xf00000044462a504 0xbc0000011118a941 0x0000000000000000 0x0000000000000000

def z749 : W := mkw 0x011f4651aa800000 0x0047d1946aa00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z750 : W := mkw 0x982f7764447ffffd 0x660bddd9111fffff 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z751 : W := mkw 0x0934717128885858 0x024d1c5c4a221616 0x1a2078703c007c1e 0x46881e1c0f001f07

def z752 : W := mkw 0xa0000004446e6b7d 0xa8000001111b9adf 0x00e00000003e63fd 0xc0380000000f98ff

def z753 : W := mkw 0x07d0889bbb800000 0x01f42226eee00000 0xa711878fffc00000 0x29c461e3fff00000

def z754 : W := mkw 0x020099b81d802c4d 0x0080266e07600b13 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z755 : W := mkw 0x083f7761201d5ad8 0x020fddd8480756b6 0xfefffffffc3fffff 0xffbfffffff0fffff

def z756 : W := mkw 0x05ffe6dbab800000 0x017ff9b6eae00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z757 : W := mkw 0xa316dde9f30ece79 0xa8c5b77a7cc3b39e 0x6c4fbb83c01f9ce2 0x9b13eee0f007e738

def z758 : W := mkw 0x100de80e543bf400 0x04037a03950efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z759 : W := mkw 0x07fffffbbb8c4a58 0x01fffffeeee31296 0xffffffffffffffff 0xffffffffffffffff

def z760 : W := mkw 0x0ee9bbaa11119ce9 0x03ba6eea8444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z761 : W := mkw 0x908b868ec37783b4 0xe422e1a3b0dde0ed 0xe5df878fc3ff83fd 0xf977e1e3f0ffe0ff

def z762 : W := mkw 0xa00d6004447f7314 0xa8035801111fdcc5 0xf8fff800003fff1f 0x7e3ffe00000fffc7

def z763 : W := mkw 0x07d28e9bbb800000 0x01f4a3a6eee00000 0x0700078fffc00000 0x01c001e3fff00000

def z764 : W := mkw 0x025de89b39800000 0x00977a26ce600000 0xff1ff80fffc00000 0x3fc7fe03fff00000

def z765 : W := mkw 0x002f776000150ac8 0x000bddd8000542b2 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z766 : W := mkw 0x02affffa9b800000 0x00abfffea6e00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z767 : W := mkw 0x7200889c5de2a525 0x1c8022271778a949 0x0300000c3fc00000 0x00c000030ff00000

def z768 : W := mkw 0x093f7771aa9118c8 0x024fdddc6aa44632 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z769 : W := mkw 0x908b0682c35703a0 0x6422c1a0b0d5c0e8 0xe5df8783c3ff83e1 0xb977e1e0f0ffe0f8

def z770 : W := mkw 0x0316ccd9bb800000 0x00c5b3366ee00000 0xd71e447fffc00000 0x35c7911ffff00000

def z771 : W := mkw 0x0156cc5bba800000 0x0055b316eea00000 0xd71e447fffc00000 0x35c7911ffff00000

def z772 : W := mkw 0x5ffffffbbb9dded8 0x17fffffeeee777b6 0xffffffffffffffff 0xffffffffffffffff

def z773 : W := mkw 0x092217708a840ad8 0x024885dc22a102b6 0x010007f003c003fd 0xc04001fc00f000ff

def z774 : W := mkw 0xa0000004446e6314 0xa8000001111b98c5 0x00400000001e0000 0x0010000000078000

def z775 : W := mkw 0x908b0606c2770380 0x6422c181b09dc0e0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z776 : W := mkw 0xa9366455eeee7314 0xaa4d99157bbb9cc5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z777 : W := mkw 0x000b060082150280 0x0002c180208540a0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z778 : W := mkw 0xa9393335eef339cc 0xaa4e4ccd7bbcce73 0x2f01bb8fffc19ce2 0x8bc06ee3fff06738

def z779 : W := mkw 0xa1164451ea8e4210 0xa84591147aa39084 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z780 : W := mkw 0x00001120000c4a58 0x0000044800031296 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z781 : W := mkw 0x01144011aa800000 0x004510046aa00000 0xd71e400fffc00000 0x35c79003fff00000

def z782 : W := mkw 0xa6e9bbae556e6314 0xa9ba6eeb955b98c5 0x28e1bb80003e631d 0x4a386ee0000f98c7

def z783 : W := mkw 0x009fc68ba3000000 0x0027f1a2e8c00000 0xf71fc78fffc00000 0x3dc7f1e3fff00000

def z784 : W := mkw 0x70000004447bf520 0x1c000001111efd48 0x00e00000003fffe3 0x80380000000ffff8

def z785 : W := mkw 0x09bff7fbab9d5ad8 0x026ffdfeeae756b6 0xffffffffffffffff 0xffffffffffffffff

def z786 : W := mkw 0x0f7479713c887c5d 0x03dd1e5c4f221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z787 : W := mkw 0x908b868ec777a3a4 0x6422e1a3b1dde8e9 0xe5ff878fc3ffe3fd 0xf97fe1e3f0fff8ff

def z788 : W := mkw 0x05ffeecbb3000000 0x017ffbb2ecc00000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z789 : W := mkw 0xb390889fffe2a525 0xece42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z790 : W := mkw 0xa0000004446e6300 0x28000001111b98c0 0x00e00000003e6301 0x00380000000f98c0

def z791 : W := mkw 0x787dea0f743bf480 0x1e1f7a83dd0efd20 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z792 : W := mkw 0x07b6dff9bb800000 0x01edb7fe6ee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z793 : W := mkw 0x0190809bab800000 0x00642026eae00000 0x0700000fffc00000 0x01c00003fff00000

def z794 : W := mkw 0x700000044462ad6d 0x1c0000011118ab5b 0x00a000000021ffff 0xc028000000087fff

def z795 : W := mkw 0x008b8e8a93000000 0x0022e3a2a4c00000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z796 : W := mkw 0x81164455eaee4310 0x204591157abb90c4 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z797 : W := mkw 0x07fbbfbbbb800000 0x01feefeeeee00000 0xef1fbf8fffc00000 0x3bc7efe3fff00000

def z798 : W := mkw 0x505de80b3019d400 0x14177a02cc067500 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z799 : W := mkw 0x05ff6647a660ad6d 0x017fd991e9982b5b 0x44ae0003c021ffff 0xd12b8000f0087fff

def z800 : W := mkw 0x0014401128800000 0x000510044a200000 0xd71e447fffc00000 0x35c7911ffff00000

def z801 : W := mkw 0xf0000004447fff7d 0xbc000001111fffdf 0x00e00000003fffff 0xc0380000000fffff

def z802 : W := mkw 0x01164455aeec6314 0x004591156bbb18c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z803 : W := mkw 0x028b9fba9b950ac8 0x00a2e7eea6e542b2 0xffffffffffffffff 0xffffffffffffffff

def z804 : W := mkw 0x020099bc5de2ad6d 0x0080266f1778ab5b 0xffffffffffffffff 0xffffffffffffffff

def z805 : W := mkw 0x100000044473ad6d 0x04000001111ceb5b 0x00e00000003fffff 0xc0380000000fffff

def z806 : W := mkw 0x0ffffffbbb840290 0x03fffffeeee100a4 0xff1fffffffc00000 0x3fc7fffffff00000

def z807 : W := mkw 0x05d00013aa800000 0x01740004eaa00000 0x0700000fffc00000 0x01c00003fff00000

def z808 : W := mkw 0xf0000004446ee714 0xbc000001111bb9c5 0x00e00000003e631d 0x40380000000f98c7

def z809 : W := mkw 0x000000144ce22104 0x0000000513388841 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z810 : W := mkw 0x033ffff9bb800000 0x00cffffe6ee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z811 : W := mkw 0x9089808ec3738120 0x64226023b0dce048 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z812 : W := mkw 0x908b868ec777a7a0 0x6422e1a3b1dde9e8 0xe5ff878fc3ffffe3 0xb97fe1e3f0fffff8

def z813 : W := mkw 0x908b868ec777a3a0 0x6422e1a3b1dde8e8 0xf7ffc78fffffe3e1 0xbdfff1e3fffff8f8

def z814 : W := mkw 0x700000044462a525 0x1c0000011118a949 0x0000000000000000 0x0000000000000000

def z815 : W := mkw 0x00db8e8bb3000000 0x0036e3a2ecc00000 0xe71f878fffc00000 0x39c7e1e3fff00000

def z816 : W := mkw 0x0daf7760821d5ad8 0x036bddd8208756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z817 : W := mkw 0x07d6ccdbbb800000 0x01f5b336eee00000 0x470e000fffc00000 0x11c38003fff00000

def z818 : W := mkw 0x705de80b701b5000 0x1c177a02dc06d400 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z819 : W := mkw 0x705de80f743bf414 0x9c177a03dd0efd05 0xfefff80ffc3ffc1e 0x7fbffe03ff0fff07

def z820 : W := mkw 0x07564c51ba800000 0x01d593146ea00000 0xd71e447fffc00000 0x35c7911ffff00000

def z821 : W := mkw 0x319dc2db2d99e0b4 0xcc6770b6cb66782d 0x3221c3f03c01e0fc 0xcc8870fc0f00783f

def z822 : W := mkw 0x0316ddf9bb808c69 0x00c5b77e6ee0231a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z823 : W := mkw 0xe0d66e81b74c77a0 0x78359ba06dd31de8 0x1b207f803fc07fe3 0x86c81fe00ff01ff8

def z824 : W := mkw 0x635479713c887c5d 0x98d51e5c4f221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z825 : W := mkw 0xa7d0889fffe2a525 0xa9f42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z826 : W := mkw 0x57d0889bbb808400 0x15f42226eee02100 0x0700000fffc00000 0x01c00003fff00000

def z827 : W := mkw 0x0fffeedbbb9d5290 0x03fffbb6eee754a4 0x474e000fffde0000 0x11d38003fff78000

def z828 : W := mkw 0x21164455eeae6210 0x084591157bab9884 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z829 : W := mkw 0x96cb8e8ed37783a0 0x65b2e3a3b4dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z830 : W := mkw 0x908b868ac35783a0 0x6422e1a2b0d5e0e8 0x654f8783c3df83e1 0x9953e1e0f0f7e0f8

def z831 : W := mkw 0x09367571aa885858 0x024d9d5c6aa21616 0xdf3e7c7fffc07c1e 0x77cf9f1ffff01f07

def z832 : W := mkw 0x011f6451aa800000 0x0047d9146aa00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z833 : W := mkw 0x0ffffffbbb9d5290 0x03fffffeeee754a4 0xfffffffffffffc02 0x3fffffffffffff00

def z834 : W := mkw 0xa20099bc5de2ad6d 0xa880266f1778ab5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z835 : W := mkw 0x020099bc19e08968 0x0080266f0678225a 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z836 : W := mkw 0x705de80b701bd400 0x1c177a02dc06f500 0xfe5ff80ffc1f9c02 0x3f97fe03ff07e700

def z837 : W := mkw 0x079644d1ab800000 0x01e591346ae00000 0xd71e447fffc00000 0x35c7911ffff00000

def z838 : W := mkw 0xa00000044462ad6d 0xa80000011118ab5b 0x00a000000021ffff 0xc028000000087fff

def z839 : W := mkw 0x9774797578f783a0 0x65dd1e5d5e3de0e8 0x1ac078703c3f83e1 0x86b01e1c0f0fe0f8

def z840 : W := mkw 0x07fffffbbb840280 0x01fffffeeee100a0 0xff1fffffffc003e1 0xbfc7fffffff000f8

def z841 : W := mkw 0x0ffffffbbb995858 0x03fffffeeee65616 0xfffffffffffffc1e 0x7fffffffffffff07

def z842 : W := mkw 0x87fffffbbb840210 0xa1fffffeeee10084 0xff1fffffffc00000 0x3fc7fffffff00000

def z843 : W := mkw 0x0ffffffbbb9d5ad8 0x03fffffeeee756b6 0xff7fffffffde7c1e 0x7fdffffffff79f07

def z844 : W := mkw 0x0fd0889bbb9d5ad8 0x03f42226eee756b6 0x07e0000fffffffff 0xc1f80003ffffffff

def z845 : W := mkw 0xb0000004447f6394 0xec000001111fd8e5 0x00e00000003e631d 0x40380000000f98c7

def z846 : W := mkw 0x07fdfbbbbb800000 0x01ff7eeeeee00000 0xff1ffb8fffc00000 0x3fc7fee3fff00000

def z847 : W := mkw 0x105de80f703bd000 0x04177a03dc0ef400 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z848 : W := mkw 0x9082868ec36683a0 0x6420a1a3b0d9a0e8 0xc5de078fc3fe03e1 0xb17781e3f0ff80f8

def z849 : W := mkw 0x221459313c886c4d 0x0885164c4f221b13 0x1a2078703c007c1e 0x46881e1c0f001f07

def z850 : W := mkw 0xd08b868ec37797a0 0x7422e1a3b0dde5e8 0xe5df878fc3ff9fe3 0xb977e1e3f0ffe7f8

def z851 : W := mkw 0x07f6fdfbbb800000 0x01fdbf7eeee00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z852 : W := mkw 0x000011340ce0ad6d 0x0000044d03382b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z853 : W := mkw 0x001d600120195000 0x0007580048065400 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z854 : W := mkw 0x808b0684c37703a0 0x6022c1a130ddc0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z855 : W := mkw 0x07f4f9fbbb800000 0x01fd3e7eeee00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z856 : W := mkw 0xf0000004447ff7b4 0xfc000001111ffded 0x00e00000003fffff 0xc0380000000fffff

def z857 : W := mkw 0x277479713c886c5d 0x89dd1e5c4f221b17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z858 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0x6f0fbb8fffc00000 0x1bc3eee3fff00000

def z859 : W := mkw 0x077f7f71ba800000 0x01dfdfdc6ea00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z860 : W := mkw 0x07f6fffbbb800000 0x01fdbffeeee00000 0x1f007fffffc00000 0x07c01ffffff00000

def z861 : W := mkw 0xf05de80f747bf504 0xbc177a03dd1efd41 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z862 : W := mkw 0x07fffffbbb884000 0x01fffffeeee21000 0xfffffffffffe6000 0x3fffffffffff9800

def z863 : W := mkw 0x07f4e8dbbb800000 0x01fd3a36eee00000 0x0700000fffc00000 0x01c00003fff00000

def z864 : W := mkw 0x0316ddfdbfecef7d 0x00c5b77f6ffb3bdf 0xffffffffffffffff 0xffffffffffffffff

def z865 : W := mkw 0x928b1f32de972ecd 0x64a2c7ccb7a5cbb3 0x5e6e7873fc1e7c1e 0x579b9e1cff079f07

def z866 : W := mkw 0x17fffffbbb918ce9 0x45fffffeeee4633a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z867 : W := mkw 0x77d0889fffe2a525 0x1df42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z868 : W := mkw 0x20144005642a6000 0x08051001590a9800 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z869 : W := mkw 0x0116c4d9ab800000 0x0045b1366ae00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z870 : W := mkw 0x07f67ff1bb800000 0x01fd9ffc6ee00000 0xdf1e7fffffc00000 0x37c79ffffff00000

def z871 : W := mkw 0x56e9bbaa11119c69 0x15ba6eea8444671a 0x2801bb8000019ce2 0x8a006ee000006738

def z872 : W := mkw 0x81164455eee62304 0x204591157bb988c1 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z873 : W := mkw 0x820215b08bc40b6d 0x2080856c22f102db 0x010007f003c003fd 0xc04001fc00f000ff

def z874 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0x5e6e780ffc1e7c02 0x179b9e03ff079f00

def z875 : W := mkw 0x6a7479713c887c5d 0x1a9d1e5c4f221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z876 : W := mkw 0x808b868ec3770380 0x2022e1a3b0ddc0e0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z877 : W := mkw 0x0000880c5422a400 0x000022031508a900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z878 : W := mkw 0xa0001124446e6b5c 0xa8000449111b9ad7 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z879 : W := mkw 0x918b86cec37783b0 0xe462e1b3b0dde0ec 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z880 : W := mkw 0x57fffffbbb911000 0x15fffffeeee44400 0xff1fffffffc00000 0x3fc7fffffff00000

def z881 : W := mkw 0xf05de80f747bf520 0x7c177a03dd1efd48 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z882 : W := mkw 0x082d7360001d5ad8 0x020b5cd8000756b6 0x38e1fbf0003fffff 0xce387efc000fffff

def z883 : W := mkw 0x120099be5de2ad6d 0x0480266f9778ab5b 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z884 : W := mkw 0x08265760000c4ad8 0x020995d8000312b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z885 : W := mkw 0x908b0686c37783a0 0x6422c1a1b0dde0e8 0x45ce0783c3ff83e1 0x917381e0f0ffe0f8

def z886 : W := mkw 0x07bf77f1ab800000 0x01efddfc6ae00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z887 : W := mkw 0x01144051aa800000 0x004510146aa00000 0x1700407fffc00000 0x05c0101ffff00000

def z888 : W := mkw 0x57d9a89bbb919400 0x15f66a26eee46500 0x2f01b80fffc19c02 0x0bc06e03fff06700

def z889 : W := mkw 0x108b868ec3378280 0x0422e1a3b0cde0a0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z890 : W := mkw 0x800b868cc37783a0 0x2002e1a330dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z891 : W := mkw 0xb0000004447feffd 0xec000001111ffbff 0x00e00000003fffff 0xc0380000000fffff

def z892 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0xfeffff8ffc3fffe3 0xbfbfffe3ff0ffff8

def z893 : W := mkw 0x21164451ae8c6214 0x884591146ba31885 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z894 : W := mkw 0x07fffffbbb910000 0x01fffffeeee44000 0xffdfffffffff8000 0x3ff7ffffffffe000

def z895 : W := mkw 0x01365771aa800000 0x004d95dc6aa00000 0xd71e47ffffc00000 0x35c791fffff00000

def z896 : W := mkw 0x08293320001d5ad8 0x020a4cc8000756b6 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z897 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0x576e407fffde601c 0x55db901ffff79807

def z898 : W := mkw 0xa0000004447f7314 0xa8000001111fdcc5 0x00e00000003fff1f 0x40380000000fffc7

def z899 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0x6e4fb80ffc1f9c02 0x1b93ee03ff07e700

def z900 : W := mkw 0x900000044462ad6d 0x640000011118ab5b 0x00a000000021ffff 0xc028000000087fff

def z901 : W := mkw 0xadff6643e21f5290 0xab7fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z902 : W := mkw 0x205de80f742ae400 0x08177a03dd0ab900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z903 : W := mkw 0xa000000444622104 0xa800000111188841 0x00a000000020631d 0x40280000000818c7

def z904 : W := mkw 0xa200889c5de2a525 0xa88022271778a949 0x0300000c3fc00000 0x00c000030ff00000

def z905 : W := mkw 0xa0065564446eef7d 0xa8019559111bbbdf 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z906 : W := mkw 0xa1144055eeea6114 0xa84510157bba9845 0xd7fe407ffffe601c 0x75ff901fffff9807

def z907 : W := mkw 0x07f09bbbbb800000 0x01fc26eeeee00000 0x0700038fffc00000 0x01c000e3fff00000

def z908 : W := mkw 0x082d716000195858 0x020b5c5800065616 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z909 : W := mkw 0x17fffffbbb910080 0x45fffffeeee44020 0xff1fffffffc00000 0x3fc7fffffff00000

def z910 : W := mkw 0x07dfcedbbb800000 0x01f7f3b6eee00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z911 : W := mkw 0x211440556cea6114 0x884510155b3a9845 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z912 : W := mkw 0x908b8e8ed777a7a0 0x6422e3a3b5dde9e8 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z913 : W := mkw 0x0150881bba800000 0x00542206eea00000 0x0700000fffc00000 0x01c00003fff00000

def z914 : W := mkw 0xa8000004446e7b5c 0xaa000001111b9ed7 0x00e00000003e7f1f 0x40380000000f9fc7

def z915 : W := mkw 0x02029db89b800000 0x0080a76e26e00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z916 : W := mkw 0x093f6641a21d5290 0x024fd990688754a4 0x444e0003c01e0000 0x11138000f0078000

def z917 : W := mkw 0x07d9a89bbb800000 0x01f66a26eee00000 0x2f01b80fffc00000 0x0bc06e03fff00000

def z918 : W := mkw 0xd14bac5a9ad59714 0xb452eb16a6b565c5 0x2901bc7003c19f1f 0x4a406f1c00f067c7

def z919 : W := mkw 0x9089828e417381a0 0x642260a3905ce068 0x20018380000180e0 0x880060e000006038

def z920 : W := mkw 0x9089828ec37381a0 0x642260a3b0dce068 0xe5df838fc3ff80e0 0xb977e0e3f0ffe038

def z921 : W := mkw 0xf0000004447fffed 0x7c000001111ffffb 0x00e00000003fffff 0xc0380000000fffff

def z922 : W := mkw 0x03108899bb800000 0x00c422266ee00000 0x0700000fffc00000 0x01c00003fff00000

def z923 : W := mkw 0x605de80b34197400 0x18177a02cd065d00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z924 : W := mkw 0x01164451aa840200 0x004591146aa10080 0xd7de447ffffe0301 0x35f7911fffff80c0

def z925 : W := mkw 0x0ffffffbbb885858 0x03fffffeeee21616 0xffbfffffffe1ffff 0xffeffffffff87fff

def z926 : W := mkw 0x7059880f7433a400 0x1c166203dd0ce900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z927 : W := mkw 0x920099bc5de2ad6d 0x6480266f1778ab5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z928 : W := mkw 0x50dfee8bb31194a0 0x5437fba2ecc46528 0xff1fff8fffc19ce2 0xbfc7ffe3fff06738

def z929 : W := mkw 0x0250889b39800000 0x00942226ce600000 0x0700000fffc00000 0x01c00003fff00000

def z930 : W := mkw 0x0ff9bbbbbb9118c8 0x03fe6eeeeee44632 0x2f01bb8fffc19ce2 0x8bc06ee3fff06738

def z931 : W := mkw 0x07fffffbbb8000a0 0x41fffffeeee00028 0xff1fffffffc000e0 0xbfc7fffffff00038

def z932 : W := mkw 0x097fff7bba9d5ad8 0x025fffdeeea756b6 0xffffffffffffffff 0xffffffffffffffff

def z933 : W := mkw 0xb089828e457fe3b4 0xec2260a3915ff8ed 0x20e18380003fe3fd 0xc83860e0000ff8ff

def z934 : W := mkw 0x0280889a9b800000 0x00a02226a6e00000 0x0700000fffc00000 0x01c00003fff00000

def z935 : W := mkw 0x98a4f1eec36ad978 0x66293c7bb0dab65e 0x1d20787fc3c07c1e 0x47481e1ff0f01f07

def z936 : W := mkw 0x082b3760001d5ad8 0x020acdd8000756b6 0x28e1bff0003fffff 0xca386ffc000fffff

def z937 : W := mkw 0xa8221764446e6bdc 0xaa0885d9111b9af7 0x00e007f0003e63fd 0xc03801fc000f98ff

def z938 : W := mkw 0x293451712c88685c 0x8a4d145c4b221a17 0x122040703c00601c 0x4488101c0f001807

def z939 : W := mkw 0x06ebbfba9b800000 0x01baefeea6e00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z940 : W := mkw 0x0a2feedc1dfdf7b5 0x028bfbb7077f7ded 0x434e000c3fde0000 0x10d380030ff78000

def z941 : W := mkw 0x505de80f70339400 0x14177a03dc0ce500 0xfedff80ffc3f9c02 0x3fb7fe03ff0fe700

def z942 : W := mkw 0x87a217f08bc40b7d 0xa1e885fc22f102df 0x010007f003c003fd 0xc04001fc00f000ff

def z943 : W := mkw 0x082f7760821d5ad8 0x020bddd8208756b6 0xfdffffffc3ffffff 0xff7ffffff0ffffff

def z944 : W := mkw 0x05b64651aa800000 0x016d91946aa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z945 : W := mkw 0x07d099bbbb808c69 0x01f4266eeee0231a 0x2f01bb8fffc19ce2 0x8bc06ee3fff06738

def z946 : W := mkw 0x00dfee8bb31d5280 0x0037fba2ecc754a0 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z947 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0x654f838fc3df80e0 0x9953e0e3f0f7e038

def z948 : W := mkw 0xa0000004446a6104 0xa8000001111a9841 0x00e00000003e6000 0x00380000000f9800

def z949 : W := mkw 0xa000000444662304 0xa8000001111988c1 0x00c00000003e0301 0x00300000000f80c0

def z950 : W := mkw 0x0ffffffbbb9d5290 0x03fffffeeee754a4 0xffdfffffffff83e1 0xbff7ffffffffe0f8

def z951 : W := mkw 0x00d0888bb3000000 0x00342222ecc00000 0x0700000fffc00000 0x01c00003fff00000

def z952 : W := mkw 0x07ffeedbbb800000 0x01fffbb6eee00000 0xff1ff80fffc00000 0x3fc7fe03fff00000

def z953 : W := mkw 0x705de80f743bf4a0 0x5c177a03dd0efd28 0xfefff80ffc3ffce2 0xbfbffe03ff0fff38

def z954 : W := mkw 0x9002848cc37783a0 0x6400a12330dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z955 : W := mkw 0x81164455eae60314 0xa04591157ab980c5 0xd7de447ffffe031d 0x75f7911fffff80c7

def z956 : W := mkw 0x0ffffffbbb9d5ad8 0x03fffffeeee756b6 0xff5fffffffde03fd 0xffd7fffffff780ff

def z957 : W := mkw 0xa0000004446e6f5d 0xa8000001111b9bd7 0x00e00000003e7f1f 0x40380000000f9fc7

def z958 : W := mkw 0x700d7124447bfd6d 0x1c035c49111eff5b 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z959 : W := mkw 0x008b868e837583a0 0x0022e1a3a0dd60e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z960 : W := mkw 0x07d099bbbb800848 0x01f4266eeee00212 0xbfb1ffffffe1ffff 0xefec7ffffff87fff

def z961 : W := mkw 0x01164451aa8c4210 0x004591146aa31084 0xd75e447fffde0000 0x35d7911ffff78000

def z962 : W := mkw 0x07ffeedbbb800000 0x01fffbb6eee00000 0xe71f878fffc00000 0x39c7e1e3fff00000

def z963 : W := mkw 0x6f7479713c887c58 0x1bdd1e5c4f221f16 0x1a2078703c007c1e 0x46881e1c0f001f07

def z964 : W := mkw 0x9009808e417783a0 0x64026023905de0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z965 : W := mkw 0x07fffffbbb840210 0x01fffffeeee10084 0xff1fffffffc0031d 0x7fc7fffffff000c7

def z966 : W := mkw 0x17fffffbbb808020 0x45fffffeeee02008 0xff1fffffffc00000 0x3fc7fffffff00000

def z967 : W := mkw 0x09365771aa840ad8 0x024d95dc6aa102b6 0xd71e47ffffc003fd 0xf5c791fffff000ff

def z968 : W := mkw 0x705de80f747bf525 0x1c177a03dd1efd49 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z969 : W := mkw 0xa20099ac556eef7d 0xa880266b155bbbdf 0x28e1bb80003fffff 0xca386ee0000fffff

def z970 : W := mkw 0x76dde88f753bf400 0x1db77a23dd4efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z971 : W := mkw 0x0000112000150ac8 0x00000448000542b2 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z972 : W := mkw 0x2f7479713c88785c 0x8bdd1e5c4f221e17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z973 : W := mkw 0x908ba68ec37793a0 0x6422e9a3b0dde4e8 0xeddfbf8fc3ff9fe3 0xbb77efe3f0ffe7f8

def z974 : W := mkw 0xf82f7764447ffff8 0x7e0bddd9111ffffe 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z975 : W := mkw 0x2b3479713c887c5d 0x8acd1e5c4f221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z976 : W := mkw 0x20000004446aed6d 0x08000001111abb5b 0x00e00000003fffff 0xc0380000000fffff

def z977 : W := mkw 0x07d6ddfbbb800000 0x01f5b77eeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z978 : W := mkw 0x07dde89bbb800000 0x01f77a26eee00000 0x470e000fffc00000 0x11c38003fff00000

def z979 : W := mkw 0x205de80f743b7000 0x08177a03dd0edc00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z980 : W := mkw 0xa1164451eace4314 0xa84591147ab390c5 0xd75e447fffde031d 0x75d7911ffff780c7

def z981 : W := mkw 0x0ffffffbbb951ac8 0x03fffffeeee546b2 0xffdfffffffff9fe3 0xbff7ffffffffe7f8

def z982 : W := mkw 0x98aba68ec37793a0 0x662ae9a3b0dde4e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z983 : W := mkw 0x120991be49f3896d 0x0482646f927ce25b 0xe5df87ffc3ff83fd 0xf977e1fff0ffe0ff

def z984 : W := mkw 0x01164451aa840210 0x004591146aa10084 0xd71e447fffc0031d 0x75c7911ffff000c7

def z985 : W := mkw 0x908b86cec37783b0 0x6422e1b3b0dde0ec 0xe5df87ffc3ff83fd 0xf977e1fff0ffe0ff

def z986 : W := mkw 0xf00000044477a7a0 0x7c000001111de9e8 0x00c00000003f83e1 0x80300000000fe0f8

def z987 : W := mkw 0x838217f08bc40bfd 0xe0e085fc22f102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z988 : W := mkw 0x21164451aa884010 0x884591146aa21004 0xd71e447fffc00000 0x35c7911ffff00000

def z989 : W := mkw 0x07d0889bbb808421 0x01f42226eee02108 0x0700000fffc00000 0x01c00003fff00000

def z990 : W := mkw 0x005fec0bb2000000 0x0017fb02ec800000 0xff1ffc0fffc00000 0x3fc7ff03fff00000

def z991 : W := mkw 0x035ffdfbbb800000 0x00d7ff7eeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z992 : W := mkw 0xf8000004447ffff8 0x7e000001111ffffe 0x00e00000003fffff 0xc0380000000fffff

def z993 : W := mkw 0x705de88f753bf420 0x1c177a23dd4efd08 0xfefffb8ffc3ffce2 0xbfbffee3ff0fff38

def z994 : W := mkw 0x0ffffffbbb919ce9 0x03fffffeeee4673a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z995 : W := mkw 0x0ffffffbbb840ad8 0x03fffffeeee102b6 0xffbfffffffe1ffff 0xffeffffffff87fff

def z996 : W := mkw 0x093f7761a21d5ad8 0x024fddd8688756b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z997 : W := mkw 0x0ffffffbbb951ad8 0x03fffffeeee546b6 0xff1fffffffc19fff 0xffc7fffffff067ff

def z998 : W := mkw 0xa82f6644447f7394 0xaa0bd991111fdce5 0x40ee0000003e631d 0x503b8000000f98c7

def z999 : W := mkw 0xa0044044446e6314 0xa8011011111b98c5 0x10e04070003e631d 0x4438101c000f98c7

def z1000 : W := mkw 0x2210889d7de2a525 0x088422275f78a949 0x0700000fffc00000 0x01c00003fff00000

def z1001 : W := mkw 0x07fb9ffbbb800000 0x01fee7feeee00000 0xe71f87ffffc00000 0x39c7e1fffff00000

def z1002 : W := mkw 0xa5766455eeee6314 0xa95d99157bbb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1003 : W := mkw 0x78729f6f7426aed8 0x1e1ca7dbdd09abb6 0x060007fffc0003fd 0xc18001ffff0000ff

def z1004 : W := mkw 0x020099ac1560ad6d 0x0080266b05582b5b 0x2801bb8000019ce2 0x8a006ee000006738

def z1005 : W := mkw 0x011f6451aa995000 0x0047d9146aa65400 0xfffffc7ffffffc02 0x3fffff1fffffff00

def z1006 : W := mkw 0xa0020444446e6314 0xa8008111111b98c5 0x00e00470003e631d 0x4038011c000f98c7

def z1007 : W := mkw 0x900000044477a7a0 0x64000001111de9e8 0x00e00000003fffe3 0x80380000000ffff8

def z1008 : W := mkw 0xd0cba68ec37793a0 0x7432e9a3b0dde4e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1009 : W := mkw 0x20000004446a6104 0x08000001111a9841 0x00e00000003e631d 0x40380000000f98c7

def z1010 : W := mkw 0x70dde88f753bf420 0x5c377a23dd4efd08 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1011 : W := mkw 0x07fffffbbb800848 0x01fffffeeee00212 0xff1fffffffc003fd 0xffc7fffffff000ff

def z1012 : W := mkw 0x900000044477a3a4 0x64000001111de8e9 0x00e00000003fe3fd 0xc0380000000ff8ff

def z1013 : W := mkw 0x757de84f743bf400 0x1d5f7a13dd0efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1014 : W := mkw 0x908b868ac35703a0 0x6422e1a2b0d5c0e8 0xe55f878fc3de03e1 0xb957e1e3f0f780f8

def z1015 : W := mkw 0x020999ba19800000 0x0082666e86600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1016 : W := mkw 0x52c9bbaa11119ce9 0x54b26eea8444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z1017 : W := mkw 0x000f7720001d5ac8 0x0003ddc8000756b2 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1018 : W := mkw 0x0ffffffbbb950ad8 0x03fffffeeee542b6 0xffdfffffffff83fd 0xfff7ffffffffe0ff

def z1019 : W := mkw 0xa10000544cee6314 0xa8400015133b98c5 0x00e00070003e631d 0x4038001c000f98c7

def z1020 : W := mkw 0x080b1720001d5ad8 0x0202c5c8000756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1021 : W := mkw 0x0ffffffbbb8c5ad8 0x03fffffeeee316b6 0xff3fffffffc07fff 0xffcffffffff01fff

def z1022 : W := mkw 0x705de88f753bf400 0x1c177a23dd4efd00 0xffffff8ffffffc02 0x3fffffe3ffffff00

def z1023 : W := mkw 0x100b868e417783a0 0x0402e1a3905de0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1024 : W := mkw 0x07dde89bbb995000 0x01f77a26eee65400 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z1025 : W := mkw 0xa1120455eee62314 0xa84481157bb988c5 0xc7de047ffffe031d 0x71f7811fffff80c7

def z1026 : W := mkw 0x17fffffbbb918000 0x05fffffeeee46000 0xff1fffffffc18000 0x3fc7fffffff06000

def z1027 : W := mkw 0x0000112000195848 0x0000044800065612 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z1028 : W := mkw 0x8aa217f08bc40bfd 0x62a885fc22f102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z1029 : W := mkw 0x000f5760001d4ad8 0x0003d5d8000752b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1030 : W := mkw 0xb82f7764447ffbfc 0xee0bddd9111ffeff 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1031 : W := mkw 0x705de80f743bf400 0x1c177a03dd0efd00 0xfefffc7ffc3fff1f 0x7fbfff1fff0fffc7

def z1032 : W := mkw 0x67fffffbbb885000 0x19fffffeeee21400 0xff1fffffffc00000 0x3fc7fffffff00000

def z1033 : W := mkw 0x07b217f1ab800000 0x01ec85fc6ae00000 0x070007ffffc00000 0x01c001fffff00000

def z1034 : W := mkw 0x07fffffbbb9d5280 0x01fffffeeee754a0 0xffffffffffffffe3 0xbffffffffffffff8

def z1035 : W := mkw 0xf0000004447ff700 0x3c000001111ffdc0 0x00e00000003fff03 0x00380000000fffc0

def z1036 : W := mkw 0x08221760001d5ad8 0x020885d8000756b6 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z1037 : W := mkw 0x605de80f742a7400 0x18177a03dd0a9d00 0xfefff80ffc3e7c02 0x3fbffe03ff0f9f00

def z1038 : W := mkw 0x0ffffffbbb8c4ad8 0x03fffffeeee312b6 0xfffffffffffe63fd 0xffffffffffff98ff

def z1039 : W := mkw 0x16e9bbaa11118ce9 0x45ba6eea8444633a 0x2801bb8000019ce2 0x8a006ee000006738

def z1040 : W := mkw 0x687f7761201d5ad8 0x1a1fddd8480756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1041 : W := mkw 0xf08b868ec777a7a0 0x7c22e1a3b1dde9e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1042 : W := mkw 0x5049a80e5433b400 0x14126a03950ced00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1043 : W := mkw 0x70ddea8f757bf5a0 0x5c377aa3dd5efd68 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z1044 : W := mkw 0x0dff7773aa9d5ad8 0x037fdddceaa756b6 0xffffffffffffffff 0xffffffffffffffff

def z1045 : W := mkw 0xb8000004447ffbfc 0xee000001111ffeff 0x00e00000003fffff 0xc0380000000fffff

def z1046 : W := mkw 0xa0000004446ee735 0xa8000001111bb9cd 0x00e00000003e631d 0x40380000000f98c7

def z1047 : W := mkw 0x082d7320001958c8 0x020b5cc800065632 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1048 : W := mkw 0xa1164451ee8e6214 0xa84591147ba39885 0xd77e447fffde601c 0x75df911ffff79807

def z1049 : W := mkw 0xa0000004446e6b5c 0xa8000001111b9ad7 0x00e00000003fffff 0xc0380000000fffff

def z1050 : W := mkw 0x705de80b741b7400 0x1c177a02dd06dd00 0xfe7ff80ffc1e7c02 0x3f9ffe03ff079f00

def z1051 : W := mkw 0x020099b819c0096d 0x0080266e0670025b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1052 : W := mkw 0x1200889e5de2a525 0x048022279778a949 0x0700000fffc00000 0x01c00003fff00000

def z1053 : W := mkw 0x07fffffbbb800014 0x81fffffeeee00005 0xff1fffffffc0001c 0x7fc7fffffff00007

def z1054 : W := mkw 0x725de88f753bf421 0x1c977a23dd4efd08 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1055 : W := mkw 0x0a7ffffb399d5ad8 0x029ffffece6756b6 0xffffffffffffffff 0xffffffffffffffff

def z1056 : W := mkw 0x808b868ec36603a0 0x6022e1a3b0d980e8 0xe5df878fc3fe03e1 0xb977e1e3f0ff80f8

def z1057 : W := mkw 0xa0000004447f6394 0xa8000001111fd8e5 0x00e00000003fe3fd 0xc0380000000ff8ff

def z1058 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0xffbfffffffe0631d 0x7feffffffff818c7

def z1059 : W := mkw 0x07db8e9bbb950280 0x01f6e3a6eee540a0 0xe7df878fffff83e1 0xb9f7e1e3ffffe0f8

def z1060 : W := mkw 0x201644556cee6314 0x080591155b3b98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1061 : W := mkw 0x0ffffffbbb9d5ad8 0x03fffffeeee756b6 0xff5fffffffdf9ce2 0xbfd7fffffff7e738

def z1062 : W := mkw 0x019646d1ab800000 0x006591b46ae00000 0xd71e47ffffc00000 0x35c791fffff00000

def z1063 : W := mkw 0x808b868ec3668320 0x2022e1a3b0d9a0c8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1064 : W := mkw 0x525df9bb39919c69 0x14977e6ece64671a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1065 : W := mkw 0x01367571aa800000 0x004d9d5c6aa00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z1066 : W := mkw 0x025099bb39800000 0x0094266ece600000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z1067 : W := mkw 0x900000044477a7a5 0x64000001111de9e9 0x00c00000003f83e1 0x80300000000fe0f8

def z1068 : W := mkw 0x900000044462a525 0x640000011118a949 0x0000000000000000 0x0000000000000000

def z1069 : W := mkw 0x17d98a9bbb9180a0 0x45f662a6eee46028 0x2701838fffc180e0 0x89c060e3fff06038

def z1070 : W := mkw 0xf049a80e547ff714 0xbc126a03951ffdc5 0x28e1b800003fff1f 0x4a386e00000fffc7

def z1071 : W := mkw 0x020099b819808c69 0x0080266e0660231a 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1072 : W := mkw 0x1209993e5cb3ac4d 0x0482664f972ceb13 0xfefff87ffc3ffc1e 0x7fbffe1fff0fff07

def z1073 : W := mkw 0xf00f6444447ff714 0xbc03d911111ffdc5 0xf8fffc70003fff1f 0x7e3fff1c000fffc7

def z1074 : W := mkw 0x000f7560001d5a58 0x0003dd5800075696 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1075 : W := mkw 0xa1020444c66e6314 0xa8408111319b98c5 0x00e00000003e631d 0x40380000000f98c7

def z1076 : W := mkw 0x1ffffffbbb9ddaf8 0x47fffffeeee776be 0xffffffffffffffff 0xffffffffffffffff

def z1077 : W := mkw 0x80828e8c9764a7a0 0x6020a3a325d929e8 0xbbb1ff8c3fe1ffe3 0xaeec7fe30ff87ff8

def z1078 : W := mkw 0x07fffffbbb950ac8 0x01fffffeeee542b2 0xffffffffffffffff 0xffffffffffffffff

def z1079 : W := mkw 0x5ffffffbbb919cc8 0x17fffffeeee46732 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1080 : W := mkw 0x80020404c2660300 0x20008101309980c0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1081 : W := mkw 0x07ab9ffa9b800000 0x01eae7fea6e00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1082 : W := mkw 0x06ffffabb3000000 0x01bfffeaecc00000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z1083 : W := mkw 0x02dfffbbbb800000 0x00b7ffeeeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1084 : W := mkw 0x128b9fba9b918ce9 0x44a2e7eea6e4633a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1085 : W := mkw 0x705d6807743b7400 0x1c175a01dd0edd00 0xdefe780ffc3e7c02 0x37bf9e03ff0f9f00

def z1086 : W := mkw 0x701d6005643bf400 0x1c075801590efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1087 : W := mkw 0x715fec5ffebff610 0x1c57fb17ffaffd84 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z1088 : W := mkw 0x0000113008800848 0x0000044c02200212 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1089 : W := mkw 0x05ff6653aa800000 0x017fd994eaa00000 0x470e000fffc00000 0x11c38003fff00000

def z1090 : W := mkw 0x011f4651aa950280 0x0047d1946aa540a0 0xf7dfc7ffffff83e1 0xbdf7f1ffffffe0f8

def z1091 : W := mkw 0x011fc45baa800000 0x0047f116eaa00000 0xf71fc47fffc00000 0x3dc7f11ffff00000

def z1092 : W := mkw 0x07fffffbbb885000 0x01fffffeeee21400 0xff3fffffffc07c02 0x3fcffffffff01f00

def z1093 : W := mkw 0x92899bae5577afed 0x64a266eb955debfb 0x28e1bb80003fffff 0xca386ee0000fffff

def z1094 : W := mkw 0x09164451aa9d5ad8 0x024591146aa756b6 0xd7fe447fffffffff 0xf5ff911fffffffff

def z1095 : W := mkw 0x900b0604c27783a0 0x6402c181309de0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1096 : W := mkw 0x0fb657f1ab8c4ad8 0x03ed95fc6ae312b6 0xd7fe47fffffe63fd 0xf5ff91ffffff98ff

def z1097 : W := mkw 0x8fa217f08bc40bf8 0x63e885fc22f102fe 0x010007f003c003fd 0xc04001fc00f000ff

def z1098 : W := mkw 0x8000000444662304 0x20000001111988c1 0x00e00000003e631d 0x40380000000f98c7

def z1099 : W := mkw 0xa00b0604447f6394 0xa802c181111fd8e5 0xe0ff8780003fe3fd 0xf83fe1e0000ff8ff

def z1100 : W := mkw 0x120999aa11118c69 0x0482666a8444631a 0x2801bb8000019ce2 0x8a006ee000006738

def z1101 : W := mkw 0x0ffffffbbb8c5a58 0x03fffffeeee31696 0xfffffffffffe7f1f 0x7fffffffffff9fc7

def z1102 : W := mkw 0x586f7762001d5ad8 0x161bddd8800756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1103 : W := mkw 0x705de80b741bf400 0x1c177a02dd06fd00 0x7e6ff803fc1ffc02 0x1f9bfe00ff07ff00

def z1104 : W := mkw 0x07ddf9bbbb800000 0x01f77e6eeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1105 : W := mkw 0x697479713c887c5c 0x9a5d1e5c4f221f17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z1106 : W := mkw 0x07d4e89bbb800000 0x01f53a26eee00000 0x1f00780fffc00000 0x07c01e03fff00000

def z1107 : W := mkw 0x0ff4f9fbbb885858 0x03fd3e7eeee21616 0x1f20787fffc07c1e 0x47c81e1ffff01f07

def z1108 : W := mkw 0x88af7760821d5ad8 0x622bddd8208756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1109 : W := mkw 0x7014c80d743bf400 0x1c0532035d0efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1110 : W := mkw 0x025df9bb39995848 0x00977e6ece665612 0xffffffffffffffff 0xffffffffffffffff

def z1111 : W := mkw 0x015de81bba800000 0x00577a06eea00000 0xff1ff80fffc00000 0x3fc7fe03fff00000

def z1112 : W := mkw 0xa1964655eeee6394 0xe86591957bbb98e5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1113 : W := mkw 0x07365571aa800000 0x01cd955c6aa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1114 : W := mkw 0x0ffffffbbb911080 0x03fffffeeee44420 0xff1fffffffc00000 0x3fc7fffffff00000

def z1115 : W := mkw 0x020099b81dc0ad6d 0x0080266e07702b5b 0x3b21fff03fc1ffff 0xcec87ffc0ff07fff

def z1116 : W := mkw 0x105de80f7433a400 0x04177a03dd0ce900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1117 : W := mkw 0x908b868ec777a7a5 0x6422e1a3b1dde9e9 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1118 : W := mkw 0xa1144045646e6314 0xa8451011591b98c5 0x00e00000003e631d 0x40380000000f98c7

def z1119 : W := mkw 0x0b3ffff9bb9d5ad8 0x02cffffe6ee756b6 0xffffffffffffffff 0xffffffffffffffff

def z1120 : W := mkw 0x7dff6643e21f5290 0x1f7fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z1121 : W := mkw 0x005de88b31000000 0x00177a22cc400000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z1122 : W := mkw 0x07fffffbbb911000 0x01fffffeeee44400 0xff1fffffffc19c02 0x3fc7fffffff06700

def z1123 : W := mkw 0x01164451aa800014 0x804591146aa00005 0xd71e447fffc0001c 0x75c7911ffff00007

def z1124 : W := mkw 0x0114405128884010 0x004510144a221004 0x122040703c00601c 0x4488101c0f001807

def z1125 : W := mkw 0xf00f6604447ff7a0 0x7c03d981111ffde8 0xf8ffff80003fffe3 0xbe3fffe0000ffff8

def z1126 : W := mkw 0x60546801740a7400 0x18151a005d029d00 0x5e6e7803fc1e7c02 0x179b9e00ff079f00

def z1127 : W := mkw 0x020099bc1de0294c 0x0080266f07780a53 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1128 : W := mkw 0xb00000044477a3a4 0xec000001111de8e9 0x00c00000003f83e1 0x80300000000fe0f8

def z1129 : W := mkw 0x705d6807743bf400 0x1c175a01dd0efd00 0x5eee7803fc3ffc02 0x17bb9e00ff0fff00

def z1130 : W := mkw 0x17d0889bbb808020 0x45f42226eee02008 0x0700000fffc00000 0x01c00003fff00000

def z1131 : W := mkw 0x07fffffbbb80084d 0x01fffffeeee00213 0xff1fffffffc0001c 0x7fc7fffffff00007

def z1132 : W := mkw 0x81164451aacc4314 0xa04591146ab310c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1133 : W := mkw 0xa0064444446e6314 0xa8019111111b98c5 0x40ee0000003e631d 0x503b8000000f98c7

def z1134 : W := mkw 0x07f29ffbbb800000 0x01fca7feeee00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z1135 : W := mkw 0x07f9aa9bbb800000 0x01fe6aa6eee00000 0x0700000fffc00000 0x01c00003fff00000

def z1136 : W := mkw 0x1ee9bbaa111198e8 0x47ba6eea8444663a 0x2801bb8000019ce2 0x8a006ee000006738

def z1137 : W := mkw 0x07fffffbbb840200 0x01fffffeeee10080 0xffdffffffffe0301 0x3ff7ffffffff80c0

def z1138 : W := mkw 0x080d7120001d5ad8 0x02035c48000756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1139 : W := mkw 0x07fffffbbb800848 0x01fffffeeee00212 0xff3fffffffc07c1e 0x7fcffffffff01f07

def z1140 : W := mkw 0xf8ff6643e21f5290 0x7e3fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z1141 : W := mkw 0x74fdea0f743bf400 0x1d3f7a83dd0efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1142 : W := mkw 0x94eba68ec37783a0 0x653ae9a3b0dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1143 : W := mkw 0x1aa9bbaa11119ce9 0x46aa6eea8444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z1144 : W := mkw 0x908b0686c37703a0 0x6422c1a1b0ddc0e8 0xc5de078fc3fe03e1 0xb17781e3f0ff80f8

def z1145 : W := mkw 0x830215708ac40b5d 0xa0c0855c22b102d7 0x0100047003c0031d 0x4040011c00f000c7

def z1146 : W := mkw 0x00dde88bb3000000 0x00377a22ecc00000 0xff1ff80fffc00000 0x3fc7fe03fff00000

def z1147 : W := mkw 0x293f7761201d5ad8 0x8a4fddd8480756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1148 : W := mkw 0x06c099be1de0ad6d 0x01b0266f87782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1149 : W := mkw 0xa0000004446e63b4 0xe8000001111b98ed 0x00e00000003e63fd 0xc0380000000f98ff

def z1150 : W := mkw 0x0fbf77f1ab9d5ad8 0x03efddfc6ae756b6 0xffffffffffffffff 0xffffffffffffffff

def z1151 : W := mkw 0x000091bc0de0a96c 0x0000246f03782a5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1152 : W := mkw 0x07d099bbbb800000 0x01f4266eeee00000 0x1f00787fffc00000 0x07c01e1ffff00000

def z1153 : W := mkw 0x78000004447ffffd 0x1e000001111fffff 0x00e00000003fffff 0xc0380000000fffff

def z1154 : W := mkw 0x08247160001d5ad8 0x02091c58000756b6 0xb8f1fff0003fffff 0xee3c7ffc000fffff

def z1155 : W := mkw 0x07fffffbbb950280 0x01fffffeeee540a0 0xff5fffffffde0000 0x3fd7fffffff78000

def z1156 : W := mkw 0x0014400120084000 0x0005100048021000 0xd6fe400ffc3e6000 0x35bf9003ff0f9800

def z1157 : W := mkw 0xa1164655eeee6394 0xa84591957bbb98e5 0xd7fe47fffffe63fd 0xf5ff91ffffff98ff

def z1158 : W := mkw 0x07d099bbbb800000 0x01f4266eeee00000 0x070007ffffc00000 0x01c001fffff00000

def z1159 : W := mkw 0x810215708ac40b5c 0xa040855c22b102d7 0x010007f003c003fd 0xc04001fc00f000ff

def z1160 : W := mkw 0x07fffffbbb995848 0x01fffffeeee65612 0xffffffffffffffff 0xffffffffffffffff

def z1161 : W := mkw 0x0116cc59ba800000 0x0045b3166ea00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z1162 : W := mkw 0x0aaffffa9b9d5ad8 0x02abfffea6e756b6 0xffffffffffffffff 0xffffffffffffffff

def z1163 : W := mkw 0x705de80f747bf520 0x1c177a03dd1efd48 0xfefff80ffc3fffe3 0xbfbffe03ff0ffff8

def z1164 : W := mkw 0xf2d0889fffe2a525 0x7cb42227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z1165 : W := mkw 0x0776fdf9bb800000 0x01ddbf7e6ee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1166 : W := mkw 0x7054e80f742af400 0x1c153a03dd0abd00 0xdefe780ffc3e7c02 0x37bf9e03ff0f9f00

def z1167 : W := mkw 0xb0000004447fe3a0 0x6c000001111ff8e8 0x00e00000003fe3e1 0x80380000000ff8f8

def z1168 : W := mkw 0x020099bc1da0ac48 0x0080266f07682b12 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1169 : W := mkw 0xe1164455eeee7714 0xb84591157bbb9dc5 0xd7fe447ffffe7f1f 0x75ff911fffff9fc7

def z1170 : W := mkw 0xa1164455eeeee714 0xa84591157bbbb9c5 0xd7fe447fffffff1f 0x75ff911fffffffc7

def z1171 : W := mkw 0x18af7762001d5ad8 0x462bddd8800756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1172 : W := mkw 0xb1164455eeeee334 0xec4591157bbbb8cd 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1173 : W := mkw 0x07f6dffbbb800000 0x01fdb7feeee00000 0xd71e47ffffc00000 0x35c791fffff00000

def z1174 : W := mkw 0x07d6ccdbbb8c4210 0x01f5b336eee31084 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1175 : W := mkw 0x908b868ac31782a0 0x6422e1a2b0c5e0a8 0xe55f878fc3df80e0 0xb957e1e3f0f7e038

def z1176 : W := mkw 0x05d64453aa800000 0x01759114eaa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1177 : W := mkw 0xa1120415eee62304 0xa84481057bb988c1 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1178 : W := mkw 0x0fa217f08bc40bfd 0x03e885fc22f102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z1179 : W := mkw 0x01164441a20c4210 0x0045911068831084 0x444e0003c01e0000 0x11138000f0078000

def z1180 : W := mkw 0x07dfecdbbb800000 0x01f7fb36eee00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z1181 : W := mkw 0x020011b40de0296d 0x0080046d03780a5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1182 : W := mkw 0x07bfd7fbab800000 0x01eff5feeae00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z1183 : W := mkw 0xf82f7764447fffdc 0xbe0bddd9111ffff7 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1184 : W := mkw 0x0000993c1ce0ad4c 0x0000264f07382b53 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1185 : W := mkw 0x01bff7fbab800000 0x006ffdfeeae00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1186 : W := mkw 0xf0000004447bf520 0x7c000001111efd48 0x00e00000003ffc02 0x00380000000fff00

def z1187 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0x454e078fc3de03e1 0x915381e3f0f780f8

def z1188 : W := mkw 0x677479713c887c4d 0x19dd1e5c4f221f13 0x1a2078703c007c1e 0x46881e1c0f001f07

def z1189 : W := mkw 0x9082848ec3668320 0x6420a123b0d9a0c8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1190 : W := mkw 0x8fa217f08bc40bdc 0xa3e885fc22f102f7 0x010007f003c003fd 0xc04001fc00f000ff

def z1191 : W := mkw 0x705de80f747bf500 0x1c177a03dd1efd40 0xfffffc0fffffff03 0x3fffff03ffffffc0

def z1192 : W := mkw 0x0002152000040a48 0x0000854800010292 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1193 : W := mkw 0x013f6651aa800000 0x004fd9946aa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1194 : W := mkw 0xa0164415eeee6304 0x280591057bbb98c1 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1195 : W := mkw 0x01165571aa800848 0x0045955c6aa00212 0xffbfffffffe1ffff 0xffeffffffff87fff

def z1196 : W := mkw 0xf8000004447fffdc 0xbe000001111ffff7 0x00e00000003fffff 0xc0380000000fffff

def z1197 : W := mkw 0x0000889c1de0a524 0x0000222707782949 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1198 : W := mkw 0x087f7763201d5ad8 0x021fddd8c80756b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z1199 : W := mkw 0x005de81b38800000 0x00177a06ce200000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z1200 : W := mkw 0x039fdffbbb800000 0x00e7f7feeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1201 : W := mkw 0x98000004447ffffd 0x66000001111fffff 0x00e00000003fffff 0xc0380000000fffff

def z1202 : W := mkw 0x05ff7773aa800000 0x017fdddceaa00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1203 : W := mkw 0x07fffffbbb9d5210 0x01fffffeeee75484 0xffffffffffffff1f 0x7fffffffffffffc7

def z1204 : W := mkw 0x002f7760000c4a58 0x000bddd800031296 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1205 : W := mkw 0xa9364655eeee6394 0xaa4d91957bbb98e5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1206 : W := mkw 0xa0164445e66e6310 0x28059111799b98c4 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1207 : W := mkw 0x03165d71ba800000 0x00c5975c6ea00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z1208 : W := mkw 0x17fffffbbb9582a0 0x45fffffeeee560a8 0xffdfffffffff83e1 0xbff7ffffffffe0f8

def z1209 : W := mkw 0x07d9889bbb800000 0x01f66226eee00000 0xe71f800fffc00000 0x39c7e003fff00000

def z1210 : W := mkw 0x07d0889bbb800000 0x01f42226eee00000 0x9710447fffc00000 0x25c4111ffff00000

def z1211 : W := mkw 0x705de80f747bf504 0x1c177a03dd1efd41 0xfefff80ffc3fff1f 0x7fbffe03ff0fffc7

def z1212 : W := mkw 0xf00000044462a520 0x7c0000011118a948 0x0000000000000000 0x0000000000000000

def z1213 : W := mkw 0x8200889cdfe2a525 0x2080222737f8a949 0x0700000fffc00000 0x01c00003fff00000

def z1214 : W := mkw 0x07db8e9bbb800000 0x01f6e3a6eee00000 0x470e000fffc00000 0x11c38003fff00000

def z1215 : W := mkw 0x5ee9bbaa11119cc8 0x17ba6eea84446732 0x2801bb8000019ce2 0x8a006ee000006738

def z1216 : W := mkw 0xa0000004446e6314 0xa8000001111b98c5 0x90f04470003e631d 0x643c111c000f98c7

def z1217 : W := mkw 0xa0000004446ee334 0xa8000001111bb8cd 0x00e00000003fe3fd 0xc0380000000ff8ff

def z1218 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0xfdffff8fc3ffffe3 0xbf7fffe3f0fffff8

def z1219 : W := mkw 0x027ffffb39800000 0x009ffffece600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1220 : W := mkw 0x07d98a9bbb800000 0x01f662a6eee00000 0x2701838fffc00000 0x09c060e3fff00000

def z1221 : W := mkw 0x5a69bbaa11119ce9 0x169a6eea8444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z1222 : W := mkw 0x020019b01dc02d6d 0x0080066c07700b5b 0xbbb1fff03fe1ffff 0xeeec7ffc0ff87fff

def z1223 : W := mkw 0x808b868a835503a0 0x6022e1a2a0d540e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1224 : W := mkw 0x020019341ce02d4d 0x0080064d07380b53 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1225 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0x474e047fffde031d 0x51d3811ffff780c7

def z1226 : W := mkw 0x07d28cdbbb800000 0x01f4a336eee00000 0x0700047fffc00000 0x01c0011ffff00000

def z1227 : W := mkw 0xa1164455eeeee334 0xa84591157bbbb8cd 0xd7fe447fffffe3fd 0xf5ff911ffffff8ff

def z1228 : W := mkw 0x524099be1de0ad6d 0x1490266f87782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1229 : W := mkw 0x6054e88d3568f520 0x18153a234d5a3d48 0xbbb1ff8c3fe1ffe3 0xaeec7fe30ff87ff8

def z1230 : W := mkw 0x07500811ba800000 0x01d402046ea00000 0x0700000fffc00000 0x01c00003fff00000

def z1231 : W := mkw 0x89a217f08bc40bfc 0xe26885fc22f102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z1232 : W := mkw 0x07ff7f73ba800000 0x01ffdfdceea00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z1233 : W := mkw 0x031099b9bb800000 0x00c4266e6ee00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z1234 : W := mkw 0x05766451aa800000 0x015d99146aa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1235 : W := mkw 0xf0c9aa8e557ff7a0 0x7c326aa3955ffde8 0x28e1bb80003fffe3 0x8a386ee0000ffff8

def z1236 : W := mkw 0x0004512000084848 0x0001144800021212 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1237 : W := mkw 0xa01440156cee6314 0xa80510055b3b98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1238 : W := mkw 0x015f6453aa800000 0x0057d914eaa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1239 : W := mkw 0x01120411aa800000 0x004481046aa00000 0xc71e040fffc00000 0x31c78103fff00000

def z1240 : W := mkw 0x605d6805743b7400 0x18175a015d0edd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1241 : W := mkw 0x27fffffbbb884010 0x89fffffeeee21004 0xff1fffffffc00000 0x3fc7fffffff00000

def z1242 : W := mkw 0x07fffffbbb995000 0x01fffffeeee65400 0xff5fffffffde0000 0x3fd7fffffff78000

def z1243 : W := mkw 0x077df9fb39800000 0x01df7e7ece600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1244 : W := mkw 0x008b869a8b800000 0x0022e1a6a2e00000 0xf71fc7ffffc00000 0x3dc7f1fffff00000

def z1245 : W := mkw 0x0f7f7f71ba9d5ad8 0x03dfdfdc6ea756b6 0xffffffffffffffff 0xffffffffffffffff

def z1246 : W := mkw 0x70ddea0f743bf480 0x5c377a83dd0efd20 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1247 : W := mkw 0x07900091ab800000 0x01e400246ae00000 0x0700000fffc00000 0x01c00003fff00000

def z1248 : W := mkw 0x08065560001d5ad8 0x02019558000756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1249 : W := mkw 0x07f9bbbbbb800000 0x01fe6eeeeee00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z1250 : W := mkw 0xa8247164446e7b5c 0xaa091c59111b9ed7 0x18e07870003e7f1f 0x46381e1c000f9fc7

def z1251 : W := mkw 0x705d6007643b7000 0x1c175801d90edc00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1252 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z1253 : W := mkw 0x81164451aa840210 0xa04591146aa10084 0xd71e447fffc00000 0x35c7911ffff00000

def z1254 : W := mkw 0x8082868cc36683a0 0x6020a1a330d9a0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1255 : W := mkw 0x58e9bbaa11119ce8 0x563a6eea8444673a 0x2801bb8000019ce2 0x8a006ee000006738

def z1256 : W := mkw 0x07f0b9bbbb800000 0x01fc2e6eeee00000 0x0f00380fffc00000 0x03c00e03fff00000

def z1257 : W := mkw 0x05ffee5bba800000 0x017ffb96eea00000 0xff1ffc7fffc00000 0x3fc7ff1ffff00000

def z1258 : W := mkw 0x08267560000c5a58 0x02099d5800031696 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1259 : W := mkw 0x7009880e543bf400 0x1c026203950efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1260 : W := mkw 0x900b17244477afed 0x6402c5c9111debfb 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1261 : W := mkw 0xa00000044462a525 0xa80000011118a949 0x0000000000000000 0x0000000000000000

def z1262 : W := mkw 0x20144805742a6400 0x080512015d0a9900 0xdefe780ffc3e7c02 0x37bf9e03ff0f9f00

def z1263 : W := mkw 0x7049a80e5433b400 0x1c126a03950ced00 0x2801b80000019c02 0x0a006e0000006700

def z1264 : W := mkw 0x1089828e417381a0 0x442260a3905ce068 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1265 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0xff9fffffffe183e1 0xbfe7fffffff860f8

def z1266 : W := mkw 0xa8000004447f7394 0xaa000001111fdce5 0x00e00000003e631d 0x40380000000f98c7

def z1267 : W := mkw 0x07d4c8dbbb800000 0x01f53236eee00000 0x1700407fffc00000 0x05c0101ffff00000

def z1268 : W := mkw 0x082b372000151ac8 0x020acdc8000546b2 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1269 : W := mkw 0x019fc6dbab9d4290 0x0067f1b6eae750a4 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z1270 : W := mkw 0xf1df6643e21f5290 0xfc77d990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z1271 : W := mkw 0x892f7760821d5ad8 0xa24bddd8208756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1272 : W := mkw 0x81020454cee62314 0xa040811533b988c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1273 : W := mkw 0xd0cb8e8ed37787a0 0x7432e3a3b4dde1e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1274 : W := mkw 0x07fffffbbb800869 0x01fffffeeee0021a 0xff1fffffffc000e0 0xbfc7fffffff00038

def z1275 : W := mkw 0xb00f4644447fe3b4 0xec03d191111ff8ed 0xf0ffc7f0003fe3fd 0xfc3ff1fc000ff8ff

def z1276 : W := mkw 0x8b2217f08bc40bfd 0xa2c885fc22f102ff 0x010007f003c003fd 0xc04001fc00f000ff

def z1277 : W := mkw 0x705d6803741b7400 0x1c175a00dd06dd00 0xfefff803fc3ffc02 0x3fbffe00ff0fff00

def z1278 : W := mkw 0x017fff7bba800000 0x005fffdeeea00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1279 : W := mkw 0x028099ba9b800000 0x00a0266ea6e00000 0xbf11ffffffc00000 0x2fc47ffffff00000

def z1280 : W := mkw 0x57fffffbbb9194a0 0x55fffffeeee46528 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1281 : W := mkw 0x07fffffbbb808c69 0x01fffffeeee0231a 0xffbfffffffe1ffff 0xffeffffffff87fff

def z1282 : W := mkw 0x782f7764447ffffd 0x1e0bddd9111fffff 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1283 : W := mkw 0xd0cbae8ed777b7a0 0x7432eba3b5ddede8 0xffffff8fffffffe3 0xbfffffe3fffffff8

def z1284 : W := mkw 0x70ddea8f753bf400 0x1c377aa3dd4efd00 0xfefffb8ffc3ffc02 0x3fbffee3ff0fff00

def z1285 : W := mkw 0x95ab86cec37783a0 0x656ae1b3b0dde0e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1286 : W := mkw 0xa1164455eeee6314 0xa84591157bbb98c5 0xfffffc7fffffff1f 0x7fffff1fffffffc7

def z1287 : W := mkw 0x07fffffbbb910080 0x01fffffeeee44020 0xff1fffffffc180e0 0xbfc7fffffff06038

def z1288 : W := mkw 0x211451712c88685c 0x8845145c4b221a17 0x1a2078703c007c1e 0x46881e1c0f001f07

def z1289 : W := mkw 0x0000808c41628120 0x000020231058a048 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1290 : W := mkw 0xe1566455eeee7314 0xb85599157bbb9cc5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1291 : W := mkw 0xa0000004446ee714 0xa8000001111bb9c5 0x00e00000003fff1f 0x40380000000fffc7

def z1292 : W := mkw 0xf97f6643e21f5290 0xbe5fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z1293 : W := mkw 0xa0020414ceee6314 0xa800810533bb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1294 : W := mkw 0x07fdf9fbbb800000 0x01ff7e7eeee00000 0xff1ff87fffc00000 0x3fc7fe1ffff00000

def z1295 : W := mkw 0xa02f7764446e6314 0xa80bddd9111b98c5 0xf8fffff0003e631d 0x7e3ffffc000f98c7

def z1296 : W := mkw 0xa8000004446e6bdc 0xaa000001111b9af7 0x00e00000003e63fd 0xc0380000000f98ff

def z1297 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0x5f0e787fffc00000 0x17c39e1ffff00000

def z1298 : W := mkw 0x01165571aa800000 0x0045955c6aa00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1299 : W := mkw 0x119fc6dbab9180a0 0x4467f1b6eae46028 0xf71fc7ffffc180e0 0xbdc7f1fffff06038

def z1300 : W := mkw 0x90cbae8ed37783a0 0x6432eba3b4dde0e8 0xeddfbf8fc3ff83e1 0xbb77efe3f0ffe0f8

def z1301 : W := mkw 0x07fffffbbb9d4290 0x01fffffeeee750a4 0xffffffffffffe3fd 0xfffffffffffff8ff

def z1302 : W := mkw 0x0ffffffbbb8008c8 0x03fffffeeee00232 0xff1fffffffc000e0 0xbfc7fffffff00038

def z1303 : W := mkw 0x128099be1de0ad6d 0x44a0266f87782b5b 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1304 : W := mkw 0x08af7762821d5ad8 0x022bddd8a08756b6 0xfcfffff3c03fffff 0xff3ffffcf00fffff

def z1305 : W := mkw 0x01566c51ba800000 0x00559b146ea00000 0xdf1e7c7fffc00000 0x37c79f1ffff00000

def z1306 : W := mkw 0x00ffffebb3000000 0x003ffffaecc00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1307 : W := mkw 0x47fffffbbb801400 0x11fffffeeee00500 0xff1fffffffc01c02 0x3fc7fffffff00700

def z1308 : W := mkw 0x0000001008800000 0x0000000402200000 0x93b0447c3fe0631d 0x64ec111f0ff818c7

def z1309 : W := mkw 0x07dfee9bbb800000 0x01f7fba6eee00000 0xff1fff8fffc00000 0x3fc7ffe3fff00000

def z1310 : W := mkw 0x7054c80f742ae400 0x1c153203dd0ab900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1311 : W := mkw 0x031655f1ab800000 0x00c5957c6ae00000 0xd71e47ffffc00000 0x35c791fffff00000

def z1312 : W := mkw 0x715de84f743bf410 0x9c577a13dd0efd04 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1313 : W := mkw 0x000099ac1560ad68 0x0000266b05582b5a 0xbbb1fffc3fe1ffff 0xeeec7fff0ff87fff

def z1314 : W := mkw 0x07fffffbbb800c49 0x01fffffeeee00312 0xff1fffffffc01c02 0x3fc7fffffff00700

def z1315 : W := mkw 0x07747971ba800000 0x01dd1e5c6ea00000 0x1f00787fffc00000 0x07c01e1ffff00000

def z1316 : W := mkw 0x705dea0f743bf480 0x1c177a83dd0efd20 0xfefffb8ffc3ffce2 0xbfbffee3ff0fff38

def z1317 : W := mkw 0x0214d9b939800000 0x0085366e4e600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1318 : W := mkw 0x01120451aa800000 0x004481146aa00000 0x0700047fffc00000 0x01c0011ffff00000

def z1319 : W := mkw 0x0dff6653aa9d5290 0x037fd994eaa754a4 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1320 : W := mkw 0xb0000004446ee334 0xec000001111bb8cd 0x00e00000003e631d 0x40380000000f98c7

def z1321 : W := mkw 0x87fffffbbb840280 0x61fffffeeee100a0 0xff1fffffffc00000 0x3fc7fffffff00000

def z1322 : W := mkw 0x705de84f743bf410 0x1c177a13dd0efd04 0xfefff87ffc3ffc1e 0x7fbffe1fff0fff07

def z1323 : W := mkw 0x07ff77f3ab800000 0x01ffddfceae00000 0xd71e47ffffc00000 0x35c791fffff00000

def z1324 : W := mkw 0x6054e80d742af400 0x18153a035d0abd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1325 : W := mkw 0xf1164455eeeee714 0xbc4591157bbbb9c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1326 : W := mkw 0x9200889c5de2a525 0x648022271778a949 0x0300000c3fc00000 0x00c000030ff00000

def z1327 : W := mkw 0x301dc80f743be400 0x0c077203dd0ef900 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1328 : W := mkw 0x90820684c37783a0 0x642081a130dde0e8 0xc5de078fc3ff83e1 0xb17781e3f0ffe0f8

def z1329 : W := mkw 0x515fec5bba919400 0x1457fb16eea46500 0xff1ffc7fffc19c02 0x3fc7ff1ffff06700

def z1330 : W := mkw 0x06fdfbbb39800000 0x01bf7eeece600000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1331 : W := mkw 0x00164401a2000000 0x0005910068800000 0xd71e440fffc00000 0x35c79103fff00000

def z1332 : W := mkw 0x1ffffffbbb9198e8 0x47fffffeeee4663a 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1333 : W := mkw 0x57fffffbbb808400 0x15fffffeeee02100 0xff1fffffffc00000 0x3fc7fffffff00000

def z1334 : W := mkw 0x70000004447bf525 0x1c000001111efd49 0x00e00000003ffc02 0x00380000000fff00

def z1335 : W := mkw 0x019f4653aa800000 0x0067d194eaa00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1336 : W := mkw 0x010204508a840210 0x0040811422a10084 0x0100047003c0031d 0x4040011c00f000c7

def z1337 : W := mkw 0x01164451aa800000 0x004591146aa00000 0x470e000fffc00000 0x11c38003fff00000

def z1338 : W := mkw 0x07fffffbbb800848 0x01fffffeeee00212 0xff1fffffffc19ce2 0xbfc7fffffff06738

def z1339 : W := mkw 0x928b8e8ed37787a1 0x64a2e3a3b4dde1e8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1340 : W := mkw 0x07d0889bbb800000 0x01f42226eee00000 0xbf11f80fffc00000 0x2fc47e03fff00000

def z1341 : W := mkw 0x0ffffffbbb9958d8 0x03fffffeeee65636 0xff3fffffffc1fcfe 0xffcffffffff07f3f

def z1342 : W := mkw 0x07db9fbbbb800000 0x01f6e7eeeee00000 0xff1fffffffc00000 0x3fc7fffffff00000

def z1343 : W := mkw 0x0ffffffbbb9118c8 0x03fffffeeee44632 0xffbfffffffe1ffff 0xffeffffffff87fff

def z1344 : W := mkw 0xa8293324447f7bdc 0xaa0a4cc9111fdef7 0x28e1bb80003fffff 0xca386ee0000fffff

def z1345 : W := mkw 0xa0044004446e6314 0xa8011001111b98c5 0xd0fe4000003e631d 0x743f9000000f98c7

def z1346 : W := mkw 0x07fbbffbbb800000 0x01feeffeeee00000 0x2f01bfffffc00000 0x0bc06ffffff00000

def z1347 : W := mkw 0xb9bf6643e21f5290 0xee6fd990f887d4a4 0x444e0003c01e0000 0x11138000f0078000

def z1348 : W := mkw 0x0196c4dbab800000 0x0065b136eae00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1349 : W := mkw 0x07d28c9bbb800000 0x01f4a326eee00000 0xc71e040fffc00000 0x31c78103fff00000

def z1350 : W := mkw 0x201de80d743bf400 0x08077a035d0efd00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1351 : W := mkw 0x01100011aa800000 0x004400046aa00000 0x9710447fffc00000 0x25c4111ffff00000

def z1352 : W := mkw 0x787de84f743bf410 0x1e1f7a13dd0efd04 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1353 : W := mkw 0xa0020404446e6314 0xa8008101111b98c5 0xc0fe0400003e631d 0x703f8100000f98c7

def z1354 : W := mkw 0xf0000004447f7314 0xbc000001111fdcc5 0x00e00000003e631d 0x40380000000f98c7

def z1355 : W := mkw 0x07fffffbbb808421 0x01fffffeeee02108 0xff1fffffffc00000 0x3fc7fffffff00000

def z1356 : W := mkw 0x705de88f757bf520 0x1c177a23dd5efd48 0xfffff80ffffffc02 0x3ffffe03ffffff00

def z1357 : W := mkw 0xb0000004447fe314 0xac000001111ff8c5 0x00e00000003fe31d 0x40380000000ff8c7

def z1358 : W := mkw 0x908b868ec37783a0 0x6422e1a3b0dde0e8 0xf5ffc7ffc3ffe3fd 0xfd7ff1fff0fff8ff

def z1359 : W := mkw 0x07d099bbbb800000 0x01f4266eeee00000 0x2f01bb8fffc00000 0x0bc06ee3fff00000

def z1360 : W := mkw 0x07fffffbbb884010 0x01fffffeeee21004 0xff3fffffffc0601c 0x7fcffffffff01807

def z1361 : W := mkw 0xb00000044462a124 0xec0000011118a849 0x0000000000000000 0x0000000000000000

def z1362 : W := mkw 0x0ffffffbbb801848 0x03fffffeeee00612 0xff1fffffffc01c02 0x3fc7fffffff00700

def z1363 : W := mkw 0x028b8e9a9b800000 0x00a2e3a6a6e00000 0xe71f878fffc00000 0x39c7e1e3fff00000

def z1364 : W := mkw 0x57fffffbbb99d400 0x15fffffeeee67500 0xfffffffffffffc02 0x3fffffffffffff00

def z1365 : W := mkw 0x019b869bab800000 0x0066e1a6eae00000 0xe71f878fffc00000 0x39c7e1e3fff00000

def z1366 : W := mkw 0x7059a80f7433b400 0x1c166a03dd0ced00 0xeedfb80ffc3f9c02 0x3bb7ee03ff0fe700

def z1367 : W := mkw 0x301de00f643bf000 0x0c077803d90efc00 0xfefff80ffc3ffc02 0x3fbffe03ff0fff00

def z1368 : W := mkw 0x0ffffffbbb9ddef9 0x03fffffeeee777be 0xffffffffffffffff 0xffffffffffffffff

def z1369 : W := mkw 0x70546805743bf400 0x1c151a015d0efd00 0xdefe780ffc3ffc02 0x37bf9e03ff0fff00

def z1370 : W := mkw 0x01164451aa884000 0x004591146aa21000 0xd7fe447ffffe6000 0x35ff911fffff9800

def z1371 : W := mkw 0xa82f7764447ffffd 0xaa0bddd9111fffff 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1372 : W := mkw 0x80064454ceee6314 0x2001911533bb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1373 : W := mkw 0x0002040082040200 0x0000810020810080 0xc5de040fc3fe0301 0x31778103f0ff80c0

def z1374 : W := mkw 0x0009112000110848 0x0002444800044212 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1375 : W := mkw 0x919fc6dfebffc3b0 0x6467f1b7fafff0ec 0xf7ffc7ffffffe3fd 0xfdfff1fffffff8ff

def z1376 : W := mkw 0x108b868ec3738120 0x0422e1a3b0dce048 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1377 : W := mkw 0x07ffeedbbb800000 0x01fffbb6eee00000 0xd71e447fffc00000 0x35c7911ffff00000

def z1378 : W := mkw 0xa5b64655eeee6314 0xa96d91957bbb98c5 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1379 : W := mkw 0xa1164455eeee63b4 0xe84591157bbb98ed 0xd7fe447ffffe63fd 0xf5ff911fffff98ff

def z1380 : W := mkw 0x21164455eeaa6014 0x884591157baa9805 0xd7fe447ffffe601c 0x75ff911fffff9807

def z1381 : W := mkw 0x20146005642a7000 0x08051801590a9c00 0xdefe780ffc3e7c02 0x37bf9e03ff0f9f00

def z1382 : W := mkw 0x892215708ac40b5c 0xa248855c22b102d7 0x0100047003c0031d 0x4040011c00f000c7

def z1383 : W := mkw 0xf1d0889fffe2a524 0xfc742227fff8a949 0x0700000fffc00000 0x01c00003fff00000

def z1384 : W := mkw 0x0d7f7761201d5ad8 0x035fddd8480756b6 0xf8fffff0003fffff 0xfe3ffffc000fffff

def z1385 : W := mkw 0x07fffffbbb808020 0x01fffffeeee02008 0xff1fffffffc180e0 0xbfc7fffffff06038

def z1386 : W := mkw 0x908b8e8ed37783a0 0x6422e3a3b4dde0e8 0xffdfff8fffff83e1 0xbff7ffe3ffffe0f8

def z1387 : W := mkw 0x908b8e8ed37787a0 0x6422e3a3b4dde1e8 0xeddfbf8fc3ff9fe3 0xbb77efe3f0ffe7f8

def z1388 : W := mkw 0x01164451aa800000 0x004591146aa00000 0xd7be447fffe0631d 0x75ef911ffff818c7

def z1389 : W := mkw 0xa8000004447ffffd 0xaa000001111fffff 0x00e00000003fffff 0xc0380000000fffff

def z1390 : W := mkw 0x0f767d71ba8c5a58 0x03dd9f5c6ea31696 0xdffe7c7ffffe7f1f 0x77ff9f1fffff9fc7

def z1391 : W := mkw 0x07fdfbfbbb800000 0x01ff7efeeee00000 0x3f01fbffffc00000 0x0fc07efffff00000

def z1392 : W := mkw 0xa1144015eeea6104 0xa84510057bba9841 0xd7fe447ffffe631d 0x75ff911fffff98c7

def z1393 : W := mkw 0x900b848ec3778320 0x2402e123b0dde0c8 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1394 : W := mkw 0x07d4c89bbb800000 0x01f53226eee00000 0xd71e400fffc00000 0x35c79003fff00000

def z1395 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0xffbfffffffe1fc02 0x3feffffffff87f00

def z1396 : W := mkw 0x07fffffbbb800000 0x01fffffeeee00000 0x470e07ffffc00000 0x11c381fffff00000

def z1397 : W := mkw 0x80020484c3660320 0x2000812130d980c8 0xc5de078fc3fe03e1 0xb17781e3f0ff80f8

def z1398 : W := mkw 0x900b860ec2778380 0x2402e183b09de0e0 0xe5df878fc3ff83e1 0xb977e1e3f0ffe0f8

def z1399 : W := mkw 0x800000044466af6d 0x200000011119abdb 0x00e00000003fffff 0xc0380000000fffff

def z1400 : W := mkw 0x80020604c2660380 0x20008181309980e0 0xc5de078fc3fe03e1 0xb17781e3f0ff80f8

def z1401 : W := mkw 0x0ffffffbbb800858 0x03fffffeeee00216 0xff1fffffffc0001c 0x7fc7fffffff00007

def z1402 : W := mkw 0xf0000004447bf504 0xbc000001111efd41 0x00e00000003ffc02 0x00380000000fff00

def z1403 : W := mkw 0x0ffffffbbb9d5290 0x03fffffeeee754a4 0xfffffffffffe631d 0x7fffffffffff98c7

def z1404 : W := mkw 0xe0000004446e7714 0xb8000001111b9dc5 0x00e00000003e7f1f 0x40380000000f9fc7

def z1405 : W := mkw 0x87a217f08bc40bed 0x61e885fc22f102fb 0x010007f003c003fd 0xc04001fc00f000ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z7,z4,z8,z5,z6]),(0,[z1,z2,z3,z9,z10,z5,z6])],[(0,[z1,z2,z3,z4,z11,z5,z6]),(0,[z1,z2,z3,z12,z4,z5,z6]),(0,[z1,z2,z13,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z15,z6]),(0,[z16,z1,z3,z17,z4,z5,z6]),(0,[z1,z2,z3,z18,z4,z5,z6])],[(1,[z1,z2,z3,z19,z4,z6]),(0,[z1,z3,z20,z4,z5,z6,z21]),(0,[z1,z13,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z24,z5,z6])],[(0,[z25,z1,z2,z3,z4,z5,z6]),(1,[z26,z27,z3,z4,z5,z6]),(0,[z28,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z29,z30,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z32,z4,z5,z6]),(1,[z33,z1,z3,z4,z34,z6]),(0,[z35,z1,z2,z3,z4,z5,z6])],[(0,[z1,z36,z2,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z38,z4,z5,z6]),(0,[z1,z2,z3,z4,z39,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z40]),(0,[z1,z2,z3,z4,z41,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z42]),(0,[z1,z2,z3,z43,z29,z5,z6])],[(0,[z1,z2,z3,z4,z44,z5,z6]),(0,[z45,z1,z2,z3,z4,z5,z6]),(0,[z26,z16,z1,z3,z4,z5,z6]),(0,[z46,z1,z2,z3,z47,z5,z6]),(0,[z1,z2,z48,z3,z4,z5,z6]),(0,[z49,z1,z50,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z51,z6]),(0,[z1,z2,z3,z52,z4,z5,z6]),(0,[z53,z16,z1,z3,z4,z5,z6])],[(0,[z1,z54,z3,z4,z5,z6,z55]),(0,[z16,z1,z3,z4,z5,z56,z6]),(0,[z1,z2,z3,z4,z57,z5,z6]),(0,[z1,z2,z3,z58,z4,z5,z6]),(0,[z1,z2,z4,z59,z5,z60,z6]),(0,[z1,z2,z4,z5,z56,z6,z61]),(0,[z1,z2,z3,z4,z62,z5,z6])]],
   [[(0,[z63,z1,z2,z3,z47,z5,z6]),(0,[z16,z1,z3,z4,z64,z5,z6]),(0,[z2,z3,z4,z5,z6,z65,z61]),(0,[z1,z2,z3,z4,z5,z6,z66])],[(0,[z67,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z68,z6]),(0,[z1,z2,z3,z4,z5,z6,z69]),(0,[z1,z2,z3,z9,z29,z5,z6])],[(0,[z16,z49,z1,z3,z4,z5,z6]),(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z16,z1,z3,z71,z4,z5,z6]),(0,[z1,z3,z72,z4,z5,z22,z6]),(0,[z1,z73,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z74]),(0,[z1,z2,z3,z4,z75,z5,z6]),(0,[z1,z2,z3,z4,z5,z76,z6]),(0,[z77,z1,z2,z4,z78,z5,z6]),(1,[z1,z2,z3,z79,z5,z6]),(0,[z1,z2,z3,z80,z4,z5,z6])],[(1,[z81,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z82,z4,z5,z6])],[(0,[z83,z67,z1,z3,z4,z5,z6]),(1,[z1,z2,z3,z84,z4,z5]),(0,[z1,z2,z3,z4,z85,z5,z6]),(0,[z1,z2,z3,z4,z5,z86,z6]),(1,[z1,z3,z4,z5,z6,z87]),(0,[z1,z2,z3,z4,z5,z6,z88]),(0,[z1,z2,z3,z4,z30,z5,z6])],[(1,[z1,z89,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z90,z5,z6]),(0,[z1,z50,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z91])],[(0,[z1,z2,z3,z92,z4,z5,z6]),(1,[z93,z1,z20,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z94,z6]),(0,[z1,z95,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z42]),(0,[z96,z1,z97,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z98]),(0,[z1,z99,z2,z3,z4,z5,z6]),(0,[z83,z1,z2,z3,z7,z5,z6]),(0,[z33,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z100,z4,z5,z6]),(0,[z101,z16,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z102,z4,z5,z6])],[(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z104,z6]),(0,[z1,z105,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z106,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z109]),(0,[z1,z2,z105,z3,z4,z5,z6])],[(0,[z96,z1,z50,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z22,z6]),(0,[z110,z1,z2,z4,z64,z5,z6]),(0,[z1,z2,z3,z4,z111,z5,z6])],[(0,[z1,z3,z20,z4,z5,z112,z6]),(0,[z83,z16,z1,z3,z4,z5,z6]),(0,[z1,z3,z10,z4,z5,z22,z6]),(0,[z1,z2,z105,z3,z4,z5,z61]),(0,[z1,z2,z3,z4,z5,z6,z113])],[(0,[z26,z1,z3,z20,z4,z5,z6]),(0,[z1,z27,z2,z114,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z6,z116]),(0,[z117,z1,z2,z3,z4,z5,z6]),(1,[z1,z118,z3,z4,z5,z6])],[(0,[z1,z2,z119,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z120,z6])],[(0,[z1,z2,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z121,z6]),(0,[z122,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z123,z6])],[(0,[z26,z1,z3,z7,z4,z5,z6]),(0,[z1,z2,z3,z47,z5,z6,z124]),(0,[z16,z1,z3,z4,z5,z51,z6]),(0,[z1,z2,z3,z4,z5,z6,z125]),(0,[z1,z2,z3,z43,z5,z6,z124]),(0,[z1,z2,z3,z126,z17,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z123,z5,z6])],[(0,[z127,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z4,z5,z6]),(0,[z1,z128,z3,z4,z5,z22,z6]),(0,[z1,z2,z129,z3,z9,z5,z6]),(1,[z130,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z66,z21])],[(0,[z131,z1,z2,z132,z4,z5,z6]),(0,[z131,z2,z3,z133,z4,z5,z6]),(0,[z2,z3,z4,z5,z51,z6,z55]),(0,[z1,z2,z3,z4,z134,z5,z6]),(0,[z1,z2,z3,z135,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z136]),(0,[z137,z1,z2,z3,z4,z5,z6]),(0,[z138,z1,z2,z3,z4,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z140,z5,z6]),(0,[z1,z50,z3,z4,z5,z6,z124])],[(0,[z16,z1,z13,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z141]),(0,[z101,z1,z3,z4,z5,z22,z6])],[(0,[z16,z67,z1,z3,z4,z5,z6]),(0,[z131,z1,z2,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z24,z5,z6]),(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z143,z5,z6]),(1,[z144,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z145,z5,z6]),(0,[z1,z2,z3,z4,z112,z6,z124]),(0,[z33,z1,z3,z20,z4,z5,z6])],[(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z147])]],
   [[(1,[z148,z1,z2,z3,z5,z6])],[(0,[z46,z63,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z149,z4,z5,z6]),(0,[z83,z1,z3,z20,z4,z5,z6]),(0,[z150,z16,z1,z3,z4,z5,z6]),(0,[z151,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z10,z152,z4,z5,z6]),(0,[z1,z2,z3,z126,z153,z5,z6]),(0,[z1,z2,z3,z154,z4,z5,z6])],[(0,[z1,z2,z155,z3,z4,z5,z6]),(1,[z1,z2,z156,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z46,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z158]),(0,[z159,z1,z2,z3,z4,z5,z6]),(1,[z1,z160,z3,z4,z5,z6]),(1,[z1,z3,z161,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z163,z5,z6])],[(0,[z1,z164,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z165,z5,z6]),(0,[z16,z16,z1,z3,z4,z5,z6]),(0,[z31,z1,z3,z4,z5,z6,z21]),(0,[z1,z2,z3,z4,z5,z6,z166])],[(0,[z1,z2,z3,z167,z4,z5,z6]),(0,[z168,z1,z2,z3,z4,z5,z6]),(0,[z63,z1,z2,z3,z4,z5,z6]),(0,[z169,z1,z2,z4,z5,z6,z55]),(0,[z1,z170,z3,z20,z4,z5,z6]),(0,[z148,z1,z3,z20,z4,z5,z6]),(0,[z1,z3,z4,z171,z5,z22,z6]),(1,[z101,z16,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z172,z5,z6]),(0,[z1,z2,z3,z10,z4,z6,z91]),(0,[z173,z1,z2,z3,z4,z5,z6])],[(0,[z174,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z175,z5,z6]),(0,[z1,z176,z2,z3,z4,z5,z6])],[(0,[z131,z1,z177,z3,z4,z5,z6]),(1,[z1,z2,z3,z178,z5,z6]),(0,[z110,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z179,z5,z6]),(1,[z1,z2,z3,z4,z6,z91]),(0,[z1,z2,z3,z4,z180,z5,z6])],[(0,[z181,z2,z132,z3,z4,z5,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(0,[z28,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z183,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z184,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z185,z6]),(0,[z1,z3,z20,z4,z186,z5,z6]),(0,[z1,z2,z3,z4,z5,z187,z6]),(0,[z16,z1,z3,z4,z30,z5,z6]),(0,[z1,z105,z3,z188,z4,z5,z6]),(0,[z1,z2,z3,z189,z4,z5,z6])],[(0,[z131,z67,z2,z3,z4,z5,z6]),(0,[z190,z1,z2,z3,z4,z5,z6]),(1,[z1,z191,z3,z4,z5,z6]),(0,[z1,z99,z50,z3,z4,z5,z6]),(0,[z1,z3,z126,z4,z5,z22,z6]),(0,[z1,z2,z3,z192,z4,z5,z6]),(1,[z1,z2,z3,z193,z5,z6])],[(0,[z27,z2,z194,z3,z4,z5,z6]),(0,[z195,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z196,z5,z6])],[(0,[z67,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z197,z4,z78,z5]),(0,[z1,z2,z3,z198,z4,z5,z6]),(0,[z144,z2,z3,z4,z5,z6,z61])],[(0,[z199,z1,z2,z3,z4,z5,z6]),(1,[z200,z1,z2,z4,z5,z6]),(0,[z1,z201,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z202,z5,z6]),(0,[z1,z2,z3,z4,z5,z94,z6]),(0,[z1,z3,z4,z5,z34,z22,z6]),(0,[z16,z1,z105,z3,z4,z5,z6])],[(0,[z203,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z204,z5,z6]),(0,[z1,z2,z3,z205,z4,z5,z6]),(0,[z1,z3,z47,z4,z5,z22,z6]),(0,[z1,z2,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z206,z4,z5,z6]),(1,[z1,z3,z202,z20,z5,z6]),(0,[z1,z3,z20,z17,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z207,z6]),(0,[z1,z3,z43,z4,z5,z22,z6]),(0,[z1,z2,z3,z188,z4,z5,z6])],[(0,[z131,z101,z1,z2,z4,z5,z6]),(0,[z1,z2,z208,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z209,z6]),(0,[z1,z3,z4,z5,z210,z56,z6])],[(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z1,z2,z213,z3,z4,z5,z6]),(0,[z1,z3,z4,z214,z5,z112,z6]),(0,[z215,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z216,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z217,z4,z5,z6]),(0,[z1,z2,z3,z4,z218,z5,z6]),(0,[z1,z3,z4,z5,z112,z22,z6]),(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z49,z1,z2,z3,z4,z5,z51]),(0,[z1,z2,z3,z10,z4,z180,z6])],[(0,[z1,z50,z3,z4,z78,z5,z6]),(0,[z1,z2,z219,z3,z4,z5,z6]),(0,[z1,z3,z220,z20,z4,z5,z6]),(0,[z16,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z221,z6]),(0,[z1,z2,z3,z4,z5,z6,z116]),(0,[z1,z2,z3,z222,z4,z5,z6]),(0,[z101,z1,z2,z4,z5,z6,z61]),(0,[z1,z2,z3,z4,z223,z5,z6])],[(0,[z1,z2,z3,z4,z224,z5,z6]),(1,[z1,z225,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z180,z6])],[(0,[z1,z2,z3,z19,z4,z78,z6]),(0,[z1,z2,z3,z4,z5,z6,z226]),(0,[z1,z2,z3,z4,z227,z6,z124]),(0,[z1,z3,z20,z4,z5,z56,z6]),(0,[z101,z1,z2,z105,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z228])],[(0,[z1,z3,z20,z4,z64,z5,z6]),(0,[z1,z50,z3,z4,z5,z6,z229]),(0,[z16,z1,z3,z7,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z230,z6]),(1,[z16,z1,z3,z4,z5,z116]),(1,[z231,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z232])],[(0,[z1,z2,z3,z4,z5,z233,z6]),(0,[z1,z105,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z193,z5,z6])],[(0,[z131,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z234,z4,z5,z6])],[(0,[z235,z1,z2,z3,z4,z5,z6]),(0,[z49,z1,z2,z3,z4,z186,z5]),(0,[z236,z1,z2,z3,z4,z5,z6]),(1,[z70,z1,z3,z20,z4,z6]),(0,[z1,z50,z3,z4,z5,z6,z237]),(0,[z1,z3,z4,z8,z5,z22,z6]),(1,[z1,z238,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z239,z4,z5,z6]),(0,[z1,z2,z3,z4,z240,z5,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z124]),(0,[z1,z238,z2,z3,z4,z5,z6]),(0,[z1,z242,z2,z3,z4,z5,z6])],[(1,[z1,z177,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z227,z5,z6]),(0,[z1,z2,z3,z4,z5,z243,z6]),(0,[z1,z50,z3,z126,z4,z5,z6]),(0,[z244,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z245]),(0,[z1,z2,z3,z4,z5,z246,z6]),(0,[z1,z247,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z248,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z249,z6]),(0,[z81,z1,z3,z20,z4,z5,z6])],[(0,[z1,z2,z250,z3,z4,z5,z6]),(0,[z96,z33,z1,z2,z3,z4,z6]),(0,[z107,z16,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z116]),(0,[z1,z2,z3,z251,z4,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z4,z6,z124])],[(0,[z1,z2,z3,z252,z4,z5,z6]),(1,[z1,z2,z3,z197,z4,z5]),(0,[z1,z2,z3,z4,z5,z253,z6]),(0,[z1,z2,z129,z3,z64,z5,z6])],[(0,[z28,z1,z2,z3,z43,z4,z6]),(0,[z1,z3,z254,z20,z4,z5,z6]),(0,[z1,z255,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z256,z4,z5,z6])],[(0,[z1,z2,z3,z19,z4,z5,z6]),(0,[z45,z1,z3,z20,z4,z5,z6]),(0,[z16,z137,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z257,z6]),(1,[z1,z2,z3,z153,z5,z6])],[(0,[z26,z1,z27,z3,z4,z5,z6]),(1,[z131,z1,z20,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z60,z6]),(0,[z258,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z259])]],
   [[(0,[z67,z1,z50,z3,z4,z5,z6]),(0,[z1,z260,z2,z3,z4,z5,z6]),(1,[z181,z2,z3,z4,z5,z55]),(0,[z181,z16,z1,z3,z4,z5,z6]),(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z24,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z262])],[(0,[z263,z1,z2,z3,z4,z5,z6]),(0,[z1,z50,z3,z47,z4,z5,z6]),(0,[z1,z50,z3,z43,z4,z5,z6]),(0,[z1,z2,z3,z264,z4,z5,z6]),(0,[z1,z225,z170,z3,z4,z5,z6])],[(0,[z1,z2,z3,z265,z4,z5,z6]),(0,[z1,z2,z266,z3,z4,z5,z6]),(0,[z33,z1,z3,z4,z5,z22,z6]),(0,[z1,z3,z4,z5,z22,z6,z124]),(0,[z1,z160,z129,z3,z4,z5,z6]),(0,[z1,z2,z267,z3,z4,z5,z6])],[(0,[z1,z27,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z268,z6]),(1,[z101,z1,z2,z4,z5,z61]),(1,[z139,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z29,z78,z5,z6]),(0,[z1,z2,z269,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z270,z6]),(0,[z33,z1,z3,z4,z5,z34,z6]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z272,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z273,z124]),(0,[z1,z2,z3,z4,z186,z24,z6])],[(0,[z1,z2,z3,z4,z5,z274,z6]),(0,[z1,z2,z3,z4,z5,z6,z275]),(0,[z1,z50,z3,z9,z4,z5,z6]),(0,[z1,z2,z3,z276,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z273])],[(0,[z1,z2,z3,z4,z5,z277,z6]),(1,[z1,z2,z3,z4,z278,z6]),(1,[z1,z97,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z279,z6]),(0,[z280,z1,z2,z3,z4,z5,z6])],[(0,[z281,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z282,z5,z6]),(0,[z1,z2,z3,z283,z4,z5,z6])]],
   [[(0,[z1,z170,z3,z4,z5,z22,z6]),(0,[z1,z3,z4,z186,z5,z22,z6]),(0,[z101,z1,z2,z3,z4,z5,z56]),(0,[z231,z1,z3,z4,z5,z6,z124]),(0,[z1,z2,z3,z152,z4,z5,z6]),(0,[z1,z284,z3,z10,z4,z5,z6])],[(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z26,z33,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z286,z5,z6]),(1,[z1,z50,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z24,z5,z6]),(0,[z1,z2,z3,z4,z287,z5,z6]),(0,[z1,z2,z3,z17,z4,z24,z6])],[(0,[z1,z2,z3,z4,z5,z288,z6]),(0,[z1,z2,z289,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z290,z6]),(0,[z1,z3,z4,z291,z5,z22,z6]),(0,[z1,z2,z3,z292,z4,z5,z6]),(0,[z1,z2,z3,z161,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z293])],[(0,[z131,z1,z2,z20,z4,z5,z6]),(1,[z110,z1,z2,z64,z5,z6])],[(0,[z1,z2,z3,z294,z4,z5,z6]),(0,[z46,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z295,z4,z5,z6]),(0,[z1,z3,z20,z38,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z6,z116]),(0,[z1,z2,z3,z296,z4,z5,z6])],[(0,[z1,z194,z3,z20,z4,z5,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z6,z55]),(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z299,z4,z5,z6]),(0,[z16,z1,z2,z3,z4,z5,z116])],[(0,[z1,z50,z194,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z78,z5,z6]),(0,[z181,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z299,z4,z64,z5,z6]),(0,[z300,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z301,z5,z6]),(0,[z1,z2,z3,z10,z4,z5,z21])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z302]),(0,[z235,z1,z50,z3,z4,z5,z6]),(0,[z110,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z303,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z304,z6]),(0,[z1,z305,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z229]),(0,[z1,z2,z3,z4,z306,z5,z6])],[(0,[z1,z2,z3,z220,z20,z4,z5]),(0,[z1,z50,z170,z3,z4,z5,z6]),(0,[z1,z2,z307,z3,z4,z5,z6]),(0,[z1,z160,z2,z3,z4,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z29,z4,z6,z124])],[(0,[z1,z2,z3,z4,z5,z6,z309]),(0,[z1,z2,z3,z4,z5,z6,z310]),(0,[z16,z1,z3,z4,z5,z6,z124]),(0,[z96,z1,z311,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z312,z6]),(0,[z1,z2,z3,z4,z5,z6,z313]),(0,[z1,z2,z3,z4,z314,z5,z112]),(0,[z93,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z30,z5,z6]),(0,[z1,z50,z3,z10,z4,z5,z6]),(0,[z1,z2,z3,z72,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z237])],[(0,[z1,z2,z3,z315,z4,z5,z6])],[(0,[z316,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z227,z5,z6]),(0,[z1,z2,z317,z3,z4,z5,z6]),(0,[z83,z33,z1,z3,z4,z5,z6]),(0,[z199,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z318,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z5,z6])],[(0,[z319,z1,z2,z3,z4,z5,z6]),(1,[z83,z1,z3,z171,z5,z6]),(0,[z320,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z321,z4,z5,z6]),(0,[z1,z322,z3,z4,z78,z5,z6]),(0,[z1,z50,z3,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z323,z5,z6]),(0,[z1,z2,z3,z324,z4,z5,z6]),(0,[z1,z2,z3,z325,z4,z5,z6]),(0,[z1,z3,z18,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z326]),(0,[z1,z170,z3,z161,z4,z5,z6]),(0,[z327,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z328]),(0,[z1,z2,z3,z4,z186,z5,z237])],[(0,[z181,z131,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z29,z47,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z329]),(0,[z330,z1,z2,z3,z4,z5,z6]),(1,[z16,z1,z3,z4,z5,z22]),(0,[z1,z255,z2,z3,z4,z5,z116]),(0,[z1,z2,z3,z4,z123,z6,z61])],[(0,[z46,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z331,z3,z4,z5,z6]),(1,[z70,z1,z2,z3,z4,z6]),(0,[z332,z1,z2,z3,z4,z5,z6]),(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z87,z61]),(0,[z1,z2,z3,z4,z5,z6,z334]),(0,[z1,z2,z3,z335,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(1,[z2,z3,z254,z4,z5,z6]),(0,[z1,z99,z2,z3,z171,z5,z6]),(0,[z1,z2,z3,z336,z4,z5,z6])],[(0,[z16,z1,z27,z3,z4,z5,z6]),(0,[z63,z1,z3,z20,z4,z5,z6]),(0,[z337,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z129,z3,z30,z5,z6]),(0,[z1,z2,z3,z4,z5,z60,z6]),(0,[z1,z2,z3,z338,z4,z5,z6]),(0,[z1,z2,z3,z339,z4,z5,z6]),(0,[z1,z2,z340,z3,z4,z5,z6])],[(0,[z341,z1,z3,z4,z5,z22,z6]),(0,[z342,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z343,z5,z6]),(1,[z1,z2,z3,z4,z186,z237])],[(0,[z131,z96,z1,z2,z4,z5,z6]),(0,[z1,z344,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z47,z4,z5,z6]),(0,[z28,z1,z50,z3,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z346,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z237]),(0,[z110,z1,z2,z3,z299,z5,z6]),(0,[z1,z2,z3,z347,z4,z5,z6]),(0,[z1,z2,z3,z43,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z124])],[(0,[z1,z2,z3,z197,z4,z5,z6]),(0,[z1,z348,z50,z3,z4,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z350,z2,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z271,z5,z6])]],
   [[(0,[z1,z3,z4,z227,z5,z22,z6]),(0,[z1,z2,z3,z4,z351,z5,z6]),(0,[z1,z50,z3,z4,z5,z22,z6]),(0,[z352,z1,z2,z3,z4,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z354,z5,z6])],[(0,[z355,z1,z3,z20,z4,z5,z6]),(0,[z101,z355,z1,z2,z4,z5,z6]),(0,[z1,z50,z3,z356,z4,z5,z6]),(0,[z1,z357,z3,z4,z5,z22,z6]),(0,[z1,z255,z3,z4,z5,z22,z6]),(0,[z358,z1,z3,z4,z5,z22,z6]),(0,[z1,z129,z3,z23,z4,z5,z6])],[(0,[z1,z2,z359,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z34,z6]),(0,[z1,z2,z360,z3,z4,z5,z6]),(0,[z1,z118,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z4,z5,z6])],[(0,[z46,z1,z2,z3,z4,z361,z6]),(1,[z1,z2,z3,z4,z314,z5])],[(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z355,z1,z2,z133,z4,z5,z6]),(0,[z46,z1,z2,z3,z43,z5,z6]),(0,[z1,z2,z3,z363,z4,z5,z6]),(0,[z1,z2,z364,z3,z4,z5,z6]),(0,[z365,z1,z2,z3,z4,z5,z6]),(0,[z1,z366,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z367,z4,z5,z6])],[(0,[z368,z1,z2,z3,z4,z5,z6]),(1,[z341,z2,z3,z4,z112,z6]),(1,[z1,z54,z3,z4,z5,z6]),(0,[z1,z2,z3,z369,z4,z5,z6]),(0,[z370,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z114,z3,z4,z5,z6]),(0,[z1,z371,z2,z3,z4,z5,z6]),(0,[z63,z1,z2,z3,z43,z5,z6]),(0,[z96,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z129,z299,z4,z5,z6])],[(0,[z355,z1,z2,z13,z4,z5,z6]),(0,[z355,z1,z2,z4,z59,z5,z6]),(1,[z261,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z30,z5,z6,z21]),(0,[z1,z372,z2,z3,z4,z5,z6])]],
   [[(0,[z181,z1,z2,z3,z9,z4,z5]),(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z374]),(0,[z1,z2,z3,z375,z4,z5,z6])],[(0,[z26,z1,z194,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z376]),(0,[z96,z1,z2,z3,z17,z4,z6]),(0,[z1,z2,z3,z4,z377,z5,z6])],[(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z214,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z55]),(0,[z1,z305,z50,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z171,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z380])],[(0,[z1,z2,z194,z3,z4,z5,z6]),(0,[z1,z132,z3,z20,z4,z5,z6]),(1,[z1,z3,z381,z4,z5,z6]),(1,[z1,z2,z3,z382,z5,z6]),(0,[z1,z2,z3,z383,z4,z5,z6])],[(1,[z355,z1,z20,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z147]),(0,[z96,z1,z2,z3,z4,z186,z6])],[(0,[z1,z2,z3,z384,z4,z5,z6]),(0,[z131,z2,z3,z4,z5,z51,z6]),(0,[z46,z1,z2,z3,z9,z5,z6]),(0,[z46,z1,z2,z3,z30,z5,z6]),(0,[z385,z1,z2,z3,z4,z5,z6]),(0,[z93,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z386,z4,z5,z6]),(0,[z96,z1,z2,z4,z5,z60,z6]),(0,[z1,z225,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z387,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z388]),(0,[z1,z389,z2,z3,z4,z5,z6]),(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z391,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z392,z5,z6]),(0,[z1,z393,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z394,z5,z6]),(0,[z16,z1,z3,z4,z5,z6,z237]),(0,[z1,z2,z170,z3,z4,z5,z6]),(0,[z1,z2,z3,z193,z5,z6,z61]),(1,[z1,z2,z3,z347,z4,z6])]],
   [[(0,[z1,z2,z3,z239,z4,z78,z6]),(0,[z1,z2,z3,z4,z395,z5,z6]),(0,[z319,z1,z50,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z396,z6]),(0,[z110,z1,z99,z2,z3,z5,z6]),(0,[z1,z2,z170,z3,z4,z60,z6]),(0,[z1,z397,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z10,z4,z30,z5])],[(0,[z1,z194,z3,z4,z5,z22,z6]),(0,[z16,z1,z3,z4,z227,z5,z6]),(0,[z16,z1,z3,z126,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z398,z6]),(0,[z1,z2,z170,z3,z4,z59,z6]),(0,[z1,z2,z3,z10,z4,z5,z6])],[(0,[z1,z2,z399,z3,z4,z5,z6]),(0,[z16,z1,z2,z3,z4,z5,z22]),(1,[z96,z1,z2,z4,z60,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z43,z4,z6]),(0,[z1,z2,z3,z4,z24,z112,z6]),(0,[z28,z1,z2,z3,z4,z227,z6]),(0,[z1,z3,z4,z5,z22,z6,z376]),(0,[z1,z2,z3,z4,z400,z5,z6])],[(0,[z1,z2,z3,z4,z401,z5,z6]),(1,[z77,z1,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z55]),(0,[z402,z1,z2,z3,z4,z5,z6]),(0,[z96,z1,z3,z20,z4,z5,z6]),(0,[z1,z3,z20,z4,z5,z207,z6]),(0,[z1,z3,z20,z4,z5,z210,z6]),(1,[z1,z2,z3,z403,z4,z6]),(0,[z1,z2,z3,z4,z5,z404,z6])],[(0,[z405,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z29,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z406]),(0,[z83,z1,z2,z129,z3,z5,z6]),(1,[z1,z284,z3,z4,z5,z6])],[(1,[z131,z2,z133,z4,z5,z6]),(0,[z1,z2,z3,z4,z382,z5,z6]),(0,[z1,z407,z2,z3,z4,z5,z6]),(1,[z1,z50,z20,z4,z5,z6]),(0,[z1,z3,z20,z4,z408,z5,z6]),(0,[z16,z1,z3,z4,z5,z60,z6]),(0,[z110,z1,z73,z3,z4,z5,z6]),(0,[z409,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z10,z4,z5]),(0,[z261,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z411,z5,z6]),(0,[z16,z1,z412,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z87]),(0,[z413,z1,z2,z3,z4,z5,z6])],[(0,[z16,z1,z3,z47,z4,z5,z6]),(0,[z70,z1,z2,z3,z20,z4,z6]),(0,[z33,z1,z50,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z346,z5,z6]),(0,[z16,z1,z3,z43,z4,z5,z6]),(0,[z96,z1,z2,z170,z4,z5,z6]),(0,[z1,z2,z3,z414,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z415]),(0,[z1,z2,z3,z403,z4,z5,z6]),(0,[z1,z99,z2,z3,z7,z5,z6]),(0,[z1,z2,z3,z4,z416,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z417]),(0,[z1,z2,z3,z4,z418,z5,z6])],[(0,[z67,z2,z132,z3,z4,z5,z6]),(0,[z26,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z419,z6]),(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z420,z4,z5,z6]),(1,[z1,z357,z3,z4,z8,z6]),(0,[z16,z1,z142,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z6,z124]),(0,[z1,z2,z3,z421,z4,z5,z6])],[(0,[z131,z27,z2,z3,z4,z5,z6]),(1,[z1,z2,z114,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z422,z6]),(0,[z1,z3,z4,z8,z5,z34,z6])],[(0,[z1,z2,z3,z4,z5,z6,z423]),(0,[z1,z2,z424,z3,z4,z5,z6]),(0,[z16,z1,z3,z9,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z425,z6]),(0,[z101,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z29,z24,z6])],[(1,[z1,z3,z403,z20,z4,z6]),(0,[z1,z2,z3,z356,z4,z5,z6]),(0,[z1,z255,z2,z3,z4,z5,z22]),(0,[z1,z3,z4,z39,z5,z22,z6]),(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z427,z6])],[(0,[z428,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z6,z61]),(0,[z1,z2,z3,z4,z5,z34,z6]),(0,[z1,z2,z3,z4,z429,z5,z6]),(1,[z1,z430,z3,z4,z5,z6]),(0,[z101,z1,z2,z3,z4,z5,z61]),(0,[z1,z2,z3,z431,z4,z5,z6]),(0,[z1,z2,z3,z4,z432,z5,z6])]],
   [[(0,[z1,z344,z132,z3,z4,z5,z6]),(0,[z1,z3,z4,z78,z5,z22,z6]),(0,[z49,z2,z3,z4,z5,z51,z6]),(0,[z16,z1,z3,z369,z4,z5,z6]),(0,[z1,z3,z299,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z433,z5,z6])],[(0,[z46,z2,z3,z4,z78,z5,z6]),(0,[z2,z3,z4,z227,z5,z112,z6]),(0,[z373,z1,z50,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z186,z5,z6]),(0,[z1,z3,z17,z4,z5,z22,z6])],[(0,[z1,z434,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z239,z4,z6]),(0,[z1,z2,z3,z435,z4,z5,z6]),(1,[z1,z2,z4,z5,z249,z6]),(0,[z93,z1,z2,z20,z4,z5,z6]),(0,[z1,z50,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z436,z5,z6])],[(0,[z1,z2,z3,z437,z4,z5,z6]),(0,[z1,z357,z3,z4,z8,z5,z6]),(0,[z101,z1,z255,z2,z3,z4,z5]),(0,[z1,z2,z3,z438,z4,z5,z6]),(0,[z1,z2,z3,z439,z4,z5,z6]),(0,[z1,z2,z3,z9,z4,z5,z21]),(1,[z1,z3,z440,z4,z5,z6]),(0,[z1,z2,z3,z126,z17,z4,z6]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z1,z2,z3,z442,z4,z5,z6])],[(0,[z1,z2,z3,z4,z443,z5,z6]),(0,[z1,z2,z3,z444,z4,z5,z6]),(0,[z1,z2,z445,z3,z4,z5,z6])],[(0,[z446,z1,z2,z3,z4,z5,z6]),(0,[z355,z1,z3,z4,z5,z22,z6]),(1,[z1,z2,z3,z447,z5,z6]),(0,[z16,z1,z3,z4,z5,z6,z55]),(0,[z70,z1,z3,z20,z4,z5,z6])],[(0,[z16,z1,z194,z3,z4,z5,z6]),(0,[z16,z28,z1,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z5,z51,z6]),(0,[z33,z1,z357,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z186,z6])],[(0,[z1,z2,z3,z4,z5,z448,z6]),(0,[z1,z2,z3,z4,z171,z5,z6]),(0,[z1,z3,z4,z59,z5,z22,z6]),(0,[z1,z3,z4,z5,z22,z22,z6]),(1,[z2,z3,z4,z5,z6,z65]),(0,[z1,z2,z3,z153,z4,z5,z6])]],
   [[(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z83,z1,z3,z4,z5,z22,z6]),(0,[z1,z3,z449,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z450])],[(0,[z181,z49,z2,z3,z4,z5,z6]),(0,[z1,z50,z451,z3,z4,z5,z6]),(0,[z1,z348,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z30,z5,z22,z6]),(0,[z101,z1,z430,z3,z4,z5,z6])],[(0,[z131,z16,z1,z3,z4,z5,z6]),(0,[z16,z1,z170,z3,z4,z5,z6]),(0,[z1,z3,z9,z4,z5,z22,z6]),(1,[z1,z311,z3,z4,z5,z6]),(0,[z1,z452,z2,z3,z4,z5,z6])],[(0,[z1,z453,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z454,z6]),(0,[z1,z99,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z455]),(0,[z456,z1,z2,z3,z4,z5,z6])],[(0,[z1,z50,z3,z133,z4,z5,z6]),(0,[z457,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z458,z4,z5,z6]),(0,[z16,z1,z3,z10,z4,z5,z6])],[(0,[z2,z132,z3,z133,z4,z5,z6]),(1,[z1,z2,z3,z459,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z460])],[(0,[z461,z1,z2,z3,z4,z5,z6]),(0,[z462,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z463]),(0,[z110,z83,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z1,z99,z3,z7,z4,z5,z6]),(0,[z465,z1,z2,z3,z4,z5,z6])],[(0,[z1,z132,z3,z4,z5,z22,z6]),(0,[z1,z50,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z466])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z467]),(0,[z1,z2,z3,z4,z5,z6,z468]),(0,[z1,z2,z3,z4,z5,z6,z469]),(0,[z16,z1,z3,z29,z4,z5,z6])],[(0,[z1,z2,z3,z470,z4,z5,z6]),(0,[z181,z2,z3,z4,z5,z6,z55]),(0,[z168,z16,z1,z3,z4,z5,z6])],[(0,[z471,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z472,z5,z6]),(0,[z1,z2,z3,z4,z214,z5,z6]),(0,[z49,z1,z2,z3,z10,z4,z5]),(0,[z473,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z220,z4,z5,z6]),(0,[z83,z1,z3,z4,z171,z5,z6]),(1,[z1,z2,z3,z43,z6,z124])],[(0,[z1,z2,z3,z4,z5,z474,z6]),(0,[z1,z2,z3,z4,z475,z5,z6]),(0,[z1,z2,z3,z381,z4,z5,z6]),(0,[z1,z2,z3,z4,z476,z5,z6])],[(0,[z1,z2,z3,z4,z5,z477,z6]),(0,[z478,z1,z2,z3,z4,z5,z6]),(0,[z341,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z479,z5,z6]),(0,[z1,z2,z191,z3,z4,z5,z6]),(0,[z1,z2,z3,z254,z4,z5,z6]),(1,[z1,z2,z3,z220,z4,z5]),(0,[z110,z1,z2,z129,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z480])],[(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z78,z5,z6]),(0,[z341,z1,z2,z3,z29,z4,z6]),(0,[z1,z451,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z482,z5,z6])],[(0,[z16,z63,z1,z3,z4,z5,z6]),(0,[z101,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z483,z6]),(0,[z16,z1,z255,z3,z4,z5,z6]),(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z484,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z314,z5,z6]),(0,[z1,z50,z50,z3,z4,z5,z6]),(1,[z1,z3,z23,z4,z5,z6]),(0,[z130,z1,z3,z4,z5,z6,z61]),(0,[z1,z2,z3,z4,z186,z6,z237])]],
   [[(0,[z131,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z202,z20,z5,z6]),(0,[z1,z357,z50,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z22,z6]),(0,[z96,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z485,z4,z5,z6])],[(1,[z63,z2,z3,z47,z5,z6]),(0,[z1,z2,z3,z486,z4,z5,z6]),(0,[z1,z2,z3,z4,z278,z5,z6]),(0,[z53,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z3,z20,z4,z5,z6,z310]),(0,[z16,z1,z3,z4,z5,z34,z6]),(1,[z1,z73,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z131,z1,z2,z133,z4,z5,z6]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z217,z4,z5,z6]),(0,[z341,z2,z3,z4,z5,z112,z6]),(0,[z1,z3,z20,z4,z5,z6,z237]),(0,[z1,z13,z3,z20,z4,z5,z6]),(1,[z1,z99,z3,z7,z5,z6]),(0,[z1,z3,z7,z4,z5,z22,z6]),(0,[z1,z2,z3,z488,z4,z5,z6]),(0,[z1,z2,z3,z4,z489,z5,z6]),(0,[z1,z2,z3,z24,z5,z6,z124])],[(0,[z1,z2,z3,z4,z5,z361,z6]),(1,[z1,z2,z3,z490,z5,z6]),(0,[z1,z2,z3,z202,z4,z5,z6]),(0,[z1,z2,z3,z491,z4,z5,z6]),(0,[z33,z1,z2,z170,z3,z4,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z170,z3,z17,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z61])],[(0,[z26,z1,z3,z4,z8,z5,z6]),(1,[z355,z2,z132,z4,z5,z6]),(0,[z1,z3,z20,z4,z227,z5,z6]),(0,[z1,z3,z20,z126,z4,z5,z6]),(1,[z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z493,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z66])],[(0,[z131,z1,z2,z13,z4,z5,z6]),(0,[z131,z1,z2,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z494]),(0,[z1,z50,z3,z4,z5,z6,z21]),(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z496,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z21]),(0,[z1,z2,z3,z4,z186,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z497]),(0,[z498,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z499,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z347,z4,z6,z61]),(0,[z1,z2,z500,z3,z4,z5,z6])]],
   [[(0,[z501,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z502,z4,z5,z6]),(0,[z355,z1,z2,z132,z4,z5,z6]),(0,[z1,z50,z132,z3,z4,z5,z6]),(0,[z1,z2,z3,z503,z4,z78,z5]),(0,[z1,z2,z3,z504,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z505,z6]),(0,[z1,z3,z20,z20,z4,z5,z6]),(0,[z1,z2,z3,z506,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z507,z6]),(0,[z1,z2,z3,z508,z4,z5,z6])],[(0,[z1,z2,z3,z509,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z329]),(0,[z1,z2,z3,z4,z291,z5,z6]),(0,[z1,z2,z3,z510,z4,z5,z6]),(0,[z511,z1,z2,z3,z4,z5,z6])],[(0,[z67,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z512,z3,z4,z5,z6]),(0,[z46,z1,z2,z3,z4,z513,z6]),(0,[z28,z1,z2,z3,z29,z4,z6]),(0,[z16,z1,z3,z4,z171,z5,z6]),(0,[z1,z2,z3,z4,z514,z5,z6]),(0,[z1,z2,z3,z515,z4,z5,z6])],[(0,[z1,z2,z3,z516,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z55]),(0,[z1,z3,z20,z7,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(1,[z16,z1,z105,z3,z4,z5])],[(0,[z1,z517,z2,z3,z4,z5,z6]),(0,[z1,z2,z177,z3,z4,z5,z6]),(0,[z1,z2,z518,z3,z4,z5,z6]),(0,[z1,z453,z50,z3,z4,z5,z6]),(0,[z519,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z4,z30,z5])],[(0,[z26,z67,z2,z3,z4,z5,z6]),(0,[z67,z1,z3,z7,z4,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z46,z1,z2,z3,z24,z5,z6]),(0,[z1,z322,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z47,z4,z5,z6]),(0,[z1,z3,z20,z43,z4,z5,z6]),(0,[z148,z1,z2,z3,z20,z5,z6])],[(0,[z1,z2,z4,z5,z6,z329,z55]),(1,[z81,z1,z3,z20,z4,z5]),(0,[z1,z2,z3,z403,z20,z4,z6]),(0,[z1,z50,z3,z299,z4,z5,z6]),(0,[z83,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z61]),(0,[z1,z521,z2,z3,z4,z5,z6])],[(0,[z355,z1,z2,z4,z5,z56,z6]),(0,[z63,z1,z2,z3,z24,z5,z6]),(0,[z1,z2,z3,z522,z4,z5,z6]),(0,[z83,z1,z99,z3,z4,z5,z6]),(0,[z1,z2,z523,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z524,z5,z6])]],
   [[(0,[z1,z2,z3,z525,z4,z5,z6]),(0,[z1,z526,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z527,z5,z6]),(0,[z1,z3,z4,z5,z104,z6,z55]),(0,[z1,z2,z3,z4,z490,z5,z6]),(0,[z1,z2,z3,z4,z278,z6,z55]),(1,[z1,z528,z3,z4,z5,z6])],[(0,[z1,z2,z3,z133,z4,z5,z6]),(0,[z341,z1,z2,z3,z4,z227,z6]),(0,[z148,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z529,z4,z5,z6]),(0,[z1,z2,z3,z530,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z1,z27,z3,z4,z5,z22,z6]),(0,[z532,z1,z2,z3,z4,z5,z6]),(0,[z261,z2,z3,z20,z4,z5,z6]),(0,[z83,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z533,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z186,z5])],[(0,[z534,z1,z2,z3,z4,z5,z6]),(0,[z49,z1,z3,z20,z4,z5,z6]),(1,[z1,z3,z20,z4,z5,z6]),(0,[z231,z1,z2,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6]),(0,[z1,z2,z3,z4,z5,z536,z6]),(0,[z1,z50,z2,z20,z4,z5,z6]),(0,[z258,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z59,z5,z6])],[(0,[z1,z132,z3,z217,z4,z5,z6]),(0,[z1,z2,z3,z4,z537,z5,z6]),(0,[z1,z2,z3,z4,z5,z538,z6]),(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z540,z1,z2,z3,z4,z5,z6])],[(1,[z1,z344,z3,z4,z5,z6]),(0,[z1,z541,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z1,z543,z2,z3,z4,z5,z6]),(0,[z1,z544,z2,z3,z4,z5,z6])],[(0,[z1,z50,z3,z4,z5,z112,z6]),(0,[z1,z2,z3,z4,z545,z5,z6]),(0,[z1,z2,z3,z4,z5,z546,z6])]],
   [[(0,[z1,z2,z3,z4,z513,z5,z6]),(0,[z1,z3,z403,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z273]),(0,[z1,z238,z3,z126,z4,z5,z6])],[(0,[z547,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z1,z3,z20,z4,z5,z6,z55]),(0,[z1,z50,z129,z3,z4,z5,z6]),(0,[z96,z1,z357,z2,z3,z4,z6]),(0,[z1,z2,z97,z3,z4,z5,z6]),(1,[z1,z2,z105,z4,z5,z56])],[(0,[z26,z1,z50,z3,z4,z5,z6]),(0,[z63,z1,z2,z3,z9,z5,z6]),(0,[z63,z1,z2,z3,z30,z5,z6]),(0,[z1,z2,z3,z447,z4,z5,z6]),(0,[z1,z2,z3,z178,z4,z5,z6]),(0,[z53,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z549,z4,z5,z6]),(0,[z1,z412,z2,z3,z4,z5,z6]),(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z551,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z170,z4,z59,z6]),(0,[z101,z1,z528,z3,z4,z5,z6])],[(1,[z1,z2,z3,z503,z4,z5]),(0,[z1,z2,z3,z4,z552,z5,z6]),(0,[z1,z3,z29,z4,z5,z22,z6]),(0,[z553,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z554,z4,z5,z6])],[(1,[z1,z2,z3,z4,z361,z6]),(0,[z1,z2,z3,z4,z5,z6,z555]),(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z556,z1,z2,z3,z4,z5,z6])],[(0,[z557,z1,z2,z3,z4,z5,z6]),(1,[z1,z558,z3,z4,z5,z6]),(0,[z1,z2,z3,z382,z5,z112,z6]),(0,[z28,z1,z2,z3,z17,z4,z6]),(0,[z181,z1,z3,z4,z5,z22,z6]),(0,[z1,z284,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z293])],[(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z16,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z560,z6]),(0,[z1,z3,z133,z20,z4,z5,z6]),(0,[z16,z1,z99,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z6,z61]),(0,[z1,z2,z3,z561,z4,z5,z6])]],
   [[(0,[z26,z83,z1,z3,z4,z5,z6]),(0,[z28,z1,z2,z3,z4,z186,z6]),(0,[z1,z3,z3,z20,z4,z5,z6]),(0,[z1,z129,z3,z20,z4,z5,z6]),(0,[z1,z3,z20,z10,z4,z5,z6]),(0,[z1,z3,z4,z5,z60,z22,z6]),(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z293,z237])],[(0,[z16,z1,z3,z4,z186,z5,z6]),(0,[z1,z2,z563,z3,z4,z5,z6])],[(0,[z1,z27,z2,z156,z4,z5,z6]),(1,[z148,z1,z3,z20,z5,z6]),(0,[z564,z1,z2,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z5,z565,z6])],[(0,[z1,z3,z20,z4,z5,z6,z116]),(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z567,z1,z2,z3,z4,z5,z6]),(0,[z1,z357,z2,z170,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z21])],[(0,[z131,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z490,z5,z6,z55]),(0,[z568,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z29,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z569]),(0,[z16,z1,z2,z105,z3,z4,z5])],[(0,[z1,z2,z132,z3,z4,z5,z6]),(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z49,z1,z2,z3,z4,z5,z55]),(0,[z1,z2,z3,z459,z4,z5,z6]),(0,[z110,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z571,z5,z6]),(0,[z1,z2,z3,z572,z4,z5,z6])],[(0,[z1,z50,z3,z4,z5,z396,z6]),(0,[z110,z1,z2,z3,z64,z5,z6])],[(0,[z27,z2,z132,z3,z4,z5,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z574,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z83,z1,z50,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z210,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z575])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z576]),(0,[z1,z2,z3,z4,z5,z6,z577]),(0,[z1,z2,z3,z4,z5,z6,z578]),(0,[z1,z579,z2,z3,z4,z5,z6]),(2,[z81,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z580]),(0,[z1,z2,z3,z4,z5,z6,z65]),(0,[z1,z2,z3,z4,z5,z6,z581])],[(0,[z1,z2,z3,z582,z4,z5,z6]),(0,[z355,z1,z2,z299,z4,z5,z6]),(0,[z46,z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z4,z5,z6,z583]),(0,[z1,z50,z2,z3,z4,z5,z6]),(0,[z93,z16,z1,z3,z4,z5,z6]),(1,[z3,z254,z20,z4,z5,z6]),(0,[z1,z2,z3,z43,z4,z24,z6]),(0,[z584,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z585,z5,z6]),(1,[z1,z3,z4,z5,z210,z6]),(0,[z1,z3,z20,z4,z5,z6,z124]),(0,[z81,z1,z2,z3,z20,z4,z5]),(0,[z1,z50,z3,z4,z586,z5,z6]),(0,[z1,z357,z2,z3,z4,z5,z6]),(0,[z1,z255,z2,z3,z4,z5,z6]),(0,[z358,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z188,z4,z5,z6])],[(0,[z63,z1,z3,z4,z5,z22,z6]),(0,[z181,z1,z2,z3,z126,z4,z5]),(0,[z1,z2,z3,z299,z4,z5,z6]),(0,[z1,z2,z3,z17,z4,z6,z124])],[(0,[z16,z1,z3,z133,z4,z5,z6]),(0,[z16,z355,z1,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z5,z22,z6]),(0,[z1,z50,z3,z4,z587,z5,z6]),(0,[z319,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z588]),(0,[z1,z2,z3,z4,z589,z5,z6]),(0,[z1,z2,z3,z4,z590,z5,z6]),(0,[z591,z1,z2,z3,z4,z5,z6])],[(0,[z49,z1,z2,z3,z9,z4,z5]),(0,[z1,z3,z4,z5,z22,z6,z21]),(1,[z1,z2,z129,z299,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6]),(0,[z1,z2,z3,z593,z4,z5,z6])],[(0,[z1,z2,z594,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z5,z34,z6]),(0,[z330,z16,z1,z3,z4,z5,z6]),(1,[z31,z1,z3,z4,z5,z6])],[(0,[z33,z67,z1,z3,z4,z5,z6]),(0,[z1,z595,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z34,z6]),(0,[z16,z1,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z596,z5,z6]),(0,[z1,z2,z597,z3,z4,z5,z6]),(0,[z1,z2,z3,z598,z4,z5,z6])]],
   [[(0,[z1,z27,z2,z3,z4,z5,z6]),(0,[z1,z2,z599,z3,z4,z5,z6]),(0,[z600,z1,z2,z3,z4,z5,z6]),(0,[z1,z601,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z8,z6]),(0,[z1,z255,z2,z105,z3,z4,z5]),(0,[z1,z2,z3,z163,z4,z5,z6]),(0,[z1,z2,z3,z602,z4,z5,z6])],[(1,[z67,z194,z3,z4,z5,z6]),(0,[z603,z1,z50,z3,z4,z5,z6]),(0,[z1,z50,z3,z17,z4,z5,z6]),(0,[z1,z2,z3,z604,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z605]),(0,[z1,z2,z3,z4,z606,z5,z6]),(1,[z1,z2,z3,z126,z17,z4])],[(0,[z131,z110,z1,z2,z4,z5,z6]),(0,[z1,z558,z3,z4,z5,z112,z6]),(1,[z1,z50,z13,z4,z5,z6])],[(0,[z607,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z79,z5,z6,z55]),(0,[z110,z1,z3,z20,z4,z5,z6])],[(0,[z1,z2,z4,z472,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z112,z6]),(0,[z1,z2,z3,z459,z4,z6,z55]),(0,[z2,z3,z254,z20,z4,z5,z6]),(0,[z608,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z609,z3,z4,z5,z6]),(1,[z1,z255,z3,z4,z5,z22]),(0,[z1,z2,z3,z4,z5,z610,z6])],[(0,[z67,z1,z27,z3,z4,z5,z6]),(0,[z1,z2,z611,z3,z4,z5,z6]),(1,[z1,z2,z3,z612,z5,z6]),(0,[z1,z2,z4,z5,z249,z112,z6]),(0,[z1,z2,z3,z4,z5,z613,z6]),(0,[z1,z2,z3,z126,z4,z5,z237])],[(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z171,z5,z6]),(0,[z1,z2,z3,z4,z615,z5,z6]),(0,[z1,z2,z129,z3,z4,z5,z6]),(0,[z1,z2,z3,z616,z4,z5,z6])],[(0,[z49,z1,z3,z4,z5,z22,z6]),(0,[z93,z1,z3,z20,z4,z5,z6]),(0,[z1,z50,z3,z4,z5,z56,z6]),(0,[z16,z1,z50,z3,z4,z5,z6])]],
   [[(0,[z131,z355,z2,z3,z4,z5,z6]),(0,[z2,z3,z47,z4,z78,z5,z6]),(0,[z1,z3,z381,z4,z78,z5,z6]),(0,[z341,z1,z2,z3,z447,z5,z6]),(0,[z1,z50,z3,z4,z64,z5,z6]),(0,[z1,z617,z2,z3,z4,z5,z6])],[(0,[z355,z1,z2,z20,z4,z5,z6]),(0,[z200,z1,z2,z4,z5,z112,z6])],[(1,[z1,z618,z3,z4,z5,z6]),(0,[z49,z1,z618,z3,z4,z5,z6]),(0,[z319,z1,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z449,z4,z5,z6]),(0,[z1,z2,z105,z4,z5,z56,z6])],[(0,[z181,z1,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z51]),(0,[z1,z2,z619,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z620,z5,z6]),(0,[z139,z1,z3,z4,z5,z6,z237])],[(0,[z621,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z503,z4,z5,z6]),(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z110,z1,z360,z3,z4,z5,z6])],[(0,[z1,z2,z623,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z612,z5,z6]),(0,[z93,z1,z2,z13,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z624])],[(0,[z1,z2,z3,z625,z4,z5,z6]),(0,[z63,z2,z3,z47,z4,z5,z6]),(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z627]),(0,[z16,z1,z3,z4,z5,z6,z21])],[(0,[z1,z2,z3,z628,z4,z5,z6])]],
   [[(0,[z16,z1,z132,z3,z4,z5,z6]),(0,[z1,z629,z2,z3,z4,z5,z6]),(0,[z1,z118,z105,z3,z4,z5,z6]),(0,[z1,z2,z3,z29,z4,z24,z6])],[(0,[z1,z2,z3,z4,z630,z5,z6]),(0,[z1,z2,z3,z4,z631,z5,z6]),(0,[z1,z2,z3,z4,z612,z5,z6]),(0,[z1,z3,z20,z4,z301,z5,z6])],[(0,[z1,z2,z3,z156,z4,z5,z6]),(1,[z1,z2,z4,z472,z5,z6]),(0,[z181,z1,z2,z3,z4,z186,z5]),(0,[z1,z3,z202,z20,z4,z5,z6]),(0,[z1,z2,z632,z3,z4,z5,z6]),(0,[z633,z1,z2,z3,z4,z5,z6])],[(0,[z1,z634,z2,z3,z4,z5,z6]),(0,[z1,z3,z133,z4,z5,z22,z6]),(0,[z1,z2,z3,z78,z5,z6,z124]),(0,[z1,z2,z3,z4,z5,z396,z6]),(0,[z1,z255,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z635]),(0,[z636,z1,z2,z3,z4,z5,z6])],[(0,[z26,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z637,z5,z6]),(0,[z1,z558,z2,z3,z4,z5,z6]),(0,[z1,z638,z2,z3,z4,z5,z6]),(0,[z1,z639,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z640,z5,z6]),(0,[z16,z1,z357,z3,z4,z5,z6]),(0,[z1,z2,z3,z641,z4,z5,z6]),(0,[z1,z129,z3,z4,z5,z22,z6]),(0,[z1,z2,z128,z3,z4,z5,z6]),(0,[z1,z2,z129,z3,z299,z5,z6]),(0,[z1,z2,z105,z3,z4,z5,z56]),(0,[z642,z1,z2,z3,z4,z5,z6])],[(0,[z96,z355,z1,z2,z4,z5,z6]),(0,[z49,z1,z2,z3,z126,z4,z5]),(1,[z1,z3,z152,z4,z5,z6]),(0,[z1,z3,z126,z440,z4,z5,z6])],[(0,[z131,z1,z2,z4,z5,z56,z6]),(0,[z1,z618,z2,z3,z4,z5,z6]),(0,[z33,z1,z3,z7,z4,z5,z6]),(0,[z16,z1,z3,z299,z4,z5,z6]),(0,[z110,z1,z2,z3,z9,z5,z6]),(0,[z110,z1,z2,z3,z30,z5,z6]),(0,[z1,z2,z3,z126,z62,z5,z6])],[(0,[z1,z50,z3,z4,z5,z51,z6]),(0,[z1,z2,z3,z4,z586,z5,z6]),(0,[z1,z2,z3,z4,z643,z5,z6]),(1,[z1,z2,z3,z9,z5,z21]),(0,[z1,z2,z3,z17,z4,z6,z237])]],
   [[(0,[z2,z132,z3,z4,z5,z51,z6]),(0,[z1,z2,z3,z79,z4,z5,z6]),(0,[z1,z595,z50,z3,z4,z5,z6]),(0,[z1,z99,z2,z129,z3,z5,z6]),(0,[z263,z1,z3,z4,z5,z22,z6])],[(0,[z1,z27,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z587,z5,z6]),(0,[z1,z2,z3,z644,z4,z5,z6]),(0,[z402,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z645,z5,z6]),(0,[z1,z2,z646,z3,z4,z5,z6])],[(0,[z1,z2,z3,z647,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z648]),(0,[z1,z3,z20,z321,z4,z5,z6]),(0,[z649,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z170,z3,z4,z186,z6]),(0,[z1,z2,z3,z650,z4,z5,z6])],[(0,[z1,z3,z20,z4,z5,z6,z61]),(0,[z1,z2,z3,z4,z5,z6,z651]),(0,[z1,z2,z3,z4,z5,z652,z6]),(0,[z1,z2,z653,z3,z4,z5,z6])],[(0,[z1,z654,z2,z3,z4,z5,z6]),(0,[z1,z50,z13,z3,z4,z5,z6]),(0,[z1,z655,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z30,z5,z6,z124])],[(0,[z169,z1,z2,z3,z4,z5,z6]),(0,[z608,z1,z50,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z24,z5,z6]),(0,[z1,z656,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z163,z5,z6,z61]),(0,[z1,z2,z3,z657,z4,z5,z6])],[(0,[z67,z2,z194,z3,z4,z5,z6]),(0,[z658,z1,z2,z3,z4,z5,z6]),(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z1,z659,z2,z3,z4,z5,z6]),(0,[z49,z1,z191,z3,z4,z5,z6]),(1,[z49,z2,z3,z4,z5,z51]),(0,[z1,z3,z20,z4,z5,z60,z6]),(1,[z81,z1,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z8,z5,z6]),(0,[z1,z357,z2,z3,z4,z34,z6]),(0,[z1,z2,z3,z660,z4,z5,z6]),(0,[z1,z2,z3,z4,z661,z5,z6]),(0,[z1,z2,z3,z17,z4,z5,z6])],[(0,[z16,z1,z3,z4,z5,z112,z6]),(1,[z1,z3,z220,z20,z4,z5]),(0,[z1,z357,z2,z3,z4,z8,z6]),(0,[z1,z3,z4,z5,z22,z6,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z662,z6]),(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z6]),(0,[z341,z16,z1,z3,z4,z5,z6]),(0,[z1,z3,z7,z4,z171,z5,z6]),(0,[z16,z1,z3,z4,z5,z613,z6]),(0,[z1,z2,z3,z4,z5,z6,z664])],[(0,[z1,z2,z665,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z104,z6]),(0,[z1,z2,z3,z666,z4,z5,z6]),(0,[z16,z1,z129,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z667,z6]),(0,[z1,z2,z3,z84,z4,z5,z112]),(0,[z1,z2,z3,z4,z5,z210,z6]),(0,[z101,z16,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z668,z5,z6]),(0,[z1,z2,z430,z3,z4,z5,z6]),(0,[z53,z1,z3,z4,z5,z56,z6])],[(0,[z341,z1,z2,z3,z17,z4,z6]),(0,[z1,z2,z3,z4,z5,z669,z6])],[(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z4,z112,z6]),(0,[z181,z1,z50,z3,z4,z5,z6]),(0,[z1,z3,z20,z9,z4,z5,z6]),(1,[z261,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z671,z5,z6]),(0,[z1,z3,z4,z5,z288,z22,z6]),(0,[z1,z2,z3,z4,z5,z56,z6])],[(0,[z1,z2,z3,z4,z24,z227,z6]),(0,[z1,z2,z3,z4,z408,z5,z6]),(0,[z1,z2,z3,z4,z64,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6])],[(0,[z341,z1,z2,z3,z4,z186,z6]),(1,[z169,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z440,z4,z5,z6])],[(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z674,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z675,z6]),(0,[z28,z2,z3,z4,z227,z5,z6]),(0,[z1,z2,z3,z4,z676,z5,z6]),(0,[z1,z2,z3,z4,z5,z677,z6]),(0,[z1,z2,z3,z71,z4,z5,z6]),(0,[z110,z1,z3,z4,z5,z22,z6]),(0,[z1,z311,z2,z3,z4,z5,z6])]],
   [[(0,[z341,z28,z2,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z30,z5,z6]),(0,[z1,z2,z170,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z678])],[(0,[z110,z355,z1,z2,z4,z5,z6]),(0,[z46,z1,z2,z3,z78,z5,z6]),(0,[z83,z1,z2,z3,z171,z5,z6])],[(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z680,z5,z6]),(0,[z1,z99,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z681,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z664]),(0,[z682,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z513,z6]),(0,[z63,z1,z2,z3,z78,z5,z6]),(0,[z1,z2,z3,z683,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z684]),(0,[z1,z2,z3,z685,z4,z5,z6]),(0,[z93,z1,z3,z4,z5,z22,z6]),(0,[z1,z3,z20,z4,z59,z5,z6]),(0,[z603,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z686,z5,z6]),(0,[z1,z2,z3,z4,z687,z5,z6]),(0,[z1,z50,z105,z3,z4,z5,z6]),(0,[z688,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z689,z5,z6])],[(0,[z1,z690,z2,z3,z4,z5,z6]),(0,[z1,z2,z691,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z692])],[(1,[z46,z2,z3,z78,z5,z6]),(0,[z341,z1,z3,z20,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z56,z6]),(0,[z319,z1,z3,z4,z5,z22,z6]),(0,[z1,z693,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z694,z6])],[(0,[z67,z1,z194,z3,z4,z5,z6]),(0,[z695,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z696,z4,z5,z6]),(0,[z355,z2,z132,z3,z4,z5,z6]),(1,[z1,z360,z3,z4,z5,z6])]],
   [[(0,[z26,z27,z2,z3,z4,z5,z6]),(0,[z131,z1,z2,z299,z4,z5,z6]),(0,[z46,z1,z50,z3,z4,z5,z6]),(0,[z101,z1,z3,z20,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z6,z6]),(0,[z1,z3,z4,z64,z5,z22,z6]),(0,[z1,z2,z3,z29,z24,z5,z6]),(0,[z1,z2,z3,z697,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z698]),(0,[z28,z1,z2,z3,z4,z112,z6]),(0,[z1,z50,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z699]),(0,[z96,z1,z2,z3,z4,z5,z6]),(0,[z1,z700,z2,z3,z4,z5,z6])],[(0,[z63,z1,z50,z3,z4,z5,z6]),(0,[z1,z357,z3,z20,z4,z5,z6]),(1,[z1,z3,z369,z4,z5,z6]),(0,[z96,z1,z2,z3,z4,z60,z6]),(0,[z1,z528,z2,z3,z4,z5,z6])],[(0,[z131,z1,z89,z3,z4,z5,z6]),(0,[z96,z1,z2,z3,z4,z59,z6]),(1,[z1,z2,z3,z62,z5,z6])],[(0,[z1,z2,z3,z4,z701,z5,z6]),(1,[z1,z322,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z51,z6]),(1,[z53,z1,z3,z4,z5,z6]),(0,[z1,z50,z3,z7,z4,z5,z6]),(0,[z1,z2,z3,z702,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z703])],[],[(0,[z1,z89,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z376]),(0,[z1,z2,z3,z4,z704,z5,z6])],[(0,[z355,z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z1,z2,z706,z3,z4,z5,z6]),(0,[z1,z2,z3,z178,z5,z112,z6]),(0,[z1,z50,z2,z13,z4,z5,z6]),(0,[z352,z1,z3,z4,z5,z22,z6]),(0,[z1,z3,z52,z4,z5,z22,z6]),(0,[z1,z2,z3,z10,z30,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z568,z1,z20,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z627]),(0,[z1,z3,z62,z5,z22,z6]),(0,[z1,z2,z3,z257,z6,z124])],[(0,[z1,z2,z3,z707,z4,z5]),(0,[z1,z2,z4,z472,z5,z6]),(0,[z1,z3,z197,z381,z4,z5]),(0,[z708,z1,z3,z4,z5,z6]),(0,[z709,z1,z2,z4,z5,z6])],[(1,[z131,z81,z1,z4,z5]),(0,[z1,z3,z20,z710,z4,z6])],[],[(0,[z16,z1,z3,z503,z4,z5]),(0,[z81,z1,z3,z4,z24,z5]),(0,[z603,z1,z3,z587,z5,z6]),(0,[z1,z3,z7,z711,z5,z6])],[(0,[z16,z1,z3,z4,z361,z6]),(1,[z148,z81,z1,z3,z5]),(0,[z148,z1,z3,z8,z5,z6]),(0,[z70,z1,z2,z3,z202,z6]),(0,[z144,z2,z4,z5,z56,z6])],[(0,[z1,z2,z3,z4,z712,z6]),(0,[z1,z2,z4,z5,z6,z713]),(0,[z1,z2,z3,z29,z612,z6]),(0,[z1,z3,z714,z4,z5,z6]),(0,[z181,z3,z4,z5,z22,z55]),(0,[z1,z160,z3,z4,z5,z6]),(0,[z81,z261,z3,z20,z4,z5]),(0,[z148,z70,z1,z3,z20,z6]),(0,[z1,z3,z715,z4,z22,z6]),(0,[z1,z2,z3,z163,z5,z6]),(0,[z1,z3,z716,z4,z5,z6])],[(0,[z1,z2,z3,z717,z4,z6]),(0,[z1,z3,z4,z22,z6,z718]),(0,[z1,z3,z193,z5,z6,z87])],[(0,[z83,z1,z3,z23,z5,z6])],[(0,[z1,z3,z220,z403,z20,z4]),(0,[z1,z3,z4,z5,z719,z6]),(0,[z1,z3,z4,z5,z720,z6]),(0,[z1,z2,z3,z4,z5,z721])],[(0,[z131,z101,z16,z1,z4,z5]),(0,[z1,z2,z3,z722,z5,z6]),(0,[z1,z3,z723,z4,z5,z6]),(0,[z1,z50,z3,z84,z4,z5]),(0,[z724,z1,z3,z4,z5,z6])],[(0,[z725,z1,z2,z4,z5,z6]),(0,[z1,z3,z726,z4,z5,z6]),(0,[z1,z727,z3,z4,z5,z6]),(0,[z1,z3,z728,z4,z5,z6])],[(0,[z235,z1,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z729,z6]),(0,[z1,z2,z4,z5,z56,z463]),(0,[z1,z2,z3,z4,z730,z6]),(0,[z261,z3,z254,z4,z5,z6]),(0,[z3,z254,z4,z5,z22,z6]),(0,[z1,z3,z193,z5,z22,z6])],[(0,[z77,z1,z731,z4,z5,z6]),(0,[z1,z2,z3,z193,z5,z6])],[(0,[z732,z1,z3,z4,z314,z5]),(0,[z1,z3,z220,z20,z4,z5]),(0,[z3,z20,z4,z733,z5,z6]),(0,[z81,z1,z3,z4,z171,z5])],[(0,[z1,z2,z734,z4,z5,z6]),(0,[z1,z735,z3,z4,z5,z6]),(0,[z736,z1,z3,z20,z5,z6]),(0,[z2,z3,z4,z5,z737,z6]),(0,[z1,z50,z142,z4,z5,z6]),(0,[z1,z738,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z43,z22,z6,z124])],[(0,[z1,z3,z20,z347,z4,z6]),(0,[z139,z1,z3,z4,z186,z237])],[],[(0,[z1,z2,z3,z239,z6,z124]),(0,[z1,z3,z612,z5,z22,z6]),(0,[z1,z50,z3,z4,z123,z6]),(0,[z739,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z62,z6])],[(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z3,z4,z741,z5,z6]),(0,[z1,z3,z449,z5,z6,z42]),(0,[z1,z742,z3,z4,z5,z6])],[(0,[z1,z2,z743,z4,z5,z6]),(0,[z46,z3,z381,z78,z5,z6])],[(0,[z1,z2,z3,z4,z5,z744]),(0,[z1,z3,z239,z4,z22,z6]),(0,[z1,z3,z745,z4,z5,z6]),(0,[z16,z1,z430,z3,z4,z5])],[(0,[z1,z2,z4,z5,z746,z6]),(0,[z355,z132,z20,z4,z5,z6]),(0,[z81,z1,z132,z3,z4,z5]),(0,[z1,z3,z747,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z748])],[(0,[z1,z170,z20,z4,z59,z6]),(0,[z1,z3,z4,z5,z22,z569]),(0,[z16,z1,z3,z4,z5,z116]),(0,[z749,z1,z3,z4,z5,z6])],[(0,[z131,z2,z167,z4,z5,z6]),(0,[z16,z1,z3,z447,z5,z6]),(0,[z1,z3,z4,z5,z750,z6]),(0,[z1,z3,z751,z369,z4,z6]),(0,[z101,z1,z2,z163,z5,z61])],[(0,[z1,z3,z4,z5,z752,z6]),(0,[z1,z753,z3,z4,z5,z6]),(0,[z144,z50,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z6,z136])],[(0,[z754,z2,z3,z4,z5,z6]),(0,[z16,z1,z755,z4,z5,z6])],[(0,[z1,z756,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z757,z55]),(0,[z1,z54,z3,z4,z278,z6])],[(0,[z1,z2,z3,z758,z5,z6]),(0,[z46,z2,z3,z78,z5,z6]),(0,[z1,z2,z3,z43,z361,z6]),(0,[z1,z759,z3,z4,z5,z6]),(0,[z1,z3,z760,z20,z4,z5]),(0,[z1,z2,z3,z4,z761,z6]),(0,[z1,z3,z4,z5,z762,z6]),(0,[z1,z763,z3,z4,z5,z6])],[(0,[z1,z764,z3,z4,z5,z6]),(0,[z16,z1,z3,z612,z5,z6]),(0,[z148,z261,z3,z4,z5,z6]),(0,[z1,z360,z3,z4,z5,z6])],[(0,[z765,z1,z2,z4,z5,z6]),(0,[z1,z766,z3,z4,z5,z6]),(0,[z682,z2,z3,z4,z112,z6]),(0,[z1,z2,z3,z79,z459,z6]),(0,[z1,z2,z4,z767,z5,z6]),(0,[z16,z1,z3,z4,z223,z5])]],
   [[(0,[z1,z89,z20,z4,z5,z6]),(0,[z1,z2,z3,z197,z4,z5]),(1,[z70,z261,z3,z4,z6]),(0,[z81,z1,z357,z3,z4,z5]),(0,[z1,z105,z3,z768,z4,z5]),(0,[z101,z1,z2,z193,z5,z61])],[(0,[z1,z2,z3,z4,z769,z6]),(0,[z1,z770,z3,z4,z5,z6]),(0,[z77,z1,z2,z197,z4,z5]),(0,[z16,z1,z3,z459,z4,z6]),(0,[z1,z3,z369,z4,z5,z6]),(0,[z1,z50,z641,z4,z5,z6]),(0,[z771,z1,z3,z4,z5,z6])],[(0,[z1,z36,z20,z4,z5,z6]),(0,[z46,z2,z3,z239,z78,z6]),(0,[z1,z3,z382,z5,z22,z6]),(0,[z1,z3,z772,z4,z5,z6]),(0,[z33,z1,z97,z3,z4,z6]),(0,[z1,z3,z773,z369,z5,z6])],[(0,[z355,z1,z403,z20,z4,z6]),(0,[z1,z50,z3,z178,z5,z6])],[(0,[z1,z3,z4,z5,z774,z6]),(0,[z1,z2,z3,z4,z775,z6]),(0,[z355,z1,z4,z5,z210,z6]),(0,[z1,z2,z3,z4,z5,z776]),(0,[z1,z54,z3,z79,z5,z6]),(0,[z81,z1,z50,z20,z4,z5]),(0,[z1,z3,z711,z171,z5,z6]),(0,[z777,z1,z3,z369,z4,z6]),(0,[z1,z2,z3,z4,z5,z778])],[(0,[z169,z1,z4,z5,z104,z6])],[(0,[z1,z2,z3,z9,z361,z6]),(0,[z1,z3,z20,z4,z5,z779])],[(0,[z93,z254,z20,z4,z5,z6]),(0,[z3,z254,z202,z20,z5,z6]),(0,[z1,z2,z3,z220,z403,z4])],[(0,[z70,z261,z3,z4,z5,z6]),(0,[z16,z1,z3,z220,z4,z5]),(0,[z780,z1,z2,z4,z5,z6])],[(0,[z1,z3,z447,z5,z22,z6]),(0,[z1,z3,z178,z5,z22,z6]),(0,[z1,z2,z79,z5,z6,z329]),(0,[z50,z254,z20,z4,z5,z6]),(0,[z3,z4,z5,z6,z87,z65])],[(0,[z26,z27,z3,z4,z5,z6]),(0,[z3,z254,z217,z4,z5,z6]),(0,[z77,z1,z2,z19,z4,z6]),(0,[z1,z2,z3,z4,z278,z6]),(0,[z1,z2,z459,z4,z6,z329])],[(0,[z46,z81,z1,z3,z4,z5]),(0,[z781,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z782,z116]),(0,[z783,z1,z3,z4,z5,z6])],[],[(0,[z1,z381,z4,z472,z5,z6]),(0,[z1,z3,z784,z4,z5,z6]),(0,[z1,z3,z79,z5,z104,z6]),(0,[z1,z50,z666,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z293]),(0,[z1,z3,z785,z4,z5,z6])],[(0,[z1,z2,z3,z786,z4,z6]),(0,[z1,z2,z3,z4,z787,z6]),(0,[z1,z788,z3,z4,z5,z6]),(0,[z1,z3,z459,z4,z104,z6]),(0,[z169,z1,z2,z459,z4,z6]),(0,[z93,z1,z220,z20,z4,z5]),(0,[z1,z50,z3,z4,z180,z6]),(0,[z83,z1,z3,z240,z5,z6]),(0,[z110,z1,z2,z64,z5,z6])]],
   [[(0,[z1,z2,z4,z5,z6,z789]),(0,[z1,z3,z4,z5,z790,z6])],[(0,[z1,z2,z3,z791,z5,z6])],[(0,[z1,z2,z3,z79,z5,z6]),(0,[z1,z792,z3,z4,z5,z6]),(0,[z793,z1,z3,z4,z5,z6]),(0,[z1,z3,z794,z4,z5,z6])],[(0,[z795,z1,z3,z4,z361,z6]),(0,[z81,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z796,z5]),(0,[z1,z797,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z51,z757]),(0,[z261,z2,z3,z220,z4,z5]),(0,[z1,z2,z3,z798,z5,z6])],[(0,[z16,z1,z3,z773,z5,z6]),(0,[z101,z1,z2,z4,z5,z778])],[(0,[z70,z1,z3,z220,z20,z4])],[(0,[z799,z194,z3,z4,z5,z6]),(0,[z800,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z801]),(0,[z1,z3,z347,z4,z6,z87])],[(0,[z802,z1,z2,z3,z4,z5]),(0,[z1,z803,z3,z4,z5,z6]),(0,[z804,z2,z3,z4,z5,z6])],[(0,[z355,z2,z4,z5,z6,z334]),(0,[z1,z3,z805,z4,z5,z6])],[(0,[z131,z1,z4,z5,z210,z6]),(0,[z1,z3,z806,z4,z5,z6]),(0,[z77,z1,z322,z4,z5,z6]),(0,[z1,z807,z3,z4,z5,z6]),(0,[z1,z357,z3,z161,z4,z6]),(0,[z1,z3,z163,z5,z6,z87])],[(0,[z2,z3,z254,z202,z5,z6]),(0,[z1,z50,z3,z153,z5,z6]),(0,[z1,z3,z4,z5,z6,z808])],[(0,[z1,z3,z347,z4,z22,z6]),(0,[z96,z1,z2,z4,z606,z6]),(0,[z130,z1,z3,z347,z4,z6]),(0,[z809,z1,z2,z3,z4,z5])],[(0,[z1,z810,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z302]),(0,[z1,z2,z3,z178,z314,z5]),(0,[z148,z261,z2,z3,z5,z6]),(0,[z101,z53,z1,z3,z4,z5]),(0,[z16,z1,z3,z4,z5,z113])],[(0,[z1,z89,z114,z4,z5,z6]),(0,[z1,z2,z3,z239,z612,z6]),(0,[z169,z1,z2,z490,z5,z6]),(0,[z1,z3,z20,z9,z5,z21])],[(0,[z1,z156,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z811,z6]),(0,[z341,z2,z3,z178,z112,z6]),(0,[z1,z2,z3,z220,z202,z5]),(0,[z16,z1,z3,z4,z5,z326]),(0,[z1,z3,z163,z5,z22,z6])]],
   [[(0,[z33,z1,z3,z4,z477,z6]),(0,[z1,z2,z3,z4,z812,z6]),(0,[z1,z2,z3,z4,z813,z6]),(0,[z1,z814,z4,z472,z5,z6]),(0,[z130,z1,z3,z4,z5,z6]),(0,[z81,z1,z3,z4,z5,z310]),(0,[z815,z1,z3,z4,z5,z6])],[(0,[z1,z2,z816,z4,z5,z6]),(0,[z1,z817,z3,z4,z5,z6]),(0,[z1,z3,z20,z818,z5,z6]),(0,[z1,z3,z819,z5,z22,z6]),(0,[z1,z2,z3,z30,z5,z245]),(0,[z1,z820,z3,z4,z5,z6]),(0,[z1,z2,z3,z375,z6,z124]),(0,[z1,z2,z3,z4,z186,z237]),(0,[z1,z2,z3,z821,z4,z6])],[(0,[z16,z1,z3,z4,z5,z662]),(0,[z1,z822,z3,z4,z5,z6]),(0,[z169,z1,z54,z4,z5,z6]),(0,[z93,z1,z369,z4,z5,z6]),(1,[z1,z2,z3,z6,z823])],[(0,[z200,z1,z2,z4,z314,z5])],[(0,[z101,z1,z2,z4,z5,z406]),(0,[z1,z2,z3,z824,z4,z6]),(0,[z1,z3,z20,z4,z729,z6]),(0,[z45,z148,z1,z3,z5,z6])],[(0,[z16,z1,z105,z4,z5,z56])],[(0,[z1,z99,z3,z71,z5,z6]),(0,[z1,z255,z430,z3,z4,z5]),(0,[z130,z1,z105,z3,z4,z5])],[],[(0,[z1,z2,z3,z9,z5,z262])],[(0,[z1,z2,z156,z4,z5,z6]),(0,[z131,z2,z4,z5,z312,z6]),(0,[z81,z1,z3,z4,z227,z5]),(0,[z1,z50,z32,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z825]),(0,[z1,z3,z7,z686,z5,z6])],[(0,[z1,z2,z3,z178,z361,z6]),(0,[z1,z3,z4,z513,z22,z6]),(1,[z2,z3,z722,z5,z6]),(0,[z200,z1,z2,z382,z5,z6]),(0,[z1,z3,z826,z4,z5,z6])],[(0,[z1,z827,z20,z4,z5,z6]),(0,[z1,z3,z503,z4,z5,z22]),(0,[z63,z2,z3,z722,z5,z6]),(0,[z1,z558,z3,z178,z5,z6]),(0,[z1,z20,z4,z5,z669,z6]),(0,[z1,z2,z3,z828,z4,z5]),(0,[z1,z50,z3,z4,z829,z6]),(0,[z16,z1,z3,z62,z5,z6])],[(0,[z1,z526,z20,z4,z5,z6]),(0,[z1,z2,z3,z4,z830,z6]),(0,[z1,z3,z831,z4,z5,z6]),(0,[z1,z2,z3,z751,z4,z6]),(0,[z832,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z91])],[(0,[z1,z3,z833,z4,z5,z6]),(0,[z169,z1,z4,z5,z22,z6]),(0,[z3,z4,z5,z22,z6,z834])],[(0,[z355,z1,z360,z4,z5,z6]),(0,[z1,z2,z3,z265,z24,z6]),(0,[z835,z2,z3,z4,z5,z6]),(0,[z1,z3,z836,z5,z22,z6]),(0,[z1,z837,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z838,z6])]],
   [[(0,[z1,z191,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z474,z6]),(0,[z355,z1,z20,z4,z5,z6]),(0,[z49,z2,z3,z561,z4,z5]),(0,[z148,z81,z1,z2,z3,z5]),(0,[z33,z1,z3,z4,z839,z6]),(0,[z1,z2,z3,z347,z193,z6])],[(0,[z1,z840,z3,z4,z5,z6]),(0,[z1,z3,z841,z4,z5,z6])],[(0,[z1,z3,z20,z4,z513,z6]),(0,[z1,z3,z4,z842,z5,z6]),(0,[z1,z3,z843,z4,z5,z6])],[(0,[z1,z3,z844,z4,z5,z6]),(0,[z148,z1,z3,z408,z5,z6]),(0,[z754,z3,z20,z4,z5,z6]),(0,[z1,z2,z3,z202,z5,z6]),(0,[z101,z1,z430,z4,z5,z61])],[(0,[z1,z2,z3,z84,z382,z5]),(0,[z1,z3,z4,z5,z6,z845]),(0,[z70,z261,z3,z20,z4,z6]),(0,[z148,z70,z1,z3,z4,z6]),(0,[z1,z3,z4,z640,z5,z22]),(0,[z1,z846,z3,z4,z5,z6])],[(0,[z81,z1,z255,z3,z4,z5]),(0,[z330,z1,z3,z271,z5,z6]),(0,[z1,z2,z3,z4,z186,z374])],[(0,[z3,z20,z4,z5,z737,z6]),(0,[z1,z3,z202,z5,z22,z6]),(0,[z1,z2,z3,z847,z5,z6]),(0,[z1,z50,z632,z4,z5,z6]),(0,[z1,z2,z3,z4,z848,z6]),(0,[z1,z2,z3,z849,z4,z6])],[(0,[z81,z1,z3,z4,z5,z55]),(0,[z1,z3,z79,z5,z22,z6]),(0,[z1,z2,z3,z4,z6,z850])],[(0,[z1,z3,z459,z4,z22,z6]),(0,[z1,z3,z202,z38,z5,z6]),(0,[z1,z851,z3,z4,z5,z6])],[(0,[z181,z54,z3,z4,z5,z55]),(0,[z852,z50,z3,z4,z5,z6]),(0,[z853,z1,z3,z369,z5,z6]),(0,[z16,z1,z129,z299,z5,z6]),(0,[z31,z1,z3,z9,z5,z21])],[(0,[z2,z132,z156,z4,z5,z6]),(0,[z131,z70,z1,z20,z4,z6]),(0,[z1,z284,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z854,z6])],[(0,[z131,z2,z133,z4,z5,z6]),(0,[z1,z855,z3,z4,z5,z6]),(0,[z110,z1,z2,z666,z5,z6]),(0,[z1,z3,z4,z5,z6,z856])],[(0,[z67,z3,z254,z4,z5,z6]),(0,[z1,z2,z3,z857,z4,z6]),(0,[z151,z1,z2,z3,z9,z5]),(0,[z1,z284,z3,z4,z180,z6])],[(0,[z1,z858,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z180]),(0,[z53,z1,z369,z4,z5,z6]),(0,[z1,z859,z3,z4,z5,z6])],[(0,[z16,z1,z3,z84,z4,z5]),(0,[z1,z860,z3,z4,z5,z6]),(0,[z1,z2,z3,z821,z4,z186])],[(1,[z1,z844,z4,z5,z6]),(0,[z81,z1,z3,z403,z4,z5]),(0,[z1,z3,z5,z22,z6,z861])]],
   [[(0,[z28,z2,z3,z657,z4,z6]),(0,[z1,z563,z20,z4,z5,z6]),(0,[z107,z1,z3,z4,z346,z6]),(0,[z1,z862,z3,z4,z5,z6]),(0,[z1,z2,z3,z123,z193,z6])],[(0,[z1,z3,z20,z19,z4,z6]),(0,[z200,z1,z863,z4,z5,z6]),(0,[z81,z1,z864,z3,z4,z5]),(0,[z16,z1,z3,z10,z30,z5]),(0,[z53,z1,z105,z4,z5,z56])],[(0,[z1,z2,z197,z4,z472,z5]),(0,[z2,z3,z4,z5,z865,z6]),(0,[z1,z3,z866,z4,z5,z6]),(0,[z70,z1,z3,z38,z4,z6]),(0,[z81,z1,z3,z4,z5,z210]),(0,[z16,z3,z254,z4,z5,z6]),(0,[z320,z1,z20,z4,z5,z6]),(0,[z1,z3,z4,z5,z396,z56])],[(0,[z1,z2,z4,z867,z5,z6]),(0,[z1,z2,z3,z868,z5,z6]),(0,[z1,z322,z3,z503,z4,z5]),(0,[z869,z1,z3,z4,z5,z6]),(0,[z1,z3,z72,z52,z4,z6]),(0,[z1,z870,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z823])],[(0,[z1,z2,z3,z871,z4,z5]),(0,[z131,z177,z133,z4,z5,z6])],[(0,[z1,z2,z3,z4,z872,z5]),(0,[z131,z1,z360,z4,z5,z6]),(0,[z261,z3,z4,z408,z5,z6]),(0,[z50,z3,z254,z4,z5,z6]),(0,[z1,z2,z3,z873,z5,z6])],[(0,[z131,z1,z20,z4,z5,z6]),(0,[z1,z2,z3,z874,z5,z6]),(0,[z1,z2,z3,z875,z4,z6]),(0,[z181,z1,z2,z3,z79,z5]),(0,[z1,z2,z3,z4,z876,z6]),(0,[z877,z1,z2,z3,z5,z6])],[(0,[z1,z3,z4,z5,z878,z6]),(0,[z181,z2,z3,z4,z5,z55]),(0,[z16,z1,z3,z4,z123,z6])],[(0,[z1,z2,z3,z4,z879,z6]),(0,[z1,z3,z880,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z881]),(0,[z1,z2,z882,z4,z5,z6]),(0,[z2,z3,z883,z4,z5,z6])],[],[(0,[z131,z81,z1,z4,z5,z6]),(0,[z1,z2,z884,z4,z5,z6]),(0,[z181,z169,z2,z4,z5,z55])],[(0,[z1,z2,z3,z4,z885,z6]),(0,[z2,z3,z4,z5,z6,z65]),(0,[z81,z3,z254,z20,z4,z5]),(0,[z1,z3,z20,z126,z17,z4]),(0,[z1,z886,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z778,z61])],[(0,[z131,z693,z2,z4,z5,z6]),(0,[z887,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z186,z448]),(0,[z319,z81,z1,z3,z4,z5])],[(0,[z131,z27,z20,z4,z5,z6]),(0,[z70,z1,z357,z3,z4,z6]),(0,[z1,z3,z888,z4,z5,z6])],[(0,[z487,z16,z1,z3,z4,z5]),(0,[z1,z3,z20,z889,z4,z6]),(0,[z81,z1,z3,z10,z4,z5]),(0,[z1,z129,z23,z299,z5,z6])]],
   [[(0,[z1,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z890,z6]),(0,[z1,z3,z4,z5,z6,z891]),(0,[z159,z1,z2,z3,z4,z186])],[(0,[z1,z2,z3,z892,z5,z6]),(0,[z148,z355,z1,z2,z5,z6]),(0,[z1,z50,z3,z403,z4,z6]),(0,[z81,z1,z50,z3,z4,z5])],[(0,[z131,z1,z369,z4,z5,z6]),(0,[z70,z1,z50,z20,z4,z6]),(0,[z1,z2,z3,z893,z4,z5])],[(0,[z181,z2,z3,z4,z5,z406]),(0,[z1,z894,z3,z4,z5,z6])],[(0,[z1,z114,z4,z5,z22,z6]),(0,[z93,z1,z844,z4,z5,z6]),(0,[z895,z1,z3,z4,z5,z6])],[(0,[z1,z2,z896,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z897]),(0,[z1,z3,z4,z5,z898,z6])],[(0,[z261,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z899,z5,z6]),(0,[z1,z558,z3,z84,z4,z5]),(0,[z1,z3,z4,z900,z5,z6])],[(0,[z341,z2,z3,z4,z865,z6]),(0,[z16,z1,z3,z178,z5,z6]),(0,[z81,z49,z1,z3,z4,z5]),(0,[z3,z20,z4,z5,z6,z901])],[(0,[z1,z2,z3,z902,z5,z6]),(0,[z1,z3,z4,z5,z903,z6]),(0,[z3,z254,z403,z20,z4,z6]),(0,[z81,z1,z3,z254,z4,z5]),(0,[z81,z1,z3,z29,z4,z5])],[(0,[z1,z50,z266,z4,z5,z6]),(0,[z1,z4,z5,z22,z6,z904])],[(0,[z81,z67,z1,z3,z4,z5]),(0,[z1,z3,z382,z214,z5,z6]),(0,[z1,z50,z3,z29,z24,z6]),(0,[z231,z1,z3,z43,z6,z124])],[(0,[z131,z133,z4,z5,z22,z6]),(0,[z1,z3,z4,z5,z905,z6]),(0,[z1,z2,z3,z4,z5,z906]),(0,[z1,z907,z3,z4,z5,z6])],[(0,[z1,z2,z908,z4,z5,z6]),(0,[z1,z3,z403,z4,z408,z6])],[(0,[z63,z2,z3,z47,z5,z6]),(0,[z1,z3,z909,z4,z5,z6]),(0,[z1,z910,z3,z4,z5,z6])],[(0,[z131,z81,z1,z2,z4,z5]),(0,[z1,z2,z3,z911,z4,z5])],[(0,[z1,z50,z3,z239,z4,z6]),(0,[z81,z1,z3,z202,z20,z5]),(0,[z53,z1,z142,z4,z5,z6]),(0,[z110,z16,z1,z64,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z912,z6]),(0,[z1,z2,z3,z490,z5,z6]),(0,[z913,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z914]),(0,[z1,z915,z3,z4,z5,z6])],[(0,[z1,z3,z178,z214,z5,z6]),(0,[z1,z3,z20,z163,z5,z6]),(0,[z70,z1,z2,z3,z4,z6]),(0,[z2,z3,z916,z4,z5,z6]),(0,[z1,z917,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z918,z21])],[(0,[z341,z3,z4,z214,z112,z6]),(0,[z81,z261,z1,z3,z4,z5]),(0,[z1,z129,z20,z299,z5,z6]),(0,[z81,z1,z3,z4,z919,z5]),(0,[z81,z1,z3,z4,z8,z5]),(0,[z16,z1,z3,z4,z180,z6]),(0,[z101,z1,z2,z369,z4,z5]),(0,[z1,z2,z3,z4,z920,z6])],[(0,[z1,z3,z4,z5,z6,z921]),(0,[z1,z922,z4,z5,z6,z329]),(0,[z81,z1,z3,z4,z5,z237]),(0,[z1,z2,z3,z923,z5,z6]),(0,[z342,z16,z1,z3,z4,z5]),(0,[z924,z1,z3,z4,z5,z6])],[(0,[z1,z3,z20,z4,z6,z91])],[(0,[z1,z3,z925,z4,z5,z6]),(0,[z81,z1,z3,z4,z5,z22]),(0,[z110,z1,z360,z64,z5,z6])],[(0,[z1,z2,z3,z926,z5,z6]),(0,[z81,z1,z3,z4,z5,z112]),(0,[z110,z1,z20,z64,z5,z6]),(0,[z2,z3,z4,z5,z927,z6]),(0,[z1,z99,z3,z711,z5,z6]),(0,[z1,z3,z928,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z823])],[(0,[z131,z487,z2,z4,z5,z6]),(0,[z1,z929,z3,z4,z5,z6]),(0,[z1,z3,z930,z4,z5,z6]),(0,[z1,z3,z20,z193,z5,z6]),(0,[z1,z3,z100,z4,z5,z22]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z1,z3,z932,z4,z5,z6])],[(0,[z33,z81,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z933])],[(0,[z1,z2,z3,z4,z314,z5]),(0,[z1,z934,z4,z5,z249,z6]),(0,[z1,z2,z4,z935,z60,z6]),(0,[z1,z3,z126,z440,z17,z4])],[(0,[z110,z1,z2,z286,z5,z6]),(0,[z181,z2,z3,z439,z4,z5]),(0,[z1,z99,z360,z3,z5,z6]),(0,[z16,z1,z936,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z937])],[(0,[z1,z3,z827,z4,z5,z6]),(0,[z355,z1,z220,z20,z4,z5]),(0,[z341,z2,z3,z4,z112,z6]),(0,[z200,z1,z4,z5,z22,z6]),(0,[z1,z528,z3,z4,z5,z6])],[(0,[z93,z148,z1,z20,z5,z6]),(0,[z1,z2,z3,z938,z4,z6])],[(0,[z1,z939,z3,z4,z5,z6]),(0,[z1,z3,z20,z847,z5,z6])],[(0,[z1,z2,z940,z4,z5,z6]),(0,[z81,z355,z1,z20,z4,z5]),(0,[z81,z81,z1,z3,z4,z5]),(0,[z1,z357,z3,z4,z346,z6]),(0,[z1,z3,z941,z5,z22,z6])]],
   [[(0,[z1,z2,z3,z942,z5,z6]),(0,[z49,z1,z2,z3,z4,z180]),(0,[z16,z1,z943,z4,z5,z6])],[(0,[z1,z944,z3,z4,z5,z6]),(0,[z1,z945,z3,z4,z5,z6]),(0,[z1,z3,z20,z4,z5,z744]),(0,[z946,z1,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z396])],[(0,[z1,z2,z3,z4,z947,z6]),(0,[z1,z2,z3,z382,z5,z6])],[(0,[z46,z1,z2,z3,z239,z6]),(0,[z341,z200,z2,z4,z112,z6]),(0,[z1,z3,z4,z5,z948,z6]),(0,[z1,z3,z4,z5,z949,z6]),(0,[z1,z3,z4,z186,z293,z237])],[(0,[z1,z3,z950,z4,z5,z6]),(0,[z951,z1,z3,z4,z5,z6])],[(0,[z1,z952,z3,z4,z5,z6]),(0,[z81,z1,z3,z4,z5,z56]),(0,[z1,z2,z3,z953,z5,z6]),(0,[z1,z3,z798,z5,z22,z6])],[(0,[z1,z2,z3,z4,z954,z6]),(0,[z1,z2,z3,z4,z955,z5]),(1,[z1,z2,z4,z5,z778])],[(0,[z1,z2,z3,z503,z4,z5]),(0,[z1,z2,z170,z4,z935,z6]),(0,[z1,z2,z105,z4,z5,z778])],[(0,[z1,z2,z3,z4,z361,z6]),(0,[z1,z3,z956,z4,z5,z6]),(0,[z46,z3,z20,z78,z5,z6]),(0,[z77,z1,z2,z503,z4,z5]),(0,[z148,z1,z3,z403,z20,z6])],[(0,[z1,z558,z3,z4,z5,z6]),(0,[z1,z384,z20,z4,z5,z6]),(0,[z46,z2,z3,z197,z78,z5]),(0,[z1,z2,z3,z239,z197,z4]),(0,[z1,z3,z4,z5,z957,z6]),(0,[z96,z1,z2,z4,z60,z6])],[(0,[z131,z254,z20,z4,z5,z6]),(0,[z1,z3,z958,z4,z5,z6]),(0,[z81,z63,z1,z3,z4,z5]),(0,[z1,z20,z4,z5,z243,z6]),(0,[z959,z1,z3,z20,z4,z6]),(0,[z81,z1,z170,z3,z4,z5]),(0,[z1,z105,z188,z4,z5,z56])],[(0,[z1,z960,z3,z4,z5,z6]),(0,[z961,z1,z3,z4,z5,z6]),(0,[z1,z3,z20,z197,z4,z5]),(0,[z1,z20,z4,z5,z249,z6])],[(0,[z1,z962,z3,z4,z5,z6]),(0,[z1,z2,z3,z612,z227,z6]),(0,[z1,z2,z3,z963,z4,z6])],[(0,[z1,z2,z3,z4,z964,z6]),(0,[z46,z2,z3,z78,z513,z6]),(0,[z1,z965,z3,z4,z5,z6]),(0,[z1,z3,z966,z4,z5,z6])],[(0,[z1,z2,z3,z17,z4,z555]),(0,[z1,z3,z967,z4,z5,z6])],[(0,[z1,z2,z3,z968,z5,z6]),(0,[z355,z1,z369,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z969]),(0,[z1,z2,z3,z970,z5,z6]),(0,[z971,z1,z2,z4,z5,z6]),(0,[z16,z1,z3,z318,z4,z5])]],
   [[(0,[z341,z3,z4,z112,z22,z6])],[(0,[z1,z2,z3,z29,z687,z6]),(0,[z1,z2,z3,z972,z4,z6])],[(0,[z131,z1,z220,z20,z4,z5]),(0,[z46,z2,z3,z19,z78,z6]),(0,[z1,z2,z3,z4,z973,z6]),(0,[z96,z1,z311,z4,z60,z6]),(0,[z1,z3,z4,z5,z6,z974])],[(0,[z1,z2,z114,z4,z5,z6]),(1,[z70,z81,z1,z3,z4]),(0,[z2,z3,z254,z220,z4,z5])],[(0,[z26,z81,z1,z3,z4,z5]),(0,[z1,z2,z3,z975,z4,z6]),(0,[z1,z3,z4,z8,z839,z6]),(0,[z16,z1,z3,z4,z5,z417]),(0,[z1,z3,z976,z4,z5,z6])],[(0,[z1,z3,z20,z4,z278,z6]),(0,[z1,z348,z3,z4,z5,z396]),(0,[z83,z1,z3,z711,z5,z6])],[(0,[z1,z977,z3,z4,z5,z6]),(0,[z1,z978,z3,z4,z5,z6]),(0,[z1,z54,z3,z459,z4,z6]),(0,[z1,z2,z3,z979,z5,z6]),(0,[z96,z16,z1,z4,z60,z6])],[(0,[z1,z2,z3,z4,z5,z980])],[(0,[z413,z2,z3,z47,z5,z6]),(0,[z81,z1,z3,z4,z5,z21]),(0,[z1,z3,z4,z5,z22,z466]),(0,[z1,z3,z981,z4,z5,z6])],[(0,[z1,z434,z3,z4,z5,z22]),(0,[z1,z2,z4,z5,z249,z6]),(0,[z83,z1,z360,z3,z5,z6])],[(0,[z1,z2,z3,z78,z361,z6]),(0,[z81,z28,z1,z3,z4,z5]),(0,[z608,z1,z20,z4,z5,z6]),(0,[z1,z3,z20,z893,z4,z5])],[(0,[z1,z2,z3,z4,z982,z6]),(0,[z1,z2,z3,z983,z5,z6])],[(0,[z1,z50,z167,z4,z5,z6]),(0,[z1,z2,z3,z447,z5,z6]),(0,[z49,z3,z4,z5,z22,z51]),(0,[z984,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z985,z6]),(0,[z1,z3,z4,z5,z6,z986])],[(0,[z1,z2,z3,z987,z5,z6]),(0,[z1,z3,z20,z79,z5,z6]),(0,[z53,z1,z3,z4,z5,z396])],[(0,[z96,z1,z20,z4,z60,z6]),(0,[z1,z3,z20,z4,z796,z5]),(0,[z1,z2,z755,z4,z5,z6]),(0,[z1,z3,z710,z4,z22,z6])],[(0,[z795,z1,z3,z4,z5,z6]),(0,[z1,z3,z988,z4,z5,z6]),(0,[z1,z989,z3,z4,z5,z6]),(0,[z1,z3,z20,z798,z5,z6]),(0,[z1,z50,z170,z4,z59,z6]),(0,[z1,z50,z3,z347,z4,z6]),(0,[z990,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z17,z153])]],
   [[(0,[z358,z194,z3,z4,z5,z6]),(0,[z1,z2,z3,z178,z24,z6]),(0,[z110,z1,z50,z64,z5,z6]),(0,[z16,z1,z3,z4,z5,z605])],[(0,[z46,z16,z3,z78,z5,z6]),(0,[z1,z2,z3,z612,z5,z6]),(0,[z1,z991,z3,z4,z5,z6]),(0,[z1,z4,z5,z104,z6,z329]),(0,[z1,z311,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z992])],[(0,[z1,z2,z3,z993,z5,z6]),(0,[z261,z3,z4,z5,z22,z6])],[],[(0,[z501,z1,z3,z4,z5,z22]),(0,[z1,z2,z3,z239,z503,z4]),(0,[z1,z2,z3,z459,z4,z6])],[(0,[z1,z3,z994,z4,z5,z6]),(0,[z46,z2,z3,z439,z5,z6]),(0,[z81,z1,z3,z47,z4,z5]),(0,[z1,z3,z995,z4,z5,z6]),(0,[z1,z54,z3,z490,z5,z6]),(0,[z16,z1,z996,z4,z5,z6]),(0,[z1,z3,z997,z4,z5,z6])],[(0,[z281,z1,z20,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z998]),(0,[z1,z3,z4,z5,z999,z6])],[(0,[z26,z799,z3,z4,z5,z6]),(0,[z1,z4,z214,z5,z249,z6])],[(0,[z1,z3,z4,z5,z22,z531]),(0,[z16,z1,z3,z4,z5,z463]),(0,[z1,z2,z3,z821,z4,z237])],[(0,[z70,z3,z254,z20,z4,z6]),(0,[z1,z2,z3,z43,z6,z124]),(0,[z1,z2,z1000,z4,z5,z6])],[(0,[z1,z20,z4,z5,z6,z329]),(0,[z1,z54,z4,z5,z6,z329]),(0,[z16,z1,z3,z628,z4,z5]),(0,[z1,z1001,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1002]),(0,[z1,z2,z3,z220,z4,z5]),(0,[z1,z2,z1003,z64,z5,z6])],[(0,[z1,z731,z3,z4,z5,z6]),(0,[z2,z3,z47,z722,z5,z6]),(0,[z3,z254,z4,z5,z210,z6]),(0,[z81,z1004,z1,z3,z4,z5]),(0,[z1,z3,z20,z4,z186,z237]),(0,[z1005,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1006,z6]),(0,[z1,z118,z105,z4,z5,z56])],[(0,[z131,z148,z1,z20,z5,z6]),(0,[z1,z3,z4,z1007,z5,z6]),(0,[z1,z2,z3,z4,z6,z1008]),(0,[z28,z1,z2,z3,z178,z6])],[],[(0,[z1,z3,z1009,z4,z5,z6])]],
   [[(0,[z1,z3,z7,z5,z6,z380]),(0,[z1,z2,z3,z1010,z5,z6])],[(0,[z1,z1011,z3,z4,z5,z6]),(0,[z1,z3,z4,z1012,z5,z6]),(0,[z1,z255,z3,z4,z5,z396]),(0,[z1,z3,z152,z4,z5,z6])],[(0,[z1,z2,z3,z1013,z5,z6]),(0,[z1,z3,z20,z4,z314,z5])],[(0,[z1,z2,z3,z4,z1014,z6]),(0,[z1,z3,z202,z5,z210,z6]),(0,[z1,z1015,z3,z4,z5,z6]),(0,[z1,z3,z152,z4,z180,z6])],[(0,[z16,z1,z3,z4,z5,z6]),(0,[z355,z2,z132,z4,z5,z6]),(0,[z1,z2,z3,z1016,z4,z5]),(0,[z341,z3,z20,z4,z112,z6]),(0,[z33,z1,z3,z161,z4,z6])],[(0,[z1017,z1,z2,z4,z5,z6]),(0,[z16,z1,z3,z403,z4,z6]),(0,[z1,z3,z18,z171,z5,z6]),(0,[z1,z2,z3,z9,z5,z417])],[(1,[z148,z261,z3,z5,z6]),(0,[z81,z1,z3,z202,z5,z6]),(0,[z1,z50,z3,z126,z17,z4]),(0,[z402,z1,z369,z4,z5,z6]),(0,[z1,z3,z1018,z4,z5,z6])],[(0,[z355,z254,z20,z4,z5,z6]),(0,[z1,z3,z20,z828,z4,z5]),(0,[z130,z3,z4,z5,z6,z65]),(0,[z1,z3,z4,z5,z1019,z6])],[(0,[z1,z2,z4,z5,z6,z329]),(0,[z81,z1,z3,z403,z20,z4])],[(0,[z81,z1,z3,z4,z30,z5]),(0,[z35,z1,z2,z3,z6,z124])],[(0,[z1,z2,z1020,z4,z5,z6]),(0,[z1,z3,z20,z382,z5,z6]),(0,[z81,z1,z3,z4,z5,z51]),(0,[z835,z3,z20,z4,z5,z6]),(0,[z16,z1,z105,z3,z4,z5]),(0,[z110,z1,z73,z64,z5,z6]),(0,[z1,z3,z1021,z4,z5,z6])],[],[(0,[z1,z3,z4,z314,z5,z22])],[(0,[z1,z2,z3,z1022,z5,z6]),(0,[z1,z3,z4,z5,z104,z6]),(0,[z1,z2,z3,z1023,z4,z6]),(0,[z261,z3,z202,z20,z5,z6]),(0,[z1,z3,z786,z20,z4,z6]),(0,[z81,z1,z3,z20,z4,z5]),(0,[z1,z1024,z3,z4,z5,z6]),(0,[z70,z1,z3,z202,z20,z6]),(0,[z81,z1,z3,z202,z4,z5]),(0,[z81,z1,z99,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1025]),(0,[z1,z3,z1026,z4,z5,z6])],[(0,[z3,z20,z4,z5,z927,z6]),(0,[z70,z1,z3,z4,z22,z6]),(0,[z70,z81,z1,z2,z3,z4]),(0,[z1027,z1,z2,z4,z5,z6]),(0,[z16,z1,z3,z29,z24,z6])],[(0,[z131,z2,z156,z4,z5,z6]),(0,[z1,z2,z3,z1028,z5,z6]),(0,[z1029,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z163,z347,z6])]],
   [[(1,[z2,z940,z4,z5,z6]),(0,[z101,z1,z4,z5,z6,z376]),(0,[z1,z3,z4,z5,z6,z1030])],[(0,[z26,z1,z156,z4,z5,z6]),(0,[z26,z3,z4,z5,z6,z664]),(0,[z70,z261,z1,z3,z4,z6]),(0,[z81,z1,z3,z4,z186,z5]),(0,[z70,z16,z1,z3,z4,z6])],[(0,[z169,z1,z2,z4,z5,z6]),(0,[z802,z1,z3,z20,z4,z5]),(0,[z1,z3,z4,z5,z22,z290]),(0,[z16,z1,z3,z4,z5,z187]),(0,[z16,z1,z3,z153,z5,z6])],[(0,[z1,z2,z3,z1031,z5,z6]),(0,[z16,z1,z3,z239,z4,z6]),(0,[z1,z3,z1032,z4,z5,z6]),(0,[z181,z2,z4,z5,z329,z55]),(0,[z101,z16,z1,z369,z4,z5]),(0,[z258,z1,z3,z4,z613,z6])],[(0,[z77,z1,z4,z5,z22,z6]),(0,[z1,z3,z20,z963,z4,z6]),(0,[z16,z1,z3,z4,z5,z782])],[(0,[z1,z344,z3,z4,z5,z6]),(0,[z1,z1033,z3,z4,z5,z6]),(0,[z1,z1034,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1035]),(0,[z1,z2,z3,z821,z4,z5])],[(0,[z1,z2,z4,z5,z6,z778])],[(0,[z1,z2,z1036,z4,z5,z6]),(0,[z1,z3,z197,z4,z5,z22]),(0,[z1,z3,z20,z968,z5,z6]),(0,[z96,z1,z50,z4,z60,z6]),(0,[z1,z3,z9,z5,z66,z21])],[(0,[z83,z1,z3,z587,z5,z6]),(0,[z1,z2,z105,z4,z5,z56])],[(0,[z26,z27,z156,z4,z5,z6]),(0,[z261,z177,z3,z4,z5,z6])],[(0,[z131,z1,z97,z4,z5,z6]),(0,[z1,z2,z3,z9,z552,z5]),(0,[z1,z2,z3,z1037,z5,z6])],[(0,[z567,z1,z20,z4,z5,z6]),(0,[z1,z2,z4,z59,z935,z6]),(0,[z1,z3,z1038,z4,z5,z6]),(0,[z1,z2,z3,z30,z6,z91])],[(0,[z1,z2,z3,z1039,z4,z5]),(0,[z81,z1,z3,z133,z4,z5]),(0,[z81,z355,z1,z3,z4,z5]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z49,z1,z2,z3,z79,z5]),(0,[z1,z2,z3,z403,z202,z6]),(0,[z1,z2,z3,z4,z6,z1041]),(0,[z1,z50,z3,z9,z5,z21])],[(0,[z70,z355,z1,z20,z4,z6]),(0,[z2,z3,z4,z722,z5,z6]),(0,[z1,z2,z3,z1042,z5,z6]),(0,[z1,z50,z202,z20,z5,z6]),(0,[z70,z81,z1,z3,z4,z6])],[(0,[z1,z2,z3,z1043,z5,z6]),(0,[z144,z3,z4,z5,z6,z87])],[(0,[z131,z397,z2,z4,z5,z6]),(0,[z1,z3,z1044,z4,z5,z6]),(0,[z81,z1,z3,z299,z4,z5]),(0,[z1,z3,z4,z5,z6,z1045]),(0,[z1,z2,z3,z62,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z1046,z6]),(0,[z101,z1,z4,z5,z87,z61])],[(0,[z1,z2,z1047,z4,z5,z6]),(0,[z1,z2,z3,z29,z537,z6]),(0,[z148,z70,z1,z3,z5,z6]),(0,[z1,z3,z20,z4,z876,z6])],[(0,[z181,z3,z20,z4,z5,z55])],[(0,[z1,z2,z3,z4,z5,z1048]),(0,[z1,z3,z4,z5,z1049,z6]),(0,[z131,z20,z4,z5,z51,z6]),(0,[z131,z544,z2,z4,z5,z6]),(0,[z2,z132,z940,z4,z5,z6]),(0,[z1,z3,z20,z5,z6,z881]),(0,[z148,z1,z3,z5,z22,z6]),(0,[z144,z3,z4,z5,z22,z6])],[(0,[z1,z2,z3,z43,z612,z6]),(0,[z200,z1,z4,z214,z5,z6]),(0,[z1,z2,z3,z4,z5,z757])],[(0,[z1,z2,z3,z1050,z5,z6]),(0,[z2,z940,z133,z4,z5,z6]),(0,[z28,z1,z2,z3,z4,z314]),(0,[z81,z1,z3,z369,z4,z5]),(0,[z1,z3,z386,z4,z5,z22]),(0,[z1,z2,z4,z5,z56,z778])],[(1,[z81,z3,z254,z4,z5]),(0,[z1051,z2,z3,z4,z5,z6]),(0,[z101,z1,z4,z5,z22,z61]),(0,[z1,z2,z1052,z4,z5,z6]),(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1,z238,z3,z62,z5,z6])],[(0,[z137,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z1054,z5,z6]),(0,[z1,z2,z3,z178,z6,z124]),(0,[z144,z2,z3,z4,z123,z6])],[(0,[z1,z3,z1055,z4,z5,z6]),(0,[z3,z254,z20,z4,z5,z6]),(0,[z1,z50,z523,z4,z5,z6]),(0,[z1,z2,z3,z4,z1056,z6]),(0,[z1,z105,z3,z369,z4,z5]),(0,[z1,z3,z4,z5,z1057,z6])],[(0,[z1,z1058,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z667]),(0,[z1,z1059,z3,z4,z5,z6]),(0,[z1,z3,z188,z4,z5,z6])],[(0,[z1,z2,z3,z1060,z4,z5]),(0,[z1,z3,z1061,z4,z5,z6]),(0,[z1,z105,z4,z5,z22,z56]),(0,[z1062,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1063,z6])],[(0,[z1,z3,z1064,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z40]),(0,[z1,z2,z129,z299,z5,z6]),(0,[z1065,z1,z3,z4,z5,z6])],[(0,[z200,z1,z2,z84,z4,z5]),(0,[z49,z2,z3,z102,z4,z5]),(0,[z1,z1066,z3,z4,z5,z6])],[],[(0,[z131,z16,z133,z4,z5,z6]),(0,[z1,z3,z4,z1067,z5,z6]),(0,[z130,z1,z3,z163,z5,z6])]],
   [[(0,[z81,z1,z194,z3,z4,z5]),(0,[z1,z50,z3,z4,z513,z6]),(0,[z1,z4,z1068,z5,z249,z6]),(0,[z70,z1,z3,z403,z4,z6]),(0,[z1,z3,z1069,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1070])],[(0,[z16,z49,z3,z4,z5,z51]),(0,[z1,z50,z13,z4,z5,z6]),(0,[z1,z3,z20,z43,z6,z124]),(0,[z1,z3,z4,z5,z6,z87]),(0,[z1,z3,z72,z4,z34,z6]),(0,[z1071,z3,z4,z5,z22,z6])],[(0,[z1,z2,z3,z1072,z4,z6]),(0,[z1,z3,z4,z5,z6,z1073])],[(0,[z46,z50,z3,z78,z5,z6]),(0,[z1074,z1,z2,z4,z5,z6])],[(0,[z45,z81,z1,z3,z4,z5])],[(0,[z1,z3,z4,z5,z1075,z6]),(0,[z148,z1,z50,z20,z5,z6]),(0,[z3,z20,z4,z5,z6,z65]),(0,[z1,z3,z1076,z4,z5,z6]),(0,[z1,z3,z768,z4,z5,z6])],[(0,[z1,z3,z4,z5,z22,z6]),(0,[z1,z2,z3,z1077,z5,z6]),(0,[z1,z1078,z3,z4,z5,z6]),(0,[z1,z3,z1079,z4,z5,z6]),(0,[z130,z1,z3,z193,z5,z6]),(0,[z1,z2,z3,z442,z6,z124])],[(0,[z1,z2,z3,z4,z1080,z6]),(0,[z1,z1081,z3,z4,z5,z6])],[(0,[z1,z2,z4,z59,z419,z6]),(0,[z83,z81,z1,z3,z4,z5]),(0,[z1,z1082,z3,z4,z5,z6])],[(0,[z1,z1083,z3,z4,z5,z6]),(0,[z1,z3,z1084,z4,z5,z6]),(0,[z342,z1,z20,z4,z5,z6]),(0,[z1,z2,z3,z315,z6,z124])],[(0,[z1,z2,z3,z1085,z5,z6]),(0,[z93,z81,z1,z20,z4,z5]),(0,[z1,z2,z3,z1086,z5,z6]),(0,[z1,z3,z9,z5,z22,z21]),(0,[z1,z2,z3,z4,z123,z6])],[(0,[z181,z16,z3,z4,z5,z55]),(0,[z1,z3,z20,z490,z5,z6]),(0,[z81,z1,z3,z4,z1087,z5])],[(0,[z1088,z2,z3,z4,z5,z6])],[(0,[z1,z317,z20,z4,z5,z6]),(0,[z1,z369,z4,z5,z56,z6])],[(0,[z1,z369,z4,z64,z5,z6])],[(0,[z1,z50,z3,z19,z4,z6]),(0,[z181,z2,z3,z79,z5,z55]),(0,[z1,z3,z20,z923,z5,z6]),(0,[z16,z1,z3,z188,z4,z5]),(0,[z1,z1089,z3,z4,z5,z6])]],
   [[(0,[z800,z1,z3,z197,z4,z5]),(0,[z1090,z1,z3,z4,z5,z6])],[(0,[z46,z2,z3,z722,z5,z6]),(0,[z2,z3,z4,z5,z6,z834]),(0,[z1091,z1,z3,z4,z5,z6])],[(0,[z70,z1,z50,z3,z4,z6]),(0,[z608,z453,z3,z4,z5,z6]),(0,[z1,z1092,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1093,z6]),(0,[z81,z261,z3,z4,z5,z6]),(0,[z1,z3,z1094,z4,z5,z6]),(0,[z16,z1,z170,z4,z59,z6]),(0,[z16,z1,z3,z347,z4,z6]),(1,[z1,z3,z4,z5,z782])],[(0,[z148,z1,z2,z3,z5,z6]),(0,[z1,z50,z3,z4,z1095,z6]),(0,[z1,z3,z4,z180,z22,z6])],[(0,[z1,z2,z3,z79,z278,z6]),(0,[z1,z3,z1096,z4,z5,z6]),(0,[z1,z2,z3,z1097,z5,z6])],[(0,[z1,z3,z4,z1098,z5,z6]),(0,[z200,z1,z2,z178,z5,z6]),(0,[z1,z2,z4,z278,z6,z329]),(0,[z1,z2,z844,z4,z5,z6]),(0,[z1,z3,z161,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z782])],[(0,[z355,z1,z97,z4,z5,z6]),(0,[z174,z1,z2,z3,z9,z5]),(0,[z1,z3,z4,z5,z1099,z6]),(0,[z1,z3,z4,z22,z6,z91]),(0,[z1,z2,z3,z1100,z4,z5])],[(0,[z1,z50,z3,z79,z5,z6]),(0,[z1,z3,z1101,z4,z5,z6])],[(0,[z1,z3,z19,z381,z4,z6]),(0,[z1,z2,z1102,z4,z5,z6]),(0,[z1,z2,z3,z1103,z5,z6]),(0,[z101,z1,z528,z4,z5,z61])],[(0,[z2,z254,z156,z4,z5,z6]),(0,[z1,z2,z3,z178,z5,z6]),(0,[z1,z2,z3,z24,z454,z6]),(0,[z70,z1,z97,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z718]),(0,[z1,z2,z3,z24,z6,z823])],[(0,[z70,z67,z1,z3,z4,z6]),(0,[z1,z1104,z3,z4,z5,z6]),(0,[z1,z3,z4,z278,z104,z6]),(0,[z1,z364,z20,z4,z5,z6]),(0,[z1,z50,z307,z4,z5,z6]),(0,[z1,z2,z3,z773,z5,z6])],[(0,[z1,z2,z3,z836,z5,z6]),(0,[z1,z2,z3,z239,z29,z6]),(0,[z341,z1,z2,z3,z178,z6])],[(0,[z1,z114,z20,z4,z5,z6]),(0,[z49,z2,z3,z4,z5,z51]),(0,[z148,z1,z2,z3,z220,z5]),(0,[z1,z2,z3,z1105,z4,z6]),(0,[z101,z1,z2,z4,z123,z61]),(0,[z1,z1106,z3,z4,z5,z6])],[(0,[z2,z3,z940,z4,z5,z6]),(0,[z148,z33,z1,z3,z5,z6]),(0,[z16,z1,z3,z4,z5,z121])],[(0,[z1,z3,z1107,z4,z5,z6])]],
   [[(0,[z46,z2,z3,z503,z78,z5]),(0,[z1,z2,z4,z1108,z5,z6]),(0,[z341,z2,z3,z315,z4,z6])],[(0,[z1,z2,z3,z1109,z5,z6]),(0,[z1,z1110,z3,z4,z5,z6]),(0,[z1,z3,z202,z20,z5,z6]),(0,[z1111,z1,z3,z4,z5,z6])],[(0,[z1,z3,z20,z503,z4,z5]),(0,[z1,z2,z3,z4,z5,z1112]),(0,[z1,z1113,z3,z4,z5,z6])],[(0,[z261,z2,z3,z4,z5,z6]),(0,[z1,z3,z1114,z4,z5,z6]),(0,[z1,z3,z20,z4,z361,z6]),(0,[z1,z922,z3,z4,z5,z6]),(0,[z70,z1,z3,z4,z34,z6]),(0,[z1115,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1116,z5,z6]),(0,[z1,z2,z3,z4,z1117,z6]),(0,[z131,z133,z20,z4,z5,z6]),(0,[z1,z3,z4,z5,z1118,z6]),(0,[z1,z3,z1119,z4,z5,z6]),(0,[z1,z3,z403,z202,z20,z6]),(0,[z1,z3,z20,z4,z6,z1041]),(0,[z261,z2,z3,z403,z4,z6]),(0,[z2,z3,z4,z1120,z5,z6]),(0,[z1,z2,z3,z5,z6,z861])],[(0,[z131,z2,z940,z4,z5,z6]),(0,[z1121,z1,z3,z612,z5,z6]),(0,[z1,z3,z403,z4,z22,z6]),(0,[z1,z1122,z3,z4,z5,z6]),(0,[z1123,z1,z3,z4,z5,z6])],[(0,[z1,z225,z3,z4,z5,z6]),(0,[z1124,z81,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z1125]),(0,[z1,z2,z3,z1003,z5,z6])],[(0,[z1,z2,z3,z1126,z5,z6]),(0,[z261,z50,z20,z4,z5,z6]),(0,[z16,z1,z3,z768,z4,z5])],[(0,[z148,z1,z360,z3,z5,z6]),(0,[z1127,z2,z3,z4,z5,z6]),(0,[z231,z1,z3,z4,z5,z6])],[(0,[z148,z81,z1,z3,z20,z5]),(0,[z1,z3,z510,z4,z5,z22])],[(0,[z1,z50,z4,z472,z5,z6]),(0,[z200,z1,z1078,z4,z5,z6]),(0,[z1,z2,z490,z5,z6,z329]),(0,[z148,z261,z3,z20,z5,z6]),(0,[z81,z1,z3,z3,z4,z5])],[(0,[z1,z2,z3,z24,z361,z6]),(0,[z70,z1,z3,z20,z4,z6])],[(0,[z341,z2,z3,z4,z432,z6]),(0,[z1,z3,z20,z972,z4,z6]),(0,[z81,z1,z430,z3,z4,z5])],[(0,[z26,z3,z4,z5,z230,z6]),(0,[z81,z2,z3,z254,z4,z5]),(0,[z1,z3,z4,z5,z6,z1128])],[(0,[z1,z2,z3,z1129,z5,z6]),(0,[z732,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z505]),(0,[z261,z3,z403,z20,z4,z6]),(0,[z1,z2,z936,z4,z5,z6]),(0,[z1,z3,z1130,z4,z5,z6])],[(0,[z1,z50,z156,z4,z5,z6]),(0,[z1,z1131,z3,z4,z5,z6]),(0,[z1,z3,z490,z5,z104,z6]),(0,[z1,z2,z3,z4,z1132,z5]),(0,[z1,z50,z3,z163,z5,z6]),(0,[z16,z1,z3,z4,z5,z692]),(0,[z1,z3,z4,z8,z6,z147])]],
   [[(0,[z67,z3,z217,z4,z5,z6]),(0,[z131,z1,z827,z4,z5,z6]),(0,[z1,z3,z4,z5,z1133,z6]),(0,[z341,z16,z3,z4,z112,z6]),(0,[z1,z129,z299,z5,z22,z6])],[(0,[z1,z1134,z3,z4,z5,z6]),(0,[z1,z1135,z3,z4,z5,z6]),(0,[z1,z3,z20,z979,z5,z6]),(0,[z1,z2,z3,z1136,z4,z5]),(0,[z1,z3,z4,z291,z6,z147]),(0,[z110,z1,z2,z508,z5,z6])],[(0,[z1,z2,z3,z612,z112,z6]),(0,[z169,z16,z1,z4,z5,z6]),(0,[z96,z1,z97,z4,z60,z6]),(0,[z1,z1137,z3,z4,z5,z6])],[(0,[z1,z322,z3,z4,z5,z6]),(0,[z1,z2,z1138,z4,z5,z6]),(0,[z1,z1139,z3,z4,z5,z6]),(0,[z53,z1,z3,z4,z5,z6]),(0,[z1,z50,z3,z4,z6,z91]),(0,[z1,z2,z943,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1140])],[(0,[z1,z2,z3,z1141,z5,z6]),(0,[z1,z2,z3,z4,z1142,z6]),(0,[z1,z2,z3,z1143,z4,z5]),(0,[z355,z1,z430,z4,z5,z6]),(0,[z1,z2,z3,z4,z1144,z6]),(0,[z1,z2,z3,z612,z186,z6]),(0,[z3,z254,z220,z20,z4,z5]),(1,[z81,z1,z3,z403,z4]),(0,[z144,z101,z2,z4,z5,z61])],[(0,[z1,z2,z3,z1145,z5,z6]),(1,[z2,z3,z4,z5,z757]),(0,[z169,z1,z1135,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z376]),(0,[z199,z412,z3,z4,z5,z6]),(0,[z1146,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z30,z361,z6]),(0,[z81,z1,z3,z4,z5,z60]),(0,[z1,z50,z3,z193,z5,z6])],[(0,[z1,z3,z20,z447,z5,z6]),(0,[z1,z2,z1147,z4,z5,z6]),(0,[z1148,z2,z3,z4,z5,z6]),(0,[z139,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1149,z6])],[(0,[z1,z3,z1150,z4,z5,z6])],[(0,[z67,z177,z3,z4,z5,z6]),(0,[z1,z50,z3,z202,z5,z6]),(0,[z53,z1,z105,z3,z4,z5]),(0,[z1,z13,z844,z4,z5,z6]),(0,[z1151,z2,z3,z4,z5,z6]),(0,[z1,z238,z3,z153,z5,z6])],[(0,[z169,z1,z20,z4,z5,z6]),(0,[z1,z20,z4,z606,z5,z6]),(0,[z1,z97,z3,z4,z5,z6])],[(0,[z67,z451,z3,z4,z5,z6]),(0,[z1,z1152,z3,z4,z5,z6]),(0,[z16,z1,z128,z3,z4,z5])],[(0,[z81,z1,z27,z3,z4,z5]),(0,[z1,z3,z20,z612,z5,z6]),(0,[z93,z261,z20,z4,z5,z6])],[(0,[z77,z1,z381,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z918])],[(0,[z1,z50,z403,z20,z4,z6]),(0,[z81,z1,z3,z220,z4,z5]),(0,[z1,z2,z3,z29,z6,z823])],[(0,[z1,z3,z4,z1153,z5,z6]),(0,[z1,z3,z20,z459,z4,z6]),(0,[z81,z1,z3,z4,z301,z5]),(0,[z83,z1,z3,z202,z5,z6]),(0,[z777,z1,z2,z3,z4,z6]),(0,[z1,z255,z3,z188,z4,z5]),(0,[z352,z1,z4,z5,z6,z376])]],
   [[(0,[z1,z2,z1154,z4,z5,z6]),(0,[z1,z1155,z3,z4,z5,z6]),(0,[z1156,z81,z1,z3,z4,z5]),(0,[z16,z1,z3,z9,z5,z21])],[(0,[z46,z2,z472,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z1157])],[(0,[z67,z617,z3,z4,z5,z6]),(0,[z1,z322,z3,z239,z4,z6]),(0,[z1,z929,z4,z472,z5,z6]),(0,[z1,z1158,z3,z4,z5,z6]),(0,[z1,z3,z440,z62,z5,z6])],[(0,[z26,z27,z114,z4,z5,z6]),(0,[z1,z2,z3,z1159,z5,z6]),(0,[z77,z1,z1160,z4,z5,z6]),(0,[z1,z3,z4,z761,z22,z6])],[(0,[z341,z2,z3,z4,z314,z112]),(0,[z341,z1,z2,z3,z4,z314]),(0,[z1,z2,z3,z84,z4,z5]),(0,[z1,z3,z4,z278,z22,z6]),(0,[z101,z16,z1,z105,z4,z5])],[(0,[z1,z89,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z74])],[(0,[z1161,z1,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z15])],[(0,[z1,z2,z299,z443,z5,z6])],[(0,[z1,z934,z3,z4,z5,z6])],[(0,[z1,z50,z3,z197,z4,z5]),(0,[z1,z3,z1162,z4,z5,z6])],[(0,[z131,z1,z430,z4,z5,z6]),(0,[z181,z2,z3,z4,z278,z55]),(0,[z261,z3,z38,z4,z5,z6])],[(0,[z1,z2,z3,z1163,z5,z6]),(0,[z355,z132,z4,z5,z22,z6]),(0,[z1,z118,z3,z4,z5,z6]),(0,[z81,z1,z3,z7,z4,z5]),(0,[z83,z1,z3,z271,z5,z6])],[(0,[z148,z3,z254,z20,z5,z6]),(1,[z81,z1,z3,z202,z5]),(1,[z1,z3,z4,z839,z6])],[(0,[z1,z2,z4,z5,z6,z1164]),(0,[z181,z50,z3,z4,z5,z55]),(0,[z148,z70,z1,z2,z3,z6])],[(0,[z1,z1165,z3,z4,z5,z6]),(0,[z2,z3,z193,z5,z6,z65])],[(0,[z1,z3,z4,z210,z6,z718]),(0,[z1,z2,z3,z1166,z5,z6]),(0,[z1,z3,z4,z5,z6,z1167])]],
   [[(0,[z1,z20,z4,z643,z5,z6]),(0,[z33,z261,z3,z4,z5,z6]),(0,[z16,z1,z3,z616,z4,z5])],[(0,[z2,z132,z4,z5,z6,z583]),(0,[z1168,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1169]),(0,[z1,z3,z153,z5,z22,z6])],[(0,[z355,z2,z940,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1170]),(0,[z1,z2,z1171,z4,z5,z6]),(0,[z1,z50,z3,z4,z278,z6]),(0,[z1,z3,z18,z39,z5,z6]),(0,[z1,z2,z3,z4,z186,z113])],[(0,[z144,z2,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z513,z6]),(0,[z1,z3,z4,z314,z214,z5]),(0,[z1,z331,z20,z4,z5,z6]),(0,[z96,z81,z1,z3,z4,z5]),(0,[z1,z20,z4,z5,z652,z6]),(0,[z1,z20,z508,z4,z5,z6]),(0,[z1,z493,z20,z4,z5,z6])],[(0,[z63,z1,z2,z3,z197,z5]),(0,[z1,z3,z84,z866,z4,z5]),(0,[z49,z3,z20,z4,z5,z51]),(0,[z235,z261,z20,z4,z5,z6]),(0,[z1,z3,z798,z5,z210,z6]),(0,[z1,z2,z3,z4,z5,z1172]),(0,[z1,z2,z105,z641,z4,z5]),(1,[z1,z2,z1003,z5,z6])],[(0,[z1,z3,z239,z381,z4,z6]),(1,[z148,z70,z1,z3,z6]),(0,[z1,z3,z220,z188,z4,z5]),(0,[z1,z2,z3,z715,z4,z6]),(0,[z1,z1173,z3,z4,z5,z6])],[(0,[z1,z1174,z3,z4,z5,z6]),(0,[z1,z255,z3,z4,z5,z782]),(0,[z1,z3,z4,z1175,z22,z6]),(0,[z1,z2,z3,z17,z421,z4])],[(0,[z1,z1176,z3,z4,z5,z6]),(0,[z1,z3,z490,z5,z22,z6])],[(0,[z1,z54,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1177])],[(0,[z1,z3,z1178,z20,z5,z6]),(0,[z1179,z81,z1,z3,z4,z5]),(0,[z1,z99,z3,z356,z5,z6])],[(0,[z261,z3,z20,z4,z5,z6]),(0,[z101,z16,z1,z3,z4,z5]),(0,[z16,z3,z4,z5,z6,z65])],[(0,[z16,z1,z3,z4,z5,z158]),(0,[z1,z2,z3,z178,z84,z5]),(0,[z1,z1180,z3,z4,z5,z6]),(0,[z1181,z2,z3,z4,z5,z6]),(0,[z1,z170,z161,z4,z59,z6])],[],[(0,[z1,z3,z4,z214,z5,z6]),(0,[z261,z3,z7,z4,z5,z6]),(0,[z50,z3,z4,z5,z6,z65]),(0,[z1,z1182,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1183])],[(0,[z1,z3,z381,z4,z5,z6]),(0,[z1184,z2,z3,z4,z5,z6]),(0,[z1185,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1186])]],
   [[(0,[z1,z2,z3,z4,z1187,z6]),(0,[z148,z1,z3,z5,z210,z6]),(0,[z1,z20,z4,z676,z5,z6]),(0,[z150,z1,z3,z71,z5,z6]),(0,[z1,z284,z3,z4,z6,z91])],[(0,[z1,z2,z3,z1188,z4,z6]),(0,[z1,z2,z3,z4,z314,z124])],[(0,[z1071,z2,z3,z4,z5,z6]),(0,[z1,z50,z609,z4,z5,z6]),(0,[z1,z2,z3,z62,z186,z6])],[(0,[z67,z799,z3,z4,z5,z6]),(0,[z200,z1,z2,z4,z5,z6]),(0,[z16,z355,z132,z4,z5,z6]),(0,[z16,z1,z3,z19,z4,z6]),(0,[z169,z1,z50,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1189,z6]),(0,[z148,z16,z1,z3,z5,z6])],[(0,[z1,z3,z4,z5,z22,z698]),(0,[z1,z2,z3,z1190,z5,z6]),(0,[z1,z3,z4,z5,z22,z699]),(0,[z1,z225,z170,z4,z59,z6])],[(0,[z1,z2,z3,z1191,z5,z6]),(0,[z81,z1,z3,z43,z4,z5]),(0,[z1,z3,z4,z5,z396,z61]),(0,[z1192,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z217,z4,z5,z6]),(0,[z1193,z1,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z278]),(0,[z101,z81,z1,z3,z4,z5])],[(0,[z1,z2,z3,z1178,z5,z6]),(0,[z2,z3,z4,z865,z112,z6]),(0,[z1,z2,z3,z403,z4,z6]),(0,[z110,z1,z64,z5,z22,z6]),(0,[z96,z1,z2,z4,z935,z6])],[(0,[z131,z2,z522,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1194]),(0,[z1,z2,z3,z4,z180,z6])],[(0,[z1,z3,z20,z62,z5,z6]),(0,[z1,z50,z3,z4,z186,z237]),(0,[z1,z2,z129,z1003,z5,z6]),(0,[z1,z2,z3,z4,z935,z6])],[(0,[z1,z50,z20,z4,z5,z6]),(0,[z1,z3,z403,z4,z8,z6]),(0,[z1,z3,z7,z5,z6,z42])],[(0,[z16,z1,z3,z502,z4,z5]),(0,[z355,z2,z4,z5,z425,z6]),(0,[z1,z2,z3,z17,z612,z6])],[(0,[z1195,z1,z3,z4,z5,z6]),(0,[z81,z355,z1,z2,z4,z5]),(0,[z181,z1,z2,z3,z153,z5]),(0,[z16,z1,z3,z126,z17,z4]),(0,[z1,z3,z4,z5,z6,z1196])],[(0,[z46,z2,z3,z78,z361,z6]),(0,[z1071,z3,z4,z5,z210,z6]),(0,[z1,z3,z710,z4,z210,z6]),(0,[z1,z238,z3,z4,z5,z6]),(0,[z682,z1,z2,z3,z43,z6]),(0,[z1197,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1198,z4,z5,z6]),(0,[z81,z1,z3,z9,z4,z5])]],
   [[(0,[z1,z177,z3,z4,z5,z6]),(0,[z148,z355,z1,z20,z5,z6]),(0,[z1,z50,z3,z4,z314,z5]),(0,[z200,z16,z1,z4,z5,z6]),(0,[z1199,z1,z3,z4,z5,z6]),(0,[z81,z1,z3,z4,z59,z5]),(0,[z148,z81,z1,z3,z5,z6]),(0,[z1,z3,z4,z5,z839,z6])],[(0,[z1051,z3,z20,z4,z5,z6]),(0,[z81,z1,z3,z4,z5,z116]),(0,[z1,z3,z4,z839,z34,z6]),(0,[z101,z2,z4,z5,z65,z61])],[(0,[z341,z50,z3,z4,z112,z6]),(0,[z1,z3,z84,z4,z5,z22]),(0,[z1,z1200,z3,z4,z5,z6]),(0,[z261,z3,z4,z5,z210,z6]),(0,[z1,z3,z403,z20,z4,z6])],[(0,[z26,z3,z4,z416,z5,z6]),(0,[z81,z1,z3,z321,z4,z5]),(0,[z1,z430,z3,z4,z5,z6])],[(0,[z181,z131,z20,z4,z5,z6]),(0,[z131,z2,z549,z4,z5,z6]),(0,[z1,z3,z4,z5,z1201,z6]),(0,[z1,z1202,z3,z4,z5,z6]),(0,[z1,z1203,z3,z4,z5,z6])],[(0,[z1204,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1205]),(0,[z1,z20,z4,z5,z6,z583]),(1,[z1,z3,z711,z5,z6]),(0,[z1,z170,z369,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1206]),(0,[z144,z101,z2,z4,z5,z6]),(0,[z1,z2,z3,z153,z5,z6])],[(0,[z1,z2,z3,z239,z4,z6]),(0,[z1,z3,z4,z5,z6,z782]),(0,[z101,z1,z2,z347,z4,z61])],[(0,[z1,z3,z4,z361,z22,z6]),(0,[z1,z2,z4,z314,z5,z249]),(0,[z181,z2,z3,z4,z5,z757]),(0,[z148,z81,z1,z3,z4,z5]),(0,[z352,z16,z1,z3,z4,z5]),(0,[z1,z3,z440,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z782]),(0,[z101,z130,z1,z3,z4,z5])],[(0,[z200,z1,z20,z4,z5,z6]),(0,[z1,z50,z3,z382,z5,z6]),(0,[z81,z3,z254,z4,z5,z6]),(0,[z81,z1,z3,z4,z5,z124])],[(0,[z1,z1207,z3,z4,z5,z6]),(0,[z1,z3,z1208,z4,z5,z6]),(0,[z1,z1209,z3,z4,z5,z6]),(0,[z1,z2,z3,z126,z17,z62])],[(0,[z1,z2,z19,z4,z472,z6]),(0,[z1,z2,z3,z197,z19,z4]),(0,[z1,z1210,z3,z4,z5,z6]),(0,[z1,z3,z4,z711,z5,z6]),(0,[z1,z3,z1211,z5,z22,z6]),(0,[z1,z2,z4,z1003,z5,z6]),(0,[z101,z1,z2,z4,z5,z61])],[(0,[z131,z70,z1,z2,z4,z6]),(0,[z1,z3,z4,z5,z6,z1212]),(0,[z70,z2,z3,z254,z4,z6]),(0,[z2,z3,z4,z123,z6,z65]),(0,[z1,z2,z4,z1213,z5,z6])],[(0,[z1,z3,z20,z84,z4,z5]),(0,[z1,z1214,z3,z4,z5,z6]),(0,[z49,z618,z3,z4,z5,z51]),(0,[z254,z156,z20,z4,z5,z6]),(0,[z81,z261,z2,z3,z4,z5]),(0,[z1,z2,z3,z1215,z4,z5]),(0,[z1,z3,z4,z5,z6,z273])],[(0,[z67,z1,z156,z4,z5,z6]),(0,[z1,z3,z4,z5,z1216,z6]),(0,[z131,z81,z1,z20,z4,z5]),(0,[z1,z2,z3,z9,z5,z158]),(0,[z1,z3,z4,z5,z1217,z6]),(0,[z1,z369,z4,z5,z60,z6])],[(0,[z16,z1,z4,z472,z5,z6]),(0,[z2,z3,z347,z4,z6,z65])],[(0,[z1,z2,z3,z4,z1218,z6]),(0,[z1,z1219,z3,z4,z5,z6]),(0,[z148,z1,z2,z3,z403,z6]),(0,[z1,z1220,z3,z4,z5,z6])]],
   [[],[(0,[z1,z2,z3,z1221,z4,z5]),(0,[z70,z81,z1,z3,z4,z5]),(0,[z1222,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1223,z6]),(0,[z16,z1,z3,z4,z5,z677]),(0,[z1224,z2,z3,z4,z5,z6])],[(0,[z27,z3,z217,z4,z5,z6]),(0,[z1,z89,z13,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1225]),(0,[z355,z2,z254,z4,z5,z6]),(0,[z352,z81,z1,z3,z4,z5]),(0,[z16,z1,z3,z163,z5,z6]),(0,[z1,z1226,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1227]),(0,[z131,z50,z133,z4,z5,z6]),(0,[z1,z4,z472,z5,z22,z6]),(0,[z1,z3,z503,z723,z4,z5]),(0,[z1,z611,z20,z4,z5,z6])],[(0,[z736,z1,z2,z3,z5,z6]),(0,[z93,z1,z202,z20,z5,z6]),(0,[z1,z3,z20,z4,z123,z6]),(0,[z2,z3,z1228,z4,z5,z6]),(0,[z1,z3,z440,z153,z5,z6])],[(0,[z1,z3,z503,z381,z4,z5]),(0,[z1,z2,z3,z1229,z4,z6]),(1,[z81,z261,z3,z4,z5]),(0,[z1,z1230,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z829,z6]),(0,[z1,z2,z3,z1231,z5,z6])],[(0,[z1,z1232,z3,z4,z5,z6]),(0,[z81,z1,z3,z126,z4,z5]),(0,[z16,z1,z3,z4,z6,z91])],[(0,[z1,z1233,z3,z4,z5,z6])],[(0,[z1,z50,z114,z4,z5,z6]),(0,[z33,z1,z3,z4,z613,z6])],[(0,[z16,z1,z3,z4,z5,z302]),(0,[z1,z1234,z3,z84,z4,z5]),(0,[z16,z1,z3,z193,z5,z6]),(0,[z1,z3,z4,z5,z6,z1235]),(0,[z1236,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1237]),(0,[z2,z3,z722,z78,z5,z6]),(0,[z1238,z1,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z229]),(0,[z1239,z1,z3,z4,z5,z6])],[(0,[z27,z177,z3,z4,z5,z6]),(0,[z1,z2,z3,z47,z361,z6])],[(0,[z26,z3,z254,z4,z5,z6]),(0,[z682,z2,z3,z78,z5,z6]),(0,[z1,z4,z5,z22,z6,z329]),(0,[z1,z20,z4,z5,z6,z141]),(0,[z1,z2,z3,z1240,z5,z6]),(0,[z1,z2,z3,z126,z821,z4])],[(0,[z1,z3,z1241,z4,z5,z6]),(0,[z70,z1,z3,z4,z210,z6]),(0,[z70,z1,z3,z4,z207,z6]),(0,[z83,z1,z3,z171,z5,z6])],[(0,[z1,z1242,z3,z4,z5,z6]),(0,[z1,z50,z4,z5,z249,z6]),(0,[z101,z1,z20,z4,z5,z61]),(0,[z1,z3,z202,z7,z5,z6]),(0,[z1,z99,z3,z7,z5,z6]),(0,[z777,z16,z1,z3,z4,z6])]],
   [[(0,[z1,z3,z4,z1068,z5,z6]),(0,[z1,z3,z20,z1097,z5,z6]),(0,[z1,z305,z3,z4,z586,z6]),(0,[z16,z1,z3,z4,z5,z22]),(0,[z110,z1,z2,z1003,z5,z6])],[(0,[z1,z1243,z3,z4,z5,z6]),(0,[z1244,z1,z3,z4,z5,z6]),(0,[z181,z2,z3,z459,z4,z55])],[(0,[z2,z3,z254,z4,z5,z6]),(0,[z1,z50,z256,z4,z5,z6]),(0,[z96,z1,z4,z60,z22,z6]),(0,[z1,z2,z170,z154,z4,z6]),(0,[z1,z3,z1245,z4,z5,z6])],[(0,[z1,z2,z3,z197,z29,z5]),(0,[z1,z2,z3,z459,z490,z6]),(0,[z93,z1,z403,z20,z4,z6]),(0,[z2,z3,z254,z403,z4,z6]),(0,[z852,z2,z3,z4,z5,z6]),(0,[z1088,z3,z369,z4,z5,z6]),(0,[z144,z2,z3,z347,z4,z6])],[(0,[z341,z2,z3,z382,z112,z6]),(0,[z1,z2,z3,z1246,z5,z6]),(0,[z2,z3,z4,z733,z5,z6]),(0,[z1,z1247,z3,z4,z5,z6])],[(0,[z1,z2,z1248,z4,z5,z6]),(0,[z1,z3,z20,z178,z5,z6]),(0,[z148,z1,z50,z3,z5,z6]),(0,[z1,z3,z20,z4,z6,z718])],[(0,[z1,z1249,z3,z4,z5,z6]),(0,[z3,z4,z5,z210,z6,z834]),(0,[z1,z3,z4,z5,z6,z1250]),(0,[z1,z2,z129,z184,z5,z6])],[(0,[z261,z3,z220,z20,z4,z5]),(0,[z1,z2,z3,z710,z4,z6]),(0,[z1,z2,z170,z256,z4,z6])],[(0,[z1,z2,z3,z1251,z5,z6]),(0,[z1,z1160,z3,z4,z5,z6]),(0,[z1,z3,z1009,z197,z4,z5]),(0,[z1,z3,z784,z612,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1252]),(0,[z131,z2,z254,z4,z5,z6]),(0,[z70,z1,z3,z7,z4,z6]),(0,[z16,z81,z1,z3,z4,z5]),(0,[z1,z2,z129,z324,z5,z6])],[(0,[z1,z799,z3,z4,z5,z6]),(0,[z1,z322,z4,z472,z5,z6]),(0,[z1,z50,z3,z459,z4,z6]),(0,[z93,z81,z1,z3,z4,z5]),(0,[z1071,z3,z20,z4,z5,z6]),(0,[z1,z2,z4,z5,z935,z6])],[(0,[z1,z2,z996,z4,z5,z6]),(0,[z1,z3,z4,z1253,z5,z6]),(0,[z3,z20,z4,z5,z6,z834]),(0,[z70,z1,z2,z3,z220,z4]),(0,[z16,z1,z3,z4,z489,z5]),(0,[z173,z1,z2,z3,z4,z186])],[(0,[z81,z355,z1,z4,z5,z6]),(0,[z1,z2,z3,z4,z1254,z6])],[(0,[z16,z1,z3,z197,z4,z5]),(0,[z261,z3,z321,z4,z5,z6]),(0,[z1,z2,z3,z1255,z4,z5]),(0,[z1,z1256,z3,z4,z5,z6])],[(0,[z148,z67,z1,z3,z5,z6]),(0,[z1,z1257,z3,z4,z5,z6]),(0,[z1,z2,z1258,z4,z5,z6]),(0,[z235,z451,z3,z4,z5,z6])],[(0,[z1,z3,z20,z4,z1117,z6]),(0,[z1,z3,z20,z5,z6,z861]),(0,[z1,z50,z3,z43,z6,z124]),(0,[z358,z3,z4,z5,z288,z6])]],
   [[(0,[z1,z2,z3,z1259,z5,z6]),(0,[z101,z16,z355,z1,z4,z5]),(0,[z46,z3,z78,z5,z22,z6]),(0,[z1,z3,z4,z1260,z5,z6]),(0,[z181,z2,z3,z490,z5,z55]),(0,[z1,z3,z4,z5,z1261,z6]),(0,[z49,z1,z2,z3,z153,z5]),(0,[z1,z844,z20,z4,z5,z6]),(0,[z1088,z16,z3,z4,z5,z6]),(0,[z1,z4,z5,z56,z6,z376])],[(0,[z26,z70,z1,z3,z4,z6]),(0,[z1,z20,z4,z218,z5,z6]),(0,[z200,z1,z50,z4,z5,z6]),(0,[z169,z1,z759,z4,z5,z6]),(0,[z1,z50,z3,z220,z4,z5]),(0,[z81,z1,z3,z4,z5,z207]),(0,[z1,z3,z20,z4,z180,z6]),(0,[z16,z1,z3,z485,z4,z5])],[(0,[z341,z2,z4,z249,z112,z6]),(0,[z1,z2,z382,z5,z249,z6]),(0,[z1,z2,z3,z1262,z5,z6]),(0,[z81,z1,z3,z1263,z4,z5]),(0,[z16,z1,z882,z4,z5,z6]),(1,[z1,z2,z3,z821,z4])],[(0,[z1,z2,z3,z1264,z4,z6]),(0,[z1127,z3,z20,z4,z5,z6]),(0,[z1,z3,z29,z24,z22,z6])],[(0,[z1,z1265,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1266]),(0,[z1,z2,z3,z819,z5,z6]),(0,[z1,z1267,z3,z4,z5,z6])],[(0,[z33,z1,z3,z4,z94,z6])],[(0,[z131,z67,z20,z4,z5,z6]),(0,[z81,z1,z3,z4,z78,z5]),(0,[z1,z2,z170,z4,z59,z6]),(0,[z1,z2,z3,z347,z4,z6]),(0,[z1,z2,z3,z387,z24,z6])],[(0,[z16,z1,z3,z4,z278,z6]),(0,[z1,z3,z4,z5,z396,z6]),(0,[z148,z261,z1,z3,z5,z6]),(0,[z1,z50,z220,z20,z4,z5]),(0,[z70,z81,z1,z3,z20,z4]),(0,[z53,z1,z3,z4,z5,z229])],[(0,[z1,z2,z1268,z4,z5,z6]),(0,[z1269,z1,z3,z4,z5,z6]),(0,[z1,z357,z97,z3,z4,z6])],[(0,[z1,z50,z3,z490,z5,z6]),(0,[z2,z3,z4,z5,z6,z1270])],[(0,[z355,z50,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z314,z24]),(0,[z181,z169,z2,z4,z5,z6]),(0,[z49,z2,z3,z4,z5,z757]),(0,[z1,z3,z20,z4,z1132,z5]),(0,[z1,z128,z4,z5,z210,z6]),(0,[z1,z105,z4,z5,z210,z56])],[(0,[z77,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1271,z5,z6]),(0,[z1,z2,z3,z4,z1272,z5]),(0,[z81,z1,z13,z3,z4,z5]),(0,[z1,z160,z129,z299,z5,z6]),(0,[z1,z2,z3,z4,z6,z1273])],[(0,[z355,z132,z217,z4,z5,z6]),(0,[z1,z1274,z3,z4,z5,z6]),(0,[z1,z3,z20,z1136,z4,z5]),(0,[z1,z3,z4,z5,z6,z1275])],[(0,[z1,z2,z3,z1276,z5,z6]),(0,[z1,z2,z3,z1277,z5,z6]),(0,[z1,z3,z20,z153,z5,z6]),(0,[z1,z50,z324,z4,z5,z6]),(0,[z1,z2,z3,z941,z5,z6]),(0,[z1278,z1,z3,z4,z5,z6]),(0,[z1,z1279,z3,z4,z5,z6])],[(0,[z341,z2,z3,z447,z112,z6]),(0,[z1,z50,z4,z5,z6,z329]),(0,[z148,z1,z3,z20,z5,z6]),(0,[z148,z1,z3,z202,z5,z6]),(0,[z3,z20,z4,z1120,z5,z6]),(0,[z148,z1,z99,z3,z5,z6]),(0,[z1,z3,z1280,z4,z5,z6])],[(0,[z131,z261,z20,z4,z5,z6]),(0,[z16,z1,z3,z79,z5,z6]),(0,[z81,z1,z2,z3,z403,z4]),(0,[z16,z1,z896,z4,z5,z6]),(0,[z1,z3,z4,z787,z22,z6]),(0,[z1,z1281,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z918])]],
   [[(0,[z261,z194,z3,z4,z5,z6]),(0,[z1,z3,z4,z1282,z5,z6]),(0,[z1,z2,z3,z4,z839,z6])],[(0,[z1,z2,z3,z4,z6,z1283]),(0,[z81,z1,z129,z3,z4,z5]),(0,[z1,z2,z3,z1284,z5,z6])],[(0,[z1,z2,z3,z4,z1285,z6]),(0,[z1,z2,z3,z4,z5,z1286]),(0,[z1,z357,z3,z4,z8,z6]),(0,[z1,z1287,z3,z4,z5,z6]),(0,[z1,z2,z3,z29,z689,z6])],[(0,[z195,z1,z20,z4,z5,z6]),(0,[z1,z3,z220,z4,z5,z210])],[(0,[z16,z1,z3,z4,z5,z415]),(0,[z16,z3,z916,z4,z5,z6]),(0,[z780,z1,z4,z5,z22,z6]),(0,[z1,z2,z3,z29,z24,z6])],[(0,[z1,z50,z594,z4,z5,z6]),(0,[z131,z1,z202,z20,z5,z6]),(0,[z169,z1,z2,z4,z278,z6]),(0,[z53,z81,z1,z3,z4,z5])],[(0,[z27,z799,z3,z4,z5,z6]),(0,[z1,z156,z4,z5,z22,z6]),(0,[z1,z2,z3,z1288,z4,z6]),(0,[z46,z322,z3,z78,z5,z6]),(0,[z1,z3,z4,z5,z210,z6]),(0,[z1289,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z1211,z5,z6]),(0,[z1,z2,z239,z4,z472,z6]),(0,[z1,z2,z3,z4,z5,z1290]),(0,[z853,z1,z2,z3,z5,z6])],[(0,[z131,z1,z217,z4,z5,z6]),(0,[z77,z16,z1,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1291,z6]),(0,[z2,z3,z4,z5,z6,z1292]),(0,[z1,z2,z3,z163,z123,z6])],[(0,[z799,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1293]),(0,[z77,z1,z2,z239,z4,z6]),(0,[z1,z50,z369,z4,z5,z6]),(0,[z31,z1,z3,z4,z5,z6]),(0,[z1,z1294,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1295,z6]),(0,[z16,z1,z3,z4,z433,z5]),(0,[z1,z3,z4,z5,z6,z1296])],[(0,[z16,z1,z691,z3,z4,z5])],[(0,[z1,z1297,z3,z4,z5,z6]),(0,[z1298,z1,z3,z4,z5,z6]),(0,[z46,z77,z2,z78,z5,z6]),(0,[z63,z2,z3,z476,z5,z6]),(0,[z169,z1,z2,z79,z5,z6]),(0,[z101,z1,z3,z369,z4,z5]),(0,[z1,z3,z1299,z4,z5,z6])],[(0,[z1,z50,z105,z4,z5,z56]),(0,[z1,z2,z3,z4,z1300,z6]),(0,[z16,z1,z3,z4,z186,z237]),(0,[z1,z2,z299,z1003,z5,z6]),(0,[z1,z1301,z3,z4,z5,z6])],[(0,[z83,z261,z3,z4,z5,z6]),(0,[z1,z3,z1302,z4,z5,z6]),(0,[z2,z3,z1303,z4,z5,z6])]],
   [[(0,[z1,z2,z1304,z4,z5,z6]),(0,[z77,z1,z20,z4,z5,z6]),(0,[z1,z50,z3,z503,z4,z5]),(0,[z110,z81,z1,z3,z4,z5]),(0,[z1,z255,z3,z4,z5,z22]),(0,[z1305,z1,z3,z4,z5,z6])],[(0,[z1,z50,z3,z4,z361,z6]),(0,[z1306,z1,z3,z4,z5,z6]),(0,[z1,z3,z1307,z4,z5,z6])],[(0,[z1,z322,z3,z19,z4,z6]),(0,[z181,z2,z3,z4,z432,z5]),(0,[z1308,z81,z1,z3,z4,z5]),(0,[z168,z137,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z865,z6]),(0,[z16,z1,z3,z4,z5,z253]),(0,[z1,z1309,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1310,z5,z6]),(0,[z1,z1311,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z314,z5]),(0,[z2,z3,z163,z5,z6,z65]),(0,[z1,z238,z3,z126,z17,z4])],[(0,[z1,z2,z3,z1312,z5,z6]),(0,[z169,z2,z4,z5,z51,z6]),(0,[z148,z1,z3,z301,z5,z6]),(0,[z1313,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z760,z4,z5]),(0,[z16,z1,z156,z4,z5,z6])],[(0,[z1,z3,z814,z4,z5,z6]),(0,[z1,z2,z3,z197,z5,z124]),(0,[z1,z1314,z3,z4,z5,z6]),(0,[z181,z81,z1,z3,z4,z5]),(0,[z81,z1,z2,z3,z202,z5]),(0,[z1,z1315,z3,z4,z5,z6]),(0,[z1,z3,z152,z4,z6,z91])],[(1,[z81,z1,z3,z4,z5]),(0,[z148,z1,z3,z220,z20,z5]),(0,[z1,z50,z3,z970,z5,z6]),(0,[z3,z4,z5,z22,z6,z65]),(0,[z1,z3,z126,z17,z4,z22])],[(0,[z1,z2,z3,z1316,z5,z6])],[(0,[z70,z261,z2,z3,z4,z6]),(0,[z16,z1,z3,z751,z4,z6]),(0,[z101,z16,z1,z4,z5,z61])],[(0,[z1121,z1,z3,z4,z5,z6]),(0,[z1,z1317,z3,z4,z5,z6])],[(0,[z67,z638,z3,z4,z5,z6]),(0,[z16,z1,z3,z382,z5,z6]),(0,[z1168,z3,z20,z4,z5,z6]),(0,[z1318,z1,z3,z4,z5,z6])],[(0,[z959,z1,z2,z3,z4,z6]),(0,[z1,z3,z1319,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1320])],[(0,[z1,z3,z23,z4,z5,z6])],[(0,[z16,z1,z3,z4,z5,z212]),(0,[z1,z3,z4,z1321,z5,z6]),(0,[z144,z3,z20,z4,z5,z6])]],
   [[(0,[z1,z3,z220,z202,z20,z5]),(0,[z1,z3,z20,z4,z5,z1172]),(0,[z16,z1,z3,z202,z5,z6])],[(0,[z1,z73,z3,z4,z5,z6]),(0,[z1,z357,z3,z4,z586,z6]),(0,[z1,z2,z3,z1322,z5,z6])],[(0,[z1,z1323,z3,z4,z5,z6]),(0,[z1,z2,z3,z1324,z5,z6]),(0,[z1,z50,z129,z299,z5,z6])],[(0,[z49,z191,z3,z4,z5,z51]),(0,[z1,z2,z3,z4,z5,z1325]),(0,[z1,z2,z3,z9,z5,z21])],[(0,[z1,z3,z4,z5,z6,z66]),(0,[z1,z129,z369,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z904])],[(0,[z1,z50,z3,z447,z5,z6]),(0,[z1,z3,z403,z4,z210,z6]),(0,[z1,z4,z5,z210,z6,z376]),(0,[z33,z1,z3,z403,z4,z6]),(0,[z1,z2,z4,z5,z1326,z6])],[(0,[z1,z2,z3,z818,z5,z6]),(0,[z1,z105,z20,z4,z5,z56]),(0,[z1,z128,z20,z4,z5,z6]),(0,[z1,z357,z3,z4,z839,z6])],[(0,[z608,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z1327,z5,z6]),(0,[z1,z3,z220,z4,z5,z22])],[(0,[z1,z2,z3,z4,z1328,z6]),(0,[z1,z3,z1329,z4,z5,z6]),(0,[z1,z2,z3,z6,z823,z124])],[(0,[z1,z155,z20,z4,z5,z6]),(0,[z1,z1330,z3,z4,z5,z6]),(0,[z1,z2,z3,z711,z5,z6]),(0,[z1331,z1,z3,z4,z5,z6]),(0,[z1,z3,z1332,z4,z5,z6]),(0,[z1,z2,z3,z43,z6,z823])],[(0,[z1,z50,z3,z612,z5,z6]),(0,[z81,z1,z3,z4,z5,z6]),(0,[z1,z20,z4,z5,z6,z376]),(0,[z1,z3,z1333,z4,z5,z6])],[(1,[z799,z3,z4,z5,z6]),(0,[z1,z3,z1334,z4,z5,z6]),(0,[z1,z2,z3,z470,z6,z124]),(0,[z1335,z1,z3,z4,z5,z6]),(0,[z81,z1,z3,z403,z4,z6])],[(0,[z355,z261,z20,z4,z5,z6]),(0,[z1,z558,z3,z4,z314,z5]),(0,[z81,z1,z3,z4,z5,z61]),(0,[z1336,z81,z1,z3,z4,z5]),(0,[z261,z2,z3,z202,z5,z6]),(0,[z101,z1,z369,z4,z5,z6]),(1,[z1,z2,z4,z935,z6])],[(0,[z16,z1,z114,z4,z5,z6]),(0,[z1337,z1,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z51,z577]),(0,[z49,z1,z2,z3,z4,z278]),(0,[z45,z3,z254,z4,z5,z6])],[(0,[z1,z1338,z3,z4,z5,z6]),(0,[z131,z148,z1,z2,z5,z6]),(0,[z341,z558,z3,z4,z112,z6]),(0,[z81,z1,z3,z17,z4,z5]),(0,[z263,z3,z4,z5,z6,z664]),(0,[z1,z170,z4,z59,z22,z6])],[(0,[z1,z2,z3,z4,z1339,z6]),(0,[z81,z1,z3,z4,z5,z34]),(0,[z1,z3,z43,z6,z273,z124])]],
   [[(0,[z83,z1,z3,z630,z5,z6]),(0,[z235,z1,z156,z4,z5,z6]),(0,[z1,z1340,z3,z4,z5,z6]),(0,[z46,z2,z3,z315,z5,z6]),(0,[z81,z1,z105,z3,z4,z5]),(0,[z1,z3,z20,z1190,z5,z6]),(0,[z1,z50,z3,z1086,z5,z6]),(0,[z96,z1,z2,z32,z4,z6]),(0,[z1,z3,z1341,z4,z5,z6])],[(0,[z1,z1342,z3,z4,z5,z6]),(0,[z1,z944,z3,z503,z4,z5]),(0,[z1,z3,z1343,z4,z5,z6]),(0,[z81,z1,z3,z38,z4,z5]),(0,[z1,z3,z4,z5,z6,z1344]),(0,[z1,z3,z4,z5,z1345,z6])],[(0,[z1,z3,z20,z4,z5,z6]),(0,[z355,z1,z202,z20,z5,z6]),(0,[z2,z3,z4,z5,z6,z757]),(0,[z1,z1346,z3,z4,z5,z6])],[(0,[z16,z1,z3,z4,z5,z185]),(0,[z16,z1,z4,z5,z249,z6]),(0,[z2,z3,z4,z5,z6,z1347]),(0,[z1348,z1,z3,z4,z5,z6])],[(0,[z1,z558,z3,z382,z5,z6]),(0,[z261,z3,z4,z8,z5,z6]),(0,[z1,z1349,z3,z4,z5,z6]),(0,[z1,z2,z3,z17,z821,z4])],[(0,[z1,z2,z3,z1350,z5,z6]),(0,[z355,z1,z217,z4,z5,z6])],[(0,[z101,z130,z1,z4,z5,z61])],[(0,[z1351,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z1352,z5,z6]),(0,[z1,z2,z3,z4,z513,z6]),(0,[z1,z2,z503,z4,z472,z5]),(0,[z1,z3,z4,z5,z1353,z6])],[(0,[z1,z3,z4,z5,z6,z1354]),(0,[z144,z16,z3,z4,z5,z6])],[(0,[z1,z1355,z3,z4,z5,z6]),(0,[z77,z1,z50,z4,z5,z6]),(0,[z1,z3,z19,z4,z22,z6]),(0,[z1,z2,z3,z314,z382,z5])],[(0,[z1,z2,z3,z1356,z5,z6]),(0,[z1,z3,z84,z4,z214,z5]),(0,[z1,z3,z5,z210,z6,z861]),(0,[z3,z916,z369,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1357])],[(0,[z1,z2,z3,z4,z1358,z6]),(0,[z1,z1359,z3,z4,z5,z6]),(0,[z1,z1360,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z6,z91])],[(0,[z1,z2,z178,z5,z249,z6]),(0,[z1,z3,z20,z29,z24,z6]),(0,[z1,z3,z4,z5,z6,z1361]),(0,[z1,z50,z844,z4,z5,z6]),(0,[z1,z3,z1362,z4,z5,z6])],[(0,[z355,z2,z4,z704,z5,z6]),(0,[z181,z3,z4,z5,z104,z55])],[(0,[z1,z1363,z3,z4,z5,z6]),(0,[z63,z1,z2,z3,z239,z6]),(0,[z63,z2,z3,z590,z5,z6]),(0,[z341,z2,z3,z84,z4,z112]),(0,[z1,z3,z1364,z4,z5,z6]),(0,[z1365,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1366,z5,z6])]],
   [[(0,[z1,z1234,z3,z4,z5,z6]),(0,[z1,z2,z3,z1367,z5,z6])],[(0,[z1,z3,z20,z239,z4,z6]),(0,[z1,z2,z3,z503,z19,z4]),(0,[z1,z3,z1368,z4,z5,z6]),(0,[z45,z70,z1,z3,z4,z6])],[(0,[z67,z412,z3,z4,z5,z6]),(0,[z1,z3,z379,z4,z5,z22]),(0,[z1,z2,z3,z1369,z5,z6]),(0,[z1370,z1,z3,z4,z5,z6])],[(0,[z49,z50,z3,z4,z5,z51]),(0,[z16,z1,z3,z43,z6,z124]),(0,[z130,z1,z3,z4,z123,z6])],[(0,[z1,z3,z4,z5,z6,z1371])],[(0,[z83,z70,z1,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1372,z5]),(0,[z1,z2,z3,z19,z4,z6]),(0,[z341,z2,z3,z612,z112,z6]),(0,[z1373,z81,z1,z3,z4,z5]),(0,[z1374,z1,z2,z4,z5,z6])],[(0,[z93,z70,z1,z20,z4,z6]),(0,[z1,z3,z20,z1215,z4,z5]),(0,[z81,z1,z3,z4,z408,z5]),(0,[z81,z1,z3,z4,z5,z1375])],[(0,[z33,z1,z3,z4,z34,z6])],[(0,[z96,z1,z2,z4,z536,z6]),(0,[z16,z1,z3,z4,z5,z274]),(0,[z103,z1,z2,z3,z43,z6]),(0,[z261,z50,z3,z4,z5,z6]),(0,[z373,z1,z3,z4,z94,z6])],[(0,[z16,z1,z3,z4,z5,z576]),(0,[z200,z1,z558,z4,z5,z6]),(0,[z1,z3,z202,z23,z5,z6]),(0,[z1,z99,z3,z23,z5,z6])],[(0,[z1,z558,z4,z5,z249,z6]),(0,[z101,z1,z50,z4,z5,z61]),(0,[z1,z2,z3,z4,z1095,z6]),(1,[z101,z1,z369,z4,z5])],[(0,[z1,z2,z3,z1376,z4,z6]),(0,[z1,z1377,z3,z4,z5,z6]),(0,[z1,z322,z3,z197,z4,z5]),(0,[z16,z1,z3,z697,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1378]),(0,[z16,z1,z3,z490,z5,z6]),(0,[z1,z3,z20,z4,z1223,z6]),(0,[z148,z1,z3,z171,z5,z6]),(0,[z2,z3,z4,z5,z6,z901])],[(0,[z1,z2,z3,z4,z5,z779]),(0,[z70,z355,z1,z2,z4,z6]),(0,[z148,z2,z3,z254,z5,z6]),(0,[z1,z2,z3,z4,z5,z1379]),(0,[z1,z2,z3,z1380,z4,z5]),(0,[z1,z2,z3,z1381,z5,z6]),(0,[z1,z2,z3,z1382,z5,z6]),(0,[z1,z2,z4,z5,z6,z1383])],[]],
   [[(0,[z67,z194,z3,z4,z5,z6]),(0,[z1,z2,z1384,z4,z5,z6]),(0,[z1,z1385,z3,z4,z5,z6]),(0,[z16,z1,z3,z4,z5,z69]),(0,[z1,z3,z4,z411,z5,z22]),(0,[z1,z2,z3,z126,z17,z4])],[(0,[z1,z3,z4,z123,z6,z87])],[(0,[z1,z2,z3,z4,z1386,z6]),(0,[z1,z2,z3,z4,z1387,z6]),(0,[z16,z1,z4,z5,z6,z329])],[(0,[z1388,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1389]),(0,[z1,z20,z4,z472,z5,z6]),(0,[z1,z4,z5,z1261,z6,z329]),(0,[z93,z1,z20,z4,z5,z6]),(0,[z1,z3,z1390,z4,z5,z6]),(0,[z1,z3,z403,z161,z4,z6]),(0,[z1,z3,z4,z186,z22,z237]),(0,[z1,z1391,z3,z4,z5,z6]),(0,[z144,z2,z3,z163,z5,z6])],[(0,[z26,z148,z1,z3,z5,z6]),(0,[z1,z2,z3,z889,z4,z6]),(0,[z144,z130,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1392]),(0,[z1,z2,z3,z4,z1393,z6]),(0,[z1,z1394,z3,z4,z5,z6])],[(0,[z131,z89,z133,z4,z5,z6]),(0,[z1,z1395,z3,z4,z5,z6]),(0,[z131,z1,z403,z20,z4,z6]),(0,[z1,z863,z3,z4,z5,z6]),(0,[z1,z3,z4,z1098,z314,z5]),(0,[z1,z2,z3,z278,z490,z6]),(0,[z1,z3,z4,z123,z22,z6])],[(0,[z1,z1396,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1397,z6]),(0,[z1,z4,z5,z249,z22,z6]),(0,[z853,z16,z1,z3,z5,z6]),(0,[z1,z2,z3,z4,z1398,z6]),(0,[z1,z3,z4,z1399,z5,z6])],[(0,[z131,z355,z20,z4,z5,z6]),(0,[z341,z81,z1,z3,z4,z5]),(0,[z1,z50,z3,z62,z5,z6])],[(0,[z1,z618,z3,z4,z5,z6]),(0,[z1,z595,z3,z356,z5,z6]),(0,[z1,z2,z3,z4,z1400,z6])],[(0,[z46,z1,z2,z3,z197,z5]),(0,[z1,z3,z1401,z4,z5,z6]),(0,[z144,z2,z3,z193,z5,z6])],[(0,[z1,z3,z20,z4,z5,z1325]),(0,[z1,z13,z4,z5,z6,z376]),(0,[z1,z2,z3,z17,z4,z109]),(0,[z1,z3,z4,z5,z6,z1402])],[(0,[z1,z2,z3,z4,z1175,z6]),(0,[z1,z3,z1403,z4,z5,z6]),(0,[z101,z16,z1,z142,z4,z5]),(0,[z1,z3,z4,z5,z6,z1404])],[(0,[z1,z2,z3,z1405,z5,z6]),(0,[z131,z81,z1,z3,z4,z5]),(1,[z81,z355,z1,z4,z5]),(0,[z1,z2,z84,z4,z5,z249]),(0,[z16,z261,z3,z4,z5,z6]),(0,[z1148,z50,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z918])],[(0,[z1,z3,z4,z1007,z361,z6])],[(0,[z355,z344,z132,z4,z5,z6]),(0,[z81,z1,z3,z4,z64,z5]),(0,[z1,z119,z20,z4,z5,z6]),(0,[z33,z1,z3,z4,z483,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 495) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 495).take 494) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 989).take 444) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1433)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [495, 494, 444] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 102).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 102).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 206).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 314).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 407).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 511).take 1).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [102, 104, 108, 93, 104, 1] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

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

end PEqualNP.Outside.L_meta_82307

theorem PEqualNP.Outside.L_meta_82307 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929920 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936929920 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82307.solve