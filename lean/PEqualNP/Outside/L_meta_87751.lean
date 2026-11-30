import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87751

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
  Nat.testBit (3941132936 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x008742b6c5787868#64 ++ 0x00043a15b62bc3c3#64 ++ 0xe78fc7ffcff8f8ef#64 ++ 0x7f3c7e3ffe7fc7c7#64 : BitVec 256),
   (0xca30998b530bbb04#64 ++ 0x065184cc5a985dd8#64 ++ 0xfa70f98ff31fff15#64 ++ 0xefd387cc7f98fff8#64 : BitVec 256),
   (0x345b2e0e2c1d0da2#64 ++ 0x21a2d9707160e86d#64 ++ 0xfc7f3e0e3c1f1ff9#64 ++ 0xbfe3f9f071e0f8ff#64 : BitVec 256),
   (0x3f0035d03ba016c1#64 ++ 0x09f801ae81dd00b6#64 ++ 0x7f803ff03fe01ffe#64 ++ 0x3bfc01ff81ff00ff#64 : BitVec 256),
   (0x9fedc0003ed6c000#64 ++ 0x9cff6e0001f6b600#64 ++ 0xbfffc0003fffe01f#64 ++ 0xcdfffe0001ffff00#64 : BitVec 256),
   (0x5ffeff6d80000000#64 ++ 0x72fff7fb6c000000#64 ++ 0xdfffffffc0000000#64 ++ 0x0efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z1 : W := mkw 0x0b0011d013a01241 0x0858008e809d0092 0x678007f00fe018ee 0x3b3c003f807f00c7

def z2 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z3 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z4 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xdfffffffc0000000 0x0efffffffe000000

def z5 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z6 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z7 : W := mkw 0x4ab6db2d80000000 0x0255b6d96c000000 0xdfffffffc0000000 0x0efffffffe000000

def z8 : W := mkw 0xcab7dbbfd77bfb6c 0x0655beddfebbdfdb 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x9f6980003e968000 0x9cfb4c0001f4b400 0xbc7f00003c1f0019 0x8de3f80001e0f800

def z10 : W := mkw 0x0086422480000000 0x0004321124000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z11 : W := mkw 0x200035d0012016c1 0x010001ae800900b6 0x40003ff000001fe0 0x320001ff800000ff

def z12 : W := mkw 0x0000008241083800 0x00000004120841c0 0xe200c18fc318f805 0x6f10060c7e18c7c0

def z13 : W := mkw 0x15cd40002cd44000 0x98ae6a000166a200 0xa78fc0000ff8e00f 0x4d3c7e00007fc700

def z14 : W := mkw 0xcbb4d98b53cbfb04 0x9e5da6cc5a9e5fd8 0xfbf0f98ff3ffff17 0xefdf87cc7f9ffff8

def z15 : W := mkw 0x1f00354000000000 0x00f801aa00000000 0x5f803ff000000000 0x0afc01ff80000000

def z16 : W := mkw 0x40feca2d80000000 0x7207f6516c000000 0x807fc00fc0000000 0x0403fe007e000000

def z17 : W := mkw 0x0a00118013001200 0x0050008c00980090 0x7a00398033001f14 0x2bd001cc019800f8

def z18 : W := mkw 0xff30bddb7babbfc5 0x0ff985eedbdd5dfe 0xfff0ffffffffffff 0xffff87ffffffffff

def z19 : W := mkw 0x94edc0002c56c000 0x94a76e000162b600 0xbc7fc0003c1fe019 0xcde3fe0001e0ff00

def z20 : W := mkw 0x9fefe664bed6c000 0xfcff7f3325f6b600 0xbfffc6703fffe01f 0xcdfffe3381ffff00

def z21 : W := mkw 0x000202b6c1283868 0x00001015b60941c3 0xe200c7ffc318f8e5 0x7f10063ffe18c7c7

def z22 : W := mkw 0x5ffefffdc1607048 0x72fff7ffee0b0382 0xdfffffffc3e0e006 0x4efffffffe1f0700

def z23 : W := mkw 0x205b2e0e041d0da2 0x2102d9707020e86d 0xc07f3e0e001f1fe1 0xb603f9f07000f8ff

def z24 : W := mkw 0xca30990b520bab04 0x065184c85a905d58 0x9870f80ff01fe711 0xc4c387c07f80ff38

def z25 : W := mkw 0x7fffff6fac1d0da2 0x73fffffb7d60e86d 0xfffffffffc1f1ff9 0xbfffffffffe0f8ff

def z26 : W := mkw 0x9f6880003a868000 0x9cfb440001d43400 0x1870000030070010 0x80c3800001803800

def z27 : W := mkw 0x0100005000a00041 0x0808000280050002 0x0180007000e00002 0x000c000380070000

def z28 : W := mkw 0x0010080a00090900 0x0000804050004848 0xf870380e301f1f11 0xafc381c07180f8f8

def z29 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0x847f060e0c1f00e9 0x9423f8307060f807

def z30 : W := mkw 0x34102c0a28090d80 0x01a081605140486c 0xfc703e0e3c1f1ff9 0xbfe381f071e0f8ff

def z31 : W := mkw 0x8a20800012028000 0x0451040000901400 0xba70c000331fe015 0xcdd386000198ff00

def z32 : W := mkw 0xdffdd98b7fdffb04 0x9effeecc5bfeffd8 0xfffff98fffffff1f 0xefffffcc7ffffff8

def z33 : W := mkw 0x0000008001001000 0x0000000400080080 0x6200018003001804 0x2b10000c001800c0

def z34 : W := mkw 0x5f7abf6d80000000 0x72fbd5fb6c000000 0x58703fffc0000000 0x02c381fffe000000

def z35 : W := mkw 0x0085400004504000 0x00042a0000228200 0xa78fc0000ff8e00f 0x4d3c7e00007fc700

def z36 : W := mkw 0x20122e0e00090da2 0x210091707000486d 0x40003e0e00001fe0 0x320001f0700000ff

def z37 : W := mkw 0xdffeff6dba868000 0xfefff7fb6dd43400 0xdffffffff0070010 0x8effffffff803800

def z38 : W := mkw 0x350024d029a014c1 0x09a80126814d00a6 0x678007f00fe018ee 0x3b3c003f807f00c7

def z39 : W := mkw 0x3500245028a004c1 0x09a8012281450026 0x7d803e703ce01ffa 0x3bec01f381e700ff

def z40 : W := mkw 0xca2091815302b204 0x0651048c0a981590 0x0200c181c300e004 0x4010060c0e180700

def z41 : W := mkw 0x8aedc0001656c000 0x94576e0000b2b600 0xba7fc000331fe015 0xcdd3fe000198ff00

def z42 : W := mkw 0x15ce666480000000 0x70ae733324000000 0x058f067000000000 0x002c783380000000

def z43 : W := mkw 0x3f0035403a800681 0x09f801aa01d40034 0x1800380030000710 0x00c001c001800038

def z44 : W := mkw 0xbfedf5403ed6c681 0x9dff6faa01f6b634 0xbffff8003fffe71f 0xcdffffc001ffff38

def z45 : W := mkw 0x40121bbfc1293b6c 0x020090ddfe0949db 0x40003fffc0001fe0 0x320001fffe0000ff

def z46 : W := mkw 0x1fecc00000000000 0x10ff660000000000 0x9fffc00000000000 0x0cfffe0000000000

def z47 : W := mkw 0x35df6e6eac1d0da2 0x71aefb737560e86d 0xfdff3e7e3c1f1ff9 0xbfeff9f3f1e0f8ff

def z48 : W := mkw 0x0087423484704068 0x00043a11a4238203 0x058f06700ce000ea 0x102c783380670007

def z49 : W := mkw 0x0002266480000000 0x6000113324000000 0x0000067000000000 0x0000003380000000

def z50 : W := mkw 0x34002490292014c0 0x01a00124814900a6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z51 : W := mkw 0x34df6ebeed7d7dea 0x21a6fb75f76bebef 0xffffffffffffffff 0xffffffffffffffff

def z52 : W := mkw 0xff30bdcb7b8bbf85 0x0ff985ee5bdc5dfc 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z53 : W := mkw 0x000202b6c1283868 0x00001015b60941c3 0x400007ffc00018e0 0x3200003ffe0000c7

def z54 : W := mkw 0x9fa4c0003ac2c000 0x9cfd260001d61600 0x3f80c0003fe0e01e 0x49fc060001ff0700

def z55 : W := mkw 0xbf20b5d03ba296c1 0x0df905ae81dd14b6 0xfff0fff03fffffff 0xffff87ff81ffffff

def z56 : W := mkw 0x0000009001201040 0x0000000480090082 0x678007f00fe018ee 0x3b3c003f807f00c7

def z57 : W := mkw 0x005b0a0e041d0922 0x2002d8507020e849 0x807f000e001f0001 0x8403f8007000f800

def z58 : W := mkw 0x0001000204180820 0x000008001020c041 0x200000000c1818e9 0x310000000060c0c7

def z59 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x200000000ff8f8ef 0x71000000007fc7c7

def z60 : W := mkw 0xca30990912038304 0x065184c848901c18 0xda70f98ff0070710 0x8ed387cc7f803838

def z61 : W := mkw 0xbfede4003ed6c480 0x9dff6f2001f6b624 0xfffffe003fffffff 0xfffffff001ffffff

def z62 : W := mkw 0x8ba4c00012c2c000 0x9c5d260000961600 0x0380c00003e0e006 0x401c0600001f0700

def z63 : W := mkw 0xbfffee0e3edfcda2 0xbdffff7071f6fe6d 0xfffffe0e3fffffff 0xfffffff071ffffff

def z64 : W := mkw 0x9fedf5403ed6c000 0x9cff6faa01f6b600 0xfffffff03fffe01f 0xcfffffff81ffff00

def z65 : W := mkw 0xfffefffffbabbfc5 0x7ffff7ffffdd5dfe 0xffffffffffffffff 0xffffffffffffffff

def z66 : W := mkw 0x0085409005705040 0x00042a04802b8282 0xe78fc7f00ff8f8ef 0x7f3c7e3f807fc7c7

def z67 : W := mkw 0x00874226c4586828 0x00043a113622c341 0x800fc00fc018e001 0x44007e007e00c700

def z68 : W := mkw 0xbfedf5d03ff6d6c1 0x9dff6fae81ffb6b6 0xfffffff03fffffff 0xffffffff81ffffff

def z69 : W := mkw 0x3f5b3fde3fbd1fe3 0x29fad9fef1fde8ff 0xffff3ffe3fff1fff 0xbffff9fff1fff8ff

def z70 : W := mkw 0x1f5a3f4c00000000 0x20fad1fa60000000 0xdfff3ffe00000000 0x0efff9fff0000000

def z71 : W := mkw 0x200100923fbd1fe3 0x0900080491fde8ff 0x200000003fff1fff 0xb100000001fff8ff

def z72 : W := mkw 0x7ffefffdbba016c1 0x7bfff7ffeddd00b6 0xffffffffffe01ffe 0x3fffffffffff00ff

def z73 : W := mkw 0x208742b6fff87ee9 0x09043a15b7ffc3f7 0xe78fc7fffff8ffff 0x7f3c7e3fffffc7ff

def z74 : W := mkw 0xca30990b400ba904 0x065184c85a005d48 0xda70f98fc01fe001 0xced387cc7e00ff00

def z75 : W := mkw 0x7f30bdd93ba016c1 0x0bf985eec9dd00b6 0xfff0ffffffe01ffe 0x3fff87ffffff00ff

def z76 : W := mkw 0x1f0011803b801200 0x08f8008c01dc0090 0x7f8039803fe01f1e 0x2bfc01cc01ff00f8

def z77 : W := mkw 0x14de6e2c80000000 0x20a6f37164000000 0xdfffffffc0000000 0x0efffffffe000000

def z78 : W := mkw 0x008440b0c1607048 0x00042205860b0382 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z79 : W := mkw 0x9fecc0003a868000 0x9cff660001d43400 0x9fffc00030070010 0x8cfffe0001803800

def z80 : W := mkw 0x1feec22480000000 0x10ff761124000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z81 : W := mkw 0x9fefc234bef6c068 0x9cff7e11a5f7b603 0xbfffc6703fffe0ff 0xddfffe3381ffff07

def z82 : W := mkw 0x4ba4d16180000000 0x525d268b0c000000 0x0380c1f1c0000000 0x001c060f8e000000

def z83 : W := mkw 0xfe7bbf8f7f1fbfa6 0x27f3ddfc7bf8fdfd 0xfe7fff8fff1ffffd 0xfff3fffc7ff8ffff

def z84 : W := mkw 0x4a30990900000000 0x025184c848000000 0xda70f98fc0000000 0x0ed387cc7e000000

def z85 : W := mkw 0xdffeffefd30bbb04 0x76fff7ff7e985dd8 0xfffffffff31fff15 0xefffffffff98fff8

def z86 : W := mkw 0x34582c0a280d0d82 0x21a2c1605140686c 0xf870380e301f1f11 0xafc381c07180f8f8

def z87 : W := mkw 0x7f78bd4928050582 0x73fbc5ea4940282c 0x1870380030070710 0x80c381c001803838

def z88 : W := mkw 0xb45b2e0e3edfcda2 0xada2d97071f6fe6d 0xfc7f3e0e3fffffff 0xffe3f9f071ffffff

def z89 : W := mkw 0x4bfedb6d80000000 0x725ff6db6c000000 0x83ffc1ffc0000000 0x041ffe0ffe000000

def z90 : W := mkw 0x80010092577bfb6c 0x0400080492bbdfdb 0x200000003fffffff 0xf100000001ffffff

def z91 : W := mkw 0x4bb6ff6d80000000 0x725db7fb6c000000 0x4380ffffc0000000 0x021c07fffe000000

def z92 : W := mkw 0xc030880b400ba904 0x060184405a005d48 0x8070c00fc01fe001 0xc40386007e00ff00

def z93 : W := mkw 0x0002022480000000 0x0000101124000000 0x400007ffc0000000 0x0200003ffe000000

def z94 : W := mkw 0x0084403080604048 0x0004220184030202 0x0180007000e00002 0x000c000380070000

def z95 : W := mkw 0xdffffffffffef868 0xfefffffffffff7c3 0xfffffffffffff8ff 0xffffffffffffffc7

def z96 : W := mkw 0x9fefc2b6fffef868 0x9cff7e15b7fff7c3 0xffffc7fffffff8ff 0xfffffe3fffffffc7

def z97 : W := mkw 0xff7bbfdf7fbfbfe7 0x2ffbddfefbfdfdff 0xffffffffffffffff 0xffffffffffffffff

def z98 : W := mkw 0x0b0011d013a01241 0x0858008e809d0092 0x7b8039f033e01f16 0x2bdc01cf819f00f8

def z99 : W := mkw 0x15cd40002cd44000 0x98ae6a000166a200 0xbdff00003cff001b 0x8deff80001e7f800

def z100 : W := mkw 0x1f0000003a800000 0x08f8000001d40000 0x3f8000003fe0001e 0x09fc000001ff0000

def z101 : W := mkw 0x9fedc0b0fff6f048 0x9cff6e0587ffb782 0xbfffc1f1ffffe01f 0xcdfffe0f8fffff00

def z102 : W := mkw 0xcaa4d1b1d362f24c 0x0655268d8e9b1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z103 : W := mkw 0x3f0024003a800480 0x09f8012001d40024 0x7f803e003fe01ffe 0x3bfc01f001ff00ff

def z104 : W := mkw 0x1f0011d03ba01241 0x08f8008e81dd0092 0x3f8001f03fe0001e 0x09fc000f81ff0000

def z105 : W := mkw 0x3f5b3f4e2c1d0da2 0x21fad9fa7160e86d 0xffff3ffe3c1f1ff9 0xbffff9fff1e0f8ff

def z106 : W := mkw 0x8b20800012828000 0x9c59040000941400 0x0000000000000000 0x0000000000000000

def z107 : W := mkw 0x40103d4900000000 0x620081ea48000000 0x0000380000000000 0x000001c000000000

def z108 : W := mkw 0x14cf42b6ed7c7868 0x00a67a15b76be3c3 0xffffc7fffffff8ff 0xfffffe3fffffffc7

def z109 : W := mkw 0xa00100827f1fbfa6 0x0500080413f8fdfd 0x200000003f1ffffd 0xf100000001f8ffff

def z110 : W := mkw 0xdfffff6dbed6c000 0xfefffffb6df6b600 0xffffffffffffe01f 0xcfffffffffffff00

def z111 : W := mkw 0x00844020c0406008 0x0004220106020300 0x0000c001c000e000 0x400006000e000700

def z112 : W := mkw 0x80efc226c45ee828 0x94077e113622f741 0x807fc00fc01fe001 0xc403fe007e00ff00

def z113 : W := mkw 0x80a4c0000042c000 0x9405260000021600 0x0000c0000000e000 0x4000060000000700

def z114 : W := mkw 0x0b0011d013a01241 0x0858008e809d0092 0x038001f003e00006 0x001c000f801f0000

def z115 : W := mkw 0x944900003ed6c000 0x8ca2480001f6b600 0xbc7f00003fffe01f 0xcde3f80001ffff00

def z116 : W := mkw 0x0003028645183820 0x000018143228c1c1 0xe60fc78fcf18f8ed 0x7f307e3c7e78c7c7

def z117 : W := mkw 0x9fedd1803fd6d200 0x9cff6e8c01feb690 0xfffff9803fffff1f 0xefffffcc01fffff8

def z118 : W := mkw 0x0003020604180820 0x000018103020c041 0xe40f060e0c1818e9 0x3f2078307060c0c7

def z119 : W := mkw 0x34582c0828050582 0x21a2c1604140282c 0x1870380030070710 0x80c381c001803838

def z120 : W := mkw 0x145a2e0c00000000 0x20a2d17060000000 0xdc7f3e0e00000000 0x0ee3f9f070000000

def z121 : W := mkw 0x144900002c140000 0x00a248000160a000 0xbc7f00003c1f0019 0x8de3f80001e0f800

def z122 : W := mkw 0x800100003ed6c000 0x8c00080001f6b600 0x200000003fffe01f 0xc100000001ffff00

def z123 : W := mkw 0x005b0a0e041d0922 0x2002d8507020e849 0xf87f380e301f1f11 0xafc3f9c07180f8f8

def z124 : W := mkw 0xca2091815302b204 0x0651048c0a981590 0x7a00f981f300ff14 0x6bd007cc0f9807f8

def z125 : W := mkw 0xffffff6fbedfcda2 0xfffffffb7df6fe6d 0xffffffffffffffff 0xffffffffffffffff

def z126 : W := mkw 0x5f78bd4900000000 0x72fbc5ea48000000 0x1870380000000000 0x00c381c000000000

def z127 : W := mkw 0xdf78bdcb530bbb04 0x76fbc5ee5a985dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z128 : W := mkw 0x34592c082c150582 0x21a2c9604160a82c 0xbc7f38003c1f0719 0x8de3f9c001e0f838

def z129 : W := mkw 0x34df6e3eac7d4dea 0x21a6fb71f563ea6f 0xfdff3e7e3cff1ffb 0xbfeff9f3f1e7f8ff

def z130 : W := mkw 0x80edc0000456c000 0x94076e000022b600 0x807fc000001fe001 0xc403fe000000ff00

def z131 : W := mkw 0x3448240028040482 0x21a2412001402024 0x0000000000000000 0x0000000000000000

def z132 : W := mkw 0x200100927ff87ee9 0x0900080493ffc3f7 0x200000003ff8ffff 0x7100000001ffc7ff

def z133 : W := mkw 0x3400240028000480 0x01a0012001400024 0x7c003e003c001ff8 0x3be001f001e000ff

def z134 : W := mkw 0xff20b5d17ba2b6c5 0x0ff905ae8bdd15b6 0x7f80fff1ffe0fffe 0x7bfc07ff8fff07ff

def z135 : W := mkw 0x80edc0003ed6c000 0x9c076e0001f6b600 0xa07fc0003fffe01f 0xc503fe0001ffff00

def z136 : W := mkw 0x345a2e0c28000480 0x21a2d17061400024 0xfc7f3e0e3c001ff8 0x3fe3f9f071e000ff

def z137 : W := mkw 0x95cd40003ed6c000 0x9cae6a0001f6b600 0x258f00003fffe01f 0xc12c780001ffff00

def z138 : W := mkw 0x14582c0800000000 0x20a2c16040000000 0x1870380000000000 0x00c381c000000000

def z139 : W := mkw 0x005b0a0e041d0922 0x2002d8507020e849 0xe47f060e0c1f18e9 0xbf23f8307060f8c7

def z140 : W := mkw 0x4010198b41093b04 0x020080cc5a0849d8 0x4000398fc0001f00 0x220001cc7e0000f8

def z141 : W := mkw 0x345a2e0c28050582 0x21a2d1706140282c 0xdc7f3e0e30070710 0x8ee3f9f071803838

def z142 : W := mkw 0x1f68800000000000 0x10fb440000000000 0x1870000000000000 0x00c3800000000000

def z143 : W := mkw 0x0a00119013201240 0x0050008c80990092 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z144 : W := mkw 0x3500245028a004c1 0x09a8012281450026 0x058006700ce000ea 0x102c003380670007

def z145 : W := mkw 0x0b00114000000000 0x0058008a00000000 0x038001f000000000 0x001c000f80000000

def z146 : W := mkw 0xc030998b410bbb04 0x060184cc5a085dd8 0xc070f98fc01fff01 0xe60387cc7e00fff8

def z147 : W := mkw 0xbe7bae0e3e1f8da2 0x25f3dd7071f0fc6d 0xfe7ffe0e3f1ffffd 0xfff3fff071f8ffff

def z148 : W := mkw 0x9fedd1d03ff6d241 0x9cff6e8e81ffb692 0xbfffc1f03fffe01f 0xcdfffe0f81ffff00

def z149 : W := mkw 0xbfedc0903ff6d6c1 0x9dff6e0481ffb6b6 0xbfffc0003fffffff 0xfdfffe0001ffffff

def z150 : W := mkw 0xcafdd98b575ffb04 0x9657eecc5abaffd8 0xfa7ff98ff31fff15 0xefd3ffcc7f98fff8

def z151 : W := mkw 0xca30990912028000 0x065184c848901400 0xfa70f98ff31fe015 0xcfd387cc7f98ff00

def z152 : W := mkw 0x1f86776480000000 0x00fc33bb24000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z153 : W := mkw 0xdf78998b7b8fbb04 0x9efbc4cc5bdc7dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z154 : W := mkw 0x345b2e8e6d1d3da2 0x21a2d9747368e9ed 0xfe7fff8fff1ffffd 0xfff3fffc7ff8ffff

def z155 : W := mkw 0xbfeff7f6fffefee9 0x9dff7fbfb7fff7f7 0xffffffffffffffff 0xffffffffffffffff

def z156 : W := mkw 0x15cd40002cd44000 0x98ae6a000166a200 0x058f00000ce0000a 0x002c780000670000

def z157 : W := mkw 0x344b26042c1404a2 0x21a259302160a025 0x040f06000c0000e8 0x1020783000600007

def z158 : W := mkw 0x40123f6d80000000 0x620091fb6c000000 0x40003fffc0000000 0x020001fffe000000

def z159 : W := mkw 0x7f103ddb7ba93fc5 0x0bf881eedbdd49fe 0x7f803fffffe01ffe 0x3bfc01ffffff00ff

def z160 : W := mkw 0x3fdf7ffefffd7feb 0x29fefbfff7ffebff 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x3500244028800481 0x09a8012201440024 0x0000000000000000 0x0000000000000000

def z162 : W := mkw 0x0001000244586828 0x000008001222c341 0x000000000018e001 0x400000000000c700

def z163 : W := mkw 0x008540b0c5707048 0x00042a05862b8382 0xa78fc1f1cff8e00f 0x4d3c7e0f8e7fc700

def z164 : W := mkw 0x0000009041607048 0x00000004820b0382 0x0000000003e0e006 0x40000000001f0700

def z165 : W := mkw 0x800100927ffef868 0x8c00080493fff7c3 0x200000003ffff8ff 0xf100000001ffffc7

def z166 : W := mkw 0x5ffeff6dba800000 0x7afff7fb6dd40000 0xffffffffffe0001e 0x0fffffffffff0000

def z167 : W := mkw 0x00874236c4786868 0x00043a11b623c343 0x858fc67fccf8e0eb 0x542c7e33fe67c707

def z168 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x987ff80fc0000000 0x04c3ffc07e000000

def z169 : W := mkw 0x3f8575d03ff056c1 0x09fc2bae81ff82b6 0xff8ffff03ff8ffff 0x7ffc7fff81ffc7ff

def z170 : W := mkw 0x8a001182530bbb04 0x0450008c12985dd8 0x7a003980331fff15 0xebd001cc0198fff8

def z171 : W := mkw 0xcab6dbafd30bbb04 0x0655b6dd7e985dd8 0xfffffffff31fff15 0xefffffffff98fff8

def z172 : W := mkw 0xea30999b7babbfc5 0x0f5184ccdbdd5dfe 0xfa70f98fffffffff 0xffd387cc7fffffff

def z173 : W := mkw 0x20132e0e2c1d0da2 0x210099707160e86d 0x60003e0e3c1f1ff9 0xb30001f071e0f8ff

def z174 : W := mkw 0x0085400004504000 0x00042a0000228200 0x058f00000ce0000a 0x002c780000670000

def z175 : W := mkw 0xdfedd1817fd6f204 0x9eff6e8c0bfeb790 0xbfffc181ffffe01f 0xcdfffe0c0fffff00

def z176 : W := mkw 0x40123fffc1283868 0x620091fffe0941c3 0x40003fffc00018e0 0x320001fffe0000c7

def z177 : W := mkw 0x3f0035503aa006c1 0x09f801aa81d50036 0x1d803e703ce007fa 0x10ec01f381e7003f

def z178 : W := mkw 0xdffeff6d92c2c000 0xfefff7fb6c961600 0xdfffffffc3e0e006 0x4efffffffe1f0700

def z179 : W := mkw 0xfffffffdbff6d6c1 0xffffffffedffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z180 : W := mkw 0x0a20800000000000 0x0051040000000000 0x9a70c00000000000 0x0cd3860000000000

def z181 : W := mkw 0xb45b2e8e7f1fbfa6 0x25a2d97473f8fdfd 0xfc7f3e0e3f1ffffd 0xffe3f9f071f8ffff

def z182 : W := mkw 0x3f8777f6fff87ee9 0x09fc3bbfb7ffc3f7 0xff8ffffffff8ffff 0x7ffc7fffffffc7ff

def z183 : W := mkw 0xcab7dbafd75bfb2c 0x0655bedd7ebadfd9 0xfa7ff98ff31fff15 0xefd3ffcc7f98fff8

def z184 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x1dff00003ce7001a 0x80eff80001e73800

def z185 : W := mkw 0x0085409245787868 0x00042a04922bc3c3 0xa78fc0000ff8f8ef 0x7d3c7e00007fc7c7

def z186 : W := mkw 0x9f6880003a868000 0x9cfb440001d43400 0x3ff000003fe7001e 0x89ff800001ff3800

def z187 : W := mkw 0x0000000240082800 0x0000000012004140 0x8000c00fc018e001 0x440006007e00c700

def z188 : W := mkw 0x2000000028000480 0x0100000001400024 0x200000003c001ff8 0x3100000001e000ff

def z189 : W := mkw 0x4030880900000000 0x0201844048000000 0x8070c00fc0000000 0x040386007e000000

def z190 : W := mkw 0x55de7f6d80000000 0x72aef3fb6c000000 0x458f3fffc0000000 0x022c79fffe000000

def z191 : W := mkw 0x1f00354000000000 0x00f801aa00000000 0x1800380000000000 0x00c001c000000000

def z192 : W := mkw 0x60103ddb41293fc5 0x030081eeda0949fe 0x40003fffc0001fe0 0x320001fffe0000ff

def z193 : W := mkw 0x20022604000004a2 0x2100113020000025 0x00000600000000e0 0x1000003000000007

def z194 : W := mkw 0x5f30bd4900000000 0x02f985ea48000000 0xdff0ffffc0000000 0x0eff87fffe000000

def z195 : W := mkw 0x344900022c1d0da2 0x01a248001160e86d 0xbc7f00003c1f1ff9 0xbde3f80001e0f8ff

def z196 : W := mkw 0x00010002041d0922 0x000008001020e849 0x00000000001f0001 0x800000000000f800

def z197 : W := mkw 0x200100002c1404a2 0x010008000160a025 0x000000000c0000e8 0x1000000000600007

def z198 : W := mkw 0x00874226c4586828 0x00043a113622c341 0xc78fc7ffc018e001 0x4e3c7e3ffe00c700

def z199 : W := mkw 0x355b2e5e2cbd0de3 0x29aad972f165e86f 0xfdff3e7e3cff1ffb 0xbfeff9f3f1e7f8ff

def z200 : W := mkw 0x344b26062c1d0da2 0x21a259303160e86d 0x240f06003c1f1ff9 0xb120783001e0f8ff

def z201 : W := mkw 0x80000082530bbb04 0x0400000412985dd8 0x20000000331fff15 0xe10000000198fff8

def z202 : W := mkw 0xdffeff6d92028000 0x76fff7fb6c901400 0xfffffffff31fe015 0xcfffffffff98ff00

def z203 : W := mkw 0x0002023480200068 0x00001011a4010003 0x00000670000000e0 0x1000003380000007

def z204 : W := mkw 0x200100022c1d0da2 0x010008001160e86d 0x200000003c1f1ff9 0xb100000001e0f8ff

def z205 : W := mkw 0x008642b4c1607048 0x00043215a60b0382 0xc78fc7ffc3e0e006 0x4e3c7e3ffe1f0700

def z206 : W := mkw 0x350035d029a016c1 0x09a801ae814d00b6 0x45803ff00ce01fea 0x322c01ff806700ff

def z207 : W := mkw 0x9fedc0927ffef868 0x9cff6e0493fff7c3 0xbfffc0003ffff8ff 0xfdfffe0001ffffc7

def z208 : W := mkw 0xc02080014002a004 0x060104000a001500 0x0000c001c000e000 0x400006000e000700

def z209 : W := mkw 0x34cf66b6ed7c7cea 0x21a67b35b76be3e7 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z210 : W := mkw 0x40123fefc1093b04 0x620091ff7e0849d8 0x40003fffc0001f00 0x220001fffe0000f8

def z211 : W := mkw 0xdf78bd4912038304 0x76fbc5ea48901c18 0x1870380030070710 0x80c381c001803838

def z212 : W := mkw 0x7f78bdd93ba016c1 0x7bfbc5eec9dd00b6 0x7ff03ff03fe01ffe 0x3bff81ff81ff00ff

def z213 : W := mkw 0x7ffeff6da8050582 0x73fff7fb6d40282c 0xdffffffff0070710 0x8effffffff803838

def z214 : W := mkw 0x0084400000000000 0x0004220000000000 0x878fc00000000000 0x0c3c7e0000000000

def z215 : W := mkw 0xcab5d98b575bfb04 0x0655aecc5abadfd8 0xfffff98fffffff1f 0xefffffcc7ffffff8

def z216 : W := mkw 0x8068800000068000 0x9403440000003400 0x0070000000070000 0x8003800000003800

def z217 : W := mkw 0x800000003a868000 0x8c00000001d43400 0x0000000030070010 0x8000000001803800

def z218 : W := mkw 0xdfffca2dbed6c000 0xfefffe516df6b600 0xbfffc00fffffe01f 0xcdfffe007fffff00

def z219 : W := mkw 0x0084400000404000 0x0004220000020200 0x0380c00003e0e006 0x401c0600001f0700

def z220 : W := mkw 0x7fffffffbfbd1fe3 0x7bfffffffdfde8ff 0xffffffffffff1fff 0xbffffffffffff8ff

def z221 : W := mkw 0x008440b0c1607048 0x00042205860b0382 0x6780c7f1cfe0f8ee 0x7b3c063f8e7f07c7

def z222 : W := mkw 0x20976ebec5797dea 0x2104bb75f62bcbef 0xe78fffffcff8ffef 0x7f3c7ffffe7fc7ff

def z223 : W := mkw 0x1feee66480000000 0x70ff773324000000 0x9fffc67000000000 0x0cfffe3380000000

def z224 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0x8270c18fc31fe005 0xc413860c7e18ff00

def z225 : W := mkw 0x5f78bd4900000000 0x72fbc5ea48000000 0xda70f98fc0000000 0x0ed387cc7e000000

def z226 : W := mkw 0xea32bf8f530bbfa6 0x275195fc7a985dfd 0xfa70ff8ff31ffff5 0xffd387fc7f98ffff

def z227 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0xc00fc7ffc018f8e1 0x76007e3ffe00c7c7

def z228 : W := mkw 0x200035d03ba016c1 0x090001ae81dd00b6 0x60003ff03fe01ffe 0x330001ff81ff00ff

def z229 : W := mkw 0x60123f6f80090da2 0x630091fb7c00486d 0x40003fffc0001fe0 0x320001fffe0000ff

def z230 : W := mkw 0xcb2091d153a2b245 0x0e59048e8a9d1592 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z231 : W := mkw 0x0003020604180820 0x000018103020c041 0x800f000e00180001 0x040078007000c000

def z232 : W := mkw 0x200100926d7d7dea 0x01000804936bebef 0x200000003fffffff 0xf100000001ffffff

def z233 : W := mkw 0x34cf6634ac7444ea 0x21a67b31a563a227 0x058f06700ce000ea 0x102c783380670007

def z234 : W := mkw 0x8ba4c00012c2c000 0x9c5d260000961600 0xbbf0c00033ffe017 0xcddf8600019fff00

def z235 : W := mkw 0x00130a0e04190920 0x000098507020c849 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z236 : W := mkw 0xc030880b400ba904 0x060184405a005d48 0xf870f80ff01fff11 0xefc387c07f80fff8

def z237 : W := mkw 0x20123fde01291fe3 0x210091fef00948ff 0x40003ffe00001fe0 0x320001fff00000ff

def z238 : W := mkw 0x000302b6c5787868 0x00001815b62bc3c3 0x600007ffcff8f8ef 0x7300003ffe7fc7c7

def z239 : W := mkw 0x0000008013001200 0x0000000400980090 0x2000000033001f14 0x21000000019800f8

def z240 : W := mkw 0x4010190900010304 0x020080c848000818 0x0000380000000700 0x000001c000000038

def z241 : W := mkw 0xcba4d16192c2c000 0xde5d268b0c961600 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z242 : W := mkw 0x8aa5c0001652c000 0x04552e0000b29600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z243 : W := mkw 0x5fffff6f841d0922 0x72fffffb7c20e849 0xdfffffffc01f0001 0x8efffffffe00f800

def z244 : W := mkw 0x200000903ba016c1 0x0900000481dd00b6 0x200000003fe01ffe 0x3100000001ff00ff

def z245 : W := mkw 0x0085408245587800 0x00042a04122ac3c0 0xe78fc18fcff8f80f 0x6f3c7e0c7e7fc7c0

def z246 : W := mkw 0x0003020404100020 0x0000181020208001 0x040f06000c0000e8 0x1020783000600007

def z247 : W := mkw 0x0a10198a13091b00 0x005080cc509848d8 0xfa70398e331f1f15 0xafd381cc7198f8f8

def z248 : W := mkw 0x8ba5c0003ed6c000 0x9c5d2e0001f6b600 0x2380c0003fffe01f 0xc11c060001ffff00

def z249 : W := mkw 0x4a30990b00090900 0x025184c858004848 0xfa70f98ff01f1f11 0xafd387cc7f80f8f8

def z250 : W := mkw 0x4a20910100000000 0x0251048808000000 0x0200c181c0000000 0x0010060c0e000000

def z251 : W := mkw 0xdffdd9093ed6c000 0x9effeec849f6b600 0xfffff98fffffe01f 0xcfffffcc7fffff00

def z252 : W := mkw 0x3f5b3f4e3e9d0fa3 0x29fad9fa71f4e87d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z253 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0x38703800331fff15 0xe1c381c00198fff8

def z254 : W := mkw 0x20000090012016c1 0x01000004800900b6 0x0000000000001fe0 0x30000000000000ff

def z255 : W := mkw 0x14cd40002c544000 0x00a66a000162a200 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z256 : W := mkw 0x40ffcabfc5787868 0x7207fe55fe2bc3c3 0xe7ffc7ffcff8f8ef 0x7f3ffe3ffe7fc7c7

def z257 : W := mkw 0x40ffca2f841d0922 0x7207fe517c20e849 0x807fc00fc01f0001 0x8403fe007e00f800

def z258 : W := mkw 0xfffdfddb7fffffc5 0x9fffefeedbfffffe 0xffffffffffffffff 0xffffffffffffffff

def z259 : W := mkw 0xbf68b5d03ba696c1 0x9dfb45ae81dd34b6 0x7ff03ff03fe71ffe 0xbbff81ff81ff38ff

def z260 : W := mkw 0x3f0035403a800681 0x09f801aa01d40034 0x7c003e003c001ff8 0x3be001f001e000ff

def z261 : W := mkw 0x3f0135d27ff87ee9 0x09f809ae93ffc3f7 0x7f803ff03ff8ffff 0x7bfc01ff81ffc7ff

def z262 : W := mkw 0x3f00354028000480 0x01f801aa01400024 0x7f803ff03c001ff8 0x3bfc01ff81e000ff

def z263 : W := mkw 0x4ba4d1f193a01241 0x5a5d268f8c9d0092 0x0380c1f1c3e00006 0x001c060f8e1f0000

def z264 : W := mkw 0x344b26042c1404a2 0x21a259302160a025 0x7c0f3e003c001ff8 0x3be079f001e000ff

def z265 : W := mkw 0x3fffee0e2c1d0da2 0x31ffff707160e86d 0xfffffe0e3c1f1ff9 0xbffffff071e0f8ff

def z266 : W := mkw 0x20122ebec1293dea 0x21009175f60949ef 0x40003fffc0001fe0 0x320001fffe0000ff

def z267 : W := mkw 0x4ba6d36580000000 0x525d369b2c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z268 : W := mkw 0x0000009241283840 0x00000004920941c2 0xe780c7ffcff8f8ef 0x7f3c063ffe7fc7c7

def z269 : W := mkw 0xc0feca2fc00ba904 0x7607f6517e005d48 0x807fc00fc01fe001 0xc403fe007e00ff00

def z270 : W := mkw 0x5fffff6f84180820 0x72fffffb7c20c041 0xffffffffcc1818e9 0x3ffffffffe60c0c7

def z271 : W := mkw 0xca339b8f571bbb24 0x06519cdc7ab8ddd9 0xfe7fff8fff1ffffd 0xfff3fffc7ff8ffff

def z272 : W := mkw 0xca20910112028204 0x0651048808901410 0x0000000000000000 0x0000000000000000

def z273 : W := mkw 0x0184400000c04000 0x980c220000060200 0x0180000000e00002 0x000c000000070000

def z274 : W := mkw 0xea30bddb532bbfc5 0x075185eeda995dfe 0xfa70fffff31ffff5 0xffd387ffff98ffff

def z275 : W := mkw 0xbfede4503ef6c4c1 0x9dff6f2281f7b626 0xbfffc6703fffe0ff 0xddfffe3381ffff07

def z276 : W := mkw 0x20132e0e04190da2 0x210099707020c86d 0xe40f3e0e0c181fe9 0x3f2079f07060c0ff

def z277 : W := mkw 0xc0b7ca2fc45be92c 0x0605be517e22df49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z278 : W := mkw 0x0a00118013001200 0x0050008c00980090 0x0200018003000004 0x0010000c00180000

def z279 : W := mkw 0x0002020600080820 0x0000101030004041 0x4000060e000018e0 0x32000030700000c7

def z280 : W := mkw 0x1fedc00004504000 0x10ff6e0000228200 0xbfffc0000ff8e00f 0x4dfffe00007fc700

def z281 : W := mkw 0x354b26542cb404e3 0x29aa5932a165a027 0x058f06700ce000ea 0x102c783380670007

def z282 : W := mkw 0xca30990b120b8b04 0x065184c858905c58 0xf870380e301f1f11 0xafc381c07180f8f8

def z283 : W := mkw 0xca30990912038304 0x065184c848901c18 0x1870380030070710 0x80c381c001803838

def z284 : W := mkw 0xc030880900038104 0x0601844048001c08 0x0070000000070000 0x8003800000003800

def z285 : W := mkw 0x345b2e9e6d7d7dea 0x21a2d974f36bebef 0xfc7f3e0e3fffffff 0xffe3f9f071ffffff

def z286 : W := mkw 0xfe7bbf0f3e1f8fa6 0x27f3ddf879f0fc7d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z287 : W := mkw 0x1500244000000000 0x00a8012200000000 0x0580067000000000 0x002c003380000000

def z288 : W := mkw 0x000000003a800000 0x0800000001d40000 0x200000003fe0001e 0x0100000001ff0000

def z289 : W := mkw 0x1459080a2c1d0900 0x00a2c8405160e848 0xfc7f380e3c1f1f19 0xafe3f9c071e0f8f8

def z290 : W := mkw 0xcab4d9bbd36bfb4c 0x0655a6cdde9b5fda 0xfbf0f9fff3ffff17 0xefdf87cfff9ffff8

def z291 : W := mkw 0x4ba7d3f7c5787868 0x525d3e9fbe2bc3c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z292 : W := mkw 0x0000354000000000 0x000001aa00000000 0x40003ff000000000 0x020001ff80000000

def z293 : W := mkw 0xbffdec083ed7c582 0xbdffef6041f6be2c 0xbffff8003fffe71f 0xcdffffc001ffff38

def z294 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x078fc0000fe0e00e 0x403c7e00007f0700

def z295 : W := mkw 0xdffdd9093ed7c304 0x9effeec849f6be18 0xbffff8003fffe71f 0xcdffffc001ffff38

def z296 : W := mkw 0x8a20918013029200 0x0451048c00981490 0xfa70f980331fff15 0xefd387cc0198fff8

def z297 : W := mkw 0x5fffffffc5787868 0x72fffffffe2bc3c3 0xffffffffcff8f8ef 0x7ffffffffe7fc7c7

def z298 : W := mkw 0x4a30990900000000 0x025184c848000000 0x1870380000000000 0x00c381c000000000

def z299 : W := mkw 0x8ba4c0b0d3e2f048 0x9c5d2605869f1782 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z300 : W := mkw 0x4a30998913001200 0x025184cc48980090 0xfa70f98ff3001f14 0x2fd387cc7f9800f8

def z301 : W := mkw 0x0003029605381860 0x00001814b029c0c3 0xe78f07fe0ff818ef 0x3f3c783ff07fc0c7

def z302 : W := mkw 0x0a8753b6d7787a68 0x00543a9db6bbc3d3 0xff8ffffffff8ffff 0x7ffc7fffffffc7ff

def z303 : W := mkw 0x3fce77f4bba016c1 0x79fe73bfa5dd00b6 0x7f8f3ff03fe01ffe 0x3bfc79ff81ff00ff

def z304 : W := mkw 0xcba4d18153c2f204 0x9e5d268c0a9e1790 0x0380c181c3e0e006 0x401c060c0e1f0700

def z305 : W := mkw 0x7ffffffffff87ee9 0x7bffffffffffc3f7 0xfffffffffff8ffff 0x7fffffffffffc7ff

def z306 : W := mkw 0x0b00000012800000 0x0858000000940000 0x0380000003e00006 0x001c0000001f0000

def z307 : W := mkw 0x144a260400000000 0x20a2513020000000 0x040f060000000000 0x0020783000000000

def z308 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0x4200f98fc300ff04 0x621007cc7e1807f8

def z309 : W := mkw 0x00ecc00000000000 0x1007660000000000 0x807fc00000000000 0x0403fe0000000000

def z310 : W := mkw 0x344924002c140480 0x01a249200160a024 0xfc7f3e003c1f1ff9 0xbfe3f9f001e0f8ff

def z311 : W := mkw 0x7ffeff7da8a004c1 0x7bfff7fbed450026 0xdfffffffcce000ea 0x1efffffffe670007

def z312 : W := mkw 0x0b8753f6d7f87a69 0x085c3a9fb6bfc3d3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z313 : W := mkw 0xbf78ac083a878582 0xbdfbc56041d43c2c 0x1870380030070710 0x80c381c001803838

def z314 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z315 : W := mkw 0x144900002c140000 0x00a248000160a000 0x040f00000c000008 0x0020780000600000

def z316 : W := mkw 0x4a30998b41093b04 0x025184cc5a0849d8 0xda70f98fc0001f00 0x2ed387cc7e0000f8

def z317 : W := mkw 0xca209183530aba04 0x0651048c1a9855d0 0xe200c18fc318f805 0x6f10060c7e18c7c0

def z318 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0x987f380e301f0711 0x84c3f9c07180f838

def z319 : W := mkw 0x8000000012028000 0x0400000000901400 0x20000000331fe015 0xc10000000198ff00

def z320 : W := mkw 0x1f0035c013001200 0x00f801ae00980090 0x7f803ff033001f14 0x2bfc01ff819800f8

def z321 : W := mkw 0x2000354000000681 0x010001aa00000034 0x0000380000000700 0x000001c000000038

def z322 : W := mkw 0x545a3f6d80000000 0x62a2d1fb6c000000 0xdc7f3fffc0000000 0x0ee3f9fffe000000

def z323 : W := mkw 0x0086422480000000 0x0004321124000000 0x058f067000000000 0x002c783380000000

def z324 : W := mkw 0xdfffffffd77bfb6c 0x76fffffffebbdfdb 0xffffffffffffffff 0xffffffffffffffff

def z325 : W := mkw 0x1400240000000000 0x00a0012000000000 0x5c003e0000000000 0x0ae001f000000000

def z326 : W := mkw 0x8bedc00016d6c000 0x9c5f6e0000b6b600 0x83ffc00003ffe007 0xc41ffe00001fff00

def z327 : W := mkw 0xca3099895302b204 0x065184cc4a981590 0xda70f98fc300e004 0x4ed387cc7e180700

def z328 : W := mkw 0x5ffcfd6980000000 0x72ffe7eb4c000000 0x1bf0f9f1c0000000 0x00df87cf8e000000

def z329 : W := mkw 0x00020226c0082828 0x0000101136004141 0x0000000fc0000000 0x000000007e000000

def z330 : W := mkw 0x80edc0000456c000 0x94076e000022b600 0xa7ffc0000fffe00f 0xcd3ffe00007fff00

def z331 : W := mkw 0x34df6e2eac1d0da2 0x21a6fb717560e86d 0xfffffffffc1f1ff9 0xbfffffffffe0f8ff

def z332 : W := mkw 0xdfffdbbffffffb6c 0x9efffeddffffffdb 0xffffffffffffffff 0xffffffffffffffff

def z333 : W := mkw 0x205b0a0e2c1d0da2 0x2102d8507160e86d 0xa07f000e3c1f1ff9 0xb503f80071e0f8ff

def z334 : W := mkw 0x350024d03ba016c1 0x09a8012681dd00b6 0x258006703fe01ffe 0x312c003381ff00ff

def z335 : W := mkw 0x5fffff6fc4586828 0x72fffffb7e22c341 0xdfffffffc018e001 0x4efffffffe00c700

def z336 : W := mkw 0xc030888b410bb904 0x060184445a085dc8 0xe270c18fc31ff805 0xef13860c7e18ffc0

def z337 : W := mkw 0x0010088a41093900 0x00008044520849c8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z338 : W := mkw 0x3f583d483a850783 0x29fac1ea41d4283c 0x1870380030070710 0x80c381c001803838

def z339 : W := mkw 0xc010198b530bbb04 0x060080cc5a985dd8 0x6000398ff31fff15 0xe30001cc7f98fff8

def z340 : W := mkw 0x345b2e0c2c1404a2 0x21a2d9706160a025 0xdc7f3e0e0c0000e8 0x1ee3f9f070600007

def z341 : W := mkw 0x20122e0e00090da2 0x210091707000486d 0xf8703e0e301f1ff1 0xbfc381f07180f8ff

def z342 : W := mkw 0x7fffffffed7d7dea 0x73ffffffff6bebef 0xffffffffffffffff 0xffffffffffffffff

def z343 : W := mkw 0xca329bbfd32bbb6c 0x065194ddfe995ddb 0xfa70fffff31ffff5 0xffd387ffff98ffff

def z344 : W := mkw 0x5ffeffefc1083800 0x72fff7ff7e0841c0 0xffffffffc318f805 0x6ffffffffe18c7c0

def z345 : W := mkw 0xbfa4f5d03be2d6c1 0x9dfd27ae81df16b6 0x7f80fff03fe0fffe 0x7bfc07ff81ff07ff

def z346 : W := mkw 0xbf0035d27babbfc5 0x0df801ae93dd5dfe 0x7f803ff03fffffff 0xfbfc01ff81ffffff

def z347 : W := mkw 0xff30bd493a838785 0x0ff985ea49d41c3c 0x1870380030070710 0x80c381c001803838

def z348 : W := mkw 0x7e7bbf0f2c1d0da2 0x23f3ddf87960e86d 0xfe7fff8ffc1f1ff9 0xbff3fffc7fe0f8ff

def z349 : W := mkw 0x2011080a2c1d0da2 0x010088405160e86d 0xf870380e3c1f1ff9 0xbfc381c071e0f8ff

def z350 : W := mkw 0x00df4a2ec45d692a 0x2006fa517622eb49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z351 : W := mkw 0x8000000012038304 0x0400000000901c18 0x0000000030070710 0x8000000001803838

def z352 : W := mkw 0x3f8777f4bff056e9 0x09fc3bbfa5ff82b7 0x7f8f3ff03fe01ffe 0x3bfc79ff81ff00ff

def z353 : W := mkw 0x8a20800012028000 0x0451040000901400 0x1870000030070010 0x80c3800001803800

def z354 : W := mkw 0x000100002c140000 0x000008000160a000 0x200000003c1f0019 0x8100000001e0f800

def z355 : W := mkw 0x4a32bf6d80000000 0x625195fb6c000000 0xda70ffffc0000000 0x0ed387fffe000000

def z356 : W := mkw 0x7f7bbf4f2c1d0da2 0x73fbddfa7960e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z357 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0x838fc1ffc3f8e007 0x441c7e0ffe1fc700

def z358 : W := mkw 0x000100002cd44000 0x880008000166a200 0x000000000ce0000a 0x0000000000670000

def z359 : W := mkw 0x1f8540003ed04000 0x08fc2a0001f68200 0xbf8fc0003ff8e01f 0x4dfc7e0001ffc700

def z360 : W := mkw 0x7ffeff6dba800681 0x7bfff7fb6dd40034 0xdffffffff0000710 0x0effffffff800038

def z361 : W := mkw 0x200000003a800681 0x0900000001d40034 0x0000000030000710 0x0000000001800038

def z362 : W := mkw 0x0000008241083800 0x00000004120841c0 0x200000000318f805 0x610000000018c7c0

def z363 : W := mkw 0xbfedc0023edfcda2 0x9dff6e0011f6fe6d 0xbfffc0003fffffff 0xfdfffe0001ffffff

def z364 : W := mkw 0x0ba4c00000000000 0x105d260000000000 0x0380c00000000000 0x001c060000000000

def z365 : W := mkw 0x5fffff6dacd44000 0xfafffffb6d66a200 0xdfffffffcce0000a 0x0efffffffe670000

def z366 : W := mkw 0xdffeff6d92038304 0x76fff7fb6c901c18 0xdffffffff0070710 0x8effffffff803838

def z367 : W := mkw 0x54feee2d80000000 0x72a7f7716c000000 0xdc7ffe0fc0000000 0x0ee3fff07e000000

def z368 : W := mkw 0x0000009241283868 0x00000004920941c3 0x00000000000018e0 0x30000000000000c7

def z369 : W := mkw 0x5ffeca2d80000000 0x72fff6516c000000 0x9fffc00fc0000000 0x0cfffe007e000000

def z370 : W := mkw 0x008540b2c5787868 0x00042a05962bc3c3 0x2380c1f1cff8f8ef 0x711c060f8e7fc7c7

def z371 : W := mkw 0x40feff6d80000000 0x7207f7fb6c000000 0xc07fffffc0000000 0x0603fffffe000000

def z372 : W := mkw 0x0000001000200040 0x0000000080010002 0x058006700ce000ea 0x102c003380670007

def z373 : W := mkw 0x2b0035d013a016c1 0x095801ae809d00b6 0x43803ff003e01fe6 0x321c01ff801f00ff

def z374 : W := mkw 0x0000118001001200 0x0000008c00080090 0x4000398000001f00 0x220001cc000000f8

def z375 : W := mkw 0x3f0000903ba016c1 0x09f8000481dd00b6 0x3f8000003fe01ffe 0x39fc000001ff00ff

def z376 : W := mkw 0x1fecc0003a800000 0x18ff660001d40000 0xbfffc0003fe0001e 0x0dfffe0001ff0000

def z377 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x678007f00ff8f8ef 0x7b3c003f807fc7c7

def z378 : W := mkw 0x5ffeffefc1093b04 0x72fff7ff7e0849d8 0xdfffffffc0001f00 0x2efffffffe0000f8

def z379 : W := mkw 0x1448000028040000 0x00a2400001402000 0x1870000030070010 0x80c3800001803800

def z380 : W := mkw 0x345b2e9e2d3d1de2 0x21a2d974f169e8ef 0xffff3ffe3fff1fff 0xbffff9fff1fff8ff

def z381 : W := mkw 0x345b2e9e3fbd1fe3 0x29a2d974f1fde8ff 0xfc7f3e0e3fff1fff 0xbfe3f9f071fff8ff

def z382 : W := mkw 0x00ce422480000000 0x7006721124000000 0x000f000000000000 0x0000780000000000

def z383 : W := mkw 0xca31999b577bfb6c 0x06518cccdabbdfdb 0xfa70f98fffffffff 0xffd387cc7fffffff

def z384 : W := mkw 0x345b2ebeed3d3dea 0x21a2d975f769e9ef 0xfc7f3ffffc1f1ff9 0xbfe3f9ffffe0f8ff

def z385 : W := mkw 0x1400000028000000 0x00a0000001400000 0x3c0000003c000018 0x09e0000001e00000

def z386 : W := mkw 0x00874226c4586828 0x00043a113622c341 0xe40fc60fcc18f8e9 0x7f207e307e60c7c7

def z387 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x58003ff030001ff0 0x32c001ff818000ff

def z388 : W := mkw 0xffffff8f7fdfffa6 0xbffffffc7bfefffd 0xffffff8fffffffff 0xfffffffc7fffffff

def z389 : W := mkw 0x15ce666480000000 0x70ae733324000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z390 : W := mkw 0xdf30998b7b8bbb04 0x0ef984cc5bdc5dd8 0xfff0f98fffffff1f 0xefff87cc7ffffff8

def z391 : W := mkw 0x008642a6c1083800 0x00043215360841c0 0xe78fc7ffc318f805 0x6f3c7e3ffe18c7c0

def z392 : W := mkw 0x7ffefffd812016c1 0x73fff7ffec0900b6 0xdfffffffc0001fe0 0x3efffffffe0000ff

def z393 : W := mkw 0xdf7899093a878304 0x9efbc4c849d43c18 0x1870380030070710 0x80c381c001803838

def z394 : W := mkw 0x15cf42b6edfc7868 0x98ae7a15b76fe3c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z395 : W := mkw 0x0084402080000000 0x0004220104000000 0x0380c1f1c0000000 0x001c060f8e000000

def z396 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x380038003fe01ffe 0x31c001c001ff00ff

def z397 : W := mkw 0x1f0035d001201040 0x00f801ae80090082 0x7f803ff00fe018ee 0x3bfc01ff807f00c7

def z398 : W := mkw 0x00122e0c00000000 0x2000917060000000 0x40003e0e00000000 0x020001f070000000

def z399 : W := mkw 0x9fefc226fedee828 0x9cff7e1137f6f741 0xbfffc00fffffe01f 0xcdfffe007fffff00

def z400 : W := mkw 0x0000000000000000 0x0000000000000000 0x7800380030001f10 0x2bc001c0018000f8

def z401 : W := mkw 0x95edc0002cd6c000 0x9caf6e000166b600 0x85ffc0000cffe00b 0xc42ffe000067ff00

def z402 : W := mkw 0xdffeff6fc00ba904 0x76fff7fb7e005d48 0xdfffffffc01fe001 0xcefffffffe00ff00

def z403 : W := mkw 0x008642b6c1283868 0x00043215b60941c3 0xc78fc7ffc00018e0 0x3e3c7e3ffe0000c7

def z404 : W := mkw 0x0000000000000000 0x0000000000000000 0x478007f000000000 0x0a3c003f80000000

def z405 : W := mkw 0x1f0000003a800000 0x08f8000001d40000 0x1800000030000010 0x00c0000001800000

def z406 : W := mkw 0x7ffeff6da8000480 0x73fff7fb6d400024 0xfffffffffc001ff8 0x3fffffffffe000ff

def z407 : W := mkw 0x008642b6c1687868 0x00043215b60b43c3 0x4380c7ffc3e0f8e6 0x721c063ffe1f07c7

def z408 : W := mkw 0x3f5b2e0e3e9d0da2 0x29fad97071f4e86d 0xffff3e0e3fff1fff 0xbffff9f071fff8ff

def z409 : W := mkw 0xfe78bd8b7b0fbf86 0x27f3c5ec5bd87dfc 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z410 : W := mkw 0x0001000004504000 0x0000080000228200 0x200000000ff8e00f 0x41000000007fc700

def z411 : W := mkw 0x000202b6c1283868 0x00001015b60941c3 0x678007ffcfe018ee 0x3b3c003ffe7f00c7

def z412 : W := mkw 0x7fa4f5f1bba016c1 0x5bfd27af8ddd00b6 0x7f80fff1ffe01ffe 0x3bfc07ff8fff00ff

def z413 : W := mkw 0xcbb4d9ebd30bbb04 0x565da6cf5e985dd8 0xfbf0f9fff31fff15 0xefdf87cfff98fff8

def z414 : W := mkw 0x9e6980003e168000 0x04f34c0001f0b400 0xbe7fc0003f1fe01d 0xcdf3fe0001f8ff00

def z415 : W := mkw 0x3e5b3f8e3f1d1fa2 0x21f2d9fc71f8e8fd 0xfe7f3f8e3f1f1ffd 0xbff3f9fc71f8f8ff

def z416 : W := mkw 0x4010190900000000 0x020080c848000000 0x4000398fc0000000 0x020001cc7e000000

def z417 : W := mkw 0x7f123ffdbba016c1 0x6bf891ffeddd00b6 0x7f803fffffe01ffe 0x3bfc01ffffff00ff

def z418 : W := mkw 0x9fedc0903ff6d040 0x9cff6e0481ffb682 0xffffc7f03ffff8ff 0xfffffe3f81ffffc7

def z419 : W := mkw 0x0000009001201040 0x0000000480090082 0x400007f0000018e0 0x3200003f800000c7

def z420 : W := mkw 0xc0ffca2d8456c000 0xf607fe516c22b600 0x807fc00fc01fe001 0xc403fe007e00ff00

def z421 : W := mkw 0x40feca2d80000000 0x7207f6516c000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z422 : W := mkw 0x005a0a0c00000000 0x2002d05060000000 0x807f000e00000000 0x0403f80070000000

def z423 : W := mkw 0x3f0035403a800681 0x09f801aa01d40034 0x5f803ff030000710 0x0afc01ff81800038

def z424 : W := mkw 0x1f0000903ba01040 0x08f8000481dd0082 0x7f8007f03fe018fe 0x3bfc003f81ff00c7

def z425 : W := mkw 0x40967f6d80000000 0x6204b3fb6c000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z426 : W := mkw 0x4000118141003204 0x0200008c0a080190 0x00000181c0000000 0x0000000c0e000000

def z427 : W := mkw 0x15cf66f6c5787868 0x70ae7b37b62bc3c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z428 : W := mkw 0x80000082530bbb04 0x0400000412985dd8 0xe200c18ff31fff15 0xef10060c7f98fff8

def z429 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0x5870398ff0071f10 0xa2c381cc7f8038f8

def z430 : W := mkw 0x2000001028a004c1 0x0900000081450026 0x000000000ce000ea 0x1000000000670007

def z431 : W := mkw 0x4010080b40092904 0x020080405a004948 0x0000000fc0000000 0x000000007e000000

def z432 : W := mkw 0x80efc2b6c57ef868 0x94077e15b62bf7c3 0xe7ffc7ffcffff8ef 0xff3ffe3ffe7fffc7

def z433 : W := mkw 0x3f123fde3ba91fe3 0x29f891fef1dd48ff 0x7f803ffe3fe01ffe 0x3bfc01fff1ff00ff

def z434 : W := mkw 0x3e0035803b001680 0x01f001ac01d800b4 0x7e003f803f001ffc 0x3bf001fc01f800ff

def z435 : W := mkw 0x208742b6ed7d7dea 0x01043a15b76bebef 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z436 : W := mkw 0xc0b7cabfc57bf96c 0x0605be55fe2bdfcb 0xe7ffc7ffcffff8ef 0xff3ffe3ffe7fffc7

def z437 : W := mkw 0x0087422484504000 0x00043a1124228200 0xe78fc7ffcff8e00f 0x4f3c7e3ffe7fc700

def z438 : W := mkw 0x3f0337d63fb81ee1 0x09f819beb1fdc0f7 0xff8f3ffe3ff81fff 0x3ffc79fff1ffc0ff

def z439 : W := mkw 0x000011d001201241 0x0000008e80090092 0x000001f000000000 0x0000000f80000000

def z440 : W := mkw 0x9fecc00012c2c000 0x9cff660000961600 0x9fffc00003e0e006 0x4cfffe00001f0700

def z441 : W := mkw 0x340035d0292016c1 0x01a001ae814900b6 0x7c003ff03c001ff8 0x3be001ff81e000ff

def z442 : W := mkw 0x00974abec5797968 0x0004ba55f62bcbcb 0xffffffffffffffff 0xffffffffffffffff

def z443 : W := mkw 0x3f0035403a800681 0x09f801aa01d40034 0x3f8038003fe0071e 0x09fc01c001ff0038

def z444 : W := mkw 0x9fedc0827fdffb04 0x9cff6e0413feffd8 0xbfffc0003fffff1f 0xedfffe0001fffff8

def z445 : W := mkw 0x5f7abf4d00000000 0x72fbd5fa68000000 0xdc7f3e0e00000000 0x0ee3f9f070000000

def z446 : W := mkw 0x9fedc0000456c000 0x94ff6e000022b600 0x9fffc000001fe001 0xccfffe000000ff00

def z447 : W := mkw 0x4afedb2d80000000 0x7257f6d96c000000 0xda7ff98fc0000000 0x0ed3ffcc7e000000

def z448 : W := mkw 0xca30999b532bbb44 0x065184ccda995dda 0xfff0ffffffffffff 0xffff87ffffffffff

def z449 : W := mkw 0xde79998b7f1fbb04 0x06f3cccc5bf8fdd8 0xfe7ff98fff1fff1d 0xeff3ffcc7ff8fff8

def z450 : W := mkw 0x60123ffd812016c1 0x630091ffec0900b6 0x40003fffc0001fe0 0x320001fffe0000ff

def z451 : W := mkw 0x145a2e0e00090900 0x20a2d17070004848 0xfc7f3e0e301f1f11 0xafe3f9f07180f8f8

def z452 : W := mkw 0x3f8475f0fbe076c9 0x09fc23af87df03b6 0x7f80fff1ffe0fffe 0x7bfc07ff8fff07ff

def z453 : W := mkw 0x20102c0800010582 0x210081604000082c 0x0000380000000700 0x000001c000000038

def z454 : W := mkw 0x8a20800012028000 0x0451040000901400 0x0200c0000300e004 0x4010060000180700

def z455 : W := mkw 0x74ffee2fac1d0da2 0x73a7ff717d60e86d 0xfc7ffe0ffc1f1ff9 0xbfe3fff07fe0f8ff

def z456 : W := mkw 0x40977fffc5787868 0x6204bbfffe2bc3c3 0xe78fffffcff8f8ef 0x7f3c7ffffe7fc7c7

def z457 : W := mkw 0xffb7fffffffbffed 0x0ffdbfffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z458 : W := mkw 0xdfedd161bed6c000 0xdeff6e8b0df6b600 0xbfffc1f1ffffe01f 0xcdfffe0f8fffff00

def z459 : W := mkw 0x0087420604584820 0x00043a103022c241 0xe78fc60e0ff8f8ef 0x7f3c7e30707fc7c7

def z460 : W := mkw 0xb4ffee0e2c5fcda2 0xb5a7ff707162fe6d 0xfc7ffe0e3c1ffff9 0xffe3fff071e0ffff

def z461 : W := mkw 0x35df6e0e2cdd4da2 0xb9aefb707166ea6d 0xfdff3e0e3cff1ffb 0xbfeff9f071e7f8ff

def z462 : W := mkw 0x5fffff6d84504000 0x72fffffb6c228200 0xffffffffcff8e00f 0x4ffffffffe7fc700

def z463 : W := mkw 0x344b26062c1c0ca2 0x21a259303160e065 0xe40f060e0c1818e9 0x3f2078307060c0c7

def z464 : W := mkw 0xca30880b520ba904 0x065184405a905d48 0xba70c00ff31fe015 0xcdd386007f98ff00

def z465 : W := mkw 0x145b2e0e04180820 0x20a2d9707020c041 0xfc7f3e0e0c1818e9 0x3fe3f9f07060c0c7

def z466 : W := mkw 0xdfffff6d8456c000 0xf6fffffb6c22b600 0xdfffffffc01fe001 0xcefffffffe00ff00

def z467 : W := mkw 0xfe78bd093a078786 0x27f3c5e849d03c3c 0x1870380030070710 0x80c381c001803838

def z468 : W := mkw 0x145b2e0e041d0922 0x20a2d9707020e849 0xdc7f3e0e001f0001 0x8ee3f9f07000f800

def z469 : W := mkw 0xdffdc80b7edfe904 0x9effee405bf6ff48 0xbfffc00fffffe01f 0xcdfffe007fffff00

def z470 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0x258f06700ff8f8ef 0x712c7833807fc7c7

def z471 : W := mkw 0x2a0011903ba016c1 0x0950008c81dd00b6 0x7a0039803fe01ffe 0x3bd001cc01ff00ff

def z472 : W := mkw 0x5fecd16180000000 0x52ff668b0c000000 0x9fffc1f1c0000000 0x0cfffe0f8e000000

def z473 : W := mkw 0x5ffcd90900000000 0x12ffe6c848000000 0xdffff98fc0000000 0x0effffcc7e000000

def z474 : W := mkw 0x4010198b41093b04 0x020080cc5a0849d8 0xe200f98fc318ff05 0x6f1007cc7e18c7f8

def z475 : W := mkw 0x3f0035d0012016c1 0x01f801ae800900b6 0x5f803ff000001fe0 0x3afc01ff800000ff

def z476 : W := mkw 0x000000b0c1203048 0x0000000586090182 0x000001f1c0000000 0x0000000f8e000000

def z477 : W := mkw 0x3f4b37d43fb416e3 0x29fa59bea1fda0b7 0x7f8f3ff03fe01ffe 0x3bfc79ff81ff00ff

def z478 : W := mkw 0xdffcd98b530bbb04 0x16ffe6cc5a985dd8 0xfffff98ff31fff15 0xefffffcc7f98fff8

def z479 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0x440f3e0e0c001fe8 0x322079f0706000ff

def z480 : W := mkw 0x9fefc224bed6c000 0x9cff7e1125f6b600 0xffffc7ffffffe01f 0xcffffe3fffffff00

def z481 : W := mkw 0x1448000000000000 0x00a2400000000000 0x9c7f000000000000 0x0ce3f80000000000

def z482 : W := mkw 0x9f0100003ed6c000 0x8cf8080001f6b600 0x3f8000003fffe01f 0xc9fc000001ffff00

def z483 : W := mkw 0x340326062c180ca0 0x01a019303160c065 0xfc0f3e0e3c181ff9 0x3fe079f071e0c0ff

def z484 : W := mkw 0xdf30bdcb530bbb04 0x06f985ee5a985dd8 0xfff0fffff31fff15 0xefff87ffff98fff8

def z485 : W := mkw 0xbf7bae0e3e9f8da2 0xbdfbdd7071f4fc6d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z486 : W := mkw 0x745b3f8f6d1d3fa6 0x23a2d9fc7b68e9fd 0xfc7f3f8ffc1f1ff9 0xbfe3f9fc7fe0f8ff

def z487 : W := mkw 0x348766b6ed787ce8 0x01a43b35b76bc3e7 0xff8ffffffff8ffff 0x7ffc7fffffffc7ff

def z488 : W := mkw 0xbfffffde3fffdfe3 0xbdfffffef1fffeff 0xfffffffe3fffffff 0xfffffffff1ffffff

def z489 : W := mkw 0x15de6e6c80000000 0x70aef37364000000 0xddff3e7e00000000 0x0eeff9f3f0000000

def z490 : W := mkw 0x35ce6674a8a004c1 0x79ae7333a5450026 0x058f06700ce000ea 0x102c783380670007

def z491 : W := mkw 0x40120a2d80000000 0x620090516c000000 0x0000000fc0000000 0x000000007e000000

def z492 : W := mkw 0xcaa7d3b7d77afa6c 0x06553e9dbebbd7d3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z493 : W := mkw 0x1ffeee0c00000000 0x30fff77060000000 0xdffffe0e00000000 0x0efffff070000000

def z494 : W := mkw 0xbf68b5403a868681 0x9dfb45aa01d43434 0x1870380030070710 0x80c381c001803838

def z495 : W := mkw 0x00cd400004544000 0x90066a000022a200 0x000f000000000000 0x0000780000000000

def z496 : W := mkw 0x9f6980003ed6c000 0x9cfb4c0001f6b600 0x387000003fffe01f 0xc1c3800001ffff00

def z497 : W := mkw 0xc030888b530bbb04 0x060184445a985dd8 0xa070c00ff31fff15 0xe50386007f98fff8

def z498 : W := mkw 0xdfffffefffdffb04 0xfeffffff7ffeffd8 0xffffffffffffff1f 0xeffffffffffffff8

def z499 : W := mkw 0x200302062c1d0da2 0x010018103160e86d 0xe40f060e3c1f1ff9 0xbf20783071e0f8ff

def z500 : W := mkw 0x1f0035403a800000 0x08f801aa01d40000 0x7f803ff03fe0001e 0x0bfc01ff81ff0000

def z501 : W := mkw 0x8000000012c2c000 0x8c00000000961600 0x0000000003e0e006 0x40000000001f0700

def z502 : W := mkw 0xcafedbafd30bbb04 0x7657f6dd7e985dd8 0xfa7ff98ff31fff15 0xefd3ffcc7f98fff8

def z503 : W := mkw 0x345b3fde2d3d1fe3 0x21a2d9fef169e8ff 0xfc7f3ffe3c1f1ff9 0xbfe3f9fff1e0f8ff

def z504 : W := mkw 0xbf0135d03ff6d6c1 0x8df809ae81ffb6b6 0x7f803ff03fffffff 0xfbfc01ff81ffffff

def z505 : W := mkw 0x2000000200090da2 0x010000001000486d 0x0000000000001fe0 0x30000000000000ff

def z506 : W := mkw 0x5feef76580000000 0x72ff77bb2c000000 0x078fc7f1c0000000 0x003c7e3f8e000000

def z507 : W := mkw 0x800100000456c000 0x840008000022b600 0x00000000001fe001 0xc00000000000ff00

def z508 : W := mkw 0xca32bfefd30bbb04 0x665195ff7e985dd8 0xfa70fffff31fff15 0xefd387ffff98fff8

def z509 : W := mkw 0x0000000000000000 0x0000000000000000 0xc200c18fc0000000 0x0e10060c7e000000

def z510 : W := mkw 0x8a30880a120b8900 0x0451844050905c48 0xfa70f80e331fff15 0xefd387c07198fff8

def z511 : W := mkw 0xff30bdd93ba397c5 0x0ff985eec9dd1cbe 0x7ff03ff03fe71ffe 0xbbff81ff81ff38ff

def z512 : W := mkw 0x200035d0012016c1 0x010001ae800900b6 0x67803ff00fe01fee 0x3b3c01ff807f00ff

def z513 : W := mkw 0xc07b8a0f441fa926 0x2603dc507a20fd49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z514 : W := mkw 0x0184406080000000 0x500c220304000000 0x0180007000000000 0x000c000380000000

def z515 : W := mkw 0x145b0a0e2c1d0922 0x20a2d8507160e849 0xbc7f000e3c1f0019 0x8de3f80071e0f800

def z516 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1f80000000000000 0x08fc000000000000

def z517 : W := mkw 0x0001000004100000 0x0000080000208000 0xa40f00000c180009 0x0d2078000060c000

def z518 : W := mkw 0x9fedc0827fdef800 0x9cff6e0413fef7c0 0xffffc18ffffff81f 0xeffffe0c7fffffc0

def z519 : W := mkw 0xffffffefff1fbfa6 0x77ffffff7ff8fdfd 0xffffffffff1ffffd 0xfffffffffff8ffff

def z520 : W := mkw 0x3f0135d23fbd1fe3 0x09f809ae91fde8ff 0x7f803ff03fff1fff 0xbbfc01ff81fff8ff

def z521 : W := mkw 0x8ba7c2b6d7faf868 0x9c5d3e15b6bfd7c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z522 : W := mkw 0x34592c0a2c1d0da2 0x21a2c9605160e86d 0x387038003c1f1ff9 0xb1c381c001e0f8ff

def z523 : W := mkw 0x0010080800000000 0x0000804040000000 0xd870380e00000000 0x0ec381c070000000

def z524 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0xa00fc00fcff8f8ef 0x75007e007e7fc7c7

def z525 : W := mkw 0x9f2080003a828000 0x0cf9040001d41400 0xbff0c0003fffe01f 0xcdff860001ffff00

def z526 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0x458f07ffcce018ea 0x322c783ffe6700c7

def z527 : W := mkw 0x345a2e0e280d0da2 0x21a2d1707140686d 0x58703e0e30071ff0 0xb2c381f0718038ff

def z528 : W := mkw 0x0003029645787868 0x00001814b22bc3c3 0xe40f060e0ff8f8ef 0x7f207830707fc7c7

def z529 : W := mkw 0x35cf66042cd444a2 0xb9ae7b302166a225 0x058f06000ce000ea 0x102c783000670007

def z530 : W := mkw 0xa00100903ff6d6c1 0x8d00080481ffb6b6 0x200000003fffffff 0xf100000001ffffff

def z531 : W := mkw 0x34582c0828050582 0x21a2c1604140282c 0x7c703e003c071ff8 0xbbe381f001e038ff

def z532 : W := mkw 0x008742b4c5707068 0x00043a15a62b8383 0x078fc7f1cfe0e0ee 0x503c7e3f8e7f0707

def z533 : W := mkw 0x9ffdc80a3edfc900 0x9cffee4051f6fe48 0xfffff80e3fffff1f 0xefffffc071fffff8

def z534 : W := mkw 0x34122e0e28090da2 0x21a091707140486d 0x7c003e0e3c001ff8 0x3be001f071e000ff

def z535 : W := mkw 0x0a00118253083a00 0x0050008c129841d0 0xfa00f98ff318ff15 0x6fd007cc7f98c7f8

def z536 : W := mkw 0x4ba4d1f1c1607048 0x525d268f8e0b0382 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z537 : W := mkw 0x40a4c02180000000 0x520526010c000000 0x0000c001c0000000 0x000006000e000000

def z538 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x078007f00fe000ee 0x103c003f807f0007

def z539 : W := mkw 0x0087423684784868 0x00043a11b423c243 0xe58f067e0cf818eb 0x3f2c7833f067c0c7

def z540 : W := mkw 0x0b00114012800201 0x0858008a00940010 0x0000000000000000 0x0000000000000000

def z541 : W := mkw 0x4a10198b53093b04 0x025080cc5a9849d8 0x7a00398ff3001f14 0x2bd001cc7f9800f8

def z542 : W := mkw 0x3f0035d27ba83ec1 0x09f801ae93dd41f6 0xff80fffffff8ffff 0x7ffc07ffffffc7ff

def z543 : W := mkw 0xcb3099db53abbb45 0x0e5984ceda9d5dda 0xfbf0f9fff3ffff17 0xefdf87cfff9ffff8

def z544 : W := mkw 0xa00000927babbfc5 0x0d00000493dd5dfe 0x200000003fffffff 0xf100000001ffffff

def z545 : W := mkw 0x0000009001201040 0x0000000480090082 0x038001f003e00006 0x001c000f801f0000

def z546 : W := mkw 0x0000008241083800 0x00000004120841c0 0x4000018fc0001800 0x2200000c7e0000c0

def z547 : W := mkw 0x0087423484704068 0x00043a11a4238203 0xa78fc6700ff8e0ef 0x5d3c7e33807fc707

def z548 : W := mkw 0x40ffca2fc4586828 0x7207fe517e22c341 0x807fc00fc018e001 0x4403fe007e00c700

def z549 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x1dff3e7000000000 0x00eff9f380000000

def z550 : W := mkw 0xca31998b7fdffb04 0x8e518ccc5bfeffd8 0xfa70f98fffffff1f 0xefd387cc7ffffff8

def z551 : W := mkw 0x8a2180003ed6c000 0x8c510c0001f6b600 0xba70c0003fffe01f 0xcdd3860001ffff00

def z552 : W := mkw 0x40975bbfc5797b6c 0x0204baddfe2bcbdb 0xe78fffffcff8ffef 0x7f3c7ffffe7fc7ff

def z553 : W := mkw 0x200000903ba016c1 0x0900000481dd00b6 0x678007f03fe01ffe 0x3b3c003f81ff00ff

def z554 : W := mkw 0xca30990912038304 0x065184c848901c18 0xba70f800331fe715 0xcdd387c00198ff38

def z555 : W := mkw 0x1fcd40003ed44000 0x98fe6a0001f6a200 0x3f8f00003fe0001e 0x09fc780001ff0000

def z556 : W := mkw 0x0000008041003000 0x0000000402080180 0x0200c181c300e004 0x4010060c0e180700

def z557 : W := mkw 0x0086422480000000 0x0004321124000000 0x800fc00fc0000000 0x04007e007e000000

def z558 : W := mkw 0x15cf4234acf44068 0x98ae7a11a567a203 0x058f06700ce000ea 0x102c783380670007

def z559 : W := mkw 0x0000000200080800 0x0000000010004040 0xe000000e00181801 0x2f0000007000c0c0

def z560 : W := mkw 0x345b2e0c2c1505a2 0x21a2d9706160a82d 0x1c7f3e003c0707f8 0x90e3f9f001e0383f

def z561 : W := mkw 0x1f0035d013a01241 0x08f801ae809d0092 0x5f803ff003e00006 0x0afc01ff801f0000

def z562 : W := mkw 0x8020800000028000 0x0401040000001400 0x8070c000001fe001 0xc40386000000ff00

def z563 : W := mkw 0x0002020400000000 0x0000101020000000 0xc40f060e00000000 0x0e20783070000000

def z564 : W := mkw 0x5ffeffffc1283868 0x72fff7fffe0941c3 0xdfffffffc00018e0 0x3efffffffe0000c7

def z565 : W := mkw 0x808742b6d77bfb6c 0x04043a15b6bbdfdb 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z566 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x987fc000301fe011 0xc4c3fe000180ff00

def z567 : W := mkw 0x0000009013a01241 0x08000004809d0092 0x0000000003e00006 0x00000000001f0000

def z568 : W := mkw 0x8a208082530bbb04 0x0451040412985dd8 0xba70c000331fff15 0xedd386000198fff8

def z569 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200c0000318e005 0x4d1006000018c700

def z570 : W := mkw 0x9f6880003a868000 0x9cfb440001d43400 0xba70c000331fe015 0xcdd386000198ff00

def z571 : W := mkw 0x0000000200090900 0x0000000010004848 0x20000000301f1f11 0xa10000000180f8f8

def z572 : W := mkw 0x0058080800050102 0x2002c04040002808 0x0070000000070000 0x8003800000003800

def z573 : W := mkw 0x0010080a00090900 0x0000804050004848 0x4000380e00001f00 0x220001c0700000f8

def z574 : W := mkw 0x14df6ebec5787868 0x20a6fb75f62bc3c3 0xffffffffcff8f8ef 0x7ffffffffe7fc7c7

def z575 : W := mkw 0x1fefc2b6c5787868 0x10ff7e15b62bc3c3 0xffffc7ffcff8f8ef 0x7ffffe3ffe7fc7c7

def z576 : W := mkw 0xfeffffbfff7fffee 0x27f7fffdfffbffff 0xffffffffffffffff 0xffffffffffffffff

def z577 : W := mkw 0x4bb4d96980000000 0x525da6cb4c000000 0xdbf0f9ffc0000000 0x0edf87cffe000000

def z578 : W := mkw 0x0000000000000000 0x0000000000000000 0x640006000c0018e8 0x3b200030006000c7

def z579 : W := mkw 0x5ffeff6f80090900 0x72fff7fb7c004848 0xfffffffff01f1f11 0xafffffffff80f8f8

def z580 : W := mkw 0xdffdfd493ed6c000 0xfeffefea49f6b600 0xbffff8003fffe01f 0xcdffffc001ffff00

def z581 : W := mkw 0x004b020404140022 0x200258102020a001 0x000f000000000000 0x0000780000000000

def z582 : W := mkw 0x34df6e0e2c5d4da2 0x21a6fb707162ea6d 0xfffffe0e3fffffff 0xfffffff071ffffff

def z583 : W := mkw 0x0001001004704068 0x0000080080238203 0x000000000ce000ea 0x1000000000670007

def z584 : W := mkw 0xea31998b7f1fbfa6 0x07518ccc5bf8fdfd 0xfa70f98fff1ffffd 0xffd387cc7ff8ffff

def z585 : W := mkw 0x34df6e2eec5d6daa 0x21a6fb717762eb6d 0xfc7ffe0ffc1ffff9 0xffe3fff07fe0ffff

def z586 : W := mkw 0x4000116180000000 0x4200008b0c000000 0x000001f1c0000000 0x0000000f8e000000

def z587 : W := mkw 0x808540003ed6c000 0x8c042a0001f6b600 0xa78fc0003fffe01f 0xcd3c7e0001ffff00

def z588 : W := mkw 0x00df4abec57d796a 0x2006fa55f62bebcb 0xe7ffc7ffcffff8ef 0xff3ffe3ffe7fffc7

def z589 : W := mkw 0x800000805302b204 0x0400000402981590 0x000000000300e004 0x4000000000180700

def z590 : W := mkw 0x4078880900000000 0x7203c44048000000 0x0070000000000000 0x0003800000000000

def z591 : W := mkw 0x340024903ba016c1 0x09a0012481dd00b6 0x7c003e003fe01ffe 0x3be001f001ff00ff

def z592 : W := mkw 0x15cf667484704068 0x70ae7b33a4238203 0x058f06700ce000ea 0x102c783380670007

def z593 : W := mkw 0x2b0011d03ba016c1 0x0958008e81dd00b6 0x238001f03fe01ffe 0x311c000f81ff00ff

def z594 : W := mkw 0x0a00000012000000 0x0050000000900000 0x3a00000033000014 0x09d0000001980000

def z595 : W := mkw 0x0000009001201040 0x0000000480090082 0x200000000fe018ee 0x31000000007f00c7

def z596 : W := mkw 0x00120a0e00090922 0x2000905070004849 0x0000000e00000000 0x0000000070000000

def z597 : W := mkw 0x4010198b41093b04 0x020080cc5a0849d8 0xf870398ff01f1f11 0xafc381cc7f80f8f8

def z598 : W := mkw 0x5f78bd4900000000 0x72fbc5ea48000000 0x5ff03ff000000000 0x0aff81ff80000000

def z599 : W := mkw 0x3f5a3fdc3ba016c1 0x29fad1fee1dd00b6 0xffff3ffe3fe01ffe 0x3ffff9fff1ff00ff

def z600 : W := mkw 0x80ffca0e045fc922 0xb407fe507022fe49 0x807fc00e001fe001 0xc403fe007000ff00

def z601 : W := mkw 0xbfefe6043ed6c4a2 0xbdff7f3021f6b625 0xbfffc6003fffe0ff 0xddfffe3001ffff07

def z602 : W := mkw 0x808742b6fffef868 0x8c043a15b7fff7c3 0xe78fc7fffffff8ff 0xff3c7e3fffffffc7

def z603 : W := mkw 0x8a208082530ab800 0x04510404129855c0 0xfa70c18ff31ff815 0xefd3860c7f98ffc0

def z604 : W := mkw 0x80000002400ba904 0x0400000012005d48 0x00000000001fe001 0xc00000000000ff00

def z605 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0xe200c18fcff8f8ef 0x7f10060c7e7fc7c7

def z606 : W := mkw 0x3f00355028a004c1 0x09f801aa81450026 0x5f803ff00ce000ea 0x1afc01ff80670007

def z607 : W := mkw 0x200237f6c1283ee9 0x010011bfb60941f7 0x40003fffc0001fe0 0x320001fffe0000ff

def z608 : W := mkw 0x2000240000000480 0x0100012000000024 0x40003e0000001fe0 0x320001f0000000ff

def z609 : W := mkw 0x1f8777f6c5787868 0x00fc3bbfb62bc3c3 0xff8fffffcff8f8ef 0x7ffc7ffffe7fc7c7

def z610 : W := mkw 0x55feee6d80000000 0x72aff7736c000000 0x85ffc67fc0000000 0x042ffe33fe000000

def z611 : W := mkw 0x3400240028000480 0x01a0012001400024 0x040006000c0000e8 0x1020003000600007

def z612 : W := mkw 0x4ab7dbbfc5787868 0x0255beddfe2bc3c3 0xffffffffcff8f8ef 0x7ffffffffe7fc7c7

def z613 : W := mkw 0x9fffee0c3ed6c000 0xbcffff7061f6b600 0xfffffe0e3fffe01f 0xcffffff071ffff00

def z614 : W := mkw 0x0000008241093b04 0x00000004120849d8 0x0000000000001f00 0x20000000000000f8

def z615 : W := mkw 0x3fcd75d03ff456c1 0x99fe6bae81ffa2b6 0x7f8f3ff03fe01ffe 0x3bfc79ff81ff00ff

def z616 : W := mkw 0x15cf6664acd44000 0xf8ae7b332566a200 0x058f06700ce0000a 0x002c783380670000

def z617 : W := mkw 0xcba4d1e1d302b204 0x565d268f0e981590 0x0380c1f1c300e004 0x401c060f8e180700

def z618 : W := mkw 0x0087423484704068 0x00043a11a4238203 0xc78fc7ffcce000ea 0x1e3c7e3ffe670007

def z619 : W := mkw 0x1fedc0002cd44000 0x98ff6e000166a200 0x9fffc0000ce0000a 0x0cfffe0000670000

def z620 : W := mkw 0x1548000028840000 0x98aa400001442000 0x0000000000000000 0x0000000000000000

def z621 : W := mkw 0x4b20914100000000 0x5259048a08000000 0x0000000000000000 0x0000000000000000

def z622 : W := mkw 0x20002450002004c1 0x0100012280010026 0x00000670000000e0 0x1000003380000007

def z623 : W := mkw 0x5ffefffd93a01241 0x7afff7ffec9d0092 0xdfffffffc3e00006 0x0efffffffe1f0000

def z624 : W := mkw 0x0087422684180820 0x00043a113420c041 0xe78fc7ffcc1818e9 0x3f3c7e3ffe60c0c7

def z625 : W := mkw 0x145b2e0c2c140000 0x20a2d9706160a000 0xfc7f3e0e3c1f0019 0x8fe3f9f071e0f800

def z626 : W := mkw 0x800100827fdffb04 0x8c00080413feffd8 0x200000003fffff1f 0xe100000001fffff8

def z627 : W := mkw 0xbfffeebefffffdea 0xbdffff75f7ffffef 0xffffffffffffffff 0xffffffffffffffff

def z628 : W := mkw 0x008642b481201040 0x00043215a4090082 0xe78fc7ffcfe018ee 0x3f3c7e3ffe7f00c7

def z629 : W := mkw 0xfe30bd8b7b0bbf84 0x07f185ec5bd85dfc 0xfe70ff8fff1ffffd 0xfff387fc7ff8ffff

def z630 : W := mkw 0x345a2e0e00090da2 0x21a2d1707000486d 0xdc7f3e0e00001fe0 0x3ee3f9f0700000ff

def z631 : W := mkw 0x1fecf54000000000 0x10ff67aa00000000 0xdffffff000000000 0x0effffff80000000

def z632 : W := mkw 0xf47bae0f6c1fada6 0x27a3dd707b60fd6d 0xfc7ffe0ffc1ffff9 0xffe3fff07fe0ffff

def z633 : W := mkw 0x3f0035c03b801681 0x09f801ae01dc00b4 0x7a00398033001f14 0x2bd001cc019800f8

def z634 : W := mkw 0x8010088a530bbb04 0x0400804452985dd8 0xf870380e331fff15 0xefc381c07198fff8

def z635 : W := mkw 0x1f8742b6fff87868 0x08fc3a15b7ffc3c3 0xff8fc7fffff8f8ff 0x7ffc7e3fffffc7c7

def z636 : W := mkw 0x7ffeff6f80090da2 0x73fff7fb7c00486d 0xdfffffffc0001fe0 0x3efffffffe0000ff

def z637 : W := mkw 0x15cc400000000000 0x10ae620000000000 0x058f000000000000 0x002c780000000000

def z638 : W := mkw 0x3400240028000480 0x01a0012001400024 0x1800380030000710 0x00c001c001800038

def z639 : W := mkw 0x9fecc0003ac6c000 0x9cff660001d63600 0x1bf0c00033e7e016 0xc0df8600019f3f00

def z640 : W := mkw 0x0b8451f0d3e07249 0x085c228f869f0392 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z641 : W := mkw 0x1f4900003e940000 0x08fa480001f4a000 0xbfff00003fff001f 0x8dfff80001fff800

def z642 : W := mkw 0x5fffff6dac140000 0x72fffffb6d60a000 0xfffffffffc1f0019 0x8fffffffffe0f800

def z643 : W := mkw 0x3f103dda3ba91fc1 0x09f881eed1dd48fe 0xfff03ffe3fff1fff 0xbfff81fff1fff8ff

def z644 : W := mkw 0x3fecf5d03ba016c1 0x19ff67ae81dd00b6 0xfffffff03fe01ffe 0x3fffffff81ff00ff

def z645 : W := mkw 0x2a0035d0132016c1 0x015001ae809900b6 0x7a003ff033001ff4 0x3bd001ff819800ff

def z646 : W := mkw 0x8ba4d1d013e2d241 0x9c5d268e809f1692 0x0380c1f003e0e006 0x401c060f801f0700

def z647 : W := mkw 0x0087422484504028 0x00043a1124228201 0x000f000000000000 0x0000780000000000

def z648 : W := mkw 0x1548244000000000 0x70aa412200000000 0x0000000000000000 0x0000000000000000

def z649 : W := mkw 0x745b3f6fac1d0da2 0x63a2d9fb7d60e86d 0xfc7f3ffffc1f1ff9 0xbfe3f9ffffe0f8ff

def z650 : W := mkw 0x5f123f6d80000000 0x62f891fb6c000000 0x5f803fffc0000000 0x0afc01fffe000000

def z651 : W := mkw 0x5ffcfd4900000000 0x72ffe7ea48000000 0x9ffff80000000000 0x0cffffc000000000

def z652 : W := mkw 0x35cf6664ac1404a2 0x71ae7b332560a025 0x058f06700c0000e8 0x102c783380600007

def z653 : W := mkw 0x2000000028050582 0x010000000140282c 0x0000000030070710 0x8000000001803838

def z654 : W := mkw 0x0a00110000000000 0x0050008800000000 0x5a00398000000000 0x0ad001cc00000000

def z655 : W := mkw 0x358766f6edf87ce9 0x09ac3b37b76fc3e7 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z656 : W := mkw 0xdf78bd493a868000 0xfefbc5ea49d43400 0x1870380030070010 0x80c381c001803800

def z657 : W := mkw 0x00874226c4586828 0x00043a113622c341 0xa78fc00fcff8e00f 0x4d3c7e007e7fc700

def z658 : W := mkw 0x144b02062c1c0820 0x00a258103160e041 0xfc7f060e3c1f18f9 0xbfe3f83071e0f8c7

def z659 : W := mkw 0x5fffff7d84704068 0x72fffffbec238203 0xdfffffffcce000ea 0x1efffffffe670007

def z660 : W := mkw 0x0049000004140000 0x000248000020a000 0x807f0000001f0001 0x8403f8000000f800

def z661 : W := mkw 0x9fefc2063edec820 0x9cff7e1031f6f641 0xffffc60e3ffff8ff 0xfffffe3071ffffc7

def z662 : W := mkw 0x008440b2c1687848 0x00042205960b43c2 0xe380c1ffc3f8f807 0x6f1c060ffe1fc7c0

def z663 : W := mkw 0x8ba5c00016d2c000 0x9c5d2e0000b69600 0xa78fc0000ff8e00f 0x4d3c7e00007fc700

def z664 : W := mkw 0x5ffefffd81201040 0x72fff7ffec090082 0xffffffffcfe018ee 0x3ffffffffe7f00c7

def z665 : W := mkw 0xca7b9b8f571fbb26 0x2653dcdc7ab8fdd9 0xfa7ff98ff31fff15 0xefd3ffcc7f98fff8

def z666 : W := mkw 0x3f583dd83ba517c3 0x29fac1eec1dd28be 0x7ff03ff03fe71ffe 0xbbff81ff81ff38ff

def z667 : W := mkw 0x0085400004504000 0x00042a0000228200 0x800fc0000018e001 0x44007e000000c700

def z668 : W := mkw 0x3f8677f4bba016c1 0x09fc33bfa5dd00b6 0xff8fffffffe01ffe 0x3ffc7fffffff00ff

def z669 : W := mkw 0xca209183530bbb04 0x0651048c1a985dd8 0x2200c181f31fff15 0xe110060c0f98fff8

def z670 : W := mkw 0x35876674acf044e9 0x09ac3b33a5678227 0x058f06700ce000ea 0x102c783380670007

def z671 : W := mkw 0x3f4935d03fb416c1 0x09fa49ae81fda0b6 0xffff3ff03fff1fff 0xbffff9ff81fff8ff

def z672 : W := mkw 0x60123f8f41093fa6 0x230091fc7a0849fd 0x40003f8fc0001fe0 0x320001fc7e0000ff

def z673 : W := mkw 0x340124022c1d0da2 0x01a009201160e86d 0x7c003e003c1f1ff9 0xbbe001f001e0f8ff

def z674 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8700000301f0011 0x8dc380000180f800

def z675 : W := mkw 0x4a30998b41083800 0x025184cc5a0841c0 0xfa70f98fc318f805 0x6fd387cc7e18c7c0

def z676 : W := mkw 0x0010080a00090900 0x0000804050004848 0x8070000e001f0001 0x840380007000f800

def z677 : W := mkw 0xca3099895303b304 0x065184cc4a981d98 0x1a70f981f307e714 0xc0d387cc0f983f38

def z678 : W := mkw 0x0000000000000000 0x0000000000000000 0x278000000fe0000e 0x093c0000007f0000

def z679 : W := mkw 0x1fedc0002c140000 0x10ff6e000160a000 0xbfffc0003c1f0019 0x8dfffe0001e0f800

def z680 : W := mkw 0x0010080800010100 0x0000804040000808 0x1870380030070710 0x80c381c001803838

def z681 : W := mkw 0xca30998913039304 0x065184cc48981c98 0x7a70398033071f14 0xabd381cc019838f8

def z682 : W := mkw 0x1fce776480000000 0x70fe73bb24000000 0x5f8f3ff000000000 0x0afc79ff80000000

def z683 : W := mkw 0xc0fdc80b445fe904 0x9607ee405a22ff48 0x807fc00fc01fe001 0xc403fe007e00ff00

def z684 : W := mkw 0x0a00110012000200 0x0050008800900010 0x1800380030000710 0x00c001c001800038

def z685 : W := mkw 0x000302b6c5383868 0x00001815b629c1c3 0xe40f07ffcc1818e9 0x3f20783ffe60c0c7

def z686 : W := mkw 0x35cd64502cf444c1 0x99ae6b228167a226 0x058f06700ce000ea 0x102c783380670007

def z687 : W := mkw 0xca2091815302b204 0x0651048c0a981590 0xba70c181f31fe015 0xcdd3860c0f98ff00

def z688 : W := mkw 0x344b26042c1404a2 0x21a259302160a025 0xbc7f06003c1f00f9 0x9de3f83001e0f807

def z689 : W := mkw 0x9fffca0e3edfc922 0xbcfffe5071f6fe49 0xbfffc00e3fffe01f 0xcdfffe0071ffff00

def z690 : W := mkw 0x3f0237f6fba83ee9 0x09f811bfb7dd41f7 0x7f803fffffe01ffe 0x3bfc01ffffff00ff

def z691 : W := mkw 0x5e7abf0d00000000 0x22f3d5f868000000 0xde7fff8fc0000000 0x0ef3fffc7e000000

def z692 : W := mkw 0x5fa4f56180000000 0x52fd27ab0c000000 0x5f80fff1c0000000 0x0afc07ff8e000000

def z693 : W := mkw 0x7fffff6dac1404a2 0x73fffffb6d60a025 0xdfffffffcc0000e8 0x1efffffffe600007

def z694 : W := mkw 0xdffeffedd302b204 0x76fff7ff6e981590 0xdfffffffc300e004 0x4efffffffe180700

def z695 : W := mkw 0x008742a6c5587828 0x00043a15362ac3c1 0xe20fc18fc318f805 0x6f107e0c7e18c7c0

def z696 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x1b8039f033e00716 0x00dc01cf819f0038

def z697 : W := mkw 0xa00100023edfcda2 0x8d00080011f6fe6d 0x200000003fffffff 0xf100000001ffffff

def z698 : W := mkw 0x5ffeffed93001200 0x72fff7ff6c980090 0xfffffffff3001f14 0x2fffffffff9800f8

def z699 : W := mkw 0x208777f6c5787ee9 0x01043bbfb62bc3f7 0xe78fffffcff8ffef 0x7f3c7ffffe7fc7ff

def z700 : W := mkw 0x8aa7c2b6d77af868 0x04553e15b6bbd7c3 0xffffc7fffffff8ff 0xfffffe3fffffffc7

def z701 : W := mkw 0x3f0024503aa004c1 0x09f8012281d50026 0x3f8006703fe000fe 0x19fc003381ff0007

def z702 : W := mkw 0xde7abf8f530bbb04 0x26f3d5fc7a985dd8 0xfe7fff8ff31fff15 0xeff3fffc7f98fff8

def z703 : W := mkw 0x9fecc00012028000 0x14ff660000901400 0xbfffc000331fe015 0xcdfffe000198ff00

def z704 : W := mkw 0x1500000028800000 0x08a8000001440000 0x058000000ce0000a 0x002c000000670000

def z705 : W := mkw 0x008742b485705068 0x00043a15a42b8283 0x678f07f00fe018ee 0x3b3c783f807f00c7

def z706 : W := mkw 0x7f78bd493a800681 0x7bfbc5ea49d40034 0x1870380030000710 0x00c381c001800038

def z707 : W := mkw 0x3f0035503aa006c1 0x09f801aa81d50036 0x7d803e703ce01ffa 0x3bec01f381e700ff

def z708 : W := mkw 0x0000119001201240 0x0000008c80090092 0x67803ff00fe01fee 0x3b3c01ff807f00ff

def z709 : W := mkw 0x3f0024903ba014c0 0x09f8012481dd00a6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z710 : W := mkw 0x4010198b41093b04 0x020080cc5a0849d8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z711 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x3dff00003fffe01f 0xc1eff80001ffff00

def z712 : W := mkw 0x350035d029a016c1 0x09a801ae814d00b6 0x67803ff00fe01fee 0x3b3c01ff807f00ff

def z713 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x87ffc0000fffe00f 0xc43ffe00007fff00

def z714 : W := mkw 0xc0133f6dbed6c000 0xee0099fb6df6b600 0x60003fffffffe01f 0xc30001ffffffff00

def z715 : W := mkw 0xca30990912038304 0x065184c848901c18 0xfa70f98ff31fe715 0xcfd387cc7f98ff38

def z716 : W := mkw 0x5ffeff6d92800000 0x7afff7fb6c940000 0xdfffffffc3e00006 0x0efffffffe1f0000

def z717 : W := mkw 0x34592c0a2c1d0d80 0x01a2c9605160e86c 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z718 : W := mkw 0x1f0100927ff87868 0x08f8080493ffc3c3 0x3f8000003ff8f8ff 0x79fc000001ffc7c7

def z719 : W := mkw 0xabb6ee0e12cbcda2 0xbd5db77070965e6d 0x4380fe0e03e0ffe6 0x721c07f0701f07ff

def z720 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xfe7ffe0e3f1ffffd 0xfff3fff071f8ffff

def z721 : W := mkw 0xc030888b530bbb04 0x060184445a985dd8 0xf870f80ff31fff15 0xefc387c07f98fff8

def z722 : W := mkw 0x40965b2d80000000 0x0204b2d96c000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z723 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xfff0fffff31fff15 0xefff87ffff98fff8

def z724 : W := mkw 0x6ba5d163ac1d0da2 0x535d2e8b1d60e86d 0x2380c1f1fc1f1ff9 0xb11c060f8fe0f8ff

def z725 : W := mkw 0xa0edf5d00576d6c1 0x95076fae802bb6b6 0xc07ffff0001fffe1 0xf603ffff8000ffff

def z726 : W := mkw 0xfffeff6dba878582 0xfffff7fb6dd43c2c 0xdffffffff0070710 0x8effffffff803838

def z727 : W := mkw 0x80a5c0000452c000 0x04052e0000229600 0xa7ffc0000fffe00f 0xcd3ffe00007fff00

def z728 : W := mkw 0x60123fffc1293dea 0x630091fffe0949ef 0x40003fffc0001fe0 0x320001fffe0000ff

def z729 : W := mkw 0xa00100927fbfbfe7 0x0d00080493fdfdff 0x200000003fffffff 0xf100000001ffffff

def z730 : W := mkw 0xdffeff6dbac6c000 0xfefff7fb6dd63600 0xdffffffff3e7e016 0xceffffffff9f3f00

def z731 : W := mkw 0x2001009245787ee9 0x01000804922bc3f7 0x200000000ff8ffef 0x71000000007fc7ff

def z732 : W := mkw 0x8a30888a530bb900 0x0451844452985dc8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z733 : W := mkw 0x5f967f6d80000000 0x62fcb3fb6c000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z734 : W := mkw 0xcba4d1f1d3a2b245 0x5e5d268f8e9d1592 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z735 : W := mkw 0x40120abfc129396c 0x02009055fe0949cb 0x400007ffc00018e0 0x3200003ffe0000c7

def z736 : W := mkw 0x2b0035d013a016c1 0x095801ae809d00b6 0x67803ff00fe01fee 0x3b3c01ff807f00ff

def z737 : W := mkw 0x355b2e4e2c9d0da3 0x29aad9727164e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z738 : W := mkw 0xdfedf561bed6c000 0xdeff6fab0df6b600 0xfffffff1ffffe01f 0xcfffffff8fffff00

def z739 : W := mkw 0xfffeff6dba078786 0x77fff7fb6dd03c3c 0xdffffffff0070710 0x8effffffff803838

def z740 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x278000000ff8f8ef 0x793c0000007fc7c7

def z741 : W := mkw 0x3e0035903b2016c0 0x01f001ac81d900b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z742 : W := mkw 0x3f4835d03ba416c3 0x29fa41ae81dd20b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z743 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0xfff03ff03fff1fff 0xbfff81ff81fff8ff

def z744 : W := mkw 0x5f79bddb45787868 0x72fbcdeeda2bc3c3 0x387038000ff8f8ef 0x71c381c0007fc7c7

def z745 : W := mkw 0x0003029645383860 0x00001814b229c1c3 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z746 : W := mkw 0x34dc6cb8e96575ca 0x21a6e365c74b2bae 0x1bf0f9f1f3e7e716 0xc0df87cf8f9f3f38

def z747 : W := mkw 0xca30999b532bbb44 0x065184ccda995dda 0xfa70f98fffffffff 0xffd387cc7fffffff

def z748 : W := mkw 0x55dd598b6ddd7b04 0x9aaeeacc5b6eebd8 0x458f398fcce01f0a 0x222c79cc7e6700f8

def z749 : W := mkw 0xdffeff6dbac2c000 0xfefff7fb6dd61600 0xffffffffffe0e01e 0x4fffffffffff0700

def z750 : W := mkw 0x8001009257faf868 0x8c00080492bfd7c3 0x200000000ff8f8ef 0x71000000007fc7c7

def z751 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x000000000ce018ea 0x30000000006700c7

def z752 : W := mkw 0xdffeff6d92038304 0x76fff7fb6c901c18 0xfffffffff31fe715 0xcfffffffff98ff38

def z753 : W := mkw 0x00120abec1293968 0x00009055f60949cb 0x40003fffc0001fe0 0x320001fffe0000ff

def z754 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0x9bffc00033ffe017 0xc4dffe00019fff00

def z755 : W := mkw 0xa00100927ffefee9 0x8d00080493fff7f7 0x200000003fffffff 0xf100000001ffffff

def z756 : W := mkw 0x00eec22480000000 0x1007761124000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z757 : W := mkw 0x350035d03ba016c1 0x09a801ae81dd00b6 0x65803ff03fe01ffe 0x332c01ff81ff00ff

def z758 : W := mkw 0x34592c0a2c1d0da2 0x21a2c9605160e86d 0xbc7f38003c1f1ff9 0xbde3f9c001e0f8ff

def z759 : W := mkw 0x94cd40003ed6c000 0x8ca66a0001f6b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z760 : W := mkw 0x5ffedb2d80000000 0x12fff6d96c000000 0xdfffffffc0000000 0x0efffffffe000000

def z761 : W := mkw 0xbf68b5d03ba696c1 0x9dfb45ae81dd34b6 0xfff0fff03fffffff 0xffff87ff81ffffff

def z762 : W := mkw 0x9fecc0003a828000 0x1cff660001d41400 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z763 : W := mkw 0x0087423484704068 0x00043a11a4238203 0xe78fc7ffcff8e0ef 0x5f3c7e3ffe7fc707

def z764 : W := mkw 0xa00100927fffffc5 0x8d00080493fffffe 0x200000003fffffff 0xf100000001ffffff

def z765 : W := mkw 0x8ba5c09257faf868 0x9c5d2e0492bfd7c3 0x2380c0000ff8f8ef 0x711c0600007fc7c7

def z766 : W := mkw 0x9f6a82b6fbaeb868 0x9cfb5415b7dd75c3 0x587007fff00718f0 0xb2c3803fff8038c7

def z767 : W := mkw 0x3500245028a004c1 0x09a8012281450026 0x45803e700ce01fea 0x322c01f3806700ff

def z768 : W := mkw 0x4aa6d32580000000 0x025536992c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z769 : W := mkw 0x80ffca2ec45fe92a 0xb407fe517622ff49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z770 : W := mkw 0xff78bd493a878785 0x9ffbc5ea49d43c3c 0x1870380030070710 0x80c381c001803838

def z771 : W := mkw 0xcba4d1b1d3e2f24c 0x9e5d268d8e9f1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z772 : W := mkw 0x008742b6c5797b6c 0x00043a15b62bcbdb 0xe78fc7ffcff8ffef 0x7f3c7e3ffe7fc7ff

def z773 : W := mkw 0x60fecabdbba016c1 0x7b07f655eddd00b6 0xa07fc00fffe01ffe 0x3503fe007fff00ff

def z774 : W := mkw 0x3f877766fed86ea9 0x09fc3bbb37f6c375 0x980ff80ff018e711 0x44c07fc07f80c738

def z775 : W := mkw 0xcab7db3d9673c36c 0x0655bed9ecb39e1b 0x1dff3e703ce707fa 0x90eff9f381e7383f

def z776 : W := mkw 0x0086422480000000 0x0004321124000000 0xc00fc7ffc0000000 0x06007e3ffe000000

def z777 : W := mkw 0x345b2e2eac1d0da2 0x21a2d9717560e86d 0xfc7f3ffffc1f1ff9 0xbfe3f9ffffe0f8ff

def z778 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x478fffffc0000000 0x023c7ffffe000000

def z779 : W := mkw 0x205b2e0e041d0da2 0x2102d9707020e86d 0xf87f3e0e301f1ff1 0xbfc3f9f07180f8ff

def z780 : W := mkw 0x355b2e0e2c9d0da2 0x29aad9707164e86d 0xfdff3e0e3cff1ffb 0xbfeff9f071e7f8ff

def z781 : W := mkw 0x00ce422480000000 0x7006721124000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z782 : W := mkw 0x8aedc0003ed6c000 0x9c576e0001f6b600 0xba7fc0003fffe01f 0xcdd3fe0001ffff00

def z783 : W := mkw 0x1ffeee2c80000000 0x30fff77164000000 0xdfffffffc0000000 0x0efffffffe000000

def z784 : W := mkw 0x005b0a0e041d0922 0x2002d8507020e849 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z785 : W := mkw 0xbfedf5403ed6c480 0x9dff6faa01f6b624 0xfffffff03fffffff 0xffffffff81ffffff

def z786 : W := mkw 0x345a2e0e00090da2 0x21a2d1707000486d 0xfc7f3e0e301f1ff1 0xbfe3f9f07180f8ff

def z787 : W := mkw 0x9f6980003e968000 0x0cfb4c0001f4b400 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z788 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xb87f380e3c1f1ff9 0xb5c3f9c071e0f8ff

def z789 : W := mkw 0xf530ac5b68abadc5 0x0fa98562db455d6e 0x85f0c67fccffe0eb 0xd42f8633fe67ff07

def z790 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xb870f80ff31fff15 0xe5c387c07f98fff8

def z791 : W := mkw 0x8ba6c22492c2c000 0x9c5d361124961600 0xc78fc7ffc3e0e006 0x4e3c7e3ffe1f0700

def z792 : W := mkw 0x340124926d787ce8 0x01a00924936bc3e7 0x7c003e003ff8ffff 0x7be001f001ffc7ff

def z793 : W := mkw 0xca30990b400ba904 0x065184c85a005d48 0xfa70f98ff01fff11 0xefd387cc7f80fff8

def z794 : W := mkw 0x008642b6c1283840 0x00043215b60941c2 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z795 : W := mkw 0x00cd400004544000 0x00066a000022a200 0xa7ffc0000fffe00f 0xcd3ffe00007fff00

def z796 : W := mkw 0xff20b5d13ba296c5 0x0ff905ae89dd14b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z797 : W := mkw 0x40feff6d80000000 0x7207f7fb6c000000 0xc7ffffffc0000000 0x0e3ffffffe000000

def z798 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x87ffc7ffc0000000 0x043ffe3ffe000000

def z799 : W := mkw 0xa00100927ffbffed 0x0d00080493ffdfff 0x200000003fffffff 0xf100000001ffffff

def z800 : W := mkw 0x144900002c544000 0x00a248000162a200 0xbc7f00003fffe01f 0xcde3f80001ffff00

def z801 : W := mkw 0x355b2e4e2c1d0da2 0x71aad9727160e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z802 : W := mkw 0x7ffeff6dba800681 0x7bfff7fb6dd40034 0xffffffffffe0071e 0x0fffffffffff0038

def z803 : W := mkw 0x0086422480000000 0x0004321124000000 0x838fc1ffc0000000 0x041c7e0ffe000000

def z804 : W := mkw 0x9f4900003ed6c000 0x8cfa480001f6b600 0xbfff00003fffe01f 0xcdfff80001ffff00

def z805 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x47803ff00fe01fee 0x323c01ff807f00ff

def z806 : W := mkw 0x7ffeff6dba800480 0x7bfff7fb6dd40024 0xffffffffffe01ffe 0x3fffffffffff00ff

def z807 : W := mkw 0xdffeff6dba828000 0x7efff7fb6dd41400 0xffffffffffffe01f 0xcfffffffffffff00

def z808 : W := mkw 0x345b2e0c2c1505a2 0x21a2d9706160a82d 0x7c7f3e003c071ff8 0xbbe3f9f001e038ff

def z809 : W := mkw 0x1f86422480000000 0x00fc321124000000 0xdf8fc7ffc0000000 0x0efc7e3ffe000000

def z810 : W := mkw 0x200100927ffd7feb 0x0900080493ffebff 0x200000003fffffff 0xf100000001ffffff

def z811 : W := mkw 0x405a3f6d80000000 0x6202d1fb6c000000 0xc07f3fffc0000000 0x0603f9fffe000000

def z812 : W := mkw 0x3f0135d27ff87ee9 0x09f809ae93ffc3f7 0x380038003ff8ffff 0x71c001c001ffc7ff

def z813 : W := mkw 0x9fedc0000456c000 0x94ff6e000022b600 0xbfffc0000fffe00f 0xcdfffe00007fff00

def z814 : W := mkw 0x344924022c1d0da2 0x01a249201160e86d 0xfc7f3e003c1f1ff9 0xbfe3f9f001e0f8ff

def z815 : W := mkw 0x5ffeff6da8800000 0x7afff7fb6d440000 0xdfffffffcce0000a 0x0efffffffe670000

def z816 : W := mkw 0x95ce66e6d30bbb04 0x74ae733736985dd8 0x258f0670331fff15 0xe12c78338198fff8

def z817 : W := mkw 0x4bfedb6d80000000 0x725ff6db6c000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z818 : W := mkw 0x8a218092577af868 0x04510c0492bbd7c3 0xba70c0003ffff8ff 0xfdd3860001ffffc7

def z819 : W := mkw 0x8bedc0003ed6c000 0x9c5f6e0001f6b600 0xa3ffc0003fffe01f 0xc51ffe0001ffff00

def z820 : W := mkw 0x40974a2fc459692c 0x0204ba517e22cb49 0x800fc00fc018e001 0x44007e007e00c700

def z821 : W := mkw 0xc030880b400ba904 0x060184405a005d48 0x9870f80ff01fe711 0xc4c387c07f80ff38

def z822 : W := mkw 0x14ce422480000000 0x00a6721124000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z823 : W := mkw 0x40a6c22580000000 0x520536112c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z824 : W := mkw 0xca30999b53abbb45 0x0e5184ccda9d5dda 0xfa70f98ff3ffff17 0xefd387cc7f9ffff8

def z825 : W := mkw 0x8aedc0001656c000 0x94576e0000b2b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z826 : W := mkw 0xca30990b120b8900 0x065184c858905c48 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z827 : W := mkw 0x15de6e6c80000000 0x70aef37364000000 0xdfffffffc0000000 0x0efffffffe000000

def z828 : W := mkw 0x5ffeff6d80404000 0x72fff7fb6c020200 0xdfffffffc3e0e006 0x4efffffffe1f0700

def z829 : W := mkw 0x8ba5c00016d2c000 0x9c5d2e0000b69600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z830 : W := mkw 0x7f0035d17ba036c5 0x0bf801ae8bdd01b6 0x7f803ff1ffe01ffe 0x3bfc01ff8fff00ff

def z831 : W := mkw 0x34132e0e2c190da0 0x01a099707160c86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z832 : W := mkw 0x34592c082c150582 0x21a2c9604160a82c 0xfc7f3e003c1f1ff9 0xbfe3f9f001e0f8ff

def z833 : W := mkw 0x35cf6674ac7444ea 0x71ae7b33a563a227 0x058f06700ce000ea 0x102c783380670007

def z834 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xd870f98ff01fff11 0xe6c387cc7f80fff8

def z835 : W := mkw 0xc0ffca2fc45fe92c 0x9607fe517e22ff49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z836 : W := mkw 0x5fde7f6d80000000 0x72fef3fb6c000000 0x5f8f3fffc0000000 0x0afc79fffe000000

def z837 : W := mkw 0x0a86532480000000 0x0054329924000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z838 : W := mkw 0x5ffeff6dba800000 0x7afff7fb6dd40000 0xdffffffff0000010 0x0effffffff800000

def z839 : W := mkw 0x80010092577afa6c 0x0400080492bbd7d3 0x200000000ff8f8ef 0x71000000007fc7c7

def z840 : W := mkw 0x55feff6d80000000 0x72aff7fb6c000000 0xc5ffffffc0000000 0x062ffffffe000000

def z841 : W := mkw 0x145b0a0e2c1d0920 0x00a2d8507160e849 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z842 : W := mkw 0xdffeff6d8042c000 0xf6fff7fb6c021600 0xdfffffffc000e000 0x4efffffffe000700

def z843 : W := mkw 0xfe6bb7857f16b6a6 0x27f35dbc2bf8b5b5 0x060fc781cf00e0ec 0x50307e3c0e780707

def z844 : W := mkw 0x15ce666480000000 0x70ae733324000000 0x458f07ffc0000000 0x022c783ffe000000

def z845 : W := mkw 0x34de6e2ca8050582 0x21a6f3716540282c 0xdffffffff0070710 0x8effffffff803838

def z846 : W := mkw 0x345b2e0e6c5d6daa 0x21a2d9707362eb6d 0xfc7f3e0e3c1ffff9 0xffe3f9f071e0ffff

def z847 : W := mkw 0x20123ffec1293feb 0x210091fff60949ff 0x40003fffc0001fe0 0x320001fffe0000ff

def z848 : W := mkw 0x35cf6674acf444e9 0x99ae7b33a567a227 0x058f06700ce000ea 0x102c783380670007

def z849 : W := mkw 0xbf20b5d03ba296c1 0x0df905ae81dd14b6 0x7ff03ff03fe71ffe 0xbbff81ff81ff38ff

def z850 : W := mkw 0x200100926d3d3dea 0x010008049369e9ef 0x200000003c1f1ff9 0xb100000001e0f8ff

def z851 : W := mkw 0x000100926d7c7868 0x00000804936be3c3 0x200000003ffff8ff 0xf100000001ffffc7

def z852 : W := mkw 0x8bedc00016d6c000 0x9c5f6e0000b6b600 0xa7ffc0000fffe00f 0xcd3ffe00007fff00

def z853 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xffffffffc318e005 0x4ffffffffe18c700

def z854 : W := mkw 0x94edc0002c56c000 0x94a76e000162b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z855 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xfffff8003fffff1f 0xefffffc001fffff8

def z856 : W := mkw 0x0ba6c22480000000 0x105d361124000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z857 : W := mkw 0xdffeff6dba878304 0xfefff7fb6dd43c18 0xdffffffff0070710 0x8effffffff803838

def z858 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xb87fc0003fffe01f 0xc5c3fe0001ffff00

def z859 : W := mkw 0xca30990b520bab04 0x065184c85a905d58 0xf870f80ff01fff11 0xefc387c07f80fff8

def z860 : W := mkw 0x0b5b1bde17bd1b63 0x285ad8def0bde8db 0x83ff01fe03ff0007 0x841ff80ff01ff800

def z861 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0x9a70f98ff31fe715 0xc4d387cc7f98ff38

def z862 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xffffffffcfe0000e 0x0ffffffffe7f0000

def z863 : W := mkw 0x0010080a40092900 0x0000804052004948 0xf870f80ff01fff11 0xefc387c07f80fff8

def z864 : W := mkw 0x40feca2d80000000 0x7207f6516c000000 0xc07fc7ffc0000000 0x0603fe3ffe000000

def z865 : W := mkw 0xbfedc0003ed6c681 0x9dff6e0001f6b634 0xbfffc0003fffe71f 0xcdfffe0001ffff38

def z866 : W := mkw 0x00120abec129396a 0x20009055f60949cb 0x400007ffc00018e0 0x3200003ffe0000c7

def z867 : W := mkw 0x0b86536480000000 0x005c329b24000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z868 : W := mkw 0x350035d029a016c1 0x09a801ae814d00b6 0x7d803ff03ce01ffa 0x3bec01ff81e700ff

def z869 : W := mkw 0x00010092457d796a 0x00000804922bebcb 0x200000000ffff8ef 0xf1000000007fffc7

def z870 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0xff8ffffffff8ffff 0x7ffc7fffffffc7ff

def z871 : W := mkw 0x3459080a2c1d0da2 0x01a2c8405160e86d 0xfc7f380e3c1f1ff9 0xbfe3f9c071e0f8ff

def z872 : W := mkw 0xdfedd1013ed6c204 0x9eff6e8809f6b610 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z873 : W := mkw 0x345b2e0e6c1d2da2 0x21a2d9707360e96d 0xfc7ffe0ffc1ffff9 0xffe3fff07fe0ffff

def z874 : W := mkw 0x55feee6d80000000 0x72aff7736c000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z875 : W := mkw 0x5ffeff6d80010304 0x72fff7fb6c000818 0xdfffffffc0000700 0x0efffffffe000038

def z876 : W := mkw 0x1486662480000000 0x00a4333124000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z877 : W := mkw 0x3f00355028a004c1 0x09f801aa81450026 0x7f803ff03ce01ffa 0x3bfc01ff81e700ff

def z878 : W := mkw 0x345b2e6eac1d0da2 0x61a2d9737560e86d 0xfc7f3e7e3c1f1ff9 0xbfe3f9f3f1e0f8ff

def z879 : W := mkw 0x000100926dfc7868 0x88000804936fe3c3 0x200000000ff8f8ef 0x71000000007fc7c7

def z880 : W := mkw 0x5fa6f76580000000 0x52fd37bb2c000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z881 : W := mkw 0x8aa5c0003ed6c000 0x8c552e0001f6b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z882 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0x478fc7ffcfe0f8ee 0x723c7e3ffe7f07c7

def z883 : W := mkw 0x80edc00016d6c000 0x9c076e0000b6b600 0x807fc00003ffe007 0xc403fe00001fff00

def z884 : W := mkw 0x15ce422480000000 0x10ae721124000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z885 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xfe70ff8fff1ffffd 0xfff387fc7ff8ffff

def z886 : W := mkw 0xcab6db2d92038304 0x0655b6d96c901c18 0xdffffffff0070710 0x8effffffff803838

def z887 : W := mkw 0xca30990b520bab04 0x065184c85a905d58 0xda70f98ff01fe711 0xced387cc7f80ff38

def z888 : W := mkw 0x35cf6664acd444a2 0xf9ae7b332566a225 0x058f06700ce000ea 0x102c783380670007

def z889 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xffffc18fffffe01f 0xcffffe0c7fffff00

def z890 : W := mkw 0x0085409245787868 0x00042a04922bc3c3 0x2380c0000ff8f8ef 0x711c0600007fc7c7

def z891 : W := mkw 0xbfede4003ed6c480 0x9dff6f2001f6b624 0xbfffc6003fffe0ff 0xddfffe3001ffff07

def z892 : W := mkw 0x4afeff6d80000000 0x7257f7fb6c000000 0xda7fffffc0000000 0x0ed3fffffe000000

def z893 : W := mkw 0x3f0035d0012016c1 0x01f801ae800900b6 0x7f803ff00fe01fee 0x3bfc01ff807f00ff

def z894 : W := mkw 0x0085400004504000 0x00042a0000228200 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z895 : W := mkw 0x5f7abf6d80000000 0x72fbd5fb6c000000 0xdc7f3fffc0000000 0x0ee3f9fffe000000

def z896 : W := mkw 0x344b26062c1c0ca0 0x01a259303160e065 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z897 : W := mkw 0x95edc0002cd6c000 0x9caf6e000166b600 0xa7ffc0000fffe00f 0xcd3ffe00007fff00

def z898 : W := mkw 0x3f4835d03ba416c1 0x99fa41ae81dd20b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z899 : W := mkw 0x745b2e2fac1d0da2 0x63a2d9717d60e86d 0xfc7f3e0ffc1f1ff9 0xbfe3f9f07fe0f8ff

def z900 : W := mkw 0x7ffeff6d80010582 0x73fff7fb6c00082c 0xdfffffffc0000700 0x0efffffffe000038

def z901 : W := mkw 0x7ffeff6dba850783 0x7bfff7fb6dd4283c 0xdffffffff0070710 0x8effffffff803838

def z902 : W := mkw 0x008742b4c5707068 0x00043a15a62b8383 0xc78fc7ffcfe0e0ee 0x5e3c7e3ffe7f0707

def z903 : W := mkw 0x55de7f6d80000000 0x72aef3fb6c000000 0xddff3fffc0000000 0x0eeff9fffe000000

def z904 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0xff80ffffffe01ffe 0x3ffc07ffffff00ff

def z905 : W := mkw 0x8bedc00016d6c000 0x9c5f6e0000b6b600 0xbbffc00033ffe017 0xcddffe00019fff00

def z906 : W := mkw 0x5ffeff6d92000000 0x72fff7fb6c900000 0xfffffffff3000014 0x0fffffffff980000

def z907 : W := mkw 0x80010092457bf96c 0x04000804922bdfcb 0x200000000ffff8ef 0xf1000000007fffc7

def z908 : W := mkw 0x15cd40002cd44000 0x98ae6a000166a200 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z909 : W := mkw 0x8a209182530aba00 0x0451048c129855d0 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z910 : W := mkw 0x205b0a0e2c1d0da2 0x2102d8507160e86d 0xf87f380e3c1f1ff9 0xbfc3f9c071e0f8ff

def z911 : W := mkw 0x80edc0000456c000 0x94076e000022b600 0x83ffc00003ffe007 0xc41ffe00001fff00

def z912 : W := mkw 0x5ffeff6d92000200 0x72fff7fb6c900010 0xdffffffff0000710 0x0effffffff800038

def z913 : W := mkw 0x20132e0e04190da2 0x210099707020c86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z914 : W := mkw 0xdffeff6d92028000 0x76fff7fb6c901400 0xdfffffffc300e004 0x4efffffffe180700

def z915 : W := mkw 0x0186426480000000 0x500c321324000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z916 : W := mkw 0x54feff6d80000000 0x72a7f7fb6c000000 0xdc7fffffc0000000 0x0ee3fffffe000000

def z917 : W := mkw 0x9eedc0003e56c000 0x04f76e0001f2b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z918 : W := mkw 0x80edc0003ed6c000 0x9c076e0001f6b600 0xa7ffc0003fffe01f 0xcd3ffe0001ffff00

def z919 : W := mkw 0x5ffeff6da8840000 0xfafff7fb6d442000 0xdfffffffc0000000 0x0efffffffe000000

def z920 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xfffffffff0001f10 0x2fffffffff8000f8

def z921 : W := mkw 0x9fedd1403ed6c201 0x9cff6e8a01f6b610 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z922 : W := mkw 0x3f4835d03ba016c1 0x79fa41ae81dd00b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z923 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xfffffffff01f0011 0x8fffffffff80f800

def z924 : W := mkw 0x345b2e0c2c140480 0x21a2d9706160a024 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z925 : W := mkw 0x60123fbfc1293fee 0x230091fdfe0949ff 0x40003fffc0001fe0 0x320001fffe0000ff

def z926 : W := mkw 0x7ffeff6dba800681 0x7bfff7fb6dd40034 0xfffffffffc001ff8 0x3fffffffffe000ff

def z927 : W := mkw 0xcb3099cb530bbb04 0x065984ce5a985dd8 0xfbf0f9fff31fff15 0xefdf87cfff98fff8

def z928 : W := mkw 0xbf0035d07ba2b6c5 0x0df801ae83dd15b6 0x7f803ff03fe0fffe 0x7bfc01ff81ff07ff

def z929 : W := mkw 0x40ffca2fc45d692a 0x7207fe517e22eb49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z930 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x000000000018f8e1 0x700000000000c7c7

def z931 : W := mkw 0x0085409245787840 0x00042a04922bc3c2 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z932 : W := mkw 0x9fedc020bed6c000 0x9cff6e0105f6b600 0xbfffc1f1ffffe01f 0xcdfffe0f8fffff00

def z933 : W := mkw 0x40123fffc1293b6c 0x620091fffe0949db 0x40003fffc0001fe0 0x320001fffe0000ff

def z934 : W := mkw 0x1586666480000000 0x00ac333324000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z935 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0xa200c0000ff8f8ef 0x7d100600007fc7c7

def z936 : W := mkw 0x1fedc0002c544000 0x10ff6e000162a200 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z937 : W := mkw 0x345a2e0c28050582 0x21a2d1706140282c 0xfc7f3e0e3c071ff8 0xbfe3f9f071e038ff

def z938 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0x3c7f3e003c1f1ff9 0xb1e3f9f001e0f8ff

def z939 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0xff80fff03ff8ffff 0x7ffc07ff81ffc7ff

def z940 : W := mkw 0x80010092577af868 0x0400080492bbd7c3 0x200000003ffff8ff 0xf100000001ffffc7

def z941 : W := mkw 0x1fcd40003ed44000 0x08fe6a0001f6a200 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z942 : W := mkw 0xdffeff6dba868000 0xfefff7fb6dd43400 0xffffffffffe7001e 0x8fffffffffff3800

def z943 : W := mkw 0xbf0035d03ba696c1 0x8df801ae81dd34b6 0x7f803ff03fe71ffe 0xbbfc01ff81ff38ff

def z944 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xffff3e0e3fff1fff 0xbffff9f071fff8ff

def z945 : W := mkw 0x1f0011903ba01240 0x08f8008c81dd0092 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z946 : W := mkw 0x3f0035d029a016c1 0x09f801ae814d00b6 0x5f803ff00ce01fea 0x3afc01ff806700ff

def z947 : W := mkw 0x35cf6634acf444ea 0xb9ae7b31a567a227 0x058f06700ce000ea 0x102c783380670007

def z948 : W := mkw 0x80edc0000456c000 0x94076e000022b600 0xa07fc0000fffe00f 0xc503fe00007fff00

def z949 : W := mkw 0x00de4a2c80000000 0x2006f25164000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z950 : W := mkw 0x345b2e2eec1d2daa 0x21a2d9717760e96d 0xfc7f3e0ffc1f1ff9 0xbfe3f9f07fe0f8ff

def z951 : W := mkw 0x5ffedb6d80000000 0x72fff6db6c000000 0x9fffc1ffc0000000 0x0cfffe0ffe000000

def z952 : W := mkw 0xcb3099db53abbb45 0x0e5984ceda9d5dda 0xfff0ffffffffffff 0xffff87ffffffffff

def z953 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xd87fffffc0000000 0x06c3fffffe000000

def z954 : W := mkw 0xdffeff6d92828000 0xfefff7fb6c941400 0xdfffffffc0000000 0x0efffffffe000000

def z955 : W := mkw 0xbfede4403ed6c481 0x9dff6f2201f6b624 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z956 : W := mkw 0xcb3099cb530bbb04 0x565984ce5a985dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z957 : W := mkw 0x3f20b5d03ba016c1 0x09f905ae81dd00b6 0xfff0fff03fe01ffe 0x3fff87ff81ff00ff

def z958 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xffffc7f03fffe01f 0xcffffe3f81ffff00

def z959 : W := mkw 0x5ffeff6d92800201 0x7afff7fb6c940010 0xdfffffffc0000000 0x0efffffffe000000

def z960 : W := mkw 0xca31999b577bfb6c 0x06518cccdabbdfdb 0x387038003fffffff 0xf1c381c001ffffff

def z961 : W := mkw 0x8ba4d1f0d3e2f249 0x9c5d268f869f1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z962 : W := mkw 0x9fedd1403ed6c000 0x9cff6e8a01f6b600 0xbfffc1f03fffe01f 0xcdfffe0f81ffff00

def z963 : W := mkw 0x4bfeff6d80000000 0x725ff7fb6c000000 0xc3ffffffc0000000 0x061ffffffe000000

def z964 : W := mkw 0x745b2e0f6c1d2da6 0x23a2d9707b60e96d 0xfc7f3e0ffc1f1ff9 0xbfe3f9f07fe0f8ff

def z965 : W := mkw 0xbfedc0003ed6c4a2 0x9dff6e0001f6b625 0xbfffc0003fffe0ff 0xddfffe0001ffff07

def z966 : W := mkw 0xa00100927ffffdea 0x8d00080493ffffef 0x200000003fffffff 0xf100000001ffffff

def z967 : W := mkw 0x0001009245383868 0x000008049229c1c3 0x200000000c1818e9 0x310000000060c0c7

def z968 : W := mkw 0x1feee66480000000 0x70ff773324000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z969 : W := mkw 0xdfedd1013ed6c000 0x9eff6e8809f6b600 0xbfffc181ffffe01f 0xcdfffe0c0fffff00

def z970 : W := mkw 0x0086776480000000 0x000433bb24000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z971 : W := mkw 0xca30999b532bbb44 0x065184ccda995dda 0xfa70fffff31ffff5 0xffd387ffff98ffff

def z972 : W := mkw 0x2a0011903ba016c1 0x0950008c81dd00b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z973 : W := mkw 0x4bfedb6d80000000 0x725ff6db6c000000 0xdbfff9ffc0000000 0x0edfffcffe000000

def z974 : W := mkw 0x35cf6674acf444c1 0xf9ae7b33a567a226 0x058f06700ce000ea 0x102c783380670007

def z975 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0xffffc7fffffff8ff 0xfffffe3fffffffc7

def z976 : W := mkw 0x0002022480000000 0x0000101124000000 0xc40f07ffc0000000 0x0e20783ffe000000

def z977 : W := mkw 0x5ffeff6d80010100 0x72fff7fb6c000808 0xdffffffff0070710 0x8effffffff803838

def z978 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xfe7fff8ffc1f1ff9 0xbff3fffc7fe0f8ff

def z979 : W := mkw 0x4ab6ff6d80000000 0x6255b7fb6c000000 0xdfffffffc0000000 0x0efffffffe000000

def z980 : W := mkw 0x94edc0003ed6c000 0x9ca76e0001f6b600 0xbc7fc0003fffe01f 0xcde3fe0001ffff00

def z981 : W := mkw 0x7ffeff6d800004a2 0x73fff7fb6c000025 0xdfffffffc00000e0 0x1efffffffe000007

def z982 : W := mkw 0x4a30998b41093900 0x025184cc5a0849c8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z983 : W := mkw 0x5ffeff6d80050102 0x72fff7fb6c002808 0xdfffffffc0070000 0x8efffffffe003800

def z984 : W := mkw 0xbfedf5403ed6c681 0x9dff6faa01f6b634 0xfffffff03fffe71f 0xcfffffff81ffff38

def z985 : W := mkw 0xfffeff6dba838785 0x7ffff7fb6dd41c3c 0xdffffffff0070710 0x8effffffff803838

def z986 : W := mkw 0x008742b6c57d796a 0x00043a15b62bebcb 0xe78fc7ffcffff8ef 0xff3c7e3ffe7fffc7

def z987 : W := mkw 0x3f0035403a800480 0x09f801aa01d40024 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z988 : W := mkw 0x00974a2ec459692a 0x2004ba517622cb49 0x800fc00fc018e001 0x44007e007e00c700

def z989 : W := mkw 0x0087422684584820 0x00043a113422c241 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z990 : W := mkw 0xfffeff6dba868681 0xfffff7fb6dd43434 0xdffffffff0070710 0x8effffffff803838

def z991 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x5d803ff03ce01ffa 0x32ec01ff81e700ff

def z992 : W := mkw 0x9fedc0001652c000 0x14ff6e0000b29600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z993 : W := mkw 0x345b2e0e2c5d4da2 0x21a2d9707162ea6d 0xfc7f3e0e3fffffff 0xffe3f9f071ffffff

def z994 : W := mkw 0x8aa6c22492028000 0x0455361124901400 0xffffc7fff31fe015 0xcffffe3fff98ff00

def z995 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x0000000003f8e007 0x40000000001fc700

def z996 : W := mkw 0xcba4d1d153e2f245 0x9e5d268e8a9f1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z997 : W := mkw 0x40123f6d80000000 0x620091fb6c000000 0xc40f3fffc0000000 0x0e2079fffe000000

def z998 : W := mkw 0xcb3099cb538bbb05 0x0e5984ce5a9c5dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z999 : W := mkw 0x0000009001201040 0x0000000480090082 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1000 : W := mkw 0x0001009245797968 0x00000804922bcbcb 0x200000003fffffff 0xf100000001ffffff

def z1001 : W := mkw 0x000100927ff87868 0x0800080493ffc3c3 0x200000003ff8f8ff 0x7100000001ffc7c7

def z1002 : W := mkw 0xc030888b410bb904 0x060184445a085dc8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z1003 : W := mkw 0xbfede4003ed6c482 0xbdff6f2001f6b624 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z1004 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xffff3ffe3c1f1ff9 0xbffff9fff1e0f8ff

def z1005 : W := mkw 0x7f20b5d13ba016c1 0x0bf905ae89dd00b6 0x7f80fff1ffe01ffe 0x3bfc07ff8fff00ff

def z1006 : W := mkw 0x60123fffc1293fed 0x030091fffe0949ff 0x40003fffc0001fe0 0x320001fffe0000ff

def z1007 : W := mkw 0x1fce776480000000 0x70fe73bb24000000 0xdf8fffffc0000000 0x0efc7ffffe000000

def z1008 : W := mkw 0x00966e2c80000000 0x2004b37164000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z1009 : W := mkw 0xbf20b5d03ba296c1 0x0df905ae81dd14b6 0x7f80fff03fe0fffe 0x7bfc07ff81ff07ff

def z1010 : W := mkw 0x95edc0003ed6c000 0x9caf6e0001f6b600 0xa5ffc0003fffe01f 0xc52ffe0001ffff00

def z1011 : W := mkw 0x3f0035d0292014c0 0x01f801ae814900a6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1012 : W := mkw 0x7f20b5d13ba016c1 0x5bf905ae89dd00b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1013 : W := mkw 0x145a2e2c80000000 0x20a2d17164000000 0xdc7f3fffc0000000 0x0ee3f9fffe000000

def z1014 : W := mkw 0x80010092457ef868 0x84000804922bf7c3 0x200000000ffff8ef 0xf1000000007fffc7

def z1015 : W := mkw 0x0086422480000000 0x0004321124000000 0xe78fc7ffcc0018e8 0x3f3c7e3ffe6000c7

def z1016 : W := mkw 0x5e7abf6d80000000 0x62f3d5fb6c000000 0xde7fffffc0000000 0x0ef3fffffe000000

def z1017 : W := mkw 0x54de7f6d80000000 0x62a6f3fb6c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1018 : W := mkw 0x0001009257787a68 0x0000080492bbc3d3 0x200000003ff8ffff 0x7100000001ffc7ff

def z1019 : W := mkw 0x340024903ba016c1 0x09a0012481dd00b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1020 : W := mkw 0xcba4d1f1d362f24c 0x565d268f8e9b1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z1021 : W := mkw 0x5ffeff6da8000000 0x72fff7fb6d400000 0xfffffffffc000018 0x0fffffffffe00000

def z1022 : W := mkw 0x40de7f6d80000000 0x7206f3fb6c000000 0x400f3fffc0000000 0x020079fffe000000

def z1023 : W := mkw 0x40feca2d80000000 0x7207f6516c000000 0x83ffc1ffc0000000 0x041ffe0ffe000000

def z1024 : W := mkw 0xc0ffca2fc45be92c 0x7607fe517e22df49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z1025 : W := mkw 0x340035d0292016c1 0x01a001ae814900b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1026 : W := mkw 0x0b0011d013a01241 0x0858008e809d0092 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1027 : W := mkw 0x9f6980003ed6c000 0x9cfb4c0001f6b600 0xbc7f00003fffe01f 0xcde3f80001ffff00

def z1028 : W := mkw 0x9fede4403ed6c000 0xfcff6f2201f6b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z1029 : W := mkw 0x0a10198a53093b00 0x005080cc529849d8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z1030 : W := mkw 0x40967f6d80000000 0x6204b3fb6c000000 0xc00fffffc0000000 0x06007ffffe000000

def z1031 : W := mkw 0x344b26042c1404a2 0x21a259302160a025 0xfc7f3e003c1f1ff9 0xbfe3f9f001e0f8ff

def z1032 : W := mkw 0x804900003ed6c000 0x8c02480001f6b600 0xa07f00003fffe01f 0xc503f80001ffff00

def z1033 : W := mkw 0xc0ffca2f845fc922 0xf607fe517c22fe49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z1034 : W := mkw 0x0086422480404000 0x0004321124020200 0xc78fc7ffc3e0e006 0x4e3c7e3ffe1f0700

def z1035 : W := mkw 0x20122e9e41293dea 0x21009174f20949ef 0x40003e0e00001fe0 0x320001f0700000ff

def z1036 : W := mkw 0x2001009245797dea 0x01000804922bcbef 0x200000000ff8ffef 0x71000000007fc7ff

def z1037 : W := mkw 0x7ffeff6da8000480 0x73fff7fb6d400024 0xdffffffff0000710 0x0effffffff800038

def z1038 : W := mkw 0x7ffeff6da8040482 0x73fff7fb6d402024 0xdfffffffc0000000 0x0efffffffe000000

def z1039 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0x5c7f3e0e3c071ff8 0xb2e3f9f071e038ff

def z1040 : W := mkw 0x55de7f6d80000000 0x72aef3fb6c000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z1041 : W := mkw 0xdffeff6d80028000 0x76fff7fb6c001400 0xdfffffffc01fe001 0xcefffffffe00ff00

def z1042 : W := mkw 0xca30998b530bbb04 0x065184cc5a985dd8 0xfff0f98fffffff1f 0xefff87cc7ffffff8

def z1043 : W := mkw 0xcb30998b538bbb04 0x0e5984cc5a9c5dd8 0xfbf0f98ff3ffff17 0xefdf87cc7f9ffff8

def z1044 : W := mkw 0x0086666480000000 0x6004333324000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z1045 : W := mkw 0xca30990b520bab04 0x065184c85a905d58 0xba70f80ff31fe715 0xcdd387c07f98ff38

def z1046 : W := mkw 0x3f867764ba800681 0x09fc33bb25d40034 0xdf8ffffff0000710 0x0efc7fffff800038

def z1047 : W := mkw 0x9fa5c0003ed2c000 0x0cfd2e0001f69600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z1048 : W := mkw 0x00df4a2e845d492a 0x2006fa517422ea49 0x807f000e001f0001 0x8403f8007000f800

def z1049 : W := mkw 0xff78bd493a878582 0xfffbc5ea49d43c2c 0x1870380030070710 0x80c381c001803838

def z1050 : W := mkw 0x40b6ca2d80000000 0x0205b6516c000000 0xc7ffc7ffc0000000 0x0e3ffe3ffe000000

def z1051 : W := mkw 0xcba4d1f1d3e2f24d 0x0e5d268f8e9f1792 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z1052 : W := mkw 0xca30999b532bbb6c 0x065184ccda995ddb 0xfa70f98ff31ffff5 0xffd387cc7f98ffff

def z1053 : W := mkw 0x200100926d787ce8 0x01000804936bc3e7 0x200000003ff8ffff 0x7100000001ffc7ff

def z1054 : W := mkw 0x5feed36580000000 0x52ff769b2c000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z1055 : W := mkw 0x3f4835d03ba016c1 0x09fa41ae81dd00b6 0xffff3ff03fe01ffe 0x3ffff9ff81ff00ff

def z1056 : W := mkw 0x0086422480000000 0x0004321124000000 0x458f07ffc0000000 0x022c783ffe000000

def z1057 : W := mkw 0x34cf6624ac5444aa 0x21a67b312562a225 0x040f06000c0000e8 0x1020783000600007

def z1058 : W := mkw 0x00974a2ec4596928 0x0004ba517622cb49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z1059 : W := mkw 0x200100926d7c7cea 0x01000804936be3e7 0x200000000ff8f8ef 0x71000000007fc7c7

def z1060 : W := mkw 0x0086422480000000 0x0004321124000000 0xe78fc7ffcfe0000e 0x0f3c7e3ffe7f0000

def z1061 : W := mkw 0xa00100927f7fffee 0x0500080493fbffff 0x200000003fffffff 0xf100000001ffffff

def z1062 : W := mkw 0x9fedc060bed6c000 0xdcff6e0305f6b600 0xbfffc0703fffe01f 0xcdfffe0381ffff00

def z1063 : W := mkw 0xdffeff6d92028000 0x76fff7fb6c901400 0xdffffffff0070010 0x8effffffff803800

def z1064 : W := mkw 0x7ffeff6da8050582 0x73fff7fb6d40282c 0xfffffffffc071ff8 0xbfffffffffe038ff

def z1065 : W := mkw 0x7ffeff6da8800481 0x7bfff7fb6d440024 0xdfffffffc0000000 0x0efffffffe000000

def z1066 : W := mkw 0xff20b5d17ba2b6c5 0x0ff905ae8bdd15b6 0xfff0fff1ffffffff 0xffff87ff8fffffff

def z1067 : W := mkw 0xca30998913029200 0x065184cc48981490 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z1068 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x9bfff9ffc0000000 0x04dfffcffe000000

def z1069 : W := mkw 0xdffeff6d92028204 0x76fff7fb6c901410 0xdfffffffc0000000 0x0efffffffe000000

def z1070 : W := mkw 0x200035d03ba016c1 0x090001ae81dd00b6 0x67803ff03fe01ffe 0x3b3c01ff81ff00ff

def z1071 : W := mkw 0xbfedc0003ed6c480 0x9dff6e0001f6b624 0xbfffc0003fffffff 0xfdfffe0001ffffff

def z1072 : W := mkw 0x355b2e4e2c1d0da2 0x21aad9727160e86d 0xfdff3e7e3c1f1ff9 0xbfeff9f3f1e0f8ff

def z1073 : W := mkw 0x5ffcd96980000000 0x52ffe6cb4c000000 0xdffff9ffc0000000 0x0effffcffe000000

def z1074 : W := mkw 0x9fedd1003ed6c000 0x9cff6e8801f6b600 0xfffff9803fffe01f 0xcfffffcc01ffff00

def z1075 : W := mkw 0x9e6980003ed6c000 0x8cf34c0001f6b600 0xbe7fc0003fffe01f 0xcdf3fe0001ffff00

def z1076 : W := mkw 0x4ba6d36580000000 0x525d369b2c000000 0x838fc1ffc0000000 0x041c7e0ffe000000

def z1077 : W := mkw 0x40967f6d80000000 0x6204b3fb6c000000 0x458f3fffc0000000 0x022c79fffe000000

def z1078 : W := mkw 0x008742b6c5797968 0x00043a15b62bcbcb 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z1079 : W := mkw 0xbf0035d03ba296c1 0x0df801ae81dd14b6 0x7f803ff03fffffff 0xfbfc01ff81ffffff

def z1080 : W := mkw 0x5feef76580000000 0x72ff77bb2c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z1081 : W := mkw 0xc0ffca2fc45fe92e 0x2607fe517e22ff49 0x807fc00fc01fe001 0xc403fe007e00ff00

def z1082 : W := mkw 0x5f7abf4d00000000 0x22fbd5fa68000000 0xdfffffffc0000000 0x0efffffffe000000

def z1083 : W := mkw 0xbf20b5d03ba296c1 0x9df905ae81dd14b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1084 : W := mkw 0x3f4835d03ba416c1 0x09fa41ae81dd20b6 0x7ff03ff03fe71ffe 0xbbff81ff81ff38ff

def z1085 : W := mkw 0xdffeff6dba868000 0xfefff7fb6dd43400 0xfffffffff31fe015 0xcfffffffff98ff00

def z1086 : W := mkw 0xff78bd493a878787 0x2ffbc5ea49d43c3c 0x1870380030070710 0x80c381c001803838

def z1087 : W := mkw 0x4bb6db6d80000000 0x525db6db6c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1088 : W := mkw 0x1feef76480000000 0x10ff77bb24000000 0xdfffffffc0000000 0x0efffffffe000000

def z1089 : W := mkw 0x345a2e0e28090d80 0x21a2d1707140486c 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z1090 : W := mkw 0x5ffcfd4900000000 0x12ffe7ea48000000 0xdfffffffc0000000 0x0efffffffe000000

def z1091 : W := mkw 0x3f0035d07ba036c1 0x09f801ae83dd01b6 0x7f80fff1ffe0fffe 0x7bfc07ff8fff07ff

def z1092 : W := mkw 0x5ffeff6da8040000 0x72fff7fb6d402000 0xdffffffff0070010 0x8effffffff803800

def z1093 : W := mkw 0x9fedd1003ed6c200 0x9cff6e8801f6b610 0xbffff8003fffe71f 0xcdffffc001ffff38

def z1094 : W := mkw 0x4afedb2d80000000 0x7257f6d96c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1095 : W := mkw 0x355b2e0e2c9d0da2 0xb9aad9707164e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z1096 : W := mkw 0x7ffeff6da8000480 0x73fff7fb6d400024 0xdfffffffcc0000e8 0x1efffffffe600007

def z1097 : W := mkw 0x5fb6ff6d80000000 0x02fdb7fb6c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1098 : W := mkw 0x20002490012014c0 0x01000124800900a6 0x67803ff00fe01fee 0x3b3c01ff807f00ff

def z1099 : W := mkw 0xbfedf5403ed6c681 0x9dff6faa01f6b634 0xfffffe003fffffff 0xfffffff001ffffff

def z1100 : W := mkw 0x3f68b5d03ba016c1 0x19fb45ae81dd00b6 0x7ff03ff03fe01ffe 0x3bff81ff81ff00ff

def z1101 : W := mkw 0x40fedb6d80000000 0x7207f6db6c000000 0x807fc1ffc0000000 0x0403fe0ffe000000

def z1102 : W := mkw 0x5efeff2d80000000 0x22f7f7f96c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1103 : W := mkw 0x1f864224ba800000 0x08fc321125d40000 0xff8fc7ffffe0001e 0x0ffc7e3fffff0000

def z1104 : W := mkw 0x145b2e0e04190920 0x20a2d9707020c849 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z1105 : W := mkw 0x1f0035d013201240 0x00f801ae80990092 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1106 : W := mkw 0x345a2e0e280d0da2 0x21a2d1707140686d 0xdc7f3e0e30071ff0 0xbee3f9f0718038ff

def z1107 : W := mkw 0xca30999b532bbb44 0x065184ccda995dda 0xfbf0f9fff3ffff17 0xefdf87cfff9ffff8

def z1108 : W := mkw 0x0086422480000000 0x0004321124000000 0xe78fc7ffc318e005 0x4f3c7e3ffe18c700

def z1109 : W := mkw 0x9fedc0003ed6c000 0x9cff6e0001f6b600 0xffffc6003ffff8ff 0xfffffe3001ffffc7

def z1110 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0xffffffffcc0018e8 0x3ffffffffe6000c7

def z1111 : W := mkw 0xdffeff6d92c2c000 0xfefff7fb6c961600 0xfffffffff3ffe017 0xcfffffffff9fff00

def z1112 : W := mkw 0xdfedd1413ed6c000 0xdeff6e8a09f6b600 0xbfffc0003fffe01f 0xcdfffe0001ffff00

def z1113 : W := mkw 0x3f0035d03ba016c1 0x09f801ae81dd00b6 0x3d803e703fe01ffe 0x31ec01f381ff00ff

def z1114 : W := mkw 0x545a3f6d80000000 0x62a2d1fb6c000000 0x440f3fffc0000000 0x022079fffe000000

def z1115 : W := mkw 0x350024d03ba016c1 0x09a8012681dd00b6 0x7d803e703fe01ffe 0x3bec01f381ff00ff

def z1116 : W := mkw 0x5f5a3f6d80000000 0x62fad1fb6c000000 0xdfff3fffc0000000 0x0efff9fffe000000

def z1117 : W := mkw 0x200035d0012016c1 0x010001ae800900b6 0x45803ff00ce01fea 0x322c01ff806700ff

def z1118 : W := mkw 0xbfede4003ed6c480 0x9dff6f2001f6b624 0xbffff8003fffe71f 0xcdffffc001ffff38

def z1119 : W := mkw 0x3f0024503aa004c1 0x09f8012281d50026 0x7f803e703fe01ffe 0x3bfc01f381ff00ff

def z1120 : W := mkw 0x4bb6ff6d80000000 0x725db7fb6c000000 0xc78fffffc0000000 0x0e3c7ffffe000000

def z1121 : W := mkw 0x20130a0e2c1d0da2 0x010098507160e86d 0xfc7f3e0e3c1f1ff9 0xbfe3f9f071e0f8ff

def z1122 : W := mkw 0x5ffeff6d80000000 0x72fff7fb6c000000 0x5dff3fffc0000000 0x02eff9fffe000000

def z1123 : W := mkw 0x0001009257f87a69 0x0800080492bfc3d3 0x200000000ff8f8ef 0x71000000007fc7c7

def z1124 : W := mkw 0x60123fffc1293fc5 0x630091fffe0949fe 0x40003fffc0001fe0 0x320001fffe0000ff

def z1125 : W := mkw 0x9feec224ba868000 0x9cff761125d43400 0xdfffc7fff0070010 0x8efffe3fff803800

def z1126 : W := mkw 0xdfedc021bed6c000 0xdeff6e010df6b600 0xbfffc001ffffe01f 0xcdfffe000fffff00

def z1127 : W := mkw 0x7ffeff6d80000681 0x73fff7fb6c000034 0xdfffffffc0000700 0x0efffffffe000038

def z1128 : W := mkw 0x7ffeff6d80000480 0x73fff7fb6c000024 0xdfffffffc0001fe0 0x3efffffffe0000ff

def z1129 : W := mkw 0x008742b6c5787868 0x00043a15b62bc3c3 0x878fc7ffcff8e0ef 0x543c7e3ffe7fc707

def z1130 : W := mkw 0x4086536580000000 0x4204329b2c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z1131 : W := mkw 0x2a0035d0132016c1 0x015001ae809900b6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1132 : W := mkw 0x008642b4c1607048 0x00043215a60b0382 0xe78fc7ffcfe0f8ee 0x7f3c7e3ffe7f07c7

def z1133 : W := mkw 0x345b2e0e2cdd4da2 0xa9a2d9707166ea6d 0xfc7f3e0e3cff1ffb 0xbfe3f9f071e7f8ff

def z1134 : W := mkw 0x40964a2d80000000 0x6204b2516c000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z1135 : W := mkw 0x00964a2c80000000 0x0004b25164000000 0xdfffffffc0000000 0x0efffffffe000000

def z1136 : W := mkw 0x14ce662480000000 0x20a6733124000000 0xc78fc7ffc0000000 0x0e3c7e3ffe000000

def z1137 : W := mkw 0x34592c9a6d7d7dea 0x21a2c964d36bebef 0x387038003fffffff 0xf1c381c001ffffff

def z1138 : W := mkw 0x1fde7f6c80000000 0x20fef3fb64000000 0xdfffffffc0000000 0x0efffffffe000000

def z1139 : W := mkw 0x9fedc00016d6c000 0x9cff6e0000b6b600 0x9fffc00003ffe007 0xccfffe00001fff00

def z1140 : W := mkw 0x200100926df87ce9 0x09000804936fc3e7 0x200000000ff8f8ef 0x71000000007fc7c7

def z1141 : W := mkw 0x0001009245797b6c 0x00000804922bcbdb 0x200000000ff8ffef 0x71000000007fc7ff

def z1142 : W := mkw 0x9f6980927ffef868 0x9cfb4c0493fff7c3 0x387000003ffff8ff 0xf1c3800001ffffc7

def z1143 : W := mkw 0x34866624a8000480 0x01a4333125400024 0xff8ffffffc001ff8 0x3ffc7fffffe000ff

def z1144 : W := mkw 0x0aa6c22480000000 0x0055361124000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z1145 : W := mkw 0x8010088a530bbb04 0x0400804452985dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z1146 : W := mkw 0xdffeff6d80038104 0x76fff7fb6c001c08 0xdfffffffc0070000 0x8efffffffe003800

def z1147 : W := mkw 0x008742b485705040 0x00043a15a42b8282 0xe78fc7ffcff8f8ef 0x7f3c7e3ffe7fc7c7

def z1148 : W := mkw 0x60123fdf41293fe7 0x230091fefa0949ff 0x40003fffc0001fe0 0x320001fffe0000ff

def z1149 : W := mkw 0x9fede4403ed6c000 0x9cff6f2201f6b600 0xbfffc6703fffe01f 0xcdfffe3381ffff00

def z1150 : W := mkw 0xdffeff6d80068000 0xf6fff7fb6c003400 0xdfffffffc0070000 0x8efffffffe003800

def z1151 : W := mkw 0x800100927ffffb6c 0x8c00080493ffffdb 0x200000003fffffff 0xf100000001ffffff

def z1152 : W := mkw 0x9fede4003ed6c000 0x9cff6f2001f6b600 0xfffffe003fffe01f 0xcffffff001ffff00

def z1153 : W := mkw 0xca30880b520ba904 0x065184405a905d48 0xfa70f80ff31fff15 0xefd387c07f98fff8

def z1154 : W := mkw 0x35cf6674acf444eb 0x29ae7b33a567a227 0x058f06700ce000ea 0x102c783380670007

def z1155 : W := mkw 0x9fedf5403ed6c000 0x9cff6faa01f6b600 0xbffff8003fffe01f 0xcdffffc001ffff00

def z1156 : W := mkw 0x54feee2d80000000 0x72a7f7716c000000 0xdfffffffc0000000 0x0efffffffe000000

def z1157 : W := mkw 0x9fecc00012c2c000 0x9cff660000961600 0xbfffc00033ffe017 0xcdfffe00019fff00

def z1158 : W := mkw 0x350024d029a014c1 0x09a80126814d00a6 0x7f803ff03fe01ffe 0x3bfc01ff81ff00ff

def z1159 : W := mkw 0xff78bd493a838785 0x7ffbc5ea49d41c3c 0x1870380030070710 0x80c381c001803838

def z1160 : W := mkw 0x345b2e0e2c1d0da2 0x21a2d9707160e86d 0xd87f3e0e301f1ff1 0xb6c3f9f07180f8ff

def z1161 : W := mkw 0xcba4d1f193e2d241 0xde5d268f8c9f1692 0x0380c1f1c3e0e006 0x401c060f8e1f0700

def z1162 : W := mkw 0x95cd40003ed6c000 0x9cae6a0001f6b600 0xbdff00003fffe01f 0xcdeff80001ffff00

def z1163 : W := mkw 0xff78bd493a868681 0xfffbc5ea49d43434 0x1870380030070710 0x80c381c001803838

def z1164 : W := mkw 0x0001009245787868 0x00000804922bc3c3 0x640006000ff8f8ef 0x7b200030007fc7c7

def z1165 : W := mkw 0x2b0035d03ba016c1 0x095801ae81dd00b6 0x63803ff03fe01ffe 0x331c01ff81ff00ff

def z1166 : W := mkw 0x5ffeff6d80c04000 0xfafff7fb6c060200 0xdfffffffc0e00002 0x0efffffffe070000

def z1167 : W := mkw 0xcb30998b538bbb04 0x9e5984cc5a9c5dd8 0xfa70f98ff31fff15 0xefd387cc7f98fff8

def z1168 : W := mkw 0x34002410282004c0 0x01a0012081410026 0x7d803e703ce01ffa 0x3bec01f381e700ff

def z1169 : W := mkw 0x5ffeca2d80000000 0x72fff6516c000000 0xdfffc7ffc0000000 0x0efffe3ffe000000

def z1170 : W := mkw 0xc030998b410bbb04 0x060184cc5a085dd8 0xf870f98ff01fff11 0xefc387cc7f80fff8

def z1171 : W := mkw 0xca3099db532bbb45 0x065184ceda995dda 0xfa70f9fff31fff15 0xefd387cfff98fff8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z7,z5,z6,z8])],[(0,[z0,z2,z3,z4,z9,z5,z6]),(0,[z10,z0,z11,z2,z3,z5,z6]),(1,[z12,z2,z3,z4,z5,z8]),(0,[z0,z13,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z14]),(0,[z0,z15,z2,z3,z16,z5,z6]),(0,[z0,z17,z2,z4,z5,z6,z18])],[(0,[z0,z2,z3,z4,z19,z5,z6]),(0,[z0,z2,z3,z4,z5,z20,z6]),(0,[z21,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z22,z5,z6]),(0,[z0,z23,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z24]),(0,[z10,z0,z2,z3,z25,z5,z6]),(0,[z0,z2,z3,z4,z26,z5,z6]),(0,[z0,z27,z2,z3,z4,z5,z6]),(0,[z28,z0,z2,z3,z4,z5,z18]),(0,[z0,z29,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z31,z6,z32])],[(0,[z33,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z34,z4,z5,z6]),(0,[z35,z0,z36,z2,z3,z4,z6]),(0,[z0,z2,z3,z26,z5,z6,z37]),(0,[z0,z2,z38,z3,z4,z5,z6]),(0,[z0,z2,z39,z4,z5,z40,z6]),(0,[z0,z2,z3,z4,z41,z5,z6]),(0,[z0,z42,z2,z3,z4,z5,z6])],[(0,[z0,z2,z43,z3,z4,z44,z6]),(0,[z0,z2,z3,z45,z4,z5,z6]),(0,[z0,z46,z2,z3,z4,z5,z6]),(0,[z0,z2,z47,z3,z4,z5,z6])],[(0,[z48,z0,z2,z3,z4,z5,z8]),(0,[z49,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z50,z2,z51,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z52]),(0,[z53,z0,z36,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z54,z5,z6]),(0,[z0,z2,z4,z31,z5,z55,z6])],[(0,[z0,z2,z43,z3,z4,z5,z6]),(0,[z56,z57,z0,z2,z4,z5,z6]),(0,[z58,z59,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z60,z6]),(1,[z0,z2,z3,z4,z61,z6]),(0,[z0,z3,z4,z62,z5,z63,z6]),(1,[z0,z2,z3,z4,z64,z6]),(0,[z0,z2,z3,z4,z5,z6,z65]),(0,[z66,z0,z2,z3,z4,z5,z6])],[(0,[z67,z0,z2,z4,z5,z68,z6]),(0,[z10,z0,z2,z3,z69,z5,z6]),(0,[z0,z70,z2,z3,z4,z5,z6]),(0,[z0,z71,z2,z3,z4,z5,z6]),(0,[z0,z15,z2,z4,z72,z5,z6]),(0,[z0,z73,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z74,z6]),(0,[z0,z2,z3,z4,z75,z5,z6]),(0,[z0,z76,z2,z3,z4,z5,z6])],[(0,[z0,z77,z2,z3,z4,z5,z6]),(0,[z78,z10,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z79,z5,z6]),(0,[z0,z80,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z8]),(0,[z0,z2,z3,z4,z5,z81,z6]),(0,[z0,z2,z3,z82,z72,z5,z6]),(0,[z28,z0,z2,z3,z4,z5,z83]),(0,[z0,z2,z3,z84,z5,z6,z85])],[(0,[z59,z0,z2,z3,z31,z5,z6]),(0,[z0,z86,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z87,z5,z6]),(0,[z0,z2,z3,z4,z5,z88,z6])],[(1,[z67,z2,z43,z4,z5,z6]),(0,[z10,z0,z2,z43,z3,z5,z6]),(1,[z0,z2,z3,z89,z5,z6]),(0,[z0,z11,z2,z4,z5,z6,z18])],[(0,[z0,z2,z3,z4,z90,z5,z6]),(0,[z0,z2,z3,z91,z4,z5,z6]),(0,[z0,z17,z2,z3,z4,z5,z92])],[(0,[z93,z10,z0,z2,z3,z5,z6]),(0,[z59,z10,z2,z3,z4,z5,z6]),(0,[z0,z11,z2,z3,z4,z5,z6])]],
   [[(0,[z94,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z95]),(0,[z59,z0,z2,z3,z5,z96,z6]),(0,[z35,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z97]),(0,[z0,z98,z2,z3,z4,z5,z6]),(0,[z0,z99,z2,z3,z4,z5,z6]),(0,[z0,z100,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z101,z6]),(0,[z0,z3,z4,z5,z6,z102,z8]),(0,[z0,z2,z103,z3,z4,z5,z6]),(0,[z0,z104,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z105,z4,z5,z6]),(0,[z0,z2,z3,z84,z4,z5,z85])],[(0,[z0,z2,z3,z4,z106,z5,z6]),(0,[z0,z2,z3,z107,z4,z5,z6]),(0,[z12,z2,z3,z4,z5,z6,z8]),(0,[z0,z108,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z109,z6]),(0,[z0,z2,z3,z16,z5,z6,z110])],[(0,[z111,z0,z2,z3,z4,z5,z6]),(0,[z53,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z112,z5,z6]),(0,[z0,z2,z3,z4,z113,z5,z6]),(0,[z57,z0,z114,z2,z4,z5,z6]),(1,[z0,z2,z3,z4,z115,z6]),(0,[z116,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z117,z6])],[(0,[z118,z0,z119,z3,z4,z5,z6]),(0,[z10,z0,z120,z2,z3,z5,z6]),(0,[z0,z121,z2,z3,z4,z122,z6]),(0,[z28,z0,z3,z4,z5,z6,z83]),(0,[z123,z0,z2,z3,z4,z5,z6])],[(0,[z59,z57,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z124,z6]),(0,[z57,z0,z114,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z125])],[(0,[z59,z0,z2,z3,z126,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z127]),(0,[z0,z128,z2,z3,z4,z5,z6]),(0,[z0,z2,z129,z3,z4,z5,z6]),(1,[z0,z11,z2,z4,z130,z6]),(0,[z0,z2,z3,z4,z31,z5,z32])],[(0,[z0,z131,z2,z3,z4,z5,z6]),(0,[z0,z132,z2,z3,z4,z5,z6]),(0,[z0,z133,z2,z69,z4,z5,z6]),(1,[z57,z0,z114,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z134]),(1,[z0,z2,z3,z4,z135,z6]),(0,[z0,z136,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z137,z5,z6])]],
   [[(1,[z78,z119,z3,z4,z5,z6]),(0,[z0,z138,z2,z3,z4,z5,z6]),(0,[z10,z67,z0,z2,z3,z5,z6]),(0,[z139,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z140,z5,z6]),(0,[z0,z141,z2,z3,z4,z5,z6]),(0,[z0,z142,z2,z3,z4,z5,z6]),(0,[z35,z0,z2,z3,z4,z26,z6]),(0,[z0,z143,z2,z4,z5,z6,z8]),(0,[z0,z133,z2,z144,z4,z5,z6]),(0,[z0,z145,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z146,z6]),(0,[z0,z2,z3,z4,z5,z147,z6])],[(0,[z10,z0,z17,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z79,z5,z6]),(0,[z35,z0,z2,z3,z4,z130,z6]),(0,[z0,z2,z3,z4,z5,z148,z6]),(0,[z0,z2,z3,z4,z5,z149,z6]),(0,[z0,z2,z3,z4,z5,z6,z150]),(0,[z0,z2,z3,z4,z5,z151,z6])],[(0,[z0,z152,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z153]),(0,[z0,z2,z154,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z31,z5,z6])],[(0,[z0,z2,z3,z4,z5,z155,z6]),(0,[z10,z0,z156,z2,z3,z5,z6])],[(0,[z53,z0,z2,z3,z4,z130,z6]),(0,[z0,z157,z2,z3,z4,z5,z40]),(0,[z0,z42,z2,z3,z158,z5,z6]),(0,[z0,z2,z3,z4,z159,z5,z6])],[(0,[z0,z2,z3,z160,z4,z5,z6]),(0,[z0,z2,z161,z3,z4,z5,z6]),(0,[z10,z0,z42,z2,z3,z5,z6]),(0,[z162,z59,z0,z2,z3,z5,z6]),(0,[z163,z0,z2,z3,z4,z5,z6])],[(0,[z164,z59,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z25,z5,z6]),(0,[z0,z2,z3,z4,z5,z96,z6]),(0,[z0,z2,z3,z4,z165,z5,z6]),(0,[z0,z2,z3,z4,z166,z5,z6]),(0,[z167,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z168,z4,z5,z6]),(0,[z0,z2,z3,z169,z4,z5,z6]),(0,[z0,z2,z3,z4,z170,z5,z6]),(1,[z0,z2,z4,z5,z55,z6])]],
   [[(0,[z35,z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z171]),(0,[z0,z2,z3,z4,z5,z6,z172]),(0,[z0,z173,z2,z3,z4,z5,z6])],[(0,[z174,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z175]),(0,[z0,z2,z3,z158,z122,z5,z6])],[(0,[z0,z2,z3,z176,z4,z5,z6]),(0,[z0,z2,z177,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z92,z8]),(0,[z0,z2,z3,z4,z5,z6,z178]),(0,[z0,z2,z3,z4,z5,z6,z179])],[(0,[z53,z10,z0,z2,z3,z5,z6]),(0,[z57,z0,z2,z4,z5,z6,z18]),(0,[z0,z180,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z181,z6])],[(0,[z0,z2,z3,z182,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z183]),(0,[z10,z0,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z6,z18]),(0,[z59,z0,z2,z3,z82,z5,z6]),(0,[z0,z2,z3,z4,z184,z5,z6]),(0,[z0,z2,z144,z4,z5,z92,z6]),(0,[z185,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z186,z5,z6]),(0,[z187,z0,z2,z3,z4,z5,z6]),(0,[z10,z0,z100,z2,z3,z5,z6]),(0,[z57,z0,z2,z3,z4,z5,z6]),(0,[z0,z188,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z189,z4,z5,z6]),(0,[z0,z2,z3,z190,z4,z5,z6])],[],[(0,[z0,z191,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z90,z5,z6]),(0,[z0,z2,z3,z4,z192,z5,z6])]],
   [[(0,[z118,z0,z2,z3,z4,z5,z6]),(0,[z0,z193,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z84,z4,z5,z6])],[(0,[z10,z0,z2,z144,z3,z5,z6]),(0,[z0,z2,z3,z194,z4,z5,z6]),(0,[z0,z195,z2,z3,z4,z5,z6])],[(0,[z10,z0,z121,z2,z3,z5,z6]),(0,[z196,z0,z2,z3,z4,z5,z6]),(0,[z0,z197,z2,z3,z4,z5,z6]),(0,[z198,z0,z2,z3,z4,z5,z6]),(0,[z0,z17,z2,z3,z4,z5,z18]),(0,[z0,z2,z199,z3,z4,z5,z6]),(0,[z0,z200,z2,z3,z4,z5,z6]),(1,[z0,z42,z2,z3,z201,z5]),(0,[z0,z2,z3,z4,z5,z6,z202])],[(0,[z118,z0,z3,z4,z5,z40,z6]),(0,[z0,z50,z2,z3,z4,z5,z6]),(1,[z59,z10,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z6,z83]),(0,[z59,z0,z2,z3,z201,z5,z6]),(0,[z203,z0,z2,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z25,z5,z6]),(0,[z205,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z206,z3,z4,z5,z6])],[(0,[z59,z0,z2,z3,z5,z207,z6]),(0,[z0,z2,z3,z4,z5,z208,z6]),(0,[z0,z114,z121,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z25,z5,z6]),(0,[z0,z2,z209,z3,z4,z5,z6]),(0,[z0,z2,z3,z210,z4,z5,z6])],[(0,[z119,z2,z51,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z16,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z211]),(0,[z0,z42,z2,z3,z201,z5,z6])],[(0,[z59,z0,z120,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z212,z5,z6])],[(0,[z0,z119,z2,z3,z213,z5,z6]),(0,[z0,z132,z2,z3,z182,z5,z6]),(0,[z214,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z215]),(0,[z57,z0,z133,z3,z4,z5,z6]),(0,[z28,z0,z2,z3,z4,z5,z40])]],
   [[(0,[z0,z2,z3,z4,z216,z5,z6]),(0,[z0,z2,z3,z4,z217,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z218])],[(0,[z219,z0,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z5,z6,z110]),(0,[z0,z2,z3,z4,z220,z5,z6]),(0,[z221,z0,z2,z3,z4,z5,z6]),(0,[z0,z222,z2,z3,z4,z5,z6]),(0,[z0,z223,z2,z3,z4,z5,z6])],[(0,[z0,z152,z2,z3,z182,z5,z6]),(0,[z59,z67,z0,z2,z3,z5,z6]),(0,[z10,z0,z2,z3,z5,z63,z6]),(0,[z0,z2,z3,z4,z5,z224,z6])],[(0,[z56,z0,z2,z4,z5,z68,z6]),(0,[z0,z2,z3,z225,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z226]),(0,[z227,z0,z2,z3,z4,z5,z6]),(0,[z0,z228,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z229,z5,z6]),(0,[z0,z2,z39,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z230])],[(0,[z231,z0,z2,z3,z4,z5,z6]),(1,[z0,z232,z2,z3,z5,z6]),(0,[z0,z2,z233,z3,z4,z5,z6]),(0,[z59,z0,z156,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z234,z5,z6]),(0,[z0,z2,z3,z4,z135,z5,z6]),(0,[z0,z2,z4,z130,z5,z68,z6])],[(1,[z235,z0,z3,z4,z5,z6]),(0,[z0,z114,z2,z3,z4,z5,z236]),(0,[z0,z36,z2,z3,z4,z5,z6]),(0,[z0,z2,z144,z3,z4,z5,z6])],[(0,[z0,z237,z2,z3,z4,z5,z6]),(1,[z28,z0,z3,z4,z5,z83]),(0,[z0,z15,z2,z3,z4,z5,z6]),(0,[z238,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z118,z10,z0,z2,z3,z5,z6]),(0,[z0,z121,z2,z3,z4,z62,z6]),(0,[z239,z0,z2,z3,z4,z5,z6])],[(0,[z59,z0,z2,z3,z26,z5,z6]),(0,[z35,z0,z2,z3,z140,z4,z6]),(0,[z0,z2,z3,z240,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z241])],[(0,[z0,z2,z3,z4,z242,z5,z6])],[(0,[z0,z2,z3,z4,z243,z5,z6]),(1,[z0,z2,z3,z5,z6,z178]),(0,[z0,z244,z2,z16,z4,z5,z6]),(0,[z245,z0,z2,z3,z4,z5,z6])],[(0,[z246,z0,z2,z3,z4,z5,z6]),(0,[z53,z0,z2,z3,z140,z4,z6])],[(0,[z0,z247,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z248,z5,z6]),(0,[z0,z2,z3,z249,z4,z5,z6]),(0,[z0,z2,z3,z250,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z251])],[(0,[z0,z2,z3,z252,z4,z5,z6]),(0,[z10,z0,z2,z3,z5,z253,z6]),(1,[z0,z143,z2,z4,z5,z6]),(1,[z0,z133,z69,z4,z5,z6]),(0,[z0,z254,z2,z3,z4,z5,z6]),(0,[z0,z42,z2,z3,z84,z5,z6])],[(0,[z0,z255,z2,z51,z3,z4,z6]),(1,[z56,z2,z182,z4,z5,z6]),(0,[z214,z10,z0,z2,z3,z5,z6]),(0,[z59,z0,z100,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z61,z6]),(0,[z0,z2,z3,z256,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z257,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z258])],[(1,[z0,z2,z4,z5,z259,z6]),(0,[z0,z2,z3,z82,z4,z115,z6]),(0,[z0,z2,z144,z3,z4,z5,z92])],[(0,[z0,z2,z260,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z261,z5,z6]),(0,[z0,z2,z262,z3,z4,z5,z6]),(0,[z0,z2,z3,z263,z4,z5,z6]),(0,[z0,z264,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z265,z4,z5,z6])],[(0,[z0,z266,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z267,z4,z5,z6]),(1,[z0,z2,z3,z4,z242,z6]),(0,[z0,z120,z2,z3,z158,z5,z6]),(0,[z0,z121,z2,z3,z4,z63,z6]),(0,[z268,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z269,z6]),(1,[z0,z2,z3,z5,z6,z202])],[(0,[z0,z2,z3,z4,z270,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z271]),(0,[z0,z2,z3,z4,z5,z272,z6]),(0,[z59,z0,z121,z2,z3,z5,z6]),(0,[z0,z273,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z274])],[(0,[z0,z2,z3,z4,z5,z275,z6])],[],[(0,[z0,z119,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z31,z32])]],
   [[(0,[z2,z3,z4,z26,z5,z96,z6]),(0,[z0,z276,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z277,z6]),(0,[z0,z278,z2,z3,z4,z5,z6])],[(0,[z279,z0,z2,z3,z4,z5,z6]),(0,[z56,z0,z2,z3,z4,z5,z24]),(0,[z0,z2,z3,z4,z5,z24,z6]),(0,[z0,z280,z2,z3,z4,z5,z6]),(0,[z0,z133,z3,z69,z4,z5,z6]),(0,[z0,z2,z281,z3,z4,z5,z6])],[(0,[z118,z28,z0,z3,z4,z5,z6]),(1,[z0,z266,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z282,z6]),(0,[z10,z0,z2,z3,z5,z283,z6]),(1,[z59,z2,z3,z126,z5,z6]),(0,[z0,z156,z2,z3,z4,z31,z6])],[(0,[z0,z119,z2,z3,z267,z5,z6]),(0,[z0,z2,z3,z4,z5,z284,z6]),(0,[z59,z0,z2,z285,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z6,z110]),(0,[z0,z2,z3,z4,z5,z6,z286]),(0,[z0,z287,z2,z3,z4,z5,z6]),(0,[z288,z0,z2,z3,z4,z5,z6]),(0,[z0,z289,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z290]),(0,[z0,z2,z3,z291,z4,z5,z6]),(0,[z292,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z293,z6]),(0,[z10,z0,z15,z2,z3,z5,z6]),(0,[z0,z120,z2,z3,z82,z5,z6]),(0,[z0,z2,z3,z4,z294,z5,z6])],[(0,[z235,z0,z2,z3,z4,z5,z6])],[(0,[z162,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z295]),(1,[z0,z2,z3,z158,z122,z6]),(0,[z0,z2,z3,z158,z4,z122,z6])]],
   [[(0,[z164,z0,z2,z3,z4,z5,z6]),(0,[z59,z53,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z296,z5,z6])],[(0,[z10,z0,z2,z3,z297,z5,z6]),(0,[z0,z2,z3,z298,z4,z5,z6]),(0,[z0,z2,z3,z4,z299,z5,z6]),(0,[z0,z2,z3,z300,z4,z5,z6])],[(1,[z0,z2,z233,z3,z4,z5]),(0,[z56,z0,z11,z2,z4,z5,z6]),(1,[z0,z204,z3,z82,z5,z6])],[(0,[z301,z0,z2,z3,z4,z5,z6]),(0,[z0,z302,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z303,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z304])],[(0,[z0,z2,z3,z4,z305,z5,z6]),(0,[z35,z0,z2,z3,z4,z96,z6]),(0,[z0,z306,z2,z3,z4,z5,z6]),(0,[z0,z307,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z308,z6]),(0,[z0,z309,z2,z3,z4,z5,z6]),(0,[z0,z310,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z311,z5,z6]),(0,[z0,z2,z206,z4,z31,z5,z6])],[(0,[z59,z118,z0,z2,z3,z5,z6]),(0,[z0,z312,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z313,z6])],[(0,[z10,z0,z2,z3,z5,z68,z6]),(0,[z314,z59,z0,z2,z3,z5,z6]),(0,[z0,z120,z3,z4,z25,z5,z6]),(0,[z0,z315,z2,z3,z4,z5,z6]),(0,[z0,z310,z3,z4,z5,z68,z6]),(0,[z0,z2,z3,z316,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z317,z6]),(0,[z0,z318,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z5,z40,z6]),(0,[z10,z0,z46,z2,z3,z5,z6]),(0,[z53,z0,z2,z3,z4,z96,z6]),(0,[z0,z2,z3,z4,z319,z5,z6]),(0,[z0,z320,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z321,z2,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z5,z6,z110]),(1,[z0,z2,z3,z322,z5,z6])],[(0,[z323,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z324]),(0,[z0,z325,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z110])],[(0,[z0,z114,z3,z69,z4,z5,z6]),(0,[z0,z100,z2,z4,z5,z68,z6])],[(0,[z0,z80,z2,z3,z5,z96,z6]),(0,[z0,z2,z3,z4,z5,z8,z18]),(0,[z0,z2,z3,z62,z5,z6,z178])],[(0,[z0,z2,z3,z126,z4,z5,z6]),(0,[z0,z133,z2,z3,z4,z326,z6]),(0,[z0,z2,z3,z4,z5,z327,z6])],[(0,[z0,z2,z3,z328,z4,z5,z6]),(0,[z329,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z43,z3,z4,z330,z6]),(0,[z0,z2,z331,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z332]),(0,[z0,z333,z2,z3,z4,z5,z6]),(0,[z0,z2,z144,z3,z4,z5,z18]),(0,[z0,z2,z334,z3,z4,z5,z6])],[(0,[z56,z0,z2,z43,z4,z5,z6]),(0,[z0,z2,z3,z4,z335,z5,z6]),(0,[z0,z2,z3,z4,z5,z336,z6]),(0,[z59,z0,z11,z2,z3,z5,z6]),(0,[z0,z121,z3,z4,z5,z63,z6])],[(1,[z337,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z338,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z339,z6]),(0,[z0,z340,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z100,z2,z3,z166,z5,z6]),(0,[z0,z46,z2,z3,z158,z5,z6]),(0,[z0,z341,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z342,z5,z6]),(0,[z0,z2,z3,z261,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z343]),(0,[z0,z2,z3,z4,z344,z5,z6]),(0,[z12,z0,z157,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z345,z6]),(0,[z0,z2,z3,z4,z5,z346,z6])],[(0,[z0,z36,z3,z4,z62,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z347]),(0,[z0,z2,z3,z4,z348,z5,z6]),(0,[z0,z349,z2,z3,z4,z5,z6])],[(1,[z0,z350,z2,z4,z5,z6]),(0,[z10,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z351,z5,z6]),(0,[z0,z2,z3,z352,z4,z5,z6])],[(0,[z0,z2,z3,z4,z353,z5,z6]),(0,[z354,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z130,z6,z110]),(0,[z0,z2,z3,z355,z4,z5,z6])],[(0,[z0,z2,z3,z4,z356,z5,z6]),(0,[z357,z0,z2,z3,z4,z5,z6]),(0,[z358,z0,z2,z3,z4,z5,z6])],[(0,[z0,z359,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z360,z5,z6]),(0,[z0,z361,z2,z3,z4,z5,z6]),(0,[z10,z48,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z253,z6]),(0,[z362,z59,z0,z2,z3,z5,z6])],[(0,[z59,z0,z2,z3,z69,z5,z6]),(0,[z59,z0,z15,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z363,z6]),(0,[z0,z364,z2,z3,z4,z5,z6])]],
   [[(0,[z53,z0,z121,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z365,z5,z6])],[(0,[z323,z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z283,z6,z366]),(0,[z0,z2,z3,z367,z4,z5,z6]),(0,[z0,z2,z3,z72,z25,z5,z6])],[(0,[z56,z0,z17,z2,z4,z5,z6]),(0,[z59,z0,z2,z43,z3,z5,z6]),(0,[z368,z59,z0,z2,z3,z5,z6]),(1,[z0,z80,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z37]),(0,[z0,z2,z3,z369,z4,z5,z6])],[(0,[z67,z0,z2,z4,z5,z92,z6]),(0,[z0,z2,z3,z4,z242,z6,z8]),(0,[z370,z0,z2,z3,z4,z5,z6]),(0,[z0,z100,z2,z3,z371,z5,z6])],[(0,[z372,z0,z2,z3,z4,z5,z6]),(0,[z0,z373,z2,z3,z4,z5,z6]),(0,[z374,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z375,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z55,z6])],[(1,[z118,z51,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z40,z6,z134]),(0,[z0,z376,z2,z3,z4,z5,z6]),(0,[z377,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z378,z5,z6])],[(0,[z0,z379,z2,z3,z4,z5,z6]),(0,[z0,z2,z380,z3,z4,z5,z6]),(0,[z0,z2,z381,z3,z4,z5,z6]),(0,[z0,z382,z2,z3,z4,z5,z6])],[(0,[z0,z244,z2,z3,z16,z5,z6])]],
   [[(0,[z12,z59,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z68,z6]),(0,[z0,z2,z3,z4,z5,z6,z383]),(0,[z0,z2,z384,z3,z4,z5,z6]),(0,[z0,z385,z2,z3,z4,z5,z6]),(0,[z386,z0,z2,z3,z4,z5,z6]),(0,[z0,z15,z2,z3,z72,z5,z6])],[(0,[z0,z2,z51,z3,z4,z5,z6]),(0,[z59,z0,z46,z2,z3,z5,z6]),(0,[z0,z2,z387,z3,z4,z5,z6]),(0,[z0,z2,z3,z190,z31,z5,z6])],[(0,[z56,z2,z3,z182,z4,z5,z6]),(1,[z59,z0,z2,z3,z5,z6]),(0,[z10,z0,z157,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z283,z6]),(0,[z0,z2,z3,z4,z5,z6,z388])],[(0,[z10,z10,z0,z2,z3,z5,z6]),(1,[z0,z389,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z390]),(0,[z391,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z392,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z393]),(0,[z0,z394,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z51,z3,z5,z6]),(1,[z35,z2,z3,z4,z96,z6]),(0,[z0,z2,z3,z4,z5,z236,z6])],[(0,[z395,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z396,z3,z4,z5,z6]),(0,[z0,z397,z2,z3,z4,z5,z6]),(0,[z59,z0,z17,z2,z3,z5,z6]),(0,[z0,z120,z204,z3,z4,z5,z6]),(0,[z398,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z140,z4,z31,z5])],[(0,[z0,z2,z3,z4,z5,z399,z6]),(0,[z53,z0,z2,z3,z4,z31,z6]),(0,[z400,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z401,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z402]),(0,[z403,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z404,z0,z2,z3,z4,z5,z6]),(0,[z0,z405,z2,z3,z4,z5,z6]),(0,[z0,z133,z2,z3,z406,z5,z6])],[(0,[z0,z2,z3,z4,z297,z5,z6]),(0,[z0,z2,z4,z26,z5,z259,z6]),(1,[z0,z2,z3,z4,z326,z6]),(0,[z407,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z408,z4,z5,z6]),(0,[z0,z100,z11,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z409]),(0,[z410,z59,z0,z2,z3,z5,z6]),(0,[z59,z0,z42,z2,z3,z5,z6]),(0,[z0,z2,z3,z45,z4,z6,z8])],[(0,[z10,z0,z2,z3,z182,z5,z6]),(1,[z53,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z322,z4,z5,z6]),(0,[z411,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z412,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z413]),(0,[z0,z2,z3,z4,z414,z5,z6]),(0,[z0,z2,z415,z3,z4,z5,z6])],[(0,[z67,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z141,z2,z3,z5,z6]),(0,[z0,z2,z3,z158,z4,z6,z110])],[(0,[z0,z2,z3,z4,z5,z68,z6])],[(1,[z0,z2,z3,z360,z5,z6]),(0,[z0,z2,z3,z4,z5,z40,z6]),(0,[z0,z2,z3,z416,z4,z5,z6])]],
   [[(0,[z59,z48,z0,z2,z3,z5,z6]),(1,[z0,z120,z3,z25,z5,z6]),(0,[z0,z121,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z417,z5,z6])],[(0,[z0,z2,z3,z4,z5,z418,z6]),(0,[z419,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z0,z2,z3,z5,z6]),(0,[z59,z2,z3,z126,z4,z5,z6]),(0,[z48,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z69,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z420,z6])],[(0,[z10,z0,z119,z2,z3,z5,z6]),(1,[z0,z2,z3,z421,z5,z6])],[(1,[z0,z2,z3,z5,z6,z37]),(0,[z48,z0,z157,z2,z3,z4,z5]),(0,[z422,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z144,z4,z5,z92])],[(0,[z10,z2,z3,z4,z297,z5,z6]),(0,[z0,z2,z423,z3,z4,z5,z6]),(0,[z0,z424,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z425,z4,z5,z6]),(0,[z0,z2,z3,z426,z4,z5,z6]),(0,[z0,z427,z2,z3,z4,z5,z6])],[(0,[z67,z0,z133,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z428,z5,z6]),(0,[z0,z2,z3,z4,z5,z429,z6]),(0,[z0,z133,z2,z4,z5,z6,z18]),(1,[z0,z2,z3,z4,z5,z236]),(0,[z0,z430,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z158,z16,z5,z6]),(0,[z0,z2,z3,z431,z4,z5,z6]),(0,[z0,z2,z3,z4,z432,z5,z6]),(0,[z0,z46,z2,z3,z4,z6,z110])],[(0,[z395,z10,z0,z2,z3,z5,z6]),(0,[z10,z0,z114,z2,z3,z5,z6]),(0,[z59,z0,z2,z144,z3,z5,z6]),(0,[z0,z2,z3,z433,z4,z5,z6]),(0,[z0,z2,z434,z3,z4,z5,z6])],[(0,[z0,z133,z2,z3,z4,z5,z6]),(0,[z0,z435,z2,z3,z4,z5,z6]),(0,[z0,z36,z2,z3,z4,z122,z6]),(0,[z0,z157,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z134]),(0,[z0,z2,z3,z16,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z436,z6]),(0,[z437,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z314,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z438,z4,z5,z6]),(0,[z404,z10,z0,z2,z3,z5,z6]),(0,[z439,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z440,z5,z6]),(0,[z0,z441,z2,z3,z4,z5,z6]),(0,[z0,z442,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z3,z5,z6,z85]),(0,[z0,z2,z443,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z444,z6])],[(0,[z337,z0,z2,z51,z3,z4,z5]),(0,[z0,z2,z3,z445,z4,z5,z6]),(0,[z59,z0,z2,z3,z16,z5,z6]),(0,[z0,z121,z133,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z4,z5,z6]),(0,[z0,z120,z2,z3,z25,z5,z6]),(0,[z0,z157,z3,z4,z5,z40,z6]),(0,[z0,z2,z3,z4,z446,z5,z6]),(0,[z0,z2,z3,z447,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z448]),(0,[z0,z2,z3,z4,z5,z6,z449]),(0,[z0,z2,z3,z4,z450,z5,z6])],[(1,[z0,z2,z3,z213,z5,z6]),(1,[z0,z2,z39,z4,z5,z6]),(0,[z0,z451,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z452,z4,z5,z6]),(0,[z0,z453,z2,z3,z4,z5,z6]),(0,[z56,z0,z2,z3,z4,z5,z448]),(0,[z0,z2,z3,z4,z454,z5,z6]),(0,[z0,z2,z3,z4,z455,z5,z6]),(0,[z0,z2,z3,z456,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z457]),(0,[z59,z59,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z259,z6]),(1,[z0,z2,z3,z4,z6,z458]),(0,[z0,z2,z3,z4,z115,z5,z6]),(0,[z459,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z460,z6]),(0,[z0,z2,z461,z3,z4,z5,z6])],[(0,[z59,z0,z2,z51,z3,z5,z6]),(0,[z59,z0,z2,z3,z5,z63,z6]),(0,[z0,z2,z3,z4,z462,z5,z6]),(0,[z0,z463,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z62,z68,z6]),(0,[z0,z2,z3,z4,z5,z464,z6]),(1,[z0,z17,z2,z4,z5,z18]),(0,[z0,z2,z3,z122,z5,z6,z110])]],
   [[(0,[z0,z465,z2,z3,z4,z5,z6]),(0,[z28,z48,z0,z2,z3,z4,z5]),(1,[z0,z36,z3,z4,z62,z6]),(0,[z0,z2,z3,z4,z68,z6,z110]),(0,[z0,z2,z3,z4,z5,z6,z466]),(0,[z0,z42,z2,z3,z5,z6,z110])],[(0,[z0,z2,z3,z4,z5,z6,z467]),(0,[z0,z468,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z469]),(0,[z470,z0,z2,z3,z4,z5,z6]),(0,[z0,z471,z2,z3,z4,z5,z6])],[(1,[z0,z152,z2,z3,z5,z6]),(0,[z0,z2,z3,z472,z4,z5,z6]),(1,[z0,z15,z2,z72,z5,z6]),(0,[z0,z2,z3,z473,z4,z5,z6])],[(0,[z35,z2,z3,z4,z5,z96,z6]),(0,[z0,z2,z3,z474,z4,z5,z6]),(0,[z2,z3,z4,z5,z283,z6,z8]),(1,[z0,z156,z2,z3,z140,z4])],[(0,[z0,z350,z2,z51,z4,z5,z6]),(0,[z0,z17,z2,z144,z4,z5,z6]),(0,[z0,z2,z475,z3,z4,z5,z6])],[(0,[z476,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z277,z6]),(1,[z0,z2,z3,z406,z5,z6]),(0,[z0,z2,z3,z477,z4,z5,z6]),(0,[z0,z2,z3,z4,z122,z68,z6]),(0,[z0,z2,z3,z4,z5,z6,z478]),(0,[z0,z479,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z3,z5,z480,z6]),(0,[z0,z481,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z72,z5,z6,z110]),(0,[z0,z2,z3,z4,z482,z5,z6])],[(0,[z0,z483,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z331,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z484])]],
   [[(0,[z314,z10,z0,z2,z3,z5,z6]),(0,[z362,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z485,z6]),(0,[z0,z114,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z486,z5,z6])],[(0,[z0,z2,z487,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z488,z6])],[(0,[z56,z67,z2,z3,z4,z5,z6]),(0,[z2,z43,z3,z182,z4,z5,z6]),(0,[z235,z0,z3,z4,z5,z6,z8]),(0,[z0,z489,z2,z3,z4,z5,z6]),(0,[z0,z2,z490,z3,z4,z5,z6]),(0,[z0,z2,z3,z491,z4,z5,z6]),(0,[z0,z46,z2,z3,z4,z122,z6])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z48,z2,z3,z4,z5,z283,z6]),(0,[z0,z2,z3,z4,z5,z6,z492]),(0,[z0,z244,z2,z3,z72,z5,z6])],[(0,[z59,z0,z119,z2,z3,z5,z6]),(0,[z10,z0,z2,z3,z5,z6,z32]),(0,[z10,z0,z2,z3,z72,z5,z6]),(0,[z368,z0,z2,z3,z4,z5,z6]),(0,[z0,z493,z2,z3,z4,z5,z6]),(0,[z0,z15,z2,z3,z4,z64,z6]),(0,[z0,z2,z3,z4,z5,z494,z6]),(0,[z0,z495,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z3,z496,z5,z6]),(0,[z0,z2,z3,z4,z5,z63,z6]),(0,[z0,z2,z3,z4,z130,z62,z6]),(0,[z0,z2,z3,z4,z5,z497,z6]),(0,[z0,z2,z3,z4,z5,z6,z498])],[(1,[z0,z50,z2,z4,z5,z6]),(0,[z0,z499,z2,z3,z4,z5,z6]),(0,[z0,z500,z2,z3,z4,z5,z6])],[(0,[z0,z255,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z501,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z502]),(0,[z0,z2,z503,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z85,z110]),(0,[z0,z2,z3,z4,z5,z504,z6])]],
   [[(0,[z10,z0,z133,z2,z3,z5,z6]),(0,[z59,z0,z114,z2,z3,z5,z6]),(0,[z53,z35,z2,z3,z4,z5,z6]),(0,[z0,z114,z133,z2,z4,z5,z6]),(0,[z0,z505,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z506,z4,z5,z6]),(0,[z0,z11,z2,z144,z4,z5,z6])],[(1,[z0,z2,z3,z4,z44,z6]),(0,[z0,z2,z3,z4,z507,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z508])],[(0,[z509,z10,z0,z2,z3,z5,z6]),(0,[z12,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z510,z5,z6])],[(0,[z59,z0,z2,z3,z5,z6,z85]),(0,[z0,z156,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z6])],[(0,[z57,z67,z0,z2,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z6,z383]),(0,[z0,z2,z3,z90,z5,z6,z8]),(0,[z0,z244,z2,z3,z4,z5,z6])],[(0,[z0,z232,z2,z51,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z511])],[(0,[z78,z119,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z283,z6]),(0,[z0,z512,z2,z3,z4,z5,z6]),(0,[z12,z28,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z513,z6])]],
   [[(0,[z35,z0,z121,z2,z3,z4,z6]),(0,[z0,z514,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z130,z63,z6]),(0,[z0,z2,z3,z371,z4,z5,z6]),(0,[z0,z515,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z89,z4,z5,z6]),(0,[z0,z516,z2,z3,z4,z5,z6])],[(0,[z517,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z518,z6]),(0,[z0,z2,z3,z4,z5,z6,z519]),(0,[z0,z2,z3,z520,z4,z5,z6]),(0,[z0,z2,z3,z4,z521,z5,z6]),(0,[z0,z15,z2,z3,z4,z135,z6])],[(0,[z0,z522,z2,z3,z4,z5,z6]),(0,[z523,z0,z2,z3,z4,z5,z6]),(0,[z524,z0,z2,z3,z4,z5,z6])],[(0,[z410,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z525,z5,z6]),(0,[z526,z0,z2,z3,z4,z5,z6])],[(0,[z0,z527,z2,z3,z4,z5,z6]),(0,[z528,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z529,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z530,z6])],[(0,[z59,z0,z2,z3,z297,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z448]),(0,[z0,z531,z2,z3,z4,z5,z6]),(0,[z532,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z533,z6]),(1,[z0,z244,z2,z16,z5,z6]),(0,[z0,z534,z2,z3,z4,z5,z6])]],
   [[(0,[z118,z78,z2,z3,z4,z5,z6]),(1,[z0,z77,z2,z3,z5,z6]),(0,[z67,z0,z2,z182,z4,z5,z6]),(0,[z0,z535,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z536,z4,z5,z6]),(0,[z0,z2,z3,z537,z4,z5,z6]),(0,[z0,z2,z538,z3,z4,z5,z6]),(0,[z539,z0,z2,z3,z4,z5,z6])],[(0,[z0,z540,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z541,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z85])],[(0,[z12,z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z542,z4,z5,z6]),(0,[z0,z114,z2,z3,z4,z5,z543]),(0,[z0,z2,z3,z4,z5,z544,z6])],[(0,[z545,z0,z2,z3,z4,z5,z6]),(0,[z546,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z366]),(0,[z0,z133,z3,z4,z62,z5,z6]),(0,[z0,z11,z2,z3,z4,z68,z6]),(0,[z547,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z233,z51,z3,z4,z5]),(1,[z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z548,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z40,z6]),(0,[z0,z2,z3,z549,z4,z5,z6]),(0,[z0,z121,z36,z3,z4,z5,z6]),(0,[z0,z100,z2,z3,z4,z68,z6]),(0,[z0,z2,z3,z4,z5,z6,z550]),(0,[z0,z2,z3,z4,z551,z5,z6]),(0,[z0,z2,z3,z552,z4,z5,z6])],[(0,[z10,z0,z522,z2,z3,z5,z6]),(0,[z0,z553,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z554,z6]),(0,[z57,z0,z2,z69,z4,z5,z6]),(0,[z0,z36,z2,z3,z4,z6,z110]),(0,[z0,z3,z4,z5,z40,z6,z83]),(0,[z0,z555,z2,z3,z4,z5,z6])],[(0,[z556,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z213,z5,z6]),(0,[z56,z10,z0,z2,z3,z5,z6]),(0,[z557,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z6,z32]),(0,[z59,z0,z2,z3,z72,z5,z6]),(0,[z0,z558,z2,z3,z4,z5,z6]),(0,[z57,z0,z2,z144,z4,z5,z6])],[(0,[z559,z0,z2,z3,z4,z5,z6]),(0,[z0,z350,z2,z3,z4,z5,z6]),(0,[z56,z59,z0,z2,z3,z5,z6]),(0,[z10,z0,z2,z3,z5,z92,z6]),(0,[z35,z0,z2,z3,z4,z31,z6]),(0,[z53,z0,z2,z3,z4,z68,z6]),(0,[z0,z560,z2,z3,z4,z5,z6]),(0,[z0,z120,z2,z3,z5,z6,z110]),(0,[z0,z561,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z562,z5,z6])]],
   [[(0,[z563,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z564,z5,z6]),(0,[z0,z2,z3,z4,z565,z5,z6])],[(0,[z0,z2,z3,z4,z566,z5,z6]),(0,[z12,z0,z2,z3,z4,z5,z283]),(0,[z567,z0,z2,z3,z4,z5,z6]),(0,[z28,z0,z157,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z568,z5,z6]),(0,[z0,z2,z3,z31,z5,z6,z202])],[(0,[z59,z0,z133,z2,z3,z5,z6]),(0,[z569,z0,z2,z3,z4,z5,z6]),(0,[z0,z512,z2,z4,z26,z5,z6]),(0,[z0,z2,z3,z4,z570,z5,z6]),(0,[z0,z389,z2,z3,z5,z283,z6]),(0,[z571,z0,z2,z3,z4,z5,z6])],[(0,[z572,z0,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z140,z5,z6]),(0,[z0,z2,z3,z165,z5,z96,z6]),(0,[z573,z0,z2,z3,z4,z5,z6]),(0,[z0,z15,z244,z2,z4,z5,z6]),(0,[z0,z2,z3,z158,z4,z5,z6])],[(0,[z0,z574,z2,z3,z4,z5,z6]),(0,[z0,z575,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z576]),(0,[z10,z0,z2,z3,z130,z5,z6]),(0,[z10,z0,z2,z3,z158,z5,z6]),(0,[z0,z2,z3,z4,z326,z5,z6]),(0,[z0,z2,z3,z577,z4,z5,z6])],[(0,[z578,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z480,z6]),(1,[z0,z2,z3,z4,z5,z543]),(0,[z0,z2,z3,z4,z579,z5,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z580]),(0,[z53,z2,z3,z4,z26,z5,z6]),(0,[z0,z2,z3,z4,z406,z5,z6]),(0,[z581,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z68,z6,z18])]],
   [[(0,[z59,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z582,z3,z4,z5,z6]),(0,[z0,z11,z2,z4,z130,z5,z6]),(0,[z0,z17,z2,z3,z4,z5,z6])],[(0,[z583,z59,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z584]),(0,[z0,z2,z4,z5,z92,z6,z18])],[(0,[z0,z2,z585,z3,z4,z5,z6]),(0,[z0,z2,z3,z586,z4,z5,z6])],[(0,[z0,z2,z3,z4,z330,z5,z6]),(0,[z10,z0,z2,z3,z62,z5,z6]),(0,[z0,z2,z3,z4,z587,z5,z6]),(0,[z0,z2,z3,z7,z4,z5,z6]),(0,[z0,z588,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z589,z5,z6]),(0,[z0,z2,z144,z4,z5,z68,z6])],[(0,[z0,z2,z3,z590,z4,z5,z6]),(0,[z0,z114,z3,z4,z62,z5,z6]),(0,[z0,z591,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z458]),(0,[z0,z2,z3,z4,z72,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z32])],[(0,[z0,z2,z3,z4,z496,z5,z6]),(0,[z0,z2,z3,z201,z5,z6,z85])],[(0,[z59,z78,z0,z2,z3,z5,z6]),(0,[z557,z10,z0,z2,z3,z5,z6]),(0,[z0,z592,z2,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z6,z102]),(0,[z0,z593,z2,z3,z4,z5,z6]),(0,[z0,z594,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z84,z5,z85])],[(0,[z10,z0,z2,z3,z5,z6,z18]),(0,[z10,z0,z2,z3,z82,z5,z6]),(0,[z595,z59,z0,z2,z3,z5,z6]),(0,[z596,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z597,z4,z5,z6])]],
   [[(0,[z337,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z598,z4,z5,z6]),(0,[z563,z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z0,z2,z3,z599,z4,z5,z6]),(0,[z0,z2,z3,z4,z600,z5,z6]),(0,[z0,z2,z3,z4,z5,z601,z6]),(0,[z0,z2,z3,z4,z602,z5,z6])],[(0,[z10,z0,z2,z3,z122,z5,z6]),(0,[z0,z2,z3,z4,z603,z5,z6]),(0,[z0,z2,z3,z4,z604,z5,z6])],[(0,[z10,z0,z36,z2,z3,z5,z6]),(0,[z605,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z606,z3,z4,z5,z6])],[(0,[z0,z607,z2,z3,z4,z5,z6]),(0,[z59,z35,z0,z2,z3,z5,z6]),(0,[z0,z608,z2,z3,z4,z5,z6]),(0,[z0,z609,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z610,z4,z5,z6])],[(0,[z2,z3,z126,z4,z297,z5,z6]),(1,[z0,z2,z3,z5,z6,z366]),(0,[z0,z611,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z612,z4,z5,z6]),(0,[z0,z156,z2,z3,z140,z4,z6])],[(0,[z0,z2,z3,z4,z5,z613,z6]),(0,[z614,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z615,z4,z5,z6])],[(0,[z10,z0,z2,z3,z5,z6,z83]),(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z10,z0,z2,z3,z201,z5,z6]),(0,[z0,z616,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z617]),(0,[z618,z0,z2,z3,z4,z5,z6])],[(0,[z59,z0,z157,z2,z3,z5,z6]),(0,[z0,z619,z2,z3,z4,z5,z6])]],
   [[(0,[z59,z10,z0,z2,z3,z5,z6]),(1,[z0,z512,z2,z4,z5,z6]),(1,[z0,z2,z3,z425,z5,z6]),(0,[z0,z620,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z621,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z92,z6]),(0,[z0,z42,z2,z3,z4,z201,z5])],[(0,[z59,z28,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z82,z4,z5,z6]),(0,[z0,z622,z2,z3,z4,z5,z6])],[(0,[z0,z2,z285,z3,z4,z5,z6]),(0,[z0,z389,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z623,z5,z6]),(0,[z624,z0,z2,z3,z4,z5,z6]),(0,[z0,z625,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z626,z5,z6])],[(0,[z0,z2,z3,z4,z5,z627,z6]),(0,[z0,z2,z3,z4,z5,z60,z6]),(0,[z0,z2,z3,z4,z68,z63,z6]),(0,[z628,z0,z2,z3,z4,z5,z6]),(1,[z0,z46,z2,z3,z6,z110]),(0,[z0,z46,z2,z3,z5,z6,z110])],[(0,[z509,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z629]),(0,[z0,z157,z2,z3,z4,z5,z92]),(1,[z0,z100,z2,z4,z68,z6]),(0,[z0,z11,z2,z3,z4,z130,z6]),(0,[z0,z630,z2,z3,z4,z5,z6])],[(0,[z59,z0,z2,z423,z3,z5,z6]),(0,[z0,z100,z2,z3,z4,z130,z6])],[(0,[z0,z232,z2,z3,z4,z5,z6]),(0,[z56,z0,z2,z4,z5,z92,z6]),(0,[z0,z2,z3,z4,z5,z44,z6]),(0,[z59,z0,z2,z3,z130,z5,z6]),(0,[z59,z0,z2,z3,z158,z5,z6]),(0,[z0,z631,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z632])]],
   [[(0,[z59,z0,z2,z3,z182,z5,z6]),(0,[z53,z0,z2,z3,z4,z26,z6]),(0,[z0,z2,z633,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z634,z5,z6])],[(0,[z56,z0,z2,z182,z4,z5,z6]),(0,[z10,z0,z244,z2,z3,z5,z6]),(0,[z0,z635,z2,z3,z4,z5,z6])],[(0,[z118,z0,z51,z3,z4,z5,z6]),(0,[z0,z77,z2,z51,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z0,z2,z3,z4,z636,z5,z6]),(0,[z0,z637,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z140,z4,z6,z32])],[(0,[z48,z0,z2,z3,z4,z5,z283]),(0,[z0,z2,z3,z322,z62,z5,z6])],[(0,[z0,z638,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z26,z5,z6]),(0,[z0,z2,z3,z4,z5,z283,z18])],[(0,[z0,z2,z3,z4,z639,z5,z6]),(0,[z0,z640,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z62,z5,z6]),(0,[z0,z641,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z642,z5,z6]),(0,[z28,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z643,z4,z5,z6])],[(0,[z0,z2,z3,z644,z4,z5,z6]),(0,[z0,z645,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z3,z84,z5,z6]),(1,[z0,z3,z4,z646,z5,z6]),(0,[z0,z2,z3,z4,z5,z92,z6])]],
   [[(0,[z647,z0,z2,z3,z4,z5,z6]),(0,[z10,z0,z204,z2,z3,z5,z6]),(0,[z0,z648,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z45,z4,z6]),(0,[z0,z204,z3,z82,z4,z5,z6]),(0,[z0,z2,z3,z4,z649,z5,z6])],[(1,[z10,z2,z3,z297,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z102]),(0,[z0,z2,z3,z650,z4,z5,z6]),(0,[z0,z2,z3,z158,z5,z6,z85]),(1,[z0,z2,z3,z190,z5,z6])],[(0,[z0,z2,z3,z651,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z543]),(0,[z0,z2,z652,z3,z4,z5,z6]),(0,[z0,z2,z16,z4,z72,z5,z6]),(0,[z0,z156,z2,z3,z4,z5,z32])],[(0,[z0,z266,z2,z51,z3,z4,z6]),(0,[z0,z653,z2,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z5,z6,z8]),(0,[z59,z0,z2,z3,z122,z5,z6]),(0,[z0,z654,z2,z3,z4,z5,z6]),(0,[z0,z2,z655,z3,z4,z5,z6]),(1,[z0,z2,z206,z4,z5,z6])],[(0,[z0,z2,z43,z3,z360,z5,z6]),(0,[z59,z0,z36,z2,z3,z5,z6]),(0,[z12,z48,z2,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z158,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z656])],[(0,[z12,z0,z2,z3,z4,z5,z8]),(0,[z0,z2,z3,z16,z25,z5,z6]),(0,[z0,z2,z3,z4,z130,z5,z6]),(0,[z657,z0,z2,z3,z4,z5,z6])],[(0,[z67,z0,z11,z2,z4,z5,z6]),(0,[z0,z658,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z659,z5,z6]),(0,[z660,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z661,z6]),(0,[z78,z0,z119,z3,z4,z5,z6]),(0,[z0,z2,z43,z3,z421,z5,z6]),(0,[z0,z2,z4,z5,z277,z6,z8]),(0,[z662,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z663,z5,z6]),(0,[z28,z0,z2,z3,z4,z5,z92])],[(0,[z56,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z664,z5,z6]),(0,[z10,z0,z2,z396,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z665]),(0,[z0,z120,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z666,z4,z5,z6])],[(1,[z0,z2,z3,z267,z5,z6]),(0,[z667,z0,z2,z3,z4,z5,z6]),(0,[z67,z2,z43,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z668,z5,z6]),(0,[z0,z2,z3,z4,z5,z669,z6]),(0,[z0,z2,z3,z16,z82,z5,z6]),(0,[z0,z2,z3,z4,z62,z5,z6])],[(0,[z0,z2,z670,z3,z4,z5,z6]),(0,[z0,z133,z2,z3,z4,z61,z6]),(0,[z0,z3,z82,z4,z25,z5,z6]),(0,[z0,z2,z3,z671,z4,z5,z6]),(0,[z0,z2,z3,z4,z672,z5,z6]),(0,[z0,z673,z2,z3,z4,z5,z6])],[(0,[z28,z10,z0,z2,z3,z5,z6]),(0,[z674,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z675,z4,z5,z6]),(0,[z676,z0,z2,z3,z4,z5,z6]),(0,[z0,z204,z2,z3,z82,z5,z6]),(0,[z0,z36,z2,z3,z4,z62,z6]),(0,[z0,z42,z2,z3,z4,z5,z85]),(0,[z0,z156,z2,z3,z140,z4,z5])],[(0,[z0,z2,z3,z4,z5,z6,z18])]],
   [[(0,[z0,z2,z3,z4,z5,z677,z6]),(0,[z78,z0,z51,z3,z4,z5,z6]),(0,[z678,z0,z2,z3,z4,z5,z6]),(0,[z0,z133,z2,z3,z89,z5,z6]),(0,[z0,z679,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z140,z4,z5,z6])],[(0,[z680,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z56,z0,z133,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z681,z6]),(0,[z0,z157,z2,z3,z4,z5,z18]),(0,[z0,z682,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z122,z5,z6]),(0,[z0,z2,z3,z4,z5,z683,z6])],[(0,[z67,z0,z2,z43,z4,z5,z6]),(0,[z0,z684,z2,z3,z4,z5,z6]),(0,[z57,z10,z0,z2,z3,z5,z6]),(0,[z10,z0,z2,z3,z31,z5,z6]),(0,[z685,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z646,z5,z68,z6]),(0,[z0,z2,z686,z3,z4,z5,z6])],[(0,[z28,z78,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z421,z4,z5,z6]),(0,[z583,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z244,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z687,z6])],[(1,[z0,z132,z2,z3,z5,z6]),(1,[z0,z2,z3,z165,z5,z6]),(0,[z0,z2,z3,z158,z72,z5,z6]),(1,[z0,z2,z3,z166,z5,z6]),(0,[z0,z2,z3,z84,z4,z201,z5]),(0,[z0,z688,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z689,z6])],[(0,[z10,z0,z2,z3,z5,z96,z6]),(0,[z0,z2,z3,z690,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z92,z283]),(0,[z0,z2,z3,z4,z5,z6,z83]),(0,[z0,z2,z3,z691,z4,z5,z6]),(0,[z0,z2,z3,z4,z201,z5,z6])],[(0,[z0,z2,z3,z668,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z207,z6]),(0,[z35,z0,z2,z3,z4,z68,z6]),(0,[z0,z2,z3,z692,z4,z5,z6])]],
   [[(0,[z58,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z330,z6]),(0,[z10,z0,z2,z3,z5,z6,z171]),(1,[z0,z2,z3,z7,z5,z6]),(0,[z0,z157,z2,z3,z4,z5,z83])],[(0,[z595,z0,z2,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z84,z5,z6]),(0,[z0,z36,z2,z3,z4,z63,z6]),(0,[z0,z2,z3,z4,z693,z5,z6])],[(1,[z0,z255,z2,z3,z4,z6]),(0,[z59,z0,z204,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z694]),(0,[z0,z2,z3,z4,z646,z5,z6]),(0,[z0,z2,z3,z4,z122,z130,z6]),(0,[z695,z0,z2,z3,z4,z5,z6])],[(0,[z78,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z696,z3,z4,z5,z6]),(1,[z0,z121,z3,z4,z63,z6]),(0,[z0,z2,z3,z4,z5,z697,z6]),(1,[z0,z310,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z698,z5,z6])],[(0,[z10,z0,z2,z3,z126,z5,z6]),(0,[z0,z2,z3,z4,z5,z64,z6]),(0,[z0,z699,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z700,z5,z6]),(0,[z0,z2,z701,z3,z4,z5,z6])],[(0,[z59,z0,z2,z3,z5,z6,z8]),(0,[z0,z2,z3,z425,z26,z5,z6]),(1,[z48,z2,z3,z4,z5,z283]),(0,[z0,z2,z3,z4,z5,z6,z702]),(0,[z0,z2,z3,z4,z703,z5,z6])],[(0,[z118,z2,z51,z3,z4,z5,z6]),(0,[z78,z0,z3,z4,z5,z40,z6]),(0,[z67,z0,z17,z2,z4,z5,z6]),(0,[z0,z143,z2,z3,z4,z5,z6]),(0,[z0,z704,z2,z3,z4,z5,z6]),(0,[z705,z0,z2,z3,z4,z5,z6])],[(0,[z93,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z82,z4,z6,z458]),(0,[z0,z121,z2,z3,z4,z6,z110]),(0,[z0,z2,z3,z4,z706,z5,z6]),(1,[z0,z2,z3,z371,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z2,z707,z4,z5,z6]),(0,[z28,z10,z0,z3,z5,z83]),(0,[z708,z0,z2,z4,z5,z6])],[(0,[z0,z2,z709,z4,z5,z6]),(0,[z0,z2,z3,z710,z4,z5]),(0,[z0,z2,z3,z4,z711,z6]),(0,[z0,z2,z712,z4,z5,z6]),(0,[z235,z0,z4,z5,z277,z6]),(0,[z0,z2,z3,z4,z713,z6]),(0,[z0,z2,z3,z714,z6,z110])],[(0,[z10,z0,z143,z2,z5,z6]),(0,[z59,z0,z2,z3,z5,z715]),(0,[z0,z2,z3,z716,z5,z6]),(0,[z0,z717,z3,z4,z5,z6])],[(0,[z66,z10,z2,z3,z5,z6]),(0,[z10,z0,z310,z3,z5,z6]),(0,[z0,z718,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z719,z6]),(0,[z0,z2,z3,z158,z482,z6]),(0,[z0,z2,z4,z5,z55,z6]),(0,[z0,z2,z3,z31,z32,z202])],[(0,[z0,z720,z3,z4,z5,z6]),(0,[z0,z143,z2,z4,z242,z6]),(0,[z0,z2,z144,z4,z61,z6]),(0,[z0,z2,z3,z4,z5,z721]),(0,[z0,z2,z3,z440,z6,z110]),(0,[z0,z2,z206,z190,z5,z6]),(0,[z0,z2,z3,z722,z5,z6])],[(0,[z10,z0,z2,z3,z5,z723]),(0,[z410,z0,z2,z3,z207,z6]),(0,[z0,z3,z724,z25,z5,z6]),(0,[z0,z100,z2,z4,z725,z6])],[(0,[z0,z3,z4,z646,z5,z6]),(0,[z0,z2,z3,z5,z6,z726])],[(0,[z337,z0,z50,z2,z4,z5]),(0,[z10,z0,z2,z3,z115,z6]),(0,[z59,z0,z512,z2,z5,z6]),(0,[z0,z2,z3,z158,z248,z6]),(0,[z0,z100,z4,z646,z68,z6]),(0,[z0,z2,z3,z4,z727,z6])]],
   [[(0,[z0,z2,z3,z4,z728,z6]),(0,[z0,z15,z2,z668,z5,z6]),(0,[z59,z0,z2,z3,z115,z6]),(0,[z0,z2,z3,z5,z729,z6]),(0,[z0,z3,z4,z719,z63,z6]),(0,[z0,z2,z3,z472,z6,z110])],[(0,[z0,z2,z3,z5,z6,z730]),(0,[z59,z2,z3,z706,z5,z6]),(0,[z0,z2,z3,z89,z326,z6]),(0,[z0,z731,z2,z3,z5,z6])],[(0,[z0,z50,z2,z233,z4,z5]),(0,[z0,z2,z3,z4,z732,z5]),(0,[z0,z2,z3,z733,z5,z6]),(0,[z0,z3,z4,z242,z6,z102]),(0,[z0,z3,z4,z5,z6,z734]),(0,[z0,z2,z3,z735,z4,z6])],[(0,[z0,z736,z2,z4,z5,z6]),(0,[z0,z737,z3,z4,z5,z6]),(0,[z0,z522,z3,z82,z5,z6]),(0,[z10,z0,z2,z3,z135,z6]),(0,[z0,z2,z3,z90,z5,z6]),(0,[z59,z0,z2,z144,z5,z92]),(0,[z0,z2,z3,z4,z6,z738]),(0,[z0,z2,z3,z5,z6,z739]),(0,[z740,z0,z2,z3,z5,z6])],[(0,[z0,z2,z741,z4,z5,z6]),(0,[z10,z2,z3,z291,z5,z6]),(0,[z35,z108,z2,z3,z4,z6])],[(0,[z0,z2,z742,z4,z5,z6]),(0,[z59,z437,z2,z3,z5,z6]),(0,[z0,z2,z743,z4,z5,z6])],[(0,[z509,z0,z2,z3,z5,z171]),(0,[z0,z42,z2,z3,z201,z5])],[(0,[z118,z232,z51,z3,z5,z6]),(0,[z59,z10,z2,z3,z5,z6]),(0,[z0,z2,z3,z744,z5,z6])]],
   [[(0,[z10,z0,z350,z2,z5,z6]),(0,[z745,z2,z3,z4,z5,z6])],[(0,[z10,z0,z2,z3,z711,z6]),(0,[z0,z2,z387,z4,z130,z6])],[(0,[z746,z51,z3,z4,z5,z6]),(0,[z67,z2,z43,z421,z5,z6]),(0,[z67,z2,z4,z5,z436,z6])],[(0,[z59,z0,z2,z3,z5,z747]),(0,[z0,z156,z2,z3,z748,z4])],[(0,[z238,z10,z2,z3,z5,z6]),(0,[z0,z143,z4,z5,z6,z102]),(0,[z0,z2,z3,z5,z6,z749]),(0,[z0,z2,z3,z750,z5,z6])],[(0,[z0,z2,z4,z5,z92,z183]),(0,[z48,z2,z209,z3,z4,z5])],[(0,[z0,z133,z380,z4,z5,z6]),(0,[z751,z0,z2,z3,z5,z6]),(0,[z59,z2,z3,z87,z5,z6]),(0,[z0,z2,z4,z5,z124,z18]),(0,[z0,z500,z2,z72,z5,z6])],[(0,[z56,z2,z487,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z752]),(0,[z753,z0,z2,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z754,z6]),(0,[z0,z2,z3,z5,z755,z6]),(0,[z10,z2,z3,z552,z5,z6]),(0,[z0,z121,z582,z3,z4,z6]),(0,[z0,z2,z475,z4,z130,z6])],[(0,[z0,z232,z2,z3,z5,z6]),(0,[z10,z2,z3,z612,z5,z6]),(0,[z0,z3,z45,z4,z6,z102]),(0,[z0,z756,z2,z3,z5,z6]),(0,[z0,z2,z757,z4,z5,z6])],[(0,[z59,z0,z50,z2,z5,z6]),(0,[z0,z758,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z759,z6]),(0,[z0,z11,z2,z4,z5,z448]),(0,[z0,z2,z3,z165,z5,z6]),(0,[z0,z2,z3,z760,z5,z6]),(0,[z0,z2,z4,z5,z761,z6]),(0,[z0,z36,z3,z4,z6,z241]),(0,[z28,z0,z3,z4,z5,z83]),(0,[z0,z2,z3,z166,z5,z6]),(0,[z0,z2,z3,z4,z762,z6]),(0,[z763,z2,z3,z4,z5,z6])],[(0,[z59,z2,z3,z744,z5,z6]),(0,[z0,z2,z3,z5,z764,z6])],[(0,[z10,z524,z2,z3,z5,z6]),(0,[z0,z2,z3,z765,z5,z6]),(0,[z53,z0,z2,z4,z259,z6]),(0,[z116,z28,z0,z3,z4,z5])],[(0,[z59,z28,z0,z3,z5,z83]),(0,[z35,z2,z3,z4,z766,z6]),(0,[z0,z2,z425,z5,z259,z6]),(0,[z0,z3,z4,z5,z719,z6]),(0,[z0,z2,z767,z4,z5,z6]),(0,[z0,z2,z3,z768,z5,z6]),(0,[z0,z2,z4,z5,z725,z6])],[(0,[z0,z2,z4,z769,z5,z6]),(0,[z377,z10,z2,z3,z5,z6]),(0,[z0,z2,z3,z7,z5,z6]),(0,[z35,z80,z2,z3,z96,z6]),(0,[z0,z2,z3,z5,z6,z178]),(0,[z2,z3,z4,z5,z6,z770]),(0,[z0,z2,z3,z4,z714,z6])]],
   [[(0,[z0,z3,z4,z5,z6,z771]),(0,[z0,z310,z4,z5,z6,z18]),(0,[z772,z2,z3,z4,z5,z6])],[(0,[z0,z255,z2,z3,z4,z6]),(0,[z0,z2,z7,z5,z277,z6]),(0,[z0,z2,z3,z406,z61,z6]),(0,[z0,z98,z2,z4,z5,z18]),(0,[z0,z2,z16,z773,z5,z6])],[(0,[z0,z310,z3,z4,z5,z6]),(0,[z0,z121,z3,z4,z63,z6])],[(0,[z67,z588,z2,z4,z5,z6]),(0,[z528,z10,z2,z3,z5,z6]),(0,[z0,z120,z2,z3,z6,z458])],[(0,[z118,z266,z51,z3,z4,z6]),(0,[z67,z2,z774,z4,z5,z6]),(0,[z48,z2,z3,z4,z5,z283])],[(0,[z59,z235,z0,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z775]),(0,[z12,z235,z0,z3,z4,z5]),(0,[z0,z2,z3,z45,z90,z6])],[(0,[z776,z0,z2,z3,z5,z6]),(0,[z59,z0,z156,z2,z3,z140]),(0,[z0,z2,z3,z371,z5,z6]),(0,[z0,z2,z3,z72,z64,z6])],[(0,[z67,z2,z4,z5,z494,z6]),(0,[z10,z0,z777,z3,z5,z6]),(0,[z10,z575,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z242,z6]),(0,[z0,z2,z3,z778,z5,z6]),(0,[z0,z779,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z202])]],
   [[(0,[z59,z0,z100,z2,z68,z6]),(0,[z12,z2,z3,z4,z5,z8]),(0,[z0,z780,z3,z4,z5,z6]),(0,[z0,z781,z2,z3,z5,z6])],[(0,[z0,z2,z144,z4,z5,z464]),(0,[z0,z2,z4,z130,z725,z6])],[(0,[z56,z0,z310,z4,z5,z6]),(0,[z0,z2,z3,z4,z782,z6]),(0,[z0,z2,z4,z525,z68,z6])],[(0,[z0,z783,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z24]),(0,[z784,z0,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z785,z6]),(0,[z0,z2,z3,z5,z714,z6]),(0,[z0,z786,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z31,z32])],[(0,[z10,z0,z255,z2,z3,z6]),(0,[z0,z350,z232,z2,z5,z6]),(0,[z0,z2,z4,z5,z277,z6]),(0,[z0,z2,z3,z4,z787,z6])],[(0,[z10,z0,z788,z3,z5,z6])],[(0,[z59,z2,z3,z126,z5,z6]),(0,[z0,z2,z4,z5,z92,z789])],[(0,[z10,z0,z2,z3,z5,z790]),(0,[z0,z2,z3,z791,z5,z6]),(0,[z0,z777,z3,z4,z5,z6]),(0,[z0,z792,z2,z3,z5,z6])]],
   [[(0,[z10,z427,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z61,z6]),(0,[z57,z0,z4,z5,z6,z230]),(0,[z0,z2,z3,z4,z5,z793]),(0,[z794,z2,z3,z4,z5,z6])],[(0,[z67,z2,z43,z4,z44,z6]),(0,[z370,z10,z2,z3,z5,z6]),(0,[z0,z795,z2,z3,z4,z6]),(0,[z0,z2,z375,z16,z5,z6])],[(0,[z337,z10,z0,z2,z3,z5]),(0,[z0,z2,z4,z5,z6,z796]),(0,[z0,z2,z3,z797,z5,z6])],[(0,[z0,z17,z2,z4,z5,z448]),(0,[z0,z2,z3,z798,z5,z6])],[(0,[z67,z2,z43,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z715]),(0,[z0,z2,z3,z89,z5,z6]),(0,[z0,z2,z4,z61,z6,z18])],[(0,[z0,z2,z3,z5,z799,z6]),(0,[z59,z0,z800,z2,z3,z6]),(0,[z0,z801,z3,z4,z5,z6]),(0,[z0,z2,z3,z802,z5,z6])],[(0,[z0,z77,z266,z2,z3,z6]),(0,[z803,z0,z2,z3,z5,z6]),(0,[z59,z0,z2,z206,z5,z6]),(0,[z0,z2,z3,z4,z804,z6]),(0,[z0,z3,z4,z62,z148,z6]),(0,[z0,z2,z805,z4,z5,z6]),(0,[z0,z2,z3,z806,z5,z6]),(0,[z0,z534,z3,z4,z62,z6]),(0,[z0,z2,z3,z5,z6,z807])],[(0,[z0,z808,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z242,z6]),(0,[z59,z0,z2,z3,z5,z236]),(0,[z59,z2,z3,z5,z6,z211]),(0,[z0,z36,z3,z4,z719,z6]),(0,[z0,z36,z2,z3,z6,z178]),(0,[z0,z809,z2,z3,z5,z6])]],
   [[(0,[z0,z810,z2,z3,z5,z6]),(1,[z2,z3,z4,z766,z6]),(0,[z0,z2,z3,z811,z5,z6]),(1,[z0,z3,z4,z719,z6])],[(0,[z0,z2,z3,z812,z5,z6]),(0,[z0,z2,z3,z4,z813,z6]),(0,[z0,z814,z3,z4,z5,z6]),(0,[z0,z2,z3,z815,z5,z6]),(0,[z0,z42,z2,z3,z816,z5])],[(0,[z10,z0,z266,z2,z3,z6]),(0,[z0,z2,z3,z817,z5,z6]),(0,[z0,z120,z331,z3,z5,z6]),(0,[z0,z2,z3,z818,z5,z6]),(0,[z2,z3,z4,z766,z96,z6]),(0,[z0,z2,z3,z4,z819,z6]),(0,[z0,z133,z69,z4,z326,z6]),(0,[z0,z2,z3,z4,z115,z6]),(0,[z0,z2,z820,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z821]),(0,[z10,z0,z2,z3,z5,z24]),(0,[z10,z0,z758,z3,z5,z6]),(0,[z10,z0,z2,z3,z31,z32])],[(0,[z10,z0,z2,z39,z5,z6]),(0,[z59,z35,z2,z3,z96,z6])],[(0,[z118,z746,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z448]),(0,[z56,z699,z2,z4,z5,z6]),(0,[z59,z0,z2,z39,z5,z6]),(0,[z2,z3,z4,z26,z766,z6]),(0,[z0,z822,z2,z3,z5,z6]),(0,[z0,z11,z2,z4,z130,z6])],[(0,[z10,z67,z2,z43,z5,z6]),(0,[z0,z2,z3,z823,z5,z6]),(0,[z0,z2,z3,z4,z5,z824])],[(0,[z59,z67,z2,z43,z5,z6]),(0,[z0,z2,z3,z4,z825,z6]),(0,[z12,z2,z3,z4,z5,z775]),(0,[z2,z3,z4,z5,z283,z775])]],
   [[(0,[z10,z0,z2,z3,z61,z6]),(0,[z0,z2,z3,z4,z5,z826]),(0,[z0,z15,z2,z773,z5,z6]),(0,[z0,z2,z3,z4,z5,z789])],[(0,[z0,z827,z2,z3,z5,z6]),(0,[z0,z2,z3,z828,z5,z6]),(0,[z0,z2,z3,z4,z829,z6]),(0,[z164,z0,z141,z3,z5,z6]),(0,[z59,z0,z36,z3,z62,z6]),(0,[z0,z2,z4,z830,z5,z6])],[(0,[z0,z831,z3,z4,z5,z6]),(0,[z0,z832,z3,z4,z5,z6]),(0,[z59,z624,z2,z3,z5,z6]),(0,[z235,z48,z0,z3,z4,z5])],[(0,[z0,z2,z833,z3,z4,z5]),(0,[z78,z119,z3,z267,z5,z6])],[(0,[z0,z2,z3,z4,z5,z834]),(0,[z0,z2,z4,z5,z835,z6]),(0,[z0,z3,z90,z5,z6,z102]),(1,[z0,z2,z3,z714,z6])],[(0,[z0,z2,z3,z4,z5,z747]),(0,[z59,z0,z2,z5,z55,z6])],[(0,[z0,z2,z3,z836,z5,z6])],[(0,[z0,z350,z2,z4,z5,z6]),(0,[z56,z152,z2,z182,z5,z6]),(0,[z0,z837,z2,z3,z5,z6])]],
   [[(0,[z67,z0,z2,z4,z44,z6]),(0,[z93,z0,z2,z3,z496,z6]),(0,[z57,z0,z2,z4,z5,z543])],[(0,[z0,z2,z3,z838,z5,z6]),(0,[z10,z0,z512,z2,z5,z6]),(0,[z12,z235,z3,z4,z5,z8])],[(0,[z2,z774,z182,z4,z5,z6]),(0,[z57,z10,z0,z114,z5,z6]),(0,[z0,z2,z3,z839,z5,z6]),(0,[z0,z2,z3,z840,z5,z6])],[(0,[z404,z0,z2,z668,z5,z6]),(0,[z0,z841,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z842]),(0,[z0,z2,z3,z4,z5,z843])],[(0,[z0,z143,z2,z4,z5,z448]),(0,[z0,z844,z2,z3,z5,z6]),(0,[z0,z591,z2,z16,z5,z6]),(0,[z0,z100,z2,z166,z68,z6])],[(0,[z56,z2,z182,z4,z5,z448]),(0,[z10,z0,z2,z144,z5,z92]),(0,[z0,z133,z199,z4,z5,z6])],[(0,[z0,z2,z845,z3,z5,z6]),(0,[z0,z2,z3,z122,z207,z6])],[(0,[z0,z846,z3,z4,z5,z6]),(0,[z10,z609,z2,z3,z5,z6])]],
   [[(0,[z0,z847,z2,z3,z4,z6]),(0,[z0,z2,z848,z3,z4,z5]),(0,[z0,z2,z4,z5,z849,z6])],[(0,[z118,z51,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z775,z8]),(0,[z0,z2,z262,z72,z5,z6]),(0,[z0,z2,z4,z296,z5,z18])],[(0,[z0,z3,z4,z5,z40,z290]),(0,[z0,z850,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z775]),(0,[z851,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z852,z6]),(0,[z0,z2,z3,z853,z5,z6])],[(0,[z0,z2,z3,z4,z854,z6]),(0,[z53,z0,z310,z3,z4,z6]),(0,[z0,z2,z3,z4,z855,z6]),(0,[z0,z3,z4,z5,z6,z843])],[],[(0,[z59,z0,z2,z3,z5,z6]),(0,[z0,z133,z69,z406,z5,z6]),(0,[z0,z856,z2,z3,z5,z6]),(0,[z0,z2,z5,z55,z6,z202])],[(0,[z0,z389,z2,z3,z5,z6]),(0,[z0,z42,z2,z3,z5,z253]),(0,[z0,z100,z2,z371,z68,z6]),(0,[z0,z2,z3,z5,z6,z857])]],
   [[(0,[z0,z77,z50,z2,z5,z6]),(0,[z0,z2,z3,z4,z858,z6]),(0,[z56,z59,z2,z182,z5,z6]),(0,[z57,z0,z114,z4,z5,z543]),(0,[z0,z376,z2,z3,z6,z110])],[(0,[z0,z2,z3,z4,z5,z859]),(0,[z35,z2,z3,z4,z96,z6]),(0,[z0,z114,z860,z4,z5,z6]),(0,[z0,z3,z4,z724,z5,z6])],[(0,[z0,z2,z3,z4,z5,z861]),(0,[z10,z0,z2,z233,z3,z5]),(0,[z28,z94,z0,z3,z4,z5]),(0,[z0,z2,z3,z862,z5,z6]),(0,[z863,z0,z2,z3,z4,z5]),(0,[z268,z10,z2,z3,z5,z6]),(0,[z0,z2,z3,z864,z5,z6])],[(0,[z59,z0,z2,z233,z3,z5]),(0,[z0,z2,z3,z4,z865,z6]),(0,[z866,z0,z2,z3,z4,z6]),(0,[z0,z120,z3,z649,z5,z6])],[(0,[z10,z0,z50,z2,z5,z6]),(0,[z53,z2,z3,z4,z494,z6]),(0,[z0,z3,z4,z62,z61,z6]),(0,[z0,z867,z2,z3,z5,z6]),(0,[z0,z2,z868,z4,z5,z6])],[(0,[z235,z0,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z92,z448]),(0,[z869,z0,z2,z3,z5,z6])],[(0,[z10,z2,z3,z744,z5,z6]),(0,[z870,z2,z3,z4,z5,z6]),(0,[z0,z871,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z6,z872]),(0,[z0,z873,z3,z4,z5,z6]),(0,[z0,z2,z3,z874,z5,z6]),(0,[z53,z2,z3,z4,z26,z6]),(0,[z0,z2,z3,z875,z5,z6]),(0,[z0,z876,z2,z3,z5,z6]),(0,[z0,z2,z877,z4,z5,z6]),(0,[z0,z878,z3,z4,z5,z6]),(0,[z879,z0,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z880,z5,z6]),(0,[z0,z2,z4,z186,z68,z6]),(0,[z0,z2,z3,z360,z44,z6]),(0,[z0,z46,z2,z3,z480,z6]),(0,[z0,z2,z3,z4,z881,z6]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z816,z5,z85])],[(0,[z0,z2,z3,z4,z883,z6]),(0,[z0,z884,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z885]),(0,[z337,z0,z232,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z790]),(0,[z0,z2,z3,z5,z6,z886]),(0,[z59,z0,z2,z3,z5,z887]),(0,[z0,z2,z888,z3,z4,z5])],[(0,[z0,z2,z3,z360,z5,z6]),(0,[z0,z2,z3,z4,z889,z6]),(0,[z0,z204,z3,z82,z6,z458]),(0,[z890,z0,z2,z3,z5,z6]),(0,[z227,z0,z2,z4,z68,z6])],[(0,[z59,z73,z2,z3,z5,z6]),(0,[z0,z36,z384,z3,z4,z6]),(0,[z0,z2,z443,z4,z68,z6]),(0,[z12,z2,z3,z45,z4,z8]),(0,[z0,z2,z3,z4,z891,z6]),(0,[z0,z2,z3,z892,z5,z6])],[(0,[z118,z337,z51,z3,z4,z5]),(0,[z0,z143,z2,z4,z5,z6]),(0,[z0,z2,z893,z4,z5,z6]),(0,[z0,z133,z69,z4,z5,z6])],[(0,[z56,z2,z182,z4,z5,z6]),(0,[z56,z132,z2,z182,z5,z6]),(0,[z59,z205,z2,z3,z5,z6]),(0,[z268,z2,z3,z4,z5,z8]),(0,[z894,z0,z2,z3,z4,z6]),(0,[z0,z2,z206,z5,z6,z202])],[(0,[z56,z0,z2,z4,z61,z6]),(0,[z0,z2,z3,z5,z6,z37]),(0,[z59,z0,z2,z5,z259,z6]),(0,[z48,z2,z3,z4,z5,z775]),(0,[z0,z2,z103,z4,z68,z6]),(0,[z0,z100,z310,z4,z68,z6])]],
   [[(0,[z0,z2,z3,z895,z5,z6]),(0,[z0,z896,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z259,z6]),(0,[z0,z2,z3,z4,z897,z6]),(0,[z10,z0,z2,z3,z858,z6]),(0,[z10,z0,z156,z2,z3,z140]),(0,[z0,z2,z898,z4,z5,z6]),(0,[z0,z2,z4,z773,z5,z6]),(0,[z0,z3,z4,z899,z5,z6]),(0,[z0,z2,z3,z190,z31,z32])],[(0,[z28,z0,z3,z4,z5,z271]),(0,[z0,z746,z3,z4,z5,z6]),(0,[z0,z2,z3,z900,z5,z6]),(0,[z53,z2,z3,z552,z4,z6]),(0,[z0,z2,z3,z4,z5,z236]),(0,[z0,z2,z3,z901,z5,z6]),(0,[z902,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z903,z5,z6])],[(0,[z10,z0,z2,z904,z5,z6]),(0,[z10,z0,z100,z2,z68,z6]),(0,[z12,z59,z2,z3,z5,z8]),(0,[z0,z2,z3,z4,z905,z6]),(0,[z0,z2,z3,z906,z5,z6]),(0,[z0,z2,z3,z907,z5,z6]),(0,[z0,z2,z206,z4,z31,z32])],[(0,[z337,z78,z0,z3,z4,z5]),(0,[z0,z908,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z909,z5]),(0,[z0,z36,z3,z322,z62,z6]),(0,[z0,z910,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z911,z6]),(0,[z0,z2,z3,z912,z5,z6]),(0,[z0,z913,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z914]),(0,[z0,z915,z2,z3,z5,z6])],[(0,[z10,z0,z2,z3,z326,z6]),(0,[z10,z574,z2,z3,z5,z6]),(0,[z0,z2,z3,z916,z5,z6]),(0,[z0,z481,z2,z3,z6,z110]),(0,[z0,z2,z3,z130,z6,z178]),(0,[z28,z0,z3,z4,z5,z843]),(0,[z0,z2,z3,z748,z4,z32])],[(0,[z0,z2,z3,z4,z917,z6]),(0,[z0,z2,z3,z4,z918,z6]),(0,[z59,z0,z2,z5,z277,z6]),(0,[z59,z0,z2,z3,z326,z6]),(0,[z0,z860,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z448]),(0,[z0,z788,z3,z4,z5,z6]),(0,[z0,z2,z3,z919,z5,z6])]],
   [[(0,[z10,z588,z2,z3,z5,z6]),(0,[z0,z2,z3,z920,z5,z6]),(0,[z0,z2,z39,z4,z5,z6])],[(0,[z0,z266,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z921,z6]),(0,[z0,z2,z922,z4,z5,z6]),(0,[z0,z2,z3,z923,z5,z6]),(0,[z0,z924,z3,z4,z5,z6]),(0,[z0,z2,z3,z748,z4,z6])],[(0,[z0,z2,z3,z4,z925,z6]),(0,[z0,z2,z3,z926,z5,z6]),(0,[z0,z2,z3,z4,z5,z927]),(0,[z0,z2,z4,z5,z928,z6]),(0,[z0,z3,z4,z62,z719,z6])],[(0,[z0,z2,z929,z4,z5,z6]),(0,[z0,z2,z774,z4,z5,z6]),(0,[z67,z0,z310,z4,z5,z6]),(0,[z10,z0,z2,z3,z889,z6]),(1,[z2,z3,z744,z5,z6]),(0,[z59,z0,z2,z3,z45,z6]),(0,[z930,z0,z2,z3,z5,z6]),(0,[z0,z136,z3,z25,z5,z6]),(0,[z0,z310,z3,z4,z122,z6]),(0,[z931,z2,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z789])],[(0,[z0,z2,z3,z4,z932,z6]),(0,[z557,z0,z2,z396,z5,z6]),(0,[z0,z2,z3,z933,z4,z6]),(0,[z595,z0,z2,z261,z5,z6]),(0,[z59,z618,z2,z3,z5,z6]),(0,[z0,z36,z3,z4,z62,z6]),(0,[z0,z934,z2,z3,z5,z6]),(0,[z935,z0,z2,z3,z5,z6])],[(0,[z0,z936,z2,z3,z4,z6]),(0,[z0,z937,z3,z4,z5,z6])],[(0,[z0,z152,z2,z3,z5,z6]),(0,[z35,z0,z2,z4,z55,z6]),(0,[z0,z15,z2,z72,z5,z6]),(0,[z0,z2,z3,z158,z122,z6])],[(0,[z0,z938,z3,z4,z5,z6]),(0,[z0,z2,z939,z4,z5,z6]),(0,[z0,z42,z2,z3,z568,z5]),(0,[z0,z2,z3,z940,z5,z6]),(0,[z0,z156,z2,z3,z140,z4])]],
   [[(0,[z118,z50,z51,z4,z5,z6]),(0,[z0,z941,z2,z3,z4,z6]),(0,[z0,z2,z3,z5,z6,z942]),(0,[z10,z0,z2,z206,z5,z6]),(0,[z0,z2,z4,z5,z943,z6]),(0,[z0,z2,z3,z4,z725,z6])],[(0,[z0,z2,z233,z3,z4,z5]),(0,[z0,z944,z3,z4,z5,z6]),(0,[z10,z0,z2,z3,z5,z236]),(0,[z59,z0,z3,z5,z6,z102]),(0,[z0,z945,z2,z4,z5,z6]),(0,[z0,z204,z3,z82,z5,z6]),(0,[z0,z2,z3,z703,z6,z110]),(0,[z0,z2,z3,z158,z714,z6]),(0,[z0,z2,z946,z4,z5,z6])],[(0,[z0,z2,z947,z3,z4,z5]),(0,[z10,z0,z17,z2,z5,z18]),(0,[z59,z0,z2,z3,z948,z6]),(0,[z0,z949,z2,z3,z5,z6])],[(0,[z0,z950,z3,z4,z5,z6]),(0,[z59,z0,z133,z69,z5,z6]),(0,[z59,z0,z17,z2,z5,z18]),(0,[z0,z2,z3,z7,z242,z6]),(0,[z0,z2,z3,z951,z5,z6])],[(0,[z0,z2,z3,z4,z5,z952]),(0,[z0,z2,z3,z953,z5,z6]),(0,[z59,z628,z2,z3,z5,z6]),(0,[z12,z2,z3,z7,z5,z8])],[(0,[z0,z2,z3,z5,z6,z954]),(0,[z368,z0,z2,z3,z79,z6])],[(0,[z0,z255,z2,z233,z3,z4]),(0,[z0,z2,z3,z4,z955,z6])],[(0,[z0,z2,z3,z4,z5,z956]),(0,[z10,z0,z2,z3,z5,z448]),(0,[z0,z2,z3,z322,z5,z6]),(0,[z0,z2,z3,z16,z6,z458]),(0,[z0,z2,z3,z91,z122,z6]),(0,[z0,z2,z957,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z958,z6]),(0,[z0,z2,z3,z158,z496,z6]),(0,[z362,z0,z2,z3,z5,z383]),(0,[z0,z204,z3,z5,z6,z241]),(0,[z0,z631,z2,z3,z6,z110]),(0,[z0,z2,z3,z644,z6,z110]),(1,[z0,z2,z3,z748,z4])],[(0,[z0,z2,z3,z959,z5,z6]),(0,[z0,z500,z2,z4,z68,z6])],[(0,[z0,z50,z2,z4,z5,z6]),(0,[z0,z350,z77,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z960]),(0,[z59,z0,z937,z3,z5,z6]),(0,[z0,z2,z4,z31,z55,z32])],[(0,[z59,z118,z51,z3,z5,z6]),(0,[z0,z3,z4,z961,z5,z6]),(0,[z10,z470,z2,z3,z5,z6]),(0,[z10,z0,z36,z3,z62,z6]),(0,[z2,z3,z744,z297,z5,z6]),(0,[z59,z0,z2,z3,z6,z458]),(0,[z0,z2,z3,z4,z962,z6])],[(0,[z10,z0,z2,z3,z932,z6]),(0,[z235,z0,z3,z4,z5,z18]),(0,[z0,z2,z3,z963,z5,z6]),(0,[z0,z3,z4,z964,z5,z6])],[(0,[z0,z2,z3,z4,z965,z6]),(0,[z0,z2,z3,z122,z714,z6])],[(0,[z337,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z5,z966,z6]),(0,[z0,z4,z5,z277,z6,z102]),(0,[z0,z2,z38,z4,z5,z92])],[(0,[z57,z0,z585,z4,z5,z6]),(0,[z10,z0,z2,z5,z55,z6]),(0,[z967,z0,z2,z3,z5,z6]),(0,[z0,z968,z2,z3,z5,z6]),(0,[z0,z310,z3,z4,z61,z6]),(0,[z0,z2,z3,z4,z6,z969])]],
   [[(0,[z0,z2,z3,z4,z5,z6]),(0,[z67,z2,z43,z4,z330,z6]),(0,[z970,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z971]),(0,[z0,z972,z2,z4,z5,z6]),(0,[z0,z2,z3,z973,z5,z6]),(0,[z0,z2,z974,z3,z4,z5])],[(0,[z118,z77,z51,z3,z5,z6]),(0,[z975,z2,z3,z4,z5,z6])],[(0,[z976,z0,z2,z3,z5,z6]),(0,[z53,z512,z2,z4,z26,z6]),(0,[z53,z2,z3,z425,z26,z6]),(0,[z57,z0,z860,z4,z5,z6]),(0,[z0,z2,z3,z773,z5,z6])],[(0,[z0,z2,z3,z977,z5,z6]),(0,[z0,z978,z3,z4,z5,z6]),(0,[z0,z2,z3,z979,z5,z6]),(0,[z0,z2,z4,z242,z277,z6]),(0,[z0,z2,z3,z4,z980,z6]),(0,[z0,z173,z2,z3,z6,z110])],[(0,[z2,z746,z3,z4,z5,z6]),(0,[z0,z2,z3,z140,z4,z343]),(0,[z0,z133,z671,z4,z5,z6]),(0,[z0,z2,z3,z724,z5,z6]),(0,[z0,z2,z3,z981,z5,z6])],[(0,[z0,z2,z3,z982,z4,z5]),(0,[z0,z2,z3,z983,z5,z6]),(0,[z59,z0,z2,z3,z984,z6]),(0,[z0,z244,z2,z261,z5,z6]),(0,[z0,z2,z3,z5,z6,z985])],[(0,[z986,z2,z3,z4,z5,z6]),(0,[z0,z2,z987,z4,z5,z6]),(0,[z0,z988,z2,z4,z5,z6])]],
   [[(0,[z56,z10,z2,z182,z5,z6]),(0,[z10,z0,z2,z3,z958,z6]),(0,[z59,z0,z11,z2,z130,z6]),(0,[z989,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z990])],[(0,[z0,z80,z2,z3,z5,z6]),(0,[z0,z2,z991,z4,z5,z6]),(0,[z0,z2,z3,z406,z326,z6]),(0,[z0,z121,z3,z4,z88,z6]),(0,[z0,z309,z2,z3,z6,z110])],[(0,[z0,z2,z3,z4,z992,z6]),(0,[z0,z993,z3,z4,z5,z6])],[(0,[z0,z2,z3,z994,z5,z6]),(0,[z995,z0,z2,z3,z5,z6]),(0,[z0,z512,z2,z5,z6,z37]),(0,[z0,z3,z4,z5,z6,z996]),(0,[z0,z2,z3,z748,z4,z5])],[(0,[z0,z2,z3,z997,z5,z6]),(0,[z0,z2,z3,z4,z5,z887]),(0,[z0,z2,z773,z72,z5,z6])],[(0,[z0,z2,z3,z4,z5,z998]),(0,[z10,z0,z2,z3,z44,z6]),(0,[z2,z3,z744,z4,z5,z6]),(0,[z0,z2,z3,z79,z6,z110]),(0,[z400,z0,z2,z4,z5,z18]),(0,[z999,z0,z2,z4,z5,z6])],[(0,[z0,z255,z77,z2,z3,z6]),(0,[z59,z0,z2,z3,z44,z6])],[(0,[z1000,z0,z2,z3,z5,z6]),(0,[z1001,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z748,z4,z31])]],
   [[(0,[z10,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z1002]),(0,[z0,z2,z3,z4,z1003,z6]),(0,[z35,z0,z2,z4,z259,z6]),(0,[z0,z157,z129,z3,z4,z5])],[(0,[z0,z77,z2,z233,z3,z5]),(0,[z395,z0,z522,z3,z5,z6]),(0,[z10,z0,z1004,z3,z5,z6]),(0,[z235,z0,z3,z45,z4,z6]),(0,[z0,z2,z3,z89,z61,z6]),(0,[z0,z2,z3,z68,z6,z178])],[(0,[z0,z2,z4,z1005,z5,z6]),(0,[z0,z2,z4,z725,z68,z6])],[(0,[z0,z2,z3,z4,z1006,z6]),(0,[z59,z403,z2,z3,z5,z6]),(0,[z12,z442,z2,z3,z4,z5]),(0,[z0,z2,z45,z4,z277,z6])],[(0,[z0,z1007,z2,z3,z5,z6]),(0,[z323,z0,z2,z3,z5,z253]),(0,[z0,z1008,z2,z3,z5,z6]),(0,[z0,z2,z4,z5,z1009,z6]),(0,[z0,z2,z3,z4,z1010,z6])],[(0,[z0,z2,z1011,z4,z5,z6]),(0,[z0,z2,z4,z1012,z5,z6]),(0,[z0,z1013,z2,z3,z5,z6]),(0,[z0,z2,z3,z1014,z5,z6]),(0,[z0,z2,z190,z5,z55,z6])],[(0,[z1015,z0,z2,z3,z5,z6]),(1,[z0,z860,z4,z5,z6]),(0,[z0,z2,z3,z1016,z5,z6])],[(0,[z0,z2,z3,z1017,z5,z6]),(0,[z0,z2,z3,z84,z5,z171]),(0,[z0,z3,z7,z5,z6,z102])]],
   [[(0,[z0,z204,z285,z3,z5,z6]),(0,[z0,z2,z3,z4,z326,z6]),(0,[z0,z3,z82,z724,z5,z6]),(0,[z1018,z0,z2,z3,z5,z6])],[(0,[z0,z350,z255,z2,z4,z6]),(0,[z0,z1019,z2,z4,z5,z6]),(0,[z10,z2,z3,z5,z313,z6]),(0,[z0,z3,z4,z5,z6,z1020]),(0,[z28,z0,z154,z3,z4,z5]),(0,[z0,z143,z2,z45,z4,z6]),(0,[z0,z2,z3,z1021,z5,z6]),(0,[z0,z310,z3,z4,z6,z110]),(0,[z0,z2,z3,z1022,z5,z6])],[(0,[z0,z255,z50,z2,z4,z6]),(0,[z12,z10,z2,z3,z5,z8]),(0,[z0,z310,z3,z4,z63,z6])],[(0,[z0,z2,z3,z1023,z5,z6]),(0,[z10,z2,z3,z256,z5,z6]),(0,[z0,z2,z4,z5,z1024,z6]),(0,[z53,z2,z3,z4,z766,z6]),(0,[z53,z2,z3,z26,z6,z37])],[(0,[z0,z1025,z2,z4,z5,z6]),(0,[z53,z2,z4,z26,z259,z6])],[(0,[z0,z1026,z2,z4,z5,z6])],[(0,[z0,z2,z3,z421,z44,z6]),(0,[z12,z3,z4,z5,z102,z8])],[(0,[z0,z2,z3,z4,z1027,z6]),(0,[z59,z0,z121,z3,z63,z6]),(0,[z0,z2,z3,z4,z1028,z6]),(0,[z0,z120,z3,z25,z5,z6]),(0,[z0,z36,z3,z62,z6,z178])]],
   [[(0,[z0,z1029,z2,z3,z4,z5]),(0,[z0,z2,z3,z1030,z5,z6]),(0,[z53,z222,z2,z3,z4,z6]),(0,[z0,z1031,z3,z4,z5,z6])],[(0,[z0,z2,z3,z421,z5,z6]),(0,[z10,z0,z2,z5,z259,z6]),(0,[z0,z2,z3,z4,z1032,z6])],[(0,[z0,z3,z4,z5,z6,z102]),(0,[z59,z0,z2,z3,z330,z6]),(0,[z0,z2,z3,z90,z242,z6]),(0,[z0,z2,z4,z5,z1033,z6]),(0,[z1034,z0,z2,z3,z5,z6]),(0,[z0,z11,z2,z4,z41,z6]),(0,[z0,z2,z144,z4,z5,z92])],[(0,[z78,z10,z119,z3,z5,z6]),(0,[z583,z0,z2,z3,z5,z60]),(0,[z12,z2,z3,z90,z5,z8]),(0,[z235,z0,z3,z4,z5,z92]),(0,[z0,z2,z3,z72,z6,z458]),(1,[z0,z2,z4,z725,z6])],[(0,[z59,z0,z1035,z2,z3,z6]),(0,[z0,z2,z3,z4,z948,z6]),(0,[z0,z1036,z2,z3,z5,z6])],[(0,[z0,z2,z3,z1037,z5,z6]),(0,[z59,z0,z2,z5,z6,z134]),(0,[z35,z2,z3,z4,z432,z6])],[(0,[z78,z746,z3,z4,z5,z6]),(0,[z10,z2,z3,z5,z6,z347]),(0,[z0,z2,z4,z5,z6,z134])],[(0,[z0,z350,z266,z2,z4,z6]),(0,[z0,z2,z3,z1038,z5,z6]),(0,[z59,z0,z846,z3,z5,z6]),(0,[z0,z860,z2,z4,z5,z6])]],
   [[(0,[z67,z0,z2,z4,z61,z6]),(0,[z10,z0,z2,z5,z277,z6]),(0,[z0,z2,z3,z5,z6,z366]),(0,[z0,z1039,z3,z4,z5,z6]),(0,[z0,z2,z3,z1040,z5,z6]),(0,[z0,z2,z3,z5,z6,z1041])],[(0,[z0,z2,z3,z4,z5,z1042]),(0,[z235,z0,z3,z7,z5,z6]),(0,[z0,z2,z3,z4,z5,z1043]),(0,[z1044,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1045]),(0,[z0,z2,z3,z1046,z5,z6]),(0,[z10,z0,z2,z3,z5,z543]),(0,[z10,z547,z2,z3,z5,z6])],[(0,[z0,z2,z3,z213,z5,z6]),(0,[z0,z2,z3,z4,z1047,z6]),(0,[z59,z0,z2,z3,z5,z543]),(0,[z0,z143,z2,z4,z5,z92]),(0,[z0,z1048,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1049]),(0,[z0,z310,z144,z4,z5,z6]),(0,[z0,z2,z3,z1050,z5,z6]),(0,[z0,z2,z3,z140,z748,z4])],[(0,[z0,z512,z2,z4,z5,z6]),(0,[z0,z2,z3,z425,z5,z6]),(0,[z235,z0,z143,z4,z5,z6])],[(0,[z118,z10,z51,z3,z5,z6]),(0,[z118,z442,z3,z4,z5,z6]),(0,[z337,z0,z255,z2,z3,z4]),(0,[z10,z0,z2,z3,z45,z6]),(0,[z0,z2,z3,z4,z6,z458])],[(0,[z0,z17,z2,z4,z5,z18])],[(0,[z0,z3,z4,z5,z6,z1051]),(0,[z0,z2,z3,z360,z330,z6]),(0,[z10,z0,z2,z3,z1027,z6]),(0,[z0,z2,z3,z16,z64,z6])]],
   [[(0,[z10,z48,z2,z3,z5,z283])],[(0,[z59,z0,z2,z3,z5,z1052]),(0,[z59,z48,z2,z3,z5,z283]),(0,[z235,z0,z3,z4,z242,z6]),(0,[z0,z143,z2,z7,z5,z6]),(0,[z0,z1053,z2,z3,z5,z6])],[(0,[z0,z2,z3,z1054,z5,z6]),(0,[z0,z133,z2,z4,z5,z448]),(0,[z563,z0,z331,z3,z5,z6]),(0,[z214,z0,z2,z3,z480,z6]),(0,[z0,z2,z3,z5,z60,z85]),(0,[z0,z2,z3,z816,z5,z6])],[(0,[z0,z232,z266,z2,z3,z6]),(0,[z10,z0,z3,z5,z6,z102]),(0,[z59,z0,z2,z3,z64,z6]),(0,[z0,z2,z1055,z4,z5,z6])],[(0,[z0,z2,z3,z406,z5,z6]),(0,[z0,z441,z2,z4,z130,z6])],[(0,[z10,z0,z133,z69,z5,z6]),(0,[z1056,z0,z2,z3,z5,z6])],[(0,[z0,z2,z1057,z3,z4,z5]),(0,[z0,z1058,z2,z4,z5,z6]),(0,[z0,z3,z4,z5,z843,z83]),(0,[z0,z1059,z2,z3,z5,z6]),(1,[z0,z2,z773,z5,z6]),(0,[z1060,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z1061,z6]),(0,[z0,z2,z3,z4,z1062,z6]),(0,[z0,z2,z3,z166,z68,z6])]],
   [[(0,[z59,z0,z143,z2,z5,z6]),(0,[z0,z2,z3,z4,z984,z6]),(0,[z0,z2,z3,z5,z6,z1063]),(0,[z0,z2,z3,z45,z7,z6])],[(0,[z59,z0,z310,z3,z5,z6]),(0,[z0,z17,z2,z4,z5,z789])],[(0,[z118,z337,z0,z3,z4,z5]),(0,[z0,z2,z3,z1064,z5,z6]),(0,[z0,z2,z3,z1065,z5,z6]),(0,[z59,z2,z3,z565,z5,z6]),(0,[z12,z143,z2,z4,z5,z8]),(1,[z0,z3,z724,z5,z6]),(0,[z0,z2,z538,z4,z5,z92]),(0,[z0,z2,z3,z4,z816,z5])],[(0,[z337,z0,z266,z2,z3,z4]),(0,[z0,z2,z4,z5,z6,z1066])],[(0,[z0,z2,z3,z45,z4,z6]),(0,[z0,z121,z3,z4,z61,z6]),(0,[z0,z2,z3,z4,z5,z1067])],[(0,[z0,z2,z3,z1068,z5,z6]),(0,[z0,z2,z3,z5,z6,z1069]),(0,[z10,z2,z3,z297,z5,z6]),(0,[z10,z0,z2,z3,z6,z458]),(0,[z0,z2,z3,z190,z5,z6])],[(0,[z56,z2,z182,z4,z5,z24]),(0,[z0,z1070,z2,z4,z5,z6]),(0,[z0,z2,z90,z5,z277,z6]),(0,[z0,z2,z3,z4,z1071,z6]),(0,[z0,z1072,z3,z4,z5,z6])],[(0,[z12,z2,z3,z4,z242,z8]),(0,[z0,z2,z3,z1073,z5,z6]),(0,[z0,z2,z3,z4,z1074,z6]),(0,[z0,z2,z206,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z44,z6]),(0,[z0,z120,z3,z724,z5,z6]),(0,[z0,z2,z3,z4,z1075,z6])],[(0,[z2,z3,z774,z4,z5,z6]),(0,[z0,z2,z3,z1076,z5,z6]),(0,[z59,z0,z2,z3,z135,z6]),(0,[z0,z2,z3,z1077,z5,z6]),(0,[z0,z2,z144,z4,z5,z224]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z1079,z6])],[(0,[z0,z2,z3,z1080,z5,z6]),(0,[z0,z1035,z2,z3,z4,z6]),(0,[z0,z133,z69,z4,z61,z6])],[(0,[z0,z2,z4,z5,z1081,z6])],[(0,[z67,z2,z43,z360,z5,z6]),(0,[z0,z2,z5,z259,z6,z37]),(1,[z2,z3,z4,z5,z775]),(0,[z12,z2,z4,z5,z277,z8]),(0,[z0,z2,z3,z1082,z5,z6]),(0,[z0,z244,z2,z773,z5,z6])],[(1,[z746,z3,z4,z5,z6])],[(0,[z59,z0,z350,z2,z5,z6]),(0,[z0,z266,z2,z233,z3,z4]),(0,[z0,z2,z4,z5,z1083,z6]),(0,[z0,z2,z1084,z4,z5,z6]),(0,[z10,z0,z978,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1085]),(0,[z0,z133,z69,z89,z5,z6]),(0,[z2,z3,z4,z5,z6,z1086])],[(0,[z0,z2,z3,z267,z5,z6]),(0,[z0,z350,z2,z233,z4,z5]),(0,[z35,z0,z310,z3,z4,z6]),(0,[z0,z143,z2,z4,z5,z18])]],
   [[(0,[z0,z2,z3,z1087,z5,z6]),(0,[z0,z1088,z2,z3,z5,z6]),(0,[z2,z3,z126,z744,z5,z6]),(0,[z0,z1089,z3,z4,z5,z6]),(0,[z0,z2,z3,z1090,z5,z6]),(0,[z0,z46,z2,z3,z714,z6])],[(0,[z0,z2,z1091,z4,z5,z6]),(0,[z0,z2,z144,z4,z5,z789])],[(0,[z119,z746,z3,z4,z5,z6]),(0,[z0,z2,z3,z1092,z5,z6]),(0,[z57,z0,z2,z4,z5,z448]),(0,[z0,z2,z3,z4,z1093,z6]),(0,[z0,z2,z3,z1094,z5,z6]),(0,[z10,z0,z11,z2,z130,z6]),(0,[z0,z2,z904,z4,z5,z6]),(0,[z59,z2,z3,z602,z5,z6]),(0,[z0,z1095,z3,z4,z5,z6])],[(0,[z35,z10,z2,z3,z96,z6])],[(0,[z118,z255,z51,z3,z4,z6]),(0,[z10,z0,z3,z646,z5,z6]),(0,[z0,z2,z3,z4,z766,z6]),(0,[z0,z2,z3,z1096,z5,z6]),(0,[z0,z2,z4,z5,z6,z789])],[(0,[z0,z2,z3,z1097,z5,z6]),(0,[z59,z0,z3,z646,z5,z6]),(0,[z0,z1098,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z789,z18])],[(0,[z0,z2,z3,z4,z1099,z6]),(0,[z0,z2,z1100,z4,z5,z6]),(0,[z0,z2,z3,z1101,z5,z6]),(0,[z0,z244,z2,z16,z5,z6])],[(0,[z118,z233,z51,z3,z4,z5]),(0,[z0,z77,z2,z3,z5,z6]),(0,[z0,z2,z3,z1102,z5,z6]),(1,[z2,z774,z4,z5,z6]),(0,[z0,z1103,z2,z3,z5,z6]),(0,[z0,z1104,z3,z4,z5,z6]),(0,[z0,z1105,z2,z4,z5,z6]),(0,[z0,z1106,z3,z4,z5,z6]),(0,[z0,z204,z3,z724,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z1107]),(0,[z0,z132,z2,z3,z5,z6]),(0,[z0,z2,z3,z650,z122,z6]),(0,[z1108,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z1109,z6]),(0,[z53,z10,z2,z3,z26,z6]),(0,[z0,z2,z3,z4,z31,z215])],[(0,[z0,z2,z3,z1110,z5,z6]),(0,[z0,z121,z2,z3,z6,z178]),(0,[z0,z121,z3,z4,z719,z6]),(0,[z0,z310,z3,z4,z62,z6]),(0,[z0,z2,z3,z5,z6,z1111])],[(0,[z0,z232,z2,z233,z3,z5]),(0,[z0,z2,z3,z4,z6,z1112]),(0,[z56,z2,z774,z4,z5,z6]),(0,[z10,z0,z2,z1113,z5,z6]),(0,[z0,z2,z3,z1114,z5,z6]),(0,[z0,z15,z2,z72,z64,z6])],[(0,[z0,z2,z3,z4,z330,z6]),(0,[z59,z0,z993,z3,z5,z6]),(0,[z0,z860,z133,z4,z5,z6]),(0,[z57,z0,z114,z4,z5,z236]),(0,[z0,z2,z1115,z4,z5,z6])],[(0,[z0,z232,z50,z2,z5,z6]),(0,[z605,z10,z2,z3,z5,z6]),(0,[z10,z442,z2,z3,z5,z6]),(0,[z0,z2,z3,z1116,z5,z6])],[(0,[z0,z2,z3,z201,z5,z383]),(0,[z0,z1117,z2,z4,z5,z6])],[(0,[z0,z2,z3,z4,z1118,z6]),(0,[z48,z2,z3,z5,z283,z366]),(0,[z0,z2,z1119,z4,z5,z6]),(0,[z0,z2,z3,z158,z551,z6])]],
   [[(0,[z0,z2,z3,z1120,z5,z6]),(0,[z0,z1121,z3,z4,z5,z6]),(0,[z0,z2,z3,z1122,z5,z6]),(0,[z0,z512,z2,z425,z5,z6]),(0,[z235,z0,z3,z90,z5,z6]),(0,[z1123,z0,z2,z3,z5,z6])],[(0,[z2,z43,z774,z4,z5,z6]),(0,[z0,z2,z3,z4,z1124,z6]),(0,[z0,z2,z3,z166,z130,z6]),(0,[z0,z11,z2,z4,z725,z6])],[(0,[z0,z2,z3,z5,z1125,z6]),(0,[z0,z2,z3,z4,z6,z1126])],[],[(0,[z78,z119,z3,z213,z5,z6])],[(0,[z0,z2,z3,z1127,z5,z6]),(0,[z0,z2,z423,z72,z5,z6]),(0,[z0,z2,z3,z4,z5,z543])],[(0,[z0,z2,z396,z16,z5,z6]),(0,[z0,z2,z3,z1128,z5,z6]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1130,z5,z6])],[(0,[z10,z459,z2,z3,z5,z6]),(0,[z58,z0,z285,z3,z5,z6]),(0,[z0,z800,z2,z3,z4,z6]),(0,[z0,z1131,z2,z4,z5,z6]),(0,[z1132,z2,z3,z4,z5,z6]),(0,[z0,z1133,z3,z4,z5,z6]),(1,[z0,z2,z3,z816,z5])]],
   [[(0,[z10,z2,z3,z5,z494,z6]),(0,[z59,z435,z2,z3,z5,z6]),(0,[z0,z143,z2,z90,z5,z6]),(0,[z0,z114,z4,z5,z345,z6]),(0,[z0,z204,z3,z82,z115,z6]),(0,[z0,z2,z3,z1134,z5,z6])],[(0,[z0,z11,z2,z4,z566,z6]),(0,[z10,z0,z121,z3,z63,z6]),(0,[z59,z198,z2,z3,z5,z6]),(0,[z0,z15,z2,z72,z135,z6])],[(0,[z59,z0,z255,z2,z3,z6]),(0,[z0,z1004,z3,z4,z5,z6]),(0,[z0,z2,z3,z201,z816,z5])],[(0,[z0,z2,z3,z4,z5,z1052])],[(0,[z78,z3,z4,z5,z6,z492]),(0,[z10,z0,z2,z3,z330,z6]),(0,[z35,z2,z3,z165,z96,z6]),(0,[z0,z1135,z2,z3,z5,z6])],[(0,[z0,z133,z2,z4,z5,z543]),(0,[z0,z1136,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z64,z6]),(0,[z0,z2,z3,z84,z5,z85])],[(0,[z0,z1137,z2,z3,z5,z6]),(0,[z0,z1138,z2,z3,z5,z6]),(0,[z56,z302,z2,z4,z5,z6]),(0,[z59,z2,z3,z5,z6,z656]),(0,[z0,z2,z3,z4,z1139,z6]),(0,[z0,z1140,z2,z3,z5,z6]),(0,[z1141,z0,z2,z3,z5,z6])],[(0,[z678,z0,z2,z4,z68,z6]),(0,[z0,z2,z3,z1142,z5,z6]),(0,[z0,z2,z1143,z3,z5,z6]),(0,[z10,z0,z2,z5,z6,z134]),(0,[z0,z204,z2,z3,z6,z458]),(0,[z0,z673,z3,z82,z5,z6]),(0,[z0,z1144,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z1145,z5]),(0,[z0,z2,z3,z5,z6,z1146]),(0,[z1147,z2,z3,z4,z5,z6])],[(0,[z10,z2,z3,z456,z5,z6]),(0,[z59,z391,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z1148,z6]),(0,[z0,z2,z3,z4,z1149,z6])],[(0,[z0,z266,z50,z2,z4,z6]),(0,[z0,z2,z3,z5,z6,z1150]),(0,[z221,z10,z2,z3,z5,z6]),(0,[z0,z2,z3,z1151,z5,z6]),(0,[z705,z2,z3,z4,z5,z283]),(0,[z0,z2,z3,z4,z1152,z6]),(0,[z0,z2,z3,z4,z5,z1153]),(0,[z0,z29,z2,z4,z5,z18])],[(0,[z48,z389,z2,z3,z5,z283])],[(0,[z0,z157,z2,z4,z5,z134])],[(0,[z59,z337,z0,z2,z3,z5]),(0,[z0,z2,z1154,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z723]),(0,[z0,z2,z3,z4,z1155,z6]),(0,[z59,z0,z2,z3,z242,z6])],[(0,[z59,z53,z2,z3,z26,z6]),(0,[z0,z141,z3,z25,z5,z6]),(0,[z2,z3,z4,z766,z5,z6])],[(0,[z0,z2,z3,z1156,z5,z6]),(0,[z10,z0,z938,z3,z5,z6]),(0,[z59,z0,z1106,z3,z5,z6]),(0,[z59,z57,z0,z114,z5,z6]),(0,[z0,z2,z3,z4,z1157,z6]),(0,[z28,z0,z2,z4,z5,z134])]],
   [[(0,[z59,z0,z266,z2,z3,z6]),(0,[z0,z2,z1158,z4,z5,z6]),(0,[z35,z2,z3,z4,z700,z6]),(0,[z2,z3,z4,z5,z6,z1159])],[(0,[z0,z1160,z3,z4,z5,z6]),(0,[z59,z0,z2,z3,z5,z24]),(0,[z59,z0,z2,z3,z31,z32]),(0,[z0,z3,z4,z5,z6,z1161])],[(0,[z118,z350,z51,z4,z5,z6]),(0,[z0,z2,z3,z4,z1162,z6]),(0,[z2,z3,z4,z5,z6,z1163])],[(0,[z337,z0,z77,z2,z3,z5]),(0,[z0,z2,z1113,z4,z5,z6]),(0,[z53,z0,z2,z4,z55,z6]),(0,[z57,z0,z114,z4,z5,z6]),(0,[z1164,z0,z2,z3,z5,z6]),(0,[z0,z1165,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z135,z6]),(0,[z0,z46,z2,z3,z6,z110]),(0,[z0,z2,z3,z84,z816,z5])],[(0,[z78,z119,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z68,z448]),(0,[z10,z532,z2,z3,z5,z6]),(0,[z162,z0,z2,z423,z5,z6]),(0,[z0,z2,z3,z1166,z5,z6]),(0,[z28,z0,z3,z4,z5,z632]),(0,[z0,z100,z2,z4,z68,z6])],[(0,[z0,z255,z232,z2,z3,z6]),(0,[z0,z2,z3,z421,z330,z6]),(0,[z185,z10,z2,z3,z5,z6]),(0,[z10,z0,z2,z3,z64,z6])],[(0,[z337,z0,z350,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z1167]),(0,[z59,z0,z2,z3,z61,z6]),(0,[z0,z1168,z2,z4,z5,z6]),(0,[z0,z860,z69,z4,z5,z6])],[(0,[z56,z0,z2,z4,z44,z6]),(0,[z0,z2,z3,z1169,z5,z6]),(0,[z235,z10,z0,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z1170]),(0,[z0,z2,z3,z4,z5,z1171]),(0,[z0,z2,z3,z5,z151,z85])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 532) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 532).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1067).take 136) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1203)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [532, 535, 136] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 124).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [124, 132] = true :=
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

end PEqualNP.Outside.L_meta_87751

theorem PEqualNP.Outside.L_meta_87751 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87751.solve