import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85739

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
  Nat.testBit (4008241376 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x80c58bc3070dc360#64 ++ 0x04062c5e18386e1b#64 ++ 0xa1cf9fc73f1fc7f7#64 ++ 0xbd0e7cfe39f8fe3f#64 : BitVec 256),
   (0x0e12a5d85162d8a0#64 ++ 0x8870952ec28b16c5#64 ++ 0xde33e7f8d1e3f8fb#64 ++ 0xfef19f3fc68f1fc7#64 : BitVec 256),
   (0x6028506da1b46d01#64 ++ 0x130142836d0da368#64 ++ 0xe03c78ffe1fc7f1d#64 ++ 0xdf01e3c7ff0fe3f8#64 : BitVec 256),
   (0x77407e00fa0036c8#64 ++ 0x23ba03f007d001b6#64 ++ 0x7fc07f00fe007fff#64 ++ 0xebfe03f807f003ff#64 : BitVec 256),
   (0x7bbf0000fcdb0004#64 ++ 0x43ddf80007e6d800#64 ++ 0xffff8000ffff8001#64 ++ 0xf7fffc0007fffc00#64 : BitVec 256),
   (0x7dffffb600000002#64 ++ 0x7beffffdb0000000#64 ++ 0x7fffffff00000001#64 ++ 0x7bfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z1 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z2 : W := mkw 0x71ad0000ac990004 0x438d68000564c800 0x21cc00002e1c0000 0x010e60000170e000

def z3 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z4 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z5 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7fffffff00000001 0x7bfffffff8000000

def z6 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z7 : W := mkw 0x17402e00fa0036c8 0x20ba017007d001b6 0x1fc00700fe007ffe 0xa0fe003807f003ff

def z8 : W := mkw 0x6028502400000000 0x1301428120000000 0x603c78ff00000001 0x5b01e3c7f8000000

def z9 : W := mkw 0x1fd7afda5162d8a2 0xe8febd7ed28b16c5 0xdff3e7f8d1e3f8fb 0xfeff9f3fc68f1fc7

def z10 : W := mkw 0x020000005c4b0004 0x0010000002e25800 0x000000001e038000 0x0000000000f01c00

def z11 : W := mkw 0x0600240050001080 0x0030012002800084 0x5e006700d00078fb 0xeaf00338068003c7

def z12 : W := mkw 0x7f52ffd8fb62fee8 0xabfa97fec7db17f7 0xfff3fff8ffe3ffff 0xffff9fffc7ff1fff

def z13 : W := mkw 0x0400a5d80120d8a0 0x8820052ec00906c5 0x000067f8000078fa 0x0800033fc00003c7

def z14 : W := mkw 0x6e3af5fcf1f2fca1 0x9b71d7afe78f97e5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z15 : W := mkw 0x0cffffb600000002 0x7867fffdb0000000 0x003fffff00000000 0x1801fffff8000000

def z16 : W := mkw 0x6000506da1246d01 0x130002836d092368 0x600078ffe0007f1d 0xcb0003c7ff0003f8

def z17 : W := mkw 0x00400a0002000240 0x0002005000100012 0x21c01f003e0047f7 0xa90e00f801f0023f

def z18 : W := mkw 0x77007400f8003488 0x23b803a007c001a4 0x5e006000c0003808 0x42f00300060001c0

def z19 : W := mkw 0x081281d80162c820 0x8840940ec00b1641 0x803380f801e38000 0x14019c07c00f1c00

def z20 : W := mkw 0x0400241800201880 0x88200120c00100c4 0x0000603800003808 0x00000301c00001c0

def z21 : W := mkw 0x77407e0050001080 0x23ba03f002800084 0x7fc07f00d00078fb 0xebfe03f8068003c7

def z22 : W := mkw 0x62280000fcdb0004 0x0311400007e6d800 0xe03c0000ffff8001 0xd701e00007fffc00

def z23 : W := mkw 0x73000000fcdb0004 0x0398000007e6d800 0xffc00000ffff8001 0xe7fe000007fffc00

def z24 : W := mkw 0x0400a5d80120d8a0 0x8820052ec00906c5 0x8003e7f81103f8fb 0xbc001f3fc0881fc7

def z25 : W := mkw 0x0000004801204800 0x0000000240090240 0xc03060f8c1e07819 0xde018307c60f03c0

def z26 : W := mkw 0x60285025a0942501 0x130142812d04a128 0x200c1807201c0704 0x010060c03900e038

def z27 : W := mkw 0x000081c10104c120 0x0000040e08082609 0xa00f9fc7311fc7f7 0xbd007cfe3988fe3f

def z28 : W := mkw 0x0000000100040100 0x0000000008002008 0x200c1807201c0704 0x010060c03900e038

def z29 : W := mkw 0x0400a59000000000 0x0820052c80000000 0x000067f800000000 0x0800033fc0000000

def z30 : W := mkw 0x0028006d01b44901 0x10014003680da248 0x803c00ff01fc0000 0x1401e007f80fe000

def z31 : W := mkw 0x17402e005a0012c8 0x20ba017002d00096 0x1fc007001e0000e2 0x20fe003800f00007

def z32 : W := mkw 0x9dd7afd3070dc362 0x6ceebd7e98386e1b 0xbfcf9fc73f1fc7f7 0xbdfe7cfe39f8fe3f

def z33 : W := mkw 0x0600a5d85120d8a0 0x8830052ec28906c5 0x5e0067f8d00078fb 0xeaf0033fc68003c7

def z34 : W := mkw 0x6028506d01246d01 0x1301428368092368 0x603c78ff00007f1d 0x5b01e3c7f80003f8

def z35 : W := mkw 0x7b3a0000fcdb0004 0x43d9d00007e6d800 0xde300000ffff8000 0xc6f1800007fffc00

def z36 : W := mkw 0x0000004001004000 0x0000000200080200 0x800000c001004011 0x9c00000600080200

def z37 : W := mkw 0x77407e6dfb247fc9 0x33ba03f36fd923fe 0x7fc07ffffe007fff 0xebfe03fffff003ff

def z38 : W := mkw 0x7bbf00005c4b0004 0x43ddf80002e25800 0x7fff80001e038001 0x73fffc0000f01c00

def z39 : W := mkw 0x08bf81b600000002 0x5845fc0db0000000 0x003f80ff00000000 0x1001fc07f8000000

def z40 : W := mkw 0x1dd7af9200000002 0x68eebd7c90000000 0x1fc3870000000000 0x20fe1c3800000000

def z41 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x5ff3e73800000000 0x62ff9f39c0000000

def z42 : W := mkw 0x0ed7afda5162d8a0 0x8876bd7ed28b16c5 0xffffffffd1e3f8fb 0xfffffffffe8f1fc7

def z43 : W := mkw 0x6c3af5b400000000 0x1b61d7ada0000000 0x7e3fffff00000001 0x7bf1fffff8000000

def z44 : W := mkw 0x60280048a1b04800 0x03014002450d8240 0xe03c60f8e1fc7819 0xdf01e307c70fe3c0

def z45 : W := mkw 0x020000485162d8a0 0x80100002428b16c5 0x80000000d1e3f8fa 0x84000000068f1fc7

def z46 : W := mkw 0x7fffffb6fa0036ca 0x7bfffffdb7d001b6 0x7ffffffffe007fff 0xfbfffffffff003ff

def z47 : W := mkw 0x79bf0000a0900000 0x43cdf80005048000 0xffff8000e1fc0001 0xf7fffc00070fe000

def z48 : W := mkw 0x0a1281d85162d8a0 0x8850940ec28b16c5 0x803380f8d1e3f8fa 0x94019c07c68f1fc7

def z49 : W := mkw 0x7fffffb6fcdb0006 0x7bfffffdb7e6d800 0xffffffffffff8001 0xfffffffffffffc00

def z50 : W := mkw 0x7740ffc0fb00f6e8 0x23ba07fe07d807b7 0xffc3ffc0ff03ffff 0xfffe1ffe07f81fff

def z51 : W := mkw 0x02000000fcdb0004 0x0010000007e6d800 0x80000000ffff8000 0x8400000007fffc00

def z52 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000700100040f3 0xa800003800800207

def z53 : W := mkw 0x7f127418f8623c88 0xabf893a0c7c311e4 0x5e306038c0e03808 0x42f18301c60701c0

def z54 : W := mkw 0x808581c3050dc120 0x04042c0e18286e09 0x800f87c7111fc0f3 0xbc007c3e3888fe07

def z55 : W := mkw 0x793a000000000000 0x43c9d00000000000 0x5e30000000000000 0x42f1800000000000

def z56 : W := mkw 0x77c57e00fe0936c8 0x23be2bf007f049b6 0xffcfff00ff1fffff 0xfffe7ff807f8ffff

def z57 : W := mkw 0x71405a00aa002648 0x238a02d005500132 0x61c07800ee007f1d 0xcb0e03c0077003f8

def z58 : W := mkw 0x00c58b8200000000 0x00062c5c10000000 0x21cf9fc700000001 0x390e7cfe38000000

def z59 : W := mkw 0x7dffffb602000242 0x7beffffdb0100012 0x7fffffff3e0047f7 0xfbfffffff9f0023f

def z60 : W := mkw 0x7fbfa590fcdb90a4 0xcbfdfd2c87e6dc85 0xffff8700ffff80e3 0xf7fffc3807fffc07

def z61 : W := mkw 0x77007400f8003488 0x23b803a007c001a4 0x7e007800e0007f1d 0xcbf003c0070003f8

def z62 : W := mkw 0xfbff8b82fedb8264 0x47dffc5c17f6dc13 0xffff8700ffff80e3 0xf7fffc3807fffc07

def z63 : W := mkw 0x808581c3070dc360 0x04042c0e18386e1b 0x800f80c73f1fc7f6 0x94007c0639f8fe3f

def z64 : W := mkw 0x11c50a0200000002 0x608e285010000000 0x01c0000000000000 0x000e000000000000

def z65 : W := mkw 0x75687e2400000000 0x33ab43f120000000 0x7ffc7fff00000001 0x7bffe3fff8000000

def z66 : W := mkw 0x6028502400000000 0x1301428120000000 0x4030603800000000 0x42018301c0000000

def z67 : W := mkw 0x00000049a1b46d01 0x000000024d0da368 0x80000000e1fc7f1c 0x84000000070fe3f8

def z68 : W := mkw 0x1fd7af925a0012ca 0x68febd7c92d00096 0x1fc387001e0000e2 0x20fe1c3800f00007

def z69 : W := mkw 0x02000000f8003488 0x0010000007c001a4 0x00000000c0003808 0x00000000060001c0

def z70 : W := mkw 0x60eddbefa1b46d01 0x13076edf7d0da368 0xe1ffffffe1fc7f1d 0xff0fffffff0fe3f8

def z71 : W := mkw 0x7f7a7e34fa0036ca 0x7bfbd3f1a7d001b6 0x7ff07f38fe007fff 0xebff83f9c7f003ff

def z72 : W := mkw 0x80408b8202008260 0x0402045c10100413 0x00000700000000e2 0x0000003800000007

def z73 : W := mkw 0x1b970000fcdb0004 0x40dcb80007e6d800 0x9fc38000ffff8000 0xa4fe1c0007fffc00

def z74 : W := mkw 0x80408bc30304c360 0x0402045e1818261b 0x21c01fc73e0047f7 0xa90e00fe39f0023f

def z75 : W := mkw 0x0c52ffb600000002 0x386297fdb0000000 0x5e33ffff00000001 0x7af19ffff8000000

def z76 : W := mkw 0x77687e24fa0036c8 0x33bb43f127d001b6 0x7ffc7ffffe007fff 0xfbffe3fffff003ff

def z77 : W := mkw 0x75407e0000000000 0x23aa03f000000000 0x7fc07f0000000001 0x6bfe03f800000000

def z78 : W := mkw 0x0cbfa5b600000002 0x5865fd2db0000000 0x5e3fe7ff00000001 0x7af1ff3ff8000000

def z79 : W := mkw 0x73405a00fa002648 0x239a02d007d00132 0x7fc01800fe000705 0xe3fe00c007f00038

def z80 : W := mkw 0x60005000a0002400 0x0300028005000120 0x60007800e0007f1d 0xcb0003c0070003f8

def z81 : W := mkw 0x77687e6dfbb47fc9 0x33bb43f36fdda3fe 0xfffc7ffffffc7fff 0xffffe3ffffffe3ff

def z82 : W := mkw 0x7fffffb65a0012ca 0x7bfffffdb2d00096 0x7fffffff1e0000e3 0x7bfffffff8f00007

def z83 : W := mkw 0xfdffffffa7bdef63 0x7feffffffd3def7b 0xffffffffffffffff 0xffffffffffffffff

def z84 : W := mkw 0x7dbff5b600000002 0x7bedffadb0000000 0x5e3fe0ff00000000 0x52f1ff07f8000000

def z85 : W := mkw 0x7f3a2418f8f21884 0xcbf9d120c7c790c4 0x5e306038c0e03808 0x42f18301c60701c0

def z86 : W := mkw 0x0000004101044100 0x0000000208082208 0x000018c700004714 0x080000c638000238

def z87 : W := mkw 0x0440ffb600000002 0x382207fdb0000000 0x00007fff00000000 0x080003fff8000000

def z88 : W := mkw 0x79bf000000000000 0x43cdf80000000000 0x7fff800000000001 0x73fffc0000000000

def z89 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x21cc1fc72e1c47f6 0x090e60fe3970e23f

def z90 : W := mkw 0x0028002500940101 0x100140012804a008 0x000c0007001c0000 0x000060003800e000

def z91 : W := mkw 0x71405a00aa002648 0x238a02d005500132 0x21c018002e000704 0x010e00c001700038

def z92 : W := mkw 0x60005000a0002400 0x0300028005000120 0x40006000c0003808 0x42000300060001c0

def z93 : W := mkw 0xfbbf81c3fddfc124 0x47ddfc0e1feefe09 0xffff80c7ffff8001 0xf7fffc063ffffc00

def z94 : W := mkw 0x0e97a5d8556bd8a0 0x8874bd2ec2ab5ec5 0xffffe7f8fffff8fb 0xffffff3fc7ffffc7

def z95 : W := mkw 0x800000410304c360 0x040000020818261b 0x00000000000047f6 0x000000000000023f

def z96 : W := mkw 0x77407e41fb0477c8 0x23ba03f20fd823be 0xffcc7fc7ff1c7fff 0xfffe63fe3ff8e3ff

def z97 : W := mkw 0x7dffffb6aa00264a 0x7beffffdb5500132 0x7fffffff2e000705 0x7bfffffff9700038

def z98 : W := mkw 0x0a12000050420000 0x0050900002821000 0xde338000d1e38001 0xf6f19c00068f1c00

def z99 : W := mkw 0x7fbfa5d8fdfbd8a4 0xcbfdfd2ec7efdec5 0xffffe7f8fffff8fb 0xffffff3fc7ffffc7

def z100 : W := mkw 0x08bf81fe0162c822 0xd845fc0ff00b1641 0x803f80ff01e38000 0x1401fc07f80f1c00

def z101 : W := mkw 0x0200000850621880 0x80100000428310c4 0x00000000c0e03808 0x00000000060701c0

def z102 : W := mkw 0x7bff5a26fcdb0006 0x73dffad137e6d800 0xffff9807ffff8001 0xf7fffcc03ffffc00

def z103 : W := mkw 0x8ed7af92564b92e0 0x8c76bd7c92b25c97 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z104 : W := mkw 0x6468ffb600000002 0x3b2347fdb0000000 0x603c7fff00000001 0x5b01e3fff8000000

def z105 : W := mkw 0x7540ffb600000002 0x3baa07fdb0000000 0x7fc07fff00000001 0x6bfe03fff8000000

def z106 : W := mkw 0x0085818200000000 0x00042c0c10000000 0x000f80c700000000 0x10007c0638000000

def z107 : W := mkw 0x7d3a743400000002 0x7be9d3a1a0000000 0x5e30603800000000 0x42f18301c0000000

def z108 : W := mkw 0x020081c85162d8a0 0x8010040e428b16c5 0x800387c0d1e3f8fb 0xbc001c3e068f1fc7

def z109 : W := mkw 0x0e12a590504290a0 0x8870952c82821485 0x1e038700100380e2 0x20f01c3800801c07

def z110 : W := mkw 0x80c58b8206098260 0x04062c5c10304c13 0x01c387001e0380e2 0x200e1c3800f01c07

def z111 : W := mkw 0x80c50a03060d0340 0x040628501830681a 0xa1cf98073f1f8705 0xb50e7cc039f8fc38

def z112 : W := mkw 0x0085000000000000 0x0004280000000000 0x21cf800000000001 0x310e7c0000000000

def z113 : W := mkw 0xfffffff7ffdfc366 0x7fffffffbffefe1b 0xffffffffffffc7f7 0xfffffffffffffe3f

def z114 : W := mkw 0x0085000004090000 0x0004280000204800 0xa1cf80003f1f8001 0xb50e7c0001f8fc00

def z115 : W := mkw 0x6028502400000000 0x1301428120000000 0x200c180700000000 0x010060c038000000

def z116 : W := mkw 0x0c12a59000000000 0x0860952c80000000 0x5e33e7f800000001 0x7af19f3fc0000000

def z117 : W := mkw 0x0a12004851624800 0x00509002428b1240 0xde33e0f8d1e3f819 0xfef19f07c68f1fc0

def z118 : W := mkw 0x7ffffffe5162d8a2 0xfbfffffff28b16c5 0xffffffffd1e3f8fb 0xfffffffffe8f1fc7

def z119 : W := mkw 0x7f3a743c50621882 0xfbf9d3a1e28310c4 0x5e306038c0e03808 0x42f18301c60701c0

def z120 : W := mkw 0x8ed7afdb576fdbe0 0x8c76bd7edabb7edf 0xffffffffffffffff 0xffffffffffffffff

def z121 : W := mkw 0x7fffffbe50621882 0xfbfffffdf28310c4 0x7fffffffc0e03809 0x7bfffffffe0701c0

def z122 : W := mkw 0x7bbf81d8fdfbc824 0xcbddfc0ec7efde41 0xffff80f8ffff8001 0xf7fffc07c7fffc00

def z123 : W := mkw 0x0e12a590504290a0 0x8870952c82821485 0x5e03e700d003f8fb 0xeaf01f3806801fc7

def z124 : W := mkw 0x8040dbef0324ef61 0x140206df7819277b 0x00007fff00007ffe 0x080003fff80003ff

def z125 : W := mkw 0xfdffffb606098262 0x7feffffdb0304c13 0x7fffffff1e0380e3 0x7bfffffff8f01c07

def z126 : W := mkw 0x0085000004090000 0x0004280000204800 0x800f8000011f8000 0x14007c000008fc00

def z127 : W := mkw 0x1b12000058420004 0x40d8900002c21000 0x1e00000000000000 0x00f0000000000000

def z128 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xc03c60ffc1fc3808 0x5601e307fe0fe1c0

def z129 : W := mkw 0x71ad000000000000 0x438d680000000000 0x21cc000000000000 0x010e600000000000

def z130 : W := mkw 0x71ed5a6fa1b46d03 0x738f6ad37d0da368 0xe1fc78ffe1fc7f1d 0xdf0fe3c7ff0fe3f8

def z131 : W := mkw 0x0000004901244900 0x0000000248092248 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z132 : W := mkw 0x0000004101044100 0x0000000208082208 0xa00c18c7211c4715 0x9d0060c63908e238

def z133 : W := mkw 0x79bf0000acdb0004 0x43cdf8000566d800 0xa1ff80002fff8000 0x150ffc00017ffc00

def z134 : W := mkw 0x7fff7e6dffff7fcd 0x73fffbf36ffffbfe 0xffffffffffffffff 0xffffffffffffffff

def z135 : W := mkw 0xe0eddbe7070dc360 0x17076edf38386e1b 0xe1ffffff3f1fc7f7 0xff0ffffff9f8fe3f

def z136 : W := mkw 0x7bbf502cfcfb2c05 0x53ddfa8167e7d960 0xffffe038ffffb809 0xf7ffff01c7fffdc0

def z137 : W := mkw 0x800081c30104c120 0x0400040e18082609 0x000000c700000000 0x0000000638000000

def z138 : W := mkw 0xfbff8bc3ffdfc364 0x47dffc5e1ffefe1b 0xffff9fc7ffffc7f7 0xfffffcfe3ffffe3f

def z139 : W := mkw 0x7dffffb6ac990006 0x7beffffdb564c800 0x7fffffff2e1c0001 0x7bfffffff970e000

def z140 : W := mkw 0xf7c57e03fe0d37c8 0x27be2bf01ff069be 0x7fcc7f07fe1c7fff 0xebfe63f83ff0e3ff

def z141 : W := mkw 0x0440af9200000002 0x2822057c90000000 0x0000070000000000 0x0000003800000000

def z142 : W := mkw 0xf7c5ffc3ff0df7e8 0x27be2ffe1ff86fbf 0xffcfffc7ff1fffff 0xfffe7ffe3ff8ffff

def z143 : W := mkw 0xfdffffb7060d0342 0x7feffffdb830681a 0x7fffffff2e1c0705 0x7bfffffff970e038

def z144 : W := mkw 0x7dffffffa1b46d03 0x7beffffffd0da368 0xffffffffe1fc7f1d 0xffffffffff0fe3f8

def z145 : W := mkw 0x04407e00020036c8 0x202203f0001001b6 0x00007f0000007ffe 0x080003f8000003ff

def z146 : W := mkw 0x08bf000004db0004 0x4045f8000026d800 0x803f800001ff8000 0x1401fc00000ffc00

def z147 : W := mkw 0x71ed5a26aa00264a 0x738f6ad135500132 0x21cc18072e000704 0x010e60c039700038

def z148 : W := mkw 0x08bf81d805fbc824 0xc845fc0ec02fde41 0x803f80f801ff8000 0x1401fc07c00ffc00

def z149 : W := mkw 0x06002400fa0036c8 0x0030012007d001b6 0x5e006700fe007fff 0xeaf0033807f003ff

def z150 : W := mkw 0x0e12a598506298a0 0x8870952cc28314c5 0x5e33e738d0e3b8ea 0x62f19f39c6871dc7

def z151 : W := mkw 0x0000000000000000 0x0000000000000000 0x403060f800000001 0x5a018307c0000000

def z152 : W := mkw 0x1b9700005c4b0004 0x40dcb80002e25800 0xdff38000dfe38001 0xf6ff9c0006ff1c00

def z153 : W := mkw 0x000000400100c020 0x0000000200080601 0x800000001103c0f2 0x8400000000881e07

def z154 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x7fc07800ee003f0c 0x43fe03c0077001f8

def z155 : W := mkw 0x79bf000004db0004 0x43cdf8000026d800 0xffff800001ff8001 0x77fffc00000ffc00

def z156 : W := mkw 0x60005049a1b46d01 0x030002824d0da368 0xe0007800e1fc7f1d 0xcf0003c0070fe3f8

def z157 : W := mkw 0x7b3a0000f8d20004 0x43d9d00007c69000 0x5e300000c0e00000 0x42f1800006070000

def z158 : W := mkw 0x80408bc30304c360 0x0402045e1818261b 0x00001fc7000047f6 0x080000fe3800023f

def z159 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xde3f8000c1ff8000 0x56f1fc00060ffc00

def z160 : W := mkw 0x7fff7e00fa0036c8 0x63fffbf007d001b6 0x7fffff00fe007fff 0xfbfffff807f003ff

def z161 : W := mkw 0x7740ffb6fa0036ca 0x3bba07fdb7d001b6 0x7fc07ffffe007fff 0xebfe03fffff003ff

def z162 : W := mkw 0x7d7affb600000002 0x7bebd7fdb0000000 0x5e307fff00000000 0x4af183fff8000000

def z163 : W := mkw 0x808581c3050dc120 0x04042c0e18286e09 0xa00f98c7211fc715 0x9d007cc63908fe38

def z164 : W := mkw 0x7bbf0049fdff6d05 0x43ddf8024feffb68 0xffff8000ffffff1d 0xf7fffc0007fffff8

def z165 : W := mkw 0x00c58b8200000000 0x00062c5c10000000 0x01c3870000000000 0x200e1c3800000000

def z166 : W := mkw 0x7fbf7400fcdb348c 0x63fdfba007e6d9a4 0xffffe000ffffb809 0xf7ffff0007fffdc0

def z167 : W := mkw 0x80000041070dc360 0x0400000208386e1b 0x800000003f1fc7f6 0x8400000001f8fe3f

def z168 : W := mkw 0x0c12a59000000000 0x0860952c80000000 0x1e03870000000000 0x20f01c3800000000

def z169 : W := mkw 0x60280000a0900000 0x0301400005048000 0xe03c0000e1fc0001 0xd701e000070fe000

def z170 : W := mkw 0x77687e00fa9036c8 0x23bb43f007d481b6 0xfffc7f00fffc7fff 0xffffe3f807ffe3ff

def z171 : W := mkw 0x0028506d01b46d01 0x10014283680da368 0x803c78ff01fc7f1c 0x1c01e3c7f80fe3f8

def z172 : W := mkw 0x7f52ffd85162d8a0 0xabfa97fec28b16c5 0xfff3fff8d1e3f8fb 0xffff9fffc68f1fc7

def z173 : W := mkw 0x17402e005a0012c8 0x20ba017002d00096 0x5fc06700de0078fb 0xeafe033806f003c7

def z174 : W := mkw 0x6e12f5d8f162fca0 0x8b7097aec78b17e5 0xfe33fff8f1e3ffff 0xfff19fffc78f1fff

def z175 : W := mkw 0x7bbf506dfdff6d05 0x53ddfa836feffb68 0xfffff8ffffffff1d 0xffffffc7fffffff8

def z176 : W := mkw 0x0000004101044100 0x0000000208082208 0x80000000211c4714 0x840000000108e238

def z177 : W := mkw 0x8440ffc30304f7e8 0x242207fe181827bf 0x00007fc700007ffe 0x080003fe380003ff

def z178 : W := mkw 0x889781db056fc920 0x8c44bc0ed82b7e49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z179 : W := mkw 0x73005000f8002400 0x0398028007c00120 0x7fc07800fe007f1d 0xebfe03c007f003f8

def z180 : W := mkw 0x7bbf5024fcdb0004 0x53ddfa8127e6d800 0xfffff8ffffff8001 0xffffffc7fffffc00

def z181 : W := mkw 0x0000000000000000 0x0000000000000000 0x40006000c0007819 0xca000300060003c0

def z182 : W := mkw 0x02000049f1f6fda1 0x801000024f8fb7ed 0x80000000f1fffffe 0x84000000078fffff

def z183 : W := mkw 0x60285000a0902400 0x0301428005048120 0xe03c7800e1fc7f1d 0xdf01e3c0070fe3f8

def z184 : W := mkw 0x0a970000544b0000 0x0054b80002a25800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z185 : W := mkw 0x7b3a0000f8d20004 0x43d9d00007c69000 0xde338000d1e38001 0xf6f19c00068f1c00

def z186 : W := mkw 0x0e12a5d95166d9a0 0x8870952eca8b36cd 0xfe3ffffff1ffffff 0xfff1ffffff8fffff

def z187 : W := mkw 0x7fbf7434fcdb0006 0x7bfdfba1a7e6d800 0xffffe038ffff8001 0xf7ffff01c7fffc00

def z188 : W := mkw 0x1f52af905a4292e8 0xa8fa957c82d21497 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z189 : W := mkw 0xffffffff576fdbe2 0xfffffffffabb7edf 0xffffffffffffffff 0xffffffffffffffff

def z190 : W := mkw 0x60005041a1046500 0x030002820d082328 0xe00c78c7e11c7f1d 0xdf0063c63f08e3f8

def z191 : W := mkw 0xe0add1efa5bded21 0x17056e8f7d2def69 0xe03ff8ffe1ffff1d 0xdf01ffc7ff0ffff8

def z192 : W := mkw 0x60285025a0942501 0x130142812d04a128 0x600c7807e01c7f1d 0xcb0063c03f00e3f8

def z193 : W := mkw 0x0028006d01b44901 0x10014003680da248 0xc03c60ffc1fc7819 0xde01e307fe0fe3c0

def z194 : W := mkw 0x71ed5a00ae99264c 0x638f6ad00574c932 0x21cc18002e1c0704 0x010e60c00170e038

def z195 : W := mkw 0x02000000fa0036c8 0x0010000007d001b6 0x00000000fe007ffe 0x8000000007f003ff

def z196 : W := mkw 0x0e1224585162d8a0 0x88709122c28b16c5 0xde306038d1e3f8fa 0xc6f18301c68f1fc7

def z197 : W := mkw 0x60285024a0902401 0x1301428125048120 0x0000000000000000 0x0000000000000000

def z198 : W := mkw 0x7fffffb650420002 0x7bfffffdb2821000 0xffffffffd1e38001 0xfffffffffe8f1c00

def z199 : W := mkw 0x71ad506dadbd6d05 0x538d6a836d6deb68 0xe1fc78ffeffc7f1d 0xdf0fe3c7ff7fe3f8

def z200 : W := mkw 0x7bbf000050420000 0x43ddf80002821000 0xffff8000d1e38001 0xf7fffc00068f1c00

def z201 : W := mkw 0x80c50a03060d0340 0x040628501830681a 0x21cc18072e1c0704 0x010e60c03970e038

def z202 : W := mkw 0x1dffafb600000002 0x78effd7db0000000 0x1fff87ff00000000 0x30fffc3ff8000000

def z203 : W := mkw 0x73280000f8900000 0x0399400007c48000 0xfffc0000fffc0001 0xf7ffe00007ffe000

def z204 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0x7ffc0000eefc0000 0x43ffe0000777e000

def z205 : W := mkw 0x7dffffb604db0006 0x7beffffdb026d800 0xffffffff01ff8001 0x7ffffffff80ffc00

def z206 : W := mkw 0x6228506dfbb47fc9 0x131142836fdda3fe 0xe03c78fffffc7fff 0xdf01e3c7ffffe3ff

def z207 : W := mkw 0x77407e005a0012c8 0x23ba03f002d00096 0x7fc07f001e0000e3 0x6bfe03f800f00007

def z208 : W := mkw 0x80c58b8206098260 0x04062c5c10304c13 0x21c39f003e03c7f7 0xa90e1cf801f01e3f

def z209 : W := mkw 0xf7c5ff82fe09b6e8 0x27be2ffc17f04db7 0x7fc3ff00fe03ffff 0xebfe1ff807f01fff

def z210 : W := mkw 0x75407e00aa002648 0x23aa03f005500132 0x7fc07f002e000705 0x6bfe03f801700038

def z211 : W := mkw 0x7fff7e00fedb36cc 0x63fffbf007f6d9b6 0xffffff00ffffffff 0xfffffff807ffffff

def z212 : W := mkw 0x77402e00fa0012c8 0x23ba017007d00096 0x7fc00700fe0000e3 0xe3fe003807f00007

def z213 : W := mkw 0x88bf81c305dfc124 0x4445fc0e182efe09 0x803f80c701ff8000 0x1401fc06380ffc00

def z214 : W := mkw 0x80408bc30304c360 0x0402045e1818261b 0x80039fc71103c7f7 0xbc001cfe38881e3f

def z215 : W := mkw 0x80000001060d0340 0x040000000830681a 0x000000002e1c0704 0x000000000170e038

def z216 : W := mkw 0x7b3a0000f8d20004 0x43d9d00007c69000 0x7ff00000fee00001 0xe3ff800007f70000

def z217 : W := mkw 0x88bf81f7050dc122 0x5c45fc0fb8286e09 0x803f80ff011f8000 0x1401fc07f808fc00

def z218 : W := mkw 0x7fffffb6504290a2 0xfbfffffdb2821485 0x7fffffff100380e3 0x7bfffffff8801c07

def z219 : W := mkw 0x8cd7afd3070dc360 0x0c66bd7e98386e1b 0xffffffff3f1fc7f7 0xfffffffff9f8fe3f

def z220 : W := mkw 0x7bbf5000fcdb2404 0x43ddfa8007e6d920 0xfffff800ffffff1d 0xffffffc007fffff8

def z221 : W := mkw 0x97c5afc35f0dd3e8 0x24be2d7e1af86e9f 0xbfcf9fc73f1fc7f7 0xbdfe7cfe39f8fe3f

def z222 : W := mkw 0x7dffffb604090002 0x7beffffdb0204800 0xffffffff3f1f8001 0xfffffffff9f8fc00

def z223 : W := mkw 0xe0eddbe7a79de761 0x17076edf3d3cef3b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z224 : W := mkw 0x71685a25aa942749 0x338b42d12d54a13a 0x21cc18072e1c0704 0x010e60c03970e038

def z225 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x800f9fc7011fc7f6 0x1c007cfe3808fe3f

def z226 : W := mkw 0xf5c5ffc3070dc360 0x27ae2ffe18386e1b 0xffcfffc73f1fc7f7 0xfffe7ffe39f8fe3f

def z227 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0x9e3387f811e380e2 0x34f19c3fc08f1c07

def z228 : W := mkw 0x7dfffff701044102 0x7befffffb8082208 0xffffffff211c4715 0xfffffffff908e238

def z229 : W := mkw 0x083a003400000002 0x5841d001a0000000 0x0030003800000000 0x00018001c0000000

def z230 : W := mkw 0x7f52ff90fa42b6e8 0xabfa97fc87d215b7 0x7fc3ff00fe03ffff 0xebfe1ff807f01fff

def z231 : W := mkw 0x00000000a0900000 0x0000000005048000 0x80000000e1fc0000 0x84000000070fe000

def z232 : W := mkw 0x1dd7ffb600000002 0x78eebffdb0000000 0x1fc3ffff00000000 0x28fe1ffff8000000

def z233 : W := mkw 0x0ebfa5fe5162d8a2 0xd875fd2ff28b16c5 0xde3fe7ffd1e3f8fb 0xfef1ff3ffe8f1fc7

def z234 : W := mkw 0xfdfffff7070dc362 0x7fefffffb8386e1b 0xffffffff3f1fc7f7 0xfffffffff9f8fe3f

def z235 : W := mkw 0x04407e00020036c8 0x202203f0001001b6 0x21c07f003e007fff 0xa90e03f801f003ff

def z236 : W := mkw 0xf1ed5a27060d0342 0x778f6ad13830681a 0x21cc18072e1c0704 0x010e60c03970e038

def z237 : W := mkw 0x6e3af5fdf1f6fda1 0x9b71d7afef8fb7ed 0xfe3ffffff1ffffff 0xfff1ffffff8fffff

def z238 : W := mkw 0x00408bc00300c260 0x0002045e00180613 0xa1c39fc03f03c7f7 0xbd0e1cfe01f81e3f

def z239 : W := mkw 0x00400a0002000240 0x0002005000100012 0x21c018002e000704 0x010e00c001700038

def z240 : W := mkw 0x6e3af5fc5162d8a0 0x9b71d7afe28b16c5 0xfe3fffffd1e3f8fb 0xfff1fffffe8f1fc7

def z241 : W := mkw 0x86c5afc3570dd3e0 0x04362d7e1ab86e9f 0xffcfffc7ff1fffff 0xfffe7ffe3ff8ffff

def z242 : W := mkw 0x84c5afdb072ddbe0 0x8c262d7ed8396edf 0xa1cfffff3f1fffff 0xbd0e7ffff9f8ffff

def z243 : W := mkw 0x02000049fbb47fc9 0x001000024fdda3fe 0x80000000fffc7ffe 0x8400000007ffe3ff

def z244 : W := mkw 0xe0eddbefa7bdef61 0x17076edf7d3def7b 0xe1ffffffffffffff 0xff0fffffffffffff

def z245 : W := mkw 0x0897819200000002 0x4844bc0c90000000 0x0003800000000000 0x00001c0000000000

def z246 : W := mkw 0x60005048a1206c00 0x0300028245090360 0xe03078f8e1e07f1d 0xdf0183c7c70f03f8

def z247 : W := mkw 0x0c12a5d801204800 0x0860952ec0090240 0xde33e7f8c1e07819 0xfef19f3fc60f03c0

def z248 : W := mkw 0x00000000a0002400 0x0000000005000120 0x00000000e0007f1c 0x80000000070003f8

def z249 : W := mkw 0x9bd78b825e4b8264 0x44debc5c12f25c13 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z250 : W := mkw 0x71ad0000ac990004 0x438d68000564c800 0xa1cf80003f1f8001 0xb50e7c0001f8fc00

def z251 : W := mkw 0x7dffffb6a0002402 0x7beffffdb5000120 0x7fffffffe0007f1d 0xfbffffffff0003f8

def z252 : W := mkw 0x08bf81ff01b44903 0x5845fc0ff80da248 0x803f80ff01fc0000 0x1401fc07f80fe000

def z253 : W := mkw 0xf7edffefffbdffe9 0x37bf6fff7ffdefff 0xffffffffffffffff 0xffffffffffffffff

def z254 : W := mkw 0x0000502400000000 0x1000028120000000 0x000078ff00000000 0x080003c7f8000000

def z255 : W := mkw 0x808581c3050dc120 0x04042c0e18286e09 0x800f80c7011f8000 0x14007c063808fc00

def z256 : W := mkw 0x8e52afdb5366dbe0 0x8c72957eda9b36df 0xde33ffffd1e3ffff 0xfef19ffffe8f1fff

def z257 : W := mkw 0x0000506d01246d01 0x1000028368092368 0x000078ff00007f1c 0x080003c7f80003f8

def z258 : W := mkw 0xfbbf0041ffdfc364 0x47ddf8020ffefe1b 0xffff8000ffffc7f7 0xf7fffc0007fffe3f

def z259 : W := mkw 0x0812000000000000 0x0040900000000000 0x5e33800000000001 0x72f19c0000000000

def z260 : W := mkw 0x02000048fdfbd8a4 0x8010000247efdec5 0x80000000fffff8fa 0x8400000007ffffc7

def z261 : W := mkw 0x0e12a590504290a0 0x8870952c82821485 0xde338700d1e380e3 0xf6f19c38068f1c07

def z262 : W := mkw 0x0028006da1b46d01 0x100140036d0da368 0x803c00ffe1fc7f1c 0x9401e007ff0fe3f8

def z263 : W := mkw 0x1b9700005c4b0004 0x40dcb80002e25800 0x1fc380001e038000 0x20fe1c0000f01c00

def z264 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x81c387003f1fc7f6 0xa40e1c3801f8fe3f

def z265 : W := mkw 0x75407e00a0002400 0x23aa03f005000120 0x7fc07f00e0007f1d 0xebfe03f8070003f8

def z266 : W := mkw 0x7740ffd8fb20fee8 0xabba07fec7d907f7 0x7fc07ff8fe007fff 0xebfe03ffc7f003ff

def z267 : W := mkw 0x17407e005a0036c8 0x20ba03f002d001b6 0x1fc07f001e007ffe 0x28fe03f800f003ff

def z268 : W := mkw 0x7f12f5d8f962fca8 0xabf897aec7cb17e5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z269 : W := mkw 0x71ed5a26ac990006 0x738f6ad13564c800 0x21cc18072e1c0000 0x010e60c03970e000

def z270 : W := mkw 0x1fd7af925c4b0006 0x68febd7c92e25800 0x1fc387001e038000 0x20fe1c3800f01c00

def z271 : W := mkw 0x08bf81b604db0006 0x5845fc0db026d800 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z272 : W := mkw 0x0000000000000000 0x0000000000000000 0x21c000003e000001 0xa10e000001f00000

def z273 : W := mkw 0x0400a590000090a0 0x8820052c80000485 0x00000700000000e2 0x0000003800000007

def z274 : W := mkw 0xffffafdbffffdbe4 0xcffffd7edffffedf 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x68bfd1b600000002 0x5b45fe8db0000000 0x603ff8ff00000001 0x5b01ffc7f8000000

def z276 : W := mkw 0x60285024a0002400 0x1301428125000120 0x603c78ffe0007f1d 0xdb01e3c7ff0003f8

def z277 : W := mkw 0xf740ffc3fb04f7e8 0x27ba07fe1fd827bf 0x7fc07fc7fe007fff 0xebfe03fe3ff003ff

def z278 : W := mkw 0x7dfffffe0162c822 0xfbeffffff00b1641 0xffffffff01e38001 0x7ffffffff80f1c00

def z279 : W := mkw 0x77002400f8001080 0x03b8012007c00084 0x7fc06700fe0078fb 0xebfe033807f003c7

def z280 : W := mkw 0x0e12241850621880 0x88709120c28310c4 0x5e306038c0e03808 0x42f18301c60701c0

def z281 : W := mkw 0x00c58bc20100c020 0x00062c5e10080601 0xa1cf9fc71103c0f3 0xbd0e7cfe38881e07

def z282 : W := mkw 0x00c50a0200000000 0x0006285010000000 0x21cc180700000000 0x010e60c038000000

def z283 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z284 : W := mkw 0x000081c00100c020 0x0000040e00080601 0x800387c01103c0f3 0xbc001c3e00881e07

def z285 : W := mkw 0x7b3a502cf8f22c05 0x53d9d28167c79160 0x5e306038c0e03808 0x42f18301c60701c0

def z286 : W := mkw 0x8ed7afda576bdae0 0x8c76bd7ed2bb5ed7 0xdff3e7f8dfe3f8fb 0xfeff9f3fc6ff1fc7

def z287 : W := mkw 0x0000000004090000 0x0000000000204800 0x800000003f1f8000 0x8400000001f8fc00

def z288 : W := mkw 0x75407e00020036c8 0x23aa03f0001001b6 0x7fc07f0000007fff 0x6bfe03f8000003ff

def z289 : W := mkw 0x84c5fff7070dc362 0x3c262fffb8386e1b 0xa1cfffff3f1fc7f7 0xbd0e7ffff9f8fe3f

def z290 : W := mkw 0x80c50a0206090240 0x0406285010304812 0x01c000000e000000 0x000e000000700000

def z291 : W := mkw 0x0000502c00202c01 0x1000028160010160 0x0000603800003808 0x00000301c00001c0

def z292 : W := mkw 0x64687e6da3b47fc9 0x332343f36d1da3fe 0xe03c7fffe1fc7fff 0xdf01e3ffff0fe3ff

def z293 : W := mkw 0x0200000050420000 0x0010000002821000 0x80000000d1e38000 0x84000000068f1c00

def z294 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0x1e03e7f81003f8fa 0x28f01f3fc0801fc7

def z295 : W := mkw 0x7f3aa5d8f9f2d8a4 0xcbf9d52ec7cf96c5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z296 : W := mkw 0x0200000050001080 0x0010000002800084 0x00000000d00078fa 0x80000000068003c7

def z297 : W := mkw 0x60285025a0942501 0x130142812d04a128 0x603c78ff201c0705 0x5b01e3c7f900e038

def z298 : W := mkw 0x7fffffb6fedb36ce 0x7bfffffdb7f6d9b6 0xffffffffffffffff 0xffffffffffffffff

def z299 : W := mkw 0x0c12a5d80162c820 0x8860952ec00b1641 0xde33e7f801e38001 0x7ef19f3fc00f1c00

def z300 : W := mkw 0x77407e00f8003488 0x23ba03f007c001a4 0x7fc07f00c0003809 0x6bfe03f8060001c0

def z301 : W := mkw 0x77687e25fa9437c9 0x33bb43f12fd4a1be 0x7fcc7f07fe1c7fff 0xebfe63f83ff0e3ff

def z302 : W := mkw 0x7fffffb650001082 0x7bfffffdb2800084 0x7fffffffd00078fb 0xfbfffffffe8003c7

def z303 : W := mkw 0x0000000002000240 0x0000000000100012 0x000000003e0047f6 0x8000000001f0023f

def z304 : W := mkw 0x0000000000000000 0x0000000000000000 0xc0300000c1e00001 0xd6018000060f0000

def z305 : W := mkw 0x68bf0000a4db0004 0x4345f8000526d800 0xe03f8000e1ff8001 0xd701fc00070ffc00

def z306 : W := mkw 0x06407e00fa0036c8 0x203203f007d001b6 0x00007f00fe007ffe 0x880003f807f003ff

def z307 : W := mkw 0x0c12a5d80120d8a0 0x8860952ec00906c5 0x5e33e7f8000078fb 0x7af19f3fc00003c7

def z308 : W := mkw 0xfdfffff70304c362 0x7fefffffb818261b 0x7fffffff000047f7 0x7bfffffff800023f

def z309 : W := mkw 0x7d3a743ca0b02c03 0x7be9d3a1e5058160 0x5e306038c0e03808 0x42f18301c60701c0

def z310 : W := mkw 0x1b9700005c4b0004 0x40dcb80002e25800 0xbfcf80003f1f8001 0xb5fe7c0001f8fc00

def z311 : W := mkw 0x7d3a743400000002 0x7be9d3a1a0000000 0x7e3c78ff00000001 0x5bf1e3c7f8000000

def z312 : W := mkw 0x77407e00fedb36cc 0x23ba03f007f6d9b6 0xffc07f00ffffffff 0xeffe03f807ffffff

def z313 : W := mkw 0x6e3a747df1f67d81 0x9b71d3a3ef8fb3ec 0xfe3c78ffe1fc7f1d 0xdff1e3c7ff0fe3f8

def z314 : W := mkw 0x60000000a0000000 0x0300000005000000 0x60000000e0000001 0xc300000007000000

def z315 : W := mkw 0x80c58bc30304c360 0x04062c5e1818261b 0x21cf9fc7000047f7 0x390e7cfe3800023f

def z316 : W := mkw 0x7bbf0000f8d20004 0x43ddf80007c69000 0x7fff8000c0e00001 0x73fffc0006070000

def z317 : W := mkw 0xf1c5dbc3af0de768 0x278e2ede1d786f3b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z318 : W := mkw 0xf1ed0a03ae9d0344 0x478f68501d74e81a 0x21cc18072e1c0704 0x010e60c03970e038

def z319 : W := mkw 0x7f3af5fc5162d8a2 0xfbf9d7afe28b16c5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z320 : W := mkw 0x71405a0000000000 0x238a02d000000000 0x21c0180000000000 0x010e00c000000000

def z321 : W := mkw 0x73405a00fa0036c8 0x239a02d007d001b6 0x21c01800fe007ffe 0x810e00c007f003ff

def z322 : W := mkw 0x6028000000000000 0x0301400000000000 0x603c000000000001 0x5301e00000000000

def z323 : W := mkw 0x02000000fedb36cc 0x0010000007f6d9b6 0x80000000fffffffe 0x8400000007ffffff

def z324 : W := mkw 0x7fbff5fdfdfffda5 0xdbfdffafefefffed 0xffffffffffffffff 0xffffffffffffffff

def z325 : W := mkw 0x6028502ca0b02c01 0x1301428165058160 0x40306038c0e03808 0x42018301c60701c0

def z326 : W := mkw 0x0e52fffe5162d8a2 0xb87297fff28b16c5 0xde33ffffd1e3f8fb 0xfef19ffffe8f1fc7

def z327 : W := mkw 0x00000049a1b46d01 0x000000024d0da368 0xa00c18c7e1fc7f1d 0x9d0060c63f0fe3f8

def z328 : W := mkw 0x0000004101044100 0x0000000208082208 0x800c00c7011c0000 0x140060063808e000

def z329 : W := mkw 0x7dbf743400000002 0x7bedfba1a0000000 0x7fffe03800000001 0x73ffff01c0000000

def z330 : W := mkw 0x79bf81b600000002 0x5bcdfc0db0000000 0x7fff80ff00000001 0x73fffc07f8000000

def z331 : W := mkw 0x7dffffff01246d03 0x7beffffff8092368 0x7fffffff00007f1d 0x7bfffffff80003f8

def z332 : W := mkw 0x7fd7ff92fa0036ca 0x6bfebffc97d001b6 0x7fc3ff00fe007fff 0xebfe1ff807f003ff

def z333 : W := mkw 0x82000041ff0df7e8 0x041000020ff86fbf 0x80000000ff1ffffe 0x8400000007f8ffff

def z334 : W := mkw 0x60ad0000a4990000 0x030568000524c800 0xe1ff8000ffff8001 0xf70ffc0007fffc00

def z335 : W := mkw 0x82c58bc3ff0df7e8 0x04162c5e1ff86fbf 0xa1cf9fc7ff1fffff 0xbd0e7cfe3ff8ffff

def z336 : W := mkw 0x0000004801204800 0x0000000240090240 0x000060f800007818 0x08000307c00003c0

def z337 : W := mkw 0xe0c5dbc3a70de760 0x07062ede1d386f3b 0xe1cfffc7ff1fffff 0xff0e7ffe3ff8ffff

def z338 : W := mkw 0x7bbf006dfdff4905 0x53ddf8036feffa48 0xffff80ffffff8001 0xf7fffc07fffffc00

def z339 : W := mkw 0x0600a5d85162d8a0 0x8830052ec28b16c5 0x800067f8d1e3f8fa 0x8c00033fc68f1fc7

def z340 : W := mkw 0x0a12000050420000 0x0050900002821000 0x5e300000c0e00000 0x42f1800006070000

def z341 : W := mkw 0x6028006da1b44901 0x130140036d0da248 0xe03c00ffe1fc0001 0xd701e007ff0fe000

def z342 : W := mkw 0x7f3a7434f800348a 0x7bf9d3a1a7c001a4 0x5e306038c0003808 0x42f18301c60001c0

def z343 : W := mkw 0x7fffffb6f800348a 0x7bfffffdb7c001a4 0x7fffffffc0003809 0x7bfffffffe0001c0

def z344 : W := mkw 0x0a1281c05142c020 0x0050940e028a1601 0xde3387c0d1e3c0f3 0xfef19c3e068f1e07

def z345 : W := mkw 0x08ff8bb600000002 0x5847fc5db0000000 0x21ff9fff00000001 0x390ffcfff8000000

def z346 : W := mkw 0x7dff7e0000000000 0x63effbf000000000 0x7fffff0000000001 0x7bfffff800000000

def z347 : W := mkw 0x6228506df1f6fda1 0x931142836f8fb7ed 0xe03c78fff1ffffff 0xdf01e3c7ff8fffff

def z348 : W := mkw 0x0400a5d80120d8a0 0x8820052ec00906c5 0xc03067f8c1e078fb 0xde01833fc60f03c7

def z349 : W := mkw 0x80000041070dc360 0x0400000208386e1b 0xa00c18c73f1fc7f7 0x9d0060c639f8fe3f

def z350 : W := mkw 0x02000000f8000000 0x0010000007c00000 0x00000000fe000000 0x8000000007f00000

def z351 : W := mkw 0x79bf506da1b46d01 0x53cdfa836d0da368 0xfffff8ffe1fc7f1d 0xffffffc7ff0fe3f8

def z352 : W := mkw 0x02000000504290a0 0x8010000002821485 0x00000000100380e2 0x0000000000801c07

def z353 : W := mkw 0x71eddba600000002 0x738f6edd30000000 0x21cf9fc700000001 0x390e7cfe38000000

def z354 : W := mkw 0x0000500000002400 0x0000028000000120 0x0000780000007f1c 0x080003c0000003f8

def z355 : W := mkw 0x71ed5a2600000002 0x738f6ad130000000 0x21cc180700000000 0x010e60c038000000

def z356 : W := mkw 0x79bf502400000000 0x53cdfa8120000000 0x7ffff8ff00000001 0x7bffffc7f8000000

def z357 : W := mkw 0x7dfffffe01204802 0x7beffffff0090240 0xffffffffc1e07819 0xfffffffffe0f03c0

def z358 : W := mkw 0x0abf000054db0004 0x4055f80002a6d800 0xde3f8000d1ff8001 0xf6f1fc00068ffc00

def z359 : W := mkw 0x7fff7e00fcdb0004 0x63fffbf007e6d800 0xffffff00ffff8001 0xfffffff807fffc00

def z360 : W := mkw 0x6028506501044100 0x1301428328082208 0xe03c78ff211c4715 0xdf01e3c7f908e238

def z361 : W := mkw 0x71405a00aa002648 0x238a02d005500132 0x21c01f003e0047f7 0xa90e00f801f0023f

def z362 : W := mkw 0x04402e00020012c8 0x2022017000100096 0x00000700000000e2 0x0000003800000007

def z363 : W := mkw 0x02000048fb62fee8 0x8010000247db17f7 0x80000000ffe3fffe 0x8400000007ff1fff

def z364 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xa00c1807e1fc7f1c 0x850060c03f0fe3f8

def z365 : W := mkw 0x6a3a506df1f66d01 0x1351d2836f8fb368 0xfe3ff8fff1ffff1d 0xfff1ffc7ff8ffff8

def z366 : W := mkw 0x08970000044b0004 0x4044b80000225800 0x0003800000038000 0x00001c0000001c00

def z367 : W := mkw 0x7128502400000002 0x7389428120000000 0x0000000000000000 0x0000000000000000

def z368 : W := mkw 0x77007400f8003488 0x23b803a007c001a4 0x5e006700d00078fb 0xeaf00338068003c7

def z369 : W := mkw 0x60685a6da3b46f41 0x130342d36d1da37a 0xe1fc7ffffffc7fff 0xff0fe3ffffffe3ff

def z370 : W := mkw 0x11400a000a000248 0x208a005000500012 0x01c000000e000000 0x000e000000700000

def z371 : W := mkw 0x8ed7afd3574fd3e0 0x8c76bd7e9aba7e9f 0xbfcf9fc73f1fc7f7 0xbdfe7cfe39f8fe3f

def z372 : W := mkw 0x6628746df1b47d81 0x133143a36f8da3ec 0xfe3c7ffff1fc7fff 0xfff1e3ffff8fe3ff

def z373 : W := mkw 0x0085000004090000 0x0004280000204800 0x01c380001e038000 0x200e1c0000f01c00

def z374 : W := mkw 0x7fffaf92fcdb0006 0x6bfffd7c97e6d800 0xffff8700ffff8001 0xf7fffc3807fffc00

def z375 : W := mkw 0x7b3a506df9f66d05 0x53d9d2836fcfb368 0xfe3c78ffe1fc7f1d 0xdff1e3c7ff0fe3f8

def z376 : W := mkw 0x7f7a7e00fad236cc 0x63fbd3f007d691b6 0x7ff07f00fee07fff 0xebff83f807f703ff

def z377 : W := mkw 0x7b970000fc4b0004 0x43dcb80007e25800 0x7fc38000fe038001 0xe3fe1c0007f01c00

def z378 : W := mkw 0x08bf006d05ff4905 0x5045f803682ffa48 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z379 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0x5e3067f8c0e078fa 0x4af1833fc60703c7

def z380 : W := mkw 0x77407e48fb62fee8 0xa3ba03f247db17f7 0xffc07f00ffe3ffff 0xeffe03f807ff1fff

def z381 : W := mkw 0x60eddba600000000 0x13076edd30000000 0x61ffffff00000001 0x7b0ffffff8000000

def z382 : W := mkw 0x008581c00509c020 0x00042c0e00284e01 0xa1cf87c03f1fc0f3 0xbd0e7c3e01f8fe07

def z383 : W := mkw 0x0085000004090000 0x0004280000204800 0x21cc00002e1c0000 0x010e60000170e000

def z384 : W := mkw 0x8440afdb0324dbe0 0x8c22057ed81926df 0x00007fff00007ffe 0x080003fff80003ff

def z385 : W := mkw 0x80c58b8206098260 0x04062c5c10304c13 0xa1cf87003f1f80e3 0xb50e7c3801f8fc07

def z386 : W := mkw 0x8e97a5db556fd9a0 0x8c74bd2edaab7ecd 0xde3fe7ffd1fff8fb 0xfef1ff3ffe8fffc7

def z387 : W := mkw 0x02400a00fa0036c8 0x0012005007d001b6 0x21c01f00fe007fff 0xa90e00f807f003ff

def z388 : W := mkw 0x6028502da0b42d01 0x130142816d05a168 0x603c783fe0fc3f0c 0x4301e3c1ff07e1f8

def z389 : W := mkw 0x7100000000000000 0x0388000000000000 0x7fc0000000000001 0x63fe000000000000

def z390 : W := mkw 0x73000000fa0036c8 0x0398000007d001b6 0x7fc00000fe007fff 0xe3fe000007f003ff

def z391 : W := mkw 0x02850000fcdb0004 0x0014280007e6d800 0xa1cf8000ffff8001 0xb50e7c0007fffc00

def z392 : W := mkw 0x1dd7af9200000002 0x68eebd7c90000000 0x3fcf9fc700000001 0x39fe7cfe38000000

def z393 : W := mkw 0x71280000a8900004 0x4389400005448000 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x7fbf2418fcfb1884 0xcbfdf920c7e7d8c4 0xffffe038ffffb809 0xf7ffff01c7fffdc0

def z395 : W := mkw 0x7fffffb6f8000002 0x7bfffffdb7c00000 0x7ffffffffe000001 0xfbfffffffff00000

def z396 : W := mkw 0x00c58b8204090000 0x00062c5c10204800 0xa1cf9fc73f1f8001 0xbd0e7cfe39f8fc00

def z397 : W := mkw 0x6e3a743cf0f23c81 0x9b71d3a1e78791e4 0x5e306038c0e03808 0x42f18301c60701c0

def z398 : W := mkw 0x80c50a03060d0340 0x040628501830681a 0x21cc1f073e1c47f7 0xa90e60f839f0e23f

def z399 : W := mkw 0x0000818000000000 0x0000040c00000000 0x000387c000000001 0x38001c3e00000000

def z400 : W := mkw 0x7bbf0048fdfbd8a4 0xc3ddf80247efdec5 0xffff8000fffff8fb 0xf7fffc0007ffffc7

def z401 : W := mkw 0x80c58b83060d0340 0x04062c5c1830681a 0x21cf9fc72e1c0705 0x390e7cfe3970e038

def z402 : W := mkw 0x75c5ff8200000000 0x23ae2ffc10000000 0x7fcfffc700000001 0x7bfe7ffe38000000

def z403 : W := mkw 0x7ffffffffdff6d07 0x7bffffffffeffb68 0xffffffffffffff1d 0xfffffffffffffff8

def z404 : W := mkw 0x02000049fdff6d05 0x001000024feffb68 0x80000000ffffff1c 0x8400000007fffff8

def z405 : W := mkw 0x80850041070dc360 0x0404280208386e1b 0xa1cf80003f1fc7f7 0xb50e7c0001f8fe3f

def z406 : W := mkw 0x6028502ca0b02c01 0x1301428165058160 0x603c78ffc0e03809 0x5b01e3c7fe0701c0

def z407 : W := mkw 0x7728742cf8b03c89 0x33b943a167c581e4 0x5e306038c0e03808 0x42f18301c60701c0

def z408 : W := mkw 0x0000506d01246d01 0x1000028368092368 0xa00c78ff211c7f1d 0x9d0063c7f908e3f8

def z409 : W := mkw 0x80000049a7bdef61 0x040000024d3def7b 0x80000000fffffffe 0x8400000007ffffff

def z410 : W := mkw 0x08bf000000000000 0x4045f80000000000 0x003f800000000000 0x1001fc0000000000

def z411 : W := mkw 0x081281d80162c820 0x8840940ec00b1641 0x803387f811e3c0f3 0xbc019c3fc08f1e07

def z412 : W := mkw 0x80c58b83060d8360 0x04062c5c18306c1b 0x21cf9f073e1f87e6 0x210e7cf839f0fc3f

def z413 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0x200c78ff201c7f1c 0x090063c7f900e3f8

def z414 : W := mkw 0x7f3a7400f8d2348c 0x63f9d3a007c691a4 0x5e306000c0e03808 0x42f18300060701c0

def z415 : W := mkw 0x00c58b8202000240 0x00062c5c10100012 0x21cf9fc73e0047f7 0xb90e7cfe39f0023f

def z416 : W := mkw 0x020000485162d8a0 0x80100002428b16c5 0xc03060f8d1e3f8fb 0xde018307c68f1fc7

def z417 : W := mkw 0x7500740000000000 0x23a803a000000000 0x5e00600000000000 0x42f0030000000000

def z418 : W := mkw 0x77007400fa0036c8 0x23b803a007d001b6 0x5e006000fe007ffe 0xc2f0030007f003ff

def z419 : W := mkw 0x80c58bcb072dcb60 0x04062c5e58396e5b 0xe1ffffffffffffff 0xff0fffffffffffff

def z420 : W := mkw 0x71ed5a2600000002 0x738f6ad130000000 0x61fc78ff00000001 0x5b0fe3c7f8000000

def z421 : W := mkw 0x7b120000f8420000 0x03d8900007c21000 0xfff38000ffe38001 0xf7ff9c0007ff1c00

def z422 : W := mkw 0x6e3aa5d8f1f2d8a0 0x8b71d52ec78f96c5 0xfe3fe7f8f1fff8fb 0xfff1ff3fc78fffc7

def z423 : W := mkw 0x06402e00520012c0 0x0032017002900096 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z424 : W := mkw 0x73400a00fa000240 0x039a005007d00012 0x7fc01f00fe0047f7 0xebfe00f807f0023f

def z425 : W := mkw 0x77407e48fb207ec8 0x23ba03f247d903f6 0xfff07ff8ffe07fff 0xffff83ffc7ff03ff

def z426 : W := mkw 0x00000001a0942501 0x000000000d04a128 0x00000000201c0704 0x000000000100e038

def z427 : W := mkw 0x60285025a0942501 0x130142812d04a128 0xe03c1807e1fc0705 0xd701e0c03f0fe038

def z428 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0x9e038700d1e3f8fa 0xa4f01c38068f1fc7

def z429 : W := mkw 0x77c5ff82fa0036c8 0x23be2ffc17d001b6 0x7fcfffc7fe007fff 0xfbfe7ffe3ff003ff

def z430 : W := mkw 0x0e12a59850621880 0x8870952cc28310c4 0x5e33e7f8c0e03809 0x7af19f3fc60701c0

def z431 : W := mkw 0x7dffaf9200000002 0x6beffd7c90000000 0x7fff870000000001 0x73fffc3800000000

def z432 : W := mkw 0x0e12a5d9f1f6fda1 0x8870952ecf8fb7ed 0xde33e7f8f1ffffff 0xfef19f3fc78fffff

def z433 : W := mkw 0x8085818204098020 0x04042c0c10204c01 0x0003800000038000 0x00001c0000001c00

def z434 : W := mkw 0x7dfffff60100c022 0x7befffffb0080601 0xffffffff1103c0f3 0xfffffffff8881e07

def z435 : W := mkw 0x0028002c00b00801 0x1001400160058040 0x0030003800e00000 0x00018001c0070000

def z436 : W := mkw 0x7bbf0000fedb36cc 0x43ddf80007f6d9b6 0xffff8000ffffffff 0xf7fffc0007ffffff

def z437 : W := mkw 0x7d52ff9000000000 0x2bea97fc80000000 0x7ff3fff800000001 0x7bff9fffc0000000

def z438 : W := mkw 0x1fd7af92504290a2 0xe8febd7c92821485 0x1fc38700100380e2 0x20fe1c3800801c07

def z439 : W := mkw 0x9bd78bc35f4fc364 0x44debc5e1afa7e1b 0xbfcf9fc73f1fc7f7 0xbdfe7cfe39f8fe3f

def z440 : W := mkw 0x0000004801204800 0x0000000240090240 0x803000f801e00000 0x14018007c00f0000

def z441 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x3fcf9f0700000000 0x21fe7cf838000000

def z442 : W := mkw 0x60285065a1946501 0x130142832d0ca328 0xa00c18c7211c4715 0x9d0060c63908e238

def z443 : W := mkw 0x7dffffb6a0900002 0x7beffffdb5048000 0xffffffffe1fc0001 0xffffffffff0fe000

def z444 : W := mkw 0x7bbf0041fddf4104 0x43ddf8020feefa08 0xffff98c7ffffc715 0xfffffcc63ffffe38

def z445 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0x5ff38000dee38000 0x62ff9c0006f71c00

def z446 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0x403078ffc0e07f1c 0x4a0183c7fe0703f8

def z447 : W := mkw 0x80c58bc20709c260 0x04062c5e10384e13 0x81c387c01f03c0f3 0xbc0e1c3e00f81e07

def z448 : W := mkw 0x6000500000000000 0x0300028000000000 0x6000780000000001 0x4b0003c000000000

def z449 : W := mkw 0x1fd72e005e4b12cc 0x60feb97002f25896 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z450 : W := mkw 0xffffffc3ffdff7ec 0x67fffffe1ffeffbf 0xffffffc7ffffffff 0xfffffffe3fffffff

def z451 : W := mkw 0x00405a0002002648 0x200202d000100132 0x0000180000000704 0x000000c000000038

def z452 : W := mkw 0x0c12241000000000 0x0860912080000000 0x5e30603800000000 0x42f18301c0000000

def z453 : W := mkw 0x6028506c01204800 0x1301428360090240 0xe03c78ffc1e07819 0xdf01e3c7fe0f03c0

def z454 : W := mkw 0x0e12a5d8fb62fee8 0x8870952ec7db17f7 0xde33e7f8ffe3ffff 0xfef19f3fc7ff1fff

def z455 : W := mkw 0x0c12a5d00100c020 0x0860952e80080601 0xde33e7f81103c0f3 0xfef19f3fc0881e07

def z456 : W := mkw 0x60280000a0900000 0x0301400005048000 0x200c0000201c0000 0x010060000100e000

def z457 : W := mkw 0xfffffff7ff0df7ea 0x7fffffffbff86fbf 0xffffffffff1fffff 0xfffffffffff8ffff

def z458 : W := mkw 0x00c58bc301044100 0x00062c5e18082208 0xa1cf9fc7211c4715 0xbd0e7cfe3908e238

def z459 : W := mkw 0x1300000058000000 0x0098000002c00000 0x1fc000001e000000 0x20fe000000f00000

def z460 : W := mkw 0x0e52afd85362dae0 0x8872957ec29b16d7 0xfff3fff8ffe3ffff 0xffff9fffc7ff1fff

def z461 : W := mkw 0x00400a0002000240 0x0002005000100012 0x01c007001e0000e2 0x200e003800f00007

def z462 : W := mkw 0xfbffdbefffffef65 0x57dffedf7fffff7b 0xffffffffffffffff 0xffffffffffffffff

def z463 : W := mkw 0x60405a00a2002640 0x030202d005100132 0x61c07f00fe007fff 0xeb0e03f807f003ff

def z464 : W := mkw 0x6028506d01b44901 0x13014283680da248 0xe03c78ff01fc0001 0x5f01e3c7f80fe000

def z465 : W := mkw 0x7bbf81c0fddbc024 0x43ddfc0e07eede01 0xffff87c0ffffc0f3 0xfffffc3e07fffe07

def z466 : W := mkw 0x82000049576fdbe0 0x841000024abb7edf 0x80000000fffffffe 0x8400000007ffffff

def z467 : W := mkw 0x1700240058001088 0x20b8012002c00084 0x1e00000000000000 0x00f0000000000000

def z468 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x01c39fc71e03c7f6 0x280e1cfe38f01e3f

def z469 : W := mkw 0xffd7ffdbff6fffe8 0xaffebffedffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z470 : W := mkw 0x683ad1fda1f6ed21 0x9b41d68fed0fb769 0xe03ff8ffe1ffff1d 0xdf01ffc7ff0ffff8

def z471 : W := mkw 0x71685a6dabb46f49 0x338b42d36d5da37a 0xe1fc78ffeffc7f1d 0xdf0fe3c7ff7fe3f8

def z472 : W := mkw 0x00000049a1b46d01 0x000000024d0da368 0xc03060f8e1fc7f1d 0xde018307c70fe3f8

def z473 : W := mkw 0x80ed8bef07bdcb61 0x14076c5f783dee5b 0xa1ff9fff3fffc7f7 0xbd0ffcfff9fffe3f

def z474 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xde33e0f8c1e3b808 0x56f19f07c60f1dc0

def z475 : W := mkw 0x6a3a0000f0d20000 0x0351d00007869000 0xfe3f8000f1ff8001 0xf7f1fc00078ffc00

def z476 : W := mkw 0x7728746df9b47d89 0x33b943a36fcda3ec 0xfe3c78ffe1fc7f1d 0xdff1e3c7ff0fe3f8

def z477 : W := mkw 0x7dffffb7a0942503 0x7beffffdbd04a128 0x7fffffff201c0705 0x7bfffffff900e038

def z478 : W := mkw 0x0400240000000000 0x0020012000000000 0x5e00670000000001 0x6af0033800000000

def z479 : W := mkw 0x0440ffd80320fee8 0xa82207fec01907f7 0x00007ff800007ffe 0x080003ffc00003ff

def z480 : W := mkw 0x62005000fa0036c8 0x0310028007d001b6 0x60007800fe007fff 0xcb0003c007f003ff

def z481 : W := mkw 0x1bbf00005cdb0004 0x40ddf80002e6d800 0x9fff80001fff8000 0x34fffc0000fffc00

def z482 : W := mkw 0x73000000f8000000 0x0398000007c00000 0x7fc00000fe000001 0xe3fe000007f00000

def z483 : W := mkw 0x60280000a0900000 0x0301400005048000 0x40300000c0e00000 0x4201800006070000

def z484 : W := mkw 0x80400a41070dc360 0x0402005208386e1b 0xa1c01f003f1fc7f7 0xad0e00f801f8fe3f

def z485 : W := mkw 0x82000041ffdfc364 0x041000020ffefe1b 0x80000000ffffc7f6 0x8400000007fffe3f

def z486 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xc0306038e1fc7f1c 0xc6018301c70fe3f8

def z487 : W := mkw 0x0812000000420000 0x0040900000021000 0x8033800001e38000 0x14019c00000f1c00

def z488 : W := mkw 0x71000000a8000000 0x0388000005400000 0x21c000002e000000 0x010e000001700000

def z489 : W := mkw 0x0440ffff01246d03 0x382207fff8092368 0x00007fff00007f1c 0x080003fff80003f8

def z490 : W := mkw 0x0a1200485162d8a0 0x80509002428b16c5 0xde338000d1e3f8fb 0xf6f19c00068f1fc7

def z491 : W := mkw 0x1f97a5905c4b90a4 0xc8fcbd2c82e25c85 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z492 : W := mkw 0x00405a2600000002 0x300202d130000000 0x0000180700000000 0x000000c038000000

def z493 : W := mkw 0x6c3af5fda1b46d01 0x1b61d7afed0da368 0xfe3fffffe1fc7f1d 0xfff1ffffff0fe3f8

def z494 : W := mkw 0x0a120000fcdb0004 0x0050900007e6d800 0xde338000ffff8001 0xf6f19c0007fffc00

def z495 : W := mkw 0x0028000000900000 0x0001400000048000 0x803c000001fc0000 0x1401e000000fe000

def z496 : W := mkw 0x1f52afd85b62dae8 0xa8fa957ec2db16d7 0xdff3e7f8dfe3f8fb 0xfeff9f3fc6ff1fc7

def z497 : W := mkw 0x7f7afffdfbf6ffe9 0xbbfbd7ffefdfb7ff 0xffffffffffffffff 0xffffffffffffffff

def z498 : W := mkw 0x71ad0000ac990004 0x438d68000564c800 0xe1fc0000effc0001 0xd70fe000077fe000

def z499 : W := mkw 0x00ad002600000002 0x5005680130000000 0x000c000700000000 0x0000600038000000

def z500 : W := mkw 0x7f527e00fa4236c8 0x23fa93f007d211b6 0xfff3ff00ffe3ffff 0xffff9ff807ff1fff

def z501 : W := mkw 0x7f12a5d8f962d8a0 0x8bf8952ec7cb16c5 0xfff3e7f8ffe3f8fb 0xffff9f3fc7ff1fc7

def z502 : W := mkw 0x7fffffd8fffbfeec 0xebfffffec7ffdff7 0xfffffff8ffffffff 0xffffffffc7ffffff

def z503 : W := mkw 0x6028506ca1b06c01 0x13014283650d8360 0xc03060f8c1e07819 0xde018307c60f03c0

def z504 : W := mkw 0x7bbf81b6fcdb0006 0x5bddfc0db7e6d800 0xffff80ffffff8001 0xf7fffc07fffffc00

def z505 : W := mkw 0x000081c00100c020 0x0000040e00080601 0x000007c0000040f2 0x0800003e00000207

def z506 : W := mkw 0xf1eddbe7070dc362 0x778f6edf38386e1b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z507 : W := mkw 0xf1c55a03ae0d2748 0x278e2ad01d70693a 0x21cc18072e1c0704 0x010e60c03970e038

def z508 : W := mkw 0x7ffffffefb62feea 0xfbfffffff7db17f7 0xffffffffffe3ffff 0xffffffffffff1fff

def z509 : W := mkw 0x7fbfa590fcdb0004 0x4bfdfd2c87e6d800 0xffffe7f8ffff8001 0xffffff3fc7fffc00

def z510 : W := mkw 0x0a1281d85162c820 0x8850940ec28b1641 0xde3380f8d1e38001 0xf6f19c07c68f1c00

def z511 : W := mkw 0x0812819000000000 0x0840940c80000000 0x003380f800000000 0x10019c07c0000000

def z512 : W := mkw 0x60280049a1b46d01 0x030140024d0da368 0xe03c0000e1fc7f1d 0xd701e000070fe3f8

def z513 : W := mkw 0x79ff8b8200000000 0x43cffc5c10000000 0x7fff9fc700000001 0x7bfffcfe38000000

def z514 : W := mkw 0x1dd7af9200000002 0x68eebd7c90000000 0x5ff3e7f800000001 0x7aff9f3fc0000000

def z515 : W := mkw 0x7dffffff01b44903 0x7beffffff80da248 0xffffffff01fc0001 0x7ffffffff80fe000

def z516 : W := mkw 0x7dffffb6020036ca 0x7beffffdb01001b6 0x7fffffff00007fff 0x7bfffffff80003ff

def z517 : W := mkw 0x00408b8200000000 0x0002045c10000000 0x00001fc700000000 0x080000fe38000000

def z518 : W := mkw 0x000081d80120c820 0x8800040ec0090641 0x000000f800000000 0x00000007c0000000

def z519 : W := mkw 0x0000000000000000 0x0000000000000000 0x2000180020004715 0x890000c001000238

def z520 : W := mkw 0x7d7a7e3400000002 0x7bebd3f1a0000000 0x7ff07f3800000001 0x6bff83f9c0000000

def z521 : W := mkw 0x7f52ff90fa0036c8 0x2bfa97fc87d001b6 0x7ff3fff8fe007fff 0xfbff9fffc7f003ff

def z522 : W := mkw 0x80408bc30304c360 0x0402045e1818261b 0xa00c1fc7211c47f7 0x9d0060fe3908e23f

def z523 : W := mkw 0x00ad000004990004 0x400568000024c800 0x000c0000001c0000 0x000060000000e000

def z524 : W := mkw 0x8ad78bc3574fc360 0x0456bc5e1aba7e1b 0xffff9fc7ffffc7f7 0xfffffcfe3ffffe3f

def z525 : W := mkw 0x7bff0a00fedb0244 0x43dff85007f6d812 0xffff9f00ffffc7f7 0xfffffcf807fffe3f

def z526 : W := mkw 0x6028d1eda1b4ed21 0x1301468f6d0da769 0xe03ffffff1ffffff 0xff01ffffff8fffff

def z527 : W := mkw 0xe0ed5a6fa7bd6f41 0x17076ad37d3deb7a 0xe1fc78ffeffc7f1d 0xdf0fe3c7ff7fe3f8

def z528 : W := mkw 0x8440fff70304c362 0x3c2207ffb818261b 0x00007fff000047f6 0x080003fff800023f

def z529 : W := mkw 0x0c12a5d80162d8a0 0x8860952ec00b16c5 0x8033e7f801e3f8fa 0x1c019f3fc00f1fc7

def z530 : W := mkw 0x0028006d01b44901 0x10014003680da248 0xa03c18ff21fc4715 0x9d01e0c7f90fe238

def z531 : W := mkw 0x79ffdbb600000002 0x7bcffeddb0000000 0x21ff98ff00000000 0x110ffcc7f8000000

def z532 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xa1cf98c72f1f8704 0x150e7cc63978fc38

def z533 : W := mkw 0x80400a0302040340 0x040200501810201a 0x0000180700000704 0x000000c038000038

def z534 : W := mkw 0x0440fffe0120d8a2 0xb82207fff00906c5 0x00007fff000078fa 0x080003fff80003c7

def z535 : W := mkw 0x0e12241050421080 0x8870912082821084 0x1e00000000000000 0x00f0000000000000

def z536 : W := mkw 0x7dfffffe0120d8a2 0xfbeffffff00906c5 0x7fffffff000078fb 0x7bfffffff80003c7

def z537 : W := mkw 0x0e12a5d05142d0a0 0x8870952e828a1685 0x9e0387c01103c0f3 0xbcf01c3e00881e07

def z538 : W := mkw 0x6468ffffa1b46d03 0x3b2347fffd0da368 0xe03c7fffe1fc7f1d 0xdf01e3ffff0fe3f8

def z539 : W := mkw 0x7fd77e00fe4b36cc 0x63febbf007f259b6 0x7fc3ff00fe03ffff 0xebfe1ff807f01fff

def z540 : W := mkw 0x7dff7e3600000002 0x7beffbf1b0000000 0x7ffc783f00000000 0x43ffe3c1f8000000

def z541 : W := mkw 0x0e12240050421080 0x0070912002821084 0xde33e700d1e3f8fb 0xfef19f38068f1fc7

def z542 : W := mkw 0x79bf000004090000 0x43cdf80000204800 0xffff80003f1f8001 0xf7fffc0001f8fc00

def z543 : W := mkw 0x800081c1070dc360 0x0400040e08386e1b 0x800387c03f1fc7f7 0xbc001c3e01f8fe3f

def z544 : W := mkw 0x7f527e18fa623ec8 0xabfa93f0c7d311f6 0x7ff07f38fee07fff 0xebff83f9c7f703ff

def z545 : W := mkw 0x0400743400000002 0x382003a1a0000000 0x0000603800000000 0x00000301c0000000

def z546 : W := mkw 0x0cd7af9200000000 0x0866bd7c90000000 0x7fffffff00000001 0x7bfffffff8000000

def z547 : W := mkw 0xfbff0a03fedf0344 0x47dff8501ff6f81a 0xffff9807ffff8705 0xf7fffcc03ffffc38

def z548 : W := mkw 0x71ed5a27a0942503 0x738f6ad13d04a128 0x21cc1807201c0704 0x010e60c03900e038

def z549 : W := mkw 0x7328506df9b46d01 0x139942836fcda368 0xfffc78fffffc7f1d 0xffffe3c7ffffe3f8

def z550 : W := mkw 0x9dd7af9206098262 0x6ceebd7c90304c13 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z551 : W := mkw 0x1d12241000000002 0x68e8912080000000 0x1e00000000000000 0x00f0000000000000

def z552 : W := mkw 0x0e12a59050420000 0x0870952c82821000 0xde33e7f8d1e38001 0xfef19f3fc68f1c00

def z553 : W := mkw 0xeefffffff7ffffe1 0x9f77ffffffbfffff 0xffffffffffffffff 0xffffffffffffffff

def z554 : W := mkw 0x64407e00a20036c8 0x232203f0051001b6 0x60007f00e0007fff 0xcb0003f8070003ff

def z555 : W := mkw 0x08bf000004db0004 0x4045f8000026d800 0xa1ff80003fff8001 0xb50ffc0001fffc00

def z556 : W := mkw 0x0000506da1b46d01 0x100002836d0da368 0x800078ffe1fc7f1c 0x8c0003c7ff0fe3f8

def z557 : W := mkw 0x0000502500042501 0x1000028128002128 0x0000180700000704 0x000000c038000038

def z558 : W := mkw 0x0812001800620800 0x88409000c0031040 0x0030003800e00000 0x00018001c0070000

def z559 : W := mkw 0x0e12a59050001080 0x0870952c82800084 0x5e33e7f8d00078fb 0xfaf19f3fc68003c7

def z560 : W := mkw 0x7bbf0048fdfb4804 0x43ddf80247efda40 0xffffe0f8fffff819 0xffffff07c7ffffc0

def z561 : W := mkw 0x75407e00aa0036c8 0x23aa03f0055001b6 0x21c07f002e007ffe 0x090e03f8017003ff

def z562 : W := mkw 0x75edffb600000002 0x7baf6ffdb0000000 0x21cc7fff00000000 0x090e63fff8000000

def z563 : W := mkw 0x77ed7e00fe9936cc 0x63bf6bf007f4c9b6 0x7fcc7f00fe1c7fff 0xebfe63f807f0e3ff

def z564 : W := mkw 0x0e52ffd85362fee8 0xa87297fec29b17f7 0xde33fff8d1e3ffff 0xfef19fffc68f1fff

def z565 : W := mkw 0x77687e2cfab03ec9 0x33bb43f167d581f6 0x7ff07f38fee07fff 0xebff83f9c7f703ff

def z566 : W := mkw 0x00400a4103044340 0x000200520818221a 0xa1cc1fc73f1c47f7 0xbd0e60fe39f8e23f

def z567 : W := mkw 0x7fffffb65c4b0006 0x7bfffffdb2e25800 0x7fffffff1e038001 0x7bfffffff8f01c00

def z568 : W := mkw 0x7d3a747da1b46d03 0x7be9d3a3ed0da368 0xfe3c78ffe1fc7f1d 0xdff1e3c7ff0fe3f8

def z569 : W := mkw 0x71005000a8002408 0x2388028005400120 0x0000000000000000 0x0000000000000000

def z570 : W := mkw 0x0812819000428020 0x8840940c80021401 0x0003800000038000 0x00001c0000001c00

def z571 : W := mkw 0x7fbf2400fcdb1084 0x43fdf92007e6d884 0xffffe700fffff8fb 0xffffff3807ffffc7

def z572 : W := mkw 0x7dd7ff9200000002 0x6beebffc90000000 0x7fc3ff0000000001 0x6bfe1ff800000000

def z573 : W := mkw 0x8000000006098260 0x0400000000304c13 0x000000001e0380e2 0x0000000000f01c07

def z574 : W := mkw 0x80c58b8206098260 0x04062c5c10304c13 0x21cf9fc71e0380e3 0x390e7cfe38f01c07

def z575 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x3fc01f003e0007e6 0x21fe00f801f0003f

def z576 : W := mkw 0xf1ed8bc3af9dc364 0x478f6c5e1d7cee1b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z577 : W := mkw 0x7d3af5b400000002 0x7be9d7ada0000000 0x5e33e7f800000001 0x7af19f3fc0000000

def z578 : W := mkw 0x00c50a0006090240 0x0006285000304812 0xa1cf9f003f1fc7f7 0xbd0e7cf801f8fe3f

def z579 : W := mkw 0x84c5ffc3070df7e8 0x24262ffe18386fbf 0xa1cfffc73f1fffff 0xbd0e7ffe39f8ffff

def z580 : W := mkw 0x0440ffb6020036ca 0x382207fdb01001b6 0x00007fff00007ffe 0x080003fff80003ff

def z581 : W := mkw 0x7f3a7434f8d20006 0x7bf9d3a1a7c69000 0x5e306038c0e00000 0x42f18301c6070000

def z582 : W := mkw 0x7fffffb6f8d20006 0x7bfffffdb7c69000 0x7fffffffc0e00001 0x7bfffffffe070000

def z583 : W := mkw 0x808581c3050dc120 0x04042c0e18286e09 0xa1cf80c73f1f8001 0xb50e7c0639f8fc00

def z584 : W := mkw 0x0600240050001080 0x0030012002800084 0x1e000700100000e2 0x20f0003800800007

def z585 : W := mkw 0x7ffffffffbb47fcb 0x7bffffffffdda3fe 0xfffffffffffc7fff 0xffffffffffffe3ff

def z586 : W := mkw 0x77407e49fbb47fc9 0x23ba03f24fdda3fe 0xffc07f00fffc7fff 0xeffe03f807ffe3ff

def z587 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x5fc06700de0038ea 0x62fe033806f001c7

def z588 : W := mkw 0x083a81fd01f6c921 0x9841d40fe80fb649 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z589 : W := mkw 0x60005000a0002400 0x0300028005000120 0x2000180020000704 0x010000c001000038

def z590 : W := mkw 0x75ed7e2600000002 0x73af6bf130000000 0x7fcc7f0700000001 0x6bfe63f838000000

def z591 : W := mkw 0x0e12f5fd5166fda1 0x987097afea8b37ed 0xde33ffffd1e3ffff 0xfef19ffffe8f1fff

def z592 : W := mkw 0x80850003040d0100 0x0404280018206808 0x000c0007001c0000 0x000060003800e000

def z593 : W := mkw 0x00000000aa002648 0x0000000005500132 0x000000002e000704 0x0000000001700038

def z594 : W := mkw 0x71ad5025ac9d2505 0x538d6a812d64e928 0x21cc18072e1c0704 0x010e60c03970e038

def z595 : W := mkw 0xe0ed5a27a69d2741 0x17076ad13d34e93a 0x21cc18072e1c0704 0x010e60c03970e038

def z596 : W := mkw 0x0400f5fd0124fda1 0x982007afe80927ed 0x00007fff00007ffe 0x080003fff80003ff

def z597 : W := mkw 0x0028002400000000 0x1001400120000000 0x003c00ff00000000 0x1001e007f8000000

def z598 : W := mkw 0x7dffffbea0b02c03 0x7beffffdf5058160 0x7fffffffc0e03809 0x7bfffffffe0701c0

def z599 : W := mkw 0x0e12245851625880 0x88709122c28b12c4 0xde3060f8c1e07819 0xdef18307c60f03c0

def z600 : W := mkw 0x7b3a0000f8d20004 0x43d9d00007c69000 0xfe3c0000e1fc0001 0xd7f1e000070fe000

def z601 : W := mkw 0x80c5dbef072def61 0x14062edf78396f7b 0xa1cfffff3f1fffff 0xbd0e7ffff9f8ffff

def z602 : W := mkw 0x7ffffffefdfbd8a6 0xfbfffffff7efdec5 0xfffffffffffff8fb 0xffffffffffffffc7

def z603 : W := mkw 0x7fff2e00fedb12cc 0x63fff97007f6d896 0xffff8700ffff80e3 0xf7fffc3807fffc07

def z604 : W := mkw 0x15402e0000000000 0x20aa017000000000 0x1fc0070000000000 0x20fe003800000000

def z605 : W := mkw 0x6228506dfdff6d05 0x131142836feffb68 0xe03c78ffffffff1d 0xdf01e3c7fffffff8

def z606 : W := mkw 0x6028502ca0b02c01 0x1301428165058160 0xe03c6038e1fc3809 0xd701e301c70fe1c0

def z607 : W := mkw 0x0000004901b44901 0x00000002480da248 0x8000000001fc0000 0x04000000000fe000

def z608 : W := mkw 0x0e12a590504290a0 0x8870952c82821485 0x5e33e7f8100380e3 0x7af19f3fc0801c07

def z609 : W := mkw 0xf3c58bc3ff0dc360 0x079e2c5e1ff86e1b 0xffcf9fc7ff1fc7f7 0xfffe7cfe3ff8fe3f

def z610 : W := mkw 0x0e12241850621880 0x88709120c28310c4 0x5e306738d0e078fb 0xeaf18339c68703c7

def z611 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xa03c18ff21fc0704 0x1501e0c7f90fe038

def z612 : W := mkw 0x04407e0000000000 0x202203f000000000 0x00007f0000000000 0x080003f800000000

def z613 : W := mkw 0x0e3aa5fd51f6d9a1 0x9871d52fea8fb6cd 0xde3fe7ffd1fff8fb 0xfef1ff3ffe8fffc7

def z614 : W := mkw 0x0400740000003488 0x202003a0000001a4 0x0000600000003808 0x00000300000001c0

def z615 : W := mkw 0xf9ff8bc3070dc360 0x47cffc5e18386e1b 0xffff9fc73f1fc7f7 0xfffffcfe39f8fe3f

def z616 : W := mkw 0x0000004801204800 0x0000000240090240 0x80000000c1e07818 0x84000000060f03c0

def z617 : W := mkw 0x000081c00100c020 0x0000040e00080601 0x800380c001038000 0x14001c0600081c00

def z618 : W := mkw 0x000081b600000002 0x1800040db0000000 0x000000ff00000000 0x00000007f8000000

def z619 : W := mkw 0x0000000004db0004 0x000000000026d800 0x8000000001ff8000 0x04000000000ffc00

def z620 : W := mkw 0x1f97a5d85d6bd8a4 0xc8fcbd2ec2eb5ec5 0xdff3e7f8dfe3f8fb 0xfeff9f3fc6ff1fc7

def z621 : W := mkw 0xf7407e41ff0df7e8 0x27ba03f20ff86fbf 0xffc07f00ff1fffff 0xeffe03f807f8ffff

def z622 : W := mkw 0x0000818000008020 0x0000040c00000401 0x00038700100380e2 0x20001c3800801c07

def z623 : W := mkw 0x0000506d01246d01 0x1000028368092368 0xc03078ffc1e07f1d 0xde0183c7fe0f03f8

def z624 : W := mkw 0x0abf0000fcdb0004 0x4055f80007e6d800 0x803f8000ffff8000 0x9401fc0007fffc00

def z625 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x81cf87c71f1f80e2 0x340e7c3e38f8fc07

def z626 : W := mkw 0x0000004901246d01 0x0000000248092368 0x0000000000007f1c 0x00000000000003f8

def z627 : W := mkw 0x75687e6da1b46d01 0x33ab43f36d0da368 0xfffc7fffe1fc7f1d 0xffffe3ffff0fe3f8

def z628 : W := mkw 0x77007400f8003488 0x23b803a007c001a4 0x7fc06000fe003809 0xe3fe030007f001c0

def z629 : W := mkw 0x66007400f0003480 0x033003a0078001a4 0x7e007f00f0007fff 0xebf003f8078003ff

def z630 : W := mkw 0x020000005a0012c8 0x0010000002d00096 0x000000001e0000e2 0x0000000000f00007

def z631 : W := mkw 0x00850041050d4100 0x0004280208286a08 0xa1cf98c73f1fc715 0xbd0e7cc639f8fe38

def z632 : W := mkw 0x73000000f8000000 0x0398000007c00000 0x5e000000c0000000 0x42f0000006000000

def z633 : W := mkw 0x7bff5a00fedb264c 0x63dffad007f6d932 0xffff9800ffff8705 0xf7fffcc007fffc38

def z634 : W := mkw 0x79ff5a2600000002 0x73cffad130000000 0x7fff980700000001 0x73fffcc038000000

def z635 : W := mkw 0x79bf0000ac990004 0x43cdf8000564c800 0x7fff80002e1c0001 0x73fffc000170e000

def z636 : W := mkw 0x80c58bcba7bdef61 0x04062c5e5d3def7b 0xa1cf9fc7ffffffff 0xbd0e7cfe3fffffff

def z637 : W := mkw 0x17402e005a0012c8 0x20ba017002d00096 0x3fc01f003e0047f7 0xa9fe00f801f0023f

def z638 : W := mkw 0x7fbfa5d85162d8a0 0xcbfdfd2ec28b16c5 0xffffe7f8d1e3f8fb 0xffffff3fc68f1fc7

def z639 : W := mkw 0x081281d80162c820 0x8840940ec00b1641 0xc033e0f8c1e3f819 0xde019f07c60f1fc0

def z640 : W := mkw 0x60285024a0900000 0x1301428125048000 0xe03c78ffe1fc0001 0xdf01e3c7ff0fe000

def z641 : W := mkw 0x8e12a5d9576fdbe0 0x8c70952ecabb7edf 0xde33e7f8ffffffff 0xfef19f3fc7ffffff

def z642 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0x3fcf80003e1f8000 0x21fe7c0001f0fc00

def z643 : W := mkw 0x6428f5fda1b4fda1 0x9b2147afed0da7ed 0xe03c7fffe1fc7fff 0xdf01e3ffff0fe3ff

def z644 : W := mkw 0x68bf506da5ff6d05 0x5345fa836d2ffb68 0xe03ff8ffe1ffff1d 0xdf01ffc7ff0ffff8

def z645 : W := mkw 0x04c5ffb600000002 0x38262ffdb0000000 0x21cfffff00000001 0x390e7ffff8000000

def z646 : W := mkw 0x0600244851205880 0x00300122428902c4 0xde3067f8d1e078fb 0xfef1833fc68f03c7

def z647 : W := mkw 0x0000000000000000 0x0000000000000000 0x200c18c700000001 0x190060c638000000

def z648 : W := mkw 0x75407e0002000240 0x23aa03f000100012 0x7fc07f003e0047f7 0xebfe03f801f0023f

def z649 : W := mkw 0x118500000c090004 0x408c280000604800 0x01c000000e000000 0x000e000000700000

def z650 : W := mkw 0x82c58bc3ffdfc364 0x04162c5e1ffefe1b 0xa1cf9fc7ffffc7f7 0xbd0e7cfe3ffffe3f

def z651 : W := mkw 0x06407e00520036c8 0x203203f0029001b6 0x5e007f00d0007fff 0xeaf003f8068003ff

def z652 : W := mkw 0x88ff8bc307dfc364 0x4447fc5e183efe1b 0xa1ff9fc73fffc7f7 0xbd0ffcfe39fffe3f

def z653 : W := mkw 0x0600240050001080 0x0030012002800084 0x5e006000c0003808 0x42f00300060001c0

def z654 : W := mkw 0x000000480162c820 0x80000002400b1641 0x8000000001e38000 0x04000000000f1c00

def z655 : W := mkw 0x68bfd1ffa1b46d03 0x5b45fe8ffd0da368 0xe03ff8ffe1fc7f1d 0xdf01ffc7ff0fe3f8

def z656 : W := mkw 0x0600a5c05100d0a0 0x0030052e02880685 0xde03e7c0d103f8fb 0xfef01f3e06881fc7

def z657 : W := mkw 0x77407e00f8000000 0x23ba03f007c00000 0x7fc07f00fe000001 0xebfe03f807f00000

def z658 : W := mkw 0x000000480120d8a0 0x80000002400906c5 0x00000000000078fa 0x00000000000003c7

def z659 : W := mkw 0x7bbf0000f8000000 0x43ddf80007c00000 0x7fff8000fe000001 0xf3fffc0007f00000

def z660 : W := mkw 0x88ff8bf7070dc362 0x5c47fc5fb8386e1b 0xa1ff9fff3f1fc7f7 0xbd0ffcfff9f8fe3f

def z661 : W := mkw 0x60ad506da5bd6d01 0x13056a836d2deb68 0xe1fff8ffffffff1d 0xff0fffc7fffffff8

def z662 : W := mkw 0x00000000ac990004 0x000000000564c800 0x000000002e1c0000 0x000000000170e000

def z663 : W := mkw 0xe0ed8bc3a79dc360 0x07076c5e1d3cee1b 0xe1ff9fc7ffffc7f7 0xff0ffcfe3ffffe3f

def z664 : W := mkw 0x7bbf5025fcdf2505 0x53ddfa812fe6f928 0xffff9807ffff8705 0xf7fffcc03ffffc38

def z665 : W := mkw 0x73850000fc090000 0x039c280007e04800 0xffcf8000ff1f8001 0xf7fe7c0007f8fc00

def z666 : W := mkw 0x04407e6d03247fc9 0x302203f3681923fe 0x00007fff00007ffe 0x080003fff80003ff

def z667 : W := mkw 0x00000008a0b02c01 0x0000000045058160 0x00000000c0e03808 0x00000000060701c0

def z668 : W := mkw 0x0e12a5d8fdfbd8a4 0x8870952ec7efdec5 0xde33e7f8fffff8fb 0xfef19f3fc7ffffc7

def z669 : W := mkw 0x02000000f8d20004 0x0010000007c69000 0x00000000c0e00000 0x0000000006070000

def z670 : W := mkw 0x7ffffffff1f6fda3 0xfbffffffff8fb7ed 0xfffffffff1ffffff 0xffffffffff8fffff

def z671 : W := mkw 0x73ad0000fcdb0004 0x439d680007e6d800 0xa1cc0000ffff8000 0x850e600007fffc00

def z672 : W := mkw 0x80c50a43070d4340 0x0406285218386a1a 0xa1cc18c72f1c4715 0x9d0e60c63978e238

def z673 : W := mkw 0x80ad81ef05bdc921 0x14056c0f782dee49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z674 : W := mkw 0x97c5af825e0992e8 0x24be2d7c12f04c97 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z675 : W := mkw 0x80408bc3070dc360 0x0402045e18386e1b 0x80001fc73f1fc7f6 0x8c0000fe39f8fe3f

def z676 : W := mkw 0x00400a0000000000 0x0002005000000000 0x21c01f0000000001 0x290e00f800000000

def z677 : W := mkw 0x7bff8b82fcdb0004 0x43dffc5c17e6d800 0xffff9fc7ffff8001 0xfffffcfe3ffffc00

def z678 : W := mkw 0x0000000800200800 0x0000000040010040 0x40306038c0e03808 0x42018301c60701c0

def z679 : W := mkw 0x88d78bdb076fcb60 0x8c46bc5ed83b7e5b 0xa1ff9fff3fffc7f7 0xbd0ffcfff9fffe3f

def z680 : W := mkw 0x000081c80120c820 0x0000040e40090641 0xc033e7f8d1e3f8fb 0xfe019f3fc68f1fc7

def z681 : W := mkw 0x0000000000000000 0x0000000000000000 0x8003800011038001 0xb4001c0000881c00

def z682 : W := mkw 0x7dbfa59000000000 0x4bedfd2c80000000 0x7fffe7f800000001 0x7bffff3fc0000000

def z683 : W := mkw 0x083a000000d20004 0x4041d00000069000 0x0030000000e00000 0x0001800000070000

def z684 : W := mkw 0x80000041050dc120 0x0400000208286e09 0x80000000011f8000 0x040000000008fc00

def z685 : W := mkw 0x80c58bc3050dc120 0x04062c5e18286e09 0xa1cf9fc7011f8001 0x3d0e7cfe3808fc00

def z686 : W := mkw 0xfdfffff7050dc122 0x7fefffffb8286e09 0xffffffff011f8001 0x7ffffffff808fc00

def z687 : W := mkw 0x0200000050000000 0x0010000002800000 0x5e000000d0000001 0xe2f0000006800000

def z688 : W := mkw 0x80c50a43070dc360 0x0406285218386e1b 0xa1cc18073f1fc7f6 0x850e60c039f8fe3f

def z689 : W := mkw 0x0000000000000000 0x0000000000000000 0xa00c0000211c0001 0x950060000108e000

def z690 : W := mkw 0xe028506da7bdef61 0x170142836d3def7b 0xe03c78ffffffffff 0xdf01e3c7ffffffff

def z691 : W := mkw 0x77ed7e26fa0036ca 0x73bf6bf137d001b6 0x7fcc7f07fe007fff 0xebfe63f83ff003ff

def z692 : W := mkw 0x1997000000000000 0x40ccb80000000000 0x1fc3800000000000 0x20fe1c0000000000

def z693 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x5e007f00c0007ffe 0x4af003f8060003ff

def z694 : W := mkw 0x82c58bcb576fdbe0 0x84162c5e5abb7edf 0xa1cf9fc7ffffffff 0xbd0e7cfe3fffffff

def z695 : W := mkw 0xe068dbefa3b4ef61 0x170346df7d1da77b 0xe03c7fffe1fc7fff 0xdf01e3ffff0fe3ff

def z696 : W := mkw 0x060024485162d8a0 0x80300122428b16c5 0xde006700d1e3f8fb 0xeef00338068f1fc7

def z697 : W := mkw 0x0000006d01244901 0x1000000368092248 0x000000ff00000000 0x00000007f8000000

def z698 : W := mkw 0x00400a0002000240 0x0002005000100012 0x00001f00000047f6 0x080000f80000023f

def z699 : W := mkw 0x0400240000001080 0x0020012000000084 0x00006700000078fa 0x08000338000003c7

def z700 : W := mkw 0x73ad0000fc990004 0x439d680007e4c800 0x7fcc0000fe1c0001 0xe3fe600007f0e000

def z701 : W := mkw 0x00000000020036c8 0x00000000001001b6 0x0000000000007ffe 0x00000000000003ff

def z702 : W := mkw 0x60280041a1944100 0x030140020d0ca208 0xe03c18c7e1fc4715 0xdf01e0c63f0fe238

def z703 : W := mkw 0x0ebfa5d855fbd8a4 0xc875fd2ec2afdec5 0xde3fe7f8d1fff8fb 0xfef1ff3fc68fffc7

def z704 : W := mkw 0x0a12000050420000 0x0050900002821000 0x1e03800010038000 0x20f01c0000801c00

def z705 : W := mkw 0x6028502ca0b02c01 0x1301428165058160 0x60307838e0e07f1d 0xcb0183c1c70703f8

def z706 : W := mkw 0x0e12241850621880 0x88709120c28310c4 0xde33e038d1e3b809 0xf6f19f01c68f1dc0

def z707 : W := mkw 0x80c58b83060d8360 0x04062c5c18306c1b 0x21cf9f073e1fc7f7 0xa90e7cf839f0fe3f

def z708 : W := mkw 0x9fd7af92564b92e2 0xecfebd7c92b25c97 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z709 : W := mkw 0x79ffdba600000000 0x53cffedd30000000 0x7fffffff00000001 0x7bfffffff8000000

def z710 : W := mkw 0xfd3a7475070dc362 0x7fe9d3a3a8386e1b 0xde3060383f1fc7f6 0xc6f18301c1f8fe3f

def z711 : W := mkw 0x7dffffb600900002 0x7beffffdb0048000 0xffffffff01fc0001 0x7ffffffff80fe000

def z712 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x3fff9fff00000000 0x31fffcfff8000000

def z713 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xe1ff9fc7ffffc7f7 0xff0ffcfe3ffffe3f

def z714 : W := mkw 0x7d3af5b400000002 0x7be9d7ada0000000 0x7e3fffff00000001 0x7bf1fffff8000000

def z715 : W := mkw 0x60005049a1246d00 0x030002824d092368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z716 : W := mkw 0x7128506da9b46d05 0x538942836d4da368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z717 : W := mkw 0x73405a00fa002640 0x039a02d007d00132 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z718 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xa1cf9fc73f1f87e6 0x350e7cfe39f8fc3f

def z719 : W := mkw 0x8ed72e1b566f1bc0 0x8c76b970dab378de 0x7ffc783feefc3f0c 0x43ffe3c1ff77e1f8

def z720 : W := mkw 0x02000049fdff4905 0x001000024feffa48 0x80000000ffff8000 0x8400000007fffc00

def z721 : W := mkw 0x77407e00fa9036c8 0x23ba03f007d481b6 0xffc07f00fffc7fff 0xeffe03f807ffe3ff

def z722 : W := mkw 0x75407e49a1b46d01 0x23aa03f24d0da368 0xffc07f00e1fc7f1d 0xeffe03f8070fe3f8

def z723 : W := mkw 0x7dffffb600428022 0xfbeffffdb0021401 0x7fffffff00038001 0x7bfffffff8001c00

def z724 : W := mkw 0x6c3a743400000000 0x1b61d3a1a0000000 0x7e3c78ff00000001 0x5bf1e3c7f8000000

def z725 : W := mkw 0x0600a5c85120d8a0 0x0030052e428906c5 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z726 : W := mkw 0x08bf81b600000002 0x5845fc0db0000000 0x5e3f80ff00000001 0x72f1fc07f8000000

def z727 : W := mkw 0x77407e005a0036c8 0x23ba03f002d001b6 0x7fc07f001e007fff 0x6bfe03f800f003ff

def z728 : W := mkw 0xf785f5c3fd0df5a8 0x27bc2fae1fe86fad 0xde0fe0c7c11fb808 0x56f07f063e08fdc0

def z729 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xe1ffffff3f1fc7f7 0xff0ffffff9f8fe3f

def z730 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffff98c7ffff8001 0xfffffcc63ffffc00

def z731 : W := mkw 0x0abf81b6fa0036ca 0x5855fc0db7d001b6 0x003f80fffe007ffe 0x9001fc07fff003ff

def z732 : W := mkw 0x7dd7ff9200000000 0x2beebffc90000000 0x7fffffff00000001 0x7bfffffff8000000

def z733 : W := mkw 0x17407e005a0036c8 0x20ba03f002d001b6 0x3fc07f003e007fff 0xa9fe03f801f003ff

def z734 : W := mkw 0xf1ed5a27a69d2743 0x778f6ad13d34e93a 0x21cc18072e1c0704 0x010e60c03970e038

def z735 : W := mkw 0x9fd7af925e4b92e4 0xccfebd7c92f25c97 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z736 : W := mkw 0x77402e00fa0036c8 0x23ba017007d001b6 0x7fc00700fe007fff 0xe3fe003807f003ff

def z737 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x3fc07f003e007ffe 0x29fe03f801f003ff

def z738 : W := mkw 0x02000049f1f67d81 0x801000024f8fb3ec 0x80000000e1fc7f1c 0x84000000070fe3f8

def z739 : W := mkw 0x82000049ffbdffe9 0x041000024ffdefff 0x80000000fffffffe 0x8400000007ffffff

def z740 : W := mkw 0x7bbf0000fcdb1084 0x43ddf80007e6d884 0xffff8000fffff8fb 0xf7fffc0007ffffc7

def z741 : W := mkw 0x7bbf5000fcdb2404 0x43ddfa8007e6d920 0xffffe000ffffb809 0xf7ffff0007fffdc0

def z742 : W := mkw 0x79bf0000acdb0004 0x43cdf8000566d800 0xffff80002fff8001 0x77fffc00017ffc00

def z743 : W := mkw 0x1dffafb600000002 0x78effd7db0000000 0x5fffe7ff00000001 0x7affff3ff8000000

def z744 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xe03c78ffe1fc3f0c 0x5701e3c7ff0fe1f8

def z745 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffff8000efff8000 0x57fffc00077ffc00

def z746 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x7fc07f00ee007ffe 0x4bfe03f8077003ff

def z747 : W := mkw 0x1dd7afdba1b46d03 0x68eebd7edd0da368 0x9fc38700e1fc7f1c 0xa4fe1c38070fe3f8

def z748 : W := mkw 0x1b9700005cdb0004 0x40dcb80002e6d800 0x9fc380001fff8000 0x24fe1c0000fffc00

def z749 : W := mkw 0x79bf81b600000002 0x5bcdfc0db0000000 0x5e3f80ff00000000 0x52f1fc07f8000000

def z750 : W := mkw 0x00408bc10304c360 0x0002045e0818261b 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z751 : W := mkw 0xfb7a8bc3fbd6c364 0x47dbd45e1fdeb61b 0x5e301fc7c0e047f6 0x4af180fe3e07023f

def z752 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xbfcf8000ffff8000 0xa5fe7c0007fffc00

def z753 : W := mkw 0x1b9700005c4b0004 0x40dcb80002e25800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z754 : W := mkw 0x79bfd1b600000002 0x5bcdfe8db0000000 0x7ffff8ff00000001 0x7bffffc7f8000000

def z755 : W := mkw 0x80c58b83060d8360 0x04062c5c18306c1b 0xa1cf9f073f1f87e7 0xb50e7cf839f8fc3f

def z756 : W := mkw 0x7952dbd8ab62ee68 0xabca96dec55b1773 0xa1f398f82fe38704 0x150f9cc7c17f1c38

def z757 : W := mkw 0x17682e6d5bb45bc9 0x30bb41736adda2de 0x9ffc07ff1ffc00e2 0x34ffe03ff8ffe007

def z758 : W := mkw 0x75407e2400000000 0x33aa03f120000000 0x7fc07fff00000001 0x6bfe03fff8000000

def z759 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x5fc06700fe007ffe 0xe2fe033807f003ff

def z760 : W := mkw 0x62285024fa0036c8 0x1311428127d001b6 0x603c78fffe007fff 0xdb01e3c7fff003ff

def z761 : W := mkw 0xe0eddbaea6b9ae61 0x17076edd7535cd73 0x41f3e738dee3b8ea 0x620f9f39c6f71dc7

def z762 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xe1fc78fffffc7f1d 0xff0fe3c7ffffe3f8

def z763 : W := mkw 0x7dffffb6a0902402 0x7beffffdb5048120 0xffffffffe1fc7f1d 0xffffffffff0fe3f8

def z764 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xbfff80003fff8000 0x35fffc0001fffc00

def z765 : W := mkw 0x82000049f7ffffe1 0x841000024fbfffff 0x80000000fffffffe 0x8400000007ffffff

def z766 : W := mkw 0x7bbf5024fcdb0004 0x53ddfa8127e6d800 0xffff9807ffff8001 0xf7fffcc03ffffc00

def z767 : W := mkw 0x8440ffdb0324ffe8 0xac2207fed81927ff 0x00007fff00007ffe 0x080003fff80003ff

def z768 : W := mkw 0x0028006d01b44901 0x10014003680da248 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z769 : W := mkw 0x0cffafb600000002 0x5867fd7db0000000 0x7fffffff00000001 0x7bfffffff8000000

def z770 : W := mkw 0x1dd7ffb600000002 0x78eebffdb0000000 0x3fcfffff00000001 0x39fe7ffff8000000

def z771 : W := mkw 0x1d52ffb600000002 0x78ea97fdb0000000 0x1e007fff00000000 0x08f003fff8000000

def z772 : W := mkw 0x00c58b8206090240 0x00062c5c10304812 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z773 : W := mkw 0x7128506da9b46d09 0x338942836d4da368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z774 : W := mkw 0x0a970000fcdb0004 0x0054b80007e6d800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z775 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xfe3fe7f8f1fff8fb 0xfff1ff3fc78fffc7

def z776 : W := mkw 0x0640ffb6fa0036ca 0x383207fdb7d001b6 0x00007ffffe007ffe 0x880003fffff003ff

def z777 : W := mkw 0x77007400f8003480 0x03b803a007c001a4 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z778 : W := mkw 0x79bf0049a1b46d01 0x43cdf8024d0da368 0xffff8000e1fc7f1d 0xf7fffc00070fe3f8

def z779 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x5fffe7ff00000000 0x72ffff3ff8000000

def z780 : W := mkw 0x0e12a59050421080 0x0870952c82821084 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z781 : W := mkw 0x7d3a743400000002 0x7be9d3a1a0000000 0x5e3078ff00000000 0x4af183c7f8000000

def z782 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x7fcc7fc7fe007fff 0xfbfe63fe3ff003ff

def z783 : W := mkw 0x7dffffb6a4990002 0x7beffffdb524c800 0xffffffffffff8001 0xfffffffffffffc00

def z784 : W := mkw 0x0640ffb6fcdb0006 0x383207fdb7e6d800 0x80007fffffff8000 0x8c0003fffffffc00

def z785 : W := mkw 0x0cffffb600000002 0x7867fffdb0000000 0x5e3fffff00000001 0x7af1fffff8000000

def z786 : W := mkw 0x77687e24fa0036c8 0x33bb43f127d001b6 0x7ff07f38fe007fff 0xebff83f9c7f003ff

def z787 : W := mkw 0x0abf81b6fcdb0006 0x5855fc0db7e6d800 0x803f80ffffff8000 0x9401fc07fffffc00

def z788 : W := mkw 0x88bf81ff05ffc921 0x9c45fc0ff82ffe49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z789 : W := mkw 0x7dbfa5b600000002 0x5bedfd2db0000000 0x7fffe7ff00000001 0x7bffff3ff8000000

def z790 : W := mkw 0x75ada5d8adb9d8a4 0xcbad6d2ec56dcec5 0x21cc67f82e1c78fa 0x090e633fc170e3c7

def z791 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xde33e7f8d1e3b8ea 0x76f19f3fc68f1dc7

def z792 : W := mkw 0x73ad0000fc990000 0x039d680007e4c800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z793 : W := mkw 0x7dffffb6020012ca 0x7beffffdb0100096 0x7fffffff000000e3 0x7bfffffff8000007

def z794 : W := mkw 0x0e12a5d95166d9a0 0x8870952eca8b36cd 0xde33ffffd1e3ffff 0xfef19ffffe8f1fff

def z795 : W := mkw 0x1bbf00005cdb0004 0x40ddf80002e6d800 0xdfff8000dfff8001 0xf6fffc0006fffc00

def z796 : W := mkw 0x7dffffb600d20006 0x7beffffdb0069000 0x7fffffff00e00001 0x7bfffffff8070000

def z797 : W := mkw 0x0c3aa5b400000000 0x1861d52da0000000 0x5e3fe7ff00000001 0x7af1ff3ff8000000

def z798 : W := mkw 0x7b3a0000f8d20000 0x03d9d00007c69000 0xffff8000ffff8001 0xf7fffc0007fffc00

def z799 : W := mkw 0xfdffffb606090242 0x7feffffdb0304812 0x7fffffff0e000001 0x7bfffffff8700000

def z800 : W := mkw 0x7dffffb600001082 0x7beffffdb0000084 0x7fffffff000078fb 0x7bfffffff80003c7

def z801 : W := mkw 0x7dbff5b600000002 0x7bedffadb0000000 0x7fffe0ff00000001 0x73ffff07f8000000

def z802 : W := mkw 0x6e3af5b5f0d6b5a1 0x9b71d7adaf86b5ad 0x3e0f9f07301f87e6 0x21f07cf83980fc3f

def z803 : W := mkw 0x6cffffb600000000 0x1b67fffdb0000000 0x7fffffff00000001 0x7bfffffff8000000

def z804 : W := mkw 0x0c52ffb600000002 0x386297fdb0000000 0x5e307fff00000000 0x4af183fff8000000

def z805 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7fffffffc0007819 0xfbfffffffe0003c0

def z806 : W := mkw 0x9fd7af925e4b92e8 0xacfebd7c92f25c97 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z807 : W := mkw 0x82000049556fd9a0 0x841000024aab7ecd 0x80000000d1fff8fa 0x84000000068fffc7

def z808 : W := mkw 0x0c52af9200000000 0x0862957c90000000 0x5e33ffff00000001 0x7af19ffff8000000

def z809 : W := mkw 0x7f3a743cf8f23c89 0xbbf9d3a1e7c791e4 0x5e306038c0e03808 0x42f18301c60701c0

def z810 : W := mkw 0x1b97506d5d6f6d05 0x50dcba836aeb7b68 0x1fc3f8ff1e03ff1c 0x28fe1fc7f8f01ff8

def z811 : W := mkw 0x06407e00520036c8 0x203203f0029001b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z812 : W := mkw 0x73ed5a6e5162d8a2 0xf39f6ad3728b16c5 0xa1cc1807d1e3f8fa 0x850e60c03e8f1fc7

def z813 : W := mkw 0x7d7affb600000002 0x7bebd7fdb0000000 0x5e33ffff00000001 0x7af19ffff8000000

def z814 : W := mkw 0x7dff7e2400000000 0x73effbf120000000 0x7fffffff00000001 0x7bfffffff8000000

def z815 : W := mkw 0x79bf002400000000 0x53cdf80120000000 0x7fff80ff00000001 0x73fffc07f8000000

def z816 : W := mkw 0x820000495366dbe0 0x841000024a9b36df 0x80000000d1e3fffe 0x84000000068f1fff

def z817 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x3fcfffff00000000 0x29fe7ffff8000000

def z818 : W := mkw 0xfdffffb606098262 0x7feffffdb0304c13 0xffffffff3f1f80e3 0xfffffffff9f8fc07

def z819 : W := mkw 0x0e12244851625880 0x00709122428b12c4 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z820 : W := mkw 0x60285024a0902400 0x1301428125048120 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z821 : W := mkw 0x0cff7e0006db36cc 0x6067fbf00036d9b6 0x803fff0001fffffe 0x1c01fff8000fffff

def z822 : W := mkw 0x73400a00fa0036c8 0x039a005007d001b6 0x7fc01f00fe007fff 0xebfe00f807f003ff

def z823 : W := mkw 0x80c50a03060d0340 0x040628501830681a 0xa1cf9f073f1fc7f7 0xbd0e7cf839f8fe3f

def z824 : W := mkw 0x0cbfa5b600000002 0x5865fd2db0000000 0x1e3f87ff00000000 0x30f1fc3ff8000000

def z825 : W := mkw 0x7dffaf9200000000 0x4beffd7c90000000 0x7fffffff00000001 0x7bfffffff8000000

def z826 : W := mkw 0xf1ed5a27ae9d2749 0x378f6ad13d74e93a 0x21cc18072e1c0704 0x010e60c03970e038

def z827 : W := mkw 0xfdffffb604098022 0x7feffffdb0204c01 0x7fffffff00038001 0x7bfffffff8001c00

def z828 : W := mkw 0x7bbf0024fcdb0004 0x53ddf80127e6d800 0xffff80ffffff8001 0xf7fffc07fffffc00

def z829 : W := mkw 0x6428742400000000 0x132143a120000000 0x7e3c7fff00000001 0x7bf1e3fff8000000

def z830 : W := mkw 0x7dffffb6a8900006 0x7beffffdb5448000 0x7fffffff00000001 0x7bfffffff8000000

def z831 : W := mkw 0x7bbf00005cdb0004 0x43ddf80002e6d800 0xffff80001fff8001 0x77fffc0000fffc00

def z832 : W := mkw 0x7dffffb6a20036ca 0x7beffffdb51001b6 0x7fffffffe0007fff 0xfbffffffff0003ff

def z833 : W := mkw 0x7dffffb60200264a 0x7beffffdb0100132 0x7fffffff00000705 0x7bfffffff8000038

def z834 : W := mkw 0x7dffffb6ac990006 0x7beffffdb564c800 0xffffffffeffc0001 0xffffffffff7fe000

def z835 : W := mkw 0x0cd7ffb600000002 0x3866bffdb0000000 0x7fffffff00000001 0x7bfffffff8000000

def z836 : W := mkw 0x88bf81ff05bdc923 0x5c45fc0ff82dee49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z837 : W := mkw 0x0c12a59000000000 0x0860952c80000000 0x7e3fffff00000001 0x7bf1fffff8000000

def z838 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0xfff07f00ffe07fff 0xffff83f807ff03ff

def z839 : W := mkw 0x6028506da1b4ed21 0x130142836d0da769 0xe03c78fff1ffffff 0xdf01e3c7ff8fffff

def z840 : W := mkw 0x02000049f9b46d01 0x001000024fcda368 0x80000000fffc7f1c 0x8400000007ffe3f8

def z841 : W := mkw 0x7dffffb6aa0036ca 0x7beffffdb55001b6 0x7fffffff2e007fff 0x7bfffffff97003ff

def z842 : W := mkw 0x75edffa600000000 0x33af6ffd30000000 0x7fffffff00000001 0x7bfffffff8000000

def z843 : W := mkw 0x79bf0000a4990000 0x43cdf8000524c800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z844 : W := mkw 0x0028506da1b46d01 0x100142836d0da368 0x803c78ffe1fc7f1c 0x9c01e3c7ff0fe3f8

def z845 : W := mkw 0x08bf81fd05ffc925 0xd845fc0fe82ffe49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z846 : W := mkw 0x7dffffb6acdb0006 0x7beffffdb566d800 0xffffffff2fff8001 0x7ffffffff97ffc00

def z847 : W := mkw 0x02000049f1f66d01 0x001000024f8fb368 0x80000000f1ffff1c 0x84000000078ffff8

def z848 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7ffc7fff00000000 0x4bffe3fff8000000

def z849 : W := mkw 0x7dffffb6aa00264a 0x7beffffdb5500132 0x7fffffffee007f1d 0xfbffffffff7003f8

def z850 : W := mkw 0x17407e005a0036c8 0x20ba03f002d001b6 0x5fc07f00de007fff 0xeafe03f806f003ff

def z851 : W := mkw 0x7bbf5024fcdb2405 0x53ddfa8127e6d920 0xffff8000ffff8001 0xf7fffc0007fffc00

def z852 : W := mkw 0x88bf81ff056fc922 0xdc45fc0ff82b7e49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z853 : W := mkw 0x7dffffb600002402 0x7beffffdb0000120 0x7fffffff00007f1d 0x7bfffffff80003f8

def z854 : W := mkw 0x1bbf00005cdb0004 0x40ddf80002e6d800 0xbfff80003fff8001 0xb5fffc0001fffc00

def z855 : W := mkw 0x7f3a742cf8f23c8d 0x73f9d3a167c791e4 0x5e306038c0e03808 0x42f18301c60701c0

def z856 : W := mkw 0x0e12a598506298a0 0x8870952cc28314c5 0xde33e738d1e3b8eb 0xf6f19f39c68f1dc7

def z857 : W := mkw 0x02000049f9b47d89 0x001000024fcda3ec 0x80000000e1fc7f1c 0x84000000070fe3f8

def z858 : W := mkw 0x793a502400000000 0x53c9d28120000000 0x7e3c78ff00000001 0x5bf1e3c7f8000000

def z859 : W := mkw 0x008581c1050dc120 0x00042c0e08286e09 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z860 : W := mkw 0x7d7a7e3400000002 0x7bebd3f1a0000000 0x7ffc7fff00000001 0x7bffe3fff8000000

def z861 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xde33e738d1e3f8fa 0xe6f19f39c68f1fc7

def z862 : W := mkw 0x1b970000fcdb0004 0x40dcb80007e6d800 0xbfcf8000ffff8001 0xb5fe7c0007fffc00

def z863 : W := mkw 0x1dd7afb600000002 0x78eebd7db0000000 0x1fc387ff00000000 0x20fe1c3ff8000000

def z864 : W := mkw 0x8e12a5db5166d9a0 0x8c70952eda8b36cd 0xde33e7ffd1e3f8fb 0xfef19f3ffe8f1fc7

def z865 : W := mkw 0x02000049fb247fc9 0x001000024fd923fe 0x00000000fe007ffe 0x8000000007f003ff

def z866 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0x603c78ffe0fc7f1c 0x4b01e3c7ff07e3f8

def z867 : W := mkw 0x7128506da1b46d03 0x738942836d0da368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z868 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7fffffff20004715 0xfbfffffff9000238

def z869 : W := mkw 0x8440ffff0324ef63 0x3c2207fff819277b 0x00007fff00007ffe 0x080003fff80003ff

def z870 : W := mkw 0x17402e00fa0036c8 0x20ba017007d001b6 0x3fc01f00fe007fff 0xa9fe00f807f003ff

def z871 : W := mkw 0x7b970000fc4b0000 0x03dcb80007e25800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z872 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x5fc07f00de007ffe 0x6afe03f806f003ff

def z873 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7ffff8ff00000000 0x53ffffc7f8000000

def z874 : W := mkw 0x7dffffb60000348a 0x7beffffdb00001a4 0x7fffffff00003809 0x7bfffffff80001c0

def z875 : W := mkw 0x77407e00fad236cc 0x23ba03f007d691b6 0x7fc07f00fee07fff 0xebfe03f807f703ff

def z876 : W := mkw 0x0028506d01b46d01 0x10014283680da368 0xc03c78ffc1fc7f1d 0xde01e3c7fe0fe3f8

def z877 : W := mkw 0x7dbff5b600000002 0x7bedffadb0000000 0x5e3fe7ff00000001 0x7af1ff3ff8000000

def z878 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xfe33fff8f1e3ffff 0xfff19fffc78f1fff

def z879 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xa1cf9f073f1fc7f6 0xa50e7cf839f8fe3f

def z880 : W := mkw 0x6cbff5b600000002 0x5b65ffadb0000000 0x7e3fffff00000001 0x7bf1fffff8000000

def z881 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7fffffff100040f3 0xfbfffffff8800207

def z882 : W := mkw 0x7dffffb6a0002402 0x7beffffdb5000120 0x7fffffffc0003809 0x7bfffffffe0001c0

def z883 : W := mkw 0x17402e005a0036c8 0x20ba017002d001b6 0x1fc007001e007ffe 0x20fe003800f003ff

def z884 : W := mkw 0x0440fffd0324ffe9 0xb82207ffe81927ff 0x00007fff00007ffe 0x080003fff80003ff

def z885 : W := mkw 0x7128506da9b46d01 0x138942836d4da368 0xe1fc78ffeffc7f1d 0xdf0fe3c7ff7fe3f8

def z886 : W := mkw 0x0abf000054db0004 0x4055f80002a6d800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z887 : W := mkw 0x7bbf0000fcdb348c 0x43ddf80007e6d9a4 0xffff8000ffffb809 0xf7fffc0007fffdc0

def z888 : W := mkw 0x7dffffb6020036ca 0x7beffffdb01001b6 0x7fffffff3e007fff 0xfbfffffff9f003ff

def z889 : W := mkw 0x7dffffb6a0000002 0x7beffffdb5000000 0x7fffffffe0000001 0xfbffffffff000000

def z890 : W := mkw 0x79bf000004db0004 0x43cdf8000026d800 0xffff80003fff8001 0xf7fffc0001fffc00

def z891 : W := mkw 0x7dffffb604db0006 0x7beffffdb026d800 0xffffffff3fff8001 0xfffffffff9fffc00

def z892 : W := mkw 0x6abf0000f4db0000 0x0355f80007a6d800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z893 : W := mkw 0x1dffafb600000002 0x78effd7db0000000 0x3fff9fff00000001 0x39fffcfff8000000

def z894 : W := mkw 0x7dffffb6a2002642 0x7beffffdb5100132 0x7ffffffffe007fff 0xfbfffffffff003ff

def z895 : W := mkw 0x1b970000fcdb0004 0x40dcb80007e6d800 0xdff38000ffff8001 0xf6ff9c0007fffc00

def z896 : W := mkw 0x7bbf5024fcdb0006 0x73ddfa8127e6d800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z897 : W := mkw 0x17402e00fa0036c8 0x20ba017007d001b6 0x5fc06700fe007fff 0xeafe033807f003ff

def z898 : W := mkw 0x7dffffb6a8000002 0x7beffffdb5400000 0x7fffffff2e000001 0x7bfffffff9700000

def z899 : W := mkw 0x0cbfa5b600000002 0x5865fd2db0000000 0x5e3fe0ff00000000 0x52f1ff07f8000000

def z900 : W := mkw 0x77407e24fa0036c8 0x33ba03f127d001b6 0x7fc07ffffe007fff 0xebfe03fffff003ff

def z901 : W := mkw 0x71ed5a26ae99264e 0x738f6ad13574c932 0x21cc18072e1c0704 0x010e60c03970e038

def z902 : W := mkw 0x7dffffb6000090a2 0xfbeffffdb0000485 0x7fffffff000000e3 0x7bfffffff8000007

def z903 : W := mkw 0x79ffdbb600000002 0x7bcffeddb0000000 0x7fff98ff00000001 0x73fffcc7f8000000

def z904 : W := mkw 0x77687e24fa0036ca 0x73bb43f127d001b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z905 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xdff38000ffff8000 0xe6ff9c0007fffc00

def z906 : W := mkw 0x020000495166d9a0 0x801000024a8b36cd 0x80000000f1fffffe 0x84000000078fffff

def z907 : W := mkw 0x77002400fa0036c8 0x03b8012007d001b6 0x7fc06700fe007fff 0xebfe033807f003ff

def z908 : W := mkw 0x77687e00fa9036c8 0x23bb43f007d481b6 0x7fcc7f00fe1c7fff 0xebfe63f807f0e3ff

def z909 : W := mkw 0x1bbf0000fcdb0004 0x40ddf80007e6d800 0x9fff8000ffff8000 0xb4fffc0007fffc00

def z910 : W := mkw 0x1dbfa5b600000002 0x78edfd2db0000000 0x1e3f80ff00000000 0x10f1fc07f8000000

def z911 : W := mkw 0x8440ffff0324dbe2 0xbc2207fff81926df 0x00007fff00007ffe 0x080003fff80003ff

def z912 : W := mkw 0x7dffffb6a0900002 0x7beffffdb5048000 0x7fffffff201c0001 0x7bfffffff900e000

def z913 : W := mkw 0x7dffffb6a800240a 0x7beffffdb5400120 0x7fffffff00000001 0x7bfffffff8000000

def z914 : W := mkw 0x60280049a1b44900 0x030140024d0da248 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z915 : W := mkw 0x6028506d01244900 0x1301428368092248 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z916 : W := mkw 0x7d3a743400000002 0x7be9d3a1a0000000 0x5e3c60ff00000000 0x52f1e307f8000000

def z917 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0xffffffff211c0001 0xfffffffff908e000

def z918 : W := mkw 0x77687e00fa9036c8 0x23bb43f007d481b6 0x7ff07f00fee07fff 0xebff83f807f703ff

def z919 : W := mkw 0x79ff8bb600000002 0x5bcffc5db0000000 0x7fff9fff00000001 0x7bfffcfff8000000

def z920 : W := mkw 0x7d7affb600000002 0x7bebd7fdb0000000 0x7ff07fff00000001 0x6bff83fff8000000

def z921 : W := mkw 0x80c58b83060d8360 0x04062c5c18306c1b 0x21cf9fc73e1f87e7 0x390e7cfe39f0fc3f

def z922 : W := mkw 0x7f3a743cf8f23c85 0xdbf9d3a1e7c791e4 0x5e306038c0e03808 0x42f18301c60701c0

def z923 : W := mkw 0x7dff7e3600000002 0x7beffbf1b0000000 0x7ffc78ff00000001 0x5bffe3c7f8000000

def z924 : W := mkw 0x7dffffb6aa00264a 0x7beffffdb5500132 0x7fffffff3e0047f7 0xfbfffffff9f0023f

def z925 : W := mkw 0x82000049ff6fffe8 0x841000024ffb7fff 0x80000000fffffffe 0x8400000007ffffff

def z926 : W := mkw 0x7dffffb6ac990006 0x7beffffdb564c800 0xffffffff3f1f8001 0xfffffffff9f8fc00

def z927 : W := mkw 0x7bbf0026fcdb0006 0x53ddf80137e6d800 0xffff8007ffff8001 0xf7fffc003ffffc00

def z928 : W := mkw 0x7dffffb6044b0006 0x7beffffdb0225800 0x7fffffff00038001 0x7bfffffff8001c00

def z929 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xfe3fffffd1e3f8fb 0xfff1fffffe8f1fc7

def z930 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffffe0f8ffff8001 0xffffff07c7fffc00

def z931 : W := mkw 0x7dffffb60c090006 0x7beffffdb0604800 0x7fffffff0e000001 0x7bfffffff8700000

def z932 : W := mkw 0x7dffffb6a0002402 0x7beffffdb5000120 0x7fffffff20000705 0x7bfffffff9000038

def z933 : W := mkw 0x7b120000fcdb0004 0x03d8900007e6d800 0xfff38000ffff8001 0xf7ff9c0007fffc00

def z934 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xc03c78ffc1fc7f1c 0x5e01e3c7fe0fe3f8

def z935 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x7fffffff3e000001 0xfbfffffff9f00000

def z936 : W := mkw 0x0440ffb600000002 0x382207fdb0000000 0x5e007fff00000001 0x6af003fff8000000

def z937 : W := mkw 0xf1ed5a27ae9d2745 0x578f6ad13d74e93a 0x21cc18072e1c0704 0x010e60c03970e038

def z938 : W := mkw 0x73850000fcdb0004 0x039c280007e6d800 0xffcf8000ffff8001 0xf7fe7c0007fffc00

def z939 : W := mkw 0x7dffffb602000242 0x7beffffdb0100012 0x7fffffff000047f7 0x7bfffffff800023f

def z940 : W := mkw 0x77407e34fa0036ca 0x3bba03f1a7d001b6 0x7fc07f38fe007fff 0xebfe03f9c7f003ff

def z941 : W := mkw 0x7dffffb600008022 0x7beffffdb0000401 0x7fffffff100380e3 0x7bfffffff8801c07

def z942 : W := mkw 0x77687e24fa9036c9 0x33bb43f127d481b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z943 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffff8700ffffc0f3 0xfffffc3807fffe07

def z944 : W := mkw 0xfdffffb602008262 0x7feffffdb0100413 0x7fffffff000000e3 0x7bfffffff8000007

def z945 : W := mkw 0x02000049f9f66d05 0x001000024fcfb368 0x80000000e1fc7f1c 0x84000000070fe3f8

def z946 : W := mkw 0x7dffffb604990006 0x7beffffdb024c800 0x7fffffff001c0001 0x7bfffffff800e000

def z947 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0xffffffff11038001 0xfffffffff8881c00

def z948 : W := mkw 0x1540ffb600000002 0x38aa07fdb0000000 0x1fc07fff00000000 0x28fe03fff8000000

def z949 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x5e3fffff00000000 0x5af1fffff8000000

def z950 : W := mkw 0x77687e00fa9036cc 0x63bb43f007d481b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z951 : W := mkw 0x77687e24fa0036c8 0x33bb43f127d001b6 0x7fcc7f07fe007fff 0xebfe63f83ff003ff

def z952 : W := mkw 0x00000049a1b46d01 0x000000024d0da368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z953 : W := mkw 0x8440ffef0324ffe9 0x342207ff781927ff 0x00007fff00007ffe 0x080003fff80003ff

def z954 : W := mkw 0x7528742400000000 0x33a943a120000000 0x7e3c78ff00000001 0x5bf1e3c7f8000000

def z955 : W := mkw 0x77687e24fa9036c8 0x33bb43f127d481b6 0xfffc7ffffffc7fff 0xffffe3ffffffe3ff

def z956 : W := mkw 0x77407e00fa4236c8 0x23ba03f007d211b6 0xffc07f00ffe3ffff 0xeffe03f807ff1fff

def z957 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffff9800ffffc715 0xfffffcc007fffe38

def z958 : W := mkw 0x7128502400000000 0x1389428120000000 0x7ffc78ff00000001 0x7bffe3c7f8000000

def z959 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x3fc01f00fe007ffe 0xa1fe00f807f003ff

def z960 : W := mkw 0x17407e00fa0036c8 0x20ba03f007d001b6 0x1fc07f00fe007ffe 0xa8fe03f807f003ff

def z961 : W := mkw 0x020000495166fda1 0x801000024a8b37ed 0x80000000d1e3fffe 0x84000000068f1fff

def z962 : W := mkw 0x77407e26fa0036ca 0x33ba03f137d001b6 0x7fc07f07fe007fff 0xebfe03f83ff003ff

def z963 : W := mkw 0x7bbf5024fcdb0004 0x53ddfa8127e6d800 0xffffe038ffff8001 0xf7ffff01c7fffc00

def z964 : W := mkw 0x0c97a59200000000 0x0864bd2c90000000 0x5e3fe7ff00000001 0x7af1ff3ff8000000

def z965 : W := mkw 0x7d3af5b600000002 0x7be9d7adb0000000 0x5e3060ff00000000 0x42f18307f8000000

def z966 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0x7ff07ff8fe007fff 0xfbff83ffc7f003ff

def z967 : W := mkw 0x79ff5a2600000002 0x73cffad130000000 0x7ffff8ff00000001 0x7bffffc7f8000000

def z968 : W := mkw 0x7dbff5b600000002 0x7bedffadb0000000 0x7e3ff8ff00000001 0x5bf1ffc7f8000000

def z969 : W := mkw 0x1dd7ffb600000002 0x78eebffdb0000000 0x5ff3ffff00000001 0x7aff9ffff8000000

def z970 : W := mkw 0x7dbf743400000002 0x7bedfba1a0000000 0x7ffff8ff00000001 0x7bffffc7f8000000

def z971 : W := mkw 0x19bf81b600000002 0x58cdfc0db0000000 0x1fff80ff00000000 0x30fffc07f8000000

def z972 : W := mkw 0x7dffffb60a00024a 0x7beffffdb0500012 0x7fffffff0e000001 0x7bfffffff8700000

def z973 : W := mkw 0x66407e00f20036c0 0x033203f0079001b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z974 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xde33e7f8c1e3f8fa 0x5ef19f3fc60f1fc7

def z975 : W := mkw 0x7bbf0034fcdb0006 0x5bddf801a7e6d800 0xffff8038ffff8001 0xf7fffc01c7fffc00

def z976 : W := mkw 0x683a502400000000 0x1341d28120000000 0x7e3ff8ff00000001 0x7bf1ffc7f8000000

def z977 : W := mkw 0x7dd7ffb600000002 0x7beebffdb0000000 0x7fc3ffff00000001 0x6bfe1ffff8000000

def z978 : W := mkw 0x80c58bcb072dcb60 0x04062c5e58396e5b 0xa1cf9fc7ffffffff 0xbd0e7cfe3fffffff

def z979 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0xffc3ff00ff03ffff 0xfffe1ff807f81fff

def z980 : W := mkw 0x6028502da0b42d01 0x130142816d05a168 0x603c78ffe0fc3f0d 0x5b01e3c7ff07e1f8

def z981 : W := mkw 0x0e12241850621880 0x88709120c28310c4 0xde33e738d1e3f8fb 0xfef19f39c68f1fc7

def z982 : W := mkw 0x77407e00520012c0 0x23ba03f002900096 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z983 : W := mkw 0x06402e00fa0036c8 0x0032017007d001b6 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z984 : W := mkw 0x1dffffb600000002 0x78effffdb0000000 0x1fffffff00000000 0x38fffffff8000000

def z985 : W := mkw 0xfdffffb606098262 0x7feffffdb0304c13 0x7fffffff3e03c7f7 0xfbfffffff9f01e3f

def z986 : W := mkw 0x0000506d01246d01 0x1000028368092368 0xe03c78ffe1fc7f1d 0xdf01e3c7ff0fe3f8

def z987 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0xfff3e7f8ffe3f8fb 0xffff9f3fc7ff1fc7

def z988 : W := mkw 0x7dffffb6ae99264e 0x7beffffdb574c932 0x7fffffff2e1c0705 0x7bfffffff970e038

def z989 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xe03c7ffff1fc7fff 0xff01e3ffff8fe3ff

def z990 : W := mkw 0x7d52ffb600000002 0x3bea97fdb0000000 0x7ff3ffff00000001 0x7bff9ffff8000000

def z991 : W := mkw 0x77402e00fa0012c0 0x03ba017007d00096 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z992 : W := mkw 0x0e12a5d95166d9a0 0x8870952eca8b36cd 0xde33e7f8f1ffffff 0xfef19f3fc78fffff

def z993 : W := mkw 0x7dffffb602000242 0x7beffffdb0100012 0x7fffffff2e000705 0x7bfffffff9700038

def z994 : W := mkw 0x7bbf0000544b0000 0x43ddf80002a25800 0xffff8000ffff8001 0xf7fffc0007fffc00

def z995 : W := mkw 0x82000049ffffef65 0x041000024fffff7b 0x80000000fffffffe 0x8400000007ffffff

def z996 : W := mkw 0x0e12a598506298a0 0x8870952cc28314c5 0x5e33e7f8d0e3b8eb 0x7af19f3fc6871dc7

def z997 : W := mkw 0x80c58bcb072dcb60 0x04062c5e58396e5b 0xa1cfffff3f1fffff 0xbd0e7ffff9f8ffff

def z998 : W := mkw 0x88bf81db05ffc924 0xcc45fc0ed82ffe49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z999 : W := mkw 0x0e12a5d85162d8a0 0x8870952ec28b16c5 0x5e33e7f8d0e3f8fa 0x6af19f3fc6871fc7

def z1000 : W := mkw 0x02000049fbf6ffe9 0x801000024fdfb7ff 0x80000000fffffffe 0x8400000007ffffff

def z1001 : W := mkw 0x0c12a5d80120c820 0x0860952ec0090641 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z1002 : W := mkw 0x75c5ffb600000002 0x3bae2ffdb0000000 0x7fcfffff00000001 0x7bfe7ffff8000000

def z1003 : W := mkw 0x7540ffb600000002 0x3baa07fdb0000000 0x5e007fff00000000 0x4af003fff8000000

def z1004 : W := mkw 0x75ed7e2600000002 0x73af6bf130000000 0x7ffc7fff00000001 0x7bffe3fff8000000

def z1005 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0x5ff3ffff00000000 0x6aff9ffff8000000

def z1006 : W := mkw 0x7f3a7434f8d2348e 0x7bf9d3a1a7c691a4 0x5e306038c0e03808 0x42f18301c60701c0

def z1007 : W := mkw 0x17402e005a0012c8 0x20ba017002d00096 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z1008 : W := mkw 0x7dffffb604090002 0x7beffffdb0204800 0x7fffffff2e1c0001 0x7bfffffff970e000

def z1009 : W := mkw 0x7b970000fcdb0004 0x43dcb80007e6d800 0xffc38000ffff8001 0xe7fe1c0007fffc00

def z1010 : W := mkw 0x1fd7af925e4b12ce 0x68febd7c92f25896 0x1fc387001e0380e2 0x20fe1c3800f01c07

def z1011 : W := mkw 0x7bbf5000fcdb2404 0x43ddfa8007e6d920 0xffff9800ffff8705 0xf7fffcc007fffc38

def z1012 : W := mkw 0x7568ffb600000002 0x3bab47fdb0000000 0x7ffc7fff00000001 0x7bffe3fff8000000

def z1013 : W := mkw 0x7dffffb602000242 0x7beffffdb0100012 0x7fffffff1e0000e3 0x7bfffffff8f00007

def z1014 : W := mkw 0x0c12a5b600000002 0x1860952db0000000 0x5e33e7ff00000001 0x7af19f3ff8000000

def z1015 : W := mkw 0x75407e00020036c8 0x23aa03f0001001b6 0x7fc07f003e007fff 0xebfe03f801f003ff

def z1016 : W := mkw 0x80c58bcb072dcb60 0x04062c5e58396e5b 0xa1ff9fff3fffc7f7 0xbd0ffcfff9fffe3f

def z1017 : W := mkw 0x0c12f5b400000000 0x186097ada0000000 0x5e33ffff00000001 0x7af19ffff8000000

def z1018 : W := mkw 0x8440ffff0324ffe1 0x9c2207fff81927ff 0x00007fff00007ffe 0x080003fff80003ff

def z1019 : W := mkw 0x0200004951f6d9a1 0x801000024a8fb6cd 0x80000000d1fff8fa 0x84000000068fffc7

def z1020 : W := mkw 0x88bf81ef05ffc925 0x5445fc0f782ffe49 0x803f80ff01ff8000 0x1401fc07f80ffc00

def z1021 : W := mkw 0x7dffffb604090002 0x7beffffdb0204800 0xffffffff011f8001 0x7ffffffff808fc00

def z1022 : W := mkw 0x02000049fdfffda5 0x801000024fefffed 0x80000000fffffffe 0x8400000007ffffff

def z1023 : W := mkw 0x7dffafb600000002 0x7beffd7db0000000 0x7fff87ff00000001 0x73fffc3ff8000000

def z1024 : W := mkw 0x75407e00a2002640 0x23aa03f005100132 0x7fc07f00fe007fff 0xebfe03f807f003ff

def z1025 : W := mkw 0x80c58bdb072dcb60 0x8c062c5ed8396e5b 0xa1cf9fff3f1fc7f7 0xbd0e7cfff9f8fe3f

def z1026 : W := mkw 0x75407e00aa0036c8 0x23aa03f0055001b6 0x7fc07f002e007fff 0x6bfe03f8017003ff

def z1027 : W := mkw 0x7d7affb600000002 0x7bebd7fdb0000000 0x7e3c7fff00000001 0x5bf1e3fff8000000

def z1028 : W := mkw 0x1dd7af9200000002 0x68eebd7c90000000 0x7fffffff00000001 0x7bfffffff8000000

def z1029 : W := mkw 0x7dffffb6a4db0006 0x7beffffdb526d800 0xffffffffe1ff8001 0xffffffffff0ffc00

def z1030 : W := mkw 0x77687e00fa0036c8 0x23bb43f007d001b6 0x7ffc7f00fe007fff 0xfbffe3f807f003ff

def z1031 : W := mkw 0x77407e00fa0036c8 0x23ba03f007d001b6 0xffcc7f00ff1c7fff 0xfffe63f807f8e3ff

def z1032 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0x21cf9fc73e1fc7f6 0x290e7cfe39f0fe3f

def z1033 : W := mkw 0x7bbf0000fcdb2404 0x43ddf80007e6d920 0xffff8000ffffff1d 0xf7fffc0007fffff8

def z1034 : W := mkw 0x7dffffb606090242 0x7beffffdb0304812 0xffffffff3f1fc7f7 0xfffffffff9f8fe3f

def z1035 : W := mkw 0x6c7affb600000002 0x3b63d7fdb0000000 0x7e3fffff00000001 0x7bf1fffff8000000

def z1036 : W := mkw 0x7dffffb6a0902403 0x7beffffdb5048120 0x7fffffff00000001 0x7bfffffff8000000

def z1037 : W := mkw 0x7128506da1b46d01 0x138942836d0da368 0xfffc78ffe1fc7f1d 0xffffe3c7ff0fe3f8

def z1038 : W := mkw 0x7bbf5000fcdb0004 0x43ddfa8007e6d800 0xfffff800ffff8001 0xffffffc007fffc00

def z1039 : W := mkw 0x7bbf5024fcdb2404 0x53ddfa8127e6d920 0xfffff8ffffffff1d 0xffffffc7fffffff8

def z1040 : W := mkw 0x7d7affb400000000 0x3bebd7fda0000000 0x7fffffff00000001 0x7bfffffff8000000

def z1041 : W := mkw 0x02000049ffff7fcd 0x001000024ffffbfe 0x80000000fffffffe 0x8400000007ffffff

def z1042 : W := mkw 0x7dffffb604090002 0x7beffffdb0204800 0x7fffffff1e038001 0x7bfffffff8f01c00

def z1043 : W := mkw 0x0c52ffb600000002 0x386297fdb0000000 0x1e03ffff00000000 0x28f01ffff8000000

def z1044 : W := mkw 0x82000049ffffdbe4 0x841000024ffffedf 0x80000000fffffffe 0x8400000007ffffff

def z1045 : W := mkw 0x71ed5a25ae9d274d 0x738f6ad12d74e93a 0x21cc18072e1c0704 0x010e60c03970e038

def z1046 : W := mkw 0x00c50a41070d4340 0x0006285208386a1a 0xa1cf9fc73f1fc7f7 0xbd0e7cfe39f8fe3f

def z1047 : W := mkw 0x0e12a5d95166d9a0 0x8870952eca8b36cd 0xde3fe7ffd1fff8fb 0xfef1ff3ffe8fffc7

def z1048 : W := mkw 0x7dffffb600000002 0x7beffffdb0000000 0xffffffffc1e00001 0xfffffffffe0f0000

def z1049 : W := mkw 0x7dffffb6a0900002 0x7beffffdb5048000 0x7fffffffc0e00001 0x7bfffffffe070000

def z1050 : W := mkw 0x75edffb600000002 0x7baf6ffdb0000000 0x7fcc7fff00000001 0x6bfe63fff8000000

def z1051 : W := mkw 0x6028506da1b46d01 0x130142836d0da368 0xe03ff8fff1ffff1d 0xff01ffc7ff8ffff8

def z1052 : W := mkw 0x0a1281c85162c820 0x0050940e428b1641 0xde33e7f8d1e3f8fb 0xfef19f3fc68f1fc7

def z1053 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xffffe000fffff819 0xffffff0007ffffc0

def z1054 : W := mkw 0x7dffffb600420002 0x7beffffdb0021000 0xffffffff01e38001 0x7ffffffff80f1c00

def z1055 : W := mkw 0x80c58bc3070dc360 0x04062c5e18386e1b 0xe1cfffc7ff1fffff 0xff0e7ffe3ff8ffff

def z1056 : W := mkw 0x02000049f1b47d81 0x001000024f8da3ec 0x80000000f1fc7ffe 0x84000000078fe3ff

def z1057 : W := mkw 0x7dbff5b400000000 0x5bedffada0000000 0x7fffffff00000001 0x7bfffffff8000000

def z1058 : W := mkw 0x0e12a598506298a0 0x8870952cc28314c5 0x5e33e738d0e3f8fb 0xeaf19f39c6871fc7

def z1059 : W := mkw 0x7bbf5000fcdb240c 0x63ddfa8007e6d920 0xffff8000ffff8001 0xf7fffc0007fffc00

def z1060 : W := mkw 0x7bbf0000fcdb0004 0x43ddf80007e6d800 0xdfff8000dfff8000 0x76fffc0006fffc00

def z1061 : W := mkw 0x62285024fcdb0004 0x1311428127e6d800 0xe03c78ffffff8001 0xdf01e3c7fffffc00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z8,z1,z4,z5,z6]),(0,[z0,z9,z1,z3,z4,z5,z6])],[(0,[z10,z0,z1,z3,z4,z5,z6])],[(0,[z11,z1,z3,z4,z5,z12,z6]),(0,[z13,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z14,z3,z4,z5,z6]),(0,[z15,z0,z1,z3,z4,z5,z6]),(0,[z0,z16,z1,z3,z4,z5,z6]),(0,[z17,z0,z1,z18,z4,z5,z6])],[(0,[z19,z0,z1,z3,z4,z5,z6]),(0,[z20,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z21,z3,z4,z5,z6]),(0,[z0,z1,z22,z3,z4,z5,z6]),(0,[z0,z1,z23,z3,z4,z5,z6]),(0,[z24,z0,z1,z3,z4,z5,z6])],[(0,[z25,z0,z26,z3,z4,z5,z6]),(0,[z27,z0,z1,z3,z4,z5,z6]),(0,[z28,z0,z1,z3,z4,z5,z6]),(0,[z29,z0,z1,z3,z4,z5,z6]),(0,[z30,z0,z31,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z32]),(0,[z33,z0,z1,z3,z4,z5,z6]),(0,[z0,z34,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z35,z4,z5,z6])],[],[(0,[z36,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z37,z4,z5,z6]),(0,[z0,z1,z3,z38,z4,z5,z6]),(0,[z39,z0,z40,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z41,z5,z6]),(0,[z0,z42,z1,z3,z4,z5,z6])],[(0,[z0,z1,z43,z3,z4,z5,z6])]],
   [[(0,[z0,z44,z1,z3,z4,z5,z6]),(0,[z45,z0,z1,z3,z4,z46,z6]),(0,[z0,z1,z3,z47,z4,z5,z6]),(0,[z48,z0,z1,z3,z4,z5,z6])],[(0,[z45,z0,z1,z3,z4,z49,z6]),(0,[z0,z1,z3,z50,z4,z5,z6]),(0,[z51,z0,z1,z3,z4,z46,z6])],[(0,[z52,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z53,z6]),(0,[z0,z1,z3,z4,z5,z54,z6]),(0,[z0,z1,z3,z55,z4,z5,z6]),(0,[z51,z0,z1,z3,z4,z49,z6]),(0,[z0,z1,z3,z56,z4,z5,z6])],[(0,[z0,z1,z57,z3,z4,z5,z6]),(0,[z58,z45,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z59,z6])],[(0,[z0,z1,z3,z4,z5,z60,z6]),(0,[z0,z1,z61,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z62]),(0,[z0,z1,z3,z4,z5,z63,z6])],[(0,[z0,z64,z1,z3,z4,z5,z6]),(1,[z0,z1,z65,z3,z4,z6]),(0,[z0,z66,z1,z3,z4,z5,z6]),(0,[z67,z0,z40,z1,z3,z4,z6]),(0,[z0,z68,z1,z3,z4,z5,z6]),(0,[z69,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z70,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z71,z6])],[(0,[z0,z1,z3,z4,z5,z72,z6]),(0,[z0,z73,z8,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z74,z6])]],
   [[(0,[z75,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z76,z4,z5,z6]),(0,[z39,z0,z1,z77,z3,z4,z6])],[(0,[z78,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z79,z3,z4,z5,z6]),(0,[z0,z80,z1,z81,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z82,z6]),(0,[z0,z1,z3,z4,z5,z6,z83]),(0,[z0,z1,z3,z4,z84,z5,z6])],[(0,[z0,z1,z3,z4,z5,z85,z6]),(0,[z0,z80,z3,z81,z4,z5,z6]),(0,[z86,z0,z1,z3,z4,z5,z6]),(0,[z87,z0,z1,z3,z88,z4,z6])],[(0,[z0,z1,z3,z4,z5,z89,z6]),(0,[z51,z87,z0,z1,z3,z5,z6])],[(0,[z90,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z91,z3,z4,z5,z6]),(0,[z0,z92,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z93]),(0,[z0,z94,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z95,z6])],[(0,[z0,z1,z3,z96,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z97,z6]),(0,[z98,z0,z1,z3,z5,z99,z6]),(0,[z100,z0,z1,z3,z4,z5,z6]),(0,[z101,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z102,z5,z6]),(1,[z0,z3,z4,z5,z6,z103]),(0,[z0,z1,z104,z3,z4,z5,z6]),(0,[z67,z0,z1,z77,z3,z4,z6]),(0,[z0,z1,z105,z3,z4,z5,z6]),(0,[z106,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z18,z3,z4,z5,z6]),(0,[z87,z0,z1,z3,z4,z5,z6]),(0,[z87,z0,z1,z3,z4,z107,z6]),(0,[z108,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z109,z0,z3,z4,z5,z110,z6]),(0,[z0,z1,z3,z4,z5,z111,z6]),(0,[z112,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z113]),(0,[z114,z0,z1,z3,z4,z5,z6])],[(0,[z0,z115,z1,z3,z4,z5,z6]),(0,[z116,z0,z1,z3,z4,z49,z6]),(0,[z117,z0,z1,z3,z4,z5,z6]),(0,[z0,z40,z8,z1,z3,z4,z6]),(1,[z51,z87,z0,z1,z3,z6])],[(0,[z0,z1,z3,z4,z5,z118,z6]),(0,[z0,z1,z3,z4,z5,z119,z6]),(0,[z0,z1,z3,z4,z5,z110,z120]),(0,[z0,z1,z3,z4,z5,z121,z6])],[(0,[z0,z1,z3,z4,z122,z5,z6]),(0,[z0,z1,z3,z81,z4,z5,z6]),(0,[z123,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z124,z6]),(0,[z0,z1,z3,z4,z110,z6,z125])],[(0,[z126,z0,z1,z3,z4,z5,z6])],[(0,[z0,z127,z1,z3,z4,z5,z6]),(0,[z0,z128,z1,z3,z4,z5,z6])],[(0,[z0,z1,z129,z3,z4,z5,z6]),(0,[z0,z1,z130,z3,z4,z5,z6]),(0,[z131,z0,z1,z3,z4,z5,z6])],[(0,[z132,z109,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z133,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z134,z6]),(0,[z0,z1,z3,z4,z5,z6,z135]),(0,[z0,z1,z3,z4,z136,z5,z6]),(0,[z0,z1,z3,z4,z5,z137,z6]),(1,[z114,z0,z1,z3,z5,z138])]],
   [[(1,[z0,z1,z3,z4,z139,z6]),(0,[z0,z1,z3,z4,z5,z6,z140]),(0,[z141,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z142])],[(0,[z0,z1,z3,z4,z5,z6,z143]),(0,[z0,z40,z3,z4,z5,z144,z6]),(1,[z145,z146,z0,z1,z5,z6]),(0,[z0,z1,z147,z3,z4,z5,z6])],[(0,[z148,z0,z1,z3,z4,z5,z6]),(0,[z149,z0,z1,z3,z4,z5,z6]),(0,[z0,z8,z1,z3,z88,z4,z6])],[(1,[z150,z1,z3,z4,z5,z6])],[(0,[z151,z0,z1,z3,z4,z5,z6]),(0,[z0,z152,z1,z3,z4,z5,z6]),(0,[z153,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z154,z3,z4,z5,z6]),(0,[z0,z1,z3,z155,z4,z5,z6]),(0,[z0,z156,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z157,z5,z158,z6])],[(0,[z0,z1,z3,z159,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z160,z6]),(0,[z0,z1,z3,z161,z4,z5,z6]),(1,[z0,z1,z3,z4,z162,z6])],[(0,[z0,z1,z3,z4,z5,z163,z6]),(0,[z0,z1,z3,z4,z164,z5,z6]),(0,[z165,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z166,z6]),(1,[z0,z1,z3,z4,z107,z167])],[(0,[z168,z0,z1,z3,z4,z5,z6]),(0,[z0,z169,z1,z170,z4,z5,z6]),(0,[z0,z8,z1,z3,z4,z5,z6]),(0,[z0,z8,z1,z3,z4,z107,z6]),(0,[z171,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z172,z6])]],
   [[(0,[z0,z173,z1,z3,z4,z5,z6]),(0,[z0,z1,z174,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z175,z5,z6]),(0,[z176,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z177])],[(0,[z0,z1,z4,z5,z6,z178,z120]),(0,[z0,z1,z179,z3,z4,z5,z6]),(0,[z0,z8,z1,z3,z180,z5,z6])],[(0,[z181,z0,z1,z3,z4,z5,z6]),(1,[z182,z0,z1,z3,z4,z6]),(0,[z67,z0,z8,z3,z4,z5,z6]),(0,[z0,z183,z1,z3,z4,z5,z6])],[(0,[z109,z26,z1,z3,z4,z5,z6]),(0,[z184,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z185,z4,z5,z6]),(0,[z0,z186,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z187,z6])],[],[(0,[z0,z188,z1,z3,z4,z5,z6]),(1,[z78,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z189]),(0,[z0,z190,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z191])],[(0,[z0,z192,z1,z3,z4,z5,z6]),(0,[z193,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z194,z3,z4,z5,z6])],[(0,[z195,z0,z1,z3,z4,z46,z6]),(0,[z196,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z197,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z198,z6]),(0,[z0,z1,z199,z3,z4,z5,z6]),(0,[z0,z1,z3,z200,z4,z5,z6]),(0,[z1,z3,z4,z5,z201,z6,z120]),(1,[z0,z202,z1,z3,z4,z6]),(0,[z0,z1,z203,z3,z4,z5,z6]),(0,[z195,z0,z1,z3,z4,z49,z6])],[(0,[z0,z1,z3,z204,z4,z5,z6]),(0,[z146,z0,z1,z3,z4,z205,z6]),(0,[z0,z1,z206,z3,z4,z5,z6])],[(0,[z0,z1,z207,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z208,z6]),(1,[z67,z0,z40,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z209])],[(0,[z0,z1,z210,z3,z4,z5,z6]),(0,[z0,z1,z3,z175,z5,z211,z6]),(0,[z0,z1,z212,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z213])],[(0,[z0,z1,z3,z4,z5,z214,z6]),(0,[z0,z1,z3,z4,z5,z215,z6]),(1,[z195,z39,z0,z1,z4,z6]),(1,[z0,z1,z3,z88,z49,z6]),(0,[z0,z1,z3,z4,z5,z167,z6])],[(1,[z0,z80,z81,z4,z5,z6]),(0,[z87,z0,z1,z3,z5,z49,z6])],[(0,[z0,z202,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z216,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z217])]],
   [[(0,[z0,z1,z3,z4,z5,z218,z6]),(0,[z0,z1,z3,z4,z5,z6,z219]),(0,[z0,z80,z1,z3,z220,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z221]),(0,[z114,z0,z1,z3,z4,z222,z6])],[(0,[z0,z1,z3,z4,z5,z6,z223]),(0,[z0,z1,z224,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z225,z6]),(0,[z0,z1,z3,z4,z5,z6,z226]),(0,[z17,z0,z1,z3,z4,z59,z6])],[(0,[z227,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z228,z6]),(0,[z229,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z157,z4,z5,z158])],[(0,[z0,z1,z3,z4,z5,z230,z6]),(0,[z231,z0,z1,z3,z4,z5,z6]),(0,[z0,z232,z169,z1,z3,z4,z6]),(0,[z0,z169,z3,z4,z175,z5,z6]),(0,[z0,z233,z1,z3,z4,z5,z6]),(0,[z87,z0,z1,z3,z4,z6,z234]),(0,[z235,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z236])],[(0,[z25,z0,z237,z3,z4,z5,z6]),(0,[z238,z0,z1,z3,z4,z5,z6]),(0,[z239,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z139,z6]),(0,[z45,z0,z1,z3,z4,z118,z6]),(0,[z0,z1,z65,z3,z4,z5,z6]),(0,[z0,z1,z240,z3,z4,z5,z6])],[],[(0,[z109,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z241]),(0,[z0,z1,z3,z4,z5,z6,z242]),(0,[z0,z31,z1,z3,z4,z5,z6]),(0,[z243,z0,z1,z3,z81,z4,z6]),(0,[z0,z3,z4,z5,z110,z6,z244]),(0,[z145,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z6,z178]),(0,[z245,z0,z1,z3,z4,z5,z6]),(1,[z0,z169,z3,z175,z5,z6])],[(0,[z0,z246,z1,z3,z4,z5,z6]),(0,[z247,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z138])],[],[(0,[z248,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z175,z5,z49,z6]),(0,[z0,z1,z3,z4,z5,z6,z249])],[(0,[z0,z1,z250,z3,z4,z5,z6]),(0,[z0,z80,z1,z3,z4,z251,z6]),(0,[z252,z0,z1,z3,z4,z5,z6]),(0,[z195,z0,z1,z77,z4,z5,z6])],[(0,[z0,z26,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z120,z244]),(0,[z0,z1,z3,z4,z5,z6,z253]),(0,[z254,z0,z1,z3,z4,z5,z6]),(0,[z17,z0,z1,z3,z4,z5,z255]),(0,[z0,z1,z3,z4,z5,z6,z256])],[(0,[z0,z1,z3,z4,z5,z201,z244]),(0,[z257,z0,z169,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z258])],[(0,[z259,z0,z1,z3,z4,z5,z6]),(0,[z260,z0,z1,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z6]),(0,[z261,z0,z1,z3,z4,z5,z6]),(0,[z262,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z263,z1,z3,z5,z49,z6]),(0,[z0,z1,z3,z4,z5,z264,z6]),(0,[z0,z1,z265,z3,z4,z5,z6])],[(0,[z0,z1,z3,z266,z4,z5,z6]),(0,[z0,z267,z169,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z268,z6]),(0,[z0,z1,z269,z3,z4,z5,z6]),(0,[z0,z270,z1,z3,z4,z5,z6]),(0,[z271,z0,z1,z3,z4,z5,z6])],[(0,[z98,z0,z1,z3,z4,z5,z6]),(0,[z272,z0,z1,z3,z4,z5,z6])],[(0,[z273,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z274]),(0,[z0,z1,z275,z3,z4,z5,z6]),(0,[z0,z8,z1,z3,z4,z6,z234]),(0,[z0,z276,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z277])],[(0,[z0,z1,z3,z4,z5,z278,z6]),(0,[z114,z98,z0,z1,z3,z5,z6]),(0,[z0,z1,z279,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z220,z5,z6])],[(0,[z0,z1,z237,z3,z4,z5,z6]),(0,[z280,z1,z237,z3,z4,z5,z6]),(1,[z75,z0,z1,z3,z4,z6]),(0,[z116,z0,z1,z3,z4,z118,z6]),(0,[z281,z0,z1,z3,z4,z5,z6]),(0,[z282,z0,z1,z3,z4,z5,z6])],[(0,[z283,z0,z1,z3,z4,z5,z6]),(0,[z284,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z285,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z286]),(0,[z287,z0,z1,z3,z4,z5,z6])],[(0,[z51,z0,z1,z3,z175,z5,z6]),(0,[z145,z0,z1,z3,z5,z211,z6]),(0,[z0,z1,z288,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z289])]],
   [[(0,[z0,z1,z3,z4,z5,z290,z6]),(0,[z291,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z292,z3,z4,z5,z6])],[(0,[z293,z0,z1,z3,z4,z5,z6]),(0,[z294,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z295,z6])],[(0,[z30,z0,z1,z3,z4,z5,z6]),(0,[z0,z263,z3,z4,z175,z5,z6]),(0,[z51,z39,z0,z1,z3,z4,z6])],[(0,[z296,z0,z1,z3,z4,z5,z6]),(0,[z0,z297,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z107,z46,z6])],[(0,[z0,z1,z3,z4,z5,z298,z6]),(0,[z299,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z107,z49,z6]),(0,[z0,z1,z300,z3,z4,z5,z6])],[(0,[z0,z1,z3,z301,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z302,z6]),(0,[z243,z0,z1,z3,z4,z5,z6]),(0,[z303,z0,z1,z3,z4,z5,z6])],[(0,[z304,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z305,z3,z4,z5,z6]),(0,[z306,z0,z1,z3,z4,z5,z6]),(0,[z307,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z308])],[(0,[z45,z116,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z309,z5,z6]),(0,[z0,z310,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z311,z6]),(0,[z0,z1,z3,z312,z4,z5,z6])]],
   [[(0,[z58,z116,z0,z1,z3,z4,z6]),(0,[z0,z1,z313,z3,z4,z5,z6]),(0,[z0,z314,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z315,z6]),(0,[z0,z1,z3,z316,z4,z5,z6])],[(0,[z0,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z317]),(0,[z280,z0,z1,z3,z4,z5,z6]),(1,[z184,z0,z1,z3,z5,z6]),(0,[z0,z31,z1,z4,z5,z211,z6]),(0,[z0,z1,z3,z4,z5,z6,z318]),(0,[z0,z1,z3,z4,z5,z319,z6])],[(0,[z0,z1,z320,z3,z4,z5,z6]),(0,[z0,z1,z321,z3,z4,z5,z6]),(0,[z0,z322,z1,z3,z4,z5,z6]),(1,[z0,z232,z1,z3,z4,z6]),(0,[z323,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z324,z6]),(0,[z67,z45,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z251,z6]),(0,[z0,z325,z1,z3,z4,z5,z110]),(0,[z17,z0,z1,z4,z5,z6,z142]),(0,[z0,z326,z1,z3,z4,z5,z6]),(0,[z327,z0,z1,z3,z4,z5,z6])],[(0,[z328,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z329,z5,z6])],[(0,[z13,z0,z1,z3,z4,z5,z6]),(0,[z87,z0,z40,z1,z3,z4,z6]),(0,[z145,z0,z1,z3,z330,z4,z6])],[(0,[z45,z87,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z331,z6]),(0,[z0,z1,z3,z4,z5,z332,z6]),(0,[z0,z1,z3,z4,z5,z6,z333])],[(0,[z131,z0,z3,z4,z5,z6,z120]),(0,[z0,z1,z334,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z335]),(0,[z51,z87,z0,z1,z3,z4,z6])]],
   [[(0,[z336,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z43,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z337]),(0,[z0,z1,z3,z4,z338,z5,z6]),(0,[z0,z325,z1,z3,z4,z5,z6]),(0,[z339,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z91,z3,z4,z97,z6]),(0,[z340,z0,z1,z3,z4,z5,z6]),(0,[z184,z0,z1,z3,z5,z6,z120]),(0,[z0,z341,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z342,z6]),(0,[z0,z1,z3,z4,z5,z343,z6]),(0,[z344,z0,z1,z3,z4,z5,z6])],[(1,[z0,z267,z1,z4,z5,z6])],[(0,[z0,z7,z1,z3,z4,z5,z6]),(0,[z345,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z162,z5,z6])],[(0,[z0,z1,z3,z4,z346,z5,z6]),(0,[z0,z1,z18,z3,z4,z5,z255])],[(0,[z0,z1,z347,z3,z4,z5,z6]),(0,[z348,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z349,z6]),(0,[z350,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z105,z3,z4,z6]),(0,[z0,z1,z3,z351,z4,z5,z6])],[(0,[z352,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z353,z3,z4,z5,z6]),(0,[z354,z0,z1,z3,z4,z5,z6]),(0,[z146,z0,z1,z3,z175,z5,z6])],[(0,[z0,z1,z355,z3,z4,z5,z6]),(1,[z116,z1,z3,z4,z118,z6]),(0,[z0,z31,z1,z4,z5,z46,z6]),(1,[z0,z1,z3,z356,z4,z6]),(0,[z87,z0,z1,z77,z3,z4,z6])]],
   [[(0,[z25,z0,z1,z3,z4,z5,z6]),(0,[z1,z91,z3,z4,z5,z12,z6]),(0,[z116,z0,z1,z3,z4,z167,z6]),(0,[z51,z0,z8,z1,z3,z4,z6])],[(0,[z0,z1,z3,z4,z5,z357,z6]),(0,[z358,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z103]),(0,[z0,z1,z81,z4,z5,z211,z6]),(0,[z0,z263,z169,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z359,z6]),(0,[z0,z360,z1,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z361,z3,z4,z5,z6]),(0,[z362,z0,z1,z3,z4,z5,z6]),(0,[z145,z146,z0,z1,z4,z5,z6])],[(0,[z363,z0,z1,z3,z4,z5,z6]),(0,[z0,z364,z1,z3,z4,z5,z6]),(1,[z257,z0,z263,z3,z5,z6]),(0,[z0,z1,z3,z4,z107,z5,z234])],[(0,[z0,z1,z365,z3,z4,z5,z6]),(0,[z366,z0,z1,z3,z4,z5,z6]),(0,[z0,z232,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z180,z5,z6])],[(0,[z13,z0,z1,z3,z5,z99,z6]),(0,[z0,z1,z367,z3,z4,z5,z6]),(0,[z0,z1,z368,z3,z4,z5,z6]),(0,[z0,z1,z369,z3,z4,z5,z6])],[(0,[z0,z370,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z371]),(0,[z0,z1,z372,z3,z4,z5,z6]),(0,[z373,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z374,z6]),(0,[z0,z1,z3,z375,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z376,z6])],[(0,[z11,z0,z1,z4,z5,z255,z6]),(0,[z0,z1,z3,z377,z4,z5,z6])]],
   [[(0,[z182,z0,z1,z237,z3,z4,z6]),(0,[z0,z80,z1,z3,z4,z5,z6]),(0,[z378,z0,z1,z3,z4,z5,z6]),(0,[z379,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z380,z4,z5,z6]),(0,[z0,z1,z381,z3,z4,z5,z6])],[(0,[z382,z0,z1,z3,z4,z5,z6]),(0,[z383,z0,z1,z3,z4,z5,z6]),(0,[z195,z0,z1,z81,z4,z5,z6])],[(0,[z0,z169,z1,z3,z175,z5,z6])],[(0,[z0,z1,z3,z4,z5,z12,z6]),(1,[z284,z1,z3,z4,z5,z120]),(0,[z0,z1,z3,z5,z6,z384,z120]),(0,[z0,z1,z3,z4,z5,z385,z6]),(0,[z132,z0,z1,z3,z4,z5,z110]),(0,[z0,z1,z3,z4,z5,z6,z386]),(0,[z387,z0,z1,z3,z4,z5,z6])],[(0,[z0,z388,z1,z3,z4,z5,z6]),(0,[z257,z0,z1,z3,z175,z5,z6]),(0,[z132,z150,z1,z3,z4,z5,z6]),(0,[z0,z1,z389,z3,z4,z5,z6]),(0,[z0,z1,z390,z3,z4,z5,z6]),(0,[z391,z0,z1,z3,z4,z5,z6])],[(0,[z1,z355,z3,z4,z5,z118,z6]),(0,[z0,z392,z1,z3,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z5,z167])],[(0,[z0,z1,z393,z3,z4,z5,z6]),(0,[z116,z0,z8,z1,z3,z4,z6]),(1,[z45,z1,z355,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z394,z6]),(0,[z0,z1,z81,z4,z5,z46,z6]),(0,[z0,z8,z1,z77,z3,z4,z6]),(0,[z39,z0,z1,z3,z4,z144,z6]),(1,[z132,z0,z3,z4,z5,z244]),(0,[z0,z1,z3,z4,z5,z395,z6]),(0,[z396,z0,z1,z3,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z107,z6])]],
   [[(0,[z0,z1,z397,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z398,z6]),(0,[z399,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z400,z5,z6]),(0,[z0,z1,z3,z4,z5,z401,z6]),(0,[z0,z1,z3,z4,z5,z6,z6]),(0,[z195,z39,z0,z1,z3,z4,z6])],[(0,[z0,z1,z402,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z403,z6]),(0,[z404,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z405,z6]),(0,[z114,z0,z1,z3,z4,z5,z158]),(0,[z0,z406,z1,z3,z4,z5,z6])],[(0,[z0,z1,z407,z3,z4,z5,z6]),(0,[z408,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z409,z6]),(0,[z0,z325,z3,z4,z5,z110,z6]),(0,[z410,z0,z1,z3,z4,z5,z6]),(0,[z411,z0,z1,z3,z4,z5,z6])],[],[(0,[z0,z1,z3,z4,z5,z412,z6]),(0,[z0,z413,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z414,z6]),(0,[z415,z0,z1,z3,z4,z5,z6])],[(1,[z25,z237,z3,z4,z5,z6]),(1,[z0,z1,z170,z4,z5,z6]),(1,[z186,z1,z3,z4,z5,z6])]],
   [[(0,[z416,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z417,z3,z4,z5,z6]),(0,[z0,z1,z418,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z419]),(0,[z0,z1,z420,z3,z4,z5,z6]),(0,[z0,z1,z3,z421,z4,z5,z6]),(0,[z0,z1,z422,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z144,z6])],[(1,[z423,z0,z1,z4,z5,z6]),(0,[z0,z1,z424,z3,z4,z5,z6])],[(0,[z0,z1,z3,z425,z4,z5,z6]),(0,[z426,z0,z1,z3,z4,z5,z6]),(1,[z98,z1,z3,z5,z99,z6]),(0,[z1,z2,z3,z4,z5,z99,z6]),(0,[z0,z427,z1,z3,z4,z5,z6]),(0,[z195,z0,z31,z1,z4,z5,z6]),(0,[z428,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z429,z4,z5,z6]),(0,[z430,z0,z1,z3,z4,z5,z6])],[(0,[z25,z0,z3,z4,z5,z110,z6]),(0,[z0,z1,z3,z4,z4,z5,z6]),(1,[z0,z8,z3,z4,z144,z6])],[(0,[z98,z1,z3,z4,z5,z99,z6]),(0,[z0,z1,z3,z4,z431,z5,z6]),(0,[z0,z432,z1,z3,z4,z5,z6]),(0,[z132,z0,z3,z4,z5,z6,z244]),(0,[z0,z1,z3,z4,z5,z6,z244]),(0,[z195,z87,z0,z1,z3,z4,z6]),(1,[z0,z1,z3,z157,z5,z158])],[(0,[z0,z1,z3,z4,z5,z433,z6]),(0,[z0,z1,z3,z4,z180,z5,z6])],[(0,[z0,z1,z3,z4,z5,z5,z6]),(0,[z0,z1,z3,z4,z5,z434,z6]),(1,[z0,z1,z3,z5,z6,z384]),(0,[z435,z0,z1,z3,z4,z5,z6]),(0,[z30,z0,z31,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z436,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z437,z5,z6]),(1,[z0,z1,z3,z330,z4,z6]),(0,[z0,z1,z3,z4,z5,z255,z6])],[(0,[z0,z438,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z88,z4,z5,z6]),(1,[z0,z1,z3,z4,z222,z6])],[(0,[z0,z1,z3,z4,z5,z6,z439])],[(0,[z440,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z441,z5,z6]),(0,[z0,z442,z1,z3,z4,z5,z6]),(0,[z17,z0,z1,z3,z4,z84,z6])],[(1,[z13,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z4,z443,z6]),(0,[z0,z1,z3,z4,z444,z5,z6])],[(1,[z0,z1,z3,z4,z5,z412]),(0,[z195,z0,z8,z1,z3,z4,z6]),(0,[z0,z1,z3,z445,z4,z5,z6]),(0,[z0,z446,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z447,z6]),(0,[z423,z0,z1,z4,z5,z6,z120]),(0,[z0,z448,z1,z3,z4,z5,z6]),(0,[z0,z449,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z450])]],
   [[(0,[z17,z11,z0,z1,z4,z5,z6]),(0,[z451,z0,z1,z3,z4,z5,z6]),(0,[z452,z0,z1,z3,z4,z5,z6]),(0,[z0,z453,z1,z3,z4,z5,z6]),(0,[z0,z454,z1,z3,z4,z5,z6]),(0,[z455,z0,z1,z3,z4,z5,z6])],[(0,[z0,z456,z1,z3,z4,z5,z6])],[(0,[z423,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z457]),(0,[z114,z0,z1,z3,z5,z6,z138])],[(0,[z284,z280,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z99,z6]),(0,[z45,z39,z0,z1,z3,z4,z6]),(0,[z458,z0,z1,z3,z4,z5,z6])],[(0,[z17,z19,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z110,z6])],[(0,[z98,z0,z1,z3,z5,z158,z6]),(0,[z0,z459,z1,z3,z4,z5,z6]),(0,[z0,z460,z1,z3,z4,z5,z6])],[(1,[z58,z0,z1,z3,z4,z234])]],
   [[(0,[z0,z1,z43,z237,z3,z4,z6]),(0,[z109,z0,z26,z3,z4,z5,z6]),(0,[z461,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z462]),(0,[z0,z1,z463,z3,z4,z5,z6]),(0,[z0,z464,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z465,z5,z6]),(1,[z0,z1,z3,z4,z6,z466]),(0,[z0,z467,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z468,z6]),(0,[z132,z0,z325,z3,z4,z5,z6])],[(0,[z45,z0,z1,z355,z3,z4,z6]),(1,[z131,z0,z3,z4,z5,z6]),(0,[z0,z267,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z356,z4,z175,z6]),(0,[z67,z195,z0,z1,z3,z4,z6])],[(0,[z11,z0,z1,z91,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z469]),(0,[z0,z1,z470,z3,z4,z5,z6]),(0,[z45,z0,z1,z3,z4,z167,z6]),(0,[z280,z0,z1,z3,z4,z5,z120]),(0,[z195,z39,z0,z1,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z6,z234])],[],[(0,[z0,z1,z471,z3,z4,z5,z6]),(0,[z472,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z473]),(0,[z474,z0,z1,z3,z4,z5,z6]),(0,[z51,z0,z1,z3,z88,z5,z6])],[(0,[z0,z1,z475,z3,z4,z5,z6]),(0,[z11,z0,z1,z4,z5,z12,z6]),(0,[z0,z73,z1,z3,z4,z5,z6]),(0,[z0,z1,z476,z3,z4,z5,z6])],[(0,[z25,z1,z237,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z477,z6]),(0,[z478,z0,z1,z3,z4,z5,z6]),(0,[z479,z0,z1,z3,z4,z5,z6]),(0,[z0,z40,z1,z3,z4,z5,z6]),(0,[z0,z1,z480,z3,z4,z5,z6])]],
   [[(0,[z109,z1,z3,z4,z5,z6,z120]),(0,[z0,z481,z1,z3,z4,z5,z6]),(0,[z0,z1,z482,z3,z4,z5,z6]),(0,[z17,z0,z1,z3,z4,z5,z142])],[(0,[z39,z116,z0,z1,z3,z4,z6]),(0,[z0,z3,z4,z5,z6,z103,z120]),(0,[z0,z1,z3,z4,z5,z6,z384]),(0,[z0,z483,z1,z3,z4,z5,z6]),(0,[z150,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z484,z6]),(0,[z0,z1,z3,z157,z4,z5,z138]),(0,[z0,z1,z3,z4,z5,z6,z485])],[(0,[z0,z1,z77,z4,z5,z46,z6]),(0,[z0,z1,z3,z4,z5,z46,z6]),(0,[z0,z1,z4,z5,z255,z6,z142]),(0,[z0,z486,z1,z3,z4,z5,z6])],[(0,[z487,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z488,z3,z4,z5,z6]),(0,[z489,z0,z1,z3,z4,z5,z6]),(0,[z490,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z107,z167,z6])],[(0,[z11,z0,z1,z3,z4,z5,z6]),(0,[z0,z491,z1,z3,z4,z5,z6]),(0,[z492,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z493,z3,z4,z5,z6]),(0,[z494,z0,z1,z3,z4,z5,z6]),(0,[z495,z0,z1,z3,z4,z5,z6]),(0,[z0,z496,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z497,z6]),(0,[z0,z1,z498,z3,z4,z5,z6]),(0,[z499,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z500,z6]),(0,[z0,z1,z3,z4,z5,z501,z6]),(0,[z0,z1,z3,z88,z4,z46,z6])],[(0,[z0,z1,z3,z4,z5,z502,z6]),(0,[z0,z1,z3,z88,z4,z49,z6])],[(1,[z19,z1,z91,z4,z5,z6]),(0,[z0,z503,z1,z3,z4,z5,z6]),(1,[z0,z7,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z504,z5,z6]),(0,[z0,z1,z3,z4,z5,z222,z6])]],
   [[(0,[z505,z0,z1,z3,z4,z5,z6]),(0,[z67,z116,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z506])],[(0,[z13,z98,z1,z3,z4,z5,z6]),(0,[z13,z0,z1,z3,z5,z158,z6]),(0,[z280,z0,z1,z3,z4,z5,z201]),(0,[z0,z1,z3,z4,z5,z6,z507]),(0,[z0,z1,z3,z88,z5,z49,z6])],[(0,[z0,z1,z3,z4,z5,z508,z6]),(0,[z0,z1,z3,z4,z5,z509,z6]),(0,[z116,z0,z1,z355,z3,z4,z6]),(0,[z45,z0,z8,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z443,z6]),(0,[z510,z0,z1,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z59,z6]),(0,[z51,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z234])],[(0,[z511,z0,z1,z3,z4,z5,z6]),(0,[z98,z0,z1,z2,z3,z5,z6]),(0,[z0,z512,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z513,z4,z5,z6])],[(0,[z0,z514,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z515,z6]),(0,[z67,z51,z0,z1,z3,z4,z6]),(1,[z0,z1,z482,z5,z211,z6]),(0,[z145,z0,z1,z3,z4,z516,z6]),(0,[z517,z0,z1,z3,z4,z5,z6])],[(0,[z518,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z201,z110]),(0,[z519,z0,z1,z3,z4,z5,z6]),(1,[z243,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z520,z5,z6])],[(0,[z0,z1,z3,z4,z5,z521,z6]),(0,[z0,z1,z3,z4,z5,z522,z6])]],
   [[(0,[z523,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z524]),(0,[z30,z0,z1,z81,z4,z5,z6]),(0,[z0,z325,z1,z3,z4,z5,z244]),(0,[z0,z1,z3,z4,z525,z5,z6])],[(0,[z0,z1,z526,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z527]),(0,[z0,z1,z3,z4,z5,z6,z528])],[(0,[z529,z0,z1,z3,z4,z5,z6]),(0,[z530,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z531,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z532,z6]),(0,[z0,z1,z3,z4,z5,z533,z6]),(0,[z534,z0,z1,z3,z4,z5,z6]),(0,[z67,z0,z40,z3,z4,z5,z6])],[(0,[z25,z0,z1,z3,z4,z5,z419]),(0,[z535,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z536,z6]),(0,[z537,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z538,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z539,z6]),(0,[z145,z0,z1,z482,z4,z5,z6]),(1,[z0,z1,z77,z4,z46,z6])],[(1,[z0,z1,z3,z4,z5,z419]),(0,[z0,z1,z2,z3,z4,z139,z6]),(0,[z0,z1,z3,z4,z540,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z466]),(0,[z541,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z542,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z543,z6]),(0,[z0,z1,z3,z4,z5,z544,z6])]],
   [[(0,[z545,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z5,z158,z6,z138])],[(0,[z546,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z311,z5,z6])],[(0,[z116,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z120]),(0,[z0,z1,z3,z4,z6,z466,z120]),(0,[z0,z1,z3,z4,z5,z6,z547]),(0,[z0,z1,z548,z3,z4,z5,z6]),(0,[z0,z40,z1,z3,z4,z46,z6]),(1,[z0,z1,z3,z4,z6,z125]),(0,[z0,z1,z482,z4,z5,z211,z6])],[(0,[z0,z40,z1,z3,z4,z49,z6]),(0,[z0,z1,z549,z3,z4,z5,z6]),(0,[z39,z0,z1,z3,z88,z4,z6]),(1,[z17,z0,z1,z4,z5,z142])],[(0,[z0,z1,z1,z3,z4,z5,z6]),(0,[z132,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z550])],[(0,[z0,z1,z3,z3,z4,z5,z6]),(1,[z0,z1,z76,z4,z5,z6]),(0,[z0,z8,z1,z76,z4,z5,z6]),(0,[z0,z551,z1,z3,z4,z5,z6]),(0,[z146,z0,z1,z105,z3,z4,z6]),(0,[z0,z1,z77,z3,z4,z5,z6]),(0,[z552,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z553]),(0,[z19,z1,z91,z3,z4,z5,z6]),(0,[z75,z0,z1,z2,z3,z4,z6]),(0,[z116,z1,z3,z4,z5,z118,z6]),(0,[z0,z1,z554,z3,z4,z5,z6]),(0,[z555,z0,z1,z3,z4,z5,z6]),(0,[z556,z0,z1,z3,z4,z5,z6])],[(0,[z557,z0,z1,z3,z4,z5,z6]),(0,[z558,z0,z1,z3,z4,z5,z6]),(0,[z559,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z18,z3,z4,z5,z142])]],
   [[(0,[z0,z1,z3,z4,z560,z5,z6]),(0,[z0,z1,z561,z3,z4,z5,z6]),(0,[z0,z1,z562,z3,z4,z5,z6]),(0,[z0,z1,z3,z563,z4,z5,z6]),(0,[z30,z0,z80,z3,z4,z5,z6]),(0,[z0,z564,z1,z3,z4,z5,z6]),(0,[z39,z0,z1,z3,z4,z5,z6]),(0,[z39,z0,z1,z3,z4,z107,z6])],[(0,[z114,z13,z0,z1,z3,z5,z6]),(0,[z67,z0,z1,z3,z4,z144,z6]),(1,[z0,z1,z18,z4,z5,z255])],[(0,[z51,z0,z263,z1,z3,z5,z6]),(0,[z67,z0,z1,z3,z88,z4,z6]),(0,[z0,z1,z3,z565,z4,z5,z6]),(0,[z146,z0,z1,z3,z4,z5,z6])],[(0,[z566,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z567,z6]),(0,[z0,z1,z3,z4,z568,z5,z6])],[(0,[z0,z1,z569,z3,z4,z5,z6])],[(0,[z570,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z571,z6]),(0,[z0,z1,z3,z4,z572,z5,z6]),(0,[z0,z1,z3,z4,z5,z573,z6]),(0,[z0,z1,z3,z4,z5,z574,z6]),(0,[z0,z1,z3,z4,z46,z6,z234])],[(0,[z0,z1,z575,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z576]),(0,[z0,z1,z3,z4,z577,z5,z6]),(0,[z578,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z579]),(0,[z580,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z581,z6]),(0,[z0,z1,z3,z4,z5,z582,z6])],[(0,[z67,z0,z1,z3,z4,z5,z6]),(0,[z67,z0,z1,z3,z4,z107,z6]),(0,[z0,z1,z3,z4,z311,z110,z6]),(0,[z0,z1,z3,z4,z5,z583,z6])]],
   [[(0,[z584,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z585,z6]),(0,[z0,z1,z3,z586,z4,z5,z6]),(0,[z0,z1,z587,z3,z4,z5,z6])],[(0,[z588,z0,z1,z3,z4,z5,z6]),(0,[z132,z0,z1,z3,z4,z5,z244]),(0,[z146,z0,z1,z482,z3,z5,z6]),(0,[z0,z1,z3,z4,z167,z6,z234])],[(0,[z0,z589,z1,z3,z4,z5,z6]),(0,[z0,z1,z590,z3,z4,z5,z6]),(0,[z0,z591,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z592,z6])],[(0,[z593,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z594,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z595])],[],[(0,[z26,z1,z237,z3,z4,z5,z6]),(0,[z596,z0,z1,z3,z4,z5,z6]),(0,[z19,z0,z1,z4,z5,z255,z6]),(1,[z0,z481,z1,z3,z5,z6]),(0,[z597,z0,z1,z3,z4,z5,z6]),(0,[z87,z0,z1,z3,z4,z144,z6]),(0,[z0,z1,z3,z4,z5,z598,z6]),(0,[z599,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z600,z4,z5,z6])],[(0,[z25,z0,z1,z3,z4,z5,z412]),(0,[z0,z169,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z601])]],
   [[(0,[z109,z0,z237,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z602,z6]),(0,[z0,z1,z3,z4,z5,z603,z6]),(0,[z0,z1,z3,z4,z5,z158,z6])],[(0,[z1,z237,z3,z4,z5,z6,z120]),(0,[z0,z604,z1,z3,z4,z5,z6]),(0,[z257,z0,z1,z3,z4,z5,z6]),(0,[z132,z186,z1,z3,z4,z5,z6]),(0,[z195,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z605,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z157,z5,z6]),(0,[z0,z606,z1,z3,z4,z5,z6])],[(0,[z607,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z170,z4,z5,z6]),(0,[z404,z0,z1,z3,z4,z175,z6]),(0,[z608,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z609]),(0,[z610,z0,z1,z3,z4,z5,z6])],[(0,[z0,z611,z1,z3,z4,z5,z6]),(0,[z284,z0,z1,z3,z4,z5,z120]),(0,[z612,z0,z1,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z4,z162,z6])],[(0,[z0,z613,z1,z3,z4,z5,z6]),(0,[z614,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z615])],[(0,[z616,z0,z1,z3,z4,z5,z6]),(0,[z617,z0,z1,z3,z4,z5,z6]),(0,[z116,z0,z1,z3,z4,z46,z6]),(0,[z618,z0,z1,z3,z4,z5,z6])],[],[(0,[z132,z25,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z125]),(0,[z0,z1,z3,z4,z5,z211,z6]),(0,[z619,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z620,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z516,z6]),(0,[z0,z1,z77,z3,z4,z46,z6]),(0,[z0,z1,z3,z157,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z621])],[(0,[z622,z0,z1,z3,z4,z5,z6]),(0,[z623,z0,z1,z3,z4,z5,z6]),(0,[z0,z481,z80,z1,z3,z5,z6]),(0,[z146,z0,z263,z1,z3,z5,z6]),(1,[z0,z1,z3,z4,z205,z6]),(0,[z624,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z77,z3,z4,z49,z6])],[(0,[z0,z1,z3,z4,z5,z625,z6]),(0,[z626,z0,z1,z3,z4,z5,z6]),(0,[z257,z0,z263,z3,z4,z5,z6]),(0,[z0,z1,z627,z3,z4,z5,z6])],[(0,[z0,z1,z628,z3,z4,z5,z6])],[(0,[z0,z1,z629,z3,z4,z5,z6]),(0,[z630,z0,z1,z3,z4,z5,z6]),(0,[z631,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z632,z3,z4,z5,z6]),(0,[z146,z0,z1,z4,z5,z211,z6])],[(0,[z0,z1,z3,z4,z633,z5,z6]),(0,[z0,z1,z3,z634,z4,z5,z6])],[(0,[z0,z1,z3,z635,z4,z5,z6]),(0,[z0,z8,z1,z3,z4,z144,z6]),(0,[z0,z1,z3,z4,z5,z6,z636]),(0,[z0,z637,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z638,z6])],[(0,[z182,z0,z1,z3,z4,z5,z6]),(0,[z639,z0,z1,z3,z4,z5,z6]),(0,[z0,z640,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z641])]],
   [[(0,[z0,z1,z3,z642,z4,z5,z6]),(0,[z0,z1,z643,z3,z4,z5,z6]),(0,[z145,z0,z1,z81,z4,z5,z6])],[(0,[z284,z0,z1,z3,z4,z5,z201]),(0,[z0,z31,z3,z81,z4,z5,z6]),(0,[z0,z1,z644,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z4,z5,z138]),(0,[z645,z0,z1,z3,z4,z5,z6])],[(0,[z280,z109,z1,z3,z4,z5,z6]),(0,[z646,z0,z1,z3,z4,z5,z6]),(0,[z647,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z255,z6])],[(0,[z0,z1,z648,z3,z4,z5,z6])],[(0,[z0,z1,z65,z3,z81,z4,z6]),(0,[z39,z0,z1,z3,z4,z6,z234])],[(0,[z0,z649,z1,z3,z4,z5,z6]),(0,[z78,z0,z1,z91,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z650])],[(0,[z651,z0,z1,z3,z4,z5,z6]),(0,[z0,z263,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z49,z6])],[(0,[z0,z31,z80,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z652])]],
   [[(0,[z653,z0,z1,z3,z4,z5,z6]),(1,[z11,z1,z4,z5,z12,z6]),(0,[z654,z0,z1,z3,z4,z5,z6]),(0,[z257,z0,z263,z1,z3,z5,z6]),(0,[z39,z0,z1,z4,z5,z46,z6]),(0,[z0,z1,z655,z3,z4,z5,z6]),(0,[z656,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z657,z3,z4,z5,z6])],[],[(0,[z11,z19,z1,z3,z4,z5,z6]),(0,[z658,z0,z1,z3,z4,z5,z6]),(1,[z404,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z659,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z660]),(0,[z0,z1,z661,z3,z4,z5,z6])],[(0,[z662,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z663]),(0,[z67,z0,z1,z3,z4,z6,z234])],[(0,[z0,z1,z3,z4,z664,z5,z6]),(0,[z546,z0,z1,z3,z4,z6,z120]),(0,[z0,z8,z3,z4,z5,z144,z6]),(0,[z0,z1,z665,z3,z4,z5,z6])],[(0,[z45,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z4,z5,z6,z178]),(0,[z666,z0,z1,z3,z4,z5,z6]),(1,[z30,z0,z31,z4,z5,z6]),(0,[z667,z0,z1,z3,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z5,z234])],[(0,[z0,z668,z1,z3,z4,z5,z6]),(0,[z669,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z670,z6]),(0,[z0,z1,z671,z3,z4,z5,z6]),(1,[z0,z1,z3,z220,z5,z6]),(0,[z0,z1,z3,z4,z144,z46,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z672,z6]),(0,[z0,z1,z3,z4,z144,z49,z6]),(0,[z0,z1,z3,z4,z5,z673,z6]),(0,[z0,z1,z3,z4,z5,z6,z674]),(0,[z0,z1,z3,z4,z5,z675,z6])],[(0,[z25,z109,z1,z3,z4,z5,z6]),(0,[z145,z0,z31,z1,z4,z5,z6]),(0,[z676,z0,z1,z3,z4,z5,z6])],[(0,[z284,z1,z3,z4,z5,z6,z120]),(0,[z0,z169,z1,z3,z4,z443,z6]),(0,[z0,z1,z3,z330,z4,z5,z6]),(0,[z0,z1,z3,z4,z677,z5,z6])],[(0,[z678,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z679]),(0,[z680,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z482,z3,z5,z211,z6])],[(0,[z681,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z682,z5,z6]),(0,[z683,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z684,z6]),(0,[z0,z1,z3,z4,z5,z685,z6]),(0,[z0,z1,z3,z4,z5,z6,z686]),(0,[z0,z1,z3,z4,z107,z5,z167])],[(0,[z687,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z516,z6]),(0,[z0,z1,z3,z4,z107,z5,z6])],[(0,[z0,z1,z3,z4,z5,z688,z6]),(0,[z0,z1,z3,z4,z5,z201,z6]),(0,[z280,z1,z3,z4,z5,z201,z6]),(0,[z0,z263,z1,z3,z5,z211,z6]),(0,[z0,z1,z3,z4,z5,z205,z6])],[]],
   [[(0,[z87,z116,z0,z1,z3,z4,z6]),(1,[z546,z0,z1,z3,z4,z6]),(0,[z689,z0,z1,z3,z4,z5,z6]),(0,[z17,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z690])],[(0,[z0,z1,z3,z691,z4,z5,z6]),(0,[z0,z692,z1,z3,z4,z5,z6]),(0,[z0,z1,z693,z3,z4,z5,z6])],[(0,[z19,z0,z1,z91,z4,z5,z6]),(1,[z0,z1,z3,z4,z97,z6]),(0,[z0,z1,z3,z4,z5,z6,z694]),(1,[z0,z73,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z695])],[(0,[z45,z1,z355,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z251,z6]),(0,[z145,z146,z0,z1,z3,z5,z6]),(0,[z696,z0,z1,z3,z4,z5,z6])],[(0,[z697,z0,z1,z3,z4,z5,z6]),(0,[z698,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z49,z6,z234])],[(0,[z699,z0,z1,z3,z4,z5,z6]),(0,[z19,z0,z1,z4,z5,z12,z6]),(0,[z0,z1,z700,z3,z4,z5,z6]),(0,[z701,z0,z1,z3,z4,z5,z6]),(0,[z0,z702,z1,z3,z4,z5,z6])],[(0,[z0,z703,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z84,z6])],[(0,[z704,z0,z1,z3,z4,z5,z6]),(1,[z280,z1,z3,z4,z5,z201]),(0,[z0,z202,z80,z1,z3,z4,z6]),(0,[z0,z1,z3,z356,z4,z5,z6]),(1,[z0,z325,z3,z4,z5,z110]),(0,[z0,z705,z1,z3,z4,z5,z6]),(0,[z706,z0,z1,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z3,z4,z5,z707]),(0,[z184,z0,z1,z3,z5,z6]),(0,[z0,z3,z4,z5,z6,z708]),(0,[z0,z1,z81,z4,z251,z6]),(0,[z0,z202,z80,z81,z4,z6]),(0,[z0,z1,z3,z709,z4,z6]),(0,[z0,z1,z3,z4,z5,z710]),(0,[z0,z1,z3,z4,z107,z710])],[(0,[z45,z1,z147,z3,z4,z6]),(0,[z0,z1,z3,z4,z711,z6])],[(0,[z0,z1,z3,z4,z712,z6]),(0,[z0,z1,z3,z4,z5,z713]),(0,[z0,z1,z3,z4,z714,z6]),(0,[z0,z715,z3,z4,z5,z6]),(0,[z0,z716,z3,z4,z5,z6]),(0,[z0,z1,z717,z4,z5,z6]),(0,[z0,z1,z3,z4,z574,z234])],[(0,[z0,z1,z3,z4,z5,z718]),(0,[z1,z3,z4,z5,z201,z719]),(0,[z114,z0,z1,z3,z5,z138])]],
   [[(0,[z0,z1,z3,z4,z139,z6]),(0,[z720,z0,z1,z3,z4,z6]),(0,[z0,z1,z721,z4,z5,z6]),(0,[z0,z1,z722,z3,z4,z6])],[(0,[z0,z1,z3,z4,z723,z6]),(0,[z1,z3,z4,z5,z6,z719]),(0,[z0,z1,z724,z3,z4,z6]),(0,[z725,z1,z3,z4,z5,z6]),(0,[z145,z146,z0,z1,z5,z6])],[(0,[z726,z0,z1,z3,z4,z6]),(0,[z45,z1,z3,z4,z6,z641]),(0,[z0,z481,z1,z3,z251,z6]),(0,[z0,z1,z727,z4,z5,z6]),(0,[z0,z1,z3,z4,z107,z484]),(0,[z0,z1,z3,z4,z5,z728])],[(0,[z0,z1,z3,z4,z5,z729]),(0,[z0,z1,z43,z3,z4,z6]),(0,[z13,z75,z1,z2,z3,z6]),(0,[z0,z1,z170,z175,z5,z6]),(0,[z0,z1,z3,z730,z5,z6]),(0,[z0,z1,z3,z47,z49,z6]),(0,[z731,z0,z1,z3,z4,z6])]],
   [[(0,[z0,z1,z3,z4,z732,z6]),(0,[z0,z263,z1,z3,z443,z6]),(0,[z87,z0,z1,z22,z3,z6])],[(0,[z0,z733,z1,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z734]),(0,[z0,z1,z549,z5,z211,z6]),(0,[z87,z624,z0,z1,z3,z6]),(0,[z0,z1,z288,z4,z46,z6]),(0,[z0,z1,z3,z88,z504,z6]),(0,[z0,z1,z3,z4,z162,z6])],[(0,[z0,z3,z4,z5,z6,z735]),(0,[z0,z1,z736,z4,z5,z6]),(0,[z391,z87,z0,z1,z3,z6])],[(0,[z0,z1,z737,z4,z5,z6]),(0,[z0,z1,z5,z6,z384,z178]),(0,[z738,z0,z1,z3,z4,z6]),(0,[z0,z7,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z6,z739])]],
   [[(0,[z0,z1,z3,z740,z5,z6]),(0,[z0,z1,z3,z741,z5,z6]),(0,[z0,z40,z1,z3,z180,z6])],[(0,[z0,z1,z3,z742,z5,z6]),(0,[z0,z263,z16,z3,z5,z6]),(0,[z0,z7,z1,z180,z5,z6])],[(0,[z25,z182,z237,z3,z4,z6]),(0,[z0,z743,z1,z3,z4,z6]),(0,[z0,z744,z3,z4,z5,z6]),(0,[z0,z1,z3,z745,z5,z6]),(0,[z19,z1,z4,z5,z6,z386]),(0,[z0,z1,z746,z4,z5,z6]),(0,[z116,z1,z3,z4,z118,z6]),(0,[z0,z747,z8,z3,z4,z6]),(0,[z145,z146,z0,z1,z105,z6]),(0,[z0,z748,z1,z3,z5,z6]),(0,[z0,z1,z3,z749,z4,z6])],[(0,[z750,z0,z1,z3,z4,z5]),(0,[z0,z169,z3,z356,z175,z6]),(0,[z0,z1,z3,z5,z751,z138])]],
   [[(0,[z0,z1,z3,z752,z5,z6]),(0,[z0,z753,z1,z3,z5,z6]),(0,[z0,z1,z18,z4,z5,z728])],[(0,[z423,z546,z0,z1,z4,z6]),(0,[z0,z1,z3,z754,z4,z6]),(0,[z404,z0,z1,z3,z4,z6])],[(0,[z0,z1,z3,z4,z5,z755]),(0,[z1,z756,z4,z5,z12,z6]),(0,[z0,z757,z1,z4,z5,z6]),(0,[z243,z0,z1,z3,z4,z6]),(0,[z0,z1,z758,z3,z4,z6]),(0,[z0,z1,z759,z4,z5,z6]),(0,[z0,z1,z760,z3,z4,z6]),(0,[z0,z3,z4,z5,z6,z761]),(0,[z0,z762,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z763,z6])],[(0,[z0,z1,z3,z764,z5,z6]),(0,[z0,z1,z3,z4,z6,z765]),(0,[z0,z1,z3,z766,z5,z6]),(0,[z0,z1,z3,z5,z6,z767]),(0,[z768,z0,z3,z4,z5,z6]),(0,[z769,z0,z1,z3,z4,z6]),(0,[z284,z546,z1,z3,z4,z120]),(0,[z0,z770,z1,z3,z4,z6]),(0,[z0,z771,z1,z3,z4,z6]),(0,[z772,z0,z1,z3,z4,z5])]],
   [[(0,[z0,z773,z3,z4,z5,z6]),(0,[z774,z0,z1,z3,z5,z6]),(0,[z184,z0,z3,z5,z6,z103]),(0,[z0,z1,z4,z6,z466,z178]),(0,[z30,z0,z31,z4,z5,z6]),(0,[z775,z1,z3,z4,z5,z6]),(0,[z776,z0,z1,z3,z4,z6])],[],[(0,[z0,z1,z777,z4,z5,z6]),(0,[z67,z0,z347,z3,z4,z6]),(0,[z0,z1,z3,z220,z5,z6]),(0,[z0,z1,z77,z3,z180,z6]),(0,[z0,z1,z3,z778,z4,z6]),(0,[z0,z1,z3,z4,z107,z405])],[(0,[z131,z423,z0,z4,z5,z6]),(0,[z0,z1,z3,z4,z779,z6]),(0,[z67,z0,z40,z3,z4,z6]),(0,[z780,z1,z3,z4,z5,z6])]],
   [[(0,[z131,z284,z3,z4,z5,z120]),(0,[z0,z1,z3,z4,z781,z6]),(0,[z0,z1,z782,z4,z5,z6]),(0,[z0,z8,z3,z4,z568,z6]),(0,[z0,z1,z3,z4,z783,z6]),(0,[z784,z0,z1,z3,z5,z6])],[(0,[z0,z40,z1,z76,z4,z6]),(0,[z195,z0,z1,z3,z180,z6])],[(0,[z0,z1,z3,z4,z5,z419]),(0,[z132,z0,z3,z4,z5,z419]),(0,[z131,z109,z3,z4,z5,z6]),(0,[z785,z0,z1,z3,z4,z6]),(0,[z0,z80,z81,z4,z5,z6]),(0,[z0,z1,z786,z4,z5,z6]),(0,[z0,z747,z3,z4,z5,z6]),(0,[z787,z0,z1,z3,z4,z6])],[(0,[z0,z1,z4,z5,z6,z788]),(0,[z19,z1,z91,z4,z97,z6]),(0,[z0,z1,z3,z4,z789,z6]),(0,[z1,z790,z3,z4,z5,z6]),(0,[z284,z1,z3,z4,z5,z120]),(0,[z131,z0,z3,z5,z6,z384]),(0,[z0,z202,z1,z3,z220,z6]),(0,[z791,z1,z3,z4,z5,z6]),(0,[z0,z1,z792,z3,z5,z6]),(0,[z0,z1,z3,z4,z793,z6]),(0,[z0,z1,z76,z4,z144,z6]),(0,[z186,z1,z3,z4,z5,z110])]],
   [[(0,[z87,z784,z0,z1,z3,z6])],[(0,[z1,z91,z756,z4,z5,z6]),(0,[z794,z1,z3,z4,z5,z6])],[(0,[z0,z795,z1,z3,z5,z6]),(0,[z45,z1,z355,z3,z4,z6]),(0,[z0,z1,z3,z4,z6,z125]),(0,[z132,z0,z3,z4,z5,z244]),(0,[z0,z325,z3,z4,z110,z125]),(0,[z0,z1,z3,z4,z796,z6])],[(0,[z797,z0,z1,z3,z4,z6]),(0,[z0,z7,z8,z4,z144,z6]),(0,[z0,z40,z512,z3,z4,z6]),(0,[z17,z0,z1,z4,z5,z142])]],
   [[(0,[z0,z1,z3,z798,z5,z6]),(0,[z0,z1,z3,z4,z6,z799]),(0,[z0,z1,z3,z4,z800,z6]),(0,[z0,z1,z3,z4,z801,z6])],[(0,[z1,z802,z3,z4,z5,z6]),(0,[z0,z1,z803,z3,z4,z6]),(0,[z13,z1,z790,z3,z5,z6]),(0,[z804,z0,z1,z3,z4,z6]),(0,[z0,z73,z1,z3,z5,z6])],[(0,[z0,z1,z3,z4,z805,z6]),(0,[z0,z3,z4,z5,z6,z806]),(0,[z0,z1,z3,z4,z251,z6]),(0,[z0,z1,z3,z4,z6,z807]),(0,[z808,z0,z1,z3,z4,z6])],[(0,[z109,z1,z3,z4,z5,z419]),(0,[z0,z1,z3,z4,z5,z809]),(0,[z0,z3,z4,z5,z110,z371]),(0,[z0,z1,z77,z76,z4,z6]),(0,[z17,z0,z1,z4,z59,z142]),(0,[z114,z0,z1,z3,z222,z138])]],
   [[(0,[z0,z1,z3,z5,z158,z242]),(0,[z45,z0,z1,z76,z4,z6]),(0,[z0,z169,z3,z175,z5,z6]),(0,[z0,z263,z810,z3,z5,z6]),(0,[z0,z640,z3,z4,z144,z6])],[(0,[z811,z0,z1,z4,z5,z6]),(0,[z1,z812,z3,z4,z118,z6]),(0,[z0,z31,z464,z4,z5,z6]),(0,[z0,z7,z73,z1,z5,z6]),(0,[z0,z1,z3,z4,z84,z6])],[(0,[z0,z1,z3,z4,z813,z6]),(0,[z280,z1,z3,z4,z5,z201]),(0,[z0,z1,z170,z4,z5,z6]),(0,[z0,z1,z3,z4,z814,z6]),(0,[z0,z1,z3,z815,z4,z6]),(0,[z0,z604,z1,z4,z46,z6]),(0,[z0,z325,z3,z4,z5,z110]),(0,[z0,z1,z3,z4,z6,z816])],[(0,[z0,z1,z3,z4,z817,z6]),(0,[z13,z1,z2,z3,z139,z6]),(0,[z116,z0,z1,z3,z180,z6]),(0,[z423,z184,z0,z1,z5,z6]),(0,[z0,z1,z3,z220,z251,z6]),(0,[z0,z1,z3,z4,z6,z818])]],
   [[(0,[z819,z1,z3,z4,z5,z6]),(0,[z0,z820,z3,z4,z5,z6]),(0,[z146,z821,z0,z1,z5,z6]),(0,[z396,z0,z1,z3,z4,z234]),(0,[z0,z1,z822,z4,z5,z6])],[(0,[z423,z0,z1,z4,z5,z6]),(0,[z284,z184,z1,z3,z5,z120]),(0,[z0,z80,z65,z81,z4,z6]),(0,[z0,z31,z341,z4,z5,z6]),(0,[z195,z0,z1,z586,z4,z6])],[(0,[z0,z1,z3,z4,z5,z823]),(0,[z98,z1,z3,z5,z99,z6]),(0,[z546,z0,z1,z3,z6,z384]),(0,[z599,z1,z3,z4,z5,z201]),(0,[z0,z183,z81,z4,z5,z6]),(0,[z731,z0,z1,z4,z5,z6])],[(0,[z824,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z825,z6]),(0,[z87,z0,z1,z671,z3,z6]),(0,[z1,z526,z3,z4,z5,z120]),(0,[z280,z1,z3,z4,z5,z719]),(0,[z1,z3,z4,z5,z6,z826]),(0,[z0,z1,z3,z4,z6,z827]),(0,[z0,z1,z3,z828,z5,z6]),(0,[z0,z1,z179,z5,z211,z6])]],
   [[(0,[z109,z3,z4,z5,z6,z286]),(0,[z0,z1,z829,z3,z4,z6]),(0,[z98,z1,z790,z3,z5,z6]),(0,[z0,z1,z3,z4,z830,z6]),(0,[z0,z1,z3,z831,z5,z6]),(0,[z0,z1,z203,z5,z211,z6]),(0,[z0,z1,z3,z4,z832,z6]),(0,[z51,z0,z1,z3,z180,z6]),(0,[z0,z1,z3,z157,z5,z158])],[(0,[z0,z1,z3,z4,z833,z6]),(0,[z0,z183,z3,z175,z5,z6]),(0,[z306,z39,z0,z1,z4,z6])],[(0,[z0,z1,z3,z4,z834,z6]),(0,[z835,z0,z1,z3,z4,z6]),(0,[z284,z1,z3,z4,z5,z719]),(0,[z0,z1,z4,z5,z6,z836]),(0,[z837,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z6,z710]),(0,[z0,z1,z3,z4,z167,z710])],[(0,[z0,z1,z838,z4,z5,z6]),(0,[z25,z237,z3,z4,z5,z419]),(0,[z0,z839,z3,z4,z5,z6]),(0,[z184,z0,z1,z3,z6,z466]),(0,[z0,z692,z1,z3,z49,z6]),(0,[z840,z0,z1,z3,z4,z6]),(1,[z0,z1,z4,z5,z728])]],
   [[(0,[z27,z1,z3,z4,z5,z120]),(0,[z0,z1,z3,z4,z841,z6]),(0,[z1,z3,z4,z5,z719,z120]),(0,[z0,z1,z842,z3,z4,z6]),(0,[z0,z1,z3,z843,z5,z6]),(0,[z0,z40,z747,z3,z4,z6]),(0,[z844,z0,z3,z4,z5,z6]),(0,[z39,z731,z0,z1,z4,z6])],[(0,[z845,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z846,z6]),(0,[z847,z0,z1,z3,z4,z6]),(0,[z75,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z848,z6])],[(0,[z0,z1,z3,z4,z849,z6]),(0,[z0,z850,z1,z4,z5,z6]),(0,[z0,z1,z3,z851,z5,z6]),(0,[z0,z1,z4,z5,z6,z852]),(0,[z184,z546,z0,z1,z3,z6]),(0,[z0,z481,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z853,z6]),(0,[z0,z854,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z855]),(0,[z856,z1,z3,z4,z5,z6]),(0,[z145,z146,z0,z1,z330,z6]),(0,[z857,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z858,z4,z6])],[(0,[z859,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z860,z6]),(0,[z861,z1,z3,z4,z5,z6]),(0,[z0,z862,z1,z3,z5,z6]),(1,[z0,z747,z3,z4,z6]),(0,[z0,z325,z3,z4,z5,z761]),(0,[z0,z863,z1,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z864]),(0,[z17,z0,z1,z4,z84,z142])]],
   [[(0,[z0,z757,z80,z4,z5,z6]),(0,[z0,z1,z65,z3,z4,z6]),(0,[z865,z0,z1,z3,z4,z6]),(0,[z0,z3,z4,z5,z761,z244])],[(0,[z0,z1,z3,z4,z5,z412]),(0,[z0,z866,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z5,z524]),(0,[z45,z432,z1,z3,z4,z6]),(0,[z0,z867,z3,z4,z5,z6]),(0,[z0,z3,z5,z6,z384,z103]),(0,[z0,z1,z3,z4,z868,z6]),(0,[z0,z1,z3,z5,z6,z869])],[(0,[z0,z3,z4,z5,z110,z419]),(0,[z11,z460,z1,z4,z5,z6]),(0,[z0,z757,z81,z4,z5,z6]),(0,[z0,z870,z1,z4,z5,z6]),(0,[z0,z276,z3,z4,z144,z6])],[(0,[z0,z1,z3,z871,z5,z6]),(0,[z0,z31,z757,z4,z5,z6]),(0,[z0,z1,z872,z4,z5,z6]),(0,[z0,z1,z265,z4,z46,z6])]],
   [[],[(0,[z0,z1,z3,z4,z873,z6]),(0,[z0,z1,z3,z4,z874,z6]),(0,[z0,z1,z875,z4,z5,z6])],[(0,[z876,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z877,z6]),(0,[z131,z546,z0,z3,z4,z6]),(0,[z878,z1,z3,z4,z5,z6]),(0,[z0,z267,z232,z1,z4,z6]),(0,[z821,z0,z1,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z879]),(0,[z0,z1,z880,z3,z4,z6]),(0,[z0,z1,z3,z4,z881,z6]),(0,[z0,z1,z3,z4,z882,z6]),(0,[z0,z883,z1,z4,z5,z6])]],
   [[(0,[z884,z0,z1,z3,z5,z6]),(0,[z0,z885,z3,z4,z5,z6]),(0,[z886,z0,z1,z3,z5,z6]),(0,[z116,z233,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z516,z6]),(0,[z0,z1,z3,z542,z49,z6])],[(0,[z51,z0,z1,z104,z3,z6]),(0,[z0,z1,z3,z4,z205,z6]),(0,[z0,z1,z3,z887,z5,z6]),(0,[z0,z1,z3,z4,z888,z6]),(0,[z58,z0,z1,z3,z4,z710])],[(0,[z17,z0,z1,z4,z5,z241]),(0,[z0,z1,z3,z4,z889,z6]),(0,[z145,z0,z1,z305,z5,z6]),(0,[z0,z232,z1,z3,z4,z6]),(0,[z0,z1,z3,z890,z5,z6]),(0,[z0,z1,z3,z4,z891,z6]),(0,[z114,z0,z1,z3,z162,z138]),(0,[z58,z0,z1,z3,z4,z234])],[(0,[z0,z1,z892,z3,z5,z6]),(0,[z280,z1,z3,z4,z5,z672]),(0,[z0,z1,z210,z4,z46,z6]),(0,[z45,z1,z812,z3,z4,z6]),(0,[z0,z893,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z894,z6]),(0,[z195,z271,z0,z1,z4,z6])]],
   [[(0,[z0,z895,z1,z3,z5,z6]),(0,[z67,z0,z747,z3,z4,z6]),(0,[z51,z87,z0,z1,z3,z6])],[(0,[z0,z1,z3,z4,z167,z694]),(0,[z0,z1,z3,z896,z5,z6]),(0,[z0,z1,z3,z88,z180,z6]),(0,[z0,z40,z156,z3,z4,z6]),(0,[z0,z1,z77,z161,z4,z6])],[(0,[z0,z897,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z898,z6]),(0,[z899,z0,z1,z3,z4,z6]),(0,[z0,z1,z900,z4,z5,z6]),(0,[z1,z901,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z902,z6]),(0,[z0,z1,z3,z903,z4,z6]),(0,[z0,z1,z904,z4,z5,z6]),(0,[z0,z810,z3,z175,z5,z6]),(0,[z0,z1,z3,z356,z180,z6]),(0,[z0,z1,z3,z905,z5,z6]),(0,[z906,z186,z1,z3,z4,z6]),(0,[z0,z1,z4,z5,z728,z142])]],
   [[(0,[z0,z1,z907,z4,z5,z6]),(0,[z131,z0,z4,z5,z6,z178])],[(0,[z0,z1,z908,z4,z5,z6]),(0,[z0,z909,z1,z3,z5,z6]),(0,[z0,z1,z76,z4,z6,z234]),(1,[z0,z3,z4,z5,z761]),(0,[z0,z910,z1,z3,z4,z6]),(0,[z731,z0,z1,z4,z46,z6]),(0,[z0,z1,z3,z5,z158,z751])],[(0,[z1,z3,z756,z4,z5,z6]),(0,[z0,z1,z3,z5,z6,z911]),(0,[z423,z0,z1,z5,z6,z384]),(0,[z0,z267,z1,z4,z5,z6]),(0,[z132,z150,z3,z4,z5,z244])],[(0,[z0,z1,z3,z4,z912,z6]),(0,[z0,z1,z3,z4,z913,z6]),(0,[z0,z914,z3,z4,z5,z6]),(0,[z0,z915,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z916,z6]),(0,[z195,z0,z1,z275,z4,z6]),(0,[z0,z169,z3,z175,z443,z6]),(0,[z0,z1,z3,z4,z917,z6]),(0,[z0,z1,z918,z4,z5,z6]),(0,[z0,z1,z3,z919,z4,z6]),(0,[z0,z1,z3,z4,z920,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z921]),(0,[z0,z1,z3,z4,z5,z922]),(0,[z284,z1,z3,z5,z384,z120]),(0,[z0,z31,z1,z220,z5,z6]),(0,[z51,z0,z1,z3,z164,z6]),(0,[z784,z0,z1,z3,z88,z6])],[(0,[z116,z1,z812,z3,z4,z6]),(0,[z131,z186,z3,z4,z5,z6]),(0,[z195,z0,z1,z65,z4,z6]),(0,[z0,z1,z170,z4,z443,z6]),(0,[z0,z1,z105,z3,z4,z6]),(1,[z0,z1,z3,z4,z710])],[(0,[z150,z1,z3,z4,z5,z6]),(0,[z131,z0,z3,z4,z5,z419]),(0,[z25,z237,z3,z4,z5,z412]),(0,[z0,z1,z3,z4,z923,z6]),(0,[z1,z2,z790,z3,z5,z6]),(0,[z0,z267,z169,z175,z5,z6]),(0,[z0,z1,z3,z180,z144,z6]),(0,[z821,z0,z1,z5,z211,z6])],[(0,[z58,z0,z1,z3,z4,z219]),(0,[z680,z1,z3,z4,z5,z120]),(0,[z0,z1,z3,z4,z924,z6]),(0,[z0,z1,z3,z356,z4,z6]),(0,[z821,z0,z1,z3,z5,z6])]],
   [[(0,[z11,z1,z4,z5,z12,z6]),(0,[z0,z1,z3,z4,z6,z925]),(0,[z0,z1,z3,z4,z926,z6])],[(0,[z802,z237,z3,z4,z5,z6]),(0,[z0,z1,z3,z927,z5,z6]),(0,[z0,z1,z3,z4,z928,z6]),(1,[z0,z810,z3,z5,z6]),(0,[z51,z0,z1,z3,z356,z6]),(0,[z929,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z107,z167])],[(0,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z930,z5,z6]),(0,[z0,z1,z3,z4,z931,z6]),(0,[z0,z1,z3,z4,z932,z6]),(0,[z19,z1,z91,z4,z5,z6]),(0,[z0,z1,z3,z933,z5,z6]),(0,[z98,z94,z1,z3,z5,z6]),(0,[z131,z0,z3,z4,z5,z244]),(0,[z0,z481,z202,z1,z3,z6]),(0,[z0,z640,z3,z175,z5,z6]),(0,[z0,z934,z3,z4,z5,z6]),(0,[z51,z784,z0,z1,z3,z6])],[(0,[z257,z0,z263,z3,z5,z6]),(0,[z0,z1,z3,z4,z935,z6])]],
   [[(0,[z936,z0,z1,z3,z4,z6]),(0,[z13,z1,z3,z5,z6,z256]),(0,[z0,z8,z493,z3,z4,z6]),(0,[z131,z184,z0,z3,z5,z6]),(0,[z0,z810,z169,z3,z5,z6]),(0,[z0,z1,z3,z180,z5,z6]),(0,[z1,z3,z4,z5,z6,z937]),(0,[z0,z1,z3,z180,z107,z6]),(0,[z0,z1,z938,z3,z5,z6])],[(0,[z1,z237,z3,z4,z5,z419]),(0,[z182,z0,z1,z3,z4,z6]),(0,[z0,z1,z4,z5,z6,z178]),(0,[z19,z78,z1,z91,z4,z6]),(0,[z0,z747,z3,z4,z144,z6]),(0,[z0,z1,z3,z4,z939,z6]),(0,[z0,z1,z4,z5,z255,z728]),(0,[z0,z1,z940,z4,z5,z6])],[(0,[z0,z1,z3,z4,z941,z6]),(0,[z0,z1,z942,z4,z5,z6]),(0,[z0,z1,z3,z943,z5,z6]),(0,[z0,z1,z3,z175,z443,z6]),(0,[z0,z1,z3,z4,z6,z944]),(1,[z731,z0,z1,z4,z6]),(0,[z51,z580,z0,z1,z3,z6]),(0,[z0,z1,z3,z4,z59,z6]),(0,[z945,z0,z1,z3,z4,z6])],[(0,[z0,z1,z3,z4,z946,z6]),(0,[z0,z1,z3,z4,z947,z6]),(0,[z0,z948,z1,z3,z4,z6]),(0,[z0,z263,z1,z170,z5,z6]),(0,[z0,z1,z3,z4,z949,z6]),(0,[z0,z1,z3,z155,z49,z6])]],
   [[(0,[z622,z1,z3,z4,z5,z120]),(0,[z78,z0,z1,z3,z4,z6]),(0,[z0,z1,z950,z4,z5,z6]),(0,[z0,z31,z1,z4,z251,z6]),(0,[z0,z263,z1,z3,z205,z6]),(0,[z0,z1,z482,z5,z211,z6])],[(0,[z1,z812,z3,z4,z5,z6]),(0,[z116,z1,z240,z3,z4,z6]),(0,[z284,z3,z4,z5,z103,z120]),(0,[z146,z0,z1,z554,z5,z6])],[(0,[z0,z1,z951,z4,z5,z6]),(0,[z67,z0,z206,z3,z4,z6]),(0,[z132,z0,z3,z4,z5,z761]),(0,[z0,z1,z3,z4,z5,z761]),(0,[z0,z325,z3,z4,z311,z110])],[(0,[z0,z1,z4,z5,z255,z679]),(0,[z952,z0,z3,z4,z5,z6]),(0,[z0,z202,z1,z3,z4,z6]),(0,[z0,z1,z3,z5,z6,z953]),(0,[z0,z1,z954,z3,z4,z6]),(0,[z0,z1,z955,z4,z5,z6])]],
   [[(0,[z0,z1,z956,z4,z5,z6]),(0,[z423,z0,z4,z5,z6,z103]),(0,[z423,z0,z1,z4,z6,z466]),(0,[z0,z1,z3,z957,z5,z6]),(0,[z0,z757,z3,z4,z5,z6]),(0,[z0,z1,z958,z3,z4,z6]),(0,[z0,z1,z627,z4,z46,z6])],[(0,[z0,z1,z959,z4,z5,z6]),(0,[z0,z960,z1,z4,z5,z6]),(0,[z961,z0,z1,z3,z4,z6])],[(0,[z0,z1,z962,z4,z5,z6]),(0,[z45,z0,z1,z3,z180,z6]),(0,[z0,z1,z3,z963,z5,z6]),(0,[z0,z1,z3,z4,z107,z264]),(0,[z821,z0,z1,z482,z5,z6]),(0,[z964,z0,z1,z3,z4,z6])],[(0,[z0,z481,z80,z81,z5,z6]),(0,[z0,z1,z3,z4,z965,z6])]],
   [[(0,[z0,z1,z966,z4,z5,z6]),(0,[z0,z1,z3,z967,z4,z6]),(0,[z546,z0,z1,z3,z4,z6]),(0,[z284,z1,z3,z4,z466,z120]),(0,[z0,z1,z3,z4,z968,z6]),(0,[z0,z1,z77,z4,z46,z6]),(0,[z195,z39,z0,z1,z4,z6]),(0,[z195,z731,z0,z1,z4,z6]),(0,[z0,z1,z3,z88,z49,z6])],[(0,[z0,z969,z1,z3,z4,z6]),(0,[z0,z1,z81,z4,z516,z6]),(0,[z0,z276,z81,z4,z5,z6]),(0,[z0,z1,z3,z4,z970,z6]),(0,[z0,z971,z1,z3,z4,z6])],[(0,[z0,z1,z3,z4,z972,z6]),(0,[z0,z1,z973,z4,z5,z6]),(0,[z0,z1,z3,z4,z97,z6]),(0,[z0,z1,z3,z356,z49,z6]),(0,[z974,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z975,z5,z6])],[(0,[z0,z1,z976,z3,z4,z6]),(0,[z0,z1,z812,z3,z4,z6]),(0,[z0,z1,z3,z4,z977,z6]),(0,[z0,z1,z76,z88,z4,z6]),(0,[z145,z821,z0,z1,z5,z6])]],
   [[(0,[z0,z1,z790,z3,z5,z6])],[(0,[z0,z1,z3,z4,z5,z978]),(0,[z0,z1,z979,z4,z5,z6]),(0,[z0,z980,z3,z4,z5,z6]),(0,[z0,z1,z3,z175,z205,z6]),(0,[z981,z1,z3,z4,z5,z6])],[(0,[z0,z1,z756,z4,z5,z6]),(0,[z0,z1,z982,z4,z5,z6]),(0,[z983,z0,z1,z4,z5,z6]),(0,[z0,z984,z1,z3,z4,z6]),(0,[z0,z80,z81,z220,z5,z6]),(0,[z0,z1,z3,z4,z6,z985]),(0,[z0,z810,z3,z4,z5,z6])],[(0,[z25,z237,z3,z4,z5,z6]),(0,[z186,z1,z3,z4,z5,z6]),(0,[z986,z0,z3,z4,z5,z6]),(0,[z39,z0,z1,z321,z4,z6]),(0,[z195,z0,z1,z76,z4,z6]),(0,[z0,z73,z1,z76,z5,z6]),(0,[z67,z0,z605,z3,z4,z6]),(0,[z987,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z988,z6])]],
   [[(0,[z0,z989,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z990,z6]),(0,[z0,z1,z991,z4,z5,z6]),(0,[z546,z0,z3,z4,z6,z103]),(0,[z0,z1,z76,z4,z5,z6]),(0,[z0,z1,z76,z4,z107,z6]),(0,[z992,z1,z3,z4,z5,z6]),(0,[z784,z0,z1,z3,z4,z6])],[(0,[z0,z1,z3,z4,z993,z6]),(0,[z0,z1,z3,z994,z5,z6]),(0,[z0,z1,z3,z4,z6,z995]),(0,[z996,z1,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z5,z751])],[(0,[z0,z1,z3,z4,z5,z997]),(0,[z11,z1,z756,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z998]),(0,[z0,z1,z3,z4,z5,z719]),(0,[z999,z1,z3,z4,z5,z6]),(0,[z0,z1,z76,z180,z5,z6])],[(0,[z1000,z0,z1,z3,z4,z6]),(0,[z0,z263,z34,z3,z5,z6]),(0,[z1001,z1,z3,z4,z5,z6]),(0,[z0,z1,z1002,z3,z4,z6]),(0,[z0,z1,z1003,z3,z4,z6])]],
   [[(0,[z0,z1,z1004,z3,z4,z6]),(0,[z1,z790,z3,z5,z99,z6]),(0,[z184,z0,z1,z5,z6,z178]),(0,[z0,z1,z3,z4,z1005,z6]),(0,[z0,z8,z3,z4,z144,z6]),(0,[z0,z1,z3,z4,z5,z1006]),(0,[z0,z1,z18,z4,z5,z255]),(0,[z0,z1,z3,z351,z49,z6])],[(0,[z0,z1007,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z1008,z6]),(0,[z0,z1,z3,z1009,z5,z6]),(0,[z0,z267,z1,z4,z443,z6]),(0,[z132,z186,z3,z4,z5,z244]),(1,[z821,z0,z1,z5,z6]),(0,[z0,z1010,z3,z4,z5,z6])],[(0,[z0,z1,z3,z1011,z5,z6]),(0,[z0,z4,z5,z6,z178,z103]),(0,[z0,z8,z3,z180,z144,z6])],[(0,[z25,z43,z237,z3,z4,z6]),(0,[z19,z1,z756,z4,z5,z6]),(0,[z0,z1,z3,z5,z6,z384]),(0,[z0,z1,z3,z6,z466,z384]),(0,[z0,z1,z1012,z3,z4,z6]),(0,[z0,z1,z3,z4,z1013,z6]),(0,[z1014,z0,z1,z3,z4,z6]),(0,[z0,z1,z1015,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z1016]),(0,[z116,z42,z1,z3,z4,z6]),(0,[z1017,z0,z1,z3,z4,z6]),(0,[z39,z0,z1,z480,z4,z6]),(0,[z0,z1,z3,z330,z4,z6]),(0,[z17,z0,z1,z4,z5,z728])],[(0,[z0,z1,z3,z5,z6,z1018]),(0,[z1,z355,z812,z3,z4,z6]),(0,[z1019,z0,z1,z3,z4,z6]),(0,[z0,z232,z169,z3,z175,z6]),(0,[z0,z1,z4,z5,z6,z1020]),(0,[z0,z1,z3,z4,z1021,z6]),(0,[z731,z0,z1,z77,z4,z6]),(0,[z0,z1,z3,z5,z6,z751])],[(0,[z1022,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z1023,z6]),(0,[z0,z80,z81,z4,z251,z6]),(0,[z0,z31,z1,z4,z516,z6]),(0,[z0,z1,z1024,z4,z5,z6]),(0,[z0,z1,z3,z4,z222,z6])],[(0,[z0,z1,z3,z4,z5,z1025]),(0,[z0,z1,z1026,z4,z5,z6]),(0,[z284,z1,z4,z5,z178,z120]),(0,[z0,z232,z1,z170,z4,z6]),(0,[z257,z0,z810,z3,z5,z6]),(0,[z0,z1,z3,z4,z1027,z6]),(0,[z415,z0,z1,z3,z4,z234])]],
   [[(0,[z0,z1028,z1,z3,z4,z6]),(0,[z284,z423,z1,z4,z5,z120]),(0,[z131,z0,z3,z4,z6,z466]),(0,[z0,z1,z3,z4,z1029,z6]),(0,[z0,z1,z1030,z4,z5,z6]),(0,[z0,z1,z1031,z4,z5,z6]),(0,[z0,z810,z1,z3,z5,z6]),(0,[z186,z1,z3,z4,z5,z244]),(0,[z387,z39,z0,z1,z4,z6])],[(0,[z0,z1,z3,z4,z5,z1032]),(0,[z13,z1,z2,z3,z5,z6]),(0,[z116,z0,z1,z76,z4,z6]),(0,[z0,z1,z3,z1033,z5,z6]),(1,[z0,z757,z4,z5,z6]),(0,[z0,z1,z3,z4,z443,z6]),(0,[z0,z1,z3,z4,z1034,z6])],[(0,[z0,z1,z1035,z3,z4,z6]),(0,[z0,z1,z3,z4,z1036,z6]),(0,[z0,z1,z3,z635,z49,z6]),(0,[z45,z1,z269,z3,z4,z6]),(0,[z0,z1,z65,z4,z46,z6]),(0,[z30,z0,z757,z4,z5,z6]),(0,[z0,z73,z8,z3,z144,z6]),(0,[z0,z3,z4,z5,z110,z761]),(0,[z0,z1037,z3,z4,z5,z6])],[(0,[z0,z1,z3,z1038,z5,z6]),(0,[z145,z146,z0,z1,z516,z6]),(0,[z0,z1,z3,z1039,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z1040,z6]),(1,[z1,z812,z3,z4,z6]),(0,[z0,z1,z81,z220,z5,z6]),(0,[z1041,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z180,z6,z234]),(0,[z0,z747,z1,z3,z4,z6]),(0,[z145,z146,z0,z1,z205,z6]),(1,[z784,z0,z1,z3,z6]),(0,[z0,z1,z3,z4,z710,z234])],[(1,[z1,z790,z3,z5,z6]),(0,[z546,z0,z1,z4,z6,z178]),(0,[z0,z1,z3,z4,z1042,z6]),(0,[z0,z1,z3,z157,z5,z751])],[(0,[z1043,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z6,z1044]),(0,[z0,z1,z65,z76,z4,z6]),(0,[z51,z0,z1,z76,z4,z6]),(0,[z0,z1,z648,z4,z46,z6]),(1,[z0,z1,z3,z5,z751])],[(0,[z25,z186,z3,z4,z5,z6]),(1,[z1,z756,z4,z5,z6]),(0,[z1,z1045,z3,z4,z5,z6]),(0,[z1046,z0,z1,z3,z4,z5]),(0,[z1047,z1,z3,z4,z5,z6]),(0,[z784,z0,z1,z3,z49,z6])]],
   [[(0,[z0,z1,z3,z4,z1048,z6]),(0,[z131,z237,z3,z4,z5,z6]),(0,[z109,z3,z4,z5,z110,z120]),(0,[z116,z326,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z1049,z6]),(0,[z906,z0,z1,z3,z4,z6])],[(0,[z0,z1,z1050,z3,z4,z6]),(0,[z0,z1051,z3,z4,z5,z6]),(0,[z131,z0,z3,z4,z5,z110]),(0,[z1052,z1,z3,z4,z5,z6]),(0,[z837,z186,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z751])],[(0,[z0,z1,z3,z1053,z5,z6])],[(0,[z0,z802,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z103]),(0,[z0,z1,z3,z4,z1054,z6]),(1,[z1,z3,z4,z5,z719]),(0,[z0,z3,z4,z6,z466,z103]),(0,[z0,z8,z3,z351,z4,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z1055]),(0,[z109,z186,z3,z4,z5,z6]),(0,[z1056,z0,z1,z3,z4,z6]),(0,[z0,z459,z1,z5,z211,z6]),(0,[z0,z169,z170,z175,z5,z6])],[(0,[z0,z1,z3,z4,z1057,z6]),(0,[z0,z1,z3,z4,z6,z466]),(0,[z1058,z1,z3,z4,z5,z6]),(0,[z404,z0,z169,z3,z175,z6]),(0,[z0,z8,z627,z3,z4,z6])],[(0,[z131,z0,z3,z4,z5,z6]),(0,[z0,z503,z3,z4,z5,z110]),(0,[z243,z0,z80,z81,z4,z6]),(0,[z0,z8,z76,z4,z144,z6]),(0,[z0,z1,z3,z4,z311,z6]),(0,[z0,z1,z4,z5,z6,z728])],[(0,[z25,z802,z3,z4,z5,z6]),(0,[z0,z1,z3,z1059,z5,z6]),(0,[z0,z1,z3,z1060,z5,z6]),(0,[z0,z1,z1061,z3,z4,z6]),(0,[z67,z0,z3,z4,z6,z550])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 4 128 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 556) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 556).take 477) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1033)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [556, 477] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 97).take 31).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [97, 31] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 4) (nb2 := 128) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_85739

theorem PEqualNP.Outside.L_meta_85739 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 3941132288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85739.solve