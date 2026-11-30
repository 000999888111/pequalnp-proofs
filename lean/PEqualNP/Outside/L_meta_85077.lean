import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85077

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
  Nat.testBit (3941132936 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0083a1ad61ad7868#64 ++ 0x00041d0d6b0d6bc3#64 ++ 0xe787e3ffe3fff8fd#64 ++ 0xff3c3f1fff1fffc7#64 : BitVec 256),
   (0xaa384c62ac62aba4#64 ++ 0x0551c2631563155d#64 ++ 0xfa787c63fc63fffe#64 ++ 0xffd3c3e31fe31fff#64 : BitVec 256),
   (0x545d9783178315c2#64 ++ 0x2aa2ecbc18bc18ae#64 ++ 0xfc7f9f831f831ff7#64 ++ 0x7fe3fcfc18fc18ff#64 : BitVec 256),
   (0x7f001af41af41e01#64 ++ 0x03f800d7a0d7a0f0#64 ++ 0x7f801ffc1ffc1f07#64 ++ 0xabfc00ffe0ffe0f8#64 : BitVec 256),
   (0x9feee0001f5bc000#64 ++ 0x9cff770000fade00#64 ++ 0xbfffe0001fffe007#64 ++ 0xcdffff0000ffff00#64 : BitVec 256),
   (0x1ff77f5bc0000000#64 ++ 0x70ffbbfade000000#64 ++ 0xdfffffffe0000018#64 ++ 0x0effffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z1 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xdfffffffe0000018 0x0effffffff000000

def z2 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z3 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z4 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z5 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z6 : W := mkw 0xdffff7af7ffffdea 0xbeffffbd7bffffef 0xffffffffffffffff 0xffffffffffffffff

def z7 : W := mkw 0xff205af4baf4be25 0x07f902d7a5d7a5f1 0x7f807ffcfffcff0f 0xabfc03ffe7ffe7f8

def z8 : W := mkw 0x000101ad60a43868 0x0000080d6b0521c3 0x400003ffe00018f8 0x3200001fff0000c7

def z9 : W := mkw 0xffeefaf41fffde01 0x9fff77d7a0fffef0 0xfffffffc1fffff07 0xefffffffe0fffff8

def z10 : W := mkw 0x7f001ad41ad41601 0x03f800d6a0d6a0b0 0x1d801f9c1f9c0703 0x00ec00fce0fce038

def z11 : W := mkw 0x7f181ef61ef61f81 0x03f8c0f7b0f7b0fc 0xfff81fff1fff1ff7 0xffffc0fff8fff8ff

def z12 : W := mkw 0x5f0012941ad41401 0x02f80094a0d6a0a0 0x3f80039c1ffc0007 0x89fc001ce0ffe000

def z13 : W := mkw 0x1f001a5000000000 0x00f800d280000000 0x5f801ffc00000000 0x0afc00ffe0000000

def z14 : W := mkw 0x7ff77fffdaf41e01 0x73ffbbfffed7a0f0 0xfffffffffffc1f1f 0xafffffffffffe0f8

def z15 : W := mkw 0x2b00087408740a01 0x01580043a043a050 0x0380007c007c0000 0x801c0003e003e000

def z16 : W := mkw 0x80384402a402a1a4 0x0401c2201520150d 0xf8787c03fc03fffe 0x7fc3c3e01fe01fff

def z17 : W := mkw 0x0bb26c5ac0000000 0x505d9362d6000000 0xdbf87c7fe0000018 0x0edfc3e3ff000000

def z18 : W := mkw 0x0083a18d418d5048 0x00041d0c6a0c6a82 0xa787e39c03ffe005 0xcd3c3f1ce01fff00

def z19 : W := mkw 0x1f745e5280000000 0x70fba2f294000000 0x18781c0000000000 0x00c3c0e000000000

def z20 : W := mkw 0x1ff7ffffe1ad7868 0x70ffbfffff0d6bc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z21 : W := mkw 0x15c6a00013194000 0x98ae35000098ca00 0xa787e00003ffe005 0xcd3c3f00001fff00

def z22 : W := mkw 0x145c840217030180 0x08a2e42010b8180c 0xfc7f9c031f831ff7 0x7fe3fce018fc18ff

def z23 : W := mkw 0x54c7b38d538d544a 0x2aa63d9c6a9c6aa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z24 : W := mkw 0x54dfb7af77af7dea 0x2aa6fdbd7bbd7bef 0xffffffffffffffff 0xffffffffffffffff

def z25 : W := mkw 0x9f6c40001e528000 0x9cfb620000f29400 0xba7860001c63e006 0xcdd3c30000e31f00

def z26 : W := mkw 0x555d9797179715c3 0x2aaaecbcb8bcb8ae 0xfdff9f9f1f9f1ff7 0x7feffcfcf8fcf8ff

def z27 : W := mkw 0x9f7c5e529e528000 0xfcfbe2f294f29400 0x18781c001c000002 0x00c3c0e000e00000

def z28 : W := mkw 0x5f001ad412941401 0x02f800d6a094a0a0 0x5f801ffc039c0001 0x0afc00ffe01ce000

def z29 : W := mkw 0x1454160200000000 0x20a2a0b010000000 0x18781c0000000000 0x00c3c0e000000000

def z30 : W := mkw 0x401117af60a43dea 0x220088bd7b0521ef 0x40001fffe0001ff8 0x320000ffff0000ff

def z31 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0x58781c63fc001ffa 0x32c3c0e31fe000ff

def z32 : W := mkw 0x54c7b3ad73ad7c6a 0x2aa63d9d6b9d6be3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z33 : W := mkw 0x8a2840000c428000 0x0451420000621400 0xba7860001c63e006 0xcdd3c30000e31f00

def z34 : W := mkw 0xbffeec62bf7beba4 0x9dfff76315fbdf5d 0xfffffc63ffffffff 0xffffffe31fffffff

def z35 : W := mkw 0x40088080178315c2 0x0a00440400bc18ae 0x200000001f831fe7 0x7100000000fc18ff

def z36 : W := mkw 0x9fffff5bdf5bc000 0xfcfffffadefade00 0xffffffffffffe01f 0xcfffffffffffff00

def z37 : W := mkw 0x15c7b3bd61ad7868 0x70ae3d9deb0d6bc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z38 : W := mkw 0xaabb6d6bec62aba4 0x0555db6b5f63155d 0xfffffffffc63fffe 0xffffffffffe31fff

def z39 : W := mkw 0x545d170316020582 0x2aa2e8b818b0102c 0xdc7f9f831c000712 0x0ee3fcfc18e00038

def z40 : W := mkw 0x000000a400a41800 0x00000005200520c0 0x2000000003fc1805 0xa1000000001fe0c0

def z41 : W := mkw 0x0082a0a421ad7868 0x00041505210d6bc3 0xa787e00003fff8e5 0xfd3c3f00001fffc7

def z42 : W := mkw 0x2b00087408740a01 0x01580043a043a050 0x7b801c7c1c7c1f06 0xabdc00e3e0e3e0f8

def z43 : W := mkw 0xbff77f7be860aa24 0x75ffbbfbdf430551 0xdfffffffe060e018 0x8effffffff030700

def z44 : W := mkw 0x60001af400a41e01 0x030000d7a00520f0 0x40001ffc00001f00 0x220000ffe00000f8

def z45 : W := mkw 0x80eee000050bc000 0x9c07770000285e00 0x807fe0000003e000 0x4403ff0000001f00

def z46 : W := mkw 0x2a00086008600a00 0x0150004300430050 0x7a001c601c601f06 0xabd000e300e300f8

def z47 : W := mkw 0xff385ef6bef6bfa5 0x07f9c2f7b5f7b5fd 0xfff87fffffffffff 0xffffc3ffffffffff

def z48 : W := mkw 0x8aaae0000d4bc000 0x04555700006a5e00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z49 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0xa007e003e3fff8fd 0xf5003f001f1fffc7

def z50 : W := mkw 0x1fe660001a500000 0x10ff330000d28000 0xbfffe0001ffc0007 0x8dffff0000ffe000

def z51 : W := mkw 0xfe385ee2bee2bfa4 0x07f1c2f715f715fd 0xfe787fe3ffe3ffff 0xfff3c3ff1fff1fff

def z52 : W := mkw 0x5400128012801400 0x02a00094009400a0 0x7c001f801f801f07 0x2be000fc00fc00f8

def z53 : W := mkw 0x5500129412941401 0x02a80094a094a0a0 0x0580039c039c0001 0x002c001ce01ce000

def z54 : W := mkw 0x00000024202c6828 0x0000000121016341 0x00000000007ce000 0x800000000003e700

def z55 : W := mkw 0x0001818101811040 0x00000c0c080c0882 0xe4078383038318f5 0x7f203c1c181c18c7

def z56 : W := mkw 0x0000002020202820 0x0000000101010141 0x02006060e060e008 0x8010030307030700

def z57 : W := mkw 0x80eee000050bc000 0x9c07770000285e00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z58 : W := mkw 0x0082a00001094000 0x0004150000084a00 0xa787e00003ffe005 0xcd3c3f00001fff00

def z59 : W := mkw 0x5445938113811442 0x2aa22c9c089c08a2 0xe4078383038318f5 0x7f203c1c181c18c7

def z60 : W := mkw 0x7f551ff71af41e01 0x23faa8ffb8d7a0f0 0xffff9fff1ffc1f17 0xaffffcfff8ffe0f8

def z61 : W := mkw 0x7f745ef69af41e01 0x73fba2f7b4d7a0f0 0x7ff81ffc1ffc1f07 0xabffc0ffe0ffe0f8

def z62 : W := mkw 0x0000002c60242828 0x0000000163012141 0x0000007ce0000008 0x00000003e7000000

def z63 : W := mkw 0x0ba26858c0000000 0x505d1342c6000000 0x0380607ce0000008 0x001c0303e7000000

def z64 : W := mkw 0x9feee858df5bc000 0xdcff7742c6fade00 0xbfffe07cffffe00f 0xcdffff03e7ffff00

def z65 : W := mkw 0x5ffff783178315c2 0x3affffbc18bc18ae 0xffffff831f831ff7 0x7ffffffc18fc18ff

def z66 : W := mkw 0x9fff7f5be402a1a4 0x74fffbfadf20150d 0xdfffffffe003e0f8 0x5effffffff001f07

def z67 : W := mkw 0x7f833bfd5af41e01 0x03fc19dfead7a0f0 0xff87fffffffc1f1f 0xaffc3fffffffe0f8

def z68 : W := mkw 0x9feefa501f5bc000 0x9cff77d280fade00 0xfffffffc1fffe007 0xcfffffffe0ffff00

def z69 : W := mkw 0x00100c4280000000 0x0000806214000000 0x40001c63e0000018 0x020000e31f000000

def z70 : W := mkw 0xab384c76ac76aba5 0x0559c263b563b55d 0xfbf87c7ffc7ffffe 0xffdfc3e3ffe3ffff

def z71 : W := mkw 0x00f77f5bc0000000 0x7007bbfade000000 0xc07fffffe0000018 0x0603ffffff000000

def z72 : W := mkw 0x0000000000000000 0x0000000000000000 0xa20060000063e004 0xcd10030000031f00

def z73 : W := mkw 0x7f089af41ff71fc3 0x0bf844d7a0ffb8fe 0x7f801ffc1fff1fe7 0xfbfc00ffe0fff8ff

def z74 : W := mkw 0x7f5d9ff71ff71fc3 0x2bfaecffb8ffb8fe 0xffff9fff1fff1ff7 0xfffffcfff8fff8ff

def z75 : W := mkw 0x00100402a00021a4 0x000080201500010d 0x00000003e00000f8 0x100000001f000007

def z76 : W := mkw 0x00dfa50b650b61ea 0x2806fd285b285b0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z77 : W := mkw 0x0083a10961096068 0x00041d084b084b03 0x8007e003e003e0f8 0x54003f001f001f07

def z78 : W := mkw 0x7f83bbfd7bfd7e69 0x03fc1ddfebdfebf3 0xff87ffffffffffff 0xfffc3fffffffffff

def z79 : W := mkw 0x54dfb783178b55c2 0x2aa6fdbc18bc5aae 0xffffff831ffffff7 0xfffffffc18ffffff

def z80 : W := mkw 0x9f6c40001e528000 0x9cfb620000f29400 0x187800001c000002 0x00c3c00000e00000

def z81 : W := mkw 0x8ba260000858c000 0x945d13000042c600 0x03806000007ce000 0x801c03000003e700

def z82 : W := mkw 0x60111fe3a0a03fe6 0x230088ff1d0501ff 0x40001fe3e0001ff8 0x320000ff1f0000ff

def z83 : W := mkw 0xaaa3e9ede9edfa6c 0x05551f4f6f4f6fd3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z84 : W := mkw 0x1455170300000000 0x20a2a8b818000000 0xdc7f9f8300000010 0x0ee3fcfc18000000

def z85 : W := mkw 0x5fffffdbd78315c2 0x7afffffedebc18ae 0xffffffffff831fff 0x7ffffffffffc18ff

def z86 : W := mkw 0x8ba3e1ad69fdf868 0x945d1f0d6b4fefc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z87 : W := mkw 0x000080a421ad7868 0x00000405210d6bc3 0x2000000003fff8e5 0xf1000000001fffc7

def z88 : W := mkw 0x7fdfbfff7fff7feb 0x2bfefdfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z89 : W := mkw 0xaa384c628c628b84 0x0551c2631463145c 0x7a781c601c601f06 0xabd3c0e300e300f8

def z90 : W := mkw 0x7f001a501a500601 0x03f800d280d28030 0x3f801c001ffc0707 0x89fc00e000ffe038

def z91 : W := mkw 0x60111fffc0a41e01 0x630088fffe0520f0 0x40001fffe0001f18 0x220000ffff0000f8

def z92 : W := mkw 0x0082a0a401ad5800 0x00041505200d6ac0 0xe787e3fc03fff805 0xef3c3f1fe01fffc0

def z93 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0x458783ffe39c18f9 0x322c3c1fff1ce0c7

def z94 : W := mkw 0x14cea000170b4000 0x08a6750000b85a00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z95 : W := mkw 0x0000002400240800 0x0000000120012040 0x0380007c007c0000 0x801c0003e003e000

def z96 : W := mkw 0x9fff7f5bde528000 0xfcfffbfadef29400 0xdffffffffc00001a 0x0effffffffe00000

def z97 : W := mkw 0x0093bfffe1ad7868 0x60049dffff0d6bc3 0xe787ffffe3fff8fd 0xff3c3fffff1fffc7

def z98 : W := mkw 0x40111783008015c2 0x220088bc180400ae 0x40001f8300001ff0 0x320000fc180000ff

def z99 : W := mkw 0x800880001f5bc000 0x8c00440000fade00 0x200000001fffe007 0xc100000000ffff00

def z100 : W := mkw 0x9ff77f5bc858c000 0xf4ffbbfade42c600 0xdfffffffe07ce018 0x8effffffff03e700

def z101 : W := mkw 0x145d8503170301c2 0x28a2ec2818b8180e 0xbc7f80031f8300f7 0x5de3fc0018fc1807

def z102 : W := mkw 0x80384402a402a1a4 0x0401c2201520150d 0x80786003e003e0f8 0x5403c3001f001f07

def z103 : W := mkw 0x20110defe0a43bec 0x0100886f7f0521df 0x40001fffe0001ff8 0x320000ffff0000ff

def z104 : W := mkw 0x0083a18101895040 0x00041d0c080c4a82 0xe787e38303fff8f5 0xff3c3f1c181fffc7

def z105 : W := mkw 0x1fe66858c0000000 0x50ff3342c6000000 0x9fffe07ce0000008 0x0cffff03e7000000

def z106 : W := mkw 0x15f7771bc0000000 0x70afbbb8de000000 0x85ffe39fe0000018 0x042fff1cff000000

def z107 : W := mkw 0x0000800001010000 0x0000040000080800 0xa407800003830005 0x4d203c00001c1800

def z108 : W := mkw 0x0082202c602c6828 0x0004110163016341 0x0380607ce07ce008 0x801c0303e703e700

def z109 : W := mkw 0x4010160200000582 0x220080b01000002c 0x00001c0000000700 0x000000e000000038

def z110 : W := mkw 0x00c7210940000000 0x700639084a000000 0x0007800000000000 0x00003c0000000000

def z111 : W := mkw 0x9fefe1095f5bc000 0x9cff7f084afade00 0xffffe3ffffffe01f 0xcfffff1fffffff00

def z112 : W := mkw 0x545d1783168215c2 0x2aa2e8bc18b410ae 0x58781f831c001ff2 0x32c3c0fc18e000ff

def z113 : W := mkw 0x54dfb78f578f55ca 0x2aa6fdbc7abc7aae 0xfdff9f9f1f9f1ff7 0x7feffcfcf8fcf8ff

def z114 : W := mkw 0x0083a18941811040 0x00041d0c4a0c0882 0xe787e3ffe38318fd 0x7f3c3f1fff1c18c7

def z115 : W := mkw 0x0000000000000000 0x0000000000000000 0x478003fc00000000 0x0a3c001fe0000000

def z116 : W := mkw 0xaa384c42ac42a3a4 0x0551c2621562151d 0x98787c03fc03e7fa 0x54c3c3e01fe01f3f

def z117 : W := mkw 0x1f833b5940000000 0x00fc19daca000000 0xdf87ffffe0000018 0x0efc3fffff000000

def z118 : W := mkw 0x80bbe50be50be1ec 0x0405df285f285f0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z119 : W := mkw 0x1ff7650bc0000000 0x70ffbb285e000000 0x9fffe003e0000018 0x0cffff001f000000

def z120 : W := mkw 0x0083210940000000 0x000419084a000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z121 : W := mkw 0x00f7650bc0000000 0x7007bb285e000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z122 : W := mkw 0x7f001a501a500601 0x03f800d280d28030 0x18001c001c000702 0x00c000e000e00038

def z123 : W := mkw 0x944c80001f5bc000 0x8ca2640000fade00 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z124 : W := mkw 0x40000080008015c2 0x02000004000400ae 0x0000000000001fe0 0x30000000000000ff

def z125 : W := mkw 0x0083a10961096068 0x00041d084b084b03 0xc787e3ffe003e0f8 0x5e3c3f1fff001f07

def z126 : W := mkw 0x00180422242229a0 0x0000c0211121114d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z127 : W := mkw 0x545d9703170305c2 0x2aa2ecb818b8182e 0x987f9c031c0307f2 0x54c3fce018e0183f

def z128 : W := mkw 0x2a00086028602a20 0x0150004301430151 0xfa007c63fc63fffe 0xffd003e31fe31fff

def z129 : W := mkw 0x545d97a337a33de2 0x2aa2ecbd19bd19ef 0xfe7fffe3ffe3ffff 0xfff3ffff1fff1fff

def z130 : W := mkw 0xa00800202c62aba4 0x050040010163155d 0x200000001c63ffe6 0xf100000000e31fff

def z131 : W := mkw 0x544c928017831400 0x0aa2649400bc18a0 0xfc7f9f801f831f07 0x6fe3fcfc00fc18f8

def z132 : W := mkw 0xbf7c4c62be72aba4 0x9dfbe26315f3955d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z133 : W := mkw 0x808ba1ad7ffff868 0x8c045d0d6bffffc3 0xe787e3fffffff8ff 0xff3c3f1fffffffc7

def z134 : W := mkw 0x0100001400140001 0x00080000a000a000 0x0180001c001c0000 0x000c0000e000e000

def z135 : W := mkw 0x00110503000001c2 0x200088281800000e 0x00000003000000f0 0x1000000018000007

def z136 : W := mkw 0x5445938113811442 0x2aa22c9c089c08a2 0x0407838003800001 0x00203c1c001c0000

def z137 : W := mkw 0x005d8503050301c2 0x2802ec281828180e 0xf87f9c031c031ff6 0x7fc3fce018e018ff

def z138 : W := mkw 0x80bbe5afe5aff9ec 0x0405df2d7f2d7fcf 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z139 : W := mkw 0x9ffefe529f5bc000 0xfcfff7f294fade00 0xbffffc001fffe007 0xcdffffe000ffff00

def z140 : W := mkw 0x545c160216020582 0x2aa2e0b010b0102c 0x18781c001c000702 0x00c3c0e000e00038

def z141 : W := mkw 0x5fff7f5bd6020582 0x7afffbfadeb0102c 0xdffffffffc00071a 0x0effffffffe00038

def z142 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0x82786063e063e0f8 0xd413c3031f031f07

def z143 : W := mkw 0x2b83a9fd69fd7a69 0x015c1d4feb4febd3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z144 : W := mkw 0x7f4c9af41ff71e01 0x0bfa64d7a0ffb8f0 0xffff9ffc1fff1f07 0xeffffcffe0fff8f8

def z145 : W := mkw 0xaa7dcd63ad63abe6 0x2d53ee6b1d6b1d5f 0xfa7ffc63fc63fffe 0xffd3ffe31fe31fff

def z146 : W := mkw 0x5f7ddfd3978315c2 0x7afbeefe9cbc18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z147 : W := mkw 0x0000002020202820 0x0000000101010141 0x40000063e00018f8 0x320000031f0000c7

def z148 : W := mkw 0xffffffffdfffde01 0xfffffffffefffef0 0xffffffffffffff1f 0xeffffffffffffff8

def z149 : W := mkw 0x14f7770bc0000000 0x70a7bbb85e000000 0xdc7fff83e0000018 0x0ee3fffc1f000000

def z150 : W := mkw 0x745d9ff717a71fc3 0x2ba2ecffb8bd38fe 0xfc7f9fff1f831ff7 0x7fe3fcfff8fc18ff

def z151 : W := mkw 0x545d97af77a73dea 0x2aa2ecbd7bbd39ef 0xfc7f9fffff831fff 0x7fe3fcfffffc18ff

def z152 : W := mkw 0xa00880a42deffbec 0x05004405216f7fdf 0x200000001fffffe7 0xf100000000ffffff

def z153 : W := mkw 0x545c160216020582 0x2aa2e0b010b0102c 0xf8781c031c031ff6 0x7fc3c0e018e018ff

def z154 : W := mkw 0x60001af41af41e01 0x030000d7a0d7a0f0 0x60001ffc1ffc1f07 0xa30000ffe0ffe0f8

def z155 : W := mkw 0xaa204860a860aa24 0x0551024305430551 0x02006060e060e008 0x8010030307030700

def z156 : W := mkw 0xe00880a41fffde01 0x8f00440520fffef0 0x200000001fffff07 0xe100000000fffff8

def z157 : W := mkw 0x0008000004020180 0x000040000020100c 0x200000001c031fe6 0x7100000000e018ff

def z158 : W := mkw 0x80ffe50bc50bc000 0xfc07ff285e285e00 0x807fe003e003e018 0x4403ff001f001f00

def z159 : W := mkw 0x7ff77f5bda500601 0x73ffbbfaded28030 0xdffffffffc00071a 0x0effffffffe00038

def z160 : W := mkw 0x5455178312801400 0x22a2a8bc189400a0 0xfc7f9f831f801f17 0x2fe3fcfc18fc00f8

def z161 : W := mkw 0xaa384c428c428384 0x0551c2621462141c 0xba787c001c63e706 0xcdd3c3e000e31f38

def z162 : W := mkw 0x00111f5bc0000000 0x600088fade000000 0x40001fffe0000018 0x020000ffff000000

def z163 : W := mkw 0x5500129412941401 0x02a80094a094a0a0 0x7d801f9c1f9c1f07 0x2bec00fce0fce0f8

def z164 : W := mkw 0x8a384402ac42a1a4 0x0451c2201562150d 0xba786003fc63e0fe 0xddd3c3001fe31f07

def z165 : W := mkw 0x1f001a5000000000 0x00f800d280000000 0x18001c0000000000 0x00c000e000000000

def z166 : W := mkw 0x00f7650bc0000000 0x7007bb285e000000 0x807fe003e0000018 0x0403ff001f000000

def z167 : W := mkw 0x00001a5000000000 0x000000d280000000 0x40001ffc00000000 0x020000ffe0000000

def z168 : W := mkw 0x1f0000001a500000 0x00f8000000d28000 0x3f8000001ffc0007 0x89fc000000ffe000

def z169 : W := mkw 0x1ff77f5bda500000 0x70ffbbfaded28000 0xfffffffffffc001f 0x8fffffffffffe000

def z170 : W := mkw 0x600880a41ff71fc3 0x0b00440520ffb8fe 0x200000001fff1fe7 0xf100000000fff8ff

def z171 : W := mkw 0x005d8503050301c2 0x2802ec281828180e 0x807f8003000300f0 0x5403fc0018001807

def z172 : W := mkw 0x5ffffffff7af7dea 0x7affffffffbd7bef 0xffffffffffffffff 0xffffffffffffffff

def z173 : W := mkw 0x2b0008f408f41a01 0x01580047a047a0d0 0x678003fc03fc1805 0xab3c001fe01fe0c0

def z174 : W := mkw 0x1fe6600000000000 0x10ff330000000000 0x9fffe00000000000 0x0cffff0000000000

def z175 : W := mkw 0x2a0008e408e41a00 0x01500047204720d0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z176 : W := mkw 0x008321ad40a41800 0x0004190d6a0520c0 0xe787e3ffe3fc181d 0xaf3c3f1fff1fe0c0

def z177 : W := mkw 0xbfeee8741f7fca01 0x9dff7743a0fbfe50 0xbfffe07c1fffe007 0xcdffff03e0ffff00

def z178 : W := mkw 0xaba26874087cca01 0x955d1343a043e650 0x0380607c007ce000 0x801c0303e003e700

def z179 : W := mkw 0xffff7ffffef6bfa5 0x77fffbfffff7b5fd 0xffffffffffffffff 0xffffffffffffffff

def z180 : W := mkw 0x8b20400008508000 0x9459020000428400 0x0000000000000000 0x0000000000000000

def z181 : W := mkw 0x800800000c428000 0x0400400000621400 0x200000001c63e006 0xc100000000e31f00

def z182 : W := mkw 0x80204000a000a024 0x0401020005000501 0x00006000e000e008 0x0000030007000700

def z183 : W := mkw 0xe00800a43ef6bfa5 0x0700400521f7b5fd 0x200000001fffffe7 0xf100000000ffffff

def z184 : W := mkw 0x7f5c1e521e520783 0x2bfae0f290f2903c 0x18781c001c000702 0x00c3c0e000e00038

def z185 : W := mkw 0x1f551f5300000000 0x20faa8fa98000000 0xdfff9fff00000010 0x0efffcfff8000000

def z186 : W := mkw 0x005d8583058311c2 0x2802ec2c182c188e 0xe47f8383038318f5 0x7f23fc1c181c18c7

def z187 : W := mkw 0x00a26008c0000000 0x5005130046000000 0x00006000e0000008 0x0000030007000000

def z188 : W := mkw 0x000000001a500000 0x0000000000d28000 0x200000001ffc0007 0x8100000000ffe000

def z189 : W := mkw 0x8beee0000d5bc000 0x9c5f7700006ade00 0x83ffe000007fe000 0xc41fff000003ff00

def z190 : W := mkw 0xaa2848600c628a00 0x0551424300631450 0xfa787c601c63ff06 0xefd3c3e300e31ff8

def z191 : W := mkw 0x1f82a0001b594000 0x00fc150000daca00 0xbf87e0001fffe007 0xcdfc3f0000ffff00

def z192 : W := mkw 0x2a00084008400200 0x0150004200420010 0x18001c001c000702 0x00c000e000e00038

def z193 : W := mkw 0x144c800017030000 0x08a2640000b81800 0xbc7f80001f830007 0x4de3fc0000fc1800

def z194 : W := mkw 0xdffff7831fdbd5c2 0xbeffffbc18fedeae 0xffffff831ffffff7 0xfffffffc18ffffff

def z195 : W := mkw 0xa00800202c62aba4 0x050040010163155d 0xe2006063fc63fffe 0xff1003031fe31fff

def z196 : W := mkw 0x6a0008e41af41e01 0x0350004720d7a0f0 0x7a001c601ffc1f07 0xabd000e300ffe0f8

def z197 : W := mkw 0x9e6cc0001f438000 0x0cf3660000fa1c00 0xbe7fe0001fe3e007 0xcdf3ff0000ff1f00

def z198 : W := mkw 0x145d170304020180 0x20a2e8b81820100c 0xfc7f9f831c031ff6 0x7fe3fcfc18e018ff

def z199 : W := mkw 0x3f0008741a740a01 0x01f80043a0d3a050 0x3f80007c1ffc0007 0x89fc0003e0ffe000

def z200 : W := mkw 0x4000129400841401 0x02000094a00420a0 0x0000039c00000000 0x0000001ce0000000

def z201 : W := mkw 0xd47dd783b783b5e6 0x2ea3eebc1dbc1daf 0xfc7fff83ff83ffff 0x7fe3fffc1ffc1fff

def z202 : W := mkw 0x0082a00001094000 0x0004150000084a00 0x8007e0000003e000 0x44003f0000001f00

def z203 : W := mkw 0x0ab36d4bc0000000 0x00559b6a5e000000 0xdfffffffe0000018 0x0effffffff000000

def z204 : W := mkw 0x15c7331940000000 0x70ae3998ca000000 0x0587839c00000000 0x002c3c1ce0000000

def z205 : W := mkw 0x9f6cc0001f5bc000 0x9cfb660000fade00 0x387800001fffe007 0xc1c3c00000ffff00

def z206 : W := mkw 0x00111fffe0a43868 0x600088ffff0521c3 0x40001fffe00018f8 0x320000ffff0000c7

def z207 : W := mkw 0x800800001e528000 0x8c00400000f29400 0x000000001c000002 0x0000000000e00000

def z208 : W := mkw 0x400880a437af7dea 0x0a00440521bd7bef 0x200000001fffffe7 0xf100000000ffffff

def z209 : W := mkw 0x5f7c5e5296020582 0x7afbe2f294b0102c 0x18781c001c000702 0x00c3c0e000e00038

def z210 : W := mkw 0x0018040204020180 0x0000c0201020100c 0xf8781c031c031ff6 0x7fc3c0e018e018ff

def z211 : W := mkw 0xfe7ddfe3bfe3bfe6 0x2ff3eeff1dff1dff 0xfe7fffe3ffe3ffff 0xfff3ffff1fff1fff

def z212 : W := mkw 0x000000a400a41800 0x00000005200520c0 0x678003fc03fc1805 0xab3c001fe01fe0c0

def z213 : W := mkw 0x8038440284028184 0x0401c2201420140c 0x0078000000000000 0x0003c00000000000

def z214 : W := mkw 0xff6c5a501e528601 0x9ffb62d280f29430 0x18781c001c000702 0x00c3c0e000e00038

def z215 : W := mkw 0x80efe1ad65aff868 0x9c077f0d6b2d7fc3 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z216 : W := mkw 0xa00800000c428384 0x050040000062141c 0x000000001c000702 0x0000000000e00038

def z217 : W := mkw 0x9feee0a41fffd800 0x9cff770520fffec0 0xffffe3fc1ffff807 0xefffff1fe0ffffc0

def z218 : W := mkw 0x0b00085000000000 0x0058004280000000 0x0380007c00000000 0x001c0003e0000000

def z219 : W := mkw 0x4001138100801442 0x2200089c080400a2 0x0000038000000000 0x0000001c00000000

def z220 : W := mkw 0x0082200860086028 0x0004110043004301 0x00006000e000e008 0x0000030007000700

def z221 : W := mkw 0x550012b412b41c01 0x02a80095a095a0e0 0x678003fc03fc1805 0xab3c001fe01fe0c0

def z222 : W := mkw 0x1f83bbfd61ad7868 0x00fc1ddfeb0d6bc3 0xff87ffffe3fff8fd 0xfffc3fffff1fffc7

def z223 : W := mkw 0x75001af412b41e01 0x03a800d7a095a0f0 0x45801ffc039c1f01 0x222c00ffe01ce0f8

def z224 : W := mkw 0x1ff7ff5be1096068 0x70ffbffadf084b03 0xdfffffffe003e0f8 0x5effffffff001f07

def z225 : W := mkw 0x0000008400841000 0x0000000420042080 0x0580039c039c0001 0x002c001ce01ce000

def z226 : W := mkw 0x1ff67e5280000000 0x70ffb3f294000000 0x9ffffc0000000000 0x0cffffe000000000

def z227 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0x847f8383038300f1 0x5423fc1c181c1807

def z228 : W := mkw 0x7f001a501a500601 0x03f800d280d28030 0x5f801ffc1c000702 0x0afc00ffe0e00038

def z229 : W := mkw 0x7f001af43af43e21 0x03f800d7a1d7a1f1 0xff807fffffffffff 0xfffc03ffffffffff

def z230 : W := mkw 0x4000008412941401 0x020000042094a0a0 0x00000000039c0001 0x00000000001ce000

def z231 : W := mkw 0x0083a18d618d7068 0x00041d0c6b0c6b83 0x8587e39fe39fe0f9 0x542c3f1cff1cff07

def z232 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0x987ffc03e0000018 0x04c3ffe01f000000

def z233 : W := mkw 0x0000002020202820 0x0000000101010141 0xe2006063e063f8fc 0xff1003031f031fc7

def z234 : W := mkw 0xaba26878e860aa24 0x555d1343c7430551 0x0380607ce060e008 0x801c0303e7030700

def z235 : W := mkw 0x9fffe50bdf5bc000 0xfcffff285efade00 0xbfffe003ffffe01f 0xcdffff001fffff00

def z236 : W := mkw 0x600000a41af41e01 0x0300000520d7a0f0 0x200000001ffc1f07 0xa100000000ffe0f8

def z237 : W := mkw 0x0074440280000000 0x7003a22014000000 0x0078000000000000 0x0003c00000000000

def z238 : W := mkw 0x540012a412a41c00 0x02a00095209520e0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z239 : W := mkw 0x0082200c400c4008 0x0004110062006200 0x0180001c001c0000 0x000c0000e000e000

def z240 : W := mkw 0x54fff78bd78315c2 0x7aa7ffbc5ebc18ae 0xfc7fff83ff831fff 0x7fe3fffc1ffc18ff

def z241 : W := mkw 0x145d970317030000 0x28a2ecb818b81800 0xfc7f9f831f830017 0x4fe3fcfc18fc1800

def z242 : W := mkw 0x0082200840000000 0x0004110042000000 0x0380607ce0000008 0x001c0303e7000000

def z243 : W := mkw 0xa0180c62ac62aba4 0x0500c0631563155d 0x60001c63fc63fffe 0xf30000e31fe31fff

def z244 : W := mkw 0x2093adefe1ad7bec 0x01049d6f7f0d6bdf 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z245 : W := mkw 0x7fe67af41af41e01 0x13ff33d7a0d7a0f0 0xfffffffc1ffc1f07 0xafffffffe0ffe0f8

def z246 : W := mkw 0x7f0000a41af41e01 0x03f8000520d7a0f0 0x3f8000001ffc1f07 0xa9fc000000ffe0f8

def z247 : W := mkw 0x1f305e5280000000 0x00f982f294000000 0xdff87fffe0000018 0x0effc3ffff000000

def z248 : W := mkw 0x000080a421ad7868 0x00000405210d6bc3 0xe2006063e3fff8fd 0xff1003031f1fffc7

def z249 : W := mkw 0x004c800005030000 0x0802640000281800 0x807f800000030000 0x4403fc0000001800

def z250 : W := mkw 0xffeffbfd7ffffe69 0x9fff7fdfebfffff3 0xffffffffffffffff 0xffffffffffffffff

def z251 : W := mkw 0x1fff7f5bc4020180 0x70fffbfade20100c 0xfffffffffc031ffe 0x7fffffffffe018ff

def z252 : W := mkw 0x405d8583178315c2 0x2a02ec2c18bc18ae 0xa07f80031f831ff7 0x7503fc0018fc18ff

def z253 : W := mkw 0xa08ba1ad6deffbec 0x05045d0d6b6f7fdf 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z254 : W := mkw 0x0082200000000000 0x0004110000000000 0x8787e00000000000 0x0c3c3f0000000000

def z255 : W := mkw 0x6083a1ad7bfd7e69 0x03041d0d6bdfebf3 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z256 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0x0787e3fce3fce009 0x803c3f1fe71fe700

def z257 : W := mkw 0xaa384c428c428384 0x0551c2621462141c 0xf8781c031c031ff6 0x7fc3c0e018e018ff

def z258 : W := mkw 0x9f6c40001e528000 0x9cfb620000f29400 0x3ff800001ffc0007 0x89ffc00000ffe000

def z259 : W := mkw 0x7f82baf41bfd5e01 0x03fc15d7a0dfeaf0 0xff87fffc1fffff07 0xeffc3fffe0fffff8

def z260 : W := mkw 0x5f5d9fd3178315c2 0x2afaecfe98bc18ae 0xffff9fff1f831ff7 0x7ffffcfff8fc18ff

def z261 : W := mkw 0x8a384c42a402a1a4 0x0451c2621520150d 0xda787c63e003e0f8 0x5ed3c3e31f001f07

def z262 : W := mkw 0x0083210940000000 0x000419084a000000 0x8007e003e0000018 0x04003f001f000000

def z263 : W := mkw 0x800880a43ffff868 0x8c00440521ffffc3 0x200000001ffff8e7 0xf100000000ffffc7

def z264 : W := mkw 0xaa0808602c62aba4 0x055040430163155d 0x7a001c601c63ffe6 0xfbd000e300e31fff

def z265 : W := mkw 0x8aeee0000d4bc000 0x9c577700006a5e00 0xba7fe0001c63e006 0xcdd3ff0000e31f00

def z266 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1f80000000000000 0x08fc000000000000

def z267 : W := mkw 0x0000000020002020 0x0000000001000101 0x80006003e003e0f8 0x540003001f001f07

def z268 : W := mkw 0x0082a0ac61ad7868 0x00041505630d6bc3 0x2380607ce3fff8ed 0xf11c0303e71fffc7

def z269 : W := mkw 0x1fffff5bd7030000 0x78fffffadeb81800 0xffffffffff83001f 0x4ffffffffffc1800

def z270 : W := mkw 0x1f001af400a41800 0x00f800d7a00520c0 0x7f801ffc03fc1805 0xabfc00ffe01fe0c0

def z271 : W := mkw 0xaabbedefedeffbec 0x0555df6f7f6f7fdf 0xffffffffffffffff 0xffffffffffffffff

def z272 : W := mkw 0xfe7ddfc39fc397c6 0x2ff3eefe1cfe1cbe 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z273 : W := mkw 0x9f0880001f5bc000 0x8cf8440000fade00 0x3f8000001fffe007 0xc9fc000000ffff00

def z274 : W := mkw 0x8baae0001f5bc000 0x9c5d570000fade00 0x238060001fffe007 0xc11c030000ffff00

def z275 : W := mkw 0x8a28c0001f5bc000 0x8c51460000fade00 0xba7860001fffe007 0xcdd3c30000ffff00

def z276 : W := mkw 0x806c400004028000 0x9c03620000201400 0x0078000000000000 0x0003c00000000000

def z277 : W := mkw 0x54dfb78b778b75ea 0x2aa6fdbc5bbc5baf 0xfc7fff83ff83ffff 0x7fe3fffc1ffc1fff

def z278 : W := mkw 0x9fe660000858c000 0x94ff33000042c600 0x9fffe000007ce000 0x8cffff000003e700

def z279 : W := mkw 0x0bf76d5bc0000000 0x705fbb6ade000000 0x83ffe07fe0000018 0x041fff03ff000000

def z280 : W := mkw 0xfffefef6bfffffa5 0x9ffff7f7b5fffffd 0xffffffffffffffff 0xffffffffffffffff

def z281 : W := mkw 0xbf7c4c429e528384 0x9dfbe26214f2941c 0x18781c001c000702 0x00c3c0e000e00038

def z282 : W := mkw 0x1400120000000000 0x00a0009000000000 0x5c001f8000000000 0x0ae000fc00000000

def z283 : W := mkw 0x2a00086008600a00 0x0150004300430050 0x0200006000600000 0x8010000300030000

def z284 : W := mkw 0x0ba36959c0000000 0x505d1b4ace000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z285 : W := mkw 0x1ff77f7be0202820 0x70ffbbfbdf010141 0xffffffffe063f8fc 0xffffffffff031fc7

def z286 : W := mkw 0x600000001a500601 0x0300000000d28030 0x000000001c000702 0x0000000000e00038

def z287 : W := mkw 0x00008084018d5048 0x00000404200c6a82 0x00000000039c0001 0x00000000001ce000

def z288 : W := mkw 0x2b00085008500201 0x0158004280428010 0x0000000000000000 0x0000000000000000

def z289 : W := mkw 0xf45d97a33fe3bfe6 0x2fa2ecbd19ff1dff 0xfc7f9f831fe3fff7 0xffe3fcfc18ff1fff

def z290 : W := mkw 0x1f755f5380000000 0x70fbaafa9c000000 0xdc7f9f8300000010 0x0ee3fcfc18000000

def z291 : W := mkw 0x80088000050bc000 0x8c00440000285e00 0x000000000003e000 0x4000000000001f00

def z292 : W := mkw 0xa00000202860aa24 0x0500000101430551 0x000000000060e000 0x8000000000030700

def z293 : W := mkw 0x7e5d9fe31fe31fc2 0x2bf2ecff18ff18fe 0xfe7f9fe31fe31ff7 0xfff3fcff18ff18ff

def z294 : W := mkw 0x0000800001094000 0x0000040000084a00 0x2000000003ffe005 0xc1000000001fff00

def z295 : W := mkw 0x005c040204020182 0x2802e0201020100c 0x0078000000000000 0x0003c00000000000

def z296 : W := mkw 0x1fe7610940000000 0x10ff3b084a000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z297 : W := mkw 0x1445130100000000 0x20a2289808000000 0x0407838000000000 0x00203c1c00000000

def z298 : W := mkw 0x54089280178315c2 0x0aa0449400bc18ae 0x7c001f801f831fe7 0x7be000fc00fc18ff

def z299 : W := mkw 0x3f001a7008600a00 0x01f800d380430050 0x7f801ffc1c601f06 0xabfc00ffe0e300f8

def z300 : W := mkw 0x7fa27afcdaf41e01 0x53fd13d7e6d7a0f0 0x7f807ffcfffc1f0f 0xabfc03ffe7ffe0f8

def z301 : W := mkw 0x1ff77f7fe02c6828 0x70ffbbfbff016341 0xdfffffffe07ce018 0x8effffffff03e700

def z302 : W := mkw 0x7f001ad01ad01601 0x03f800d680d680b0 0x7c001f801f801f07 0x2be000fc00fc00f8

def z303 : W := mkw 0x15c6a00013194000 0x98ae35000098ca00 0x05878000039c0001 0x002c3c00001ce000

def z304 : W := mkw 0x20100c62a0202ba4 0x010080631501015d 0x40001c63e0001ff8 0x320000e31f0000ff

def z305 : W := mkw 0x60011bfd60a43e69 0x030008dfeb0521f3 0x40001fffe0001ff8 0x320000ffff0000ff

def z306 : W := mkw 0x40119783018115c2 0x22008cbc180c08ae 0xe4079f8303831ff5 0x7f203cfc181c18ff

def z307 : W := mkw 0x0af76d4bc0000000 0x7057bb6a5e000000 0xda7ffc63e0000018 0x0ed3ffe31f000000

def z308 : W := mkw 0x7f5d9fd31fd317c3 0x2bfaecfe98fe98be 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z309 : W := mkw 0x1444000000000000 0x00a2200000000000 0x9c7f800000000000 0x0ce3fc0000000000

def z310 : W := mkw 0xab204874a874aa25 0x05590243a543a551 0x0380607ce07ce008 0x801c0303e703e700

def z311 : W := mkw 0xaa38cce6adeffbec 0x0551c667356f7fdf 0xfa787c63ffffffff 0xffd3c3e31fffffff

def z312 : W := mkw 0x0000800013194000 0x880004000098ca00 0x00000000039c0001 0x00000000001ce000

def z313 : W := mkw 0x9fffe5031f5bc1c2 0xbcffff2818fade0e 0xbfffe0031fffe0f7 0xddffff0018ffff07

def z314 : W := mkw 0x9f6cc0001f538000 0x9cfb660000fa9c00 0xbc7f80001f830007 0x4de3fc0000fc1800

def z315 : W := mkw 0xbfffedeffffffbec 0x9dffff6f7fffffdf 0xffffffffffffffff 0xffffffffffffffff

def z316 : W := mkw 0x2000002020202ba4 0x010000010101015d 0x0000000000001fe0 0x30000000000000ff

def z317 : W := mkw 0x0083a12d612d6868 0x00041d096b096b43 0x8387e07fe07fe0f8 0xd41c3f03ff03ff07

def z318 : W := mkw 0x0b20485080000000 0x5059024284000000 0x0000000000000000 0x0000000000000000

def z319 : W := mkw 0x14d7b7af61ad7868 0x20a6bdbd7b0d6bc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z320 : W := mkw 0x008220ac60ac7828 0x00041105630563c1 0x678063fce3fcf80d 0xab3c031fe71fe7c0

def z321 : W := mkw 0x009ba5af65af79e8 0x0004dd2d7b2d7bcf 0xffffffffffffffff 0xffffffffffffffff

def z322 : W := mkw 0x3f0008601a700a00 0x01f8004300d38050 0x7f801c601ffc1f07 0xabfc00e300ffe0f8

def z323 : W := mkw 0x4000128000801400 0x02000094000400a0 0x40001f8000001f00 0x220000fc000000f8

def z324 : W := mkw 0x20100c62a0202ba4 0x010080631501015d 0xe2007c63e063fffc 0xff1003e31f031fff

def z325 : W := mkw 0x1f64400000000000 0x10fb220000000000 0x1878000000000000 0x00c3c00000000000

def z326 : W := mkw 0xbfff7f5bcc428384 0x75fffbfade62141c 0xdffffffffc00071a 0x0effffffffe00038

def z327 : W := mkw 0xbfffff7bff7beba4 0xfdfffffbdffbdf5d 0xffffffffffffffff 0xffffffffffffffff

def z328 : W := mkw 0xbe7ccc62bf63aba4 0x0df3e66315fb1d5d 0xfe7ffc63ffe3ffff 0xfff3ffe31fff1fff

def z329 : W := mkw 0xdfeef2941fdfd401 0x9eff7794a0fefea0 0xbfffe39c1fffe007 0xcdffff1ce0ffff00

def z330 : W := mkw 0x54dfb78b578315c2 0x2aa6fdbc5abc18ae 0xffffffffff831fff 0x7ffffffffffc18ff

def z331 : W := mkw 0x00198583058311c0 0x0000cc2c182c188e 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z332 : W := mkw 0x80eee0001f5bc000 0x9c07770000fade00 0xa07fe0001fffe007 0xc503ff0000ffff00

def z333 : W := mkw 0xffeee0a41fffde01 0x9fff770520fffef0 0xbfffe0001fffff07 0xedffff0000fffff8

def z334 : W := mkw 0x6b001af408f41e01 0x035800d7a047a0f0 0x43801ffc007c1f00 0xa21c00ffe003e0f8

def z335 : W := mkw 0xaaa2686ce86cea2c 0x0555134367436751 0x0380607ce07ce008 0x801c0303e703e700

def z336 : W := mkw 0x4000808013811442 0x0a000404009c08a2 0x0000000003800001 0x00000000001c0000

def z337 : W := mkw 0x0000000000000000 0x0000000000000000 0x2780000003fc0005 0x893c0000001fe000

def z338 : W := mkw 0x00088000050301c2 0x080044000028180e 0x00000000000300e0 0x5000000000001807

def z339 : W := mkw 0x0083a18d418d5048 0x00041d0c6a0c6a82 0x0587839c039c0001 0x002c3c1ce01ce000

def z340 : W := mkw 0xaa384c428c428384 0x0551c2621462141c 0x18781c001c000702 0x00c3c0e000e00038

def z341 : W := mkw 0xbfeee8601f7bca00 0x9dff774300fbde50 0xfffffc601fffff07 0xefffffe300fffff8

def z342 : W := mkw 0x9fefe1ad7ffff868 0x9cff7f0d6bffffc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z343 : W := mkw 0xff6c5af41ef69e01 0x9ffb62d7a0f7b4f0 0x7ff81ffc1ffc1f07 0xabffc0ffe0ffe0f8

def z344 : W := mkw 0x55c7339d52941401 0x72ae399cea94a0a0 0x0587839c039c0001 0x002c3c1ce01ce000

def z345 : W := mkw 0x6b0008f41af41e01 0x03580047a0d7a0f0 0x2380007c1ffc1f07 0xa11c0003e0ffe0f8

def z346 : W := mkw 0xabba6c62ac7aeba4 0x955dd3631563d75d 0xfbf87c63fc7ffffe 0xffdfc3e31fe3ffff

def z347 : W := mkw 0x0001018d40841048 0x0000080c6a042082 0x0000039c00000000 0x0000001ce0000000

def z348 : W := mkw 0xdfffffdbdfdbd5c2 0xfefffffedefedeae 0xffffffffffffffff 0xffffffffffffffff

def z349 : W := mkw 0x9fa260001a58c000 0x94fd130000d2c600 0x3f8060001ffce007 0x89fc030000ffe700

def z350 : W := mkw 0x2000087400240a01 0x01000043a0012050 0x0000007c00000000 0x00000003e0000000

def z351 : W := mkw 0x5ff7ffdbd3811442 0x7affbffede9c08a2 0xdfffffffe3800019 0x0effffffff1c0000

def z352 : W := mkw 0xaba26860a878ea24 0x955d13430543c751 0x03806060e07ce008 0x801c03030703e700

def z353 : W := mkw 0x800000000858c000 0x840000000042c600 0x00000000007ce000 0x800000000003e700

def z354 : W := mkw 0xc00880801fdbd5c2 0x8e00440400fedeae 0x200000001fffffe7 0xf100000000ffffff

def z355 : W := mkw 0x0ba3e9fde1ad7868 0x505d1f4fef0d6bc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z356 : W := mkw 0xfffffff71fffdfc3 0xbfffffffb8fffefe 0xffffffff1ffffff7 0xfffffffff8ffffff

def z357 : W := mkw 0x000000a420a43820 0x00000005210521c1 0xe78063ffe3fff8fd 0xff3c031fff1fffc7

def z358 : W := mkw 0x0083212d602c6828 0x000419096b016341 0xc787e3ffe07ce018 0x8e3c3f1fff03e700

def z359 : W := mkw 0xea38cce2bfe3bfe6 0x0f51c66715ff1dff 0xfa787c63ffe3ffff 0xffd3c3e31fff1fff

def z360 : W := mkw 0x0001131940000000 0x60000898ca000000 0x0000039c00000000 0x0000001ce0000000

def z361 : W := mkw 0x0083a18d418d5048 0x00041d0c6a0c6a82 0xc787e3ffe39c0019 0x0e3c3f1fff1ce000

def z362 : W := mkw 0xbfeee860bf7bea24 0x9dff774305fbdf51 0xbfffe060ffffe00f 0xcdffff0307ffff00

def z363 : W := mkw 0x00f7e50be1096068 0x7007bf285f084b03 0x807fe003e003e0f8 0x5403ff001f001f07

def z364 : W := mkw 0x54551783008015c2 0x22a2a8bc180400ae 0xdc7f9f8300001ff0 0x3ee3fcfc180000ff

def z365 : W := mkw 0x20100c4280000384 0x010080621400001c 0x00001c0000000700 0x000000e000000038

def z366 : W := mkw 0x9ffff7031f5bc000 0xbcffffb818fade00 0xffffff831fffe017 0xcffffffc18ffff00

def z367 : W := mkw 0xaa2840202c62aba4 0x055142010163155d 0xba7860001c63ffe6 0xfdd3c30000e31fff

def z368 : W := mkw 0x000000a420a43868 0x00000005210521c3 0x00000000000018e0 0x30000000000000c7

def z369 : W := mkw 0xaaba6c6eec6eebac 0x0555d3637763775d 0xfbf87c7ffc7ffffe 0xffdfc3e3ffe3ffff

def z370 : W := mkw 0x60001af400a41e01 0x030000d7a00520f0 0x67801ffc03fc1f05 0xab3c00ffe01fe0f8

def z371 : W := mkw 0x1fe7e1ad61ad7868 0x10ff3f0d6b0d6bc3 0xffffe3ffe3fff8fd 0xffffff1fff1fffc7

def z372 : W := mkw 0x80a260000008c000 0x9405130000004600 0x000060000000e000 0x0000030000000700

def z373 : W := mkw 0x0082202c602c6828 0x0004110163016341 0xe380607fe07ff8fc 0xff1c0303ff03ffc7

def z374 : W := mkw 0x1fe6e00001094000 0x10ff370000084a00 0xbfffe00003ffe005 0xcdffff00001fff00

def z375 : W := mkw 0x0a304c4280000000 0x0051826214000000 0xda787c63e0000018 0x0ed3c3e31f000000

def z376 : W := mkw 0x9fefe1097f5be068 0x9cff7f084bfadf03 0xbfffe003ffffe0ff 0xddffff001fffff07

def z377 : W := mkw 0x1f001a501a500000 0x00f800d280d28000 0x7f801ffc1ffc0007 0x8bfc00ffe0ffe000

def z378 : W := mkw 0x1fe67a5000000000 0x10ff33d280000000 0xdffffffc00000000 0x0effffffe0000000

def z379 : W := mkw 0x545d9fdbd78315c2 0x6aa2ecfedebc18ae 0xfc7f9fffff831fff 0x7fe3fcfffffc18ff

def z380 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x38001c001ffc1f07 0xa1c000e000ffe0f8

def z381 : W := mkw 0x5583b39d539d5449 0x02ac1d9cea9ceaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z382 : W := mkw 0x750012b41af41e01 0x03a80095a0d7a0f0 0x2580039c1ffc1f07 0xa12c001ce0ffe0f8

def z383 : W := mkw 0x8aabe1ad6deff868 0x04555f0d6b6f7fc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z384 : W := mkw 0x144d818117831040 0x08a26c0c08bc1882 0xfc7f83831f8318f7 0x7fe3fc1c18fc18c7

def z385 : W := mkw 0x1ff7770300000000 0x30ffbbb818000000 0xdfffff8300000010 0x0efffffc18000000

def z386 : W := mkw 0x14d7370b40000000 0x20a6b9b85a000000 0xdfffffffe0000018 0x0effffffff000000

def z387 : W := mkw 0x5545939513951443 0x2aaa2c9ca89ca8a2 0x0587839c039c0001 0x002c3c1ce01ce000

def z388 : W := mkw 0x0000000000000000 0x0000000000000000 0xc2006063e0000018 0x0e1003031f000000

def z389 : W := mkw 0x000000a400a41800 0x00000005200520c0 0x400003fc00001800 0x2200001fe00000c0

def z390 : W := mkw 0x0001018100801040 0x0000080c08040082 0x40000383000018f0 0x3200001c180000c7

def z391 : W := mkw 0xfe7c5e62be62afa6 0x2ff3e2f315f3157d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z392 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0xc007e3ffe003f8f8 0x76003f1fff001fc7

def z393 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x15c6200000000000 0x10ae310000000000 0x0587800000000000 0x002c3c0000000000

def z395 : W := mkw 0xffa27af41afcde01 0x97fd13d7a0d7e6f0 0x7f807ffc1ffcff07 0xabfc03ffe0ffe7f8

def z396 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0x38781c001c63ffe6 0xf1c3c0e000e31fff

def z397 : W := mkw 0x0082200000084000 0x0004110000004200 0x03806000007ce000 0x801c03000003e700

def z398 : W := mkw 0x00dfa5af65af79ea 0x2806fd2d7b2d7bcf 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z399 : W := mkw 0x1f111f5bc0000000 0x60f888fade000000 0x5f801fffe0000018 0x0afc00ffff000000

def z400 : W := mkw 0x7f5c1ef61ef61f83 0x2bfae0f7b0f7b0fc 0x7ff81ffc1ffc1f07 0xabffc0ffe0ffe0f8

def z401 : W := mkw 0x7ff77fffc0a41e01 0x73ffbbfffe0520f0 0xdfffffffe0001f18 0x2effffffff0000f8

def z402 : W := mkw 0x15c7a18d539d5048 0x98ae3d0c6a9cea82 0x0587839c039c0001 0x002c3c1ce01ce000

def z403 : W := mkw 0x0a00084000000000 0x0050004200000000 0x5a001c6000000000 0x0ad000e300000000

def z404 : W := mkw 0x5400128012801400 0x02a00094009400a0 0x0400038003800001 0x0020001c001c0000

def z405 : W := mkw 0x1f4c80001f530000 0x08fa640000fa9800 0xbfff80001fff0007 0xcdfffc0000fff800

def z406 : W := mkw 0x7f823afc7afc7e29 0x03fc11d7e3d7e3f1 0x7f807ffcfffcff0f 0xabfc03ffe7ffe7f8

def z407 : W := mkw 0x408ba1ad77af7dea 0x0a045d0d6bbd7bef 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z408 : W := mkw 0x1500000012100000 0x00a8000000908000 0x05800000039c0001 0x002c0000001ce000

def z409 : W := mkw 0x9fffff5bc50bc000 0xfcfffffade285e00 0xdfffffffe003e018 0x4effffffff001f00

def z410 : W := mkw 0xa00880203f7beba4 0x8d00440101fbdf5d 0x200000001fffffe7 0xf100000000ffffff

def z411 : W := mkw 0x0082a00001094000 0x0004150000084a00 0x05878000039c0001 0x002c3c00001ce000

def z412 : W := mkw 0x8a384c428c428000 0x0451c26214621400 0xfa787c63fc63e01e 0xcfd3c3e31fe31f00

def z413 : W := mkw 0x0b00000008500000 0x0058000000428000 0x03800000007c0000 0x801c00000003e000

def z414 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0x1c7f9f801f800703 0x00e3fcfc00fc0038

def z415 : W := mkw 0x7f305ef69af41e01 0x03f982f7b4d7a0f0 0xfff87ffffffc1f1f 0xafffc3ffffffe0f8

def z416 : W := mkw 0x95eee000171bc000 0x9caf770000b8de00 0x85ffe000039fe001 0x442fff00001cff00

def z417 : W := mkw 0xbf7c5e72ac62aba4 0x75fbe2f39563155d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z418 : W := mkw 0x0018040204020180 0x0000c0201020100c 0x18781c001c000702 0x00c3c0e000e00038

def z419 : W := mkw 0x0010040200000000 0x0000802010000000 0xd8781c0300000010 0x0ec3c0e018000000

def z420 : W := mkw 0xbfff7f7bec62aba4 0x75fffbfbdf63155d 0xfffffffffc63fffe 0xffffffffffe31fff

def z421 : W := mkw 0x40191783048215c2 0x2200c8bc182410ae 0xf8781f831c031ff6 0x7fc3c0fc18e018ff

def z422 : W := mkw 0x9fff7f5bcc428000 0x74fffbfade621400 0xfffffffffc63e01e 0xcfffffffffe31f00

def z423 : W := mkw 0x8a2840000c428000 0x0451420000621400 0x187800001c000002 0x00c3c00000e00000

def z424 : W := mkw 0x5f001ad012801400 0x02f800d6809400a0 0x7f801ffc1f801f07 0x2bfc00ffe0fc00f8

def z425 : W := mkw 0x545c168216821582 0x2aa2e0b410b410ac 0x7c781f801f801f07 0x2be3c0fc00fc00f8

def z426 : W := mkw 0x2a304c62a0202ba4 0x015182631501015d 0xda787c63e0001ff8 0x3ed3c3e31f0000ff

def z427 : W := mkw 0x2000002008600a00 0x0100000100430050 0x200000001c601f06 0xa100000000e300f8

def z428 : W := mkw 0x9feff3195f5bc000 0xfcff7f98cafade00 0xbfffe39c1fffe007 0xcdffff1ce0ffff00

def z429 : W := mkw 0x5583b3bd73bd7c69 0x02ac1d9deb9debe3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z430 : W := mkw 0x5f5d97831fd315c2 0x2afaecbc18fe98ae 0xffff9f831fff1ff7 0xfffffcfc18fff8ff

def z431 : W := mkw 0x545c960217030582 0x2aa2e4b010b8182c 0xbc7f9c001f830707 0x4de3fce000fc1838

def z432 : W := mkw 0x00f7e5afe1ad7868 0x7007bf2d7f0d6bc3 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z433 : W := mkw 0x14551f5bc0000000 0x60a2a8fade000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z434 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x078003fc03fc0001 0x803c001fe01fe000

def z435 : W := mkw 0x1fffff5bc50301c2 0x78fffffade28180e 0xdfffffffe00300f8 0x5effffffff001807

def z436 : W := mkw 0x1e755f4380000000 0x20f3aafa1c000000 0xde7fffe3e0000018 0x0ef3ffff1f000000

def z437 : W := mkw 0x3ff77f7bc8600a00 0x71ffbbfbde430050 0xfffffffffc601f1e 0xafffffffffe300f8

def z438 : W := mkw 0x544c8080178315c2 0x0aa2640400bc18ae 0xbc7f80001f831fe7 0x7de3fc0000fc18ff

def z439 : W := mkw 0x1400000012000000 0x00a0000000900000 0x3c0000001f800007 0x09e0000000fc0000

def z440 : W := mkw 0xaa204860a860aa24 0x0551024305430551 0x7a007c60fc60ff0e 0xabd003e307e307f8

def z441 : W := mkw 0x1444800013010000 0x08a2240000980800 0x0407800003800001 0x00203c00001c0000

def z442 : W := mkw 0xdffef6021f5bc582 0xbefff7b010fade2c 0xbffffc001fffe707 0xcdffffe000ffff38

def z443 : W := mkw 0x0a00000008400000 0x0050000000420000 0x3a0000001c600006 0x89d0000000e30000

def z444 : W := mkw 0x2000086000200a00 0x0100004300010050 0x40001c6000001f00 0x220000e3000000f8

def z445 : W := mkw 0x7f011bfd7af43e69 0x03f808dfebd7a1f3 0x7f801ffffffc1fff 0xbbfc00ffffffe0ff

def z446 : W := mkw 0x1f755f5bc0000000 0x70fbaafade000000 0x58781fffe0000018 0x02c3c0ffff000000

def z447 : W := mkw 0x2a100c62a8602ba4 0x015080631543015d 0x7a001c63fc601ffe 0xbbd000e31fe300ff

def z448 : W := mkw 0xff385e72be72afa5 0x07f9c2f395f3957d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z449 : W := mkw 0x5500121012100401 0x02a8009080908020 0x0000000000000000 0x0000000000000000

def z450 : W := mkw 0x0011050bc0000000 0x600088285e000000 0x00000003e0000018 0x000000001f000000

def z451 : W := mkw 0x7f019bf51bf51e41 0x03f80cdfa8dfa8f2 0xff879fff1fff1ff7 0xfffc3cfff8fff8ff

def z452 : W := mkw 0x600080a43bfd7e69 0x0300040521dfebf3 0x200000001fffffe7 0xf100000000ffffff

def z453 : W := mkw 0x1ff7ff5bc1094000 0x70ffbffade084a00 0xffffffffe3ffe01d 0xcfffffffff1fff00

def z454 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x58001ffc1c001f02 0x22c000ffe0e000f8

def z455 : W := mkw 0xff7ddff7bff7bfe7 0x2ffbeeffbdffbdff 0xffffffffffffffff 0xffffffffffffffff

def z456 : W := mkw 0x7f101ef6baf43fa5 0x03f880f7b5d7a1fd 0x7f801ffffffc1fff 0xbbfc00ffffffe0ff

def z457 : W := mkw 0xaabbed6bed6bebec 0x0555df6b5f6b5f5f 0xfa7ffc63fc63fffe 0xffd3ffe31fe31fff

def z458 : W := mkw 0x0a20484080000000 0x0051024204000000 0x02006060e0000008 0x0010030307000000

def z459 : W := mkw 0x0a20400000000000 0x0051020000000000 0x9a78600000000000 0x0cd3c30000000000

def z460 : W := mkw 0x54111783128015c2 0x22a088bc189400ae 0x7c001f831f801ff7 0x3be000fc18fc00ff

def z461 : W := mkw 0x7f001a741a740e01 0x03f800d3a0d3a070 0x1b801c7c1c7c0702 0x80dc00e3e0e3e038

def z462 : W := mkw 0x80384422a422a9a4 0x0401c2211521154d 0xe2786063e063f8fc 0xff13c3031f031fc7

def z463 : W := mkw 0xdfeef2801fdbd400 0x9eff779400fedea0 0xffffff801fffff07 0xeffffffc00fffff8

def z464 : W := mkw 0x5445938113811442 0x2aa22c9c089c08a2 0x7c079f801f801f07 0x2be03cfc00fc00f8

def z465 : W := mkw 0x000101ad60a43868 0x0000080d6b0521c3 0xe20063ffe063f8fc 0xff10031fff031fc7

def z466 : W := mkw 0x545c9682178315c2 0x2aa2e4b410bc18ae 0x38781c001f831fe7 0x71c3c0e000fc18ff

def z467 : W := mkw 0x0083210940000000 0x000419084a000000 0x0587839c00000000 0x002c3c1ce0000000

def z468 : W := mkw 0xbfeee0203f7beba4 0x9dff770101fbdf5d 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z469 : W := mkw 0x2a180c620c620b80 0x0150c0631063105c 0xfa781c631c631ff6 0xffd3c0e318e318ff

def z470 : W := mkw 0x94eee000170bc000 0x9ca7770000b85e00 0xbc7fe0001f83e007 0x4de3ff0000fc1f00

def z471 : W := mkw 0x20000860a0202a24 0x0100004305010151 0x00000060e0000008 0x0000000307000000

def z472 : W := mkw 0x7f83bbfd5bfd5e49 0x03fc1ddfeadfeaf2 0x7f879ffc1ffc1f07 0xabfc3cffe0ffe0f8

def z473 : W := mkw 0x3ff77f7be0202ba4 0x71ffbbfbdf01015d 0xdfffffffe0001ff8 0x3effffffff0000ff

def z474 : W := mkw 0xbf385e72ac62aba4 0x05f9c2f39563155d 0xfff87ffffc63fffe 0xffffc3ffffe31fff

def z475 : W := mkw 0x000181ad61a53868 0x00000c0d6b0d29c3 0xe40783ffe38318fd 0x7f203c1fff1c18c7

def z476 : W := mkw 0x00101e5280000000 0x600080f294000000 0x00001c0000000000 0x000000e000000000

def z477 : W := mkw 0x0000002000200800 0x0000000100010040 0x6200006000601804 0xab100003000300c0

def z478 : W := mkw 0x1544000012100000 0x98aa200000908000 0x0000000000000000 0x0000000000000000

def z479 : W := mkw 0x0011170300000000 0x200088b818000000 0x40001f8300000010 0x020000fc18000000

def z480 : W := mkw 0x15c7331940000000 0x70ae3998ca000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z481 : W := mkw 0x9ffeec429f5bc000 0x9cfff76214fade00 0xfffffc63ffffe01f 0xcfffffe31fffff00

def z482 : W := mkw 0x0082a02c612d6828 0x0004150163096b41 0xa787e07ce3ffe00d 0xcd3c3f03e71fff00

def z483 : W := mkw 0xea385ef6ace6bfa5 0x0751c2f7b56735fd 0xfa787ffffc63fffe 0xffd3c3ffffe31fff

def z484 : W := mkw 0x5400120012000400 0x02a0009000900020 0x18001c001c000702 0x00c000e000e00038

def z485 : W := mkw 0x1ff77fffe0a43868 0x70ffbbffff0521c3 0xdfffffffe00018f8 0x3effffffff0000c7

def z486 : W := mkw 0x15cea000171b4000 0x98ae750000b8da00 0xbdff80001f9f0007 0x4deffc0000fcf800

def z487 : W := mkw 0x9ffee402bf5be1a4 0x9cfff72015fadf0d 0xbfffe003ffffe0ff 0xddffff001fffff07

def z488 : W := mkw 0x55dfb783179b55c2 0xbaaefdbc18bcdaae 0xfdff9f831f9f1ff7 0x7feffcfc18fcf8ff

def z489 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0x2587839c03fff8e5 0xf12c3c1ce01fffc7

def z490 : W := mkw 0x0083a10961096068 0x00041d084b084b03 0xa787e003e3ffe0fd 0xdd3c3f001f1fff07

def z491 : W := mkw 0x9fee60001e5ac000 0x9cff730000f2d600 0x1bf860001c7ce002 0x80dfc30000e3e700

def z492 : W := mkw 0x00ffe50bc50301c2 0x7807ff285e28180e 0x807fe003e00300f8 0x5403ff001f001807

def z493 : W := mkw 0x745d9fe3b7a33fe6 0x2ba2ecff1dbd19ff 0xfc7f9fe3ff831fff 0x7fe3fcff1ffc18ff

def z494 : W := mkw 0xdfeee0801fdbd5c2 0x9eff770400fedeae 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z495 : W := mkw 0xa0384422ac62aba4 0x0501c2211563155d 0xa0786003fc63fffe 0xf503c3001fe31fff

def z496 : W := mkw 0x2ba2687cc8740a01 0x515d1343e643a050 0x0380607ce07c0008 0x801c0303e703e000

def z497 : W := mkw 0x74001af412a41e01 0x03a000d7a09520f0 0x7c001ffc1f801f07 0x2be000ffe0fc00f8

def z498 : W := mkw 0x0182200000184000 0x900c11000000c200 0x01800000001c0000 0x000c00000000e000

def z499 : W := mkw 0xaa384c428c428384 0x0551c2621462141c 0xda787c63fc00071a 0x0ed3c3e31fe00038

def z500 : W := mkw 0xaabaec62ad6beba4 0x0555d763156b5f5d 0xfffffc63ffffffff 0xffffffe31fffffff

def z501 : W := mkw 0x0018040204020180 0x0000c0201020100c 0x80780003000300f0 0x5403c00018001807

def z502 : W := mkw 0xfe7c5e429e428786 0x2ff3e2f214f2143c 0x18781c001c000702 0x00c3c0e000e00038

def z503 : W := mkw 0x7f001a701a700e01 0x03f800d380d38070 0x7a001c601c601f06 0xabd000e300e300f8

def z504 : W := mkw 0x0a304c4280000000 0x0051826214000000 0x18781c0000000000 0x00c3c0e000000000

def z505 : W := mkw 0x745d97a71ff71fc3 0x2ba2ecbd38ffb8fe 0xfc7f9f831fff1ff7 0xffe3fcfc18fff8ff

def z506 : W := mkw 0x544d938117831442 0x2aa26c9c08bc18a2 0xbc7f83801f830007 0x4de3fc1c00fc1800

def z507 : W := mkw 0x0045810101010042 0x28022c0808080802 0x0007800000000000 0x00003c0000000000

def z508 : W := mkw 0x0001818101811040 0x00000c0c080c0882 0x0407838003800001 0x00203c1c001c0000

def z509 : W := mkw 0xffffffe3bffbffe6 0xbfffffff1dffdfff 0xffffffe3ffffffff 0xffffffff1fffffff

def z510 : W := mkw 0x0083a10941094000 0x00041d084a084a00 0xe787e3ffe3ffe01d 0xcf3c3f1fff1fff00

def z511 : W := mkw 0x9fe6e0001b59c000 0x9cff370000dace00 0x0787e00003fce001 0x803c3f00001fe700

def z512 : W := mkw 0x1fc73b5940000000 0x70fe39daca000000 0x5f879ffc00000000 0x0afc3cffe0000000

def z513 : W := mkw 0x1544121000000000 0x70aa209080000000 0x0000000000000000 0x0000000000000000

def z514 : W := mkw 0x4008000016020582 0x0a00400000b0102c 0x000000001c000702 0x0000000000e00038

def z515 : W := mkw 0xaa394defece6bbec 0x0551ca6f7f6735df 0xfa787ffffc63fffe 0xffd3c3ffffe31fff

def z516 : W := mkw 0x9fefe18d5fdfd048 0x9cff7f0c6afefe82 0xbfffe39c1fffe007 0xcdffff1ce0ffff00

def z517 : W := mkw 0x0000808001811040 0x00000404000c0882 0x20000000038318e5 0x71000000001c18c7

def z518 : W := mkw 0x0000002020202820 0x0000000101010141 0x200000000063f8e4 0xf100000000031fc7

def z519 : W := mkw 0x144c000016020000 0x08a2600000b01000 0x187800001c000002 0x00c3c00000e00000

def z520 : W := mkw 0x40111fdbc08015c2 0x620088fede0400ae 0x40001fffe0001ff8 0x320000ffff0000ff

def z521 : W := mkw 0x0083a10941094048 0x00041d084a084a02 0x0007800000000000 0x00003c0000000000

def z522 : W := mkw 0x40188482178315c2 0x0a00c42410bc18ae 0xf8781c031f831ff7 0x7fc3c0e018fc18ff

def z523 : W := mkw 0x5455978313811442 0x2aa2acbc189c08a2 0xdc7f9f8303800011 0x0ee3fcfc181c0000

def z524 : W := mkw 0x15c7a1ad73bd7868 0x98ae3d0d6b9debc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z525 : W := mkw 0xbf7c5e528c428384 0x75fbe2f29462141c 0x18781c001c000702 0x00c3c0e000e00038

def z526 : W := mkw 0x15d7371b40000000 0x70aeb9b8da000000 0xddff9f9f00000010 0x0eeffcfcf8000000

def z527 : W := mkw 0x15d73f5bc0000000 0x70aeb9fade000000 0x45879fffe0000018 0x022c3cffff000000

def z528 : W := mkw 0x0000800021096068 0x0000040001084b03 0x000000000003e0e0 0x5000000000001f07

def z529 : W := mkw 0xfeffffefffefffee 0x2ff7ffff7fff7fff 0xffffffffffffffff 0xffffffffffffffff

def z530 : W := mkw 0x80ff650be402a1a4 0x7407fb285f20150d 0x807fe003e003e0f8 0x5403ff001f001f07

def z531 : W := mkw 0xde7dd7831fc395c2 0x2ef3eebc18fe1cae 0xfe7fff831fe3fff7 0xfff3fffc18ff1fff

def z532 : W := mkw 0x0082a02021296820 0x0004150101094b41 0xe787e063e3fff8fd 0xff3c3f031f1fffc7

def z533 : W := mkw 0x0010040200000180 0x000080201000000c 0x40001c0300001ff0 0x320000e0180000ff

def z534 : W := mkw 0xea384ce6bef6bfa5 0x0751c26735f7b5fd 0xfa787c63ffffffff 0xffd3c3e31fffffff

def z535 : W := mkw 0xaa395f7bec62aba4 0x6551cafbdf63155d 0xfa787ffffc63fffe 0xffd3c3ffffe31fff

def z536 : W := mkw 0x9fefe1811fdbd040 0x9cff7f0c08fede82 0xffffe3831ffff8f7 0xffffff1c18ffffc7

def z537 : W := mkw 0x0000000000000000 0x0000000000000000 0x78001c001c001f06 0x2bc000e000e000f8

def z538 : W := mkw 0x00c6a00001094000 0x9806350000084a00 0x0007800000000000 0x00003c0000000000

def z539 : W := mkw 0xbe7d5f63ac62aba4 0x25f3eafb1d63155d 0xfe7fffe3fc63fffe 0xfff3ffff1fe31fff

def z540 : W := mkw 0x3f001a7408740a01 0x01f800d3a043a050 0x5f801ffc007c0000 0x8afc00ffe003e000

def z541 : W := mkw 0x7fc6baf41bfd5e01 0x9bfe35d7a0dfeaf0 0x7f879ffc1ffc1f07 0xabfc3cffe0ffe0f8

def z542 : W := mkw 0x55dfb79b578315c2 0x7aaefdbcdabc18ae 0xfdff9f9f1f831ff7 0x7feffcfcf8fc18ff

def z543 : W := mkw 0x1ff66c4280000000 0x10ffb36214000000 0xdffffc63e0000018 0x0effffe31f000000

def z544 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0x987fe0001c03e002 0x44c3ff0000e01f00

def z545 : W := mkw 0x0ab3edefe1ad7868 0x00559f6f7f0d6bc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z546 : W := mkw 0x1feee00017030000 0x18ff770000b81800 0xbfffe0001f830007 0x4dffff0000fc1800

def z547 : W := mkw 0xa01804222c62aba4 0x0500c0211163155d 0xf8781c031c63fff6 0xffc3c0e018e31fff

def z548 : W := mkw 0x2a304c6288600a00 0x0151826314430050 0xfa787c63fc601f1e 0xafd3c3e31fe300f8

def z549 : W := mkw 0x55c7b38113995442 0xbaae3d9c089ccaa2 0x05878380039c0001 0x002c3c1c001ce000

def z550 : W := mkw 0x0182201840000000 0x500c1100c2000000 0x0180001c00000000 0x000c0000e0000000

def z551 : W := mkw 0x5e7ddfc3978315c2 0x2af3eefe1cbc18ae 0xfe7fffe3ff831fff 0x7ff3ffff1ffc18ff

def z552 : W := mkw 0x5ff77fdbd2801400 0x72ffbbfede9400a0 0xffffffffff801f1f 0x2ffffffffffc00f8

def z553 : W := mkw 0xaa384ce6ace6bba4 0x0551c267356735dd 0xfff87fffffffffff 0xffffc3ffffffffff

def z554 : W := mkw 0x0ba2600000000000 0x105d130000000000 0x0380600000000000 0x001c030000000000

def z555 : W := mkw 0xbfffffffedeffbec 0x75ffffffff6f7fdf 0xffffffffffffffff 0xffffffffffffffff

def z556 : W := mkw 0x1ff67e5ac0000000 0x70ffb3f2d6000000 0x1bf87c7ce0000008 0x00dfc3e3e7000000

def z557 : W := mkw 0x9fee60000c428000 0x14ff730000621400 0xbfffe0001c63e006 0xcdffff0000e31f00

def z558 : W := mkw 0x1455978301811040 0x20a2acbc180c0882 0xfc7f9f83038318f5 0x7fe3fcfc181c18c7

def z559 : W := mkw 0x0030440280000000 0x0001822014000000 0x80786003e0000018 0x0403c3001f000000

def z560 : W := mkw 0x14cfa1ad77af7868 0x08a67d0d6bbd7bc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z561 : W := mkw 0xdfeff3811fdbd442 0xbeff7f9c08fedea2 0xbfffe3801fffe007 0xcdffff1c00ffff00

def z562 : W := mkw 0x0001810101010040 0x00000c0808080802 0x80078003000300f0 0x54003c0018001807

def z563 : W := mkw 0xaa304c62a860aa24 0x0551826315430551 0xda787c63e060e018 0x8ed3c3e31f030700

def z564 : W := mkw 0x1fa27a58c0000000 0x50fd13d2c6000000 0x5f807ffce0000008 0x0afc03ffe7000000

def z565 : W := mkw 0x6083bbfd61ad7e69 0x03041ddfeb0d6bf3 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z566 : W := mkw 0x1ff77fffc0a41800 0x70ffbbfffe0520c0 0xffffffffe3fc181d 0xafffffffff1fe0c0

def z567 : W := mkw 0x0a384c4284020180 0x0051c2621420100c 0xfa787c63fc031ffe 0x7fd3c3e31fe018ff

def z568 : W := mkw 0x0000008000801000 0x0000000400040080 0x6400038003801805 0x2b20001c001c00c0

def z569 : W := mkw 0x5483b3ad73ad7c68 0x02a41d9d6b9d6be3 0xff87ffffffffffff 0xfffc3fffffffffff

def z570 : W := mkw 0x60111ff700a41fc3 0x230088ffb80520fe 0x40001fff00001ff0 0x320000fff80000ff

def z571 : W := mkw 0x008321ad60ac7868 0x0004190d6b0563c3 0x438063ffe07cf8f8 0xb21c031fff03e7c7

def z572 : W := mkw 0xff385e529e528785 0x07f9c2f294f2943c 0x18781c001c000702 0x00c3c0e000e00038

def z573 : W := mkw 0xea395fe3ace2bfe6 0x2751caff1d6715ff 0xfa787fe3fc63fffe 0xffd3c3ff1fe31fff

def z574 : W := mkw 0x9f2840001e528000 0x04f9420000f29400 0xbff860001fffe007 0xcdffc30000ffff00

def z575 : W := mkw 0xaa204860a860aa24 0x0551024305430551 0xe2006063e063f8fc 0xff1003031f031fc7

def z576 : W := mkw 0x145d9703050301c2 0x28a2ecb81828180e 0xdc7f9f83000300f0 0x5ee3fcfc18001807

def z577 : W := mkw 0x0083a18961897068 0x00041d0c4b0c4b83 0xe407e383e383f8fd 0x7f203f1c1f1c1fc7

def z578 : W := mkw 0x7f009af43bfd7e69 0x03f804d7a1dfebf3 0x7f801ffc1fffffe7 0xfbfc00ffe0ffffff

def z579 : W := mkw 0x5444120012000402 0x2aa2209000900020 0x0000000000000000 0x0000000000000000

def z580 : W := mkw 0x0001010960002068 0x000008084b000103 0x00000003e00000f8 0x100000001f000007

def z581 : W := mkw 0x1fe77b59c0000000 0x70ff3bdace000000 0x0787e3fce0000008 0x003c3f1fe7000000

def z582 : W := mkw 0x1fe7731940000000 0x70ff3b98ca000000 0x9fffe39c00000000 0x0cffff1ce0000000

def z583 : W := mkw 0x1f0000001a500000 0x00f8000000d28000 0x180000001c000002 0x00c0000000e00000

def z584 : W := mkw 0xaafeec62ad6beba4 0x9d57f763156b5f5d 0xfa7ffc63fc63fffe 0xffd3ffe31fe31fff

def z585 : W := mkw 0x4000008012801400 0x02000004009400a0 0x200000001f801f07 0x2100000000fc00f8

def z586 : W := mkw 0x9fee60001e528000 0x9cff730000f29400 0x9fffe0001c000002 0x0cffff0000e00000

def z587 : W := mkw 0x405d9783058315c2 0x2a02ecbc182c18ae 0xc07f9f8300031ff0 0x7603fcfc180018ff

def z588 : W := mkw 0x545d97a737af7dea 0x2aa2ecbd39bd7bef 0xfc7f9f831ffffff7 0xffe3fcfc18ffffff

def z589 : W := mkw 0x008321ad60a43868 0x0004190d6b0521c3 0xc787e3ffe00018f8 0x3e3c3f1fff0000c7

def z590 : W := mkw 0x8028400004028000 0x0401420000201400 0x807860000003e000 0x4403c30000001f00

def z591 : W := mkw 0x9feee0a43ffff868 0x9cff770521ffffc3 0xbfffe0001ffff8e7 0xfdffff0000ffffc7

def z592 : W := mkw 0xaa20484088408204 0x0551024204420410 0x0000000000000000 0x0000000000000000

def z593 : W := mkw 0x0083a18d418d5048 0x00041d0c6a0c6a82 0xe587839f039f18f5 0x7f2c3c1cf81cf8c7

def z594 : W := mkw 0x15c7b39d418d5048 0x70ae3d9cea0c6a82 0x0587839c039c0001 0x002c3c1ce01ce000

def z595 : W := mkw 0x60001a5000000601 0x030000d280000030 0x00001c0000000700 0x000000e000000038

def z596 : W := mkw 0xdf7dd7831fd395c2 0xbefbeebc18fe9cae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z597 : W := mkw 0xabba6c7aec62aba4 0x555dd363d763155d 0xfbf87c7ffc63fffe 0xffdfc3e3ffe31fff

def z598 : W := mkw 0x0083212960202820 0x000419094b010141 0xe787e3ffe063f8fc 0xff3c3f1fff031fc7

def z599 : W := mkw 0xaa284860ac62aa24 0x0551424305631551 0xba786060fc63e00e 0xcdd3c30307e31f00

def z600 : W := mkw 0x00e6600000000000 0x1007330000000000 0x807fe00000000000 0x0403ff0000000000

def z601 : W := mkw 0x00000858c0000000 0x40000042c6000000 0x0000007ce0000008 0x00000003e7000000

def z602 : W := mkw 0xbffe6c62ac62aba4 0x15fff3631563155d 0xfffffc63fc63fffe 0xffffffe31fe31fff

def z603 : W := mkw 0x6a001af408e41e01 0x035000d7a04720f0 0x7a001ffc1c601f06 0xabd000ffe0e300f8

def z604 : W := mkw 0x0001010940000000 0x000008084a000000 0x400003ffe0000018 0x0200001fff000000

def z605 : W := mkw 0xffbbffffffffffed 0x07fddfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0xffeefa501f5bc601 0x9fff77d280fade30 0xbffffc001fffe707 0xcdffffe000ffff38

def z607 : W := mkw 0x5418168216821580 0x02a0c0b410b410ac 0xfc781f831f831ff7 0x7fe3c0fc18fc18ff

def z608 : W := mkw 0x0a315f5bc0000000 0x60518afade000000 0xda787fffe0000018 0x0ed3c3ffff000000

def z609 : W := mkw 0x55c7b39953811442 0x7aae3d9cca9c08a2 0x0587839c03800001 0x002c3c1ce01c0000

def z610 : W := mkw 0x5f0012801ad01400 0x02f8009400d680a0 0x7f801f801ffc1f07 0xabfc00fc00ffe0f8

def z611 : W := mkw 0x7f459bf51bf51e43 0x2bfa2cdfa8dfa8f2 0x7f879ffc1ffc1f07 0xabfc3cffe0ffe0f8

def z612 : W := mkw 0x7fc73bfd5af41e01 0x73fe39dfead7a0f0 0x7f879ffc1ffc1f07 0xabfc3cffe0ffe0f8

def z613 : W := mkw 0x55c6b294139d5401 0x9aae3594a09ceaa0 0x0587839c039c0001 0x002c3c1ce01ce000

def z614 : W := mkw 0x1f745e5280000000 0x70fba2f294000000 0x5ff81ffc00000000 0x0affc0ffe0000000

def z615 : W := mkw 0xfffffffbffe3bfe6 0x7fffffffdfff1dff 0xffffffffffe3ffff 0xffffffffffff1fff

def z616 : W := mkw 0xe00880a03fe3bfe6 0x0f00440501ff1dff 0x200000001fe3ffe7 0xf100000000ff1fff

def z617 : W := mkw 0x0001010100000000 0x0000080808000000 0xc407838300000010 0x0e203c1c18000000

def z618 : W := mkw 0x80efe109650be068 0x9c077f084b285f03 0x807fe003e003e0f8 0x5403ff001f001f07

def z619 : W := mkw 0x7e001ae01ae01e00 0x03f000d700d700f0 0x7e001fe01fe01f07 0xabf000ff00ff00f8

def z620 : W := mkw 0x0083a1ad41ad5848 0x00041d0d6a0d6ac2 0x678783fc03fc1805 0xab3c3c1fe01fe0c0

def z621 : W := mkw 0x544d9381178315c2 0x2aa26c9c08bc18ae 0x240783801f831fe7 0x71203c1c00fc18ff

def z622 : W := mkw 0x2b82287c687c6a29 0x015c1143e343e351 0x0380607ce07ce008 0x801c0303e703e700

def z623 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0x1dff9f9c00000000 0x00effcfce0000000

def z624 : W := mkw 0x000080a421ad7868 0x00000405210d6bc3 0x678003fc03fff8e5 0xfb3c001fe01fffc7

def z625 : W := mkw 0x7f111fffdaf41e01 0x63f888fffed7a0f0 0x7f801ffffffc1f1f 0xabfc00ffffffe0f8

def z626 : W := mkw 0xff089af41fffde01 0x8ff844d7a0fffef0 0x7f801ffc1fffff07 0xebfc00ffe0fffff8

def z627 : W := mkw 0x95cea0001f5bc000 0x9cae750000fade00 0x258780001fffe007 0xc12c3c0000ffff00

def z628 : W := mkw 0xd45d97831fdbd5c2 0xaea2ecbc18fedeae 0xfc7f9f831ffffff7 0xffe3fcfc18ffffff

def z629 : W := mkw 0xaa304c62a860aba4 0x055182631543055d 0x42007c63e060fff8 0xb21003e31f0307ff

def z630 : W := mkw 0x1f83a1ad7bfd7868 0x00fc1d0d6bdfebc3 0xff87e3fffffff8ff 0xfffc3f1fffffffc7

def z631 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0000003000318f4 0x7f000000180018c7

def z632 : W := mkw 0x000181ad61ad7868 0x00000c0d6b0d6bc3 0x600003ffe3fff8fd 0xf300001fff1fffc7

def z633 : W := mkw 0x80fee402a50be1a4 0x9c07f72015285f0d 0x807fe003e003e0f8 0x5403ff001f001f07

def z634 : W := mkw 0x7ff7fffffbfd7e69 0x73ffbfffffdfebf3 0xffffffffffffffff 0xffffffffffffffff

def z635 : W := mkw 0x0a304c62a0202820 0x0051826315010141 0xfa787c63e063f8fc 0xffd3c3e31f031fc7

def z636 : W := mkw 0x7fffffffdff71fc3 0x7bfffffffeffb8fe 0xffffffffffff1fff 0xfffffffffffff8ff

def z637 : W := mkw 0x8baa60000c5ac000 0x945d53000062d600 0xbbf860001c7fe006 0xcddfc30000e3ff00

def z638 : W := mkw 0x54559783138115c2 0x2aa2acbc189c08ae 0x44079f8303801ff1 0x32203cfc181c00ff

def z639 : W := mkw 0x8ba2602c687ce828 0x945d13016343e741 0x0380607ce07ce008 0x801c0303e703e700

def z640 : W := mkw 0x000181a521ad7868 0x00000c0d290d6bc3 0xe407838303fff8f5 0xff203c1c181fffc7

def z641 : W := mkw 0x4093b7af61ad7dea 0x22049dbd7b0d6bef 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z642 : W := mkw 0x60101ef6a0a43fa5 0x030080f7b50521fd 0x40001fffe0001ff8 0x320000ffff0000ff

def z643 : W := mkw 0xff081af43ef6bfa5 0x07f840d7a1f7b5fd 0x7f801ffc1fffffe7 0xfbfc00ffe0ffffff

def z644 : W := mkw 0x000181a121a13860 0x00000c0d090d09c3 0xe607e3e3e3e3f8fd 0xff303f1f1f1f1fc7

def z645 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0x1a787c60fc60e70a 0x80d3c3e307e30738

def z646 : W := mkw 0x545d97a717a71dc2 0x2aa2ecbd38bd38ee 0xffff9fff1fff1ff7 0xfffffcfff8fff8ff

def z647 : W := mkw 0x800800002402a1a4 0x040040000120150d 0x000000000003e0e0 0x5000000000001f07

def z648 : W := mkw 0x5401938113811440 0x02a00c9c089c08a2 0xfc079f831f831ff7 0x7fe03cfc18fc18ff

def z649 : W := mkw 0x5ff77fdbc08015c2 0x72ffbbfede0400ae 0xdfffffffe0001ff8 0x3effffffff0000ff

def z650 : W := mkw 0xa0384c62a422aba4 0x0501c2631521155d 0xc0787c63e003fff8 0x7603c3e31f001fff

def z651 : W := mkw 0x600000a41af41e01 0x0300000520d7a0f0 0x678003fc1ffc1f07 0xab3c001fe0ffe0f8

def z652 : W := mkw 0x9feee02c7f7fe828 0x9cff770163fbff41 0xbfffe07cffffe00f 0xcdffff03e7ffff00

def z653 : W := mkw 0x8ba2e0000959c000 0x945d1700004ace00 0xa787e00003ffe005 0xcd3c3f00001fff00

def z654 : W := mkw 0xaa284860ac62aba4 0x055142430563155d 0x22006060fc63ffee 0xf110030307e31fff

def z655 : W := mkw 0x7f001af400a41e01 0x03f800d7a00520f0 0x5f801ffc00001f00 0x2afc00ffe00000f8

def z656 : W := mkw 0x0083a12961296868 0x00041d094b094b43 0xe207e063e063f8fc 0xff103f031f031fc7

def z657 : W := mkw 0x0008800017030000 0x0800440000b81800 0x200000001f830007 0x4100000000fc1800

def z658 : W := mkw 0x9feee000050bc000 0x9cff770000285e00 0x9fffe0000003e000 0x4cffff0000001f00

def z659 : W := mkw 0x000181a501a51840 0x00000c0d280d28c2 0xe78783ff03ff18f5 0xff3c3c1ff81ff8c7

def z660 : W := mkw 0xaaff6d6bec62aba4 0x7557fb6b5f63155d 0xfa7ffc63fc63fffe 0xffd3ffe31fe31fff

def z661 : W := mkw 0x0ba2687ce02c6828 0x505d1343e7016341 0x0380607ce07ce008 0x801c0303e703e700

def z662 : W := mkw 0x1ff7ffdbc1811040 0x70ffbffede0c0882 0xffffffffe38318fd 0x7fffffffff1c18c7

def z663 : W := mkw 0xbffeec429f5bc384 0x9dfff76214fade1c 0xbffffc001fffe707 0xcdffffe000ffff38

def z664 : W := mkw 0xaa39cde3ade3bbe4 0x0551ce6f1d6f1ddf 0xfe7fffe3ffe3ffff 0xfff3ffff1fff1fff

def z665 : W := mkw 0x1f0000a41af41800 0x00f8000520d7a0c0 0x7f8003fc1ffc1807 0xabfc001fe0ffe0c0

def z666 : W := mkw 0x0008000004020000 0x0000400000201000 0xb87800001c030006 0x4dc3c00000e01800

def z667 : W := mkw 0x9feee0203f7be820 0x9cff770101fbdf41 0xffffe063fffff8ff 0xffffff031fffffc7

def z668 : W := mkw 0x15c7b31953194000 0xf8ae3d98ca98ca00 0x0587839c039c0001 0x002c3c1ce01ce000

def z669 : W := mkw 0xaa38cc62bf7beba4 0x8d51c66315fbdf5d 0xfa787c63ffffffff 0xffd3c3e31fffffff

def z670 : W := mkw 0x000101ad60a43868 0x0000080d6b0521c3 0x678003ffe3fc18fd 0xbb3c001fff1fe0c7

def z671 : W := mkw 0x1fc6a0001b594000 0x98fe350000daca00 0x3f8780001ffc0007 0x89fc3c0000ffe000

def z672 : W := mkw 0x1f745e5280000000 0x70fba2f294000000 0xda787c63e0000018 0x0ed3c3e31f000000

def z673 : W := mkw 0xdf7c56021e528582 0xbefbe2b010f2942c 0x18781c001c000702 0x00c3c0e000e00038

def z674 : W := mkw 0x40098181178315c2 0x0a004c0c08bc18ae 0xe40783831f831ff7 0x7f203c1c18fc18ff

def z675 : W := mkw 0x808aa0001f5bc000 0x8c04550000fade00 0xa787e0001fffe007 0xcd3c3f0000ffff00

def z676 : W := mkw 0x1ff7ffdfc18d5048 0x70ffbffefe0c6a82 0xdfffffffe39c0019 0x0effffffff1ce000

def z677 : W := mkw 0x20111f7be0202ba4 0x610088fbdf01015d 0x40001fffe0001ff8 0x320000ffff0000ff

def z678 : W := mkw 0x20180c62a4222ba4 0x0100c0631521115d 0xf8781c63fc031ffe 0x7fc3c0e31fe018ff

def z679 : W := mkw 0x8a2840202c62a820 0x0451420101631541 0xfa786063fc63f8fe 0xffd3c3031fe31fc7

def z680 : W := mkw 0x00933f5bc0000000 0x600499fade000000 0xc787ffffe0000018 0x0e3c3fffff000000

def z681 : W := mkw 0x740012a41af41e01 0x03a0009520d7a0f0 0x7c001f801ffc1f07 0xabe000fc00ffe0f8

def z682 : W := mkw 0x8ba26858c858c000 0xd45d1342c642c600 0x0380607ce07ce008 0x801c0303e703e700

def z683 : W := mkw 0x1fe6e00013194000 0x98ff37000098ca00 0x9fffe000039c0001 0x0cffff00001ce000

def z684 : W := mkw 0x0055050300000000 0x2002a82818000000 0x807f800300000010 0x0403fc0018000000

def z685 : W := mkw 0x2000002408740a01 0x010000012043a050 0x00000000007c0000 0x800000000003e000

def z686 : W := mkw 0x7f745e529a500601 0x73fba2f294d28030 0x18781c001c000702 0x00c3c0e000e00038

def z687 : W := mkw 0xbf384c62be72aba4 0x05f9c26315f3955d 0xfff87c63ffffffff 0xffffc3e31fffffff

def z688 : W := mkw 0x5ff77fdfd2941401 0x72ffbbfefe94a0a0 0xdfffffffe39c0019 0x0effffffff1ce000

def z689 : W := mkw 0x807dc503a503a1e6 0x2c03ee281d281d0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z690 : W := mkw 0x2a83a9ed69ed7a68 0x01541d4f6b4f6bd3 0xff87ffffffffffff 0xfffc3fffffffffff

def z691 : W := mkw 0xff285af41ef69e01 0x07f942d7a0f7b4f0 0xfff87ffc1fffff07 0xefffc3ffe0fffff8

def z692 : W := mkw 0xff385ef69ef69f85 0x07f9c2f7b4f7b4fc 0x7ff81ffc1ffc1f07 0xabffc0ffe0ffe0f8

def z693 : W := mkw 0x8a3844020c428180 0x0451c2201062140c 0xfa787c031c63fff6 0xffd3c3e018e31fff

def z694 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0x1dff80001f9c0003 0x00effc0000fce000

def z695 : W := mkw 0x0bb37f5bc0000000 0x705d9bfade000000 0x43807fffe0000018 0x021c03ffff000000

def z696 : W := mkw 0x8a20400008408000 0x0451020000420400 0x020060000060e000 0x8010030000030700

def z697 : W := mkw 0x1500121000000000 0x00a8009080000000 0x0580039c00000000 0x002c001ce0000000

def z698 : W := mkw 0x40199783178315c2 0x2a00ccbc18bc18ae 0x60001f831f831ff7 0x730000fc18fc18ff

def z699 : W := mkw 0x3ff77f7fc8740a01 0x71ffbbfbfe43a050 0xdfffffffe07c0018 0x8effffffff03e000

def z700 : W := mkw 0x7f111ff71af41fc3 0x23f888ffb8d7a0fe 0x7f801fff1ffc1ff7 0xbbfc00fff8ffe0ff

def z701 : W := mkw 0x9ffee4021f5bc180 0x9cfff72010fade0c 0xfffffc031ffffff7 0xffffffe018ffffff

def z702 : W := mkw 0x1ff7ff5bd3194000 0xf8ffbffade98ca00 0xdfffffffe39c0019 0x0effffffff1ce000

def z703 : W := mkw 0x9ffffffffffff868 0xfcffffffffffffc3 0xfffffffffffff8ff 0xffffffffffffffc7

def z704 : W := mkw 0x600000a400a41e01 0x03000005200520f0 0x0000000000001f00 0x20000000000000f8

def z705 : W := mkw 0x80ffe503050bc1c2 0xbc07ff2818285e0e 0x807fe0030003e0f0 0x5403ff0018001f07

def z706 : W := mkw 0xd4fff783178bd5c2 0xbea7ffbc18bc5eae 0xfc7fff831f83fff7 0x7fe3fffc18fc1fff

def z707 : W := mkw 0x80ffe50be50be1ec 0x7407ff285f285f0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z708 : W := mkw 0x15cea000171b4000 0x98ae750000b8da00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z709 : W := mkw 0x1f755f5bc0000000 0x70fbaafade000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z710 : W := mkw 0x00d7250b40000000 0x2006b9285a000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z711 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xfe7fffe3ff831fff 0x7ff3ffff1ffc18ff

def z712 : W := mkw 0x5455978313811440 0x22a2acbc189c08a2 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z713 : W := mkw 0x94cea0001f5bc000 0x8ca6750000fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z714 : W := mkw 0x9f6d41ad7ef6b868 0x9cfb6a0d6bf7b5c3 0x587803fffc0018fa 0x32c3c01fffe000c7

def z715 : W := mkw 0x545d979b578315c2 0x6aa2ecbcdabc18ae 0xfc7f9f9f1f831ff7 0x7fe3fcfcf8fc18ff

def z716 : W := mkw 0x001105af60a439ea 0x2000882d7b0521cf 0x400003ffe00018f8 0x3200001fff0000c7

def z717 : W := mkw 0x7f441af41af41e01 0x73fa20d7a0d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z718 : W := mkw 0xbfeee8501f5bc201 0x9dff774280fade10 0xbfffe0001fffe007 0xcdffff0000ffff00

def z719 : W := mkw 0x1ff7770b40000000 0x30ffbbb85a000000 0xdfffffffe0000018 0x0effffffff000000

def z720 : W := mkw 0xdfeef2101f5bc401 0x9eff779080fade20 0xbfffe0001fffe007 0xcdffff0000ffff00

def z721 : W := mkw 0x545d978bd78315c2 0x6aa2ecbc5ebc18ae 0xfc7f9f83ff831fff 0x7fe3fcfc1ffc18ff

def z722 : W := mkw 0x9feee000050bc000 0x9cff770000285e00 0xbfffe00003ffe005 0xcdffff00001fff00

def z723 : W := mkw 0xe0eefaf405afde01 0x9f0777d7a02d7ef0 0xc07ffffc0003ff00 0x6603ffffe0001ff8

def z724 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xffff9fff1f831ff7 0x7ffffcfff8fc18ff

def z725 : W := mkw 0xaba2687ce87cea2d 0x055d1343e743e751 0x0380607ce07ce008 0x801c0303e703e700

def z726 : W := mkw 0x555d9783179315c2 0xbaaaecbc18bc98ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z727 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0xb8787c03fc63fffe 0xf5c3c3e01fe31fff

def z728 : W := mkw 0x1f74def6a1ad7868 0x70fba6f7b50d6bc3 0x38781c0003fff8e5 0xf1c3c0e0001fffc7

def z729 : W := mkw 0x00ffe50be50b61ea 0x7807ff285f285b0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z730 : W := mkw 0x7f001ad41ad41601 0x03f800d6a0d6a0b0 0x7d801f9c1f9c1f07 0x2bec00fce0fce0f8

def z731 : W := mkw 0x80199f5bdf5bc000 0xec00ccfadefade00 0x60001fffffffe01f 0xc30000ffffffff00

def z732 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0xd8787c63fc03fffa 0x76c3c3e31fe01fff

def z733 : W := mkw 0x9feee0001f5bc180 0x9cff770000fade0c 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z734 : W := mkw 0xfe65dbe1bbe1be66 0x2ff32edf0ddf0df3 0x0607e3e0e3e0e009 0x80303f1f071f0700

def z735 : W := mkw 0x7f001af43af43e69 0x03f800d7a1d7a1f3 0x7f801ffc1ffc1fe7 0xbbfc00ffe0ffe0ff

def z736 : W := mkw 0x5500129412941401 0x02a80094a094a0a0 0x1d801f9c1f9c0703 0x00ec00fce0fce038

def z737 : W := mkw 0x1ff77f5bda500000 0x70ffbbfaded28000 0xdffffffffc00001a 0x0effffffffe00000

def z738 : W := mkw 0xff7c5e529e528785 0x77fbe2f294f2943c 0x18781c001c000702 0x00c3c0e000e00038

def z739 : W := mkw 0x1fe7731940000000 0x70ff3b98ca000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z740 : W := mkw 0xcbb3778308d8d5c2 0xb65d9bbc1846c6ae 0x43807f83007cfff0 0xb21c03fc1803e7ff

def z741 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xb87fe0001fffe007 0xc5c3ff0000ffff00

def z742 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x3d801f9c1ffc1f07 0xa1ec00fce0ffe0f8

def z743 : W := mkw 0x1ff77f5bd2100000 0xf8ffbbfade908000 0xdfffffffe0000018 0x0effffffff000000

def z744 : W := mkw 0x4baae8d8d78315c2 0x5a5d5746c6bc18ae 0x2380607cff831fef 0x711c0303e7fc18ff

def z745 : W := mkw 0x2b5d8d770d770bc3 0x295aec6bb86bb85e 0x83ff807f007f00f0 0xd41ffc03f803f807

def z746 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xd87fffffe0000018 0x06c3ffffff000000

def z747 : W := mkw 0x2a83a96969696a68 0x01541d4b4b4b4b53 0xfa07fc63fc63fffe 0xffd03fe31fe31fff

def z748 : W := mkw 0x545d178316821580 0x22a2e8bc18b410ac 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z749 : W := mkw 0x9fee60001e528000 0x14ff730000f29400 0xbfffe0001fffe007 0xcdffff0000ffff00

def z750 : W := mkw 0xff7c5e529e528787 0x2ffbe2f294f2943c 0x18781c001c000702 0x00c3c0e000e00038

def z751 : W := mkw 0x0093250b40000000 0x000499285a000000 0xdfffffffe0000018 0x0effffffff000000

def z752 : W := mkw 0x35d6ac62b3396ba4 0x99aeb5631599cb5d 0x45879c63e39c1ff9 0x322c3ce31f1ce0ff

def z753 : W := mkw 0x545d1783168215c2 0x2aa2e8bc18b410ae 0xdc7f9f831c001ff2 0x3ee3fcfc18e000ff

def z754 : W := mkw 0x545d9787178715c2 0x2aa2ecbc38bc38ae 0xfdff9f9f1f9f1ff7 0x7feffcfcf8fcf8ff

def z755 : W := mkw 0x8a384402ac42a1a4 0x0451c2201562150d 0xfa787c03fc63fffe 0xffd3c3e01fe31fff

def z756 : W := mkw 0x60111fffe0a43e69 0x630088ffff0521f3 0x40001fffe0001ff8 0x320000ffff0000ff

def z757 : W := mkw 0x14f7770bc0000000 0x70a7bbb85e000000 0xdfffffffe0000018 0x0effffffff000000

def z758 : W := mkw 0x1fe77b59c0000000 0x70ff3bdace000000 0x9fffe3fce0000008 0x0cffff1fe7000000

def z759 : W := mkw 0x9feee0185f5bc000 0xdcff7700c2fade00 0xbfffe01c1fffe007 0xcdffff00e0ffff00

def z760 : W := mkw 0x0019050304020180 0x0000c8281820100c 0xfc7f9f831c031ff6 0x7fe3fcfc18e018ff

def z761 : W := mkw 0x9feee8501f5bc000 0x9cff774280fade00 0xbfffe07c1fffe007 0xcdffff03e0ffff00

def z762 : W := mkw 0x9fe660001a58c000 0x94ff330000d2c600 0xbfffe0001ffce007 0x8dffff0000ffe700

def z763 : W := mkw 0x9ff77f5bc008c000 0xf4ffbbfade004600 0xdfffffffe000e018 0x0effffffff000700

def z764 : W := mkw 0x600880a43fff7feb 0x0b00440521fffbff 0x200000001fffffe7 0xf100000000ffffff

def z765 : W := mkw 0x9eeee0001f4bc000 0x0cf7770000fa5e00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z766 : W := mkw 0x8baae0000d5bc000 0x945d5700006ade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z767 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xffffffffe3fc001d 0x8fffffffff1fe000

def z768 : W := mkw 0xaa384c66ac76aba5 0x0551c2633563b55d 0xfa787c63fc7ffffe 0xffd3c3e31fe3ffff

def z769 : W := mkw 0x54c7b3895389544a 0x2aa63d9c4a9c4aa2 0x0407838003800001 0x00203c1c001c0000

def z770 : W := mkw 0x145d9703050301c2 0x28a2ecb81828180e 0xfc7f9f831c031ff6 0x7fe3fcfc18e018ff

def z771 : W := mkw 0x7ff77f5bda500601 0x73ffbbfaded28030 0xfffffffffffc071f 0x8fffffffffffe038

def z772 : W := mkw 0x7f83bb597b596669 0x03fc1ddacbdacb33 0x9807fc03fc03e7fa 0x54c03fe01fe01f3f

def z773 : W := mkw 0x14f77f5bc0000000 0x70a7bbfade000000 0xdc7fffffe0000018 0x0ee3ffffff000000

def z774 : W := mkw 0xd5385696b696b5a5 0x06a9c2b4b5b4b5ad 0x85f8639fe39fe0f9 0x542fc31cff1cff07

def z775 : W := mkw 0x55c7b39d538d544a 0x7aae3d9cea9c6aa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z776 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0xfff87c63ffffffff 0xffffc3e31fffffff

def z777 : W := mkw 0x9feee8509f5bc000 0xdcff774284fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z778 : W := mkw 0xbfeee8401f5bc200 0x9dff774200fade10 0xbffffc001fffe707 0xcdffffe000ffff38

def z779 : W := mkw 0x545c960217030582 0x2aa2e4b010b8182c 0xfc7f9c031f831ff7 0x7fe3fce018fc18ff

def z780 : W := mkw 0x1ff67e5280000000 0x10ffb3f294000000 0xdfffffffe0000018 0x0effffffff000000

def z781 : W := mkw 0x40111fffe0a43dea 0x620088ffff0521ef 0x40001fffe0001ff8 0x320000ffff0000ff

def z782 : W := mkw 0x401117a720a43dea 0x220088bd390521ef 0x40001f8300001ff0 0x320000fc180000ff

def z783 : W := mkw 0x54de362e762e6daa 0x2aa6f1b173b1736d 0x1bf87c7cfc7ce70a 0x80dfc3e3e7e3e738

def z784 : W := mkw 0x60111fffe0a43fed 0x030088ffff0521ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z785 : W := mkw 0x8a3844222c62a9a0 0x0451c2211163154d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z786 : W := mkw 0x95cea0001f5bc000 0x9cae750000fade00 0xbdff80001fffe007 0xcdeffc0000ffff00

def z787 : W := mkw 0x545d170316020582 0x2aa2e8b818b0102c 0xfc7f9f831c031ff6 0x7fe3fcfc18e018ff

def z788 : W := mkw 0x60111fff60a43feb 0x230088fffb0521ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z789 : W := mkw 0xa0384422ac62aba4 0x0501c2211563155d 0xf8787c03fc63fffe 0xffc3c3e01fe31fff

def z790 : W := mkw 0x60f765afdaf41e01 0x7307bb2d7ed7a0f0 0xa07fe003fffc1f1f 0xa503ff001fffe0f8

def z791 : W := mkw 0xab384c72ac62aba4 0x5559c2639563155d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z792 : W := mkw 0xdf7c5e529e528582 0xfefbe2f294f2942c 0x18781c001c000702 0x00c3c0e000e00038

def z793 : W := mkw 0x1ff77f5bc0184000 0xf0ffbbfade00c200 0xdfffffffe01c0018 0x0effffffff00e000

def z794 : W := mkw 0x0082a0a421ad7820 0x00041505210d6bc1 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z795 : W := mkw 0x1feee000170b4000 0x18ff770000b85a00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z796 : W := mkw 0x145d8583178311c0 0x08a2ec2c18bc188e 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z797 : W := mkw 0xff7c5e529e528785 0x9ffbe2f294f2943c 0x18781c001c000702 0x00c3c0e000e00038

def z798 : W := mkw 0x80eee0001f5bc000 0x9c07770000fade00 0xa7ffe0001fffe007 0xcd3fff0000ffff00

def z799 : W := mkw 0x9ff77f5bc8508000 0xf4ffbbfade428400 0xdfffffffe0000018 0x0effffffff000000

def z800 : W := mkw 0x7e001ae41ae41e00 0x03f000d720d720f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z801 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0x8787e3ffe3ffe0f9 0xd43c3f1fff1fff07

def z802 : W := mkw 0x5f001af412a41c00 0x02f800d7a09520e0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z803 : W := mkw 0x3ff77f5bc8500201 0x71ffbbfade428010 0xdfffffffe0000018 0x0effffffff000000

def z804 : W := mkw 0x1ff77f5bd2000000 0x70ffbbfade900000 0xffffffffff80001f 0x0ffffffffffc0000

def z805 : W := mkw 0x0af77f5bc0000000 0x7057bbfade000000 0xda7fffffe0000018 0x0ed3ffffff000000

def z806 : W := mkw 0x1fe77b5940000000 0x10ff3bdaca000000 0xdfffffffe0000018 0x0effffffff000000

def z807 : W := mkw 0x9e6cc0001f5bc000 0x8cf3660000fade00 0xbe7fe0001fffe007 0xcdf3ff0000ffff00

def z808 : W := mkw 0x7f205af41af41e01 0x03f902d7a0d7a0f0 0xfff87ffc1ffc1f07 0xafffc3ffe0ffe0f8

def z809 : W := mkw 0x9feefa58df5bc000 0xdcff77d2c6fade00 0xfffffffcffffe00f 0xcfffffffe7ffff00

def z810 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xfffffc001fffff07 0xefffffe000fffff8

def z811 : W := mkw 0x1ff77f5bc8400000 0x70ffbbfade420000 0xfffffffffc60001e 0x8fffffffffe30000

def z812 : W := mkw 0x0aa2e00001094000 0x0055170000084a00 0xbfffe00003ffe005 0xcdffff00001fff00

def z813 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0x1fffe0001ffce003 0x80ffff0000ffe700

def z814 : W := mkw 0xa00880a43ffffbec 0x8d00440521ffffdf 0x200000001fffffe7 0xf100000000ffffff

def z815 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xfffffffffc001f1e 0x2fffffffffe000f8

def z816 : W := mkw 0x00551f5bc0000000 0x6002a8fade000000 0xc07f9fffe0000018 0x0603fcffff000000

def z817 : W := mkw 0x9feee0085f5bc000 0x9cff770042fade00 0xbfffe07cffffe00f 0xcdffff03e7ffff00

def z818 : W := mkw 0x545c9682178315c2 0x2aa2e4b410bc18ae 0xbc7f9c001f831fe7 0x7de3fce000fc18ff

def z819 : W := mkw 0x55c7b39953995442 0xfaae3d9cca9ccaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z820 : W := mkw 0x60001af41af41e01 0x030000d7a0d7a0f0 0x67801ffc1ffc1f07 0xab3c00ffe0ffe0f8

def z821 : W := mkw 0x54199783178315c0 0x02a0ccbc18bc18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z822 : W := mkw 0x14c7210940000000 0x00a639084a000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z823 : W := mkw 0x2ba2687ce87c6a29 0x515d1343e743e351 0x0380607ce07ce008 0x801c0303e703e700

def z824 : W := mkw 0x144c8000170b4000 0x08a2640000b85a00 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z825 : W := mkw 0xffeefa501f5bc601 0x9fff77d280fade30 0xfffffffc1fffe707 0xcfffffffe0ffff38

def z826 : W := mkw 0xe00880a43ff7bfe7 0x0f00440521ffbdff 0x200000001fffffe7 0xf100000000ffffff

def z827 : W := mkw 0xff205af41af49e01 0x07f902d7a0d7a4f0 0x7f807ffc1ffcff07 0xabfc03ffe0ffe7f8

def z828 : W := mkw 0x9feefa501f5bc000 0x9cff77d280fade00 0xbffffc001fffe007 0xcdffffe000ffff00

def z829 : W := mkw 0xab384c72ac62aba4 0x0559c2639563155d 0xfbf87c7ffc63fffe 0xffdfc3e3ffe31fff

def z830 : W := mkw 0x009ba50b650b61e8 0x0004dd285b285b0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z831 : W := mkw 0x54551783128015c2 0x22a2a8bc189400ae 0xfc7f9f831f801ff7 0x3fe3fcfc18fc00ff

def z832 : W := mkw 0x80384422a422a9a4 0x0401c2211521154d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z833 : W := mkw 0xbff77f5bc8408204 0x75ffbbfade420410 0xdfffffffe0000018 0x0effffffff000000

def z834 : W := mkw 0xdfeef2001f5bc402 0xbeff779000fade20 0xbfffe0001fffe007 0xcdffff0000ffff00

def z835 : W := mkw 0x544d938117831440 0x0aa26c9c08bc18a2 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z836 : W := mkw 0x7f441af41af41e01 0x03fa20d7a0d7a0f0 0xffff9ffc1ffc1f07 0xaffffcffe0ffe0f8

def z837 : W := mkw 0x9feee008df5bc000 0xdcff770046fade00 0xbfffe000ffffe00f 0xcdffff0007ffff00

def z838 : W := mkw 0x0083a10961096068 0x00041d084b084b03 0xe787e3ffe3ffe0fd 0xdf3c3f1fff1fff07

def z839 : W := mkw 0x8aaae0001f5bc000 0x8c55570000fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z840 : W := mkw 0xff205af49af49e05 0x07f902d7a4d7a4f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z841 : W := mkw 0x00cea000050b4000 0x0806750000285a00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z842 : W := mkw 0x00e7610940000000 0x10073b084a000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z843 : W := mkw 0x1fe6e0001b594000 0x10ff370000daca00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z844 : W := mkw 0x8beee0001f5bc000 0x9c5f770000fade00 0xa3ffe0001fffe007 0xc51fff0000ffff00

def z845 : W := mkw 0x145d970317030180 0x28a2ecb818b8180c 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z846 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0x87ffe00003ffe001 0xc43fff00001fff00

def z847 : W := mkw 0x1f551f5bc0000000 0x60faa8fade000000 0xdfff9fffe0000018 0x0efffcffff000000

def z848 : W := mkw 0x545d978f578715ca 0x2aa2ecbc7abc38ae 0xfc7f9f9f1f831ff7 0x7fe3fcfcf8fc18ff

def z849 : W := mkw 0xd45d9783178bd5c2 0xaea2ecbc18bc5eae 0xfc7f9f831f83fff7 0x7fe3fcfc18fc1fff

def z850 : W := mkw 0x008aa000050b4000 0x0004550000285a00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z851 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0x3dff80001fffe007 0xc1effc0000ffff00

def z852 : W := mkw 0x1fe6e00013194000 0x98ff37000098ca00 0xbfffe00003ffe005 0xcdffff00001fff00

def z853 : W := mkw 0x15d7371b40000000 0x70aeb9b8da000000 0xdfffffffe0000018 0x0effffffff000000

def z854 : W := mkw 0x40199783058315c2 0x2200ccbc182c18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z855 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xb87f9c031f831ff7 0x75c3fce018fc18ff

def z856 : W := mkw 0x00110defe0a43868 0x0000886f7f0521c3 0x40001fffe00018f8 0x320000ffff0000c7

def z857 : W := mkw 0x15f77f5bc0000000 0x70afbbfade000000 0xc5ffffffe0000018 0x062fffffff000000

def z858 : W := mkw 0x1ff77f5bd2100000 0x70ffbbfade908000 0xdfffffffe39c0019 0x0effffffff1ce000

def z859 : W := mkw 0x80eee000050bc000 0x9c07770000285e00 0xa07fe00003ffe005 0xc503ff00001fff00

def z860 : W := mkw 0x80ffe50be50be1ec 0x9c07ff285f285f0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z861 : W := mkw 0x5f001ad412941401 0x02f800d6a094a0a0 0x7f801ffc1f9c1f07 0x2bfc00ffe0fce0f8

def z862 : W := mkw 0x544c9280178315c2 0x0aa2649400bc18ae 0xfc7f9f801f831fe7 0x7fe3fcfc00fc18ff

def z863 : W := mkw 0x1ff77f5bc8500000 0x70ffbbfade428000 0xdfffffffe07c0018 0x8effffffff03e000

def z864 : W := mkw 0x7f001af43af43e21 0x03f800d7a1d7a1f1 0x7f801ffc1fffffe7 0xfbfc00ffe0ffffff

def z865 : W := mkw 0x80ffe50b650be1ea 0xbc07ff285b285f0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z866 : W := mkw 0x545d9703170305c2 0x2aa2ecb818b8182e 0xf87f9c031c031ff6 0x7fc3fce018e018ff

def z867 : W := mkw 0x803844a6a4a6b9a4 0x0401c225352535cd 0xe7f863ffe3fff8fd 0xff3fc31fff1fffc7

def z868 : W := mkw 0x7f441af41af41e01 0x9bfa20d7a0d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z869 : W := mkw 0x545c8482178315c2 0x0aa2e42410bc18ae 0xfc7f9c031f831ff7 0x7fe3fce018fc18ff

def z870 : W := mkw 0x7f645af41af41e01 0x13fb22d7a0d7a0f0 0x7ff81ffc1ffc1f07 0xabffc0ffe0ffe0f8

def z871 : W := mkw 0x0bf76d5bc0000000 0x705fbb6ade000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z872 : W := mkw 0x1fb37f5bc0000000 0x00fd9bfade000000 0xdfffffffe0000018 0x0effffffff000000

def z873 : W := mkw 0xaabbedcfcdcfd3cc 0x0555df6e7e6e7e9e 0x1dff9f9c1f9c0703 0x00effcfce0fce038

def z874 : W := mkw 0x6b001af41af41e01 0x035800d7a0d7a0f0 0x63801ffc1ffc1f07 0xa31c00ffe0ffe0f8

def z875 : W := mkw 0x5f0012941ad41401 0x02f80094a0d6a0a0 0x7f801f9c1ffc1f07 0xabfc00fce0ffe0f8

def z876 : W := mkw 0x545d9787178f55ca 0x2aa2ecbc38bc7aae 0xfc7f9f831f9f1ff7 0x7fe3fcfc18fcf8ff

def z877 : W := mkw 0x1fd73f5b40000000 0x20feb9fada000000 0xdfffffffe0000018 0x0effffffff000000

def z878 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xd87f9f831c031ff2 0x76c3fcfc18e018ff

def z879 : W := mkw 0xe00880a43fffffed 0x0700440521ffffff 0x200000001fffffe7 0xf100000000ffffff

def z880 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0xff807ffffffc1f1f 0xaffc03ffffffe0f8

def z881 : W := mkw 0x55c7b39d539d5449 0x9aae3d9cea9ceaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z882 : W := mkw 0x60111ff7a0a43fe7 0x230088ffbd0521ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z883 : W := mkw 0xa0384c62a422aba4 0x0501c2631521155d 0xf8787c63fc03fffe 0x7fc3c3e31fe01fff

def z884 : W := mkw 0xaa384c62ac62aba4 0x0551c2631563155d 0xfff87ffffc63fffe 0xffffc3ffffe31fff

def z885 : W := mkw 0x0a384c62a42229a0 0x0051c2631521114d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z886 : W := mkw 0x9f6cc0001f538000 0x0cfb660000fa9c00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z887 : W := mkw 0x9f6cc0001f5bc000 0x9cfb660000fade00 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z888 : W := mkw 0x2a304c62a8602a20 0x0151826315430151 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z889 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0xff807ffc1fffff07 0xeffc03ffe0fffff8

def z890 : W := mkw 0x9fe6e0001b59c000 0x9cff370000dace00 0x9fffe00003fce001 0x8cffff00001fe700

def z891 : W := mkw 0x60111fffe0a43fa5 0x630088ffff0521fd 0x40001fffe0001ff8 0x320000ffff0000ff

def z892 : W := mkw 0x9ff77f5bda58c000 0xf4ffbbfaded2c600 0xfffffffffffce01f 0x8fffffffffffe700

def z893 : W := mkw 0x3ff77f5bc0000384 0x71ffbbfade00001c 0xdfffffffe0000718 0x0effffffff000038

def z894 : W := mkw 0x80ffe50bc50bc1c2 0xfc07ff285e285e0e 0x807fe003e003e0f8 0x5403ff001f001f07

def z895 : W := mkw 0x7ff77f5bc0000601 0x73ffbbfade000030 0xdfffffffe0000718 0x0effffffff000038

def z896 : W := mkw 0x94eee0001f5bc000 0x9ca7770000fade00 0xbc7fe0001fffe007 0xcde3ff0000ffff00

def z897 : W := mkw 0x6083a1ad61ad7e69 0x03041d0d6b0d6bf3 0xe787e3ffe3fffffd 0xff3c3f1fff1fffff

def z898 : W := mkw 0x005c840205030180 0x0802e4201028180c 0xf87f9c031c031ff6 0x7fc3fce018e018ff

def z899 : W := mkw 0x800880a42deff868 0x04004405216f7fc3 0x200000001ffff8e7 0xf100000000ffffc7

def z900 : W := mkw 0x0bb36d5bc0000000 0x505d9b6ade000000 0xdfffffffe0000018 0x0effffffff000000

def z901 : W := mkw 0xff205af4baf4be25 0x07f902d7a5d7a5f1 0xff807fffffffffff 0xfffc03ffffffffff

def z902 : W := mkw 0x9faae0001f5bc000 0x04fd570000fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z903 : W := mkw 0x14d73f5bc0000000 0x60a6b9fade000000 0xdfffffffe0000018 0x0effffffff000000

def z904 : W := mkw 0x8beee0000d5bc000 0x9c5f7700006ade00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z905 : W := mkw 0x00b3650bc0000000 0x00059b285e000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z906 : W := mkw 0xab384c62ac72aba4 0x9559c2631563955d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z907 : W := mkw 0xaaa26868e868ea2c 0x0555134347434751 0x02006060e060e008 0x8010030307030700

def z908 : W := mkw 0xaba2686ce87cea2c 0x955d13436743e751 0x0380607ce07ce008 0x801c0303e703e700

def z909 : W := mkw 0x005d050304020180 0x2002e8281820100c 0xf87f9c031c031ff6 0x7fc3fce018e018ff

def z910 : W := mkw 0xb5cf33396c62aba4 0x75ae7999cb63155d 0x2587839c1c63ffe6 0xf12c3c1ce0e31fff

def z911 : W := mkw 0x9ff77f5bc8408000 0x74ffbbfade420400 0xdfffffffe060e018 0x8effffffff030700

def z912 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xffffe3fc1fffe007 0xcfffff1fe0ffff00

def z913 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xffffe063ffffe01f 0xcfffff031fffff00

def z914 : W := mkw 0x74001af412a41e01 0x03a000d7a09520f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z915 : W := mkw 0x95eee000171bc000 0x9caf770000b8de00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z916 : W := mkw 0x5ff77f5bd2000402 0x7affbbfade900020 0xdfffffffe0000018 0x0effffffff000000

def z917 : W := mkw 0x7f205af49af41e01 0x53f902d7a4d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z918 : W := mkw 0x2a180c622c622ba0 0x0150c0631163115d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z919 : W := mkw 0x1e755f5bc0000000 0x60f3aafade000000 0xde7fffffe0000018 0x0ef3ffffff000000

def z920 : W := mkw 0xab384c72ac72aba5 0x0559c2639563955d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z921 : W := mkw 0xbfeee8409f5bc204 0x9dff774204fade10 0xbfffe0001fffe007 0xcdffff0000ffff00

def z922 : W := mkw 0x00f77f5bc0000000 0x7007bbfade000000 0xc7ffffffe0000018 0x0e3fffffff000000

def z923 : W := mkw 0x000880a425af79ea 0x08004405212d7bcf 0x2000000003fff8e5 0xf1000000001fffc7

def z924 : W := mkw 0x9feee0001f5bc1c2 0x9cff770000fade0e 0xbfffe0001fffe0e7 0xddffff0000ffff07

def z925 : W := mkw 0x3f001a701a700a00 0x01f800d380d38050 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z926 : W := mkw 0x55c7b39d539d5449 0x72ae3d9cea9ceaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z927 : W := mkw 0x60111fefe0a43fee 0x230088ff7f0521ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z928 : W := mkw 0x1455170b40000000 0x20a2a8b85a000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z929 : W := mkw 0xab384c62ac72aba4 0x0559c2631563955d 0xfbf87c63fc7ffffe 0xffdfc3e31fe3ffff

def z930 : W := mkw 0x800880a425aff868 0x8c004405212d7fc3 0x2000000003fff8e5 0xf1000000001fffc7

def z931 : W := mkw 0x3f001af408e41a00 0x01f800d7a04720d0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z932 : W := mkw 0x20180c62a4222ba4 0x0100c0631521115d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z933 : W := mkw 0x1ff77f5bc0084000 0x70ffbbfade004200 0xdfffffffe07ce018 0x8effffffff03e700

def z934 : W := mkw 0x5400128412841400 0x02a00094209420a0 0x7d801f9c1f9c1f07 0x2bec00fce0fce0f8

def z935 : W := mkw 0x8a384c42a402a1a4 0x0451c2621520150d 0xfa787c63fc03fffe 0x7fd3c3e31fe01fff

def z936 : W := mkw 0x545d978b578315c2 0x2aa2ecbc5abc18ae 0xfc7f9fffff831fff 0x7fe3fcfffffc18ff

def z937 : W := mkw 0x9fe6e0000959c000 0x94ff3700004ace00 0xbfffe00003ffe005 0xcdffff00001fff00

def z938 : W := mkw 0xc00880a43ffffdea 0x8e00440521ffffef 0x200000001fffffe7 0xf100000000ffffff

def z939 : W := mkw 0x7f001ad41ad41601 0x03f800d6a0d6a0b0 0x3f801f9c1ffc0707 0x89fc00fce0ffe038

def z940 : W := mkw 0x00dfa50b450b41ca 0x2806fd285a285a0e 0x807f8003000300f0 0x5403fc0018001807

def z941 : W := mkw 0x405d8583178315c2 0x2a02ec2c18bc18ae 0xf87f9c031f831ff7 0x7fc3fce018fc18ff

def z942 : W := mkw 0x95eee0001f5bc000 0x9caf770000fade00 0xa5ffe0001fffe007 0xc52fff0000ffff00

def z943 : W := mkw 0x75001af412b41e01 0x03a800d7a095a0f0 0x7d801ffc1f9c1f07 0x2bec00ffe0fce0f8

def z944 : W := mkw 0xbfeee0001f5bc384 0x9dff770000fade1c 0xbfffe0001fffe707 0xcdffff0000ffff38

def z945 : W := mkw 0x9feee0001f5bc000 0x9cff770000fade00 0xffffe0031ffff8f7 0xffffff0018ffffc7

def z946 : W := mkw 0x1ef77f4bc0000000 0x20f7bbfa5e000000 0xdfffffffe0000018 0x0effffffff000000

def z947 : W := mkw 0x7f205af49af41e01 0x03f902d7a4d7a0f0 0x7f807ffcfffc1f0f 0xabfc03ffe7ffe0f8

def z948 : W := mkw 0x1f755f5380000000 0x20fbaafa9c000000 0xdfffffffe0000018 0x0effffffff000000

def z949 : W := mkw 0x1fe67a58c0000000 0x50ff33d2c6000000 0xdffffffce0000008 0x0effffffe7000000

def z950 : W := mkw 0x40198583178315c2 0x0a00cc2c18bc18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z951 : W := mkw 0x750012b41af41e01 0x03a80095a0d7a0f0 0x7d801f9c1ffc1f07 0xabec00fce0ffe0f8

def z952 : W := mkw 0x1ff77f5bc0000180 0x70ffbbfade00000c 0xdfffffffe0001ff8 0x3effffffff0000ff

def z953 : W := mkw 0x545c968217831580 0x0aa2e4b410bc18ac 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z954 : W := mkw 0x005d8583058311c2 0x2802ec2c182c188e 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z955 : W := mkw 0x000000a400a41800 0x00000005200520c0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z956 : W := mkw 0xffeee0001f5bc601 0x9fff770000fade30 0xbfffe0001fffe707 0xcdffff0000ffff38

def z957 : W := mkw 0xe00880a43fefffee 0x0f00440521ff7fff 0x200000001fffffe7 0xf100000000ffffff

def z958 : W := mkw 0x00f7650bc0000000 0x7007bb285e000000 0xc07fe3ffe0000018 0x0603ff1fff000000

def z959 : W := mkw 0xdfeef2001f5bc400 0x9eff779000fade20 0xbffffc001fffe707 0xcdffffe000ffff38

def z960 : W := mkw 0x80ffe50be50be1a4 0xfc07ff285f285f0d 0x807fe003e003e0f8 0x5403ff001f001f07

def z961 : W := mkw 0x1ff76d4bc0000000 0x10ffbb6a5e000000 0xdfffffffe0000018 0x0effffffff000000

def z962 : W := mkw 0x7f001af4baf43e25 0x03f800d7a5d7a1f1 0x7f801ffcfffc1f0f 0xabfc00ffe7ffe0f8

def z963 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xffffffffe00318fc 0x7fffffffff0018c7

def z964 : W := mkw 0x3ff77f5bc8400200 0x71ffbbfade420010 0xdffffffffc00071a 0x0effffffffe00038

def z965 : W := mkw 0x555d9793179315c3 0x2aaaecbc98bc98ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z966 : W := mkw 0xaba2687ce86cea2c 0x555d1343e7436751 0x0380607ce07ce008 0x801c0303e703e700

def z967 : W := mkw 0x20111fffe0a43bec 0x610088ffff0521df 0x40001fffe0001ff8 0x320000ffff0000ff

def z968 : W := mkw 0x5f0012a41af41c00 0x02f8009520d7a0e0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z969 : W := mkw 0x0af76d4bc0000000 0x7057bb6a5e000000 0xdfffffffe0000018 0x0effffffff000000

def z970 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0x3c7f9f801f831fe7 0x71e3fcfc00fc18ff

def z971 : W := mkw 0x8aeee0001f5bc000 0x9c57770000fade00 0xba7fe0001fffe007 0xcdd3ff0000ffff00

def z972 : W := mkw 0x545d1783048215c2 0x22a2e8bc182410ae 0xfc7f9f831c031ff6 0x7fe3fcfc18e018ff

def z973 : W := mkw 0x400880a437a73dea 0x0a00440521bd39ef 0x200000001f831fe7 0x7100000000fc18ff

def z974 : W := mkw 0x555d9793178315c2 0x7aaaecbc98bc18ae 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z975 : W := mkw 0x6a0008e41af41e01 0x0350004720d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z976 : W := mkw 0x5ff77f5bd2000400 0x72ffbbfade900020 0xdffffffffc00071a 0x0effffffffe00038

def z977 : W := mkw 0x1fe76959c0000000 0x50ff3b4ace000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z978 : W := mkw 0x0083a12961296820 0x00041d094b094b41 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z979 : W := mkw 0xaba26878e878ea24 0xd55d1343c743c751 0x0380607ce07ce008 0x801c0303e703e700

def z980 : W := mkw 0x8aeee0000d4bc000 0x9c577700006a5e00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z981 : W := mkw 0x9feef2001f5bc000 0x9cff779000fade00 0xffffff801fffe007 0xcffffffc00ffff00

def z982 : W := mkw 0x94eee000170bc000 0x9ca7770000b85e00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z983 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xffff9f831fff1ff7 0xfffffcfc18fff8ff

def z984 : W := mkw 0x000181a521a53860 0x00000c0d290d29c3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z985 : W := mkw 0x0aa3610940000000 0x00551b084a000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z986 : W := mkw 0x145d9783058311c0 0x20a2ecbc182c188e 0xfc7f9f831f831ff7 0x7fe3fcfc18fc18ff

def z987 : W := mkw 0xaa384c42ac42a3a4 0x0551c2621562151d 0xf8787c03fc03fffe 0x7fc3c3e01fe01fff

def z988 : W := mkw 0x5ff77f5bc0000582 0x72ffbbfade00002c 0xdfffffffe0000718 0x0effffffff000038

def z989 : W := mkw 0x5f001ad01ad01400 0x02f800d680d680a0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z990 : W := mkw 0x2b0008f408f41a01 0x01580047a047a0d0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z991 : W := mkw 0xe00880a43ffffe69 0x8f00440521fffff3 0x200000001fffffe7 0xf100000000ffffff

def z992 : W := mkw 0x555d9793178315c2 0x2aaaecbc98bc18ae 0xfdff9f9f1f831ff7 0x7feffcfcf8fc18ff

def z993 : W := mkw 0x145c040204020180 0x00a2e0201020100c 0xfc7f9c031c031ff6 0x7fe3fce018e018ff

def z994 : W := mkw 0xaaa26860a868ea24 0x9555134305434751 0x02006060e060e008 0x8010030307030700

def z995 : W := mkw 0x001105af60a439e8 0x0000882d7b0521cf 0x40001fffe0001ff8 0x320000ffff0000ff

def z996 : W := mkw 0x800880a425aff9ec 0x04004405212d7fcf 0x2000000003fff8e5 0xf1000000001fffc7

def z997 : W := mkw 0x15f7771bc0000000 0x70afbbb8de000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z998 : W := mkw 0x000880a437af7868 0x0800440521bd7bc3 0x200000001ffff8e7 0xf100000000ffffc7

def z999 : W := mkw 0x555d9783179315c2 0x2aaaecbc18bc98ae 0xfdff9f831f9f1ff7 0x7feffcfc18fcf8ff

def z1000 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0xffffffffe063e01c 0xcfffffffff031f00

def z1001 : W := mkw 0x14c6a00001094000 0x00a6350000084a00 0xbfffe00003ffe005 0xcdffff00001fff00

def z1002 : W := mkw 0x55c7b38d539d544a 0xbaae3d9c6a9ceaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z1003 : W := mkw 0xff205af41af49e01 0x97f902d7a0d7a4f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1004 : W := mkw 0xaa2848602c62aa20 0x0551424301631551 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z1005 : W := mkw 0x0018840205030180 0x0000c4201028180c 0xfc7f9c031f831ff7 0x7fe3fce018fc18ff

def z1006 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0x87ffe3ffe0000018 0x043fff1fff000000

def z1007 : W := mkw 0xaba26874a87cea25 0x955d1343a543e751 0x0380607ce07ce008 0x801c0303e703e700

def z1008 : W := mkw 0x80aae000050bc000 0x0405570000285e00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z1009 : W := mkw 0xa01804222c62aba4 0x0500c0211163155d 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z1010 : W := mkw 0x9feee8409f5bc000 0x9cff774204fade00 0xbfffe060ffffe00f 0xcdffff0307ffff00

def z1011 : W := mkw 0x545d9783179b55c2 0xaaa2ecbc18bcdaae 0xfc7f9f831f9f1ff7 0x7fe3fcfc18fcf8ff

def z1012 : W := mkw 0x001105afe0a439ec 0x0000882d7f0521cf 0x400003ffe00018f8 0x3200001fff0000c7

def z1013 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0x1ffffffce0000008 0x00ffffffe7000000

def z1014 : W := mkw 0x1ff77f5bc00001c2 0x70ffbbfade00000e 0xdfffffffe00000f8 0x1effffffff000007

def z1015 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0xfe7fff831fe3fff7 0xfff3fffc18ff1fff

def z1016 : W := mkw 0xaaa26860a868ea24 0x0555134305434751 0x03806060e07ce008 0x801c03030703e700

def z1017 : W := mkw 0x000880a425af79e8 0x00004405212d7bcf 0x200000001fffffe7 0xf100000000ffffff

def z1018 : W := mkw 0x1fcea0001f5b4000 0x08fe750000fada00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z1019 : W := mkw 0x80ffe50be50be1ee 0x2c07ff285f285f0f 0x807fe003e003e0f8 0x5403ff001f001f07

def z1020 : W := mkw 0x8a384c428c428180 0x0451c2621462140c 0xfa787c63fc63fffe 0xffd3c3e31fe31fff

def z1021 : W := mkw 0x00e6e00001094000 0x1007370000084a00 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z1022 : W := mkw 0x001105afe0a43868 0x6000882d7f0521c3 0x400003ffe00018f8 0x3200001fff0000c7

def z1023 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0xff801fff1fff1ff7 0xfffc00fff8fff8ff

def z1024 : W := mkw 0x7f441af41af41e03 0x2bfa20d7a0d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1025 : W := mkw 0x1ff77f5bc0000000 0x70ffbbfade000000 0x5dff9fffe0000018 0x02effcffff000000

def z1026 : W := mkw 0x3f0008e41af41a00 0x01f8004720d7a0d0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1027 : W := mkw 0x008321ad60a43820 0x0004190d6b0521c1 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z1028 : W := mkw 0xaaa26868e860aa24 0x5555134347430551 0x02006060e060e008 0x8010030307030700

def z1029 : W := mkw 0x0083a18941895040 0x00041d0c4a0c4a82 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z1030 : W := mkw 0xaa384c76ac66aba5 0x0551c263b563355d 0xfa787c7ffc63fffe 0xffd3c3e3ffe31fff

def z1031 : W := mkw 0x9feee0000d4bc000 0x14ff7700006a5e00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z1032 : W := mkw 0x804c80001f5bc000 0x8c02640000fade00 0xa07f80001fffe007 0xc503fc0000ffff00

def z1033 : W := mkw 0xaba26860a860aa24 0x155d134305430551 0x03806060e060e008 0x801c030307030700

def z1034 : W := mkw 0xaa384c66ac66aba4 0x0551c2633563355d 0xfbf87c7ffc7ffffe 0xffdfc3e3ffe3ffff

def z1035 : W := mkw 0x5ff77f5bd2100401 0x72ffbbfade908020 0xdfffffffe0000018 0x0effffffff000000

def z1036 : W := mkw 0x7f001af43af43e21 0x03f800d7a1d7a1f1 0x7f801ffffffc1fff 0xbbfc00ffffffe0ff

def z1037 : W := mkw 0xaba2687ce874aa25 0x555d1343e743a551 0x0380607ce07ce008 0x801c0303e703e700

def z1038 : W := mkw 0x55c7b39d539d544b 0x2aae3d9cea9ceaa2 0x0587839c039c0001 0x002c3c1ce01ce000

def z1039 : W := mkw 0x00180402240221a0 0x0000c0201120110d 0xf8787c03fc03fffe 0x7fc3c3e01fe01fff

def z1040 : W := mkw 0xbf7c5e529e528384 0xfdfbe2f294f2941c 0x18781c001c000702 0x00c3c0e000e00038

def z1041 : W := mkw 0x0083a1ad61ad7868 0x00041d0d6b0d6bc3 0xff87ffffffffffff 0xfffc3fffffffffff

def z1042 : W := mkw 0x145d8503170301c2 0x28a2ec2818b8180e 0xfc7f9c031f831ff7 0x7fe3fce018fc18ff

def z1043 : W := mkw 0x00198503050301c0 0x0000cc281828180e 0xf87f9c031c031ff6 0x7fc3fce018e018ff

def z1044 : W := mkw 0x9feef2101f5bc000 0x9cff779080fade00 0xbfffe39c1fffe007 0xcdffff1ce0ffff00

def z1045 : W := mkw 0x405d9783058315c2 0x2a02ecbc182c18ae 0xf87f9f831c031ff6 0x7fc3fcfc18e018ff

def z1046 : W := mkw 0xdfeee0001f5bc582 0x9eff770000fade2c 0xbfffe0001fffe707 0xcdffff0000ffff38

def z1047 : W := mkw 0x9feee8401f5bc000 0x9cff774200fade00 0xfffffc601fffe007 0xcfffffe300ffff00

def z1048 : W := mkw 0x7f001ad41ad41601 0x03f800d6a0d6a0b0 0x5f801ffc1f9c0703 0x0afc00ffe0fce038

def z1049 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x5d801ffc1f9c1f03 0x22ec00ffe0fce0f8

def z1050 : W := mkw 0xe00880a43fffffa5 0x8f00440521fffffd 0x200000001fffffe7 0xf100000000ffffff

def z1051 : W := mkw 0x001117af60a43868 0x200088bd7b0521c3 0x40001fffe00018f8 0x320000ffff0000c7

def z1052 : W := mkw 0x1ff7650bc0000000 0x70ffbb285e000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z1053 : W := mkw 0x545d9783178315c2 0x2aa2ecbc18bc18ae 0x5c7f9f831f801ff3 0x32e3fcfc18fc00ff

def z1054 : W := mkw 0xff001af43af4be25 0x07f800d7a1d7a5f1 0x7f801ffc1ffcff07 0xabfc00ffe0ffe7f8

def z1055 : W := mkw 0x75001af41af41e01 0x03a800d7a0d7a0f0 0x65801ffc1ffc1f07 0xa32c00ffe0ffe0f8

def z1056 : W := mkw 0x15d73f5bc0000000 0x70aeb9fade000000 0xddff9fffe0000018 0x0eeffcffff000000

def z1057 : W := mkw 0xaaa26868e860aa24 0x0555134347430551 0x0380607ce060e008 0x801c0303e7030700

def z1058 : W := mkw 0x545d9783178b55c2 0x2aa2ecbc18bc5aae 0xfc7f9f831ffffff7 0xffe3fcfc18ffffff

def z1059 : W := mkw 0x7f001a501a500601 0x03f800d280d28030 0x7f801ffc1ffc0707 0x8bfc00ffe0ffe038

def z1060 : W := mkw 0x7f001af43af43e21 0x03f800d7a1d7a1f1 0x7f807ffcfffcff0f 0xabfc03ffe7ffe7f8

def z1061 : W := mkw 0xaba2687c687cea29 0x955d1343e343e751 0x0380607ce07ce008 0x801c0303e703e700

def z1062 : W := mkw 0x0ab37f5bc0000000 0x60559bfade000000 0xdfffffffe0000018 0x0effffffff000000

def z1063 : W := mkw 0x0bf77f5bc0000000 0x705fbbfade000000 0xc3ffffffe0000018 0x061fffffff000000

def z1064 : W := mkw 0x545d9797178715c3 0x2aa2ecbcb8bc38ae 0xfc7f9f9f1f831ff7 0x7fe3fcfcf8fc18ff

def z1065 : W := mkw 0x740012a41af41e01 0x03a0009520d7a0f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1066 : W := mkw 0x9feef2101f5bc000 0xfcff779080fade00 0xbfffe0001fffe007 0xcdffff0000ffff00

def z1067 : W := mkw 0x7f001af41af41e01 0x03f800d7a0d7a0f0 0x1f801ffc1ffc0703 0x80fc00ffe0ffe038

def z1068 : W := mkw 0x550012b412b41c01 0x02a80095a095a0e0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1069 : W := mkw 0x6a001af408e41e01 0x035000d7a04720f0 0x7f801ffc1ffc1f07 0xabfc00ffe0ffe0f8

def z1070 : W := mkw 0x9f4c80001f5bc000 0x8cfa640000fade00 0xbfff80001fffe007 0xcdfffc0000ffff00

def z1071 : W := mkw 0x545d9787179715c3 0x2aa2ecbc38bcb8ae 0xfc7f9f831f9f1ff7 0x7fe3fcfc18fcf8ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z7])],[(0,[z8,z0,z1,z2,z3,z5,z9]),(0,[z0,z1,z2,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z11,z4,z5]),(0,[z0,z1,z2,z12,z3,z4,z5])],[(0,[z0,z13,z2,z3,z14,z4,z5]),(0,[z0,z1,z15,z2,z3,z16,z4]),(0,[z0,z17,z1,z2,z3,z4,z5]),(0,[z18,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z19,z1,z20,z2,z3,z4,z5]),(0,[z0,z21,z1,z2,z3,z4,z5]),(0,[z0,z22,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z23,z24,z3,z4]),(0,[z0,z1,z2,z3,z25,z4,z5]),(1,[z0,z1,z26,z3,z4,z5])],[(0,[z0,z1,z2,z3,z27,z4,z5]),(0,[z0,z1,z2,z28,z3,z4,z5])],[(0,[z0,z29,z1,z2,z3,z4,z5]),(1,[z0,z1,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z31,z5]),(0,[z0,z1,z2,z32,z3,z4,z5]),(1,[z0,z1,z2,z3,z33,z34])],[(0,[z0,z35,z2,z3,z4,z36,z5]),(0,[z0,z37,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z38]),(0,[z0,z1,z39,z2,z3,z4,z5]),(0,[z40,z0,z1,z2,z3,z4,z5]),(0,[z41,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z42,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z43]),(0,[z0,z1,z2,z44,z45,z4,z5])],[(1,[z0,z1,z46,z2,z4,z47])],[(0,[z0,z1,z2,z3,z48,z4,z5]),(0,[z49,z0,z1,z2,z3,z4,z5]),(0,[z0,z50,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z51]),(0,[z0,z1,z52,z2,z53,z4,z5]),(0,[z0,z1,z2,z44,z3,z45,z5])],[(0,[z54,z0,z1,z2,z3,z4,z5]),(0,[z8,z0,z1,z2,z3,z4,z5])],[(1,[z55,z1,z24,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z57,z4,z5]),(0,[z58,z0,z1,z2,z3,z5,z9]),(0,[z0,z1,z59,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z60,z4,z5])],[(0,[z0,z1,z2,z3,z61,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z5]),(0,[z0,z63,z1,z2,z3,z64,z5]),(0,[z0,z1,z2,z65,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z66,z5])],[(0,[z0,z1,z2,z3,z67,z4,z5]),(0,[z8,z0,z1,z2,z3,z45,z5]),(0,[z0,z63,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z68,z5]),(0,[z69,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z4,z70]),(0,[z0,z71,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z47])],[(0,[z72,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z73,z4,z5]),(0,[z0,z1,z52,z2,z74,z4,z5]),(0,[z75,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z19,z1,z2,z3,z4,z5]),(0,[z0,z76,z1,z2,z24,z4,z5]),(0,[z77,z0,z1,z2,z78,z4,z5]),(0,[z0,z1,z2,z79,z3,z4,z5]),(1,[z8,z1,z2,z3,z80,z5]),(0,[z0,z2,z3,z14,z4,z36,z5]),(0,[z0,z1,z2,z3,z81,z4,z5]),(0,[z0,z1,z2,z82,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z83])],[(0,[z0,z84,z2,z85,z3,z4,z5]),(0,[z0,z1,z2,z3,z86,z4,z5])],[(1,[z87,z19,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z88,z4,z5]),(0,[z0,z1,z2,z3,z4,z89,z5]),(0,[z0,z1,z2,z90,z3,z4,z5]),(0,[z0,z1,z2,z91,z3,z4,z5]),(0,[z92,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z46,z2,z4,z5,z47]),(0,[z93,z0,z1,z2,z3,z4,z5])],[(0,[z55,z0,z1,z2,z3,z4,z5]),(0,[z0,z94,z1,z2,z3,z4,z5]),(0,[z95,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z96,z5]),(0,[z0,z97,z1,z2,z3,z4,z5]),(0,[z0,z1,z98,z2,z3,z99,z5]),(1,[z0,z2,z3,z4,z100,z5]),(0,[z0,z101,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z53,z102,z4,z5])],[(0,[z0,z1,z103,z2,z3,z4,z5]),(0,[z104,z0,z1,z2,z3,z4,z5]),(0,[z0,z105,z1,z2,z3,z4,z5]),(0,[z0,z106,z1,z2,z3,z4,z5])],[(0,[z107,z0,z1,z2,z3,z4,z5]),(0,[z108,z0,z1,z24,z3,z4,z5]),(0,[z0,z1,z109,z2,z3,z4,z5]),(0,[z8,z58,z1,z2,z3,z4,z5]),(0,[z0,z110,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z111,z5]),(0,[z58,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z112,z2,z3,z4,z5]),(0,[z0,z1,z2,z113,z3,z4,z5]),(0,[z114,z0,z1,z2,z3,z4,z5])],[(0,[z115,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z116,z5]),(0,[z0,z117,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z118,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z14,z4,z5]),(0,[z0,z119,z1,z2,z3,z4,z5])],[(0,[z120,z0,z20,z2,z3,z4,z5]),(0,[z0,z121,z2,z122,z3,z4,z5]),(0,[z0,z63,z84,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z123,z5]),(0,[z0,z1,z124,z2,z3,z4,z5]),(0,[z125,z0,z1,z2,z3,z4,z5])],[(1,[z126,z0,z1,z2,z3,z4]),(0,[z0,z1,z127,z2,z3,z4,z5]),(0,[z0,z1,z128,z2,z3,z4,z5]),(0,[z0,z1,z2,z129,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z130,z5]),(0,[z0,z1,z131,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z3,z133,z4,z5]),(0,[z0,z134,z1,z2,z3,z4,z5])],[(0,[z135,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z136,z2,z3,z4,z47]),(0,[z137,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z138,z4,z5])],[(0,[z0,z1,z2,z3,z4,z139,z5]),(0,[z108,z1,z140,z2,z3,z4,z5]),(0,[z0,z1,z2,z141,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z142,z5]),(0,[z0,z1,z143,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z144,z4,z5]),(0,[z0,z1,z98,z2,z3,z81,z5])],[(1,[z77,z1,z2,z122,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z145])],[(0,[z0,z1,z2,z146,z3,z4,z5]),(0,[z147,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z148]),(0,[z0,z149,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z150,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z151,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z152,z5]),(0,[z0,z1,z153,z2,z3,z4,z5]),(0,[z0,z1,z2,z154,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z155,z5]),(0,[z0,z1,z2,z3,z4,z5,z156])],[(0,[z108,z0,z1,z140,z3,z4,z5]),(0,[z157,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z158,z4,z5])],[(0,[z87,z0,z35,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z159,z4,z5]),(1,[z0,z1,z2,z10,z4,z5]),(0,[z0,z1,z160,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z161,z5]),(0,[z8,z162,z0,z1,z2,z3,z5]),(0,[z0,z1,z136,z2,z3,z102,z4]),(1,[z0,z1,z2,z163,z4,z5]),(0,[z0,z1,z2,z3,z164,z4,z5])],[(0,[z0,z165,z1,z2,z3,z4,z5]),(0,[z0,z166,z13,z2,z3,z4,z5]),(0,[z167,z0,z1,z2,z3,z4,z5]),(0,[z0,z168,z169,z2,z3,z4,z5])],[(0,[z87,z120,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z170,z3,z4,z5]),(0,[z171,z0,z1,z2,z53,z4,z5])],[(0,[z0,z1,z2,z172,z3,z4,z5]),(0,[z87,z0,z2,z3,z99,z4,z5]),(0,[z0,z1,z173,z2,z3,z4,z5]),(0,[z58,z0,z174,z1,z2,z3,z5]),(1,[z0,z1,z175,z2,z4,z5]),(0,[z176,z0,z1,z2,z3,z4,z5]),(0,[z171,z0,z1,z52,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z177]),(0,[z0,z1,z2,z3,z4,z5,z178]),(0,[z0,z1,z2,z3,z102,z4,z5])],[(0,[z77,z0,z1,z2,z122,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z179])]],
   [[(0,[z0,z1,z2,z3,z180,z4,z5]),(0,[z0,z1,z2,z3,z181,z4,z5]),(0,[z0,z1,z2,z3,z182,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z183])],[(0,[z0,z1,z2,z3,z184,z4,z5]),(0,[z0,z185,z1,z2,z3,z4,z5])],[(0,[z186,z0,z1,z2,z3,z4,z5]),(0,[z0,z187,z1,z2,z3,z4,z5]),(0,[z188,z0,z1,z2,z3,z4,z5]),(1,[z0,z174,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z189,z4,z5]),(0,[z0,z1,z2,z3,z4,z190,z5])],[(0,[z0,z191,z1,z2,z3,z4,z5]),(0,[z0,z1,z192,z2,z3,z4,z5]),(0,[z0,z193,z1,z2,z3,z99,z5])],[(0,[z0,z193,z1,z3,z4,z5,z194])],[(0,[z0,z1,z2,z3,z4,z195,z5]),(0,[z0,z1,z2,z196,z3,z4,z5]),(0,[z0,z1,z2,z3,z197,z4,z5])],[(0,[z58,z0,z1,z2,z3,z80,z5]),(1,[z0,z198,z1,z3,z4,z5]),(0,[z0,z1,z199,z2,z3,z4,z5])],[(0,[z0,z121,z1,z2,z3,z4,z5]),(1,[z0,z71,z2,z3,z4,z5]),(0,[z0,z1,z200,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z201])]],
   [[(0,[z0,z1,z2,z23,z3,z4,z5]),(0,[z202,z0,z1,z2,z3,z4,z5]),(1,[z0,z203,z2,z3,z4,z5])],[(0,[z0,z204,z1,z2,z3,z4,z130])],[(0,[z0,z1,z2,z3,z205,z4,z5]),(0,[z206,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z207,z4,z5]),(0,[z0,z1,z208,z2,z3,z4,z5]),(0,[z0,z1,z2,z209,z3,z4,z5]),(0,[z210,z0,z1,z2,z3,z4,z211])],[(0,[z212,z0,z1,z2,z78,z4,z5]),(0,[z0,z1,z2,z3,z213,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z214]),(0,[z0,z1,z2,z3,z215,z4,z5]),(0,[z0,z1,z2,z53,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z216,z5]),(1,[z0,z1,z2,z23,z3,z4]),(0,[z0,z1,z2,z3,z4,z217,z5]),(0,[z0,z218,z1,z2,z3,z4,z5]),(0,[z0,z1,z219,z2,z3,z4,z5])],[(0,[z220,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z221,z3,z4,z5]),(0,[z0,z84,z2,z3,z4,z36,z5]),(0,[z0,z222,z1,z2,z3,z4,z5]),(0,[z0,z193,z1,z2,z3,z81,z5]),(0,[z0,z1,z2,z223,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z34])],[(0,[z0,z1,z224,z2,z3,z4,z5])],[(0,[z225,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z226,z1,z2,z3,z4,z5]),(0,[z0,z166,z1,z2,z14,z4,z5]),(0,[z0,z1,z227,z2,z3,z4,z5])],[(0,[z0,z1,z2,z228,z3,z4,z5]),(0,[z0,z1,z2,z3,z229,z4,z5]),(0,[z162,z0,z166,z2,z3,z4,z5]),(0,[z0,z1,z230,z2,z3,z4,z5]),(0,[z231,z0,z1,z2,z3,z4,z5])],[(0,[z0,z232,z1,z2,z3,z4,z5]),(0,[z233,z0,z1,z2,z10,z4,z5]),(1,[z0,z1,z3,z4,z5,z234])],[(0,[z0,z1,z2,z3,z4,z235,z5]),(0,[z0,z166,z1,z2,z236,z4,z5])],[(0,[z237,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z238,z2,z3,z4,z5]),(0,[z239,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z240,z3,z4,z5]),(0,[z0,z241,z1,z2,z3,z4,z5])],[(0,[z242,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z24,z3,z4,z5]),(1,[z0,z84,z85,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z243,z5]),(0,[z0,z1,z244,z2,z3,z4,z5])],[(0,[z0,z1,z20,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z245,z4,z5]),(0,[z0,z1,z2,z246,z3,z4,z5]),(0,[z0,z247,z1,z2,z3,z4,z5])],[(0,[z210,z108,z0,z1,z3,z4,z5]),(0,[z248,z0,z1,z2,z3,z4,z5]),(0,[z249,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z55,z0,z1,z3,z4,z155,z5]),(0,[z0,z1,z2,z3,z4,z5,z250]),(0,[z0,z1,z251,z2,z3,z4,z5])],[(0,[z0,z1,z252,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z253,z5])],[(0,[z254,z0,z1,z2,z3,z4,z5]),(0,[z120,z0,z174,z2,z3,z4,z5]),(0,[z0,z1,z2,z255,z3,z4,z5]),(0,[z256,z0,z1,z2,z3,z4,z5])],[(0,[z87,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z257,z5]),(0,[z0,z1,z2,z3,z258,z4,z5]),(0,[z0,z1,z2,z3,z259,z4,z5]),(0,[z0,z1,z2,z260,z3,z4,z5]),(0,[z0,z1,z2,z3,z261,z4,z5])],[(0,[z262,z0,z1,z2,z3,z4,z5]),(0,[z55,z210,z0,z1,z3,z4,z5]),(1,[z0,z2,z3,z263,z4,z5]),(0,[z0,z1,z2,z3,z4,z264,z5]),(0,[z0,z1,z2,z3,z265,z4,z5])],[(0,[z0,z84,z1,z2,z3,z4,z5]),(0,[z0,z266,z1,z2,z3,z4,z5]),(0,[z0,z22,z1,z3,z4,z5,z34])],[(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z267,z0,z1,z2,z3,z4,z5]),(0,[z268,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z269,z2,z3,z4,z5]),(0,[z210,z0,z1,z136,z3,z4,z5])],[(0,[z0,z270,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z45,z4,z5])]],
   [[(0,[z0,z1,z175,z2,z4,z5,z271]),(0,[z0,z1,z2,z3,z4,z5,z272]),(0,[z0,z1,z2,z3,z273,z4,z5]),(0,[z0,z1,z52,z2,z4,z5,z47])],[(0,[z0,z1,z2,z3,z274,z4,z5]),(0,[z0,z1,z2,z3,z275,z4,z5]),(0,[z210,z0,z1,z3,z81,z4,z5])],[(0,[z120,z0,z19,z2,z3,z4,z5]),(0,[z212,z0,z1,z2,z122,z4,z5]),(0,[z0,z1,z2,z3,z276,z4,z5]),(0,[z0,z1,z2,z277,z3,z4,z5]),(0,[z0,z1,z2,z3,z278,z4,z5]),(0,[z0,z279,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z52,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z280]),(0,[z0,z1,z46,z2,z3,z4,z5])],[(0,[z162,z0,z84,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z281])],[(0,[z0,z282,z1,z2,z3,z4,z5]),(0,[z0,z1,z283,z2,z3,z4,z5])],[(0,[z0,z284,z1,z2,z3,z4,z5]),(0,[z0,z1,z285,z2,z3,z4,z5])],[(0,[z0,z1,z2,z286,z3,z4,z5]),(0,[z287,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z288,z2,z3,z4,z5]),(0,[z1,z2,z122,z3,z78,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z289]),(1,[z0,z1,z2,z3,z16,z4])],[(0,[z0,z290,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z291,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z292,z5]),(1,[z0,z168,z1,z2,z5,z9]),(0,[z0,z1,z2,z293,z3,z4,z5])],[(0,[z294,z0,z1,z2,z3,z4,z5]),(0,[z295,z0,z1,z2,z3,z4,z5]),(0,[z0,z296,z1,z2,z3,z4,z5]),(0,[z0,z297,z1,z2,z3,z4,z5]),(0,[z0,z1,z298,z2,z3,z4,z5]),(0,[z0,z1,z299,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z300,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z70])],[(0,[z0,z1,z301,z2,z3,z4,z5]),(0,[z0,z1,z2,z302,z3,z4,z5]),(0,[z0,z303,z1,z304,z2,z3,z4])],[],[(0,[z0,z1,z2,z305,z3,z4,z5]),(0,[z0,z1,z306,z2,z3,z4,z5]),(0,[z162,z0,z2,z3,z14,z4,z5]),(0,[z0,z307,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z308,z4,z5]),(0,[z0,z309,z1,z2,z3,z4,z5]),(0,[z0,z166,z2,z3,z4,z36,z5]),(0,[z0,z1,z2,z3,z4,z5,z310])],[(0,[z0,z1,z2,z3,z4,z5,z311]),(0,[z312,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z313,z5])]],
   [[(0,[z0,z1,z2,z3,z314,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z315]),(0,[z0,z1,z316,z2,z3,z4,z5]),(0,[z317,z0,z1,z2,z3,z4,z5])],[],[(0,[z0,z318,z1,z2,z3,z4,z5]),(0,[z0,z319,z1,z2,z3,z4,z5]),(0,[z320,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z70]),(0,[z0,z321,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z236,z3,z4,z5]),(0,[z0,z1,z322,z2,z3,z4,z5])],[(0,[z0,z76,z1,z2,z3,z4,z5]),(0,[z58,z0,z1,z2,z3,z45,z5]),(0,[z0,z1,z323,z2,z3,z4,z5]),(0,[z137,z0,z1,z53,z3,z4,z5]),(1,[z0,z22,z1,z3,z4,z5])],[(0,[z55,z0,z1,z24,z3,z4,z5]),(0,[z0,z1,z324,z2,z3,z4,z5]),(1,[z0,z1,z103,z2,z3,z5])],[(0,[z0,z325,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z326]),(0,[z0,z1,z2,z3,z4,z5,z327]),(0,[z0,z1,z2,z3,z4,z5,z328]),(0,[z0,z1,z169,z2,z3,z4,z5]),(0,[z0,z1,z2,z26,z3,z4,z5])],[(0,[z0,z1,z103,z2,z3,z5,z271]),(0,[z0,z1,z2,z3,z4,z5,z329])]],
   [[(0,[z0,z1,z2,z330,z3,z4,z5]),(0,[z331,z0,z1,z2,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z332,z5]),(0,[z0,z1,z2,z3,z4,z5,z333]),(0,[z0,z1,z2,z334,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z335,z271])],[(1,[z0,z121,z2,z3,z4,z5]),(0,[z0,z1,z336,z2,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z68,z5]),(0,[z0,z1,z52,z3,z74,z4,z5]),(0,[z0,z1,z2,z4,z155,z5,z7])],[(0,[z337,z0,z1,z2,z3,z4,z5]),(0,[z338,z0,z1,z2,z3,z4,z5]),(0,[z171,z0,z1,z2,z4,z5,z47])],[(0,[z339,z1,z2,z3,z4,z340,z5]),(0,[z0,z63,z1,z85,z3,z4,z5]),(0,[z0,z174,z1,z2,z3,z99,z5]),(0,[z0,z1,z2,z3,z4,z5,z341]),(1,[z0,z1,z2,z53,z102,z4])],[(0,[z0,z1,z2,z3,z4,z342,z5]),(0,[z0,z1,z2,z3,z4,z5,z343])],[(0,[z0,z1,z2,z78,z4,z5,z47]),(0,[z1,z2,z3,z4,z340,z5,z271]),(0,[z0,z166,z1,z2,z3,z4,z5]),(0,[z210,z0,z1,z2,z3,z4,z47])],[(0,[z0,z1,z2,z344,z3,z4,z5]),(1,[z0,z166,z2,z236,z4,z5]),(1,[z0,z193,z1,z3,z5,z194])]],
   [[(0,[z0,z1,z2,z345,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z346])],[(0,[z55,z0,z1,z140,z3,z4,z5]),(0,[z347,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z348]),(0,[z0,z1,z2,z3,z349,z4,z5]),(0,[z0,z1,z350,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z16,z4,z5]),(0,[z0,z1,z2,z351,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z352,z34])],[(0,[z0,z1,z2,z3,z353,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z354])],[(0,[z0,z203,z2,z3,z4,z5,z271]),(0,[z0,z355,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z356]),(0,[z357,z0,z1,z2,z3,z4,z5])],[(0,[z358,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z359]),(0,[z360,z0,z1,z2,z3,z4,z5]),(0,[z361,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z155,z5,z211]),(0,[z0,z1,z2,z3,z4,z5,z362]),(0,[z0,z1,z2,z3,z4,z5,z352])],[(0,[z0,z363,z1,z2,z3,z4,z5]),(0,[z162,z0,z1,z2,z3,z36,z5]),(0,[z0,z1,z364,z2,z3,z4,z5]),(0,[z171,z0,z1,z2,z74,z4,z5]),(0,[z210,z171,z0,z1,z3,z4,z5]),(0,[z210,z0,z1,z2,z3,z102,z4]),(0,[z0,z1,z2,z53,z3,z4,z47])],[(0,[z0,z1,z365,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z366,z5]),(0,[z0,z1,z2,z3,z4,z367,z5])],[(0,[z368,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z369]),(0,[z0,z1,z2,z370,z3,z4,z5]),(0,[z0,z371,z1,z2,z3,z4,z5])]],
   [[(0,[z339,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z52,z74,z4,z5]),(0,[z0,z1,z2,z3,z372,z4,z5]),(0,[z373,z0,z1,z2,z3,z4,z5])],[(0,[z0,z374,z1,z20,z2,z3,z5]),(0,[z87,z0,z375,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z376,z5]),(0,[z0,z377,z1,z2,z3,z4,z5]),(0,[z0,z378,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z122,z4,z5,z47]),(0,[z0,z84,z1,z3,z4,z155,z5]),(0,[z0,z1,z2,z379,z3,z4,z5]),(0,[z0,z1,z2,z3,z33,z4,z34]),(1,[z0,z303,z1,z304,z2,z3])],[(0,[z0,z1,z2,z3,z4,z5,z335])],[(0,[z0,z1,z2,z380,z3,z4,z5]),(0,[z0,z208,z2,z24,z3,z4,z5]),(0,[z0,z1,z2,z381,z3,z4,z5]),(0,[z8,z0,z1,z304,z2,z3,z5]),(0,[z0,z1,z2,z382,z3,z4,z5]),(1,[z0,z1,z136,z3,z4,z155]),(0,[z0,z1,z2,z53,z3,z102,z4]),(0,[z0,z1,z2,z3,z383,z4,z5])],[(0,[z0,z384,z1,z2,z3,z4,z5]),(0,[z0,z385,z1,z2,z3,z4,z5])],[(0,[z0,z386,z2,z24,z3,z4,z5]),(0,[z0,z174,z2,z3,z4,z36,z5])],[]],
   [[(0,[z120,z1,z20,z2,z3,z4,z5]),(0,[z0,z1,z2,z387,z3,z4,z5]),(0,[z0,z1,z98,z2,z3,z4,z5])],[(0,[z388,z0,z1,z2,z3,z4,z5]),(0,[z389,z0,z1,z2,z3,z4,z5]),(1,[z0,z63,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z9])],[(0,[z120,z0,z35,z2,z3,z4,z5]),(0,[z0,z193,z1,z3,z4,z155,z5])],[(0,[z390,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z391]),(0,[z392,z0,z1,z2,z3,z4,z5])],[(0,[z162,z58,z0,z1,z2,z3,z5])],[(0,[z393,z0,z1,z2,z3,z4,z5]),(0,[z233,z339,z1,z2,z3,z4,z5]),(0,[z0,z2,z236,z3,z14,z4,z5]),(0,[z0,z394,z1,z2,z3,z4,z5]),(0,[z0,z198,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z100,z5]),(0,[z0,z1,z2,z3,z4,z5,z395])],[(0,[z0,z1,z2,z3,z4,z396,z5]),(0,[z120,z0,z2,z3,z99,z4,z5]),(0,[z397,z0,z1,z2,z3,z4,z5])],[(0,[z87,z0,z166,z2,z3,z4,z5]),(0,[z212,z77,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z2,z3,z4,z5]),(0,[z0,z13,z1,z2,z236,z4,z5]),(0,[z0,z398,z1,z2,z3,z4,z5]),(0,[z0,z399,z1,z2,z3,z4,z5])]],
   [[(1,[z0,z94,z1,z2,z3,z5]),(0,[z0,z1,z52,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z400,z4,z5]),(0,[z0,z1,z2,z3,z401,z4,z5])],[(0,[z212,z0,z1,z2,z102,z4,z5]),(0,[z0,z402,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z64,z5]),(0,[z0,z403,z1,z2,z3,z4,z5]),(0,[z0,z1,z404,z2,z3,z4,z5]),(0,[z0,z405,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z406,z4,z5]),(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z407,z2,z3,z4,z5]),(0,[z0,z408,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z409,z5]),(0,[z0,z1,z2,z3,z4,z410,z5])],[(0,[z411,z0,z1,z2,z3,z4,z5]),(0,[z210,z0,z84,z1,z3,z4,z5]),(0,[z0,z1,z46,z2,z3,z4,z47])],[(1,[z0,z208,z2,z3,z4,z5]),(0,[z77,z1,z2,z122,z3,z4,z5]),(1,[z58,z1,z2,z3,z342,z5]),(0,[z0,z63,z1,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z412,z4,z5]),(0,[z0,z413,z1,z2,z3,z4,z5])],[(0,[z171,z77,z0,z1,z2,z4,z5]),(0,[z0,z1,z414,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z415,z4,z5]),(0,[z0,z1,z2,z3,z416,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z417]),(0,[z418,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z419,z0,z1,z2,z3,z4,z5]),(0,[z0,z198,z1,z3,z4,z5,z420]),(0,[z0,z1,z421,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z3,z4,z422,z5])],[(0,[z0,z1,z2,z3,z423,z4,z5]),(0,[z0,z1,z2,z424,z3,z4,z5]),(0,[z0,z1,z46,z2,z3,z102,z4])],[(0,[z0,z1,z425,z2,z3,z4,z5]),(1,[z0,z1,z2,z229,z4,z5]),(0,[z0,z1,z2,z85,z3,z4,z5]),(0,[z0,z1,z426,z2,z3,z4,z5])],[(0,[z0,z1,z427,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z428,z5]),(1,[z210,z0,z1,z3,z4,z211]),(0,[z0,z168,z1,z2,z44,z4,z5]),(0,[z0,z1,z2,z429,z3,z4,z5])],[(0,[z8,z0,z1,z98,z2,z3,z5]),(1,[z331,z0,z1,z3,z4,z5])],[(0,[z126,z0,z1,z2,z24,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z194]),(0,[z0,z1,z2,z430,z3,z4,z5])]],
   [[(0,[z0,z1,z431,z2,z3,z4,z5]),(0,[z0,z432,z1,z2,z3,z4,z5]),(0,[z0,z193,z1,z2,z3,z4,z5]),(0,[z0,z433,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z434,z3,z4,z5])],[(0,[z87,z0,z84,z2,z3,z4,z5]),(0,[z8,z0,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z1,z435,z2,z3,z4,z5]),(0,[z0,z436,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z45,z4,z5,z9])],[(0,[z0,z303,z1,z2,z3,z4,z34])],[(0,[z0,z1,z30,z2,z24,z3,z5]),(0,[z0,z1,z437,z2,z3,z4,z5])],[(0,[z0,z1,z438,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z234]),(0,[z0,z439,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z440,z5]),(0,[z0,z441,z1,z2,z3,z4,z5])],[(1,[z339,z1,z2,z3,z4,z340]),(0,[z0,z1,z98,z3,z81,z4,z5])],[(0,[z55,z108,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z442]),(0,[z0,z443,z1,z2,z3,z4,z5]),(0,[z0,z1,z444,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z445,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z211])]],
   [[(0,[z212,z171,z0,z1,z2,z4,z5]),(0,[z0,z446,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z340,z5]),(0,[z0,z1,z2,z3,z48,z5,z271]),(1,[z0,z1,z2,z3,z64,z5]),(0,[z0,z1,z447,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z448]),(0,[z0,z1,z2,z449,z3,z4,z5]),(0,[z58,z0,z1,z98,z2,z3,z5]),(0,[z1,z2,z3,z80,z4,z342,z5]),(0,[z450,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z451,z4,z5]),(0,[z0,z1,z2,z452,z3,z4,z5]),(0,[z0,z1,z453,z2,z3,z4,z5]),(0,[z0,z303,z1,z304,z2,z3,z5])],[(0,[z120,z0,z1,z2,z3,z4,z5]),(0,[z87,z0,z2,z3,z14,z4,z5]),(0,[z0,z1,z2,z454,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z455]),(0,[z0,z1,z2,z3,z456,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z457]),(0,[z0,z458,z1,z2,z3,z4,z5]),(0,[z0,z459,z1,z2,z3,z4,z5]),(0,[z0,z193,z1,z2,z3,z5,z194]),(0,[z0,z1,z460,z2,z3,z4,z5])],[(0,[z87,z0,z2,z3,z4,z130,z5]),(0,[z0,z1,z2,z461,z3,z4,z5]),(0,[z0,z1,z2,z3,z462,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z463]),(0,[z0,z1,z464,z2,z3,z4,z5]),(0,[z465,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z466,z2,z3,z4,z5]),(0,[z233,z0,z1,z2,z3,z4,z340])],[(0,[z467,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z35,z2,z3,z4,z5]),(0,[z0,z375,z204,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z468]),(0,[z0,z1,z136,z2,z3,z4,z5])]],
   [[(1,[z0,z386,z2,z3,z4,z5]),(0,[z0,z203,z1,z2,z3,z4,z5]),(0,[z339,z0,z1,z2,z3,z4,z340]),(0,[z0,z1,z469,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z470,z4,z5]),(0,[z0,z1,z471,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z472,z4,z5]),(0,[z0,z1,z2,z102,z4,z5,z47]),(0,[z0,z1,z473,z2,z3,z4,z5])],[(0,[z212,z0,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z2,z102,z4,z5]),(0,[z339,z0,z1,z136,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z474])],[(0,[z0,z1,z2,z3,z99,z4,z5]),(0,[z475,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z136,z2,z3,z4,z155]),(1,[z0,z1,z2,z44,z45,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z206,z0,z1,z20,z2,z3,z5]),(0,[z476,z0,z1,z2,z3,z4,z5]),(0,[z233,z0,z1,z2,z229,z4,z5]),(0,[z162,z0,z174,z2,z3,z4,z5])],[(0,[z477,z0,z1,z2,z3,z4,z5]),(0,[z0,z478,z1,z2,z3,z4,z5]),(0,[z479,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z98,z2,z3,z36,z5]),(1,[z0,z1,z98,z3,z81,z5])],[(0,[z8,z0,z193,z1,z2,z3,z5]),(0,[z0,z480,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z481,z5]),(0,[z482,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z483])],[(0,[z0,z1,z484,z2,z3,z4,z5]),(0,[z0,z1,z485,z2,z3,z4,z5]),(0,[z0,z2,z3,z99,z4,z36,z5]),(0,[z0,z2,z3,z81,z4,z100,z5]),(0,[z0,z486,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z487,z5]),(0,[z0,z1,z2,z488,z3,z4,z5])]],
   [[(0,[z489,z0,z1,z2,z3,z4,z5]),(0,[z490,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z491,z4,z5]),(0,[z0,z492,z1,z2,z3,z4,z5]),(0,[z0,z1,z304,z2,z3,z33,z4]),(0,[z0,z1,z2,z493,z3,z4,z5])],[(0,[z0,z1,z2,z122,z3,z4,z5]),(0,[z0,z63,z35,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z494]),(0,[z0,z1,z2,z3,z4,z495,z5]),(0,[z0,z1,z496,z2,z3,z4,z5]),(0,[z0,z1,z2,z497,z3,z4,z5]),(0,[z0,z498,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z499,z5]),(0,[z0,z1,z2,z3,z4,z5,z500]),(0,[z233,z0,z1,z2,z3,z4,z271]),(0,[z501,z0,z1,z2,z3,z4,z5]),(0,[z210,z0,z193,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z502])],[(0,[z55,z1,z2,z24,z3,z4,z5]),(0,[z0,z1,z2,z503,z3,z4,z5])],[(0,[z0,z504,z1,z2,z3,z4,z5]),(0,[z339,z0,z1,z2,z3,z4,z271]),(0,[z0,z1,z2,z3,z4,z5,z7])],[(0,[z0,z1,z2,z505,z3,z4,z5]),(1,[z0,z375,z2,z3,z4,z420])],[(0,[z87,z19,z1,z2,z3,z4,z5]),(1,[z137,z0,z1,z3,z4,z5]),(0,[z0,z1,z506,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z36,z5]),(0,[z507,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z81,z4,z5,z194])],[(0,[z508,z0,z1,z2,z3,z4,z5]),(0,[z233,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z509])],[(0,[z510,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z511,z4,z5]),(0,[z0,z512,z1,z2,z3,z4,z5])],[(0,[z0,z513,z1,z2,z3,z4,z5]),(0,[z0,z1,z140,z2,z3,z4,z5]),(0,[z0,z296,z2,z3,z4,z342,z5])],[(0,[z0,z1,z514,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z515]),(0,[z0,z1,z2,z3,z4,z516,z5])],[(0,[z517,z0,z1,z2,z3,z4,z5]),(0,[z518,z0,z1,z2,z3,z4,z5]),(0,[z0,z519,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z46,z2,z4,z5]),(0,[z0,z1,z520,z2,z3,z4,z5]),(0,[z0,z1,z3,z74,z4,z155,z5])],[(1,[z120,z20,z2,z3,z4,z5]),(0,[z521,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z122,z3,z159,z4,z5]),(1,[z233,z1,z2,z3,z4,z271]),(1,[z0,z2,z3,z4,z152,z5]),(0,[z0,z1,z522,z2,z3,z4,z5]),(0,[z0,z1,z523,z2,z3,z4,z5]),(0,[z0,z524,z1,z2,z3,z4,z5])],[(0,[z233,z210,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z45,z36,z5]),(0,[z0,z1,z2,z3,z4,z5,z525]),(0,[z0,z526,z1,z2,z3,z4,z5]),(0,[z0,z527,z1,z2,z3,z4,z5]),(0,[z0,z303,z1,z2,z3,z33,z5])]],
   [[(0,[z528,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z529]),(1,[z0,z2,z3,z159,z4,z5]),(0,[z0,z1,z2,z3,z530,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z531]),(0,[z532,z0,z1,z2,z3,z4,z5])],[(0,[z533,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z534]),(0,[z0,z1,z2,z3,z4,z5,z535]),(0,[z0,z1,z2,z44,z3,z5,z9])],[(0,[z0,z1,z2,z3,z4,z536,z5]),(0,[z0,z1,z30,z2,z3,z4,z5]),(0,[z126,z0,z1,z2,z3,z4,z5]),(0,[z537,z0,z1,z2,z3,z4,z5]),(0,[z0,z538,z1,z2,z3,z4,z5])],[(0,[z0,z374,z1,z2,z3,z4,z5]),(1,[z0,z296,z2,z3,z4,z5]),(0,[z0,z84,z1,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z539]),(0,[z0,z1,z540,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z541,z4,z5])],[(0,[z0,z193,z1,z2,z3,z36,z5]),(0,[z0,z1,z2,z542,z3,z4,z5]),(0,[z0,z543,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z544,z4,z5]),(0,[z0,z166,z2,z236,z3,z4,z5]),(0,[z0,z545,z1,z2,z3,z4,z5])],[(0,[z77,z0,z1,z52,z2,z4,z5]),(1,[z0,z1,z2,z3,z48,z5]),(0,[z0,z13,z1,z2,z14,z4,z5]),(0,[z0,z168,z1,z2,z3,z5,z9])]],
   [[(0,[z0,z1,z175,z2,z3,z4,z5]),(0,[z0,z546,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z130,z5,z420])],[(0,[z87,z0,z20,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z80,z4,z5]),(0,[z0,z1,z2,z3,z4,z547,z5]),(0,[z0,z1,z548,z2,z3,z4,z5]),(0,[z0,z1,z2,z549,z3,z4,z5])],[(1,[z0,z1,z2,z3,z57,z5]),(0,[z58,z0,z1,z304,z2,z3,z5]),(0,[z0,z550,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z551,z3,z4,z5]),(0,[z0,z1,z2,z552,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z553]),(0,[z0,z554,z1,z2,z3,z4,z5]),(0,[z0,z204,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z163,z4,z155,z5]),(0,[z0,z1,z2,z3,z33,z5,z34])],[(0,[z0,z1,z2,z3,z4,z5,z555]),(0,[z0,z556,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z53,z78,z4,z5]),(0,[z0,z1,z2,z3,z118,z4,z5]),(0,[z0,z1,z2,z44,z3,z4,z5])],[(0,[z0,z1,z2,z3,z557,z4,z5])],[(0,[z0,z558,z1,z2,z3,z4,z5]),(0,[z559,z0,z1,z2,z3,z4,z5]),(0,[z0,z560,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z561])],[(0,[z562,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z563,z5]),(0,[z0,z564,z1,z2,z3,z4,z5]),(0,[z0,z1,z98,z2,z3,z5,z194]),(0,[z0,z1,z2,z565,z3,z4,z5])]],
   [[(0,[z0,z1,z566,z2,z3,z4,z5]),(0,[z0,z567,z1,z2,z3,z4,z5]),(0,[z171,z0,z1,z3,z4,z155,z5])],[(0,[z120,z0,z375,z2,z3,z4,z5]),(0,[z568,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z332,z5]),(0,[z0,z174,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z569,z3,z4,z5]),(0,[z0,z1,z2,z570,z3,z4,z5]),(0,[z171,z0,z1,z15,z2,z4,z5]),(0,[z571,z0,z1,z2,z3,z4,z5]),(0,[z0,z168,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z572])],[(0,[z0,z1,z2,z3,z4,z5,z573]),(0,[z0,z1,z2,z3,z574,z4,z5])],[(0,[z108,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z575,z5]),(0,[z0,z576,z1,z2,z3,z4,z5]),(0,[z210,z0,z1,z3,z74,z4,z5]),(0,[z577,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z578,z4,z5]),(1,[z0,z1,z238,z2,z4,z5]),(0,[z0,z1,z579,z2,z3,z4,z5]),(0,[z580,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z234,z420]),(0,[z0,z581,z1,z2,z3,z4,z5]),(0,[z0,z1,z136,z3,z4,z155,z5]),(0,[z0,z168,z1,z2,z3,z45,z5]),(0,[z0,z582,z1,z2,z3,z4,z5])],[(0,[z0,z583,z1,z2,z3,z4,z5]),(0,[z0,z71,z168,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z584])],[(0,[z0,z1,z2,z3,z4,z5,z271]),(0,[z0,z1,z585,z2,z3,z4,z5]),(0,[z0,z375,z2,z3,z4,z5,z420]),(0,[z0,z1,z2,z3,z33,z4,z5])],[(0,[z0,z1,z2,z3,z586,z4,z5]),(0,[z0,z1,z587,z2,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z352])]],
   [[(0,[z0,z1,z2,z588,z3,z4,z5]),(0,[z0,z2,z3,z4,z152,z5,z271]),(0,[z589,z0,z1,z2,z3,z4,z5]),(0,[z210,z0,z1,z3,z4,z5,z211])],[(0,[z0,z63,z1,z2,z3,z123,z5]),(0,[z171,z0,z1,z15,z3,z4,z5]),(0,[z0,z1,z2,z3,z590,z4,z5])],[(0,[z0,z1,z2,z3,z4,z591,z5]),(0,[z0,z1,z2,z3,z4,z592,z5]),(0,[z593,z0,z1,z2,z3,z4,z5])],[(0,[z0,z594,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z595,z3,z4,z5]),(0,[z0,z1,z2,z122,z3,z57,z5]),(0,[z0,z1,z2,z3,z4,z5,z596]),(0,[z0,z1,z2,z3,z4,z5,z597]),(0,[z0,z375,z1,z2,z3,z4,z5]),(0,[z598,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z599,z5])],[(0,[z0,z600,z1,z2,z3,z4,z5]),(0,[z0,z1,z46,z2,z53,z4,z5])],[(0,[z212,z1,z2,z3,z78,z4,z5]),(0,[z601,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z602]),(0,[z0,z1,z2,z3,z74,z4,z5]),(0,[z0,z1,z2,z603,z3,z4,z5])],[(0,[z604,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z605]),(0,[z0,z1,z2,z3,z4,z5,z606]),(1,[z0,z1,z3,z4,z5,z335]),(0,[z0,z1,z607,z2,z3,z4,z5]),(0,[z0,z608,z1,z2,z3,z4,z5])],[(0,[z120,z0,z166,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z78,z4,z5]),(0,[z58,z1,z2,z3,z4,z342,z5]),(0,[z0,z1,z2,z609,z3,z4,z5]),(0,[z0,z1,z2,z610,z3,z4,z5]),(0,[z0,z1,z2,z3,z611,z4,z5])]],
   [[(0,[z212,z0,z1,z46,z2,z4,z5]),(0,[z8,z0,z174,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z612,z4,z5]),(0,[z0,z1,z2,z613,z3,z4,z5])],[(0,[z0,z614,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z615]),(0,[z0,z1,z2,z3,z36,z5,z9]),(0,[z0,z1,z304,z2,z3,z5,z34])],[(0,[z0,z204,z2,z3,z4,z130,z5]),(0,[z0,z1,z2,z3,z4,z5,z616])],[(0,[z617,z0,z1,z2,z3,z4,z5]),(1,[z0,z76,z1,z2,z4,z5]),(0,[z0,z1,z2,z53,z122,z4,z5]),(0,[z0,z1,z2,z3,z618,z4,z5]),(0,[z233,z1,z2,z3,z4,z5,z271]),(0,[z162,z0,z1,z2,z3,z99,z5]),(0,[z0,z1,z2,z619,z3,z4,z5]),(0,[z620,z0,z1,z2,z3,z4,z5])],[(1,[z206,z0,z1,z2,z3,z5]),(0,[z162,z0,z35,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z99,z5,z9]),(0,[z0,z1,z621,z2,z3,z4,z5])],[(0,[z0,z1,z622,z2,z3,z4,z5]),(0,[z0,z623,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z123,z4,z5]),(0,[z624,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z625,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z626]),(0,[z0,z1,z2,z3,z627,z4,z5])],[(0,[z0,z84,z1,z85,z3,z4,z5]),(0,[z0,z1,z2,z3,z332,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z628]),(0,[z171,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z629,z5]),(0,[z0,z630,z1,z2,z3,z4,z5])],[(0,[z631,z0,z1,z2,z3,z4,z5]),(0,[z58,z0,z1,z2,z3,z33,z5]),(0,[z632,z0,z1,z2,z3,z4,z5]),(1,[z171,z0,z1,z15,z4,z5]),(0,[z0,z1,z2,z3,z633,z4,z5])]],
   [[(0,[z8,z0,z1,z2,z3,z80,z5]),(0,[z162,z0,z2,z3,z99,z4,z5]),(0,[z0,z433,z2,z3,z81,z4,z5])],[(0,[z0,z1,z2,z3,z634,z4,z5]),(0,[z0,z635,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z636,z4,z5]),(1,[z0,z433,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z637,z4,z5])],[(0,[z212,z0,z1,z52,z2,z4,z5]),(0,[z210,z0,z63,z1,z3,z4,z5])],[(0,[z233,z0,z1,z136,z2,z3,z4]),(0,[z210,z339,z0,z1,z2,z3,z4]),(0,[z0,z35,z2,z85,z3,z4,z5]),(1,[z162,z0,z2,z3,z99,z5]),(0,[z0,z1,z638,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z639,z4,z5]),(0,[z640,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z641,z2,z3,z4,z5]),(0,[z0,z1,z2,z642,z3,z4,z5]),(0,[z0,z1,z304,z2,z3,z4,z5])],[(0,[z8,z1,z2,z3,z80,z4,z5]),(0,[z0,z1,z2,z118,z4,z5,z271]),(0,[z0,z1,z2,z3,z4,z5,z643]),(0,[z644,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z645,z5]),(0,[z0,z1,z2,z646,z3,z4,z5]),(1,[z0,z13,z2,z14,z4,z5]),(0,[z0,z1,z2,z3,z647,z4,z5])],[(0,[z0,z1,z648,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z649,z3,z4,z5]),(0,[z0,z1,z136,z2,z3,z4,z211])],[(0,[z120,z0,z84,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z99,z45,z5]),(0,[z210,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z163,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z650,z5])],[(0,[z87,z0,z174,z2,z3,z4,z5]),(0,[z0,z1,z2,z651,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z652,z5]),(0,[z0,z1,z2,z3,z653,z4,z5]),(0,[z0,z1,z2,z3,z4,z654,z5]),(0,[z0,z1,z2,z655,z3,z4,z5]),(0,[z656,z0,z1,z2,z3,z4,z5])],[(0,[z0,z94,z1,z2,z24,z3,z5])],[(1,[z108,z1,z140,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z606]),(0,[z657,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z658,z4,z5]),(0,[z659,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z3,z74,z4,z5])],[(0,[z8,z0,z1,z2,z3,z342,z5]),(0,[z0,z13,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z660]),(0,[z0,z204,z1,z2,z3,z4,z420]),(0,[z210,z0,z1,z2,z3,z4,z155])],[(0,[z0,z661,z1,z2,z3,z4,z5]),(0,[z0,z1,z662,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z663]),(0,[z0,z1,z53,z26,z3,z4,z5]),(0,[z0,z303,z1,z2,z3,z4,z5])],[(0,[z1,z140,z2,z24,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z664]),(0,[z0,z1,z238,z2,z24,z4,z5]),(0,[z0,z665,z1,z2,z3,z4,z5]),(0,[z666,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z263,z4,z5]),(0,[z0,z1,z2,z3,z4,z667,z5]),(0,[z0,z668,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z669]),(0,[z670,z0,z1,z2,z3,z4,z5]),(0,[z0,z671,z1,z2,z3,z4,z5])],[(0,[z87,z0,z19,z2,z3,z4,z5])],[(0,[z120,z0,z2,z3,z14,z4,z5]),(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z0,z672,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z673])],[(0,[z0,z1,z674,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z675,z4,z5]),(0,[z58,z0,z193,z1,z2,z3,z5]),(0,[z0,z2,z3,z263,z4,z342,z5]),(0,[z0,z1,z676,z2,z3,z4,z5]),(0,[z0,z1,z677,z2,z3,z4,z5]),(0,[z0,z1,z678,z2,z3,z4,z5]),(1,[z0,z169,z2,z3,z4,z5])],[(0,[z120,z0,z2,z3,z4,z130,z5]),(0,[z0,z1,z2,z3,z679,z4,z5]),(0,[z0,z680,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z681,z3,z4,z5]),(0,[z0,z174,z1,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z682,z4,z5])],[(0,[z0,z683,z1,z2,z3,z4,z5]),(0,[z0,z193,z1,z98,z3,z4,z5])]],
   [[(0,[z108,z0,z1,z3,z4,z155,z5]),(0,[z58,z0,z1,z2,z3,z342,z5]),(0,[z331,z0,z1,z3,z4,z5,z271]),(0,[z684,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z685,z2,z3,z4,z5]),(0,[z0,z63,z1,z3,z4,z155,z5]),(0,[z0,z1,z2,z3,z4,z68,z5]),(0,[z0,z1,z2,z3,z686,z4,z5])],[(0,[z0,z386,z1,z2,z3,z4,z5]),(1,[z212,z1,z2,z78,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z687]),(0,[z0,z1,z2,z688,z3,z4,z5])],[(0,[z0,z1,z2,z3,z689,z4,z5]),(0,[z0,z1,z690,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z691])],[(0,[z0,z1,z2,z3,z4,z5,z692]),(0,[z0,z1,z2,z3,z693,z4,z5])],[(0,[z0,z168,z1,z2,z4,z5,z9])],[(1,[z0,z374,z1,z2,z3,z5]),(0,[z0,z1,z2,z122,z3,z5,z606]),(0,[z0,z1,z2,z3,z694,z4,z5]),(0,[z162,z0,z1,z2,z3,z4,z5]),(0,[z0,z375,z1,z2,z3,z4,z420]),(0,[z0,z695,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z696,z4,z5])],[(0,[z0,z697,z1,z2,z3,z4,z5]),(0,[z0,z1,z698,z2,z3,z4,z5]),(0,[z0,z375,z1,z2,z3,z4,z130]),(0,[z0,z1,z2,z3,z4,z5,z420]),(0,[z0,z1,z699,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z700,z4,z5]),(0,[z0,z1,z3,z81,z4,z155,z5]),(0,[z0,z1,z2,z3,z4,z701,z5]),(0,[z0,z1,z702,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z703,z5]),(0,[z0,z1,z2,z704,z3,z4,z5]),(0,[z0,z1,z2,z3,z705,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z120,z371,z2,z3,z4,z5]),(0,[z0,z1,z2,z707,z4,z5]),(0,[z0,z708,z1,z2,z3,z5]),(0,[z0,z709,z2,z3,z4,z5]),(0,[z0,z13,z2,z14,z332,z5]),(0,[z0,z710,z2,z3,z4,z5])],[(0,[z0,z1,z711,z3,z4,z5]),(0,[z0,z1,z712,z3,z4,z5]),(0,[z0,z1,z2,z3,z713,z5]),(0,[z126,z0,z1,z238,z2,z4]),(0,[z58,z1,z2,z3,z714,z5]),(0,[z0,z1,z715,z3,z4,z5]),(0,[z716,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z4,z155,z346])],[(0,[z0,z1,z2,z717,z4,z5]),(0,[z0,z1,z2,z3,z5,z718]),(0,[z0,z719,z2,z3,z4,z5]),(0,[z77,z1,z2,z122,z4,z5]),(0,[z0,z1,z2,z3,z5,z720]),(0,[z210,z0,z1,z2,z229,z4]),(0,[z0,z1,z175,z4,z5,z335]),(0,[z0,z13,z2,z14,z68,z5]),(0,[z0,z1,z721,z3,z4,z5]),(0,[z0,z1,z163,z74,z4,z5])],[(0,[z0,z1,z2,z3,z722,z5]),(0,[z0,z76,z94,z1,z2,z5]),(0,[z233,z1,z2,z3,z48,z271]),(0,[z0,z1,z2,z5,z723,z9])]],
   [[(0,[z0,z1,z724,z3,z4,z5]),(0,[z0,z1,z128,z2,z4,z47]),(0,[z0,z1,z3,z4,z5,z725]),(0,[z0,z1,z726,z3,z4,z5]),(0,[z0,z1,z3,z48,z5,z335]),(0,[z162,z0,z2,z3,z274,z5]),(0,[z0,z1,z3,z123,z155,z5])],[(0,[z0,z1,z2,z3,z4,z727]),(0,[z728,z20,z2,z3,z4,z5]),(0,[z0,z729,z1,z2,z4,z5]),(0,[z126,z0,z208,z2,z3,z4]),(0,[z0,z1,z2,z730,z4,z5]),(1,[z0,z2,z3,z731,z5])],[(0,[z0,z1,z2,z3,z4,z732]),(0,[z0,z1,z2,z10,z4,z5]),(0,[z0,z1,z2,z3,z733,z5]),(0,[z171,z0,z1,z15,z4,z5]),(0,[z0,z1,z387,z3,z4,z155])],[(0,[z728,z1,z2,z3,z4,z5]),(0,[z0,z84,z379,z3,z4,z5]),(0,[z0,z2,z3,z14,z68,z5]),(0,[z0,z1,z2,z163,z4,z5]),(0,[z0,z1,z2,z3,z4,z734]),(0,[z0,z1,z2,z44,z45,z5])]],
   [[(0,[z0,z1,z2,z735,z4,z5]),(0,[z0,z1,z3,z4,z155,z369]),(0,[z0,z1,z2,z736,z4,z5]),(0,[z0,z737,z2,z3,z4,z5]),(0,[z233,z331,z1,z3,z4,z271]),(0,[z1,z2,z3,z4,z5,z738]),(0,[z0,z1,z2,z3,z731,z5])],[(0,[z126,z108,z0,z1,z3,z4]),(0,[z0,z739,z2,z3,z4,z5]),(0,[z0,z1,z304,z2,z3,z515]),(0,[z537,z0,z1,z2,z4,z47]),(0,[z0,z1,z98,z3,z81,z5]),(0,[z0,z1,z2,z3,z5,z740])],[(0,[z0,z1,z2,z3,z741,z5]),(0,[z0,z1,z2,z742,z4,z5]),(0,[z0,z208,z2,z23,z3,z4]),(0,[z0,z1,z175,z2,z4,z5]),(0,[z0,z743,z2,z3,z4,z5]),(1,[z0,z744,z3,z4,z5]),(0,[z0,z1,z15,z745,z4,z5])],[(0,[z87,z2,z3,z4,z253,z5]),(0,[z0,z746,z2,z3,z4,z5]),(0,[z0,z1,z747,z2,z4,z5]),(0,[z0,z1,z748,z3,z4,z5]),(0,[z0,z1,z2,z3,z749,z5]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z171,z0,z1,z163,z4,z5]),(0,[z0,z751,z2,z3,z4,z5]),(0,[z0,z303,z1,z752,z2,z3])]],
   [[(0,[z0,z1,z753,z3,z4,z5]),(0,[z210,z239,z0,z1,z3,z4]),(0,[z0,z1,z754,z3,z4,z5]),(0,[z210,z171,z0,z1,z4,z47]),(0,[z0,z1,z2,z3,z755,z4]),(0,[z0,z1,z163,z26,z4,z5])],[(0,[z0,z1,z2,z756,z3,z5]),(0,[z0,z757,z2,z3,z4,z5]),(0,[z0,z1,z744,z3,z4,z5]),(0,[z0,z13,z2,z14,z4,z5]),(0,[z0,z758,z2,z3,z4,z5]),(0,[z0,z1,z136,z4,z155,z7])],[(0,[z206,z120,z20,z2,z3,z5]),(0,[z77,z121,z2,z122,z4,z5]),(0,[z0,z744,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z759,z5]),(0,[z0,z105,z2,z3,z36,z5]),(0,[z0,z1,z3,z4,z734,z211])],[(0,[z760,z0,z1,z3,z4,z5]),(0,[z120,z374,z20,z2,z3,z5]),(0,[z0,z1,z2,z3,z761,z5]),(0,[z0,z1,z2,z3,z762,z5]),(0,[z0,z2,z3,z4,z763,z5])]],
   [[(0,[z0,z2,z764,z3,z4,z5]),(0,[z0,z1,z2,z3,z765,z5]),(0,[z0,z1,z2,z3,z766,z5]),(0,[z0,z767,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z768]),(0,[z0,z168,z169,z2,z5,z9]),(0,[z137,z0,z1,z3,z4,z47])],[(0,[z0,z1,z2,z769,z3,z4]),(0,[z0,z1,z98,z151,z3,z5]),(0,[z339,z1,z2,z32,z3,z4]),(0,[z0,z770,z1,z3,z4,z5]),(0,[z0,z169,z2,z3,z5,z9]),(0,[z0,z1,z752,z2,z3,z33])],[(0,[z58,z296,z2,z3,z342,z5]),(0,[z0,z2,z3,z771,z4,z5])],[(0,[z108,z1,z140,z3,z4,z5]),(0,[z77,z1,z2,z772,z4,z5]),(0,[z0,z71,z2,z3,z4,z5]),(0,[z0,z773,z2,z3,z4,z5])]],
   [[(0,[z0,z203,z3,z4,z5,z335]),(0,[z0,z1,z118,z4,z5,z335]),(0,[z0,z1,z3,z74,z16,z4]),(0,[z0,z433,z98,z3,z81,z5]),(0,[z0,z1,z2,z102,z4,z774])],[(0,[z0,z1,z2,z775,z3,z4]),(0,[z126,z0,z386,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z776]),(0,[z331,z0,z3,z4,z152,z5]),(0,[z0,z1,z103,z3,z5,z335]),(0,[z171,z0,z1,z745,z4,z5])],[(0,[z0,z1,z2,z3,z777,z5]),(0,[z210,z0,z1,z3,z4,z539]),(1,[z0,z1,z3,z5,z740])],[(0,[z162,z0,z2,z3,z273,z5]),(0,[z0,z1,z52,z74,z4,z5]),(0,[z137,z0,z1,z3,z102,z4])]],
   [[(0,[z0,z1,z2,z3,z5,z778]),(0,[z0,z1,z779,z3,z4,z5]),(0,[z8,z1,z244,z2,z3,z5]),(0,[z233,z1,z2,z118,z4,z271]),(0,[z0,z84,z744,z3,z4,z5]),(0,[z0,z780,z2,z3,z4,z5])],[(0,[z0,z1,z781,z2,z3,z5]),(0,[z0,z94,z1,z2,z23,z3]),(0,[z0,z121,z2,z3,z5,z606]),(0,[z8,z1,z2,z3,z714,z5]),(0,[z0,z1,z103,z2,z118,z5]),(0,[z0,z309,z2,z3,z36,z5]),(0,[z0,z1,z3,z4,z5,z740]),(0,[z0,z303,z1,z304,z2,z3])],[(0,[z120,z20,z2,z3,z4,z5]),(0,[z0,z1,z782,z2,z3,z5]),(0,[z0,z76,z1,z30,z2,z5]),(0,[z108,z1,z783,z3,z4,z5]),(0,[z0,z1,z2,z784,z3,z5]),(0,[z58,z2,z3,z263,z342,z5]),(0,[z233,z1,z2,z3,z4,z271]),(0,[z0,z193,z1,z3,z5,z628]),(0,[z171,z0,z1,z26,z4,z5])],[(0,[z0,z1,z2,z3,z785,z4]),(0,[z0,z203,z103,z2,z3,z5]),(0,[z0,z1,z2,z3,z786,z5]),(0,[z0,z169,z2,z3,z4,z5])]],
   [[(0,[z0,z2,z3,z159,z4,z5]),(0,[z0,z1,z787,z3,z4,z5]),(0,[z0,z1,z2,z788,z3,z5]),(0,[z0,z35,z3,z682,z4,z5]),(0,[z0,z1,z2,z3,z5,z723])],[(0,[z108,z1,z3,z4,z5,z83]),(0,[z0,z1,z2,z3,z4,z789]),(0,[z0,z166,z2,z790,z4,z5])],[(0,[z0,z1,z2,z3,z4,z791]),(0,[z1,z2,z3,z4,z5,z792]),(0,[z0,z1,z3,z4,z5,z234]),(0,[z0,z793,z2,z3,z4,z5]),(0,[z0,z169,z2,z3,z45,z5]),(0,[z794,z1,z2,z3,z4,z5])],[(0,[z0,z795,z1,z2,z3,z5]),(0,[z0,z1,z30,z2,z23,z3]),(0,[z0,z796,z1,z3,z4,z5]),(0,[z0,z13,z2,z790,z4,z5]),(0,[z644,z210,z0,z1,z3,z4]),(0,[z1,z2,z3,z4,z5,z797])]],
   [[(0,[z0,z1,z2,z3,z798,z5]),(0,[z0,z2,z3,z4,z799,z5]),(0,[z0,z1,z2,z800,z4,z5]),(0,[z212,z1,z2,z78,z4,z5]),(0,[z77,z2,z122,z159,z4,z5]),(0,[z0,z63,z35,z3,z4,z5]),(0,[z801,z1,z2,z3,z4,z5]),(0,[z0,z1,z745,z2,z4,z5]),(0,[z0,z168,z1,z2,z5,z723]),(0,[z0,z1,z752,z2,z3,z34])],[(0,[z0,z1,z2,z802,z4,z5]),(0,[z0,z803,z2,z3,z4,z5]),(0,[z0,z84,z85,z3,z4,z5]),(1,[z0,z2,z790,z4,z5]),(0,[z0,z804,z2,z3,z4,z5]),(0,[z0,z1,z52,z26,z4,z5]),(0,[z0,z1,z136,z3,z4,z734]),(0,[z0,z805,z2,z3,z4,z5]),(0,[z137,z0,z1,z53,z102,z4])],[(0,[z87,z2,z3,z133,z4,z5]),(0,[z0,z806,z2,z3,z4,z5]),(0,[z8,z0,z296,z2,z3,z5]),(0,[z0,z1,z2,z3,z807,z5]),(0,[z0,z1,z2,z808,z4,z5]),(0,[z0,z1,z2,z3,z809,z5])],[(0,[z0,z1,z238,z2,z23,z4]),(0,[z0,z1,z2,z3,z48,z5]),(0,[z1,z2,z3,z714,z342,z5]),(0,[z0,z3,z4,z152,z5,z335]),(0,[z0,z695,z2,z3,z99,z5]),(0,[z0,z1,z2,z3,z810,z5]),(0,[z0,z811,z2,z3,z4,z5]),(0,[z0,z1,z2,z44,z5,z723])]],
   [[(0,[z0,z374,z1,z2,z3,z5]),(0,[z0,z812,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z813,z5]),(0,[z0,z386,z2,z23,z3,z4]),(0,[z0,z2,z3,z4,z814,z5]),(0,[z0,z815,z2,z3,z4,z5]),(0,[z816,z0,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z734]),(0,[z0,z1,z136,z163,z4,z155])],[(0,[z0,z1,z2,z3,z817,z5]),(0,[z0,z1,z818,z3,z4,z5]),(0,[z55,z126,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z57,z5]),(0,[z0,z1,z2,z819,z3,z4])],[(0,[z0,z1,z2,z820,z4,z5]),(0,[z0,z94,z1,z2,z3,z5]),(0,[z0,z2,z3,z48,z152,z5]),(0,[z0,z744,z85,z3,z4,z5]),(0,[z0,z1,z46,z2,z4,z774])]],
   [[(0,[z0,z1,z821,z3,z4,z5]),(0,[z331,z0,z203,z3,z4,z5]),(0,[z0,z2,z3,z245,z36,z5]),(0,[z0,z1,z745,z3,z4,z5]),(0,[z0,z822,z2,z3,z4,z5])],[(0,[z1,z2,z783,z3,z4,z5]),(0,[z0,z1,z3,z4,z155,z597]),(0,[z0,z35,z744,z3,z4,z5]),(0,[z0,z1,z2,z53,z4,z142])],[(0,[z0,z1,z823,z3,z4,z5]),(0,[z0,z824,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z825]),(0,[z55,z76,z1,z24,z4,z5]),(0,[z0,z2,z3,z4,z5,z826]),(0,[z0,z1,z2,z4,z5,z827])],[(0,[z0,z1,z2,z3,z828,z5]),(0,[z656,z1,z2,z122,z4,z5]),(0,[z0,z1,z2,z3,z4,z829]),(0,[z0,z830,z1,z2,z4,z5]),(0,[z0,z1,z136,z2,z4,z7])]],
   [[(0,[z120,z0,z374,z2,z3,z5]),(0,[z0,z208,z2,z3,z4,z5]),(0,[z58,z1,z2,z3,z342,z5]),(0,[z0,z1,z831,z3,z4,z5]),(0,[z0,z1,z2,z655,z45,z5]),(0,[z0,z375,z198,z3,z4,z420])],[(0,[z0,z1,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z832,z4]),(0,[z0,z2,z3,z4,z5,z833]),(0,[z0,z1,z2,z3,z5,z834]),(1,[z1,z2,z772,z4,z5]),(0,[z0,z1,z835,z3,z4,z5]),(0,[z0,z1,z2,z836,z4,z5]),(0,[z0,z1,z2,z3,z837,z5]),(0,[z838,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z839,z5]),(0,[z0,z1,z2,z4,z5,z840]),(0,[z0,z1,z136,z2,z229,z4]),(0,[z210,z0,z1,z3,z123,z5]),(0,[z0,z166,z2,z3,z68,z5]),(0,[z510,z0,z174,z2,z3,z5]),(0,[z0,z841,z1,z2,z3,z5]),(0,[z0,z71,z168,z2,z5,z9]),(0,[z0,z842,z2,z3,z4,z5])],[(0,[z0,z843,z1,z2,z3,z5]),(0,[z0,z2,z3,z99,z591,z5]),(0,[z0,z1,z2,z3,z844,z5]),(0,[z0,z845,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z846,z5]),(0,[z0,z847,z2,z3,z4,z5]),(0,[z0,z98,z2,z3,z100,z5])]],
   [[(0,[z0,z1,z238,z2,z4,z5]),(0,[z77,z1,z2,z138,z4,z5]),(0,[z0,z1,z848,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z849]),(0,[z0,z2,z3,z731,z36,z5]),(0,[z0,z850,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z851,z5]),(0,[z0,z852,z1,z2,z3,z5]),(0,[z0,z853,z2,z3,z4,z5]),(0,[z0,z1,z854,z3,z4,z5])],[(0,[z0,z1,z855,z3,z4,z5]),(0,[z0,z76,z1,z2,z23,z4]),(0,[z856,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z16,z4]),(0,[z0,z857,z2,z3,z4,z5]),(0,[z0,z858,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z774,z47])],[(0,[z0,z1,z2,z3,z859,z5]),(0,[z55,z1,z24,z3,z4,z5]),(0,[z0,z1,z2,z860,z4,z5]),(0,[z331,z0,z1,z118,z4,z5]),(0,[z0,z1,z2,z861,z4,z5]),(0,[z0,z1,z3,z4,z5,z352]),(0,[z0,z1,z98,z3,z5,z740])]],
   [[(0,[z126,z0,z76,z1,z2,z4]),(0,[z0,z1,z862,z3,z4,z5]),(0,[z0,z863,z2,z3,z4,z5]),(0,[z210,z0,z1,z3,z4,z211]),(0,[z0,z168,z1,z2,z5,z9])],[(0,[z0,z1,z2,z864,z4,z5]),(0,[z331,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z865,z4,z5]),(0,[z0,z1,z866,z3,z4,z5]),(0,[z0,z1,z2,z867,z4,z5]),(0,[z0,z1,z2,z868,z4,z5]),(0,[z0,z1,z869,z3,z4,z5])],[(0,[z0,z1,z2,z870,z4,z5]),(0,[z0,z871,z2,z3,z4,z5]),(0,[z0,z1,z2,z772,z4,z5]),(0,[z0,z872,z2,z3,z4,z5]),(0,[z339,z1,z2,z3,z4,z873]),(0,[z0,z1,z2,z874,z4,z5]),(0,[z171,z0,z1,z3,z16,z4]),(0,[z0,z1,z2,z875,z4,z5])],[(0,[z0,z174,z2,z3,z111,z5]),(0,[z0,z1,z876,z3,z4,z5]),(0,[z0,z877,z2,z3,z4,z5]),(0,[z0,z1,z878,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z879]),(0,[z8,z1,z2,z3,z80,z5]),(0,[z162,z0,z2,z3,z731,z5])]],
   [[(0,[z0,z84,z330,z3,z4,z5]),(0,[z0,z1,z2,z880,z4,z5])],[(0,[z87,z19,z2,z3,z4,z5]),(0,[z0,z63,z744,z3,z4,z5]),(0,[z0,z2,z236,z790,z4,z5])],[(0,[z0,z1,z3,z4,z5,z335]),(0,[z0,z1,z2,z881,z3,z4]),(0,[z0,z1,z2,z882,z3,z5]),(0,[z0,z1,z2,z3,z4,z883]),(0,[z0,z193,z1,z3,z701,z5])],[(0,[z0,z1,z2,z3,z4,z884]),(0,[z0,z885,z1,z2,z3,z4]),(0,[z0,z174,z453,z2,z3,z5]),(0,[z0,z1,z2,z3,z886,z5]),(0,[z171,z0,z1,z15,z16,z4])]],
   [[(0,[z0,z1,z2,z3,z887,z5]),(0,[z0,z1,z888,z2,z3,z4]),(0,[z0,z1,z52,z646,z4,z5]),(0,[z1,z2,z122,z772,z4,z5]),(0,[z0,z1,z2,z889,z4,z5]),(0,[z0,z1,z2,z3,z890,z5]),(0,[z0,z1,z2,z891,z3,z5]),(0,[z0,z2,z3,z4,z892,z5])],[(0,[z0,z893,z2,z3,z4,z5]),(0,[z0,z1,z2,z894,z4,z5])],[(0,[z0,z2,z3,z895,z4,z5]),(0,[z0,z1,z2,z3,z896,z5]),(0,[z0,z1,z2,z3,z4,z70]),(0,[z0,z1,z2,z434,z102,z4])],[(0,[z0,z76,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z64,z5])]],
   [[(0,[z206,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z123,z5]),(0,[z1,z2,z897,z3,z4,z5]),(0,[z0,z2,z3,z731,z4,z5]),(0,[z0,z22,z1,z3,z4,z5]),(0,[z898,z0,z1,z3,z4,z5]),(0,[z0,z2,z3,z899,z4,z5])],[(0,[z126,z0,z1,z2,z3,z4]),(0,[z126,z0,z94,z1,z2,z3]),(0,[z0,z900,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z901]),(0,[z0,z1,z2,z3,z902,z5]),(0,[z1,z2,z3,z714,z4,z5]),(0,[z0,z1,z103,z2,z3,z5]),(0,[z8,z1,z641,z2,z3,z5])],[(0,[z0,z903,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z904,z5]),(0,[z0,z1,z2,z53,z462,z4]),(0,[z0,z905,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z906]),(0,[z0,z1,z3,z4,z5,z907]),(0,[z0,z193,z1,z79,z3,z5]),(0,[z0,z1,z3,z4,z5,z908]),(0,[z909,z0,z1,z3,z4,z5]),(0,[z0,z375,z2,z3,z4,z910]),(0,[z0,z1,z3,z5,z740,z194]),(0,[z0,z2,z3,z4,z911,z5])]],
   [[(0,[z0,z1,z2,z3,z912,z5]),(0,[z0,z1,z2,z3,z913,z5]),(0,[z0,z1,z2,z914,z4,z5]),(0,[z0,z1,z2,z3,z915,z5])],[(0,[z0,z2,z916,z3,z4,z5]),(0,[z212,z1,z2,z569,z4,z5]),(0,[z0,z2,z3,z159,z57,z5]),(0,[z0,z433,z2,z3,z4,z5])],[(0,[z0,z121,z2,z3,z4,z5]),(0,[z0,z1,z2,z917,z4,z5]),(0,[z55,z1,z783,z3,z4,z5]),(0,[z0,z76,z208,z2,z4,z5]),(0,[z0,z1,z918,z2,z3,z4]),(0,[z0,z1,z3,z81,z5,z362]),(0,[z0,z919,z2,z3,z4,z5])],[(0,[z0,z386,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z920]),(0,[z162,z0,z2,z3,z99,z5]),(0,[z171,z0,z1,z15,z4,z70])]],
   [[(0,[z0,z2,z228,z14,z4,z5]),(0,[z0,z1,z2,z3,z5,z921]),(0,[z212,z1,z2,z772,z4,z5]),(0,[z0,z922,z2,z3,z4,z5]),(0,[z923,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z440,z47]),(0,[z0,z1,z2,z53,z102,z4])],[(0,[z120,z728,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z924,z5]),(0,[z0,z2,z790,z3,z4,z5]),(0,[z0,z1,z925,z2,z4,z5])],[(0,[z0,z1,z2,z926,z3,z4]),(0,[z210,z0,z1,z3,z4,z664]),(0,[z0,z1,z2,z927,z3,z5]),(0,[z0,z928,z2,z3,z4,z5]),(0,[z233,z1,z2,z3,z4,z873]),(0,[z0,z84,z2,z3,z64,z5]),(0,[z0,z1,z2,z3,z4,z929]),(0,[z0,z2,z3,z930,z4,z5])],[(0,[z0,z1,z931,z2,z4,z5]),(0,[z0,z166,z2,z236,z4,z5]),(0,[z0,z1,z98,z3,z682,z5]),(0,[z0,z193,z1,z3,z5,z194]),(0,[z0,z193,z1,z3,z5,z740]),(0,[z210,z0,z1,z3,z689,z4])]],
   [[(0,[z0,z1,z932,z2,z3,z4]),(0,[z0,z933,z2,z3,z4,z5]),(0,[z0,z1,z934,z2,z4,z5]),(0,[z0,z1,z2,z3,z935,z4]),(0,[z0,z98,z3,z81,z100,z5]),(0,[z210,z0,z1,z3,z4,z201])],[(0,[z0,z1,z936,z3,z4,z5]),(0,[z0,z1,z2,z3,z937,z5]),(0,[z87,z407,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z938]),(0,[z58,z0,z296,z2,z3,z5]),(0,[z0,z1,z2,z939,z4,z5]),(0,[z0,z940,z1,z2,z4,z5]),(0,[z0,z1,z941,z3,z4,z5])],[(0,[z0,z1,z2,z3,z942,z5]),(0,[z0,z1,z745,z52,z4,z5]),(0,[z171,z0,z1,z4,z5,z310]),(0,[z0,z1,z2,z943,z4,z5])],[(0,[z0,z1,z2,z3,z5,z944]),(0,[z55,z94,z1,z24,z3,z5]),(0,[z8,z1,z2,z3,z5,z214])]],
   [[(0,[z0,z1,z2,z3,z945,z5]),(0,[z0,z946,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z606]),(0,[z233,z1,z2,z229,z4,z271]),(0,[z0,z1,z2,z947,z4,z5]),(0,[z0,z948,z2,z3,z4,z5]),(0,[z0,z949,z2,z3,z4,z5])],[(0,[z0,z1,z950,z3,z4,z5]),(1,[z1,z783,z3,z4,z5]),(0,[z1,z2,z3,z80,z714,z5]),(0,[z0,z1,z2,z951,z4,z5]),(0,[z0,z174,z2,z3,z36,z5]),(0,[z0,z377,z1,z2,z5,z9]),(0,[z0,z952,z2,z3,z4,z5]),(0,[z210,z0,z433,z3,z4,z5]),(1,[z0,z1,z3,z4,z734]),(0,[z0,z1,z953,z3,z4,z5]),(1,[z0,z1,z752,z2,z3])],[(0,[z954,z0,z1,z3,z4,z5]),(0,[z58,z1,z2,z3,z383,z5]),(0,[z955,z0,z1,z2,z4,z5])],[(0,[z19,z728,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z5,z956]),(0,[z0,z2,z3,z4,z5,z957]),(0,[z58,z371,z1,z2,z3,z5]),(0,[z0,z958,z2,z3,z4,z5]),(0,[z0,z1,z304,z752,z2,z3])],[(0,[z55,z1,z30,z24,z3,z5]),(0,[z0,z1,z2,z3,z5,z959]),(0,[z77,z1,z2,z122,z5,z606]),(0,[z58,z1,z2,z3,z215,z5]),(0,[z0,z203,z2,z118,z4,z5]),(0,[z0,z198,z1,z3,z4,z5]),(0,[z0,z1,z2,z960,z4,z5]),(0,[z0,z399,z2,z3,z99,z5]),(0,[z0,z375,z2,z3,z4,z420])],[(0,[z0,z76,z386,z2,z4,z5]),(0,[z137,z0,z1,z3,z4,z5])],[(0,[z0,z166,z2,z380,z4,z5]),(0,[z0,z203,z2,z3,z4,z5]),(0,[z87,z0,z374,z2,z3,z5]),(0,[z58,z560,z1,z2,z3,z5]),(0,[z0,z961,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z873]),(0,[z0,z175,z2,z4,z152,z5]),(0,[z0,z1,z2,z962,z4,z5])]],
   [[(0,[z55,z1,z238,z24,z4,z5]),(0,[z126,z0,z1,z30,z2,z3]),(0,[z1,z2,z3,z772,z4,z5]),(0,[z331,z0,z1,z103,z3,z5]),(0,[z0,z1,z2,z3,z4,z910]),(0,[z0,z1,z136,z3,z4,z155]),(0,[z0,z1,z42,z2,z4,z47])],[(0,[z0,z963,z2,z3,z4,z5]),(0,[z0,z964,z2,z3,z4,z5]),(0,[z0,z1,z965,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z723])],[(0,[z55,z126,z1,z24,z3,z4]),(0,[z0,z1,z783,z3,z4,z5]),(0,[z0,z1,z53,z26,z102,z4])],[(0,[z0,z1,z3,z4,z5,z966]),(0,[z0,z1,z967,z2,z3,z5]),(0,[z0,z1,z2,z23,z3,z4]),(0,[z0,z1,z2,z968,z4,z5]),(0,[z0,z969,z2,z3,z4,z5]),(0,[z331,z0,z1,z3,z48,z5]),(0,[z0,z35,z2,z3,z64,z5])]],
   [[(0,[z0,z1,z970,z3,z4,z5]),(0,[z0,z208,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z971,z5]),(0,[z0,z1,z972,z3,z4,z5]),(0,[z0,z1,z136,z3,z4,z310])],[(0,[z0,z2,z3,z4,z152,z5]),(0,[z0,z973,z2,z3,z4,z5])],[(1,[z728,z2,z3,z4,z5]),(0,[z0,z1,z974,z3,z4,z5]),(0,[z0,z1,z2,z975,z4,z5]),(0,[z0,z2,z976,z3,z4,z5]),(0,[z0,z977,z2,z3,z4,z5]),(0,[z233,z1,z103,z2,z3,z271]),(0,[z1,z2,z3,z4,z340,z873]),(0,[z0,z2,z790,z14,z4,z5]),(0,[z978,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z979]),(1,[z0,z1,z2,z5,z723])],[(0,[z0,z375,z2,z3,z4,z38]),(0,[z0,z208,z238,z2,z4,z5]),(0,[z0,z1,z2,z3,z980,z5]),(0,[z0,z2,z3,z4,z910,z420])]],
   [[(0,[z0,z1,z2,z3,z33,z500]),(0,[z0,z1,z2,z90,z5,z9]),(0,[z0,z1,z2,z3,z981,z5]),(0,[z0,z1,z2,z45,z5,z723])],[(0,[z0,z1,z2,z3,z982,z5]),(1,[z1,z2,z3,z4,z873]),(0,[z0,z1,z2,z790,z4,z5]),(1,[z0,z1,z745,z4,z5])],[(0,[z55,z208,z24,z3,z4,z5]),(0,[z0,z1,z983,z3,z4,z5]),(0,[z0,z63,z35,z3,z64,z5]),(0,[z984,z1,z2,z3,z4,z5])],[(0,[z0,z296,z2,z3,z4,z5]),(0,[z120,z432,z2,z3,z4,z5]),(0,[z0,z63,z35,z3,z123,z5]),(0,[z0,z985,z2,z3,z4,z5])]],
   [[(0,[z120,z319,z2,z3,z4,z5]),(0,[z0,z986,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z987]),(0,[z0,z2,z988,z3,z4,z5]),(0,[z0,z203,z175,z2,z4,z5]),(0,[z0,z1,z103,z175,z2,z5]),(0,[z0,z1,z2,z118,z48,z5]),(0,[z0,z1,z2,z4,z5,z7])],[(0,[z1,z783,z24,z3,z4,z5]),(0,[z0,z1,z46,z2,z4,z553]),(0,[z0,z1,z2,z989,z4,z5])],[(0,[z55,z321,z1,z3,z4,z5]),(0,[z0,z1,z990,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z991]),(0,[z233,z1,z2,z10,z4,z271]),(0,[z331,z339,z0,z1,z3,z4]),(0,[z0,z1,z992,z3,z4,z5]),(0,[z0,z993,z1,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z910]),(0,[z0,z1,z3,z4,z5,z994])],[(0,[z0,z728,z2,z3,z4,z5]),(0,[z0,z94,z1,z238,z2,z5]),(0,[z0,z600,z2,z3,z36,z5]),(0,[z995,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z996,z4,z5])]],
   [[(0,[z357,z1,z2,z78,z4,z5]),(0,[z0,z1,z2,z102,z4,z457]),(0,[z0,z997,z2,z3,z4,z5]),(0,[z0,z377,z2,z14,z4,z5]),(0,[z0,z698,z2,z3,z36,z5]),(0,[z0,z1,z26,z3,z4,z5]),(0,[z998,z0,z2,z3,z4,z5]),(0,[z0,z1,z999,z3,z4,z5])],[(0,[z1,z140,z783,z3,z4,z5]),(0,[z0,z1000,z2,z3,z4,z5]),(0,[z0,z1001,z1,z2,z3,z5]),(0,[z0,z1,z3,z81,z5,z740])],[(0,[z0,z1,z2,z1002,z3,z4]),(0,[z0,z1,z2,z4,z5,z1003]),(0,[z0,z1,z2,z3,z4,z1004]),(0,[z1005,z0,z1,z3,z4,z5]),(0,[z233,z1,z175,z2,z4,z271]),(0,[z0,z1,z2,z3,z4,z873]),(0,[z0,z1006,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1007]),(0,[z0,z1,z2,z3,z1008,z5]),(0,[z0,z1,z2,z3,z33,z34])],[(0,[z0,z2,z3,z263,z4,z5]),(0,[z0,z1,z2,z3,z4,z1009]),(0,[z0,z94,z208,z2,z3,z5]),(0,[z8,z97,z1,z2,z3,z5]),(0,[z233,z331,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z1010,z5]),(0,[z0,z2,z3,z99,z731,z5]),(0,[z0,z1,z1011,z3,z4,z5]),(0,[z1012,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z33,z352,z34])]],
   [[(0,[z0,z1013,z2,z3,z4,z5]),(0,[z1,z2,z772,z78,z4,z5]),(0,[z0,z174,z2,z3,z731,z5]),(0,[z0,z1014,z2,z3,z4,z5]),(0,[z0,z193,z2,z3,z100,z5])],[(0,[z0,z1,z30,z238,z2,z5]),(0,[z0,z1,z1015,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1016]),(0,[z1017,z0,z2,z3,z4,z5]),(0,[z0,z1,z46,z2,z4,z47])],[(0,[z0,z1018,z1,z2,z3,z5]),(0,[z0,z1,z2,z1019,z4,z5]),(0,[z77,z1,z2,z122,z57,z5]),(1,[z1,z2,z3,z714,z5]),(0,[z0,z103,z2,z3,z152,z5]),(0,[z0,z1,z2,z3,z1020,z4]),(0,[z0,z378,z2,z3,z36,z5]),(0,[z0,z375,z3,z4,z234,z420])],[(0,[z0,z2,z3,z159,z5,z606]),(0,[z0,z121,z2,z3,z57,z5]),(0,[z0,z50,z2,z3,z36,z5]),(0,[z0,z1021,z1,z2,z3,z5]),(0,[z1022,z0,z1,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z1023,z4,z5]),(0,[z0,z1,z2,z1024,z4,z5]),(0,[z0,z1,z2,z229,z4,z5]),(0,[z0,z1025,z2,z3,z4,z5]),(0,[z0,z1,z1026,z2,z4,z5]),(0,[z162,z0,z485,z2,z3,z5]),(0,[z0,z1,z2,z3,z332,z5]),(0,[z1027,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1028]),(0,[z0,z166,z2,z246,z4,z5]),(0,[z0,z22,z1,z3,z33,z34])],[(0,[z1029,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z278,z36,z5]),(0,[z0,z1,z2,z3,z4,z1030]),(0,[z0,z1,z3,z4,z155,z734]),(0,[z0,z1,z2,z3,z4,z774])],[(0,[z0,z1,z2,z3,z1031,z5]),(0,[z233,z321,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z68,z5]),(0,[z0,z1,z2,z3,z1032,z5]),(0,[z0,z433,z3,z4,z155,z5])],[(0,[z368,z0,z174,z2,z3,z5]),(0,[z171,z0,z1,z277,z4,z5]),(0,[z0,z1,z175,z2,z48,z5]),(0,[z0,z1,z136,z113,z3,z4]),(0,[z0,z1,z3,z4,z5,z1033])]],
   [[(0,[z120,z545,z2,z3,z4,z5]),(0,[z87,z728,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1034]),(0,[z212,z1,z690,z2,z4,z5]),(0,[z77,z398,z1,z2,z4,z5]),(0,[z0,z2,z1035,z3,z4,z5]),(0,[z0,z1,z2,z1036,z4,z5]),(0,[z233,z203,z2,z3,z4,z271]),(0,[z0,z2,z118,z4,z152,z5]),(0,[z0,z1,z3,z4,z5,z1037])],[(0,[z0,z1,z2,z1038,z3,z4]),(0,[z1039,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z5,z1040]),(0,[z1041,z1,z2,z3,z4,z5]),(0,[z210,z0,z1,z3,z4,z455]),(0,[z210,z0,z1,z3,z4,z734]),(0,[z0,z1042,z1,z3,z4,z5])],[(0,[z0,z35,z588,z3,z4,z5]),(0,[z1043,z0,z1,z3,z4,z5]),(1,[z0,z1,z2,z4,z774])],[(0,[z0,z386,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z714,z5]),(0,[z0,z2,z3,z4,z100,z5]),(0,[z0,z1,z2,z3,z1044,z5]),(0,[z171,z0,z1,z2,z4,z70]),(0,[z0,z1,z1045,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z5,z1046]),(0,[z233,z1,z3,z4,z335,z271]),(0,[z0,z84,z251,z3,z4,z5]),(0,[z0,z1,z2,z3,z1047,z5]),(0,[z210,z0,z1,z3,z4,z145]),(0,[z0,z1,z752,z2,z3,z4])],[(0,[z0,z1,z2,z1048,z4,z5]),(0,[z0,z1,z2,z1049,z4,z5]),(0,[z339,z1,z2,z3,z4,z340]),(0,[z0,z2,z3,z4,z5,z1050]),(0,[z0,z1,z227,z2,z4,z47])],[(0,[z55,z1,z23,z24,z3,z4]),(0,[z0,z386,z238,z2,z4,z5]),(0,[z233,z2,z3,z4,z152,z271]),(0,[z331,z0,z1,z175,z4,z5]),(0,[z1051,z0,z1,z2,z3,z5]),(0,[z0,z1,z745,z74,z4,z5])],[(0,[z0,z94,z386,z2,z3,z5]),(0,[z0,z1,z2,z118,z4,z5]),(0,[z0,z1052,z2,z3,z4,z5]),(0,[z0,z1,z1053,z3,z4,z5]),(0,[z210,z0,z1,z129,z3,z4]),(0,[z0,z1,z2,z4,z5,z1054]),(0,[z0,z63,z3,z4,z5,z43]),(0,[z171,z0,z1,z434,z4,z5]),(0,[z210,z0,z1,z3,z4,z328]),(0,[z0,z1,z2,z53,z4,z774])]],
   [[(0,[z0,z1,z2,z1055,z4,z5]),(0,[z0,z1056,z2,z3,z4,z5]),(0,[z0,z1,z752,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1057]),(0,[z0,z1,z1058,z3,z4,z5]),(0,[z0,z1,z2,z1059,z4,z5]),(0,[z55,z386,z24,z3,z4,z5]),(0,[z0,z1,z2,z1060,z4,z5]),(0,[z0,z1,z3,z4,z5,z1061]),(0,[z0,z1062,z2,z3,z4,z5]),(0,[z0,z203,z2,z3,z48,z5]),(0,[z0,z1063,z2,z3,z4,z5]),(0,[z0,z1,z1064,z3,z4,z5])],[(0,[z0,z1,z2,z1065,z4,z5]),(0,[z0,z1,z2,z3,z1066,z5]),(0,[z0,z1,z2,z1067,z4,z5]),(0,[z0,z1,z2,z454,z45,z5]),(0,[z0,z1,z52,z2,z4,z70])],[(0,[z87,z2,z3,z686,z4,z5]),(0,[z0,z1,z2,z1068,z4,z5]),(0,[z0,z1,z2,z1069,z4,z5]),(0,[z1,z2,z3,z4,z873,z271]),(0,[z0,z1,z2,z3,z1070,z5]),(0,[z0,z1,z1071,z3,z4,z5]),(0,[z210,z0,z1,z2,z4,z7]),(0,[z0,z1,z2,z4,z5,z774])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 552) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 552).take 481) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1033)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [552, 481] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 98).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 98).take 30).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [98, 30] = true :=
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

end PEqualNP.Outside.L_meta_85077

theorem PEqualNP.Outside.L_meta_85077 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3934830720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85077.solve