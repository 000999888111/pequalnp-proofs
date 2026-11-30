import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83551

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
  Nat.testBit (3939033216 * 2 ^ 32 + 3925917696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0422bc1e1de1b7c2#64 ++ 0xa0845783c3bc36f8#64 ++ 0x7de7fc3e3fe3ffc5#64 ++ 0xefbcff87c7fc7ff8#64 : BitVec 256),
   (0x220985eec2ec70d9#64 ++ 0x844130bdd85d8e1b#64 ++ 0x9eb98fffc3fc71fe#64 ++ 0xb3d731fff87f8e3f#64 : BitVec 256),
   (0x11360ec16f778168#64 ++ 0x6226c1d82deef02d#64 ++ 0xd7fe0fc3ffff81ff#64 ++ 0x3affc1f87ffff03f#64 : BitVec 256),
   (0x809dd003b41adbb0#64 ++ 0x1013ba0076835b76#64 ++ 0xe77ff003fc3fffff#64 ++ 0xfceffe007f87ffff#64 : BitVec 256),
   (0x705f6f74003f6c00#64 ++ 0x0e0bedee8007ed80#64 ++ 0x787ffffc003ffe07#64 ++ 0xcf0fffff8007ffc0#64 : BitVec 256),
   (0x0ffffbbbfb800000#64 ++ 0x01ffff777f700000#64 ++ 0x7fbfffffffc00000#64 ++ 0x0ff7fffffff80000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00022c1400212400 0x0000458280042480 0x7867fc3c0023fe05 0xcf0cff8780047fc0

def z1 : W := mkw 0x0bdd43a1e2000000 0x017ba8743c400000 0x021803c1c0000000 0x0043007838000000

def z2 : W := mkw 0x0ffffbbbfb800000 0x01ffff777f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z3 : W := mkw 0x11360ec16f778168 0x6226c1d82deef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z4 : W := mkw 0x220985eec2ec70d9 0x844130bdd85d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z5 : W := mkw 0x705f6f74003f6c00 0x0e0bedee8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z6 : W := mkw 0x809dd003b41adbb0 0x1013ba0076835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z7 : W := mkw 0x0400b01e10803682 0x80801603c21006d0 0x2801f03c00007e00 0xc5003e0780000fc0

def z8 : W := mkw 0x0422bc1e1de1b7c2 0xa0845783c3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z9 : W := mkw 0x1536bedf7ff7b7ea 0xe2a6d7dbeffef6fd 0xffffffffffffffff 0xffffffffffffffff

def z10 : W := mkw 0x8094400120120820 0x1012880024024104 0x0000000000000000 0x0000000000000000

def z11 : W := mkw 0x0422bc1a1de18140 0x2084578343bc3028 0x7de7fc3e3fe381c5 0x2fbcff87c7fc7038

def z12 : W := mkw 0x8ffffbbbff9adbb0 0x11ffff777ff35b76 0xffffffffffffffff 0xffffffffffffffff

def z13 : W := mkw 0x11220ec04f658148 0x622441d809ecb029 0x55e60fc23fe381c5 0x2abcc1f847fc7038

def z14 : W := mkw 0x04bffc1fbde1b7c2 0xa097ff83f7bc36f8 0x7ffffc3fffe3ffc5 0xefffff87fffc7ff8

def z15 : W := mkw 0x009dd003b0000000 0x0013ba0076000000 0x673ff003fc000000 0x0ce7fe007f800000

def z16 : W := mkw 0x505f6a10001b4c00 0x0a0bed4200036980 0x607ff000003ffe07 0xcc0ffe000007ffc0

def z17 : W := mkw 0x100004440477b7ea 0xe2000088808ef6fd 0x80400000003fffff 0xf00800000007ffff

def z18 : W := mkw 0x1000044000370000 0x020000880006e000 0x00400000003f8007 0x000800000007f000

def z19 : W := mkw 0x30000444047ff1f9 0xe6000088808ffe3f 0x80400000003ff1ff 0xb00800000007fe3f

def z20 : W := mkw 0x0420900a19800000 0x0084120143300000 0x058000023fc00000 0x00b0000047f80000

def z21 : W := mkw 0x84bff81bbd9adbb0 0x1097ff0377b35b76 0xfffffc3fffffffff 0xffffff87ffffffff

def z22 : W := mkw 0x0000040000600040 0x00000080000c0008 0x14a00c0203e001c4 0x22940180407c0038

def z23 : W := mkw 0x15363a113d138722 0x62a6c74227a270e4 0x614670003c038e01 0x4c28ce00078071c0

def z24 : W := mkw 0x0620908adfc093db 0xa0c412115bf8127b 0x87800003ffc001f8 0x30f000007ff8003f

def z25 : W := mkw 0x262bbdfedfedf7db 0xa4c577bfdbfdbefb 0xffffffffffffffff 0xffffffffffffffff

def z26 : W := mkw 0x1ffffffbfbe50048 0x63ffffff7f7ca009 0x7fbfffffffc00000 0x0ff7fffffff80000

def z27 : W := mkw 0x0200008842c00049 0x8040001108580009 0x0080000003c00000 0x0010000000780000

def z28 : W := mkw 0x111402c162160028 0x422280582c42c005 0x821803c1c01c003a 0x1043007838038007

def z29 : W := mkw 0x705d4360001e4800 0x0e0ba86c0003c900 0x001803c0001c0002 0x0003007800038000

def z30 : W := mkw 0x0014000120000000 0x0002800024000000 0x473e0003fc000000 0x08e7c0007f800000

def z31 : W := mkw 0x220005ec42e42049 0x844000bd885c8409 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z32 : W := mkw 0x8089d00290085a90 0x10113a0052010b52 0x2001f00000007e00 0xc4003e0000000fc0

def z33 : W := mkw 0x8089d0029408db90 0x10113a0052811b72 0x6567f0023c23ffc5 0xecacfe0047847ff8

def z34 : W := mkw 0x005f6b3000000000 0x000bed6600000000 0x783ffffc00000000 0x0f07ffff80000000

def z35 : W := mkw 0x0420900a1dc093c2 0xa084120143b81278 0x058000023fc001c0 0x20b0000047f80038

def z36 : W := mkw 0x1df67a113d138120 0x63becf4227a27024 0x614670003c038001 0x0c28ce0007807000

def z37 : W := mkw 0x0fb69a8bfb800000 0x01f6d3517f700000 0x57be0fc3ffc00000 0x0af7c1f87ff80000

def z38 : W := mkw 0x0200808ac2c010d9 0x804010115858021b 0x86800003c3c001f8 0x30d000007878003f

def z39 : W := mkw 0x5476fe1e1df3bfc2 0xaa8edfc3c3be77f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z40 : W := mkw 0x1ffffbfbfb960028 0x43ffff7f7f72c005 0xffbfffffffdc003a 0x1ff7fffffffb8007

def z41 : W := mkw 0x0fa991abfb800000 0x01f532357f700000 0x1fb98fffffc00000 0x03f731fffff80000

def z42 : W := mkw 0xf0000444043fffb0 0x1e0000888087fff6 0x80400000003fffff 0xf00800000007ffff

def z43 : W := mkw 0x00220c000d618140 0x2004418001ac3028 0x55e60c023fe381c5 0x2abcc18047fc7038

def z44 : W := mkw 0x0014000120120020 0x0002800024024004 0x82180001c01c003a 0x1043000038038007

def z45 : W := mkw 0x8000000004128b20 0x1000000000825164 0x0040000000038e01 0x40080000000071c0

def z46 : W := mkw 0x71622ff44b652448 0x6e2c45fe896ca489 0x18800ffc03c00000 0x031001ff80780000

def z47 : W := mkw 0x809dd003b01a5ab0 0x1013ba0076034b56 0xa219f001c01c7e3a 0xd4433e0038038fc7

def z48 : W := mkw 0x020981aac2800000 0x0041303558500000 0x1eb98fffc3c00000 0x03d731fff8780000

def z49 : W := mkw 0x80000000041adbb0 0x1000000000835b76 0x80400000003fffff 0xf00800000007ffff

def z50 : W := mkw 0x00809003b0000000 0x0010120076000000 0x07000003fc000000 0x00e000007f800000

def z51 : W := mkw 0x232985efefecf1f9 0xe46530bdfdfd9e3f 0x9fb98ffffffc71fe 0xb3f731ffffff8e3f

def z52 : W := mkw 0x062bb9badb800000 0x00c577375b700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z53 : W := mkw 0x00220cc04f658148 0x2004419809ecb029 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z54 : W := mkw 0x8df67a113d128b20 0x11becf4227a25164 0x614670003c038e01 0x4c28ce00078071c0

def z55 : W := mkw 0x0fe9f1bbfb800000 0x01fd3e377f700000 0x2f81f03fffc00000 0x05f03e07fff80000

def z56 : W := mkw 0x725feffec2ff7cd9 0x8e4bfdffd85fef9b 0xfeffffffc3ffffff 0xffdffffff87fffff

def z57 : W := mkw 0x009dd003b4009380 0x0013ba0076801270 0x677ff003fc23ffc5 0xeceffe007f847ff8

def z58 : W := mkw 0x100004c046778168 0x6200009808cef02d 0x96f80fc3c3ff81ff 0x32df01f8787ff03f

def z59 : W := mkw 0x0fa2bc9fffe1b7c2 0xa1f45793fffc36f8 0x7fe7fc3fffe3ffc5 0xeffcff87fffc7ff8

def z60 : W := mkw 0x0f2000884b800000 0x01e4001109700000 0x0080000003c00000 0x0010000000780000

def z61 : W := mkw 0x0422bc1e19e136c2 0xa0845783c33c26d8 0x3881fc3c03c07e00 0xc7103f8780780fc0

def z62 : W := mkw 0x747f6f7c09ff6c42 0xae8fedef813fed88 0x78fffffc03fffe07 0xcf1fffff807fffc0

def z63 : W := mkw 0x220981aec2887091 0x84413035d8510e12 0x1eb98fffc3c07000 0x83d731fff8780e00

def z64 : W := mkw 0x0f622bb84b800000 0x01ec457709700000 0x18800ffc03c00000 0x031001ff80780000

def z65 : W := mkw 0x10160e4000370000 0x0202c1c80006e000 0x507e0fc0003f8007 0x0a0fc1f80007f000

def z66 : W := mkw 0x6049613400086c00 0x0c092c2680010d80 0x2801f03c00007e00 0xc5003e0780000fc0

def z67 : W := mkw 0x70000444047fffc2 0xae000088808ffff8 0x00400000003fffc7 0xe00800000007fff8

def z68 : W := mkw 0x747fff7e1dffffc2 0xae8fffefc3bffff8 0x7dfffffe3fffffc7 0xefbfffffc7fffff8

def z69 : W := mkw 0x2ec9f5fed2ec70d9 0x85d93ebfda5d8e1b 0xbeb9ffffc3fc71fe 0xb7d73ffff87f8e3f

def z70 : W := mkw 0x0422bc1e19a12400 0x00845783c3342480 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z71 : W := mkw 0x7ffffffffbbf6c00 0x0fffffffff77ed80 0x7ffffffffffffe07 0xcfffffffffffffc0

def z72 : W := mkw 0xffffffffffbfffb0 0x1ffffffffff7fff6 0xffffffffffffffff 0xffffffffffffffff

def z73 : W := mkw 0x8094500134128b20 0x10128a0026825164 0x614670003c038e01 0x4c28ce00078071c0

def z74 : W := mkw 0xa28995eff6ecf3f9 0x945132bdfedd9e7f 0x9fb98ffffffc71fe 0xb3f731ffffff8e3f

def z75 : W := mkw 0x809d4001a01a4830 0x1013a80034034906 0xe27ff001c03ffe3f 0xdc4ffe003807ffc7

def z76 : W := mkw 0x000004c042640048 0x00000098084c8009 0x96b80fc3c3fc01fe 0x32d701f8787f803f

def z77 : W := mkw 0x0ec9f13a90800000 0x01d93e2752100000 0x2801f03c00000000 0x05003e0780000000

def z78 : W := mkw 0x605d6134001a6c00 0x0c0bac2680034d80 0x687ff03c003ffe07 0xcd0ffe078007ffc0

def z79 : W := mkw 0x002000000d408140 0x2004000001a81028 0x058000023fc001c0 0x20b0000047f80038

def z80 : W := mkw 0x11160ec162370028 0x4222c1d82c46e005 0xd27e0fc1c03f803f 0x1a4fc1f83807f007

def z81 : W := mkw 0x0000900214009380 0x0000120042801270 0x6567f0023c23ffc5 0xecacfe0047847ff8

def z82 : W := mkw 0x04222c1c09e12442 0xa0844583813c2488 0x18800c3c03c00000 0x0310018780780000

def z83 : W := mkw 0x01360ec16b640048 0x0026c1d82d6c8009 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z84 : W := mkw 0x80dffb33b41adbb0 0x101bff6676835b76 0xff7ffffffc3fffff 0xffefffffff87ffff

def z85 : W := mkw 0x84abfc1e9de9ffd2 0xb0957f83d3bd3ffa 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z86 : W := mkw 0x20090564002c6000 0x040120ac80058c00 0x18398ffc003c7006 0x830731ff80078e00

def z87 : W := mkw 0xf0df6f75a03f6c30 0x1e1bedeeb407ed86 0xfa7ffffdc03ffe3f 0xdf4fffffb807ffc7

def z88 : W := mkw 0x020985eac2e40048 0x004130bd585c8009 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z89 : W := mkw 0x1ffffffbfff78168 0x63ffffff7ffef02d 0xffffffffffff81ff 0x3ffffffffffff03f

def z90 : W := mkw 0x0fa0908bfb800000 0x01f412117f700000 0x07800003ffc00000 0x00f000007ff80000

def z91 : W := mkw 0x7000044400252400 0x0e0000888004a480 0x0000000000000000 0x0000000000000000

def z92 : W := mkw 0x1ffffffffff7b7ea 0xe3fffffffffef6fd 0xffffffffffffffff 0xffffffffffffffff

def z93 : W := mkw 0x70422f7400252400 0x0e0845ee8004a480 0x18000ffc00000000 0x030001ff80000000

def z94 : W := mkw 0xf0dfff77b43fffb0 0x1e1bffeef687fff6 0xff7ffffffc3fffff 0xffefffffff87ffff

def z95 : W := mkw 0x724baffec2ed74d9 0x8e4975ffd85dae9b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z96 : W := mkw 0x0536ba9b7b800000 0x00a6d7536f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z97 : W := mkw 0x20000444006c70d9 0x84000088800d8e1b 0x80000000003c71fe 0xb000000000078e3f

def z98 : W := mkw 0x2ffffffffbec70d9 0x85ffffffff7d8e1b 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z99 : W := mkw 0x70422f74003f6c00 0x0e0845ee8007ed80 0x18400ffc003ffe07 0xc30801ff8007ffc0

def z100 : W := mkw 0x60496574002c6c00 0x0c092cae80058d80 0x3839fffc003c7e06 0xc7073fff80078fc0

def z101 : W := mkw 0x0422b81a19800000 0x0084570343300000 0x7da7fc3e3fc00000 0x0fb4ff87c7f80000

def z102 : W := mkw 0x0fffffbfffe1b7c2 0xa1fffff7fffc36f8 0x7fffffffffe3ffc5 0xeffffffffffc7ff8

def z103 : W := mkw 0x707f6f740d7fed40 0x2e0fedee81affda8 0x7dfffffe3fffffc7 0xefbfffffc7fffff8

def z104 : W := mkw 0x012000816b000000 0x002400102d600000 0x07800003ffc00000 0x00f000007ff80000

def z105 : W := mkw 0x0ffffb3bb9800000 0x01ffff6777300000 0x6907f03c3c000000 0x0d20fe0787800000

def z106 : W := mkw 0x0ec9f13e90803682 0x81d93e27d21006d0 0x2801f03c00007e00 0xc5003e0780000fc0

def z107 : W := mkw 0x220905e0c26c4059 0x044120bc184d880b 0x96b80fc3c3fc01fe 0x32d701f8787f803f

def z108 : W := mkw 0x110002c042040008 0x4220005808408001 0x000003c000000000 0x0000007800000000

def z109 : W := mkw 0x047ffb3a19800000 0x008fff6743300000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z110 : W := mkw 0x15222edc4be5244a 0xe2a445db897ca489 0x18800ffc03c00000 0x031001ff80780000

def z111 : W := mkw 0x54767a101d138f02 0x2a8ecf4203a271e0 0x614670003c038e01 0x4c28ce00078071c0

def z112 : W := mkw 0x0422bc1e19e12442 0xa0845783c33c2488 0x7da7fc3e3fc00000 0x0fb4ff87c7f80000

def z113 : W := mkw 0x012004c16f648168 0x602400982dec902d 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z114 : W := mkw 0xe0c9f13690087e90 0x1c193e26d2010fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z115 : W := mkw 0x001d8003a41ad1b0 0x0003b00074835a36 0xc77f8003fc3ff1ff 0xb8eff0007f87fe3f

def z116 : W := mkw 0xa29dd12fb49afbb1 0x9453ba25f6935f76 0xef7ff03ffc3fffff 0xfdeffe07ff87ffff

def z117 : W := mkw 0x113402c16f568168 0x622680582dead02d 0x879803c3ffdc01fa 0x30f300787ffb803f

def z118 : W := mkw 0x0009800280085090 0x0001300050010a12 0x86398003c03c71fe 0xb0c7300078078e3f

def z119 : W := mkw 0x220005ec42e42049 0x844000bd885c8409 0x18800ffc03c00000 0x031001ff80780000

def z120 : W := mkw 0x11360ac16f178128 0x6226c1582de2f025 0xc35e03c1fc1f803b 0x186bc0783f83f007

def z121 : W := mkw 0x11362ed56f77a568 0x6226c5daadeef4ad 0xffffffffffffffff 0xffffffffffffffff

def z122 : W := mkw 0x0014000124128120 0x0002800024825024 0xc77e0003fc3f81ff 0x38efc0007f87f03f

def z123 : W := mkw 0x00000404006030c0 0x80000080800c0618 0x00000000002071c4 0xa000000000040e38

def z124 : W := mkw 0x200b2d74002d6400 0x040165ae8005ac80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z125 : W := mkw 0x15362edd6ff7a56a 0xe2a6c5dbadfef4ad 0xdffe0fffffff81ff 0x3bffc1fffffff03f

def z126 : W := mkw 0x0d622a1009000000 0x01ac454201200000 0x0000000000000000 0x0000000000000000

def z127 : W := mkw 0x0eebf93a99800000 0x01dd7f2753300000 0x7da7fc3e3fc00000 0x0fb4ff87c7f80000

def z128 : W := mkw 0x725fef7e80bf7c91 0x8e4bfdefd017ef92 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z129 : W := mkw 0x50566e5000370c00 0x0a0acdca0006e180 0x707e7fc0003f8e07 0x4e0fcff80007f1c0

def z130 : W := mkw 0x50566a1000130c00 0x0a0acd4200026180 0x6046700000038e01 0x4c08ce00000071c0

def z131 : W := mkw 0x000004040461b7c2 0xa0000080808c36f8 0x004000000023ffc5 0xe008000000047ff8

def z132 : W := mkw 0x919dd2c3f61edbb8 0x5233ba587ec3db77 0xe77ff3c3fc3fffff 0xfceffe787f87ffff

def z133 : W := mkw 0x01360a816f128120 0x0026c1502de25024 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z134 : W := mkw 0x10160e4004778168 0x6202c1c8008ef02d 0xd07e0fc0003f81ff 0x3a0fc1f80007f03f

def z135 : W := mkw 0x11360a012d138120 0x6226c14025a27024 0x414600003c038001 0x0828c00007807000

def z136 : W := mkw 0x717f6ff44b7f6c48 0x6e2fedfe896fed89 0x78fffffc03fffe07 0xcf1fffff807fffc0

def z137 : W := mkw 0x7dff7f75393f6c00 0x0fbfefeea727ed80 0x797ffffc3c3ffe07 0xcf2fffff8787ffc0

def z138 : W := mkw 0x033f8babeb800000 0x0067f1757d700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z139 : W := mkw 0x909fde43b43fdbb0 0x1213fbc87687fb76 0xf77fffc3fc3fffff 0xfeeffff87f87ffff

def z140 : W := mkw 0x70000444047fed68 0x6e000088808ffdad 0x80400000003fffff 0xf00800000007ffff

def z141 : W := mkw 0x717f6ff56f7fed68 0x6e2fedfeadeffdad 0xffffffffffffffff 0xffffffffffffffff

def z142 : W := mkw 0x70562f7400372400 0x0e0ac5ee8006e480 0x587e0ffc003f8007 0x0b0fc1ff8007f000

def z143 : W := mkw 0x01360a816b000000 0x0026c1502d600000 0x57be0fc3ffc00000 0x0af7c1f87ff80000

def z144 : W := mkw 0x80bfdc03bd7bdbf0 0x3017fb8077af7b7e 0xf7fffc03ffffffff 0xfeffff807fffffff

def z145 : W := mkw 0x0ffdd3abfb800000 0x01ffba757f700000 0x079803c3ffc00000 0x00f300787ff80000

def z146 : W := mkw 0x0200848ec2e030d9 0x80401091d85c061b 0x9ea18c3fc3e071fc 0xb3d43187f87c0e3f

def z147 : W := mkw 0x001dc002801a5890 0x0003b80050034b12 0xe67ff003c03fffff 0xfccffe007807ffff

def z148 : W := mkw 0x8ffffbbbff928b20 0x11ffff777ff25164 0x7fffffffffc38e01 0x4ffffffffff871c0

def z149 : W := mkw 0x7ffffbfbfb9e4800 0x0fffff7f7f73c900 0x7fbfffffffdc0002 0x0ff7fffffffb8000

def z150 : W := mkw 0x8eddf13bb49adbb0 0x11dbbe2776935b76 0xef7ff03ffc3fffff 0xfdeffe07ff87ffff

def z151 : W := mkw 0x8080500010000a00 0x10100a0002000140 0x2000700000000e00 0x44000e00000001c0

def z152 : W := mkw 0x0000800a00800000 0x0000100140100000 0x1ca18c3e03c00000 0x03943187c0780000

def z153 : W := mkw 0x26222dfc4be5244b 0xa4c445bf897ca489 0x18800ffc03c00000 0x031001ff80780000

def z154 : W := mkw 0x042238101d018702 0x2084470203a030e0 0x614670003c038e01 0x4c28ce00078071c0

def z155 : W := mkw 0x220901e0c20c4019 0x0441203c18418803 0x821803c1c01c003a 0x1043007838038007

def z156 : W := mkw 0x2209812e80887091 0x84413025d0110e12 0x0801803c00007000 0x8100300780000e00

def z157 : W := mkw 0x705d4764003f6c00 0x0e0ba8ec8007ed80 0x005803c0003ffe07 0xc00b00780007ffc0

def z158 : W := mkw 0x333f0fe1ef7fc179 0x6667e1fc3deff82f 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z159 : W := mkw 0x0009012000000000 0x0001202400000000 0x18398ffc00000000 0x030731ff80000000

def z160 : W := mkw 0x00566a1000000000 0x000acd4200000000 0x6006700000000000 0x0c00ce0000000000

def z161 : W := mkw 0x000094061461b7c2 0xa0001280c28c36f8 0x6567f0023c23ffc5 0xecacfe0047847ff8

def z162 : W := mkw 0xf05f6f74043fffb0 0x1e0bedee8087fff6 0xf87ffffc003fffff 0xff0fffff8007ffff

def z163 : W := mkw 0xa289d12e90887a91 0x94513a25d2110f52 0x2801f03c00007e00 0xc5003e0780000fc0

def z164 : W := mkw 0x009d4001a0000000 0x0013a80034000000 0x02180001c0000000 0x0043000038000000

def z165 : W := mkw 0x0000900210001280 0x0000120042000250 0x2001f00000007e00 0xc4003e0000000fc0

def z166 : W := mkw 0x7ffffffffbff7cd9 0x8fffffffff7fef9b 0xffffffffffffffff 0xffffffffffffffff

def z167 : W := mkw 0x220985eec2e42049 0x844130bdd85c8409 0x1eb98fffc3c00000 0x03d731fff8780000

def z168 : W := mkw 0x220981eac2cc50d9 0x8441303d58598a1b 0x869803c3c3dc01fa 0x30d30078787b803f

def z169 : W := mkw 0x0f62bbba5b800000 0x01ec57774b700000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z170 : W := mkw 0x809d4001a01a4830 0x1013a80034034906 0x82180001c01c003a 0x1043000038038007

def z171 : W := mkw 0x0422b81a1dc197c2 0xa084570343b832f8 0x65c670023fc38fc1 0x6cb8ce0047f871f8

def z172 : W := mkw 0x8094d003b4129bb0 0x10129a0076825376 0xe7467003fc038ff9 0x7ce8ce007f8071ff

def z173 : W := mkw 0x0fbdd08bfb800000 0x01f7ba117f700000 0x67bff003ffc00000 0x0cf7fe007ff80000

def z174 : W := mkw 0xd0d67a1134138f20 0x1a1acf42268271e4 0x614670003c038e01 0x4c28ce00078071c0

def z175 : W := mkw 0x8000000000085a90 0x1000000000010b52 0x0000000000007e00 0xc000000000000fc0

def z176 : W := mkw 0x646bfd3e1de9ffc2 0xac8d7fa7c3bd3ff8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z177 : W := mkw 0x01360e816f618140 0x2026c1d02dec3028 0x57fe0fc3ffe381c5 0x2affc1f87ffc7038

def z178 : W := mkw 0x333f8fefeffff1f9 0xe667f1fdfdfffe3f 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z179 : W := mkw 0x725f6ffc42ff6c49 0x8e4bedff885fed89 0x78fffffc03fffe07 0xcf1fffff807fffc0

def z180 : W := mkw 0x91bf4ec1ef7fc978 0x7237e9d83deff92f 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z181 : W := mkw 0x7fffffffffffed68 0x6ffffffffffffdad 0xffffffffffffffff 0xffffffffffffffff

def z182 : W := mkw 0x1000044000650048 0x62000088000ca009 0x0000000000000000 0x0000000000000000

def z183 : W := mkw 0x70000444003f6c00 0x0e0000888007ed80 0x00400000003ffe07 0xc00800000007ffc0

def z184 : W := mkw 0x2209012080084011 0x0441202410010802 0x0000000000000000 0x0000000000000000

def z185 : W := mkw 0x0df67a1139000000 0x01becf4227200000 0x610670003c000000 0x0c20ce0007800000

def z186 : W := mkw 0x8ffffbbbfb885a90 0x11ffff777f710b52 0x7fbfffffffc07e00 0xcff7fffffff80fc0

def z187 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z188 : W := mkw 0x00149003341293a0 0x0002920066825274 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z189 : W := mkw 0x012000816f408168 0x602400102de8102d 0x87800003ffc001f8 0x30f000007ff8003f

def z190 : W := mkw 0x11368ecf6ff7b1e8 0xe226d1d9edfef63d 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z191 : W := mkw 0x15363ed17f77876a 0x62a6c7da2feef0ed 0xf7fe7fc3ffff8fff 0x7effcff87ffff1ff

def z192 : W := mkw 0x0002281000010400 0x0000450200002080 0x6046700000038e01 0x4c08ce00000071c0

def z193 : W := mkw 0xf1fffff7ff7ffff8 0x7e3ffffeffefffff 0xffffffffffffffff 0xffffffffffffffff

def z194 : W := mkw 0x001d4000001a4800 0x0003a80000034900 0x607ff000003ffe07 0xcc0ffe000007ffc0

def z195 : W := mkw 0x2ec9f13e90887091 0x85d93e27d2110e12 0x2801f03c00007000 0x85003e0780000e00

def z196 : W := mkw 0x20098446806c70d9 0x84013088d00d8e1b 0x86398003c03c71fe 0xb0c7300078078e3f

def z197 : W := mkw 0x91bfdec3ff7fdbf8 0x7237fbd87feffb7f 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z198 : W := mkw 0x0dff7b3139000000 0x01bfef6627200000 0x793ffffc3c000000 0x0f27ffff87800000

def z199 : W := mkw 0x11360e012d738160 0x6226c1c025ae702c 0x55e60c023fe381c5 0x2abcc18047fc7038

def z200 : W := mkw 0x0df67a113d018702 0x21becf4227a030e0 0x614670003c038e01 0x4c28ce00078071c0

def z201 : W := mkw 0x0000000004018702 0x20000000008030e0 0x0040000000038e01 0x40080000000071c0

def z202 : W := mkw 0x745fff7e10bf7e82 0x8e8bffefc217efd0 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z203 : W := mkw 0x01220c816f618168 0x602441902dec302d 0xd7e60c03ffe381fd 0x3afcc1807ffc703f

def z204 : W := mkw 0x8489f01e90887e92 0x90913e03d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z205 : W := mkw 0x1000044004778168 0x62000088008ef02d 0x80400000003f81ff 0x300800000007f03f

def z206 : W := mkw 0x809dd003b4128b20 0x1013ba0076825164 0x677ff003fc038e01 0x4ceffe007f8071c0

def z207 : W := mkw 0x801d4000041adbb0 0x1003a80000835b76 0xe07ff000003fffff 0xfc0ffe000007ffff

def z208 : W := mkw 0x11bfdec3ff778168 0x6237fbd87feef02d 0xf7ffffc3ffff81ff 0x3efffff87ffff03f

def z209 : W := mkw 0x809dd003b41adbb0 0x1013ba0076835b76 0x6147f0003c03fe01 0xcc28fe0007807fc0

def z210 : W := mkw 0x0ac9412080000000 0x0159282410000000 0x0000000000000000 0x0000000000000000

def z211 : W := mkw 0x01360a816f408168 0x6026c1502de8102d 0xd7be0fc3ffc001f8 0x3af7c1f87ff8003f

def z212 : W := mkw 0x33220fec4be52049 0xe66441fd897ca409 0x18800ffc03c00000 0x031001ff80780000

def z213 : W := mkw 0x04223c101d618742 0x2084478203ac30e8 0x75e67c023fe38fc5 0x6ebccf8047fc71f8

def z214 : W := mkw 0x505f6b3000130c00 0x0a0bed6600026180 0x787ffffc00038e01 0x4f0fffff800071c0

def z215 : W := mkw 0x042bbc1e9de9f7d2 0xa0857783d3bd3efa 0xfffffc3fffffffff 0xffffff87ffffffff

def z216 : W := mkw 0x220981eac28c4019 0x0441303d58518803 0x9eb98fffc3dc003a 0x13d731fff87b8007

def z217 : W := mkw 0x0dfffa13b9000000 0x01bfff4277200000 0x673ff003fc000000 0x0ce7fe007f800000

def z218 : W := mkw 0x0422ac1e09e134c2 0xa0845583c13c2698 0x1ca18c3e03e071c4 0xa3943187c07c0e38

def z219 : W := mkw 0x8fffffbffffbfff2 0xb1fffff7ffff7ffe 0xffffffffffffffff 0xffffffffffffffff

def z220 : W := mkw 0x11360ac16b160028 0x4226c1582d62c005 0xd7be0fc3ffdc003a 0x1af7c1f87ffb8007

def z221 : W := mkw 0x0422b81a1d809380 0x0084570343b01270 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z222 : W := mkw 0x0b4003a042000000 0x0168007408400000 0x000003c000000000 0x0000007800000000

def z223 : W := mkw 0x2209856e80ec70d9 0x844130add01d8e1b 0x8801803c003c71fe 0xb100300780078e3f

def z224 : W := mkw 0x705f6f74047fed68 0x6e0bedee808ffdad 0xf87ffffc003fffff 0xff0fffff8007ffff

def z225 : W := mkw 0x111406c166778168 0x622280d82ccef02d 0x825803c1c03f81ff 0x304b00783807f03f

def z226 : W := mkw 0x0f622fbc4be12442 0xa1ec45f7897c2488 0x18800ffc03c00000 0x031001ff80780000

def z227 : W := mkw 0x0000100014008300 0x0000020002801060 0x614670003c038e01 0x4c28ce00078071c0

def z228 : W := mkw 0x11220ec04b650048 0x622441d8096ca009 0x10800fc003c00000 0x021001f800780000

def z229 : W := mkw 0x809d5001b41acb30 0x1013aa0036835966 0xe35e7001fc1f8e3b 0x5c6bce003f83f1c7

def z230 : W := mkw 0x0000840e00e030c0 0x80001081c01c0618 0x1ca18c3e03e071c4 0xa3943187c07c0e38

def z231 : W := mkw 0x0df6fa1b39800000 0x01bedf4367300000 0x7da7fc3e3fc00000 0x0fb4ff87c7f80000

def z232 : W := mkw 0x84bffc1fbdfbfff2 0xb097ff83f7bf7ffe 0xfffffc3fffffffff 0xffffff87ffffffff

def z233 : W := mkw 0x70160e44003f6c00 0x0e02c1c88007ed80 0x507e0fc0003ffe07 0xca0fc1f80007ffc0

def z234 : W := mkw 0x020985aec2e030c0 0x804130b5d85c0618 0x1eb98fffc3e071c4 0xa3d731fff87c0e38

def z235 : W := mkw 0x0000800e00803080 0x80001001c0100610 0x0801803c00007000 0x8100300780000e00

def z236 : W := mkw 0x8bdd43a1e21a4830 0x117ba8743c434906 0x821803c1c01c003a 0x1043007838038007

def z237 : W := mkw 0x0200800a80801091 0x8040100150100212 0x0000000000000000 0x0000000000000000

def z238 : W := mkw 0x1ffffffbfbb70000 0x03ffffff7f76e000 0x7fffffffffff8007 0x0ffffffffffff000

def z239 : W := mkw 0x00222c140d61a540 0x2004458281ac34a8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z240 : W := mkw 0xa29dd5eff6fefbf9 0x9453babdfedfdf7f 0xffffffffffffffff 0xffffffffffffffff

def z241 : W := mkw 0x74622f7c09e52442 0xae8c45ef813ca488 0x18800ffc03c00000 0x031001ff80780000

def z242 : W := mkw 0x0422bc1e19e030c0 0x80845783c33c0618 0x7da7fc3e3fe071c4 0xafb4ff87c7fc0e38

def z243 : W := mkw 0x1522bede5fe5b7ca 0xe2a457dbcbfcb6f9 0x7de7fffe3fe3ffc5 0xefbcffffc7fc7ff8

def z244 : W := mkw 0x0fff7bb1fb000000 0x01ffef763f600000 0x631e73c1fc000000 0x0c63ce783f800000

def z245 : W := mkw 0x8422bc1e1dfbfff2 0xb0845783c3bf7ffe 0xfde7fc3e3fffffff 0xffbcff87c7ffffff

def z246 : W := mkw 0x1436be5e1df7b7c2 0xa286d7cbc3bef6f8 0x7dfffffe3fffffc7 0xefbfffffc7fffff8

def z247 : W := mkw 0x80809003b40093b0 0x1010120076801276 0x87000003fc0001f8 0x30e000007f80003f

def z248 : W := mkw 0x80800001a0000030 0x1010000034000006 0x82000001c0000038 0x1040000038000007

def z249 : W := mkw 0x80809003b41adbb0 0x1010120076835b76 0x87400003fc3fffff 0xf0e800007f87ffff

def z250 : W := mkw 0x0000008042400048 0x0000001008480009 0x86800003c3c001f8 0x30d000007878003f

def z251 : W := mkw 0x321f8feec2ff70d9 0x8643f1fdd85fee1b 0xdeff8fffc3fff1ff 0xbbdff1fff87ffe3f

def z252 : W := mkw 0x043ffc1e1dfbffc2 0xa087ff83c3bf7ff8 0x7dfffc3e3fffffc7 0xefbfff87c7fffff8

def z253 : W := mkw 0x220084cec2ec70d9 0x84401099d85d8e1b 0x86800003c3fc71fe 0xb0d00000787f8e3f

def z254 : W := mkw 0x0420940e1de0b3c2 0xa0841281c3bc1678 0x1da18c3e3fe071c4 0xa3b43187c7fc0e38

def z255 : W := mkw 0x5ffffbbbfb930c00 0x0bffff777f726180 0x7fffffffffc38e01 0x4ffffffffff871c0

def z256 : W := mkw 0x11369ec37f7793e8 0x6226d3d86feef27d 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z257 : W := mkw 0x0ec9f1bad2800000 0x01d93e375a500000 0x3eb9ffffc3c00000 0x07d73ffff8780000

def z258 : W := mkw 0x84bff813bd1bdfb2 0x3097ff0277a37bf6 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z259 : W := mkw 0x1000000004138120 0x6200000000827024 0x0040000000038001 0x0008000000007000

def z260 : W := mkw 0x005f6f3400212400 0x000bede680042480 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z261 : W := mkw 0x220985eec2ac6000 0x044130bdd8558c00 0x1eb98fffc3fc7006 0x83d731fff87f8e00

def z262 : W := mkw 0x2fffffffffedf7db 0xa5fffffffffdbefb 0xffffffffffffffff 0xffffffffffffffff

def z263 : W := mkw 0x5054420000120800 0x0a0a884000024100 0x0000000000000000 0x0000000000000000

def z264 : W := mkw 0x0ffffbbbff809380 0x01ffff777ff01270 0x7fffffffffe3ffc5 0xeffffffffffc7ff8

def z265 : W := mkw 0x717f6ff56b3f6c00 0x0e2fedfead67ed80 0x7ffffffffffffe07 0xcfffffffffffffc0

def z266 : W := mkw 0x0ff6fa9bfb800000 0x01fedf537f700000 0x67867003ffc00000 0x0cf0ce007ff80000

def z267 : W := mkw 0x8280908bf6c093f9 0x905012117ed8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z268 : W := mkw 0xf4ffff7fbdfffff2 0xbe9fffeff7bffffe 0xffffffffffffffff 0xffffffffffffffff

def z269 : W := mkw 0x0ffffbbbffc093c2 0xa1ffff777ff81278 0x7fbfffffffc001c0 0x2ff7fffffff80038

def z270 : W := mkw 0x50422a1000010400 0x0a08454200002080 0x0000000000000000 0x0000000000000000

def z271 : W := mkw 0x0000040400202000 0x0000008080040400 0x18218c3c00207004 0x8304318780040e00

def z272 : W := mkw 0x84b6fc1f3df3bfe2 0xb096df83e7be77fc 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z273 : W := mkw 0x95bffedffffffffa 0xf2b7ffdbffffffff 0xffffffffffffffff 0xffffffffffffffff

def z274 : W := mkw 0xa29dd1e3f61edbb9 0x1453ba3c7ec3db77 0xe77ff3c3fc3fffff 0xfceffe787f87ffff

def z275 : W := mkw 0x0009840e80e870d0 0x80013081d01d0e1a 0x9eb98c3fc3fc71fe 0xb3d73187f87f8e3f

def z276 : W := mkw 0x04222c1c0de1a542 0xa084458381bc34a8 0x5de60c3e3fe381c5 0x2bbcc187c7fc7038

def z277 : W := mkw 0x0f7f6bb84b800000 0x01efed7709700000 0x78bffffc03c00000 0x0f17ffff80780000

def z278 : W := mkw 0x0422281809800000 0x0084450301300000 0x18800c3c03c00000 0x0310018780780000

def z279 : W := mkw 0x000084ce42e430c8 0x80001099c85c8619 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z280 : W := mkw 0x00360c012d738160 0x2006c18025ae702c 0xd7fe0c03ffff81ff 0x3affc1807ffff03f

def z281 : W := mkw 0x320985eec6fff1f9 0xe64130bdd8dffe3f 0x9ef98fffc3fff1ff 0xb3df31fff87ffe3f

def z282 : W := mkw 0x11360e412d778168 0x6226c1c825aef02d 0xc14600003c3f81ff 0x3828c0000787f03f

def z283 : W := mkw 0xa29dc5efe2fe78f9 0x9453b8bdfc5fcf1f 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z284 : W := mkw 0x0536be9f7fe1b7c2 0xa0a6d7d3effc36f8 0x7fffffffffe3ffc5 0xeffffffffffc7ff8

def z285 : W := mkw 0x04223c141d61b7c2 0xa084478283ac36f8 0x614670003c23ffc5 0xec28ce0007847ff8

def z286 : W := mkw 0xf0dd4361a01e4830 0x1e1ba86c3403c906 0x821803c1c01c003a 0x1043007838038007

def z287 : W := mkw 0x20098566802c7090 0x040130acd0058e12 0x9e398fffc03c71fe 0xb3c731fff8078e3f

def z288 : W := mkw 0x001d400000000000 0x0003a80000000000 0x603ff00000000000 0x0c07fe0000000000

def z289 : W := mkw 0x11360a816f538168 0x6226c1502dea702d 0xc7c60003ffc381f9 0x38f8c0007ff8703f

def z290 : W := mkw 0x705f6f74047fffc2 0xae0bedee808ffff8 0x787ffffc003fffc7 0xef0fffff8007fff8

def z291 : W := mkw 0x91bfda03bd1bdbb0 0x7237fb4077a37b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z292 : W := mkw 0x919d42c1e21e4838 0x5233a8583c43c907 0x821803c1c01c003a 0x1043007838038007

def z293 : W := mkw 0x0009800280085090 0x0001300050010a12 0x0001800000007000 0x8000300000000e00

def z294 : W := mkw 0x09d4420120000000 0x013a884024000000 0x0000000000000000 0x0000000000000000

def z295 : W := mkw 0x0089d00290000000 0x00113a0052000000 0x2001f00000000000 0x04003e0000000000

def z296 : W := mkw 0x2f6baffecbec70d9 0x85ed75ffd97d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z297 : W := mkw 0x809dd003b01a4830 0x1013ba0076034906 0xe73ff003fc1c003a 0x1ce7fe007f838007

def z298 : W := mkw 0x0ffffbbbff818702 0x21ffff777ff030e0 0x7fffffffffc38e01 0x4ffffffffff871c0

def z299 : W := mkw 0x0bddd3a3f2000000 0x017bba747e400000 0x673ff3c3fc000000 0x0ce7fe787f800000

def z300 : W := mkw 0xf0dfff76903f7e90 0x1e1bffeed207efd2 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z301 : W := mkw 0x809dd003b0085a90 0x1013ba0076010b52 0x673ff003fc007e00 0xcce7fe007f800fc0

def z302 : W := mkw 0x0422b81a1d818702 0x2084570343b030e0 0x7de7fc3e3fc38e01 0x4fbcff87c7f871c0

def z303 : W := mkw 0x0ffffffbfbe40048 0x01ffffff7f7c8009 0xffbffffffffc01fe 0x3ff7ffffffff803f

def z304 : W := mkw 0x001d4001241ac920 0x0003a80024835924 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z305 : W := mkw 0x001f6c14003b6c00 0x0003ed8280076d80 0x787ffc3c003ffe07 0xcf0fff878007ffc0

def z306 : W := mkw 0x1bdd43e1e2160028 0x437ba87c3c42c005 0x821803c1c01c003a 0x1043007838038007

def z307 : W := mkw 0x0e80900a90800000 0x01d0120152100000 0x0000000000000000 0x0000000000000000

def z308 : W := mkw 0x705fef76803f7c90 0x0e0bfdeed007ef92 0xfe7fffffc03fffff 0xffcffffff807ffff

def z309 : W := mkw 0x111406c162760068 0x422280d82c4ec00d 0x96b80fc3c3fc01fe 0x32d701f8787f803f

def z310 : W := mkw 0x6040213400002400 0x0c08042680000480 0x0800003c00000000 0x0100000780000000

def z311 : W := mkw 0x705f6b70001e4800 0x0e0bed6e0003c900 0x783ffffc001c0002 0x0f07ffff80038000

def z312 : W := mkw 0x809ffc17b43bffb0 0x1013ff82f6877ff6 0xff7ffc3ffc3fffff 0xffefff87ff87ffff

def z313 : W := mkw 0x301f0f64003f6000 0x0603e1ec8007ec00 0x587f8ffc003ff007 0x8b0ff1ff8007fe00

def z314 : W := mkw 0x0000000004009380 0x0000000000801270 0x004000000023ffc5 0xe008000000047ff8

def z315 : W := mkw 0x71360ec56f7fed68 0x6e26c1d8adeffdad 0xd7fe0fc3ffffffff 0xfaffc1f87fffffff

def z316 : W := mkw 0x91b65ec17f778b68 0x7236cbd82feef16d 0xf7fe7fc3ffff8fff 0x7effcff87ffff1ff

def z317 : W := mkw 0x20090160000c4000 0x0401202c00018800 0x001803c0001c0002 0x0003007800038000

def z318 : W := mkw 0x72422ffc42e52449 0x8e4845ff885ca489 0x18800ffc03c00000 0x031001ff80780000

def z319 : W := mkw 0x220001e042040009 0x0440003c08408001 0x000003c000000000 0x0000007800000000

def z320 : W := mkw 0x0009800280000000 0x0001300050000000 0x06398003c0000000 0x00c7300078000000

def z321 : W := mkw 0x2fa995effbec70d9 0x85f532bdff7d8e1b 0x9fb98ffffffc71fe 0xb3f731ffffff8e3f

def z322 : W := mkw 0x220905ec42ec6049 0x844120bd885d8c09 0x18b98ffc03fc7006 0x831731ff807f8e00

def z323 : W := mkw 0x10162e5400372400 0x0202c5ca8006e480 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z324 : W := mkw 0x70422f7400252400 0x0e0845ee8004a480 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z325 : W := mkw 0x1f762ff96ff78168 0x63eec5ff2dfef02d 0xdffe0fffffff81ff 0x3bffc1fffffff03f

def z326 : W := mkw 0x220995eed6ecf3d9 0x844132bddadd9e7b 0xffffffffffffffff 0xffffffffffffffff

def z327 : W := mkw 0x0402bc1e10a13682 0x80805783c21426d0 0x7867fc3c0023fe05 0xcf0cff8780047fc0

def z328 : W := mkw 0x000984c2c26c50d8 0x00013098584d8a1b 0x96b98fc3c3fc71fe 0xb2d731f8787f8e3f

def z329 : W := mkw 0x15369ecb7ff793ea 0xe2a6d3d96ffef27d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z330 : W := mkw 0x705f6f75243fed20 0x0e0bedeea487fda4 0xff7ffffffc3fffff 0xffefffffff87ffff

def z331 : W := mkw 0x009dd003b4128120 0x0013ba0076825024 0xe77ff003fc3f81ff 0x3ceffe007f87f03f

def z332 : W := mkw 0x1f622ff84be50048 0x63ec45ff097ca009 0x18800ffc03c00000 0x031001ff80780000

def z333 : W := mkw 0x705f6ff4427f6c48 0x0e0bedfe884fed89 0xfeffffffc3ffffff 0xffdffffff87fffff

def z334 : W := mkw 0x80949003b41293b0 0x1012920076825276 0xc77e0003fc3f81ff 0x38efc0007f87f03f

def z335 : W := mkw 0x029dd1abf2800000 0x0053ba357e500000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z336 : W := mkw 0x0ffffbbbfb9a4800 0x01ffff777f734900 0x7ffffffffffffe07 0xcfffffffffffffc0

def z337 : W := mkw 0x5000000000130c00 0x0a00000000026180 0x0040000000038e01 0x40080000000071c0

def z338 : W := mkw 0x80000000040093b0 0x1000000000801276 0x80000000000001f8 0x300000000000003f

def z339 : W := mkw 0x20090564006c70d9 0x840120ac800d8e1b 0x98398ffc003c71fe 0xb30731ff80078e3f

def z340 : W := mkw 0x0000000004008100 0x0000000000801020 0x456600023c2381c5 0x28acc00047847038

def z341 : W := mkw 0x201d4564003e6800 0x0403a8ac8007cd00 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z342 : W := mkw 0x10220c400d778168 0x6204418801aef02d 0xd5e60c023fff81ff 0x3abcc18047fff03f

def z343 : W := mkw 0x725dc7eec2fe78d9 0x8e4bb8fdd85fcf1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z344 : W := mkw 0x001404c166768168 0x000280982cced02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z345 : W := mkw 0x0000000004128120 0x0000000000825024 0x80400000003f81ff 0x300800000007f03f

def z346 : W := mkw 0x020001a842800000 0x0040003508500000 0x18800ffc03c00000 0x031001ff80780000

def z347 : W := mkw 0x2ffffffffbe42049 0x85ffffffff7c8409 0x7fbfffffffc00000 0x0ff7fffffff80000

def z348 : W := mkw 0x604b6d3400296c00 0x0c096da680052d80 0x7867fc3c0023fe05 0xcf0cff8780047fc0

def z349 : W := mkw 0x8dfffa13bd1adbb0 0x11bfff4277a35b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z350 : W := mkw 0x6049412000084800 0x0c09282400010900 0x0000000000000000 0x0000000000000000

def z351 : W := mkw 0x715f6ff5623f6c28 0x4e2bedfeac47ed85 0xfa7ffffdc03ffe3f 0xdf4fffffb807ffc7

def z352 : W := mkw 0x0fa0908bfbc010d9 0x81f412117f78021b 0x87800003ffc001f8 0x30f000007ff8003f

def z353 : W := mkw 0x242bbd7e1dedf7c2 0xa48577afc3bdbef8 0x7dfffffe3fffffc7 0xefbfffffc7fffff8

def z354 : W := mkw 0x84a2bc1fbde1b7f2 0xb0945783f7bc36fe 0xffe7fc3fffe3fffd 0xfffcff87fffc7fff

def z355 : W := mkw 0x8089400080084810 0x1011280010010902 0x0000000000000000 0x0000000000000000

def z356 : W := mkw 0x200004c4426c70d9 0x84000098884d8e1b 0x96b80fc3c3fc71fe 0xb2d701f8787f8e3f

def z357 : W := mkw 0x8089d003b408dbb0 0x10113a0076811b76 0xa701f003fc007ff8 0xf4e03e007f800fff

def z358 : W := mkw 0x70496574003f6c00 0x0e092cae8007ed80 0x2841f03c003ffe07 0xc5083e078007ffc0

def z359 : W := mkw 0x7edfff7e90bf6c00 0x0fdbffefd217ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z360 : W := mkw 0x00022c140461b7c2 0xa0004582808c36f8 0x7867fc3c0023ffc5 0xef0cff8780047ff8

def z361 : W := mkw 0x0422b81e1d81b782 0xa0845703c3b036f0 0x6947f03c3c03fe01 0xcd28fe0787807fc0

def z362 : W := mkw 0x51766a112d138d20 0x6a2ecd4225a271a4 0x614670003c038e01 0x4c28ce00078071c0

def z363 : W := mkw 0x0ffffbbbff928120 0x01ffff777ff25024 0xffffffffffff81ff 0x3ffffffffffff03f

def z364 : W := mkw 0x829dd1abf69adbb0 0x1053ba357ed35b76 0xffffffffffffffff 0xffffffffffffffff

def z365 : W := mkw 0x221d85efe6fef1f9 0x8443b0bdfcdfde3f 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z366 : W := mkw 0x0000000400003682 0x80000000800006d0 0x0000000000007e00 0xc000000000000fc0

def z367 : W := mkw 0x2609b5fed2ec76db 0x84c136bfda5d8edb 0xbeb9ffffc3fc7ffe 0xf7d73ffff87f8fff

def z368 : W := mkw 0x20000444046df7db 0xa4000088808dbefb 0x80400000003fffff 0xf00800000007ffff

def z369 : W := mkw 0x113f8ec3ef7fd1f8 0x6227f1d87deffa3f 0xd7ff8fc3fffff1ff 0xbafff1f87ffffe3f

def z370 : W := mkw 0x331d87efe2fe70f9 0xc663b0fdfc5fce1f 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z371 : W := mkw 0x0520908b7fc093ea 0xe0a412116ff8127d 0x87800003ffc001f8 0x30f000007ff8003f

def z372 : W := mkw 0x705f6b70001f4c00 0x0e0bed6e0003e980 0x605e73c0001f8e03 0x4c0bce780003f1c0

def z373 : W := mkw 0x2609b13e90887693 0x84c13627d2110ed2 0x2801f03c00007e00 0xc5003e0780000fc0

def z374 : W := mkw 0x8ec9f13a90885a90 0x11d93e2752110b52 0x2801f03c00007e00 0xc5003e0780000fc0

def z375 : W := mkw 0x11360ec16b770068 0x6226c1d82d6ee00d 0x92980fc1c3dc003a 0x125301f8387b8007

def z376 : W := mkw 0x205f6f74002c6000 0x040bedee80058c00 0x783ffffc003c7006 0x8f07ffff80078e00

def z377 : W := mkw 0x2bddc7efe2ec70d9 0x857bb8fdfc5d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z378 : W := mkw 0x225feffec2ec70d9 0x844bfdffd85d8e1b 0xfebfffffc3fc71fe 0xbfd7fffff87f8e3f

def z379 : W := mkw 0x0000800280001090 0x0000100050000212 0x86000003c00001f8 0x30c000007800003f

def z380 : W := mkw 0x0000900210000000 0x0000120042000000 0x6527f0023c000000 0x0ca4fe0047800000

def z381 : W := mkw 0x0400b41e14e1b7c2 0xa0801683c29c36f8 0x2841f03c0023ffc5 0xe5083e0780047ff8

def z382 : W := mkw 0x005f6b30001a4800 0x000bed6600034900 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z383 : W := mkw 0x11220ec16f658168 0x622441d82decb02d 0x97800fc3ffc001f8 0x32f001f87ff8003f

def z384 : W := mkw 0x000990029408d390 0x0001320052811a72 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z385 : W := mkw 0x047fff3e1de1b7c2 0xa08fffe7c3bc36f8 0x7dfffffe3fe3ffc5 0xefbfffffc7fc7ff8

def z386 : W := mkw 0x04223c141d21a702 0x2084478283a434e0 0x7967fc3c3c23fe05 0xcf2cff8787847fc0

def z387 : W := mkw 0x04222c1c09e12442 0xa0844583813c2488 0x78e7fc3c03e3fe05 0xcf1cff87807c7fc0

def z388 : W := mkw 0x001d4000001a4800 0x0003a80000034900 0x00180000001c0002 0x0003000000038000

def z389 : W := mkw 0x112004c16f778168 0x622400982deef02d 0x87c00003ffff81ff 0x30f800007ffff03f

def z390 : W := mkw 0x00228c0e0de1b1c0 0xa0045181c1bc3638 0x5de78c3e3fe3f1c5 0xabbcf187c7fc7e38

def z391 : W := mkw 0x0eebfd3e9de1b7c2 0xa1dd7fa7d3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z392 : W := mkw 0x2422bc5e1dedf7db 0xa484578bc3bdbefb 0xfde7fc3e3fffffff 0xffbcff87c7ffffff

def z393 : W := mkw 0xa09dd567b43efbb0 0x1413baacf687df76 0xff7ffffffc3fffff 0xffefffffff87ffff

def z394 : W := mkw 0x0fddf3bbf2800000 0x01fbbe777e500000 0x2a19f3fdc0000000 0x05433e7fb8000000

def z395 : W := mkw 0x705fef7e00ff7cc0 0x8e0bfdefc01fef98 0x7cfffffe03ffffc7 0xef9fffffc07ffff8

def z396 : W := mkw 0x2000000400087091 0x8400000080010e12 0x0000000000007000 0x8000000000000e00

def z397 : W := mkw 0x70022c54003f6c00 0x0e00458a8007ed80 0x7867fc3c003ffe07 0xcf0cff878007ffc0

def z398 : W := mkw 0x00220c0009610040 0x20044180012c2008 0x10800c0003c00000 0x0210018000780000

def z399 : W := mkw 0xb3bfdfeffffffbf9 0xf677fbfdffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z400 : W := mkw 0x13368ecbeff791f9 0xe266d1d97dfef23f 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z401 : W := mkw 0x220085eec2e430d9 0x844010bdd85c861b 0x9e800fffc3c001f8 0x33d001fff878003f

def z402 : W := mkw 0x70000040001e4800 0x0e0000080003c900 0x00000000001c0002 0x0000000000038000

def z403 : W := mkw 0x02000080c2000019 0x0040001018400003 0x82000001c0000038 0x1040000038000007

def z404 : W := mkw 0x90000440047fdbf8 0x72000088008ffb7f 0x80400000003fffff 0xf00800000007ffff

def z405 : W := mkw 0x105f6f7000370000 0x020bedee0006e000 0x787ffffc003f8007 0x0f0fffff8007f000

def z406 : W := mkw 0x0014000124128120 0x0002800024825024 0x414600003c038001 0x0828c00007807000

def z407 : W := mkw 0x0009000000084000 0x0001200000010800 0x00398000003c7006 0x8007300000078e00

def z408 : W := mkw 0x6449f13e10887e82 0x8c893e27c2110fd0 0x2801f03c00007e00 0xc5003e0780000fc0

def z409 : W := mkw 0x7fffffffffffffc2 0xaffffffffffffff8 0x7fffffffffffffc7 0xeffffffffffffff8

def z410 : W := mkw 0x373fbffffffff7fb 0xe6e7f7fffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z411 : W := mkw 0x2bdd43e1e20c4019 0x057ba87c3c418803 0x821803c1c01c003a 0x1043007838038007

def z412 : W := mkw 0x7bdd43e1e21e4800 0x0f7ba87c3c43c900 0x021803c1c01c0002 0x0043007838038000

def z413 : W := mkw 0x0ff67bb97b800000 0x01fecf772f700000 0x79867ffc3fc00000 0x0f30cfff87f80000

def z414 : W := mkw 0x0400900a10801282 0x8080120142100250 0x0000000000000000 0x0000000000000000

def z415 : W := mkw 0x605f6b3400086c00 0x0c0bed6680010d80 0x783ffffc00007e00 0xcf07ffff80000fc0

def z416 : W := mkw 0x0fffffbffbe030c0 0x81fffff7ff7c0618 0x7fbfffffffe071c4 0xaff7fffffffc0e38

def z417 : W := mkw 0x025febbac2800000 0x004bfd7758500000 0x7ebfffffc3c00000 0x0fd7fffff8780000

def z418 : W := mkw 0x50566e1400332c00 0x0a0acdc280066580 0x7867fc3c0023fe05 0xcf0cff8780047fc0

def z419 : W := mkw 0x70000444007f7cd9 0x8e000088800fef9b 0x80400000003fffff 0xf00800000007ffff

def z420 : W := mkw 0x0fe2bbbbfb800000 0x01fc57777f700000 0x1f800fffffc00000 0x03f001fffff80000

def z421 : W := mkw 0x705d6374001e6c00 0x0e0bac6e8003cd80 0x2819f3fc001c7e02 0xc5033e7f80038fc0

def z422 : W := mkw 0x1114020120120020 0x4222804024024004 0x0000000000000000 0x0000000000000000

def z423 : W := mkw 0x80000404047bfff2 0xb0000080808f7ffe 0x80400000003fffff 0xf00800000007ffff

def z424 : W := mkw 0x809dd003b40093b0 0x1013ba0076801276 0xe73ff003fc0001f8 0x3ce7fe007f80003f

def z425 : W := mkw 0x11220ec04f778168 0x622441d809eef02d 0x90c00fc003ff81ff 0x321801f8007ff03f

def z426 : W := mkw 0x0422bcde5fe5b7ca 0xa084579bcbfcb6f9 0xffffffffffffffff 0xffffffffffffffff

def z427 : W := mkw 0x0014400000120800 0x0002880000024100 0x6046700000038e01 0x4c08ce00000071c0

def z428 : W := mkw 0x747f7f741d3fef02 0x2e8fefee83a7fde0 0x797ffffc3c3ffe07 0xcf2fffff8787ffc0

def z429 : W := mkw 0x8ffffbbbfb9a4830 0x11ffff777f734906 0xffbfffffffdc003a 0x1ff7fffffffb8007

def z430 : W := mkw 0x0422b81e19803682 0x80845703c33006d0 0x7da7fc3e3fc07e00 0xcfb4ff87c7f80fc0

def z431 : W := mkw 0x0f762bb96b800000 0x01eec5772d700000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z432 : W := mkw 0x2209812e80887091 0x84413025d0110e12 0x8e39803fc03c71fe 0xb1c73007f8078e3f

def z433 : W := mkw 0x2622bdfe5fe5b7cb 0xa4c457bfcbfcb6f9 0x7de7fffe3fe3ffc5 0xefbcffffc7fc7ff8

def z434 : W := mkw 0x221dc5eec2fe78d9 0x8443b8bdd85fcf1b 0xfeffffffc3ffffff 0xffdffffff87fffff

def z435 : W := mkw 0x220badfec2ed74d9 0x844175bfd85dae9b 0xfeffffffc3ffffff 0xffdffffff87fffff

def z436 : W := mkw 0x701d4444003f6c00 0x0e03a8888007ed80 0x607ff000003ffe07 0xcc0ffe000007ffc0

def z437 : W := mkw 0x020084cac2e410d9 0x80401099585c821b 0x96b80fc3c3fc01fe 0x32d701f8787f803f

def z438 : W := mkw 0x725feffec2bf6c00 0x0e4bfdffd857ed80 0x7effffffc3fffe07 0xcfdffffff87fffc0

def z439 : W := mkw 0x0edffb3a90800000 0x01dbff6752100000 0x783ffffc00000000 0x0f07ffff80000000

def z440 : W := mkw 0x0fffffbffba12400 0x01fffff7ff742480 0x7fffffffffe3fe05 0xcffffffffffc7fc0

def z441 : W := mkw 0x0000000000000000 0x0000000000000000 0x6067f0000023fe05 0xcc0cfe0000047fc0

def z442 : W := mkw 0x0ffffbbbffc08168 0x61ffff777ff8102d 0xffbfffffffc001f8 0x3ff7fffffff8003f

def z443 : W := mkw 0x6ffffbbffb886c00 0x0dffff77ff710d80 0x7fbfffffffc07e00 0xcff7fffffff80fc0

def z444 : W := mkw 0xa0000444047efbf9 0x94000088808fdf7f 0x80400000003fffff 0xf00800000007ffff

def z445 : W := mkw 0x00000000044093c2 0xa000000000881278 0x00000000000001c0 0x2000000000000038

def z446 : W := mkw 0x0000800200001080 0x0000100040000210 0x04218002002071c4 0xa084300040040e38

def z447 : W := mkw 0x10360e400d778140 0x2206c1c801aef028 0x55fe0fc23fff81c7 0x2abfc1f847fff038

def z448 : W := mkw 0x0fffffbffbe12442 0xa1fffff7ff7c2488 0x7fbfffffffc00000 0x0ff7fffffff80000

def z449 : W := mkw 0x71762ff56f77a568 0x6e2ec5feadeef4ad 0xdffe0fffffff81ff 0x3bffc1fffffff03f

def z450 : W := mkw 0x1422bc5e1df7b7ea 0xe284578bc3bef6fd 0xfde7fc3e3fffffff 0xffbcff87c7ffffff

def z451 : W := mkw 0x829dd08bf6dadbf9 0x9053ba117edb5b7f 0xe7fff003ffffffff 0xfcfffe007fffffff

def z452 : W := mkw 0x0422281009010402 0x2084450201202080 0x0000000000000000 0x0000000000000000

def z453 : W := mkw 0x909dd443b47fdbf8 0x7213ba88768ffb7f 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z454 : W := mkw 0x2000044400642049 0x84000088800c8409 0x0000000000000000 0x0000000000000000

def z455 : W := mkw 0xa20985eec6fefbf9 0x944130bdd8dfdf7f 0x9ef98fffc3ffffff 0xf3df31fff87fffff

def z456 : W := mkw 0x4040601000000c00 0x08080c0200000180 0x2000700000000e00 0x44000e00000001c0

def z457 : W := mkw 0x0400b41e10e036c2 0x80801683c21c06d8 0x3ca1fc3e03e07fc4 0xe7943f87c07c0ff8

def z458 : W := mkw 0x01bfda83fb000000 0x0037fb507f600000 0x77bfffc3ffc00000 0x0ef7fff87ff80000

def z459 : W := mkw 0x009dd003b0085090 0x0013ba0076010a12 0xe73ff003fc3c71fe 0xbce7fe007f878e3f

def z460 : W := mkw 0x113f4ec16f7fc968 0x6227e9d82deff92d 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z461 : W := mkw 0x0200808ac2800000 0x0040101158500000 0x06800003c3c00000 0x00d0000078780000

def z462 : W := mkw 0x0df6fe1f3de1b7c2 0xa1bedfc3e7bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z463 : W := mkw 0x0014000000120000 0x0002800000024000 0x407e0000003f8007 0x080fc0000007f000

def z464 : W := mkw 0x0000940e14e0b3c0 0x80001281c29c1678 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z465 : W := mkw 0x0422381019000000 0x0084470203200000 0x610670003c000000 0x0c20ce0007800000

def z466 : W := mkw 0x1ffffbbbff938120 0x63ffff777ff27024 0x7fffffffffc38001 0x0ffffffffff87000

def z467 : W := mkw 0x01220a804b000000 0x0024415009600000 0x10800fc003c00000 0x021001f800780000

def z468 : W := mkw 0x715d43e1621e4828 0x4e2ba87c2c43c905 0x821803c1c01c003a 0x1043007838038007

def z469 : W := mkw 0x0000000000085090 0x0000000000010a12 0x80000000003c71fe 0xb000000000078e3f

def z470 : W := mkw 0x262bbdfedbec70d9 0x84c577bfdb7d8e1b 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z471 : W := mkw 0x0ffffbbbfbc010d9 0x81ffff777f78021b 0xffbfffffffc001f8 0x3ff7fffffff8003f

def z472 : W := mkw 0x11360ec56f77b7ea 0xe226c1d8adeef6fd 0xd7fe0fc3ffffffff 0xfaffc1f87fffffff

def z473 : W := mkw 0x042010001d008302 0x2084020003a01060 0x010000003c000000 0x0020000007800000

def z474 : W := mkw 0x00000000004010d9 0x800000000008021b 0x80000000000001f8 0x300000000000003f

def z475 : W := mkw 0x84a0900bbdc093f2 0xb094120177b8127e 0x87800003ffc001f8 0x30f000007ff8003f

def z476 : W := mkw 0x0209808ac2c850d9 0x8041301158590a1b 0x86b98003c3fc71fe 0xb0d73000787f8e3f

def z477 : W := mkw 0x0420000809c00042 0xa084000101380008 0x0080000003c00000 0x0010000000780000

def z478 : W := mkw 0x017f6bb16b000000 0x002fed762d600000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z479 : W := mkw 0x80899003b408d3b0 0x1011320076811a76 0x87398003fc3c71fe 0xb0e730007f878e3f

def z480 : W := mkw 0x0320808befc091f9 0xe06410117df8123f 0x87800003ffc001f8 0x30f000007ff8003f

def z481 : W := mkw 0x10160ec042770048 0x0202c1d8084ee009 0xd6fe0fc3c3ff81ff 0x3adfc1f8787ff03f

def z482 : W := mkw 0x0420b01e1dc0b7c2 0xa0841603c3b816f8 0x2d81f03e3fc07fc0 0xe5b03e07c7f80ff8

def z483 : W := mkw 0x117f6ff16f778168 0x622fedfe2deef02d 0xffffffffffff81ff 0x3ffffffffffff03f

def z484 : W := mkw 0x0df67a917b000000 0x01becf522f600000 0x77be7fc3ffc00000 0x0ef7cff87ff80000

def z485 : W := mkw 0x20000040000c4019 0x0400000800018803 0x80000000001c003a 0x1000000000038007

def z486 : W := mkw 0x00022c1400212400 0x0000458280042480 0x18000c3c00000000 0x0300018780000000

def z487 : W := mkw 0x2f622ffc4be42049 0x85ec45ff897c8409 0x18800ffc03c00000 0x031001ff80780000

def z488 : W := mkw 0xa09dd447b47efbf9 0x9413ba88f68fdf7f 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z489 : W := mkw 0xa29d41e1e21e4839 0x1453a83c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z490 : W := mkw 0x001dd002141adb80 0x0003ba0042835b70 0x657ff0023c3fffc7 0xecaffe004787fff8

def z491 : W := mkw 0x04bff81bb9800000 0x0097ff0377300000 0x7fbffc3fffc00000 0x0ff7ff87fff80000

def z492 : W := mkw 0xa289d5eed2ec7ad9 0x94513abdda5d8f5b 0xbeb9ffffc3fc7ffe 0xf7d73ffff87f8fff

def z493 : W := mkw 0x11360ec16f778168 0x6226c1d82deef02d 0x51c60fc03fc38001 0x0a38c1f807f87000

def z494 : W := mkw 0x0009000080084010 0x0001200010010802 0x82180001c01c003a 0x1043000038038007

def z495 : W := mkw 0x31360ec56f7ff1f9 0xe626c1d8adeffe3f 0xd7fe0fc3fffff1ff 0xbaffc1f87ffffe3f

def z496 : W := mkw 0x000000c042040008 0x0000001808408001 0x821803c1c01c003a 0x1043007838038007

def z497 : W := mkw 0x51766ed16f778d68 0x6a2ecdda2deef1ad 0xf7fe7fc3ffff8fff 0x7effcff87ffff1ff

def z498 : W := mkw 0x11360a012d138120 0x6226c14025a27024 0xc77e0003fc3f81ff 0x38efc0007f87f03f

def z499 : W := mkw 0x220905e4c26c70d9 0x844120bc984d8e1b 0x821803c1c03c71fe 0xb043007838078e3f

def z500 : W := mkw 0x809d4001a41adbb0 0x1013a80034835b76 0x82580001c03fffff 0xf04b00003807ffff

def z501 : W := mkw 0x00229c021d6193c0 0x2004538043ac3278 0x75e7fc023fe3ffc5 0xeebcff8047fc7ff8

def z502 : W := mkw 0x0000201400002400 0x0000040280000480 0x2801f03c00007e00 0xc5003e0780000fc0

def z503 : W := mkw 0x717f4fe16f7fc968 0x6e2fe9fc2deff92d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z504 : W := mkw 0x8094500134128b20 0x10128a0026825164 0xe77e7003fc3f8fff 0x7cefce007f87f1ff

def z505 : W := mkw 0x220985eec6edf7db 0xa44130bdd8ddbefb 0x9ef98fffc3ffffff 0xf3df31fff87fffff

def z506 : W := mkw 0x0cc0701010000000 0x01980e0202000000 0x2000700000000000 0x04000e0000000000

def z507 : W := mkw 0x8fa0908bff8093b0 0x11f412117ff01276 0x87800003ffc001f8 0x30f000007ff8003f

def z508 : W := mkw 0x809dd002901a5a90 0x1013ba0052034b52 0x607ff000003ffe07 0xcc0ffe000007ffc0

def z509 : W := mkw 0x00220c040d61b7c2 0xa004418081ac36f8 0x55e60c023fe3ffc5 0xeabcc18047fc7ff8

def z510 : W := mkw 0x0febfbbadb800000 0x01fd7f775b700000 0x3881fffc03c00000 0x07103fff80780000

def z511 : W := mkw 0x81bfda83ff1adbb0 0x1037fb507fe35b76 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z512 : W := mkw 0x220981aec2c870d9 0x84413035d8590e1b 0x8e81803fc3c071f8 0xb1d03007f8780e3f

def z513 : W := mkw 0x2000056400242000 0x040000ac80048400 0x18000ffc00000000 0x030001ff80000000

def z514 : W := mkw 0x200905e4426c6048 0x040120bc884d8c09 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z515 : W := mkw 0x0100008162000028 0x402000102c400005 0x82000001c0000038 0x1040000038000007

def z516 : W := mkw 0x0000040c00e02040 0x80000081801c0408 0x18800c3c03c00000 0x0310018780780000

def z517 : W := mkw 0x0fa2b89bfb800000 0x01f457137f700000 0x7fa7fc3fffc00000 0x0ff4ff87fff80000

def z518 : W := mkw 0x6000000400086c00 0x0c00000080010d80 0x0000000000007e00 0xc000000000000fc0

def z519 : W := mkw 0x80140001241adbb0 0x1002800024835b76 0xc77e0003fc3fffff 0xf8efc0007f87ffff

def z520 : W := mkw 0x1df67ed17f778168 0x63becfda2feef02d 0xf7fe7fc3ffff81ff 0x3effcff87ffff03f

def z521 : W := mkw 0x0422b81a1dc093c2 0xa084570343b81278 0x7da7fc3e3fc001c0 0x2fb4ff87c7f80038

def z522 : W := mkw 0x0622bc9edfe1b7db 0xa0c45793dbfc36fb 0xffe7fc3fffe3fffd 0xfffcff87fffc7fff

def z523 : W := mkw 0x84bdd00bbddadbf2 0xb097ba0177bb5b7e 0xe7fff003ffffffff 0xfcfffe007fffffff

def z524 : W := mkw 0x220005ec42ec70d9 0x844000bd885d8e1b 0x98800ffc03fc71fe 0xb31001ff807f8e3f

def z525 : W := mkw 0x20000444002c6000 0x0400008880058c00 0x00000000003c7006 0x8000000000078e00

def z526 : W := mkw 0x0000044000240000 0x0000008800048000 0x10380fc0003c0006 0x020701f800078000

def z527 : W := mkw 0xd0dffa13b41bdfb0 0x1a1bff4276837bf6 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z528 : W := mkw 0x0f6babbacb800000 0x01ed757759700000 0x1eb98fffc3c00000 0x03d731fff8780000

def z529 : W := mkw 0x0fa0908bffc093c2 0xa1f412117ff81278 0x07800003ffc001c0 0x20f000007ff80038

def z530 : W := mkw 0xa6bffdfffffffffb 0xb4d7ffbfffffffff 0xffffffffffffffff 0xffffffffffffffff

def z531 : W := mkw 0x2ffffbbffb887091 0x85ffff77ff710e12 0x7fbfffffffc07000 0x8ff7fffffff80e00

def z532 : W := mkw 0x0009400000084800 0x0001280000010900 0x2001f00000007e00 0xc4003e0000000fc0

def z533 : W := mkw 0x84b678113d138f22 0x3096cf0227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z534 : W := mkw 0x0420940e1de1b7c2 0xa0841281c3bc36f8 0x05c000023fe3ffc5 0xe0b8000047fc7ff8

def z535 : W := mkw 0x0002281000000000 0x0000450200000000 0x7827fc3c00000000 0x0f04ff8780000000

def z536 : W := mkw 0x220905e4c22c6019 0x044120bc98458c03 0x9a398ffdc03c703e 0x934731ffb8078e07

def z537 : W := mkw 0x1000004000160028 0x420000080002c005 0x80000000001c003a 0x1000000000038007

def z538 : W := mkw 0x0436bc1f3df3b7e2 0xa086d783e7be76fc 0xfffffc3fffffffff 0xffffff87ffffffff

def z539 : W := mkw 0x747fff7e19bf6c00 0x0e8fffefc337ed80 0x7dfffffe3ffffe07 0xcfbfffffc7ffffc0

def z540 : W := mkw 0x009dd003b01a4800 0x0013ba0076034900 0x677ff003fc3ffe07 0xcceffe007f87ffc0

def z541 : W := mkw 0x0ffffbbbfb885090 0x01ffff777f710a12 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z542 : W := mkw 0x262995eedfecf3db 0xa4c532bddbfd9e7b 0x9fb98ffffffc71fe 0xb3f731ffffff8e3f

def z543 : W := mkw 0x111402c166168128 0x422280582cc2d025 0xc77e03c3fc3f81ff 0x38efc0787f87f03f

def z544 : W := mkw 0x705d4360001e4800 0x0e0ba86c0003c900 0x607ff3c0003ffe07 0xcc0ffe780007ffc0

def z545 : W := mkw 0x7422bc5e1dffffc2 0xae84578bc3bffff8 0x7de7fc3e3fffffc7 0xefbcff87c7fffff8

def z546 : W := mkw 0x8fbdd08bff9adbb0 0x11f7ba117ff35b76 0xe7fff003ffffffff 0xfcfffe007fffffff

def z547 : W := mkw 0x0000040400212400 0x0000008080042480 0x004000000023fe05 0xc008000000047fc0

def z548 : W := mkw 0x705f6f74003f6c00 0x0e0bedee8007ed80 0x18180ffc001c0002 0x030301ff80038000

def z549 : W := mkw 0x0049613000000000 0x00092c2600000000 0x2801f03c00000000 0x05003e0780000000

def z550 : W := mkw 0x00000000001a4800 0x0000000000034900 0x00400000003ffe07 0xc00800000007ffc0

def z551 : W := mkw 0x0422b8121d019782 0x2084570243a032f0 0x6567f0023c23ffc5 0xecacfe0047847ff8

def z552 : W := mkw 0x1536bedb7ff78168 0x62a6d7db6ffef02d 0xffffffffffff81ff 0x3ffffffffffff03f

def z553 : W := mkw 0x809dc003a01a58b0 0x1013b80074034b16 0x86398003c03c71fe 0xb0c7300078078e3f

def z554 : W := mkw 0x01360a0129000000 0x0026c14025200000 0x410600003c000000 0x0820c00007800000

def z555 : W := mkw 0x229dd5eff2ec70d9 0x8453babdfe5d8e1b 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z556 : W := mkw 0x8089d002941adbb0 0x10113a0052835b76 0xa041f000003fffff 0xf4083e000007ffff

def z557 : W := mkw 0x70566e54003f6c00 0x0e0acdca8007ed80 0x60467000003ffe07 0xcc08ce000007ffc0

def z558 : W := mkw 0x11360a816f138120 0x6226c1502de27024 0x57fe0fc3ffc38001 0x0affc1f87ff87000

def z559 : W := mkw 0x6249e13e80887c91 0x8c493c27d0110f92 0x2801f03c00007e00 0xc5003e0780000fc0

def z560 : W := mkw 0x331d03e1e21e4039 0x4663a07c3c43c807 0x821803c1c01c003a 0x1043007838038007

def z561 : W := mkw 0x11220a0009010000 0x6224414001202000 0x0000000000000000 0x0000000000000000

def z562 : W := mkw 0x91b65a013d138b20 0x7236cb4027a27164 0x614670003c038e01 0x4c28ce00078071c0

def z563 : W := mkw 0x0400b01a10800000 0x0080160342100000 0x2801f03c00000000 0x05003e0780000000

def z564 : W := mkw 0x2209852e80e870d1 0x844130a5d01d0e1a 0x1ca18c3e03e071c4 0xa3943187c07c0e38

def z565 : W := mkw 0x7f622ffc4ba52400 0x0fec45ff8974a480 0x18800ffc03c00000 0x031001ff80780000

def z566 : W := mkw 0x0f62bfbe5fe1b7c2 0xa1ec57f7cbfc36f8 0x7de7fffe3fe3ffc5 0xefbcffffc7fc7ff8

def z567 : W := mkw 0x000004c042640048 0x00000098084c8009 0x10800fc003c00000 0x021001f800780000

def z568 : W := mkw 0x809dd40fb4fafbf0 0x9013ba81f69f5f7e 0xfffffc3fffffffff 0xffffff87ffffffff

def z569 : W := mkw 0x0522bc9f7fe1b7ea 0xe0a45793effc36fd 0xffe7fc3fffe3fffd 0xfffcff87fffc7fff

def z570 : W := mkw 0x04229c0a1de193c2 0xa084538143bc3278 0x55e60c023fe381c5 0x2abcc18047fc7038

def z571 : W := mkw 0x0b800081e2000000 0x017000103c400000 0x02000001c0000000 0x0040000038000000

def z572 : W := mkw 0x0400201c00802402 0x8080040380100480 0x0800003c00000000 0x0100000780000000

def z573 : W := mkw 0x11360ec16b370000 0x0226c1d82d66e000 0x57fe0fc3ffff8007 0x0affc1f87ffff000

def z574 : W := mkw 0x220981eec28c7099 0x8441303dd8518e13 0x8a1983fdc01c703a 0x9143307fb8038e07

def z575 : W := mkw 0x80098002841adbb0 0x1001300050835b76 0x86798003c03fffff 0xf0cf30007807ffff

def z576 : W := mkw 0x012000012d008120 0x6024000025a01024 0x010000003c000000 0x0020000007800000

def z577 : W := mkw 0x8ffffbbbff8093b0 0x11ffff777ff01276 0xffbfffffffc001f8 0x3ff7fffffff8003f

def z578 : W := mkw 0x80009002141adbb0 0x1000120042835b76 0xe567f0023c3fffff 0xfcacfe004787ffff

def z579 : W := mkw 0x705d4764003e6800 0x0e0ba8ec8007cd00 0x18398ffc003c7006 0x830731ff80078e00

def z580 : W := mkw 0x704b2f74002d6400 0x0e0965ee8005ac80 0x18398ffc003c7006 0x830731ff80078e00

def z581 : W := mkw 0x8bddd3a3f61adbb0 0x117bba747ec35b76 0xe77ff3c3fc3fffff 0xfceffe787f87ffff

def z582 : W := mkw 0x9ffffffbffffdbf8 0x73ffffff7ffffb7f 0xffffffffffffffff 0xffffffffffffffff

def z583 : W := mkw 0x81a09083ff4093f8 0x703412107fe8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z584 : W := mkw 0xe0ddf137b41affb0 0x1c1bbe26f6835ff6 0xef7ff03ffc3fffff 0xfdeffe07ff87ffff

def z585 : W := mkw 0x0420900a1dc093c2 0xa084120143b81278 0x65e7f0023fe3ffc5 0xecbcfe0047fc7ff8

def z586 : W := mkw 0x0000044000640048 0x00000088000c8009 0x80000000003c01fe 0x300000000007803f

def z587 : W := mkw 0x00020c0000210000 0x0000418000042000 0x50660c0000238005 0x0a0cc18000047000

def z588 : W := mkw 0x00160a0000000000 0x0002c14000000000 0x503e0fc000000000 0x0a07c1f800000000

def z589 : W := mkw 0x1bff4fe1ef778168 0x637fe9fc3deef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z590 : W := mkw 0x1014044124778168 0x62028088248ef02d 0xc77e0003fc3f81ff 0x38efc0007f87f03f

def z591 : W := mkw 0x0002bc161421b780 0x00005782c28436f0 0x7d67fc3e3c23ffc5 0xefacff87c7847ff8

def z592 : W := mkw 0x11220ec04b650048 0x622441d8096ca009 0x96b80fc3c3fc01fe 0x32d701f8787f803f

def z593 : W := mkw 0x0002ac1e00e134c0 0x80005583c01c2698 0x7ce7fc3e03e3ffc5 0xef9cff87c07c7ff8

def z594 : W := mkw 0x767ffffedfffffdb 0xaecfffffdbfffffb 0xffffffffffffffff 0xffffffffffffffff

def z595 : W := mkw 0x0fff6bb9eb800000 0x01ffed773d700000 0x1a980ffdc3c00000 0x035301ffb8780000

def z596 : W := mkw 0x262bbd3e9de9f7d3 0xa4c577a7d3bd3efa 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z597 : W := mkw 0x0000000124008120 0x0000000024801024 0x87000003fc0001f8 0x30e000007f80003f

def z598 : W := mkw 0x725d43e0c21e4819 0x0e4ba87c1843c903 0x821803c1c01c003a 0x1043007838038007

def z599 : W := mkw 0x005d432000000000 0x000ba86400000000 0x001803c000000000 0x0003007800000000

def z600 : W := mkw 0x0000840e04e1b7c2 0xa0001081c09c36f8 0x1ce18c3e03e3ffc5 0xe39c3187c07c7ff8

def z601 : W := mkw 0x0e40213800800000 0x01c8042700100000 0x0800003c00000000 0x0100000780000000

def z602 : W := mkw 0x70dfff77b03f6c00 0x0e1bffeef607ed80 0x7f7ffffffc3ffe07 0xcfefffffff87ffc0

def z603 : W := mkw 0x10160a0000130000 0x0202c14000026000 0x4046000000038001 0x0808c00000007000

def z604 : W := mkw 0x101f4e40003f4800 0x0203e9c80007e900 0x707fffc0003ffe07 0xce0ffff80007ffc0

def z605 : W := mkw 0x91360ec16f7fdbf8 0x7226c1d82deffb7f 0xd7fe0fc3ffffffff 0xfaffc1f87fffffff

def z606 : W := mkw 0x2ffffffffbac6000 0x05ffffffff758c00 0x7fbffffffffc7006 0x8ff7ffffffff8e00

def z607 : W := mkw 0x705f6b34001b6c00 0x0e0bed6680036d80 0x6847f03c0003fe01 0xcd08fe0780007fc0

def z608 : W := mkw 0x8080900290001290 0x1010120052000252 0x0000000000000000 0x0000000000000000

def z609 : W := mkw 0x002208000d018100 0x2004410001a03020 0x414600003c038001 0x0828c00007807000

def z610 : W := mkw 0x7f7f6ffc4bbf6c00 0x0fefedff8977ed80 0x78fffffc03fffe07 0xcf1fffff807fffc0

def z611 : W := mkw 0xf0ddd363b41edbb0 0x1e1bba6c7683db76 0xe77ff3c3fc3fffff 0xfceffe787f87ffff

def z612 : W := mkw 0xaffffffffffefbf9 0x95ffffffffffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z613 : W := mkw 0xf09dd447b43fffb0 0x1e13ba88f687fff6 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z614 : W := mkw 0x1536be1f3df3b7e2 0xe2a6d7c3e7be76fc 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z615 : W := mkw 0x0209812a80800000 0x0041302550100000 0x0801803c00000000 0x0100300780000000

def z616 : W := mkw 0x020901a0c2000000 0x0041203418400000 0x021803c1c0000000 0x0043007838000000

def z617 : W := mkw 0x0fffffbbffe18140 0x21fffff77ffc3028 0x7fffffffffe381c5 0x2ffffffffffc7038

def z618 : W := mkw 0x222b8deecfedf1d9 0xa44571bdd9fdbe3b 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z619 : W := mkw 0x720985eec2ff7cd9 0x8e4130bdd85fef9b 0x9ef98fffc3ffffff 0xf3df31fff87fffff

def z620 : W := mkw 0x717f6f752d3fed20 0x6e2fedeea5a7fda4 0x797ffffc3c3ffe07 0xcf2fffff8787ffc0

def z621 : W := mkw 0x2209856e80ac7091 0x844130add0158e12 0x18398ffc003c7006 0x830731ff80078e00

def z622 : W := mkw 0x33360fed6ff7a169 0xe666c1fdadfef42d 0xdffe0fffffff81ff 0x3bffc1fffffff03f

def z623 : W := mkw 0x7462bf7e1de5b7c2 0xae8c57efc3bcb6f8 0x7de7fffe3fe3ffc5 0xefbcffffc7fc7ff8

def z624 : W := mkw 0x2ffffbfbfb8c4019 0x05ffff7f7f718803 0xffbfffffffdc003a 0x1ff7fffffffb8007

def z625 : W := mkw 0x81bdd083ff5adbf8 0x7037ba107feb5b7f 0xe7fff003ffffffff 0xfcfffe007fffffff

def z626 : W := mkw 0x704b6f74002d6c00 0x0e096dee8005ad80 0x3801fffc00007e00 0xc7003fff80000fc0

def z627 : W := mkw 0x80809003b40093b0 0x1010120076801276 0xe767f003fc23fffd 0xfcecfe007f847fff

def z628 : W := mkw 0x2009012400086000 0x0401202480010c00 0x0801803c00007000 0x8100300780000e00

def z629 : W := mkw 0x04223c1c1de1a742 0xa084478383bc34e8 0x79c67c3c3fc38e01 0x4f38cf8787f871c0

def z630 : W := mkw 0x133f8febeff78168 0x6267f1fd7dfef02d 0xdfff8fffffff81ff 0x3bfff1fffffff03f

def z631 : W := mkw 0x313f0fe56f7fe168 0x6627e1fcadeffc2d 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z632 : W := mkw 0x0422bc1e1de1b7c2 0xa0845783c3bc36f8 0x1d800c3e3fc001c0 0x23b00187c7f80038

def z633 : W := mkw 0x8089d00290085a90 0x10113a0052010b52 0xa639f003c03c7ffe 0xf4c73e0078078fff

def z634 : W := mkw 0x332b8feecbed70d9 0xe66571fdd97dae1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z635 : W := mkw 0x737fefffeffffdf9 0xee6ffdfffdffffbf 0xffffffffffffffff 0xffffffffffffffff

def z636 : W := mkw 0x0000008042000000 0x0000001008400000 0x16b80fc3c3c00000 0x02d701f878780000

def z637 : W := mkw 0x70090564003f6c00 0x0e0120ac8007ed80 0x18798ffc003ffe07 0xc30f31ff8007ffc0

def z638 : W := mkw 0x8080100134008320 0x1010020026801064 0x010000003c000000 0x0020000007800000

def z639 : W := mkw 0x0000040004618140 0x20000080008c3028 0x00400000002381c5 0x2008000000047038

def z640 : W := mkw 0xf2dffffff6fffff9 0x9e5bfffffedfffff 0xffffffffffffffff 0xffffffffffffffff

def z641 : W := mkw 0x10160e4124378120 0x0202c1c82486f024 0xd77e0fc3fc3f81ff 0x3aefc1f87f87f03f

def z642 : W := mkw 0x80000000001a4830 0x1000000000034906 0x80000000001c003a 0x1000000000038007

def z643 : W := mkw 0x849df01fb49affb2 0x9093be03f6935ff6 0xef7ff03ffc3fffff 0xfdeffe07ff87ffff

def z644 : W := mkw 0x3ffffffffffff1f9 0xe7fffffffffffe3f 0xfffffffffffff1ff 0xbffffffffffffe3f

def z645 : W := mkw 0x0bddc3abe2800000 0x017bb8757c500000 0x1eb98fffc3c00000 0x03d731fff8780000

def z646 : W := mkw 0x8094d00334129ba0 0x10129a0066825374 0x6567f0023c23ffc5 0xecacfe0047847ff8

def z647 : W := mkw 0x020981aac2885090 0x0041303558510a12 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z648 : W := mkw 0x1014024000160000 0x020280480002c000 0x001803c0001c0002 0x0003007800038000

def z649 : W := mkw 0x705f6f7400252400 0x0e0bedee8004a480 0x783ffffc00000000 0x0f07ffff80000000

def z650 : W := mkw 0x0bff4ba1eb000000 0x017fe9743d600000 0x57be0fc3ffc00000 0x0af7c1f87ff80000

def z651 : W := mkw 0x809dd003b41adbb0 0x1013ba0076835b76 0x87180003fc1c01fa 0x30e300007f83803f

def z652 : W := mkw 0x0114028162000000 0x002280502c400000 0x021803c1c0000000 0x0043007838000000

def z653 : W := mkw 0x220905ecc2ec6059 0x844120bd985d8c0b 0x9a980ffdc3dc003a 0x135301ffb87b8007

def z654 : W := mkw 0x0000000000000000 0x0000000000000000 0x86380003c03c01fe 0x30c700007807803f

def z655 : W := mkw 0x262badfecbed74db 0xa4c575bfd97dae9b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z656 : W := mkw 0x062bbdbedfe1b7c2 0xa0c577b7dbfc36f8 0x7fffffffffe3ffc5 0xeffffffffffc7ff8

def z657 : W := mkw 0x1fb69ecbfff78168 0x63f6d3d97ffef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z658 : W := mkw 0x7ffffffffba52400 0x0fffffffff74a480 0x7fbfffffffc00000 0x0ff7fffffff80000

def z659 : W := mkw 0x2009856e00ec70c0 0x840130adc01d8e18 0x1cb98ffe03fc71c6 0xa39731ffc07f8e38

def z660 : W := mkw 0x80945001341adbb0 0x10128a0026835b76 0xe14670003c3fffff 0xfc28ce000787ffff

def z661 : W := mkw 0x11360ec16b650048 0x6226c1d82d6ca009 0x57be0fc3ffc00000 0x0af7c1f87ff80000

def z662 : W := mkw 0x220085ee42e430c9 0x844010bdc85c8619 0x1ca18ffe03e071c4 0xa39431ffc07c0e38

def z663 : W := mkw 0x0000000004408168 0x600000000088102d 0x80000000000001f8 0x300000000000003f

def z664 : W := mkw 0x6ec9f13e90886c00 0x0dd93e27d2110d80 0x2801f03c00007e00 0xc5003e0780000fc0

def z665 : W := mkw 0x809d4001a41ac930 0x1013a80034835926 0xc77e0003fc3f81ff 0x38efc0007f87f03f

def z666 : W := mkw 0x705f6f74007f7cd9 0x8e0bedee800fef9b 0xf87ffffc003fffff 0xff0fffff8007ffff

def z667 : W := mkw 0x2200012c00802001 0x8440002580100400 0x0800003c00000000 0x0100000780000000

def z668 : W := mkw 0x012000804b400048 0x6024001009680009 0x0080000003c00000 0x0010000000780000

def z669 : W := mkw 0x0eddf13bb0800000 0x01dbbe2776100000 0x6f3ff03ffc000000 0x0de7fe07ff800000

def z670 : W := mkw 0x705f4f60003f4800 0x0e0be9ec0007e900 0x507e0fc0003f8007 0x0a0fc1f80007f000

def z671 : W := mkw 0x0400b01e1480b782 0x80801603c29016f0 0x6d67f03e3c23ffc5 0xedacfe07c7847ff8

def z672 : W := mkw 0x70566f7400372c00 0x0e0acdee8006e580 0x78467ffc00038e01 0x4f08cfff800071c0

def z673 : W := mkw 0x0400301010000602 0x00800602020000c0 0x2000700000000e00 0x44000e00000001c0

def z674 : W := mkw 0x809dd4c3f67edbf8 0x1013ba987ecfdb7f 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z675 : W := mkw 0x7bdf6ff5e23f6c00 0x0f7bedfebc47ed80 0x7a7ffffdc03ffe07 0xcf4fffffb807ffc0

def z676 : W := mkw 0x220981e2c20c5099 0x0441303c58418a13 0x863983c3c03c71fe 0xb0c7307878078e3f

def z677 : W := mkw 0x757fffff7fffffea 0xeeafffffeffffffd 0xffffffffffffffff 0xffffffffffffffff

def z678 : W := mkw 0x0da0100139000000 0x01b4020027200000 0x010000003c000000 0x0020000007800000

def z679 : W := mkw 0x2000844e00ec70d9 0x84001089c01d8e1b 0x9ca18c3e03fc71fe 0xb3943187c07f8e3f

def z680 : W := mkw 0x0000900214009380 0x0000120042801270 0x050000023c0001c0 0x20a0000047800038

def z681 : W := mkw 0x705fff76143fff80 0x0e0bffeec287fff0 0x7d7ffffe3c3fffc7 0xefafffffc787fff8

def z682 : W := mkw 0x0000800a00c010c0 0x8000100140180218 0x0480000203c001c0 0x2090000040780038

def z683 : W := mkw 0x809d5001341acb20 0x1013aa0026835964 0x617ff0003c3ffe07 0xcc2ffe000787ffc0

def z684 : W := mkw 0x00dffb33b0000000 0x001bff6676000000 0x7f3ffffffc000000 0x0fe7ffffff800000

def z685 : W := mkw 0x0000040400612442 0xa0000080800c2488 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0x0022080009000000 0x0004410001200000 0x55a60c023fc00000 0x0ab4c18047f80000

def z687 : W := mkw 0x0ffffbbffb803682 0x81ffff77ff7006d0 0x7fbfffffffc07e00 0xcff7fffffff80fc0

def z688 : W := mkw 0x5df67a1139130c00 0x0bbecf4227226180 0x614670003c038e01 0x4c28ce00078071c0

def z689 : W := mkw 0x04222c1c0de1b7c2 0xa084458381bc36f8 0x18c00c3c03e3ffc5 0xe3180187807c7ff8

def z690 : W := mkw 0xf0df7f75343fef20 0x1e1befeea687fde4 0x797ffffc3c3ffe07 0xcf2fffff8787ffc0

def z691 : W := mkw 0x7040036000040000 0x0e08006c00008000 0x000003c000000000 0x0000007800000000

def z692 : W := mkw 0x0094500130000000 0x00128a0026000000 0x610670003c000000 0x0c20ce0007800000

def z693 : W := mkw 0x00422b3000000000 0x0008456600000000 0x18000ffc00000000 0x030001ff80000000

def z694 : W := mkw 0x10020e4000250000 0x020041c80004a000 0x10000fc000000000 0x020001f800000000

def z695 : W := mkw 0x220985eec2ec70d9 0x844130bdd85d8e1b 0x18818ffc03c07000 0x831031ff80780e00

def z696 : W := mkw 0x013400816f528168 0x602680102dea502d 0xc7fe0003ffff81ff 0x38ffc0007ffff03f

def z697 : W := mkw 0x0fa0908bffc08168 0x61f412117ff8102d 0x87800003ffc001f8 0x30f000007ff8003f

def z698 : W := mkw 0x020981aac2c010d9 0x804130355858021b 0x9eb98fffc3c001f8 0x33d731fff878003f

def z699 : W := mkw 0x725f6ff4c23f6c19 0x0e4bedfe9847ed83 0xfa7ffffdc03ffe3f 0xdf4fffffb807ffc7

def z700 : W := mkw 0x233f8fefebec70d9 0x8467f1fdfd7d8e1b 0xdfbf8ffffffc71fe 0xbbf7f1ffffff8e3f

def z701 : W := mkw 0x6249e5fec2ec7cd9 0x8c493cbfd85d8f9b 0xbeb9ffffc3fc7ffe 0xf7d73ffff87f8fff

def z702 : W := mkw 0x809dd407b47bfff2 0xb013ba80f68f7ffe 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z703 : W := mkw 0x0bdf6bb1e2000000 0x017bed763c400000 0x7a3ffffdc0000000 0x0f47ffffb8000000

def z704 : W := mkw 0x11360e412d378120 0x6226c1c825a6f024 0x517e0fc03c3f8007 0x0a2fc1f80787f000

def z705 : W := mkw 0x91b69ec3ff7793f8 0x7236d3d87feef27f 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z706 : W := mkw 0x11360ec04b770048 0x6226c1d8096ee009 0x50fe0fc003ff8007 0x0a1fc1f8007ff000

def z707 : W := mkw 0x105f6f70003f4800 0x020bedee0007e900 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z708 : W := mkw 0x11222ed44b652448 0x622445da896ca489 0x18800ffc03c00000 0x031001ff80780000

def z709 : W := mkw 0x7fa094cffbbf6c00 0x0ff41299ff77ed80 0x07c00003fffffe07 0xc0f800007fffffc0

def z710 : W := mkw 0xeec9f13e90887e90 0x1dd93e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z711 : W := mkw 0x100004440477b7c2 0xa2000088808ef6f8 0x00400000003fffc7 0xe00800000007fff8

def z712 : W := mkw 0x20000444046df7c2 0xa4000088808dbef8 0x00400000003fffc7 0xe00800000007fff8

def z713 : W := mkw 0x79df6f75203f6c00 0x0f3bedeea407ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z714 : W := mkw 0x0ffffbbbfb9a4800 0x01ffff777f734900 0x7fbfffffffdc0002 0x0ff7fffffffb8000

def z715 : W := mkw 0xa29455ed76f6ab69 0x94528abdaeded56d 0x79c67ffc3fc38e01 0x4f38cfff87f871c0

def z716 : W := mkw 0x000084ca42e40048 0x00001099485c8009 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z717 : W := mkw 0x820981aac69adbb0 0x1041303558d35b76 0x9ef98fffc3ffffff 0xf3df31fff87fffff

def z718 : W := mkw 0x0f20908a5fc093c2 0xa1e412114bf81278 0x058000023fc001c0 0x20b0000047f80038

def z719 : W := mkw 0x11766ed16f778168 0x622ecdda2deef02d 0xf7fe7fc3ffff81ff 0x3effcff87ffff03f

def z720 : W := mkw 0x333f8b2fad9bf1b1 0xe667f165f5b37e36 0x4947803c3c03f001 0x8928f00787807e00

def z721 : W := mkw 0xf0c2bf77b425b7b0 0x1e1857eef684b6f6 0x9f000ffffc0001f8 0x33e001ffff80003f

def z722 : W := mkw 0x11360ac16f568168 0x6226c1582dead02d 0xd7be0fc3ffdc01fa 0x3af7c1f87ffb803f

def z723 : W := mkw 0x2209912e90887291 0x84413225d2110e52 0x2801f03c00007e00 0xc5003e0780000fc0

def z724 : W := mkw 0x1d762ed16f778168 0x63aec5da2deef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z725 : W := mkw 0x5256ea9ac2d31cd9 0x8a4add53585a639b 0xe6c67003c3c38ff9 0x7cd8ce00787871ff

def z726 : W := mkw 0x0bdd47a5e661b7c2 0xa17ba8f4bccc36f8 0x025803c1c023ffc5 0xe04b007838047ff8

def z727 : W := mkw 0xd0ddd203b41adbb0 0x1a1bba4076835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z728 : W := mkw 0x84bf6c1da9fb6c72 0xb097ed83b53f6d8e 0x9a980c3dc3dc003a 0x13530187b87b8007

def z729 : W := mkw 0x51766ed56f77ad68 0x6a2ecddaadeef5ad 0xffffffffffffffff 0xffffffffffffffff

def z730 : W := mkw 0x01362a916b000000 0x0026c5522d600000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z731 : W := mkw 0x6ffffbbbfb884800 0x0dffff777f710900 0x7fbfffffffc00000 0x0ff7fffffff80000

def z732 : W := mkw 0x03360ba96b800000 0x0066c1752d700000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z733 : W := mkw 0x705d6374001e6c00 0x0e0bac6e8003cd80 0x687ff3fc003ffe07 0xcd0ffe7f8007ffc0

def z734 : W := mkw 0x8ffffbbbfb884810 0x11ffff777f710902 0x7fbfffffffc00000 0x0ff7fffffff80000

def z735 : W := mkw 0x0ffffbbbfb800000 0x01ffff777f700000 0x1f980fffffc00000 0x03f301fffff80000

def z736 : W := mkw 0xf0000444047ffff2 0xbe000088808ffffe 0x80400000003fffff 0xf00800000007ffff

def z737 : W := mkw 0x616961b56f48ed68 0x6c2d2c36ade91dad 0xaf81f03fffc07ff8 0xf5f03e07fff80fff

def z738 : W := mkw 0x705f6f74003f6c19 0x0e0bedee8007ed83 0xf87ffffc003ffe3f 0xdf0fffff8007ffc7

def z739 : W := mkw 0x829dd12bb49adbb0 0x1053ba2576935b76 0xef7ff03ffc3fffff 0xfdeffe07ff87ffff

def z740 : W := mkw 0xddf67a113d138f20 0x1bbecf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z741 : W := mkw 0x009dd003b41293a0 0x0013ba0076825274 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z742 : W := mkw 0x200905e4426c70d9 0x840120bc884d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z743 : W := mkw 0x2df67e55396c70d9 0x85becfcaa72d8e1b 0xe10670003c3c71fe 0xbc20ce0007878e3f

def z744 : W := mkw 0x0febbbbbfb800000 0x01fd77777f700000 0x1fb98fffffc00000 0x03f731fffff80000

def z745 : W := mkw 0x1514b2df729636aa 0xc2a2965bee52c6d5 0xaa19f3fdc01c7e3a 0xd5433e7fb8038fc7

def z746 : W := mkw 0x51360ec16f778d68 0x6a26c1d82deef1ad 0xd7fe0fc3ffff8fff 0x7affc1f87ffff1ff

def z747 : W := mkw 0x725f6f74803f6c11 0x0e4bedee9007ed82 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z748 : W := mkw 0x1ffffbbbfb810000 0x63ffff777f702000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z749 : W := mkw 0x700b2d74003f6c00 0x0e0165ae8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z750 : W := mkw 0x262b39f0df0dc71b 0x24c5673e1be1b8e3 0xe35e73c1fc1f8e3b 0x5c6bce783f83f1c7

def z751 : W := mkw 0x012000c16f448168 0x602400182de8902d 0x879803c3ffdc01fa 0x30f300787ffb803f

def z752 : W := mkw 0x801d4001241adbb0 0x1003a80024835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z753 : W := mkw 0x0efffb3a99800000 0x01dfff6753300000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z754 : W := mkw 0x8addd123b41adbb0 0x115bba2476835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z755 : W := mkw 0x0fff6bb9eb800000 0x01ffed773d700000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z756 : W := mkw 0x1522be1e1de1b7c2 0xe2a457c3c3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z757 : W := mkw 0x11220ec16f658168 0x622441d82decb02d 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z758 : W := mkw 0x8e9dd00bb49adbb0 0x11d3ba0176935b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z759 : W := mkw 0x00022c5400252400 0x0000458a8004a480 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z760 : W := mkw 0xf0000444047ffff8 0x7e000088808fffff 0x80400000003fffff 0xf00800000007ffff

def z761 : W := mkw 0x30000444047fe168 0x66000088808ffc2d 0x80400000003ff1ff 0xb00800000007fe3f

def z762 : W := mkw 0x31360ec56f77a169 0xe626c1d8adeef42d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z763 : W := mkw 0x70000444047ffdf9 0xee000088808fffbf 0x80400000003fffff 0xf00800000007ffff

def z764 : W := mkw 0x0ec9f13a90885090 0x01d93e2752110a12 0x2801f03c00007000 0x85003e0780000e00

def z765 : W := mkw 0x8094d00334129ba0 0x10129a0066825374 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z766 : W := mkw 0x8f622bb84f9adbb0 0x11ec457709f35b76 0x98c00ffc03ffffff 0xf31801ff807fffff

def z767 : W := mkw 0x80099002941adbb0 0x1001320052835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z768 : W := mkw 0x0ffffbbbfb800000 0x01ffff777f700000 0x7fffffffffe3fe05 0xcffffffffffc7fc0

def z769 : W := mkw 0x0f62bbba5b800000 0x01ec57774b700000 0x1d800ffe3fc00000 0x03b001ffc7f80000

def z770 : W := mkw 0x720985eec2ed74d9 0x8e4130bdd85dae9b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z771 : W := mkw 0x8ec9f13e90887e92 0x91d93e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z772 : W := mkw 0x0422bc1e1da1a702 0x20845783c3b434e0 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z773 : W := mkw 0x220985eec2ac7090 0x044130bdd8558e12 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z774 : W := mkw 0x220905ec42ec6049 0x844120bd885d8c09 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z775 : W := mkw 0x80ddd323b41adbb0 0x101bba6476835b76 0xe77ff3c3fc3fffff 0xfceffe787f87ffff

def z776 : W := mkw 0x100004440477a568 0x62000088808ef4ad 0x80400000003fffff 0xf00800000007ffff

def z777 : W := mkw 0x0ea2bc1e9de1b7c2 0xa1d45783d3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z778 : W := mkw 0x0f622bb96b800000 0x01ec45772d700000 0x1f800fffffc00000 0x03f001fffff80000

def z779 : W := mkw 0x0620908a5fc093cb 0xa0c412114bf81279 0x058000023fc001c0 0x20b0000047f80038

def z780 : W := mkw 0x0fa0908bffc093db 0xa1f412117ff8127b 0x87800003ffc001f8 0x30f000007ff8003f

def z781 : W := mkw 0x86a0908bffc093fb 0xb0d412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z782 : W := mkw 0xf0df6f75203f6c20 0x1e1bedeea407ed84 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z783 : W := mkw 0x8422bc1e1de1b7f2 0xb0845783c3bc36fe 0xfde7fc3e3fe3fffd 0xffbcff87c7fc7fff

def z784 : W := mkw 0x0422b89a5b800000 0x008457134b700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z785 : W := mkw 0x112004c16f778168 0x622400982deef02d 0x97f80fc3ffff81ff 0x32ff01f87ffff03f

def z786 : W := mkw 0x701d4564003f6c00 0x0e03a8ac8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z787 : W := mkw 0x700004440477a568 0x6e000088808ef4ad 0x80400000003f81ff 0x300800000007f03f

def z788 : W := mkw 0x220985eec2ec70d9 0x844130bdd85d8e1b 0xfeffffffc3ffffff 0xffdffffff87fffff

def z789 : W := mkw 0xa20985eec2ec7ad9 0x944130bdd85d8f5b 0x9eb98fffc3fc7ffe 0xf3d731fff87f8fff

def z790 : W := mkw 0x7d7f6f74093f6c00 0x0fafedee8127ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z791 : W := mkw 0x704b6f74003f6c00 0x0e096dee8007ed80 0x3841fffc003ffe07 0xc7083fff8007ffc0

def z792 : W := mkw 0x6ec9f13e90887c91 0x8dd93e27d2110f92 0x2801f03c00007e00 0xc5003e0780000fc0

def z793 : W := mkw 0x8ffffbbbfb801290 0x11ffff777f700252 0x7fbfffffffc00000 0x0ff7fffffff80000

def z794 : W := mkw 0x75622ffc4be5244a 0xeeac45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z795 : W := mkw 0x0ff6fbbb7b800000 0x01fedf776f700000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z796 : W := mkw 0x002004c04f648148 0x2004009809ec9029 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z797 : W := mkw 0x0436ba1a19800000 0x0086d74343300000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z798 : W := mkw 0x20000444046df1d9 0xa4000088808dbe3b 0x80400000003ff1ff 0xb00800000007fe3f

def z799 : W := mkw 0x0f622bb84b800000 0x01ec457709700000 0x5da60ffe3fc00000 0x0bb4c1ffc7f80000

def z800 : W := mkw 0x70566f7400372c00 0x0e0acdee8006e580 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z801 : W := mkw 0x0014000124128120 0x0002800024825024 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z802 : W := mkw 0x7adf6f74803f6c00 0x0f5bedee9007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z803 : W := mkw 0x020084cec2e430d9 0x80401099d85c861b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z804 : W := mkw 0x0dfffb3b39800000 0x01bfff6767300000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z805 : W := mkw 0x705f6f74007f6c42 0xae0bedee800fed88 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z806 : W := mkw 0x6249c5eec2ec78d9 0x8c4938bdd85d8f1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z807 : W := mkw 0x201f6d74003f6c00 0x0403edae8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z808 : W := mkw 0x0f7fabbbeb800000 0x01eff5777d700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z809 : W := mkw 0x1f622ffc4be5244a 0xe3ec45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z810 : W := mkw 0x0f7ffbba5b800000 0x01efff774b700000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z811 : W := mkw 0x20090564002c6000 0x040120ac80058c00 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z812 : W := mkw 0x0422bc1e19e134c0 0x80845783c33c2698 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z813 : W := mkw 0x200985e6c26c70d8 0x040130bcd84d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z814 : W := mkw 0x0422bc1e1de0b3c0 0x80845783c3bc1678 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z815 : W := mkw 0x001d9003b41ad3b0 0x0003b20076835a76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z816 : W := mkw 0x90000444047ffffa 0xf2000088808fffff 0x80400000003fffff 0xf00800000007ffff

def z817 : W := mkw 0x020991aad2800000 0x004132355a500000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z818 : W := mkw 0x0f7f6bb96b800000 0x01efed772d700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z819 : W := mkw 0xa28995eed2ec72d9 0x945132bdda5d8e5b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z820 : W := mkw 0x85a0908bffc093fa 0xf0b412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z821 : W := mkw 0x7f622ffc4be52449 0x8fec45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z822 : W := mkw 0x707f6f74093f6c00 0x0e0fedee8127ed80 0x7dfffffe3ffffe07 0xcfbfffffc7ffffc0

def z823 : W := mkw 0x0ff6fbbbfb800000 0x01fedf777f700000 0x7f867fffffc00000 0x0ff0cffffff80000

def z824 : W := mkw 0x715f6f75203f6c20 0x4e2bedeea407ed84 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z825 : W := mkw 0x01360ec16f768168 0x0026c1d82deed02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z826 : W := mkw 0x000004cc42e42048 0x80000099885c8409 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z827 : W := mkw 0x020985aec2e870d0 0x804130b5d85d0e1a 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z828 : W := mkw 0x00422f3400212400 0x000845e680042480 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z829 : W := mkw 0x205f6f74002d6400 0x040bedee8005ac80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z830 : W := mkw 0x220985eec2ec6048 0x044130bdd85d8c09 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z831 : W := mkw 0x2e89912e90887091 0x85d13225d2110e12 0x0801803c00007000 0x8100300780000e00

def z832 : W := mkw 0x84a2bc1e9de1b7d2 0xb0945783d3bc36fa 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z833 : W := mkw 0x620985eec2ec7cd9 0x8c4130bdd85d8f9b 0x9eb98fffc3fc7ffe 0xf3d731fff87f8fff

def z834 : W := mkw 0x320985eec2ed70d9 0xe64130bdd85dae1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z835 : W := mkw 0x0420908a5fc093ca 0xa08412114bf81279 0x87800003ffc001f8 0x30f000007ff8003f

def z836 : W := mkw 0xe2c9f13e90887e91 0x9c593e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z837 : W := mkw 0x04223c1c1de1a742 0xa084478383bc34e8 0x79e7fc3c3fe3fe05 0xcf3cff8787fc7fc0

def z838 : W := mkw 0x809dd00bb49adbb0 0x1013ba0176935b76 0xfffffc3fffffffff 0xffffff87ffffffff

def z839 : W := mkw 0x19f64ec16f778168 0x633ec9d82deef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z840 : W := mkw 0x11360ec56f77a56a 0xe226c1d8adeef4ad 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z841 : W := mkw 0x1df67a113d138722 0x63becf4227a270e4 0x614670003c038e01 0x4c28ce00078071c0

def z842 : W := mkw 0x0fbf9babfb800000 0x01f7f3757f700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z843 : W := mkw 0x2ac9c5eec2ec70d9 0x855938bdd85d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z844 : W := mkw 0x020985eac2ec50d8 0x004130bd585d8a1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z845 : W := mkw 0x8fa0908bffc093f9 0x91f412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z846 : W := mkw 0xfbdd43e1e21e4830 0x1f7ba87c3c43c906 0x821803c1c01c003a 0x1043007838038007

def z847 : W := mkw 0x705f6f75203f6c20 0x0e0bedeea407ed84 0xfa7ffffdc03ffe3f 0xdf4fffffb807ffc7

def z848 : W := mkw 0x705d6774003f6c00 0x0e0bacee8007ed80 0x2859f3fc003ffe07 0xc50b3e7f8007ffc0

def z849 : W := mkw 0x0fa0908bffc093ea 0xe1f412117ff8127d 0x87800003ffc001f8 0x30f000007ff8003f

def z850 : W := mkw 0x704b2f74002d6400 0x0e0965ee8005ac80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z851 : W := mkw 0x0422b81e1d81b782 0xa0845703c3b036f0 0x7de7fc3e3fc3fe01 0xcfbcff87c7f87fc0

def z852 : W := mkw 0x2009856e80ec70d0 0x840130add01d8e1a 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z853 : W := mkw 0x2209c5eec2ec78d9 0x844138bdd85d8f1b 0xbeb9ffffc3fc7ffe 0xf7d73ffff87f8fff

def z854 : W := mkw 0x705f6b70001e4800 0x0e0bed6e0003c900 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z855 : W := mkw 0x919dd203b41adbb0 0x5233ba4076835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z856 : W := mkw 0x028991abf2800000 0x005132357e500000 0x1fb98fffffc00000 0x03f731fffff80000

def z857 : W := mkw 0x1ffffbbbfb920020 0x43ffff777f724004 0x7fbfffffffc00000 0x0ff7fffffff80000

def z858 : W := mkw 0x113406c16f768168 0x622680d82deed02d 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z859 : W := mkw 0x9df67a113d138b20 0x73becf4227a27164 0x614670003c038e01 0x4c28ce00078071c0

def z860 : W := mkw 0x013404c16f768168 0x602680982deed02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z861 : W := mkw 0x705f6f74007f6c48 0x6e0bedee800fed89 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z862 : W := mkw 0x01360a816f528168 0x6026c1502dea502d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z863 : W := mkw 0x0fbdd1abfb800000 0x01f7ba357f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z864 : W := mkw 0x2e8995eed2ec70d9 0x85d132bdda5d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z865 : W := mkw 0x705f6f74803f6c10 0x0e0bedee9007ed82 0xfa7ffffdc03ffe3f 0xdf4fffffb807ffc7

def z866 : W := mkw 0x705f6f74003f6c00 0x0e0bedee8007ed80 0x7847fffc0003fe01 0xcf08ffff80007fc0

def z867 : W := mkw 0x747dd36a1ddedbc2 0xae8fba6d43bbdb78 0x059803c23fdc01c2 0x20b3007847fb8038

def z868 : W := mkw 0x829dd00bb49adbb1 0x9053ba0176935b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z869 : W := mkw 0x11360ec16f378120 0x0226c1d82de6f024 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z870 : W := mkw 0x7f622ffc4be52448 0x6fec45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z871 : W := mkw 0x705f6f7400252400 0x0e0bedee8004a480 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z872 : W := mkw 0x0014008166128120 0x000280102cc25024 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z873 : W := mkw 0x0422bc1a1de193c0 0x2084578343bc3278 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z874 : W := mkw 0x0422bc1e1de1b7c2 0xa0845783c3bc36f8 0xfffffc3fffffffff 0xffffff87ffffffff

def z875 : W := mkw 0x10160ec166778168 0x0202c1d82ccef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z876 : W := mkw 0x2f622ffc4be5244b 0xa5ec45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z877 : W := mkw 0x505f6b30001b4c00 0x0a0bed6600036980 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z878 : W := mkw 0x0422bc1e9de1b7d2 0xa0845783d3bc36fa 0xffe7fc3fffe3fffd 0xfffcff87fffc7fff

def z879 : W := mkw 0x0ffffbbbfb801080 0x01ffff777f700210 0x7fbfffffffe071c4 0xaff7fffffffc0e38

def z880 : W := mkw 0x0fff7bb9fb800000 0x01ffef773f700000 0x7b9e7ffdffc00000 0x0f73cfffbff80000

def z881 : W := mkw 0x113402c16f568168 0x622680582dead02d 0xc7fe03c3ffff81ff 0x38ffc0787ffff03f

def z882 : W := mkw 0x1d762a112d138120 0x63aec54225a27024 0x414600003c038001 0x0828c00007807000

def z883 : W := mkw 0x70422f74003f6c00 0x0e0845ee8007ed80 0x7867fffc003ffe07 0xcf0cffff8007ffc0

def z884 : W := mkw 0x1ec9f57a94f78168 0x63d93eaf529ef02d 0xa841f03c003f81ff 0x35083e078007f03f

def z885 : W := mkw 0x89ddd203b41adbb0 0x113bba4076835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z886 : W := mkw 0x91b64ec16f778968 0x7236c9d82deef12d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z887 : W := mkw 0x8094d003b41adbb0 0x10129a0076835b76 0xe7467003fc3fffff 0xfce8ce007f87ffff

def z888 : W := mkw 0x20000444047ef1f9 0x84000088808fde3f 0x80400000003ff1ff 0xb00800000007fe3f

def z889 : W := mkw 0x220985eec2e42049 0x844130bdd85c8409 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z890 : W := mkw 0x11360ec16b770048 0x0226c1d82d6ee009 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z891 : W := mkw 0x8ffffbbbfb9a5a90 0x11ffff777f734b52 0x7ffffffffffffe07 0xcfffffffffffffc0

def z892 : W := mkw 0x01762bb16b000000 0x002ec5762d600000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z893 : W := mkw 0x70df6f75a03f6c00 0x0e1bedeeb407ed80 0x7a7ffffdc03ffe07 0xcf4fffffb807ffc0

def z894 : W := mkw 0x70000444047fffea 0xee000088808ffffd 0x80400000003fffff 0xf00800000007ffff

def z895 : W := mkw 0x101404c166778168 0x620280982ccef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z896 : W := mkw 0x0420940e1de0b3c2 0xa0841281c3bc1678 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z897 : W := mkw 0x00220cc04b640048 0x00044198096c8009 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z898 : W := mkw 0x200084ce42ec70d9 0x84001099c85d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z899 : W := mkw 0x001dc003a41ad9b0 0x0003b80074835b36 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z900 : W := mkw 0x000004c442642048 0x00000098884c8409 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z901 : W := mkw 0x605f6b34001a6c00 0x0c0bed6680034d80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z902 : W := mkw 0x0f623bb85b800000 0x01ec47770b700000 0x79867ffc3fc00000 0x0f30cfff87f80000

def z903 : W := mkw 0x022b89aacb800000 0x0045713559700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z904 : W := mkw 0x9bdd43e1e21e4838 0x537ba87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z905 : W := mkw 0x0002bc1e14e1b7c0 0x80005783c29c36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z906 : W := mkw 0x80899003b408d3b0 0x1011320076811a76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z907 : W := mkw 0x717f6f74093f6c00 0x6e2fedee8127ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z908 : W := mkw 0x009dd003b408d390 0x0013ba0076811a72 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z909 : W := mkw 0x0ffffbbbfb801282 0x81ffff777f700250 0x7fbfffffffc00000 0x0ff7fffffff80000

def z910 : W := mkw 0x0422b81a19800000 0x0084570343300000 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z911 : W := mkw 0x0000900a14809380 0x0000120142901270 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z912 : W := mkw 0x71360ec56f77a568 0x6e26c1d8adeef4ad 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z913 : W := mkw 0x2ffffbbbfb884011 0x05ffff777f710802 0x7fbfffffffc00000 0x0ff7fffffff80000

def z914 : W := mkw 0x0eebf9badb800000 0x01dd7f375b700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z915 : W := mkw 0x0bffcbabeb800000 0x017ff9757d700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z916 : W := mkw 0x0ffffbbbfb9a5890 0x01ffff777f734b12 0xffffffffffffffff 0xffffffffffffffff

def z917 : W := mkw 0x809d5001b41adbb0 0x1013aa0036835b76 0xe35e7001fc3fffff 0xfc6bce003f87ffff

def z918 : W := mkw 0x6649f13e90887e93 0x8cc93e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z919 : W := mkw 0x10022e5400252400 0x020045ca8004a480 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z920 : W := mkw 0x00222c1409212400 0x0004458281242480 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z921 : W := mkw 0x705f6f75203f6c00 0x0e0bedeea407ed80 0x7f7ffffffc3ffe07 0xcfefffffff87ffc0

def z922 : W := mkw 0x705f6f74007f6c40 0x0e0bedee800fed88 0x7cfffffe03ffffc7 0xef9fffffc07ffff8

def z923 : W := mkw 0xa29dd123b41adbb1 0x1453ba2476835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z924 : W := mkw 0x0ffffbbbfb800000 0x01ffff777f700000 0x7987fffc3fc00000 0x0f30ffff87f80000

def z925 : W := mkw 0x15362ed16f77856a 0x62a6c5da2deef0ad 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z926 : W := mkw 0x0422bc5e1de5b7ca 0xa084578bc3bcb6f9 0xfde7fc3e3fffffff 0xffbcff87c7ffffff

def z927 : W := mkw 0x0620908adfc093c2 0xa0c412115bf81278 0x07800003ffc001c0 0x20f000007ff80038

def z928 : W := mkw 0x11362ed16f778568 0x6226c5da2deef0ad 0xf7fe7fc3ffff8fff 0x7effcff87ffff1ff

def z929 : W := mkw 0x005f6b3000000000 0x000bed6600000000 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z930 : W := mkw 0x5ffffbbbfb810400 0x0bffff777f702080 0x7fbfffffffc00000 0x0ff7fffffff80000

def z931 : W := mkw 0x209dd447b06c70d9 0x8413ba88f60d8e1b 0xe73ff003fc3c71fe 0xbce7fe007f878e3f

def z932 : W := mkw 0x70000444047fffdb 0xae000088808ffffb 0x80400000003fffff 0xf00800000007ffff

def z933 : W := mkw 0x15363a113d138120 0x62a6c74227a27024 0x614670003c038001 0x0c28ce0007807000

def z934 : W := mkw 0xa689f13e90887e93 0x94d13e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z935 : W := mkw 0x001404c162640048 0x000280982c4c8009 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z936 : W := mkw 0x220995eed2ec70d9 0x844132bdda5d8e1b 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z937 : W := mkw 0x70162e54003f6c00 0x0e02c5ca8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z938 : W := mkw 0x111406c166768168 0x422280d82cced02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z939 : W := mkw 0x0422b81a1dc093c2 0xa084570343b81278 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z940 : W := mkw 0x020981aac2800000 0x0041303558500000 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z941 : W := mkw 0x0ffffbbbfb920800 0x01ffff777f724100 0x7fffffffffc38e01 0x4ffffffffff871c0

def z942 : W := mkw 0x005f6f34003b6c00 0x000bede680076d80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z943 : W := mkw 0x91abdec2db6d5ad8 0x72357bd85b6dab5b 0x3081ffc003c07e00 0xc6103ff800780fc0

def z944 : W := mkw 0x0fe2bbbbfb800000 0x01fc57777f700000 0x7fa7ffffffc00000 0x0ff4fffffff80000

def z945 : W := mkw 0x037febbbeb800000 0x006ffd777d700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z946 : W := mkw 0x0ff6bbbbfb800000 0x01fed7777f700000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z947 : W := mkw 0x021d81abe2800000 0x0043b0357c500000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z948 : W := mkw 0x300004440477a169 0xe6000088808ef42d 0x80400000003f81ff 0x300800000007f03f

def z949 : W := mkw 0x0bdd43a1e21a4800 0x017ba8743c434900 0x021803c1c01c0002 0x0043007838038000

def z950 : W := mkw 0x11220ec04f658148 0x622441d809ecb029 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z951 : W := mkw 0x0fabb9bbfb800000 0x01f577377f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z952 : W := mkw 0x0422bc1e19a13682 0x80845783c33426d0 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z953 : W := mkw 0x0720908bffc093fb 0xe0e412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z954 : W := mkw 0x01368a8b6b800000 0x0026d1516d700000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z955 : W := mkw 0x8ffffbbbfb885a90 0x11ffff777f710b52 0xffbffffffffc7ffe 0xfff7ffffffff8fff

def z956 : W := mkw 0x200985ee42ec70c8 0x840130bdc85d8e19 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z957 : W := mkw 0x15362a112d138522 0x62a6c54225a270a4 0x414600003c038001 0x0828c00007807000

def z958 : W := mkw 0xf2dd43e1e21e4839 0x1e5ba87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z959 : W := mkw 0x2ec9f13e90887693 0x85d93e27d2110ed2 0x2801f03c00007e00 0xc5003e0780000fc0

def z960 : W := mkw 0x04222cdc4be5244a 0xa084459b897ca489 0x18800ffc03c00000 0x031001ff80780000

def z961 : W := mkw 0x0ffffbbbfb920000 0x01ffff777f724000 0x7fffffffffff8007 0x0ffffffffffff000

def z962 : W := mkw 0x020985eec2e430c8 0x804130bdd85c8619 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z963 : W := mkw 0x11360ec56f77a568 0x6226c1d8adeef4ad 0xd7fe0fc3ffffffff 0xfaffc1f87fffffff

def z964 : W := mkw 0x705f6b74001f6c00 0x0e0bed6e8003ed80 0x685ff3fc001ffe03 0xcd0bfe7f8003ffc0

def z965 : W := mkw 0x8ffffbbbfb800030 0x11ffff777f700006 0xffbfffffffc00038 0x1ff7fffffff80007

def z966 : W := mkw 0x0f6bbbbadb800000 0x01ed77775b700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z967 : W := mkw 0x0520908a5fc093ca 0xe0a412114bf81279 0x058000023fc001c0 0x20b0000047f80038

def z968 : W := mkw 0x2609912e90887293 0x84c13225d2110e52 0x0801803c00007000 0x8100300780000e00

def z969 : W := mkw 0x604b6d74002d6c00 0x0c096dae8005ad80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z970 : W := mkw 0x8ffffbbbfb920820 0x11ffff777f724104 0x7fbfffffffc00000 0x0ff7fffffff80000

def z971 : W := mkw 0x0520908b7fc093c2 0xa0a412116ff81278 0x07800003ffc001c0 0x20f000007ff80038

def z972 : W := mkw 0x020981aac2c850d9 0x8041303558590a1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z973 : W := mkw 0xe0ddd123b41adbb0 0x1c1bba2476835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z974 : W := mkw 0x0ffffbbbfb800019 0x01ffff777f700003 0xffbfffffffc00038 0x1ff7fffffff80007

def z975 : W := mkw 0x73622ffc4be52449 0xee6c45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z976 : W := mkw 0xf05f6f74003f6c30 0x1e0bedee8007ed86 0xf87ffffc003ffe3f 0xdf0fffff8007ffc7

def z977 : W := mkw 0x10360ec04f778148 0x2206c1d809eef029 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z978 : W := mkw 0x05bffa9bfb800000 0x00b7ff537f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z979 : W := mkw 0x001dd002941adb90 0x0003ba0052835b72 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z980 : W := mkw 0x0000900214009380 0x0000120042801270 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z981 : W := mkw 0xe4c9f13e90887e92 0x9c993e27d2110fd2 0x2801f03c00007e00 0xc5003e0780000fc0

def z982 : W := mkw 0x70496574003f6c00 0x0e092cae8007ed80 0x3879fffc003ffe07 0xc70f3fff8007ffc0

def z983 : W := mkw 0x0ffffbbbfb810400 0x01ffff777f702080 0x7fffffffffc38e01 0x4ffffffffff871c0

def z984 : W := mkw 0x020005e842e40048 0x004000bd085c8009 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z985 : W := mkw 0x01220cc16f658168 0x602441982decb02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z986 : W := mkw 0x0422bc1e19e12442 0xa0845783c33c2488 0x7de7fc3e3fe3fe05 0xcfbcff87c7fc7fc0

def z987 : W := mkw 0x2289d12e90887091 0x84513a25d2110e12 0x2801f03c00007000 0x85003e0780000e00

def z988 : W := mkw 0x06bff9bbfb800000 0x00d7ff377f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z989 : W := mkw 0x705d4764003e6800 0x0e0ba8ec8007cd00 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z990 : W := mkw 0x0000940e14e1b7c2 0xa0001281c29c36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z991 : W := mkw 0x0422bc5e1de5b7c2 0xa084578bc3bcb6f8 0x7dfffffe3fffffc7 0xefbfffffc7fffff8

def z992 : W := mkw 0x0ffffbbbfb885090 0x01ffff777f710a12 0x7fbfffffffc07000 0x8ff7fffffff80e00

def z993 : W := mkw 0x0bddd3abf2800000 0x017bba757e500000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z994 : W := mkw 0x0422bc1e1de1b7db 0xa0845783c3bc36fb 0xfde7fc3e3fe3fffd 0xffbcff87c7fc7fff

def z995 : W := mkw 0x000004440465b7ca 0xa0000088808cb6f9 0x80400000003fffff 0xf00800000007ffff

def z996 : W := mkw 0x01360e816f738160 0x2026c1d02dee702c 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z997 : W := mkw 0x11360ec16f778168 0x6226c1d82deef02d 0xf7ffffc3ffffffff 0xfefffff87fffffff

def z998 : W := mkw 0x000b2d3400212400 0x000165a680042480 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z999 : W := mkw 0x7bdd43e1e21e4819 0x0f7ba87c3c43c903 0x821803c1c01c003a 0x1043007838038007

def z1000 : W := mkw 0x0022ac1e0de1b5c0 0xa0045583c1bc36b8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1001 : W := mkw 0x260995eed2ec72db 0x84c132bdda5d8e5b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1002 : W := mkw 0x301f4f64003f6800 0x0603e9ec8007ed00 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1003 : W := mkw 0x705f6f74003f6c28 0x4e0bedee8007ed85 0xf87ffffc003ffe3f 0xdf0fffff8007ffc7

def z1004 : W := mkw 0x04fffb3bb9800000 0x009fff6777300000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1005 : W := mkw 0x50566e5400372c00 0x0a0acdca8006e580 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1006 : W := mkw 0x8fa0908bffc093f2 0xb1f412117ff8127e 0x87800003ffc001f8 0x30f000007ff8003f

def z1007 : W := mkw 0x5df67a113d138d20 0x6bbecf4227a271a4 0x614670003c038e01 0x4c28ce00078071c0

def z1008 : W := mkw 0xa0000444047ffffb 0xb4000088808fffff 0x80400000003fffff 0xf00800000007ffff

def z1009 : W := mkw 0x062991aadb800000 0x00c532355b700000 0x1fb98fffffc00000 0x03f731fffff80000

def z1010 : W := mkw 0x20000444046cf1f9 0xe4000088808d9e3f 0x80000000003c71fe 0xb000000000078e3f

def z1011 : W := mkw 0x8ffffbbbfb800a00 0x11ffff777f700140 0x7fbfffffffc00e00 0x4ff7fffffff801c0

def z1012 : W := mkw 0x301f2f74003f6400 0x0603e5ee8007ec80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1013 : W := mkw 0x8089d0029408db90 0x10113a0052811b72 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1014 : W := mkw 0x11360ec16b650048 0x6226c1d82d6ca009 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z1015 : W := mkw 0x02dffbbbf2800000 0x005bff777e500000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1016 : W := mkw 0x0622b9ba5b800000 0x00c457374b700000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z1017 : W := mkw 0x220085ee42e430c9 0x844010bdc85c8619 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1018 : W := mkw 0x220985eec2ec70d9 0x844130bdd85d8e1b 0x9e980fffc3dc01fa 0x33d301fff87b803f

def z1019 : W := mkw 0x0420b01e1dc0b7c2 0xa0841603c3b816f8 0x6de7f03e3fe3ffc5 0xedbcfe07c7fc7ff8

def z1020 : W := mkw 0x505f6f3400332c00 0x0a0bede680066580 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z1021 : W := mkw 0x849dd00bb49adbb2 0x9093ba0176935b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1022 : W := mkw 0x220905ecc2ec6059 0x844120bd985d8c0b 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z1023 : W := mkw 0x0ffffbbbfb810402 0x21ffff777f702080 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1024 : W := mkw 0x2289d5eed2ec70d9 0x84513abdda5d8e1b 0xbeb9ffffc3fc71fe 0xb7d73ffff87f8e3f

def z1025 : W := mkw 0x0ffffbbbfb884000 0x01ffff777f710800 0x7fbffffffffc7006 0x8ff7ffffffff8e00

def z1026 : W := mkw 0x8fa0908bffc093f8 0x71f412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z1027 : W := mkw 0x51762a112d138520 0x6a2ec54225a270a4 0x414600003c038001 0x0828c00007807000

def z1028 : W := mkw 0x007f6b3009000000 0x000fed6601200000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z1029 : W := mkw 0x205f6f74003e6800 0x040bedee8007cd00 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1030 : W := mkw 0x220005ec42ec70d9 0x844000bd885d8e1b 0x9eb80fffc3fc71fe 0xb3d701fff87f8e3f

def z1031 : W := mkw 0x91360ec16f778b68 0x7226c1d82deef16d 0xd7fe0fc3ffff8fff 0x7affc1f87ffff1ff

def z1032 : W := mkw 0x0022bc161d61b7c0 0x20045782c3ac36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1033 : W := mkw 0x0df67a113d128120 0x01becf4227a25024 0x614670003c038001 0x0c28ce0007807000

def z1034 : W := mkw 0x03bfdbabfb800000 0x0077fb757f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1035 : W := mkw 0xd1f67a113d138f20 0x7a3ecf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z1036 : W := mkw 0xa0000444046cf3f9 0x94000088808d9e7f 0x80000000003c71fe 0xb000000000078e3f

def z1037 : W := mkw 0x80949003b41293b0 0x1012920076825276 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1038 : W := mkw 0x8ffffbbbfb9a58b0 0x11ffff777f734b16 0xffbffffffffc71fe 0xbff7ffffffff8e3f

def z1039 : W := mkw 0x009dd003b41ac920 0x0013ba0076835924 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1040 : W := mkw 0x700004440465b7c2 0xae000088808cb6f8 0x004000000023ffc5 0xe008000000047ff8

def z1041 : W := mkw 0x220905ecc2ec70d9 0x844120bd985d8e1b 0x9a980ffdc3fc71fe 0xb35301ffb87f8e3f

def z1042 : W := mkw 0x220981aec2887091 0x84413035d8510e12 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1043 : W := mkw 0x073fbbbbfb800000 0x00e7f7777f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1044 : W := mkw 0x11766a112d138120 0x622ecd4225a27024 0x614670003c038001 0x0c28ce0007807000

def z1045 : W := mkw 0x0ffffbbbfb800028 0x41ffff777f700005 0xffbfffffffc00038 0x1ff7fffffff80007

def z1046 : W := mkw 0x20000444046cf3db 0xa4000088808d9e7b 0x80000000003c71fe 0xb000000000078e3f

def z1047 : W := mkw 0x717f6f75293f6c00 0x0e2fedeea527ed80 0x797ffffc3c3ffe07 0xcf2fffff8787ffc0

def z1048 : W := mkw 0x0fb6ba9bfb800000 0x01f6d7537f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1049 : W := mkw 0x705f6f74007f6c49 0x8e0bedee800fed89 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1050 : W := mkw 0xf0000444047ffff9 0x9e000088808fffff 0x80400000003fffff 0xf00800000007ffff

def z1051 : W := mkw 0x0422bc1e1da1b780 0x00845783c3b436f0 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1052 : W := mkw 0x11360ec56f77a168 0x6226c1d8adeef42d 0xdfff8ffffffff1ff 0xbbfff1fffffffe3f

def z1053 : W := mkw 0x11360ec16f778168 0x6226c1d82deef02d 0x97980fc3ffdc01fa 0x32f301f87ffb803f

def z1054 : W := mkw 0x0df6fa9b7b800000 0x01bedf536f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1055 : W := mkw 0x20000444046cf3d9 0x84000088808d9e7b 0x80400000003fffff 0xf00800000007ffff

def z1056 : W := mkw 0x013f0ba16b000000 0x0027e1742d600000 0x5fbf8fffffc00000 0x0bf7f1fffff80000

def z1057 : W := mkw 0x5462be1e1de1b7c2 0xaa8c57c3c3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1058 : W := mkw 0x105f6f7400372400 0x020bedee8006e480 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1059 : W := mkw 0x0dff7bb17b000000 0x01bfef762f600000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1060 : W := mkw 0x100004440465b7ca 0xe2000088808cb6f9 0x004000000023ffc5 0xe008000000047ff8

def z1061 : W := mkw 0x11360ec16f77876a 0x6226c1d82deef0ed 0xd7fe0fc3ffff8fff 0x7affc1f87ffff1ff

def z1062 : W := mkw 0x0622bc1e9de1b7d3 0xa0c45783d3bc36fa 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1063 : W := mkw 0x30000444047ff7fb 0xe6000088808ffeff 0x80400000003fffff 0xf00800000007ffff

def z1064 : W := mkw 0x001dd003341adba0 0x0003ba0066835b74 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1065 : W := mkw 0x51764ec16f778968 0x6a2ec9d82deef12d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1066 : W := mkw 0x11362a112d138520 0x6226c54225a270a4 0x614670003c038e01 0x4c28ce00078071c0

def z1067 : W := mkw 0x020985eac2e410d9 0x804130bd585c821b 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z1068 : W := mkw 0x8ffffbbbfb9a4830 0x11ffff777f734906 0xfffffffffffffe3f 0xdfffffffffffffc7

def z1069 : W := mkw 0x0200908ad6c093d9 0x804012115ad8127b 0x87800003ffc001f8 0x30f000007ff8003f

def z1070 : W := mkw 0x80945001341adbb0 0x10128a0026835b76 0xe77e7003fc3fffff 0xfcefce007f87ffff

def z1071 : W := mkw 0xb39d43e1e21e4839 0x5673a87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z1072 : W := mkw 0x704b6f74002d6c00 0x0e096dee8005ad80 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z1073 : W := mkw 0x000004c166648168 0x000000982ccc902d 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z1074 : W := mkw 0x00222c140d61b7c2 0xa004458281ac36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1075 : W := mkw 0x0ff67bb97b800000 0x01fecf772f700000 0x7fbe7fffffc00000 0x0ff7cffffff80000

def z1076 : W := mkw 0x113406c16f778168 0x622680d82deef02d 0x87d803c3ffff81ff 0x30fb00787ffff03f

def z1077 : W := mkw 0x11360ac16f578168 0x6226c1582deaf02d 0xc7de03c3ffdf81fb 0x38fbc0787ffbf03f

def z1078 : W := mkw 0x00360cc16f778168 0x2006c1982deef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1079 : W := mkw 0x220985eec2ed74db 0xa44130bdd85dae9b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1080 : W := mkw 0x0f762bb96b800000 0x01eec5772d700000 0x59860ffc3fc00000 0x0b30c1ff87f80000

def z1081 : W := mkw 0x11360ac16f168128 0x4226c1582de2d025 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1082 : W := mkw 0x220905e4c26c6059 0x044120bc984d8c0b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1083 : W := mkw 0x8280908bf68093b0 0x105012117ed01276 0x87800003ffc001f8 0x30f000007ff8003f

def z1084 : W := mkw 0x5ffffbbbfb9b4c00 0x0bffff777f736980 0x7ffffffffffffe07 0xcfffffffffffffc0

def z1085 : W := mkw 0x0422bc1e1de1a540 0x20845783c3bc34a8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1086 : W := mkw 0x735d43e1e21e4839 0x4e6ba87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z1087 : W := mkw 0x0febfbbbfb800000 0x01fd7f777f700000 0x3f81ffffffc00000 0x07f03ffffff80000

def z1088 : W := mkw 0x705f6f74007f6c48 0x0e0bedee800fed89 0xf87ffffc003fffff 0xff0fffff8007ffff

def z1089 : W := mkw 0x76622ffc4be5244b 0xaecc45ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z1090 : W := mkw 0xa289912e90887291 0x94513225d2110e52 0x0801803c00007000 0x8100300780000e00

def z1091 : W := mkw 0x37222ffc4be5244b 0xe6e445ff897ca489 0x18800ffc03c00000 0x031001ff80780000

def z1092 : W := mkw 0x01360ec16f648168 0x6026c1d82dec902d 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z1093 : W := mkw 0x1ffffbbbfb930000 0x03ffff777f726000 0x7fffffffffc38001 0x0ffffffffff87000

def z1094 : W := mkw 0x0febfbbadb800000 0x01fd7f775b700000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z1095 : W := mkw 0x7422bc5e1de5b7c2 0xae84578bc3bcb6f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1096 : W := mkw 0x51762ed16f778568 0x6a2ec5da2deef0ad 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1097 : W := mkw 0x0fa0908bff809380 0x01f412117ff01270 0x07800003ffc001c0 0x20f000007ff80038

def z1098 : W := mkw 0xa289c5eec2ec78d9 0x945138bdd85d8f1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1099 : W := mkw 0x1422bc5e1de5b7ca 0xe284578bc3bcb6f9 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1100 : W := mkw 0x220985eec2ed74d9 0x844130bdd85dae9b 0x9ef98fffc3ffffff 0xf3df31fff87fffff

def z1101 : W := mkw 0xabdd43e1e21e4839 0x157ba87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z1102 : W := mkw 0x00229c0e1de1b3c0 0xa0045381c3bc3678 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1103 : W := mkw 0x8ffffbbbfb9a5ab0 0x11ffff777f734b56 0xffbfffffffdc7e3a 0xdff7fffffffb8fc7

def z1104 : W := mkw 0x0422bc1e1de1b7ea 0xe0845783c3bc36fd 0xfde7fc3e3fe3fffd 0xffbcff87c7fc7fff

def z1105 : W := mkw 0x80149003341adbb0 0x1002920066835b76 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1106 : W := mkw 0x220995eed2ec72d9 0x844132bdda5d8e5b 0xbeb9ffffc3fc7ffe 0xf7d73ffff87f8fff

def z1107 : W := mkw 0x0422bc1e1de1b7c2 0xa0845783c3bc36f8 0x79c7fc3c3fc3fe01 0xcf38ff8787f87fc0

def z1108 : W := mkw 0x809d4001a41ac930 0x1013a80034835926 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1109 : W := mkw 0x0ffffbbbfb801280 0x01ffff777f700250 0x7fbfffffffc07e00 0xcff7fffffff80fc0

def z1110 : W := mkw 0x11360ec16b760068 0x4226c1d82d6ec00d 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z1111 : W := mkw 0x11362ed56f77a568 0x6226c5daadeef4ad 0xdffe0fffffff81ff 0x3bffc1fffffff03f

def z1112 : W := mkw 0x0fe9f1bbfb800000 0x01fd3e377f700000 0x3fb9ffffffc00000 0x07f73ffffff80000

def z1113 : W := mkw 0x0f76bbbb7b800000 0x01eed7776f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1114 : W := mkw 0x100004440477b1e8 0xe2000088808ef63d 0x80400000003ff1ff 0xb00800000007fe3f

def z1115 : W := mkw 0xf1dd43e1e21e4838 0x5e3ba87c3c43c907 0x821803c1c01c003a 0x1043007838038007

def z1116 : W := mkw 0x200005e442642048 0x040000bc884c8409 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z1117 : W := mkw 0x0ffffbbbfb800602 0x01ffff777f7000c0 0x7fbfffffffc00e00 0x4ff7fffffff801c0

def z1118 : W := mkw 0x0422b81e1d80b782 0x80845703c3b016f0 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1119 : W := mkw 0xaec9f13e90887a91 0x95d93e27d2110f52 0x2801f03c00007e00 0xc5003e0780000fc0

def z1120 : W := mkw 0x012004c16b640048 0x002400982d6c8009 0x97b80fc3fffc01fe 0x32f701f87fff803f

def z1121 : W := mkw 0x1422be5e1de5b7c2 0xa28457cbc3bcb6f8 0x7de7fffe3fe3ffc5 0xefbcffffc7fc7ff8

def z1122 : W := mkw 0x0ffdd3abfb800000 0x01ffba757f700000 0x1fb98fffffc00000 0x03f731fffff80000

def z1123 : W := mkw 0x220985eac2ec4059 0x044130bd585d880b 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z1124 : W := mkw 0x10220cc04f778168 0x6204419809eef02d 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1125 : W := mkw 0x100004440477a56a 0xe2000088808ef4ad 0x80400000003f81ff 0x300800000007f03f

def z1126 : W := mkw 0x00162e1400212400 0x0002c5c280042480 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z1127 : W := mkw 0x0ffffbbbfb884800 0x01ffff777f710900 0x7fbfffffffc07e00 0xcff7fffffff80fc0

def z1128 : W := mkw 0x0522ba9a5b800000 0x00a457534b700000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z1129 : W := mkw 0x7bdd43e1e21e4828 0x4f7ba87c3c43c905 0x821803c1c01c003a 0x1043007838038007

def z1130 : W := mkw 0x001d4120001a4800 0x0003a82400034900 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1131 : W := mkw 0x83a0908bffc093f9 0xf07412117ff8127f 0x87800003ffc001f8 0x30f000007ff8003f

def z1132 : W := mkw 0x067ffbbadb800000 0x00cfff775b700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1133 : W := mkw 0x10360e412d778160 0x2206c1c825aef02c 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1134 : W := mkw 0x605d6574003e6c00 0x0c0bacae8007cd80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1135 : W := mkw 0x032981abeb800000 0x006530357d700000 0x1fb98fffffc00000 0x03f731fffff80000

def z1136 : W := mkw 0x220985eec2ec76db 0x844130bdd85d8edb 0x9eb98fffc3fc7ffe 0xf3d731fff87f8fff

def z1137 : W := mkw 0x220981eac28c5099 0x0441303d58518a13 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1138 : W := mkw 0x5ffffbbbfb920800 0x0bffff777f724100 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1139 : W := mkw 0x009dd003b01a5890 0x0013ba0076034b12 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1140 : W := mkw 0x05362a996b800000 0x00a6c5532d700000 0x5fbe0fffffc00000 0x0bf7c1fffff80000

def z1141 : W := mkw 0x0bff6bb1eb000000 0x017fed763d600000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1142 : W := mkw 0x4ffffbbbfb800c00 0x09ffff777f700180 0x7fbfffffffc00e00 0x4ff7fffffff801c0

def z1143 : W := mkw 0x01360a816b000000 0x0026c1502d600000 0xd7be0fc3fffc01fe 0x3af7c1f87fff803f

def z1144 : W := mkw 0x04222c1c0de1a542 0xa084458381bc34a8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1145 : W := mkw 0x200004440465b7cb 0xa4000088808cb6f9 0x004000000023ffc5 0xe008000000047ff8

def z1146 : W := mkw 0x2422bc5e1de5b7cb 0xa484578bc3bcb6f9 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1147 : W := mkw 0x809d5001341acb20 0x1013aa0026835964 0xe77ff003fc3fffff 0xfceffe007f87ffff

def z1148 : W := mkw 0x95b67a113d138f22 0x72b6cf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z1149 : W := mkw 0x11362ed16f778168 0x6226c5da2deef02d 0xffffffffffff81ff 0x3ffffffffffff03f

def z1150 : W := mkw 0x55767a113d138f22 0x6aaecf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z1151 : W := mkw 0x705f6f74003f6c00 0x0e0bedee8007ed80 0xfe7fffffc03fffff 0xffcffffff807ffff

def z1152 : W := mkw 0x220085eec2e430d9 0x844010bdd85c861b 0x9eb80fffc3fc01fe 0x33d701fff87f803f

def z1153 : W := mkw 0x80809003b41adbb0 0x1010120076835b76 0xe767f003fc3fffff 0xfcecfe007f87ffff

def z1154 : W := mkw 0x000984cec2ec70d8 0x80013099d85d8e1b 0x9eb98fffc3fc71fe 0xb3d731fff87f8e3f

def z1155 : W := mkw 0x0462bb3a19800000 0x008c576743300000 0x7da7fffe3fc00000 0x0fb4ffffc7f80000

def z1156 : W := mkw 0x70562f7400372400 0x0e0ac5ee8006e480 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1157 : W := mkw 0xd4f67a113d138f22 0x3a9ecf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z1158 : W := mkw 0x0ffffbbbfb801090 0x01ffff777f700212 0xffbfffffffc001f8 0x3ff7fffffff8003f

def z1159 : W := mkw 0xf0df6f74803f6c10 0x1e1bedee9007ed82 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1160 : W := mkw 0x11364ec16f778968 0x6226c9d82deef12d 0xf7fe7fc3ffff8fff 0x7effcff87ffff1ff

def z1161 : W := mkw 0x220981eac2cc50d9 0x8441303d58598a1b 0x9eb98fffc3dc01fa 0x33d731fff87b803f

def z1162 : W := mkw 0x042bb93a19800000 0x0085772743300000 0x7dbffffe3fc00000 0x0fb7ffffc7f80000

def z1163 : W := mkw 0x20022d7400252400 0x040045ae8004a480 0x7867fffc0023fe05 0xcf0cffff80047fc0

def z1164 : W := mkw 0x0fe23bb97b800000 0x01fc47772f700000 0x19800ffc3fc00000 0x033001ff87f80000

def z1165 : W := mkw 0x809dd123b41adbb0 0x1013ba2476835b76 0xff7ffffffc3fffff 0xffefffffff87ffff

def z1166 : W := mkw 0xb0000444047ffbf9 0xf6000088808fff7f 0x80400000003fffff 0xf00800000007ffff

def z1167 : W := mkw 0x0400b41e14e0b7c2 0x80801683c29c16f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1168 : W := mkw 0x11360a816f138120 0x6226c1502de27024 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1169 : W := mkw 0x0fa091abfb800000 0x01f412357f700000 0x1f800fffffc00000 0x03f001fffff80000

def z1170 : W := mkw 0x057ffbbb7b800000 0x00afff776f700000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1171 : W := mkw 0x0ffffbbbfb884010 0x01ffff777f710802 0xffbfffffffdc003a 0x1ff7fffffffb8007

def z1172 : W := mkw 0x000004c046648148 0x0000009808cc9029 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1173 : W := mkw 0x04223c141d61a742 0x2084478283ac34e8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1174 : W := mkw 0x747f6f74093f6c02 0x2e8fedee8127ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1175 : W := mkw 0x605f6f3400296c00 0x0c0bede680052d80 0x787ffffc0023fe05 0xcf0fffff80047fc0

def z1176 : W := mkw 0x01360ec16f658148 0x2026c1d82decb029 0xd7fe0fc3ffff81ff 0x3affc1f87ffff03f

def z1177 : W := mkw 0x0eddf1bbf2800000 0x01dbbe377e500000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1178 : W := mkw 0x8df67a113d138f22 0x31becf4227a271e4 0x614670003c038e01 0x4c28ce00078071c0

def z1179 : W := mkw 0x70000444047fed40 0x2e000088808ffda8 0x00400000003fffc7 0xe00800000007fff8

def z1180 : W := mkw 0x829d41a1e21a4830 0x1053a8343c434906 0x821803c1c01c003a 0x1043007838038007

def z1181 : W := mkw 0x000905e042640048 0x000120bc084c8009 0x9eb98fffc3fc01fe 0x33d731fff87f803f

def z1182 : W := mkw 0x0ffffbbbfb920020 0x01ffff777f724004 0xffbfffffffdc003a 0x1ff7fffffffb8007

def z1183 : W := mkw 0x0ffffbbbfb800000 0x01ffff777f700000 0xffbffffffffc01fe 0x3ff7ffffffff803f

def z1184 : W := mkw 0x01fffbb3fb000000 0x003fff767f600000 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1185 : W := mkw 0x705f6b34001b6c00 0x0e0bed6680036d80 0x787ffffc0003fe01 0xcf0fffff80007fc0

def z1186 : W := mkw 0x8289d12a90885a90 0x10513a2552110b52 0x2801f03c00007e00 0xc5003e0780000fc0

def z1187 : W := mkw 0x0d62be1e1de1b7c2 0xa1ac57c3c3bc36f8 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1188 : W := mkw 0x0ffffbbbfb801091 0x81ffff777f700212 0x7fbfffffffc00000 0x0ff7fffffff80000

def z1189 : W := mkw 0x715d43e1621e4800 0x0e2ba87c2c43c900 0x021803c1c01c0002 0x0043007838038000

def z1190 : W := mkw 0x2609b13e90887091 0x84c13627d2110e12 0x2801f03c00007000 0x85003e0780000e00

def z1191 : W := mkw 0x707f6f74097f6c40 0x2e0fedee812fed88 0x78fffffc03fffe07 0xcf1fffff807fffc0

def z1192 : W := mkw 0x101f6e54003f6c00 0x0203edca8007ed80 0x787ffffc003ffe07 0xcf0fffff8007ffc0

def z1193 : W := mkw 0x0422b81a1d819782 0x2084570343b032f0 0x7de7fc3e3fe3ffc5 0xefbcff87c7fc7ff8

def z1194 : W := mkw 0x0422b81e1dc1b7c2 0xa0845703c3b836f8 0x6dc7f03e3fc3ffc1 0xedb8fe07c7f87ff8

def z1195 : W := mkw 0x0fff7bb97b800000 0x01ffef772f700000 0x79bffffc3fc00000 0x0f37ffff87f80000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z9,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z10,z6]),(0,[z11,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z12])],[(0,[z8,z2,z13,z3,z4,z5,z6]),(0,[z8,z14,z2,z3,z4,z5,z6]),(0,[z15,z8,z3,z4,z5,z6,z12]),(0,[z8,z2,z3,z4,z16,z5,z6])],[(0,[z8,z17,z3,z9,z4,z5,z6]),(0,[z8,z2,z18,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z19,z5,z6])],[(0,[z20,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z21]),(0,[z22,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z23,z5,z6]),(0,[z8,z24,z2,z3,z4,z25,z6]),(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z26,z4,z5,z6]),(0,[z27,z8,z2,z3,z4,z5,z6])],[(0,[z2,z28,z3,z4,z29,z5,z6]),(0,[z30,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z31,z5,z32,z6])],[(0,[z8,z2,z3,z23,z9,z5,z6]),(0,[z8,z2,z3,z4,z5,z33,z6]),(0,[z34,z35,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z36,z4,z5,z6]),(0,[z8,z37,z2,z3,z4,z5,z6]),(0,[z38,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z39,z5,z6])],[(0,[z8,z2,z3,z40,z4,z5,z6]),(1,[z8,z41,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z42])],[(0,[z43,z7,z2,z3,z4,z5,z6]),(0,[z44,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z45,z6]),(0,[z8,z2,z3,z4,z5,z46,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z47,z6]),(0,[z48,z8,z3,z4,z5,z49,z6]),(0,[z50,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z51,z5,z6])],[(1,[z8,z52,z3,z4,z5,z6]),(1,[z53,z8,z2,z4,z5,z6]),(1,[z8,z2,z3,z5,z6,z54])],[(0,[z8,z55,z2,z3,z4,z5,z6]),(0,[z38,z8,z2,z3,z4,z56,z6])],[(0,[z57,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z58,z3,z4,z5,z6]),(0,[z8,z59,z2,z3,z4,z5,z6]),(0,[z8,z60,z2,z3,z4,z5,z6]),(0,[z61,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z62,z6]),(0,[z8,z2,z3,z63,z4,z5,z6]),(0,[z8,z64,z2,z3,z4,z5,z6]),(0,[z8,z2,z65,z3,z4,z66,z6])],[(0,[z8,z3,z4,z67,z5,z68,z6]),(0,[z8,z2,z3,z4,z69,z5,z6]),(0,[z70,z2,z3,z4,z5,z71,z6]),(0,[z8,z2,z3,z4,z5,z6,z72]),(0,[z8,z2,z3,z4,z5,z73,z6]),(0,[z8,z2,z3,z4,z5,z6,z74])],[(0,[z8,z2,z3,z4,z5,z75,z6]),(0,[z76,z8,z77,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z78,z5,z6])],[(0,[z79,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z80,z3,z4,z5,z6]),(0,[z81,z82,z2,z3,z4,z5,z6]),(0,[z83,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z84]),(0,[z8,z2,z3,z4,z5,z6,z85])]],
   [[(0,[z0,z8,z2,z3,z86,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z87]),(0,[z88,z8,z2,z3,z89,z5,z6]),(0,[z48,z8,z90,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z91,z5,z6])],[(0,[z8,z2,z3,z92,z4,z5,z6]),(0,[z8,z2,z3,z4,z93,z5,z94]),(0,[z8,z2,z3,z4,z5,z95,z6])],[(1,[z8,z96,z3,z4,z5,z6]),(0,[z15,z8,z2,z3,z4,z5,z49])],[(0,[z82,z8,z2,z3,z4,z5,z6]),(0,[z8,z3,z97,z4,z98,z5,z6]),(0,[z8,z2,z3,z4,z99,z5,z6]),(0,[z8,z2,z3,z4,z100,z5,z6])],[(0,[z101,z8,z102,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z103,z6]),(0,[z104,z8,z2,z3,z4,z5,z6]),(0,[z8,z105,z2,z3,z4,z5,z6])],[(0,[z8,z106,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z107,z4,z5,z6]),(0,[z8,z2,z108,z3,z4,z5,z6]),(0,[z8,z109,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z110,z9,z4,z5]),(0,[z8,z2,z3,z4,z4,z5,z6]),(0,[z8,z2,z3,z4,z111,z5,z6]),(0,[z112,z8,z2,z3,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z114])],[(1,[z15,z8,z3,z4,z5,z12]),(0,[z115,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z116])]],
   [[(0,[z1,z2,z102,z3,z4,z5,z6]),(0,[z8,z2,z117,z3,z4,z5,z6]),(0,[z118,z48,z8,z2,z3,z5,z6]),(0,[z15,z8,z64,z3,z4,z5,z6]),(0,[z118,z8,z2,z3,z119,z5,z6])],[(0,[z8,z2,z120,z3,z4,z5,z6]),(1,[z8,z2,z121,z4,z5,z6]),(0,[z34,z8,z2,z3,z4,z5,z6]),(0,[z76,z122,z8,z2,z4,z5,z6])],[(0,[z123,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z124,z4,z25,z6]),(0,[z8,z2,z3,z125,z4,z5,z6]),(0,[z8,z126,z2,z3,z4,z5,z6])],[(0,[z8,z127,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z128,z6]),(0,[z8,z2,z3,z4,z129,z5,z6]),(0,[z38,z8,z2,z3,z86,z5,z6]),(0,[z8,z41,z3,z4,z130,z5,z6])],[(0,[z131,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z132]),(1,[z133,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z94])],[(0,[z8,z2,z3,z110,z4,z5,z6]),(0,[z8,z2,z134,z3,z4,z5,z6]),(0,[z8,z2,z135,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z136,z6])],[(1,[z8,z2,z3,z4,z6,z87]),(0,[z8,z2,z3,z4,z5,z137,z6]),(0,[z76,z8,z2,z3,z130,z5,z6]),(0,[z138,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z139]),(0,[z8,z3,z4,z140,z5,z141,z6]),(0,[z8,z2,z3,z4,z142,z5,z6])],[(0,[z131,z8,z2,z3,z4,z5,z6]),(0,[z143,z101,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z144]),(0,[z0,z43,z2,z3,z4,z5,z6]),(0,[z8,z145,z2,z3,z4,z5,z6]),(0,[z146,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z130,z5,z56,z6]),(0,[z147,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z148])]],
   [[(0,[z8,z2,z3,z4,z5,z149,z6]),(0,[z8,z2,z3,z4,z5,z6,z150]),(0,[z8,z2,z3,z4,z5,z151,z6])],[(0,[z152,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z153,z5]),(0,[z154,z2,z3,z155,z4,z5,z6]),(0,[z8,z2,z135,z3,z156,z5,z6])],[(0,[z8,z2,z3,z4,z157,z5,z6]),(0,[z8,z2,z3,z4,z158,z5,z6]),(0,[z159,z8,z2,z3,z4,z5,z6]),(0,[z160,z8,z2,z3,z4,z5,z6]),(0,[z161,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z162]),(0,[z8,z2,z3,z4,z5,z6,z163])],[(0,[z164,z8,z2,z3,z4,z5,z6]),(0,[z165,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z166,z6]),(0,[z8,z2,z3,z167,z4,z5,z6])],[(0,[z8,z2,z3,z168,z4,z5,z6]),(0,[z35,z8,z2,z65,z3,z4,z6]),(0,[z8,z169,z3,z4,z5,z170,z6]),(1,[z8,z3,z4,z19,z5,z6]),(0,[z171,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z172,z6]),(0,[z8,z173,z2,z3,z4,z5,z6])],[(0,[z8,z2,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z174])],[(0,[z8,z2,z3,z4,z5,z175,z6]),(0,[z15,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z176,z5,z6])],[(0,[z177,z8,z2,z3,z4,z5,z6]),(0,[z48,z8,z2,z3,z98,z5,z6]),(0,[z138,z8,z3,z4,z178,z5,z6]),(0,[z8,z2,z3,z4,z5,z179,z6])]],
   [[(0,[z53,z8,z2,z3,z4,z5,z6])],[(0,[z53,z8,z2,z4,z25,z5,z6]),(0,[z0,z8,z2,z3,z4,z6,z94]),(0,[z8,z2,z3,z4,z67,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z180]),(0,[z8,z2,z3,z4,z5,z181,z6]),(0,[z8,z2,z182,z3,z4,z5,z6]),(0,[z8,z90,z3,z4,z183,z5,z6]),(1,[z8,z2,z65,z4,z141,z6])],[(0,[z8,z2,z3,z184,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z170,z6]),(0,[z88,z8,z2,z3,z4,z5,z6]),(0,[z8,z185,z2,z3,z98,z5,z6]),(1,[z8,z3,z4,z5,z6,z186])],[(0,[z187,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z3,z4,z5,z6]),(0,[z188,z8,z2,z3,z9,z4,z5]),(0,[z189,z8,z2,z3,z4,z66,z6])],[(0,[z8,z2,z3,z190,z4,z5,z6]),(0,[z8,z2,z3,z191,z4,z5,z6]),(0,[z192,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z193]),(0,[z194,z8,z2,z3,z4,z5,z94])],[(0,[z8,z2,z3,z9,z4,z5,z6]),(1,[z8,z2,z4,z195,z5,z6])],[(0,[z8,z2,z3,z196,z4,z5,z6]),(0,[z8,z2,z3,z4,z178,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z197]),(0,[z8,z198,z2,z3,z4,z5,z6])],[(0,[z8,z2,z199,z3,z4,z5,z6])]],
   [[(0,[z8,z200,z2,z3,z4,z5,z6]),(0,[z201,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z202,z6]),(0,[z0,z8,z2,z3,z4,z93,z6]),(0,[z203,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z204]),(0,[z8,z205,z3,z4,z5,z6,z12]),(0,[z8,z2,z3,z4,z5,z206,z6]),(0,[z8,z2,z3,z4,z5,z207,z6]),(0,[z8,z2,z3,z208,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z209,z6])],[(0,[z8,z210,z2,z3,z4,z5,z6]),(0,[z211,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z212,z5,z6]),(0,[z213,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z119,z4,z5,z73])],[(0,[z43,z8,z2,z28,z4,z5,z6]),(0,[z188,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z214,z5,z6]),(0,[z8,z215,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z216,z4,z5,z6]),(0,[z8,z2,z135,z3,z86,z5,z6]),(0,[z8,z217,z2,z3,z4,z5,z6]),(0,[z218,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z219]),(0,[z8,z2,z220,z3,z4,z5,z6]),(0,[z76,z7,z8,z2,z4,z5,z6]),(0,[z221,z2,z3,z4,z5,z6,z12])],[(0,[z8,z222,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z223,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z224,z6]),(0,[z8,z2,z135,z3,z178,z5,z6])],[(0,[z8,z2,z225,z3,z4,z5,z6]),(0,[z101,z2,z3,z4,z5,z170,z6]),(0,[z8,z226,z2,z3,z4,z5,z6]),(0,[z131,z48,z8,z3,z4,z5,z6]),(0,[z227,z8,z2,z3,z4,z5,z6]),(0,[z81,z8,z2,z228,z3,z4,z5]),(1,[z143,z8,z89,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z229,z6]),(1,[z230,z2,z3,z25,z5,z6]),(0,[z8,z231,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z232]),(0,[z8,z2,z3,z4,z233,z5,z6])]],
   [[(0,[z234,z8,z2,z3,z4,z5,z6]),(0,[z235,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z236]),(0,[z237,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z238,z4,z5,z6]),(1,[z239,z2,z3,z4,z5,z6]),(0,[z118,z8,z2,z3,z4,z5,z240])],[(0,[z2,z28,z3,z9,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z5,z6]),(0,[z8,z2,z3,z4,z5,z241,z6]),(0,[z242,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z243,z4,z5,z6]),(0,[z118,z8,z2,z3,z4,z5,z73])],[(0,[z48,z101,z8,z3,z4,z5,z6]),(0,[z8,z244,z2,z3,z4,z5,z6]),(1,[z34,z8,z3,z4,z71,z6]),(0,[z8,z2,z3,z4,z5,z6,z245]),(0,[z8,z2,z3,z246,z4,z5,z6]),(0,[z122,z8,z2,z3,z4,z5,z6]),(0,[z38,z8,z2,z3,z4,z130,z6]),(0,[z8,z2,z3,z4,z93,z247,z6])],[(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z29,z5,z6]),(0,[z8,z2,z3,z4,z5,z248,z6]),(0,[z8,z2,z3,z4,z5,z249,z6]),(0,[z250,z8,z2,z3,z4,z5,z6])],[(0,[z101,z8,z64,z3,z4,z5,z6]),(1,[z188,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z153,z5,z6]),(0,[z8,z2,z3,z4,z251,z5,z6]),(0,[z8,z252,z2,z3,z4,z5,z6])],[(0,[z8,z2,z17,z3,z4,z5,z6]),(0,[z15,z48,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z253,z4,z5,z6]),(0,[z122,z8,z2,z228,z4,z5,z6]),(0,[z122,z8,z2,z4,z5,z6,z197]),(0,[z254,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z255,z5,z6])],[(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z256,z4,z5,z6]),(0,[z8,z185,z64,z3,z4,z5,z6]),(0,[z8,z257,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z56,z6]),(0,[z8,z2,z3,z4,z5,z6,z240])],[(0,[z8,z2,z28,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z258]),(0,[z76,z189,z8,z2,z4,z5,z6])]],
   [[(0,[z8,z2,z259,z3,z4,z5,z6]),(1,[z83,z8,z2,z4,z5,z6])],[(0,[z8,z2,z3,z23,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z236])],[(1,[z260,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z261,z4,z5,z6]),(0,[z8,z64,z2,z3,z4,z5,z12])],[(0,[z8,z2,z3,z4,z262,z5,z6]),(0,[z8,z2,z3,z4,z263,z5,z6]),(0,[z8,z2,z264,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z265,z6]),(0,[z8,z2,z3,z4,z5,z32,z6]),(0,[z8,z266,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z267,z240])],[(0,[z8,z2,z3,z4,z5,z6,z268]),(0,[z8,z2,z269,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z270,z5,z6])],[(0,[z271,z8,z2,z3,z4,z5,z6]),(1,[z138,z8,z3,z4,z5,z6]),(0,[z8,z2,z135,z3,z5,z6,z240]),(0,[z8,z2,z228,z3,z4,z5,z6]),(0,[z122,z8,z2,z3,z4,z5,z32]),(0,[z8,z2,z3,z4,z5,z6,z272])],[(0,[z8,z2,z3,z4,z5,z6,z273]),(0,[z8,z2,z3,z4,z5,z6,z274]),(0,[z275,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z32,z6,z197]),(0,[z276,z8,z2,z3,z4,z5,z6]),(0,[z8,z277,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z6]),(0,[z278,z8,z2,z3,z4,z5,z6]),(0,[z101,z2,z3,z4,z29,z5,z6]),(0,[z279,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z28,z3,z4,z5,z6]),(0,[z280,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z281,z5,z6]),(0,[z8,z2,z282,z3,z4,z5,z6]),(0,[z48,z8,z2,z3,z97,z5,z6]),(1,[z122,z8,z2,z4,z5,z197]),(0,[z8,z2,z3,z86,z4,z247,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z283]),(0,[z8,z284,z2,z3,z4,z5,z6]),(0,[z76,z143,z8,z2,z4,z5,z6]),(0,[z285,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z286]),(0,[z8,z2,z3,z287,z4,z5,z6])],[(0,[z35,z8,z2,z3,z4,z6,z94]),(0,[z48,z8,z2,z135,z3,z5,z6]),(0,[z8,z90,z3,z97,z4,z5,z6]),(0,[z288,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z289,z3,z4,z5,z6])],[(0,[z101,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z290,z6]),(0,[z8,z185,z2,z3,z97,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z291]),(0,[z8,z2,z3,z4,z5,z6,z292])],[(1,[z8,z3,z4,z67,z5,z6]),(0,[z8,z2,z156,z4,z178,z5,z6]),(0,[z293,z8,z2,z3,z4,z5,z6])],[(0,[z143,z8,z3,z4,z5,z6,z12]),(0,[z8,z185,z2,z135,z3,z5,z6])],[(0,[z8,z294,z2,z3,z4,z5,z6]),(0,[z295,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z296,z5,z6])],[(0,[z8,z2,z3,z4,z5,z297,z6]),(0,[z279,z8,z2,z3,z9,z5,z6]),(0,[z8,z2,z298,z3,z4,z5,z6]),(0,[z8,z299,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z300])],[(0,[z81,z2,z3,z4,z5,z6,z232]),(0,[z8,z2,z3,z4,z5,z301,z6]),(0,[z302,z8,z2,z3,z4,z5,z6]),(0,[z194,z8,z90,z2,z3,z4,z6]),(0,[z8,z2,z303,z3,z4,z5,z6]),(1,[z304,z8,z2,z3,z4,z5])]],
   [[(0,[z35,z8,z2,z3,z4,z93,z6]),(0,[z305,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z306,z4,z5,z6]),(0,[z8,z307,z2,z3,z4,z5,z6]),(0,[z34,z8,z2,z3,z4,z71,z6]),(0,[z8,z2,z3,z4,z5,z308,z6])],[(0,[z8,z2,z309,z3,z4,z5,z6]),(0,[z8,z64,z205,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z310,z5,z6])],[(0,[z8,z2,z3,z4,z311,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z312]),(0,[z76,z8,z2,z3,z178,z5,z6]),(0,[z8,z2,z3,z4,z313,z5,z6])],[(0,[z314,z8,z2,z3,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z8,z2,z28,z4,z5,z141,z6]),(0,[z8,z2,z3,z4,z5,z315,z6]),(0,[z8,z2,z3,z4,z5,z6,z316])],[(0,[z8,z2,z3,z317,z4,z5,z6]),(1,[z8,z169,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z318,z6])],[(0,[z131,z143,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z319,z4,z5,z6])],[(0,[z81,z8,z2,z3,z4,z5,z6]),(0,[z320,z8,z2,z3,z4,z5,z6])],[(0,[z8,z64,z3,z4,z5,z71,z6]),(0,[z8,z2,z3,z4,z321,z5,z6]),(0,[z8,z2,z3,z322,z4,z5,z6])]],
   [[(0,[z8,z2,z323,z3,z9,z4,z6]),(0,[z189,z8,z2,z28,z4,z5,z6]),(1,[z8,z2,z3,z4,z324,z6]),(0,[z189,z8,z2,z4,z66,z5,z6])],[(0,[z154,z8,z2,z135,z3,z5,z6]),(0,[z8,z2,z3,z325,z4,z5,z6])],[(0,[z8,z2,z3,z4,z326,z5,z6]),(0,[z327,z8,z2,z3,z4,z5,z6]),(0,[z328,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z329,z4,z5,z6]),(0,[z48,z8,z3,z4,z98,z5,z6]),(0,[z8,z2,z3,z4,z5,z330,z6]),(1,[z113,z8,z2,z4,z5,z6])],[(0,[z331,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z332,z4,z5,z6]),(0,[z15,z8,z2,z3,z4,z5,z12]),(0,[z8,z2,z3,z4,z5,z333,z6]),(0,[z8,z2,z156,z4,z5,z141,z6]),(0,[z8,z2,z3,z4,z5,z334,z6]),(0,[z335,z8,z2,z3,z4,z5,z6]),(0,[z194,z8,z336,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z337,z5,z6]),(0,[z8,z2,z3,z4,z5,z338,z6]),(0,[z8,z2,z3,z339,z4,z5,z6])],[(0,[z131,z8,z3,z4,z183,z5,z6]),(0,[z340,z8,z2,z3,z4,z5,z6]),(0,[z34,z8,z205,z3,z4,z5,z6]),(0,[z8,z2,z3,z341,z4,z5,z6])],[(0,[z8,z2,z342,z3,z4,z5,z6]),(1,[z8,z17,z3,z4,z5,z6]),(1,[z8,z3,z4,z255,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z343,z6]),(0,[z8,z2,z135,z156,z4,z5,z6]),(1,[z189,z8,z2,z4,z66,z6]),(1,[z344,z8,z2,z4,z5,z6])],[(0,[z345,z8,z2,z3,z4,z5,z6]),(0,[z346,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z347,z5,z6])],[(0,[z8,z2,z3,z4,z348,z5,z6]),(0,[z8,z169,z2,z3,z4,z5,z6]),(0,[z76,z8,z2,z3,z5,z6,z240]),(1,[z8,z2,z3,z86,z56,z6])],[(0,[z260,z8,z2,z102,z3,z4,z6]),(0,[z35,z2,z3,z4,z29,z5,z6]),(0,[z143,z8,z64,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z349]),(0,[z8,z2,z3,z341,z4,z6,z240])],[(0,[z131,z8,z205,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z29,z5,z6]),(0,[z8,z2,z3,z4,z350,z5,z6]),(0,[z8,z2,z3,z4,z5,z351,z6]),(0,[z0,z189,z8,z2,z3,z4,z6]),(0,[z8,z352,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z183,z5,z6]),(0,[z34,z8,z3,z4,z5,z71,z6]),(0,[z133,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z353,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z354])],[(1,[z43,z2,z9,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z355,z6]),(0,[z8,z2,z3,z356,z4,z5,z6]),(0,[z8,z90,z2,z3,z4,z247,z6]),(0,[z8,z2,z3,z4,z5,z357,z6])],[(0,[z35,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z358,z5,z6]),(0,[z8,z2,z3,z4,z5,z359,z6]),(0,[z360,z8,z2,z3,z4,z5,z6]),(0,[z361,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z362,z5,z6]),(0,[z8,z2,z3,z4,z5,z46,z141]),(0,[z8,z2,z363,z3,z4,z5,z6]),(1,[z118,z8,z2,z3,z5,z240])],[(1,[z8,z2,z3,z110,z4,z5]),(1,[z7,z2,z28,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z364]),(0,[z8,z2,z3,z4,z365,z5,z6])]],
   [[(0,[z101,z8,z3,z4,z5,z6,z12]),(0,[z230,z154,z2,z3,z4,z5,z6]),(1,[z38,z8,z2,z3,z130,z6])],[(0,[z366,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z367,z5,z6]),(0,[z8,z2,z3,z368,z4,z5,z6]),(0,[z8,z2,z3,z4,z93,z5,z247])],[(0,[z8,z2,z205,z3,z4,z5,z6]),(0,[z8,z185,z3,z4,z5,z6,z12]),(0,[z8,z2,z3,z369,z4,z5,z6])],[(0,[z8,z2,z3,z4,z370,z5,z6]),(0,[z2,z3,z4,z29,z5,z68,z6]),(0,[z8,z77,z2,z205,z4,z5,z6])],[(0,[z8,z371,z2,z3,z9,z4,z6]),(0,[z8,z2,z3,z4,z372,z5,z6])],[(0,[z8,z2,z3,z4,z373,z5,z6]),(0,[z8,z2,z4,z373,z25,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z374]),(0,[z8,z2,z3,z156,z4,z5,z6])],[(0,[z154,z8,z2,z3,z25,z5,z6]),(0,[z8,z2,z375,z3,z4,z5,z6]),(0,[z8,z2,z3,z376,z4,z5,z6])]],
   [[(1,[z101,z102,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z377,z5,z6]),(1,[z81,z2,z3,z4,z5,z232]),(0,[z8,z77,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z378,z5,z6]),(0,[z8,z2,z3,z4,z5,z71,z6]),(0,[z379,z8,z2,z3,z4,z5,z6])],[(0,[z380,z8,z2,z3,z4,z5,z6]),(0,[z381,z8,z2,z3,z4,z5,z6]),(0,[z143,z8,z2,z3,z4,z5,z6]),(0,[z382,z8,z2,z3,z4,z6,z12]),(1,[z76,z8,z2,z178,z5,z6]),(0,[z8,z2,z135,z3,z119,z5,z6]),(0,[z8,z3,z4,z130,z255,z5,z6]),(0,[z8,z2,z383,z3,z4,z5,z6])],[(0,[z221,z8,z2,z3,z4,z5,z6])],[(0,[z384,z8,z2,z3,z4,z25,z5]),(0,[z35,z8,z2,z3,z86,z4,z6]),(0,[z8,z385,z2,z3,z4,z5,z6]),(0,[z386,z8,z2,z3,z4,z5,z6])],[(0,[z8,z3,z368,z4,z25,z5,z6])],[(1,[z384,z8,z2,z3,z4,z5]),(0,[z0,z8,z2,z117,z4,z5,z6]),(0,[z335,z8,z3,z4,z5,z6,z240]),(0,[z387,z8,z2,z3,z4,z5,z6])],[(1,[z8,z2,z117,z4,z5,z6])],[]],
   [[(0,[z0,z8,z90,z2,z3,z4,z6]),(0,[z388,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z389,z3,z4,z5,z6]),(0,[z390,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z65,z3,z4,z141,z6])],[(0,[z81,z118,z8,z2,z3,z4,z5]),(0,[z8,z391,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z392,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z393])],[(0,[z8,z394,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z395,z6]),(0,[z8,z2,z3,z396,z4,z5,z6])],[(0,[z8,z2,z3,z4,z397,z5,z6]),(0,[z398,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z399]),(0,[z8,z2,z3,z86,z4,z130,z6]),(0,[z8,z2,z3,z400,z4,z5,z6]),(0,[z8,z2,z3,z401,z4,z5,z6])],[(0,[z133,z8,z2,z4,z5,z6,z12]),(0,[z8,z2,z3,z4,z5,z6,z267]),(0,[z8,z2,z3,z4,z93,z5,z6])],[(0,[z8,z2,z3,z4,z402,z5,z6]),(0,[z403,z8,z2,z3,z4,z5,z6]),(0,[z189,z35,z8,z2,z3,z4,z6]),(0,[z76,z8,z2,z3,z4,z5,z6]),(0,[z122,z8,z2,z156,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z404])],[(0,[z131,z101,z2,z3,z4,z5,z6]),(0,[z131,z8,z3,z97,z4,z5,z6]),(0,[z8,z2,z405,z3,z4,z5,z6]),(0,[z406,z8,z2,z3,z4,z5,z6])],[(0,[z304,z8,z2,z3,z4,z5,z6]),(0,[z407,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z155,z4,z5,z6]),(0,[z8,z2,z3,z4,z408,z5,z6]),(0,[z82,z8,z2,z3,z4,z5,z232]),(0,[z76,z8,z2,z4,z178,z5,z6])],[(0,[z8,z2,z3,z4,z5,z409,z6]),(0,[z8,z2,z3,z4,z410,z5,z6]),(0,[z8,z2,z3,z4,z411,z5,z6]),(0,[z2,z3,z4,z5,z412,z71,z6]),(0,[z76,z8,z2,z3,z156,z5,z6]),(0,[z8,z413,z2,z3,z4,z5,z6]),(1,[z8,z2,z4,z5,z6,z163])],[(0,[z414,z8,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z28,z4,z5,z6]),(0,[z8,z2,z3,z4,z415,z5,z6]),(1,[z8,z2,z3,z4,z5,z46])],[(0,[z8,z2,z416,z3,z4,z5,z6]),(0,[z48,z8,z2,z3,z5,z73,z6]),(0,[z8,z2,z3,z4,z5,z412,z6]),(0,[z417,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z418,z5,z6]),(0,[z82,z8,z2,z3,z4,z5,z170]),(0,[z8,z2,z3,z97,z4,z5,z6]),(0,[z8,z2,z3,z4,z419,z5,z6]),(0,[z194,z8,z420,z3,z4,z5,z6])],[(1,[z8,z2,z3,z124,z4,z6]),(0,[z15,z8,z3,z97,z4,z5,z6])],[(0,[z8,z2,z3,z4,z421,z5,z6]),(0,[z8,z2,z422,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z423,z6]),(1,[z88,z8,z2,z3,z5,z6]),(0,[z76,z8,z185,z2,z3,z5,z6]),(0,[z8,z185,z2,z3,z5,z73,z6]),(0,[z8,z2,z3,z4,z5,z424,z6]),(0,[z8,z2,z425,z3,z4,z5,z6]),(0,[z8,z426,z2,z3,z4,z5,z6]),(0,[z427,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z428,z6]),(0,[z194,z34,z8,z2,z3,z4,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z429]),(0,[z143,z48,z8,z3,z4,z5,z6]),(0,[z8,z77,z2,z4,z5,z32,z6]),(0,[z430,z8,z2,z3,z4,z5,z6]),(0,[z8,z64,z3,z4,z5,z49,z6]),(0,[z8,z431,z2,z3,z4,z5,z6])],[(1,[z8,z2,z4,z373,z5,z6]),(0,[z8,z2,z3,z432,z4,z5,z6]),(0,[z8,z2,z3,z86,z4,z5,z6]),(0,[z8,z41,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z433,z5,z6]),(0,[z8,z2,z3,z4,z434,z5,z6])],[(0,[z230,z8,z2,z135,z3,z5,z6]),(0,[z8,z2,z3,z4,z435,z5,z6]),(1,[z8,z2,z4,z5,z6,z374]),(0,[z8,z2,z3,z4,z436,z5,z6]),(0,[z8,z2,z4,z66,z5,z141,z6]),(0,[z437,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z6,z267])],[(0,[z8,z52,z2,z3,z4,z5,z6]),(1,[z8,z3,z368,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z438,z6]),(0,[z8,z439,z2,z3,z4,z5,z6])],[(0,[z48,z8,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z412,z6]),(0,[z8,z2,z3,z4,z247,z6,z94])],[(0,[z8,z2,z440,z3,z4,z5,z6]),(0,[z441,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z442,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z443,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z444])],[(0,[z445,z8,z2,z3,z4,z5,z6]),(0,[z446,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z447,z3,z4,z5,z6]),(0,[z8,z2,z448,z3,z4,z5,z6]),(0,[z76,z48,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z86,z4,z56,z6]),(0,[z8,z2,z3,z4,z5,z449,z6])],[(0,[z131,z8,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z450,z4,z5,z6]),(0,[z8,z185,z2,z3,z4,z5,z6]),(0,[z8,z3,z97,z4,z5,z71,z6]),(0,[z8,z2,z3,z4,z5,z6,z451])]],
   [[(0,[z8,z64,z90,z3,z4,z5,z6])],[(0,[z452,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z453]),(0,[z8,z2,z3,z454,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z455]),(0,[z76,z8,z2,z4,z5,z141,z6]),(0,[z8,z2,z3,z4,z456,z5,z6]),(0,[z189,z8,z2,z3,z4,z5,z6])],[(0,[z8,z52,z3,z4,z25,z5,z6]),(0,[z34,z143,z8,z3,z4,z5,z6]),(0,[z76,z8,z2,z135,z4,z5,z6])],[(0,[z76,z8,z2,z3,z86,z5,z6]),(0,[z457,z8,z2,z3,z4,z5,z6]),(0,[z458,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z228,z3,z4,z5,z32])],[(0,[z8,z205,z3,z4,z183,z5,z6]),(0,[z459,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z460,z4,z5,z6])],[(0,[z461,z8,z2,z3,z4,z5,z6]),(0,[z8,z462,z2,z3,z4,z5,z6]),(0,[z76,z8,z2,z4,z5,z32,z6]),(0,[z463,z8,z2,z3,z4,z5,z6]),(0,[z464,z8,z2,z3,z4,z5,z6]),(0,[z464,z2,z3,z4,z5,z6,z240])],[(0,[z8,z2,z3,z5,z6,z54,z12])],[(0,[z465,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z466,z4,z5,z6]),(0,[z189,z8,z2,z3,z4,z141,z6]),(1,[z8,z2,z3,z362,z5,z6])]],
   [[(0,[z467,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z468,z141,z6])],[(0,[z469,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z470,z5,z6]),(0,[z8,z2,z471,z3,z4,z5,z6])],[(0,[z8,z2,z3,z472,z4,z5,z6]),(0,[z473,z8,z2,z3,z4,z5,z6]),(0,[z48,z8,z185,z3,z4,z5,z6]),(0,[z474,z8,z2,z3,z4,z5,z6]),(1,[z8,z431,z3,z4,z5,z6])],[(0,[z154,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z475]),(0,[z82,z8,z2,z3,z119,z4,z5]),(0,[z476,z8,z2,z3,z4,z5,z6])],[(0,[z43,z2,z3,z9,z4,z5,z6]),(0,[z8,z2,z323,z3,z4,z5,z6]),(0,[z8,z24,z2,z3,z4,z5,z6]),(0,[z477,z8,z2,z3,z4,z5,z6]),(0,[z34,z8,z90,z3,z4,z5,z6]),(1,[z478,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z479,z6])],[(1,[z8,z90,z3,z4,z183,z6]),(0,[z480,z8,z2,z3,z4,z5,z6]),(0,[z122,z8,z2,z3,z4,z5,z197]),(0,[z8,z2,z481,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z68,z6]),(1,[z382,z8,z2,z3,z4,z6]),(0,[z482,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z230,z8,z2,z3,z25,z5,z6]),(0,[z76,z230,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z483,z4,z5,z6]),(0,[z8,z484,z2,z3,z4,z5,z6]),(0,[z8,z2,z228,z4,z5,z32,z6])],[(0,[z8,z2,z3,z485,z4,z5,z6]),(0,[z486,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z89,z4,z5,z6]),(0,[z8,z2,z3,z4,z487,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z488]),(0,[z8,z2,z3,z4,z5,z49,z6]),(0,[z118,z8,z413,z3,z4,z5,z6])],[(0,[z8,z3,z4,z5,z49,z6,z12]),(0,[z113,z8,z2,z4,z130,z5,z6]),(0,[z2,z3,z4,z5,z6,z489,z240])],[(0,[z490,z8,z2,z3,z4,z5,z6]),(0,[z8,z491,z2,z3,z4,z5,z6]),(0,[z8,z2,z156,z4,z5,z32,z6]),(0,[z8,z2,z3,z5,z32,z6,z492]),(0,[z8,z2,z493,z3,z4,z5,z6])],[(0,[z494,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z495,z5,z6])],[(0,[z0,z101,z2,z3,z4,z5,z6]),(0,[z496,z8,z2,z3,z4,z5,z6]),(0,[z122,z8,z2,z3,z4,z93,z5]),(0,[z8,z2,z3,z4,z497,z5,z6]),(0,[z8,z2,z498,z3,z4,z5,z6])],[(0,[z8,z2,z3,z499,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z500,z6]),(0,[z131,z8,z102,z3,z4,z5,z6]),(0,[z501,z8,z2,z3,z4,z5,z6]),(0,[z8,z431,z3,z4,z5,z32,z6]),(0,[z38,z8,z2,z3,z130,z5,z6])],[(0,[z8,z96,z2,z3,z4,z5,z6]),(0,[z502,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z503,z6]),(1,[z8,z2,z3,z36,z5,z6]),(0,[z8,z2,z3,z4,z5,z504,z6]),(0,[z8,z2,z336,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z505,z5,z6]),(0,[z8,z506,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z507]),(0,[z8,z2,z3,z4,z5,z508,z6])],[(1,[z8,z24,z2,z3,z4,z6]),(0,[z509,z8,z2,z3,z4,z5,z6]),(0,[z8,z510,z2,z3,z4,z5,z6])],[(0,[z260,z8,z2,z3,z4,z5,z6]),(1,[z8,z3,z4,z5,z6,z429]),(0,[z8,z2,z3,z4,z5,z6,z511]),(0,[z382,z8,z2,z3,z4,z5,z6])],[(0,[z43,z2,z3,z4,z29,z5,z6]),(0,[z8,z2,z3,z512,z4,z5,z6]),(0,[z8,z2,z3,z513,z4,z5,z6])],[(0,[z8,z2,z3,z514,z5,z141,z6])],[(0,[z8,z2,z9,z4,z5,z141,z6]),(0,[z515,z8,z2,z3,z4,z5,z6]),(0,[z516,z8,z2,z3,z4,z5,z6]),(0,[z154,z8,z2,z3,z155,z5,z6]),(0,[z8,z517,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z170,z6,z87]),(0,[z8,z2,z3,z4,z518,z5,z6]),(0,[z8,z2,z3,z4,z5,z519,z6]),(0,[z8,z2,z3,z520,z4,z5,z6]),(0,[z521,z8,z2,z3,z4,z5,z6])],[(0,[z43,z8,z2,z3,z4,z5,z6]),(0,[z8,z522,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z523]),(0,[z143,z8,z2,z205,z4,z5,z6]),(0,[z8,z2,z3,z524,z4,z5,z6]),(0,[z8,z2,z3,z4,z66,z5,z6]),(1,[z8,z3,z4,z5,z6,z444])]],
   [[(0,[z43,z8,z2,z9,z4,z5,z6]),(0,[z143,z8,z77,z3,z4,z5,z6]),(0,[z143,z8,z3,z4,z183,z5,z6]),(0,[z8,z2,z3,z525,z4,z5,z6]),(0,[z526,z8,z2,z3,z4,z5,z6]),(0,[z189,z8,z2,z65,z4,z5,z6]),(0,[z8,z2,z228,z3,z4,z93,z5]),(0,[z8,z2,z3,z4,z5,z6,z527]),(0,[z8,z528,z2,z3,z4,z5,z6])],[(0,[z8,z371,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z86,z5,z56,z6]),(0,[z8,z2,z4,z130,z497,z5,z6])],[(1,[z279,z8,z2,z3,z5,z6]),(1,[z464,z2,z3,z4,z5,z6])],[(0,[z8,z529,z2,z102,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z530]),(0,[z2,z3,z155,z4,z5,z170,z6]),(0,[z8,z77,z2,z156,z4,z5,z6]),(0,[z8,z2,z3,z4,z531,z5,z6]),(0,[z532,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z119,z5,z73,z6])],[(0,[z8,z2,z3,z4,z5,z6,z533]),(0,[z143,z8,z2,z156,z4,z5,z6]),(0,[z8,z205,z3,z97,z4,z5,z6]),(0,[z534,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z507,z12])],[(0,[z535,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z155,z4,z25,z5,z6]),(1,[z8,z109,z3,z4,z5,z6]),(0,[z8,z2,z3,z536,z4,z5,z6]),(0,[z8,z77,z205,z3,z4,z5,z6]),(0,[z8,z2,z65,z3,z4,z5,z6])],[(0,[z8,z2,z537,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z6,z507]),(0,[z8,z538,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z492])],[(0,[z8,z2,z3,z4,z5,z539,z6]),(0,[z540,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z130,z5,z6]),(0,[z118,z8,z541,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z489])]],
   [[(0,[z8,z2,z3,z4,z542,z5,z6]),(0,[z8,z2,z543,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z544,z5,z6]),(0,[z118,z82,z8,z2,z3,z4,z5])],[(0,[z230,z2,z3,z4,z5,z170,z6])],[(0,[z101,z8,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z545,z6]),(0,[z194,z8,z2,z228,z3,z4,z5])],[(0,[z7,z8,z2,z3,z4,z5,z6]),(0,[z230,z2,z3,z4,z25,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z546])],[(0,[z547,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z548,z5,z6]),(0,[z549,z8,z2,z3,z4,z5,z6]),(0,[z550,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z119,z4,z5,z6]),(0,[z551,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z552,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z553,z6]),(0,[z554,z8,z2,z3,z4,z5,z6]),(0,[z8,z90,z2,z3,z4,z183,z6]),(0,[z8,z2,z3,z4,z555,z5,z6]),(0,[z194,z38,z8,z2,z3,z4,z6]),(0,[z194,z8,z2,z3,z4,z6,z94])],[(0,[z8,z2,z3,z4,z5,z556,z6]),(0,[z8,z2,z3,z4,z557,z5,z6]),(0,[z8,z2,z558,z3,z4,z5,z6]),(0,[z8,z2,z135,z3,z130,z5,z6]),(0,[z8,z2,z3,z4,z559,z5,z6])],[(0,[z8,z2,z3,z4,z560,z5,z6]),(0,[z8,z2,z561,z3,z4,z5,z6]),(0,[z478,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z562])]],
   [[(0,[z563,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z564,z4,z5,z6]),(0,[z8,z3,z97,z4,z5,z49,z6]),(0,[z8,z2,z3,z4,z5,z565,z6]),(0,[z8,z566,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z489])],[(0,[z0,z8,z2,z65,z3,z4,z6]),(0,[z567,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z4,z497,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z568]),(0,[z122,z143,z8,z2,z4,z5,z6]),(0,[z8,z569,z2,z3,z4,z5,z6]),(0,[z570,z8,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z32,z6,z186])],[(0,[z8,z571,z2,z3,z4,z5,z6]),(0,[z572,z8,z2,z3,z4,z5,z6]),(0,[z81,z8,z2,z3,z4,z5,z232]),(0,[z8,z2,z573,z3,z4,z5,z6]),(0,[z38,z8,z2,z3,z4,z247,z6])],[(0,[z8,z2,z3,z574,z4,z5,z6]),(1,[z8,z77,z205,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z575,z6]),(0,[z576,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z362,z5,z141,z6]),(0,[z118,z8,z2,z3,z4,z5,z6]),(0,[z194,z8,z2,z3,z4,z93,z6]),(0,[z8,z2,z3,z4,z5,z6,z577])],[(0,[z8,z2,z3,z4,z5,z578,z6]),(0,[z8,z2,z3,z4,z579,z5,z6]),(0,[z8,z90,z3,z4,z5,z6,z12]),(0,[z8,z2,z3,z4,z5,z6,z186])],[(0,[z8,z3,z4,z5,z71,z6,z12]),(0,[z8,z3,z4,z19,z178,z5,z6]),(0,[z8,z2,z3,z514,z4,z5,z6]),(0,[z8,z2,z3,z4,z580,z5,z6])],[(0,[z34,z101,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z581]),(1,[z35,z2,z3,z4,z29,z6]),(0,[z81,z8,z2,z3,z4,z5,z170]),(0,[z8,z2,z3,z4,z5,z6,z582]),(0,[z8,z2,z3,z4,z5,z6,z583]),(1,[z8,z2,z3,z341,z4,z6]),(0,[z194,z8,z2,z3,z4,z5,z247])]],
   [[(0,[z8,z2,z3,z4,z5,z68,z6]),(0,[z8,z2,z3,z4,z5,z6,z584]),(0,[z585,z8,z2,z3,z4,z5,z6])],[(0,[z586,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z65,z4,z5,z141,z6]),(1,[z8,z336,z3,z4,z5,z6])],[(0,[z587,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z6])],[(0,[z588,z8,z2,z3,z4,z5,z6]),(0,[z122,z8,z77,z2,z4,z5,z6])],[(0,[z101,z8,z3,z4,z183,z5,z6]),(0,[z8,z2,z3,z589,z4,z5,z6]),(0,[z230,z81,z2,z3,z4,z5,z6]),(0,[z143,z8,z2,z4,z5,z32,z6]),(0,[z2,z3,z4,z5,z6,z236,z12]),(0,[z8,z2,z590,z3,z4,z5,z6]),(0,[z591,z8,z2,z3,z4,z5,z6])],[(1,[z131,z1,z3,z4,z5,z6]),(0,[z230,z8,z2,z3,z4,z5,z6]),(0,[z118,z8,z185,z2,z3,z5,z6]),(0,[z8,z2,z592,z3,z4,z5,z6])],[(0,[z131,z8,z64,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z195,z5,z6]),(1,[z8,z185,z3,z97,z5,z6]),(0,[z593,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z594,z6]),(0,[z384,z8,z2,z3,z4,z5,z6]),(0,[z8,z595,z2,z3,z4,z5,z6]),(0,[z81,z122,z8,z2,z3,z4,z5]),(0,[z122,z194,z8,z2,z3,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z5,z68,z6]),(0,[z143,z8,z3,z97,z4,z5,z6]),(0,[z8,z2,z3,z4,z596,z5,z6]),(0,[z597,z8,z2,z3,z4,z5,z6]),(0,[z344,z8,z2,z3,z4,z5,z6])],[(0,[z8,z205,z3,z89,z4,z5,z6]),(0,[z48,z8,z205,z3,z4,z5,z6]),(0,[z76,z8,z2,z3,z119,z5,z6]),(0,[z8,z2,z3,z4,z5,z598,z6])],[(0,[z101,z8,z205,z3,z4,z5,z6]),(0,[z599,z8,z2,z3,z4,z5,z6]),(0,[z600,z8,z2,z3,z4,z5,z6])],[(0,[z8,z601,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z602,z6]),(0,[z8,z2,z603,z3,z4,z5,z6]),(0,[z8,z2,z604,z3,z4,z5,z6]),(1,[z335,z8,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z605]),(0,[z189,z8,z2,z156,z4,z5,z6]),(0,[z8,z2,z3,z4,z606,z5,z6])],[(0,[z0,z8,z2,z121,z4,z5,z6]),(0,[z0,z8,z2,z3,z4,z68,z6]),(0,[z8,z2,z3,z4,z607,z5,z6]),(0,[z8,z2,z3,z4,z5,z608,z6]),(0,[z8,z2,z541,z3,z4,z5,z6])],[(0,[z609,z8,z2,z3,z4,z5,z6]),(0,[z189,z8,z2,z9,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z610,z6]),(0,[z8,z3,z4,z5,z6,z444,z240])],[(1,[z8,z2,z323,z3,z4,z6]),(0,[z0,z8,z2,z3,z4,z29,z6]),(0,[z8,z2,z3,z4,z5,z6,z611]),(0,[z2,z3,z4,z5,z170,z6,z232]),(0,[z48,z8,z3,z4,z5,z71,z6]),(0,[z8,z2,z3,z4,z5,z6,z612]),(0,[z34,z8,z2,z3,z4,z247,z6]),(0,[z8,z2,z3,z4,z5,z6,z613]),(0,[z8,z2,z3,z614,z4,z5,z6]),(0,[z8,z2,z3,z31,z4,z5,z6])]],
   [[(0,[z615,z8,z2,z3,z4,z5,z6]),(0,[z83,z8,z2,z4,z98,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z54])],[(0,[z616,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z617,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z618,z5,z6]),(0,[z8,z2,z3,z4,z5,z619,z6]),(0,[z8,z2,z3,z4,z5,z620,z6]),(0,[z478,z8,z3,z4,z5,z141,z6]),(0,[z8,z2,z3,z621,z4,z5,z6]),(0,[z8,z2,z3,z4,z622,z5,z6]),(0,[z8,z2,z3,z4,z5,z623,z6])],[(0,[z8,z2,z3,z4,z624,z5,z6]),(1,[z221,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z625]),(0,[z8,z2,z3,z4,z626,z5,z6]),(0,[z194,z8,z2,z3,z4,z5,z6])],[(1,[z8,z529,z2,z3,z4,z6]),(0,[z131,z34,z8,z3,z4,z5,z6]),(0,[z76,z154,z8,z2,z3,z5,z6]),(0,[z81,z2,z3,z155,z4,z5,z6]),(0,[z35,z8,z90,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z627,z6]),(0,[z8,z64,z3,z4,z98,z5,z6]),(0,[z70,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z628,z4,z5,z6]),(0,[z629,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z630,z4,z5,z6]),(0,[z8,z2,z3,z4,z140,z5,z6]),(0,[z8,z2,z3,z4,z631,z5,z6]),(0,[z632,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z633,z6]),(0,[z8,z2,z3,z4,z634,z5,z6])],[(0,[z230,z8,z2,z3,z155,z5,z6]),(0,[z8,z90,z2,z3,z4,z71,z6]),(0,[z8,z2,z3,z4,z5,z635,z6]),(0,[z304,z8,z2,z3,z4,z5,z141])],[(0,[z81,z8,z2,z3,z119,z4,z5]),(0,[z636,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z637,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z153,z25,z5]),(0,[z8,z3,z4,z5,z170,z6,z429]),(0,[z8,z2,z3,z4,z5,z638,z6])],[(0,[z639,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z640]),(1,[z8,z413,z3,z4,z5,z6]),(0,[z8,z2,z641,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z642,z6]),(0,[z8,z2,z3,z4,z5,z6,z643]),(0,[z8,z2,z3,z4,z644,z5,z6]),(1,[z8,z64,z3,z4,z5,z49])],[(0,[z8,z645,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z646,z6]),(0,[z344,z8,z2,z4,z5,z6,z240])],[(1,[z647,z8,z2,z3,z5,z6]),(0,[z647,z8,z2,z3,z5,z6,z12]),(0,[z8,z2,z3,z5,z73,z6,z240])],[(0,[z8,z2,z648,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z649,z5,z6])],[(1,[z8,z371,z2,z3,z4,z6]),(0,[z8,z650,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z651,z6]),(0,[z0,z38,z8,z2,z3,z4,z6]),(0,[z8,z77,z2,z89,z4,z5,z6]),(0,[z8,z3,z4,z183,z5,z71,z6])],[(0,[z652,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z653,z4,z5,z6]),(0,[z143,z8,z2,z89,z4,z5,z6]),(0,[z654,z8,z2,z3,z4,z5,z6]),(0,[z239,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z5,z6,z492]),(0,[z194,z8,z2,z3,z86,z4,z6])]],
   [[(0,[z8,z2,z3,z4,z655,z5,z6]),(0,[z239,z2,z3,z4,z5,z141,z6])],[(0,[z8,z2,z3,z4,z25,z5,z6]),(0,[z8,z656,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z657,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z163,z240]),(0,[z8,z2,z3,z4,z5,z658,z6])],[(0,[z8,z2,z3,z659,z4,z5,z6]),(0,[z8,z2,z3,z4,z324,z170,z6]),(0,[z8,z2,z3,z4,z5,z660,z6]),(0,[z8,z90,z2,z3,z4,z5,z6]),(0,[z8,z2,z661,z3,z4,z5,z6])],[(0,[z122,z82,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z662,z4,z5,z6]),(0,[z8,z2,z3,z36,z89,z5,z6]),(0,[z663,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z664,z5,z6]),(0,[z8,z420,z2,z3,z4,z5,z6])],[(0,[z101,z8,z3,z97,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z665,z6]),(0,[z8,z2,z3,z4,z5,z666,z6]),(0,[z34,z8,z2,z3,z4,z183,z6]),(0,[z8,z2,z3,z667,z4,z5,z6]),(0,[z668,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z228,z3,z4,z5,z197]),(0,[z8,z669,z2,z3,z4,z5,z6]),(0,[z118,z8,z2,z3,z5,z6,z240])],[(0,[z143,z8,z3,z89,z4,z5,z6]),(0,[z8,z2,z3,z119,z4,z5,z240])],[(0,[z8,z2,z3,z4,z670,z5,z6]),(0,[z8,z185,z3,z97,z4,z5,z6]),(0,[z671,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z102,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z672,z5,z6])]],
   [[(1,[z194,z8,z2,z3,z4,z94])],[(0,[z43,z8,z2,z156,z4,z5,z6]),(0,[z673,z8,z2,z3,z4,z5,z6]),(0,[z38,z35,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z674]),(1,[z8,z420,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z675,z6]),(0,[z8,z96,z3,z9,z4,z5,z6]),(0,[z0,z35,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z676,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z374,z12]),(1,[z8,z2,z3,z31,z5,z6])],[(0,[z8,z2,z3,z4,z5,z677,z6]),(1,[z154,z2,z3,z155,z5,z6]),(0,[z0,z34,z8,z2,z3,z4,z6]),(0,[z82,z8,z2,z228,z3,z4,z5]),(0,[z8,z678,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z679,z4,z5,z6]),(0,[z680,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z98,z5,z6]),(1,[z70,z2,z3,z4,z5,z6])],[(0,[z35,z8,z2,z3,z4,z68,z6]),(0,[z8,z2,z3,z4,z5,z681,z6]),(0,[z8,z2,z3,z4,z5,z468,z6]),(1,[z8,z2,z3,z514,z5,z6])],[(0,[z682,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z683,z6]),(0,[z684,z8,z2,z3,z4,z5,z6])],[(0,[z685,z8,z2,z3,z4,z5,z6]),(0,[z76,z43,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z124,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z29,z6]),(1,[z8,z541,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z247,z6])]],
   [[(0,[z686,z8,z2,z3,z4,z5,z6]),(0,[z81,z101,z2,z3,z4,z5,z6]),(0,[z8,z2,z687,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z688,z5,z6]),(0,[z689,z8,z2,z3,z4,z5,z6]),(0,[z8,z64,z2,z3,z4,z5,z49])],[(0,[z8,z2,z3,z4,z324,z5,z6]),(1,[z48,z8,z3,z98,z5,z6]),(0,[z8,z3,z4,z98,z5,z6,z12]),(0,[z8,z2,z4,z195,z98,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z690])],[(0,[z8,z529,z2,z3,z4,z5,z6]),(0,[z131,z8,z3,z4,z5,z6,z12]),(0,[z647,z8,z2,z3,z4,z5,z6])],[(0,[z101,z2,z102,z3,z4,z5,z6]),(0,[z8,z109,z3,z4,z5,z68,z6]),(0,[z8,z2,z3,z4,z691,z5,z6]),(0,[z692,z8,z2,z3,z4,z5,z6]),(0,[z693,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z694,z3,z4,z5,z6]),(0,[z8,z2,z3,z695,z4,z5,z6]),(0,[z696,z8,z2,z3,z4,z5,z6])],[(0,[z8,z697,z2,z3,z4,z5,z6]),(0,[z698,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z141,z6])],[(0,[z8,z2,z3,z4,z5,z699,z6]),(0,[z8,z2,z3,z121,z4,z5,z6]),(0,[z8,z2,z3,z4,z700,z5,z6]),(0,[z8,z2,z3,z4,z701,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z702]),(0,[z7,z8,z2,z156,z4,z5,z6]),(0,[z8,z703,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z468,z6]),(1,[z8,z3,z4,z140,z5,z6])],[(0,[z7,z2,z28,z3,z4,z5,z6]),(0,[z82,z2,z3,z4,z5,z170,z6]),(0,[z8,z2,z704,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z705]),(0,[z8,z2,z706,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z76,z8,z2,z618,z5,z6]),(0,[z133,z8,z2,z4,z5,z6]),(0,[z143,z8,z303,z4,z5,z6]),(0,[z8,z2,z707,z3,z4,z6]),(0,[z8,z185,z3,z5,z6,z148]),(0,[z8,z4,z5,z6,z374,z186]),(0,[z76,z8,z2,z622,z5,z6])],[(0,[z221,z2,z3,z4,z5,z6]),(0,[z8,z2,z708,z121,z4,z5]),(1,[z8,z3,z4,z709,z6]),(0,[z8,z2,z4,z5,z6,z710]),(0,[z8,z711,z3,z4,z5,z6]),(0,[z8,z3,z712,z4,z5,z6])],[(0,[z8,z529,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z713,z6]),(0,[z8,z2,z3,z4,z6,z87]),(0,[z8,z714,z3,z4,z5,z6]),(0,[z122,z8,z2,z460,z4,z5]),(0,[z118,z8,z2,z3,z5,z715])],[(0,[z716,z8,z2,z3,z5,z6]),(0,[z8,z3,z4,z5,z6,z717]),(0,[z8,z718,z2,z3,z4,z6])],[(0,[z8,z2,z719,z4,z5,z6]),(0,[z8,z2,z3,z720,z5,z6]),(0,[z76,z8,z2,z3,z341,z6]),(0,[z194,z8,z2,z3,z4,z721])],[(0,[z101,z385,z3,z4,z5,z6]),(0,[z8,z2,z722,z4,z5,z6]),(0,[z8,z2,z3,z4,z153,z5])],[(0,[z8,z64,z3,z4,z5,z500]),(0,[z8,z2,z323,z121,z4,z6]),(0,[z8,z2,z4,z723,z5,z6]),(0,[z8,z2,z724,z4,z5,z6]),(0,[z8,z2,z3,z130,z725,z6])],[(0,[z101,z726,z3,z4,z5,z6]),(0,[z279,z189,z8,z2,z5,z6]),(0,[z230,z53,z2,z25,z5,z6]),(1,[z34,z70,z3,z4,z6]),(0,[z8,z2,z135,z3,z341,z6]),(0,[z478,z8,z156,z4,z5,z6])]],
   [[(0,[z279,z188,z8,z2,z3,z5]),(0,[z8,z2,z3,z4,z5,z727]),(0,[z81,z2,z3,z4,z5,z728]),(0,[z8,z413,z3,z4,z5,z6]),(0,[z15,z647,z8,z3,z5,z12])],[(0,[z8,z2,z4,z729,z5,z6]),(0,[z730,z8,z121,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z728]),(0,[z647,z8,z90,z3,z5,z6]),(0,[z8,z64,z3,z4,z5,z49])],[(0,[z53,z8,z2,z4,z153,z5]),(0,[z0,z8,z109,z3,z4,z6]),(0,[z194,z8,z2,z3,z4,z84])],[(0,[z8,z3,z4,z731,z5,z6]),(0,[z647,z8,z2,z3,z5,z6]),(0,[z34,z70,z3,z4,z5,z6]),(0,[z732,z8,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z733,z6]),(0,[z8,z3,z4,z5,z6,z734]),(0,[z8,z735,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z736]),(0,[z8,z2,z4,z66,z737,z6]),(0,[z2,z3,z341,z4,z6,z489])],[(0,[z8,z2,z3,z4,z738,z6]),(0,[z8,z2,z3,z4,z5,z739]),(0,[z8,z2,z3,z5,z6,z740]),(0,[z239,z2,z3,z514,z5,z6])],[(0,[z741,z8,z2,z3,z4,z5]),(0,[z8,z3,z4,z5,z6,z186]),(0,[z8,z2,z3,z742,z5,z6]),(0,[z8,z3,z743,z98,z5,z6]),(0,[z8,z2,z3,z5,z6,z492])],[(0,[z8,z744,z3,z4,z5,z6])]],
   [[(0,[z43,z2,z745,z4,z5,z6]),(0,[z81,z2,z3,z319,z4,z5]),(0,[z8,z2,z4,z746,z5,z6])],[(0,[z279,z8,z371,z2,z3,z6]),(0,[z8,z2,z3,z4,z747,z6]),(0,[z8,z2,z4,z195,z5,z6]),(0,[z8,z3,z748,z4,z5,z6]),(0,[z304,z8,z2,z3,z362,z5])],[(0,[z8,z2,z3,z4,z749,z6]),(1,[z2,z3,z750,z5,z6]),(0,[z230,z2,z3,z153,z25,z5]),(0,[z751,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z752])],[(0,[z8,z753,z3,z4,z5,z6])],[(0,[z478,z8,z3,z362,z5,z6]),(0,[z194,z8,z2,z3,z4,z330]),(0,[z8,z2,z3,z4,z5,z715])],[(0,[z8,z2,z3,z4,z5,z754]),(0,[z8,z755,z3,z4,z5,z6]),(0,[z2,z3,z756,z4,z5,z6]),(0,[z8,z2,z757,z4,z5,z6])],[(0,[z8,z17,z323,z3,z4,z6]),(0,[z8,z2,z3,z86,z435,z6]),(0,[z8,z2,z3,z4,z5,z758]),(0,[z759,z8,z2,z3,z4,z6]),(0,[z239,z3,z4,z140,z5,z6]),(0,[z8,z3,z4,z5,z6,z760]),(0,[z8,z3,z4,z761,z5,z6]),(0,[z464,z2,z3,z341,z4,z6]),(0,[z194,z8,z420,z3,z4,z94])],[(0,[z279,z8,z2,z5,z141,z6]),(0,[z8,z2,z4,z762,z5,z6]),(0,[z8,z3,z4,z763,z5,z6]),(0,[z8,z764,z541,z4,z5,z6]),(0,[z194,z8,z2,z3,z4,z94])]],
   [[(0,[z8,z2,z3,z4,z5,z765]),(0,[z0,z2,z3,z246,z4,z6]),(0,[z122,z8,z2,z256,z4,z5]),(0,[z8,z420,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z766,z12]),(0,[z189,z8,z2,z4,z607,z6])],[(0,[z131,z3,z4,z5,z545,z6]),(0,[z8,z2,z3,z4,z5,z767]),(0,[z43,z2,z121,z4,z5,z6]),(0,[z230,z24,z2,z3,z25,z6]),(0,[z8,z768,z3,z4,z5,z6]),(0,[z8,z769,z3,z4,z5,z6]),(0,[z143,z8,z483,z4,z5,z6]),(0,[z8,z2,z3,z5,z770,z6]),(1,[z8,z3,z4,z5,z766]),(0,[z382,z8,z2,z4,z6,z374]),(0,[z76,z304,z8,z2,z4,z5]),(0,[z76,z464,z2,z3,z5,z6])],[(0,[z8,z2,z4,z5,z6,z771]),(0,[z143,z8,z89,z4,z5,z6]),(0,[z772,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z773,z5,z6]),(0,[z382,z221,z2,z3,z4,z6]),(0,[z8,z2,z3,z774,z5,z6])],[(0,[z70,z2,z3,z4,z5,z6]),(0,[z53,z154,z8,z2,z5,z6])],[(0,[z8,z2,z3,z4,z5,z775]),(0,[z239,z2,z3,z4,z5,z6]),(0,[z53,z8,z368,z4,z5,z6]),(0,[z8,z776,z121,z4,z5,z6]),(0,[z777,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z514,z5,z6]),(0,[z8,z778,z3,z4,z5,z6]),(0,[z8,z779,z2,z3,z4,z6])],[(0,[z8,z780,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z6,z781]),(0,[z8,z2,z3,z4,z6,z782]),(0,[z0,z385,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z783]),(0,[z784,z8,z3,z4,z5,z6])],[(0,[z8,z541,z3,z4,z5,z6]),(0,[z8,z2,z785,z4,z5,z6]),(0,[z8,z2,z3,z4,z786,z6]),(0,[z8,z3,z4,z787,z5,z6])],[(0,[z8,z2,z3,z788,z5,z6]),(0,[z8,z2,z3,z5,z6,z789]),(0,[z8,z2,z3,z4,z790,z6]),(0,[z8,z431,z3,z5,z6,z492]),(0,[z464,z2,z3,z119,z4,z5])]],
   [[(0,[z188,z8,z2,z3,z4,z5]),(0,[z230,z52,z3,z25,z5,z6]),(0,[z8,z2,z3,z4,z791,z6]),(0,[z48,z8,z3,z98,z5,z6]),(0,[z8,z2,z4,z792,z5,z6]),(0,[z76,z8,z2,z5,z6,z492]),(0,[z8,z3,z4,z5,z6,z793])],[(0,[z8,z2,z3,z4,z5,z794]),(0,[z8,z795,z3,z4,z5,z6]),(0,[z796,z8,z2,z4,z5,z6]),(0,[z8,z2,z4,z129,z141,z6]),(0,[z8,z797,z3,z4,z5,z6])],[(0,[z8,z3,z798,z4,z5,z6]),(0,[z8,z799,z3,z4,z5,z6]),(0,[z8,z2,z323,z4,z141,z6]),(0,[z81,z2,z3,z4,z5,z568]),(0,[z83,z48,z8,z98,z5,z6])],[(0,[z8,z205,z472,z4,z5,z6]),(0,[z1,z3,z4,z5,z149,z6]),(0,[z8,z2,z3,z4,z800,z6]),(0,[z801,z8,z2,z121,z4,z5]),(0,[z48,z70,z3,z4,z5,z6]),(0,[z8,z3,z97,z743,z5,z6]),(0,[z8,z2,z3,z5,z633,z240])],[(0,[z76,z8,z2,z700,z5,z6]),(0,[z83,z8,z2,z4,z5,z6]),(0,[z8,z764,z2,z4,z5,z6]),(0,[z118,z335,z8,z3,z5,z6]),(0,[z464,z335,z3,z4,z5,z6])],[(1,[z726,z3,z4,z5,z6]),(0,[z101,z3,z4,z402,z5,z6]),(0,[z2,z3,z4,z5,z6,z236]),(0,[z2,z3,z4,z5,z468,z6]),(0,[z8,z3,z4,z140,z5,z6]),(0,[z76,z138,z8,z3,z5,z6])],[(0,[z260,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z802,z6]),(0,[z8,z371,z17,z3,z4,z6]),(0,[z803,z8,z2,z3,z5,z6]),(0,[z143,z88,z8,z89,z5,z6])],[(0,[z8,z185,z541,z3,z5,z6])]],
   [[(0,[z48,z8,z195,z98,z5,z6]),(0,[z647,z8,z3,z5,z71,z6])],[(0,[z0,z571,z2,z3,z4,z6]),(0,[z8,z371,z96,z3,z4,z6]),(0,[z8,z804,z3,z4,z5,z6]),(0,[z35,z2,z3,z4,z6,z286]),(0,[z48,z8,z3,z700,z5,z6]),(0,[z138,z8,z3,z4,z5,z6]),(0,[z138,z8,z135,z3,z5,z6])],[(0,[z8,z2,z3,z23,z5,z6]),(0,[z188,z8,z2,z3,z23,z5]),(0,[z230,z384,z2,z3,z25,z5]),(0,[z2,z3,z4,z750,z5,z6]),(0,[z384,z8,z24,z2,z3,z4]),(0,[z8,z431,z3,z31,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z805,z6]),(0,[z8,z2,z3,z806,z5,z6]),(0,[z8,z2,z3,z124,z4,z153]),(0,[z8,z2,z3,z807,z4,z6]),(0,[z8,z808,z3,z4,z5,z6]),(0,[z122,z8,z2,z4,z5,z197]),(1,[z8,z2,z3,z725,z6])],[(0,[z8,z2,z3,z809,z4,z5]),(0,[z8,z810,z3,z4,z5,z6]),(0,[z8,z90,z269,z3,z4,z6]),(0,[z8,z2,z3,z811,z4,z6]),(0,[z8,z205,z4,z495,z5,z6]),(0,[z812,z2,z3,z4,z5,z6])],[(0,[z8,z24,z52,z3,z4,z6]),(0,[z8,z2,z3,z813,z5,z6])],[(0,[z2,z28,z4,z5,z503,z6]),(0,[z814,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z6,z54,z507]),(0,[z38,z8,z2,z3,z6,z74])],[(0,[z8,z3,z4,z67,z5,z6]),(0,[z815,z8,z2,z3,z4,z5]),(0,[z8,z3,z4,z5,z6,z816]),(0,[z8,z52,z4,z373,z5,z6]),(0,[z817,z8,z3,z4,z5,z6]),(0,[z76,z8,z2,z51,z5,z6]),(0,[z8,z818,z3,z4,z5,z6])]],
   [[(0,[z101,z3,z4,z5,z6,z429]),(0,[z53,z8,z2,z4,z5,z6]),(0,[z35,z8,z109,z3,z4,z6]),(0,[z382,z143,z8,z3,z4,z6]),(0,[z8,z2,z3,z5,z6,z54]),(0,[z8,z2,z3,z5,z6,z819])],[(0,[z8,z2,z3,z4,z6,z820]),(0,[z8,z2,z3,z4,z5,z821]),(0,[z194,z8,z2,z3,z4,z393])],[(0,[z8,z2,z4,z720,z5,z6])],[(1,[z260,z101,z3,z4,z6]),(0,[z81,z275,z2,z3,z4,z5]),(0,[z48,z8,z3,z5,z45,z6]),(0,[z76,z335,z8,z3,z5,z6]),(0,[z304,z8,z2,z3,z4,z5])],[(0,[z8,z2,z3,z4,z822,z6]),(0,[z8,z2,z65,z121,z4,z6]),(0,[z0,z109,z3,z4,z68,z6]),(0,[z35,z522,z2,z3,z4,z6]),(0,[z34,z8,z3,z4,z709,z6]),(0,[z8,z823,z3,z4,z5,z6])],[(0,[z279,z8,z17,z3,z5,z6]),(0,[z8,z2,z3,z4,z824,z6]),(0,[z8,z77,z4,z531,z5,z6]),(0,[z825,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z709,z6]),(0,[z8,z3,z4,z5,z6,z766]),(0,[z382,z8,z336,z3,z4,z6]),(0,[z239,z189,z2,z3,z4,z6])],[(0,[z143,z8,z552,z4,z5,z6]),(0,[z43,z2,z323,z9,z4,z6]),(0,[z143,z8,z396,z4,z5,z6]),(0,[z15,z8,z3,z5,z54,z12])],[(0,[z730,z8,z3,z4,z5,z6]),(0,[z826,z8,z2,z3,z5,z6]),(0,[z335,z8,z3,z341,z4,z6])]],
   [[(0,[z827,z8,z2,z3,z5,z6]),(0,[z2,z28,z745,z4,z5,z6]),(0,[z230,z2,z3,z124,z25,z6]),(0,[z828,z8,z2,z3,z4,z6]),(0,[z76,z8,z431,z4,z5,z6])],[(0,[z8,z96,z3,z4,z5,z6]),(0,[z8,z2,z3,z829,z4,z6]),(0,[z1,z2,z3,z4,z324,z6]),(0,[z8,z2,z228,z125,z4,z5]),(0,[z8,z2,z3,z830,z5,z6]),(0,[z8,z2,z4,z831,z5,z6]),(0,[z2,z3,z5,z6,z236,z54]),(0,[z8,z2,z4,z737,z5,z6]),(0,[z2,z3,z4,z5,z6,z832]),(0,[z118,z8,z2,z3,z267,z240])],[(0,[z8,z2,z3,z833,z5,z6]),(0,[z8,z2,z3,z834,z5,z6]),(0,[z835,z8,z2,z3,z4,z6]),(0,[z8,z2,z4,z5,z6,z836]),(0,[z837,z2,z3,z4,z5,z6]),(0,[z118,z8,z3,z5,z444,z240])],[(0,[z15,z133,z8,z4,z5,z12])],[(0,[z8,z2,z3,z4,z5,z838]),(0,[z8,z2,z839,z4,z5,z6]),(0,[z384,z53,z8,z2,z4,z5]),(0,[z8,z2,z3,z4,z324,z6]),(0,[z3,z4,z5,z6,z444,z489])],[(0,[z118,z8,z541,z3,z5,z240]),(0,[z335,z3,z4,z5,z6,z489])],[(0,[z8,z2,z840,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z721])],[(0,[z8,z2,z3,z841,z5,z6]),(0,[z8,z64,z3,z4,z5,z766]),(0,[z8,z842,z3,z4,z5,z6]),(0,[z8,z2,z4,z737,z141,z6])]],
   [[(0,[z8,z2,z3,z843,z5,z6]),(0,[z143,z88,z8,z4,z5,z6]),(0,[z844,z8,z2,z3,z5,z6])],[(0,[z2,z28,z121,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z845]),(0,[z2,z3,z4,z5,z6,z846]),(0,[z239,z2,z65,z4,z141,z6])],[(0,[z382,z101,z8,z3,z4,z6]),(0,[z279,z7,z8,z2,z5,z6]),(0,[z8,z17,z3,z23,z5,z6]),(0,[z34,z70,z8,z3,z4,z6]),(0,[z113,z8,z4,z255,z5,z6])],[(0,[z8,z2,z3,z4,z847,z6])],[(0,[z8,z2,z3,z4,z848,z6]),(0,[z8,z849,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z850,z6]),(0,[z851,z2,z3,z4,z5,z6]),(0,[z83,z48,z8,z4,z5,z6]),(0,[z221,z2,z4,z5,z6,z374])],[(0,[z43,z371,z2,z9,z4,z6]),(0,[z8,z2,z3,z852,z5,z6]),(0,[z8,z2,z3,z853,z5,z6])],[(0,[z8,z2,z3,z4,z854,z6]),(0,[z221,z205,z3,z4,z5,z6]),(0,[z76,z8,z2,z631,z5,z6])],[(0,[z8,z2,z3,z4,z5,z855]),(0,[z8,z2,z4,z373,z153,z5]),(0,[z8,z2,z5,z6,z54,z374]),(0,[z3,z4,z140,z5,z468,z6]),(0,[z856,z8,z3,z4,z5,z6])]],
   [[(0,[z8,z3,z857,z4,z5,z6]),(0,[z8,z2,z858,z4,z5,z6]),(0,[z8,z2,z3,z5,z6,z859]),(0,[z8,z3,z97,z5,z6,z455]),(0,[z860,z8,z2,z4,z5,z6])],[(0,[z8,z2,z3,z4,z861,z6]),(0,[z83,z8,z185,z2,z5,z6]),(0,[z8,z3,z4,z5,z709,z6]),(0,[z862,z8,z2,z4,z5,z6]),(0,[z8,z863,z3,z4,z5,z6])],[(0,[z230,z426,z2,z3,z5,z6]),(0,[z8,z776,z3,z4,z5,z6]),(0,[z8,z2,z3,z864,z5,z6]),(0,[z8,z2,z4,z6,z374,z507]),(0,[z189,z8,z2,z4,z737,z6]),(0,[z118,z8,z2,z3,z5,z240])],[(0,[z7,z2,z28,z4,z5,z6]),(0,[z8,z3,z4,z19,z5,z6])],[(0,[z38,z8,z2,z3,z130,z6])],[(0,[z189,z8,z2,z323,z4,z6]),(0,[z8,z2,z3,z4,z865,z6]),(0,[z8,z2,z3,z4,z5,z766]),(0,[z8,z2,z3,z4,z866,z6])],[(0,[z279,z8,z2,z3,z110,z5]),(1,[z2,z3,z4,z867,z6])],[(0,[z8,z24,z2,z3,z4,z153]),(0,[z8,z2,z3,z4,z5,z868])]],
   [[(0,[z726,z102,z3,z4,z5,z6]),(0,[z8,z2,z869,z4,z5,z6]),(0,[z8,z2,z65,z4,z141,z6])],[(0,[z131,z260,z8,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z870]),(0,[z8,z185,z3,z196,z5,z6]),(0,[z304,z8,z2,z3,z514,z5]),(0,[z38,z8,z2,z3,z725,z6])],[(0,[z8,z2,z3,z4,z871,z6]),(0,[z8,z2,z3,z750,z5,z6]),(0,[z8,z169,z3,z4,z6,z87]),(0,[z872,z8,z2,z4,z5,z6]),(0,[z8,z90,z336,z3,z4,z6]),(0,[z15,z8,z4,z5,z374,z12])],[(0,[z2,z3,z4,z29,z351,z6]),(0,[z0,z109,z2,z3,z4,z6]),(0,[z873,z2,z3,z4,z5,z6]),(0,[z874,z2,z3,z4,z5,z6]),(0,[z464,z2,z135,z3,z5,z6]),(0,[z8,z2,z875,z4,z5,z6])],[(0,[z8,z2,z3,z4,z876,z5]),(0,[z131,z3,z4,z5,z6,z236]),(0,[z8,z2,z3,z4,z877,z6]),(0,[z8,z90,z3,z4,z436,z6]),(0,[z304,z8,z3,z4,z140,z5]),(0,[z878,z2,z3,z4,z5,z6])],[(0,[z8,z879,z3,z4,z5,z6]),(0,[z8,z880,z3,z4,z5,z6]),(0,[z143,z8,z630,z4,z5,z6]),(0,[z76,z8,z2,z178,z5,z6]),(0,[z118,z335,z8,z3,z5,z240])],[(0,[z8,z2,z881,z4,z5,z6]),(0,[z15,z8,z3,z4,z507,z12]),(0,[z8,z2,z3,z882,z5,z6])],[(0,[z43,z96,z9,z4,z5,z6]),(0,[z34,z8,z440,z3,z4,z6]),(0,[z0,z2,z3,z4,z867,z6]),(0,[z8,z2,z3,z514,z5,z46])]],
   [[(0,[z8,z2,z3,z4,z883,z6]),(0,[z143,z8,z884,z4,z5,z6]),(0,[z239,z478,z3,z4,z5,z6])],[(0,[z101,z656,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z885]),(0,[z8,z96,z3,z110,z4,z5]),(0,[z8,z2,z4,z5,z6,z886]),(0,[z8,z2,z3,z4,z5,z887]),(0,[z76,z8,z2,z720,z5,z6]),(0,[z8,z3,z888,z4,z5,z6])],[(0,[z131,z647,z8,z3,z5,z6]),(0,[z70,z3,z4,z183,z5,z6])],[(0,[z109,z3,z4,z29,z5,z6]),(0,[z118,z8,z2,z3,z326,z5]),(0,[z8,z2,z3,z889,z5,z6]),(0,[z8,z2,z890,z4,z5,z6])],[(0,[z8,z3,z4,z5,z6,z891]),(0,[z892,z8,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z893,z6]),(0,[z8,z3,z4,z894,z5,z6]),(0,[z0,z2,z447,z3,z4,z6]),(0,[z189,z8,z2,z329,z4,z6]),(0,[z8,z2,z895,z4,z5,z6]),(0,[z896,z2,z3,z4,z5,z6])],[(0,[z897,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z898,z5,z6]),(0,[z189,z8,z2,z4,z348,z6]),(0,[z230,z2,z3,z25,z5,z6]),(0,[z899,z8,z2,z3,z4,z5]),(0,[z8,z2,z228,z4,z5,z449])],[(0,[z8,z3,z97,z505,z5,z6]),(0,[z900,z8,z2,z3,z5,z6]),(0,[z647,z221,z2,z3,z5,z6]),(0,[z239,z2,z156,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z901,z6]),(0,[z2,z3,z4,z5,z468,z46]),(0,[z8,z3,z4,z140,z5,z46])],[(0,[z239,z2,z9,z4,z5,z6]),(0,[z8,z77,z884,z4,z5,z6]),(0,[z48,z8,z259,z3,z5,z6]),(0,[z34,z8,z3,z4,z71,z6])],[(0,[z101,z284,z3,z4,z5,z6]),(0,[z1,z726,z3,z4,z5,z6]),(0,[z8,z902,z3,z4,z5,z6]),(0,[z0,z109,z3,z4,z5,z6]),(0,[z15,z8,z3,z4,z5,z364])],[(0,[z81,z2,z3,z4,z5,z21]),(0,[z903,z8,z3,z4,z5,z6]),(0,[z8,z64,z3,z4,z5,z556])],[(0,[z43,z2,z23,z9,z5,z6]),(0,[z143,z8,z36,z89,z5,z6]),(0,[z2,z3,z4,z5,z6,z904]),(0,[z905,z2,z3,z4,z5,z6])],[(0,[z8,z726,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z906]),(0,[z8,z2,z156,z69,z5,z6]),(0,[z8,z2,z4,z5,z6,z163]),(0,[z8,z2,z3,z4,z907,z6]),(0,[z8,z2,z3,z4,z725,z6]),(0,[z8,z2,z3,z86,z434,z6])],[(0,[z8,z3,z4,z183,z224,z6]),(0,[z38,z8,z41,z3,z130,z6])],[(0,[z260,z101,z102,z3,z4,z6]),(0,[z908,z8,z2,z3,z4,z5]),(0,[z8,z909,z3,z4,z5,z6]),(0,[z0,z189,z2,z28,z4,z6]),(0,[z8,z205,z884,z4,z5,z6])]],
   [[(0,[z910,z2,z3,z4,z5,z6])],[(0,[z911,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z912,z6]),(0,[z118,z8,z2,z3,z341,z240])],[(0,[z8,z3,z4,z913,z5,z6]),(0,[z8,z914,z3,z4,z5,z6]),(1,[z143,z88,z8,z5,z6]),(0,[z8,z2,z3,z4,z5,z721])],[(0,[z131,z382,z8,z3,z4,z6]),(0,[z8,z915,z3,z4,z5,z6]),(0,[z8,z916,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z917]),(0,[z101,z529,z102,z3,z4,z6]),(0,[z138,z8,z156,z4,z5,z6]),(0,[z8,z2,z3,z130,z620,z6]),(0,[z239,z2,z3,z362,z5,z6]),(0,[z304,z2,z3,z4,z5,z468])],[(0,[z8,z2,z4,z373,z5,z6]),(0,[z8,z2,z4,z918,z5,z6]),(0,[z8,z2,z362,z497,z5,z6]),(0,[z8,z2,z919,z3,z4,z6])],[(0,[z8,z52,z3,z124,z4,z6]),(0,[z83,z8,z97,z4,z5,z6]),(0,[z382,z8,z2,z3,z6,z54]),(0,[z8,z2,z3,z4,z6,z267]),(0,[z118,z344,z8,z2,z5,z240])],[(0,[z8,z3,z368,z4,z5,z6]),(0,[z230,z2,z3,z750,z5,z6]),(0,[z920,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z921,z6]),(0,[z382,z8,z205,z3,z4,z6]),(0,[z76,z8,z2,z630,z5,z6]),(0,[z8,z3,z4,z214,z71,z6]),(0,[z133,z8,z2,z4,z6,z507])]],
   [[(0,[z8,z2,z3,z4,z922,z6]),(0,[z8,z64,z3,z4,z5,z575]),(0,[z221,z2,z3,z4,z6,z507])],[(0,[z8,z2,z3,z4,z5,z923]),(0,[z154,z2,z3,z614,z5,z6]),(0,[z35,z569,z2,z3,z4,z6]),(0,[z8,z924,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z539,z6]),(0,[z8,z2,z925,z4,z5,z6]),(0,[z926,z2,z3,z4,z5,z6]),(0,[z8,z927,z2,z3,z4,z6]),(0,[z48,z8,z541,z3,z5,z6]),(0,[z478,z8,z3,z514,z5,z6])],[(0,[z8,z2,z928,z4,z5,z6]),(0,[z929,z8,z2,z3,z4,z6]),(0,[z8,z3,z4,z930,z5,z6])],[(0,[z8,z3,z931,z4,z5,z6])],[(0,[z43,z2,z110,z9,z4,z5]),(0,[z8,z3,z4,z932,z5,z6])],[(0,[z8,z2,z3,z933,z5,z6]),(0,[z8,z2,z4,z5,z6,z934]),(0,[z935,z8,z2,z4,z5,z6])],[(0,[z8,z2,z3,z936,z5,z6]),(0,[z8,z2,z3,z4,z937,z6]),(0,[z8,z2,z938,z4,z5,z6]),(0,[z34,z3,z4,z412,z71,z6]),(0,[z8,z2,z65,z4,z46,z141])]],
   [[(0,[z101,z440,z3,z4,z5,z6]),(0,[z939,z2,z3,z4,z5,z6]),(0,[z647,z8,z2,z5,z6,z374]),(0,[z940,z8,z2,z3,z5,z6]),(0,[z8,z941,z3,z4,z5,z6])],[(0,[z942,z8,z2,z3,z4,z6]),(0,[z647,z8,z185,z3,z5,z6]),(0,[z122,z8,z2,z4,z5,z943])],[(0,[z8,z944,z3,z4,z5,z6]),(0,[z70,z3,z97,z4,z5,z6]),(0,[z647,z8,z2,z3,z6,z507]),(0,[z945,z8,z3,z4,z5,z6])],[(0,[z8,z169,z3,z4,z5,z6]),(0,[z131,z726,z3,z4,z5,z6]),(0,[z81,z215,z2,z3,z4,z5]),(0,[z8,z946,z3,z4,z5,z6]),(0,[z947,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z86,z725,z6]),(0,[z8,z3,z4,z948,z5,z6]),(0,[z949,z2,z3,z4,z5,z6])],[(0,[z188,z8,z17,z3,z4,z5]),(0,[z8,z2,z950,z4,z5,z6]),(0,[z8,z3,z4,z6,z429,z87]),(0,[z8,z2,z4,z5,z6,z943])],[(0,[z279,z43,z8,z2,z5,z6]),(0,[z8,z951,z3,z4,z5,z6]),(0,[z35,z2,z3,z4,z867,z6]),(0,[z83,z8,z64,z4,z5,z6]),(0,[z8,z90,z3,z4,z6,z577]),(0,[z76,z138,z8,z4,z5,z6])],[(0,[z8,z2,z135,z191,z5,z6]),(0,[z952,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z49,z488])],[(0,[z188,z8,z96,z3,z4,z5]),(0,[z8,z953,z2,z3,z4,z6]),(0,[z954,z8,z3,z4,z5,z6]),(0,[z8,z431,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z955])]],
   [[(0,[z382,z133,z8,z2,z4,z6])],[(0,[z8,z2,z3,z956,z5,z6]),(0,[z8,z2,z3,z957,z5,z6]),(0,[z143,z8,z4,z5,z6,z186]),(0,[z76,z8,z506,z2,z5,z6]),(0,[z8,z2,z720,z178,z5,z6]),(0,[z2,z3,z4,z5,z6,z958])],[(0,[z8,z2,z4,z959,z5,z6]),(0,[z960,z8,z2,z3,z4,z5]),(0,[z113,z8,z2,z4,z5,z6]),(0,[z8,z961,z3,z4,z5,z6])],[(0,[z962,z8,z2,z3,z5,z6]),(0,[z382,z8,z2,z3,z4,z6])],[(0,[z8,z2,z963,z4,z5,z6]),(0,[z8,z2,z3,z4,z964,z6]),(0,[z8,z3,z4,z5,z6,z965]),(0,[z8,z2,z3,z4,z721,z94])],[(0,[z8,z966,z3,z4,z5,z6]),(0,[z382,z2,z3,z4,z6,z236]),(0,[z8,z967,z2,z3,z4,z6]),(0,[z113,z38,z8,z2,z130,z6])],[(0,[z8,z17,z3,z4,z5,z6]),(0,[z8,z2,z4,z968,z5,z6]),(0,[z8,z3,z4,z255,z5,z6])],[(0,[z647,z101,z8,z3,z5,z6]),(0,[z279,z43,z2,z9,z5,z6]),(0,[z8,z2,z3,z4,z969,z6]),(0,[z327,z2,z28,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z970]),(0,[z459,z8,z3,z4,z5,z12]),(0,[z133,z647,z8,z2,z5,z6]),(0,[z344,z8,z2,z4,z5,z6]),(0,[z189,z8,z2,z4,z66,z6]),(0,[z344,z8,z2,z4,z6,z267])]],
   [[(0,[z8,z971,z2,z3,z4,z6]),(0,[z972,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z737,z6]),(0,[z478,z3,z4,z5,z468,z6])],[(0,[z8,z2,z3,z4,z5,z973]),(0,[z8,z974,z3,z4,z5,z6]),(0,[z48,z8,z303,z3,z5,z6]),(0,[z8,z2,z3,z86,z56,z6])],[(0,[z8,z3,z4,z5,z297,z12]),(0,[z8,z77,z4,z5,z6,z186]),(1,[z83,z48,z8,z5,z6]),(0,[z8,z2,z3,z4,z5,z975]),(0,[z8,z2,z341,z4,z6,z163])],[(0,[z8,z2,z3,z4,z6,z976]),(0,[z8,z2,z977,z4,z5,z6]),(0,[z2,z3,z4,z29,z867,z6]),(0,[z8,z2,z3,z36,z5,z6])],[(0,[z43,z2,z9,z4,z5,z6]),(0,[z8,z978,z3,z4,z5,z6]),(0,[z230,z2,z3,z326,z5,z6]),(0,[z8,z3,z368,z4,z153,z5]),(0,[z979,z8,z2,z3,z4,z5]),(0,[z8,z169,z3,z4,z324,z6]),(0,[z76,z8,z2,z5,z6,z163])],[(0,[z131,z133,z8,z4,z5,z6]),(0,[z8,z24,z2,z3,z4,z6]),(0,[z980,z8,z2,z3,z4,z5])],[(0,[z8,z2,z3,z110,z4,z5]),(0,[z8,z2,z3,z4,z867,z6]),(0,[z8,z2,z4,z5,z6,z981]),(0,[z8,z2,z3,z4,z982,z6]),(1,[z76,z138,z8,z5,z6]),(0,[z76,z8,z2,z365,z5,z6])],[(0,[z8,z983,z3,z4,z5,z6]),(0,[z81,z538,z2,z3,z4,z5]),(0,[z984,z8,z2,z3,z5,z6]),(0,[z8,z2,z135,z5,z6,z163]),(0,[z304,z8,z2,z156,z4,z5])]],
   [[(0,[z8,z2,z323,z3,z110,z4]),(0,[z7,z2,z745,z4,z5,z6]),(1,[z8,z3,z743,z5,z6]),(0,[z8,z185,z3,z743,z5,z6]),(0,[z70,z90,z2,z3,z4,z6])],[(0,[z0,z34,z101,z3,z4,z6]),(0,[z76,z673,z8,z2,z5,z6]),(0,[z985,z8,z2,z4,z5,z6]),(0,[z8,z3,z4,z324,z6,z429])],[(0,[z986,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z987,z5,z6]),(0,[z15,z221,z3,z4,z5,z12]),(0,[z2,z65,z4,z468,z141,z6]),(0,[z2,z4,z5,z6,z163,z489]),(0,[z344,z335,z8,z4,z5,z6])],[(0,[z8,z988,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z989,z6]),(0,[z2,z3,z4,z5,z170,z274]),(0,[z8,z3,z4,z5,z6,z444]),(0,[z990,z2,z3,z4,z5,z6]),(0,[z991,z2,z3,z4,z5,z6]),(0,[z8,z992,z3,z4,z5,z6])],[(0,[z8,z993,z3,z4,z5,z6]),(0,[z143,z8,z363,z4,z5,z6]),(0,[z994,z2,z3,z4,z5,z6]),(0,[z995,z8,z3,z4,z5,z6])],[(0,[z996,z8,z2,z4,z5,z6]),(0,[z8,z2,z997,z4,z5,z6]),(0,[z8,z2,z3,z4,z75,z94]),(0,[z998,z8,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z999,z6]),(0,[z76,z138,z8,z178,z5,z6])],[(0,[z464,z2,z3,z4,z5,z6]),(0,[z8,z24,z2,z4,z373,z6]),(0,[z0,z2,z3,z4,z353,z6]),(0,[z1000,z2,z3,z4,z5,z6])],[(0,[z101,z102,z3,z4,z5,z6]),(0,[z8,z2,z3,z1001,z5,z6]),(0,[z81,z2,z3,z4,z5,z232]),(0,[z76,z143,z48,z8,z5,z6]),(0,[z133,z221,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z1002,z6]),(0,[z344,z8,z4,z5,z6,z444])]],
   [[(0,[z8,z2,z3,z4,z1003,z6]),(0,[z8,z2,z3,z110,z23,z5]),(0,[z0,z2,z121,z4,z68,z6]),(0,[z8,z1004,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1005,z6]),(0,[z88,z8,z205,z3,z5,z6])],[(0,[z8,z2,z3,z4,z6,z1006]),(0,[z8,z2,z3,z1007,z5,z6]),(0,[z8,z2,z3,z4,z6,z507]),(0,[z239,z2,z3,z4,z5,z46])],[(0,[z445,z34,z8,z3,z4,z6])],[(0,[z384,z8,z2,z3,z4,z5]),(0,[z647,z8,z3,z5,z49,z6]),(0,[z113,z8,z41,z4,z5,z6])],[(0,[z8,z2,z117,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1008]),(0,[z8,z1009,z3,z4,z5,z6]),(0,[z8,z3,z1010,z4,z5,z6])],[(0,[z8,z3,z4,z5,z6,z1011])],[(0,[z260,z101,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z1012,z6]),(0,[z8,z371,z2,z3,z110,z4]),(0,[z8,z2,z3,z4,z5,z1013]),(0,[z8,z2,z124,z4,z373,z6]),(0,[z38,z8,z2,z3,z542,z6]),(0,[z8,z2,z1014,z4,z5,z6])]],
   [[(0,[z8,z2,z65,z362,z141,z6]),(0,[z1015,z8,z3,z4,z5,z6]),(0,[z8,z1016,z3,z4,z5,z6])],[(0,[z43,z426,z2,z4,z5,z6]),(0,[z8,z2,z3,z1017,z5,z6]),(0,[z82,z2,z3,z4,z433,z5]),(0,[z143,z8,z2,z31,z5,z6]),(0,[z2,z3,z4,z6,z236,z507])],[(0,[z230,z3,z368,z25,z5,z6]),(0,[z230,z2,z373,z25,z5,z6]),(0,[z8,z2,z3,z1018,z5,z6]),(1,[z0,z109,z3,z4,z6]),(0,[z1019,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1020,z6]),(0,[z8,z2,z3,z4,z5,z1021]),(0,[z8,z2,z3,z1022,z5,z6]),(0,[z8,z1023,z3,z4,z5,z6]),(0,[z8,z2,z3,z1024,z5,z6]),(0,[z8,z1025,z3,z4,z5,z6])],[(0,[z101,z566,z3,z4,z5,z6]),(0,[z43,z17,z9,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z489]),(0,[z8,z2,z3,z4,z6,z1026]),(0,[z8,z2,z3,z1027,z5,z6])],[(0,[z1028,z8,z3,z4,z5,z6]),(0,[z384,z8,z2,z4,z373,z5]),(0,[z8,z2,z3,z1029,z4,z6])],[(0,[z8,z17,z3,z110,z4,z5]),(0,[z8,z2,z3,z1030,z5,z6]),(0,[z540,z8,z3,z4,z5,z12]),(0,[z478,z8,z65,z4,z141,z6]),(1,[z8,z2,z4,z737,z6]),(0,[z8,z2,z3,z4,z93,z136])],[(0,[z384,z2,z3,z155,z4,z5]),(0,[z122,z8,z2,z4,z5,z511]),(0,[z8,z2,z4,z5,z6,z1031]),(0,[z8,z2,z3,z86,z333,z6]),(0,[z8,z2,z65,z4,z737,z6]),(0,[z1032,z2,z3,z4,z5,z6]),(0,[z8,z1033,z2,z3,z5,z6]),(0,[z8,z41,z4,z497,z5,z6])]],
   [[(0,[z34,z8,z3,z4,z539,z6]),(0,[z1034,z8,z3,z4,z5,z6])],[(0,[z35,z59,z2,z3,z4,z6]),(0,[z304,z478,z8,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z46]),(0,[z8,z2,z3,z5,z6,z1035]),(0,[z8,z2,z3,z5,z715,z240])],[(0,[z154,z2,z3,z750,z5,z6]),(0,[z900,z8,z2,z121,z5,z6]),(0,[z8,z77,z2,z31,z5,z6]),(0,[z2,z3,z362,z5,z468,z6]),(0,[z8,z3,z362,z140,z5,z6]),(0,[z8,z3,z4,z5,z6,z1036])],[(0,[z131,z3,z450,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1037]),(0,[z8,z3,z4,z5,z6,z1038]),(1,[z8,z884,z4,z5,z6]),(0,[z1039,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z341,z4,z6])],[(0,[z8,z2,z3,z124,z4,z6]),(0,[z647,z8,z3,z98,z5,z6]),(0,[z8,z3,z4,z1040,z5,z6])],[(0,[z8,z2,z3,z1041,z5,z6]),(0,[z53,z8,z24,z2,z4,z6]),(0,[z88,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z1042,z5,z6]),(0,[z304,z239,z2,z3,z4,z5]),(0,[z8,z2,z4,z6,z267,z163])],[(0,[z260,z101,z3,z4,z5,z6]),(0,[z8,z1043,z3,z4,z5,z6]),(0,[z2,z3,z750,z25,z5,z6]),(0,[z459,z48,z8,z3,z5,z6]),(0,[z335,z8,z3,z5,z73,z6])],[(0,[z7,z2,z4,z596,z5,z6]),(0,[z8,z3,z97,z688,z5,z6]),(0,[z8,z2,z3,z1044,z5,z6]),(0,[z133,z2,z4,z5,z6,z236]),(0,[z38,z8,z3,z130,z255,z6])]],
   [[(0,[z8,z1045,z3,z4,z5,z6]),(0,[z8,z3,z1046,z4,z5,z6]),(0,[z8,z2,z3,z4,z1047,z6])],[(0,[z131,z1,z3,z4,z5,z6]),(0,[z53,z8,z2,z124,z4,z6]),(0,[z143,z647,z8,z3,z5,z6]),(0,[z8,z2,z4,z5,z6,z374])],[(0,[z118,z2,z3,z5,z489,z240])],[(0,[z2,z3,z4,z5,z412,z6]),(0,[z8,z1048,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1049,z6]),(0,[z8,z3,z4,z5,z6,z1050])],[(1,[z2,z745,z4,z5,z6]),(0,[z1051,z2,z3,z4,z5,z6])],[(0,[z8,z2,z1052,z4,z5,z6]),(0,[z8,z2,z1053,z4,z5,z6]),(0,[z8,z3,z4,z743,z5,z6]),(0,[z8,z65,z4,z140,z141,z6]),(0,[z344,z2,z4,z5,z6,z489])],[(0,[z8,z1054,z3,z4,z5,z6]),(0,[z8,z2,z708,z3,z4,z5]),(0,[z8,z3,z1055,z4,z5,z6]),(0,[z8,z884,z89,z4,z5,z6]),(0,[z118,z8,z2,z3,z5,z364]),(0,[z15,z3,z4,z5,z236,z12]),(0,[z1056,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z725,z5,z6]),(0,[z2,z3,z4,z1057,z5,z6])],[(0,[z8,z2,z1058,z3,z4,z6]),(0,[z88,z8,z77,z2,z5,z6]),(0,[z335,z8,z3,z4,z5,z6]),(0,[z8,z3,z4,z183,z709,z6]),(0,[z76,z239,z2,z4,z5,z6]),(0,[z335,z8,z135,z3,z5,z6])]],
   [[(0,[z188,z8,z371,z2,z3,z4]),(0,[z83,z48,z8,z2,z5,z6]),(0,[z8,z1059,z3,z4,z5,z6])],[(0,[z8,z90,z3,z4,z709,z6]),(0,[z76,z8,z19,z178,z5,z6]),(0,[z8,z1060,z3,z4,z5,z6])],[],[(0,[z8,z2,z1061,z4,z5,z6]),(0,[z8,z2,z323,z3,z4,z6]),(0,[z230,z384,z2,z3,z4,z5]),(0,[z8,z3,z97,z281,z5,z6]),(0,[z8,z2,z3,z5,z73,z349]),(0,[z1062,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z725,z56,z6])],[(0,[z8,z3,z4,z1063,z5,z6]),(0,[z8,z2,z5,z6,z163,z492])],[],[(0,[z8,z3,z4,z183,z290,z6]),(0,[z1064,z8,z2,z3,z4,z5]),(0,[z8,z2,z4,z1065,z5,z6]),(0,[z8,z2,z1066,z121,z5,z6]),(0,[z8,z2,z3,z1066,z5,z6]),(0,[z2,z3,z4,z867,z68,z6]),(0,[z1067,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z362,z5,z6])],[(0,[z133,z101,z8,z4,z5,z6])]],
   [[(0,[z8,z3,z4,z5,z6,z1068]),(0,[z1069,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z1070]),(0,[z2,z3,z4,z5,z6,z1071])],[(0,[z8,z2,z156,z367,z5,z6]),(0,[z8,z2,z3,z4,z1072,z6]),(0,[z1073,z8,z2,z4,z5,z6])],[(0,[z1074,z2,z3,z4,z5,z6]),(0,[z133,z8,z2,z5,z6,z54]),(0,[z8,z431,z156,z4,z5,z6]),(0,[z8,z1075,z3,z4,z5,z6])],[(0,[z8,z2,z1076,z4,z5,z6]),(0,[z8,z2,z1077,z4,z5,z6]),(0,[z1078,z8,z2,z4,z5,z6]),(0,[z221,z2,z3,z5,z6,z54]),(0,[z464,z344,z2,z4,z5,z6])],[(0,[z478,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z743,z5,z6]),(0,[z382,z8,z90,z3,z4,z6]),(0,[z344,z8,z2,z341,z4,z6])],[(0,[z8,z2,z3,z1079,z5,z6]),(0,[z8,z2,z323,z3,z23,z6]),(0,[z8,z90,z3,z4,z183,z6]),(0,[z8,z1080,z3,z4,z5,z6])],[(0,[z48,z8,z3,z470,z5,z6]),(0,[z8,z2,z1081,z4,z5,z6]),(0,[z8,z2,z3,z1082,z5,z6]),(0,[z0,z2,z3,z4,z68,z6]),(0,[z48,z8,z3,z321,z5,z6])],[(0,[z8,z52,z3,z4,z153,z5]),(0,[z8,z2,z3,z4,z6,z1083]),(0,[z118,z8,z2,z5,z163,z240]),(0,[z8,z3,z4,z1084,z5,z6])]],
   [[(0,[z1085,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1086,z6]),(0,[z8,z1087,z3,z4,z5,z6]),(0,[z8,z2,z3,z5,z6,z715])],[(0,[z726,z2,z3,z4,z5,z6]),(0,[z8,z96,z323,z3,z4,z6]),(0,[z8,z2,z3,z4,z1088,z6]),(0,[z382,z8,z3,z4,z71,z6]),(0,[z8,z3,z4,z5,z49,z766]),(0,[z194,z8,z336,z3,z4,z94])],[(0,[z8,z371,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z1089]),(0,[z0,z3,z4,z67,z68,z6]),(0,[z70,z64,z3,z4,z5,z6]),(0,[z304,z8,z2,z65,z4,z141]),(0,[z8,z2,z4,z5,z6,z1090])],[(0,[z8,z2,z3,z4,z1091,z5])],[(0,[z384,z8,z2,z3,z124,z4]),(0,[z2,z3,z4,z5,z867,z6]),(0,[z76,z390,z8,z2,z5,z6]),(0,[z76,z8,z2,z497,z5,z6]),(0,[z464,z118,z2,z3,z5,z240])],[(0,[z260,z1,z2,z3,z4,z6]),(0,[z1092,z8,z2,z4,z5,z6]),(0,[z34,z8,z336,z3,z4,z6]),(0,[z8,z3,z1093,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z429]),(0,[z188,z43,z2,z9,z4,z5]),(0,[z8,z1094,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z301,z12]),(0,[z2,z3,z4,z5,z1095,z6]),(0,[z8,z3,z5,z6,z186,z492]),(0,[z8,z2,z4,z1096,z5,z6])],[(0,[z0,z2,z3,z4,z103,z6]),(0,[z8,z2,z135,z497,z5,z6]),(0,[z8,z2,z4,z5,z943,z197]),(0,[z8,z3,z31,z5,z6,z186])]],
   [[(0,[z53,z8,z52,z4,z5,z6]),(0,[z8,z1097,z2,z3,z4,z6]),(0,[z76,z8,z2,z362,z5,z6]),(0,[z464,z118,z2,z3,z4,z5]),(0,[z464,z2,z4,z5,z6,z163])],[(0,[z8,z3,z4,z5,z6,z429]),(0,[z8,z2,z3,z5,z6,z1098]),(0,[z2,z3,z1099,z4,z5,z6])],[(0,[z8,z2,z3,z1100,z5,z6]),(0,[z143,z8,z325,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1101]),(0,[z15,z647,z8,z3,z5,z6]),(0,[z1102,z2,z3,z4,z5,z6])],[(0,[z8,z3,z4,z5,z6,z1103]),(0,[z1104,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1105]),(0,[z8,z371,z2,z3,z23,z6]),(0,[z188,z8,z2,z323,z3,z4]),(0,[z8,z2,z3,z1106,z5,z6]),(0,[z1107,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1108]),(0,[z8,z1109,z3,z4,z5,z6]),(0,[z2,z3,z514,z5,z468,z6]),(0,[z8,z3,z514,z140,z5,z6])],[(0,[z8,z2,z1110,z4,z5,z6]),(0,[z8,z368,z4,z373,z5,z6]),(0,[z8,z2,z1111,z4,z5,z6]),(0,[z8,z2,z3,z31,z5,z6]),(0,[z8,z1112,z3,z4,z5,z6])],[(0,[z43,z2,z323,z3,z4,z6]),(0,[z154,z2,z3,z155,z5,z6]),(0,[z2,z3,z155,z750,z5,z6]),(0,[z189,z8,z2,z121,z4,z6]),(0,[z0,z2,z3,z4,z623,z6])]],
   [[(0,[z131,z3,z4,z392,z5,z6]),(0,[z8,z1113,z3,z4,z5,z6]),(0,[z8,z1114,z3,z4,z5,z6]),(0,[z801,z8,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z6,z728]),(0,[z2,z3,z4,z5,z6,z1115]),(0,[z8,z2,z3,z1116,z5,z6])],[(0,[z279,z8,z2,z3,z5,z6]),(0,[z8,z1117,z3,z4,z5,z6]),(0,[z1118,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1119]),(0,[z1120,z8,z2,z4,z5,z6]),(0,[z2,z3,z1121,z4,z5,z6]),(0,[z464,z2,z3,z4,z6,z267])],[(0,[z8,z2,z3,z4,z247,z546]),(0,[z239,z2,z65,z3,z4,z6])],[(0,[z8,z1122,z3,z4,z5,z6]),(0,[z8,z205,z4,z5,z315,z6]),(0,[z48,z8,z3,z743,z5,z6]),(0,[z8,z4,z5,z6,z444,z163]),(0,[z8,z3,z4,z6,z267,z444])],[(0,[z8,z109,z3,z4,z5,z6]),(0,[z8,z2,z3,z1123,z5,z6]),(0,[z8,z2,z1124,z4,z5,z6]),(0,[z8,z1125,z3,z4,z5,z6]),(0,[z1126,z8,z2,z3,z4,z6]),(0,[z8,z1127,z3,z4,z5,z6]),(0,[z8,z1128,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1129,z6]),(0,[z1130,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z6,z1131]),(0,[z8,z2,z3,z4,z5,z943]),(0,[z38,z8,z2,z130,z497,z6])],[(0,[z101,z2,z3,z4,z324,z6]),(0,[z8,z1132,z3,z4,z5,z6]),(0,[z8,z2,z1133,z4,z5,z6]),(0,[z8,z2,z3,z4,z1134,z6]),(0,[z1135,z8,z3,z4,z5,z6]),(0,[z8,z4,z497,z255,z5,z6])],[(0,[z8,z2,z3,z1136,z5,z6]),(0,[z8,z2,z3,z1137,z5,z6]),(0,[z2,z745,z9,z4,z5,z6]),(0,[z8,z3,z4,z1138,z5,z6]),(0,[z8,z2,z884,z4,z5,z6]),(0,[z1139,z8,z2,z3,z4,z5]),(0,[z8,z2,z135,z520,z5,z6]),(0,[z8,z185,z3,z466,z5,z6])]],
   [[(0,[z101,z3,z4,z5,z6,z236]),(0,[z8,z24,z3,z368,z4,z6]),(0,[z8,z1140,z3,z4,z5,z6]),(0,[z8,z64,z3,z4,z5,z207])],[(0,[z2,z3,z4,z29,z675,z6]),(0,[z2,z3,z745,z4,z5,z6]),(0,[z8,z1141,z3,z4,z5,z6])],[(0,[z2,z3,z155,z5,z6,z283]),(0,[z2,z3,z4,z5,z728,z232]),(0,[z8,z3,z4,z1142,z5,z6]),(0,[z1143,z8,z541,z4,z5,z6])],[(0,[z239,z2,z28,z4,z5,z6]),(0,[z1144,z2,z3,z4,z5,z6]),(0,[z118,z8,z413,z3,z5,z240]),(0,[z8,z3,z1145,z4,z5,z6])],[(0,[z2,z3,z4,z1146,z5,z6]),(0,[z647,z2,z3,z5,z6,z236]),(0,[z8,z2,z3,z4,z5,z1147])],[(0,[z260,z101,z8,z3,z4,z6]),(0,[z8,z2,z3,z5,z6,z1148]),(0,[z8,z3,z884,z4,z5,z6])],[],[(0,[z8,z2,z1149,z4,z5,z6]),(0,[z8,z2,z3,z1150,z5,z6]),(0,[z143,z8,z4,z5,z6,z374]),(0,[z8,z90,z3,z4,z557,z6]),(0,[z15,z8,z3,z4,z5,z766]),(0,[z8,z2,z3,z4,z1151,z6]),(0,[z8,z2,z3,z1152,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z1153]),(0,[z1154,z8,z2,z3,z5,z6]),(0,[z143,z88,z8,z3,z5,z6]),(0,[z8,z2,z4,z497,z5,z6]),(0,[z8,z1155,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1156,z6]),(0,[z8,z2,z3,z5,z6,z1157]),(0,[z48,z8,z3,z555,z5,z6]),(0,[z8,z1158,z3,z4,z5,z6])],[(0,[z279,z8,z2,z323,z3,z6]),(0,[z8,z2,z3,z4,z6,z1159]),(0,[z8,z41,z3,z4,z5,z6]),(0,[z83,z8,z4,z5,z6,z12]),(0,[z8,z41,z135,z3,z5,z6]),(0,[z8,z2,z1160,z4,z5,z6]),(0,[z910,z336,z3,z4,z5,z6])],[(0,[z101,z264,z3,z4,z5,z6]),(0,[z8,z2,z3,z1161,z5,z6]),(0,[z8,z77,z205,z4,z5,z6]),(0,[z8,z1162,z3,z4,z5,z6]),(0,[z8,z2,z3,z1163,z4,z6])],[(0,[z83,z48,z8,z3,z5,z6]),(0,[z8,z1164,z3,z4,z5,z6]),(0,[z2,z3,z4,z6,z267,z489])],[(0,[z8,z52,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1165])],[(0,[z230,z53,z8,z2,z5,z6]),(0,[z35,z2,z3,z4,z29,z6]),(0,[z239,z2,z121,z4,z5,z6]),(0,[z122,z8,z2,z4,z5,z674]),(0,[z8,z3,z4,z5,z6,z1166])],[(0,[z384,z8,z3,z368,z4,z5]),(0,[z8,z3,z4,z709,z71,z6]),(0,[z1167,z2,z3,z4,z5,z6]),(0,[z1143,z8,z2,z4,z5,z6])]],
   [[(0,[z2,z323,z28,z3,z4,z6]),(0,[z8,z3,z368,z124,z4,z6]),(0,[z8,z2,z1168,z4,z5,z6]),(0,[z8,z336,z3,z4,z5,z6])],[(0,[z0,z515,z2,z3,z4,z6]),(0,[z76,z8,z2,z190,z5,z6]),(0,[z34,z8,z3,z4,z265,z6]),(0,[z76,z138,z8,z2,z5,z6]),(0,[z335,z8,z4,z5,z6,z163])],[],[(0,[z8,z1169,z3,z4,z5,z6])],[(0,[z8,z2,z745,z4,z5,z6]),(0,[z8,z1170,z3,z4,z5,z6]),(0,[z8,z1171,z3,z4,z5,z6]),(0,[z1172,z8,z2,z4,z5,z6]),(0,[z1173,z2,z3,z4,z5,z6])],[(0,[z279,z8,z96,z3,z5,z6]),(0,[z8,z96,z3,z23,z5,z6]),(0,[z8,z2,z3,z4,z1174,z6]),(0,[z0,z2,z117,z4,z68,z6]),(0,[z8,z185,z3,z97,z5,z6])],[(0,[z8,z2,z3,z4,z1175,z6]),(0,[z1176,z8,z2,z4,z5,z6]),(0,[z8,z205,z4,z5,z6,z374]),(0,[z70,z3,z4,z5,z6,z12]),(0,[z382,z15,z8,z3,z4,z12]),(0,[z76,z478,z8,z4,z5,z6]),(0,[z8,z1177,z3,z4,z5,z6])],[(0,[z8,z2,z3,z5,z6,z1178]),(0,[z8,z3,z4,z1179,z5,z6]),(0,[z143,z88,z8,z2,z5,z6]),(0,[z647,z8,z205,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1180]),(0,[z1181,z8,z2,z3,z5,z6])]],
   [[(0,[z8,z1182,z3,z4,z5,z6]),(0,[z143,z221,z3,z4,z5,z6])],[(0,[z384,z8,z52,z3,z4,z5]),(0,[z3,z4,z5,z6,z236,z429]),(0,[z8,z1183,z3,z4,z5,z6]),(0,[z8,z2,z3,z362,z5,z46]),(0,[z1184,z8,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1185,z6]),(0,[z8,z2,z4,z5,z6,z1186]),(0,[z1187,z2,z3,z4,z5,z6]),(0,[z2,z4,z5,z6,z236,z374]),(0,[z8,z1188,z3,z4,z5,z6]),(0,[z335,z8,z3,z4,z6,z267])],[(0,[z2,z3,z4,z5,z1189,z6]),(0,[z15,z8,z3,z4,z5,z12]),(0,[z8,z3,z341,z4,z6,z444])],[(0,[z8,z2,z4,z1190,z5,z6]),(0,[z8,z2,z3,z4,z1191,z6]),(0,[z34,z70,z2,z3,z4,z6])],[(0,[z8,z2,z121,z4,z5,z6]),(0,[z8,z2,z1192,z3,z4,z6]),(0,[z949,z336,z3,z4,z5,z6])],[(0,[z1193,z2,z3,z4,z5,z6]),(0,[z647,z8,z541,z3,z5,z6]),(0,[z382,z647,z8,z2,z3,z6]),(0,[z1194,z2,z3,z4,z5,z6]),(0,[z8,z2,z65,z514,z141,z6]),(0,[z464,z3,z4,z5,z6,z444])],[(0,[z34,z70,z3,z4,z71,z6]),(0,[z76,z8,z41,z3,z5,z6]),(0,[z478,z8,z3,z4,z5,z46]),(0,[z8,z1195,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 536) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 536).take 541) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1077).take 56) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1133)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [536, 541, 56] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 110).take 117).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 227).take 29).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [110, 117, 29] = true :=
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

end PEqualNP.Outside.L_meta_83551

theorem PEqualNP.Outside.L_meta_83551 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033216 * 2 ^ 32 + 3925917696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033216 * 2 ^ 32 + 3925917696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83551.solve