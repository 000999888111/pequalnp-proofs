import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93567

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
  Nat.testBit (4008241856 * 2 ^ 32 + 3974686912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x1206362bc3036378#64 ++ 0x09031b15e181b1bc#64 ++ 0xf68e7e7fc707e7f9#64 ++ 0x7b473f3fe383f3fc#64 : BitVec 256),
   (0x00308a985068a8aa#64 ++ 0x0018454c28345455#64 ++ 0xff718f98f9f8f8ff#64 ++ 0xffb8c7cc7cfc7c7f#64 : BitVec 256),
   (0x25815160ac151514#64 ++ 0x12c0a8b0560a8a8a#64 ++ 0xbf81f1e0fe1f1f1f#64 ++ 0xdfc0f8f07f0f8f8f#64 : BitVec 256),
   (0x09da01d50fa01ec0#64 ++ 0x04ed00ea87d00f60#64 ++ 0xdbfe01ff0fe01fe1#64 ++ 0xedff00ff87f00ff0#64 : BitVec 256),
   (0xc1efec000fdec000#64 ++ 0x60f7f60007ef6000#64 ++ 0xedfffe000fffe001#64 ++ 0xf6ffff0007fff000#64 : BitVec 256),
   (0x71fdfffef0000000#64 ++ 0xb8feffff78000000#64 ++ 0x71fffffff0000001#64 ++ 0xb8fffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z2 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z3 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z4 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x71fffffff0000001 0xb8fffffff8000000

def z5 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xedfffe000fffe001 0xf6ffff0007fff000

def z6 : W := mkw 0xc9efed450fded640 0x64f7f6a287ef6b20 0xedfffe670fffe701 0xf6ffff3387fff380

def z7 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xffffff80fffff81f 0xffffffc07ffffc0f

def z8 : W := mkw 0x00000000002028aa 0x0000000000101455 0x02000000000018fe 0x0100000000000c7f

def z9 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x860000000707e7f8 0x430000000383f3fc

def z10 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0x24007e00c007e018 0x12003f006003f00c

def z11 : W := mkw 0x087a8a9d53e8aaea 0x043d454ea9f45575 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z12 : W := mkw 0xc1f9ca985cfca8aa 0x60fce54c2e7e5455 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z13 : W := mkw 0x41edec0000000000 0x20f6f60000000000 0x61fffe0000000001 0xb0ffff0000000000

def z14 : W := mkw 0xf1fffffeffdec000 0xf8ffffff7fef6000 0xfdffffffffffe001 0xfefffffffffff000

def z15 : W := mkw 0x25b1d9f0bc7d9d96 0x12d8ecf85e3ececb 0xbff1f1e0feff1f1f 0xdff8f8f07f7f8f8f

def z16 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0xb68e7067c6070719 0x5b473833e303838c

def z17 : W := mkw 0x09fa8bdd5fa01ec0 0x04fd45eeafd00f60 0xfbff8fffffe01fe1 0xfdffc7fffff00ff0

def z18 : W := mkw 0x01ce24000f824000 0x00e7120007c12000 0xedfe7e000fe7e001 0xf6ff3f0007f3f000

def z19 : W := mkw 0x1bde37ffcfa37ff8 0x0def1bffe7d1bffc 0xfffe7fffcfe7fff9 0xffff3fffe7f3fffc

def z20 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z21 : W := mkw 0x73fdfffef0036138 0xb9feffff7801b09c 0x75fffffff007e019 0xbafffffff803f00c

def z22 : W := mkw 0xc1ebc8000fdc8000 0x60f5e40007ee4000 0xc9ff80000ff80001 0xe4ffc00007fc0000

def z23 : W := mkw 0x504c240600000000 0xa826120300000000 0x000e000700000000 0x0007000380000000

def z24 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x407e0e1f00000000 0x203f070f80000000

def z25 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x8a0000000fe01fe0 0x4500000007f00ff0

def z26 : W := mkw 0x2ddb51f5afb51fd4 0x16eda8fad7da8fea 0xfffff1ffffff1fff 0xfffff8ffffff8fff

def z27 : W := mkw 0xc9ffedd50ffedec0 0x64fff6ea87ff6f60 0xffffffff0fffffe1 0xffffffff87fffff0

def z28 : W := mkw 0x01d801d40c001400 0x00ec00ea06000a00 0xdbfe01ff0e001f01 0xedff00ff87000f80

def z29 : W := mkw 0x00208a085048a02a 0x0010450428245015 0x24018e00f018e01e 0x1200c700780c700f

def z30 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z31 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0x407e001f01e000e0 0x203f000f80f00070

def z32 : W := mkw 0x341013fef0011514 0x9a0809ff78008a8a 0x120001fff0001f1e 0x090000fff8000f8f

def z33 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0x008e706706070700 0x0047383383038380

def z34 : W := mkw 0x25b1dbf8fc7dbdbe 0x12d8edfc7e3ededf 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z35 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x008e706700000000 0x0047383380000000

def z36 : W := mkw 0x060200010f17777c 0x03010000878bbbbe 0x8e0000000f1ffffe 0x47000000078fffff

def z37 : W := mkw 0x61f9c9d430000000 0xb0fce4ea18000000 0x0171818030000000 0x80b8c0c018000000

def z38 : W := mkw 0x040000000c151514 0x02000000060a8a8a 0x8e0000000e1f1f1e 0x47000000070f8f8f

def z39 : W := mkw 0x018001400c001400 0x00c000a006000a00 0x9b8001e00e001f01 0xcdc000f007000f80

def z40 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z41 : W := mkw 0x1206260b43026268 0x09031305a1813134 0x400e0e1f0100e0e0 0x2007070f80807070

def z42 : W := mkw 0xc1e9c8000cdc8000 0x60f4e400066e4000 0x0971800008f80000 0x84b8c000047c0000

def z43 : W := mkw 0x0400000000011514 0x0200000000008a8a 0x0200000000001f1e 0x0100000000000f8f

def z44 : W := mkw 0x24001160a0011514 0x120008b050008a8a 0x120001e0f0001f1e 0x090000f078000f8f

def z45 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0x407e0e0001e0e000 0x203f070000f07000

def z46 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z47 : W := mkw 0x13ce362bcf836378 0x09e71b15e7c1b1bc 0xfffe7e7fcfe7e7f9 0xffff3f3fe7f3f3fc

def z48 : W := mkw 0x09ca01450fa01ec0 0x04e500a287d00f60 0x8a8e00670fe01fe0 0x4547003387f00ff0

def z49 : W := mkw 0x01ca00000f800000 0x00e5000007c00000 0xc9fe00000fe00001 0xe4ff000007f00000

def z50 : W := mkw 0x081001d500201ec0 0x040800ea80100f60 0x120001ff00001fe0 0x090000ff80000ff0

def z51 : W := mkw 0x0006240103024240 0x0003120081812120 0xf68e7e7f0707e7e1 0x7b473f3f8383f3f0

def z52 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0xd2fe007f07e007e1 0x697f003f83f003f0

def z53 : W := mkw 0xc1ebc8000fdec000 0x60f5e40007ef6000 0x8d7180000fffe000 0xc6b8c00007fff000

def z54 : W := mkw 0xe5effd60afdfd514 0x72f7feb057efea8a 0xffffffe0ffffff1f 0xfffffff07fffff8f

def z55 : W := mkw 0x1bce376fcf837778 0x0de71bb7e7c1bbbc 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z56 : W := mkw 0x0006240003024000 0x0003120001812000 0xe48e7e000707e001 0x72473f000383f000

def z57 : W := mkw 0x00308a9850000000 0x0018454c28000000 0xff718f98f818181f 0xffb8c7cc7c0c0c0f

def z58 : W := mkw 0x040000000c7dbdbe 0x02000000063ededf 0x8e0000000ffffffe 0x4700000007ffffff

def z59 : W := mkw 0x19de37ffcfa01ec0 0x0cef1bffe7d00f60 0xfbfe7fffcfe01fe1 0xfdff3fffe7f00ff0

def z60 : W := mkw 0x800200000fdec000 0x4001000007ef6000 0x8c0000000fffe000 0x4600000007fff000

def z61 : W := mkw 0x0030889010688882 0x0018444808344441 0x0971818038f81806 0x84b8c0c01c7c0c03

def z62 : W := mkw 0x0020880000488000 0x0010440000244000 0xed718e0009f8e001 0xf6b8c70004fc7000

def z63 : W := mkw 0xc1ffee985ffee8aa 0x60fff74c2fff7455 0xffffff98fffff8ff 0xffffffcc7ffffc7f

def z64 : W := mkw 0x80000000005ec000 0x40000000002f6000 0x04000000001fe000 0x02000000000ff000

def z65 : W := mkw 0x71fdfffef048a02a 0xb8feffff78245015 0x75fffffff018e01f 0xbafffffff80c700f

def z66 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x0080706006070700 0x0040383003038380

def z67 : W := mkw 0x301013fef0000000 0x980809ff78000000 0x100001fff0000000 0x080000fff8000000

def z68 : W := mkw 0x080200010fe8beea 0x0401000087f45f75 0x8e0000000ff8fffe 0x4700000007fc7fff

def z69 : W := mkw 0x71cd776ee0000000 0xb8e6bbb770000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z70 : W := mkw 0x0002000103000240 0x0001000081800120 0xd28e007f070007e1 0x6947003f838003f0

def z71 : W := mkw 0xc025ec00005ec000 0x6012f600002f6000 0x2401fe00001fe000 0x1200ff00000ff000

def z72 : W := mkw 0x02328a99536bebfa 0x0119454ca9b5f5fd 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z73 : W := mkw 0x09fa8bdd5fe8beea 0x04fd45eeaff45f75 0xffff8ffffff8ffff 0xffffc7fffffc7fff

def z74 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0xd28e707f070707e1 0x6947383f838383f0

def z75 : W := mkw 0x25815368ec15353c 0x12c0a9b4760a9a9e 0xff81fff8ff1fffff 0xffc0fffc7f8fffff

def z76 : W := mkw 0x0002000103000240 0x0001000081800120 0x82000000070007e0 0x41000000038003f0

def z77 : W := mkw 0x0000102080010110 0x0000081040008088 0xb6807060c6070719 0x5b4038306303838c

def z78 : W := mkw 0x7035fffef0000000 0xb81affff78000000 0x3001fffff0000000 0x1800fffff8000000

def z79 : W := mkw 0x0200000100012378 0x01000000800091bc 0x02000000000007f8 0x01000000000003fc

def z80 : W := mkw 0x1206260b43026268 0x09031305a1813134 0xf60e0e1fc100e0f9 0x7b07070fe080707c

def z81 : W := mkw 0x2431dab8f07da9be 0x1218ed5c783ed4df 0xff71ff98f9fff8ff 0xffb8ffcc7cfffc7f

def z82 : W := mkw 0x24015020a0150114 0x1200a810500a808a 0x2401f000f01f001e 0x1200f800780f800f

def z83 : W := mkw 0xf3ffffffffdfe378 0xf9ffffffffeff1bc 0xffffffffffffe7f9 0xfffffffffffff3fc

def z84 : W := mkw 0x0000000000200880 0x0000000000100440 0x8a00000009e018e0 0x4500000004f00c70

def z85 : W := mkw 0x3787776bef17777c 0x1bc3bbb5f78bbbbe 0xff8fffffff1fffff 0xffc7ffffff8fffff

def z86 : W := mkw 0x0002000003024000 0x0001000001812000 0x840000000707e000 0x420000000383f000

def z87 : W := mkw 0x0000000000000000 0x0000000000000000 0xbf018180f818181f 0xdf80c0c07c0c0c0f

def z88 : W := mkw 0x09ca00010fa01ec0 0x04e5000087d00f60 0xcbfe00000fe01fe1 0xe5ff000007f00ff0

def z89 : W := mkw 0x01fa8a985fe8a8aa 0x00fd454c2ff45455 0xffff8f98fff8f8ff 0xffffc7cc7ffc7c7f

def z90 : W := mkw 0x01da01d40f800000 0x00ed00ea07c00000 0xd9fe01ff0fe00001 0xecff00ff87f00000

def z91 : W := mkw 0x0802000103a00ac0 0x0401000081d00560 0x0000000001e000e0 0x0000000000f00070

def z92 : W := mkw 0x77ffffffff17777c 0xbbffffffff8bbbbe 0xffffffffff1fffff 0xffffffffff8fffff

def z93 : W := mkw 0x73fffffff3036378 0xb9fffffff981b1bc 0xf7fffffff707e7f9 0xfbfffffffb83f3fc

def z94 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x717f8f9ff0000001 0xb8bfc7cff8000000

def z95 : W := mkw 0x201001d430000000 0x900800ea18000000 0x0000018030000000 0x000000c018000000

def z96 : W := mkw 0x1004362ac0010110 0x08021b1560008088 0xf68e7e7fc6070719 0x7b473f3fe303838c

def z97 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x40700e1801e0e0e0 0x2038070c00f07070

def z98 : W := mkw 0x018140000c140000 0x00c0a000060a0000 0xad81f0000e1f0001 0xd6c0f800070f8000

def z99 : W := mkw 0x8002000003cac000 0x4001000001e56000 0x0000000001e0e000 0x0000000000f07000

def z100 : W := mkw 0x41edec0000488000 0x20f6f60000244000 0xedfffe0009f8e001 0xf6ffff0004fc7000

def z101 : W := mkw 0x00100298502028aa 0x0008014c28101455 0x12000198f00018fe 0x090000cc78000c7f

def z102 : W := mkw 0x301437fef0000000 0x980a1bff78000000 0x708e7ffff0000001 0x38473ffff8000000

def z103 : W := mkw 0x71fdfdf6b0000000 0xb8fefefb58000000 0x01fff1e730000000 0x80fff8f398000000

def z104 : W := mkw 0x301013fef02028aa 0x980809ff78101455 0x120001fff00018fe 0x090000fff8000c7f

def z105 : W := mkw 0x75fdfffef0011514 0xbafeffff78008a8a 0x73fffffff0001f1f 0xb9fffffff8000f8f

def z106 : W := mkw 0xc1cf64000f964000 0x60e7b20007cb2000 0xc9fe70000fe70001 0xe4ff380007f38000

def z107 : W := mkw 0x25835161af151754 0x12c1a8b0d78a8baa 0xff8ff1ffff1f1fff 0xffc7f8ffff8f8fff

def z108 : W := mkw 0x00208a085048a02a 0x0010450428245015 0xed718e00f9f8e01f 0xf6b8c7007cfc700f

def z109 : W := mkw 0xd3effe2bcfdfe378 0x69f7ff15e7eff1bc 0xfffffe7fcfffe7f9 0xffffff3fe7fff3fc

def z110 : W := mkw 0x01ca01400f801400 0x00e500a007c00a00 0xdbfe01e00fe01f01 0xedff00f007f00f80

def z111 : W := mkw 0x01f88bdc50000000 0x00fc45ee28000000 0x71ff8ffff0000001 0xb8ffc7fff8000000

def z112 : W := mkw 0x0000020840002028 0x0000010420001014 0xf6000e18c100e0f9 0x7b00070c6080707c

def z113 : W := mkw 0x25815160ac7dbdbe 0x12c0a8b0563ededf 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z114 : W := mkw 0xc1cf64000f964000 0x60e7b20007cb2000 0x008e700006070000 0x0047380003038000

def z115 : W := mkw 0x258141402c141404 0x12c0a0a0160a0a02 0x0901818038181806 0x8480c0c01c0c0c03

def z116 : W := mkw 0x0000000000688882 0x0000000000344441 0x0800000008f81806 0x04000000047c0c03

def z117 : W := mkw 0x1a1013ffc0213ff8 0x0d0809ffe0109ffc 0x120001ffc0001ff8 0x090000ffe0000ffc

def z118 : W := mkw 0xc9f9c9d40cfc9c80 0x64fce4ea067e4e40 0x0971818008f81800 0x84b8c0c0047c0c00

def z119 : W := mkw 0x818340000fdec000 0x40c1a00007ef6000 0xad81f0000fffe001 0xd6c0f80007fff000

def z120 : W := mkw 0xc1ffec900ffec880 0x60fff64807ff6440 0xffffff980ffff8e1 0xffffffcc07fffc70

def z121 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x128071e0f6071f1e 0x094038f07b038f8f

def z122 : W := mkw 0x73fffffff36bebfa 0xb9fffffff9b5f5fd 0xffffffffffffffff 0xffffffffffffffff

def z123 : W := mkw 0x018001400c001400 0x00c000a006000a00 0x0900018008001800 0x848000c004000c00

def z124 : W := mkw 0x21d951f4a0000000 0x10eca8fa50000000 0x71fff1fff0000001 0xb8fff8fff8000000

def z125 : W := mkw 0xc9cf65450f965640 0x64e7b2a287cb2b20 0x008e706706070700 0x0047383383038380

def z126 : W := mkw 0x09de25d50fa25ec0 0x04ef12ea87d12f60 0xfffe7fff0fe7ffe1 0xffff3fff87f3fff0

def z127 : W := mkw 0x09c801440c801400 0x04e400a206400a00 0x0000000000000000 0x0000000000000000

def z128 : W := mkw 0x1006362bc3000240 0x08031b15e1800120 0xf28e7e7fc70007e1 0x79473f3fe38003f0

def z129 : W := mkw 0xe5efed402fded404 0x72f7f6a017ef6a02 0xedffff803ffff807 0xf6ffffc01ffffc03

def z130 : W := mkw 0x71fdfffef0002028 0xb8feffff78001014 0xf7fffffff100e0f9 0xfbfffffff880707c

def z131 : W := mkw 0x000000000068a8aa 0x0000000000345455 0x8e00000009f8f8fe 0x4700000004fc7c7f

def z132 : W := mkw 0x1236bebbd36bebfa 0x091b5f5de9b5f5fd 0xffffffffffffffff 0xffffffffffffffff

def z133 : W := mkw 0x3585776aec151514 0x1ac2bbb5760a8a8a 0xff8ffffffe1f1f1f 0xffc7ffffff0f8f8f

def z134 : W := mkw 0x00208a0850000000 0x0010450428000000 0x20018e00f0000000 0x1000c70078000000

def z135 : W := mkw 0x0202000103026268 0x0101000081813134 0x000000000100e0e0 0x0000000000807070

def z136 : W := mkw 0x707dfebef0000000 0xb83eff5f78000000 0x607ffe1ff0000000 0x303fff0ff8000000

def z137 : W := mkw 0x1a5e36bfc3a36bf8 0x0d2f1b5fe1d1b5fc 0xf6fe7e7fc7e7e7f9 0x7b7f3f3fe3f3f3fc

def z138 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xa6007e00c707e7f8 0x53003f006383f3fc

def z139 : W := mkw 0x75fdfffef0150114 0xbafeffff780a808a 0x75fffffff01f001f 0xbafffffff80f800f

def z140 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0x9b8e01e70e001f01 0xcdc700f387000f80

def z141 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x52700f98f1e0f8fe 0x293807cc78f07c7f

def z142 : W := mkw 0x75cd7566ac151514 0xbae6bab3560a8a8a 0xbf8ff1e7fe1f1f1f 0xdfc7f8f3ff0f8f8f

def z143 : W := mkw 0xd3fffebbdfffebfa 0x69ffff5deffff5fd 0xffffffffffffffff 0xffffffffffffffff

def z144 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x408e7e7f0707e7e0 0x20473f3f8383f3f0

def z145 : W := mkw 0x79ffffffffa01ec0 0xbcffffffffd00f60 0xfbffffffffe01fe1 0xfdfffffffff00ff0

def z146 : W := mkw 0x1bfebfffdfebfffa 0x0dff5fffeff5fffd 0xffffffffffffffff 0xffffffffffffffff

def z147 : W := mkw 0x1200122bc0012378 0x09000915e00091bc 0xf6000e7fc100e7f9 0x7b00073fe08073fc

def z148 : W := mkw 0x25815160a0150114 0x12c0a8b0500a808a 0x3581f1e0f01f001f 0x9ac0f8f0780f800f

def z149 : W := mkw 0x0026ac00034ac000 0x0013560001a56000 0xedfffe000fffe001 0xf6ffff0007fff000

def z150 : W := mkw 0x13de37ffc3036378 0x09ef1bffe181b1bc 0xf7fe7fffc707e7f9 0xfbff3fffe383f3fc

def z151 : W := mkw 0xc1cf64000fdec000 0x60e7b20007ef6000 0x8c8e70000fffe000 0x4647380007fff000

def z152 : W := mkw 0xc1edec000cdc8000 0x60f6f600066e4000 0x69fffe0008f80001 0xb4ffff00047c0000

def z153 : W := mkw 0x0200000000036138 0x010000000001b09c 0x040000000007e018 0x020000000003f00c

def z154 : W := mkw 0x81ca00000fdec000 0x40e5000007ef6000 0xcdfe00000fffe001 0xe6ff000007fff000

def z155 : W := mkw 0x1206240303024240 0x0903120181812120 0x000e000700000000 0x0007000380000000

def z156 : W := mkw 0x0030889010688882 0x0018444808344441 0xed718f8039f8f807 0xf6b8c7c01cfc7c03

def z157 : W := mkw 0x018140000c140000 0x00c0a000060a0000 0x0080700006070000 0x0040380003038000

def z158 : W := mkw 0x0000102080010110 0x0000081040008088 0x24007000c0070018 0x120038006003800c

def z159 : W := mkw 0x820200010fdfe378 0x4101000087eff1bc 0x8e0000000fffe7f8 0x4700000007fff3fc

def z160 : W := mkw 0xc9efec010ffedec0 0x64f7f60087ff6f60 0xeffffe000fffffe1 0xf7ffff0007fffff0

def z161 : W := mkw 0xf1fdfffefcdc8000 0xf8feffff7e6e4000 0x79fffffff8f80001 0xbcfffffffc7c0000

def z162 : W := mkw 0x3606376be303777c 0x1b031bb5f181bbbe 0xf68e7ffff707ffff 0x7b473ffffb83ffff

def z163 : W := mkw 0x0030889010688882 0x0018444808344441 0xdb71819839f818e7 0xedb8c0cc1cfc0c73

def z164 : W := mkw 0x00100298502028aa 0x0008014c28101455 0x00000018000000e0 0x0000000c00000070

def z165 : W := mkw 0x040000000c151514 0x02000000060a8a8a 0x0000000006070700 0x0000000003038380

def z166 : W := mkw 0x61f9c9d430688882 0xb0fce4ea18344441 0x0971818038f81806 0x84b8c0c01c7c0c03

def z167 : W := mkw 0x258141402c141404 0x12c0a0a0160a0a02 0xad81f1803e1f1807 0xd6c0f8c01f0f8c03

def z168 : W := mkw 0xe1ffedd43fdec000 0xf0fff6ea1fef6000 0xedffff803fffe001 0xf6ffffc01ffff000

def z169 : W := mkw 0x79df75f7afa01ec0 0xbcefbafbd7d00f60 0xdbfe71ff0fe01fe1 0xedff38ff87f00ff0

def z170 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0xe4fe7e0007e7e001 0x727f3f0003f3f000

def z171 : W := mkw 0x800200000f964000 0x4001000007cb2000 0x0000000006070000 0x0000000003038000

def z172 : W := mkw 0x1200122bc0012378 0x09000915e00091bc 0x1200007fc00007f8 0x0900003fe00003fc

def z173 : W := mkw 0xc068880000c88000 0x6034440000644000 0x0070000000e00000 0x0038000000700000

def z174 : W := mkw 0x018140000c140000 0x00c0a000060a0000 0x0901800008180000 0x8480c000040c0000

def z175 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x8b7001800fe01fe0 0xc5b800c007f00ff0

def z176 : W := mkw 0x71fdfffef02028aa 0xb8feffff78101455 0x73fffffff00018ff 0xb9fffffff8000c7f

def z177 : W := mkw 0x25877560af175514 0x12c3bab0578baa8a 0xff8fffe0ff1fff1f 0xffc7fff07f8fff8f

def z178 : W := mkw 0x0000102080010110 0x0000081040008088 0x0080706006070700 0x0040383003038380

def z179 : W := mkw 0x0202000103034350 0x010100008181a1a8 0x0000000006070700 0x0000000003038380

def z180 : W := mkw 0x01d801d400200880 0x00ec00ea00100440 0xdbfe01ff09e018e1 0xedff00ff84f00c70

def z181 : W := mkw 0x79fdfffefca01c80 0xbcfeffff7e500e40 0x79fffffff8e01801 0xbcfffffffc700c00

def z182 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0x0970018008e01800 0x84b800c004700c00

def z183 : W := mkw 0x51edfe2ac0000000 0x28f6ff1560000000 0x71fffe7fc0000001 0xb8ffff3fe0000000

def z184 : W := mkw 0x1236ae9b536aeaea 0x091b574da9b57575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z185 : W := mkw 0xd227fe2bc35fe378 0x6913ff15e1aff1bc 0xf68ffe7fc71fe7f9 0x7b47ff3fe38ff3fc

def z186 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0x59fe01ff08e01801 0xacff00ff84700c00

def z187 : W := mkw 0x0000000000000000 0x0000000000000000 0x0901818038181806 0x8480c0c01c0c0c03

def z188 : W := mkw 0x0000000000000000 0x0000000000000000 0x508e007f00000001 0x2847003f80000000

def z189 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0xf6007e18c107e0f9 0x7b003f0c6083f07c

def z190 : W := mkw 0x1010029e50000000 0x8808014f28000000 0x0000001f00000000 0x0000000f80000000

def z191 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0x008e006706000700 0x0047003383000380

def z192 : W := mkw 0x00208a084048a028 0x0010450420245014 0xff718e18c9f8e0f9 0xffb8c70c64fc707c

def z193 : W := mkw 0x41edec000c140000 0x20f6f600060a0000 0xedfffe000e1f0001 0xf6ffff00070f8000

def z194 : W := mkw 0x406cac0000000000 0x2036560000000000 0x407e0e0000000000 0x203f070000000000

def z195 : W := mkw 0x0000000000000000 0x0000000000000000 0x12000180f000181e 0x090000c078000c0f

def z196 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x3181f1e0f6070701 0x98c0f8f07b038380

def z197 : W := mkw 0x0a0200010fa37ff8 0x0501000087d1bffc 0x8e0000000fe7fff8 0x4700000007f3fffc

def z198 : W := mkw 0x880200010ffedec0 0x4401000087ff6f60 0x8e0000000fffffe0 0x4700000007fffff0

def z199 : W := mkw 0x000000000068a8aa 0x0000000000345455 0x0000000001e0e0e0 0x0000000000f07070

def z200 : W := mkw 0x09da00950fa00ac0 0x04ed004a87d00560 0xc9fe001f0fe000e1 0xe4ff000f87f00070

def z201 : W := mkw 0x71fdfffefc001400 0xb8feffff7e000a00 0xfbfffffffe001f01 0xfdffffffff000f80

def z202 : W := mkw 0x259151f0ac351d94 0x12c8a8f8561a8eca 0xfff1f1f8ffff1fff 0xfff8f8fc7fff8fff

def z203 : W := mkw 0x08308bdd5068beea 0x041845eea8345f75 0xff718ffff9f8ffff 0xffb8c7fffcfc7fff

def z204 : W := mkw 0x1226be2bd34be37a 0x09135f15e9a5f1bd 0xf68ffe7ff71fe7ff 0x7b47ff3ffb8ff3ff

def z205 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xfffffffff818181f 0xfffffffffc0c0c0f

def z206 : W := mkw 0xf9fffffffffedec0 0xfcffffffffff6f60 0xffffffffffffffe1 0xfffffffffffffff0

def z207 : W := mkw 0x2ddb41d52fb41ec4 0x16eda0ea97da0f62 0xdbff81ff3ff81fe7 0xedffc0ff9ffc0ff3

def z208 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xff8fffffff1fffff 0xffc7ffffff8fffff

def z209 : W := mkw 0x0002000103000240 0x0001000081800120 0x400e001f010000e0 0x2007000f80800070

def z210 : W := mkw 0x0012009103200ac0 0x0009004881900560 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z211 : W := mkw 0x0000020840002028 0x0000010420001014 0x40000e180100e0e0 0x2000070c00807070

def z212 : W := mkw 0xc1edec000cdec000 0x60f6f600066f6000 0x2d71fe0008ffe000 0x96b8ff00047ff000

def z213 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0xdb7e019f09e018e1 0xedbf00cf84f00c70

def z214 : W := mkw 0x000000000068a8aa 0x0000000000345455 0xbf018180f9f8f8ff 0xdf80c0c07cfc7c7f

def z215 : W := mkw 0xc1efed400fded400 0x60f7f6a007ef6a00 0xffffffe00fffff01 0xfffffff007ffff80

def z216 : W := mkw 0x61f9cbdc70000000 0xb0fce5ee38000000 0x71718f98f0000001 0xb8b8c7cc78000000

def z217 : W := mkw 0x0010009000200880 0x0008004800100440 0x4070001801e000e0 0x2038000c00f00070

def z218 : W := mkw 0x25d951f4ac151514 0x12eca8fa560a8a8a 0xfffff1fffe1f1f1f 0xfffff8ffff0f8f8f

def z219 : W := mkw 0x0000020840000000 0x0000010420000000 0x70000e18c0000001 0x3800070c60000000

def z220 : W := mkw 0x0020880000000000 0x0010440000000000 0x61718e0000000001 0xb0b8c70000000000

def z221 : W := mkw 0xf1fdfffef05ec000 0xf8feffff782f6000 0x75fffffff01fe001 0xbafffffff80ff000

def z222 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x71fffffff1e0e0e1 0xb8fffffff8f07070

def z223 : W := mkw 0x0858009400a00880 0x042c004a00500440 0x0070000000e00000 0x0038000000700000

def z224 : W := mkw 0x1200102380010350 0x09000811c00081a8 0x0000006700000700 0x0000003380000380

def z225 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x1b0181e0f8181f1e 0x8d80c0f07c0c0f8f

def z226 : W := mkw 0x1bde35f78fa35fd0 0x0def1afbc7d1afe8 0xdbfe71ff0fe71fe1 0xedff38ff87f38ff0

def z227 : W := mkw 0x00308a9850000000 0x0018454c28000000 0x71718f98f0000001 0xb8b8c7cc78000000

def z228 : W := mkw 0xc1ffee985fdec000 0x60fff74c2fef6000 0xfdffff98ffffe001 0xfeffffcc7ffff000

def z229 : W := mkw 0x0bda01d50fa37ff8 0x05ed00ea87d1bffc 0xdffe01ff0fe7fff9 0xefff00ff87f3fffc

def z230 : W := mkw 0x27835161af17777c 0x13c1a8b0d78bbbbe 0xbf81f1e0ff1fffff 0xdfc0f8f07f8fffff

def z231 : W := mkw 0x1206362bc36bebfa 0x09031b15e1b5f5fd 0xfe8e7e7fcfffffff 0x7f473f3fe7ffffff

def z232 : W := mkw 0x3185776ae0000000 0x18c2bbb570000000 0x718ffffff0000001 0xb8c7fffff8000000

def z233 : W := mkw 0x71dd75f6a0000000 0xb8eebafb50000000 0x51fe71ff00000001 0xa8ff38ff80000000

def z234 : W := mkw 0xc1ffec901ffec882 0x60fff6480fff6441 0xedffff803ffff807 0xf6ffffc01ffffc03

def z235 : W := mkw 0x1004260a40000000 0x0802130520000000 0x400e0e1f00000000 0x2007070f80000000

def z236 : W := mkw 0x1224be2ad04be13a 0x09125f156825f09d 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z237 : W := mkw 0x0000000000010110 0x0000000000008088 0x8600000006070718 0x430000000303838c

def z238 : W := mkw 0x00208a085068a8aa 0x0010450428345455 0xae018e00f9f8f8fe 0x5700c7007cfc7c7f

def z239 : W := mkw 0x081003dd50203eea 0x040801eea8101f75 0x120001fff0001ffe 0x090000fff8000fff

def z240 : W := mkw 0x0004240000024000 0x0002120000012000 0x24007e000007e000 0x12003f000003f000

def z241 : W := mkw 0x00100298502028aa 0x0008014c28101455 0xbf018198f81818ff 0xdf80c0cc7c0c0c7f

def z242 : W := mkw 0x1004362ac0002028 0x08021b1560001014 0xf68e7e7fc100e0f9 0x7b473f3fe080707c

def z243 : W := mkw 0x0030889000688880 0x0018444800344440 0xff718f9809f8f8e1 0xffb8c7cc04fc7c70

def z244 : W := mkw 0xc1cf64000f964000 0x60e7b20007cb2000 0xad8ff0000e1f0001 0xd6c7f800070f8000

def z245 : W := mkw 0x01a1c8000c5c8000 0x00d0e400062e4000 0xedf1fe000fffe001 0xf6f8ff0007fff000

def z246 : W := mkw 0x7035febaf068a8aa 0xb81aff5d78345455 0xff71ff98f9f8f8ff 0xffb8ffcc7cfc7c7f

def z247 : W := mkw 0x00308a9850000000 0x0018454c28000000 0x40700e1800000000 0x2038070c00000000

def z248 : W := mkw 0xc1effc208fdfc110 0x60f7fe1047efe088 0xfffffe60cfffe719 0xffffff3067fff38c

def z249 : W := mkw 0xd1ffee9e5fdec000 0xe8fff74f2fef6000 0xedfffe1f0fffe001 0xf6ffff0f87fff000

def z250 : W := mkw 0xf1effd66afdec000 0xf8f7feb357ef6000 0xedfffe670fffe001 0xf6ffff3387fff000

def z251 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0xda8e007f0fe01fe1 0x6d47003f87f00ff0

def z252 : W := mkw 0x0000102080010110 0x0000081040008088 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z253 : W := mkw 0x21815160a0000000 0x10c0a8b050000000 0x3181f1e0f0000001 0x98c0f8f078000000

def z254 : W := mkw 0x75cd7566ac151514 0xbae6bab3560a8a8a 0x008e706706070700 0x0047383383038380

def z255 : W := mkw 0x7dffffffffb51fd4 0xbeffffffffda8fea 0xffffffffffff1fff 0xffffffffffff8fff

def z256 : W := mkw 0x0010009000200880 0x0008004800100440 0x0970018008e01800 0x84b800c004700c00

def z257 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x71fffffff6070701 0xb8fffffffb038380

def z258 : W := mkw 0xf1effe2affdec000 0xf8f7ff157fef6000 0xedfffe00ffffe001 0xf6ffff007ffff000

def z259 : W := mkw 0x4078889410000000 0xa03c444a08000000 0x0070000000000000 0x0038000000000000

def z260 : W := mkw 0x7025fe2af0000000 0xb812ff1578000000 0x2001fe00f0000000 0x1000ff0078000000

def z261 : W := mkw 0x1034bebad0000000 0x081a5f5d68000000 0x71fffffff0000001 0xb8fffffff8000000

def z262 : W := mkw 0x000200000f800000 0x0001000007c00000 0x880000000fe00000 0x4400000007f00000

def z263 : W := mkw 0x31d813fef0000000 0x98ec09ff78000000 0x51fe01fff0000001 0xa8ff00fff8000000

def z264 : W := mkw 0x1204342280034110 0x09021a114001a088 0x0000700000070000 0x0000380000038000

def z265 : W := mkw 0xc1ffedd40fdec000 0x60fff6ea07ef6000 0xfdffffff0fffe001 0xfeffffff87fff000

def z266 : W := mkw 0x587eae9f53a00ac0 0xac3f574fa9d00560 0x407e0e1f01e000e0 0x203f070f80f00070

def z267 : W := mkw 0x1226be2bc34be378 0x09135f15e1a5f1bc 0xfffffe7fcfffe7f9 0xffffff3fe7fff3fc

def z268 : W := mkw 0x09da01d50fe8beea 0x04ed00ea87f45f75 0xdffe01ff0ff8ffff 0xefff00ff87fc7fff

def z269 : W := mkw 0x24001160a0011514 0x120008b050008a8a 0xbf0181e0f8181f1f 0xdf80c0f07c0c0f8f

def z270 : W := mkw 0x3000122af0000000 0x9800091578000000 0x00000000f0000000 0x0000000078000000

def z271 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x520e0e7fc100e7f8 0x2907073fe08073fc

def z272 : W := mkw 0x2d835161afb51fd4 0x16c1a8b0d7da8fea 0xbf81f1e0ffff1fff 0xdfc0f8f07fff8fff

def z273 : W := mkw 0x89da01d50ffedec0 0x44ed00ea87ff6f60 0xdffe01ff0fffffe1 0xefff00ff87fffff0

def z274 : W := mkw 0x2dfbdbfdfffdbffe 0x16fdedfefffedfff 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0xe1effd60afdec000 0x70f7feb057ef6000 0xfdffffe0ffffe001 0xfefffff07ffff000

def z276 : W := mkw 0x3fdf77ffefb77ffc 0x1fefbbfff7dbbffe 0xffffffffffffffff 0xffffffffffffffff

def z277 : W := mkw 0x0000020840002028 0x0000010420001014 0xff018f98f918f8ff 0xff80c7cc7c8c7c7f

def z278 : W := mkw 0xd26eae0b43cae268 0x69375705a1e57134 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z279 : W := mkw 0x01c8014400000000 0x00e400a200000000 0x008e006700000000 0x0047003380000000

def z280 : W := mkw 0xc07eae9853eae8aa 0x603f574c29f57455 0xff7f8f98f9f8f8ff 0xffbfc7cc7cfc7c7f

def z281 : W := mkw 0x61c9414420000000 0xb0e4a0a210000000 0x0000000000000000 0x0000000000000000

def z282 : W := mkw 0x0010009000200880 0x0008004800100440 0xdb70019809e018e1 0xedb800cc04f00c70

def z283 : W := mkw 0x75fdfffefc141404 0xbafeffff7e0a0a02 0x79fffffff8181807 0xbcfffffffc0c0c03

def z284 : W := mkw 0x0010009000200880 0x0008004800100440 0xff718198f9f818ff 0xffb8c0cc7cfc0c7f

def z285 : W := mkw 0x65edfd60ac151514 0x32f6feb0560a8a8a 0xffffffe0fe1f1f1f 0xfffffff07f0f8f8f

def z286 : W := mkw 0x1004342280000000 0x08021a1140000000 0x008e706700000000 0x0047383380000000

def z287 : W := mkw 0x2ddb51f5afb51fd4 0x16eda8fad7da8fea 0xdbfe71ff0fe71fe1 0xedff38ff87f38ff0

def z288 : W := mkw 0xe5e9c9402cdc9404 0x72f4e4a0166e4a02 0x0971818038f81806 0x84b8c0c01c7c0c03

def z289 : W := mkw 0x79cf7567af801640 0xbce7bab3d7c00b20 0x008e706706000700 0x0047383383000380

def z290 : W := mkw 0x0000000100000240 0x0000000080000120 0x1200007f000007e0 0x0900003f800003f0

def z291 : W := mkw 0x2dd941d42cb41c84 0x16eca0ea165a0e42 0x0971818038f81806 0x84b8c0c01c7c0c03

def z292 : W := mkw 0x79ffffffff801640 0xbcffffffffc00b20 0x71fffffff6000701 0xb8fffffffb000380

def z293 : W := mkw 0x080200010f801640 0x0401000087c00b20 0x0000000006000700 0x0000000003000380

def z294 : W := mkw 0x1206260b43026268 0x09031305a1813134 0xd28e0e7f0700e7e1 0x6947073f838073f0

def z295 : W := mkw 0x121012bbd0212bfa 0x0908095de81095fd 0x120001fff0001ffe 0x090000fff8000fff

def z296 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x20007e00c0000000 0x10003f0060000000

def z297 : W := mkw 0x800200000ffee8aa 0x4001000007ff7455 0x8e0000000ffff8fe 0x4700000007fffc7f

def z298 : W := mkw 0x71fdfffef0010110 0xb8feffff78008088 0xf7fffffff6070719 0xfbfffffffb03838c

def z299 : W := mkw 0x71fdfffef0688882 0xb8feffff78344441 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z300 : W := mkw 0x80328a985ffee8aa 0x4019454c2fff7455 0xff718f98fffff8ff 0xffb8c7cc7ffffc7f

def z301 : W := mkw 0x081201d503201ec0 0x040900ea81900f60 0xd28e01ff07001fe1 0x694700ff83800ff0

def z302 : W := mkw 0x37b7fffbff7ffffe 0x1bdbfffdffbfffff 0xffffffffffffffff 0xffffffffffffffff

def z303 : W := mkw 0x3787776bef17777c 0x1bc3bbb5f78bbbbe 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z304 : W := mkw 0x1034bebad068a8aa 0x081a5f5d68345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z305 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x40fe7e7f00000000 0x207f3f3f80000000

def z306 : W := mkw 0x241013f8f0213dbe 0x120809fc78109edf 0x120001f8f0001ffe 0x090000fc78000fff

def z307 : W := mkw 0x098201410fa01ec0 0x04c100a087d00f60 0x9b8001e00fe01fe1 0xcdc000f007f00ff0

def z308 : W := mkw 0x000002084068a8aa 0x0000010420345455 0xfe000e18c9f8f8ff 0x7f00070c64fc7c7f

def z309 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0x748e7e7fc007e019 0x3a473f3fe003f00c

def z310 : W := mkw 0x75fdfffefc7dbdbe 0xbafeffff7e3ededf 0xffffffffffffffff 0xffffffffffffffff

def z311 : W := mkw 0x21815160a0000000 0x10c0a8b050000000 0xbf81f1e0f818181f 0xdfc0f8f07c0c0c0f

def z312 : W := mkw 0x7025fe2af0000000 0xb812ff1578000000 0x708ffe7ff0000001 0x3847ff3ff8000000

def z313 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x40fe007f07e007e0 0x207f003f83f003f0

def z314 : W := mkw 0xf5fffffeffdfd514 0xfaffffff7fefea8a 0xffffffffffffff1f 0xffffffffffffff8f

def z315 : W := mkw 0x1202122bc3036378 0x09010915e181b1bc 0x9600007fc707e7f8 0x4b00003fe383f3fc

def z316 : W := mkw 0xdbffffffcffffff8 0x6dffffffe7fffffc 0xffffffffcffffff9 0xffffffffe7fffffc

def z317 : W := mkw 0x24001160a0011514 0x120008b050008a8a 0x0000006000000700 0x0000003000000380

def z318 : W := mkw 0x25b1c9d03c7c9c86 0x12d8e4e81e3e4e43 0x0971818038f81806 0x84b8c0c01c7c0c03

def z319 : W := mkw 0x71fffffeff800000 0xb8ffffff7fc00000 0xf9ffffffffe00001 0xfcfffffffff00000

def z320 : W := mkw 0x0058009400000000 0x002c004a00000000 0x407e001f00000000 0x203f000f80000000

def z321 : W := mkw 0xc87eac9503eacac0 0x643f564a81f56560 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z322 : W := mkw 0x73fffffff3026268 0xb9fffffff9813134 0x71fffffff100e0e1 0xb8fffffff8807070

def z323 : W := mkw 0x01ca00010f800240 0x00e5000087c00120 0xdbfe007f0fe007e1 0xedff003f87f003f0

def z324 : W := mkw 0x003088901068a8aa 0x0018444808345455 0x8f71818039f8f8fe 0xc7b8c0c01cfc7c7f

def z325 : W := mkw 0x1a1637ffc3237ff8 0x0d0b1bffe191bffc 0xf68e7fffc707fff9 0x7b473fffe383fffc

def z326 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xdb700f9809e0f8e1 0xedb807cc04f07c70

def z327 : W := mkw 0x0000000000000000 0x0000000000000000 0xe4000e000100e001 0x7200070000807000

def z328 : W := mkw 0xd1effe2acfdec000 0x68f7ff1567ef6000 0xfdfffe7fcfffe001 0xfeffff3fe7fff000

def z329 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xffff81fffff81fff 0xffffc0fffffc0fff

def z330 : W := mkw 0x65f9d9f4bc151514 0xb2fcecfa5e0a8a8a 0xbff1f1e0fe1f1f1f 0xdff8f8f07f0f8f8f

def z331 : W := mkw 0x0000000000000000 0x0000000000000000 0xd2000018010000e1 0x6900000c00800070

def z332 : W := mkw 0xf1fffffeff964000 0xf8ffffff7fcb2000 0x71fffffff6070001 0xb8fffffffb038000

def z333 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x71718f98f1e0e0e1 0xb8b8c7cc78f07070

def z334 : W := mkw 0x040000000c151514 0x02000000060a8a8a 0xbf018180fe1f1f1f 0xdf80c0c07f0f8f8f

def z335 : W := mkw 0x018140000c140000 0x00c0a000060a0000 0xbf81f180fe1f181f 0xdfc0f8c07f0f8c0f

def z336 : W := mkw 0x20001160a0000000 0x100008b050000000 0x100001e0f0000000 0x080000f078000000

def z337 : W := mkw 0x09fa89d50fe89ec0 0x04fd44ea87f44f60 0xffff8fff0ff8ffe1 0xffffc7ff87fc7ff0

def z338 : W := mkw 0x081001d500201ec0 0x040800ea80100f60 0xdb7001ff09e01fe1 0xedb800ff84f00ff0

def z339 : W := mkw 0x01b08bd85c68bcaa 0x00d845ec2e345e55 0xfff18ff8fff8ffff 0xfff8c7fc7ffc7fff

def z340 : W := mkw 0x0400000000150114 0x02000000000a808a 0x04000000001f001e 0x02000000000f800f

def z341 : W := mkw 0xf1cf7566af964000 0xf8e7bab357cb2000 0x008e706706070000 0x0047383383038000

def z342 : W := mkw 0x02020001036bebfa 0x0101000081b5f5fd 0x8e0000000ffffffe 0x4700000007ffffff

def z343 : W := mkw 0x71edfd66a0000000 0xb8f6feb350000000 0x61fffe6700000001 0xb0ffff3380000000

def z344 : W := mkw 0x24015160a0151514 0x1200a8b0500a8a8a 0x3601f1e0f01f1f1e 0x1b00f8f0780f8f8f

def z345 : W := mkw 0x53effe2bc3036378 0x29f7ff15e181b1bc 0xf7fffe7fc707e7f9 0xfbffff3fe383f3fc

def z346 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0xb6807e60c607e719 0x5b403f306303f38c

def z347 : W := mkw 0x1a06362bcfa37ff8 0x0d031b15e7d1bffc 0xfe8e7e7fcfe7fff9 0x7f473f3fe7f3fffc

def z348 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x40fe7e0007e7e000 0x207f3f0003f3f000

def z349 : W := mkw 0x01da00900fa00880 0x00ed004807d00440 0xdbfe01980fe018e1 0xedff00cc07f00c70

def z350 : W := mkw 0x01cb40000f940000 0x00e5a00007ca0000 0xedfff0000fff0001 0xf6fff80007ff8000

def z351 : W := mkw 0x7225fe2af0036138 0xb912ff157801b09c 0x2401fe00f007e018 0x1200ff007803f00c

def z352 : W := mkw 0x21815160a0000000 0x10c0a8b050000000 0x0080706000000000 0x0040383000000000

def z353 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x640e7e1fc107e0f8 0x32073f0fe083f07c

def z354 : W := mkw 0x0002102183010350 0x00010810c18081a8 0xf68e707fc70707f9 0x7b47383fe38383fc

def z355 : W := mkw 0x1236ae9b536aeaea 0x091b574da9b57575 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z356 : W := mkw 0x507cae9e5068a8aa 0xa83e574f28345455 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z357 : W := mkw 0xd3effe2acfdfe138 0x69f7ff1567eff09c 0xedfffe00cfffe019 0xf6ffff0067fff00c

def z358 : W := mkw 0x1386376bcf037778 0x09c31bb5e781bbbc 0xff8e7fffcf07fff9 0xffc73fffe783fffc

def z359 : W := mkw 0x00001228c0012138 0x000009146000909c 0xf6807e78c707e7f9 0x7b403f3c6383f3fc

def z360 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x318ff1e7f0000001 0x98c7f8f3f8000000

def z361 : W := mkw 0x121636bbd3236bfa 0x090b1b5de991b5fd 0xf68e7ffff707ffff 0x7b473ffffb83ffff

def z362 : W := mkw 0x00100298502028aa 0x0008014c28101455 0xdb700198f9e018ff 0xedb800cc7cf00c7f

def z363 : W := mkw 0x0202102183036378 0x01010810c181b1bc 0xb6807060c707e7f9 0x5b4038306383f3fc

def z364 : W := mkw 0xc9df65d50fb65ec0 0x64efb2ea87db2f60 0xdbfe71ff0fe71fe1 0xedff38ff87f38ff0

def z365 : W := mkw 0xc06fec0003dec000 0x6037f60001ef6000 0x647ffe0001ffe000 0x323fff0000fff000

def z366 : W := mkw 0x0c0200010fb51fd4 0x0601000087da8fea 0x8e0000000fff1ffe 0x4700000007ff8fff

def z367 : W := mkw 0x41e9c80000000000 0x20f4e40000000000 0x0171800000000000 0x80b8c00000000000

def z368 : W := mkw 0x840200000fdfd514 0x4201000007efea8a 0x8e0000000fffff1e 0x4700000007ffff8f

def z369 : W := mkw 0x0000000000000000 0x0000000000000000 0x9b00018008001801 0xcd8000c004000c00

def z370 : W := mkw 0x73cf7567a3034350 0xb9e7bab3d181a1a8 0x008e706706070700 0x0047383383038380

def z371 : W := mkw 0x65f9c9d43c141404 0xb2fce4ea1e0a0a02 0x0971818038181806 0x84b8c0c01c0c0c03

def z372 : W := mkw 0x004a000003800000 0x0025000001c00000 0x407e000001e00000 0x203f000000f00000

def z373 : W := mkw 0x08328a995fe8beea 0x0419454caff45f75 0xff718f98fff8ffff 0xffb8c7cc7ffc7fff

def z374 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x497f8e0009f8e000 0xa4bfc70004fc7000

def z375 : W := mkw 0x59feafdf5fa01ec0 0xacff57efafd00f60 0xdbfe0fff0fe01fe1 0xedff07ff87f00ff0

def z376 : W := mkw 0x73fffffff3034350 0xb9fffffff981a1a8 0x71fffffff6070701 0xb8fffffffb038380

def z377 : W := mkw 0x0010009000000000 0x0008004800000000 0x5170019800000001 0xa8b800cc00000000

def z378 : W := mkw 0x01f88bdc5068a8aa 0x00fc45ee28345455 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z379 : W := mkw 0x1204362bc0012378 0x09021b15e00091bc 0x728e7e7fc00007f9 0x39473f3fe00003fc

def z380 : W := mkw 0x0000000000000000 0x0000000000000000 0x31018180f0000001 0x9880c0c078000000

def z381 : W := mkw 0xc1edec00005ec000 0x60f6f600002f6000 0x65fffe00001fe001 0xb2ffff00000ff000

def z382 : W := mkw 0x01da01d503000240 0x00ed00ea81800120 0xd3fe01ff070007e1 0xe9ff00ff838003f0

def z383 : W := mkw 0x0000102080000000 0x0000081040000000 0x30807060c0000001 0x1840383060000000

def z384 : W := mkw 0x73fdfffff0012378 0xb9fefffff80091bc 0x73fffffff00007f9 0xb9fffffff80003fc

def z385 : W := mkw 0x00309ab8d069a9ba 0x00184d5c6834d4dd 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z386 : W := mkw 0x0020880010488002 0x0010440008244001 0x0001800030180006 0x0000c000180c0003

def z387 : W := mkw 0x09da01d50f801640 0x04ed00ea87c00b20 0x51fe01ff06000701 0xa8ff00ff83000380

def z388 : W := mkw 0x73cf776fe3036378 0xb9e7bbb7f181b1bc 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z389 : W := mkw 0x71fdfffef0488000 0xb8feffff78244000 0xfdfffffff9f8e001 0xfefffffffcfc7000

def z390 : W := mkw 0x1606362bcf17777c 0x0b031b15e78bbbbe 0xfe8e7e7fcf1fffff 0x7f473f3fe78fffff

def z391 : W := mkw 0x0202020943036378 0x01010104a181b1bc 0xf6000e18c707e7f9 0x7b00070c6383f3fc

def z392 : W := mkw 0x30309bfef0000000 0x98184dff78000000 0x71718ffff0000001 0xb8b8c7fff8000000

def z393 : W := mkw 0xc9ffedd40ffedc80 0x64fff6ea07ff6e40 0xedffff800ffff801 0xf6ffffc007fffc00

def z394 : W := mkw 0xd225fe2ac05fe138 0x6912ff15602ff09c 0x2401fe00c01fe018 0x1200ff00600ff00c

def z395 : W := mkw 0x3387776be3036378 0x19c3bbb5f181b1bc 0xf78ffffff707e7f9 0xfbc7fffffb83f3fc

def z396 : W := mkw 0x319153fef0000000 0x98c8a9ff78000000 0x3181f1fff0000001 0x98c0f8fff8000000

def z397 : W := mkw 0x1206260b43026268 0x09031305a1813134 0xe48e7e1f0707e0e1 0x72473f0f8383f070

def z398 : W := mkw 0x24001160ac151514 0x120008b0560a8a8a 0x9e0001e0fe1f1f1e 0x4f0000f07f0f8f8f

def z399 : W := mkw 0x507cbebed0000000 0xa83e5f5f68000000 0x70fe7e7fc0000001 0x387f3f3fe0000000

def z400 : W := mkw 0x5024ae0a50000000 0xa812570528000000 0x00000e0000000000 0x0000070000000000

def z401 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x2d01f180f81f181e 0x9680f8c07c0f8c0f

def z402 : W := mkw 0x0000102080010110 0x0000081040008088 0x12000060c0000718 0x090000306000038c

def z403 : W := mkw 0x259153f8fc353dbe 0x12c8a9fc7e1a9edf 0xbf81f1f8fe1f1fff 0xdfc0f8fc7f0f8fff

def z404 : W := mkw 0x040010208c151514 0x02000810460a8a8a 0xbe807060ce1f1f1f 0x5f403830670f8f8f

def z405 : W := mkw 0x01c8000000000000 0x00e4000000000000 0x41fe000000000001 0xa0ff000000000000

def z406 : W := mkw 0xe5a5fd60ac5fd514 0x72d2feb0562fea8a 0xbf81ffe0fe1fff1f 0xdfc0fff07f0fff8f

def z407 : W := mkw 0x0030889010000000 0x0018444808000000 0x0171818030000000 0x80b8c0c018000000

def z408 : W := mkw 0x0010029850000000 0x0008014c28000000 0x10000198f0000000 0x080000cc78000000

def z409 : W := mkw 0x1bde27df4fa27ee8 0x0def13efa7d13f74 0xdbfe0fff0fe0ffe1 0xedff07ff87f07ff0

def z410 : W := mkw 0x49ffedd50fa01ec0 0x24fff6ea87d00f60 0xfbffffff0fe01fe1 0xfdffffff87f00ff0

def z411 : W := mkw 0x51fdee9e50000000 0xa8fef74f28000000 0x61fffe1f00000001 0xb0ffff0f80000000

def z412 : W := mkw 0x002088000068a8aa 0x0010440000345455 0xef718e0009f8f8ff 0xf7b8c70004fc7c7f

def z413 : W := mkw 0xe5e9d960acdd9514 0x72f4ecb0566eca8a 0xbff1f1e0feff1f1f 0xdff8f8f07f7f8f8f

def z414 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x248e7e67c607e718 0x12473f33e303f38c

def z415 : W := mkw 0x24001020a0010114 0x120008105000808a 0x00000000f000001e 0x000000007800000f

def z416 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x8e8070600e1f1f1e 0x47403830070f8f8f

def z417 : W := mkw 0x121636bbc3236bf8 0x090b1b5de191b5fc 0xfffe7fffcfe7fff9 0xffff3fffe7f3fffc

def z418 : W := mkw 0x09da11f58fa11fd0 0x04ed08fac7d08fe8 0xfffe71ffcfe71ff9 0xffff38ffe7f38ffc

def z419 : W := mkw 0xf1fffffefffee8aa 0xf8ffffff7fff7455 0xfffffffffffff8ff 0xfffffffffffffc7f

def z420 : W := mkw 0x71dd77fef0000000 0xb8eebbff78000000 0x108e71fff0000000 0x084738fff8000000

def z421 : W := mkw 0x1200122bc0012378 0x09000915e00091bc 0xb680707fc60707f9 0x5b40383fe30383fc

def z422 : W := mkw 0x69f9c9d43ca01c80 0xb4fce4ea1e500e40 0x0971818038e01800 0x84b8c0c01c700c00

def z423 : W := mkw 0x085a01d503a01ec0 0x042d00ea81d00f60 0x527e01ff01e01fe0 0x293f00ff80f00ff0

def z424 : W := mkw 0x00100298402028a8 0x0008014c20101454 0xff700f98c9e0f8f9 0xffb807cc64f07c7c

def z425 : W := mkw 0xc025ec00005ec000 0x6012f600002f6000 0xed71fe0009ffe001 0xf6b8ff0004fff000

def z426 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xce700e1809f8f8fe 0x6738070c04fc7c7f

def z427 : W := mkw 0x7425fe2af0150114 0xba12ff15780a808a 0x2401fe00f01f001e 0x1200ff00780f800f

def z428 : W := mkw 0x2421da28f05da13e 0x1210ed14782ed09f 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z429 : W := mkw 0x0001400000140000 0x0000a000000a0000 0x2401f000001f0000 0x1200f800000f8000

def z430 : W := mkw 0x71fdfffef0200880 0xb8feffff78100440 0xfbfffffff9e018e1 0xfdfffffffcf00c70

def z431 : W := mkw 0x0030889010688882 0x0018444808344441 0x0070000000e00000 0x0038000000700000

def z432 : W := mkw 0x1204260a40026028 0x0902130520013014 0x00000e000000e000 0x0000070000007000

def z433 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x64718e18f1f8e0fe 0x3238c70c78fc707f

def z434 : W := mkw 0x71fdfffefc140000 0xb8feffff7e0a0000 0xfdfffffffe1f0001 0xfeffffffff0f8000

def z435 : W := mkw 0x24015020a0150114 0x1200a810500a808a 0xbf01f180f81f181f 0xdf80f8c07c0f8c0f

def z436 : W := mkw 0x41cd640000000000 0x20e6b20000000000 0x008e700000000000 0x0047380000000000

def z437 : W := mkw 0x30001166a0000000 0x980008b350000000 0x0000006700000000 0x0000003380000000

def z438 : W := mkw 0x0020880000488000 0x0010440000244000 0x24018e000018e000 0x1200c700000c7000

def z439 : W := mkw 0xc06eac000fdec000 0x6037560007ef6000 0xcc7e0e000fffe000 0x663f070007fff000

def z440 : W := mkw 0xd3effc238fdfc350 0x69f7fe11c7efe1a8 0xedfffe670fffe701 0xf6ffff3387fff380

def z441 : W := mkw 0x2d9151f5ac351fd4 0x16c8a8fad61a8fea 0xbf81f1fffe1f1fff 0xdfc0f8ffff0f8fff

def z442 : W := mkw 0x09d801d500201ec0 0x04ec00ea80100f60 0x53fe01ff00001fe1 0xa9ff00ff80000ff0

def z443 : W := mkw 0xc1cf64000f964000 0x60e7b20007cb2000 0xe48e7e000707e001 0x72473f000383f000

def z444 : W := mkw 0x2181414020000000 0x10c0a0a010000000 0x0101818030000000 0x8080c0c018000000

def z445 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0xed7f8e0009f8e001 0xf6bfc70004fc7000

def z446 : W := mkw 0x71edfe2af0000000 0xb8f6ff1578000000 0x61fffe00f0000001 0xb0ffff0078000000

def z447 : W := mkw 0xf7efff6befdff77c 0x7bf7ffb5f7effbbe 0xffffffffffffffff 0xffffffffffffffff

def z448 : W := mkw 0x11dc37fec0000000 0x08ee1bff60000000 0x71fe7fffc0000001 0xb8ff3fffe0000000

def z449 : W := mkw 0xf025fe2af05ec000 0xf812ff15782f6000 0x2401fe00f01fe000 0x1200ff00780ff000

def z450 : W := mkw 0x41efec0003024000 0x20f7f60001812000 0xe5fffe000707e001 0xf2ffff000383f000

def z451 : W := mkw 0x0020880000488000 0x0010440000244000 0x40700e0001e0e000 0x2038070000f07000

def z452 : W := mkw 0x0000000000000000 0x0000000000000000 0x8e0000000818181e 0x47000000040c0c0f

def z453 : W := mkw 0xe5cf7560af975514 0x72e7bab057cbaa8a 0xbf8ff1e0fe1f1f1f 0xdfc7f8f07f0f8f8f

def z454 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x2d718f80f8f8f81e 0x96b8c7c07c7c7c0f

def z455 : W := mkw 0x2401400020140004 0x1200a000100a0002 0x0001800030180006 0x0000c000180c0003

def z456 : W := mkw 0x7227fe2bf3036378 0xb913ff15f981b1bc 0xf68ffe7ff707e7f9 0x7b47ff3ffb83f3fc

def z457 : W := mkw 0x019001d00c201c80 0x00c800e806100e40 0xdbf001f80fe01fe1 0xedf800fc07f00ff0

def z458 : W := mkw 0x0006240003024000 0x0003120001812000 0x400e0e000100e000 0x2007070000807000

def z459 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x1b718198f8f818fe 0x8db8c0cc7c7c0c7f

def z460 : W := mkw 0x09db41d50fb41ec0 0x04eda0ea87da0f60 0xfffff1ff0fff1fe1 0xfffff8ff87ff8ff0

def z461 : W := mkw 0x79ffffffffe8beea 0xbcfffffffff45f75 0xfffffffffff8ffff 0xfffffffffffc7fff

def z462 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xad81f0600e1f0701 0xd6c0f830070f8380

def z463 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z464 : W := mkw 0x081201d50fa01ec0 0x040900ea87d00f60 0x9a0001ff0fe01fe0 0x4d0000ff87f00ff0

def z465 : W := mkw 0x0000000000000000 0x0000000000000000 0x24018000f018001e 0x1200c000780c000f

def z466 : W := mkw 0xc027ec000fdec000 0x6013f60007ef6000 0xac01fe000fffe000 0x5600ff0007fff000

def z467 : W := mkw 0x41fdee9850000000 0x20fef74c28000000 0x71ffff98f0000001 0xb8ffffcc78000000

def z468 : W := mkw 0x09da01d503a00ac0 0x04ed00ea81d00560 0x51fe01ff01e000e1 0xa8ff00ff80f00070

def z469 : W := mkw 0x001002985068a8aa 0x0008014c28345455 0x9e000198f9f8f8fe 0x4f0000cc7cfc7c7f

def z470 : W := mkw 0xc1c940000c940000 0x60e4a000064a0000 0x0000000000000000 0x0000000000000000

def z471 : W := mkw 0x802288000fdec000 0x4011440007ef6000 0xed718e000fffe001 0xf6b8c70007fff000

def z472 : W := mkw 0xc1a5ec000c5ec000 0x60d2f600062f6000 0xad81fe000e1fe001 0xd6c0ff00070ff000

def z473 : W := mkw 0x25cb5160af951514 0x12e5a8b057ca8a8a 0xfffff1e0ffff1f1f 0xfffff8f07fff8f8f

def z474 : W := mkw 0x1236bebbd3036378 0x091b5f5de981b1bc 0xf7fffffff707e7f9 0xfbfffffffb83f3fc

def z475 : W := mkw 0x24015020a0150114 0x1200a810500a808a 0x0000700000070000 0x0000380000038000

def z476 : W := mkw 0xc1efec010fdec240 0x60f7f60087ef6120 0xfffffe7f0fffe7e1 0xffffff3f87fff3f0

def z477 : W := mkw 0x000000000c001400 0x0000000006000a00 0x8a0000000e001f00 0x4500000007000f80

def z478 : W := mkw 0x0030889010688882 0x0018444808344441 0xbf718180f8f8181f 0xdfb8c0c07c7c0c0f

def z479 : W := mkw 0x084a000503800240 0x0425000281c00120 0x000e000700000000 0x0007000380000000

def z480 : W := mkw 0x081200910fa01ec0 0x0409004887d00f60 0xdb7001980fe01fe1 0xedb800cc07f00ff0

def z481 : W := mkw 0x080000000ca01c80 0x0400000006500e40 0x0800000008e01800 0x0400000004700c00

def z482 : W := mkw 0x7025fe2af048a02a 0xb812ff1578245015 0x2401fe00f018e01e 0x1200ff00780c700f

def z483 : W := mkw 0xc04e240003824000 0x6027120001c12000 0x000e000000000000 0x0007000000000000

def z484 : W := mkw 0x20015020a0000000 0x1000a81050000000 0x2001f000f0000000 0x1000f80078000000

def z485 : W := mkw 0x258141402c151514 0x12c0a0a0160a8a8a 0x8f0181803e1f1f1e 0xc780c0c01f0f8f8f

def z486 : W := mkw 0xd26ebe2bc3cbe378 0x69375f15e1e5f1bc 0xf6fe7e7fc7e7e7f9 0x7b7f3f3fe3f3f3fc

def z487 : W := mkw 0x099001d50c201ec0 0x04c800ea86100f60 0x9b8001ff0e001fe1 0xcdc000ff87000ff0

def z488 : W := mkw 0xc1efee084fdee028 0x60f7f70427ef7014 0xfffffe18cfffe0f9 0xffffff0c67fff07c

def z489 : W := mkw 0xe5fffff8fffffdbe 0x72fffffc7ffffedf 0xfffffff8ffffffff 0xfffffffc7fffffff

def z490 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xed718e1809f8e0e1 0xf6b8c70c04fc7070

def z491 : W := mkw 0xd3cf74238f974350 0x69e7ba11c7cba1a8 0x008e706706070700 0x0047383383038380

def z492 : W := mkw 0xc5efec000fdfd514 0x62f7f60007efea8a 0xeffffe000fffff1f 0xf7ffff0007ffff8f

def z493 : W := mkw 0x09fa89d51fe89ec2 0x04fd44ea8ff44f61 0xdbff81ff3ff81fe7 0xedffc0ff9ffc0ff3

def z494 : W := mkw 0xc1efec000ffee8aa 0x60f7f60007ff7455 0xeffffe000ffff8ff 0xf7ffff0007fffc7f

def z495 : W := mkw 0x12309abbd069abfa 0x09184d5de834d5fd 0xff718ffff9f8ffff 0xffb8c7fffcfc7fff

def z496 : W := mkw 0xedfffdf5afffdfd4 0x76fffefad7ffefea 0xffffffffffffffff 0xffffffffffffffff

def z497 : W := mkw 0x1200020b40002268 0x09000105a0001134 0x0000001f000000e0 0x0000000f80000070

def z498 : W := mkw 0xc3efec010fdfe378 0x61f7f60087eff1bc 0xeffffe000fffe7f9 0xf7ffff0007fff3fc

def z499 : W := mkw 0x71fffffef3024000 0xb8ffffff79812000 0xf5fffffff707e001 0xfafffffffb83f000

def z500 : W := mkw 0xc9fbc9d50ffc9ec0 0x64fde4ea87fe4f60 0xdbff81ff0ff81fe1 0xedffc0ff87fc0ff0

def z501 : W := mkw 0x321013fff0012378 0x990809fff80091bc 0x120001fff00007f8 0x090000fff80003fc

def z502 : W := mkw 0x7bffffffffa37ff8 0xbdffffffffd1bffc 0xffffffffffe7fff9 0xfffffffffff3fffc

def z503 : W := mkw 0x018764000f164000 0x00c3b200078b2000 0xed8ffe000f1fe001 0xf6c7ff00078ff000

def z504 : W := mkw 0x01b1ca985c7ca8aa 0x00d8e54c2e3e5455 0xfff1ff98fffff8ff 0xfff8ffcc7ffffc7f

def z505 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x128e707fc60707f8 0x0947383fe30383fc

def z506 : W := mkw 0x04308a985c7dbdbe 0x0218454c2e3ededf 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z507 : W := mkw 0x71fdefde70000000 0xb8fef7ef38000000 0x417f8f9f30000000 0xa0bfc7cf98000000

def z508 : W := mkw 0x0000020840002028 0x0000010420001014 0x24000e00c000e018 0x120007006000700c

def z509 : W := mkw 0x00208a085048a02a 0x0010450428245015 0x00000e000000e000 0x0000070000007000

def z510 : W := mkw 0x0006342083034110 0x00031a104181a088 0xf68e7e60c707e719 0x7b473f306383f38c

def z511 : W := mkw 0x09d801d50ca01ec0 0x04ec00ea86500f60 0x1b7001ff08e01fe0 0x8db800ff84700ff0

def z512 : W := mkw 0x01ca00000f800000 0x00e5000007c00000 0x008e000006000000 0x0047000003000000

def z513 : W := mkw 0x71edff6ef0000000 0xb8f6ffb778000000 0x208ffe67f0000000 0x1047ff33f8000000

def z514 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x0981f1e03e1f1f06 0x84c0f8f01f0f8f83

def z515 : W := mkw 0x3605762ae017613c 0x1b02bb15700bb09e 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z516 : W := mkw 0x0206240103036378 0x010312008181b1bc 0xe68e7e000707e7f9 0x73473f000383f3fc

def z517 : W := mkw 0xc1e9c8000cdc8000 0x60f4e400066e4000 0xed718e0009f8e001 0xf6b8c70004fc7000

def z518 : W := mkw 0x0000000000000000 0x0000000000000000 0xad01800008180001 0xd680c000040c0000

def z519 : W := mkw 0x1bce35678f835750 0x0de71ab3c7c1aba8 0x008e706706070700 0x0047383383038380

def z520 : W := mkw 0x018000000c000000 0x00c0000006000000 0x898000000e000001 0xc4c0000007000000

def z521 : W := mkw 0x0000000000000000 0x0000000000000000 0xa480700006070001 0x5240380003038000

def z522 : W := mkw 0x018150208c150110 0x00c0a810460a8088 0xbf81f060ce1f0719 0xdfc0f830670f838c

def z523 : W := mkw 0x0004240000000000 0x0002120000000000 0x608e7e0000000001 0x30473f0000000000

def z524 : W := mkw 0x00208a085048a02a 0x0010450428245015 0xf6018e18f118e0ff 0x7b00c70c788c707f

def z525 : W := mkw 0xc9ffefdd5ffefeea 0x64fff7eeafff7f75 0xffffffffffffffff 0xffffffffffffffff

def z526 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x497e019f09e018e0 0xa4bf00cf84f00c70

def z527 : W := mkw 0x25a1d960ac5d9514 0x12d0ecb0562eca8a 0xfff1ffe0ffffff1f 0xfff8fff07fffff8f

def z528 : W := mkw 0xe5effc20afdfc114 0x72f7fe1057efe08a 0xedfffe00ffffe01f 0xf6ffff007ffff00f

def z529 : W := mkw 0x001000900068a8aa 0x0008004800345455 0xdf70019809f8f8ff 0xefb800cc04fc7c7f

def z530 : W := mkw 0x09f889d41ce89c82 0x04fc44ea0e744e41 0x0971818038f81806 0x84b8c0c01c7c0c03

def z531 : W := mkw 0x000002085000202a 0x0000010428001015 0x00000000f000001e 0x000000007800000f

def z532 : W := mkw 0x69fbc9d53fa01ec0 0xb4fde4ea9fd00f60 0xdbff81ff3fe01fe1 0xedffc0ff9ff00ff0

def z533 : W := mkw 0xd07eae9e53cac000 0xe83f574f29e56000 0x407e0e1f01e0e000 0x203f070f80f07000

def z534 : W := mkw 0x1000122ac0000000 0x0800091560000000 0x1000007fc0000000 0x0800003fe0000000

def z535 : W := mkw 0x1236bebbd36bebfa 0x091b5f5de9b5f5fd 0xf6fe7e7fc7e7e7f9 0x7b7f3f3fe3f3f3fc

def z536 : W := mkw 0x00308a9850002028 0x0018454c28001014 0xf7718f98f100e0f9 0xfbb8c7cc7880707c

def z537 : W := mkw 0x01c800000c800000 0x00e4000006400000 0x0970000008e00000 0x84b8000004700000

def z538 : W := mkw 0x0010009000200880 0x0008004800100440 0x12000198000018e0 0x090000cc00000c70

def z539 : W := mkw 0x1234bebad06be9ba 0x091a5f5d6835f4dd 0xff71ff98f9fff8ff 0xffb8ffcc7cfffc7f

def z540 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x2481f060f61f071e 0x1240f8307b0f838f

def z541 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x09fe01e70ee01f00 0x84ff00f387700f80

def z542 : W := mkw 0x527ebebfd3036378 0xa93f5f5fe981b1bc 0xf6fe7e7fc707e7f9 0x7b7f3f3fe383f3fc

def z543 : W := mkw 0x1206362bc3026268 0x09031b15e1813134 0x708e7e7fc100e0e1 0x38473f3fe0807070

def z544 : W := mkw 0x09fa8bdd5fe8beea 0x04fd45eeaff45f75 0xdbfe0fff0fe0ffe1 0xedff07ff87f07ff0

def z545 : W := mkw 0x00208a085048a02a 0x0010450428245015 0xbf018f80f818f81f 0xdf80c7c07c0c7c0f

def z546 : W := mkw 0xf1fffffef3cac000 0xf8ffffff79e56000 0x71fffffff1e0e001 0xb8fffffff8f07000

def z547 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x128e01ff06001fe0 0x094700ff83000ff0

def z548 : W := mkw 0x1206362ac3036138 0x09031b156181b09c 0xe48e7e00c707e019 0x72473f006383f00c

def z549 : W := mkw 0x3781536bec15377c 0x1bc0a9b5f60a9bbe 0xbf81f1fffe1f1fff 0xdfc0f8ffff0f8fff

def z550 : W := mkw 0x2c1011f5a0211fd4 0x160808fad0108fea 0x120001fff0001ffe 0x090000fff8000fff

def z551 : W := mkw 0x00328a995368aaea 0x0019454ca9b45575 0xffff8ffffff8ffff 0xffffc7fffffc7fff

def z552 : W := mkw 0xc035ee98507ee8aa 0x601af74c283f7455 0xff71ff98f9fff8ff 0xffb8ffcc7cfffc7f

def z553 : W := mkw 0x21815160ac140000 0x10c0a8b0560a0000 0xbd81f1e0fe1f0001 0xdec0f8f07f0f8000

def z554 : W := mkw 0x09da03dd4fa03ee8 0x04ed01eea7d01f74 0xfffe0fffcfe0fff9 0xffff07ffe7f07ffc

def z555 : W := mkw 0x018011608c011510 0x00c008b046008a88 0xbf8071e0ce071f19 0xdfc038f067038f8c

def z556 : W := mkw 0x09f88bdc5ce8bcaa 0x04fc45ee2e745e55 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z557 : W := mkw 0x1006362ac3024000 0x08031b1561812000 0xf48e7e7fc707e001 0x7a473f3fe383f000

def z558 : W := mkw 0x01ea88000fc88000 0x00f5440007e44000 0xedff8e000ff8e001 0xf6ffc70007fc7000

def z559 : W := mkw 0xc1efee085fdee02a 0x60f7f7042fef7015 0xedfffe00ffffe01f 0xf6ffff007ffff00f

def z560 : W := mkw 0x0010009010200882 0x0008004808100441 0x0000018030001806 0x000000c018000c03

def z561 : W := mkw 0xd3cf762bcf976378 0x69e7bb15e7cbb1bc 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z562 : W := mkw 0x21815160a0010110 0x10c0a8b050008088 0xb781f1e0f6070719 0xdbc0f8f07b03838c

def z563 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xf6700e18c1e0e0f9 0x7b38070c60f0707c

def z564 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x09fff0000eff0000 0x84fff800077f8000

def z565 : W := mkw 0xa5835160afdfd514 0x52c1a8b057efea8a 0xbf81f1e0ffffff1f 0xdfc0f8f07fffff8f

def z566 : W := mkw 0x61edfd60a0000000 0x30f6feb050000000 0x71ffffe0f0000001 0xb8fffff078000000

def z567 : W := mkw 0x321637fff3036378 0x990b1bfff981b1bc 0xf68e7ffff707e7f9 0x7b473ffffb83f3fc

def z568 : W := mkw 0x0800014500001640 0x040000a280000b20 0x0000006700000700 0x0000003380000380

def z569 : W := mkw 0x381013fff0201ec0 0x9c0809fff8100f60 0x120001fff0001fe0 0x090000fff8000ff0

def z570 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x0170018000000000 0x80b800c000000000

def z571 : W := mkw 0x0020880000488000 0x0010440000244000 0xff718f80f9f8f81f 0xffb8c7c07cfc7c0f

def z572 : W := mkw 0x24015020a0150114 0x1200a810500a808a 0xb681f060f61f071f 0x5b40f8307b0f838f

def z573 : W := mkw 0x51fcafde50000000 0xa8fe57ef28000000 0x51fe0fff00000001 0xa8ff07ff80000000

def z574 : W := mkw 0x0000020840002028 0x0000010420001014 0x12000018c00000f8 0x0900000c6000007c

def z575 : W := mkw 0x800624000fdec000 0x4003120007ef6000 0xec8e7e000fffe001 0x76473f0007fff000

def z576 : W := mkw 0x70057422a0000000 0xb802ba1150000000 0x0000700000000000 0x0000380000000000

def z577 : W := mkw 0x0002000103000240 0x0001000081800120 0x008e006706000700 0x0047003383000380

def z578 : W := mkw 0x75a5ff6afc151514 0xbad2ffb57e0a8a8a 0xbf81ffe0fe1f1f1f 0xdfc0fff07f0f8f8f

def z579 : W := mkw 0x61f9cbdc7068a8aa 0xb0fce5ee38345455 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z580 : W := mkw 0x25815160ac141404 0x12c0a8b0560a0a02 0x3981f1e0f8181807 0x9cc0f8f07c0c0c03

def z581 : W := mkw 0xc027ec00035ec000 0x6013f60001af6000 0xe48ffe00071fe001 0x7247ff00038ff000

def z582 : W := mkw 0x3785776aec17753c 0x1bc2bbb5760bba9e 0xbf81ffe0fe1fff1f 0xdfc0fff07f0fff8f

def z583 : W := mkw 0x018201410f001640 0x00c100a087800b20 0xdb8e01ff0f001fe1 0xedc700ff87800ff0

def z584 : W := mkw 0x0000000000000000 0x0000000000000000 0xb6000000c0000019 0x5b0000006000000c

def z585 : W := mkw 0x081001d400201c80 0x040800ea00100e40 0x0000018000001800 0x000000c000000c00

def z586 : W := mkw 0x24015020ac151514 0x1200a810560a8a8a 0xae01f000fe1f1f1e 0x5700f8007f0f8f8f

def z587 : W := mkw 0x507cae9e5068a8aa 0xa83e574f28345455 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z588 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0xd28e007f070007e1 0x6947003f838003f0

def z589 : W := mkw 0xc1ffee985ffee8aa 0x60fff74c2fff7455 0xedfffe180fffe0e1 0xf6ffff0c07fff070

def z590 : W := mkw 0x001001d400000000 0x000800ea00000000 0x100001ff00000000 0x080000ff80000000

def z591 : W := mkw 0x018141400c141400 0x00c0a0a0060a0a00 0xbf81f1e00e1f1f01 0xdfc0f8f0070f8f80

def z592 : W := mkw 0x71f9dbfef0000000 0xb8fcedff78000000 0x117181fff0000000 0x88b8c0fff8000000

def z593 : W := mkw 0x41fdedd400000000 0x20fef6ea00000000 0x71ffffff00000001 0xb8ffffff80000000

def z594 : W := mkw 0x2dcb5165af951754 0x16e5a8b2d7ca8baa 0x008e706706070700 0x0047383383038380

def z595 : W := mkw 0x1202122bc3012378 0x09010915e18091bc 0xd28e007fc70007f9 0x6947003fe38003fc

def z596 : W := mkw 0x800000000cdc8000 0x40000000066e4000 0x0800000008f80000 0x04000000047c0000

def z597 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x2171ff80f0000000 0x90b8ffc078000000

def z598 : W := mkw 0x0000000000002028 0x0000000000001014 0x860000000100e0f8 0x430000000080707c

def z599 : W := mkw 0xe425fc20a05fc114 0x7212fe10502fe08a 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z600 : W := mkw 0x0000000000000000 0x0000000000000000 0xc970000009e00001 0xe4b8000004f00000

def z601 : W := mkw 0x4025ec0000000000 0x2012f60000000000 0x2001fe0000000000 0x1000ff0000000000

def z602 : W := mkw 0x25815020ac150114 0x12c0a810560a808a 0xad81f000fe1f001f 0xd6c0f8007f0f800f

def z603 : W := mkw 0x00308a98502028aa 0x0018454c28101455 0x73718f98f00018ff 0xb9b8c7cc78000c7f

def z604 : W := mkw 0x25815160a0011514 0x12c0a8b050008a8a 0x3381f1e0f0001f1f 0x99c0f8f078000f8f

def z605 : W := mkw 0x1206342383036378 0x09031a11c181b1bc 0x868e70670707e7f8 0x434738338383f3fc

def z606 : W := mkw 0x3607762be317637c 0x1b03bb15f18bb1be 0xf68ffe7ff71fe7ff 0x7b47ff3ffb8ff3ff

def z607 : W := mkw 0x087a8a9d53e8aaea 0x043d454ea9f45575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z608 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xd68e007f0707e7f9 0x6b47003f8383f3fc

def z609 : W := mkw 0x79fdfffff0201ec0 0xbcfefffff8100f60 0x73fffffff0001fe1 0xb9fffffff8000ff0

def z610 : W := mkw 0x25b1cbd87c7cbcae 0x12d8e5ec3e3e5e57 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z611 : W := mkw 0x2400014020001404 0x120000a010000a02 0x0000018030001806 0x000000c018000c03

def z612 : W := mkw 0x7035febaf0000000 0xb81aff5d78000000 0x7171ff98f0000001 0xb8b8ffcc78000000

def z613 : W := mkw 0x258141402c141404 0x12c0a0a0160a0a02 0x0000000000000000 0x0000000000000000

def z614 : W := mkw 0x00100298502028aa 0x0008014c28101455 0xf6000f98f100f8ff 0x7b0007cc78807c7f

def z615 : W := mkw 0x0dda01d50fb51fd4 0x06ed00ea87da8fea 0xdffe01ff0fff1fff 0xefff00ff87ff8fff

def z616 : W := mkw 0x0036ae98536ae8aa 0x001b574c29b57455 0xffffff98fffff8ff 0xffffffcc7ffffc7f

def z617 : W := mkw 0x0002000003000000 0x0001000001800000 0xc08e000007000001 0x6047000003800000

def z618 : W := mkw 0xc1e9c8000cdc8000 0x60f4e400066e4000 0xadf1f0000eff0001 0xd6f8f800077f8000

def z619 : W := mkw 0x000000000c140000 0x00000000060a0000 0x8c0000000e1f0000 0x46000000070f8000

def z620 : W := mkw 0x00308a985048a02a 0x0018454c28245015 0x75718f98f018e01f 0xbab8c7cc780c700f

def z621 : W := mkw 0x29db51f5afa01ec0 0x14eda8fad7d00f60 0xfbfff1ffffe01fe1 0xfdfff8fffff00ff0

def z622 : W := mkw 0xe1f9c9d43cdc8000 0xf0fce4ea1e6e4000 0x0971818038f80000 0x84b8c0c01c7c0000

def z623 : W := mkw 0xe5effd60afdfd514 0x72f7feb057efea8a 0xedfffe600fffe701 0xf6ffff3007fff380

def z624 : W := mkw 0x0006240003024000 0x0003120001812000 0x008e700006070000 0x0047380003038000

def z625 : W := mkw 0x24309bf8f069bdbe 0x12184dfc7834dedf 0xff718ff8f9f8ffff 0xffb8c7fc7cfc7fff

def z626 : W := mkw 0xc025ee08505ee02a 0x6012f704282f7015 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z627 : W := mkw 0x707cbffef0000000 0xb83e5fff78000000 0x507e0ffff0000000 0x283f07fff8000000

def z628 : W := mkw 0x37877563af175754 0x1bc3bab1d78babaa 0x008e706706070700 0x0047383383038380

def z629 : W := mkw 0x1206362bc3034350 0x09031b15e181a1a8 0x708e7e7fc6070701 0x38473f3fe3038380

def z630 : W := mkw 0x359153fefc151514 0x9ac8a9ff7e0a8a8a 0xbf81f1fffe1f1f1f 0xdfc0f8ffff0f8f8f

def z631 : W := mkw 0x00308a9850200880 0x0018454c28100440 0xfb718f98f9e018e1 0xfdb8c7cc7cf00c70

def z632 : W := mkw 0xd3efee0b4fdee268 0x69f7f705a7ef7134 0xedfffe1f0fffe0e1 0xf6ffff0f87fff070

def z633 : W := mkw 0x61f9c9d430000000 0xb0fce4ea18000000 0x51ff81ff30000001 0xa8ffc0ff98000000

def z634 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0xdb70019809e018e1 0xedb800cc04f00c70

def z635 : W := mkw 0x00308a9850488000 0x0018454c28244000 0xfd718f98f9f8e001 0xfeb8c7cc7cfc7000

def z636 : W := mkw 0x258141402c141404 0x12c0a0a0160a0a02 0xbf018180f818181f 0xdf80c0c07c0c0c0f

def z637 : W := mkw 0x21b1dbf8f0000000 0x10d8edfc78000000 0x71f1fff8f0000001 0xb8f8fffc78000000

def z638 : W := mkw 0x2dda11f5afa11fd4 0x16ed08fad7d08fea 0xdbfe01ffffe01fff 0xedff00fffff00fff

def z639 : W := mkw 0x9206362bcfdfe378 0x49031b15e7eff1bc 0xfe8e7e7fcfffe7f9 0x7f473f3fe7fff3fc

def z640 : W := mkw 0x2dcb5165af951754 0x16e5a8b2d7ca8baa 0xbf8ff1e7fe1f1f1f 0xdfc7f8f3ff0f8f8f

def z641 : W := mkw 0x1bda13ffcfa13ff8 0x0ded09ffe7d09ffc 0xdbfe01ffcfe01ff9 0xedff00ffe7f00ffc

def z642 : W := mkw 0x058140000c151514 0x02c0a000060a8a8a 0xaf81f0000e1f1f1f 0xd7c0f800070f8f8f

def z643 : W := mkw 0xc1f9c8901cfc8882 0x60fce4480e7e4441 0x0971818038f81806 0x84b8c0c01c7c0c03

def z644 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0xc9fe00670fe00701 0xe4ff003387f00380

def z645 : W := mkw 0x21b1dbf8f068a8aa 0x10d8edfc78345455 0xfff1fff8f9f8f8ff 0xfff8fffc7cfc7c7f

def z646 : W := mkw 0x25a1db68fc5db53e 0x12d0edb47e2eda9f 0xbf81ffe0fe1fff1f 0xdfc0fff07f0fff8f

def z647 : W := mkw 0xc07eae9853eae8aa 0x603f574c29f57455 0x407e0e1801e0e0e0 0x203f070c00f07070

def z648 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0x9bf001e00ee01f01 0xcdf800f007700f80

def z649 : W := mkw 0xc024ac00004ac000 0x6012560000256000 0x00000e000000e000 0x0000070000007000

def z650 : W := mkw 0xe5cf7560af975514 0x72e7bab057cbaa8a 0x008e706006070700 0x0047383003038380

def z651 : W := mkw 0x0800000100201ec0 0x0400000080100f60 0x0200000000001fe0 0x0100000000000ff0

def z652 : W := mkw 0x39da13ffffa01ec0 0x9ced09ffffd00f60 0xdbfe01ffffe01fe1 0xedff00fffff00ff0

def z653 : W := mkw 0x018001400c001400 0x00c000a006000a00 0x0080006006000700 0x0040003003000380

def z654 : W := mkw 0x00308a9850688882 0x0018454c28344441 0x79718f98f8f81807 0xbcb8c7cc7c7c0c03

def z655 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0xe48e7e670707e701 0x72473f338383f380

def z656 : W := mkw 0x1a5e269f43a26ae8 0x0d2f134fa1d13574 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z657 : W := mkw 0x000000000048a02a 0x0000000000245015 0x040000000018e01e 0x02000000000c700f

def z658 : W := mkw 0xc9ffec950ffecac0 0x64fff64a87ff6560 0xedfffe1f0fffe0e1 0xf6ffff0f87fff070

def z659 : W := mkw 0x0000000000000000 0x0000000000000000 0x9280006006000701 0x4940003003000380

def z660 : W := mkw 0x058001400c151514 0x02c000a0060a8a8a 0x9f8001e00e1f1f1f 0xcfc000f0070f8f8f

def z661 : W := mkw 0x0006260843026028 0x0003130421813014 0xf68e7e18c707e0f9 0x7b473f0c6383f07c

def z662 : W := mkw 0x37877563af175754 0x1bc3bab1d78babaa 0xbf8ff1e7fe1f1f1f 0xdfc7f8f3ff0f8f8f

def z663 : W := mkw 0x09da03dd5fa03eea 0x04ed01eeafd01f75 0xdbfe01ffffe01fff 0xedff00fffff00fff

def z664 : W := mkw 0x258141402c141404 0x12c0a0a0160a0a02 0x9b8181e03e181f07 0xcdc0c0f01f0c0f83

def z665 : W := mkw 0x61f9d9f4b0000000 0xb0fcecfa58000000 0x31f1f1e0f0000001 0x98f8f8f078000000

def z666 : W := mkw 0x09da01d40fa01c80 0x04ed00ea07d00e40 0xc9fe01800fe01801 0xe4ff00c007f00c00

def z667 : W := mkw 0xc021c800005c8000 0x6010e400002e4000 0x0001800000180000 0x0000c000000c0000

def z668 : W := mkw 0x1204362bc0036378 0x09021b15e001b1bc 0x36007e7fc007e7f8 0x1b003f3fe003f3fc

def z669 : W := mkw 0x0020880000488000 0x0010440000244000 0x0971800008f80000 0x84b8c000047c0000

def z670 : W := mkw 0x0000000000488000 0x0000000000244000 0x8c00000009f8e000 0x4600000004fc7000

def z671 : W := mkw 0x040000000c141404 0x02000000060a0a02 0x0800000008181806 0x04000000040c0c03

def z672 : W := mkw 0x79fffffff3a00ac0 0xbcfffffff9d00560 0x71fffffff1e000e1 0xb8fffffff8f00070

def z673 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x36018f98f018f8fe 0x1b00c7cc780c7c7f

def z674 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x9b8071e00e071f01 0xcdc038f007038f80

def z675 : W := mkw 0xc1efec000f964000 0x60f7f60007cb2000 0x61fffe0006070001 0xb0ffff0003038000

def z676 : W := mkw 0x0181400000000000 0x00c0a00000000000 0x2181f00000000001 0x90c0f80000000000

def z677 : W := mkw 0x0000014000001400 0x000000a000000a00 0x120001e000001f00 0x090000f000000f80

def z678 : W := mkw 0x21815160ac001400 0x10c0a8b056000a00 0xbb81f1e0fe001f01 0xddc0f8f07f000f80

def z679 : W := mkw 0x085a00950fa01ec0 0x042d004a87d00f60 0xca7e001f0fe01fe0 0x653f000f87f00ff0

def z680 : W := mkw 0x41fdee985068a8aa 0x20fef74c28345455 0xffffff98f9f8f8ff 0xffffffcc7cfc7c7f

def z681 : W := mkw 0x30309bfef068a8aa 0x98184dff78345455 0xff718ffff9f8f8ff 0xffb8c7fffcfc7c7f

def z682 : W := mkw 0x71fffffff3000240 0xb8fffffff9800120 0xf3fffffff70007e1 0xf9fffffffb8003f0

def z683 : W := mkw 0x41efec000f800000 0x20f7f60007c00000 0xe9fffe000fe00001 0xf4ffff0007f00000

def z684 : W := mkw 0xc9feadd50feadec0 0x64ff56ea87f56f60 0xdbfe0fff0fe0ffe1 0xedff07ff87f07ff0

def z685 : W := mkw 0x2dd951f4acb51d94 0x16eca8fa565a8eca 0xbff1f1e0feff1f1f 0xdff8f8f07f7f8f8f

def z686 : W := mkw 0x71a5ff6af0000000 0xb8d2ffb578000000 0x3181ffe0f0000001 0x98c0fff078000000

def z687 : W := mkw 0x0002020943002268 0x00010104a1801134 0xf68e0e7fc700e7f9 0x7b47073fe38073fc

def z688 : W := mkw 0x25801160ac011514 0x12c008b056008a8a 0x9b8001e0fe001f1f 0xcdc000f07f000f8f

def z689 : W := mkw 0x1387762bcf176378 0x09c3bb15e78bb1bc 0xff8ffe7fcf1fe7f9 0xffc7ff3fe78ff3fc

def z690 : W := mkw 0x1200122ac0012138 0x090009156000909c 0x00000000c0000018 0x000000006000000c

def z691 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x49718f9839f8f8e6 0xa4b8c7cc1cfc7c73

def z692 : W := mkw 0x25b1dbf8fc151514 0x12d8edfc7e0a8a8a 0xfff1fff8fe1f1f1f 0xfff8fffc7f0f8f8f

def z693 : W := mkw 0xc1eeac000fcac000 0x60f7560007e56000 0xc9fe0e000fe0e001 0xe4ff070007f07000

def z694 : W := mkw 0x527eae9f53026268 0xa93f574fa9813134 0x407e0e1f0100e0e0 0x203f070f80807070

def z695 : W := mkw 0x018001400c001400 0x00c000a006000a00 0xbf8181e0fe181f1f 0xdfc0c0f07f0c0f8f

def z696 : W := mkw 0xc005640000164000 0x6002b200000b2000 0x0000700000070000 0x0000380000038000

def z697 : W := mkw 0x1206260b43036378 0x09031305a181b1bc 0xc60e0e1f0707e7f8 0x6307070f8383f3fc

def z698 : W := mkw 0x0180014000000000 0x00c000a000000000 0x118001e000000001 0x88c000f000000000

def z699 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x248ffe00061fe000 0x1247ff00030ff000

def z700 : W := mkw 0x61fdedd430000000 0xb0fef6ea18000000 0x61ffff8030000001 0xb0ffffc018000000

def z701 : W := mkw 0x6021c80030000000 0xb010e40018000000 0x0001800030000000 0x0000c00018000000

def z702 : W := mkw 0x3600136be001377c 0x1b0009b5f0009bbe 0x120001fff0001ffe 0x090000fff8000fff

def z703 : W := mkw 0x24001160a0011514 0x120008b050008a8a 0xb68071e0f6071f1f 0x5b4038f07b038f8f

def z704 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xb6807060c6070719 0x5b4038306303838c

def z705 : W := mkw 0xc1efec0003cac000 0x60f7f60001e56000 0x61fffe0001e0e001 0xb0ffff0000f07000

def z706 : W := mkw 0x0810009500200ac0 0x0408004a80100560 0x0000001f000000e0 0x0000000f80000070

def z707 : W := mkw 0x060200010f7ffffe 0x0301000087bfffff 0x8e0000000ffffffe 0x4700000007ffffff

def z708 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xaf718f80f9f8f8fe 0xd7b8c7c07cfc7c7f

def z709 : W := mkw 0x080202094fa03ee8 0x04010104a7d01f74 0xfe000e18cfe0fff9 0x7f00070c67f07ffc

def z710 : W := mkw 0x1034bebad0000000 0x081a5f5d68000000 0x70fe7e7fc0000001 0x387f3f3fe0000000

def z711 : W := mkw 0x0e0200010fb77ffc 0x0701000087dbbffe 0x8e0000000ffffffe 0x4700000007ffffff

def z712 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x040000000107e0f8 0x020000000083f07c

def z713 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xfffffe180fffe0e1 0xffffff0c07fff070

def z714 : W := mkw 0xc9f9c9d41cfc9c82 0x64fce4ea0e7e4e41 0x0971818038f81806 0x84b8c0c01c7c0c03

def z715 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xeffffe000ffff81f 0xf7ffff0007fffc0f

def z716 : W := mkw 0x29da01d53fa01ec0 0x94ed00ea9fd00f60 0xdbfe01ff3fe01fe1 0xedff00ff9ff00ff0

def z717 : W := mkw 0x7035febaf068a8aa 0xb81aff5d78345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z718 : W := mkw 0x21d951f4a0000000 0x10eca8fa50000000 0x51fe71ff00000001 0xa8ff38ff80000000

def z719 : W := mkw 0x3787674b6f16766c 0x1bc3b3a5b78b3b36 0x490f8f9f3918f8e6 0xa487c7cf9c8c7c73

def z720 : W := mkw 0x75fdfffef0011514 0xbafeffff78008a8a 0xf7fffffff6071f1f 0xfbfffffffb038f8f

def z721 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0xdbfe01ff08001801 0xedff00ff84000c00

def z722 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0x09fe01e708e01800 0x84ff00f384700c00

def z723 : W := mkw 0x081200910fa01ec0 0x0409004887d00f60 0xca7000180fe01fe0 0x6538000c07f00ff0

def z724 : W := mkw 0x085a01d503a01ec0 0x042d00ea81d00f60 0xdb7e01ff09e01fe1 0xedbf00ff84f00ff0

def z725 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x79fffffff8181807 0xbcfffffffc0c0c03

def z726 : W := mkw 0x41edec0000000000 0x20f6f60000000000 0x71fffe7f00000001 0xb8ffff3f80000000

def z727 : W := mkw 0x0202020943026268 0x01010104a1813134 0xf6000e18c100e0f9 0x7b00070c6080707c

def z728 : W := mkw 0x1204362ac0034110 0x09021b156001a088 0x708e7e7fc0070001 0x38473f3fe0038000

def z729 : W := mkw 0x0010009000000000 0x0008004800000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z730 : W := mkw 0x1bdc37fecca37db8 0x0dee1bff6651bedc 0x2d707f80c8e7f818 0x96b83fc06473fc0c

def z731 : W := mkw 0x71fdfffef0488002 0xb8feffff78244001 0x71fffffff0180007 0xb8fffffff80c0003

def z732 : W := mkw 0x000200010368aaea 0x0001000081b45575 0x8e0000000ff8fffe 0x4700000007fc7fff

def z733 : W := mkw 0x7827fe2bffa01ec0 0xbc13ff15ffd00f60 0xaa01fe00ffe01fe0 0x5500ff007ff00ff0

def z734 : W := mkw 0x3034bffef068a8aa 0x981a5fff78345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z735 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xe48e7e7f0707e7e1 0x72473f3f8383f3f0

def z736 : W := mkw 0x0202102183036378 0x01010810c181b1bc 0xa6007000c707e7f8 0x530038006383f3fc

def z737 : W := mkw 0x25b1dbf8fc7dbdbe 0x12d8edfc7e3ededf 0x40f07e7807e7e7e0 0x20783f3c03f3f3f0

def z738 : W := mkw 0x0004240000000000 0x0002120000000000 0x708e7e7f00000001 0x38473f3f80000000

def z739 : W := mkw 0x09d801d400a00880 0x04ec00ea00500440 0x51fe01ff00e00001 0xa8ff00ff80700000

def z740 : W := mkw 0x71dd77fef0000000 0xb8eebbff78000000 0x708e7ffff0000001 0x38473ffff8000000

def z741 : W := mkw 0x31857562a0000000 0x18c2bab150000000 0x318ff1e7f0000001 0x98c7f8f3f8000000

def z742 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x408e7e7f00000000 0x20473f3f80000000

def z743 : W := mkw 0x09d801d400201c80 0x04ec00ea00100e40 0x51fe01ff00001801 0xa8ff00ff80000c00

def z744 : W := mkw 0x547cae9e5c151514 0xaa3e574f2e0a8a8a 0xce7e0e1f0e1f1f1e 0x673f070f870f8f8f

def z745 : W := mkw 0xe5efed402fded404 0x72f7f6a017ef6a02 0xedfffe000fffe001 0xf6ffff0007fff000

def z746 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x617fff9ff0000000 0xb0bfffcff8000000

def z747 : W := mkw 0x65f9c9d43c141404 0xb2fce4ea1e0a0a02 0xdbff81ff3e181f07 0xedffc0ff9f0c0f83

def z748 : W := mkw 0x71fdfffefc5c8000 0xb8feffff7e2e4000 0xfdffffffffffe001 0xfefffffffffff000

def z749 : W := mkw 0x71cd7566ac140000 0xb8e6bab3560a0000 0x008e706706070000 0x0047383383038000

def z750 : W := mkw 0x507cbebed0000000 0xa83e5f5f68000000 0x607e7e1fc0000000 0x303f3f0fe0000000

def z751 : W := mkw 0x26035021a317637c 0x1301a810d18bb1be 0xa601f000f71fe7fe 0x5300f8007b8ff3ff

def z752 : W := mkw 0x0a02000103237ff8 0x050100008191bffc 0x860000000707fff8 0x430000000383fffc

def z753 : W := mkw 0x06328a995f7ffffe 0x0319454cafbfffff 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z754 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x41fe706700000001 0xa0ff383380000000

def z755 : W := mkw 0x02020001036aeaea 0x0101000081b57575 0x0000000001e0e0e0 0x0000000000f07070

def z756 : W := mkw 0x080200010fe89ec2 0x0401000087f44f61 0x8a0000000ff81fe6 0x4500000007fc0ff3

def z757 : W := mkw 0xc025ec00005ec000 0x6012f600002f6000 0x6471fe0001ffe000 0x3238ff0000fff000

def z758 : W := mkw 0x71fdfffefc140000 0xb8feffff7e0a0000 0x71fffffff6070001 0xb8fffffffb038000

def z759 : W := mkw 0x71cd776ee0000000 0xb8e6bbb770000000 0x108e707fc0000000 0x0847383fe0000000

def z760 : W := mkw 0x01d941d400000000 0x00eca0ea00000000 0x71fff1ff00000001 0xb8fff8ff80000000

def z761 : W := mkw 0x02228801034be378 0x0111440081a5f1bc 0xef718e000fffe7f9 0xf7b8c70007fff3fc

def z762 : W := mkw 0x21f9dbfcf0000000 0x10fcedfe78000000 0x71fffffff0000001 0xb8fffffff8000000

def z763 : W := mkw 0xc827ec010ffedec0 0x6413f60087ff6f60 0xae01fe000fffffe0 0x5700ff0007fffff0

def z764 : W := mkw 0x504c342680000000 0xa8261a1340000000 0x008e706700000000 0x0047383380000000

def z765 : W := mkw 0x31d953fef0000000 0x98eca9ff78000000 0x71fff1fff0000001 0xb8fff8fff8000000

def z766 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x02000000060707f8 0x01000000030383fc

def z767 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xf48e7e7fc100e001 0x7a473f3fe0807000

def z768 : W := mkw 0xc1df66985fb668aa 0x60efb34c2fdb3455 0x128e7198f60718fe 0x094738cc7b038c7f

def z769 : W := mkw 0xe1efed402fdec000 0x70f7f6a017ef6000 0xedffff803fffe001 0xf6ffffc01ffff000

def z770 : W := mkw 0x09f88bdc5ce89c82 0x04fc45ee2e744e41 0x79ff8ffff8f81807 0xbcffc7fffc7c0c03

def z771 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0xedfffe000fffe001 0xf6ffff0007fff000

def z772 : W := mkw 0x341013fef0213dbe 0x9a0809ff78109edf 0x120001fff0001ffe 0x090000fff8000fff

def z773 : W := mkw 0x31857562a0000000 0x18c2bab150000000 0x008e706700000000 0x0047383380000000

def z774 : W := mkw 0x01cf64000f964000 0x00e7b20007cb2000 0xedfffe000fffe001 0xf6ffff0007fff000

def z775 : W := mkw 0x24015160a0151514 0x1200a8b0500a8a8a 0xb681f1e0f61f1f1f 0x5b40f8f07b0f8f8f

def z776 : W := mkw 0x747cbffef0011514 0xba3e5fff78008a8a 0x527e0ffff0001f1e 0x293f07fff8000f8f

def z777 : W := mkw 0x1004260a40002028 0x0802130520001014 0xf60e0e1fc100e0f9 0x7b07070fe080707c

def z778 : W := mkw 0x0c0200010ffdbffe 0x0601000087fedfff 0x8e0000000ffffffe 0x4700000007ffffff

def z779 : W := mkw 0x507cbebed0000000 0xa83e5f5f68000000 0x71fffffff0000001 0xb8fffffff8000000

def z780 : W := mkw 0x1236bcb3936bcbd2 0x091b5e59c9b5e5e9 0x09fff1e73eff1f06 0x84fff8f39f7f8f83

def z781 : W := mkw 0xf1fdfffefcfc8882 0xf8feffff7e7e4441 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z782 : W := mkw 0xc1edec000cdec000 0x60f6f600066f6000 0x6dfffe0008ffe001 0xb6ffff00047ff000

def z783 : W := mkw 0x75cd7566a0150114 0xbae6bab3500a808a 0x008e706700070000 0x0047383380038000

def z784 : W := mkw 0xc027ec000fdec000 0x6013f60007ef6000 0xed71fe000fffe001 0xf6b8ff0007fff000

def z785 : W := mkw 0x0002102183010350 0x00010810c18081a8 0xb6807060c70707f9 0x5b403830638383fc

def z786 : W := mkw 0xc06eac000fdec000 0x6037560007ef6000 0xecfe7e000fffe001 0x767f3f0007fff000

def z787 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x218ff06700000001 0x90c7f83380000000

def z788 : W := mkw 0x080201410fa01ec0 0x040100a087d00f60 0x9a0001e00fe01fe0 0x4d0000f007f00ff0

def z789 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x21ffffe7f0000000 0x90fffff3f8000000

def z790 : W := mkw 0x31b5fffaf0000000 0x18dafffd78000000 0x71fffffff0000001 0xb8fffffff8000000

def z791 : W := mkw 0x75fdfffef0150114 0xbafeffff780a808a 0x71fffffff0070001 0xb8fffffff8038000

def z792 : W := mkw 0x63fbc9d533036378 0xb1fde4ea9981b1bc 0x877181803707e7f8 0xc3b8c0c01b83f3fc

def z793 : W := mkw 0x2ddb41d52fb41ec4 0x16eda0ea97da0f62 0xfffff1ff3fff1fe7 0xfffff8ff9fff8ff3

def z794 : W := mkw 0x004a000103800240 0x0025000081c00120 0xd2fe007f07e007e1 0x697f003f83f003f0

def z795 : W := mkw 0xc835edd5007edec0 0x641af6ea803f6f60 0x3601ffff001fffe0 0x1b00ffff800ffff0

def z796 : W := mkw 0xd07dee9e505ec000 0xe83ef74f282f6000 0x647ffe1f001fe000 0x323fff0f800ff000

def z797 : W := mkw 0x21d941d420000000 0x10eca0ea10000000 0x51ff81ff30000001 0xa8ffc0ff98000000

def z798 : W := mkw 0x707dfebef068a8aa 0xb83eff5f78345455 0xff7fff9ff9f8f8ff 0xffbfffcffcfc7c7f

def z799 : W := mkw 0x09f88bdc5ce8bcaa 0x04fc45ee2e745e55 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z800 : W := mkw 0x0058009400200880 0x002c004a00100440 0x407e001f01e000e0 0x203f000f80f00070

def z801 : W := mkw 0x75fdfffefc141404 0xbafeffff7e0a0a02 0xfdfffffffe1f1807 0xfeffffffff0f8c03

def z802 : W := mkw 0xe46ebd60a3cbd514 0x72375eb051e5ea8a 0x527e0fe0f1e0ff1e 0x293f07f078f07f8f

def z803 : W := mkw 0x0048000400000000 0x0024000200000000 0x000e000700000000 0x0007000380000000

def z804 : W := mkw 0x098201410f801640 0x04c100a087c00b20 0x0080006006000700 0x0040003003000380

def z805 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0xffff81fff818181f 0xffffc0fffc0c0c0f

def z806 : W := mkw 0x040010208c151514 0x02000810460a8a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z807 : W := mkw 0x0000102080010110 0x0000081040008088 0xf68e707fc6070719 0x7b47383fe303838c

def z808 : W := mkw 0x707cbffef068a8aa 0xb83e5fff78345455 0x527e0ffff1e0f8fe 0x293f07fff8f07c7f

def z809 : W := mkw 0x75fdfffef0150114 0xbafeffff780a808a 0xf7fffffff61f071f 0xfbfffffffb0f838f

def z810 : W := mkw 0xc06dec0000dec000 0x6036f600006f6000 0x2471fe0000ffe000 0x1238ff00007ff000

def z811 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf7fffffff0000019 0xfbfffffff800000c

def z812 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x8e0000000f1ffffe 0x47000000078fffff

def z813 : W := mkw 0x01d801d40c201c80 0x00ec00ea06100e40 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z814 : W := mkw 0x25c95164ac151514 0x12e4a8b2560a8a8a 0xbf8ff1e7fe1f1f1f 0xdfc7f8f3ff0f8f8f

def z815 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf5fffffff100e001 0xfafffffff8807000

def z816 : W := mkw 0x75dd75f6ac151514 0xbaeebafb560a8a8a 0xfffff1fffe1f1f1f 0xfffff8ffff0f8f8f

def z817 : W := mkw 0xf1fdfffef05c8000 0xf8feffff782e4000 0x71fffffff0180001 0xb8fffffff80c0000

def z818 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0xf68e7e7fc607e719 0x7b473f3fe303f38c

def z819 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xd2fe007f07e007e1 0x697f003f83f003f0

def z820 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x61fffe7f00000001 0xb0ffff3f80000000

def z821 : W := mkw 0x35b5fffafc7dbdbe 0x1adafffd7e3ededf 0xffffffffffffffff 0xffffffffffffffff

def z822 : W := mkw 0x71fdfffef0688882 0xb8feffff78344441 0xfbfffffff9f818e7 0xfdfffffffcfc0c73

def z823 : W := mkw 0x1204362ac0026028 0x09021b1560013014 0x708e7e7fc000e001 0x38473f3fe0007000

def z824 : W := mkw 0x0802000103e8aaea 0x0401000081f45575 0x8e00000009f8f8fe 0x4700000004fc7c7f

def z825 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xff8ffffff818181f 0xffc7fffffc0c0c0f

def z826 : W := mkw 0x0a328a995febfffa 0x0519454caff5fffd 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z827 : W := mkw 0xc1f9c9d40cdc8000 0x60fce4ea066e4000 0x59ff81ff08f80001 0xacffc0ff847c0000

def z828 : W := mkw 0x75fdfffefc5db53e 0xbafeffff7e2eda9f 0xfffffffffe1fff1f 0xffffffffff0fff8f

def z829 : W := mkw 0x71fdfffef0488000 0xb8feffff78244000 0x75fffffff018e001 0xbafffffff80c7000

def z830 : W := mkw 0x71fdfffef0688882 0xb8feffff78344441 0xfffffffff8f8181f 0xfffffffffc7c0c0f

def z831 : W := mkw 0x81a3c8000fdec000 0x40d1e40007ef6000 0xedf1fe000fffe001 0xf6f8ff0007fff000

def z832 : W := mkw 0x71fdfffef0688882 0xb8feffff78344441 0xfdfffffff9f8f807 0xfefffffffcfc7c03

def z833 : W := mkw 0x71fdfffefc001400 0xb8feffff7e000a00 0x71fffffff6000701 0xb8fffffffb000380

def z834 : W := mkw 0x51fcae9e50000000 0xa8fe574f28000000 0x41fe0e1f00000001 0xa0ff070f80000000

def z835 : W := mkw 0x1204362ac0012138 0x09021b156000909c 0x708e7e7fc0000019 0x38473f3fe000000c

def z836 : W := mkw 0x41f9c9d400000000 0x20fce4ea00000000 0x51ff81ff00000001 0xa8ffc0ff80000000

def z837 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x607f8e1ff0000000 0x303fc70ff8000000

def z838 : W := mkw 0x75a5ff6afc151514 0xbad2ffb57e0a8a8a 0xff8ffffffe1f1f1f 0xffc7ffffff0f8f8f

def z839 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x75fffffff018001f 0xbafffffff80c000f

def z840 : W := mkw 0x71fdfffef0200882 0xb8feffff78100441 0x71fffffff0001807 0xb8fffffff8000c03

def z841 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x8e0000000ff81ffe 0x4700000007fc0fff

def z842 : W := mkw 0x73fdfffef0026028 0xb9feffff78013014 0x71fffffff000e001 0xb8fffffff8007000

def z843 : W := mkw 0x0202000103026268 0x0101000081813134 0x820000000700e7e0 0x41000000038073f0

def z844 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xfffe0fff0fe0ffe1 0xffff07ff87f07ff0

def z845 : W := mkw 0x21815160a0010110 0x10c0a8b050008088 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z846 : W := mkw 0x71dd77fef0000000 0xb8eebbff78000000 0x318ff1fff0000001 0x98c7f8fff8000000

def z847 : W := mkw 0x02328a99536aeaea 0x0119454ca9b57575 0x40700e1801e0e0e0 0x2038070c00f07070

def z848 : W := mkw 0x5025fe2ac0000000 0x2812ff1560000000 0x708ffe7fc0000001 0x3847ff3fe0000000

def z849 : W := mkw 0x75cd7566a0011514 0xbae6bab350008a8a 0x008e706700000700 0x0047383380000380

def z850 : W := mkw 0x09ea8b4d5fc8b66a 0x04f545a6afe45b35 0x248f8e67f618e71e 0x1247c733fb0c738f

def z851 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x718ffffff0000001 0xb8c7fffff8000000

def z852 : W := mkw 0x098201410fa01ec0 0x04c100a087d00f60 0x8a8000600fe01fe0 0x4540003007f00ff0

def z853 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0xbf018180fff81fff 0xdf80c0c07ffc0fff

def z854 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0xd9fe01ff09e00001 0xecff00ff84f00000

def z855 : W := mkw 0x75fdfffef0011514 0xbafeffff78008a8a 0x71fffffff0000701 0xb8fffffff8000380

def z856 : W := mkw 0x09ca01450fa01ec0 0x04e500a287d00f60 0x8a0000000fe01fe0 0x4500000007f00ff0

def z857 : W := mkw 0x080200010f801640 0x0401000087c00b20 0x880000000fe00700 0x4400000007f00380

def z858 : W := mkw 0xc1efec010fdec240 0x60f7f60087ef6120 0xedfffe1f0fffe0e1 0xf6ffff0f87fff070

def z859 : W := mkw 0x71fdefde7068a8aa 0xb8fef7ef38345455 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z860 : W := mkw 0x707cafde70000000 0xb83e57ef38000000 0x407e0f9f30000000 0x203f07cf98000000

def z861 : W := mkw 0x0202102183034350 0x01010810c181a1a8 0x0080706006070700 0x0040383003038380

def z862 : W := mkw 0x79fdfffefca01c80 0xbcfeffff7e500e40 0xfbfffffffee01f01 0xfdffffffff700f80

def z863 : W := mkw 0x506cae0e50000000 0xa836570728000000 0x000e0e0700000000 0x0007070380000000

def z864 : W := mkw 0x0202102183036378 0x01010810c181b1bc 0x96000060c707e7f8 0x4b0000306383f3fc

def z865 : W := mkw 0x71fdfffef0001400 0xb8feffff78000a00 0x73fffffff0001f01 0xb9fffffff8000f80

def z866 : W := mkw 0x71cd7566ac140000 0xb8e6bab3560a0000 0xad8ff0670e1f0001 0xd6c7f833870f8000

def z867 : W := mkw 0xd27eae9b53eaeaea 0x693f574da9f57575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z868 : W := mkw 0x26021161a303777c 0x130108b0d181bbbe 0x960001e0f707fffe 0x4b0000f07b83ffff

def z869 : W := mkw 0xc06fec0003dec000 0x6037f60001ef6000 0x407e7e0001e7e000 0x203f3f0000f3f000

def z870 : W := mkw 0x13dc37fec0036138 0x09ee1bff6001b09c 0x75fe7fffc007e019 0xbaff3fffe003f00c

def z871 : W := mkw 0xc1efec001fdec002 0x60f7f6000fef6001 0xedfffe003fffe007 0xf6ffff001ffff003

def z872 : W := mkw 0x75fdfffef0001404 0xbafeffff78000a02 0x71fffffff0001807 0xb8fffffff8000c03

def z873 : W := mkw 0x75edff6aec151514 0x3af6ffb5760a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z874 : W := mkw 0x71dd77fef0000000 0xb8eebbff78000000 0x008e707f00000000 0x0047383f80000000

def z875 : W := mkw 0x121012bbc0212bf8 0x0908095de01095fc 0x120001ffc0001ff8 0x090000ffe0000ffc

def z876 : W := mkw 0x75edfd66ac151514 0xbaf6feb3560a8a8a 0xedfffe670e1f0701 0xf6ffff33870f8380

def z877 : W := mkw 0x81ce24000fdec000 0x40e7120007ef6000 0xedfe7e000fffe001 0xf6ff3f0007fff000

def z878 : W := mkw 0x1034ae9a5068a8aa 0x081a574d28345455 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z879 : W := mkw 0xb01213feffdec000 0xd80909ff7fef6000 0x9c0001ffffffe000 0x4e0000fffffff000

def z880 : W := mkw 0x01eeac000fcac000 0x00f7560007e56000 0xedfffe000fffe001 0xf6ffff0007fff000

def z881 : W := mkw 0xc9efec010fded640 0x64f7f60087ef6b20 0xedfffe000fffe701 0xf6ffff0007fff380

def z882 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x0800000009e018e0 0x0400000004f00c70

def z883 : W := mkw 0x00788a9c50000000 0x003c454e28000000 0x407e0e1f00000000 0x203f070f80000000

def z884 : W := mkw 0x71cd776ee0000000 0xb8e6bbb770000000 0x408e7e7f00000000 0x20473f3f80000000

def z885 : W := mkw 0x75fdfdf6bc151514 0xbafefefb5e0a8a8a 0x09fff1e73e1f1f06 0x84fff8f39f0f8f83

def z886 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xff8ff1fffe1f1f1f 0xffc7f8ffff0f8f8f

def z887 : W := mkw 0x838350218fdfe378 0x41c1a810c7eff1bc 0xbf81f060cfffe7f9 0xdfc0f83067fff3fc

def z888 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x49fe01ff0fe01fe0 0xa4ff00ff87f00ff0

def z889 : W := mkw 0x080200010f801640 0x0401000087c00b20 0x8a0000000e001f00 0x4500000007000f80

def z890 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0xfdfffffff9f8e0e1 0xfefffffffcfc7070

def z891 : W := mkw 0x018001400c001400 0x00c000a006000a00 0xdb8e01ff0e001f01 0xedc700ff87000f80

def z892 : W := mkw 0x71fdfffef02028aa 0xb8feffff78101455 0x71fffffff00000e1 0xb8fffffff8000070

def z893 : W := mkw 0x7035fffef0000000 0xb81affff78000000 0x708ffffff0000001 0x3847fffff8000000

def z894 : W := mkw 0x71fdfffef0688880 0xb8feffff78344440 0xfffffffff9f8f8e1 0xfffffffffcfc7c70

def z895 : W := mkw 0x71fdfffefc201c80 0xb8feffff7e100e40 0xfbffffffffe01fe1 0xfdfffffffff00ff0

def z896 : W := mkw 0x08328a995fe8beea 0x0419454caff45f75 0xca700e180fe0ffe0 0x6538070c07f07ff0

def z897 : W := mkw 0x7025fe2af048a02a 0xb812ff1578245015 0xf68ffe7ff118e0ff 0x7b47ff3ff88c707f

def z898 : W := mkw 0x71fdfffef0200880 0xb8feffff78100440 0x73fffffff00018e1 0xb9fffffff8000c70

def z899 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x708e7e7fc707e7e1 0x38473f3fe383f3f0

def z900 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0x527e007f01e007e0 0x293f003f80f003f0

def z901 : W := mkw 0x75fdfffefc15353c 0xbafeffff7e0a9a9e 0xffffffffff1fffff 0xffffffffff8fffff

def z902 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x40fe7e7f01e0e0e0 0x207f3f3f80f07070

def z903 : W := mkw 0x8a0200010ffffff8 0x4501000087fffffc 0x8e0000000ffffff8 0x4700000007fffffc

def z904 : W := mkw 0x71fdfffef0200880 0xb8feffff78100440 0xfffffffff9f818ff 0xfffffffffcfc0c7f

def z905 : W := mkw 0x0002000103002268 0x0001000081801134 0x860000000700e7f8 0x43000000038073fc

def z906 : W := mkw 0x7425fe2af05da13e 0xba12ff15782ed09f 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z907 : W := mkw 0x0c0200010f951754 0x0601000087ca8baa 0x0000000006070700 0x0000000003038380

def z908 : W := mkw 0x707cbffef068a8aa 0xb83e5fff78345455 0xff7f8ffff9f8f8ff 0xffbfc7fffcfc7c7f

def z909 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0xf68e7e7fc107e0f9 0x7b473f3fe083f07c

def z910 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z911 : W := mkw 0x101436bac0200880 0x080a1b5d60100440 0xfbfe7fffc9e018e1 0xfdff3fffe4f00c70

def z912 : W := mkw 0x02021229c3036378 0x01010914e181b1bc 0xf6807e78c707e7f9 0x7b403f3c6383f3fc

def z913 : W := mkw 0x1058029e50000000 0x882c014f28000000 0x407e001f00000000 0x203f000f80000000

def z914 : W := mkw 0x09db41d50fa01ec0 0x04eda0ea87d00f60 0xfbfff1ff0fe01fe1 0xfdfff8ff87f00ff0

def z915 : W := mkw 0x01d941d40c140000 0x00eca0ea060a0000 0xfdfff1ff0e1f0001 0xfefff8ff870f8000

def z916 : W := mkw 0x61d941d420000000 0xb0eca0ea10000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z917 : W := mkw 0x1034bebad069a9ba 0x081a5f5d6834d4dd 0xffffffffffffffff 0xffffffffffffffff

def z918 : W := mkw 0x75edff6efc151514 0xbaf6ffb77e0a8a8a 0xbf8fffe7fe1f1f1f 0xdfc7fff3ff0f8f8f

def z919 : W := mkw 0x2c5b50b5a3b50bd4 0x162da85ad1da85ea 0x647ff01ff1ff00fe 0x323ff80ff8ff807f

def z920 : W := mkw 0x3185776ae0002028 0x18c2bbb570001014 0xff8ffffff918f8ff 0xffc7fffffc8c7c7f

def z921 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xfffffe600fffe701 0xffffff3007fff380

def z922 : W := mkw 0x51fdee9e5c140000 0xa8fef74f2e0a0000 0xedfffe1f0e1f0001 0xf6ffff0f870f8000

def z923 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x9b0001800fe01fe1 0xcd8000c007f00ff0

def z924 : W := mkw 0x3585776aec141404 0x1ac2bbb5760a0a02 0x798ffffff8181807 0xbcc7fffffc0c0c03

def z925 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0xfdfffffffe1f0701 0xfeffffffff0f8380

def z926 : W := mkw 0x71fdfffef069a9ba 0xb8feffff7834d4dd 0xffffffffffffffff 0xffffffffffffffff

def z927 : W := mkw 0x0b8211618fa37ff8 0x05c108b0c7d1bffc 0xbf8071e0cfe7fff9 0xdfc038f067f3fffc

def z928 : W := mkw 0x71dd77fee0000000 0xb8eebbff70000000 0x71fe7fffc0000001 0xb8ff3fffe0000000

def z929 : W := mkw 0x0a0200010fa27ee8 0x0501000087d13f74 0x8a0000000fe0ffe0 0x4500000007f07ff0

def z930 : W := mkw 0x01da00910fa00ac0 0x00ed004887d00560 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z931 : W := mkw 0x71fdfffefc141400 0xb8feffff7e0a0a00 0xfffffffffe1f1f01 0xffffffffff0f8f80

def z932 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xff8ffe7fcf1fe7f9 0xffc7ff3fe78ff3fc

def z933 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x6d7ffe0009ffe000 0xb6bfff0004fff000

def z934 : W := mkw 0x75fdfffef0140004 0xbafeffff780a0002 0x71fffffff0180007 0xb8fffffff80c0003

def z935 : W := mkw 0x101436bed0000000 0x880a1b5f68000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z936 : W := mkw 0xc87eae9d53eaeaea 0x643f574ea9f57575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z937 : W := mkw 0x11dc35f680000000 0x08ee1afb40000000 0x51fe71ff00000001 0xa8ff38ff80000000

def z938 : W := mkw 0x31dc37fef0000000 0x98ee1bff78000000 0x71fe7ffff0000001 0xb8ff3ffff8000000

def z939 : W := mkw 0x880200010ffefeea 0x4401000087ff7f75 0x8e0000000ffffffe 0x4700000007ffffff

def z940 : W := mkw 0x8c0200010fffdfd4 0x4601000087ffefea 0x8e0000000ffffffe 0x4700000007ffffff

def z941 : W := mkw 0x0002000103024240 0x0001000081812120 0x860000000707e7e0 0x430000000383f3f0

def z942 : W := mkw 0x09da01d51fa01ec2 0x04ed00ea8fd00f61 0xdbfe01ff3fe01fe7 0xedff00ff9ff00ff3

def z943 : W := mkw 0x705c37fef0000000 0xb82e1bff78000000 0x100e01fff0000000 0x080700fff8000000

def z944 : W := mkw 0x1004342280000000 0x08021a1140000000 0x608e7e6700000001 0x30473f3380000000

def z945 : W := mkw 0xc1efed400fdec000 0x60f7f6a007ef6000 0xfdffffe00fffe001 0xfefffff007fff000

def z946 : W := mkw 0xd3e9da2bccdda378 0x69f4ed15e66ed1bc 0x1b71807fc8f807f8 0x8db8c03fe47c03fc

def z947 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf3fffffff10000e1 0xf9fffffff8800070

def z948 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xccfe7e000fffe000 0x667f3f0007fff000

def z949 : W := mkw 0x0006342183034350 0x00031a10c181a1a8 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z950 : W := mkw 0x1034ae9a5068a8aa 0x081a574d28345455 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z951 : W := mkw 0x10308a9e5068a8aa 0x8818454f28345455 0xff718f9ff9f8f8ff 0xffb8c7cffcfc7c7f

def z952 : W := mkw 0xc1edec00005ec000 0x60f6f600002f6000 0xedfffe0009ffe001 0xf6ffff0004fff000

def z953 : W := mkw 0x058140000c151514 0x02c0a000060a8a8a 0xbf81f180fe1f1f1f 0xdfc0f8c07f0f8f8f

def z954 : W := mkw 0x88328a995ffefeea 0x4419454cafff7f75 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z955 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x71ff81fff0000001 0xb8ffc0fff8000000

def z956 : W := mkw 0x51edec0600000000 0xa8f6f60300000000 0x61fffe0700000001 0xb0ffff0380000000

def z957 : W := mkw 0x41edec000c5c8000 0x20f6f600062e4000 0xedfffe000fffe001 0xf6ffff0007fff000

def z958 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x7bfffffff8181f1f 0xbdfffffffc0c0f8f

def z959 : W := mkw 0x65f9c9d43c7c9c86 0xb2fce4ea1e3e4e43 0x0971818038f81806 0x84b8c0c01c7c0c03

def z960 : W := mkw 0x0202000103034350 0x010100008181a1a8 0x840000000707e700 0x420000000383f380

def z961 : W := mkw 0xc1efec0003cac000 0x60f7f60001e56000 0xe5fffe0007e7e001 0xf2ffff0003f3f000

def z962 : W := mkw 0x00788a9c5068a8aa 0x003c454e28345455 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z963 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf5fffffff6070001 0xfafffffffb038000

def z964 : W := mkw 0x09d801d50ca01ec0 0x04ec00ea86500f60 0x5bfe01ff08e01fe1 0xadff00ff84700ff0

def z965 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xe4fe7e0007e7e001 0x727f3f0003f3f000

def z966 : W := mkw 0x71fdedd630000000 0xb8fef6eb18000000 0x017f818730000000 0x80bfc0c398000000

def z967 : W := mkw 0x79fdfffefce8bcaa 0xbcfeffff7e745e55 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z968 : W := mkw 0x507cae9e5068a8aa 0xa83e574f28345455 0xce7e0e1f09f8f8fe 0x673f070f84fc7c7f

def z969 : W := mkw 0x060202094f17777c 0x03010104a78bbbbe 0xff018f98ff1fffff 0xff80c7cc7f8fffff

def z970 : W := mkw 0x02020001034be378 0x0101000081a5f1bc 0x8e0000000fffe7f8 0x4700000007fff3fc

def z971 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0xbf8ff1e7f818181f 0xdfc7f8f3fc0c0c0f

def z972 : W := mkw 0x71cd7566ac001400 0xb8e6bab356000a00 0x008e706706000700 0x0047383383000380

def z973 : W := mkw 0x71dd77fef0000000 0xb8eebbff78000000 0x51fe71fff0000001 0xa8ff38fff8000000

def z974 : W := mkw 0x507cac9610000000 0xa83e564b08000000 0x007e000700000000 0x003f000380000000

def z975 : W := mkw 0x080200010fe8beea 0x0401000087f45f75 0x8a0000000fe0ffe0 0x4500000007f07ff0

def z976 : W := mkw 0x121012bbd0212bfa 0x0908095de81095fd 0x1200007fc00007f8 0x0900003fe00003fc

def z977 : W := mkw 0x018201410f001640 0x00c100a087800b20 0x9b8001e00f001fe1 0xcdc000f007800ff0

def z978 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z979 : W := mkw 0xc1efed410fded640 0x60f7f6a087ef6b20 0xffffffff0fffffe1 0xffffffff87fffff0

def z980 : W := mkw 0x506cac0600000000 0xa836560300000000 0x407e0e0700000000 0x203f070380000000

def z981 : W := mkw 0x71fdfffefc011510 0xb8feffff7e008a88 0xfffffffffe071f19 0xffffffffff038f8c

def z982 : W := mkw 0x71a5ff6af0000000 0xb8d2ffb578000000 0x718ffffff0000001 0xb8c7fffff8000000

def z983 : W := mkw 0x25d951f4a0150114 0x12eca8fa500a808a 0x75fff1fff01f001f 0xbafff8fff80f800f

def z984 : W := mkw 0xf1fdfffefcdc8000 0xf8feffff7e6e4000 0xfdfffffffeff0001 0xfeffffffff7f8000

def z985 : W := mkw 0x71fdfffef000202a 0xb8feffff78001015 0x71fffffff000001f 0xb8fffffff800000f

def z986 : W := mkw 0x75fdfffef0010114 0xbafeffff7800808a 0x71fffffff000001f 0xb8fffffff800000f

def z987 : W := mkw 0xd3edfe2ac05fe138 0x69f6ff15602ff09c 0x75fffe7fc01fe019 0xbaffff3fe00ff00c

def z988 : W := mkw 0x0058009400000000 0x002c004a00000000 0x50fe007f00000001 0x287f003f80000000

def z989 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xdffe01ff0ff81fff 0xefff00ff87fc0fff

def z990 : W := mkw 0x081201d50fa01ec0 0x040900ea87d00f60 0x8a0001800fe01fe0 0x450000c007f00ff0

def z991 : W := mkw 0x25d941d42c141404 0x12eca0ea160a0a02 0x59ff81ff38181807 0xacffc0ff9c0c0c03

def z992 : W := mkw 0x01d801d40c001400 0x00ec00ea06000a00 0x51fe01ff06000701 0xa8ff00ff83000380

def z993 : W := mkw 0x1004362ac0002028 0x08021b1560001014 0x728e7e7fc00000f9 0x39473f3fe000007c

def z994 : W := mkw 0x09ca00010fa01ec0 0x04e5000087d00f60 0x8b7000000fe01fe0 0xc5b8000007f00ff0

def z995 : W := mkw 0x71edff6ef0000000 0xb8f6ffb778000000 0x61fffe67f0000001 0xb0ffff33f8000000

def z996 : W := mkw 0x507cae9e50002028 0xa83e574f28001014 0xf67e0e1fc100e0f9 0x7b3f070fe080707c

def z997 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x73fffffff000181f 0xb9fffffff8000c0f

def z998 : W := mkw 0x71dd75f6a0000000 0xb8eebafb50000000 0x40fe707f00000000 0x207f383f80000000

def z999 : W := mkw 0x098200010fa01ec0 0x04c1000087d00f60 0x8b8000000fe01fe1 0xc5c0000007f00ff0

def z1000 : W := mkw 0x883288910ffedec0 0x4419444887ff6f60 0xff718f980fffffe1 0xffb8c7cc07fffff0

def z1001 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xaf01f180fe1f1f1e 0xd780f8c07f0f8f8f

def z1002 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x118e71e700000001 0x88c738f380000000

def z1003 : W := mkw 0x060200010317637c 0x03010000818bb1be 0x86000000071fe7fe 0x43000000038ff3ff

def z1004 : W := mkw 0x71cd7566a068a8aa 0xb8e6bab350345455 0x8e8e706709f8f8fe 0x4747383384fc7c7f

def z1005 : W := mkw 0x51edfe2ac048a028 0x28f6ff1560245014 0xfffffe7fc9f8e0f9 0xffffff3fe4fc707c

def z1006 : W := mkw 0xe9f9c9d43cfc9c80 0xf4fce4ea1e7e4e40 0x0971818038f81800 0x84b8c0c01c7c0c00

def z1007 : W := mkw 0x01c8000000000000 0x00e4000000000000 0x51fe007f00000001 0xa8ff003f80000000

def z1008 : W := mkw 0x0030889000688880 0x0018444800344440 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1009 : W := mkw 0x41fcadd400000000 0x20fe56ea00000000 0x51fe0fff00000001 0xa8ff07ff80000000

def z1010 : W := mkw 0x01c8014400000000 0x00e400a200000000 0x508e007f00000001 0x2847003f80000000

def z1011 : W := mkw 0x71cd776ee0000000 0xb8e6bbb770000000 0x718ffffff0000001 0xb8c7fffff8000000

def z1012 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x52fe01ff07e01fe0 0x297f00ff83f00ff0

def z1013 : W := mkw 0x0a1202994fa37ff8 0x0509014ca7d1bffc 0xff700f98cfe7fff9 0xffb807cc67f3fffc

def z1014 : W := mkw 0x1034ae9a50000000 0x081a574d28000000 0x717f8f9ff0000001 0xb8bfc7cff8000000

def z1015 : W := mkw 0x0002000103200ac0 0x0001000081900560 0x8a0000000fe01fe0 0x4500000007f00ff0

def z1016 : W := mkw 0x51fdfebed0000000 0xa8feff5f68000000 0x71fffe7fc0000001 0xb8ffff3fe0000000

def z1017 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xdbfe01ffffe01fff 0xedff00fffff00fff

def z1018 : W := mkw 0x504c362ec0000000 0xa8261b1760000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1019 : W := mkw 0x75dd75f6ac151514 0xbaeebafb560a8a8a 0xdbfe71ff0e071f01 0xedff38ff87038f80

def z1020 : W := mkw 0x2d835161af951754 0x16c1a8b0d7ca8baa 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1021 : W := mkw 0x0a0200010fa35fd0 0x0501000087d1afe8 0x8a0000000fe71fe0 0x4500000007f38ff0

def z1022 : W := mkw 0x3185776ae0000000 0x18c2bbb570000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1023 : W := mkw 0x1006362bc3024240 0x08031b15e1812120 0xf68e7e7fc707e7e1 0x7b473f3fe383f3f0

def z1024 : W := mkw 0x25f9dbfcfc151514 0x12fcedfe7e0a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1025 : W := mkw 0x24015020ac151514 0x1200a810560a8a8a 0xbf01f180fe1f1f1f 0xdf80f8c07f0f8f8f

def z1026 : W := mkw 0x21d801d430000000 0x90ec00ea18000000 0x51fe01ff30000001 0xa8ff00ff98000000

def z1027 : W := mkw 0x27835161af7ffffe 0x13c1a8b0d7bfffff 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1028 : W := mkw 0xd225fe2ad05fe13a 0x6912ff15682ff09d 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z1029 : W := mkw 0x1234bebad06be9ba 0x091a5f5d6835f4dd 0xfffffffff9fff8ff 0xfffffffffcfffc7f

def z1030 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xfdfffe7f0fffe001 0xfeffff3f87fff000

def z1031 : W := mkw 0x73fdfffef04be13a 0xb9feffff7825f09d 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1032 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xf68e7ffff707ffff 0x7b473ffffb83ffff

def z1033 : W := mkw 0xf5fdfffefc5fd514 0xfafeffff7e2fea8a 0xfffffffffe1fff1f 0xffffffffff0fff8f

def z1034 : W := mkw 0x0802000103a01ec0 0x0401000081d00f60 0x0200000001e01fe0 0x0100000000f00ff0

def z1035 : W := mkw 0x71fdfffef0010110 0xb8feffff78008088 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1036 : W := mkw 0x321013fff0212bfa 0x990809fff81095fd 0x120001fff0001ffe 0x090000fff8000fff

def z1037 : W := mkw 0x0202000103012378 0x01010000818091bc 0x82000000070007f8 0x41000000038003fc

def z1038 : W := mkw 0x018141400c141400 0x00c0a0a0060a0a00 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1039 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x51fe7fff00000001 0xa8ff3fff80000000

def z1040 : W := mkw 0x27835161af17777c 0x13c1a8b0d78bbbbe 0x868070600707e7f8 0x434038300383f3fc

def z1041 : W := mkw 0x13ca122bcf812378 0x09e50915e7c091bc 0xdbfe007fcfe007f9 0xedff003fe7f003fc

def z1042 : W := mkw 0xc027ec00035ec000 0x6013f60001af6000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1043 : W := mkw 0x24015160ac151514 0x1200a8b0560a8a8a 0xbe01f1e0fe1f1f1e 0x5f00f8f07f0f8f8f

def z1044 : W := mkw 0x527cbebed0036138 0xa93e5f5f6801b09c 0x647e7e1fc007e018 0x323f3f0fe003f00c

def z1045 : W := mkw 0x085a00950fa01ec0 0x042d004a87d00f60 0x8a7000000fe01fe0 0x4538000007f00ff0

def z1046 : W := mkw 0x080200010fa00ac0 0x0401000087d00560 0x880000000fe000e0 0x4400000007f00070

def z1047 : W := mkw 0x75fdfdf6bc151514 0xbafefefb5e0a8a8a 0xbffff1e7fe1f1f1f 0xdffff8f3ff0f8f8f

def z1048 : W := mkw 0x527eae9f536aeaea 0xa93f574fa9b57575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z1049 : W := mkw 0x0006260943026268 0x00031304a1813134 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z1050 : W := mkw 0x01d803dc50000000 0x00ec01ee28000000 0x51fe01fff0000001 0xa8ff00fff8000000

def z1051 : W := mkw 0x1004342280000000 0x08021a1140000000 0x508e707f00000001 0x2847383f80000000

def z1052 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x507e0f9ff0000000 0x283f07cff8000000

def z1053 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x1b81f1e0fe1f1f1e 0x8dc0f8f07f0f8f8f

def z1054 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xbf018180ff1fffff 0xdf80c0c07f8fffff

def z1055 : W := mkw 0x11cc356680000000 0x08e61ab340000000 0x008e706700000000 0x0047383380000000

def z1056 : W := mkw 0x060200010303777c 0x030100008181bbbe 0x860000000707fffe 0x430000000383ffff

def z1057 : W := mkw 0x3e1013ffe0213ffc 0x1f0809fff0109ffe 0x120001fff0001ffe 0x090000fff8000fff

def z1058 : W := mkw 0x1004362ac0024000 0x08021b1560012000 0x748e7e7fc007e001 0x3a473f3fe003f000

def z1059 : W := mkw 0x27b3dbf9ff7ffffe 0x13d9edfcffbfffff 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z1060 : W := mkw 0xd1efec060fdec000 0xe8f7f60307ef6000 0xedfffe070fffe001 0xf6ffff0387fff000

def z1061 : W := mkw 0x7225fe2af04be13a 0xb912ff157825f09d 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z1062 : W := mkw 0xf1edfd66a05ec000 0xf8f6feb3502f6000 0x248ffe67001fe000 0x1247ff33800ff000

def z1063 : W := mkw 0x0202020943026268 0x01010104a1813134 0x40000e180100e0e0 0x2000070c00807070

def z1064 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0xfbfffffff9e0f8e1 0xfdfffffffcf07c70

def z1065 : W := mkw 0xc1efec010fdec240 0x60f7f60087ef6120 0xedfffe670fffe701 0xf6ffff3387fff380

def z1066 : W := mkw 0x2f835161afb77ffc 0x17c1a8b0d7dbbffe 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1067 : W := mkw 0x2c035021afb51fd4 0x1601a810d7da8fea 0xae01f000ffff1ffe 0x5700f8007fff8fff

def z1068 : W := mkw 0x25835161af151754 0x12c1a8b0d78a8baa 0xbf81f1e0ff1f1fff 0xdfc0f8f07f8f8fff

def z1069 : W := mkw 0x1004362ac0010110 0x08021b1560008088 0x728e7e7fc0000719 0x39473f3fe000038c

def z1070 : W := mkw 0x71fdfffef02028aa 0xb8feffff78101455 0xfbfffffff9e018ff 0xfdfffffffcf00c7f

def z1071 : W := mkw 0xc5efec000fded404 0x62f7f60007ef6a02 0xedfffe000ffff807 0xf6ffff0007fffc03

def z1072 : W := mkw 0xd224be2ac04be138 0x69125f156025f09c 0x24007e00c007e018 0x12003f006003f00c

def z1073 : W := mkw 0xc1eeac000fcac000 0x60f7560007e56000 0xedfe7e000fe7e001 0xf6ff3f0007f3f000

def z1074 : W := mkw 0x71fdfffef0002028 0xb8feffff78001014 0x75fffffff000e019 0xbafffffff800700c

def z1075 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x000000000707e7e0 0x000000000383f3f0

def z1076 : W := mkw 0x75fdfffefc150114 0xbafeffff7e0a808a 0xfdfffffffe1f001f 0xfeffffffff0f800f

def z1077 : W := mkw 0x361013fbf0213ffe 0x1b0809fdf8109fff 0x120001fff0001ffe 0x090000fff8000fff

def z1078 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0x0000700006070700 0x0000380003038380

def z1079 : W := mkw 0x71fdfffef0012138 0xb8feffff7800909c 0xf7fffffff707e7f9 0xfbfffffffb83f3fc

def z1080 : W := mkw 0x70057422a0000000 0xb802ba1150000000 0x008e706700000000 0x0047383380000000

def z1081 : W := mkw 0x3606362be303637c 0x1b031b15f181b1be 0xf68e7e7ff707e7ff 0x7b473f3ffb83f3ff

def z1082 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x7bfffffff8f818ff 0xbdfffffffc7c0c7f

def z1083 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x79fffffff9f8f8e7 0xbcfffffffcfc7c73

def z1084 : W := mkw 0x1004362ac0012138 0x08021b156000909c 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z1085 : W := mkw 0x71fdfffefc140000 0xb8feffff7e0a0000 0xfffffffffe1f181f 0xffffffffff0f8c0f

def z1086 : W := mkw 0x7035febaf0000000 0xb81aff5d78000000 0x71fffffff0000001 0xb8fffffff8000000

def z1087 : W := mkw 0x09c801440c801400 0x04e400a206400a00 0x008e006700000000 0x0047003380000000

def z1088 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x40fe007f00000000 0x207f003f80000000

def z1089 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x7dfffffff8f8f81f 0xbefffffffc7c7c0f

def z1090 : W := mkw 0x0202000103034350 0x010100008181a1a8 0x82000000070707e0 0x41000000038383f0

def z1091 : W := mkw 0x24015020a0150114 0x1200a810500a808a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1092 : W := mkw 0x73fdfffef0036138 0xb9feffff7801b09c 0xf7fffffff107e0f9 0xfbfffffff883f07c

def z1093 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xedffff803ffff807 0xf6ffffc01ffffc03

def z1094 : W := mkw 0x35815166ac151514 0x9ac0a8b3560a8a8a 0xbf81f1e7fe1f1f1f 0xdfc0f8f3ff0f8f8f

def z1095 : W := mkw 0x301013fef0000000 0x980809ff78000000 0x508e01fff0000001 0x284700fff8000000

def z1096 : W := mkw 0x11d803de50000000 0x88ec01ef28000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z1097 : W := mkw 0x2c1013fdf0213ffe 0x160809fef8109fff 0x120001fff0001ffe 0x090000fff8000fff

def z1098 : W := mkw 0x018150208c150110 0x00c0a810460a8088 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1099 : W := mkw 0x3785776aec17753c 0x1bc2bbb5760bba9e 0xff8ffffffe1fff1f 0xffc7ffffff0fff8f

def z1100 : W := mkw 0x301437fef0000000 0x980a1bff78000000 0x500e0ffff0000000 0x280707fff8000000

def z1101 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xf68e7e7fc0000019 0x7b473f3fe000000c

def z1102 : W := mkw 0x30043566a0000000 0x98021ab350000000 0x008e706700000000 0x0047383380000000

def z1103 : W := mkw 0x1206342383036378 0x09031a11c181b1bc 0x860070000707e7f8 0x430038000383f3fc

def z1104 : W := mkw 0x89da01d50fb65ec0 0x44ed00ea87db2f60 0xdbfe01ff0fe71fe1 0xedff00ff87f38ff0

def z1105 : W := mkw 0x0812009103a00ac0 0x0409004881d00560 0x4070001801e000e0 0x2038000c00f00070

def z1106 : W := mkw 0x73fdfffef0012138 0xb9feffff7800909c 0x71fffffff0000019 0xb8fffffff800000c

def z1107 : W := mkw 0x0802000103800240 0x0401000081c00120 0x0000000000000000 0x0000000000000000

def z1108 : W := mkw 0x3034bffef0000000 0x981a5fff78000000 0x71fffffff0000001 0xb8fffffff8000000

def z1109 : W := mkw 0x73fdfffef06be9ba 0xb9feffff7835f4dd 0xfffffffff9fff8ff 0xfffffffffcfffc7f

def z1110 : W := mkw 0x2ddb41d52fb51fd4 0x16eda0ea97da8fea 0x8f7181803fff1ffe 0xc7b8c0c01fff8fff

def z1111 : W := mkw 0x004e240003824000 0x0027120001c12000 0xe4fe7e0007e7e001 0x727f3f0003f3f000

def z1112 : W := mkw 0xc06fec000fdec000 0x6037f60007ef6000 0xec7ffe000fffe000 0x763fff0007fff000

def z1113 : W := mkw 0x0202000103026268 0x0101000081813134 0x840000000707e0e0 0x420000000383f070

def z1114 : W := mkw 0x098201410fa01ec0 0x04c100a087d00f60 0x8b0001800fe01fe0 0xc58000c007f00ff0

def z1115 : W := mkw 0x0a0200010fa13ff8 0x0501000087d09ffc 0x8a0000000fe01ff8 0x4500000007f00ffc

def z1116 : W := mkw 0x1024be2ad048a02a 0x08125f1568245015 0x748ffe7ff018e01f 0x3a47ff3ff80c700f

def z1117 : W := mkw 0x75fdfffef0150114 0xbafeffff780a808a 0xfffffffff81f181f 0xfffffffffc0f8c0f

def z1118 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x40fe7e7f06070700 0x207f3f3f83038380

def z1119 : W := mkw 0x71fdefde70000000 0xb8fef7ef38000000 0x51ff8fff30000001 0xa8ffc7ff98000000

def z1120 : W := mkw 0xf1fdfffef07ee8aa 0xf8feffff783f7455 0xfffffffff9fff8ff 0xfffffffffcfffc7f

def z1121 : W := mkw 0x01c8014400000000 0x00e400a200000000 0x41fe006700000001 0xa0ff003380000000

def z1122 : W := mkw 0x0dda01d50fb41ec4 0x06ed00ea87da0f62 0xdbfe01ff0ff81fe7 0xedff00ff87fc0ff3

def z1123 : W := mkw 0x038201410f037778 0x01c100a08781bbbc 0x9f8001e00f07fff9 0xcfc000f00783fffc

def z1124 : W := mkw 0x105c269e40000000 0x082e134f20000000 0x407e0e1f00000000 0x203f070f80000000

def z1125 : W := mkw 0x71dd75f6a0000000 0xb8eebafb50000000 0x71fff1fff0000001 0xb8fff8fff8000000

def z1126 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x79fffffffe1f1f07 0xbcffffffff0f8f83

def z1127 : W := mkw 0x019201d10f201ec0 0x00c900e887900f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1128 : W := mkw 0x51fdfebad068a8aa 0x28feff5d68345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1129 : W := mkw 0x31f89bfef068a8aa 0x98fc4dff78345455 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z1130 : W := mkw 0x41f889d410000000 0xa0fc44ea08000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z1131 : W := mkw 0x71fdfffefc001400 0xb8feffff7e000a00 0x79fffffff8001801 0xbcfffffffc000c00

def z1132 : W := mkw 0x09fa89d51fe8beea 0x04fd44ea8ff45f75 0x8f7181803ff8fffe 0xc7b8c0c01ffc7fff

def z1133 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0x40fe7e0007e7e000 0x207f3f0003f3f000

def z1134 : W := mkw 0x7025fe2af0000000 0xb812ff1578000000 0x600ffe1ff0000000 0x3007ff0ff8000000

def z1135 : W := mkw 0x71fdfffef048a02a 0xb8feffff78245015 0x71fffffff000e001 0xb8fffffff8007000

def z1136 : W := mkw 0x71fdfffef0010110 0xb8feffff78008088 0x73fffffff0000719 0xb9fffffff800038c

def z1137 : W := mkw 0x75fdfffefc7cbcae 0xbafeffff7e3e5e57 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1138 : W := mkw 0x71fdfffef048a02a 0xb8feffff78245015 0xfdfffffff9f8e01f 0xfefffffffcfc700f

def z1139 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xb6000000c707e7f9 0x5b0000006383f3fc

def z1140 : W := mkw 0xc1efed440fdec000 0x60f7f6a207ef6000 0xedfffe670fffe001 0xf6ffff3387fff000

def z1141 : W := mkw 0x11dc27de40000000 0x08ee13ef20000000 0x51fe0fff00000001 0xa8ff07ff80000000

def z1142 : W := mkw 0x1004362ac0002028 0x08021b1560001014 0x748e7e7fc000e019 0x3a473f3fe000700c

def z1143 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x1bfe01ff0ee01fe0 0x8dff00ff87700ff0

def z1144 : W := mkw 0x507cae9e50688882 0xa83e574f28344441 0x407e0e1f00e00000 0x203f070f80700000

def z1145 : W := mkw 0x0000000000000000 0x0000000000000000 0xd28e007f06000701 0x6947003f83000380

def z1146 : W := mkw 0x005801d400000000 0x002c00ea00000000 0x507e01ff00000000 0x283f00ff80000000

def z1147 : W := mkw 0x0802000103a00ac0 0x0401000081d00560 0x8a00000009e018e0 0x4500000004f00c70

def z1148 : W := mkw 0x79dd75f6aca01c80 0xbceebafb56500e40 0x09fe71e708e01800 0x84ff38f384700c00

def z1149 : W := mkw 0x704d7426a0000000 0xb826ba1350000000 0x000e700700000000 0x0007380380000000

def z1150 : W := mkw 0x71fdfffef02028a8 0xb8feffff78101454 0xfffffffff9e0f8f9 0xfffffffffcf07c7c

def z1151 : W := mkw 0x5024be2ad0000000 0xa8125f1568000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1152 : W := mkw 0x71fdfffef0488000 0xb8feffff78244000 0xfffffffff9f8f81f 0xfffffffffcfc7c0f

def z1153 : W := mkw 0x1206260b43026268 0x09031305a1813134 0xf68e7e7f0707e7e1 0x7b473f3f8383f3f0

def z1154 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xc68e7e7f0707e7f8 0x63473f3f8383f3fc

def z1155 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xffff81ff0ff81fe1 0xffffc0ff87fc0ff0

def z1156 : W := mkw 0x407cac9400000000 0x203e564a00000000 0x407e0e1f00000000 0x203f070f80000000

def z1157 : W := mkw 0x707dfebef0000000 0xb83eff5f78000000 0x717fff9ff0000001 0xb8bfffcff8000000

def z1158 : W := mkw 0x060200010f175754 0x03010000878babaa 0x0000000006070700 0x0000000003038380

def z1159 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x368e7e7fc607e7f8 0x1b473f3fe303f3fc

def z1160 : W := mkw 0xc1e9c8000cdc8000 0x60f4e400066e4000 0xedf1fe000fffe001 0xf6f8ff0007fff000

def z1161 : W := mkw 0x301437fef0000000 0x980a1bff78000000 0x108e71fff0000000 0x084738fff8000000

def z1162 : W := mkw 0x75fdefde7c141404 0xbafef7ef3e0a0a02 0x497f8f9f38181806 0xa4bfc7cf9c0c0c03

def z1163 : W := mkw 0x0858009400a00880 0x042c004a00500440 0x407e001f00e00000 0x203f000f80700000

def z1164 : W := mkw 0xc025ec00005ec000 0x6012f600002f6000 0x2d71fe0008ffe000 0x96b8ff00047ff000

def z1165 : W := mkw 0x51edfe2acc150110 0x28f6ff15660a8088 0xfffffe7fce1f0719 0xffffff3fe70f838c

def z1166 : W := mkw 0x081201d503201ec0 0x040900ea81900f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1167 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x24007e00c607e718 0x12003f006303f38c

def z1168 : W := mkw 0x35857562ac151514 0x1ac2bab1560a8a8a 0x008e706706070700 0x0047383383038380

def z1169 : W := mkw 0x24001160a0011514 0x120008b050008a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1170 : W := mkw 0xc9ebc8010ffc9ec0 0x64f5e40087fe4f60 0x8b7180000ff81fe0 0xc5b8c00007fc0ff0

def z1171 : W := mkw 0x71cd776ee0000000 0xb8e6bbb770000000 0x208e7e67c0000000 0x10473f33e0000000

def z1172 : W := mkw 0x02228a09534be37a 0x01114504a9a5f1bd 0xa6018e00f71fe7fe 0x5300c7007b8ff3ff

def z1173 : W := mkw 0xf1fdfffefc940000 0xf8feffff7e4a0000 0x71fffffff0000001 0xb8fffffff8000000

def z1174 : W := mkw 0x707dfebef0000000 0xb83eff5f78000000 0x407e7e1f00000000 0x203f3f0f80000000

def z1175 : W := mkw 0x75cd7566a0011514 0xbae6bab350008a8a 0x128e71e7f0001f1e 0x094738f3f8000f8f

def z1176 : W := mkw 0x587cae9e50a00880 0xac3e574f28500440 0x407e0e1f00e00000 0x203f070f80700000

def z1177 : W := mkw 0x3005762ae0000000 0x1802bb1570000000 0x708ffe7ff0000001 0x3847ff3ff8000000

def z1178 : W := mkw 0x71edff6ae0000000 0x38f6ffb570000000 0x71fffffff0000001 0xb8fffffff8000000

def z1179 : W := mkw 0x1a1013ffd0213ffa 0x0d0809ffe8109ffd 0x120001fff0001ffe 0x090000fff8000fff

def z1180 : W := mkw 0x71fdfdf6a0000000 0xb8fefefb50000000 0x71ffffff00000001 0xb8ffffff80000000

def z1181 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x500e0e7fc0000000 0x2807073fe0000000

def z1182 : W := mkw 0x0802000103e8aaea 0x0401000081f45575 0x0000000001e0e0e0 0x0000000000f07070

def z1183 : W := mkw 0x083288911fe89ec2 0x041944488ff44f61 0x8b7181803ff81fe6 0xc5b8c0c01ffc0ff3

def z1184 : W := mkw 0x081200910fa01ec0 0x0409004887d00f60 0x9a0001980fe01fe0 0x4d0000cc07f00ff0

def z1185 : W := mkw 0x25c95160ac151514 0x12e4a8b0560a8a8a 0xfffff1e0fe1f1f1f 0xfffff8f07f0f8f8f

def z1186 : W := mkw 0xf1cd7566ac940000 0xf8e6bab3564a0000 0x008e706700000000 0x0047383380000000

def z1187 : W := mkw 0x506cbe2ac0000000 0x28365f1560000000 0x70fe7e7fc0000001 0x387f3f3fe0000000

def z1188 : W := mkw 0x79fdfffefce89c82 0xbcfeffff7e744e41 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z1189 : W := mkw 0x31d813fef0000000 0x98ec09ff78000000 0x108e01fff0000000 0x084700fff8000000

def z1190 : W := mkw 0x1236bebbd36bebfa 0x091b5f5de9b5f5fd 0xff71ff98ffffffff 0xffb8ffcc7fffffff

def z1191 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xad71fe000fffe000 0xd6b8ff0007fff000

def z1192 : W := mkw 0x707dfffef0000000 0xb83effff78000000 0x707ffffff0000000 0x383ffffff8000000

def z1193 : W := mkw 0x085a00950fa01ec0 0x042d004a87d00f60 0xdafe007f0fe01fe1 0x6d7f003f87f00ff0

def z1194 : W := mkw 0x01f88bdc5c001400 0x00fc45ee2e000a00 0xffff8ffffe181f1f 0xffffc7ffff0c0f8f

def z1195 : W := mkw 0x01c801440c001400 0x00e400a206000a00 0x9b8e01e70e001f01 0xcdc700f387000f80

def z1196 : W := mkw 0x51fdee9e5068a8aa 0xa8fef74f28345455 0xedfffe1f09f8e0e1 0xf6ffff0f84fc7070

def z1197 : W := mkw 0x1034bebad068a8aa 0x081a5f5d68345455 0x70fe7e7fc1e0e0e1 0x387f3f3fe0f07070

def z1198 : W := mkw 0x101436bad02028aa 0x080a1b5d68101455 0x728e7ffff00018ff 0x39473ffff8000c7f

def z1199 : W := mkw 0x71cd654620000000 0xb8e6b2a310000000 0x000e000700000000 0x0007000380000000

def z1200 : W := mkw 0x51fdefde50000000 0xa8fef7ef28000000 0x71ffffff00000001 0xb8ffffff80000000

def z1201 : W := mkw 0x71cd776ef0000000 0xb8e6bbb778000000 0x008e7067f0000000 0x00473833f8000000

def z1202 : W := mkw 0x75edfd66ac151514 0xbaf6feb3560a8a8a 0xffffffe7fe1f1f1f 0xfffffff3ff0f8f8f

def z1203 : W := mkw 0x71fdfffef048a028 0xb8feffff78245014 0xfffffffff9f8e0f9 0xfffffffffcfc707c

def z1204 : W := mkw 0x75fdfffefc7d9d96 0xbafeffff7e3ececb 0xfffffffffeff1f1f 0xffffffffff7f8f8f

def z1205 : W := mkw 0x71fdefde70000000 0xb8fef7ef38000000 0x717f8f9ff0000001 0xb8bfc7cff8000000

def z1206 : W := mkw 0x085a01d503a01ec0 0x042d00ea81d00f60 0x407e007f01e007e0 0x203f003f80f003f0

def z1207 : W := mkw 0x71fdfffef02028aa 0xb8feffff78101455 0xfffffffff81818ff 0xfffffffffc0c0c7f

def z1208 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x707e0e1fc0000001 0x383f070fe0000000

def z1209 : W := mkw 0x71fdfffef0002028 0xb8feffff78001014 0x73fffffff00000f9 0xb9fffffff800007c

def z1210 : W := mkw 0x1004362ac0010110 0x08021b1560008088 0x748e7e7fc0070019 0x3a473f3fe003800c

def z1211 : W := mkw 0x71fdfffefc150110 0xb8feffff7e0a8088 0xfffffffffe1f0719 0xffffffffff0f838c

def z1212 : W := mkw 0x71fdfffef0002028 0xb8feffff78001014 0x71fffffff100e0e1 0xb8fffffff8807070

def z1213 : W := mkw 0xf3fdfffef05fe138 0xf9feffff782ff09c 0x75fffffff01fe019 0xbafffffff80ff00c

def z1214 : W := mkw 0x71fdfdf6b0000000 0xb8fefefb58000000 0x51fff1ff30000001 0xa8fff8ff98000000

def z1215 : W := mkw 0x0012009103200ac0 0x0009004881900560 0xd2fe007f07e007e1 0x697f003f83f003f0

def z1216 : W := mkw 0x880200010fded640 0x4401000087ef6b20 0x8c0000000fffe700 0x4600000007fff380

def z1217 : W := mkw 0x507cae9e50200880 0xa83e574f28100440 0x407e0e1f01e000e0 0x203f070f80f00070

def z1218 : W := mkw 0x01d803dc40000000 0x00ec01ee20000000 0x71fe0fffc0000001 0xb8ff07ffe0000000

def z1219 : W := mkw 0x747dfebef0150114 0xba3eff5f780a808a 0x647ffe1ff01f001e 0x323fff0ff80f800f

def z1220 : W := mkw 0x77fdfffef017613c 0xbbfeffff780bb09e 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1221 : W := mkw 0x82228a094fdfe378 0x41114504a7eff1bc 0xff718e18cfffe7f9 0xffb8c70c67fff3fc

def z1222 : W := mkw 0x880200010fb65ec0 0x4401000087db2f60 0x8a0000000fe71fe0 0x4500000007f38ff0

def z1223 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xfffffe00cfffe019 0xffffff0067fff00c

def z1224 : W := mkw 0x01ca01410f801640 0x00e500a087c00b20 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1225 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x60fffe7ff0000000 0x307fff3ff8000000

def z1226 : W := mkw 0x301437fef02028aa 0x980a1bff78101455 0xf68e7ffff100f8ff 0x7b473ffff8807c7f

def z1227 : W := mkw 0x71edff6ef0000000 0xb8f6ffb778000000 0x318fffe7f0000001 0x98c7fff3f8000000

def z1228 : W := mkw 0x71fdefde70000000 0xb8fef7ef38000000 0x407e0e1f00000000 0x203f070f80000000

def z1229 : W := mkw 0x71dd75f6a0000000 0xb8eebafb50000000 0x108e71ff00000000 0x084738ff80000000

def z1230 : W := mkw 0x09db41d50fb41ec0 0x04eda0ea87da0f60 0xdbff81ff0ff81fe1 0xedffc0ff87fc0ff0

def z1231 : W := mkw 0x00021229c3012378 0x00010914e18091bc 0xf68e7e7fc707e7f9 0x7b473f3fe383f3fc

def z1232 : W := mkw 0xf1fdfffefcdc8000 0xf8feffff7e6e4000 0xfdfffffff9f8e001 0xfefffffffcfc7000

def z1233 : W := mkw 0x31d811f6a0000000 0x98ec08fb50000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z1234 : W := mkw 0x41efec00034ac000 0x20f7f60001a56000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1235 : W := mkw 0x51fcafde50000000 0xa8fe57ef28000000 0x417e0f9f00000000 0xa0bf07cf80000000

def z1236 : W := mkw 0x707dee9e70000000 0xb83ef74f38000000 0x407f8e1f30000000 0x203fc70f98000000

def z1237 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0x0070000001e000e0 0x0038000000f00070

def z1238 : W := mkw 0xf5fdfffefcdc9404 0xfafeffff7e6e4a02 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z1239 : W := mkw 0x305813fef0000000 0x982c09ff78000000 0x507e01fff0000000 0x283f00fff8000000

def z1240 : W := mkw 0x01d801d400001400 0x00ec00ea00000a00 0x53fe01ff00001f01 0xa9ff00ff80000f80

def z1241 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0xfbfffffffe071f01 0xfdffffffff038f80

def z1242 : W := mkw 0x080200010fa03ee8 0x0401000087d01f74 0x8e0000000fe0fff8 0x4700000007f07ffc

def z1243 : W := mkw 0x0180014000000000 0x00c000a000000000 0x518e01ff00000001 0xa8c700ff80000000

def z1244 : W := mkw 0x09da01d50fa25ec0 0x04ed00ea87d12f60 0xdffe01ff0fe7ffe1 0xefff00ff87f3fff0

def z1245 : W := mkw 0xc9efed440fded400 0x64f7f6a207ef6a00 0xedfffe000fffe001 0xf6ffff0007fff000

def z1246 : W := mkw 0x704c3566a0000000 0xb8261ab350000000 0x000e006700000000 0x0007003380000000

def z1247 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xff81ffe0ff1fff1f 0xffc0fff07f8fff8f

def z1248 : W := mkw 0x0000000000000000 0x0000000000000000 0x400e001f00000000 0x2007000f80000000

def z1249 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x50fe0e7f00000001 0x287f073f80000000

def z1250 : W := mkw 0x3787776bef17777c 0x1bc3bbb5f78bbbbe 0xbf81ffe0ff1fffff 0xdfc0fff07f8fffff

def z1251 : W := mkw 0x8802000103eacac0 0x4401000081f56560 0x0000000001e0e0e0 0x0000000000f07070

def z1252 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x64fffe0007ffe000 0x327fff0003fff000

def z1253 : W := mkw 0x71edff6ef0000000 0xb8f6ffb778000000 0x008e7e6700000000 0x00473f3380000000

def z1254 : W := mkw 0x21f9dbfcf068a8aa 0x10fcedfe78345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1255 : W := mkw 0xedf9c9d42cfc9c84 0x76fce4ea167e4e42 0x0971818038f81806 0x84b8c0c01c7c0c03

def z1256 : W := mkw 0x61f9c9d430000000 0xb0fce4ea18000000 0x417f819f30000000 0xa0bfc0cf98000000

def z1257 : W := mkw 0x08328a9953e8aaea 0x0419454ca9f45575 0x40700e1801e0e0e0 0x2038070c00f07070

def z1258 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x24007e00c107e0f8 0x12003f006083f07c

def z1259 : W := mkw 0x707cbffef0000000 0xb83e5fff78000000 0x717f8ffff0000001 0xb8bfc7fff8000000

def z1260 : W := mkw 0xc1fdedd4005ec000 0x60fef6ea002f6000 0x75ffffff001fe001 0xbaffffff800ff000

def z1261 : W := mkw 0x0202000103026268 0x0101000081813134 0x860000000100e0f8 0x430000000080707c

def z1262 : W := mkw 0x4078889410000000 0xa03c444a08000000 0x407e001f00000000 0x203f000f80000000

def z1263 : W := mkw 0x0202020943036378 0x01010104a181b1bc 0xa6000e00c707e7f8 0x530007006383f3fc

def z1264 : W := mkw 0x507cae9e50688882 0xa83e574f28344441 0x497f8f9f38f81806 0xa4bfc7cf9c7c0c03

def z1265 : W := mkw 0x01d801d40068a8aa 0x00ec00ea00345455 0xdffe01ff09f8f8ff 0xefff00ff84fc7c7f

def z1266 : W := mkw 0xd07cae9e50c88000 0xe83e574f28644000 0x407e0e1f00e00000 0x203f070f80700000

def z1267 : W := mkw 0x0002000103000240 0x0001000081800120 0x92800060070007e1 0x49400030038003f0

def z1268 : W := mkw 0x31d813fef02028aa 0x98ec09ff78101455 0xdbfe01fff9e018ff 0xedff00fffcf00c7f

def z1269 : W := mkw 0x71fdfffefc800000 0xb8feffff7e400000 0x79fffffff8e00001 0xbcfffffffc700000

def z1270 : W := mkw 0x081625d503225ec0 0x040b12ea81912f60 0xf68e7fff0707ffe1 0x7b473fff8383fff0

def z1271 : W := mkw 0x01f88bdc5c68bcaa 0x00fc45ee2e345e55 0xffff8ffffff8ffff 0xffffc7fffffc7fff

def z1272 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x0000000007e007e0 0x0000000003f003f0

def z1273 : W := mkw 0x121012bad02129ba 0x0908095d681094dd 0x12000198f00018fe 0x090000cc78000c7f

def z1274 : W := mkw 0x081200910fa01ec0 0x0409004887d00f60 0x8b7001800fe01fe0 0xc5b800c007f00ff0

def z1275 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x600e7e1fc0000000 0x30073f0fe0000000

def z1276 : W := mkw 0x71cd7566a0010110 0xb8e6bab350008088 0x008e706706070700 0x0047383383038380

def z1277 : W := mkw 0x21d951f4a0200880 0x10eca8fa50100440 0xfffff1fff9f818ff 0xfffff8fffcfc0c7f

def z1278 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x2d81f1e0fe1f1f1e 0x96c0f8f07f0f8f8f

def z1279 : W := mkw 0x098340010fb41ec0 0x04c1a00087da0f60 0xaf81f0000fff1fe1 0xd7c0f80007ff8ff0

def z1280 : W := mkw 0x71fdfffef0010110 0xb8feffff78008088 0x71fffffff6070701 0xb8fffffffb038380

def z1281 : W := mkw 0x61f9c9d430000000 0xb0fce4ea18000000 0x01ff81e730000000 0x80ffc0f398000000

def z1282 : W := mkw 0x707cbffef0000000 0xb83e5fff78000000 0x407e0e7f00000000 0x203f073f80000000

def z1283 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xfffe71ff0fe71fe1 0xffff38ff87f38ff0

def z1284 : W := mkw 0x085a01d50fa01ec0 0x042d00ea87d00f60 0xda7e01ff0fe01fe0 0x6d3f00ff87f00ff0

def z1285 : W := mkw 0x71fdfffefc001400 0xb8feffff7e000a00 0xfffffffffe181f1f 0xffffffffff0c0f8f

def z1286 : W := mkw 0x73cd776ee0036138 0xb9e6bbb77001b09c 0x248e7e67c007e018 0x12473f33e003f00c

def z1287 : W := mkw 0x00328a995368aaea 0x0019454ca9b45575 0xff718f98fff8ffff 0xffb8c7cc7ffc7fff

def z1288 : W := mkw 0x02328891136bebfa 0x0119444889b5f5fd 0x8f7181803ffffffe 0xc7b8c0c01fffffff

def z1289 : W := mkw 0x0202000103034350 0x010100008181a1a8 0x8600000006070718 0x430000000303838c

def z1290 : W := mkw 0xf225fe2af05fe138 0xf912ff15782ff09c 0x2401fe00f01fe018 0x1200ff00780ff00c

def z1291 : W := mkw 0xe1efec003fdec000 0xf0f7f6001fef6000 0xedfffe003fffe001 0xf6ffff001ffff000

def z1292 : W := mkw 0x1184376ac0000000 0x08c21bb560000000 0x718e7fffc0000001 0xb8c73fffe0000000

def z1293 : W := mkw 0x09ca00010fa01ec0 0x04e5000087d00f60 0xdbfe007f0fe01fe1 0xedff003f87f00ff0

def z1294 : W := mkw 0x09db41d50fb41ec0 0x04eda0ea87da0f60 0xfffff1ffffff1fff 0xfffff8ffffff8fff

def z1295 : W := mkw 0xf1fdfffef0c88000 0xf8feffff78644000 0x71fffffff0e00001 0xb8fffffff8700000

def z1296 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0xf7fffffff1e0e0f9 0xfbfffffff8f0707c

def z1297 : W := mkw 0xf5fdfffef05fc114 0xfafeffff782fe08a 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1298 : W := mkw 0x101436bac0000000 0x080a1b5d60000000 0x71fe7fffc0000001 0xb8ff3fffe0000000

def z1299 : W := mkw 0x0c0200010fb41ec4 0x0601000087da0f62 0x8a0000000ff81fe6 0x4500000007fc0ff3

def z1300 : W := mkw 0x080200010fa25ec0 0x0401000087d12f60 0x8e0000000fe7ffe0 0x4700000007f3fff0

def z1301 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x528e7e7fc707e7f8 0x29473f3fe383f3fc

def z1302 : W := mkw 0x880200010f965640 0x4401000087cb2b20 0x0000000006070700 0x0000000003038380

def z1303 : W := mkw 0x507cbebed068a8aa 0xa83e5f5f68345455 0xf6fe7e7fc1e0e0f9 0x7b7f3f3fe0f0707c

def z1304 : W := mkw 0x11cc362ac0000000 0x08e61b1560000000 0x71fe7e7fc0000001 0xb8ff3f3fe0000000

def z1305 : W := mkw 0x7025fe2af0000000 0xb812ff1578000000 0x208ffe67f0000000 0x1047ff33f8000000

def z1306 : W := mkw 0xc1efec000fded400 0x60f7f60007ef6a00 0xeffffe000fffff01 0xf7ffff0007ffff80

def z1307 : W := mkw 0x00308a9850000000 0x0018454c28000000 0x71ff8ffff0000001 0xb8ffc7fff8000000

def z1308 : W := mkw 0x79cd7566ac801400 0xbce6bab356400a00 0x008e706700000000 0x0047383380000000

def z1309 : W := mkw 0x1226be2bd36bebfa 0x09135f15e9b5f5fd 0xae01fe00fffffffe 0x5700ff007fffffff

def z1310 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xfbff81ffffe01fe1 0xfdffc0fffff00ff0

def z1311 : W := mkw 0x0202020943036378 0x01010104a181b1bc 0x96000018c707e7f8 0x4b00000c6383f3fc

def z1312 : W := mkw 0x75fdfffef0011514 0xbafeffff78008a8a 0xfffffffff8181f1f 0xfffffffffc0c0f8f

def z1313 : W := mkw 0x01d811f480010110 0x00ec08fa40008088 0xf7fe71ffc6070719 0xfbff38ffe303838c

def z1314 : W := mkw 0x79fdfffefc801400 0xbcfeffff7e400a00 0x71fffffff0000001 0xb8fffffff8000000

def z1315 : W := mkw 0x71fdfdf6b0688882 0xb8fefefb58344441 0x09fff1e738f81806 0x84fff8f39c7c0c03

def z1316 : W := mkw 0x1004362ac068a8aa 0x08021b1560345455 0xfe8e7e7fc9f8f8ff 0x7f473f3fe4fc7c7f

def z1317 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x75fffffff1f8e0ff 0xbafffffff8fc707f

def z1318 : W := mkw 0x61f9c9d430688882 0xb0fce4ea18344441 0xdbff81ff39f818e7 0xedffc0ff9cfc0c73

def z1319 : W := mkw 0x01da01d503200ac0 0x00ed00ea81900560 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1320 : W := mkw 0x65c95164ac151514 0xb2e4a8b2560a8a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1321 : W := mkw 0x820200010f976378 0x4101000087cbb1bc 0x860000000707e7f8 0x430000000383f3fc

def z1322 : W := mkw 0x61f9cbdc7068a8aa 0xb0fce5ee38345455 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z1323 : W := mkw 0xad835161afffdfd4 0x56c1a8b0d7ffefea 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1324 : W := mkw 0x7425fe2af0150114 0xba12ff15780a808a 0xf68ffe7ff61f071f 0x7b47ff3ffb0f838f

def z1325 : W := mkw 0x21d811f4a0000000 0x10ec08fa50000000 0x51fe01fff0000001 0xa8ff00fff8000000

def z1326 : W := mkw 0x51edee0a40000000 0x28f6f70520000000 0x61fffe1f00000001 0xb0ffff0f80000000

def z1327 : W := mkw 0x0212009103236bf8 0x010900488191b5fc 0xdf7001980fe7fff9 0xefb800cc07f3fffc

def z1328 : W := mkw 0x820200010fffebfa 0x4101000087fff5fd 0x8e0000000ffffffe 0x4700000007ffffff

def z1329 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xdb7001980fe01fe1 0xedb800cc07f00ff0

def z1330 : W := mkw 0x880200010ffecac0 0x4401000087ff6560 0x8c0000000fffe0e0 0x4600000007fff070

def z1331 : W := mkw 0x0021c800005c8000 0x0010e400002e4000 0xed71fe0009ffe001 0xf6b8ff0004fff000

def z1332 : W := mkw 0x41fdefdc5068a8aa 0x20fef7ee28345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1333 : W := mkw 0x507dee9e50000000 0xa83ef74f28000000 0x607ffe1f00000000 0x303fff0f80000000

def z1334 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x5b7e01ff09e01fe0 0xadbf00ff84f00ff0

def z1335 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0xf7fffffff6070719 0xfbfffffffb03838c

def z1336 : W := mkw 0x71fdfebef0000000 0xb8feff5f78000000 0x61fffe1ff0000001 0xb0ffff0ff8000000

def z1337 : W := mkw 0x25d811f4a0011514 0x12ec08fa50008a8a 0x53fe01fff0001f1f 0xa9ff00fff8000f8f

def z1338 : W := mkw 0x1404362acc151514 0x0a021b15660a8a8a 0xfe8e7e7fce1f1f1f 0x7f473f3fe70f8f8f

def z1339 : W := mkw 0x341437fef0011514 0x9a0a1bff78008a8a 0xf68e7ffff6071f1f 0x7b473ffffb038f8f

def z1340 : W := mkw 0x75fdfffefc7c9c86 0xbafeffff7e3e4e43 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z1341 : W := mkw 0x0000102080000000 0x0000081040000000 0x708e707fc0000001 0x3847383fe0000000

def z1342 : W := mkw 0x82328a995fffebfa 0x4119454caffff5fd 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z1343 : W := mkw 0x71fdfdf6b0000000 0xb8fefefb58000000 0x31fff1e7f0000001 0x98fff8f3f8000000

def z1344 : W := mkw 0x800200010fdec240 0x4001000087ef6120 0x8e0000000fffe7e0 0x4700000007fff3f0

def z1345 : W := mkw 0x1a1012bfc0212bf8 0x0d08095fe01095fc 0x1200007fc00007f8 0x0900003fe00003fc

def z1346 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x208ff067f0000000 0x1047f833f8000000

def z1347 : W := mkw 0x002088000068a8aa 0x0010440000345455 0xff718f80f9f8f8ff 0xffb8c7c07cfc7c7f

def z1348 : W := mkw 0x71fdfffefc140000 0xb8feffff7e0a0000 0x79fffffff8180001 0xbcfffffffc0c0000

def z1349 : W := mkw 0x2d835161affdbffe 0x16c1a8b0d7fedfff 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1350 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x51fe01ff07e007e1 0xa8ff00ff83f003f0

def z1351 : W := mkw 0x101437fec0000000 0x080a1bff60000000 0x708e7fffc0000001 0x38473fffe0000000

def z1352 : W := mkw 0x11cc376ec0000000 0x08e61bb760000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1353 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xcafe007f0fe01fe0 0x657f003f87f00ff0

def z1354 : W := mkw 0x25f9dbfcfc7dbdbe 0x12fcedfe7e3ededf 0xffffffffffffffff 0xffffffffffffffff

def z1355 : W := mkw 0x0026ac00034ac000 0x0013560001a56000 0xe4fe7e0007e7e001 0x727f3f0003f3f000

def z1356 : W := mkw 0x105c36bec0000000 0x082e1b5f60000000 0x70fe7e7fc0000001 0x387f3f3fe0000000

def z1357 : W := mkw 0xd227fe2bcfdfe378 0x6913ff15e7eff1bc 0xae01fe00cfffe7f8 0x5700ff0067fff3fc

def z1358 : W := mkw 0x65fdfdf4ac151514 0x32fefefa560a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1359 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x75fffffff61f071f 0xbafffffffb0f838f

def z1360 : W := mkw 0xc1a5ec000c5ec000 0x60d2f600062f6000 0xedf1fe000fffe001 0xf6f8ff0007fff000

def z1361 : W := mkw 0x01ebc8000fdc8000 0x00f5e40007ee4000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1362 : W := mkw 0x706dfe2ef0000000 0xb836ff1778000000 0x200ffe07f0000000 0x1007ff03f8000000

def z1363 : W := mkw 0x0c1200910fb51fd4 0x0609004887da8fea 0xff718198ffff1fff 0xffb8c0cc7fff8fff

def z1364 : W := mkw 0x001012b8d02129ba 0x0008095c681094dd 0x120001f8f0001ffe 0x090000fc78000fff

def z1365 : W := mkw 0x71fdfdf6b0000000 0xb8fefefb58000000 0x00fe706700000000 0x007f383380000000

def z1366 : W := mkw 0x51fdee9e5068a8aa 0xa8fef74f28345455 0xffffff9ff9f8f8ff 0xffffffcffcfc7c7f

def z1367 : W := mkw 0x2d9351f1afb51fd4 0x16c9a8f8d7da8fea 0xfff1f1f8ffff1fff 0xfff8f8fc7fff8fff

def z1368 : W := mkw 0x000200010f001640 0x0001000087800b20 0x8a0000000f001fe0 0x4500000007800ff0

def z1369 : W := mkw 0x860200010fdff77c 0x4301000087effbbe 0x8e0000000ffffffe 0x4700000007ffffff

def z1370 : W := mkw 0x02020001036bebfa 0x0101000081b5f5fd 0x8600000007e7e7f8 0x4300000003f3f3fc

def z1371 : W := mkw 0x09db41d50fb41ec0 0x04eda0ea87da0f60 0xdbfe71ff0fe71fe1 0xedff38ff87f38ff0

def z1372 : W := mkw 0x41fdedd400688880 0x20fef6ea00344440 0xffffffff09f8f8e1 0xffffffff84fc7c70

def z1373 : W := mkw 0x75cd7566ac151514 0xbae6bab3560a8a8a 0x8e8e70670e1f1f1e 0x47473833870f8f8f

def z1374 : W := mkw 0x1004260a40000000 0x0802130520000000 0x508e0e7f00000001 0x2847073f80000000

def z1375 : W := mkw 0x7dfdfffefcb41c84 0xbefeffff7e5a0e42 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z1376 : W := mkw 0x707cbffef0000000 0xb83e5fff78000000 0x70fe7ffff0000001 0x387f3ffff8000000

def z1377 : W := mkw 0x2db3dbf9fffdbffe 0x16d9edfcfffedfff 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z1378 : W := mkw 0x080200010fa03eea 0x0401000087d01f75 0x8a0000000fe01ffe 0x4500000007f00fff

def z1379 : W := mkw 0x71edfd66a0000000 0xb8f6feb350000000 0x40fe7e6700000000 0x207f3f3380000000

def z1380 : W := mkw 0x0002000103000240 0x0001000081800120 0x00000000010000e0 0x0000000000800070

def z1381 : W := mkw 0x19dc37fecca01c80 0x0cee1bff66500e40 0x79fe7fffc8e01801 0xbcff3fffe4700c00

def z1382 : W := mkw 0x61fdedd430000000 0xb0fef6ea18000000 0x71ffffff30000001 0xb8ffffff98000000

def z1383 : W := mkw 0x79fdfffefca01c80 0xbcfeffff7e500e40 0xfbfffffff9e018e1 0xfdfffffffcf00c70

def z1384 : W := mkw 0x7dfdfffefcb51d94 0xbefeffff7e5a8eca 0xfffffffffeff1f1f 0xffffffffff7f8f8f

def z1385 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xf6007e18c707e7f9 0x7b003f0c6383f3fc

def z1386 : W := mkw 0x01d801d400200880 0x00ec00ea00100440 0x51fe01ff01e000e1 0xa8ff00ff80f00070

def z1387 : W := mkw 0x27835161af175754 0x13c1a8b0d78babaa 0x0080706006070700 0x0040383003038380

def z1388 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x208e7e67c0000000 0x10473f33e0000000

def z1389 : W := mkw 0x01c8014400000000 0x00e400a200000000 0x118e01e700000001 0x88c700f380000000

def z1390 : W := mkw 0x0a0200010f835750 0x0501000087c1aba8 0x0000000006070700 0x0000000003038380

def z1391 : W := mkw 0x3607762bef17777c 0x1b03bb15f78bbbbe 0xae01fe00ff1ffffe 0x5700ff007f8fffff

def z1392 : W := mkw 0x75fdfffef0151514 0xbafeffff780a8a8a 0x77fffffff01f1f1f 0xbbfffffff80f8f8f

def z1393 : W := mkw 0x0010009000200880 0x0008004800100440 0xdbfe01ff09e018e1 0xedff00ff84f00c70

def z1394 : W := mkw 0x038340010f176378 0x01c1a000878bb1bc 0xaf81f0000f1fe7f9 0xd7c0f800078ff3fc

def z1395 : W := mkw 0x25c95160ac951514 0x12e4a8b0564a8a8a 0xbff1f1e0feff1f1f 0xdff8f8f07f7f8f8f

def z1396 : W := mkw 0xf7cf7563af975754 0x7be7bab1d7cbabaa 0x008e706706070700 0x0047383383038380

def z1397 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x417f8f9f30000000 0xa0bfc7cf98000000

def z1398 : W := mkw 0x71dd77fef02028aa 0xb8eebbff78101455 0x128e71fff00018fe 0x094738fff8000c7f

def z1399 : W := mkw 0xe5efec002fdec004 0x72f7f60017ef6002 0xedfffe003fffe007 0xf6ffff001ffff003

def z1400 : W := mkw 0x11dc37fecc011510 0x08ee1bff66008a88 0xfffe7fffce071f19 0xffff3fffe7038f8c

def z1401 : W := mkw 0x75fdfffefc141404 0xbafeffff7e0a0a02 0xfbfffffffe181f07 0xfdffffffff0c0f83

def z1402 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf9fffffff9e00001 0xfcfffffffcf00000

def z1403 : W := mkw 0x71edfd66a0000000 0xb8f6feb350000000 0x208ffe6700000000 0x1047ff3380000000

def z1404 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0xd3fe01ff06000701 0xe9ff00ff83000380

def z1405 : W := mkw 0x0002000103000240 0x0001000081800120 0xdbfe007f0fe007e1 0xedff003f87f003f0

def z1406 : W := mkw 0x1224be2ac04be138 0x09125f156025f09c 0x2401fe00c01fe018 0x1200ff00600ff00c

def z1407 : W := mkw 0x51edfc2280000000 0x28f6fe1140000000 0x61fffe6700000001 0xb0ffff3380000000

def z1408 : W := mkw 0xc1edec000cdec000 0x60f6f600066f6000 0xadf1fe000effe001 0xd6f8ff00077ff000

def z1409 : W := mkw 0x71fdfffef0488000 0xb8feffff78244000 0x79fffffff8f80001 0xbcfffffffc7c0000

def z1410 : W := mkw 0xc9fbc9d50ffedec0 0x64fde4ea87ff6f60 0x8f7181800fffffe0 0xc7b8c0c007fffff0

def z1411 : W := mkw 0x0a0200010febfffa 0x0501000087f5fffd 0x8e0000000ffffffe 0x4700000007ffffff

def z1412 : W := mkw 0x0a0200010f837778 0x0501000087c1bbbc 0x860000000707e7f8 0x430000000383f3fc

def z1413 : W := mkw 0xf9fdfffefcfc9c80 0xfcfeffff7e7e4e40 0x79fffffff8f81801 0xbcfffffffc7c0c00

def z1414 : W := mkw 0x01f889d410000000 0x00fc44ea08000000 0x51ff81ff30000001 0xa8ffc0ff98000000

def z1415 : W := mkw 0x1185762acc140000 0x08c2bb15660a0000 0xfd8ffe7fce1f0001 0xfec7ff3fe70f8000

def z1416 : W := mkw 0x41fdedd40c141400 0x20fef6ea060a0a00 0xffffffff0e1f1f01 0xffffffff870f8f80

def z1417 : W := mkw 0x080200010fb41ec0 0x0401000087da0f60 0x8e0000000fff1fe0 0x4700000007ff8ff0

def z1418 : W := mkw 0x1206260b43036378 0x09031305a181b1bc 0x86000e000707e7f8 0x430007000383f3fc

def z1419 : W := mkw 0x01d801d400200880 0x00ec00ea00100440 0x53fe01ff000018e1 0xa9ff00ff80000c70

def z1420 : W := mkw 0x1206260b43026268 0x09031305a1813134 0x00000e000100e0e0 0x0000070000807070

def z1421 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xfff1f1e0ffff1f1f 0xfff8f8f07fff8f8f

def z1422 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xfdffff80ffffe001 0xfeffffc07ffff000

def z1423 : W := mkw 0x09fa8bdd5fe8beea 0x04fd45eeaff45f75 0xff718f98fff8ffff 0xffb8c7cc7ffc7fff

def z1424 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x0200000006001fe0 0x0100000003000ff0

def z1425 : W := mkw 0x101436bad0000000 0x080a1b5d68000000 0x708e7ffff0000001 0x38473ffff8000000

def z1426 : W := mkw 0xc1efed400fded400 0x60f7f6a007ef6a00 0xedffff800ffff801 0xf6ffffc007fffc00

def z1427 : W := mkw 0x2ddb41d52fb41ec4 0x16eda0ea97da0f62 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1428 : W := mkw 0x0058009400000000 0x002c004a00000000 0x517e019f00000001 0xa8bf00cf80000000

def z1429 : W := mkw 0x75fdfffefc351d94 0xbafeffff7e1a8eca 0xffffffffffff1fff 0xffffffffffff8fff

def z1430 : W := mkw 0x1a7eae9f53eaeaea 0x0d3f574fa9f57575 0x407e0e1f01e0e0e0 0x203f070f80f07070

def z1431 : W := mkw 0x73cd7566a0034110 0xb9e6bab35001a088 0x008e706700070000 0x0047383380038000

def z1432 : W := mkw 0x2dd951f4acb41c84 0x16eca8fa565a0e42 0x79fff1fff8f81807 0xbcfff8fffc7c0c03

def z1433 : W := mkw 0x0202102183036378 0x01010810c181b1bc 0x868070600707e7f8 0x434038300383f3fc

def z1434 : W := mkw 0x71edfd66b0000000 0xb8f6feb358000000 0x008ff06730000000 0x0047f83398000000

def z1435 : W := mkw 0x71fdfffef048a02a 0xb8feffff78245015 0xfffffffff818f81f 0xfffffffffc0c7c0f

def z1436 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x508e707f00000001 0x2847383f80000000

def z1437 : W := mkw 0x02328a99536aeaea 0x0119454ca9b57575 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1438 : W := mkw 0x1185762ac0000000 0x08c2bb1560000000 0x718ffe7fc0000001 0xb8c7ff3fe0000000

def z1439 : W := mkw 0x73fdfffef0034110 0xb9feffff7801a088 0x71fffffff0070001 0xb8fffffff8038000

def z1440 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x50fe7ffff0000000 0x287f3ffff8000000

def z1441 : W := mkw 0x2c021161afa11fd4 0x160108b0d7d08fea 0x9a0001e0ffe01ffe 0x4d0000f07ff00fff

def z1442 : W := mkw 0x75fdfffefc011514 0xbafeffff7e008a8a 0xfbfffffffe001f1f 0xfdffffffff000f8f

def z1443 : W := mkw 0x01f889d400000000 0x00fc44ea00000000 0x71ff8fff00000001 0xb8ffc7ff80000000

def z1444 : W := mkw 0xc9fdedd40cfc9c80 0x64fef6ea067e4e40 0x79ffffff08f81801 0xbcffffff847c0c00

def z1445 : W := mkw 0x2dd951f4acb51d94 0x16eca8fa565a8eca 0xfffff1fffeff1f1f 0xfffff8ffff7f8f8f

def z1446 : W := mkw 0x1004240200000000 0x0802120100000000 0x000e000700000000 0x0007000380000000

def z1447 : W := mkw 0x085a009503a00ac0 0x042d004a81d00560 0x40fe007f07e007e0 0x207f003f83f003f0

def z1448 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x417e019f00000000 0xa0bf00cf80000000

def z1449 : W := mkw 0x7227fe2bf3036378 0xb913ff15f981b1bc 0xa601fe00f707e7f8 0x5300ff007b83f3fc

def z1450 : W := mkw 0x507cae9e50488000 0xa83e574f28244000 0x407e0e1f01e0e000 0x203f070f80f07000

def z1451 : W := mkw 0x41dd65d400000000 0x20eeb2ea00000000 0x51fe71ff00000001 0xa8ff38ff80000000

def z1452 : W := mkw 0x02328a99536bebfa 0x0119454ca9b5f5fd 0xc6700e1807e7e7f8 0x6338070c03f3f3fc

def z1453 : W := mkw 0x71cd7566ac001400 0xb8e6bab356000a00 0x9b8e71e70e001f01 0xcdc738f387000f80

def z1454 : W := mkw 0x41efec000f824000 0x20f7f60007c12000 0xedfffe000fe7e001 0xf6ffff0007f3f000

def z1455 : W := mkw 0x7005762ae0000000 0xb802bb1570000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1456 : W := mkw 0x1206362bd303637a 0x09031b15e981b1bd 0xf68e7e7ff707e7ff 0x7b473f3ffb83f3ff

def z1457 : W := mkw 0x359577fefc151514 0x9acabbff7e0a8a8a 0xff8ffffffe1f1f1f 0xffc7ffffff0f8f8f

def z1458 : W := mkw 0x707dfebef068a8aa 0xb83eff5f78345455 0x647ffe1ff1f8e0fe 0x323fff0ff8fc707f

def z1459 : W := mkw 0x3585776aec15353c 0x1ac2bbb5760a9a9e 0xff8fffffff1fffff 0xffc7ffffff8fffff

def z1460 : W := mkw 0x527cae9e50026028 0xa93e574f28013014 0x407e0e1f0000e000 0x203f070f80007000

def z1461 : W := mkw 0x51cd742280000000 0x28e6ba1140000000 0x008e706700000000 0x0047383380000000

def z1462 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x308ffffff0000000 0x1847fffff8000000

def z1463 : W := mkw 0x31c81166a0000000 0x98e408b350000000 0x008e006700000000 0x0047003380000000

def z1464 : W := mkw 0x23835161a3036378 0x11c1a8b0d181b1bc 0xb781f1e0f707e7f9 0xdbc0f8f07b83f3fc

def z1465 : W := mkw 0x01d801d40c800000 0x00ec00ea06400000 0x59fe01ff08e00001 0xacff00ff84700000

def z1466 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0xd3fe01ff010000e1 0xe9ff00ff80800070

def z1467 : W := mkw 0x51fdfebad0000000 0x28feff5d68000000 0x71fffffff0000001 0xb8fffffff8000000

def z1468 : W := mkw 0x3004362af0000000 0x98021b1578000000 0x708e7e7ff0000001 0x38473f3ff8000000

def z1469 : W := mkw 0x2dda01d52fa01ec4 0x16ed00ea97d00f62 0xdbfe01ff3fe01fe7 0xedff00ff9ff00ff3

def z1470 : W := mkw 0x31f89bfef0000000 0x98fc4dff78000000 0x71ff8ffff0000001 0xb8ffc7fff8000000

def z1471 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xf68ffe7ff71fe7ff 0x7b47ff3ffb8ff3ff

def z1472 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xc9fe7e000fe7e001 0xe4ff3f0007f3f000

def z1473 : W := mkw 0x3004376ee0000000 0x98021bb770000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1474 : W := mkw 0x081202995fa03eea 0x0409014cafd01f75 0x9a000198ffe01ffe 0x4d0000cc7ff00fff

def z1475 : W := mkw 0x51fdfffec0000000 0x28feffff60000000 0x71ffffffc0000001 0xb8ffffffe0000000

def z1476 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x517f8ffff0000000 0xa8bfc7fff8000000

def z1477 : W := mkw 0x75cd7566ac141404 0xbae6bab3560a0a02 0x008e706700000000 0x0047383380000000

def z1478 : W := mkw 0x01dc25d400000000 0x00ee12ea00000000 0x71fe7fff00000001 0xb8ff3fff80000000

def z1479 : W := mkw 0x01f88bdc50000000 0x00fc45ee28000000 0x51fe0fff00000001 0xa8ff07ff80000000

def z1480 : W := mkw 0x71edfd66a0000000 0xb8f6feb350000000 0x01fff06700000000 0x80fff83380000000

def z1481 : W := mkw 0x507cbebed0000000 0xa83e5f5f68000000 0x507e0e7fc0000000 0x283f073fe0000000

def z1482 : W := mkw 0x75fdfffefc141404 0xbafeffff7e0a0a02 0x71fffffff0000001 0xb8fffffff8000000

def z1483 : W := mkw 0x099201d10fa01ec0 0x04c900e887d00f60 0xdbf001f80fe01fe1 0xedf800fc07f00ff0

def z1484 : W := mkw 0x65f9d9f4bc151514 0xb2fcecfa5e0a8a8a 0xfffff1fffe1f1f1f 0xfffff8ffff0f8f8f

def z1485 : W := mkw 0x1004260a40000000 0x0802130520000000 0x608e7e1f00000001 0x30473f0f80000000

def z1486 : W := mkw 0x01da01d50f800240 0x00ed00ea87c00120 0xdbfe01ff0fe007e1 0xedff00ff87f003f0

def z1487 : W := mkw 0x0058009400200880 0x002c004a00100440 0xdb7e019f09e018e1 0xedbf00cf84f00c70

def z1488 : W := mkw 0x098201410f801640 0x04c100a087c00b20 0x9b8001e00e001f01 0xcdc000f007000f80

def z1489 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xe6000e000707e7f9 0x730007000383f3fc

def z1490 : W := mkw 0x0c328a995ffdbffe 0x0619454caffedfff 0xff718f98ffffffff 0xffb8c7cc7fffffff

def z1491 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x73fffffff1e0f8ff 0xb9fffffff8f07c7f

def z1492 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xedfffe00ffffe01f 0xf6ffff007ffff00f

def z1493 : W := mkw 0x098201410fe8beea 0x04c100a087f45f75 0xbf8181e0fff8ffff 0xdfc0c0f07ffc7fff

def z1494 : W := mkw 0x51fcafde5068a8aa 0xa8fe57ef28345455 0xffff8ffff9f8f8ff 0xffffc7fffcfc7c7f

def z1495 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0x108e707fc0000000 0x0847383fe0000000

def z1496 : W := mkw 0x080200010fa11fd0 0x0401000087d08fe8 0x8e0000000fe71ff8 0x4700000007f38ffc

def z1497 : W := mkw 0x71edff6ef048a02a 0xb8f6ffb778245015 0x248ffe67f018e01e 0x1247ff33f80c700f

def z1498 : W := mkw 0x1206342383034350 0x09031a11c181a1a8 0xf68e7e7f0707e7e1 0x7b473f3f8383f3f0

def z1499 : W := mkw 0x25d951f4ac351d94 0x12eca8fa561a8eca 0xfffff1ffffff1fff 0xfffff8ffffff8fff

def z1500 : W := mkw 0x09d801d500201ec0 0x04ec00ea80100f60 0xdbfe01ff09e01fe1 0xedff00ff84f00ff0

def z1501 : W := mkw 0x71f9dbfef0000000 0xb8fcedff78000000 0x51ff81fff0000001 0xa8ffc0fff8000000

def z1502 : W := mkw 0x35dd77feec151514 0x1aeebbff760a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1503 : W := mkw 0x1004342280010110 0x08021a1140008088 0x008e706706070700 0x0047383383038380

def z1504 : W := mkw 0x01d8009400000000 0x00ec004a00000000 0x41fe001f00000001 0xa0ff000f80000000

def z1505 : W := mkw 0x71fdfffef0200880 0xb8feffff78100440 0x79fffffff8e01801 0xbcfffffffc700c00

def z1506 : W := mkw 0x019142985c3428aa 0x00c8a14c2e1a1455 0xbf81f198fe1f18ff 0xdfc0f8cc7f0f8c7f

def z1507 : W := mkw 0xf1fdfffefcdec000 0xf8feffff7e6f6000 0x7dfffffff8ffe001 0xbefffffffc7ff000

def z1508 : W := mkw 0x71edfd66a0000000 0xb8f6feb350000000 0x71ffffe7f0000001 0xb8fffff3f8000000

def z1509 : W := mkw 0xf1edfd66acdc8000 0xf8f6feb3566e4000 0x09fff06708f80000 0x84fff833847c0000

def z1510 : W := mkw 0x71fdfffef0688882 0xb8feffff78344441 0x71fffffff0e00001 0xb8fffffff8700000

def z1511 : W := mkw 0x020200010f836378 0x0101000087c1b1bc 0x8e0000000fe7e7f8 0x4700000007f3f3fc

def z1512 : W := mkw 0x75fdfffef05da13e 0xbafeffff782ed09f 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1513 : W := mkw 0x3fcf7567af975754 0x1fe7bab3d7cbabaa 0x008e706706070700 0x0047383383038380

def z1514 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xf78ffffff707e7f9 0xfbc7fffffb83f3fc

def z1515 : W := mkw 0x61fdfdf4a0000000 0x30fefefa50000000 0x71fffffff0000001 0xb8fffffff8000000

def z1516 : W := mkw 0x0206240103036378 0x010312008181b1bc 0xa6007e000707e7f8 0x53003f000383f3fc

def z1517 : W := mkw 0x75fdfffefc5d9514 0xbafeffff7e2eca8a 0xffffffffffffff1f 0xffffffffffffff8f

def z1518 : W := mkw 0x71fdfffef0002028 0xb8feffff78001014 0xfffffffff918f8ff 0xfffffffffc8c7c7f

def z1519 : W := mkw 0x018011608c011510 0x00c008b046008a88 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1520 : W := mkw 0x75fdfffef0213dbe 0xbafeffff78109edf 0x73fffffff0001fff 0xb9fffffff8000fff

def z1521 : W := mkw 0x21815160a0000000 0x10c0a8b050000000 0x718ff1fff0000001 0xb8c7f8fff8000000

def z1522 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xd28e7e7f0707e7e1 0x69473f3f8383f3f0

def z1523 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x73fffffff6071f1f 0xb9fffffffb038f8f

def z1524 : W := mkw 0x29835161afa01ec0 0x14c1a8b0d7d00f60 0xbb81f1e0ffe01fe1 0xddc0f8f07ff00ff0

def z1525 : W := mkw 0xe5efed402fded404 0x72f7f6a017ef6a02 0xffffffe03fffff07 0xfffffff01fffff83

def z1526 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x5b718f98f9f8f8fe 0xadb8c7cc7cfc7c7f

def z1527 : W := mkw 0x8202000103cae268 0x4101000081e57134 0x0000000001e0e0e0 0x0000000000f07070

def z1528 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xd60000180707e7f9 0x6b00000c0383f3fc

def z1529 : W := mkw 0x71dd75f6a0200880 0xb8eebafb50100440 0xdbfe71ff09e018e1 0xedff38ff84f00c70

def z1530 : W := mkw 0x71fdefde70000000 0xb8fef7ef38000000 0x61ffff9f30000001 0xb0ffffcf98000000

def z1531 : W := mkw 0x000200010f800240 0x0001000087c00120 0x8a0000000fe007e0 0x4500000007f003f0

def z1532 : W := mkw 0x898341410ffedec0 0x44c1a0a087ff6f60 0xbf81f1e00fffffe1 0xdfc0f8f007fffff0

def z1533 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xfffe7e7fcfe7e7f9 0xffff3f3fe7f3f3fc

def z1534 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x11fff1fff0000000 0x88fff8fff8000000

def z1535 : W := mkw 0xd3efec030fdec240 0x69f7f60187ef6120 0xedfffe070fffe001 0xf6ffff0387fff000

def z1536 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x60fe7e1f00000001 0x307f3f0f80000000

def z1537 : W := mkw 0x1224be2ad04be13a 0x09125f156825f09d 0x24007e00c007e018 0x12003f006003f00c

def z1538 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0xdbfe01ff0ee01f01 0xedff00ff87700f80

def z1539 : W := mkw 0x8202000103cbe378 0x4101000081e5f1bc 0x8600000007e7e7f8 0x4300000003f3f3fc

def z1540 : W := mkw 0x1034bebad0688882 0x081a5f5d68344441 0x79fffffff8f81807 0xbcfffffffc7c0c03

def z1541 : W := mkw 0x3585776aec151514 0x1ac2bbb5760a8a8a 0x708e7e7fc6070701 0x38473f3fe3038380

def z1542 : W := mkw 0x27835369ef17777c 0x13c1a9b4f78bbbbe 0xff81fff8ff1fffff 0xffc0fffc7f8fffff

def z1543 : W := mkw 0x79fdfffef0a00880 0xbcfeffff78500440 0x71fffffff0e00001 0xb8fffffff8700000

def z1544 : W := mkw 0x09da00950fa00ac0 0x04ed004a87d00560 0xdbfe007f0fe007e1 0xedff003f87f003f0

def z1545 : W := mkw 0x41eded4400000000 0x20f6f6a200000000 0x61fffe6700000001 0xb0ffff3380000000

def z1546 : W := mkw 0x79fdfffef0201c80 0xbcfeffff78100e40 0x71fffffff0001801 0xb8fffffff8000c00

def z1547 : W := mkw 0xf625fe2ae05fe13c 0x7b12ff15702ff09e 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z1548 : W := mkw 0x085a01d503a01ec0 0x042d00ea81d00f60 0xd2fe01ff07e01fe1 0x697f00ff83f00ff0

def z1549 : W := mkw 0x3404376ae0011514 0x1a021bb570008a8a 0x728e7ffff0001f1f 0x39473ffff8000f8f

def z1550 : W := mkw 0x2d8341412fb41ec4 0x16c1a0a097da0f62 0x8b0181803ff81fe6 0xc580c0c01ffc0ff3

def z1551 : W := mkw 0x02020001036aeaea 0x0101000081b57575 0x8e00000009f8f8fe 0x4700000004fc7c7f

def z1552 : W := mkw 0xf5fdfffefcdd9514 0xfafeffff7e6eca8a 0xfffffffffeff1f1f 0xffffffffff7f8f8f

def z1553 : W := mkw 0x507cae9e5048a02a 0xa83e574f28245015 0x647f8e1ff018e01e 0x323fc70ff80c700f

def z1554 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0x640e7e1fc007e018 0x32073f0fe003f00c

def z1555 : W := mkw 0x507cae9e50488000 0xa83e574f28244000 0xed7f8e1f09f8e001 0xf6bfc70f84fc7000

def z1556 : W := mkw 0x09d801d40c801400 0x04ec00ea06400a00 0x51fe01ff00000001 0xa8ff00ff80000000

def z1557 : W := mkw 0x01f88bdc5068a8aa 0x00fc45ee28345455 0x51fe0fff01e0e0e1 0xa8ff07ff80f07070

def z1558 : W := mkw 0x3405762ae0150114 0x1a02bb15700a808a 0x748ffe7ff01f001f 0x3a47ff3ff80f800f

def z1559 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x108e71e7f0000000 0x084738f3f8000000

def z1560 : W := mkw 0x71fdfffefc7ca8aa 0xb8feffff7e3e5455 0xfffffffffffff8ff 0xfffffffffffffc7f

def z1561 : W := mkw 0x880200010feadec0 0x4401000087f56f60 0x8a0000000fe0ffe0 0x4500000007f07ff0

def z1562 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x617f8e1f00000001 0xb0bfc70f80000000

def z1563 : W := mkw 0x00788a9c5068a8aa 0x003c454e28345455 0xff7f8f9ff9f8f8ff 0xffbfc7cffcfc7c7f

def z1564 : W := mkw 0xc1efec010fdec240 0x60f7f60087ef6120 0xeffffe000fffe7e1 0xf7ffff0007fff3f0

def z1565 : W := mkw 0x09b28bd95fe8beea 0x04d945ecaff45f75 0xfff18ff8fff8ffff 0xfff8c7fc7ffc7fff

def z1566 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xf3fffffff6000701 0xf9fffffffb000380

def z1567 : W := mkw 0x71fdfffef0024000 0xb8feffff78012000 0x75fffffff007e001 0xbafffffff803f000

def z1568 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xfffe01ffcfe01ff9 0xffff00ffe7f00ffc

def z1569 : W := mkw 0x081200910fa01ec0 0x0409004887d00f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1570 : W := mkw 0x0000020840000000 0x0000010420000000 0x708e0e7fc0000001 0x3847073fe0000000

def z1571 : W := mkw 0x082288010fe89ec0 0x0411440087f44f60 0xef718e000ff8ffe1 0xf7b8c70007fc7ff0

def z1572 : W := mkw 0x060200010f17777c 0x03010000878bbbbe 0x860000000707e7f8 0x430000000383f3fc

def z1573 : W := mkw 0x507cbebed068a8aa 0xa83e5f5f68345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1574 : W := mkw 0x75dd77fefc151514 0xbaeebbff7e0a8a8a 0x128e71fff6071f1e 0x094738fffb038f8f

def z1575 : W := mkw 0xc1efec0003dec000 0x60f7f60001ef6000 0x65fffe0001ffe001 0xb2ffff0000fff000

def z1576 : W := mkw 0x0212029953236bfa 0x0109014ca991b5fd 0x96000198f707fffe 0x4b0000cc7b83ffff

def z1577 : W := mkw 0x0020880000488000 0x0010440000244000 0xedf1fe000fffe001 0xf6f8ff0007fff000

def z1578 : W := mkw 0x31b5fffaf068a8aa 0x18dafffd78345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1579 : W := mkw 0x1204342280034110 0x09021a114001a088 0x008e706700070000 0x0047383380038000

def z1580 : W := mkw 0x71cd7566a0010110 0xb8e6bab350008088 0xb68e7067c6070719 0x5b473833e303838c

def z1581 : W := mkw 0x0012009103200ac0 0x0009004881900560 0xdb7001980fe01fe1 0xedb800cc07f00ff0

def z1582 : W := mkw 0x75fdfffef07da9be 0xbafeffff783ed4df 0xfffffffff9fff8ff 0xfffffffffcfffc7f

def z1583 : W := mkw 0x75edff6efc151514 0xbaf6ffb77e0a8a8a 0x248ffe67f61f071e 0x1247ff33fb0f838f

def z1584 : W := mkw 0x2ddb41d52fb41ec4 0x16eda0ea97da0f62 0xffff81fffff81fff 0xffffc0fffffc0fff

def z1585 : W := mkw 0x1004260a40002028 0x0802130520001014 0x400e0e1f0100e0e0 0x2007070f80807070

def z1586 : W := mkw 0x71fdfffef0200880 0xb8feffff78100440 0x71fffffff1e000e1 0xb8fffffff8f00070

def z1587 : W := mkw 0x35857562ac151514 0x1ac2bab1560a8a8a 0xbf8ff1e7fe1f1f1f 0xdfc7f8f3ff0f8f8f

def z1588 : W := mkw 0x1034bebad0010110 0x081a5f5d68008088 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1589 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xfe8e7e7fcf1fffff 0x7f473f3fe78fffff

def z1590 : W := mkw 0x75cd7566ac141404 0xbae6bab3560a0a02 0x098ff1e738181806 0x84c7f8f39c0c0c03

def z1591 : W := mkw 0x09da01d503a01ec0 0x04ed00ea81d00f60 0x53fe01ff01e01fe1 0xa9ff00ff80f00ff0

def z1592 : W := mkw 0x51dc25d600000000 0xa8ee12eb00000000 0x51fe01ff00000001 0xa8ff00ff80000000

def z1593 : W := mkw 0xf1fdfffefc5ec000 0xf8feffff7e2f6000 0xfdfffffffe1fe001 0xfeffffffff0ff000

def z1594 : W := mkw 0x09da01d50fb41ec0 0x04ed00ea87da0f60 0xdffe01ff0fff1fe1 0xefff00ff87ff8ff0

def z1595 : W := mkw 0x0c0200010f951754 0x0601000087ca8baa 0x8e0000000e1f1f1e 0x47000000070f8f8f

def z1596 : W := mkw 0xc06eac0003cac000 0x6037560001e56000 0x647e7e0001e7e000 0x323f3f0000f3f000

def z1597 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x70fe7e7fc0000001 0x387f3f3fe0000000

def z1598 : W := mkw 0x71fdfdf6b0000000 0xb8fefefb58000000 0x61ffffe730000001 0xb0fffff398000000

def z1599 : W := mkw 0x01a7ec000f5ec000 0x00d3f60007af6000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1600 : W := mkw 0xf1fdfffef05ee02a 0xf8feffff782f7015 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1601 : W := mkw 0x820200010fdee268 0x4101000087ef7134 0x8c0000000fffe0e0 0x4600000007fff070

def z1602 : W := mkw 0x0802000103a00ac0 0x0401000081d00560 0x8200000007e007e0 0x4100000003f003f0

def z1603 : W := mkw 0xc1efed400fded400 0x60f7f6a007ef6a00 0xffffffe0ffffff1f 0xfffffff07fffff8f

def z1604 : W := mkw 0xf1fdfffef0164000 0xf8feffff780b2000 0x71fffffff0070001 0xb8fffffff8038000

def z1605 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x097001800ee01f00 0x84b800c007700f80

def z1606 : W := mkw 0xc9efec050fdec240 0x64f7f60287ef6120 0xedfffe070fffe001 0xf6ffff0387fff000

def z1607 : W := mkw 0x82020001035fe378 0x4101000081aff1bc 0x86000000071fe7f8 0x43000000038ff3fc

def z1608 : W := mkw 0x35d953fefc151514 0x9aeca9ff7e0a8a8a 0xfffff1fffe1f1f1f 0xfffff8ffff0f8f8f

def z1609 : W := mkw 0x71fdfffef02028aa 0xb8feffff78101455 0xf7fffffff100f8ff 0xfbfffffff8807c7f

def z1610 : W := mkw 0x25d951f4ac151514 0x12eca8fa560a8a8a 0x51fe71ff06070701 0xa8ff38ff83038380

def z1611 : W := mkw 0x505c269e50000000 0xa82e134f28000000 0x000e001f00000000 0x0007000f80000000

def z1612 : W := mkw 0x11fcbffed068a8aa 0x08fe5fff68345455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1613 : W := mkw 0x02329ab9d36bebfa 0x01194d5ce9b5f5fd 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z1614 : W := mkw 0x01d801d40c001400 0x00ec00ea06000a00 0x59fe01ff08001801 0xacff00ff84000c00

def z1615 : W := mkw 0x2ddb51f5afb51fd4 0x16eda8fad7da8fea 0xbff1f1e0ffff1fff 0xdff8f8f07fff8fff

def z1616 : W := mkw 0x080200010f801640 0x0401000087c00b20 0x82000000070007e0 0x41000000038003f0

def z1617 : W := mkw 0x71edfd66a0488000 0xb8f6feb350244000 0xedfffe6709f8e001 0xf6ffff3384fc7000

def z1618 : W := mkw 0xf1cd7566a0164000 0xf8e6bab3500b2000 0x008e706700070000 0x0047383380038000

def z1619 : W := mkw 0x02328a9953036378 0x0119454ca981b1bc 0xf7718f98f707e7f9 0xfbb8c7cc7b83f3fc

def z1620 : W := mkw 0x71fdfffefc68bcaa 0xb8feffff7e345e55 0xfffffffffff8ffff 0xfffffffffffc7fff

def z1621 : W := mkw 0x080200010fe89ec0 0x0401000087f44f60 0x8e0000000ff8ffe0 0x4700000007fc7ff0

def z1622 : W := mkw 0x35b5fffafc151514 0x1adafffd7e0a8a8a 0xfffffffffe1f1f1f 0xffffffffff0f8f8f

def z1623 : W := mkw 0x3206362bf3036378 0x99031b15f981b1bc 0xf68e7e7ff707e7f9 0x7b473f3ffb83f3fc

def z1624 : W := mkw 0x71fdfffef068a8aa 0xb8feffff78345455 0x77fffffff018f8ff 0xbbfffffff80c7c7f

def z1625 : W := mkw 0xd025fe2ac05ec000 0x6812ff15602f6000 0x748ffe7fc01fe001 0x3a47ff3fe00ff000

def z1626 : W := mkw 0x1034ae9a50000000 0x081a574d28000000 0x407e0e1f00000000 0x203f070f80000000

def z1627 : W := mkw 0x504c260e40000000 0xa826130720000000 0x400e0e1f00000000 0x2007070f80000000

def z1628 : W := mkw 0x08328a995fa01ec0 0x0419454cafd00f60 0xfb718f98ffe01fe1 0xfdb8c7cc7ff00ff0

def z1629 : W := mkw 0xedcf7565af975754 0x76e7bab2d7cbabaa 0x008e706706070700 0x0047383383038380

def z1630 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x9bf001e00fe01fe1 0xcdf800f007f00ff0

def z1631 : W := mkw 0x1a06362bcfa37ff8 0x0d031b15e7d1bffc 0xae007e00cfe7fff8 0x57003f0067f3fffc

def z1632 : W := mkw 0x71fdfffef0140000 0xb8feffff780a0000 0x75fffffff01f0001 0xbafffffff80f8000

def z1633 : W := mkw 0x61f9d9f4b0000000 0xb0fcecfa58000000 0x71fff1fff0000001 0xb8fff8fff8000000

def z1634 : W := mkw 0x51fcafde5c001400 0xa8fe57ef2e000a00 0xdbfe0fff0e001f01 0xedff07ff87000f80

def z1635 : W := mkw 0x11d813fec0000000 0x08ec09ff60000000 0x51fe01ffc0000001 0xa8ff00ffe0000000

def z1636 : W := mkw 0x0202000103236bfa 0x010100008191b5fd 0x860000000707fffe 0x430000000383ffff

def z1637 : W := mkw 0x0a02000103a36bf8 0x0501000081d1b5fc 0x8600000007e7e7f8 0x4300000003f3f3fc

def z1638 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x108e01ff00000000 0x084700ff80000000

def z1639 : W := mkw 0x05d801d40c151514 0x02ec00ea060a8a8a 0xdffe01ff0e1f1f1f 0xefff00ff870f8f8f

def z1640 : W := mkw 0x0a02000103a26ae8 0x0501000081d13574 0x0000000001e0e0e0 0x0000000000f07070

def z1641 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x2dfffe000effe000 0x96ffff00077ff000

def z1642 : W := mkw 0x75fdfffef069bdbe 0xbafeffff7834dedf 0xfffffffff9f8ffff 0xfffffffffcfc7fff

def z1643 : W := mkw 0x0c0200010fa11fd4 0x0601000087d08fea 0x8a0000000fe01ffe 0x4500000007f00fff

def z1644 : W := mkw 0x01d803dc40002028 0x00ec01ee20001014 0xf7fe0fffc100e0f9 0xfbff07ffe080707c

def z1645 : W := mkw 0x29db41d52fa01ec0 0x14eda0ea97d00f60 0xdbff81ff3fe01fe1 0xedffc0ff9ff00ff0

def z1646 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0x3681f1e0f61f1f1e 0x1b40f8f07b0f8f8f

def z1647 : W := mkw 0x35d813fefc011514 0x9aec09ff7e008a8a 0xdbfe01fffe001f1f 0xedff00ffff000f8f

def z1648 : W := mkw 0x01c801440c001400 0x00e400a206000a00 0x008e006706000700 0x0047003383000380

def z1649 : W := mkw 0x75fdfffefc151514 0xbafeffff7e0a8a8a 0x7dfffffff81f181f 0xbefffffffc0f8c0f

def z1650 : W := mkw 0x0000000000000000 0x0000000000000000 0xd28e007f010000e1 0x6947003f80800070

def z1651 : W := mkw 0x0202020943036378 0x01010104a181b1bc 0xc6000e180707e7f8 0x6300070c0383f3fc

def z1652 : W := mkw 0xe1efed442fdec000 0xf0f7f6a217ef6000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1653 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xb6807e60c707e7f9 0x5b403f306383f3fc

def z1654 : W := mkw 0x71dd75f6b0000000 0xb8eebafb58000000 0x008e71e730000000 0x004738f398000000

def z1655 : W := mkw 0xf1fdfffef05ec000 0xf8feffff782f6000 0xfdfffffff9ffe001 0xfefffffffcfff000

def z1656 : W := mkw 0x61c9414420000000 0xb0e4a0a210000000 0x008e006700000000 0x0047003380000000

def z1657 : W := mkw 0x020200010f037778 0x010100008781bbbc 0x8e0000000f07fff8 0x470000000783fffc

def z1658 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0x648e7e7fc707e7f8 0x32473f3fe383f3fc

def z1659 : W := mkw 0xc06fec0003dec000 0x6037f60001ef6000 0xed7ffe0009ffe001 0xf6bfff0004fff000

def z1660 : W := mkw 0x507cafde50000000 0xa83e57ef28000000 0x507e0fff00000000 0x283f07ff80000000

def z1661 : W := mkw 0x507cae9e502028aa 0xa83e574f28101455 0x407e0e1f000000e0 0x203f070f80000070

def z1662 : W := mkw 0x71fcbffef0000000 0xb8fe5fff78000000 0x51fe0ffff0000001 0xa8ff07fff8000000

def z1663 : W := mkw 0x61f9cbdc70000000 0xb0fce5ee38000000 0x71ff8ffff0000001 0xb8ffc7fff8000000

def z1664 : W := mkw 0x001001d400000000 0x000800ea00000000 0x508e01ff00000001 0x284700ff80000000

def z1665 : W := mkw 0x71edff6ef0000000 0xb8f6ffb778000000 0x708ffe7ff0000001 0x3847ff3ff8000000

def z1666 : W := mkw 0x0c0200010fb51fd4 0x0601000087da8fea 0x8a0000000fe71fe0 0x4500000007f38ff0

def z1667 : W := mkw 0x1204362ac0036138 0x09021b156001b09c 0x248e7e67c007e018 0x12473f33e003f00c

def z1668 : W := mkw 0x77fdfffefc17753c 0xbbfeffff7e0bba9e 0xfffffffffe1fff1f 0xffffffffff0fff8f

def z1669 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0x0970018009e018e0 0x84b800c004f00c70

def z1670 : W := mkw 0x27835161af175754 0x13c1a8b0d78babaa 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1671 : W := mkw 0x820200010fdfc350 0x4101000087efe1a8 0x8c0000000fffe700 0x4600000007fff380

def z1672 : W := mkw 0x41cd654400000000 0x20e6b2a200000000 0x008e706700000000 0x0047383380000000

def z1673 : W := mkw 0x71fdfffef048a02a 0xb8feffff78245015 0xf7fffffff118e0ff 0xfbfffffff88c707f

def z1674 : W := mkw 0x21c95164a0000000 0x10e4a8b250000000 0x318ff1e7f0000001 0x98c7f8f3f8000000

def z1675 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xf28e7e7fc6000701 0x79473f3fe3000380

def z1676 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xf48e7e7fc6070001 0x7a473f3fe3038000

def z1677 : W := mkw 0x41fdefdc50000000 0x20fef7ee28000000 0x71fffffff0000001 0xb8fffffff8000000

def z1678 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0xda0000180fe01fe1 0x6d00000c07f00ff0

def z1679 : W := mkw 0x51fcafde5068a8aa 0xa8fe57ef28345455 0xdbfe0fff09e0f8e1 0xedff07ff84f07c70

def z1680 : W := mkw 0x820200010f974350 0x4101000087cba1a8 0x0000000006070700 0x0000000003038380

def z1681 : W := mkw 0x1004342280010110 0x08021a1140008088 0xb68e7067c6070719 0x5b473833e303838c

def z1682 : W := mkw 0x75dd77fefc151514 0xbaeebbff7e0a8a8a 0xbf8ff1fffe1f1f1f 0xdfc7f8ffff0f8f8f

def z1683 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xfff18ff8fff8ffff 0xfff8c7fc7ffc7fff

def z1684 : W := mkw 0xc1efed400fded400 0x60f7f6a007ef6a00 0xedfffe600fffe701 0xf6ffff3007fff380

def z1685 : W := mkw 0x02021021836bebfa 0x01010810c1b5f5fd 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1686 : W := mkw 0x1004342280000000 0x08021a1140000000 0x308e7067c0000001 0x18473833e0000000

def z1687 : W := mkw 0x0202102183034350 0x01010810c181a1a8 0xb6807060c6070719 0x5b4038306303838c

def z1688 : W := mkw 0x040200010f151754 0x02010000878a8baa 0x8e0000000f1f1ffe 0x47000000078f8fff

def z1689 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xc9fe007f0fe007e1 0xe4ff003f87f003f0

def z1690 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xfdfffffff8180001 0xfefffffffc0c0000

def z1691 : W := mkw 0x71dd75f6a0000000 0xb8eebafb50000000 0x01fe71e700000000 0x80ff38f380000000

def z1692 : W := mkw 0x71cd776ee0002028 0xb8e6bbb770001014 0xf68e7e7fc100e0f9 0x7b473f3fe080707c

def z1693 : W := mkw 0x507cbebed0010110 0xa83e5f5f68008088 0xf6fe7e7fc6070719 0x7b7f3f3fe303838c

def z1694 : W := mkw 0x0006240003024000 0x0003120001812000 0xedfe7e000fe7e001 0xf6ff3f0007f3f000

def z1695 : W := mkw 0x01f889d410688882 0x00fc44ea08344441 0x59ff81ff38f81807 0xacffc0ff9c7c0c03

def z1696 : W := mkw 0x2df9c9d43cfc9c86 0x16fce4ea1e7e4e43 0x0971818038f81806 0x84b8c0c01c7c0c03

def z1697 : W := mkw 0x1024be2ac0000000 0x08125f1560000000 0x71fffe7fc0000001 0xb8ffff3fe0000000

def z1698 : W := mkw 0x0202000103036378 0x010100008181b1bc 0xa68070000707e7f9 0x534038000383f3fc

def z1699 : W := mkw 0xc9db41d50fb41ec0 0x64eda0ea87da0f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1700 : W := mkw 0x51cd640600000000 0xa8e6b20300000000 0x008e700700000000 0x0047380380000000

def z1701 : W := mkw 0xc227ec01035fe378 0x6113f60081aff1bc 0xa601fe00071fe7f8 0x5300ff00038ff3fc

def z1702 : W := mkw 0x3625fe2af05fe13e 0x1b12ff15782ff09f 0x2401fe00f01fe01e 0x1200ff00780ff00f

def z1703 : W := mkw 0x75cd776eec151514 0xbae6bbb7760a8a8a 0xf68e7e7fc6070719 0x7b473f3fe303838c

def z1704 : W := mkw 0x51fdee9e50000000 0xa8fef74f28000000 0x71ffff9ff0000001 0xb8ffffcff8000000

def z1705 : W := mkw 0x01d803dc502028aa 0x00ec01ee28101455 0x53fe01fff00018ff 0xa9ff00fff8000c7f

def z1706 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x308e7067c0000001 0x18473833e0000000

def z1707 : W := mkw 0x2dc95164ac951514 0x16e4a8b2564a8a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1708 : W := mkw 0x1204260a40026028 0x0902130520013014 0x400e0e1f0000e000 0x2007070f80007000

def z1709 : W := mkw 0x2d835161af951754 0x16c1a8b0d7ca8baa 0x0080706006070700 0x0040383003038380

def z1710 : W := mkw 0x09da01d50fa01ec0 0x04ed00ea87d00f60 0xdbff81ff3ff81fe7 0xedffc0ff9ffc0ff3

def z1711 : W := mkw 0x75cd7566a0150114 0xbae6bab3500a808a 0x248ff067f01f001e 0x1247f833f80f800f

def z1712 : W := mkw 0x1184376acc001400 0x08c21bb566000a00 0xfb8e7fffce001f01 0xfdc73fffe7000f80

def z1713 : W := mkw 0xd07cae9e504ac000 0xe83e574f28256000 0x407e0e1f0000e000 0x203f070f80007000

def z1714 : W := mkw 0x1000122ac0000000 0x0800091560000000 0x508e007fc0000001 0x2847003fe0000000

def z1715 : W := mkw 0x75fdfffefc353dbe 0xbafeffff7e1a9edf 0xfffffffffe1f1fff 0xffffffffff0f8fff

def z1716 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0x497e019f08e01800 0xa4bf00cf84700c00

def z1717 : W := mkw 0x080210218fa11fd0 0x04010810c7d08fe8 0xbe807060cfe71ff9 0x5f40383067f38ffc

def z1718 : W := mkw 0x505c249600000000 0xa82e124b00000000 0x407e001f00000000 0x203f000f80000000

def z1719 : W := mkw 0x01d801d400000000 0x00ec00ea00000000 0x01fe01e700000000 0x80ff00f380000000

def z1720 : W := mkw 0xc9efed450fded640 0x64f7f6a287ef6b20 0xffffffe70fffff01 0xfffffff387ffff80

def z1721 : W := mkw 0x69fbc9d53fa01ec0 0xb4fde4ea9fd00f60 0x8b7181803fe01fe0 0xc5b8c0c01ff00ff0

def z1722 : W := mkw 0x8026ac000fdec000 0x4013560007ef6000 0xedfffe000fffe001 0xf6ffff0007fff000

def z1723 : W := mkw 0x3a1013fff0213ff8 0x9d0809fff8109ffc 0x120001fff0001ff8 0x090000fff8000ffc

def z1724 : W := mkw 0xa7835161afdff77c 0x53c1a8b0d7effbbe 0xbf81f1e0ffffffff 0xdfc0f8f07fffffff

def z1725 : W := mkw 0x11fcbffed0000000 0x08fe5fff68000000 0x71fffffff0000001 0xb8fffffff8000000

def z1726 : W := mkw 0x51fdee9e50000000 0xa8fef74f28000000 0x40fe7e1f00000000 0x207f3f0f80000000

def z1727 : W := mkw 0x0bda01d50fa37ff8 0x05ed00ea87d1bffc 0x8f7001800fe7fff8 0xc7b800c007f3fffc

def z1728 : W := mkw 0xd1fdee9e5cdc8000 0xe8fef74f2e6e4000 0x497f8e1f08f80000 0xa4bfc70f847c0000

def z1729 : W := mkw 0x507cae9e5048a02a 0xa83e574f28245015 0x407e0e1f0000e000 0x203f070f80007000

def z1730 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0xff7f8f9ff818181f 0xffbfc7cffc0c0c0f

def z1731 : W := mkw 0x09d801d40ca01c80 0x04ec00ea06500e40 0xdbfe01ff09e018e1 0xedff00ff84f00c70

def z1732 : W := mkw 0x1004260a40000000 0x0802130520000000 0x700e0e1fc0000001 0x3807070fe0000000

def z1733 : W := mkw 0x02020001034be37a 0x0101000081a5f1bd 0x86000000071fe7fe 0x43000000038ff3ff

def z1734 : W := mkw 0x5024ae0a50000000 0xa812570528000000 0x400e0e1f00000000 0x2007070f80000000

def z1735 : W := mkw 0x09da01d503a00ac0 0x04ed00ea81d00560 0xd3fe01ff07e007e1 0xe9ff00ff83f003f0

def z1736 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x49fffe000fffe000 0xa4ffff0007fff000

def z1737 : W := mkw 0x319577fef0000000 0x98cabbff78000000 0x718ffffff0000001 0xb8c7fffff8000000

def z1738 : W := mkw 0xf1fdfffef04ac000 0xf8feffff78256000 0x71fffffff000e001 0xb8fffffff8007000

def z1739 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x020000000100e7f8 0x01000000008073fc

def z1740 : W := mkw 0x69db41d52fa01ec0 0xb4eda0ea97d00f60 0xdbfe01ff0fe01fe1 0xedff00ff87f00ff0

def z1741 : W := mkw 0x51fcbffed0000000 0xa8fe5fff68000000 0x71fe7fffc0000001 0xb8ff3fffe0000000

def z1742 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x018ff1e730000000 0x80c7f8f398000000

def z1743 : W := mkw 0x020200010f176378 0x01010000878bb1bc 0x8e0000000f1fe7f8 0x47000000078ff3fc

def z1744 : W := mkw 0x707dfebef0000000 0xb83eff5f78000000 0x70fffe7ff0000001 0x387fff3ff8000000

def z1745 : W := mkw 0x1234bebad04be13a 0x091a5f5d6825f09d 0x75fffffff01fe01f 0xbafffffff80ff00f

def z1746 : W := mkw 0x0000020840002028 0x0000010420001014 0xf68e0e7fc100e0f9 0x7b47073fe080707c

def z1747 : W := mkw 0x0812009103a00ac0 0x0409004881d00560 0xdb70019809e018e1 0xedb800cc04f00c70

def z1748 : W := mkw 0x3785776ae017613c 0x1bc2bbb5700bb09e 0x758ffffff01fe01f 0xbac7fffff80ff00f

def z1749 : W := mkw 0x00208a084048a028 0x0010450420245014 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1750 : W := mkw 0x01f88bdc5048a02a 0x00fc45ee28245015 0x75ff8ffff018e01f 0xbaffc7fff80c700f

def z1751 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0x61fffe0007e7e001 0xb0ffff0003f3f000

def z1752 : W := mkw 0x241012b8f02129be 0x1208095c781094df 0x12000198f00018fe 0x090000cc78000c7f

def z1753 : W := mkw 0x880200010ffc9ec0 0x4401000087fe4f60 0x8a0000000ff81fe0 0x4500000007fc0ff0

def z1754 : W := mkw 0x51fdee9e50000000 0xa8fef74f28000000 0x417f8e1f00000000 0xa0bfc70f80000000

def z1755 : W := mkw 0x507cae9e50000000 0xa83e574f28000000 0x517e0f9f00000001 0xa8bf07cf80000000

def z1756 : W := mkw 0x1202122bc3036378 0x09010915e181b1bc 0x86000000c707e7f8 0x430000006383f3fc

def z1757 : W := mkw 0x01d801d40c000000 0x00ec00ea06000000 0xd9fe01ff0e000001 0xecff00ff87000000

def z1758 : W := mkw 0x1004362ac0000000 0x08021b1560000000 0xf28e7e7fc10000e1 0x79473f3fe0800070

def z1759 : W := mkw 0x060200010f175754 0x03010000878babaa 0x8e0000000e1f1f1e 0x47000000070f8f8f

def z1760 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0xcb7000000fe01fe1 0xe5b8000007f00ff0

def z1761 : W := mkw 0x3004376ae0000000 0x18021bb570000000 0x708e7ffff0000001 0x38473ffff8000000

def z1762 : W := mkw 0x01f889d400488000 0x00fc44ea00244000 0xfdff8fff09f8e001 0xfeffc7ff84fc7000

def z1763 : W := mkw 0x00100298402028a8 0x0008014c20101454 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1764 : W := mkw 0x1206362bc3036378 0x09031b15e181b1bc 0xff8e7fffcf07fff9 0xffc73fffe783fffc

def z1765 : W := mkw 0x75fdfffefc141404 0xbafeffff7e0a0a02 0xfffffffff818181f 0xfffffffffc0c0c0f

def z1766 : W := mkw 0xc9efed450fded640 0x64f7f6a287ef6b20 0xfffffe7f0fffe7e1 0xffffff3f87fff3f0

def z1767 : W := mkw 0x0206240103036378 0x010312008181b1bc 0xf68e7e7f0707e7f9 0x7b473f3f8383f3fc

def z1768 : W := mkw 0xc3ebc8010fdfe378 0x61f5e40087eff1bc 0x8f7180000fffe7f8 0xc7b8c00007fff3fc

def z1769 : W := mkw 0xd1edfe2accdc8000 0x68f6ff15666e4000 0x79fffe7fc8f80001 0xbcffff3fe47c0000

def z1770 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0x41ffffff30000000 0xa0ffffff98000000

def z1771 : W := mkw 0x2d835161afb51fd4 0x16c1a8b0d7da8fea 0x8a8070600fe71fe0 0x4540383007f38ff0

def z1772 : W := mkw 0x506cae0a40000000 0x2836570520000000 0x407e0e1f00000000 0x203f070f80000000

def z1773 : W := mkw 0x11dc37fec02028a8 0x08ee1bff60101454 0xfffe7fffc9e0f8f9 0xffff3fffe4f07c7c

def z1774 : W := mkw 0x31dd77fee0000000 0x18eebbff70000000 0x71fffffff0000001 0xb8fffffff8000000

def z1775 : W := mkw 0x507cbebed0000000 0xa83e5f5f68000000 0x40fe7e7f00000000 0x207f3f3f80000000

def z1776 : W := mkw 0x1004362ac0010110 0x08021b1560008088 0x708e7e7fc6070701 0x38473f3fe3038380

def z1777 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0x6d718f98f9f8f8fe 0xb6b8c7cc7cfc7c7f

def z1778 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x040000000607e718 0x020000000303f38c

def z1779 : W := mkw 0xc1cf64000f964000 0x60e7b20007cb2000 0xedfe7e000fe7e001 0xf6ff3f0007f3f000

def z1780 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0x0000000006000700 0x0000000003000380

def z1781 : W := mkw 0x01d801d400200880 0x00ec00ea00100440 0x59fe01ff08e01801 0xacff00ff84700c00

def z1782 : W := mkw 0xf1fdfffefcfca8aa 0xf8feffff7e7e5455 0xfffffffff9f8f8ff 0xfffffffffcfc7c7f

def z1783 : W := mkw 0x0002020943002268 0x00010104a1801134 0xf6000e18c700e7f9 0x7b00070c638073fc

def z1784 : W := mkw 0x25815160ac151514 0x12c0a8b0560a8a8a 0xff81f1f8ff1f1fff 0xffc0f8fc7f8f8fff

def z1785 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x080000000ee01f00 0x0400000007700f80

def z1786 : W := mkw 0x707cbebef0000000 0xb83e5f5f78000000 0x407e0e1ff0000000 0x203f070ff8000000

def z1787 : W := mkw 0x0802000103201ec0 0x0401000081900f60 0x8200000007001fe0 0x4100000003800ff0

def z1788 : W := mkw 0x1024be2ac0488000 0x08125f1560244000 0xfdfffe7fc9f8e001 0xfeffff3fe4fc7000

def z1789 : W := mkw 0xc1efec000fdec000 0x60f7f60007ef6000 0xffffff800ffff801 0xffffffc007fffc00

def z1790 : W := mkw 0x0000000000000000 0x0000000000000000 0x008e006700000000 0x0047003380000000

def z1791 : W := mkw 0x41fdec9400000000 0x20fef64a00000000 0x61fffe1f00000001 0xb0ffff0f80000000

def z1792 : W := mkw 0x278341412f17777c 0x13c1a0a0978bbbbe 0x8f0181803f1ffffe 0xc780c0c01f8fffff

def z1793 : W := mkw 0x08228a095fe8beea 0x04114504aff45f75 0xae018e00fff8fffe 0x5700c7007ffc7fff

def z1794 : W := mkw 0x71fdfffef0488000 0xb8feffff78244000 0x71fffffff1e0e001 0xb8fffffff8f07000

def z1795 : W := mkw 0x71fdfffef0010110 0xb8feffff78008088 0x75fffffff0070019 0xbafffffff803800c

def z1796 : W := mkw 0x0202000103036378 0x010100008181b1bc 0x968000600707e7f9 0x4b4000300383f3fc

def z1797 : W := mkw 0x0202000103024240 0x0101000081812120 0x0000000000000000 0x0000000000000000

def z1798 : W := mkw 0xe5efed402fded404 0x72f7f6a017ef6a02 0xffffff80fffff81f 0xffffffc07ffffc0f

def z1799 : W := mkw 0x59fcafde5ca01c80 0xacfe57ef2e500e40 0x497e0f9f08e01800 0xa4bf07cf84700c00

def z1800 : W := mkw 0x1004362ac0002028 0x08021b1560001014 0x708e7e7fc100e0e1 0x38473f3fe0807070

def z1801 : W := mkw 0x51cc254600000000 0xa8e612a300000000 0x008e006700000000 0x0047003380000000

def z1802 : W := mkw 0x71fdfffefc000000 0xb8feffff7e000000 0xf9fffffffe000001 0xfcffffffff000000

def z1803 : W := mkw 0x080200010fa01ec0 0x0401000087d00f60 0x9a8000600fe01fe1 0x4d40003007f00ff0

def z1804 : W := mkw 0x00308a985068a8aa 0x0018454c28345455 0xfff1ff98fffff8ff 0xfff8ffcc7ffffc7f

def z1805 : W := mkw 0x09ca01450f801640 0x04e500a287c00b20 0xdbfe007f0fe007e1 0xedff003f87f003f0

def z1806 : W := mkw 0xc06fec0003dec000 0x6037f60001ef6000 0xe4fffe0007ffe001 0x727fff0003fff000

def z1807 : W := mkw 0x51fcafde50000000 0xa8fe57ef28000000 0x71ff8ffff0000001 0xb8ffc7fff8000000

def z1808 : W := mkw 0x507cae9e50002028 0xa83e574f28001014 0x407e0e1f0100e0e0 0x203f070f80807070

def z1809 : W := mkw 0x71cd7566a0000000 0xb8e6bab350000000 0x608e7e6700000001 0x30473f3380000000

def z1810 : W := mkw 0x00788a9c50000000 0x003c454e28000000 0x717f8f9ff0000001 0xb8bfc7cff8000000

def z1811 : W := mkw 0x24209960a0499514 0x12104cb05024ca8a 0xff718fe0f9f8ff1f 0xffb8c7f07cfc7f8f

def z1812 : W := mkw 0x0002000103010350 0x00010000818081a8 0x86000000070707f8 0x43000000038383fc

def z1813 : W := mkw 0x73fdfffef0036138 0xb9feffff7801b09c 0xf7fffffff607e719 0xfbfffffffb03f38c

def z1814 : W := mkw 0x1024be2ad0000000 0x08125f1568000000 0x708ffe7ff0000001 0x3847ff3ff8000000

def z1815 : W := mkw 0x71fdefde7068a8aa 0xb8fef7ef38345455 0x497f8f9f39f8f8e6 0xa4bfc7cf9cfc7c73

def z1816 : W := mkw 0x25c95164ac151514 0x12e4a8b2560a8a8a 0x008e706706070700 0x0047383383038380

def z1817 : W := mkw 0x75cd776eec151514 0xbae6bbb7760a8a8a 0xff8ffffffe1f1f1f 0xffc7ffffff0f8f8f

def z1818 : W := mkw 0x51cd762ac0000000 0x28e6bb1560000000 0x708e7e7fc0000001 0x38473f3fe0000000

def z1819 : W := mkw 0x0002000103000240 0x0001000081800120 0xd2000018070007e1 0x6900000c038003f0

def z1820 : W := mkw 0x507cae9e502028aa 0xa83e574f28101455 0x527e0f9ff00018fe 0x293f07cff8000c7f

def z1821 : W := mkw 0x01d811f480000000 0x00ec08fa40000000 0x71fe71ffc0000001 0xb8ff38ffe0000000

def z1822 : W := mkw 0x0202000103236bf8 0x010100008191b5fc 0x8e0000000fe7fff8 0x4700000007f3fffc

def z1823 : W := mkw 0x1014269e50000000 0x880a134f28000000 0x400e0e1f00000000 0x2007070f80000000

def z1824 : W := mkw 0x507cae9e50200880 0xa83e574f28100440 0xdb7e0f9f09e018e1 0xedbf07cf84f00c70

def z1825 : W := mkw 0xc1edec000cdec000 0x60f6f600066f6000 0xed71fe0009ffe001 0xf6b8ff0004fff000

def z1826 : W := mkw 0x0024ac00004ac000 0x0012560000256000 0xed71fe0009ffe001 0xf6b8ff0004fff000

def z1827 : W := mkw 0x71edfe2af0000000 0xb8f6ff1578000000 0x71fffe7ff0000001 0xb8ffff3ff8000000

def z1828 : W := mkw 0x08328a9953e8aaea 0x0419454ca9f45575 0xff718f98f9f8f8ff 0xffb8c7cc7cfc7c7f

def z1829 : W := mkw 0x0002000103000240 0x0001000081800120 0x0000000006000700 0x0000000003000380

def z1830 : W := mkw 0xe5c95160ac951514 0x72e4a8b0564a8a8a 0xbf81f1e0fe1f1f1f 0xdfc0f8f07f0f8f8f

def z1831 : W := mkw 0x71edff6ee0000000 0xb8f6ffb770000000 0x71fffe7fc0000001 0xb8ffff3fe0000000

def z1832 : W := mkw 0x21c95164a0000000 0x10e4a8b250000000 0x008e706700000000 0x0047383380000000

def z1833 : W := mkw 0x71fdfffef0000000 0xb8feffff78000000 0xfbfffffff8001801 0xfdfffffffc000c00

def z1834 : W := mkw 0x51fcafde50000000 0xa8fe57ef28000000 0x40fe0e7f00000000 0x207f073f80000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z4,z5,z7]),(0,[z8,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z10,z2,z3,z5]),(0,[z0,z11,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z12]),(0,[z0,z1,z2,z3,z13,z5,z14])],[(0,[z0,z1,z2,z3,z15,z4,z5]),(0,[z0,z1,z16,z2,z3,z4,z5])],[(0,[z0,z1,z17,z2,z3,z4,z5]),(1,[z0,z18,z1,z2,z3,z4]),(0,[z0,z1,z2,z19,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z21,z5]),(0,[z0,z1,z2,z3,z4,z22,z5]),(0,[z0,z1,z2,z3,z23,z24,z5])],[(0,[z0,z25,z1,z2,z3,z26,z5]),(0,[z0,z1,z2,z3,z4,z5,z27]),(0,[z0,z28,z1,z2,z3,z4,z5])],[(0,[z29,z0,z10,z2,z3,z4,z5]),(0,[z0,z30,z31,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z32,z4,z5])],[(0,[z0,z1,z33,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z34,z20,z5]),(0,[z0,z30,z1,z2,z3,z35,z5]),(0,[z0,z36,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z37,z5]),(0,[z0,z38,z1,z2,z3,z24,z5])],[(0,[z0,z39,z9,z1,z2,z3,z5]),(0,[z0,z1,z40,z41,z2,z3,z5]),(0,[z0,z1,z2,z3,z24,z42,z5]),(0,[z0,z43,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z44,z4,z45])],[(0,[z0,z1,z2,z3,z46,z46,z5]),(0,[z0,z1,z2,z47,z3,z4,z5])],[(0,[z0,z48,z1,z2,z3,z4,z5]),(0,[z0,z39,z25,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z4,z5]),(0,[z0,z49,z50,z2,z3,z4,z5])],[],[],[(1,[z51,z0,z1,z3,z4,z5]),(1,[z0,z52,z2,z3,z4,z5]),(0,[z0,z1,z40,z2,z3,z53,z5])],[(0,[z0,z25,z1,z2,z3,z5,z54])],[(0,[z0,z1,z2,z55,z3,z4,z5]),(0,[z56,z0,z30,z1,z2,z3,z5]),(0,[z57,z0,z1,z2,z3,z20,z5])],[(0,[z0,z58,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z59,z3,z4,z5]),(0,[z0,z1,z2,z3,z13,z4,z60])],[(1,[z61,z1,z33,z3,z4,z5]),(0,[z0,z38,z1,z2,z3,z46,z5]),(0,[z62,z0,z1,z2,z3,z4,z63]),(0,[z0,z1,z2,z3,z4,z45,z63]),(0,[z0,z1,z2,z3,z4,z64,z5])]],
   [[(1,[z0,z1,z2,z3,z65,z5]),(0,[z0,z1,z41,z33,z3,z4,z5]),(0,[z1,z2,z66,z3,z34,z4,z5]),(0,[z0,z1,z2,z3,z67,z4,z60])],[(1,[z0,z68,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z69,z4,z5]),(0,[z70,z0,z49,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z71,z5,z27]),(0,[z0,z50,z1,z2,z3,z24,z5]),(0,[z0,z72,z1,z2,z3,z4,z5])],[(0,[z0,z31,z73,z2,z3,z4,z5]),(0,[z0,z1,z74,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z75,z4,z5]),(0,[z76,z70,z0,z1,z2,z3,z5])],[],[(0,[z77,z0,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z78,z4,z5]),(0,[z0,z79,z1,z2,z3,z4,z5])],[(0,[z0,z1,z80,z2,z3,z4,z5]),(0,[z0,z25,z31,z1,z2,z3,z5]),(0,[z0,z1,z2,z81,z3,z4,z5]),(0,[z0,z1,z2,z82,z3,z24,z5]),(0,[z0,z1,z2,z3,z4,z5,z83])],[(0,[z84,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z85,z35,z5]),(0,[z0,z25,z1,z2,z3,z35,z5]),(0,[z86,z0,z1,z2,z3,z4,z5])],[(0,[z87,z0,z1,z41,z2,z4,z5]),(0,[z77,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z13,z14])],[(0,[z61,z1,z33,z2,z3,z4,z5]),(0,[z87,z0,z1,z2,z3,z35,z5]),(1,[z0,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z4,z53,z5]),(0,[z0,z1,z2,z3,z13,z24,z5]),(0,[z0,z88,z1,z2,z3,z4,z5])],[(0,[z0,z25,z1,z2,z3,z4,z5]),(0,[z0,z89,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z85,z4,z5]),(0,[z0,z90,z1,z2,z3,z4,z5])],[(0,[z0,z91,z31,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z92,z5]),(0,[z0,z9,z1,z2,z3,z93,z5])],[(0,[z87,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z94,z5]),(0,[z0,z50,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z46,z20,z5])],[(0,[z0,z1,z2,z95,z3,z4,z5]),(1,[z0,z1,z96,z2,z3,z5])],[],[(0,[z77,z97,z0,z1,z2,z4,z5]),(0,[z0,z18,z1,z2,z19,z3,z4]),(0,[z0,z91,z1,z2,z3,z4,z5]),(1,[z0,z1,z40,z2,z3,z5]),(0,[z0,z98,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z20,z99,z5])],[(0,[z0,z1,z2,z82,z3,z46,z5])]],
   [[(0,[z0,z1,z2,z3,z100,z46,z5]),(0,[z101,z0,z1,z2,z3,z4,z63]),(1,[z0,z1,z2,z3,z102,z5])],[(1,[z0,z1,z2,z3,z103,z5]),(0,[z0,z1,z2,z3,z104,z4,z5]),(0,[z62,z0,z1,z40,z2,z3,z5]),(0,[z56,z0,z9,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z105,z5]),(0,[z0,z1,z2,z44,z4,z45,z5])],[(0,[z0,z1,z2,z3,z4,z106,z5]),(0,[z0,z1,z2,z3,z13,z46,z5]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z1,z2,z3,z107,z4,z5]),(0,[z108,z0,z1,z2,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z4,z109]),(0,[z0,z110,z1,z2,z3,z4,z5])],[(0,[z0,z111,z1,z2,z3,z4,z5]),(0,[z112,z0,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z113,z4,z5]),(0,[z0,z1,z2,z3,z35,z114,z5]),(0,[z0,z1,z10,z2,z3,z24,z5]),(0,[z0,z1,z40,z2,z115,z3,z5]),(0,[z0,z38,z1,z2,z3,z20,z5])],[(0,[z116,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z117,z19,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z118]),(0,[z0,z1,z2,z3,z24,z119,z5])],[(0,[z0,z1,z2,z3,z4,z5,z120]),(0,[z0,z1,z2,z121,z3,z4,z5]),(0,[z0,z98,z1,z2,z3,z4,z54])],[(0,[z112,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z122,z5]),(0,[z0,z123,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z124,z3,z26,z5]),(0,[z0,z1,z2,z3,z4,z5,z125]),(0,[z0,z1,z126,z2,z3,z4,z5]),(0,[z0,z98,z1,z2,z3,z24,z5])],[(0,[z0,z1,z40,z2,z44,z3,z5]),(0,[z0,z79,z9,z1,z2,z3,z5])],[(0,[z0,z127,z1,z2,z3,z4,z5]),(0,[z0,z1,z128,z2,z3,z4,z5]),(0,[z0,z1,z2,z115,z3,z4,z129])],[(0,[z0,z1,z40,z2,z3,z5,z109]),(0,[z86,z0,z9,z1,z2,z3,z5])],[(1,[z0,z1,z2,z3,z130,z5]),(0,[z131,z0,z1,z2,z3,z35,z5])],[(0,[z0,z1,z2,z132,z3,z24,z5]),(0,[z0,z1,z40,z2,z3,z133,z5])],[(0,[z0,z73,z2,z3,z26,z4,z5]),(0,[z134,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z10,z2,z3,z46,z5]),(0,[z77,z0,z25,z1,z2,z3,z5])],[(0,[z131,z0,z1,z2,z3,z4,z5]),(0,[z70,z0,z30,z1,z2,z3,z5]),(0,[z0,z135,z1,z2,z3,z4,z5]),(1,[z0,z28,z1,z2,z3,z5])],[(0,[z0,z25,z25,z1,z2,z3,z5])]],
   [[(0,[z0,z1,z40,z2,z3,z114,z5])],[(1,[z97,z1,z2,z66,z4,z5]),(1,[z0,z1,z2,z3,z46,z5]),(0,[z0,z98,z1,z2,z3,z46,z5]),(0,[z62,z1,z2,z3,z4,z5,z63]),(0,[z0,z39,z1,z2,z3,z136,z5]),(0,[z0,z1,z2,z137,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z42,z5]),(0,[z0,z1,z2,z44,z3,z24,z5])],[(0,[z0,z39,z1,z2,z3,z35,z5]),(0,[z101,z0,z1,z40,z2,z3,z5]),(1,[z0,z1,z138,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z71,z5])],[(0,[z0,z1,z2,z3,z4,z139,z5]),(0,[z0,z1,z2,z82,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z27,z109])],[(0,[z70,z56,z0,z1,z3,z4,z5]),(0,[z0,z50,z2,z3,z26,z4,z5]),(0,[z0,z91,z25,z1,z2,z3,z5])],[(0,[z0,z140,z1,z2,z3,z4,z5]),(0,[z141,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z132,z3,z46,z5]),(1,[z0,z1,z2,z3,z142,z5]),(1,[z0,z9,z1,z40,z3,z5]),(0,[z0,z1,z2,z3,z13,z20,z5])],[(0,[z0,z1,z2,z3,z4,z5,z143]),(1,[z0,z1,z144,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z145,z5]),(0,[z0,z38,z1,z2,z24,z4,z5])],[(0,[z0,z1,z2,z146,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z5,z63]),(0,[z0,z1,z147,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z148,z3,z5])],[(1,[z149,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z150,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z151,z5])],[(0,[z0,z1,z2,z44,z3,z46,z5]),(0,[z101,z0,z1,z2,z3,z24,z5]),(0,[z0,z9,z1,z2,z3,z152,z5])],[(0,[z112,z61,z1,z2,z3,z4,z5]),(0,[z112,z0,z25,z1,z2,z3,z5]),(0,[z0,z153,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z114,z5]),(0,[z0,z1,z40,z10,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z154,z5])],[(0,[z0,z1,z155,z2,z3,z4,z5]),(0,[z156,z0,z1,z2,z3,z4,z5])],[(0,[z0,z157,z1,z2,z3,z4,z5]),(0,[z70,z0,z1,z10,z3,z4,z5]),(0,[z158,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z159,z5,z109])]],
   [[(0,[z0,z25,z1,z2,z3,z5,z160]),(0,[z0,z1,z2,z3,z42,z5,z161]),(0,[z0,z1,z2,z3,z162,z4,z5])],[(0,[z163,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z10,z2,z3,z20,z5]),(0,[z0,z30,z1,z2,z3,z5,z27])],[(0,[z29,z0,z1,z2,z3,z35,z5]),(0,[z0,z1,z33,z3,z85,z4,z5]),(0,[z164,z0,z1,z2,z3,z4,z5]),(0,[z0,z165,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z166,z4,z5]),(0,[z70,z0,z9,z1,z2,z3,z5]),(0,[z0,z135,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z167,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z60,z5])],[(0,[z0,z1,z2,z3,z4,z5,z168])],[(0,[z0,z1,z2,z3,z46,z60,z5]),(0,[z131,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z169,z5]),(0,[z0,z1,z2,z115,z3,z4,z170])],[(0,[z29,z0,z1,z2,z3,z4,z5]),(0,[z29,z0,z30,z1,z2,z3,z5]),(0,[z101,z0,z1,z2,z3,z46,z5]),(0,[z70,z0,z1,z3,z4,z42,z5]),(1,[z0,z1,z2,z3,z20,z5]),(0,[z0,z98,z1,z2,z3,z20,z5])],[(0,[z0,z1,z96,z2,z3,z20,z5])],[(0,[z0,z1,z2,z3,z46,z171,z5]),(0,[z0,z30,z1,z172,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z173,z5]),(0,[z0,z174,z1,z2,z3,z4,z5]),(1,[z0,z175,z1,z2,z3,z5])],[(0,[z0,z1,z41,z2,z3,z46,z5]),(0,[z62,z0,z1,z2,z3,z20,z5]),(0,[z101,z0,z1,z2,z3,z176,z5]),(0,[z0,z175,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z177,z4,z5])],[(0,[z178,z0,z1,z2,z3,z4,z5]),(0,[z0,z179,z1,z2,z3,z46,z5]),(0,[z0,z180,z1,z2,z3,z4,z5]),(1,[z0,z1,z40,z3,z93,z5])],[(0,[z0,z1,z2,z132,z3,z20,z5]),(0,[z0,z1,z2,z3,z35,z93,z5]),(0,[z0,z1,z2,z3,z4,z181,z5]),(1,[z0,z1,z3,z4,z5,z118])],[(0,[z0,z9,z182,z1,z2,z3,z5]),(0,[z0,z50,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z183,z4,z5])],[(1,[z0,z1,z2,z184,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z185]),(0,[z0,z186,z1,z2,z3,z4,z5])],[(0,[z187,z0,z1,z2,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z35,z5]),(0,[z0,z50,z31,z2,z3,z4,z5]),(0,[z188,z0,z1,z40,z2,z3,z5])],[(0,[z0,z1,z189,z2,z3,z4,z5]),(1,[z0,z49,z2,z3,z4,z27]),(0,[z0,z1,z190,z2,z3,z24,z5])],[(0,[z29,z191,z1,z2,z3,z4,z5]),(0,[z192,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z193,z20,z5]),(0,[z0,z1,z2,z3,z194,z24,z5])]],
   [[(0,[z195,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z196,z3,z4,z5]),(0,[z0,z1,z197,z2,z19,z3,z5]),(0,[z0,z153,z9,z1,z2,z3,z5]),(0,[z56,z0,z1,z2,z3,z4,z5])],[(0,[z0,z30,z1,z41,z2,z3,z5]),(0,[z0,z1,z2,z3,z198,z5,z27]),(0,[z199,z0,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z20,z5,z54])],[(0,[z0,z200,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z201,z5]),(0,[z0,z9,z38,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z202,z4,z5]),(0,[z70,z0,z1,z19,z3,z4,z5]),(0,[z0,z203,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z5,z14])],[(0,[z0,z1,z2,z204,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z205,z5]),(0,[z0,z1,z2,z3,z4,z5,z206]),(0,[z0,z2,z115,z3,z207,z4,z5]),(0,[z0,z1,z172,z2,z3,z4,z42]),(0,[z0,z1,z172,z2,z3,z4,z54])],[(1,[z0,z1,z208,z3,z4,z5]),(0,[z209,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z119,z5])],[(1,[z210,z0,z2,z3,z4,z5]),(0,[z0,z1,z40,z2,z3,z93,z5]),(0,[z0,z1,z172,z2,z3,z24,z5])],[(0,[z211,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z212,z5]),(0,[z0,z25,z1,z172,z2,z3,z5])],[(0,[z29,z0,z9,z1,z2,z3,z5]),(0,[z101,z0,z1,z2,z3,z20,z5])],[(0,[z97,z0,z1,z2,z34,z4,z5]),(0,[z0,z213,z1,z2,z3,z4,z5]),(0,[z214,z0,z1,z2,z3,z24,z5])],[(0,[z29,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z215]),(0,[z0,z1,z2,z3,z24,z45,z5])],[(1,[z29,z191,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z216,z4,z5]),(0,[z0,z1,z2,z3,z4,z42,z27]),(0,[z0,z1,z41,z2,z3,z20,z5])],[(0,[z217,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z67,z24,z5])],[(1,[z0,z1,z2,z3,z218,z5])],[(0,[z219,z0,z1,z2,z3,z4,z5]),(0,[z220,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z221])]],
   [[(0,[z0,z1,z2,z3,z4,z222,z5]),(0,[z0,z223,z1,z2,z3,z4,z5]),(0,[z0,z1,z40,z2,z3,z13,z5])],[(0,[z0,z1,z224,z2,z3,z4,z5]),(0,[z0,z1,z172,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z35,z42,z5]),(0,[z0,z1,z2,z225,z3,z4,z5])],[(0,[z0,z1,z2,z226,z3,z4,z5]),(0,[z131,z227,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z228]),(0,[z0,z9,z1,z2,z3,z145,z5]),(0,[z0,z25,z1,z41,z2,z3,z5]),(0,[z0,z9,z1,z229,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z230,z5]),(1,[z56,z0,z1,z3,z4,z109])],[],[(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z0,z1,z2,z231,z3,z4,z5]),(0,[z0,z1,z2,z3,z232,z4,z5]),(0,[z0,z1,z2,z3,z4,z93,z5]),(0,[z0,z1,z2,z3,z230,z4,z5])],[(1,[z0,z1,z2,z3,z233,z5]),(0,[z0,z1,z2,z3,z4,z5,z234]),(1,[z227,z1,z2,z3,z46,z5]),(0,[z70,z0,z1,z2,z3,z4,z212]),(0,[z0,z1,z235,z2,z3,z24,z5])],[(0,[z0,z68,z1,z73,z2,z3,z5]),(0,[z0,z1,z2,z236,z3,z4,z5]),(0,[z56,z0,z25,z1,z2,z3,z5]),(0,[z237,z0,z9,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z67,z46,z5]),(0,[z238,z0,z30,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z159,z5])],[(0,[z0,z239,z1,z2,z3,z4,z5]),(0,[z240,z0,z1,z2,z3,z4,z5]),(1,[z0,z2,z3,z207,z4,z5]),(0,[z241,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z242,z2,z3,z5])],[(0,[z29,z0,z73,z2,z3,z4,z5]),(0,[z243,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z40,z2,z3,z34,z5]),(0,[z0,z1,z2,z3,z4,z244,z5]),(0,[z0,z1,z2,z3,z24,z24,z5])],[(0,[z0,z245,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z169,z5]),(0,[z0,z1,z2,z3,z246,z4,z5]),(0,[z0,z1,z40,z2,z3,z37,z5])],[(0,[z247,z0,z1,z2,z3,z4,z5]),(0,[z227,z1,z2,z3,z4,z46,z5]),(0,[z70,z0,z1,z2,z3,z35,z5]),(0,[z62,z0,z1,z2,z3,z4,z27]),(0,[z0,z18,z1,z2,z3,z4,z5]),(0,[z0,z39,z1,z2,z3,z4,z215]),(0,[z0,z30,z1,z2,z115,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z248]),(0,[z0,z1,z40,z2,z3,z42,z5]),(0,[z0,z1,z2,z3,z4,z5,z249]),(0,[z0,z1,z2,z44,z3,z105,z5])],[(0,[z0,z1,z40,z2,z132,z3,z5]),(0,[z97,z0,z1,z2,z3,z222,z5]),(0,[z0,z1,z2,z3,z35,z5,z250]),(0,[z0,z1,z40,z2,z2,z3,z5]),(0,[z0,z251,z1,z2,z3,z4,z5])]],
   [[(0,[z252,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z253,z3,z5])],[(0,[z70,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z254,z5])],[(0,[z0,z50,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z20,z255,z5]),(0,[z0,z1,z2,z44,z3,z4,z54])],[(0,[z256,z0,z1,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z44,z3,z5]),(1,[z0,z1,z2,z3,z183,z5])],[(0,[z0,z1,z2,z3,z4,z257,z5]),(0,[z0,z1,z2,z117,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z258]),(0,[z0,z1,z2,z3,z259,z24,z5])],[(0,[z0,z30,z1,z2,z3,z5,z109]),(0,[z0,z1,z40,z2,z3,z260,z5]),(0,[z0,z1,z172,z2,z3,z20,z5])],[(0,[z0,z1,z261,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z46,z5]),(0,[z262,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z263,z4,z5])],[(0,[z0,z1,z264,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z265]),(0,[z0,z1,z2,z3,z266,z4,z5]),(0,[z0,z1,z2,z115,z3,z24,z5])],[(0,[z0,z1,z2,z267,z3,z4,z5])],[(0,[z149,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z198,z5])],[(0,[z0,z1,z268,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z3,z114,z5]),(0,[z0,z1,z2,z269,z3,z4,z5]),(0,[z0,z1,z2,z3,z270,z4,z5]),(0,[z0,z1,z2,z3,z4,z42,z5]),(0,[z0,z1,z2,z3,z67,z20,z5]),(0,[z0,z1,z271,z2,z3,z4,z5])],[(0,[z0,z2,z3,z26,z4,z5,z27]),(0,[z0,z25,z1,z2,z3,z272,z5]),(0,[z0,z1,z2,z253,z3,z24,z5]),(0,[z0,z1,z2,z3,z4,z273,z5])],[(0,[z0,z1,z2,z3,z274,z4,z5]),(0,[z0,z1,z2,z3,z46,z5,z63]),(0,[z0,z1,z2,z3,z4,z5,z275])],[(0,[z0,z1,z242,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z276,z4,z5])],[(0,[z277,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z5,z14])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z278])],[(0,[z0,z279,z191,z1,z2,z3,z5]),(0,[z0,z1,z2,z115,z3,z46,z5]),(0,[z0,z49,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z4,z280,z5])],[(0,[z0,z1,z2,z3,z281,z35,z5])],[(0,[z282,z0,z1,z2,z3,z24,z5]),(1,[z0,z1,z2,z3,z283,z5])],[(0,[z0,z1,z2,z3,z26,z35,z5]),(0,[z284,z0,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z44,z3,z5]),(0,[z0,z1,z2,z3,z285,z4,z5])],[(0,[z0,z1,z2,z3,z281,z4,z5]),(0,[z0,z1,z286,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z287,z4,z5]),(0,[z51,z0,z1,z3,z4,z5,z27]),(0,[z0,z1,z2,z3,z4,z152,z5])],[(0,[z0,z25,z1,z2,z3,z71,z5]),(0,[z0,z25,z1,z2,z3,z5,z109]),(0,[z0,z9,z1,z2,z3,z45,z5]),(0,[z0,z9,z1,z2,z3,z67,z5]),(0,[z0,z1,z2,z3,z4,z5,z288])],[(0,[z0,z30,z1,z73,z2,z3,z5]),(0,[z0,z1,z2,z19,z3,z35,z5]),(0,[z70,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z26,z4,z5])],[(0,[z0,z30,z1,z10,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z289,z5])],[(0,[z0,z1,z2,z3,z4,z5,z250])],[(0,[z0,z1,z73,z2,z3,z24,z5]),(0,[z0,z1,z33,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z34,z35,z5]),(0,[z290,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z19,z3,z4,z5]),(0,[z0,z1,z2,z3,z291,z4,z5]),(1,[z0,z30,z1,z2,z3,z5]),(0,[z0,z98,z30,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z24,z20,z5])],[(0,[z0,z1,z2,z3,z4,z292,z5]),(0,[z0,z49,z1,z2,z3,z46,z5])],[(1,[z0,z293,z1,z2,z3,z5]),(0,[z0,z25,z1,z2,z3,z114,z5]),(0,[z0,z1,z294,z2,z3,z4,z5]),(0,[z262,z0,z25,z1,z2,z3,z5])],[(0,[z282,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z33,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z34,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z5]),(0,[z62,z0,z30,z1,z2,z3,z5])],[(0,[z0,z1,z2,z295,z3,z4,z5]),(0,[z0,z1,z296,z2,z3,z4,z5]),(0,[z0,z9,z1,z40,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z297,z5]),(1,[z0,z1,z2,z3,z298,z5])]],
   [[(1,[z0,z1,z2,z3,z299,z5])],[],[(0,[z0,z1,z2,z44,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z300,z5])],[(0,[z0,z301,z1,z2,z3,z4,z5])],[(0,[z112,z0,z1,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z302,z4,z5]),(0,[z0,z1,z2,z3,z303,z4,z5]),(0,[z0,z1,z2,z3,z193,z4,z5])],[(0,[z0,z25,z1,z2,z3,z5,z27]),(0,[z237,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z115,z3,z20,z5]),(1,[z0,z1,z304,z2,z3,z5]),(0,[z57,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z305,z5]),(1,[z0,z1,z2,z306,z3,z4]),(0,[z0,z1,z2,z3,z46,z5,z54]),(0,[z0,z307,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z66,z3,z257,z5]),(0,[z0,z9,z1,z2,z3,z24,z5])],[(0,[z0,z50,z1,z2,z3,z4,z27])],[(0,[z87,z77,z0,z1,z2,z4,z5]),(0,[z308,z0,z1,z2,z3,z4,z5])],[(0,[z227,z0,z1,z2,z3,z24,z5]),(1,[z0,z1,z309,z2,z3,z5])],[(0,[z0,z1,z2,z3,z34,z310,z5]),(0,[z0,z1,z2,z311,z3,z4,z5]),(0,[z0,z182,z1,z2,z3,z312,z5]),(0,[z0,z25,z2,z3,z260,z4,z5])],[(0,[z0,z313,z1,z2,z3,z4,z5]),(1,[z0,z9,z1,z3,z37,z5])],[(0,[z0,z1,z2,z3,z20,z5,z314]),(0,[z0,z1,z315,z2,z3,z4,z5])],[(1,[z0,z180,z1,z2,z3,z5]),(0,[z101,z0,z30,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z316]),(1,[z0,z9,z1,z2,z3,z5]),(0,[z0,z98,z9,z1,z2,z3,z5])],[(0,[z0,z1,z2,z317,z3,z4,z5]),(0,[z0,z49,z1,z2,z3,z20,z5]),(0,[z0,z1,z235,z40,z2,z3,z5])]],
   [[(0,[z70,z282,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z318,z4,z5]),(1,[z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z319,z5]),(0,[z0,z1,z2,z3,z263,z71,z5])],[(0,[z282,z0,z1,z2,z3,z20,z5]),(0,[z0,z9,z1,z2,z3,z46,z5]),(0,[z62,z0,z9,z1,z2,z3,z5]),(1,[z0,z98,z1,z2,z4,z54])],[(0,[z0,z111,z1,z73,z2,z3,z5]),(0,[z61,z0,z1,z2,z3,z24,z5]),(0,[z0,z320,z1,z2,z3,z4,z5]),(0,[z0,z31,z2,z3,z4,z5,z27]),(0,[z0,z320,z30,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z93,z5]),(0,[z0,z1,z2,z3,z4,z5,z321]),(0,[z0,z1,z2,z3,z4,z322,z5]),(0,[z0,z323,z1,z2,z3,z4,z5])],[(0,[z62,z0,z25,z1,z2,z3,z5]),(0,[z324,z0,z1,z40,z2,z3,z5])],[(0,[z0,z1,z286,z2,z3,z35,z5]),(0,[z0,z1,z2,z325,z3,z4,z5]),(0,[z0,z1,z2,z3,z67,z60,z5])],[(0,[z0,z1,z2,z3,z23,z35,z5]),(0,[z326,z0,z1,z2,z3,z4,z5])],[(0,[z87,z0,z1,z2,z3,z205,z5])],[(0,[z327,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z286,z2,z3,z4,z5])],[(0,[z87,z1,z2,z3,z34,z4,z5]),(0,[z0,z1,z2,z3,z23,z4,z5]),(0,[z0,z38,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z4,z5,z328])],[(1,[z0,z329,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z330,z4,z5])],[(0,[z331,z0,z1,z2,z3,z4,z5]),(0,[z238,z0,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z2,z85,z4,z5])],[(1,[z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z7]),(0,[z0,z1,z2,z3,z4,z5,z332]),(0,[z0,z30,z1,z2,z3,z13,z5]),(0,[z56,z0,z49,z1,z2,z3,z4]),(0,[z0,z38,z1,z2,z3,z4,z5]),(0,[z333,z0,z1,z2,z3,z4,z5])],[(0,[z0,z334,z1,z2,z3,z35,z5]),(0,[z0,z335,z1,z2,z3,z4,z5]),(0,[z56,z0,z182,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z145,z5]),(0,[z0,z1,z2,z336,z3,z4,z5])],[(0,[z0,z1,z337,z2,z3,z4,z5])],[(0,[z0,z338,z1,z2,z3,z4,z5])],[(0,[z0,z334,z1,z2,z3,z4,z5]),(1,[z0,z25,z2,z3,z260,z5]),(0,[z0,z1,z2,z3,z20,z310,z5])]],
   [[(0,[z0,z339,z1,z2,z3,z4,z5]),(0,[z0,z340,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z24,z4,z20,z5]),(0,[z0,z1,z2,z3,z4,z5,z341])],[(0,[z0,z342,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z310,z5]),(0,[z0,z30,z1,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z45,z27])],[(1,[z0,z1,z2,z3,z343,z5]),(0,[z101,z0,z9,z1,z2,z3,z5]),(0,[z56,z101,z0,z1,z2,z3,z4]),(0,[z0,z1,z197,z2,z3,z4,z5])],[(0,[z0,z1,z2,z344,z3,z4,z5]),(0,[z0,z1,z2,z3,z345,z4,z5])],[(0,[z0,z50,z1,z2,z3,z35,z5]),(0,[z62,z0,z1,z2,z3,z4,z114]),(0,[z0,z1,z346,z2,z3,z4,z5]),(0,[z0,z175,z1,z2,z3,z4,z5])],[(0,[z0,z30,z1,z2,z3,z5,z265]),(0,[z0,z1,z2,z347,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z20,z5])],[(0,[z87,z0,z1,z2,z3,z4,z348]),(0,[z0,z1,z2,z3,z35,z45,z5]),(0,[z0,z349,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z2,z115,z4,z5])],[(0,[z61,z0,z1,z33,z3,z4,z5]),(0,[z0,z30,z1,z2,z3,z34,z5]),(0,[z0,z50,z1,z2,z3,z4,z5])],[(0,[z0,z9,z191,z1,z2,z3,z5]),(0,[z210,z0,z2,z132,z3,z4,z5]),(0,[z0,z1,z2,z82,z3,z35,z5]),(1,[z188,z0,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z37,z5]),(0,[z0,z1,z2,z3,z183,z5,z109])],[(0,[z0,z182,z1,z2,z3,z181,z5]),(1,[z0,z39,z2,z26,z4,z5]),(0,[z188,z0,z30,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z42,z5])],[(0,[z0,z30,z1,z2,z132,z3,z5]),(0,[z0,z350,z1,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z150,z3,z5]),(0,[z0,z135,z1,z41,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z351,z5])],[(0,[z0,z1,z2,z3,z13,z35,z5]),(0,[z0,z1,z2,z82,z3,z4,z5]),(0,[z0,z49,z1,z40,z2,z3,z5])],[(0,[z0,z1,z2,z3,z100,z4,z5]),(0,[z0,z1,z2,z352,z3,z35,z5]),(0,[z0,z1,z353,z2,z3,z4,z5]),(0,[z354,z0,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z13,z5]),(0,[z0,z1,z2,z355,z3,z4,z5])],[(0,[z282,z0,z1,z40,z2,z3,z5]),(1,[z0,z1,z2,z3,z356,z5]),(0,[z0,z1,z2,z3,z4,z5,z357]),(0,[z0,z1,z2,z358,z3,z4,z5])],[(0,[z0,z31,z191,z2,z3,z4,z5]),(0,[z359,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z360,z5]),(0,[z0,z1,z2,z361,z3,z4,z5]),(0,[z0,z39,z1,z2,z3,z201,z5]),(0,[z362,z0,z1,z2,z3,z4,z5]),(0,[z0,z363,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z13,z4,z5])],[(0,[z0,z1,z2,z352,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z364]),(0,[z0,z1,z2,z3,z4,z365,z5]),(0,[z0,z1,z366,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z367,z4,z5]),(0,[z0,z1,z2,z3,z4,z368,z5])]],
   [[(0,[z369,z0,z1,z2,z3,z4,z5]),(0,[z70,z29,z0,z2,z3,z4,z5]),(0,[z0,z279,z1,z2,z3,z35,z5]),(0,[z0,z30,z1,z2,z3,z260,z5]),(1,[z0,z1,z41,z115,z4,z5]),(0,[z0,z1,z2,z3,z4,z370,z5]),(0,[z0,z1,z2,z3,z371,z20,z5])],[(1,[z0,z1,z2,z3,z4,z212]),(0,[z0,z372,z1,z2,z3,z4,z5]),(0,[z0,z373,z1,z2,z3,z4,z5]),(0,[z0,z38,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z374,z5]),(0,[z0,z1,z2,z3,z375,z4,z5]),(0,[z0,z98,z1,z2,z4,z5,z54])],[(0,[z0,z1,z2,z3,z94,z4,z5]),(0,[z101,z0,z1,z2,z3,z4,z27]),(0,[z0,z25,z1,z1,z2,z3,z5]),(0,[z0,z25,z1,z2,z115,z3,z5])],[(0,[z0,z279,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z376,z5]),(0,[z0,z279,z30,z1,z2,z3,z5]),(0,[z0,z1,z40,z2,z3,z67,z5])],[(0,[z0,z1,z73,z40,z2,z3,z5]),(0,[z377,z0,z30,z1,z2,z3,z5]),(1,[z0,z378,z1,z2,z3,z5]),(0,[z0,z1,z379,z2,z3,z4,z5])],[],[(0,[z380,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z10,z2,z3,z35,z5]),(0,[z101,z0,z1,z2,z3,z343,z5]),(1,[z101,z1,z2,z3,z4,z114]),(0,[z0,z1,z2,z3,z4,z381,z5]),(0,[z0,z382,z1,z2,z3,z4,z5])],[(0,[z0,z9,z50,z1,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z85,z5]),(0,[z383,z0,z1,z40,z2,z3,z5]),(1,[z0,z186,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z384,z5])],[(0,[z0,z25,z1,z2,z3,z34,z5]),(0,[z0,z385,z1,z2,z3,z4,z5])],[(0,[z386,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z253,z3,z46,z5]),(0,[z0,z387,z1,z2,z3,z4,z5]),(0,[z0,z1,z10,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z37,z5]),(0,[z0,z1,z2,z3,z4,z5,z14])],[(0,[z0,z1,z2,z3,z4,z65,z5]),(1,[z0,z1,z2,z3,z35,z5]),(0,[z0,z98,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z4,z388,z5]),(1,[z0,z1,z2,z3,z389,z5]),(0,[z0,z25,z1,z2,z3,z42,z5]),(0,[z0,z1,z2,z390,z3,z4,z5])],[(0,[z0,z25,z1,z2,z132,z3,z5]),(0,[z0,z1,z2,z3,z20,z71,z5]),(0,[z0,z1,z2,z3,z20,z5,z109])],[(0,[z0,z391,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z392,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z393]),(0,[z0,z1,z2,z3,z4,z71,z45]),(1,[z0,z2,z3,z4,z5,z394]),(0,[z0,z1,z2,z3,z395,z4,z5]),(0,[z0,z1,z2,z3,z396,z4,z5])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z71,z5]),(0,[z62,z0,z1,z2,z3,z35,z5]),(0,[z62,z0,z1,z2,z3,z389,z5]),(0,[z0,z98,z1,z2,z3,z4,z5]),(0,[z0,z1,z397,z2,z3,z4,z5]),(0,[z0,z1,z2,z398,z3,z4,z5])],[(0,[z0,z1,z96,z2,z3,z4,z5])],[(0,[z0,z1,z2,z132,z3,z35,z5]),(1,[z0,z1,z261,z2,z3,z5]),(0,[z0,z391,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z399,z5]),(0,[z0,z1,z172,z2,z3,z4,z109])]],
   [[(0,[z0,z1,z2,z3,z400,z24,z5]),(0,[z0,z1,z2,z3,z4,z45,z5])],[(0,[z0,z1,z2,z401,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z260,z5]),(0,[z402,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z172,z3,z4,z42,z5])],[(0,[z0,z1,z2,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z403,z4,z5]),(0,[z0,z404,z1,z2,z3,z4,z5])],[(0,[z0,z405,z30,z1,z2,z3,z5]),(0,[z0,z1,z2,z115,z3,z283,z5])],[(0,[z227,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z406]),(0,[z0,z1,z40,z2,z3,z24,z5]),(0,[z0,z9,z1,z3,z37,z4,z5])],[(0,[z407,z0,z1,z2,z3,z4,z5]),(0,[z408,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z145,z5])],[(0,[z70,z0,z182,z2,z3,z4,z5]),(0,[z0,z1,z2,z409,z3,z4,z5])],[(0,[z0,z1,z73,z2,z3,z46,z5]),(0,[z0,z1,z2,z44,z3,z4,z5])],[],[(0,[z199,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z410,z4,z5])],[(0,[z0,z1,z2,z3,z20,z5,z27])],[(0,[z0,z25,z1,z73,z2,z3,z5]),(1,[z0,z1,z2,z3,z310,z5]),(0,[z0,z9,z1,z2,z19,z3,z5]),(0,[z0,z1,z2,z3,z4,z105,z5]),(0,[z0,z1,z2,z3,z411,z4,z5])],[(0,[z61,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z46,z5,z27]),(0,[z0,z25,z1,z10,z2,z3,z5]),(0,[z412,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z253,z3,z20,z5])],[(0,[z1,z33,z2,z132,z3,z4,z5]),(0,[z101,z0,z1,z2,z3,z35,z5]),(0,[z0,z1,z40,z2,z3,z5,z328]),(0,[z0,z9,z1,z2,z3,z60,z5]),(0,[z0,z1,z2,z3,z4,z5,z413]),(0,[z0,z1,z2,z253,z4,z20,z5])],[(0,[z0,z1,z414,z2,z3,z4,z5]),(0,[z282,z1,z73,z2,z3,z4,z5]),(0,[z87,z0,z1,z2,z34,z4,z5]),(0,[z0,z1,z2,z415,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z184,z3,z4,z5]),(0,[z0,z1,z2,z416,z3,z4,z5]),(1,[z0,z1,z2,z117,z3,z4]),(0,[z0,z1,z2,z3,z3,z24,z5])],[(0,[z0,z1,z2,z417,z3,z4,z5]),(0,[z0,z1,z41,z2,z3,z35,z5]),(0,[z101,z0,z1,z2,z3,z4,z5]),(0,[z0,z320,z31,z1,z2,z3,z5])],[(0,[z0,z1,z40,z2,z3,z145,z5]),(0,[z0,z1,z418,z2,z3,z4,z5])],[(0,[z0,z98,z25,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z46,z5,z419]),(0,[z0,z49,z30,z1,z2,z3,z5]),(0,[z0,z1,z41,z2,z3,z4,z5])],[(0,[z0,z179,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z420,z5])],[(0,[z0,z49,z10,z2,z3,z4,z5]),(0,[z0,z1,z421,z2,z3,z4,z5])],[(0,[z97,z0,z1,z40,z2,z3,z5]),(0,[z227,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z422,z4,z5]),(0,[z0,z423,z1,z2,z3,z4,z5])],[(0,[z282,z0,z10,z2,z3,z4,z5]),(0,[z62,z0,z1,z2,z3,z420,z5]),(0,[z424,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z263,z5])],[(0,[z0,z1,z2,z3,z207,z4,z5]),(0,[z0,z1,z2,z3,z399,z4,z5])],[],[(0,[z0,z1,z73,z2,z3,z20,z5]),(0,[z0,z191,z1,z2,z3,z4,z425]),(0,[z0,z1,z2,z3,z4,z46,z5]),(0,[z0,z1,z2,z3,z272,z4,z5]),(0,[z426,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z427,z5])],[(0,[z87,z0,z313,z2,z3,z4,z5]),(0,[z0,z1,z2,z428,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z5,z63]),(0,[z0,z1,z366,z2,z3,z26,z5]),(0,[z429,z0,z1,z2,z3,z4,z5])],[(0,[z0,z31,z1,z2,z26,z4,z5])],[(1,[z0,z1,z2,z3,z430,z5]),(0,[z0,z1,z2,z3,z4,z176,z5])],[(0,[z431,z0,z1,z2,z3,z4,z5]),(0,[z61,z0,z1,z2,z3,z46,z5])]],
   [[(0,[z210,z0,z1,z2,z3,z4,z5]),(0,[z97,z0,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z260,z46,z5]),(0,[z0,z1,z40,z2,z253,z3,z5]),(1,[z0,z38,z1,z2,z24,z5])],[(0,[z0,z10,z2,z3,z4,z71,z5]),(0,[z0,z1,z432,z2,z3,z4,z5]),(0,[z433,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z92,z5]),(1,[z0,z1,z2,z3,z434,z5]),(0,[z0,z98,z1,z2,z3,z434,z5])],[(0,[z0,z1,z2,z435,z3,z4,z5]),(0,[z0,z1,z2,z3,z436,z35,z5]),(0,[z0,z1,z2,z3,z437,z35,z5]),(0,[z0,z1,z2,z3,z35,z5,z14]),(0,[z0,z1,z2,z3,z60,z5,z14])],[(0,[z438,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z388,z5]),(1,[z70,z0,z19,z3,z4,z5]),(0,[z0,z39,z1,z2,z26,z4,z5])],[(0,[z0,z1,z2,z3,z4,z439,z5]),(0,[z0,z1,z190,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z436,z4,z5]),(0,[z0,z1,z2,z3,z437,z4,z5])],[(0,[z0,z25,z1,z2,z3,z93,z5]),(0,[z0,z1,z2,z3,z24,z60,z5])],[(0,[z101,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z45,z114])],[(0,[z0,z1,z2,z3,z4,z5,z440]),(0,[z0,z1,z2,z66,z3,z94,z5]),(0,[z0,z30,z1,z2,z253,z3,z5])],[(0,[z0,z1,z2,z3,z441,z4,z5]),(0,[z0,z179,z9,z1,z2,z3,z5]),(0,[z0,z442,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z443,z5]),(0,[z97,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z172,z2,z3,z35,z5]),(0,[z0,z1,z2,z444,z3,z4,z5])],[(0,[z227,z0,z1,z2,z3,z20,z5])],[(0,[z0,z1,z2,z3,z4,z63,z54]),(0,[z188,z0,z1,z2,z3,z4,z5])],[(0,[z0,z9,z1,z2,z82,z3,z5]),(0,[z0,z1,z172,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z3,z20,z5])],[(0,[z0,z1,z2,z3,z4,z445,z5]),(0,[z0,z1,z2,z3,z446,z4,z5]),(0,[z0,z1,z40,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z4,z20,z5])]],
   [[(0,[z0,z1,z2,z3,z67,z35,z5]),(1,[z0,z182,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z447])],[],[(0,[z0,z1,z448,z2,z19,z3,z5]),(0,[z0,z1,z2,z3,z102,z4,z5])],[(0,[z61,z0,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z67,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z449])],[(0,[z0,z1,z2,z66,z3,z24,z5]),(0,[z0,z1,z2,z3,z260,z20,z5]),(0,[z0,z1,z40,z2,z3,z85,z5]),(0,[z0,z1,z2,z3,z450,z4,z5])],[(0,[z451,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z21,z5]),(0,[z0,z1,z2,z148,z3,z4,z5]),(0,[z0,z1,z2,z3,z371,z4,z5]),(0,[z0,z1,z2,z3,z24,z5,z54])],[(0,[z0,z179,z1,z33,z2,z3,z5]),(0,[z452,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z453]),(1,[z0,z1,z2,z3,z4,z215]),(1,[z0,z30,z2,z3,z145,z5]),(0,[z0,z1,z40,z2,z3,z45,z5])],[(0,[z377,z0,z1,z2,z3,z4,z5]),(0,[z454,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z455,z3,z4,z5])],[(0,[z101,z0,z1,z2,z3,z4,z114]),(0,[z0,z49,z1,z2,z3,z4,z27])],[(0,[z0,z2,z82,z3,z26,z4,z5]),(0,[z0,z1,z2,z3,z4,z456,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z0,z457,z1,z2,z3,z4,z5]),(0,[z458,z0,z1,z2,z3,z4,z5]),(0,[z459,z0,z1,z2,z3,z4,z5]),(1,[z0,z460,z2,z3,z4,z5]),(0,[z0,z98,z460,z2,z3,z4,z5])],[(0,[z0,z1,z2,z306,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z461,z5]),(0,[z0,z1,z2,z462,z3,z4,z5]),(0,[z0,z1,z235,z2,z3,z4,z5]),(0,[z463,z0,z1,z2,z3,z24,z5]),(0,[z0,z464,z1,z2,z3,z4,z5])],[(0,[z465,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z136,z5])],[(0,[z0,z182,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z4,z466,z5])],[(0,[z97,z0,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z66,z3,z46,z5]),(1,[z62,z1,z2,z3,z4,z63]),(0,[z0,z30,z1,z2,z3,z67,z5]),(0,[z0,z1,z40,z40,z2,z3,z5]),(0,[z0,z9,z9,z1,z2,z3,z5])],[(0,[z0,z1,z41,z132,z3,z4,z5]),(0,[z0,z1,z2,z295,z132,z3,z4]),(0,[z0,z1,z2,z3,z24,z35,z5]),(0,[z0,z1,z2,z3,z467,z4,z5]),(0,[z0,z1,z3,z37,z4,z93,z5]),(0,[z0,z468,z1,z2,z3,z4,z5]),(0,[z469,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z470,z5]),(0,[z0,z1,z2,z3,z46,z5,z109]),(0,[z1,z2,z3,z35,z4,z46,z5]),(0,[z0,z1,z2,z3,z4,z471,z5])],[],[(0,[z0,z1,z2,z3,z24,z4,z5]),(1,[z0,z1,z2,z3,z411,z5])],[(0,[z0,z1,z2,z3,z356,z46,z5]),(1,[z0,z1,z197,z2,z3,z5])],[(0,[z0,z1,z2,z3,z35,z46,z5]),(0,[z0,z1,z2,z3,z20,z114,z5]),(0,[z0,z1,z2,z3,z4,z472,z5]),(0,[z0,z1,z2,z3,z473,z4,z5])],[(1,[z87,z1,z2,z34,z4,z5]),(0,[z0,z1,z2,z474,z3,z4,z5]),(0,[z463,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z4,z45,z5,z54])],[(0,[z0,z1,z2,z475,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z114,z5]),(0,[z0,z1,z2,z3,z4,z5,z476]),(0,[z0,z30,z182,z1,z2,z3,z5]),(0,[z477,z0,z1,z2,z3,z4,z5]),(0,[z0,z405,z1,z2,z3,z4,z5]),(0,[z478,z0,z1,z2,z3,z4,z5])],[(0,[z29,z0,z191,z2,z3,z4,z5]),(0,[z0,z479,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z44,z3,z35,z5]),(0,[z0,z9,z1,z2,z3,z5,z63])],[(0,[z252,z0,z1,z2,z132,z4,z5]),(0,[z0,z9,z1,z2,z66,z3,z5]),(0,[z0,z480,z1,z2,z3,z35,z5]),(0,[z70,z0,z2,z3,z4,z71,z5]),(0,[z0,z481,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z482,z46,z5]),(0,[z0,z1,z2,z3,z35,z142,z5]),(0,[z0,z1,z2,z3,z4,z5,z221])],[(0,[z0,z1,z2,z3,z4,z483,z5]),(0,[z0,z1,z2,z115,z3,z35,z5])],[(0,[z0,z9,z1,z33,z2,z3,z5]),(0,[z0,z480,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z484,z3,z4,z5]),(0,[z0,z1,z2,z485,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z486])],[(0,[z62,z0,z1,z2,z3,z4,z71])],[(0,[z0,z1,z2,z3,z360,z4,z5]),(0,[z0,z1,z2,z115,z3,z4,z5]),(0,[z0,z487,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z488]),(0,[z0,z1,z2,z3,z4,z5,z489]),(0,[z101,z1,z2,z3,z4,z114,z5]),(0,[z0,z30,z38,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z5,z161]),(0,[z490,z0,z1,z2,z3,z4,z5])],[(1,[z0,z342,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z115,z3,z399,z5]),(0,[z0,z1,z2,z3,z4,z5,z491]),(0,[z0,z1,z2,z3,z4,z5,z492])]],
   [[(1,[z76,z0,z1,z2,z3,z5])],[(0,[z0,z191,z1,z2,z3,z24,z5]),(0,[z0,z1,z493,z2,z3,z4,z5]),(0,[z0,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z40,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z4,z5,z494]),(0,[z62,z0,z1,z172,z2,z3,z4]),(0,[z0,z1,z448,z2,z3,z4,z5]),(0,[z0,z1,z2,z495,z3,z4,z5])],[(0,[z0,z1,z2,z66,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z5,z496]),(0,[z0,z1,z2,z3,z218,z4,z5])],[(0,[z0,z1,z497,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z67,z60])],[(1,[z0,z245,z1,z2,z3,z4]),(0,[z0,z49,z1,z2,z3,z35,z5]),(0,[z0,z9,z1,z2,z3,z5,z498]),(0,[z0,z1,z2,z3,z4,z499,z5]),(0,[z0,z1,z2,z3,z4,z5,z500])],[(0,[z0,z1,z2,z3,z501,z4,z5])],[(0,[z282,z0,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z103,z4,z5]),(0,[z76,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z502,z5]),(0,[z0,z25,z182,z1,z2,z3,z5]),(0,[z0,z39,z1,z2,z3,z4,z365]),(0,[z0,z9,z1,z2,z3,z26,z5]),(0,[z0,z49,z1,z2,z3,z4,z5]),(0,[z0,z503,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z130,z5]),(0,[z0,z1,z261,z2,z132,z3,z5]),(0,[z0,z1,z2,z3,z35,z20,z5]),(0,[z0,z1,z2,z3,z136,z4,z5]),(0,[z56,z0,z1,z2,z3,z4,z45]),(0,[z0,z504,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z60,z5])],[(0,[z282,z0,z1,z2,z3,z4,z5]),(0,[z282,z0,z30,z1,z2,z3,z5]),(0,[z0,z1,z329,z2,z3,z4,z5]),(0,[z0,z1,z505,z2,z3,z4,z5]),(0,[z51,z0,z1,z2,z3,z4,z5]),(0,[z463,z0,z1,z2,z3,z20,z5])],[],[(0,[z0,z191,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z4,z171,z5]),(0,[z0,z506,z1,z2,z3,z4,z5])],[(0,[z0,z25,z373,z1,z2,z3,z5]),(0,[z477,z0,z25,z1,z2,z3,z5]),(0,[z77,z0,z1,z2,z3,z507,z5])],[(0,[z508,z0,z1,z2,z3,z4,z5]),(0,[z509,z0,z1,z2,z3,z4,z5]),(0,[z101,z0,z1,z2,z3,z4,z71]),(0,[z0,z30,z1,z2,z3,z145,z5]),(0,[z510,z0,z1,z2,z3,z4,z5])],[(0,[z0,z245,z1,z2,z3,z34,z4]),(0,[z0,z481,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z129]),(0,[z0,z511,z1,z2,z3,z4,z5]),(0,[z0,z98,z1,z2,z44,z4,z5])],[]],
   [[(0,[z0,z512,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z272,z5]),(0,[z0,z9,z1,z2,z3,z5,z54])],[(1,[z0,z72,z1,z2,z3,z5])],[(1,[z0,z1,z2,z3,z513,z5]),(0,[z87,z0,z1,z2,z3,z24,z5]),(0,[z101,z0,z1,z172,z2,z3,z4]),(0,[z0,z30,z25,z2,z3,z4,z5])],[(0,[z0,z1,z2,z514,z3,z4,z5]),(1,[z0,z1,z2,z3,z69,z5]),(0,[z0,z1,z144,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z142,z5]),(0,[z0,z1,z2,z3,z515,z4,z5])],[(0,[z0,z1,z2,z3,z4,z198,z5]),(0,[z0,z1,z41,z2,z85,z4,z5])],[(0,[z0,z1,z40,z2,z3,z20,z5])],[(1,[z77,z0,z1,z85,z4,z5])],[(0,[z0,z516,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z517,z5]),(0,[z0,z1,z2,z3,z194,z4,z5])],[(0,[z518,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z471,z5]),(0,[z0,z1,z2,z519,z3,z4,z5]),(0,[z0,z9,z31,z1,z2,z3,z5])],[(0,[z0,z9,z1,z2,z3,z35,z5]),(0,[z0,z520,z1,z2,z3,z4,z5]),(0,[z521,z0,z1,z2,z3,z4,z5]),(0,[z76,z0,z9,z1,z2,z3,z5]),(0,[z0,z522,z1,z2,z3,z4,z5])],[(0,[z112,z1,z2,z132,z3,z4,z5]),(0,[z0,z49,z9,z1,z2,z3,z5])],[(0,[z0,z293,z1,z2,z3,z46,z5]),(0,[z76,z0,z25,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z133,z5]),(0,[z523,z0,z1,z40,z2,z3,z5]),(0,[z0,z307,z1,z2,z3,z4,z5])],[(0,[z282,z0,z9,z1,z2,z3,z5]),(0,[z149,z0,z1,z2,z132,z3,z4]),(0,[z0,z1,z2,z3,z46,z93,z5]),(0,[z0,z31,z1,z40,z2,z3,z5]),(0,[z0,z49,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z283,z5]),(0,[z0,z9,z1,z2,z3,z4,z5])],[(0,[z524,z0,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z145,z5])],[(0,[z282,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z525]),(0,[z0,z191,z1,z2,z3,z20,z5]),(1,[z0,z91,z1,z2,z3,z5]),(0,[z0,z526,z1,z2,z3,z4,z5])]],
   [[(0,[z227,z0,z30,z1,z2,z3,z5]),(0,[z0,z1,z41,z2,z115,z4,z5])],[(0,[z0,z1,z2,z3,z527,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z528]),(0,[z529,z0,z1,z2,z3,z4,z5])],[],[(0,[z0,z1,z530,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z122,z5]),(0,[z214,z0,z1,z2,z3,z4,z5])],[(0,[z0,z191,z2,z3,z26,z4,z5]),(0,[z0,z1,z10,z2,z3,z21,z5])],[(0,[z463,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z229,z2,z3,z4,z5])],[(0,[z531,z0,z1,z2,z3,z4,z5]),(0,[z0,z31,z1,z2,z3,z24,z5]),(0,[z0,z50,z1,z2,z3,z4,z71]),(0,[z0,z1,z2,z3,z532,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z533])],[(0,[z0,z182,z1,z40,z2,z3,z5]),(0,[z0,z1,z534,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z99,z5])],[(0,[z61,z0,z30,z1,z2,z3,z5])],[(0,[z0,z1,z2,z535,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z298,z5])],[(0,[z282,z0,z1,z2,z3,z430,z5]),(0,[z0,z30,z1,z2,z3,z5,z14]),(0,[z536,z0,z1,z2,z3,z4,z5])],[(0,[z0,z537,z1,z2,z3,z4,z5]),(0,[z0,z50,z1,z172,z2,z3,z4])],[(0,[z538,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z539,z3,z4,z5]),(0,[z0,z39,z1,z2,z3,z24,z5]),(0,[z0,z25,z1,z2,z253,z3,z5]),(0,[z0,z1,z2,z3,z4,z71,z42]),(0,[z0,z1,z2,z3,z4,z71,z54]),(0,[z0,z1,z2,z3,z4,z5,z394])],[(1,[z282,z73,z2,z3,z4,z5]),(0,[z62,z0,z1,z2,z44,z3,z4])],[(0,[z61,z0,z1,z2,z3,z299,z5])],[(0,[z0,z1,z2,z540,z3,z4,z5]),(0,[z282,z0,z73,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z3,z85,z5])]],
   [[(0,[z0,z31,z1,z2,z3,z46,z5]),(1,[z0,z363,z1,z2,z3,z5])],[(0,[z0,z541,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z60,z5]),(0,[z0,z30,z1,z2,z3,z45,z5]),(0,[z0,z1,z2,z3,z542,z4,z5])],[(0,[z112,z0,z1,z33,z3,z4,z5]),(0,[z324,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z42,z5]),(0,[z0,z1,z2,z3,z24,z375,z5])],[(0,[z0,z293,z191,z1,z2,z3,z5]),(0,[z97,z0,z30,z1,z2,z3,z5]),(0,[z0,z9,z25,z1,z2,z3,z5]),(0,[z0,z1,z543,z2,z3,z4,z5])],[(0,[z0,z1,z544,z2,z3,z4,z5]),(0,[z227,z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z46,z42,z5]),(0,[z545,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z235,z41,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z546])],[],[(0,[z227,z0,z25,z1,z2,z3,z5]),(0,[z0,z39,z1,z2,z3,z46,z5]),(0,[z0,z547,z1,z2,z3,z4,z5]),(0,[z0,z1,z548,z2,z3,z4,z5])],[(0,[z0,z1,z40,z2,z59,z3,z5]),(0,[z0,z1,z2,z3,z549,z4,z5])],[(1,[z0,z1,z2,z3,z205,z5]),(0,[z0,z25,z1,z2,z3,z381,z5])],[(1,[z0,z1,z2,z124,z3,z5]),(0,[z0,z30,z1,z40,z2,z3,z5])],[(0,[z191,z1,z73,z2,z3,z4,z5]),(0,[z0,z182,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z550,z4,z5])],[(0,[z0,z191,z1,z40,z2,z3,z5]),(0,[z0,z551,z1,z2,z3,z4,z5]),(0,[z0,z1,z40,z2,z19,z3,z5]),(0,[z0,z25,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z4,z552,z5]),(0,[z0,z1,z2,z553,z3,z4,z5])],[(0,[z0,z1,z554,z2,z3,z4,z5]),(0,[z61,z0,z9,z1,z2,z3,z5])],[(0,[z0,z555,z1,z2,z3,z4,z5]),(0,[z0,z1,z556,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z259,z4,z5]),(0,[z0,z1,z557,z2,z3,z4,z5])],[(0,[z0,z558,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z559]),(0,[z61,z0,z25,z1,z2,z3,z5]),(0,[z101,z0,z1,z2,z44,z3,z4]),(0,[z0,z1,z40,z2,z3,z60,z5])],[(0,[z0,z2,z236,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z37,z46,z5]),(0,[z0,z1,z2,z44,z3,z411,z5])]],
   [[(0,[z0,z25,z1,z2,z3,z85,z5])],[(0,[z0,z1,z2,z3,z4,z5,z63])],[(0,[z560,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z253,z3,z35,z5]),(0,[z0,z1,z2,z3,z4,z5,z561]),(0,[z0,z25,z1,z2,z3,z45,z5]),(0,[z0,z25,z1,z2,z3,z67,z5])],[(0,[z0,z342,z1,z2,z132,z3,z5]),(1,[z0,z1,z2,z3,z222,z5]),(0,[z0,z1,z2,z562,z3,z4,z5])],[(0,[z0,z31,z1,z2,z3,z20,z5]),(0,[z563,z0,z1,z2,z3,z4,z5]),(0,[z0,z363,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z564,z5]),(0,[z0,z1,z2,z253,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z565,z5])],[],[(0,[z97,z0,z1,z2,z66,z4,z5]),(0,[z97,z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z82,z3,z139,z5]),(0,[z0,z30,z2,z3,z4,z145,z5]),(0,[z0,z1,z2,z3,z93,z20,z5])],[(1,[z0,z1,z2,z3,z4,z348]),(0,[z62,z0,z98,z1,z2,z3,z4]),(0,[z77,z0,z1,z40,z2,z3,z5])],[],[(0,[z0,z25,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z566,z4,z5]),(0,[z0,z1,z2,z3,z567,z4,z5])],[(0,[z0,z568,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z569,z4,z5]),(0,[z0,z1,z2,z3,z71,z5,z221])],[(0,[z87,z0,z1,z40,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z46,z5])],[(0,[z0,z30,z1,z138,z2,z3,z5])],[(0,[z0,z182,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z5,z498]),(1,[z0,z1,z2,z253,z20,z5])],[(0,[z0,z570,z1,z2,z3,z4,z5]),(0,[z0,z39,z2,z3,z26,z4,z5]),(0,[z0,z570,z30,z1,z2,z3,z5]),(0,[z571,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z73,z2,z3,z35,z5]),(1,[z0,z279,z1,z2,z3,z5]),(0,[z0,z1,z2,z572,z3,z4,z5])],[(0,[z0,z1,z2,z3,z573,z4,z5]),(0,[z77,z0,z1,z2,z3,z24,z5])],[(1,[z0,z1,z2,z3,z312,z5]),(0,[z0,z182,z10,z2,z3,z4,z5])],[(0,[z0,z1,z73,z2,z3,z4,z5]),(0,[z574,z0,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z24,z5]),(0,[z0,z49,z1,z2,z3,z4,z71]),(0,[z0,z1,z2,z3,z85,z24,z5]),(0,[z0,z1,z2,z3,z37,z20,z5])],[(0,[z0,z1,z115,z3,z85,z4,z5])],[(0,[z0,z1,z2,z3,z233,z4,z5]),(0,[z0,z1,z2,z3,z4,z575,z5])],[(0,[z0,z1,z2,z3,z400,z4,z5]),(0,[z383,z0,z1,z2,z3,z4,z5])],[(0,[z112,z0,z1,z40,z2,z3,z5]),(1,[z0,z1,z2,z3,z257,z5]),(0,[z0,z1,z2,z3,z576,z35,z5])],[(0,[z577,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z138,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z578,z5]),(0,[z0,z49,z1,z172,z2,z3,z4]),(0,[z0,z1,z2,z3,z579,z4,z5])],[(0,[z0,z1,z2,z3,z343,z4,z5]),(0,[z101,z0,z98,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z139,z5]),(1,[z0,z36,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z576,z4,z5]),(0,[z112,z0,z1,z2,z3,z103,z5]),(0,[z0,z1,z40,z3,z4,z93,z5]),(0,[z0,z9,z186,z1,z2,z3,z5]),(0,[z0,z9,z1,z2,z580,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z54])],[(0,[z77,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z4,z581,z5]),(1,[z0,z323,z2,z3,z4,z5]),(0,[z0,z28,z1,z2,z3,z20,z5])],[(0,[z0,z9,z1,z172,z2,z3,z5]),(0,[z0,z1,z2,z3,z32,z20,z5])],[(0,[z0,z1,z2,z3,z85,z46,z5]),(0,[z0,z25,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z582,z4,z5]),(0,[z0,z1,z40,z2,z82,z3,z5])],[(0,[z0,z583,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z133,z4,z5])],[(0,[z0,z1,z2,z3,z513,z4,z5]),(0,[z584,z0,z1,z2,z3,z4,z5]),(0,[z87,z0,z1,z2,z3,z46,z5]),(0,[z131,z0,z1,z40,z2,z3,z5]),(0,[z0,z585,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z586,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z71,z5]),(0,[z0,z1,z2,z3,z24,z5,z109]),(1,[z0,z1,z2,z3,z587,z5])]],
   [[(0,[z112,z0,z1,z2,z3,z24,z5]),(0,[z0,z588,z1,z2,z3,z4,z5]),(0,[z227,z0,z1,z2,z3,z35,z5]),(0,[z0,z30,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z254,z20,z5])],[(1,[z0,z320,z1,z2,z3,z5])],[(1,[z0,z111,z1,z2,z3,z5])],[(0,[z0,z30,z191,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z589]),(0,[z97,z1,z2,z66,z3,z4,z5]),(0,[z227,z0,z1,z2,z3,z4,z5])],[(0,[z112,z0,z1,z2,z3,z130,z5]),(0,[z0,z1,z2,z3,z4,z389,z5]),(0,[z0,z10,z2,z3,z26,z4,z5])],[(0,[z87,z0,z1,z144,z3,z4,z5]),(0,[z0,z1,z2,z3,z104,z46,z5]),(0,[z590,z0,z30,z1,z2,z3,z5]),(0,[z0,z591,z1,z2,z3,z4,z5]),(0,[z0,z1,z40,z304,z2,z3,z5])],[(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z0,z39,z1,z40,z2,z3,z5]),(0,[z0,z9,z1,z41,z2,z3,z5])],[(0,[z97,z0,z1,z2,z3,z360,z5]),(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z10,z2,z19,z3,z4,z5]),(0,[z0,z1,z2,z3,z312,z4,z5])],[(0,[z29,z0,z1,z2,z3,z65,z5]),(0,[z0,z1,z2,z184,z132,z4,z5]),(0,[z61,z0,z1,z2,z3,z35,z5]),(0,[z131,z0,z1,z2,z3,z24,z5]),(0,[z0,z39,z31,z2,z3,z4,z5]),(0,[z0,z1,z2,z580,z3,z4,z5]),(0,[z0,z1,z2,z3,z592,z4,z5])],[(0,[z0,z1,z2,z3,z260,z35,z5]),(0,[z0,z2,z3,z260,z4,z145,z5]),(0,[z0,z1,z2,z3,z593,z4,z5])],[(0,[z112,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z35,z5,z63]),(0,[z0,z1,z2,z3,z594,z4,z5]),(0,[z0,z1,z595,z2,z3,z4,z5]),(0,[z0,z1,z460,z2,z3,z4,z5])],[(0,[z61,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z596,z5])],[(0,[z0,z1,z2,z3,z597,z4,z5]),(0,[z0,z1,z2,z3,z260,z4,z5]),(0,[z598,z0,z9,z1,z2,z3,z5]),(0,[z0,z323,z2,z3,z4,z5,z109])],[(1,[z252,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z299,z5]),(1,[z0,z135,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z599])],[(0,[z282,z0,z1,z2,z3,z513,z5]),(0,[z600,z0,z1,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z3,z466,z5]),(0,[z0,z1,z2,z3,z601,z4,z5]),(0,[z0,z1,z2,z3,z24,z5,z27]),(0,[z0,z1,z2,z602,z3,z4,z5])],[(0,[z77,z0,z1,z2,z3,z20,z5]),(0,[z0,z36,z1,z2,z3,z85,z5]),(0,[z603,z0,z1,z2,z3,z4,z5])]],
   [[(1,[z0,z1,z2,z3,z181,z5]),(0,[z0,z1,z2,z604,z3,z4,z5])],[(0,[z0,z1,z605,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z85,z20,z5])],[(0,[z131,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z606,z4,z5]),(0,[z0,z30,z50,z1,z2,z3,z5])],[(0,[z0,z607,z1,z2,z3,z4,z5]),(0,[z87,z0,z1,z2,z3,z20,z5]),(0,[z97,z0,z1,z2,z3,z35,z5]),(0,[z0,z608,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z609,z5]),(0,[z0,z1,z2,z3,z610,z4,z5]),(0,[z0,z1,z2,z611,z3,z4,z5])],[(0,[z0,z1,z2,z3,z612,z4,z5]),(0,[z0,z25,z191,z1,z2,z3,z5]),(0,[z0,z1,z2,z613,z3,z4,z5]),(0,[z614,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z114,z54]),(0,[z0,z1,z615,z2,z3,z4,z5])],[(0,[z0,z1,z132,z3,z85,z4,z5]),(1,[z0,z1,z286,z2,z3,z5]),(0,[z97,z0,z1,z2,z3,z4,z5]),(0,[z0,z91,z1,z2,z3,z20,z5])],[(0,[z0,z1,z40,z2,z3,z5,z63]),(0,[z0,z616,z1,z2,z3,z4,z5])],[(0,[z0,z1,z40,z2,z66,z3,z5]),(0,[z617,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z201,z5]),(0,[z0,z30,z1,z2,z3,z218,z5]),(0,[z0,z1,z2,z3,z4,z618,z5]),(0,[z619,z0,z1,z2,z3,z4,z5])],[],[(0,[z0,z1,z40,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z255,z5]),(0,[z620,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z621,z4,z5]),(0,[z0,z1,z2,z3,z587,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z622])],[(0,[z0,z1,z2,z3,z4,z5,z623])],[(0,[z624,z0,z1,z2,z3,z4,z5]),(0,[z0,z31,z2,z82,z3,z4,z5]),(0,[z0,z1,z41,z115,z3,z4,z5])],[(0,[z112,z0,z1,z2,z3,z20,z5]),(1,[z0,z313,z2,z3,z4,z5]),(0,[z0,z1,z2,z625,z3,z4,z5])],[(0,[z29,z0,z1,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z4,z626,z5]),(1,[z0,z1,z2,z3,z627,z5]),(0,[z0,z98,z1,z2,z3,z627,z5])]],
   [[(0,[z0,z1,z2,z3,z20,z5,z14])],[(0,[z0,z1,z2,z19,z3,z24,z5]),(0,[z0,z50,z2,z3,z4,z71,z5]),(0,[z0,z1,z2,z3,z628,z4,z5]),(0,[z56,z0,z1,z40,z2,z3,z5]),(0,[z0,z9,z72,z1,z2,z3,z5])],[(0,[z0,z31,z1,z2,z82,z4,z5])],[(0,[z0,z1,z629,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z5,z54]),(0,[z0,z25,z50,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z593,z5]),(0,[z0,z1,z2,z3,z630,z4,z5])],[(0,[z0,z68,z1,z2,z3,z4,z5]),(0,[z87,z0,z1,z208,z3,z4,z5]),(0,[z0,z1,z2,z3,z34,z24,z5])],[(0,[z0,z191,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z114,z5,z63]),(0,[z188,z70,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z573,z5]),(0,[z631,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z118,z27]),(0,[z0,z98,z1,z2,z3,z4,z45])],[(0,[z0,z1,z2,z3,z166,z46,z5]),(0,[z0,z165,z1,z2,z3,z46,z5]),(0,[z131,z0,z1,z2,z3,z20,z5]),(0,[z0,z30,z1,z2,z19,z3,z5]),(0,[z0,z1,z2,z3,z67,z13,z5])],[(0,[z0,z1,z2,z66,z3,z35,z5]),(0,[z0,z1,z40,z2,z3,z26,z5]),(0,[z0,z1,z2,z3,z20,z45,z5])],[(0,[z0,z1,z2,z3,z4,z430,z5]),(0,[z70,z0,z1,z2,z3,z4,z476]),(0,[z0,z39,z1,z2,z82,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z632]),(0,[z0,z9,z1,z2,z44,z3,z5]),(0,[z56,z0,z1,z2,z3,z4,z42]),(0,[z56,z0,z1,z2,z3,z4,z54]),(0,[z0,z1,z2,z3,z13,z4,z14])],[(0,[z29,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z10,z2,z3,z633,z5]),(0,[z0,z30,z1,z2,z3,z60,z5])],[(0,[z0,z1,z2,z66,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z71,z5]),(0,[z0,z9,z1,z2,z3,z5,z109]),(0,[z56,z0,z1,z2,z3,z24,z5]),(0,[z0,z2,z3,z4,z5,z394,z109]),(0,[z0,z1,z2,z3,z67,z4,z14])],[(0,[z70,z0,z2,z3,z26,z4,z5]),(0,[z0,z31,z10,z2,z3,z4,z5]),(1,[z0,z30,z25,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z434,z5])],[(0,[z97,z0,z25,z1,z2,z3,z5])],[(0,[z0,z180,z1,z2,z3,z46,z5]),(1,[z131,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z35,z35,z5]),(1,[z0,z1,z2,z3,z633,z5]),(0,[z0,z39,z1,z2,z3,z20,z5])],[(0,[z87,z97,z1,z2,z3,z4,z5]),(0,[z463,z0,z1,z2,z3,z35,z5]),(0,[z70,z0,z2,z19,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z160]),(0,[z77,z0,z1,z41,z3,z4,z5]),(1,[z0,z1,z2,z3,z159,z5]),(1,[z0,z423,z2,z3,z4,z5]),(0,[z0,z98,z423,z2,z3,z4,z5])],[(0,[z0,z634,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z356,z4,z5]),(1,[z0,z1,z2,z3,z230,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z348,z5]),(0,[z0,z1,z2,z3,z35,z4,z5]),(0,[z0,z1,z2,z3,z507,z4,z5]),(0,[z219,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z40,z2,z3,z5,z54])],[(0,[z463,z0,z1,z2,z3,z4,z5]),(0,[z463,z0,z30,z1,z2,z3,z5]),(0,[z620,z0,z25,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z4,z170]),(0,[z635,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z172,z3,z4,z42])],[(0,[z0,z1,z2,z636,z3,z4,z5]),(0,[z0,z30,z1,z2,z586,z3,z5]),(1,[z0,z1,z235,z2,z3,z5]),(0,[z0,z1,z534,z2,z3,z4,z5])],[(0,[z56,z0,z1,z2,z3,z46,z5]),(1,[z0,z391,z1,z2,z3,z5])],[(0,[z0,z1,z2,z637,z3,z4,z5]),(0,[z0,z1,z2,z3,z482,z4,z5]),(0,[z0,z1,z2,z3,z638,z4,z5])],[(0,[z61,z0,z1,z132,z3,z4,z5]),(0,[z87,z0,z1,z2,z3,z4,z7])],[(0,[z0,z25,z1,z2,z19,z3,z5]),(0,[z0,z25,z1,z2,z347,z3,z5]),(0,[z0,z52,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z254,z5])],[(0,[z0,z1,z2,z3,z4,z639,z5])],[(0,[z0,z1,z2,z3,z640,z4,z5]),(0,[z0,z9,z1,z2,z3,z5,z27]),(0,[z0,z1,z2,z3,z4,z27,z54])],[(0,[z0,z0,z1,z2,z3,z35,z5]),(1,[z0,z480,z1,z2,z3,z5]),(0,[z0,z1,z40,z2,z3,z35,z5]),(0,[z0,z25,z1,z2,z3,z60,z5])],[(0,[z598,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z641,z3,z4,z5]),(0,[z0,z642,z1,z2,z3,z4,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z29,z0,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z5,z643]),(0,[z0,z1,z40,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z420,z4,z5]),(0,[z0,z644,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z645,z3,z4,z5]),(0,[z0,z1,z2,z3,z627,z4,z5])],[(0,[z0,z1,z2,z3,z646,z4,z5]),(0,[z0,z1,z2,z3,z4,z647,z5]),(1,[z0,z1,z2,z3,z4,z365])]],
   [[],[(1,[z0,z1,z2,z3,z4,z476]),(0,[z0,z648,z1,z2,z3,z4,z5])],[(0,[z70,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z649,z5]),(0,[z0,z1,z2,z3,z593,z5,z27])],[(0,[z0,z1,z2,z3,z4,z5,z650])],[(0,[z0,z191,z1,z2,z3,z35,z5]),(0,[z70,z0,z31,z2,z3,z4,z5]),(0,[z0,z182,z1,z10,z3,z4,z5]),(1,[z0,z1,z2,z3,z232,z5]),(0,[z0,z1,z3,z4,z42,z5,z109]),(0,[z0,z1,z2,z3,z24,z587,z5])],[(0,[z0,z30,z30,z1,z2,z3,z5]),(0,[z0,z651,z1,z2,z3,z4,z5]),(0,[z463,z0,z9,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z20,z145,z5]),(0,[z0,z1,z2,z3,z4,z71,z109]),(0,[z0,z1,z2,z3,z4,z5,z314]),(0,[z0,z1,z2,z3,z652,z4,z5])],[(0,[z0,z191,z1,z2,z3,z4,z5]),(0,[z0,z653,z1,z2,z3,z4,z5]),(0,[z463,z0,z25,z1,z2,z3,z5]),(0,[z654,z0,z9,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z46,z145,z5]),(0,[z0,z1,z2,z3,z4,z5,z419]),(0,[z0,z1,z655,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z114,z5]),(0,[z0,z1,z2,z656,z3,z4,z5]),(0,[z0,z30,z1,z2,z82,z3,z5]),(0,[z590,z0,z1,z2,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z20,z5]),(0,[z247,z0,z1,z2,z3,z24,z5])],[(0,[z657,z0,z1,z2,z3,z4,z5])],[(0,[z0,z182,z1,z3,z4,z42,z5]),(0,[z0,z1,z2,z3,z4,z5,z658]),(0,[z0,z1,z2,z3,z24,z260,z5]),(0,[z0,z52,z2,z115,z3,z4,z5])],[(0,[z70,z0,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z306,z3,z34,z4]),(0,[z659,z0,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z3,z85,z4,z5])],[],[(0,[z0,z660,z1,z2,z3,z4,z5])],[(0,[z661,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z662,z4,z5]),(0,[z0,z1,z663,z2,z3,z4,z5])],[(1,[z0,z1,z2,z24,z20,z5])],[(0,[z0,z1,z2,z664,z3,z4,z5]),(0,[z0,z1,z2,z3,z665,z4,z5]),(0,[z0,z666,z1,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z3,z4,z667,z5]),(0,[z77,z0,z30,z1,z2,z3,z5]),(0,[z0,z38,z1,z2,z253,z4,z5])],[(0,[z97,z0,z1,z41,z2,z4,z5]),(0,[z70,z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z172,z2,z3,z4,z45])],[(1,[z0,z31,z2,z82,z4,z5]),(0,[z0,z1,z2,z82,z3,z573,z5]),(0,[z0,z1,z2,z3,z20,z20,z5])],[(0,[z0,z1,z2,z3,z305,z4,z5]),(0,[z0,z1,z668,z2,z3,z4,z5])],[(0,[z0,z293,z1,z2,z3,z4,z5]),(0,[z87,z0,z30,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z310,z5]),(0,[z0,z1,z2,z3,z34,z23,z5]),(0,[z0,z1,z2,z3,z4,z5,z161])],[(0,[z29,z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z425,z5]),(0,[z0,z182,z1,z19,z3,z4,z5]),(0,[z0,z25,z1,z2,z82,z3,z5]),(0,[z0,z30,z9,z1,z2,z3,z5]),(0,[z77,z0,z1,z2,z3,z298,z5]),(1,[z0,z1,z2,z3,z4,z129])],[(0,[z669,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z35,z71,z5]),(0,[z0,z1,z2,z3,z35,z5,z109])],[(0,[z0,z30,z25,z1,z2,z3,z5]),(0,[z0,z651,z25,z1,z2,z3,z5])],[(0,[z0,z9,z1,z40,z3,z4,z5])],[(0,[z29,z0,z1,z2,z3,z233,z5]),(1,[z0,z179,z1,z2,z3,z5]),(0,[z0,z49,z2,z3,z4,z5,z27]),(0,[z56,z0,z1,z172,z3,z4,z5])],[(0,[z131,z1,z2,z3,z35,z4,z5])],[(0,[z670,z0,z1,z2,z3,z4,z5]),(0,[z0,z671,z1,z2,z3,z4,z5]),(0,[z0,z1,z296,z40,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z672,z5]),(1,[z0,z373,z1,z2,z3,z5]),(0,[z673,z0,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z13,z5]),(0,[z56,z0,z1,z3,z4,z5,z109])],[(0,[z0,z1,z2,z674,z3,z4,z5]),(1,[z1,z2,z3,z35,z46,z5]),(0,[z0,z1,z2,z3,z26,z24,z5])],[(1,[z0,z1,z2,z295,z3,z4]),(0,[z0,z1,z242,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z4,z675,z5]),(0,[z56,z62,z0,z1,z2,z3,z4]),(0,[z0,z30,z1,z2,z3,z5,z63]),(1,[z0,z1,z2,z3,z507,z5])],[(0,[z112,z0,z30,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z66,z3,z5]),(0,[z101,z62,z1,z2,z3,z4,z5])],[(0,[z87,z0,z1,z2,z3,z305,z5]),(1,[z0,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z3,z46,z5,z14]),(0,[z0,z676,z1,z2,z3,z4,z5])],[(0,[z282,z29,z1,z2,z3,z4,z5]),(1,[z0,z2,z236,z3,z4,z5]),(0,[z0,z30,z1,z33,z2,z3,z5]),(0,[z677,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z678,z3,z4,z5]),(0,[z0,z25,z1,z309,z2,z3,z5]),(0,[z0,z9,z1,z2,z115,z3,z5])],[(0,[z0,z1,z33,z2,z3,z24,z5]),(0,[z62,z0,z1,z2,z3,z24,z5]),(0,[z0,z1,z40,z2,z3,z71,z5]),(0,[z0,z679,z1,z2,z3,z4,z5])],[(0,[z77,z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z680,z4,z5]),(0,[z0,z1,z2,z3,z681,z4,z5])],[(0,[z0,z31,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z35,z5,z27]),(0,[z0,z1,z2,z3,z4,z682,z5]),(0,[z70,z0,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z683,z4,z5]),(0,[z84,z0,z25,z1,z2,z3,z5]),(0,[z0,z135,z1,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z4,z5,z684])],[],[(0,[z0,z1,z2,z3,z26,z46,z5]),(0,[z131,z0,z30,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z685,z4,z5]),(0,[z0,z1,z2,z3,z686,z4,z5]),(0,[z523,z0,z1,z2,z3,z4,z5])],[(0,[z87,z0,z1,z2,z66,z4,z5]),(0,[z87,z0,z9,z1,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z34,z5]),(0,[z0,z1,z2,z3,z46,z45,z5]),(0,[z0,z31,z1,z2,z3,z4,z5]),(0,[z56,z0,z50,z1,z2,z3,z4]),(1,[z0,z307,z1,z2,z3,z5])],[(0,[z687,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z208,z3,z4,z5]),(0,[z0,z1,z2,z688,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z37,z5])],[(0,[z87,z0,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z19,z3,z46,z5]),(0,[z0,z293,z25,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z232,z85,z5]),(0,[z0,z1,z2,z3,z4,z170,z5]),(0,[z0,z1,z2,z689,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z461,z5]),(0,[z0,z9,z1,z2,z132,z3,z5]),(0,[z0,z1,z690,z2,z3,z4,z5]),(0,[z0,z378,z1,z2,z3,z4,z5]),(0,[z691,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z93,z5]),(0,[z0,z9,z1,z2,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z692,z4,z5]),(0,[z0,z1,z2,z3,z4,z693,z5]),(0,[z0,z1,z40,z2,z485,z3,z5]),(0,[z0,z1,z2,z3,z694,z4,z5]),(0,[z0,z1,z2,z3,z427,z20,z5])],[(0,[z0,z695,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z425]),(0,[z61,z0,z1,z2,z3,z69,z5]),(0,[z0,z1,z33,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z34,z46,z5]),(0,[z62,z0,z1,z2,z3,z46,z5]),(1,[z0,z1,z2,z3,z176,z5]),(0,[z0,z1,z2,z3,z24,z542,z5])],[(0,[z0,z39,z1,z2,z3,z4,z5]),(0,[z0,z39,z30,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z26,z5]),(0,[z0,z1,z2,z44,z3,z4,z45])],[(0,[z0,z182,z1,z2,z3,z35,z5]),(0,[z0,z25,z1,z2,z3,z5,z63]),(0,[z0,z9,z1,z2,z3,z114,z5]),(1,[z0,z1,z448,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z696,z5]),(0,[z0,z25,z1,z2,z66,z3,z5]),(1,[z0,z1,z366,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z71,z5]),(0,[z0,z1,z2,z3,z4,z5,z109])],[(0,[z0,z9,z1,z2,z3,z260,z5]),(0,[z0,z1,z697,z2,z3,z4,z5])],[(0,[z0,z182,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z633,z4,z5]),(0,[z0,z1,z40,z2,z3,z5,z27]),(0,[z654,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z102,z42,z5])],[(0,[z112,z0,z9,z1,z2,z3,z5]),(0,[z0,z25,z1,z33,z2,z3,z5]),(0,[z87,z0,z329,z2,z3,z4,z5]),(0,[z0,z698,z1,z2,z3,z4,z5]),(0,[z0,z698,z30,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z37,z35,z5]),(0,[z0,z1,z309,z2,z3,z4,z5]),(0,[z0,z1,z286,z40,z2,z3,z5])],[(1,[z112,z1,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z5,z249])],[(0,[z0,z1,z2,z3,z4,z699,z5]),(0,[z0,z1,z2,z124,z3,z4,z5]),(1,[z0,z50,z2,z3,z4,z71]),(0,[z0,z1,z2,z3,z700,z4,z5])],[(0,[z282,z0,z191,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z701,z4,z5]),(0,[z0,z30,z1,z2,z3,z5,z54]),(0,[z0,z1,z2,z3,z702,z4,z5]),(0,[z0,z1,z41,z2,z3,z24,z5]),(0,[z0,z1,z304,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z37,z4,z5])],[(0,[z0,z1,z40,z172,z2,z3,z5]),(0,[z0,z38,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z703,z3,z4,z5]),(0,[z0,z320,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z704,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z705,z5])],[(0,[z0,z9,z1,z73,z2,z3,z5]),(0,[z0,z1,z2,z311,z3,z46,z5]),(0,[z131,z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z26,z20,z5]),(0,[z0,z706,z1,z2,z3,z4,z5]),(0,[z0,z30,z378,z1,z2,z3,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z1,z2,z3,z5]),(0,[z708,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z215])],[(0,[z0,z709,z1,z2,z3,z5]),(0,[z61,z378,z1,z2,z3,z5]),(0,[z0,z1,z710,z2,z3,z5])],[(0,[z0,z1,z2,z3,z310,z5]),(0,[z97,z1,z2,z66,z257,z5]),(0,[z0,z1,z711,z2,z3,z5]),(0,[z0,z712,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z713]),(0,[z0,z1,z3,z4,z5,z714]),(0,[z112,z1,z40,z132,z3,z5]),(0,[z0,z1,z2,z3,z4,z715]),(0,[z0,z2,z3,z716,z4,z5])],[(0,[z76,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z717,z5]),(0,[z377,z378,z1,z2,z3,z5])],[(0,[z87,z1,z2,z34,z305,z5]),(0,[z0,z1,z2,z718,z3,z5]),(0,[z0,z1,z2,z3,z67,z471]),(0,[z51,z0,z30,z1,z3,z5]),(0,[z0,z1,z3,z719,z4,z5]),(0,[z0,z1,z2,z3,z720,z5])],[(0,[z0,z721,z1,z2,z3,z5]),(0,[z0,z722,z1,z2,z3,z5]),(0,[z62,z9,z1,z2,z3,z63]),(0,[z70,z0,z448,z19,z3,z5]),(0,[z0,z9,z2,z3,z207,z5])],[(0,[z0,z1,z2,z3,z20,z348]),(0,[z0,z723,z1,z2,z3,z5]),(0,[z0,z724,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z46,z365]),(0,[z70,z0,z18,z1,z3,z4]),(0,[z0,z1,z2,z117,z3,z4]),(0,[z0,z1,z2,z230,z20,z5])],[(0,[z0,z1,z2,z3,z725,z5]),(0,[z0,z1,z208,z3,z205,z5]),(0,[z0,z1,z2,z3,z726,z476]),(0,[z0,z25,z2,z3,z207,z5]),(0,[z0,z49,z2,z3,z593,z27]),(0,[z51,z0,z1,z3,z593,z5]),(0,[z0,z727,z1,z2,z3,z5])],[],[(0,[z0,z1,z728,z2,z3,z5]),(0,[z729,z210,z0,z2,z3,z5]),(0,[z0,z25,z1,z2,z184,z5]),(0,[z1,z2,z3,z254,z310,z5]),(0,[z0,z182,z730,z3,z4,z5])],[(0,[z0,z1,z2,z3,z731,z5]),(0,[z0,z313,z208,z3,z4,z5]),(0,[z732,z0,z1,z2,z3,z5]),(0,[z0,z31,z40,z2,z82,z5]),(0,[z0,z405,z1,z2,z3,z265]),(0,[z0,z2,z3,z4,z733,z5]),(0,[z0,z1,z2,z3,z734,z5])],[(0,[z0,z1,z735,z3,z4,z5]),(0,[z0,z9,z1,z231,z3,z5]),(0,[z0,z1,z2,z117,z3,z35]),(0,[z0,z736,z1,z2,z3,z5])],[(0,[z87,z1,z2,z737,z4,z5]),(0,[z738,z51,z0,z1,z3,z5]),(0,[z0,z739,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z740,z5]),(0,[z0,z1,z2,z3,z741,z5]),(0,[z0,z1,z742,z2,z3,z5]),(0,[z70,z0,z19,z3,z4,z212]),(0,[z0,z25,z2,z3,z351,z5]),(0,[z0,z1,z172,z3,z20,z42])],[(0,[z0,z1,z2,z3,z263,z5]),(0,[z0,z743,z1,z2,z3,z5]),(0,[z0,z1,z2,z24,z744,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z745]),(0,[z0,z1,z2,z3,z746,z5]),(0,[z0,z1,z2,z3,z747,z5]),(0,[z0,z2,z3,z260,z733,z5])],[(0,[z0,z1,z2,z3,z748,z5]),(0,[z0,z307,z2,z3,z26,z5]),(0,[z0,z1,z2,z3,z749,z5])],[(0,[z0,z1,z2,z3,z750,z5]),(0,[z0,z1,z2,z3,z751,z5]),(0,[z0,z1,z752,z2,z3,z5]),(0,[z0,z753,z1,z2,z3,z5])],[(0,[z0,z25,z2,z3,z273,z5]),(0,[z0,z1,z2,z3,z754,z5])],[(0,[z0,z755,z1,z2,z3,z5]),(0,[z0,z756,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z757]),(0,[z0,z1,z2,z3,z758,z5]),(0,[z571,z1,z2,z3,z4,z63]),(0,[z0,z31,z2,z82,z24,z5]),(0,[z0,z1,z2,z744,z4,z5])],[(0,[z0,z72,z1,z2,z3,z5]),(0,[z0,z323,z30,z2,z3,z5]),(0,[z0,z1,z40,z3,z456,z5]),(0,[z0,z1,z40,z172,z3,z42]),(0,[z0,z1,z2,z3,z759,z5]),(0,[z0,z760,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z513,z5]),(0,[z0,z313,z40,z2,z3,z5]),(0,[z97,z1,z40,z2,z66,z5]),(0,[z0,z761,z1,z2,z3,z5]),(0,[z0,z30,z31,z2,z82,z5]),(0,[z0,z52,z2,z3,z4,z170])],[(0,[z282,z0,z28,z2,z3,z5]),(0,[z0,z1,z2,z762,z3,z5]),(0,[z112,z149,z1,z132,z3,z4]),(0,[z77,z0,z1,z85,z35,z5]),(0,[z0,z1,z2,z3,z5,z763]),(0,[z0,z1,z2,z3,z24,z129]),(0,[z0,z38,z1,z2,z24,z5])],[(0,[z252,z0,z1,z2,z46,z5]),(0,[z87,z329,z2,z34,z4,z5]),(0,[z0,z1,z2,z3,z764,z5]),(0,[z0,z1,z2,z3,z765,z5])],[(0,[z373,z1,z2,z3,z46,z5]),(0,[z0,z766,z1,z2,z3,z5]),(0,[z0,z1,z767,z2,z3,z5]),(0,[z62,z1,z2,z3,z4,z768]),(0,[z0,z39,z2,z26,z4,z215]),(0,[z51,z0,z25,z1,z3,z5]),(0,[z0,z1,z2,z3,z4,z769])],[(0,[z0,z1,z770,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z771]),(0,[z0,z1,z2,z3,z772,z46]),(0,[z0,z1,z2,z3,z773,z5]),(0,[z469,z1,z2,z3,z35,z5]),(0,[z0,z774,z1,z2,z3,z4]),(0,[z0,z1,z2,z775,z4,z5]),(0,[z0,z1,z2,z266,z20,z5]),(0,[z77,z0,z1,z85,z4,z5]),(0,[z0,z1,z2,z3,z776,z5]),(0,[z0,z1,z777,z2,z3,z5])],[(0,[z0,z1,z778,z2,z3,z5]),(0,[z0,z1,z2,z3,z779,z5]),(0,[z1,z33,z780,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z781])],[(0,[z97,z1,z2,z737,z4,z5]),(0,[z324,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z4,z782]),(0,[z0,z1,z2,z3,z783,z5]),(0,[z0,z30,z1,z2,z3,z784]),(0,[z785,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z786]),(0,[z0,z1,z2,z3,z193,z314]),(0,[z0,z1,z2,z3,z787,z5]),(0,[z0,z788,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z789,z5]),(0,[z0,z1,z2,z3,z790,z5]),(0,[z0,z1,z40,z2,z306,z3]),(0,[z0,z591,z2,z26,z4,z5])],[(0,[z0,z31,z2,z82,z46,z5])],[(0,[z0,z1,z2,z3,z791,z5]),(0,[z227,z378,z1,z2,z3,z5]),(0,[z0,z39,z2,z26,z136,z5]),(0,[z0,z1,z2,z562,z20,z5])]],
   [[(0,[z0,z1,z2,z3,z133,z5]),(0,[z0,z1,z40,z3,z792,z5]),(0,[z0,z2,z3,z793,z4,z5]),(0,[z0,z794,z2,z3,z4,z5])],[(0,[z0,z1,z2,z34,z142,z5]),(0,[z0,z1,z2,z3,z46,z129]),(0,[z0,z1,z2,z3,z4,z795]),(0,[z0,z1,z2,z3,z5,z796]),(0,[z0,z1,z2,z797,z3,z5])],[(0,[z252,z0,z1,z40,z2,z5]),(0,[z0,z2,z3,z26,z4,z476]),(0,[z0,z1,z2,z3,z798,z5])],[(0,[z308,z1,z2,z3,z35,z5]),(0,[z0,z91,z1,z2,z3,z5]),(0,[z0,z1,z799,z2,z3,z5])],[(0,[z0,z2,z236,z3,z24,z5]),(0,[z0,z342,z2,z236,z3,z5]),(0,[z0,z800,z1,z2,z3,z5]),(0,[z0,z182,z10,z3,z35,z5]),(0,[z51,z0,z31,z3,z4,z5]),(0,[z0,z1,z40,z3,z395,z5]),(0,[z0,z1,z2,z3,z801,z5]),(0,[z0,z1,z2,z3,z4,z802])],[(0,[z0,z803,z1,z2,z3,z5]),(0,[z0,z804,z1,z2,z3,z5]),(0,[z0,z805,z1,z2,z3,z5]),(0,[z0,z806,z1,z2,z35,z5]),(0,[z807,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z295,z3,z46]),(0,[z0,z1,z2,z3,z808,z5]),(0,[z51,z0,z1,z3,z4,z476]),(0,[z0,z1,z2,z3,z809,z5]),(0,[z0,z423,z40,z2,z3,z5])],[(0,[z0,z182,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z810])],[(0,[z0,z1,z2,z3,z811,z5]),(0,[z0,z806,z1,z2,z4,z5]),(0,[z0,z812,z1,z208,z3,z5]),(0,[z0,z813,z2,z3,z4,z5]),(0,[z0,z1,z2,z553,z20,z5])],[(0,[z0,z191,z1,z2,z814,z5]),(0,[z0,z1,z2,z3,z815,z5]),(0,[z1,z780,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z136,z215]),(0,[z0,z39,z366,z2,z26,z5]),(0,[z0,z323,z25,z2,z3,z5]),(0,[z0,z1,z40,z2,z3,z170])],[(0,[z0,z1,z2,z3,z816,z5]),(0,[z0,z1,z2,z3,z5,z817]),(0,[z0,z1,z818,z2,z3,z5])],[(0,[z29,z279,z191,z2,z3,z5]),(0,[z0,z819,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z820,z5]),(0,[z0,z1,z2,z3,z821,z5])],[(0,[z252,z0,z1,z2,z20,z5]),(0,[z0,z1,z2,z3,z21,z5]),(0,[z0,z1,z2,z3,z822,z5]),(0,[z0,z1,z823,z2,z3,z5]),(0,[z0,z824,z1,z2,z3,z5])],[(0,[z0,z1,z825,z2,z3,z5]),(0,[z0,z1,z826,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z827]),(0,[z0,z30,z2,z3,z145,z5])],[(0,[z282,z73,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z828,z5]),(0,[z0,z1,z2,z3,z829,z5]),(0,[z0,z2,z236,z3,z46,z5]),(0,[z97,z1,z2,z3,z254,z5]),(0,[z0,z460,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z830,z5])],[(0,[z0,z1,z2,z3,z24,z425]),(0,[z0,z313,z144,z3,z4,z5]),(0,[z0,z1,z2,z306,z3,z20]),(0,[z0,z1,z2,z3,z23,z831]),(0,[z0,z1,z2,z3,z832,z5])]],
   [[(0,[z284,z73,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z833,z5]),(0,[z373,z191,z1,z2,z3,z5]),(0,[z0,z391,z1,z40,z3,z5]),(0,[z0,z1,z2,z3,z834,z5]),(0,[z0,z1,z835,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z782]),(0,[z0,z1,z2,z3,z836,z5])],[(0,[z282,z73,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z837,z5]),(0,[z70,z0,z40,z19,z3,z5]),(0,[z0,z1,z2,z3,z838,z5]),(0,[z0,z460,z2,z3,z4,z5]),(0,[z77,z0,z25,z1,z85,z5]),(0,[z0,z153,z186,z2,z3,z5])],[(0,[z0,z1,z2,z3,z839,z5]),(0,[z0,z1,z2,z3,z840,z5]),(0,[z62,z1,z2,z3,z35,z63]),(0,[z62,z1,z2,z3,z389,z63]),(0,[z0,z31,z2,z82,z20,z5]),(0,[z0,z25,z1,z2,z3,z782]),(0,[z0,z1,z2,z3,z24,z170]),(0,[z0,z363,z1,z3,z37,z5])],[(0,[z149,z0,z30,z1,z2,z3]),(0,[z0,z841,z329,z2,z3,z5]),(0,[z1,z2,z66,z737,z4,z5]),(0,[z0,z1,z2,z3,z842,z5]),(0,[z0,z28,z25,z2,z3,z5])],[(0,[z0,z843,z1,z2,z3,z5]),(0,[z590,z0,z1,z2,z3,z466]),(0,[z0,z363,z1,z2,z3,z5])],[(0,[z62,z1,z2,z3,z4,z63])],[(0,[z0,z813,z2,z3,z310,z5])],[(0,[z0,z844,z2,z3,z4,z5]),(0,[z112,z1,z132,z3,z24,z5]),(0,[z0,z1,z2,z845,z4,z5]),(0,[z0,z1,z2,z3,z846,z5]),(0,[z0,z1,z40,z2,z3,z365]),(0,[z0,z1,z41,z719,z4,z5]),(0,[z0,z847,z1,z2,z3,z5])],[(0,[z241,z1,z2,z3,z4,z114]),(0,[z0,z50,z2,z3,z24,z71]),(0,[z0,z1,z2,z3,z848,z5]),(0,[z0,z1,z2,z3,z849,z5])],[(0,[z1,z850,z2,z3,z4,z5]),(0,[z252,z0,z1,z208,z4,z5]),(0,[z0,z1,z851,z208,z3,z5]),(0,[z0,z852,z1,z2,z3,z5]),(0,[z0,z423,z2,z3,z46,z5]),(0,[z571,z1,z2,z3,z46,z5]),(0,[z70,z0,z1,z309,z3,z5]),(0,[z0,z1,z40,z2,z3,z476]),(0,[z0,z1,z2,z3,z411,z5])],[(0,[z282,z25,z73,z2,z3,z5]),(0,[z0,z853,z1,z2,z3,z5]),(0,[z0,z180,z50,z2,z3,z5]),(0,[z0,z1,z2,z3,z100,z419]),(0,[z0,z854,z1,z2,z3,z5])],[(0,[z210,z149,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z855,z5]),(0,[z76,z0,z1,z2,z3,z212]),(0,[z0,z31,z2,z3,z4,z476]),(0,[z0,z1,z595,z3,z4,z42])],[(0,[z0,z856,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z46,z170]),(0,[z0,z857,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z858]),(0,[z0,z30,z126,z2,z3,z5]),(0,[z0,z1,z2,z3,z859,z5]),(0,[z0,z1,z2,z3,z860,z5])],[(0,[z0,z861,z1,z2,z3,z5]),(0,[z0,z245,z1,z2,z3,z24]),(0,[z0,z1,z2,z678,z20,z5]),(0,[z0,z1,z2,z3,z862,z5])],[(0,[z0,z1,z2,z3,z863,z5]),(0,[z0,z864,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z865,z5])]],
   [[(0,[z0,z1,z2,z3,z866,z5]),(0,[z0,z30,z2,z3,z5,z364]),(0,[z0,z323,z2,z3,z4,z27]),(0,[z0,z52,z40,z2,z3,z5])],[(0,[z112,z1,z132,z3,z46,z5]),(0,[z0,z1,z2,z4,z5,z867]),(0,[z0,z180,z2,z3,z145,z5]),(0,[z0,z1,z2,z3,z868,z5])],[(0,[z0,z1,z2,z3,z4,z869]),(0,[z0,z2,z236,z3,z20,z5]),(0,[z0,z50,z2,z3,z46,z71]),(0,[z0,z1,z2,z3,z24,z476]),(0,[z0,z1,z2,z870,z3,z5])],[(0,[z0,z1,z2,z3,z4,z871]),(0,[z0,z25,z229,z2,z3,z5]),(0,[z0,z1,z2,z3,z872,z5]),(0,[z0,z1,z2,z3,z873,z5]),(0,[z0,z1,z2,z3,z874,z5])],[(0,[z0,z1,z2,z875,z3,z4]),(0,[z0,z1,z2,z3,z876,z5]),(0,[z51,z0,z9,z1,z3,z5]),(0,[z0,z1,z2,z44,z24,z45])],[(0,[z282,z378,z1,z2,z3,z5]),(0,[z1,z2,z3,z587,z114,z5]),(0,[z0,z30,z1,z2,z117,z3]),(0,[z0,z1,z2,z3,z4,z877]),(0,[z0,z1,z878,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z161]),(1,[z0,z1,z2,z3,z879])],[(0,[z0,z880,z1,z2,z3,z4]),(0,[z0,z342,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z306,z3]),(0,[z0,z18,z1,z2,z3,z46]),(0,[z0,z30,z2,z3,z621,z5]),(0,[z51,z0,z49,z3,z4,z27])],[(0,[z0,z293,z1,z2,z3,z881]),(0,[z149,z0,z25,z1,z2,z3]),(0,[z0,z245,z1,z2,z3,z748]),(0,[z0,z28,z31,z2,z3,z5]),(0,[z0,z882,z1,z2,z3,z5]),(0,[z51,z0,z1,z3,z4,z42])],[(0,[z0,z883,z1,z2,z3,z5]),(0,[z0,z30,z2,z3,z652,z5]),(0,[z0,z1,z3,z20,z5,z118]),(0,[z0,z1,z2,z3,z884,z5]),(0,[z0,z323,z2,z3,z183,z5]),(0,[z0,z1,z2,z20,z5,z533])],[(0,[z0,z1,z2,z3,z885,z5]),(0,[z0,z1,z2,z3,z35,z348]),(0,[z0,z31,z1,z2,z272,z5]),(0,[z0,z608,z1,z40,z3,z5]),(0,[z51,z0,z1,z3,z24,z5]),(0,[z0,z52,z2,z3,z24,z5])],[(0,[z87,z1,z2,z34,z310,z5]),(0,[z0,z1,z2,z3,z886,z5]),(0,[z0,z1,z2,z3,z887,z5]),(0,[z0,z1,z2,z3,z67,z60])],[(0,[z0,z888,z2,z3,z4,z5]),(0,[z0,z245,z1,z2,z3,z4]),(0,[z0,z889,z1,z2,z3,z5]),(0,[z62,z25,z1,z2,z3,z63]),(0,[z0,z1,z2,z3,z890,z5]),(0,[z0,z1,z2,z3,z13,z879])],[(0,[z112,z1,z780,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z348]),(0,[z0,z30,z1,z2,z3,z348]),(0,[z0,z1,z2,z3,z46,z476]),(0,[z0,z891,z1,z2,z3,z5])],[(0,[z62,z1,z2,z3,z420,z63]),(0,[z0,z423,z2,z3,z20,z5])],[(0,[z0,z1,z2,z3,z892,z5]),(0,[z0,z18,z182,z1,z3,z4])],[(0,[z0,z1,z2,z3,z893,z5]),(0,[z0,z1,z2,z3,z894,z5])]],
   [[(0,[z0,z245,z1,z2,z3,z35]),(0,[z0,z1,z2,z3,z20,z170]),(0,[z0,z1,z2,z24,z330,z5])],[(0,[z0,z1,z2,z3,z895,z5]),(0,[z0,z457,z30,z2,z3,z5]),(0,[z0,z896,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z897,z5]),(0,[z0,z1,z40,z2,z3,z129])],[(0,[z282,z73,z2,z3,z430,z5]),(0,[z0,z1,z2,z3,z898,z5]),(0,[z112,z0,z1,z96,z3,z5]),(0,[z0,z1,z899,z3,z4,z5]),(0,[z1,z2,z3,z737,z4,z5]),(0,[z0,z900,z2,z3,z4,z5]),(0,[z0,z1,z2,z253,z20,z5])],[(0,[z0,z1,z2,z3,z901,z5]),(0,[z0,z1,z2,z3,z902,z5]),(0,[z51,z0,z1,z3,z46,z5]),(0,[z0,z52,z2,z3,z46,z5]),(0,[z70,z0,z30,z19,z3,z5]),(0,[z0,z18,z25,z1,z2,z3]),(0,[z0,z1,z2,z3,z903,z5]),(0,[z0,z39,z40,z2,z26,z5]),(0,[z0,z1,z2,z3,z904,z5])],[(0,[z905,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z4,z906,z5]),(0,[z0,z323,z9,z2,z3,z5])],[(0,[z0,z1,z907,z2,z3,z5]),(0,[z0,z460,z2,z3,z434,z5]),(0,[z0,z1,z2,z3,z908,z5])],[(0,[z0,z1,z909,z2,z3,z5]),(0,[z910,z1,z2,z3,z4,z5]),(0,[z70,z56,z0,z49,z3,z4]),(0,[z0,z372,z2,z3,z4,z27]),(0,[z910,z30,z1,z2,z3,z5]),(0,[z0,z50,z186,z2,z3,z5])],[(0,[z0,z1,z911,z2,z3,z5]),(0,[z0,z755,z1,z2,z184,z5]),(0,[z0,z912,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z272,z5]),(0,[z0,z1,z913,z2,z3,z5])],[(0,[z0,z1,z2,z3,z305,z348]),(0,[z0,z914,z2,z3,z4,z5])],[(0,[z0,z9,z1,z2,z117,z3]),(0,[z0,z915,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z69,z5]),(0,[z0,z2,z236,z3,z916,z5]),(0,[z56,z0,z3,z4,z394,z109])],[(0,[z0,z1,z242,z33,z3,z5]),(0,[z0,z329,z2,z3,z205,z5]),(0,[z0,z25,z1,z2,z117,z3]),(0,[z0,z182,z1,z309,z3,z5]),(0,[z0,z1,z917,z2,z3,z5])],[(0,[z0,z1,z2,z3,z918,z5]),(0,[z252,z0,z1,z85,z4,z5]),(0,[z0,z1,z2,z3,z35,z784]),(0,[z0,z323,z2,z3,z35,z5]),(1,[z0,z2,z919,z4,z5]),(0,[z56,z0,z30,z1,z3,z109]),(0,[z0,z1,z2,z344,z20,z5]),(0,[z77,z0,z9,z1,z85,z5])],[(0,[z0,z1,z2,z3,z205,z7]),(0,[z0,z1,z2,z3,z920,z5]),(0,[z0,z1,z2,z3,z4,z921]),(0,[z0,z1,z2,z3,z922,z5])],[(0,[z0,z923,z1,z2,z3,z5]),(0,[z0,z1,z2,z26,z142,z5]),(0,[z1,z2,z3,z246,z35,z5]),(0,[z0,z1,z2,z3,z20,z365]),(0,[z0,z1,z2,z3,z924,z5])],[(0,[z0,z1,z2,z3,z4,z784]),(0,[z0,z1,z2,z3,z925,z5]),(0,[z0,z323,z2,z3,z4,z5]),(0,[z0,z182,z10,z3,z21,z5]),(0,[z84,z373,z1,z2,z3,z5]),(0,[z0,z1,z41,z2,z133,z5])]],
   [[(0,[z0,z313,z2,z3,z4,z7]),(0,[z0,z9,z1,z2,z3,z348]),(0,[z0,z1,z2,z3,z926,z5]),(0,[z0,z1,z2,z3,z20,z476]),(0,[z0,z1,z927,z2,z3,z5])],[(0,[z0,z1,z2,z3,z928,z5]),(0,[z62,z504,z1,z2,z3,z4])],[(0,[z0,z25,z1,z2,z3,z348]),(0,[z77,z0,z1,z2,z356,z5]),(0,[z0,z1,z929,z2,z3,z5])],[(0,[z0,z930,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z587,z5]),(0,[z0,z30,z480,z2,z3,z5]),(0,[z0,z1,z2,z3,z931,z5]),(0,[z0,z135,z1,z41,z115,z5])],[(0,[z29,z191,z2,z3,z4,z425]),(0,[z0,z1,z932,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z933]),(0,[z0,z1,z2,z3,z934,z5]),(0,[z0,z30,z175,z2,z3,z5]),(0,[z0,z1,z935,z2,z3,z5])],[(0,[z0,z1,z2,z4,z5,z936]),(0,[z0,z320,z1,z2,z3,z5]),(0,[z51,z0,z49,z3,z4,z5]),(0,[z219,z1,z304,z2,z3,z5])],[(0,[z0,z111,z1,z2,z3,z5]),(0,[z0,z1,z937,z2,z3,z5]),(0,[z0,z1,z2,z3,z938,z5])],[(0,[z0,z1,z2,z3,z939,z5]),(0,[z0,z1,z2,z3,z940,z5]),(0,[z941,z51,z0,z1,z3,z5]),(0,[z51,z0,z1,z3,z20,z5]),(0,[z0,z52,z2,z3,z20,z5]),(0,[z0,z1,z2,z20,z565,z5])],[(0,[z0,z942,z2,z3,z4,z5]),(0,[z61,z1,z40,z33,z3,z5]),(0,[z0,z245,z1,z2,z3,z943]),(0,[z412,z1,z2,z3,z35,z5]),(0,[z0,z1,z944,z2,z3,z5]),(0,[z0,z1,z2,z919,z4,z5]),(0,[z0,z30,z1,z2,z3,z945]),(0,[z738,z0,z1,z2,z3,z5]),(0,[z0,z1,z172,z3,z4,z946]),(0,[z0,z135,z1,z3,z371,z5])],[(0,[z0,z1,z2,z3,z947,z5]),(0,[z0,z1,z40,z2,z3,z425]),(0,[z0,z1,z2,z3,z4,z948]),(0,[z0,z39,z2,z26,z201,z5]),(0,[z949,z0,z1,z3,z4,z5]),(0,[z0,z1,z950,z2,z3,z5]),(0,[z654,z179,z1,z2,z3,z5]),(0,[z1,z951,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z952]),(0,[z0,z953,z1,z2,z35,z5]),(0,[z0,z186,z2,z3,z145,z5]),(0,[z0,z1,z2,z3,z954,z5]),(0,[z56,z0,z1,z3,z159,z109])],[(0,[z0,z955,z329,z2,z3,z5]),(0,[z0,z329,z2,z3,z4,z348]),(0,[z0,z1,z2,z306,z3,z956]),(0,[z0,z1,z41,z535,z4,z5]),(0,[z0,z30,z1,z2,z814,z5]),(0,[z0,z1,z2,z253,z218,z5])],[(0,[z0,z293,z1,z2,z3,z952]),(0,[z0,z1,z2,z3,z957,z310]),(0,[z0,z1,z2,z3,z958,z5])],[(0,[z0,z1,z3,z959,z46,z5]),(0,[z0,z953,z1,z2,z4,z5]),(0,[z0,z960,z1,z2,z3,z5]),(0,[z0,z9,z31,z2,z82,z5]),(0,[z0,z1,z2,z3,z4,z961]),(0,[z56,z0,z1,z3,z4,z486])],[(0,[z0,z962,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z963,z5]),(0,[z0,z9,z964,z2,z3,z5])],[(0,[z112,z30,z1,z132,z3,z5]),(0,[z0,z1,z2,z3,z4,z965]),(0,[z0,z1,z2,z3,z966,z5]),(0,[z97,z1,z2,z66,z24,z5]),(0,[z0,z1,z2,z3,z967,z5]),(0,[z0,z1,z2,z3,z968,z5]),(0,[z0,z969,z1,z2,z3,z5]),(0,[z0,z970,z1,z2,z3,z5]),(0,[z76,z0,z1,z2,z3,z782]),(0,[z0,z25,z31,z2,z82,z5])]],
   [[(0,[z112,z236,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z971,z5]),(0,[z0,z1,z2,z3,z972,z5]),(0,[z56,z0,z25,z1,z3,z109])],[(0,[z70,z0,z417,z3,z4,z5]),(0,[z0,z1,z2,z3,z973,z5]),(0,[z0,z1,z2,z3,z974,z5]),(0,[z112,z1,z261,z132,z3,z5]),(0,[z0,z975,z1,z2,z3,z5]),(0,[z0,z1,z2,z976,z3,z4])],[(0,[z149,z0,z9,z1,z2,z3]),(0,[z149,z0,z342,z1,z2,z3]),(0,[z0,z25,z387,z2,z3,z5]),(0,[z0,z1,z3,z4,z42,z393]),(0,[z0,z30,z50,z2,z3,z71]),(0,[z0,z50,z40,z2,z3,z71])],[(0,[z0,z1,z2,z3,z283,z129])],[(0,[z112,z1,z132,z3,z103,z5]),(0,[z87,z245,z1,z2,z34,z4]),(0,[z0,z1,z2,z3,z181,z5]),(0,[z0,z2,z3,z207,z4,z170]),(0,[z0,z977,z1,z2,z3,z5]),(0,[z0,z2,z3,z183,z5,z394])],[(0,[z0,z1,z2,z3,z814,z5]),(0,[z0,z279,z1,z2,z3,z6]),(0,[z0,z978,z2,z3,z4,z5]),(0,[z0,z39,z30,z2,z26,z5]),(0,[z0,z1,z2,z3,z4,z979])],[(0,[z0,z1,z2,z3,z980,z5]),(0,[z70,z0,z126,z3,z4,z5]),(0,[z0,z1,z2,z3,z981,z5]),(0,[z0,z1,z2,z3,z982,z5]),(0,[z0,z1,z2,z3,z983,z5]),(0,[z0,z1,z2,z3,z5,z984]),(0,[z0,z323,z3,z4,z42,z5])],[(0,[z0,z1,z2,z3,z985,z5]),(0,[z0,z1,z2,z814,z35,z5]),(0,[z0,z1,z2,z886,z4,z5]),(0,[z0,z1,z2,z3,z986,z5]),(0,[z0,z1,z2,z3,z5,z987]),(0,[z0,z988,z52,z2,z3,z5]),(0,[z0,z363,z1,z3,z259,z5])],[(0,[z0,z989,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z129]),(0,[z0,z990,z1,z2,z3,z5])],[(0,[z29,z1,z304,z2,z3,z5]),(0,[z0,z1,z2,z117,z3,z20]),(0,[z0,z1,z2,z3,z991,z5])],[(0,[z29,z0,z28,z2,z3,z5]),(0,[z0,z1,z2,z814,z4,z5]),(0,[z0,z1,z286,z2,z3,z5]),(0,[z112,z1,z304,z2,z3,z5]),(0,[z0,z992,z1,z2,z3,z5]),(0,[z0,z1,z993,z2,z3,z5]),(0,[z0,z994,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z995,z5]),(0,[z0,z1,z2,z3,z996,z5]),(0,[z0,z1,z2,z3,z997,z5]),(0,[z0,z25,z268,z2,z3,z5]),(0,[z0,z1,z2,z3,z998,z5]),(0,[z0,z999,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z46,z425]),(0,[z0,z1,z2,z3,z1000,z5]),(0,[z0,z1,z2,z1001,z4,z5]),(0,[z0,z1,z2,z3,z1002,z5]),(0,[z0,z1003,z1,z2,z3,z5])],[(0,[z149,z0,z1,z2,z3,z46]),(0,[z1,z2,z3,z1004,z4,z5]),(0,[z0,z1,z2,z3,z1005,z5]),(0,[z0,z1,z2,z3,z201,z5]),(0,[z0,z1,z3,z4,z5,z1006]),(0,[z0,z49,z3,z4,z118,z27]),(0,[z0,z1007,z323,z2,z3,z5]),(0,[z0,z28,z2,z3,z255,z5]),(0,[z0,z1,z2,z4,z5,z802])],[(0,[z112,z1,z132,z3,z130,z5]),(0,[z0,z18,z9,z1,z2,z3]),(0,[z1008,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1009,z5])],[(0,[z0,z1010,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1011,z5]),(0,[z0,z1,z2,z3,z205,z5]),(0,[z0,z313,z2,z3,z35,z5]),(0,[z0,z1012,z2,z3,z4,z5]),(0,[z0,z1,z2,z23,z142,z5]),(0,[z0,z1,z1013,z2,z3,z5]),(0,[z77,z0,z36,z1,z85,z5]),(0,[z0,z1,z1014,z2,z3,z5])]],
   [[(0,[z1015,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z124,z3,z5]),(0,[z0,z25,z1,z2,z3,z952]),(0,[z51,z0,z49,z1,z3,z4]),(0,[z0,z1,z2,z3,z1016,z5]),(0,[z0,z1,z40,z3,z567,z5]),(0,[z76,z0,z229,z2,z3,z5])],[(0,[z0,z1017,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1018,z5]),(0,[z0,z30,z1,z172,z3,z42]),(0,[z0,z1,z2,z44,z105,z45])],[(0,[z0,z313,z2,z3,z4,z5]),(0,[z97,z30,z1,z2,z66,z5]),(0,[z0,z25,z2,z3,z427,z5])],[(0,[z29,z191,z2,z3,z65,z5]),(0,[z0,z1,z2,z3,z1019,z5]),(0,[z0,z1,z2,z3,z1020,z5]),(0,[z112,z9,z1,z132,z3,z5]),(0,[z0,z1,z1021,z2,z3,z5]),(0,[z0,z1,z2,z3,z1022,z5]),(0,[z506,z1,z2,z3,z46,z5]),(0,[z0,z1,z1023,z3,z4,z5]),(0,[z0,z1,z2,z3,z627,z5]),(0,[z0,z1,z2,z3,z744,z5])],[(0,[z0,z1,z2,z3,z1024,z5]),(0,[z0,z1,z2,z1025,z35,z5]),(0,[z0,z1,z2,z1026,z3,z5])],[(0,[z112,z25,z1,z132,z3,z5]),(0,[z0,z1,z2,z3,z1027,z5]),(0,[z0,z2,z3,z4,z5,z1028]),(0,[z0,z1,z2,z1029,z3,z5]),(0,[z0,z1,z40,z2,z3,z1030]),(0,[z0,z1,z2,z44,z4,z802])],[(0,[z0,z1,z2,z3,z1031,z5]),(0,[z0,z1,z2,z253,z142,z5]),(0,[z0,z9,z1,z3,z422,z5]),(0,[z0,z404,z1,z2,z24,z5])],[(0,[z0,z1,z2,z1025,z4,z5]),(0,[z0,z1,z40,z208,z3,z5]),(0,[z0,z1,z1032,z3,z4,z5]),(0,[z0,z570,z1,z138,z3,z5]),(0,[z0,z1,z2,z3,z593,z5]),(0,[z0,z1,z2,z3,z5,z1033])],[(0,[z0,z1,z2,z3,z4,z881]),(0,[z0,z1,z2,z306,z3,z23]),(0,[z0,z480,z2,z3,z576,z5]),(0,[z0,z49,z2,z3,z4,z476]),(0,[z51,z0,z3,z4,z71,z5])],[(0,[z0,z342,z1,z2,z184,z5]),(0,[z0,z1,z2,z737,z4,z5]),(0,[z0,z39,z25,z2,z26,z5]),(0,[z0,z1,z235,z41,z115,z5]),(0,[z0,z1034,z423,z2,z3,z5])],[(0,[z252,z0,z1,z2,z1035,z5]),(0,[z0,z1,z2,z3,z1036,z4]),(0,[z0,z1,z2,z3,z222,z5]),(0,[z0,z30,z2,z3,z5,z394]),(0,[z51,z0,z1,z3,z4,z54]),(0,[z0,z1037,z1,z2,z3,z5])],[(0,[z0,z1038,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z1039,z5]),(0,[z0,z1,z2,z3,z1040,z5]),(0,[z0,z1,z197,z2,z117,z3]),(0,[z0,z25,z442,z2,z3,z5]),(0,[z0,z1,z2,z1041,z3,z4]),(1,[z0,z1,z719,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1042]),(0,[z0,z2,z236,z184,z4,z5]),(0,[z0,z30,z1,z2,z1043,z5]),(0,[z0,z49,z2,z3,z24,z27])],[(0,[z0,z1,z3,z46,z5,z118]),(0,[z0,z1,z2,z3,z1044,z5]),(0,[z0,z1045,z1,z2,z3,z5]),(0,[z188,z0,z2,z59,z3,z5]),(0,[z0,z1,z3,z792,z93,z5])],[(0,[z0,z841,z1,z2,z3,z5]),(0,[z0,z313,z2,z3,z305,z5]),(0,[z0,z1046,z1,z2,z3,z5]),(0,[z0,z1,z2,z272,z20,z5]),(0,[z0,z1,z2,z3,z283,z170])],[(0,[z0,z1,z2,z3,z1047,z5]),(0,[z0,z1,z2,z1048,z4,z5]),(0,[z0,z30,z25,z2,z3,z5])]],
   [[(0,[z1049,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z20,z425]),(0,[z61,z1,z33,z3,z24,z5]),(0,[z0,z1050,z1,z2,z3,z5])],[(0,[z0,z1,z1051,z2,z3,z5]),(0,[z0,z1,z41,z636,z4,z5]),(0,[z131,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z44,z46,z45]),(0,[z0,z1,z2,z3,z1052,z5]),(0,[z0,z1,z2,z3,z633,z5])],[(0,[z0,z1,z2,z1053,z4,z5]),(0,[z252,z0,z2,z236,z4,z5]),(0,[z0,z1054,z1,z2,z3,z5]),(0,[z0,z1,z1055,z2,z3,z5]),(0,[z188,z0,z175,z2,z3,z5]),(0,[z0,z1,z2,z3,z159,z5]),(0,[z0,z1056,z1,z2,z3,z5])],[(0,[z210,z0,z2,z295,z3,z4]),(0,[z0,z1,z172,z3,z35,z42]),(0,[z0,z1,z2,z3,z1057,z4]),(0,[z0,z1,z1058,z2,z3,z5])],[(0,[z0,z1,z208,z3,z24,z5]),(0,[z87,z1,z2,z34,z4,z348]),(0,[z0,z1,z2,z3,z1059,z5]),(0,[z0,z1,z2,z3,z23,z1060]),(0,[z0,z2,z3,z46,z1061,z5]),(0,[z0,z1,z2,z3,z5,z1062]),(0,[z0,z1063,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1064,z5])],[(0,[z210,z0,z2,z3,z24,z5]),(0,[z378,z1,z2,z132,z3,z5]),(0,[z0,z245,z1,z40,z2,z3]),(0,[z214,z1,z2,z3,z35,z5]),(0,[z0,z335,z1,z2,z4,z54]),(0,[z0,z30,z1,z2,z3,z170]),(0,[z0,z9,z1,z172,z3,z42])],[(0,[z282,z73,z2,z3,z513,z5]),(0,[z0,z1,z2,z3,z4,z1065]),(0,[z97,z9,z1,z2,z66,z5]),(0,[z0,z49,z2,z3,z46,z27]),(0,[z0,z1,z2,z3,z1066,z5]),(0,[z0,z1,z2,z3,z1067,z5]),(0,[z0,z28,z2,z3,z26,z5]),(0,[z0,z1,z172,z3,z4,z42])],[(0,[z0,z279,z1,z2,z3,z5]),(0,[z0,z1,z40,z2,z295,z3]),(0,[z227,z1,z2,z3,z587,z5]),(0,[z0,z1,z2,z3,z1068,z5]),(0,[z0,z1,z1069,z2,z3,z5])],[(0,[z0,z391,z1,z2,z3,z5]),(0,[z112,z1,z132,z3,z20,z5]),(0,[z0,z391,z1,z132,z3,z5]),(0,[z97,z25,z1,z2,z66,z5]),(0,[z0,z1,z2,z3,z1070,z5]),(0,[z0,z1,z2,z3,z4,z1071]),(0,[z0,z2,z3,z4,z5,z1072])],[(0,[z0,z1,z2,z3,z312,z5]),(0,[z70,z0,z3,z4,z71,z42]),(0,[z0,z1,z2,z3,z4,z1073]),(0,[z0,z50,z2,z3,z20,z71]),(0,[z0,z1,z3,z4,z5,z946])],[(0,[z0,z1,z2,z3,z1074,z5]),(0,[z29,z191,z2,z3,z24,z5]),(0,[z61,z1,z33,z3,z46,z5]),(0,[z0,z1075,z1,z144,z3,z5]),(1,[z0,z1,z2,z886,z5]),(0,[z0,z25,z2,z3,z5,z449]),(0,[z0,z98,z1,z2,z627,z54])],[(0,[z0,z1,z40,z144,z3,z5]),(0,[z0,z1,z2,z3,z254,z5]),(0,[z0,z30,z423,z2,z3,z5]),(0,[z0,z1,z2,z3,z1076,z5]),(0,[z56,z0,z9,z1,z3,z109])],[(0,[z0,z180,z191,z2,z3,z5]),(0,[z0,z1,z2,z3,z1077,z4]),(0,[z0,z1,z1078,z2,z3,z5]),(0,[z0,z2,z3,z207,z4,z129])],[(0,[z0,z1,z2,z3,z1079,z5]),(0,[z0,z9,z1,z2,z306,z3]),(0,[z0,z1,z2,z3,z1080,z5]),(0,[z0,z1,z3,z1081,z4,z5]),(0,[z0,z1,z2,z3,z1082,z5])],[(0,[z0,z1,z208,z3,z46,z5]),(0,[z0,z1,z2,z3,z257,z5]),(0,[z0,z25,z1,z2,z3,z881]),(0,[z0,z1,z2,z3,z1083,z5]),(0,[z77,z0,z1,z2,z133,z5]),(0,[z0,z9,z2,z3,z5,z394]),(0,[z56,z0,z1,z3,z4,z946])],[(0,[z0,z25,z1,z2,z306,z3]),(0,[z0,z1,z1084,z3,z46,z5]),(0,[z0,z1,z2,z3,z1085,z5]),(0,[z57,z1,z2,z3,z310,z5])]],
   [[(0,[z0,z1,z2,z3,z1086,z5]),(0,[z0,z1087,z1,z2,z3,z5]),(0,[z0,z1088,z313,z2,z3,z5]),(0,[z0,z1,z2,z3,z35,z365]),(0,[z0,z1,z2,z3,z1089,z5]),(0,[z0,z1,z2,z3,z139,z5]),(0,[z0,z25,z2,z3,z5,z394]),(0,[z0,z36,z1,z2,z3,z5]),(0,[z0,z9,z1,z3,z792,z5]),(0,[z56,z0,z1,z3,z24,z109]),(0,[z0,z1,z2,z3,z13,z249]),(0,[z0,z98,z1,z2,z4,z802])],[(0,[z0,z1090,z1,z2,z3,z5]),(0,[z0,z1,z2,z1091,z4,z5]),(0,[z0,z1,z2,z3,z1092,z5]),(0,[z0,z1,z2,z3,z4,z1093]),(0,[z0,z1,z2,z1094,z35,z5]),(0,[z0,z1,z2,z3,z1095,z212]),(0,[z0,z1,z1096,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1097,z4]),(0,[z112,z210,z132,z3,z4,z5]),(0,[z0,z1098,z1,z2,z4,z5]),(0,[z101,z1,z2,z495,z3,z4]),(0,[z70,z0,z1,z138,z3,z5]),(0,[z0,z30,z2,z59,z3,z5]),(0,[z0,z1,z2,z3,z1099,z5])],[(0,[z0,z812,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z772,z310]),(0,[z0,z1,z2,z3,z4,z365]),(0,[z0,z30,z1,z2,z3,z365]),(0,[z0,z1,z2,z3,z1100,z5]),(0,[z0,z1,z2,z3,z24,z1060])],[(0,[z29,z191,z2,z3,z46,z5]),(0,[z0,z1,z1101,z2,z3,z5]),(0,[z0,z1,z2,z3,z1102,z5]),(0,[z0,z1,z2,z1094,z4,z5]),(0,[z0,z320,z1,z2,z586,z5])],[(0,[z0,z1,z1103,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z476]),(0,[z0,z52,z2,z3,z283,z5]),(0,[z0,z1,z2,z44,z20,z45])],[(0,[z1,z286,z304,z2,z3,z5]),(0,[z97,z1,z2,z66,z94,z5]),(0,[z77,z0,z1,z242,z3,z5]),(0,[z0,z2,z3,z4,z1104,z5]),(0,[z0,z1105,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1106,z5])],[(0,[z0,z1107,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1108,z5]),(0,[z0,z1,z2,z3,z1109,z5]),(0,[z76,z70,z0,z19,z3,z5]),(0,[z0,z1,z2,z3,z1110,z5]),(0,[z0,z1111,z1,z2,z3,z4]),(0,[z0,z30,z1,z2,z3,z1112]),(0,[z0,z1,z2,z218,z24,z5]),(0,[z0,z2,z3,z207,z24,z5]),(0,[z0,z1113,z1,z2,z3,z5])],[(1,[z1,z2,z737,z4,z5]),(0,[z0,z1,z2,z34,z356,z5]),(0,[z0,z2,z3,z733,z145,z5]),(0,[z0,z1,z2,z3,z232,z5]),(0,[z0,z1114,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z13,z265]),(0,[z0,z9,z1,z2,z3,z170]),(0,[z0,z1,z1115,z2,z3,z5])],[(0,[z0,z1,z1116,z2,z3,z5]),(0,[z0,z1,z2,z3,z1117,z5]),(0,[z0,z1,z2,z3,z1118,z5]),(0,[z0,z1,z2,z196,z20,z5]),(0,[z70,z0,z25,z19,z3,z5]),(0,[z0,z1,z2,z3,z1119,z5]),(0,[z0,z49,z2,z3,z20,z27])],[(0,[z252,z0,z30,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1120]),(0,[z0,z279,z2,z3,z169,z5]),(0,[z0,z1121,z1,z2,z3,z5]),(0,[z56,z0,z1,z3,z4,z476]),(0,[z0,z1,z2,z3,z4,z945]),(0,[z0,z1122,z2,z3,z4,z5])],[(0,[z333,z1,z2,z3,z46,z5]),(0,[z238,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z586,z24,z5])],[(0,[z0,z38,z1,z2,z356,z5]),(0,[z0,z480,z2,z3,z260,z5]),(0,[z0,z1,z2,z3,z1095,z5])],[(0,[z61,z1,z33,z3,z20,z5])],[(0,[z0,z1123,z1,z2,z3,z5]),(0,[z0,z9,z423,z2,z3,z5])]],
   [[(0,[z29,z2,z539,z3,z4,z5]),(0,[z70,z0,z18,z2,z3,z4]),(0,[z0,z323,z172,z2,z3,z4])],[(0,[z252,z0,z1,z2,z35,z5]),(0,[z0,z1,z1124,z2,z3,z5]),(0,[z0,z9,z1,z347,z3,z5])],[(0,[z0,z1,z2,z3,z1125,z5]),(0,[z0,z1,z2,z3,z1126,z5]),(0,[z0,z1127,z2,z3,z4,z5]),(0,[z0,z1,z208,z3,z20,z5]),(0,[z0,z1,z719,z85,z4,z5]),(0,[z0,z1,z2,z3,z1128,z5]),(0,[z0,z98,z423,z2,z4,z54])],[(0,[z191,z850,z2,z3,z4,z5]),(0,[z551,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z1129,z5]),(0,[z0,z1,z2,z3,z1130,z5]),(0,[z0,z1,z1084,z3,z20,z5])],[(0,[z252,z0,z1,z2,z4,z5]),(0,[z0,z1,z851,z2,z3,z5]),(0,[z0,z1,z2,z3,z1131,z5]),(0,[z0,z39,z9,z2,z26,z5]),(0,[z0,z481,z1,z309,z3,z5]),(0,[z0,z135,z1,z2,z3,z5])],[(0,[z0,z1,z1132,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1133]),(0,[z0,z335,z1,z2,z20,z5]),(0,[z0,z1,z2,z3,z1134,z5]),(0,[z0,z1,z2,z24,z20,z5])],[(0,[z0,z1,z2,z3,z1135,z5]),(0,[z0,z1,z2,z3,z201,z215]),(0,[z0,z1,z2,z3,z1136,z5]),(0,[z0,z423,z2,z3,z434,z5])],[(0,[z0,z480,z73,z2,z3,z5]),(0,[z0,z1,z2,z3,z1137,z5]),(0,[z0,z31,z2,z82,z35,z5]),(0,[z0,z9,z1,z2,z3,z365]),(0,[z0,z1,z2,z473,z20,z5]),(0,[z0,z1,z2,z3,z1138,z5]),(1,[z0,z1,z2,z4,z802])],[(0,[z29,z191,z2,z3,z20,z5]),(0,[z0,z1,z144,z3,z24,z5]),(0,[z0,z1139,z1,z2,z3,z5]),(0,[z0,z480,z10,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z1140]),(0,[z0,z1,z1141,z2,z3,z5])],[(0,[z0,z1,z1142,z2,z3,z5]),(0,[z0,z1143,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z476]),(0,[z0,z25,z1,z2,z3,z365]),(0,[z77,z0,z1,z719,z4,z5])],[(0,[z0,z1,z2,z3,z1144,z5]),(0,[z0,z1,z2,z3,z35,z129]),(0,[z1145,z0,z1,z2,z3,z5]),(0,[z0,z31,z2,z82,z4,z5]),(0,[z0,z1146,z1,z2,z3,z5])],[(0,[z0,z1147,z1,z2,z3,z5]),(0,[z0,z1,z40,z474,z3,z5]),(0,[z0,z1,z2,z3,z1148,z5]),(0,[z0,z1,z2,z3,z1149,z5]),(0,[z0,z1,z2,z3,z13,z250]),(0,[z0,z1,z2,z3,z1150,z5]),(0,[z0,z1,z2,z3,z1151,z5]),(0,[z0,z2,z3,z4,z795,z27]),(0,[z0,z1,z2,z3,z1152,z5])],[(0,[z97,z1,z2,z66,z46,z5]),(0,[z70,z0,z180,z2,z3,z5]),(0,[z0,z1,z3,z4,z42,z476]),(0,[z0,z1,z1153,z3,z4,z5])],[(0,[z0,z1,z1154,z3,z4,z5]),(0,[z0,z1155,z2,z3,z4,z5]),(0,[z0,z245,z1,z2,z3,z20]),(0,[z0,z30,z1,z2,z3,z129]),(0,[z0,z1007,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1156,z5]),(0,[z0,z1,z2,z3,z4,z129])],[(0,[z0,z1,z2,z3,z1157,z5]),(0,[z0,z30,z2,z428,z3,z5]),(0,[z0,z1158,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z1025,z5])],[(0,[z0,z1,z1159,z3,z4,z5]),(0,[z252,z0,z25,z1,z2,z5]),(0,[z0,z1,z2,z3,z4,z1160]),(0,[z0,z1,z2,z3,z1161,z5]),(0,[z0,z91,z1,z2,z272,z5]),(0,[z0,z50,z2,z3,z4,z795]),(0,[z0,z1,z2,z3,z1162,z5])]],
   [[(0,[z0,z110,z2,z3,z4,z27]),(0,[z0,z1,z2,z133,z24,z5])],[(0,[z0,z179,z1,z2,z3,z5]),(0,[z0,z1163,z1,z2,z3,z5])],[(0,[z0,z1,z144,z3,z46,z5]),(0,[z941,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1164]),(0,[z0,z1,z2,z3,z1165,z5])],[(0,[z0,z1166,z2,z3,z4,z5]),(0,[z0,z1,z1167,z2,z3,z5]),(0,[z0,z182,z1,z138,z3,z5]),(0,[z0,z1,z2,z3,z1168,z5]),(0,[z0,z1,z3,z959,z20,z5])],[(0,[z0,z1,z2,z1169,z4,z5]),(0,[z1,z2,z3,z35,z46,z5]),(0,[z0,z179,z1,z3,z166,z5]),(0,[z0,z1,z2,z3,z5,z1170])],[(0,[z0,z955,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z957,z4]),(0,[z0,z1,z2,z3,z1171,z5]),(0,[z0,z49,z40,z2,z3,z27]),(1,[z0,z1,z3,z4,z946])],[(0,[z0,z1172,z1,z2,z3,z5]),(0,[z0,z2,z236,z3,z35,z5]),(0,[z87,z1,z2,z34,z205,z5])],[(0,[z0,z1,z2,z3,z5,z1173]),(0,[z0,z2,z3,z4,z71,z795])],[(0,[z0,z9,z50,z2,z3,z71]),(0,[z0,z175,z296,z2,z3,z5])],[(0,[z0,z2,z236,z3,z4,z5]),(0,[z0,z1,z2,z3,z1174,z5]),(0,[z87,z313,z2,z34,z4,z5]),(0,[z0,z2,z3,z20,z5,z394])],[(0,[z0,z1,z2,z295,z3,z35]),(0,[z0,z1,z2,z3,z1175,z5]),(0,[z0,z1,z2,z3,z1176,z5]),(0,[z0,z91,z31,z2,z82,z5]),(0,[z0,z1,z2,z3,z1177,z5]),(0,[z0,z25,z50,z2,z3,z71]),(0,[z0,z1,z2,z3,z1178,z5]),(0,[z0,z1,z41,z115,z4,z170]),(0,[z0,z1,z40,z2,z44,z45])],[(0,[z0,z1,z2,z1179,z3,z4]),(0,[z0,z1,z2,z3,z1180,z5]),(0,[z0,z2,z3,z46,z5,z394]),(0,[z0,z182,z10,z3,z312,z5]),(0,[z0,z1,z2,z3,z573,z5]),(0,[z0,z1,z1181,z2,z3,z5])],[(0,[z0,z1182,z1,z2,z3,z5]),(0,[z0,z1,z2,z184,z24,z5]),(0,[z0,z1183,z1,z2,z3,z5]),(0,[z0,z1184,z1,z2,z3,z5]),(0,[z0,z1,z2,z1185,z4,z5]),(0,[z0,z1,z2,z3,z5,z1186]),(0,[z0,z1,z2,z3,z1187,z5])],[(0,[z0,z1,z2,z3,z1188,z5]),(0,[z0,z1,z2,z3,z1189,z425]),(0,[z0,z1,z2,z1190,z3,z5]),(0,[z0,z1,z40,z2,z3,z1191])],[(0,[z210,z0,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z1192,z5]),(0,[z0,z9,z1,z390,z3,z5])]],
   [[(0,[z97,z1,z2,z66,z20,z5]),(0,[z0,z307,z1,z2,z3,z5]),(0,[z0,z988,z1,z2,z3,z5]),(0,[z0,z1193,z2,z3,z4,z5])],[(0,[z0,z1194,z1,z2,z3,z5]),(0,[z0,z1,z40,z3,z318,z5]),(0,[z0,z813,z1,z2,z3,z5]),(0,[z0,z1,z2,z311,z20,z5]),(0,[z0,z1,z2,z3,z726,z5]),(0,[z0,z9,z1,z2,z3,z129])],[(0,[z0,z1195,z1,z2,z3,z5]),(0,[z0,z423,z2,z3,z35,z5]),(0,[z0,z39,z2,z26,z4,z365])],[(0,[z112,z72,z1,z2,z3,z5]),(0,[z1,z2,z3,z46,z5,z650]),(0,[z0,z1,z2,z3,z1196,z5]),(0,[z0,z1,z2,z3,z436,z250]),(0,[z188,z0,z1,z2,z3,z476]),(0,[z0,z25,z1,z2,z3,z129]),(0,[z0,z363,z1,z41,z3,z5])],[(0,[z29,z191,z40,z2,z3,z5]),(0,[z61,z30,z1,z33,z3,z5]),(0,[z0,z1,z1197,z2,z3,z5]),(0,[z620,z1,z2,z3,z46,z5]),(0,[z0,z1,z1198,z2,z3,z5])],[(0,[z0,z30,z1,z2,z3,z425]),(0,[z0,z1,z2,z3,z1199,z5]),(0,[z0,z1,z2,z3,z35,z170]),(0,[z70,z0,z9,z19,z3,z5]),(0,[z0,z423,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1200,z5]),(0,[z0,z1,z3,z37,z792,z5])],[(0,[z0,z1,z144,z3,z20,z5]),(0,[z0,z1,z2,z352,z142,z5]),(0,[z0,z182,z3,z4,z5,z500]),(0,[z0,z1,z2,z3,z1201,z5]),(0,[z0,z1,z2,z3,z230,z5]),(0,[z247,z1,z2,z3,z587,z5])],[(0,[z0,z293,z1,z2,z3,z425]),(0,[z0,z1,z2,z184,z46,z5]),(0,[z0,z1088,z1,z2,z3,z5]),(0,[z0,z813,z2,z3,z34,z5]),(0,[z0,z1,z2,z3,z1202,z5]),(0,[z0,z1,z448,z2,z3,z5]),(0,[z0,z1,z2,z218,z85,z5]),(0,[z0,z1,z2,z3,z1203,z5])],[(0,[z29,z191,z2,z3,z233,z5]),(0,[z0,z1,z2,z3,z1204,z5]),(0,[z0,z1,z2,z3,z1205,z5]),(0,[z0,z1206,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z170])],[(0,[z282,z111,z73,z2,z3,z5]),(0,[z0,z391,z1,z3,z37,z5]),(0,[z0,z30,z307,z2,z3,z5]),(0,[z0,z1,z2,z3,z1207,z5])],[(0,[z0,z1,z2,z3,z1208,z5]),(0,[z0,z1,z2,z3,z1209,z5]),(0,[z112,z1,z132,z3,z35,z5]),(0,[z0,z1,z2,z306,z3,z46]),(0,[z0,z1,z1210,z2,z3,z5]),(0,[z0,z25,z1,z172,z3,z42]),(0,[z0,z49,z126,z2,z3,z4]),(0,[z0,z1,z235,z2,z3,z5]),(0,[z0,z1,z2,z3,z399,z170]),(0,[z0,z1,z2,z3,z13,z328]),(0,[z0,z1,z2,z3,z1211,z5])],[(0,[z0,z1,z2,z3,z1212,z5]),(0,[z0,z50,z2,z3,z35,z71]),(0,[z0,z1,z172,z361,z3,z4]),(0,[z0,z1,z2,z3,z4,z946]),(0,[z0,z1,z2,z3,z5,z1213])],[(0,[z0,z1,z2,z3,z1214,z5]),(0,[z0,z180,z2,z82,z3,z5]),(0,[z188,z0,z1,z2,z3,z1030])],[(0,[z112,z1,z132,z3,z4,z5]),(0,[z1215,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1216,z6]),(0,[z0,z30,z88,z2,z3,z5]),(0,[z0,z50,z2,z3,z4,z71]),(0,[z0,z91,z2,z3,z427,z5])],[(0,[z0,z1,z2,z3,z1217,z5]),(0,[z293,z373,z1,z2,z3,z5]),(0,[z0,z1218,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1219,z5]),(0,[z0,z307,z2,z3,z260,z5]),(0,[z51,z0,z1,z3,z198,z5]),(0,[z0,z1,z2,z3,z1220,z5]),(0,[z0,z98,z1,z2,z24,z54])]],
   [[(0,[z0,z1,z40,z2,z3,z7])],[(0,[z0,z480,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1221,z5]),(0,[z0,z1,z2,z3,z35,z831]),(0,[z0,z1,z2,z3,z1222,z5]),(0,[z0,z1,z2,z3,z60,z498]),(0,[z0,z1,z96,z3,z92,z5])],[(0,[z0,z1,z2,z3,z4,z1223]),(0,[z210,z0,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z136,z365]),(0,[z0,z25,z186,z2,z3,z5]),(0,[z0,z1224,z2,z3,z4,z5]),(0,[z0,z52,z41,z115,z4,z5])],[(0,[z0,z1,z2,z3,z1225,z5]),(0,[z0,z1,z2,z3,z1226,z5]),(0,[z188,z910,z1,z2,z3,z5]),(0,[z0,z1,z2,z719,z4,z5])],[(0,[z0,z1,z2,z3,z1227,z5]),(0,[z0,z1,z2,z3,z1228,z5]),(0,[z0,z1,z2,z3,z4,z831]),(0,[z0,z1,z40,z605,z3,z5]),(0,[z0,z2,z3,z919,z4,z5]),(0,[z0,z1,z2,z3,z1229,z5]),(0,[z0,z9,z1,z3,z5,z622])],[(0,[z0,z1,z2,z3,z35,z476]),(0,[z0,z30,z2,z3,z733,z5]),(0,[z0,z1230,z2,z3,z4,z5])],[(0,[z1231,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1232]),(0,[z0,z180,z25,z2,z3,z5])],[(0,[z0,z31,z2,z435,z4,z5]),(0,[z252,z0,z1,z2,z295,z4]),(0,[z0,z329,z2,z3,z24,z5]),(0,[z0,z1,z2,z3,z1233,z5]),(0,[z0,z9,z1,z96,z3,z5])],[(0,[z61,z9,z1,z33,z3,z5]),(0,[z0,z1,z2,z3,z1234,z46]),(0,[z0,z1,z2,z3,z4,z476]),(0,[z0,z1,z2,z3,z1235,z5]),(0,[z0,z49,z30,z2,z3,z27]),(0,[z324,z1,z286,z2,z3,z5])],[(0,[z0,z1,z2,z3,z24,z6]),(0,[z0,z9,z1,z2,z3,z425]),(0,[z112,z252,z1,z132,z4,z5]),(0,[z0,z1,z2,z3,z24,z7]),(0,[z0,z1,z2,z24,z142,z5]),(0,[z70,z0,z1,z2,z886,z5]),(0,[z0,z1,z2,z3,z1236,z5]),(0,[z0,z1237,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1238])],[(0,[z252,z0,z9,z1,z2,z5]),(0,[z252,z0,z342,z1,z2,z5]),(0,[z61,z25,z1,z33,z3,z5]),(0,[z0,z182,z10,z3,z181,z5]),(0,[z0,z1,z2,z3,z4,z1112]),(0,[z0,z1,z2,z3,z1239,z5]),(0,[z0,z1240,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1241,z5]),(0,[z0,z25,z1,z2,z3,z425]),(0,[z0,z1242,z1,z2,z3,z5]),(0,[z0,z40,z2,z236,z3,z5]),(0,[z0,z1,z2,z184,z20,z5]),(0,[z0,z179,z1,z242,z3,z5]),(0,[z0,z18,z1,z2,z3,z35]),(0,[z0,z1243,z1,z2,z3,z5])],[(0,[z0,z850,z2,z3,z4,z5]),(0,[z51,z0,z1,z3,z35,z5]),(0,[z0,z52,z2,z3,z35,z5]),(0,[z0,z1244,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1245]),(0,[z729,z0,z1,z2,z3,z5]),(0,[z56,z0,z1,z3,z46,z109]),(0,[z0,z1,z40,z3,z5,z118])],[(0,[z0,z1,z2,z3,z1246,z5]),(0,[z0,z25,z1,z2,z3,z170]),(0,[z0,z323,z2,z3,z4,z71])],[(0,[z0,z1,z2,z1247,z4,z5]),(0,[z1248,z0,z1,z2,z3,z5]),(0,[z0,z52,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1249,z5]),(0,[z51,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1250,z5]),(0,[z0,z1,z2,z3,z1251,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1252]),(0,[z0,z9,z1,z629,z3,z5]),(0,[z0,z1,z2,z3,z1253,z5]),(0,[z0,z1,z2,z1254,z3,z5]),(0,[z0,z1,z3,z4,z5,z1255]),(0,[z0,z1,z2,z3,z1256,z5]),(0,[z0,z1257,z1,z2,z3,z5]),(0,[z76,z0,z1,z347,z3,z5]),(0,[z0,z1,z1258,z2,z3,z5])],[(0,[z279,z378,z1,z2,z3,z5]),(0,[z210,z0,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z1259,z5]),(0,[z0,z1,z2,z3,z4,z1030]),(0,[z0,z30,z1,z2,z3,z1030]),(0,[z0,z1,z2,z3,z5,z1260]),(0,[z0,z52,z2,z3,z399,z5]),(0,[z0,z1,z2,z3,z67,z879])],[(0,[z0,z1261,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z768,z63]),(0,[z0,z1,z2,z3,z1262,z5]),(0,[z0,z135,z1,z2,z580,z5]),(0,[z0,z1,z3,z4,z42,z946]),(0,[z0,z1,z2,z3,z879,z5])],[(0,[z0,z1263,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z46,z6]),(0,[z0,z1,z2,z3,z1264,z5]),(0,[z0,z30,z1,z208,z3,z5]),(0,[z0,z1,z2,z3,z46,z7]),(0,[z0,z1265,z1,z2,z3,z5]),(0,[z0,z1,z41,z115,z4,z129]),(0,[z0,z1,z2,z3,z5,z1266])],[(0,[z0,z1,z2,z3,z65,z5]),(0,[z0,z2,z3,z207,z46,z5]),(0,[z1267,z0,z1,z2,z3,z5]),(0,[z0,z25,z423,z2,z3,z5]),(0,[z0,z1,z40,z41,z115,z5])],[],[(0,[z210,z0,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z1268,z5]),(0,[z0,z1,z2,z3,z1269,z5]),(0,[z0,z1,z2,z3,z67,z466]),(0,[z0,z2,z3,z4,z5,z795])],[(0,[z0,z39,z2,z26,z24,z5]),(0,[z0,z1270,z1,z2,z3,z4]),(0,[z0,z1271,z1,z2,z3,z5])],[(0,[z0,z1272,z313,z2,z3,z5]),(0,[z131,z72,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z35,z1140]),(0,[z0,z1,z2,z1273,z3,z4])],[(0,[z61,z1,z33,z3,z299,z5]),(0,[z0,z1274,z1,z2,z3,z5]),(0,[z0,z1,z1275,z2,z3,z5]),(0,[z0,z1,z2,z3,z1276,z5])],[(0,[z0,z1,z2,z1277,z3,z5])],[(0,[z0,z1,z2,z1278,z4,z5]),(0,[z0,z1,z2,z3,z4,z1140]),(0,[z149,z0,z2,z236,z3,z4]),(0,[z0,z1,z2,z295,z3,z24]),(0,[z0,z1279,z1,z2,z3,z5]),(0,[z0,z25,z2,z3,z733,z5])],[(0,[z0,z1,z2,z3,z1280,z5]),(0,[z0,z1,z2,z3,z23,z5]),(0,[z0,z49,z25,z2,z3,z27]),(0,[z0,z1,z3,z24,z5,z118])],[(0,[z0,z1,z2,z3,z1281,z5]),(0,[z210,z0,z2,z184,z4,z5]),(0,[z0,z1,z2,z3,z772,z4]),(0,[z0,z1,z2,z3,z1282,z5]),(0,[z0,z1283,z2,z3,z4,z5]),(0,[z0,z1284,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1285,z5]),(0,[z0,z1,z2,z3,z1286,z5]),(0,[z0,z1287,z1,z2,z3,z5]),(0,[z0,z25,z1,z2,z3,z476]),(0,[z0,z1,z41,z115,z24,z5])],[(0,[z0,z1288,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z94,z5]),(0,[z0,z1289,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z24,z212]),(0,[z0,z2,z730,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1290])]],
   [[(0,[z0,z1,z2,z3,z1216,z5]),(0,[z654,z1,z2,z3,z46,z5]),(0,[z0,z18,z10,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1291]),(0,[z0,z1,z1292,z2,z3,z5]),(0,[z0,z1293,z2,z3,z4,z5])],[(0,[z603,z1,z2,z3,z46,z5]),(0,[z0,z1294,z2,z3,z4,z5]),(0,[z0,z644,z2,z3,z4,z27]),(0,[z0,z1,z2,z3,z5,z1295]),(0,[z0,z1,z2,z3,z1296,z5]),(0,[z0,z9,z1,z3,z639,z5]),(0,[z56,z0,z1,z3,z20,z109]),(0,[z0,z1,z2,z3,z5,z1297])],[(0,[z0,z1,z1298,z2,z3,z5]),(0,[z29,z30,z191,z2,z3,z5]),(0,[z0,z279,z1,z2,z3,z784]),(0,[z0,z1299,z2,z3,z207,z5]),(0,[z0,z1,z2,z3,z399,z129]),(0,[z0,z1300,z1,z2,z3,z5])],[(0,[z0,z30,z1,z2,z295,z3]),(0,[z0,z1,z1301,z3,z4,z5]),(0,[z0,z1,z2,z3,z1302,z5]),(0,[z0,z1,z2,z3,z1303,z5]),(0,[z0,z30,z2,z3,z410,z5]),(0,[z0,z25,z468,z2,z3,z5]),(0,[z0,z1,z1304,z2,z3,z5]),(0,[z0,z1,z40,z315,z3,z5]),(0,[z0,z460,z2,z3,z627,z5])],[(0,[z112,z342,z1,z132,z3,z5]),(0,[z0,z1,z2,z20,z647,z5]),(0,[z101,z1,z2,z3,z24,z114]),(0,[z51,z0,z1,z3,z4,z109]),(0,[z0,z1,z2,z3,z102,z5])],[(0,[z0,z1,z261,z2,z295,z3]),(0,[z0,z1,z2,z3,z1305,z5]),(0,[z0,z293,z2,z3,z482,z5]),(0,[z1,z2,z3,z35,z1004,z5]),(0,[z0,z30,z2,z3,z375,z5]),(0,[z0,z1,z2,z3,z105,z5])],[(0,[z0,z25,z1,z2,z3,z1306]),(0,[z0,z1,z2,z225,z4,z45]),(0,[z56,z0,z323,z3,z4,z109])],[(0,[z0,z373,z1,z2,z3,z5]),(0,[z0,z9,z1,z208,z3,z5]),(0,[z0,z30,z1,z144,z3,z5]),(0,[z0,z1,z2,z3,z20,z7]),(0,[z0,z182,z10,z3,z633,z5]),(0,[z0,z1,z235,z3,z542,z5])],[(1,[z0,z1,z2,z814,z5]),(0,[z1307,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1308,z5]),(0,[z0,z2,z3,z207,z20,z5])],[(0,[z0,z1,z2,z295,z3,z4]),(0,[z0,z1,z2,z1309,z3,z5]),(0,[z0,z1,z2,z295,z184,z4]),(0,[z0,z1310,z2,z3,z4,z5]),(0,[z0,z1,z3,z959,z4,z5]),(0,[z0,z1,z2,z3,z943,z5]),(0,[z0,z1311,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1312,z5]),(0,[z0,z1313,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z507,z5]),(0,[z0,z460,z2,z3,z4,z45])],[],[(0,[z0,z1,z2,z3,z24,z5]),(1,[z850,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1314,z5]),(0,[z0,z1,z2,z3,z1315,z5]),(0,[z0,z1,z1316,z2,z3,z5]),(0,[z0,z1,z286,z3,z388,z5]),(0,[z0,z1,z2,z3,z1317,z5])],[(0,[z0,z1,z2,z435,z20,z5]),(0,[z0,z2,z3,z26,z4,z6]),(0,[z0,z1,z2,z3,z1318,z5]),(0,[z0,z1319,z2,z3,z46,z5]),(0,[z0,z363,z1,z3,z85,z5])],[(0,[z0,z1,z2,z1320,z35,z5]),(0,[z0,z1,z2,z3,z1321,z5]),(0,[z0,z1,z2,z3,z1322,z5]),(0,[z0,z320,z31,z2,z82,z5]),(0,[z0,z30,z2,z3,z532,z5]),(0,[z0,z1,z2,z3,z1323,z5])],[(0,[z101,z1,z2,z3,z46,z114]),(0,[z70,z0,z19,z3,z4,z476]),(0,[z0,z1,z2,z3,z1324,z5]),(0,[z0,z1,z2,z1325,z3,z5])],[(0,[z149,z0,z1,z2,z3,z24]),(0,[z0,z39,z1,z2,z218,z5]),(0,[z0,z2,z3,z5,z394,z1213])]],
   [[(0,[z252,z0,z1,z41,z4,z5]),(0,[z0,z1,z2,z1320,z4,z5]),(0,[z0,z1,z2,z3,z1326,z5])],[(0,[z101,z1,z2,z3,z176,z114])],[(0,[z0,z1,z2,z3,z1004,z5]),(0,[z0,z28,z1,z2,z3,z5])],[(0,[z0,z1327,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1328,z5]),(0,[z0,z1329,z1,z2,z3,z5]),(0,[z0,z1,z2,z82,z142,z5]),(0,[z0,z1,z2,z3,z1330,z5]),(0,[z1331,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1332,z5]),(0,[z0,z9,z1244,z2,z3,z5]),(0,[z0,z1,z2,z24,z285,z5])],[(0,[z0,z1,z2,z3,z1333,z5]),(0,[z0,z1334,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z35,z425]),(0,[z0,z1,z2,z3,z1335,z5]),(0,[z0,z10,z3,z4,z5,z185]),(0,[z0,z1,z2,z3,z1336,z5]),(0,[z0,z1,z2,z3,z1337,z5]),(1,[z51,z0,z49,z3,z4]),(0,[z0,z1,z41,z2,z230,z5]),(0,[z0,z1,z2,z1338,z3,z5]),(0,[z0,z1,z2,z3,z1339,z5]),(0,[z199,z1,z2,z3,z254,z5])],[(0,[z29,z9,z191,z2,z3,z5]),(0,[z0,z1,z2,z3,z1340,z5]),(0,[z0,z30,z17,z2,z3,z5]),(0,[z0,z30,z338,z2,z3,z5]),(0,[z1341,z0,z1,z2,z3,z5]),(0,[z0,z90,z25,z2,z3,z5]),(0,[z0,z1,z40,z3,z345,z5]),(0,[z0,z1,z2,z3,z1342,z5]),(1,[z0,z1,z2,z744,z5])],[(0,[z0,z1,z2,z3,z1343,z5]),(0,[z0,z9,z1,z2,z295,z3]),(0,[z0,z1,z2,z3,z4,z768]),(0,[z0,z1,z2,z3,z1344,z476]),(0,[z0,z1,z2,z1345,z3,z4]),(0,[z0,z1,z2,z3,z1346,z5]),(0,[z1347,z1,z2,z3,z24,z5])],[(0,[z0,z1,z2,z3,z4,z425]),(0,[z0,z1,z208,z3,z4,z7]),(0,[z0,z1,z2,z3,z176,z5]),(0,[z0,z31,z307,z2,z3,z5]),(0,[z0,z1,z2,z3,z1348,z5])],[(0,[z0,z1,z2,z3,z1349,z5]),(0,[z0,z25,z1,z2,z295,z3]),(0,[z0,z1350,z2,z3,z4,z5]),(0,[z0,z25,z2,z3,z482,z5]),(0,[z0,z1,z1351,z2,z3,z5])],[(0,[z0,z1,z1352,z2,z3,z5]),(0,[z0,z1353,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z205,z348]),(0,[z0,z1,z2,z3,z1354,z5]),(0,[z1355,z0,z1,z2,z3,z4])],[(0,[z0,z9,z1,z144,z3,z5]),(0,[z0,z18,z1,z2,z3,z24]),(0,[z0,z1,z366,z2,z3,z5]),(0,[z51,z0,z3,z26,z4,z5])],[(0,[z0,z1,z1356,z2,z3,z5])],[(0,[z149,z0,z1,z2,z3,z4]),(0,[z0,z313,z2,z3,z4,z348]),(0,[z0,z25,z1,z144,z3,z5]),(0,[z0,z1,z2,z3,z5,z1357])],[(0,[z29,z191,z2,z3,z4,z6]),(0,[z478,z1,z33,z3,z4,z5]),(0,[z0,z245,z30,z1,z2,z3]),(0,[z0,z1,z2,z3,z1358,z5])],[(0,[z0,z1,z2,z3,z1359,z5]),(0,[z62,z0,z460,z2,z3,z4])]],
   [[(0,[z149,z0,z1,z261,z2,z3]),(0,[z0,z1,z2,z306,z3,z310]),(0,[z0,z30,z182,z10,z3,z5]),(0,[z0,z660,z1,z2,z24,z5]),(1,[z56,z0,z323,z3,z4])],[(0,[z0,z329,z40,z2,z3,z5]),(0,[z70,z0,z3,z4,z667,z5]),(0,[z0,z1,z2,z26,z133,z5]),(0,[z0,z1,z2,z3,z60,z160])],[(0,[z0,z1,z2,z3,z4,z1360]),(0,[z149,z0,z1,z2,z3,z35]),(0,[z0,z49,z2,z3,z198,z27])],[(0,[z0,z1361,z1,z2,z3,z4]),(0,[z0,z1,z40,z2,z3,z6]),(0,[z0,z1,z2,z3,z1362,z5]),(0,[z0,z1,z1363,z2,z3,z5]),(0,[z51,z62,z0,z1,z3,z4]),(0,[z1364,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1365,z5]),(0,[z0,z1,z2,z3,z1366,z5])],[(0,[z0,z1,z2,z117,z3,z46]),(0,[z0,z1,z2,z3,z1367,z5]),(0,[z1368,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1369,z5]),(0,[z0,z516,z1,z40,z3,z5])],[(0,[z0,z31,z2,z3,z4,z6]),(0,[z0,z1370,z1,z2,z3,z5]),(0,[z0,z1371,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1372,z5])],[(0,[z0,z1,z2,z3,z1373,z5]),(0,[z72,z1,z2,z3,z46,z5]),(0,[z70,z0,z197,z19,z3,z5]),(0,[z0,z1,z1374,z2,z3,z5]),(0,[z262,z0,z1,z2,z3,z160])],[(0,[z0,z1,z144,z3,z305,z5]),(0,[z0,z1,z2,z3,z1375,z5]),(0,[z0,z49,z9,z2,z3,z27]),(0,[z0,z1,z2,z3,z1376,z5])],[(0,[z0,z1,z2,z3,z1377,z5]),(0,[z1,z2,z3,z34,z254,z5]),(0,[z0,z1378,z1,z2,z3,z5]),(0,[z0,z1,z2,z630,z24,z5]),(0,[z0,z1,z2,z3,z1379,z5])],[(0,[z0,z1,z2,z3,z20,z5]),(0,[z1380,z0,z1,z2,z3,z5]),(0,[z0,z18,z1,z2,z3,z4]),(0,[z51,z0,z49,z2,z3,z4]),(1,[z0,z1,z3,z792,z5])],[(0,[z0,z1,z2,z44,z35,z45]),(0,[z0,z1,z2,z1381,z3,z5])],[(0,[z87,z1,z40,z2,z34,z5]),(0,[z0,z1,z2,z3,z1382,z5]),(0,[z0,z1,z96,z3,z93,z5]),(0,[z0,z1,z2,z4,z45,z802])],[(0,[z0,z1,z2,z3,z1383,z5]),(0,[z0,z98,z1,z2,z46,z54]),(0,[z101,z1,z2,z3,z4,z768]),(0,[z0,z1,z2,z3,z1384,z5])],[(0,[z0,z1,z1385,z2,z3,z5]),(0,[z0,z1386,z1,z2,z3,z5]),(0,[z0,z1,z40,z3,z93,z5]),(0,[z237,z0,z1,z2,z230,z5]),(0,[z0,z1,z2,z3,z1387,z5]),(0,[z0,z1,z2,z44,z4,z45])],[(0,[z0,z1,z1388,z2,z3,z5]),(0,[z0,z1389,z1,z2,z3,z5]),(0,[z0,z1,z2,z66,z142,z5]),(0,[z0,z1,z1390,z2,z3,z5]),(0,[z0,z1,z2,z3,z1391,z5]),(0,[z0,z1,z2,z24,z578,z5]),(0,[z0,z1,z2,z3,z1392,z5]),(0,[z1393,z0,z1,z2,z3,z5]),(0,[z0,z1394,z1,z2,z3,z5])],[(0,[z1,z73,z304,z2,z3,z5]),(0,[z0,z1272,z1,z2,z3,z5]),(0,[z0,z49,z2,z3,z35,z27]),(0,[z0,z1,z2,z1395,z4,z5]),(0,[z77,z0,z1,z85,z507,z5]),(0,[z1,z2,z3,z4,z5,z1396]),(0,[z56,z0,z1,z3,z183,z109])]],
   [[(0,[z210,z0,z342,z2,z3,z5]),(0,[z0,z1,z2,z3,z1397,z5]),(0,[z0,z1,z2,z3,z1398,z5]),(0,[z0,z1,z2,z3,z4,z1399]),(0,[z0,z1,z1400,z2,z3,z5]),(0,[z0,z1,z2,z3,z1401,z5]),(0,[z0,z1,z3,z593,z5,z118])],[(0,[z0,z1,z2,z3,z1402,z5]),(1,[z1,z2,z3,z1004,z5]),(0,[z70,z0,z19,z3,z24,z5]),(0,[z0,z1,z2,z3,z1403,z5]),(0,[z0,z1404,z1,z2,z3,z5])],[(0,[z1405,z0,z2,z3,z4,z5]),(0,[z0,z2,z1406,z3,z4,z5]),(0,[z0,z49,z2,z3,z4,z27])],[(0,[z61,z1,z33,z3,z35,z5]),(0,[z0,z1,z2,z3,z1407,z5]),(0,[z1,z2,z3,z34,z587,z5]),(0,[z0,z1,z2,z3,z4,z1306])],[(0,[z0,z329,z2,z3,z46,z5]),(0,[z0,z9,z182,z10,z3,z5]),(0,[z0,z1,z2,z485,z24,z5]),(0,[z0,z79,z1,z2,z3,z152]),(0,[z56,z0,z323,z3,z4,z5])],[(0,[z97,z1,z2,z355,z4,z5]),(0,[z0,z1,z2,z3,z4,z1408])],[(0,[z61,z1,z33,z3,z4,z5]),(0,[z0,z1,z2,z3,z1409,z5]),(1,[z1,z2,z3,z4,z768]),(0,[z0,z2,z3,z4,z71,z357]),(0,[z0,z1,z2,z3,z5,z1410]),(0,[z0,z98,z1,z40,z2,z54])],[(0,[z0,z1,z1411,z2,z3,z5]),(0,[z0,z1,z1412,z2,z3,z5]),(0,[z0,z1,z208,z3,z35,z5]),(0,[z0,z730,z19,z3,z4,z5]),(0,[z0,z30,z1,z2,z44,z45]),(0,[z0,z1,z3,z5,z118,z1413])],[(0,[z0,z68,z1,z2,z3,z5]),(0,[z0,z1414,z1,z2,z3,z5]),(0,[z0,z1,z1415,z2,z3,z5]),(0,[z0,z1,z2,z3,z957,z20])],[(0,[z0,z1,z2,z269,z4,z45]),(0,[z0,z1,z40,z2,z3,z212]),(0,[z51,z0,z1,z40,z3,z5]),(0,[z0,z1,z2,z3,z1416,z5]),(0,[z0,z2,z3,z906,z20,z5]),(0,[z0,z1417,z460,z2,z3,z5])],[(0,[z0,z1,z208,z3,z4,z5]),(0,[z0,z329,z144,z3,z4,z5]),(0,[z87,z0,z1,z2,z218,z5]),(1,[z70,z0,z18,z3,z4]),(0,[z0,z1,z1418,z2,z3,z5]),(0,[z0,z30,z1,z2,z3,z1191])],[(0,[z0,z1,z1084,z3,z4,z5]),(0,[z70,z0,z19,z3,z46,z5]),(0,[z0,z1,z2,z3,z100,z14]),(0,[z76,z0,z1,z2,z3,z476]),(0,[z0,z18,z1,z197,z2,z3])],[(0,[z0,z1,z144,z3,z4,z7]),(0,[z0,z1,z242,z3,z122,z5]),(0,[z0,z1419,z1,z2,z3,z5]),(0,[z0,z1,z1420,z2,z3,z5]),(0,[z0,z50,z2,z3,z263,z71])],[(0,[z0,z1,z2,z1421,z4,z5]),(0,[z29,z191,z2,z3,z35,z5]),(0,[z179,z72,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1422]),(0,[z0,z1,z1423,z2,z3,z5])],[(0,[z1,z2,z3,z46,z254,z5]),(0,[z0,z1424,z1,z2,z3,z5]),(0,[z0,z1,z1425,z2,z3,z5]),(0,[z101,z1,z40,z2,z3,z114]),(0,[z0,z1,z2,z3,z4,z1426]),(0,[z0,z182,z10,z3,z24,z5]),(0,[z0,z382,z25,z2,z3,z5]),(0,[z0,z1,z2,z148,z20,z5]),(0,[z0,z1,z2,z3,z792,z5]),(0,[z0,z1,z2,z3,z13,z14])],[(0,[z0,z2,z3,z1427,z4,z5]),(0,[z0,z1428,z1,z2,z3,z5]),(0,[z0,z391,z1,z3,z281,z5]),(0,[z0,z1,z235,z2,z133,z5])]],
   [[(0,[z29,z191,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1429,z5]),(0,[z0,z1,z2,z1430,z4,z5]),(0,[z0,z1,z2,z3,z1431,z5]),(0,[z0,z1,z2,z3,z1432,z5]),(0,[z0,z1,z2,z218,z5,z54]),(0,[z0,z323,z2,z3,z159,z5]),(0,[z0,z98,z1,z2,z20,z54])],[(0,[z0,z1,z2,z3,z916,z5]),(0,[z0,z1433,z1,z2,z3,z5]),(0,[z0,z31,z2,z401,z4,z5]),(0,[z0,z1,z2,z3,z1434,z5]),(0,[z0,z1,z2,z3,z1435,z5]),(0,[z598,z72,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1436,z5]),(0,[z0,z1,z2,z3,z218,z5]),(0,[z0,z1437,z1,z2,z3,z5]),(0,[z0,z1,z2,z398,z24,z5]),(0,[z0,z1,z1438,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1439,z5]),(0,[z0,z1,z2,z3,z1440,z5]),(0,[z0,z1,z2,z3,z5,z221]),(0,[z0,z1,z2,z3,z1441,z5]),(0,[z0,z50,z2,z641,z3,z4]),(0,[z0,z1,z2,z3,z1442,z5]),(0,[z0,z1,z96,z2,z3,z5]),(0,[z0,z1,z2,z3,z67,z53])],[(0,[z0,z1075,z1,z2,z3,z5]),(0,[z87,z1,z2,z34,z23,z5]),(0,[z0,z39,z2,z26,z46,z5]),(0,[z0,z1443,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z24,z215])],[(0,[z0,z1,z40,z2,z3,z5]),(0,[z0,z1,z40,z2,z184,z5]),(0,[z0,z1,z242,z115,z3,z5]),(0,[z0,z175,z10,z2,z3,z5]),(0,[z0,z1,z40,z150,z3,z5]),(0,[z0,z1,z2,z3,z5,z1444]),(0,[z0,z1,z2,z3,z1445,z5])],[(0,[z282,z850,z2,z3,z4,z5]),(0,[z0,z1,z1446,z2,z3,z5]),(0,[z0,z1447,z2,z3,z4,z5]),(0,[z0,z1,z208,z3,z305,z5]),(0,[z227,z1,z2,z3,z1004,z5]),(0,[z0,z1,z2,z3,z35,z1060]),(0,[z0,z1448,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1449,z5]),(0,[z0,z2,z3,z207,z283,z5])],[(0,[z29,z293,z191,z2,z3,z5]),(0,[z0,z1,z2,z3,z1450,z5]),(0,[z0,z1,z2,z3,z1451,z5])],[(0,[z0,z1,z2,z3,z103,z5]),(0,[z210,z0,z25,z2,z3,z5]),(0,[z0,z329,z2,z3,z20,z5]),(0,[z0,z1452,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1453,z5]),(0,[z0,z1,z2,z3,z1454,z4]),(0,[z0,z460,z2,z3,z24,z5])],[(0,[z0,z1,z2,z3,z233,z5]),(0,[z0,z1,z2,z3,z1455,z5]),(0,[z0,z1,z1456,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1060]),(0,[z97,z1,z2,z66,z360,z5]),(0,[z97,z0,z1,z2,z218,z5]),(0,[z227,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z253,z133,z5]),(0,[z0,z1,z2,z3,z1457,z5])],[(0,[z0,z1,z2,z3,z20,z6]),(0,[z0,z1,z2,z3,z1458,z5]),(0,[z0,z1,z2,z3,z1459,z5]),(0,[z0,z1,z2,z3,z1460,z5]),(0,[z0,z30,z460,z2,z3,z5]),(0,[z0,z1,z40,z138,z3,z5])],[(0,[z0,z1,z780,z3,z4,z5]),(0,[z0,z1,z41,z115,z46,z5]),(0,[z0,z1,z2,z3,z1461,z5]),(0,[z0,z182,z40,z10,z3,z5]),(0,[z0,z9,z1,z2,z44,z45])],[(0,[z0,z1,z2,z3,z1462,z5]),(0,[z0,z30,z2,z236,z3,z5]),(0,[z0,z25,z1,z208,z3,z5]),(0,[z0,z30,z1,z2,z3,z7]),(0,[z0,z1,z2,z3,z46,z212]),(0,[z0,z1,z2,z3,z1463,z5]),(0,[z0,z1,z2,z1464,z3,z5]),(0,[z0,z964,z2,z3,z4,z5])],[(0,[z0,z25,z1,z2,z44,z45]),(0,[z0,z1465,z1,z2,z3,z5])],[(0,[z0,z180,z293,z2,z3,z5]),(0,[z0,z1466,z1,z2,z3,z5]),(0,[z0,z1,z242,z2,z3,z5]),(0,[z0,z1,z242,z132,z3,z5]),(0,[z0,z1,z2,z3,z1467,z5]),(0,[z1,z2,z3,z23,z587,z5]),(0,[z0,z1,z2,z3,z46,z215]),(0,[z0,z1,z2,z3,z1468,z5]),(0,[z0,z40,z2,z3,z207,z5]),(0,[z0,z2,z3,z1469,z4,z5])],[(0,[z0,z1,z2,z3,z1470,z5]),(0,[z70,z0,z480,z2,z3,z5]),(0,[z70,z0,z19,z3,z20,z5]),(0,[z56,z0,z323,z1,z3,z4])]],
   [[(0,[z0,z1,z1471,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1472]),(0,[z0,z313,z2,z3,z205,z5]),(0,[z0,z1,z2,z3,z104,z171]),(0,[z0,z1,z2,z3,z1473,z5]),(0,[z0,z1474,z1,z2,z3,z5]),(0,[z70,z0,z175,z2,z3,z5]),(0,[z0,z1,z2,z3,z1475,z5]),(0,[z0,z1,z2,z3,z1476,z5]),(0,[z0,z1,z2,z3,z1477,z5]),(0,[z0,z1478,z1,z2,z3,z5]),(0,[z0,z2,z1026,z3,z5,z394])],[(0,[z0,z279,z1,z2,z814,z5]),(0,[z0,z1479,z1,z2,z3,z5]),(0,[z77,z0,z1,z40,z85,z5]),(0,[z708,z1,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z1480,z5])],[(0,[z0,z1,z2,z3,z130,z5]),(0,[z0,z1,z2,z356,z20,z5]),(0,[z0,z1,z2,z3,z1481,z5])],[(0,[z0,z1,z2,z3,z1482,z5]),(0,[z87,z1,z2,z34,z24,z5]),(0,[z0,z1483,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1484,z5]),(0,[z0,z39,z2,z919,z4,z5]),(0,[z0,z1,z1485,z2,z3,z5]),(0,[z0,z1486,z2,z3,z4,z5]),(0,[z0,z1,z2,z604,z20,z5]),(0,[z0,z1487,z1,z2,z3,z5])],[(0,[z0,z1488,z1,z2,z3,z5]),(0,[z0,z1489,z1,z2,z3,z5]),(0,[z0,z1,z1490,z2,z3,z5]),(0,[z77,z0,z1,z2,z230,z5]),(0,[z0,z1,z2,z3,z1491,z5])],[(0,[z0,z1,z2,z3,z4,z1492]),(0,[z97,z1,z2,z66,z35,z5]),(0,[z0,z180,z2,z3,z5,z27])],[(0,[z0,z1493,z1,z2,z3,z5]),(0,[z0,z30,z329,z2,z3,z5]),(1,[z0,z1,z1084,z3,z5]),(0,[z101,z1,z2,z625,z3,z4]),(0,[z0,z1,z2,z3,z1494,z5]),(0,[z0,z591,z1,z2,z4,z54]),(0,[z0,z1,z2,z3,z152,z14])],[(0,[z0,z1,z3,z35,z5,z118]),(0,[z0,z1,z1495,z2,z3,z5]),(0,[z0,z1,z138,z3,z37,z5]),(0,[z0,z91,z1,z2,z148,z5])],[(0,[z97,z1,z2,z66,z4,z5]),(0,[z0,z49,z690,z2,z3,z4]),(0,[z0,z39,z2,z26,z20,z5]),(0,[z0,z30,z52,z2,z3,z5]),(0,[z0,z1496,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1497,z5]),(0,[z0,z1,z1498,z3,z4,z5]),(0,[z0,z329,z208,z3,z4,z5]),(0,[z0,z245,z1,z2,z3,z23]),(0,[z0,z1,z2,z3,z1499,z5]),(0,[z62,z1,z2,z3,z4,z552]),(0,[z0,z1,z138,z2,z3,z5]),(0,[z0,z30,z1,z3,z5,z118]),(0,[z0,z1,z115,z719,z4,z5])],[(0,[z1015,z210,z0,z2,z3,z5]),(0,[z0,z1,z3,z959,z310,z5]),(0,[z0,z1500,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z1501,z5])],[(0,[z29,z25,z191,z2,z3,z5]),(0,[z0,z1,z144,z3,z35,z5]),(0,[z0,z1,z2,z416,z24,z5]),(0,[z0,z1,z2,z3,z1502,z5])],[(0,[z0,z1,z2,z640,z20,z5]),(0,[z0,z1,z1503,z2,z3,z5]),(0,[z454,z1,z2,z3,z46,z5]),(0,[z0,z1504,z1,z2,z3,z5]),(0,[z0,z1034,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1505,z5]),(0,[z112,z1,z295,z132,z3,z4]),(0,[z87,z1,z2,z34,z46,z5]),(0,[z0,z1,z2,z3,z142,z5]),(0,[z0,z1506,z1,z2,z3,z4]),(0,[z0,z9,z1,z40,z3,z5])],[(0,[z378,z191,z1,z2,z3,z5]),(0,[z0,z1,z144,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1507]),(0,[z0,z9,z460,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1508,z5]),(0,[z0,z1,z2,z3,z5,z1509]),(0,[z0,z1,z41,z115,z20,z5])]],
   [[(0,[z149,z0,z1,z2,z184,z4]),(0,[z0,z1,z2,z3,z1510,z5]),(0,[z0,z9,z1,z2,z3,z7]),(0,[z0,z1,z2,z44,z403,z4]),(0,[z0,z1,z2,z3,z20,z212]),(0,[z0,z30,z1,z41,z115,z5]),(0,[z0,z9,z1,z557,z3,z5])],[(0,[z282,z373,z1,z2,z3,z5]),(0,[z0,z10,z204,z3,z4,z5]),(0,[z0,z9,z1,z309,z3,z5]),(0,[z0,z1511,z1,z2,z3,z5]),(0,[z0,z1,z40,z2,z1001,z5]),(0,[z0,z98,z460,z2,z4,z54])],[(0,[z277,z1,z132,z3,z4,z5]),(0,[z0,z1,z2,z3,z1512,z5]),(0,[z76,z0,z186,z2,z3,z5]),(0,[z1,z2,z3,z1513,z4,z5]),(0,[z0,z1,z2,z3,z20,z215]),(0,[z0,z30,z464,z2,z3,z5]),(0,[z0,z1,z2,z3,z193,z14]),(0,[z0,z1,z2,z4,z802,z54])],[(0,[z0,z1,z1514,z3,z4,z5]),(0,[z0,z1,z2,z3,z1515,z5]),(0,[z0,z38,z1,z2,z272,z5])],[(0,[z0,z1,z742,z144,z3,z5]),(0,[z0,z10,z730,z3,z4,z5]),(0,[z0,z1516,z1,z2,z3,z5]),(0,[z0,z41,z115,z207,z4,z5]),(0,[z0,z1,z190,z2,z3,z119])],[(0,[z0,z1,z2,z3,z1517,z5]),(0,[z101,z1,z2,z3,z20,z114])],[(0,[z29,z850,z2,z3,z4,z5]),(0,[z0,z1,z2,z401,z20,z5]),(0,[z0,z31,z2,z82,z139,z5]),(0,[z0,z1,z2,z3,z1518,z5])],[(0,[z0,z1519,z1,z2,z4,z5]),(0,[z0,z1,z2,z306,z3,z1520]),(0,[z0,z1,z2,z1521,z3,z5]),(0,[z0,z2,z3,z26,z4,z215]),(0,[z0,z30,z679,z2,z3,z5]),(0,[z0,z25,z615,z2,z3,z5]),(0,[z0,z1,z2,z3,z283,z5])],[(0,[z282,z68,z73,z2,z3,z5]),(0,[z0,z1,z1522,z3,z4,z5]),(0,[z0,z245,z1,z2,z3,z46]),(0,[z0,z1,z2,z142,z45,z5]),(0,[z0,z1,z2,z3,z1523,z5]),(0,[z188,z0,z1,z2,z3,z1191]),(0,[z0,z1,z2,z3,z1524,z5])],[(0,[z1,z2,z3,z579,z35,z5]),(0,[z0,z1,z2,z3,z4,z1525]),(0,[z1526,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1527,z5])],[(0,[z0,z1528,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1529,z5]),(1,[z1,z780,z3,z4,z5]),(0,[z0,z9,z329,z2,z3,z5]),(0,[z0,z2,z919,z26,z4,z5]),(0,[z0,z1,z2,z3,z1530,z5]),(0,[z1531,z0,z323,z2,z3,z5])],[(0,[z0,z329,z2,z3,z4,z7]),(0,[z0,z1,z448,z2,z117,z3]),(0,[z0,z698,z1,z2,z218,z5]),(0,[z0,z1,z2,z3,z1532,z5]),(0,[z0,z301,z2,z3,z4,z71])],[(0,[z0,z1,z1533,z3,z4,z5]),(0,[z0,z1,z2,z3,z1534,z5]),(0,[z0,z1,z2,z3,z4,z1535]),(0,[z0,z25,z329,z2,z3,z5]),(1,[z0,z813,z2,z3,z5]),(0,[z0,z2,z797,z3,z207,z5]),(0,[z0,z9,z52,z2,z3,z5]),(0,[z0,z1,z2,z3,z1536,z5])],[(0,[z0,z9,z1,z3,z5,z118])],[(0,[z0,z2,z1537,z3,z4,z5]),(0,[z0,z1,z2,z3,z104,z60]),(0,[z0,z175,z1,z2,z3,z5]),(0,[z0,z1538,z1,z2,z3,z5]),(0,[z0,z1,z40,z697,z3,z5]),(0,[z0,z1,z2,z167,z4,z54]),(0,[z0,z1,z2,z3,z1539,z5])],[(0,[z62,z616,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z201,z365]),(0,[z0,z28,z91,z2,z3,z5]),(0,[z0,z1,z2,z3,z772,z20])]],
   [[(0,[z0,z1,z2,z184,z35,z5]),(0,[z0,z1,z1540,z2,z3,z5]),(0,[z0,z1,z2,z3,z1541,z5]),(0,[z0,z2,z3,z46,z906,z5]),(0,[z0,z1,z2,z3,z1542,z5]),(0,[z1,z2,z3,z4,z768,z5])],[(0,[z87,z1,z2,z34,z20,z5]),(0,[z70,z0,z117,z19,z3,z4]),(0,[z0,z1,z3,z4,z5,z118]),(0,[z0,z1,z2,z3,z1543,z5]),(0,[z0,z1544,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1545,z6]),(0,[z0,z1,z2,z3,z1546,z5]),(0,[z620,z293,z1,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z1547]),(0,[z0,z1548,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1549,z5]),(0,[z0,z1,z40,z3,z542,z5]),(0,[z0,z1,z2,z3,z194,z249]),(0,[z0,z642,z1,z2,z24,z5]),(0,[z0,z1,z2,z44,z411,z45])],[(0,[z0,z1,z2,z184,z4,z5]),(0,[z210,z0,z9,z2,z3,z5]),(0,[z0,z18,z1,z40,z2,z3]),(0,[z0,z18,z1,z448,z2,z3]),(0,[z0,z1,z2,z3,z1550,z5]),(0,[z0,z1,z2,z3,z298,z5]),(0,[z0,z1551,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1552])],[(0,[z0,z1,z2,z3,z1553,z5]),(0,[z77,z0,z1,z85,z24,z5]),(0,[z0,z9,z1,z41,z115,z5])],[(0,[z0,z1,z41,z208,z4,z5]),(0,[z0,z245,z25,z1,z2,z3]),(0,[z0,z1,z2,z692,z24,z5]),(0,[z0,z1,z1554,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1555,z5]),(0,[z0,z910,z1,z2,z3,z5])],[(0,[z0,z1556,z1,z2,z3,z5]),(0,[z0,z1557,z1,z2,z3,z5]),(0,[z0,z31,z1,z2,z218,z5]),(0,[z0,z1,z2,z3,z1558,z5]),(0,[z0,z1,z2,z3,z1559,z5])],[(0,[z0,z2,z3,z4,z1061,z5]),(0,[z0,z1,z2,z3,z1560,z5]),(0,[z0,z1,z2,z3,z1561,z5])],[(0,[z0,z1,z242,z3,z93,z5]),(0,[z0,z1,z2,z3,z1562,z5]),(0,[z0,z25,z182,z10,z3,z5]),(0,[z0,z1563,z1,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z1564]),(0,[z0,z9,z1,z3,z371,z5]),(0,[z0,z1565,z1,z2,z3,z5])],[(0,[z0,z30,z313,z2,z3,z5]),(0,[z0,z1,z2,z306,z3,z4]),(0,[z0,z1,z2,z3,z1566,z5]),(0,[z0,z2,z664,z26,z4,z5]),(0,[z0,z1,z2,z3,z1567,z5])],[(0,[z210,z0,z2,z3,z35,z5]),(0,[z0,z1,z2,z295,z3,z20])],[(0,[z0,z1568,z2,z3,z4,z5]),(0,[z0,z1569,z2,z3,z35,z5])],[(0,[z1570,z0,z1,z2,z3,z5]),(0,[z1,z2,z3,z46,z5,z341]),(0,[z0,z1,z2,z3,z4,z1191]),(0,[z0,z175,z2,z3,z260,z5]),(0,[z0,z1,z534,z2,z3,z53])],[(0,[z210,z0,z2,z3,z4,z5]),(0,[z77,z0,z1,z85,z46,z5]),(0,[z131,z1,z2,z3,z254,z5]),(0,[z0,z1571,z1,z2,z3,z5]),(0,[z0,z1,z40,z2,z3,z215]),(0,[z0,z2,z3,z24,z5,z394])],[(0,[z0,z1569,z2,z3,z4,z5]),(0,[z0,z1,z2,z306,z3,z35]),(0,[z0,z1572,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1573,z5]),(0,[z0,z9,z1,z379,z3,z5])]],
   [[(0,[z210,z0,z261,z2,z3,z5]),(0,[z0,z1,z2,z3,z1574,z5]),(0,[z0,z31,z2,z3,z4,z215]),(0,[z0,z25,z1,z2,z3,z1575])],[(0,[z0,z1576,z1,z2,z3,z5]),(0,[z1577,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1578,z5])],[(0,[z0,z1,z1579,z2,z3,z5]),(0,[z87,z1,z208,z34,z4,z5]),(0,[z0,z1,z2,z3,z1580,z5]),(1,[z0,z2,z3,z733,z5]),(0,[z0,z460,z40,z2,z3,z5]),(0,[z1581,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1582,z5])],[(0,[z0,z1,z2,z3,z1583,z5]),(0,[z0,z2,z3,z1584,z4,z5]),(0,[z0,z180,z2,z3,z461,z5]),(0,[z0,z1,z1585,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1586,z5]),(0,[z1,z2,z737,z34,z4,z5])],[(0,[z0,z1,z2,z3,z1587,z5]),(0,[z0,z9,z1,z3,z166,z5]),(0,[z56,z0,z1,z3,z35,z109]),(0,[z62,z1,z40,z2,z3,z63]),(0,[z0,z1,z1299,z2,z3,z5])],[(0,[z850,z73,z2,z3,z4,z5]),(0,[z0,z31,z2,z602,z4,z5])],[(0,[z0,z1,z2,z3,z1234,z4]),(0,[z0,z1,z1588,z2,z3,z5]),(0,[z0,z1,z1589,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1590,z5]),(0,[z56,z0,z1,z3,z4,z109]),(0,[z0,z1591,z2,z3,z4,z5]),(0,[z0,z460,z2,z3,z4,z54])],[(0,[z0,z1,z2,z3,z1592,z5]),(0,[z631,z1,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z5,z1593]),(0,[z0,z1594,z2,z3,z4,z5])],[(0,[z282,z73,z2,z3,z24,z5]),(0,[z0,z1,z1595,z2,z3,z5]),(0,[z0,z2,z295,z236,z3,z4]),(0,[z0,z182,z10,z3,z46,z5]),(0,[z0,z1,z2,z3,z4,z1596])],[(0,[z0,z1,z2,z3,z35,z6]),(0,[z0,z279,z480,z2,z3,z5]),(0,[z0,z1,z2,z3,z1597,z5]),(0,[z0,z1,z2,z3,z35,z7]),(0,[z0,z1,z1084,z3,z310,z5]),(0,[z0,z813,z2,z3,z46,z5]),(0,[z1,z2,z3,z587,z35,z5]),(0,[z0,z135,z1,z2,z230,z5]),(0,[z0,z1,z2,z3,z60,z879])],[(0,[z0,z1,z2,z3,z1598,z5]),(0,[z0,z1599,z1,z2,z3,z4]),(0,[z0,z2,z3,z207,z35,z5]),(0,[z0,z1,z2,z3,z5,z1600]),(0,[z0,z1,z2,z3,z1601,z5]),(0,[z0,z1602,z52,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1603]),(0,[z0,z1,z2,z3,z5,z1604]),(0,[z252,z210,z0,z2,z4,z5]),(0,[z0,z9,z313,z2,z3,z5]),(0,[z0,z1605,z1,z2,z3,z5]),(0,[z0,z39,z2,z124,z26,z5]),(0,[z0,z1,z2,z3,z733,z5]),(0,[z0,z28,z2,z3,z145,z5])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z30,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z7]),(0,[z62,z1,z2,z3,z24,z63]),(0,[z101,z1,z2,z3,z343,z114]),(0,[z0,z2,z3,z4,z71,z476]),(0,[z0,z38,z1,z2,z744,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1606]),(0,[z0,z25,z313,z2,z3,z5]),(0,[z359,z0,z1,z40,z3,z5]),(0,[z0,z2,z3,z207,z4,z5]),(0,[z56,z0,z1,z47,z3,z4]),(0,[z0,z1,z2,z3,z1607,z5]),(0,[z0,z1,z2,z3,z1608,z5]),(0,[z0,z1,z2,z3,z1609,z5])],[(0,[z0,z293,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1610,z5]),(0,[z0,z165,z1,z2,z356,z5]),(0,[z0,z1,z2,z3,z1611,z5]),(0,[z0,z1,z1612,z2,z3,z5]),(0,[z0,z1,z40,z2,z886,z5]),(0,[z0,z1613,z1,z2,z3,z5])],[(0,[z77,z0,z1,z85,z20,z5]),(0,[z0,z2,z3,z207,z399,z5]),(0,[z0,z1614,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1615,z5])],[(0,[z112,z1,z184,z132,z4,z5]),(0,[z0,z1616,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1617,z5]),(0,[z529,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z5,z1618]),(0,[z0,z1,z2,z694,z20,z5])],[(0,[z0,z1,z2,z3,z1545,z5]),(0,[z0,z1619,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1620,z5]),(0,[z0,z1621,z1,z2,z3,z5])],[(0,[z282,z73,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z1622,z5]),(0,[z0,z460,z2,z3,z46,z5]),(1,[z910,z1,z2,z3,z5]),(0,[z238,z279,z1,z2,z3,z5]),(0,[z0,z1,z3,z1623,z4,z5]),(0,[z0,z1,z2,z3,z1624,z5]),(0,[z0,z1,z2,z3,z5,z1625])],[(0,[z0,z1,z1626,z2,z3,z5]),(0,[z0,z1,z2,z3,z1627,z5]),(0,[z0,z1,z2,z3,z343,z5]),(0,[z0,z1628,z1,z2,z3,z5]),(0,[z0,z323,z2,z3,z4,z476]),(0,[z0,z10,z3,z291,z4,z5]),(0,[z1,z2,z3,z4,z5,z1629]),(0,[z0,z1630,z1,z2,z3,z5])],[(0,[z87,z30,z1,z2,z34,z5]),(0,[z1,z2,z3,z4,z114,z768]),(0,[z70,z0,z47,z3,z4,z5]),(0,[z0,z1,z2,z1631,z3,z5]),(0,[z0,z1,z2,z3,z1632,z5])],[(0,[z252,z0,z1,z261,z2,z5]),(0,[z0,z342,z1,z2,z295,z3]),(0,[z1,z2,z3,z46,z289,z5]),(0,[z0,z1,z2,z3,z1633,z5]),(0,[z0,z1,z2,z3,z1634,z5])],[(0,[z0,z329,z2,z3,z305,z5]),(0,[z62,z1,z2,z3,z46,z63]),(1,[z0,z730,z3,z4,z5]),(0,[z0,z1,z2,z3,z879,z14])],[(0,[z477,z0,z1,z2,z272,z5]),(0,[z0,z1,z2,z3,z183,z5]),(0,[z0,z1,z1635,z2,z3,z5])],[(0,[z0,z180,z73,z2,z3,z5]),(0,[z0,z1,z2,z3,z305,z7]),(0,[z0,z1,z2,z845,z46,z5]),(0,[z0,z18,z1,z2,z3,z20])],[(0,[z61,z1,z33,z3,z69,z5]),(0,[z0,z180,z10,z2,z3,z5]),(0,[z0,z1,z41,z2,z142,z5]),(0,[z0,z1636,z1,z2,z3,z5]),(0,[z188,z0,z1,z2,z3,z5]),(0,[z70,z0,z18,z19,z3,z4]),(0,[z0,z1,z1637,z2,z3,z5]),(0,[z188,z0,z1,z150,z3,z5]),(0,[z0,z2,z3,z473,z4,z27])],[(0,[z61,z1,z286,z33,z3,z5]),(0,[z0,z1638,z1,z2,z3,z5]),(0,[z0,z1,z2,z1043,z4,z5]),(0,[z0,z1639,z1,z2,z3,z5]),(0,[z0,z1,z41,z115,z283,z5])],[(0,[z0,z279,z1,z2,z3,z1140]),(0,[z0,z1,z1640,z2,z3,z5]),(0,[z0,z1,z2,z3,z32,z60])],[(0,[z0,z1,z2,z3,z4,z1641]),(0,[z0,z2,z236,z3,z1031,z5]),(0,[z0,z1,z2,z3,z1642,z5]),(0,[z0,z182,z10,z3,z20,z5]),(0,[z0,z1,z96,z41,z3,z5]),(0,[z0,z1,z2,z580,z20,z5]),(0,[z0,z1,z1643,z2,z3,z5])]],
   [[(0,[z0,z1644,z1,z2,z3,z5]),(0,[z0,z245,z9,z1,z2,z3]),(0,[z635,z1,z2,z3,z46,z5]),(0,[z76,z0,z1,z309,z3,z5]),(0,[z0,z2,z3,z1645,z4,z5]),(0,[z0,z813,z2,z3,z20,z5]),(0,[z0,z1417,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1646,z4,z5]),(0,[z0,z1,z2,z3,z356,z5]),(0,[z536,z1,z2,z3,z46,z5]),(0,[z0,z30,z1,z2,z1185,z5]),(0,[z0,z1,z2,z3,z198,z5]),(0,[z0,z1,z2,z3,z1647,z5])],[(0,[z0,z1,z2,z3,z1520,z5]),(0,[z1,z2,z3,z46,z300,z5]),(0,[z56,z0,z1,z267,z3,z4]),(0,[z0,z1,z172,z3,z4,z288])],[(0,[z0,z9,z1,z2,z3,z6]),(0,[z0,z1648,z1,z2,z3,z5]),(0,[z0,z9,z2,z236,z3,z5]),(0,[z87,z1,z2,z306,z34,z4]),(0,[z0,z547,z2,z3,z4,z71]),(0,[z0,z1,z2,z3,z1649,z5]),(0,[z0,z25,z460,z2,z3,z5])],[(0,[z0,z279,z1,z2,z1025,z5]),(0,[z0,z261,z2,z236,z3,z5]),(0,[z252,z0,z1,z2,z1228,z5]),(0,[z61,z1,z780,z3,z4,z5]),(0,[z0,z1,z2,z3,z956,z5]),(0,[z1650,z0,z1,z2,z3,z5])],[(0,[z0,z25,z1,z2,z3,z6]),(0,[z0,z25,z2,z236,z3,z5]),(0,[z0,z391,z1,z33,z3,z5]),(0,[z0,z25,z1,z2,z3,z7]),(0,[z0,z1651,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z35,z1652]),(0,[z0,z30,z1,z2,z3,z212]),(0,[z0,z1,z730,z3,z4,z5]),(0,[z0,z1,z1653,z2,z3,z5]),(0,[z0,z1,z2,z3,z1654,z5])],[(0,[z0,z1,z2,z3,z425,z1655]),(0,[z87,z1,z144,z34,z4,z5]),(0,[z0,z1,z2,z3,z24,z348]),(0,[z0,z1,z2,z3,z1656,z5]),(0,[z0,z1657,z1,z2,z3,z5])],[(0,[z0,z1,z1658,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1659]),(0,[z0,z39,z180,z2,z3,z5]),(0,[z0,z1,z2,z3,z1036,z46]),(0,[z0,z1,z2,z3,z437,z471]),(0,[z0,z1,z2,z3,z1660,z5]),(0,[z0,z423,z2,z3,z627,z5])],[(0,[z0,z1319,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1652]),(0,[z62,z1,z2,z3,z587,z5]),(0,[z0,z1,z2,z3,z1661,z5]),(0,[z0,z1,z2,z3,z4,z1564]),(0,[z0,z1,z2,z3,z1662,z5]),(0,[z0,z1,z2,z3,z4,z879])],[(0,[z0,z1,z2,z3,z1663,z5]),(0,[z1664,z0,z1,z2,z3,z5]),(0,[z0,z1,z309,z3,z93,z5]),(0,[z0,z460,z2,z3,z20,z5])],[(0,[z0,z1,z2,z3,z1665,z5]),(0,[z0,z1,z2,z3,z1189,z5]),(0,[z149,z0,z1,z40,z2,z3]),(0,[z61,z0,z1,z96,z3,z5]),(0,[z0,z1,z1666,z2,z3,z5]),(0,[z0,z1,z2,z311,z310,z5]),(0,[z0,z1,z1667,z2,z3,z5]),(0,[z101,z30,z1,z2,z3,z114])],[(0,[z87,z9,z1,z2,z34,z5]),(0,[z0,z1,z2,z3,z1668,z5]),(0,[z0,z1669,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1655]),(0,[z0,z1,z2,z3,z1670,z5]),(0,[z0,z1,z2,z3,z1671,z5]),(0,[z0,z1,z2,z3,z1672,z5]),(0,[z0,z1,z2,z3,z1673,z5]),(0,[z0,z1,z2,z253,z744,z5])],[(0,[z0,z1,z2,z1674,z3,z5]),(0,[z62,z1,z2,z3,z20,z63]),(0,[z0,z1,z2,z3,z4,z1575])],[(0,[z0,z1,z2,z3,z35,z5]),(0,[z545,z191,z2,z3,z4,z5]),(0,[z0,z1,z1675,z2,z3,z5]),(0,[z0,z1,z1676,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1677,z5]),(0,[z0,z1678,z1,z2,z3,z5]),(0,[z0,z1,z2,z306,z3,z24]),(0,[z0,z1,z2,z3,z1679,z5]),(0,[z0,z1,z2,z3,z1680,z5]),(0,[z1,z2,z645,z3,z35,z5]),(0,[z0,z1,z1681,z2,z3,z5]),(0,[z0,z1,z2,z3,z1682,z5]),(0,[z1683,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z1684]),(0,[z0,z1,z2,z3,z46,z348]),(0,[z0,z2,z3,z4,z5,z394]),(0,[z0,z1,z3,z792,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z30,z1,z2,z3,z5]),(0,[z0,z30,z1,z2,z184,z5]),(0,[z0,z1685,z1,z2,z3,z5]),(0,[z0,z1,z1686,z2,z3,z5]),(0,[z0,z1687,z1,z2,z3,z5]),(0,[z0,z25,z52,z2,z3,z5])],[(0,[z57,z1,z2,z3,z46,z5]),(0,[z0,z350,z2,z3,z4,z27]),(0,[z0,z25,z1,z3,z5,z118])],[(0,[z0,z293,z1,z2,z3,z5]),(0,[z0,z1,z261,z2,z3,z5]),(0,[z0,z1688,z1,z2,z3,z5])],[(0,[z77,z0,z1,z208,z4,z5]),(0,[z0,z1689,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1690,z5]),(0,[z0,z1,z2,z66,z356,z5]),(0,[z0,z1,z2,z3,z1691,z5])],[],[(0,[z0,z1,z2,z3,z299,z5])],[(0,[z0,z480,z191,z2,z3,z5]),(0,[z0,z1,z2,z3,z1692,z5]),(0,[z70,z0,z186,z2,z3,z5]),(0,[z0,z1,z2,z3,z1693,z5])],[(0,[z1694,z0,z1,z2,z3,z4]),(0,[z0,z1695,z1,z2,z3,z5]),(0,[z0,z9,z1,z2,z3,z212]),(0,[z0,z25,z1,z41,z115,z5]),(0,[z0,z323,z2,z3,z24,z5])],[(0,[z0,z1,z3,z1696,z4,z5]),(0,[z0,z1,z1697,z2,z3,z5]),(0,[z0,z1,z2,z3,z67,z119])],[(0,[z0,z279,z1,z2,z3,z425]),(0,[z0,z25,z1,z2,z3,z212]),(0,[z0,z31,z2,z919,z4,z5]),(0,[z86,z0,z1,z2,z3,z498]),(0,[z0,z1698,z1,z2,z3,z5])],[(0,[z0,z695,z2,z26,z4,z5]),(0,[z0,z1,z304,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z1699]),(0,[z0,z1,z2,z3,z1700,z5]),(0,[z0,z1,z2,z3,z5,z1701])],[(0,[z0,z2,z3,z1702,z4,z5]),(0,[z0,z1,z2,z3,z305,z5]),(0,[z708,z30,z1,z2,z3,z5]),(0,[z1347,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1703,z5]),(0,[z101,z9,z1,z2,z3,z114]),(0,[z0,z25,z1,z2,z3,z1564])],[(0,[z0,z1,z2,z3,z1704,z5]),(0,[z0,z1705,z1,z2,z3,z5]),(0,[z0,z98,z30,z1,z2,z54]),(0,[z0,z1,z3,z198,z5,z118])]],
   [[(0,[z101,z25,z1,z2,z3,z114]),(0,[z0,z1,z2,z3,z1706,z5])],[(0,[z0,z1,z2,z1707,z4,z5]),(0,[z0,z1,z309,z2,z3,z5]),(0,[z70,z0,z137,z3,z4,z5]),(0,[z0,z9,z1,z128,z3,z5]),(0,[z0,z1,z1708,z2,z3,z5]),(0,[z0,z1,z2,z3,z1709,z5]),(0,[z0,z49,z2,z3,z4,z795]),(0,[z0,z186,z2,z3,z5,z27])],[(0,[z0,z1710,z2,z3,z4,z5]),(0,[z0,z2,z3,z46,z1104,z5]),(0,[z51,z0,z50,z1,z3,z4])],[(0,[z0,z323,z2,z3,z46,z5]),(0,[z0,z1,z2,z3,z1711,z5]),(0,[z0,z334,z1,z2,z24,z5]),(0,[z0,z9,z1,z3,z37,z5]),(0,[z1,z951,z2,z3,z24,z5])],[(0,[z0,z1,z1712,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1713])],[(0,[z0,z9,z1,z2,z3,z5]),(0,[z0,z180,z1,z2,z3,z5]),(0,[z282,z73,z40,z2,z3,z5]),(0,[z0,z9,z1,z2,z184,z5]),(0,[z0,z98,z1,z2,z35,z54]),(0,[z0,z30,z2,z3,z169,z5]),(0,[z0,z1,z2,z107,z20,z5]),(0,[z0,z186,z10,z2,z3,z5]),(0,[z0,z1,z1714,z2,z3,z5])],[(0,[z0,z1,z2,z113,z20,z5]),(0,[z0,z1,z2,z3,z1715,z5]),(0,[z523,z0,z1,z2,z3,z328]),(0,[z0,z1716,z1,z2,z3,z5])],[(0,[z0,z25,z1,z2,z3,z5]),(0,[z0,z1717,z1,z2,z3,z5]),(0,[z51,z0,z1,z3,z4,z45])],[(0,[z0,z98,z1,z2,z4,z54])],[(0,[z0,z1,z2,z3,z1718,z5]),(0,[z0,z1719,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1720]),(0,[z0,z1,z2,z3,z420,z5]),(0,[z0,z30,z511,z2,z3,z5]),(0,[z0,z1,z2,z3,z1721,z5])],[(0,[z0,z1,z2,z3,z1035,z5]),(0,[z0,z1,z2,z3,z35,z1722]),(0,[z0,z1,z2,z3,z1723,z4]),(0,[z0,z1,z3,z1468,z5,z118]),(0,[z0,z1,z2,z3,z1724,z5])],[(0,[z0,z1,z1725,z2,z3,z5]),(0,[z252,z0,z1,z2,z24,z5]),(0,[z101,z1,z2,z3,z4,z125]),(0,[z0,z1,z2,z3,z1726,z5])],[(0,[z0,z1,z1727,z2,z3,z5]),(0,[z0,z363,z1,z40,z3,z5]),(0,[z0,z1,z2,z3,z5,z1728])],[(0,[z0,z1,z2,z3,z1729,z5]),(0,[z0,z1,z2,z3,z4,z1722]),(0,[z1,z304,z33,z2,z3,z5]),(0,[z0,z329,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z1730,z5]),(0,[z0,z30,z1,z2,z1001,z5])],[(0,[z0,z1731,z1,z2,z3,z5]),(0,[z0,z1,z1732,z2,z3,z5]),(0,[z0,z1,z2,z3,z46,z952])],[(0,[z0,z1733,z1,z2,z3,z5]),(0,[z0,z391,z1,z286,z3,z5]),(0,[z0,z2,z3,z906,z310,z5]),(0,[z0,z1,z2,z744,z20,z5])]],
   [[(0,[z0,z329,z2,z3,z4,z5]),(0,[z1,z2,z3,z46,z370,z5]),(0,[z0,z1,z2,z3,z1734,z5]),(0,[z0,z320,z307,z2,z3,z5]),(0,[z0,z1735,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1736]),(0,[z0,z1,z2,z3,z1737,z5])],[(0,[z0,z1,z2,z3,z430,z5]),(0,[z149,z0,z1,z2,z3,z20]),(0,[z0,z1,z2,z3,z5,z1738]),(1,[z0,z2,z3,z4,z795]),(0,[z383,z0,z1,z2,z133,z5]),(0,[z0,z1739,z1,z2,z3,z5])],[(0,[z0,z2,z3,z1740,z35,z5]),(0,[z188,z0,z1,z2,z3,z212]),(0,[z0,z1,z2,z3,z1741,z5]),(0,[z0,z651,z1,z2,z3,z381]),(0,[z0,z98,z25,z1,z2,z54]),(0,[z0,z1,z2,z3,z1742,z5]),(0,[z56,z0,z1,z40,z3,z109]),(0,[z0,z1743,z1,z2,z3,z5])],[(0,[z70,z0,z19,z3,z35,z5]),(0,[z0,z1,z2,z3,z1744,z5])],[(0,[z0,z1,z2,z1745,z3,z5]),(0,[z0,z1,z208,z3,z4,z348]),(0,[z0,z31,z2,z82,z573,z5]),(0,[z1746,z0,z1,z2,z3,z5]),(0,[z0,z1747,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z434,z5])],[(0,[z0,z2,z3,z1740,z4,z5]),(0,[z0,z1,z40,z3,z388,z5]),(0,[z0,z2,z82,z919,z4,z5]),(0,[z0,z1,z2,z82,z133,z5]),(0,[z0,z25,z2,z3,z260,z5]),(0,[z0,z1,z2,z3,z1748,z5]),(0,[z1749,z1,z2,z3,z4,z5]),(0,[z0,z135,z1,z96,z3,z5])],[(0,[z0,z1750,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1751]),(0,[z87,z1,z2,z34,z4,z7]),(0,[z70,z0,z19,z3,z4,z5]),(0,[z0,z1,z2,z3,z212,z1507]),(0,[z0,z1,z2,z1752,z3,z4]),(0,[z0,z323,z2,z3,z20,z5])],[(0,[z0,z1,z96,z3,z85,z5]),(0,[z0,z1,z2,z3,z1753,z5]),(0,[z0,z1,z2,z3,z1754,z5])],[(0,[z0,z1,z2,z3,z1755,z5]),(0,[z0,z1,z1626,z2,z184,z5]),(0,[z0,z2,z3,z35,z5,z394]),(0,[z0,z98,z1,z2,z142,z5]),(0,[z1,z2,z3,z680,z35,z5]),(0,[z1,z2,z3,z681,z35,z5]),(0,[z0,z1,z40,z2,z117,z3]),(0,[z0,z1,z1756,z2,z3,z5]),(0,[z0,z1,z172,z325,z3,z4]),(0,[z0,z1757,z1,z2,z3,z5])],[(0,[z0,z1,z1758,z2,z3,z5]),(0,[z0,z1759,z1,z2,z3,z5]),(0,[z77,z0,z30,z1,z85,z5]),(0,[z0,z1,z2,z3,z381,z14]),(0,[z0,z1,z2,z3,z5,z1413])],[(0,[z77,z0,z1,z2,z142,z5]),(0,[z0,z1760,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1761,z5])],[(0,[z0,z313,z2,z3,z24,z5]),(0,[z0,z30,z251,z2,z3,z5]),(0,[z77,z0,z1,z85,z298,z5])],[(0,[z0,z30,z48,z2,z3,z5]),(0,[z0,z39,z2,z26,z35,z5]),(0,[z0,z1762,z1,z2,z3,z5]),(0,[z1763,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z946,z109])],[(0,[z0,z1,z1764,z3,z4,z5]),(0,[z0,z1,z2,z3,z1765,z5])],[]],
   [[(0,[z0,z1,z40,z2,z3,z348]),(0,[z0,z1,z41,z2,z356,z5]),(0,[z378,z1,z2,z3,z35,z5]),(0,[z0,z1,z2,z3,z1344,z5]),(0,[z0,z39,z2,z26,z4,z5])],[(0,[z282,z30,z73,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1766]),(0,[z1,z2,z3,z1004,z46,z5]),(0,[z0,z39,z1,z2,z272,z5]),(0,[z0,z1,z2,z115,z218,z5]),(0,[z0,z1767,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1768]),(0,[z0,z1,z2,z3,z5,z1769])],[(0,[z0,z1,z2,z3,z1770,z5]),(0,[z0,z1,z2,z3,z1771,z5]),(0,[z0,z38,z1,z2,z230,z5]),(0,[z0,z1,z2,z3,z1772,z5])],[(0,[z72,z1,z33,z2,z3,z5]),(0,[z0,z1,z1773,z2,z3,z5]),(0,[z0,z1,z2,z3,z957,z46]),(0,[z0,z1,z2,z3,z1774,z5]),(0,[z214,z1,z2,z3,z23,z5])],[(0,[z61,z179,z1,z33,z3,z5]),(0,[z0,z1,z2,z3,z1775,z5]),(0,[z0,z1,z1776,z2,z3,z5]),(0,[z0,z1,z41,z115,z35,z5]),(0,[z1777,z1,z2,z3,z4,z5]),(0,[z188,z0,z1,z138,z3,z5]),(0,[z70,z910,z1,z2,z3,z5])],[(0,[z0,z1778,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1779]),(0,[z0,z1780,z1,z2,z3,z5]),(0,[z0,z1781,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z360,z5]),(0,[z0,z1,z2,z3,z5,z1782]),(0,[z0,z1,z2,z3,z35,z212])],[(0,[z0,z313,z2,z3,z46,z5]),(0,[z0,z1,z2,z44,z218,z5]),(0,[z1783,z0,z1,z2,z3,z5]),(0,[z0,z1602,z1,z2,z3,z5]),(0,[z0,z40,z2,z3,z5,z394]),(0,[z0,z1,z2,z3,z32,z99])],[(0,[z0,z1,z2,z1784,z4,z5]),(0,[z0,z1785,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z35,z215]),(0,[z0,z1,z2,z3,z1786,z5]),(0,[z0,z1,z41,z115,z4,z5]),(0,[z0,z1146,z423,z2,z3,z5])],[(0,[z0,z1,z2,z356,z310,z5]),(0,[z0,z1,z2,z3,z4,z212]),(0,[z188,z0,z1,z2,z886,z5]),(0,[z70,z0,z730,z3,z4,z5]),(0,[z0,z1787,z1,z2,z3,z5]),(0,[z0,z1,z172,z3,z42,z161])],[(0,[z0,z1,z144,z3,z205,z5]),(0,[z0,z1,z41,z115,z399,z5]),(0,[z0,z1,z172,z3,z102,z42])],[(0,[z0,z1,z1084,z3,z34,z5]),(0,[z131,z373,z1,z2,z3,z5]),(0,[z101,z1,z2,z3,z35,z114]),(0,[z0,z1,z1788,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z215]),(0,[z0,z30,z1,z2,z3,z215]),(0,[z910,z1,z40,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1789]),(0,[z0,z378,z1,z2,z3,z5]),(0,[z1790,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1791,z5]),(0,[z0,z1,z2,z3,z1792,z5])],[(0,[z282,z73,z2,z3,z20,z5]),(0,[z0,z1,z2,z3,z46,z881]),(0,[z1,z304,z2,z3,z35,z5]),(0,[z70,z0,z18,z3,z4,z5]),(0,[z0,z320,z1,z2,z218,z5]),(0,[z0,z50,z2,z3,z4,z472]),(0,[z0,z423,z2,z3,z24,z5]),(0,[z0,z98,z1,z2,z434,z54])],[(0,[z0,z1793,z1,z2,z3,z5]),(0,[z0,z1,z1084,z2,z3,z5]),(0,[z0,z1,z2,z3,z1794,z5]),(0,[z426,z1,z2,z3,z35,z5]),(0,[z101,z1,z2,z3,z4,z114]),(0,[z0,z1,z2,z3,z1795,z5]),(0,[z0,z1796,z1,z2,z3,z5]),(0,[z1531,z0,z1,z2,z3,z5])],[(0,[z0,z1797,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1798]),(0,[z97,z1,z2,z66,z222,z5]),(0,[z0,z186,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1799,z5])],[(0,[z0,z1,z1800,z2,z3,z5]),(0,[z0,z9,z1,z242,z3,z5]),(0,[z0,z1,z2,z3,z1801,z5]),(0,[z101,z0,z460,z2,z3,z4]),(0,[z0,z1,z2,z3,z1802,z5]),(0,[z0,z1803,z1,z2,z3,z5]),(0,[z1804,z1,z2,z3,z4,z5]),(0,[z77,z0,z1,z232,z85,z5]),(0,[z0,z1,z235,z2,z485,z5])]],
   [[(0,[z0,z1805,z2,z3,z4,z5]),(0,[z87,z25,z1,z2,z34,z5]),(0,[z227,z1,z304,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1806]),(0,[z0,z1,z2,z3,z136,z5]),(0,[z0,z1,z172,z3,z24,z42])],[(0,[z0,z245,z1,z2,z3,z310]),(0,[z0,z1,z2,z3,z389,z5]),(0,[z0,z760,z460,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1807,z5]),(0,[z0,z1,z2,z3,z1808,z5]),(0,[z1,z2,z780,z3,z4,z5]),(0,[z62,z30,z1,z2,z3,z63]),(0,[z0,z30,z2,z3,z207,z5])],[(0,[z0,z1,z2,z1048,z46,z5]),(0,[z0,z323,z40,z2,z3,z5]),(0,[z0,z1,z2,z3,z1809,z5])],[(0,[z0,z1810,z1,z2,z3,z5])],[(0,[z282,z9,z73,z2,z3,z5]),(0,[z252,z149,z0,z1,z2,z4]),(0,[z131,z1,z2,z3,z1004,z5]),(0,[z0,z1,z2,z1811,z3,z4]),(0,[z1812,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1813,z5]),(0,[z0,z363,z1,z235,z3,z5])],[(0,[z282,z551,z2,z3,z4,z5]),(0,[z0,z1,z1814,z2,z3,z5]),(0,[z0,z1,z261,z2,z184,z5]),(0,[z87,z1,z2,z34,z35,z5]),(0,[z97,z1,z2,z3,z587,z5]),(0,[z0,z1,z2,z3,z1815,z5]),(0,[z0,z1500,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1816,z5]),(0,[z0,z50,z2,z3,z71,z221]),(0,[z0,z1,z2,z3,z399,z5])],[(0,[z0,z1,z2,z3,z1817,z5]),(0,[z0,z334,z1,z2,z23,z5]),(0,[z51,z101,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z1818,z5]),(0,[z188,z708,z1,z2,z3,z5]),(0,[z0,z1,z197,z2,z3,z5])],[(0,[z87,z385,z1,z2,z4,z5]),(0,[z1819,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1820,z5]),(0,[z0,z1821,z1,z2,z3,z5]),(0,[z0,z9,z1,z543,z3,z5]),(0,[z56,z0,z323,z2,z3,z4])],[(0,[z0,z1822,z1,z2,z3,z5]),(0,[z87,z1,z2,z34,z4,z5]),(0,[z0,z1,z144,z3,z4,z348]),(0,[z0,z1,z2,z117,z3,z24]),(0,[z0,z1,z1823,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1824,z5]),(0,[z0,z1,z2,z3,z4,z1825]),(0,[z0,z313,z2,z3,z20,z5]),(0,[z0,z1,z172,z3,z46,z42]),(0,[z1826,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z688,z4,z45]),(0,[z0,z307,z2,z3,z400,z5])],[(0,[z188,z0,z1,z2,z1001,z5]),(0,[z76,z0,z1,z2,z3,z1564]),(0,[z0,z1,z2,z3,z1827,z5]),(0,[z0,z1828,z1,z2,z3,z5]),(0,[z0,z52,z2,z3,z4,z129]),(0,[z0,z2,z3,z159,z5,z394]),(0,[z0,z1,z2,z3,z24,z831])],[(0,[z1829,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z4,z5,z1830]),(0,[z188,z70,z0,z19,z3,z5]),(0,[z0,z18,z30,z1,z2,z3]),(0,[z0,z320,z2,z3,z375,z5])],[(0,[z0,z1,z2,z3,z1831,z5]),(0,[z0,z1,z2,z1832,z3,z5]),(0,[z56,z0,z585,z1,z3,z4]),(0,[z0,z1,z2,z3,z24,z365]),(0,[z0,z30,z1,z2,z886,z5]),(0,[z0,z487,z2,z3,z4,z71])],[(0,[z0,z1,z2,z3,z1833,z5]),(0,[z0,z1,z2,z3,z1834,z5]),(0,[z0,z9,z1,z2,z3,z215]),(0,[z0,z98,z9,z1,z2,z54])],[(0,[z0,z98,z1,z2,z527,z4])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 474) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 474).take 469) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 943).take 480) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1423).take 307) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1730)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [474, 469, 480, 307] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 98).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 98).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 187).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 284).take 86).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 370).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 473).take 39).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [98, 89, 97, 86, 103, 39] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_93567

theorem PEqualNP.Outside.L_meta_93567 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3974686912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3974686912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93567.solve