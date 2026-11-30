import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91436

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
  Nat.testBit (3901261952 * 2 ^ 32 + 3758129152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x884001db75df0775#64 ++ 0x4884001db75df077#64 ++ 0xbbbf43ffffff0ff7#64 ++ 0xfbbbf43ffffff0ff#64 : BitVec 256),
   (0x44205c2dbaef70b3#64 ++ 0x244205c2dbaef70b#64 ++ 0xddd7fc3ffffff0fb#64 ++ 0xfddd7fc3ffffff0f#64 : BitVec 256),
   (0x22156ec70c35bbd0#64 ++ 0xe22156ec70c35bbd#64 ++ 0xfefbffc70c3ffffd#64 ++ 0x5fefbffc70c3ffff#64 : BitVec 256),
   (0xe10cb7780f42dde0#64 ++ 0x1e10cb7780f42dde#64 ++ 0xfefbfff80fc3fffe#64 ++ 0x6fefbfff80fc3fff#64 : BitVec 256),
   (0x1f03fbbfd003ee00#64 ++ 0x01f03fbbfd003ee0#64 ++ 0xefedfffff003ff0f#64 ++ 0x8efedfffff003ff0#64 : BitVec 256),
   (0x00fffff6efb80000#64 ++ 0x000fffff6efb8000#64 ++ 0x0f0e7ffffffc000f#64 ++ 0xf0f0e7ffffffc000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00fffff6efb80000 0x000fffff6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1 : W := mkw 0x1f03fbbfd003ee00 0x01f03fbbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z2 : W := mkw 0x22156ec70c35bbd0 0xe22156ec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z3 : W := mkw 0x3fffffffffbfffd0 0xe3fffffffffbfffd 0xffffffffffffffff 0xffffffffffffffff

def z4 : W := mkw 0x44205c2dbaef70b3 0x244205c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z5 : W := mkw 0x884001db75df0775 0x4884001db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z6 : W := mkw 0xe10cb7780f42dde0 0x1e10cb7780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z7 : W := mkw 0x00205c24aaa80000 0x000205c24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z8 : W := mkw 0x221522c204108b40 0xc221522c204108b4 0x222803c000000f04 0x0222803c000000f0

def z9 : W := mkw 0x00bffe248a200000 0x000bffe248a20000 0x04003c0000000008 0x004003c000000000

def z10 : W := mkw 0x610cb6200a00d880 0x1610cb6200a00d88 0x4440bc000000f008 0x04440bc000000f00

def z11 : W := mkw 0x02016a870001aa00 0x002016a870001aa0 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z12 : W := mkw 0x8840011871ca0425 0x08840011871ca042 0x01040038f3c00002 0xa01040038f3c0000

def z13 : W := mkw 0x200426400c0099c0 0x0200426400c0099c 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z14 : W := mkw 0x201404400c3411d0 0xe201404400c3411d 0x101200000c3c00f0 0x5101200000c3c00f

def z15 : W := mkw 0x0a016b9f5003ae00 0x00a016b9f5003ae0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z16 : W := mkw 0xaa556fdf7dffbff5 0xeaa556fdf7dffbff 0xffffffffffffffff 0xffffffffffffffff

def z17 : W := mkw 0x0003fbb6c0000000 0x00003fbb6c000000 0x0f0c7ffff000000f 0x80f0c7ffff000000

def z18 : W := mkw 0x1f0000091003ee00 0x01f0000091003ee0 0xe0e180000003ff00 0x0e0e180000003ff0

def z19 : W := mkw 0x00fc04402fb80000 0x000fc04402fb8000 0x000200000ffc0000 0x7000200000ffc000

def z20 : W := mkw 0x0100b3380002cc00 0x00100b3380002cc0 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z21 : W := mkw 0x44201028b2ca4023 0x044201028b2ca402 0x01040038f3c00002 0xa01040038f3c0000

def z22 : W := mkw 0x004001d265980000 0x0004001d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z23 : W := mkw 0x1b03a39240008e00 0x01b03a39240008e0 0x222803c000000f04 0x0222803c000000f0

def z24 : W := mkw 0x402004002aec10b3 0x2402004002aec10b 0x101200000ffc00f0 0x7101200000ffc00f

def z25 : W := mkw 0x00004c0508253090 0x200004c050825309 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z26 : W := mkw 0xe10cb7fb0f57dff0 0x5e10cb7fb0f57dff 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z27 : W := mkw 0x0000000930cf0031 0x00000000930cf003 0x9997403fffff00f3 0xf9997403fffff00f

def z28 : W := mkw 0xa10ca35005008d40 0x1a10ca35005008d4 0x222803c000000f04 0x0222803c000000f0

def z29 : W := mkw 0x3f17ffffdc37ffd0 0xe3f17ffffdc37ffd 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z30 : W := mkw 0x080001db54170750 0x4080001db5417075 0xbbbf43fffc3f0ff7 0xdbbbf43fffc3f0ff

def z31 : W := mkw 0x0043fbf6e5980000 0x00043fbf6e598000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z32 : W := mkw 0x9f43fbfff5dfef75 0x49f43fbfff5dfef7 0xffffffffffffffff 0xffffffffffffffff

def z33 : W := mkw 0x22156ec60c30bbc0 0xe22156ec60c30bbc 0x6668bfc00000ff0c 0x06668bfc00000ff0

def z34 : W := mkw 0x44205c248a207082 0x244205c248a20708 0x4440bc000000f008 0x04440bc000000f00

def z35 : W := mkw 0x08400083709d0215 0x408400083709d021 0x01040007f03c0001 0x901040007f03c000

def z36 : W := mkw 0x009fa20000000000 0x0009fa2000000000 0x0000000000000000 0x0000000000000000

def z37 : W := mkw 0x400014280a4250a0 0x0400014280a4250a 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z38 : W := mkw 0xe52cff7dbfeffdf3 0x3e52cff7dbfeffdf 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x1f03a39b5003ee00 0x01f03a39b5003ee0 0xe2e983c00003ff04 0x0e2e983c00003ff0

def z40 : W := mkw 0x44000009104770b3 0x244000009104770b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z41 : W := mkw 0xa10cb7700f008d40 0x1a10cb7700f008d4 0x2e2a7ff80fc00f0e 0x62e2a7ff80fc00f0

def z42 : W := mkw 0xe9ffffffffffdff5 0x5e9ffffffffffdff 0xffffffffffffffff 0xffffffffffffffff

def z43 : W := mkw 0x8800000910470775 0x4880000091047077 0xb0b1000000030ff0 0x0b0b1000000030ff

def z44 : W := mkw 0xe00c04400f4011e0 0x1e00c04400f4011e 0x101200000fc000f0 0x6101200000fc000f

def z45 : W := mkw 0xc1ea9138e3ca4420 0x1c1ea9138e3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z46 : W := mkw 0x600436680e42d9e0 0x0600436680e42d9e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z47 : W := mkw 0x66357eefbefffbf3 0xe66357eefbefffbf 0xffffffffffffffff 0xffffffffffffffff

def z48 : W := mkw 0x0211488700352210 0xe021148870035221 0x00000007003c0001 0x100000007003c000

def z49 : W := mkw 0x1f13fbbfd037ee10 0xe1f13fbbfd037ee1 0xefedfffff03fff0f 0x9efedfffff03fff0

def z50 : W := mkw 0x00f349d6e5b80000 0x000f349d6e5b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z51 : W := mkw 0x1f029139d003ee00 0x01f029139d003ee0 0xe1e58038f003ff02 0x8e1e58038f003ff0

def z52 : W := mkw 0x800cb7780f420560 0x0800cb7780f42056 0xbebb7ff80fc30ffe 0x6bebb7ff80fc30ff

def z53 : W := mkw 0x0400480590012000 0x0040048059001200 0x01040007f0000001 0x801040007f000000

def z54 : W := mkw 0x22156e040820b880 0xa22156e040820b88 0x4440bc000000f008 0x04440bc000000f00

def z55 : W := mkw 0x22fffff6efb8b880 0xa22fffff6efb8b88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z56 : W := mkw 0x22bffe248a20b880 0xa22bffe248a20b88 0x4440bc000000f008 0x04440bc000000f00

def z57 : W := mkw 0x884001db55570775 0x4884001db5557077 0xb2b903c000030ff4 0x0b2b903c000030ff

def z58 : W := mkw 0x40205c2caaea50a0 0x040205c2caaea50a 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z59 : W := mkw 0x440014291a4770b3 0x2440014291a4770b 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z60 : W := mkw 0xa10ca7500d009dc0 0x1a10ca7500d009dc 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z61 : W := mkw 0x884001d265980744 0x4884001d26598074 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z62 : W := mkw 0x610cb7700f00d880 0x1610cb7700f00d88 0x4e4afff80fc0f00e 0x64e4afff80fc0f00

def z63 : W := mkw 0x000cb7700f000000 0x0000cb7700f00000 0x0e0a7ff80fc0000e 0x60e0a7ff80fc0000

def z64 : W := mkw 0x2014040008201080 0xa201404000820108 0x0000000000000000 0x0000000000000000

def z65 : W := mkw 0xc108913803424420 0x1c10891380342442 0x0000003803c00002 0x20000003803c0000

def z66 : W := mkw 0x0800008350010200 0x0080000835001020 0x01040007f0000001 0x801040007f000000

def z67 : W := mkw 0x00dfa3d245100000 0x000dfa3d24510000 0x020803c000000004 0x0020803c00000000

def z68 : W := mkw 0x0400582d90036000 0x00400582d9003600 0xcdc5fc3ff003f00b 0x8cdc5fc3ff003f00

def z69 : W := mkw 0x5f23ffbffaeffeb3 0x25f23ffbffaeffeb 0xffffffffffffffff 0xffffffffffffffff

def z70 : W := mkw 0x00fbd9b6e3b80000 0x000fbd9b6e3b8000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z71 : W := mkw 0x00004cc70c3533d0 0x600004cc70c3533d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z72 : W := mkw 0x4420480db0ef70b3 0x24420480db0ef70b 0xd1d58007f03ff0f1 0x9d1d58007f03ff0f

def z73 : W := mkw 0x0020000020ac0013 0x20020000020ac001 0x00000000003c0000 0x100000000003c000

def z74 : W := mkw 0x9f0000091047ef75 0x49f0000091047ef7 0xf0f180000003fff0 0x0f0f180000003fff

def z75 : W := mkw 0x5f23fbbff2cbee23 0x05f23fbbff2cbee2 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z76 : W := mkw 0x22156ecf3cffbbf1 0xe22156ecf3cffbbf 0xffffffffffffffff 0xffffffffffffffff

def z77 : W := mkw 0xcc605dffffff77f7 0x6cc605dffffff77f 0xffffffffffffffff 0xffffffffffffffff

def z78 : W := mkw 0xc100000800424420 0x1c10000080042442 0x0000000000000000 0x0000000000000000

def z79 : W := mkw 0x0800019b50030600 0x00800019b5003060 0xabad43fff0030f07 0x8abad43fff0030f0

def z80 : W := mkw 0x3f17fbffd413ef40 0xc3f17fbffd413ef4 0xefedfffff003ff0f 0x8efedfffff003ff0

def z81 : W := mkw 0x00156ec60c300000 0x000156ec60c30000 0x0e0a7fc70c3c000d 0x50e0a7fc70c3c000

def z82 : W := mkw 0x22fffff7efbdbbd0 0xe22fffff7efbdbbd 0xffffffffffffffff 0xffffffffffffffff

def z83 : W := mkw 0x22156e870821ba80 0xa22156e870821ba8 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z84 : W := mkw 0x610cb6600e00d9c0 0x1610cb6600e00d9c 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z85 : W := mkw 0x00004c0408200000 0x000004c040820000 0x0c027c070c3c0009 0x50c027c070c3c000

def z86 : W := mkw 0x1902811040000400 0x0190281104000040 0x0000000000000000 0x0000000000000000

def z87 : W := mkw 0x8040004025dc0175 0x48040004025dc017 0x101200000ffc00f0 0x7101200000ffc00f

def z88 : W := mkw 0x884001d245100744 0x4884001d24510074 0x222803c000000f04 0x0222803c000000f0

def z89 : W := mkw 0x44357eefbeff70b3 0x244357eefbeff70b 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z90 : W := mkw 0x8000015805420560 0x0800001580542056 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z91 : W := mkw 0x804001da65da0560 0x0804001da65da056 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z92 : W := mkw 0x44205c2d9a237082 0x244205c2d9a23708 0xcdc5fc3ff003f00b 0x8cdc5fc3ff003f00

def z93 : W := mkw 0x04204805b0ad2013 0x204204805b0ad201 0x01040007f03c0001 0x901040007f03c000

def z94 : W := mkw 0x00f35ca6eab80000 0x000f35ca6eab8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z95 : W := mkw 0x631dfee70e35fbd0 0xf631dfee70e35fbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z96 : W := mkw 0x1f00019b5003ee00 0x01f00019b5003ee0 0xebedc3fff003ff07 0x8ebedc3fff003ff0

def z97 : W := mkw 0x000000c304150350 0x4000000c30415035 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z98 : W := mkw 0xe94cb7fb7fdfdff5 0x5e94cb7fb7fdfdff 0xffffffffffffffff 0xffffffffffffffff

def z99 : W := mkw 0x44205c24aaa87082 0x244205c24aaa8708 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z100 : W := mkw 0xff0fffffdf43ffe0 0x1ff0fffffdf43ffe 0xffffffffffc3ffff 0xeffffffffffc3fff

def z101 : W := mkw 0xe31dffff0f77fff0 0xfe31dffff0f77fff 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z102 : W := mkw 0xc06004402ffc11f7 0x6c06004402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z104 : W := mkw 0x00605df6efb80000 0x000605df6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z105 : W := mkw 0x04205c2dbaab6000 0x004205c2dbaab600 0xcdc7fc3ffffff00b 0xfcdc7fc3ffffff00

def z106 : W := mkw 0x61bffe248a20d880 0x161bffe248a20d88 0x4440bc000000f008 0x04440bc000000f00

def z107 : W := mkw 0x0400582480006000 0x0040058248000600 0x4440bc000000f008 0x04440bc000000f00

def z108 : W := mkw 0x660000091047fbf3 0xe660000091047fbf 0xf0f180000003fff0 0x0f0f180000003fff

def z109 : W := mkw 0x0000000910470031 0x0000000091047003 0x90910000000300f0 0x090910000000300f

def z110 : W := mkw 0x2014004004100140 0xc201400400410014 0x0000000000000000 0x0000000000000000

def z111 : W := mkw 0x221526c20c109bc0 0xc221526c20c109bc 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z112 : W := mkw 0x1a03008240000200 0x01a0300824000020 0x0000000000000000 0x0000000000000000

def z113 : W := mkw 0x1703fa248000e800 0x01703fa248000e80 0x4440bc000000f008 0x04440bc000000f00

def z114 : W := mkw 0xcc000009104777f7 0x6cc000009104777f 0xf0f180000003fff0 0x0f0f180000003fff

def z115 : W := mkw 0x00156e0408200000 0x000156e040820000 0x04003c0000000008 0x004003c000000000

def z116 : W := mkw 0x00ca811041000000 0x000ca81104100000 0x0000000000000000 0x0000000000000000

def z117 : W := mkw 0x44205c24aaec70b3 0x244205c24aaec70b 0x5452bc000ffcf0f8 0x75452bc000ffcf0f

def z118 : W := mkw 0xe04c04402fdc11f5 0x5e04c04402fdc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z119 : W := mkw 0xccffffffffff77f7 0x6ccffffffffff77f 0xffffffffffffffff 0xffffffffffffffff

def z120 : W := mkw 0x80fffffeeffa0560 0x080fffffeeffa056 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z121 : W := mkw 0x4400000000007082 0x2440000000000708 0x404080000000f000 0x0404080000000f00

def z122 : W := mkw 0xe1fffffeeffadde0 0x1e1fffffeeffadde 0xffffffffffffffff 0xffffffffffffffff

def z123 : W := mkw 0x1f03d9bfd0036600 0x01f03d9bfd003660 0x0104003ff0000003 0x80104003ff000000

def z124 : W := mkw 0x0800011850020400 0x0080001185002040 0x01040038f0000002 0x801040038f000000

def z125 : W := mkw 0x22156ac70411ab40 0xc22156ac70411ab4 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z126 : W := mkw 0x0011488600300000 0x0001148860030000 0x00000007003c0001 0x100000007003c000

def z127 : W := mkw 0x1d02d93dd0036400 0x01d02d93dd003640 0xcdc5fc3ff003f00b 0x8cdc5fc3ff003f00

def z128 : W := mkw 0x00fffff7efbd0350 0x400fffff7efbd035 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z129 : W := mkw 0x004001db75df0031 0x0004001db75df003 0x9b9f43ffffff00f7 0xf9b9f43ffffff00f

def z130 : W := mkw 0x400cb7780f4250a0 0x0400cb7780f4250a 0xdedbfff80fc3f0fe 0x6dedbfff80fc3f0f

def z131 : W := mkw 0xe11cb7780f76ddf0 0xfe11cb7780f76ddf 0xfefbfff80ffffffe 0x7fefbfff80ffffff

def z132 : W := mkw 0xe90cb7fb5f43dfe0 0x1e90cb7fb5f43dfe 0xffffffffffc3ffff 0xeffffffffffc3fff

def z133 : W := mkw 0x1e034887d0012200 0x01e034887d001220 0x01040007f0000001 0x801040007f000000

def z134 : W := mkw 0x00fffea6eab80000 0x000fffea6eab8000 0x05043c07f03c0009 0x905043c07f03c000

def z135 : W := mkw 0x1fffffffffbbee00 0x01fffffffffbbee0 0xefefffffffffff0f 0xfefefffffffffff0

def z136 : W := mkw 0x88556fdf7dff0775 0x488556fdf7dff077 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z137 : W := mkw 0x02f34887e0bd2210 0xe02f34887e0bd221 0x01040007f03c0001 0x901040007f03c000

def z138 : W := mkw 0x00f3fbb6e0b80000 0x000f3fbb6e0b8000 0x0f0c7ffff03c000f 0x90f0c7ffff03c000

def z139 : W := mkw 0x000000cb34df0371 0x4000000cb34df037 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z140 : W := mkw 0x22fffff6efb88b40 0xc22fffff6efb88b4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z141 : W := mkw 0xaa0000091047bff5 0xeaa0000091047bff 0xf0f180000003fff0 0x0f0f180000003fff

def z142 : W := mkw 0x88ffffffffff0775 0x488ffffffffff077 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z143 : W := mkw 0xe90cb7791f47dff5 0x5e90cb7791f47dff 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z144 : W := mkw 0x170000000000e800 0x0170000000000e80 0x404080000000f000 0x0404080000000f00

def z145 : W := mkw 0x44ea9138f3ca4023 0x044ea9138f3ca402 0x01040038f3c00002 0xa01040038f3c0000

def z146 : W := mkw 0xe10000080042dde0 0x1e10000080042dde 0xf0f180000003fff0 0x0f0f180000003fff

def z147 : W := mkw 0x9e4349dff5df2775 0x49e4349dff5df277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z148 : W := mkw 0x22dfa3d245108b40 0xc22dfa3d245108b4 0x222803c000000f04 0x0222803c000000f0

def z149 : W := mkw 0x0000000100053090 0x2000000010005309 0xd0d180000003f0f0 0x0d0d180000003f0f

def z150 : W := mkw 0xa100000000008d40 0x1a100000000008d4 0x2020000000000f00 0x02020000000000f0

def z151 : W := mkw 0x0400582db0cf6031 0x00400582db0cf603 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z152 : W := mkw 0x62356ec72efdbbf3 0xe62356ec72efdbbf 0xfefbffc70ffffffd 0x7fefbffc70ffffff

def z153 : W := mkw 0x4c605caffaff72b7 0x64c605caffaff72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z154 : W := mkw 0x000014200a000000 0x0000014200a00000 0x0c027c380fc0000a 0x60c027c380fc0000

def z155 : W := mkw 0x0010000000340010 0xe001000000034001 0x00000000003c0000 0x100000000003c000

def z156 : W := mkw 0x04200000b0880003 0x004200000b088000 0x01040000f0000000 0x801040000f000000

def z157 : W := mkw 0x1e0358afd0036200 0x01e0358afd003620 0xcdc5fc3ff003f00b 0x8cdc5fc3ff003f00

def z158 : W := mkw 0xa94ca3d245108f44 0x5a94ca3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z159 : W := mkw 0x00205c248a200000 0x000205c248a20000 0x04003c0000000008 0x004003c000000000

def z160 : W := mkw 0x1d029138d0024400 0x01d029138d002440 0x01040038f0000002 0x801040038f000000

def z161 : W := mkw 0x0000220000008800 0x0000022000000880 0xeee9ffc00003ff0c 0x0eee9ffc00003ff0

def z162 : W := mkw 0xbb0fa3d245008f40 0x1bb0fa3d245008f4 0x222803c000000f04 0x0222803c000000f0

def z163 : W := mkw 0xc94891fb77df4775 0x5c94891fb77df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z164 : W := mkw 0x442004093aef70b3 0x2442004093aef70b 0xd0d380000ffff0f0 0x7d0d380000ffff0f

def z165 : W := mkw 0x0203fbb7c001aa00 0x00203fbb7c001aa0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z166 : W := mkw 0xa1dfa3d245108d40 0x1a1dfa3d245108d4 0x222803c000000f04 0x0222803c000000f0

def z167 : W := mkw 0x3e176ec7dc35bbd0 0xe3e176ec7dc35bbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z168 : W := mkw 0x0900b3bb5003ce00 0x00900b3bb5003ce0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z169 : W := mkw 0x00dc004005100000 0x000dc00400510000 0x0000000000000000 0x0000000000000000

def z170 : W := mkw 0x201426400c3499d0 0xe201426400c3499d 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z171 : W := mkw 0x0000b33000000000 0x00000b3300000000 0x0e087ff80000000e 0x00e087ff80000000

def z172 : W := mkw 0x0803fbbfd0030600 0x00803fbbfd003060 0xafad7ffff0030f0f 0x8afad7ffff0030f0

def z173 : W := mkw 0x06314887b0bd2213 0xe06314887b0bd221 0x01040007f03c0001 0x901040007f03c000

def z174 : W := mkw 0x004001d245100000 0x0004001d24510000 0x020803c000000004 0x0020803c00000000

def z175 : W := mkw 0x40204c052aed30b3 0x240204c052aed30b 0xdcd3fc070ffff0f9 0x7dcd3fc070ffff0f

def z176 : W := mkw 0x40fffff6effc10b3 0x240fffff6effc10b 0x1f1e7ffffffc00ff 0xf1f1e7ffffffc00f

def z177 : W := mkw 0xa2556ec72dfdbbf5 0xea2556ec72dfdbbf 0xfefbffc70ffffffd 0x7fefbffc70ffffff

def z178 : W := mkw 0x400014200a005080 0x0400014200a00508 0x4440bc000000f008 0x04440bc000000f00

def z179 : W := mkw 0x8843fbfff5df0775 0x48843fbfff5df077 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z180 : W := mkw 0x00204804a0a80000 0x000204804a0a8000 0x01040007f03c0001 0x901040007f03c000

def z181 : W := mkw 0x1f03fa2d9003ee00 0x01f03fa2d9003ee0 0xe4e1bc000003ff08 0x0e4e1bc000003ff0

def z182 : W := mkw 0x00fffff6cf300000 0x000fffff6cf30000 0x06083fc00000000c 0x006083fc00000000

def z183 : W := mkw 0x88fffff6efb80744 0x488fffff6efb8074 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z184 : W := mkw 0x0500fb3d9003ec00 0x00500fb3d9003ec0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z185 : W := mkw 0xc948913873ca4425 0x1c948913873ca442 0x01040038f3c00002 0xa01040038f3c0000

def z186 : W := mkw 0x22156e440c20b9c0 0xa22156e440c20b9c 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z187 : W := mkw 0x220000010005bbd0 0xe220000010005bbd 0xf0f180000003fff0 0x0f0f180000003fff

def z188 : W := mkw 0xc108b3380342cc20 0x1c108b3380342cc2 0xeee9fff803c3ff0e 0x2eee9fff803c3ff0

def z189 : W := mkw 0xe50000091047fdf3 0x3e50000091047fdf 0xf0f180000003fff0 0x0f0f180000003fff

def z190 : W := mkw 0x8800015915470775 0x4880001591547077 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z191 : W := mkw 0x0201228200008a00 0x00201228200008a0 0x222803c000000f04 0x0222803c000000f0

def z192 : W := mkw 0x00004c0d38ef30b1 0x200004c0d38ef30b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z193 : W := mkw 0x0c604887f0bd2217 0x60c604887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z194 : W := mkw 0x04ffffffffbb6000 0x004ffffffffbb600 0xcfcffffffffff00f 0xfcfcffffffffff00

def z195 : W := mkw 0x26157eef9c37fbd0 0xe26157eef9c37fbd 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z196 : W := mkw 0x1703faa78001ea00 0x01703faa78001ea0 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z197 : W := mkw 0xe30dffff0f43ffe0 0x1e30dffff0f43ffe 0xfefbffff0fc3ffff 0x6fefbffff0fc3fff

def z198 : W := mkw 0x0000000830ca0021 0x00000000830ca002 0x01040038f3c00002 0xa01040038f3c0000

def z199 : W := mkw 0x1d02b338d002cc00 0x01d02b338d002cc0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z200 : W := mkw 0x1f43fbfff59bee00 0x01f43fbfff59bee0 0xefefffffffffff0f 0xfefefffffffffff0

def z201 : W := mkw 0x02156ec70c352210 0xe02156ec70c35221 0x0e0a7fc70c3c000d 0x50e0a7fc70c3c000

def z202 : W := mkw 0x3f17ffbfd823fe80 0xa3f17ffbfd823fe8 0xefedfffff003ff0f 0x8efedfffff003ff0

def z203 : W := mkw 0xc00015780f4255e0 0x0c00015780f4255e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z204 : W := mkw 0x61fffff6efb8d880 0x161fffff6efb8d88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z205 : W := mkw 0x00ea9130e3880000 0x000ea9130e388000 0x01040038f3c00002 0xa01040038f3c0000

def z206 : W := mkw 0x8000000800420560 0x0800000080042056 0xb0b1000000030ff0 0x0b0b1000000030ff

def z207 : W := mkw 0xfd0eb778df42dde0 0x1fd0eb778df42dde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z208 : W := mkw 0xaa556fd74d35bfd4 0xeaa556fd74d35bfd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z209 : W := mkw 0x5f205c2dbaeffeb3 0x25f205c2dbaeffeb 0xfdf7fc3ffffffffb 0xffdf7fc3ffffffff

def z210 : W := mkw 0x2a556ec77cbdbbd5 0xe2a556ec77cbdbbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z211 : W := mkw 0xe10c04480f42dde0 0x1e10c04480f42dde 0xf0f380000fc3fff0 0x6f0f380000fc3fff

def z212 : W := mkw 0x44205c2d9a6770b3 0x244205c2d9a6770b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z213 : W := mkw 0x44bffe248a207082 0x244bffe248a20708 0x4440bc000000f008 0x04440bc000000f00

def z214 : W := mkw 0x1b03a39b50038e00 0x01b03a39b50038e0 0xabad43fff0030f07 0x8abad43fff0030f0

def z215 : W := mkw 0x000426400c000000 0x0000426400c00000 0x0e0a7fc00c00000c 0x40e0a7fc00c00000

def z216 : W := mkw 0x3f03fbbfd007ffd0 0xe3f03fbbfd007ffd 0xfffdfffff003ffff 0x8fffdfffff003fff

def z217 : W := mkw 0xaa5523d245108f44 0xcaa5523d245108f4 0x222803c000000f04 0x0222803c000000f0

def z218 : W := mkw 0x0200000100052210 0xe020000010005221 0x0000000000000000 0x0000000000000000

def z219 : W := mkw 0xe10ca7500f409de0 0x1e10ca7500f409de 0x323a03c00fc00ff4 0x6323a03c00fc00ff

def z220 : W := mkw 0x0420480db0ef2033 0x20420480db0ef203 0x9997403fffff00f3 0xf9997403fffff00f

def z221 : W := mkw 0x3f07ffffdc03ffc0 0x03f07ffffdc03ffc 0xfffffffffc03ffff 0xcfffffffffc03fff

def z222 : W := mkw 0x40205c24aaec10b3 0x240205c24aaec10b 0x1d167c3ffffc00fb 0xf1d167c3ffffc00f

def z223 : W := mkw 0x0400000110052013 0x2040000011005201 0x0000000000000000 0x0000000000000000

def z224 : W := mkw 0x02016e870825ba90 0x202016e870825ba9 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z225 : W := mkw 0x9b43a3db75df8f75 0x49b43a3db75df8f7 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z226 : W := mkw 0xc4605c6dbfff71f7 0x6c4605c6dbfff71f 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z227 : W := mkw 0x1f03fbffd417ef50 0x41f03fbffd417ef5 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z228 : W := mkw 0x021148c704352350 0xe021148c70435235 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z229 : W := mkw 0x221522c30415bbd0 0xe221522c30415bbd 0xf2f983c00003fff4 0x0f2f983c00003fff

def z230 : W := mkw 0x22bffee78e35bbd0 0xe22bffee78e35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z231 : W := mkw 0x1ff3fbbff0bbee00 0x01ff3fbbff0bbee0 0xefedfffff03fff0f 0x9efedfffff03fff0

def z232 : W := mkw 0x200404400c0011c0 0x0200404400c0011c 0x101200000c0000f0 0x4101200000c0000f

def z233 : W := mkw 0x002cff74afa80000 0x0002cff74afa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z234 : W := mkw 0x4400000810424023 0x0440000081042402 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0xe12cff7cafeadde0 0x1e12cff7cafeadde 0xffffffffffffffff 0xffffffffffffffff

def z236 : W := mkw 0x06017aaf9003ea00 0x006017aaf9003ea0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z237 : W := mkw 0x00f0000020b80000 0x000f0000020b8000 0x00000000003c0000 0x100000000003c000

def z238 : W := mkw 0x200cb7700f0099c0 0x0200cb7700f0099c 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z239 : W := mkw 0x2200000000008b40 0xc2200000000008b4 0x2020000000000f00 0x02020000000000f0

def z240 : W := mkw 0x0800000110050215 0x4080000011005021 0x0000000000000000 0x0000000000000000

def z241 : W := mkw 0xe3156ecf0c77fff0 0xfe3156ecf0c77fff 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z242 : W := mkw 0xa1fffff6efb88d40 0x1a1fffff6efb88d4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z243 : W := mkw 0x200426c30c159bd0 0x4200426c30c159bd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z244 : W := mkw 0xaa4001db75dfbff5 0xeaa4001db75dfbff 0xfbffc3fffffffff7 0xffbffc3fffffffff

def z245 : W := mkw 0x44bffe2dbaef70b3 0x244bffe2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z246 : W := mkw 0xcc205c2dbaef77f7 0x6cc205c2dbaef77f 0xfdf7fc3ffffffffb 0xffdf7fc3ffffffff

def z247 : W := mkw 0x5723fe248a20f882 0x25723fe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z248 : W := mkw 0x402014282aee50b3 0x2402014282aee50b 0xdcd3fc380ffff0fa 0x7dcd3fc380ffff0f

def z249 : W := mkw 0x44205c2c8a6270a2 0x244205c2c8a6270a 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z250 : W := mkw 0x1bfffff6efb88e00 0x01bfffff6efb88e0 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z251 : W := mkw 0xfb0fb7fa4f42dfe0 0x1fb0fb7fa4f42dfe 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z252 : W := mkw 0x02016ac70415ab50 0x402016ac70415ab5 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z253 : W := mkw 0x22056ec70c01bbc0 0x022056ec70c01bbc 0xfefbffc70c03fffd 0x4fefbffc70c03fff

def z254 : W := mkw 0xa31da3d205108f40 0xda31da3d205108f4 0x222803c000000f04 0x0222803c000000f0

def z255 : W := mkw 0x1703fb3c8002ec00 0x01703fb3c8002ec0 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z256 : W := mkw 0x00201020a2880000 0x000201020a288000 0x01040038f3c00002 0xa01040038f3c0000

def z257 : W := mkw 0xe10ca3580542dde0 0x1e10ca3580542dde 0xf2f983c00003fff4 0x0f2f983c00003fff

def z258 : W := mkw 0xcc4001db75df77f7 0x6cc4001db75df77f 0xfbffc3fffffffff7 0xffbffc3fffffffff

def z259 : W := mkw 0xe5205c2dbaeffdf3 0x3e5205c2dbaeffdf 0xfdf7fc3ffffffffb 0xffdf7fc3ffffffff

def z260 : W := mkw 0x9b43a3d245108f44 0x49b43a3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z261 : W := mkw 0xcc6011fbf7df4777 0x4cc6011fbf7df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z262 : W := mkw 0x66fffffffffffbf3 0xe66fffffffffffbf 0xffffffffffffffff 0xffffffffffffffff

def z263 : W := mkw 0x00bffe24aaa80000 0x000bffe24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z264 : W := mkw 0x001522c204100000 0x0001522c20410000 0x020803c000000004 0x0020803c00000000

def z265 : W := mkw 0x1f23ffbffaabee00 0x01f23ffbffaabee0 0xefefffffffffff0f 0xfefefffffffffff0

def z266 : W := mkw 0x17fffff6efb8e800 0x017fffff6efb8e80 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z267 : W := mkw 0x1b03b3ba4002ce00 0x01b03b3ba4002ce0 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z268 : W := mkw 0x8c6049dff5ff2777 0x68c6049dff5ff277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z269 : W := mkw 0x88605dffffff0775 0x488605dffffff077 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z270 : W := mkw 0x0040004025980000 0x0004000402598000 0x000200000ffc0000 0x7000200000ffc000

def z271 : W := mkw 0x5723fe2dbaeff8b3 0x25723fe2dbaeff8b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z272 : W := mkw 0x00fffe64afb80000 0x000fffe64afb8000 0x04023c000ffc0008 0x704023c000ffc000

def z273 : W := mkw 0xcc601138f3ca4427 0x0cc601138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z274 : W := mkw 0xa00427580d429de0 0x0a00427580d429de 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z275 : W := mkw 0x5ffffffffffffeb3 0x25ffffffffffffeb 0xffffffffffffffff 0xffffffffffffffff

def z276 : W := mkw 0x220000c30415bbd0 0xe220000c30415bbd 0xfafbc3c70c3ffff5 0x5fafbc3c70c3ffff

def z277 : W := mkw 0x80fffff6effc0175 0x480fffff6effc017 0x1f1e7ffffffc00ff 0xf1f1e7ffffffc00f

def z278 : W := mkw 0x22fd6ec72fbdbbd0 0xe22fd6ec72fbdbbd 0xfefbffc70ffffffd 0x7fefbffc70ffffff

def z279 : W := mkw 0x8800000000000744 0x4880000000000074 0x2020000000000f00 0x02020000000000f0

def z280 : W := mkw 0x0040008260980000 0x0004000826098000 0x01040007f03c0001 0x901040007f03c000

def z281 : W := mkw 0x00205c2dbaef0031 0x000205c2dbaef003 0x9d977c3fffff00fb 0xf9d977c3fffff00f

def z282 : W := mkw 0x0017fff6cc300000 0x00017fff6cc30000 0x0f0e7ffffc3c000f 0xd0f0e7ffffc3c000

def z283 : W := mkw 0x44201029b2cf4033 0x044201029b2cf403 0x9997403fffff00f3 0xf9997403fffff00f

def z284 : W := mkw 0xdf0bfbbfd343ee20 0x1df0bfbbfd343ee2 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z285 : W := mkw 0x20000000000099c0 0x020000000000099c 0xf0f180000003fff0 0x0f0f180000003fff

def z286 : W := mkw 0x0000582480000000 0x0000058248000000 0x0d047c3ff000000b 0x80d047c3ff000000

def z287 : W := mkw 0x22156e050825bbd0 0xe22156e050825bbd 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z288 : W := mkw 0x46217eafbaeffab3 0x246217eafbaeffab 0xffffffffffffffff 0xffffffffffffffff

def z289 : W := mkw 0x0000000100050010 0x0000000010005001 0x989340070c3f00f1 0x5989340070c3f00f

def z290 : W := mkw 0x00556fd66db80000 0x000556fd66db8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z291 : W := mkw 0xe31dff7c0f62fde0 0xbe31dff7c0f62fde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z292 : W := mkw 0x8000011801420420 0x0800001180142042 0x0000003803c00002 0x20000003803c0000

def z293 : W := mkw 0x2217fff7cc35bbd0 0xe2217fff7cc35bbd 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z294 : W := mkw 0x1e434887f09d2215 0x41e434887f09d221 0x01040007f03c0001 0x901040007f03c000

def z295 : W := mkw 0x00fcb7702fb80000 0x000fcb7702fb8000 0x0e0a7ff80ffc000e 0x70e0a7ff80ffc000

def z296 : W := mkw 0x44205c258a257092 0x244205c258a25709 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z297 : W := mkw 0x1f43fbbff09fee15 0x41f43fbbff09fee1 0xefedfffff03fff0f 0x9efedfffff03fff0

def z298 : W := mkw 0x010cb7780f02cc00 0x0010cb7780f02cc0 0xeeebfff80fc3ff0e 0x6eeebfff80fc3ff0

def z299 : W := mkw 0x22156ec60c30b880 0xa22156ec60c30b88 0x4e4affc70c3cf00d 0x54e4affc70c3cf00

def z300 : W := mkw 0x17bffe248a20e800 0x017bffe248a20e80 0x4440bc000000f008 0x04440bc000000f00

def z301 : W := mkw 0x66156ecf1c77fbf3 0xe66156ecf1c77fbf 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z302 : W := mkw 0x442cff7dbfef70b3 0x2442cff7dbfef70b 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z303 : W := mkw 0x0000480500012000 0x0000048050001200 0xccc1fc070003f009 0x0ccc1fc070003f00

def z304 : W := mkw 0x1e234887f0ad2213 0x21e234887f0ad221 0x01040007f03c0001 0x901040007f03c000

def z305 : W := mkw 0xc108917807424560 0x1c10891780742456 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z306 : W := mkw 0xe90000091047dff5 0x5e90000091047dff 0xf0f180000003fff0 0x0f0f180000003fff

def z307 : W := mkw 0x20fc04402fbc11d0 0xe20fc04402fbc11d 0x101200000ffc00f0 0x7101200000ffc00f

def z308 : W := mkw 0x004001d3659d0350 0x4004001d3659d035 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z309 : W := mkw 0x00f34886e0b80000 0x000f34886e0b8000 0x01040007f03c0001 0x901040007f03c000

def z310 : W := mkw 0x0800019b70cf0631 0x00800019b70cf063 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z311 : W := mkw 0x44fffff6efb87082 0x244fffff6efb8708 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z312 : W := mkw 0xe10426480c42dde0 0x1e10426480c42dde 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z313 : W := mkw 0x1f03488fd003ee00 0x01f03488fd003ee0 0xe1e58007f003ff01 0x8e1e58007f003ff0

def z314 : W := mkw 0x00dffbf6c5100000 0x000dffbf6c510000 0x0f0c7ffff000000f 0x80f0c7ffff000000

def z315 : W := mkw 0xe02c04402fec11f3 0x3e02c04402fec11f 0x101200000ffc00f0 0x7101200000ffc00f

def z316 : W := mkw 0x20046e450c25b9d0 0x220046e450c25b9d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z317 : W := mkw 0x0400000910036000 0x0040000091003600 0xc0c180000003f000 0x0c0c180000003f00

def z318 : W := mkw 0x44201029b2cf70b3 0x244201029b2cf70b 0xd1d58038f3c3f0f2 0xad1d58038f3c3f0f

def z319 : W := mkw 0x002004002aa80000 0x0002004002aa8000 0x000200000ffc0000 0x7000200000ffc000

def z320 : W := mkw 0x8800000930cf0775 0x48800000930cf077 0xb9b7403fffff0ff3 0xfb9b7403fffff0ff

def z321 : W := mkw 0x000000c204100000 0x0000000c20410000 0x0a0a43c70c3c0005 0x50a0a43c70c3c000

def z322 : W := mkw 0x00fc05d26fb80000 0x000fc05d26fb8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z323 : W := mkw 0x0211480400202000 0xa021148040020200 0x0000000000000000 0x0000000000000000

def z324 : W := mkw 0x610000000000d880 0x1610000000000d88 0x404080000000f000 0x0404080000000f00

def z325 : W := mkw 0x00bffee68e300000 0x000bffee68e30000 0x0e0a7fc70c3c000d 0x50e0a7fc70c3c000

def z326 : W := mkw 0x00fd6ec62fb80000 0x000fd6ec62fb8000 0x0e0a7fc70ffc000d 0x70e0a7fc70ffc000

def z327 : W := mkw 0x2215220000008800 0x8221522000000880 0x0000000000000000 0x0000000000000000

def z328 : W := mkw 0xe30000090047fff0 0xfe30000090047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z329 : W := mkw 0xc4205d7dbfef75f3 0x2c4205d7dbfef75f 0xffffffffffffffff 0xffffffffffffffff

def z330 : W := mkw 0x8840015875de0575 0x48840015875de057 0x11160038fffc00f2 0xf11160038fffc00f

def z331 : W := mkw 0xc1fffffeeffa4420 0x1c1fffffeeffa442 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z332 : W := mkw 0xe0000000004011e0 0x1e0000000004011e 0x10100000000000f0 0x010100000000000f

def z333 : W := mkw 0xe31db7fa0f52dfe0 0xde31db7fa0f52dfe 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z334 : W := mkw 0x00ffa7d26fb80000 0x000ffa7d26fb8000 0x020a03c00ffc0004 0x7020a03c00ffc000

def z335 : W := mkw 0x44fc5c6dbfff70b3 0x244fc5c6dbfff70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z336 : W := mkw 0xe0fc04402ff811e0 0x1e0fc04402ff811e 0x101200000ffc00f0 0x7101200000ffc00f

def z337 : W := mkw 0x8100b3780542cd60 0x08100b3780542cd6 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z338 : W := mkw 0x02fffff7efbd2210 0xe02fffff7efbd221 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z339 : W := mkw 0x1f0fffffdf03ee00 0x01f0fffffdf03ee0 0xefefffffffc3ff0f 0xeefefffffffc3ff0

def z340 : W := mkw 0x0000000100050350 0x4000000010005035 0xb0b1000000030ff0 0x0b0b1000000030ff

def z341 : W := mkw 0x004cb7f26f980000 0x0004cb7f26f98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z342 : W := mkw 0x020000010001aa00 0x0020000010001aa0 0xe0e180000003ff00 0x0e0e180000003ff0

def z343 : W := mkw 0x22556fd76dbdbbd0 0xe22556fd76dbdbbd 0xffffffffffffffff 0xffffffffffffffff

def z344 : W := mkw 0x4020000022c80023 0x04020000022c8002 0x0000000003c00000 0x20000000003c0000

def z345 : W := mkw 0xe52cff7c8f62fde2 0x3e52cff7c8f62fde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z346 : W := mkw 0x22156e870835ba90 0xe22156e870835ba9 0x4440bc07003cf009 0x14440bc07003cf00

def z347 : W := mkw 0x5d22dd3dfaef74b3 0x25d22dd3dfaef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z348 : W := mkw 0xc10895380b4254a0 0x1c10895380b4254a 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z349 : W := mkw 0x5f03fbbfd047feb3 0x25f03fbbfd047feb 0xfffdfffff003ffff 0x8fffdfffff003fff

def z350 : W := mkw 0x00357ee6aeb80000 0x000357ee6aeb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z351 : W := mkw 0xe01c04400f7411f0 0xfe01c04400f7411f 0x101200000ffc00f0 0x7101200000ffc00f

def z352 : W := mkw 0x652cfe248a20f882 0x3652cfe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z353 : W := mkw 0x8c4059fff5df6775 0x48c4059fff5df677 0xffffffffffffffff 0xffffffffffffffff

def z354 : W := mkw 0x1efffff7ffb92200 0x01efffff7ffb9220 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z355 : W := mkw 0x1fbfffbfda23ee00 0x01fbfffbfda23ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z356 : W := mkw 0x210ca20000008800 0x1210ca2000000880 0x0000000000000000 0x0000000000000000

def z357 : W := mkw 0x20000000000411d0 0xe20000000000411d 0x10100000000000f0 0x010100000000000f

def z358 : W := mkw 0x0403fbbfd0036000 0x00403fbbfd003600 0xcfcdfffff003f00f 0x8cfcdfffff003f00

def z359 : W := mkw 0xff1fffffdf77fff0 0xfff1fffffdf77fff 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x4c205dbffaef76b3 0x24c205dbffaef76b 0xffffffffffffffff 0xffffffffffffffff

def z361 : W := mkw 0xe14cb7782fdeddf5 0x5e14cb7782fdeddf 0xfefbfff80ffffffe 0x7fefbfff80ffffff

def z362 : W := mkw 0x62157eef0e77fbf0 0xe62157eef0e77fbf 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z363 : W := mkw 0x1f03faa7d001ea00 0x01f03faa7d001ea0 0x4544bc07f000f009 0x84544bc07f000f00

def z364 : W := mkw 0x66357e248a20f882 0xa66357e248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z365 : W := mkw 0x1e036a87d001aa00 0x01e036a87d001aa0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z366 : W := mkw 0x00eadd34eba80000 0x000eadd34eba8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z367 : W := mkw 0x610cb6280a42d8a0 0x1610cb6280a42d8a 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z368 : W := mkw 0x001404400c300000 0x0001404400c30000 0x000200000c3c0000 0x5000200000c3c000

def z369 : W := mkw 0xe50cff7d9f43fde0 0x1e50cff7d9f43fde 0xffffffffffc3ffff 0xeffffffffffc3fff

def z370 : W := mkw 0x00ffffffffff0031 0x000ffffffffff003 0x9f9f7fffffff00ff 0xf9f9f7fffffff00f

def z371 : W := mkw 0x40fc04402ffc10b3 0x240fc04402ffc10b 0x101200000ffc00f0 0x7101200000ffc00f

def z372 : W := mkw 0x44204c05baed30b3 0x244204c05baed30b 0x11160007fffc00f1 0xf11160007fffc00f

def z373 : W := mkw 0x20fffff6efb899c0 0x020fffff6efb899c 0xffffffffffffffff 0xffffffffffffffff

def z374 : W := mkw 0xa84427db7ddf9ff5 0x4a84427db7ddf9ff 0xffffffffffffffff 0xffffffffffffffff

def z375 : W := mkw 0x22016a870005bbd0 0xe22016a870005bbd 0xfef9ffc70003fffd 0x0fef9ffc70003fff

def z376 : W := mkw 0x1b03eb974001ae00 0x01b03eb974001ae0 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z377 : W := mkw 0x0000000020880000 0x0000000002088000 0x0906403ffffc0003 0xf0906403ffffc000

def z378 : W := mkw 0x4100b7380a42dca0 0x04100b7380a42dca 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z379 : W := mkw 0x9f03fbbfd047ef75 0x49f03fbbfd047ef7 0xfffdfffff003ffff 0x8fffdfffff003fff

def z380 : W := mkw 0xe1eeb778efcadde0 0x1e1eeb778efcadde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z381 : W := mkw 0xe84c05db7fdf17f5 0x5e84c05db7fdf17f 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z382 : W := mkw 0xa05404402dfc11f5 0xea05404402dfc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z383 : W := mkw 0x221404410c35bbd0 0xe221404410c35bbd 0xf0f380000c3ffff0 0x5f0f380000c3ffff

def z384 : W := mkw 0x9f4001db75dfef75 0x49f4001db75dfef7 0xfbffc3fffffffff7 0xffbffc3fffffffff

def z385 : W := mkw 0x00aa902082000000 0x000aa90208200000 0x0000000000000000 0x0000000000000000

def z386 : W := mkw 0x88f349dff5ff0775 0x488f349dff5ff077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z387 : W := mkw 0x0201488700012200 0x0020148870001220 0x0000000700000001 0x0000000070000000

def z388 : W := mkw 0x8840011041000404 0x0884001104100040 0x0000000000000000 0x0000000000000000

def z389 : W := mkw 0x00e8000023880000 0x000e800002388000 0x0000000003c00000 0x20000000003c0000

def z390 : W := mkw 0x00205c25aaad3090 0x200205c25aaad309 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z391 : W := mkw 0x00f76ec6ecb80000 0x000f76ec6ecb8000 0x0f0e7fc7fc3c000d 0xd0f0e7fc7fc3c000

def z392 : W := mkw 0x44201428baca50a3 0x044201428baca50a 0xddd7fc38ffc3f0fa 0xeddd7fc38ffc3f0f

def z393 : W := mkw 0x1c020000d0000000 0x01c020000d000000 0x01040000f0000000 0x801040000f000000

def z394 : W := mkw 0xe10cb6600f40d9e0 0x1e10cb6600f40d9e 0x5452bc000fc0f0f8 0x65452bc000fc0f0f

def z395 : W := mkw 0x001dfff60f300000 0x0001dfff60f30000 0x0e0a7fff0ffc000f 0x70e0a7fff0ffc000

def z396 : W := mkw 0xaa156ecf1c77bff5 0xeaa156ecf1c77bff 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z397 : W := mkw 0x010000080002cc00 0x0010000080002cc0 0xe0e180000003ff00 0x0e0e180000003ff0

def z398 : W := mkw 0x4400000930cf70b3 0x24400000930cf70b 0xd9d7c03ffffff0f3 0xfd9d7c03ffffff0f

def z399 : W := mkw 0x1f03fb3cd002ec00 0x01f03fb3cd002ec0 0x4544bc38f000f00a 0x84544bc38f000f00

def z400 : W := mkw 0x4423ffbffaef70b3 0x24423ffbffaef70b 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z401 : W := mkw 0xe10014280a42dde0 0x1e10014280a42dde 0xfcf3fc380fc3fffa 0x6fcf3fc380fc3fff

def z402 : W := mkw 0x3717fe248820f880 0xa3717fe248820f88 0x4440bc000000f008 0x04440bc000000f00

def z403 : W := mkw 0x1e134887d0352210 0xe1e134887d035221 0x01040007f03c0001 0x901040007f03c000

def z404 : W := mkw 0x770ffe248a00f880 0x1770ffe248a00f88 0x4440bc000000f008 0x04440bc000000f00

def z405 : W := mkw 0x8800019b50470775 0x48800019b5047077 0xbbbd43fff0030ff7 0x8bbbd43fff0030ff

def z406 : W := mkw 0x884cb7fb7fdf0775 0x4884cb7fb7fdf077 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z407 : W := mkw 0x0840019b709f0615 0x40840019b709f061 0xabad43fff03f0f07 0x9abad43fff03f0f0

def z408 : W := mkw 0x8840011971cf0435 0x08840011971cf043 0x9997403fffff00f3 0xf9997403fffff00f

def z409 : W := mkw 0xc10cb7780f424420 0x1c10cb7780f42442 0x0e0a7ff80fc0000e 0x60e0a7ff80fc0000

def z410 : W := mkw 0xe5fffffffffffdf3 0x3e5fffffffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z411 : W := mkw 0xe10cb6280a42dde0 0x1e10cb6280a42dde 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z412 : W := mkw 0x1703fbb6c000e800 0x01703fbb6c000e80 0x4f4cfffff000f00f 0x84f4cfffff000f00

def z413 : W := mkw 0x5f23ffbfda23fe82 0x25f23ffbfda23fe8 0xefedfffff003ff0f 0x8efedfffff003ff0

def z414 : W := mkw 0x8940b3fb75dfcf75 0x48940b3fb75dfcf7 0xffffffffffffffff 0xffffffffffffffff

def z415 : W := mkw 0x4420582db2ef6033 0x24420582db2ef603 0x0104003ff3fc0003 0xb0104003ff3fc000

def z416 : W := mkw 0x44201428baee50b3 0x244201428baee50b 0x11160038fffc00f2 0xf11160038fffc00f

def z417 : W := mkw 0x5d229138f2ca4423 0x05d229138f2ca442 0x01040038f3c00002 0xa01040038f3c0000

def z418 : W := mkw 0x1dfffffeffba4400 0x01dfffffeffba440 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z419 : W := mkw 0x00dfa3d265980000 0x000dfa3d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z420 : W := mkw 0x02fffff7efb9aa00 0x002fffff7efb9aa0 0xefefffffffffff0f 0xfefefffffffffff0

def z421 : W := mkw 0x44fffffefffa4023 0x044fffffefffa402 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z422 : W := mkw 0x4420102082004002 0x0442010208200400 0x0000000000000000 0x0000000000000000

def z423 : W := mkw 0x8840011971cf0775 0x48840011971cf077 0xb1b50038f3c30ff2 0xab1b50038f3c30ff

def z424 : W := mkw 0xff03fbbfd043ffe0 0x1ff03fbbfd043ffe 0xfffdfffff003ffff 0x8fffdfffff003fff

def z425 : W := mkw 0x20fffff6efbc11d0 0xe20fffff6efbc11d 0x1f1e7ffffffc00ff 0xf1f1e7ffffffc00f

def z426 : W := mkw 0x0000480500252010 0x2000048050025201 0x00000007003c0001 0x100000007003c000

def z427 : W := mkw 0x00ffff34eba80000 0x000ffff34eba8000 0x05043c38f3c0000a 0xa05043c38f3c0000

def z428 : W := mkw 0xc528dd3dbbef74b3 0x3c528dd3dbbef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z429 : W := mkw 0x0840008b70df0235 0x40840008b70df023 0x9997403fffff00f3 0xf9997403fffff00f

def z430 : W := mkw 0x1dea9138f38a4400 0x01dea9138f38a440 0x01040038f3c00002 0xa01040038f3c0000

def z431 : W := mkw 0x04205c25baad2013 0x204205c25baad201 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z432 : W := mkw 0x201404c30c3513d0 0xe201404c30c3513d 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z433 : W := mkw 0xe00c05580f4215e0 0x1e00c05580f4215e 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z434 : W := mkw 0xff0000091043ffe0 0x1ff0000091043ffe 0xf0f180000003fff0 0x0f0f180000003fff

def z435 : W := mkw 0xe100b3380042dde0 0x1e100b3380042dde 0xfef9fff80003fffe 0x0fef9fff80003fff

def z436 : W := mkw 0xe10001580542dde0 0x1e10001580542dde 0xfafbc3f80fc3fff6 0x6fafbc3f80fc3fff

def z437 : W := mkw 0xe12cb7782feeddf3 0x3e12cb7782feeddf 0xfefbfff80ffffffe 0x7fefbfff80ffffff

def z438 : W := mkw 0x40005c2d0a6770b0 0x240005c2d0a6770b 0xdcd3fc3f0ffff0fb 0x7dcd3fc3f0ffff0f

def z439 : W := mkw 0x804001d265dc0175 0x4804001d265dc017 0x1b1e43fffffc00f7 0xf1b1e43fffffc00f

def z440 : W := mkw 0x1e00000110012200 0x01e0000011001220 0x0000000000000000 0x0000000000000000

def z441 : W := mkw 0x0100913800024400 0x0010091380002440 0x0000003800000002 0x0000000380000000

def z442 : W := mkw 0x22156e050825b890 0xa22156e050825b89 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z443 : W := mkw 0xe1fcb7782ffadde0 0x1e1fcb7782ffadde 0xfefbfff80ffffffe 0x7fefbfff80ffffff

def z444 : W := mkw 0x880000cb14570775 0x4880000cb1457077 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z445 : W := mkw 0x1303a20000008800 0x01303a2000000880 0x0000000000000000 0x0000000000000000

def z446 : W := mkw 0xf70fff7c8f42fde0 0x1f70fff7c8f42fde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z447 : W := mkw 0x1d0291bbd0034600 0x01d0291bbd003460 0xabad43fff0030f07 0x8abad43fff0030f0

def z448 : W := mkw 0x884001da45520764 0x4884001da4552076 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z449 : W := mkw 0xe14cb7fa6fdadde0 0x1e14cb7fa6fdadde 0xffffffffffffffff 0xffffffffffffffff

def z450 : W := mkw 0x0100b2200000c800 0x00100b2200000c80 0x4440bc000000f008 0x04440bc000000f00

def z451 : W := mkw 0x603404402efc11f3 0xe603404402efc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z452 : W := mkw 0x1ef34887f0b92200 0x01ef34887f0b9220 0x01040007f03c0001 0x901040007f03c000

def z453 : W := mkw 0x8800000810420425 0x0880000081042042 0x0000000000000000 0x0000000000000000

def z454 : W := mkw 0x66357ee78e35fbd2 0xe66357ee78e35fbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z455 : W := mkw 0xe94001db75dfdff5 0x5e94001db75dfdff 0xfbffc3fffffffff7 0xffbffc3fffffffff

def z456 : W := mkw 0x402004093aef10b3 0x2402004093aef10b 0x9997403fffff00f3 0xf9997403fffff00f

def z457 : W := mkw 0x5e235caffaef72b3 0x25e235caffaef72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z458 : W := mkw 0x46315cafbaff72b3 0xe46315cafbaff72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z459 : W := mkw 0x00e20000e0880000 0x000e20000e088000 0x01040000f0000000 0x801040000f000000

def z460 : W := mkw 0x20144c450c3531d0 0xe20144c450c3531d 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z461 : W := mkw 0x00bfffb6ca200000 0x000bfffb6ca20000 0x0f0c7ffff000000f 0x80f0c7ffff000000

def z462 : W := mkw 0x40000008004250a0 0x040000008004250a 0xd0d180000003f0f0 0x0d0d180000003f0f

def z463 : W := mkw 0x000000c204100340 0x4000000c20410034 0x222803c000000f04 0x0222803c000000f0

def z464 : W := mkw 0x00ea91f2e7980000 0x000ea91f2e798000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z465 : W := mkw 0x800001db05570770 0x4800001db0557077 0xbabb43ff0fff0ff7 0x7babb43ff0fff0ff

def z466 : W := mkw 0xe10cb7793fcfddf1 0x1e10cb7793fcfddf 0xffffffffffffffff 0xffffffffffffffff

def z467 : W := mkw 0x0008913003000000 0x0000891300300000 0x0000003803c00002 0x20000003803c0000

def z468 : W := mkw 0x8040015825de0575 0x48040015825de057 0xbabb43f80fff0ff6 0x7babb43f80fff0ff

def z469 : W := mkw 0x1f23fbbff0afee13 0x21f23fbbff0afee1 0xefedfffff03fff0f 0x9efedfffff03fff0

def z470 : W := mkw 0x8840004935df0775 0x48840004935df077 0xb0b300000fff0ff0 0x7b0b300000fff0ff

def z471 : W := mkw 0x44605dffffff70b3 0x244605dffffff70b 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z472 : W := mkw 0xe00c26400f4099e0 0x1e00c26400f4099e 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z473 : W := mkw 0xe30cb7790f47fff0 0xfe30cb7790f47fff 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z474 : W := mkw 0xaaffffffffffbff5 0xeaaffffffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z475 : W := mkw 0x44ffffffffff70b3 0x244ffffffffff70b 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z476 : W := mkw 0x0103fbbec002cc00 0x00103fbbec002cc0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z477 : W := mkw 0x66357e2dbaeff8b3 0xa66357e2dbaeff8b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z478 : W := mkw 0x22357ee7aebdbbd0 0xe22357ee7aebdbbd 0xffffffffffffffff 0xffffffffffffffff

def z479 : W := mkw 0x1703fa2d9003e800 0x01703fa2d9003e80 0xcdc5fc3ff003f00b 0x8cdc5fc3ff003f00

def z480 : W := mkw 0x1e03fbb7d0012200 0x01e03fbb7d001220 0x0f0c7ffff000000f 0x80f0c7ffff000000

def z481 : W := mkw 0x884001d265dc0775 0x4884001d265dc077 0x323a03c00ffc0ff4 0x7323a03c00ffc0ff

def z482 : W := mkw 0x01fffffeefbacc00 0x001fffffeefbacc0 0xefefffffffffff0f 0xfefefffffffffff0

def z483 : W := mkw 0x221dfff70f35bbd0 0xe221dfff70f35bbd 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z484 : W := mkw 0x00ebfbb6e3880000 0x000ebfbb6e388000 0x0f0c7ffff3c0000f 0xa0f0c7ffff3c0000

def z485 : W := mkw 0x02156ec70c31aa00 0x002156ec70c31aa0 0xeeebffc70c3fff0d 0x5eeebffc70c3fff0

def z486 : W := mkw 0x0301fbbf0003ee00 0x00301fbbf0003ee0 0xeee9ffff0003ff0f 0x0eee9ffff0003ff0

def z487 : W := mkw 0x000c04400f000000 0x0000c04400f00000 0x000200000fc00000 0x6000200000fc0000

def z488 : W := mkw 0x8840019b71df0635 0x48840019b71df063 0x0104003ff3fc0003 0xb0104003ff3fc000

def z489 : W := mkw 0x40000000004410b3 0x240000000004410b 0x10100000000000f0 0x010100000000000f

def z490 : W := mkw 0xe0fffff6eff811e0 0x1e0fffff6eff811e 0x1f1e7ffffffc00ff 0xf1f1e7ffffffc00f

def z491 : W := mkw 0x00eeb770ef880000 0x000eeb770ef88000 0x0f0e7ff8ffc0000e 0xe0f0e7ff8ffc0000

def z492 : W := mkw 0x1d00000810024400 0x01d0000081002440 0x0000000000000000 0x0000000000000000

def z493 : W := mkw 0x0000004004000140 0x0000000400400014 0xbabb43c00c030ff4 0x4babb43c00c030ff

def z494 : W := mkw 0xa2156fdf0d77bff0 0xea2156fdf0d77bff 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z495 : W := mkw 0xe3ffffffeffffff0 0xfe3ffffffeffffff 0xffffffffffffffff 0xffffffffffffffff

def z496 : W := mkw 0x000ca35005000000 0x0000ca3500500000 0x020803c000000004 0x0020803c00000000

def z497 : W := mkw 0xdd0a9138d3424420 0x1dd0a9138d342442 0x01040038f3c00002 0xa01040038f3c0000

def z498 : W := mkw 0xc5289138b3ca4423 0x1c5289138b3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z499 : W := mkw 0x0000000800420020 0x0000000080042002 0x989340380fc300f2 0x6989340380fc300f

def z500 : W := mkw 0x610cb7380a02dc80 0x1610cb7380a02dc8 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z501 : W := mkw 0x88dfa3db75df0775 0x488dfa3db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z502 : W := mkw 0x8a416bdf75dfaf75 0x48a416bdf75dfaf7 0xffffffffffffffff 0xffffffffffffffff

def z503 : W := mkw 0x00fc5c64afb80000 0x000fc5c64afb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z504 : W := mkw 0x80fc04402ffc0175 0x480fc04402ffc017 0x101200000ffc00f0 0x7101200000ffc00f

def z505 : W := mkw 0x0420480480202002 0x2042048048020200 0x0000000000000000 0x0000000000000000

def z506 : W := mkw 0x00b3480480200000 0x000b348048020000 0x0000000000000000 0x0000000000000000

def z507 : W := mkw 0x02114c8708353290 0xe02114c870835329 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z508 : W := mkw 0xe1bfff7c8f62dde0 0x1e1bfff7c8f62dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z509 : W := mkw 0xe10ffffecf42dde0 0x1e10ffffecf42dde 0xffffffffffc3ffff 0xeffffffffffc3fff

def z510 : W := mkw 0x1b00000000008e00 0x01b00000000008e0 0x2020000000000f00 0x02020000000000f0

def z511 : W := mkw 0x600c04000a001080 0x1600c04000a00108 0x0000000000000000 0x0000000000000000

def z512 : W := mkw 0x08fffff7ffbd0215 0x408fffff7ffbd021 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z513 : W := mkw 0x00bc04000a200000 0x000bc04000a20000 0x0000000000000000 0x0000000000000000

def z514 : W := mkw 0x88dfa3d245100744 0x488dfa3d24510074 0x222803c000000f04 0x0222803c000000f0

def z515 : W := mkw 0x00029130c0000000 0x000029130c000000 0x01040038f0000002 0x801040038f000000

def z516 : W := mkw 0xe10891380342dde0 0x1e10891380342dde 0xf0f1803803c3fff2 0x2f0f1803803c3fff

def z517 : W := mkw 0xc86005db7fff17f7 0x6c86005db7fff17f 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z518 : W := mkw 0x0040011061880000 0x0004001106188000 0x01040038f3c00002 0xa01040038f3c0000

def z519 : W := mkw 0x00fffff7efbd3090 0x200fffff7efbd309 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z520 : W := mkw 0xe52cb778bfcadde3 0x1e52cb778bfcadde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z521 : W := mkw 0x0023ffb6eaa80000 0x00023ffb6eaa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z522 : W := mkw 0xa00c004005000140 0x1a00c00400500014 0x0000000000000000 0x0000000000000000

def z523 : W := mkw 0x9f43fbbff1cbee25 0x09f43fbbff1cbee2 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z524 : W := mkw 0xe50cb7791f47fdf3 0x3e50cb7791f47fdf 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z525 : W := mkw 0x1f00b3391003ee00 0x01f00b3391003ee0 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z526 : W := mkw 0x0000102800024000 0x0000010280002400 0xccc1fc380003f00a 0x0ccc1fc380003f00

def z527 : W := mkw 0x44205cefbeff73f3 0x644205cefbeff73f 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0x44205c25baad7093 0x244205c25baad709 0x4544bc07f03cf009 0x94544bc07f03cf00

def z529 : W := mkw 0x3f156ecf1c37ffd0 0xe3f156ecf1c37ffd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z530 : W := mkw 0x22004c050825bbd0 0xe22004c050825bbd 0xfcf3fc070c3ffff9 0x5fcf3fc070c3ffff

def z531 : W := mkw 0x884001d345150754 0x4884001d34515075 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z532 : W := mkw 0xeb5dffff7ffffff5 0xfeb5dffff7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z533 : W := mkw 0x7f0fffbfda03fe80 0x17f0fffbfda03fe8 0xefedfffff003ff0f 0x8efedfffff003ff0

def z534 : W := mkw 0x00034886c0000000 0x000034886c000000 0x01040007f0000001 0x801040007f000000

def z535 : W := mkw 0x221526c20c349bd0 0xe221526c20c349bd 0x323a03c00c3c0ff4 0x5323a03c00c3c0ff

def z536 : W := mkw 0x1f03fbbff0cfee31 0x01f03fbbff0cfee3 0xffffffffffffffff 0xffffffffffffffff

def z537 : W := mkw 0x0000015005000000 0x0000001500500000 0x0a0a43f80fc00006 0x60a0a43f80fc0000

def z538 : W := mkw 0x20156ec60c3099c0 0x020156ec60c3099c 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z539 : W := mkw 0x2315ffff0c37ffd0 0xe2315ffff0c37ffd 0xfefbffff0c3fffff 0x5fefbffff0c3ffff

def z540 : W := mkw 0xee757ffffffffff7 0xeee757ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z541 : W := mkw 0x1febfbbff38bee00 0x01febfbbff38bee0 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z542 : W := mkw 0x4420582db2cb6023 0x04420582db2cb602 0xcdc5fc3ff3c3f00b 0xacdc5fc3ff3c3f00

def z543 : W := mkw 0x0000011800020400 0x0000001180002040 0xaaa943f800030f06 0x0aaa943f800030f0

def z544 : W := mkw 0x00bfff748f200000 0x000bfff748f20000 0x0e0a7ff80fc0000e 0x60e0a7ff80fc0000

def z545 : W := mkw 0x220426410c05bbd0 0xe220426410c05bbd 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z546 : W := mkw 0x08ffffffffbb0600 0x008ffffffffbb060 0xafaf7fffffff0f0f 0xfafaf7fffffff0f0

def z547 : W := mkw 0x9d429138f1ca4425 0x09d429138f1ca442 0x01040038f3c00002 0xa01040038f3c0000

def z548 : W := mkw 0xbf0ffbffd503ef40 0x1bf0ffbffd503ef4 0xefedfffff003ff0f 0x8efedfffff003ff0

def z549 : W := mkw 0xdf63fffffffffff7 0x6df63fffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z550 : W := mkw 0x3f0000091007ffd0 0xe3f0000091007ffd 0xf0f180000003fff0 0x0f0f180000003fff

def z551 : W := mkw 0x0000040008001080 0x0000004000800108 0xdcd3fc000c03f0f8 0x4dcd3fc000c03f0f

def z552 : W := mkw 0x64247e6dbeeff9f3 0x264247e6dbeeff9f 0xffffffffffffffff 0xffffffffffffffff

def z553 : W := mkw 0x22156ac70435ab50 0xe22156ac70435ab5 0x222803c7003c0f05 0x1222803c7003c0f0

def z554 : W := mkw 0x400014293acf50b1 0x0400014293acf50b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z555 : W := mkw 0x0000019240000000 0x0000001924000000 0x0b0c43fff0000007 0x80b0c43fff000000

def z556 : W := mkw 0x88fc05db7fff0775 0x488fc05db7fff077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z557 : W := mkw 0x2104b7780c02ddc0 0x02104b7780c02ddc 0xfefbfff80c03fffe 0x4fefbfff80c03fff

def z558 : W := mkw 0x0000000910030000 0x0000000091003000 0x8985403ff0030003 0x88985403ff003000

def z559 : W := mkw 0x8040004005100144 0x4804000400510014 0x0000000000000000 0x0000000000000000

def z560 : W := mkw 0x5f0000091047feb3 0x25f0000091047feb 0xf0f180000003fff0 0x0f0f180000003fff

def z561 : W := mkw 0x0800019240000600 0x0080001924000060 0x222803c000000f04 0x0222803c000000f0

def z562 : W := mkw 0x44eadd3dfbef70b3 0x244eadd3dfbef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z563 : W := mkw 0x652cfe2dbaeff8b3 0x3652cfe2dbaeff8b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z564 : W := mkw 0x22156e440c34b9d0 0xe22156e440c34b9d 0x5452bc000c3cf0f8 0x55452bc000c3cf0f

def z565 : W := mkw 0x00dfefd64d300000 0x000dfefd64d30000 0x0e0a7fc70c3c000d 0x50e0a7fc70c3c000

def z566 : W := mkw 0x8000004005400160 0x0800000400540016 0x101200000fc000f0 0x6101200000fc000f

def z567 : W := mkw 0x9f03fbffd543ef60 0x09f03fbffd543ef6 0xffffffffffc3ffff 0xeffffffffffc3fff

def z568 : W := mkw 0xe00cb7700f4011e0 0x1e00cb7700f4011e 0x1e1a7ff80fc000fe 0x61e1a7ff80fc000f

def z569 : W := mkw 0x084001d3759d0215 0x4084001d3759d021 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z570 : W := mkw 0xa85405db7dff17f5 0xea85405db7dff17f 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z571 : W := mkw 0x402004000a201082 0x2402004000a20108 0x0000000000000000 0x0000000000000000

def z572 : W := mkw 0x804000c325dd0375 0x4804000c325dd037 0xbabb43c70fff0ff5 0x7babb43c70fff0ff

def z573 : W := mkw 0xe11dfffe0f72dde0 0x1e11dfffe0f72dde 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z574 : W := mkw 0x1f03eb97d001ae00 0x01f03eb97d001ae0 0x232c03c7f0000f05 0x8232c03c7f0000f0

def z575 : W := mkw 0x00d3008240100000 0x000d300824010000 0x0000000000000000 0x0000000000000000

def z576 : W := mkw 0x8040000021c80025 0x08040000021c8002 0x0000000003c00000 0x20000000003c0000

def z577 : W := mkw 0x8040004935df0175 0x48040004935df017 0x9997403fffff00f3 0xf9997403fffff00f

def z578 : W := mkw 0x000ffff6cf000000 0x0000ffff6cf00000 0x0f0e7fffffc0000f 0xe0f0e7fffffc0000

def z579 : W := mkw 0xed6cfffffffffff7 0x7ed6cfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0x44f35caffaff70b3 0x244f35caffaff70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z581 : W := mkw 0xe94cb7787fcadde5 0x1e94cb7787fcadde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z582 : W := mkw 0x084000c3749d0355 0x4084000c3749d035 0xbbbf43c7fc3f0ff5 0xdbbbf43c7fc3f0ff

def z583 : W := mkw 0x9fffffffffffef75 0x49fffffffffffef7 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x0000000020cc0031 0x00000000020cc003 0x101200000ffc00f0 0x7101200000ffc00f

def z585 : W := mkw 0xe10cb3780742cd60 0x1e10cb3780742cd6 0x222803f803c00f06 0x2222803f803c00f0

def z586 : W := mkw 0x8000015935cf0571 0x08000015935cf057 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z587 : W := mkw 0x88ea91fbf7df0775 0x488ea91fbf7df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z588 : W := mkw 0x00156ec70c353090 0x200156ec70c35309 0xdedbffc70c3ff0fd 0x5dedbffc70c3ff0f

def z589 : W := mkw 0x1e03499fd0032600 0x01e03499fd003260 0xabad43fff0030f07 0x8abad43fff0030f0

def z590 : W := mkw 0x02016a040000a800 0x002016a040000a80 0x4440bc000000f008 0x04440bc000000f00

def z591 : W := mkw 0xff2fffffffeffff3 0x3ff2fffffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z592 : W := mkw 0x0c0059bfd0036600 0x00c0059bfd003660 0xefedfffff003ff0f 0x8efedfffff003ff0

def z593 : W := mkw 0x44004c0d186770b3 0x244004c0d186770b 0xdcd3fc070c3ff0f9 0x5dcd3fc070c3ff0f

def z594 : W := mkw 0x884000c375dd0375 0x4884000c375dd037 0x11160007fffc00f1 0xf11160007fffc00f

def z595 : W := mkw 0x0a51488770bd2215 0xe0a51488770bd221 0x01040007f03c0001 0x901040007f03c000

def z596 : W := mkw 0x2004260008009880 0x0200426000800988 0x4440bc000000f008 0x04440bc000000f00

def z597 : W := mkw 0xc84015fb7fdf57f5 0x4c84015fb7fdf57f 0xffffffffffffffff 0xffffffffffffffff

def z598 : W := mkw 0xa94ca3db75df8f75 0x5a94ca3db75df8f7 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z599 : W := mkw 0xbf57fffffdfffff5 0xebf57fffffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z600 : W := mkw 0x221522c304158b50 0xc221522c304158b5 0xbabb43c70c3f0ff5 0x5babb43c70c3f0ff

def z601 : W := mkw 0x88ea9138f3ca0425 0x088ea9138f3ca042 0x01040038f3c00002 0xa01040038f3c0000

def z602 : W := mkw 0x88404ddf7dff37f5 0x688404ddf7dff37f 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x88fffffefffa0425 0x088fffffefffa042 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z604 : W := mkw 0x084001db759b0600 0x0084001db759b060 0xabaf43ffffff0f07 0xfabaf43ffffff0f0

def z605 : W := mkw 0xfffffffffffbffe0 0x1fffffffffffbffe 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0x2a156fdf5c37bfd0 0xe2a156fdf5c37bfd 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z607 : W := mkw 0x00fe9570efb80000 0x000fe9570efb8000 0x01060038fffc0002 0xf01060038fffc000

def z608 : W := mkw 0x3b17efd74c35bfd0 0xe3b17efd74c35bfd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z609 : W := mkw 0x20156ec60c3411d0 0xe20156ec60c3411d 0x1e1a7fc70c3c00fd 0x51e1a7fc70c3c00f

def z610 : W := mkw 0x08f34887f0bd0215 0x408f34887f0bd021 0x01040007f03c0001 0x901040007f03c000

def z611 : W := mkw 0x1f03fbb6c000ee00 0x01f03fbb6c000ee0 0x6668bfc00000ff0c 0x06668bfc00000ff0

def z612 : W := mkw 0x9f43fbffd513ef44 0x49f43fbffd513ef4 0xefedfffff003ff0f 0x8efedfffff003ff0

def z613 : W := mkw 0x884001da75da0425 0x0884001da75da042 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z614 : W := mkw 0x22154cc70c3533d0 0xe22154cc70c3533d 0x101200070c3c00f1 0x5101200070c3c00f

def z615 : W := mkw 0x00dfb7f24f100000 0x000dfb7f24f10000 0x0e0a7ff80fc0000e 0x60e0a7ff80fc0000

def z616 : W := mkw 0xe42c5c6dbfef71f3 0x3e42c5c6dbfef71f 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z617 : W := mkw 0x00ff4cc6efb80000 0x000ff4cc6efb8000 0x01060007fffc0001 0xf01060007fffc000

def z618 : W := mkw 0x0420582db0af6013 0x20420582db0af601 0xcdc5fc3ff03ff00b 0x9cdc5fc3ff03ff00

def z619 : W := mkw 0xe10cb7380b42dca0 0x1e10cb7380b42dca 0x4440bc3803c0f00a 0x24440bc3803c0f00

def z620 : W := mkw 0x631dfe240a20f880 0xb631dfe240a20f88 0x4440bc000000f008 0x04440bc000000f00

def z621 : W := mkw 0x220000000000b880 0xa220000000000b88 0x404080000000f000 0x0404080000000f00

def z622 : W := mkw 0x1603480480002000 0x0160348048000200 0x0000000000000000 0x0000000000000000

def z623 : W := mkw 0x4108902002004000 0x1410890200200400 0x0000000000000000 0x0000000000000000

def z624 : W := mkw 0x0800000910030600 0x0080000091003060 0xa0a1000000030f00 0x0a0a1000000030f0

def z625 : W := mkw 0xa31defd70d35bfd0 0xfa31defd70d35bfd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z626 : W := mkw 0x00ffebd6e5b80000 0x000ffebd6e5b8000 0x030c03c7f03c0005 0x9030c03c7f03c000

def z627 : W := mkw 0x8840008b70df0775 0x48840008b70df077 0xb1b50007f03f0ff1 0x9b1b50007f03f0ff

def z628 : W := mkw 0x1502902080004000 0x0150290208000400 0x0000000000000000 0x0000000000000000

def z629 : W := mkw 0xaa5523db75df8f75 0xcaa5523db75df8f7 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z630 : W := mkw 0x884001da75da0765 0x4884001da75da076 0x232c03f8f3c00f06 0xa232c03f8f3c00f0

def z631 : W := mkw 0x26356ec7bcbdbbd3 0xe26356ec7bcbdbbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z632 : W := mkw 0x0000004004140150 0x4000000400414015 0x101200000c3c00f0 0x5101200000c3c00f

def z633 : W := mkw 0xa10cb3780502cd40 0x1a10cb3780502cd4 0xeee9fff80003ff0e 0x0eee9fff80003ff0

def z634 : W := mkw 0x5f03ffbfda43fea0 0x05f03ffbfda43fea 0xffffffffffc3ffff 0xeffffffffffc3fff

def z635 : W := mkw 0x44205c2cbaea4023 0x044205c2cbaea402 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z636 : W := mkw 0x0840000070880005 0x0084000007088000 0x01040000f0000000 0x801040000f000000

def z637 : W := mkw 0x40fffffeeffa50a0 0x040fffffeeffa50a 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z638 : W := mkw 0x4520ff3dbaeffcb3 0x24520ff3dbaeffcb 0xffffffffffffffff 0xffffffffffffffff

def z639 : W := mkw 0x04fffff7ffbd2013 0x204fffff7ffbd201 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z640 : W := mkw 0x1f03b3bad002ce00 0x01f03b3bad002ce0 0x232c03f8f0000f06 0x8232c03f8f0000f0

def z641 : W := mkw 0xe73dffffbffffff3 0xfe73dffffbffffff 0xffffffffffffffff 0xffffffffffffffff

def z642 : W := mkw 0xcc605d3dfbef74b7 0x2cc605d3dfbef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z643 : W := mkw 0x2004224004008940 0x0200422400400894 0x222803c000000f04 0x0222803c000000f0

def z644 : W := mkw 0x00000001308d0011 0x000000001308d001 0x01040007f03c0001 0x901040007f03c000

def z645 : W := mkw 0x00400000209c0015 0x400400000209c001 0x00000000003c0000 0x100000000003c000

def z646 : W := mkw 0xe10cb7700f00ddc0 0x1e10cb7700f00ddc 0x6668bfc00000ff0c 0x06668bfc00000ff0

def z647 : W := mkw 0x221148870035bbd0 0xe221148870035bbd 0xf0f18007003ffff1 0x1f0f18007003ffff

def z648 : W := mkw 0x0003fa2480000000 0x00003fa248000000 0x04003c0000000008 0x004003c000000000

def z649 : W := mkw 0x1f17ffffdc33ee00 0x01f17ffffdc33ee0 0xefeffffffc3fff0f 0xdefeffffffc3fff0

def z650 : W := mkw 0x8000000000440175 0x4800000000044017 0x10100000000000f0 0x010100000000000f

def z651 : W := mkw 0x44205c2cbaea70a3 0x244205c2cbaea70a 0x4544bc38f3c0f00a 0xa4544bc38f3c0f00

def z652 : W := mkw 0x04005c2d98277090 0x204005c2d9827709 0xddd7fc3ffc3ff0fb 0xdddd7fc3ffc3ff0f

def z653 : W := mkw 0x0400102890024000 0x0040010289002400 0x01040038f0000002 0x801040038f000000

def z654 : W := mkw 0x0100a31000008c00 0x00100a31000008c0 0x222803c000000f04 0x0222803c000000f0

def z655 : W := mkw 0x04204c05b8ad3093 0x204204c05b8ad309 0xddd7fc07fc3ff0f9 0xdddd7fc07fc3ff0f

def z656 : W := mkw 0x7f37fffffefffff3 0xe7f37fffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z657 : W := mkw 0x400004000a4010a0 0x0400004000a4010a 0x101200000fc000f0 0x6101200000fc000f

def z658 : W := mkw 0x0211008200100200 0xc021100820010020 0x0000000000000000 0x0000000000000000

def z659 : W := mkw 0x000cb6200a000000 0x0000cb6200a00000 0x04003c0000000008 0x004003c000000000

def z660 : W := mkw 0x0000040008241090 0x2000004000824109 0x101200000c3c00f0 0x5101200000c3c00f

def z661 : W := mkw 0x1fdffbffd513ee00 0x01fdffbffd513ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z662 : W := mkw 0x22156ec60c308b40 0xc22156ec60c308b4 0x2e2a7fc70c3c0f0d 0x52e2a7fc70c3c0f0

def z663 : W := mkw 0x1f03ffbfd827fe90 0x21f03ffbfd827fe9 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z664 : W := mkw 0x00004c0408203080 0x200004c040820308 0x4440bc000000f008 0x04440bc000000f00

def z665 : W := mkw 0x0840008240100204 0x4084000824010020 0x0000000000000000 0x0000000000000000

def z666 : W := mkw 0x66205c2dbaeffbf3 0xe66205c2dbaeffbf 0xfdf7fc3ffffffffb 0xffdf7fc3ffffffff

def z667 : W := mkw 0xff4fffffffdffff5 0x5ff4fffffffdffff 0xffffffffffffffff 0xffffffffffffffff

def z668 : W := mkw 0x00ffb3f2e7980000 0x000ffb3f2e798000 0x030c03f8f3c00006 0xa030c03f8f3c0000

def z669 : W := mkw 0x3717fee78c35fbd0 0xe3717fee78c35fbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z670 : W := mkw 0x00016a8600000000 0x000016a860000000 0x0e087fc70000000d 0x00e087fc70000000

def z671 : W := mkw 0xa10ca35805428d60 0x1a10ca35805428d6 0xbabb43f80fc30ff6 0x6babb43f80fc30ff

def z672 : W := mkw 0x4400582d904770b3 0x24400582d904770b 0xddd5fc3ff003f0fb 0x8ddd5fc3ff003f0f

def z673 : W := mkw 0xe1dfb7fa4f52dde0 0x1e1dfb7fa4f52dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z674 : W := mkw 0x0003a39240000000 0x00003a3924000000 0x020803c000000004 0x0020803c00000000

def z675 : W := mkw 0x1d03fbbed0024400 0x01d03fbbed002440 0x0f0c7ffff000000f 0x80f0c7ffff000000

def z676 : W := mkw 0x02116a870035aa10 0xe02116a870035aa1 0xeee9ffc7003fff0d 0x1eee9ffc7003fff0

def z677 : W := mkw 0x884001db55130744 0x4884001db5513074 0xabad43fff0030f07 0x8abad43fff0030f0

def z678 : W := mkw 0xe10c95780f4255e0 0x1e10c95780f4255e 0x101200380fc000f2 0x6101200380fc000f

def z679 : W := mkw 0x1f016a8f1003ee00 0x01f016a8f1003ee0 0xeee9ffc70003ff0d 0x0eee9ffc70003ff0

def z680 : W := mkw 0x64345c6dbeff71f3 0xe64345c6dbeff71f 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z681 : W := mkw 0x1f00582d9003ee00 0x01f00582d9003ee0 0xede5fc3ff003ff0b 0x8ede5fc3ff003ff0

def z682 : W := mkw 0x880001db55430760 0x0880001db5543076 0xbbbf43ffffc30ff7 0xebbbf43ffffc30ff

def z683 : W := mkw 0x4000102802424020 0x0400010280242402 0x0000003803c00002 0x20000003803c0000

def z684 : W := mkw 0x8a5149df75ff2775 0xe8a5149df75ff277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z685 : W := mkw 0x8000015005000540 0x0800001500500054 0x222803c000000f04 0x0222803c000000f0

def z686 : W := mkw 0xe94cb7fa4f52dfe4 0x5e94cb7fa4f52dfe 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z687 : W := mkw 0x44005c2d9a4370a0 0x044005c2d9a4370a 0xddd7fc3fffc3f0fb 0xeddd7fc3fffc3f0f

def z688 : W := mkw 0x0000008300150210 0x4000000830015021 0x00000007003c0001 0x100000007003c000

def z689 : W := mkw 0x8840015875ca0565 0x08840015875ca056 0xbbbf43f8ffc30ff6 0xebbbf43f8ffc30ff

def z690 : W := mkw 0x9d4291fbf5df4775 0x49d4291fbf5df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z691 : W := mkw 0x8840019b71cb0625 0x08840019b71cb062 0xabad43fff3c30f07 0xaabad43fff3c30f0

def z692 : W := mkw 0xe10cff7d0f67fdf0 0x3e10cff7d0f67fdf 0xfefbffff0fffffff 0x7fefbffff0ffffff

def z693 : W := mkw 0x1b03fbb6c0008e00 0x01b03fbb6c0008e0 0x2f2c7ffff0000f0f 0x82f2c7ffff0000f0

def z694 : W := mkw 0x00156ec70c350350 0x400156ec70c35035 0xbebb7fc70c3f0ffd 0x5bebb7fc70c3f0ff

def z695 : W := mkw 0x8108811001000400 0x1810881100100040 0x0000000000000000 0x0000000000000000

def z696 : W := mkw 0x3b17a3d244108f40 0xc3b17a3d244108f4 0x222803c000000f04 0x0222803c000000f0

def z697 : W := mkw 0xe00c14680f4251e0 0x1e00c14680f4251e 0xdcd3fc380fc3f0fa 0x6dcd3fc380fc3f0f

def z698 : W := mkw 0x0000008300010200 0x0000000830001020 0xaaa943c700030f05 0x0aaa943c700030f0

def z699 : W := mkw 0xe21d6ec70f75bbf0 0xfe21d6ec70f75bbf 0xfefbffc70ffffffd 0x7fefbffc70ffffff

def z700 : W := mkw 0x22f76ec7ecbdbbd0 0xe22f76ec7ecbdbbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z701 : W := mkw 0xff0cb7791f43ffe0 0x1ff0cb7791f43ffe 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z702 : W := mkw 0xc008000003400020 0x1c00800000340002 0x0000000003c00000 0x20000000003c0000

def z703 : W := mkw 0x1bdfa3d245108e00 0x01bdfa3d245108e0 0x222803c000000f04 0x0222803c000000f0

def z704 : W := mkw 0x884001d3759d0755 0x4884001d3759d075 0x232c03c7f03c0f05 0x9232c03c7f03c0f0

def z705 : W := mkw 0x04f34887f0bd2013 0x204f34887f0bd201 0x01040007f03c0001 0x901040007f03c000

def z706 : W := mkw 0x22dfefd74d35bbd0 0xe22dfefd74d35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z707 : W := mkw 0xc10895780f4255e0 0x1c10895780f4255e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z708 : W := mkw 0x00315ca6aab80000 0x000315ca6aab8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z709 : W := mkw 0x3f0ffbbfd003ee00 0x13f0ffbbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z710 : W := mkw 0xa52ceb55b5adad53 0x3a52ceb55b5adad5 0x232c03c7f03c0f05 0x9232c03c7f03c0f0

def z711 : W := mkw 0x88bffe2d9a670775 0x488bffe2d9a67077 0xb4b13c0000030ff8 0x0b4b13c0000030ff

def z712 : W := mkw 0xe0fc04402ffc11f5 0x5e0fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z713 : W := mkw 0x00f3fbf6e5b80000 0x000f3fbf6e5b8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z714 : W := mkw 0x00b35c24aaa80000 0x000b35c24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z715 : W := mkw 0x0020ff34aaa80000 0x00020ff34aaa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z716 : W := mkw 0x003dfff6afb80000 0x0003dfff6afb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z717 : W := mkw 0xe10000091047ddf1 0x1e10000091047ddf 0xf0f180000003fff0 0x0f0f180000003fff

def z718 : W := mkw 0x1d02b3bbd003ce00 0x01d02b3bbd003ce0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z719 : W := mkw 0x00ead934e3a80000 0x000ead934e3a8000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z720 : W := mkw 0xe1bcb7780f62dde0 0x1e1bcb7780f62dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z721 : W := mkw 0x26156ec79c35bbd0 0xe26156ec79c35bbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z722 : W := mkw 0x4400000910474033 0x0440000091047403 0x90910000000300f0 0x090910000000300f

def z723 : W := mkw 0xa9fffff6efb88f44 0x5a9fffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z724 : W := mkw 0x2a156ec71c35bbd5 0xe2a156ec71c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z725 : W := mkw 0xa84423d245108f44 0x4a84423d245108f4 0x222803c000000f04 0x0222803c000000f0

def z726 : W := mkw 0xc319d9bf03776630 0xfc319d9bf0377663 0x0000003f03fc0003 0x30000003f03fc000

def z727 : W := mkw 0xe1dcb7780f52dde0 0x1e1dcb7780f52dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z728 : W := mkw 0x40205c2caaee50b3 0x240205c2caaee50b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z729 : W := mkw 0x0000000910470371 0x4000000091047037 0xb0b1000000030ff0 0x0b0b1000000030ff

def z730 : W := mkw 0x02017aa78001aa00 0x002017aa78001aa0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z731 : W := mkw 0x44dfa3db555770b3 0x244dfa3db555770b 0xd2d983c00003f0f4 0x0d2d983c00003f0f

def z732 : W := mkw 0xc00cb7780f4255e0 0x0c00cb7780f4255e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z733 : W := mkw 0x00ff5ce6efb80000 0x000ff5ce6efb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z734 : W := mkw 0x000000c224980000 0x0000000c22498000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z735 : W := mkw 0x22156ec60c309bc0 0xc22156ec60c309bc 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z736 : W := mkw 0x8800000910470435 0x0880000091047043 0x90910000000300f0 0x090910000000300f

def z737 : W := mkw 0x1e0359bfd0036600 0x01e0359bfd003660 0xefedfffff003ff0f 0x8efedfffff003ff0

def z738 : W := mkw 0x57bffe248a20f882 0x257bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z739 : W := mkw 0x22357e24aaa8b880 0xa22357e24aaa8b88 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z740 : W := mkw 0xdd629138f3ca4427 0x0dd629138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z741 : W := mkw 0x880001db75cf0771 0x0880001db75cf077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z742 : W := mkw 0x02156ec70c35ba90 0x202156ec70c35ba9 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z743 : W := mkw 0xe02c04402fe811e0 0x1e02c04402fe811e 0x101200000ffc00f0 0x7101200000ffc00f

def z744 : W := mkw 0x88000009104737f5 0x688000009104737f 0xf0f180000003fff0 0x0f0f180000003fff

def z745 : W := mkw 0x02fffff6efb82000 0xa02fffff6efb8200 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z746 : W := mkw 0x880000cb34df0775 0x4880000cb34df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z747 : W := mkw 0x1f03fbbfd007ee10 0x01f03fbbfd007ee1 0xfffffffffc3fffff 0xdfffffffffc3ffff

def z748 : W := mkw 0x201404402cfc11f1 0xe201404402cfc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z749 : W := mkw 0x00fffff6efb88800 0x000fffff6efb8880 0xefefffffffffff0f 0xfefefffffffffff0

def z750 : W := mkw 0xe10ca7500f409de0 0x1e10ca7500f409de 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z751 : W := mkw 0x00fbfbb6e3b80000 0x000fbfbb6e3b8000 0x0f0c7ffff3fc000f 0xb0f0c7ffff3fc000

def z752 : W := mkw 0xf30fb7780f42dde0 0x1f30fb7780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z753 : W := mkw 0x00205c2dbaef30b1 0x200205c2dbaef30b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z754 : W := mkw 0x1fd3fbbfd013ee00 0x01fd3fbbfd013ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z755 : W := mkw 0x00e201d2e5980000 0x000e201d2e598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z756 : W := mkw 0x60fc04402ffc11f3 0xe60fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z757 : W := mkw 0x5b23a7926aec9eb3 0x25b23a7926aec9eb 0x323a03c00ffc0ff4 0x7323a03c00ffc0ff

def z758 : W := mkw 0x1f13fbbfd033ee00 0x01f13fbbfd033ee0 0xefedfffff03fff0f 0x9efedfffff03fff0

def z759 : W := mkw 0xa3fffff6efb88f40 0xda3fffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z760 : W := mkw 0x8940913871ca4425 0x08940913871ca442 0x01040038f3c00002 0xa01040038f3c0000

def z761 : W := mkw 0xc04004402fdc11f5 0x4c04004402fdc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z762 : W := mkw 0xe19fb7780f42dde0 0x1e19fb7780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z763 : W := mkw 0xe10c26480f42dde0 0x1e10c26480f42dde 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z764 : W := mkw 0x26156ec71c35bbd3 0xe26156ec71c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z765 : W := mkw 0x0057fff6edb80000 0x00057fff6edb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z766 : W := mkw 0x205404402cbc11d5 0xe205404402cbc11d 0x101200000c3c00f0 0x5101200000c3c00f

def z767 : W := mkw 0xe94cb7784f42dde4 0x1e94cb7784f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z768 : W := mkw 0x0028dd34aba80000 0x00028dd34aba8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z769 : W := mkw 0x22156ec60c30b9c0 0xa22156ec60c30b9c 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z770 : W := mkw 0xa8000009104717f5 0xea8000009104717f 0xb0b1000000030ff0 0x0b0b1000000030ff

def z771 : W := mkw 0x4c201138f2ca4423 0x04c201138f2ca442 0x01040038f3c00002 0xa01040038f3c0000

def z772 : W := mkw 0xcc205c2dbaef74b7 0x2cc205c2dbaef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z773 : W := mkw 0x3d169578dc3655d0 0xe3d169578dc3655d 0x11160038fc3c00f2 0xd11160038fc3c00f

def z774 : W := mkw 0x1afffff6efb80200 0x01afffff6efb8020 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z775 : W := mkw 0x890000091047cf75 0x4890000091047cf7 0xf0f180000003fff0 0x0f0f180000003fff

def z776 : W := mkw 0x8a00000910472775 0xe8a0000091047277 0xb0b1000000030ff0 0x0b0b1000000030ff

def z777 : W := mkw 0x1743fbf6e598e800 0x01743fbf6e598e80 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z778 : W := mkw 0xc108b7380b42dca0 0x1c108b7380b42dca 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z779 : W := mkw 0x612cfe248a20d880 0x1612cfe248a20d88 0x4440bc000000f008 0x04440bc000000f00

def z780 : W := mkw 0x00205c24aaa81080 0x000205c24aaa8108 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z781 : W := mkw 0x084001db75df0631 0x0084001db75df063 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z782 : W := mkw 0xc128913823ca4423 0x1c128913823ca442 0x0000003803c00002 0x20000003803c0000

def z783 : W := mkw 0x00235ca6eaa80000 0x000235ca6eaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z784 : W := mkw 0x1b03fbbec002ce00 0x01b03fbbec002ce0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z785 : W := mkw 0x663532eab6dacb63 0xc663532eab6dacb6 0x232c03f8f3c00f06 0xa232c03f8f3c00f0

def z786 : W := mkw 0x88d301db75df0775 0x488d301db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z787 : W := mkw 0x8000117805424560 0x0800011780542456 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z788 : W := mkw 0x402014293aef50b3 0x2402014293aef50b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z789 : W := mkw 0x00f358a6e2b80000 0x000f358a6e2b8000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z790 : W := mkw 0x00fcff74afb80000 0x000fcff74afb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z791 : W := mkw 0x1703fbb7c001ea00 0x01703fbb7c001ea0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z792 : W := mkw 0xc1e8913823ca4420 0x1c1e8913823ca442 0x0000003803c00002 0x20000003803c0000

def z793 : W := mkw 0xfe0f4cc7df4133e0 0x1fe0f4cc7df4133e 0x11160007ffc000f1 0xe11160007ffc000f

def z794 : W := mkw 0x884001db75db0760 0x0884001db75db076 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z795 : W := mkw 0x1b03fbb7c001ae00 0x01b03fbb7c001ae0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z796 : W := mkw 0x612cfe24aaa8d880 0x1612cfe24aaa8d88 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z797 : W := mkw 0x400014680e4251e0 0x0400014680e4251e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z798 : W := mkw 0xcc605df6cf3077c6 0x6cc605df6cf3077c 0x6668bfc00000ff0c 0x06668bfc00000ff0

def z799 : W := mkw 0x44fffff6efb84002 0x044fffff6efb8400 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z800 : W := mkw 0x5522dc2dbaef70b3 0x25522dc2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z801 : W := mkw 0x00201020a2880000 0x000201020a288000 0x0906403ffffc0003 0xf0906403ffffc000

def z802 : W := mkw 0x00f77ee6eeb80000 0x000f77ee6eeb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z803 : W := mkw 0x1f03fbbfd007ee13 0x21f03fbbfd007ee1 0xefedfffff003ff0f 0x8efedfffff003ff0

def z804 : W := mkw 0x02036a87c001aa00 0x002036a87c001aa0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z805 : W := mkw 0xe50ca3591547fdf3 0x3e50ca3591547fdf 0xf2f983c00003fff4 0x0f2f983c00003fff

def z806 : W := mkw 0xe04c04402fd811e0 0x1e04c04402fd811e 0x101200000ffc00f0 0x7101200000ffc00f

def z807 : W := mkw 0x084001db759f0750 0x4084001db759f075 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z808 : W := mkw 0x20bffe248a209880 0x020bffe248a20988 0x4440bc000000f008 0x04440bc000000f00

def z809 : W := mkw 0x22357e248a20b880 0xa22357e248a20b88 0x4440bc000000f008 0x04440bc000000f00

def z810 : W := mkw 0x652cff74afa8f882 0x3652cff74afa8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z811 : W := mkw 0xe31db7780f42dde0 0x9e31db7780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z812 : W := mkw 0x44004c0d186770b3 0x244004c0d186770b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z813 : W := mkw 0x884001da75da0565 0x0884001da75da056 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z814 : W := mkw 0x661522cb1457fbf3 0xe661522cb1457fbf 0xf2f983c00003fff4 0x0f2f983c00003fff

def z815 : W := mkw 0xe52cfe2d9a67fdf3 0x3e52cfe2d9a67fdf 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z816 : W := mkw 0x203404402ebc11d0 0xe203404402ebc11d 0x101200000ffc00f0 0x7101200000ffc00f

def z817 : W := mkw 0xe1f3488ee0fadde0 0x1e1f3488ee0fadde 0xf1f58007f03ffff1 0x9f1f58007f03ffff

def z818 : W := mkw 0x8000015825ca0560 0x08000015825ca056 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z819 : W := mkw 0x610cb6680e42d9e0 0x1610cb6680e42d9e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z820 : W := mkw 0xa84c01db75df0775 0x5a84c01db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z821 : W := mkw 0x0a03fbbfd003ae00 0x00a03fbbfd003ae0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z822 : W := mkw 0x1f03fbbfd047ee31 0x01f03fbbfd047ee3 0xfffdfffff003ffff 0x8fffdfffff003fff

def z823 : W := mkw 0xe70000091047fff3 0xfe70000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z824 : W := mkw 0x650000091047f8b3 0x3650000091047f8b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z825 : W := mkw 0x0000015025880000 0x0000001502588000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z826 : W := mkw 0xc1289138a3ca4420 0x1c1289138a3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z827 : W := mkw 0xa14ca3d245108d40 0x1a14ca3d245108d4 0x222803c000000f04 0x0222803c000000f0

def z828 : W := mkw 0x1ef34887f0bd2215 0x41ef34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z829 : W := mkw 0xbb4fa3d245108f44 0x5bb4fa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z830 : W := mkw 0x00f76fd6edb80000 0x000f76fd6edb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z831 : W := mkw 0x1703fb3d9003ec00 0x01703fb3d9003ec0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z832 : W := mkw 0xc94001db75df4775 0x5c94001db75df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z833 : W := mkw 0x0420582db0ef6033 0x20420582db0ef603 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z834 : W := mkw 0x610cb7700f00d9c0 0x1610cb7700f00d9c 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z835 : W := mkw 0xa10cb7700f009dc0 0x1a10cb7700f009dc 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z836 : W := mkw 0x00fc04402fb80000 0x000fc04402fb8000 0x0906403ffffc0003 0xf0906403ffffc000

def z837 : W := mkw 0x200427500d0099c0 0x0200427500d0099c 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z838 : W := mkw 0xe00cb7700f4099e0 0x1e00cb7700f4099e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z839 : W := mkw 0x0231488720bd2213 0xe0231488720bd221 0x00000007003c0001 0x100000007003c000

def z840 : W := mkw 0x00e25c24eaa80000 0x000e25c24eaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z841 : W := mkw 0xe90cb7781f42dde5 0x1e90cb7781f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z842 : W := mkw 0x20247e64aea899c0 0x020247e64aea899c 0xffffffffffffffff 0xffffffffffffffff

def z843 : W := mkw 0xe11cb7780f62dde0 0xbe11cb7780f62dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z844 : W := mkw 0x00eeff74efa80000 0x000eeff74efa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z845 : W := mkw 0xaa556f1c79eabca5 0xaaa556f1c79eabca 0x4544bc38f3c0f00a 0xa4544bc38f3c0f00

def z846 : W := mkw 0x804001d265980540 0x0804001d26598054 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z847 : W := mkw 0x22ea9131e38dbbd0 0xe22ea9131e38dbbd 0xf1f58038f3c3fff2 0xaf1f58038f3c3fff

def z848 : W := mkw 0x8840004915570775 0x4884000491557077 0xb0b1000000030ff0 0x0b0b1000000030ff

def z849 : W := mkw 0x00bffee6aeb80000 0x000bffee6aeb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z850 : W := mkw 0x00204804a0a80000 0x000204804a0a8000 0x0906403ffffc0003 0xf0906403ffffc000

def z851 : W := mkw 0x8c4001db75df2777 0x68c4001db75df277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z852 : W := mkw 0x00205c24aaa83080 0x200205c24aaa8308 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z853 : W := mkw 0x02114cc70c3533d0 0xe02114cc70c3533d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z854 : W := mkw 0x9d4001db75df4775 0x49d4001db75df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z855 : W := mkw 0x804004402dfc11f5 0x6804004402dfc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z856 : W := mkw 0x220000091047bbf1 0xe220000091047bbf 0xf0f180000003fff0 0x0f0f180000003fff

def z857 : W := mkw 0xe8000009104717f5 0x5e8000009104717f 0xb0b1000000030ff0 0x0b0b1000000030ff

def z858 : W := mkw 0x0800000910470631 0x0080000091047063 0xb0b1000000030ff0 0x0b0b1000000030ff

def z859 : W := mkw 0xe90cb6291a47dff5 0x5e90cb6291a47dff 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z860 : W := mkw 0x1f016b9f5003ee00 0x01f016b9f5003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z861 : W := mkw 0x66bffe248a20f882 0xa66bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z862 : W := mkw 0x20fffff6efb80140 0xc20fffff6efb8014 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z863 : W := mkw 0xcd689138f3ca4427 0x1cd689138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z864 : W := mkw 0x1e534887f0bd2215 0xe1e534887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z865 : W := mkw 0x1f03fbb7d001ee00 0x01f03fbb7d001ee0 0x676cbfc7f000ff0d 0x8676cbfc7f000ff0

def z866 : W := mkw 0x0303fbbfc003ee00 0x00303fbbfc003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z867 : W := mkw 0x0e714887f0bd2217 0xe0e714887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z868 : W := mkw 0x00357e24aaa80000 0x000357e24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z869 : W := mkw 0xc5ea9138f3ca4423 0x1c5ea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z870 : W := mkw 0x8c4001db75df6775 0x48c4001db75df677 0xfbffc3fffffffff7 0xffbffc3fffffffff

def z871 : W := mkw 0x02fffff6efb8a800 0x002fffff6efb8a80 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z872 : W := mkw 0x002004002aa80000 0x0002004002aa8000 0x0906403ffffc0003 0xf0906403ffffc000

def z873 : W := mkw 0x200436600e0099c0 0x0200436600e0099c 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z874 : W := mkw 0x1f9ffbbfd003ee00 0x01f9ffbbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z875 : W := mkw 0x00fffff6efb81080 0x000fffff6efb8108 0xdfdffffffffff0ff 0xfdfdffffffffff0f

def z876 : W := mkw 0x1703fbbec002ec00 0x01703fbbec002ec0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z877 : W := mkw 0x0400593d90036400 0x00400593d9003640 0xefedfffff003ff0f 0x8efedfffff003ff0

def z878 : W := mkw 0x16fffff6efb82000 0x016fffff6efb8200 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z879 : W := mkw 0x00f05c24aab80000 0x000f05c24aab8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z880 : W := mkw 0x00004c0428a80000 0x000004c0428a8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z881 : W := mkw 0xcc000009104774b7 0x2cc000009104774b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z882 : W := mkw 0x5703fa2d9047f8b3 0x25703fa2d9047f8b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z883 : W := mkw 0xe03c04402ffc11f3 0xfe03c04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z884 : W := mkw 0x0400000910472033 0x2040000091047203 0x90910000000300f0 0x090910000000300f

def z885 : W := mkw 0x00aadc24aaa80000 0x000aadc24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z886 : W := mkw 0x210cb7780f02ddc0 0x0210cb7780f02ddc 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z887 : W := mkw 0x203404402cbc11d3 0xe203404402cbc11d 0x101200000c3c00f0 0x5101200000c3c00f

def z888 : W := mkw 0xa94cb7f26f988f44 0x5a94cb7f26f988f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z889 : W := mkw 0x44605df6efb87082 0x244605df6efb8708 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z890 : W := mkw 0x621d6ec70e35bbd0 0xf621d6ec70e35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z891 : W := mkw 0x8c00000910472777 0x68c0000091047277 0xb0b1000000030ff0 0x0b0b1000000030ff

def z892 : W := mkw 0xe0fc04402ffc11f0 0xfe0fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z893 : W := mkw 0x04fffff6efb86000 0x004fffff6efb8600 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z894 : W := mkw 0x804001d265980144 0x4804001d26598014 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z895 : W := mkw 0x60fffff6efb81080 0x160fffff6efb8108 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z896 : W := mkw 0x1f017aaf9003ee00 0x01f017aaf9003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z897 : W := mkw 0x0040004025980000 0x0004000402598000 0x0906403ffffc0003 0xf0906403ffffc000

def z898 : W := mkw 0x0c204887f0ad2213 0x20c204887f0ad221 0x01040007f03c0001 0x901040007f03c000

def z899 : W := mkw 0x00fedd74efb80000 0x000fedd74efb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z900 : W := mkw 0x0037fff6eeb80000 0x00037fff6eeb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z901 : W := mkw 0xe00c27580f429de0 0x1e00c27580f429de 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z902 : W := mkw 0x00205ce6aeb80000 0x000205ce6aeb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z903 : W := mkw 0x400014282aca50a0 0x0400014282aca50a 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z904 : W := mkw 0xaa156e0d1867bff5 0xeaa156e0d1867bff 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z905 : W := mkw 0xa9dfa3d245108f44 0x5a9dfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z906 : W := mkw 0xaa1522cb14578f75 0xcaa1522cb14578f7 0xb2b903c000030ff4 0x0b2b903c000030ff

def z907 : W := mkw 0x88fffff6efb80404 0x088fffff6efb8040 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z908 : W := mkw 0x004891f267980000 0x0004891f26798000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z909 : W := mkw 0x1d029138f0ca4421 0x01d029138f0ca442 0x01040038f3c00002 0xa01040038f3c0000

def z910 : W := mkw 0x1f00fb3d9003ee00 0x01f00fb3d9003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z911 : W := mkw 0x004c05d26f980000 0x0004c05d26f98000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z912 : W := mkw 0x0100fb3c8002cc00 0x00100fb3c8002cc0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z913 : W := mkw 0x9b43fbf6e5988f44 0x49b43fbf6e5988f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z914 : W := mkw 0x22556fd66db8b880 0xa22556fd66db8b88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z915 : W := mkw 0x64345c2dbaef70b3 0xa64345c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z916 : W := mkw 0x8c00000910476775 0x48c0000091047677 0xf0f180000003fff0 0x0f0f180000003fff

def z917 : W := mkw 0x44205c2cbaea50a3 0x044205c2cbaea50a 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z918 : W := mkw 0x205404402dbc11d0 0xe205404402dbc11d 0x101200000ffc00f0 0x7101200000ffc00f

def z919 : W := mkw 0xe11cb7780f52dde0 0xde11cb7780f52dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z920 : W := mkw 0x81fffff6efb80400 0x181fffff6efb8040 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z921 : W := mkw 0x02fffff6efb88a00 0x002fffff6efb88a0 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z922 : W := mkw 0x00004c8708253290 0x200004c870825329 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z923 : W := mkw 0x44b35c2dbaef70b3 0x244b35c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z924 : W := mkw 0x1703faaf9003ea00 0x01703faaf9003ea0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z925 : W := mkw 0x61fffff6efb8d9c0 0x161fffff6efb8d9c 0xffffffffffffffff 0xffffffffffffffff

def z926 : W := mkw 0xfd0e9578df4255e0 0x1fd0e9578df4255e 0x11160038ffc000f2 0xe11160038ffc000f

def z927 : W := mkw 0xff0000091047fff3 0x3ff0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z928 : W := mkw 0x0003fbb6c0008800 0x00003fbb6c000880 0xefedfffff003ff0f 0x8efedfffff003ff0

def z929 : W := mkw 0x1b03b3bb5003ce00 0x01b03b3bb5003ce0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z930 : W := mkw 0x7737fe248a20f882 0xa7737fe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z931 : W := mkw 0x04005c2db8ef70b1 0x204005c2db8ef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z932 : W := mkw 0x1ffc04493fbbee00 0x01ffc04493fbbee0 0xe0e380000fffff00 0x7e0e380000fffff0

def z933 : W := mkw 0x00bfffb6eaa80000 0x000bfffb6eaa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z934 : W := mkw 0x02116e870835ba90 0xe02116e870835ba9 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z935 : W := mkw 0x1f03fbb6c000ee00 0x01f03fbb6c000ee0 0x6f6cfffff000ff0f 0x86f6cfffff000ff0

def z936 : W := mkw 0x8040015935df0575 0x48040015935df057 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z937 : W := mkw 0xa800000910479ff5 0x4a800000910479ff 0xf0f180000003fff0 0x0f0f180000003fff

def z938 : W := mkw 0x40205c2dbaef50b1 0x040205c2dbaef50b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z939 : W := mkw 0x3a176ec74c35bbd0 0xe3a176ec74c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z940 : W := mkw 0x00156ec70c3533d0 0x600156ec70c3533d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z941 : W := mkw 0x1f00b3bb5003ee00 0x01f00b3bb5003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z942 : W := mkw 0x0100b3ba4002cc00 0x00100b3ba4002cc0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z943 : W := mkw 0x22b76ec78c35bbd0 0xe22b76ec78c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z944 : W := mkw 0x8a0000091047af75 0x48a0000091047af7 0xf0f180000003fff0 0x0f0f180000003fff

def z945 : W := mkw 0x9743fa64a5dce975 0x49743fa64a5dce97 0x5452bc000ffcf0f8 0x75452bc000ffcf0f

def z946 : W := mkw 0x1f03eb97d001ae00 0x01f03eb97d001ae0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z947 : W := mkw 0x00205824a2a80000 0x000205824a2a8000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z948 : W := mkw 0x20fffff6efb88940 0x020fffff6efb8894 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z949 : W := mkw 0xa14ca3d265988d40 0x1a14ca3d265988d4 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z950 : W := mkw 0x005523d265980000 0x0005523d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z951 : W := mkw 0x221d6ec70f35bbd0 0xe221d6ec70f35bbd 0xfefbffc70ffffffd 0x7fefbffc70ffffff

def z952 : W := mkw 0x00fd6fd66fb80000 0x000fd6fd66fb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z953 : W := mkw 0x1e634887f0bd2217 0x61e634887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z954 : W := mkw 0x0022dd34eaa80000 0x00022dd34eaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z955 : W := mkw 0x66fffff6efb8f882 0xa66fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z956 : W := mkw 0x673dfe248a20f882 0xb673dfe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z957 : W := mkw 0xc02004402fec11f3 0x2c02004402fec11f 0x101200000ffc00f0 0x7101200000ffc00f

def z958 : W := mkw 0xdf03fbbfd043ee20 0x1df03fbbfd043ee2 0xefedfffff003ff0f 0x8efedfffff003ff0

def z959 : W := mkw 0x614cb7f26f98d880 0x1614cb7f26f98d88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z960 : W := mkw 0x00ea91b2e3980000 0x000ea91b2e398000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z961 : W := mkw 0xe00c36680f42d9e0 0x1e00c36680f42d9e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z962 : W := mkw 0x26356ec78c35bbd2 0xe26356ec78c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z963 : W := mkw 0x8840019b71cf0635 0x08840019b71cf063 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z964 : W := mkw 0x00fbd9f6e7b80000 0x000fbd9f6e7b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z965 : W := mkw 0x20156ec60c3499d0 0xe20156ec60c3499d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z966 : W := mkw 0x22156ac70415ab50 0xc22156ac70415ab5 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z967 : W := mkw 0x1f03faa7d001ea00 0x01f03faa7d001ea0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z968 : W := mkw 0x44000409184770b3 0x244000409184770b 0xdcd3fc000c03f0f8 0x4dcd3fc000c03f0f

def z969 : W := mkw 0x0100b3391003cc00 0x00100b3391003cc0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z970 : W := mkw 0x00ca81d265980000 0x000ca81d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z971 : W := mkw 0x0840488770bd2215 0x60840488770bd221 0x01040007f03c0001 0x901040007f03c000

def z972 : W := mkw 0x1e03fbb7d001aa00 0x01e03fbb7d001aa0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z973 : W := mkw 0x66357ee6aeb8f882 0xa66357ee6aeb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z974 : W := mkw 0x1e036b9fd003ae00 0x01e036b9fd003ae0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z975 : W := mkw 0x006cfff6efb80000 0x0006cfff6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z976 : W := mkw 0x3f17fbbfd003ee00 0x83f17fbbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z977 : W := mkw 0x200426c20c1099c0 0x0200426c20c1099c 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z978 : W := mkw 0xbf0000091047fff5 0xebf0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z979 : W := mkw 0x004001db75df0371 0x4004001db75df037 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z980 : W := mkw 0x040058af90036200 0x0040058af9003620 0xefedfffff003ff0f 0x8efedfffff003ff0

def z981 : W := mkw 0x1f03fbbfd017ee10 0x41f03fbbfd017ee1 0xefedfffff03fff0f 0x9efedfffff03fff0

def z982 : W := mkw 0x080011bb50034600 0x0080011bb5003460 0xefedfffff003ff0f 0x8efedfffff003ff0

def z983 : W := mkw 0x00e801d267980000 0x000e801d26798000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z984 : W := mkw 0xa00426400d4099e0 0x0a00426400d4099e 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z985 : W := mkw 0x220426c30c15bbd0 0xe220426c30c15bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z986 : W := mkw 0x201426c30c359bd0 0xe201426c30c359bd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z987 : W := mkw 0x00dfb7f26f980000 0x000dfb7f26f98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z988 : W := mkw 0x5f03fbbfd043ee23 0x05f03fbbfd043ee2 0xefedfffff003ff0f 0x8efedfffff003ff0

def z989 : W := mkw 0x19fffff6efb80400 0x019fffff6efb8040 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z990 : W := mkw 0x005dfff66fb80000 0x0005dfff66fb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z991 : W := mkw 0x04204c0db8ef30b3 0x204204c0db8ef30b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z992 : W := mkw 0x880001db55570770 0x4880001db5557077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z993 : W := mkw 0x1e037aafd003ea00 0x01e037aafd003ea0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z994 : W := mkw 0x00205db6eaa80000 0x000205db6eaa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z995 : W := mkw 0x00005824a0880000 0x000005824a088000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z996 : W := mkw 0x06016a879001aa00 0x006016a879001aa0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z997 : W := mkw 0x04205c2dbaaf7090 0x204205c2dbaaf709 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z998 : W := mkw 0x1f03fb3cd002ec00 0x01f03fb3cd002ec0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z999 : W := mkw 0xe1ceb7784f42dde0 0x1e1ceb7784f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1000 : W := mkw 0x00000009104730b1 0x200000009104730b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1001 : W := mkw 0x200426400c1499d0 0x4200426400c1499d 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1002 : W := mkw 0x44205c24aaa84002 0x044205c24aaa8400 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1003 : W := mkw 0x1e334887f0bd2213 0xe1e334887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1004 : W := mkw 0x804000cb35df0375 0x4804000cb35df037 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1005 : W := mkw 0xdd2a9138f3ca4423 0x1dd2a9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1006 : W := mkw 0x0100b3380042cc20 0x00100b3380042cc2 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1007 : W := mkw 0x884001d3659d0754 0x4884001d3659d075 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1008 : W := mkw 0x002c5c64afa80000 0x0002c5c64afa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1009 : W := mkw 0x0003fbb6e0880000 0x00003fbb6e088000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1010 : W := mkw 0xc8000009104717f7 0x6c8000009104717f 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1011 : W := mkw 0xddea9138f3ca4420 0x1ddea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1012 : W := mkw 0xa0fc04402ffc11f5 0xea0fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1013 : W := mkw 0x00fffea6eab80000 0x000fffea6eab8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1014 : W := mkw 0x22357ee6aeb88b40 0xc22357ee6aeb88b4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1015 : W := mkw 0x44bffe2d9a6770b3 0x244bffe2d9a6770b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z1016 : W := mkw 0x9f03fbbfd043ee25 0x09f03fbbfd043ee2 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1017 : W := mkw 0xa10ca7580d429de0 0x1a10ca7580d429de 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1018 : W := mkw 0x00416bd665980000 0x000416bd66598000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1019 : W := mkw 0x77bffe248a20f880 0x177bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1020 : W := mkw 0x0000019260880000 0x0000001926088000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1021 : W := mkw 0x694cb6a37a9dda95 0x5694cb6a37a9dda9 0x4544bc07f03cf009 0x94544bc07f03cf00

def z1022 : W := mkw 0xaa556fd66db88f44 0xcaa556fd66db88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1023 : W := mkw 0x46217e248a20f882 0x246217e248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1024 : W := mkw 0x0e017bbfd003ee00 0x00e017bbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1025 : W := mkw 0xa900000910478f75 0x5a900000910478f7 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1026 : W := mkw 0xe06c04402ffc11f7 0x7e06c04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1027 : W := mkw 0x9e4001db75df2775 0x49e4001db75df277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1028 : W := mkw 0x600cb7780f42d9e0 0x0600cb7780f42d9e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1029 : W := mkw 0x005405d26db80000 0x0005405d26db8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1030 : W := mkw 0x221526c20c349bd0 0xe221526c20c349bd 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1031 : W := mkw 0x884001d265980404 0x0884001d26598040 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1032 : W := mkw 0x00ffffb6ebb80000 0x000ffffb6ebb8000 0x05043c3ff3fc000b 0xb05043c3ff3fc000

def z1033 : W := mkw 0x22156e450c25b9d0 0xa22156e450c25b9d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1034 : W := mkw 0x22bd6ec70e35bbd0 0xe22bd6ec70e35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1035 : W := mkw 0x00dc01d265980000 0x000dc01d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1036 : W := mkw 0xc8000009104757f5 0x4c8000009104757f 0xf0f180000003fff0 0x0f0f180000003fff

def z1037 : W := mkw 0x22156ec70c31bbc0 0x022156ec70c31bbc 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1038 : W := mkw 0x02016b974001aa00 0x002016b974001aa0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1039 : W := mkw 0x1d02d9bfd0036600 0x01d02d9bfd003660 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1040 : W := mkw 0xbbdfa3d245108f40 0x1bbdfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1041 : W := mkw 0x4c000009104776b3 0x24c000009104776b 0xf0f180000003fff0 0x0f0f180000003fff

def z1042 : W := mkw 0x02116ac70435ab50 0xe02116ac70435ab5 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1043 : W := mkw 0x4c205c2dbaef76b3 0x24c205c2dbaef76b 0xfdf7fc3ffffffffb 0xffdf7fc3ffffffff

def z1044 : W := mkw 0x0251488760bd2210 0xe0251488760bd221 0x01040007f03c0001 0x901040007f03c000

def z1045 : W := mkw 0x44005c2d9a6770b0 0x244005c2d9a6770b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1046 : W := mkw 0x00dfefd66db80000 0x000dfefd66db8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1047 : W := mkw 0xe14cb7780f52dde4 0x5e14cb7780f52dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1048 : W := mkw 0x8000000910470571 0x0800000091047057 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1049 : W := mkw 0x1fb3fbbfd023ee00 0x01fb3fbbfd023ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1050 : W := mkw 0x440014291a4770b3 0x2440014291a4770b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z1051 : W := mkw 0x000004c30c1513d0 0x4000004c30c1513d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1052 : W := mkw 0x3e174cc7dc3533d0 0xe3e174cc7dc3533d 0x11160007fc3c00f1 0xd11160007fc3c00f

def z1053 : W := mkw 0x02fffff6efb80200 0xc02fffff6efb8020 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1054 : W := mkw 0x20fc04402fb811c0 0x020fc04402fb811c 0x101200000ffc00f0 0x7101200000ffc00f

def z1055 : W := mkw 0x004015f26f980000 0x0004015f26f98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1056 : W := mkw 0x1ef34887f0bd2213 0x21ef34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1057 : W := mkw 0x0603fbbfd003ea00 0x00603fbbfd003ea0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1058 : W := mkw 0x9bdfa3d245108f44 0x49bdfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1059 : W := mkw 0xe10427580d42dde0 0x1e10427580d42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1060 : W := mkw 0x1f0bfbbfd303ee00 0x01f0bfbbfd303ee0 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z1061 : W := mkw 0xee0000091047fff7 0xeee0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1062 : W := mkw 0xa1fffff6efb89dc0 0x1a1fffff6efb89dc 0xffffffffffffffff 0xffffffffffffffff

def z1063 : W := mkw 0xe10eb778cf42dde0 0x1e10eb778cf42dde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z1064 : W := mkw 0x66156e0d1867f8b3 0xa66156e0d1867f8b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z1065 : W := mkw 0x00fc5df6efb80000 0x000fc5df6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1066 : W := mkw 0x400015380a4254a0 0x0400015380a4254a 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1067 : W := mkw 0x4420480d906770b3 0x24420480d906770b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1068 : W := mkw 0x640000091047f9f3 0x2640000091047f9f 0xf0f180000003fff0 0x0f0f180000003fff

def z1069 : W := mkw 0x9f43a3db5557ef75 0x49f43a3db5557ef7 0xf2f983c00003fff4 0x0f2f983c00003fff

def z1070 : W := mkw 0x06f34887f0bd2213 0xe06f34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1071 : W := mkw 0x0701fbbf9003ee00 0x00701fbbf9003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1072 : W := mkw 0x804001db75df0571 0x0804001db75df057 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1073 : W := mkw 0x00dffbf6e5980000 0x000dffbf6e598000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1074 : W := mkw 0x00247e64aea80000 0x000247e64aea8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1075 : W := mkw 0x00ff4dd6efb80000 0x000ff4dd6efb8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1076 : W := mkw 0xaadfa3d245108f44 0xcaadfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1077 : W := mkw 0x1f036a8fd003ee00 0x01f036a8fd003ee0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z1078 : W := mkw 0x00605ca6eab80000 0x000605ca6eab8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1079 : W := mkw 0x8800000910470635 0x4880000091047063 0x0000000000000000 0x0000000000000000

def z1080 : W := mkw 0x0400000910476031 0x0040000091047603 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1081 : W := mkw 0x02016a870005aa10 0x002016a870005aa1 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1082 : W := mkw 0x0cf34887f0bd2217 0x60cf34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1083 : W := mkw 0x8000235805428d60 0x08000235805428d6 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1084 : W := mkw 0x00eeb7f2ef980000 0x000eeb7f2ef98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1085 : W := mkw 0x8800019b70cf0775 0x48800019b70cf077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1086 : W := mkw 0x88605df6efb80744 0x488605df6efb8074 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1087 : W := mkw 0x1d02fb3dd003ec00 0x01d02fb3dd003ec0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1088 : W := mkw 0xc5000009104774b3 0x3c5000009104774b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1089 : W := mkw 0x000000c3249d0350 0x4000000c3249d035 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1090 : W := mkw 0x610cb7380a42dca0 0x1610cb7380a42dca 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1091 : W := mkw 0x4c205c2dbaef72b7 0x64c205c2dbaef72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1092 : W := mkw 0x1f13fbbfd023ee00 0xa1f13fbbfd023ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1093 : W := mkw 0x9bfffff6efb88f44 0x49bfffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1094 : W := mkw 0x00f001d265b80000 0x000f001d265b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1095 : W := mkw 0x600426400e4099e0 0x0600426400e4099e 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z1096 : W := mkw 0x402004402efc11f3 0x6402004402efc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1097 : W := mkw 0x231deec70c35bbd0 0xf231deec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1098 : W := mkw 0x0040011061880000 0x0004001106188000 0x0906403ffffc0003 0xf0906403ffffc000

def z1099 : W := mkw 0xe02c04402fc811e3 0x1e02c04402fc811e 0x101200000fc000f0 0x6101200000fc000f

def z1100 : W := mkw 0x004001d265980140 0x0004001d26598014 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1101 : W := mkw 0xe11cb7780f72dde0 0x1e11cb7780f72dde 0xfefbfff80ffffffe 0x7fefbfff80ffffff

def z1102 : W := mkw 0x21fffff6efb88800 0x121fffff6efb8880 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1103 : W := mkw 0xe50cb7781f42dde3 0x1e50cb7781f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1104 : W := mkw 0xc9ea9138f3ca4425 0x1c9ea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1105 : W := mkw 0xc148913823ca4425 0x1c148913823ca442 0x0000003803c00002 0x20000003803c0000

def z1106 : W := mkw 0xa80426491c479ff5 0x4a80426491c479ff 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z1107 : W := mkw 0x00404dd66db80000 0x000404dd66db8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1108 : W := mkw 0xe0ec04402fc811e0 0x1e0ec04402fc811e 0x101200000fc000f0 0x6101200000fc000f

def z1109 : W := mkw 0x20046e440c2099c0 0x020046e440c2099c 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1110 : W := mkw 0x1ffffff6efb8ee00 0x01ffffff6efb8ee0 0x6f6efffffffcff0f 0xf6f6efffffffcff0

def z1111 : W := mkw 0x44205c25aaad7092 0x244205c25aaad709 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1112 : W := mkw 0x1f03fbbed002ee00 0x01f03fbbed002ee0 0x676cbff8f000ff0e 0x8676cbff8f000ff0

def z1113 : W := mkw 0x0840019b70df0635 0x40840019b70df063 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1114 : W := mkw 0x004001d265980340 0x4004001d26598034 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z1115 : W := mkw 0x4520fe248a20f882 0x24520fe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1116 : W := mkw 0x450000091047fcb3 0x2450000091047fcb 0xf0f180000003fff0 0x0f0f180000003fff

def z1117 : W := mkw 0xe100b3780542dde0 0x1e100b3780542dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1118 : W := mkw 0x22046e450c25bbd0 0xe22046e450c25bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1119 : W := mkw 0x3bfffff6efb88f40 0xc3bfffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1120 : W := mkw 0x0063fff6efb80000 0x00063fff6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1121 : W := mkw 0x2a156ec75c35bbd0 0xe2a156ec75c35bbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z1122 : W := mkw 0xc900000910474775 0x5c90000091047477 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1123 : W := mkw 0x02314887a0bd2210 0xe02314887a0bd221 0x01040007f03c0001 0x901040007f03c000

def z1124 : W := mkw 0x225523d245108b40 0xc225523d245108b4 0x222803c000000f04 0x0222803c000000f0

def z1125 : W := mkw 0x0000008b30cf0231 0x00000008b30cf023 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1126 : W := mkw 0xa04404402ddc11f5 0x4a04404402ddc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1127 : W := mkw 0xe00c04402fcc11f1 0x1e00c04402fcc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1128 : W := mkw 0x64000009104771f3 0xe64000009104771f 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1129 : W := mkw 0x004059f6e5980000 0x0004059f6e598000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1130 : W := mkw 0x000048c704152350 0x4000048c70415235 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1131 : W := mkw 0x40000009104710b3 0x240000009104710b 0x90910000000300f0 0x090910000000300f

def z1132 : W := mkw 0x22176ec7cc35bbd0 0xe22176ec7cc35bbd 0xffffffc7fc3ffffd 0xdffffffc7fc3ffff

def z1133 : W := mkw 0x62356ec70e35bbd2 0xe62356ec70e35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1134 : W := mkw 0x04007a2d9003e800 0x004007a2d9003e80 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1135 : W := mkw 0x8a5101db75df0775 0xc8a5101db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1136 : W := mkw 0x5d000009104774b3 0x25d000009104774b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1137 : W := mkw 0xa2556ec70d35bbd4 0xea2556ec70d35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1138 : W := mkw 0x0000102930cf4031 0x00000102930cf403 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1139 : W := mkw 0xe52cb7788f42dde2 0x1e52cb7788f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1140 : W := mkw 0x22116a870035bbd0 0xe22116a870035bbd 0xfef9ffc7003ffffd 0x1fef9ffc7003ffff

def z1141 : W := mkw 0x5d205c2dbaef74b3 0x25d205c2dbaef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1142 : W := mkw 0x1d03fbbed002cc00 0x01d03fbbed002cc0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1143 : W := mkw 0xff0000091047fff0 0xfff0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1144 : W := mkw 0x5dea9138f3ca4423 0x05dea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1145 : W := mkw 0x00ebffb6eba80000 0x000ebffb6eba8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1146 : W := mkw 0x004349d6e5980000 0x0004349d6e598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1147 : W := mkw 0x084001d265980204 0x4084001d26598020 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1148 : W := mkw 0x9d00000910474775 0x49d0000091047477 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1149 : W := mkw 0x084001d265980600 0x0084001d26598060 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z1150 : W := mkw 0xe4000009104771f3 0x3e4000009104771f 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1151 : W := mkw 0x5f0bfbbfd203ee00 0x15f0bfbbfd203ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1152 : W := mkw 0x01fffff6efb88c00 0x001fffff6efb88c0 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1153 : W := mkw 0x22fffff6efb88800 0x822fffff6efb8880 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1154 : W := mkw 0x88dc01db75df0775 0x488dc01db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1155 : W := mkw 0x22fffff6efb8bbc0 0xe22fffff6efb8bbc 0x6f6efffffffcff0f 0xf6f6efffffffcff0

def z1156 : W := mkw 0x000cb7702f880000 0x0000cb7702f88000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1157 : W := mkw 0xc148913863ca4420 0x1c148913863ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1158 : W := mkw 0x221526c30c159bd0 0xc221526c30c159bd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1159 : W := mkw 0x57fffff6efb8f882 0x257fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1160 : W := mkw 0x65fffff6efb8f882 0x365fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1161 : W := mkw 0x4528dc2dbaef70b3 0x34528dc2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1162 : W := mkw 0x800001db35df0771 0x4800001db35df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1163 : W := mkw 0x04205c24aaa86000 0x004205c24aaa8600 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z1164 : W := mkw 0x80fffff6efb80540 0x080fffff6efb8054 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1165 : W := mkw 0x200426480c4299e0 0x0200426480c4299e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1166 : W := mkw 0x00bc5c24aaa80000 0x000bc5c24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1167 : W := mkw 0x1f23fbbfd023ee02 0x21f23fbbfd023ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1168 : W := mkw 0x9b00000910478f75 0x49b00000910478f7 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1169 : W := mkw 0xa12cff74afa88d40 0x1a12cff74afa88d4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1170 : W := mkw 0x00004c0528ad3090 0x200004c0528ad309 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1171 : W := mkw 0x02156ec70c35ab50 0x402156ec70c35ab5 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1172 : W := mkw 0xe10436680e42dde0 0x1e10436680e42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1173 : W := mkw 0x002cfe24aaa80000 0x0002cfe24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1174 : W := mkw 0x22016e870825bbd0 0xe22016e870825bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1175 : W := mkw 0x8800019b50470775 0x48800019b5047077 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1176 : W := mkw 0x22fffff6efb8b9c0 0xa22fffff6efb8b9c 0xffffffffffffffff 0xffffffffffffffff

def z1177 : W := mkw 0x04fffff6efb82002 0x204fffff6efb8200 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1178 : W := mkw 0x4c000009104772b7 0x64c000009104772b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1179 : W := mkw 0x20fffff6efb89880 0x020fffff6efb8988 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1180 : W := mkw 0x440014293acf70b3 0x2440014293acf70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1181 : W := mkw 0x1f03fbbfd007ee10 0xe1f03fbbfd007ee1 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1182 : W := mkw 0x22056ec70c25bbd0 0x222056ec70c25bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1183 : W := mkw 0x00f35df6efb80000 0x000f35df6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1184 : W := mkw 0x810cb7780f42cd60 0x0810cb7780f42cd6 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1185 : W := mkw 0x02f1488720bd2210 0xe02f1488720bd221 0x00000007003c0001 0x100000007003c000

def z1186 : W := mkw 0xc5205c2dbaef74b3 0x3c5205c2dbaef74b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1187 : W := mkw 0x640426491c47f9f3 0x2640426491c47f9f 0xfefbffc00c03fffc 0x4fefbffc00c03fff

def z1188 : W := mkw 0x8800004914470775 0x4880000491447077 0xbabb43c00c030ff4 0x4babb43c00c030ff

def z1189 : W := mkw 0x0c404887f09d2215 0x40c404887f09d221 0x01040007f03c0001 0x901040007f03c000

def z1190 : W := mkw 0xe05c04402ffc11f5 0xfe05c04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1191 : W := mkw 0x000022c304158b50 0x4000022c304158b5 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1192 : W := mkw 0x0800000910470235 0x4080000091047023 0x90910000000300f0 0x090910000000300f

def z1193 : W := mkw 0x0af34887f0bd2215 0xe0af34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1194 : W := mkw 0x0800239b50038e00 0x00800239b50038e0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1195 : W := mkw 0x1f0000091047ee31 0x01f0000091047ee3 0xf0f180000003fff0 0x0f0f180000003fff

def z1196 : W := mkw 0x804001d365dd0375 0x4804001d365dd037 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1197 : W := mkw 0x02016ec70c35bbd0 0x602016ec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1198 : W := mkw 0x13fffff6efb88800 0x013fffff6efb8880 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1199 : W := mkw 0xaa5523db5557bff5 0xeaa5523db5557bff 0xf2f983c00003fff4 0x0f2f983c00003fff

def z1200 : W := mkw 0xdf0000091047fff7 0x6df0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1201 : W := mkw 0xe1aeb7788f42dde0 0x1e1aeb7788f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1202 : W := mkw 0x9f43fbbfd103ee04 0x09f43fbbfd103ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1203 : W := mkw 0x1f03fbbfd043ee20 0x01f03fbbfd043ee2 0xffffffffffc3ffff 0xeffffffffffc3fff

def z1204 : W := mkw 0xcc4001db75df4777 0x4cc4001db75df477 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1205 : W := mkw 0x0503fbbfd003ec00 0x00503fbbfd003ec0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1206 : W := mkw 0x01fffff6efb8c800 0x001fffff6efb8c80 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1207 : W := mkw 0x64247e248a20f882 0x264247e248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1208 : W := mkw 0x9dea9138f3ca4425 0x09dea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1209 : W := mkw 0x22d76ec74c35bbd0 0xe22d76ec74c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1210 : W := mkw 0xaafffff6efb88f44 0xcaafffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1211 : W := mkw 0xe0fc04402ffc11f3 0x3e0fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1212 : W := mkw 0x15fffff6efb84000 0x015fffff6efb8400 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1213 : W := mkw 0x00345c64aeb80000 0x000345c64aeb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1214 : W := mkw 0x0900b3385002cc00 0x00900b3385002cc0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z1215 : W := mkw 0x00ffddf6efb80000 0x000ffddf6efb8000 0x0106003ffffc0003 0xf0106003ffffc000

def z1216 : W := mkw 0xf50eb7788f42dde0 0x1f50eb7788f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1217 : W := mkw 0xa00cb7780f429de0 0x0a00cb7780f429de 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1218 : W := mkw 0xbb57a3d245108f44 0xcbb57a3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1219 : W := mkw 0x1e034887f08d2211 0x01e034887f08d221 0x01040007f03c0001 0x901040007f03c000

def z1220 : W := mkw 0xe108b3380342dde0 0x1e108b3380342dde 0xfef9fff803c3fffe 0x2fef9fff803c3fff

def z1221 : W := mkw 0x0000011930cf0431 0x00000011930cf043 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1222 : W := mkw 0xed0000091047fff7 0x7ed0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1223 : W := mkw 0x44aadc2dbaef70b3 0x244aadc2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1224 : W := mkw 0x884001da65da0764 0x4884001da65da076 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1225 : W := mkw 0x000014202a880000 0x0000014202a88000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1226 : W := mkw 0xa10cb3780542cd60 0x1a10cb3780542cd6 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1227 : W := mkw 0x20fffff6efb81080 0xa20fffff6efb8108 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1228 : W := mkw 0xc0fc04402ffc11f7 0x6c0fc04402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1229 : W := mkw 0x884001d265dc0775 0x4884001d265dc077 0x3b3e43fffffc0ff7 0xf3b3e43fffffc0ff

def z1230 : W := mkw 0x1b23ffb6eaa88e00 0x01b23ffb6eaa88e0 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1231 : W := mkw 0x40000009104750b1 0x040000009104750b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1232 : W := mkw 0x20f404402cbc11d0 0xe20f404402cbc11d 0x101200000c3c00f0 0x5101200000c3c00f

def z1233 : W := mkw 0x642c5c2dbaef70b3 0x3642c5c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1234 : W := mkw 0x4420582db2cf6033 0x04420582db2cf603 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1235 : W := mkw 0x44205c2caaea70a2 0x244205c2caaea70a 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1236 : W := mkw 0x00156ec62cb80000 0x000156ec62cb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1237 : W := mkw 0xe10015780f42dde0 0x1e10015780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1238 : W := mkw 0x20144cc70c3533d0 0xe20144cc70c3533d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1239 : W := mkw 0xab5da3d245108f44 0xdab5da3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1240 : W := mkw 0x40204c0d3aef30b3 0x240204c0d3aef30b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1241 : W := mkw 0x44205c24aaec70b3 0x244205c24aaec70b 0x5d56fc3ffffcf0fb 0xf5d56fc3ffffcf0f

def z1242 : W := mkw 0xa90ca35915478f75 0x5a90ca35915478f7 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1243 : W := mkw 0xeb0000091047fff5 0xfeb0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1244 : W := mkw 0x37fffff6efb8f880 0xa37fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1245 : W := mkw 0x22dd6ec70d35bbd0 0xe22dd6ec70d35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1246 : W := mkw 0x40205c2daaef70b0 0x240205c2daaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1247 : W := mkw 0xff0000091047fff5 0x5ff0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1248 : W := mkw 0x400036280a42d8a0 0x0400036280a42d8a 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1249 : W := mkw 0x20146e450c35b9d0 0xe20146e450c35b9d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1250 : W := mkw 0x204427d26d9899c0 0x0204427d26d9899c 0xffffffffffffffff 0xffffffffffffffff

def z1251 : W := mkw 0xe00437780f42dde0 0x0e00437780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1252 : W := mkw 0xe50cb7789f42dde0 0x1e50cb7789f42dde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z1253 : W := mkw 0xc108913833ca4421 0x1c108913833ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1254 : W := mkw 0x084000cb74df0375 0x4084000cb74df037 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1255 : W := mkw 0x001ffff6cf300000 0x0001ffff6cf30000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1256 : W := mkw 0x63bffe248a20f880 0xb63bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1257 : W := mkw 0xa21d6ec70d35bbd0 0xfa21d6ec70d35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1258 : W := mkw 0xaa00000910478f75 0xcaa00000910478f7 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1259 : W := mkw 0xf90eb7784f42dde0 0x1f90eb7784f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1260 : W := mkw 0x8a4001db75df2775 0xe8a4001db75df277 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1261 : W := mkw 0x88dfa3db55570775 0x488dfa3db5557077 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1262 : W := mkw 0x650cb6291a47f8b3 0x3650cb6291a47f8b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z1263 : W := mkw 0x1b43a3d265988e00 0x01b43a3d265988e0 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z1264 : W := mkw 0x77fffff6efb8f880 0x177fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1265 : W := mkw 0x00bfff74afa80000 0x000bfff74afa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1266 : W := mkw 0xe1fffff6efb8ddc0 0x1e1fffff6efb8ddc 0x6f6efffffffcff0f 0xf6f6efffffffcff0

def z1267 : W := mkw 0x0903fbbfd003ce00 0x00903fbbfd003ce0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1268 : W := mkw 0x9f03fa2d9047ef75 0x49f03fa2d9047ef7 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z1269 : W := mkw 0x00006e050825b890 0x200006e050825b89 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1270 : W := mkw 0x00fbddb6ebb80000 0x000fbddb6ebb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1271 : W := mkw 0xc108b3780742cd60 0x1c108b3780742cd6 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1272 : W := mkw 0x1723fe24aaa8e800 0x01723fe24aaa8e80 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z1273 : W := mkw 0x80fffff6efb80144 0x480fffff6efb8014 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1274 : W := mkw 0x9e00000910472775 0x49e0000091047277 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1275 : W := mkw 0x0000040938cf10b1 0x00000040938cf10b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1276 : W := mkw 0x44004c0d38ef70b3 0x244004c0d38ef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1277 : W := mkw 0x0023fe24aaa80000 0x00023fe24aaa8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1278 : W := mkw 0x0d00fbbfd003ee00 0x00d00fbbfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1279 : W := mkw 0xdd4a9138f3ca4425 0x1dd4a9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1280 : W := mkw 0x88ca81db75df0775 0x488ca81db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1281 : W := mkw 0x00ffa7d26fb80000 0x000ffa7d26fb8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1282 : W := mkw 0x22156e440c34b9d0 0xe22156e440c34b9d 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1283 : W := mkw 0x00004c450c2531d0 0x200004c450c2531d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1284 : W := mkw 0xc4201138b3ca4423 0x0c4201138b3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1285 : W := mkw 0x04205c25baad3093 0x204205c25baad309 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1286 : W := mkw 0x772ffe248a20f882 0x3772ffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1287 : W := mkw 0x880000cb14570775 0x4880000cb1457077 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1288 : W := mkw 0x22fffff6efb89bc0 0xc22fffff6efb89bc 0xffffffffffffffff 0xffffffffffffffff

def z1289 : W := mkw 0x46205c2dbaef72b3 0xe46205c2dbaef72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1290 : W := mkw 0xe94ca3db5557dff5 0x5e94ca3db5557dff 0xf2f983c00003fff4 0x0f2f983c00003fff

def z1291 : W := mkw 0xe90cb7785f42dde0 0x1e90cb7785f42dde 0xfffffff8ffc3fffe 0xefffffff8ffc3fff

def z1292 : W := mkw 0xbbfffff6efb88f40 0x1bbfffff6efb88f4 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1293 : W := mkw 0x8840015975cf0575 0x08840015975cf057 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1294 : W := mkw 0x201426400c3099c0 0x0201426400c3099c 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1295 : W := mkw 0x8a4123d245108f44 0x48a4123d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1296 : W := mkw 0x8840008b50570775 0x48840008b5057077 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1297 : W := mkw 0xa85401db75df0775 0xca85401db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1298 : W := mkw 0x20046ec70c35bbd0 0x620046ec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1299 : W := mkw 0x3e156ec71c35bbd0 0xe3e156ec71c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1300 : W := mkw 0x45209138b2ca4423 0x045209138b2ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1301 : W := mkw 0x04204887b0bd2213 0x604204887b0bd221 0x01040007f03c0001 0x901040007f03c000

def z1302 : W := mkw 0x221426410c35bbd0 0xe221426410c35bbd 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1303 : W := mkw 0x00ffb3f2e7980000 0x000ffb3f2e798000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1304 : W := mkw 0x22004cc70c35bbd0 0xe22004cc70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1305 : W := mkw 0x44bc5c2dbaef70b3 0x244bc5c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1306 : W := mkw 0x44005c2dbacf70b1 0x044005c2dbacf70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1307 : W := mkw 0x004ca3d265980000 0x0004ca3d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1308 : W := mkw 0xe100b7380a42dde0 0x1e100b7380a42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1309 : W := mkw 0xcc4001db555777f7 0x6cc4001db555777f 0xf2f983c00003fff4 0x0f2f983c00003fff

def z1310 : W := mkw 0x1f03fbbfd027ee10 0x21f03fbbfd027ee1 0xefedfffff03fff0f 0x9efedfffff03fff0

def z1311 : W := mkw 0x41fffff6efb84000 0x141fffff6efb8400 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1312 : W := mkw 0x4400000910476033 0x2440000091047603 0x0000000000000000 0x0000000000000000

def z1313 : W := mkw 0x06214887b0ad2213 0x206214887b0ad221 0x01040007f03c0001 0x901040007f03c000

def z1314 : W := mkw 0xe00c15780f4255e0 0x1e00c15780f4255e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1315 : W := mkw 0x36176ec78c35bbd0 0xe36176ec78c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1316 : W := mkw 0x1ef34887f0bd2210 0xe1ef34887f0bd221 0x01040007f03c0001 0x901040007f03c000

def z1317 : W := mkw 0x00205d74afa80000 0x000205d74afa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1318 : W := mkw 0x20156ec70c35b9d0 0x220156ec70c35b9d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1319 : W := mkw 0x1f0059bfd003ee00 0x01f0059bfd003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1320 : W := mkw 0x0040019261980000 0x0004001926198000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z1321 : W := mkw 0xc4000009104771f7 0x6c4000009104771f 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1322 : W := mkw 0x37bffe248a20f880 0xa37bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1323 : W := mkw 0x460000091047fab3 0x2460000091047fab 0xf0f180000003fff0 0x0f0f180000003fff

def z1324 : W := mkw 0x00f3ffb6eab80000 0x000f3ffb6eab8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1325 : W := mkw 0x9f0bfbbfd103ee00 0x19f0bfbbfd103ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1326 : W := mkw 0x40205c25aaed30b3 0x240205c25aaed30b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1327 : W := mkw 0x4400582db0cf70b3 0x24400582db0cf70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1328 : W := mkw 0xa3dfa3d245108f40 0xda3dfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1329 : W := mkw 0xa0fffff6efb80140 0x1a0fffff6efb8014 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1330 : W := mkw 0x8c401138f1ca4425 0x08c401138f1ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1331 : W := mkw 0x40fffff6efb81082 0x240fffff6efb8108 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1332 : W := mkw 0x00fffe64afb80000 0x000fffe64afb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1333 : W := mkw 0x660000091047f8b3 0xa660000091047f8b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1334 : W := mkw 0x20dfa3d245108940 0x020dfa3d24510894 0x222803c000000f04 0x0222803c000000f0

def z1335 : W := mkw 0xa104b7780d42dde0 0x0a104b7780d42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1336 : W := mkw 0x1fabfbbfd203ee00 0x01fabfbbfd203ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1337 : W := mkw 0x3317eec70c35bbd0 0xe3317eec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1338 : W := mkw 0x5e000009104772b3 0x25e000009104772b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1339 : W := mkw 0x00ea9130e3880000 0x000ea9130e388000 0x0906403ffffc0003 0xf0906403ffffc000

def z1340 : W := mkw 0x3bdfa3d245108f40 0xc3bdfa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1341 : W := mkw 0x5e205c2dbaef72b3 0x25e205c2dbaef72b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1342 : W := mkw 0x0043a3d265980000 0x00043a3d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1343 : W := mkw 0x04205c2dbaef6031 0x004205c2dbaef603 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1344 : W := mkw 0x1f02b339d003ee00 0x01f02b339d003ee0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z1345 : W := mkw 0x804001db65df0770 0x4804001db65df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1346 : W := mkw 0x200426400c2499d0 0x2200426400c2499d 0xfefbffc00c3ffffc 0x5fefbffc00c3ffff

def z1347 : W := mkw 0x0102b338c002cc00 0x00102b338c002cc0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z1348 : W := mkw 0x0000480d30cf2031 0x00000480d30cf203 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1349 : W := mkw 0x442004091a6770b3 0x2442004091a6770b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1350 : W := mkw 0x00d301d265980000 0x000d301d26598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1351 : W := mkw 0x40205c24aaa81082 0x240205c24aaa8108 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1352 : W := mkw 0x44201029924770b3 0x244201029924770b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1353 : W := mkw 0x63fffff6efb8f880 0xb63fffff6efb8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1354 : W := mkw 0x00ffebd6e5b80000 0x000ffebd6e5b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1355 : W := mkw 0x00fffff6efb83080 0x200fffff6efb8308 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1356 : W := mkw 0x5f03fbbfd243ee20 0x05f03fbbfd243ee2 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z1357 : W := mkw 0x8800015915470775 0x4880001591547077 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1358 : W := mkw 0x9a4301db75df0775 0x49a4301db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1359 : W := mkw 0xc4000009104775f3 0x2c4000009104775f 0xf0f180000003fff0 0x0f0f180000003fff

def z1360 : W := mkw 0x006011f2e7980000 0x0006011f2e798000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1361 : W := mkw 0x65bffe248a20f882 0x365bffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1362 : W := mkw 0x0a414887709d2215 0x40a414887709d221 0x01040007f03c0001 0x901040007f03c000

def z1363 : W := mkw 0x20fffff6efb811c0 0x020fffff6efb811c 0x1f1e7ffffffc00ff 0xf1f1e7ffffffc00f

def z1364 : W := mkw 0x7f0000091047fff3 0xe7f0000091047fff 0xf0f180000003fff0 0x0f0f180000003fff

def z1365 : W := mkw 0x00fcb7f26fb80000 0x000fcb7f26fb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1366 : W := mkw 0xe04c04402fc811e5 0x1e04c04402fc811e 0x101200000fc000f0 0x6101200000fc000f

def z1367 : W := mkw 0x02016a8f1003aa00 0x002016a8f1003aa0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1368 : W := mkw 0x00ebfbf6e7980000 0x000ebfbf6e798000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1369 : W := mkw 0x22156e870825ba90 0xa22156e870825ba9 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1370 : W := mkw 0x00fd7ee6afb80000 0x000fd7ee6afb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1371 : W := mkw 0x8800015935cf0775 0x48800015935cf077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1372 : W := mkw 0x8940a3d245108f44 0x48940a3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1373 : W := mkw 0x00fe95f2efb80000 0x000fe95f2efb8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1374 : W := mkw 0xc840113873ca4425 0x0c840113873ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1375 : W := mkw 0x22016ac70415bbd0 0xe22016ac70415bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1376 : W := mkw 0x225523d265988b40 0xc225523d265988b4 0x2b2e43fffffc0f07 0xf2b2e43fffffc0f0

def z1377 : W := mkw 0x46000009104772b3 0xe46000009104772b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1378 : W := mkw 0x44000009104773f3 0x644000009104773f 0xf0f180000003fff0 0x0f0f180000003fff

def z1379 : W := mkw 0x1f03fbbfd007ee15 0x41f03fbbfd007ee1 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1380 : W := mkw 0x00605c64afb80000 0x000605c64afb8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1381 : W := mkw 0xe07404402ffc11f7 0xee07404402ffc11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1382 : W := mkw 0x080001db74df0771 0x4080001db74df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1383 : W := mkw 0xc100b7780f42dde0 0x0c100b7780f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1384 : W := mkw 0x04205c24aaa82002 0x204205c24aaa8200 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1385 : W := mkw 0x800005580d4215e0 0x0800005580d4215e 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1386 : W := mkw 0x0a016a875001aa00 0x00a016a875001aa0 0xefedffc7f003ff0d 0x8efedffc7f003ff0

def z1387 : W := mkw 0x1f03b3bad002ce00 0x01f03b3bad002ce0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z1388 : W := mkw 0x66357e2d9a67fbf3 0xe66357e2d9a67fbf 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z1389 : W := mkw 0x0040008260980000 0x0004000826098000 0x0906403ffffc0003 0xf0906403ffffc000

def z1390 : W := mkw 0x006049d6e5b80000 0x0006049d6e5b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1391 : W := mkw 0x004ffff6ef980000 0x0004ffff6ef98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1392 : W := mkw 0x44205c2dbaeb70a0 0x044205c2dbaeb70a 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1393 : W := mkw 0x00e85c24aba80000 0x000e85c24aba8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1394 : W := mkw 0x00ffff34eba80000 0x000ffff34eba8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1395 : W := mkw 0x00fffff6efb80140 0x000fffff6efb8014 0xbfbf7fffffff0fff 0xfbfbf7fffffff0ff

def z1396 : W := mkw 0x5f23fe2d9a67feb3 0x25f23fe2d9a67feb 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z1397 : W := mkw 0x00217ea6aaa80000 0x000217ea6aaa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1398 : W := mkw 0x1f43fbbfd013ee04 0x41f43fbbfd013ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1399 : W := mkw 0x570000091047f8b3 0x2570000091047f8b 0xd0d180000003f0f0 0x0d0d180000003f0f

def z1400 : W := mkw 0x44201429bacf50b3 0x044201429bacf50b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1401 : W := mkw 0x1b03eb9f5003ae00 0x01b03eb9f5003ae0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1402 : W := mkw 0x0211488730bd2211 0xe0211488730bd221 0x01040007f03c0001 0x901040007f03c000

def z1403 : W := mkw 0x200c26400f0099c0 0x0200c26400f0099c 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z1404 : W := mkw 0x56235c2dbaef70b3 0x256235c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1405 : W := mkw 0x602404402eec11f3 0x2602404402eec11f 0x101200000ffc00f0 0x7101200000ffc00f

def z1406 : W := mkw 0x40005c2d3aef70b1 0x240005c2d3aef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1407 : W := mkw 0x005149d665b80000 0x0005149d665b8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1408 : W := mkw 0x00fffff6efb80340 0x400fffff6efb8034 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1409 : W := mkw 0x00757ff6efb80000 0x000757ff6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1410 : W := mkw 0xcc205c2d9a6777f7 0x6cc205c2d9a6777f 0xf4f1bc000003fff8 0x0f4f1bc000003fff

def z1411 : W := mkw 0x0040b3f265980000 0x00040b3f26598000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1412 : W := mkw 0x0500b3389002cc00 0x00500b3389002cc0 0xefedfff8f003ff0e 0x8efedfff8f003ff0

def z1413 : W := mkw 0x5f23fbbfd203ee02 0x05f23fbbfd203ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1414 : W := mkw 0xccea9138f3ca4427 0x0ccea9138f3ca442 0x01040038f3c00002 0xa01040038f3c0000

def z1415 : W := mkw 0x006005d26fb80000 0x0006005d26fb8000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1416 : W := mkw 0x004427d26d980000 0x0004427d26d98000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1417 : W := mkw 0x5f03a39b5047feb3 0x25f03a39b5047feb 0xf2f983c00003fff4 0x0f2f983c00003fff

def z1418 : W := mkw 0x002ffff6efa80000 0x0002ffff6efa8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1419 : W := mkw 0x994281db75df0775 0x4994281db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1420 : W := mkw 0x1fcbfbbfd103ee00 0x01fcbfbbfd103ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1421 : W := mkw 0x00fffbf6e7b80000 0x000fffbf6e7b8000 0x030c03fff3fc0007 0xb030c03fff3fc000

def z1422 : W := mkw 0xe12cb7780f62dde2 0x3e12cb7780f62dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1423 : W := mkw 0x410cb7780f42dca0 0x0410cb7780f42dca 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1424 : W := mkw 0x46315c2dbaef70b3 0xa46315c2dbaef70b 0xddd7fc3ffffff0fb 0xfddd7fc3ffffff0f

def z1425 : W := mkw 0x9f03fbbfd143ee20 0x09f03fbbfd143ee2 0xefedfffff3c3ff0f 0xaefedfffff3c3ff0

def z1426 : W := mkw 0x004291f2e5980000 0x0004291f2e598000 0x0b0e43fffffc0007 0xf0b0e43fffffc000

def z1427 : W := mkw 0xbb1fa3d245108f40 0xdbb1fa3d245108f4 0x222803c000000f04 0x0222803c000000f0

def z1428 : W := mkw 0x00eaddf6efb80000 0x000eaddf6efb8000 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1429 : W := mkw 0x00f34886e0b80000 0x000f34886e0b8000 0x0906403ffffc0003 0xf0906403ffffc000

def z1430 : W := mkw 0x40fffff6efb85080 0x040fffff6efb8508 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1431 : W := mkw 0x0c03fbbfd0036600 0x00c03fbbfd003660 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1432 : W := mkw 0xe10cb6600f40d9e0 0x1e10cb6600f40d9e 0xfefbffc00fc3fffc 0x6fefbffc00fc3fff

def z1433 : W := mkw 0x20156ec70c359bd0 0x420156ec70c359bd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1434 : W := mkw 0x22056ec70c15bbd0 0x422056ec70c15bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1435 : W := mkw 0xcc00000910474777 0x4cc0000091047477 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1436 : W := mkw 0x2a556ec74c35bbd4 0xe2a556ec74c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1437 : W := mkw 0x229feec70c35bbd0 0xe229feec70c35bbd 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1438 : W := mkw 0x771ffe248a20f880 0xb771ffe248a20f88 0x4440bc000000f008 0x04440bc000000f00

def z1439 : W := mkw 0x08fffff6efb80204 0x408fffff6efb8020 0x0f0e7ffffffc000f 0xf0f0e7ffffffc000

def z1440 : W := mkw 0x084001d3759d0355 0x4084001d3759d035 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1441 : W := mkw 0x9b03a39b50478f75 0x49b03a39b50478f7 0xb2b903c000030ff4 0x0b2b903c000030ff

def z1442 : W := mkw 0x08fffff6efb80600 0x008fffff6efb8060 0x2f2e7ffffffc0f0f 0xf2f2e7ffffffc0f0

def z1443 : W := mkw 0x5723ffb6eaa8f882 0x25723ffb6eaa8f88 0x4f4efffffffcf00f 0xf4f4efffffffcf00

def z1444 : W := mkw 0x894881db75df0775 0x5894881db75df077 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1445 : W := mkw 0x4400582d904770b3 0x24400582d904770b 0xd4d1bc000003f0f8 0x0d4d1bc000003f0f

def z1446 : W := mkw 0x8840011951470775 0x4884001195147077 0xb0b1000000030ff0 0x0b0b1000000030ff

def z1447 : W := mkw 0x1f13fbbfd013ee00 0xc1f13fbbfd013ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1448 : W := mkw 0xfd0cb7781f42dde0 0x1fd0cb7781f42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

def z1449 : W := mkw 0x00f34996e1b80000 0x000f34996e1b8000 0x0104003ff3fc0003 0xb0104003ff3fc000

def z1450 : W := mkw 0x200426410c0599d0 0x0200426410c0599d 0xfefbffc70c3ffffd 0x5fefbffc70c3ffff

def z1451 : W := mkw 0x0000004934cf0171 0x00000004934cf017 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1452 : W := mkw 0x0251488720bd2215 0xe0251488720bd221 0x00000007003c0001 0x100000007003c000

def z1453 : W := mkw 0x0800499f50032600 0x00800499f5003260 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1454 : W := mkw 0x0b01fbbf5003ee00 0x00b01fbbf5003ee0 0xefedfffff003ff0f 0x8efedfffff003ff0

def z1455 : W := mkw 0x804001da65de0575 0x4804001da65de057 0xbbbf43ffffff0ff7 0xfbbbf43ffffff0ff

def z1456 : W := mkw 0x8000000910470175 0x4800000091047017 0x90910000000300f0 0x090910000000300f

def z1457 : W := mkw 0x00605d34eba80000 0x000605d34eba8000 0x0d067c3ffffc000b 0xf0d067c3ffffc000

def z1458 : W := mkw 0x40205c24aaa85080 0x040205c24aaa8508 0x4d46fc3ffffcf00b 0xf4d46fc3ffffcf00

def z1459 : W := mkw 0x6104b7780e42dde0 0x06104b7780e42dde 0xfefbfff80fc3fffe 0x6fefbfff80fc3fff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z8,z2,z4,z5,z6]),(0,[z9,z0,z1,z2,z4,z10,z6]),(0,[z0,z11,z1,z4,z12,z5,z6]),(0,[z0,z1,z13,z14,z4,z5,z6]),(0,[z0,z15,z2,z4,z5,z16,z6])],[(0,[z17,z0,z18,z2,z4,z5,z6]),(0,[z19,z0,z20,z2,z4,z5,z6]),(0,[z7,z1,z2,z21,z4,z5,z6]),(0,[z22,z23,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z2,z24,z5,z6]),(0,[z25,z0,z1,z4,z12,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z26]),(0,[z27,z0,z1,z2,z5,z28,z6])],[(0,[z22,z1,z2,z29,z4,z5,z6]),(0,[z0,z30,z1,z2,z4,z5,z6]),(0,[z31,z1,z2,z4,z5,z32,z6]),(0,[z0,z1,z33,z2,z4,z5,z6])],[(0,[z7,z1,z2,z34,z4,z5,z6]),(0,[z7,z35,z1,z2,z4,z5,z6]),(0,[z36,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z37,z5,z38])],[(0,[z7,z1,z2,z4,z5,z32,z6]),(0,[z0,z39,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z41,z6])],[(0,[z0,z1,z2,z4,z5,z6,z42]),(0,[z1,z2,z4,z43,z5,z44,z6]),(1,[z0,z1,z4,z5,z45,z6]),(0,[z0,z1,z2,z4,z46,z47,z5]),(1,[z0,z15,z2,z4,z5,z6]),(0,[z0,z48,z49,z2,z4,z5,z6]),(1,[z50,z1,z2,z4,z5,z6])],[(0,[z0,z51,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z5,z6]),(0,[z25,z0,z11,z1,z4,z5,z6]),(0,[z0,z11,z1,z21,z4,z5,z6]),(0,[z0,z53,z1,z2,z4,z5,z6]),(0,[z1,z54,z2,z55,z4,z5,z6])],[(1,[z0,z1,z2,z56,z4,z6]),(0,[z7,z1,z2,z4,z57,z5,z6]),(1,[z0,z1,z2,z58,z5,z6]),(0,[z0,z1,z2,z59,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z60,z6]),(0,[z0,z1,z49,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z40,z4,z61,z5,z6]),(0,[z1,z2,z4,z62,z43,z5,z6]),(0,[z63,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z64,z2,z4,z5,z6])],[(0,[z0,z1,z14,z4,z5,z65,z6]),(0,[z0,z66,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z16,z6]),(0,[z67,z0,z1,z2,z37,z5,z6]),(0,[z22,z1,z2,z4,z5,z44,z6]),(1,[z0,z68,z2,z69,z5,z6]),(0,[z70,z1,z13,z2,z4,z5,z6]),(0,[z71,z0,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z72,z4,z5,z6]),(0,[z73,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z74,z6]),(0,[z0,z1,z2,z4,z75,z5,z6]),(0,[z0,z1,z2,z76,z4,z5,z6]),(0,[z71,z0,z1,z4,z5,z77,z6])],[(0,[z19,z0,z14,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z78,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z11,z79,z2,z4,z5,z6]),(0,[z0,z1,z2,z80,z4,z5,z6])],[(0,[z81,z1,z2,z82,z4,z5,z6]),(0,[z0,z1,z83,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z84,z5,z6])],[(0,[z85,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z6,z38]),(0,[z0,z86,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z87,z5,z32,z6]),(0,[z0,z1,z8,z2,z88,z5,z6]),(0,[z0,z1,z2,z4,z5,z65,z6])],[(0,[z0,z1,z2,z4,z89,z5,z6]),(1,[z22,z1,z2,z4,z90,z6]),(0,[z1,z14,z2,z4,z43,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z91,z5,z6]),(0,[z0,z79,z2,z24,z4,z5,z6]),(0,[z0,z1,z2,z92,z4,z5,z6]),(0,[z0,z93,z1,z2,z37,z5,z6]),(1,[z94,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z95,z5,z6])],[(0,[z7,z1,z2,z4,z5,z28,z6]),(0,[z0,z96,z1,z2,z4,z5,z6]),(0,[z27,z97,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z34,z88,z5,z6]),(0,[z0,z1,z2,z37,z5,z6,z38]),(0,[z0,z35,z1,z2,z4,z5,z98])],[(0,[z1,z2,z99,z4,z43,z5,z6]),(0,[z0,z2,z4,z5,z44,z6,z100]),(0,[z0,z1,z8,z2,z21,z5,z6]),(0,[z0,z48,z1,z2,z4,z5,z101]),(1,[z0,z2,z4,z5,z102,z6])],[(0,[z7,z1,z2,z4,z10,z5,z6]),(0,[z25,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z90,z5,z6]),(0,[z103,z1,z2,z4,z43,z5,z6]),(0,[z104,z1,z2,z4,z5,z77,z6]),(0,[z50,z0,z1,z2,z4,z5,z6])],[(0,[z0,z105,z1,z2,z4,z5,z6]),(1,[z67,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z4,z106,z5,z6]),(0,[z0,z107,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z108,z47,z5,z6])],[(0,[z7,z1,z2,z4,z47,z5,z6]),(1,[z109,z1,z2,z4,z5,z6]),(0,[z0,z1,z110,z2,z4,z5,z6]),(0,[z0,z48,z1,z4,z5,z65,z6]),(0,[z0,z1,z111,z2,z4,z5,z6])],[(0,[z1,z2,z40,z4,z88,z5,z6]),(1,[z1,z2,z99,z4,z5,z6]),(0,[z0,z112,z1,z2,z4,z5,z6]),(0,[z27,z0,z79,z1,z2,z4,z6]),(0,[z0,z113,z1,z2,z34,z4,z6]),(0,[z0,z1,z2,z4,z5,z114,z6])],[(0,[z22,z19,z1,z2,z4,z5,z6]),(0,[z115,z0,z1,z2,z4,z5,z6]),(0,[z116,z0,z1,z2,z4,z5,z6]),(0,[z0,z23,z2,z24,z4,z5,z6]),(0,[z0,z1,z2,z117,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z90,z6]),(0,[z0,z1,z2,z4,z5,z118,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z119,z6]),(0,[z0,z1,z14,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z120,z5,z6])],[(0,[z1,z2,z121,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z122]),(0,[z0,z14,z2,z29,z4,z5,z6]),(0,[z0,z23,z1,z2,z4,z5,z6]),(0,[z0,z123,z1,z2,z4,z5,z6]),(0,[z0,z48,z1,z2,z4,z90,z5]),(0,[z0,z1,z2,z37,z88,z5,z6]),(0,[z94,z1,z2,z4,z5,z28,z6])],[(0,[z19,z0,z1,z2,z4,z5,z6]),(0,[z0,z124,z1,z2,z4,z5,z6]),(0,[z0,z1,z125,z2,z4,z5,z6])],[(0,[z126,z0,z1,z2,z4,z5,z6]),(1,[z22,z1,z2,z4,z10,z6]),(0,[z25,z0,z1,z4,z47,z5,z6]),(0,[z0,z127,z1,z2,z4,z5,z6]),(0,[z0,z128,z1,z2,z4,z5,z6])],[(0,[z129,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z131]),(0,[z0,z1,z2,z4,z5,z6,z132]),(0,[z0,z133,z1,z2,z37,z4,z5]),(0,[z0,z93,z1,z2,z4,z5,z28]),(0,[z134,z0,z1,z2,z4,z5,z6])],[(0,[z17,z0,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z136,z6]),(1,[z0,z137,z1,z2,z4,z5]),(0,[z138,z0,z1,z2,z4,z5,z6]),(1,[z139,z0,z1,z2,z4,z6]),(0,[z1,z8,z2,z140,z4,z5,z6]),(1,[z1,z2,z4,z5,z141,z6])],[(0,[z25,z7,z1,z2,z4,z5,z6]),(0,[z79,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z142,z6]),(0,[z1,z2,z4,z43,z5,z6,z143]),(0,[z0,z68,z1,z2,z69,z5,z6]),(0,[z97,z0,z1,z54,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z77,z6])],[(0,[z0,z144,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z145,z5,z6]),(0,[z1,z2,z40,z4,z5,z146,z6]),(0,[z0,z68,z14,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z147,z6])]],
   [[(0,[z0,z1,z2,z148,z82,z5,z6]),(0,[z149,z0,z1,z2,z4,z5,z6])],[(1,[z7,z1,z2,z37,z5,z6]),(0,[z0,z1,z2,z4,z5,z150,z6]),(0,[z0,z151,z1,z2,z5,z32,z6])],[(0,[z0,z1,z2,z4,z152,z5,z6]),(0,[z0,z1,z2,z4,z153,z5,z6])],[(0,[z154,z0,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z142,z6]),(0,[z63,z1,z2,z4,z43,z5,z6]),(0,[z155,z0,z1,z2,z4,z5,z6]),(0,[z27,z0,z68,z1,z2,z5,z6]),(0,[z0,z156,z1,z2,z4,z5,z6]),(0,[z0,z157,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z158,z6])],[(0,[z159,z7,z1,z2,z4,z5,z6]),(0,[z7,z160,z1,z2,z4,z5,z6]),(0,[z161,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z24,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z162,z6]),(0,[z0,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z163,z6])],[(0,[z0,z1,z2,z164,z4,z5,z6]),(1,[z0,z165,z2,z4,z5,z6]),(0,[z7,z79,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z166,z6]),(0,[z0,z133,z1,z167,z4,z5,z6]),(1,[z0,z93,z1,z2,z5,z28]),(1,[z0,z168,z2,z4,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z169,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z170,z2,z4,z5,z6])],[(0,[z171,z0,z1,z2,z4,z5,z6]),(0,[z7,z18,z1,z2,z4,z5,z6]),(0,[z22,z133,z1,z2,z4,z5,z6]),(0,[z0,z172,z1,z2,z4,z5,z6]),(0,[z0,z173,z1,z2,z4,z5,z6])]],
   [[(0,[z174,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z58,z4,z5,z6]),(0,[z0,z1,z2,z175,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z5,z6]),(0,[z0,z1,z2,z176,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z177,z6]),(0,[z0,z1,z2,z34,z4,z77,z6]),(0,[z0,z1,z2,z178,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z179,z6]),(0,[z180,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z32,z6]),(0,[z22,z0,z1,z2,z4,z5,z6]),(0,[z0,z181,z1,z2,z4,z5,z6]),(0,[z0,z11,z2,z29,z4,z5,z6]),(0,[z0,z68,z2,z4,z5,z44,z6]),(0,[z182,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z183,z6]),(1,[z0,z184,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z185,z6]),(0,[z0,z1,z186,z2,z4,z5,z6])],[(0,[z1,z187,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z188,z6]),(0,[z0,z1,z2,z4,z5,z6,z189])],[(0,[z0,z1,z2,z4,z190,z5,z6]),(0,[z0,z191,z1,z2,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z47,z6]),(0,[z192,z0,z1,z2,z5,z16,z6]),(0,[z0,z193,z1,z2,z4,z5,z6])],[(0,[z0,z194,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z195,z4,z5,z6]),(0,[z0,z196,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z29,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z197]),(0,[z0,z68,z1,z2,z4,z5,z6]),(0,[z198,z0,z1,z2,z4,z5,z6]),(0,[z0,z48,z199,z2,z4,z5,z6])],[(0,[z0,z1,z200,z2,z4,z5,z6]),(0,[z0,z201,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z202,z4,z5,z6]),(0,[z0,z1,z2,z88,z5,z77,z6]),(0,[z0,z1,z2,z4,z5,z203,z6]),(1,[z1,z2,z4,z204,z5,z6])],[(0,[z22,z205,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z206,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z207]),(0,[z0,z1,z2,z4,z5,z208,z6])]],
   [[(0,[z0,z1,z2,z4,z209,z5,z6]),(0,[z0,z1,z2,z148,z4,z5,z6]),(0,[z0,z1,z54,z4,z12,z5,z6]),(0,[z0,z184,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z210,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z211,z6]),(0,[z7,z1,z2,z40,z4,z5,z6]),(1,[z1,z2,z212,z4,z5,z6]),(0,[z0,z93,z35,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z213,z5,z6]),(0,[z0,z11,z1,z29,z4,z5,z6]),(0,[z0,z1,z8,z2,z47,z5,z6]),(0,[z0,z214,z1,z2,z4,z5,z6])],[(0,[z215,z0,z1,z2,z4,z5,z6]),(0,[z81,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z216,z4,z5,z6]),(1,[z0,z1,z2,z5,z217,z6]),(0,[z0,z168,z1,z2,z4,z5,z6])],[(0,[z0,z218,z1,z2,z4,z5,z6]),(0,[z22,z9,z1,z2,z4,z5,z6]),(0,[z48,z1,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z43,z5,z65,z6]),(0,[z0,z1,z2,z4,z5,z219,z6]),(0,[z0,z220,z1,z2,z4,z5,z6])],[(0,[z19,z1,z2,z4,z43,z5,z6]),(0,[z205,z1,z2,z4,z5,z6,z122]),(0,[z7,z1,z2,z4,z5,z44,z6]),(0,[z1,z2,z29,z40,z4,z5,z6]),(0,[z0,z1,z2,z221,z4,z5,z6])],[(0,[z0,z1,z2,z222,z4,z5,z6]),(0,[z223,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z28,z6]),(0,[z97,z0,z160,z1,z4,z5,z6]),(0,[z0,z224,z1,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z5,z225,z6]),(0,[z0,z1,z2,z4,z5,z226,z6]),(0,[z25,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z227,z2,z4,z5,z6]),(0,[z0,z228,z1,z2,z4,z5,z6])],[(0,[z7,z1,z229,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z97,z22,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z230,z4,z5,z6]),(0,[z0,z1,z231,z2,z4,z5,z6]),(0,[z0,z1,z232,z2,z4,z5,z6]),(1,[z233,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z234,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z235]),(0,[z0,z113,z1,z2,z4,z87,z6]),(0,[z0,z236,z1,z2,z4,z5,z6]),(0,[z0,z1,z8,z21,z4,z5,z6]),(0,[z1,z2,z4,z5,z114,z77,z6])],[(0,[z237,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z238,z2,z4,z5,z6]),(0,[z0,z137,z1,z2,z4,z5,z6]),(0,[z0,z1,z239,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z65,z6]),(0,[z22,z0,z1,z2,z4,z43,z6]),(0,[z240,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z241]),(0,[z233,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z242,z6]),(0,[z0,z1,z243,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z244,z6]),(0,[z113,z1,z2,z40,z4,z5,z6]),(0,[z20,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z245,z5,z6]),(0,[z1,z2,z4,z43,z5,z246,z6]),(0,[z0,z1,z2,z4,z247,z5,z6]),(0,[z0,z23,z1,z2,z88,z5,z6]),(0,[z0,z1,z2,z248,z4,z5,z6]),(0,[z0,z1,z2,z249,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z143]),(0,[z23,z250,z1,z2,z4,z5,z6])],[(0,[z7,z7,z1,z2,z4,z5,z6]),(0,[z1,z54,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z251]),(0,[z0,z252,z1,z4,z5,z32,z6]),(0,[z0,z1,z253,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z254,z6]),(0,[z0,z1,z2,z37,z4,z5,z38])],[(0,[z7,z1,z2,z4,z5,z146,z6]),(0,[z0,z1,z2,z4,z5,z6,z101]),(0,[z1,z2,z4,z5,z28,z242,z6]),(0,[z0,z255,z1,z2,z4,z5,z6])],[(0,[z81,z7,z1,z2,z4,z5,z6]),(0,[z256,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z257,z6]),(0,[z1,z2,z40,z4,z5,z258,z6]),(0,[z0,z1,z2,z4,z5,z6,z259]),(0,[z0,z1,z2,z4,z5,z260,z6]),(0,[z0,z1,z2,z4,z5,z261,z6])],[(0,[z19,z0,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z262,z5,z6]),(0,[z1,z2,z4,z43,z43,z5,z6]),(0,[z1,z2,z4,z5,z146,z6,z122]),(0,[z0,z2,z24,z4,z5,z44,z6]),(0,[z0,z20,z1,z2,z4,z90,z5]),(0,[z0,z133,z1,z2,z4,z5,z44]),(0,[z27,z25,z0,z1,z2,z5,z6]),(0,[z263,z1,z2,z4,z88,z5,z6])]],
   [[(0,[z264,z0,z1,z2,z4,z5,z6]),(0,[z7,z1,z265,z2,z4,z5,z6]),(0,[z22,z22,z1,z2,z4,z5,z6]),(0,[z0,z266,z1,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z4,z5,z100]),(0,[z0,z1,z21,z4,z5,z65,z6]),(0,[z0,z267,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z268,z6])],[(1,[z1,z2,z4,z57,z5,z6]),(0,[z0,z1,z2,z4,z5,z269,z6])],[(0,[z7,z19,z1,z2,z4,z5,z6]),(1,[z81,z1,z82,z4,z5,z6]),(0,[z7,z0,z1,z2,z37,z5,z6]),(0,[z109,z1,z2,z40,z4,z5,z6]),(0,[z270,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z271,z5,z6])],[(0,[z22,z1,z14,z2,z4,z5,z6]),(1,[z97,z22,z1,z2,z4,z6]),(0,[z272,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z273,z6])],[(0,[z22,z1,z2,z4,z5,z6,z122]),(0,[z1,z2,z4,z43,z5,z77,z6]),(1,[z0,z1,z2,z4,z5,z274]),(0,[z0,z48,z1,z2,z37,z4,z5])],[(0,[z17,z1,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z275,z5,z6]),(0,[z0,z1,z276,z2,z4,z5,z6]),(0,[z0,z20,z160,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z277,z5,z6]),(0,[z0,z1,z13,z2,z4,z5,z6])],[(1,[z17,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z278,z4,z5,z6]),(0,[z0,z1,z2,z4,z279,z5,z6]),(0,[z1,z2,z40,z4,z5,z65,z6]),(0,[z0,z1,z2,z167,z4,z5,z6])],[(0,[z280,z0,z1,z2,z4,z5,z6]),(0,[z281,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z106,z6,z122]),(0,[z282,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z283,z4,z5,z6]),(0,[z0,z1,z54,z2,z34,z4,z6]),(0,[z0,z1,z2,z4,z5,z284,z6]),(0,[z0,z1,z2,z4,z10,z6,z98])]],
   [[(0,[z0,z1,z285,z2,z4,z5,z6]),(0,[z286,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z288,z5,z6]),(0,[z0,z20,z2,z24,z4,z5,z6]),(0,[z289,z0,z1,z2,z4,z5,z6]),(0,[z290,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z291]),(0,[z0,z1,z2,z4,z292,z5,z6])],[(0,[z0,z1,z2,z293,z4,z5,z6]),(0,[z68,z1,z2,z40,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z77,z6]),(1,[z0,z294,z1,z2,z4,z5]),(0,[z295,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z296,z4,z5,z6]),(0,[z0,z1,z297,z2,z4,z5,z6])],[(0,[z17,z0,z11,z2,z4,z5,z6]),(0,[z0,z298,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z40,z4,z5,z6]),(0,[z1,z299,z2,z4,z43,z5,z6]),(0,[z0,z20,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z141,z6])],[(0,[z0,z300,z1,z2,z4,z5,z6]),(0,[z1,z14,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z301,z5,z6]),(0,[z0,z1,z2,z4,z302,z5,z6]),(0,[z303,z0,z1,z2,z4,z5,z6]),(0,[z0,z304,z1,z2,z4,z69,z5]),(0,[z0,z1,z2,z5,z260,z32,z6]),(1,[z192,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z305,z6]),(1,[z1,z2,z4,z5,z6,z306]),(0,[z0,z1,z4,z5,z185,z6,z98])],[(1,[z0,z307,z2,z4,z5,z6]),(1,[z308,z0,z1,z2,z4,z6]),(0,[z309,z1,z2,z4,z43,z5,z6]),(0,[z0,z310,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z311,z5,z6])],[(0,[z0,z1,z2,z4,z5,z312,z6]),(0,[z25,z22,z1,z2,z4,z5,z6]),(0,[z0,z313,z1,z2,z4,z5,z6]),(0,[z314,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z315,z6]),(0,[z0,z1,z316,z2,z4,z5,z6])],[(0,[z0,z317,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z318,z4,z5,z6]),(0,[z205,z0,z1,z4,z5,z65,z6]),(0,[z319,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z320,z5,z6]),(0,[z321,z22,z1,z2,z4,z5,z6]),(0,[z0,z2,z29,z4,z5,z44,z6]),(0,[z0,z68,z23,z2,z4,z5,z6]),(0,[z322,z113,z1,z2,z4,z5,z6]),(0,[z0,z323,z1,z2,z4,z5,z6])],[(0,[z22,z1,z2,z24,z4,z5,z6]),(0,[z22,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z324,z5,z6]),(0,[z325,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z34,z4,z311,z5,z6])]],
   [[(0,[z22,z309,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z91,z6]),(0,[z326,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z327,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z328]),(0,[z0,z193,z1,z2,z4,z5,z77]),(1,[z263,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z329,z6])],[(0,[z1,z2,z40,z4,z5,z6,z122]),(0,[z0,z1,z2,z4,z5,z45,z6]),(0,[z0,z1,z2,z4,z330,z5,z6]),(0,[z139,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z331,z6])],[(0,[z0,z1,z2,z4,z5,z332,z6]),(0,[z7,z133,z1,z2,z4,z5,z6]),(0,[z23,z1,z2,z40,z4,z5,z6]),(0,[z31,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z333])],[(0,[z25,z67,z0,z1,z2,z5,z6]),(0,[z22,z1,z2,z4,z69,z5,z6]),(0,[z63,z0,z1,z13,z2,z4,z5]),(0,[z334,z0,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z13,z4,z5,z6])],[(0,[z0,z1,z2,z4,z335,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z174,z0,z1,z2,z4,z5,z6]),(0,[z22,z181,z1,z2,z4,z5,z6]),(0,[z22,z0,z1,z54,z2,z4,z6]),(1,[z250,z1,z2,z4,z5,z6])],[(0,[z1,z2,z82,z40,z4,z5,z6]),(1,[z0,z2,z4,z5,z336,z6]),(1,[z0,z1,z2,z4,z337,z5]),(0,[z0,z338,z1,z2,z4,z5,z6])],[(0,[z1,z135,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z56,z82,z4,z6]),(0,[z0,z1,z339,z2,z4,z5,z6]),(0,[z0,z160,z1,z4,z12,z5,z6])],[(0,[z340,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z246,z6]),(0,[z27,z0,z113,z1,z2,z4,z6]),(0,[z0,z48,z1,z2,z4,z5,z65]),(0,[z341,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z342,z1,z2,z4,z5,z6]),(0,[z22,z68,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z343,z4,z5,z6]),(0,[z0,z68,z1,z2,z24,z5,z6]),(0,[z0,z2,z4,z5,z102,z77,z6])],[(0,[z22,z1,z200,z2,z4,z5,z6]),(0,[z0,z1,z2,z344,z4,z5,z6]),(0,[z0,z20,z35,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z345]),(0,[z0,z1,z346,z2,z4,z5,z6])],[(0,[z7,z205,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z44,z6]),(0,[z27,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z347,z5,z6]),(0,[z0,z1,z2,z4,z5,z348,z6]),(0,[z0,z93,z1,z2,z4,z90,z5])],[(0,[z19,z0,z135,z2,z4,z5,z6]),(0,[z317,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z349,z5,z6]),(0,[z0,z304,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z43,z5,z6]),(0,[z0,z160,z1,z21,z4,z5,z6]),(0,[z0,z1,z2,z4,z247,z69,z6]),(0,[z0,z20,z93,z1,z2,z4,z5]),(1,[z350,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z351,z6]),(0,[z0,z1,z2,z4,z352,z6,z38]),(0,[z94,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z90,z98])],[(0,[z205,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z40,z5,z6]),(0,[z0,z294,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z46,z5,z6])],[(0,[z280,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z353,z6]),(0,[z0,z354,z1,z2,z4,z5,z6]),(1,[z0,z1,z54,z4,z12,z6]),(1,[z0,z1,z2,z4,z352,z6])],[(0,[z67,z0,z1,z2,z4,z5,z6]),(0,[z7,z9,z1,z2,z4,z5,z6]),(0,[z22,z113,z1,z2,z4,z5,z6]),(0,[z0,z1,z355,z2,z4,z5,z6]),(0,[z0,z1,z356,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z357,z2,z4,z5,z6]),(0,[z0,z358,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z359]),(0,[z0,z1,z2,z4,z360,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z361]),(0,[z109,z27,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z362,z5,z6]),(0,[z0,z363,z1,z2,z4,z5,z6])],[(0,[z133,z1,z2,z40,z4,z5,z6]),(1,[z0,z224,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z364,z47,z6]),(1,[z0,z365,z2,z4,z5,z6])],[(0,[z309,z1,z2,z82,z4,z5,z6]),(0,[z308,z0,z1,z2,z82,z4,z6]),(0,[z366,z1,z8,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z141,z16,z6]),(0,[z0,z1,z2,z4,z367,z5,z6])],[(0,[z368,z0,z1,z2,z4,z5,z6]),(0,[z1,z13,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z43,z5,z6,z101]),(0,[z0,z1,z2,z4,z5,z6,z369]),(0,[z0,z370,z1,z2,z4,z5,z6])],[(0,[z205,z0,z1,z187,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z65,z6]),(0,[z0,z1,z2,z371,z4,z5,z6]),(0,[z0,z1,z2,z372,z4,z5,z6]),(0,[z0,z1,z373,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z374,z6]),(1,[z0,z48,z1,z4,z5,z65]),(0,[z27,z0,z1,z2,z5,z77,z6])],[(0,[z0,z1,z375,z2,z4,z5,z6]),(0,[z27,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z5,z6,z101]),(0,[z0,z1,z13,z2,z37,z4,z5]),(0,[z0,z93,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z6,z98])],[(0,[z0,z376,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z242,z6])],[(0,[z0,z1,z135,z2,z4,z5,z6]),(1,[z377,z1,z2,z4,z5,z6]),(0,[z93,z1,z2,z40,z4,z5,z6]),(0,[z9,z1,z2,z40,z4,z5,z6]),(0,[z1,z8,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z378,z4,z69,z5]),(0,[z0,z48,z1,z2,z4,z5,z44]),(0,[z97,z0,z1,z21,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z102,z6])]],
   [[(0,[z67,z0,z1,z2,z40,z5,z6]),(0,[z22,z1,z2,z4,z5,z6,z101]),(0,[z0,z1,z2,z4,z5,z379,z6]),(0,[z0,z48,z1,z2,z4,z5,z100])],[(0,[z0,z1,z2,z4,z5,z6,z380]),(1,[z25,z7,z1,z2,z5,z6]),(0,[z1,z2,z24,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z87,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z381]),(1,[z0,z2,z4,z5,z382,z6])],[(0,[z1,z2,z4,z5,z74,z32,z6]),(0,[z0,z20,z1,z2,z37,z4,z5]),(0,[z25,z0,z1,z4,z5,z65,z6]),(1,[z0,z1,z8,z21,z5,z6])],[(0,[z0,z1,z383,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z384,z6]),(0,[z385,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z40,z4,z5,z6]),(0,[z7,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z386,z6]),(0,[z0,z387,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z388,z5,z6]),(0,[z1,z13,z373,z2,z4,z5,z6]),(0,[z27,z0,z1,z2,z37,z5,z6])],[(0,[z389,z0,z1,z2,z4,z5,z6]),(0,[z390,z0,z1,z2,z82,z5,z6]),(0,[z391,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z4,z5,z28])],[(0,[z81,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z392,z4,z5,z6])],[(0,[z270,z0,z1,z2,z4,z5,z6]),(0,[z7,z1,z14,z2,z4,z5,z6]),(0,[z97,z9,z0,z1,z2,z4,z6]),(0,[z309,z0,z1,z2,z4,z5,z146]),(0,[z0,z393,z1,z2,z4,z5,z6]),(0,[z0,z310,z1,z2,z4,z69,z6]),(0,[z0,z1,z2,z4,z5,z394,z6]),(0,[z0,z79,z1,z2,z34,z4,z6]),(1,[z0,z1,z2,z4,z364,z6]),(0,[z395,z0,z1,z2,z4,z5,z6])],[(0,[z7,z23,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z122]),(0,[z0,z1,z2,z4,z337,z5,z6])]],
   [[(0,[z0,z1,z187,z2,z4,z5,z6]),(0,[z22,z1,z13,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z396,z6]),(0,[z0,z68,z2,z4,z87,z5,z6]),(1,[z0,z79,z2,z4,z32,z6]),(0,[z97,z0,z1,z4,z5,z16,z6]),(0,[z0,z1,z2,z4,z5,z6,z98])],[(0,[z0,z397,z1,z2,z4,z5,z6]),(0,[z11,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z398,z4,z5,z6]),(0,[z0,z399,z1,z2,z4,z5,z6]),(1,[z341,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z400,z5,z6]),(0,[z0,z1,z2,z82,z4,z5,z6]),(1,[z0,z1,z2,z148,z5,z6]),(0,[z377,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z401,z6]),(0,[z1,z2,z37,z40,z4,z5,z6]),(0,[z340,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z402,z4,z5,z6]),(0,[z0,z403,z1,z2,z4,z5,z6]),(0,[z0,z68,z2,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z404,z5,z6]),(0,[z0,z15,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z306,z98])],[(0,[z0,z1,z2,z4,z405,z5,z6]),(0,[z97,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z142,z6]),(0,[z22,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z406,z6]),(0,[z0,z11,z160,z2,z4,z5,z6]),(0,[z0,z407,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z408,z5,z6]),(1,[z1,z2,z55,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z409,z6]),(0,[z7,z1,z2,z4,z5,z77,z6]),(0,[z0,z1,z2,z4,z5,z6,z410]),(0,[z0,z1,z2,z4,z5,z411,z6]),(0,[z0,z412,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z413,z5,z6])],[(0,[z1,z2,z40,z4,z5,z6,z101]),(0,[z22,z20,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z414,z6]),(0,[z0,z1,z2,z415,z4,z5,z6]),(0,[z27,z0,z1,z2,z34,z5,z6]),(1,[z0,z193,z1,z2,z4,z5])],[(0,[z17,z1,z2,z40,z4,z5,z6]),(1,[z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z6,z100]),(0,[z0,z1,z2,z416,z4,z5,z6]),(0,[z0,z11,z2,z24,z4,z5,z6]),(1,[z0,z1,z4,z417,z5,z6]),(0,[z0,z1,z54,z2,z4,z16,z6]),(0,[z0,z1,z13,z2,z4,z5,z101])],[(0,[z0,z418,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z378,z4,z5,z6]),(0,[z0,z113,z1,z2,z4,z5,z6]),(0,[z419,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z205,z1,z2,z4,z43,z5,z6]),(1,[z309,z1,z2,z4,z5,z146]),(0,[z0,z11,z1,z2,z4,z5,z6]),(0,[z0,z133,z1,z170,z4,z5,z6]),(0,[z97,z0,z1,z2,z34,z4,z6]),(0,[z0,z1,z13,z2,z4,z5,z65])],[(0,[z0,z420,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z311,z5,z6])],[(0,[z321,z0,z1,z2,z4,z5,z6]),(0,[z205,z0,z1,z13,z4,z5,z6]),(0,[z7,z1,z2,z24,z4,z5,z6]),(0,[z7,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z421,z5,z6]),(0,[z0,z1,z2,z422,z4,z5,z6])],[(0,[z7,z309,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z6,z100]),(0,[z0,z1,z2,z4,z5,z74,z6]),(0,[z0,z1,z4,z12,z5,z16,z6])],[(0,[z0,z1,z2,z4,z423,z5,z6]),(0,[z1,z2,z4,z90,z43,z5,z6]),(1,[z0,z1,z2,z5,z166,z6]),(0,[z309,z0,z1,z13,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z424]),(0,[z0,z1,z425,z2,z4,z5,z6]),(0,[z426,z0,z1,z2,z4,z5,z6]),(0,[z427,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z428,z6]),(0,[z0,z429,z1,z2,z4,z5,z6])],[(0,[z0,z430,z1,z2,z4,z5,z6]),(0,[z0,z1,z299,z2,z4,z5,z6]),(0,[z0,z431,z1,z2,z4,z5,z6]),(0,[z0,z1,z432,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z433,z6]),(0,[z0,z1,z2,z4,z5,z6,z434]),(0,[z0,z1,z13,z2,z4,z90,z5]),(0,[z27,z0,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z69,z5,z6]),(0,[z97,z7,z1,z2,z4,z5,z6]),(0,[z22,z0,z1,z2,z4,z142,z6]),(0,[z0,z2,z4,z5,z382,z16,z6])],[(0,[z0,z1,z2,z4,z5,z435,z6]),(1,[z7,z1,z2,z40,z5,z6]),(0,[z159,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z436,z6]),(0,[z0,z1,z2,z4,z5,z6,z437]),(0,[z0,z1,z2,z438,z4,z5,z6]),(1,[z419,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z439,z5,z6]),(0,[z0,z440,z1,z2,z4,z5,z6]),(0,[z0,z441,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z108,z5,z6]),(0,[z0,z1,z442,z2,z4,z5,z6])],[(0,[z17,z7,z1,z2,z4,z5,z6]),(0,[z7,z0,z1,z8,z2,z5,z6])],[(0,[z0,z113,z1,z2,z4,z32,z6]),(0,[z0,z1,z2,z5,z158,z6,z98])],[(0,[z0,z1,z2,z4,z5,z6,z443]),(0,[z1,z187,z2,z82,z4,z5,z6]),(0,[z0,z1,z2,z4,z444,z5,z6]),(0,[z7,z68,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z301,z5,z6]),(0,[z22,z1,z2,z343,z4,z5,z6]),(0,[z0,z445,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z446]),(0,[z0,z447,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z448,z5,z6])],[(0,[z205,z309,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z449]),(0,[z0,z1,z2,z5,z166,z6,z122]),(0,[z0,z450,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z451,z5,z6]),(1,[z70,z1,z2,z4,z5,z6])],[(0,[z0,z452,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z453,z5,z6]),(0,[z377,z27,z1,z2,z4,z5,z6]),(0,[z27,z0,z1,z2,z4,z88,z6]),(0,[z0,z1,z2,z4,z454,z5,z6])],[(0,[z0,z1,z2,z99,z4,z5,z6]),(0,[z0,z1,z2,z4,z91,z6,z122]),(0,[z0,z1,z2,z4,z5,z6,z455])],[(0,[z17,z19,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z43,z5,z6]),(0,[z0,z160,z2,z4,z5,z44,z6]),(0,[z0,z1,z2,z456,z4,z5,z6]),(0,[z0,z1,z2,z4,z457,z5,z6]),(0,[z0,z1,z2,z4,z364,z5,z6]),(0,[z0,z1,z2,z4,z458,z5,z6])]],
   [[(0,[z19,z0,z11,z2,z4,z5,z6]),(0,[z459,z0,z1,z2,z4,z5,z6]),(0,[z309,z1,z2,z40,z4,z5,z6]),(0,[z63,z0,z1,z2,z4,z5,z146]),(0,[z0,z160,z1,z29,z4,z5,z6]),(0,[z0,z1,z460,z2,z4,z5,z6]),(0,[z461,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z203])],[(0,[z0,z1,z2,z462,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z41,z6]),(0,[z0,z160,z1,z14,z4,z5,z6]),(0,[z463,z0,z1,z2,z4,z5,z6]),(0,[z464,z1,z54,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z465,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z466])],[(0,[z81,z0,z1,z4,z5,z65,z6]),(0,[z467,z0,z1,z2,z4,z5,z6]),(0,[z9,z0,z1,z2,z4,z5,z6])],[(1,[z0,z304,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z468,z5,z6]),(0,[z0,z1,z469,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z470,z5,z6]),(0,[z67,z0,z1,z8,z2,z5,z6]),(0,[z0,z1,z2,z4,z471,z5,z6]),(0,[z0,z1,z2,z4,z62,z5,z6]),(0,[z0,z160,z1,z2,z4,z5,z472]),(0,[z0,z1,z243,z4,z5,z6,z98])],[(0,[z0,z1,z2,z4,z5,z6,z473]),(0,[z7,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z396,z6]),(0,[z0,z20,z2,z4,z87,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z235]),(0,[z1,z2,z4,z43,z5,z379,z6]),(0,[z1,z2,z4,z279,z43,z5,z6]),(0,[z0,z20,z1,z2,z4,z5,z100])],[(0,[z0,z1,z2,z4,z5,z474,z6]),(0,[z0,z1,z2,z4,z475,z5,z6]),(1,[z0,z476,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z472]),(0,[z0,z1,z2,z4,z477,z5,z6]),(0,[z50,z1,z2,z4,z10,z5,z6])]],
   [[(0,[z0,z1,z2,z478,z4,z5,z6]),(0,[z22,z93,z1,z2,z4,z5,z6]),(1,[z0,z1,z170,z4,z5,z6]),(1,[z97,z0,z1,z4,z16,z6]),(0,[z0,z479,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z142,z6]),(0,[z0,z68,z1,z2,z88,z5,z6])],[(0,[z22,z1,z135,z2,z4,z5,z6]),(0,[z103,z1,z2,z40,z4,z5,z6]),(0,[z0,z480,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z481,z5,z6]),(0,[z0,z20,z68,z2,z4,z5,z6]),(1,[z0,z1,z2,z378,z4,z5]),(0,[z0,z482,z1,z2,z4,z5,z6])],[(0,[z1,z2,z82,z4,z5,z6,z122]),(0,[z7,z1,z2,z4,z5,z6,z101]),(0,[z22,z0,z1,z2,z4,z90,z6]),(0,[z0,z1,z2,z483,z4,z5,z6]),(0,[z25,z0,z160,z1,z4,z5,z6]),(0,[z484,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z100]),(0,[z0,z1,z2,z4,z5,z6,z38])],[(0,[z7,z1,z2,z4,z5,z257,z6]),(0,[z1,z2,z40,z4,z43,z5,z6]),(0,[z22,z1,z2,z4,z87,z5,z6]),(0,[z27,z22,z1,z2,z4,z5,z6]),(0,[z25,z1,z2,z4,z43,z5,z6]),(0,[z309,z1,z2,z4,z5,z146,z6])],[(0,[z17,z0,z2,z4,z5,z44,z6]),(0,[z0,z485,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z260,z6]),(0,[z0,z486,z1,z2,z4,z5,z6])],[(0,[z487,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z6,z98]),(1,[z63,z1,z2,z4,z5,z122]),(0,[z0,z1,z2,z4,z488,z5,z6]),(0,[z0,z1,z2,z4,z5,z203,z77])],[(0,[z0,z1,z2,z489,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z269,z6]),(0,[z0,z1,z2,z4,z5,z490,z6])]],
   [[(0,[z491,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z5,z6])],[(0,[z0,z492,z1,z2,z4,z5,z6]),(0,[z81,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z77,z6]),(0,[z1,z2,z21,z4,z43,z5,z6]),(0,[z493,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z494,z6])],[(0,[z0,z1,z2,z4,z5,z6,z495]),(0,[z496,z0,z1,z2,z4,z5,z6]),(0,[z0,z79,z2,z4,z5,z32,z6]),(0,[z0,z1,z2,z4,z5,z497,z6]),(0,[z25,z0,z1,z2,z88,z5,z6]),(1,[z0,z1,z4,z5,z498,z6])],[(1,[z205,z1,z187,z4,z5,z6]),(0,[z22,z1,z187,z2,z4,z5,z6]),(0,[z7,z1,z13,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z6,z98]),(0,[z0,z1,z2,z4,z88,z5,z6]),(0,[z499,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z500,z5,z6])],[(0,[z22,z1,z2,z82,z4,z5,z6]),(0,[z7,z39,z1,z2,z4,z5,z6]),(0,[z103,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z501,z6]),(0,[z0,z1,z2,z4,z5,z502,z6]),(0,[z503,z23,z1,z2,z4,z5,z6]),(0,[z0,z184,z2,z4,z5,z6,z38])],[(0,[z0,z1,z238,z2,z82,z4,z5]),(0,[z0,z137,z1,z2,z82,z4,z5]),(0,[z0,z1,z2,z4,z504,z5,z6]),(1,[z503,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z2,z21,z5,z6]),(0,[z0,z1,z2,z5,z217,z16,z6]),(0,[z0,z505,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z204,z5,z6])],[(0,[z81,z205,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z411,z6]),(0,[z22,z0,z1,z2,z4,z10,z6]),(0,[z506,z0,z1,z2,z4,z5,z6]),(0,[z79,z1,z2,z4,z43,z5,z6]),(0,[z113,z266,z1,z2,z4,z5,z6]),(0,[z97,z25,z0,z1,z4,z5,z6]),(0,[z0,z507,z1,z2,z4,z5,z6])]],
   [[(0,[z81,z0,z1,z187,z4,z5,z6]),(0,[z7,z20,z1,z2,z4,z5,z6]),(0,[z0,z1,z29,z4,z5,z65,z6]),(0,[z350,z1,z2,z4,z47,z5,z6])],[(0,[z0,z1,z307,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z87,z5,z6]),(0,[z377,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z212,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z508]),(1,[z71,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z509]),(0,[z63,z1,z2,z40,z4,z5,z6]),(1,[z1,z2,z140,z4,z5,z6]),(1,[z464,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z65,z284,z6]),(0,[z263,z0,z1,z2,z4,z5,z6])],[(0,[z286,z0,z1,z2,z4,z5,z6]),(0,[z0,z510,z1,z2,z4,z5,z6]),(1,[z7,z1,z8,z2,z5,z6]),(0,[z1,z2,z40,z4,z69,z5,z6]),(1,[z1,z2,z4,z61,z5,z6]),(0,[z22,z11,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z511,z5,z6]),(0,[z0,z512,z1,z2,z4,z5,z6])],[(0,[z513,z0,z1,z2,z4,z5,z6]),(0,[z0,z79,z113,z2,z4,z5,z6]),(1,[z27,z0,z1,z2,z77,z6])],[(0,[z1,z2,z489,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z514,z6]),(0,[z0,z1,z2,z4,z12,z5,z6])],[(0,[z515,z0,z1,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z516,z6]),(0,[z0,z307,z2,z82,z4,z5,z6]),(0,[z22,z67,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z517,z6]),(1,[z1,z2,z4,z5,z114,z6]),(0,[z1,z2,z4,z88,z5,z183,z6])],[(0,[z518,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z87,z43,z5,z6]),(0,[z0,z519,z1,z2,z4,z5,z6]),(0,[z97,z0,z1,z2,z4,z16,z6]),(0,[z0,z2,z4,z5,z315,z6,z38])]],
   [[(0,[z109,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z45,z6,z122]),(0,[z0,z1,z2,z4,z5,z6,z520]),(0,[z0,z1,z54,z2,z4,z5,z6]),(0,[z27,z0,z1,z54,z2,z4,z6])],[(0,[z319,z0,z1,z2,z4,z5,z6]),(0,[z1,z187,z2,z40,z4,z5,z6]),(0,[z97,z0,z11,z1,z4,z5,z6]),(0,[z0,z14,z2,z24,z4,z5,z6]),(1,[z521,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z417,z69,z5,z6]),(0,[z0,z1,z2,z4,z5,z522,z6]),(0,[z0,z294,z1,z2,z4,z5,z32]),(0,[z0,z1,z2,z4,z5,z523,z6])],[(0,[z0,z1,z2,z4,z5,z6,z524]),(0,[z0,z1,z2,z4,z5,z336,z6]),(0,[z0,z525,z1,z2,z4,z5,z6]),(0,[z526,z0,z1,z2,z4,z5,z6]),(0,[z0,z151,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z8,z4,z5,z6]),(0,[z0,z1,z8,z2,z4,z5,z6]),(0,[z27,z0,z1,z8,z2,z5,z6]),(0,[z0,z1,z2,z4,z527,z5,z6]),(0,[z0,z1,z2,z528,z4,z5,z6])],[(0,[z0,z1,z2,z529,z4,z5,z6]),(0,[z160,z1,z2,z4,z43,z5,z6]),(0,[z0,z14,z2,z4,z87,z5,z6]),(0,[z0,z252,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z21,z4,z5,z6])],[(0,[z7,z0,z1,z2,z475,z5,z6]),(0,[z0,z1,z530,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z531,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z532]),(0,[z0,z1,z2,z4,z533,z5,z6])],[(0,[z534,z0,z1,z2,z4,z5,z6]),(0,[z0,z165,z1,z2,z4,z5,z6]),(0,[z63,z7,z1,z2,z4,z5,z6]),(0,[z0,z1,z535,z2,z4,z5,z6]),(0,[z0,z1,z54,z2,z4,z12,z6]),(0,[z0,z1,z536,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z5,z6]),(0,[z0,z35,z1,z2,z4,z5,z6])],[(0,[z537,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z538,z4,z5,z6,z122]),(0,[z0,z1,z2,z4,z5,z32,z6]),(0,[z0,z1,z2,z539,z4,z5,z6]),(1,[z0,z236,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z540]),(0,[z192,z0,z1,z2,z4,z5,z6]),(0,[z0,z365,z2,z4,z5,z65,z6]),(0,[z0,z35,z1,z2,z4,z10,z5])],[(0,[z0,z1,z541,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z6,z449]),(0,[z0,z1,z2,z542,z4,z5,z6]),(0,[z543,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z352,z5,z6]),(0,[z544,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z453,z43,z5,z6]),(0,[z0,z1,z545,z2,z4,z5,z6]),(0,[z0,z546,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z547,z6]),(0,[z0,z93,z1,z13,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z548,z6])],[(0,[z18,z1,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z57,z5,z6]),(0,[z0,z1,z2,z4,z5,z549,z6]),(1,[z0,z252,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z273,z77,z6])],[(0,[z205,z0,z1,z82,z4,z5,z6]),(0,[z7,z1,z2,z4,z43,z5,z6]),(0,[z1,z2,z40,z4,z4,z5,z6]),(0,[z0,z1,z538,z2,z4,z5,z6]),(0,[z0,z1,z2,z550,z4,z5,z6]),(0,[z551,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z552,z5,z6]),(1,[z0,z49,z2,z4,z5,z6]),(0,[z0,z1,z553,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z10,z90,z5]),(0,[z0,z1,z2,z554,z4,z5,z6])],[(0,[z555,z0,z1,z2,z4,z5,z6]),(0,[z85,z7,z1,z2,z4,z5,z6]),(0,[z48,z1,z2,z40,z4,z5,z6]),(1,[z0,z173,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z498,z6,z38])],[(0,[z19,z1,z2,z40,z4,z5,z6]),(0,[z81,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z5,z16,z6])],[(0,[z103,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z556,z6]),(0,[z9,z0,z1,z54,z2,z4,z6]),(0,[z0,z1,z557,z2,z4,z5,z6]),(0,[z558,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z559,z5,z6]),(0,[z0,z133,z2,z4,z5,z44,z6]),(0,[z0,z1,z2,z34,z4,z88,z6]),(0,[z0,z1,z2,z37,z4,z5,z6])],[(0,[z81,z0,z1,z13,z4,z5,z6]),(0,[z1,z2,z29,z4,z43,z5,z6]),(0,[z1,z2,z4,z560,z69,z5,z6]),(0,[z0,z561,z1,z2,z4,z5,z6]),(0,[z366,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z562,z5,z6]),(0,[z67,z0,z1,z2,z475,z5,z6]),(0,[z0,z223,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z471,z5,z6]),(0,[z0,z20,z2,z4,z5,z6,z100]),(0,[z0,z1,z2,z4,z563,z5,z6])]],
   [[(0,[z0,z1,z564,z2,z4,z5,z6]),(0,[z565,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z316,z4,z5,z6])],[(0,[z412,z1,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z43,z5,z6,z38]),(0,[z0,z476,z2,z4,z5,z6,z122]),(0,[z0,z1,z2,z4,z566,z5,z6]),(1,[z1,z2,z4,z5,z183,z6]),(0,[z0,z1,z2,z4,z5,z567,z6])],[(0,[z0,z1,z2,z4,z5,z568,z6]),(0,[z22,z1,z2,z4,z475,z5,z6]),(0,[z149,z1,z2,z40,z4,z5,z6]),(0,[z0,z569,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z570,z6]),(0,[z0,z1,z2,z571,z4,z5,z6]),(0,[z0,z113,z2,z4,z87,z5,z6]),(0,[z0,z93,z133,z1,z2,z4,z5]),(1,[z1,z2,z4,z5,z6,z189])],[(0,[z7,z93,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z475,z43,z5,z6]),(0,[z1,z54,z2,z40,z4,z5,z6]),(0,[z113,z1,z2,z4,z43,z5,z6]),(0,[z20,z1,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z10,z43,z5,z6]),(0,[z0,z11,z2,z4,z87,z5,z6]),(0,[z0,z1,z2,z4,z572,z5,z6]),(0,[z0,z1,z2,z4,z337,z5,z32]),(0,[z0,z2,z4,z451,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z6,z306])],[(0,[z0,z1,z2,z4,z5,z6,z573]),(1,[z322,z1,z2,z4,z5,z6]),(0,[z0,z574,z1,z2,z4,z5,z6])],[(0,[z7,z1,z135,z2,z4,z5,z6]),(0,[z575,z0,z1,z2,z4,z5,z6]),(0,[z67,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z576,z5,z6]),(0,[z0,z1,z2,z4,z577,z5,z6]),(0,[z578,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z579]),(0,[z0,z1,z2,z4,z10,z5,z6])],[(0,[z25,z7,z0,z1,z2,z5,z6]),(0,[z518,z22,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z6,z38]),(0,[z0,z1,z2,z4,z580,z5,z6]),(0,[z25,z0,z1,z2,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z382,z6]),(0,[z0,z1,z2,z4,z5,z6,z581])],[(1,[z390,z0,z1,z2,z5,z6]),(0,[z390,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z56,z4,z5,z6]),(0,[z7,z1,z2,z4,z87,z5,z6]),(0,[z309,z0,z48,z1,z2,z4,z5]),(0,[z0,z35,z133,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z47,z5,z6]),(0,[z0,z582,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z583,z6]),(0,[z0,z11,z68,z2,z4,z5,z6]),(0,[z0,z160,z14,z2,z4,z5,z6]),(0,[z584,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z585,z6]),(1,[z0,z1,z2,z4,z586,z6]),(0,[z0,z168,z2,z4,z5,z6,z98])],[(0,[z0,z1,z2,z4,z5,z587,z6]),(0,[z588,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z88,z5,z6]),(0,[z0,z79,z14,z2,z4,z5,z6]),(0,[z0,z68,z79,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z417,z5,z6]),(1,[z0,z2,z4,z5,z118,z6]),(1,[z0,z1,z243,z4,z5,z6]),(0,[z0,z589,z1,z2,z4,z5,z6])],[(0,[z17,z0,z20,z2,z4,z5,z6]),(0,[z22,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z258,z6]),(0,[z22,z1,z2,z4,z90,z5,z6]),(0,[z109,z1,z2,z4,z43,z5,z6]),(0,[z0,z590,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z591]),(0,[z70,z0,z1,z2,z4,z5,z6]),(0,[z0,z592,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z189,z38]),(0,[z0,z1,z316,z4,z5,z6,z38])],[(0,[z0,z1,z2,z593,z4,z5,z6]),(0,[z0,z250,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z594,z5,z6]),(1,[z0,z595,z1,z2,z4,z5]),(0,[z0,z1,z596,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z597,z6]),(0,[z0,z1,z2,z4,z5,z598,z6])],[(0,[z0,z240,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z599,z6]),(0,[z503,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z600,z2,z4,z5,z6])],[(0,[z7,z1,z187,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z98]),(0,[z22,z1,z2,z4,z88,z5,z6]),(0,[z0,z1,z2,z4,z5,z601,z6]),(0,[z0,z476,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z602,z6]),(0,[z0,z1,z2,z4,z5,z603,z6]),(0,[z0,z365,z1,z2,z4,z5,z6])],[(0,[z0,z604,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z605]),(0,[z1,z2,z40,z4,z475,z5,z6]),(0,[z0,z1,z2,z58,z5,z6,z122]),(0,[z0,z23,z1,z2,z69,z5,z6]),(0,[z0,z1,z2,z606,z4,z5,z6]),(0,[z0,z1,z4,z5,z547,z32,z6])]],
   [[(0,[z7,z1,z2,z82,z4,z5,z6]),(0,[z154,z7,z1,z2,z4,z5,z6]),(0,[z607,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z608,z4,z5,z6])],[(0,[z1,z2,z4,z43,z5,z5,z6]),(0,[z0,z1,z2,z4,z206,z5,z6]),(1,[z1,z2,z4,z560,z5,z6]),(0,[z0,z2,z24,z4,z87,z5,z6]),(0,[z341,z1,z2,z4,z5,z6,z98])],[(0,[z0,z1,z609,z2,z4,z5,z6]),(0,[z555,z22,z1,z2,z4,z5,z6]),(0,[z0,z610,z1,z2,z4,z5,z6]),(0,[z68,z1,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z43,z5,z146,z6]),(1,[z0,z1,z538,z4,z5,z6]),(0,[z97,z0,z1,z4,z5,z65,z6]),(0,[z0,z611,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z612,z6])],[(0,[z308,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z6,z100]),(0,[z1,z2,z4,z43,z12,z5,z6]),(0,[z35,z1,z2,z4,z43,z5,z6]),(0,[z0,z2,z24,z4,z69,z5,z6]),(0,[z0,z79,z2,z4,z5,z44,z6]),(0,[z0,z1,z13,z2,z4,z5,z44]),(0,[z0,z1,z2,z88,z5,z28,z6])],[(0,[z0,z1,z2,z4,z613,z5,z6]),(0,[z22,z1,z2,z212,z4,z5,z6]),(0,[z103,z22,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z106,z6]),(0,[z0,z20,z133,z2,z4,z5,z6]),(0,[z0,z1,z614,z2,z4,z5,z6]),(0,[z0,z1,z13,z2,z4,z5,z100]),(0,[z0,z1,z2,z4,z5,z158,z6])],[(0,[z7,z113,z1,z2,z4,z5,z6]),(0,[z377,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z12,z5,z6]),(0,[z0,z35,z1,z2,z37,z4,z5]),(0,[z615,z0,z1,z2,z4,z5,z6])],[(0,[z17,z0,z14,z2,z4,z5,z6]),(0,[z180,z7,z1,z2,z4,z5,z6]),(0,[z7,z11,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z475,z5,z6]),(0,[z22,z1,z2,z4,z5,z5,z6]),(0,[z0,z160,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z616]),(0,[z0,z1,z2,z4,z5,z274,z6]),(0,[z233,z1,z2,z4,z5,z6,z38])],[(0,[z205,z1,z187,z2,z4,z5,z6]),(0,[z1,z2,z462,z40,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z146,z6]),(0,[z0,z79,z1,z2,z4,z5,z6]),(0,[z617,z0,z1,z2,z4,z5,z6]),(0,[z0,z618,z1,z2,z4,z5,z6]),(0,[z0,z173,z1,z2,z4,z47,z5]),(0,[z0,z1,z2,z140,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z619,z6]),(0,[z0,z1,z2,z4,z620,z5,z6])]],
   [[(0,[z0,z1,z621,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z61,z5,z6]),(1,[z22,z1,z54,z2,z4,z6]),(0,[z22,z1,z2,z4,z12,z5,z6]),(0,[z521,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z247,z6]),(1,[z266,z1,z2,z4,z5,z6]),(0,[z0,z622,z1,z2,z4,z5,z6]),(0,[z0,z20,z1,z2,z4,z5,z44]),(0,[z0,z1,z2,z623,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z18,z1,z2,z4,z5,z6]),(0,[z7,z67,z1,z2,z4,z5,z6]),(0,[z0,z236,z2,z4,z47,z5,z6]),(1,[z0,z1,z2,z34,z88,z6])],[(0,[z0,z624,z1,z2,z4,z5,z6]),(0,[z63,z0,z1,z2,z4,z5,z122]),(0,[z0,z1,z2,z4,z5,z625,z6])],[(0,[z19,z0,z2,z4,z5,z44,z6]),(0,[z22,z1,z54,z2,z4,z5,z6]),(0,[z23,z1,z2,z4,z43,z5,z6]),(0,[z0,z79,z1,z2,z4,z87,z6]),(0,[z0,z1,z13,z21,z4,z5,z6]),(0,[z626,z0,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z43,z5,z32,z6]),(0,[z0,z1,z2,z4,z627,z5,z6]),(0,[z0,z628,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z629,z6]),(1,[z290,z1,z2,z4,z5,z6]),(0,[z0,z35,z1,z2,z4,z90,z6])],[(0,[z1,z135,z2,z40,z4,z5,z6]),(1,[z0,z1,z238,z2,z4,z5]),(0,[z22,z1,z8,z2,z4,z5,z6]),(0,[z0,z14,z2,z4,z5,z6,z100]),(0,[z322,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z630,z5,z6]),(0,[z0,z1,z4,z12,z5,z65,z6]),(0,[z0,z1,z2,z631,z4,z5,z6])],[(0,[z1,z2,z82,z4,z43,z5,z6]),(0,[z22,z1,z2,z21,z4,z5,z6]),(0,[z632,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z633,z6]),(1,[z0,z1,z2,z4,z46,z5]),(0,[z0,z1,z2,z4,z634,z5,z6])],[(0,[z0,z1,z2,z635,z4,z5,z6]),(0,[z0,z1,z2,z29,z4,z5,z6]),(0,[z0,z1,z21,z4,z12,z5,z6]),(0,[z0,z636,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z637,z4,z5,z6])]],
   [[(0,[z7,z0,z1,z2,z5,z28,z6]),(0,[z22,z1,z2,z34,z4,z5,z6]),(0,[z22,z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z638,z5,z6]),(0,[z0,z639,z1,z2,z4,z5,z6])],[(0,[z22,z1,z2,z4,z5,z32,z6]),(0,[z63,z0,z48,z1,z2,z4,z5]),(1,[z0,z133,z2,z4,z5,z44]),(0,[z0,z640,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z451,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z641]),(0,[z97,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z642,z6])],[(0,[z537,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z47,z43,z5,z6]),(0,[z1,z2,z4,z43,z5,z16,z6]),(1,[z0,z23,z2,z24,z5,z6]),(0,[z0,z79,z1,z2,z4,z32,z6]),(0,[z0,z1,z643,z2,z4,z5,z6]),(1,[z0,z199,z2,z4,z5,z6]),(0,[z644,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z40,z4,z5,z6]),(0,[z27,z1,z2,z4,z43,z5,z6]),(0,[z645,z0,z1,z2,z4,z5,z6]),(0,[z0,z595,z1,z2,z4,z5,z6]),(0,[z0,z199,z1,z2,z4,z5,z6])],[(0,[z17,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z234,z40,z4,z5,z6]),(0,[z63,z22,z1,z2,z4,z5,z6]),(1,[z25,z0,z1,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z217,z6]),(1,[z0,z1,z13,z4,z5,z101]),(0,[z0,z1,z2,z4,z5,z646,z6])],[(0,[z1,z2,z40,z4,z12,z5,z6]),(0,[z9,z0,z1,z2,z4,z43,z6]),(0,[z0,z1,z647,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z185,z6])],[(0,[z648,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z649,z2,z4,z5,z6]),(0,[z1,z2,z4,z650,z43,z5,z6]),(0,[z0,z20,z79,z2,z4,z5,z6]),(0,[z0,z1,z2,z651,z4,z5,z6]),(0,[z97,z0,z1,z2,z4,z12,z6])],[(0,[z22,z1,z2,z4,z5,z16,z6]),(0,[z9,z0,z1,z2,z4,z142,z6]),(0,[z0,z1,z2,z4,z5,z44,z6]),(0,[z350,z0,z1,z2,z4,z5,z6]),(0,[z464,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z554,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z349,z5,z6]),(0,[z22,z1,z2,z37,z4,z5,z6]),(0,[z63,z1,z2,z4,z5,z6,z122]),(0,[z0,z652,z1,z2,z4,z5,z6]),(0,[z0,z653,z1,z2,z4,z5,z6]),(0,[z0,z654,z1,z2,z4,z5,z6]),(0,[z0,z655,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z10,z6]),(0,[z0,z35,z1,z2,z4,z10,z6])],[(0,[z0,z1,z229,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z274,z16])],[(0,[z18,z1,z2,z40,z4,z5,z6]),(0,[z1,z13,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z6,z524]),(0,[z133,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z656,z5,z6]),(0,[z0,z1,z2,z657,z4,z5,z6]),(0,[z0,z658,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z118,z6,z98])],[(0,[z256,z7,z1,z2,z4,z5,z6]),(0,[z67,z0,z1,z2,z5,z28,z6]),(0,[z1,z2,z40,z21,z4,z5,z6]),(0,[z659,z0,z1,z2,z4,z5,z6]),(0,[z660,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z55,z4,z5,z6]),(0,[z419,z1,z2,z34,z4,z5,z6])],[(1,[z19,z18,z2,z4,z5,z6]),(0,[z624,z1,z2,z4,z43,z5,z6])],[(0,[z7,z1,z2,z4,z475,z5,z6]),(0,[z1,z2,z40,z34,z4,z5,z6]),(0,[z0,z11,z2,z4,z5,z6,z100])],[(0,[z7,z1,z2,z478,z4,z5,z6]),(0,[z0,z1,z661,z2,z4,z5,z6]),(0,[z1,z8,z2,z40,z4,z5,z6]),(0,[z0,z1,z662,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z1,z663,z2,z4,z5,z6]),(0,[z664,z0,z1,z2,z4,z5,z6]),(0,[z0,z665,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z498,z6])],[(0,[z0,z1,z2,z4,z666,z5,z6]),(0,[z160,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z121,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z146,z6]),(0,[z0,z1,z2,z4,z5,z6,z667]),(0,[z27,z0,z1,z2,z4,z90,z6])]],
   [[(1,[z22,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z10,z5,z6]),(0,[z9,z1,z2,z4,z43,z5,z6]),(0,[z93,z1,z2,z4,z43,z5,z6]),(0,[z0,z224,z1,z2,z4,z5,z6]),(0,[z668,z0,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z6,z100]),(0,[z7,z1,z2,z4,z5,z6,z38]),(0,[z0,z93,z1,z2,z5,z28,z6])],[(0,[z0,z1,z265,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z47,z5,z6]),(0,[z1,z2,z24,z4,z43,z5,z6]),(0,[z0,z1,z2,z669,z4,z5,z6])],[(0,[z670,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z6,z98]),(1,[z366,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z671,z6]),(0,[z0,z1,z2,z4,z586,z6,z38]),(0,[z0,z1,z2,z554,z5,z6,z98])],[(0,[z1,z2,z40,z4,z5,z16,z6]),(1,[z1,z2,z4,z43,z5,z6]),(1,[z9,z1,z2,z4,z43,z6]),(0,[z63,z309,z1,z2,z4,z5,z6]),(0,[z0,z93,z1,z2,z4,z5,z38])],[(0,[z0,z1,z2,z672,z4,z5,z6]),(0,[z19,z18,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z673]),(0,[z0,z1,z2,z37,z4,z90,z5])],[(0,[z674,z0,z1,z2,z4,z5,z6]),(0,[z81,z0,z1,z82,z4,z5,z6]),(0,[z0,z675,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z90,z5,z6]),(0,[z309,z0,z1,z2,z4,z5,z6]),(0,[z0,z133,z14,z2,z4,z5,z6]),(0,[z0,z676,z1,z2,z4,z5,z6]),(0,[z0,z595,z1,z2,z4,z5,z16])],[(0,[z1,z2,z34,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z677,z5,z6])]],
   [[(0,[z97,z22,z1,z2,z4,z5,z6]),(0,[z0,z11,z1,z14,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z678,z6]),(0,[z0,z1,z2,z4,z108,z5,z6]),(0,[z0,z48,z35,z1,z2,z4,z5])],[(0,[z0,z679,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z88,z5,z6]),(0,[z0,z160,z1,z2,z4,z5,z207]),(0,[z0,z1,z2,z4,z680,z5,z6]),(1,[z0,z310,z1,z2,z4,z6]),(0,[z0,z133,z1,z2,z4,z90,z5]),(0,[z0,z1,z21,z4,z47,z5,z6]),(1,[z0,z592,z2,z4,z5,z6])],[(0,[z11,z1,z2,z4,z43,z5,z6]),(1,[z0,z2,z4,z5,z284,z6])],[(0,[z17,z22,z1,z2,z4,z5,z6]),(0,[z0,z681,z1,z2,z4,z5,z6]),(0,[z1,z2,z37,z4,z43,z5,z6]),(0,[z0,z1,z2,z4,z682,z5,z6]),(0,[z0,z1,z2,z683,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z684,z6]),(0,[z0,z48,z93,z1,z2,z4,z5]),(0,[z27,z0,z1,z2,z4,z10,z6]),(0,[z104,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z685,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z686])],[(0,[z9,z0,z1,z2,z4,z90,z6]),(0,[z97,z1,z2,z4,z43,z5,z6]),(1,[z0,z1,z2,z4,z5,z207]),(1,[z1,z373,z2,z4,z5,z6])],[(0,[z1,z2,z40,z4,z10,z5,z6]),(0,[z0,z1,z2,z687,z4,z5,z6]),(0,[z688,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z689,z5,z6])],[(0,[z0,z1,z2,z4,z650,z5,z6]),(0,[z0,z2,z4,z5,z336,z6,z122]),(0,[z0,z1,z2,z4,z560,z5,z6]),(0,[z97,z0,z1,z13,z4,z5,z6])],[(0,[z17,z1,z2,z4,z43,z5,z6]),(0,[z205,z1,z2,z40,z4,z5,z6]),(0,[z1,z2,z40,z4,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z690,z6]),(0,[z0,z1,z2,z4,z691,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z692]),(1,[z104,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z273,z6])]],
   [[(0,[z0,z693,z1,z2,z4,z5,z6]),(1,[z22,z1,z2,z4,z43,z6]),(0,[z0,z1,z2,z4,z5,z142,z6]),(0,[z694,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z69,z43,z5,z6]),(0,[z0,z1,z2,z4,z695,z5,z6]),(0,[z0,z35,z1,z13,z2,z4,z5]),(0,[z27,z0,z1,z2,z4,z77,z6]),(1,[z0,z2,z4,z5,z315,z6])],[(0,[z0,z165,z2,z82,z4,z5,z6]),(0,[z67,z1,z2,z40,z4,z5,z6]),(0,[z22,z160,z1,z2,z4,z5,z6]),(1,[z0,z11,z29,z4,z5,z6]),(0,[z0,z1,z2,z696,z4,z5,z6])],[(1,[z7,z1,z2,z5,z28,z6]),(0,[z1,z662,z2,z40,z4,z5,z6]),(0,[z22,z79,z1,z2,z4,z5,z6]),(1,[z22,z1,z2,z4,z142,z6]),(0,[z0,z11,z133,z2,z4,z5,z6]),(0,[z521,z1,z2,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z5,z697,z6]),(1,[z0,z1,z167,z4,z5,z6])],[(0,[z7,z1,z2,z4,z12,z5,z6]),(0,[z309,z0,z1,z2,z4,z5,z122]),(0,[z698,z0,z1,z2,z4,z5,z6]),(0,[z0,z20,z2,z29,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z472,z6]),(0,[z0,z1,z2,z4,z5,z6,z699]),(0,[z0,z1,z2,z4,z586,z5,z6])],[(0,[z22,z18,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z5,z6,z122]),(0,[z0,z1,z2,z700,z4,z5,z6]),(0,[z27,z0,z23,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z547,z6]),(0,[z0,z2,z4,z87,z5,z44,z6]),(0,[z0,z133,z1,z2,z4,z5,z6]),(1,[z0,z20,z2,z4,z5,z100]),(0,[z0,z1,z2,z4,z90,z5,z98])],[(0,[z0,z1,z2,z4,z5,z6,z701]),(0,[z693,z1,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z702,z6]),(1,[z31,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z28,z6,z38]),(0,[z1,z2,z4,z10,z204,z5,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z703,z1,z2,z4,z5,z6]),(0,[z7,z1,z54,z2,z4,z5,z6]),(1,[z0,z151,z1,z2,z5,z6]),(0,[z290,z1,z2,z4,z5,z16,z6]),(0,[z0,z48,z1,z13,z4,z5,z6]),(0,[z0,z1,z4,z5,z65,z6,z101]),(0,[z0,z592,z2,z4,z5,z77,z6]),(0,[z0,z1,z2,z4,z704,z5,z6])],[(0,[z0,z705,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z706,z4,z5,z6]),(0,[z0,z1,z13,z29,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z22,z15,z2,z4,z5,z6]),(0,[z22,z1,z4,z5,z45,z6]),(0,[z0,z1,z2,z4,z5,z707]),(0,[z708,z1,z2,z4,z5,z6]),(0,[z0,z2,z709,z4,z5,z6]),(1,[z0,z1,z2,z5,z710])],[(0,[z1,z2,z4,z5,z141,z6]),(0,[z1,z2,z4,z247,z43,z6]),(0,[z0,z310,z23,z1,z2,z6]),(0,[z25,z350,z1,z2,z5,z6])],[(0,[z22,z1,z2,z56,z4,z6]),(0,[z1,z2,z4,z5,z711,z6]),(0,[z0,z2,z4,z5,z712,z6]),(0,[z713,z1,z2,z4,z5,z6]),(0,[z341,z1,z2,z4,z90,z6]),(0,[z714,z1,z2,z5,z158,z6])],[(0,[z7,z652,z1,z2,z5,z6]),(0,[z31,z1,z4,z5,z547,z6]),(0,[z715,z1,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z5,z101])],[(0,[z81,z390,z1,z2,z5,z6]),(0,[z22,z1,z2,z4,z448,z6]),(0,[z716,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z185,z6]),(0,[z1,z2,z4,z5,z717,z6])],[(0,[z22,z68,z2,z69,z5,z6]),(0,[z0,z1,z2,z337,z5,z260]),(0,[z0,z2,z4,z5,z44,z361]),(0,[z0,z595,z1,z2,z5,z217]),(0,[z0,z718,z2,z4,z5,z6]),(0,[z719,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z720]),(0,[z390,z0,z1,z2,z56,z6]),(0,[z68,z2,z69,z43,z5,z6]),(0,[z0,z1,z721,z4,z5,z6])],[(0,[z390,z22,z1,z2,z5,z6]),(0,[z1,z2,z722,z4,z5,z6]),(0,[z68,z2,z560,z69,z5,z6]),(0,[z0,z1,z2,z88,z629,z6]),(0,[z1,z2,z5,z158,z723,z6])],[(0,[z49,z2,z40,z4,z5,z6]),(0,[z1,z724,z4,z43,z5,z6]),(0,[z0,z1,z2,z5,z725,z6])],[(0,[z81,z0,z1,z238,z4,z5]),(0,[z1,z4,z5,z114,z273,z6]),(0,[z0,z93,z1,z2,z5,z28]),(0,[z233,z1,z2,z37,z5,z6])],[(0,[z81,z1,z56,z82,z4,z6]),(0,[z319,z39,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z65,z726])],[(0,[z0,z1,z2,z4,z5,z727]),(0,[z0,z1,z2,z728,z5,z6]),(0,[z0,z4,z5,z45,z336,z6]),(0,[z0,z113,z2,z4,z413,z6]),(0,[z729,z139,z1,z2,z4,z6]),(0,[z1,z2,z34,z88,z183,z6])],[(0,[z81,z1,z343,z4,z5,z6]),(0,[z1,z2,z148,z43,z5,z6]),(0,[z0,z730,z2,z4,z5,z6]),(0,[z1,z2,z4,z731,z5,z6]),(0,[z0,z1,z2,z4,z5,z732]),(0,[z1,z2,z378,z4,z43,z5]),(0,[z733,z1,z2,z4,z5,z6]),(0,[z0,z316,z4,z5,z315,z6])],[(0,[z25,z7,z1,z229,z5,z6]),(0,[z67,z1,z2,z731,z5,z6]),(0,[z0,z184,z2,z4,z5,z6]),(0,[z734,z139,z1,z2,z4,z6])],[(0,[z25,z1,z2,z57,z5,z6]),(0,[z1,z2,z4,z87,z61,z6]),(0,[z2,z40,z4,z5,z315,z6]),(0,[z0,z1,z735,z4,z5,z6]),(0,[z22,z1,z2,z4,z247,z6]),(0,[z0,z68,z2,z288,z5,z6])],[(0,[z1,z2,z4,z736,z5,z6]),(0,[z0,z737,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z738,z6]),(0,[z1,z2,z739,z4,z5,z6]),(0,[z0,z1,z2,z91,z166,z6]),(0,[z0,z1,z4,z5,z740,z6]),(0,[z0,z1,z2,z4,z741,z6])],[(0,[z0,z538,z4,z5,z336,z6]),(0,[z0,z29,z4,z5,z678,z6]),(0,[z1,z316,z4,z5,z6,z189])],[(0,[z300,z1,z2,z4,z43,z6]),(0,[z0,z742,z1,z4,z5,z6]),(0,[z366,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z743,z6]),(0,[z1,z2,z4,z744,z5,z6]),(0,[z745,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z746,z6]),(0,[z310,z1,z2,z4,z43,z6]),(0,[z0,z747,z2,z4,z5,z6]),(0,[z0,z748,z2,z4,z5,z6])],[(0,[z19,z2,z4,z5,z490,z6]),(0,[z749,z1,z2,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z46])],[(0,[z7,z294,z1,z2,z4,z5]),(0,[z1,z4,z43,z5,z273,z6]),(0,[z240,z1,z2,z4,z62,z5])],[(0,[z377,z1,z2,z212,z5,z6]),(0,[z1,z2,z40,z4,z337,z5]),(0,[z0,z1,z2,z4,z5,z750]),(0,[z751,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z752]),(0,[z0,z365,z21,z4,z5,z6])],[(0,[z81,z1,z148,z82,z5,z6]),(0,[z22,z308,z1,z2,z4,z6])],[(0,[z753,z0,z1,z2,z5,z6]),(0,[z0,z754,z2,z4,z5,z6]),(0,[z1,z2,z37,z43,z5,z38]),(0,[z755,z1,z2,z4,z5,z6])],[(0,[z165,z2,z40,z4,z5,z6]),(0,[z0,z2,z4,z756,z5,z6]),(0,[z173,z1,z2,z40,z4,z5]),(0,[z0,z68,z2,z757,z5,z6]),(0,[z0,z1,z2,z4,z5,z726])],[(0,[z0,z758,z2,z4,z5,z6]),(0,[z256,z1,z229,z4,z5,z6]),(0,[z0,z1,z2,z4,z711,z6]),(0,[z0,z1,z4,z247,z417,z6]),(0,[z1,z2,z4,z5,z759,z6]),(0,[z0,z1,z4,z90,z185,z98])],[(0,[z1,z373,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z760,z6]),(0,[z0,z2,z4,z5,z761,z6])],[(0,[z81,z308,z1,z2,z4,z6]),(0,[z308,z1,z2,z4,z6,z122]),(0,[z25,z7,z1,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z762]),(0,[z22,z1,z2,z4,z684,z6]),(0,[z1,z170,z4,z43,z5,z6])],[(0,[z0,z1,z2,z4,z5,z763]),(0,[z0,z238,z307,z2,z4,z5]),(0,[z1,z2,z4,z5,z242,z6]),(0,[z193,z1,z2,z40,z4,z5]),(0,[z0,z1,z764,z4,z5,z6]),(0,[z765,z1,z2,z4,z5,z6]),(0,[z0,z766,z2,z4,z5,z6])],[(0,[z104,z1,z2,z4,z5,z6]),(0,[z67,z1,z2,z5,z242,z6]),(0,[z0,z1,z4,z5,z273,z6]),(0,[z0,z1,z2,z4,z5,z767]),(0,[z768,z1,z2,z4,z5,z6])],[(0,[z1,z2,z40,z4,z352,z6]),(0,[z1,z769,z4,z43,z5,z6]),(0,[z1,z2,z4,z5,z770,z6]),(0,[z0,z1,z4,z771,z5,z6])]],
   [[(0,[z22,z165,z2,z4,z5,z6]),(0,[z168,z2,z4,z43,z5,z6])],[(0,[z7,z1,z2,z4,z337,z5]),(0,[z22,z1,z2,z4,z142,z6]),(0,[z1,z2,z43,z5,z772,z6]),(0,[z0,z2,z773,z4,z5,z6]),(0,[z774,z1,z2,z4,z5,z6]),(0,[z0,z1,z8,z5,z208,z6])],[(0,[z1,z54,z40,z4,z12,z6]),(0,[z139,z22,z1,z2,z4,z6]),(0,[z27,z0,z1,z2,z360,z6]),(0,[z1,z2,z4,z5,z775,z6]),(0,[z350,z173,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z776,z6]),(0,[z0,z505,z1,z2,z4,z90])],[(0,[z174,z1,z2,z212,z5,z6]),(0,[z777,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z778])],[(0,[z7,z1,z2,z4,z779,z6]),(0,[z25,z22,z1,z47,z5,z6]),(0,[z0,z199,z2,z4,z5,z207]),(0,[z780,z1,z13,z2,z5,z6])],[(0,[z236,z2,z4,z43,z5,z6]),(0,[z1,z2,z4,z46,z108,z5])],[(0,[z0,z1,z13,z483,z4,z5]),(0,[z0,z68,z2,z360,z5,z6]),(0,[z645,z0,z20,z2,z4,z5])],[(0,[z0,z781,z1,z2,z4,z6]),(0,[z0,z1,z238,z2,z148,z5]),(0,[z22,z1,z2,z4,z269,z6]),(0,[z151,z1,z2,z40,z5,z6]),(0,[z1,z538,z40,z4,z5,z6]),(0,[z0,z1,z538,z58,z5,z6]),(0,[z0,z1,z4,z5,z782,z6]),(0,[z783,z1,z2,z4,z5,z6]),(0,[z233,z1,z4,z5,z498,z6])],[(0,[z390,z1,z2,z43,z5,z6]),(0,[z0,z784,z2,z4,z5,z6]),(0,[z25,z0,z1,z785,z5,z6]),(0,[z192,z290,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z786,z6]),(0,[z280,z1,z2,z4,z5,z411]),(0,[z0,z1,z2,z58,z106,z6]),(0,[z0,z1,z2,z4,z787,z5]),(0,[z0,z68,z310,z2,z4,z6]),(0,[z0,z1,z2,z788,z5,z6])],[(0,[z7,z1,z54,z4,z12,z6]),(0,[z7,z1,z2,z4,z352,z6]),(0,[z0,z2,z58,z5,z336,z6]),(0,[z789,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z5,z38])],[(0,[z17,z482,z2,z4,z5,z6]),(0,[z790,z1,z2,z4,z5,z6])],[(0,[z133,z2,z4,z43,z5,z44]),(0,[z791,z2,z4,z43,z5,z6])],[(0,[z0,z1,z4,z5,z792,z6]),(0,[z7,z365,z2,z4,z5,z6]),(0,[z0,z1,z538,z4,z91,z6]),(0,[z0,z123,z2,z4,z5,z44]),(0,[z0,z48,z49,z4,z5,z65]),(0,[z0,z184,z2,z37,z4,z5]),(0,[z0,z1,z2,z554,z90,z6])],[(0,[z377,z97,z1,z2,z4,z6]),(0,[z0,z1,z2,z58,z5,z6]),(0,[z22,z1,z2,z5,z217,z6]),(0,[z0,z1,z14,z4,z5,z472]),(1,[z0,z2,z4,z5,z793]),(0,[z27,z0,z1,z2,z597,z6])],[(0,[z0,z1,z2,z4,z794,z6]),(0,[z0,z795,z2,z4,z5,z6]),(0,[z592,z2,z40,z4,z5,z6]),(0,[z290,z15,z2,z4,z5,z6])]],
   [[(0,[z0,z307,z2,z4,z5,z6]),(0,[z7,z48,z1,z4,z5,z65]),(0,[z1,z2,z4,z796,z5,z6]),(0,[z0,z93,z1,z2,z457,z5]),(0,[z27,z0,z1,z2,z602,z6]),(0,[z0,z1,z2,z797,z4,z5]),(0,[z0,z1,z2,z34,z798,z6])],[(0,[z7,z1,z2,z37,z5,z235]),(0,[z1,z2,z4,z799,z5,z6])],[(0,[z0,z20,z2,z4,z5,z509]),(0,[z7,z1,z2,z89,z5,z6]),(0,[z1,z2,z4,z337,z5,z74])],[(0,[z377,z1,z54,z2,z4,z6]),(0,[z0,z1,z2,z800,z5,z6]),(0,[z0,z1,z21,z785,z5,z6])],[(0,[z801,z1,z2,z4,z5,z6]),(0,[z263,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z627,z6]),(0,[z0,z1,z2,z4,z91,z6]),(0,[z802,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z140,z5,z6]),(0,[z803,z2,z40,z4,z5,z6]),(0,[z1,z40,z4,z5,z45,z6]),(0,[z0,z476,z2,z4,z91,z6]),(0,[z0,z804,z2,z4,z5,z6]),(0,[z71,z0,z592,z4,z5,z6])],[(0,[z1,z2,z56,z55,z4,z6]),(0,[z1,z2,z4,z5,z6,z805]),(0,[z1,z2,z4,z43,z5,z207]),(0,[z350,z2,z4,z451,z5,z6]),(0,[z0,z1,z13,z4,z5,z726])],[(0,[z22,z2,z4,z5,z806,z6])],[(0,[z0,z807,z1,z2,z4,z6]),(0,[z0,z1,z808,z2,z4,z6]),(0,[z27,z0,z592,z2,z77,z6])],[(0,[z7,z1,z2,z809,z4,z6]),(0,[z1,z2,z4,z810,z5,z6]),(0,[z0,z2,z4,z5,z102,z6])],[(0,[z1,z2,z40,z635,z5,z6]),(0,[z7,z252,z1,z4,z5,z6]),(0,[z7,z1,z2,z249,z5,z6]),(0,[z0,z1,z2,z4,z5,z811]),(0,[z1,z2,z812,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z813,z6]),(0,[z1,z2,z4,z814,z5,z6]),(0,[z1,z2,z4,z5,z6,z815]),(0,[z0,z160,z4,z5,z523,z6]),(0,[z27,z0,z1,z2,z527,z6])],[(0,[z0,z816,z2,z4,z5,z6]),(0,[z1,z2,z40,z5,z166,z6]),(0,[z63,z1,z2,z4,z5,z817]),(1,[z0,z2,z757,z5,z6])],[(0,[z7,z1,z2,z438,z5,z6]),(0,[z0,z1,z2,z4,z818,z6]),(0,[z0,z1,z4,z12,z5,z472]),(0,[z104,z592,z2,z4,z5,z6]),(0,[z0,z592,z4,z5,z273,z6])],[(0,[z308,z309,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z819,z5]),(0,[z27,z0,z1,z2,z37,z90]),(0,[z0,z184,z2,z37,z5,z38])]],
   [[(0,[z350,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z820,z6]),(0,[z97,z0,z1,z76,z4,z6])],[(0,[z0,z821,z2,z4,z5,z6]),(0,[z459,z0,z1,z13,z4,z5])],[(0,[z377,z25,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z65,z520])],[(0,[z822,z2,z40,z4,z5,z6]),(0,[z1,z316,z4,z43,z5,z6]),(0,[z0,z79,z2,z4,z502,z6]),(0,[z1,z2,z4,z5,z6,z823]),(1,[z97,z192,z0,z1,z6])],[(0,[z81,z1,z478,z4,z5,z6]),(0,[z0,z137,z1,z2,z4,z5]),(0,[z22,z294,z1,z2,z4,z5]),(0,[z0,z199,z2,z4,z5,z44]),(0,[z104,z1,z4,z5,z273,z6]),(0,[z1,z2,z4,z824,z5,z6])],[(0,[z7,z1,z2,z153,z5,z6]),(0,[z825,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z817,z122]),(0,[z0,z199,z2,z4,z5,z100])],[(0,[z0,z1,z4,z5,z65,z380]),(0,[z0,z1,z4,z5,z826,z6]),(0,[z79,z2,z40,z4,z32,z6]),(0,[z22,z1,z2,z5,z827,z6]),(0,[z309,z1,z2,z4,z5,z411])],[(0,[z0,z828,z1,z2,z4,z5]),(0,[z22,z1,z2,z4,z531,z6]),(0,[z0,z1,z2,z5,z829,z6]),(0,[z830,z1,z2,z4,z5,z6]),(0,[z0,z831,z2,z4,z5,z6]),(0,[z0,z1,z4,z352,z498,z6])],[(0,[z0,z1,z2,z4,z832,z6]),(0,[z7,z1,z2,z37,z5,z6]),(0,[z192,z7,z1,z2,z5,z6]),(0,[z7,z1,z2,z5,z166,z6]),(0,[z0,z833,z1,z2,z5,z6]),(0,[z0,z2,z4,z451,z364,z6]),(0,[z0,z93,z1,z2,z458,z5]),(0,[z94,z93,z1,z2,z5,z28])],[(0,[z7,z1,z2,z117,z5,z6]),(0,[z1,z2,z40,z4,z5,z203]),(0,[z0,z224,z1,z378,z4,z5]),(0,[z25,z0,z1,z46,z47,z5]),(0,[z139,z0,z2,z4,z451,z6])],[(0,[z0,z1,z2,z4,z834,z5]),(0,[z1,z2,z40,z4,z5,z835]),(0,[z0,z224,z68,z69,z5,z6]),(0,[z0,z48,z199,z4,z5,z65]),(0,[z0,z1,z2,z5,z158,z6])],[(0,[z97,z1,z40,z4,z16,z6]),(0,[z0,z15,z2,z5,z217,z6]),(0,[z836,z1,z2,z4,z5,z6])],[(0,[z7,z48,z1,z2,z37,z5]),(0,[z0,z11,z167,z4,z5,z6]),(0,[z0,z224,z304,z1,z4,z5]),(0,[z0,z168,z2,z4,z5,z6]),(0,[z71,z0,z193,z1,z4,z5]),(0,[z93,z1,z2,z5,z28,z242])],[(0,[z22,z1,z837,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z838]),(0,[z551,z7,z1,z2,z5,z6]),(0,[z1,z2,z4,z364,z43,z6]),(0,[z0,z839,z1,z2,z4,z5]),(0,[z840,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z203])],[(0,[z0,z1,z2,z4,z5,z841])]],
   [[(0,[z7,z2,z4,z451,z5,z6]),(0,[z22,z1,z2,z4,z337,z5]),(0,[z192,z22,z1,z2,z5,z6]),(0,[z1,z2,z4,z62,z5,z122]),(0,[z1,z2,z4,z5,z6,z817]),(0,[z0,z11,z663,z4,z5,z6])],[(0,[z1,z842,z2,z4,z5,z6]),(0,[z1,z2,z4,z834,z43,z5])],[(0,[z0,z1,z2,z4,z5,z843]),(0,[z0,z252,z79,z4,z5,z6]),(0,[z844,z1,z2,z4,z5,z6])],[(0,[z7,z1,z538,z4,z5,z6]),(0,[z0,z1,z4,z12,z845,z6]),(0,[z1,z2,z4,z846,z5,z6])],[(0,[z81,z137,z1,z82,z4,z5]),(0,[z0,z1,z847,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z203]),(0,[z0,z1,z2,z4,z90,z449]),(0,[z1,z2,z4,z848,z5,z6]),(0,[z0,z79,z2,z4,z32,z6]),(0,[z849,z1,z2,z4,z5,z6])],[(0,[z850,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z851,z6]),(0,[z1,z2,z4,z204,z5,z6]),(0,[z780,z1,z373,z2,z5,z6])],[(0,[z0,z1,z2,z148,z5,z6]),(0,[z1,z2,z40,z5,z260,z6]),(0,[z852,z1,z2,z4,z5,z6])],[(0,[z0,z304,z1,z4,z417,z5]),(1,[z139,z25,z0,z1,z6]),(0,[z0,z853,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z854,z6]),(0,[z390,z0,z165,z2,z5,z6]),(0,[z0,z2,z4,z855,z5,z6]),(0,[z1,z856,z2,z4,z5,z6]),(0,[z0,z168,z4,z5,z185,z6])],[(0,[z22,z1,z54,z4,z12,z6]),(0,[z2,z4,z43,z5,z336,z6]),(0,[z0,z224,z68,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z857]),(0,[z0,z193,z1,z2,z4,z5])],[(0,[z180,z1,z2,z4,z5,z257]),(0,[z0,z1,z4,z417,z5,z6]),(0,[z858,z310,z1,z2,z4,z6]),(0,[z0,z168,z2,z554,z5,z6])],[(0,[z7,z476,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z206,z6]),(0,[z0,z1,z2,z5,z710,z6])],[(0,[z71,z1,z40,z4,z5,z6]),(0,[z537,z1,z2,z4,z5,z449]),(0,[z1,z2,z4,z5,z6,z859]),(0,[z309,z338,z1,z2,z4,z5])],[(0,[z390,z0,z137,z1,z2,z5]),(0,[z0,z860,z2,z4,z5,z6]),(0,[z139,z7,z1,z2,z4,z6]),(0,[z224,z1,z40,z4,z5,z6]),(0,[z290,z1,z2,z5,z217,z6])],[(0,[z7,z1,z238,z2,z4,z5]),(0,[z0,z1,z2,z4,z861,z6]),(0,[z7,z1,z2,z378,z4,z5]),(0,[z233,z1,z2,z4,z5,z6]),(0,[z1,z862,z2,z4,z5,z6])],[(0,[z15,z2,z4,z43,z5,z6]),(0,[z104,z2,z4,z5,z102,z6])]],
   [[(0,[z521,z224,z1,z4,z5,z6]),(0,[z350,z236,z2,z4,z5,z6]),(0,[z2,z4,z451,z108,z5,z6]),(0,[z0,z1,z4,z5,z863,z6]),(0,[z0,z1,z2,z90,z158,z98])],[(0,[z7,z1,z2,z5,z260,z6]),(0,[z0,z864,z1,z2,z4,z5]),(0,[z0,z865,z2,z4,z5,z6]),(0,[z0,z665,z1,z2,z37,z5])],[(0,[z0,z866,z2,z4,z5,z6]),(0,[z7,z133,z2,z4,z5,z44]),(0,[z7,z655,z1,z2,z5,z6]),(0,[z1,z2,z4,z10,z61,z6])],[(0,[z0,z236,z21,z4,z5,z6]),(0,[z0,z867,z1,z2,z4,z5]),(0,[z868,z1,z2,z4,z5,z6])],[(0,[z7,z507,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z869,z6]),(0,[z22,z2,z4,z5,z382,z6]),(0,[z0,z11,z652,z4,z5,z6]),(0,[z27,z0,z592,z2,z4,z6])],[(0,[z1,z2,z40,z4,z870,z6]),(0,[z871,z1,z2,z4,z5,z6])],[(0,[z872,z1,z2,z4,z5,z6]),(0,[z7,z1,z4,z5,z498,z6]),(0,[z0,z1,z873,z2,z4,z5]),(0,[z0,z874,z2,z4,z5,z6]),(0,[z875,z1,z2,z4,z5,z6]),(1,[z780,z1,z2,z5,z6]),(0,[z341,z1,z2,z4,z90,z98])],[(0,[z1,z2,z4,z43,z244,z6]),(0,[z876,z2,z4,z43,z5,z6]),(0,[z0,z877,z2,z4,z5,z6])],[(0,[z390,z0,z307,z2,z5,z6]),(0,[z1,z2,z4,z57,z5,z6]),(0,[z63,z1,z2,z5,z166,z122]),(0,[z0,z1,z378,z4,z417,z5])],[(0,[z22,z1,z2,z4,z10,z90]),(0,[z97,z0,z1,z343,z4,z6]),(0,[z309,z1,z2,z4,z5,z817]),(0,[z0,z1,z2,z88,z225,z6]),(0,[z878,z1,z2,z4,z5,z6])],[(0,[z97,z22,z1,z2,z4,z6]),(0,[z879,z1,z2,z4,z5,z6]),(0,[z880,z192,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z881,z6]),(0,[z592,z2,z4,z5,z114,z6])],[(0,[z1,z2,z4,z882,z5,z6]),(0,[z97,z25,z22,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z274])],[(0,[z412,z135,z2,z4,z5,z6]),(0,[z0,z803,z2,z4,z5,z6]),(0,[z1,z13,z4,z43,z5,z101]),(1,[z1,z2,z4,z5,z817]),(0,[z0,z2,z4,z5,z883,z6]),(0,[z0,z1,z316,z4,z352,z6])],[(0,[z17,z135,z2,z4,z5,z6]),(0,[z884,z1,z2,z4,z5,z6]),(0,[z0,z2,z24,z680,z5,z6])],[(0,[z19,z181,z2,z4,z5,z6]),(0,[z137,z1,z2,z40,z4,z5]),(0,[z25,z0,z1,z76,z5,z6]),(0,[z885,z1,z2,z4,z5,z6])],[(0,[z0,z1,z886,z2,z4,z5]),(0,[z63,z1,z373,z2,z4,z5]),(0,[z0,z304,z1,z2,z4,z5]),(0,[z0,z887,z2,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z5,z888,z6]),(0,[z1,z2,z4,z889,z5,z6]),(0,[z0,z1,z29,z4,z5,z472]),(0,[z0,z1,z4,z890,z5,z6]),(0,[z0,z173,z1,z2,z4,z364]),(0,[z1,z2,z4,z5,z891,z6])],[(0,[z192,z1,z2,z43,z5,z6]),(0,[z0,z15,z4,z12,z5,z6]),(0,[z0,z1,z4,z5,z726,z6])],[(0,[z0,z1,z2,z5,z772,z6]),(0,[z0,z2,z4,z5,z892,z6]),(0,[z1,z2,z554,z40,z5,z6]),(0,[z1,z2,z4,z5,z6,z306]),(0,[z893,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z894,z5,z6]),(0,[z0,z236,z2,z4,z364,z6]),(0,[z0,z4,z5,z102,z273,z6])],[(0,[z63,z1,z538,z4,z5,z122]),(1,[z0,z1,z785,z5,z6]),(0,[z233,z184,z2,z4,z5,z6])],[(0,[z7,z519,z1,z2,z5,z6]),(0,[z0,z1,z170,z4,z5,z6]),(0,[z1,z2,z4,z895,z5,z6]),(0,[z97,z0,z1,z4,z16,z6]),(0,[z0,z592,z2,z34,z4,z6])],[(0,[z0,z896,z2,z4,z5,z6]),(0,[z521,z1,z4,z417,z5,z6]),(0,[z0,z1,z2,z34,z563,z6])],[(0,[z1,z2,z57,z5,z28,z6]),(0,[z588,z7,z1,z2,z5,z6]),(0,[z1,z2,z462,z58,z5,z6]),(0,[z0,z1,z13,z4,z5,z494])],[(0,[z897,z1,z2,z4,z5,z6])],[(0,[z377,z1,z8,z2,z5,z6]),(0,[z0,z898,z1,z2,z4,z5]),(0,[z25,z0,z451,z47,z5,z6])],[(0,[z173,z1,z2,z4,z43,z5]),(0,[z899,z1,z2,z4,z5,z6])],[(0,[z7,z236,z2,z4,z5,z6]),(0,[z63,z1,z2,z4,z5,z122]),(0,[z900,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z901]),(0,[z902,z1,z2,z4,z5,z6])],[(0,[z7,z2,z4,z5,z284,z6]),(0,[z22,z1,z2,z903,z5,z6]),(0,[z22,z1,z2,z4,z404,z6]),(0,[z1,z2,z4,z5,z904,z6]),(0,[z0,z1,z2,z5,z905,z6]),(0,[z20,z2,z4,z43,z5,z100]),(0,[z63,z476,z2,z4,z5,z122]),(0,[z27,z0,z68,z79,z2,z6]),(0,[z1,z8,z140,z21,z5,z6]),(0,[z97,z0,z1,z422,z4,z6]),(0,[z1,z13,z373,z4,z5,z101])],[(0,[z0,z2,z4,z5,z336,z6]),(0,[z7,z1,z4,z5,z547,z6]),(0,[z1,z2,z40,z99,z5,z6]),(0,[z0,z133,z170,z4,z5,z44])],[(0,[z1,z2,z4,z5,z906,z6]),(0,[z193,z1,z2,z4,z43,z5]),(0,[z1,z2,z4,z5,z907,z6]),(0,[z908,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z597])],[(0,[z377,z1,z2,z4,z10,z6]),(0,[z7,z49,z2,z4,z5,z6]),(0,[z1,z2,z99,z5,z28,z6]),(0,[z0,z909,z1,z4,z5,z6])],[(0,[z7,z173,z1,z2,z4,z5]),(0,[z0,z910,z2,z4,z5,z6]),(0,[z2,z40,z4,z5,z382,z6]),(0,[z22,z2,z4,z451,z5,z6]),(0,[z0,z1,z2,z4,z5,z793]),(0,[z911,z1,z2,z4,z5,z6]),(0,[z71,z0,z1,z4,z5,z203]),(0,[z0,z1,z554,z5,z185,z6])]],
   [[(0,[z0,z912,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z913,z6]),(0,[z1,z2,z914,z4,z5,z6]),(0,[z9,z1,z2,z55,z4,z6]),(0,[z0,z1,z2,z915,z5,z6]),(0,[z1,z2,z4,z5,z916,z6]),(0,[z31,z79,z2,z4,z32,z6]),(0,[z0,z79,z2,z260,z32,z6])],[(0,[z0,z1,z2,z917,z5,z6]),(0,[z0,z918,z2,z4,z5,z6]),(0,[z113,z2,z4,z87,z43,z6]),(0,[z0,z1,z2,z4,z5,z919])],[(0,[z503,z1,z2,z4,z5,z6]),(0,[z0,z165,z2,z56,z4,z6]),(0,[z0,z68,z310,z2,z5,z6])],[(0,[z307,z2,z40,z4,z5,z6]),(0,[z2,z4,z43,z5,z118,z6]),(0,[z1,z2,z4,z920,z5,z6]),(0,[z0,z35,z199,z2,z4,z5]),(0,[z0,z1,z37,z5,z498,z38]),(0,[z0,z1,z2,z4,z90,z98])],[(0,[z921,z1,z2,z4,z5,z6]),(0,[z922,z0,z1,z4,z5,z6])],[(0,[z281,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z923,z5,z6]),(0,[z0,z151,z79,z1,z2,z6]),(0,[z71,z0,z1,z4,z5,z6]),(0,[z0,z924,z2,z4,z5,z6]),(0,[z27,z0,z1,z327,z2,z6]),(0,[z1,z2,z4,z925,z5,z6]),(0,[z0,z1,z13,z4,z465,z5])],[(0,[z1,z2,z140,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z926]),(0,[z1,z2,z4,z5,z6,z927]),(0,[z928,z373,z2,z4,z5,z6]),(0,[z0,z929,z2,z4,z5,z6])],[(0,[z27,z1,z2,z4,z57,z6]),(0,[z1,z8,z40,z21,z5,z6]),(0,[z22,z1,z2,z4,z353,z6]),(0,[z0,z1,z2,z4,z930,z6]),(0,[z0,z931,z1,z2,z5,z6]),(0,[z27,z0,z445,z1,z2,z6])],[(1,[z932,z2,z4,z5,z6]),(0,[z22,z1,z2,z37,z4,z90]),(0,[z0,z224,z1,z4,z5,z6]),(0,[z350,z1,z2,z4,z46,z5]),(0,[z0,z1,z21,z5,z428,z6])],[(0,[z49,z2,z4,z43,z5,z6]),(0,[z0,z11,z2,z4,z5,z207]),(0,[z933,z1,z2,z4,z5,z6]),(0,[z0,z934,z1,z4,z5,z6]),(0,[z341,z2,z4,z5,z118,z6]),(0,[z341,z1,z243,z4,z5,z6])],[(0,[z1,z2,z4,z5,z114,z6]),(0,[z22,z476,z2,z4,z5,z6]),(0,[z521,z304,z1,z2,z4,z5])],[(0,[z1,z2,z212,z4,z10,z6]),(0,[z0,z1,z21,z4,z46,z5])],[(0,[z1,z2,z121,z4,z61,z6]),(0,[z0,z935,z2,z4,z5,z6]),(0,[z22,z1,z2,z55,z4,z6]),(0,[z0,z1,z2,z4,z936,z6]),(0,[z1,z2,z5,z260,z74,z6]),(0,[z1,z2,z4,z5,z937,z6])],[(0,[z7,z133,z1,z2,z37,z5]),(0,[z1,z2,z40,z4,z106,z6]),(0,[z22,z1,z2,z378,z4,z5]),(0,[z0,z1,z2,z938,z5,z6]),(0,[z0,z1,z939,z4,z5,z6]),(0,[z0,z2,z24,z5,z6,z616])],[(0,[z940,z0,z1,z4,z5,z6]),(0,[z0,z941,z2,z4,z5,z6]),(0,[z0,z79,z2,z4,z337,z32])],[(0,[z0,z942,z2,z4,z5,z6]),(0,[z0,z1,z943,z4,z5,z6]),(0,[z1,z2,z4,z5,z944,z6]),(0,[z0,z2,z4,z945,z32,z6]),(0,[z0,z946,z2,z4,z5,z6])]],
   [[(0,[z25,z7,z1,z2,z5,z6]),(0,[z947,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z5,z260,z6]),(0,[z1,z948,z2,z4,z5,z6]),(0,[z233,z1,z2,z37,z5,z38]),(0,[z0,z93,z1,z2,z5,z710])],[(0,[z1,z2,z4,z5,z949,z6]),(0,[z1,z2,z5,z141,z217,z6]),(0,[z0,z1,z2,z554,z90,z98])],[(0,[z1,z2,z40,z4,z5,z6]),(0,[z0,z11,z293,z4,z5,z6]),(0,[z308,z0,z137,z1,z2,z4]),(0,[z1,z2,z4,z61,z32,z6]),(0,[z294,z1,z2,z40,z4,z5]),(0,[z950,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z586,z6])],[(0,[z0,z1,z951,z4,z5,z6]),(0,[z22,z228,z1,z2,z4,z6]),(0,[z952,z1,z2,z4,z5,z6]),(0,[z0,z953,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z46,z364]),(0,[z290,z2,z4,z5,z382,z6])],[(0,[z7,z1,z553,z2,z5,z6]),(0,[z23,z2,z24,z40,z5,z6]),(0,[z22,z1,z2,z4,z682,z6]),(0,[z493,z22,z1,z2,z4,z6]),(0,[z954,z1,z2,z4,z5,z6]),(0,[z0,z1,z170,z37,z4,z5]),(0,[z1,z2,z4,z364,z955,z6]),(0,[z0,z1,z2,z4,z956,z6]),(0,[z0,z2,z4,z5,z957,z6])],[(0,[z22,z1,z4,z5,z498,z6]),(0,[z0,z1,z2,z378,z4,z247]),(0,[z0,z1,z2,z4,z364,z6])],[(0,[z97,z0,z15,z4,z5,z6])],[(0,[z0,z2,z4,z5,z958,z6]),(0,[z1,z187,z4,z5,z396,z6]),(0,[z1,z2,z40,z4,z46,z5]),(0,[z1,z2,z4,z10,z959,z6]),(0,[z0,z48,z1,z700,z4,z5]),(0,[z71,z1,z4,z5,z114,z6]),(0,[z960,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z398,z5,z6]),(0,[z7,z1,z2,z4,z106,z6]),(0,[z0,z11,z773,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z961]),(0,[z27,z0,z1,z2,z203,z6]),(0,[z0,z1,z962,z4,z5,z6])],[(0,[z1,z2,z731,z475,z5,z6]),(0,[z97,z22,z11,z1,z4,z6]),(0,[z694,z22,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z963,z6])],[(0,[z165,z2,z4,z43,z5,z6]),(0,[z2,z40,z4,z451,z5,z6]),(0,[z270,z181,z2,z4,z5,z6]),(0,[z27,z1,z2,z99,z5,z6]),(0,[z964,z1,z2,z4,z5,z6])],[(0,[z0,z1,z965,z4,z5,z6]),(0,[z1,z2,z462,z4,z5,z524]),(0,[z309,z1,z373,z2,z4,z5]),(0,[z0,z1,z966,z4,z5,z6]),(0,[z0,z967,z2,z4,z5,z6]),(0,[z1,z2,z968,z4,z5,z6]),(0,[z0,z969,z2,z4,z5,z6])],[(0,[z184,z2,z40,z4,z5,z6]),(0,[z22,z1,z2,z4,z352,z6]),(0,[z0,z1,z316,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z466]),(0,[z0,z1,z2,z88,z798,z6])],[(0,[z7,z1,z2,z4,z5,z6]),(0,[z970,z1,z2,z4,z5,z6])],[(0,[z27,z1,z2,z4,z61,z6]),(0,[z0,z971,z1,z2,z4,z5]),(0,[z0,z168,z2,z5,z158,z6])],[(0,[z0,z972,z2,z4,z5,z6]),(0,[z7,z1,z2,z5,z428,z6]),(0,[z22,z365,z2,z4,z5,z6]),(0,[z1,z2,z4,z973,z5,z6]),(0,[z309,z1,z2,z4,z5,z146])]],
   [[(0,[z322,z1,z2,z4,z5,z6]),(0,[z377,z1,z2,z471,z5,z6]),(0,[z22,z1,z2,z4,z90,z411]),(0,[z22,z1,z2,z4,z120,z6])],[(0,[z85,z1,z478,z4,z5,z6]),(0,[z1,z2,z99,z88,z5,z6])],[(0,[z308,z0,z165,z2,z4,z6]),(0,[z7,z1,z2,z4,z46,z5]),(0,[z0,z974,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z726,z101]),(0,[z0,z1,z13,z4,z362,z5]),(0,[z975,z1,z2,z4,z5,z6])],[(0,[z1,z2,z37,z57,z5,z6]),(0,[z1,z735,z40,z4,z5,z6]),(0,[z1,z54,z4,z43,z12,z6]),(0,[z0,z2,z976,z4,z5,z6])],[(0,[z0,z1,z977,z4,z5,z6]),(0,[z1,z2,z4,z5,z978,z6]),(0,[z0,z68,z310,z2,z69,z6]),(0,[z25,z0,z173,z1,z47,z5])],[(0,[z979,z0,z1,z2,z4,z6]),(0,[z25,z0,z1,z364,z47,z6]),(0,[z0,z980,z2,z4,z5,z6]),(0,[z0,z981,z2,z4,z5,z6])],[(0,[z377,z1,z2,z4,z269,z6]),(0,[z419,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z118,z6]),(0,[z0,z982,z2,z4,z5,z6])],[(0,[z1,z2,z4,z108,z5,z6]),(0,[z7,z1,z2,z392,z5,z6]),(0,[z983,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z984]),(0,[z97,z0,z15,z4,z16,z6])],[(0,[z7,z1,z13,z4,z5,z101]),(0,[z1,z538,z4,z43,z5,z6]),(0,[z0,z595,z1,z2,z4,z5])],[(0,[z7,z1,z4,z5,z185,z6]),(0,[z22,z236,z2,z4,z5,z6]),(0,[z0,z151,z1,z2,z337,z5])],[(0,[z0,z2,z4,z106,z336,z6]),(0,[z0,z151,z79,z2,z32,z6])],[(0,[z7,z1,z2,z164,z5,z6]),(0,[z7,z1,z2,z554,z5,z6]),(0,[z22,z1,z4,z5,z547,z6]),(0,[z0,z1,z985,z4,z5,z6]),(0,[z0,z1,z986,z4,z5,z6]),(0,[z987,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z988,z5,z6]),(0,[z7,z1,z2,z5,z41,z6]),(0,[z22,z252,z1,z4,z5,z6]),(0,[z989,z1,z2,z4,z5,z6]),(0,[z0,z151,z294,z1,z2,z5]),(0,[z990,z1,z2,z4,z5,z6]),(0,[z0,z991,z1,z2,z5,z6])],[(0,[z17,z265,z2,z4,z5,z6]),(0,[z1,z2,z4,z560,z5,z6]),(0,[z97,z1,z2,z4,z61,z6]),(0,[z22,z49,z2,z4,z5,z6]),(0,[z0,z1,z2,z58,z91,z6]),(0,[z161,z0,z2,z4,z5,z100]),(0,[z0,z1,z2,z4,z992,z6]),(0,[z0,z1,z4,z5,z203,z273])],[(0,[z7,z93,z1,z2,z5,z28]),(0,[z22,z173,z1,z2,z4,z5]),(0,[z0,z48,z1,z4,z5,z497]),(0,[z0,z993,z2,z4,z5,z6])],[(0,[z0,z23,z2,z757,z5,z6]),(0,[z994,z1,z2,z4,z5,z6]),(0,[z995,z151,z1,z2,z5,z6]),(0,[z25,z0,z1,z388,z5,z6]),(1,[z27,z0,z1,z2,z203]),(0,[z0,z996,z2,z4,z5,z6])]],
   [[(0,[z592,z2,z4,z43,z5,z6]),(0,[z71,z0,z4,z5,z102,z6]),(0,[z0,z193,z2,z4,z5,z102])],[(0,[z0,z997,z1,z2,z5,z6]),(0,[z7,z730,z2,z4,z5,z6]),(0,[z7,z1,z643,z2,z5,z6]),(0,[z22,z1,z2,z4,z465,z6]),(0,[z0,z365,z167,z4,z5,z6]),(0,[z0,z998,z2,z4,z5,z6])],[(0,[z308,z0,z307,z2,z4,z6]),(0,[z0,z137,z1,z2,z148,z5]),(0,[z0,z1,z2,z4,z5,z999]),(0,[z7,z184,z2,z4,z5,z6]),(0,[z7,z1,z2,z475,z5,z6]),(0,[z1000,z1,z2,z4,z5,z6]),(0,[z0,z1,z1001,z4,z5,z6]),(0,[z1,z2,z1002,z4,z5,z6])],[(0,[z149,z390,z1,z2,z5,z6]),(0,[z7,z1,z662,z2,z5,z6]),(0,[z1,z2,z4,z43,z6,z455]),(0,[z0,z1003,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1004,z6]),(0,[z0,z1,z4,z5,z1005,z6])],[(0,[z205,z1,z538,z4,z5,z6]),(0,[z1,z167,z40,z4,z5,z6]),(0,[z0,z1,z54,z230,z4,z6]),(0,[z0,z79,z4,z547,z32,z6]),(0,[z0,z1006,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z1007,z6]),(0,[z22,z1,z2,z4,z619,z6]),(0,[z0,z252,z151,z1,z5,z6]),(0,[z0,z133,z297,z2,z4,z5]),(0,[z1008,z1,z2,z4,z5,z6]),(0,[z1009,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z88,z6])],[(0,[z19,z425,z2,z4,z5,z6]),(0,[z1,z2,z4,z106,z204,z6]),(0,[z0,z1,z2,z4,z5,z472]),(0,[z1,z2,z4,z5,z274,z141])],[(0,[z7,z2,z4,z5,z743,z6]),(0,[z22,z1,z2,z4,z190,z6]),(0,[z1,z538,z373,z4,z5,z6]),(0,[z0,z2,z24,z378,z4,z5]),(0,[z1,z2,z4,z5,z1010,z6])],[(0,[z1,z662,z234,z4,z5,z6]),(0,[z22,z1,z2,z4,z481,z6]),(0,[z22,z1,z2,z914,z4,z6]),(0,[z63,z1,z2,z4,z106,z122])],[(0,[z0,z1,z4,z5,z1011,z6])],[(0,[z0,z2,z4,z5,z1012,z6]),(0,[z7,z1,z239,z2,z5,z6]),(0,[z22,z1,z2,z5,z166,z6])],[(0,[z1,z2,z4,z959,z5,z6]),(0,[z224,z1,z4,z560,z5,z6]),(0,[z1013,z1,z2,z4,z5,z6])],[(0,[z1,z8,z2,z1014,z5,z6]),(0,[z1,z2,z4,z1015,z5,z6]),(0,[z1,z2,z212,z88,z5,z6]),(0,[z2,z4,z43,z5,z1016,z6]),(0,[z0,z1,z2,z4,z5,z1017]),(0,[z0,z1,z316,z37,z4,z5])],[(0,[z81,z165,z82,z4,z5,z6]),(0,[z7,z592,z2,z4,z5,z6]),(0,[z0,z310,z1,z4,z417,z6]),(0,[z27,z0,z592,z2,z5,z6])],[(0,[z0,z676,z29,z4,z5,z6]),(0,[z0,z23,z2,z24,z5,z6])],[(0,[z25,z7,z11,z1,z5,z6]),(0,[z1018,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z1019,z6]),(0,[z0,z791,z2,z4,z5,z6]),(0,[z1020,z310,z1,z2,z4,z6])],[(0,[z25,z1,z2,z99,z5,z6]),(0,[z1,z2,z58,z43,z5,z6]),(0,[z0,z1,z13,z4,z5,z699]),(0,[z0,z1,z2,z4,z1021,z6])],[(0,[z205,z1,z187,z4,z5,z6]),(0,[z1,z2,z4,z5,z1022,z6]),(0,[z1,z2,z4,z586,z43,z6]),(0,[z0,z1,z2,z4,z1023,z6]),(0,[z0,z252,z294,z1,z4,z5]),(0,[z0,z1024,z2,z4,z5,z6]),(0,[z104,z193,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z1025,z6])],[(0,[z7,z1,z4,z5,z273,z6]),(0,[z1,z2,z4,z90,z43,z98]),(0,[z0,z1,z724,z4,z5,z6]),(0,[z63,z0,z1,z538,z4,z5]),(0,[z25,z0,z1,z4,z46,z5])],[(0,[z822,z2,z4,z43,z5,z6]),(0,[z2,z4,z5,z102,z114,z6]),(0,[z0,z2,z4,z5,z1026,z6])],[(0,[z0,z1,z2,z4,z1027,z6]),(0,[z0,z1,z2,z4,z1028,z5]),(0,[z22,z1,z538,z4,z5,z6]),(0,[z1029,z1,z2,z4,z5,z6])],[(0,[z7,z1,z13,z2,z37,z5]),(0,[z22,z1,z2,z4,z501,z6]),(0,[z22,z1,z2,z4,z5,z203]),(0,[z0,z1,z1030,z4,z5,z6]),(0,[z1,z2,z4,z1031,z5,z6]),(0,[z1032,z1,z2,z4,z5,z6]),(0,[z0,z1,z1033,z4,z5,z6])],[(0,[z0,z1,z1034,z4,z5,z6]),(0,[z22,z1,z2,z4,z106,z6]),(0,[z79,z2,z4,z43,z32,z6]),(0,[z1035,z1,z2,z4,z247,z6]),(0,[z0,z1,z13,z4,z5,z26]),(0,[z1,z2,z4,z5,z1036,z6])],[(0,[z19,z18,z2,z4,z5,z6]),(0,[z0,z1,z1037,z4,z5,z6]),(0,[z7,z20,z2,z4,z5,z100]),(0,[z22,z1038,z2,z4,z5,z6]),(0,[z27,z0,z1,z2,z353,z6]),(0,[z0,z1039,z2,z4,z5,z6])],[(0,[z0,z1,z2,z5,z1040,z6]),(0,[z1,z2,z4,z1041,z5,z6]),(0,[z0,z1042,z1,z4,z5,z6])],[(0,[z18,z2,z4,z5,z379,z6]),(0,[z0,z1,z2,z1043,z5,z6]),(0,[z67,z1,z2,z140,z5,z6]),(0,[z109,z822,z2,z4,z5,z6]),(0,[z1,z40,z4,z5,z498,z6]),(0,[z22,z1044,z1,z2,z4,z5]),(0,[z1,z2,z4,z43,z5,z203]),(0,[z0,z1,z2,z37,z552,z5])],[(0,[z22,z1,z346,z2,z4,z6]),(0,[z624,z2,z4,z5,z379,z6]),(0,[z1,z2,z5,z166,z242,z6]),(0,[z0,z1,z2,z4,z845,z6]),(0,[z2,z4,z5,z382,z141,z6]),(0,[z27,z0,z1,z2,z77,z6]),(0,[z341,z1,z2,z4,z10,z6])],[(0,[z22,z1,z2,z4,z5,z6]),(0,[z48,z1,z40,z4,z5,z65]),(0,[z2,z4,z451,z43,z5,z6]),(0,[z97,z1,z4,z43,z16,z6]),(0,[z0,z1,z2,z1045,z5,z6]),(0,[z1046,z1,z2,z4,z5,z6])],[(0,[z795,z2,z40,z4,z5,z6]),(0,[z595,z1,z2,z40,z4,z5]),(0,[z0,z1,z2,z4,z5,z1047]),(0,[z0,z636,z1,z13,z4,z5]),(0,[z419,z1,z2,z4,z90,z6])],[(0,[z137,z1,z2,z4,z43,z5]),(0,[z0,z1,z316,z37,z5,z38]),(0,[z1,z2,z4,z1048,z586,z6])],[(0,[z377,z1,z2,z5,z28,z6]),(0,[z7,z1,z2,z37,z5,z38]),(0,[z0,z1049,z2,z4,z5,z6]),(0,[z521,z1,z2,z4,z247,z6]),(0,[z1,z2,z1050,z4,z5,z6])]],
   [[(0,[z22,z1,z238,z2,z4,z5]),(0,[z0,z294,z1,z2,z5,z260]),(0,[z25,z0,z236,z4,z5,z6]),(0,[z1051,z0,z1,z4,z5,z6])],[(0,[z0,z307,z2,z148,z5,z6]),(0,[z0,z2,z1052,z4,z5,z6]),(0,[z0,z1,z2,z757,z5,z6]),(0,[z1053,z1,z2,z4,z5,z6]),(0,[z1054,z373,z2,z4,z5,z6]),(0,[z1055,z1,z2,z4,z5,z6])],[(0,[z0,z1056,z1,z2,z4,z5]),(0,[z0,z1057,z2,z4,z5,z6]),(0,[z205,z1,z287,z4,z5,z6])],[(0,[z7,z1,z2,z58,z5,z6]),(0,[z0,z1,z2,z731,z5,z6]),(0,[z0,z13,z14,z4,z5,z100]),(0,[z0,z2,z757,z69,z5,z6]),(0,[z0,z167,z4,z5,z44,z6]),(0,[z27,z0,z1,z2,z798,z6]),(0,[z0,z1,z5,z158,z185,z6])],[(0,[z390,z0,z1,z238,z2,z5]),(0,[z22,z133,z2,z4,z5,z44])],[(0,[z0,z1,z2,z5,z1058,z6]),(0,[z0,z1,z2,z4,z5,z1059]),(0,[z0,z1060,z2,z4,z5,z6]),(0,[z0,z310,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z1061]),(0,[z1,z2,z4,z5,z1062,z6])],[(0,[z0,z1,z2,z4,z5,z1063]),(0,[z97,z22,z1,z21,z4,z6])],[(0,[z1,z2,z4,z1064,z5,z6]),(0,[z22,z1,z13,z4,z5,z101]),(0,[z1065,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1066,z4,z5]),(0,[z0,z168,z2,z4,z90,z98])],[(0,[z309,z1,z2,z4,z5,z312]),(0,[z22,z1,z4,z5,z185,z6]),(0,[z1,z2,z1067,z4,z5,z6])],[(0,[z1,z2,z4,z1068,z5,z6]),(0,[z0,z35,z168,z2,z4,z5])],[(0,[z7,z1,z2,z562,z5,z6]),(0,[z1,z2,z4,z5,z1069,z6]),(0,[z9,z1,z2,z4,z57,z6]),(0,[z25,z1,z40,z47,z5,z6]),(0,[z22,z1,z2,z4,z62,z6]),(0,[z22,z1,z2,z554,z5,z6]),(0,[z0,z1,z58,z5,z45,z6]),(0,[z192,z0,z595,z1,z2,z5])],[(0,[z1,z8,z2,z57,z5,z6]),(0,[z1,z2,z4,z106,z43,z6]),(0,[z25,z1,z108,z47,z5,z6])],[(0,[z390,z308,z0,z1,z2,z6]),(0,[z0,z1070,z1,z2,z4,z5]),(0,[z63,z1,z2,z4,z5,z235]),(0,[z1,z2,z4,z61,z142,z6]),(0,[z0,z1071,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1072,z6]),(0,[z252,z1,z40,z4,z5,z6]),(0,[z22,z1,z2,z4,z690,z6]),(0,[z71,z1,z4,z43,z5,z6]),(0,[z0,z11,z29,z4,z5,z6]),(0,[z1073,z1,z2,z4,z5,z6]),(0,[z1074,z1,z2,z4,z5,z6])],[(0,[z7,z2,z4,z5,z102,z6]),(0,[z935,z2,z40,z4,z5,z6]),(0,[z224,z1,z4,z43,z5,z6]),(0,[z0,z1,z167,z4,z5,z6])],[(0,[z0,z2,z4,z5,z1016,z6]),(0,[z205,z1,z545,z4,z5,z6]),(0,[z1075,z1,z2,z4,z5,z6]),(0,[z0,z173,z2,z4,z451,z5])]],
   [[(0,[z309,z1,z238,z2,z4,z5]),(0,[z0,z1,z2,z5,z1076,z6]),(0,[z1,z2,z4,z5,z183,z6]),(0,[z0,z93,z1,z2,z4,z586])],[(0,[z0,z1077,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z189]),(0,[z0,z68,z2,z638,z5,z6]),(0,[z0,z2,z4,z5,z44,z437]),(0,[z1078,z1,z2,z4,z5,z6])],[(0,[z7,z816,z2,z4,z5,z6]),(0,[z0,z151,z1,z2,z5,z6]),(0,[z0,z614,z2,z4,z5,z100]),(0,[z0,z1,z2,z5,z710,z38])],[(0,[z1,z2,z56,z40,z4,z6]),(0,[z7,z1,z2,z4,z818,z6]),(0,[z1,z2,z4,z1079,z5,z6]),(0,[z1080,z151,z1,z2,z5,z6]),(0,[z0,z1081,z1,z4,z5,z6])],[(0,[z0,z1082,z1,z2,z4,z5]),(0,[z1,z2,z40,z5,z158,z6]),(0,[z0,z1,z2,z4,z1083,z5]),(0,[z1084,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z44,z443]),(0,[z63,z1,z2,z4,z5,z449]),(0,[z0,z1,z21,z5,z642,z6]),(0,[z0,z48,z1,z631,z4,z5])],[(0,[z0,z1,z2,z4,z1085,z6]),(0,[z390,z0,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z1086,z6]),(0,[z22,z1,z2,z4,z57,z6]),(0,[z63,z1,z2,z58,z5,z6]),(0,[z0,z133,z167,z4,z5,z44]),(0,[z139,z25,z0,z1,z2,z6]),(0,[z0,z1087,z2,z4,z5,z6])],[(0,[z109,z1,z2,z4,z61,z6]),(0,[z1,z764,z40,z4,z5,z6]),(0,[z0,z2,z5,z166,z336,z6]),(0,[z1,z2,z4,z5,z1088,z6]),(0,[z0,z1,z2,z4,z586,z6])],[(0,[z1089,z7,z1,z2,z4,z6]),(0,[z7,z1,z2,z637,z5,z6]),(0,[z22,z1,z596,z2,z4,z6]),(0,[z1,z2,z4,z5,z146,z817]),(0,[z304,z1,z2,z4,z560,z5]),(0,[z0,z1,z2,z4,z1090,z5]),(0,[z0,z48,z2,z4,z5,z284])],[(0,[z7,z137,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z45,z6]),(0,[z50,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1091,z5,z6]),(0,[z0,z2,z4,z91,z336,z6]),(0,[z0,z15,z2,z4,z5,z6]),(0,[z0,z1,z243,z4,z5,z6]),(0,[z0,z1092,z2,z4,z5,z6])],[(0,[z0,z476,z4,z5,z45,z6])],[(0,[z7,z1,z4,z5,z826,z6]),(0,[z184,z2,z4,z5,z6,z189])],[(0,[z22,z592,z2,z4,z5,z6]),(0,[z1,z2,z5,z260,z1093,z6])],[(0,[z7,z1,z2,z457,z5,z6]),(0,[z22,z2,z4,z5,z284,z6]),(0,[z1094,z1,z2,z4,z5,z6]),(0,[z97,z192,z0,z1,z2,z6]),(0,[z1,z2,z554,z5,z6,z306])],[(0,[z0,z68,z2,z69,z5,z6]),(0,[z0,z1,z2,z4,z1095,z5]),(0,[z0,z2,z1096,z4,z5,z6]),(0,[z0,z1,z1097,z4,z5,z6])],[(0,[z7,z1,z2,z5,z158,z6]),(0,[z1098,z1,z2,z4,z5,z6]),(0,[z97,z22,z1,z4,z65,z6]),(0,[z22,z1,z2,z4,z959,z6]),(0,[z173,z1,z2,z4,z108,z5]),(0,[z0,z2,z4,z5,z1099,z6]),(0,[z1100,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z1101]),(0,[z1,z2,z148,z40,z5,z6]),(0,[z521,z310,z1,z2,z4,z6]),(0,[z1,z1102,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1103]),(0,[z205,z1,z2,z58,z5,z6]),(0,[z7,z168,z2,z4,z5,z6]),(0,[z27,z1,z2,z40,z77,z6]),(0,[z0,z1,z4,z5,z1104,z6]),(0,[z0,z1,z4,z5,z1105,z6]),(0,[z27,z0,z1,z2,z4,z203])],[(0,[z7,z20,z1,z2,z37,z5]),(0,[z294,z1,z2,z4,z43,z5]),(0,[z1,z2,z4,z5,z1106,z6]),(0,[z1107,z1,z2,z4,z5,z6])],[(0,[z63,z1,z2,z58,z5,z122]),(0,[z0,z773,z29,z4,z5,z6]),(0,[z0,z20,z2,z4,z5,z369])],[(0,[z97,z419,z1,z2,z4,z6]),(0,[z0,z184,z316,z4,z5,z6])],[(0,[z0,z2,z4,z5,z1108,z6]),(0,[z0,z1,z1109,z4,z5,z6]),(0,[z1,z1110,z2,z4,z5,z6]),(0,[z2,z4,z5,z315,z6,z189]),(0,[z1,z2,z4,z5,z723,z6])],[(0,[z1,z2,z222,z40,z5,z6]),(0,[z377,z1,z2,z37,z5,z6]),(0,[z22,z128,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z90,z374])],[(0,[z22,z20,z2,z4,z5,z100]),(0,[z0,z1,z2,z4,z247,z6]),(0,[z0,z35,z1,z170,z4,z5]),(0,[z0,z1054,z2,z4,z5,z6]),(0,[z0,z1,z243,z554,z5,z6])],[(0,[z81,z390,z1,z82,z5,z6]),(0,[z0,z1,z2,z1111,z5,z6]),(0,[z0,z68,z304,z2,z69,z5]),(0,[z0,z1112,z2,z4,z5,z6])],[(0,[z109,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z247,z560,z6]),(0,[z0,z1113,z1,z2,z4,z6]),(0,[z1114,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1115,z6]),(0,[z0,z595,z2,z4,z5,z382]),(0,[z0,z48,z365,z4,z5,z65])],[(0,[z290,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1116,z5,z6]),(0,[z0,z1,z2,z554,z90,z5])],[(0,[z0,z1,z2,z4,z5,z1117]),(0,[z340,z308,z1,z2,z4,z6]),(0,[z7,z1,z2,z5,z642,z6]),(0,[z0,z1,z1118,z4,z5,z6]),(0,[z1,z2,z37,z40,z5,z38]),(0,[z2,z4,z43,z5,z315,z6]),(0,[z1,z2,z1119,z4,z5,z6]),(0,[z1120,z1,z2,z4,z5,z6]),(0,[z0,z184,z2,z4,z586,z6]),(0,[z0,z4,z5,z498,z315,z6])],[(0,[z0,z1,z1121,z4,z5,z6]),(0,[z1,z2,z4,z5,z1122,z6])],[(0,[z129,z1,z2,z4,z43,z6]),(0,[z22,z1,z2,z37,z5,z38])],[(0,[z1,z2,z40,z666,z5,z6]),(0,[z0,z1123,z1,z2,z4,z5]),(0,[z0,z1,z2,z1124,z5,z6]),(0,[z0,z133,z2,z4,z5,z678]),(0,[z0,z2,z4,z90,z118,z98])]],
   [[(0,[z159,z1,z2,z4,z57,z6]),(0,[z1,z2,z40,z5,z514,z6]),(0,[z97,z22,z1,z287,z4,z6]),(0,[z1125,z0,z1,z2,z4,z6]),(0,[z0,z365,z14,z4,z5,z6]),(0,[z0,z2,z4,z5,z1126,z6]),(0,[z27,z0,z1,z2,z203,z77])],[(0,[z1,z538,z82,z4,z5,z6]),(0,[z1,z2,z4,z43,z61,z6]),(0,[z0,z199,z2,z4,z5,z6]),(0,[z0,z68,z2,z378,z4,z5]),(0,[z0,z236,z173,z2,z4,z5]),(0,[z139,z0,z1,z2,z4,z6]),(0,[z0,z2,z4,z5,z1127,z6]),(0,[z1,z4,z5,z498,z6,z189])],[(0,[z25,z7,z1,z12,z5,z6]),(0,[z22,z1,z2,z58,z5,z6]),(0,[z1,z2,z4,z1128,z5,z6])],[(0,[z1129,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z47,z5,z6])],[(0,[z307,z2,z4,z43,z5,z6]),(0,[z25,z7,z1,z478,z5,z6]),(0,[z199,z2,z40,z4,z5,z6]),(0,[z1,z2,z4,z337,z43,z5]),(0,[z0,z79,z2,z4,z353,z6]),(0,[z1130,z0,z1,z4,z5,z6]),(0,[z1,z2,z378,z4,z560,z5])],[(0,[z1,z2,z1131,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z274])],[(0,[z0,z1,z1132,z4,z5,z6]),(0,[z390,z1,z187,z2,z5,z6]),(0,[z22,z1,z2,z402,z4,z6]),(0,[z0,z1,z4,z1133,z5,z6]),(0,[z0,z1134,z2,z4,z5,z6])],[(0,[z0,z1,z238,z2,z56,z4]),(0,[z0,z1,z2,z4,z1135,z6]),(0,[z27,z0,z1,z2,z5,z203])],[(0,[z7,z1,z2,z687,z5,z6]),(0,[z2,z40,z4,z5,z284,z6]),(0,[z1,z2,z24,z99,z5,z6]),(0,[z1,z2,z4,z1136,z5,z6]),(0,[z0,z1,z4,z5,z1137,z6]),(0,[z1,z4,z5,z547,z74,z6]),(0,[z1138,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z1139])],[(0,[z0,z1,z1140,z4,z5,z6]),(0,[z0,z1,z2,z1141,z5,z6]),(0,[z308,z0,z1,z238,z2,z4]),(0,[z205,z1,z373,z4,z5,z6]),(0,[z0,z1142,z2,z4,z5,z6]),(0,[z1,z2,z43,z5,z217,z6]),(0,[z1,z2,z99,z279,z5,z6]),(0,[z1,z2,z4,z5,z6,z1143]),(0,[z521,z68,z2,z69,z5,z6]),(0,[z0,z13,z2,z4,z5,z284])],[(0,[z22,z1,z2,z4,z163,z6])],[(0,[z0,z1,z4,z1144,z5,z6]),(0,[z7,z1,z873,z2,z4,z5]),(0,[z1145,z1,z2,z4,z5,z6]),(0,[z310,z1,z2,z4,z560,z6]),(0,[z1146,z1,z2,z4,z5,z6]),(0,[z780,z1,z2,z4,z5,z6]),(0,[z27,z0,z193,z1,z2,z77]),(0,[z1147,z1,z2,z4,z5,z6])],[(0,[z390,z1,z2,z40,z5,z6]),(0,[z0,z151,z113,z1,z2,z6])],[(0,[z0,z165,z238,z2,z4,z5]),(0,[z22,z2,z4,z5,z102,z6]),(0,[z1,z2,z4,z5,z1148,z6]),(0,[z1149,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1150]),(0,[z0,z2,z4,z1151,z5,z6])],[(0,[z31,z151,z1,z2,z5,z6])],[(0,[z1152,z1,z2,z4,z5,z6]),(0,[z1,z2,z1153,z4,z5,z6]),(0,[z1,z2,z37,z5,z189,z38])]],
   [[(0,[z81,z308,z1,z82,z4,z6]),(0,[z7,z1,z2,z4,z5,z274]),(0,[z1,z2,z1091,z43,z5,z6]),(0,[z0,z11,z606,z4,z5,z6]),(0,[z0,z79,z2,z4,z337,z5]),(0,[z0,z365,z4,z12,z5,z6]),(0,[z928,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1154,z6]),(0,[z1,z2,z40,z4,z91,z6]),(0,[z1,z2,z1155,z4,z5,z6]),(0,[z1156,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z672,z5,z6])],[(0,[z1,z2,z4,z43,z5,z6]),(0,[z22,z1,z4,z5,z1157,z6]),(0,[z464,z1,z54,z4,z12,z6]),(0,[z0,z1,z2,z88,z5,z203]),(0,[z0,z1,z1158,z4,z5,z6])],[(0,[z22,z1,z2,z4,z46,z5]),(0,[z0,z13,z29,z4,z5,z44]),(0,[z1,z2,z4,z1159,z5,z6]),(0,[z1,z2,z4,z352,z1160,z6])],[(0,[z0,z1,z2,z1161,z5,z6]),(0,[z109,z27,z1,z2,z77,z6]),(0,[z0,z592,z193,z2,z4,z5])],[(0,[z0,z1,z2,z4,z1162,z6])],[(0,[z205,z1,z847,z4,z5,z6]),(0,[z1163,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z217,z6])],[(0,[z7,z307,z2,z4,z5,z6]),(0,[z1,z2,z4,z1164,z5,z6])],[(0,[z7,z1,z170,z4,z5,z6]),(0,[z7,z1,z2,z130,z5,z6]),(0,[z109,z1,z2,z4,z258,z6]),(0,[z97,z0,z1,z4,z5,z274]),(0,[z0,z1,z1165,z2,z4,z5]),(0,[z0,z1,z2,z37,z586,z38])],[(0,[z0,z1,z2,z5,z28,z673]),(0,[z1,z2,z4,z91,z43,z6]),(0,[z1166,z1,z2,z5,z260,z6]),(0,[z25,z263,z1,z2,z5,z6])],[(0,[z154,z1,z2,z4,z5,z235]),(0,[z0,z1,z2,z4,z5,z207]),(0,[z0,z1167,z2,z4,z5,z6])],[(0,[z7,z1,z2,z4,z91,z6]),(0,[z1,z2,z4,z5,z1168,z6]),(0,[z0,z48,z4,z5,z65,z284])],[(0,[z7,z1,z2,z37,z5,z257]),(0,[z1,z2,z5,z28,z1169,z6]),(0,[z1,z2,z40,z4,z90,z98]),(0,[z184,z2,z4,z43,z5,z6])],[(0,[z1170,z22,z1,z2,z5,z6]),(0,[z22,z1,z2,z5,z158,z6]),(0,[z0,z20,z2,z4,z634,z5]),(0,[z0,z1,z2,z5,z274,z217])],[(0,[z0,z1171,z1,z4,z5,z6]),(0,[z81,z1,z373,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1172]),(0,[z0,z2,z4,z5,z315,z6]),(0,[z1,z2,z4,z955,z5,z6])]],
   [[(0,[z693,z2,z489,z4,z5,z6]),(0,[z22,z93,z1,z2,z5,z28]),(0,[z22,z168,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z806,z6]),(0,[z350,z1,z2,z4,z364,z6]),(0,[z0,z1,z2,z5,z28,z686])],[(0,[z7,z2,z4,z5,z336,z6]),(0,[z340,z1,z4,z5,z396,z6]),(0,[z0,z199,z2,z37,z4,z5]),(0,[z0,z2,z554,z5,z118,z6]),(0,[z1173,z1,z2,z4,z5,z6])],[(0,[z0,z1,z1174,z4,z5,z6]),(0,[z0,z68,z2,z247,z69,z6])],[(0,[z1,z40,z4,z5,z547,z6]),(0,[z1,z4,z43,z5,z45,z6]),(0,[z161,z0,z29,z4,z5,z6])],[(0,[z22,z1,z2,z4,z261,z6]),(0,[z22,z184,z2,z4,z5,z6]),(0,[z73,z0,z20,z2,z4,z5]),(0,[z27,z1,z2,z114,z77,z6]),(0,[z71,z0,z1,z34,z4,z6])],[(0,[z7,z912,z2,z4,z5,z6]),(0,[z9,z1,z2,z4,z711,z6]),(0,[z0,z1,z13,z4,z5,z351]),(0,[z0,z1,z2,z4,z1021,z98])],[(0,[z7,z1,z2,z5,z585,z6]),(0,[z109,z1,z2,z99,z5,z6]),(0,[z22,z1,z2,z4,z268,z6]),(0,[z729,z1,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z5,z359])],[(0,[z139,z1,z2,z40,z4,z6]),(0,[z0,z68,z417,z69,z5,z6]),(0,[z1,z2,z4,z1175,z5,z6]),(0,[z0,z294,z1,z4,z5,z547]),(0,[z1,z2,z1176,z4,z5,z6])],[(0,[z7,z1,z2,z4,z90,z98]),(0,[z2,z40,z4,z5,z102,z6]),(0,[z734,z1,z2,z4,z5,z6])],[(0,[z97,z22,z1,z54,z4,z6]),(0,[z1177,z1,z2,z4,z5,z6])],[(0,[z2,z4,z43,z5,z382,z6]),(0,[z0,z1,z773,z4,z5,z6]),(0,[z0,z1,z2,z37,z638,z5]),(0,[z1,z54,z55,z4,z12,z6]),(1,[z0,z1,z4,z5,z726])],[(0,[z22,z1,z2,z4,z468,z6]),(0,[z0,z1,z2,z4,z1021,z90]),(0,[z1,z2,z4,z1178,z5,z6])],[(0,[z1,z1179,z2,z4,z5,z6])],[(0,[z7,z224,z1,z4,z5,z6]),(0,[z1,z2,z4,z711,z142,z6]),(0,[z0,z224,z24,z4,z5,z6]),(0,[z0,z294,z1,z2,z4,z5]),(0,[z0,z1,z4,z845,z16,z6])],[(0,[z1,z847,z82,z4,z5,z6]),(0,[z0,z1,z2,z56,z4,z6]),(0,[z0,z1,z2,z1180,z5,z6]),(0,[z1,z2,z99,z69,z5,z6]),(0,[z0,z11,z227,z4,z5,z6]),(0,[z1,z4,z417,z560,z5,z6]),(0,[z192,z0,z1,z54,z2,z6]),(1,[z0,z1,z2,z37,z586])],[(0,[z1,z2,z40,z4,z364,z6]),(0,[z63,z1,z2,z4,z91,z6]),(0,[z192,z0,z1,z2,z5,z6])]],
   [[(0,[z1,z2,z847,z4,z5,z6]),(0,[z308,z0,z1,z2,z4,z6]),(0,[z1,z2,z4,z311,z5,z6]),(0,[z97,z0,z1,z217,z16,z6])],[(0,[z18,z932,z2,z4,z5,z6]),(0,[z0,z1181,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z711,z6]),(0,[z0,z1,z1182,z4,z5,z6]),(0,[z0,z1,z5,z260,z547,z6]),(0,[z1183,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z74,z6]),(0,[z0,z1,z2,z4,z1184,z5]),(0,[z0,z1185,z1,z2,z4,z5]),(0,[z0,z1,z2,z5,z1186,z6]),(0,[z365,z2,z40,z4,z5,z6]),(0,[z476,z2,z40,z4,z5,z6]),(0,[z309,z0,z1,z538,z4,z5]),(0,[z0,z20,z2,z4,z682,z5])],[(0,[z11,z29,z40,z4,z5,z6]),(0,[z1,z2,z4,z1187,z5,z6]),(0,[z1,z2,z4,z43,z258,z6]),(0,[z22,z35,z1,z2,z4,z10]),(0,[z1,z2,z4,z1188,z5,z6])],[(0,[z17,z200,z2,z4,z5,z6]),(0,[z263,z1,z2,z34,z88,z6]),(0,[z0,z2,z4,z586,z315,z6])],[(0,[z22,z1,z4,z5,z273,z6]),(0,[z1,z167,z4,z43,z5,z6]),(0,[z1,z2,z4,z90,z306,z98])],[(0,[z22,z1,z2,z4,z90,z6]),(0,[z0,z1189,z1,z2,z4,z5]),(0,[z0,z2,z4,z5,z1190,z6]),(1,[z1100,z1,z2,z4,z6]),(0,[z27,z71,z0,z1,z2,z6])],[(0,[z1,z2,z1111,z43,z5,z6]),(0,[z1191,z0,z1,z4,z5,z6])],[(0,[z27,z1,z2,z212,z5,z6]),(0,[z1192,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z798,z6])],[(0,[z0,z1193,z1,z2,z4,z5]),(0,[z22,z48,z1,z2,z4,z90]),(0,[z25,z0,z1,z4,z5,z472]),(0,[z0,z1194,z2,z4,z5,z6]),(0,[z1195,z1,z2,z4,z5,z6]),(0,[z0,z592,z2,z88,z5,z6]),(0,[z1,z2,z4,z586,z6,z189]),(0,[z0,z1,z2,z554,z10,z6])],[(0,[z0,z1,z2,z4,z1196,z6]),(0,[z205,z1,z2,z4,z91,z6]),(0,[z7,z1,z2,z4,z364,z6]),(0,[z858,z1,z2,z4,z5,z6]),(0,[z0,z1197,z1,z4,z5,z6]),(0,[z1198,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z88,z598,z6])],[(0,[z0,z1,z243,z5,z158,z6])],[(0,[z7,z79,z2,z4,z32,z6]),(0,[z1,z2,z4,z5,z1199,z6]),(0,[z63,z1,z2,z4,z91,z122]),(0,[z1,z2,z4,z5,z1200,z6]),(0,[z139,z0,z173,z1,z2,z4]),(0,[z97,z0,z595,z1,z4,z16])],[(0,[z0,z1,z2,z4,z5,z1201]),(0,[z1,z2,z99,z4,z5,z6]),(0,[z7,z1,z2,z37,z90,z5]),(0,[z0,z2,z4,z5,z1202,z6]),(0,[z0,z1203,z2,z4,z5,z6]),(0,[z0,z168,z243,z4,z5,z6])],[(0,[z7,z1,z2,z148,z5,z6]),(0,[z0,z1,z2,z4,z1204,z6])],[(0,[z0,z1,z13,z4,z5,z573]),(0,[z22,z1,z2,z4,z5,z274])]],
   [[(0,[z22,z1,z2,z4,z572,z6]),(0,[z0,z2,z4,z5,z188,z100])],[(0,[z7,z193,z1,z2,z4,z5]),(0,[z63,z2,z4,z5,z336,z122]),(0,[z0,z2,z4,z5,z945,z6]),(0,[z0,z168,z2,z4,z90,z5]),(0,[z1,z2,z5,z158,z6,z306])],[(0,[z7,z1,z4,z417,z5,z6]),(0,[z0,z1,z2,z4,z5,z817]),(0,[z0,z365,z29,z4,z5,z6]),(0,[z0,z1,z54,z4,z12,z6]),(0,[z0,z1,z2,z34,z477,z6])],[(0,[z22,z1,z2,z4,z405,z6]),(0,[z0,z1205,z2,z4,z5,z6]),(0,[z151,z1,z2,z43,z5,z6]),(0,[z1206,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1207,z6])],[(0,[z0,z1,z4,z5,z1208,z6]),(0,[z0,z1,z1209,z4,z5,z6]),(1,[z1,z2,z4,z711,z6]),(0,[z0,z1,z21,z4,z5,z472]),(0,[z0,z133,z2,z4,z5,z793]),(0,[z1,z2,z4,z108,z364,z6]),(0,[z1,z2,z5,z217,z1210,z6])],[(1,[z0,z1,z2,z798,z6]),(0,[z233,z1,z316,z4,z5,z6])],[(0,[z22,z1,z2,z4,z136,z6]),(0,[z22,z1,z2,z4,z423,z6]),(0,[z0,z2,z4,z5,z1211,z6]),(0,[z0,z151,z79,z2,z4,z6])],[(0,[z1,z2,z4,z439,z43,z6]),(0,[z22,z307,z2,z4,z5,z6]),(0,[z7,z1,z2,z5,z162,z6]),(0,[z7,z35,z1,z2,z37,z5]),(0,[z1212,z1,z2,z4,z5,z6]),(0,[z1213,z1,z2,z4,z5,z6])],[(0,[z1,z2,z40,z209,z5,z6]),(0,[z22,z1,z2,z4,z147,z6]),(0,[z0,z1214,z2,z4,z5,z6])],[(0,[z25,z0,z1,z288,z5,z6])],[(0,[z1215,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1216])],[(0,[z0,z1,z2,z4,z5,z1217]),(0,[z377,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z91,z6]),(0,[z1,z54,z2,z914,z4,z6])],[(0,[z0,z165,z2,z4,z5,z6]),(0,[z19,z932,z2,z4,z5,z6]),(0,[z1,z2,z58,z5,z146,z6]),(0,[z0,z1,z2,z5,z1218,z6]),(0,[z0,z133,z469,z2,z4,z5]),(0,[z0,z1219,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z1220]),(0,[z7,z595,z1,z2,z4,z5]),(0,[z304,z1,z2,z40,z4,z5]),(0,[z1,z54,z2,z4,z61,z6]),(0,[z1,z2,z4,z5,z41,z122]),(0,[z0,z2,z4,z5,z382,z6]),(0,[z139,z25,z0,z1,z4,z6]),(0,[z15,z2,z4,z5,z141,z6]),(0,[z233,z1,z2,z4,z586,z6]),(0,[z1,z4,z5,z185,z6,z306])],[(0,[z1,z2,z34,z43,z88,z6]),(0,[z1221,z0,z1,z2,z4,z6]),(0,[z0,z1,z8,z21,z5,z6]),(0,[z1,z2,z4,z5,z6,z1222])],[(0,[z0,z137,z1,z2,z56,z4]),(0,[z0,z1,z2,z1223,z5,z6]),(0,[z1,z2,z40,z34,z88,z6]),(0,[z0,z1,z2,z4,z1224,z6]),(0,[z22,z1,z2,z4,z620,z6]),(0,[z1,z2,z4,z5,z1093,z6])]],
   [[(0,[z1225,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z4,z5,z472]),(0,[z223,z1,z2,z4,z5,z41]),(0,[z1,z40,z4,z5,z185,z6]),(0,[z22,z2,z4,z5,z336,z6]),(0,[z0,z1,z2,z4,z5,z1226])],[(0,[z22,z1,z2,z4,z689,z6]),(0,[z1,z1227,z2,z4,z5,z6])],[(0,[z22,z1,z2,z4,z179,z6]),(0,[z1,z2,z99,z475,z5,z6]),(0,[z0,z2,z4,z5,z1228,z6]),(0,[z1,z2,z34,z4,z61,z6]),(0,[z1,z2,z43,z5,z166,z6])],[(0,[z0,z1,z2,z4,z1229,z6]),(0,[z1230,z1,z2,z4,z5,z6]),(0,[z1,z2,z1231,z4,z5,z6]),(0,[z0,z1232,z2,z4,z5,z6]),(0,[z0,z1,z2,z1233,z5,z6]),(0,[z0,z1,z54,z4,z845,z6])],[],[(0,[z1,z187,z4,z301,z5,z6]),(0,[z192,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z1234,z5,z6])],[(0,[z308,z1,z2,z40,z4,z6]),(0,[z1,z2,z40,z5,z6,z259]),(0,[z0,z1,z2,z1235,z5,z6]),(0,[z0,z1,z4,z91,z45,z6]),(0,[z1166,z1,z2,z4,z5,z6]),(0,[z139,z0,z236,z2,z4,z6])],[(0,[z7,z304,z1,z2,z4,z5]),(1,[z0,z151,z79,z2,z6]),(0,[z1236,z1,z2,z4,z5,z6])],[(0,[z1,z2,z212,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1237]),(0,[z0,z1,z1238,z4,z5,z6]),(0,[z0,z79,z2,z4,z945,z6]),(0,[z25,z0,z236,z47,z5,z6]),(0,[z192,z0,z2,z5,z382,z6]),(0,[z0,z1,z4,z5,z65,z581])],[(0,[z22,z1,z2,z4,z406,z6]),(0,[z31,z294,z1,z2,z4,z5]),(0,[z0,z252,z1,z5,z260,z6]),(0,[z0,z1,z2,z5,z1239,z6])],[(0,[z7,z1,z2,z34,z88,z6]),(0,[z0,z1,z4,z106,z45,z6])],[(0,[z22,z137,z1,z2,z4,z5]),(0,[z7,z1,z2,z4,z5,z472]),(0,[z784,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z1240,z5,z6])],[(0,[z340,z22,z1,z2,z4,z6]),(0,[z22,z224,z1,z4,z5,z6]),(0,[z1,z2,z1241,z43,z5,z6]),(0,[z1,z2,z4,z5,z1242,z6]),(0,[z0,z252,z1,z4,z337,z5])],[(0,[z7,z1,z2,z245,z5,z6]),(0,[z0,z252,z79,z4,z32,z6])],[(0,[z0,z932,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1243]),(0,[z1225,z1,z2,z554,z5,z6])],[(0,[z7,z1,z2,z5,z254,z6]),(0,[z1,z2,z1244,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z37,z586,z5])],[(0,[z0,z476,z2,z5,z166,z6]),(0,[z263,z1,z8,z2,z5,z6]),(0,[z1,z2,z1231,z554,z5,z6])],[(0,[z0,z1,z1245,z4,z5,z6]),(0,[z0,z1,z2,z1246,z5,z6]),(0,[z7,z1,z2,z5,z1169,z6]),(0,[z0,z1,z8,z706,z5,z6]),(0,[z1,z2,z4,z5,z6,z1247]),(0,[z192,z0,z15,z2,z5,z6])],[(0,[z7,z1,z2,z40,z5,z6]),(0,[z7,z1,z2,z296,z5,z6]),(0,[z22,z942,z2,z4,z5,z6]),(0,[z0,z1,z2,z1248,z4,z5]),(0,[z0,z1,z1249,z4,z5,z6])],[(0,[z1,z1250,z2,z4,z5,z6]),(0,[z0,z1,z2,z903,z5,z6]),(0,[z97,z0,z1,z4,z5,z472]),(0,[z0,z310,z304,z1,z2,z4]),(0,[z0,z1,z2,z4,z5,z1251])],[(0,[z22,z1,z2,z4,z470,z6]),(0,[z377,z1,z2,z4,z57,z6]),(0,[z0,z1,z2,z4,z5,z1252]),(0,[z0,z1,z4,z5,z1253,z6])],[(0,[z0,z1,z21,z347,z5,z6]),(0,[z0,z20,z2,z4,z5,z793]),(0,[z0,z1254,z1,z2,z4,z6])],[(0,[z97,z22,z1,z13,z4,z6]),(0,[z1255,z1,z2,z4,z5,z6]),(0,[z0,z14,z4,z5,z497,z6]),(0,[z0,z79,z2,z571,z4,z6]),(0,[z97,z0,z1,z4,z374,z6]),(0,[z377,z27,z1,z2,z77,z6])],[(0,[z0,z1,z2,z4,z1256,z6]),(0,[z7,z1,z2,z212,z5,z6]),(0,[z0,z2,z4,z451,z5,z6]),(0,[z0,z68,z310,z1,z2,z6]),(0,[z0,z310,z1,z2,z378,z4]),(0,[z0,z1,z4,z5,z1257,z6]),(0,[z366,z1,z8,z21,z5,z6])],[(0,[z81,z1,z82,z4,z5,z6]),(0,[z22,z1,z2,z4,z364,z6]),(0,[z0,z23,z2,z5,z612,z6]),(0,[z0,z1,z170,z4,z90,z5])],[(0,[z1,z40,z4,z5,z273,z6]),(0,[z1,z2,z4,z43,z5,z841]),(0,[z1,z2,z4,z5,z1258,z6]),(0,[z27,z0,z1,z356,z2,z6]),(0,[z0,z35,z1,z2,z554,z5])],[(0,[z25,z7,z1,z5,z65,z6]),(0,[z1,z243,z40,z4,z5,z6]),(0,[z2,z40,z4,z5,z336,z6]),(0,[z22,z1,z2,z4,z90,z449]),(0,[z22,z79,z2,z4,z32,z6]),(0,[z1,z2,z43,z5,z260,z6]),(0,[z0,z1,z2,z4,z5,z1259])],[(0,[z1,z2,z4,z206,z5,z143]),(0,[z0,z476,z538,z4,z5,z6])],[(0,[z22,z1,z2,z148,z5,z6]),(0,[z0,z1,z2,z4,z1260,z6]),(0,[z1,z2,z40,z731,z5,z6]),(0,[z0,z79,z294,z2,z4,z32]),(0,[z350,z1,z8,z2,z5,z6]),(0,[z139,z0,z1,z21,z4,z6]),(0,[z97,z290,z1,z4,z16,z6])],[(0,[z1,z238,z2,z40,z4,z5]),(0,[z1,z2,z4,z5,z1261,z6]),(0,[z7,z1,z2,z302,z5,z6]),(0,[z290,z1,z2,z4,z5,z274])],[(0,[z1,z2,z4,z1262,z5,z6]),(0,[z1,z2,z40,z5,z246,z6]),(0,[z0,z35,z1,z243,z4,z5])]],
   [[(0,[z81,z1,z847,z4,z5,z6]),(0,[z1263,z1,z2,z4,z5,z6]),(0,[z22,z193,z1,z2,z4,z5]),(0,[z595,z1,z2,z4,z43,z5]),(0,[z1,z2,z4,z1264,z5,z6])],[(0,[z880,z1,z2,z4,z5,z6]),(0,[z22,z1,z4,z417,z5,z6]),(0,[z27,z71,z0,z1,z77,z6]),(0,[z1265,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z5,z827,z6]),(0,[z22,z1,z2,z4,z324,z6]),(0,[z0,z1,z4,z337,z5,z547]),(0,[z1,z2,z4,z5,z6,z1266])],[(0,[z0,z1267,z2,z4,z5,z6])],[(0,[z97,z1,z2,z212,z4,z6]),(0,[z22,z1,z2,z4,z305,z6]),(0,[z0,z1,z243,z4,z90,z98])],[(0,[z22,z30,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z1268,z6]),(0,[z0,z11,z195,z4,z5,z6]),(0,[z1269,z0,z1,z4,z5,z6]),(0,[z1270,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z352,z43,z6]),(0,[z0,z1,z2,z378,z4,z5])],[(0,[z825,z1,z2,z4,z586,z6]),(0,[z0,z1,z2,z5,z28,z710])],[(0,[z7,z1,z2,z731,z5,z6]),(0,[z1,z2,z4,z43,z711,z6]),(0,[z0,z1,z2,z4,z5,z1271])],[(0,[z0,z1,z837,z2,z4,z5]),(0,[z1100,z0,z1,z2,z4,z6]),(1,[z0,z1,z2,z554,z90])],[(0,[z286,z265,z2,z4,z5,z6]),(0,[z1272,z1,z2,z4,z5,z6]),(0,[z22,z93,z1,z2,z4,z90]),(0,[z1,z2,z4,z1273,z5,z6]),(0,[z1,z2,z4,z5,z1274,z6]),(0,[z1275,z0,z1,z2,z5,z6])],[(0,[z250,z1,z2,z4,z5,z6]),(0,[z703,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z1276,z5,z6]),(0,[z0,z68,z2,z559,z5,z6]),(0,[z1277,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z44,z793]),(0,[z0,z1278,z2,z4,z5,z6])],[(0,[z149,z7,z1,z2,z5,z6]),(0,[z0,z68,z2,z378,z69,z5]),(0,[z0,z1,z2,z4,z337,z5]),(0,[z0,z20,z2,z687,z4,z5])],[(0,[z7,z1,z2,z347,z5,z6]),(0,[z7,z1,z2,z5,z348,z6]),(0,[z0,z1,z4,z5,z1279,z6]),(0,[z970,z1,z2,z4,z364,z6]),(0,[z1,z2,z4,z1160,z5,z6])],[(1,[z1,z847,z4,z5,z6]),(0,[z0,z1,z2,z4,z1280,z6]),(0,[z1,z2,z34,z4,z57,z6]),(0,[z1281,z1,z2,z4,z5,z6]),(0,[z0,z1,z1282,z4,z5,z6]),(0,[z0,z1,z4,z5,z498,z6])],[(0,[z0,z1,z2,z4,z779,z6]),(0,[z1,z316,z40,z4,z5,z6]),(0,[z1,z2,z212,z4,z90,z6]),(0,[z1283,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1284,z6])]],
   [[(0,[z0,z1285,z1,z2,z5,z6]),(0,[z1,z2,z4,z90,z61,z6])],[(0,[z1,z2,z40,z4,z586,z6]),(0,[z569,z1,z2,z4,z43,z6]),(0,[z193,z1,z2,z4,z5,z114])],[(0,[z995,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1286,z6]),(0,[z1,z2,z4,z1287,z5,z6]),(0,[z0,z2,z4,z5,z274,z382]),(0,[z1,z2,z1288,z4,z5,z6])],[(0,[z0,z1,z2,z1289,z5,z6]),(0,[z7,z1,z2,z360,z5,z6]),(0,[z7,z1,z167,z4,z5,z6])],[(0,[z7,z1,z316,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1290]),(0,[z1,z2,z4,z5,z203,z114])],[(0,[z18,z2,z4,z349,z5,z6]),(0,[z199,z2,z4,z43,z5,z6]),(0,[z1035,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z352,z6]),(0,[z233,z2,z4,z5,z315,z6])],[(0,[z1,z932,z2,z4,z5,z6]),(0,[z1,z2,z56,z4,z43,z6]),(0,[z0,z822,z2,z4,z5,z6]),(0,[z22,z304,z1,z2,z4,z5]),(0,[z1,z2,z4,z43,z5,z274]),(0,[z0,z1,z2,z4,z5,z1291]),(0,[z1,z2,z4,z5,z1292,z6]),(0,[z97,z0,z1,z4,z602,z6]),(0,[z0,z1,z2,z4,z1293,z6]),(0,[z0,z93,z199,z2,z4,z5])],[(0,[z0,z1,z1294,z4,z5,z6]),(0,[z1,z2,z4,z61,z5,z6]),(0,[z7,z1,z2,z5,z150,z6]),(0,[z0,z1,z2,z5,z1295,z6]),(0,[z0,z224,z1,z4,z247,z6]),(0,[z0,z49,z4,z5,z65,z6]),(0,[z1,z2,z4,z1296,z5,z6])],[(0,[z0,z365,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1297,z6])],[(0,[z1,z299,z82,z4,z5,z6])],[(0,[z68,z2,z40,z69,z5,z6]),(0,[z97,z22,z1,z343,z4,z6]),(0,[z1,z2,z4,z5,z146,z143])],[(0,[z1,z2,z40,z4,z5,z1103]),(0,[z22,z1,z170,z4,z5,z6]),(0,[z503,z23,z2,z24,z5,z6]),(0,[z139,z350,z1,z2,z4,z6]),(0,[z0,z48,z1,z4,z5,z65]),(0,[z0,z1,z1298,z4,z5,z6])],[(0,[z7,z1,z2,z4,z586,z6]),(0,[z0,z1,z2,z37,z5,z235])],[(0,[z0,z1,z1299,z4,z5,z6]),(0,[z7,z390,z1,z2,z5,z6]),(0,[z25,z7,z1,z13,z5,z6]),(0,[z0,z1,z4,z1300,z5,z6]),(0,[z25,z350,z1,z47,z5,z6]),(0,[z0,z1301,z1,z2,z4,z5])],[(0,[z0,z1,z1302,z4,z5,z6]),(0,[z604,z1,z2,z4,z43,z6]),(0,[z7,z2,z4,z5,z118,z6]),(0,[z7,z1,z243,z4,z5,z6]),(0,[z22,z582,z1,z2,z4,z6]),(0,[z1,z8,z2,z99,z5,z6]),(0,[z1,z2,z554,z43,z5,z6]),(0,[z0,z304,z1,z2,z4,z247]),(0,[z419,z1,z54,z2,z4,z6]),(0,[z1,z243,z4,z5,z6,z306])],[(0,[z205,z1,z229,z4,z5,z6]),(0,[z1303,z1,z2,z4,z5,z6]),(0,[z27,z0,z1,z273,z77,z6]),(0,[z0,z1,z2,z4,z1021,z5])]],
   [[(0,[z0,z1,z1304,z4,z5,z6])],[(0,[z105,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z1305,z5,z6]),(0,[z1,z2,z40,z4,z247,z6]),(0,[z0,z1,z4,z12,z690,z6]),(0,[z521,z1,z2,z378,z4,z5]),(0,[z0,z1,z2,z586,z28,z6])],[(0,[z1,z2,z40,z4,z1007,z6]),(0,[z0,z1,z2,z1306,z5,z6])],[(0,[z308,z1,z187,z2,z4,z6]),(0,[z1307,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1308]),(0,[z1,z2,z4,z5,z1309,z6]),(0,[z0,z1,z2,z809,z4,z6]),(0,[z22,z1,z2,z4,z386,z6]),(0,[z1,z4,z417,z43,z5,z6]),(0,[z0,z20,z2,z4,z5,z567]),(0,[z0,z1,z4,z5,z845,z6])],[(0,[z7,z1,z2,z400,z5,z6]),(0,[z0,z252,z1,z4,z5,z6]),(0,[z0,z1310,z2,z4,z5,z6]),(0,[z1,z2,z1311,z4,z5,z6])],[(0,[z1,z2,z1312,z4,z5,z6]),(0,[z0,z1313,z1,z2,z4,z5]),(0,[z0,z49,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1314]),(0,[z0,z1,z1315,z4,z5,z6])],[(0,[z0,z1316,z1,z2,z4,z5]),(0,[z0,z1,z5,z166,z45,z6]),(0,[z0,z173,z1,z2,z4,z5]),(0,[z97,z192,z0,z1,z4,z6]),(0,[z1317,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z43,z384,z6]),(0,[z0,z1,z1318,z4,z5,z6]),(0,[z22,z918,z2,z4,z5,z6]),(0,[z341,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z462,z5,z6]),(0,[z0,z1319,z2,z4,z5,z6]),(0,[z1,z2,z37,z99,z5,z6])],[(0,[z1,z2,z55,z4,z5,z6]),(0,[z7,z1,z1109,z4,z5,z6]),(0,[z1320,z1,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z90,z98]),(0,[z1,z2,z4,z5,z1321,z6])],[(0,[z22,z1,z2,z4,z556,z6]),(0,[z1,z170,z40,z4,z5,z6]),(0,[z2,z40,z4,z988,z5,z6])],[(0,[z0,z1,z2,z1322,z4,z6]),(0,[z0,z1,z2,z56,z148,z6]),(0,[z7,z1,z2,z4,z247,z6]),(0,[z1,z299,z4,z453,z5,z6]),(0,[z0,z1,z538,z5,z166,z6]),(0,[z1,z2,z4,z1323,z5,z6])],[(0,[z1324,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z1325,z6]),(0,[z1,z2,z4,z5,z1210,z6]),(0,[z0,z93,z184,z2,z4,z5])],[(0,[z0,z1,z2,z1326,z5,z6]),(0,[z308,z0,z1,z2,z148,z6]),(0,[z0,z403,z2,z4,z5,z44])],[(0,[z0,z1,z2,z1327,z5,z6]),(0,[z0,z165,z137,z2,z4,z5]),(0,[z168,z2,z40,z4,z5,z6]),(0,[z0,z1,z13,z4,z5,z131]),(0,[z0,z151,z79,z2,z5,z6]),(0,[z0,z15,z2,z4,z5,z274]),(0,[z233,z1,z2,z5,z28,z6])]],
   [[(0,[z0,z1,z2,z5,z1328,z6]),(0,[z1020,z1,z2,z4,z5,z6]),(0,[z97,z0,z1,z4,z502,z6])],[(0,[z252,z1,z4,z43,z5,z6]),(0,[z1,z2,z4,z5,z1329,z6]),(0,[z192,z0,z1,z12,z5,z6]),(0,[z2,z4,z5,z118,z6,z306])],[(0,[z1,z2,z82,z58,z5,z6]),(0,[z935,z2,z4,z43,z5,z6]),(0,[z0,z11,z344,z4,z5,z6]),(0,[z0,z1,z4,z5,z1330,z6]),(0,[z0,z310,z2,z24,z4,z6]),(0,[z1,z2,z1331,z4,z5,z6]),(0,[z192,z1,z2,z5,z141,z6]),(0,[z192,z0,z1,z2,z5,z274])],[(0,[z0,z1,z2,z5,z166,z6]),(0,[z1332,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1333,z5,z6]),(0,[z27,z0,z592,z1,z2,z6])],[(0,[z1,z2,z1014,z4,z5,z6]),(0,[z236,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z5,z798,z6]),(0,[z0,z2,z4,z5,z203,z102]),(0,[z341,z1,z4,z5,z185,z6])],[(0,[z22,z1,z2,z4,z444,z6]),(0,[z1,z2,z58,z40,z5,z6]),(0,[z151,z1,z2,z5,z74,z6]),(0,[z0,z1,z2,z785,z5,z6]),(0,[z1,z1334,z373,z2,z5,z6])],[(0,[z7,z23,z2,z24,z5,z6]),(0,[z7,z199,z2,z4,z5,z6]),(0,[z1,z40,z4,z417,z5,z6]),(0,[z0,z1,z2,z4,z5,z1335]),(0,[z139,z25,z0,z1,z5,z6]),(0,[z419,z1,z2,z34,z88,z6]),(0,[z341,z1,z2,z554,z5,z6])],[(0,[z0,z1,z2,z1241,z5,z6]),(0,[z22,z1,z2,z4,z587,z6]),(0,[z0,z1336,z2,z4,z5,z6]),(0,[z0,z1,z1334,z2,z5,z6])],[(0,[z1,z2,z82,z4,z91,z6]),(0,[z0,z1,z1337,z4,z5,z6]),(0,[z31,z1,z2,z4,z337,z5]),(0,[z0,z2,z4,z5,z6,z793])],[(0,[z0,z307,z2,z56,z4,z6]),(0,[z0,z1,z538,z4,z106,z6]),(0,[z1,z2,z4,z1338,z5,z6]),(0,[z1339,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1340,z5,z6]),(0,[z0,z1,z2,z1341,z5,z6]),(0,[z7,z1,z2,z458,z5,z6]),(0,[z1342,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z352,z6,z189])],[(0,[z70,z1,z2,z4,z5,z6]),(0,[z133,z2,z40,z4,z5,z44]),(0,[z9,z1,z2,z4,z204,z6]),(0,[z0,z151,z1,z5,z547,z6]),(0,[z25,z0,z1,z527,z5,z6]),(0,[z290,z595,z1,z2,z4,z5]),(0,[z1000,z192,z1,z2,z5,z6])],[(0,[z1,z2,z378,z40,z4,z5]),(0,[z0,z20,z2,z4,z5,z132])],[(0,[z0,z1343,z1,z2,z5,z6]),(0,[z0,z1344,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1345,z6]),(0,[z0,z1,z1346,z4,z5,z6])],[(0,[z0,z1,z538,z4,z5,z6]),(0,[z0,z1347,z2,z4,z5,z6]),(0,[z149,z1,z4,z301,z5,z6]),(0,[z63,z1,z4,z5,z45,z122]),(0,[z1348,z0,z1,z2,z5,z6]),(0,[z1,z2,z34,z311,z88,z6])],[(0,[z1,z238,z373,z2,z4,z5]),(0,[z1,z2,z1349,z4,z5,z6]),(0,[z1100,z1,z13,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z203]),(0,[z1350,z1,z2,z4,z352,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z835]),(0,[z0,z1,z2,z4,z106,z6]),(0,[z23,z2,z24,z43,z5,z6]),(0,[z1,z2,z1351,z4,z5,z6]),(0,[z1,z2,z1352,z4,z5,z6]),(0,[z1,z2,z4,z1353,z5,z6]),(0,[z0,z1,z2,z798,z77,z6]),(0,[z1354,z1,z2,z4,z5,z6]),(0,[z714,z1,z2,z4,z5,z6])],[(0,[z0,z476,z2,z4,z106,z6]),(0,[z1355,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z1356,z5,z6]),(0,[z1,z2,z4,z1357,z5,z6])],[(0,[z390,z309,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z1358,z6]),(0,[z0,z2,z24,z5,z226,z6]),(0,[z395,z0,z1,z13,z4,z5]),(0,[z1,z2,z4,z5,z1359,z6])],[(0,[z1,z2,z4,z5,z1169,z6]),(0,[z310,z1,z2,z40,z4,z6]),(0,[z22,z1,z13,z2,z4,z90]),(0,[z22,z1,z316,z4,z5,z6]),(0,[z0,z1044,z1,z2,z4,z5]),(0,[z2,z4,z43,z5,z284,z6]),(0,[z365,z2,z4,z43,z5,z6]),(0,[z476,z2,z4,z43,z5,z6]),(0,[z0,z1,z769,z4,z5,z6]),(0,[z0,z15,z595,z2,z4,z5]),(0,[z0,z49,z13,z4,z5,z6])],[(0,[z22,z1,z54,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z377,z1,z2,z4,z90,z6]),(0,[z7,z1,z2,z1014,z5,z6]),(0,[z1,z2,z40,z4,z5,z207]),(0,[z93,z1,z2,z43,z5,z28]),(0,[z1360,z1,z2,z4,z5,z6])],[(0,[z0,z476,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1361,z6]),(0,[z1080,z1,z2,z4,z5,z6]),(0,[z0,z151,z2,z87,z5,z6]),(0,[z70,z1,z13,z4,z5,z101])],[(0,[z22,z1,z2,z4,z204,z6]),(0,[z0,z1362,z1,z2,z4,z5]),(0,[z1,z1363,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z352,z38])],[(0,[z1,z4,z43,z5,z498,z6]),(0,[z1,z2,z4,z1364,z5,z6]),(0,[z0,z79,z536,z2,z4,z6]),(0,[z0,z1,z170,z4,z5,z100]),(0,[z263,z1,z2,z5,z28,z6]),(0,[z0,z2,z5,z158,z118,z6])],[(0,[z0,z1,z238,z2,z4,z5]),(0,[z1365,z1,z2,z4,z5,z6]),(0,[z236,z2,z4,z108,z5,z6]),(0,[z0,z2,z4,z5,z1366,z6]),(0,[z0,z1367,z2,z4,z5,z6])],[(0,[z7,z1,z2,z335,z5,z6]),(0,[z27,z0,z1,z2,z329,z6]),(0,[z0,z93,z1,z316,z4,z5])],[(0,[z0,z1,z2,z4,z851,z6]),(0,[z22,z1,z977,z4,z5,z6]),(0,[z22,z1,z2,z4,z586,z6])],[(0,[z1368,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z260,z6]),(0,[z97,z0,z1,z4,z845,z6]),(0,[z0,z48,z1,z4,z5,z726])],[(0,[z7,z1,z2,z175,z5,z6]),(0,[z7,z310,z1,z2,z4,z6]),(0,[z22,z133,z1,z2,z4,z90]),(0,[z22,z2,z4,z5,z118,z6]),(0,[z22,z1,z243,z4,z5,z6]),(0,[z1,z2,z1043,z43,z5,z6]),(0,[z1,z2,z1235,z43,z5,z6]),(0,[z0,z1,z1369,z4,z5,z6]),(0,[z0,z133,z2,z4,z5,z44]),(0,[z0,z1,z13,z4,z5,z692])],[(0,[z1370,z1,z2,z4,z5,z6]),(0,[z97,z192,z0,z1,z16,z6]),(0,[z0,z1,z4,z12,z163,z6])],[(0,[z0,z1,z2,z4,z1371,z6]),(0,[z317,z2,z4,z349,z5,z6]),(0,[z22,z595,z1,z2,z4,z5]),(0,[z0,z20,z2,z4,z5,z207]),(0,[z0,z2,z4,z87,z337,z5]),(0,[z0,z1,z2,z5,z1372,z6]),(0,[z0,z1,z4,z785,z5,z6]),(0,[z139,z0,z1,z8,z2,z6])]],
   [[(0,[z7,z1,z2,z4,z5,z207]),(0,[z252,z1,z4,z5,z74,z6])],[(0,[z17,z420,z2,z4,z5,z6]),(0,[z31,z252,z1,z4,z5,z6])],[(0,[z1,z2,z148,z140,z5,z6]),(0,[z22,z1,z2,z4,z320,z6]),(0,[z1373,z1,z2,z4,z5,z6]),(0,[z0,z252,z4,z87,z5,z6]),(0,[z0,z1,z4,z5,z1374,z6]),(0,[z168,z2,z4,z5,z6,z306]),(0,[z0,z243,z4,z5,z118,z6])],[(0,[z0,z1,z1375,z4,z5,z6]),(0,[z22,z1,z2,z4,z52,z6]),(0,[z0,z11,z4,z576,z5,z6]),(0,[z79,z2,z4,z74,z32,z6]),(0,[z139,z25,z0,z1,z47,z6]),(0,[z595,z1,z2,z4,z5,z141]),(0,[z0,z1,z2,z554,z5,z6])],[(0,[z7,z2,z4,z5,z315,z6]),(0,[z1,z2,z1376,z4,z5,z6]),(0,[z0,z1,z2,z4,z945,z6]),(0,[z0,z2,z4,z46,z451,z5]),(0,[z0,z4,z5,z185,z118,z6])],[(0,[z7,z11,z29,z4,z5,z6]),(0,[z0,z68,z536,z2,z5,z6]),(0,[z0,z20,z167,z4,z5,z6]),(0,[z1,z2,z4,z1377,z5,z6])],[(0,[z0,z137,z307,z2,z4,z5]),(0,[z1,z187,z847,z4,z5,z6]),(0,[z1,z2,z1378,z4,z5,z6])],[],[(0,[z1,z2,z4,z91,z146,z6])],[(0,[z464,z1,z2,z4,z5,z6]),(0,[z81,z1,z238,z82,z4,z5]),(0,[z1379,z2,z4,z43,z5,z6]),(0,[z1380,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z1381,z6])],[(0,[z7,z1,z8,z2,z5,z6]),(0,[z7,z151,z1,z2,z5,z6]),(0,[z139,z1,z2,z4,z43,z6]),(0,[z27,z1,z2,z43,z77,z6]),(0,[z0,z1382,z1,z2,z4,z6]),(0,[z0,z14,z2,z4,z5,z207])],[(0,[z0,z1,z2,z4,z870,z6]),(0,[z97,z22,z160,z1,z4,z6])],[(0,[z7,z1,z2,z5,z242,z6]),(0,[z22,z1,z2,z34,z88,z6]),(0,[z97,z0,z4,z382,z16,z6])],[(0,[z22,z1,z2,z4,z5,z472])],[(0,[z1,z238,z2,z4,z43,z5]),(0,[z1,z4,z43,z5,z547,z6]),(0,[z0,z1,z2,z4,z5,z1383]),(0,[z23,z250,z2,z24,z5,z6]),(0,[z0,z1,z316,z4,z586,z6]),(0,[z1384,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z59,z5,z6]),(0,[z1089,z0,z1,z2,z4,z6]),(0,[z0,z2,z24,z757,z5,z6]),(0,[z0,z2,z4,z5,z793,z100]),(0,[z0,z1,z2,z4,z1385,z5]),(0,[z0,z592,z2,z4,z5,z203]),(0,[z0,z193,z1,z4,z5,z273]),(0,[z0,z1386,z2,z4,z5,z6])]],
   [[(0,[z521,z1,z2,z4,z5,z6]),(0,[z0,z14,z278,z4,z5,z6]),(0,[z97,z7,z1,z4,z16,z6]),(0,[z109,z935,z2,z4,z5,z6]),(0,[z9,z1,z2,z4,z43,z6]),(0,[z0,z14,z167,z4,z5,z6]),(0,[z0,z1387,z2,z4,z5,z6]),(0,[z885,z1,z2,z5,z217,z6])],[(0,[z7,z15,z2,z4,z5,z6]),(0,[z7,z1,z4,z5,z45,z6]),(0,[z1,z54,z2,z212,z4,z6]),(0,[z1,z2,z4,z43,z5,z472]),(0,[z0,z1,z2,z106,z166,z6])],[(0,[z1,z2,z4,z1388,z5,z6]),(0,[z1389,z1,z2,z4,z5,z6]),(0,[z97,z0,z365,z4,z5,z6])],[(0,[z7,z1,z2,z56,z4,z6]),(0,[z22,z1,z2,z1124,z5,z6]),(0,[z2,z4,z43,z5,z102,z6])],[(0,[z0,z2,z4,z5,z44,z207]),(0,[z0,z1,z2,z554,z4,z90])],[(0,[z17,z932,z2,z4,z5,z6]),(0,[z518,z1,z287,z4,z5,z6]),(0,[z22,z23,z2,z24,z5,z6]),(0,[z22,z199,z2,z4,z5,z6]),(0,[z0,z236,z2,z4,z5,z6]),(0,[z0,z592,z2,z4,z5,z6]),(0,[z0,z1,z54,z4,z454,z6]),(0,[z104,z1,z2,z4,z5,z203])],[(0,[z7,z68,z2,z69,z5,z6]),(0,[z109,z1,z2,z5,z246,z6]),(0,[z0,z2,z4,z5,z284,z6]),(0,[z0,z1,z8,z785,z5,z6]),(0,[z0,z184,z4,z5,z498,z6]),(0,[z0,z1,z4,z586,z498,z6]),(0,[z1390,z1,z2,z4,z5,z6])],[(0,[z7,z1,z2,z318,z5,z6]),(0,[z0,z1,z4,z5,z547,z6]),(0,[z1391,z1,z2,z4,z5,z6])],[(0,[z932,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z1392,z5,z6]),(0,[z1,z2,z40,z4,z1204,z6]),(0,[z2,z40,z4,z5,z118,z6]),(0,[z97,z22,z1,z4,z16,z6]),(0,[z1393,z1,z2,z4,z5,z6]),(0,[z0,z79,z2,z4,z414,z6]),(0,[z1394,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z12,z261,z6]),(0,[z1395,z1,z2,z4,z5,z6]),(0,[z0,z93,z1,z2,z153,z5])],[(0,[z1,z2,z4,z1396,z5,z6]),(0,[z1397,z1,z2,z4,z5,z6]),(1,[z27,z71,z0,z1,z6]),(0,[z419,z1,z2,z4,z10,z6]),(0,[z0,z1398,z2,z4,z5,z6])],[(0,[z0,z236,z2,z4,z46,z5])],[(0,[z1,z2,z4,z1399,z5,z6]),(0,[z0,z1,z2,z1400,z5,z6])],[(0,[z205,z309,z1,z13,z4,z5]),(0,[z555,z200,z2,z4,z5,z6]),(0,[z22,z1,z2,z4,z43,z6]),(0,[z0,z1,z785,z47,z5,z6]),(0,[z0,z1401,z2,z4,z5,z6]),(1,[z0,z1,z4,z845,z6]),(0,[z0,z1402,z1,z2,z4,z5])],[(0,[z7,z1,z2,z248,z5,z6]),(0,[z321,z1,z343,z4,z5,z6]),(0,[z294,z1,z2,z4,z5,z74]),(0,[z0,z1,z2,z37,z5,z466]),(0,[z0,z184,z2,z4,z352,z6])],[(0,[z0,z1,z1403,z2,z4,z5]),(0,[z7,z1,z2,z5,z28,z6]),(0,[z15,z2,z40,z4,z5,z6]),(0,[z0,z1,z2,z1404,z5,z6]),(0,[z0,z2,z4,z1405,z5,z6]),(0,[z0,z1,z243,z4,z90,z5])],[(0,[z22,z20,z1,z2,z4,z90]),(0,[z1,z2,z4,z1048,z5,z6]),(0,[z263,z1,z2,z37,z5,z6]),(0,[z1350,z1,z2,z4,z5,z6])]],
   [[(0,[z22,z1,z299,z2,z4,z6]),(0,[z0,z20,z2,z4,z5,z100]),(0,[z0,z1,z2,z1406,z5,z6]),(0,[z1100,z1,z373,z2,z4,z6]),(0,[z1,z808,z373,z2,z4,z6]),(0,[z1407,z1,z2,z4,z5,z6]),(0,[z27,z71,z0,z1,z4,z6])],[(0,[z31,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z43,z613,z6]),(0,[z7,z1,z2,z696,z5,z6]),(0,[z71,z7,z1,z4,z5,z6]),(0,[z7,z1,z2,z580,z5,z6]),(0,[z0,z1379,z2,z4,z5,z6]),(0,[z0,z2,z37,z5,z315,z38]),(0,[z0,z1,z2,z37,z5,z710]),(0,[z0,z1,z2,z37,z5,z329])],[(0,[z0,z2,z4,z757,z5,z6]),(0,[z1408,z1,z2,z4,z5,z6])],[(0,[z27,z97,z25,z0,z1,z6]),(0,[z290,z1,z54,z2,z4,z6]),(0,[z0,z48,z1,z210,z4,z5])],[(0,[z81,z307,z82,z4,z5,z6]),(0,[z27,z7,z1,z2,z77,z6]),(0,[z25,z1,z47,z43,z5,z6]),(1,[z0,z68,z310,z2,z6]),(0,[z1409,z1,z2,z4,z5,z6]),(0,[z97,z0,z1,z4,z274,z16])],[(0,[z390,z1,z2,z5,z6,z122]),(0,[z1,z2,z4,z5,z1410,z6]),(0,[z1411,z1,z2,z4,z5,z6]),(0,[z0,z1412,z2,z4,z5,z6])],[(0,[z7,z1,z2,z593,z5,z6]),(0,[z0,z2,z4,z1413,z5,z6])],[(0,[z22,z1,z621,z2,z4,z6]),(0,[z7,z1123,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z1414,z6]),(0,[z1415,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z271,z6]),(0,[z1416,z1,z2,z4,z5,z6])],[(0,[z7,z308,z1,z2,z4,z6]),(0,[z1,z2,z4,z1417,z5,z6]),(0,[z1418,z1,z2,z4,z5,z6]),(0,[z31,z1,z2,z5,z260,z6]),(0,[z0,z1,z13,z438,z4,z5]),(0,[z0,z2,z4,z352,z315,z6])],[(0,[z1,z2,z40,z4,z1224,z6]),(0,[z71,z22,z1,z4,z5,z6]),(0,[z71,z0,z1,z88,z5,z6])],[(0,[z0,z1,z2,z4,z1419,z6]),(0,[z25,z0,z365,z4,z5,z6]),(0,[z341,z1,z2,z5,z158,z6])],[(0,[z0,z1420,z2,z4,z5,z6]),(0,[z25,z0,z1,z478,z5,z6]),(0,[z1,z13,z40,z4,z5,z101]),(0,[z0,z11,z30,z4,z5,z6]),(0,[z1421,z1,z2,z4,z5,z6]),(0,[z233,z1,z2,z4,z352,z6])],[(0,[z22,z310,z1,z2,z4,z6]),(0,[z27,z22,z1,z2,z77,z6]),(0,[z1,z243,z4,z43,z5,z6]),(0,[z0,z476,z2,z58,z5,z6]),(0,[z0,z1,z2,z4,z5,z1422]),(0,[z341,z168,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1423,z4,z5]),(0,[z0,z165,z2,z148,z5,z6]),(0,[z1,z2,z40,z4,z1229,z6]),(0,[z0,z1,z2,z1424,z5,z6]),(0,[z0,z2,z4,z5,z1425,z6]),(1,[z27,z0,z592,z2,z6])],[(0,[z7,z1,z2,z72,z5,z6]),(0,[z1426,z1,z2,z4,z5,z6]),(0,[z780,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z37,z4,z586])],[(0,[z19,z39,z2,z4,z5,z6]),(0,[z205,z1,z4,z5,z331,z6]),(0,[z22,z1,z2,z4,z5,z207]),(0,[z0,z1,z2,z5,z1427,z6]),(0,[z1428,z1,z2,z4,z5,z6]),(0,[z1429,z1,z2,z4,z5,z6])]],
   [[(0,[z693,z135,z2,z4,z5,z6]),(0,[z304,z1,z2,z4,z43,z5]),(0,[z0,z403,z1,z4,z5,z65]),(0,[z97,z192,z0,z1,z5,z6]),(0,[z1,z2,z1430,z4,z5,z6])],[(0,[z7,z165,z2,z4,z5,z6]),(0,[z25,z7,z160,z1,z5,z6]),(0,[z0,z1431,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1432])],[(0,[z1,z662,z82,z4,z5,z6]),(0,[z7,z2,z4,z5,z382,z6]),(0,[z7,z1,z2,z471,z5,z6]),(0,[z1,z2,z4,z46,z43,z5])],[(0,[z205,z0,z1,z238,z4,z5]),(0,[z22,z2,z4,z5,z315,z6]),(0,[z0,z1,z1433,z4,z5,z6]),(0,[z0,z1,z1434,z4,z5,z6]),(0,[z1,z2,z4,z5,z1435,z6]),(0,[z0,z1,z4,z12,z5,z274]),(0,[z0,z1,z1436,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z710])],[(0,[z94,z1,z2,z4,z5,z6]),(0,[z309,z1,z2,z4,z5,z257]),(0,[z0,z1,z1437,z4,z5,z6]),(0,[z1,z2,z40,z5,z217,z6]),(0,[z22,z11,z29,z4,z5,z6]),(0,[z0,z1038,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1438,z6]),(0,[z0,z1,z2,z4,z90,z414]),(0,[z1439,z1,z2,z4,z5,z6])],[(0,[z0,z1440,z1,z2,z4,z6]),(0,[z22,z1,z167,z4,z5,z6]),(0,[z1,z2,z4,z5,z1441,z6]),(0,[z0,z14,z4,z5,z177,z6])],[(0,[z1442,z1,z2,z4,z5,z6]),(0,[z25,z0,z1,z552,z5,z6]),(0,[z0,z2,z5,z382,z217,z6]),(0,[z0,z199,z2,z4,z90,z5]),(0,[z27,z71,z0,z1,z5,z6])],[(0,[z266,z1,z2,z4,z5,z6]),(0,[z11,z29,z4,z43,z5,z6]),(0,[z1,z2,z4,z1443,z5,z6]),(0,[z0,z1,z2,z4,z1444,z6]),(0,[z27,z0,z2,z102,z77,z6])],[(0,[z25,z7,z1,z8,z5,z6]),(0,[z67,z1,z2,z40,z5,z6]),(0,[z0,z876,z2,z4,z5,z6]),(0,[z0,z224,z310,z1,z4,z6]),(0,[z1,z2,z1445,z4,z5,z6])],[(0,[z308,z1,z2,z4,z43,z6]),(0,[z1,z2,z4,z213,z43,z6]),(0,[z1,z2,z4,z5,z146,z524]),(0,[z22,z151,z1,z2,z5,z6]),(0,[z1,z2,z43,z5,z158,z6]),(0,[z1,z2,z4,z247,z1159,z6]),(0,[z1,z2,z4,z1446,z5,z6]),(0,[z0,z1447,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1448]),(0,[z20,z2,z40,z4,z5,z100]),(0,[z431,z1,z2,z40,z5,z6]),(0,[z0,z1,z170,z4,z5,z44]),(0,[z0,z93,z1,z170,z4,z5]),(0,[z1449,z1,z2,z4,z5,z6]),(0,[z0,z1,z1450,z4,z5,z6])],[(0,[z412,z2,z4,z650,z5,z6]),(0,[z1,z4,z43,z5,z185,z6]),(0,[z0,z2,z4,z87,z517,z6]),(0,[z1451,z0,z1,z2,z4,z6]),(0,[z71,z104,z1,z4,z5,z6])],[(0,[z97,z25,z7,z1,z5,z6]),(0,[z0,z1,z4,z5,z1157,z6]),(0,[z0,z1452,z1,z2,z4,z5]),(0,[z0,z1453,z2,z4,z5,z6]),(0,[z0,z1454,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1455,z6]),(0,[z1,z238,z2,z4,z5,z122]),(1,[z1,z2,z731,z5,z6]),(0,[z67,z1,z2,z212,z5,z6]),(0,[z1170,z0,z1,z2,z5,z6]),(0,[z139,z1,z2,z4,z108,z6]),(0,[z0,z1,z2,z4,z46,z5]),(0,[z97,z1,z4,z141,z16,z6])],[(0,[z1,z2,z4,z1456,z5,z6]),(0,[z1457,z1,z2,z4,z5,z6]),(0,[z27,z104,z1,z2,z77,z6]),(0,[z1,z2,z1458,z4,z5,z6])],[(0,[z7,z1,z2,z5,z217,z6]),(0,[z7,z1,z2,z37,z5,z28]),(0,[z22,z1,z2,z4,z10,z6]),(0,[z1,z2,z4,z206,z91,z6]),(0,[z0,z1,z2,z4,z1459,z5]),(0,[z0,z156,z1,z13,z4,z5]),(0,[z97,z290,z1,z2,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 490) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 490).take 481) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 971).take 484) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1455).take 52) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1507)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [490, 481, 484, 52] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 203).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 302).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 410).take 91).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 501).take 11).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 97, 99, 108, 91, 11] = true :=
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

end PEqualNP.Outside.L_meta_91436

theorem PEqualNP.Outside.L_meta_91436 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901261952 * 2 ^ 32 + 3758129152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901261952 * 2 ^ 32 + 3758129152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91436.solve