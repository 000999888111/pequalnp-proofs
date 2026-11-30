import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88661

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
  Nat.testBit (3939035272 * 2 ^ 32 + 3905456264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00027841d50ec2aa#64 ++ 0x00013c20ea876155#64 ++ 0xafe7f8c3ff1fc7ff#64 ++ 0xd7f3fc61ff8fe3ff#64 : BitVec 256),
   (0x0049039c2a611d54#64 ++ 0x002481ce15308eaa#64 ++ 0xdff90ffc3fe1ffff#64 ++ 0xeffc87fe1ff0ffff#64 : BitVec 256),
   (0x44360d2eccb66998#64 ++ 0xa21b0697665b34cc#64 ++ 0xf2fe0f3fccfe7998#64 ++ 0x797f079fe67f3ccc#64 : BitVec 256),
   (0xd2fdb03770fb81e0#64 ++ 0x697ed81bb87dc0f0#64 ++ 0xe4fff03ff0ff81e1#64 ++ 0x727ff81ff87fc0f0#64 : BitVec 256),
   (0x319fdec000ddf600#64 ++ 0x18cfef60006efb00#64 ++ 0xf8dfffc000fffe00#64 ++ 0x7c6fffe0007fff00#64 : BitVec 256),
   (0x0fbfeffbbf000000#64 ++ 0x07dff7fddf800000#64 ++ 0x00bfffffff000001#64 ++ 0x805fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000248408504420a 0x0001242042822105 0x0b0008c00f00461e 0x858004600780230f

def z1 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z2 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z3 : W := mkw 0x0fbfeffbbf04420a 0x07dff7fddf822105 0x0bbfffffff00461f 0x85dfffffff80230f

def z4 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z5 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z6 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z7 : W := mkw 0x0049029022411444 0x0024814811208a22 0x0d0100c033018667 0x868080601980c333

def z8 : W := mkw 0x02bda03330000000 0x015ed01998000000 0x00bff03ff0000001 0x005ff81ff8000000

def z9 : W := mkw 0x04360d2a8c946000 0x021b0695464a3000 0xf0fe0f3fccfe7800 0x787f079fe67f3c00

def z10 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x00bfffffff000001 0x805fffffff800000

def z11 : W := mkw 0x50bd902640fb8180 0x285ec813207dc0c0 0xe0fff03fc0ff8180 0x707ff81fe07fc0c0

def z12 : W := mkw 0xd2fd803620f10140 0x697ec01b107880a0 0x4018003c00e00000 0x200c001e00700000

def z13 : W := mkw 0xd2fff877f5ffc3ea 0x697ffc3bfaffe1f5 0xeffff8ffffffc7ff 0xf7fffc7fffffe3ff

def z14 : W := mkw 0x40360826c4b64188 0x201b0413625b20c4 0xe2fe083fccfe4198 0x717f041fe67f20cc

def z15 : W := mkw 0xd2fdb03770fb9df4 0x697ed81bb87dcefa 0xfffff03ff0ffffff 0x7ffff81ff87fffff

def z16 : W := mkw 0x0e20202395000000 0x07101011ca800000 0x00000003c0000000 0x00000001e0000000

def z17 : W := mkw 0xc260003620200140 0x6130001b101000a0 0x0000003c00000000 0x0000001e00000000

def z18 : W := mkw 0x3009128000ddf600 0x18048940006efb00 0xf8d90fc000fffe00 0x7c6c87e0007fff00

def z19 : W := mkw 0x0fb6ec6395000000 0x07db7631ca800000 0x0006f003c0000000 0x00037801e0000000

def z20 : W := mkw 0x4000000440b66998 0xa0000002205b34cc 0xf240000000fe7998 0x79200000007f3ccc

def z21 : W := mkw 0x00160c0000946000 0x000b0600004a3000 0xf0de0f0000fe7800 0x786f0780007f3c00

def z22 : W := mkw 0x31dfdfdc2afdff54 0x18efefee157effaa 0xfffffffc3fffffff 0xfffffffe1fffffff

def z23 : W := mkw 0x0fb6efeb9f000000 0x07db77f5cf800000 0x0006ffc3cf000000 0x80037fe1e7800000

def z24 : W := mkw 0x4e362d3fffb66998 0xa71b169fffdb34cc 0xf2fe0f3ffffe7999 0xf97f079fffff3ccc

def z25 : W := mkw 0x04020d088c046818 0x820106844602340c 0x12000f000c007818 0x0900078006003c0c

def z26 : W := mkw 0x4420012ecc220998 0xa2100097661104cc 0x0220003fcc000198 0x0110001fe60000cc

def z27 : W := mkw 0xd040100440fb81e0 0x68200802207dc0f0 0xe440000000ff81e0 0x72200000007fc0f0

def z28 : W := mkw 0x92c9b39d3a699d74 0x4964d9ce9d34ceba 0xdff9fffc3fe1ffff 0xeffcfffe1ff0ffff

def z29 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x2b06f8c3cf1e461e 0x95837c61e78f230f

def z30 : W := mkw 0x044b0f9cae657d5c 0x822587ce5732beae 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z31 : W := mkw 0x0fbda7bb3a000000 0x07ded3dd9d000000 0x00bff73ff0000001 0x005ffb9ff8000000

def z32 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x2d07f0c3f31f8667 0x9683f861f98fc333

def z33 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0x2807f0c0001f8600 0x1403f860000fc300

def z34 : W := mkw 0x00026841d50200aa 0x00013420ea810055 0x07a7f8c3ff0001ff 0x83d3fc61ff8000ff

def z35 : W := mkw 0x0002684195000000 0x00013420ca800000 0x00a7f8c3ff000001 0x8053fc61ff800000

def z36 : W := mkw 0x0e20213bbf000000 0x0710109ddf800000 0x0020003fff000001 0x8010001fff800000

def z37 : W := mkw 0x319d968000d9b400 0x18cecb40006cda00 0xf0dff70000ffb800 0x786ffb80007fdc00

def z38 : W := mkw 0x0009028000411400 0x0004814000208a00 0xd8d90fc000e1fe00 0x6c6c87e00070ff00

def z39 : W := mkw 0xd2f4b03770ba81e0 0x697a581bb85d40f0 0x2426f03ff01e01e1 0x1213781ff80f00f0

def z40 : W := mkw 0xd2b4b023509a80a0 0x695a5811a84d4050 0x2006f003c01e0000 0x10037801e00f0000

def z41 : W := mkw 0xf3fffef770fff7e0 0x79ffff7bb87ffbf0 0xfcfffffff0ffffe1 0x7e7ffffff87ffff0

def z42 : W := mkw 0x4034002640b20180 0x201a0013205900c0 0xe0fe003fc0fe0180 0x707f001fe07f00c0

def z43 : W := mkw 0x03bfeef330000000 0x01dff77998000000 0x00bffffff0000001 0x005ffffff8000000

def z44 : W := mkw 0x92c9b29132499464 0x4964d9489924ca32 0x0d01f0c033018667 0x8680f8601980c333

def z45 : W := mkw 0xc0400004402201e0 0x60200002201100f0 0x04000000000001e0 0x02000000000000f0

def z46 : W := mkw 0x0f8befd9bf000000 0x07c5f7ecdf800000 0x0001ffc03f000001 0x8000ffe01f800000

def z47 : W := mkw 0x319ffec1d5dff6aa 0x18cfff60eaeffb55 0xf8dfffc3c0fffe00 0x7c6fffe1e07fff00

def z48 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x2006f003c01e0000 0x10037801e00f0000

def z49 : W := mkw 0x0fffefffbf611d54 0x07fff7ffdfb08eaa 0xdfffffffffe1ffff 0xeffffffffff0ffff

def z50 : W := mkw 0x00000000c4020088 0x0000000062010044 0x02200003cc000198 0x01100001e60000cc

def z51 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x5d1907fc33e1be67 0xae8c83fe19f0df33

def z52 : W := mkw 0x3189d2c000499600 0x18c4e9600024cb00 0x0801f0c000018600 0x0400f8600000c300

def z53 : W := mkw 0x0fbfeef3b7000000 0x07dff779db800000 0x0007f0c3f3000001 0x8003f861f9800000

def z54 : W := mkw 0xc2fda037702201e0 0x617ed01bb81100f0 0x04bff03ff00001e1 0x025ff81ff80000f0

def z55 : W := mkw 0x00027841500ec2a0 0x00013c20a8076150 0xace7f8c3f01fc7e1 0x5673fc61f80fe3f0

def z56 : W := mkw 0x44362d2fddb669ba 0xa21b1697eedb34dd 0xf7fe0f3ffffe79ff 0xfbff079fffff3cff

def z57 : W := mkw 0x3189d2c000ddf600 0x18c4e960006efb00 0xf841f0c000fffe00 0x7c20f860007fff00

def z58 : W := mkw 0x04360d2a8c046818 0x821b06954602340c 0x12be0f3fcc007818 0x095f079fe6003c0c

def z59 : W := mkw 0x00003001500a80a0 0x00001800a8054050 0xa4e7f003f01f81e1 0x5273f801f80fc0f0

def z60 : W := mkw 0x3fbffffbbfddf600 0x1fdffffddfeefb00 0xf8fffffffffffe01 0xfc7fffffffffff00

def z61 : W := mkw 0xf3fdb6b770fbb5e0 0x79fedb5bb87ddaf0 0xf4fff73ff0ffb9e1 0x7a7ffb9ff87fdcf0

def z62 : W := mkw 0x0d024fc88f000000 0x068127e447800000 0x00000fc00f000000 0x800007e007800000

def z63 : W := mkw 0x0000010c08200910 0x0000008604100488 0xd2f80f3c0ce07998 0x697c079e06703ccc

def z64 : W := mkw 0x44360faeceb67d9c 0xa21b07d7675b3ece 0xfbfe0fffcffe7f9e 0xfdff07ffe7ff3fcf

def z65 : W := mkw 0x319fcec000d57600 0x18cfe760006abb00 0x58180fc000e07e00 0x2c0c07e000703f00

def z66 : W := mkw 0x0049001420610140 0x0024800a103080a0 0xcff908fc3fe1c7ff 0xe7fc847e1ff0e3ff

def z67 : W := mkw 0x75ffdffeeeffffdc 0xbaffefff777fffee 0xffffffffffffffff 0xffffffffffffffff

def z68 : W := mkw 0x00027bc9df0edebe 0x00013de4ef876f5f 0xbfe7ffc3ff1fffff 0xdff3ffe1ff8fffff

def z69 : W := mkw 0x01024ec000000000 0x0081276000000000 0x00000fc000000000 0x000007e000000000

def z70 : W := mkw 0x0002484085000000 0x0001242042800000 0x000008c00f000000 0x8000046007800000

def z71 : W := mkw 0x0e20213bff0200aa 0x0710109dff810055 0x0720003fff0001ff 0x8390001fff8000ff

def z72 : W := mkw 0x0049339d7a6b9df4 0x002499cebd35cefa 0xffffffffffffffff 0xffffffffffffffff

def z73 : W := mkw 0x000903982a000000 0x000481cc15000000 0x00b90ffc3f000001 0x805c87fe1f800000

def z74 : W := mkw 0x309d900000ddf600 0x184ec800006efb00 0xf8dff00000fffe00 0x7c6ff800007fff00

def z75 : W := mkw 0x54bf9d2eccffe998 0xaa5fce97667ff4cc 0xf2ffff3fccfff998 0x797fff9fe67ffccc

def z76 : W := mkw 0x0000000000000000 0x0000000000000000 0x8fe108c03f01c7ff 0xc7f084601f80e3ff

def z77 : W := mkw 0x4420012e08200910 0xa210009704100488 0x0000003c00000000 0x0000001e00000000

def z78 : W := mkw 0x0000704111088222 0x0000382088844111 0x0d01f0c033018667 0x8680f8601980c333

def z79 : W := mkw 0xd040100440ffc3ea 0x68200802207fe1f5 0xef40000000ffc7fe 0x77a00000007fe3ff

def z80 : W := mkw 0x0fbfefffbf200910 0x07dff7ffdf900488 0xd2ffffffffe07999 0xe97ffffffff03ccc

def z81 : W := mkw 0x0fb6ec6395000000 0x07db7631ca800000 0x00a7f8c3ff000001 0x8053fc61ff800000

def z82 : W := mkw 0x0049029022411444 0x0024814811208a22 0x0000000000000000 0x0000000000000000

def z83 : W := mkw 0x000000000004420a 0x0000000000022105 0x0b0000000000461e 0x058000000000230f

def z84 : W := mkw 0x0002080000044000 0x0001040000022000 0xa0c60800001e4000 0x50630400000f2000

def z85 : W := mkw 0x0d9fcfc88f000000 0x06cfe7e447800000 0x009fffc00f000000 0x804fffe007800000

def z86 : W := mkw 0x000b6bd9bf000000 0x0005b5ecdf800000 0x00bfffffff000001 0x805fffffff800000

def z87 : W := mkw 0x004b7bddff6fdffe 0x0025bdeeffb7efff 0xffffffffffffffff 0xffffffffffffffff

def z88 : W := mkw 0x00002001d50200aa 0x00001000ea810055 0x07200003ff0001ff 0x83900001ff8000ff

def z89 : W := mkw 0x0040011c2a200954 0x0020008e151004aa 0x0720003c3f0001ff 0x8390001e1f8000ff

def z90 : W := mkw 0xc2602037702201e0 0x6130101bb81100f0 0x0420003ff00001e1 0x0210001ff80000f0

def z91 : W := mkw 0xd2fdb3bf7afb9df4 0x697ed9dfbd7dcefa 0xffffffffffffffff 0xffffffffffffffff

def z92 : W := mkw 0x04360d2a8c000000 0x021b069546000000 0x00be0f3fcc000000 0x005f079fe6000000

def z93 : W := mkw 0x4fbfefffffb66998 0xa7dff7ffffdb34cc 0xf2fffffffffe7999 0xf97fffffffff3ccc

def z94 : W := mkw 0x3fbfeffbbfd13400 0x1fdff7fddfe89a00 0x50bfffffffe03801 0xa85ffffffff01c00

def z95 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x5b180ffc0fe07e1e 0xad8c07fe07f03f0f

def z96 : W := mkw 0x2d024fc88f047600 0x168127e447823b00 0x18000fc00f007e00 0x8c0007e007803f00

def z97 : W := mkw 0xf2fdb03770fff7e0 0x797ed81bb87ffbf0 0xfcfff03ff0ffffe1 0x7e7ff81ff87ffff0

def z98 : W := mkw 0x0fbd87ba2a000000 0x07dec3dd15000000 0x0018073c00000000 0x000c039e00000000

def z99 : W := mkw 0x0fbffffbff0ec2aa 0x07dffffdff876155 0xafffffffff1fc7ff 0xd7ffffffff8fe3ff

def z100 : W := mkw 0x004b0b9cee675ddc 0x002585ce7733aeee 0xffff0fffffffffff 0xffff87ffffffffff

def z101 : W := mkw 0x0400050808002810 0x8200028404001408 0x1000070000003800 0x0800038000001c00

def z102 : W := mkw 0x4034012e48b20990 0x201a0097245904c8 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z103 : W := mkw 0x0049001420610140 0x0024800a103080a0 0xc4f9003c30e181e1 0x627c801e1870c0f0

def z104 : W := mkw 0x0040000400611d54 0x0020000200308eaa 0xdf40000000e1fffe 0x6fa000000070ffff

def z105 : W := mkw 0xd2bdb033709a80a0 0x695ed819b84d4050 0x20bff03ff01e0001 0x105ff81ff80f0000

def z106 : W := mkw 0x3196dc40009ce200 0x18cb6e20004e7100 0x2006f000001e0000 0x10037800000f0000

def z107 : W := mkw 0x447f0fbeeef77ddc 0xa23f87df777bbeee 0xffff0fffffffffff 0xffff87ffffffffff

def z108 : W := mkw 0x4fbfeffbff966088 0xa7dff7fdffcb3044 0x20bfffffff1e0001 0x905fffffff8f0000

def z109 : W := mkw 0x25024fc88c047e18 0x928127e446023f0c 0x1a000fc00c007e18 0x0d0007e006003f0c

def z110 : W := mkw 0x0000000000000000 0x0000000000000000 0x00a108c03f000001 0x805084601f800000

def z111 : W := mkw 0x000b5ac0004dd600 0x0005ad600026eb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z112 : W := mkw 0x0b89f2d133088222 0x05c4f96899844111 0x0d01f0c033018667 0x8680f8601980c333

def z113 : W := mkw 0x719fdec440ffff98 0xb8cfef62207fffcc 0xfadfffc000ffff98 0x7d6fffe0007fffcc

def z114 : W := mkw 0x4d364feecfb66998 0xa69b27f767db34cc 0xf2fe0fffcffe7998 0xf97f07ffe7ff3ccc

def z115 : W := mkw 0x4034002600b00100 0x201a001300580080 0x4018003c00e00000 0x200c001e00700000

def z116 : W := mkw 0x31dfded022ddf644 0x18efef68116efb22 0xfddfffc033fffe67 0xfeefffe019ffff33

def z117 : W := mkw 0x02bd803220000000 0x015ec01910000000 0x0018003c00000000 0x000c001e00000000

def z118 : W := mkw 0x75bfdfeeccffff98 0xbadfeff7667fffcc 0xfaffffffccffff98 0x7d7fffffe67fffcc

def z119 : W := mkw 0x7000100440ffff98 0xb8000802207fffcc 0xfa40000000ffff98 0x7d200000007fffcc

def z120 : W := mkw 0x00024bc88f045e1e 0x000125e447822f0f 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z121 : W := mkw 0x44367c63d59ee2aa 0xa21b3e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z122 : W := mkw 0x0fb6fc63d50ec2aa 0x07db7e31ea876155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z123 : W := mkw 0xf7fffffffcfffff8 0xfbfffffffe7ffffc 0xfefffffffcfffff9 0x7f7ffffffe7ffffc

def z124 : W := mkw 0x8240201130000060 0x4120100898000030 0x0400000030000061 0x0200000018000030

def z125 : W := mkw 0x1fbffffbbfd98000 0x0fdffffddfecc000 0xe0ffffffffff8001 0xf07fffffffffc000

def z126 : W := mkw 0x21024ec000047600 0x1081276000023b00 0x18000fc000007e00 0x0c0007e000003f00

def z127 : W := mkw 0x00001000400ec2aa 0x0000080020076155 0xaf400000001fc7fe 0x57a00000000fe3ff

def z128 : W := mkw 0x319d868000d13400 0x18cec34000689a00 0x5018070000e03800 0x280c038000701c00

def z129 : W := mkw 0xc2603037702a81e0 0x6130181bb81540f0 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z130 : W := mkw 0x92c9b01130498060 0x4964d8089824c030 0x0401f00030018061 0x0200f8001800c030

def z131 : W := mkw 0x00026841d50642aa 0x00013420ea832155 0x0f2008c3ff0047ff 0x87900461ff8023ff

def z132 : W := mkw 0x00401004406fdffe 0x002008022037efff 0xff40000000fffffe 0x7fa00000007fffff

def z133 : W := mkw 0x4fbfefffffb20180 0x27dff7ffffd900c0 0xe0fffffffffe0181 0xf07fffffffff00c0

def z134 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z135 : W := mkw 0x00021800c40ec2aa 0x00010c0062076155 0xafe60803cc1fc7fe 0x57f30401e60fe3ff

def z136 : W := mkw 0x0002784195088222 0x00013c20ca844111 0x0da7f8c3ff018667 0x86d3fc61ff80c333

def z137 : W := mkw 0x109d900000d98000 0x084ec800006cc000 0xe0dff00000ff8000 0x706ff800007fc000

def z138 : W := mkw 0x214b4fdc2a657f54 0x10a5a7ee1532bfaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z139 : W := mkw 0x0002090ccc264998 0x00010486661324cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z140 : W := mkw 0x44760d3eeeb669dc 0xa23b069f775b34ee 0xf7fe0f3ffffe79ff 0xfbff079fffff3cff

def z141 : W := mkw 0x0d024fc88f046818 0x868127e44782340c 0x12000fc00f007818 0x890007e007803c0c

def z142 : W := mkw 0x40360c2640b66180 0x201b0613205b30c0 0xf0fe0f3fc0fe7980 0x787f079fe07f3cc0

def z143 : W := mkw 0x004972d133499666 0x0024b96899a4cb33 0x0d01f0c033018667 0x8680f8601980c333

def z144 : W := mkw 0x00025840000cc200 0x00012c2000066100 0xa8c7f8c0001fc600 0x5463fc60000fe300

def z145 : W := mkw 0x75bf8faeccf77d98 0xbadfc7d7667bbecc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z146 : W := mkw 0x319ffec1d5dff6aa 0x18cfff60eaeffb55 0xffffffc3ffffffff 0xffffffe1ffffffff

def z147 : W := mkw 0x00025840c40ec288 0x00012c2062076144 0xaae7f8c3cc1fc798 0x5573fc61e60fe3cc

def z148 : W := mkw 0x4434052e08b02910 0xa21a029704581488 0x5018073c00e03800 0x280c039e00701c00

def z149 : W := mkw 0x21025ec0000cf600 0x10812f6000067b00 0xb8c7ffc0001ffe00 0x5c63ffe0000fff00

def z150 : W := mkw 0x0fbfeffbbf946000 0x07dff7fddfca3000 0xf0fffffffffe7801 0xf87fffffffff3c00

def z151 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x8fffffffff01c7ff 0xc7ffffffff80e3ff

def z152 : W := mkw 0x3fbffffbffdff6aa 0x1fdffffdffeffb55 0xffffffffffffffff 0xffffffffffffffff

def z153 : W := mkw 0x3002584000ddf600 0x18012c20006efb00 0xf8c7f8c000fffe00 0x7c63fc60007fff00

def z154 : W := mkw 0x3196dc40009ce200 0x18cb6e20004e7100 0xf0deff0000fe7800 0x786f7f80007f3c00

def z155 : W := mkw 0x3fb6fc63959ce200 0x1fdb7e31cace7100 0x2006f003c01e0000 0x10037801e00f0000

def z156 : W := mkw 0x0049028400611d54 0x0024814200308eaa 0xdfd90fc000e1fffe 0x6fec87e00070ffff

def z157 : W := mkw 0xc26923bf7a631df4 0x613491dfbd318efa 0xdff90fffffe1ffff 0xeffc87fffff0ffff

def z158 : W := mkw 0x0fbfeffbff064088 0x07dff7fdff832044 0xa2ffffffff1e4199 0xd17fffffff8f20cc

def z159 : W := mkw 0x3196fc41d59ee2aa 0x18cb7e20eacf7155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z160 : W := mkw 0x000003880a001c14 0x000001c405000e0a 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z161 : W := mkw 0x1000100000d98000 0x08000800006cc000 0xe040000000ff8000 0x70200000007fc000

def z162 : W := mkw 0x047f0fbeae611d54 0x023f87df57308eaa 0xdfff0fffffe1ffff 0xefff87fffff0ffff

def z163 : W := mkw 0x0d4b4fdcaf611d54 0x06a5a7ee57b08eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z164 : W := mkw 0xd6ffbd3ffcffe9f8 0xeb7fde9ffe7ff4fc 0xf6ffff3ffcfff9f9 0x7b7fff9ffe7ffcfc

def z165 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x5018073c00e03800 0x280c039e00701c00

def z166 : W := mkw 0x447f7ffffffffffe 0xa23fbfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z167 : W := mkw 0x00000000400200aa 0x0000000020010055 0x07000000000001fe 0x03800000000000ff

def z168 : W := mkw 0x1089900000498000 0x0844c8000024c000 0x0001f00000018000 0x0000f8000000c000

def z169 : W := mkw 0xc274203770b201e0 0x613a101bb85900f0 0xe4fe003ff0fe01e1 0x727f001ff87f00f0

def z170 : W := mkw 0x00493015706b81e0 0x0024980ab835c0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z171 : W := mkw 0x44360c22c4966088 0xa21b0611624b3044 0x20060003c01e0000 0x10030001e00f0000

def z172 : W := mkw 0xd2fdb037f5fb81ea 0x697ed81bfafdc0f5 0xe7fff03fffff81ff 0xf3fff81fffffc0ff

def z173 : W := mkw 0x44367d6fddbeebba 0xa21b3eb7eedf75dd 0xffffffffffffffff 0xffffffffffffffff

def z174 : W := mkw 0x00427845d56fdffe 0x00213c22eab7efff 0xffe7f8c3ffffffff 0xfff3fc61ffffffff

def z175 : W := mkw 0x019fcec000000000 0x00cfe76000000000 0x009fffc000000000 0x004fffe000000000

def z176 : W := mkw 0x0049039c2a610140 0x002481ce153080a0 0xc4f90ffc3fe181e1 0xe27c87fe1ff0c0f0

def z177 : W := mkw 0x0fffefffbf611d54 0x07fff7ffdfb08eaa 0x50bfffffffe03801 0xa85ffffffff01c00

def z178 : W := mkw 0x4fbfefffbfb02910 0xa7dff7ffdfd81488 0x50bfffffffe03801 0xa85ffffffff01c00

def z179 : W := mkw 0x3194840000902000 0x18ca420000481000 0x0000000000000000 0x0000000000000000

def z180 : W := mkw 0xd040100440fb9df4 0x68200802207dcefa 0xff40000000fffffe 0x7fa00000007fffff

def z181 : W := mkw 0x00007041510ec2aa 0x00003820a8876155 0xaf41f0c0331fc7ff 0xd7a0f860198fe3ff

def z182 : W := mkw 0xd2fff877f5fb81e0 0x697ffc3bfafdc0f0 0xe4fff8ffffff81e1 0xf27ffc7fffffc0f0

def z183 : W := mkw 0xd2fd83be2af11d54 0x697ec1df15788eaa 0x5018073c00e03800 0x280c039e00701c00

def z184 : W := mkw 0x0fbfeffbbf411400 0x07dff7fddfa08a00 0xd8ffffffffe1fe01 0xec7ffffffff0ff00

def z185 : W := mkw 0x45bfcfeeccb66998 0xa2dfe7f7665b34cc 0xf2ffffffccfe7998 0x797fffffe67f3ccc

def z186 : W := mkw 0x109d928000d99400 0x084ec940006cca00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z187 : W := mkw 0x0000000000000000 0x0000000000000000 0x88c108c00001c600 0x446084600000e300

def z188 : W := mkw 0x31dfdfdc2afdff54 0x18efefee157effaa 0xf8dffffc00fffe00 0x7c6ffffe007fff00

def z189 : W := mkw 0xdefdb13ffffb81e0 0x6f7ed89ffffdc0f0 0xe4fff03fffff81e1 0xf27ff81fffffc0f0

def z190 : W := mkw 0x0d024fc88f04420a 0x068127e447822105 0x0b000fc00f00461e 0x858007e00780230f

def z191 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xa2e6f803cc1e4198 0x51737c01e60f20cc

def z192 : W := mkw 0xd2fffbffffffdffe 0x697ffdffffffefff 0xffffffffffffffff 0xffffffffffffffff

def z193 : W := mkw 0x4434052e08b02910 0xa21a029704581488 0xd2f80f3c0ce07998 0x697c079e06703ccc

def z194 : W := mkw 0x0040000400611d54 0x0020000200308eaa 0xdfe108c03fe1ffff 0xeff084601ff0ffff

def z195 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xa4e7f003f01f81e1 0x5273f801f80fc0f0

def z196 : W := mkw 0x210b4ec000457600 0x1085a7600022bb00 0xd8d90fc000e1fe00 0x6c6c87e00070ff00

def z197 : W := mkw 0x004b6bddbf611d54 0x0025b5eedfb08eaa 0xdfffffffffe1ffff 0xeffffffffff0ffff

def z198 : W := mkw 0x00020800c4064088 0x0001040062032044 0xa2e60803cc1e4198 0x51730401e60f20cc

def z199 : W := mkw 0xd2fdb2b772fb95e4 0x697ed95bb97dcaf2 0xedfff0fff3ff87e7 0xf6fff87ff9ffc3f3

def z200 : W := mkw 0x4000000440b20180 0x20000002205900c0 0xe040000000fe0180 0x70200000007f00c0

def z201 : W := mkw 0x04366d6b9d000000 0x021b36b5ce800000 0x00bfffffff000001 0x805fffffff800000

def z202 : W := mkw 0x0220203330000000 0x0110101998000000 0x0020003ff0000001 0x0010001ff8000000

def z203 : W := mkw 0xd6ff8d3eecf769d8 0xeb7fc69f767bb4ec 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z204 : W := mkw 0x04360d2acc064088 0x021b069566032044 0xa2fe0f3fcc1e4198 0x517f079fe60f20cc

def z205 : W := mkw 0x0009001020000000 0x0004800810000000 0x00b9003c30000001 0x005c801e18000000

def z206 : W := mkw 0x02bfe873b5000000 0x015ff439da800000 0x00bff8ffff000001 0x805ffc7fff800000

def z207 : W := mkw 0x000001080a000814 0x000000840500040a 0x030000000f00001e 0x818000000780000f

def z208 : W := mkw 0x210042c000001600 0x1080216000000b00 0x080000c000000600 0x0400006000000300

def z209 : W := mkw 0x0ebda13bbf000000 0x075ed09ddf800000 0x00bff03fff000001 0x805ff81fff800000

def z210 : W := mkw 0x02bdb033700a80a0 0x015ed819b8054050 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z211 : W := mkw 0xf3ffffff7afffff4 0x79ffffffbd7ffffa 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0x0049011c28610950 0x0024808e143084a8 0xd6f90f3c3ce1f9f9 0x6b7c879e1e70fcfc

def z213 : W := mkw 0x0fbfeffbbf046818 0x87dff7fddf82340c 0x12bfffffff007819 0x895fffffff803c0c

def z214 : W := mkw 0x0b89e2d133000000 0x05c4f16899800000 0x0001f0c033000001 0x8000f86019800000

def z215 : W := mkw 0x318bfac1d54fd6aa 0x18c5fd60eaa7eb55 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z216 : W := mkw 0xd3fffef770fb81e0 0x69ffff7bb87dc0f0 0xe4fffffff0ff81e1 0x727ffffff87fc0f0

def z217 : W := mkw 0x0040011c2a200954 0x0020008e151004aa 0xd7f80f3c3fe079ff 0xebfc079e1ff03cff

def z218 : W := mkw 0x0fbfcffaaf000000 0x07dfe7fd57800000 0x00180ffc0f000000 0x800c07fe07800000

def z219 : W := mkw 0x0014000000900000 0x000a000000480000 0xe0de000000fe0000 0x706f0000007f0000

def z220 : W := mkw 0x0040001420200140 0x0020000a101000a0 0x0420003c300001e1 0x0210001e180000f0

def z221 : W := mkw 0x04020d0c8c246918 0x820106864612348c 0xd2f80f3c0ce07998 0x697c079e06703ccc

def z222 : W := mkw 0x00025840400ec2aa 0x00012c2020076155 0xafc7f8c0001fc7fe 0x57e3fc60000fe3ff

def z223 : W := mkw 0x42bda03770b20180 0x215ed01bb85900c0 0xe0fff03ff0fe0181 0x707ff81ff87f00c0

def z224 : W := mkw 0xc6762d3ffcb669f8 0xe33b169ffe5b34fc 0xf6fe0f3ffcfe79f9 0x7b7f079ffe7f3cfc

def z225 : W := mkw 0xdffdb7bf7afb81e0 0x6ffedbdfbd7dc0f0 0xe4fff73ff0ff81e1 0x727ffb9ff87fc0f0

def z226 : W := mkw 0x0009028000000000 0x0004814000000000 0x00990fc000000000 0x004c87e000000000

def z227 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0x701e073fc0fe3800 0x380f039fe07f1c00

def z228 : W := mkw 0x019fdec0000cc200 0x00cfef6000066100 0xa8dfffc0001fc600 0x546fffe0000fe300

def z229 : W := mkw 0x31dd879c2af13d54 0x18eec3ce15789eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z230 : W := mkw 0xd2fdb13f78fb89f0 0x697ed89fbc7dc4f8 0xf6ffff3ffcfff9f9 0x7b7fff9ffe7ffcfc

def z231 : W := mkw 0x00020c0000046000 0x0001060000023000 0x10000f0000007800 0x0800078000003c00

def z232 : W := mkw 0x31dd879c2af13d54 0x18eec3ce15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z233 : W := mkw 0x0c0001088f000000 0x0600008447800000 0x000000000f000000 0x8000000007800000

def z234 : W := mkw 0x2fbfeffbbf047600 0x17dff7fddf823b00 0x18bfffffff007e01 0x8c5fffffff803f00

def z235 : W := mkw 0x3189828000411400 0x18c4c14000208a00 0x0000000000000000 0x0000000000000000

def z236 : W := mkw 0x02fda3bf3a611d54 0x017ed1df9d308eaa 0xdfffffffffe1ffff 0xeffffffffff0ffff

def z237 : W := mkw 0xdffffffffffb81e0 0x6ffffffffffdc0f0 0xe4ffffffffff81e1 0xf27fffffffffc0f0

def z238 : W := mkw 0xd2b4802200900000 0x695a401100480000 0x0000000000000000 0x0000000000000000

def z239 : W := mkw 0x44366d6fddb66998 0xa21b36b7eedb34cc 0xf2fffffffffe7999 0xf97fffffffff3ccc

def z240 : W := mkw 0x019fcfd82a000000 0x00cfe7ec15000000 0x00bffffc3f000001 0x805ffffe1f800000

def z241 : W := mkw 0x0000704111088222 0x0000382088844111 0x8fe1f8c03f01c7ff 0xc7f0fc601f80e3ff

def z242 : W := mkw 0x0000000000046818 0x800000000002340c 0x1200000000007818 0x0900000000003c0c

def z243 : W := mkw 0x02bff873f50ec2aa 0x015ffc39fa876155 0xaffff8ffff1fc7ff 0xd7fffc7fff8fe3ff

def z244 : W := mkw 0x0fb6ed7bbf000000 0x07db76bddf800000 0x0026f03fff000001 0x8013781fff800000

def z245 : W := mkw 0x44020d0cccb66998 0xa2010686665b34cc 0xf2400f000cfe7998 0x79200780067f3ccc

def z246 : W := mkw 0x4434052eccb22998 0xa21a0297665914cc 0x5238073fcce03998 0x291c039fe6701ccc

def z247 : W := mkw 0x0000000040020080 0x0000000020010040 0xa0e60003c01e0180 0x50730001e00f00c0

def z248 : W := mkw 0x0002794ddd2ecbba 0x00013ca6ee9765dd 0xffffffffffffffff 0xffffffffffffffff

def z249 : W := mkw 0x0049029422611d54 0x0024814a11308eaa 0xdf4100c033e1ffff 0xefa0806019f0ffff

def z250 : W := mkw 0xf040100440fff7e0 0x78200802207ffbf0 0xfc40000000ffffe0 0x7e200000007ffff0

def z251 : W := mkw 0x0fb4842200000000 0x07da421100000000 0x0000000000000000 0x0000000000000000

def z252 : W := mkw 0xd2b6f863d59ec2aa 0x695b7c31eacf6155 0x2006f003c01e0000 0x10037801e00f0000

def z253 : W := mkw 0x0049001420610140 0x0024800a103080a0 0x4018003c00e00000 0x200c001e00700000

def z254 : W := mkw 0x0fbfeffbbf001c14 0x07dff7fddf800e0a 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z255 : W := mkw 0x3000100000ddf600 0x18000800006efb00 0xf840000000fffe00 0x7c200000007fff00

def z256 : W := mkw 0x05bfcfea8c000000 0x02dfe7f546000000 0x00bfffffcc000000 0x005fffffe6000000

def z257 : W := mkw 0xb3dffed130ddf660 0x59efff68986efb30 0xfcdfffc030fffe61 0x7e6fffe0187fff30

def z258 : W := mkw 0x447f0fbeeef77ddc 0xa23f87df777bbeee 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z259 : W := mkw 0x0b8bead1b7000000 0x05c5f568db800000 0x00a7f8c3ff000001 0x8053fc61ff800000

def z260 : W := mkw 0x0049039c2a200954 0x002481ce151004aa 0x07b90ffc3f0001ff 0x83dc87fe1f8000ff

def z261 : W := mkw 0x0040039c2a201d54 0x002001ce15100eaa 0x1f200ffc3f007fff 0x8f9007fe1f803fff

def z262 : W := mkw 0x4434042200902000 0xa21a021100481000 0x0000000000000000 0x0000000000000000

def z263 : W := mkw 0x0000404001000202 0x0000202000800101 0x090000c003000606 0x8480006001800303

def z264 : W := mkw 0x109f9c0000dde000 0x084fce00006ef000 0xf0dfff0000fff800 0x786fff80007ffc00

def z265 : W := mkw 0x0009039c2a200910 0x000481ce15100488 0xd2f90ffc3fe07999 0xe97c87fe1ff03ccc

def z266 : W := mkw 0xd2fdb03770ffc3ea 0x697ed81bb87fe1f5 0xeffff03ff0ffc7ff 0x77fff81ff87fe3ff

def z267 : W := mkw 0xdffffffffffb9df4 0x6ffffffffffdcefa 0xffffffffffffffff 0xffffffffffffffff

def z268 : W := mkw 0x00003001d50ec2aa 0x00001800ea876155 0xaf600003ff1fc7ff 0xd7b00001ff8fe3ff

def z269 : W := mkw 0x319ffec150dff6a0 0x18cfff60a86ffb50 0xfcffffc3f0ffffe1 0x7e7fffe1f87ffff0

def z270 : W := mkw 0x0000200110000000 0x0000100088000000 0x00a7f003f0000001 0x0053f801f8000000

def z271 : W := mkw 0x00025840c50ec2aa 0x00012c2062876155 0xaf4008c00f1fc7fe 0xd7a00460078fe3ff

def z272 : W := mkw 0x0000704111088222 0x0000382088844111 0x0000f00000000000 0x0000780000000000

def z273 : W := mkw 0x04020d08cc066898 0x820106846603344c 0xb2e60f03cc1e7998 0x59730781e60f3ccc

def z274 : W := mkw 0x75bfdee2c4dff688 0xbadfef71626ffb44 0xf8dfffc3c0fffe00 0x7c6fffe1e07fff00

def z275 : W := mkw 0x4049039c6af77ddc 0xa02481ce357bbeee 0xfff90ffc3fffffff 0xfffc87fe1fffffff

def z276 : W := mkw 0x0040000400610140 0x00200002003080a0 0xc440000000e181e0 0x622000000070c0f0

def z277 : W := mkw 0x0ffd87be2a611d54 0x07fec3df15308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z278 : W := mkw 0xd2fff87770ffc3e0 0x697ffc3bb87fe1f0 0xecfff8fff0ffc7e1 0x767ffc7ff87fe3f0

def z279 : W := mkw 0x0e60213fbf200954 0x0730109fdf9004aa 0x0720003fff0001ff 0x8390001fff8000ff

def z280 : W := mkw 0x1094900000988000 0x084a4800004c4000 0x2006f000001e0000 0x10037800000f0000

def z281 : W := mkw 0x0b8bfad1f70ec2aa 0x05c5fd68fb876155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z282 : W := mkw 0x0b9feed133000000 0x05cff76899800000 0x009fffc033000001 0x804fffe019800000

def z283 : W := mkw 0x3000100040dff6aa 0x18000800206ffb55 0xff40000000fffffe 0x7fa00000007fffff

def z284 : W := mkw 0x0b80e04111000000 0x05c0702088800000 0x0000f00000000000 0x0000780000000000

def z285 : W := mkw 0x02b4a02310000000 0x015a501188000000 0x0006f003c0000000 0x00037801e0000000

def z286 : W := mkw 0xd6ffbc37f4ffe1e8 0xeb7fde1bfa7ff0f4 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z287 : W := mkw 0x75b6dd6eccbeeb98 0xbadb6eb7665f75cc 0xf2feff3fccfe7998 0x797f7f9fe67f3ccc

def z288 : W := mkw 0x407d03be6af31dd4 0x203e81df35798eea 0xffff0fffffffffff 0xffff87ffffffffff

def z289 : W := mkw 0x0009028000411400 0x0004814000208a00 0x5018070000e03800 0x280c038000701c00

def z290 : W := mkw 0x319fcec000d13400 0x18cfe76000689a00 0x509fffc000e03800 0x284fffe000701c00

def z291 : W := mkw 0x4434052e48b22990 0xa21a0297245914c8 0xf0fe073fc0fe3980 0x787f039fe07f1cc0

def z292 : W := mkw 0xd0001000409a80a0 0x68000800204d4050 0x20000000001e0000 0x10000000000f0000

def z293 : W := mkw 0x000b7ac1d54fd6aa 0x0005bd60eaa7eb55 0xffffffc3ffffffff 0xffffffe1ffffffff

def z294 : W := mkw 0x0000028000001400 0x0000014000000a00 0x18000fc000007e00 0x0c0007e000003f00

def z295 : W := mkw 0x004903982a411c54 0x002481cc15208e2a 0x1f010fc03f01fe7f 0x8f8087e01f80ff3f

def z296 : W := mkw 0xf3bffee350dff6a0 0x79dfff71a86ffb50 0xf8dfffc3c0fffe00 0x7c6fffe1e07fff00

def z297 : W := mkw 0x0289a01130000000 0x0144d00898000000 0x0001f00030000001 0x0000f80018000000

def z298 : W := mkw 0x109ff841d5dfc2aa 0x084ffc20eaefe155 0xeffff8c3ffffc7ff 0xf7fffc61ffffe3ff

def z299 : W := mkw 0xd2fd903660fb81e0 0x697ec81b307dc0f0 0xe458003c00ff81e0 0x722c001e007fc0f0

def z300 : W := mkw 0x004b7ad1f74fd6ee 0x0025bd68fba7eb77 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z301 : W := mkw 0xc2602037f52201ea 0x6130101bfa9100f5 0x0720003fff0001ff 0x8390001fff8000ff

def z302 : W := mkw 0x04360d2e8c200910 0x021b069746100488 0xd2fe0f3fcce07998 0x697f079fe6703ccc

def z303 : W := mkw 0x46bfad3ffcb66998 0xa35fd69ffe5b34cc 0xf2ffff3ffcfe7999 0x797fff9ffe7f3ccc

def z304 : W := mkw 0x0000000000000000 0x0000000000000000 0x0b0008c00f00461e 0x858004600780230f

def z305 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0xd8d90ffc00e1fe00 0x6c6c87fe0070ff00

def z306 : W := mkw 0x0000000000000000 0x0000000000000000 0x0d0100c033018667 0x868080601980c333

def z307 : W := mkw 0x109db00150db80a0 0x084ed800a86dc050 0xe4fff003f0ff81e1 0x727ff801f87fc0f0

def z308 : W := mkw 0x319fdec000499600 0x18cfef600024cb00 0x089fffc000018600 0x044fffe00000c300

def z309 : W := mkw 0x319fdec040dff6aa 0x18cfef60206ffb55 0xffdfffc000fffffe 0x7fefffe0007fffff

def z310 : W := mkw 0x4420212fdd2209ba 0xa2101097ee9104dd 0x0720003fff0001ff 0x8390001fff8000ff

def z311 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x2726f003ff1e01ff 0x93937801ff8f00ff

def z312 : W := mkw 0x21164ec000947600 0x108b2760004a3b00 0xf8de0fc000fe7e00 0x7c6f07e0007f3f00

def z313 : W := mkw 0x0009028000411400 0x0004814000208a00 0xdff90fc03fe1ffff 0xeffc87e01ff0ffff

def z314 : W := mkw 0x0009029022000000 0x0004814811000000 0x000100c033000001 0x8000806019800000

def z315 : W := mkw 0x0bc9e2d133411444 0x05e4f16899a08a22 0x0d01f0c033018667 0x8680f8601980c333

def z316 : W := mkw 0x219fcec000047600 0x10cfe76000023b00 0x189fffc000007e00 0x0c4fffe000003f00

def z317 : W := mkw 0x0000010c08200910 0x0000008604100488 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z318 : W := mkw 0x0e2923bbbf000000 0x071491dddf800000 0x00b90fffff000001 0x805c87ffff800000

def z319 : W := mkw 0x109d800000d10000 0x084ec00000688000 0x4018000000e00000 0x200c000000700000

def z320 : W := mkw 0x4034302750ba81a0 0x201a1813a85d40d0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z321 : W := mkw 0x44364d6ecdb66b9a 0xa21b26b766db35cd 0xfbfe0fffcffe7f9e 0xfdff07ffe7ff3fcf

def z322 : W := mkw 0x001f0e8000d57400 0x000f8740006aba00 0xf8df0fc000fffe00 0x7c6f87e0007fff00

def z323 : W := mkw 0x0002080084000000 0x0001040042000000 0x00a60803cc000000 0x00530401e6000000

def z324 : W := mkw 0x0000300110088020 0x0000180088044010 0x0401f00030018061 0x0200f8001800c030

def z325 : W := mkw 0x005f0f9c2af57d54 0x002f87ce157abeaa 0xffff0ffc3fffffff 0xffff87fe1fffffff

def z326 : W := mkw 0x0fbffffbbf0cc200 0x07dffffddf866100 0xa8ffffffff1fc601 0xd47fffffff8fe300

def z327 : W := mkw 0x3189d2c000499600 0x18c4e9600024cb00 0xd8d9ffc000e1fe00 0x6c6cffe00070ff00

def z328 : W := mkw 0xd6b6bd2fdcbee9b8 0xeb5b5e97ee5f74dc 0xf2feff3fccfe7998 0x797f7f9fe67f3ccc

def z329 : W := mkw 0x009d800000000000 0x004ec00000000000 0x009ff00000000000 0x004ff80000000000

def z330 : W := mkw 0x4e20213fff220998 0xa710109fff9104cc 0x0220003fff000199 0x8110001fff8000cc

def z331 : W := mkw 0x10dd939c2af99d54 0x086ec9ce157cceaa 0xfffffffc3fffffff 0xfffffffe1fffffff

def z332 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x5738073c3fe039ff 0xab9c039e1ff01cff

def z333 : W := mkw 0x443f0fbeeeb66998 0xa21f87df775b34cc 0xf2ff0ffffffe7999 0xf97f87ffffff3ccc

def z334 : W := mkw 0x35bfdfea8cddf600 0x1adfeff5466efb00 0xf8ffffffccfffe00 0x7c7fffffe67fff00

def z335 : W := mkw 0x9280b00110088020 0x4940580088044010 0x0000f00000000000 0x0000780000000000

def z336 : W := mkw 0x319fdfd82addf600 0x18cfefec156efb00 0xf8fffffc3ffffe01 0xfc7ffffe1fffff00

def z337 : W := mkw 0x44760d2eccf77ddc 0xa23b0697667bbeee 0xfffe0f3fccfffffe 0x7fff079fe67fffff

def z338 : W := mkw 0x3000100000499600 0x180008000024cb00 0x0800000000018600 0x040000000000c300

def z339 : W := mkw 0x0049239dff631dfe 0x002491ceffb18eff 0xdff90fffffe1ffff 0xeffc87fffff0ffff

def z340 : W := mkw 0x4000100440beebba 0xa0000802205f75dd 0xff40000000fffffe 0x7fa00000007fffff

def z341 : W := mkw 0x319f8e8000d57400 0x18cfc740006aba00 0xf0de0f0000fe7800 0x786f0780007f3c00

def z342 : W := mkw 0xd2fdb2b770fb95e0 0x697ed95bb87dcaf0 0xfcfffffff0ffffe1 0x7e7ffffff87ffff0

def z343 : W := mkw 0x019fcec000411400 0x00cfe76000208a00 0xd8dfffc000e1fe00 0x6c6fffe00070ff00

def z344 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0x601ef03fc0fe0000 0x300f781fe07f0000

def z345 : W := mkw 0xd2fd903620f98140 0x697ec81b107cc0a0 0xe0dff03c00ff8000 0x706ff81e007fc000

def z346 : W := mkw 0x0fbffffbff0a80a0 0x07dffffdff854050 0xa4ffffffff1f81e1 0xd27fffffff8fc0f0

def z347 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xffff0fffffffffff 0xffff87ffffffffff

def z348 : W := mkw 0x0040000400611d54 0x0020000200308eaa 0x5000000000e03800 0x2800000000701c00

def z349 : W := mkw 0x319fdec0c4dff688 0x18cfef60626ffb44 0xfaffffc3ccffff98 0x7d7fffe1e67fffcc

def z350 : W := mkw 0x319fdc4000dde200 0x18cfee20006ef100 0xe0dff00000ff8000 0x706ff800007fc000

def z351 : W := mkw 0x40027845d5beebba 0xa0013c22eadf75dd 0xffe7f8c3ffffffff 0xfff3fc61ffffffff

def z352 : W := mkw 0x0040038c0a611d54 0x002001c605308eaa 0xdf400fc00fe1fffe 0xefa007e007f0ffff

def z353 : W := mkw 0x000903982a001c14 0x000481cc15000e0a 0x1bb90ffc3f007e1f 0x8ddc87fe1f803f0f

def z354 : W := mkw 0x0fa9e3fbbf000000 0x07d4f1fddf800000 0x0021f0ffff000001 0x8010f87fff800000

def z355 : W := mkw 0x0040211dff2209fe 0x0020108eff9104ff 0x0720003fff0001ff 0x8390001fff8000ff

def z356 : W := mkw 0x44367d6fddbeebba 0xa21b3eb7eedf75dd 0xf2feff3fccfe7998 0x797f7f9fe67f3ccc

def z357 : W := mkw 0x04020c0084046008 0x8201060042023004 0x0000000000000000 0x0000000000000000

def z358 : W := mkw 0x00024840c506428a 0x0001242062832145 0xabe608c3cf1e479e 0xd5f30461e78f23cf

def z359 : W := mkw 0xd2fdb3bf7afb81e0 0x697ed9dfbd7dc0f0 0xe4ffffffffff81e1 0xf27fffffffffc0f0

def z360 : W := mkw 0xd2b4b02750ba81a0 0x695a5813a85d40d0 0xe0fef03fc0fe0180 0x707f781fe07f00c0

def z361 : W := mkw 0x4420012ecc220998 0xa2100097661104cc 0xd2f80f3fcce07998 0x697c079fe6703ccc

def z362 : W := mkw 0xd040100440ffe9f8 0xe8200802207ff4fc 0xf640000000fff9f8 0x7b200000007ffcfc

def z363 : W := mkw 0xc660213ffc2209f8 0xe330109ffe1104fc 0x0620003ffc0001f9 0x0310001ffe0000fc

def z364 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x001ef73fc0000000 0x000f7b9fe0000000

def z365 : W := mkw 0xfffffffffffff7e0 0x7ffffffffffffbf0 0xfcffffffffffffe1 0xfe7ffffffffffff0

def z366 : W := mkw 0x75b6dc62c49ee288 0xbadb6e31624f7144 0x2006f003c01e0000 0x10037801e00f0000

def z367 : W := mkw 0x3196fc41d59ee2aa 0x18cb7e20eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z368 : W := mkw 0x31dfded420fdf740 0x18efef6a107efba0 0xfcfffffc30ffffe1 0x7e7ffffe187ffff0

def z369 : W := mkw 0x0fb6ed6b9d000000 0x07db76b5ce800000 0x00beff3fcc000000 0x005f7f9fe6000000

def z370 : W := mkw 0x0000100000088000 0x0000080000044000 0xa0c7f000001f8000 0x5063f800000fc000

def z371 : W := mkw 0x3fffffffbffdff54 0x1fffffffdffeffaa 0xffffffffffffffff 0xffffffffffffffff

def z372 : W := mkw 0x0fbde7fb3b000000 0x07def3fd9d800000 0x0019f7fc33000001 0x800cfbfe19800000

def z373 : W := mkw 0xd2c9b01570fb81e0 0x6964d80ab87dc0f0 0xe441f00030ff81e1 0x7220f800187fc0f0

def z374 : W := mkw 0xf3ffdef620fdf740 0x79ffef7b107efba0 0xf8dffffc00fffe00 0x7c6ffffe007fff00

def z375 : W := mkw 0x319d968000ddf600 0x18cecb40006efb00 0xf858070000fffe00 0x7c2c0380007fff00

def z376 : W := mkw 0x0fbffffbbf088222 0x07dffffddf844111 0x0dbfffffff018667 0x86dfffffff80c333

def z377 : W := mkw 0xd2fd803660f301c0 0x697ec01b307980e0 0xe0fe003fc0fe0180 0x707f001fe07f00c0

def z378 : W := mkw 0x3b89f2d133499600 0x1dc4f96899a4cb00 0x0801f0c033018601 0x8400f8601980c300

def z379 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xaf46f003c01fc7fe 0x57a37801e00fe3ff

def z380 : W := mkw 0xd2fdb03370db80e0 0x697ed819b86dc070 0x2407f003f01f8061 0x1203f801f80fc030

def z381 : W := mkw 0x01dfcfdc2a611d54 0x00efe7ee15308eaa 0xdffffffc3fe1ffff 0xeffffffe1ff0ffff

def z382 : W := mkw 0x31c9d3dc2a699f54 0x18e4e9ee1534cfaa 0xdff9fffc3fe1ffff 0xeffcfffe1ff0ffff

def z383 : W := mkw 0x0fbfeffbff0200aa 0x07dff7fdff810055 0x07bfffffff0001ff 0x83dfffffff8000ff

def z384 : W := mkw 0x0fffeffbbf411444 0x07fff7fddfa08a22 0x0dbfffffff018667 0x86dfffffff80c333

def z385 : W := mkw 0x3040100400fdff54 0x18200802007effaa 0xff40000000fffffe 0x7fa00000007fffff

def z386 : W := mkw 0x44367c63d59ee2aa 0xa21b3e31eacf7155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z387 : W := mkw 0x3fbffffbbf499600 0x1fdffffddfa4cb00 0x08bfffffff018601 0x845fffffff80c300

def z388 : W := mkw 0x06bfad3bbc000000 0x035fd69dde000000 0x00bfff3ffc000001 0x005fff9ffe000000

def z389 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0x701ef70000fe3800 0x380f7b80007f1c00

def z390 : W := mkw 0xd2b6f863d59ec2aa 0x695b7c31eacf6155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z391 : W := mkw 0x019fcec000946000 0x00cfe760004a3000 0xf0dfffc000fe7800 0x786fffe0007f3c00

def z392 : W := mkw 0x4034002640b66998 0xa01a0013205b34cc 0xf2fe003fc0fe7998 0x797f001fe07f3ccc

def z393 : W := mkw 0x0fb6fc63d50ec2aa 0x07db7e31ea876155 0x2006f003c01e0000 0x10037801e00f0000

def z394 : W := mkw 0x00007041d50a82aa 0x00003820ea854155 0x0f21f0c3ff0187ff 0x8790f861ff80c3ff

def z395 : W := mkw 0xd2b4b023509a80a0 0x695a5811a84d4050 0xa4e7f003f01f81e1 0x5273f801f80fc0f0

def z396 : W := mkw 0x3fbfdffa2addf600 0x1fdfeffd156efb00 0xf8dffffc00fffe00 0x7c6ffffe007fff00

def z397 : W := mkw 0x0e22697bbf000000 0x071134bddf800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z398 : W := mkw 0x0040000400200954 0x00200002001004aa 0x07000000000001fe 0x03800000000000ff

def z399 : W := mkw 0x004b7855f56fc3ea 0x0025bc2afab7e1f5 0xeffff8ffffffc7ff 0xf7fffc7fffffe3ff

def z400 : W := mkw 0x33bffef330ddf600 0x19dfff79986efb00 0xf8fffffff0fffe01 0x7c7ffffff87fff00

def z401 : W := mkw 0x40020804c4b66998 0xa0010402625b34cc 0xf2e60803ccfe7998 0x79730401e67f3ccc

def z402 : W := mkw 0x04024d488d046a1a 0x820126a44682350d 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z403 : W := mkw 0x4fffeffffff77ddc 0xa7fff7fffffbbeee 0xffffffffffffffff 0xffffffffffffffff

def z404 : W := mkw 0x12bdb03330d98000 0x095ed819986cc000 0xe0fff03ff0ff8001 0x707ff81ff87fc000

def z405 : W := mkw 0x00003001500ec2aa 0x00001800a8076155 0xafe7f003f01fc7ff 0x57f3f801f80fe3ff

def z406 : W := mkw 0x0b89829022000000 0x05c4c14811000000 0x0000000000000000 0x0000000000000000

def z407 : W := mkw 0x3189f2c111499622 0x18c4f96088a4cb11 0x0d01f0c033018667 0x8680f8601980c333

def z408 : W := mkw 0x00020800c4064088 0x0001040062032044 0xafe708c3ff1fc7ff 0xd7f38461ff8fe3ff

def z409 : W := mkw 0x92ddb01130d98060 0x496ed808986cc030 0xe4dff00030ff8061 0x726ff800187fc030

def z410 : W := mkw 0x44360d2e8cb02910 0xa21b069746581488 0x50be0f3fcce03800 0x285f079fe6701c00

def z411 : W := mkw 0x0a00201133000000 0x0500100899800000 0x0000000033000001 0x8000000019800000

def z412 : W := mkw 0xf3b6fc63509ee2a0 0x79db7e31a84f7150 0x2006f003c01e0000 0x10037801e00f0000

def z413 : W := mkw 0x0002484000000000 0x0001242000000000 0x0087f8c000000000 0x0043fc6000000000

def z414 : W := mkw 0x0034002200000000 0x001a001100000000 0x00be003fc0000000 0x005f001fe0000000

def z415 : W := mkw 0x00165c40009ce200 0x000b2e20004e7100 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z416 : W := mkw 0x0049029422611544 0x0024814a11308aa2 0xcdf900fc33e187e7 0xe6fc807e19f0c3f3

def z417 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xeffff8ffffffc7ff 0xf7fffc7fffffe3ff

def z418 : W := mkw 0x000000008500000a 0x0000000042800005 0x030000000f00001e 0x818000000780000f

def z419 : W := mkw 0xc2202023500200a0 0x61101011a8010050 0x00000003c0000000 0x00000001e0000000

def z420 : W := mkw 0x0fbfec73b5000000 0x07dff639da800000 0x00bff03ff0000001 0x005ff81ff8000000

def z421 : W := mkw 0x00023801d40ec0a8 0x00011c00ea076054 0xa6e7f803fc1fc1f9 0x5373fc01fe0fe0fc

def z422 : W := mkw 0x0fbfcffa2a000000 0x07dfe7fd15000000 0x009ffffc00000000 0x004ffffe00000000

def z423 : W := mkw 0x0e22797bff0ec2aa 0x07113cbdff876155 0xafe7f8ffff1fc7ff 0xd7f3fc7fff8fe3ff

def z424 : W := mkw 0x92c9f05131498262 0x4964f82898a4c131 0x0d01f0c033018667 0x8680f8601980c333

def z425 : W := mkw 0x0000000000000000 0x0000000000000000 0x82e008000c004198 0x41700400060020cc

def z426 : W := mkw 0x00001000000cc200 0x0000080000066100 0xa8400000001fc600 0x54200000000fe300

def z427 : W := mkw 0x92fdb03330498060 0x497ed8199824c030 0x04bff03ff0018061 0x025ff81ff800c030

def z428 : W := mkw 0x0009038c08611d10 0x000481c604308e88 0xdaf90ffc0ce1ff98 0x6d7c87fe0670ffcc

def z429 : W := mkw 0x0000000000000000 0x0000000000000000 0x84e10000300181e1 0x427080001800c0f0

def z430 : W := mkw 0x0000000000001c14 0x0000000000000e0a 0x1b00000000007e1e 0x0d80000000003f0f

def z431 : W := mkw 0x04020d088c000000 0x0201068446000000 0x00000f000c000000 0x0000078006000000

def z432 : W := mkw 0x31025ec000ddf600 0x18812f60006efb00 0xf8400fc000fffe00 0x7c2007e0007fff00

def z433 : W := mkw 0x4fbd87be2ab02910 0xa7dec3df15581488 0x5018073c00e03800 0x280c039e00701c00

def z434 : W := mkw 0x00027841950cc22a 0x00013c20ca866115 0x0f01f8c03f01c67f 0x8780fc601f80e33f

def z435 : W := mkw 0x00020800c4064088 0x0001040062032044 0x20060003c01e0000 0x10030001e00f0000

def z436 : W := mkw 0x019feec195000000 0x00cff760ca800000 0x00bfffc3ff000001 0x805fffe1ff800000

def z437 : W := mkw 0xd2fdf07771fb83e2 0x697ef83bb8fdc1f1 0xedfff0fff3ff87e7 0xf6fff87ff9ffc3f3

def z438 : W := mkw 0x04360c2284000000 0x021b061142000000 0x00060003c0000000 0x00030001e0000000

def z439 : W := mkw 0x0d024c4085000000 0x0681262042800000 0x0000000000000000 0x0000000000000000

def z440 : W := mkw 0x0049001020410040 0x0024800810208020 0x0401000030018061 0x020080001800c030

def z441 : W := mkw 0x319fdec0009ce200 0x18cfef60004e7100 0x209fffc0001e0000 0x104fffe0000f0000

def z442 : W := mkw 0x3fbd87ba2ad13400 0x1fdec3dd15689a00 0x5018073c00e03800 0x280c039e00701c00

def z443 : W := mkw 0x30161c0000ddf600 0x180b0e00006efb00 0xf8de0f0000fffe00 0x7c6f0780007fff00

def z444 : W := mkw 0x0040001022000044 0x0020000811000022 0x0500000033000067 0x8280000019800033

def z445 : W := mkw 0x319ffec195ddf600 0x18cfff60caeefb00 0xf8ffffc3fffffe01 0xfc7fffe1ffffff00

def z446 : W := mkw 0x319fdec085ddf60a 0x18cfef6042eefb05 0xfbdfffc00ffffe1e 0xfdefffe007ffff0f

def z447 : W := mkw 0xc260213f7a2209f4 0x6130109fbd1104fa 0x0720003fff0001ff 0x8390001fff8000ff

def z448 : W := mkw 0x3d9fdfc88fddf600 0x1ecfefe447eefb00 0xf8dfffc00ffffe00 0xfc6fffe007ffff00

def z449 : W := mkw 0x00001000400a80a0 0x0000080020054050 0xa4400000001f81e0 0x52200000000fc0f0

def z450 : W := mkw 0x00022801d50640aa 0x00011400ea832055 0xa7e60803ff1e41ff 0xd3f30401ff8f20ff

def z451 : W := mkw 0x31c9d2d022499644 0x18e4e9681124cb22 0x0d01f0c033018667 0x8680f8601980c333

def z452 : W := mkw 0x00003001500a80a0 0x00001800a8054050 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z453 : W := mkw 0x0049001420611d54 0x0024800a10308eaa 0xdff9003c30e1ffff 0x6ffc801e1870ffff

def z454 : W := mkw 0x359fdfc88cddfe18 0x9acfefe4466eff0c 0xfadfffc00cfffe18 0x7d6fffe0067fff0c

def z455 : W := mkw 0x319d868000d13400 0x18cec34000689a00 0xd8d90fc000e1fe00 0x6c6c87e00070ff00

def z456 : W := mkw 0x0000200195000000 0x00001000ca800000 0x00200003ff000001 0x80100001ff800000

def z457 : W := mkw 0x74361d2eccffff98 0xba1b0e97667fffcc 0xfafe0f3fccffff98 0x7d7f079fe67fffcc

def z458 : W := mkw 0x00026841d5064088 0x00013420ea832044 0xa2e7f8c3ff1e4199 0xd173fc61ff8f20cc

def z459 : W := mkw 0x019ffec1d50ec2aa 0x00cfff60ea876155 0xafffffc3ff1fc7ff 0xd7ffffe1ff8fe3ff

def z460 : W := mkw 0x0e6923bfbf611d54 0x073491dfdfb08eaa 0xdff90fffffe1ffff 0xeffc87fffff0ffff

def z461 : W := mkw 0x3196dc4000ddf600 0x18cb6e20006efb00 0xf846f00000fffe00 0x7c237800007fff00

def z462 : W := mkw 0x0000000400200100 0x0000000200100080 0xc0f8003c00e00180 0x607c001e007000c0

def z463 : W := mkw 0x004b5bdc2a6ddf54 0x0025adee1536efaa 0xfffffffc3fffffff 0xfffffffe1fffffff

def z464 : W := mkw 0x0fbda7bbbf000000 0x07ded3dddf800000 0x0038073fff000001 0x801c039fff800000

def z465 : W := mkw 0x30001000009ce200 0x18000800004e7100 0x20000000001e0000 0x10000000000f0000

def z466 : W := mkw 0x0000000000411400 0x0000000000208a00 0xd840000000e1fe00 0x6c2000000070ff00

def z467 : W := mkw 0x004903982a411444 0x002481cc15208a22 0x0db90ffc3f018667 0x86dc87fe1f80c333

def z468 : W := mkw 0xdfb6fc63d59a80a0 0x6fdb7e31eacd4050 0x2006f003c01e0000 0x10037801e00f0000

def z469 : W := mkw 0x0002484000044200 0x0001242000022100 0x080008c000004600 0x0400046000002300

def z470 : W := mkw 0x0189c2c000000000 0x00c4e16000000000 0x0001f0c000000000 0x0000f86000000000

def z471 : W := mkw 0x4434012eccb20998 0xa21a0097665904cc 0xe2fe003fccfe0198 0x717f001fe67f00cc

def z472 : W := mkw 0x319dd2c000d99600 0x18cee960006ccb00 0xe8dff0c000ff8600 0x746ff860007fc300

def z473 : W := mkw 0xdfffefffbff10140 0x6ffff7ffdff880a0 0x40bfffffffe00001 0xa05ffffffff00000

def z474 : W := mkw 0xd2fdb03730f98160 0x697ed81b987cc0b0 0x4419f03c30e18061 0x220cf81e1870c030

def z475 : W := mkw 0x000903982a411400 0x000481cc15208a00 0xd8f90ffc3fe1fe01 0xec7c87fe1ff0ff00

def z476 : W := mkw 0xdffd87be2af10140 0x6ffec3df157880a0 0x4018073c00e00000 0x200c039e00700000

def z477 : W := mkw 0x21027ec1d50ef6aa 0x10813f60ea877b55 0xbfe7ffc3ff1fffff 0xdff3ffe1ff8fffff

def z478 : W := mkw 0x30027841d5dff6aa 0x18013c20eaeffb55 0xffe7f8c3ffffffff 0xfff3fc61ffffffff

def z479 : W := mkw 0xf3fd86b620f13540 0x79fec35b10789aa0 0x5018073c00e03800 0x280c039e00701c00

def z480 : W := mkw 0x0049029420611540 0x0024814a10308aa0 0xdcf90ffc30e1ffe1 0x6e7c87fe1870fff0

def z481 : W := mkw 0x00025840850cc20a 0x00012c2042866105 0xabc7f8c00f1fc61e 0xd5e3fc60078fe30f

def z482 : W := mkw 0x0fffefffbf200954 0x07fff7ffdf9004aa 0x07bfffffff0001ff 0x83dfffffff8000ff

def z483 : W := mkw 0x0000010808000810 0x0000008404000408 0x12000f000c007818 0x0900078006003c0c

def z484 : W := mkw 0x21024ec08504760a 0x1081276042823b05 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z485 : W := mkw 0x75bfdfee08fdff10 0xbadfeff7047eff88 0xf8dffffc00fffe00 0x7c6ffffe007fff00

def z486 : W := mkw 0x0000000400200910 0x0000000200100488 0xd240000000e07998 0x6920000000703ccc

def z487 : W := mkw 0x0ffd87be2a611d54 0x07fec3df15308eaa 0x5018073c00e03800 0x280c039e00701c00

def z488 : W := mkw 0x02fda03730610140 0x017ed01b983080a0 0xc4fff03ff0e181e1 0x627ff81ff870c0f0

def z489 : W := mkw 0x4422796fdd2ecbba 0xa2113cb7ee9765dd 0xafe7f8ffff1fc7ff 0xd7f3fc7fff8fe3ff

def z490 : W := mkw 0x2100068000003400 0x1080034000001a00 0x1000070000003800 0x0800038000001c00

def z491 : W := mkw 0x3000000000d13400 0x1800000000689a00 0x5000000000e03800 0x2800000000701c00

def z492 : W := mkw 0x9ffffffbbf498060 0x4ffffffddfa4c030 0x04bfffffff018061 0x825fffffff80c030

def z493 : W := mkw 0x44360c22c4966088 0xa21b0611624b3044 0xf0de0f03c0fe7800 0x786f0781e07f3c00

def z494 : W := mkw 0xdbfdf2f773fb81e0 0x6dfef97bb9fdc0f0 0xe4fff0fff3ff81e1 0xf27ff87ff9ffc0f0

def z495 : W := mkw 0x44220d2ecc266998 0xa2110697661334cc 0x12200f3fcc007998 0x0910079fe6003ccc

def z496 : W := mkw 0x92cbf851f54fc2ea 0x4965fc28faa7e175 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z497 : W := mkw 0x319fdfc80addfe14 0x18cfefe4056eff0a 0xfbdfffc00ffffe1e 0xfdefffe007ffff0f

def z498 : W := mkw 0x0fbd87ba2a000000 0x07dec3dd15000000 0x00b90ffc3f000001 0x805c87fe1f800000

def z499 : W := mkw 0xd2fd803620f10140 0x697ec01b107880a0 0xc4f9003c30e181e1 0x627c801e1870c0f0

def z500 : W := mkw 0xd2fda03770f301e0 0x697ed01bb87980f0 0x4438003ff0e001e1 0x221c001ff87000f0

def z501 : W := mkw 0x92c9b011704b80e0 0x4964d808b825c070 0xa4e7f003f01f81e1 0x5273f801f80fc0f0

def z502 : W := mkw 0xd6fdb53f78fba9f0 0xeb7eda9fbc7dd4f8 0xf4fff73ff0ffb9e1 0x7a7ffb9ff87fdcf0

def z503 : W := mkw 0x44360d2acc966088 0xa21b0695664b3044 0x20be0f3fcc1e0000 0x105f079fe60f0000

def z504 : W := mkw 0x3196dc40009ce200 0x18cb6e20004e7100 0xa8c7f8c0001fc600 0x5463fc60000fe300

def z505 : W := mkw 0x319dd6c000d9b600 0x18ceeb60006cdb00 0x5819f7c000e1be00 0x2c0cfbe00070df00

def z506 : W := mkw 0x0014040000902000 0x000a020000481000 0x5018070000e03800 0x280c038000701c00

def z507 : W := mkw 0x0fbf8fbaae000000 0x07dfc7dd57000000 0x00be0f3fcc000000 0x005f079fe6000000

def z508 : W := mkw 0xd6ffbfbffefffdfc 0xeb7fdfdfff7ffefe 0xffffffffffffffff 0xffffffffffffffff

def z509 : W := mkw 0x00167c41d59ee2aa 0x000b3e20eacf7155 0xffffffc3ffffffff 0xffffffe1ffffffff

def z510 : W := mkw 0x40367867d5bec3aa 0x201b3c33eadf61d5 0xeffff8ffffffc7ff 0xf7fffc7fffffe3ff

def z511 : W := mkw 0x0000010c08200910 0x0000008604100488 0x5018073c00e03800 0x280c039e00701c00

def z512 : W := mkw 0x40160c0440b66998 0xa00b0602205b34cc 0xf2de0f0000fe7998 0x796f0780007f3ccc

def z513 : W := mkw 0x3b9ffed133ddf600 0x1dcfff6899eefb00 0xf8dfffc033fffe01 0xfc6fffe019ffff00

def z514 : W := mkw 0x0e362d3bbf000000 0x071b169ddf800000 0x00be0f3fff000001 0x805f079fff800000

def z515 : W := mkw 0xdfffffffffffc3ea 0x6fffffffffffe1f5 0xefffffffffffc7ff 0xf7ffffffffffe3ff

def z516 : W := mkw 0x00160d0c08b46910 0x000b0686045a3488 0xf2fe0f3c0cfe7998 0x797f079e067f3ccc

def z517 : W := mkw 0x2000000000047600 0x1000000000023b00 0x1800000000007e00 0x0c00000000003f00

def z518 : W := mkw 0x44361d2eccbeebba 0xa21b0e97665f75dd 0xfffe0f3fccfffffe 0x7fff079fe67fffff

def z519 : W := mkw 0xf3fffef7f5fff7ea 0x79ffff7bfafffbf5 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x00027841950cc200 0x00013c20ca866100 0xa8e7f8c3ff1fc601 0xd473fc61ff8fe300

def z521 : W := mkw 0x000903982a000000 0x000481cc15000000 0x8ff90ffc3f01c7ff 0xc7fc87fe1f80e3ff

def z522 : W := mkw 0x92c9801020410040 0x4964c00810208020 0x0000000000000000 0x0000000000000000

def z523 : W := mkw 0x443f0faeccf77d98 0xa21f87d7667bbecc 0xfaff0fffccffff98 0x7d7f87ffe67fffcc

def z524 : W := mkw 0x319fdfcc08fdff10 0x18cfefe6047eff88 0xfafffffc0cffff98 0x7d7ffffe067fffcc

def z525 : W := mkw 0x0000028002001404 0x0000014001000a02 0x090000c003000606 0x8480006001800303

def z526 : W := mkw 0x7fbfffffffffff98 0xbfdfffffffffffcc 0xfaffffffffffff99 0xfd7fffffffffffcc

def z527 : W := mkw 0xf1dfdec440fff7e0 0x78efef62207ffbf0 0xfcdfffc000ffffe0 0x7e6fffe0007ffff0

def z528 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0xd4f9073c30e1b9e1 0x6a7c839e1870dcf0

def z529 : W := mkw 0x21024fc80a047e14 0x108127e405023f0a 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z530 : W := mkw 0xd4761d2eccffe9f8 0xea3b0e97667ff4fc 0xf6fe0f3fccfff9f8 0x7b7f079fe67ffcfc

def z531 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xffffffc03fffffff 0xffffffe01fffffff

def z532 : W := mkw 0x004b4bdcaf655f5e 0x0025a5ee57b2afaf 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z533 : W := mkw 0x0000000000000000 0x0000000000000000 0xd0d80f0000e07800 0x686c078000703c00

def z534 : W := mkw 0x00002001d50200aa 0x00001000ea810055 0x8fe108c3ff01c7ff 0xc7f08461ff80e3ff

def z535 : W := mkw 0x0000200111000022 0x0000100088800011 0x0500000033000067 0x8280000019800033

def z536 : W := mkw 0x31dfdec400fdff54 0x18efef62007effaa 0xffdfffc000fffffe 0x7fefffe0007fffff

def z537 : W := mkw 0x44360c26c4b66188 0xa21b0613625b30c4 0xe0fe003fc0fe0180 0x707f001fe07f00c0

def z538 : W := mkw 0xd049139c6afb9df4 0x682489ce357dcefa 0xfff90ffc3fffffff 0xfffc87fe1fffffff

def z539 : W := mkw 0xb3c9f2d130499660 0x59e4f9689824cb30 0x0c01f0c030018661 0x0600f8601800c330

def z540 : W := mkw 0x0002684195000000 0x00013420ca800000 0x8fe7f8c3ff01c7ff 0xc7f3fc61ff80e3ff

def z541 : W := mkw 0xd0dd900440fb81e0 0x686ec802207dc0f0 0xe4dff00000ff81e0 0x726ff800007fc0f0

def z542 : W := mkw 0x000001182a000000 0x0000008c15000000 0x0020003c3f000001 0x8010001e1f800000

def z543 : W := mkw 0x407d003660f301c0 0x203e801b307980e0 0xe4ff003ff0ff81e1 0x727f801ff87fc0f0

def z544 : W := mkw 0x000248408504420a 0x0001242042822105 0x8fe108c03f01c7ff 0xc7f084601f80e3ff

def z545 : W := mkw 0x65364feeccb67f98 0xb29b27f7665b3fcc 0xfafe0fffccfe7f98 0x7d7f07ffe67f3fcc

def z546 : W := mkw 0x0000604111000000 0x0000302088800000 0x0001f0c033000001 0x8000f86019800000

def z547 : W := mkw 0x0000000040064088 0x0000000020032044 0xa2400000001e4198 0x51200000000f20cc

def z548 : W := mkw 0x0d026fc99f000000 0x068137e4cf800000 0x00a7ffc3ff000001 0x8053ffe1ff800000

def z549 : W := mkw 0x0e20013a2a000000 0x0710009d15000000 0x0000003c00000000 0x0000001e00000000

def z550 : W := mkw 0x3fbffffbbf9ce200 0x1fdffffddfce7100 0x20bfffffff1e0001 0x905fffffff8f0000

def z551 : W := mkw 0x0b89e3d93b000000 0x05c4f1ec9d800000 0x00b9fffc3f000001 0x805cfffe1f800000

def z552 : W := mkw 0x02bda3bb3a000000 0x015ed1dd9d000000 0x00bfffffff000001 0x805fffffff800000

def z553 : W := mkw 0xd2fda03730f10140 0x697ed01b987880a0 0x40bff03ff0e00001 0x205ff81ff8700000

def z554 : W := mkw 0x0000000000000000 0x0000000000000000 0x072000003f0001ff 0x839000001f8000ff

def z555 : W := mkw 0x00160c0000000000 0x000b060000000000 0x009e0f0000000000 0x004f078000000000

def z556 : W := mkw 0x0bbde2f333000000 0x05def17999800000 0x00bff0fff3000001 0x805ff87ff9800000

def z557 : W := mkw 0x0040011c2a200954 0x0020008e151004aa 0x0000003c00000000 0x0000001e00000000

def z558 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0xd2f80f3c0ce07998 0x697c079e06703ccc

def z559 : W := mkw 0x0042795dff2ecbfe 0x00213caeff9765ff 0xafe7f8ffff1fc7ff 0xd7f3fc7fff8fe3ff

def z560 : W := mkw 0x3196dec0009cf600 0x18cb6f60004e7b00 0x3806ffc0001e7e00 0x1c037fe0000f3f00

def z561 : W := mkw 0x0040010c08611d54 0x0020008604308eaa 0xdff80f3c0ce1fffe 0x6ffc079e0670ffff

def z562 : W := mkw 0x44363d2fdcbee9b8 0xa21b1e97ee5f74dc 0xf6ffff3ffcfff9f9 0x7b7fff9ffe7ffcfc

def z563 : W := mkw 0x00007041510a82a2 0x00003820a8854151 0xade7f0c3f31f87e7 0xd6f3f861f98fc3f3

def z564 : W := mkw 0xd049101460fb81e0 0x6824880a307dc0f0 0xe4f9003c30ff81e1 0x727c801e187fc0f0

def z565 : W := mkw 0x00002001d50200aa 0x00001000ea810055 0x00000003c0000000 0x00000001e0000000

def z566 : W := mkw 0x4040000440f77ddc 0xa0200002207bbeee 0xff40000000fffffe 0x7fa00000007fffff

def z567 : W := mkw 0xdfbffffbff9a80a0 0x6fdffffdffcd4050 0x20bfffffff1e0001 0x905fffffff8f0000

def z568 : W := mkw 0x0d027fc9df0ec2aa 0x06813fe4ef876155 0xafe7ffc3ff1fc7ff 0xd7f3ffe1ff8fe3ff

def z569 : W := mkw 0x446903beee631ddc 0xa23481df77318eee 0xdff90fffffe1ffff 0xeffc87fffff0ffff

def z570 : W := mkw 0x71bfdee640fff780 0x38dfef73207ffbc0 0xf8ffffffc0ffff80 0x7c7fffffe07fffc0

def z571 : W := mkw 0xd2ffbc3770ffe1e0 0x697fde1bb87ff0f0 0xf4ffff3ff0fff9e1 0x7a7fff9ff87ffcf0

def z572 : W := mkw 0x0002684195000000 0x00013420ca800000 0x0006f003c0000000 0x00037801e0000000

def z573 : W := mkw 0x318bdac0004dd600 0x18c5ed600026eb00 0xa8c7f8c0001fc600 0x5463fc60000fe300

def z574 : W := mkw 0x10dd901420f98140 0x086ec80a107cc0a0 0xe4fff03c30ff81e1 0x727ff81e187fc0f0

def z575 : W := mkw 0x00160c0000946000 0x000b0600004a3000 0x20060000001e0000 0x10030000000f0000

def z576 : W := mkw 0x44360d2ecc220998 0xa21b0697661104cc 0x02be0f3fcc000198 0x015f079fe60000cc

def z577 : W := mkw 0x75bd87ae08f13d10 0xbadec3d704789e88 0x5018073c00e03800 0x280c039e00701c00

def z578 : W := mkw 0x447f0d3eecf769d8 0xa23f869f767bb4ec 0xf6ff0f3ffcfff9f9 0x7b7f879ffe7ffcfc

def z579 : W := mkw 0x4fbfefffff220998 0xa7dff7ffff9104cc 0x02bfffffff000199 0x815fffffff8000cc

def z580 : W := mkw 0x000248408504420a 0x0001242042822105 0x0000000000000000 0x0000000000000000

def z581 : W := mkw 0x000003880a000000 0x000001c405000000 0x00000fc00f000000 0x800007e007800000

def z582 : W := mkw 0x0fffefffbf610140 0x07fff7ffdfb080a0 0xc4ffffffffe181e1 0xe27ffffffff0c0f0

def z583 : W := mkw 0x090042c003000000 0x0480216001800000 0x000000c003000000 0x8000006001800000

def z584 : W := mkw 0x00027841d50a80a0 0x00013c20ea854050 0xa4e7f8c3ff1f81e1 0xd273fc61ff8fc0f0

def z585 : W := mkw 0xd2e9b037706b81e0 0x6974d81bb835c0f0 0x0421f03ff00181e1 0x0210f81ff800c0f0

def z586 : W := mkw 0xd2fdb3bf7afb9df4 0x697ed9dfbd7dcefa 0xf4fff73ff0ffb9e1 0x7a7ffb9ff87fdcf0

def z587 : W := mkw 0x0040011c2a200954 0x0020008e151004aa 0x8fe108fc3f01c7ff 0xc7f0847e1f80e3ff

def z588 : W := mkw 0x4034002240920080 0x201a001120490040 0x20060003c01e0000 0x10030001e00f0000

def z589 : W := mkw 0x44360d2acc966898 0xa21b0695664b344c 0x32060f03cc1e7818 0x19030781e60f3c0c

def z590 : W := mkw 0x4420012eccb66998 0xa2100097665b34cc 0xf260003fccfe7998 0x7930001fe67f3ccc

def z591 : W := mkw 0xd6fd853e28f12950 0xeb7ec29f147894a8 0x5018073c00e03800 0x280c039e00701c00

def z592 : W := mkw 0xd6ffbd3ffcfb81e0 0x6b7fde9ffe7dc0f0 0xe4ffff3ffcff81e1 0x727fff9ffe7fc0f0

def z593 : W := mkw 0x019d868000000000 0x00cec34000000000 0x0018070000000000 0x000c038000000000

def z594 : W := mkw 0x0000000000946000 0x00000000004a3000 0xf040000000fe7800 0x78200000007f3c00

def z595 : W := mkw 0x4fbfffffffbeebba 0xa7dfffffffdf75dd 0xffffffffffffffff 0xffffffffffffffff

def z596 : W := mkw 0x319ffec111ddf622 0x18cfff6088eefb11 0xfddfffc033fffe67 0xfeefffe019ffff33

def z597 : W := mkw 0x21024c4000046200 0x1081262000023100 0x0000000000000000 0x0000000000000000

def z598 : W := mkw 0x0000010c08200910 0x0000008604100488 0x0220003c0c000198 0x0110001e060000cc

def z599 : W := mkw 0x00027841110cc222 0x00013c2088866111 0xadc7f8c0331fc667 0xd6e3fc60198fe333

def z600 : W := mkw 0x00160c00c4966088 0x000b0600624b3044 0xf2fe0f03ccfe7998 0x797f0781e67f3ccc

def z601 : W := mkw 0x4fb6ed6fddb66998 0xa7db76b7eedb34cc 0xf2feff3fccfe7998 0x797f7f9fe67f3ccc

def z602 : W := mkw 0x92c9b01530698160 0x4964d80a9834c0b0 0xc4f9f03c30e181e1 0x627cf81e1870c0f0

def z603 : W := mkw 0x9040100000498060 0x482008000024c030 0x0400000000018060 0x020000000000c030

def z604 : W := mkw 0x44360c26c4b66998 0xa21b0613625b34cc 0xf2460003c0fe7998 0x79230001e07f3ccc

def z605 : W := mkw 0x04367d6bdd0ec2aa 0x021b3eb5ee876155 0xafffffffff1fc7ff 0xd7ffffffff8fe3ff

def z606 : W := mkw 0x0040000000411444 0x0020000000208a22 0x0d00000000018666 0x068000000000c333

def z607 : W := mkw 0x44200022c4020088 0xa210001162010044 0x00000003c0000000 0x00000001e0000000

def z608 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0xdf58073c00e1fffe 0x6fac039e0070ffff

def z609 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0x2226003fcc1e0198 0x1113001fe60f00cc

def z610 : W := mkw 0x0049139c6a6fdffe 0x002489ce3537efff 0xfff90ffc3fffffff 0xfffc87fe1fffffff

def z611 : W := mkw 0x00001000400ec2aa 0x0000080020076155 0xafe108c03f1fc7ff 0xd7f084601f8fe3ff

def z612 : W := mkw 0x318bdec0004df600 0x18c5ef600026fb00 0x1801ffc00001fe00 0x0c00ffe00000ff00

def z613 : W := mkw 0x0009000000410000 0x0004800000208000 0xc0d9000000e18000 0x606c80000070c000

def z614 : W := mkw 0xd2fdb03770ffe9f8 0xe97ed81bb87ff4fc 0xf6fff03ff0fff9f9 0x7b7ff81ff87ffcfc

def z615 : W := mkw 0x00025840000cc200 0x00012c2000066100 0xafe7f8c03f1fc7ff 0xd7f3fc601f8fe3ff

def z616 : W := mkw 0xd040000400f10140 0x68200002007880a0 0x4000000000e00000 0x2000000000700000

def z617 : W := mkw 0x0000000000000000 0x0000000000000000 0x8f4000000001c7fe 0x47a000000000e3ff

def z618 : W := mkw 0x31dfffddfffffffe 0x18efffeeffffffff 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0xd2f4b02750fb81e0 0x697a5813a87dc0f0 0xe446f003c0ff81e0 0x72237801e07fc0f0

def z620 : W := mkw 0x0fbfeee395000000 0x07dff771ca800000 0x009fffc3c0000000 0x004fffe1e0000000

def z621 : W := mkw 0xf3fdf2f770fb97e0 0x79fef97bb87dcbf0 0xecfff0fff0ff87e1 0x767ff87ff87fc3f0

def z622 : W := mkw 0x040001088c000818 0x820000844600040c 0x020000000c000018 0x010000000600000c

def z623 : W := mkw 0x0002080084044008 0x0001040042022004 0x020008000c004018 0x010004000600200c

def z624 : W := mkw 0x4000000440220998 0xa0000002201104cc 0x0200000000000198 0x01000000000000cc

def z625 : W := mkw 0xd6fffd7ffdffebfa 0xeb7ffebffefff5fd 0xffffffffffffffff 0xffffffffffffffff

def z626 : W := mkw 0x44360d2e8cb46918 0xa21b0697465a348c 0x52180f3c0ce07818 0x290c079e06703c0c

def z627 : W := mkw 0x0049029022411444 0x0024814811208a22 0x8fe108c03f01c7ff 0xc7f084601f80e3ff

def z628 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xa8c7f8c3c01fc600 0x5463fc61e00fe300

def z629 : W := mkw 0xd074102640fb81e0 0x683a0813207dc0f0 0xe4fe003fc0ff81e0 0x727f001fe07fc0f0

def z630 : W := mkw 0xd6fdb13ffcfb89f8 0xeb7ed89ffe7dc4fc 0xe6fff03ffcff81f9 0x737ff81ffe7fc0fc

def z631 : W := mkw 0x119fdec000d98000 0x08cfef60006cc000 0xe0dfffc000ff8000 0x706fffe0007fc000

def z632 : W := mkw 0x0000010808000000 0x0000008404000000 0x00b80f3c0c000000 0x005c079e06000000

def z633 : W := mkw 0x0d024fc88f001c14 0x068127e447800e0a 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z634 : W := mkw 0x4000000400b02910 0xa000000200581488 0x5000000000e03800 0x2800000000701c00

def z635 : W := mkw 0x00003001500a80a0 0x00001800a8054050 0x2006f003c01e0000 0x10037801e00f0000

def z636 : W := mkw 0x0fffffffff6fdffe 0x07ffffffffb7efff 0xffffffffffffffff 0xffffffffffffffff

def z637 : W := mkw 0x00001000400ec2aa 0x0000080020076155 0x20000000001e0000 0x10000000000f0000

def z638 : W := mkw 0xd260303770fb81e0 0x6930181bb87dc0f0 0xe460003ff0ff81e1 0x7230001ff87fc0f0

def z639 : W := mkw 0x44360d2eccb20180 0x221b0697665900c0 0xe0fe0f3fccfe0180 0x707f079fe67f00c0

def z640 : W := mkw 0xd2fff877f5ffc3ea 0x697ffc3bfaffe1f5 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z641 : W := mkw 0x447d07be2af13d54 0xa23e83df15789eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z642 : W := mkw 0x4460013eee2209dc 0xa230009f771104ee 0x0720003fff0001ff 0x8390001fff8000ff

def z643 : W := mkw 0x0040011c2a611d54 0x0020008e15308eaa 0xdf60003c3fe1ffff 0xefb0001e1ff0ffff

def z644 : W := mkw 0x0049011c2a610954 0x0024808e153084aa 0xc7f9003c3fe181ff 0xe3fc801e1ff0c0ff

def z645 : W := mkw 0x00025840000cc200 0x00012c2000066100 0x2006f000001e0000 0x10037800000f0000

def z646 : W := mkw 0x000903880a411c14 0x000481c405208e0a 0xdbd90fc00fe1fe1e 0xedec87e007f0ff0f

def z647 : W := mkw 0xd2fd83be2af11d54 0x697ec1df15788eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z648 : W := mkw 0x109fd84000ddc200 0x084fec20006ee100 0xe8dff8c000ffc600 0x746ffc60007fe300

def z649 : W := mkw 0x0009028000411400 0x0004814000208a00 0x080100c000018600 0x040080600000c300

def z650 : W := mkw 0x0f226ffbbf000000 0x079137fddf800000 0x00200fffff000001 0x801007ffff800000

def z651 : W := mkw 0xcfffefffff2201e0 0x67fff7ffff9100f0 0x04bfffffff0001e1 0x825fffffff8000f0

def z652 : W := mkw 0xce60213fff2201e0 0x6730109fff9100f0 0x0420003fff0001e1 0x8210001fff8000f0

def z653 : W := mkw 0x04160d088c946818 0x820b0684464a340c 0xf2de0f000cfe7818 0x796f0780067f3c0c

def z654 : W := mkw 0x000003880a001c14 0x000001c405000e0a 0x9fe10fc03f01ffff 0xcff087e01f80ffff

def z655 : W := mkw 0x0196cc4000000000 0x00cb662000000000 0x0006f00000000000 0x0003780000000000

def z656 : W := mkw 0x9bc9f2d133498060 0x4de4f96899a4c030 0x0401f0c033018061 0x8200f8601980c030

def z657 : W := mkw 0x000268419504420a 0x00013420ca822105 0x0ba7f8c3ff00461f 0x85d3fc61ff80230f

def z658 : W := mkw 0xf3fffc7770ffe3e0 0x79fffe3bb87ff1f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z659 : W := mkw 0x4fb6ec63d5966088 0xa7db7631eacb3044 0x2006f003c01e0000 0x10037801e00f0000

def z660 : W := mkw 0x4000010c48b66998 0xa0000086245b34cc 0xf2f80f3c0cfe7998 0x797c079e067f3ccc

def z661 : W := mkw 0x04027d49dd0eeaba 0x82013ea4ee87755d 0xbfe7ffc3ff1fffff 0xdff3ffe1ff8fffff

def z662 : W := mkw 0x44365d6eccbeeb98 0xa21b2eb7665f75cc 0xfaffffffccffff98 0x7d7fffffe67fffcc

def z663 : W := mkw 0x44360d2e08b46910 0xa21b0697045a3488 0xf0de0f3c00fe7800 0x786f079e007f3c00

def z664 : W := mkw 0x4020002640220180 0x20100013201100c0 0x0020003fc0000180 0x0010001fe00000c0

def z665 : W := mkw 0x000903982a000000 0x000481cc15000000 0x0018073c00000000 0x000c039e00000000

def z666 : W := mkw 0x000b7bd9ff0ec2aa 0x0005bdecff876155 0xafffffffff1fc7ff 0xd7ffffffff8fe3ff

def z667 : W := mkw 0xc2692037706301e0 0x6134901bb83180f0 0xc4f9003ff0e181e1 0x627c801ff870c0f0

def z668 : W := mkw 0x447d07be2af13d54 0xa23e83df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z669 : W := mkw 0x0d364fea8f000000 0x069b27f547800000 0x00be0fffcf000000 0x805f07ffe7800000

def z670 : W := mkw 0xdfffffffffffe9f8 0xeffffffffffff4fc 0xf6fffffffffff9f9 0xfb7ffffffffffcfc

def z671 : W := mkw 0x0bc9e3dd3b611d54 0x05e4f1ee9db08eaa 0xdff9fffc3fe1ffff 0xeffcfffe1ff0ffff

def z672 : W := mkw 0x4fbf8fbeeeb66998 0xa7dfc7df775b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z673 : W := mkw 0x0d0007880a000000 0x068003c405000000 0x0000070000000000 0x0000038000000000

def z674 : W := mkw 0xd2ffb837f4ffc1e8 0x697fdc1bfa7fe0f4 0xe6fff83ffcffc1f9 0x737ffc1ffe7fe0fc

def z675 : W := mkw 0x3fbffee395ddf600 0x1fdfff71caeefb00 0xf8dfffc3c0fffe00 0x7c6fffe1e07fff00

def z676 : W := mkw 0x4434052e48b66998 0xa21a0297245b34cc 0xf258073c00fe7998 0x792c039e007f3ccc

def z677 : W := mkw 0x004973dd3b699f76 0x0024b9ee9db4cfbb 0xdff9fffc3fe1ffff 0xeffcfffe1ff0ffff

def z678 : W := mkw 0x3049139c2afdff54 0x182489ce157effaa 0xfff90ffc3fffffff 0xfffc87fe1fffffff

def z679 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x0f2100fc3f0187ff 0x8790807e1f80c3ff

def z680 : W := mkw 0x043f0fbaae000000 0x021f87dd57000000 0x00bf0fffff000001 0x805f87ffff800000

def z681 : W := mkw 0x0d0b4fd8af000000 0x0685a7ec57800000 0x00b90ffc3f000001 0x805c87fe1f800000

def z682 : W := mkw 0xd0427845d5ffc3ea 0x68213c22eaffe1f5 0xefe7f8c3ffffc7ff 0xf7f3fc61ffffe3ff

def z683 : W := mkw 0x0000038c0a201d14 0x000001c605100e8a 0xdbf80ffc0fe07f9e 0xedfc07fe07f03fcf

def z684 : W := mkw 0x000003880a001c14 0x000001c405000e0a 0x1000070000003800 0x0800038000001c00

def z685 : W := mkw 0xd2bdb02350db80a0 0x695ed811a86dc050 0xe0dff003c0ff8000 0x706ff801e07fc000

def z686 : W := mkw 0xd040300550fb81e0 0x68201802a87dc0f0 0xe4e7f003f0ff81e1 0x7273f801f87fc0f0

def z687 : W := mkw 0x0049029022411444 0x0024814811208a22 0xddd90fc033e1fe67 0xeeec87e019f0ff33

def z688 : W := mkw 0x00002001500200a0 0x00001000a8010050 0x04200003f00001e1 0x02100001f80000f0

def z689 : W := mkw 0x0420012a8c000000 0x0210009546000000 0x0020003fcc000000 0x0010001fe6000000

def z690 : W := mkw 0x44360c22c4966088 0xa21b0611624b3044 0xa2e60803cc1e4198 0x51730401e60f20cc

def z691 : W := mkw 0x0049039c2a611d54 0x002481ce15308eaa 0x50b90ffc3fe03801 0xa85c87fe1ff01c00

def z692 : W := mkw 0xd6b6bc23d49ee0a8 0xeb5b5e11ea4f7054 0x2006f003c01e0000 0x10037801e00f0000

def z693 : W := mkw 0x00003001d50a80aa 0x00001800ea854055 0xa7e7f003ff1f81ff 0xd3f3f801ff8fc0ff

def z694 : W := mkw 0xd2fdb13f7afb89f4 0x697ed89fbd7dc4fa 0xe7fff03fffff81ff 0xf3fff81fffffc0ff

def z695 : W := mkw 0x0fbffffbff0ec2aa 0x07dffffdff876155 0x20bfffffff1e0001 0x905fffffff8f0000

def z696 : W := mkw 0x0000100000088222 0x0000080000044111 0x0d00000000018666 0x068000000000c333

def z697 : W := mkw 0x75bfffefddffffba 0xbadffff7eeffffdd 0xffffffffffffffff 0xffffffffffffffff

def z698 : W := mkw 0x4422092ecc264998 0xa2110497661324cc 0xa2e6083fcc1e4198 0x5173041fe60f20cc

def z699 : W := mkw 0xc2627877f52ec3ea 0x61313c3bfa9761f5 0xafe7f8ffff1fc7ff 0xd7f3fc7fff8fe3ff

def z700 : W := mkw 0x0434052a08000000 0x021a029504000000 0x0018073c00000000 0x000c039e00000000

def z701 : W := mkw 0xdffffc77f5fb81e0 0x6ffffe3bfafdc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z702 : W := mkw 0x3180d04000088200 0x18c0682000044100 0x0000f00000000000 0x0000780000000000

def z703 : W := mkw 0x04020f888e047c1c 0x820107c447023e0e 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z704 : W := mkw 0x0000504000088200 0x0000282000044100 0x0801f0c000018600 0x0400f8600000c300

def z705 : W := mkw 0x4000000040966088 0xa0000000204b3044 0x20000000001e0000 0x10000000000f0000

def z706 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x20a7f8c3ff1e0001 0x9053fc61ff8f0000

def z707 : W := mkw 0xdd425fcccffb81e0 0x6ea12fe667fdc0f0 0xe4400fc00fff81e0 0xf22007e007ffc0f0

def z708 : W := mkw 0x0b8bebd9bf000000 0x05c5f5ecdf800000 0x00bfffffff000001 0x805fffffff800000

def z709 : W := mkw 0x25024d488c046a18 0x928126a44602350c 0x12000f000c007818 0x0900078006003c0c

def z710 : W := mkw 0x319fded020ddf600 0x18cfef68106efb00 0xf8fffffc30fffe01 0x7c7ffffe187fff00

def z711 : W := mkw 0xd040100440fb81e0 0x68200802207dc0f0 0x6000000000fe0000 0x30000000007f0000

def z712 : W := mkw 0xd2fdb03771fb81e2 0x697ed81bb8fdc0f1 0xe5fff03ff3ff81e7 0xf2fff81ff9ffc0f3

def z713 : W := mkw 0x0220203330000000 0x0110101998000000 0x00a7f03ff0000001 0x0053f81ff8000000

def z714 : W := mkw 0xd040138c4afb9df4 0x682009c6257dcefa 0xff400fc00ffffffe 0xffa007e007ffffff

def z715 : W := mkw 0x92fdb03330d98060 0x497ed819986cc030 0xe4fff03ff0ff8061 0x727ff81ff87fc030

def z716 : W := mkw 0x44364d6ecdb66998 0xa21b26b766db34cc 0xf2fe0fffcffe7998 0xf97f07ffe7ff3ccc

def z717 : W := mkw 0x0009039c2a200910 0x000481ce15100488 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z718 : W := mkw 0x33bda6b330d13400 0x19ded35998689a00 0x50bff73ff0e03801 0x285ffb9ff8701c00

def z719 : W := mkw 0x96cbbd19bc4de878 0xcb65de8cde26f43c 0x1601ff003c01f879 0x0b00ff801e00fc3c

def z720 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0x70be0f3fccfe3800 0x385f079fe67f1c00

def z721 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x001ff7fff3000001 0x800ffbfff9800000

def z722 : W := mkw 0x7040100440ffffdc 0xb8200802207fffee 0xff40000000fffffe 0x7fa00000007fffff

def z723 : W := mkw 0x02bda3bb3a001c14 0x015ed1dd9d000e0a 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z724 : W := mkw 0xc2693037706b81e0 0x6134981bb835c0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z725 : W := mkw 0xd2fdb43770fba1e0 0x697eda1bb87dd0f0 0xf4fff73ff0ffb9e1 0x7a7ffb9ff87fdcf0

def z726 : W := mkw 0x31d6dd5c2abceb54 0x18eb6eae155e75aa 0x2726f03c3f1e01ff 0x9393781e1f8f00ff

def z727 : W := mkw 0x31dfded022ddf644 0x18efef68116efb22 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z728 : W := mkw 0x0ebda033b5000000 0x075ed019da800000 0x00bff03ff0000001 0x005ff81ff8000000

def z729 : W := mkw 0x4034042640b22180 0x201a0213205910c0 0xf0fe073fc0fe3980 0x787f039fe07f1cc0

def z730 : W := mkw 0x00403015702a81e0 0x0020180ab81540f0 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z731 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xfaff0fffccffff98 0x7d7f87ffe67fffcc

def z732 : W := mkw 0xd2bdb033709a80a0 0x695ed819b84d4050 0x201ef03fc01e0000 0x100f781fe00f0000

def z733 : W := mkw 0x4434756f19b8ab32 0xa21a3ab78cdc5599 0x5d19f7fc33e1be67 0xae8cfbfe19f0df33

def z734 : W := mkw 0x40001004402ecbba 0xa0000802201765dd 0xaf400000001fc7fe 0x57a00000000fe3ff

def z735 : W := mkw 0x0d024fc88f046a1a 0x868127e44782350d 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z736 : W := mkw 0x06bfed7bbd000000 0x035ff6bdde800000 0x00bfffffff000001 0x805fffffff800000

def z737 : W := mkw 0xd2b4b3ab5a9a9cb4 0x695a59d5ad4d4e5a 0x3b06ffc3cf1e7e1e 0x9d837fe1e78f3f0f

def z738 : W := mkw 0x40360c2640b66998 0xa01b0613205b34cc 0xf2fe0f3fc0fe7998 0x797f079fe07f3ccc

def z739 : W := mkw 0x0fbfeffbbf946818 0x87dff7fddfca340c 0xf2fffffffffe7819 0xf97fffffffff3c0c

def z740 : W := mkw 0xd2fdb03772fb81e4 0x697ed81bb97dc0f2 0xe5fff03ff3ff81e7 0xf2fff81ff9ffc0f3

def z741 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0x709fffc000fe3800 0x384fffe0007f1c00

def z742 : W := mkw 0xce60213fff2209f4 0x6730109fff9104fa 0x0720003fff0001ff 0x8390001fff8000ff

def z743 : W := mkw 0x0fbfed7bbd000000 0x07dff6bdde800000 0x00bfff3ffc000001 0x005fff9ffe000000

def z744 : W := mkw 0x0ebda13b3a000000 0x075ed09d9d000000 0x00bff03ff0000001 0x005ff81ff8000000

def z745 : W := mkw 0xf3fdb43770fba1e0 0x79feda1bb87dd0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z746 : W := mkw 0xd040100440fb81e0 0x68200802207dc0f0 0xef40000000ffc7fe 0x77a00000007fe3ff

def z747 : W := mkw 0x319da681d5d334aa 0x18ced340eae99a55 0x57380703ffe039ff 0xab9c0381fff01cff

def z748 : W := mkw 0xd2bdb033709a80a0 0x695ed819b84d4050 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z749 : W := mkw 0x0fbda43330000000 0x07ded21998000000 0x00bff03ff0000001 0x005ff81ff8000000

def z750 : W := mkw 0x0fbfcffaae000000 0x07dfe7fd57000000 0x00bfffffcc000000 0x005fffffe6000000

def z751 : W := mkw 0x4b89e2d573b66998 0xa5c4f16ab9db34cc 0xf241f0c033fe7999 0xf920f86019ff3ccc

def z752 : W := mkw 0x04364d6a8c000000 0x021b26b546000000 0x00bfffffcc000000 0x005fffffe6000000

def z753 : W := mkw 0xd2ffc876a5f5434a 0x697fe43b52faa1a5 0x4b1808fc0fe0461e 0xa58c047e07f0230f

def z754 : W := mkw 0xd2fdb2b770fb81e0 0x697ed95bb87dc0f0 0xe4fffffff0ff81e1 0x727ffffff87fc0f0

def z755 : W := mkw 0x42b4a02750b20180 0x215a5013a85900c0 0xe0fef03fc0fe0180 0x707f781fe07f00c0

def z756 : W := mkw 0x02b4a03330000000 0x015a501998000000 0x0026f03ff0000001 0x0013781ff8000000

def z757 : W := mkw 0x0ea9a13bbf000000 0x0754d09ddf800000 0x0021f03fff000001 0x8010f81fff800000

def z758 : W := mkw 0x019fdec0004dd600 0x00cfef600026eb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z759 : W := mkw 0x0fbd97ba6a0ec2aa 0x07decbdd35076155 0xaf58073c001fc7fe 0x57ac039e000fe3ff

def z760 : W := mkw 0xd000100440ba81a0 0x68000802205d40d0 0xe040000000fe0180 0x70200000007f00c0

def z761 : W := mkw 0x0fbfeffbbf04420a 0x07dff7fddf822105 0x00bfffffff000001 0x805fffffff800000

def z762 : W := mkw 0x04360d2acc966088 0x021b0695664b3044 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z763 : W := mkw 0x21027c41d50ee2aa 0x10813e20ea877155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z764 : W := mkw 0x319dd6c000ddf600 0x18ceeb60006efb00 0xf859f7c000fffe00 0x7c2cfbe0007fff00

def z765 : W := mkw 0x02bda2b330000000 0x015ed15998000000 0x00bffffff0000001 0x005ffffff8000000

def z766 : W := mkw 0x4fb68d2eccb66998 0xa7db4697665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z767 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x88ffffffff01c601 0xc47fffffff80e300

def z768 : W := mkw 0x0fbfeffbbf044000 0x07dff7fddf822000 0xa0ffffffff1e4001 0xd07fffffff8f2000

def z769 : W := mkw 0x0d024fc88f046000 0x068127e447823000 0x10000fc00f007800 0x880007e007803c00

def z770 : W := mkw 0x33bfdef220ddf600 0x19dfef79106efb00 0xf8dffffc00fffe00 0x7c6ffffe007fff00

def z771 : W := mkw 0x0049329132499464 0x002499489924ca32 0x0d01f0c033018667 0x8680f8601980c333

def z772 : W := mkw 0x00001004402ecbba 0x00000802201765dd 0xff40000000fffffe 0x7fa00000007fffff

def z773 : W := mkw 0xd2fdb2b770fb9df4 0x697ed95bb87dcefa 0xfffffffff0ffffff 0x7ffffffff87fffff

def z774 : W := mkw 0x02bda3bb3a000000 0x015ed1dd9d000000 0x00bff73ff0000001 0x005ffb9ff8000000

def z775 : W := mkw 0x3bc9f2d133499644 0x1de4f96899a4cb22 0x0d01f0c033018667 0x8680f8601980c333

def z776 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x001effffcf000000 0x800f7fffe7800000

def z777 : W := mkw 0xd2fdb03770fb89f0 0x697ed81bb87dc4f8 0xf6fff03ff0fff9f9 0x7b7ff81ff87ffcfc

def z778 : W := mkw 0x03bde2f330000000 0x01def17998000000 0x00bff0fff0000001 0x005ff87ff8000000

def z779 : W := mkw 0x04024d488d046a1a 0x820126a44682350d 0x12000f000c007818 0x0900078006003c0c

def z780 : W := mkw 0x02bdb033700a80a0 0x015ed819b8054050 0x20bff03ff01e0001 0x105ff81ff80f0000

def z781 : W := mkw 0x0d024fc88f044008 0x068127e447822004 0x02000fc00f004018 0x810007e00780200c

def z782 : W := mkw 0xd040100440fb89f4 0x68200802207dc4fa 0xe740000000ff81fe 0x73a00000007fc0ff

def z783 : W := mkw 0xd2b4b033709a80a0 0x695a5819b84d4050 0x2026f03ff01e0001 0x1013781ff80f0000

def z784 : W := mkw 0xf3b6fc63d59ee2aa 0x79db7e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z785 : W := mkw 0x0fbfeffbbf946000 0x07dff7fddfca3000 0x20bfffffff1e0001 0x905fffffff8f0000

def z786 : W := mkw 0x03bda6b330000000 0x01ded35998000000 0x00bff73ff0000001 0x005ffb9ff8000000

def z787 : W := mkw 0x12bda03330d10000 0x095ed01998688000 0x40bff03ff0e00001 0x205ff81ff8700000

def z788 : W := mkw 0x0d366feb9f000000 0x069b37f5cf800000 0x00bfffffff000001 0x805fffffff800000

def z789 : W := mkw 0x00027841950cc200 0x00013c20ca866100 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z790 : W := mkw 0xd040100440fba9f0 0xe8200802207dd4f8 0xf440000000ffb9e0 0x7a200000007fdcf0

def z791 : W := mkw 0x40360d2e48b66990 0x201b0697245b34c8 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z792 : W := mkw 0x06bfac33b4000000 0x035fd619da000000 0x00bff03ff0000001 0x005ff81ff8000000

def z793 : W := mkw 0x319fdec085ddf60a 0x18cfef6042eefb05 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z794 : W := mkw 0x31dfded020ddf640 0x18efef68106efb20 0xfcdfffc030fffe61 0x7e6fffe0187fff30

def z795 : W := mkw 0x10969c00009ce000 0x084b4e00004e7000 0xf0deff0000fe7800 0x786f7f80007f3c00

def z796 : W := mkw 0x12fdb03730f98140 0x097ed81b987cc0a0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z797 : W := mkw 0x0fbfeffbbf410000 0x07dff7fddfa08000 0xc0ffffffffe18001 0xe07ffffffff0c000

def z798 : W := mkw 0x00360c2200946000 0x001b0611004a3000 0xf0fe0f3fc0fe7800 0x787f079fe07f3c00

def z799 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x0dbfffffff018667 0x86dfffffff80c333

def z800 : W := mkw 0x0fbde7fb3b000000 0x07def3fd9d800000 0x00bff7fff3000001 0x805ffbfff9800000

def z801 : W := mkw 0x0fffeffbbf411c54 0x07fff7fddfa08e2a 0x1fbfffffff01fe7f 0x8fdfffffff80ff3f

def z802 : W := mkw 0x0fabebfbbf000000 0x07d5f5fddf800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z803 : W := mkw 0x4420212fdc2209b8 0xa2101097ee1104dc 0x0620003ffc0001f9 0x0310001ffe0000fc

def z804 : W := mkw 0x319fdec085ddf600 0x18cfef6042eefb00 0xf8dfffc00ffffe00 0xfc6fffe007ffff00

def z805 : W := mkw 0x0422696b9d000000 0x021134b5ce800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z806 : W := mkw 0x44364d6ecdb66b9a 0xa21b26b766db35cd 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z807 : W := mkw 0x04024d488c046a18 0x820126a44602350c 0x1a000fc00c007e18 0x0d0007e006003f0c

def z808 : W := mkw 0x40203027502a81a0 0x20101813a81540d0 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z809 : W := mkw 0x00003001d50a80aa 0x00001800ea854055 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z810 : W := mkw 0xd2bdb03370db80a0 0x695ed819b86dc050 0xe0fff03ff0ff8001 0x707ff81ff87fc000

def z811 : W := mkw 0x2fbfeffbbf047e14 0x17dff7fddf823f0a 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z812 : W := mkw 0x3fb6fc63d59ee2aa 0x1fdb7e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z813 : W := mkw 0xdfbfeffbbf900000 0x6fdff7fddfc80000 0x00bfffffff000001 0x805fffffff800000

def z814 : W := mkw 0x0040211d7a2209f4 0x0020108ebd1104fa 0x0720003fff0001ff 0x8390001fff8000ff

def z815 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xecfff8fff0ffc7e1 0x767ffc7ff87fe3f0

def z816 : W := mkw 0xe3626ef7702677e0 0x71b1377bb8133bf0 0x1c200ffff0007fe1 0x0e1007fff8003ff0

def z817 : W := mkw 0x4000100440bec3aa 0x20000802205f61d5 0xef40000000ffc7fe 0x77a00000007fe3ff

def z818 : W := mkw 0x0e20213bbf000000 0x0710109ddf800000 0x00a7f03fff000001 0x8053f81fff800000

def z819 : W := mkw 0xdffd87be2af11d54 0x6ffec3df15788eaa 0x5018073c00e03800 0x280c039e00701c00

def z820 : W := mkw 0xd0401004406b81e0 0x682008022035c0f0 0x04000000000181e0 0x020000000000c0f0

def z821 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x07bfffffff0001ff 0x83dfffffff8000ff

def z822 : W := mkw 0x4040100440fffffe 0xa0200802207fffff 0xff40000000fffffe 0x7fa00000007fffff

def z823 : W := mkw 0x0fbfeef3b5000000 0x07dff779da800000 0x00bffffff0000001 0x005ffffff8000000

def z824 : W := mkw 0x00401004406fc3ea 0x002008022037e1f5 0xef40000000ffc7fe 0x77a00000007fe3ff

def z825 : W := mkw 0x0abda03333000000 0x055ed01999800000 0x00bff03ff3000001 0x805ff81ff9800000

def z826 : W := mkw 0x0fffeffbbf000044 0x07fff7fddf800022 0x05bfffffff000067 0x82dfffffff800033

def z827 : W := mkw 0x92c9f2d133499666 0x4964f96899a4cb33 0x0d01f0c033018667 0x8680f8601980c333

def z828 : W := mkw 0x0fbfeffbbf04420a 0x07dff7fddf822105 0x8fffffffff01c7ff 0xc7ffffffff80e3ff

def z829 : W := mkw 0xc2fda03770b201e0 0x617ed01bb85900f0 0xe4fff03ff0fe01e1 0x727ff81ff87f00f0

def z830 : W := mkw 0xd049100440fb81e0 0x68248802207dc0f0 0xe4d9000000ff81e0 0x726c8000007fc0f0

def z831 : W := mkw 0x04024d488d04420a 0x020126a446822105 0x0b000fc00f00461e 0x858007e00780230f

def z832 : W := mkw 0x0ff6ec6795611d54 0x07fb7633cab08eaa 0xdf46f003c0e1fffe 0x6fa37801e070ffff

def z833 : W := mkw 0x75a9d3eecc6b9f98 0xbad4e9f76635cfcc 0x0a21f0ffcc018798 0x0510f87fe600c3cc

def z834 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x00bff73ff0000001 0x005ffb9ff8000000

def z835 : W := mkw 0x25024fc88d047e1a 0x928127e446823f0d 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z836 : W := mkw 0x0fbfeffbbf046a1a 0x87dff7fddf82350d 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z837 : W := mkw 0x0fbfeffbbf000202 0x07dff7fddf800101 0x09bfffffff000607 0x84dfffffff800303

def z838 : W := mkw 0x0fbfeffb3a000000 0x07dff7fd9d000000 0x00bffffff0000001 0x005ffffff8000000

def z839 : W := mkw 0xd2f4b02750fb81e0 0x697a5813a87dc0f0 0xe4fef03fc0ff81e0 0x727f781fe07fc0f0

def z840 : W := mkw 0x25024fc88e047e1c 0x928127e447023f0e 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z841 : W := mkw 0xd040100440fb83e2 0x68200802207dc1f1 0xed40000000ff87e6 0x76a00000007fc3f3

def z842 : W := mkw 0x4420212fdd2209ba 0xa2101097ee9104dd 0x0220003fcc000198 0x0110001fe60000cc

def z843 : W := mkw 0xd040100440fb95e0 0x68200802207dcaf0 0xfc40000000ffffe0 0x7e200000007ffff0

def z844 : W := mkw 0xd6fdb43770fba1e0 0xeb7eda1bb87dd0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z845 : W := mkw 0x44360d2eceb6699c 0xa21b0697675b34ce 0xf3fe0f3fcffe799e 0xf9ff079fe7ff3ccf

def z846 : W := mkw 0x0fabeffbbf000000 0x07d5f7fddf800000 0x0021ffffff000001 0x8010ffffff800000

def z847 : W := mkw 0x2fbfeffbbf001600 0x17dff7fddf800b00 0x08bfffffff000601 0x845fffffff800300

def z848 : W := mkw 0x44360d2eccb669ba 0xa21b0697665b34dd 0xf7fe0f3fccfe79fe 0x7bff079fe67f3cff

def z849 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x003ef73fff000001 0x801f7b9fff800000

def z850 : W := mkw 0xc260213f7a2209f4 0x6130109fbd1104fa 0x0420003ff00001e1 0x0210001ff80000f0

def z851 : W := mkw 0xd040100440ffebfa 0xe8200802207ff5fd 0xff40000000fffffe 0x7fa00000007fffff

def z852 : W := mkw 0xf2fdb03770fbb5e0 0x797ed81bb87ddaf0 0xf4fff03ff0ffb9e1 0x7a7ff81ff87fdcf0

def z853 : W := mkw 0x05bfefeb9d000000 0x02dff7f5ce800000 0x00bfffffff000001 0x805fffffff800000

def z854 : W := mkw 0x0ebda3bbbf000000 0x075ed1dddf800000 0x00bfffffff000001 0x805fffffff800000

def z855 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x009fffffc0000000 0x004fffffe0000000

def z856 : W := mkw 0x0e20617bbf000000 0x071030bddf800000 0x0021f0ffff000001 0x8010f87fff800000

def z857 : W := mkw 0x04027c41d50ee2aa 0x82013e20ea877155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z858 : W := mkw 0x00027841500ec2a0 0x00013c20a8076150 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z859 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xeffff03ff0ffc7ff 0x77fff81ff87fe3ff

def z860 : W := mkw 0x0036686395000000 0x001b3431ca800000 0x00bff8ffff000001 0x805ffc7fff800000

def z861 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0x643ef03ff0fe01e1 0x321f781ff87f00f0

def z862 : W := mkw 0x4034202750b20180 0x201a1013a85900c0 0xe0fff03ff0fe0181 0x707ff81ff87f00c0

def z863 : W := mkw 0xd2fdb2b770fb95e0 0x697ed95bb87dcaf0 0xecfff0fff0ff87e1 0x767ff87ff87fc3f0

def z864 : W := mkw 0x00025840c40ec288 0x00012c2062076144 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z865 : W := mkw 0x0fbda7bbbf000000 0x07ded3dddf800000 0x00bff73fff000001 0x805ffb9fff800000

def z866 : W := mkw 0xd6b6fc63d59ee2aa 0xeb5b7e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z867 : W := mkw 0xd2fdb2b772fb95e4 0x697ed95bb97dcaf2 0xeffff8ffffffc7ff 0xf7fffc7fffffe3ff

def z868 : W := mkw 0x0fbda7bb3a000000 0x07ded3dd9d000000 0x00bfffffff000001 0x805fffffff800000

def z869 : W := mkw 0x0fb6ed7bbf000000 0x07db76bddf800000 0x0006f03fc0000000 0x0003781fe0000000

def z870 : W := mkw 0x000033895a0a9cb4 0x000019c4ad054e5a 0xbfe7ffc3ff1fffff 0xdff3ffe1ff8fffff

def z871 : W := mkw 0x0fbfeffbbf045e1e 0x07dff7fddf822f0f 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z872 : W := mkw 0xd000100440bee9b8 0xe8000802205f74dc 0xf240000000fe7998 0x79200000007f3ccc

def z873 : W := mkw 0x009f8c0000946000 0x004fc600004a3000 0xf0dfff0000fe7800 0x786fff80007f3c00

def z874 : W := mkw 0x92c9839c2a611d54 0x4964c1ce15308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z875 : W := mkw 0x2d024fc88f046200 0x168127e447823100 0x00000fc00f000000 0x800007e007800000

def z876 : W := mkw 0x02fda2b332411444 0x017ed15999208a22 0x0dbff0fff3018667 0x86dff87ff980c333

def z877 : W := mkw 0x309d928000ddf600 0x184ec940006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z878 : W := mkw 0xd040100440fb81ea 0x68200802207dc0f5 0xe740000000ff81fe 0x73a00000007fc0ff

def z879 : W := mkw 0x319dd2c000d99600 0x18cee960006ccb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z880 : W := mkw 0x00401004406b9df4 0x002008022035cefa 0xff40000000fffffe 0x7fa00000007fffff

def z881 : W := mkw 0x04360d2e8cb46910 0x021b0697465a3488 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z882 : W := mkw 0x02fdb037706b81e0 0x017ed81bb835c0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z883 : W := mkw 0xdbfdb2b772fb81e0 0x6dfed95bb97dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z884 : W := mkw 0xd040100440fb89f0 0x68200802207dc4f8 0xf640000000fff9f8 0x7b200000007ffcfc

def z885 : W := mkw 0x8fffeffbbf000060 0x47fff7fddf800030 0x04bfffffff000061 0x825fffffff800030

def z886 : W := mkw 0x2fbfeffbbf04760a 0x17dff7fddf823b05 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z887 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xf0dff70000ffb800 0x786ffb80007fdc00

def z888 : W := mkw 0x00027c41d50ee2aa 0x00013e20ea877155 0xbfe7ffc3ff1fffff 0xdff3ffe1ff8fffff

def z889 : W := mkw 0x52bdb03770fb8180 0x295ed81bb87dc0c0 0xe0fff03ff0ff8181 0x707ff81ff87fc0c0

def z890 : W := mkw 0x0f226ffbbf000000 0x079137fddf800000 0x00a7ffffff000001 0x8053ffffff800000

def z891 : W := mkw 0x0034202310000000 0x001a101188000000 0x00bff03ff0000001 0x005ff81ff8000000

def z892 : W := mkw 0x00007041d50a82aa 0x00003820ea854155 0xafe7f0c3ff1f87ff 0xd7f3f861ff8fc3ff

def z893 : W := mkw 0x0bbfeef333000000 0x05dff77999800000 0x00bffffff3000001 0x805ffffff9800000

def z894 : W := mkw 0x06bfafbbbe000000 0x035fd7dddf000000 0x00bfffffff000001 0x805fffffff800000

def z895 : W := mkw 0xd040100440fb95e4 0x68200802207dcaf2 0xed40000000ff87e6 0x76a00000007fc3f3

def z896 : W := mkw 0x300b5ac000ddf600 0x1805ad60006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z897 : W := mkw 0x00161c00009ce000 0x000b0e00004e7000 0xf0dfff0000fff800 0x786fff80007ffc00

def z898 : W := mkw 0x0d027c41d50ec2aa 0x06813e20ea876155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z899 : W := mkw 0x75025fccccffff98 0xba812fe6667fffcc 0xfa400fc00cffff98 0x7d2007e0067fffcc

def z900 : W := mkw 0x0fbfafbbbe000000 0x07dfd7dddf000000 0x00bfff3ffc000001 0x005fff9ffe000000

def z901 : W := mkw 0x23bfeef330047600 0x11dff77998023b00 0x18bffffff0007e01 0x0c5ffffff8003f00

def z902 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf6ff0f3ffcfff9f9 0x7b7f879ffe7ffcfc

def z903 : W := mkw 0x3fbfeffbbfd13400 0x1fdff7fddfe89a00 0xd8ffffffffe1fe01 0xec7ffffffff0ff00

def z904 : W := mkw 0x42bdb03770ba81a0 0x215ed81bb85d40d0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z905 : W := mkw 0xc660213ffd2209fa 0xe330109ffe9104fd 0x0720003fff0001ff 0x8390001fff8000ff

def z906 : W := mkw 0x4e20212fdd220998 0xa7101097ee9104cc 0x0220003fcc000198 0x0110001fe60000cc

def z907 : W := mkw 0x4434052eccb66998 0xa21a0297665b34cc 0xf278073fccfe7998 0x793c039fe67f3ccc

def z908 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xfaffffc00cffff98 0x7d7fffe0067fffcc

def z909 : W := mkw 0xd2b4b02750ba81a0 0x695a5813a85d40d0 0x2026f03fc01e0180 0x1013781fe00f00c0

def z910 : W := mkw 0x4e20213fff2209ba 0xa710109fff9104dd 0x0720003fff0001ff 0x8390001fff8000ff

def z911 : W := mkw 0xd074302750fb81e0 0x683a1813a87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z912 : W := mkw 0xc2fdb037702a81e0 0x617ed81bb81540f0 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z913 : W := mkw 0x44364d6eccb66998 0xa21b26b7665b34cc 0xf2ffffffccfe7998 0x797fffffe67f3ccc

def z914 : W := mkw 0x04366d6b9d046a1a 0x821b36b5ce82350d 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z915 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe45ef03fc0ff81e0 0x722f781fe07fc0f0

def z916 : W := mkw 0x0fb6ec73b5000000 0x07db7639da800000 0x0026f03ff0000001 0x0013781ff8000000

def z917 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0x2427f03ff01f81e1 0x1213f81ff80fc0f0

def z918 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x0bbfffffff00461f 0x85dfffffff80230f

def z919 : W := mkw 0x31bfdee200ddf600 0x18dfef71006efb00 0xf8ffffffc0fffe00 0x7c7fffffe07fff00

def z920 : W := mkw 0x040249488d044a1a 0x820124a44682250d 0x0b0008c00f00461e 0x858004600780230f

def z921 : W := mkw 0xd2fdb03770fb81ea 0x697ed81bb87dc0f5 0xe7fff03ff0ff81ff 0x73fff81ff87fc0ff

def z922 : W := mkw 0x4d364d6ecdb66998 0xa69b26b766db34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z923 : W := mkw 0x2fbfeffbbf047e18 0x97dff7fddf823f0c 0x1abfffffff007e19 0x8d5fffffff803f0c

def z924 : W := mkw 0xd6b68d2eccb66998 0xeb5b4697665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z925 : W := mkw 0xd2fdb2b772fb81e0 0x697ed95bb97dc0f0 0xe4fff0fff3ff81e1 0xf27ff87ff9ffc0f0

def z926 : W := mkw 0xd2bdb02750fb81a0 0x695ed813a87dc0d0 0xe0fff03fc0ff8180 0x707ff81fe07fc0c0

def z927 : W := mkw 0x0009038c08611d10 0x000481c604308e88 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z928 : W := mkw 0x2d024fc88f047e18 0x968127e447823f0c 0x1a000fc00f007e18 0x8d0007e007803f0c

def z929 : W := mkw 0xd2fdb03770fba9f0 0xe97ed81bb87dd4f8 0xf4fff03ff0ffb9e1 0x7a7ff81ff87fdcf0

def z930 : W := mkw 0xc260213f782209f0 0x6130109fbc1104f8 0x0620003ffc0001f9 0x0310001ffe0000fc

def z931 : W := mkw 0x319fdec000ddf60a 0x18cfef60006efb05 0xfbdfffc000fffe1e 0x7defffe0007fff0f

def z932 : W := mkw 0x75b6fc63d59ee2aa 0xbadb7e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z933 : W := mkw 0x0040011c2a200954 0x0020008e151004aa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z934 : W := mkw 0xd2fdb03770fb89f4 0x697ed81bb87dc4fa 0xe7fff03ff0ff81ff 0x73fff81ff87fc0ff

def z935 : W := mkw 0x34361d2a8cddf600 0x1a1b0e95466efb00 0xf8fe0f3fccfffe00 0x7c7f079fe67fff00

def z936 : W := mkw 0x1fbfeffbbfd10000 0x0fdff7fddfe88000 0x40bfffffffe00001 0xa05ffffffff00000

def z937 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xfbdfffc00ffffe1e 0xfdefffe007ffff0f

def z938 : W := mkw 0xd2fdb2b772fb9df4 0x697ed95bb97dcefa 0xfffff0fff3ffffff 0xfffff87ff9ffffff

def z939 : W := mkw 0x9bc9f2d133499464 0x4de4f96899a4ca32 0x0d01f0c033018667 0x8680f8601980c333

def z940 : W := mkw 0x44360d2acc966088 0xa21b0695664b3044 0xf0fe0f3fccfe7800 0x787f079fe67f3c00

def z941 : W := mkw 0x0fbde3fbbf000000 0x07def1fddf800000 0x00bff0ffff000001 0x805ff87fff800000

def z942 : W := mkw 0x02bda03330000000 0x015ed01998000000 0x00bff8ffff000001 0x805ffc7fff800000

def z943 : W := mkw 0x30165c4000ddf600 0x180b2e20006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z944 : W := mkw 0x0fbfeffbbf044008 0x07dff7fddf822004 0x02bfffffff004019 0x815fffffff80200c

def z945 : W := mkw 0x0049011c28610950 0x0024808e143084a8 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z946 : W := mkw 0x3ffd87be2af13d54 0x1ffec3df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z947 : W := mkw 0x0eb4a13bbf000000 0x075a509ddf800000 0x0026f03fff000001 0x8013781fff800000

def z948 : W := mkw 0x3fbfeffbbfd57600 0x1fdff7fddfeabb00 0x58bfffffffe07e01 0xac5ffffffff03f00

def z949 : W := mkw 0xc274303770ba81e0 0x613a181bb85d40f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z950 : W := mkw 0xd2f4b03770fb81e0 0x697a581bb87dc0f0 0xe466f03ff0ff81e1 0x7233781ff87fc0f0

def z951 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x00beff3fcc000000 0x005f7f9fe6000000

def z952 : W := mkw 0x00023801d40ec0a8 0x00011c00ea076054 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z953 : W := mkw 0xd240301570fb81e0 0x6920180ab87dc0f0 0xe440000030ff81e1 0x72200000187fc0f0

def z954 : W := mkw 0x04366d6b9d000000 0x021b36b5ce800000 0x00beff3fcc000000 0x005f7f9fe6000000

def z955 : W := mkw 0xd2fdb2b772fb95e4 0x697ed95bb97dcaf2 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z956 : W := mkw 0x109d928000d99400 0x084ec940006cca00 0xf0dff70000ffb800 0x786ffb80007fdc00

def z957 : W := mkw 0x0bbfeaf3b7000000 0x05dff579db800000 0x00bff8ffff000001 0x805ffc7fff800000

def z958 : W := mkw 0x75fd87be2af13d54 0xbafec3df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z959 : W := mkw 0xd2fdb2b770fb95e0 0x697ed95bb87dcaf0 0xffffffffffffffff 0xffffffffffffffff

def z960 : W := mkw 0x319dd6c000d9b600 0x18ceeb60006cdb00 0xf8dff7c000ffbe00 0x7c6ffbe0007fdf00

def z961 : W := mkw 0x319fdec000ddf622 0x18cfef60006efb11 0xfddfffc000fffe66 0x7eefffe0007fff33

def z962 : W := mkw 0xd2fd903660fb81c0 0x697ec81b307dc0e0 0xe0fff03fc0ff8180 0x707ff81fe07fc0c0

def z963 : W := mkw 0x0fbfeffbbf411400 0x07dff7fddfa08a00 0x08bfffffff018601 0x845fffffff80c300

def z964 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0xd0ffffffffe07801 0xe87ffffffff03c00

def z965 : W := mkw 0x06bfad3bbc046818 0x835fd69dde02340c 0x12bfff3ffc007819 0x095fff9ffe003c0c

def z966 : W := mkw 0x4000100440bee9b8 0xa0000802205f74dc 0xf640000000fff9f8 0x7b200000007ffcfc

def z967 : W := mkw 0x004b7bddff6fdffe 0x0025bdeeffb7efff 0x701ef73fc0fe3800 0x380f7b9fe07f1c00

def z968 : W := mkw 0x3e20313bbfddf600 0x1f10189ddfeefb00 0xf860003ffffffe01 0xfc30001fffffff00

def z969 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0x781ff7c000ffbe00 0x3c0ffbe0007fdf00

def z970 : W := mkw 0x0bc9f2d133499666 0x05e4f96899a4cb33 0x0d01f0c033018667 0x8680f8601980c333

def z971 : W := mkw 0xb3c9b29130499460 0x59e4d9489824ca30 0x0401f00030018061 0x0200f8001800c030

def z972 : W := mkw 0x0fbfeffbbf902000 0x07dff7fddfc81000 0x50bfffffffe03801 0xa85ffffffff01c00

def z973 : W := mkw 0x318bdec000ddf600 0x18c5ef60006efb00 0xf841ffc000fffe00 0x7c20ffe0007fff00

def z974 : W := mkw 0x3040100440fffffe 0x18200802207fffff 0xff40000000fffffe 0x7fa00000007fffff

def z975 : W := mkw 0x42bda03370920080 0x215ed019b8490040 0x20bff03ff01e0001 0x105ff81ff80f0000

def z976 : W := mkw 0x31c9839c2a611d54 0x18e4c1ce15308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z977 : W := mkw 0x04360d2a8c946818 0x821b0695464a340c 0xf2fe0f3fccfe7818 0x797f079fe67f3c0c

def z978 : W := mkw 0xd040100440fb81e0 0x68200802207dc0f0 0xe4e1000030ff81e1 0x72708000187fc0f0

def z979 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe0fef03fc0fe0180 0x707f781fe07f00c0

def z980 : W := mkw 0x02bdb03330088000 0x015ed81998044000 0xa0fff03ff01f8001 0x507ff81ff80fc000

def z981 : W := mkw 0x419fcec440b66998 0xa0cfe762205b34cc 0xf2dfffc000fe7998 0x796fffe0007f3ccc

def z982 : W := mkw 0x119fdec000dde000 0x08cfef60006ef000 0xf0dfffc000fff800 0x786fffe0007ffc00

def z983 : W := mkw 0x00164c4000946000 0x000b2620004a3000 0xf0dfffc000fe7800 0x786fffe0007f3c00

def z984 : W := mkw 0x00bd802200000000 0x005ec01100000000 0x00bff03fc0000000 0x005ff81fe0000000

def z985 : W := mkw 0xc660213ffe2209fc 0xe330109fff1104fe 0x0720003fff0001ff 0x8390001fff8000ff

def z986 : W := mkw 0x4620213ffc220998 0xa310109ffe1104cc 0x0220003ffc000199 0x0110001ffe0000cc

def z987 : W := mkw 0x0fbfeffbbf411c14 0x07dff7fddfa08e0a 0xdbffffffffe1fe1f 0xedfffffffff0ff0f

def z988 : W := mkw 0x0fbde7fbbf000000 0x07def3fddf800000 0x0039f7ffff000001 0x801cfbffff800000

def z989 : W := mkw 0x04362d2b9c000000 0x021b1695ce000000 0x00bfff3ffc000001 0x005fff9ffe000000

def z990 : W := mkw 0xd0561c0440ffe1e0 0x682b0e02207ff0f0 0xf4de0f0000fff9e0 0x7a6f0780007ffcf0

def z991 : W := mkw 0x0fffeffbbf411444 0x07fff7fddfa08a22 0x00bfffffff000001 0x805fffffff800000

def z992 : W := mkw 0xd0425844c5ffc3ea 0x68212c2262ffe1f5 0xef4008c00fffc7fe 0xf7a0046007ffe3ff

def z993 : W := mkw 0xd040100440ba81e0 0x68200802205d40f0 0x24000000001e01e0 0x12000000000f00f0

def z994 : W := mkw 0xd040100440fffdfc 0xe8200802207ffefe 0xff40000000fffffe 0x7fa00000007fffff

def z995 : W := mkw 0x3389f2d130499600 0x19c4f9689824cb00 0x0801f0c030018601 0x0400f8601800c300

def z996 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0xffffffc3ffffffff 0xffffffe1ffffffff

def z997 : W := mkw 0x06bda53b38000000 0x035ed29d9c000000 0x00bff73ff0000001 0x005ffb9ff8000000

def z998 : W := mkw 0x0d024fc88f046008 0x868127e447823004 0x00000fc00f000000 0x800007e007800000

def z999 : W := mkw 0xb3c9f2d131499662 0x59e4f96898a4cb31 0x0d01f0c033018667 0x8680f8601980c333

def z1000 : W := mkw 0x44360c26c4b66188 0xa21b0613625b30c4 0xf0fe0f3fc0fe7980 0x787f079fe07f3cc0

def z1001 : W := mkw 0x44025d4ccdbeebba 0xa2012ea666df75dd 0xff400fc00ffffffe 0xffa007e007ffffff

def z1002 : W := mkw 0x25bfcfea8c047e18 0x92dfe7f546023f0c 0x1abfffffcc007e18 0x0d5fffffe6003f0c

def z1003 : W := mkw 0x407d303770fb81e0 0x203e981bb87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1004 : W := mkw 0x4034012e48b20990 0x201a0097245904c8 0xf0fe073fc0fe3980 0x787f039fe07f1cc0

def z1005 : W := mkw 0x02bda03330000000 0x015ed01998000000 0x84fff03ff00181e1 0x427ff81ff800c0f0

def z1006 : W := mkw 0x02bfe87330000000 0x015ff43998000000 0x00bff8fff0000001 0x005ffc7ff8000000

def z1007 : W := mkw 0x0fb6ed7bbf000000 0x07db76bddf800000 0x00beff3fff000001 0x805f7f9fff800000

def z1008 : W := mkw 0x447f0eb2e6d774cc 0xa23f8759736bba66 0x2d0700c3f31f8667 0x96838061f98fc333

def z1009 : W := mkw 0xb3dfded020ddf640 0x59efef68106efb20 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1010 : W := mkw 0x3b89f2d133499622 0x1dc4f96899a4cb11 0x0d01f0c033018667 0x8680f8601980c333

def z1011 : W := mkw 0x359fdec084ddf608 0x9acfef60426efb04 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1012 : W := mkw 0x02bfac3330000000 0x015fd61998000000 0x00bfff3ff0000001 0x005fff9ff8000000

def z1013 : W := mkw 0xdffdb43770fb81e0 0x6ffeda1bb87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1014 : W := mkw 0x219fcec000947600 0x10cfe760004a3b00 0xf8dfffc000fe7e00 0x7c6fffe0007f3f00

def z1015 : W := mkw 0x92c9b29132499464 0x4964d9489924ca32 0x0401f00030018061 0x0200f8001800c030

def z1016 : W := mkw 0xd2e9b037706b81e0 0x6974d81bb835c0f0 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z1017 : W := mkw 0x0000010c48220990 0x00000086241104c8 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1018 : W := mkw 0x02b4a02310000000 0x015a501188000000 0x00bef03fc0000000 0x005f781fe0000000

def z1019 : W := mkw 0x02bda03330900000 0x015ed01998480000 0xe0fff03ff0fe0001 0x707ff81ff87f0000

def z1020 : W := mkw 0x4420012eccb66998 0xa2100097665b34cc 0xf2f80f3fccfe7998 0x797c079fe67f3ccc

def z1021 : W := mkw 0x319fdc4000dde200 0x18cfee20006ef100 0xf0dfff0000fff800 0x786fff80007ffc00

def z1022 : W := mkw 0x0fb6effbbf000000 0x07db77fddf800000 0x0026ffffff000001 0x80137fffff800000

def z1023 : W := mkw 0x0fbfefeb9d000000 0x07dff7f5ce800000 0x00bfffffcc000000 0x005fffffe6000000

def z1024 : W := mkw 0x001f5ec000ddf600 0x000faf60006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1025 : W := mkw 0x319f9e8000ddf400 0x18cfcf40006efa00 0xf0dfff0000fff800 0x786fff80007ffc00

def z1026 : W := mkw 0x00027841d50a80a0 0x00013c20ea854050 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z1027 : W := mkw 0x0fbda7bb3a000000 0x07ded3dd9d000000 0x001ef73fc0000000 0x000f7b9fe0000000

def z1028 : W := mkw 0x0bc9839c2a611d54 0x05e4c1ce15308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z1029 : W := mkw 0x4434012eccb20998 0xa21a0097665904cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1030 : W := mkw 0x0000714d19288b32 0x000038a68c944599 0xdff9fffc3fe1ffff 0xeffcfffe1ff0ffff

def z1031 : W := mkw 0x319fcec000d57400 0x18cfe760006aba00 0xf0dfffc000fe7800 0x786fffe0007f3c00

def z1032 : W := mkw 0x44360d2eccb66180 0x221b0697665b30c0 0xf0fe0f3fccfe7980 0x787f079fe67f3cc0

def z1033 : W := mkw 0x210b5ec0004df600 0x1085af600026fb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1034 : W := mkw 0x4420212fdd220998 0xa2101097ee9104cc 0x0220003fff000199 0x8110001fff8000cc

def z1035 : W := mkw 0xc4760d2eccb669f8 0xe23b0697665b34fc 0xf6fe0f3fccfe79f8 0x7b7f079fe67f3cfc

def z1036 : W := mkw 0x00425bcccf6fdffe 0x00212de667b7efff 0xff400fc00ffffffe 0xffa007e007ffffff

def z1037 : W := mkw 0x0fb6ed6b9d000000 0x07db76b5ce800000 0x0026f03fcc000000 0x0013781fe6000000

def z1038 : W := mkw 0x00343023500a80a0 0x001a1811a8054050 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z1039 : W := mkw 0x4434052e48b22990 0xa21a0297245914c8 0x701e073fc0fe3800 0x380f039fe07f1c00

def z1040 : W := mkw 0xd3fdb6b770fb81e0 0x69fedb5bb87dc0f0 0xe4fff73ff0ff81e1 0x727ffb9ff87fc0f0

def z1041 : W := mkw 0xc260213fff2209fe 0x6130109fff9104ff 0x0720003fff0001ff 0x8390001fff8000ff

def z1042 : W := mkw 0x0fffeffbbf411444 0x07fff7fddfa08a22 0x8fffffffff01c7ff 0xc7ffffffff80e3ff

def z1043 : W := mkw 0x7000100440ffffba 0xb8000802207fffdd 0xff40000000fffffe 0x7fa00000007fffff

def z1044 : W := mkw 0x35bfdee284ddf600 0x1adfef71426efb00 0xf8dfffc3c0fffe00 0x7c6fffe1e07fff00

def z1045 : W := mkw 0xd260303770fb81e0 0x6930181bb87dc0f0 0xe4e7f03ff0ff81e1 0x7273f81ff87fc0f0

def z1046 : W := mkw 0x65364d6eccb66b98 0xb29b26b7665b35cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1047 : W := mkw 0x2fbfeffbbf947600 0x17dff7fddfca3b00 0xf8fffffffffe7e01 0xfc7fffffffff3f00

def z1048 : W := mkw 0x02bde07331000000 0x015ef03998800000 0x00bff0fff3000001 0x805ff87ff9800000

def z1049 : W := mkw 0x01bfcee200000000 0x00dfe77100000000 0x00bfffffc0000000 0x005fffffe0000000

def z1050 : W := mkw 0x05024fc88c046818 0x828127e44602340c 0x12000fc00c007818 0x090007e006003c0c

def z1051 : W := mkw 0x0bbde07331000000 0x05def03998800000 0x00bff03ff0000001 0x005ff81ff8000000

def z1052 : W := mkw 0x06bda13bbc000000 0x035ed09dde000000 0x00bff03ffc000001 0x005ff81ffe000000

def z1053 : W := mkw 0xf1425ec440fff7e0 0x78a12f62207ffbf0 0xfc400fc000ffffe0 0x7e2007e0007ffff0

def z1054 : W := mkw 0x319fdec0009ce200 0x18cfef60004e7100 0xf0dfffc000fe7800 0x786fffe0007f3c00

def z1055 : W := mkw 0xd4421d0cccffe9f8 0xea210e86667ff4fc 0xf6400f000cfff9f8 0x7b200780067ffcfc

def z1056 : W := mkw 0x0fbfeffbbf00000a 0x07dff7fddf800005 0x03bfffffff00001f 0x81dfffffff80000f

def z1057 : W := mkw 0x319d968000d9b400 0x18cecb40006cda00 0x701ef70000fe3800 0x380f7b80007f1c00

def z1058 : W := mkw 0x0fb6ed6b9d000000 0x07db76b5ce800000 0x00bfffffff000001 0x805fffffff800000

def z1059 : W := mkw 0x019fdec0009ce200 0x00cfef60004e7100 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1060 : W := mkw 0x02bfa833b4000000 0x015fd419da000000 0x00bff83ffc000001 0x005ffc1ffe000000

def z1061 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe4fff8ffffff81e1 0xf27ffc7fffffc0f0

def z1062 : W := mkw 0x0042595c2a2ccb54 0x00212cae151665aa 0xafe7f8fc3f1fc7ff 0xd7f3fc7e1f8fe3ff

def z1063 : W := mkw 0x0fbfeffbbf046008 0x87dff7fddf823004 0x00bfffffff000001 0x805fffffff800000

def z1064 : W := mkw 0xb3c9f2d132499664 0x59e4f9689924cb32 0x0d01f0c033018667 0x8680f8601980c333

def z1065 : W := mkw 0x0fbfeffbbf000814 0x07dff7fddf80040a 0x03bfffffff00001f 0x81dfffffff80000f

def z1066 : W := mkw 0x109fdac000ddd600 0x084fed60006eeb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1067 : W := mkw 0x00024bc88f04420a 0x000125e447822105 0x0b000fc00f00461e 0x858007e00780230f

def z1068 : W := mkw 0x00026841d5064088 0x00013420ea832044 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z1069 : W := mkw 0x004b0a90e64754cc 0x002585487323aa66 0xafe708c3ff1fc7ff 0xd7f38461ff8fe3ff

def z1070 : W := mkw 0x0fb6ec6395000000 0x07db7631ca800000 0x00bef03fc0000000 0x005f781fe0000000

def z1071 : W := mkw 0x000269499d000000 0x000134a4ce800000 0x00bfffffff000001 0x805fffffff800000

def z1072 : W := mkw 0xd2fda03770f301c0 0x697ed01bb87980e0 0xe0fff03ff0fe0181 0x707ff81ff87f00c0

def z1073 : W := mkw 0x0fbfeffbbf046000 0x07dff7fddf823000 0x10bfffffff007801 0x885fffffff803c00

def z1074 : W := mkw 0x02bfe873b5000000 0x015ff439da800000 0x00bff03ff0000001 0x005ff81ff8000000

def z1075 : W := mkw 0x92fda03330410040 0x497ed01998208020 0x00bff03ff0000001 0x005ff81ff8000000

def z1076 : W := mkw 0xd2fdb03770fb9df4 0x697ed81bb87dcefa 0xfffff8ffffffffff 0xfffffc7fffffffff

def z1077 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xf4ffff3ff0fff9e1 0x7a7fff9ff87ffcf0

def z1078 : W := mkw 0x00401004406b81e0 0x002008022035c0f0 0xe440000000ff81e0 0x72200000007fc0f0

def z1079 : W := mkw 0x109d940000d9a000 0x084eca00006cd000 0xf0dff70000ffb800 0x786ffb80007fdc00

def z1080 : W := mkw 0x2d024fc88f047e14 0x168127e447823f0a 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1081 : W := mkw 0x12bdb03330988000 0x095ed819984c4000 0x20bff03ff01e0001 0x105ff81ff80f0000

def z1082 : W := mkw 0x109d900000d98000 0x084ec800006cc000 0xf0dfff0000fff800 0x786fff80007ffc00

def z1083 : W := mkw 0x02bda03330000000 0x015ed01998000000 0x8ffff8ffff01c7ff 0xc7fffc7fff80e3ff

def z1084 : W := mkw 0x4034302750ba81a0 0x201a1813a85d40d0 0xe0fef03fc0fe0180 0x707f781fe07f00c0

def z1085 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xf0deff0000fe7800 0x786f7f80007f3c00

def z1086 : W := mkw 0x04020d0ccc266998 0x82010686661334cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1087 : W := mkw 0x3fbfdee200ddf600 0x1fdfef71006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1088 : W := mkw 0x0d024fc88f047c1c 0x868127e447823e0e 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1089 : W := mkw 0x319d968000d9b400 0x18cecb40006cda00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1090 : W := mkw 0xd2b4b02750ba81a0 0x695a5813a85d40d0 0x601ef03fc0fe0000 0x300f781fe07f0000

def z1091 : W := mkw 0x03bfec7330000000 0x01dff63998000000 0x00bff03ff0000001 0x005ff81ff8000000

def z1092 : W := mkw 0xd040100440fb9df4 0x68200802207dcefa 0xf440000000ffb9e0 0x7a200000007fdcf0

def z1093 : W := mkw 0x02fda03330410040 0x017ed01998208020 0x04bff03ff0018061 0x025ff81ff800c030

def z1094 : W := mkw 0x0fbfeffbbf000818 0x87dff7fddf80040c 0x02bfffffff000019 0x815fffffff80000c

def z1095 : W := mkw 0xd2fdb03770fb89f8 0xe97ed81bb87dc4fc 0xe6fff03ff0ff81f9 0x737ff81ff87fc0fc

def z1096 : W := mkw 0x00401004402ecbfe 0x00200802201765ff 0xaf400000001fc7fe 0x57a00000000fe3ff

def z1097 : W := mkw 0x4460213fff2209fe 0xa230109fff9104ff 0x0720003fff0001ff 0x8390001fff8000ff

def z1098 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0x641ff03ff0ff8061 0x320ff81ff87fc030

def z1099 : W := mkw 0x0d024fc88f044200 0x068127e447822100 0x08000fc00f004600 0x840007e007802300

def z1100 : W := mkw 0x319fdec001ddf602 0x18cfef6000eefb01 0xf9dfffc003fffe06 0xfcefffe001ffff03

def z1101 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xfbfe0fffcffe7f9e 0xfdff07ffe7ff3fcf

def z1102 : W := mkw 0x00165c40009ce200 0x000b2e20004e7100 0xf0deff0000fe7800 0x786f7f80007f3c00

def z1103 : W := mkw 0xd2b4b02750ba81a0 0x695a5813a85d40d0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1104 : W := mkw 0x319fdec002ddf604 0x18cfef60016efb02 0xf9dfffc003fffe06 0xfcefffe001ffff03

def z1105 : W := mkw 0x000b6851b5000000 0x0005b428da800000 0x00bff8ffff000001 0x805ffc7fff800000

def z1106 : W := mkw 0x3fbfeffbbf902000 0x1fdff7fddfc81000 0x00bfffffff000001 0x805fffffff800000

def z1107 : W := mkw 0x3196dc40009ce200 0x18cb6e20004e7100 0x701ef70000fe3800 0x380f7b80007f1c00

def z1108 : W := mkw 0x0fbfeffbbf000810 0x07dff7fddf800408 0x12bfffffff007819 0x895fffffff803c0c

def z1109 : W := mkw 0x0049029420611540 0x0024814a10308aa0 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z1110 : W := mkw 0x4034002640b20180 0x201a0013205900c0 0xf0fe0f3fc0fe7980 0x787f079fe07f3cc0

def z1111 : W := mkw 0x043f6ffbbf000000 0x021fb7fddf800000 0x00bfffffff000001 0x805fffffff800000

def z1112 : W := mkw 0x02bda033b5000000 0x015ed019da800000 0x00bff03fff000001 0x805ff81fff800000

def z1113 : W := mkw 0x4c360d2ecfb66998 0xa61b069767db34cc 0xf2fe0f3fcffe7998 0xf97f079fe7ff3ccc

def z1114 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xfcffffc030ffffe1 0x7e7fffe0187ffff0

def z1115 : W := mkw 0xd2f4b03770ba81e0 0x697a581bb85d40f0 0x2006f03fc01e0000 0x1003781fe00f0000

def z1116 : W := mkw 0x4000100440ba81a0 0x20000802205d40d0 0xe440000000ff81e0 0x72200000007fc0f0

def z1117 : W := mkw 0x44360d2e48b66990 0xa21b0697245b34c8 0xf0fe0f3fc0fe7980 0x787f079fe07f3cc0

def z1118 : W := mkw 0x0040010c08611d54 0x0020008604308eaa 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z1119 : W := mkw 0xd2fdb03770ba81e0 0x697ed81bb85d40f0 0x24bff03ff01e01e1 0x125ff81ff80f00f0

def z1120 : W := mkw 0x92c9b29130499460 0x4964d9489824ca30 0x0c01f0c030018661 0x0600f8601800c330

def z1121 : W := mkw 0x07bfeffbbc000000 0x03dff7fdde000000 0x00bffffffc000001 0x005ffffffe000000

def z1122 : W := mkw 0x0dbfcfea8f000000 0x06dfe7f547800000 0x00bfffffcf000000 0x805fffffe7800000

def z1123 : W := mkw 0x02bda13b3a000000 0x015ed09d9d000000 0x00bff03fff000001 0x805ff81fff800000

def z1124 : W := mkw 0xb1dfdec000ddf660 0x58efef60006efb30 0xfcdfffc000fffe60 0x7e6fffe0007fff30

def z1125 : W := mkw 0x12bdb03370db80a0 0x095ed819b86dc050 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1126 : W := mkw 0xd2fdb2b770fb95e0 0x697ed95bb87dcaf0 0xf4fff73ff0ffb9e1 0x7a7ffb9ff87fdcf0

def z1127 : W := mkw 0x019fcec000d57400 0x00cfe760006aba00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1128 : W := mkw 0xd2f4b03770ba81e0 0x697a581bb85d40f0 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z1129 : W := mkw 0x0ba9e2f333000000 0x05d4f17999800000 0x0021f0fff3000001 0x8010f87ff9800000

def z1130 : W := mkw 0x04360d2ecc264998 0x021b0697661324cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1131 : W := mkw 0x4fb6fc63d59ee2aa 0xa7db7e31eacf7155 0x2006f003c01e0000 0x10037801e00f0000

def z1132 : W := mkw 0x0fa9e3fbbf000000 0x07d4f1fddf800000 0x00b9ffffff000001 0x805cffffff800000

def z1133 : W := mkw 0x02226873b5000000 0x01113439da800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z1134 : W := mkw 0x10ddb01570fb81e0 0x086ed80ab87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1135 : W := mkw 0xf3fdb2b770fb95e0 0x79fed95bb87dcaf0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1136 : W := mkw 0x3196dc40009ce200 0x18cb6e20004e7100 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1137 : W := mkw 0x00025840000cc200 0x00012c2000066100 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1138 : W := mkw 0x50bdb02750fb81a0 0x285ed813a87dc0d0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1139 : W := mkw 0x44364d6eccb66b98 0xa21b26b7665b35cc 0xfafe0fffccfe7f98 0x7d7f07ffe67f3fcc

def z1140 : W := mkw 0xf040100440fb97e0 0x78200802207dcbf0 0xec40000000ff87e0 0x76200000007fc3f0

def z1141 : W := mkw 0xd040100440ffdffe 0x68200802207fefff 0xff40000000fffffe 0x7fa00000007fffff

def z1142 : W := mkw 0x05b6cd6a8c000000 0x02db66b546000000 0x00beff3fcc000000 0x005f7f9fe6000000

def z1143 : W := mkw 0x0bbde3fb3b000000 0x05def1fd9d800000 0x00bfffffff000001 0x805fffffff800000

def z1144 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xfddfffc033fffe67 0xfeefffe019ffff33

def z1145 : W := mkw 0x019fefd9bf000000 0x00cff7ecdf800000 0x00bfffffff000001 0x805fffffff800000

def z1146 : W := mkw 0xd040100440ffc3e0 0x68200802207fe1f0 0xec40000000ffc7e0 0x76200000007fe3f0

def z1147 : W := mkw 0xc0401004402a81e0 0x60200802201540f0 0xa4400000001f81e0 0x52200000000fc0f0

def z1148 : W := mkw 0x02bfe873b504420a 0x015ff439da822105 0x0bbff8ffff00461f 0x85dffc7fff80230f

def z1149 : W := mkw 0xd2f4b03770ba81e0 0x697a581bb85d40f0 0xe4fef03ff0fe01e1 0x727f781ff87f00f0

def z1150 : W := mkw 0x0ebfe97bbf000000 0x075ff4bddf800000 0x00bff8ffff000001 0x805ffc7fff800000

def z1151 : W := mkw 0x00027841d50ec2aa 0x00013c20ea876155 0x2f27f0c3ff1f87ff 0x9793f861ff8fc3ff

def z1152 : W := mkw 0xf3fdb6b770fbb5e0 0x79fedb5bb87ddaf0 0xfcfffffff0ffffe1 0x7e7ffffff87ffff0

def z1153 : W := mkw 0x4ffd87be2af13d54 0xa7fec3df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z1154 : W := mkw 0xd049301570fb81e0 0x6824980ab87dc0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1155 : W := mkw 0x0ebfad3bbf000000 0x075fd69ddf800000 0x00bfff3fff000001 0x805fff9fff800000

def z1156 : W := mkw 0x0fbfec73b5000000 0x07dff639da800000 0x00bff8ffff000001 0x805ffc7fff800000

def z1157 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0x60bff03ff0fe0001 0x305ff81ff87f0000

def z1158 : W := mkw 0x0196cc4000946000 0x00cb6620004a3000 0xf0deff0000fe7800 0x786f7f80007f3c00

def z1159 : W := mkw 0x50b4902640ba8180 0x285a4813205d40c0 0xe0fef03fc0fe0180 0x707f781fe07f00c0

def z1160 : W := mkw 0x000903982a411400 0x000481cc15208a00 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z1161 : W := mkw 0x44360d2eccb66b9a 0xa21b0697665b35cd 0xfbfe0f3fccfe7f9e 0x7dff079fe67f3fcf

def z1162 : W := mkw 0x0fbfeffbbf001404 0x07dff7fddf800a02 0x09bfffffff000607 0x84dfffffff800303

def z1163 : W := mkw 0x31025ec000ddf600 0x18812f60006efb00 0xf8c7ffc000fffe00 0x7c63ffe0007fff00

def z1164 : W := mkw 0x0042684595611d54 0x00213422cab08eaa 0xdfe7f8c3ffe1ffff 0xeff3fc61fff0ffff

def z1165 : W := mkw 0xd2fdb03770fb83e2 0x697ed81bb87dc1f1 0xedfff03ff0ff87e7 0x76fff81ff87fc3f3

def z1166 : W := mkw 0x31dfdec000ddf644 0x18efef60006efb22 0xfddfffc000fffe66 0x7eefffe0007fff33

def z1167 : W := mkw 0x02bda03330000000 0x015ed01998000000 0x001ef03fc0000000 0x000f781fe0000000

def z1168 : W := mkw 0x0fbfed7bbf000000 0x07dff6bddf800000 0x00bff03fff000001 0x805ff81fff800000

def z1169 : W := mkw 0x00026959bf000000 0x000134acdf800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z1170 : W := mkw 0x21024fc88f047e1e 0x108127e447823f0f 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1171 : W := mkw 0x10bd902200d98000 0x085ec811006cc000 0xe0fff03fc0ff8000 0x707ff81fe07fc000

def z1172 : W := mkw 0xd2fdb03770fb95e0 0x697ed81bb87dcaf0 0xfcfff03ff0ffffe1 0x7e7ff81ff87ffff0

def z1173 : W := mkw 0x0fb6efeb9f000000 0x07db77f5cf800000 0x00beffffcf000000 0x805f7fffe7800000

def z1174 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0x781effc000fe7e00 0x3c0f7fe0007f3f00

def z1175 : W := mkw 0x44760d2eccb669dc 0xa23b0697665b34ee 0xf7fe0f3fccfe79fe 0x7bff079fe67f3cff

def z1176 : W := mkw 0xf040100440ffe3e0 0x78200802207ff1f0 0xe440000000ff81e0 0x72200000007fc0f0

def z1177 : W := mkw 0x50fd903660fb81c0 0x287ec81b307dc0e0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1178 : W := mkw 0x02bfebfbbf000000 0x015ff5fddf800000 0x00bfffffff000001 0x805fffffff800000

def z1179 : W := mkw 0x319fdec084ddf608 0x18cfef60426efb04 0xfadfffc00cfffe18 0x7d6fffe0067fff0c

def z1180 : W := mkw 0xf040100440fff7ea 0x78200802207ffbf5 0xff40000000fffffe 0x7fa00000007fffff

def z1181 : W := mkw 0x3196dec000ddf600 0x18cb6f60006efb00 0xf846ffc000fffe00 0x7c237fe0007fff00

def z1182 : W := mkw 0x03bfeef3b5000000 0x01dff779da800000 0x00bfffffff000001 0x805fffffff800000

def z1183 : W := mkw 0x02bda2b332000000 0x015ed15999000000 0x00bff0fff3000001 0x805ff87ff9800000

def z1184 : W := mkw 0x4434052e48b22990 0xa21a0297245914c8 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1185 : W := mkw 0x0bbda2b332000000 0x05ded15999000000 0x00bff03ff0000001 0x005ff81ff8000000

def z1186 : W := mkw 0xd040100440ffe1e8 0xe8200802207ff0f4 0xe440000000ff81e0 0x72200000007fc0f0

def z1187 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe7fff03fffff81ff 0xf3fff81fffffc0ff

def z1188 : W := mkw 0xf040100440fffff4 0x78200802207ffffa 0xff40000000fffffe 0x7fa00000007fffff

def z1189 : W := mkw 0x31c9f2d133499666 0x18e4f96899a4cb33 0x0d01f0c033018667 0x8680f8601980c333

def z1190 : W := mkw 0xf040100440fbb5e0 0x78200802207ddaf0 0xf440000000ffb9e0 0x7a200000007fdcf0

def z1191 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x0027f0ffff000001 0x8013f87fff800000

def z1192 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf25e073fc0fe7998 0x792f039fe07f3ccc

def z1193 : W := mkw 0x04024fc88f047e1e 0x820127e447823f0f 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1194 : W := mkw 0x000b6bd9bf045e1e 0x0005b5ecdf822f0f 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z1195 : W := mkw 0x44360d2eccb22990 0xa21b0697665914c8 0xf0fe0f3fccfe3980 0x787f079fe67f1cc0

def z1196 : W := mkw 0xd040100440ffc1e8 0x68200802207fe0f4 0xe640000000ffc1f8 0x73200000007fe0fc

def z1197 : W := mkw 0x03bfeffb3a000000 0x01dff7fd9d000000 0x00bfffffff000001 0x805fffffff800000

def z1198 : W := mkw 0x109fdc4000dde200 0x084fee20006ef100 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1199 : W := mkw 0x0fbfeffbbf000022 0x07dff7fddf800011 0x05bfffffff000067 0x82dfffffff800033

def z1200 : W := mkw 0x109f9e8000ddf400 0x084fcf40006efa00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1201 : W := mkw 0x44360d2eccb20990 0x221b0697665904c8 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1202 : W := mkw 0x75b68d2eccb66998 0xbadb4697665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1203 : W := mkw 0x399fdec003ddf600 0x1ccfef6001eefb00 0xf8dfffc003fffe00 0xfc6fffe001ffff00

def z1204 : W := mkw 0x4034102640ba8180 0x201a0813205d40c0 0xe0fff03fc0ff8180 0x707ff81fe07fc0c0

def z1205 : W := mkw 0x5000100440fb8180 0x28000802207dc0c0 0xe040000000ff8180 0x70200000007fc0c0

def z1206 : W := mkw 0x319fdec084ddf600 0x18cfef60426efb00 0xf8ffffc3ccfffe00 0x7c7fffe1e67fff00

def z1207 : W := mkw 0xf3fd87be2af13d54 0x79fec3df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z1208 : W := mkw 0x0fbfeffbbf001400 0x07dff7fddf800a00 0x18bfffffff007e01 0x8c5fffffff803f00

def z1209 : W := mkw 0xdafdb03773fb81e0 0x6d7ed81bb9fdc0f0 0xe4fff03ff3ff81e1 0xf27ff81ff9ffc0f0

def z1210 : W := mkw 0x3fbfeffbbfd57400 0x1fdff7fddfeaba00 0xf0fffffffffe7801 0xf87fffffffff3c00

def z1211 : W := mkw 0x40360c26c4b66188 0x201b0613625b30c4 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1212 : W := mkw 0x0fb6ed6b9d000000 0x07db76b5ce800000 0x001ef73fc0000000 0x000f7b9fe0000000

def z1213 : W := mkw 0x40bd802640b20180 0x205ec013205900c0 0xe0fff03fc0fe0180 0x707ff81fe07f00c0

def z1214 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0x723e073fccfe3998 0x391f039fe67f1ccc

def z1215 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe0dff03fc0ff8000 0x706ff81fe07fc000

def z1216 : W := mkw 0xd0fd902640fb81e0 0x687ec813207dc0f0 0xe4fff03fc0ff81e0 0x727ff81fe07fc0f0

def z1217 : W := mkw 0x5000100440ffe998 0xa8000802207ff4cc 0xf240000000fff998 0x79200000007ffccc

def z1218 : W := mkw 0x4422092ecc264998 0xa2110497661324cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1219 : W := mkw 0x000923993a000000 0x000491cc9d000000 0x00bfffffff000001 0x805fffffff800000

def z1220 : W := mkw 0x0fbfeffbbf411400 0x07dff7fddfa08a00 0x50bfffffffe03801 0xa85ffffffff01c00

def z1221 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x84ffffffff0181e1 0xc27fffffff80c0f0

def z1222 : W := mkw 0x004b4854a565434a 0x0025a42a52b2a1a5 0xcff908fc3fe1c7ff 0xe7fc847e1ff0e3ff

def z1223 : W := mkw 0xf3bfdee200ddf600 0x79dfef71006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1224 : W := mkw 0x000249488d044a1a 0x000124a44682250d 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1225 : W := mkw 0x0c0249488f04420a 0x060124a447822105 0x0b0008c00f00461e 0x858004600780230f

def z1226 : W := mkw 0x92c9b015706b81e0 0x4964d80ab835c0f0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1227 : W := mkw 0x0fbfeffbbf002810 0x87dff7fddf801408 0x10bfffffff003801 0x885fffffff801c00

def z1228 : W := mkw 0x7000100440fff780 0x38000802207ffbc0 0xf840000000ffff80 0x7c200000007fffc0

def z1229 : W := mkw 0x44360d2e8cb46910 0xa21b0697465a3488 0xf0fe0f3fccfe7800 0x787f079fe67f3c00

def z1230 : W := mkw 0x0fbfeef3b7000000 0x07dff779db800000 0x00bff0fff3000001 0x805ff87ff9800000

def z1231 : W := mkw 0x02bda2b330411400 0x015ed15998208a00 0xd8fffffff0e1fe01 0x6c7ffffff870ff00

def z1232 : W := mkw 0x0fa0e17bbf000000 0x07d070bddf800000 0x0020f03fff000001 0x8010781fff800000

def z1233 : W := mkw 0xd2fdb2b772fb95e4 0x697ed95bb97dcaf2 0xfdfffffff3ffffe7 0xfefffffff9fffff3

def z1234 : W := mkw 0x4fbfeffbbf902000 0xa7dff7fddfc81000 0x00bfffffff000001 0x805fffffff800000

def z1235 : W := mkw 0x3b9fded022ddf600 0x1dcfef68116efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1236 : W := mkw 0x02a9a03330000000 0x0154d01998000000 0x0021f03ff0000001 0x0010f81ff8000000

def z1237 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf2ff0ffffffe7999 0xf97f87ffffff3ccc

def z1238 : W := mkw 0x309f9c0000ddf600 0x184fce00006efb00 0xf8dfff0000fffe00 0x7c6fff80007fff00

def z1239 : W := mkw 0x0d024fc88f04420a 0x068127e447822105 0x00000fc00f000000 0x800007e007800000

def z1240 : W := mkw 0x0e366d7bbf000000 0x071b36bddf800000 0x00bfffffff000001 0x805fffffff800000

def z1241 : W := mkw 0x4034012e48b66998 0xa01a0097245b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1242 : W := mkw 0x0009201130000000 0x0004900898000000 0x00bff03ff0000001 0x005ff81ff8000000

def z1243 : W := mkw 0x0fffeffbbf410040 0x07fff7fddfa08020 0x04bfffffff018061 0x825fffffff80c030

def z1244 : W := mkw 0x82fda03330000060 0x417ed01998000030 0x04bff03ff0000061 0x025ff81ff8000030

def z1245 : W := mkw 0xd2fdb03770fb9df4 0x697ed81bb87dcefa 0xf4fff03ff0ffb9e1 0x7a7ff81ff87fdcf0

def z1246 : W := mkw 0x0fbfeffbbfd57400 0x07dff7fddfeaba00 0xf8fffffffffffe01 0xfc7fffffffffff00

def z1247 : W := mkw 0xd2bdb03770ba81a0 0x695ed81bb85d40d0 0xe0fff03ff0fe0181 0x707ff81ff87f00c0

def z1248 : W := mkw 0x0fbfeffbbf047c1c 0x87dff7fddf823e0e 0x1bbfffffff007e1f 0x8ddfffffff803f0f

def z1249 : W := mkw 0x2fbfeffbbf457600 0x17dff7fddfa2bb00 0xd8ffffffffe1fe01 0xec7ffffffff0ff00

def z1250 : W := mkw 0xce60213fff2209f8 0xe730109fff9104fc 0x0620003fff0001f9 0x8310001fff8000fc

def z1251 : W := mkw 0xd2f4902640fb81e0 0x697a4813207dc0f0 0xe440000000ff81e0 0x72200000007fc0f0

def z1252 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf7fe0f3ffffe79ff 0xfbff079fffff3cff

def z1253 : W := mkw 0x4036092eccb64998 0x201b0497665b24cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1254 : W := mkw 0x3196dc4000ddf600 0x18cb6e20006efb00 0xf8deff0000fffe00 0x7c6f7f80007fff00

def z1255 : W := mkw 0xd054100440fb81e0 0x682a0802207dc0f0 0xe4de000000ff81e0 0x726f0000007fc0f0

def z1256 : W := mkw 0x31dfded022ddf644 0x18efef68116efb22 0xffffffc03fffffff 0xffffffe01fffffff

def z1257 : W := mkw 0x7000100440beeb98 0xb8000802205f75cc 0xf240000000fe7998 0x79200000007f3ccc

def z1258 : W := mkw 0x0fbfeffbbf044200 0x07dff7fddf822100 0x08bfffffff004601 0x845fffffff802300

def z1259 : W := mkw 0xd2fdb03730f98140 0x697ed81b987cc0a0 0xe0fff03ff0ff8001 0x707ff81ff87fc000

def z1260 : W := mkw 0x0000210ddd2209ba 0x00001086ee9104dd 0x0720003fff0001ff 0x8390001fff8000ff

def z1261 : W := mkw 0xf2fdb03770fb97e0 0x797ed81bb87dcbf0 0xecfff03ff0ff87e1 0x767ff81ff87fc3f0

def z1262 : W := mkw 0x000249488f044a1e 0x000124a44782250f 0x0b0008c00f00461e 0x858004600780230f

def z1263 : W := mkw 0x44364d6ecdb66b9a 0xa21b26b766db35cd 0xffff0fffffffffff 0xffff87ffffffffff

def z1264 : W := mkw 0x319d968000ddf600 0x18cecb40006efb00 0xf8dff70000fffe00 0x7c6ffb80007fff00

def z1265 : W := mkw 0xc620212fdc2209b8 0xe3101097ee1104dc 0x0220003fcc000198 0x0110001fe60000cc

def z1266 : W := mkw 0x45b6cd6eccb66998 0xa2db66b7665b34cc 0xf2feff3fccfe7998 0x797f7f9fe67f3ccc

def z1267 : W := mkw 0x92fdb033704b80e0 0x497ed819b825c070 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z1268 : W := mkw 0x0fbfeffbbf001c14 0x07dff7fddf800e0a 0x10bfffffff003801 0x885fffffff801c00

def z1269 : W := mkw 0x00160d0cccb66998 0x000b0686665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1270 : W := mkw 0x02bda03330410000 0x015ed01998208000 0xc0fff03ff0e18001 0x607ff81ff870c000

def z1271 : W := mkw 0x0fbfeffbbf411400 0x07dff7fddfa08a00 0xdfffffffffe1ffff 0xeffffffffff0ffff

def z1272 : W := mkw 0x00093011700a80a0 0x00049808b8054050 0xa4fff03ff01f81e1 0x527ff81ff80fc0f0

def z1273 : W := mkw 0x2fbfeffbbf003400 0x17dff7fddf801a00 0x10bfffffff003801 0x885fffffff801c00

def z1274 : W := mkw 0x0fffeffbbf411444 0x07fff7fddfa08a22 0xddffffffffe1fe67 0xeefffffffff0ff33

def z1275 : W := mkw 0x119fdec000d99400 0x08cfef60006cca00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1276 : W := mkw 0x2d024fc88f04760a 0x168127e447823b05 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1277 : W := mkw 0xd6fd87be2af13d54 0xeb7ec3df15789eaa 0x5018073c00e03800 0x280c039e00701c00

def z1278 : W := mkw 0x02bfac3330946000 0x015fd619984a3000 0xf0ffff3ff0fe7801 0x787fff9ff87f3c00

def z1279 : W := mkw 0x0009128000499400 0x000489400024ca00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1280 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xf8ffffc03ffffe01 0xfc7fffe01fffff00

def z1281 : W := mkw 0x02bda03370020080 0x015ed019b8010040 0xa0fff03ff01e0181 0x507ff81ff80f00c0

def z1282 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xedfff0fff3ff87e7 0xf6fff87ff9ffc3f3

def z1283 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0x721e0f3fccfe7818 0x390f079fe67f3c0c

def z1284 : W := mkw 0xd2b4b023509a80a0 0x695a5811a84d4050 0x20bef03fc01e0000 0x105f781fe00f0000

def z1285 : W := mkw 0x000913986a0ec2aa 0x000489cc35076155 0xaff90ffc3f1fc7ff 0xd7fc87fe1f8fe3ff

def z1286 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xf85ef70000fffe00 0x7c2f7b80007fff00

def z1287 : W := mkw 0x3196dec0009cf600 0x18cb6f60004e7b00 0xf8deffc000fe7e00 0x7c6f7fe0007f3f00

def z1288 : W := mkw 0x0e60213fff2209fe 0x0730109fff9104ff 0x0720003fff0001ff 0x8390001fff8000ff

def z1289 : W := mkw 0x0fbfeffbbf900000 0x07dff7fddfc80000 0xe0fffffffffe0001 0xf07fffffffff0000

def z1290 : W := mkw 0x0d0b6fd9bf000000 0x0685b7ecdf800000 0x00bfffffff000001 0x805fffffff800000

def z1291 : W := mkw 0x42fda03770f301c0 0x217ed01bb87980e0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1292 : W := mkw 0xd2c9901460fb81e0 0x6964c80a307dc0f0 0xe440000000ff81e0 0x72200000007fc0f0

def z1293 : W := mkw 0x319fdec085ddf60a 0x18cfef6042eefb05 0xffffffc03fffffff 0xffffffe01fffffff

def z1294 : W := mkw 0xd2fdb03370db80e0 0x697ed819b86dc070 0x24bff03ff01f8061 0x125ff81ff80fc030

def z1295 : W := mkw 0x319fdec000ddf600 0x18cfef60006efb00 0xffdfffc000fffffe 0x7fefffe0007fffff

def z1296 : W := mkw 0x04024d488d046818 0x820126a44682340c 0x12000fc00f007818 0x890007e007803c0c

def z1297 : W := mkw 0x05bfcffaae000000 0x02dfe7fd57000000 0x00bfffffff000001 0x805fffffff800000

def z1298 : W := mkw 0x44360d2ecdb6699a 0xa21b069766db34cd 0xf3fe0f3fcffe799e 0xf9ff079fe7ff3ccf

def z1299 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xfffe0f3fccfffffe 0x7fff079fe67fffff

def z1300 : W := mkw 0x3189d2c000ddf600 0x18c4e960006efb00 0xf8d9ffc000fffe00 0x7c6cffe0007fff00

def z1301 : W := mkw 0x0fbfec73b5000000 0x07dff639da800000 0x001ef03fc0000000 0x000f781fe0000000

def z1302 : W := mkw 0x0d024d488d046818 0x868126a44682340c 0x12000f000c007818 0x0900078006003c0c

def z1303 : W := mkw 0x04bf8d2a8c000000 0x025fc69546000000 0x00bfff3fcc000000 0x005fff9fe6000000

def z1304 : W := mkw 0xd2bda03330900000 0x695ed01998480000 0x00bff03ff0000001 0x005ff81ff8000000

def z1305 : W := mkw 0xd049101460fb81e0 0x6824880a307dc0f0 0xe441000030ff81e1 0x72208000187fc0f0

def z1306 : W := mkw 0xd049129462fb95e4 0x6824894a317dcaf2 0xed4100c033ff87e7 0xf6a0806019ffc3f3

def z1307 : W := mkw 0x25024fc88c047600 0x128127e446023b00 0x18000fc00c007e00 0x0c0007e006003f00

def z1308 : W := mkw 0xd2fdb03770fb95e4 0x697ed81bb87dcaf2 0xedfff03ff0ff87e7 0x76fff81ff87fc3f3

def z1309 : W := mkw 0x00092281d54314aa 0x00049140eaa18a55 0xdff90fc3ffe1ffff 0xeffc87e1fff0ffff

def z1310 : W := mkw 0x4e60213fff2209dc 0xa730109fff9104ee 0x0720003fff0001ff 0x8390001fff8000ff

def z1311 : W := mkw 0x0fbfeffbbf001c14 0x07dff7fddf800e0a 0x9fffffffff01ffff 0xcfffffffff80ffff

def z1312 : W := mkw 0x0e2b6bfbbf000000 0x0715b5fddf800000 0x00bfffffff000001 0x805fffffff800000

def z1313 : W := mkw 0x318bdac0004dd600 0x18c5ed600026eb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1314 : W := mkw 0x00003005502a81a0 0x00001802a81540d0 0xe4fff03ff0ff81e1 0x727ff81ff87fc0f0

def z1315 : W := mkw 0xc660213f782209f0 0xe330109fbc1104f8 0x0420003ff00001e1 0x0210001ff80000f0

def z1316 : W := mkw 0x2fbfeffbbf046200 0x17dff7fddf823100 0x00bfffffff000001 0x805fffffff800000

def z1317 : W := mkw 0xd2fdb03770fb81e0 0x697ed81bb87dc0f0 0xe6fff83ffcffc1f9 0x737ffc1ffe7fe0fc

def z1318 : W := mkw 0x4000100440beebba 0xa0000802205f75dd 0xf240000000fe7998 0x79200000007f3ccc

def z1319 : W := mkw 0x3d9fdec085ddf600 0x1ecfef6042eefb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1320 : W := mkw 0x319fdec000d9b400 0x18cfef60006cda00 0xf0dfffc000ffb800 0x786fffe0007fdc00

def z1321 : W := mkw 0x21165ec0009cf600 0x108b2f60004e7b00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1322 : W := mkw 0xd040100440ffe1e0 0x68200802207ff0f0 0xf440000000fff9e0 0x7a200000007ffcf0

def z1323 : W := mkw 0xd0dd900440fb81e0 0x686ec802207dc0f0 0xe458000000ff81e0 0x722c0000007fc0f0

def z1324 : W := mkw 0x00007041510a82a2 0x00003820a8854151 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z1325 : W := mkw 0xbbc9f2d133499660 0x5de4f96899a4cb30 0x0c01f0c033018661 0x8600f8601980c330

def z1326 : W := mkw 0xc0401004402ec3ea 0x60200802201761f5 0xaf400000001fc7fe 0x57a00000000fe3ff

def z1327 : W := mkw 0x9fffeffbbf410040 0x4ffff7fddfa08020 0x00bfffffff000001 0x805fffffff800000

def z1328 : W := mkw 0x02bda13b38000000 0x015ed09d9c000000 0x00bfff3ffc000001 0x005fff9ffe000000

def z1329 : W := mkw 0x0fb6ed7bbf000000 0x07db76bddf800000 0x00a7f8ffff000001 0x8053fc7fff800000

def z1330 : W := mkw 0x4434052eccb22998 0xa21a0297665914cc 0xf2fe073fccfe3998 0x797f039fe67f1ccc

def z1331 : W := mkw 0x0d024fc88f045e1e 0x068127e447822f0f 0x1b000fc00f007e1e 0x8d8007e007803f0f

def z1332 : W := mkw 0x0e22697bbf000000 0x071134bddf800000 0x0026f03fff000001 0x8013781fff800000

def z1333 : W := mkw 0x4002090cccb66998 0xa0010486665b34cc 0xf2fe0f3fccfe7998 0x797f079fe67f3ccc

def z1334 : W := mkw 0x4434052e48b66998 0xa21a0297245b34cc 0xf2fe073fc0fe7998 0x797f039fe07f3ccc

def z1335 : W := mkw 0x0fbfeffbbf000000 0x07dff7fddf800000 0x82ffffffff004199 0xc17fffffff8020cc

def z1336 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf0de0f3fc0fe7800 0x786f079fe07f3c00

def z1337 : W := mkw 0x75bfdee200ddf600 0xbadfef71006efb00 0xf8dfffc000fffe00 0x7c6fffe0007fff00

def z1338 : W := mkw 0xd040100440ffc3ea 0x68200802207fe1f5 0xe440000000ff81e0 0x72200000007fc0f0

def z1339 : W := mkw 0x3fbfeffbbf411400 0x1fdff7fddfa08a00 0x00bfffffff000001 0x805fffffff800000

def z1340 : W := mkw 0x44360d2eccb66998 0xa21b0697665b34cc 0xf0fe073fc0fe3980 0x787f039fe07f1cc0

def z1341 : W := mkw 0x00003001500ec2aa 0x00001800a8076155 0xafe7f8c3ff1fc7ff 0xd7f3fc61ff8fe3ff

def z1342 : W := mkw 0xd040100440fb81e0 0x68200802207dc0f0 0xefe108c03fffc7ff 0xf7f084601fffe3ff

def z1343 : W := mkw 0xc2603037702a81e0 0x6130181bb81540f0 0x2426f03ff01e01e1 0x1213781ff80f00f0

def z1344 : W := mkw 0xf1dd968440fbb5e0 0x78eecb42207ddaf0 0xf458070000ffb9e0 0x7a2c0380007fdcf0

def z1345 : W := mkw 0xf040100440fffff8 0xf8200802207ffffc 0xfe40000000fffff8 0x7f200000007ffffc

def z1346 : W := mkw 0x4000100440beeb98 0xa0000802205f75cc 0xfa40000000ffff98 0x7d200000007fffcc

def z1347 : W := mkw 0x02203033700a80a0 0x01101819b8054050 0xa4e7f03ff01f81e1 0x5273f81ff80fc0f0

def z1348 : W := mkw 0x319fded022ddf600 0x18cfef68116efb00 0xf8dfffc033fffe01 0xfc6fffe019ffff00

def z1349 : W := mkw 0xd040100440fb89f8 0xe8200802207dc4fc 0xe640000000ff81f8 0x73200000007fc0fc

def z1350 : W := mkw 0x0000038c0a201d14 0x000001c605100e8a 0xdff90ffc3fe1ffff 0xeffc87fe1ff0ffff

def z1351 : W := mkw 0xd049128440fb95e0 0x68248942207dcaf0 0xfcd90fc000ffffe0 0x7e6c87e0007ffff0

def z1352 : W := mkw 0x06b6ad2b9c000000 0x035b5695ce000000 0x00beff3fcc000000 0x005f7f9fe6000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z8,z4,z5,z6]),(0,[z1,z2,z9,z10,z4,z5,z6]),(1,[z1,z2,z10,z4,z5,z11])],[(0,[z2,z10,z4,z5,z12,z6,z13]),(0,[z1,z2,z10,z4,z14,z5,z6]),(1,[z1,z2,z10,z4,z5,z15]),(0,[z1,z2,z16,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z17,z6]),(0,[z1,z2,z10,z18,z4,z5,z6]),(0,[z1,z2,z19,z4,z20,z5,z6]),(0,[z1,z21,z2,z10,z22,z5,z6]),(0,[z1,z2,z23,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z24,z6]),(1,[z1,z2,z8,z25,z4,z5]),(0,[z1,z2,z4,z26,z5,z27,z6]),(0,[z1,z2,z10,z4,z5,z28,z6])],[(0,[z29,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z30,z10,z4,z5,z6])],[(0,[z0,z1,z2,z31,z4,z5,z6]),(0,[z32,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z33,z4,z5,z6]),(0,[z34,z1,z2,z10,z4,z5,z6])],[(0,[z35,z1,z2,z36,z4,z5,z6]),(0,[z1,z2,z10,z37,z4,z5,z6]),(0,[z1,z38,z2,z10,z4,z5,z39]),(0,[z1,z2,z10,z4,z5,z40,z41]),(0,[z1,z2,z8,z10,z4,z42,z5]),(0,[z1,z2,z43,z10,z4,z5,z6])],[(1,[z1,z2,z10,z4,z44,z6]),(0,[z1,z2,z10,z4,z5,z45,z6]),(0,[z1,z2,z46,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z47,z5,z6]),(0,[z48,z1,z2,z8,z4,z5,z6]),(0,[z1,z19,z10,z49,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z27,z6])]],
   [[(0,[z50,z1,z2,z10,z4,z5,z6]),(0,[z1,z51,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z4,z5,z27,z6]),(0,[z1,z2,z10,z52,z4,z42,z6])],[(0,[z1,z2,z53,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z54,z6]),(0,[z55,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z56,z6]),(0,[z1,z2,z10,z57,z4,z5,z6]),(0,[z1,z2,z58,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z5,z6]),(1,[z59,z1,z2,z8,z4,z5]),(0,[z1,z2,z10,z4,z60,z5,z6]),(0,[z1,z2,z10,z52,z26,z5,z6])],[(1,[z1,z2,z10,z4,z5,z61]),(0,[z59,z1,z2,z62,z10,z4,z5]),(0,[z63,z1,z2,z4,z5,z27,z6]),(0,[z1,z2,z10,z4,z5,z64,z6])],[(0,[z1,z2,z10,z65,z4,z5,z6]),(0,[z1,z66,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z67,z6]),(0,[z1,z68,z2,z10,z4,z5,z6]),(0,[z1,z2,z69,z10,z4,z5,z6])],[(0,[z70,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z71,z10,z4,z5,z6]),(0,[z1,z2,z72,z10,z4,z5,z6]),(0,[z1,z73,z2,z19,z4,z5,z6]),(0,[z1,z2,z10,z74,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z75,z6])],[(0,[z76,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z77,z5,z6]),(0,[z78,z1,z7,z2,z10,z4,z6]),(0,[z1,z2,z4,z5,z79,z6,z13]),(0,[z1,z2,z10,z80,z4,z5,z6])]],
   [[(0,[z1,z2,z81,z10,z4,z5,z6]),(0,[z1,z82,z2,z10,z4,z5,z6]),(0,[z83,z1,z2,z10,z4,z5,z6]),(0,[z84,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z85,z10,z4,z5,z6])],[(0,[z1,z86,z2,z87,z4,z5,z6])],[(0,[z88,z1,z89,z2,z10,z5,z6]),(0,[z59,z1,z2,z8,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z90,z91]),(0,[z1,z2,z92,z10,z4,z93,z6]),(0,[z1,z2,z8,z4,z5,z90,z6])],[(0,[z88,z1,z21,z2,z10,z5,z6]),(0,[z1,z2,z10,z4,z94,z5,z6]),(0,[z1,z95,z2,z10,z4,z5,z6]),(1,[z1,z2,z10,z96,z4,z5]),(0,[z1,z2,z10,z4,z5,z6,z97])],[(0,[z2,z98,z10,z99,z4,z5,z6]),(0,[z1,z2,z100,z10,z4,z5,z6]),(0,[z1,z2,z101,z10,z4,z5,z6]),(0,[z1,z2,z19,z10,z4,z5,z6]),(0,[z1,z2,z10,z49,z4,z5,z6]),(1,[z1,z2,z10,z4,z102,z6])],[(0,[z0,z1,z103,z2,z10,z4,z5]),(0,[z1,z104,z2,z10,z4,z5,z105]),(0,[z1,z10,z106,z4,z22,z5,z6]),(0,[z1,z2,z8,z4,z5,z107,z6]),(0,[z1,z2,z10,z4,z5,z108,z6]),(1,[z1,z2,z10,z109,z4,z5])],[(0,[z110,z1,z2,z10,z4,z5,z6]),(1,[z1,z111,z2,z10,z5,z6]),(0,[z1,z2,z112,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z113,z6]),(0,[z1,z2,z10,z4,z5,z114,z6])],[(0,[z1,z2,z10,z4,z115,z5,z6]),(1,[z1,z2,z10,z116,z5,z6]),(0,[z1,z2,z8,z4,z5,z40,z6]),(0,[z1,z2,z117,z8,z4,z5,z6]),(0,[z1,z2,z4,z42,z5,z27,z6]),(1,[z1,z21,z2,z10,z118,z6]),(0,[z1,z2,z10,z4,z5,z119,z6])]],
   [[(0,[z120,z1,z2,z10,z4,z5,z6]),(1,[z1,z10,z4,z5,z121,z6]),(0,[z1,z2,z10,z4,z5,z105,z6]),(0,[z1,z2,z122,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z102,z6,z91]),(0,[z1,z2,z10,z4,z5,z6,z123]),(0,[z1,z2,z10,z4,z5,z124,z6])],[(0,[z1,z2,z10,z125,z4,z5,z6]),(0,[z1,z2,z10,z126,z5,z90,z6])],[(0,[z127,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z128,z4,z5,z129]),(0,[z78,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z62,z10,z4,z5,z40]),(0,[z1,z2,z4,z5,z130,z27,z6]),(0,[z131,z1,z2,z10,z4,z5,z6])],[(1,[z1,z132,z2,z4,z5,z6]),(1,[z1,z2,z8,z4,z5,z40]),(0,[z1,z2,z10,z4,z5,z133,z6]),(0,[z1,z2,z10,z4,z5,z130,z6])],[(0,[z134,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z99,z49,z4,z5,z6]),(0,[z1,z2,z8,z10,z4,z5,z91]),(0,[z1,z2,z10,z4,z5,z44,z6]),(0,[z135,z1,z2,z10,z4,z5,z6]),(0,[z136,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z10,z137,z4,z5]),(0,[z1,z2,z10,z138,z4,z5,z6])],[(0,[z139,z1,z2,z87,z10,z4,z6]),(0,[z1,z2,z10,z96,z4,z60,z5])],[(0,[z1,z2,z8,z128,z4,z5,z6]),(0,[z1,z2,z10,z22,z26,z5,z6]),(0,[z1,z2,z10,z4,z5,z140,z6]),(0,[z1,z2,z141,z10,z4,z5,z93]),(0,[z1,z2,z10,z4,z142,z6,z41])],[(0,[z1,z2,z143,z10,z4,z5,z6]),(0,[z144,z1,z2,z10,z26,z5,z6]),(0,[z1,z2,z10,z4,z5,z145,z6]),(0,[z1,z21,z2,z10,z4,z42,z6])]],
   [[(1,[z144,z2,z10,z146,z5,z6]),(0,[z1,z73,z104,z10,z4,z5,z6]),(0,[z1,z73,z2,z49,z4,z5,z6]),(0,[z1,z2,z10,z52,z4,z5,z6]),(0,[z147,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z148,z5,z6]),(0,[z1,z2,z10,z149,z4,z5,z6]),(0,[z1,z21,z2,z150,z4,z5,z6])],[(1,[z1,z2,z151,z4,z5,z6]),(0,[z1,z2,z10,z4,z152,z5,z6]),(0,[z1,z2,z10,z153,z4,z5,z6]),(0,[z1,z104,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z154,z4,z5,z6]),(0,[z1,z2,z10,z4,z155,z5,z6]),(0,[z1,z156,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z157,z6])],[(0,[z1,z2,z10,z158,z4,z5,z6]),(1,[z1,z104,z19,z4,z5,z6]),(0,[z1,z2,z10,z159,z4,z5,z6]),(0,[z160,z1,z2,z4,z5,z27,z6]),(0,[z1,z2,z10,z161,z4,z5,z6]),(0,[z1,z2,z162,z10,z4,z5,z6]),(0,[z1,z2,z163,z10,z4,z5,z6]),(1,[z1,z2,z10,z4,z42,z164])],[(0,[z165,z2,z87,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z166,z6]),(0,[z167,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z22,z5,z6]),(0,[z1,z2,z10,z96,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z93,z6]),(0,[z1,z2,z10,z168,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z169,z6])],[(0,[z1,z2,z170,z87,z10,z4,z5]),(0,[z1,z2,z10,z4,z171,z5,z6]),(0,[z1,z2,z25,z10,z4,z5,z164])],[(0,[z1,z2,z10,z99,z4,z5,z6]),(0,[z1,z2,z8,z25,z10,z4,z5]),(0,[z1,z21,z2,z10,z4,z118,z6])],[(0,[z1,z2,z10,z4,z5,z6,z6])]],
   [[(0,[z48,z1,z165,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z172]),(0,[z1,z2,z10,z4,z42,z173,z6]),(0,[z1,z104,z2,z19,z4,z5,z6]),(0,[z1,z2,z10,z126,z4,z5,z41])],[(0,[z127,z1,z2,z4,z60,z5,z6]),(0,[z1,z174,z2,z10,z4,z5,z6]),(0,[z1,z2,z175,z8,z4,z5,z6]),(0,[z1,z176,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z177,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z178,z6]),(0,[z59,z2,z10,z4,z5,z6,z13]),(0,[z1,z21,z2,z92,z10,z4,z6]),(0,[z1,z21,z2,z4,z5,z27,z6]),(0,[z1,z21,z2,z10,z137,z5,z6]),(1,[z1,z2,z10,z137,z5,z41])],[(0,[z1,z2,z10,z179,z4,z5,z6]),(0,[z1,z2,z4,z5,z180,z6,z91]),(0,[z181,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z182]),(1,[z2,z10,z4,z5,z183,z6])],[(0,[z59,z1,z2,z10,z4,z5,z90]),(0,[z1,z2,z10,z184,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z185,z6]),(0,[z1,z2,z92,z10,z52,z4,z6]),(0,[z1,z2,z4,z20,z5,z93,z6]),(0,[z1,z2,z4,z20,z5,z27,z6]),(0,[z1,z2,z4,z5,z90,z27,z6]),(0,[z1,z2,z4,z5,z27,z6,z6])],[(0,[z1,z7,z2,z10,z4,z107,z6]),(0,[z1,z7,z2,z10,z154,z5,z6]),(1,[z1,z2,z10,z186,z5,z6])],[(0,[z187,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z188,z5,z6]),(0,[z1,z2,z10,z3,z4,z5,z6]),(0,[z1,z73,z10,z49,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z189])]],
   [[(1,[z1,z2,z190,z10,z4,z5]),(0,[z1,z73,z2,z4,z5,z27,z6]),(0,[z191,z1,z2,z10,z4,z5,z6]),(0,[z160,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z52,z4,z130,z6])],[(0,[z1,z2,z10,z4,z5,z6,z192]),(0,[z1,z2,z10,z4,z193,z5,z6]),(0,[z1,z194,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z148,z130,z6]),(1,[z0,z1,z2,z8,z4,z5]),(0,[z1,z2,z36,z19,z4,z5,z6]),(0,[z1,z2,z106,z4,z5,z27,z6]),(0,[z1,z10,z4,z171,z5,z107,z6]),(0,[z195,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z196,z4,z5,z6])],[(0,[z1,z2,z197,z10,z4,z5,z6]),(0,[z1,z2,z4,z146,z5,z27,z6]),(1,[z198,z2,z10,z4,z173,z6]),(0,[z1,z2,z8,z106,z4,z5,z6]),(1,[z1,z2,z10,z4,z5,z199])],[(0,[z1,z2,z10,z4,z5,z6,z15]),(0,[z1,z2,z25,z10,z4,z5,z91]),(0,[z1,z2,z10,z4,z200,z5,z6]),(0,[z1,z2,z10,z4,z26,z5,z6])],[(1,[z76,z87,z10,z4,z5,z6]),(0,[z59,z165,z2,z10,z4,z5,z6]),(0,[z144,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z201,z4,z5,z173,z6]),(0,[z1,z2,z4,z5,z27,z12,z6]),(0,[z1,z2,z202,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z203])],[(0,[z1,z2,z204,z10,z4,z5,z6]),(0,[z1,z205,z2,z8,z4,z5,z6])],[(0,[z1,z2,z206,z4,z5,z6,z13]),(0,[z207,z1,z2,z10,z4,z5,z6]),(0,[z1,z21,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z208,z4,z5,z6]),(0,[z1,z2,z209,z10,z4,z5,z6])]],
   [[(0,[z76,z63,z1,z10,z4,z5,z6]),(0,[z1,z2,z210,z10,z99,z4,z5]),(0,[z1,z2,z10,z146,z5,z90,z6]),(0,[z1,z2,z10,z4,z5,z6,z211]),(0,[z1,z89,z2,z10,z5,z90,z6]),(0,[z1,z2,z175,z4,z60,z5,z6]),(0,[z1,z212,z2,z10,z4,z5,z6]),(1,[z1,z2,z213,z4,z5,z6])],[(1,[z1,z2,z201,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z173,z6]),(0,[z1,z2,z214,z4,z20,z5,z6]),(0,[z1,z2,z10,z215,z4,z5,z6])],[(0,[z1,z104,z2,z49,z4,z5,z6]),(0,[z1,z2,z25,z10,z4,z5,z40]),(0,[z1,z2,z10,z4,z5,z6,z216]),(0,[z1,z2,z8,z126,z4,z5,z6]),(0,[z1,z217,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z148,z171,z6]),(0,[z1,z2,z218,z10,z4,z5,z6]),(0,[z1,z219,z2,z10,z4,z5,z6])],[(0,[z76,z1,z2,z151,z4,z5,z6]),(0,[z59,z1,z2,z4,z5,z27,z6]),(0,[z1,z220,z2,z10,z4,z5,z6]),(0,[z1,z2,z221,z10,z4,z5,z6]),(0,[z222,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z223,z5,z6]),(0,[z1,z2,z10,z4,z5,z224,z6])],[(0,[z1,z2,z10,z4,z5,z6,z225]),(0,[z1,z226,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z227,z5,z6]),(0,[z1,z2,z228,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z229,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z61]),(0,[z1,z2,z10,z4,z5,z6,z230]),(0,[z1,z2,z214,z4,z5,z27,z6]),(0,[z231,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z8,z4,z146,z5,z6]),(0,[z0,z1,z2,z10,z4,z42,z5]),(0,[z1,z2,z10,z4,z5,z12,z91]),(0,[z1,z2,z8,z4,z5,z12,z6]),(0,[z1,z2,z10,z4,z232,z5,z6]),(0,[z1,z2,z233,z10,z4,z5,z6]),(0,[z1,z2,z25,z10,z4,z5,z130])]],
   [[(0,[z88,z1,z2,z10,z146,z5,z6]),(0,[z1,z2,z10,z137,z146,z5,z6]),(0,[z1,z2,z10,z128,z5,z90,z6]),(1,[z1,z2,z10,z4,z223,z5]),(0,[z1,z2,z126,z234,z4,z5,z6])],[(0,[z1,z2,z10,z235,z4,z5,z6]),(0,[z78,z2,z10,z4,z148,z5,z6])],[(1,[z1,z2,z170,z10,z4,z5]),(0,[z1,z2,z8,z236,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z237])],[(0,[z1,z2,z10,z4,z5,z238,z6]),(0,[z1,z2,z10,z4,z5,z239,z6]),(0,[z1,z2,z36,z49,z4,z5,z6]),(0,[z1,z2,z240,z10,z4,z5,z6]),(0,[z241,z1,z2,z10,z4,z5,z6]),(0,[z242,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z243,z4,z5,z6])],[(0,[z127,z1,z2,z99,z4,z5,z6]),(0,[z144,z1,z2,z10,z128,z5,z6]),(1,[z1,z2,z244,z4,z5,z6]),(0,[z63,z1,z2,z10,z4,z42,z6]),(1,[z1,z2,z4,z5,z180,z6]),(0,[z1,z2,z8,z4,z245,z5,z6])],[(0,[z76,z2,z10,z4,z5,z12,z6]),(0,[z1,z2,z10,z4,z246,z5,z6]),(0,[z247,z1,z2,z10,z4,z5,z6]),(0,[z0,z1,z2,z10,z4,z5,z6]),(0,[z1,z248,z2,z10,z4,z5,z6]),(0,[z1,z249,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z250])],[(0,[z76,z1,z87,z10,z4,z5,z6])],[(0,[z1,z2,z251,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z252,z6]),(0,[z1,z21,z2,z10,z4,z130,z6])]],
   [[(0,[z1,z253,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z4,z5,z6]),(0,[z88,z1,z38,z2,z10,z5,z6]),(1,[z1,z2,z254,z4,z5,z6]),(0,[z1,z2,z255,z4,z60,z5,z6]),(1,[z1,z2,z36,z255,z5,z6]),(0,[z1,z2,z4,z5,z27,z6,z237]),(0,[z1,z2,z256,z4,z5,z118,z6]),(0,[z1,z2,z10,z4,z5,z257,z6])],[],[(0,[z76,z48,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z258,z6]),(0,[z1,z2,z259,z10,z4,z5,z6]),(0,[z1,z89,z2,z8,z4,z5,z6]),(0,[z1,z103,z2,z4,z5,z27,z6]),(0,[z1,z260,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z62,z4,z5,z6]),(0,[z1,z261,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z262,z5,z6]),(0,[z263,z1,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z10,z137,z5,z6]),(0,[z1,z2,z214,z10,z4,z5,z6]),(0,[z1,z2,z10,z26,z5,z90,z6])],[(0,[z1,z2,z87,z4,z5,z27,z6]),(0,[z127,z1,z2,z98,z4,z5,z6]),(0,[z1,z2,z10,z264,z4,z5,z6])],[(0,[z88,z1,z2,z4,z5,z27,z6]),(0,[z1,z265,z2,z10,z4,z5,z6]),(1,[z1,z2,z10,z126,z5,z90])],[(0,[z1,z2,z10,z4,z5,z6,z266]),(0,[z127,z1,z104,z2,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z267]),(0,[z268,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z118,z6]),(0,[z1,z2,z10,z4,z42,z5,z6])],[(0,[z1,z2,z10,z4,z269,z5,z6]),(0,[z270,z1,z2,z8,z4,z5,z6]),(0,[z271,z1,z2,z8,z4,z5,z6])]],
   [[(0,[z272,z1,z2,z10,z4,z5,z6]),(0,[z1,z165,z2,z4,z5,z27,z6]),(0,[z35,z1,z2,z4,z60,z5,z6]),(0,[z1,z2,z10,z4,z5,z79,z6]),(0,[z1,z2,z273,z10,z4,z5,z6]),(0,[z1,z2,z8,z8,z4,z5,z6])],[(1,[z59,z2,z10,z4,z5,z13]),(0,[z1,z2,z10,z4,z5,z274,z6]),(0,[z1,z2,z10,z255,z4,z5,z6]),(0,[z1,z2,z10,z4,z275,z5,z6]),(0,[z1,z2,z62,z10,z126,z4,z5]),(0,[z1,z276,z2,z4,z5,z27,z6])],[(0,[z1,z2,z10,z277,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z278]),(0,[z1,z2,z10,z128,z22,z5,z6]),(0,[z1,z2,z279,z10,z4,z5,z6]),(0,[z1,z2,z10,z280,z4,z5,z6]),(0,[z1,z2,z281,z10,z4,z5,z6]),(1,[z1,z2,z8,z126,z4,z5])],[(0,[z1,z2,z10,z4,z5,z6,z13]),(0,[z1,z2,z36,z4,z5,z93,z6]),(0,[z1,z2,z282,z10,z4,z5,z6])],[(0,[z76,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z214,z36,z4,z5,z6]),(0,[z1,z2,z10,z137,z126,z5,z6])],[],[(0,[z1,z2,z10,z283,z4,z5,z6]),(0,[z1,z2,z284,z10,z4,z5,z6]),(0,[z1,z2,z285,z10,z4,z5,z6]),(0,[z1,z2,z8,z19,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z286])],[(0,[z1,z2,z10,z4,z5,z287,z6]),(0,[z1,z103,z2,z10,z4,z5,z6]),(0,[z1,z10,z4,z5,z40,z6,z91]),(0,[z1,z2,z10,z4,z288,z5,z6])]],
   [[(0,[z1,z289,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z290,z4,z5,z6]),(0,[z1,z2,z206,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z291,z5,z6]),(0,[z1,z2,z10,z4,z5,z292,z6]),(0,[z1,z293,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z10,z4,z5,z6]),(0,[z294,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z4,z5,z292,z27,z6]),(0,[z1,z295,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z296]),(0,[z1,z2,z297,z10,z4,z5,z6]),(0,[z1,z2,z10,z298,z4,z5,z6]),(1,[z1,z2,z10,z264,z5,z6])],[(0,[z1,z2,z10,z4,z5,z299,z6]),(0,[z1,z2,z300,z10,z4,z5,z6])],[(0,[z59,z1,z103,z2,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z301,z6]),(0,[z1,z2,z302,z10,z4,z5,z6]),(0,[z63,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z90,z40]),(0,[z1,z2,z10,z4,z5,z303,z6])],[(0,[z1,z165,z2,z10,z4,z5,z6]),(0,[z304,z1,z2,z10,z4,z5,z6]),(0,[z1,z305,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z130,z6,z164])],[(0,[z306,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z307,z4,z5,z6]),(0,[z1,z276,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z308,z4,z5,z6]),(0,[z1,z2,z10,z150,z4,z5,z6])],[(0,[z1,z2,z10,z4,z309,z5,z6]),(1,[z1,z2,z10,z310,z5,z6]),(0,[z311,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z60,z5,z6]),(0,[z1,z2,z25,z62,z10,z4,z5]),(0,[z1,z21,z2,z10,z52,z5,z6]),(0,[z1,z2,z10,z312,z4,z5,z6])]],
   [[(0,[z1,z313,z2,z10,z4,z5,z6]),(0,[z0,z1,z2,z10,z4,z5,z12]),(0,[z0,z1,z2,z25,z10,z4,z5]),(0,[z1,z314,z2,z10,z4,z5,z6]),(1,[z1,z73,z49,z4,z5,z6]),(0,[z1,z2,z315,z10,z4,z5,z6]),(0,[z1,z2,z4,z22,z5,z27,z6]),(0,[z1,z7,z2,z10,z4,z42,z6]),(0,[z1,z2,z243,z10,z4,z5,z6]),(0,[z1,z2,z10,z316,z4,z5,z6])],[(0,[z317,z1,z10,z4,z5,z173,z6]),(0,[z1,z2,z318,z10,z4,z5,z6]),(0,[z134,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z10,z319,z4,z5,z6]),(0,[z1,z2,z10,z4,z320,z5,z173]),(1,[z1,z2,z10,z4,z321,z6]),(0,[z1,z322,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z20,z5,z6])],[(0,[z323,z1,z2,z10,z4,z5,z6]),(0,[z324,z1,z2,z10,z4,z5,z6]),(0,[z1,z21,z2,z36,z10,z5,z6]),(0,[z1,z2,z325,z10,z4,z5,z6])],[(0,[z1,z132,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z326,z4,z5,z6]),(1,[z1,z2,z10,z4,z291,z6]),(0,[z1,z2,z10,z4,z5,z6,z199]),(0,[z1,z2,z10,z327,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z328]),(0,[z1,z2,z329,z10,z4,z5,z6]),(0,[z1,z2,z175,z10,z60,z5,z6]),(0,[z1,z2,z214,z10,z4,z93,z6]),(0,[z1,z2,z10,z5,z330,z93,z6]),(0,[z1,z2,z10,z331,z4,z5,z6])],[(0,[z1,z2,z2,z10,z4,z5,z6]),(0,[z1,z332,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z333,z6]),(0,[z1,z2,z175,z92,z4,z5,z6]),(0,[z1,z2,z10,z4,z334,z5,z6])],[(1,[z0,z2,z10,z4,z5,z12]),(0,[z1,z2,z10,z4,z5,z335,z6]),(0,[z1,z2,z8,z10,z4,z5,z40]),(0,[z1,z2,z36,z10,z60,z5,z6]),(1,[z1,z2,z62,z4,z5,z27]),(1,[z1,z2,z234,z4,z5,z6])],[(0,[z144,z1,z21,z2,z10,z5,z6]),(0,[z1,z2,z10,z4,z336,z5,z6]),(0,[z1,z2,z10,z4,z5,z337,z6]),(0,[z1,z2,z10,z338,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z27,z6])]],
   [[(0,[z1,z2,z8,z49,z4,z5,z6]),(0,[z1,z2,z4,z5,z119,z118,z6])],[(0,[z1,z2,z339,z10,z4,z5,z6]),(1,[z1,z2,z4,z340,z5,z6]),(0,[z1,z2,z10,z341,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z342]),(0,[z1,z21,z2,z214,z10,z4,z6]),(0,[z1,z2,z10,z4,z5,z6,z41])],[(0,[z48,z165,z2,z10,z4,z5,z6]),(0,[z144,z2,z10,z4,z146,z5,z6]),(0,[z1,z2,z10,z4,z173,z107,z6]),(0,[z1,z2,z343,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z116,z5,z6])],[(0,[z1,z2,z10,z4,z5,z344,z6]),(0,[z1,z2,z10,z4,z5,z345,z6]),(0,[z1,z2,z10,z346,z4,z5,z6]),(0,[z1,z7,z2,z4,z5,z27,z6]),(0,[z1,z2,z62,z10,z4,z5,z27])],[(1,[z1,z2,z10,z4,z347,z6]),(0,[z1,z348,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z349,z5,z6]),(0,[z78,z1,z2,z10,z4,z173,z6]),(0,[z63,z1,z2,z10,z4,z130,z6]),(0,[z1,z2,z10,z350,z4,z5,z6]),(0,[z1,z2,z10,z4,z351,z5,z6]),(1,[z1,z2,z8,z4,z5,z27]),(0,[z1,z352,z2,z10,z4,z5,z6]),(0,[z1,z353,z2,z4,z5,z27,z6]),(0,[z1,z2,z354,z10,z4,z5,z6])],[(0,[z35,z2,z10,z99,z4,z5,z6]),(0,[z1,z103,z10,z4,z5,z6,z91]),(0,[z1,z2,z4,z5,z27,z27,z6]),(0,[z1,z2,z10,z4,z5,z6,z164])],[(1,[z1,z355,z2,z10,z5,z6]),(0,[z1,z2,z143,z87,z10,z4,z6]),(0,[z1,z2,z10,z4,z5,z356,z6]),(0,[z1,z2,z10,z4,z320,z5,z6]),(0,[z1,z2,z357,z10,z4,z5,z6]),(1,[z1,z2,z10,z5,z330,z6]),(0,[z358,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z99,z4,z5,z27,z6]),(0,[z198,z2,z10,z4,z5,z173,z6]),(0,[z0,z1,z2,z10,z4,z321,z6]),(0,[z1,z2,z10,z4,z5,z6,z359]),(1,[z1,z38,z10,z22,z5,z6]),(0,[z1,z7,z2,z10,z4,z5,z360]),(0,[z1,z2,z8,z4,z5,z130,z6]),(0,[z1,z2,z62,z4,z5,z27,z6]),(0,[z1,z2,z4,z5,z27,z6,z41])]],
   [[(1,[z1,z2,z10,z4,z5,z105]),(0,[z1,z2,z10,z4,z361,z5,z6]),(0,[z1,z2,z10,z4,z5,z362,z6]),(0,[z1,z2,z10,z5,z363,z6,z164])],[(1,[z1,z2,z364,z4,z5,z6]),(0,[z0,z1,z2,z10,z4,z5,z13]),(0,[z0,z1,z2,z10,z4,z291,z6]),(0,[z1,z2,z10,z4,z5,z6,z365]),(0,[z1,z2,z10,z4,z5,z366,z6]),(0,[z1,z2,z25,z10,z126,z4,z5]),(0,[z1,z2,z10,z264,z5,z6,z164])],[(0,[z48,z1,z2,z4,z5,z27,z6]),(1,[z1,z2,z210,z10,z4,z5]),(0,[z1,z2,z10,z367,z4,z5,z6]),(0,[z1,z2,z4,z148,z5,z27,z6]),(0,[z1,z2,z10,z4,z5,z360,z6]),(0,[z1,z2,z10,z4,z368,z5,z6]),(0,[z1,z2,z10,z4,z44,z6,z91]),(1,[z1,z2,z256,z4,z5,z6])],[(0,[z165,z2,z10,z4,z5,z12,z6]),(1,[z1,z2,z369,z4,z5,z6]),(0,[z1,z2,z4,z5,z27,z6,z164])],[(0,[z1,z2,z10,z10,z4,z5,z6]),(0,[z370,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z371,z5,z6]),(0,[z1,z2,z8,z52,z4,z5,z6])],[(0,[z76,z1,z165,z10,z4,z5,z6]),(0,[z1,z355,z2,z10,z4,z5,z6]),(0,[z1,z2,z372,z10,z4,z5,z6]),(0,[z78,z1,z2,z10,z4,z148,z6]),(0,[z1,z2,z8,z4,z148,z5,z6]),(0,[z1,z2,z10,z4,z5,z373,z6])],[(0,[z2,z10,z128,z4,z146,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z374]),(0,[z63,z1,z2,z10,z4,z171,z6]),(1,[z1,z2,z175,z60,z5,z6]),(0,[z1,z2,z62,z10,z4,z42,z5]),(0,[z1,z2,z137,z4,z5,z27,z6])],[(0,[z1,z2,z10,z375,z4,z5,z6]),(0,[z1,z2,z10,z376,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z377,z6]),(0,[z1,z2,z10,z4,z378,z60,z6]),(1,[z1,z2,z8,z4,z42,z5])]],
   [[(0,[z1,z2,z10,z4,z5,z321,z6]),(0,[z379,z1,z2,z10,z4,z5,z6]),(0,[z1,z7,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z380,z6]),(0,[z1,z2,z381,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z93,z6]),(0,[z1,z2,z10,z4,z382,z5,z6])],[(1,[z1,z2,z10,z4,z227,z6]),(0,[z127,z1,z73,z2,z4,z5,z6]),(0,[z144,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z383,z4,z5,z6]),(0,[z198,z1,z7,z2,z10,z4,z6]),(0,[z1,z2,z10,z384,z4,z5,z6]),(0,[z1,z2,z8,z4,z171,z5,z6]),(0,[z1,z2,z202,z8,z4,z5,z6])],[(0,[z1,z2,z8,z99,z4,z5,z6]),(1,[z1,z2,z10,z4,z5,z342]),(1,[z1,z2,z214,z4,z20,z6])],[(0,[z0,z2,z10,z4,z5,z12,z6]),(0,[z1,z2,z10,z385,z4,z5,z6]),(0,[z1,z7,z10,z4,z171,z5,z6]),(0,[z1,z2,z10,z4,z5,z386,z6]),(0,[z1,z2,z10,z4,z5,z6,z91]),(0,[z1,z2,z92,z10,z4,z20,z6]),(0,[z1,z2,z8,z4,z5,z6,z6])],[(0,[z1,z2,z62,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z387,z5,z6]),(0,[z1,z2,z388,z4,z5,z6,z164])],[(0,[z1,z2,z10,z389,z4,z5,z6]),(0,[z1,z7,z2,z384,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z390,z6]),(1,[z1,z2,z391,z10,z5,z6]),(1,[z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z4,z392,z5,z6])],[(0,[z1,z2,z393,z10,z4,z5,z6]),(0,[z1,z89,z10,z106,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z330,z6]),(0,[z394,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z395,z6]),(0,[z1,z2,z10,z4,z396,z5,z6]),(0,[z1,z2,z397,z10,z4,z5,z6]),(0,[z1,z398,z2,z10,z4,z5,z6]),(0,[z1,z2,z369,z10,z4,z5,z6]),(0,[z1,z2,z399,z10,z4,z5,z6]),(0,[z1,z2,z214,z10,z52,z4,z6]),(0,[z1,z2,z10,z4,z400,z5,z6])]],
   [[(0,[z127,z1,z2,z4,z20,z5,z6]),(0,[z1,z2,z10,z4,z401,z5,z6]),(0,[z1,z2,z402,z10,z4,z5,z173]),(0,[z63,z78,z1,z2,z10,z4,z6]),(0,[z1,z73,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z403,z6]),(1,[z1,z2,z10,z404,z4,z5]),(0,[z1,z2,z36,z255,z4,z5,z6]),(0,[z405,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z406,z10,z4,z5,z6]),(0,[z1,z2,z10,z106,z146,z5,z6]),(0,[z1,z2,z10,z407,z4,z5,z6]),(0,[z408,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z27,z6,z91]),(0,[z1,z2,z10,z4,z5,z409,z6]),(0,[z1,z2,z10,z137,z4,z5,z90])],[(0,[z1,z2,z10,z4,z5,z347,z6]),(0,[z48,z1,z10,z4,z171,z5,z6]),(0,[z1,z2,z10,z4,z410,z5,z6]),(0,[z1,z2,z8,z98,z4,z5,z6]),(0,[z1,z2,z411,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z412])],[(0,[z413,z1,z2,z10,z4,z5,z6]),(0,[z1,z414,z2,z8,z4,z5,z6]),(0,[z1,z2,z388,z10,z4,z5,z6])],[(0,[z1,z132,z2,z87,z4,z5,z6]),(0,[z35,z1,z2,z8,z4,z5,z6]),(0,[z198,z1,z2,z8,z4,z5,z6]),(1,[z1,z415,z2,z10,z5,z6]),(1,[z1,z7,z10,z4,z171,z6]),(0,[z1,z2,z391,z10,z5,z93,z6]),(0,[z1,z2,z25,z10,z4,z42,z6]),(0,[z1,z416,z2,z10,z4,z5,z6])],[(0,[z76,z1,z2,z10,z4,z5,z417]),(0,[z127,z1,z2,z4,z5,z27,z6]),(0,[z418,z1,z2,z10,z4,z5,z6]),(0,[z78,z1,z2,z4,z5,z27,z6])],[(0,[z76,z1,z2,z10,z4,z347,z6]),(0,[z59,z1,z2,z10,z4,z42,z5]),(0,[z1,z2,z10,z4,z5,z419,z6]),(0,[z1,z2,z420,z10,z4,z5,z6]),(0,[z421,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z422,z10,z4,z5,z6]),(0,[z0,z1,z2,z10,z4,z5,z41]),(0,[z1,z2,z92,z19,z4,z5,z6]),(0,[z1,z2,z423,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z26,z5,z6]),(0,[z1,z2,z10,z26,z5,z118,z6]),(0,[z1,z2,z10,z126,z4,z5,z90])]],
   [[(0,[z88,z1,z2,z10,z26,z5,z6]),(1,[z1,z2,z10,z4,z5,z129]),(0,[z1,z2,z10,z4,z5,z121,z6]),(0,[z1,z2,z10,z4,z5,z424,z6]),(0,[z1,z7,z2,z10,z4,z130,z6])],[(0,[z1,z2,z10,z109,z4,z5,z118])],[(0,[z425,z1,z2,z10,z4,z5,z6]),(0,[z426,z1,z2,z10,z4,z5,z6]),(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z427,z6]),(0,[z1,z428,z2,z10,z4,z5,z6])],[(0,[z76,z1,z2,z364,z4,z5,z6]),(0,[z429,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z91,z13]),(0,[z430,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z431,z10,z4,z5,z6]),(0,[z1,z2,z10,z432,z4,z5,z6])],[(0,[z1,z415,z2,z10,z5,z173,z6]),(0,[z59,z1,z2,z10,z4,z5,z6]),(0,[z1,z104,z19,z10,z4,z5,z6]),(0,[z1,z2,z175,z10,z26,z5,z6]),(0,[z1,z2,z8,z92,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z433,z6]),(0,[z434,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z146,z22,z5,z6]),(0,[z1,z104,z2,z4,z5,z27,z6]),(0,[z1,z89,z2,z10,z22,z5,z6]),(0,[z1,z2,z141,z10,z4,z5,z6]),(0,[z1,z2,z62,z10,z137,z4,z5]),(0,[z1,z2,z10,z109,z4,z5,z6])],[(0,[z435,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z98,z49,z4,z5,z6]),(0,[z1,z2,z436,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z437]),(0,[z1,z2,z438,z10,z4,z5,z6]),(0,[z1,z2,z439,z10,z4,z5,z6]),(0,[z1,z38,z2,z10,z106,z5,z6]),(0,[z1,z440,z2,z10,z4,z5,z6]),(0,[z160,z1,z10,z4,z5,z40,z6]),(0,[z1,z2,z36,z10,z26,z5,z6]),(1,[z1,z2,z8,z137,z4,z5])],[(0,[z1,z2,z117,z10,z4,z5,z6]),(0,[z1,z2,z10,z441,z4,z5,z6]),(0,[z1,z2,z175,z4,z20,z5,z6]),(0,[z1,z2,z10,z4,z442,z5,z6]),(1,[z1,z2,z9,z10,z4,z6]),(0,[z1,z2,z10,z443,z4,z5,z6]),(0,[z1,z2,z25,z4,z5,z27,z6])]],
   [[(0,[z1,z444,z2,z10,z4,z5,z6]),(1,[z1,z2,z388,z4,z5,z6])],[(0,[z1,z2,z10,z4,z445,z5,z6]),(1,[z1,z2,z10,z446,z5,z6]),(0,[z1,z2,z10,z5,z447,z6,z91]),(0,[z1,z2,z10,z4,z448,z5,z6]),(0,[z449,z1,z2,z4,z5,z27,z6]),(0,[z450,z1,z2,z10,z4,z5,z6])],[(0,[z127,z1,z2,z10,z4,z5,z6]),(0,[z78,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z451,z5,z6]),(0,[z1,z7,z2,z10,z4,z171,z6])],[(0,[z76,z1,z2,z10,z4,z227,z6]),(0,[z452,z2,z10,z4,z5,z6,z91]),(0,[z1,z453,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z454,z5,z6])],[(1,[z1,z2,z4,z94,z5,z6]),(0,[z1,z2,z175,z4,z5,z27,z6]),(0,[z1,z2,z10,z4,z42,z5,z164])],[(0,[z1,z2,z10,z455,z4,z5,z6]),(0,[z456,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z457,z6]),(0,[z458,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z459,z10,z4,z5,z6]),(0,[z1,z2,z460,z10,z4,z5,z6]),(0,[z1,z2,z36,z4,z5,z27,z6]),(0,[z1,z2,z8,z4,z5,z6,z237])],[(0,[z1,z2,z10,z461,z4,z5,z6]),(0,[z1,z2,z49,z4,z20,z5,z6]),(0,[z462,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z62,z10,z4,z5,z237])]],
   [[(0,[z1,z2,z463,z10,z4,z5,z6]),(0,[z1,z2,z464,z10,z4,z5,z6]),(1,[z1,z2,z10,z37,z5,z6]),(0,[z1,z2,z10,z465,z4,z5,z6]),(0,[z466,z1,z2,z10,z4,z5,z6]),(1,[z452,z2,z10,z4,z5,z6]),(0,[z1,z467,z2,z10,z4,z5,z6]),(1,[z1,z2,z8,z4,z5,z237]),(0,[z1,z2,z10,z4,z5,z6,z468]),(1,[z1,z2,z4,z5,z119,z6])],[(0,[z127,z1,z2,z92,z4,z5,z6]),(0,[z469,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z92,z49,z4,z5,z6]),(0,[z1,z2,z470,z10,z4,z5,z6]),(0,[z1,z2,z316,z4,z5,z27,z6]),(0,[z1,z2,z10,z4,z471,z5,z6]),(0,[z1,z2,z10,z472,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z473]),(0,[z1,z104,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z10,z4,z5,z342]),(0,[z1,z7,z2,z10,z116,z5,z6]),(0,[z1,z2,z10,z404,z4,z60,z5])],[(0,[z1,z2,z10,z4,z5,z474,z6]),(0,[z1,z475,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z476]),(0,[z1,z2,z10,z477,z4,z5,z6])],[(0,[z1,z2,z87,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z27,z6,z13]),(0,[z1,z2,z49,z4,z5,z27,z6]),(0,[z1,z2,z10,z478,z4,z5,z6]),(0,[z1,z2,z10,z52,z4,z26,z6]),(0,[z1,z2,z10,z4,z5,z6,z479]),(0,[z1,z480,z2,z10,z4,z5,z6]),(0,[z1,z2,z25,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z417]),(0,[z1,z111,z2,z10,z4,z5,z6]),(0,[z88,z1,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z10,z126,z4,z5]),(0,[z1,z2,z10,z137,z4,z5,z6]),(0,[z481,z1,z2,z10,z4,z5,z6])],[(0,[z449,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z98,z4,z5,z27,z6]),(0,[z317,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z482,z4,z5,z6]),(0,[z483,z1,z2,z10,z4,z5,z6]),(0,[z2,z10,z4,z5,z183,z6,z91])],[(0,[z1,z2,z10,z484,z4,z5,z6]),(1,[z1,z2,z10,z4,z320,z5]),(0,[z1,z2,z10,z4,z5,z485,z6]),(0,[z59,z0,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z171,z5,z27,z6]),(0,[z1,z2,z214,z4,z60,z5,z6]),(0,[z1,z2,z255,z4,z20,z5,z6]),(0,[z1,z2,z161,z4,z5,z27,z6])]],
   [[(0,[z486,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z151,z4,z5,z6]),(0,[z1,z2,z10,z487,z4,z5,z6]),(0,[z1,z2,z488,z10,z4,z5,z6]),(0,[z63,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z91,z41]),(0,[z1,z2,z175,z10,z4,z5,z6]),(0,[z1,z2,z10,z404,z4,z5,z6]),(1,[z1,z2,z25,z10,z4,z130])],[(1,[z1,z2,z10,z4,z5,z39]),(0,[z1,z2,z10,z4,z42,z5,z91]),(0,[z1,z2,z8,z4,z42,z5,z6]),(0,[z1,z2,z10,z4,z489,z5,z6])],[(0,[z1,z2,z10,z490,z4,z5,z6]),(1,[z1,z2,z420,z4,z5,z6]),(0,[z1,z2,z36,z10,z4,z5,z6])],[(0,[z1,z2,z10,z491,z4,z5,z6]),(0,[z1,z2,z9,z10,z4,z60,z6]),(0,[z1,z2,z255,z4,z5,z27,z6]),(0,[z1,z2,z10,z4,z5,z492,z6])],[(0,[z1,z2,z210,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z493,z5,z6]),(0,[z1,z2,z8,z255,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z494]),(0,[z1,z2,z10,z4,z495,z5,z6]),(0,[z1,z2,z10,z4,z5,z496,z6])],[(0,[z1,z104,z2,z10,z4,z5,z15]),(0,[z1,z2,z10,z4,z497,z5,z6])],[(0,[z1,z2,z498,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z499,z6]),(0,[z1,z2,z190,z10,z4,z5,z6]),(1,[z127,z2,z98,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z500,z6]),(0,[z1,z2,z10,z4,z5,z501,z6]),(0,[z59,z1,z2,z25,z10,z4,z5]),(0,[z1,z2,z8,z4,z5,z6,z13]),(0,[z1,z38,z2,z244,z4,z5,z6])]],
   [[(0,[z1,z2,z128,z4,z94,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z502]),(0,[z1,z2,z10,z4,z503,z5,z6]),(0,[z1,z2,z10,z4,z102,z5,z6]),(0,[z1,z2,z391,z10,z4,z5,z6]),(1,[z1,z2,z10,z5,z363,z6])],[(1,[z1,z86,z2,z4,z5,z6]),(0,[z1,z2,z10,z504,z4,z5,z6]),(0,[z144,z1,z89,z2,z10,z5,z6]),(0,[z1,z2,z10,z505,z4,z5,z6]),(0,[z1,z2,z10,z4,z42,z5,z40]),(0,[z1,z2,z92,z4,z5,z93,z6]),(0,[z1,z2,z52,z4,z5,z27,z6]),(0,[z1,z2,z209,z126,z4,z5,z6])],[(0,[z1,z506,z2,z10,z4,z5,z6]),(0,[z1,z2,z507,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z508]),(0,[z1,z2,z175,z36,z4,z5,z6]),(0,[z1,z2,z36,z10,z255,z5,z6]),(0,[z1,z509,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z510,z5,z6])],[(0,[z511,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z98,z10,z4,z5,z6]),(0,[z1,z2,z19,z4,z60,z5,z6]),(1,[z1,z2,z10,z154,z5,z6]),(0,[z1,z103,z2,z10,z4,z5,z91]),(0,[z1,z2,z10,z4,z512,z5,z6]),(0,[z1,z2,z10,z4,z513,z5,z6]),(0,[z1,z2,z514,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z515]),(0,[z1,z516,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z517,z4,z5,z6]),(0,[z1,z2,z25,z10,z4,z130,z6])],[(0,[z1,z2,z10,z4,z5,z518,z6]),(0,[z1,z2,z10,z4,z5,z6,z519]),(0,[z88,z1,z2,z10,z128,z5,z6]),(0,[z520,z1,z2,z10,z4,z5,z6]),(0,[z1,z21,z2,z10,z5,z90,z6])],[(1,[z1,z2,z10,z4,z5,z417]),(0,[z35,z1,z2,z99,z4,z5,z6]),(0,[z1,z521,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z340,z5,z173,z6]),(0,[z1,z2,z10,z4,z5,z522,z6]),(0,[z1,z205,z2,z10,z4,z5,z6]),(1,[z1,z2,z184,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z523,z6]),(0,[z1,z2,z10,z4,z524,z5,z6]),(0,[z525,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z526,z6]),(0,[z1,z2,z10,z4,z5,z6,z527]),(0,[z1,z2,z10,z4,z42,z5,z130])],[(1,[z35,z2,z99,z4,z5,z6]),(0,[z1,z528,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z529,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z530])]],
   [[(0,[z76,z1,z2,z10,z531,z5,z6]),(0,[z1,z2,z532,z10,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z533,z1,z2,z10,z4,z5,z6]),(0,[z534,z1,z2,z10,z4,z5,z6]),(0,[z1,z21,z2,z10,z106,z5,z6]),(0,[z1,z2,z8,z4,z5,z303,z6]),(0,[z1,z2,z10,z4,z42,z6,z164])],[(0,[z535,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z536,z5,z6]),(0,[z1,z2,z10,z4,z537,z5,z6]),(0,[z1,z2,z10,z4,z5,z538,z6]),(0,[z1,z2,z10,z4,z539,z6,z41])],[(0,[z88,z2,z10,z128,z4,z5,z6]),(0,[z1,z2,z10,z4,z310,z5,z6]),(0,[z540,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z541,z6])],[(0,[z542,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z543,z5,z6]),(0,[z1,z2,z4,z5,z45,z27,z6])],[(1,[z1,z2,z31,z4,z5,z6]),(0,[z544,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z545,z6])],[(0,[z1,z1,z2,z10,z4,z5,z6]),(0,[z546,z1,z2,z10,z4,z5,z6]),(0,[z547,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z548,z10,z4,z5,z6]),(0,[z1,z89,z2,z4,z5,z27,z6]),(0,[z1,z89,z2,z10,z137,z5,z6]),(0,[z1,z2,z4,z5,z27,z6,z530])],[(1,[z120,z1,z2,z10,z4,z5]),(0,[z35,z1,z2,z98,z4,z5,z6]),(0,[z1,z2,z549,z10,z4,z5,z6]),(0,[z160,z59,z1,z2,z10,z4,z5]),(0,[z1,z2,z244,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z550,z5,z6]),(0,[z1,z2,z551,z10,z4,z5,z6]),(0,[z1,z2,z552,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z20,z5,z6])],[(0,[z1,z2,z10,z4,z5,z553,z6]),(0,[z1,z2,z4,z60,z5,z93,z6]),(1,[z1,z2,z10,z4,z378,z6]),(0,[z1,z2,z8,z10,z4,z5,z27]),(1,[z1,z2,z354,z4,z5,z6]),(1,[z1,z2,z43,z4,z5,z6]),(0,[z1,z2,z10,z213,z4,z5,z6])]],
   [[(0,[z1,z355,z2,z87,z10,z5,z6]),(0,[z35,z1,z104,z2,z4,z5,z6]),(1,[z78,z2,z10,z4,z148,z6]),(0,[z59,z1,z2,z10,z4,z5,z13]),(0,[z1,z2,z10,z4,z5,z39,z6]),(0,[z63,z1,z10,z4,z5,z107,z6]),(0,[z160,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z141,z10,z4,z5]),(1,[z1,z2,z10,z4,z142,z6]),(0,[z1,z2,z10,z4,z5,z363,z6])],[(0,[z554,z1,z2,z10,z4,z5,z6]),(0,[z1,z555,z2,z10,z4,z5,z6]),(0,[z1,z2,z556,z10,z4,z5,z6])],[(0,[z1,z557,z2,z10,z4,z5,z6]),(0,[z1,z558,z2,z10,z4,z5,z6]),(0,[z1,z559,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z560,z4,z5,z6]),(0,[z1,z561,z2,z10,z4,z5,z6])],[(0,[z1,z2,z364,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z562,z6]),(0,[z1,z2,z8,z4,z5,z27,z6]),(1,[z1,z2,z209,z4,z5,z6]),(0,[z563,z1,z2,z10,z4,z5,z6])],[(0,[z120,z1,z2,z87,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z564,z6]),(0,[z1,z2,z10,z186,z4,z5,z6]),(0,[z1,z353,z2,z10,z4,z5,z6])],[(0,[z565,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z566,z5,z6]),(0,[z1,z2,z552,z4,z5,z6,z91]),(0,[z1,z2,z10,z4,z5,z6,z567]),(0,[z1,z2,z8,z4,z5,z6,z41]),(0,[z1,z2,z568,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z569,z6]),(0,[z1,z2,z10,z4,z5,z570,z6])],[(1,[z1,z2,z206,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z571]),(0,[z1,z2,z10,z4,z5,z90,z6]),(0,[z1,z2,z10,z137,z5,z6,z41])],[(0,[z76,z1,z2,z4,z5,z27,z6]),(0,[z572,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z573,z4,z5,z6]),(0,[z1,z2,z10,z574,z4,z5,z6]),(0,[z1,z575,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z576,z5,z6]),(0,[z1,z21,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z577,z6])]],
   [[(0,[z35,z1,z2,z92,z4,z5,z6]),(1,[z88,z2,z10,z128,z5,z6]),(0,[z63,z198,z1,z2,z10,z4,z6]),(0,[z1,z2,z10,z4,z5,z578,z6]),(0,[z1,z2,z10,z4,z5,z579,z6]),(0,[z1,z2,z10,z4,z142,z5,z6])],[(0,[z76,z1,z2,z10,z4,z5,z344]),(0,[z580,z1,z2,z10,z4,z5,z6]),(0,[z581,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z107,z6]),(0,[z1,z2,z10,z582,z4,z5,z6]),(0,[z1,z2,z583,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z164]),(0,[z584,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z585,z6])],[(0,[z48,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z586]),(0,[z1,z587,z2,z10,z4,z5,z6]),(0,[z1,z89,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z588,z5,z6]),(0,[z1,z2,z10,z4,z589,z5,z6]),(0,[z1,z2,z10,z4,z590,z5,z6]),(0,[z1,z2,z126,z4,z5,z27,z6]),(0,[z1,z2,z256,z10,z4,z5,z6])],[(0,[z1,z2,z201,z10,z4,z5,z6]),(0,[z1,z38,z10,z4,z22,z5,z6]),(0,[z1,z2,z10,z4,z5,z40,z6]),(0,[z1,z2,z10,z4,z5,z180,z6]),(0,[z1,z2,z10,z4,z5,z6,z591])],[(0,[z1,z2,z170,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z173,z130,z6]),(0,[z1,z2,z10,z4,z5,z6,z592]),(0,[z1,z2,z10,z4,z5,z539,z6])],[(0,[z1,z2,z593,z10,z4,z5,z6]),(0,[z0,z1,z2,z62,z10,z4,z5]),(0,[z1,z73,z2,z8,z4,z5,z6]),(0,[z594,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z19,z99,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z595,z6]),(0,[z160,z1,z2,z254,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z250])],[(0,[z270,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z596,z5,z6]),(0,[z1,z2,z10,z597,z4,z5,z6]),(0,[z160,z1,z2,z10,z4,z5,z91]),(0,[z1,z2,z10,z254,z4,z5,z6]),(0,[z271,z1,z2,z10,z4,z5,z6])]],
   [[(0,[z598,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z8,z10,z4,z5,z6])],[(1,[z317,z1,z10,z4,z5,z6]),(0,[z1,z2,z10,z106,z26,z5,z6]),(0,[z1,z2,z4,z5,z27,z40,z6]),(0,[z599,z1,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z128,z4,z5,z6]),(0,[z1,z600,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z601,z6]),(0,[z1,z2,z10,z4,z5,z602,z6]),(0,[z1,z2,z10,z4,z5,z603,z6])],[(0,[z127,z2,z98,z10,z4,z5,z6]),(0,[z0,z1,z2,z8,z10,z4,z5]),(0,[z1,z2,z10,z4,z604,z5,z6]),(0,[z1,z2,z605,z10,z4,z5,z6]),(0,[z1,z2,z8,z214,z4,z5,z6]),(0,[z1,z2,z10,z137,z26,z5,z6]),(0,[z1,z2,z4,z5,z6,z250,z41])],[(0,[z134,z1,z2,z4,z5,z27,z6]),(0,[z1,z2,z10,z52,z4,z118,z6]),(0,[z1,z2,z25,z556,z4,z5,z6])],[(0,[z1,z606,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z607,z5,z6]),(0,[z452,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z223,z5,z93]),(0,[z1,z2,z214,z10,z4,z20,z6])],[(0,[z139,z1,z2,z10,z4,z5,z6]),(0,[z1,z608,z2,z10,z4,z5,z6]),(0,[z1,z2,z19,z98,z4,z5,z6]),(0,[z59,z1,z2,z10,z4,z5,z41]),(0,[z1,z38,z2,z184,z4,z5,z6]),(0,[z1,z2,z10,z4,z609,z5,z6]),(0,[z1,z38,z2,z10,z5,z90,z6]),(0,[z160,z1,z2,z10,z4,z5,z40])],[(0,[z76,z1,z10,z4,z171,z5,z6]),(0,[z1,z2,z610,z10,z4,z5,z6]),(1,[z1,z2,z397,z4,z5,z6]),(0,[z1,z2,z402,z10,z4,z5,z6]),(0,[z611,z1,z2,z10,z4,z5,z6]),(0,[z63,z1,z2,z10,z4,z107,z6]),(0,[z1,z2,z8,z4,z5,z6,z91]),(1,[z1,z2,z552,z4,z5,z6]),(0,[z1,z2,z10,z612,z4,z5,z6])]],
   [[(0,[z1,z613,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z22,z5,z6]),(0,[z1,z2,z62,z10,z4,z5,z91]),(0,[z1,z2,z10,z4,z5,z6,z614])],[(0,[z59,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z4,z5,z79,z6]),(0,[z1,z38,z89,z10,z4,z5,z6]),(0,[z615,z1,z2,z10,z4,z5,z6]),(0,[z63,z1,z7,z10,z4,z5,z6]),(1,[z1,z2,z8,z4,z5,z91]),(0,[z1,z2,z8,z36,z4,z5,z6]),(0,[z1,z2,z4,z5,z616,z27,z6])],[(0,[z617,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z618,z5,z6]),(0,[z1,z2,z10,z4,z5,z619,z6]),(0,[z1,z2,z620,z10,z4,z5,z6]),(1,[z1,z2,z92,z4,z93,z6]),(0,[z1,z2,z10,z4,z5,z6,z621]),(0,[z1,z2,z622,z10,z4,z5,z6])],[(0,[z63,z48,z1,z10,z4,z5,z6]),(0,[z623,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z173,z27,z6]),(0,[z1,z2,z10,z310,z5,z173,z6]),(0,[z1,z2,z10,z4,z378,z5,z6]),(0,[z1,z2,z10,z4,z624,z5,z6]),(0,[z1,z2,z8,z4,z400,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6,z625]),(0,[z1,z2,z10,z4,z626,z5,z6]),(1,[z63,z1,z10,z4,z107,z6])],[(0,[z1,z2,z397,z128,z4,z5,z6]),(0,[z1,z627,z2,z10,z4,z5,z6]),(0,[z628,z1,z2,z10,z4,z5,z6]),(0,[z1,z21,z2,z175,z10,z5,z6])],[(0,[z198,z1,z2,z10,z4,z173,z6]),(0,[z1,z2,z92,z255,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z629,z6]),(0,[z1,z2,z10,z4,z5,z6,z630])],[(0,[z144,z1,z2,z10,z146,z5,z6]),(0,[z1,z2,z10,z4,z148,z107,z6]),(0,[z1,z2,z10,z631,z4,z5,z6])]],
   [[(0,[z632,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z633,z10,z4,z5,z6])],[(1,[z1,z2,z10,z531,z5,z6]),(0,[z1,z2,z10,z4,z634,z5,z6]),(1,[z1,z2,z402,z10,z4,z5]),(0,[z1,z2,z4,z5,z107,z27,z6])],[(1,[z1,z2,z10,z389,z5,z6]),(0,[z635,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z137,z4,z42,z5])],[],[(0,[z1,z2,z10,z636,z4,z5,z6]),(0,[z637,z1,z2,z10,z4,z5,z6]),(0,[z160,z0,z1,z2,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z638,z6]),(0,[z1,z2,z10,z4,z639,z5,z6]),(1,[z1,z2,z10,z52,z26,z6])],[(0,[z1,z2,z10,z4,z5,z6,z640]),(0,[z127,z35,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z641,z6]),(0,[z1,z2,z10,z4,z5,z642,z6]),(1,[z160,z1,z10,z4,z5,z40]),(0,[z1,z643,z2,z10,z4,z5,z6]),(0,[z1,z644,z2,z10,z4,z5,z6])],[(0,[z645,z1,z2,z10,z4,z5,z6]),(0,[z127,z1,z2,z36,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z40,z12]),(0,[z1,z2,z10,z106,z4,z5,z6]),(0,[z160,z1,z2,z420,z4,z5,z6]),(0,[z1,z2,z285,z8,z4,z5,z6]),(0,[z1,z2,z10,z5,z90,z6,z41]),(0,[z1,z646,z2,z10,z4,z5,z6])],[(0,[z144,z1,z38,z2,z10,z5,z6]),(0,[z198,z1,z2,z10,z4,z148,z6]),(0,[z1,z2,z10,z4,z5,z647,z6]),(0,[z1,z103,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z432,z4,z5,z6]),(1,[z1,z2,z150,z4,z5,z6]),(0,[z1,z2,z10,z137,z4,z5,z41]),(0,[z1,z2,z25,z213,z4,z5,z6])]],
   [[(0,[z1,z111,z2,z87,z10,z5,z6]),(0,[z1,z2,z10,z648,z4,z5,z6]),(0,[z1,z649,z2,z10,z4,z5,z6]),(0,[z1,z38,z2,z10,z22,z5,z6]),(0,[z1,z2,z650,z10,z4,z5,z6]),(0,[z1,z2,z10,z126,z4,z42,z5]),(0,[z1,z2,z10,z4,z5,z651,z6])],[(0,[z1,z2,z87,z8,z4,z5,z6]),(0,[z1,z2,z10,z128,z4,z5,z61]),(0,[z0,z1,z2,z10,z446,z5,z6]),(0,[z1,z2,z10,z4,z5,z652,z6]),(0,[z1,z2,z653,z10,z4,z5,z6])],[(0,[z88,z144,z2,z10,z4,z5,z6]),(0,[z88,z1,z2,z8,z4,z5,z6]),(0,[z654,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z297,z8,z4,z5,z6]),(1,[z1,z2,z556,z4,z5,z6])],[(0,[z35,z1,z73,z2,z4,z5,z6]),(0,[z1,z2,z655,z10,z4,z5,z6]),(0,[z1,z2,z8,z10,z4,z5,z237]),(0,[z1,z2,z10,z4,z5,z656,z6]),(0,[z657,z1,z2,z4,z5,z27,z6])],[(0,[z144,z1,z2,z4,z5,z27,z6]),(0,[z1,z2,z31,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z446,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z658]),(0,[z1,z2,z10,z4,z5,z659,z6])],[(0,[z1,z165,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z173,z6]),(0,[z1,z2,z10,z4,z660,z5,z6]),(0,[z1,z2,z8,z25,z4,z5,z6]),(0,[z1,z2,z10,z234,z4,z5,z6]),(0,[z1,z2,z4,z5,z362,z6,z164]),(0,[z1,z2,z661,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z662,z6]),(0,[z2,z10,z4,z148,z5,z173,z6]),(0,[z0,z1,z2,z10,z4,z5,z90]),(0,[z160,z1,z103,z10,z4,z5,z6]),(0,[z1,z2,z10,z126,z4,z5,z6])],[(0,[z1,z2,z10,z4,z663,z5,z6])]],
   [[(0,[z1,z2,z10,z4,z340,z5,z6]),(0,[z0,z1,z2,z10,z37,z5,z6]),(1,[z1,z2,z4,z5,z27,z6]),(0,[z1,z2,z10,z4,z664,z5,z6])],[(0,[z1,z2,z10,z4,z531,z5,z6]),(1,[z139,z1,z2,z10,z4,z6]),(0,[z1,z665,z2,z10,z4,z5,z6]),(0,[z1,z666,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z603,z27,z6]),(0,[z1,z21,z2,z10,z5,z118,z6])],[(1,[z1,z2,z10,z4,z5,z344]),(0,[z35,z1,z2,z4,z20,z5,z6]),(0,[z59,z1,z2,z10,z4,z5,z12]),(0,[z1,z2,z10,z4,z5,z667,z6]),(0,[z1,z2,z10,z4,z5,z668,z6]),(0,[z1,z2,z4,z200,z5,z27,z6]),(0,[z1,z2,z669,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z146,z5,z6]),(0,[z1,z2,z10,z4,z5,z12,z6]),(0,[z1,z2,z175,z10,z255,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z670]),(0,[z1,z2,z671,z10,z4,z5,z6]),(0,[z1,z2,z236,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z118,z27,z6])],[(1,[z1,z2,z143,z10,z4,z6]),(0,[z1,z2,z10,z4,z5,z672,z6]),(0,[z1,z2,z673,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z674]),(0,[z1,z2,z10,z4,z675,z5,z6]),(1,[z1,z2,z10,z4,z5,z360]),(0,[z1,z2,z10,z4,z5,z183,z6]),(0,[z1,z2,z92,z4,z5,z27,z6]),(0,[z1,z2,z329,z8,z4,z5,z6])],[(0,[z1,z2,z10,z4,z676,z5,z6]),(0,[z1,z2,z677,z10,z4,z5,z6]),(0,[z1,z2,z10,z678,z4,z5,z6]),(0,[z1,z679,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z106,z128,z5,z6]),(0,[z1,z2,z10,z4,z42,z148,z6]),(0,[z1,z2,z680,z10,z4,z5,z6]),(0,[z1,z2,z681,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z682,z6]),(0,[z683,z1,z2,z10,z4,z5,z6])],[(0,[z684,z1,z2,z10,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z27,z6]),(0,[z198,z1,z2,z4,z5,z27,z6]),(0,[z1,z415,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z40,z13]),(0,[z1,z2,z10,z4,z5,z685,z6]),(0,[z1,z2,z10,z186,z5,z6,z91]),(1,[z1,z2,z10,z5,z447,z6])]],
   [[(0,[z1,z2,z10,z4,z5,z686,z6]),(0,[z1,z2,z10,z137,z128,z5,z6]),(0,[z1,z2,z10,z4,z245,z5,z6]),(0,[z657,z1,z2,z10,z4,z5,z6]),(0,[z1,z687,z2,z10,z4,z5,z6]),(0,[z1,z2,z25,z10,z137,z4,z5])],[(0,[z1,z86,z2,z10,z4,z5,z6]),(0,[z688,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z689,z10,z4,z5,z6]),(0,[z1,z2,z8,z137,z4,z5,z6]),(1,[z1,z2,z10,z4,z539,z6]),(1,[z1,z2,z4,z5,z362,z6])],[(0,[z1,z2,z10,z4,z690,z5,z6]),(0,[z1,z2,z10,z4,z5,z11,z118])],[],[(0,[z76,z1,z2,z10,z389,z5,z6]),(0,[z1,z691,z2,z10,z4,z5,z6]),(0,[z1,z352,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z5,z27,z682,z6]),(0,[z1,z2,z10,z4,z5,z6,z692])],[(1,[z1,z2,z10,z4,z5,z6]),(0,[z78,z198,z2,z10,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z27,z6]),(0,[z1,z103,z2,z10,z4,z5,z40]),(0,[z693,z1,z2,z10,z4,z5,z6])],[(0,[z76,z2,z87,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z694]),(0,[z1,z7,z2,z369,z4,z5,z6]),(0,[z1,z21,z2,z10,z4,z26,z6]),(0,[z1,z2,z10,z4,z5,z11,z6])],[(0,[z1,z2,z190,z10,z99,z4,z5]),(0,[z1,z2,z10,z4,z5,z616,z6]),(0,[z1,z10,z4,z5,z121,z173,z6]),(0,[z1,z2,z4,z5,z27,z6,z527])]],
   [[(0,[z1,z89,z2,z10,z106,z5,z6]),(0,[z1,z7,z2,z10,z4,z5,z199])],[(0,[z48,z1,z87,z10,z4,z5,z6]),(0,[z1,z2,z10,z695,z4,z5,z6]),(0,[z696,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z697,z6]),(0,[z1,z2,z10,z4,z698,z5,z6]),(0,[z1,z2,z92,z10,z4,z5,z6]),(0,[z1,z21,z2,z354,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z699,z6])],[(0,[z1,z2,z700,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z6,z701]),(0,[z1,z2,z10,z702,z4,z5,z6]),(1,[z1,z2,z384,z4,z5,z6]),(0,[z1,z2,z4,z60,z5,z27,z6]),(0,[z1,z2,z4,z5,z93,z27,z6]),(0,[z1,z2,z4,z5,z27,z538,z6]),(0,[z1,z2,z10,z4,z5,z118,z6]),(0,[z1,z2,z43,z4,z5,z6,z41])],[(0,[z1,z2,z10,z4,z5,z129,z6]),(0,[z1,z2,z703,z10,z4,z5,z6]),(0,[z1,z414,z2,z10,z4,z5,z6])],[(0,[z76,z59,z2,z10,z4,z5,z6]),(0,[z35,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z128,z4,z5,z27,z6]),(0,[z198,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z92,z214,z4,z5,z6])],[(0,[z704,z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z49,z4,z60,z5,z6]),(0,[z1,z2,z58,z4,z5,z27,z6])],[],[(0,[z1,z2,z10,z4,z171,z173,z6]),(0,[z1,z2,z10,z4,z705,z5,z6]),(0,[z706,z1,z2,z10,z4,z5,z6]),(1,[z1,z103,z10,z4,z5,z91]),(0,[z1,z2,z10,z4,z5,z447,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z402,z10,z4,z5])],[(0,[z1,z2,z10,z389,z5,z6]),(0,[z1,z2,z3,z4,z321,z6]),(0,[z452,z2,z10,z4,z5,z41]),(0,[z1,z2,z4,z5,z707,z237])],[(0,[z1,z2,z708,z4,z5,z6]),(0,[z1,z2,z10,z709,z4,z5]),(0,[z1,z103,z10,z4,z102,z91]),(0,[z1,z2,z92,z4,z185,z6])],[(0,[z1,z2,z3,z4,z291,z6]),(0,[z2,z4,z5,z180,z183,z6]),(0,[z1,z2,z8,z710,z5,z6])],[(0,[z1,z2,z4,z5,z711,z6]),(0,[z540,z2,z99,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z712]),(0,[z1,z2,z713,z4,z5,z6]),(0,[z160,z1,z10,z4,z5,z40]),(0,[z1,z2,z4,z5,z714,z6]),(0,[z1,z2,z10,z4,z5,z715]),(0,[z1,z2,z622,z10,z137,z5])],[(0,[z1,z2,z10,z4,z716,z6]),(0,[z1,z2,z190,z4,z5,z27]),(0,[z1,z717,z10,z4,z5,z6]),(0,[z1,z2,z4,z718,z5,z6]),(0,[z1,z2,z4,z320,z5,z27]),(0,[z78,z2,z4,z148,z27,z6]),(0,[z0,z2,z3,z4,z5,z12]),(0,[z1,z2,z31,z4,z321,z6]),(0,[z1,z2,z10,z4,z5,z719])],[(0,[z1,z2,z151,z4,z5,z6]),(0,[z1,z2,z10,z4,z720,z6]),(0,[z1,z2,z721,z4,z5,z6]),(0,[z59,z66,z2,z10,z4,z5]),(0,[z1,z2,z4,z5,z722,z6]),(0,[z1,z2,z723,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z724]),(0,[z1,z2,z10,z4,z5,z725]),(0,[z1,z2,z31,z4,z291,z6]),(0,[z657,z2,z4,z5,z616,z6])],[(0,[z1,z156,z19,z4,z5,z6]),(0,[z1,z10,z726,z22,z5,z6]),(0,[z693,z1,z2,z8,z4,z5])],[(0,[z1,z2,z10,z727,z5,z6]),(0,[z1,z2,z728,z4,z5,z6]),(0,[z1,z2,z175,z378,z60,z6]),(0,[z1,z2,z8,z137,z126,z5]),(0,[z1,z2,z316,z5,z45,z6])],[(0,[z1,z2,z10,z4,z729,z61]),(0,[z1,z730,z2,z10,z4,z5]),(0,[z1,z2,z10,z137,z539,z41])],[(0,[z1,z2,z10,z4,z731,z6]),(0,[z1,z2,z10,z4,z5,z732]),(0,[z1,z2,z4,z94,z5,z129]),(0,[z2,z10,z4,z733,z173,z6]),(0,[z1,z2,z8,z4,z5,z638]),(0,[z1,z2,z4,z734,z5,z6])],[(0,[z1,z2,z8,z190,z4,z5]),(0,[z615,z2,z10,z146,z5,z6]),(0,[z1,z2,z10,z186,z42,z5]),(0,[z1,z2,z5,z330,z27,z6])],[(0,[z76,z87,z10,z4,z5,z344]),(0,[z1,z475,z49,z4,z5,z6]),(0,[z1,z2,z369,z154,z5,z6]),(0,[z1,z2,z9,z214,z4,z6])],[(0,[z1,z2,z364,z4,z5,z417]),(0,[z1,z2,z735,z10,z4,z5]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z737]),(0,[z1,z2,z10,z4,z738,z6]),(0,[z1,z2,z25,z10,z4,z719])],[(0,[z1,z2,z364,z4,z347,z6]),(0,[z684,z59,z2,z10,z4,z5]),(0,[z0,z2,z661,z10,z4,z5]),(0,[z1,z2,z739,z4,z5,z6])]],
   [[(0,[z1,z2,z10,z4,z5,z740])],[(0,[z1,z2,z10,z741,z5,z6]),(0,[z1,z2,z10,z5,z742,z6]),(0,[z1,z2,z743,z4,z5,z6])],[(0,[z1,z2,z744,z4,z5,z6]),(0,[z1,z2,z10,z186,z5,z6])],[(0,[z1,z2,z10,z4,z5,z745]),(0,[z654,z1,z10,z4,z5,z40]),(0,[z1,z104,z19,z4,z5,z15]),(0,[z1,z2,z161,z404,z4,z5])],[(0,[z1,z2,z4,z5,z746,z6]),(0,[z144,z2,z10,z747,z5,z6]),(0,[z1,z2,z8,z5,z363,z6]),(0,[z1,z2,z10,z126,z448,z5]),(0,[z1,z2,z10,z137,z142,z41])],[(0,[z0,z1,z2,z8,z4,z5]),(0,[z1,z2,z10,z4,z130,z719])],[(0,[z1,z2,z10,z4,z5,z748]),(0,[z59,z1,z2,z43,z4,z5])],[(0,[z1,z2,z749,z4,z5,z6]),(0,[z1,z2,z750,z4,z5,z6]),(0,[z1,z2,z8,z154,z5,z6]),(1,[z1,z2,z4,z751,z6])],[(0,[z76,z87,z10,z4,z5,z6]),(0,[z1,z2,z752,z4,z5,z6]),(0,[z2,z10,z4,z5,z6,z753]),(0,[z1,z2,z10,z4,z5,z754]),(0,[z1,z2,z10,z4,z755,z5]),(0,[z1,z2,z244,z4,z5,z39])],[(0,[z1,z2,z4,z291,z27,z6]),(0,[z1,z2,z756,z4,z5,z39]),(0,[z1,z2,z757,z4,z5,z6])],[(0,[z1,z2,z758,z10,z5,z6]),(0,[z2,z759,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z760,z360]),(0,[z1,z295,z10,z4,z5,z40])],[(0,[z1,z2,z761,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z6]),(0,[z1,z2,z364,z4,z227,z6]),(0,[z1,z2,z762,z10,z4,z6]),(0,[z59,z0,z2,z8,z4,z5]),(0,[z2,z10,z763,z4,z5,z6]),(0,[z1,z2,z214,z4,z387,z6]),(0,[z1,z2,z264,z5,z362,z6])],[(0,[z1,z2,z10,z764,z5,z6]),(0,[z1,z2,z201,z4,z5,z6]),(0,[z481,z2,z10,z146,z5,z6]),(0,[z452,z2,z10,z4,z5,z12]),(0,[z1,z2,z765,z4,z5,z6])],[(0,[z1,z7,z10,z154,z171,z6]),(0,[z1,z2,z420,z4,z5,z91])],[(0,[z358,z2,z10,z4,z173,z6]),(0,[z1,z2,z4,z44,z180,z6])]],
   [[(0,[z1,z2,z10,z4,z766,z6])],[(0,[z317,z1,z4,z340,z5,z6]),(0,[z1,z2,z4,z5,z427,z27])],[(0,[z1,z2,z767,z4,z5,z6]),(0,[z1,z2,z768,z4,z5,z6]),(0,[z1,z2,z769,z150,z4,z5])],[(0,[z1,z2,z10,z770,z5,z6]),(0,[z1,z2,z771,z10,z4,z6]),(0,[z772,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z760,z6]),(0,[z1,z2,z10,z186,z44,z6]),(0,[z1,z2,z8,z4,z378,z6])],[(0,[z1,z2,z25,z10,z186,z5]),(0,[z1,z2,z10,z4,z5,z773])],[(0,[z1,z132,z355,z2,z5,z6]),(0,[z1,z355,z2,z8,z5,z6]),(0,[z1,z2,z774,z4,z5,z6]),(0,[z1,z89,z339,z10,z5,z6]),(0,[z1,z2,z10,z4,z775,z6])],[(0,[z1,z2,z776,z4,z5,z6]),(0,[z1,z2,z170,z10,z4,z5]),(0,[z1,z2,z4,z5,z27,z61]),(0,[z1,z2,z10,z4,z5,z777]),(0,[z1,z2,z10,z4,z5,z707]),(0,[z1,z2,z778,z4,z5,z6])],[(0,[z1,z2,z779,z10,z4,z5]),(0,[z1,z353,z4,z5,z292,z6]),(0,[z1,z2,z10,z4,z5,z11])],[(0,[z1,z2,z780,z10,z4,z5]),(0,[z1,z2,z781,z10,z4,z5]),(0,[z1,z2,z244,z4,z5,z6]),(0,[z1,z2,z4,z5,z180,z6]),(0,[z1,z2,z4,z5,z782,z6]),(0,[z1,z2,z10,z4,z5,z783])],[(0,[z1,z10,z4,z5,z6,z784]),(0,[z0,z2,z10,z446,z5,z12]),(0,[z1,z2,z756,z4,z5,z6]),(0,[z1,z2,z785,z4,z5,z6]),(0,[z1,z21,z2,z175,z92,z6])],[(0,[z1,z21,z2,z10,z662,z6]),(0,[z1,z2,z786,z4,z5,z6]),(0,[z1,z2,z62,z10,z4,z102]),(0,[z1,z2,z8,z137,z400,z5])],[(0,[z1,z2,z787,z4,z5,z6]),(0,[z1,z2,z788,z4,z5,z6]),(0,[z789,z2,z10,z4,z5,z6]),(0,[z1,z2,z92,z4,z223,z5]),(0,[z1,z21,z2,z10,z109,z118])],[(0,[z88,z2,z8,z128,z5,z6])],[(0,[z76,z143,z87,z10,z4,z6]),(0,[z1,z2,z36,z375,z5,z6]),(0,[z1,z2,z4,z5,z790,z6]),(0,[z1,z2,z10,z4,z791,z6]),(0,[z1,z2,z116,z5,z27,z6]),(0,[z1,z2,z792,z4,z5,z6])],[(0,[z1,z2,z10,z793,z5,z6]),(0,[z1,z2,z10,z794,z5,z6]),(0,[z1,z2,z10,z795,z5,z6])],[(0,[z1,z2,z10,z796,z4,z5]),(0,[z1,z2,z797,z4,z5,z6]),(0,[z1,z798,z2,z10,z4,z6])]],
   [[(0,[z2,z10,z4,z5,z12,z586])],[(0,[z1,z2,z799,z4,z5,z6]),(0,[z88,z2,z10,z489,z5,z6]),(0,[z1,z2,z161,z5,z6,z527]),(0,[z1,z2,z10,z126,z5,z90])],[(0,[z1,z2,z800,z4,z5,z6]),(0,[z160,z1,z532,z10,z4,z5])],[(0,[z1,z2,z801,z4,z5,z6])],[(0,[z1,z2,z802,z4,z5,z6]),(0,[z1,z2,z10,z803,z5,z6]),(0,[z1,z2,z4,z5,z180,z15])],[(0,[z452,z2,z10,z4,z5,z417]),(0,[z1,z2,z10,z804,z5,z6]),(0,[z59,z2,z10,z4,z5,z13]),(0,[z1,z2,z805,z4,z5,z6])],[(0,[z1,z2,z10,z4,z806,z6]),(0,[z1,z2,z4,z5,z27,z266]),(0,[z1,z2,z807,z10,z4,z5]),(0,[z1,z2,z8,z126,z4,z5]),(0,[z1,z21,z2,z10,z11,z118]),(0,[z1,z2,z10,z4,z808,z5])],[(0,[z88,z2,z10,z128,z5,z129]),(0,[z1,z2,z49,z4,z5,z105]),(0,[z809,z2,z10,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z810]),(0,[z1,z352,z19,z4,z5,z6]),(0,[z1,z2,z25,z4,z130,z27]),(0,[z1,z2,z10,z26,z224,z6])],[(0,[z1,z2,z364,z531,z5,z6])],[(0,[z1,z2,z811,z4,z5,z6]),(1,[z1,z2,z8,z186,z5])],[(0,[z1,z10,z4,z812,z5,z6]),(0,[z563,z1,z2,z8,z4,z5])],[(0,[z1,z2,z4,z5,z6,z813]),(0,[z1,z2,z62,z10,z37,z5]),(0,[z1,z2,z4,z200,z6,z530])],[(0,[z1,z814,z2,z10,z5,z6]),(0,[z0,z2,z4,z5,z27,z12])],[(0,[z1,z2,z10,z4,z5,z815]),(0,[z1,z2,z5,z447,z180,z6]),(0,[z1,z21,z2,z10,z118,z6])],[(0,[z1,z132,z2,z170,z4,z5]),(0,[z1,z2,z8,z4,z5,z586]),(0,[z452,z2,z62,z10,z4,z5]),(0,[z1,z21,z2,z10,z334,z6]),(1,[z1,z2,z10,z5,z816]),(0,[z1,z2,z4,z817,z5,z6])]],
   [[(0,[z1,z2,z143,z4,z27,z6]),(0,[z1,z2,z206,z4,z5,z40]),(0,[z63,z1,z8,z4,z107,z6])],[(0,[z1,z2,z10,z4,z42,z199])],[(0,[z1,z2,z10,z4,z42,z502]),(0,[z1,z2,z818,z4,z5,z6]),(0,[z1,z2,z8,z10,z37,z5]),(0,[z2,z10,z4,z5,z6,z819]),(0,[z1,z2,z4,z5,z820,z6])],[(0,[z1,z2,z821,z4,z5,z6]),(0,[z1,z2,z4,z822,z5,z6]),(0,[z1,z2,z823,z4,z5,z6]),(0,[z1,z2,z384,z116,z5,z6]),(0,[z1,z824,z2,z4,z5,z6])],[(0,[z1,z2,z391,z60,z5,z6]),(0,[z1,z2,z825,z4,z5,z6]),(0,[z1,z2,z10,z4,z719,z6])],[(0,[z76,z87,z151,z4,z5,z6]),(0,[z2,z10,z4,z148,z733,z6]),(0,[z1,z2,z826,z4,z5,z6]),(0,[z452,z2,z8,z10,z4,z5])],[],[(0,[z1,z2,z10,z4,z827,z6]),(0,[z1,z2,z49,z404,z4,z5]),(0,[z1,z2,z4,z5,z27,z105]),(0,[z452,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z52,z513,z6]),(1,[z1,z2,z10,z137,z142])],[(0,[z1,z2,z828,z4,z5,z6]),(0,[z1,z352,z10,z4,z5,z40]),(0,[z1,z2,z10,z4,z5,z829]),(0,[z1,z2,z8,z52,z26,z6]),(0,[z1,z2,z8,z4,z288,z5])],[(0,[z76,z111,z87,z10,z5,z6]),(0,[z1,z2,z4,z5,z830,z6]),(0,[z1,z2,z831,z10,z4,z5]),(0,[z1,z2,z8,z4,z5,z133])],[(0,[z1,z2,z364,z4,z5,z344]),(0,[z1,z2,z8,z4,z5,z686]),(0,[z1,z104,z19,z4,z5,z6]),(0,[z1,z2,z832,z4,z5,z6]),(0,[z1,z2,z10,z5,z833,z6])],[(0,[z1,z2,z834,z4,z5,z6]),(0,[z1,z2,z10,z835,z4,z5]),(0,[z1,z2,z836,z4,z5,z6]),(0,[z1,z2,z837,z4,z5,z6])],[(0,[z1,z2,z838,z4,z5,z6]),(0,[z0,z2,z31,z4,z5,z12]),(0,[z1,z2,z10,z4,z5,z839]),(0,[z1,z2,z10,z840,z4,z5])],[(0,[z139,z120,z1,z2,z10,z4])],[(0,[z1,z2,z402,z10,z4,z130])],[(0,[z76,z59,z2,z8,z4,z5]),(0,[z1,z2,z391,z141,z10,z5]),(0,[z1,z21,z2,z118,z27,z6])]],
   [[(0,[z1,z2,z4,z5,z841,z6]),(0,[z1,z2,z8,z4,z495,z5])],[(0,[z1,z2,z10,z842,z5,z6]),(0,[z1,z2,z4,z5,z843,z342]),(0,[z1,z2,z4,z5,z27,z342])],[(0,[z1,z2,z10,z4,z5,z844]),(0,[z1,z2,z62,z3,z4,z5]),(0,[z1,z2,z10,z4,z845,z6]),(0,[z1,z2,z10,z5,z330,z6])],[(0,[z1,z2,z36,z432,z5,z6]),(0,[z1,z2,z846,z4,z5,z6]),(0,[z1,z2,z847,z4,z5,z6])],[],[(0,[z1,z2,z4,z20,z223,z5])],[(0,[z1,z2,z10,z4,z848,z6]),(0,[z1,z2,z256,z4,z5,z6])],[(0,[z1,z2,z849,z4,z5,z6]),(0,[z1,z2,z190,z10,z4,z5]),(0,[z160,z1,z254,z4,z5,z40]),(0,[z1,z2,z4,z539,z27,z6])],[(0,[z1,z2,z10,z5,z850,z6]),(0,[z1,z2,z8,z3,z4,z5]),(0,[z1,z2,z4,z5,z714,z91]),(0,[z160,z1,z10,z4,z5,z737]),(0,[z1,z2,z10,z5,z816,z41])],[(0,[z1,z2,z4,z5,z851,z6]),(0,[z1,z467,z49,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z199])],[],[(0,[z139,z1,z111,z2,z10,z6]),(0,[z1,z2,z10,z4,z5,z852]),(0,[z1,z2,z853,z4,z5,z6]),(0,[z247,z1,z2,z8,z4,z5]),(0,[z317,z1,z415,z10,z5,z6]),(0,[z1,z2,z854,z4,z5,z6]),(0,[z1,z7,z4,z171,z27,z6]),(0,[z1,z2,z8,z5,z447,z6]),(0,[z1,z2,z92,z150,z4,z6])],[(0,[z1,z355,z2,z170,z10,z5]),(0,[z1,z2,z8,z125,z4,z5])],[(0,[z1,z2,z855,z4,z5,z6]),(0,[z1,z2,z856,z4,z5,z6]),(0,[z1,z21,z2,z214,z36,z6]),(0,[z1,z2,z4,z5,z54,z27]),(0,[z1,z2,z8,z4,z539,z6])],[(0,[z1,z2,z214,z4,z20,z6]),(0,[z1,z2,z43,z4,z142,z6])],[(0,[z580,z1,z2,z8,z4,z5]),(0,[z2,z857,z10,z4,z5,z6]),(0,[z1,z2,z213,z4,z5,z6]),(0,[z1,z2,z4,z142,z6,z250])]],
   [[(0,[z452,z2,z10,z4,z5,z90])],[(0,[z858,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z5,z90,z694]),(0,[z1,z2,z391,z10,z5,z6]),(0,[z1,z2,z256,z4,z5,z11])],[(0,[z1,z2,z10,z4,z5,z859])],[(0,[z1,z860,z2,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z861]),(0,[z1,z2,z10,z223,z5,z330])],[(0,[z1,z2,z10,z4,z862,z5]),(0,[z611,z2,z98,z4,z5,z6]),(0,[z59,z1,z2,z420,z4,z5]),(0,[z1,z2,z10,z4,z5,z863]),(0,[z1,z2,z175,z624,z5,z6]),(0,[z1,z2,z8,z4,z5,z169])],[(0,[z0,z2,z568,z10,z4,z5])],[(0,[z1,z2,z8,z4,z5,z299]),(0,[z1,z2,z402,z10,z4,z321]),(0,[z864,z2,z10,z4,z5,z6]),(0,[z544,z1,z2,z8,z4,z5]),(0,[z1,z2,z9,z36,z10,z6]),(0,[z1,z2,z8,z4,z142,z6])],[(0,[z1,z2,z865,z4,z5,z6]),(0,[z1,z10,z4,z5,z6,z866]),(0,[z1,z2,z10,z4,z5,z867]),(0,[z63,z408,z1,z10,z4,z6])],[(0,[z1,z86,z2,z143,z4,z6]),(0,[z1,z2,z868,z4,z5,z6]),(0,[z1,z2,z869,z4,z5,z6]),(0,[z1,z2,z10,z4,z130,z199]),(0,[z1,z2,z4,z102,z27,z6]),(0,[z1,z2,z10,z264,z42,z6])],[(0,[z1,z2,z10,z4,z44,z199])],[(0,[z1,z103,z8,z4,z5,z91])],[(0,[z1,z2,z8,z4,z5,z377]),(0,[z1,z10,z4,z5,z40,z737]),(0,[z242,z1,z2,z8,z4,z5])],[(0,[z120,z1,z2,z8,z4,z5]),(0,[z35,z2,z423,z4,z5,z6]),(0,[z870,z1,z2,z10,z4,z5]),(0,[z1,z7,z384,z4,z171,z6]),(0,[z1,z2,z214,z4,z245,z6])],[(0,[z1,z2,z871,z4,z5,z6]),(0,[z35,z2,z190,z99,z4,z5]),(0,[z1,z2,z8,z4,z5,z345]),(0,[z1,z2,z388,z4,z42,z5])],[(0,[z1,z2,z254,z4,z5,z6]),(0,[z1,z2,z4,z5,z872,z6]),(0,[z1,z2,z873,z8,z5,z6])]],
   [[(0,[z1,z10,z4,z5,z874,z6]),(0,[z1,z2,z10,z102,z447,z6]),(0,[z1,z2,z36,z4,z223,z5]),(0,[z1,z2,z43,z126,z4,z5])],[(0,[z1,z2,z10,z875,z4,z5]),(0,[z1,z2,z876,z4,z5,z6])],[(0,[z1,z2,z10,z877,z5,z6]),(0,[z1,z2,z8,z221,z4,z5])],[(0,[z1,z2,z4,z5,z878,z6]),(0,[z1,z2,z8,z4,z5,z694]),(0,[z1,z2,z10,z879,z5,z6]),(0,[z1,z2,z8,z10,z4,z102])],[(0,[z1,z880,z2,z4,z5,z6]),(0,[z1,z2,z881,z10,z4,z6]),(0,[z1,z2,z388,z4,z5,z6]),(0,[z1,z2,z10,z4,z751,z6]),(0,[z1,z2,z10,z833,z118,z6])],[(0,[z1,z2,z882,z10,z4,z5]),(0,[z1,z2,z10,z4,z5,z883]),(0,[z1,z2,z4,z5,z884,z6]),(0,[z1,z2,z4,z5,z885,z6]),(0,[z1,z2,z10,z5,z90,z816])],[(0,[z1,z2,z886,z4,z5,z6]),(0,[z78,z2,z10,z4,z733,z6]),(0,[z1,z219,z2,z8,z4,z5]),(0,[z1,z2,z137,z5,z250,z41])],[(0,[z1,z2,z10,z887,z5,z6]),(0,[z1,z2,z402,z10,z4,z42]),(0,[z1,z2,z10,z154,z42,z6]),(0,[z1,z2,z214,z4,z751,z6])],[(0,[z1,z2,z4,z94,z5,z6]),(0,[z1,z2,z532,z8,z4,z5])],[(0,[z1,z2,z8,z307,z4,z5]),(0,[z1,z21,z2,z8,z137,z5]),(0,[z888,z2,z10,z4,z5,z6])],[(0,[z1,z2,z3,z37,z5,z6]),(0,[z1,z2,z10,z4,z5,z889])],[(0,[z1,z2,z10,z710,z5,z6]),(0,[z1,z2,z10,z264,z42,z5])],[(0,[z1,z2,z890,z4,z5,z6]),(0,[z2,z10,z4,z5,z753,z13]),(0,[z0,z1,z2,z8,z4,z321]),(0,[z1,z2,z4,z5,z119,z6])],[(0,[z1,z2,z364,z389,z5,z6]),(0,[z1,z891,z2,z4,z320,z5]),(0,[z1,z2,z10,z4,z42,z321]),(0,[z1,z2,z10,z4,z142,z40]),(0,[z892,z2,z10,z4,z5,z6])],[(0,[z2,z98,z759,z4,z5,z6]),(0,[z1,z2,z31,z37,z5,z6]),(0,[z1,z2,z893,z4,z5,z6]),(0,[z1,z2,z10,z137,z4,z142])],[(0,[z1,z2,z894,z4,z5,z6]),(0,[z1,z2,z4,z5,z895,z6])]],
   [[(0,[z1,z2,z10,z896,z5,z6]),(0,[z127,z2,z759,z4,z5,z6]),(0,[z198,z2,z10,z310,z173,z6]),(0,[z1,z897,z2,z10,z5,z6]),(0,[z2,z898,z10,z4,z5,z6]),(0,[z1,z2,z8,z4,z102,z6]),(0,[z1,z2,z9,z10,z96,z4])],[(0,[z1,z103,z10,z4,z5,z737]),(0,[z1,z2,z4,z5,z899,z6]),(0,[z1,z2,z8,z109,z4,z5]),(0,[z1,z2,z4,z142,z27,z6]),(0,[z1,z2,z10,z264,z5,z6]),(0,[z1,z2,z10,z52,z257,z6])],[(0,[z1,z73,z197,z4,z5,z6]),(0,[z1,z2,z900,z4,z5,z6]),(0,[z59,z2,z243,z10,z4,z5]),(0,[z1,z453,z10,z4,z5,z91]),(0,[z1,z2,z8,z901,z4,z5])],[(0,[z1,z2,z10,z4,z902,z6]),(0,[z1,z2,z4,z903,z5,z6]),(0,[z1,z2,z8,z116,z5,z6])],[],[(0,[z1,z2,z4,z5,z27,z417]),(0,[z1,z2,z10,z4,z904,z5]),(0,[z1,z2,z10,z5,z905,z6]),(0,[z1,z2,z8,z138,z4,z5])],[(0,[z139,z1,z2,z170,z10,z4]),(0,[z1,z2,z10,z5,z906,z6]),(0,[z1,z2,z10,z154,z5,z360])],[(0,[z1,z2,z10,z4,z907,z6]),(0,[z1,z2,z10,z4,z833,z6])],[(0,[z1,z2,z10,z908,z5,z6])],[],[(0,[z120,z1,z355,z2,z10,z5]),(0,[z88,z2,z10,z747,z5,z6]),(0,[z1,z7,z10,z116,z171,z6])],[(0,[z1,z2,z10,z4,z5,z909])],[(0,[z1,z2,z10,z5,z910,z6]),(0,[z144,z2,z8,z146,z5,z6]),(0,[z1,z2,z8,z357,z4,z5]),(0,[z1,z2,z10,z5,z363,z6])],[(0,[z1,z86,z2,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z911]),(0,[z1,z2,z4,z5,z11,z27])],[(0,[z1,z2,z10,z4,z5,z912]),(0,[z127,z2,z4,z5,z682,z6])],[(0,[z1,z2,z10,z4,z913,z6]),(0,[z1,z2,z914,z4,z5,z6]),(0,[z1,z2,z10,z154,z5,z6]),(0,[z1,z2,z8,z4,z42,z164])]],
   [[(0,[z1,z2,z10,z4,z5,z915]),(0,[z1,z2,z4,z340,z5,z6]),(0,[z1,z2,z175,z96,z60,z5])],[(0,[z1,z2,z391,z92,z5,z6]),(0,[z1,z2,z10,z264,z130,z6])],[(0,[z1,z2,z8,z4,z102,z5]),(0,[z1,z2,z916,z4,z5,z6])],[(0,[z1,z2,z769,z10,z4,z5])],[(0,[z1,z2,z62,z10,z4,z291]),(0,[z1,z2,z10,z4,z5,z917]),(0,[z1,z2,z36,z150,z5,z6]),(0,[z1,z2,z4,z20,z457,z6])],[(0,[z1,z2,z918,z4,z5,z6]),(0,[z1,z2,z8,z919,z5,z6]),(0,[z1,z2,z920,z10,z4,z5])],[(0,[z127,z1,z2,z210,z4,z5]),(0,[z1,z2,z10,z4,z5,z921]),(0,[z1,z2,z10,z4,z922,z6]),(0,[z1,z2,z8,z137,z5,z41]),(0,[z1,z2,z923,z4,z5,z6])],[(0,[z144,z293,z2,z10,z5,z6]),(0,[z1,z2,z404,z4,z5,z93]),(0,[z1,z2,z43,z4,z539,z6])],[(0,[z1,z2,z364,z4,z5,z6]),(0,[z1,z2,z8,z4,z471,z5]),(0,[z1,z2,z25,z388,z4,z5])],[(0,[z1,z2,z10,z4,z6,z924]),(0,[z452,z2,z552,z4,z5,z6]),(0,[z1,z2,z8,z631,z4,z5])],[(0,[z449,z1,z2,z8,z4,z5]),(0,[z1,z2,z8,z10,z4,z291]),(0,[z1,z2,z10,z4,z5,z925])],[(0,[z0,z1,z2,z206,z4,z5]),(0,[z1,z2,z10,z4,z5,z926]),(0,[z452,z2,z8,z4,z5,z91]),(0,[z1,z2,z10,z4,z378,z6]),(0,[z1,z2,z391,z20,z5,z6])],[(0,[z1,z927,z10,z4,z5,z6]),(0,[z1,z2,z186,z5,z180,z6]),(0,[z1,z2,z10,z928,z4,z5])],[(0,[z1,z2,z10,z4,z5,z929]),(0,[z1,z2,z10,z5,z930,z6]),(0,[z1,z2,z391,z92,z4,z6]),(0,[z1,z276,z4,z5,z538,z6])],[(0,[z198,z2,z8,z4,z173,z6]),(0,[z1,z2,z25,z10,z4,z321])],[(0,[z1,z2,z10,z931,z5,z6]),(0,[z1,z10,z4,z5,z932,z6]),(0,[z1,z933,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z934]),(0,[z1,z2,z10,z154,z130,z6]),(0,[z1,z480,z10,z4,z5,z91])]],
   [[(0,[z317,z1,z4,z5,z27,z6]),(0,[z1,z2,z4,z935,z5,z6]),(0,[z1,z2,z391,z5,z27,z6])],[(0,[z1,z2,z36,z18,z5,z6])],[(0,[z1,z2,z206,z4,z5,z6]),(0,[z0,z68,z2,z10,z4,z5]),(0,[z1,z2,z10,z137,z400,z5]),(0,[z1,z21,z2,z256,z10,z6])],[(0,[z1,z2,z143,z8,z4,z6]),(0,[z1,z2,z936,z4,z5,z6]),(0,[z1,z21,z2,z10,z137,z42])],[(0,[z0,z2,z10,z4,z5,z479]),(0,[z63,z1,z4,z107,z27,z6])],[(0,[z1,z2,z8,z4,z5,z172]),(0,[z198,z415,z2,z10,z173,z6])],[(0,[z1,z2,z10,z937,z5,z6]),(0,[z1,z2,z10,z4,z5,z753]),(0,[z1,z2,z10,z4,z5,z938]),(0,[z1,z2,z137,z5,z27,z41])],[(0,[z1,z2,z10,z4,z939,z6]),(0,[z1,z2,z10,z4,z940,z6]),(0,[z1,z2,z556,z4,z5,z40]),(0,[z1,z2,z941,z4,z5,z6])],[(0,[z1,z2,z942,z4,z5,z417]),(0,[z1,z2,z10,z943,z5,z6]),(0,[z1,z2,z944,z4,z5,z6])],[(0,[z1,z2,z10,z5,z90,z61]),(0,[z1,z945,z10,z4,z5,z6]),(0,[z1,z38,z22,z5,z27,z6]),(0,[z63,z1,z2,z8,z4,z42])],[(0,[z2,z10,z4,z946,z5,z6]),(0,[z1,z2,z947,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z250]),(0,[z1,z2,z391,z92,z93,z6])],[(0,[z1,z2,z4,z948,z5,z6]),(0,[z1,z2,z391,z36,z5,z6])],[(0,[z1,z2,z8,z4,z588,z5]),(0,[z1,z2,z8,z4,z223,z5])],[(0,[z1,z2,z10,z4,z5,z949]),(0,[z1,z2,z10,z4,z5,z950]),(0,[z1,z2,z552,z5,z447,z6]),(0,[z657,z1,z2,z8,z4,z5])],[(0,[z1,z2,z951,z4,z5,z6]),(0,[z952,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z953,z6])],[(0,[z1,z2,z954,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z955]),(0,[z1,z2,z8,z5,z447,z91])]],
   [[(0,[z1,z2,z10,z956,z5,z6]),(0,[z1,z2,z957,z4,z5,z6]),(0,[z59,z1,z2,z10,z4,z142])],[(0,[z59,z2,z10,z4,z510,z5]),(0,[z2,z10,z4,z5,z958,z6])],[(0,[z1,z2,z531,z5,z27,z6]),(0,[z1,z2,z10,z4,z5,z959]),(0,[z1,z21,z2,z354,z118,z6])],[(0,[z1,z86,z355,z2,z5,z6]),(0,[z1,z2,z10,z960,z5,z6]),(0,[z0,z1,z2,z8,z446,z5])],[(0,[z1,z2,z10,z961,z5,z6]),(0,[z1,z2,z10,z4,z5,z962]),(0,[z160,z1,z4,z5,z27,z40]),(0,[z1,z21,z2,z10,z185,z6])],[(0,[z88,z2,z128,z94,z5,z6]),(0,[z1,z4,z5,z121,z27,z6]),(0,[z0,z1,z2,z8,z37,z5]),(0,[z1,z2,z963,z4,z5,z6]),(0,[z452,z2,z10,z186,z5,z6]),(0,[z1,z2,z10,z196,z5,z90])],[(0,[z1,z2,z170,z8,z4,z5]),(0,[z1,z2,z964,z4,z5,z6])],[(0,[z0,z2,z10,z4,z321,z12]),(0,[z1,z2,z965,z4,z5,z6])],[(0,[z1,z2,z10,z446,z5,z6]),(0,[z1,z2,z4,z966,z5,z6]),(0,[z63,z1,z10,z4,z107,z6]),(0,[z1,z2,z36,z443,z5,z6])],[(0,[z1,z967,z10,z4,z5,z6]),(0,[z0,z2,z10,z4,z291,z12]),(0,[z0,z2,z10,z4,z5,z753]),(0,[z452,z2,z10,z4,z42,z5])],[(0,[z1,z2,z310,z5,z27,z6]),(0,[z1,z2,z8,z196,z4,z5]),(0,[z1,z2,z175,z404,z60,z5]),(0,[z1,z2,z4,z968,z5,z6])],[(0,[z1,z2,z10,z969,z5,z6]),(0,[z1,z2,z4,z347,z27,z6]),(0,[z1,z2,z970,z10,z4,z6]),(0,[z1,z2,z8,z4,z5,z61]),(0,[z1,z2,z10,z4,z971,z61]),(0,[z1,z415,z2,z201,z5,z6]),(0,[z1,z89,z2,z8,z137,z5]),(0,[z1,z2,z96,z4,z5,z27])],[(0,[z63,z1,z10,z4,z347,z6]),(0,[z1,z2,z4,z5,z27,z39]),(0,[z1,z2,z369,z116,z5,z6])],[(0,[z1,z2,z972,z4,z5,z6]),(0,[z1,z10,z4,z726,z5,z6]),(0,[z1,z103,z552,z4,z5,z91]),(0,[z1,z2,z8,z973,z5,z6])],[(0,[z1,z2,z974,z4,z5,z6]),(0,[z1,z2,z10,z4,z975,z5])],[(0,[z452,z2,z10,z4,z5,z6]),(0,[z1,z10,z4,z976,z5,z6]),(0,[z1,z2,z977,z10,z4,z6]),(0,[z1,z798,z2,z8,z4,z6])]],
   [[(0,[z1,z2,z4,z5,z978,z6]),(0,[z1,z2,z10,z4,z5,z979]),(0,[z1,z2,z980,z10,z4,z5]),(0,[z1,z2,z4,z981,z5,z6]),(0,[z1,z2,z10,z982,z5,z6]),(0,[z1,z2,z10,z52,z26,z6])],[(0,[z1,z2,z4,z5,z27,z344]),(0,[z120,z1,z2,z871,z4,z5]),(0,[z1,z983,z2,z10,z5,z6]),(0,[z88,z2,z397,z128,z5,z6]),(0,[z198,z248,z2,z10,z4,z6]),(0,[z1,z2,z984,z4,z5,z6])],[(0,[z59,z2,z10,z4,z5,z417]),(0,[z1,z2,z10,z5,z985,z6]),(0,[z1,z2,z8,z96,z4,z5])],[(0,[z1,z2,z4,z5,z27,z360]),(0,[z1,z2,z4,z44,z27,z6]),(0,[z1,z2,z150,z4,z5,z6])],[(0,[z35,z1,z2,z404,z4,z5]),(0,[z1,z2,z402,z836,z4,z5]),(0,[z271,z2,z117,z4,z5,z6])],[(0,[z1,z2,z8,z5,z986,z6]),(0,[z1,z2,z62,z234,z4,z5]),(0,[z1,z2,z987,z4,z5,z6])],[(0,[z1,z2,z988,z4,z5,z6]),(0,[z1,z2,z989,z4,z5,z6]),(0,[z1,z2,z4,z5,z990,z6])],[(1,[z1,z21,z2,z256,z6])],[(0,[z76,z120,z87,z10,z4,z5]),(0,[z1,z2,z8,z141,z4,z5]),(0,[z1,z2,z25,z10,z4,z130])],[(0,[z120,z1,z132,z2,z4,z5]),(0,[z1,z2,z991,z4,z5,z6]),(0,[z88,z559,z2,z10,z5,z6])],[(0,[z1,z2,z4,z5,z992,z6]),(0,[z1,z2,z4,z5,z993,z39]),(0,[z1,z2,z10,z44,z447,z6])],[(0,[z1,z2,z4,z5,z994,z6]),(0,[z1,z2,z316,z60,z5,z6]),(0,[z1,z2,z8,z4,z995,z6]),(0,[z1,z2,z8,z234,z4,z5]),(0,[z1,z2,z62,z213,z4,z5])],[(0,[z1,z2,z4,z5,z27,z6]),(0,[z2,z759,z99,z4,z5,z6]),(0,[z996,z2,z10,z4,z5,z6]),(0,[z1,z2,z4,z5,z843,z6]),(0,[z1,z38,z10,z726,z5,z6]),(0,[z1,z2,z10,z154,z5,z199]),(0,[z1,z21,z2,z119,z118,z6]),(0,[z1,z2,z984,z4,z5,z11])],[(0,[z1,z86,z2,z170,z4,z5]),(0,[z1,z2,z10,z484,z5,z90]),(0,[z1,z2,z997,z4,z5,z6]),(0,[z1,z2,z998,z10,z4,z5])],[(0,[z144,z2,z146,z5,z27,z6]),(0,[z1,z2,z10,z4,z999,z6]),(0,[z1,z2,z8,z4,z321,z6]),(0,[z1,z2,z10,z4,z1000,z6]),(0,[z1,z21,z2,z8,z118,z6])],[(0,[z1,z2,z10,z747,z5,z6]),(0,[z1,z2,z4,z1001,z5,z6]),(0,[z1,z2,z5,z363,z27,z6])]],
   [[(0,[z1,z2,z8,z4,z291,z6]),(0,[z452,z2,z10,z4,z44,z6]),(0,[z1,z2,z1002,z4,z5,z6]),(0,[z1,z2,z43,z137,z5,z41])],[(0,[z1,z2,z10,z4,z1003,z5]),(0,[z1,z2,z10,z4,z1004,z6]),(0,[z59,z1,z2,z556,z4,z5]),(0,[z1,z2,z8,z213,z4,z5])],[(0,[z1,z2,z1005,z4,z5,z6]),(0,[z1,z2,z1006,z4,z5,z6]),(0,[z1,z2,z8,z484,z4,z5]),(0,[z1,z2,z340,z310,z5,z6]),(0,[z0,z2,z8,z4,z5,z12]),(0,[z1,z2,z1007,z4,z5,z6]),(0,[z63,z1,z10,z4,z1008,z6]),(0,[z1,z2,z552,z4,z102,z6]),(0,[z1,z2,z141,z10,z5,z330]),(0,[z1,z2,z8,z4,z5,z468]),(0,[z1,z2,z10,z137,z142,z6])],[(0,[z1,z891,z2,z4,z5,z6]),(0,[z1,z2,z10,z5,z1009,z6]),(0,[z1,z2,z10,z5,z447,z6])],[(0,[z1,z2,z10,z5,z90,z342]),(0,[z1,z2,z8,z4,z102,z91])],[(0,[z1,z2,z10,z4,z1010,z6]),(0,[z1,z2,z8,z137,z128,z5]),(0,[z1,z2,z31,z4,z42,z5]),(0,[z1,z2,z384,z4,z5,z360]),(0,[z1,z2,z4,z5,z362,z6]),(0,[z1,z2,z10,z4,z539,z6])],[(0,[z35,z2,z99,z4,z5,z6]),(0,[z1,z2,z10,z37,z5,z61]),(0,[z1,z2,z10,z1011,z5,z6]),(0,[z1,z2,z1012,z4,z5,z6])],[(0,[z76,z87,z364,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1013]),(0,[z35,z2,z605,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z25,z10,z37,z5]),(0,[z1,z2,z8,z529,z4,z5]),(0,[z1,z2,z329,z400,z5,z6]),(0,[z1,z2,z1014,z5,z27,z6])],[(0,[z1,z2,z8,z4,z347,z6]),(0,[z1,z2,z4,z5,z27,z15]),(0,[z1,z38,z10,z22,z5,z342]),(0,[z1,z2,z5,z363,z362,z6])],[(0,[z1,z2,z388,z264,z5,z6])],[(0,[z1,z2,z10,z4,z1015,z6]),(0,[z1,z2,z10,z726,z5,z6]),(0,[z452,z2,z25,z10,z4,z5]),(0,[z1,z2,z175,z9,z60,z6])],[(0,[z1,z2,z31,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1016]),(0,[z1,z21,z2,z256,z118,z6])],[(0,[z1,z2,z8,z4,z5,z105])],[],[(0,[z1017,z1,z2,z10,z4,z6]),(0,[z1,z2,z354,z4,z5,z6]),(0,[z1,z2,z8,z30,z4,z5])],[(0,[z1,z2,z8,z574,z4,z5]),(0,[z1,z2,z8,z4,z5,z494]),(0,[z1,z2,z10,z4,z142,z6])]],
   [[(0,[z635,z1,z2,z8,z4,z5])],[(0,[z131,z2,z10,z128,z5,z6]),(0,[z1,z2,z1018,z4,z5,z360]),(0,[z1,z2,z10,z1014,z5,z6]),(0,[z1,z2,z109,z4,z5,z27]),(0,[z1,z2,z1019,z150,z4,z5])],[(0,[z1,z2,z8,z4,z291,z5]),(0,[z1,z2,z10,z4,z1020,z6]),(0,[z1,z2,z10,z1021,z5,z6]),(0,[z1,z2,z5,z447,z27,z6])],[(0,[z1,z353,z49,z4,z5,z6]),(0,[z1,z2,z8,z161,z4,z5]),(0,[z1,z2,z4,z200,z223,z5])],[(0,[z76,z355,z87,z10,z5,z6]),(0,[z76,z170,z87,z10,z4,z5]),(0,[z35,z1,z2,z9,z4,z6]),(0,[z1,z2,z1022,z4,z5,z6]),(0,[z1,z2,z1023,z4,z5,z6]),(0,[z1,z2,z10,z4,z42,z44]),(0,[z1,z2,z10,z137,z142,z5])],[(0,[z1,z2,z8,z4,z227,z6]),(0,[z1,z1024,z2,z10,z5,z6]),(0,[z1,z2,z10,z1025,z5,z6]),(0,[z1026,z2,z10,z4,z5,z6]),(0,[z1,z2,z1027,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z342]),(0,[z1,z7,z369,z4,z171,z6]),(0,[z1,z2,z8,z25,z4,z5])],[(0,[z1,z1028,z10,z4,z5,z6]),(0,[z88,z2,z10,z128,z5,z6]),(0,[z1,z2,z10,z4,z1029,z6])],[(0,[z452,z1,z2,z8,z4,z5])],[(0,[z1,z2,z8,z4,z42,z148]),(0,[z1,z2,z10,z37,z321,z6]),(0,[z1,z2,z154,z5,z27,z6]),(0,[z1,z2,z8,z4,z5,z541])],[(0,[z1030,z1,z2,z10,z4,z6]),(0,[z1,z104,z832,z4,z5,z6]),(0,[z1,z2,z1018,z4,z5,z6])],[(0,[z1,z2,z10,z1031,z5,z6]),(0,[z1,z2,z10,z37,z291,z6])],[(0,[z1,z2,z8,z404,z4,z5]),(0,[z270,z2,z243,z4,z5,z6]),(0,[z434,z1,z2,z8,z4,z5])],[(1,[z1,z2,z8,z37,z5]),(0,[z0,z2,z10,z37,z5,z12]),(0,[z1,z2,z10,z4,z1032,z6])],[(0,[z1,z2,z10,z1033,z5,z6]),(0,[z1,z2,z10,z1034,z5,z6])],[(0,[z120,z1,z2,z143,z10,z4]),(0,[z1,z415,z10,z5,z121,z6]),(0,[z1,z2,z36,z968,z5,z6]),(0,[z1,z2,z4,z1035,z27,z6])]],
   [[(0,[z1,z1036,z2,z4,z5,z6]),(0,[z1,z7,z8,z4,z171,z6]),(0,[z2,z10,z4,z102,z183,z6]),(0,[z1,z2,z1037,z4,z5,z6])],[(1,[z2,z10,z4,z5,z753]),(0,[z1,z38,z2,z8,z137,z5]),(0,[z1,z1038,z2,z10,z4,z5])],[(0,[z1,z2,z19,z404,z4,z5]),(0,[z1,z2,z10,z116,z5,z360]),(0,[z1,z2,z10,z137,z5,z816])],[(0,[z1,z2,z10,z4,z729,z6]),(0,[z1,z2,z10,z4,z1039,z6]),(0,[z1,z2,z4,z751,z93,z6])],[(0,[z1,z2,z10,z4,z5,z1040]),(0,[z1,z2,z8,z4,z5,z129]),(0,[z1,z103,z10,z4,z44,z91])],[(0,[z1,z111,z86,z2,z5,z6]),(0,[z1,z2,z402,z4,z340,z5]),(0,[z1,z627,z10,z4,z171,z6]),(0,[z1,z7,z2,z8,z4,z42]),(0,[z1,z2,z126,z234,z5,z90])],[(0,[z1,z2,z10,z5,z1041,z6]),(0,[z1,z2,z1042,z4,z5,z6]),(0,[z1,z2,z206,z4,z5,z91]),(0,[z1,z2,z10,z208,z4,z42])],[(0,[z35,z1,z2,z4,z5,z105]),(0,[z1,z2,z25,z556,z4,z130])],[(0,[z1,z2,z4,z5,z79,z6]),(0,[z1,z2,z10,z4,z102,z6])],[(0,[z1,z2,z4,z5,z1043,z6]),(0,[z241,z2,z10,z4,z148,z6]),(0,[z1,z2,z10,z1044,z5,z6]),(0,[z1,z2,z92,z4,z93,z6])],[(0,[z1,z111,z2,z10,z5,z6]),(0,[z1,z2,z10,z4,z5,z1045]),(0,[z1,z2,z8,z4,z42,z173]),(0,[z1,z2,z10,z4,z1046,z6]),(0,[z1,z21,z2,z8,z4,z42]),(0,[z1,z2,z1047,z4,z5,z6])],[(0,[z1,z2,z1048,z4,z5,z6]),(0,[z1,z2,z1049,z4,z5,z6])],[(0,[z1,z2,z1050,z10,z4,z5])],[],[(0,[z59,z2,z206,z4,z5,z13]),(0,[z1,z2,z1051,z4,z5,z6]),(0,[z1,z2,z10,z4,z42,z328])],[(0,[z1,z2,z4,z227,z27,z6]),(0,[z1,z2,z4,z5,z895,z199]),(0,[z1,z2,z8,z4,z5,z40]),(0,[z1,z2,z1052,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z816]),(0,[z1,z2,z10,z126,z4,z142])]],
   [[(0,[z1,z2,z4,z5,z6,z1053])],[(0,[z1,z2,z389,z5,z27,z6]),(0,[z1,z2,z10,z37,z5,z41]),(0,[z1,z2,z8,z58,z4,z5]),(0,[z1,z21,z2,z10,z570,z6])],[(0,[z1,z2,z9,z150,z4,z6])],[(0,[z1,z194,z19,z4,z5,z6])],[(0,[z144,z2,z10,z146,z5,z6]),(0,[z1,z402,z10,z4,z5,z121]),(0,[z1,z2,z8,z37,z5,z6]),(0,[z1,z2,z10,z1054,z5,z6]),(0,[z1,z2,z4,z5,z6,z1055]),(0,[z1,z2,z10,z142,z90,z6])],[(0,[z1,z2,z210,z19,z4,z5]),(0,[z144,z509,z2,z10,z5,z6]),(0,[z1,z2,z1056,z4,z5,z6]),(0,[z1,z2,z25,z10,z4,z44])],[(0,[z1,z2,z10,z26,z56,z6]),(0,[z1,z2,z10,z1057,z5,z6]),(0,[z1,z2,z175,z150,z5,z6])],[],[(0,[z1,z2,z1058,z4,z5,z6]),(0,[z1,z2,z1059,z10,z5,z6]),(0,[z1,z2,z1060,z4,z5,z6]),(0,[z1,z4,z340,z5,z121,z6]),(0,[z1,z2,z297,z4,z245,z6]),(0,[z1,z2,z8,z316,z4,z5])],[(0,[z1,z2,z10,z4,z5,z1061]),(0,[z1,z2,z10,z4,z347,z417]),(0,[z88,z2,z128,z5,z27,z6]),(0,[z1,z2,z556,z4,z5,z6])],[(0,[z1,z1062,z2,z10,z5,z6]),(0,[z1,z2,z1063,z4,z5,z6])],[(0,[z2,z10,z4,z5,z12,z417]),(0,[z76,z87,z4,z5,z27,z6]),(0,[z139,z1,z86,z2,z4,z6]),(0,[z1,z2,z8,z4,z320,z5]),(0,[z1,z2,z10,z4,z1064,z6]),(0,[z1,z2,z4,z5,z751,z6])],[(0,[z623,z1,z2,z8,z4,z5]),(0,[z1,z2,z1065,z4,z5,z6]),(0,[z1,z2,z8,z9,z4,z6]),(0,[z1,z2,z8,z4,z5,z621]),(0,[z1,z2,z901,z4,z5,z6])],[(0,[z1,z2,z10,z1066,z5,z6]),(0,[z1,z2,z190,z3,z4,z5]),(0,[z1,z2,z397,z4,z5,z61]),(0,[z1067,z1,z2,z10,z4,z5]),(0,[z1068,z2,z10,z4,z5,z6])],[(0,[z1,z2,z1069,z10,z4,z6]),(0,[z1,z2,z8,z310,z5,z6]),(0,[z1,z2,z8,z4,z5,z292]),(0,[z452,z2,z4,z5,z180,z6]),(0,[z1,z2,z141,z213,z4,z5]),(0,[z1,z2,z10,z137,z5,z41])],[(0,[z1,z2,z8,z137,z146,z5]),(0,[z59,z2,z399,z10,z4,z5])]],
   [[(0,[z139,z1,z2,z10,z4,z6]),(0,[z1,z2,z8,z4,z5,z630]),(0,[z1,z2,z1070,z4,z5,z6])],[(0,[z165,z2,z170,z10,z4,z5]),(0,[z1,z2,z175,z400,z5,z6])],[(0,[z1,z415,z2,z10,z320,z5]),(0,[z1,z2,z4,z321,z27,z6]),(0,[z1071,z1,z2,z4,z5,z6]),(0,[z1,z2,z10,z26,z5,z11])],[(0,[z1,z2,z10,z4,z5,z1072]),(0,[z1,z7,z677,z10,z4,z6]),(0,[z1,z2,z343,z60,z5,z6]),(0,[z1,z2,z1073,z4,z5,z6])],[(0,[z1,z2,z1074,z4,z5,z6]),(0,[z1,z2,z4,z5,z1075,z6])],[(0,[z1,z2,z10,z4,z5,z1076]),(0,[z1,z73,z832,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1077]),(0,[z1,z2,z10,z42,z363,z164])],[(0,[z1,z2,z10,z4,z227,z417]),(0,[z198,z2,z10,z4,z173,z6])],[(0,[z317,z1,z10,z310,z5,z6]),(0,[z1,z2,z184,z4,z5,z342])],[(0,[z76,z139,z87,z10,z4,z6]),(0,[z1,z1078,z2,z4,z5,z6]),(0,[z1,z2,z92,z4,z239,z6]),(0,[z1,z2,z10,z1079,z5,z6])],[(0,[z1,z2,z4,z5,z27,z707]),(0,[z1,z2,z10,z137,z5,z570])],[(0,[z1,z2,z8,z4,z5,z417]),(0,[z1,z104,z610,z4,z5,z6]),(1,[z2,z10,z747,z5,z6]),(0,[z1,z2,z556,z137,z4,z5])],[(0,[z1,z2,z10,z1080,z4,z5]),(0,[z1,z2,z10,z1081,z4,z5]),(0,[z1,z2,z10,z1082,z5,z6])],[(0,[z1,z2,z1083,z4,z5,z6]),(0,[z1,z2,z10,z4,z1084,z5]),(0,[z1,z103,z10,z186,z5,z91])],[(0,[z1,z2,z4,z5,z993,z6])],[(0,[z1,z38,z8,z22,z5,z6]),(0,[z1,z7,z10,z4,z1008,z6]),(1,[z1,z2,z8,z4,z102])],[(0,[z1,z2,z10,z1085,z5,z6]),(0,[z1,z2,z1086,z10,z4,z6]),(0,[z1,z414,z2,z4,z303,z6])]],
   [[(0,[z1,z2,z10,z1087,z5,z6]),(0,[z1,z2,z1088,z10,z4,z5])],[(0,[z1,z2,z10,z1089,z5,z6]),(0,[z1,z2,z10,z4,z5,z1090]),(0,[z1,z2,z384,z4,z5,z6])],[(0,[z1,z2,z9,z19,z4,z6]),(0,[z1,z2,z1091,z4,z5,z6]),(0,[z1,z8,z4,z5,z40,z91]),(0,[z1,z2,z175,z404,z4,z5])],[(0,[z1,z2,z4,z5,z1092,z6])],[(0,[z317,z1,z10,z4,z347,z6]),(0,[z1,z2,z4,z5,z27,z553]),(0,[z78,z2,z8,z4,z148,z6]),(0,[z1,z2,z8,z4,z5,z409]),(0,[z1,z2,z4,z5,z11,z119])],[(0,[z1,z521,z49,z4,z5,z6]),(0,[z1,z2,z19,z4,z5,z105]),(0,[z1,z2,z1093,z4,z5,z6]),(0,[z1,z2,z8,z137,z26,z5]),(0,[z1,z2,z1094,z4,z5,z6])],[(0,[z1,z2,z10,z137,z5,z61]),(0,[z1,z103,z10,z4,z5,z91]),(0,[z2,z10,z5,z447,z183,z6]),(0,[z1,z2,z10,z4,z5,z1095])],[(0,[z1,z1096,z2,z4,z5,z6]),(0,[z1,z2,z388,z5,z363,z6])],[(0,[z120,z1,z111,z2,z10,z5]),(0,[z1,z2,z10,z5,z1097,z6]),(0,[z1,z415,z2,z340,z5,z6]),(0,[z59,z2,z4,z5,z27,z13])],[(0,[z1,z2,z126,z901,z4,z5])],[(0,[z1,z2,z10,z4,z5,z1098]),(0,[z1,z2,z10,z65,z5,z90]),(0,[z1,z2,z8,z4,z626,z5])],[(0,[z1,z2,z1099,z10,z4,z5]),(0,[z1,z2,z10,z1100,z5,z6])],[(0,[z1,z2,z10,z4,z1101,z6]),(0,[z1,z1102,z2,z10,z5,z6]),(0,[z1,z2,z10,z4,z5,z1103]),(0,[z1,z2,z10,z1104,z5,z6]),(0,[z1,z1105,z2,z4,z5,z6]),(0,[z1,z2,z36,z255,z5,z6])],[(0,[z1,z10,z310,z5,z121,z6])],[(0,[z76,z2,z170,z10,z4,z5]),(0,[z1,z2,z4,z1106,z5,z6]),(0,[z1,z2,z10,z1107,z5,z6]),(0,[z1,z2,z1108,z4,z5,z6])],[(0,[z127,z2,z4,z442,z5,z6]),(0,[z1,z1109,z10,z4,z5,z6]),(0,[z1,z2,z8,z65,z4,z5]),(0,[z1,z2,z10,z4,z1110,z342]),(0,[z1,z2,z977,z4,z27,z6])]],
   [[(1,[z1,z10,z4,z1008,z6]),(0,[z1,z2,z8,z703,z4,z5])],[(0,[z1,z2,z1111,z4,z5,z6]),(0,[z1,z2,z1112,z4,z5,z6]),(0,[z2,z10,z4,z733,z5,z6]),(0,[z1,z2,z8,z280,z4,z5]),(0,[z1,z2,z10,z186,z102,z6]),(0,[z1,z2,z10,z4,z1113,z6])],[(0,[z1,z2,z942,z4,z5,z6]),(0,[z59,z1,z2,z8,z4,z5]),(0,[z1,z103,z4,z5,z180,z91]),(0,[z1,z2,z8,z965,z4,z5])],[(0,[z1,z2,z10,z1114,z5,z6]),(0,[z1,z2,z10,z4,z5,z61]),(0,[z1,z2,z10,z4,z5,z1115]),(0,[z1,z2,z4,z1116,z320,z5]),(0,[z1,z2,z10,z4,z142,z91])],[(0,[z1,z2,z10,z531,z347,z6]),(0,[z1,z2,z10,z4,z1117,z6]),(0,[z1,z2,z8,z4,z5,z701]),(0,[z1,z2,z391,z8,z5,z6])],[(0,[z317,z1,z8,z4,z5,z6]),(0,[z1,z2,z10,z973,z5,z6])],[(0,[z967,z87,z10,z4,z5,z6]),(0,[z1,z1118,z10,z4,z5,z6]),(0,[z1,z2,z175,z9,z5,z6])],[(0,[z1,z2,z10,z96,z4,z378])],[(0,[z1,z2,z170,z143,z10,z4]),(0,[z1,z2,z10,z4,z5,z1119]),(0,[z1,z2,z4,z5,z292,z105]),(0,[z1,z2,z552,z25,z4,z5]),(0,[z1,z2,z404,z4,z5,z27]),(0,[z1,z2,z92,z4,z751,z6])],[(0,[z1,z111,z2,z5,z27,z6]),(0,[z1,z2,z10,z4,z1120,z342]),(0,[z1,z2,z43,z4,z5,z40]),(0,[z1,z2,z1121,z4,z5,z6]),(0,[z1,z2,z1122,z4,z5,z6])],[(0,[z1,z2,z1123,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z567]),(0,[z1,z646,z10,z4,z5,z40]),(0,[z1,z2,z10,z96,z4,z5]),(0,[z1,z2,z10,z5,z1124,z6]),(0,[z1,z21,z2,z10,z11,z6])],[(0,[z1,z2,z10,z1125,z4,z5]),(0,[z1,z2,z214,z4,z512,z6])],[(0,[z1,z2,z10,z4,z5,z1126]),(0,[z0,z1,z2,z43,z4,z5]),(0,[z1,z2,z58,z4,z93,z6]),(0,[z1,z2,z10,z109,z4,z5])],[(0,[z139,z1,z2,z4,z27,z6]),(0,[z1,z2,z1127,z10,z5,z6]),(0,[z1,z2,z10,z5,z986,z6])],[(0,[z1,z2,z10,z4,z5,z1128]),(0,[z1,z2,z8,z346,z4,z5]),(0,[z1,z2,z10,z116,z5,z6])],[(0,[z1,z10,z4,z5,z121,z6]),(0,[z1,z10,z4,z171,z356,z6]),(0,[z469,z1,z2,z8,z4,z5]),(0,[z1,z249,z19,z4,z5,z6])]],
   [[(0,[z1,z2,z186,z5,z27,z6]),(0,[z1,z2,z1129,z4,z5,z6])],[(0,[z1,z2,z10,z531,z227,z6]),(0,[z1,z2,z1130,z10,z4,z6]),(0,[z1,z2,z786,z4,z5,z61]),(0,[z231,z1,z2,z8,z4,z5]),(0,[z1,z2,z10,z5,z90,z630])],[(0,[z1,z2,z10,z389,z227,z6]),(0,[z1,z416,z10,z4,z5,z91]),(0,[z1,z2,z175,z9,z4,z6])],[(0,[z1,z10,z4,z5,z1131,z6]),(0,[z1,z38,z10,z22,z5,z39])],[],[(0,[z1,z2,z8,z531,z5,z6]),(0,[z1,z2,z10,z4,z347,z344]),(0,[z1,z2,z759,z4,z5,z6]),(1,[z1,z2,z8,z4,z291]),(0,[z1,z2,z1132,z4,z5,z6]),(0,[z1,z7,z10,z4,z28,z6]),(0,[z1,z2,z1133,z4,z5,z6])],[(0,[z1,z2,z8,z389,z5,z6]),(0,[z1,z2,z397,z4,z5,z129]),(0,[z1,z2,z10,z4,z321,z6]),(1,[z1,z2,z968,z5,z6])],[(0,[z1,z2,z10,z1134,z4,z5]),(0,[z1,z2,z210,z4,z5,z27]),(0,[z1,z2,z92,z330,z93,z6]),(0,[z1,z2,z391,z92,z10,z6])],[(0,[z1,z2,z10,z4,z5,z1135]),(0,[z1,z2,z10,z4,z291,z6])],[(0,[z1,z2,z10,z1136,z5,z6]),(0,[z1137,z1,z2,z10,z5,z6]),(0,[z160,z1,z8,z4,z5,z40])],[(0,[z0,z2,z10,z4,z5,z12]),(0,[z2,z10,z4,z44,z183,z6]),(0,[z1,z2,z234,z4,z5,z6]),(0,[z1,z2,z62,z4,z5,z27]),(0,[z1,z2,z10,z4,z42,z164])],[(0,[z1,z2,z8,z4,z5,z380]),(0,[z1,z2,z8,z4,z42,z245])],[(0,[z1,z2,z10,z4,z5,z1138]),(0,[z1,z2,z4,z5,z27,z199])],[(0,[z1,z2,z8,z4,z5,z395]),(0,[z1,z2,z10,z4,z1139,z6])],[(0,[z76,z132,z87,z4,z5,z6]),(0,[z2,z10,z747,z146,z5,z6]),(0,[z1,z2,z10,z4,z42,z562]),(0,[z1,z2,z369,z4,z5,z360]),(0,[z1,z2,z4,z5,z6,z1140])],[(0,[z1,z2,z4,z5,z1141,z6]),(0,[z1,z38,z184,z22,z5,z6]),(0,[z1,z2,z1142,z4,z5,z6])]],
   [[(0,[z1,z415,z2,z10,z42,z6]),(0,[z0,z1,z2,z8,z4,z291]),(0,[z1,z2,z1143,z4,z5,z6]),(0,[z1,z2,z10,z919,z5,z6]),(0,[z1,z2,z8,z4,z5,z27]),(0,[z1,z2,z8,z472,z4,z5])],[(0,[z1,z2,z10,z1144,z5,z6]),(0,[z1,z2,z1145,z4,z5,z6]),(0,[z1,z2,z4,z5,z1146,z6]),(0,[z1,z2,z4,z5,z1147,z129]),(0,[z0,z1,z2,z1148,z4,z5]),(0,[z1,z2,z10,z4,z5,z1149]),(0,[z1,z2,z10,z137,z5,z342]),(0,[z1,z2,z8,z4,z5,z39]),(0,[z1,z2,z8,z4,z5,z373]),(1,[z1,z2,z10,z4,z719])],[(0,[z1,z2,z10,z4,z227,z344]),(0,[z1,z2,z8,z4,z5,z685]),(0,[z1,z2,z8,z517,z4,z5]),(0,[z1,z2,z1019,z10,z4,z5]),(0,[z1,z21,z2,z10,z75,z6])],[(0,[z1,z10,z4,z171,z347,z6]),(0,[z2,z10,z4,z5,z183,z6]),(0,[z120,z1,z2,z749,z4,z5]),(0,[z1,z2,z1150,z4,z5,z6]),(0,[z1,z2,z402,z201,z4,z5]),(0,[z1,z66,z10,z4,z5,z91]),(0,[z1,z2,z8,z4,z543,z5]),(0,[z1,z2,z25,z209,z4,z5])],[(0,[z1,z2,z713,z4,z5,z129]),(0,[z59,z2,z4,z5,z79,z13]),(0,[z1151,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z186,z5,z41]),(0,[z1,z2,z1019,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z1152]),(0,[z1,z2,z10,z320,z310,z5]),(0,[z2,z10,z4,z5,z1153,z6]),(0,[z1,z2,z4,z42,z27,z164]),(0,[z1,z2,z10,z4,z42,z75])],[(0,[z1,z2,z8,z4,z5,z344]),(0,[z1,z2,z10,z4,z5,z1154]),(0,[z1,z2,z62,z4,z5,z180])],[(0,[z1,z2,z210,z49,z4,z5]),(0,[z317,z1,z10,z4,z320,z5]),(0,[z1,z2,z214,z150,z4,z6]),(0,[z1,z2,z1155,z4,z5,z6])],[(0,[z1,z1078,z2,z170,z4,z5]),(0,[z1,z2,z1156,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z360])],[(0,[z1,z10,z832,z4,z5,z6]),(0,[z2,z4,z5,z27,z183,z6]),(0,[z1,z2,z10,z264,z4,z42])],[(0,[z1,z2,z10,z4,z5,z1157]),(0,[z198,z2,z201,z4,z173,z6]),(0,[z1,z2,z1158,z10,z5,z6]),(0,[z1,z2,z175,z60,z5,z6]),(0,[z1,z21,z2,z10,z5,z11])],[(0,[z1,z2,z72,z8,z4,z5]),(0,[z1,z2,z10,z52,z4,z11])],[(0,[z139,z48,z1,z10,z4,z6]),(0,[z59,z165,z2,z8,z4,z5]),(0,[z35,z2,z243,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1159]),(0,[z1,z2,z8,z4,z5,z180]),(0,[z1,z2,z8,z4,z42,z303]),(0,[z1,z2,z8,z612,z4,z5]),(0,[z1,z21,z2,z10,z124,z6])],[(0,[z1,z111,z2,z143,z10,z6]),(0,[z1,z1160,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z1161,z6]),(0,[z1,z2,z1148,z4,z5,z6]),(0,[z1,z2,z1162,z4,z5,z6]),(0,[z1,z2,z556,z4,z5,z91]),(0,[z1,z2,z8,z1163,z5,z6])],[(0,[z76,z248,z10,z4,z5,z6]),(0,[z1,z1164,z2,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1165]),(0,[z1,z2,z10,z4,z5,z342]),(0,[z1,z2,z384,z4,z5,z199]),(0,[z1,z2,z4,z42,z362,z164])],[(0,[z317,z78,z1,z10,z4,z6]),(0,[z1,z2,z10,z1166,z5,z6]),(0,[z1,z2,z765,z4,z5,z342]),(0,[z1,z7,z10,z4,z171,z360]),(0,[z1,z2,z255,z5,z6,z527]),(0,[z584,z1,z2,z8,z4,z5])]],
   [[(0,[z1,z2,z1167,z4,z5,z344]),(0,[z1,z2,z10,z37,z5,z90]),(0,[z1,z2,z1168,z4,z5,z6]),(0,[z1169,z1,z2,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z1170,z4,z5]),(0,[z1,z2,z10,z4,z971,z6]),(0,[z1,z73,z236,z4,z5,z6]),(0,[z1,z2,z10,z404,z4,z378]),(0,[z1,z2,z10,z1171,z4,z5])],[(0,[z1,z2,z10,z4,z5,z1172]),(0,[z1,z2,z1173,z4,z5,z6]),(0,[z1,z2,z4,z20,z751,z6])],[(0,[z1,z2,z10,z1174,z5,z6]),(0,[z317,z1,z10,z4,z107,z6]),(0,[z1,z2,z315,z4,z20,z6]),(0,[z1,z2,z10,z4,z1175,z6])],[(0,[z1,z2,z4,z5,z6,z1176]),(0,[z1,z2,z10,z404,z4,z5]),(0,[z1,z2,z825,z109,z4,z5])],[(0,[z1,z2,z8,z37,z4,z5]),(0,[z1,z2,z10,z4,z5,z1177]),(0,[z1,z2,z62,z4,z5,z707])],[(0,[z1,z2,z1178,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z182]),(0,[z1,z2,z10,z1179,z5,z6]),(0,[z1,z21,z2,z10,z4,z11])],[(0,[z1,z2,z4,z5,z6,z1180]),(0,[z1,z2,z214,z404,z4,z5]),(0,[z1,z2,z92,z4,z223,z93]),(0,[z1,z2,z10,z4,z223,z5])],[(0,[z1,z415,z2,z10,z5,z6]),(0,[z78,z2,z300,z10,z4,z6]),(0,[z1,z7,z10,z4,z171,z6]),(0,[z1,z2,z420,z4,z5,z40]),(0,[z1,z2,z8,z770,z5,z6])],[(0,[z2,z967,z10,z4,z5,z6]),(0,[z1,z2,z4,z20,z518,z6]),(0,[z1,z2,z8,z4,z5,z189]),(0,[z1,z2,z8,z1181,z5,z6])],[(0,[z1,z2,z8,z137,z432,z5])],[(0,[z1,z2,z1182,z4,z5,z6]),(0,[z1,z2,z10,z4,z1035,z6]),(0,[z1,z2,z4,z20,z6,z530])],[(0,[z1,z2,z10,z4,z5,z129]),(0,[z1,z2,z1183,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z11])],[(0,[z1,z2,z8,z4,z5,z15])],[(0,[z1,z2,z8,z1148,z4,z5]),(0,[z1,z2,z391,z214,z10,z6])],[(0,[z1,z2,z10,z4,z1184,z6]),(0,[z1,z2,z8,z402,z4,z5]),(0,[z1,z2,z402,z10,z310,z5]),(0,[z1,z2,z1185,z4,z5,z6]),(0,[z1,z2,z4,z5,z1186,z6]),(0,[z1,z10,z4,z5,z737,z6])]],
   [[(0,[z1,z2,z10,z4,z5,z1187]),(0,[z1,z2,z8,z4,z5,z564]),(0,[z1,z2,z4,z5,z6,z1188])],[(0,[z1,z2,z10,z4,z1189,z6]),(0,[z1,z2,z4,z5,z1190,z61])],[(0,[z1,z2,z1191,z4,z5,z6]),(0,[z1,z2,z8,z4,z44,z6]),(0,[z1,z2,z10,z26,z833,z6])],[(0,[z1,z2,z10,z4,z1192,z6]),(0,[z1,z2,z1193,z10,z4,z5]),(0,[z1,z2,z3,z446,z5,z6]),(0,[z1,z205,z236,z4,z5,z6]),(0,[z1,z2,z10,z126,z5,z816])],[(0,[z76,z139,z1,z10,z4,z6]),(0,[z1,z1194,z2,z4,z5,z6]),(0,[z1,z2,z10,z4,z1195,z6]),(0,[z1,z2,z4,z5,z1196,z6]),(0,[z1,z2,z9,z49,z4,z6]),(0,[z1,z2,z1197,z4,z5,z6]),(0,[z1,z2,z9,z10,z404,z4])],[(0,[z1,z2,z10,z1198,z5,z6]),(0,[z59,z1,z2,z206,z4,z5]),(0,[z1,z2,z4,z5,z27,z614])],[(0,[z1,z2,z10,z531,z5,z417]),(0,[z452,z2,z10,z5,z447,z6]),(0,[z1,z2,z256,z109,z4,z5])],[(0,[z1,z2,z10,z389,z5,z417]),(0,[z1,z2,z31,z446,z5,z6]),(0,[z1,z2,z8,z25,z4,z130])],[(0,[z1,z2,z10,z389,z347,z6]),(0,[z1,z2,z1199,z4,z5,z6]),(0,[z1,z415,z2,z10,z130,z6]),(0,[z1,z2,z8,z4,z5,z230]),(0,[z1,z2,z10,z1200,z5,z6])],[(0,[z657,z2,z99,z4,z5,z6]),(0,[z1,z2,z10,z4,z1201,z6])],[(0,[z1,z38,z463,z10,z5,z6])],[(0,[z1,z2,z10,z116,z5,z199])],[(0,[z1,z2,z10,z4,z1202,z6]),(0,[z1,z2,z10,z1203,z5,z6]),(0,[z1,z2,z8,z4,z5,z237])],[(0,[z1,z2,z151,z4,z347,z6]),(0,[z1,z2,z10,z4,z1204,z5]),(0,[z1,z2,z4,z5,z1205,z6])],[(0,[z1,z2,z10,z1206,z5,z6]),(0,[z2,z10,z4,z5,z6,z1207])],[(0,[z1,z2,z1208,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1209])]],
   [[],[(0,[z1,z103,z72,z10,z4,z5])],[(0,[z1,z2,z4,z1210,z5,z6]),(0,[z1,z2,z184,z4,z5,z39]),(1,[z1,z2,z391,z92,z6])],[(0,[z1,z2,z92,z141,z4,z93]),(0,[z1,z2,z8,z331,z4,z5])],[(0,[z1,z2,z10,z4,z1211,z6]),(0,[z1,z2,z1212,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z619]),(0,[z2,z10,z186,z5,z183,z6]),(0,[z1,z2,z256,z26,z5,z6])],[(0,[z198,z2,z10,z4,z320,z173]),(0,[z1,z2,z446,z5,z27,z6]),(0,[z1,z2,z10,z4,z1213,z5])],[(0,[z1,z2,z10,z4,z1214,z6]),(0,[z1,z2,z10,z4,z5,z1215]),(0,[z1,z2,z10,z310,z5,z6]),(0,[z1,z2,z10,z4,z5,z1216]),(0,[z1,z2,z10,z4,z995,z6]),(1,[z1,z2,z4,z5,z707]),(0,[z1,z2,z4,z5,z1217,z6])],[(0,[z1,z2,z10,z4,z1218,z6]),(0,[z1,z2,z201,z310,z5,z6]),(0,[z1,z73,z49,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z267]),(0,[z1,z2,z4,z5,z1205,z11])],[(0,[z1,z2,z4,z1116,z5,z6]),(0,[z1,z2,z62,z10,z186,z5])],[(0,[z1,z2,z151,z4,z227,z6]),(0,[z1,z2,z4,z5,z746,z417]),(0,[z1,z111,z2,z8,z5,z6]),(0,[z198,z2,z4,z340,z173,z6]),(0,[z1,z1219,z2,z4,z5,z6]),(0,[z1,z21,z2,z150,z118,z6]),(0,[z1,z2,z10,z4,z719,z164])],[(0,[z120,z1,z2,z4,z5,z27]),(0,[z0,z1,z2,z420,z4,z5]),(1,[z1,z2,z10,z264,z42])],[(0,[z1,z2,z1220,z4,z5,z6]),(0,[z1,z38,z10,z331,z5,z6])],[(0,[z1,z2,z1221,z4,z5,z6]),(0,[z1,z2,z1222,z10,z4,z5]),(0,[z1,z352,z8,z4,z5,z40]),(0,[z1,z2,z141,z4,z5,z27])],[(0,[z1,z2,z10,z5,z6,z1223]),(0,[z1,z201,z4,z5,z121,z6]),(0,[z1224,z1,z2,z10,z4,z5]),(0,[z1,z2,z1225,z10,z4,z5]),(0,[z1,z2,z25,z10,z264,z5])],[(0,[z452,z103,z2,z10,z4,z5]),(0,[z1,z2,z8,z10,z186,z5])]],
   [[(0,[z1,z2,z10,z4,z5,z1226]),(1,[z2,z759,z4,z5,z6]),(0,[z35,z2,z759,z4,z5,z6]),(0,[z370,z1,z2,z8,z4,z5]),(0,[z1,z2,z1227,z4,z5,z6]),(0,[z1,z2,z4,z5,z1228,z6])],[(0,[z1,z355,z2,z5,z27,z6]),(0,[z317,z1,z402,z10,z4,z5])],[(0,[z1,z2,z10,z4,z5,z417]),(0,[z1,z2,z10,z4,z1229,z6]),(0,[z1,z2,z4,z5,z129,z27]),(0,[z1,z2,z184,z4,z5,z6]),(0,[z1,z2,z1230,z4,z5,z6]),(0,[z1,z10,z4,z5,z1008,z6])],[(0,[z1,z2,z10,z4,z347,z6]),(0,[z1,z8,z4,z5,z121,z6]),(0,[z59,z2,z10,z4,z5,z753]),(0,[z1,z2,z1231,z4,z5,z6])],[(0,[z1,z2,z1232,z4,z5,z6]),(0,[z1,z2,z384,z154,z5,z6]),(0,[z1,z2,z4,z378,z27,z6])],[(0,[z1,z355,z2,z10,z5,z6]),(0,[z317,z1,z10,z4,z42,z6]),(1,[z1,z10,z4,z5,z737]),(0,[z2,z552,z4,z5,z183,z6]),(0,[z1,z2,z10,z4,z5,z1233])],[(0,[z1,z2,z4,z5,z1234,z6]),(0,[z1,z2,z10,z4,z733,z6]),(0,[z1,z38,z10,z22,z5,z6])],[(0,[z1,z2,z10,z4,z5,z105]),(0,[z1,z2,z10,z186,z5,z342]),(0,[z1,z8,z236,z4,z5,z40])],[(0,[z1,z2,z10,z1235,z5,z6]),(0,[z1,z2,z1236,z4,z5,z6])],[(0,[z1,z2,z10,z4,z1237,z6]),(0,[z1,z2,z210,z10,z4,z5]),(0,[z103,z10,z4,z5,z183,z91])],[(0,[z1,z2,z369,z4,z5,z6]),(0,[z1,z2,z8,z186,z5,z6]),(1,[z1,z2,z175,z9,z6]),(0,[z1,z2,z10,z1238,z5,z6])],[(0,[z1,z2,z1239,z10,z4,z5]),(0,[z1,z2,z1240,z4,z5,z6]),(0,[z1,z2,z10,z4,z1241,z6]),(0,[z1,z21,z2,z10,z287,z6]),(0,[z1,z2,z43,z4,z5,z6]),(0,[z1,z2,z10,z4,z42,z571])],[(0,[z76,z87,z10,z4,z227,z6]),(0,[z1,z1242,z2,z4,z5,z6]),(0,[z78,z2,z10,z4,z148,z6]),(0,[z544,z2,z10,z4,z5,z12])],[(0,[z1,z2,z488,z4,z5,z27]),(0,[z1,z2,z633,z4,z5,z27]),(0,[z1,z2,z1243,z4,z5,z6]),(0,[z1,z2,z36,z5,z579,z6])],[(0,[z1,z2,z8,z4,z42,z5]),(0,[z1,z2,z5,z1124,z27,z6]),(0,[z1,z2,z4,z5,z1244,z6])],[(0,[z1,z2,z10,z4,z5,z1245]),(0,[z1,z2,z92,z4,z601,z6]),(0,[z1,z2,z1246,z4,z5,z6])]],
   [[(0,[z1,z2,z10,z4,z227,z6]),(0,[z76,z87,z8,z4,z5,z6]),(0,[z139,z1,z2,z8,z4,z6]),(0,[z1,z832,z49,z4,z5,z6]),(0,[z1,z2,z10,z4,z5,z1247]),(0,[z1,z2,z1248,z4,z5,z6]),(0,[z1,z2,z1249,z4,z5,z6]),(0,[z1,z2,z8,z25,z4,z42])],[(0,[z1,z2,z10,z5,z1250,z6])],[(0,[z1,z2,z4,z5,z1251,z6]),(0,[z1,z2,z388,z4,z42,z164])],[(0,[z1,z10,z4,z320,z5,z121]),(0,[z1,z2,z8,z4,z5,z629])],[(0,[z1,z2,z10,z4,z1252,z6]),(0,[z534,z2,z10,z128,z5,z6]),(0,[z1,z2,z175,z968,z5,z6]),(0,[z1,z2,z8,z52,z4,z42])],[(0,[z1,z2,z10,z4,z1253,z6])],[(0,[z35,z1,z2,z210,z4,z5]),(0,[z434,z2,z10,z4,z148,z6]),(0,[z1,z2,z10,z137,z5,z571])],[(0,[z63,z272,z1,z10,z4,z6]),(0,[z1,z313,z10,z22,z5,z6]),(0,[z1,z415,z2,z5,z27,z6]),(0,[z1,z2,z10,z1254,z5,z6]),(0,[z2,z8,z4,z5,z183,z6]),(0,[z1,z2,z92,z338,z4,z6])],[(0,[z1,z2,z4,z5,z1255,z6])],[(0,[z1,z2,z10,z4,z1008,z6]),(0,[z1,z2,z1183,z4,z5,z199])],[(0,[z1,z2,z10,z1256,z5,z6]),(0,[z1,z2,z4,z5,z1257,z6])],[(0,[z1,z2,z1258,z4,z5,z6]),(0,[z2,z10,z747,z4,z5,z6])],[(0,[z1,z2,z10,z4,z5,z1259]),(0,[z1260,z1,z2,z10,z5,z6]),(0,[z1,z10,z4,z171,z1008,z6]),(0,[z1,z2,z10,z4,z5,z1261]),(0,[z1,z2,z391,z10,z223,z5])],[(0,[z317,z1,z10,z4,z5,z6]),(0,[z1,z2,z244,z4,z5,z342]),(0,[z1262,z1,z2,z10,z4,z5]),(0,[z1,z2,z10,z4,z1263,z6]),(0,[z1,z2,z8,z4,z639,z5])],[(0,[z1,z2,z1167,z4,z5,z6]),(0,[z1,z2,z402,z4,z5,z27]),(0,[z1,z2,z8,z4,z5,z707])],[(0,[z1,z2,z10,z1264,z5,z6]),(0,[z1,z2,z10,z5,z1265,z6]),(0,[z1,z2,z10,z52,z833,z6]),(0,[z1,z2,z10,z264,z42,z164])]],
   [[(0,[z35,z2,z210,z99,z4,z5]),(0,[z1,z2,z10,z4,z1266,z6]),(0,[z1,z2,z126,z5,z90,z27])],[(0,[z1,z2,z10,z4,z5,z1267]),(0,[z1,z2,z8,z4,z5,z501]),(0,[z1,z2,z404,z255,z4,z5])],[(0,[z1,z2,z10,z531,z5,z344]),(0,[z452,z2,z4,z5,z27,z6]),(0,[z160,z1,z420,z4,z5,z40])],[(0,[z1,z2,z10,z389,z5,z344]),(0,[z1,z2,z1268,z4,z5,z6]),(0,[z1,z2,z397,z4,z5,z6]),(0,[z1,z2,z552,z4,z5,z6]),(0,[z1,z2,z10,z186,z5,z90])],[(0,[z1,z1269,z2,z10,z4,z6]),(0,[z127,z1,z2,z404,z4,z5]),(0,[z59,z2,z8,z243,z4,z5]),(0,[z1,z2,z10,z4,z1120,z6])],[(0,[z1,z355,z2,z143,z10,z6]),(0,[z1,z2,z8,z4,z5,z91]),(0,[z1,z2,z8,z137,z4,z5]),(0,[z1,z2,z25,z10,z4,z114])],[(0,[z1,z2,z9,z10,z4,z6])],[(0,[z1,z2,z1270,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z216]),(0,[z131,z1,z2,z8,z4,z5])],[(0,[z1,z2,z8,z186,z4,z5])],[(0,[z1,z2,z1271,z4,z5,z6]),(0,[z1,z2,z10,z37,z42,z5]),(0,[z1,z2,z8,z126,z5,z90])],[(0,[z1,z2,z8,z4,z5,z225]),(0,[z1,z1272,z2,z10,z4,z5]),(0,[z1,z21,z2,z10,z833,z6])],[(0,[z1,z2,z1273,z4,z5,z6]),(0,[z1,z2,z4,z60,z223,z5]),(0,[z1,z2,z109,z4,z5,z119]),(0,[z1,z2,z1274,z4,z5,z6])],[(0,[z1,z2,z10,z1275,z5,z6])],[(0,[z1,z2,z10,z531,z5,z6]),(0,[z139,z1,z355,z2,z10,z6]),(0,[z1,z2,z10,z1276,z4,z5]),(0,[z317,z1,z10,z4,z130,z6]),(0,[z59,z2,z8,z4,z5,z13]),(0,[z2,z10,z4,z5,z6,z1277])],[(0,[z1,z2,z4,z5,z1147,z6]),(0,[z1,z2,z109,z923,z4,z5])],[(0,[z1,z2,z151,z4,z5,z417]),(0,[z1,z2,z10,z37,z5,z6]),(0,[z198,z2,z402,z10,z4,z173]),(1,[z452,z2,z8,z4,z5]),(0,[z1,z21,z2,z1019,z4,z5])]],
   [[(0,[z127,z174,z2,z4,z5,z6]),(0,[z1,z2,z1278,z4,z5,z6])],[(0,[z76,z967,z10,z4,z5,z6]),(0,[z1,z111,z2,z170,z10,z5]),(0,[z408,z2,z10,z4,z173,z6]),(0,[z1,z2,z402,z1185,z4,z5])],[],[(0,[z1,z2,z290,z60,z5,z6]),(0,[z317,z198,z1,z10,z4,z6]),(0,[z1,z10,z4,z5,z737,z91]),(0,[z1,z2,z255,z968,z5,z6])],[(0,[z1,z1279,z2,z10,z5,z6]),(0,[z1,z2,z552,z4,z44,z6]),(0,[z1,z2,z8,z4,z5,z538])],[(0,[z1,z2,z10,z1280,z5,z6]),(0,[z1,z2,z1281,z10,z4,z5]),(0,[z1,z104,z19,z4,z5,z105]),(0,[z1,z2,z4,z102,z180,z6])],[(0,[z1,z2,z10,z4,z5,z1282]),(0,[z1,z2,z10,z4,z320,z5]),(0,[z1,z2,z8,z4,z44,z91]),(0,[z1,z2,z8,z264,z5,z6])],[(0,[z1,z2,z10,z4,z1283,z6]),(0,[z317,z1,z10,z4,z171,z6]),(0,[z1,z2,z201,z4,z320,z5]),(0,[z1,z2,z255,z5,z113,z6]),(0,[z1,z2,z10,z4,z5,z1284]),(0,[z1,z2,z25,z965,z4,z5]),(1,[z1,z2,z10,z833,z6])],[(0,[z1,z1285,z2,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z437]),(0,[z59,z2,z10,z4,z5,z699])],[(0,[z1,z2,z10,z1286,z5,z6]),(0,[z127,z2,z4,z351,z5,z6]),(0,[z1,z2,z10,z4,z5,z39]),(0,[z1,z2,z10,z1287,z5,z6]),(0,[z452,z103,z10,z4,z5,z91]),(1,[z1,z21,z2,z10,z11])],[(0,[z1,z2,z1288,z10,z5,z6]),(0,[z1,z2,z420,z4,z5,z6])],[],[(0,[z1,z2,z37,z5,z27,z6]),(0,[z1,z2,z52,z26,z27,z6]),(1,[z1,z2,z1019,z4,z5]),(0,[z1,z2,z1289,z4,z5,z6])],[(0,[z76,z72,z10,z4,z5,z6]),(0,[z1,z2,z1290,z4,z5,z6]),(0,[z1,z2,z10,z4,z1291,z5]),(0,[z1,z2,z256,z52,z4,z6])],[(0,[z1,z2,z10,z4,z5,z344]),(0,[z127,z2,z98,z4,z5,z6]),(0,[z1,z2,z8,z210,z4,z5]),(0,[z1,z2,z4,z5,z1292,z6])],[(0,[z1,z2,z10,z1293,z5,z6]),(0,[z1,z352,z285,z4,z5,z6])]],
   [[(0,[z1,z2,z143,z10,z4,z6]),(0,[z1,z2,z10,z4,z5,z1294]),(0,[z1,z2,z10,z4,z5,z360]),(0,[z1,z2,z264,z5,z27,z6])],[(0,[z1,z2,z10,z1295,z5,z6]),(0,[z76,z87,z10,z4,z5,z417]),(0,[z1,z2,z1296,z10,z4,z5]),(1,[z1,z832,z4,z5,z6]),(0,[z1,z2,z1297,z4,z5,z6])],[(0,[z76,z87,z10,z4,z347,z6]),(0,[z1,z2,z10,z4,z1298,z6]),(0,[z1,z2,z4,z94,z5,z61]),(0,[z1,z2,z202,z432,z5,z6])],[(0,[z1,z2,z10,z4,z1299,z6]),(0,[z198,z10,z4,z121,z173,z6]),(0,[z1,z2,z10,z1300,z5,z6]),(0,[z1,z2,z4,z223,z5,z27])],[(0,[z1,z2,z170,z4,z5,z27]),(0,[z127,z1,z2,z9,z4,z6]),(0,[z1,z2,z1301,z4,z5,z6]),(0,[z1,z2,z1302,z10,z4,z5]),(0,[z1,z2,z10,z4,z42,z303]),(0,[z1,z2,z1303,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1304,z6]),(0,[z1,z2,z10,z1163,z5,z6])],[(0,[z0,z1,z2,z10,z4,z142]),(0,[z1,z103,z4,z5,z27,z91])],[(0,[z63,z1,z100,z10,z4,z6]),(0,[z63,z1,z10,z4,z288,z6]),(0,[z1,z2,z369,z4,z5,z199]),(0,[z1,z2,z10,z4,z130,z621])],[(0,[z120,z1,z86,z2,z4,z5]),(0,[z198,z2,z4,z173,z27,z6]),(0,[z1,z2,z10,z4,z42,z230]),(0,[z1,z2,z4,z5,z1305,z6])],[(0,[z1,z2,z4,z5,z1306,z6]),(0,[z1,z2,z4,z5,z6,z707])],[(0,[z1,z2,z10,z1307,z4,z5]),(0,[z1,z2,z8,z5,z330,z6])],[(0,[z1,z132,z2,z143,z4,z6]),(0,[z1,z2,z10,z4,z5,z1308])],[(0,[z76,z86,z87,z4,z5,z6]),(0,[z1,z1242,z2,z170,z4,z5]),(0,[z1,z1309,z2,z10,z5,z6]),(0,[z2,z10,z4,z5,z12,z753]),(0,[z1,z2,z10,z5,z1310,z6]),(0,[z1,z2,z209,z4,z42,z5])],[(0,[z120,z1,z2,z10,z4,z5]),(0,[z1,z103,z10,z5,z447,z91]),(0,[z1,z2,z9,z255,z4,z6])],[(0,[z452,z2,z10,z4,z102,z6]),(0,[z1,z2,z10,z5,z6,z816]),(0,[z1,z2,z556,z126,z4,z5])],[(0,[z1,z2,z141,z10,z4,z5]),(0,[z1,z2,z873,z10,z5,z6])]],
   [[(0,[z35,z666,z2,z4,z5,z6]),(0,[z1,z2,z1311,z4,z5,z6])],[(1,[z2,z10,z4,z733,z6]),(0,[z1,z2,z10,z1181,z5,z6]),(0,[z1,z2,z8,z4,z5,z199])],[(0,[z1,z2,z1312,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z502]),(0,[z1,z2,z10,z446,z321,z6]),(0,[z1,z2,z10,z451,z26,z6]),(0,[z1,z2,z209,z4,z5,z6]),(0,[z1,z2,z58,z4,z603,z6]),(0,[z1,z2,z25,z10,z4,z545])],[(0,[z1,z2,z9,z4,z93,z6]),(0,[z1,z2,z9,z4,z27,z6])],[(0,[z2,z10,z128,z747,z5,z6]),(0,[z1,z2,z10,z446,z291,z6])],[(0,[z1,z2,z10,z4,z5,z15]),(0,[z1,z38,z244,z22,z5,z6])],[(0,[z1,z111,z132,z2,z5,z6]),(0,[z1,z2,z10,z1313,z5,z6]),(0,[z1314,z1,z2,z10,z4,z5]),(0,[z1,z2,z10,z968,z5,z6])],[(0,[z127,z1,z2,z4,z5,z105]),(0,[z1,z2,z10,z5,z1315,z6]),(0,[z1,z687,z10,z22,z5,z6]),(0,[z1,z2,z1316,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z714])],[(0,[z1,z2,z10,z4,z5,z1317]),(0,[z1,z2,z4,z1318,z5,z6]),(0,[z83,z1,z2,z8,z4,z5]),(0,[z1,z2,z10,z1319,z5,z6]),(0,[z1,z7,z10,z4,z171,z199])],[(0,[z1,z2,z10,z1320,z5,z6]),(0,[z1,z2,z10,z1321,z5,z6]),(0,[z1,z2,z4,z5,z1322,z6])],[(0,[z1,z2,z151,z531,z5,z6]),(0,[z1,z2,z4,z5,z1323,z6]),(0,[z1,z2,z10,z4,z44,z6]),(0,[z1324,z2,z10,z4,z5,z6]),(0,[z1,z2,z10,z4,z1325,z6]),(0,[z1,z2,z4,z5,z1326,z6])],[(0,[z1,z2,z151,z389,z5,z6]),(0,[z1,z2,z4,z5,z1327,z6]),(0,[z452,z2,z10,z4,z5,z13]),(0,[z1,z2,z1328,z4,z5,z6]),(0,[z449,z2,z4,z5,z682,z6]),(0,[z1,z2,z10,z126,z454,z5])],[(0,[z1,z2,z8,z4,z5,z359]),(0,[z1,z2,z552,z186,z5,z6]),(0,[z1,z2,z175,z9,z10,z6]),(0,[z1,z2,z8,z4,z200,z5]),(0,[z1,z21,z2,z256,z5,z6])],[(0,[z1,z2,z1329,z4,z5,z6]),(0,[z1,z2,z10,z4,z1330,z6]),(0,[z1,z2,z10,z4,z1110,z6]),(0,[z1,z2,z10,z4,z42,z719])],[(0,[z1,z2,z1331,z10,z4,z5]),(0,[z1,z2,z1332,z4,z5,z6]),(0,[z1,z2,z8,z186,z5,z91]),(0,[z1,z2,z92,z4,z303,z6])],[(0,[z1,z2,z10,z4,z1333,z6]),(0,[z1,z2,z43,z4,z5,z91]),(0,[z1,z21,z2,z411,z10,z6]),(0,[z1,z2,z43,z137,z4,z5])]],
   [[(0,[z1,z2,z10,z4,z1334,z6]),(0,[z1,z2,z8,z597,z4,z5]),(0,[z1,z2,z552,z4,z42,z5]),(0,[z1,z2,z391,z150,z5,z6])],[(0,[z1,z2,z1335,z4,z5,z6]),(0,[z317,z1,z201,z4,z5,z6])],[(0,[z317,z198,z10,z4,z173,z6]),(0,[z160,z452,z2,z10,z4,z5]),(0,[z1,z2,z4,z539,z6,z250])],[(0,[z1,z2,z10,z4,z1336,z6]),(0,[z1,z2,z10,z5,z1337,z6]),(0,[z1,z2,z4,z5,z1338,z6]),(0,[z449,z1,z2,z210,z4,z5]),(0,[z1,z2,z4,z1339,z5,z6]),(0,[z1,z2,z96,z234,z4,z5])],[(0,[z1,z2,z25,z31,z4,z5])],[(0,[z1,z2,z10,z4,z1340,z6])],[(0,[z1341,z2,z10,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1342,z6]),(0,[z1,z2,z10,z4,z5,z1343]),(0,[z1,z2,z4,z5,z6,z1344]),(0,[z1,z2,z4,z340,z320,z5]),(0,[z0,z1,z2,z556,z4,z5]),(0,[z1,z2,z175,z334,z5,z6]),(0,[z1,z2,z4,z5,z6,z1345]),(0,[z1,z2,z209,z126,z5,z90]),(0,[z1,z2,z25,z213,z4,z130])],[(0,[z1,z2,z4,z1346,z5,z6]),(0,[z1,z415,z2,z8,z5,z6]),(0,[z1,z21,z2,z256,z4,z6])],[(0,[z1,z2,z4,z5,z711,z344]),(0,[z198,z2,z10,z4,z733,z6]),(0,[z59,z271,z2,z8,z4,z5]),(0,[z1,z19,z832,z4,z5,z6]),(0,[z1,z104,z4,z5,z538,z6]),(0,[z1,z2,z1347,z10,z4,z5])],[],[(0,[z1,z2,z151,z4,z5,z344]),(0,[z271,z2,z98,z4,z5,z6]),(0,[z1,z2,z10,z1348,z5,z6]),(0,[z2,z8,z4,z5,z183,z91]),(0,[z1,z2,z4,z5,z27,z97]),(0,[z1,z2,z4,z5,z1349,z6])],[(0,[z76,z87,z10,z531,z5,z6]),(0,[z139,z1,z132,z2,z4,z6]),(0,[z1350,z1,z10,z4,z5,z6])],[(0,[z76,z87,z10,z389,z5,z6]),(0,[z1,z2,z4,z5,z6,z1190]),(0,[z1,z415,z2,z402,z10,z5]),(0,[z1,z2,z8,z446,z5,z6]),(0,[z1,z2,z4,z5,z1351,z6]),(0,[z1,z2,z1352,z4,z5,z6])],[(0,[z88,z2,z10,z128,z5,z61]),(0,[z1,z10,z4,z1008,z107,z6]),(0,[z1,z2,z968,z60,z5,z6]),(0,[z1,z2,z10,z26,z24,z6]),(0,[z1,z2,z8,z4,z5,z592])],[(0,[z1,z132,z2,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 504) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 504).take 503) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1007).take 323) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1330)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [504, 503, 323] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 140).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 140).take 130).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 270).take 136).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 406).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [140, 130, 136, 106] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_88661

theorem PEqualNP.Outside.L_meta_88661 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035272 * 2 ^ 32 + 3905456264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035272 * 2 ^ 32 + 3905456264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88661.solve