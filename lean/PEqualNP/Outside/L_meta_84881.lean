import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84881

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
  Nat.testBit (3941132424 * 2 ^ 32 + 3938502656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x818761d6c6be30d0#64 ++ 0x02061d875b1af8c3#64 ++ 0xcf8fe3ffcffe31fe#64 ++ 0xdf3e3f8fff3ff8c7#64 : BitVec 256),
   (0x1430ac2b5186d748#64 ++ 0x0850c2b0ad461b5d#64 ++ 0xf470fc3ff18fffdf#64 ++ 0x7fd1c3f0ffc63fff#64 : BitVec 256),
   (0xe85b16ce2e0b7a04#64 ++ 0x47a16c5b38b82de8#64 ++ 0xf87f1fce3e0ffe2b#64 ++ 0x6fe1fc7f38f83ff8#64 : BitVec 256),
   (0x3e801b703b502d82#64 ++ 0x24fa006dc0ed40b6#64 ++ 0xbf801ff03ff03ff3#64 ++ 0xfefe007fc0ffc0ff#64 : BitVec 256),
   (0x7f6de0003ded8001#64 ++ 0x19fdb78000f7b600#64 ++ 0xffffe0003fffc003#64 ++ 0x8bffff8000ffff00#64 : BitVec 256),
   (0x7ffedfbd80000000#64 ++ 0xf1fffb7ef6000000#64 ++ 0x7fffffffc000003c#64 ++ 0x0dffffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 9]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z1 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z2 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z3 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x7fffffffc000003c 0x0dffffffff000000

def z4 : W := mkw 0x7ffeffbfc086d248 0xf9fffbfeff021b49 0x7fffffffc00fc03c 0x0dffffffff003f00

def z5 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z6 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z7 : W := mkw 0x800100402e092804 0x0600040100b824a0 0x000000000e000000 0x0000000000380000

def z8 : W := mkw 0x818741d486382090 0x02061d075218e082 0x4f8fe3ffce70003c 0x8d3e3f8fff39c000

def z9 : W := mkw 0x0186419480000000 0x0006190652000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z10 : W := mkw 0x1420a82151848548 0x085082a085461215 0x0400e031c18001d4 0x10100380c7060007

def z11 : W := mkw 0x416de00004ad8001 0x1905b7800012b600 0x407fe000000fc000 0x0101ff8000003f00

def z12 : W := mkw 0xbf877bf6fffe3dd2 0x26fe1defdbfff8f7 0xff8ffffffffe3fff 0xfffe3ffffffff8ff

def z13 : W := mkw 0x1680093011500582 0x205a0024c0454016 0x0780003001f001d0 0x901e0000c007c007

def z14 : W := mkw 0x7ffedfbd91500582 0xf1fffb7ef6454016 0x7fffffffc1f001fc 0x9dffffffff07c007

def z15 : W := mkw 0x556de00015ad8001 0x1955b7800056b600 0xf47fe000318fc003 0x0bd1ff8000c63f00

def z16 : W := mkw 0x0000000200025200 0x0000000008000948 0x80000000300ffe03 0x6200000000c03ff8

def z17 : W := mkw 0x000020025186d748 0x0800008009461b5d 0x80000000318fffc3 0x7200000000c63fff

def z18 : W := mkw 0x6bce539480000000 0xf1af394e52000000 0x0b8f03c000000020 0x002e3c0f00000000

def z19 : W := mkw 0x7ffedfbf80025200 0xf1fffb7efe000948 0xfffffffff00ffe3f 0x6fffffffffc03ff8

def z20 : W := mkw 0x7f6de8217ded8549 0x19fdb7a085f7b615 0xffffe031ffffc1d7 0x9bffff80c7ffff07

def z21 : W := mkw 0x3e801b3000000000 0x20fa006cc0000000 0x3f801ff000000030 0x0cfe007fc0000000

def z22 : W := mkw 0x417ec48d80000000 0xd105fb1236000000 0x407fe00fc000000c 0x0101ff803f000000

def z23 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0x800000000ffe31c2 0xd2000000003ff8c7

def z24 : W := mkw 0x81b7e5dfc6bef2d8 0x0a06df977f1afbcb 0xcfffe3ffcffff1fe 0xdf3fff8fff3fffc7

def z25 : W := mkw 0x0105600004ac0000 0x000415800012b000 0x400fe000000e0000 0x01003f8000003800

def z26 : W := mkw 0x00921ffd82102d82 0xe402487ff60840b6 0x00001fffc0003ffc 0x7400007fff0000ff

def z27 : W := mkw 0x000120003ded8001 0x0800048000f7b600 0x800000003fffc003 0x8200000000ffff00

def z28 : W := mkw 0x7f6cc00000000000 0x11fdb30000000000 0x7fffe00000000000 0x09ffff8000000000

def z29 : W := mkw 0x00921fbd80000000 0xe002487ef6000000 0x00001fffc000003c 0x0400007fff000000

def z30 : W := mkw 0x0001000004080000 0x0000040000102000 0xc80f00000e0e0002 0x0b203c0000383800

def z31 : W := mkw 0x7ee89b703b51ad83 0x3dfba26dc0ed46b6 0xbff01ff03ff1fff3 0xfeffc07fc0ffc7ff

def z32 : W := mkw 0xffffffffeebf7ad4 0xf7ffffffffbafdeb 0xffffffffffffffff 0xffffffffffffffff

def z33 : W := mkw 0x7f6dc0002c090000 0x11fdb70000b02400 0xffffe0003e0fc003 0x0bffff8000f83f00

def z34 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z35 : W := mkw 0x00801b7002102d82 0x2402006dc00840b6 0x00001ff000003ff0 0x7400007fc00000ff

def z36 : W := mkw 0x818761d6fffe3dd2 0x06061d875bfff8f7 0xcf8fe3fffffe3fff 0xff3e3f8ffffff8ff

def z37 : W := mkw 0x1400282251861540 0x005000a089461855 0xf400fc3ff18e3fdf 0x7fd003f0ffc638ff

def z38 : W := mkw 0x7e789e2939418001 0xf9f9e278a4e50600 0x30701c003001c001 0x00c1c07000c00700

def z39 : W := mkw 0x80000042421230d0 0x02000001090848c3 0x00000000000031c0 0x50000000000000c7

def z40 : W := mkw 0x0012168c00000000 0x4000485a30000000 0x00001fce00000028 0x0400007f38000000

def z41 : W := mkw 0xffffdfffae0b7a04 0xf7ffff7ffeb82de8 0xfffffffffe0ffe3f 0x6ffffffffff83ff8

def z42 : W := mkw 0x00100c2b40025748 0x00004030ad00095d 0xf0701c3ff00fffdf 0x7fc1c070ffc03fff

def z43 : W := mkw 0x288013502a102880 0x04a2004d40a840a2 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z44 : W := mkw 0x6a48000028410001 0x11a9200000a10400 0x0000000000000000 0x0000000000000000

def z45 : W := mkw 0x0000200051848548 0x0800008001461215 0x00000000018001c0 0x1000000000060007

def z46 : W := mkw 0x0010040a00025200 0x0000401028000948 0xf0701c0e300ffe0b 0x6fc1c07038c03ff8

def z47 : W := mkw 0xfc7bbeef7f8fff4c 0x4ff1eefbbdfe3ffd 0xfc7fffffff8fffff 0x7ff1fffffffe3fff

def z48 : W := mkw 0x685a168c00000000 0x41a1685a30000000 0x787f1fce00000028 0x0de1fc7f38000000

def z49 : W := mkw 0x7ffedffdbb502d82 0xf5fffb7ff6ed40b6 0xfffffffffff03fff 0xffffffffffffc0ff

def z50 : W := mkw 0x7ffedfbda8014a04 0xf5fffb7ef6a00528 0x7ffffffff001ce3d 0x2dffffffffc00738

def z51 : W := mkw 0x0080015002102080 0x0002000540084082 0x000003f0000031f0 0x5400000fc00000c7

def z52 : W := mkw 0x800300c6060a3000 0x02000c03181828c0 0xc80f03ce0e0e302a 0x4f203c0f383838c0

def z53 : W := mkw 0xe9df77deeebf7ad4 0x47a77ddf7bbafdeb 0xffffffffffffffff 0xffffffffffffffff

def z54 : W := mkw 0x818741d6c63a30d0 0x02061d075b18e8c3 0x0b8f03ffce7031fc 0xd42e3c0fff39c0c7

def z55 : W := mkw 0x7feed39480000000 0xf1ffbb4e52000000 0x7fffe3c000000020 0x09ffff8f00000000

def z56 : W := mkw 0xeacb13d42e592886 0x67ab2c4f50b964a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z57 : W := mkw 0x00800110c01000d0 0x0002000443004003 0x00000031c00001d4 0x10000000c7000007

def z58 : W := mkw 0x6a48120000000000 0xf1a9204800000000 0x0000000000000000 0x0000000000000000

def z59 : W := mkw 0xffeffbf6ffffbdd3 0x3fffbfefdbfffef7 0xffffffffffffffff 0xffffffffffffffff

def z60 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0x707fe000300fc001 0x01c1ff8000c03f00

def z61 : W := mkw 0x809217dec2127ad4 0x4602485f7b0849eb 0x00001fffc0003ffc 0x7400007fff0000ff

def z62 : W := mkw 0x808201d482102090 0x0202080752084082 0x000003c000000020 0x0000000f00000000

def z63 : W := mkw 0x0105600004ac0000 0x000415800012b000 0xcf8fe0000ffe0002 0x8b3e3f80003ff800

def z64 : W := mkw 0x7e68800039418001 0x19f9a20000e50600 0x307000003001c001 0x00c1c00000c00700

def z65 : W := mkw 0x00100c2900000000 0x00004030a4000000 0x00001c3fc000001c 0x04000070ff000000

def z66 : W := mkw 0x14308c2900000000 0x0050c230a4000000 0x7470fc3fc000001c 0x0dd1c3f0ff000000

def z67 : W := mkw 0x800100422e0b7a04 0x0600040108b82de8 0x800000003e0ffe03 0x6200000000f83ff8

def z68 : W := mkw 0x0080015002102080 0x0002000540084082 0x8f8003f00ff031f2 0xde3e000fc03fc0c7

def z69 : W := mkw 0x7fedfb703ffdad83 0x3dffb7edc0fff6b6 0xfffffff03ffffff3 0xffffffffc0ffffff

def z70 : W := mkw 0x81876196c4ae1050 0x02061d865b12b841 0x4f8fe3ffc00e003c 0x0d3e3f8fff003800

def z71 : W := mkw 0xff6fe086fdef9051 0x1bfdbf821bf7be41 0xffffe00fffffc00f 0x8bffff803fffff00

def z72 : W := mkw 0x7fecc93180000000 0xb1ffb324c6000000 0x7fffe031c0000014 0x09ffff80c7000000

def z73 : W := mkw 0x7e69a0003ded8001 0x19f9a68000f7b600 0xb07000003fffc003 0x82c1c00000ffff00

def z74 : W := mkw 0x3e001a2039400d02 0x24f8006880e50034 0xb4001c3031803fd3 0x7ed00070c0c600ff

def z75 : W := mkw 0x1600082011400502 0x2058002080450014 0x0000000000000000 0x0000000000000000

def z76 : W := mkw 0x819777dec6be7ad4 0x46065ddf7b1af9eb 0xcf8fffffcffe3ffe 0xff3e3fffff3ff8ff

def z77 : W := mkw 0xe85b36ce6ebf7ad4 0x47a16cdb39bafdeb 0xf87f1fce3fffffeb 0xffe1fc7f38ffffff

def z78 : W := mkw 0x0000000000000000 0x0000000000000000 0x8f8000000ff00002 0x8a3e0000003fc000

def z79 : W := mkw 0x0104600000a40000 0x0004118000029000 0x0780e00001f00000 0x801e03800007c000

def z80 : W := mkw 0x7ffedfbdb9418001 0xf9fffb7ef6e50600 0x7ffffffff001c03d 0x0dffffffffc00700

def z81 : W := mkw 0x801304ce060a7200 0x02004c13381829c8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z82 : W := mkw 0x01846112c0b610d0 0x000611844b02d843 0xc780e03fc1fe31de 0xdf1e0380ff07f8c7

def z83 : W := mkw 0x280012402a002800 0x04a0004900a800a0 0xb8001fc03e003e23 0x6ee0007f00f800f8

def z84 : W := mkw 0x684900002c090000 0x01a1240000b02400 0xf87f00003e0fc003 0x0be1fc0000f83f00

def z85 : W := mkw 0x0185615006bc2080 0x00061585401af082 0xcf8fe3f00ffe31f2 0xdf3e3f8fc03ff8c7

def z86 : W := mkw 0x000000403b502d82 0x0400000100ed40b6 0x800000003ff03fc3 0xf200000000ffc0ff

def z87 : W := mkw 0x14308c291100c708 0x0850c230a444031c 0x7470fc3ff001ce1d 0x2dd1c3f0ffc00738

def z88 : W := mkw 0x280012403b502d82 0x04a0004900ed40b6 0xb8001fc03ff03fe3 0xfee0007f00ffc0ff

def z89 : W := mkw 0x3e00000039400000 0x00f8000000e50000 0xbf8000003ff00003 0x8afe000000ffc000

def z90 : W := mkw 0x7ffedfbdb9400000 0xf1fffb7ef6e50000 0xfffffffffff0003f 0x8fffffffffffc000

def z91 : W := mkw 0x14100c2b51025748 0x00504030ad44095d 0xb4001c3ff1803fdf 0x7ed00070ffc600ff

def z92 : W := mkw 0x01856110c4bc00d0 0x000615844312f003 0xcf8fe031cffe01d6 0x9b3e3f80c73ff807

def z93 : W := mkw 0x01846110c0b400d0 0x000611844302d003 0x0780e031c1f001d4 0x901e0380c707c007

def z94 : W := mkw 0x8001004006382090 0x020004010018e082 0x000000000e700000 0x800000000039c000

def z95 : W := mkw 0x1725e00015ec8001 0x185c97800057b200 0xcf8fe0000ffe0002 0x8b3e3f80003ff800

def z96 : W := mkw 0x0030a40b4086d248 0x0800c2902d021b49 0x4070e00fc00fc00c 0x0101c3803f003f00

def z97 : W := mkw 0x1400082011000500 0x0050002080440014 0xb4001c3031803fd3 0x7ed00070c0c600ff

def z98 : W := mkw 0x1420a00011848000 0x0850828000461200 0xf470e000318fc003 0x0bd1c38000c63f00

def z99 : W := mkw 0x417ee48fc086d248 0xd905fb923f021b49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z100 : W := mkw 0x557dec2b55afd749 0x1955f7b0ad56bf5d 0xf47ffc3ff18fffdf 0x7fd1fff0ffc63fff

def z101 : W := mkw 0x6bce539480000000 0xf1af394e52000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z102 : W := mkw 0xfedb1ffe3f5b7f86 0x67fb6c7ff8fd6dfe 0xffff1ffe3ffffffb 0xfffffc7ff8ffffff

def z103 : W := mkw 0x685916082c094a04 0x45a1645820b02528 0xf87f1c003e0fce03 0x2be1fc7000f83f38

def z104 : W := mkw 0x800120423feffa05 0x0e00048108ffbfe8 0x800000003ffffe03 0xe200000000fffff8

def z105 : W := mkw 0x000020025186d748 0x0800008009461b5d 0xc400e03ff18fffdf 0x7f100380ffc63fff

def z106 : W := mkw 0x6b6de0002ced8001 0x19adb78000b3b600 0x4bffe0000e7fc000 0x812fff800039ff00

def z107 : W := mkw 0x0000200240861040 0x0000008009021841 0xc400e03fc18e31de 0x5f100380ff0638c7

def z108 : W := mkw 0x818741d486382090 0x02061d075218e082 0x0b8f03c00e700020 0x802e3c0f0039c000

def z109 : W := mkw 0xe84b12c42e092804 0x47a12c4b10b824a0 0x080f03c00e000020 0x00203c0f00380000

def z110 : W := mkw 0x1430a40b5186d248 0x0850c2902d461b49 0xf470e00ff18fc00f 0x0bd1c3803fc63f00

def z111 : W := mkw 0x1734ec2b51e6d749 0x185cd3b0ad479b5d 0xf7f0fc3ff1ffffdf 0xffdfc3f0ffc7ffff

def z112 : W := mkw 0x14308c2b1102d708 0x0850c230ac440b5c 0xf0701c0e300ffe0b 0x6fc1c07038c03ff8

def z113 : W := mkw 0x3ea0bb703bd4ad82 0x2cfa82edc0ef52b6 0xfff0fff03ffffff3 0xffffc3ffc0ffffff

def z114 : W := mkw 0xffefe1d4bffda091 0x1bffbf8752fff682 0xffffe3c03fffc023 0x8bffff8f00ffff00

def z115 : W := mkw 0x14100c2a11025700 0x00504030a844095c 0xf4701c3e318fffdb 0x7fd1c070f8c63fff

def z116 : W := mkw 0x808321d6c6be30d0 0x02020c875b1af8c3 0x800003ffcffe31fe 0xd600000fff3ff8c7

def z117 : W := mkw 0xe84900422e0b7a04 0x07a1240108b82de8 0xf87f00003e0ffe03 0x6be1fc0000f83ff8

def z118 : W := mkw 0xe95f76ce2eaf7a04 0x47a57ddb38babde8 0xffffffce3ffffe2b 0xefffffff38fffff8

def z119 : W := mkw 0x7f7ed68c00000000 0x51fdfb5a30000000 0x7fffffce00000028 0x0dffffff38000000

def z120 : W := mkw 0x7e7896083941ca05 0x5df9e25820e50728 0x30701c003001ce01 0x20c1c07000c00738

def z121 : W := mkw 0x01866194c0b400d0 0x000619865302d003 0x4f8fe3ffc1f001fc 0x9d3e3f8fff07c007

def z122 : W := mkw 0x0000004002102080 0x0000000100084082 0x800000000ff031c2 0xd2000000003fc0c7

def z123 : W := mkw 0x95a7e1d6d7beb0d0 0x0a569f875b5efac3 0xffffe3fffffff1ff 0xdfffff8fffffffc7

def z124 : W := mkw 0x14308c291100c708 0x0850c230a444031c 0x30701c003001ce01 0x20c1c07000c00738

def z125 : W := mkw 0x697ed68d80000000 0xd1a5fb5a36000000 0x787fffcfc000002c 0x0de1ffff3f000000

def z126 : W := mkw 0x0000200011e48001 0x0800008000479200 0x0000000001f00000 0x800000000007c000

def z127 : W := mkw 0x16801b7013502d82 0x245a006dc04d40b6 0x07801ff001f03ff0 0xf41e007fc007c0ff

def z128 : W := mkw 0x7f7ccc2900000000 0x11fdf330a4000000 0x7ffffc3fc000001c 0x0dfffff0ff000000

def z129 : W := mkw 0x416cc00000000000 0x1105b30000000000 0x407fe00000000000 0x0101ff8000000000

def z130 : W := mkw 0x0186419480000000 0x0006190652000000 0x0b8f03c000000020 0x002e3c0f00000000

def z131 : W := mkw 0x6858160828014a04 0x45a1605820a00528 0x30701c003001ce01 0x20c1c07000c00738

def z132 : W := mkw 0x3e801b3011000500 0x20fa006cc0440014 0xbf801ff031803ff3 0x7efe007fc0c600ff

def z133 : W := mkw 0xa80312c62e0a3800 0x06a00c4b18b828e0 0xf80f1fce3e0e3e2b 0x6fe03c7f38f838f8

def z134 : W := mkw 0x6848000028010000 0x01a1200000a00400 0x307000003001c001 0x00c1c00000c00700

def z135 : W := mkw 0x69de579c80000000 0x41a7795e72000000 0x7fffffffc000003c 0x0dffffffff000000

def z136 : W := mkw 0x7f7dec2b7defd749 0x19fdf7b0adf7bf5d 0xfffffc3fffffffdf 0xfffffff0ffffffff

def z137 : W := mkw 0x1480097013102580 0x00520025c04c4096 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z138 : W := mkw 0x95b7edffd7bef7d8 0x0a56dfb7ff5efbdf 0xffffffffffffffff 0xffffffffffffffff

def z139 : W := mkw 0x80821bf6c2123dd2 0x2602086fdb0848f7 0x00001fffc0003ffc 0x7400007fff0000ff

def z140 : W := mkw 0x1620882100000000 0xb058822084000000 0x0000000000000000 0x0000000000000000

def z141 : W := mkw 0xffffdffd86382090 0xf3ffff7ff618e082 0x7fffffffce70003c 0x8dffffffff39c000

def z142 : W := mkw 0xff6ff2c43feda805 0x5ffdbfcb10ffb6a0 0xffffe3c03fffc023 0x8bffff8f00ffff00

def z143 : W := mkw 0x7e581e2839414f06 0x65f96078a0e5053c 0x30701c003001ce01 0x20c1c07000c00738

def z144 : W := mkw 0x3eb0bf7b7bd6ffca 0x2cfac2fdedef5bff 0xfff0ffffffffffff 0xffffc3ffffffffff

def z145 : W := mkw 0x00100c2b40025748 0x00004030ad00095d 0x00001c3fc0003fdc 0x74000070ff0000ff

def z146 : W := mkw 0x808201d6c21230d0 0x020208075b0848c3 0x000003ffc00031fc 0x5400000fff0000c7

def z147 : W := mkw 0x8001204257bef7d8 0x0a000481095efbdf 0x800000003fffffc3 0xf200000000ffffff

def z148 : W := mkw 0x7fffffbdbded8001 0xf9fffffef6f7b600 0xffffffffffffc03f 0x8fffffffffffff00

def z149 : W := mkw 0x0000000011500582 0x0000000000454016 0x0000000001f001c0 0x900000000007c007

def z150 : W := mkw 0x17b6dfbd80000000 0xf05edb7ef6000000 0x0780ffffc000003c 0x041e03ffff000000

def z151 : W := mkw 0x7e68800000000000 0x11f9a20000000000 0x3070000000000000 0x00c1c00000000000

def z152 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x3bff1fc000000020 0x00effc7f00000000

def z153 : W := mkw 0x1525e00015ac8000 0x085497800056b200 0xffffe0003fffc003 0x8bffff8000ffff00

def z154 : W := mkw 0x3ea0bb717bd4adca 0x2cfa82edc5ef52b7 0xbf80fff1fff03ff7 0xfefe03ffc7ffc0ff

def z155 : W := mkw 0xfedb1ffe2e0b7a04 0x67fb6c7ff8b82de8 0xffff1ffe3e0ffe3b 0x6ffffc7ff8f83ff8

def z156 : W := mkw 0xc05b04ce2e0b7a04 0x47016c1338b82de8 0xc07f000e3e0ffe0b 0x6301fc0038f83ff8

def z157 : W := mkw 0x0000004002002000 0x0000000100080080 0x880003c00e003022 0x4e20000f003800c0

def z158 : W := mkw 0x81076086c4ae1050 0x02041d821b12b841 0x400fe00fc00e000c 0x01003f803f003800

def z159 : W := mkw 0xc05b048e040b5204 0x43016c1238102d48 0x407f000e000fc008 0x0101fc0038003f00

def z160 : W := mkw 0x8000004202027a04 0x06000001080809e8 0x0000000000003e00 0x60000000000000f8

def z161 : W := mkw 0xe85a16ce2a037a04 0x47a1685b38a80de8 0x30701fce3001fe29 0x64c1c07f38c007f8

def z162 : W := mkw 0x1400082000000000 0x0050002080000000 0x34001c3000000010 0x0cd00070c0000000

def z163 : W := mkw 0x685a168e00025200 0x41a1685a38000948 0xf87f1fce300ffe2b 0x6fe1fc7f38c03ff8

def z164 : W := mkw 0x01046000c0a40050 0x0004118003029001 0x0000e001c0000004 0x0000038007000000

def z165 : W := mkw 0x0000000000000000 0x0000000000000000 0xf0700000300fc003 0x0bc1c00000c03f00

def z166 : W := mkw 0x1600000011400000 0x0058000000450000 0x0780000001f00000 0x801e00000007c000

def z167 : W := mkw 0x0124e00000a48001 0x1804938000029200 0x0000e00000000000 0x0000038000000000

def z168 : W := mkw 0x4058040800014204 0x4101601020000508 0x007000000001c000 0x0001c00000000700

def z169 : W := mkw 0x80030086040a1000 0x02000c0218102840 0x400f000e000e0008 0x01003c0038003800

def z170 : W := mkw 0x2a8013502a502882 0x24aa004d40a940a2 0x0b8003c00e700020 0x802e000f0039c000

def z171 : W := mkw 0xfdffffffffbfffdc 0x4ff7fffffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z172 : W := mkw 0x1430ac291184c708 0x0850c2b0a446131c 0xf470fc00318fce03 0x2bd1c3f000c63f38

def z173 : W := mkw 0x800200c602023000 0x02000803180808c0 0x000003ce00003028 0x4400000f380000c0

def z174 : W := mkw 0x14b29fbd80000000 0xe052ca7ef6000000 0x7470ffffc000003c 0x0dd1c3ffff000000

def z175 : W := mkw 0x6b4d40002c690001 0x11ad350000b1a400 0x0b8f00000e700000 0x802e3c000039c000

def z176 : W := mkw 0x2a8013502a502882 0x24aa004d40a940a2 0xbb801fc03e703e23 0xeeee007f00f9c0f8

def z177 : W := mkw 0x17a4e93011f48583 0x385e93a4c047d216 0x0780e03001f001d0 0x901e0380c007c007

def z178 : W := mkw 0xff7ff6ce3feffa05 0x5ffdffdb38ffbfe8 0xffffffce3ffffe2b 0xefffffff38fffff8

def z179 : W := mkw 0x0105600244ae1040 0x000415800912b841 0xcf8fe03fcffe31de 0xdf3e3f80ff3ff8c7

def z180 : W := mkw 0x3eb09f793b502d82 0x24fac27de4ed40b6 0xfff0fffffff03fff 0xffffc3ffffffc0ff

def z181 : W := mkw 0xfffffffe3fffff87 0x7ffffffff8fffffe 0xfffffffe3ffffffb 0xfffffffff8ffffff

def z182 : W := mkw 0x801216ce02027a04 0x4600485b380809e8 0x00001fce00003e28 0x6400007f380000f8

def z183 : W := mkw 0x0184411080000000 0x0006110442000000 0x0780e031c0000014 0x001e0380c7000000

def z184 : W := mkw 0x17a4c93180000000 0xb05e9324c6000000 0x0780e031c0000014 0x001e0380c7000000

def z185 : W := mkw 0x1400082011000500 0x0050002080440014 0x30001c0030000e01 0x20c0007000c00038

def z186 : W := mkw 0x80920dffc21277d8 0x02024837ff0849df 0x00001fffc0003ffc 0x7400007fff0000ff

def z187 : W := mkw 0x7e789e2939400d02 0xf5f9e278a4e50034 0x30701c0030000e01 0x20c1c07000c00038

def z188 : W := mkw 0x3e801b3039400d02 0x24fa006cc0e50034 0x3f801ff030000e31 0x2cfe007fc0c00038

def z189 : W := mkw 0xe85b36ce6e8f7a44 0x47a16cdb39ba3de9 0xfc7fffffff8fffff 0x7ff1fffffffe3fff

def z190 : W := mkw 0x4068800000018001 0x1901a20000000600 0x007000000001c000 0x0001c00000000700

def z191 : W := mkw 0xe85b16ce3f5b7f86 0x47a16c5b38fd6dfe 0xf87f1fce3fffffeb 0xffe1fc7f38ffffff

def z192 : W := mkw 0xff7fe48e3defd205 0x5bfdff9238f7bf48 0xffffe00e3fffc00b 0x8bffff8038ffff00

def z193 : W := mkw 0x010560003ded8001 0x0804158000f7b600 0xcf8fe0003fffc003 0x8b3e3f8000ffff00

def z194 : W := mkw 0xc04b008404090004 0x43012c0210102400 0x000f000000000000 0x00003c0000000000

def z195 : W := mkw 0xebcf41d4ae792091 0x13af3d0752b9e482 0x0b8f03c00e700020 0x802e3c0f0039c000

def z196 : W := mkw 0xfe7b9eef2e0b7a04 0xf7f9ee7bbcb82de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z197 : W := mkw 0x17a6c9b580000000 0xb05e9b26d6000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z198 : W := mkw 0xe85b16cc2e092804 0x47a16c5b30b824a0 0x787f1fce0e000028 0x0de1fc7f38380000

def z199 : W := mkw 0x684a128400000000 0x41a1284a10000000 0x080f03c000000020 0x00203c0f00000000

def z200 : W := mkw 0x818761d4c6bc20d0 0x02061d87531af083 0x0f8fe3f1cff001f4 0x903e3f8fc73fc007

def z201 : W := mkw 0x14308c2911000500 0x0050c230a4440014 0xf470fc3ff1803fdf 0x7fd1c3f0ffc600ff

def z202 : W := mkw 0x0000082000000500 0x0000002080000014 0x00001c3000003fd0 0x74000070c00000ff

def z203 : W := mkw 0x1420a00251869040 0x0850828009461a41 0xf470e03ff18ff1df 0x5fd1c380ffc63fc7

def z204 : W := mkw 0x17a4c93191500582 0xb05e9324c6454016 0x0780e031c1f001d4 0x901e0380c707c007

def z205 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0xb0701c00318fffc3 0x72c1c07000c63fff

def z206 : W := mkw 0xbe831bf63f5a3d82 0x26fa0c6fd8fd68f6 0xff8f1ffe3ffe3ffb 0xfffe3c7ff8fff8ff

def z207 : W := mkw 0xfc7bb6ce3f8ffa04 0x4ff1eedb38fe3fe8 0xfc7fffce3f8ffe2b 0x6ff1ffff38fe3ff8

def z208 : W := mkw 0xe84b12c62e0b3804 0x47a12c4b18b82ce0 0xc80f03ce0e0e302a 0x4f203c0f383838c0

def z209 : W := mkw 0x1400000011000000 0x0050000000440000 0xb400000031800003 0x0ad0000000c60000

def z210 : W := mkw 0x3c30be6b7b86ff48 0x0cf0c2f9adee1bfd 0xfc70ffffff8fffff 0x7ff1c3fffffe3fff

def z211 : W := mkw 0xeb4f52c42e692805 0x57ad3d4b10b9a4a0 0x0b8f03c00e700020 0x802e3c0f0039c000

def z212 : W := mkw 0x3e001a2039400d02 0x24f8006880e50034 0x30001c0030000e01 0x20c0007000c00038

def z213 : W := mkw 0x7e789e2900000000 0xf1f9e278a4000000 0x30701c0000000000 0x00c1c07000000000

def z214 : W := mkw 0x14308c2b5102d748 0x0850c230ad440b5d 0x30701c3ff001ffdd 0x74c1c070ffc007ff

def z215 : W := mkw 0x00801b7002102d82 0x2402006dc00840b6 0x8f801ff00ff03ff2 0xfe3e007fc03fc0ff

def z216 : W := mkw 0x3e001a603b402d02 0x24f8006980ed00b4 0xb8001fc03e003e23 0x6ee0007f00f800f8

def z217 : W := mkw 0x0184411080300090 0x000611044200c002 0x0380000000700000 0x800e00000001c000

def z218 : W := mkw 0x81856152c6be30d0 0x020615854b1af8c3 0x8780e031cffe31d6 0xd21e0380c73ff8c7

def z219 : W := mkw 0x0000000000000000 0x0000000000000000 0x84000030018031d2 0x5e100000c00600c7

def z220 : W := mkw 0x3e309e293940cf0a 0x2cf8c278a4e5033c 0x30701c003001ce01 0x20c1c07000c00738

def z221 : W := mkw 0x6bde5fbd80000000 0xf1af797ef6000000 0x0b8f1fffc000003c 0x042e3c7fff000000

def z222 : W := mkw 0x6858160a28035a04 0x45a1605828a00d68 0xf0701c0e300ffe0b 0x6fc1c07038c03ff8

def z223 : W := mkw 0x8001200244ae1050 0x020004800912b841 0x00000000000e0000 0x0000000000003800

def z224 : W := mkw 0x7ffedfbd9100c708 0xf9fffb7ef644031c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z225 : W := mkw 0x80921ffe02127f86 0x6602487ff80849fe 0x00001ffe00003ff8 0x7400007ff80000ff

def z226 : W := mkw 0x818661d6c2b630d0 0x020619875b0ad8c3 0x0780e3ffc1f031fc 0xd41e038fff07c0c7

def z227 : W := mkw 0x7ffeffbdc0b400d0 0xf1fffbfef702d003 0x7fffffffc1f001fc 0x9dffffffff07c007

def z228 : W := mkw 0x0304400000600001 0x100c110000018000 0x0380000000700000 0x800e00000001c000

def z229 : W := mkw 0x1420a82151848548 0x085082a085461215 0xb400fc31f1803fd7 0x7ed003f0c7c600ff

def z230 : W := mkw 0x000000001100c708 0x080000000044031c 0x000000003001ce01 0x2000000000c00738

def z231 : W := mkw 0x1724e00011e48001 0x185c938000479200 0x0780e00001f00000 0x801e03800007c000

def z232 : W := mkw 0x16a0a93151d485ca 0x285a82a4c5475217 0x0780e031c1f001d4 0x901e0380c707c007

def z233 : W := mkw 0x000100002c690001 0x0000040000b1a400 0x000000000e700000 0x800000000039c000

def z234 : W := mkw 0x0384411080000000 0xb00e110442000000 0x0380000000000000 0x000e000000000000

def z235 : W := mkw 0x978769f6d7fe35d2 0x225e1da7db5ff8d7 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z236 : W := mkw 0x7f6cc00039418001 0x19fdb30000e50600 0x7fffe0003001c001 0x09ffff8000c00700

def z237 : W := mkw 0x0000000011000500 0x0000000000440014 0x8000000031803fc3 0x7200000000c600ff

def z238 : W := mkw 0x801216ce02027a04 0x4600485b380809e8 0xf0701fce300ffe2b 0x6fc1c07f38c03ff8

def z239 : W := mkw 0x1420a82011848500 0x085082a080461214 0xf470fc30318fffd3 0x7fd1c3f0c0c63fff

def z240 : W := mkw 0xeadb17de2e5b7a86 0x67ab6c5f78b96dea 0xfbff1fce3e7ffe2b 0xefeffc7f38f9fff8

def z241 : W := mkw 0x8012048e00025204 0x4200481238000948 0x0000000e00000008 0x0000000038000000

def z242 : W := mkw 0x41fec59d80000000 0xd107fb1676000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z243 : W := mkw 0xe8db1fffae0b7a04 0xe7a36c7ffeb82de8 0xf87f1ffffe0ffe3f 0x6fe1fc7ffff83ff8

def z244 : W := mkw 0xfffedfffc21230d0 0xf3fffb7fff0848c3 0x7fffffffc00031fc 0x5dffffffff0000c7

def z245 : W := mkw 0x3f24e00039e48001 0x18fc938000e79200 0xbf80e0003ff00003 0x8afe038000ffc000

def z246 : W := mkw 0x3e801b3039400000 0x20fa006cc0e50000 0xbf801ff03ff00033 0x8efe007fc0ffc000

def z247 : W := mkw 0x01965fbd80000000 0xe006597ef6000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z248 : W := mkw 0x7ffeffbfd186d748 0xf9fffbfeff461b5d 0xfffffffff18fffff 0x7fffffffffc63fff

def z249 : W := mkw 0x684912402e092800 0x05a1244900b824a0 0xf87f1fc03e0ffe23 0x6fe1fc7f00f83ff8

def z250 : W := mkw 0x14b0bf7b5396ffca 0x2c52c2fded4e5bff 0xf470fffff18fffff 0x7fd1c3ffffc63fff

def z251 : W := mkw 0x17a4e110d1f480d1 0x185e93844347d203 0x0780e031c1f001d4 0x901e0380c707c007

def z252 : W := mkw 0x3e001a603b502d82 0x24f8006980ed40b6 0xb0001c003ff03fc3 0xf2c0007000ffc0ff

def z253 : W := mkw 0x1430ac295184c748 0x0850c2b0a546131d 0x3470fc31f181cfd5 0x30d1c3f0c7c6073f

def z254 : W := mkw 0x7f7dec293dedc709 0x19fdf7b0a4f7b71c 0xfffffc003fffce03 0xabfffff000ffff38

def z255 : W := mkw 0x81877bf6c6be3dd2 0x26061defdb1af8f7 0xcf8fffffcffe3ffe 0xff3e3fffff3ff8ff

def z256 : W := mkw 0x3f865bb480000000 0x20fe196ed2000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z257 : W := mkw 0xffdf7ffeffff7fd6 0x67ff7dfffbfffdff 0xffffffffffffffff 0xffffffffffffffff

def z258 : W := mkw 0x818741d6860a3000 0x02061d075a1828c0 0xcf8fe3ffce0e303e 0x4f3e3f8fff3838c0

def z259 : W := mkw 0x8107408484280010 0x02041d021210a000 0x000f000000000000 0x00003c0000000000

def z260 : W := mkw 0xe97ff6ce2eaffa05 0x5fa5ffdb38babfe8 0xf87fffce3e0ffe2b 0x6fe1ffff38f83ff8

def z261 : W := mkw 0x7e4900003d490000 0x01f9240000f52400 0xffff00003fffc003 0x8bfffc0000ffff00

def z262 : W := mkw 0x3fa4fb703bf4ad83 0x3cfe93edc0efd2b6 0xbf80fff03ff03ff3 0xfefe03ffc0ffc0ff

def z263 : W := mkw 0xffefe1d6ffffb0d1 0x1bffbf875bfffec3 0xffffe3fffffff1ff 0xdfffff8fffffffc7

def z264 : W := mkw 0xffffdfbf840b5204 0xf3ffff7efe102d48 0x7fffffffc00fc03c 0x0dffffffff003f00

def z265 : W := mkw 0x018641d482102080 0x0006190752084082 0xcf8fe3ffcff031fe 0xdf3e3f8fff3fc0c7

def z266 : W := mkw 0x416de00004ad8001 0x1905b7800012b600 0xcfffe0000fffc002 0x8b3fff80003fff00

def z267 : W := mkw 0xffffffffc6be30d0 0xf3ffffffff1af8c3 0xffffffffcffe31fe 0xdfffffffff3ff8c7

def z268 : W := mkw 0x1420a82351869548 0x085082a08d461a55 0xc400e03fc18e31de 0x5f100380ff0638c7

def z269 : W := mkw 0x3e00082039400500 0x00f8002080e50014 0xbf801c303ff03fd3 0xfefe0070c0ffc0ff

def z270 : W := mkw 0x1420882100000000 0x0050822084000000 0x0400e031c0000014 0x00100380c7000000

def z271 : W := mkw 0xc05b04ce060b7204 0x43016c1338182dc8 0xc87f03ce0e0ff02a 0x4f21fc0f38383fc0

def z272 : W := mkw 0x97a7e9f7c6be30d0 0xb25e9fa7df1af8c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z273 : W := mkw 0x7fffdfbdac690001 0xf1ffff7ef6b1a400 0x7fffffffce70003c 0x8dffffffff39c000

def z274 : W := mkw 0x00921fbfc0025748 0xe002487eff00095d 0x00001fffc0003ffc 0x7400007fff0000ff

def z275 : W := mkw 0x0106408480000000 0x0004190212000000 0x400fe00fc000000c 0x01003f803f000000

def z276 : W := mkw 0x3e0012403b402800 0x04f8004900ed00a0 0xbf801fc03ff03e23 0xeefe007f00ffc0f8

def z277 : W := mkw 0xfffffffffffe3dd2 0xf7fffffffffff8f7 0xfffffffffffe3fff 0xfffffffffffff8ff

def z278 : W := mkw 0x7ffedffdaa002800 0xf5fffb7ff6a800a0 0xfffffffffe003e3f 0x6ffffffffff800f8

def z279 : W := mkw 0x8105604246be30d0 0x02041581091af8c3 0xcf8fe0000ffe31c2 0xdb3e3f80003ff8c7

def z280 : W := mkw 0xe9df77dec6be30d0 0x43a77ddf7b1af8c3 0xffffffffcffe31fe 0xdfffffffff3ff8c7

def z281 : W := mkw 0x3fa4db71bb502d82 0xb4fe936dc6ed40b6 0xbf80fff1fff03ff7 0xfefe03ffc7ffc0ff

def z282 : W := mkw 0x0105400004280000 0x000415000010a000 0x0b8f00000e700000 0x802e3c000039c000

def z283 : W := mkw 0x7f6ce00011848000 0x19fdb38000461200 0xffffe000318fc003 0x0bffff8000c63f00

def z284 : W := mkw 0x41fedfbd80000000 0xf107fb7ef6000000 0x407fffffc000003c 0x0501ffffff000000

def z285 : W := mkw 0xfc7b9eef3f0bff0c 0x4ff1ee7bbcfc2ffc 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z286 : W := mkw 0x7f7fe48dbded8001 0xd9fdff9236f7b600 0xffffe00fffffc00f 0x8bffff803fffff00

def z287 : W := mkw 0xe9cf53d4ae392894 0x47a73d4f52b8e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z288 : W := mkw 0x280012402a002800 0x04a0004900a800a0 0x080003c00e000020 0x0020000f00380000

def z289 : W := mkw 0x7e789e2900000000 0xf1f9e278a4000000 0x7470fc3fc000001c 0x0dd1c3f0ff000000

def z290 : W := mkw 0x405a048c00000000 0x4101681230000000 0x407f000e00000008 0x0101fc0038000000

def z291 : W := mkw 0x3e801b3039500d82 0x24fa006cc0e54036 0x37801c3031f00fd1 0xb0de0070c0c7c03f

def z292 : W := mkw 0x818761d6d7bef7d8 0x0a061d875b5efbdf 0xcf8fe3ffffffffff 0xff3e3f8fffffffff

def z293 : W := mkw 0x7fefe194bded8001 0x19ffbf8652f7b600 0xffffe3ffffffc03f 0x8fffff8fffffff00

def z294 : W := mkw 0x80921fffc21230d0 0xe202487fff0848c3 0x00001fffc00031fc 0x5400007fff0000c7

def z295 : W := mkw 0x0010240a40865240 0x0000409029021949 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z296 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0x487f03ce0e0fc028 0x0121fc0f38383f00

def z297 : W := mkw 0x1420800011008000 0x0850820000440200 0x307000003001c001 0x00c1c00000c00700

def z298 : W := mkw 0x818761d486bc2090 0x02061d87521af082 0xcf8fe3c00ffe0022 0x8b3e3f8f003ff800

def z299 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0x4470e03fc18fc1dc 0x1111c380ff063f07

def z300 : W := mkw 0x7f7dfe293ded8001 0xf9fdf7f8a4f7b600 0xfffffc003fffc003 0x8bfffff000ffff00

def z301 : W := mkw 0x6bcd53502e792883 0x35af354d40b9e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z302 : W := mkw 0x4049000004090000 0x0101240000102400 0x407f0000000fc000 0x0101fc0000003f00

def z303 : W := mkw 0x0104400000000000 0x0004110000000000 0x4f8fe00000000000 0x093e3f8000000000

def z304 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0x080f1fce0e003e28 0x64203c7f383800f8

def z305 : W := mkw 0x7fffffbffdefd749 0xf9fffffefff7bf5d 0xffffffffffffffff 0xffffffffffffffff

def z306 : W := mkw 0x7feec19480000000 0x11ffbb0652000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z307 : W := mkw 0x3eb09f3900000000 0x20fac27ce4000000 0x7ff0ffffc000003c 0x0dffc3ffff000000

def z308 : W := mkw 0x3eb09f793b50ef8a 0x2cfac27de4ed43be 0xbff01ff03ff1fff3 0xfeffc07fc0ffc7ff

def z309 : W := mkw 0x800120427f8fff4c 0x0e00048109fe3ffd 0x800000003f8fffc3 0x7200000000fe3fff

def z310 : W := mkw 0xffffdffdae092804 0xf7ffff7ff6b824a0 0x7fffffffce00003c 0x0dffffffff380000

def z311 : W := mkw 0x7fedfb303ded8001 0x39ffb7ecc0f7b600 0xfffffff03fffc033 0x8fffffffc0ffff00

def z312 : W := mkw 0x00102c2b5186d748 0x080040b0ad461b5d 0x80001c3ff18fffdf 0x76000070ffc63fff

def z313 : W := mkw 0x7fce5bb480000000 0xf1ff396ed2000000 0x3f8f1ff000000030 0x0cfe3c7fc0000000

def z314 : W := mkw 0xe85b048e2c0b5204 0x43a16c1238b02d48 0xf87f000e3e0fc00b 0x0be1fc0038f83f00

def z315 : W := mkw 0x14b2bfbfd186d748 0xe852cafeff461b5d 0xf470fffff18fffff 0x7fd1c3ffffc63fff

def z316 : W := mkw 0xc16fe086c4af9051 0x1b05bf821b12be41 0x407fe00fc00fc00c 0x0101ff803f003f00

def z317 : W := mkw 0xfffff7defffffad5 0x5fffffdf7bffffeb 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x818761d6eebf7ad4 0x06061d875bbafdeb 0xcf8fe3ffffffffff 0xff3e3f8fffffffff

def z319 : W := mkw 0x7e68a00039c58001 0x19f9a28000e71600 0xf470e000318fc003 0x0bd1c38000c63f00

def z320 : W := mkw 0x1680093011500582 0x205a0024c0454016 0xb7801c3031f03fd3 0xfede0070c0c7c0ff

def z321 : W := mkw 0x7c78be2b7987df4c 0x4df1e2f8ade61f7d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z322 : W := mkw 0x0280011000500082 0x200a000440014002 0x0380000000700000 0x800e00000001c000

def z323 : W := mkw 0xc05b048e040b5204 0x43016c1238102d48 0xf07f1c0e300ffe0b 0x6fc1fc7038c03ff8

def z324 : W := mkw 0x0000082140000548 0x0000002085000015 0x00000031c00001d4 0x10000000c7000007

def z325 : W := mkw 0xc07ba48f448fd24c 0x4b01ee923d123f49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z326 : W := mkw 0x800300c62e0b7a04 0x06000c0318b82de8 0xc80f03ce3e0ffe2b 0x6f203c0f38f83ff8

def z327 : W := mkw 0x2a8013502a502882 0x24aa004d40a940a2 0x8f8003f00ff031f2 0xde3e000fc03fc0c7

def z328 : W := mkw 0x7efa9fbd80000000 0xf1fbea7ef6000000 0x30701fffc000003c 0x04c1c07fff000000

def z329 : W := mkw 0x0010040a00025200 0x0000401028000948 0x00001c0e00003e08 0x64000070380000f8

def z330 : W := mkw 0x6bfed79d80000000 0xf1affb5e76000000 0x4bffe3cfc000002c 0x012fff8f3f000000

def z331 : W := mkw 0xe95f76ceeeaf7a54 0x47a57ddb3bbabde9 0xf87fffcffe0ffe2f 0x6fe1ffff3ff83ff8

def z332 : W := mkw 0x9431ac6b57bef7d8 0x0a50c6b1ad5efbdf 0xf470fc3fffffffdf 0xffd1c3f0ffffffff

def z333 : W := mkw 0x7ffedfbfc0025748 0xf1fffb7eff00095d 0x7fffffffc0003ffc 0x7dffffffff0000ff

def z334 : W := mkw 0x7e789e2928014a04 0xf5f9e278a4a00528 0x30701c003001ce01 0x20c1c07000c00738

def z335 : W := mkw 0x0080135002102882 0x2402004d400840a2 0x000003c000000020 0x0000000f00000000

def z336 : W := mkw 0x3e921fbd80000000 0xe0fa487ef6000000 0x3f801fffc000003c 0x0cfe007fff000000

def z337 : W := mkw 0xebdf57deae0b7a04 0xf7af7d5f7ab82de8 0xfbff1fce3e0ffe2b 0x6feffc7f38f83ff8

def z338 : W := mkw 0x800300c406082000 0x02000c0310182080 0x080f03c00e000020 0x00203c0f00380000

def z339 : W := mkw 0x94b2adffd396f7d8 0x0a52cab7ff4e5bdf 0xf470fffff18fffff 0x7fd1c3ffffc63fff

def z340 : W := mkw 0x7f6de8203ded8501 0x19fdb7a080f7b614 0xfffffc303fffffd3 0xfffffff0c0ffffff

def z341 : W := mkw 0x7ffedfbd91000500 0xf1fffb7ef6440014 0xfffffffff1803fff 0x7fffffffffc600ff

def z342 : W := mkw 0x7ffeffbd91848000 0xf9fffbfef6461200 0xfffffffff18fc03f 0x0fffffffffc63f00

def z343 : W := mkw 0x1430ac2911848000 0x0850c2b0a4461200 0xf470fc3ff18fc01f 0x0fd1c3f0ffc63f00

def z344 : W := mkw 0xeb5f56ce2e6b7a05 0x57ad7d5b38b9ade8 0xfbff1fce3e7ffe2b 0xefeffc7f38f9fff8

def z345 : W := mkw 0x3e8001503b502080 0x00fa000540ed4082 0xbf8003f03ff031f3 0xdefe000fc0ffc0c7

def z346 : W := mkw 0x800120427fffb0d1 0x0a00048109fffec3 0x800000003ffff1c3 0xd200000000ffffc7

def z347 : W := mkw 0x9433acef578ef748 0x0a50ceb3bd5e3bdd 0xfc7fffffff8fffff 0x7ff1fffffffe3fff

def z348 : W := mkw 0x0082139480000000 0xe002084e52000000 0x000003c000000020 0x0000000f00000000

def z349 : W := mkw 0x57fecdbd80000000 0xf15ffb36f6000000 0x47ffe03fc000001c 0x011fff80ff000000

def z350 : W := mkw 0x7ffedffdaa502882 0xf5fffb7ff6a940a2 0x7fffffffce70003c 0x8dffffffff39c000

def z351 : W := mkw 0x417de40b44afd249 0x1905f7902d12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z352 : W := mkw 0x7f6dc0003d698001 0x19fdb70000f5a600 0x3bff00003e71c001 0x80effc0000f9c700

def z353 : W := mkw 0x416de0003ded8001 0x1905b78000f7b600 0xc07fe0003fffc003 0x8301ff8000ffff00

def z354 : W := mkw 0x7e78ac2b79c7d749 0x19f9e2b0ade71f5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z355 : W := mkw 0xc17fc48f840b5204 0xd305ff123e102d48 0x407fe00fc00fc00c 0x0101ff803f003f00

def z356 : W := mkw 0x000000402a502882 0x0400000100a940a2 0x000000000e700000 0x800000000039c000

def z357 : W := mkw 0x1724e82151e48549 0x185c93a085479215 0x0780e031c1f001d4 0x901e0380c707c007

def z358 : W := mkw 0x1420882111008508 0x0850822084440214 0x0000000000000000 0x0000000000000000

def z359 : W := mkw 0x810760c606ae3000 0x02041d83181ab8c0 0xcf8fe3ce0ffe302a 0xcf3e3f8f383ff8c0

def z360 : W := mkw 0x1400082011000500 0x0050002080440014 0x04000030018001d0 0x10100000c0060007

def z361 : W := mkw 0x80020086c0021050 0x020008021b000841 0x0000000fc000000c 0x000000003f000000

def z362 : W := mkw 0x140028225186d748 0x085000a089461b5d 0xb4001c30318fffd3 0x7ed00070c0c63fff

def z363 : W := mkw 0x80010042060a3000 0x02000401081828c0 0x800000000e0e3002 0x42000000003838c0

def z364 : W := mkw 0xe84b12c42e092804 0x47a12c4b10b824a0 0xb80f1fc03e003e23 0x6ee03c7f00f800f8

def z365 : W := mkw 0x7ffedffd82102080 0xf1fffb7ff6084082 0xffffffffcff031fe 0xdfffffffff3fc0c7

def z366 : W := mkw 0x6848000000000000 0x01a1200000000000 0x787f000000000000 0x09e1fc0000000000

def z367 : W := mkw 0x9432beef5386ff4c 0x4e50cafbbd4e1bfd 0xf470fffff18fffff 0x7fd1c3ffffc63fff

def z368 : W := mkw 0x80921fff82027a04 0xe602487ffe0809e8 0x00001fffc0003e3c 0x6400007fff0000f8

def z369 : W := mkw 0x694d60002cad0000 0x01a5358000b2b400 0xffffe0003fffc003 0x8bffff8000ffff00

def z370 : W := mkw 0x3e801b7002102080 0x20fa006dc0084082 0xbf801ff00ff031f2 0xdefe007fc03fc0c7

def z371 : W := mkw 0x6bde579c80000000 0xf1af795e72000000 0x7bff1fce00000028 0x0deffc7f38000000

def z372 : W := mkw 0x810760c6c6be30d0 0x02041d831b1af8c3 0xc00fe00fcffe31ce 0xd3003f803f3ff8c7

def z373 : W := mkw 0x7e68800039418001 0x19f9a20000e50600 0xbff000003ff1c003 0x8affc00000ffc700

def z374 : W := mkw 0x0080093180000000 0xa0020024c6000000 0x00000031c0000014 0x00000000c7000000

def z375 : W := mkw 0x1535ec2b55aed748 0x0854d7b0ad56bb5d 0xfffffc3fffffffdf 0xfffffff0ffffffff

def z376 : W := mkw 0x7c7a9ead00000000 0x41f1ea7ab4000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z377 : W := mkw 0x7f6de00004ad8001 0x19fdb7800012b600 0x7fffe000000fc000 0x09ffff8000003f00

def z378 : W := mkw 0x3e801b7002102d82 0x24fa006dc00840b6 0x3f801ff000003ff0 0x7cfe007fc00000ff

def z379 : W := mkw 0x414e408480000000 0xd105390212000000 0x000f000000000000 0x00003c0000000000

def z380 : W := mkw 0x6b4d40002c690001 0x11ad350000b1a400 0xfbff00003e7fc003 0x8beffc0000f9ff00

def z381 : W := mkw 0xffffffbfc4ae1050 0xf3fffffeff12b841 0x7fffffffc00e003c 0x0dffffffff003800

def z382 : W := mkw 0x3eb0bf3b5186d748 0x28fac2fced461b5d 0xfff0fffff18fffff 0x7fffc3ffffc63fff

def z383 : W := mkw 0xc17fe48fc4ae1050 0xd305ff923f12b841 0x407fe00fc00e000c 0x0101ff803f003800

def z384 : W := mkw 0x0000200011848000 0x0800008000461200 0x80000000318fc003 0x0200000000c63f00

def z385 : W := mkw 0x7ffedfbdb9400d02 0xf5fffb7ef6e50034 0x7ffffffff0000e3d 0x2dffffffffc00038

def z386 : W := mkw 0x7f6df2403feda801 0x1dfdb7c900ffb6a0 0xffffffc03ffffe23 0xefffffff00fffff8

def z387 : W := mkw 0x800100423f5b7f86 0x0600040108fd6dfe 0x800000003fffffc3 0xf200000000ffffff

def z388 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0x3b801fc03e700e21 0xa0ee007f00f9c038

def z389 : W := mkw 0x0000000039400d02 0x0400000000e50034 0x0000000030000e01 0x2000000000c00038

def z390 : W := mkw 0x3f847b70fbf42dd2 0x24fe11edc3efd0b7 0xbf80fff1fff03ff7 0xfefe03ffc7ffc0ff

def z391 : W := mkw 0x3e803b727bd63dc2 0x24fa00edc9ef58f7 0xff80fffffffe3fff 0xfffe03fffffff8ff

def z392 : W := mkw 0x7c789e293901cf0c 0x4df1e278a4e4073c 0x30701c003001ce01 0x20c1c07000c00738

def z393 : W := mkw 0x818741d6863a3090 0x02061d075a18e8c2 0xcb8f03ce0e7e302a 0xcf2e3c0f3839f8c0

def z394 : W := mkw 0x3fa4db3180000000 0xb0fe936cc6000000 0x3f80fff1c0000034 0x0cfe03ffc7000000

def z395 : W := mkw 0xe859164a2e0b7a04 0x47a1645928b82de8 0xb0701c003e0ffe03 0x62c1c07000f83ff8

def z396 : W := mkw 0x7ffeffbfc0861040 0xf1fffbfeff021841 0xffffffffc18e31fe 0x5fffffffff0638c7

def z397 : W := mkw 0x7ef89f3900000000 0xf1fbe27ce4000000 0x3ff01ff000000030 0x0cffc07fc0000000

def z398 : W := mkw 0xab8753d4ae782892 0x26ae1d4f52b9e0a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z399 : W := mkw 0x7f7cde2900000000 0xf1fdf378a4000000 0x7ffffc0000000000 0x09fffff000000000

def z400 : W := mkw 0x01846150c2b420d0 0x00061185430ad083 0x8f80e3f1cff031f6 0xde3e038fc73fc0c7

def z401 : W := mkw 0x3e00000000000000 0x00f8000000000000 0x3f80000000000000 0x08fe000000000000

def z402 : W := mkw 0x3e813b703ffdad83 0x2cfa04edc0fff6b6 0xbf801ff03ffffff3 0xfefe007fc0ffffff

def z403 : W := mkw 0x14b0ad7b5396f7c8 0x0852c2b5ed4e5bdf 0xfff0ffffffffffff 0xffffc3ffffffffff

def z404 : W := mkw 0x00801b703b502d82 0x2402006dc0ed40b6 0x80001ff03ff03ff3 0xf600007fc0ffc0ff

def z405 : W := mkw 0x6bcf5394ac690001 0xf1af3d4e52b1a400 0x0b8f03c00e700020 0x802e3c0f0039c000

def z406 : W := mkw 0xff6de0427fffb0d1 0x1bfdb78109fffec3 0xffffe0003ffff1c3 0xdbffff8000ffffc7

def z407 : W := mkw 0x0000200240861040 0x0000008009021841 0x4000e00fc00e000c 0x010003803f003800

def z408 : W := mkw 0x3e921ffdbb502d82 0xe4fa487ff6ed40b6 0xbf801ffffff03fff 0xfefe007fffffc0ff

def z409 : W := mkw 0xfe7b96ce3f4bfa05 0x5ff9ee5b38fd2fe8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z410 : W := mkw 0x7f6de00004ac0000 0x11fdb7800012b000 0xffffe0000ffe0002 0x8bffff80003ff800

def z411 : W := mkw 0x95b7edffc6be30d0 0x0256dfb7ff1af8c3 0xffffffffcffe31fe 0xdfffffffff3ff8c7

def z412 : W := mkw 0x0010040800000000 0x0000401020000000 0x70701c0e00000008 0x0dc1c07038000000

def z413 : W := mkw 0x15b6cdbd80000000 0x0056db36f6000000 0x7fffffffc000003c 0x0dffffffff000000

def z414 : W := mkw 0x1725e0003ded8001 0x185c978000f7b600 0x8780e0003fffc003 0x821e038000ffff00

def z415 : W := mkw 0x28801b702a102d82 0x24a2006dc0a840b6 0xb8001ff03e003ff3 0x7ee0007fc0f800ff

def z416 : W := mkw 0x15b4ed3bd1b6d7d8 0x0856d3b4ef46db5f 0xf7f0fc3ff1ffffdf 0xffdfc3f0ffc7ffff

def z417 : W := mkw 0x7fedf3503ffda883 0x3dffb7cd40fff6a2 0xffffe3c03fffc023 0x8bffff8f00ffff00

def z418 : W := mkw 0x000120027defd749 0x0800048009f7bf5d 0x800000003fffffc3 0xf200000000ffffff

def z419 : W := mkw 0xebcf73d6c6be30d0 0xf3af3dcf5b1af8c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z420 : W := mkw 0xe85a16ce02027a04 0x47a1685b380809e8 0x787f1fce00003e28 0x6de1fc7f380000f8

def z421 : W := mkw 0x0000000028014a04 0x0400000000a00528 0x000000003001ce01 0x2000000000c00738

def z422 : W := mkw 0x008001503b502d82 0x0402000540ed40b6 0x8f8003f03ff03ff3 0xfe3e000fc0ffc0ff

def z423 : W := mkw 0x685816482a016a04 0x45a1605920a805a8 0xb8701fc03e01fe23 0x6ee1c07f00f807f8

def z424 : W := mkw 0x000120403ffdad83 0x0c00048100fff6b6 0x800000003fffffc3 0xf200000000ffffff

def z425 : W := mkw 0x000000402a002800 0x0400000100a800a0 0x800000003e003e03 0x6200000000f800f8

def z426 : W := mkw 0xff6de0423feffa05 0x1ffdb78108ffbfe8 0xffffe0003ffffe03 0xebffff8000fffff8

def z427 : W := mkw 0xc15f648ec4af5254 0x43057d923b12bd49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z428 : W := mkw 0x00001a2000000d02 0x2400006880000034 0x00001c0000000e00 0x2000007000000038

def z429 : W := mkw 0x7e788c293941c709 0x19f9e230a4e5071c 0x30701c003001ce01 0x20c1c07000c00738

def z430 : W := mkw 0xc17fe48e04afd205 0x5b05ff923812bf48 0x407fe00e000fc008 0x0101ff8038003f00

def z431 : W := mkw 0x818761d6ffffb0d1 0x0a061d875bfffec3 0xcf8fe3fffffff1ff 0xdf3e3f8fffffffc7

def z432 : W := mkw 0x7e789e291100c708 0xf9f9e278a444031c 0x30701c003001ce01 0x20c1c07000c00738

def z433 : W := mkw 0x00901f7b42127fca 0x2402407ded0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z434 : W := mkw 0xfecb1bf43f592d86 0x67fb2c6fd0fd64b6 0xbf8f1ff03ff03ff3 0xfefe3c7fc0ffc0ff

def z435 : W := mkw 0x2800000028000000 0x00a0000000a00000 0xb80000003e000003 0x0ae0000000f80000

def z436 : W := mkw 0x7f6dfa203ded8d03 0x3dfdb7e880f7b634 0xfffffc003fffce03 0xabfffff000ffff38

def z437 : W := mkw 0xd47bacaf558fd74c 0x4b51eeb2bd563f5d 0xf47ffc3ff18fffdf 0x7fd1fff0ffc63fff

def z438 : W := mkw 0x15a4e931d1b485d8 0x085693a4c746d217 0x0780e031c1f001d4 0x901e0380c707c007

def z439 : W := mkw 0x800212c402002804 0x4600084b100800a0 0x000003c000000020 0x0000000f00000000

def z440 : W := mkw 0xe85b1eef6e0b7f4c 0x47a16c7bbdb82dfd 0xf87f1ffffe0fffff 0x7fe1fc7ffff83fff

def z441 : W := mkw 0x810760c6c6ae3050 0x02041d831b1ab8c1 0xc80fe3cfce0e302e 0x4f203f8f3f3838c0

def z442 : W := mkw 0x7c7abeaf5186d748 0x49f1eafabd461b5d 0xfc7ffffff18fffff 0x7ff1ffffffc63fff

def z443 : W := mkw 0x9431ac6b7f8fff4c 0x0e50c6b1adfe3ffd 0xf470fc3fff8fffdf 0x7fd1c3f0fffe3fff

def z444 : W := mkw 0x7f7de40a3defd201 0x19fdf79028f7bf48 0xfffffc0e3ffffe0b 0xeffffff038fffff8

def z445 : W := mkw 0x7fede1503ffda081 0x19ffb78540fff682 0xffffe3f03ffff1f3 0xdfffff8fc0ffffc7

def z446 : W := mkw 0x800120427ffe3dd2 0x0600048109fff8f7 0x800000003ffe3fc3 0xf200000000fff8ff

def z447 : W := mkw 0x1420a8235186d748 0x085082a08d461b5d 0x8400e031f18fffd7 0x72100380c7c63fff

def z448 : W := mkw 0x2a80131000000000 0x20aa004c40000000 0x0b8003c000000020 0x002e000f00000000

def z449 : W := mkw 0xe84b12c62e0b7a04 0x47a12c4b18b82de8 0x880f03c03e0ffe23 0x62203c0f00f83ff8

def z450 : W := mkw 0x1421a0003ded8001 0x0850868000f7b600 0xf470e0003fffc003 0x8bd1c38000ffff00

def z451 : W := mkw 0x15b6edbfd186d748 0x0856dbb6ff461b5d 0xfffffffff18fffff 0x7fffffffffc63fff

def z452 : W := mkw 0x3e801b702a502882 0x24fa006dc0a940a2 0x3f801ff00e700030 0x8cfe007fc039c000

def z453 : W := mkw 0x14308c291100c708 0x0850c230a444031c 0xb4701c303181ffd3 0x7ed1c070c0c607ff

def z454 : W := mkw 0x0012048d80000000 0xc000481236000000 0x0000000fc000000c 0x000000003f000000

def z455 : W := mkw 0x1680093000000000 0x205a0024c0000000 0x0780003000000010 0x001e0000c0000000

def z456 : W := mkw 0x000100002c090000 0x0000040000b02400 0x800000003e0fc003 0x0200000000f83f00

def z457 : W := mkw 0x7ef89f793b502d82 0xf5fbe27de4ed40b6 0xbff01ff03ff03ff3 0xfeffc07fc0ffc0ff

def z458 : W := mkw 0x7f6de0027def9041 0x19fdb78009f7be41 0xffffe03ffffff1df 0xdfffff80ffffffc7

def z459 : W := mkw 0x00101e2900000000 0xe0004078a4000000 0x00001c0000000000 0x0000007000000000

def z460 : W := mkw 0x800120426ebf7ad4 0x0600048109bafdeb 0x800000003fffffc3 0xf200000000ffffff

def z461 : W := mkw 0x3f865bf4bb502d82 0x24fe196fd2ed40b6 0xff8ffffffff03fff 0xfffe3fffffffc0ff

def z462 : W := mkw 0xfe5b16ce3f4b7a04 0x47f96c5b38fd2de8 0xffff1fce3ffffe2b 0xeffffc7f38fffff8

def z463 : W := mkw 0x7f7df6083dedca05 0x5dfdf7d820f7b728 0xfffffc003fffce03 0xabfffff000ffff38

def z464 : W := mkw 0xe9df57deae3b7a94 0x47a77d5f7ab8edea 0xfbff1fce3e7ffe2b 0xefeffc7f38f9fff8

def z465 : W := mkw 0xc05b16ce060b7a04 0x47016c5b38182de8 0x407f1fce000ffe28 0x6501fc7f38003ff8

def z466 : W := mkw 0x14308c2b40025748 0x0050c230ad00095d 0x7470fc3fc0003fdc 0x7dd1c3f0ff0000ff

def z467 : W := mkw 0x7fffffbd84ac0000 0xf1fffffef612b000 0xffffffffcffe003e 0x8fffffffff3ff800

def z468 : W := mkw 0x8137e48fc4aed258 0x0a04df923f12bb49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z469 : W := mkw 0xbe821bf6fb523dd2 0x26fa086fdbed48f7 0xbf801ffffff03fff 0xfefe007fffffc0ff

def z470 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0x8b8f03c00ffe31e2 0xd22e3c0f003ff8c7

def z471 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0x4b8fe3cfce7e002c 0x812e3f8f3f39f800

def z472 : W := mkw 0xc1efe1d6c6bfb0d1 0x1b07bf875b1afec3 0xcfffe3ffcffff1fe 0xdf3fff8fff3fffc7

def z473 : W := mkw 0x3e803b727bd6ffca 0x2cfa00edc9ef5bff 0xbf801ff03ffffff3 0xfefe007fc0ffffff

def z474 : W := mkw 0x7fce5bf4bb502d82 0xf5ff396fd2ed40b6 0xbf8f1ff03ff03ff3 0xfefe3c7fc0ffc0ff

def z475 : W := mkw 0x3c001a603b002d00 0x04f0006980ec00b4 0xbc001ff03f803ff3 0x7ef0007fc0fe00ff

def z476 : W := mkw 0x7ffffffdbffdad83 0xfdfffffff6fff6b6 0xffffffffffffffff 0xffffffffffffffff

def z477 : W := mkw 0x0030a40b4086d248 0x0800c2902d021b49 0xf070fc0ff00ffe0f 0x6fc1c3f03fc03ff8

def z478 : W := mkw 0xff7fd6ce2e0b7a04 0x57fdff5b38b82de8 0xffffffce3e0ffe2b 0x6fffffff38f83ff8

def z479 : W := mkw 0x3e20a00039c48000 0x08f8828000e71200 0xfff0e0003fffc003 0x8bffc38000ffff00

def z480 : W := mkw 0x81076086c4ae1050 0x02041d821b12b841 0xc40fe03fc18e31de 0x5f103f80ff0638c7

def z481 : W := mkw 0x6859040a2c0b5200 0x01a1641028b02d48 0xf87f1c0e3e0ffe0b 0x6fe1fc7038f83ff8

def z482 : W := mkw 0x3e901f7a3b527f82 0x24fa407de8ed49fe 0xfff01ffe3ffffffb 0xffffc07ff8ffffff

def z483 : W := mkw 0x7f6cc00039400000 0x11fdb30000e50000 0xffffe0003ff00003 0x8bffff8000ffc000

def z484 : W := mkw 0x17846930d1f405d2 0x205e11a4c347d017 0x0780e031c1f001d4 0x901e0380c707c007

def z485 : W := mkw 0x818641d6c21230d0 0x020619075b0848c3 0x4f8fe3ffc00031fc 0x5d3e3f8fff0000c7

def z486 : W := mkw 0x68da1fbd80000000 0xe1a3687ef6000000 0x787f1fffc000003c 0x0de1fc7fff000000

def z487 : W := mkw 0x6858160800000000 0x41a1605820000000 0x30701c0000000000 0x00c1c07000000000

def z488 : W := mkw 0xbf875bf4bf782d92 0x26fe1d6fd2fde0b6 0xbf8f1ff03ff03ff3 0xfefe3c7fc0ffc0ff

def z489 : W := mkw 0x7fede9303dfd8583 0x39ffb7a4c0f7f616 0xffffe0303fffc1d3 0x9bffff80c0ffff07

def z490 : W := mkw 0x0082019480000000 0x0002080652000000 0x000003ffc000003c 0x0400000fff000000

def z491 : W := mkw 0xe9df57deae0b7a04 0x47a77d5f7ab82de8 0xfffffffffe0ffe3f 0x6ffffffffff83ff8

def z492 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0x0f8003f00ff001f0 0x903e000fc03fc007

def z493 : W := mkw 0xe85b168e2c0b5a04 0x47a16c5a38b02d68 0x707f1c0e300fce09 0x21c1fc7038c03f38

def z494 : W := mkw 0x0000000240025748 0x000000000900095d 0x0000000000003fc0 0x70000000000000ff

def z495 : W := mkw 0x80121eef42027f4c 0x4600487bbd0809fd 0x00001fffc0003ffc 0x7400007fff0000ff

def z496 : W := mkw 0x6b4d60002ced0001 0x11ad358000b3b400 0xcf8fe0000ffe0002 0x8b3e3f80003ff800

def z497 : W := mkw 0x7feff394bded8001 0xf9ffbfce52f7b600 0xffffe3c03fffc023 0x8bffff8f00ffff00

def z498 : W := mkw 0x2800120000000000 0x00a0004800000000 0x38001fc000000020 0x0ce0007f00000000

def z499 : W := mkw 0x801316ce2e0b7a04 0x46004c5b38b82de8 0x80001fce3e0ffe2b 0x6600007f38f83ff8

def z500 : W := mkw 0x0000004002102d82 0x04000001000840b6 0x0000000000003fc0 0x70000000000000ff

def z501 : W := mkw 0x685a16cc2a002800 0x45a1685b30a800a0 0xf87f1fce3e003e2b 0x6fe1fc7f38f800f8

def z502 : W := mkw 0xe8db17de2e1b7a84 0x47a36c5f78b86dea 0xffff1ffe3ffffffb 0xfffffc7ff8ffffff

def z503 : W := mkw 0x3f0560003dec0000 0x00fc158000f7b000 0xff8fe0003ffe0003 0x8bfe3f8000fff800

def z504 : W := mkw 0xffffdfff860a3000 0xf3ffff7ffe1828c0 0xffffffffce0e303e 0x4fffffffff3838c0

def z505 : W := mkw 0x684900002c090000 0x01a1240000b02400 0x080f00000e000000 0x00203c0000380000

def z506 : W := mkw 0x3e30be2b79c6df4a 0x2cf8c2f8ade71b7d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z507 : W := mkw 0x7fede110fdfd80d1 0x19ffb78443f7f603 0xffffe031ffffc1d7 0x9bffff80c7ffff07

def z508 : W := mkw 0x7ffedffd82102d82 0xf5fffb7ff60840b6 0x7fffffffc0003ffc 0x7dffffffff0000ff

def z509 : W := mkw 0x81076086c4ae1050 0x02041d821b12b841 0xcf8fe00fcffe000e 0x8b3e3f803f3ff800

def z510 : W := mkw 0xfe5b1eee3f4b7f06 0x67f96c7bb8fd2dfc 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z511 : W := mkw 0x1420a82151848548 0x085082a085461215 0xf470e031f18fc1d7 0x1bd1c380c7c63f07

def z512 : W := mkw 0x000020427bd6ffca 0x0c00008109ef5bff 0x800000003fffffc3 0xf200000000ffffff

def z513 : W := mkw 0x3e901f7b7b527fca 0x24fa407deded49ff 0xbf801ffffff03fff 0xfefe007fffffc0ff

def z514 : W := mkw 0xe84b12c42e092804 0x47a12c4b10b824a0 0xf87f03c03e0fc023 0x0be1fc0f00f83f00

def z515 : W := mkw 0x0080011000000000 0x0002000440000000 0x0f8003f000000030 0x0c3e000fc0000000

def z516 : W := mkw 0x14801b7013102d82 0x2452006dc04c40b6 0xb4001ff031803ff3 0x7ed0007fc0c600ff

def z517 : W := mkw 0xebcf61d6eeff30d1 0x13af3d875bbbfcc3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z518 : W := mkw 0x3f857b703ffc2d82 0x24fe15edc0fff0b6 0xff8ffff03ffe3ff3 0xfffe3fffc0fff8ff

def z519 : W := mkw 0x1680097013502582 0x205a0025c04d4096 0x8f8003f00ff031f2 0xde3e000fc03fc0c7

def z520 : W := mkw 0x557eccad80000000 0xd155fb32b6000000 0x747ffc3fc000001c 0x0dd1fff0ff000000

def z521 : W := mkw 0x1430a40a1186d200 0x0850c29028461b48 0xf470fc0e318ffe0b 0x6fd1c3f038c63ff8

def z522 : W := mkw 0x7e78be2b5186d748 0xf9f9e2f8ad461b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z523 : W := mkw 0x808221d6c29630d0 0x020208875b0a58c3 0xc400e3ffc18e31fe 0x5f10038fff0638c7

def z524 : W := mkw 0x0001200004ad8001 0x080004800012b600 0x00000000000fc000 0x0000000000003f00

def z525 : W := mkw 0x1430ac6b7bd6ffca 0x0c50c2b1adef5bff 0xf470fc3fffffffdf 0xffd1c3f0ffffffff

def z526 : W := mkw 0x9537ecafd5aed758 0x0a54dfb2bf56bb5d 0xf47ffc3ff18fffdf 0x7fd1fff0ffc63fff

def z527 : W := mkw 0x17a4e931c0b400d0 0xb05e93a4c702d003 0x0780e031c1f001d4 0x901e0380c707c007

def z528 : W := mkw 0x7ed81f783b516f86 0x65fb607de0ed45be 0xbff01ff03ff1fff3 0xfeffc07fc0ffc7ff

def z529 : W := mkw 0x685a168c28014a04 0x45a1685a30a00528 0x787f1fce3001ce29 0x2de1fc7f38c00738

def z530 : W := mkw 0x3e801b702a002800 0x24fa006dc0a800a0 0xbf801ff03e003e33 0x6efe007fc0f800f8

def z531 : W := mkw 0xffffffffff8fff4c 0xfffffffffffe3ffd 0xffffffffff8fffff 0x7ffffffffffe3fff

def z532 : W := mkw 0x7ffefffffbd6ffca 0xfdfffbffffef5bff 0xffffffffffffffff 0xffffffffffffffff

def z533 : W := mkw 0x1420800000000000 0x0050820000000000 0x7470e00000000000 0x09d1c38000000000

def z534 : W := mkw 0x17a4e931d1848548 0xb85e93a4c7461215 0x0780e031c18001d4 0x101e0380c7060007

def z535 : W := mkw 0x97a7e1d6d7feb0d1 0x1a5e9f875b5ffac3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z536 : W := mkw 0x7f7ff68c3ded8001 0x59fdffda30f7b600 0xffffffce3fffc02b 0x8fffffff38ffff00

def z537 : W := mkw 0x684920003ded8001 0x09a1248000f7b600 0xf87f00003fffc003 0x8be1fc0000ffff00

def z538 : W := mkw 0x7f7ec48d80000000 0xd1fdfb1236000000 0x7fffe00fc000000c 0x09ffff803f000000

def z539 : W := mkw 0x0080093000100582 0x20020024c0004016 0x00000030000001d0 0x10000000c0000007

def z540 : W := mkw 0x1620800011408001 0x1858820000450200 0x0000000000000000 0x0000000000000000

def z541 : W := mkw 0x0001200004ac0000 0x000004800012b000 0x800000000ffe0002 0x82000000003ff800

def z542 : W := mkw 0x0000000000000000 0x0000000000000000 0xb0001c0030003e03 0x6ec0007000c000f8

def z543 : W := mkw 0x140008603b502d82 0x0450002180ed40b6 0xb4001c303ff03fd3 0xfed00070c0ffc0ff

def z544 : W := mkw 0x8081215246be30d0 0x02020485491af8c3 0x8f8003f00ffe31f2 0xde3e000fc03ff8c7

def z545 : W := mkw 0x00102c2b40865748 0x000040b0ad02195d 0xc400fc3fc18e3fde 0x7f1003f0ff0638ff

def z546 : W := mkw 0x7f6ce00039e58001 0x19fdb38000e79600 0x37f0e00031f1c001 0x80dfc38000c7c700

def z547 : W := mkw 0x7e7a9ead00000000 0xf1f9ea7ab4000000 0x787f1fce00000028 0x0de1fc7f38000000

def z548 : W := mkw 0x8011044a2e0b7a04 0x0600441128b82de8 0xf0701c0e3e0ffe0b 0x6fc1c07038f83ff8

def z549 : W := mkw 0x7fecdb3000000000 0x31ffb36cc0000000 0x7ffffff000000030 0x0dffffffc0000000

def z550 : W := mkw 0x7eda1fbc00000000 0x61fb687ef0000000 0x7fff1ffe00000038 0x0dfffc7ff8000000

def z551 : W := mkw 0x414d400004290001 0x110535000010a400 0x000f000000000000 0x00003c0000000000

def z552 : W := mkw 0xfc7b9eef2e0b7a04 0x47f1ee7bbcb82de8 0xfc7ffffffe0ffe3f 0x6ff1fffffff83ff8

def z553 : W := mkw 0xe8db1ffe2e1b7f86 0x67a36c7ff8b86dfe 0xf87f1ffe3e0ffffb 0x7fe1fc7ff8f83fff

def z554 : W := mkw 0x0010240a5186d748 0x0800409029461b5d 0xf0701c0e318fffcb 0x7fc1c07038c63fff

def z555 : W := mkw 0x0010040800004200 0x0000401020000108 0x30701c003001ce01 0x20c1c07000c00738

def z556 : W := mkw 0x7f6de0403ffdad83 0x1dfdb78100fff6b6 0xffffe0003fffffc3 0xfbffff8000ffffff

def z557 : W := mkw 0x7fecdb703b502d82 0x35ffb36dc0ed40b6 0xfffffff03ff03ff3 0xffffffffc0ffc0ff

def z558 : W := mkw 0xff6fe0c63fefb001 0x1bfdbf8318ffbec0 0xffffe3ce3ffff02b 0xcfffff8f38ffffc0

def z559 : W := mkw 0x1431ac2b7defd749 0x0850c6b0adf7bf5d 0xf470fc3fffffffdf 0xffd1c3f0ffffffff

def z560 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0x30001ff030003ff1 0x74c0007fc0c000ff

def z561 : W := mkw 0x7ffeffbd91e48001 0xf9fffbfef6479200 0x7fffffffc1f0003c 0x8dffffffff07c000

def z562 : W := mkw 0x2a00120028400802 0x24a8004800a10020 0x0000000000000000 0x0000000000000000

def z563 : W := mkw 0xffffffffd7bef7d8 0xfbffffffff5efbdf 0xffffffffffffffff 0xffffffffffffffff

def z564 : W := mkw 0x17b4cd3980000000 0xb05ed334e6000000 0x77f0fc3fc000001c 0x0ddfc3f0ff000000

def z565 : W := mkw 0xbf8761d6fffe30d0 0x02fe1d875bfff8c3 0xff8fe3fffffe31ff 0xdffe3f8ffffff8c7

def z566 : W := mkw 0x3e001a2039400d02 0x24f8006880e50034 0xbf801c003ff00e03 0xaafe007000ffc038

def z567 : W := mkw 0x7f6dc0002c690001 0x11fdb70000b1a400 0x7fffe0000e700000 0x89ffff800039c000

def z568 : W := mkw 0x0000000200021000 0x0000000008000840 0xc000000e000e300a 0x4f000000380038c0

def z569 : W := mkw 0x0000200240861040 0x0000008009021841 0x80000000018e31c2 0x52000000000638c7

def z570 : W := mkw 0x80010002040b5204 0x0200040008102d48 0x00000000000fc000 0x0000000000003f00

def z571 : W := mkw 0xe85b168e040b5204 0x43a16c5a38102d48 0x787f1fce000fc028 0x0de1fc7f38003f00

def z572 : W := mkw 0xbe921ffe3b527f86 0x66fa487ff8ed49fe 0xbf801ffe3ff03ffb 0xfefe007ff8ffc0ff

def z573 : W := mkw 0x808301d6c61a30d0 0x02020c075b1868c3 0xc80f03ffce0e31fe 0x5f203c0fff3838c7

def z574 : W := mkw 0x00802152429630c0 0x00020085490a58c3 0xcf80e3ffcffe31fe 0xdf3e038fff3ff8c7

def z575 : W := mkw 0x0010040b40025248 0x000040102d000949 0x0000000fc000000c 0x000000003f000000

def z576 : W := mkw 0x557eecafd186d748 0xd955fbb2bf461b5d 0xf47ffc3ff18fffdf 0x7fd1fff0ffc63fff

def z577 : W := mkw 0x0002008400000000 0x0000080210000000 0x480f03ce00000028 0x0d203c0f38000000

def z578 : W := mkw 0x1430ac2b4086d248 0x0850c2b0ad021b49 0x7470fc3fc00fc01c 0x0dd1c3f0ff003f00

def z579 : W := mkw 0xa98773d6eebe38d0 0x06a61dcf5bbaf8e3 0xff8ffffffffe3fff 0xfffe3ffffffff8ff

def z580 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0xc400e03fcffe31de 0xdf100380ff3ff8c7

def z581 : W := mkw 0xe85b16cc2e096a04 0x47a16c5b30b825a8 0x387f1fc03e01ce21 0x20e1fc7f00f80738

def z582 : W := mkw 0x3e00000039400000 0x00f8000000e50000 0x3000000030000001 0x00c0000000c00000

def z583 : W := mkw 0x7ffcdf3980000000 0xf1fff37ce6000000 0x37f0fc31c0000014 0x00dfc3f0c7000000

def z584 : W := mkw 0x1430ac2b40861040 0x0050c2b0ad021841 0xf470fc3fc18e31de 0x5fd1c3f0ff0638c7

def z585 : W := mkw 0x0010040a00025200 0x0000401028000948 0x4070000e000fc008 0x0101c00038003f00

def z586 : W := mkw 0xbfb7fffffffeffda 0x2efedffffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z587 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0x7070fc0ff00fce0d 0x21c1c3f03fc03f38

def z588 : W := mkw 0xfc5b1eee3f0b7f04 0x47f16c7bb8fc2dfc 0xfc7f1ffe3f8ffffb 0x7ff1fc7ff8fe3fff

def z589 : W := mkw 0xffefe1d6c6be30d0 0x13ffbf875b1af8c3 0xffffe3ffcffe31fe 0xdfffff8fff3ff8c7

def z590 : W := mkw 0xfefbbfff7fdfffce 0x6ffbeefffdff7fff 0xffffffffffffffff 0xffffffffffffffff

def z591 : W := mkw 0x0000200000840000 0x0000008000021000 0xc400e000018e0002 0x0b10038000063800

def z592 : W := mkw 0x3e001a2000000000 0x20f8006880000000 0x30001c0000000000 0x00c0007000000000

def z593 : W := mkw 0x0030ac2b4086d748 0x0800c2b0ad021b5d 0x4070fc3fc00fffdc 0x7501c3f0ff003fff

def z594 : W := mkw 0xbe811b723f5b7f86 0x26fa046dc8fd6dfe 0xbf801ff03ffffff3 0xfefe007fc0ffffff

def z595 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0x400fe3ffc00e31fc 0x55003f8fff0038c7

def z596 : W := mkw 0x0000000000000000 0x0000000000000000 0x4400e03fc000001c 0x0d100380ff000000

def z597 : W := mkw 0x7eda1ffc3b502d82 0x65fb687ff0ed40b6 0xffff1ffe3ff03ffb 0xfffffc7ff8ffc0ff

def z598 : W := mkw 0x00100c2900004708 0x00004030a400011c 0x00001c0000000e00 0x2000007000000038

def z599 : W := mkw 0x81977fffc6be30d0 0xe2065dffff1af8c3 0xcf8fffffcffe31fe 0xdf3e3fffff3ff8c7

def z600 : W := mkw 0x000020024086d248 0x0800008009021b49 0x00000000000fc000 0x0000000000003f00

def z601 : W := mkw 0x7ec91b703f592d82 0x25fb246dc0fd64b6 0xffff1ff03ffffff3 0xfffffc7fc0ffffff

def z602 : W := mkw 0x7f6de0027defd749 0x19fdb78009f7bf5d 0xffffe0003fffffc3 0xfbffff8000ffffff

def z603 : W := mkw 0x1724e00011e48001 0x185c938000479200 0xf7f0e00031ffc003 0x8bdfc38000c7ff00

def z604 : W := mkw 0x0000124002002800 0x04000049000800a0 0x00001fc000003e20 0x6400007f000000f8

def z605 : W := mkw 0x7f7edead80000000 0xf1fdfb7ab6000000 0x707ffc0fc000000c 0x01c1fff03f000000

def z606 : W := mkw 0x0030a40b4086d248 0x0800c2902d021b49 0xc470e03fc18ff1de 0x5f11c380ff063fc7

def z607 : W := mkw 0xbe813b727ffe3dd2 0x26fa04edc9fff8f7 0xbf801ff03ffe3ff3 0xfefe007fc0fff8ff

def z608 : W := mkw 0x3e80093039500582 0x20fa0024c0e54016 0xbf8000303ff001d3 0x9afe0000c0ffc007

def z609 : W := mkw 0x3e8013503b502882 0x24fa004d40ed40a2 0xbf8003c03ff00023 0x8afe000f00ffc000

def z610 : W := mkw 0x0000000240021040 0x0000000009000841 0x0000003fc00031dc 0x54000000ff0000c7

def z611 : W := mkw 0x3e30ac2b79c6d748 0x08f8c2b0ade71b5d 0xfff0fc3fffffffdf 0xffffc3f0ffffffff

def z612 : W := mkw 0x17a4e93191e48001 0xb85e93a4c6479200 0x0780e031c1f00014 0x801e0380c707c000

def z613 : W := mkw 0xffffdfffbf5b7f86 0xf7ffff7ffefd6dfe 0xffffffffffffffff 0xffffffffffffffff

def z614 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0x0400fc3fc1803fdc 0x741003f0ff0600ff

def z615 : W := mkw 0x0030840900000000 0x0000c21024000000 0x4070e00fc000000c 0x0101c3803f000000

def z616 : W := mkw 0x819765dec6be72d0 0x02065d977b1af9cb 0xffffffffffffffff 0xffffffffffffffff

def z617 : W := mkw 0x0030a40b5186d748 0x0800c2902d461b5d 0xc070e00ff18fffcf 0x7301c3803fc63fff

def z618 : W := mkw 0x0000000039418001 0x0800000000e50600 0x000000003001c001 0x0000000000c00700

def z619 : W := mkw 0x0000200040b400d0 0x000000800102d003 0x0000000001f001c0 0x900000000007c007

def z620 : W := mkw 0x7e689a2039418d03 0x3df9a26880e50634 0x30701c003001ce01 0x20c1c07000c00738

def z621 : W := mkw 0xe9cf73d6eebf38d4 0x47a73dcf5bbafce3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z622 : W := mkw 0x0124c00180000000 0x9004930006000000 0x0000e001c0000004 0x0000038007000000

def z623 : W := mkw 0xffffffffffffb0d1 0xfbfffffffffffec3 0xfffffffffffff1ff 0xdfffffffffffffc7

def z624 : W := mkw 0x685b168c2c090000 0x41a16c5a30b02400 0xf87f1fce3e0fc02b 0x0fe1fc7f38f83f00

def z625 : W := mkw 0x3e0000403b502d82 0x04f8000100ed40b6 0xbf8000003ff03fc3 0xfafe000000ffc0ff

def z626 : W := mkw 0x00801b3000000000 0x2002006cc0000000 0x00001ff000000030 0x0400007fc0000000

def z627 : W := mkw 0x808201d6c21230d0 0x020208075b0848c3 0x8f8003ffcff031fe 0xde3e000fff3fc0c7

def z628 : W := mkw 0x696de0002cad8001 0x19a5b78000b2b600 0xf87fe0003e0fc003 0x0be1ff8000f83f00

def z629 : W := mkw 0x808301d6061a3080 0x02020c07581868c2 0xcf8f03fe0ffe31fa 0xdf3e3c0ff83ff8c7

def z630 : W := mkw 0xe8db17deee1b7ad4 0x47a36c5f7bb86deb 0xf87f1ffffe0fffff 0x7fe1fc7ffff83fff

def z631 : W := mkw 0x0080015002102080 0x0002000540084082 0x0b8003c00e700020 0x802e000f0039c000

def z632 : W := mkw 0x95a7e9f7d7beb5d8 0x0a569fa7df5efad7 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z633 : W := mkw 0x7fffdfbdac090000 0xf1ffff7ef6b02400 0xfffffffffe0fc03f 0x0ffffffffff83f00

def z634 : W := mkw 0xe87bb6cf6e8ffa4c 0x4fa1eedb3dba3fe9 0xf87fffcffe0ffe2f 0x6fe1ffff3ff83ff8

def z635 : W := mkw 0x0020a00140848048 0x0800828005021201 0x0000e001c0000004 0x0000038007000000

def z636 : W := mkw 0x0000200040840040 0x0000008001021001 0x0400e031c18001d4 0x10100380c7060007

def z637 : W := mkw 0x576de00015ed8001 0x195db7800057b600 0x47ffe00001ffc000 0x811fff800007ff00

def z638 : W := mkw 0xe9cf61d6eebf30d0 0x03a73d875bbafcc3 0xffffe3fffffff1ff 0xdfffff8fffffffc7

def z639 : W := mkw 0x7fede931bded8001 0xb9ffb7a4c6f7b600 0xffffe031ffffc017 0x8bffff80c7ffff00

def z640 : W := mkw 0x800320c646be30d0 0x02000c83191af8c3 0xc80f03ce0ffe31ea 0xdf203c0f383ff8c7

def z641 : W := mkw 0x14308c2900000000 0x0050c230a4000000 0x30701c0000000000 0x00c1c07000000000

def z642 : W := mkw 0x16b0ad3b51d6d7ca 0x285ac2b4ed475b5f 0xf7f0fc3ff1ffffdf 0xffdfc3f0ffc7ffff

def z643 : W := mkw 0x2a801b702a502d82 0x24aa006dc0a940b6 0x0b801ff00e703ff0 0xf42e007fc039c0ff

def z644 : W := mkw 0xffffffffbfeffa05 0xfffffffffeffbfe8 0xfffffffffffffe3f 0xeffffffffffffff8

def z645 : W := mkw 0xebcf53d4ae092804 0xf7af3d4f52b824a0 0x0b8f03c00e000020 0x002e3c0f00380000

def z646 : W := mkw 0x0020a00000848000 0x0800828000021200 0x4070e000000fc000 0x0101c38000003f00

def z647 : W := mkw 0x0187619484ac0000 0x00061d865212b000 0xcf8fe3ffcffe003e 0x8f3e3f8fff3ff800

def z648 : W := mkw 0x17b4ed3bd186d748 0xb85ed3b4ef461b5d 0xf7f0fc3ff18fffdf 0x7fdfc3f0ffc63fff

def z649 : W := mkw 0xffffedfffffff7d9 0x1bffffb7ffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z650 : W := mkw 0x81976dffc6be77d8 0x02065db7ff1af9df 0xcf8fffffcffe3ffe 0xff3e3fffff3ff8ff

def z651 : W := mkw 0x7fffffbd84ad8001 0xf9fffffef612b600 0x7fffffffc00fc03c 0x0dffffffff003f00

def z652 : W := mkw 0x7c69a0003d8d8000 0x09f1a68000f63600 0xfc7fe0003f8fc003 0x0bf1ff8000fe3f00

def z653 : W := mkw 0xc1df65dec6bf72d4 0x43077d977b1afdcb 0xcfffe3ffcffff1fe 0xdf3fff8fff3fffc7

def z654 : W := mkw 0x417fe48d84ad8001 0xd905ff923612b600 0x407fe00fc00fc00c 0x0101ff803f003f00

def z655 : W := mkw 0x81876196c4be10d0 0x02061d865b12f843 0x478fe03fc1fe01dc 0x911e3f80ff07f807

def z656 : W := mkw 0x1724c00000000000 0x105c930000000000 0x0780e00000000000 0x001e038000000000

def z657 : W := mkw 0x1420a0025186d748 0x0850828009461b5d 0xf470e000318fffc3 0x7bd1c38000c63fff

def z658 : W := mkw 0xff7ffeef7fefff4d 0x5ffdfffbbdffbffd 0xffffffffffffffff 0xffffffffffffffff

def z659 : W := mkw 0x0010160800004a04 0x4400405820000128 0x00001c0000000e00 0x2000007000000038

def z660 : W := mkw 0xc1ffe5dfc6be30d0 0xd307ff977f1af8c3 0xcfffe3ffcffe31fe 0xdf3fff8fff3ff8c7

def z661 : W := mkw 0x7f7cec2b5186d748 0x19fdf3b0ad461b5d 0xfffffc3ff18fffdf 0x7ffffff0ffc63fff

def z662 : W := mkw 0x2a00000028400000 0x00a8000000a10000 0x0b8000000e700000 0x802e00000039c000

def z663 : W := mkw 0xa81216ce2a027a04 0x46a0485b38a809e8 0xb8001fce3e003e2b 0x6ee0007f38f800f8

def z664 : W := mkw 0x2800120028000800 0x04a0004800a00020 0x30001c0030000e01 0x20c0007000c00038

def z665 : W := mkw 0xe85b36ce3feffa05 0x4fa16cdb38ffbfe8 0xf87f1fce3ffffe2b 0xefe1fc7f38fffff8

def z666 : W := mkw 0x7fcd5b703f792d83 0x35ff356dc0fde4b6 0xbf8f1ff03ff03ff3 0xfefe3c7fc0ffc0ff

def z667 : W := mkw 0x7f7dec293ded8001 0x19fdf7b0a4f7b600 0xfffffc3fffffc01f 0x8ffffff0ffffff00

def z668 : W := mkw 0x7feedbb580000000 0xf1ffbb6ed6000000 0x0f8fe3f1c0000034 0x003e3f8fc7000000

def z669 : W := mkw 0xe97fd6cfae0b7a04 0xd7a5ff5b3eb82de8 0xf87fffcffe0ffe2f 0x6fe1ffff3ff83ff8

def z670 : W := mkw 0x7ffdff7b7fffffcb 0x3dfff7fdedffffff 0xffffffffffffffff 0xffffffffffffffff

def z671 : W := mkw 0x14308c2b00025200 0x0050c230ac000948 0xf470fc3ff00ffe1f 0x6fd1c3f0ffc03ff8

def z672 : W := mkw 0x1420a00011848000 0x0850828000461200 0x0400e00001800000 0x0010038000060000

def z673 : W := mkw 0x7ffeffbdd1848548 0xf9fffbfef7461215 0x7fffffffc18001fc 0x1dffffffff060007

def z674 : W := mkw 0xbf877bf6c6be30d0 0x22fe1defdb1af8c3 0xff8fffffcffe31fe 0xdffe3fffff3ff8c7

def z675 : W := mkw 0x7f7de40b7defd249 0x19fdf7902df7bf49 0xffffe00fffffc00f 0x8bffff803fffff00

def z676 : W := mkw 0x003084090000c208 0x0800c21024000308 0x007000000001c000 0x0001c00000000700

def z677 : W := mkw 0x2a8013503b502d82 0x24aa004d40ed40b6 0x8b8003c03ff03fe3 0xf22e000f00ffc0ff

def z678 : W := mkw 0x6848120028010804 0x45a1204800a00420 0x0000000000000000 0x0000000000000000

def z679 : W := mkw 0x0080011000100080 0x0002000440004002 0x0780003001f001d0 0x901e0000c007c007

def z680 : W := mkw 0x3e801b3011500582 0x20fa006cc0454016 0x3f801ff001f001f0 0x9cfe007fc007c007

def z681 : W := mkw 0x7f4d40003d690001 0x11fd350000f5a400 0xbf8f00003ff00003 0x8afe3c0000ffc000

def z682 : W := mkw 0x0000000039400000 0x0000000000e50000 0x800000003ff00003 0x8200000000ffc000

def z683 : W := mkw 0x01866196c0861040 0x000619865b021841 0xcf8fe3ffc18e31fe 0x5f3e3f8fff0638c7

def z684 : W := mkw 0xe85b36ce7f8fff4c 0x4fa16cdb39fe3ffd 0xf87f1fce3f8fffeb 0x7fe1fc7f38fe3fff

def z685 : W := mkw 0x168009703b502d82 0x245a0025c0ed40b6 0x878000303ff03fd3 0xf21e0000c0ffc0ff

def z686 : W := mkw 0x1430ac2951848548 0x0850c2b0a5461215 0x7470fc3fc18001dc 0x1dd1c3f0ff060007

def z687 : W := mkw 0x2810164a2a027a00 0x04a0405928a809e8 0xf8701fce3e0ffe2b 0x6fe1c07f38f83ff8

def z688 : W := mkw 0x800320c6468e3040 0x02000c83191a38c1 0xcc0fe3ffcf8e31fe 0x5f303f8fff3e38c7

def z689 : W := mkw 0x3e0120003ded8001 0x08f8048000f7b600 0xbf8000003fffc003 0x8afe000000ffff00

def z690 : W := mkw 0xe84b00c62e0b3000 0x03a12c0318b82cc0 0xf87f03ce3e0ff02b 0x4fe1fc0f38f83fc0

def z691 : W := mkw 0x801316ce060a7a04 0x46004c5b381829e8 0xc80f1fce0e0e3e2a 0x6f203c7f383838f8

def z692 : W := mkw 0xebcf53d486382090 0xf3af3d4f5218e082 0x0b8f03c00e700020 0x802e3c0f0039c000

def z693 : W := mkw 0xe85b16ce060a3000 0x43a16c5b381828c0 0xf87f1fce0e0e302a 0x4fe1fc7f383838c0

def z694 : W := mkw 0x6b4c400000000000 0x11ad310000000000 0x0b8f000000000000 0x002e3c0000000000

def z695 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0x0f8fe0000ff00000 0x803e3f80003fc000

def z696 : W := mkw 0xab8773d6eefe38d2 0x26ae1dcf5bbbf8e3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z697 : W := mkw 0x6bce53d4aa502882 0xf5af394f52a940a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z698 : W := mkw 0x7c79ac2b7d8fd748 0x09f1e6b0adf63f5d 0xfc7ffc3fff8fffdf 0x7ff1fff0fffe3fff

def z699 : W := mkw 0x958769f6d7be35d0 0x02561da7db5ef8d7 0xff8ffffffffe3fff 0xfffe3ffffffff8ff

def z700 : W := mkw 0xfffedfff82027a04 0xf7fffb7ffe0809e8 0x7fffffffc0003e3c 0x6dffffffff0000f8

def z701 : W := mkw 0x7e6980003d498001 0x19f9a60000f52600 0xf87f00003e0fc003 0x0be1fc0000f83f00

def z702 : W := mkw 0xa80112422e0b7a04 0x06a0044908b82de8 0xb8001fc03e0ffe23 0x6ee0007f00f83ff8

def z703 : W := mkw 0x7f6ce00011e48001 0x19fdb38000479200 0x7fffe00001f00000 0x89ffff800007c000

def z704 : W := mkw 0x818741d486382090 0x02061d075218e082 0x8f8f03f00ff031f2 0xde3e3c0fc03fc0c7

def z705 : W := mkw 0x6b4d60003ded8001 0x19ad358000f7b600 0x8b8f00003fffc003 0x822e3c0000ffff00

def z706 : W := mkw 0x4078840900000000 0xd101e21024000000 0x0070000000000000 0x0001c00000000000

def z707 : W := mkw 0xd6db0dbe155b5786 0x635b6c36f8556d5e 0x47ff003e01ffc1d8 0x911ffc00f807ff07

def z708 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x4fffe3ffc000003c 0x013fff8fff000000

def z709 : W := mkw 0x800120427ffeffda 0x0e00048109fffbff 0x800000003fffffc3 0xf200000000ffffff

def z710 : W := mkw 0x2a801b703b502d82 0x24aa006dc0ed40b6 0x8b801ff03ff03ff3 0xf62e007fc0ffc0ff

def z711 : W := mkw 0x80921fffc21277d8 0xe202487fff0849df 0x00001fffc0003ffc 0x7400007fff0000ff

def z712 : W := mkw 0x6bce7396d186d748 0xf9af39ce5b461b5d 0x8b8f03c0318fffe3 0x722e3c0f00c63fff

def z713 : W := mkw 0x417ec4cdbb502d82 0xd505fb1336ed40b6 0xc07fe00ffff03fcf 0xf301ff803fffc0ff

def z714 : W := mkw 0x0010240a5186d748 0x0800409029461b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z715 : W := mkw 0x97a5c973ae0b7a04 0xb65e9725ceb82de8 0x8780e031fe0ffe17 0x621e0380c7f83ff8

def z716 : W := mkw 0x685a16ce2a027a00 0x45a1685b38a809e8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z717 : W := mkw 0x95b7cdfd9738e798 0x0a56df37f65ce39e 0x3bff1fc03e71ce21 0xa0effc7f00f9c738

def z718 : W := mkw 0x6bfedfbd80000000 0xf1affb7ef6000000 0x4bffffffc000003c 0x052fffffff000000

def z719 : W := mkw 0x14801b7013102d82 0x2452006dc04c40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z720 : W := mkw 0x3f865bb4b9400d02 0x24fe196ed2e50034 0x7f8ffffff0000e3d 0x2dfe3fffffc00038

def z721 : W := mkw 0x00933fbdbded8001 0xe8024cfef6f7b600 0x80001fffffffc03f 0x8600007fffffff00

def z722 : W := mkw 0x6b5d4c2b6c6b5749 0x11ad7530adb1ad5d 0x0b8f1c3fce703fdc 0xf42e3c70ff39c0ff

def z723 : W := mkw 0x800120427fffbdd3 0x0e00048109fffef7 0x800000003fffffc3 0xf200000000ffffff

def z724 : W := mkw 0x8117648ec4ae5254 0x42045d923b12b949 0x400fe00fc00e000c 0x01003f803f003800

def z725 : W := mkw 0x3fb6dfbd80000000 0x20fedb7ef6000000 0x7fffffffc000003c 0x0dffffffff000000

def z726 : W := mkw 0x0080097002102580 0x00020025c0084096 0x8f801ff00ff03ff2 0xfe3e007fc03fc0ff

def z727 : W := mkw 0x6b4d60003ded8001 0x19ad358000f7b600 0xfbff00003fffc003 0x8beffc0000ffff00

def z728 : W := mkw 0x17b6cdbd80000000 0xb05edb36f6000000 0x7fffffffc000003c 0x0dffffffff000000

def z729 : W := mkw 0xfe79be6b46be30d0 0xf3f9e6f9ad1af8c3 0xb0701c000ffe31c2 0xd2c1c070003ff8c7

def z730 : W := mkw 0xe85b168e040b5204 0x43a16c5a38102d48 0xf87f1fce300ffe2b 0x6fe1fc7f38c03ff8

def z731 : W := mkw 0xe84b12c62e0b3800 0x07a12c4b18b82ce0 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z732 : W := mkw 0xe85b16cf6e0b7a4c 0x47a16c5b3db82de9 0xf87f1fcffe0ffe2f 0x6fe1fc7f3ff83ff8

def z733 : W := mkw 0x800120426e8f7a44 0x0600048109ba3de9 0x800000003f8fffc3 0x7200000000fe3fff

def z734 : W := mkw 0x7feec194b9418001 0x19ffbb0652e50600 0x7fffe3fff001c03d 0x0dffff8fffc00700

def z735 : W := mkw 0x9736f6ce13e6fa05 0x5e5cdbdb384f9be8 0x0780ffce01f03e28 0xe41e03ff3807c0f8

def z736 : W := mkw 0x7ec81b703b512d83 0x35fb206dc0ed44b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z737 : W := mkw 0xe85b16ce060a7200 0x43a16c5b381829c8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z738 : W := mkw 0x0386419480000000 0xb00e190652000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z739 : W := mkw 0xbf077aa6fdee1d52 0x26fc1dea9bf7b875 0x700ffc0ff00e0e0d 0x21c03ff03fc03838

def z740 : W := mkw 0x80921fffc2127fda 0x2602487fff0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z741 : W := mkw 0x3e8013503b502880 0x04fa004d40ed40a2 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z742 : W := mkw 0x1630ac2b5186d748 0xb858c2b0ad461b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z743 : W := mkw 0x810760c646ae3040 0x02041d83191ab8c1 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z744 : W := mkw 0x0186419480000000 0x0006190652000000 0x400fe3ffc000003c 0x05003f8fff000000

def z745 : W := mkw 0x7f6df2003ded8803 0x3dfdb7c800f7b620 0xffffe0003fffc003 0x8bffff8000ffff00

def z746 : W := mkw 0x800120427ffffad5 0x0e00048109ffffeb 0x800000003fffffc3 0xf200000000ffffff

def z747 : W := mkw 0x7feedbb480000000 0x31ffbb6ed2000000 0x7fffffffc000003c 0x0dffffffff000000

def z748 : W := mkw 0x0196459d80000000 0xc006591676000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z749 : W := mkw 0x7f6df2003ded8801 0x1dfdb7c800f7b620 0xfffffc003fffce03 0xabfffff000ffff38

def z750 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0x787f1fce3e0fce29 0x21e1fc7f38f83f38

def z751 : W := mkw 0x3e0012403b502d82 0x04f8004900ed40b6 0xbf801fc03ff03fe3 0xfefe007f00ffc0ff

def z752 : W := mkw 0x7ffedfbda8000000 0xf1fffb7ef6a00000 0xfffffffffe00003f 0x0ffffffffff80000

def z753 : W := mkw 0x7ffedfbd80100080 0xf1fffb7ef6004002 0x7fffffffc1f001fc 0x9dffffffff07c007

def z754 : W := mkw 0x01876196c4ae1040 0x00061d865b12b841 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z755 : W := mkw 0x69fed79d80000000 0xd1a7fb5e76000000 0x7fffffffc000003c 0x0dffffffff000000

def z756 : W := mkw 0x7ffedfbd80000500 0xf1fffb7ef6000014 0x7fffffffc0003ffc 0x7dffffffff0000ff

def z757 : W := mkw 0x7f6ce00039c48000 0x19fdb38000e71200 0xffffe0003fffc003 0x8bffff8000ffff00

def z758 : W := mkw 0x7ffedfbda8400000 0xf1fffb7ef6a10000 0x7fffffffce70003c 0x8dffffffff39c000

def z759 : W := mkw 0x7ffedfbdb940cf0a 0xfdfffb7ef6e5033c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z760 : W := mkw 0x0002008400000000 0x0000080210000000 0x4c0fe3ffc000003c 0x0d303f8fff000000

def z761 : W := mkw 0x7ec81b703b512d86 0x65fb206dc0ed44b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z762 : W := mkw 0x7f6dfa203ded8d03 0x3dfdb7e880f7b634 0xfffffc303fffffd3 0xfffffff0c0ffffff

def z763 : W := mkw 0x3e001a603b402d00 0x04f8006980ed00b4 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z764 : W := mkw 0x685a168e28035a04 0x45a1685a38a00d68 0xf87f1fce300ffe2b 0x6fe1fc7f38c03ff8

def z765 : W := mkw 0x7d7edead80000000 0xd1f5fb7ab6000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z766 : W := mkw 0x818761d6c6bfb0d1 0x0a061d875b1afec3 0xcf8fe3ffcffff1fe 0xdf3e3f8fff3fffc7

def z767 : W := mkw 0xfeea81d6fb53b0d1 0x1bfbaa075bed4ec3 0x307003fff001f1fd 0x54c1c00fffc007c7

def z768 : W := mkw 0x17b6dfbd80000000 0xf05edb7ef6000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z769 : W := mkw 0x17a4e931d1d485ca 0xb85e93a4c7475217 0x0780e031c1f001d4 0x901e0380c707c007

def z770 : W := mkw 0xc05b04ce060b7204 0x43016c1338182dc8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z771 : W := mkw 0x7e7a9ead00000000 0xf1f9ea7ab4000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z772 : W := mkw 0x7ffedfbd9100c708 0xf9fffb7ef644031c 0xfffffffff181ffff 0x7fffffffffc607ff

def z773 : W := mkw 0x7e789e293941c709 0xf9f9e278a4e5071c 0x30701c003001ce01 0x20c1c07000c00738

def z774 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x707fffffc000003c 0x05c1ffffff000000

def z775 : W := mkw 0x7ffedfbdb9418d03 0xfdfffb7ef6e50634 0x7ffffffff001ce3d 0x2dffffffffc00738

def z776 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0xbbff00003fffc003 0x82effc0000ffff00

def z777 : W := mkw 0x7e789e2939418d03 0xfdf9e278a4e50634 0x30701c003001ce01 0x20c1c07000c00738

def z778 : W := mkw 0x16801b7013502d82 0x245a006dc04d40b6 0x8f801ff00ff03ff2 0xfe3e007fc03fc0ff

def z779 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0xfffffffff0003e3f 0x6fffffffffc000f8

def z780 : W := mkw 0x7f4d60003ded0000 0x01fd358000f7b400 0xffffe0003fffc003 0x8bffff8000ffff00

def z781 : W := mkw 0x6bce539480000000 0xf1af394e52000000 0x4b8fe3cfc000002c 0x012e3f8f3f000000

def z782 : W := mkw 0x6bfed79d80000000 0xf1affb5e76000000 0x7bffffcfc000002c 0x0defffff3f000000

def z783 : W := mkw 0x1680097013502582 0x205a0025c04d4096 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z784 : W := mkw 0x7ffedfbd91000500 0xf1fffb7ef6440014 0x7fffffffc18001fc 0x1dffffffff060007

def z785 : W := mkw 0x2ab0b75b6ad6faca 0x2caac2dd6dab5beb 0x4bf0e3cfce7fc02c 0x812fc38f3f39ff00

def z786 : W := mkw 0xfc6bbae57f8dad4c 0x4ff1aeeb95fe36b5 0x0c0fe3f1cf8001f4 0x10303f8fc73e0007

def z787 : W := mkw 0x7ffec59d80000000 0xd1fffb1676000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z788 : W := mkw 0x3f86419480000000 0x00fe190652000000 0x7f8fe3ffc000003c 0x0dfe3f8fff000000

def z789 : W := mkw 0x7ffedfbdb941ca05 0xfdfffb7ef6e50728 0x7ffffffff001ce3d 0x2dffffffffc00738

def z790 : W := mkw 0x8001204246be77d8 0x02000481091af9df 0x800000000ffe3fc2 0xf2000000003ff8ff

def z791 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0xfc7ffffffe0ffe3f 0x6ff1fffffff83ff8

def z792 : W := mkw 0x17a4e930d1f485d3 0x385e93a4c347d217 0x0780e031c1f001d4 0x901e0380c707c007

def z793 : W := mkw 0x41edfb7006bdad83 0x3d07b7edc01af6b6 0x407ffff0000ffff0 0x7501ffffc0003fff

def z794 : W := mkw 0x417ed68d80000000 0xd105fb5a36000000 0x407fffcfc000002c 0x0501ffff3f000000

def z795 : W := mkw 0x15b6cdbd9100c708 0x0856db36f644031c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z796 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0x7bffe0003e7fc001 0x81efff8000f9ff00

def z797 : W := mkw 0xe85a16ce02027a04 0x47a1685b380809e8 0xf87f1fce300ffe2b 0x6fe1fc7f38c03ff8

def z798 : W := mkw 0x6bcf53d4ae792883 0xf5af3d4f52b9e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z799 : W := mkw 0x696de0002cad8001 0x19a5b78000b2b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z800 : W := mkw 0x7ffedfbd91000000 0xf1fffb7ef6440000 0xfffffffff180003f 0x0fffffffffc60000

def z801 : W := mkw 0x694d40002c290000 0x01a5350000b0a400 0xfbff00003e7fc003 0x8beffc0000f9ff00

def z802 : W := mkw 0x416de0003ded8001 0x1905b78000f7b600 0xcfffe0003fffc003 0x8b3fff8000ffff00

def z803 : W := mkw 0x7ffedfbd91400000 0xf1fffb7ef6450000 0x7fffffffc1f0003c 0x8dffffffff07c000

def z804 : W := mkw 0x17a4e931d1f485da 0x285e93a4c747d217 0x0780e031c1f001d4 0x901e0380c707c007

def z805 : W := mkw 0xe85b16cfae0b7a04 0xc7a16c5b3eb82de8 0xf87f1fcffe0ffe2f 0x6fe1fc7f3ff83ff8

def z806 : W := mkw 0x7e6980003d498001 0x19f9a60000f52600 0xffff00003fffc003 0x8bfffc0000ffff00

def z807 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0xffffe03fffffc01f 0x8fffff80ffffff00

def z808 : W := mkw 0x0196459c80000000 0x0006591672000000 0x7fffffffc000003c 0x0dffffffff000000

def z809 : W := mkw 0x8001204257fe35d2 0x02000481095ff8d7 0x800000000ffe31c2 0xd2000000003ff8c7

def z810 : W := mkw 0x80012042578ef748 0x0a000481095e3bdd 0x800000003f8fffc3 0x7200000000fe3fff

def z811 : W := mkw 0x6bde5fbd80000000 0xf1af797ef6000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z812 : W := mkw 0x14308c2b40025748 0x0050c230ad00095d 0xf470fc3ff00fffdf 0x7fd1c3f0ffc03fff

def z813 : W := mkw 0x7ec81b703b512d82 0x25fb206dc0ed44b6 0xbff01ff03ff1fff3 0xfeffc07fc0ffc7ff

def z814 : W := mkw 0xebcf53d4ae792893 0x37af3d4f52b9e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z815 : W := mkw 0x7ffedfbd80500082 0xf1fffb7ef6014002 0x7fffffffc070003c 0x8dffffffff01c000

def z816 : W := mkw 0x178649b480000000 0x205e1926d2000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z817 : W := mkw 0x7ffedfbd80004708 0xf1fffb7ef600011c 0x7fffffffc0000e3c 0x2dffffffff000038

def z818 : W := mkw 0x80921fffc2127fdc 0x4602487fff0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z819 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0xbb801fc03ff03fe3 0xf2ee007f00ffc0ff

def z820 : W := mkw 0x00102c2b40865748 0x000040b0ad02195d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z821 : W := mkw 0x7fce5bb480000000 0xf1ff396ed2000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z822 : W := mkw 0x6bde579c80000000 0xf1af795e72000000 0x7fffffffc000003c 0x0dffffffff000000

def z823 : W := mkw 0x69de5fbd80000000 0xe1a7797ef6000000 0x7fffffffc000003c 0x0dffffffff000000

def z824 : W := mkw 0xc05b16ce060b7a04 0x47016c5b38182de8 0xf07f1fce300ffe2b 0x6fc1fc7f38c03ff8

def z825 : W := mkw 0x6b4d60002ced0001 0x11ad358000b3b400 0xffffe0003fffc003 0x8bffff8000ffff00

def z826 : W := mkw 0x0080015002102080 0x0002000540084082 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z827 : W := mkw 0x17a6c19480000000 0x105e9b0652000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z828 : W := mkw 0x7e789e2939414f06 0xf5f9e278a4e5053c 0x30701c003001ce01 0x20c1c07000c00738

def z829 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0xffffffffcff0003e 0x8fffffffff3fc000

def z830 : W := mkw 0x17a4e93151f485cb 0x385e93a4c547d217 0x0780e031c1f001d4 0x901e0380c707c007

def z831 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0x840000300ffe31d2 0xde100000c03ff8c7

def z832 : W := mkw 0x1525e0003ded8001 0x0854978000f7b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z833 : W := mkw 0x16801b703b502d82 0x245a006dc0ed40b6 0x87801ff03ff03ff3 0xf61e007fc0ffc0ff

def z834 : W := mkw 0x7d6de0003dad8000 0x09f5b78000f6b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z835 : W := mkw 0x416de00004ad8001 0x1905b7800012b600 0x4bffe0000e7fc000 0x812fff800039ff00

def z836 : W := mkw 0x7ffedfbd91400502 0xf1fffb7ef6450014 0x7fffffffc000003c 0x0dffffffff000000

def z837 : W := mkw 0x9681297257fe35d2 0x225a04a5c95ff8d7 0x878000300ffe31d2 0xd21e0000c03ff8c7

def z838 : W := mkw 0x69de579ca8014a04 0x45a7795e72a00528 0x7ffffffff001ce3d 0x2dffffffffc00738

def z839 : W := mkw 0x6b6de0002ced8001 0x19adb78000b3b600 0xfbffe0003e7fc003 0x8befff8000f9ff00

def z840 : W := mkw 0xe85b16ce2e6b7a05 0x47a16c5b38b9ade8 0xf87f1fce3e7ffe2b 0xefe1fc7f38f9fff8

def z841 : W := mkw 0x576de0003ded8001 0x195db78000f7b600 0xc7ffe0003fffc003 0x831fff8000ffff00

def z842 : W := mkw 0x685b168c2c094a04 0x45a16c5a30b02528 0xf87f1fce3e0fce2b 0x2fe1fc7f38f83f38

def z843 : W := mkw 0x80921fff82127f86 0xe602487ffe0849fe 0x00001fffc0003ffc 0x7400007fff0000ff

def z844 : W := mkw 0x8081215246be30d0 0x02020485491af8c3 0x878000300ffe31d2 0xd21e0000c03ff8c7

def z845 : W := mkw 0x3e801b71bb502d82 0xa4fa006dc6ed40b6 0xbf801ff1fff03ff7 0xfefe007fc7ffc0ff

def z846 : W := mkw 0x80921fffc2127ad4 0xe602487fff0849eb 0x00001fffc0003ffc 0x7400007fff0000ff

def z847 : W := mkw 0xe85b168e2c0b5a04 0x47a16c5a38b02d68 0x787f1fce300fce29 0x2de1fc7f38c03f38

def z848 : W := mkw 0x800120427fdfffce 0x0e00048109ff7fff 0x800000003fffffc3 0xf200000000ffffff

def z849 : W := mkw 0x17a4e931d1f485d9 0x185e93a4c747d217 0x0780e031c1f001d4 0x901e0380c707c007

def z850 : W := mkw 0x14102c2a51865740 0x005040b0a946195d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z851 : W := mkw 0x417ec48d80000000 0xd105fb1236000000 0x487fe3cfc000002c 0x0d21ff8f3f000000

def z852 : W := mkw 0x7f6de0002ced8001 0x19fdb78000b3b600 0x7fffe0000e7fc000 0x89ffff800039ff00

def z853 : W := mkw 0x01876194c4bc00d0 0x00061d865312f003 0xcf8fe3ffcffe01fe 0x9f3e3f8fff3ff807

def z854 : W := mkw 0x556de00015ad8001 0x1955b7800056b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z855 : W := mkw 0xebcf53d4ae792895 0x57af3d4f52b9e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z856 : W := mkw 0x7ffcdf3900000000 0x31fff37ce4000000 0x7fffffffc000003c 0x0dffffffff000000

def z857 : W := mkw 0x3e801b3039400500 0x20fa006cc0e50014 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z858 : W := mkw 0xea5b16ce2e4b7a06 0x67a96c5b38b92de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z859 : W := mkw 0x687a968d00000000 0x41a1ea5a34000000 0x787fffcfc000002c 0x0de1ffff3f000000

def z860 : W := mkw 0x1430a40a5186d240 0x0850c29029461b49 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z861 : W := mkw 0x7ffed79d80000000 0xf1fffb5e76000000 0x7fffe3cfc000002c 0x09ffff8f3f000000

def z862 : W := mkw 0x7e789e293941cf0b 0x3df9e278a4e5073c 0x30701c003001ce01 0x20c1c07000c00738

def z863 : W := mkw 0xe85b16ce2e1b7a84 0x47a16c5b38b86dea 0xf87f1fce3fffffeb 0xffe1fc7f38ffffff

def z864 : W := mkw 0x2986539480000000 0x00a6194e52000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z865 : W := mkw 0x3f25e0003dec8000 0x08fc978000f7b200 0xffffe0003fffc003 0x8bffff8000ffff00

def z866 : W := mkw 0x7e789e293941cf0d 0x5df9e278a4e5073c 0x30701c003001ce01 0x20c1c07000c00738

def z867 : W := mkw 0x7e789e293941cf0e 0x6df9e278a4e5073c 0x30701c003001ce01 0x20c1c07000c00738

def z868 : W := mkw 0x0080135002102880 0x0402004d400840a2 0x8f801ff00ff03ff2 0xfe3e007fc03fc0ff

def z869 : W := mkw 0x01964dbd80000000 0x00065936f6000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z870 : W := mkw 0x7f6dc0003d698001 0x19fdb70000f5a600 0xfbff00003e7fc003 0x8beffc0000f9ff00

def z871 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x7bffffcfc000002c 0x01efffff3f000000

def z872 : W := mkw 0x8001204257be35d0 0x02000481095ef8d7 0x800000003ffe3fc3 0xf200000000fff8ff

def z873 : W := mkw 0x8117648fc4ae5258 0x02045d923f12b949 0x400fe00fc00e000c 0x01003f803f003800

def z874 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0x00000000000e31c0 0x50000000000038c7

def z875 : W := mkw 0x15a4e931d1848548 0x085693a4c7461215 0x0780e031c18001d4 0x101e0380c7060007

def z876 : W := mkw 0x69fedfbd80000000 0xf1a7fb7ef6000000 0x787fffffc000003c 0x0de1ffffff000000

def z877 : W := mkw 0x7f6de0002cad0000 0x11fdb78000b2b400 0xffffe0003fffc003 0x8bffff8000ffff00

def z878 : W := mkw 0x0186419480000000 0x0006190652000000 0x4b8fe3cfc000002c 0x012e3f8f3f000000

def z879 : W := mkw 0x01965fbd80000000 0xe006597ef6000000 0x400fffffc000003c 0x05003fffff000000

def z880 : W := mkw 0x7f6de0017ded8049 0x19fdb78005f7b601 0xffffe001ffffc007 0x8bffff8007ffff00

def z881 : W := mkw 0x417fe48fc4afd249 0xd905ff923f12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z882 : W := mkw 0x818761d6c6be72d0 0x02061d875b1af9cb 0xcf8fe3ffffffffff 0xff3e3f8fffffffff

def z883 : W := mkw 0x809217de02127a86 0x6602485f780849ea 0x00001fce00003e28 0x6400007f380000f8

def z884 : W := mkw 0x809205dec21272d0 0x020248177b0849cb 0x00001fffc0003ffc 0x7400007fff0000ff

def z885 : W := mkw 0x57fedfbd80000000 0xf15ffb7ef6000000 0x47ffffffc000003c 0x051fffffff000000

def z886 : W := mkw 0x69dc7718e8b54ad4 0x45a771dc63a2d52b 0x37f0fc31f1f1cfd5 0xb0dfc3f0c7c7c73f

def z887 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0x0f801ff00ff03ff0 0xf43e007fc03fc0ff

def z888 : W := mkw 0x01a6c19580000000 0x90069b0656000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z889 : W := mkw 0x8001204246be3dd2 0x06000481091af8f7 0x800000000ffe3fc2 0xf2000000003ff8ff

def z890 : W := mkw 0xebcf53d4ae592886 0xf7af3d4f52b964a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z891 : W := mkw 0x6bce419480000000 0x11af390652000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z892 : W := mkw 0xc17fe48fc4aed258 0xdb05ff923f12bb49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z893 : W := mkw 0x8001204246be72d0 0x02000481091af9cb 0x800000003fffffc3 0xf200000000ffffff

def z894 : W := mkw 0x685b16cc2e092800 0x45a16c5b30b824a0 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z895 : W := mkw 0x7ffedfbd80100582 0xf1fffb7ef6004016 0x7fffffffc00001fc 0x1dffffffff000007

def z896 : W := mkw 0x3e801b702a102880 0x24fa006dc0a840a2 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z897 : W := mkw 0x7f7ed68d80000000 0xd1fdfb5a36000000 0x7fffffcfc000002c 0x0dffffff3f000000

def z898 : W := mkw 0x0012048e00025200 0x0000481238000948 0xf87f1fce300ffe2b 0x6fe1fc7f38c03ff8

def z899 : W := mkw 0x7f6de8217ded8549 0x19fdb7a085f7b615 0xfffffc31ffffffd7 0xfffffff0c7ffffff

def z900 : W := mkw 0x800120426e8ffa4c 0x0e00048109ba3fe9 0x800000003e0ffe03 0x6200000000f83ff8

def z901 : W := mkw 0x00801b703b502d82 0x2402006dc0ed40b6 0x8f801ff03ff03ff3 0xfe3e007fc0ffc0ff

def z902 : W := mkw 0x3e8009703b502580 0x00fa0025c0ed4096 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z903 : W := mkw 0x41fec59d80000000 0xd107fb1676000000 0x4bffe3cfc000002c 0x012fff8f3f000000

def z904 : W := mkw 0x41fec59d80000000 0xd107fb1676000000 0x407fe3ffc000003c 0x0501ff8fff000000

def z905 : W := mkw 0x8001204246be7ad4 0x06000481091af9eb 0x800000000ffe3fc2 0xf2000000003ff8ff

def z906 : W := mkw 0x41fed79d80000000 0xf107fb5e76000000 0x407fe3cfc000002c 0x0101ff8f3f000000

def z907 : W := mkw 0x17a4e931d1e48549 0xb85e93a4c7479215 0x0780e031c1f001d4 0x901e0380c707c007

def z908 : W := mkw 0xc17fe48fc4afd259 0x1b05ff923f12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z909 : W := mkw 0xe85b16ce6e0b7a44 0x47a16c5b39b82de9 0xf87f1ffffe0fffff 0x7fe1fc7ffff83fff

def z910 : W := mkw 0x69ce539480000000 0x41a7394e52000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z911 : W := mkw 0x0196579c80000000 0x4006595e72000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z912 : W := mkw 0x288013503b502d82 0x04a2004d40ed40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z913 : W := mkw 0x000120427fffffcb 0x0c00048109ffffff 0x800000003fffffc3 0xf200000000ffffff

def z914 : W := mkw 0x685a168c00000000 0x41a1685a30000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z915 : W := mkw 0x7ffedfbd91000500 0xf1fffb7ef6440014 0x7ffffffff0000e3d 0x2dffffffffc00038

def z916 : W := mkw 0x7f6de8213ded8509 0x19fdb7a084f7b614 0xffffe0003fffc003 0x8bffff8000ffff00

def z917 : W := mkw 0xe85b16ce2e5b7a86 0x47a16c5b38b96dea 0xf87f1fce3e7ffe2b 0xefe1fc7f38f9fff8

def z918 : W := mkw 0x7f6de0007ded8549 0x19fdb78001f7b615 0xffffe0003fffc1c3 0x9bffff8000ffff07

def z919 : W := mkw 0x7ffedfbda8410001 0xf1fffb7ef6a10400 0x7fffffffc000003c 0x0dffffffff000000

def z920 : W := mkw 0x2a8013503b502d82 0x24aa004d40ed40b6 0xbb801fc03ff03fe3 0xfeee007f00ffc0ff

def z921 : W := mkw 0x685916482e096a04 0x45a1645920b825a8 0xf87f1fc03e0ffe23 0x6fe1fc7f00f83ff8

def z922 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0x707f1fce300ffe29 0x65c1fc7f38c03ff8

def z923 : W := mkw 0x018761d486bc2080 0x00061d87521af082 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z924 : W := mkw 0x7f6df2003ded8001 0x19fdb7c800f7b600 0xffffffc03fffc023 0x8fffffff00ffff00

def z925 : W := mkw 0x7c7a9ead3901cf0c 0x4df1ea7ab4e4073c 0x7c7ffffff001ce3d 0x2df1ffffffc00738

def z926 : W := mkw 0xe84912422e0b7a04 0x07a1244908b82de8 0xf87f1fc03e0ffe23 0x6fe1fc7f00f83ff8

def z927 : W := mkw 0x414d600004ad0000 0x010535800012b400 0xcfffe0000fffc002 0x8b3fff80003fff00

def z928 : W := mkw 0x7ffedfbdb9400d02 0xf5fffb7ef6e50034 0xfffffffff1803fff 0x7fffffffffc600ff

def z929 : W := mkw 0x3ea09b703b502d82 0x24fa826dc0ed40b6 0xfff0fff03ff03ff3 0xffffc3ffc0ffc0ff

def z930 : W := mkw 0x818761d4c6bc20d0 0x02061d87531af083 0x4f8fe3ffcff001fc 0x9d3e3f8fff3fc007

def z931 : W := mkw 0x7ffedfbd80000d02 0xf5fffb7ef6000034 0x7fffffffc0000e3c 0x2dffffffff000038

def z932 : W := mkw 0x8001204246bef2d8 0x0a000481091afbcb 0x800000000ffff1c2 0xd2000000003fffc7

def z933 : W := mkw 0x0186419480000000 0x0006190652000000 0xcf8fe3ffc18031fe 0x5f3e3f8fff0600c7

def z934 : W := mkw 0xc17fe48f44afd24d 0x5b05ff923d12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z935 : W := mkw 0x695e568c80000000 0x41a5795a32000000 0x787fffcfc000002c 0x0de1ffff3f000000

def z936 : W := mkw 0x7ffedfbd80004200 0xf1fffb7ef6000108 0x7ffffffff001ce3d 0x2dffffffffc00738

def z937 : W := mkw 0x1630ac2b51c6d74a 0x2858c2b0ad471b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z938 : W := mkw 0x3ea09b713b502d82 0x24fa826dc4ed40b6 0xbf80fff1fff03ff7 0xfefe03ffc7ffc0ff

def z939 : W := mkw 0x41fedfbd80000000 0xf107fb7ef6000000 0x4fffffffc000003c 0x0d3fffffff000000

def z940 : W := mkw 0x8001204246bfb0d1 0x0a000481091afec3 0x800000000ffff1c2 0xd2000000003fffc7

def z941 : W := mkw 0x0030a40b4086d248 0x0800c2902d021b49 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z942 : W := mkw 0xe859364a6ebf7ad4 0x47a164d929bafdeb 0xb0701c003fffffc3 0xf2c1c07000ffffff

def z943 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0xff8ffffffffe3fff 0xfffe3ffffffff8ff

def z944 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0xffffe3fffffff1ff 0xdfffff8fffffffc7

def z945 : W := mkw 0x809205dec21272d4 0x420248177b0849cb 0x000003ffc00031fc 0x5400000fff0000c7

def z946 : W := mkw 0x800120426ebf30d0 0x0200048109bafcc3 0x800000003ffff1c3 0xd200000000ffffc7

def z947 : W := mkw 0x7ffedfbd80004a04 0xf5fffb7ef6000128 0x7fffffffc0000e3c 0x2dffffffff000038

def z948 : W := mkw 0x0105600004ac0000 0x000415800012b000 0xffffe0003fffc003 0x8bffff8000ffff00

def z949 : W := mkw 0x6b4d40002c690001 0x11ad350000b1a400 0x4bff00000e7fc000 0x812ffc000039ff00

def z950 : W := mkw 0x7ffedfbd91008508 0xf9fffb7ef6440214 0x7fffffffc000003c 0x0dffffffff000000

def z951 : W := mkw 0xbe013a627ffe3dd2 0x26f804e989fff8f7 0xb0001c003ffe3fc3 0xf2c0007000fff8ff

def z952 : W := mkw 0x818761d6c6bef2d8 0x0a061d875b1afbcb 0xcf8fe3ffcffff1fe 0xdf3e3f8fff3fffc7

def z953 : W := mkw 0x800120426ebf38d4 0x0600048109bafce3 0x800000000ffe31c2 0xd2000000003ff8c7

def z954 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0x8f8000000ffe31c2 0xda3e0000003ff8c7

def z955 : W := mkw 0xc17fe48fc4afd25c 0x4b05ff923f12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z956 : W := mkw 0x2a8013502a502882 0x24aa004d40a940a2 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z957 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0xff80fffffff03fff 0xfffe03ffffffc0ff

def z958 : W := mkw 0x7f6de00015ac8000 0x19fdb7800056b200 0xffffe0003fffc003 0x8bffff8000ffff00

def z959 : W := mkw 0x0185615246be30c0 0x00061585491af8c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z960 : W := mkw 0x7ffedfbdb9400500 0xf1fffb7ef6e50014 0xfffffffffff03fff 0xffffffffffffc0ff

def z961 : W := mkw 0xea5b16ce2e0b7a04 0xf7a96c5b38b82de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z962 : W := mkw 0x9431ac6b57bef7d8 0x0a50c6b1ad5efbdf 0xb0701c003fffffc3 0xf2c1c07000ffffff

def z963 : W := mkw 0x0186419480300090 0x000619065200c002 0x4f8fe3ffc070003c 0x8d3e3f8fff01c000

def z964 : W := mkw 0x17a4e93191f48583 0xb85e93a4c647d216 0x0780e031c1f001d4 0x901e0380c707c007

def z965 : W := mkw 0x14308c2b11025700 0x0050c230ac44095c 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z966 : W := mkw 0x57fecdbd80000000 0xf15ffb36f6000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z967 : W := mkw 0x8001204246ae3050 0x02000481091ab8c1 0x800000000e0e3002 0x42000000003838c0

def z968 : W := mkw 0x7f4d40003d690001 0x11fd350000f5a400 0xffff00003fffc003 0x8bfffc0000ffff00

def z969 : W := mkw 0x7ffedfbd8000c208 0xf9fffb7ef6000308 0x7fffffffc001c03c 0x0dffffffff000700

def z970 : W := mkw 0x685b168e2c0b5200 0x41a16c5a38b02d48 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z971 : W := mkw 0x3c801b703b102d80 0x04f2006dc0ec40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z972 : W := mkw 0xfc79be6b7f8fff4c 0x4ff1e6f9adfe3ffd 0xb0701c003f8fffc3 0x72c1c07000fe3fff

def z973 : W := mkw 0x7e4920003ded8001 0x09f9248000f7b600 0xffff00003fffc003 0x8bfffc0000ffff00

def z974 : W := mkw 0xe85b04ce2e0b7200 0x03a16c1338b82dc8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z975 : W := mkw 0x7f6dc0002c690001 0x11fdb70000b1a400 0xffffe0003e7fc003 0x8bffff8000f9ff00

def z976 : W := mkw 0x018661d4c2b420d0 0x00061987530ad083 0xcf8fe3ffcff031fe 0xdf3e3f8fff3fc0c7

def z977 : W := mkw 0x0125e00004ac8000 0x080497800012b200 0xcfffe0000fffc002 0x8b3fff80003fff00

def z978 : W := mkw 0x7f7edead80000000 0xf1fdfb7ab6000000 0x787fffcfc000002c 0x0de1ffff3f000000

def z979 : W := mkw 0x018661d6c29630c0 0x000619875b0a58c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z980 : W := mkw 0x7dfedfbd80000000 0x41f7fb7ef6000000 0x7fffffffc000003c 0x0dffffffff000000

def z981 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0xffff1fce3ffffe2b 0xeffffc7f38fffff8

def z982 : W := mkw 0x7ffedfbd80018001 0xf9fffb7ef6000600 0x7fffffffc001c03c 0x0dffffffff000700

def z983 : W := mkw 0x800120427fff7fd6 0x0600048109fffdff 0x800000003fffffc3 0xf200000000ffffff

def z984 : W := mkw 0x7efa9fbd00000000 0x61fbea7ef4000000 0x7fffffffc000003c 0x0dffffffff000000

def z985 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0xfff0fc3fffffffdf 0xffffc3f0ffffffff

def z986 : W := mkw 0x0106408480000000 0x0004190212000000 0x480fe3cfc000002c 0x0d203f8f3f000000

def z987 : W := mkw 0x7ffedfbda8010000 0xf1fffb7ef6a00400 0x7ffffffff001c03d 0x0dffffffffc00700

def z988 : W := mkw 0x8117648ec4ae5250 0x02045d923b12b949 0x407fe00fc00fc00c 0x0101ff803f003f00

def z989 : W := mkw 0x818641d6c21230d0 0x020619075b0848c3 0xcf8fe3ffcff031fe 0xdf3e3f8fff3fc0c7

def z990 : W := mkw 0x6b6de0003ded8001 0x19adb78000f7b600 0xcbffe0003fffc003 0x832fff8000ffff00

def z991 : W := mkw 0x7feedbb580000000 0xf1ffbb6ed6000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z992 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0xb87f1fc03e0ffe23 0x62e1fc7f00f83ff8

def z993 : W := mkw 0x7ffecdbd80000000 0x11fffb36f6000000 0x7fffffffc000003c 0x0dffffffff000000

def z994 : W := mkw 0x018649b580000000 0xa0061926d6000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z995 : W := mkw 0x801304ce2e0b7a04 0x06004c1338b82de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z996 : W := mkw 0x7ffedfbda8010804 0xf5fffb7ef6a00420 0x7fffffffc000003c 0x0dffffffff000000

def z997 : W := mkw 0x9401286257be35d0 0x025004a1895ef8d7 0xb4001c303ffe3fd3 0xfed00070c0fff8ff

def z998 : W := mkw 0x41ce419480000000 0xd107390652000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z999 : W := mkw 0x809205dfc21272d8 0x020248177f0849cb 0x000003ffc00031fc 0x5400000fff0000c7

def z1000 : W := mkw 0x800120426eff30d1 0x0200048109bbfcc3 0x800000000ffe31c2 0xd2000000003ff8c7

def z1001 : W := mkw 0x80921ffec2127fd6 0x6602487ffb0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z1002 : W := mkw 0x800120426efe38d2 0x0600048109bbf8e3 0x800000000ffe31c2 0xd2000000003ff8c7

def z1003 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0x4fffe0000fffc000 0x813fff80003fff00

def z1004 : W := mkw 0x7ec81b703b502d82 0x25fb206dc0ed40b6 0xffff1ff03ff03ff3 0xfffffc7fc0ffc0ff

def z1005 : W := mkw 0x7f6de8203ded8503 0x39fdb7a080f7b614 0xffffe0003fffc003 0x8bffff8000ffff00

def z1006 : W := mkw 0xe84b12c42e092804 0x47a12c4b10b824a0 0xf87f1fc03e0ffe23 0x6fe1fc7f00f83ff8

def z1007 : W := mkw 0x3ea09b703b50ad83 0x3cfa826dc0ed42b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1008 : W := mkw 0x7f6dc0003d490000 0x11fdb70000f52400 0xffffe0003fffc003 0x8bffff8000ffff00

def z1009 : W := mkw 0xe85b16ce2e3b7a94 0x47a16c5b38b8edea 0xf87f1fce3e7ffe2b 0xefe1fc7f38f9fff8

def z1010 : W := mkw 0x00921fffc2127fca 0xe402487fff0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z1011 : W := mkw 0x3e801b703b502d82 0x24fa006dc0ed40b6 0xfff01ff03ffffff3 0xffffc07fc0ffffff

def z1012 : W := mkw 0x7f6de000fded8051 0x19fdb78003f7b601 0xffffe001ffffc007 0x8bffff8007ffff00

def z1013 : W := mkw 0x801316ce060a7a04 0x46004c5b381829e8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z1014 : W := mkw 0x41de459c80000000 0x4107791672000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z1015 : W := mkw 0x7ffed79c80000000 0x51fffb5e72000000 0x7fffffffc000003c 0x0dffffffff000000

def z1016 : W := mkw 0x2a801b702a502d82 0x24aa006dc0a940b6 0x8f801ff00ff03ff2 0xfe3e007fc03fc0ff

def z1017 : W := mkw 0x7ffedfbdb9414f06 0xf5fffb7ef6e5053c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z1018 : W := mkw 0x684900002c090000 0x01a1240000b02400 0xffff00003fffc003 0x8bfffc0000ffff00

def z1019 : W := mkw 0x14328cad00000000 0x0050ca32b4000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z1020 : W := mkw 0xe85b16ce6e1b7ad4 0x47a16c5b39b86deb 0xf87f1fce3e0fffeb 0x7fe1fc7f38f83fff

def z1021 : W := mkw 0x7cfa9fbd80000000 0xe1f3ea7ef6000000 0x7c7fffffc000003c 0x0df1ffffff000000

def z1022 : W := mkw 0x0186539480000000 0xe006194e52000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z1023 : W := mkw 0x3ea09b713b50ad8a 0x2cfa826dc4ed42b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1024 : W := mkw 0xebcf53d4ae392894 0xf7af3d4f52b8e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z1025 : W := mkw 0x800120427ffff7d9 0x0a00048109ffffdf 0x800000003fffffc3 0xf200000000ffffff

def z1026 : W := mkw 0x8001204257beb5d8 0x0a000481095efad7 0x800000000ffe31c2 0xd2000000003ff8c7

def z1027 : W := mkw 0x69ce419480000000 0x01a7390652000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z1028 : W := mkw 0x7feec9b580000000 0xb1ffbb26d6000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z1029 : W := mkw 0x697ed68d80000000 0xd1a5fb5a36000000 0x487fe3cfc000002c 0x0121ff8f3f000000

def z1030 : W := mkw 0x1420a82251869540 0x085082a089461a55 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z1031 : W := mkw 0x7f6de8213ded8001 0x19fdb7a084f7b600 0xffffe031ffffc017 0x8bffff80c7ffff00

def z1032 : W := mkw 0x7f6de0003ded8d03 0x1dfdb78000f7b634 0xffffe0003fffce03 0xabffff8000ffff38

def z1033 : W := mkw 0x7ffedfbdb9400d02 0xf5fffb7ef6e50034 0xfffffffffff00e3f 0xafffffffffffc038

def z1034 : W := mkw 0x7ffedfbda8400802 0xf5fffb7ef6a10020 0x7fffffffc000003c 0x0dffffffff000000

def z1035 : W := mkw 0x7f6de0007ded8041 0x19fdb78001f7b601 0xffffe031ffffc1d7 0x9bffff80c7ffff07

def z1036 : W := mkw 0x1430ac2b51e6d749 0x0850c2b0ad479b5d 0xf470fc3ff1ffffdf 0xffd1c3f0ffc7ffff

def z1037 : W := mkw 0x800120426eaf7a54 0x0600048109babde9 0x800000003e0ffe03 0x6200000000f83ff8

def z1038 : W := mkw 0x7f6de8213ded8001 0xb9fdb7a084f7b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z1039 : W := mkw 0xe85b16ce2e0b7a04 0x47a16c5b38b82de8 0xfc7f1ffe3f8ffffb 0x7ff1fc7ff8fe3fff

def z1040 : W := mkw 0x1430ac2911848500 0x0850c2b0a4461214 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z1041 : W := mkw 0x41eec19480000000 0x1107bb0652000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z1042 : W := mkw 0xebcf53d4ae792896 0x67af3d4f52b9e4a2 0x0b8f03c00e700020 0x802e3c0f0039c000

def z1043 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0xffffffffc18031fe 0x5fffffffff0600c7

def z1044 : W := mkw 0x2b86539480000000 0x20ae194e52000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z1045 : W := mkw 0x8001204257beb0d0 0x0a000481095efac3 0x800000003ffff1c3 0xd200000000ffffc7

def z1046 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0x4f8fe3ffcffe01fc 0x913e3f8fff3ff807

def z1047 : W := mkw 0x809217de02127a84 0x4602485f780849ea 0x00001ffe00003ff8 0x7400007ff80000ff

def z1048 : W := mkw 0x818761d6c6be30d0 0x02061d875b1af8c3 0x0f8fe3ffcff031fc 0xd43e3f8fff3fc0c7

def z1049 : W := mkw 0x7f7edead00000000 0x51fdfb7ab4000000 0x7fffffffc000003c 0x0dffffffff000000

def z1050 : W := mkw 0x818741d6861a3080 0x02061d075a1868c2 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z1051 : W := mkw 0x7f6df2003ded8001 0xf9fdb7c800f7b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z1052 : W := mkw 0x01865bb480000000 0x2006196ed2000000 0x4f8fffffc000003c 0x0d3e3fffff000000

def z1053 : W := mkw 0x178649b491500582 0x205e1926d2454016 0x4f8fe3ffc1f001fc 0x9d3e3f8fff07c007

def z1054 : W := mkw 0x7f6df2003ded8805 0x5dfdb7c800f7b620 0xffffe0003fffc003 0x8bffff8000ffff00

def z1055 : W := mkw 0x7ffedfbd80300090 0xf1fffb7ef600c002 0x7fffffffc070003c 0x8dffffffff01c000

def z1056 : W := mkw 0x7fde5fbc80000000 0x61ff797ef2000000 0x7fffffffc000003c 0x0dffffffff000000

def z1057 : W := mkw 0x818741d486382090 0x02061d075218e082 0xcf8fe3ffcff031fe 0xdf3e3f8fff3fc0c7

def z1058 : W := mkw 0x15a6c19480000000 0x00569b0652000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z1059 : W := mkw 0x7f6de0003ded8501 0x19fdb78000f7b614 0xffffe0003fffffc3 0xfbffff8000ffffff

def z1060 : W := mkw 0x800120427fefff4d 0x0e00048109ffbffd 0x800000003fffffc3 0xf200000000ffffff

def z1061 : W := mkw 0x7feed39480000000 0xf1ffbb4e52000000 0x7fffe3ffc000003c 0x0dffff8fff000000

def z1062 : W := mkw 0x6b6de0002ced8001 0x19adb78000b3b600 0xcfffe0000fffc002 0x8b3fff80003fff00

def z1063 : W := mkw 0x6859164a2e0b7a00 0x05a1645928b82de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z1064 : W := mkw 0x3e801b7013102580 0x20fa006dc04c4096 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1065 : W := mkw 0x1725e00015ec8001 0x185c97800057b200 0xffffe0003fffc003 0x8bffff8000ffff00

def z1066 : W := mkw 0xfe69a0427fffb0d1 0x1bf9a68109fffec3 0xb07000003ffff1c3 0xd2c1c00000ffffc7

def z1067 : W := mkw 0x55fecdbd80000000 0xd157fb36f6000000 0x7fffffffc000003c 0x0dffffffff000000

def z1068 : W := mkw 0x7ffedfbdb9500d82 0xf5fffb7ef6e54036 0x7ffffffff1f00ffd 0xbdffffffffc7c03f

def z1069 : W := mkw 0x7e789e293940cf0a 0xfdf9e278a4e5033c 0x30701c003001ce01 0x20c1c07000c00738

def z1070 : W := mkw 0x55fedfbd80000000 0xf157fb7ef6000000 0x747fffffc000003c 0x0dd1ffffff000000

def z1071 : W := mkw 0x809217de82127a94 0x4602485f7a0849ea 0x00001fce00003e28 0x6400007f380000f8

def z1072 : W := mkw 0xc17fe48fc4af5254 0xd305ff923f12bd49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z1073 : W := mkw 0x3ea09b713b502d82 0xb4fa826dc4ed40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1074 : W := mkw 0x158649b480000000 0x00561926d2000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z1075 : W := mkw 0x7f6de8203ded8501 0x19fdb7a080f7b614 0xffffe0303fffc1d3 0x9bffff80c0ffff07

def z1076 : W := mkw 0x7ffedfbdb941c709 0xf9fffb7ef6e5071c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z1077 : W := mkw 0x1430ac2b5186d748 0x0850c2b0ad461b5d 0x7070fc3ff00fffdd 0x75c1c3f0ffc03fff

def z1078 : W := mkw 0x7f6de001bded8001 0x99fdb78006f7b600 0xffffe001ffffc007 0x8bffff8007ffff00

def z1079 : W := mkw 0x80921fff42127fce 0x6602487ffd0849ff 0x00001fffc0003ffc 0x7400007fff0000ff

def z1080 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0xffffe0303ffff1d3 0xdfffff80c0ffffc7

def z1081 : W := mkw 0x6a4900002c490000 0x01a9240000b12400 0xfbff00003e7fc003 0x8beffc0000f9ff00

def z1082 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0x0f8fffffc000003c 0x043e3fffff000000

def z1083 : W := mkw 0x0186419480000000 0x0006190652000000 0xcf8fe3ffcff0003e 0x8f3e3f8fff3fc000

def z1084 : W := mkw 0xa81316ce2e0a7a00 0x06a04c5b38b829e8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z1085 : W := mkw 0x7ffedfbd91008000 0xf9fffb7ef6440200 0x7ffffffff001c03d 0x0dffffffffc00700

def z1086 : W := mkw 0x6bfed79d80000000 0xf1affb5e76000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z1087 : W := mkw 0x7ffedfbd80000000 0xf1fffb7ef6000000 0xfffffffff00fc03f 0x0fffffffffc03f00

def z1088 : W := mkw 0x7ffedfbdb9418001 0xf9fffb7ef6e50600 0xfffffffffff1c03f 0x8fffffffffffc700

def z1089 : W := mkw 0x800120426ebe38d0 0x0600048109baf8e3 0x800000003ffe3fc3 0xf200000000fff8ff

def z1090 : W := mkw 0x1630ac2b51c6d749 0x1858c2b0ad471b5d 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z1091 : W := mkw 0x1430ac2b40865240 0x0050c2b0ad021949 0xf470fc3ff18fffdf 0x7fd1c3f0ffc63fff

def z1092 : W := mkw 0x3ea09b703b50ad82 0x2cfa826dc0ed42b6 0xbff01ff03ff1fff3 0xfeffc07fc0ffc7ff

def z1093 : W := mkw 0x81856152c6be30d0 0x020615854b1af8c3 0x838000000ffe31c2 0xd20e0000003ff8c7

def z1094 : W := mkw 0x80012042468e3040 0x02000481091a38c1 0x800000000f8e31c2 0x52000000003e38c7

def z1095 : W := mkw 0xbe0120427ffe30d0 0x02f8048109fff8c3 0xbf8000003ffe31c3 0xdafe000000fff8c7

def z1096 : W := mkw 0x3e801b7002102d82 0x24fa006dc00840b6 0xbf801ff00ff03ff2 0xfefe007fc03fc0ff

def z1097 : W := mkw 0x28801b702a102d82 0x24a2006dc0a840b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1098 : W := mkw 0x158649b491000500 0x00561926d2440014 0xff8ffffff1803fff 0x7ffe3fffffc600ff

def z1099 : W := mkw 0x694d60003ded8001 0x09a5358000f7b600 0xffffe0003fffc003 0x8bffff8000ffff00

def z1100 : W := mkw 0x15a6c9b580000000 0x00569b26d6000000 0x4f8fe3ffc000003c 0x0d3e3f8fff000000

def z1101 : W := mkw 0xe85b16ceee0b7a54 0x47a16c5b3bb82de9 0xf87f1fcffe0ffe2f 0x6fe1fc7f3ff83ff8

def z1102 : W := mkw 0x8001204246bf72d4 0x02000481091afdcb 0x800000000ffff1c2 0xd2000000003fffc7

def z1103 : W := mkw 0x8001204257feb0d1 0x0a000481095ffac3 0x800000000ffe31c2 0xd2000000003ff8c7

def z1104 : W := mkw 0x800120427fbfffdc 0x0e00048109feffff 0x800000003fffffc3 0xf200000000ffffff

def z1105 : W := mkw 0x800120427ffe30d0 0x0200048109fff8c3 0x800000003ffe31c3 0xd200000000fff8c7

def z1106 : W := mkw 0x8001204246be30d0 0x02000481091af8c3 0x000000000e7e0000 0x800000000039f800

def z1107 : W := mkw 0x15b6dfbd80000000 0xe056db7ef6000000 0x7fffffffc000003c 0x0dffffffff000000

def z1108 : W := mkw 0x0030ac2b4086d748 0x0800c2b0ad021b5d 0xf070fc3ff00fffdf 0x7fc1c3f0ffc03fff

def z1109 : W := mkw 0x3f965fbd80000000 0xe0fe597ef6000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z1110 : W := mkw 0xc17fe48ec4afd255 0x5b05ff923b12bf49 0x407fe00fc00fc00c 0x0101ff803f003f00

def z1111 : W := mkw 0xea5b16ce2e4b7a05 0x57a96c5b38b92de8 0xf87f1fce3e0ffe2b 0x6fe1fc7f38f83ff8

def z1112 : W := mkw 0x148009703b502d82 0x04520025c0ed40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1113 : W := mkw 0x3e801b703b51ad83 0x2cfa006dc0ed46b6 0xbf801ff03ff1fff3 0xfefe007fc0ffc7ff

def z1114 : W := mkw 0x17a4e931d1b485d8 0xb85e93a4c746d217 0x0780e031c1f001d4 0x901e0380c707c007

def z1115 : W := mkw 0x818761d6c6bf72d4 0x02061d875b1afdcb 0xcf8fe3ffcffff1fe 0xdf3e3f8fff3fffc7

def z1116 : W := mkw 0x7ffedfbdb9500582 0xf1fffb7ef6e54016 0xfffffffffff001ff 0x9fffffffffffc007

def z1117 : W := mkw 0xea5b16ce2e4b7a04 0x47a96c5b38b92de8 0xfbff1fce3e7ffe2b 0xefeffc7f38f9fff8

def z1118 : W := mkw 0x3f864194b9400000 0x00fe190652e50000 0xff8fe3fffff0003f 0x8ffe3f8fffffc000

def z1119 : W := mkw 0x7ffedfbda8000800 0xf5fffb7ef6a00020 0x7ffffffff0000e3d 0x2dffffffffc00038

def z1120 : W := mkw 0x818761d6c6be7ad4 0x06061d875b1af9eb 0xcf8fe3ffcffe3ffe 0xff3e3f8fff3ff8ff

def z1121 : W := mkw 0x7f6de8203ded8501 0x19fdb7a080f7b614 0xfffffc003fffce03 0xabfffff000ffff38

def z1122 : W := mkw 0x01b6c59d80000000 0x0006db1676000000 0x4fffe3ffc000003c 0x0d3fff8fff000000

def z1123 : W := mkw 0x7ec81b703b502d82 0xf5fb206dc0ed40b6 0xbf801ff03ff03ff3 0xfefe007fc0ffc0ff

def z1124 : W := mkw 0x7e69a0003dcd8000 0x09f9a68000f73600 0xffffe0003fffc003 0x8bffff8000ffff00

def z1125 : W := mkw 0x7ffedfbd80600001 0xf1fffb7ef6018000 0x7fffffffc070003c 0x8dffffffff01c000

def z1126 : W := mkw 0x1630ac2b51c6d748 0x0858c2b0ad471b5d 0xf7f0fc3ff1ffffdf 0xffdfc3f0ffc7ffff

def z1127 : W := mkw 0x7ffedfbd80014204 0xf1fffb7ef6000508 0x7fffffffc001c03c 0x0dffffffff000700

def z1128 : W := mkw 0x3fa6dbb580000000 0xb0fe9b6ed6000000 0x7f8fffffc000003c 0x0dfe3fffff000000

def z1129 : W := mkw 0x7ee89b703b502d82 0x35fba26dc0ed40b6 0xbff01ff03ff03ff3 0xfeffc07fc0ffc0ff

def z1130 : W := mkw 0x7f6de0003ded8001 0x19fdb78000f7b600 0xfffffc003ffffe03 0xeffffff000fffff8

def z1131 : W := mkw 0x7f6de00004ad8001 0x19fdb7800012b600 0xffffe0000fffc002 0x8bffff80003fff00

def z1132 : W := mkw 0x0186419480100080 0x0006190652004002 0x4f8fe3ffc1f001fc 0x9d3e3f8fff07c007

def z1133 : W := mkw 0x7ffedfbd91408001 0xf9fffb7ef6450200 0x7fffffffc000003c 0x0dffffffff000000

def z1134 : W := mkw 0x7ffedfbdb901cf0c 0xfdfffb7ef6e4073c 0x7ffffffff001ce3d 0x2dffffffffc00738

def z1135 : W := mkw 0x7ffedfbdb9400000 0xf1fffb7ef6e50000 0x7ffffffff000003d 0x0dffffffffc00000

def z1136 : W := mkw 0x576de00015ed8001 0x195db7800057b600 0xcfffe0000fffc002 0x8b3fff80003fff00

def z1137 : W := mkw 0x808321d6469e30c0 0x02020c87591a78c3 0xcf8fe3ffcffe31fe 0xdf3e3f8fff3ff8c7

def z1138 : W := mkw 0x7ffedfbd91500582 0xf1fffb7ef6454016 0xfffffffff1f03fff 0xffffffffffc7c0ff

def z1139 : W := mkw 0x7f6de8203ded8001 0x19fdb7a080f7b600 0xfffffc303fffc013 0x8ffffff0c0ffff00

def z1140 : W := mkw 0xe85b16cc2e096a04 0x47a16c5b30b825a8 0xf87f1fc03e0fce23 0x2be1fc7f00f83f38

def z1141 : W := mkw 0x7f6dfa203ded8001 0x39fdb7e880f7b600 0xfffffc003fffc003 0x8bfffff000ffff00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z7,z5,z6]),(0,[z0,z1,z2,z3,z8,z5,z6]),(0,[z9,z10,z0,z1,z2,z5,z6]),(0,[z0,z1,z11,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z12,z6]),(0,[z0,z13,z1,z2,z14,z5,z6])],[(0,[z0,z1,z15,z2,z3,z5,z6]),(0,[z16,z0,z1,z2,z3,z5,z6]),(1,[z17,z1,z18,z2,z5,z6]),(0,[z0,z1,z2,z3,z19,z5,z6]),(0,[z10,z0,z1,z20,z3,z5,z6]),(0,[z0,z21,z1,z22,z2,z5,z6]),(0,[z0,z21,z1,z2,z23,z5,z6])],[(0,[z0,z1,z2,z3,z5,z24,z6]),(0,[z17,z9,z0,z1,z2,z5,z6]),(0,[z25,z0,z1,z2,z3,z5,z6]),(0,[z26,z0,z1,z2,z3,z5,z6]),(0,[z27,z0,z1,z28,z3,z5,z6]),(0,[z27,z29,z0,z1,z3,z5,z6]),(0,[z30,z0,z1,z2,z3,z5,z6]),(1,[z0,z31,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z32]),(0,[z0,z1,z33,z2,z3,z5,z6])],[(0,[z34,z0,z1,z2,z3,z5,z6]),(0,[z35,z0,z1,z11,z3,z5,z6]),(0,[z0,z1,z22,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z36,z6]),(0,[z37,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z38,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z39,z5,z6]),(0,[z40,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z41])],[(0,[z42,z0,z1,z2,z3,z5,z6]),(1,[z0,z43,z2,z3,z5,z6])],[(0,[z0,z1,z44,z2,z3,z5,z6]),(0,[z45,z0,z1,z2,z3,z5,z6]),(0,[z46,z0,z1,z2,z3,z5,z47]),(0,[z0,z1,z48,z2,z49,z5,z6]),(1,[z0,z1,z2,z50,z5,z6])],[(0,[z51,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z52,z5,z53])],[(0,[z0,z1,z2,z3,z54,z5,z6]),(0,[z0,z1,z2,z55,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z56]),(0,[z57,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z58,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z59]),(0,[z9,z0,z21,z1,z2,z5,z6]),(0,[z0,z1,z60,z2,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z53]),(0,[z0,z1,z3,z61,z5,z6,z53])],[(0,[z0,z1,z2,z3,z62,z5,z6]),(0,[z63,z0,z1,z64,z3,z5,z6])],[(0,[z65,z0,z1,z2,z3,z5,z6]),(0,[z66,z0,z1,z2,z67,z5,z6]),(0,[z68,z0,z2,z69,z3,z5,z6]),(0,[z63,z0,z1,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z70,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z71]),(0,[z0,z1,z2,z72,z3,z5,z6]),(0,[z9,z0,z1,z73,z2,z5,z6])],[(0,[z0,z74,z1,z2,z3,z5,z6]),(0,[z63,z9,z0,z1,z2,z5,z6])],[(0,[z0,z75,z1,z2,z3,z5,z6]),(0,[z63,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z76,z6]),(0,[z0,z1,z2,z3,z5,z6,z77])],[(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z78,z0,z1,z2,z3,z5,z6]),(0,[z79,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z80,z5,z6])],[(0,[z0,z1,z2,z3,z81,z5,z6]),(0,[z82,z0,z1,z2,z3,z5,z6]),(0,[z0,z83,z1,z84,z2,z3,z5])],[(0,[z85,z0,z1,z2,z3,z5,z6]),(0,[z86,z0,z22,z2,z3,z5,z6]),(0,[z68,z9,z0,z1,z2,z5,z6]),(0,[z87,z0,z1,z2,z23,z5,z6]),(0,[z0,z88,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z89,z1,z2,z90,z5,z6]),(0,[z91,z0,z1,z2,z3,z5,z6]),(0,[z29,z0,z1,z2,z49,z5,z6]),(0,[z68,z0,z1,z2,z3,z5,z6]),(0,[z92,z0,z1,z2,z3,z5,z6]),(0,[z93,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z94,z23,z5,z6]),(0,[z0,z95,z1,z2,z3,z5,z6])],[(0,[z96,z97,z1,z2,z3,z5,z6]),(0,[z98,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z99,z2,z3,z5,z6]),(0,[z0,z1,z100,z2,z3,z5,z6]),(0,[z9,z0,z1,z22,z2,z5,z6]),(0,[z0,z1,z2,z3,z14,z5,z6]),(0,[z9,z0,z1,z2,z23,z5,z6]),(0,[z93,z0,z1,z2,z3,z5,z6])],[(1,[z0,z1,z101,z2,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z102]),(0,[z0,z1,z103,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z104,z5,z6]),(0,[z105,z0,z1,z2,z3,z5,z6])],[(1,[z0,z1,z106,z3,z5,z6]),(0,[z107,z0,z1,z2,z3,z108,z6]),(0,[z10,z0,z1,z2,z3,z5,z109]),(0,[z110,z0,z1,z2,z3,z5,z6]),(0,[z0,z111,z1,z2,z3,z5,z6]),(0,[z112,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z113,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z114]),(0,[z115,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z116,z5,z6]),(0,[z0,z1,z2,z3,z5,z117,z6]),(0,[z0,z1,z2,z3,z5,z6,z118]),(0,[z0,z1,z2,z119,z3,z5,z6]),(0,[z0,z1,z120,z2,z3,z5,z6]),(0,[z121,z0,z1,z2,z3,z5,z6])],[(1,[z27,z29,z0,z1,z5,z6]),(0,[z0,z1,z84,z2,z23,z5,z6]),(0,[z122,z0,z1,z2,z23,z5,z6])],[(0,[z0,z1,z2,z3,z5,z123,z6]),(0,[z124,z0,z1,z2,z3,z5,z6]),(0,[z0,z89,z1,z11,z3,z5,z6]),(0,[z0,z1,z125,z2,z3,z5,z6]),(0,[z126,z0,z1,z2,z3,z5,z6]),(0,[z0,z127,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z5,z6])],[(0,[z0,z1,z2,z128,z3,z5,z6]),(0,[z0,z1,z129,z2,z3,z5,z6]),(0,[z0,z21,z1,z2,z3,z5,z6]),(0,[z0,z83,z1,z2,z3,z5,z102]),(0,[z0,z1,z64,z2,z23,z5,z6]),(0,[z130,z9,z0,z1,z2,z5,z6]),(1,[z93,z0,z1,z131,z2,z3])]],
   [[(0,[z0,z132,z1,z2,z3,z5,z6]),(0,[z130,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z11,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z133,z6]),(0,[z0,z1,z134,z2,z3,z5,z6]),(0,[z0,z1,z135,z2,z3,z5,z6])],[(1,[z98,z1,z136,z3,z5,z6]),(0,[z17,z66,z1,z2,z3,z5,z6]),(0,[z0,z137,z2,z3,z5,z138,z6]),(0,[z46,z1,z2,z3,z108,z5,z6]),(0,[z68,z0,z1,z2,z3,z12,z6]),(0,[z0,z1,z2,z3,z139,z5,z6]),(0,[z0,z140,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z141]),(0,[z0,z1,z2,z3,z5,z6,z142]),(0,[z0,z1,z143,z2,z3,z5,z6])],[(0,[z0,z1,z144,z2,z23,z5,z6]),(0,[z98,z1,z2,z136,z3,z5,z6]),(0,[z145,z0,z1,z3,z146,z5,z6]),(1,[z0,z1,z2,z147,z5,z6]),(0,[z93,z10,z0,z1,z2,z3,z5]),(0,[z0,z83,z1,z2,z23,z5,z6]),(0,[z9,z0,z1,z2,z148,z5,z6])],[(0,[z9,z97,z0,z1,z2,z5,z6]),(0,[z0,z1,z18,z2,z23,z5,z6]),(0,[z149,z0,z1,z2,z3,z5,z6]),(0,[z0,z150,z1,z2,z3,z5,z6])],[(0,[z46,z1,z2,z3,z5,z6,z47]),(0,[z0,z1,z151,z2,z3,z5,z6])],[(0,[z0,z1,z2,z152,z3,z5,z6]),(1,[z0,z153,z1,z3,z5,z6]),(0,[z0,z1,z154,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z155]),(0,[z0,z1,z2,z3,z5,z156,z6]),(0,[z157,z0,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z158,z5,z159,z6]),(0,[z0,z1,z2,z3,z160,z5,z6]),(0,[z0,z1,z2,z3,z5,z161,z6]),(0,[z9,z0,z1,z2,z52,z5,z6])],[(0,[z162,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z163,z2,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z12,z6]),(0,[z164,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z165,z0,z1,z2,z3,z5,z6]),(0,[z0,z166,z1,z2,z3,z5,z6]),(0,[z167,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z168,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z169,z5,z6])],[(0,[z0,z170,z1,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z171]),(0,[z0,z1,z2,z3,z49,z5,z6]),(0,[z0,z1,z28,z3,z148,z5,z6]),(0,[z172,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z173,z5,z6]),(0,[z9,z0,z1,z131,z2,z5,z6]),(1,[z0,z1,z3,z61,z5,z6])],[(0,[z0,z174,z1,z2,z3,z5,z6]),(0,[z0,z1,z175,z2,z23,z5,z6]),(0,[z0,z176,z1,z2,z3,z5,z6]),(1,[z0,z177,z1,z2,z3,z5]),(0,[z0,z83,z2,z3,z158,z5,z6]),(0,[z0,z1,z84,z3,z5,z6,z178]),(0,[z0,z1,z2,z23,z5,z6,z41])],[(0,[z9,z0,z1,z144,z2,z5,z6]),(0,[z179,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z180,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z181]),(1,[z86,z0,z22,z2,z5,z6]),(0,[z0,z1,z84,z2,z3,z182,z5]),(0,[z183,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z73,z2,z3,z5,z6]),(0,[z0,z184,z1,z2,z3,z67,z5])],[(0,[z185,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z22,z18,z2,z5,z6]),(0,[z0,z1,z2,z3,z186,z5,z6]),(1,[z0,z1,z187,z2,z3,z6]),(0,[z0,z1,z28,z2,z23,z5,z6]),(0,[z183,z0,z1,z2,z3,z5,z6]),(0,[z0,z188,z1,z2,z23,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z189]),(0,[z0,z1,z190,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z191]),(0,[z0,z1,z2,z3,z5,z6,z192]),(0,[z193,z0,z1,z2,z3,z5,z6]),(0,[z87,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z194,z6]),(0,[z0,z153,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z195]),(0,[z0,z1,z2,z3,z5,z6,z196]),(1,[z0,z197,z1,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z198,z6]),(0,[z0,z1,z199,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z200,z5,z6]),(0,[z201,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z202,z0,z1,z2,z3,z5,z6]),(0,[z203,z0,z1,z2,z3,z5,z6])],[(0,[z0,z204,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z158,z5,z6]),(0,[z205,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z206,z6])],[(0,[z170,z1,z144,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z23,z6]),(0,[z0,z1,z2,z3,z52,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z207]),(0,[z0,z1,z2,z3,z5,z208,z6]),(0,[z122,z0,z1,z2,z3,z5,z6]),(0,[z9,z205,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z77])],[(0,[z209,z0,z1,z2,z3,z5,z6]),(0,[z0,z210,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z211])],[(0,[z96,z68,z0,z2,z3,z5,z6]),(0,[z46,z0,z184,z1,z2,z3,z5]),(0,[z35,z0,z1,z3,z182,z5,z6]),(0,[z0,z1,z11,z2,z23,z5,z6]),(0,[z0,z212,z1,z213,z2,z3,z6]),(0,[z214,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z64,z2,z3,z5,z6])],[(0,[z9,z0,z170,z1,z2,z5,z6]),(0,[z107,z124,z1,z2,z3,z5,z6]),(0,[z0,z1,z28,z2,z148,z5,z6]),(0,[z215,z0,z64,z2,z3,z5,z6]),(0,[z0,z216,z1,z2,z3,z5,z6])],[(0,[z217,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z218,z5,z6])]],
   [[(0,[z219,z0,z1,z2,z3,z5,z6]),(0,[z0,z220,z1,z2,z3,z5,z6]),(0,[z0,z1,z221,z2,z3,z5,z6]),(0,[z17,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z222,z2,z3,z5,z6]),(0,[z10,z1,z2,z3,z5,z109,z6]),(0,[z0,z1,z2,z3,z223,z5,z6])],[(0,[z0,z1,z144,z2,z3,z5,z6]),(1,[z0,z1,z2,z224,z5,z6]),(0,[z0,z83,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z225,z5,z6]),(0,[z0,z1,z2,z3,z226,z5,z6]),(0,[z0,z1,z2,z3,z227,z5,z6])],[(0,[z228,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z18,z2,z3,z5,z6]),(0,[z229,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z182,z5,z6])],[(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z230,z0,z1,z2,z3,z5,z6]),(0,[z0,z231,z83,z1,z2,z3,z5]),(1,[z0,z231,z1,z3,z182,z5])],[(0,[z0,z232,z1,z2,z3,z5,z6]),(0,[z233,z0,z1,z2,z3,z5,z6]),(0,[z234,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z235,z6]),(0,[z0,z1,z236,z2,z23,z5,z6])],[(0,[z237,z0,z1,z2,z3,z5,z6]),(1,[z107,z1,z2,z3,z138,z6]),(0,[z0,z184,z1,z2,z23,z5,z6])],[(0,[z0,z1,z175,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z238,z5,z6]),(0,[z239,z0,z1,z2,z3,z5,z6]),(0,[z0,z13,z83,z2,z3,z5,z6])],[(0,[z0,z170,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z240]),(0,[z0,z1,z2,z3,z241,z5,z6]),(0,[z0,z212,z1,z242,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z243]),(0,[z0,z1,z2,z3,z5,z6,z244])]],
   [[(0,[z0,z1,z175,z2,z3,z5,z6]),(0,[z0,z1,z245,z2,z3,z5,z6]),(1,[z0,z1,z28,z148,z5,z6]),(0,[z0,z246,z1,z2,z3,z5,z6]),(1,[z247,z0,z1,z2,z5,z6]),(0,[z9,z0,z1,z213,z2,z5,z6])],[(0,[z0,z1,z2,z248,z23,z5,z6]),(0,[z29,z0,z1,z28,z2,z5,z6])],[(0,[z0,z1,z249,z2,z69,z3,z5]),(0,[z35,z0,z11,z2,z3,z5,z6]),(0,[z0,z1,z28,z2,z3,z5,z6]),(0,[z0,z188,z1,z2,z3,z5,z6])],[(0,[z97,z0,z1,z2,z23,z5,z6]),(1,[z46,z1,z2,z3,z5,z47]),(0,[z0,z250,z1,z2,z3,z5,z6]),(0,[z0,z251,z1,z2,z3,z5,z6]),(0,[z0,z252,z1,z2,z3,z5,z6]),(0,[z253,z0,z1,z2,z3,z5,z6])],[(0,[z66,z1,z2,z3,z248,z5,z6]),(0,[z0,z1,z2,z254,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z255,z6]),(1,[z0,z1,z256,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z257]),(0,[z0,z1,z2,z3,z258,z5,z6]),(0,[z93,z0,z1,z131,z2,z3,z5])],[(0,[z0,z1,z2,z3,z259,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z260]),(0,[z68,z9,z0,z1,z2,z3,z6]),(0,[z0,z1,z261,z3,z5,z6,z102]),(0,[z0,z1,z262,z2,z3,z5,z6])],[(0,[z86,z0,z1,z2,z49,z5,z6]),(0,[z0,z1,z256,z2,z5,z12,z6]),(0,[z0,z1,z64,z2,z3,z6,z263])],[(0,[z0,z1,z2,z3,z5,z6,z264]),(0,[z9,z0,z1,z2,z5,z6,z263])]],
   [[(0,[z17,z1,z18,z2,z3,z5,z6]),(0,[z0,z89,z1,z3,z182,z5,z6]),(0,[z265,z0,z1,z2,z3,z49,z6]),(1,[z0,z1,z266,z3,z5,z6]),(1,[z9,z0,z1,z2,z6,z267]),(0,[z268,z0,z1,z2,z3,z5,z6])],[(0,[z0,z269,z1,z2,z3,z5,z6]),(0,[z270,z0,z1,z2,z3,z5,z6]),(0,[z9,z124,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z271,z6]),(0,[z0,z184,z1,z2,z3,z5,z41]),(0,[z0,z1,z2,z3,z5,z272,z6])],[(0,[z97,z0,z2,z3,z158,z5,z6]),(0,[z0,z1,z136,z3,z182,z5,z6]),(0,[z0,z1,z2,z3,z273,z5,z6]),(0,[z274,z0,z1,z2,z3,z5,z6]),(0,[z46,z0,z1,z2,z3,z5,z109]),(0,[z275,z0,z1,z2,z3,z5,z6]),(0,[z0,z13,z1,z84,z2,z3,z5]),(0,[z0,z276,z1,z2,z3,z5,z6])],[(0,[z124,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z277]),(0,[z0,z1,z2,z3,z278,z5,z6]),(0,[z0,z1,z2,z3,z279,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z280]),(0,[z0,z1,z281,z2,z3,z5,z6])],[(0,[z282,z0,z1,z2,z3,z5,z6]),(0,[z1,z18,z2,z3,z248,z5,z6]),(0,[z0,z1,z283,z2,z3,z5,z6]),(0,[z0,z89,z1,z284,z2,z5,z6]),(1,[z35,z0,z11,z3,z5,z6]),(0,[z0,z1,z48,z2,z23,z5,z6])],[(0,[z98,z0,z1,z3,z146,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z285]),(0,[z0,z1,z2,z286,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z287])],[(0,[z0,z288,z1,z2,z3,z5,z6]),(0,[z17,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z289,z2,z3,z5,z6]),(0,[z0,z1,z290,z2,z3,z5,z6]),(0,[z0,z291,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z292,z6]),(0,[z9,z0,z1,z18,z2,z5,z6]),(0,[z0,z1,z2,z293,z3,z5,z6]),(0,[z0,z1,z2,z3,z294,z5,z6]),(0,[z295,z1,z2,z3,z5,z6,z53])],[(0,[z0,z1,z2,z3,z5,z296,z6]),(0,[z297,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z298,z5,z6]),(0,[z299,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z300,z3,z5,z6]),(0,[z0,z1,z2,z23,z52,z5,z6])],[(0,[z0,z1,z301,z2,z3,z5,z6]),(0,[z0,z1,z302,z2,z3,z5,z6]),(0,[z303,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z236,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z304,z6]),(0,[z0,z1,z2,z3,z305,z5,z6]),(0,[z0,z13,z1,z2,z3,z5,z102]),(0,[z303,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z263]),(1,[z0,z1,z2,z306,z5,z6]),(0,[z0,z184,z1,z2,z3,z5,z6])],[(0,[z0,z1,z307,z2,z3,z5,z6]),(0,[z145,z0,z1,z175,z3,z5,z6]),(0,[z0,z1,z308,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z309,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z310]),(0,[z0,z1,z2,z311,z3,z5,z6]),(0,[z29,z0,z1,z3,z148,z5,z6]),(0,[z63,z0,z1,z84,z3,z5,z6])],[(0,[z0,z1,z84,z175,z3,z5,z6]),(0,[z9,z0,z1,z2,z108,z5,z6]),(0,[z312,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z284,z2,z3,z5,z6]),(0,[z0,z2,z3,z158,z5,z12,z6])],[(0,[z0,z1,z2,z313,z3,z5,z6]),(0,[z17,z0,z1,z2,z248,z5,z6]),(0,[z0,z1,z22,z2,z248,z5,z6]),(0,[z0,z1,z2,z3,z5,z314,z6]),(0,[z265,z0,z1,z2,z3,z5,z6]),(0,[z29,z0,z1,z22,z2,z5,z6]),(0,[z68,z0,z1,z213,z2,z3,z6]),(0,[z0,z1,z3,z225,z5,z6,z102]),(0,[z0,z13,z1,z2,z23,z5,z6]),(0,[z0,z315,z1,z2,z3,z5,z6]),(0,[z29,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z316,z6]),(0,[z0,z1,z2,z3,z5,z6,z317]),(0,[z0,z1,z2,z3,z5,z318,z6])]],
   [[(0,[z0,z1,z319,z2,z3,z5,z6]),(0,[z0,z320,z1,z2,z3,z5,z6]),(0,[z0,z2,z69,z3,z158,z5,z6]),(0,[z9,z0,z1,z2,z5,z6,z267]),(0,[z0,z1,z48,z2,z3,z5,z41]),(0,[z0,z1,z321,z2,z3,z5,z6])],[(0,[z97,z0,z1,z2,z3,z5,z6]),(0,[z96,z0,z144,z2,z3,z5,z6]),(0,[z322,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z323,z6]),(0,[z9,z0,z1,z2,z5,z6,z47]),(0,[z9,z0,z212,z1,z2,z5,z6]),(0,[z0,z1,z2,z23,z182,z5,z6])],[(0,[z324,z0,z1,z2,z3,z5,z6]),(0,[z0,z212,z1,z266,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z325,z6]),(0,[z0,z1,z2,z3,z326,z5,z6])],[(0,[z0,z327,z1,z2,z3,z5,z6]),(0,[z10,z0,z1,z48,z2,z3,z5]),(0,[z0,z1,z328,z2,z3,z5,z6])],[(0,[z329,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z81,z5,z138]),(0,[z0,z177,z1,z2,z69,z3,z5])],[(0,[z97,z0,z1,z330,z2,z5,z6]),(1,[z265,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z6,z331]),(0,[z0,z1,z2,z3,z5,z332,z6])],[(0,[z0,z1,z2,z3,z333,z5,z6]),(1,[z0,z1,z20,z3,z5,z6]),(0,[z0,z1,z131,z2,z3,z52,z5])]],
   [[(0,[z0,z1,z213,z2,z3,z6,z267]),(0,[z0,z1,z334,z2,z3,z5,z6])],[(0,[z335,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z336,z2,z3,z5,z6]),(0,[z68,z0,z2,z3,z5,z159,z6]),(0,[z247,z0,z1,z64,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z337]),(0,[z0,z1,z2,z3,z338,z5,z6]),(0,[z0,z1,z2,z3,z5,z339,z6]),(0,[z0,z1,z48,z2,z3,z5,z6])],[(0,[z97,z0,z1,z340,z3,z5,z6]),(1,[z0,z1,z2,z341,z5,z6]),(0,[z0,z1,z2,z3,z342,z5,z6]),(1,[z0,z1,z2,z90,z5,z6]),(0,[z0,z1,z22,z2,z67,z5,z6]),(0,[z343,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z344]),(0,[z0,z1,z2,z3,z5,z6,z267])],[(0,[z0,z345,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z346,z5,z6]),(0,[z0,z1,z2,z3,z5,z347,z6])],[(0,[z348,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z349,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z287])],[(0,[z0,z1,z2,z3,z350,z5,z6]),(0,[z0,z1,z84,z3,z146,z5,z6])]],
   [[(0,[z0,z1,z351,z2,z3,z5,z6]),(0,[z0,z1,z352,z2,z3,z5,z6]),(0,[z0,z1,z353,z2,z3,z5,z6]),(0,[z63,z0,z1,z2,z3,z6,z263]),(0,[z0,z1,z354,z2,z3,z5,z6]),(1,[z0,z1,z64,z3,z146,z6]),(0,[z0,z1,z2,z3,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z355,z6])],[(0,[z356,z0,z1,z2,z3,z5,z6]),(0,[z0,z357,z1,z2,z3,z5,z6]),(0,[z358,z0,z1,z2,z3,z5,z6]),(0,[z0,z13,z231,z1,z2,z3,z5]),(0,[z0,z1,z64,z3,z146,z5,z6]),(0,[z0,z1,z2,z3,z359,z5,z6])],[(0,[z360,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z361,z5,z6]),(0,[z362,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z363,z5,z6])],[(0,[z0,z1,z2,z3,z5,z364,z6]),(0,[z145,z0,z1,z136,z3,z5,z6]),(0,[z0,z1,z2,z3,z365,z5,z6]),(0,[z0,z1,z366,z2,z3,z5,z6]),(0,[z0,z231,z1,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z367,z6]),(0,[z0,z1,z2,z3,z368,z5,z6]),(1,[z0,z1,z369,z3,z5,z6])],[(0,[z0,z1,z2,z49,z23,z5,z6]),(0,[z0,z1,z187,z2,z3,z49,z6]),(0,[z29,z9,z0,z1,z2,z5,z6]),(0,[z0,z370,z1,z2,z3,z5,z6])],[(0,[z0,z1,z11,z175,z3,z5,z6]),(0,[z0,z1,z371,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z372,z5,z6]),(0,[z0,z1,z373,z2,z3,z5,z6]),(0,[z0,z13,z1,z2,z3,z5,z6]),(0,[z29,z0,z1,z2,z3,z5,z6]),(0,[z374,z0,z1,z2,z3,z5,z6]),(0,[z0,z375,z1,z2,z3,z5,z6]),(0,[z9,z0,z252,z1,z2,z5,z6])],[(0,[z0,z1,z376,z2,z3,z5,z6]),(0,[z0,z1,z377,z2,z3,z5,z6]),(0,[z0,z212,z1,z2,z3,z158,z6]),(0,[z0,z378,z1,z2,z3,z5,z6]),(0,[z93,z0,z1,z2,z3,z52,z6])],[(0,[z0,z1,z379,z2,z3,z5,z6]),(0,[z17,z0,z1,z18,z2,z5,z6]),(0,[z10,z0,z1,z380,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z381])]],
   [[(0,[z0,z153,z1,z3,z5,z138,z6]),(0,[z35,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z382,z2,z3,z5,z6]),(1,[z0,z1,z242,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z383,z6]),(0,[z0,z1,z2,z67,z5,z6,z41])],[(0,[z384,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z94,z5,z6]),(0,[z0,z212,z1,z2,z385,z5,z6]),(0,[z0,z1,z2,z386,z3,z5,z6]),(1,[z0,z1,z261,z3,z5,z6]),(0,[z0,z1,z2,z3,z387,z5,z6])],[(0,[z0,z388,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z148,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z263])],[(0,[z124,z0,z1,z2,z224,z5,z6]),(0,[z0,z1,z2,z69,z23,z5,z6]),(0,[z389,z0,z1,z2,z3,z5,z6]),(1,[z68,z0,z2,z3,z12,z6]),(0,[z0,z83,z1,z2,z3,z5,z159]),(0,[z0,z1,z390,z2,z3,z5,z6]),(0,[z0,z1,z131,z2,z50,z5,z6])],[(0,[z0,z1,z391,z2,z3,z5,z6]),(0,[z0,z1,z392,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z393,z5,z6]),(0,[z0,z1,z394,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z5,z395,z6])],[(0,[z0,z1,z2,z3,z396,z5,z6]),(0,[z0,z1,z397,z2,z3,z5,z6]),(0,[z0,z197,z1,z131,z2,z5,z6])],[(0,[z0,z1,z2,z49,z148,z5,z6]),(0,[z0,z1,z2,z3,z5,z398,z6]),(0,[z27,z29,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z399,z3,z5,z6]),(0,[z9,z0,z1,z2,z5,z6,z178])],[(0,[z35,z0,z2,z3,z158,z5,z6]),(0,[z0,z2,z3,z5,z159,z6,z102]),(0,[z400,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z48,z2,z5,z41])]],
   [[(0,[z10,z0,z1,z2,z23,z5,z6]),(0,[z0,z401,z1,z2,z3,z5,z6]),(0,[z0,z1,z402,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z287,z53])],[(0,[z46,z9,z0,z1,z2,z5,z6]),(0,[z0,z403,z1,z2,z3,z5,z6]),(0,[z404,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z405,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z406])],[(0,[z407,z0,z1,z2,z3,z5,z6]),(0,[z1,z175,z2,z136,z3,z5,z6]),(0,[z0,z1,z2,z3,z147,z5,z6]),(0,[z46,z0,z1,z2,z3,z5,z6])],[(0,[z9,z98,z0,z1,z2,z5,z6]),(0,[z9,z0,z1,z2,z248,z5,z6]),(0,[z0,z1,z408,z2,z3,z5,z6]),(1,[z0,z1,z2,z80,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z409]),(0,[z0,z1,z410,z2,z3,z5,z6]),(0,[z0,z197,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z411,z6]),(0,[z412,z0,z1,z2,z3,z5,z6])],[(1,[z0,z413,z1,z2,z5,z6]),(0,[z0,z1,z2,z23,z5,z332,z6]),(0,[z0,z414,z1,z2,z3,z5,z6])],[(0,[z98,z0,z1,z175,z3,z5,z6]),(1,[z0,z1,z376,z2,z5,z6]),(0,[z0,z231,z1,z84,z3,z5,z6]),(0,[z0,z415,z1,z2,z3,z5,z6]),(0,[z0,z416,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z417,z3,z5,z6]),(0,[z418,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z419]),(0,[z0,z1,z11,z3,z146,z5,z6]),(1,[z0,z1,z2,z14,z5,z6]),(0,[z0,z1,z2,z3,z5,z420,z6]),(0,[z421,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z5,z395,z6]),(0,[z422,z0,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z109,z6,z47]),(0,[z35,z0,z89,z2,z3,z5,z6]),(0,[z0,z1,z423,z2,z3,z5,z6]),(0,[z0,z231,z1,z2,z3,z5,z6])],[(0,[z424,z0,z1,z2,z3,z5,z6]),(0,[z425,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z178]),(0,[z0,z1,z2,z3,z5,z6,z426]),(0,[z0,z2,z3,z5,z427,z6,z53])],[(0,[z0,z89,z1,z2,z23,z5,z6]),(0,[z428,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z266,z2,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z267])],[(0,[z0,z1,z429,z2,z3,z5,z6]),(0,[z35,z0,z1,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z430,z6]),(0,[z93,z0,z1,z131,z2,z3,z6])],[(1,[z0,z1,z3,z186,z5,z6]),(0,[z35,z9,z0,z1,z2,z5,z6]),(0,[z86,z0,z1,z22,z2,z5,z6]),(0,[z86,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z242,z2,z3,z5,z6])],[(0,[z35,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z431,z6])],[(0,[z0,z1,z2,z3,z248,z5,z6]),(0,[z0,z1,z432,z2,z3,z5,z6]),(0,[z9,z0,z212,z1,z2,z3,z6]),(0,[z0,z13,z1,z125,z2,z5,z6]),(0,[z9,z0,z1,z2,z67,z5,z6]),(0,[z0,z1,z2,z23,z23,z5,z6])]],
   [[(0,[z433,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z434]),(0,[z0,z435,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z436,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z437,z6])],[(0,[z0,z438,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z69,z3,z5,z6]),(0,[z9,z0,z1,z2,z5,z159,z6])],[(0,[z0,z1,z2,z3,z439,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z440]),(0,[z68,z0,z212,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z441,z5,z6]),(0,[z0,z1,z2,z67,z23,z5,z6]),(0,[z0,z1,z442,z2,z3,z5,z6])],[(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z145,z63,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z49,z248,z5,z6]),(0,[z46,z0,z1,z48,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z443,z6])],[(0,[z0,z1,z2,z444,z3,z5,z6]),(0,[z0,z1,z2,z445,z3,z5,z6]),(1,[z0,z1,z2,z446,z5,z6]),(0,[z27,z0,z1,z2,z23,z5,z6]),(0,[z447,z0,z1,z2,z3,z5,z6])],[(0,[z0,z448,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z449,z6]),(0,[z450,z0,z1,z2,z3,z5,z6]),(0,[z0,z451,z1,z2,z3,z5,z6])],[(0,[z0,z452,z1,z2,z3,z5,z6]),(0,[z0,z1,z101,z2,z3,z5,z6]),(0,[z10,z0,z1,z2,z3,z5,z6]),(0,[z453,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z13,z1,z2,z5,z6])],[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z454,z0,z1,z2,z3,z5,z6]),(0,[z0,z455,z1,z2,z3,z5,z6]),(0,[z456,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z457,z2,z3,z5,z6])]],
   [[(0,[z97,z0,z1,z106,z3,z5,z6]),(0,[z0,z1,z2,z3,z224,z5,z6]),(0,[z0,z1,z2,z346,z5,z6,z263])],[(0,[z0,z1,z2,z458,z3,z5,z6]),(0,[z68,z0,z2,z3,z5,z12,z6]),(0,[z459,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z84,z3,z5,z178]),(0,[z0,z1,z2,z3,z460,z5,z6])],[(0,[z124,z0,z1,z2,z3,z108,z6]),(1,[z0,z1,z3,z225,z5,z6]),(0,[z9,z0,z1,z2,z293,z5,z6]),(0,[z0,z43,z1,z2,z3,z5,z6])],[(0,[z0,z89,z2,z69,z3,z5,z6]),(0,[z0,z1,z461,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z67,z5,z6]),(0,[z0,z1,z135,z2,z5,z6,z53])],[(0,[z107,z1,z2,z3,z5,z109,z6]),(1,[z215,z0,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z6,z267])],[(0,[z0,z1,z2,z340,z3,z5,z6]),(0,[z97,z1,z144,z2,z3,z5,z6]),(0,[z98,z0,z1,z136,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z462]),(0,[z9,z0,z1,z2,z69,z5,z6]),(0,[z0,z1,z2,z463,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z464]),(0,[z0,z1,z2,z3,z5,z465,z6]),(0,[z27,z0,z1,z2,z148,z5,z6])],[(0,[z124,z0,z1,z101,z2,z5,z6]),(1,[z0,z1,z284,z2,z5,z6]),(0,[z0,z89,z1,z69,z3,z5,z6]),(0,[z466,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z68,z97,z0,z2,z3,z5,z6]),(0,[z0,z1,z376,z2,z5,z6,z47]),(0,[z0,z1,z2,z3,z467,z5,z6]),(0,[z9,z0,z1,z64,z2,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z406])],[(0,[z96,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z136,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z468,z5,z6]),(0,[z0,z1,z2,z147,z5,z138,z6]),(0,[z0,z89,z1,z2,z3,z5,z6]),(0,[z63,z0,z1,z11,z3,z5,z6]),(0,[z0,z1,z2,z460,z5,z6,z53])],[(0,[z66,z0,z1,z48,z2,z5,z6]),(0,[z86,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z469,z6])],[(0,[z0,z1,z2,z3,z470,z5,z6]),(0,[z9,z0,z1,z2,z5,z109,z6]),(0,[z86,z0,z1,z2,z3,z5,z6]),(0,[z0,z22,z2,z3,z49,z5,z6]),(1,[z0,z83,z2,z3,z5,z102])],[(0,[z0,z1,z2,z3,z471,z5,z6]),(1,[z0,z137,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z472,z6])],[(0,[z0,z1,z473,z2,z3,z5,z6])],[(0,[z0,z1,z2,z474,z3,z5,z6]),(0,[z0,z475,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z476,z5,z6]),(0,[z477,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z478])],[(0,[z0,z1,z2,z23,z158,z5,z6]),(0,[z295,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z479,z1,z2,z3,z5,z6]),(1,[z96,z170,z2,z3,z5,z6]),(0,[z96,z0,z2,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z480,z5,z6]),(0,[z0,z1,z84,z2,z3,z5,z178])],[(0,[z0,z1,z481,z2,z3,z5,z6]),(0,[z27,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z178])],[(1,[z145,z1,z175,z3,z5,z6]),(0,[z0,z1,z482,z2,z3,z5,z6]),(0,[z0,z1,z483,z2,z3,z5,z6]),(0,[z0,z484,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z385,z5,z6]),(0,[z27,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z485,z5,z6]),(0,[z0,z1,z486,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z5,z6,z53]),(0,[z0,z1,z487,z2,z3,z5,z6])],[(0,[z0,z413,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z488,z6]),(0,[z10,z0,z1,z2,z3,z52,z5]),(0,[z0,z1,z2,z489,z3,z5,z6]),(0,[z490,z9,z0,z1,z2,z5,z6]),(0,[z9,z0,z1,z2,z5,z6,z491]),(1,[z0,z1,z135,z2,z5,z6])],[(0,[z0,z1,z2,z3,z108,z5,z6]),(0,[z0,z492,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z493,z6]),(0,[z490,z0,z1,z2,z3,z5,z6])],[(0,[z494,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z495,z5,z6]),(0,[z0,z83,z2,z3,z5,z6,z102])],[(0,[z17,z0,z1,z2,z67,z5,z6]),(0,[z107,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z496,z2,z3,z5,z6])],[(0,[z0,z1,z2,z497,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z109,z6]),(0,[z46,z0,z1,z2,z23,z5,z6]),(0,[z0,z498,z1,z2,z3,z5,z6]),(0,[z0,z13,z1,z2,z3,z5,z159]),(0,[z0,z1,z2,z3,z499,z5,z6]),(0,[z0,z1,z2,z3,z50,z5,z6])]],
   [[(0,[z97,z0,z170,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z47]),(0,[z500,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z501,z2,z3,z5,z6]),(0,[z0,z1,z22,z48,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z502]),(0,[z0,z1,z503,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z504])],[(0,[z0,z1,z505,z2,z3,z5,z6]),(0,[z0,z506,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z507,z3,z5,z6])],[(1,[z0,z438,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z508,z5,z6]),(0,[z0,z1,z2,z3,z509,z5,z6])],[(0,[z145,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z510]),(0,[z0,z1,z3,z146,z5,z6,z263]),(0,[z511,z0,z1,z2,z3,z5,z6]),(0,[z0,z184,z1,z2,z67,z5,z6])],[(0,[z512,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z513,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z514,z6]),(0,[z0,z1,z175,z3,z182,z5,z6]),(0,[z9,z0,z1,z2,z5,z6,z102]),(0,[z515,z9,z0,z1,z2,z5,z6])],[(0,[z0,z516,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z517]),(0,[z0,z1,z518,z2,z3,z5,z6]),(0,[z0,z519,z1,z2,z3,z5,z6])],[(0,[z96,z170,z1,z2,z3,z5,z6]),(0,[z96,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z520,z2,z3,z5,z6]),(0,[z521,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z522,z2,z3,z5,z6])],[(0,[z96,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z84,z136,z3,z5,z6]),(0,[z0,z1,z2,z3,z523,z5,z6]),(0,[z524,z0,z1,z2,z3,z5,z6]),(0,[z0,z525,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z526,z6]),(0,[z0,z527,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z427,z6])]],
   [[(0,[z145,z98,z1,z2,z3,z5,z6]),(0,[z0,z1,z528,z2,z3,z5,z6])],[(0,[z0,z1,z529,z2,z23,z5,z6]),(0,[z0,z530,z1,z2,z3,z5,z6]),(0,[z0,z43,z2,z3,z5,z6,z53])],[(0,[z0,z1,z2,z3,z5,z6,z531])],[(0,[z0,z1,z2,z3,z532,z5,z6]),(0,[z533,z0,z1,z2,z3,z5,z6]),(1,[z0,z534,z1,z2,z3,z5]),(0,[z9,z0,z1,z2,z146,z5,z6])],[(0,[z0,z1,z2,z3,z5,z535,z6]),(0,[z0,z1,z2,z536,z3,z5,z6]),(0,[z0,z1,z537,z2,z3,z5,z6])],[(0,[z0,z1,z2,z538,z3,z5,z6]),(0,[z539,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z31,z2,z3,z5,z6]),(0,[z0,z540,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z136,z5,z6]),(0,[z107,z46,z1,z2,z3,z5,z6]),(0,[z0,z13,z2,z3,z5,z159,z6]),(0,[z541,z0,z1,z2,z23,z5,z6])],[(0,[z542,z0,z1,z2,z3,z5,z6]),(0,[z543,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z544,z5,z6]),(0,[z545,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z107,z0,z1,z2,z3,z138,z6]),(1,[z0,z21,z2,z49,z5,z6]),(0,[z9,z0,z83,z1,z2,z5,z6]),(0,[z0,z1,z2,z306,z3,z5,z6])],[(0,[z0,z21,z2,z3,z49,z5,z6]),(0,[z9,z0,z1,z2,z5,z12,z6]),(0,[z9,z0,z184,z1,z2,z5,z6]),(0,[z0,z1,z369,z2,z3,z5,z6])],[(0,[z66,z0,z1,z2,z3,z5,z6]),(0,[z107,z1,z2,z3,z5,z138,z6]),(1,[z0,z1,z2,z309,z5,z6]),(0,[z0,z1,z2,z3,z90,z5,z6])],[(0,[z0,z1,z546,z2,z3,z5,z6]),(0,[z0,z1,z547,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z548,z5,z6]),(0,[z0,z1,z2,z549,z3,z5,z6]),(0,[z0,z212,z1,z2,z3,z12,z6]),(0,[z0,z1,z256,z2,z3,z5,z6]),(0,[z0,z1,z64,z2,z3,z146,z6]),(0,[z0,z231,z1,z2,z3,z182,z5]),(0,[z9,z0,z1,z2,z5,z6,z41])],[(0,[z0,z1,z550,z2,z3,z5,z6]),(1,[z295,z1,z2,z3,z5,z6])],[(0,[z0,z1,z551,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z552]),(0,[z0,z1,z2,z3,z5,z6,z553]),(0,[z0,z1,z187,z2,z3,z5,z6])],[(1,[z10,z1,z2,z3,z5,z109]),(0,[z0,z1,z2,z3,z146,z5,z6]),(0,[z554,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z555,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z556,z3,z5,z6]),(0,[z0,z1,z2,z557,z3,z5,z6])],[(0,[z9,z0,z1,z2,z5,z138,z6]),(0,[z0,z1,z2,z3,z5,z6,z558])],[(0,[z0,z559,z1,z2,z3,z5,z6]),(0,[z0,z560,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z561,z5,z6])],[(0,[z0,z562,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z563]),(0,[z0,z1,z2,z23,z108,z5,z6]),(0,[z0,z564,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z565,z6]),(0,[z63,z0,z1,z3,z182,z5,z6]),(0,[z0,z566,z1,z2,z3,z5,z6])],[(0,[z0,z1,z567,z2,z3,z5,z6]),(0,[z86,z0,z21,z2,z3,z5,z6])],[(0,[z568,z0,z1,z2,z3,z5,z6]),(0,[z124,z1,z2,z3,z108,z5,z6]),(1,[z0,z1,z380,z3,z5,z6]),(1,[z0,z13,z2,z3,z5,z159]),(0,[z569,z0,z1,z2,z23,z5,z6])],[(0,[z0,z1,z2,z23,z5,z109,z6]),(0,[z0,z177,z1,z2,z3,z5,z6]),(0,[z35,z0,z1,z84,z3,z5,z6]),(0,[z0,z1,z2,z3,z570,z5,z6]),(0,[z0,z1,z3,z182,z5,z6,z178])],[(0,[z0,z1,z11,z136,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z6,z47]),(0,[z0,z1,z2,z3,z5,z571,z6]),(0,[z0,z1,z2,z3,z5,z572,z6]),(0,[z34,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z529,z2,z3,z5,z6])]],
   [[(0,[z46,z10,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z573,z5,z6])],[],[(0,[z574,z0,z1,z2,z3,z5,z6]),(0,[z575,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z380,z2,z3,z5,z6]),(0,[z0,z21,z1,z2,z49,z5,z6]),(0,[z0,z1,z576,z2,z3,z5,z6]),(0,[z577,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z39,z23,z5,z6])],[(0,[z578,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z579,z6]),(0,[z577,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z580,z5,z6]),(0,[z0,z1,z2,z3,z5,z581,z6]),(0,[z0,z2,z3,z468,z5,z138,z6]),(0,[z0,z582,z1,z2,z3,z5,z6]),(0,[z541,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z64,z2,z80,z5,z6]),(0,[z9,z0,z1,z48,z2,z5,z6]),(0,[z0,z1,z2,z583,z3,z5,z6])],[(0,[z0,z1,z106,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z138,z6]),(1,[z68,z9,z0,z1,z2,z6]),(0,[z584,z0,z1,z2,z3,z5,z6])],[(0,[z585,z0,z1,z2,z3,z5,z6]),(1,[z0,z212,z2,z3,z158,z6]),(1,[z0,z1,z2,z23,z5,z6])],[]],
   [[(0,[z0,z1,z2,z3,z5,z586,z6]),(0,[z9,z66,z0,z1,z2,z5,z6]),(0,[z0,z438,z1,z2,z3,z5,z138]),(0,[z587,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z306,z5,z6,z263]),(0,[z0,z1,z2,z3,z61,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z588]),(0,[z0,z1,z2,z3,z5,z6,z589])],[(0,[z0,z1,z2,z3,z5,z6,z590]),(0,[z46,z0,z1,z2,z3,z52,z5]),(1,[z0,z1,z2,z3,z52,z53])],[(0,[z591,z0,z1,z2,z3,z5,z6]),(0,[z0,z592,z1,z2,z3,z5,z6]),(0,[z68,z0,z1,z2,z3,z158,z6]),(0,[z215,z0,z1,z2,z3,z5,z6])],[(0,[z107,z0,z1,z2,z23,z5,z6]),(0,[z593,z0,z1,z2,z3,z5,z6]),(1,[z63,z0,z1,z3,z6,z263]),(0,[z0,z1,z2,z3,z5,z594,z6])],[(0,[z0,z1,z2,z3,z595,z5,z6]),(0,[z0,z1,z261,z2,z3,z5,z6])],[(0,[z0,z1,z330,z2,z3,z5,z6]),(0,[z596,z9,z0,z1,z2,z5,z6]),(0,[z9,z0,z1,z461,z2,z5,z6])],[(0,[z596,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z597,z2,z3,z5,z6])]],
   [[(0,[z97,z0,z1,z2,z341,z5,z6]),(0,[z598,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z159,z6]),(0,[z0,z1,z2,z3,z5,z599,z6])],[(0,[z600,z0,z1,z2,z3,z5,z6]),(0,[z145,z0,z1,z2,z23,z5,z6]),(0,[z0,z89,z1,z84,z3,z5,z6])],[(0,[z0,z11,z2,z69,z3,z5,z6]),(0,[z9,z0,z1,z2,z49,z5,z6]),(0,[z0,z1,z2,z49,z67,z5,z6]),(0,[z0,z1,z601,z2,z3,z5,z6])],[(0,[z66,z0,z1,z18,z2,z5,z6]),(0,[z0,z1,z2,z602,z3,z5,z6]),(0,[z569,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z81,z5]),(0,[z1,z2,z3,z108,z5,z109,z6]),(0,[z9,z0,z1,z84,z2,z5,z6])],[(0,[z0,z603,z1,z2,z3,z5,z6]),(0,[z604,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z605,z3,z5,z6]),(0,[z606,z0,z1,z2,z3,z5,z6]),(0,[z63,z0,z1,z3,z5,z6,z263]),(0,[z0,z1,z2,z3,z5,z607,z6]),(0,[z0,z1,z369,z3,z5,z6,z53])],[(1,[z0,z89,z69,z3,z5,z6])],[(0,[z0,z1,z3,z186,z5,z138,z6]),(0,[z46,z93,z0,z1,z2,z3,z5]),(0,[z10,z0,z1,z2,z3,z5,z47]),(0,[z63,z0,z1,z2,z3,z146,z6]),(0,[z0,z1,z2,z23,z146,z5,z6]),(0,[z0,z608,z1,z2,z3,z5,z6])],[(0,[z0,z609,z1,z2,z3,z5,z6]),(0,[z610,z0,z1,z2,z3,z5,z6]),(0,[z0,z611,z1,z2,z3,z5,z6]),(0,[z0,z612,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z6,z613]),(0,[z0,z212,z1,z2,z23,z5,z6]),(0,[z614,z0,z1,z2,z3,z5,z6])],[(0,[z615,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z616,z6]),(0,[z617,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z436,z3,z5,z6]),(0,[z618,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z52,z6,z53])],[(0,[z9,z0,z89,z1,z2,z5,z6]),(0,[z0,z64,z31,z2,z3,z5,z6]),(0,[z619,z0,z1,z2,z23,z5,z6])],[(0,[z0,z137,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z446,z5,z6]),(1,[z9,z0,z1,z2,z5,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z620,z2,z3,z5,z6]),(0,[z9,z0,z451,z1,z2,z5,z6])],[(0,[z0,z1,z18,z2,z49,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z621]),(0,[z0,z1,z213,z2,z23,z5,z6])],[(0,[z622,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z623]),(1,[z9,z0,z1,z2,z23,z6])],[(0,[z66,z0,z1,z2,z23,z5,z6]),(0,[z0,z212,z2,z3,z158,z5,z6]),(0,[z0,z1,z624,z2,z3,z5,z6])]],
   [[(0,[z0,z625,z1,z2,z3,z5,z6])],[(1,[z0,z1,z330,z2,z5,z6]),(0,[z626,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z627,z5,z6]),(0,[z68,z0,z83,z2,z3,z5,z6]),(0,[z0,z1,z628,z2,z3,z5,z6])],[(0,[z0,z1,z163,z2,z3,z248,z5]),(0,[z107,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z249,z2,z3,z5]),(0,[z0,z1,z2,z3,z629,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z630])],[(0,[z631,z0,z1,z2,z3,z5,z6]),(0,[z17,z0,z1,z48,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z632,z6]),(0,[z0,z1,z2,z3,z633,z5,z6]),(0,[z9,z0,z1,z2,z182,z5,z6]),(0,[z9,z9,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z634]),(0,[z635,z0,z1,z2,z3,z5,z6]),(0,[z124,z0,z1,z2,z3,z138,z6]),(0,[z0,z1,z2,z23,z5,z138,z6])],[(0,[z636,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z309,z5,z6,z47]),(0,[z0,z1,z2,z446,z5,z12,z6]),(1,[z9,z0,z212,z1,z2,z6]),(0,[z0,z1,z637,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z638]),(0,[z0,z231,z1,z3,z182,z5,z6]),(0,[z0,z1,z2,z639,z3,z5,z6]),(0,[z0,z1,z2,z3,z640,z5,z6])],[(1,[z0,z1,z340,z3,z5,z6]),(0,[z641,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z163,z2,z3,z5]),(1,[z0,z2,z3,z468,z5,z6]),(0,[z0,z1,z249,z2,z3,z5,z6]),(0,[z0,z642,z1,z2,z3,z5,z6]),(0,[z0,z231,z1,z2,z3,z5,z178])],[(0,[z145,z0,z1,z2,z3,z5,z6]),(0,[z0,z643,z1,z2,z3,z5,z6]),(0,[z145,z1,z175,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z644]),(0,[z0,z1,z48,z2,z5,z6,z41]),(0,[z0,z1,z2,z3,z5,z6,z645])]],
   [[(0,[z646,z0,z1,z2,z3,z5,z6]),(0,[z515,z0,z1,z2,z3,z5,z6]),(0,[z647,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z84,z2,z3,z5,z6]),(0,[z0,z184,z1,z48,z2,z5,z6]),(0,[z0,z648,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z649]),(0,[z0,z1,z2,z136,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z650,z6]),(0,[z0,z1,z131,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z53])],[(0,[z0,z413,z1,z2,z5,z138,z6]),(0,[z0,z1,z2,z3,z5,z6,z491])],[(0,[z0,z1,z2,z3,z651,z5,z6]),(0,[z0,z212,z1,z436,z3,z5,z6]),(0,[z9,z0,z1,z2,z5,z5,z6])],[(0,[z63,z98,z0,z1,z3,z5,z6]),(0,[z0,z1,z652,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z653,z6]),(0,[z0,z1,z654,z2,z3,z5,z6])],[(0,[z0,z1,z22,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z655,z5,z6]),(0,[z0,z656,z1,z2,z3,z5,z6]),(0,[z34,z0,z1,z2,z23,z5,z6]),(0,[z93,z0,z1,z2,z3,z5,z53])],[(0,[z0,z212,z1,z2,z3,z5,z6]),(0,[z657,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z658]),(0,[z0,z1,z2,z23,z5,z159,z6]),(0,[z659,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z48,z2,z3,z67,z5]),(1,[z0,z1,z2,z460,z5,z6])]],
   [[(1,[z97,z144,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z660,z6]),(0,[z0,z1,z2,z661,z3,z5,z6]),(0,[z247,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z213,z2,z23,z6]),(0,[z619,z0,z1,z2,z3,z5,z6])],[(0,[z0,z662,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z663,z6]),(0,[z0,z1,z2,z3,z385,z5,z6]),(0,[z0,z664,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z665]),(0,[z0,z1,z131,z2,z3,z6,z53])],[(0,[z0,z1,z2,z666,z3,z5,z6]),(0,[z0,z1,z2,z667,z3,z5,z6]),(0,[z0,z1,z2,z668,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z669]),(0,[z9,z0,z231,z1,z2,z5,z6])],[(0,[z0,z1,z2,z670,z3,z5,z6]),(0,[z0,z534,z1,z2,z3,z5,z6]),(0,[z68,z35,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z102]),(0,[z0,z1,z213,z2,z3,z5,z6]),(0,[z0,z1,z2,z23,z5,z607,z6]),(0,[z671,z0,z1,z2,z3,z5,z6])],[(0,[z672,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z673,z5,z6]),(0,[z0,z1,z2,z3,z5,z674,z6])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z341,z5,z6]),(0,[z0,z1,z2,z675,z3,z5,z6]),(0,[z676,z0,z1,z2,z3,z5,z6]),(0,[z0,z677,z1,z2,z3,z5,z6]),(0,[z0,z1,z678,z2,z3,z5,z6]),(0,[z679,z0,z1,z2,z3,z5,z6]),(0,[z0,z680,z1,z2,z3,z5,z6])],[(0,[z0,z1,z681,z2,z3,z5,z6]),(0,[z96,z0,z170,z2,z3,z5,z6]),(0,[z682,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z125,z2,z5,z6]),(0,[z63,z0,z1,z2,z23,z5,z6]),(0,[z0,z1,z213,z2,z3,z23,z6])],[(0,[z683,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z684]),(0,[z0,z1,z2,z3,z5,z5,z6]),(0,[z0,z1,z22,z2,z148,z5,z6]),(0,[z0,z1,z2,z3,z346,z5,z6]),(0,[z0,z685,z1,z2,z3,z5,z6]),(0,[z686,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z687,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z175,z2,z5,z6]),(0,[z0,z1,z2,z3,z688,z5,z6]),(0,[z0,z689,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z148,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z690,z6]),(0,[z0,z1,z2,z3,z691,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z692]),(0,[z0,z1,z2,z3,z5,z693,z6])],[(0,[z0,z1,z694,z2,z3,z5,z6]),(0,[z0,z534,z1,z2,z3,z248,z5]),(0,[z1,z2,z3,z108,z5,z138,z6]),(0,[z0,z1,z695,z2,z3,z5,z6]),(0,[z0,z1,z2,z363,z23,z5,z6])],[(0,[z0,z1,z2,z3,z5,z696,z6]),(0,[z68,z0,z1,z2,z23,z5,z6])],[(0,[z97,z0,z144,z2,z3,z5,z6]),(0,[z98,z0,z1,z2,z23,z5,z6]),(1,[z66,z1,z2,z248,z5,z6]),(0,[z0,z1,z697,z2,z3,z5,z6]),(0,[z9,z0,z1,z28,z2,z5,z6]),(0,[z0,z1,z3,z182,z146,z5,z6]),(0,[z93,z0,z1,z2,z23,z5,z6]),(1,[z0,z184,z1,z2,z67,z5])],[(0,[z0,z1,z698,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z427,z6])],[(0,[z0,z1,z2,z3,z5,z699,z6]),(0,[z0,z1,z2,z3,z5,z6,z700]),(0,[z0,z1,z701,z2,z3,z5,z6])],[(0,[z66,z0,z1,z2,z248,z5,z6]),(0,[z0,z1,z2,z20,z3,z5,z6]),(0,[z10,z0,z184,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z702,z6]),(0,[z275,z9,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z223,z23,z5,z6]),(0,[z0,z1,z703,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z704,z5,z6]),(0,[z0,z1,z2,z136,z3,z5,z6]),(0,[z0,z1,z705,z2,z3,z5,z6]),(0,[z0,z1,z69,z3,z146,z5,z6]),(0,[z0,z1,z706,z2,z3,z5,z6]),(0,[z0,z1,z131,z2,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z436,z3,z5,z6]),(0,[z0,z2,z3,z5,z707,z102])],[(0,[z0,z1,z2,z708,z5,z6]),(0,[z97,z144,z2,z23,z5,z6]),(0,[z0,z1,z2,z709,z5,z6]),(0,[z0,z710,z2,z3,z5,z6]),(0,[z0,z1,z3,z711,z5,z6]),(0,[z17,z1,z712,z2,z5,z6]),(0,[z9,z0,z1,z186,z5,z6]),(0,[z0,z713,z2,z49,z5,z6]),(0,[z714,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z715,z41])],[(0,[z0,z1,z716,z2,z3,z5]),(0,[z0,z153,z1,z3,z5,z6]),(0,[z0,z1,z2,z67,z5,z684]),(0,[z0,z1,z2,z3,z717,z6]),(0,[z0,z177,z89,z69,z3,z5]),(0,[z215,z247,z0,z2,z5,z6]),(0,[z0,z1,z2,z23,z318,z6])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z718,z2,z5,z6])],[(0,[z9,z0,z1,z106,z5,z6]),(0,[z0,z719,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z717,z6]),(0,[z9,z0,z1,z720,z2,z6]),(0,[z0,z1,z2,z460,z52,z53]),(0,[z295,z43,z2,z3,z5,z6])],[(1,[z721,z0,z1,z5,z6]),(0,[z0,z1,z3,z61,z5,z6])],[(1,[z1,z722,z3,z5,z6]),(0,[z0,z1,z2,z723,z5,z6]),(0,[z0,z13,z262,z2,z3,z5]),(0,[z0,z2,z3,z724,z5,z6])],[(0,[z0,z1,z725,z2,z5,z6]),(0,[z726,z0,z2,z3,z5,z6]),(0,[z0,z1,z727,z3,z5,z6]),(0,[z0,z153,z3,z468,z5,z6]),(0,[z0,z728,z1,z2,z5,z6]),(0,[z35,z0,z60,z3,z5,z6]),(0,[z0,z1,z84,z3,z5,z118]),(0,[z0,z1,z2,z23,z6,z729])]],
   [[(0,[z0,z1,z330,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z730]),(0,[z0,z1,z2,z3,z5,z731]),(0,[z0,z1,z187,z2,z3,z6])],[(0,[z0,z1,z2,z3,z5,z732]),(0,[z0,z1,z2,z733,z5,z6]),(0,[z0,z1,z2,z734,z5,z6]),(0,[z0,z1,z84,z3,z5,z735]),(0,[z9,z0,z1,z2,z272,z6])],[(0,[z0,z736,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z737]),(0,[z107,z9,z1,z2,z138,z6]),(0,[z738,z0,z1,z2,z5,z6]),(0,[z68,z0,z2,z3,z739,z6]),(1,[z0,z1,z3,z5,z735]),(0,[z0,z197,z1,z2,z5,z6])],[(0,[z97,z144,z106,z3,z5,z6]),(0,[z0,z1,z3,z740,z5,z6]),(0,[z9,z0,z177,z1,z2,z5]),(0,[z0,z1,z213,z2,z385,z6]),(0,[z0,z741,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z6,z280]),(0,[z742,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z715,z6])],[(0,[z9,z124,z1,z2,z108,z6]),(0,[z9,z0,z212,z1,z2,z6]),(0,[z87,z1,z2,z94,z5,z6])],[(0,[z0,z1,z340,z3,z5,z6]),(0,[z0,z2,z3,z468,z5,z6]),(0,[z0,z1,z2,z3,z743,z6]),(0,[z9,z0,z1,z2,z580,z6]),(0,[z1,z2,z3,z81,z108,z5]),(0,[z744,z0,z1,z2,z5,z6]),(0,[z0,z560,z11,z3,z5,z6])],[(0,[z0,z1,z745,z3,z5,z6]),(0,[z9,z0,z212,z1,z436,z6]),(0,[z0,z1,z266,z23,z5,z6]),(0,[z0,z212,z266,z3,z158,z6]),(0,[z9,z0,z1,z225,z5,z6]),(0,[z0,z1,z2,z746,z5,z6]),(0,[z1,z135,z2,z5,z6,z287]),(0,[z0,z369,z3,z5,z427,z6])],[(0,[z265,z0,z1,z2,z248,z6]),(0,[z10,z416,z1,z2,z3,z5]),(0,[z0,z1,z2,z747,z5,z6]),(0,[z748,z0,z1,z2,z5,z6])]],
   [[(0,[z46,z9,z1,z2,z5,z47])],[(0,[z0,z1,z749,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z750]),(0,[z35,z0,z11,z23,z5,z6]),(0,[z0,z751,z2,z3,z5,z6])],[(0,[z1,z722,z2,z3,z5,z6]),(0,[z0,z1,z2,z752,z5,z6]),(0,[z0,z1,z2,z753,z5,z6])],[(0,[z754,z0,z1,z2,z3,z6]),(0,[z17,z1,z2,z5,z443,z6]),(0,[z107,z137,z2,z3,z138,z6]),(0,[z275,z0,z252,z2,z5,z6]),(0,[z1,z2,z460,z5,z6,z287])],[(0,[z0,z1,z2,z224,z5,z6]),(0,[z0,z1,z755,z2,z5,z6]),(0,[z0,z43,z2,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z715])],[(0,[z0,z1,z2,z756,z5,z6]),(0,[z0,z1,z757,z3,z5,z6]),(0,[z0,z1,z2,z758,z5,z6]),(0,[z0,z1,z2,z460,z5,z6])],[(0,[z97,z144,z2,z3,z5,z6]),(0,[z0,z1,z2,z759,z5,z6]),(0,[z96,z68,z9,z0,z2,z6]),(0,[z760,z0,z1,z2,z5,z6]),(0,[z0,z212,z457,z2,z3,z6]),(0,[z0,z1,z213,z2,z23,z6]),(0,[z0,z1,z2,z67,z5,z77])]],
   [[(0,[z0,z761,z2,z3,z5,z6]),(0,[z0,z1,z762,z3,z5,z6]),(0,[z10,z648,z1,z2,z3,z5]),(0,[z0,z1,z3,z182,z5,z553]),(1,[z0,z2,z3,z5,z707])],[(0,[z0,z763,z2,z3,z5,z6]),(0,[z1,z712,z2,z3,z5,z6]),(0,[z0,z1,z764,z2,z23,z5]),(0,[z0,z43,z2,z3,z52,z53])],[(0,[z0,z1,z765,z2,z5,z6]),(0,[z0,z1,z2,z3,z766,z6]),(0,[z0,z2,z3,z5,z707,z6]),(0,[z63,z0,z1,z3,z6,z767]),(0,[z0,z31,z3,z146,z5,z6]),(0,[z0,z768,z1,z2,z5,z6])],[(0,[z0,z769,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z770]),(0,[z0,z1,z771,z2,z5,z6]),(0,[z0,z1,z2,z772,z5,z6])],[(0,[z97,z144,z330,z2,z5,z6]),(0,[z0,z1,z773,z2,z3,z6]),(0,[z0,z1,z2,z774,z5,z6]),(0,[z0,z1,z2,z775,z5,z6]),(0,[z0,z1,z28,z148,z5,z6]),(0,[z247,z0,z1,z2,z5,z6]),(0,[z721,z0,z1,z2,z5,z6]),(0,[z9,z1,z2,z5,z6,z287])],[(0,[z0,z1,z776,z3,z5,z6]),(0,[z0,z1,z125,z2,z5,z6]),(0,[z0,z1,z2,z3,z6,z729])],[(0,[z91,z1,z175,z3,z5,z6]),(0,[z0,z1,z777,z2,z3,z6]),(0,[z9,z0,z1,z249,z2,z5]),(0,[z0,z1,z64,z80,z146,z6]),(0,[z0,z778,z2,z3,z5,z6]),(0,[z9,z0,z1,z776,z5,z6]),(0,[z121,z0,z1,z2,z23,z6])],[(0,[z0,z1,z2,z779,z5,z6]),(1,[z1,z712,z2,z5,z6]),(0,[z46,z1,z2,z3,z5,z47]),(0,[z0,z1,z780,z3,z5,z6]),(0,[z63,z0,z1,z306,z6,z263])]],
   [[],[(0,[z97,z144,z340,z3,z5,z6]),(0,[z9,z0,z1,z436,z5,z6]),(0,[z0,z1,z781,z2,z5,z6]),(0,[z400,z9,z0,z1,z2,z6])],[(0,[z0,z1,z782,z2,z5,z6]),(0,[z66,z1,z2,z248,z5,z6]),(0,[z87,z1,z2,z248,z5,z6]),(0,[z0,z783,z2,z3,z5,z6]),(0,[z35,z0,z3,z5,z572,z6]),(0,[z9,z0,z1,z2,z279,z6]),(0,[z0,z184,z1,z2,z67,z5]),(0,[z0,z1,z135,z61,z5,z6])],[(0,[z0,z1,z2,z784,z5,z6]),(0,[z97,z785,z2,z3,z5,z6]),(0,[z0,z438,z2,z3,z468,z5]),(0,[z0,z1,z2,z3,z5,z786]),(0,[z0,z1,z2,z787,z5,z6]),(0,[z0,z2,z3,z5,z427,z6]),(0,[z0,z1,z2,z3,z5,z707])],[(0,[z0,z1,z2,z3,z52,z616]),(0,[z0,z1,z788,z2,z5,z6]),(0,[z0,z1,z266,z3,z5,z6]),(0,[z265,z0,z1,z2,z67,z6]),(0,[z0,z83,z2,z3,z5,z502]),(0,[z0,z1,z2,z789,z5,z6]),(0,[z9,z0,z1,z2,z6,z267]),(0,[z0,z1,z23,z61,z5,z6])],[(0,[z0,z89,z284,z69,z5,z6]),(0,[z0,z83,z3,z225,z5,z102])],[(0,[z0,z1,z2,z790,z5,z6]),(0,[z0,z1,z2,z3,z5,z791]),(0,[z0,z792,z1,z2,z3,z5]),(0,[z35,z0,z793,z3,z5,z6])],[(0,[z46,z1,z2,z3,z688,z5]),(0,[z0,z1,z794,z2,z5,z6])]],
   [[(0,[z511,z1,z136,z3,z5,z6]),(0,[z17,z1,z18,z2,z5,z6]),(0,[z0,z795,z1,z2,z5,z6]),(0,[z35,z0,z11,z3,z5,z6]),(0,[z721,z0,z1,z28,z5,z6])],[(0,[z1,z2,z3,z5,z6,z287]),(0,[z0,z1,z720,z2,z5,z6]),(0,[z0,z2,z3,z5,z159,z707]),(0,[z183,z0,z1,z2,z5,z395])],[(0,[z0,z1,z796,z3,z5,z6]),(0,[z98,z1,z136,z23,z5,z6]),(0,[z0,z1,z2,z3,z5,z797]),(0,[z9,z0,z1,z20,z5,z6]),(0,[z1,z798,z2,z3,z5,z6]),(0,[z68,z9,z0,z212,z2,z6]),(0,[z9,z0,z1,z2,z218,z6])],[(0,[z0,z1,z799,z3,z5,z6])],[(0,[z0,z1,z2,z800,z5,z6]),(0,[z0,z2,z23,z468,z5,z6]),(0,[z0,z1,z801,z3,z5,z6]),(0,[z1,z2,z3,z5,z786,z47]),(0,[z0,z1,z802,z3,z5,z6]),(0,[z0,z1,z2,z50,z5,z6]),(0,[z43,z2,z3,z5,z6,z287])],[(0,[z0,z1,z147,z186,z5,z6]),(0,[z0,z43,z3,z61,z5,z6])],[(0,[z1,z2,z3,z5,z109,z464]),(0,[z0,z1,z483,z148,z5,z6]),(0,[z0,z1,z213,z2,z6,z729])],[(0,[z0,z1,z2,z803,z5,z6]),(0,[z0,z212,z1,z720,z2,z6])]],
   [[(0,[z0,z804,z1,z2,z3,z5]),(0,[z46,z1,z442,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z805])],[(0,[z0,z1,z806,z3,z5,z6]),(0,[z0,z1,z2,z23,z431,z6])],[(0,[z0,z1,z807,z3,z5,z6]),(0,[z46,z217,z1,z2,z3,z5]),(0,[z808,z0,z1,z2,z5,z6]),(0,[z0,z2,z3,z158,z739,z6])],[],[(0,[z179,z9,z0,z1,z2,z6]),(0,[z29,z0,z689,z1,z5,z6]),(0,[z68,z9,z0,z461,z2,z6])],[(0,[z0,z1,z2,z809,z5,z6]),(0,[z0,z1,z3,z5,z6,z767]),(0,[z0,z1,z2,z810,z5,z6]),(0,[z295,z93,z1,z2,z3,z5])],[(0,[z0,z1,z811,z2,z5,z6]),(0,[z0,z1,z2,z23,z70,z6]),(0,[z0,z212,z242,z2,z158,z6]),(0,[z812,z1,z2,z3,z5,z6])],[(0,[z0,z813,z2,z3,z5,z6])]],
   [[(0,[z46,z1,z2,z309,z5,z47]),(0,[z0,z89,z69,z90,z5,z6]),(0,[z1,z2,z3,z5,z6,z814]),(0,[z9,z0,z2,z5,z427,z6]),(0,[z619,z0,z1,z529,z2,z5])],[(0,[z0,z1,z101,z2,z5,z6]),(0,[z0,z1,z2,z147,z81,z5]),(0,[z9,z0,z1,z620,z2,z6]),(0,[z68,z0,z2,z23,z12,z6]),(0,[z0,z13,z1,z261,z3,z5])],[(0,[z66,z0,z1,z163,z2,z5]),(0,[z1,z18,z712,z2,z5,z6]),(0,[z0,z1,z236,z148,z5,z6])],[(0,[z0,z1,z2,z815,z5,z6]),(0,[z1,z2,z3,z5,z6,z786]),(0,[z0,z816,z1,z2,z5,z6])],[(0,[z0,z1,z2,z817,z5,z6]),(0,[z9,z0,z1,z2,z411,z6]),(0,[z0,z153,z1,z3,z81,z5]),(0,[z63,z0,z1,z3,z472,z6])],[(0,[z0,z1,z3,z818,z5,z6]),(0,[z46,z0,z1,z376,z2,z5])],[(0,[z0,z1,z2,z23,z292,z6]),(0,[z0,z89,z793,z3,z5,z6]),(0,[z0,z1,z266,z242,z5,z6]),(0,[z0,z43,z2,z460,z5,z6])],[(0,[z0,z819,z2,z3,z5,z6]),(0,[z0,z1,z2,z90,z5,z6]),(0,[z820,z1,z2,z3,z5,z6])]],
   [[(0,[z574,z9,z0,z1,z2,z6]),(0,[z0,z1,z2,z821,z5,z6]),(0,[z98,z1,z136,z3,z5,z6]),(0,[z0,z438,z413,z1,z2,z5]),(0,[z0,z1,z822,z2,z5,z6]),(0,[z63,z0,z1,z249,z3,z5]),(0,[z9,z0,z83,z2,z5,z102]),(0,[z0,z1,z823,z2,z5,z6])],[(0,[z0,z1,z2,z3,z5,z824]),(0,[z0,z153,z413,z1,z5,z6]),(0,[z0,z153,z1,z147,z5,z6])],[(0,[z785,z144,z2,z3,z5,z6]),(0,[z0,z1,z825,z3,z5,z6]),(0,[z27,z721,z0,z1,z5,z6]),(0,[z0,z2,z23,z5,z427,z6]),(0,[z0,z3,z61,z5,z427,z6])],[(0,[z0,z1,z793,z3,z5,z6])],[(0,[z9,z0,z1,z429,z2,z6]),(0,[z0,z1,z764,z2,z3,z5]),(0,[z826,z0,z2,z3,z5,z6]),(0,[z0,z1,z64,z3,z146,z6]),(0,[z0,z1,z3,z182,z5,z630]),(0,[z0,z827,z1,z2,z5,z6]),(0,[z0,z231,z1,z23,z182,z5])],[(1,[z1,z2,z3,z5,z786]),(0,[z0,z1,z828,z2,z3,z6])],[(0,[z107,z1,z2,z23,z138,z6]),(0,[z0,z1,z2,z829,z5,z6]),(0,[z0,z89,z601,z3,z5,z6])],[(0,[z0,z83,z261,z3,z5,z102])]],
   [[(0,[z0,z830,z1,z2,z3,z5]),(0,[z9,z0,z212,z1,z266,z6]),(0,[z1,z2,z23,z5,z6,z287])],[(0,[z0,z1,z48,z2,z5,z552]),(0,[z66,z1,z442,z2,z5,z6]),(0,[z0,z177,z1,z2,z3,z5]),(0,[z9,z0,z1,z64,z146,z6])],[(0,[z0,z1,z2,z831,z5,z6]),(0,[z0,z1,z163,z2,z49,z5]),(0,[z0,z832,z1,z3,z5,z6]),(0,[z86,z0,z22,z2,z5,z6]),(0,[z0,z833,z2,z3,z5,z6]),(0,[z63,z0,z1,z3,z6,z638]),(0,[z215,z0,z2,z80,z5,z6])],[(0,[z96,z9,z170,z2,z5,z6]),(0,[z9,z0,z137,z2,z5,z6]),(0,[z0,z1,z834,z3,z5,z6]),(0,[z0,z1,z835,z3,z5,z6]),(0,[z0,z1,z2,z836,z5,z6]),(0,[z0,z1,z2,z5,z837,z6]),(0,[z0,z1,z838,z2,z5,z6])],[(0,[z68,z0,z2,z3,z699,z6]),(0,[z0,z1,z839,z3,z5,z6]),(0,[z46,z1,z2,z23,z5,z47]),(0,[z68,z0,z249,z2,z3,z5]),(0,[z0,z1,z242,z2,z5,z6]),(0,[z9,z0,z1,z187,z2,z6]),(0,[z0,z1,z3,z146,z76,z6])],[(0,[z0,z1,z2,z3,z5,z840]),(0,[z9,z0,z31,z2,z5,z6])],[(0,[z0,z69,z3,z595,z5,z6]),(0,[z86,z0,z713,z2,z5,z6])],[(0,[z0,z1,z84,z3,z5,z344]),(0,[z68,z0,z2,z3,z12,z6]),(0,[z9,z0,z1,z143,z2,z6])]],
   [[(0,[z0,z1,z841,z3,z5,z6])],[(0,[z0,z1,z842,z2,z3,z5])],[(0,[z46,z1,z2,z3,z5,z347]),(0,[z265,z0,z1,z2,z23,z6]),(0,[z0,z1,z3,z843,z5,z6]),(0,[z0,z2,z3,z5,z159,z331]),(0,[z0,z1,z2,z844,z5,z6]),(0,[z0,z845,z2,z3,z5,z6]),(0,[z0,z1,z3,z846,z5,z6])],[(0,[z0,z1,z2,z23,z5,z847])],[(0,[z0,z1,z2,z848,z5,z6]),(0,[z0,z849,z1,z2,z3,z5]),(0,[z850,z1,z2,z3,z5,z6]),(0,[z0,z1,z851,z2,z5,z6])],[(0,[z9,z0,z1,z163,z2,z5]),(0,[z68,z0,z2,z3,z579,z6]),(0,[z541,z0,z1,z5,z6,z406]),(0,[z93,z0,z197,z1,z131,z2])],[(0,[z0,z1,z852,z3,z5,z6]),(0,[z0,z713,z2,z3,z5,z6]),(0,[z853,z0,z1,z2,z3,z6])],[(0,[z0,z1,z854,z3,z5,z6]),(0,[z0,z188,z2,z49,z5,z6]),(0,[z265,z0,z1,z48,z2,z6]),(0,[z1,z2,z3,z5,z6,z855]),(0,[z9,z0,z1,z2,z640,z6]),(0,[z1,z369,z3,z5,z6,z287])]],
   [[(0,[z0,z1,z2,z856,z5,z6]),(0,[z0,z857,z2,z3,z5,z6]),(0,[z295,z1,z135,z2,z5,z6])],[(0,[z9,z97,z144,z2,z5,z6]),(0,[z10,z1,z20,z3,z5,z109]),(0,[z596,z451,z1,z2,z5,z6])],[(0,[z9,z0,z1,z2,z704,z6]),(0,[z0,z1,z376,z2,z5,z6]),(0,[z205,z1,z18,z2,z5,z6]),(0,[z68,z9,z0,z252,z2,z6]),(0,[z0,z231,z1,z3,z182,z5])],[(0,[z45,z0,z1,z48,z2,z5]),(0,[z0,z438,z1,z2,z23,z5]),(0,[z0,z1,z3,z5,z735,z178])],[(0,[z0,z1,z2,z3,z5,z858]),(0,[z107,z1,z2,z3,z138,z6]),(0,[z0,z137,z3,z186,z5,z6]),(0,[z9,z0,z1,z2,z472,z6]),(0,[z0,z184,z1,z2,z5,z715])],[(0,[z0,z1,z859,z2,z5,z6]),(0,[z860,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z861,z5,z6]),(0,[z0,z1,z862,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z863]),(0,[z0,z2,z3,z739,z12,z6]),(0,[z68,z0,z461,z2,z3,z6]),(0,[z0,z864,z1,z2,z5,z6]),(0,[z93,z9,z0,z1,z131,z2]),(0,[z93,z0,z1,z131,z2,z50])],[(0,[z0,z1,z865,z3,z5,z6]),(0,[z0,z625,z22,z2,z5,z6]),(0,[z9,z0,z1,z2,z116,z6])]],
   [[(0,[z0,z1,z866,z2,z3,z6])],[(0,[z0,z1,z867,z2,z3,z6]),(0,[z868,z0,z2,z3,z5,z6])],[(0,[z869,z0,z1,z2,z5,z6]),(0,[z0,z1,z870,z3,z5,z6]),(0,[z0,z1,z529,z2,z5,z41])],[(0,[z0,z1,z2,z871,z5,z6]),(0,[z0,z1,z256,z2,z5,z6]),(0,[z295,z1,z369,z3,z5,z6])],[],[(0,[z1,z712,z2,z248,z5,z6]),(0,[z9,z0,z2,z468,z5,z6]),(0,[z0,z438,z1,z3,z186,z5])],[(0,[z0,z1,z2,z872,z5,z6]),(0,[z0,z2,z3,z873,z5,z6]),(0,[z107,z2,z3,z468,z138,z6])],[(0,[z0,z1,z2,z874,z5,z6]),(0,[z0,z875,z1,z2,z3,z5]),(0,[z0,z1,z2,z23,z258,z6])]],
   [[(0,[z145,z1,z175,z23,z5,z6]),(0,[z0,z1,z20,z23,z5,z6]),(0,[z0,z680,z2,z49,z5,z6]),(0,[z0,z1,z2,z446,z5,z6]),(0,[z0,z212,z2,z385,z158,z6])],[(0,[z96,z785,z2,z3,z5,z6]),(0,[z0,z1,z876,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z847]),(0,[z0,z1,z877,z3,z5,z6])],[(0,[z878,z0,z1,z2,z5,z6]),(0,[z0,z184,z1,z2,z673,z5]),(0,[z539,z0,z1,z84,z3,z5]),(0,[z879,z0,z1,z2,z5,z6]),(0,[z577,z0,z1,z2,z5,z491])],[(0,[z0,z1,z880,z3,z5,z6]),(0,[z0,z881,z2,z3,z5,z6]),(0,[z17,z0,z1,z163,z2,z5]),(0,[z0,z1,z2,z3,z882,z6]),(0,[z0,z137,z153,z3,z5,z6]),(0,[z9,z0,z188,z1,z2,z6])],[(0,[z0,z1,z3,z883,z5,z6]),(0,[z0,z1,z3,z884,z5,z6]),(0,[z0,z1,z885,z2,z5,z6]),(0,[z0,z1,z886,z2,z3,z53])],[(0,[z0,z22,z713,z2,z5,z6]),(0,[z0,z1,z84,z3,z5,z178]),(0,[z0,z1,z2,z67,z5,z715]),(0,[z0,z1,z135,z2,z52,z53])],[(0,[z0,z887,z2,z3,z5,z6]),(0,[z0,z1,z3,z225,z5,z6]),(0,[z0,z21,z187,z2,z49,z6]),(0,[z888,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z889,z5,z6]),(0,[z1,z2,z3,z5,z6,z890])]],
   [[(0,[z0,z1,z891,z2,z5,z6]),(0,[z107,z1,z2,z3,z616,z6])],[(0,[z0,z137,z413,z2,z5,z6]),(0,[z10,z1,z2,z3,z5,z786]),(0,[z0,z212,z1,z256,z2,z6]),(0,[z0,z1,z64,z23,z146,z6])],[(0,[z66,z1,z163,z2,z248,z5]),(0,[z0,z2,z3,z5,z892,z6]),(0,[z0,z1,z2,z893,z5,z6]),(0,[z0,z1,z894,z2,z3,z5]),(0,[z0,z1,z2,z895,z5,z6]),(0,[z0,z1,z2,z306,z5,z6]),(0,[z0,z896,z2,z3,z5,z6])],[(0,[z0,z1,z284,z2,z5,z6]),(0,[z0,z1,z2,z897,z5,z6]),(0,[z0,z252,z22,z2,z5,z6]),(0,[z898,z0,z1,z2,z3,z5])],[(0,[z9,z0,z1,z2,z470,z6]),(0,[z63,z0,z1,z346,z6,z263]),(0,[z0,z1,z369,z23,z5,z6])],[(0,[z9,z0,z1,z2,z660,z6]),(0,[z0,z1,z899,z3,z5,z6])],[(0,[z0,z1,z2,z900,z5,z6]),(0,[z9,z0,z1,z2,z200,z6]),(0,[z389,z9,z0,z1,z2,z6]),(0,[z901,z0,z2,z3,z5,z6])],[(0,[z0,z902,z2,z3,z5,z6]),(0,[z0,z1,z903,z2,z5,z6]),(0,[z0,z1,z904,z2,z5,z6]),(0,[z0,z1,z2,z905,z5,z6])]],
   [[(0,[z0,z1,z906,z2,z5,z6]),(0,[z0,z907,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z908,z6]),(0,[z0,z1,z2,z3,z5,z909]),(0,[z0,z1,z910,z2,z5,z6]),(0,[z0,z89,z249,z69,z3,z5]),(0,[z9,z0,z89,z69,z5,z6]),(0,[z9,z0,z1,z84,z5,z178]),(0,[z0,z1,z3,z182,z5,z735]),(0,[z92,z9,z0,z1,z2,z6]),(0,[z911,z0,z1,z2,z5,z6]),(0,[z0,z1,z369,z3,z52,z53])],[(1,[z0,z2,z3,z739,z6]),(0,[z0,z912,z2,z3,z5,z6])],[(0,[z913,z0,z1,z2,z5,z6]),(0,[z9,z0,z220,z1,z2,z6]),(0,[z66,z534,z1,z2,z248,z5]),(0,[z0,z1,z261,z23,z5,z6])],[(0,[z63,z0,z1,z3,z123,z6]),(0,[z0,z1,z914,z2,z5,z6]),(1,[z0,z793,z3,z5,z6]),(0,[z0,z1,z436,z385,z5,z6]),(0,[z0,z1,z64,z3,z6,z767])],[(0,[z0,z1,z2,z915,z5,z6]),(0,[z0,z1,z916,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z917]),(0,[z0,z1,z918,z3,z5,z6]),(0,[z265,z0,z1,z2,z3,z6]),(0,[z9,z0,z1,z266,z5,z6]),(0,[z0,z31,z2,z80,z5,z6]),(0,[z0,z1,z48,z2,z5,z491])],[(0,[z145,z1,z175,z3,z5,z6]),(0,[z0,z1,z20,z3,z5,z6]),(0,[z0,z1,z2,z919,z5,z6]),(0,[z0,z1,z2,z385,z5,z6]),(0,[z0,z1,z2,z3,z6,z767]),(0,[z9,z0,z43,z2,z5,z6])],[(0,[z0,z920,z2,z3,z5,z6]),(0,[z0,z793,z69,z3,z5,z6]),(0,[z0,z1,z921,z2,z3,z5]),(0,[z0,z13,z2,z14,z5,z159]),(0,[z0,z1,z135,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z922]),(0,[z0,z1,z84,z3,z5,z462]),(0,[z923,z0,z1,z2,z3,z6]),(0,[z0,z1,z924,z3,z5,z6])],[(0,[z0,z1,z432,z2,z23,z6]),(0,[z0,z1,z925,z2,z5,z6]),(0,[z0,z793,z2,z3,z5,z6])],[(0,[z0,z1,z2,z341,z5,z6]),(0,[z0,z1,z2,z3,z5,z926]),(0,[z85,z9,z0,z1,z2,z6]),(0,[z9,z0,z1,z807,z5,z6])],[(0,[z0,z1,z22,z163,z2,z5]),(0,[z0,z1,z927,z3,z5,z6])],[(0,[z0,z1,z2,z928,z5,z6]),(0,[z0,z1,z620,z3,z146,z6]),(0,[z0,z1,z2,z3,z739,z6]),(0,[z0,z1,z2,z346,z5,z6])],[(0,[z0,z929,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z930,z6]),(0,[z107,z1,z2,z3,z81,z5]),(0,[z0,z1,z2,z931,z5,z6]),(0,[z0,z1,z48,z2,z5,z669]),(0,[z9,z0,z1,z369,z5,z6]),(1,[z0,z1,z886,z2,z3])],[(0,[z0,z1,z2,z932,z5,z6]),(0,[z68,z0,z436,z3,z5,z6])],[(0,[z933,z0,z1,z2,z5,z6]),(0,[z0,z2,z3,z5,z934,z6]),(0,[z0,z1,z935,z2,z5,z6]),(0,[z0,z13,z2,z3,z5,z707])]],
   [[(0,[z0,z1,z2,z936,z5,z6]),(0,[z937,z1,z2,z3,z5,z6])],[],[(0,[z0,z1,z369,z3,z5,z6]),(0,[z295,z9,z1,z2,z5,z6])],[(0,[z0,z938,z2,z3,z5,z6]),(0,[z0,z1,z939,z2,z5,z6]),(0,[z68,z0,z2,z3,z255,z6]),(0,[z0,z1,z2,z940,z5,z6]),(0,[z941,z1,z2,z3,z5,z6]),(0,[z0,z13,z2,z23,z5,z159]),(0,[z0,z1,z2,z5,z942,z6]),(0,[z0,z1,z2,z23,z5,z863]),(0,[z1,z3,z61,z5,z6,z287])],[(0,[z0,z1,z340,z341,z5,z6]),(0,[z0,z1,z2,z3,z943,z6]),(0,[z0,z1,z2,z3,z944,z6]),(0,[z0,z1,z3,z945,z5,z6]),(0,[z0,z1,z2,z946,z5,z6])],[(0,[z107,z1,z2,z3,z717,z6]),(0,[z0,z1,z23,z225,z5,z6]),(0,[z0,z1,z2,z947,z5,z6])],[],[(0,[z68,z9,z97,z0,z2,z6]),(0,[z1,z722,z136,z3,z5,z6]),(0,[z948,z0,z1,z3,z5,z6]),(0,[z0,z1,z949,z3,z5,z6]),(0,[z0,z1,z131,z886,z2,z3])]],
   [[(0,[z0,z1,z2,z950,z5,z6]),(0,[z0,z1,z261,z3,z5,z6]),(0,[z0,z21,z461,z2,z5,z6]),(0,[z0,z1,z2,z5,z951,z6]),(0,[z0,z1,z886,z2,z3,z6])],[(0,[z0,z1,z2,z3,z952,z6]),(0,[z0,z1,z2,z953,z5,z6]),(0,[z0,z1,z2,z954,z5,z6]),(0,[z68,z35,z9,z0,z2,z6]),(0,[z9,z0,z1,z2,z6,z589])],[(0,[z9,z0,z534,z1,z2,z5]),(0,[z0,z2,z3,z5,z955,z6]),(0,[z0,z956,z2,z3,z5,z6])],[(0,[z68,z0,z340,z3,z5,z6]),(0,[z0,z957,z2,z3,z5,z6]),(0,[z0,z1,z958,z3,z5,z6]),(0,[z0,z413,z1,z2,z81,z5]),(0,[z9,z0,z1,z2,z544,z6]),(0,[z68,z9,z0,z83,z2,z6]),(0,[z0,z1,z886,z2,z3,z5])],[(0,[z959,z0,z1,z2,z3,z6]),(0,[z9,z0,z1,z2,z627,z6]),(0,[z0,z21,z2,z49,z5,z6])],[(0,[z0,z1,z2,z960,z5,z6])],[(0,[z97,z144,z2,z341,z5,z6]),(0,[z0,z1,z2,z3,z5,z961]),(0,[z0,z2,z147,z468,z5,z6]),(0,[z68,z9,z0,z2,z69,z6]),(0,[z29,z265,z0,z1,z2,z6]),(0,[z0,z1,z48,z2,z5,z41])],[(0,[z490,z0,z1,z73,z5,z6])]],
   [[(0,[z785,z1,z2,z3,z5,z6]),(0,[z107,z438,z1,z2,z3,z138]),(0,[z0,z1,z2,z5,z962,z6]),(0,[z963,z0,z1,z2,z5,z6]),(0,[z0,z964,z1,z2,z3,z5]),(0,[z68,z9,z0,z2,z159,z6]),(0,[z0,z1,z84,z386,z3,z5]),(0,[z9,z0,z1,z2,z599,z6])],[(0,[z543,z0,z22,z2,z5,z6]),(0,[z965,z1,z2,z3,z5,z6]),(0,[z0,z1,z966,z2,z5,z6])],[(0,[z0,z153,z438,z1,z3,z5]),(0,[z0,z249,z2,z3,z158,z5]),(0,[z9,z0,z212,z2,z158,z6]),(0,[z0,z1,z2,z967,z5,z6]),(0,[z0,z1,z2,z80,z5,z6]),(0,[z63,z0,z1,z23,z6,z263]),(0,[z0,z1,z84,z23,z5,z178])],[(0,[z0,z1,z968,z3,z5,z6]),(0,[z107,z1,z2,z147,z138,z6]),(0,[z0,z1,z249,z2,z23,z5]),(0,[z122,z0,z2,z5,z607,z6])],[(0,[z0,z1,z2,z969,z5,z6]),(0,[z0,z1,z970,z2,z3,z5]),(0,[z0,z413,z1,z2,z5,z6]),(0,[z0,z971,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z972]),(0,[z0,z1,z973,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z974]),(0,[z0,z1,z975,z3,z5,z6]),(0,[z976,z0,z1,z2,z3,z6]),(0,[z215,z0,z2,z23,z5,z6]),(0,[z0,z1,z369,z460,z5,z6])],[(0,[z977,z0,z1,z3,z5,z6]),(0,[z107,z153,z1,z3,z138,z6]),(0,[z0,z1,z2,z14,z5,z6]),(0,[z0,z1,z2,z978,z5,z6])],[(0,[z979,z0,z1,z2,z3,z6]),(0,[z0,z1,z163,z2,z23,z5]),(0,[z93,z0,z1,z2,z3,z632])]],
   [[(0,[z122,z9,z0,z1,z2,z6]),(0,[z515,z0,z461,z2,z5,z6]),(0,[z0,z1,z334,z2,z23,z6])],[(0,[z0,z1,z980,z2,z5,z6]),(0,[z9,z0,z1,z2,z616,z6]),(0,[z0,z1,z2,z3,z5,z981]),(0,[z0,z1,z2,z982,z5,z6]),(0,[z0,z1,z2,z983,z5,z6]),(0,[z0,z13,z2,z3,z5,z159]),(0,[z130,z205,z1,z2,z5,z6])],[(0,[z0,z1,z984,z2,z5,z6]),(0,[z985,z1,z2,z3,z5,z6]),(0,[z986,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z987,z5,z6])],[(0,[z0,z2,z3,z988,z5,z6]),(0,[z0,z1,z2,z3,z989,z6]),(0,[z0,z436,z3,z158,z5,z6])],[(0,[z0,z340,z3,z158,z5,z6]),(0,[z0,z1,z990,z3,z5,z6]),(0,[z0,z1,z3,z186,z5,z6]),(0,[z0,z1,z2,z991,z5,z6]),(0,[z9,z0,z1,z2,z365,z6]),(0,[z0,z83,z2,z23,z5,z102]),(0,[z721,z0,z1,z148,z5,z6]),(0,[z569,z1,z2,z5,z332,z6])],[(0,[z98,z1,z722,z3,z5,z6]),(0,[z0,z137,z2,z23,z5,z6]),(0,[z9,z0,z1,z2,z5,z992]),(0,[z9,z0,z1,z61,z5,z6])],[(0,[z0,z1,z2,z993,z5,z6]),(0,[z0,z2,z3,z158,z653,z6]),(0,[z0,z83,z1,z261,z3,z5]),(0,[z247,z0,z1,z64,z146,z6]),(0,[z994,z0,z1,z2,z5,z6])],[(0,[z0,z534,z1,z2,z23,z5]),(0,[z0,z1,z2,z3,z995,z5]),(0,[z0,z1,z2,z996,z5,z6]),(0,[z0,z43,z135,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z5,z997,z6]),(0,[z0,z1,z998,z2,z5,z6]),(0,[z9,z0,z1,z261,z5,z6])],[(0,[z0,z1,z3,z999,z5,z6]),(0,[z96,z170,z2,z23,z5,z6]),(0,[z0,z188,z2,z223,z5,z6])],[(0,[z247,z0,z31,z2,z5,z6])],[(0,[z0,z1,z2,z1000,z5,z6]),(0,[z0,z566,z69,z3,z5,z6]),(0,[z0,z1,z3,z1001,z5,z6])],[(0,[z0,z1,z2,z1002,z5,z6]),(0,[z0,z269,z69,z3,z5,z6]),(0,[z683,z0,z1,z2,z23,z6]),(0,[z0,z1,z2,z23,z8,z6]),(0,[z0,z438,z1,z2,z147,z5])],[(0,[z9,z0,z1,z2,z52,z53])],[(0,[z0,z1,z1003,z3,z5,z6]),(0,[z0,z1,z242,z436,z5,z6]),(0,[z0,z1004,z2,z3,z5,z6])],[(0,[z0,z1,z1005,z3,z5,z6])]],
   [[(0,[z35,z9,z0,z11,z5,z6]),(0,[z721,z0,z1,z3,z5,z6]),(0,[z63,z0,z1,z3,z6,z263])],[(0,[z0,z1,z2,z3,z5,z1006])],[(0,[z0,z137,z2,z3,z81,z5]),(0,[z63,z9,z0,z1,z6,z263]),(0,[z0,z1007,z2,z3,z5,z6]),(0,[z0,z1,z48,z2,z5,z715]),(0,[z0,z43,z369,z3,z5,z6])],[(0,[z215,z0,z2,z3,z5,z6]),(0,[z0,z1,z249,z3,z146,z5]),(0,[z0,z204,z1,z2,z67,z5]),(0,[z0,z212,z2,z3,z739,z6])],[(0,[z0,z1,z1008,z3,z5,z6]),(0,[z9,z0,z1,z2,z653,z6]),(0,[z0,z1,z2,z23,z5,z1009])],[(0,[z1010,z0,z1,z3,z5,z6]),(0,[z0,z1011,z2,z3,z5,z6]),(0,[z0,z1,z1012,z3,z5,z6]),(0,[z0,z1,z3,z6,z767,z263])],[(0,[z0,z1,z2,z3,z1013,z5]),(0,[z9,z0,z1,z2,z81,z5]),(0,[z265,z0,z21,z2,z49,z6]),(0,[z0,z1,z2,z23,z36,z6]),(0,[z0,z1,z1014,z2,z5,z6]),(0,[z0,z1,z2,z1015,z5,z6])],[(0,[z0,z1016,z2,z3,z5,z6]),(0,[z0,z1,z48,z2,z19,z5]),(0,[z0,z1,z2,z1017,z5,z6]),(0,[z0,z1,z886,z2,z3,z52])]],
   [[(0,[z0,z1,z1018,z3,z5,z6])],[(0,[z0,z1,z106,z341,z5,z6]),(0,[z0,z785,z2,z3,z5,z6]),(0,[z0,z357,z1,z3,z182,z5]),(0,[z46,z1,z376,z2,z5,z47]),(0,[z0,z89,z69,z3,z5,z6]),(0,[z0,z1019,z1,z2,z5,z6])],[(0,[z9,z0,z1,z340,z5,z6]),(0,[z362,z1,z18,z2,z5,z6]),(0,[z0,z83,z2,z3,z5,z102]),(0,[z0,z1,z2,z23,z5,z1020]),(0,[z2,z3,z5,z427,z6,z287])],[(0,[z0,z137,z2,z3,z5,z6]),(0,[z0,z1,z1021,z2,z5,z6]),(0,[z78,z0,z69,z3,z5,z6]),(0,[z0,z231,z1,z489,z3,z5]),(0,[z0,z13,z125,z2,z5,z159])],[(0,[z0,z2,z3,z158,z24,z6]),(0,[z1022,z0,z1,z2,z5,z6]),(0,[z0,z1023,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z674,z6]),(0,[z1,z2,z3,z5,z6,z1024])],[(0,[z0,z1,z2,z1025,z5,z6]),(0,[z0,z1,z2,z1026,z5,z6]),(0,[z0,z1,z1027,z2,z5,z6])],[(0,[z86,z0,z2,z5,z607,z6])],[(0,[z9,z0,z1,z2,z5,z6]),(0,[z96,z170,z2,z3,z5,z6]),(0,[z10,z0,z1,z376,z2,z5]),(0,[z10,z1,z380,z3,z5,z109]),(0,[z27,z0,z1,z5,z6,z406]),(1,[z0,z1,z3,z6,z767]),(0,[z0,z1,z2,z1028,z5,z6])]],
   [[(0,[z0,z1,z330,z340,z5,z6]),(0,[z0,z1,z106,z330,z5,z6]),(0,[z0,z1,z1029,z2,z5,z6]),(0,[z1030,z1,z2,z3,z5,z6])],[(0,[z0,z1,z1031,z3,z5,z6]),(0,[z9,z265,z0,z1,z2,z6]),(0,[z0,z1,z1032,z3,z5,z6]),(0,[z0,z1,z2,z1033,z5,z6])],[(0,[z0,z1,z2,z1034,z5,z6]),(0,[z0,z1,z1035,z3,z5,z6]),(0,[z1036,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z23,z6]),(1,[z0,z1,z2,z5,z715])],[(0,[z0,z516,z11,z3,z5,z6]),(0,[z0,z1,z23,z186,z5,z6]),(0,[z0,z1,z2,z1037,z5,z6])],[(0,[z0,z1,z1038,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1039]),(0,[z1040,z1,z2,z3,z5,z6]),(0,[z0,z1,z1041,z2,z5,z6]),(0,[z1,z2,z3,z5,z6,z1042]),(0,[z0,z135,z2,z5,z427,z6])],[(0,[z0,z1,z2,z1043,z5,z6]),(0,[z0,z1044,z1,z2,z5,z6]),(0,[z0,z1,z2,z1045,z5,z6]),(0,[z0,z1,z249,z2,z3,z5]),(0,[z295,z1,z2,z23,z5,z6])],[(0,[z0,z1,z3,z81,z186,z5]),(0,[z0,z64,z31,z3,z146,z6])]],
   [[(0,[z0,z1,z2,z3,z1046,z6]),(0,[z0,z1,z3,z1047,z5,z6]),(0,[z68,z0,z1,z256,z2,z6]),(0,[z68,z9,z0,z2,z12,z6]),(0,[z93,z0,z1,z886,z2,z3])],[(0,[z107,z1,z2,z3,z81,z138]),(0,[z0,z438,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z735])],[(0,[z9,z0,z1,z2,z24,z6]),(0,[z0,z1,z2,z3,z1048,z6]),(0,[z9,z98,z1,z136,z5,z6]),(0,[z0,z1,z2,z1049,z5,z6]),(0,[z614,z1,z175,z3,z5,z6]),(0,[z0,z1,z163,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1009]),(0,[z0,z137,z438,z2,z3,z5]),(0,[z0,z1,z2,z3,z1050,z6]),(1,[z0,z1,z2,z6,z729]),(0,[z295,z1,z2,z3,z52,z53])],[(0,[z0,z2,z460,z5,z427,z6])],[(0,[z0,z1,z1051,z3,z5,z6]),(0,[z1052,z0,z1,z2,z5,z6]),(0,[z0,z1053,z1,z2,z5,z6])],[(0,[z0,z2,z3,z81,z468,z5]),(0,[z0,z1,z1054,z3,z5,z6]),(0,[z0,z1,z2,z1055,z5,z6]),(0,[z1,z2,z3,z5,z109,z786]),(0,[z0,z1,z2,z1056,z5,z6])],[(0,[z0,z1,z2,z3,z1057,z6]),(0,[z0,z1058,z1,z2,z5,z6]),(0,[z66,z451,z1,z2,z5,z6]),(0,[z0,z1,z380,z23,z5,z6]),(0,[z0,z1,z28,z293,z5,z6])],[(0,[z0,z1,z1059,z3,z5,z6]),(0,[z97,z403,z2,z3,z5,z6]),(0,[z0,z1,z2,z1060,z5,z6]),(0,[z0,z1,z2,z1061,z5,z6])]],
   [[(0,[z0,z1,z1062,z3,z5,z6]),(0,[z0,z1,z1063,z2,z3,z5]),(0,[z66,z1,z712,z2,z5,z6]),(0,[z0,z1064,z2,z3,z5,z6]),(0,[z0,z1065,z1,z3,z5,z6]),(0,[z0,z620,z2,z3,z158,z6]),(0,[z0,z1,z2,z3,z5,z1020]),(0,[z0,z1,z2,z5,z6,z1066]),(0,[z0,z31,z2,z23,z5,z6])],[(0,[z0,z1,z1067,z2,z5,z6]),(0,[z0,z1,z187,z2,z385,z6]),(0,[z9,z0,z875,z1,z2,z5]),(0,[z0,z1,z2,z1068,z5,z6])],[(0,[z0,z1,z1069,z2,z3,z6]),(0,[z0,z1,z1070,z2,z5,z6]),(0,[z0,z534,z1,z2,z3,z5]),(0,[z9,z0,z438,z1,z2,z5]),(0,[z0,z1,z3,z1071,z5,z6]),(0,[z0,z2,z3,z5,z1072,z6]),(0,[z0,z1073,z2,z3,z5,z6])],[(0,[z0,z1074,z1,z2,z5,z6]),(0,[z0,z1,z1075,z3,z5,z6]),(0,[z96,z2,z3,z5,z526,z6]),(0,[z98,z375,z1,z3,z5,z6]),(0,[z0,z1,z2,z1076,z5,z6]),(0,[z35,z0,z1,z249,z3,z5]),(0,[z9,z0,z231,z1,z182,z5]),(0,[z0,z1,z236,z39,z5,z6])],[(0,[z9,z0,z1,z380,z5,z6]),(0,[z0,z1,z2,z23,z485,z6]),(0,[z9,z0,z1,z2,z76,z6])],[(0,[z1077,z1,z2,z3,z5,z6])],[(0,[z0,z1,z1078,z3,z5,z6])],[(0,[z0,z1,z3,z1079,z5,z6]),(0,[z0,z1,z249,z175,z3,z5]),(0,[z0,z21,z713,z2,z5,z6]),(0,[z86,z265,z0,z1,z2,z6]),(0,[z0,z212,z2,z23,z158,z6])]],
   [[(0,[z0,z1,z1080,z3,z5,z6]),(0,[z145,z9,z1,z175,z5,z6])],[(0,[z0,z1,z1081,z3,z5,z6]),(0,[z0,z1,z2,z1082,z5,z6]),(0,[z0,z1,z2,z309,z5,z6]),(0,[z9,z0,z1,z2,z6,z729])],[(0,[z1083,z0,z1,z2,z5,z6]),(0,[z265,z0,z1,z2,z148,z6]),(0,[z0,z685,z22,z2,z5,z6])],[(1,[z785,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1084]),(0,[z0,z3,z186,z468,z5,z6]),(0,[z0,z177,z1,z2,z23,z5]),(0,[z0,z1,z2,z23,z52,z53])],[(0,[z0,z1,z2,z1085,z5,z6]),(0,[z295,z1,z2,z3,z5,z6]),(0,[z0,z184,z1,z2,z5,z395])],[(0,[z0,z1,z1086,z2,z5,z6]),(0,[z0,z1,z2,z1087,z5,z6]),(0,[z0,z1,z187,z2,z23,z6]),(0,[z0,z1,z2,z1088,z5,z6]),(0,[z0,z1,z2,z1089,z5,z6]),(0,[z1090,z1,z2,z3,z5,z6])],[(0,[z0,z413,z1,z186,z5,z6]),(0,[z10,z1,z2,z3,z5,z109]),(0,[z1091,z1,z2,z3,z5,z6]),(0,[z295,z1,z3,z61,z5,z6])],[(0,[z0,z1092,z2,z3,z5,z6]),(0,[z0,z1,z2,z1093,z5,z6]),(0,[z0,z373,z69,z3,z5,z6]),(0,[z0,z1,z3,z52,z61,z53])]],
   [[(0,[z201,z1,z2,z248,z5,z6]),(0,[z0,z1,z2,z1094,z5,z6]),(0,[z0,z1,z2,z5,z1095,z6]),(0,[z647,z0,z1,z2,z23,z6]),(0,[z0,z1096,z2,z3,z5,z6]),(0,[z0,z1097,z2,z3,z5,z6])],[(0,[z0,z1,z106,z23,z5,z6]),(0,[z0,z1098,z1,z2,z5,z6]),(0,[z0,z1,z249,z136,z3,z5]),(0,[z0,z1,z2,z5,z6,z729]),(0,[z0,z1,z1099,z3,z5,z6]),(0,[z1,z2,z3,z52,z287,z53])],[(0,[z0,z1100,z1,z2,z5,z6]),(0,[z0,z1,z266,z385,z5,z6]),(0,[z9,z0,z1,z2,z5,z791])],[(0,[z0,z1,z2,z3,z5,z1101]),(0,[z0,z1,z2,z1102,z5,z6]),(0,[z9,z0,z370,z1,z2,z6]),(0,[z0,z1,z842,z2,z23,z5])],[(0,[z0,z1,z380,z3,z5,z6]),(0,[z0,z1,z722,z3,z5,z6]),(0,[z1,z175,z722,z3,z5,z6]),(0,[z1,z2,z3,z717,z138,z6]),(0,[z0,z1,z2,z23,z81,z5]),(0,[z303,z0,z1,z293,z5,z6]),(0,[z0,z1,z2,z6,z729,z267])],[(0,[z0,z132,z2,z49,z5,z6]),(0,[z9,z0,z13,z2,z5,z159]),(0,[z0,z1,z2,z1103,z5,z6]),(0,[z0,z231,z1,z3,z5,z735])],[(0,[z0,z1,z3,z146,z650,z6]),(0,[z0,z1,z2,z1104,z5,z6]),(0,[z0,z1,z2,z1105,z5,z6]),(0,[z0,z89,z69,z23,z5,z6]),(0,[z0,z31,z2,z3,z5,z6]),(1,[z0,z713,z2,z5,z6])],[(0,[z0,z1,z2,z1106,z5,z6]),(0,[z0,z1107,z1,z2,z5,z6]),(0,[z17,z1,z2,z5,z332,z6]),(0,[z46,z1,z2,z3,z5,z189])]],
   [[(0,[z1108,z1,z2,z3,z5,z6]),(0,[z0,z43,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z629,z6])],[(0,[z0,z1,z2,z3,z5,z992]),(0,[z29,z721,z0,z1,z5,z6]),(0,[z215,z9,z0,z2,z5,z6])],[(0,[z0,z1,z1109,z2,z5,z6]),(0,[z0,z1,z436,z23,z5,z6]),(0,[z0,z212,z436,z3,z158,z6]),(0,[z63,z0,z31,z3,z5,z6]),(0,[z9,z0,z819,z2,z5,z6])],[(0,[z0,z89,z1,z249,z3,z5])],[(0,[z0,z153,z1,z23,z5,z6]),(0,[z68,z9,z0,z1,z2,z6])],[(0,[z0,z1,z2,z23,z5,z6]),(0,[z0,z212,z2,z3,z158,z6]),(0,[z0,z2,z3,z5,z1110,z6])],[(0,[z0,z1,z2,z3,z5,z1111]),(0,[z0,z1112,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z372,z6]),(0,[z0,z276,z1,z84,z3,z5]),(0,[z0,z1,z3,z5,z735,z6]),(0,[z0,z1,z2,z363,z5,z77])],[(0,[z46,z1,z2,z3,z5,z786]),(0,[z0,z2,z3,z52,z427,z53]),(0,[z295,z1,z2,z460,z5,z6])]],
   [[(0,[z239,z1,z136,z3,z5,z6]),(0,[z145,z1,z3,z5,z339,z6]),(0,[z0,z1113,z2,z3,z5,z6]),(0,[z898,z9,z0,z1,z2,z5]),(0,[z0,z1,z460,z61,z5,z6])],[(0,[z0,z1114,z1,z2,z3,z5]),(0,[z0,z1,z713,z2,z5,z6]),(0,[z0,z1,z2,z3,z1115,z6]),(0,[z0,z1,z2,z1116,z5,z6]),(0,[z671,z0,z1,z48,z2,z5]),(0,[z0,z1,z2,z3,z52,z53]),(0,[z295,z1,z2,z3,z52,z5])],[(0,[z265,z0,z21,z1,z2,z6]),(0,[z68,z0,z256,z2,z12,z6]),(0,[z0,z1,z38,z2,z23,z6])],[(0,[z0,z1,z2,z3,z5,z1117]),(0,[z0,z1,z1118,z2,z5,z6]),(0,[z0,z1,z2,z1119,z5,z6])],[(0,[z0,z246,z2,z49,z5,z6]),(0,[z0,z2,z3,z5,z739,z6]),(0,[z0,z83,z2,z3,z5,z707]),(0,[z0,z1,z2,z3,z1120,z6]),(0,[z29,z0,z1,z73,z5,z6]),(0,[z215,z0,z64,z3,z146,z6])],[(0,[z0,z1,z1121,z3,z5,z6]),(0,[z107,z413,z1,z2,z138,z6]),(0,[z0,z1,z3,z146,z6,z767])],[],[(0,[z0,z1,z106,z3,z5,z6]),(0,[z0,z1,z340,z23,z5,z6]),(0,[z1122,z0,z1,z2,z5,z6]),(0,[z265,z0,z1,z18,z2,z6]),(0,[z0,z1123,z2,z3,z5,z6]),(0,[z122,z265,z0,z1,z2,z6]),(0,[z68,z0,z2,z446,z12,z6])]],
   [[(0,[z0,z1,z1124,z3,z5,z6]),(0,[z9,z0,z153,z1,z5,z6])],[(0,[z0,z1,z2,z1125,z5,z6]),(0,[z1126,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z1127,z5,z6]),(0,[z0,z1,z1128,z2,z5,z6]),(0,[z9,z0,z1,z2,z385,z6]),(0,[z27,z29,z0,z1,z5,z6]),(0,[z0,z1129,z2,z3,z5,z6])],[(0,[z0,z1,z1130,z3,z5,z6]),(0,[z145,z1,z722,z3,z5,z6]),(0,[z0,z1,z2,z3,z81,z5]),(0,[z0,z137,z2,z147,z5,z6])],[(0,[z170,z785,z2,z3,z5,z6]),(0,[z0,z1,z1131,z3,z5,z6]),(0,[z1132,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z1133,z5,z6]),(0,[z93,z0,z1,z131,z2,z3]),(0,[z0,z1,z369,z135,z5,z6])],[(0,[z9,z0,z1,z2,z6,z419]),(0,[z0,z1,z2,z1134,z5,z6]),(0,[z0,z1,z2,z1135,z5,z6]),(0,[z0,z1,z1136,z3,z5,z6]),(0,[z0,z83,z601,z2,z3,z5]),(0,[z295,z2,z3,z5,z427,z6])],[(0,[z0,z1,z2,z3,z1137,z6]),(0,[z0,z1,z712,z2,z5,z6]),(0,[z107,z1,z3,z186,z138,z6]),(0,[z0,z1,z2,z1138,z5,z6])],[(0,[z0,z1,z1139,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1140])],[(0,[z0,z1,z2,z147,z5,z6]),(0,[z0,z413,z2,z468,z5,z6]),(0,[z0,z11,z793,z3,z5,z6]),(0,[z0,z1,z1141,z3,z5,z6]),(0,[z9,z0,z957,z2,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 538) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 538).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1073).take 116) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1189)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [538, 535, 116] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 130).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 130).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [130, 126] = true :=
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

end PEqualNP.Outside.L_meta_84881

theorem PEqualNP.Outside.L_meta_84881 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132424 * 2 ^ 32 + 3938502656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3938502656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84881.solve