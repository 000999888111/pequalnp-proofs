import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93376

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
  Nat.testBit (3900735616 * 2 ^ 32 + 2281734144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x24222007bbb76eea#64 ++ 0x912111003dddbb77#64 ++ 0xefefde0fffffffff#64 ++ 0x7f7f7ef07fffffff#64 : BitVec 256),
   (0x121112f05ddbb766#64 ++ 0x4890889782eeddbb#64 ++ 0xf7ffeff07fffffff#64 ++ 0xbfbfff7f83ffffff#64 : BitVec 256),
   (0x8e888b7b86ede1a1#64 ++ 0xc474445bdc376f0d#64 ++ 0xfb76f7ff87ffe1fb#64 ++ 0xdfdbb7bffc3fff0f#64 : BitVec 256),
   (0x818787bde870dbc0#64 ++ 0x3c0c3c3def4386de#64 ++ 0x7dfbfbfff870ffef#64 ++ 0xebefdfdfffc387ff#64 : BitVec 256),
   (0x7f807ddef780fc00#64 ++ 0x03fc03eef7bc07e0#64 ++ 0x3ebb7bffff80fe0d#64 ++ 0xf1f5dbdffffc07f0#64 : BitVec 256),
   (0x007fffef7f7e0000#64 ++ 0x0003ffff7bfbf000#64 ++ 0xbf3c7fffffff0011#64 ++ 0xfdf9e3fffffff800#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000787ad68700000 0x00003c3d6b438000 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z1 : W := mkw 0x00088b6b066c0000 0x0000445b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z2 : W := mkw 0x121112f05ddbb766 0x4890889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z3 : W := mkw 0x24222007bbb76eea 0x912111003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z4 : W := mkw 0x7f807ddef780fc00 0x03fc03eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z5 : W := mkw 0x818787bde870dbc0 0x3c0c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z6 : W := mkw 0x8e888b7b86ede1a1 0xc474445bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z7 : W := mkw 0x007fffef7f7e0000 0x0003ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z8 : W := mkw 0x7e007dce77802400 0x03f003ee73bc0120 0x3e387bffff800001 0xf1f1c3dffffc0000

def z9 : W := mkw 0x00110220085b0366 0x480088110042d81b 0xc1448400007f01f2 0x0e0a24200003f80f

def z10 : W := mkw 0x00787842170e0000 0x0003c3c210b87000 0x82040400078f0010 0x14102020003c7800

def z11 : W := mkw 0x242020021387242a 0x81210100109c3921 0x82040400078f0010 0x14102020003c7800

def z12 : W := mkw 0x0077748479120000 0x0003bba423c89000 0x0408080078000000 0x2020404003c00000

def z13 : W := mkw 0x80278221087703ea 0xbc013c110843b81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z14 : W := mkw 0xa5a7a7bffbf7ffea 0xbd2d3d3dffdfbfff 0xffffffffffffffff 0xffffffffffffffff

def z15 : W := mkw 0x001112e05d5a0000 0x0000889702ead000 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z16 : W := mkw 0x120000100081b766 0x4890000080040dbb 0x40c380000000ffee 0x02061c00000007ff

def z17 : W := mkw 0x818000108000dbc0 0x3c0c0000840006de 0x40c380000000ffee 0x02061c00000007ff

def z18 : W := mkw 0x8e8000108081e1a1 0xc474000084040f0d 0x404280000000e1ea 0x020214000000070f

def z19 : W := mkw 0xff807ddef781fda1 0xc7fc03eef7bc0fed 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z20 : W := mkw 0x7f917ffef7c8fd04 0x4bfc8bfff7be47e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z21 : W := mkw 0x6d806d0ea2004800 0x036c036875100240 0x0800100f80000000 0x404000807c000000

def z22 : W := mkw 0x2580259ef380fc00 0x012c012cf79c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z23 : W := mkw 0xb7b7b7ffffffffee 0xfdbdbdbfffffffff 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x24222007a2244888 0x912111003d112244 0x0800100f80000000 0x404000807c000000

def z25 : W := mkw 0x80078221087003c0 0x3c003c110843801e 0x41408000007001e2 0x0a0a04000003800f

def z26 : W := mkw 0x1011108059121646 0x0880888402c890b2 0x0489080078001e04 0x2024484003c000f0

def z27 : W := mkw 0x808083398060c180 0x04040419cc03060c 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z28 : W := mkw 0x8edddffbc6ede1a1 0xc476eeffde376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z29 : W := mkw 0x9e889bfbd7edf5a1 0xc4f444dfdebf6fad 0xffffffffffffffff 0xffffffffffffffff

def z30 : W := mkw 0x00117fee7f5a0000 0x00008bff73fad000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z31 : W := mkw 0x006eef6f266c0000 0x0003777b79336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z32 : W := mkw 0x0400000382a560a0 0x802000001c152b05 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z33 : W := mkw 0x0007000008100240 0x3800380000408012 0x0000000000000000 0x0000000000000000

def z34 : W := mkw 0x2400000080816eea 0x9120000004040b77 0x40c380000000ffee 0x02061c00000007ff

def z35 : W := mkw 0x0000000019932662 0x0000000000cc9933 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z36 : W := mkw 0x138015dcf580fc00 0x009c00aee7ac07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z37 : W := mkw 0x919797bdf972dfc6 0x3c8cbcbdefcb96fe 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z38 : W := mkw 0x25a2259ffbb7feea 0x912d112cffddbff7 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x7fa07ddef787fc2a 0x83fd03eef7bc3fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z40 : W := mkw 0x80088221006d01a1 0xc40044110803680d 0xc1448400007f01f2 0x0e0a24200003f80f

def z41 : W := mkw 0x929193f9ddfbf7e6 0x4c948c9fceefdfbf 0xffffffffffffffff 0xffffffffffffffff

def z42 : W := mkw 0x12787842178f2426 0x4093c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z43 : W := mkw 0x00088221006c0000 0x0000441108036000 0x81040400007f0010 0x0c0820200003f800

def z44 : W := mkw 0x12101040158b2426 0x4090808200ac5921 0x82040400078f0010 0x14102020003c7800

def z45 : W := mkw 0x8186850da0204880 0x340c34286d010244 0x0800100f80000000 0x404000807c000000

def z46 : W := mkw 0x9e999bfbdffff7e7 0xccf4ccdfdeffffbf 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x7ffffffffffefc00 0x03fffffffffff7e0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z48 : W := mkw 0x0001008048101240 0x0800080402408092 0x0489080078001e04 0x2024484003c000f0

def z49 : W := mkw 0x2022200439120e4a 0x1101110021c89072 0x0489080078001e04 0x2024484003c000f0

def z50 : W := mkw 0x2022200439932e6a 0x1101110021cc9973 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z51 : W := mkw 0x360000108081ffee 0xd9b0000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z52 : W := mkw 0x363332f7ffffffee 0xd9b19997bfffffff 0xffffffffffffffff 0xffffffffffffffff

def z53 : W := mkw 0x5b915ff844489104 0x4adc8affc2224488 0x101021f000000000 0x8080810f80000000

def z54 : W := mkw 0x7f917ffeffdbff66 0x4bfc8bfff7fedffb 0xffffffffffffffff 0xffffffffffffffff

def z55 : W := mkw 0xa5a6a50fa2244888 0xb52d35287d112244 0x0800100f80000000 0x404000807c000000

def z56 : W := mkw 0x0f800ddee680f800 0x007c006ef73407c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z57 : W := mkw 0x8f8f8fffeefdfbe1 0xfc7c7c7fff77efdf 0xffffffffffffffff 0xffffffffffffffff

def z58 : W := mkw 0x8e80095a8681e1a1 0xc474004ad4340f0d 0x7a72f3ff8780e1eb 0xd3d3979ffc3c070f

def z59 : W := mkw 0x80178221087b03e6 0x7c00bc110843d81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z60 : W := mkw 0x939797fdfdfbffe6 0x7c9cbcbfefefdfff 0xffffffffffffffff 0xffffffffffffffff

def z61 : W := mkw 0x8f8000108081fbe1 0xfc7c000084040fdf 0x40c380000000ffee 0x02061c00000007ff

def z62 : W := mkw 0x00020005a8304ac0 0x100010002d418256 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z63 : W := mkw 0x000f8fef6e7c0000 0x00007c7f7b73e000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z64 : W := mkw 0xff807ddef780ffc0 0x3ffc03eef7bc07fe 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z65 : W := mkw 0x00220001083702ea 0x900110000841b817 0xc1448400007f01f2 0x0e0a24200003f80f

def z66 : W := mkw 0x0180059ce000d800 0x000c002ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z67 : W := mkw 0x7e00784217802400 0x03f003c210bc0120 0x0200000007800000 0x10100000003c0000

def z68 : W := mkw 0x36303042178f242e 0xc1b1818210bc7921 0x82040400078f0010 0x14102020003c7800

def z69 : W := mkw 0x8186850da8304ac0 0x340c34286d418256 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z70 : W := mkw 0x04020007aab56ae0 0x902010003d55ab57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z71 : W := mkw 0x000102b048509340 0x080008158242849a 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z72 : W := mkw 0x802a8221087f03eb 0xd40154110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z73 : W := mkw 0xaeaaab7fbfffefeb 0xd575555bfdffff7f 0xffffffffffffffff 0xffffffffffffffff

def z74 : W := mkw 0xed88ed0fa2244881 0x876c47687d112244 0x0800100f80000000 0x404000807c000000

def z75 : W := mkw 0x00777dce7f120000 0x0003bbee73f89000 0x3e387bffff800001 0xf1f1c3dffffc0000

def z76 : W := mkw 0x0e00000000812021 0xc070000000040901 0x0000000000000000 0x0000000000000000

def z77 : W := mkw 0x360030d6f780fc00 0x01b00186b7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z78 : W := mkw 0x24002007b3a56ca0 0x812001003d9d2b65 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z79 : W := mkw 0x0000000080004ac0 0x1000000004000256 0x40c380000000ffee 0x02061c00000007ff

def z80 : W := mkw 0x8ceeed0fa2244081 0x846777687d112204 0x0800100f80000000 0x404000807c000000

def z81 : W := mkw 0x1200027004c9b766 0x4890001380264dbb 0xf3f7e7f007ffffff 0x9f9fbf3f803fffff

def z82 : W := mkw 0x121110d05d92b646 0x0890888682ec95b2 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z83 : W := mkw 0x2e80295eb780ec00 0x0174014af5bc0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z84 : W := mkw 0x0e80095a8680e000 0x0074004ad4340700 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z85 : W := mkw 0x24002006b3806c00 0x01200100359c0360 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z86 : W := mkw 0x323332f47ddbbf6e 0x59919997a3eeddfb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z87 : W := mkw 0x9a999bf85ddbb767 0x4cd4ccdfc2eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z88 : W := mkw 0x005dffee77480000 0x0002efff73ba4000 0x3e387bffff800001 0xf1f1c3dffffc0000

def z89 : W := mkw 0x0e080842068d2021 0xc070404210346901 0x82040400078f0010 0x14102020003c7800

def z90 : W := mkw 0x0107048468101a40 0x38083824234080d2 0x0489080078001e04 0x2024484003c000f0

def z91 : W := mkw 0x005ddfe844480000 0x0002eeff42224000 0x101021f000000000 0x8080810f80000000

def z92 : W := mkw 0x818587b840409100 0x2c0c2c3dc2020488 0x101021f000000000 0x8080810f80000000

def z93 : W := mkw 0x361112f0dddbffee 0xd9b0889786eedfff 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z94 : W := mkw 0x01807ddef700d800 0x000c03eef7b806c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z95 : W := mkw 0x8005822000400100 0x2c002c1100020008 0x0000000000000000 0x0000000000000000

def z96 : W := mkw 0x7e117af25fdbb766 0x4bf08bd792feddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z97 : W := mkw 0x00007dce77000000 0x000003ee73b80000 0x3e387bffff800001 0xf1f1c3dffffc0000

def z98 : W := mkw 0x0200027004c9a120 0x4010001380264d09 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z99 : W := mkw 0x7100748471001c00 0x038803a4238800e0 0x0489080078001e04 0x2024484003c000f0

def z100 : W := mkw 0xdf88dffbc6edf1a1 0xc6fc46ffde376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z101 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z102 : W := mkw 0x8a888b7804488101 0x4454445bc0224408 0x101021f000000000 0x8080810f80000000

def z103 : W := mkw 0x8e88894b86ad60a1 0xc474444a5c356b05 0x8a04140f878f0010 0x545020a07c3c7800

def z104 : W := mkw 0x24787842178f242a 0x8123c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z105 : W := mkw 0x121112f044489104 0x4890889782224488 0x101021f000000000 0x8080810f80000000

def z106 : W := mkw 0x8c88890b82244081 0x846444485c112204 0x0800100f80000000 0x404000807c000000

def z107 : W := mkw 0x0a08084004080001 0x4050404200204000 0x0000000000000000 0x0000000000000000

def z108 : W := mkw 0x006eed0f22240000 0x0003776879112000 0x0800100f80000000 0x404000807c000000

def z109 : W := mkw 0x7fddfffef7c8fc00 0x03feeffff7be47e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z110 : W := mkw 0x81ffffffff7edbc0 0x3c0ffffffffbf6de 0xffffffffffffffff 0xffffffffffffffff

def z111 : W := mkw 0x807f8221087e03c0 0x3c03fc110843f01e 0xc1448400007f01f2 0x0e0a24200003f80f

def z112 : W := mkw 0x6d806d9ee200d800 0x036c036cf71006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z113 : W := mkw 0x000010c055000000 0x0000008602a80000 0x36386bf07f800001 0xb1b1c35f83fc0000

def z114 : W := mkw 0x24202006b3876c2a 0x81210100359c3b61 0xaeaf5e0fff8ffe1d 0x75757af07ffc7ff0

def z115 : W := mkw 0x010787ad68701a40 0x38083c3d6b4380d2 0x3db97bfff8701e05 0xe9edcbdfffc380f0

def z116 : W := mkw 0x8d8f8fbfea74dbc1 0xbc6c7c7dff53a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z117 : W := mkw 0x0182059de830dac0 0x100c102cef4186d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z118 : W := mkw 0x7fa27ddfffb7feea 0x93fd13eefffdbff7 0xffffffffffffffff 0xffffffffffffffff

def z119 : W := mkw 0x2127248479121e4a 0x3909392423c890f2 0x0489080078001e04 0x2024484003c000f0

def z120 : W := mkw 0x80088b6b066d01a1 0xc400445b5833680d 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z121 : W := mkw 0x12199bfb5fffb766 0x4890ccdfdafffdbb 0xffffffffffffffff 0xffffffffffffffff

def z122 : W := mkw 0x047fffefffff60a0 0x8023ffff7ffffb05 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z123 : W := mkw 0x00222007bb364ac0 0x100111003dd9b256 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z124 : W := mkw 0x001112e05ddb2662 0x0000889702eed933 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z125 : W := mkw 0x8eff8b7b8effe1a1 0xc477fc5bdc77ff0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z126 : W := mkw 0x007f8221087e0000 0x0003fc110843f000 0x81040400007f0010 0x0c0820200003f800

def z127 : W := mkw 0x2400200213802400 0x01200100109c0120 0x0200000007800000 0x10100000003c0000

def z128 : W := mkw 0x81eeed0fa2244880 0x340f77687d112244 0x0800100f80000000 0x404000807c000000

def z129 : W := mkw 0x939597f85ddbb766 0x6c9cacbfc2eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z130 : W := mkw 0x6f806d5ea680e800 0x037c036af5340740 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z131 : W := mkw 0x002220073b360000 0x0001110039d9b000 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z132 : W := mkw 0x0000094a06000000 0x0000004a50300000 0x3a3073ff87800001 0xd1d1839ffc3c0000

def z133 : W := mkw 0x121112f05ddab400 0x0090889782eed5a0 0xb7bf6ff07ffffe1d 0xbdbdfb7f83fffff0

def z134 : W := mkw 0x7f8000108080fc00 0x03fc0000840407e0 0x008300000000fe0c 0x00041800000007f0

def z135 : W := mkw 0x8e998b7b8effe3e7 0xcc74cc5bdc77ff1f 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z136 : W := mkw 0x12117ffe7fdbb766 0x48908bfff3feddbb 0xffffffffffffffff 0xffffffffffffffff

def z137 : W := mkw 0x125ddff844489104 0x4892eeffc2224488 0x101021f000000000 0x8080810f80000000

def z138 : W := mkw 0x127fffff7fffb766 0x4893fffffbfffdbb 0xffffffffffffffff 0xffffffffffffffff

def z139 : W := mkw 0x8082833da870cbc0 0x14041419ed43865e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z140 : W := mkw 0x007f87ad687e0000 0x0003fc3d6b43f000 0xbd3c7ffff87f0011 0xede9e3ffffc3f800

def z141 : W := mkw 0x121112f044c9b766 0x4890889782264dbb 0x50d3a1f00000ffee 0x82869d0f800007ff

def z142 : W := mkw 0x0000000011832422 0x00000000008c1921 0x82040400078f0010 0x14102020003c7800

def z143 : W := mkw 0x242322b7fbf7ffea 0x99211915bfdfbfff 0xffffffffffffffff 0xffffffffffffffff

def z144 : W := mkw 0xa1a7a7bdf972dfca 0x3d0d3d3defcb96fe 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z145 : W := mkw 0x7ff77ddeff92fc00 0x03ffbbeef7fc97e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z146 : W := mkw 0x5b805dd844009000 0x02dc02eec2200480 0x101021f000000000 0x8080810f80000000

def z147 : W := mkw 0x7f807ddff7a5fca0 0x83fc03eeffbd2fe5 0xffffffffffffffff 0xffffffffffffffff

def z148 : W := mkw 0x005ddfeb466c0000 0x0002eeff5a336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z149 : W := mkw 0xff88fffff7edfda1 0xc7fc47ffffbf6fed 0xffffffffffffffff 0xffffffffffffffff

def z150 : W := mkw 0x7f887ddef78dfc21 0xc3fc43eef7bc6fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z151 : W := mkw 0x120000100080b400 0x00900000800405a0 0x008300000000fe0c 0x00041800000007f0

def z152 : W := mkw 0x7000700011000400 0x0380038000880020 0x0000000000000000 0x0000000000000000

def z153 : W := mkw 0x007f8221087f0366 0x4803fc110843f81b 0xc1448400007f01f2 0x0e0a24200003f80f

def z154 : W := mkw 0x80198221087f03e7 0xcc00cc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z155 : W := mkw 0x8f8787bde8f1fbe1 0xfc7c3c3def478fdf 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z156 : W := mkw 0x000302b5e870dbc0 0x18001815af4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z157 : W := mkw 0x8a888b798468c181 0x4454445bcc23460c 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z158 : W := mkw 0x005fdfed6c780000 0x0002feff6b63c000 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z159 : W := mkw 0x0006850d20200000 0x0000342869010000 0x0800100f80000000 0x404000807c000000

def z160 : W := mkw 0x247fffefffff6eea 0x9123ffff7ffffb77 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x00005dc844000000 0x000002ee42200000 0x101021f000000000 0x8080810f80000000

def z162 : W := mkw 0x8280837984e9e1a0 0x4414041bcc274f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z163 : W := mkw 0x202020001102040a 0x0101010000881020 0x0000000000000000 0x0000000000000000

def z164 : W := mkw 0x02088b7b06eda120 0x4010445bd8376d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z165 : W := mkw 0x00100000000b0026 0x4000800000005801 0x80040400000f0010 0x0400202000007800

def z166 : W := mkw 0x0180050ca0004800 0x000c002865000240 0x0800100f80000000 0x404000807c000000

def z167 : W := mkw 0x75007486f3807c00 0x03a803a4379c03e0 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z168 : W := mkw 0x018000108000d800 0x000c0000840006c0 0x008300000000fe0c 0x00041800000007f0

def z169 : W := mkw 0x8effffffffffe1a1 0xc477ffffffffff0d 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z170 : W := mkw 0x017fffef7f7e1a40 0x380bffff7bfbf0d2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z171 : W := mkw 0x0e8000108080e000 0x0074000084040700 0x000200000000e008 0x0000100000000700

def z172 : W := mkw 0x8e888b7b866cc181 0xc474445bdc33660c 0x181031ff80000000 0xc0c0818ffc000000

def z173 : W := mkw 0x120010d05580b400 0x0090008682ac05a0 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z174 : W := mkw 0x101112e05d5a1646 0x0880889702ead0b2 0xb7bd6ff07fff1e15 0xbdbdeb7f83fff8f0

def z175 : W := mkw 0x0002000428100a40 0x1000100021408052 0x0489080078001e04 0x2024484003c000f0

def z176 : W := mkw 0x0011000008120246 0x0800880000409012 0x0000000000000000 0x0000000000000000

def z177 : W := mkw 0x7f9112f0dddbff66 0x4bfc889786eedffb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z178 : W := mkw 0x1117148479121e46 0x3888b8a423c890f2 0x0489080078001e04 0x2024484003c000f0

def z179 : W := mkw 0x207fffef7f7e0e4a 0x1103ffff7bfbf072 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z180 : W := mkw 0x003332e77f7e0000 0x000199973bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z181 : W := mkw 0x121112f04c589344 0x489088978262c49a 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z182 : W := mkw 0x8eeeef7fa6ede1a1 0xc477777bfd376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z183 : W := mkw 0x040000039bb766e2 0x802000001cddbb37 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z184 : W := mkw 0x818787bd68709100 0x2c0c3c3deb438488 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z185 : W := mkw 0x81ffffefff7e4880 0x340fffff7ffbf244 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z186 : W := mkw 0x0000000000812662 0x0000000000040933 0x40c380000000ffee 0x02061c00000007ff

def z187 : W := mkw 0x1000000000001646 0x08800000000000b2 0x0081000000001e04 0x00040800000000f0

def z188 : W := mkw 0x2ea2295fbfb7eeea 0x9175114afdfdbf77 0xffffffffffffffff 0xffffffffffffffff

def z189 : W := mkw 0x7f917ffeffdafc00 0x03fc8bfff7fed7e0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z190 : W := mkw 0x000787bd68709340 0x08003c3deb43849a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z191 : W := mkw 0x7f802016b380fc00 0x03fc0100b59c07e0 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z192 : W := mkw 0x007fffff7f7e9340 0x0803fffffbfbf49a 0xffffffffffffffff 0xffffffffffffffff

def z193 : W := mkw 0xff87fffffff0ffc0 0x3ffc3fffffff87fe 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z194 : W := mkw 0x8c80000080004081 0x8464000004000204 0x0000000000000000 0x0000000000000000

def z195 : W := mkw 0x00780000000e0000 0x0003c00000007000 0x80040400000f0010 0x0400202000007800

def z196 : W := mkw 0x81dddff844489100 0x2c0eeeffc2224488 0x101021f000000000 0x8080810f80000000

def z197 : W := mkw 0x6100640420000800 0x0308032021000040 0x0000000000000000 0x0000000000000000

def z198 : W := mkw 0x6deeed0fa2244800 0x036f77687d112240 0x0800100f80000000 0x404000807c000000

def z199 : W := mkw 0x0000000180204080 0x000000000c010204 0x6962d20f8070e1eb 0x4b4b16907c03870f

def z200 : W := mkw 0xff88fddff7a4fc81 0x87fc47eeffbd27e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z201 : W := mkw 0x00330221087f03ee 0xd80198110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z202 : W := mkw 0x00227dcf7f360000 0x000113ee7bf9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z203 : W := mkw 0x818087bde060d980 0x040c043def0306cc 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z204 : W := mkw 0x7e80795a9780e400 0x03f403cad4bc0720 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z205 : W := mkw 0x8eaa8b7b8effe3eb 0xd475545bdc77ff1f 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z206 : W := mkw 0x8180000080004880 0x340c000004000244 0x0000000000000000 0x0000000000000000

def z207 : W := mkw 0x127f92f15dffb766 0x4893fc978aeffdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z208 : W := mkw 0x8a80001000008101 0x4454000080000408 0x0000000000000000 0x0000000000000000

def z209 : W := mkw 0x9e8000108081f7e7 0xccf4000084040fbf 0x40c380000000ffee 0x02061c00000007ff

def z210 : W := mkw 0x7f807dda5780b400 0x03fc03eed2bc05a0 0x121021f007800000 0x9090810f803c0000

def z211 : W := mkw 0x246eed0fa2244888 0x912377687d112244 0x0800100f80000000 0x404000807c000000

def z212 : W := mkw 0x000102b059d3b762 0x0800081582ce9dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z213 : W := mkw 0x5b805ddce400d800 0x02dc02eee72006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z214 : W := mkw 0x246eed0fbbb76eea 0x912377687dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z215 : W := mkw 0x0058584004080000 0x0002c2c200204000 0x0000000000000000 0x0000000000000000

def z216 : W := mkw 0xa587a7bffbf0ffc0 0x3d2c3d3dffdf87fe 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z217 : W := mkw 0x0400000282806000 0x0020000014140300 0x2a22520f8780e009 0x515112907c3c0700

def z218 : W := mkw 0x001112f05d5a9340 0x0800889782ead49a 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z219 : W := mkw 0x107fffef7f7e1646 0x0883ffff7bfbf0b2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z220 : W := mkw 0x8480833b82e5e1a0 0x84240419dc172f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z221 : W := mkw 0x818102b0c850dbc0 0x3c0c0815864286de 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z222 : W := mkw 0x8e80001382a5e1a1 0xc47400009c152f0d 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z223 : W := mkw 0x7f8000108081feea 0x93fc000084040ff7 0x40c380000000ffee 0x02061c00000007ff

def z224 : W := mkw 0x0e80095b86a5e0a0 0x8074004adc352f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z225 : W := mkw 0x81a787bde877dbea 0xbc0d3c3def43bedf 0xfdfffffff87fffff 0xefefffffffc3ffff

def z226 : W := mkw 0x24022007bbb06ec0 0x112011003ddd8376 0x6febda0ffff0ffef 0x7b7f5ed07fff87ff

def z227 : W := mkw 0x002220073bb72662 0x0001110039ddb933 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z228 : W := mkw 0x127776f47ddbb766 0x4893bbb7a3eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z229 : W := mkw 0x8f8e8f7fa6ede9a1 0xf47c747bfd376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z230 : W := mkw 0x8e999bfbdfffe1a1 0xc474ccdfdeffff0d 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z231 : W := mkw 0x2400000382a56eea 0x912000001c152b77 0xebe7d60f87ffffff 0x5f5f3eb07c3fffff

def z232 : W := mkw 0x807f8221087f01a1 0xc403fc110843f80d 0xc1448400007f01f2 0x0e0a24200003f80f

def z233 : W := mkw 0x8008800100240081 0x8400440008012004 0x0000000000000000 0x0000000000000000

def z234 : W := mkw 0x7f907ddef78bfc26 0x43fc83eef7bc5fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z235 : W := mkw 0x1e181842178f2427 0xc0f0c0c210bc7921 0x82040400078f0010 0x14102020003c7800

def z236 : W := mkw 0x8a888b79046d81a1 0xc454445bc8236c0d 0xd154a5f0007f01f2 0x8e8aa52f8003f80f

def z237 : W := mkw 0x6da26d0fa2244888 0x936d13687d112244 0x0800100f80000000 0x404000807c000000

def z238 : W := mkw 0x007f8b6b0e7e0000 0x0003fc5b5873f000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z239 : W := mkw 0x0008890b02240000 0x0000444858112000 0x0800100f80000000 0x404000807c000000

def z240 : W := mkw 0x2022200420000808 0x1101110021000040 0x0000000000000000 0x0000000000000000

def z241 : W := mkw 0x001102b0485b9366 0x480088158242dc9b 0xf5ffeff0787fffff 0xafafff7f83c3ffff

def z242 : W := mkw 0x0600027386ede1a0 0xc03000139c376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z243 : W := mkw 0x121112f055c8b504 0x4890889782ae45a8 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z244 : W := mkw 0x8e8a8b7faefdebe1 0xd474545bfd77ef5f 0xffffffffffffffff 0xffffffffffffffff

def z245 : W := mkw 0x00080842060c0000 0x0000404210306000 0x82040400078f0010 0x14102020003c7800

def z246 : W := mkw 0x7e087842178d2421 0xc3f043c210bc6921 0x82040400078f0010 0x14102020003c7800

def z247 : W := mkw 0x81a7a7bffb76dbc0 0x3c0d3d3dffdbb6de 0xffffffffffffffff 0xffffffffffffffff

def z248 : W := mkw 0x0e800b7a86c9e120 0x4074005bd4364f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z249 : W := mkw 0x0022000119b726ea 0x9001100008cdb937 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z250 : W := mkw 0xacaaa90fa2244889 0x956555487d112244 0x0800100f80000000 0x404000807c000000

def z251 : W := mkw 0x2400000099936eea 0x9120000004cc9b77 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z252 : W := mkw 0x007a78473f3e0000 0x0003d3c239f9f000 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z253 : W := mkw 0x24222006bb926e4a 0x1121110035dc9372 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z254 : W := mkw 0x7e00000000802400 0x03f0000000040120 0x0000000000000000 0x0000000000000000

def z255 : W := mkw 0x20222005b9324eca 0x110111002dc99276 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z256 : W := mkw 0x8c888b3b8264c181 0x84644459dc13260c 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z257 : W := mkw 0x818782318870dbc0 0x3c0c3c118c4386de 0x41c380000070ffee 0x0a0e1c00000387ff

def z258 : W := mkw 0x0177748479121a40 0x380bbba423c890d2 0x0489080078001e04 0x2024484003c000f0

def z259 : W := mkw 0x0008ffef776c0000 0x000047ff7bbb6000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z260 : W := mkw 0x7ff87ddef78efc00 0x03ffc3eef7bc77e0 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z261 : W := mkw 0x808183b9c870d3c0 0x0c040c1dce43869e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z262 : W := mkw 0x6d807dcef7004800 0x036c03ee77b80240 0x3e387bffff800001 0xf1f1c3dffffc0000

def z263 : W := mkw 0x0000000011802400 0x00000000008c0120 0x26ab4a007f80fe0d 0x31355a5003fc07f0

def z264 : W := mkw 0x7f8000108081ff66 0x4bfc000084040ffb 0x40c380000000ffee 0x02061c00000007ff

def z265 : W := mkw 0x00000000000102ea 0x9000000000000817 0x40408000000001e2 0x020204000000000f

def z266 : W := mkw 0x00110220085a0000 0x000088110042d000 0x81040400007f0010 0x0c0820200003f800

def z267 : W := mkw 0x00020005b9b36ee2 0x100010002dcd9b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z268 : W := mkw 0x80078225a8704bc0 0x3c003c112d43825e 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z269 : W := mkw 0x021112f05ddba120 0x4010889782eedd09 0xf77eeff07fffe1fb 0xbfbbf77f83ffff0f

def z270 : W := mkw 0x24227dcfffb76eea 0x912113ee7ffdbb77 0xffffffffffffffff 0xffffffffffffffff

def z271 : W := mkw 0x0000000019120642 0x0000000000c89032 0x0489080078001e04 0x2024484003c000f0

def z272 : W := mkw 0x7111748479121e46 0x0b888ba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z273 : W := mkw 0x0000000302240000 0x0000000018112000 0xab24560f87ff0011 0x5d5922b07c3ff800

def z274 : W := mkw 0x8e88fffff7ede1a1 0xc47447ffffbf6f0d 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z275 : W := mkw 0x8adddff844488101 0x4456eeffc2224408 0x101021f000000000 0x8080810f80000000

def z276 : W := mkw 0x7fa27ddeff92fe4a 0x13fd13eef7fc97f2 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z277 : W := mkw 0x0000001000009340 0x080000008000049a 0x40c380000000ffee 0x02061c00000007ff

def z278 : W := mkw 0x0000009040009000 0x0000000482000480 0x34bb6bf07800fe0d 0xa1a5db5f83c007f0

def z279 : W := mkw 0x8d8e8d0fa2244881 0xb46c74687d112244 0x0800100f80000000 0x404000807c000000

def z280 : W := mkw 0x0002000528300000 0x0000100029418000 0x2d285a0ff8700001 0x696942d07fc38000

def z281 : W := mkw 0x3033308479121e4e 0x1981998423c890f2 0x0489080078001e04 0x2024484003c000f0

def z282 : W := mkw 0x120102b048d1b766 0x4890081582468dbb 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z283 : W := mkw 0x93ffffffffffffe6 0x7c9fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z284 : W := mkw 0x020000100081a120 0x4010000080040d09 0x404280000000e1ea 0x020214000000070f

def z285 : W := mkw 0x81ff87bde87edbc0 0x3c0ffc3def43f6de 0xfdfffffff87fffff 0xefefffffffc3ffff

def z286 : W := mkw 0x818587bce040d900 0x2c0c2c3de70206c8 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z287 : W := mkw 0x9a999bf844489105 0x4cd4ccdfc2224488 0x101021f000000000 0x8080810f80000000

def z288 : W := mkw 0x80888b7b866cc180 0x0404445bdc33660c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z289 : W := mkw 0x7f807494f180fc00 0x03fc03a4a78c07e0 0x048b08007800fe0c 0x2024584003c007f0

def z290 : W := mkw 0x8c88890b82a560a1 0x846444485c152b05 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z291 : W := mkw 0xaeaaab7fa6ede9a9 0xd575555bfd376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z292 : W := mkw 0x7e0078d25780b400 0x03f003c692bc05a0 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z293 : W := mkw 0x8f878fffeef0fbc0 0x3c7c3c7fff7787de 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z294 : W := mkw 0x938000108081ffe6 0x7c9c000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z295 : W := mkw 0x121010401d9b2666 0x4090808200ecd933 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z296 : W := mkw 0x5b807dde77009000 0x02dc03eef3b80480 0x3e387bffff800001 0xf1f1c3dffffc0000

def z297 : W := mkw 0x8a888b7b066c8101 0x4454445bd8336408 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z298 : W := mkw 0x018787bde870d800 0x000c3c3def4386c0 0x3dbb7bfff870fe0d 0xe9eddbdfffc387f0

def z299 : W := mkw 0x7122748479121e4a 0x138913a423c890f2 0x0489080078001e04 0x2024484003c000f0

def z300 : W := mkw 0x020102f04cd9b360 0x481008178266cd9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z301 : W := mkw 0xa5a22017bbb7ffea 0xbd2d1100bdddbfff 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z302 : W := mkw 0x001797ed7d7a0000 0x0000bcbf6bebd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z303 : W := mkw 0x8e88891b82a5e1a1 0xc4744448dc152f0d 0x4842900f8000e1ea 0x424214807c00070f

def z304 : W := mkw 0x004ccd0800000000 0x0002666840000000 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x002220073b3702ea 0x9001110039d9b817 0xef6cde0fffff01f3 0x7f7b66f07ffff80f

def z306 : W := mkw 0x7f807d4eb7806c00 0x03fc03ea75bc0360 0x0a00100f87800000 0x505000807c3c0000

def z307 : W := mkw 0x81dfdffdec78dbc0 0x3c0efeffef63c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z308 : W := mkw 0x808787bde870c180 0x04043c3def43860c 0x7d7afbfff870e1eb 0xebebd7dfffc3870f

def z309 : W := mkw 0x007fffef666c0000 0x0003ffff7b336000 0x181031ff80000000 0xc0c0818ffc000000

def z310 : W := mkw 0x8e80027084c9e1a1 0xc474001384264f0d 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z311 : W := mkw 0x2427a7affbf76eea 0x91213d3d7fdfbb77 0xffffffffffffffff 0xffffffffffffffff

def z312 : W := mkw 0x247fffef7fff242a 0x8123ffff7bfff921 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z313 : W := mkw 0x9e9112f0dddbf7e7 0xccf4889786eedfbf 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z314 : W := mkw 0x007ff6a5797e0000 0x0003ffb52bcbf000 0x850c0c00787f0010 0x2c28606003c3f800

def z315 : W := mkw 0xff888b7b86edfda1 0xc7fc445bdc376fed 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z316 : W := mkw 0xaea22017bbb7efeb 0xd5751100bdddbf7f 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z317 : W := mkw 0x838787fdecf9fbe0 0x7c1c3c3fef67cfdf 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x007fffef7f7f02ea 0x9003ffff7bfbf817 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z319 : W := mkw 0xdb85dff844409100 0x2edc2effc2220488 0x101021f000000000 0x8080810f80000000

def z320 : W := mkw 0x7f87fffffff0fc00 0x03fc3fffffff87e0 0x3fbb7bfffff0fe0d 0xf9fddbdfffff87f0

def z321 : W := mkw 0x2420200393a764aa 0x812101001c9d3b25 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z322 : W := mkw 0x0027a7af7b760000 0x00013d3d7bdbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z323 : W := mkw 0x8b8d8ff844489101 0x6c5c6c7fc2224488 0x101021f000000000 0x8080810f80000000

def z324 : W := mkw 0x0000000000010366 0x480000000000081b 0x40408000000001e2 0x020204000000000f

def z325 : W := mkw 0x7f817ffeffd0ff40 0x0bfc0bfff7fe87fa 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z326 : W := mkw 0x7f877ddeff90fe40 0x3bfc3beef7fc87f2 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z327 : W := mkw 0x0000200633000000 0x0000010031980000 0x2e285a0fff800001 0x717142d07ffc0000

def z328 : W := mkw 0x717fffef7f7e1c00 0x038bffff7bfbf0e0 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z329 : W := mkw 0x939597f844489104 0x6c9cacbfc2224488 0x101021f000000000 0x8080810f80000000

def z330 : W := mkw 0x12797af25fdfb766 0x4893cbd792fefdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z331 : W := mkw 0x00000004a0004800 0x0000000025000240 0x2cab5a0ff800fe0d 0x61655ad07fc007f0

def z332 : W := mkw 0x008001188000c000 0x00040008c4000600 0x383273ff8000e009 0xc1c1939ffc000700

def z333 : W := mkw 0x71007dce77001c00 0x038803ee73b800e0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z334 : W := mkw 0x0c80090a82004000 0x0064004854100200 0x0800100f80000000 0x404000807c000000

def z335 : W := mkw 0x8f888fffe6edf9a1 0xc47c447fff376fcd 0xffffffffffffffff 0xffffffffffffffff

def z336 : W := mkw 0x006eed0f3b360000 0x0003776879d9b000 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z337 : W := mkw 0x8eaaab7fbfffe1a1 0xc475555bfdffff0d 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z338 : W := mkw 0x0000023000408100 0x0000001180020408 0x7172e3f00070e1eb 0x8b8b971f8003870f

def z339 : W := mkw 0x7180759cf100dc00 0x038c03ace78806e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z340 : W := mkw 0x24222007bb364888 0x912111003dd9b244 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z341 : W := mkw 0x1011108059933666 0x0880888402cc99b3 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z342 : W := mkw 0x00787dce770e0000 0x0003c3ee73b87000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z343 : W := mkw 0x123312f15dffb7ee 0xd89198978aeffdbf 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z344 : W := mkw 0xa58000108081ffea 0xbd2c000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z345 : W := mkw 0x242aab6fbfff6eea 0x9121555b7dfffb77 0xffffffffffffffff 0xffffffffffffffff

def z346 : W := mkw 0xdb88dff844489101 0x46dc46ffc2224488 0x101021f000000000 0x8080810f80000000

def z347 : W := mkw 0x00101040150a0000 0x0000808200a85000 0x82040400078f0010 0x14102020003c7800

def z348 : W := mkw 0x7e7fffef7ffe2400 0x03f3ffff7bfff120 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z349 : W := mkw 0x8f8d8ffbc6edf1a1 0xec7c6c7fde376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z350 : W := mkw 0x00088b6804480000 0x0000445b40224000 0x101021f000000000 0x8080810f80000000

def z351 : W := mkw 0x0078fb6b176e0000 0x0003c7db58bb7000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z352 : W := mkw 0x8e8f8b7b8efde3e1 0xfc747c5bdc77ef1f 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z353 : W := mkw 0x006e800100240000 0x0003740008012000 0x0000000000000000 0x0000000000000000

def z354 : W := mkw 0x0e088b6b06ed2021 0xc070445b58376901 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z355 : W := mkw 0x12007dde7780b400 0x009003eef3bc05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z356 : W := mkw 0x7f807ddef781ff66 0x4bfc03eef7bc0ffb 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z357 : W := mkw 0x0180059840009000 0x000c002cc2000480 0x101021f000000000 0x8080810f80000000

def z358 : W := mkw 0x8e898bfbcefdf3e1 0xcc744c5fde77ef9f 0xffffffffffffffff 0xffffffffffffffff

def z359 : W := mkw 0x247fffeffffe6c00 0x0123ffff7ffff360 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z360 : W := mkw 0x120010d05d93b662 0x0090008682ec9db3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z361 : W := mkw 0x921992f15dffb7e7 0xcc90cc978aeffdbf 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z362 : W := mkw 0x7f807ddee600d800 0x03fc03eef73006c0 0x181031ff80000000 0xc0c0818ffc000000

def z363 : W := mkw 0x242020021b97266a 0x8121010010dcb933 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z364 : W := mkw 0x75227487fbb77eea 0x93a913a43fddbbf7 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z365 : W := mkw 0x00006d0e22000000 0x0000036871100000 0x0800100f80000000 0x404000807c000000

def z366 : W := mkw 0x00199beb5f7e0000 0x0000ccdf5afbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z367 : W := mkw 0x1e911bfadfdbf766 0x48f488dfd6fedfbb 0xffffffffffffffff 0xffffffffffffffff

def z368 : W := mkw 0x818f8fffee7cdbc0 0x3c0c7c7fff73e6de 0xffffffffffffffff 0xffffffffffffffff

def z369 : W := mkw 0x121110c05d9b3666 0x4890888602ecd9b3 0x868d0c007f8f1e14 0x3434686003fc78f0

def z370 : W := mkw 0x0e88095a868de021 0xc074404ad4346f01 0xba3677ff878fe019 0xd5d1b3bffc3c7f00

def z371 : W := mkw 0x8e88895b86a4e081 0x8474444adc352704 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z372 : W := mkw 0x24222007a2a568a8 0x912111003d152b45 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z373 : W := mkw 0x010706b468509b40 0x38083835a34284da 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z374 : W := mkw 0x139117fcfddbff66 0x489c88bfe7eedffb 0xffffffffffffffff 0xffffffffffffffff

def z375 : W := mkw 0x7f8010d0d580fc00 0x03fc008686ac07e0 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z376 : W := mkw 0x819787bde87bdbe6 0x7c0cbc3def43dedf 0xfdfffffff87fffff 0xefefffffffc3ffff

def z377 : W := mkw 0x7107748479101e40 0x3b883ba423c880f2 0x0489080078001e04 0x2024484003c000f0

def z378 : W := mkw 0x7f88fffff7ecfc00 0x03fc47ffffbf67e0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z379 : W := mkw 0x818083398060dbc0 0x3c0c0419cc0306de 0x79f3f3ff8070ffef 0xcbcf9f9ffc0387ff

def z380 : W := mkw 0x0000832900600000 0x0000041948030000 0x393073ff80700001 0xc9c9839ffc038000

def z381 : W := mkw 0x7e007846b7806c00 0x03f003c235bc0360 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z382 : W := mkw 0x002aab6f3f7e0000 0x0001555b79fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z383 : W := mkw 0x6d806d0eb3806c00 0x036c0368759c0360 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z384 : W := mkw 0x0000026004480000 0x0000001300224000 0xb33467f007ff0011 0x9d99a33f803ff800

def z385 : W := mkw 0x1211023008dbb766 0x489088118046ddbb 0xc1c78400007ffffe 0x0e0e3c200003ffff

def z386 : W := mkw 0x807fffef7f7e03c0 0x3c03ffff7bfbf01e 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z387 : W := mkw 0x7f007cc677803c00 0x03f803e633bc01e0 0x068908007f801e04 0x3034484003fc00f0

def z388 : W := mkw 0x2400000080004888 0x9120000004000244 0x0000000000000000 0x0000000000000000

def z389 : W := mkw 0x242220073bb7242a 0x8121110039ddb921 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z390 : W := mkw 0x8888890800000001 0x0444444840000000 0x0000000000000000 0x0000000000000000

def z391 : W := mkw 0x01070485e8305ac0 0x380838242f4182d6 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z392 : W := mkw 0x007ffa631f7e0000 0x0003ffd318fbf000 0x8304040007ff0010 0x1c182020003ff800

def z393 : W := mkw 0x002200000812024a 0x1001100000409012 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x800f8221087d03e1 0xfc007c110843e81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z395 : W := mkw 0x2e282842178f242b 0xc171414210bc7921 0x82040400078f0010 0x14102020003c7800

def z396 : W := mkw 0x0000022000490120 0x4000001100024809 0xc1448400007f01f2 0x0e0a24200003f80f

def z397 : W := mkw 0x000787ade8704ac0 0x10003c3d6f438256 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z398 : W := mkw 0x04088b6b86ed60a0 0x8020445b5c376b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z399 : W := mkw 0x000102b040409100 0x0800081582020488 0x101021f000000000 0x8080810f80000000

def z400 : W := mkw 0x818787b9487093c0 0x3c0c3c3dca43849e 0x5150a1f0007001e2 0x8a8a850f8003800f

def z401 : W := mkw 0x1200104015802400 0x0090008200ac0120 0x0200000007800000 0x10100000003c0000

def z402 : W := mkw 0x80888339806dc1a1 0xc4044419cc036e0d 0xf976f7ff807fe1fb 0xcfcbb7bffc03ff0f

def z403 : W := mkw 0x5bdddff844489000 0x02deeeffc2224480 0x101021f000000000 0x8080810f80000000

def z404 : W := mkw 0x121110905993b766 0x4890888482cc9dbb 0x44cb88007800ffee 0x22265c4003c007ff

def z405 : W := mkw 0x0001022008500340 0x080008110042801a 0x41408000007001e2 0x0a0a04000003800f

def z406 : W := mkw 0x36323047bfbf6eee 0xd1b191823dfdfb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z407 : W := mkw 0xfffffffffffffda1 0xc7ffffffffffffed 0xffffffffffffffff 0xffffffffffffffff

def z408 : W := mkw 0x020000500480a000 0x0010000280240500 0x323263f00780e009 0x9191931f803c0700

def z409 : W := mkw 0x2422000188b76eea 0x912110000c45bb77 0xc1c78400007ffffe 0x0e0e3c200003ffff

def z410 : W := mkw 0x0022200722240000 0x0001110039112000 0x0800100f80000000 0x404000807c000000

def z411 : W := mkw 0x7e107842178b2426 0x43f083c210bc5921 0x82040400078f0010 0x14102020003c7800

def z412 : W := mkw 0x0e00084206802000 0x0070004210340100 0x0200000007800000 0x10100000003c0000

def z413 : W := mkw 0x800787ad687003c0 0x3c003c3d6b43801e 0x7d78fbfff87001e3 0xebebc7dfffc3800f

def z414 : W := mkw 0xff99ffffffffffe7 0xcffccfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z415 : W := mkw 0x04222007bbb760a0 0x802111003dddbb05 0xef6ede0fffffe1fb 0x7f7b76f07fffff0f

def z416 : W := mkw 0x00020001083002c0 0x1000100008418016 0x41408000007001e2 0x0a0a04000003800f

def z417 : W := mkw 0x81efefbfea74dbc0 0x3c0f7f7dff53a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z418 : W := mkw 0x0007822108700000 0x00003c1108438000 0x0100000000700000 0x0808000000038000

def z419 : W := mkw 0xff8000108081fda1 0xc7fc000084040fed 0x40c380000000ffee 0x02061c00000007ff

def z420 : W := mkw 0x5b915ff85ddbb766 0x4adc8affc2eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z421 : W := mkw 0xa5ffffffffffffea 0xbd2fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z422 : W := mkw 0x005ddfe85d5a0000 0x0002eeff42ead000 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z423 : W := mkw 0x7fffffffffffff66 0x4bfffffffffffffb 0xffffffffffffffff 0xffffffffffffffff

def z424 : W := mkw 0x24007dcef7806c00 0x012003ee77bc0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z425 : W := mkw 0x0100048460001800 0x00080024230000c0 0x0489080078001e04 0x2024484003c000f0

def z426 : W := mkw 0x81870494e810dbc0 0x3c0c3824a74086de 0x44cb88007800ffee 0x22265c4003c007ff

def z427 : W := mkw 0x0022000100240088 0x9001100008012004 0x0000000000000000 0x0000000000000000

def z428 : W := mkw 0xed87efbfea70dbc0 0x3f6c3f7dff5386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z429 : W := mkw 0x1e8019dad780f400 0x00f400ced6bc07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z430 : W := mkw 0x7fa22017bbb7feea 0x93fd1100bdddbff7 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z431 : W := mkw 0x939797fdec78dbc4 0x7c9cbcbfef63c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z432 : W := mkw 0xaeffffffffffefeb 0xd577ffffffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z433 : W := mkw 0x9e999bfbc6edf1a5 0xccf4ccdfde376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z434 : W := mkw 0x6d80000080004800 0x036c000004000240 0x0000000000000000 0x0000000000000000

def z435 : W := mkw 0x7f80059ce080fc00 0x03fc002ce70407e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z436 : W := mkw 0x240000000081242a 0x8120000000040921 0x0000000000000000 0x0000000000000000

def z437 : W := mkw 0xffa7fffffff7ffea 0xbffd3fffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0x0400000202852020 0x8020000010142901 0x82040400078f0010 0x14102020003c7800

def z439 : W := mkw 0x8e888b7a86c8e101 0x4474445bd4364708 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z440 : W := mkw 0x101112b059529746 0x0880889582ca94ba 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z441 : W := mkw 0x001112e05d5b0366 0x4800889702ead81b 0xf77ceff07fff01f3 0xbfbbe77f83fff80f

def z442 : W := mkw 0x8408822382ed61a1 0xc42044111c176b0d 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z443 : W := mkw 0x120010d05581b766 0x4890008682ac0dbb 0x76fbebf07f80ffef 0xb3b7df5f83fc07ff

def z444 : W := mkw 0x8006800100200080 0x3400340008010004 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0xae8000108081efeb 0xd574000084040f7f 0x40c380000000ffee 0x02061c00000007ff

def z446 : W := mkw 0x6c00680202000000 0x0360034010100000 0x0000000000000000 0x0000000000000000

def z447 : W := mkw 0xff80fffff7e0fd80 0x07fc07ffffbf07ec 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z448 : W := mkw 0x7f807ddef781feea 0x93fc03eef7bc0ff7 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z449 : W := mkw 0x127fffff7ffeb400 0x0093fffffbfff5a0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z450 : W := mkw 0x00020005a0204880 0x100010002d010244 0x0800100f80000000 0x404000807c000000

def z451 : W := mkw 0x01ffffffff7ed800 0x000ffffffffbf6c0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z452 : W := mkw 0x007f7cc67f1e0000 0x0003fbe633f8f000 0x860c0c007f8f0010 0x3430606003fc7800

def z453 : W := mkw 0x24222007bbb66c00 0x012111003dddb360 0xafaf5e0ffffffe1d 0x7d7d7af07ffffff0

def z454 : W := mkw 0x7b807ddc75009c00 0x03dc03eee3a804e0 0x149929f078001e04 0xa0a4c94f83c000f0

def z455 : W := mkw 0x0400000382244080 0x802000001c112204 0x0800100f80000000 0x404000807c000000

def z456 : W := mkw 0x8180059ce000dbc0 0x3c0c002ce70006de 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z457 : W := mkw 0x7e2078421787242a 0x83f103c210bc3921 0x82040400078f0010 0x14102020003c7800

def z458 : W := mkw 0x1210104004080004 0x4090808200204000 0x0000000000000000 0x0000000000000000

def z459 : W := mkw 0x7e227847bfb76eea 0x93f113c23dfdbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z460 : W := mkw 0x24222007aa374aea 0x912111003d51ba57 0xc944940f807f01f2 0x4e4a24a07c03f80f

def z461 : W := mkw 0x5b80001000009000 0x02dc000080000480 0x0000000000000000 0x0000000000000000

def z462 : W := mkw 0x7f807ddeff93fe62 0x03fc03eef7fc9ff3 0xffffffffffffffff 0xffffffffffffffff

def z463 : W := mkw 0x361132f6ffdbff66 0x49b08997b7fedffb 0xffffffffffffffff 0xffffffffffffffff

def z464 : W := mkw 0x121112f05d5a9746 0x4890889782ead4ba 0x149929f078001e04 0xa0a4c94f83c000f0

def z465 : W := mkw 0xffaaffffffffffeb 0xd7fd57ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z466 : W := mkw 0x2e2a2847bfbf6eeb 0xd17151423dfdfb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z467 : W := mkw 0x8180001000009100 0x2c0c000080000488 0x0000000000000000 0x0000000000000000

def z468 : W := mkw 0x8cffffefff7e4081 0x8467ffff7ffbf204 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z469 : W := mkw 0x0066640420000000 0x0003332021000000 0x0000000000000000 0x0000000000000000

def z470 : W := mkw 0x8e888b7884c9e1a1 0xc474445bc4264f0d 0x5052a1f00000e1ea 0x8282950f8000070f

def z471 : W := mkw 0x007f92e15d7e0000 0x0003fc970aebf000 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z472 : W := mkw 0x007fffefff7e4ac0 0x1003ffff7ffbf256 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x24332227bbff6fee 0xd92199113ddffb7f 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z474 : W := mkw 0x1077748479121646 0x0883bba423c890b2 0x0489080078001e04 0x2024484003c000f0

def z475 : W := mkw 0x042200038ab762ea 0x902110001c55bb17 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z476 : W := mkw 0x2077748479120e4a 0x1103bba423c89072 0x0489080078001e04 0x2024484003c000f0

def z477 : W := mkw 0x120012f055c9b520 0x4090009782ae4da9 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z478 : W := mkw 0x125ddff85ddbb766 0x4892eeffc2eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z479 : W := mkw 0xed86ed0fa2204880 0x376c37687d110244 0x0800100f80000000 0x404000807c000000

def z480 : W := mkw 0xff86fddff7a0fc80 0x37fc37eeffbd07e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z481 : W := mkw 0x858787bfeaf5fbe0 0xbc2c3c3dff57afdf 0xffffffffffffffff 0xffffffffffffffff

def z482 : W := mkw 0x5f805ddac680f000 0x02fc02eed6340780 0x3a3273ff8780e009 0xd1d1939ffc3c0700

def z483 : W := mkw 0x818587b8c040dbc0 0x3c0c2c3dc60206de 0x50d3a1f00000ffee 0x82869d0f800007ff

def z484 : W := mkw 0xfffffffffffeffc0 0x3ffffffffffff7fe 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0xae888b7b86edefeb 0xd574445bdc376f7f 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z486 : W := mkw 0x0e807ddef780e000 0x007403eef7bc0700 0x3e3a7bffff80e009 0xf1f1d3dffffc0700

def z487 : W := mkw 0x2420200202040008 0x8121010010102000 0x0000000000000000 0x0000000000000000

def z488 : W := mkw 0x121312f5fdfbffe6 0x58909897afefdfff 0xffffffffffffffff 0xffffffffffffffff

def z489 : W := mkw 0x24222004b9936eea 0x9121110025cc9b77 0x44cb88007800ffee 0x22265c4003c007ff

def z490 : W := mkw 0x04000000808160a0 0x8020000004040b05 0x404280000000e1ea 0x020214000000070f

def z491 : W := mkw 0x001112e044480000 0x0000889702224000 0x101021f000000000 0x8080810f80000000

def z492 : W := mkw 0x007f8221087f02ea 0x9003fc110843f817 0xc1448400007f01f2 0x0e0a24200003f80f

def z493 : W := mkw 0x8e88823180ede1a1 0xc47444118c076f0d 0xc1468400007fe1fa 0x0e0a34200003ff0f

def z494 : W := mkw 0x8e888b7a06cda121 0xc474445bd0366d09 0x921425f0078f0010 0x9490a12f803c7800

def z495 : W := mkw 0x2400000080806c00 0x0120000004040360 0x008300000000fe0c 0x00041800000007f0

def z496 : W := mkw 0xfe88fb7b97ede5a1 0xc7f447dbdcbf6f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z497 : W := mkw 0x7f8078529780fc00 0x03fc03c294bc07e0 0x028300000780fe0c 0x10141800003c07f0

def z498 : W := mkw 0x8ef8fb7b97efe1a1 0xc477c7dbdcbf7f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z499 : W := mkw 0x24020005a8b16eea 0x912010002d458b77 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z500 : W := mkw 0x0e787842178f2021 0xc073c3c210bc7901 0x82040400078f0010 0x14102020003c7800

def z501 : W := mkw 0x24002006bb936e62 0x0120010035dc9b73 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z502 : W := mkw 0x7f807ffef7c9fd20 0x43fc03fff7be4fe9 0xffffffffffffffff 0xffffffffffffffff

def z503 : W := mkw 0x121112f044c9b124 0x4890889782264d89 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z504 : W := mkw 0x0a80095804008000 0x0054004ac0200400 0x101021f000000000 0x8080810f80000000

def z505 : W := mkw 0x80ffffffff7ec180 0x0407fffffffbf60c 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z506 : W := mkw 0x2420200293876eea 0x91210100149c3b77 0xc2c78400078ffffe 0x16163c20003c7fff

def z507 : W := mkw 0x81820015a830dbc0 0x3c0c1000ad4186de 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z508 : W := mkw 0x6dffffefff7e4800 0x036fffff7ffbf240 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z509 : W := mkw 0x121112601ddb2766 0x4890889300eed93b 0xc344840007ff01f2 0x1e1a2420003ff80f

def z510 : W := mkw 0x247a7847bfbf6eea 0x9123d3c23dfdfb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z511 : W := mkw 0x24002006b3816eea 0x91200100359c0b77 0x6eebda0fff80ffef 0x73775ed07ffc07ff

def z512 : W := mkw 0x8e088a6306ed21a1 0xc47044531837690d 0xc344840007ff01f2 0x1e1a2420003ff80f

def z513 : W := mkw 0x0c08080202040001 0x8060404010102000 0x0000000000000000 0x0000000000000000

def z514 : W := mkw 0x247fffefff7e4888 0x9123ffff7ffbf244 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z515 : W := mkw 0x121112e05ddb2426 0x4090889702eed921 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z516 : W := mkw 0x0000058c60000000 0x0000002c63000000 0x3c387bfff8000001 0xe1e1c3dfffc00000

def z517 : W := mkw 0x5100548040001000 0x028802a402000080 0x0000000000000000 0x0000000000000000

def z518 : W := mkw 0x12101050158bb766 0x4890808280ac5dbb 0xc2c78400078ffffe 0x16163c20003c7fff

def z519 : W := mkw 0x202220073b360e4a 0x1101110039d9b072 0xafad5e0fffff1e15 0x7d7d6af07ffff8f0

def z520 : W := mkw 0x007ffd8f7b360000 0x0003ffec7bd9b000 0x0c08180ff8000000 0x606040c07fc00000

def z521 : W := mkw 0xa5a7a7bfea74dbc8 0xbd2d3d3dff53a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z522 : W := mkw 0x0e080a7206cda121 0xc070405390366d09 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z523 : W := mkw 0x018107bce850db40 0x080c083de74286da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z524 : W := mkw 0x0055548040000000 0x0002aaa402000000 0x0000000000000000 0x0000000000000000

def z525 : W := mkw 0x0efffffffffee000 0x0077fffffffff700 0xbf3e7fffffffe019 0xfdf9f3ffffffff00

def z526 : W := mkw 0x1200000000812426 0x4090000000040921 0x0000000000000000 0x0000000000000000

def z527 : W := mkw 0x24222007b3a76caa 0x912111003d9d3b65 0x8a04140f878f0010 0x545020a07c3c7800

def z528 : W := mkw 0x007dffea574e0000 0x0003efff52ba7000 0x921425f0078f0010 0x9490a12f803c7800

def z529 : W := mkw 0x5bffffff7f7e9000 0x02dffffffbfbf480 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z530 : W := mkw 0x7f80095a8680fc00 0x03fc004ad43407e0 0x3ab373ff8780fe0d 0xd1d59b9ffc3c07f0

def z531 : W := mkw 0x007fffec7d5a0000 0x0003ffff63ead000 0x141829f078000000 0xa0a0c14f83c00000

def z532 : W := mkw 0x121010d0558bb426 0x4090808682ac5da1 0xb6bf6ff07f8ffe1d 0xb5b5fb7f83fc7ff0

def z533 : W := mkw 0x1e191af25fdfb767 0xc8f0c8d792fefdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z534 : W := mkw 0x24002006a2004800 0x0120010035100240 0x0800100f80000000 0x404000807c000000

def z535 : W := mkw 0x6da26d0fbbb76eea 0x936d13687dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z536 : W := mkw 0x0e08084386ad60a1 0xc07040421c356b05 0xeb66d60f87ffe1fb 0x5f5b36b07c3fff0f

def z537 : W := mkw 0x938787bde8f1ffe6 0x7c9c3c3def478fff 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z538 : W := mkw 0x8080833800408100 0x04040419c0020408 0x101021f000000000 0x8080810f80000000

def z539 : W := mkw 0x7e787842178e2400 0x03f3c3c210bc7120 0x82040400078f0010 0x14102020003c7800

def z540 : W := mkw 0x1000108051001400 0x00800084028800a0 0x0489080078001e04 0x2024484003c000f0

def z541 : W := mkw 0x006efdcf77240000 0x000377ee7bb92000 0x3e387bffff800001 0xf1f1c3dffffc0000

def z542 : W := mkw 0x8080810980204080 0x040404084c010204 0x0800100f80000000 0x404000807c000000

def z543 : W := mkw 0x24222007b3a46c88 0x912111003d9d2364 0x2eab5a0fff80fe0d 0x71755ad07ffc07f0

def z544 : W := mkw 0x7f806d1ea280fc00 0x03fc0368f51407e0 0x0883100f8000fe0c 0x404418807c0007f0

def z545 : W := mkw 0x002000000007002a 0x8001000000003801 0x80040400000f0010 0x0400202000007800

def z546 : W := mkw 0x7fb37fffffffffee 0xdbfd9bffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z547 : W := mkw 0x0011022019db2766 0x4800881100ced93b 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z548 : W := mkw 0x120000101993b766 0x4890000080cc9dbb 0xe7efce007fffffff 0x3f3f7e7003ffffff

def z549 : W := mkw 0x938797fdfdf0ffc0 0x3c9c3cbfefef87fe 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z550 : W := mkw 0x34333087fbb77eee 0x99a199843fddbbf7 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z551 : W := mkw 0x127fffff7f7e9104 0x4893fffffbfbf488 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z552 : W := mkw 0x24222007aa344ac8 0x912111003d51a256 0x6debda0ff870ffef 0x6b6f5ed07fc387ff

def z553 : W := mkw 0x0007048468100000 0x0000382423408000 0x0408080078000000 0x2020404003c00000

def z554 : W := mkw 0x808000108000c180 0x040400008400060c 0x404280000000e1ea 0x020214000000070f

def z555 : W := mkw 0x007774877b360000 0x0003bba43bd9b000 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z556 : W := mkw 0x000587a840400000 0x00002c3d42020000 0x101021f000000000 0x8080810f80000000

def z557 : W := mkw 0x8a888b7804c9a121 0x4454445bc0264d09 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z558 : W := mkw 0x007fffef7f7f0366 0x4803ffff7bfbf81b 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z559 : W := mkw 0x006fefaf6a740000 0x00037f7d7b53a000 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z560 : W := mkw 0x818787bdf9f3ffe2 0x3c0c3c3defcf9fff 0xffffffffffffffff 0xffffffffffffffff

def z561 : W := mkw 0x5b805dd85580b400 0x02dc02eec2ac05a0 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z562 : W := mkw 0x8008822000480101 0x4400441100024008 0x0000000000000000 0x0000000000000000

def z563 : W := mkw 0x8000822100600180 0x040004110803000c 0x41408000007001e2 0x0a0a04000003800f

def z564 : W := mkw 0x24777487fbb76eea 0x9123bba43fddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z565 : W := mkw 0x242220031bb726ea 0x9121110018ddb937 0xc344840007ff01f2 0x1e1a2420003ff80f

def z566 : W := mkw 0x020002701ddba762 0x4010001380eedd3b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z567 : W := mkw 0x007776e47d5a0000 0x0003bbb723ead000 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z568 : W := mkw 0x1011108040001004 0x0880888402000080 0x0000000000000000 0x0000000000000000

def z569 : W := mkw 0x242220063b972e6a 0x9121110031dcb973 0x868d0c007f8f1e14 0x3434686003fc78f0

def z570 : W := mkw 0x81f7f7bdf972dbc0 0x3c0fbfbdefcb96de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z571 : W := mkw 0x2022200539370eea 0x9101110029c9b877 0xc5cd8c00787f1ff6 0x2e2e6c6003c3f8ff

def z572 : W := mkw 0x731176f47ddbbf66 0x4b988bb7a3eeddfb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z573 : W := mkw 0x123332f77fffb766 0x48919997bbfffdbb 0xffffffffffffffff 0xffffffffffffffff

def z574 : W := mkw 0xff8ffffffffdffe1 0xfffc7fffffffefff 0xffffffffffffffff 0xffffffffffffffff

def z575 : W := mkw 0xa58787bde8f1ffea 0xbd2c3c3def478fff 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z576 : W := mkw 0x127fffef7fff2426 0x4093ffff7bfff921 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z577 : W := mkw 0x007fdfe94c7e0000 0x0003feff4a63f000 0x911425f0007f0010 0x8c88a12f8003f800

def z578 : W := mkw 0x7100000000001c00 0x03880000000000e0 0x0081000000001e04 0x00040800000000f0

def z579 : W := mkw 0x8ffffffffffffbe1 0xfc7fffffffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0x9e989b7b97efe5a7 0xc4f4c4dbdcbf7f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z581 : W := mkw 0x367fffffffffffee 0xd9b3ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z582 : W := mkw 0x243332e7ffff6eea 0x912199973ffffb77 0xffffffffffffffff 0xffffffffffffffff

def z583 : W := mkw 0x7ffffffffffffeea 0x93fffffffffffff7 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x8e880852868de1a1 0xc474404294346f0d 0xc2468400078fe1fa 0x16123420003c7f0f

def z585 : W := mkw 0x0077000008120000 0x0003b80000409000 0x0000000000000000 0x0000000000000000

def z586 : W := mkw 0x120010d044009000 0x0090008682200480 0x101021f000000000 0x8080810f80000000

def z587 : W := mkw 0x818787bde060d980 0x3c0c3c3def0306cc 0x181031ff80000000 0xc0c0818ffc000000

def z588 : W := mkw 0x7177748479121c00 0x038bbba423c890e0 0x0489080078001e04 0x2024484003c000f0

def z589 : W := mkw 0x818787bc68509b40 0x3c0c3c3de34284da 0x149929f078001e04 0xa0a4c94f83c000f0

def z590 : W := mkw 0x0000000019120000 0x0000000000c89000 0xa72c4e007fff0011 0x3d39627003fff800

def z591 : W := mkw 0x021102700cdba366 0x481088138066dd1b 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z592 : W := mkw 0x0068680202040000 0x0003434010102000 0x0000000000000000 0x0000000000000000

def z593 : W := mkw 0x80000000000101a1 0xc40000000000080d 0x40408000000001e2 0x020204000000000f

def z594 : W := mkw 0x8e888b7b9fffe7e3 0xc474445bdcffff3f 0xffffffffffffffff 0xffffffffffffffff

def z595 : W := mkw 0x0007ffef7f700000 0x00003fff7bfb8000 0x3f387bfffff00001 0xf9f9c3dfffff8000

def z596 : W := mkw 0x8e8f8fffeefde1a1 0xc4747c7fff77ef0d 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z597 : W := mkw 0x8e808b7b86e0e180 0x0474045bdc37070c 0x7b72f3ff87f0e1eb 0xdbdb979ffc3f870f

def z598 : W := mkw 0x921792f15dfbb7e6 0x7c90bc978aefddbf 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z599 : W := mkw 0x0000000000812020 0x0000000000040901 0xe366c60007ffe1fb 0x1f1b3630003fff0f

def z600 : W := mkw 0x5a00584004000000 0x02d002c200200000 0x0000000000000000 0x0000000000000000

def z601 : W := mkw 0x7feefddff7a4fc00 0x03ff77eeffbd27e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z602 : W := mkw 0x027fffff7fffa120 0x4013fffffbfffd09 0xff7effffffffe1fb 0xfffbf7ffffffff0f

def z603 : W := mkw 0x0000000008130262 0x0000000000409813 0xc1448400007f01f2 0x0e0a24200003f80f

def z604 : W := mkw 0xef88ef7fa6ede9a1 0xc77c477bfd376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z605 : W := mkw 0x808783398870c3c0 0x3c043c19cc43861e 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z606 : W := mkw 0x818f87bde87ddbe1 0xfc0c7c3def43eedf 0xfdfffffff87fffff 0xefefffffffc3ffff

def z607 : W := mkw 0x247fa227bbff6eea 0x9123fd113ddffb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z608 : W := mkw 0x818787ade8704880 0x340c3c3d6f438244 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z609 : W := mkw 0x0011022000480104 0x4800881100024008 0x0000000000000000 0x0000000000000000

def z610 : W := mkw 0x0200004004892020 0x4010000200244901 0x82040400078f0010 0x14102020003c7800

def z611 : W := mkw 0x24222007bb364eca 0x912111003dd9b276 0x0c89180ff8001e04 0x606448c07fc000f0

def z612 : W := mkw 0x363132f25fdfb76e 0xc9b1899792fefdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z613 : W := mkw 0xacaaa90fbbb76eeb 0x956555487dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z614 : W := mkw 0x8208827104eda1a1 0xc410441388276d0d 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z615 : W := mkw 0xa427a227bbf76fea 0xbd213d113ddfbb7f 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z616 : W := mkw 0x121797fd7dfbb766 0x4890bcbfebefddbb 0xffffffffffffffff 0xffffffffffffffff

def z617 : W := mkw 0x8f888b7b86edfbe1 0xfc7c445bdc376fdf 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z618 : W := mkw 0x36222017bbb7ffee 0xd9b11100bdddbfff 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z619 : W := mkw 0x0000784217000000 0x000003c210b80000 0x0200000007800000 0x10100000003c0000

def z620 : W := mkw 0x9efffffffffff7e7 0xccf7ffffffffffbf 0xffffffffffffffff 0xffffffffffffffff

def z621 : W := mkw 0xaea8ab7b97efe5ab 0xc575455bdcbf7f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z622 : W := mkw 0x8184850800000000 0x240c242840000000 0x0000000000000000 0x0000000000000000

def z623 : W := mkw 0x7d807d8ef3005c00 0x03ec03ec779802e0 0x0c89180ff8001e04 0x606448c07fc000f0

def z624 : W := mkw 0x0077f7ad79720000 0x0003bfbd6bcb9000 0x3d387bfff8700001 0xe9e9c3dfffc38000

def z625 : W := mkw 0x8affffff7f7e8101 0x4457fffffbfbf408 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z626 : W := mkw 0xafafafffffffffeb 0xfd7d7d7fffffffff 0xffffffffffffffff 0xffffffffffffffff

def z627 : W := mkw 0x80000000000003c0 0x3c0000000000001e 0x40408000000001e2 0x020204000000000f

def z628 : W := mkw 0x00000001002500a0 0x8000000008012805 0xc1448400007f01f2 0x0e0a24200003f80f

def z629 : W := mkw 0x0187059ce810da40 0x380c382ce74086d2 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z630 : W := mkw 0x818587b9c060d180 0x2c0c2c3dce03068c 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z631 : W := mkw 0x0000748471000000 0x000003a423880000 0x0408080078000000 0x2020404003c00000

def z632 : W := mkw 0x818587b848509340 0x2c0c2c3dc242849a 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z633 : W := mkw 0x24222007a2a56eea 0x912111003d152b77 0x48c3900f8000ffee 0x42461c807c0007ff

def z634 : W := mkw 0x800782b1487093c0 0x3c003c158a43849e 0x75fbebf07870ffef 0xabafdf5f83c387ff

def z635 : W := mkw 0x8187872da8704bc0 0x3c0c3c396d43825e 0x4940900f807001e2 0x4a4a04807c03800f

def z636 : W := mkw 0xa5a6a50fbbb76eea 0xb52d35287dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z637 : W := mkw 0xff85fffef7c0fd00 0x2ffc2ffff7be07e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z638 : W := mkw 0x7fa27ddff7a4fc88 0x93fd13eeffbd27e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z639 : W := mkw 0x2000200431000c00 0x0100010021880060 0x0489080078001e04 0x2024484003c000f0

def z640 : W := mkw 0x81ffffff7f7e9100 0x2c0ffffffbfbf488 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z641 : W := mkw 0xf187f7bdf970dfc0 0x3f8c3fbdefcb86fe 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z642 : W := mkw 0x8e80833980e1e1a1 0xc4740419cc070f0d 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z643 : W := mkw 0xae88ab7fb7ededa1 0xc574455bfdbf6f6d 0xffffffffffffffff 0xffffffffffffffff

def z644 : W := mkw 0x7fa27ddfffb6fc00 0x03fd13eefffdb7e0 0xbfbf7ffffffffe1d 0xfdfdfbfffffffff0

def z645 : W := mkw 0x9f9f9fffffffffe7 0xfcfcfcffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z646 : W := mkw 0x0022000108360000 0x000110000841b000 0x81040400007f0010 0x0c0820200003f800

def z647 : W := mkw 0x0105048040001000 0x2808282402000080 0x0000000000000000 0x0000000000000000

def z648 : W := mkw 0x362230d7ffb7feea 0x91b11186bffdbff7 0xffffffffffffffff 0xffffffffffffffff

def z649 : W := mkw 0x26222277bfffefea 0xd1311113bdffff7f 0xffffffffffffffff 0xffffffffffffffff

def z650 : W := mkw 0x8187858de8305ac0 0x3c0c3c2c6f4182d6 0x0c89180ff8001e04 0x606448c07fc000f0

def z651 : W := mkw 0x1210127015cba526 0x4090809380ae5d29 0xf376e7f007ffe1fb 0x9f9bb73f803fff0f

def z652 : W := mkw 0x005d822000480000 0x0002ec1100024000 0x0000000000000000 0x0000000000000000

def z653 : W := mkw 0xa4a2a33fbbf7efea 0x95251519fddfbf7f 0xffffffffffffffff 0xffffffffffffffff

def z654 : W := mkw 0x0e7fffef7fff2021 0xc073ffff7bfff901 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z655 : W := mkw 0x2000000000000e4a 0x1100000000000072 0x0081000000001e04 0x00040800000000f0

def z656 : W := mkw 0xff88fffef7c8fd01 0x47fc47fff7be47e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z657 : W := mkw 0x121112f05d5a9104 0x4890889782ead488 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z658 : W := mkw 0x939112f0dddbffe6 0x7c9c889786eedfff 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z659 : W := mkw 0x0070700011020000 0x0003838000881000 0x0000000000000000 0x0000000000000000

def z660 : W := mkw 0x8c888b2b826d41a1 0xc46444595c136a0d 0xc944940f807f01f2 0x4e4a24a07c03f80f

def z661 : W := mkw 0x25272487fbb77eea 0xb92939243fddbbf7 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z662 : W := mkw 0x8186873da060c980 0x340c3439ed03064c 0x7972f3ff8070e1eb 0xcbcb979ffc03870f

def z663 : W := mkw 0x007fffef7fff2662 0x0003ffff7bfff933 0xffffffffffffffff 0xffffffffffffffff

def z664 : W := mkw 0x807fffef7f7f01a1 0xc403ffff7bfbf80d 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z665 : W := mkw 0x9e888b7b86edf7e7 0xccf4445bdc376fbf 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z666 : W := mkw 0x0106040420000800 0x3008302021000040 0x0000000000000000 0x0000000000000000

def z667 : W := mkw 0x1200001000009104 0x4890000080000488 0x0000000000000000 0x0000000000000000

def z668 : W := mkw 0x0011108059120000 0x0000888402c89000 0x0408080078000000 0x2020404003c00000

def z669 : W := mkw 0x810786a568701bc0 0x3c083c352b4380de 0x45c9880078701fe6 0x2a2e4c4003c380ff

def z670 : W := mkw 0x49804d0800000000 0x024c026840000000 0x0000000000000000 0x0000000000000000

def z671 : W := mkw 0x121112f04c5b9366 0x489088978262dc9b 0xd154a5f0007f01f2 0x8e8aa52f8003f80f

def z672 : W := mkw 0x7f805dd8c480fc00 0x03fc02eec62407e0 0x109321f00000fe0c 0x8084990f800007f0

def z673 : W := mkw 0xff8000108080ffc0 0x3ffc0000840407fe 0x40c380000000ffee 0x02061c00000007ff

def z674 : W := mkw 0x00080000000d0021 0xc000400000006801 0x80040400000f0010 0x0400202000007800

def z675 : W := mkw 0x8187ffffff70dbc0 0x3c0c3ffffffb86de 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z676 : W := mkw 0x00797ae25f5e0000 0x0003cbd712faf000 0xb73c6ff07fff0011 0xbdb9e37f83fff800

def z677 : W := mkw 0x007fa2273b7e0000 0x0003fd1139dbf000 0xaf2c5e0fffff0011 0x7d7962f07ffff800

def z678 : W := mkw 0x8186859de020d880 0x340c342cef0106c4 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z679 : W := mkw 0x161112f3dffff7e6 0xc8b088979effffbf 0xffffffffffffffff 0xffffffffffffffff

def z680 : W := mkw 0x0020200213060000 0x0001010010983000 0x82040400078f0010 0x14102020003c7800

def z681 : W := mkw 0x0000000008100240 0x0000000000408012 0x65ebca007870ffef 0x2b2f5e5003c387ff

def z682 : W := mkw 0x819797fdfd7adbc0 0x3c0cbcbfefebd6de 0xffffffffffffffff 0xffffffffffffffff

def z683 : W := mkw 0x0022200439120000 0x0001110021c89000 0x0408080078000000 0x2020404003c00000

def z684 : W := mkw 0x0200027004488100 0x4010001380224408 0x101021f000000000 0x8080810f80000000

def z685 : W := mkw 0x7f917ddeff92fe46 0x0bfc8beef7fc97f2 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z686 : W := mkw 0x120112f05dd0b740 0x0890089782ee85ba 0x77fbebf07ff0ffef 0xbbbfdf5f83ff87ff

def z687 : W := mkw 0x730074d47580bc00 0x039803a6a3ac05e0 0x36bb6bf07f80fe0d 0xb1b5db5f83fc07f0

def z688 : W := mkw 0xff8787bde8f0ffc0 0x3ffc3c3def4787fe 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z689 : W := mkw 0x007efd4f372e0000 0x0003f7ea79b97000 0x8a04140f878f0010 0x545020a07c3c7800

def z690 : W := mkw 0x8b8f8ffdec78dbc1 0x7c5c7c7fef63c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z691 : W := mkw 0x00220005a8374aea 0x900110002d41ba57 0xedefde0ff87fffff 0x6f6f7ef07fc3ffff

def z692 : W := mkw 0xbebbbbffffffffef 0xddf5dddfffffffff 0xffffffffffffffff 0xffffffffffffffff

def z693 : W := mkw 0xdb87dffdec70dbc0 0x3edc3effef6386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z694 : W := mkw 0x000102a048500000 0x0000081502428000 0x35386bf078700001 0xa9a9c35f83c38000

def z695 : W := mkw 0x7f827ddfffb0fec0 0x13fc13eefffd87f6 0x7ffbfbfffff0ffef 0xfbffdfdfffff87ff

def z696 : W := mkw 0x101112a0595b1766 0x4880889502cad8bb 0xc5cd8c00787f1ff6 0x2e2e6c6003c3f8ff

def z697 : W := mkw 0x0100000000001a40 0x38080000000000d2 0x0081000000001e04 0x00040800000000f0

def z698 : W := mkw 0xff97fffffffbffe6 0x7ffcbfffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z699 : W := mkw 0x121112f055cbb526 0x4890889782ae5da9 0x921425f0078f0010 0x9490a12f803c7800

def z700 : W := mkw 0x8186851da020dbc0 0x3c0c3428ed0106de 0x48c3900f8000ffee 0x42461c807c0007ff

def z701 : W := mkw 0x007fef2f2a7e0000 0x0003ff797953f000 0x8904140f807f0010 0x4c4820a07c03f800

def z702 : W := mkw 0xa42aa227bbff6feb 0xd52155113ddffb7f 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z703 : W := mkw 0x131716f47ddbbf66 0x7898b8b7a3eeddfb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z704 : W := mkw 0x1010100011020406 0x0080808000881020 0x0000000000000000 0x0000000000000000

def z705 : W := mkw 0x8c888b6b866c4081 0x8464445b5c336204 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z706 : W := mkw 0x0e888b7b86ece000 0x0074445bdc376700 0xbb3677ff87ffe019 0xddd9b3bffc3fff00

def z707 : W := mkw 0x0002832da8704ac0 0x100014196d438256 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z708 : W := mkw 0x717fffef7f7e1e4a 0x138bffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z709 : W := mkw 0x80078221087103ea 0xbc003c110843881f 0x41408000007001e2 0x0a0a04000003800f

def z710 : W := mkw 0x0008094a060c0000 0x0000404a50306000 0xba3477ff878f0011 0xd5d1a3bffc3c7800

def z711 : W := mkw 0x818787bde870d980 0x040c3c3def4386cc 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z712 : W := mkw 0x7f807ddef700dc00 0x03fc03eef7b806e0 0x1c9939fff8001e04 0xe0e4c9cfffc000f0

def z713 : W := mkw 0x01007dce77001800 0x000803ee73b800c0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z714 : W := mkw 0x24727007bbb76eea 0x912393803dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z715 : W := mkw 0xfe07fa631ff027c0 0x3ff03fd318ff813e 0x4340800007f001e2 0x1a1a0400003f800f

def z716 : W := mkw 0x00007dde77009000 0x000003eef3b80480 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z717 : W := mkw 0x005dffef776c0000 0x0002efff7bbb6000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z718 : W := mkw 0x006fefef6e7c0000 0x00037f7f7b73e000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z719 : W := mkw 0x007fa7af7b7e0000 0x0003fd3d7bdbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z720 : W := mkw 0x818302b5e870dbc0 0x3c0c1815af4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z721 : W := mkw 0x127172f05ddbb766 0x48938b9782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z722 : W := mkw 0x363332631fff27ee 0xd9b1999318fff93f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z723 : W := mkw 0x0e8000108081e120 0x4074000084040f09 0x404280000000e1ea 0x020214000000070f

def z724 : W := mkw 0x04222007bbb766e2 0x802111003dddbb37 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z725 : W := mkw 0x7fff823188fefc00 0x03fffc118c47f7e0 0x81870400007ffe1c 0x0c0c38200003fff0

def z726 : W := mkw 0x363332f7e66cd98c 0xd9b19997bf3366cc 0x181031ff80000000 0xc0c0818ffc000000

def z727 : W := mkw 0xff807ddef780fd00 0x2ffc03eef7bc07e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z728 : W := mkw 0x10199beb5f7e1646 0x0880ccdf5afbf0b2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z729 : W := mkw 0x007fffef7f7e0104 0x4803ffff7bfbf008 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z730 : W := mkw 0xff807494f181fda1 0xc7fc03a4a78c0fed 0x44cb88007800ffee 0x22265c4003c007ff

def z731 : W := mkw 0x117fffef7f7e1e46 0x388bffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z732 : W := mkw 0x8e8000108081e3e1 0xfc74000084040f1f 0x404280000000e1ea 0x020214000000070f

def z733 : W := mkw 0x2580059ce080fc00 0x012c002ce70407e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z734 : W := mkw 0x1e101842178b2426 0x40f080c210bc5921 0x82040400078f0010 0x14102020003c7800

def z735 : W := mkw 0x0000094b06240000 0x0000004a58312000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z736 : W := mkw 0xaaaaab7c3d5a8f4b 0x5555555be1ead47a 0x149929f078001e04 0xa0a4c94f83c000f0

def z737 : W := mkw 0x00222007bb374aea 0x900111003dd9ba57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z738 : W := mkw 0x242aa90fa2244888 0x912155487d112244 0x0800100f80000000 0x404000807c000000

def z739 : W := mkw 0xedeeed0fa2244880 0x376f77687d112244 0x0800100f80000000 0x404000807c000000

def z740 : W := mkw 0x00020007aa344ac0 0x100010003d51a256 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z741 : W := mkw 0x7108ffef776c1c00 0x038847ff7bbb60e0 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z742 : W := mkw 0x120010d05581b420 0x0090008682ac0da1 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z743 : W := mkw 0x0e888b7b86ede120 0x4074445bdc376f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z744 : W := mkw 0x717fffef7f7e1e46 0x0b8bffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z745 : W := mkw 0x9396954db5ab6ca6 0x749cb4aa6dad5b65 0x8a04140f878f0010 0x545020a07c3c7800

def z746 : W := mkw 0x00088b6b066d00a0 0x8000445b58336805 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z747 : W := mkw 0x7d807dcef7005c00 0x03ec03ee77b802e0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z748 : W := mkw 0x8ef77494f993e1a1 0xc477bba4a7cc9f0d 0x444a88007800e1ea 0x2222544003c0070f

def z749 : W := mkw 0x00000004b9936e62 0x0000000025cc9b73 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z750 : W := mkw 0x7f907ddef78afc00 0x03fc83eef7bc57e0 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z751 : W := mkw 0x25262407bbb76eea 0xb12931203dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z752 : W := mkw 0x120030d67780b400 0x00900186b3bc05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z753 : W := mkw 0x7f867ddef780fc00 0x33fc33eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z754 : W := mkw 0x120019da5780b400 0x009000ced2bc05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z755 : W := mkw 0xed8eed0fa2244881 0xb76c77687d112244 0x0800100f80000000 0x404000807c000000

def z756 : W := mkw 0x707fffef7f7e0400 0x0383ffff7bfbf020 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z757 : W := mkw 0x3077748479121e4e 0x1983bba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z758 : W := mkw 0x8e088b6b06ed21a1 0xc470445b5837690d 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z759 : W := mkw 0x8e87823188f1e3e1 0xfc743c118c478f1f 0x414280000070e1ea 0x0a0a14000003870f

def z760 : W := mkw 0x808787bde870d3c0 0x0c043c3def43869e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z761 : W := mkw 0x0180259ef300d800 0x000c012cf79806c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z762 : W := mkw 0x7e1112f05ddbb766 0x4bf0889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z763 : W := mkw 0xa42aa007bbb76eeb 0x952155003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z764 : W := mkw 0x005ddfeb5f7e0000 0x0002eeff5afbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z765 : W := mkw 0x001112e05d5a0240 0x0000889702ead012 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z766 : W := mkw 0x007b7ae77f7e0000 0x0003dbd73bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z767 : W := mkw 0x7f8000108081fc26 0x43fc000084040fe1 0x008300000000fe0c 0x00041800000007f0

def z768 : W := mkw 0x8d888d0fa2244881 0x846c44687d112244 0x0800100f80000000 0x404000807c000000

def z769 : W := mkw 0x0600005386a5e0a0 0x803000029c352f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z770 : W := mkw 0x7f8000108081fc2a 0x83fc000084040fe1 0x008300000000fe0c 0x00041800000007f0

def z771 : W := mkw 0x1e787842178f2427 0xc0f3c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z772 : W := mkw 0x127712f05ddbb766 0x4893b89782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z773 : W := mkw 0x1013108479121e46 0x1880988423c890f2 0x0489080078001e04 0x2024484003c000f0

def z774 : W := mkw 0x04000007a2a568a0 0x802000003d152b45 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z775 : W := mkw 0x800f8221087803c1 0x7c007c110843c01e 0x41408000007001e2 0x0a0a04000003800f

def z776 : W := mkw 0x0400832b82e560a0 0x802004195c172b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z777 : W := mkw 0x8187059ce810dbc0 0x3c0c382ce74086de 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z778 : W := mkw 0x121712f05ddbb766 0x7890b89782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z779 : W := mkw 0x121012f055cbb526 0x4090809782ae5da9 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z780 : W := mkw 0x002230c77f360000 0x000111863bf9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z781 : W := mkw 0x0e8009dac680f000 0x0074004ed6340780 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z782 : W := mkw 0x9c99998bdb3656c7 0x8ce4cccc5ed9b2b6 0x0c89180ff8001e04 0x606448c07fc000f0

def z783 : W := mkw 0x800f8b6b0e7c03c0 0x3c007c5b5873e01e 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z784 : W := mkw 0x006e8b6b066c0000 0x0003745b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z785 : W := mkw 0x001112e05ddb2766 0x4800889702eed93b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z786 : W := mkw 0xff807ddef780fd80 0x07fc03eef7bc07ec 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z787 : W := mkw 0x007fffef7f7e024a 0x1003ffff7bfbf012 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z788 : W := mkw 0x000002601ddb2662 0x0000001300eed933 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z789 : W := mkw 0x2e222007bbb76eeb 0xd17111003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z790 : W := mkw 0x006fefaf7b760000 0x00037f7d7bdbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z791 : W := mkw 0x038005dce480f800 0x001c002ee72407c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z792 : W := mkw 0x5ba25dd94c3792ea 0x92dd12eeca61bc97 0xd154a5f0007f01f2 0x8e8aa52f8003f80f

def z793 : W := mkw 0x5b807ddef700d800 0x02dc03eef7b806c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z794 : W := mkw 0x7177748479121e40 0x3b8bbba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z795 : W := mkw 0x807f8221087f03eb 0xd403fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z796 : W := mkw 0x807fffef7f7e0081 0x8403ffff7bfbf004 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z797 : W := mkw 0x738075dcf580fc00 0x039c03aee7ac07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z798 : W := mkw 0x01800ddee600d800 0x000c006ef73006c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z799 : W := mkw 0x007ffb6b1f7e0000 0x0003ffdb58fbf000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z800 : W := mkw 0x7f857ddef780fc00 0x2bfc2beef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z801 : W := mkw 0x8bdddff844489101 0x6c5eeeffc2224488 0x101021f000000000 0x8080810f80000000

def z802 : W := mkw 0x8e808b7b86e9e1a0 0x4474045bdc374f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z803 : W := mkw 0x8f8000108081f1a1 0xec7c000084040f8d 0x404280000000e1ea 0x020214000000070f

def z804 : W := mkw 0x0f0f0cc66e9d3a61 0xf87878663374e9d3 0x868d0c007f8f1e14 0x3434686003fc78f0

def z805 : W := mkw 0x82088b7b06eda1a1 0xc410445bd8376d0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z806 : W := mkw 0x0077748479120246 0x0803bba423c89012 0x0408080078000000 0x2020404003c00000

def z807 : W := mkw 0x2122248479121e4a 0x1109112423c890f2 0x0489080078001e04 0x2024484003c000f0

def z808 : W := mkw 0x7f805ddce480fc00 0x03fc02eee72407e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z809 : W := mkw 0x8e8808508489e1a1 0xc474404284244f0d 0x404280000000e1ea 0x020214000000070f

def z810 : W := mkw 0x126eed1f22a5b766 0x48937768f9152dbb 0x48c3900f8000ffee 0x42461c807c0007ff

def z811 : W := mkw 0x12787dde778fb426 0x4093c3eef3bc7da1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z812 : W := mkw 0x2033308479120e4a 0x1101998423c89072 0x0489080078001e04 0x2024484003c000f0

def z813 : W := mkw 0x36007ddef780fc00 0x01b003eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z814 : W := mkw 0x81878231087093c0 0x3c0c3c118843849e 0x41408000007001e2 0x0a0a04000003800f

def z815 : W := mkw 0x80078221087903e0 0x7c003c110843c81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z816 : W := mkw 0x000183b948709340 0x08000c1dca43849a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z817 : W := mkw 0x73007dde7780bc00 0x039803eef3bc05e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z818 : W := mkw 0x0037b7ef7f7e0000 0x0001bdbf7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z819 : W := mkw 0x8eee8b7b86ede1a1 0xc477745bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z820 : W := mkw 0x000020063b932662 0x0000010031dc9933 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z821 : W := mkw 0x3137348479121e4e 0x3989b9a423c890f2 0x0489080078001e04 0x2024484003c000f0

def z822 : W := mkw 0x801f8221087f03e7 0xfc00fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z823 : W := mkw 0x007f8221087e0246 0x0803fc110843f012 0x81040400007f0010 0x0c0820200003f800

def z824 : W := mkw 0x818787ade8704ac0 0x340c3c3d6f438256 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z825 : W := mkw 0x360000108081ff66 0x49b0000084040ffb 0x40c380000000ffee 0x02061c00000007ff

def z826 : W := mkw 0x717fffef7f7e1e40 0x3b8bffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z827 : W := mkw 0x7d807d9ef300dc00 0x03ec03ecf79806e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z828 : W := mkw 0x8e8000108081ebe1 0xd474000084040f5f 0x40c380000000ffee 0x02061c00000007ff

def z829 : W := mkw 0x7f80295eb780fc00 0x03fc014af5bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z830 : W := mkw 0x0a088b6b066c0001 0x4050445b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z831 : W := mkw 0x0007822108700340 0x08003c110843801a 0x41408000007001e2 0x0a0a04000003800f

def z832 : W := mkw 0x7fa07ddef784fc08 0x83fd03eef7bc27e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z833 : W := mkw 0x0117148479121a40 0x3808b8a423c890d2 0x0489080078001e04 0x2024484003c000f0

def z834 : W := mkw 0x0000023019d3a762 0x0000001180ce9d3b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z835 : W := mkw 0x004ccf6b066c0000 0x0002667b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z836 : W := mkw 0x007f8221087e0240 0x3803fc110843f012 0x81040400007f0010 0x0c0820200003f800

def z837 : W := mkw 0x00078221087002c0 0x10003c1108438016 0x41408000007001e2 0x0a0a04000003800f

def z838 : W := mkw 0xcf88cf7b86ede1a1 0xc67c467bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z839 : W := mkw 0x0082011da830cac0 0x10041008ed418656 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z840 : W := mkw 0x242220073bb7266a 0x8121110039ddb933 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z841 : W := mkw 0x06088b7b86ede1a0 0xc030445bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z842 : W := mkw 0x000102a059d32662 0x0000081502ce9933 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z843 : W := mkw 0x000000031bb72662 0x0000000018ddb933 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z844 : W := mkw 0x303332e77f7e1e4e 0x198199973bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z845 : W := mkw 0x9e8000108081e5a7 0xc4f4000084040f2d 0x404280000000e1ea 0x020214000000070f

def z846 : W := mkw 0x1380059ce080fc00 0x009c002ce70407e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z847 : W := mkw 0x00000b6a06480000 0x0000005b50324000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z848 : W := mkw 0x007fdfeb4e7e0000 0x0003feff5a73f000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z849 : W := mkw 0x121112f05d5a9344 0x4890889782ead49a 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z850 : W := mkw 0x0077748479120240 0x3803bba423c89012 0x0408080078000000 0x2020404003c00000

def z851 : W := mkw 0x858000108081fbe0 0xbc2c000084040fdf 0x40c380000000ffee 0x02061c00000007ff

def z852 : W := mkw 0x007f8fef6e7e0000 0x0003fc7f7b73f000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z853 : W := mkw 0x007f8221087e02c0 0x1003fc110843f016 0xc1448400007f01f2 0x0e0a24200003f80f

def z854 : W := mkw 0x20222007bb364eca 0x110111003dd9b276 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z855 : W := mkw 0x7f800ddee680fc00 0x03fc006ef73407e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z856 : W := mkw 0xff807ddef780fd01 0x47fc03eef7bc07e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z857 : W := mkw 0x26002056b780ec00 0x01300102b5bc0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z858 : W := mkw 0x7f8000108081fca0 0x83fc000084040fe5 0x40c380000000ffee 0x02061c00000007ff

def z859 : W := mkw 0x8180059ce000d980 0x040c002ce70006cc 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z860 : W := mkw 0x8186859de830dac0 0x340c342cef4186d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z861 : W := mkw 0x8b8787bde870dbc1 0x7c5c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z862 : W := mkw 0x123312f05ddbb76e 0x5891989782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z863 : W := mkw 0x8e888b7b86ece180 0x0474445bdc37670c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z864 : W := mkw 0xde88db7b86ede1a1 0xc6f446dbdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z865 : W := mkw 0x0008fb6b176c0000 0x000047db58bb6000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z866 : W := mkw 0x217fffef7f7e1e4a 0x390bffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z867 : W := mkw 0x007fffef7f7e1240 0x0803ffff7bfbf092 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z868 : W := mkw 0x7e0078d6f780fc00 0x03f003c6b7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z869 : W := mkw 0x007a7dcf7f3e0000 0x0003d3ee7bf9f000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z870 : W := mkw 0x7fa87ddef78ffc2b 0xc3fd43eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z871 : W := mkw 0x00787842178f2422 0x0003c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z872 : W := mkw 0x1e8000108081f766 0x48f4000084040fbb 0x40c380000000ffee 0x02061c00000007ff

def z873 : W := mkw 0x81878729087003c0 0x3c0c3c394843801e 0x41408000007001e2 0x0a0a04000003800f

def z874 : W := mkw 0x8c888b6b866d41a1 0xc464445b5c336a0d 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z875 : W := mkw 0x65226407bbb76eea 0x932913203dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z876 : W := mkw 0x0008ef6f266c0000 0x0000477b79336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z877 : W := mkw 0x8ecccf7b86ede1a1 0xc476667bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z878 : W := mkw 0xedaaed0fa2244889 0x976d57687d112244 0x0800100f80000000 0x404000807c000000

def z879 : W := mkw 0x24002007b3a56eea 0x912001003d9d2b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z880 : W := mkw 0x2400258ef3806c00 0x0120012c779c0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z881 : W := mkw 0x807ffa631f7e03c0 0x3c03ffd318fbf01e 0xc344840007ff01f2 0x1e1a2420003ff80f

def z882 : W := mkw 0x7e00784217832422 0x03f003c210bc1921 0x82040400078f0010 0x14102020003c7800

def z883 : W := mkw 0x81f87852970edbc0 0x3c0fc3c294b876de 0xc2c78400078ffffe 0x16163c20003c7fff

def z884 : W := mkw 0x7ff87ddef78ffc26 0x43ffc3eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z885 : W := mkw 0xff887ddef78dfda1 0xc7fc43eef7bc6fed 0xfeffffffff8fffff 0xf7f7fffffffc7fff

def z886 : W := mkw 0x10007dce77001400 0x008003ee73b800a0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z887 : W := mkw 0x7e287842178f242b 0xc3f143c210bc7921 0x82040400078f0010 0x14102020003c7800

def z888 : W := mkw 0x0028ab6b176e0000 0x0001455b58bb7000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z889 : W := mkw 0x1111148479121e46 0x088888a423c890f2 0x0489080078001e04 0x2024484003c000f0

def z890 : W := mkw 0x36222007bbb76eee 0xd1b111003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z891 : W := mkw 0x000107bc68509340 0x0800083de342849a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z892 : W := mkw 0x0008dfeb466c0000 0x000046ff5a336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z893 : W := mkw 0x00020005b9324ac0 0x100010002dc99256 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z894 : W := mkw 0x818f87bde878dbc1 0x7c0c7c3def43c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z895 : W := mkw 0x127ffa631fff2766 0x4893ffd318fff93b 0xc344840007ff01f2 0x1e1a2420003ff80f

def z896 : W := mkw 0x2400294eb7806c00 0x0120014a75bc0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z897 : W := mkw 0x04020007bbb76ee2 0x902010003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z898 : W := mkw 0x001112f05ddbb762 0x0800889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z899 : W := mkw 0x00330221087f02ea 0x900198110843f817 0xc1448400007f01f2 0x0e0a24200003f80f

def z900 : W := mkw 0x8e80833b82e5e1a1 0xc4740419dc172f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z901 : W := mkw 0x80088221087f03e3 0xc40044110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z902 : W := mkw 0x007776e77f7e0000 0x0003bbb73bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z903 : W := mkw 0x128011d8d580f400 0x0094008ec6ac07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z904 : W := mkw 0x0e088b7b06eda121 0xc070445bd8376d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z905 : W := mkw 0x002affef7f7e0000 0x000157ff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z906 : W := mkw 0x007f97ed7d7e0000 0x0003fcbf6bebf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z907 : W := mkw 0x8e8808128285e1a1 0xc474404094142f0d 0x404280000000e1ea 0x020214000000070f

def z908 : W := mkw 0x8087833da870cbc0 0x3c043c19ed43865e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z909 : W := mkw 0x000102b1c870d3c0 0x080008158e43869e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z910 : W := mkw 0x5b805ff844489100 0x42dc02ffc2224488 0x101021f000000000 0x8080810f80000000

def z911 : W := mkw 0x247ffa631fff26ea 0x9123ffd318fff937 0xc344840007ff01f2 0x1e1a2420003ff80f

def z912 : W := mkw 0x000102f04c589340 0x080008178262c49a 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z913 : W := mkw 0x001117ec7d5a0000 0x000088bf63ead000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z914 : W := mkw 0x018787bde870db40 0x080c3c3def4386da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z915 : W := mkw 0x2426a50fa2244888 0x912135287d112244 0x0800100f80000000 0x404000807c000000

def z916 : W := mkw 0x378035def780fc00 0x01bc01aef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z917 : W := mkw 0x000000905993b662 0x0000000482cc9db3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z918 : W := mkw 0x5b80059ce000d800 0x02dc002ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z919 : W := mkw 0x0000058ce0004800 0x0000002c67000240 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z920 : W := mkw 0x80178221087a03c0 0x3c00bc110843d01e 0xc1448400007f01f2 0x0e0a24200003f80f

def z921 : W := mkw 0x0180059ce000db40 0x080c002ce70006da 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z922 : W := mkw 0x010787bd68709b40 0x38083c3deb4384da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z923 : W := mkw 0x00130221087b03e6 0x580098110843d81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z924 : W := mkw 0xaca22007bbb76eeb 0x956511003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z925 : W := mkw 0x921992f05ddbb767 0x4c90cc9782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z926 : W := mkw 0xaceeed0fa2244889 0x956777687d112244 0x0800100f80000000 0x404000807c000000

def z927 : W := mkw 0x7ff07ddef782fc00 0x03ff83eef7bc17e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z928 : W := mkw 0x6d916f2eaa5b4b66 0x4b6c8b797552da5b 0xc944940f807f01f2 0x4e4a24a07c03f80f

def z929 : W := mkw 0x005dffee7f5a0000 0x0002efff73fad000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z930 : W := mkw 0x042200039bb766ea 0x902110001cddbb37 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z931 : W := mkw 0xf108f6a5716d1da1 0xc78847b52b8b68ed 0xc5cd8c00787f1ff6 0x2e2e6c6003c3f8ff

def z932 : W := mkw 0x245ddfe8c4c96eea 0x9122eeff46264b77 0x50d3a1f00000ffee 0x82869d0f800007ff

def z933 : W := mkw 0x121112e05ddb2666 0x4090889702eed933 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z934 : W := mkw 0x7f807ddef781fd20 0x43fc03eef7bc0fe9 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z935 : W := mkw 0x808083b9c060d180 0x0404041dce03068c 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z936 : W := mkw 0x819787bde872dbc6 0x3c0cbc3def4396de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z937 : W := mkw 0x0000059c60009000 0x0000002ce3000480 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z938 : W := mkw 0x7e787842178f242a 0x83f3c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z939 : W := mkw 0x818187bde870dbc0 0x0c0c0c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z940 : W := mkw 0x8e8000108081e3e7 0xcc74000084040f1f 0x404280000000e1ea 0x020214000000070f

def z941 : W := mkw 0x007fffef7f7e0a40 0x1003ffff7bfbf052 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z942 : W := mkw 0x8e80823180e1e1a1 0xc47404118c070f0d 0x414280000070e1ea 0x0a0a14000003870f

def z943 : W := mkw 0x7f80759cf180fc00 0x03fc03ace78c07e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z944 : W := mkw 0x7117748479121e46 0x3b88bba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z945 : W := mkw 0x101112e05ddb3666 0x0880889702eed9b3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z946 : W := mkw 0x7e8079dad780f400 0x03f403ced6bc07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z947 : W := mkw 0xd187d7bde870dbc0 0x3e8c3ebdef4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z948 : W := mkw 0x7fb07ddef78ffc2e 0xc3fd83eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z949 : W := mkw 0x3011308479121e46 0x0980898423c890f2 0x0489080078001e04 0x2024484003c000f0

def z950 : W := mkw 0xae2aaa631fff27eb 0xd571555318fff93f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z951 : W := mkw 0x8d8787bde870dbc1 0xbc6c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z952 : W := mkw 0x2180259cf100dc00 0x010c012ce78806e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z953 : W := mkw 0x00777fee7f5a0000 0x0003bbff73fad000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z954 : W := mkw 0x00087dce770c0000 0x000043ee73b86000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z955 : W := mkw 0x928000108081f7e6 0x4c94000084040fbf 0x40c380000000ffee 0x02061c00000007ff

def z956 : W := mkw 0x818287bde870dbc0 0x140c143def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z957 : W := mkw 0xae888b7b86ede9a9 0xd574445bdc376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z958 : W := mkw 0x01805ddce400d800 0x000c02eee72006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z959 : W := mkw 0x12303042178f2426 0x4091818210bc7921 0x82040400078f0010 0x14102020003c7800

def z960 : W := mkw 0x160000108081f7e6 0xc8b0000084040fbf 0x40c380000000ffee 0x02061c00000007ff

def z961 : W := mkw 0x000f8b6b0e7c0000 0x00007c5b5873e000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z962 : W := mkw 0x7133748479121e4e 0x1b899ba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z963 : W := mkw 0x107fffef7f7e1004 0x0883ffff7bfbf080 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z964 : W := mkw 0xff8000108081ffe1 0xfffc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z965 : W := mkw 0x7f887ddef784fc01 0x83fc43eef7bc27e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z966 : W := mkw 0x2e082842178d2421 0xc170414210bc6921 0x82040400078f0010 0x14102020003c7800

def z967 : W := mkw 0xae8000108081e9a9 0xd574000084040f4d 0x404280000000e1ea 0x020214000000070f

def z968 : W := mkw 0x0000836904680000 0x0000041b48234000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z969 : W := mkw 0x020002f044c9b120 0x4010001782264d89 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z970 : W := mkw 0x7f8030d6f780fc00 0x03fc0186b7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z971 : W := mkw 0xa5a5a7ba53c7b52a 0xad2d2d3dd29e3da9 0x921425f0078f0010 0x9490a12f803c7800

def z972 : W := mkw 0x7f807ddef781fca0 0x83fc03eef7bc0fe5 0x7efbfbffff80ffef 0xf3f7dfdffffc07ff

def z973 : W := mkw 0x8b888ff844489101 0x445c447fc2224488 0x101021f000000000 0x8080810f80000000

def z974 : W := mkw 0x000787af6a740000 0x00003c3d7b53a000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z975 : W := mkw 0x000102b059529340 0x0800081582ca949a 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z976 : W := mkw 0x88ffffef7f7e0001 0x0447ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z977 : W := mkw 0x800a8221087d03e1 0xd40054110843e81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z978 : W := mkw 0x20007dce77000c00 0x010003ee73b80060 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z979 : W := mkw 0xff807ddef780fc81 0x87fc03eef7bc07e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z980 : W := mkw 0x8080833980e1e1a0 0x04040419cc070f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z981 : W := mkw 0x7f807ddef781fc26 0x43fc03eef7bc0fe1 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z982 : W := mkw 0x131516f05ddbb766 0x6898a8b782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z983 : W := mkw 0x7f807ddef781fc20 0x03fc03eef7bc0fe1 0xffffffffffffffff 0xffffffffffffffff

def z984 : W := mkw 0x0077f7af7b760000 0x0003bfbd7bdbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z985 : W := mkw 0xdb99dff844489105 0x4edcceffc2224488 0x101021f000000000 0x8080810f80000000

def z986 : W := mkw 0x007fffef7f7e0340 0x0803ffff7bfbf01a 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z987 : W := mkw 0x0100058c60001800 0x0008002c630000c0 0x3cb97bfff8001e05 0xe1e5cbdfffc000f0

def z988 : W := mkw 0xac88a90fa2244881 0x856445487d112244 0x0800100f80000000 0x404000807c000000

def z989 : W := mkw 0x6c7fffef7f7e0000 0x0363ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z990 : W := mkw 0x240000039bb76eea 0x912000001cddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z991 : W := mkw 0xaf8000108081ffeb 0xfd7c000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z992 : W := mkw 0x258000108081feea 0x912c000084040ff7 0x40c380000000ffee 0x02061c00000007ff

def z993 : W := mkw 0x7e00784217812426 0x43f003c210bc0921 0x0200000007800000 0x10100000003c0000

def z994 : W := mkw 0x8e0f8a630efd23e1 0xfc707c531877e91f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z995 : W := mkw 0xc987cfbde870dbc0 0x3e4c3e7def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z996 : W := mkw 0x0068eb6b066c0000 0x0003475b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z997 : W := mkw 0x020102f05ddbb762 0x4810081782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z998 : W := mkw 0x7f807ddef785fc20 0x83fc03eef7bc2fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z999 : W := mkw 0x818e8d0fa2244880 0x340c74687d112244 0x0800100f80000000 0x404000807c000000

def z1000 : W := mkw 0x808783b9c870d3c0 0x3c043c1dce43869e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1001 : W := mkw 0x121012701ddba766 0x4090809380eedd3b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1002 : W := mkw 0x12181842178f2426 0x4090c0c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1003 : W := mkw 0x00007fee77480000 0x000003ff73ba4000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1004 : W := mkw 0x5bdddff844489104 0x4adeeeffc2224488 0x101021f000000000 0x8080810f80000000

def z1005 : W := mkw 0x120102f04cd9b766 0x489008178266cdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1006 : W := mkw 0x8e8000108081f3e1 0xcc74000084040f9f 0x40c380000000ffee 0x02061c00000007ff

def z1007 : W := mkw 0x898f8fbde870dbc1 0x3c4c7c7def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1008 : W := mkw 0x7e00784217852420 0x83f003c210bc2921 0x82040400078f0010 0x14102020003c7800

def z1009 : W := mkw 0x80888b7b866dc1a1 0xc404445bdc336e0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1010 : W := mkw 0x0e80095a8681e020 0x0074004ad4340f01 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1011 : W := mkw 0x0002000539b32662 0x0000100029cd9933 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1012 : W := mkw 0x007fffef7f7e0240 0x0003ffff7bfbf012 0xffffffffffffffff 0xffffffffffffffff

def z1013 : W := mkw 0x80098221087d03e1 0xcc004c110843e81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1014 : W := mkw 0x7177748479121e46 0x0b8bbba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1015 : W := mkw 0x7f887ddef78cfc00 0x03fc43eef7bc67e0 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1016 : W := mkw 0x1011748479121646 0x08808ba423c890b2 0x0489080078001e04 0x2024484003c000f0

def z1017 : W := mkw 0x121010d05d9bb666 0x4090808682ecddb3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1018 : W := mkw 0x80088b6b066c0180 0x0400445b5833600c 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z1019 : W := mkw 0x0480011b82a5e0a0 0x80240008dc152f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1020 : W := mkw 0x010787ade8705ac0 0x38083c3d6f4382d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1021 : W := mkw 0x7e0078421781242a 0x83f003c210bc0921 0x0200000007800000 0x10100000003c0000

def z1022 : W := mkw 0x818587bde060d980 0x2c0c2c3def0306cc 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1023 : W := mkw 0x7b807ddcf500dc00 0x03dc03eee7a806e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1024 : W := mkw 0x6d806d0fa2244880 0x836c03687d112244 0x0800100f80000000 0x404000807c000000

def z1025 : W := mkw 0x921792611dfb27e6 0x7c90bc9308efd93f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z1026 : W := mkw 0x81a787bde874dbc8 0xbc0d3c3def43a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1027 : W := mkw 0x24202006bb976e6a 0x8121010035dcbb73 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1028 : W := mkw 0x49ffffef7f7e0000 0x024fffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1029 : W := mkw 0x25a0259ef387fc2a 0x812d012cf79c3fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1030 : W := mkw 0x0186059ce000d800 0x300c302ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1031 : W := mkw 0x8f80059ce081f9a1 0xc47c002ce7040fcd 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z1032 : W := mkw 0x24332007bbb76eee 0x992199003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1033 : W := mkw 0x82888b7b86ede1a0 0x4414445bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1034 : W := mkw 0x0017ffef7f7a0000 0x0000bfff7bfbd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1035 : W := mkw 0x24020005b9b36eea 0x912010002dcd9b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1036 : W := mkw 0x81df87bde878dbc0 0x3c0efc3def43c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1037 : W := mkw 0x8f888b7b86edf9a1 0xc47c445bdc376fcd 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z1038 : W := mkw 0x36333094f993ffee 0xd9b19984a7cc9fff 0x44cb88007800ffee 0x22265c4003c007ff

def z1039 : W := mkw 0x818687bde060d980 0x340c343def0306cc 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1040 : W := mkw 0x802f8221087f03eb 0xfc017c110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1041 : W := mkw 0x5f805ddee680f800 0x02fc02eef73407c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1042 : W := mkw 0x721172f05ddbb766 0x4b908b9782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1043 : W := mkw 0x127fffef7f7e0004 0x4093ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1044 : W := mkw 0x260000108081efea 0xd130000084040f7f 0x40c380000000ffee 0x02061c00000007ff

def z1045 : W := mkw 0xeda6ed0fa2244888 0xb76d37687d112244 0x0800100f80000000 0x404000807c000000

def z1046 : W := mkw 0x7f8000108081fc21 0xc3fc000084040fe1 0x008300000000fe0c 0x00041800000007f0

def z1047 : W := mkw 0xdb8787bde870dbc0 0x3edc3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1048 : W := mkw 0x0007822108700240 0x38003c1108438012 0x0100000000700000 0x0808000000038000

def z1049 : W := mkw 0x807f8221087f03e6 0x7c03fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1050 : W := mkw 0x6d806d9ef380fc00 0x036c036cf79c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1051 : W := mkw 0x120002701ddbb766 0x4890001380eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1052 : W := mkw 0x0e8000108081e0a0 0x8074000084040f05 0x404280000000e1ea 0x020214000000070f

def z1053 : W := mkw 0x007f7dce7f1e0000 0x0003fbee73f8f000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z1054 : W := mkw 0x001112f05d5b9366 0x4800889782eadc9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1055 : W := mkw 0x8680837b86ede1a0 0xc434041bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1056 : W := mkw 0x8e998b7b86ede1a5 0xcc74cc5bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1057 : W := mkw 0x6d80059ce000d800 0x036c002ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1058 : W := mkw 0x120102b059d3b766 0x4890081582ce9dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1059 : W := mkw 0x939112f05ddbb766 0x6c9c889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1060 : W := mkw 0x808782318870c3c0 0x3c043c118c43861e 0x414280000070e1ea 0x0a0a14000003870f

def z1061 : W := mkw 0x007fffef7f7e0088 0x9003ffff7bfbf004 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1062 : W := mkw 0x000787ad68700240 0x00003c3d6b438012 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1063 : W := mkw 0x7f007dce77803c00 0x03f803ee73bc01e0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z1064 : W := mkw 0x007fb2e77f7e0000 0x0003fd973bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1065 : W := mkw 0x000a8b6f2e7c0000 0x0000545b7973e000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1066 : W := mkw 0x8c888b3b82e5e1a1 0x84644459dc172f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1067 : W := mkw 0x24002006bb936eea 0x9120010035dc9b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1068 : W := mkw 0x848000108081e1a0 0x8424000084040f0d 0x404280000000e1ea 0x020214000000070f

def z1069 : W := mkw 0x121112f05ddbb662 0x0090889782eeddb3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1070 : W := mkw 0x121112f05ddbb520 0x4090889782eedda9 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1071 : W := mkw 0x7f907ddef782fc06 0x03fc83eef7bc17e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1072 : W := mkw 0x007afb6f3f7e0000 0x0003d7db79fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1073 : W := mkw 0x1e1112f05ddbb767 0xc8f0889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1074 : W := mkw 0x0e080842178f2423 0xc070404210bc7921 0x82040400078f0010 0x14102020003c7800

def z1075 : W := mkw 0x9f8000108081ffe7 0xfcfc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1076 : W := mkw 0x000787bde870dbc0 0x18003c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1077 : W := mkw 0x9a9112f05ddbb767 0x4cd4889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1078 : W := mkw 0x000e8f6f266c0000 0x0000747b79336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1079 : W := mkw 0x807fffef7f7e0101 0x4403ffff7bfbf008 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1080 : W := mkw 0x00107dce770a0000 0x000083ee73b85000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z1081 : W := mkw 0x24282842178f242a 0x8121414210bc7921 0x82040400078f0010 0x14102020003c7800

def z1082 : W := mkw 0x060000108081e1a0 0xc030000084040f0d 0x404280000000e1ea 0x020214000000070f

def z1083 : W := mkw 0x04220007aab76aea 0x902110003d55bb57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1084 : W := mkw 0x018787bde870dac0 0x100c3c3def4386d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1085 : W := mkw 0x0f880ddee68df821 0xc07c406ef7346fc1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1086 : W := mkw 0x0200027015c9a520 0x4010001380ae4d29 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1087 : W := mkw 0x007eff6f376e0000 0x0003f7fb79bb7000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1088 : W := mkw 0xff88fddef780fc01 0x07fc47eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1089 : W := mkw 0x0019ffef7f7e0000 0x0000cfff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1090 : W := mkw 0x018707bce850db40 0x380c383de74286da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1091 : W := mkw 0x018007bce040d900 0x000c003de70206c8 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1092 : W := mkw 0x007efdcf772e0000 0x0003f7ee7bb97000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z1093 : W := mkw 0x246ea007bbb76eea 0x912375003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1094 : W := mkw 0x80778221087203c0 0x3c03bc110843901e 0x41408000007001e2 0x0a0a04000003800f

def z1095 : W := mkw 0x00178221087b0366 0x4800bc110843d81b 0xc1448400007f01f2 0x0e0a24200003f80f

def z1096 : W := mkw 0x0180059ce000dac0 0x100c002ce70006d6 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z1097 : W := mkw 0x00000094e000d800 0x00000004a70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1098 : W := mkw 0x8eaa8b7b86ede1a9 0xd475545bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1099 : W := mkw 0x6f806d5eb780ec00 0x037c036af5bc0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1100 : W := mkw 0x6d807dcef7806c00 0x036c03ee77bc0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1101 : W := mkw 0x002a8221087f02ea 0x900154110843f817 0xc1448400007f01f2 0x0e0a24200003f80f

def z1102 : W := mkw 0x0022294f3f360000 0x0001114a79f9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1103 : W := mkw 0xa4a2a10fa2244888 0x952515087d112244 0x0800100f80000000 0x404000807c000000

def z1104 : W := mkw 0x8e88895b86a5e0a1 0x8474444adc352f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1105 : W := mkw 0x81a787bde872dbca 0x3c0d3c3def4396de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1106 : W := mkw 0x021112f05ddbb360 0x4810889782eedd9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1107 : W := mkw 0x5b805ddcf580fc00 0x02dc02eee7ac07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1108 : W := mkw 0x5a7fffef7f7e0000 0x02d3ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1109 : W := mkw 0x120000108081ffe6 0x5890000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1110 : W := mkw 0x3022308479121e4a 0x1181118423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1111 : W := mkw 0x00088b7b066c8100 0x0000445bd8336408 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1112 : W := mkw 0x0200027306eda120 0x4010001398376d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1113 : W := mkw 0x107fffef7f7e1400 0x0083ffff7bfbf0a0 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1114 : W := mkw 0x7e00784217892420 0x43f003c210bc4921 0x82040400078f0010 0x14102020003c7800

def z1115 : W := mkw 0xff807ddef780fc80 0x37fc03eef7bc07e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1116 : W := mkw 0x8deeed0fa2244881 0xb46f77687d112244 0x0800100f80000000 0x404000807c000000

def z1117 : W := mkw 0x9a889bf844489101 0x44d444dfc2224488 0x101021f000000000 0x8080810f80000000

def z1118 : W := mkw 0x00088b6b06ed2020 0x0000445b58376901 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1119 : W := mkw 0x010f8fef6e7c1a40 0x38087c7f7b73e0d2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1120 : W := mkw 0x26202042178f242a 0xc131010210bc7921 0x82040400078f0010 0x14102020003c7800

def z1121 : W := mkw 0x121112f055c9b524 0x4890889782ae4da9 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1122 : W := mkw 0x8488833b82ede1a1 0xc4244419dc176f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1123 : W := mkw 0x81ef87bde874dbc0 0x3c0f7c3def43a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1124 : W := mkw 0x8608827386ede1a1 0xc43044139c376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1125 : W := mkw 0x80118221087b03e6 0x4c008c110843d81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1126 : W := mkw 0x80078221087103e6 0x7c003c110843881f 0x41408000007001e2 0x0a0a04000003800f

def z1127 : W := mkw 0x0e880b7a86cde121 0xc074405bd4366f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1128 : W := mkw 0x2022748479120e4a 0x110113a423c89072 0x0489080078001e04 0x2024484003c000f0

def z1129 : W := mkw 0x9e8000108081f1a5 0xccf4000084040f8d 0x404280000000e1ea 0x020214000000070f

def z1130 : W := mkw 0xff8000108081ffea 0xbffc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1131 : W := mkw 0x807fffef7f7e0180 0x0403ffff7bfbf00c 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z1132 : W := mkw 0x8e8e8b7b86ede1a1 0xf474745bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1133 : W := mkw 0x2c2a2807bbb76eeb 0x916151403dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1134 : W := mkw 0x24002006b3816c20 0x01200100359c0b61 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1135 : W := mkw 0x101112b059d3b766 0x0880889582ce9dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1136 : W := mkw 0xff8000108081ffe6 0x7ffc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1137 : W := mkw 0x005d8b6b066c0000 0x0002ec5b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1138 : W := mkw 0x24022007bbb56ee0 0x912011003dddab77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1139 : W := mkw 0x202220073bb72e6a 0x1101110039ddb973 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1140 : W := mkw 0x818107bce850dbc0 0x3c0c083de74286de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1141 : W := mkw 0x71227dcf7f361e4a 0x138913ee7bf9b0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1142 : W := mkw 0x00000263066c0000 0x0000001318336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1143 : W := mkw 0x800782b5e870dbc0 0x3c003c15af4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1144 : W := mkw 0x24222007bbb66ec0 0x112111003dddb376 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1145 : W := mkw 0x120010d4f580fc00 0x00900086a7ac07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1146 : W := mkw 0x0058db6b066c0000 0x0002c6db58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1147 : W := mkw 0x04222007bbb76ae0 0x902111003dddbb57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1148 : W := mkw 0x0107048479121e42 0x3808382423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1149 : W := mkw 0x818183b9c870dbc0 0x3c0c0c1dce4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1150 : W := mkw 0x002222673f7e0000 0x0001111339fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1151 : W := mkw 0xfe8000108081e5a1 0xc7f4000084040f2d 0x404280000000e1ea 0x020214000000070f

def z1152 : W := mkw 0xa58787bde870dbc8 0xbd2c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1153 : W := mkw 0x24272007bbb76eea 0xb92139003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1154 : W := mkw 0x007fffef7f7e0642 0x0003ffff7bfbf032 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1155 : W := mkw 0x6f806ddee680f800 0x037c036ef73407c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1156 : W := mkw 0x7fccfddef780fc00 0x03fe67eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1157 : W := mkw 0x125556f05ddbb766 0x4892aab782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1158 : W := mkw 0x007774847912024a 0x1003bba423c89012 0x0408080078000000 0x2020404003c00000

def z1159 : W := mkw 0x818000108081ffe2 0x3c0c000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1160 : W := mkw 0x800f8221087c03c0 0x3c007c110843e01e 0xc1448400007f01f2 0x0e0a24200003f80f

def z1161 : W := mkw 0x12107842178b2426 0x409083c210bc5921 0x82040400078f0010 0x14102020003c7800

def z1162 : W := mkw 0x362030421787242a 0x81b1018210bc3921 0x82040400078f0010 0x14102020003c7800

def z1163 : W := mkw 0x007f8221087e024a 0x1003fc110843f012 0x81040400007f0010 0x0c0820200003f800

def z1164 : W := mkw 0xae888b7b86ede5ab 0xc574445bdc376f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1165 : W := mkw 0x7fe87ddef784fc00 0x03ff43eef7bc27e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1166 : W := mkw 0x7f917ddef780fc04 0x0bfc8beef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1167 : W := mkw 0x838587f844489100 0x6c1c2c3fc2224488 0x101021f000000000 0x8080810f80000000

def z1168 : W := mkw 0x818587bce850db40 0x2c0c2c3de74286da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1169 : W := mkw 0x24020007aab56eea 0x912010003d55ab77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1170 : W := mkw 0x307fffef7f7e1e4e 0x1983ffff7bfbf0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1171 : W := mkw 0xedeeed0fa2244881 0x876f77687d112244 0x0800100f80000000 0x404000807c000000

def z1172 : W := mkw 0x8c888b7b866cc181 0x8464445bdc33660c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1173 : W := mkw 0x5a115af05ddbb766 0x4ad08ad782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1174 : W := mkw 0x2ca2290fa2244888 0x916511487d112244 0x0800100f80000000 0x404000807c000000

def z1175 : W := mkw 0xae8000108081e5ab 0xc574000084040f2d 0x404280000000e1ea 0x020214000000070f

def z1176 : W := mkw 0x5b807dde7780b400 0x02dc03eef3bc05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1177 : W := mkw 0x818f87bde874dbc1 0xbc0c7c3def43a6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1178 : W := mkw 0x040000038ab562e0 0x802000001c55ab17 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1179 : W := mkw 0x0079fbeb5f7e0000 0x0003cfdf5afbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1180 : W := mkw 0x929193f844489104 0x4c948c9fc2224488 0x101021f000000000 0x8080810f80000000

def z1181 : W := mkw 0x0078ffef776e0000 0x0003c7ff7bbb7000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1182 : W := mkw 0x8182059de830dbc0 0x3c0c102cef4186de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1183 : W := mkw 0x80088b6b066c0081 0x8400445b58336004 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1184 : W := mkw 0x8e8000108081e3eb 0xd474000084040f1f 0x404280000000e1ea 0x020214000000070f

def z1185 : W := mkw 0x125d92f05ddbb766 0x4892ec9782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1186 : W := mkw 0x819597f844489100 0x2c0cacbfc2224488 0x101021f000000000 0x8080810f80000000

def z1187 : W := mkw 0xee88eb7b86ede1a1 0xc774475bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1188 : W := mkw 0x138015dce400d800 0x009c00aee72006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1189 : W := mkw 0x007dffeb576e0000 0x0003efff5abb7000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1190 : W := mkw 0x81e7e7bde870dbc0 0x3c0f3f3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1191 : W := mkw 0x5180559ce000d800 0x028c02ace70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1192 : W := mkw 0x240000108081ffea 0x9920000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1193 : W := mkw 0x818d8ff844489100 0x2c0c6c7fc2224488 0x101021f000000000 0x8080810f80000000

def z1194 : W := mkw 0x80028221087003c0 0x140014110843801e 0x41408000007001e2 0x0a0a04000003800f

def z1195 : W := mkw 0x817fffef7f7e1bc0 0x3c0bffff7bfbf0de 0xfffdffffffff1ff7 0xffffeffffffff8ff

def z1196 : W := mkw 0xef8000108081e9a1 0xc77c000084040f4d 0x404280000000e1ea 0x020214000000070f

def z1197 : W := mkw 0x00207dce77060000 0x000103ee73b83000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z1198 : W := mkw 0x006efdcf7f360000 0x000377ee7bf9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1199 : W := mkw 0x84888b7b86ede1a0 0x8424445bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1200 : W := mkw 0x000787ed6c780000 0x00003c3f6b63c000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1201 : W := mkw 0x0e088b6b86ed60a1 0xc070445b5c376b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1202 : W := mkw 0x0000832b02640000 0x0000041958132000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1203 : W := mkw 0x00007dce7f120000 0x000003ee73f89000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1204 : W := mkw 0x24222007aab56ae8 0x912111003d55ab57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1205 : W := mkw 0x121597f844489104 0x4890acbfc2224488 0x101021f000000000 0x8080810f80000000

def z1206 : W := mkw 0x7fa27494f993feea 0x93fd13a4a7cc9ff7 0x44cb88007800ffee 0x22265c4003c007ff

def z1207 : W := mkw 0x0077f7ed7d7a0000 0x0003bfbf6bebd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1208 : W := mkw 0x0280037884c9e120 0x4014001bc4264f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1209 : W := mkw 0x018015dcf500d800 0x000c00aee7a806c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1210 : W := mkw 0x7e00784217812421 0xc3f003c210bc0921 0x0200000007800000 0x10100000003c0000

def z1211 : W := mkw 0x808083398870c3c0 0x04040419cc43861e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1212 : W := mkw 0x80178221087203c6 0x3c00bc110843901e 0x41408000007001e2 0x0a0a04000003800f

def z1213 : W := mkw 0x0022a32f3b760000 0x0001151979dbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1214 : W := mkw 0x111797ed7d7a1e46 0x3888bcbf6bebd0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1215 : W := mkw 0x8e8d8b7b86ede1a1 0xec746c5bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1216 : W := mkw 0x00088b6b866c4080 0x0000445b5c336204 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1217 : W := mkw 0x8e88801180a5e1a1 0xc47444008c052f0d 0x404280000000e1ea 0x020214000000070f

def z1218 : W := mkw 0x24202007b3a76caa 0x812101003d9d3b65 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1219 : W := mkw 0x8f888b7b86edf1a1 0xec7c445bdc376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1220 : W := mkw 0x75007dcef7807c00 0x03a803ee77bc03e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1221 : W := mkw 0x8e8889188081e1a1 0xc4744448c4040f0d 0x404280000000e1ea 0x020214000000070f

def z1222 : W := mkw 0x240030c6f7806c00 0x0120018637bc0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1223 : W := mkw 0x007fffef666c0000 0x0003ffff7b336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1224 : W := mkw 0x00088b6b066d0120 0x4000445b58336809 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z1225 : W := mkw 0x1180159cf100dc00 0x008c00ace78806e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1226 : W := mkw 0x8107862528700bc0 0x3c083c312943805e 0x41408000007001e2 0x0a0a04000003800f

def z1227 : W := mkw 0x0d800d9ee200d800 0x006c006cf71006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1228 : W := mkw 0xff84fddef780fc00 0x27fc27eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1229 : W := mkw 0x0077748479121240 0x0803bba423c89092 0x0489080078001e04 0x2024484003c000f0

def z1230 : W := mkw 0x101112f05d5a9746 0x0880889782ead4ba 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1231 : W := mkw 0x00278221087702ea 0x90013c110843b817 0xc1448400007f01f2 0x0e0a24200003f80f

def z1232 : W := mkw 0x0180059cf180fc00 0x000c002ce78c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1233 : W := mkw 0x0000000199b366e2 0x000000000ccd9b37 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1234 : W := mkw 0x0187059de830dac0 0x380c382cef4186d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1235 : W := mkw 0x0180059de020d880 0x000c002cef0106c4 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1236 : W := mkw 0x139117f844489104 0x489c88bfc2224488 0x101021f000000000 0x8080810f80000000

def z1237 : W := mkw 0x107fffef7f7e0406 0x0083ffff7bfbf020 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1238 : W := mkw 0x5b9112f05ddbb766 0x4adc889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1239 : W := mkw 0x001312e57d7a0000 0x000098972bebd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1240 : W := mkw 0x000010c05d932662 0x0000008602ec9933 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1241 : W := mkw 0x71807ddef700dc00 0x038c03eef7b806e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1242 : W := mkw 0x8182833da870dbc0 0x3c0c1419ed4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1243 : W := mkw 0xaea22014b993efeb 0xd5751100a5cc9f7f 0x44cb88007800ffee 0x22265c4003c007ff

def z1244 : W := mkw 0x2177748479121e4a 0x390bbba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1245 : W := mkw 0x007fef6f2e7e0000 0x0003ff7b7973f000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1246 : W := mkw 0x7f807ddef780fc88 0x93fc03eef7bc07e4 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1247 : W := mkw 0x9e888b7b86ede5a7 0xc4f4445bdc376f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1248 : W := mkw 0x000787ad79720000 0x00003c3d6bcb9000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1249 : W := mkw 0x25a2250fa2244888 0x912d11287d112244 0x0800100f80000000 0x404000807c000000

def z1250 : W := mkw 0x8e80027386ede1a1 0xc47400139c376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1251 : W := mkw 0x2ea8295eb78fec2b 0xc175414af5bc7f61 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1252 : W := mkw 0x007fffef776e0000 0x0003ffff7bbb7000 0x9a1435ff878f0010 0xd4d0a1affc3c7800

def z1253 : W := mkw 0x001f9fef7f7e0000 0x0000fcff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1254 : W := mkw 0x7fa07ddef782fc0a 0x03fd03eef7bc17e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1255 : W := mkw 0x7f8000108081fd20 0x43fc000084040fe9 0x40c380000000ffee 0x02061c00000007ff

def z1256 : W := mkw 0x8180059ce000d900 0x2c0c002ce70006c8 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1257 : W := mkw 0xdbdddff844489100 0x2edeeeffc2224488 0x101021f000000000 0x8080810f80000000

def z1258 : W := mkw 0xe187e7bde870dbc0 0x3f0c3f3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1259 : W := mkw 0x8080833da060c980 0x04040419ed03064c 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1260 : W := mkw 0x00007dcef7004800 0x000003ee77b80240 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1261 : W := mkw 0x2e8000108081eeea 0x9174000084040f77 0x40c380000000ffee 0x02061c00000007ff

def z1262 : W := mkw 0x00030221087003c0 0x180018110843801e 0x41408000007001e2 0x0a0a04000003800f

def z1263 : W := mkw 0x207fffef7f7e0808 0x1103ffff7bfbf040 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1264 : W := mkw 0x0e88095b86ade0a1 0xc074404adc356f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1265 : W := mkw 0xff8000108081ffeb 0xd7fc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1266 : W := mkw 0x00110221087f03e6 0xc80088110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1267 : W := mkw 0x0c088b6b066c0001 0x8060445b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1268 : W := mkw 0x202aab6f3f7e0e4a 0x1101555b79fbf072 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1269 : W := mkw 0x8f8000108081e9a1 0xf47c000084040f4d 0x404280000000e1ea 0x020214000000070f

def z1270 : W := mkw 0x017fffef7f7e1800 0x000bffff7bfbf0c0 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1271 : W := mkw 0x2e787842178f242b 0xc173c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1272 : W := mkw 0x242020039bb766ea 0x812101001cddbb37 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1273 : W := mkw 0x7f907ddef788fc04 0x43fc83eef7bc47e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1274 : W := mkw 0x0200837904e9a120 0x4010041bc8274d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1275 : W := mkw 0x1f801ddef780fc00 0x00fc00eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1276 : W := mkw 0x207fffef7f7e0c00 0x0103ffff7bfbf060 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1277 : W := mkw 0xbe8000108081ffef 0xddf4000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1278 : W := mkw 0x363030d6f78ffc2e 0xc1b18186b7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1279 : W := mkw 0x24226d0fa2244888 0x912113687d112244 0x0800100f80000000 0x404000807c000000

def z1280 : W := mkw 0x120012f05ddbb762 0x4090009782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1281 : W := mkw 0x0077748479120a40 0x1003bba423c89052 0x0489080078001e04 0x2024484003c000f0

def z1282 : W := mkw 0x12595af05ddbb766 0x4892cad782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1283 : W := mkw 0x12199bf844489104 0x4890ccdfc2224488 0x101021f000000000 0x8080810f80000000

def z1284 : W := mkw 0x24303042178f242a 0x8121818210bc7921 0x82040400078f0010 0x14102020003c7800

def z1285 : W := mkw 0x0180059ce810da40 0x000c002ce74086d2 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1286 : W := mkw 0x838000108081fbe0 0x7c1c000084040fdf 0x40c380000000ffee 0x02061c00000007ff

def z1287 : W := mkw 0x207fffef7f7e040a 0x0103ffff7bfbf020 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1288 : W := mkw 0x020000501d93a662 0x0010000280ec9d33 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1289 : W := mkw 0x008103b8c850d340 0x0804081dc642869a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1290 : W := mkw 0x8180059ce000d880 0x340c002ce70006c4 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1291 : W := mkw 0x80018221087003c0 0x0c000c110843801e 0x41408000007001e2 0x0a0a04000003800f

def z1292 : W := mkw 0x6da22007bbb76eea 0x936d11003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1293 : W := mkw 0x0080011ca000c800 0x00040008e5000640 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1294 : W := mkw 0x8186873da870cbc0 0x340c3439ed43865e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1295 : W := mkw 0x24772007bbb76eea 0x9123b9003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1296 : W := mkw 0x00220005b9b76eea 0x900110002dcdbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1297 : W := mkw 0x80078221087103e1 0xfc003c110843881f 0x41408000007001e2 0x0a0a04000003800f

def z1298 : W := mkw 0x0600027286c9e120 0x4030001394364f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1299 : W := mkw 0x7f917494f993ff66 0x4bfc8ba4a7cc9ffb 0x44cb88007800ffee 0x22265c4003c007ff

def z1300 : W := mkw 0x7f987ddef78ffc27 0xc3fcc3eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1301 : W := mkw 0x007f8221087f0262 0x0003fc110843f813 0xc1448400007f01f2 0x0e0a24200003f80f

def z1302 : W := mkw 0x3e8039def780fc00 0x01f401cef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1303 : W := mkw 0x806f8221087403c0 0x3c037c110843a01e 0x41408000007001e2 0x0a0a04000003800f

def z1304 : W := mkw 0x6180659ce000d800 0x030c032ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1305 : W := mkw 0x7e787842178f2426 0x43f3c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1306 : W := mkw 0xa5a22007bbb76eea 0xb52d11003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1307 : W := mkw 0x0e800b7b86ede1a0 0xc074005bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1308 : W := mkw 0xa5eeed0fa2244888 0xb52f77687d112244 0x0800100f80000000 0x404000807c000000

def z1309 : W := mkw 0x7fa27ddef780fc08 0x13fd13eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1310 : W := mkw 0x8e800b7a86c9e1a1 0xc474005bd4364f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1311 : W := mkw 0x24222006bb936e6a 0x1121110035dc9b73 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1312 : W := mkw 0x2f802ddef780fc00 0x017c016ef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1313 : W := mkw 0x001112e35f7e0000 0x000088971afbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1314 : W := mkw 0x6d807ddef700d800 0x036c03eef7b806c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1315 : W := mkw 0x807fffef7f7e0100 0x2c03ffff7bfbf008 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1316 : W := mkw 0x0b800ddce400d800 0x005c006ee72006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1317 : W := mkw 0x7177748479121e4a 0x138bbba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1318 : W := mkw 0x2023208479121e4a 0x1901190423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1319 : W := mkw 0x121110d05d93b666 0x0890888682ec9db3 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1320 : W := mkw 0x010706b5e870dbc0 0x38083835af4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1321 : W := mkw 0x9e911090d993f7e7 0xccf4888486cc9fbf 0x44cb88007800ffee 0x22265c4003c007ff

def z1322 : W := mkw 0x7e007dcef7806c00 0x03f003ee77bc0360 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1323 : W := mkw 0x8e80095b86a5e1a1 0xc474004adc352f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1324 : W := mkw 0x120012f055c9b766 0x4890009782ae4dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1325 : W := mkw 0x242078421787242a 0x812103c210bc3921 0x82040400078f0010 0x14102020003c7800

def z1326 : W := mkw 0xa426a007bbb76eea 0xb52135003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1327 : W := mkw 0x002322a77b760000 0x000119153bdbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1328 : W := mkw 0x517fffef7f7e1000 0x028bffff7bfbf080 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1329 : W := mkw 0x021112f05ddba762 0x4010889782eedd3b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1330 : W := mkw 0x007fab6f3f7e0000 0x0003fd5b79fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1331 : W := mkw 0x531156f05ddbb766 0x4a988ab782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1332 : W := mkw 0x24787dcef78f6c2a 0x8123c3ee77bc7b61 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1333 : W := mkw 0x005fdfef6e7c0000 0x0002feff7b73e000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1334 : W := mkw 0x818f87bde87cdbc0 0x3c0c7c3def43e6de 0xfdfffffff87fffff 0xefefffffffc3ffff

def z1335 : W := mkw 0x0200027184e9e1a0 0x401000138c274f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1336 : W := mkw 0x007f9beb5f7e0000 0x0003fcdf5afbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1337 : W := mkw 0x807fffef7f7e0080 0x3403ffff7bfbf004 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1338 : W := mkw 0x002220073bb726ea 0x9001110039ddb937 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1339 : W := mkw 0x5f805ddad780f400 0x02fc02eed6bc07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1340 : W := mkw 0x00111bea5f5a0000 0x000088df52fad000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1341 : W := mkw 0x24222007b3a56ca8 0x912111003d9d2b65 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1342 : W := mkw 0x818587b9c870d3c0 0x2c0c2c3dce43869e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1343 : W := mkw 0x805f8221087803c0 0x3c02fc110843c01e 0x41408000007001e2 0x0a0a04000003800f

def z1344 : W := mkw 0xa48000108081efea 0x9524000084040f7f 0x40c380000000ffee 0x02061c00000007ff

def z1345 : W := mkw 0x1e081842178d2421 0xc0f040c210bc6921 0x82040400078f0010 0x14102020003c7800

def z1346 : W := mkw 0x7e222007bbb76eea 0x93f111003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1347 : W := mkw 0x803b8221087f03ef 0xdc01dc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1348 : W := mkw 0x7fe67ddef780fc00 0x03ff33eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1349 : W := mkw 0x00777dcf7f360000 0x0003bbee7bf9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1350 : W := mkw 0x7f80259ef380fc00 0x03fc012cf79c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1351 : W := mkw 0x005ddff844489100 0x0802eeffc2224488 0x101021f000000000 0x8080810f80000000

def z1352 : W := mkw 0x0127248479121a40 0x3809392423c890d2 0x0489080078001e04 0x2024484003c000f0

def z1353 : W := mkw 0x040000029b936662 0x0020000014dc9b33 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1354 : W := mkw 0x24002007bbb76ee2 0x812001003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1355 : W := mkw 0x02000b7a06c9a120 0x4010005bd0364d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1356 : W := mkw 0x20222005b9b36eea 0x110111002dcd9b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1357 : W := mkw 0x80278221087603c0 0x3c013c110843b01e 0xc1448400007f01f2 0x0e0a24200003f80f

def z1358 : W := mkw 0x00020235a870cbc0 0x10001011ad43865e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1359 : W := mkw 0x0008ab6f376c0000 0x0000455b79bb6000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1360 : W := mkw 0x000102b4e850db40 0x08000815a74286da 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1361 : W := mkw 0x000302a5e8704ac0 0x100018152f438256 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1362 : W := mkw 0x7ff87ddef78ffc2a 0x83ffc3eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1363 : W := mkw 0x8e808b7b86e5e1a0 0x8474045bdc372f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1364 : W := mkw 0x93971494f993ffe6 0x7c9cb8a4a7cc9fff 0x44cb88007800ffee 0x22265c4003c007ff

def z1365 : W := mkw 0x617fffef7f7e0800 0x030bffff7bfbf040 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1366 : W := mkw 0x00797fee7f5e0000 0x0003cbff73faf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1367 : W := mkw 0x00230221087703ea 0x980118110843b81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1368 : W := mkw 0x80278221087203ca 0x3c013c110843901e 0x41408000007001e2 0x0a0a04000003800f

def z1369 : W := mkw 0x7f807ddef783fc22 0x03fc03eef7bc1fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1370 : W := mkw 0xdb8ddff844489101 0x6edc6effc2224488 0x101021f000000000 0x8080810f80000000

def z1371 : W := mkw 0x7b807dde77009c00 0x03dc03eef3b804e0 0x3eb97bffff801e05 0xf1f5cbdffffc00f0

def z1372 : W := mkw 0x8184859ce000d800 0x240c242ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1373 : W := mkw 0x00089beb576c0000 0x000044df5abb6000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1374 : W := mkw 0x93dddff844489104 0x6c9eeeffc2224488 0x101021f000000000 0x8080810f80000000

def z1375 : W := mkw 0x0e80095a9780e400 0x0074004ad4bc0720 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1376 : W := mkw 0x007fffef7f7e0246 0x0803ffff7bfbf012 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1377 : W := mkw 0x0027ffef7f760000 0x00013fff7bfbb000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1378 : W := mkw 0x8c8a890fa2244881 0x946454487d112244 0x0800100f80000000 0x404000807c000000

def z1379 : W := mkw 0xdbdddff844489101 0x46deeeffc2224488 0x101021f000000000 0x8080810f80000000

def z1380 : W := mkw 0x2580259ee200d800 0x012c012cf71006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1381 : W := mkw 0x2480211eb380ec00 0x01240108f59c0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1382 : W := mkw 0x770074d6f780fc00 0x03b803a6b7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1383 : W := mkw 0x120015dc7580b400 0x009000aee3ac05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1384 : W := mkw 0x001102b059dbb766 0x4800881582ceddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1385 : W := mkw 0x7f8000108081ffee 0xdbfc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1386 : W := mkw 0x121112f05ddab740 0x0890889782eed5ba 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1387 : W := mkw 0x81f787bde872dbc0 0x3c0fbc3def4396de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1388 : W := mkw 0x7100748479121e42 0x038803a423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1389 : W := mkw 0x80178221087803c4 0x7c00bc110843c01e 0x41408000007001e2 0x0a0a04000003800f

def z1390 : W := mkw 0x9adddff844489105 0x4cd6eeffc2224488 0x101021f000000000 0x8080810f80000000

def z1391 : W := mkw 0x7180059ce000dc00 0x038c002ce70006e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1392 : W := mkw 0x8e888b7a86c9e121 0x4474445bd4364f09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1393 : W := mkw 0x01f87ddef70ed800 0x000fc3eef7b876c0 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1394 : W := mkw 0x00007dcf77240000 0x000003ee7bb92000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1395 : W := mkw 0x021102f04cdbb366 0x481088178266dd9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1396 : W := mkw 0x807f8221087f03e7 0xcc03fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1397 : W := mkw 0x00088fef666c0000 0x0000447f7b336000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1398 : W := mkw 0x00088b6b1f7e0000 0x0000445b58fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1399 : W := mkw 0x24022007bbb36ee2 0x112011003ddd9b77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1400 : W := mkw 0x0022258f7b360000 0x0001112c7bd9b000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1401 : W := mkw 0x00220221087f03ea 0xd00110110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1402 : W := mkw 0x007fffef7f7e02c0 0x1003ffff7bfbf016 0xff7cffffffff01f3 0xfffbe7fffffff80f

def z1403 : W := mkw 0x139015dcf58bfc26 0x409c80aee7ac5fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1404 : W := mkw 0x0185059ce000d800 0x280c282ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1405 : W := mkw 0x80088b6b066c0101 0x4400445b58336008 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1406 : W := mkw 0x007fffef7f7e0240 0x3803ffff7bfbf012 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1407 : W := mkw 0x819787bde87adbc0 0x3c0cbc3def43d6de 0xfdfffffff87fffff 0xefefffffffc3ffff

def z1408 : W := mkw 0x8a888b7984e9e1a1 0x4454445bcc274f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1409 : W := mkw 0x1177748479121e46 0x388bbba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1410 : W := mkw 0x0f80059ce080f800 0x007c002ce70407c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1411 : W := mkw 0x71117fee7f5a1e46 0x0b888bff73fad0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1412 : W := mkw 0x246a6807bbb76eea 0x912353403dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1413 : W := mkw 0x00007dce77802400 0x000003ee73bc0120 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1414 : W := mkw 0x247fffef7f7e0008 0x8123ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1415 : W := mkw 0x24002096f380fc00 0x01200104b79c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1416 : W := mkw 0x800787bd687093c0 0x3c003c3deb43849e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1417 : W := mkw 0x0e888b7b86ede0a0 0x8074445bdc376f05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1418 : W := mkw 0x1017148479121646 0x0880b8a423c890b2 0x0489080078001e04 0x2024484003c000f0

def z1419 : W := mkw 0x0400026386ed60a0 0x802000131c376b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1420 : W := mkw 0x24222007bbb76ca0 0x812111003dddbb65 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1421 : W := mkw 0x007dffee774e0000 0x0003efff73ba7000 0xbe3c7fffff8f0011 0xf5f1e3fffffc7800

def z1422 : W := mkw 0x002aab6f266c0000 0x0001555b79336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1423 : W := mkw 0x8e80837984e9e1a1 0xc474041bcc274f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1424 : W := mkw 0x9e989b7b86ede1a5 0xc4f4c4dbdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1425 : W := mkw 0x1a911bf844489104 0x48d488dfc2224488 0x101021f000000000 0x8080810f80000000

def z1426 : W := mkw 0x8a888b7b066d81a1 0xc454445bd8336c0d 0xfb74f7ff87ff01f3 0xdfdba7bffc3ff80f

def z1427 : W := mkw 0x8586850fa2244880 0xb42c34287d112244 0x0800100f80000000 0x404000807c000000

def z1428 : W := mkw 0x01806d9ee200d800 0x000c036cf71006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1429 : W := mkw 0x24222007bb364ac8 0x912111003dd9b256 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1430 : W := mkw 0x8f8c8f7b86ede1a1 0xe47c647bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1431 : W := mkw 0x001132e67f5a0000 0x0000899733fad000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1432 : W := mkw 0x0e8000108081e021 0xc074000084040f01 0x000200000000e008 0x0000100000000700

def z1433 : W := mkw 0x00222007bbb76ee2 0x100111003dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1434 : W := mkw 0x00020095e830dac0 0x10001004af4186d6 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1435 : W := mkw 0x8e8000108081e7e3 0xc474000084040f3f 0x40c380000000ffee 0x02061c00000007ff

def z1436 : W := mkw 0x7f807ddee600d800 0x03fc03eef73006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1437 : W := mkw 0x7e80795eb780ec00 0x03f403caf5bc0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1438 : W := mkw 0x921592f05ddbb766 0x6c90ac9782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1439 : W := mkw 0x49804d9ce000d800 0x024c026ce70006c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1440 : W := mkw 0x8c888b6b86ed60a1 0x8464445b5c376b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1441 : W := mkw 0x0400094b86a560a0 0x8020004a5c352b05 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1442 : W := mkw 0x81ffffef7f7e0000 0x240fffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1443 : W := mkw 0x8edd8b7b86ede1a1 0xc476ec5bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1444 : W := mkw 0x138000108081ff66 0x489c000084040ffb 0x40c380000000ffee 0x02061c00000007ff

def z1445 : W := mkw 0x0002058de8304ac0 0x1000102c6f418256 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1446 : W := mkw 0x7ff87ddef78ffc21 0xc3ffc3eef7bc7fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1447 : W := mkw 0x00189b6b176e0000 0x0000c4db58bb7000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1448 : W := mkw 0x002a8b6b0e7e0000 0x0001545b5873f000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1449 : W := mkw 0x808383bde870dbc0 0x1c041c1def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1450 : W := mkw 0xa5a72494f993ffea 0xbd2d3924a7cc9fff 0x44cb88007800ffee 0x22265c4003c007ff

def z1451 : W := mkw 0x00337fef7f7e0000 0x00019bff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1452 : W := mkw 0xa427a2231bf727ea 0xbd213d1118dfb93f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z1453 : W := mkw 0x808083798468c180 0x0404041bcc23460c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1454 : W := mkw 0x0077748479120642 0x0003bba423c89032 0x0489080078001e04 0x2024484003c000f0

def z1455 : W := mkw 0x828000108081e1a0 0x4414000084040f0d 0x404280000000e1ea 0x020214000000070f

def z1456 : W := mkw 0x81a6a50fa2244880 0x340d35287d112244 0x0800100f80000000 0x404000807c000000

def z1457 : W := mkw 0x7e787842178f2421 0xc3f3c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1458 : W := mkw 0x9e888b7b86edf5a1 0xc4f4445bdc376fad 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z1459 : W := mkw 0xaea8ab7b86ede1a9 0xc575455bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1460 : W := mkw 0x160010d2d780f400 0x00b0008696bc07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1461 : W := mkw 0xadaead0fa2244889 0xb56d75687d112244 0x0800100f80000000 0x404000807c000000

def z1462 : W := mkw 0xdf888b7b86edf1a1 0xc6fc445bdc376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1463 : W := mkw 0x9e8000108081f5a1 0xc4f4000084040fad 0x40c380000000ffee 0x02061c00000007ff

def z1464 : W := mkw 0x007f8221087f03ee 0xd803fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1465 : W := mkw 0x25807ddef780fc00 0x012c03eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1466 : W := mkw 0xdf8000108081f1a1 0xc6fc000084040f8d 0x404280000000e1ea 0x020214000000070f

def z1467 : W := mkw 0x9e888b7b86edf1a5 0xccf4445bdc376f8d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1468 : W := mkw 0x0e080a7386ede1a1 0xc07040539c376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1469 : W := mkw 0x80278221087403c8 0xbc013c110843a01e 0x41408000007001e2 0x0a0a04000003800f

def z1470 : W := mkw 0xff8000108081ffe7 0xcffc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1471 : W := mkw 0x13807ddef780fc00 0x009c03eef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1472 : W := mkw 0x006effef776c0000 0x000377ff7bbb6000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1473 : W := mkw 0x0400023382e5e1a0 0x802000119c172f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1474 : W := mkw 0x7f807ddef781fc21 0xc3fc03eef7bc0fe1 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1475 : W := mkw 0x7e307842178f242e 0xc3f183c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1476 : W := mkw 0x8ed8db7b86ede1a1 0xc476c6dbdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1477 : W := mkw 0x819787bde878dbc4 0x7c0cbc3def43c6de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1478 : W := mkw 0x9e199a631fff27e7 0xccf0ccd318fff93f 0xc344840007ff01f2 0x1e1a2420003ff80f

def z1479 : W := mkw 0x16101042178f2426 0xc0b0808210bc7921 0x82040400078f0010 0x14102020003c7800

def z1480 : W := mkw 0x1a191af05ddbb767 0x48d0c8d782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1481 : W := mkw 0x8a888b7b866cc181 0x4454445bdc33660c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1482 : W := mkw 0x3e383842178f242f 0xc1f1c1c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1483 : W := mkw 0x1e9819dad78ff427 0xc0f4c0ced6bc7fa1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1484 : W := mkw 0x81a787bde876dbc0 0x3c0d3c3def43b6de 0xfdfffffff87fffff 0xefefffffffc3ffff

def z1485 : W := mkw 0xdb95dff844489104 0x6edcaeffc2224488 0x101021f000000000 0x8080810f80000000

def z1486 : W := mkw 0x7f807ddef781fc2a 0x83fc03eef7bc0fe1 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1487 : W := mkw 0x8e88823080c9e1a1 0xc474441184064f0d 0x404280000000e1ea 0x020214000000070f

def z1488 : W := mkw 0x800787ade8704bc0 0x3c003c3d6f43825e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1489 : W := mkw 0xed8787bde870dbc0 0x3f6c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1490 : W := mkw 0x7e007dde7780b400 0x03f003eef3bc05a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1491 : W := mkw 0x00198221087f0366 0x4800cc110843f81b 0xc1448400007f01f2 0x0e0a24200003f80f

def z1492 : W := mkw 0x0078794a170e0000 0x0003c3ca50b87000 0xba3477ff878f0011 0xd5d1a3bffc3c7800

def z1493 : W := mkw 0x7fd57ddef780fc00 0x03feabeef7bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1494 : W := mkw 0x919797bde870dbc4 0x3c8cbcbdef4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1495 : W := mkw 0x7127748479121e4a 0x3b893ba423c890f2 0x0489080078001e04 0x2024484003c000f0

def z1496 : W := mkw 0xfe888b7b86ede5a1 0xc7f4445bdc376f2d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1497 : W := mkw 0x006eef6f3f7e0000 0x0003777b79fbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1498 : W := mkw 0x7f8015dcf580fc00 0x03fc00aee7ac07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1499 : W := mkw 0x818587bce040dbc0 0x3c0c2c3de70206de 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z1500 : W := mkw 0x0a7fffef7f7e0001 0x4053ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1501 : W := mkw 0x34323007bbb76eee 0x91a191803dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1502 : W := mkw 0x0e80095ea680e800 0x0074004af5340740 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1503 : W := mkw 0x017fffef7f7e1000 0x280bffff7bfbf080 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1504 : W := mkw 0x00330221087f0366 0x480198110843f81b 0xc1448400007f01f2 0x0e0a24200003f80f

def z1505 : W := mkw 0x8f870494e891fbe1 0xfc7c3824a7448fdf 0x44cb88007800ffee 0x22265c4003c007ff

def z1506 : W := mkw 0x120010d05d93b766 0x4890008682ec9dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1507 : W := mkw 0x80078221087303e2 0x3c003c110843981f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1508 : W := mkw 0x2e807ddef780ec00 0x017403eef7bc0760 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1509 : W := mkw 0x018307bde870dbc0 0x180c183def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1510 : W := mkw 0x00800198c000d000 0x0004000cc6000680 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1511 : W := mkw 0x0180759cf100d800 0x000c03ace78806c0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1512 : W := mkw 0x808787bde870cbc0 0x14043c3def43865e 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1513 : W := mkw 0x2127a7af7b761e4a 0x39093d3d7bdbb0f2 0xbfbd7fffffff1e15 0xfdfdebfffffff8f0

def z1514 : W := mkw 0x8187822188704bc0 0x3c0c3c110c43825e 0x41408000007001e2 0x0a0a04000003800f

def z1515 : W := mkw 0x8f8000108081f9a1 0xc47c000084040fcd 0x40c380000000ffee 0x02061c00000007ff

def z1516 : W := mkw 0x000fffef7f7c0000 0x00007fff7bfbe000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1517 : W := mkw 0x2e2028421787242a 0x8171014210bc3921 0x82040400078f0010 0x14102020003c7800

def z1518 : W := mkw 0x7580759ef380fc00 0x03ac03acf79c07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1519 : W := mkw 0x12115ff844489104 0x48908affc2224488 0x101021f000000000 0x8080810f80000000

def z1520 : W := mkw 0x0c7fffef7f7e0001 0x8063ffff7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1521 : W := mkw 0x00098beb4e7c0000 0x00004c5f5a73e000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1522 : W := mkw 0x80228221087703ea 0x940114110843b81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1523 : W := mkw 0x00020005a8b16ae0 0x100010002d458b57 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1524 : W := mkw 0x7f8000108081fe62 0x03fc000084040ff3 0x40c380000000ffee 0x02061c00000007ff

def z1525 : W := mkw 0xa1a7a7bde870dbc8 0x3d0d3d3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1526 : W := mkw 0x36787842178f242e 0xc1b3c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1527 : W := mkw 0x8080833b8264c180 0x04040419dc13260c 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1528 : W := mkw 0x002220073b360240 0x0001110039d9b012 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1529 : W := mkw 0x938787bde870dbc4 0x7c9c3c3def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1530 : W := mkw 0x360000108081feea 0x91b0000084040ff7 0x40c380000000ffee 0x02061c00000007ff

def z1531 : W := mkw 0x7f887ddef788fc01 0x43fc43eef7bc47e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1532 : W := mkw 0x000d8feb466c0000 0x00006c7f5a336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1533 : W := mkw 0x1033308479121646 0x0881998423c890b2 0x0489080078001e04 0x2024484003c000f0

def z1534 : W := mkw 0x84088b6b86ed61a1 0xc420445b5c376b0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1535 : W := mkw 0x0400000393a564a0 0x802000001c9d2b25 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1536 : W := mkw 0x7f807ddef780fd04 0x4bfc03eef7bc07e8 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1537 : W := mkw 0x24666407bbb76eea 0x912333203dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1538 : W := mkw 0xae888b7b86ededa1 0xc574445bdc376f6d 0xfbf7f7ff87ffffff 0xdfdfbfbffc3fffff

def z1539 : W := mkw 0x9b9d9ff844489105 0x6cdcecffc2224488 0x101021f000000000 0x8080810f80000000

def z1540 : W := mkw 0x8186859de020dbc0 0x3c0c342cef0106de 0x7cfbfbfff800ffef 0xe3e7dfdfffc007ff

def z1541 : W := mkw 0xef888b7b86ede9a1 0xc77c445bdc376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1542 : W := mkw 0x36103042178b2426 0x41b0818210bc5921 0x82040400078f0010 0x14102020003c7800

def z1543 : W := mkw 0x020002700cd9a360 0x401000138066cd1b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1544 : W := mkw 0x002fafef7f7e0000 0x00017d7f7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1545 : W := mkw 0x7f806d9ee280fc00 0x03fc036cf71407e0 0x3cbb7bfff800fe0d 0xe1e5dbdfffc007f0

def z1546 : W := mkw 0x007f8221087e0340 0x0803fc110843f01a 0xc1448400007f01f2 0x0e0a24200003f80f

def z1547 : W := mkw 0x8a888b7b06eda121 0x4454445bd8376d09 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1548 : W := mkw 0x807f8221087f03ea 0xbc03fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1549 : W := mkw 0xae8000108081eda1 0xc574000084040f6d 0x40c380000000ffee 0x02061c00000007ff

def z1550 : W := mkw 0x120112f05dd9b760 0x4890089782eecdbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1551 : W := mkw 0x006eed0fa2244880 0x100377687d112244 0x0800100f80000000 0x404000807c000000

def z1552 : W := mkw 0x120112f05dd3b762 0x0890089782ee9dbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1553 : W := mkw 0x81d7d7bde870dbc0 0x3c0ebebdef4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1554 : W := mkw 0x81cfcfbde870dbc0 0x3c0e7e7def4386de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1555 : W := mkw 0x017fffef7f7e0800 0x300bffff7bfbf040 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1556 : W := mkw 0x00788b6b066e0000 0x0003c45b58337000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1557 : W := mkw 0x323132f05ddbb76e 0x4991899782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1558 : W := mkw 0x7f807ddef789fc20 0x43fc03eef7bc4fe1 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1559 : W := mkw 0x001193e95d7a0000 0x00008c9f4aebd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1560 : W := mkw 0x810786a1487013c0 0x3c083c350a43809e 0x41408000007001e2 0x0a0a04000003800f

def z1561 : W := mkw 0x7100758c71001c00 0x038803ac638800e0 0x3cb97bfff8001e05 0xe1e5cbdfffc000f0

def z1562 : W := mkw 0x000302b568709340 0x08001815ab43849a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1563 : W := mkw 0x1e807ddef780f400 0x00f403eef7bc07a0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1564 : W := mkw 0x818087bde060dbc0 0x3c0c043def0306de 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1565 : W := mkw 0x7fd87ddef788fc00 0x03fec3eef7bc47e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1566 : W := mkw 0x021102701ddba766 0x4810881380eedd3b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1567 : W := mkw 0x800f8221087403c1 0xbc007c110843a01e 0x41408000007001e2 0x0a0a04000003800f

def z1568 : W := mkw 0x818787bd68709340 0x2c0c3c3deb43849a 0x7dfbfbfff870ffef 0xebefdfdfffc387ff

def z1569 : W := mkw 0x121112f04cd9b364 0x489088978266cd9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1570 : W := mkw 0x807f8221087f03e1 0xfc03fc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1571 : W := mkw 0x005fdfed7d7a0000 0x0002feff6bebd000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1572 : W := mkw 0x7e187842178f2427 0xc3f0c3c210bc7921 0x82040400078f0010 0x14102020003c7800

def z1573 : W := mkw 0x74227007bbb76eea 0x93a113803dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1574 : W := mkw 0x00199beb466c0000 0x0000ccdf5a336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1575 : W := mkw 0x0580059ee280f800 0x002c002cf71407c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1576 : W := mkw 0x6c226807bbb76eea 0x936113403dddbb77 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1577 : W := mkw 0x6deeed0fa2244888 0x936f77687d112244 0x0800100f80000000 0x404000807c000000

def z1578 : W := mkw 0x8a898bf844489101 0x4c544c5fc2224488 0x101021f000000000 0x8080810f80000000

def z1579 : W := mkw 0x0f807ddef780f800 0x007c03eef7bc07c0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1580 : W := mkw 0x003bbbef7f7e0000 0x0001dddf7bfbf000 0xbf3c7fffffff0011 0xfdf9e3fffffff800

def z1581 : W := mkw 0x000102b048d1b360 0x0800081582468d9b 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1582 : W := mkw 0x24222007bbb76e62 0x012111003dddbb73 0xefefde0fffffffff 0x7f7f7ef07fffffff

def z1583 : W := mkw 0x8ee8eb7b86ede1a1 0xc477475bdc376f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1584 : W := mkw 0x88888b6b066c0001 0x0444445b58336000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1585 : W := mkw 0x7fa07ddef786fc00 0x03fd03eef7bc37e0 0xbebf7fffff8ffe1d 0xf5f5fbfffffc7ff0

def z1586 : W := mkw 0x80378221087f03ee 0xfc01bc110843f81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1587 : W := mkw 0x7f8019dad780fc00 0x03fc00ced6bc07e0 0x3ebb7bffff80fe0d 0xf1f5dbdffffc07f0

def z1588 : W := mkw 0x361112f05ddbb76e 0xc9b0889782eeddbb 0xf7ffeff07fffffff 0xbfbfff7f83ffffff

def z1589 : W := mkw 0x00198b6b0e7e0000 0x0000cc5b5873f000 0xbb3477ff87ff0011 0xddd9a3bffc3ff800

def z1590 : W := mkw 0x8288837984ede1a1 0xc414441bcc276f0d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

def z1591 : W := mkw 0x80078221087503e0 0xbc003c110843a81f 0xc1448400007f01f2 0x0e0a24200003f80f

def z1592 : W := mkw 0xb78000108081ffee 0xfdbc000084040fff 0x40c380000000ffee 0x02061c00000007ff

def z1593 : W := mkw 0x2027248479120e4a 0x1101392423c89072 0x0489080078001e04 0x2024484003c000f0

def z1594 : W := mkw 0x8f888b7b86ede9a1 0xf47c445bdc376f4d 0xfb76f7ff87ffe1fb 0xdfdbb7bffc3fff0f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z8,z4,z5,z6]),(0,[z9,z7,z2,z3,z4,z5,z6])],[(0,[z10,z7,z2,z11,z3,z4,z6]),(0,[z12,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z13,z5,z6,z14])],[(0,[z15,z7,z16,z3,z4,z5,z6]),(0,[z16,z2,z3,z4,z17,z5,z6]),(1,[z2,z3,z5,z18,z6,z19]),(0,[z7,z2,z3,z4,z20,z5,z6]),(0,[z7,z2,z3,z21,z4,z5,z6]),(0,[z7,z2,z3,z22,z5,z6,z14])],[(0,[z7,z2,z3,z4,z5,z6,z23]),(0,[z7,z2,z24,z3,z25,z5,z6]),(1,[z7,z2,z3,z22,z5,z6])],[(0,[z7,z26,z2,z3,z4,z27,z5])],[(0,[z7,z2,z3,z4,z5,z6,z28])],[(0,[z7,z2,z3,z4,z5,z6,z29]),(1,[z30,z2,z3,z4,z5,z6]),(0,[z31,z7,z2,z3,z4,z5,z6]),(0,[z7,z32,z2,z3,z4,z27,z5]),(0,[z33,z7,z2,z3,z25,z5,z6])],[(0,[z7,z2,z34,z3,z25,z5,z6]),(0,[z35,z7,z3,z21,z4,z5,z6]),(1,[z7,z2,z36,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z37]),(0,[z7,z2,z3,z38,z4,z5,z6])],[(0,[z7,z2,z11,z3,z39,z5,z6]),(0,[z7,z2,z3,z25,z40,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z41])],[(0,[z7,z2,z42,z3,z4,z5,z6]),(0,[z43,z7,z2,z3,z4,z5,z6]),(0,[z7,z44,z2,z3,z4,z45,z6]),(0,[z7,z2,z3,z25,z5,z6,z46])],[(0,[z7,z2,z3,z4,z47,z5,z6]),(0,[z48,z7,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z1,z2,z49,z3,z4,z5,z6]),(0,[z7,z2,z50,z3,z4,z5,z6])],[(0,[z2,z3,z51,z52,z4,z5,z6]),(0,[z7,z2,z53,z4,z54,z5,z6]),(0,[z7,z3,z4,z5,z6,z55,z14]),(0,[z7,z2,z3,z4,z5,z6,z14]),(0,[z7,z56,z2,z3,z5,z6,z57])],[(0,[z7,z2,z3,z4,z5,z58,z6]),(0,[z7,z2,z3,z59,z5,z6,z60]),(0,[z2,z3,z4,z5,z6,z61,z57])],[(0,[z62,z7,z2,z3,z4,z27,z6]),(0,[z63,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z64]),(0,[z65,z7,z66,z2,z3,z5,z6])]],
   [[(0,[z7,z2,z3,z67,z4,z17,z6]),(1,[z7,z2,z3,z68,z4,z6])],[(0,[z7,z2,z3,z4,z69,z5,z6]),(0,[z7,z70,z2,z3,z4,z5,z6])],[(0,[z1,z65,z2,z3,z4,z5,z6]),(0,[z71,z7,z24,z3,z4,z5,z6]),(0,[z7,z2,z3,z72,z5,z6,z73]),(0,[z7,z2,z3,z4,z5,z6,z74]),(0,[z75,z7,z2,z3,z4,z5,z6])],[(0,[z76,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z77,z52,z5,z6]),(0,[z7,z2,z78,z3,z4,z5,z6])],[(0,[z1,z16,z2,z3,z4,z5,z6]),(0,[z79,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z80,z6]),(0,[z7,z81,z2,z3,z4,z5,z6]),(0,[z7,z82,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z83,z4,z5,z6]),(0,[z63,z2,z3,z4,z5,z6,z57])],[(1,[z2,z3,z4,z5,z18,z6]),(0,[z7,z84,z2,z85,z3,z5,z6]),(0,[z7,z2,z3,z86,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z87])],[(0,[z7,z66,z2,z3,z5,z6,z60]),(0,[z88,z7,z2,z3,z4,z5,z6]),(0,[z7,z89,z2,z11,z3,z4,z6])],[(0,[z1,z90,z2,z3,z4,z5,z6])],[(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z52,z4,z5,z6])],[(0,[z91,z7,z2,z4,z92,z5,z6]),(0,[z7,z2,z3,z93,z4,z5,z6]),(1,[z7,z94,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z95,z5,z6]),(0,[z7,z2,z3,z96,z4,z5,z6])],[],[(0,[z97,z65,z7,z2,z3,z5,z6]),(0,[z7,z98,z2,z3,z99,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z100]),(0,[z101,z7,z66,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z102,z6]),(0,[z7,z2,z3,z4,z5,z103,z6])],[(0,[z15,z7,z2,z3,z25,z5,z6]),(1,[z7,z2,z3,z104,z4,z6]),(1,[z7,z105,z24,z4,z5,z6]),(0,[z7,z26,z3,z4,z5,z106,z6])]],
   [[(0,[z101,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z27,z5]),(0,[z2,z3,z4,z5,z18,z6,z73]),(0,[z7,z107,z2,z3,z4,z5,z6])],[(0,[z7,z66,z2,z85,z3,z5,z6])],[(0,[z1,z108,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z109,z5,z6]),(0,[z7,z2,z3,z4,z5,z110,z6]),(0,[z1,z2,z3,z4,z5,z6,z57])],[(0,[z7,z2,z3,z4,z111,z5,z6]),(1,[z7,z2,z3,z112,z5,z6])],[(0,[z113,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z114,z3,z4,z5,z6])],[(0,[z115,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z4,z5,z116,z6]),(0,[z7,z66,z2,z3,z5,z6,z14])],[(0,[z7,z117,z2,z3,z4,z118,z6]),(0,[z7,z2,z119,z3,z4,z5,z14])],[(1,[z7,z2,z3,z4,z120,z5]),(0,[z7,z2,z121,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z106,z6])],[(1,[z10,z2,z3,z4,z17,z6]),(0,[z7,z2,z85,z3,z25,z5,z6])],[(0,[z35,z7,z2,z4,z92,z5,z6])],[(0,[z65,z7,z84,z2,z3,z5,z6]),(0,[z7,z122,z2,z3,z4,z5,z6])],[(0,[z123,z7,z2,z3,z4,z5,z6])],[],[(1,[z124,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z54,z5,z18,z6]),(0,[z7,z2,z11,z3,z4,z6,z14]),(0,[z7,z2,z3,z4,z5,z6,z61])],[(0,[z7,z2,z3,z4,z5,z6,z125]),(0,[z126,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z127,z3,z4,z5,z6])],[(0,[z7,z3,z4,z5,z128,z110,z6]),(0,[z7,z2,z3,z4,z5,z6,z129])]],
   [[(1,[z66,z2,z3,z5,z18,z6]),(0,[z7,z2,z3,z130,z4,z5,z6])],[(0,[z62,z131,z7,z2,z4,z5,z6]),(0,[z132,z1,z2,z3,z4,z5,z6])],[(0,[z7,z133,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z134,z4,z120,z5]),(0,[z7,z105,z2,z52,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z135])],[(0,[z7,z2,z136,z3,z4,z5,z6]),(0,[z7,z98,z24,z3,z4,z5,z6]),(0,[z9,z7,z2,z3,z40,z5,z6]),(0,[z31,z26,z2,z3,z4,z5,z6])],[(0,[z7,z2,z137,z138,z4,z5,z6]),(0,[z131,z7,z66,z2,z3,z5,z6]),(0,[z97,z2,z34,z3,z4,z5,z6]),(0,[z97,z7,z2,z85,z3,z5,z6]),(0,[z1,z2,z11,z3,z4,z5,z6]),(0,[z71,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z139,z6,z73]),(0,[z140,z7,z2,z3,z4,z5,z6])],[(0,[z15,z2,z138,z3,z4,z5,z6]),(0,[z7,z141,z2,z3,z4,z5,z6]),(0,[z142,z7,z2,z3,z4,z5,z6]),(0,[z7,z26,z2,z3,z4,z5,z46])],[(0,[z97,z7,z2,z3,z47,z5,z6]),(0,[z7,z98,z2,z3,z4,z5,z106])],[(1,[z1,z90,z2,z3,z4,z5]),(0,[z7,z2,z3,z143,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z144])],[(0,[z7,z2,z3,z4,z145,z5,z6])],[(0,[z35,z7,z2,z146,z4,z5,z6]),(0,[z7,z2,z3,z4,z147,z5,z6]),(1,[z148,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z67,z25,z5,z6]),(0,[z7,z2,z78,z4,z5,z6,z149]),(0,[z7,z2,z3,z4,z150,z5,z6])],[(0,[z7,z151,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z152,z4,z5,z6])],[(0,[z7,z66,z2,z3,z5,z110,z6]),(0,[z71,z7,z89,z2,z3,z4,z6]),(0,[z7,z44,z2,z3,z4,z27,z6])],[(0,[z15,z2,z3,z4,z17,z5,z6]),(1,[z153,z7,z2,z3,z5,z6]),(1,[z7,z2,z3,z154,z5,z6]),(0,[z148,z7,z2,z3,z4,z5,z6])],[],[(0,[z7,z2,z3,z4,z5,z6,z155]),(0,[z156,z7,z2,z3,z52,z4,z6]),(0,[z7,z2,z3,z4,z5,z157,z6])],[(0,[z15,z131,z2,z3,z4,z5,z6]),(0,[z158,z7,z2,z3,z4,z5,z6])]],
   [[(1,[z7,z2,z3,z5,z6,z19]),(0,[z7,z66,z2,z3,z5,z106,z6]),(0,[z7,z66,z2,z3,z146,z5,z6])],[(0,[z159,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z160,z4,z5,z6]),(0,[z161,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z162]),(0,[z7,z2,z163,z3,z4,z5,z6])],[(0,[z7,z115,z2,z3,z4,z5,z6])],[(0,[z15,z7,z138,z3,z4,z5,z6]),(0,[z2,z34,z3,z134,z4,z5,z6])],[(1,[z7,z2,z3,z4,z5,z6]),(1,[z7,z164,z2,z3,z4,z5]),(0,[z165,z7,z2,z3,z4,z5,z6]),(0,[z7,z166,z2,z3,z4,z5,z6]),(0,[z7,z90,z26,z2,z3,z4,z5]),(0,[z7,z66,z2,z3,z4,z27,z6])],[(0,[z7,z164,z2,z3,z4,z5,z6]),(0,[z7,z90,z2,z49,z3,z4,z5]),(0,[z7,z2,z3,z167,z4,z5,z6])],[(0,[z7,z168,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z169]),(0,[z71,z7,z66,z2,z3,z5,z6]),(1,[z170,z2,z3,z4,z5,z6])],[(0,[z7,z171,z2,z3,z4,z5,z6]),(0,[z1,z26,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z172,z6]),(0,[z65,z7,z173,z2,z3,z5,z6]),(0,[z7,z90,z32,z2,z3,z4,z5])],[(0,[z7,z174,z2,z3,z4,z5,z6])],[(0,[z7,z2,z138,z3,z25,z5,z6]),(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z1,z32,z2,z3,z4,z5,z6]),(0,[z175,z7,z2,z3,z4,z5,z6])],[(0,[z12,z7,z2,z3,z4,z5,z18]),(0,[z35,z7,z98,z3,z4,z5,z6]),(0,[z7,z173,z2,z3,z4,z5,z6]),(0,[z176,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z177,z5,z6]),(0,[z7,z178,z2,z3,z4,z5,z60]),(0,[z7,z2,z179,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z6,z57])],[(1,[z180,z2,z3,z4,z5,z6]),(0,[z7,z181,z2,z3,z4,z5,z6]),(0,[z7,z2,z11,z4,z92,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z182]),(0,[z7,z2,z3,z25,z5,z6,z14])],[(0,[z71,z62,z7,z2,z3,z4,z6]),(1,[z7,z183,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z184,z5,z6]),(0,[z7,z2,z3,z134,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z185,z6])]],
   [[(0,[z186,z7,z2,z3,z4,z5,z6]),(0,[z7,z187,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z188,z4,z5,z6])],[(0,[z2,z3,z134,z4,z5,z18,z6]),(0,[z1,z89,z2,z3,z4,z5,z6]),(0,[z7,z89,z2,z3,z4,z27,z5])],[(0,[z7,z2,z3,z4,z189,z5,z6]),(0,[z190,z7,z2,z138,z3,z4,z6]),(0,[z7,z2,z3,z191,z4,z5,z6]),(0,[z7,z192,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z4,z6,z193])],[],[(0,[z7,z2,z3,z4,z5,z194,z6]),(0,[z195,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z196,z6]),(0,[z7,z3,z21,z4,z5,z106,z6])],[(0,[z1,z2,z3,z4,z118,z5,z6]),(0,[z7,z2,z3,z197,z4,z5,z6]),(0,[z7,z98,z2,z3,z25,z5,z6])],[(0,[z7,z2,z3,z198,z4,z5,z6]),(0,[z7,z2,z146,z4,z5,z102,z6]),(0,[z199,z7,z2,z3,z4,z5,z6]),(1,[z7,z66,z89,z2,z3,z6]),(0,[z7,z66,z89,z2,z3,z5,z6])],[(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z200]),(1,[z7,z117,z2,z3,z4,z6])],[(0,[z108,z7,z3,z4,z45,z5,z6]),(1,[z2,z3,z25,z5,z18,z6]),(0,[z201,z7,z2,z3,z52,z5,z6]),(0,[z202,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z203,z6,z149]),(0,[z7,z2,z3,z204,z4,z5,z6])],[(0,[z108,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z205])],[(0,[z7,z2,z3,z4,z206,z5,z6]),(0,[z7,z66,z2,z24,z3,z5,z6]),(0,[z62,z7,z2,z3,z25,z5,z6]),(0,[z7,z84,z2,z3,z4,z5,z149])],[(0,[z126,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z207,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z208,z18,z6]),(0,[z7,z2,z3,z4,z5,z6,z209])],[(0,[z7,z2,z3,z210,z4,z5,z6])],[(0,[z9,z65,z7,z2,z3,z5,z6])],[(0,[z7,z2,z3,z211,z4,z5,z6]),(0,[z212,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z213,z5,z6])],[(0,[z7,z2,z3,z214,z4,z5,z6]),(0,[z215,z7,z2,z3,z4,z5,z6]),(0,[z97,z7,z2,z3,z134,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z169])]],
   [[(0,[z97,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z216]),(0,[z7,z217,z2,z3,z4,z5,z6]),(1,[z7,z2,z119,z3,z4,z5])],[(0,[z218,z7,z3,z4,z5,z110,z6]),(1,[z219,z2,z3,z4,z5,z6]),(0,[z62,z7,z89,z2,z3,z4,z6]),(1,[z7,z2,z3,z4,z5,z220]),(0,[z7,z32,z2,z4,z92,z5,z6])],[(0,[z7,z2,z3,z4,z221,z5,z6]),(0,[z7,z2,z3,z111,z5,z110,z6]),(0,[z1,z12,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z25,z5,z110,z6])],[],[(0,[z7,z2,z3,z4,z5,z222,z6]),(0,[z7,z2,z3,z223,z4,z5,z6]),(0,[z7,z224,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z225,z6]),(0,[z7,z2,z226,z3,z4,z5,z6])],[(0,[z7,z66,z2,z3,z47,z5,z6]),(0,[z180,z2,z3,z52,z4,z5,z6])],[(0,[z227,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z4,z17,z6]),(0,[z7,z2,z228,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z229]),(0,[z7,z2,z3,z154,z5,z6,z46])],[(0,[z7,z2,z3,z25,z5,z106,z6])],[(0,[z7,z2,z3,z4,z5,z6,z230]),(0,[z7,z24,z3,z4,z45,z5,z6])],[(0,[z190,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z231,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z232,z5,z6]),(0,[z71,z7,z3,z4,z5,z6,z60])],[(0,[z7,z2,z3,z4,z233,z5,z6]),(0,[z7,z2,z3,z4,z234,z5,z6]),(0,[z7,z2,z235,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z236,z6]),(1,[z7,z3,z237,z4,z5,z6]),(0,[z62,z7,z66,z2,z3,z5,z6]),(0,[z238,z7,z2,z3,z4,z5,z6]),(0,[z7,z90,z89,z2,z3,z4,z5])],[(0,[z239,z7,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z106,z18,z6]),(0,[z35,z7,z2,z85,z4,z5,z6]),(0,[z7,z2,z240,z3,z4,z5,z6]),(0,[z241,z7,z2,z3,z4,z5,z6])],[(0,[z7,z242,z2,z3,z52,z4,z5]),(0,[z7,z243,z2,z3,z4,z5,z6]),(1,[z7,z2,z49,z4,z5,z102])],[(0,[z108,z2,z3,z4,z5,z18,z6]),(0,[z91,z7,z2,z160,z4,z5,z6]),(0,[z10,z2,z3,z134,z4,z5,z6]),(1,[z7,z66,z2,z3,z110,z6]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z45,z5,z18,z6]),(0,[z7,z2,z3,z4,z5,z6,z244])]],
   [[(0,[z7,z2,z3,z4,z5,z6,z6]),(0,[z7,z2,z3,z99,z4,z5,z149])],[(0,[z245,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z26,z2,z3,z5,z6]),(0,[z65,z7,z2,z3,z118,z5,z6]),(0,[z7,z32,z2,z146,z4,z5,z6])],[(0,[z91,z7,z2,z34,z4,z5,z6]),(0,[z7,z66,z2,z49,z3,z5,z6]),(1,[z7,z2,z3,z246,z4,z6])],[(0,[z7,z2,z3,z4,z5,z247,z6]),(0,[z7,z248,z2,z3,z4,z5,z6]),(0,[z249,z7,z2,z3,z4,z5,z6]),(0,[z7,z26,z2,z49,z3,z4,z5]),(1,[z7,z3,z4,z5,z6,z250])],[(0,[z15,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z251,z3,z4,z5,z6]),(0,[z9,z7,z2,z85,z3,z5,z6]),(0,[z7,z32,z26,z2,z3,z4,z5]),(0,[z7,z66,z32,z2,z3,z5,z6])],[(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z0,z10,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z193])],[(0,[z252,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z253,z3,z4,z5,z6])],[(0,[z7,z66,z2,z34,z3,z5,z6]),(0,[z2,z3,z4,z40,z5,z18,z6]),(0,[z7,z2,z3,z4,z25,z5,z6]),(1,[z7,z2,z3,z99,z40,z5])],[(0,[z7,z2,z3,z254,z4,z5,z6]),(0,[z7,z2,z255,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z18,z6,z60]),(0,[z7,z2,z3,z4,z5,z256,z6]),(0,[z7,z2,z3,z4,z72,z5,z6])],[(0,[z2,z138,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z4,z257,z5,z6]),(0,[z0,z2,z3,z4,z5,z110,z6]),(1,[z7,z258,z2,z3,z4,z5]),(1,[z259,z2,z3,z4,z5,z6]),(1,[z7,z70,z2,z4,z5,z6])],[(0,[z7,z2,z3,z246,z4,z6,z149])],[(0,[z10,z7,z2,z3,z260,z5,z6]),(0,[z90,z2,z3,z4,z5,z18,z6]),(0,[z7,z66,z2,z3,z52,z5,z6]),(0,[z7,z44,z2,z3,z234,z5,z6]),(0,[z7,z2,z3,z4,z261,z6,z46])],[(0,[z35,z7,z32,z2,z4,z5,z6]),(0,[z7,z173,z2,z3,z40,z5,z6])],[(0,[z7,z3,z211,z160,z4,z5,z6])],[(0,[z7,z2,z3,z4,z27,z5,z6])]],
   [[(0,[z97,z131,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z262,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z110,z6]),(0,[z263,z7,z2,z3,z4,z5,z6]),(1,[z2,z3,z264,z4,z5,z6])],[(0,[z265,z7,z2,z3,z4,z5,z6]),(1,[z201,z7,z2,z3,z5,z6]),(0,[z71,z7,z2,z11,z3,z4,z6]),(0,[z62,z7,z2,z4,z5,z6,z14]),(0,[z7,z84,z2,z3,z4,z40,z5])],[(0,[z266,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z162,z60]),(0,[z7,z2,z3,z4,z92,z5,z6])],[(0,[z267,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z268,z5,z6])],[(0,[z7,z269,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z46])],[(0,[z7,z2,z3,z270,z4,z5,z6]),(0,[z271,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z272,z4,z5,z6]),(0,[z7,z84,z2,z3,z25,z5,z6])],[(0,[z7,z2,z3,z25,z5,z6,z169]),(0,[z7,z44,z2,z3,z25,z5,z6])],[(0,[z273,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z274]),(0,[z7,z2,z3,z4,z5,z275,z6])],[(1,[z2,z3,z51,z4,z5,z6]),(0,[z7,z2,z3,z4,z276,z5,z6])],[(0,[z277,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z24,z3,z4,z5,z6]),(1,[z7,z173,z3,z54,z5,z6]),(0,[z7,z2,z119,z3,z4,z5,z6]),(0,[z278,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z279,z6])],[(0,[z280,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z281,z52,z4,z5]),(1,[z7,z3,z4,z5,z6,z55])],[(1,[z108,z16,z3,z4,z5,z6]),(0,[z126,z7,z2,z85,z3,z5,z6]),(0,[z10,z7,z2,z3,z4,z110,z6]),(0,[z7,z282,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z283]),(0,[z7,z284,z2,z3,z4,z5,z6]),(0,[z7,z2,z146,z4,z118,z5,z6])],[(0,[z1,z2,z34,z3,z4,z5,z6]),(0,[z126,z7,z2,z3,z47,z5,z6]),(1,[z7,z2,z3,z4,z285,z6]),(1,[z1,z26,z2,z3,z4,z5])],[(0,[z7,z66,z2,z3,z134,z5,z6]),(1,[z1,z2,z49,z3,z4,z5])]],
   [[(1,[z7,z2,z3,z111,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z19]),(0,[z7,z2,z3,z4,z286,z5,z6]),(0,[z7,z66,z2,z3,z25,z5,z6])],[(1,[z1,z32,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z149]),(0,[z2,z3,z4,z5,z194,z18,z6]),(1,[z7,z2,z4,z5,z6,z287])],[(0,[z7,z183,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z288,z5,z110]),(0,[z7,z2,z3,z289,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z290,z6]),(0,[z7,z2,z3,z4,z5,z6,z291]),(0,[z7,z2,z3,z292,z4,z5,z6]),(0,[z7,z2,z3,z146,z4,z5,z6]),(0,[z202,z2,z3,z4,z118,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z293])],[(1,[z97,z2,z3,z47,z5,z6]),(1,[z2,z3,z4,z5,z6,z294]),(0,[z7,z295,z2,z3,z4,z5,z6])],[(0,[z7,z66,z2,z3,z21,z5,z6])],[(0,[z108,z16,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z296,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z297,z6]),(0,[z7,z298,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z299,z4,z5,z6]),(1,[z7,z300,z3,z4,z5,z6])],[(0,[z91,z7,z105,z2,z4,z5,z6]),(0,[z173,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z49,z4,z5,z102,z6]),(1,[z7,z66,z2,z3,z25,z6]),(0,[z7,z66,z89,z2,z3,z4,z6])],[(0,[z7,z2,z3,z4,z5,z6,z301]),(0,[z7,z98,z173,z3,z4,z5,z6]),(0,[z302,z7,z2,z3,z4,z5,z6]),(0,[z7,z98,z3,z4,z5,z6,z46]),(1,[z62,z7,z66,z2,z3,z6]),(0,[z7,z66,z2,z3,z27,z5,z6]),(0,[z7,z2,z3,z99,z4,z40,z5])],[(0,[z7,z2,z3,z4,z5,z303,z6]),(0,[z304,z7,z2,z3,z4,z5,z6]),(0,[z91,z7,z2,z3,z4,z5,z6]),(0,[z305,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z306,z4,z5,z6])],[(0,[z131,z2,z3,z134,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z307,z6]),(0,[z35,z91,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z308,z5,z6])],[(0,[z309,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z105,z2,z3,z5,z6]),(1,[z9,z7,z3,z21,z5,z6]),(0,[z7,z2,z85,z3,z118,z5,z6]),(0,[z7,z66,z2,z3,z92,z5,z6]),(0,[z7,z2,z3,z99,z25,z5,z6])],[(0,[z7,z2,z3,z4,z5,z310,z6]),(0,[z7,z2,z3,z311,z4,z5,z6]),(0,[z12,z7,z2,z3,z4,z40,z5]),(0,[z35,z7,z2,z4,z5,z102,z6]),(0,[z7,z2,z3,z312,z4,z5,z6]),(0,[z7,z66,z2,z11,z3,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z313])],[(0,[z314,z7,z2,z3,z4,z5,z6])]],
   [[(1,[z7,z2,z3,z4,z5,z315]),(0,[z7,z2,z3,z4,z5,z6,z316]),(0,[z9,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z317,z6]),(0,[z7,z318,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z319])],[(0,[z16,z2,z3,z134,z4,z5,z6]),(0,[z7,z2,z3,z4,z320,z5,z6]),(0,[z12,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z45,z5,z6]),(0,[z7,z2,z49,z3,z4,z5,z6]),(0,[z259,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z321,z3,z4,z5,z6])],[(0,[z65,z126,z7,z2,z3,z5,z6]),(1,[z322,z2,z3,z4,z5,z6])],[(1,[z7,z2,z4,z5,z323,z6])],[(0,[z71,z15,z7,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z54,z5,z6])],[(0,[z324,z7,z2,z3,z4,z5,z6]),(0,[z126,z7,z2,z3,z4,z285,z6]),(0,[z9,z7,z2,z3,z21,z5,z6]),(0,[z7,z2,z3,z4,z325,z5,z6]),(0,[z7,z32,z2,z85,z4,z5,z6])],[(0,[z1,z7,z2,z3,z4,z5,z18]),(0,[z35,z7,z2,z24,z4,z5,z6]),(0,[z35,z7,z3,z4,z45,z5,z6]),(0,[z7,z2,z3,z4,z326,z5,z6]),(1,[z7,z2,z3,z150,z5,z6])],[(0,[z327,z7,z2,z3,z4,z5,z6]),(0,[z124,z7,z2,z3,z4,z5,z6]),(0,[z35,z7,z2,z3,z4,z5,z6]),(0,[z71,z7,z2,z3,z4,z6,z60])],[(1,[z267,z7,z2,z4,z5,z6]),(0,[z2,z3,z99,z328,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z208,z6]),(0,[z7,z2,z3,z4,z5,z5,z6]),(0,[z7,z2,z3,z53,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z329])],[(0,[z7,z2,z330,z3,z4,z5,z6]),(0,[z331,z7,z66,z2,z3,z5,z6])],[(0,[z7,z332,z2,z3,z4,z5,z6]),(0,[z7,z300,z3,z4,z5,z6,z57]),(0,[z90,z170,z2,z3,z4,z5,z6])],[(0,[z65,z7,z2,z146,z4,z5,z6])],[(0,[z2,z3,z333,z4,z5,z18,z6]),(0,[z62,z7,z66,z2,z3,z4,z6])],[(0,[z7,z334,z2,z3,z4,z5,z6])],[(0,[z91,z2,z3,z4,z5,z18,z6]),(0,[z1,z2,z85,z3,z4,z5,z6]),(1,[z7,z2,z235,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z6,z335])]],
   [[(1,[z7,z3,z4,z5,z128,z6]),(0,[z336,z7,z2,z3,z4,z5,z6]),(0,[z71,z7,z44,z3,z4,z5,z6]),(1,[z7,z224,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z6,z337]),(0,[z7,z2,z3,z5,z18,z6,z19]),(0,[z7,z2,z3,z118,z25,z5,z6])],[(0,[z338,z7,z2,z3,z4,z5,z6]),(0,[z2,z3,z223,z4,z118,z5,z6]),(0,[z7,z2,z4,z92,z5,z6,z14]),(1,[z7,z2,z3,z339,z5,z6])],[(0,[z7,z2,z340,z3,z4,z5,z6]),(1,[z218,z7,z3,z4,z5,z6]),(0,[z12,z7,z66,z2,z3,z5,z6]),(0,[z7,z32,z2,z49,z4,z5,z6]),(0,[z7,z341,z2,z3,z4,z5,z6]),(0,[z342,z2,z3,z4,z25,z5,z6])],[(1,[z7,z2,z3,z272,z4,z5]),(0,[z7,z2,z343,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z344])],[(0,[z97,z15,z2,z3,z4,z5,z6]),(0,[z97,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z345,z4,z5,z6]),(0,[z35,z62,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z346])],[(0,[z98,z2,z3,z4,z5,z18,z6]),(0,[z7,z44,z2,z3,z4,z6,z60])],[(0,[z347,z7,z2,z3,z4,z5,z6]),(0,[z12,z7,z2,z3,z4,z5,z149]),(0,[z2,z3,z4,z5,z18,z6,z155]),(0,[z7,z2,z3,z348,z4,z5,z6]),(0,[z7,z2,z3,z25,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z57])],[(0,[z7,z2,z3,z4,z5,z6,z349])],[(0,[z350,z7,z2,z3,z4,z5,z6]),(0,[z2,z34,z3,z4,z5,z18,z6]),(0,[z10,z7,z44,z2,z3,z4,z6]),(0,[z1,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z333,z4,z5,z6]),(0,[z7,z2,z3,z52,z25,z5,z6])],[(0,[z351,z90,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z339,z4,z5,z6])],[(0,[z7,z3,z4,z45,z5,z6,z60]),(0,[z7,z2,z3,z4,z5,z6,z352]),(0,[z351,z7,z2,z3,z4,z5,z6])],[(0,[z7,z164,z2,z138,z3,z4,z5]),(0,[z353,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z16,z2,z3,z5,z6]),(0,[z7,z354,z2,z3,z4,z5,z6]),(0,[z35,z2,z3,z4,z5,z18,z6]),(0,[z7,z66,z84,z2,z3,z5,z6])],[(0,[z7,z355,z2,z138,z3,z5,z6]),(0,[z7,z173,z2,z85,z3,z5,z6])],[(1,[z7,z355,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z356,z5,z6]),(0,[z12,z7,z98,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z67,z4,z5,z6]),(0,[z7,z357,z2,z3,z4,z5,z6]),(0,[z7,z32,z84,z2,z3,z4,z5]),(0,[z7,z2,z3,z25,z27,z5,z6])],[(0,[z131,z7,z2,z4,z92,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z358]),(0,[z7,z2,z3,z359,z4,z5,z6]),(0,[z7,z360,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z361])],[(0,[z7,z76,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z362,z4,z5,z6]),(1,[z71,z7,z66,z2,z3,z6]),(0,[z7,z2,z363,z3,z4,z5,z6]),(0,[z7,z2,z3,z364,z4,z5,z6])],[(0,[z7,z258,z2,z3,z4,z5,z110]),(1,[z2,z3,z328,z4,z5,z6]),(1,[z238,z2,z3,z4,z5,z6])],[(0,[z365,z7,z2,z3,z4,z5,z6]),(0,[z366,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z25,z92,z5,z6]),(0,[z7,z2,z114,z3,z25,z5,z6])],[(0,[z7,z2,z367,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z368,z6]),(0,[z1,z105,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z18,z6]),(0,[z7,z3,z4,z5,z106,z6,z46]),(0,[z7,z2,z11,z3,z4,z92,z6]),(0,[z7,z2,z4,z5,z102,z6,z73])],[(0,[z7,z369,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z5,z57])],[(0,[z7,z173,z24,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z335]),(0,[z7,z370,z2,z3,z25,z5,z6])],[(0,[z2,z3,z4,z5,z18,z6,z14])],[(0,[z35,z108,z7,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z288,z5,z6]),(0,[z71,z7,z66,z2,z3,z4,z6]),(0,[z7,z2,z11,z3,z4,z5,z6]),(1,[z7,z32,z2,z4,z5,z73])],[(0,[z2,z34,z3,z160,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z73]),(0,[z7,z2,z3,z4,z5,z371,z6]),(0,[z7,z2,z372,z3,z4,z5,z6]),(0,[z7,z373,z2,z3,z4,z5,z6]),(0,[z7,z2,z374,z3,z4,z5,z6])],[(0,[z7,z2,z3,z375,z4,z5,z6])],[(0,[z7,z2,z3,z67,z4,z110,z6]),(1,[z1,z2,z3,z4,z5,z169]),(0,[z7,z2,z3,z4,z5,z376,z6]),(0,[z7,z2,z3,z377,z4,z5,z6])]],
   [[(0,[z1,z2,z138,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z378,z5,z6]),(0,[z7,z2,z3,z4,z379,z5,z6]),(0,[z7,z84,z173,z2,z3,z5,z6]),(0,[z2,z49,z179,z3,z4,z5,z6])],[(0,[z380,z7,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z149]),(1,[z7,z360,z3,z4,z5,z6]),(0,[z7,z2,z3,z381,z4,z5,z6]),(0,[z382,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z57])],[(0,[z2,z3,z4,z27,z5,z18,z6]),(0,[z7,z2,z3,z4,z39,z5,z6])],[],[(0,[z7,z2,z3,z383,z4,z5,z6])],[(0,[z384,z7,z2,z3,z4,z5,z6]),(0,[z7,z385,z2,z3,z4,z5,z6]),(1,[z12,z2,z3,z4,z5,z18]),(0,[z7,z44,z2,z11,z3,z4,z6]),(0,[z322,z2,z3,z4,z5,z6,z14]),(1,[z2,z3,z4,z386,z5,z6]),(0,[z259,z2,z3,z4,z5,z6,z149]),(0,[z7,z2,z3,z387,z4,z5,z6])],[(0,[z7,z2,z388,z3,z4,z5,z6]),(0,[z71,z7,z3,z4,z5,z106,z6])],[(0,[z7,z2,z3,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z17,z5,z6]),(0,[z7,z2,z389,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z390,z6]),(0,[z7,z391,z2,z3,z4,z5,z6]),(0,[z392,z7,z2,z3,z4,z5,z6])],[(0,[z1,z7,z98,z2,z3,z4,z5]),(0,[z393,z7,z2,z3,z4,z5,z6]),(0,[z7,z300,z2,z3,z4,z5,z6])],[(1,[z7,z2,z3,z234,z5,z6]),(0,[z7,z2,z11,z3,z67,z4,z6]),(0,[z7,z2,z3,z4,z394,z5,z6])],[(1,[z131,z2,z160,z4,z5,z6]),(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z272,z4,z54,z5]),(0,[z62,z7,z2,z3,z4,z6,z14])],[(0,[z15,z2,z3,z134,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z18,z6]),(1,[z7,z2,z3,z395,z4,z6])],[(0,[z108,z7,z16,z3,z4,z5,z6]),(0,[z124,z7,z3,z160,z4,z5,z6]),(0,[z7,z98,z2,z3,z4,z27,z5])],[(0,[z7,z32,z105,z2,z4,z5,z6]),(0,[z7,z26,z2,z3,z4,z5,z6])],[(0,[z7,z105,z2,z4,z92,z5,z6]),(0,[z396,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z11,z3,z4,z6])],[(1,[z397,z7,z2,z3,z4,z6]),(0,[z7,z398,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z5,z18,z6]),(0,[z399,z7,z2,z3,z4,z5,z6]),(0,[z7,z105,z2,z85,z4,z5,z6]),(0,[z7,z2,z3,z4,z400,z5,z6]),(0,[z7,z32,z2,z3,z4,z5,z6])]],
   [[(0,[z65,z7,z2,z85,z4,z5,z6]),(1,[z7,z2,z3,z4,z27,z57])],[(0,[z2,z3,z160,z4,z5,z18,z6]),(0,[z218,z7,z2,z3,z4,z5,z6]),(0,[z7,z401,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z402,z5,z6])],[(0,[z7,z173,z3,z4,z54,z5,z6]),(1,[z7,z248,z2,z3,z4,z5]),(0,[z7,z2,z3,z25,z45,z5,z6])],[(0,[z97,z126,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z68,z4,z5,z6]),(0,[z9,z7,z173,z3,z4,z5,z6])],[(0,[z7,z2,z3,z403,z4,z5,z6]),(0,[z1,z404,z2,z3,z4,z5,z6]),(0,[z405,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z406,z4,z5,z6]),(1,[z7,z2,z3,z25,z5,z6])],[(0,[z7,z2,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z407]),(0,[z12,z7,z2,z3,z4,z27,z5]),(0,[z7,z408,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z21,z25,z5,z6]),(0,[z7,z66,z66,z2,z3,z5,z6])],[(0,[z10,z2,z3,z4,z5,z18,z6]),(0,[z2,z3,z4,z25,z5,z18,z6]),(1,[z7,z2,z3,z72,z5,z6])],[(0,[z7,z2,z409,z3,z4,z5,z6])],[(0,[z410,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z411,z4,z6]),(0,[z7,z412,z2,z3,z4,z5,z6]),(0,[z7,z56,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z413,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z414])],[(0,[z7,z415,z2,z3,z4,z5,z6]),(0,[z416,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z25,z5,z5,z6])],[(0,[z7,z2,z3,z4,z118,z5,z6])],[(0,[z7,z2,z3,z4,z5,z417,z6]),(0,[z418,z7,z2,z3,z4,z5,z6]),(0,[z342,z7,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z419])],[(0,[z7,z16,z2,z3,z4,z5,z6]),(0,[z97,z7,z173,z2,z3,z5,z6]),(1,[z7,z178,z2,z3,z4,z5]),(0,[z7,z2,z3,z420,z4,z5,z6])],[(0,[z7,z2,z3,z104,z160,z4,z6]),(0,[z7,z2,z3,z134,z4,z5,z315]),(0,[z7,z105,z2,z146,z4,z5,z6])],[(0,[z7,z2,z3,z134,z25,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z6,z421]),(0,[z422,z7,z2,z3,z4,z5,z6])],[],[(0,[z7,z2,z3,z4,z423,z5,z6]),(0,[z7,z2,z424,z3,z160,z5,z6]),(0,[z0,z7,z44,z2,z3,z4,z6]),(0,[z7,z425,z2,z3,z4,z5,z6]),(0,[z7,z90,z2,z3,z4,z5,z6])],[(0,[z7,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z426,z5,z6]),(1,[z212,z7,z3,z4,z5,z6])],[(0,[z2,z24,z3,z4,z5,z18,z6]),(0,[z427,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z428]),(0,[z71,z7,z98,z3,z4,z5,z6])],[(0,[z9,z7,z66,z2,z3,z5,z6]),(0,[z7,z170,z2,z3,z4,z5,z6])],[(1,[z7,z2,z429,z3,z5,z6]),(1,[z7,z66,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z430,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z431]),(0,[z7,z2,z3,z4,z5,z102,z6])],[(0,[z7,z2,z3,z4,z5,z6,z432]),(0,[z7,z2,z3,z4,z5,z6,z433]),(1,[z7,z66,z44,z2,z3,z6]),(0,[z7,z168,z66,z2,z3,z5,z6])],[(0,[z7,z2,z3,z434,z4,z5,z6]),(0,[z7,z2,z3,z435,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z40,z5]),(0,[z7,z2,z3,z25,z5,z6,z57]),(0,[z7,z2,z3,z40,z5,z6,z149])],[(1,[z7,z2,z137,z4,z5,z6]),(0,[z7,z2,z436,z3,z4,z5,z6]),(0,[z126,z7,z2,z3,z134,z5,z6]),(0,[z7,z258,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z437]),(0,[z7,z438,z2,z3,z4,z5,z6])],[(0,[z126,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z439,z6]),(0,[z7,z440,z2,z3,z4,z5,z6])],[(0,[z441,z7,z2,z3,z4,z5,z6]),(1,[z7,z98,z3,z4,z5,z46]),(1,[z7,z26,z3,z4,z5,z106]),(0,[z7,z2,z3,z4,z5,z442,z6])],[(0,[z7,z443,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z45,z5,z6]),(0,[z7,z2,z3,z444,z25,z5,z6]),(0,[z7,z2,z3,z25,z5,z6,z352])],[],[(0,[z7,z178,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z445])]],
   [[(0,[z35,z71,z7,z3,z4,z5,z6])],[(0,[z7,z2,z3,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z446,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z445,z73])],[(0,[z0,z16,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z447])],[(0,[z7,z2,z3,z4,z448,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z169]),(0,[z44,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z449,z3,z4,z5,z6])],[(1,[z382,z2,z3,z4,z5,z6])],[(0,[z2,z3,z52,z4,z5,z18,z6]),(0,[z450,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z5,z5,z6])],[(0,[z7,z66,z2,z3,z38,z5,z6]),(0,[z7,z451,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z25,z5,z18,z6]),(0,[z452,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z453,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z7,z98,z2,z49,z3,z4,z5]),(0,[z7,z2,z3,z454,z4,z5,z6])],[(0,[z35,z7,z105,z3,z4,z5,z6]),(0,[z7,z455,z2,z3,z4,z5,z6]),(0,[z7,z2,z49,z3,z99,z4,z5])],[(1,[z7,z2,z3,z4,z456,z6]),(1,[z0,z2,z3,z4,z110,z6]),(0,[z284,z2,z3,z4,z5,z18,z6]),(0,[z7,z248,z2,z3,z4,z54,z5]),(0,[z7,z98,z32,z2,z3,z4,z5]),(0,[z7,z360,z3,z4,z118,z5,z6]),(0,[z7,z2,z3,z457,z4,z5,z6])],[(1,[z7,z2,z3,z77,z5,z6]),(0,[z7,z458,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z457,z4,z6]),(0,[z7,z2,z3,z459,z4,z5,z6])],[],[(0,[z91,z2,z34,z3,z4,z5,z6]),(0,[z1,z84,z2,z3,z4,z5,z6]),(0,[z7,z2,z460,z3,z4,z5,z6]),(0,[z7,z98,z2,z3,z4,z5,z46]),(0,[z7,z2,z3,z237,z4,z5,z6])],[(0,[z7,z2,z3,z461,z4,z5,z6]),(0,[z1,z44,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z281,z4,z5]),(0,[z7,z2,z3,z4,z5,z220,z14])],[(0,[z1,z15,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z315]),(0,[z1,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z462,z5,z6]),(0,[z7,z2,z3,z463,z4,z5,z6]),(0,[z7,z464,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z395,z4,z5,z6])]],
   [[(0,[z32,z2,z3,z4,z5,z18,z6]),(0,[z9,z7,z84,z2,z3,z5,z6]),(0,[z7,z219,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z465]),(0,[z7,z66,z2,z3,z5,z102,z6]),(0,[z7,z2,z3,z466,z4,z5,z6])],[(0,[z7,z242,z2,z3,z4,z5,z6])],[(1,[z7,z2,z3,z435,z5,z6]),(0,[z1,z1,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z467,z5,z6]),(0,[z10,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z468,z6])],[(0,[z469,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z470,z6]),(0,[z97,z7,z2,z3,z99,z5,z6]),(0,[z471,z7,z2,z3,z4,z5,z6]),(0,[z7,z89,z44,z2,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z6,z250])],[(0,[z131,z7,z2,z160,z4,z5,z6]),(0,[z7,z98,z3,z21,z4,z5,z6]),(0,[z7,z472,z2,z3,z4,z5,z6])],[(0,[z171,z2,z3,z4,z5,z18,z6]),(1,[z2,z3,z25,z386,z5,z6])],[(0,[z7,z355,z2,z3,z4,z5,z6]),(0,[z1,z66,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z473,z4,z5,z6])],[(1,[z7,z474,z2,z3,z4,z5]),(0,[z16,z2,z3,z4,z5,z18,z6]),(0,[z131,z7,z2,z34,z4,z5,z6]),(0,[z7,z105,z2,z24,z4,z5,z6]),(0,[z7,z475,z2,z3,z4,z5,z6])],[(0,[z89,z2,z3,z4,z5,z18,z6])],[(0,[z108,z7,z24,z3,z4,z5,z6]),(0,[z7,z2,z476,z3,z4,z5,z6]),(0,[z97,z2,z3,z4,z47,z5,z6]),(0,[z65,z7,z2,z3,z4,z5,z6]),(0,[z7,z477,z2,z3,z4,z5,z6])],[(0,[z7,z2,z476,z3,z160,z4,z5]),(0,[z30,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z299,z4,z5])],[(0,[z7,z2,z478,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z479])],[(0,[z7,z66,z173,z2,z3,z5,z6]),(0,[z9,z7,z3,z21,z4,z5,z6])],[(0,[z35,z131,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z480]),(1,[z7,z2,z85,z118,z5,z6]),(0,[z7,z2,z3,z4,z5,z481,z6])],[(0,[z1,z98,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z482,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z483,z5,z6]),(0,[z7,z66,z2,z3,z160,z5,z6]),(1,[z123,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z484]),(0,[z126,z7,z2,z3,z4,z456,z6])],[(0,[z7,z2,z3,z4,z5,z6,z485]),(0,[z2,z3,z4,z118,z5,z18,z6])],[(0,[z7,z398,z2,z3,z160,z4,z5]),(0,[z7,z94,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z99,z4,z5,z6]),(0,[z2,z3,z4,z92,z5,z18,z6]),(0,[z33,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z34,z3,z4,z5,z6]),(0,[z7,z486,z2,z3,z4,z5,z6]),(0,[z7,z2,z487,z3,z4,z5,z6]),(0,[z7,z2,z488,z3,z4,z5,z6])],[(0,[z1,z2,z489,z3,z4,z5,z6])],[(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z60])],[(0,[z7,z490,z2,z3,z4,z5,z6]),(0,[z84,z2,z3,z4,z5,z18,z6]),(0,[z7,z3,z4,z45,z5,z106,z6]),(0,[z7,z2,z11,z3,z213,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z149])],[(0,[z101,z7,z2,z3,z4,z5,z6]),(0,[z491,z7,z2,z3,z4,z5,z6]),(0,[z492,z7,z2,z3,z160,z5,z6])],[(0,[z7,z2,z3,z4,z5,z493,z6]),(1,[z202,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z494,z6])],[(0,[z7,z2,z3,z411,z4,z54,z6]),(0,[z7,z3,z237,z4,z118,z5,z6]),(0,[z7,z89,z2,z3,z4,z5,z6])],[(0,[z7,z2,z495,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z496])],[(0,[z7,z2,z3,z4,z5,z6,z55]),(0,[z7,z3,z4,z5,z6,z250,z73])],[(0,[z97,z10,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z497,z4,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z6]),(0,[z7,z173,z2,z3,z25,z5,z6])],[(0,[z156,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z281,z4,z5,z6])],[(0,[z7,z2,z3,z47,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z498])]],
   [[(0,[z65,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z264,z4,z5,z6])],[(0,[z7,z2,z499,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z6]),(1,[z7,z2,z3,z333,z5,z6])],[(0,[z97,z2,z3,z4,z5,z110,z6]),(0,[z1,z2,z3,z4,z5,z6,z46]),(0,[z7,z500,z2,z3,z4,z5,z6]),(0,[z7,z173,z2,z3,z21,z5,z6]),(0,[z7,z2,z501,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z502,z5,z6]),(0,[z7,z503,z2,z3,z4,z5,z6]),(0,[z238,z2,z3,z99,z4,z5,z6])],[(0,[z7,z504,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z146,z25,z5,z6])],[],[],[(0,[z7,z2,z3,z4,z5,z285,z6]),(0,[z7,z84,z2,z3,z5,z6,z149]),(0,[z7,z2,z3,z4,z505,z5,z6])],[(0,[z7,z2,z506,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z162,z6])],[(0,[z7,z2,z3,z51,z4,z5,z6]),(0,[z7,z84,z26,z2,z3,z4,z5]),(0,[z7,z2,z3,z25,z5,z102,z6])],[(0,[z131,z16,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z507,z5,z6]),(0,[z132,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z501,z4,z5,z6]),(0,[z7,z2,z3,z508,z4,z5,z6]),(0,[z7,z84,z2,z49,z3,z4,z5]),(0,[z7,z166,z66,z2,z3,z5,z6]),(0,[z7,z509,z2,z3,z4,z5,z6]),(0,[z7,z89,z2,z3,z67,z4,z6]),(0,[z7,z89,z2,z3,z4,z6,z57])],[(0,[z7,z2,z3,z104,z4,z5,z6]),(0,[z7,z2,z3,z4,z54,z5,z6]),(0,[z7,z2,z49,z3,z4,z5,z102]),(0,[z7,z2,z3,z67,z4,z25,z6]),(0,[z7,z84,z2,z3,z99,z5,z6]),(0,[z7,z90,z2,z3,z4,z5,z57])],[(0,[z7,z2,z3,z510,z4,z5,z6]),(0,[z7,z2,z85,z4,z5,z102,z6]),(0,[z7,z66,z2,z374,z3,z5,z6])],[(0,[z153,z7,z2,z138,z3,z5,z6]),(0,[z108,z7,z2,z3,z25,z5,z6])],[(0,[z131,z7,z105,z2,z4,z5,z6]),(0,[z1,z126,z2,z3,z4,z5,z6]),(1,[z2,z3,z333,z5,z18,z6])],[(0,[z7,z2,z511,z3,z4,z5,z6]),(0,[z66,z2,z3,z4,z5,z18,z6]),(0,[z101,z2,z3,z4,z5,z18,z6])],[(0,[z131,z7,z2,z3,z4,z5,z6]),(0,[z12,z7,z90,z2,z3,z4,z5]),(0,[z180,z7,z2,z3,z4,z5,z6]),(0,[z267,z7,z2,z4,z5,z6,z60]),(0,[z7,z2,z3,z112,z4,z5,z6]),(1,[z7,z2,z3,z39,z5,z6]),(0,[z7,z2,z3,z4,z5,z512,z6])]],
   [[(0,[z7,z2,z3,z4,z260,z5,z6]),(0,[z2,z3,z4,z5,z18,z18,z6]),(0,[z7,z513,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z149])],[(0,[z1,z2,z3,z52,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z27,z5]),(0,[z7,z2,z3,z514,z4,z5,z6]),(0,[z7,z32,z2,z4,z5,z6,z73]),(0,[z7,z2,z49,z3,z25,z5,z6])],[],[(0,[z7,z515,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z294])],[(0,[z516,z7,z2,z3,z4,z5,z6]),(0,[z7,z224,z2,z3,z4,z118,z5]),(0,[z7,z2,z3,z517,z4,z5,z6]),(0,[z7,z66,z2,z3,z99,z5,z6]),(0,[z7,z3,z4,z5,z6,z74,z149]),(1,[z351,z2,z3,z4,z5,z6])],[(0,[z7,z26,z2,z3,z99,z4,z5]),(0,[z7,z2,z85,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z279,z6,z57])],[(0,[z7,z518,z2,z3,z4,z5,z6]),(0,[z2,z519,z3,z4,z5,z18,z6]),(0,[z520,z7,z2,z3,z4,z5,z6]),(0,[z7,z90,z2,z3,z4,z27,z6]),(1,[z7,z2,z3,z394,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z521]),(0,[z7,z66,z2,z3,z118,z5,z6]),(0,[z7,z32,z2,z3,z99,z4,z5])],[(0,[z7,z522,z2,z3,z4,z5,z6])],[(0,[z7,z523,z2,z3,z4,z54,z6])],[(0,[z524,z7,z2,z3,z4,z5,z6]),(0,[z7,z525,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z323,z6,z57])],[(0,[z7,z526,z2,z3,z4,z5,z6])],[(0,[z123,z7,z2,z4,z5,z110,z6]),(0,[z7,z2,z527,z3,z4,z5,z6])],[(0,[z65,z7,z2,z3,z40,z5,z6]),(0,[z528,z7,z2,z3,z4,z5,z6]),(0,[z62,z7,z32,z2,z4,z5,z6])],[(0,[z108,z7,z66,z2,z3,z5,z6]),(0,[z1,z2,z121,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z106,z6]),(0,[z7,z2,z3,z529,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z193])],[(1,[z156,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z4,z59,z5,z6])]],
   [[(0,[z126,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z530,z4,z5,z6]),(0,[z531,z7,z2,z3,z4,z5,z6]),(0,[z7,z532,z2,z3,z4,z5,z6]),(0,[z7,z2,z533,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z128,z6]),(0,[z7,z2,z534,z3,z4,z5,z6]),(0,[z7,z2,z3,z535,z4,z5,z6])],[(0,[z7,z105,z2,z4,z5,z102,z6]),(0,[z7,z536,z2,z3,z4,z5,z6])],[(0,[z97,z7,z2,z3,z5,z6,z149]),(0,[z12,z7,z26,z2,z3,z4,z5])],[(0,[z7,z66,z2,z138,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z537]),(0,[z12,z7,z2,z49,z3,z4,z5]),(0,[z7,z2,z3,z4,z538,z5,z6])],[(0,[z131,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z539,z4,z5,z6]),(0,[z7,z540,z2,z3,z4,z5,z6]),(0,[z541,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z542,z5,z6]),(1,[z7,z2,z3,z4,z139,z6])],[(0,[z12,z7,z32,z2,z3,z4,z5]),(0,[z7,z66,z44,z2,z3,z5,z6]),(0,[z7,z2,z3,z67,z4,z5,z6])],[(0,[z7,z2,z543,z3,z4,z5,z6])],[(0,[z7,z2,z3,z544,z4,z5,z6]),(0,[z7,z474,z2,z3,z4,z5,z6]),(0,[z1,z7,z90,z2,z3,z4,z5]),(0,[z545,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z546,z5,z6]),(0,[z7,z183,z2,z4,z5,z6,z46]),(0,[z7,z2,z3,z457,z4,z118,z6]),(0,[z547,z7,z2,z3,z4,z5,z6])],[(0,[z7,z548,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z549]),(0,[z7,z2,z3,z550,z4,z5,z6]),(1,[z7,z56,z2,z3,z5,z6])],[(0,[z2,z3,z4,z5,z18,z6,z313]),(0,[z7,z2,z551,z3,z4,z5,z6]),(0,[z7,z2,z552,z3,z4,z5,z6]),(1,[z342,z2,z3,z4,z5,z6])],[(0,[z7,z105,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z47,z5,z18,z6]),(0,[z2,z3,z4,z5,z18,z6,z316]),(0,[z7,z2,z3,z4,z261,z5,z6])],[],[(0,[z553,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z554,z5,z6])]],
   [[(0,[z108,z7,z138,z3,z4,z5,z6]),(0,[z227,z7,z2,z138,z4,z5,z6]),(0,[z7,z2,z3,z4,z120,z5,z6]),(0,[z2,z3,z4,z17,z5,z110,z6]),(0,[z174,z2,z3,z4,z5,z18,z6]),(0,[z71,z7,z2,z3,z67,z4,z6])],[(0,[z62,z7,z44,z2,z3,z4,z6]),(0,[z7,z2,z11,z3,z4,z27,z6]),(0,[z555,z7,z2,z3,z4,z5,z6])],[(0,[z556,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z24,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z557,z6]),(0,[z7,z558,z2,z3,z4,z5,z6]),(0,[z559,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z344]),(0,[z7,z2,z3,z4,z5,z6,z73])],[],[(0,[z239,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z560,z6]),(0,[z7,z2,z3,z561,z4,z5,z6]),(0,[z7,z2,z3,z4,z562,z5,z6]),(0,[z7,z2,z3,z4,z563,z5,z6])],[(0,[z131,z2,z3,z160,z4,z5,z6]),(0,[z7,z2,z3,z564,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z411,z4,z5,z6]),(0,[z7,z66,z2,z565,z3,z5,z6])],[(0,[z71,z2,z3,z4,z5,z18,z6]),(0,[z7,z66,z2,z3,z5,z6,z193]),(1,[z7,z2,z78,z4,z5,z6])],[(0,[z7,z566,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z25,z5,z6,z149])],[(0,[z7,z66,z2,z3,z4,z110,z6])],[(0,[z65,z7,z2,z3,z146,z5,z6])],[(0,[z2,z3,z264,z4,z54,z5,z6]),(0,[z7,z2,z501,z4,z54,z5,z6]),(0,[z567,z7,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z21,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z169]),(0,[z1,z7,z2,z49,z3,z4,z5]),(0,[z7,z568,z2,z3,z4,z5,z6]),(1,[z71,z7,z3,z4,z6,z60]),(0,[z62,z7,z2,z4,z5,z102,z6]),(0,[z7,z2,z569,z3,z4,z5,z6])],[],[(0,[z1,z7,z32,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z570,z6]),(0,[z7,z2,z571,z3,z4,z5,z6]),(0,[z7,z2,z3,z572,z4,z5,z6])]],
   [[(1,[z7,z2,z3,z67,z25,z6])],[(0,[z2,z3,z4,z5,z6,z294,z60]),(1,[z7,z3,z4,z5,z6,z74])],[(0,[z7,z2,z573,z3,z4,z5,z6]),(0,[z7,z2,z85,z4,z118,z5,z6]),(1,[z62,z7,z2,z4,z6,z14]),(0,[z7,z2,z3,z4,z13,z5,z6]),(0,[z7,z2,z3,z4,z5,z220,z6]),(0,[z7,z2,z3,z328,z4,z5,z6])],[(0,[z62,z7,z2,z3,z4,z92,z6]),(0,[z7,z2,z3,z4,z5,z6,z574])],[(0,[z7,z2,z3,z4,z5,z6,z575]),(0,[z1,z2,z3,z4,z47,z5,z6]),(0,[z7,z2,z576,z3,z4,z5,z6]),(1,[z31,z2,z3,z4,z5,z6]),(0,[z577,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z578,z4,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z57]),(0,[z62,z7,z105,z2,z4,z5,z6]),(1,[z7,z523,z2,z3,z4,z6]),(0,[z7,z2,z3,z299,z4,z118,z5])],[(0,[z16,z2,z34,z3,z4,z5,z6]),(0,[z1,z2,z3,z134,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z14]),(0,[z62,z7,z2,z11,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z344,z14])],[(0,[z7,z2,z3,z4,z5,z6,z579]),(0,[z7,z2,z3,z4,z5,z6,z580]),(0,[z62,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z581,z4,z5,z6]),(0,[z7,z2,z85,z3,z40,z5,z6]),(0,[z7,z32,z2,z3,z4,z5,z102])],[(0,[z7,z2,z3,z582,z4,z5,z6]),(0,[z7,z2,z3,z4,z583,z5,z6]),(1,[z492,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z584,z6])],[(1,[z7,z3,z211,z4,z5,z6]),(0,[z585,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z139,z5,z6])],[(0,[z7,z586,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z67,z5,z6])],[(0,[z131,z91,z2,z3,z4,z5,z6]),(0,[z91,z7,z2,z3,z25,z5,z6]),(0,[z0,z2,z34,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z587,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z73])],[(0,[z7,z2,z3,z588,z4,z5,z6])],[(0,[z15,z7,z3,z4,z45,z5,z6]),(0,[z7,z2,z137,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z589,z5,z6]),(1,[z2,z3,z4,z5,z6,z61])],[(0,[z15,z7,z2,z3,z4,z5,z6]),(0,[z590,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z424,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z17,z6]),(0,[z7,z32,z2,z3,z25,z5,z6])]],
   [[(0,[z273,z1,z2,z3,z4,z5,z6]),(0,[z7,z591,z2,z3,z4,z5,z6])],[],[],[(0,[z592,z7,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z593,z5,z18,z6]),(0,[z7,z2,z3,z4,z5,z6,z594])],[(0,[z2,z3,z4,z554,z5,z18,z6]),(0,[z382,z2,z3,z4,z5,z6,z73]),(0,[z595,z7,z2,z3,z4,z5,z6]),(0,[z405,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z386,z5,z6])],[(1,[z1,z2,z3,z4,z5,z18]),(0,[z7,z523,z2,z3,z4,z5,z6]),(0,[z212,z7,z3,z4,z5,z6,z14]),(0,[z7,z70,z2,z4,z5,z6,z57])],[(0,[z62,z7,z2,z3,z67,z4,z6])],[(0,[z15,z108,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z596]),(0,[z1,z10,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z77,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z597,z6])],[(0,[z126,z7,z173,z2,z3,z5,z6]),(0,[z9,z126,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z598])],[],[(0,[z10,z7,z2,z3,z4,z17,z6]),(0,[z35,z7,z173,z3,z4,z5,z6]),(0,[z35,z7,z2,z3,z25,z5,z6])],[(0,[z7,z2,z235,z3,z4,z6,z46])],[(0,[z1,z2,z3,z4,z5,z110,z6]),(0,[z599,z7,z2,z3,z4,z5,z6]),(0,[z7,z173,z3,z4,z5,z106,z6]),(0,[z7,z89,z2,z3,z150,z5,z6])],[(0,[z7,z16,z2,z3,z25,z5,z6]),(0,[z62,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z600,z4,z5,z6]),(1,[z7,z66,z2,z11,z3,z6]),(1,[z7,z66,z2,z3,z27,z6])],[(0,[z91,z7,z66,z2,z3,z5,z6]),(0,[z2,z49,z3,z4,z5,z18,z6]),(0,[z7,z2,z4,z5,z6,z287,z46])],[(0,[z7,z2,z3,z4,z601,z5,z6]),(0,[z7,z2,z3,z25,z5,z6,z193])]],
   [[(0,[z7,z602,z2,z3,z4,z5,z6])],[(0,[z603,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z604]),(0,[z7,z2,z3,z4,z5,z6,z287]),(0,[z7,z66,z2,z3,z4,z25,z6]),(0,[z7,z2,z3,z4,z605,z5,z6])],[(0,[z7,z90,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z606,z6])],[(0,[z97,z2,z3,z4,z5,z18,z6])],[(1,[z227,z7,z2,z4,z5,z6]),(0,[z12,z7,z2,z3,z4,z5,z169]),(0,[z71,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z49,z3,z4,z5,z73]),(0,[z7,z66,z509,z2,z3,z5,z6])],[(0,[z15,z2,z3,z4,z5,z18,z6]),(0,[z153,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z607,z4,z5,z6])],[(0,[z7,z2,z3,z4,z608,z5,z6]),(0,[z7,z66,z2,z3,z54,z5,z6]),(0,[z7,z98,z84,z2,z3,z4,z5])],[(1,[z7,z2,z4,z5,z196,z6]),(0,[z609,z7,z2,z3,z4,z5,z6]),(0,[z7,z610,z2,z3,z4,z5,z6]),(0,[z7,z66,z44,z2,z3,z4,z6]),(0,[z7,z2,z611,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z419,z149])],[(0,[z7,z2,z3,z612,z4,z5,z6]),(0,[z7,z89,z2,z3,z339,z5,z6])],[],[(0,[z7,z2,z3,z4,z5,z6,z613])],[(1,[z7,z2,z3,z83,z5,z6]),(0,[z7,z66,z2,z3,z5,z512,z6]),(1,[z7,z66,z2,z3,z6,z193]),(0,[z7,z2,z3,z4,z5,z6,z419])],[(0,[z2,z3,z21,z4,z5,z18,z6]),(0,[z35,z7,z66,z2,z3,z5,z6]),(1,[z2,z179,z3,z4,z5,z6])],[(0,[z7,z2,z4,z92,z5,z102,z6])],[(0,[z1,z2,z3,z4,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z614,z6]),(1,[z7,z2,z3,z4,z261,z6])],[(0,[z35,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z368,z6]),(0,[z7,z24,z3,z52,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z615]),(0,[z7,z477,z3,z4,z5,z6,z149])]],
   [[(0,[z7,z332,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z394,z5,z6,z57])],[(0,[z7,z2,z616,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z617]),(0,[z7,z26,z2,z3,z4,z5,z106])],[(0,[z7,z2,z3,z618,z4,z5,z6]),(0,[z7,z2,z3,z83,z5,z6,z73]),(0,[z7,z2,z3,z563,z25,z5,z6])],[(0,[z7,z44,z3,z4,z45,z5,z6]),(0,[z7,z84,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z323,z6])],[(0,[z2,z34,z3,z4,z17,z5,z6]),(0,[z619,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z519,z3,z4,z5,z6]),(0,[z7,z44,z2,z3,z4,z5,z6]),(0,[z302,z2,z3,z4,z5,z6,z60]),(0,[z7,z2,z3,z25,z5,z6,z73]),(0,[z2,z3,z4,z25,z386,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z620]),(0,[z30,z2,z3,z4,z54,z5,z6])],[(0,[z1,z2,z3,z4,z27,z5,z6]),(0,[z9,z7,z2,z3,z54,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z621])],[(0,[z397,z7,z2,z3,z160,z4,z6]),(0,[z0,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z622,z5,z6]),(0,[z7,z2,z429,z3,z4,z5,z6])],[(0,[z7,z2,z138,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z378,z5,z6]),(1,[z7,z2,z53,z4,z5,z6]),(0,[z7,z2,z3,z4,z444,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z329]),(0,[z7,z2,z3,z623,z4,z5,z6])],[(0,[z1,z2,z3,z4,z92,z5,z6]),(0,[z7,z3,z21,z4,z54,z5,z6]),(0,[z624,z7,z2,z3,z4,z5,z6])],[(0,[z126,z7,z2,z3,z5,z6,z149]),(0,[z7,z2,z3,z4,z5,z625,z6])],[(0,[z7,z24,z3,z4,z5,z106,z6]),(1,[z2,z3,z4,z5,z6,z209]),(0,[z7,z2,z3,z4,z5,z6,z626])],[(0,[z7,z2,z3,z4,z627,z5,z6]),(1,[z7,z2,z3,z260,z5,z6]),(0,[z628,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z11,z3,z25,z5,z6]),(0,[z7,z629,z2,z3,z4,z5,z6])],[(0,[z7,z2,z42,z138,z3,z4,z6]),(0,[z62,z91,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z445]),(0,[z7,z2,z3,z4,z630,z5,z6])],[(0,[z631,z7,z2,z3,z4,z5,z6]),(0,[z126,z7,z2,z3,z99,z5,z6]),(0,[z1,z7,z26,z2,z3,z4,z5])]],
   [[(0,[z7,z2,z3,z4,z17,z5,z6]),(1,[z7,z66,z2,z3,z17,z6]),(1,[z1,z2,z3,z4,z5,z149]),(0,[z490,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z68,z52,z4,z6]),(0,[z7,z2,z3,z4,z632,z5,z6]),(0,[z7,z2,z36,z3,z4,z5,z6]),(0,[z7,z90,z98,z2,z3,z4,z5])],[(0,[z7,z2,z633,z3,z4,z5,z6]),(0,[z7,z94,z2,z3,z5,z110,z6]),(0,[z7,z2,z3,z4,z634,z5,z6])],[(0,[z350,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z635,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z636]),(0,[z7,z2,z3,z4,z5,z6,z637])],[(0,[z10,z7,z2,z3,z25,z5,z6]),(0,[z26,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z4,z638,z5,z6]),(0,[z7,z44,z2,z3,z67,z4,z6]),(0,[z7,z2,z639,z3,z4,z5,z6])],[(0,[z1,z173,z2,z3,z4,z5,z6]),(0,[z7,z98,z3,z4,z45,z5,z6]),(0,[z7,z66,z451,z2,z3,z5,z6])],[(0,[z492,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z196,z110,z6]),(0,[z7,z98,z2,z3,z4,z5,z6]),(0,[z331,z7,z2,z3,z4,z5,z6]),(0,[z7,z357,z66,z2,z3,z5,z6])],[(1,[z2,z3,z223,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z346])],[(0,[z71,z108,z7,z3,z4,z5,z6]),(0,[z126,z2,z3,z134,z4,z5,z6]),(1,[z1,z98,z2,z3,z4,z5])],[],[(1,[z7,z2,z476,z3,z4,z5]),(0,[z2,z3,z99,z4,z5,z18,z6]),(0,[z7,z2,z4,z5,z6,z329,z60]),(0,[z7,z2,z3,z99,z4,z5,z6])],[(0,[z97,z16,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z160,z25,z5,z6]),(0,[z7,z2,z3,z4,z5,z640,z6])],[(1,[z35,z7,z52,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z641])],[(0,[z7,z2,z3,z4,z5,z6,z60]),(1,[z7,z2,z3,z59,z5,z6]),(0,[z322,z7,z2,z3,z4,z5,z6])],[(0,[z97,z9,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z642,z6]),(0,[z7,z404,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z643])],[],[(0,[z7,z2,z3,z4,z644,z5,z6]),(0,[z2,z3,z4,z5,z110,z18,z6]),(0,[z7,z2,z3,z4,z5,z6,z645])]],
   [[(0,[z646,z7,z2,z3,z4,z5,z6]),(0,[z97,z7,z2,z3,z4,z5,z6]),(0,[z35,z7,z2,z52,z4,z5,z6]),(0,[z7,z26,z2,z3,z25,z5,z6]),(0,[z7,z647,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z17,z5,z18,z6]),(0,[z7,z2,z3,z648,z4,z5,z6]),(0,[z7,z2,z3,z649,z4,z5,z6])],[(0,[z7,z2,z3,z4,z650,z5,z6]),(0,[z7,z651,z2,z3,z4,z5,z6])],[(0,[z652,z7,z2,z3,z4,z5,z6]),(1,[z126,z2,z3,z134,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z653])],[],[(0,[z10,z7,z66,z2,z3,z5,z6]),(0,[z2,z85,z3,z4,z5,z18,z6]),(1,[z7,z44,z3,z4,z45,z6]),(0,[z7,z2,z3,z25,z386,z5,z6]),(0,[z7,z654,z2,z3,z4,z5,z6])],[(0,[z7,z44,z2,z3,z112,z5,z6]),(1,[z7,z2,z3,z4,z203,z6])],[(1,[z7,z398,z2,z3,z4,z5]),(0,[z7,z2,z655,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z40,z5,z6])],[(0,[z0,z131,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z18,z6,z193]),(0,[z7,z2,z3,z4,z5,z6,z46]),(0,[z7,z2,z49,z3,z4,z27,z5]),(0,[z7,z2,z3,z4,z5,z6,z656]),(0,[z101,z7,z2,z3,z25,z5,z6]),(1,[z7,z84,z2,z3,z5,z149])],[(0,[z7,z657,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z658]),(0,[z7,z66,z2,z3,z17,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6]),(1,[z366,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z395,z4,z6,z73]),(0,[z7,z2,z3,z25,z5,z6,z598])],[(0,[z71,z0,z7,z2,z3,z4,z6]),(0,[z659,z7,z2,z3,z4,z5,z6]),(0,[z7,z24,z3,z21,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z660,z6]),(0,[z7,z89,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z661,z4,z5,z6])],[(0,[z7,z2,z3,z4,z662,z5,z6]),(0,[z7,z2,z3,z213,z4,z5,z6])],[(0,[z7,z2,z3,z4,z426,z5,z6]),(0,[z7,z663,z2,z3,z4,z5,z6]),(0,[z201,z7,z2,z3,z4,z5,z6]),(0,[z392,z7,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z664,z5,z6])],[(0,[z62,z10,z7,z2,z3,z4,z6]),(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z22,z4,z5,z6]),(0,[z416,z7,z2,z3,z25,z5,z6])],[],[(0,[z7,z2,z3,z4,z5,z6,z665]),(0,[z7,z666,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z154,z5,z6]),(0,[z418,z7,z2,z3,z25,z5,z6]),(0,[z342,z7,z2,z3,z25,z5,z6])]],
   [[(0,[z7,z474,z2,z138,z3,z4,z5]),(0,[z10,z2,z3,z4,z17,z5,z6])],[(0,[z7,z667,z2,z3,z4,z5,z6])],[(0,[z668,z7,z2,z3,z4,z5,z6]),(0,[z7,z32,z2,z3,z4,z5,z73]),(0,[z7,z2,z3,z4,z669,z5,z6])],[(0,[z9,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z4,z5,z6,z19]),(0,[z7,z2,z3,z670,z4,z5,z6]),(0,[z7,z671,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z672,z4,z5,z6]),(0,[z12,z2,z3,z4,z5,z18,z6]),(0,[z2,z3,z67,z4,z5,z18,z6])],[],[],[(0,[z7,z2,z3,z4,z4,z5,z6]),(0,[z7,z117,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z673]),(0,[z674,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z675,z6]),(0,[z2,z3,z134,z4,z47,z5,z6]),(1,[z1,z2,z3,z4,z40,z5]),(0,[z278,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z36,z3,z5,z6,z60]),(0,[z7,z2,z85,z3,z146,z5,z6]),(1,[z7,z566,z3,z4,z5,z6])],[(1,[z190,z7,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z7,z105,z24,z3,z4,z5,z6]),(0,[z676,z7,z2,z3,z4,z5,z6]),(0,[z677,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z203,z5,z6])],[(1,[z7,z2,z3,z4,z288,z5]),(0,[z7,z2,z3,z4,z678,z5,z6]),(0,[z7,z2,z679,z3,z4,z5,z6])],[(0,[z680,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z345,z4,z5,z6]),(1,[z1,z2,z3,z25,z5,z6]),(0,[z2,z3,z146,z4,z5,z18,z6]),(0,[z35,z7,z3,z52,z4,z5,z6]),(0,[z366,z2,z3,z4,z5,z6,z46]),(0,[z7,z2,z429,z3,z5,z6,z46]),(0,[z7,z90,z89,z2,z3,z4,z6])],[(0,[z681,z7,z2,z3,z4,z5,z6]),(0,[z7,z66,z98,z2,z3,z5,z6])],[],[(0,[z7,z2,z3,z4,z5,z682,z6]),(0,[z683,z7,z2,z3,z4,z5,z6]),(0,[z131,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z4,z456,z5,z6]),(0,[z7,z684,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z685,z5,z6]),(1,[z7,z2,z3,z13,z5,z6]),(0,[z7,z686,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z102,z18,z6]),(0,[z7,z66,z2,z3,z40,z5,z6]),(0,[z7,z2,z3,z25,z5,z6,z615])],[(0,[z10,z7,z2,z3,z435,z5,z6]),(0,[z7,z66,z2,z3,z5,z6,z46])],[],[],[(0,[z2,z3,z4,z5,z18,z6,z149]),(1,[z7,z477,z3,z4,z5,z6])],[(1,[z7,z2,z42,z3,z4,z6]),(0,[z7,z370,z2,z3,z4,z5,z6])],[(0,[z7,z566,z3,z4,z5,z6,z73])],[(0,[z7,z2,z3,z687,z4,z5,z6]),(0,[z7,z425,z66,z2,z3,z5,z6]),(0,[z7,z90,z66,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z688]),(0,[z71,z7,z2,z3,z4,z27,z6])],[(0,[z35,z7,z3,z4,z5,z106,z6]),(0,[z689,z7,z2,z3,z4,z5,z6]),(1,[z7,z3,z4,z5,z279,z6])],[(0,[z71,z10,z7,z2,z3,z4,z6]),(1,[z302,z2,z3,z4,z5,z6]),(0,[z148,z2,z49,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z690,z6]),(0,[z7,z2,z565,z3,z4,z5,z6]),(0,[z691,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z692])],[(0,[z7,z2,z3,z333,z5,z18,z6]),(0,[z7,z98,z26,z3,z4,z5,z6]),(0,[z7,z2,z3,z99,z40,z5,z6])],[(0,[z1,z2,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z67,z4,z27,z6])],[(1,[z1,z66,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z693])],[(0,[z694,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z95,z25,z5,z6])]],
   [[(0,[z2,z3,z134,z4,z5,z110,z6]),(0,[z62,z0,z7,z2,z3,z4,z6]),(0,[z1,z7,z2,z3,z4,z5,z169]),(0,[z105,z2,z3,z4,z5,z18,z6]),(0,[z7,z173,z2,z3,z54,z5,z6]),(0,[z7,z2,z3,z4,z695,z5,z6]),(0,[z7,z66,z2,z3,z4,z5,z6]),(0,[z7,z532,z2,z3,z25,z5,z6]),(0,[z7,z696,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z25,z17,z5,z6])],[(0,[z7,z697,z2,z3,z4,z5,z6])],[(0,[z15,z2,z34,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z698])],[(0,[z397,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z593,z5,z6]),(0,[z7,z699,z2,z3,z4,z5,z6])],[(0,[z0,z7,z2,z11,z3,z4,z6]),(0,[z516,z7,z66,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z700,z5,z6]),(0,[z701,z7,z2,z3,z4,z5,z6])],[(1,[z7,z242,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z702])],[(0,[z71,z7,z2,z3,z4,z45,z6]),(1,[z63,z2,z3,z4,z5,z6]),(0,[z7,z2,z703,z3,z4,z5,z6])],[(0,[z35,z15,z7,z3,z4,z5,z6]),(1,[z7,z2,z424,z3,z5,z6]),(0,[z7,z2,z4,z5,z6,z346,z149])],[(0,[z16,z2,z138,z3,z4,z5,z6]),(0,[z7,z2,z3,z67,z4,z6,z193]),(1,[z342,z2,z3,z25,z5,z6])],[(0,[z131,z2,z3,z4,z17,z5,z6]),(0,[z7,z105,z2,z3,z25,z5,z6]),(1,[z7,z2,z11,z4,z92,z6])],[(1,[z15,z138,z3,z4,z5,z6]),(0,[z0,z15,z2,z3,z4,z5,z6]),(0,[z15,z7,z24,z3,z4,z5,z6]),(0,[z0,z7,z66,z2,z3,z5,z6]),(0,[z1,z2,z3,z289,z4,z5,z6]),(0,[z1,z2,z3,z146,z4,z5,z6]),(0,[z7,z2,z3,z25,z5,z6,z60]),(0,[z7,z704,z2,z3,z4,z5,z6]),(0,[z26,z219,z2,z3,z4,z5,z6]),(0,[z65,z7,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z246,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z705,z6]),(0,[z7,z2,z489,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z209,z46])],[(0,[z7,z706,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z54,z25,z5,z6]),(0,[z7,z2,z3,z627,z25,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z66,z2,z3,z120,z5]),(0,[z707,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z234,z5,z6]),(0,[z148,z2,z3,z25,z5,z6])],[(0,[z0,z123,z7,z2,z4,z6]),(0,[z2,z3,z708,z4,z5,z6])],[(0,[z7,z2,z3,z709,z5,z6]),(0,[z710,z2,z3,z25,z5,z6]),(0,[z7,z32,z2,z345,z4,z5]),(0,[z71,z7,z66,z3,z6,z60]),(0,[z7,z32,z2,z649,z4,z5])],[(0,[z1,z2,z3,z4,z120,z5]),(0,[z1,z393,z2,z3,z4,z5]),(0,[z7,z242,z2,z3,z68,z4])],[(0,[z71,z302,z2,z3,z4,z6]),(0,[z7,z2,z85,z38,z5,z6])],[(0,[z7,z2,z3,z4,z711,z6])],[(0,[z7,z2,z3,z712,z5,z6]),(0,[z302,z66,z2,z3,z5,z6]),(0,[z7,z3,z72,z5,z6,z250])],[(0,[z178,z2,z3,z4,z5,z294])],[(0,[z7,z32,z2,z4,z5,z643]),(0,[z713,z170,z2,z3,z5,z6])],[(1,[z35,z180,z4,z5,z6])],[(0,[z1,z2,z3,z4,z27,z426]),(0,[z71,z7,z178,z3,z4,z60])],[(0,[z7,z398,z2,z3,z25,z5]),(0,[z7,z2,z714,z4,z5,z6]),(0,[z70,z2,z4,z5,z18,z6]),(0,[z7,z2,z3,z25,z6,z715])],[(0,[z71,z7,z3,z59,z6,z60])],[(0,[z202,z2,z3,z4,z5,z6]),(0,[z2,z78,z4,z5,z18,z6]),(0,[z716,z7,z2,z3,z5,z6])],[(0,[z15,z388,z3,z4,z5,z6]),(0,[z131,z2,z3,z4,z120,z5]),(0,[z717,z2,z3,z4,z5,z6]),(0,[z7,z66,z3,z5,z6,z74])],[(0,[z126,z2,z3,z5,z6,z419]),(0,[z718,z2,z3,z4,z5,z6])],[(0,[z322,z3,z4,z5,z6,z55]),(0,[z7,z2,z78,z4,z203,z6])],[(0,[z7,z2,z25,z5,z6,z329])],[(0,[z719,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z720,z6]),(0,[z35,z156,z7,z2,z4,z6]),(0,[z180,z2,z3,z25,z5,z6])],[(0,[z7,z721,z3,z4,z5,z6]),(0,[z7,z2,z3,z722,z5,z6])],[(0,[z7,z2,z3,z5,z58,z149])],[(0,[z1,z2,z321,z3,z4,z5]),(0,[z723,z248,z2,z3,z4,z5]),(0,[z7,z66,z178,z2,z3,z5])],[(0,[z7,z724,z2,z4,z5,z6]),(0,[z97,z2,z3,z725,z5,z6]),(0,[z1,z2,z3,z4,z5,z229]),(0,[z35,z52,z4,z5,z18,z6])],[(0,[z153,z7,z474,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z236]),(0,[z7,z44,z3,z612,z4,z6])],[(0,[z474,z2,z3,z4,z5,z18]),(0,[z7,z3,z726,z4,z5,z6])],[(0,[z7,z2,z3,z5,z6,z727]),(0,[z7,z66,z2,z3,z5,z162]),(0,[z2,z3,z67,z25,z386,z6])],[(0,[z66,z2,z3,z17,z18,z6]),(0,[z1,z2,z3,z4,z650,z5]),(0,[z26,z728,z2,z3,z4,z5]),(0,[z729,z2,z3,z4,z5,z6]),(0,[z7,z98,z3,z154,z5,z46])],[(0,[z12,z7,z477,z3,z4,z5])],[(0,[z392,z2,z3,z134,z5,z6]),(0,[z2,z3,z435,z5,z18,z6]),(0,[z1,z2,z3,z4,z5,z162]),(0,[z7,z2,z501,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z337]),(0,[z1,z32,z2,z85,z4,z5]),(0,[z2,z3,z4,z5,z730,z149]),(0,[z731,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z732,z6])],[(0,[z492,z7,z2,z476,z3,z5]),(0,[z7,z2,z3,z733,z5,z6]),(0,[z218,z123,z7,z4,z5,z6]),(0,[z170,z66,z2,z3,z5,z6]),(0,[z7,z2,z734,z3,z4,z6])]],
   [[(0,[z1,z164,z2,z3,z4,z5]),(0,[z62,z91,z7,z66,z2,z6]),(0,[z7,z98,z3,z4,z5,z41])],[(0,[z227,z108,z7,z4,z5,z6]),(0,[z2,z3,z333,z5,z18,z6]),(0,[z599,z1,z2,z3,z4,z5]),(0,[z735,z224,z2,z3,z4,z5])],[(0,[z131,z2,z476,z160,z4,z5]),(0,[z7,z66,z2,z3,z635,z6]),(0,[z30,z2,z501,z4,z5,z6]),(0,[z331,z7,z2,z38,z5,z6]),(0,[z7,z84,z477,z3,z5,z149]),(0,[z63,z2,z3,z394,z5,z6])],[(0,[z7,z2,z4,z5,z6,z736])],[(0,[z737,z7,z2,z4,z5,z6]),(0,[z7,z3,z738,z4,z5,z6])],[(0,[z1,z219,z2,z3,z4,z5]),(0,[z7,z66,z2,z576,z3,z6]),(0,[z7,z89,z2,z3,z112,z6])],[(0,[z7,z474,z2,z137,z4,z5]),(0,[z2,z3,z4,z5,z6,z445]),(0,[z7,z3,z4,z5,z6,z739]),(0,[z126,z7,z477,z3,z5,z6]),(0,[z218,z7,z94,z3,z5,z6]),(0,[z740,z1,z2,z4,z5,z6]),(0,[z2,z3,z741,z4,z5,z6]),(0,[z7,z742,z3,z4,z5,z6])],[(0,[z7,z743,z2,z3,z4,z5]),(0,[z0,z258,z2,z3,z4,z110]),(0,[z76,z2,z3,z333,z5,z6]),(0,[z2,z3,z272,z744,z4,z5]),(0,[z7,z3,z4,z5,z6,z745]),(0,[z746,z7,z2,z3,z4,z5]),(0,[z7,z2,z11,z466,z4,z6]),(0,[z7,z2,z3,z395,z83,z6])],[(1,[z1,z2,z3,z5,z19]),(0,[z7,z3,z4,z139,z6,z250])],[(0,[z7,z2,z3,z747,z5,z6]),(0,[z2,z3,z4,z5,z748,z169]),(0,[z7,z2,z11,z3,z112,z6]),(0,[z7,z2,z4,z261,z6,z287]),(0,[z7,z360,z85,z3,z5,z6]),(0,[z749,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z750,z5,z6]),(0,[z1,z492,z2,z3,z5,z6]),(0,[z1,z183,z2,z4,z5,z6]),(0,[z7,z2,z751,z4,z5,z6]),(0,[z7,z2,z3,z394,z5,z6])],[(0,[z7,z752,z2,z3,z5,z6]),(0,[z1,z66,z98,z2,z3,z5]),(0,[z173,z3,z54,z5,z18,z6])],[(0,[z2,z3,z4,z203,z18,z6]),(0,[z7,z2,z3,z753,z5,z6])],[(0,[z397,z131,z2,z4,z5,z6])],[(0,[z1,z754,z2,z3,z5,z6]),(0,[z7,z66,z32,z2,z3,z27]),(0,[z7,z3,z4,z5,z6,z755]),(0,[z2,z3,z756,z4,z5,z6])],[(0,[z7,z2,z3,z757,z4,z5])],[(0,[z131,z398,z2,z160,z4,z5]),(0,[z7,z66,z2,z3,z507,z6]),(0,[z7,z105,z2,z77,z5,z6]),(0,[z9,z7,z343,z3,z5,z6]),(0,[z62,z322,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z456,z6]),(0,[z2,z3,z4,z456,z18,z6]),(0,[z7,z2,z3,z4,z5,z758]),(0,[z0,z2,z3,z4,z110,z6]),(0,[z7,z258,z66,z2,z3,z110]),(0,[z7,z2,z3,z5,z759,z6])],[(0,[z7,z2,z3,z4,z760,z6]),(0,[z7,z761,z2,z3,z5,z6]),(0,[z1,z66,z89,z2,z3,z6]),(0,[z7,z2,z3,z77,z5,z6]),(0,[z7,z173,z3,z411,z54,z6]),(0,[z7,z2,z49,z3,z4,z139])],[(0,[z66,z2,z3,z223,z5,z6]),(0,[z7,z3,z237,z25,z5,z6])],[(0,[z7,z32,z2,z3,z4,z139])],[(0,[z7,z3,z762,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z763]),(0,[z7,z2,z49,z25,z5,z102])],[(0,[z7,z474,z355,z2,z3,z5]),(0,[z764,z2,z3,z4,z5,z6]),(0,[z765,z7,z3,z4,z5,z6]),(0,[z212,z7,z119,z3,z4,z5]),(0,[z63,z56,z2,z3,z5,z6])],[(0,[z766,z2,z3,z4,z5,z6]),(0,[z2,z3,z767,z4,z5,z6]),(0,[z212,z7,z3,z4,z5,z220])],[(0,[z1,z2,z3,z4,z5,z274]),(0,[z62,z7,z2,z3,z112,z6]),(0,[z7,z66,z3,z5,z768,z6])],[(0,[z7,z2,z3,z435,z5,z6]),(0,[z7,z2,z85,z562,z5,z6])],[(0,[z7,z769,z2,z3,z4,z5]),(0,[z7,z66,z2,z3,z5,z220]),(0,[z7,z166,z509,z3,z5,z6])],[(0,[z2,z3,z770,z4,z5,z6])],[(0,[z397,z131,z7,z2,z4,z6]),(0,[z7,z2,z476,z424,z3,z5]),(0,[z1,z2,z119,z3,z4,z5]),(0,[z7,z84,z477,z3,z4,z5])],[(0,[z7,z2,z771,z3,z4,z6]),(0,[z7,z2,z3,z725,z5,z6]),(0,[z7,z772,z3,z4,z5,z6]),(0,[z66,z2,z3,z134,z110,z6]),(0,[z516,z66,z2,z3,z110,z6]),(0,[z1,z2,z3,z4,z5,z220]),(0,[z7,z224,z2,z85,z4,z5]),(0,[z7,z773,z2,z3,z4,z5]),(0,[z7,z774,z2,z4,z5,z6]),(0,[z7,z84,z2,z78,z5,z149])],[(0,[z35,z304,z7,z4,z5,z6]),(0,[z1,z105,z24,z4,z5,z6]),(0,[z1,z98,z2,z3,z25,z5]),(0,[z7,z56,z2,z3,z5,z6])],[(0,[z7,z474,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z247,z6]),(0,[z7,z24,z4,z5,z6,z613]),(0,[z66,z2,z3,z5,z6,z445]),(0,[z7,z2,z3,z246,z150,z6])]],
   [[(0,[z7,z2,z3,z775,z5,z6])],[(0,[z35,z7,z582,z4,z5,z6]),(0,[z7,z776,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z777,z6]),(0,[z7,z66,z2,z3,z234,z6]),(0,[z259,z2,z3,z25,z5,z6]),(0,[z7,z778,z3,z4,z5,z6]),(0,[z7,z779,z3,z4,z5,z6])],[(0,[z7,z2,z3,z77,z68,z6]),(0,[z780,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z299,z4,z5])],[(0,[z7,z781,z2,z3,z5,z6]),(0,[z7,z3,z4,z5,z106,z782])],[(0,[z148,z2,z3,z4,z27,z5])],[],[(0,[z2,z3,z4,z783,z5,z6]),(0,[z7,z98,z240,z3,z4,z5]),(0,[z784,z2,z3,z272,z4,z5])],[(0,[z785,z7,z3,z4,z5,z6]),(0,[z2,z3,z5,z18,z6,z786]),(0,[z787,z2,z3,z4,z5,z6])],[],[(0,[z2,z3,z4,z288,z17,z5]),(0,[z2,z3,z395,z4,z6,z445])],[(0,[z265,z97,z2,z3,z5,z6]),(0,[z788,z1,z3,z4,z5,z6]),(0,[z2,z789,z4,z5,z18,z6]),(0,[z790,z2,z3,z4,z5,z6]),(0,[z366,z2,z3,z4,z261,z6])],[(0,[z33,z1,z2,z3,z4,z5]),(0,[z201,z7,z2,z3,z281,z5]),(0,[z71,z7,z488,z3,z4,z6]),(0,[z7,z791,z2,z3,z5,z6]),(0,[z7,z2,z78,z4,z5,z6]),(0,[z7,z2,z792,z118,z5,z6]),(0,[z7,z224,z2,z85,z118,z5])],[],[(0,[z7,z2,z3,z793,z5,z6]),(0,[z7,z2,z3,z794,z4,z5])],[(0,[z62,z66,z2,z3,z18,z6]),(0,[z7,z66,z2,z5,z6,z346]),(0,[z33,z342,z2,z3,z5,z6])],[(0,[z1,z415,z2,z3,z4,z5])],[(0,[z7,z2,z3,z795,z5,z6]),(0,[z7,z26,z3,z572,z4,z5])],[(0,[z2,z3,z4,z796,z5,z6])],[(0,[z16,z2,z3,z333,z5,z6]),(0,[z7,z66,z2,z3,z6,z484]),(0,[z1,z44,z2,z3,z4,z27]),(0,[z7,z2,z36,z5,z6,z329]),(0,[z7,z2,z3,z797,z5,z6]),(0,[z7,z2,z85,z792,z5,z6]),(0,[z7,z566,z49,z3,z4,z5])],[(0,[z1,z798,z2,z3,z5,z6]),(0,[z1,z2,z3,z99,z40,z5]),(0,[z7,z566,z3,z4,z139,z6]),(0,[z799,z2,z3,z4,z5,z6])],[],[(0,[z7,z3,z4,z5,z6,z74]),(0,[z7,z360,z3,z25,z5,z6])],[(0,[z1,z258,z2,z3,z4,z5]),(0,[z1,z70,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z287,z209]),(0,[z7,z2,z3,z800,z5,z6])],[(0,[z7,z2,z4,z5,z801,z6]),(0,[z71,z7,z36,z3,z6,z60]),(0,[z7,z2,z11,z459,z4,z6]),(0,[z7,z84,z2,z78,z4,z5])],[(0,[z31,z2,z3,z4,z5,z6]),(0,[z71,z15,z7,z66,z3,z6]),(0,[z12,z2,z3,z4,z5,z419]),(0,[z342,z2,z3,z627,z5,z6])],[(0,[z7,z2,z4,z92,z307,z6]),(0,[z7,z2,z3,z4,z5,z802]),(0,[z2,z3,z4,z5,z6,z803]),(0,[z7,z300,z3,z4,z27,z57])],[(0,[z2,z3,z4,z5,z18,z665])],[(0,[z117,z2,z3,z223,z4,z6]),(0,[z148,z90,z2,z3,z4,z5]),(0,[z7,z804,z2,z3,z4,z6])],[(0,[z7,z2,z3,z99,z5,z493])],[(0,[z7,z2,z3,z4,z5,z805]),(0,[z806,z7,z2,z3,z4,z5]),(0,[z7,z66,z2,z807,z3,z5]),(0,[z7,z300,z3,z25,z5,z6])],[(0,[z131,z2,z160,z25,z5,z6]),(0,[z63,z90,z2,z3,z4,z5])],[(0,[z7,z2,z476,z3,z104,z4]),(0,[z2,z3,z25,z5,z732,z6]),(0,[z7,z300,z4,z5,z323,z6])]],
   [[(0,[z7,z2,z3,z808,z5,z6]),(1,[z35,z156,z7,z4,z6]),(0,[z2,z3,z4,z5,z809,z6]),(0,[z7,z66,z2,z3,z6,z715]),(0,[z7,z804,z2,z3,z4,z57])],[(0,[z2,z810,z3,z4,z5,z6])],[(0,[z7,z2,z811,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z61])],[(0,[z7,z2,z812,z3,z4,z5]),(0,[z7,z2,z3,z813,z5,z6]),(0,[z131,z2,z424,z160,z5,z6]),(0,[z7,z2,z3,z814,z5,z6]),(0,[z62,z2,z4,z18,z6,z14]),(0,[z156,z7,z242,z2,z3,z4]),(0,[z7,z2,z3,z815,z5,z6])],[(0,[z7,z2,z3,z47,z456,z6]),(0,[z816,z1,z2,z3,z4,z6]),(0,[z2,z3,z817,z5,z18,z6]),(0,[z818,z2,z3,z4,z5,z6]),(0,[z7,z248,z3,z21,z4,z5])],[(0,[z15,z227,z3,z4,z5,z6]),(0,[z2,z3,z83,z5,z6,z445])],[(0,[z7,z2,z3,z4,z5,z819]),(0,[z71,z7,z98,z3,z4,z27]),(0,[z7,z2,z3,z395,z72,z6])],[(0,[z820,z7,z2,z4,z5,z6]),(0,[z7,z66,z2,z3,z285,z6]),(0,[z1,z3,z4,z5,z6,z55]),(0,[z7,z2,z3,z821,z4,z5]),(0,[z7,z2,z3,z822,z5,z6]),(0,[z823,z7,z2,z3,z5,z6]),(0,[z2,z3,z25,z5,z6,z445]),(0,[z7,z2,z4,z5,z102,z736])],[(0,[z180,z66,z2,z3,z5,z6]),(0,[z7,z66,z2,z3,z6,z428])],[(0,[z7,z2,z3,z4,z824,z6]),(0,[z124,z492,z7,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z18]),(0,[z338,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z285,z6]),(0,[z7,z3,z237,z299,z4,z5]),(0,[z62,z7,z4,z6,z55,z14])],[(0,[z380,z2,z3,z4,z368,z6]),(0,[z1,z2,z3,z4,z5,z256]),(0,[z2,z3,z825,z4,z5,z6]),(0,[z2,z3,z826,z4,z5,z6])],[(0,[z1,z269,z2,z3,z4,z5]),(0,[z7,z2,z3,z827,z5,z6])],[(0,[z1,z2,z4,z5,z6,z287]),(0,[z2,z3,z4,z5,z828,z6])],[(0,[z7,z2,z3,z829,z5,z6]),(0,[z62,z1,z32,z2,z4,z5]),(0,[z7,z2,z3,z289,z40,z5]),(0,[z830,z2,z3,z4,z5,z6])],[(0,[z7,z810,z3,z4,z5,z6]),(0,[z831,z7,z2,z3,z5,z6]),(0,[z7,z2,z235,z429,z3,z6])],[(0,[z35,z7,z4,z622,z5,z6])],[(1,[z397,z131,z2,z4,z6]),(1,[z35,z7,z77,z5,z6]),(0,[z7,z2,z3,z832,z5,z6]),(1,[z7,z173,z501,z5,z6]),(0,[z7,z3,z4,z5,z220,z55]),(0,[z7,z66,z2,z3,z27,z6])],[(0,[z7,z833,z2,z3,z4,z5]),(0,[z153,z7,z2,z42,z3,z6]),(0,[z1,z490,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z18,z19]),(0,[z834,z7,z3,z4,z5,z6])],[(0,[z199,z1,z2,z3,z4,z5]),(0,[z835,z2,z3,z281,z4,z5]),(0,[z2,z3,z99,z328,z40,z5]),(0,[z836,z170,z2,z3,z5,z6])],[(0,[z837,z397,z7,z2,z3,z6]),(0,[z7,z2,z3,z4,z5,z838]),(0,[z7,z839,z2,z3,z4,z6])],[(0,[z7,z2,z840,z4,z5,z6]),(0,[z7,z105,z4,z5,z6,z129])],[(0,[z7,z841,z2,z3,z4,z5]),(0,[z842,z7,z3,z4,z5,z6]),(0,[z7,z66,z3,z128,z110,z6]),(0,[z843,z1,z2,z4,z5,z6]),(0,[z156,z7,z2,z3,z4,z6]),(0,[z7,z501,z21,z4,z5,z6]),(0,[z7,z2,z11,z3,z4,z220])],[(0,[z2,z3,z844,z4,z5,z6])],[(0,[z35,z7,z68,z52,z4,z6]),(0,[z7,z66,z2,z3,z6,z521]),(0,[z2,z3,z4,z5,z6,z845]),(0,[z2,z85,z223,z118,z5,z6])],[(0,[z7,z2,z846,z3,z5,z6]),(1,[z2,z3,z5,z759,z6]),(0,[z7,z173,z2,z501,z5,z6]),(0,[z847,z248,z2,z3,z4,z5]),(0,[z71,z7,z3,z4,z6,z745])],[(0,[z848,z2,z3,z4,z5,z6])],[(0,[z7,z2,z4,z5,z196,z6]),(0,[z7,z849,z3,z4,z5,z6]),(0,[z322,z66,z2,z3,z5,z6]),(0,[z66,z2,z3,z5,z6,z61]),(0,[z850,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z563,z203,z6])],[(0,[z7,z3,z211,z104,z4,z6]),(0,[z7,z2,z3,z4,z139,z6]),(0,[z2,z3,z4,z5,z851,z6]),(0,[z7,z66,z2,z3,z505,z6]),(0,[z852,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z111,z110,z6]),(0,[z1,z2,z3,z213,z5,z6])],[(0,[z355,z2,z3,z5,z18,z6]),(1,[z7,z98,z3,z4,z261]),(0,[z7,z2,z78,z40,z5,z6])],[(0,[z97,z123,z2,z4,z5,z6]),(0,[z7,z98,z2,z429,z3,z5]),(0,[z7,z3,z4,z5,z768,z6])]],
   [[(0,[z2,z179,z3,z4,z5,z6]),(0,[z180,z2,z3,z281,z4,z5]),(0,[z853,z7,z2,z3,z5,z6])],[(0,[z7,z66,z2,z3,z483,z6]),(0,[z7,z2,z854,z4,z5,z6]),(0,[z202,z2,z85,z3,z5,z6])],[(0,[z0,z2,z4,z196,z110,z6]),(0,[z1,z2,z3,z150,z5,z6])],[(0,[z124,z131,z160,z4,z5,z6]),(0,[z7,z2,z3,z855,z5,z6]),(0,[z2,z3,z5,z18,z6,z856]),(0,[z7,z2,z3,z857,z5,z6]),(0,[z2,z3,z858,z4,z5,z6])],[(0,[z7,z2,z3,z859,z6,z19])],[(0,[z7,z2,z3,z5,z6,z786]),(0,[z71,z267,z7,z2,z4,z6]),(0,[z836,z7,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z860,z6]),(0,[z7,z66,z2,z3,z69,z6]),(0,[z7,z66,z3,z5,z279,z6]),(0,[z238,z2,z3,z4,z40,z5])],[(0,[z227,z7,z66,z2,z5,z6]),(0,[z2,z3,z25,z783,z5,z6]),(0,[z2,z3,z4,z861,z18,z6]),(0,[z7,z862,z3,z4,z5,z6])],[(0,[z7,z2,z4,z5,z102,z100]),(0,[z7,z2,z49,z4,z5,z736])],[(0,[z2,z34,z3,z333,z5,z6]),(0,[z7,z2,z3,z4,z5,z863]),(0,[z35,z7,z648,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z864]),(0,[z865,z2,z3,z4,z5,z6])],[(0,[z94,z2,z3,z5,z18,z6]),(0,[z7,z32,z2,z4,z5,z736]),(0,[z7,z89,z2,z3,z4,z496])],[(0,[z2,z3,z67,z25,z18,z6]),(0,[z7,z66,z2,z3,z6,z549])],[(0,[z1,z3,z4,z5,z128,z6]),(0,[z490,z2,z3,z333,z5,z6]),(0,[z9,z7,z3,z5,z6,z598]),(0,[z2,z866,z3,z4,z5,z6])],[(0,[z43,z1,z2,z3,z5,z149]),(0,[z1,z2,z49,z4,z5,z102]),(0,[z199,z7,z66,z2,z3,z6])],[(0,[z97,z218,z3,z4,z5,z6]),(0,[z65,z7,z2,z3,z456,z6]),(0,[z1,z2,z3,z339,z5,z6]),(0,[z342,z532,z2,z3,z5,z6])],[(0,[z7,z360,z85,z118,z5,z6]),(0,[z212,z62,z7,z4,z5,z6])],[(0,[z2,z3,z4,z17,z6,z537]),(0,[z1,z2,z3,z272,z4,z5]),(0,[z7,z300,z2,z3,z4,z27])],[(0,[z7,z32,z2,z25,z5,z73])],[(0,[z7,z242,z105,z2,z4,z5])],[(0,[z7,z66,z369,z2,z3,z6])],[(0,[z35,z7,z242,z52,z4,z5]),(0,[z71,z7,z3,z4,z6,z60]),(0,[z867,z2,z3,z4,z5,z6])],[(0,[z2,z3,z333,z328,z5,z6])],[(0,[z7,z3,z4,z288,z5,z128]),(0,[z1,z2,z3,z25,z5,z169]),(0,[z7,z2,z3,z868,z5,z6]),(0,[z7,z3,z25,z5,z6,z74])],[(0,[z7,z523,z173,z3,z54,z6]),(1,[z7,z566,z32,z4,z5]),(0,[z7,z2,z3,z67,z25,z6])],[],[(0,[z869,z2,z3,z4,z5,z6])],[(0,[z190,z7,z66,z2,z3,z6])],[(0,[z7,z117,z2,z3,z25,z6]),(0,[z7,z2,z3,z870,z5,z6])],[(0,[z71,z3,z4,z18,z6,z60]),(0,[z871,z7,z2,z3,z4,z6]),(0,[z238,z66,z2,z3,z5,z6]),(0,[z2,z872,z3,z4,z5,z6])],[(0,[z7,z2,z3,z873,z5,z6])],[],[(0,[z35,z7,z52,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z874]),(0,[z7,z66,z2,z3,z570,z6]),(0,[z7,z173,z3,z233,z5,z6]),(0,[z7,z2,z3,z59,z5,z6]),(0,[z176,z7,z84,z2,z3,z5]),(0,[z7,z2,z875,z4,z5,z6])],[(0,[z7,z300,z3,z4,z27,z5])],[(0,[z3,z211,z4,z5,z18,z6]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z7,z2,z119,z3,z22,z5])],[(0,[z7,z2,z3,z4,z5,z877]),(0,[z7,z3,z4,z5,z6,z878]),(0,[z7,z66,z300,z3,z5,z6]),(0,[z2,z3,z25,z5,z6,z61]),(0,[z7,z804,z2,z3,z4,z27])],[(0,[z7,z98,z3,z4,z5,z782])],[(0,[z7,z2,z879,z4,z5,z6]),(0,[z62,z7,z458,z2,z4,z6])],[(0,[z7,z2,z880,z3,z5,z6]),(0,[z7,z66,z2,z196,z110,z6]),(0,[z7,z2,z3,z881,z5,z6]),(0,[z7,z2,z3,z882,z4,z6])],[(0,[z7,z2,z3,z25,z27,z57])],[(0,[z97,z2,z3,z328,z5,z6]),(0,[z0,z2,z3,z4,z883,z6]),(0,[z7,z3,z4,z27,z279,z57])],[(0,[z126,z318,z2,z3,z5,z6]),(0,[z7,z98,z121,z3,z4,z5]),(0,[z7,z523,z2,z3,z272,z4]),(0,[z7,z44,z3,z4,z45,z6])],[(0,[z15,z573,z3,z4,z5,z6]),(0,[z7,z2,z3,z884,z5,z6]),(0,[z7,z2,z3,z5,z6,z885]),(0,[z7,z886,z2,z3,z5,z6]),(0,[z7,z26,z3,z86,z4,z5]),(0,[z7,z2,z3,z887,z4,z6])],[(0,[z190,z153,z7,z2,z3,z6]),(0,[z7,z398,z2,z3,z4,z5]),(0,[z888,z2,z3,z4,z5,z6])],[],[(0,[z124,z131,z3,z4,z5,z6]),(0,[z1,z360,z3,z4,z5,z6]),(0,[z2,z3,z99,z40,z5,z18]),(0,[z7,z66,z889,z2,z3,z5])],[(0,[z97,z2,z3,z260,z5,z6]),(0,[z123,z7,z94,z2,z5,z6]),(0,[z12,z66,z2,z3,z5,z18]),(0,[z35,z71,z62,z7,z4,z6])],[(0,[z7,z2,z890,z4,z5,z6]),(0,[z62,z1,z66,z2,z3,z6]),(0,[z2,z3,z39,z5,z18,z6])],[(0,[z891,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z435,z17,z6]),(0,[z7,z24,z3,z77,z5,z6]),(0,[z892,z2,z3,z4,z5,z6])],[(0,[z893,z7,z2,z4,z5,z6]),(0,[z1,z115,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z894,z6]),(0,[z7,z2,z3,z25,z606,z6])],[(0,[z7,z355,z2,z42,z3,z6]),(0,[z7,z2,z895,z3,z5,z6]),(0,[z1,z2,z896,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z447]),(0,[z7,z897,z2,z4,z5,z6])],[(0,[z173,z3,z264,z54,z5,z6]),(0,[z342,z2,z85,z3,z5,z6])],[(0,[z7,z66,z2,z11,z3,z6]),(0,[z2,z3,z4,z139,z6,z445])],[(0,[z898,z7,z3,z4,z5,z6]),(1,[z7,z66,z2,z3,z288]),(0,[z7,z2,z4,z92,z6,z431]),(0,[z7,z98,z3,z4,z261,z5]),(0,[z7,z2,z4,z5,z736,z73])],[(0,[z899,z7,z2,z3,z5,z6]),(0,[z35,z7,z242,z3,z4,z5])],[(1,[z810,z3,z4,z5,z6]),(0,[z322,z2,z11,z3,z4,z6])],[(0,[z7,z2,z3,z4,z5,z900]),(0,[z123,z7,z4,z5,z128,z6])],[(0,[z7,z2,z3,z901,z5,z6]),(0,[z902,z2,z3,z4,z5,z6]),(0,[z7,z2,z903,z3,z5,z6])],[(0,[z7,z904,z2,z3,z4,z5]),(0,[z2,z3,z51,z77,z5,z6])],[(0,[z227,z7,z2,z4,z5,z6]),(0,[z9,z7,z523,z2,z3,z6]),(0,[z905,z2,z3,z4,z5,z6]),(0,[z418,z2,z3,z386,z5,z6])],[(0,[z7,z2,z25,z5,z196,z6]),(0,[z1,z2,z3,z4,z40,z5]),(0,[z906,z2,z3,z4,z5,z6])],[(0,[z7,z2,z501,z25,z5,z6]),(0,[z2,z3,z4,z5,z907,z6]),(0,[z7,z2,z3,z4,z908,z6])],[(0,[z1,z248,z2,z3,z4,z5]),(0,[z1,z90,z2,z3,z25,z5])],[(0,[z7,z360,z3,z457,z4,z6]),(0,[z909,z7,z2,z3,z4,z6])]],
   [[(0,[z7,z2,z910,z4,z5,z6]),(0,[z7,z32,z2,z188,z4,z5])],[(0,[z7,z2,z3,z5,z6,z856]),(0,[z7,z2,z3,z911,z5,z6]),(0,[z912,z7,z3,z4,z5,z6]),(0,[z7,z2,z501,z411,z4,z6]),(0,[z7,z66,z2,z114,z3,z6]),(0,[z913,z2,z3,z4,z5,z6])],[(0,[z124,z7,z66,z3,z5,z6]),(0,[z201,z7,z242,z2,z3,z5]),(0,[z382,z2,z3,z395,z4,z6])],[(0,[z7,z914,z2,z3,z4,z6]),(0,[z2,z3,z134,z5,z6,z19]),(0,[z7,z3,z915,z4,z5,z6])],[(0,[z7,z2,z3,z916,z5,z6])],[(0,[z7,z2,z3,z4,z261,z6]),(0,[z63,z3,z4,z5,z279,z6])],[(0,[z227,z7,z164,z2,z4,z5]),(0,[z7,z26,z2,z3,z4,z261]),(0,[z917,z7,z3,z4,z5,z6])],[(0,[z7,z2,z3,z104,z918,z6]),(0,[z7,z66,z2,z3,z627,z6]),(0,[z7,z2,z4,z92,z5,z220])],[(0,[z7,z89,z56,z2,z3,z6])],[(0,[z124,z7,z476,z3,z4,z5]),(0,[z919,z7,z2,z3,z5,z6]),(1,[z1,z477,z3,z4,z5]),(0,[z7,z2,z3,z4,z27,z368])],[(0,[z7,z2,z3,z920,z5,z6]),(0,[z7,z921,z2,z3,z4,z6]),(0,[z922,z2,z3,z4,z18,z6]),(0,[z66,z76,z2,z3,z18,z6]),(0,[z7,z98,z183,z2,z4,z5])],[(0,[z7,z66,z354,z2,z3,z6]),(0,[z923,z7,z2,z3,z5,z6]),(0,[z7,z32,z2,z395,z4,z73])],[(0,[z1,z2,z3,z4,z5,z58]),(0,[z1,z7,z477,z3,z4,z5]),(0,[z2,z4,z5,z18,z6,z287])],[(0,[z7,z3,z4,z5,z279,z6]),(0,[z382,z2,z3,z72,z5,z6])],[(0,[z7,z2,z4,z5,z6,z924]),(0,[z1,z2,z235,z3,z4,z6]),(0,[z71,z267,z7,z3,z4,z6]),(0,[z7,z3,z4,z5,z6,z925])],[(0,[z7,z2,z3,z792,z5,z6])],[(0,[z7,z2,z3,z134,z456,z6]),(0,[z123,z7,z66,z2,z3,z6]),(0,[z7,z2,z53,z4,z5,z6])],[(0,[z7,z2,z3,z25,z456,z6]),(0,[z0,z2,z3,z25,z110,z6])],[(0,[z7,z66,z474,z2,z3,z5]),(0,[z7,z3,z4,z5,z6,z926]),(0,[z1,z66,z2,z3,z5,z6]),(0,[z1,z2,z429,z3,z5,z6]),(0,[z1,z26,z2,z3,z25,z5])],[(0,[z7,z2,z3,z927,z5,z6]),(0,[z1,z2,z49,z3,z25,z5]),(0,[z35,z7,z3,z77,z5,z6]),(0,[z7,z3,z21,z928,z5,z6]),(0,[z7,z84,z2,z78,z3,z5])],[(0,[z7,z2,z3,z260,z5,z6]),(0,[z7,z2,z4,z288,z5,z196]),(0,[z929,z2,z3,z4,z5,z6]),(0,[z7,z930,z2,z4,z5,z6]),(0,[z7,z66,z2,z3,z662,z6])],[(0,[z1,z32,z2,z3,z25,z5]),(0,[z7,z56,z2,z3,z27,z6])],[(0,[z1,z2,z137,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z614]),(0,[z7,z32,z2,z72,z5,z73]),(1,[z7,z2,z3,z5,z931])],[(0,[z7,z2,z932,z4,z5,z6]),(0,[z7,z933,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z149]),(0,[z12,z170,z2,z3,z4,z5])],[(0,[z7,z2,z3,z934,z5,z6]),(0,[z1,z98,z3,z4,z5,z46]),(0,[z1,z26,z3,z4,z5,z106]),(0,[z7,z2,z3,z4,z935,z6]),(0,[z7,z2,z3,z4,z936,z6]),(0,[z7,z70,z2,z3,z4,z27])],[(0,[z3,z237,z223,z4,z5,z6])],[(0,[z937,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z938,z4,z6]),(0,[z7,z2,z3,z4,z939,z6]),(0,[z2,z3,z4,z5,z940,z6]),(0,[z941,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z942,z6])],[(0,[z15,z355,z2,z3,z5,z6]),(0,[z35,z7,z77,z52,z5,z6])],[(0,[z97,z2,z3,z4,z288,z5]),(0,[z2,z3,z5,z6,z419,z19])],[(0,[z2,z3,z223,z4,z5,z6]),(0,[z97,z7,z477,z3,z5,z6]),(0,[z7,z44,z330,z3,z4,z6]),(0,[z202,z360,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z346]),(0,[z382,z66,z2,z3,z5,z6])],[(0,[z7,z2,z424,z3,z5,z6]),(0,[z342,z2,z3,z134,z5,z6]),(0,[z7,z2,z3,z943,z5,z6]),(0,[z1,z98,z2,z3,z4,z5])],[(0,[z7,z2,z3,z944,z4,z5])]],
   [[(0,[z35,z1,z32,z2,z4,z5]),(0,[z945,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z946,z5,z6]),(0,[z7,z2,z3,z4,z6,z947]),(0,[z7,z2,z11,z4,z92,z6])],[(0,[z7,z2,z3,z68,z948,z6]),(0,[z71,z7,z66,z374,z3,z6]),(0,[z7,z2,z3,z949,z4,z5]),(0,[z7,z2,z3,z5,z6,z950]),(0,[z7,z778,z3,z25,z5,z6]),(0,[z7,z779,z3,z25,z5,z6])],[(0,[z7,z2,z3,z4,z951,z6]),(0,[z7,z32,z2,z4,z139,z5]),(0,[z7,z2,z952,z3,z5,z6])],[(0,[z953,z2,z3,z4,z5,z6]),(0,[z954,z2,z3,z4,z5,z6])],[(1,[z1,z2,z78,z4,z5])],[(0,[z2,z3,z4,z5,z6,z955])],[(0,[z2,z3,z5,z18,z6,z19]),(0,[z351,z98,z2,z3,z4,z5]),(0,[z7,z2,z114,z95,z5,z6])],[(0,[z397,z7,z398,z2,z3,z4]),(0,[z1,z2,z3,z457,z4,z6]),(0,[z7,z2,z3,z22,z5,z6]),(0,[z7,z2,z3,z4,z956,z6]),(0,[z7,z2,z119,z3,z25,z5])],[(0,[z1,z126,z2,z3,z5,z149]),(1,[z1,z66,z2,z3,z27]),(0,[z7,z66,z2,z3,z246,z6])],[(0,[z7,z2,z3,z4,z5,z957]),(0,[z12,z2,z3,z333,z5,z18]),(0,[z9,z342,z2,z3,z5,z6])],[(0,[z7,z958,z2,z3,z5,z6]),(0,[z126,z2,z3,z134,z5,z6]),(0,[z392,z66,z2,z3,z17,z6]),(0,[z1,z2,z3,z281,z4,z5]),(0,[z7,z56,z3,z5,z279,z6])],[(0,[z7,z2,z959,z3,z4,z6]),(0,[z1,z7,z66,z2,z3,z27]),(0,[z7,z66,z98,z2,z3,z27]),(0,[z7,z360,z2,z85,z5,z6]),(0,[z7,z85,z237,z118,z5,z6]),(0,[z2,z960,z3,z4,z5,z6]),(0,[z961,z2,z3,z25,z5,z6])],[(0,[z7,z2,z3,z962,z4,z5]),(0,[z66,z2,z3,z5,z6,z209]),(0,[z7,z66,z2,z3,z669,z6])],[(0,[z7,z2,z3,z4,z203,z6])],[(0,[z300,z3,z4,z5,z18,z6]),(0,[z963,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z964])],[(0,[z66,z2,z11,z3,z18,z6]),(0,[z7,z2,z3,z965,z5,z6]),(0,[z7,z84,z2,z3,z5,z149])],[(0,[z2,z34,z4,z5,z6,z301]),(0,[z2,z3,z13,z5,z18,z6]),(0,[z7,z70,z89,z2,z4,z6])],[(0,[z7,z2,z3,z966,z4,z6]),(0,[z7,z300,z89,z3,z4,z6])],[(0,[z1,z66,z2,z3,z5,z512]),(0,[z2,z3,z4,z5,z6,z967]),(1,[z71,z267,z7,z4,z6])],[(0,[z7,z2,z3,z67,z39,z6]),(1,[z7,z70,z2,z4,z27])],[(0,[z7,z224,z2,z3,z25,z5])],[(0,[z968,z2,z3,z4,z5,z162]),(0,[z7,z566,z4,z5,z102,z6])],[(0,[z62,z7,z2,z3,z435,z6]),(0,[z7,z66,z969,z3,z5,z6])],[(0,[z7,z2,z3,z970,z5,z6]),(0,[z7,z248,z173,z2,z3,z5]),(0,[z7,z2,z3,z299,z457,z4])],[(0,[z97,z7,z2,z78,z5,z6]),(0,[z7,z258,z66,z2,z3,z5]),(0,[z31,z2,z3,z25,z5,z6])],[(1,[z7,z2,z4,z6,z971]),(0,[z7,z2,z11,z4,z6,z971])],[(0,[z2,z3,z260,z5,z18,z6]),(0,[z1,z32,z2,z345,z4,z5]),(0,[z2,z3,z972,z5,z18,z6]),(0,[z366,z183,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z6,z971]),(0,[z7,z66,z2,z5,z973,z6])],[(0,[z10,z2,z3,z260,z17,z6]),(0,[z2,z3,z747,z5,z18,z6]),(0,[z302,z44,z2,z3,z4,z6]),(0,[z974,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z597,z6]),(0,[z7,z90,z70,z2,z4,z5])],[(0,[z975,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z976,z6]),(0,[z7,z2,z3,z977,z5,z6]),(0,[z2,z978,z179,z3,z5,z6])],[(0,[z7,z2,z3,z5,z6,z979]),(0,[z7,z2,z3,z4,z980,z5])],[(0,[z7,z2,z3,z981,z5,z6]),(0,[z1,z2,z3,z4,z5,z604])],[(0,[z71,z0,z15,z3,z4,z6]),(0,[z7,z566,z3,z4,z5,z6]),(0,[z156,z7,z2,z3,z77,z6]),(0,[z7,z982,z3,z4,z5,z6]),(0,[z7,z532,z3,z444,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z74,z149]),(0,[z7,z2,z3,z154,z261,z6])],[(0,[z7,z2,z3,z4,z5,z782])],[(0,[z7,z2,z3,z4,z288,z5]),(0,[z7,z2,z3,z983,z5,z6]),(0,[z7,z66,z2,z3,z281,z5]),(0,[z202,z66,z2,z3,z5,z6])],[(0,[z1,z697,z2,z3,z4,z5]),(0,[z984,z2,z3,z4,z5,z6])],[(0,[z397,z492,z7,z2,z3,z6]),(0,[z7,z2,z3,z4,z861,z6]),(0,[z7,z2,z4,z5,z6,z985])],[(0,[z1,z2,z3,z246,z4,z149])],[(0,[z7,z2,z3,z13,z5,z6]),(1,[z62,z7,z2,z4,z220])],[(0,[z1,z503,z2,z3,z4,z5]),(0,[z7,z2,z3,z112,z5,z6]),(0,[z7,z66,z686,z2,z3,z6]),(0,[z986,z2,z3,z25,z5,z6])],[(0,[z1,z2,z3,z4,z5,z419]),(0,[z7,z987,z2,z3,z5,z6]),(0,[z7,z3,z21,z5,z6,z200]),(0,[z62,z7,z2,z4,z6,z971]),(0,[z322,z2,z4,z92,z5,z6]),(0,[z212,z7,z11,z3,z4,z6])],[(0,[z97,z451,z2,z3,z5,z6]),(0,[z2,z519,z3,z333,z5,z6]),(0,[z7,z3,z4,z5,z6,z988])],[(0,[z124,z7,z424,z3,z5,z6]),(0,[z212,z1,z3,z4,z5,z6]),(0,[z2,z3,z989,z4,z5,z6])],[(0,[z7,z2,z990,z4,z5,z6]),(0,[z2,z3,z234,z5,z18,z6]),(0,[z2,z3,z4,z5,z6,z991]),(0,[z2,z3,z992,z4,z5,z6])],[(0,[z7,z476,z3,z211,z4,z5]),(0,[z7,z2,z85,z648,z5,z6])],[(0,[z7,z2,z3,z993,z4,z6]),(0,[z7,z66,z526,z2,z3,z6]),(0,[z79,z7,z66,z2,z3,z6]),(0,[z1,z2,z3,z333,z5,z6]),(0,[z728,z2,z3,z4,z5,z6]),(0,[z71,z7,z374,z3,z4,z6])],[(0,[z302,z2,z3,z4,z5,z162]),(0,[z7,z2,z3,z5,z994,z6]),(0,[z7,z3,z25,z5,z279,z6])],[(0,[z7,z2,z3,z4,z6,z995]),(0,[z7,z44,z2,z3,z4,z162]),(0,[z996,z2,z3,z4,z5,z6])],[(0,[z7,z66,z3,z5,z6,z250])],[(0,[z7,z997,z3,z4,z5,z6])],[(0,[z7,z2,z3,z998,z5,z6])],[(0,[z2,z3,z134,z111,z5,z6]),(0,[z7,z3,z4,z5,z999,z6]),(0,[z7,z66,z2,z3,z272,z5]),(0,[z7,z2,z3,z4,z1000,z6]),(0,[z7,z26,z2,z429,z3,z5]),(0,[z259,z2,z4,z5,z6,z346])],[(0,[z7,z2,z3,z817,z5,z6]),(0,[z1,z2,z3,z4,z5,z621]),(0,[z212,z322,z3,z4,z5,z6])],[(0,[z1,z2,z501,z4,z5,z6]),(0,[z2,z3,z4,z5,z759,z6]),(0,[z35,z7,z66,z52,z5,z6])],[(0,[z7,z173,z53,z54,z5,z6]),(0,[z7,z1001,z3,z4,z5,z6])],[(0,[z1,z2,z1002,z3,z4,z6]),(0,[z1,z32,z2,z146,z4,z5]),(0,[z202,z2,z3,z457,z4,z6])],[(0,[z131,z2,z3,z333,z5,z6])],[(0,[z7,z66,z2,z3,z6,z688]),(0,[z2,z3,z4,z27,z18,z57]),(0,[z7,z2,z3,z281,z68,z4]),(0,[z7,z2,z11,z406,z4,z6]),(0,[z1003,z2,z3,z4,z5,z6]),(0,[z7,z66,z532,z2,z3,z6])],[(0,[z124,z3,z4,z5,z18,z6])],[(0,[z7,z2,z1004,z4,z5,z6]),(0,[z7,z2,z3,z918,z5,z6]),(0,[z7,z66,z2,z3,z690,z6]),(0,[z2,z3,z25,z5,z942,z6])],[(0,[z7,z1005,z3,z4,z5,z6]),(0,[z1,z3,z738,z4,z5,z6]),(0,[z7,z2,z3,z25,z139,z6])],[(0,[z148,z2,z3,z4,z5,z6]),(0,[z126,z2,z3,z725,z5,z6])],[(0,[z7,z3,z4,z261,z106,z6]),(0,[z7,z2,z25,z5,z6,z346])],[(0,[z7,z2,z137,z42,z4,z6]),(0,[z397,z7,z2,z424,z3,z6]),(0,[z2,z3,z4,z5,z1006,z6])]],
   [[(0,[z63,z2,z3,z4,z5,z6]),(0,[z71,z7,z2,z3,z435,z6]),(0,[z7,z2,z3,z4,z1007,z6])],[(0,[z2,z3,z4,z725,z5,z6]),(0,[z7,z2,z3,z1008,z4,z6])],[(0,[z490,z398,z2,z3,z4,z5]),(0,[z1,z2,z3,z394,z5,z6])],[(0,[z66,z2,z34,z3,z17,z6]),(0,[z156,z1,z2,z3,z4,z6]),(0,[z26,z3,z4,z5,z106,z18]),(0,[z7,z66,z248,z2,z3,z5]),(0,[z259,z2,z3,z4,z203,z6])],[(0,[z15,z138,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z1009,z5]),(0,[z0,z123,z2,z3,z4,z6]),(0,[z7,z1010,z2,z3,z4,z5]),(0,[z7,z3,z4,z45,z5,z162]),(0,[z7,z2,z49,z364,z4,z5]),(0,[z2,z3,z246,z4,z6,z419])],[(0,[z190,z16,z2,z3,z4,z6]),(0,[z1011,z7,z2,z4,z5,z6]),(0,[z7,z117,z360,z3,z4,z6]),(0,[z259,z84,z2,z3,z5,z149])],[(0,[z7,z66,z2,z3,z426,z6]),(0,[z1012,z2,z3,z4,z5,z6]),(0,[z9,z7,z3,z928,z5,z6]),(0,[z7,z2,z3,z1013,z5,z6]),(0,[z7,z566,z32,z2,z4,z5])],[(0,[z180,z242,z2,z3,z4,z5]),(0,[z7,z509,z3,z21,z5,z6]),(1,[z7,z300,z3,z4,z27])],[(0,[z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z11,z510,z4,z6]),(0,[z7,z4,z5,z6,z346,z74])],[(0,[z7,z2,z3,z1014,z4,z5]),(0,[z218,z3,z134,z4,z5,z6]),(0,[z7,z2,z3,z1015,z5,z6]),(0,[z7,z66,z2,z5,z6,z287])],[(0,[z492,z2,z3,z5,z18,z6]),(0,[z7,z1016,z2,z3,z4,z5]),(0,[z1,z2,z3,z77,z5,z6]),(0,[z7,z1017,z3,z4,z5,z6])],[(0,[z7,z66,z2,z436,z3,z6]),(0,[z7,z2,z36,z3,z5,z162])],[(0,[z7,z66,z2,z42,z3,z6]),(0,[z1,z2,z3,z4,z5,z470]),(0,[z1,z2,z3,z4,z326,z5]),(0,[z7,z2,z3,z411,z25,z6]),(0,[z7,z2,z3,z4,z1018,z5])],[(0,[z218,z7,z4,z5,z196,z6]),(0,[z7,z1019,z2,z3,z4,z5])],[(0,[z7,z1020,z2,z3,z4,z6]),(0,[z7,z2,z3,z1021,z4,z6]),(0,[z987,z2,z3,z5,z18,z6]),(0,[z35,z180,z2,z4,z5,z6]),(0,[z180,z105,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z1022,z6])],[(0,[z2,z3,z154,z5,z6,z209]),(0,[z7,z2,z3,z1023,z5,z6]),(0,[z32,z2,z4,z5,z445,z73])],[(0,[z7,z66,z2,z3,z288,z110]),(0,[z1,z2,z85,z3,z40,z5]),(0,[z1,z602,z2,z3,z4,z5]),(0,[z7,z3,z1024,z4,z5,z6]),(0,[z7,z477,z3,z99,z4,z5])],[(0,[z7,z2,z3,z5,z6,z1025]),(0,[z7,z178,z2,z3,z25,z5])],[(0,[z7,z2,z3,z4,z1026,z6]),(0,[z7,z2,z1027,z25,z5,z6])],[(0,[z7,z105,z420,z4,z5,z6]),(0,[z7,z44,z3,z96,z4,z6])],[(0,[z2,z3,z22,z5,z18,z6]),(0,[z71,z7,z3,z25,z6,z60]),(0,[z342,z66,z2,z3,z5,z6])],[(0,[z2,z3,z1028,z4,z5,z6]),(0,[z7,z66,z2,z3,z1029,z6])],[(0,[z1,z56,z2,z3,z5,z6]),(0,[z7,z1030,z2,z3,z5,z6]),(0,[z7,z224,z2,z146,z4,z5]),(0,[z2,z3,z770,z39,z5,z6])],[(0,[z1,z2,z3,z4,z5,z596]),(0,[z2,z3,z4,z17,z6,z155]),(0,[z2,z3,z5,z18,z6,z1031]),(0,[z278,z7,z374,z3,z5,z6]),(0,[z2,z3,z67,z4,z386,z6])],[(0,[z12,z7,z2,z3,z5,z19]),(0,[z7,z2,z1032,z4,z5,z6]),(0,[z7,z26,z3,z4,z5,z782])],[(0,[z869,z2,z3,z25,z5,z6]),(0,[z33,z7,z370,z2,z3,z5]),(0,[z7,z477,z3,z246,z4,z6])],[(0,[z7,z2,z3,z4,z5,z1033]),(0,[z1,z2,z3,z299,z4,z5]),(0,[z3,z237,z4,z5,z18,z6]),(0,[z1034,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z255,z3,z6])],[(0,[z7,z2,z1035,z4,z5,z6]),(0,[z7,z2,z3,z4,z1036,z6]),(0,[z7,z2,z3,z4,z5,z1037]),(0,[z2,z3,z111,z5,z18,z6]),(0,[z2,z3,z1038,z4,z5,z6]),(0,[z7,z2,z3,z4,z1039,z6]),(0,[z7,z117,z2,z3,z4,z6]),(0,[z7,z2,z3,z1040,z5,z6]),(0,[z7,z2,z3,z1041,z5,z6]),(0,[z7,z66,z2,z5,z323,z6])],[(0,[z238,z26,z2,z3,z4,z5]),(0,[z7,z84,z2,z5,z346,z149])],[(0,[z366,z2,z4,z5,z6,z287]),(0,[z238,z2,z49,z3,z4,z5]),(0,[z7,z3,z1042,z4,z5,z6])],[(0,[z2,z3,z4,z5,z18,z6]),(1,[z190,z15,z3,z4,z6])],[(0,[z180,z2,z3,z68,z4,z6]),(0,[z2,z1043,z3,z4,z5,z6]),(0,[z2,z3,z1044,z4,z5,z6]),(0,[z238,z32,z2,z3,z4,z5])]],
   [[],[(0,[z108,z404,z3,z4,z5,z6]),(0,[z259,z477,z3,z4,z5,z6])],[(0,[z108,z66,z16,z3,z5,z6]),(0,[z7,z3,z4,z5,z6,z1045])],[(0,[z837,z7,z2,z3,z5,z6]),(0,[z1,z2,z78,z4,z5,z6]),(0,[z7,z666,z98,z3,z4,z5]),(0,[z2,z3,z1046,z150,z5,z6])],[(0,[z7,z2,z3,z4,z6,z1047]),(0,[z71,z1,z2,z3,z4,z27])],[],[(0,[z62,z1,z2,z4,z6,z14])],[(0,[z7,z2,z3,z4,z5,z748]),(0,[z2,z3,z272,z4,z5,z18]),(0,[z1020,z2,z3,z4,z18,z6]),(0,[z7,z2,z3,z22,z5,z220]),(0,[z7,z2,z3,z395,z870,z6]),(0,[z7,z391,z66,z2,z3,z6]),(0,[z7,z66,z2,z3,z150,z6])],[(0,[z218,z7,z66,z3,z5,z6]),(0,[z1048,z7,z2,z3,z5,z6]),(0,[z799,z66,z2,z3,z5,z6])],[],[(0,[z153,z7,z2,z137,z5,z6]),(0,[z7,z2,z3,z1049,z5,z6]),(0,[z2,z3,z4,z951,z18,z6]),(0,[z2,z3,z394,z5,z6,z61])],[(0,[z7,z2,z3,z1050,z5,z6])],[(0,[z7,z1051,z3,z4,z5,z6]),(0,[z2,z3,z59,z5,z18,z6])],[(0,[z1,z3,z4,z5,z6,z74]),(0,[z1052,z2,z3,z4,z5,z6]),(0,[z31,z66,z2,z3,z5,z6]),(0,[z1053,z2,z3,z25,z5,z6])],[(0,[z7,z2,z3,z4,z120,z5]),(0,[z1054,z7,z3,z4,z5,z6]),(0,[z7,z2,z3,z111,z288,z5])],[(0,[z10,z2,z3,z4,z17,z6]),(0,[z7,z2,z3,z4,z5,z1055]),(0,[z7,z2,z3,z4,z5,z1056])],[(0,[z7,z2,z42,z3,z1057,z6]),(0,[z324,z97,z2,z3,z5,z6]),(0,[z7,z3,z237,z4,z5,z6]),(0,[z7,z2,z85,z147,z5,z6]),(0,[z62,z322,z2,z4,z6,z14]),(0,[z7,z66,z477,z3,z5,z6])],[(0,[z7,z98,z183,z4,z5,z6])],[(0,[z2,z34,z424,z3,z5,z6]),(0,[z7,z66,z774,z2,z5,z6])],[(0,[z7,z1058,z3,z4,z5,z6]),(0,[z35,z7,z281,z52,z4,z5]),(0,[z62,z2,z4,z6,z344,z14])],[(0,[z124,z7,z3,z4,z5,z6]),(0,[z131,z66,z2,z3,z17,z6]),(0,[z7,z3,z4,z5,z6,z1059])],[],[(0,[z1,z98,z173,z3,z4,z5]),(0,[z1,z2,z11,z3,z4,z27]),(0,[z2,z3,z25,z5,z759,z6]),(0,[z7,z66,z2,z3,z116,z6])],[(0,[z66,z2,z3,z5,z18,z6]),(0,[z2,z3,z299,z4,z5,z18]),(0,[z2,z3,z1060,z5,z18,z6]),(0,[z7,z3,z4,z5,z6,z250]),(0,[z2,z3,z744,z4,z5,z6]),(0,[z7,z178,z2,z3,z59,z5])],[(0,[z1061,z2,z3,z4,z5,z6]),(0,[z416,z7,z117,z2,z3,z6])],[],[(0,[z7,z2,z3,z859,z5,z6])],[(0,[z227,z7,z2,z25,z5,z6]),(0,[z71,z7,z616,z3,z4,z6])],[(0,[z1062,z7,z2,z3,z4,z6])],[(0,[z397,z7,z66,z2,z3,z6]),(0,[z7,z945,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z222]),(0,[z7,z2,z3,z1063,z5,z6]),(0,[z2,z3,z4,z5,z18,z748]),(0,[z1064,z2,z3,z4,z5,z6]),(0,[z1065,z2,z3,z4,z5,z6]),(0,[z7,z2,z83,z5,z102,z6])],[(0,[z7,z173,z136,z3,z5,z6]),(0,[z259,z2,z3,z4,z5,z6]),(0,[z1,z90,z2,z3,z4,z5]),(0,[z1,z66,z2,z3,z5,z18]),(0,[z396,z1,z2,z3,z4,z5])],[(0,[z397,z131,z2,z3,z4,z6])]],
   [[],[(0,[z2,z3,z395,z4,z18,z6]),(0,[z7,z2,z3,z4,z5,z1066]),(0,[z7,z2,z3,z72,z139,z6])],[(0,[z7,z2,z1067,z4,z5,z6]),(0,[z2,z3,z4,z5,z1068,z6]),(0,[z7,z373,z66,z2,z3,z6]),(0,[z7,z2,z3,z395,z25,z6])],[(0,[z153,z7,z2,z3,z5,z6]),(0,[z7,z1069,z3,z4,z5,z6]),(0,[z7,z1070,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z4,z288]),(0,[z7,z2,z4,z5,z102,z433]),(0,[z7,z2,z3,z154,z5,z6])],[(0,[z15,z810,z3,z4,z5,z6]),(0,[z7,z3,z13,z5,z6,z55]),(0,[z7,z2,z3,z40,z5,z352])],[(0,[z7,z2,z3,z1071,z5,z6]),(0,[z7,z2,z3,z25,z261,z6]),(0,[z1072,z2,z3,z4,z5,z6])],[(0,[z98,z3,z4,z5,z18,z46]),(0,[z1073,z3,z4,z5,z18,z6]),(0,[z7,z1074,z2,z3,z4,z6]),(0,[z7,z173,z3,z502,z5,z6]),(0,[z2,z3,z4,z5,z6,z1075])],[(0,[z1076,z7,z2,z3,z4,z6]),(0,[z7,z3,z4,z5,z6,z1077]),(0,[z7,z2,z4,z5,z102,z349]),(0,[z7,z78,z4,z5,z6,z74])],[(0,[z7,z66,z2,z3,z6,z144])],[(0,[z1,z98,z404,z3,z4,z5]),(0,[z1,z2,z3,z4,z589,z5]),(0,[z1,z66,z2,z3,z27,z6]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1079,z5,z6])],[],[(0,[z0,z123,z2,z4,z110,z6]),(0,[z7,z66,z2,z78,z5,z6]),(0,[z7,z84,z477,z3,z5,z6])],[(0,[z15,z137,z138,z4,z5,z6]),(0,[z71,z7,z2,z3,z213,z6]),(0,[z1080,z2,z3,z234,z5,z6]),(0,[z7,z224,z2,z85,z5,z6]),(0,[z7,z2,z3,z5,z931,z149])],[(0,[z131,z2,z270,z4,z5,z6]),(0,[z7,z248,z173,z3,z5,z6])],[(0,[z1,z2,z3,z1081,z4,z6]),(0,[z912,z1,z3,z4,z5,z6]),(0,[z1082,z242,z2,z3,z4,z5]),(0,[z7,z1083,z2,z4,z5,z6])],[(0,[z124,z131,z7,z4,z5,z6]),(0,[z7,z1084,z2,z3,z4,z6]),(0,[z65,z7,z360,z3,z5,z6]),(0,[z7,z566,z32,z3,z4,z5]),(0,[z7,z89,z1085,z2,z3,z6])],[(0,[z7,z66,z500,z2,z3,z6]),(0,[z7,z2,z53,z25,z5,z6]),(0,[z7,z2,z3,z99,z685,z5]),(0,[z7,z1086,z3,z4,z5,z6]),(0,[z2,z3,z4,z1018,z386,z5])],[(0,[z2,z3,z333,z5,z6,z19]),(0,[z1087,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z139,z6])],[(0,[z1,z26,z2,z3,z4,z5]),(0,[z7,z2,z3,z5,z6,z1088]),(0,[z1089,z2,z3,z4,z5,z6]),(0,[z7,z1090,z2,z3,z4,z6]),(0,[z7,z1091,z2,z3,z4,z6]),(0,[z1092,z2,z3,z25,z5,z6]),(0,[z63,z300,z3,z4,z5,z6]),(0,[z70,z2,z4,z5,z6,z61])],[(0,[z7,z2,z1093,z4,z5,z6]),(0,[z1,z2,z4,z5,z196,z6]),(0,[z1,z2,z49,z3,z4,z5]),(0,[z1,z66,z26,z2,z3,z5]),(0,[z7,z2,z3,z1094,z5,z6]),(0,[z30,z173,z3,z54,z5,z6])],[(0,[z7,z2,z3,z111,z5,z6]),(0,[z816,z7,z2,z3,z4,z6]),(0,[z7,z2,z53,z411,z4,z6])],[(0,[z1095,z7,z2,z3,z5,z6]),(0,[z1,z32,z2,z3,z4,z5]),(0,[z3,z4,z5,z18,z6,z55]),(0,[z7,z2,z3,z5,z6,z1031])],[(0,[z131,z667,z2,z4,z5,z6]),(0,[z7,z1096,z2,z3,z4,z6]),(0,[z1,z2,z611,z3,z4,z5]),(0,[z1097,z156,z7,z2,z3,z6]),(0,[z7,z2,z3,z4,z5,z1098])],[(0,[z66,z2,z3,z17,z110,z6]),(0,[z1,z2,z3,z83,z5,z6]),(0,[z1,z2,z3,z25,z5,z149]),(0,[z248,z2,z3,z4,z5,z18])],[(0,[z2,z137,z4,z5,z18,z6]),(0,[z124,z34,z3,z4,z5,z6]),(0,[z723,z2,z3,z4,z5,z6]),(0,[z62,z7,z66,z2,z11,z6])],[(0,[z7,z2,z3,z1099,z5,z6]),(0,[z62,z7,z32,z2,z4,z27])],[(0,[z0,z218,z3,z4,z110,z6])],[(0,[z7,z2,z3,z1100,z5,z6]),(0,[z1,z1101,z2,z3,z5,z6]),(0,[z7,z360,z85,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z244]),(0,[z351,z2,z49,z3,z4,z5])],[],[(0,[z175,z1,z2,z3,z4,z5]),(0,[z2,z3,z83,z5,z18,z6]),(0,[z2,z3,z223,z25,z5,z6]),(0,[z351,z32,z2,z3,z4,z5]),(0,[z7,z66,z89,z2,z3,z6]),(0,[z1102,z2,z3,z4,z5,z6])],[(0,[z354,z2,z3,z4,z5,z18]),(0,[z7,z224,z360,z3,z4,z5]),(0,[z382,z2,z49,z3,z4,z5]),(0,[z7,z3,z4,z5,z6,z1103])],[(0,[z7,z44,z3,z4,z6,z745])]],
   [[(0,[z9,z7,z3,z21,z5,z6]),(0,[z382,z32,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1104]),(0,[z7,z2,z235,z3,z154,z6])],[(0,[z7,z3,z4,z45,z6,z521]),(0,[z523,z2,z3,z264,z4,z6]),(0,[z382,z2,z3,z83,z5,z6])],[(0,[z7,z66,z2,z3,z6,z64]),(0,[z7,z704,z2,z3,z4,z27])],[(0,[z190,z227,z7,z2,z4,z6]),(0,[z131,z2,z311,z4,z5,z6]),(0,[z7,z2,z3,z25,z225,z6]),(0,[z7,z2,z3,z4,z1105,z6])],[(0,[z7,z2,z3,z99,z456,z6])],[(0,[z7,z1106,z3,z4,z5,z6]),(0,[z7,z2,z3,z1107,z5,z6]),(0,[z7,z3,z4,z203,z6,z74])],[(0,[z1,z170,z2,z3,z4,z5]),(0,[z2,z3,z1108,z4,z5,z6]),(0,[z7,z2,z119,z3,z4,z5]),(1,[z7,z84,z2,z78,z5])],[(0,[z219,z2,z3,z4,z5,z6]),(0,[z3,z4,z5,z279,z18,z6]),(0,[z322,z2,z3,z22,z5,z6]),(0,[z212,z7,z66,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z220])],[(0,[z126,z2,z3,z134,z5,z315]),(0,[z218,z7,z66,z3,z4,z6]),(0,[z1109,z2,z3,z4,z5,z6]),(0,[z7,z119,z3,z4,z5,z55]),(0,[z7,z2,z4,z5,z973,z6])],[(0,[z7,z355,z2,z137,z5,z6]),(0,[z1,z2,z3,z4,z5,z100])],[(0,[z7,z2,z3,z1110,z4,z5]),(0,[z7,z3,z4,z5,z106,z604])],[(0,[z2,z3,z104,z4,z18,z6]),(0,[z7,z2,z3,z4,z777,z6]),(0,[z1,z369,z2,z3,z4,z5]),(0,[z1111,z7,z2,z3,z4,z5])],[(1,[z1,z2,z3,z4,z203]),(0,[z2,z4,z5,z323,z18,z6]),(0,[z2,z3,z13,z5,z6,z344]),(0,[z7,z2,z3,z25,z203,z6])],[(0,[z7,z1112,z2,z3,z4,z5]),(0,[z1113,z2,z3,z4,z5,z6]),(0,[z2,z3,z457,z223,z4,z6]),(0,[z7,z2,z807,z3,z4,z5])],[(0,[z97,z2,z3,z4,z285,z6]),(0,[z1,z32,z2,z489,z4,z5]),(1,[z2,z3,z4,z5,z748]),(0,[z12,z2,z3,z4,z5,z748]),(0,[z7,z2,z3,z1114,z4,z6])],[(0,[z7,z2,z3,z5,z6,z1115]),(0,[z7,z2,z85,z270,z5,z6])],[(0,[z7,z3,z4,z5,z1116,z6]),(0,[z7,z2,z4,z5,z6,z1117])],[(0,[z7,z2,z3,z457,z25,z6])],[(0,[z7,z2,z3,z1060,z5,z6])],[(0,[z7,z2,z3,z1057,z5,z6]),(0,[z2,z36,z3,z5,z6,z294]),(0,[z7,z224,z2,z3,z4,z5])],[(0,[z1,z2,z476,z3,z4,z5]),(0,[z62,z7,z2,z311,z4,z6]),(0,[z1118,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z281,z25,z5])],[(0,[z245,z2,z3,z4,z426,z6]),(0,[z90,z1119,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z308,z5]),(0,[z7,z3,z83,z5,z6,z250])],[],[(0,[z1,z2,z3,z59,z5,z6]),(0,[z681,z7,z66,z2,z3,z6]),(0,[z7,z2,z3,z1120,z4,z6]),(0,[z7,z3,z25,z5,z6,z250])],[(0,[z62,z131,z7,z66,z2,z6]),(0,[z2,z3,z134,z725,z5,z6]),(0,[z1,z2,z3,z333,z5,z18]),(1,[z71,z7,z3,z4,z162]),(0,[z7,z1121,z3,z4,z5,z6])],[(0,[z2,z3,z154,z5,z18,z6])],[(0,[z123,z2,z134,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1122])],[(0,[z7,z2,z3,z4,z1123,z6]),(0,[z7,z2,z3,z4,z5,z1124]),(0,[z7,z2,z3,z1125,z5,z6])],[(0,[z1,z123,z2,z4,z5,z6]),(0,[z7,z2,z789,z4,z5,z6]),(0,[z2,z49,z179,z4,z5,z102])],[(0,[z7,z2,z3,z1126,z5,z6]),(0,[z7,z798,z2,z3,z5,z6]),(0,[z71,z7,z66,z44,z3,z6]),(0,[z7,z2,z3,z112,z27,z6]),(0,[z7,z1127,z2,z3,z25,z5])],[(0,[z7,z2,z1128,z3,z4,z5]),(0,[z35,z7,z4,z5,z390,z6]),(0,[z2,z3,z4,z5,z6,z1129]),(0,[z7,z566,z3,z25,z5,z6]),(0,[z7,z56,z2,z5,z323,z6])]],
   [[(0,[z218,z3,z4,z5,z18,z6]),(0,[z2,z3,z4,z5,z6,z1130]),(0,[z2,z3,z4,z1131,z5,z6])],[(0,[z2,z3,z4,z120,z5,z110]),(0,[z1,z44,z3,z4,z45,z6]),(0,[z7,z2,z3,z25,z5,z1132])],[(0,[z227,z7,z474,z2,z4,z5]),(0,[z7,z2,z3,z25,z288,z5]),(0,[z366,z66,z2,z3,z5,z6]),(0,[z366,z2,z429,z3,z5,z6])],[(0,[z7,z355,z2,z3,z5,z6]),(0,[z1,z398,z2,z3,z4,z5]),(0,[z7,z2,z1133,z4,z5,z6]),(0,[z7,z2,z1134,z4,z5,z6]),(0,[z7,z1135,z3,z4,z5,z6])],[(0,[z35,z7,z488,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1136]),(0,[z7,z2,z4,z27,z323,z57])],[],[(0,[z1137,z2,z3,z299,z4,z5])],[(0,[z2,z3,z264,z4,z5,z6]),(0,[z2,z3,z333,z47,z5,z6]),(0,[z66,z44,z2,z3,z18,z6]),(0,[z7,z242,z2,z3,z77,z5]),(0,[z366,z98,z3,z4,z5,z46]),(0,[z7,z3,z22,z5,z6,z55]),(0,[z7,z2,z4,z92,z690,z6])],[],[(0,[z2,z3,z72,z5,z18,z6]),(0,[z2,z3,z299,z223,z4,z5])],[(0,[z7,z2,z1138,z4,z5,z6]),(0,[z7,z477,z3,z25,z5,z6])],[(0,[z10,z2,z3,z312,z4,z6]),(0,[z1,z66,z2,z11,z3,z6]),(0,[z66,z2,z3,z264,z5,z6]),(0,[z7,z2,z4,z139,z102,z6])],[(0,[z2,z1139,z4,z5,z18,z6]),(0,[z7,z566,z32,z4,z5,z6])],[(0,[z15,z136,z3,z4,z5,z6]),(0,[z126,z2,z3,z328,z5,z6]),(0,[z7,z173,z501,z3,z5,z6]),(0,[z366,z98,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z1140,z6]),(0,[z342,z173,z2,z3,z5,z6]),(0,[z212,z62,z7,z4,z6,z14])],[(0,[z2,z3,z51,z4,z5,z6]),(0,[z126,z2,z3,z134,z456,z6]),(0,[z2,z3,z1141,z4,z5,z6])],[(0,[z1142,z2,z3,z4,z5,z6]),(0,[z1,z66,z2,z3,z40,z5]),(0,[z2,z3,z25,z1018,z386,z5])],[(0,[z2,z119,z3,z4,z5,z344]),(0,[z7,z70,z2,z4,z27,z6])],[(0,[z108,z16,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z169]),(0,[z7,z2,z3,z4,z1143,z6]),(0,[z7,z66,z2,z3,z268,z6]),(0,[z2,z119,z866,z3,z4,z5])],[(0,[z7,z2,z1144,z4,z5,z6]),(0,[z218,z7,z3,z4,z288,z5]),(0,[z7,z1145,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z285,z6]),(0,[z7,z66,z26,z3,z5,z106]),(0,[z7,z117,z3,z237,z4,z6]),(0,[z7,z3,z394,z5,z279,z6])],[(0,[z913,z66,z2,z3,z5,z6])],[],[(0,[z7,z2,z4,z5,z6,z287]),(0,[z996,z178,z2,z3,z4,z5])],[(0,[z2,z3,z4,z386,z5,z6]),(0,[z7,z523,z2,z3,z25,z6]),(0,[z1052,z224,z2,z3,z4,z5]),(0,[z1146,z2,z119,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z182]),(0,[z7,z1147,z2,z4,z5,z6]),(0,[z7,z1148,z2,z3,z4,z5]),(0,[z7,z98,z84,z173,z3,z5]),(0,[z7,z66,z2,z3,z261,z6])],[(0,[z7,z2,z3,z4,z1149,z6]),(0,[z258,z2,z3,z4,z5,z18]),(0,[z7,z2,z49,z564,z4,z5]),(1,[z7,z2,z3,z859,z6]),(0,[z7,z66,z2,z3,z457,z6]),(0,[z7,z2,z3,z4,z27,z335])],[(0,[z1,z9,z3,z21,z5,z6]),(0,[z2,z85,z118,z5,z18,z6]),(0,[z1150,z2,z3,z4,z5,z6]),(0,[z62,z7,z2,z4,z220,z6]),(0,[z63,z2,z3,z4,z27,z57])],[(0,[z1,z2,z3,z4,z5,z493]),(0,[z2,z3,z4,z5,z6,z1151])],[(1,[z124,z131,z4,z5,z6]),(0,[z7,z66,z2,z3,z25,z6]),(0,[z7,z629,z2,z3,z25,z6])],[(0,[z7,z2,z3,z4,z6,z1152]),(0,[z62,z7,z66,z2,z3,z6])]],
   [[(0,[z97,z2,z3,z189,z5,z6]),(0,[z63,z2,z3,z25,z5,z6]),(0,[z7,z2,z3,z99,z5,z931])],[(0,[z1,z2,z3,z4,z27,z368]),(0,[z84,z2,z3,z5,z18,z149]),(0,[z7,z2,z1153,z25,z5,z6])],[(0,[z7,z258,z2,z4,z5,z196]),(0,[z1154,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z1155,z5,z6]),(0,[z7,z2,z85,z457,z118,z6])],[(0,[z15,z138,z3,z25,z5,z6]),(0,[z7,z2,z3,z1156,z5,z6]),(0,[z2,z519,z4,z5,z208,z6]),(0,[z35,z71,z7,z66,z3,z6]),(0,[z7,z66,z566,z3,z5,z6]),(0,[z7,z2,z3,z4,z27,z57])],[(0,[z7,z1157,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z279,z6]),(0,[z1158,z7,z2,z3,z4,z5]),(0,[z7,z66,z89,z2,z3,z27])],[(0,[z115,z76,z2,z3,z4,z6]),(0,[z2,z3,z4,z1159,z5,z6])],[(0,[z7,z2,z3,z4,z5,z315])],[(0,[z7,z2,z3,z25,z5,z6]),(0,[z1,z2,z53,z4,z5,z6])],[(0,[z131,z472,z2,z4,z5,z6]),(0,[z7,z2,z3,z1160,z5,z6]),(0,[z267,z7,z2,z36,z5,z6]),(0,[z405,z7,z3,z5,z6,z598])],[(0,[z71,z7,z513,z3,z4,z6]),(0,[z62,z7,z66,z2,z565,z6]),(0,[z7,z2,z4,z5,z323,z6]),(0,[z7,z1017,z3,z25,z5,z6])],[(0,[z7,z1161,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z288,z110]),(0,[z66,z2,z3,z328,z5,z6])],[(0,[z2,z3,z4,z139,z18,z6]),(0,[z7,z2,z3,z411,z4,z6]),(0,[z71,z7,z3,z4,z162,z6]),(0,[z7,z66,z2,z3,z299,z5]),(0,[z7,z2,z3,z25,z1018,z5])],[(0,[z30,z2,z3,z25,z5,z6])],[(0,[z7,z32,z2,z4,z5,z594]),(0,[z7,z2,z3,z1162,z4,z6]),(0,[z7,z66,z2,z119,z3,z5])],[(0,[z2,z3,z4,z5,z419,z315]),(0,[z7,z2,z11,z3,z339,z6]),(0,[z1163,z7,z2,z3,z5,z6])],[(0,[z2,z3,z4,z5,z6,z419]),(0,[z123,z7,z66,z2,z5,z6]),(0,[z132,z1,z2,z3,z5,z149]),(0,[z7,z332,z2,z3,z5,z335])],[(0,[z7,z2,z3,z4,z5,z1164]),(0,[z30,z2,z3,z411,z4,z6]),(0,[z7,z178,z2,z3,z4,z5]),(0,[z2,z3,z22,z5,z6,z344]),(0,[z66,z2,z3,z4,z386,z6])],[(0,[z7,z2,z3,z1165,z5,z6]),(0,[z242,z2,z3,z4,z5,z18]),(0,[z7,z2,z3,z1166,z5,z6]),(0,[z7,z2,z4,z5,z1167,z6]),(0,[z66,z2,z3,z386,z5,z6])],[(0,[z937,z190,z7,z2,z3,z6]),(0,[z1,z2,z3,z4,z563,z5]),(0,[z267,z7,z4,z45,z5,z6])],[(0,[z7,z3,z111,z5,z128,z6]),(0,[z105,z24,z4,z5,z18,z6]),(0,[z7,z2,z3,z4,z1168,z6]),(0,[z7,z66,z2,z3,z6,z216])],[(0,[z131,z2,z104,z160,z4,z6]),(0,[z7,z2,z1169,z4,z5,z6]),(0,[z2,z3,z4,z17,z883,z6]),(0,[z2,z3,z1170,z4,z5,z6]),(0,[z7,z472,z66,z2,z3,z6]),(1,[z7,z84,z477,z3,z5])],[(0,[z1,z2,z424,z3,z5,z6]),(0,[z7,z3,z4,z5,z6,z1171]),(1,[z7,z3,z928,z5,z6]),(0,[z784,z2,z3,z4,z5,z6]),(0,[z7,z98,z367,z3,z4,z5]),(0,[z516,z451,z2,z3,z5,z6])],[(0,[z7,z3,z4,z5,z128,z6]),(0,[z523,z2,z3,z4,z18,z6])],[(0,[z7,z2,z3,z4,z5,z1172]),(0,[z1,z2,z11,z4,z92,z6]),(0,[z7,z3,z1173,z4,z5,z6]),(0,[z7,z3,z1174,z4,z5,z6])],[(0,[z212,z7,z3,z22,z5,z6]),(0,[z7,z2,z3,z213,z27,z6]),(0,[z7,z66,z32,z2,z5,z73]),(0,[z7,z566,z3,z395,z4,z6])],[(0,[z218,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1175]),(0,[z238,z2,z3,z99,z40,z5])],[(0,[z2,z3,z4,z5,z6,z344]),(0,[z847,z2,z3,z4,z5,z6]),(0,[z7,z2,z11,z39,z92,z6])],[(0,[z7,z66,z44,z2,z3,z6]),(0,[z7,z178,z2,z36,z3,z5])],[(0,[z97,z2,z453,z3,z5,z6]),(0,[z218,z10,z7,z3,z4,z6]),(0,[z7,z2,z3,z67,z150,z6])],[(0,[z7,z2,z3,z1176,z5,z6]),(0,[z123,z7,z2,z4,z288,z5]),(0,[z7,z2,z3,z4,z1177,z6]),(0,[z7,z1178,z2,z4,z5,z6])],[(0,[z1,z2,z3,z22,z5,z6]),(0,[z1179,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z226,z3,z6]),(0,[z7,z2,z4,z5,z6,z1180])]],
   [[(0,[z212,z3,z4,z5,z18,z6]),(0,[z7,z192,z66,z2,z3,z6]),(0,[z1181,z2,z3,z25,z5,z6])],[(0,[z2,z3,z25,z1131,z5,z6])],[(0,[z7,z2,z3,z1029,z5,z6])],[(0,[z1,z2,z36,z3,z5,z6])],[(0,[z1,z187,z2,z3,z4,z5]),(0,[z7,z566,z3,z72,z5,z6])],[(0,[z7,z2,z3,z4,z1182,z6]),(0,[z2,z3,z4,z1183,z5,z6]),(0,[z2,z3,z4,z5,z1184,z6])],[(0,[z1,z629,z2,z3,z4,z5]),(0,[z2,z854,z4,z5,z18,z6])],[(0,[z7,z1185,z3,z4,z5,z6]),(0,[z1,z2,z3,z25,z27,z5])],[(0,[z7,z2,z4,z5,z1186,z6]),(0,[z1,z7,z2,z3,z5,z19]),(0,[z7,z2,z3,z4,z5,z1187])],[(0,[z7,z32,z84,z2,z85,z5]),(0,[z66,z2,z3,z5,z6,z419])],[(0,[z2,z3,z328,z4,z5,z6]),(0,[z66,z2,z3,z51,z5,z6]),(0,[z7,z44,z533,z3,z4,z6]),(0,[z7,z713,z2,z3,z5,z6])],[(0,[z7,z2,z1188,z3,z5,z6]),(0,[z1189,z2,z3,z4,z5,z6]),(0,[z7,z477,z78,z4,z5,z6])],[(0,[z7,z2,z3,z4,z1190,z6]),(0,[z174,z3,z4,z5,z194,z6]),(0,[z7,z2,z3,z1191,z5,z6])],[(0,[z1,z2,z3,z4,z402,z5]),(0,[z71,z7,z487,z3,z4,z6]),(0,[z2,z1192,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z256,z6]),(0,[z7,z2,z3,z395,z1191,z6])],[(0,[z7,z2,z3,z25,z120,z5]),(0,[z7,z2,z4,z5,z1193,z6]),(0,[z7,z2,z3,z25,z376,z6]),(0,[z7,z2,z3,z457,z39,z6]),(0,[z7,z2,z3,z1194,z139,z6]),(0,[z7,z2,z246,z4,z6,z346])],[(0,[z10,z2,z3,z25,z17,z6]),(0,[z2,z3,z281,z4,z5,z18]),(0,[z7,z98,z2,z3,z4,z261])],[(0,[z2,z3,z4,z5,z18,z485]),(0,[z2,z3,z4,z27,z61,z57])],[(0,[z7,z2,z3,z456,z6,z149]),(0,[z2,z3,z4,z1195,z5,z6])],[(0,[z2,z519,z160,z4,z5,z6]),(0,[z66,z2,z3,z110,z18,z6]),(0,[z7,z2,z3,z411,z234,z6])],[],[(0,[z124,z7,z3,z25,z5,z6]),(0,[z12,z7,z2,z78,z4,z5]),(0,[z66,z2,z3,z5,z6,z344])],[(0,[z15,z355,z138,z3,z5,z6]),(0,[z1,z98,z26,z3,z4,z5])],[(0,[z2,z3,z4,z5,z6,z1196]),(0,[z1197,z2,z3,z4,z5,z6])],[(0,[z7,z66,z2,z3,z288,z5]),(0,[z1,z566,z3,z4,z5,z6]),(0,[z35,z156,z7,z52,z4,z6]),(0,[z1198,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1199]),(0,[z12,z7,z66,z2,z3,z27]),(0,[z2,z3,z4,z5,z162,z18]),(0,[z1200,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z883,z110,z6]),(0,[z7,z2,z3,z67,z4,z288]),(0,[z7,z2,z25,z5,z6,z287])],[(0,[z7,z1201,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z288,z5]),(0,[z71,z7,z3,z4,z560,z6]),(0,[z2,z3,z25,z386,z5,z6])],[(0,[z1202,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z597]),(0,[z66,z2,z3,z18,z6,z193])],[(0,[z1203,z2,z3,z4,z5,z6]),(0,[z62,z322,z7,z2,z4,z6])],[(0,[z1,z9,z2,z3,z40,z5]),(0,[z7,z2,z896,z3,z5,z6]),(0,[z7,z2,z726,z4,z5,z6]),(0,[z7,z2,z1204,z4,z5,z6]),(0,[z7,z183,z2,z429,z5,z6])],[(0,[z126,z7,z2,z78,z5,z6]),(0,[z7,z173,z3,z272,z54,z5])],[(0,[z1,z2,z3,z112,z5,z6])]],
   [[(0,[z7,z2,z3,z539,z25,z6]),(0,[z7,z2,z1205,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z291]),(0,[z2,z3,z4,z1206,z5,z6]),(0,[z1207,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z111,z285,z6]),(0,[z7,z117,z2,z3,z299,z4])],[(0,[z7,z2,z85,z118,z5,z6]),(0,[z7,z2,z3,z395,z4,z6]),(0,[z7,z66,z1208,z2,z3,z5])],[(0,[z7,z1209,z2,z3,z5,z6]),(0,[z7,z2,z3,z972,z5,z6]),(0,[z1163,z2,z179,z3,z5,z6])],[(0,[z7,z66,z2,z137,z5,z6]),(0,[z123,z7,z2,z4,z5,z6]),(0,[z7,z248,z173,z3,z54,z5]),(0,[z7,z2,z3,z4,z27,z317]),(0,[z63,z2,z3,z4,z27,z5])],[(0,[z2,z3,z1210,z4,z18,z6]),(0,[z7,z2,z3,z4,z1211,z6]),(0,[z7,z2,z3,z1212,z5,z6])],[(0,[z16,z3,z4,z5,z6,z658]),(0,[z1213,z2,z3,z4,z5,z6])],[(0,[z277,z7,z66,z2,z3,z6]),(0,[z7,z398,z2,z424,z3,z5]),(0,[z7,z2,z3,z627,z456,z6]),(0,[z1214,z2,z3,z4,z5,z6]),(0,[z7,z66,z360,z3,z5,z6]),(0,[z7,z66,z2,z3,z6,z293])],[(0,[z0,z94,z2,z3,z110,z6]),(0,[z1,z2,z3,z4,z5,z157]),(0,[z7,z2,z3,z25,z5,z162]),(0,[z7,z2,z3,z25,z5,z1215]),(0,[z961,z2,z3,z4,z5,z6])],[(0,[z1216,z7,z2,z3,z4,z5])],[],[(0,[z1,z3,z4,z5,z999,z6]),(0,[z2,z3,z4,z5,z1217,z6]),(0,[z7,z2,z25,z5,z323,z6]),(0,[z7,z2,z1218,z4,z5,z6])],[],[(0,[z7,z2,z3,z4,z5,z1219]),(0,[z7,z66,z2,z3,z413,z6]),(0,[z1,z2,z3,z4,z554,z5]),(0,[z2,z3,z1220,z5,z18,z6]),(0,[z2,z3,z4,z5,z1221,z6]),(0,[z7,z2,z3,z72,z5,z6]),(0,[z62,z7,z2,z4,z6,z653])],[(0,[z7,z2,z1222,z3,z5,z6]),(0,[z7,z224,z3,z237,z4,z5]),(0,[z7,z66,z2,z3,z312,z6]),(0,[z7,z32,z4,z5,z250,z73]),(0,[z7,z32,z2,z4,z5,z653])],[(0,[z1223,z2,z3,z4,z5,z6]),(0,[z1224,z7,z2,z3,z4,z5]),(0,[z7,z1225,z2,z3,z5,z6])],[(0,[z2,z53,z4,z5,z18,z6]),(0,[z156,z7,z66,z2,z3,z6]),(0,[z7,z2,z3,z1226,z5,z6]),(0,[z7,z1227,z2,z3,z5,z6])],[(0,[z123,z7,z66,z2,z4,z6]),(0,[z35,z180,z7,z4,z5,z6]),(0,[z7,z2,z3,z5,z6,z1228]),(0,[z2,z3,z25,z5,z6,z419]),(0,[z7,z300,z3,z4,z27,z6])],[(0,[z123,z2,z4,z5,z18,z6]),(0,[z1229,z7,z2,z3,z4,z5]),(0,[z148,z66,z2,z3,z5,z6])],[(0,[z123,z7,z2,z67,z4,z6]),(0,[z7,z1230,z3,z4,z5,z6])],[(0,[z1231,z7,z2,z3,z5,z6]),(0,[z7,z2,z154,z5,z6,z287])],[(0,[z7,z183,z2,z25,z5,z6]),(0,[z62,z7,z2,z22,z6,z14])],[(0,[z7,z1232,z2,z3,z5,z6]),(1,[z212,z62,z7,z4,z6])],[(0,[z7,z2,z3,z530,z5,z149]),(0,[z30,z173,z2,z3,z5,z6]),(0,[z71,z7,z2,z36,z3,z6]),(0,[z267,z2,z4,z5,z6,z294])],[(0,[z7,z3,z25,z5,z128,z6]),(1,[z7,z2,z3,z6,z715]),(0,[z1233,z7,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z230]),(0,[z35,z156,z7,z3,z4,z6])],[(0,[z212,z7,z3,z4,z5,z6]),(0,[z7,z1234,z2,z3,z4,z6]),(0,[z7,z66,z2,z3,z39,z6]),(0,[z7,z1235,z2,z3,z4,z6])],[(0,[z7,z2,z1236,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z19]),(0,[z1,z2,z3,z4,z5,z335]),(0,[z7,z105,z726,z4,z5,z6]),(0,[z1237,z2,z3,z4,z5,z6]),(0,[z2,z3,z25,z5,z6,z344])],[(0,[z7,z66,z2,z3,z5,z6]),(0,[z7,z3,z1238,z4,z5,z6]),(0,[z10,z2,z3,z435,z17,z6]),(1,[z7,z726,z4,z5,z6])],[(0,[z1,z66,z2,z3,z426,z6])],[(0,[z7,z3,z4,z45,z6,z745]),(0,[z7,z32,z2,z517,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1239,z2,z3,z4,z5,z6])],[(0,[z7,z2,z137,z4,z5,z6]),(0,[z2,z3,z4,z120,z5,z18]),(0,[z183,z2,z4,z5,z6,z209])],[(0,[z7,z474,z2,z42,z3,z4]),(0,[z1,z2,z3,z563,z25,z5]),(0,[z2,z3,z339,z5,z18,z6]),(0,[z35,z62,z7,z66,z2,z6]),(0,[z62,z7,z66,z2,z6,z14])],[(0,[z1240,z7,z3,z4,z5,z6]),(0,[z7,z2,z3,z1241,z5,z6]),(0,[z7,z2,z3,z39,z5,z6])],[(0,[z7,z2,z3,z4,z1242,z6]),(0,[z2,z3,z4,z5,z6,z1243]),(0,[z986,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z481])],[(0,[z7,z98,z3,z4,z261,z6])],[(0,[z218,z7,z3,z111,z5,z6]),(0,[z7,z2,z85,z462,z5,z6]),(0,[z405,z342,z2,z3,z5,z6])],[(0,[z7,z2,z1244,z3,z4,z5])],[(0,[z351,z2,z3,z4,z5,z6]),(0,[z219,z2,z3,z25,z5,z6]),(0,[z7,z66,z2,z3,z400,z6]),(0,[z7,z2,z3,z25,z5,z220])],[(0,[z7,z2,z42,z3,z25,z6]),(0,[z117,z2,z3,z4,z18,z6]),(0,[z1245,z2,z3,z4,z5,z6]),(0,[z65,z7,z117,z2,z3,z6]),(0,[z62,z7,z66,z2,z38,z6]),(0,[z7,z2,z3,z99,z276,z5]),(0,[z7,z2,z3,z4,z5,z931])],[(0,[z7,z398,z2,z3,z104,z4]),(0,[z7,z66,z398,z2,z3,z5])],[(0,[z7,z2,z3,z1246,z5,z6]),(0,[z9,z7,z248,z2,z3,z5])],[(0,[z7,z2,z3,z4,z5,z1247]),(0,[z2,z3,z4,z5,z18,z617]),(0,[z1,z2,z3,z4,z5,z557])],[(0,[z7,z66,z2,z3,z68,z6])],[(0,[z9,z7,z2,z3,z456,z6]),(0,[z126,z2,z3,z4,z120,z5])],[(0,[z156,z7,z2,z3,z281,z4]),(0,[z342,z2,z3,z386,z5,z6])],[(0,[z131,z663,z2,z4,z5,z6]),(0,[z2,z3,z134,z260,z5,z6]),(0,[z7,z66,z2,z3,z5,z1037])],[(0,[z15,z153,z138,z3,z5,z6])],[(0,[z1,z2,z3,z4,z203,z5]),(0,[z7,z2,z3,z457,z4,z6])],[(0,[z115,z2,z3,z4,z110,z6]),(0,[z1,z117,z2,z3,z4,z6]),(0,[z201,z2,z3,z5,z18,z6]),(0,[z2,z3,z4,z5,z220,z18]),(0,[z1248,z2,z3,z4,z5,z6]),(0,[z7,z66,z26,z2,z3,z27]),(0,[z7,z66,z3,z1249,z5,z6])],[(0,[z190,z2,z3,z4,z18,z6]),(0,[z62,z7,z2,z13,z6,z14]),(0,[z7,z84,z2,z3,z5,z335])],[(0,[z7,z2,z3,z4,z5,z1250]),(0,[z0,z123,z2,z4,z5,z6]),(0,[z71,z66,z2,z3,z18,z6]),(0,[z7,z2,z3,z281,z4,z5]),(0,[z7,z2,z3,z1251,z5,z6])],[(0,[z1252,z2,z3,z4,z5,z6])],[(0,[z7,z3,z4,z6,z745,z60])],[],[(0,[z1253,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z1254,z5,z6])],[],[(0,[z2,z3,z1255,z4,z5,z6]),(0,[z7,z429,z3,z5,z106,z6])],[(0,[z2,z3,z1241,z5,z18,z6]),(0,[z2,z3,z281,z51,z4,z5]),(0,[z7,z242,z2,z3,z25,z5]),(0,[z7,z66,z370,z2,z3,z6])],[(0,[z7,z66,z2,z389,z3,z6]),(0,[z405,z7,z66,z2,z3,z6]),(0,[z178,z731,z2,z3,z4,z5])],[(0,[z7,z2,z3,z1256,z5,z6]),(0,[z2,z3,z588,z4,z5,z18]),(0,[z7,z1127,z2,z3,z4,z5])],[(0,[z7,z2,z4,z5,z6,z1257]),(0,[z1,z32,z2,z4,z92,z5]),(0,[z1,z2,z3,z4,z5,z748]),(0,[z7,z2,z3,z4,z6,z1258]),(0,[z2,z3,z4,z5,z162,z294]),(0,[z7,z2,z3,z4,z1259,z6]),(0,[z1260,z7,z2,z3,z5,z6])]],
   [[(0,[z7,z2,z476,z3,z25,z5]),(0,[z2,z3,z859,z5,z18,z6]),(0,[z2,z3,z1261,z4,z5,z6])],[(0,[z1262,z156,z7,z2,z3,z6]),(0,[z2,z1263,z3,z4,z5,z6])],[(1,[z2,z3,z725,z5,z6]),(0,[z366,z26,z2,z3,z4,z5]),(0,[z62,z7,z2,z3,z4,z220])],[(0,[z15,z2,z3,z4,z120,z5]),(0,[z2,z3,z1210,z18,z6,z19])],[(0,[z0,z218,z3,z4,z5,z6]),(0,[z10,z66,z2,z3,z17,z6])],[(0,[z7,z173,z367,z3,z5,z6])],[(0,[z10,z2,z3,z4,z257,z6]),(0,[z7,z1264,z2,z3,z25,z5]),(0,[z7,z70,z56,z2,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1265]),(0,[z1266,z7,z2,z3,z5,z6]),(0,[z7,z300,z56,z3,z5,z6])],[(0,[z1,z3,z237,z4,z5,z6]),(0,[z2,z3,z264,z25,z5,z6]),(0,[z1267,z2,z3,z4,z5,z6]),(0,[z477,z3,z4,z5,z6,z419])],[(0,[z124,z131,z2,z4,z5,z6]),(0,[z97,z7,z2,z3,z5,z315]),(0,[z1,z651,z2,z3,z4,z5]),(0,[z7,z224,z2,z3,z457,z4])],[(0,[z2,z1268,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1269]),(0,[z1270,z66,z2,z3,z5,z6])],[(0,[z1,z66,z2,z3,z110,z6]),(0,[z7,z66,z2,z3,z111,z6]),(0,[z7,z2,z4,z6,z971,z14])],[(0,[z7,z2,z3,z1271,z4,z6]),(0,[z71,z7,z2,z3,z4,z162]),(0,[z7,z2,z1272,z4,z5,z6])],[(0,[z0,z3,z4,z128,z110,z6])],[(0,[z15,z474,z138,z3,z4,z5]),(0,[z1,z2,z3,z246,z4,z6]),(0,[z7,z2,z3,z1273,z5,z6]),(0,[z7,z98,z429,z3,z4,z5]),(0,[z7,z66,z2,z3,z27,z512])],[(0,[z7,z1274,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z250]),(0,[z2,z3,z246,z4,z18,z6]),(0,[z56,z2,z3,z5,z18,z6]),(0,[z35,z7,z77,z4,z5,z6]),(0,[z7,z2,z1027,z4,z5,z6]),(0,[z7,z2,z1275,z3,z5,z6])],[(0,[z2,z3,z4,z593,z120,z5]),(0,[z123,z7,z2,z111,z5,z6]),(0,[z2,z3,z51,z25,z5,z6]),(0,[z2,z1276,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1277])],[(0,[z1,z2,z3,z4,z5,z407]),(0,[z7,z66,z181,z2,z3,z6]),(0,[z7,z32,z2,z4,z139,z6])],[(0,[z108,z16,z3,z25,z5,z6]),(0,[z7,z2,z3,z1278,z5,z6]),(0,[z2,z235,z3,z4,z6,z209]),(0,[z259,z66,z2,z3,z5,z6])],[(1,[z218,z7,z66,z3,z6]),(0,[z7,z2,z3,z68,z25,z6]),(0,[z7,z2,z4,z5,z162,z329])],[(0,[z7,z66,z2,z3,z700,z6]),(0,[z227,z153,z7,z2,z5,z6]),(0,[z7,z2,z3,z25,z285,z6]),(0,[z7,z32,z2,z83,z5,z6]),(0,[z300,z3,z4,z5,z6,z61])],[(0,[z62,z0,z131,z2,z4,z6]),(0,[z7,z3,z1279,z4,z5,z6]),(0,[z7,z173,z3,z928,z5,z6]),(0,[z62,z7,z2,z4,z6,z14])],[(0,[z397,z7,z3,z211,z4,z6]),(0,[z1,z2,z3,z4,z5,z290]),(0,[z7,z24,z4,z5,z6,z636]),(0,[z7,z1280,z3,z4,z5,z6]),(0,[z7,z66,z2,z49,z3,z27])],[(0,[z7,z2,z3,z333,z5,z6]),(0,[z7,z26,z703,z3,z4,z5]),(0,[z1281,z7,z2,z3,z4,z5])],[(0,[z397,z7,z2,z476,z3,z4]),(0,[z7,z1282,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z593,z5]),(0,[z1,z2,z1283,z4,z5,z6]),(0,[z1,z2,z3,z4,z203,z149]),(0,[z7,z523,z2,z3,z4,z6])],[(0,[z7,z2,z3,z1284,z4,z6]),(0,[z7,z3,z237,z457,z4,z6]),(0,[z7,z66,z2,z3,z494,z6]),(0,[z382,z3,z4,z5,z6,z250])],[(0,[z164,z16,z2,z3,z4,z5]),(0,[z2,z42,z3,z4,z18,z6]),(0,[z1,z2,z3,z154,z5,z6]),(0,[z2,z3,z4,z859,z18,z6]),(0,[z3,z4,z5,z18,z6,z74]),(0,[z7,z1285,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z1286,z6]),(0,[z1202,z2,z3,z4,z5,z220]),(0,[z2,z1287,z3,z4,z5,z6])],[(0,[z7,z66,z2,z3,z221,z6]),(0,[z66,z2,z3,z992,z5,z6]),(0,[z7,z2,z3,z40,z5,z931])],[(0,[z7,z105,z4,z5,z6,z87]),(0,[z7,z1288,z3,z4,z5,z6])],[(0,[z2,z3,z134,z4,z288,z5]),(0,[z30,z523,z2,z3,z4,z6]),(0,[z7,z1289,z2,z3,z4,z6]),(0,[z238,z2,z3,z4,z5,z149])],[(0,[z7,z1085,z2,z3,z5,z6])]],
   [[(0,[z131,z2,z582,z4,z5,z6]),(0,[z15,z164,z2,z3,z4,z5]),(0,[z190,z7,z2,z3,z25,z6]),(0,[z7,z66,z2,z3,z417,z6]),(0,[z7,z3,z4,z45,z116,z6]),(0,[z7,z2,z119,z3,z13,z5]),(0,[z7,z70,z2,z394,z5,z6])],[(0,[z7,z2,z3,z1290,z5,z6]),(0,[z2,z49,z1268,z3,z4,z5]),(0,[z7,z98,z3,z4,z5,z29]),(0,[z7,z3,z4,z5,z106,z229]),(0,[z7,z2,z3,z1291,z261,z6])],[(0,[z7,z2,z3,z1220,z5,z6]),(0,[z7,z2,z85,z3,z456,z6]),(0,[z7,z2,z1002,z3,z4,z6])],[(0,[z7,z2,z3,z104,z25,z6]),(0,[z218,z7,z258,z3,z4,z5]),(0,[z7,z2,z3,z4,z6,z745]),(0,[z202,z117,z2,z3,z4,z6])],[(0,[z7,z3,z21,z638,z5,z6])],[(0,[z7,z2,z1292,z4,z5,z6]),(0,[z2,z3,z4,z47,z120,z5]),(0,[z123,z10,z7,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z433]),(0,[z238,z98,z2,z3,z4,z5]),(0,[z3,z4,z5,z6,z344,z55])],[(0,[z190,z108,z7,z3,z4,z6]),(0,[z1,z173,z3,z54,z5,z6]),(0,[z1,z2,z3,z4,z147,z5])],[(0,[z7,z2,z3,z25,z5,z315]),(0,[z1,z32,z2,z49,z4,z5]),(0,[z7,z1293,z2,z3,z139,z6]),(0,[z342,z2,z114,z3,z5,z6])],[(0,[z35,z180,z52,z4,z5,z6]),(0,[z7,z2,z3,z4,z1294,z6]),(1,[z7,z360,z85,z5,z6])],[(0,[z16,z810,z3,z4,z5,z6]),(0,[z7,z2,z1295,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z349]),(0,[z7,z523,z2,z53,z4,z6]),(0,[z322,z2,z3,z25,z5,z6]),(0,[z7,z66,z1019,z2,z3,z5])],[(0,[z1296,z7,z2,z4,z5,z6]),(0,[z1053,z2,z3,z4,z5,z6])],[(0,[z7,z66,z2,z3,z6,z431]),(0,[z7,z2,z3,z25,z678,z6])],[(0,[z1,z2,z3,z111,z5,z6]),(0,[z7,z2,z3,z1297,z5,z6]),(0,[z71,z7,z66,z509,z3,z6]),(0,[z7,z1298,z2,z3,z4,z5]),(1,[z62,z322,z2,z4,z6])],[(0,[z15,z192,z3,z4,z5,z6]),(0,[z71,z7,z66,z3,z106,z6])],[(0,[z7,z66,z3,z211,z5,z6]),(0,[z2,z3,z4,z1299,z5,z6])],[(0,[z15,z66,z138,z3,z5,z6]),(0,[z35,z7,z2,z77,z5,z6]),(0,[z267,z7,z2,z25,z5,z6]),(0,[z7,z2,z235,z3,z1300,z6])],[(0,[z1301,z7,z2,z3,z5,z6])],[(0,[z7,z2,z3,z1302,z5,z6]),(0,[z66,z2,z3,z25,z386,z6]),(0,[z7,z84,z2,z3,z203,z149])],[(0,[z7,z2,z3,z1303,z5,z6]),(0,[z7,z94,z3,z5,z128,z6]),(0,[z1,z2,z3,z4,z5,z442]),(0,[z1,z300,z3,z4,z5,z6]),(1,[z35,z7,z242,z4,z5]),(0,[z7,z44,z2,z3,z213,z6])],[(0,[z131,z211,z160,z4,z5,z6]),(0,[z397,z124,z7,z3,z4,z6])],[(0,[z7,z2,z3,z272,z411,z4]),(0,[z7,z2,z3,z1304,z5,z6])],[(0,[z126,z7,z2,z3,z203,z6]),(0,[z1,z98,z3,z4,z45,z5])],[(0,[z7,z2,z3,z1305,z4,z6]),(0,[z7,z523,z248,z2,z3,z4]),(0,[z7,z66,z2,z3,z6,z447])],[(0,[z108,z810,z3,z4,z5,z6]),(0,[z1,z2,z3,z67,z4,z27]),(0,[z1,z477,z3,z4,z5,z149]),(0,[z917,z7,z66,z3,z5,z6])],[(0,[z7,z2,z4,z5,z6,z1306]),(0,[z202,z3,z237,z4,z5,z6]),(0,[z416,z342,z2,z3,z5,z6])],[(0,[z7,z1307,z2,z3,z4,z5])],[(0,[z218,z7,z3,z25,z5,z6]),(0,[z156,z201,z7,z2,z3,z6]),(0,[z2,z53,z264,z4,z5,z6])],[(0,[z7,z24,z726,z4,z5,z6])],[(0,[z7,z3,z4,z5,z6,z1308]),(0,[z267,z1,z2,z4,z5,z6]),(0,[z2,z3,z5,z18,z6,z979]),(0,[z7,z2,z3,z1309,z5,z6]),(0,[z7,z2,z4,z92,z6,z971])],[(0,[z7,z2,z3,z4,z5,z1310]),(0,[z180,z2,z3,z77,z5,z6]),(0,[z7,z523,z2,z501,z4,z6]),(0,[z212,z3,z4,z5,z6,z344]),(0,[z7,z477,z4,z5,z6,z346])],[(0,[z1,z82,z2,z3,z4,z5]),(0,[z7,z84,z2,z3,z147,z5])],[(0,[z7,z66,z2,z3,z6,z193])]],
   [[(0,[z7,z2,z1311,z4,z5,z6]),(0,[z7,z2,z3,z1312,z5,z6]),(0,[z7,z2,z3,z5,z6,z715])],[(1,[z0,z123,z2,z4,z6]),(0,[z7,z2,z3,z1210,z6,z19]),(0,[z7,z248,z173,z3,z4,z5]),(0,[z1313,z2,z3,z4,z5,z6])],[(0,[z342,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z1314,z5,z6]),(1,[z7,z3,z4,z6,z745])],[(0,[z7,z105,z478,z4,z5,z6]),(0,[z2,z3,z4,z1315,z5,z6]),(0,[z7,z1316,z2,z3,z5,z6])],[(0,[z7,z2,z3,z1317,z4,z5]),(0,[z7,z66,z2,z3,z104,z6]),(0,[z1,z2,z4,z5,z6,z329]),(0,[z7,z2,z1318,z3,z4,z5]),(0,[z7,z70,z2,z4,z27,z5])],[(0,[z227,z2,z4,z5,z18,z6]),(0,[z7,z1319,z3,z4,z5,z6])],[(0,[z7,z1320,z2,z3,z4,z6])],[(0,[z7,z164,z2,z3,z25,z5]),(0,[z16,z3,z4,z177,z5,z6]),(0,[z7,z44,z2,z3,z339,z6])],[(0,[z2,z3,z4,z5,z6,z1321]),(0,[z35,z7,z649,z4,z5,z6]),(0,[z302,z2,z3,z59,z5,z6])],[(0,[z218,z3,z4,z17,z5,z6]),(0,[z2,z3,z328,z25,z5,z6]),(0,[z238,z2,z3,z25,z5,z6])],[],[(0,[z1,z224,z2,z3,z4,z5]),(0,[z183,z2,z4,z5,z18,z6]),(0,[z71,z302,z3,z4,z6,z60])],[(0,[z7,z2,z3,z1322,z5,z6]),(0,[z7,z2,z3,z4,z5,z1323]),(0,[z7,z1324,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z106,z291]),(0,[z7,z2,z501,z272,z4,z5]),(0,[z1137,z2,z3,z4,z5,z6]),(0,[z62,z7,z2,z38,z4,z6]),(0,[z7,z477,z3,z4,z203,z6])],[(0,[z2,z4,z5,z196,z18,z6]),(0,[z1,z2,z3,z378,z40,z5]),(0,[z7,z98,z235,z3,z4,z46])],[(0,[z1,z1119,z2,z3,z4,z5]),(0,[z1092,z2,z3,z4,z5,z6]),(0,[z416,z7,z66,z2,z3,z6])],[(0,[z2,z3,z4,z5,z6,z209]),(0,[z7,z532,z3,z54,z5,z6])],[(0,[z7,z2,z1325,z3,z4,z6]),(0,[z7,z2,z4,z5,z6,z1326])],[(0,[z0,z2,z3,z4,z288,z5]),(0,[z30,z2,z53,z4,z5,z6]),(0,[z7,z98,z429,z3,z5,z46])],[],[(0,[z7,z66,z2,z3,z17,z6]),(0,[z1,z2,z3,z4,z502,z5]),(0,[z1230,z3,z4,z5,z18,z6]),(0,[z1080,z2,z3,z4,z5,z6])],[(0,[z1327,z2,z3,z4,z5,z6]),(0,[z2,z3,z1328,z4,z5,z6])],[(0,[z71,z1,z66,z2,z3,z6]),(0,[z156,z7,z24,z3,z4,z6])],[(0,[z2,z3,z4,z413,z110,z6]),(0,[z7,z66,z3,z237,z5,z6])],[(0,[z7,z1329,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z496]),(0,[z1330,z2,z3,z4,z5,z6])],[(0,[z7,z566,z3,z83,z5,z6])],[(0,[z108,z3,z4,z5,z185,z6]),(0,[z7,z2,z3,z1194,z5,z6])],[(0,[z1,z355,z2,z3,z5,z6]),(0,[z16,z3,z93,z4,z5,z6]),(0,[z35,z7,z670,z4,z5,z6]),(0,[z7,z3,z1331,z4,z5,z6]),(0,[z7,z3,z1249,z4,z5,z6])],[(0,[z7,z2,z3,z1332,z5,z6]),(0,[z1,z2,z3,z4,z5,z498]),(0,[z1,z65,z2,z3,z40,z5]),(0,[z12,z2,z3,z25,z5,z18]),(0,[z7,z2,z3,z99,z5,z512])],[(0,[z12,z7,z2,z3,z4,z203]),(0,[z71,z7,z3,z4,z6,z41]),(0,[z7,z2,z3,z59,z5,z162]),(0,[z1333,z2,z3,z4,z5,z6])],[(0,[z2,z11,z4,z92,z18,z6]),(0,[z35,z7,z726,z4,z5,z6])],[]],
   [[(0,[z492,z7,z2,z3,z5,z6]),(0,[z7,z424,z3,z211,z5,z6]),(0,[z7,z566,z32,z4,z5,z73]),(0,[z7,z2,z49,z3,z83,z5])],[(0,[z7,z3,z211,z4,z5,z6])],[(0,[z7,z248,z2,z3,z411,z4]),(0,[z7,z32,z2,z3,z83,z5])],[(0,[z66,z451,z2,z3,z17,z6]),(0,[z1,z728,z2,z3,z4,z5]),(1,[z7,z98,z183,z4,z5]),(0,[z7,z117,z2,z85,z3,z6]),(0,[z2,z4,z5,z6,z346,z419])],[(0,[z123,z7,z2,z25,z5,z6]),(0,[z1,z2,z3,z4,z1334,z6]),(0,[z1,z7,z2,z78,z4,z5]),(0,[z7,z98,z4,z5,z287,z46]),(0,[z2,z429,z3,z5,z6,z209])],[(0,[z7,z66,z610,z2,z3,z6]),(0,[z7,z1335,z2,z3,z4,z5])],[(0,[z1,z32,z2,z4,z5,z73]),(0,[z2,z3,z112,z5,z18,z6]),(0,[z7,z173,z501,z54,z5,z6]),(0,[z1336,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z285,z18,z6]),(0,[z2,z3,z4,z1337,z5,z6])],[(0,[z1338,z7,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z346,z149]),(0,[z1,z66,z2,z3,z5,z169]),(0,[z66,z89,z2,z3,z18,z6])],[(0,[z7,z98,z183,z4,z5,z46]),(0,[z566,z3,z4,z5,z6,z445])],[(0,[z7,z2,z3,z1339,z5,z6]),(0,[z7,z2,z163,z3,z4,z27])],[(0,[z7,z2,z1218,z25,z5,z6]),(0,[z1340,z2,z3,z4,z5,z6])],[(0,[z7,z84,z2,z3,z502,z5])],[(0,[z492,z7,z398,z2,z3,z5])],[(0,[z7,z2,z1341,z4,z5,z6])],[(0,[z398,z2,z34,z3,z4,z5]),(0,[z71,z267,z7,z4,z6,z60])],[(0,[z2,z3,z4,z17,z6,z575]),(0,[z35,z7,z242,z2,z4,z5]),(0,[z7,z183,z2,z235,z4,z6]),(0,[z7,z66,z2,z3,z695,z6]),(0,[z7,z66,z2,z3,z27,z335]),(0,[z2,z3,z4,z25,z1018,z5])],[(0,[z7,z2,z3,z4,z1342,z6]),(0,[z382,z32,z2,z4,z5,z73])],[(0,[z126,z2,z3,z289,z5,z6]),(0,[z2,z3,z934,z5,z18,z6]),(0,[z148,z26,z2,z3,z4,z5]),(0,[z7,z66,z70,z2,z5,z6]),(0,[z7,z84,z477,z2,z3,z5]),(0,[z7,z2,z394,z5,z323,z6])],[(0,[z397,z1,z2,z3,z4,z6]),(0,[z7,z2,z3,z1343,z5,z6]),(0,[z1,z122,z2,z3,z4,z5]),(1,[z7,z2,z4,z5,z736]),(0,[z7,z2,z78,z99,z4,z5]),(0,[z2,z3,z4,z5,z6,z1344])],[(0,[z7,z2,z3,z4,z5,z736])],[(0,[z342,z2,z3,z47,z5,z6]),(0,[z1,z2,z3,z234,z5,z6])],[(0,[z71,z592,z7,z3,z4,z6]),(0,[z1,z66,z2,z3,z25,z6]),(0,[z7,z2,z1345,z3,z4,z6])],[(0,[z71,z7,z3,z4,z682,z6]),(0,[z131,z492,z2,z160,z5,z6]),(0,[z7,z2,z1346,z4,z5,z6]),(0,[z7,z2,z3,z1347,z5,z6])],[(0,[z7,z889,z2,z3,z4,z5])],[(0,[z7,z2,z3,z1348,z5,z6]),(0,[z7,z2,z3,z1081,z4,z6]),(0,[z360,z3,z223,z4,z5,z6]),(0,[z7,z66,z2,z3,z27,z57])],[(0,[z7,z1073,z3,z4,z5,z6]),(0,[z7,z32,z2,z4,z5,z244]),(0,[z212,z7,z3,z25,z5,z6])],[(0,[z10,z2,z3,z4,z120,z5]),(0,[z7,z2,z111,z5,z196,z6]),(0,[z171,z2,z3,z5,z6,z19]),(0,[z7,z173,z3,z463,z5,z6]),(0,[z7,z98,z3,z197,z4,z5])],[(0,[z7,z66,z2,z3,z5,z315]),(0,[z1,z2,z3,z4,z27,z57]),(0,[z7,z183,z4,z5,z106,z6]),(0,[z202,z224,z2,z3,z4,z5]),(0,[z7,z2,z78,z246,z4,z6])],[(0,[z62,z7,z2,z4,z247,z6]),(0,[z1349,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z1350,z5,z6]),(0,[z7,z258,z2,z3,z25,z5]),(0,[z284,z3,z4,z5,z6,z313]),(0,[z2,z235,z3,z4,z18,z6]),(0,[z7,z2,z3,z281,z77,z5]),(0,[z7,z2,z3,z4,z5,z1132])],[(0,[z2,z3,z4,z5,z705,z18]),(0,[z1,z2,z3,z4,z5,z315]),(0,[z7,z300,z3,z394,z5,z6])]],
   [[(0,[z1,z2,z3,z25,z5,z6]),(0,[z1351,z7,z2,z4,z5,z6]),(0,[z26,z219,z3,z4,z5,z106])],[(0,[z7,z2,z137,z25,z5,z6]),(0,[z218,z7,z66,z3,z110,z6]),(0,[z1,z2,z3,z1160,z5,z6]),(0,[z7,z66,z117,z2,z3,z6])],[(0,[z7,z1352,z2,z3,z4,z5]),(0,[z1,z2,z78,z3,z4,z5]),(0,[z1,z2,z4,z5,z323,z6]),(0,[z7,z2,z3,z83,z5,z6]),(0,[z7,z1353,z2,z4,z5,z6])],[(0,[z397,z91,z7,z2,z4,z6]),(0,[z7,z98,z3,z25,z5,z46]),(0,[z7,z26,z3,z25,z5,z106])],[(0,[z1,z2,z3,z411,z4,z6]),(0,[z7,z2,z3,z1291,z5,z6]),(0,[z259,z2,z78,z4,z5,z6])],[(0,[z7,z2,z1354,z4,z5,z6]),(0,[z2,z3,z25,z1315,z5,z6])],[(0,[z201,z2,z3,z51,z5,z6]),(0,[z338,z7,z66,z2,z3,z6])],[(0,[z7,z1355,z2,z3,z4,z5]),(0,[z1,z2,z3,z40,z5,z149])],[(0,[z10,z2,z3,z4,z883,z6]),(0,[z7,z477,z3,z4,z5,z6]),(0,[z351,z2,z3,z25,z5,z6])],[(0,[z15,z663,z3,z4,z5,z6]),(0,[z7,z2,z42,z3,z4,z6]),(0,[z1,z178,z2,z3,z4,z5])],[],[(0,[z7,z2,z1356,z4,z5,z6]),(0,[z7,z44,z3,z112,z45,z6]),(0,[z382,z2,z3,z25,z5,z6])],[(0,[z190,z7,z474,z2,z3,z4]),(0,[z7,z2,z3,z1357,z5,z6]),(0,[z71,z7,z66,z24,z3,z6])],[(0,[z126,z2,z3,z134,z120,z5]),(0,[z302,z3,z4,z45,z5,z6])],[(0,[z1358,z7,z2,z3,z4,z6]),(0,[z1359,z2,z3,z4,z5,z6]),(0,[z259,z3,z4,z5,z6,z74])],[(0,[z0,z218,z2,z3,z4,z6]),(0,[z7,z3,z4,z5,z6,z782]),(0,[z7,z183,z2,z4,z261,z6]),(0,[z7,z360,z3,z299,z4,z5]),(0,[z7,z647,z32,z2,z4,z5])],[(0,[z7,z66,z2,z3,z368,z6]),(0,[z7,z98,z183,z3,z4,z5]),(0,[z1360,z7,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z685,z5]),(0,[z2,z3,z25,z5,z6,z209]),(0,[z62,z7,z107,z2,z4,z6])],[(0,[z1361,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z104,z1362,z6]),(0,[z384,z121,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1363]),(0,[z7,z2,z25,z5,z6,z1326])],[(0,[z7,z66,z654,z2,z3,z6])],[(0,[z97,z2,z3,z378,z5,z6]),(0,[z1,z66,z44,z2,z3,z6]),(0,[z302,z2,z36,z3,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1364]),(0,[z2,z3,z72,z5,z6,z445])],[(0,[z7,z66,z76,z2,z3,z6]),(0,[z7,z969,z3,z4,z5,z6])],[(0,[z1,z153,z2,z3,z5,z6]),(0,[z2,z3,z1365,z4,z5,z6]),(0,[z62,z7,z66,z32,z2,z6])],[(0,[z1366,z2,z3,z4,z5,z6])],[(0,[z7,z94,z2,z3,z288,z5]),(0,[z258,z170,z2,z3,z4,z5]),(0,[z1367,z7,z2,z3,z5,z6]),(0,[z7,z98,z3,z4,z5,z358]),(0,[z7,z2,z3,z1368,z5,z6])],[(0,[z12,z2,z179,z3,z4,z5]),(0,[z7,z2,z3,z1369,z5,z6]),(0,[z7,z2,z3,z40,z5,z135]),(0,[z7,z2,z4,z5,z6,z1370])],[(0,[z7,z2,z3,z1371,z5,z6]),(0,[z2,z3,z497,z4,z110,z6]),(0,[z1,z477,z2,z3,z4,z5])],[(0,[z7,z242,z2,z3,z4,z5]),(0,[z7,z2,z3,z1372,z5,z6]),(0,[z1373,z2,z3,z4,z5,z6])],[(0,[z7,z2,z4,z5,z6,z1374]),(0,[z7,z1375,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z220,z344]),(0,[z7,z2,z3,z40,z203,z6])],[(0,[z7,z2,z1153,z4,z5,z6])],[(0,[z1376,z2,z3,z4,z5,z6]),(0,[z886,z219,z2,z3,z5,z6]),(0,[z1377,z2,z3,z4,z5,z6])]],
   [[(0,[z227,z16,z2,z4,z5,z6]),(0,[z7,z2,z476,z3,z4,z5]),(0,[z132,z7,z2,z3,z5,z149])],[(0,[z7,z2,z3,z67,z111,z6]),(0,[z7,z3,z4,z5,z1378,z6]),(0,[z2,z3,z1046,z4,z5,z6])],[(0,[z66,z2,z3,z25,z18,z6]),(0,[z2,z78,z4,z5,z6,z419])],[(0,[z7,z66,z2,z3,z456,z6]),(0,[z0,z66,z2,z3,z110,z6]),(0,[z7,z66,z2,z3,z5,z758])],[(0,[z15,z227,z7,z4,z5,z6]),(0,[z227,z7,z355,z2,z5,z6]),(0,[z2,z4,z5,z18,z6,z329]),(0,[z7,z3,z4,z5,z782,z46])],[(0,[z2,z3,z932,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z971])],[(0,[z2,z424,z3,z5,z18,z6]),(0,[z7,z2,z4,z5,z6,z1379]),(0,[z1,z2,z3,z4,z456,z6]),(0,[z1,z2,z4,z5,z1193,z6]),(0,[z7,z2,z3,z1380,z5,z6]),(0,[z7,z2,z429,z5,z6,z287]),(0,[z7,z1264,z2,z3,z4,z5]),(0,[z7,z2,z3,z1381,z5,z6])],[(0,[z190,z7,z2,z137,z4,z6])],[(0,[z43,z2,z3,z289,z5,z6]),(0,[z2,z3,z25,z1337,z5,z6]),(0,[z314,z7,z2,z3,z5,z149])],[(0,[z97,z133,z2,z3,z5,z6]),(0,[z168,z66,z2,z3,z110,z6]),(0,[z7,z2,z3,z1382,z5,z6])],[(0,[z30,z2,z3,z4,z5,z6]),(0,[z7,z1383,z2,z3,z5,z6]),(0,[z66,z2,z3,z27,z18,z6]),(0,[z1384,z7,z3,z4,z5,z6]),(0,[z674,z7,z66,z2,z3,z6])],[(0,[z123,z7,z258,z2,z4,z5]),(0,[z7,z804,z2,z3,z4,z5])],[(0,[z7,z66,z2,z3,z6,z641]),(0,[z7,z90,z300,z3,z4,z5])],[(0,[z2,z3,z1385,z4,z5,z6]),(0,[z7,z2,z11,z3,z1029,z6])],[(0,[z7,z1386,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z1387,z6]),(0,[z1,z2,z3,z435,z5,z6]),(0,[z2,z3,z77,z5,z18,z6]),(0,[z7,z2,z3,z1388,z4,z5]),(0,[z7,z2,z3,z1389,z5,z6])],[(0,[z1,z284,z2,z3,z4,z5]),(0,[z7,z66,z2,z3,z605,z6]),(0,[z3,z4,z5,z279,z6,z61])],[(0,[z366,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1390]),(0,[z707,z1,z2,z3,z4,z6]),(0,[z202,z2,z3,z25,z5,z6])],[(0,[z810,z138,z3,z4,z5,z6]),(0,[z492,z7,z3,z211,z5,z6]),(0,[z7,z2,z3,z1391,z5,z6]),(0,[z1197,z2,z3,z39,z5,z6])],[(0,[z97,z2,z3,z386,z5,z6]),(0,[z7,z2,z3,z4,z5,z1392]),(0,[z7,z2,z978,z3,z5,z6])],[(0,[z7,z1393,z2,z3,z5,z6]),(0,[z1394,z2,z3,z4,z5,z6]),(0,[z7,z1395,z3,z4,z5,z6])],[(0,[z1,z474,z2,z3,z4,z5]),(0,[z7,z2,z3,z1396,z5,z6]),(0,[z7,z2,z3,z68,z4,z6]),(0,[z7,z2,z792,z4,z5,z6]),(0,[z2,z4,z5,z323,z6,z61])],[(0,[z1397,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z310]),(0,[z1398,z2,z3,z4,z5,z6]),(0,[z7,z2,z1399,z4,z5,z6]),(0,[z62,z7,z2,z25,z6,z14])],[(0,[z190,z7,z355,z2,z3,z6]),(0,[z397,z2,z3,z4,z18,z6]),(0,[z1400,z2,z3,z4,z5,z6])],[(0,[z968,z2,z3,z4,z5,z6]),(0,[z1,z90,z66,z2,z3,z5]),(0,[z7,z2,z3,z272,z25,z5]),(0,[z1401,z7,z2,z3,z5,z6]),(0,[z1402,z2,z3,z4,z5,z6])],[(0,[z7,z66,z105,z24,z5,z6]),(0,[z7,z2,z3,z246,z25,z6])],[(0,[z1,z2,z85,z118,z5,z6]),(0,[z1,z2,z3,z395,z4,z6]),(0,[z1097,z7,z2,z3,z5,z6])],[(0,[z7,z2,z1403,z3,z5,z6]),(0,[z7,z477,z3,z40,z5,z6])],[(0,[z2,z476,z179,z3,z4,z5]),(0,[z123,z2,z4,z17,z5,z6]),(0,[z7,z224,z2,z85,z3,z5]),(0,[z7,z1404,z2,z3,z5,z6])],[(0,[z35,z7,z98,z32,z4,z5]),(0,[z2,z3,z4,z1405,z5,z6]),(0,[z1406,z2,z3,z4,z5,z6]),(0,[z1181,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z1407,z6]),(0,[z1,z98,z24,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1408]),(0,[z7,z66,z2,z1403,z3,z6])],[(0,[z7,z94,z2,z3,z5,z6]),(0,[z35,z7,z143,z4,z5,z6])]],
   [[(0,[z190,z7,z2,z3,z4,z6]),(0,[z7,z1409,z2,z3,z4,z5]),(0,[z7,z1410,z2,z3,z5,z6]),(0,[z7,z173,z501,z4,z5,z6]),(0,[z62,z7,z2,z143,z4,z6])],[(0,[z7,z66,z183,z2,z5,z6]),(0,[z7,z2,z3,z40,z5,z205]),(0,[z66,z2,z179,z3,z5,z6]),(0,[z392,z168,z2,z3,z5,z6]),(0,[z2,z3,z4,z203,z6,z419])],[(0,[z7,z2,z3,z563,z5,z352])],[(0,[z7,z2,z3,z104,z4,z6]),(0,[z0,z2,z436,z3,z4,z6]),(0,[z706,z2,z3,z4,z5,z18]),(0,[z7,z66,z2,z3,z308,z6]),(0,[z2,z3,z1411,z4,z5,z6])],[(0,[z7,z24,z214,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z5]),(0,[z7,z726,z52,z4,z5,z6]),(0,[z267,z7,z2,z59,z5,z6])],[(0,[z284,z164,z2,z3,z4,z5]),(0,[z1,z2,z3,z72,z5,z6]),(0,[z7,z2,z3,z5,z6,z931])],[(1,[z15,z227,z4,z5,z6]),(0,[z164,z2,z3,z4,z5,z18]),(0,[z7,z2,z1412,z4,z5,z6]),(0,[z97,z2,z3,z359,z5,z6]),(0,[z1413,z7,z2,z3,z5,z6]),(0,[z2,z3,z1414,z4,z5,z6])],[(0,[z7,z2,z1139,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z748]),(0,[z7,z2,z1415,z3,z5,z6])],[(0,[z492,z7,z2,z3,z104,z6]),(0,[z7,z66,z2,z3,z6,z673])],[(0,[z7,z66,z2,z3,z675,z6]),(0,[z97,z2,z3,z5,z6,z419]),(0,[z239,z404,z3,z4,z5,z6]),(0,[z7,z2,z3,z394,z27,z57])],[],[],[(0,[z7,z2,z3,z4,z1416,z6])],[(0,[z628,z1,z2,z3,z4,z5]),(0,[z62,z7,z66,z2,z102,z6])],[(0,[z7,z2,z3,z1362,z5,z6]),(0,[z7,z2,z3,z4,z859,z6]),(1,[z7,z98,z429,z3,z5]),(0,[z393,z7,z84,z2,z3,z5])],[(0,[z7,z164,z2,z137,z4,z5]),(0,[z7,z1417,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z505,z5]),(0,[z9,z3,z21,z5,z18,z6]),(0,[z2,z429,z3,z5,z18,z6]),(0,[z2,z3,z767,z234,z5,z6])],[(0,[z7,z1418,z2,z3,z4,z5]),(0,[z31,z26,z3,z4,z5,z106]),(0,[z7,z370,z2,z3,z5,z149])],[(0,[z7,z1419,z2,z3,z4,z5]),(0,[z302,z2,z3,z4,z5,z6]),(0,[z7,z2,z1420,z4,z5,z6]),(0,[z2,z3,z134,z4,z285,z6]),(0,[z2,z3,z4,z5,z883,z6]),(0,[z7,z94,z2,z5,z196,z6]),(0,[z1,z66,z2,z3,z5,z335]),(0,[z1421,z2,z3,z4,z5,z6])],[(0,[z1422,z2,z3,z4,z5,z6]),(0,[z7,z66,z699,z2,z3,z6])],[(0,[z7,z2,z3,z4,z5,z1423]),(0,[z2,z3,z272,z264,z4,z5]),(0,[z7,z1293,z2,z3,z5,z6])],[(0,[z7,z26,z228,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1424]),(0,[z7,z2,z1425,z4,z5,z6])],[(0,[z1,z90,z2,z3,z4,z27])],[(0,[z2,z36,z3,z5,z18,z6]),(0,[z7,z2,z49,z550,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1426]),(0,[z7,z2,z3,z4,z883,z6]),(0,[z71,z7,z3,z4,z162,z60]),(0,[z65,z202,z2,z3,z5,z6]),(0,[z7,z3,z4,z5,z1427,z6]),(0,[z342,z66,z2,z3,z25,z6])],[(0,[z7,z1428,z2,z3,z5,z6]),(0,[z7,z2,z1429,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1430])],[(0,[z360,z3,z4,z5,z18,z6]),(0,[z7,z2,z3,z67,z234,z6])],[(0,[z15,z227,z138,z4,z5,z6]),(0,[z1,z2,z3,z39,z5,z6])],[(0,[z15,z616,z3,z4,z5,z6])],[(0,[z7,z44,z2,z36,z3,z6]),(0,[z351,z66,z2,z3,z5,z6]),(0,[z7,z56,z2,z3,z27,z57])],[(0,[z16,z3,z4,z5,z6,z313]),(0,[z35,z51,z52,z4,z5,z6])],[(0,[z190,z15,z7,z3,z4,z6]),(0,[z7,z164,z355,z2,z3,z5]),(0,[z1431,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z6,z693]),(0,[z62,z322,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z730]),(0,[z1432,z2,z3,z4,z5,z6])],[(0,[z35,z7,z573,z4,z5,z6])],[(0,[z1433,z7,z2,z4,z5,z6]),(0,[z1119,z2,z3,z4,z5,z6]),(0,[z1434,z7,z2,z3,z4,z6]),(0,[z342,z2,z3,z25,z5,z6])],[(0,[z397,z7,z2,z3,z25,z6]),(0,[z1,z2,z3,z289,z40,z5]),(0,[z2,z3,z1063,z5,z18,z6]),(0,[z2,z3,z4,z5,z1435,z6]),(0,[z7,z2,z235,z3,z1304,z6]),(0,[z7,z2,z3,z13,z5,z220])],[],[(0,[z7,z90,z2,z3,z4,z570]),(0,[z7,z2,z3,z4,z5,z162]),(0,[z7,z2,z3,z4,z5,z1215])],[(0,[z1,z2,z3,z4,z5,z584]),(0,[z224,z2,z3,z4,z5,z18]),(0,[z7,z248,z2,z3,z25,z5]),(0,[z71,z7,z66,z98,z3,z6])],[(0,[z7,z4,z5,z196,z128,z6]),(0,[z1,z2,z3,z4,z5,z580]),(0,[z1,z2,z569,z3,z4,z5]),(0,[z7,z2,z3,z1436,z5,z6]),(0,[z7,z66,z2,z552,z3,z6]),(0,[z202,z2,z3,z299,z4,z5]),(0,[z7,z2,z3,z1437,z5,z6])],[(0,[z7,z164,z2,z3,z4,z5]),(0,[z7,z66,z3,z5,z6,z55])],[(0,[z15,z42,z138,z3,z4,z6]),(0,[z2,z3,z4,z554,z6,z155])],[(0,[z170,z2,z3,z4,z5,z6]),(0,[z7,z2,z11,z3,z435,z6]),(0,[z1,z2,z3,z4,z5,z643]),(0,[z35,z156,z7,z4,z5,z6]),(0,[z71,z302,z7,z3,z4,z6]),(0,[z202,z2,z85,z118,z5,z6]),(0,[z7,z3,z4,z5,z6,z1438])],[(0,[z1,z32,z105,z2,z4,z5]),(0,[z366,z2,z3,z154,z5,z6])],[(0,[z97,z7,z2,z3,z203,z6]),(0,[z2,z501,z4,z5,z18,z6])],[(0,[z97,z2,z3,z644,z5,z6]),(0,[z65,z7,z224,z2,z3,z5])],[(0,[z1,z536,z2,z3,z4,z5]),(0,[z7,z2,z3,z68,z1439,z6]),(0,[z7,z2,z36,z3,z5,z6]),(0,[z7,z2,z78,z25,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1440]),(0,[z124,z7,z3,z104,z4,z6]),(0,[z201,z180,z2,z3,z5,z6])],[(0,[z7,z1441,z2,z3,z4,z5]),(0,[z1,z201,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z1442,z6])],[(0,[z7,z2,z3,z4,z5,z1443]),(0,[z1,z2,z3,z4,z139,z6]),(0,[z7,z2,z11,z3,z22,z6]),(1,[z2,z3,z4,z1018,z5])],[(0,[z2,z3,z213,z5,z18,z6]),(0,[z7,z183,z2,z4,z5,z6])],[(0,[z2,z1444,z3,z4,z5,z6])],[(0,[z1445,z7,z2,z3,z4,z6]),(0,[z126,z2,z3,z134,z285,z6]),(0,[z7,z2,z3,z859,z18,z6]),(0,[z2,z3,z4,z1018,z5,z6])],[(0,[z124,z7,z398,z3,z4,z5]),(0,[z7,z2,z3,z1446,z5,z6]),(0,[z2,z3,z68,z4,z18,z6]),(1,[z7,z248,z173,z3,z5]),(0,[z212,z62,z7,z2,z4,z6])],[(0,[z9,z7,z207,z3,z5,z6]),(0,[z7,z754,z2,z3,z5,z6]),(0,[z7,z66,z242,z2,z3,z5]),(0,[z7,z2,z235,z3,z25,z6])],[(0,[z7,z66,z2,z3,z881,z6]),(0,[z35,z7,z242,z4,z5,z6])],[(0,[z126,z2,z3,z333,z5,z6])],[(0,[z1,z98,z3,z21,z4,z5]),(0,[z1447,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z67,z6,z715]),(0,[z7,z84,z2,z3,z5,z931])],[(0,[z1448,z2,z3,z4,z5,z6])],[],[(0,[z153,z7,z164,z2,z3,z5]),(0,[z2,z3,z25,z5,z18,z6]),(0,[z7,z2,z3,z4,z1449,z6]),(0,[z382,z2,z3,z4,z139,z6])],[(0,[z2,z3,z4,z5,z6,z1450]),(0,[z7,z2,z11,z213,z92,z6])],[(0,[z1451,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z5,z6,z1452]),(0,[z850,z2,z3,z4,z386,z5])],[(0,[z7,z398,z3,z211,z4,z5]),(0,[z7,z242,z24,z3,z4,z5])]],
   [[(0,[z7,z2,z3,z4,z1453,z5]),(0,[z1454,z7,z2,z3,z4,z5]),(0,[z7,z2,z53,z272,z4,z5]),(0,[z62,z7,z2,z3,z22,z6]),(0,[z7,z66,z2,z3,z563,z6])],[(0,[z174,z138,z3,z4,z5,z6]),(0,[z7,z3,z211,z25,z5,z6]),(0,[z97,z2,z3,z5,z6,z19]),(0,[z2,z3,z4,z5,z1455,z6]),(0,[z142,z7,z66,z2,z3,z6]),(0,[z7,z66,z2,z5,z6,z329])],[(0,[z7,z84,z2,z3,z5,z643])],[(0,[z7,z173,z3,z462,z5,z6]),(0,[z248,z2,z3,z264,z4,z5]),(0,[z7,z84,z2,z78,z5,z6])],[(0,[z7,z3,z4,z5,z1456,z6]),(0,[z7,z2,z3,z1457,z4,z6]),(0,[z7,z66,z98,z3,z5,z46]),(0,[z2,z3,z4,z261,z6,z209])],[(0,[z7,z2,z3,z4,z5,z1458]),(0,[z7,z2,z3,z4,z5,z1459]),(0,[z7,z2,z1460,z3,z5,z6]),(0,[z7,z32,z2,z4,z139,z73]),(0,[z954,z2,z3,z150,z5,z6])],[(0,[z7,z105,z24,z4,z5,z6])],[(0,[z7,z360,z146,z4,z5,z6])],[(0,[z16,z2,z3,z4,z120,z5]),(0,[z516,z2,z3,z4,z110,z6]),(0,[z7,z178,z2,z4,z5,z329]),(0,[z7,z3,z4,z5,z6,z1461]),(0,[z7,z32,z2,z83,z5,z73])],[(0,[z7,z2,z3,z4,z5,z1462]),(0,[z123,z7,z66,z2,z110,z6]),(0,[z1,z522,z2,z3,z4,z5]),(0,[z7,z2,z3,z948,z5,z6]),(0,[z9,z7,z2,z501,z5,z6]),(0,[z65,z342,z2,z3,z5,z6])],[],[(0,[z3,z4,z5,z128,z18,z6]),(0,[z7,z258,z2,z3,z111,z5]),(0,[z2,z119,z3,z4,z5,z18]),(0,[z7,z70,z4,z5,z279,z6])],[(0,[z1,z2,z3,z25,z5,z18]),(0,[z1,z2,z3,z67,z25,z6])],[(0,[z15,z2,z3,z333,z5,z6]),(0,[z7,z66,z3,z5,z128,z6]),(0,[z1,z7,z2,z3,z4,z203])],[(0,[z7,z164,z2,z42,z3,z4]),(0,[z2,z3,z4,z5,z6,z1463])],[(0,[z126,z7,z2,z3,z5,z315]),(0,[z7,z66,z2,z3,z103,z6]),(0,[z71,z7,z4,z6,z329,z60])],[(0,[z1464,z7,z2,z3,z5,z6]),(0,[z2,z3,z333,z593,z5,z6])],[(0,[z7,z2,z3,z1465,z5,z6]),(0,[z97,z1,z2,z3,z5,z149]),(0,[z1,z523,z2,z3,z4,z6]),(0,[z71,z3,z4,z6,z294,z60])],[(0,[z2,z3,z1371,z5,z18,z6]),(0,[z2,z3,z4,z5,z6,z1466])],[(0,[z7,z66,z2,z3,z682,z6]),(0,[z7,z2,z3,z4,z5,z1467]),(0,[z7,z1468,z2,z3,z4,z5]),(0,[z62,z7,z2,z4,z5,z220])],[(0,[z1,z66,z2,z49,z3,z5]),(0,[z7,z2,z3,z1469,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1470])],[(0,[z190,z15,z138,z3,z4,z6]),(0,[z126,z558,z2,z3,z5,z6]),(0,[z7,z173,z374,z3,z5,z6]),(0,[z63,z70,z2,z4,z5,z6])],[(0,[z7,z2,z1471,z3,z5,z6]),(0,[z2,z3,z4,z5,z297,z18]),(0,[z1,z2,z3,z377,z4,z5]),(0,[z609,z7,z2,z85,z5,z6]),(0,[z1472,z2,z3,z4,z5,z6]),(0,[z7,z1473,z2,z3,z4,z5])],[(0,[z2,z3,z1474,z5,z18,z6]),(0,[z7,z2,z3,z1475,z4,z6]),(0,[z267,z7,z66,z2,z5,z6]),(0,[z62,z7,z2,z4,z220,z14])],[(0,[z7,z2,z3,z4,z5,z1476]),(0,[z7,z2,z3,z4,z1477,z6])],[],[(0,[z71,z1,z98,z3,z4,z5]),(0,[z1,z2,z3,z4,z664,z5]),(0,[z366,z2,z235,z3,z4,z6]),(0,[z7,z2,z3,z5,z6,z1478]),(0,[z7,z2,z1479,z3,z4,z6]),(0,[z7,z2,z3,z99,z40,z5])],[(0,[z2,z3,z457,z4,z18,z6]),(0,[z7,z1480,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1481]),(0,[z62,z1,z2,z3,z4,z27]),(0,[z3,z4,z5,z18,z6,z250])],[(0,[z7,z173,z2,z3,z456,z6]),(0,[z7,z258,z2,z3,z4,z5]),(0,[z1,z98,z121,z3,z4,z5]),(0,[z7,z2,z3,z1482,z4,z6]),(0,[z7,z2,z1483,z3,z5,z6]),(0,[z7,z70,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z1484,z6]),(0,[z131,z66,z2,z160,z5,z6]),(0,[z7,z4,z5,z323,z279,z6])]],
   [[(1,[z2,z3,z4,z883,z6]),(0,[z7,z2,z4,z5,z6,z1485]),(0,[z7,z66,z2,z3,z630,z6])],[(0,[z1,z174,z2,z3,z4,z5]),(0,[z98,z3,z4,z5,z209,z46])],[(0,[z7,z2,z3,z1486,z5,z6]),(0,[z710,z2,z3,z4,z5,z6])],[(0,[z7,z2,z42,z3,z884,z6]),(0,[z1,z2,z3,z4,z5,z642]),(0,[z2,z3,z411,z264,z4,z6]),(0,[z2,z179,z3,z25,z5,z6])],[(1,[z7,z3,z4,z5,z782]),(0,[z322,z2,z3,z13,z5,z6])],[(0,[z1142,z242,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z1487,z6])],[(0,[z835,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z5,z6,z19]),(0,[z7,z66,z2,z3,z288,z6]),(0,[z1,z2,z3,z4,z662,z5]),(0,[z342,z2,z3,z5,z6,z352])],[(0,[z7,z2,z3,z4,z1488,z6]),(0,[z1,z2,z1268,z3,z4,z5]),(0,[z35,z7,z679,z4,z5,z6]),(0,[z62,z7,z2,z4,z481,z6])],[(0,[z7,z2,z3,z4,z6,z1489]),(0,[z7,z2,z3,z1490,z5,z6]),(0,[z1,z218,z3,z4,z5,z6]),(0,[z2,z3,z859,z18,z6,z19]),(0,[z7,z66,z2,z235,z3,z6]),(0,[z7,z32,z2,z83,z4,z5]),(1,[z7,z32,z2,z4,z139])],[(0,[z7,z3,z4,z45,z417,z6]),(0,[z1491,z7,z2,z3,z5,z6]),(0,[z1492,z2,z3,z4,z5,z6])],[(0,[z131,z398,z2,z3,z4,z5]),(0,[z7,z2,z3,z1493,z5,z6]),(0,[z0,z2,z3,z4,z368,z6]),(0,[z7,z2,z3,z4,z6,z715]),(0,[z7,z3,z25,z5,z6,z1438])],[(0,[z62,z7,z2,z4,z560,z6]),(0,[z7,z2,z3,z4,z6,z1494])],[(0,[z3,z4,z5,z18,z6,z1077]),(0,[z7,z183,z2,z154,z5,z6])],[(0,[z190,z15,z3,z4,z5,z6]),(0,[z140,z2,z3,z4,z110,z6]),(0,[z2,z3,z4,z554,z288,z5]),(0,[z48,z1,z2,z3,z4,z5]),(0,[z1,z66,z32,z2,z3,z5]),(0,[z7,z66,z438,z2,z3,z6])],[(0,[z7,z2,z3,z435,z110,z6]),(0,[z7,z3,z4,z5,z6,z55]),(0,[z7,z66,z2,z3,z157,z6])],[(0,[z97,z66,z2,z3,z110,z6]),(0,[z7,z2,z3,z1495,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1496]),(0,[z1,z2,z3,z4,z5,z660]),(0,[z1497,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z1498,z5,z6]),(0,[z7,z89,z2,z3,z213,z6]),(0,[z7,z425,z2,z3,z5,z512])],[(0,[z180,z2,z3,z4,z5,z6]),(0,[z477,z3,z4,z5,z18,z6]),(0,[z7,z3,z928,z54,z5,z6]),(0,[z7,z2,z3,z928,z5,z6])],[(0,[z7,z2,z3,z4,z1499,z6])],[(0,[z1,z176,z2,z3,z4,z5]),(0,[z12,z219,z2,z3,z4,z5]),(0,[z2,z3,z25,z1018,z5,z6])],[(0,[z302,z2,z4,z5,z6,z329]),(0,[z1500,z2,z3,z4,z5,z6])],[(0,[z1,z66,z2,z3,z6,z193]),(0,[z35,z7,z173,z85,z5,z6]),(0,[z7,z2,z1501,z4,z5,z6]),(0,[z7,z2,z429,z3,z261,z6]),(0,[z7,z1502,z2,z3,z5,z6])],[(0,[z97,z2,z3,z47,z5,z6]),(0,[z71,z7,z3,z4,z317,z6]),(0,[z1503,z2,z3,z4,z5,z6]),(0,[z1366,z2,z3,z25,z5,z6])],[(0,[z1504,z7,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1505]),(0,[z740,z7,z2,z4,z5,z6]),(0,[z71,z302,z3,z4,z5,z6]),(0,[z823,z219,z2,z3,z5,z6]),(0,[z224,z2,z3,z223,z4,z5]),(0,[z545,z7,z66,z2,z3,z6])],[(0,[z15,z164,z138,z3,z4,z5]),(0,[z7,z1506,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z554,z6]),(0,[z1,z2,z3,z4,z261,z6]),(0,[z7,z2,z3,z1507,z5,z6])],[(0,[z7,z66,z2,z3,z6,z37])],[(0,[z7,z2,z3,z1508,z5,z6]),(1,[z2,z3,z859,z18,z6]),(0,[z2,z3,z51,z68,z4,z6]),(0,[z7,z1509,z2,z3,z4,z6]),(0,[z7,z1510,z2,z3,z261,z6])],[(0,[z7,z98,z3,z4,z261,z46]),(0,[z7,z98,z429,z3,z5,z6])],[(0,[z7,z1511,z2,z3,z5,z6]),(0,[z71,z7,z3,z4,z5,z162]),(0,[z212,z62,z7,z3,z4,z6])],[(0,[z2,z34,z3,z4,z120,z5]),(0,[z31,z2,z3,z4,z27,z5]),(0,[z2,z3,z4,z5,z1068,z220]),(0,[z63,z2,z4,z5,z323,z6])]],
   [[(0,[z7,z2,z3,z4,z1512,z6])],[(0,[z2,z3,z4,z5,z1455,z162]),(0,[z7,z44,z3,z234,z45,z6])],[(0,[z35,z7,z52,z25,z5,z6])],[(0,[z1,z2,z3,z4,z5,z19])],[(0,[z62,z215,z7,z2,z4,z6]),(0,[z71,z1,z3,z4,z6,z60])],[(0,[z7,z2,z3,z213,z5,z6])],[(0,[z322,z2,z3,z4,z5,z6]),(0,[z2,z1513,z3,z4,z5,z6]),(0,[z427,z7,z173,z3,z5,z6]),(0,[z7,z66,z2,z1236,z5,z6]),(0,[z7,z66,z2,z3,z386,z6])],[(0,[z7,z2,z3,z1514,z5,z6]),(0,[z2,z3,z4,z5,z6,z1515])],[(0,[z0,z472,z2,z3,z4,z6])],[(0,[z15,z66,z2,z3,z17,z6]),(0,[z7,z2,z424,z3,z104,z6]),(0,[z7,z258,z3,z4,z5,z128]),(0,[z7,z2,z3,z1474,z5,z6]),(0,[z1,z2,z3,z260,z5,z6]),(0,[z1,z66,z2,z3,z5,z149]),(0,[z1516,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z276,z5]),(0,[z1,z2,z179,z3,z4,z5]),(0,[z7,z523,z173,z2,z3,z6]),(0,[z7,z66,z44,z3,z45,z6]),(0,[z148,z2,z49,z4,z5,z102]),(0,[z7,z2,z3,z150,z5,z6]),(0,[z7,z2,z3,z1517,z4,z6])],[(0,[z7,z66,z2,z3,z257,z6]),(0,[z2,z3,z4,z288,z5,z18]),(0,[z7,z66,z2,z3,z379,z6])],[(0,[z108,z3,z514,z4,z5,z6]),(0,[z1,z66,z2,z3,z17,z6]),(0,[z267,z7,z2,z4,z5,z6]),(0,[z7,z44,z3,z25,z45,z6]),(0,[z7,z2,z235,z4,z6,z287])],[(0,[z1,z2,z655,z3,z4,z5])],[(1,[z71,z302,z3,z4,z6])],[(0,[z35,z1,z52,z4,z5,z6]),(0,[z7,z2,z3,z1518,z5,z6])],[(0,[z366,z2,z3,z25,z5,z6])],[(0,[z0,z526,z2,z3,z4,z6]),(0,[z97,z2,z3,z111,z5,z6]),(0,[z273,z2,z345,z4,z5,z6])],[(0,[z15,z3,z4,z206,z5,z6]),(0,[z1,z2,z4,z5,z6,z346]),(0,[z35,z180,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z303]),(0,[z7,z2,z1519,z4,z5,z6]),(0,[z0,z192,z2,z3,z4,z6]),(0,[z1,z2,z3,z943,z5,z6]),(0,[z156,z2,z3,z51,z4,z6]),(0,[z1520,z2,z3,z4,z5,z6])],[(0,[z35,z7,z463,z4,z5,z6]),(0,[z1521,z2,z3,z4,z5,z6]),(1,[z7,z32,z2,z83,z5])],[(0,[z7,z2,z49,z4,z5,z102]),(0,[z7,z2,z3,z1522,z5,z6])],[(0,[z7,z66,z2,z3,z110,z6]),(0,[z132,z2,z3,z378,z5,z6]),(0,[z2,z501,z264,z4,z5,z6]),(0,[z31,z90,z2,z3,z4,z5]),(0,[z7,z2,z3,z339,z5,z6])],[(0,[z131,z2,z932,z4,z5,z6]),(0,[z1523,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z1210,z4,z6]),(0,[z2,z3,z1524,z4,z5,z6]),(0,[z7,z2,z3,z272,z4,z5]),(0,[z1270,z2,z3,z4,z5,z6]),(0,[z1402,z2,z3,z25,z5,z6])],[(0,[z1,z3,z211,z4,z5,z6]),(0,[z2,z3,z333,z5,z6,z155]),(0,[z2,z3,z1297,z5,z18,z6]),(0,[z7,z2,z3,z246,z4,z6])],[(0,[z2,z3,z4,z5,z18,z315]),(0,[z267,z2,z4,z5,z18,z6])],[(0,[z1,z2,z3,z4,z5,z125]),(0,[z7,z98,z3,z4,z5,z594]),(0,[z62,z7,z2,z3,z339,z6])],[(0,[z131,z2,z345,z4,z5,z6]),(0,[z7,z66,z2,z476,z3,z5]),(0,[z7,z2,z3,z4,z6,z1525]),(0,[z71,z267,z7,z4,z5,z6]),(0,[z66,z219,z2,z3,z5,z6]),(0,[z7,z2,z85,z188,z5,z6]),(0,[z212,z7,z4,z92,z5,z6])],[(0,[z16,z355,z2,z3,z5,z6]),(0,[z7,z2,z3,z1526,z4,z6]),(0,[z7,z2,z3,z4,z1527,z5]),(0,[z788,z7,z3,z4,z5,z6]),(0,[z30,z2,z3,z272,z4,z5]),(0,[z1528,z7,z2,z4,z5,z6]),(0,[z1146,z2,z3,z4,z5,z6]),(0,[z1406,z2,z3,z25,z5,z6])],[(0,[z131,z2,z424,z3,z5,z6]),(0,[z1,z66,z2,z3,z4,z27])],[(0,[z7,z474,z2,z3,z25,z5]),(0,[z71,z108,z7,z66,z3,z6]),(0,[z7,z2,z3,z4,z6,z1529]),(0,[z1,z2,z3,z25,z40,z5]),(0,[z7,z66,z2,z3,z203,z6])]],
   [[(0,[z398,z2,z3,z4,z5,z18]),(0,[z2,z3,z1530,z4,z5,z6]),(0,[z7,z2,z3,z1531,z5,z6]),(0,[z1532,z2,z3,z4,z5,z6]),(0,[z66,z2,z3,z5,z6,z1515])],[],[(0,[z15,z121,z3,z4,z5,z6]),(0,[z7,z1533,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1534]),(0,[z1,z2,z3,z4,z203,z6]),(0,[z2,z3,z150,z5,z18,z6]),(0,[z7,z2,z3,z299,z25,z5])],[(0,[z35,z1,z98,z3,z4,z5]),(0,[z7,z1535,z2,z4,z5,z6])],[(0,[z7,z2,z3,z1536,z5,z6]),(0,[z7,z66,z2,z3,z247,z6]),(0,[z1,z84,z2,z3,z5,z149]),(0,[z7,z2,z1283,z4,z5,z6])],[(0,[z7,z2,z1537,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1538]),(0,[z218,z7,z3,z67,z4,z6]),(0,[z71,z7,z66,z2,z3,z6])],[(0,[z238,z2,z3,z4,z5,z6]),(0,[z62,z7,z66,z105,z2,z6])],[(0,[z7,z2,z3,z1439,z5,z6]),(0,[z7,z66,z2,z49,z5,z102])],[(0,[z201,z7,z2,z3,z5,z6]),(0,[z7,z2,z4,z5,z6,z1539]),(0,[z7,z3,z246,z4,z6,z74])],[(0,[z7,z2,z3,z4,z1540,z6]),(0,[z7,z2,z3,z4,z5,z1541]),(0,[z156,z2,z3,z4,z18,z6])],[(0,[z831,z190,z7,z2,z3,z6]),(0,[z33,z1,z2,z3,z25,z5]),(0,[z31,z2,z49,z3,z4,z5]),(0,[z7,z2,z3,z1542,z4,z6]),(0,[z7,z1543,z3,z4,z5,z6]),(0,[z1544,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z1545,z5,z6]),(0,[z66,z16,z2,z3,z17,z6]),(0,[z1546,z7,z2,z3,z5,z6])],[(0,[z190,z1,z2,z3,z4,z6]),(0,[z190,z7,z164,z2,z3,z4]),(0,[z174,z2,z3,z333,z5,z6]),(0,[z7,z66,z2,z527,z3,z6]),(0,[z31,z32,z2,z3,z4,z5])],[(0,[z35,z15,z131,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1547]),(0,[z7,z2,z3,z1548,z5,z6]),(0,[z165,z7,z66,z2,z3,z6]),(0,[z342,z2,z3,z67,z25,z6])],[(0,[z2,z3,z134,z356,z5,z6]),(0,[z2,z3,z4,z261,z18,z6]),(0,[z9,z30,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1549]),(0,[z7,z66,z2,z569,z3,z6]),(0,[z7,z1550,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z630,z5]),(0,[z7,z3,z25,z5,z6,z55]),(0,[z7,z66,z2,z11,z92,z6])],[(0,[z7,z173,z3,z54,z5,z6]),(0,[z302,z2,z3,z25,z5,z6]),(0,[z1421,z2,z3,z25,z5,z6])],[(0,[z2,z3,z725,z47,z5,z6]),(0,[z0,z218,z7,z3,z4,z6]),(0,[z7,z44,z2,z1403,z3,z6]),(1,[z7,z224,z2,z85,z5]),(0,[z1551,z7,z3,z4,z5,z6])],[(0,[z7,z66,z523,z2,z3,z6]),(0,[z7,z1552,z3,z4,z5,z6])],[(1,[z123,z7,z66,z2,z6]),(0,[z1,z2,z519,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z28]),(0,[z7,z2,z3,z4,z1553,z6]),(0,[z735,z2,z3,z4,z5,z6]),(0,[z7,z360,z3,z4,z5,z6]),(0,[z405,z7,z523,z2,z3,z6]),(0,[z212,z7,z3,z13,z5,z6])],[(0,[z1,z2,z3,z4,z5,z29]),(0,[z7,z32,z568,z2,z4,z5]),(0,[z7,z2,z114,z118,z5,z6]),(0,[z56,z2,z3,z5,z6,z61])],[(0,[z267,z7,z178,z2,z4,z5])],[(0,[z2,z3,z411,z4,z18,z6])],[(0,[z227,z7,z2,z42,z4,z6]),(0,[z12,z2,z3,z4,z5,z18]),(0,[z201,z7,z2,z3,z68,z6]),(0,[z7,z66,z2,z3,z634,z6]),(0,[z7,z2,z3,z25,z286,z6])],[(0,[z1082,z2,z3,z4,z5,z6]),(0,[z302,z178,z2,z3,z4,z5]),(0,[z7,z84,z2,z3,z246,z149]),(0,[z7,z84,z2,z3,z203,z6])],[(0,[z2,z3,z4,z5,z6,z294]),(0,[z7,z2,z3,z4,z1554,z6]),(0,[z1,z2,z3,z13,z5,z6]),(0,[z7,z66,z1085,z2,z3,z6])],[],[(0,[z7,z300,z3,z4,z5,z6]),(0,[z351,z26,z2,z3,z4,z5]),(0,[z7,z3,z395,z4,z6,z250])],[(0,[z15,z227,z2,z4,z5,z6]),(0,[z131,z2,z160,z4,z5,z6]),(0,[z1555,z2,z3,z4,z5,z6])],[(0,[z382,z566,z3,z4,z5,z6]),(0,[z1556,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z333,z5,z110,z6]),(0,[z1,z477,z3,z4,z5,z6]),(0,[z178,z2,z3,z4,z5,z18]),(0,[z1432,z2,z3,z25,z5,z6]),(0,[z267,z7,z44,z2,z4,z6])],[(0,[z1,z227,z2,z4,z5,z6]),(0,[z1,z2,z42,z3,z4,z6]),(0,[z566,z3,z4,z5,z18,z6]),(0,[z7,z3,z1557,z4,z5,z6])],[(0,[z1,z1491,z2,z3,z5,z6]),(0,[z12,z2,z3,z5,z18,z19]),(0,[z35,z201,z7,z52,z5,z6]),(0,[z7,z183,z26,z2,z4,z5])],[(0,[z397,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z1558,z5,z6])],[],[(0,[z1,z124,z3,z4,z5,z6]),(0,[z10,z2,z3,z333,z5,z6]),(0,[z1262,z7,z2,z3,z5,z6]),(0,[z9,z7,z3,z5,z6,z361]),(0,[z71,z7,z2,z3,z339,z6]),(0,[z7,z66,z224,z2,z3,z5])],[(0,[z7,z248,z2,z3,z4,z5])],[(0,[z1,z2,z372,z3,z4,z5]),(0,[z267,z302,z2,z4,z5,z6]),(0,[z7,z2,z3,z1300,z5,z6])],[(0,[z97,z2,z449,z3,z5,z6]),(0,[z1,z66,z2,z3,z368,z6]),(0,[z1410,z2,z3,z5,z18,z6]),(0,[z7,z2,z3,z6,z715,z193]),(0,[z1559,z2,z3,z4,z5,z6])],[(0,[z843,z7,z2,z4,z5,z6]),(0,[z2,z3,z59,z5,z6,z294]),(0,[z7,z2,z3,z1560,z5,z6])],[(0,[z66,z2,z3,z554,z18,z6]),(0,[z170,z2,z3,z25,z5,z6])],[(0,[z7,z2,z3,z1561,z5,z6]),(0,[z30,z248,z2,z3,z4,z5]),(0,[z7,z2,z4,z203,z6,z346])],[(0,[z1562,z7,z2,z3,z4,z6]),(0,[z7,z66,z2,z3,z307,z6]),(0,[z32,z2,z4,z5,z18,z73]),(0,[z267,z7,z2,z4,z5,z162])],[(0,[z7,z2,z1563,z3,z5,z6]),(0,[z7,z2,z3,z4,z1564,z6]),(0,[z7,z3,z928,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z358])],[(0,[z7,z84,z2,z3,z5,z29]),(1,[z66,z2,z3,z386,z6])],[(0,[z259,z2,z3,z246,z4,z6])],[(0,[z7,z2,z3,z1565,z5,z6]),(0,[z7,z2,z4,z5,z6,z329]),(0,[z7,z1566,z3,z4,z5,z6])],[(0,[z1,z464,z2,z3,z4,z5]),(1,[z2,z3,z25,z1018,z5])],[(0,[z1048,z2,z3,z5,z18,z6]),(0,[z7,z2,z3,z1567,z5,z6]),(0,[z63,z66,z2,z3,z5,z6]),(0,[z342,z2,z3,z5,z6,z149])],[(0,[z7,z2,z85,z299,z118,z5]),(0,[z7,z2,z3,z83,z139,z6]),(0,[z7,z1208,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z1568,z6]),(0,[z1,z242,z2,z3,z4,z5]),(0,[z66,z2,z3,z5,z6,z294]),(0,[z7,z1569,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z395,z6])],[(0,[z474,z219,z2,z3,z4,z5]),(0,[z7,z2,z3,z1570,z5,z6]),(0,[z2,z3,z281,z1170,z4,z5]),(0,[z1571,z2,z3,z4,z5,z6])],[(0,[z2,z932,z160,z4,z5,z6]),(0,[z7,z258,z94,z2,z3,z5]),(0,[z156,z7,z2,z3,z25,z6]),(0,[z7,z248,z2,z53,z4,z5]),(0,[z7,z2,z3,z1572,z4,z6]),(0,[z7,z2,z235,z3,z4,z6]),(0,[z2,z3,z299,z708,z4,z5]),(0,[z7,z2,z1573,z4,z5,z6]),(0,[z342,z2,z3,z99,z5,z6])],[(0,[z1574,z2,z3,z4,z5,z6]),(0,[z7,z1575,z2,z3,z5,z6])],[],[],[(0,[z7,z66,z2,z3,z632,z6]),(0,[z7,z2,z429,z3,z5,z6])],[(0,[z2,z476,z3,z4,z5,z18]),(0,[z91,z2,z4,z5,z640,z6]),(0,[z148,z98,z2,z3,z4,z5]),(0,[z850,z7,z2,z3,z25,z5])],[(0,[z7,z2,z3,z881,z110,z6]),(0,[z10,z2,z576,z3,z4,z6]),(0,[z242,z2,z3,z51,z4,z5]),(0,[z2,z4,z5,z6,z294,z329]),(0,[z7,z84,z3,z5,z74,z149])],[(0,[z1,z2,z3,z4,z232,z5]),(0,[z7,z2,z1576,z4,z5,z6])],[(0,[z7,z3,z1577,z4,z5,z6]),(0,[z1,z2,z3,z1015,z5,z6]),(0,[z7,z2,z4,z5,z1578,z6]),(0,[z7,z2,z59,z5,z6,z329]),(0,[z850,z2,z3,z25,z386,z5])],[(0,[z30,z66,z2,z3,z5,z6]),(0,[z7,z1510,z2,z3,z5,z6])]],
   [[(0,[z7,z98,z3,z4,z5,z46]),(0,[z7,z26,z3,z4,z5,z106])],[(0,[z397,z131,z2,z160,z4,z6]),(0,[z10,z2,z3,z4,z426,z6])],[(0,[z7,z1579,z2,z3,z5,z6]),(0,[z2,z4,z5,z18,z6,z924]),(0,[z1580,z2,z3,z4,z5,z6]),(0,[z7,z66,z2,z3,z411,z6]),(0,[z62,z7,z2,z119,z4,z14]),(0,[z1581,z7,z3,z4,z5,z6])],[(0,[z7,z2,z1582,z4,z5,z6]),(0,[z7,z44,z2,z3,z435,z6]),(0,[z2,z3,z394,z5,z18,z6])],[(0,[z7,z2,z3,z4,z5,z1583])],[(0,[z397,z2,z34,z3,z4,z6]),(0,[z322,z2,z119,z3,z4,z5])],[(0,[z7,z105,z24,z25,z5,z6]),(0,[z322,z2,z3,z4,z5,z220])],[(0,[z2,z3,z4,z5,z1584,z6])],[(0,[z382,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z730])],[(0,[z7,z2,z3,z1585,z5,z6]),(0,[z1,z173,z2,z3,z40,z5]),(0,[z156,z7,z105,z2,z4,z6]),(0,[z7,z2,z3,z1586,z5,z6]),(0,[z7,z98,z679,z3,z4,z5]),(0,[z7,z66,z440,z2,z3,z6])],[(0,[z7,z248,z2,z501,z4,z5]),(0,[z7,z66,z2,z53,z5,z6]),(0,[z1397,z66,z2,z3,z5,z6])],[(0,[z342,z2,z3,z260,z5,z6])],[(0,[z7,z66,z2,z5,z196,z6]),(0,[z1,z2,z3,z68,z4,z6]),(0,[z1400,z66,z2,z3,z5,z6])],[(0,[z153,z2,z3,z5,z18,z6]),(1,[z0,z218,z3,z4,z6]),(0,[z7,z2,z49,z661,z4,z5]),(0,[z3,z4,z5,z6,z74,z419])],[(0,[z0,z2,z3,z4,z682,z6]),(0,[z7,z922,z2,z3,z4,z6]),(0,[z7,z2,z3,z1587,z5,z6]),(0,[z7,z3,z1588,z4,z5,z6])],[(0,[z7,z2,z3,z4,z1334,z6]),(0,[z3,z4,z5,z6,z250,z445])],[(0,[z7,z66,z515,z2,z3,z6]),(0,[z1101,z7,z2,z3,z5,z6]),(0,[z66,z2,z1444,z3,z5,z6])],[(0,[z2,z4,z5,z18,z6,z346]),(0,[z180,z24,z3,z4,z5,z6]),(0,[z1589,z2,z3,z4,z5,z6]),(0,[z7,z32,z2,z4,z5,z73])],[(0,[z284,z2,z3,z333,z5,z6]),(0,[z7,z117,z2,z85,z118,z6])],[(0,[z2,z3,z134,z448,z5,z6]),(0,[z2,z3,z5,z18,z759,z6])],[(0,[z7,z2,z3,z4,z5,z1590]),(0,[z7,z300,z70,z4,z5,z6])],[(0,[z392,z2,z3,z4,z17,z6]),(0,[z44,z3,z4,z45,z18,z6]),(0,[z7,z2,z3,z1591,z5,z6]),(0,[z749,z7,z66,z2,z5,z6])],[(0,[z7,z66,z164,z2,z3,z5]),(0,[z124,z91,z7,z4,z5,z6]),(0,[z7,z24,z535,z4,z5,z6]),(0,[z84,z2,z3,z5,z419,z149])],[(0,[z1,z94,z2,z3,z5,z6])],[(0,[z126,z2,z3,z386,z5,z6])],[(0,[z190,z15,z2,z3,z4,z6]),(0,[z2,z3,z111,z386,z5,z6]),(0,[z1,z66,z2,z3,z27,z5])],[(0,[z131,z2,z4,z467,z5,z6]),(0,[z919,z397,z7,z2,z3,z6]),(0,[z7,z298,z2,z3,z25,z6]),(0,[z1,z2,z78,z4,z5,z149]),(0,[z7,z117,z224,z2,z3,z4]),(0,[z7,z70,z2,z4,z27,z57])],[(0,[z1,z2,z3,z104,z4,z6]),(0,[z2,z3,z4,z5,z6,z1592])],[(0,[z156,z180,z2,z3,z4,z6]),(0,[z2,z3,z25,z5,z6,z294])],[(0,[z7,z2,z1593,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z512])],[(0,[z7,z2,z3,z4,z5,z1594]),(0,[z271,z1,z2,z3,z4,z5]),(0,[z7,z66,z2,z501,z5,z6]),(0,[z7,z66,z2,z3,z325,z6]),(0,[z7,z70,z2,z25,z5,z6])],[(0,[z218,z7,z66,z2,z3,z6]),(0,[z1,z2,z253,z3,z4,z5])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 32 1024 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 456) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 456).take 462) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 918).take 459) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1377).take 226) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1603)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [456, 462, 459, 226] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 99).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 203).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 311).take 105).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 416).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 515).take 102).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 617).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 723).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 834).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc9 : chunkOK 5 ((bkB.flatten.drop 930).take 94).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [99, 104, 108, 105, 99, 102, 106, 111, 96, 94] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_cons pc9 (windowsF_nil pcend))))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_93376

theorem PEqualNP.Outside.L_meta_93376 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3900735616 * 2 ^ 32 + 2281734144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3900735616 * 2 ^ 32 + 2281734144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93376.solve