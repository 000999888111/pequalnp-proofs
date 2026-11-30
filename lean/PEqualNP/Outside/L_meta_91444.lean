import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91444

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
  Nat.testBit (3901267968 * 2 ^ 32 + 3363864576) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x210003b6ede0eeea#64 ++ 0x9108001db76f0777#64 ++ 0xeedd87ffffe1ffef#64 ++ 0xef76ec3fffff0fff#64 : BitVec 256),
   (0x10a8b85b7c0f7766#64 ++ 0x488545c2dbe07bbb#64 ++ 0xf7eff87ffc3ffff7#64 ++ 0xbfbf7fc3ffe1ffff#64 : BitVec 256),
   (0x8862dd8e16f61ba1#64 ++ 0xc44316ec70b7b0dd#64 ++ 0xfb7eff8e1ffe1ffa#64 ++ 0xf7dbf7fc70fff0ff#64 : BitVec 256),
   (0x84196ef01b7ba1c0#64 ++ 0x3c20cb7780dbdd0e#64 ++ 0x7bf7fff01fffe1fc#64 ++ 0xfbdfbfff80ffff0f#64 : BitVec 256),
   (0x7c07f7eda03ddc00#64 ++ 0x03e03fbf6d01eee0#64 ++ 0xbfbbffffe03ffe1f#64 ++ 0x3dfddfffff01fff0#64 : BitVec 256),
   (0x03ffff7fdf800000#64 ++ 0x001ffffbfefc0000#64 ++ 0x3c3cffffffc0001f#64 ++ 0xc1e1e7fffffe0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x10a8b85b7c0f7766 0x488545c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1 : W := mkw 0x200000802060eeea 0x9100000401030777 0xc2c100000021ffe0 0x2e16080000010fff

def z2 : W := mkw 0x210003b6ede0eeea 0x9108001db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z3 : W := mkw 0x7c07f7eda03ddc00 0x03e03fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z4 : W := mkw 0x8060080216c203a1 0xc403004010b6101d 0x404400001fc001e0 0xc202200000fe000f

def z5 : W := mkw 0x84196ef01b7ba1c0 0x3c20cb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z6 : W := mkw 0x8862dd8e16f61ba1 0xc44316ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z7 : W := mkw 0x0007f76d80000000 0x00003fbb6c000000 0x3c38ffffe000001f 0x01e1c7ffff000000

def z8 : W := mkw 0x7fffffffffbddc00 0x03fffffffffdeee0 0xbfbffffffffffe1f 0xfdfdfffffffffff0

def z9 : W := mkw 0x01a8bb7fdd800000 0x000d45dbfeec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z10 : W := mkw 0x00a808125c022366 0x4805404092e0111b 0x404400001c0001e0 0x8202200000e0000f

def z11 : W := mkw 0x03ffff7fdf800000 0x001ffffbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z12 : W := mkw 0x8842d58c02f41881 0x844216ac6017a0c4 0xbb3aff8e03fe1e1a 0x75d9d7fc701ff0f0

def z13 : W := mkw 0x1088205168096446 0x088441028b404b22 0x04810071e001e005 0x082408038f000f00

def z14 : W := mkw 0xfd67ffffffffffeb 0xd7eb3fffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z15 : W := mkw 0x1008b859380f7540 0x088045c2c9c07baa 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z16 : W := mkw 0x13ffff7fff8f7766 0x489ffffbfffc7bbb 0xffffffffffffffff 0xffffffffffffffff

def z17 : W := mkw 0x0000001068006442 0x0000000083400322 0x04810071e001e005 0x082408038f000f00

def z18 : W := mkw 0x8862dd8c12f61981 0xc44316ec6097b0cc 0x19327f8003de0018 0x50c993fc001ef000

def z19 : W := mkw 0x0020980a14061320 0x400104c050a03099 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z20 : W := mkw 0x03ffff7fdf861320 0x401ffffbfefc3099 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z21 : W := mkw 0x01000336cd800000 0x00080019b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z22 : W := mkw 0x5c07f449001d1000 0x02e03fa24800e880 0x11227800001e0010 0x108913c00000f000

def z23 : W := mkw 0x0802d58c00341800 0x004016ac6001a0c0 0xbb3aff8e003e1e1a 0x35d9d7fc7001f0f0

def z24 : W := mkw 0x80000000004203a1 0xc40000000002101d 0x40400000000001e0 0x020200000000000f

def z25 : W := mkw 0x0062910e04800000 0x0003148870240000 0x0008000e00000002 0x0000400070000000

def z26 : W := mkw 0x210003a481e08888 0x9108001d240f0444 0x0810078003c00008 0x4040803c001e0000

def z27 : W := mkw 0x31a8bbfffdefffee 0xd98d45dfffef7fff 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x6c0747a480308800 0x03603a3d24018440 0x0810078000000008 0x0040803c00000000

def z29 : W := mkw 0x200003a480208800 0x0100001d24010440 0x0810078000000008 0x0040803c00000000

def z30 : W := mkw 0x1000b049200d5400 0x0080058249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z31 : W := mkw 0x10a0900b64045626 0x408504805b2022b1 0x8408000fe0001e03 0x042040007f0000f0

def z32 : W := mkw 0x8862dc0a16d613a1 0xc44316e050b6b09d 0x516678001fde01f0 0xd28b33c000fef00f

def z33 : W := mkw 0x200003b4a960ecc0 0x1100001da54b0766 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z34 : W := mkw 0x7c07b36da00ddc00 0x03e03d9b6d006ee0 0x8489007fe001fe07 0x0c244803ff000ff0

def z35 : W := mkw 0x0000000000061320 0x4000000000003099 0xc3420000003e1fe0 0x361a10000001f0ff

def z36 : W := mkw 0x7c000080203ddc00 0x03e000040101eee0 0x83830000003ffe00 0x3c1c18000001fff0

def z37 : W := mkw 0x0062dd0e16800000 0x000316e870b40000 0x383cff8e1fc0001a 0xc1c1e7fc70fe0000

def z38 : W := mkw 0x87ffffffdffba1c0 0x3c3ffffffeffdd0e 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z39 : W := mkw 0x7c07f7ed803d9800 0x03e03fbf6c01ecc0 0x19327f80001e0018 0x10c993fc0000f000

def z40 : W := mkw 0x75052271e909e44a 0x13a829138f484f22 0x04810071e001e005 0x082408038f000f00

def z41 : W := mkw 0x7d07f7ffedfdfeea 0x93e83fbfff6feff7 0xffffffffffffffff 0xffffffffffffffff

def z42 : W := mkw 0x03fffd4fd6800000 0x001fffea7eb40000 0x1428780fe0000013 0x00a143c07f000000

def z43 : W := mkw 0x000002b00960a0c0 0x10000015804b0506 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z44 : W := mkw 0x80004c8012720180 0x040002640093900c 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z45 : W := mkw 0x07ffff7fdf89a040 0x383ffffbfefc4d02 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z46 : W := mkw 0x98eafddf7eff7fe7 0xccc757eefbf7fbff 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x0000018604e00aa0 0x8000000c30270055 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z48 : W := mkw 0x0862910e04841a21 0xc0431488702420d1 0x8008000e00001e02 0x04004000700000f0

def z49 : W := mkw 0x200003a4a020cc00 0x0100001d25010660 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z50 : W := mkw 0x80004eb01b72a1c0 0x1400027580db950e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z51 : W := mkw 0x21000186e4e04eaa 0x8108000c37270275 0xee5c878fffe01feb 0xe772e43c7fff00ff

def z52 : W := mkw 0x6c07f7ed80308800 0x03603fbf6c018440 0x3c38ffffe000001f 0x01e1c7ffff000000

def z53 : W := mkw 0x03fffc5b5f800000 0x001fffe2dafc0000 0x102478001fc00010 0xc08123c000fe0000

def z54 : W := mkw 0x8862dd8c12361901 0x444316ec6091b0c8 0xbb3aff8e003e1e1a 0x35d9d7fc7001f0f0

def z55 : W := mkw 0x8862dc0a16161321 0x444316e050b0b099 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z56 : W := mkw 0x84196c40121b0100 0x2c20cb620090d808 0x11227800001e0010 0x108913c00000f000

def z57 : W := mkw 0x88eadd9e5ef63be7 0xcc4756ecf2f7b1df 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z58 : W := mkw 0x040166e000398000 0x00200b370001cc00 0x3bb3fff0003fe01c 0x39dd9fff8001ff00

def z59 : W := mkw 0x0802d58e04f41aa0 0x804016ac7027a0d5 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z60 : W := mkw 0xfc67ffefb6ffdfa1 0xc7e33fff7db7fefd 0xffffffffffffffff 0xffffffffffffffff

def z61 : W := mkw 0x7866910fa4845e21 0xc3c334887d2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z62 : W := mkw 0x0000008000600aa0 0x8000000400030055 0xc240000000201fe0 0x26120000000100ff

def z63 : W := mkw 0x8800008000761ba1 0xc44000040003b0dd 0xc3420000003e1fe0 0x361a10000001f0ff

def z64 : W := mkw 0x13eeb95ffc8f7766 0x489f75caffe47bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z65 : W := mkw 0x30000080206fffee 0xd980000401037fff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z66 : W := mkw 0x7caffffffc3fff66 0x4be57fffffe1fffb 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z67 : W := mkw 0xfc1fffedb23fdd00 0x2fe0ffff6d91fee8 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z68 : W := mkw 0xfc07ffedb27fdd80 0x07e03fff6d93feec 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x00a8b85b5c000000 0x000545c2dae00000 0x342cf87ffc000017 0x81a167c3ffe00000

def z70 : W := mkw 0x0357472483800000 0x001aba39241c0000 0x0810078003c00008 0x4040803c001e0000

def z71 : W := mkw 0x7f57f7eda3bddc00 0x03fabfbf6d1deee0 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z72 : W := mkw 0x02fffc4912000000 0x0017ffe248900000 0x1020780000000010 0x008103c000000000

def z73 : W := mkw 0x8bffffffdff61ba1 0xc45ffffffeffb0dd 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z74 : W := mkw 0x0822dd8e14361b20 0x404116ec70a1b0d9 0xfb7eff8e1c3e1ffa 0xb7dbf7fc70e1f0ff

def z75 : W := mkw 0x010000024480022a 0x8008000012240011 0x0000000000000000 0x0000000000000000

def z76 : W := mkw 0x03fffe79db000000 0x001ffff3ced80000 0x14207871e0000015 0x00a103c38f000000

def z77 : W := mkw 0x2802d7aca034dc00 0x014016bd6501a6e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z78 : W := mkw 0x7bffff7fff845c00 0x03dffffbfffc22e0 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z79 : W := mkw 0x779d2271e909c400 0x03bce9138f484e20 0x04810071e001e005 0x082408038f000f00

def z80 : W := mkw 0x0357f76d83800000 0x001abfbb6c1c0000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z81 : W := mkw 0x00082850180b2140 0x0800414280c0590a 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z82 : W := mkw 0x03f7d72fc7800000 0x001fbeb97e3c0000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z83 : W := mkw 0xfc000080207ffdc0 0x3fe000040103ffee 0xc3c30000003fffe0 0x3e1e18000001ffff

def z84 : W := mkw 0xfc1ffffdbb7ffdc0 0x3fe0ffffeddbffee 0xffffffffffffffff 0xffffffffffffffff

def z85 : W := mkw 0x000000124c000000 0x0000000092600000 0x240c807ffc000007 0x81206403ffe00000

def z86 : W := mkw 0x000000126c006662 0x0000000093600333 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z87 : W := mkw 0x841146a003708080 0x34208a35001b8404 0x0810078003c00008 0x4040803c001e0000

def z88 : W := mkw 0x0107f77fcd800000 0x00083fbbfe6c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z89 : W := mkw 0x87ffff7fdf9b0100 0x2c3ffffbfefcd808 0x3d3effffffde001f 0xd1e9f7fffffef000

def z90 : W := mkw 0x7806910da0045c00 0x03c034886d0022e0 0x8408000fe0001e03 0x042040007f0000f0

def z91 : W := mkw 0x801808101b4221c0 0x3c00c04080da110e 0x404400001fc001e0 0xc202200000fe000f

def z92 : W := mkw 0x8afffc4912161101 0x4457ffe24890b088 0x11227800001e0010 0x108913c00000f000

def z93 : W := mkw 0x80196ef01b720180 0x0400cb7780db900c 0x7b76fff01ffe01fc 0xf3dbb7ff80fff00f

def z94 : W := mkw 0x10a8b849300f7766 0x488545c249807bbb 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z95 : W := mkw 0x010000124d800000 0x00080000926c0000 0x000400001fc00000 0xc000200000fe0000

def z96 : W := mkw 0x9419fef93b7ff5c0 0x3ca0cff7c9dbffae 0xffffffffffffffff 0xffffffffffffffff

def z97 : W := mkw 0x886afdde1eff3be1 0xcc4357eef0f7f9df 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z98 : W := mkw 0x74052261a009c400 0x03a029130d004e20 0x04810071e001e005 0x082408038f000f00

def z99 : W := mkw 0x10000000200d5400 0x0080000001006aa0 0x83830000003ffe00 0x3c1c18000001fff0

def z100 : W := mkw 0x7c07f7eda07dfeea 0x93e03fbf6d03eff7 0xfffbffffe03fffff 0x3fffdfffff01ffff

def z101 : W := mkw 0xa962dfbefff6ffeb 0xd54b16fdf7ffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z102 : W := mkw 0x00196e701b000000 0x0000cb7380d80000 0x3834fff01fc0001c 0xc1c1a7ff80fe0000

def z103 : W := mkw 0x03ffff7fdf822366 0x481ffffbfefc111b 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z104 : W := mkw 0x21000230e900e44a 0x1108001187480722 0x04810071e001e005 0x082408038f000f00

def z105 : W := mkw 0x8802dd8c12761980 0x044016ec6093b0cc 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z106 : W := mkw 0xfc62dd8e36ffdfa1 0xc7e316ec71b7fefd 0xfbffff8e1ffffffa 0xffdffffc70ffffff

def z107 : W := mkw 0x7fe7f7efe4bddc00 0x03ff3fbf7f25eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z108 : W := mkw 0xb9eaffffffffffef 0xddcf57ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z109 : W := mkw 0x21a80bb6fde2efee 0xd90d405db7ef177f 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z110 : W := mkw 0x03fd2a73df800000 0x001fe9539efc0000 0x04040071ffc00005 0xc02020038ffe0000

def z111 : W := mkw 0x13e6910fe4845626 0x409f34887f2422b1 0x8408000fe0001e03 0x042040007f0000f0

def z112 : W := mkw 0x811808125fc223ea 0xbc08c04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z113 : W := mkw 0x80604c8216f203a1 0xc403026410b7901d 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z114 : W := mkw 0x0350000003800000 0x001a8000001c0000 0x0000000003c00000 0x40000000001e0000

def z115 : W := mkw 0x10b9fe7b7f0f7766 0x4885cff3dbf87bbb 0xffffffffffffffff 0xffffffffffffffff

def z116 : W := mkw 0x10eafd5f7e8f7766 0x488757eafbf47bbb 0xffffffffffffffff 0xffffffffffffffff

def z117 : W := mkw 0x887add9e1ff63be1 0xfc43d6ecf0ffb1df 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z118 : W := mkw 0x007bff7e1f800000 0x0003dffbf0fc0000 0x383cfffe1fc0001e 0xc1c1e7fff0fe0000

def z119 : W := mkw 0x0be6910fc4841a21 0xc05f34887e2420d1 0x8408000fe0001e03 0x042040007f0000f0

def z120 : W := mkw 0x31a0910fe4845e2e 0xc18d04887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z121 : W := mkw 0x8c63ffee16ff9ba1 0xc4631fff70b7fcdd 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z122 : W := mkw 0x7ca7f7efe43dde26 0x43e53fbf7f21eef1 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z123 : W := mkw 0x741d2271a909e440 0x3ba0e9138d484f22 0x04810071e001e005 0x082408038f000f00

def z124 : W := mkw 0x02e6900900000000 0x0017348048000000 0x0000000000000000 0x0000000000000000

def z125 : W := mkw 0x0000001008002040 0x0000000080400102 0x62c580701c21e1e4 0xab162c0380e10f0f

def z126 : W := mkw 0x841166e003798080 0x34208b37001bcc04 0x3bb3fff003ffe01c 0x79dd9fff801fff00

def z127 : W := mkw 0x740523e5a029cc00 0x03a0291f2d014e60 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z128 : W := mkw 0x8c000080007fbbe1 0xfc6000040003fddf 0xc3c30000003fffe0 0x3e1e18000001ffff

def z129 : W := mkw 0x7ca8b8db7c3fff66 0x4be545c6dbe1fffb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z130 : W := mkw 0x84b96ef25f7ba3e6 0x7c25cb7792fbdd1f 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z131 : W := mkw 0x251923f6ede9eeea 0xb928c91fb76f4f77 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z132 : W := mkw 0x0000080010020100 0x0000004000801008 0x7366f8001c3e01f0 0xb39b37c000e1f00f

def z133 : W := mkw 0x03f80b36df800000 0x001fc059b6fc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z134 : W := mkw 0x21000106e4804e2a 0x8108000837240271 0x8408000fe0001e03 0x042040007f0000f0

def z135 : W := mkw 0x0062dc0812000000 0x000316e040900000 0x1020780000000010 0x008103c000000000

def z136 : W := mkw 0x8afffdcf16f61ba1 0xc457ffee78b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z137 : W := mkw 0x1000b049200f7766 0x4880058249007bbb 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z138 : W := mkw 0x84000080007ba1c0 0x3c2000040003dd0e 0x43c30000003fe1e0 0x3a1e18000001ff0f

def z139 : W := mkw 0x84194eb01b72a1c0 0x3c20ca7580db950e 0x485407801fc001e8 0xc242a03c00fe000f

def z140 : W := mkw 0x10000000200f7766 0x4880000001007bbb 0xc3c30000003fffe0 0x3e1e18000001ffff

def z141 : W := mkw 0x0000000020006662 0x0000000001000333 0xc2c100000021ffe0 0x2e16080000010fff

def z142 : W := mkw 0x841922f0097ba1c0 0x3c20c917804bdd0e 0x43c30070003fe1e4 0x3a1e18038001ff0f

def z143 : W := mkw 0x94000080207ff7e6 0x7ca000040103ffbf 0xc3c30000003fffe0 0x3e1e18000001ffff

def z144 : W := mkw 0x94b9fefb7f7ff7e6 0x7ca5cff7dbfbffbf 0xffffffffffffffff 0xffffffffffffffff

def z145 : W := mkw 0x8800008000700881 0x8440000400038044 0x0000000000000000 0x0000000000000000

def z146 : W := mkw 0x6c0767e480398800 0x03603b3f2401cc40 0x3bb3fff0003fe01c 0x39dd9fff8001ff00

def z147 : W := mkw 0x1000b05b6c0d7662 0x00800582db606bb3 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z148 : W := mkw 0xa962dd8ef6f65fab 0xc54b16ec77b7b2fd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z149 : W := mkw 0x23ffffffffe0eeea 0x911fffffffff0777 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z150 : W := mkw 0x039d2271c9000000 0x001ce9138e480000 0x04000071e0000005 0x002000038f000000

def z151 : W := mkw 0x9cfbffff7fffffe7 0xfce7dffffbffffff 0xffffffffffffffff 0xffffffffffffffff

def z152 : W := mkw 0x0020900a04041220 0x4001048050202091 0x8008000e00001e02 0x04004000700000f0

def z153 : W := mkw 0xec4747a482f08881 0x87623a3d24178444 0x0810078003c00008 0x4040803c001e0000

def z154 : W := mkw 0x041922700909a040 0x3820c91380484d02 0x008100700001e004 0x0804080380000f00

def z155 : W := mkw 0x750523f7ede9eeea 0x93a8291fbf6f4f77 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z156 : W := mkw 0x1000000020045626 0x40800000010022b1 0x8000000000001e00 0x04000000000000f0

def z157 : W := mkw 0x84196e701b1b0100 0x2c20cb7380d8d808 0x3936fff01fde001c 0xd1c9b7ff80fef000

def z158 : W := mkw 0x8802d58c00761ba1 0xc44016ac6003b0dd 0xfb7aff8e003e1ffa 0x37dbd7fc7001f0ff

def z159 : W := mkw 0xa51147a483f08888 0xb5288a3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z160 : W := mkw 0x84196e701b1ba140 0x3c20cb7380d8dd0a 0x11a37870001fe014 0x188d1bc38000ff00

def z161 : W := mkw 0x83ffffffdff20180 0x041ffffffeff900c 0x7f7efffffffe01ff 0xf3fbf7fffffff00f

def z162 : W := mkw 0x0862dd0e16841a21 0xc04316e870b420d1 0xb83cff8e1fc01e1a 0xc5c1e7fc70fe00f0

def z163 : W := mkw 0x5c07f449201d5400 0x02e03fa24900eaa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z164 : W := mkw 0x94b9fc49121f1104 0x6ca5cfe24890f888 0x11227800001e0010 0x108913c00000f000

def z165 : W := mkw 0x10a0b04b640d5626 0x408505825b206ab1 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z166 : W := mkw 0x0060080216800000 0x0003004010b40000 0x000400001fc00000 0xc000200000fe0000

def z167 : W := mkw 0x10a8b85b7c096446 0x088545c2dbe04b22 0x34adf87ffc01e017 0x89a56fc3ffe00f00

def z168 : W := mkw 0x84196ee0137b8180 0x3c20cb77009bdc0c 0x19327f8003de0018 0x50c993fc001ef000

def z169 : W := mkw 0x00afff7fdc000000 0x00057ffbfee00000 0x3c3cfffffc00001f 0x81e1e7ffffe00000

def z170 : W := mkw 0x02fffd4f16800000 0x0017ffea78b40000 0x383cff8e1fc0001a 0xc1c1e7fc70fe0000

def z171 : W := mkw 0x84016ee0127b8180 0x04200b770093dc0c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z172 : W := mkw 0x10a8b85b5c0f1104 0x488545c2dae07888 0x352ef87ffc1e0017 0x91a977c3ffe0f000

def z173 : W := mkw 0x31882271e909e44e 0x198c41138f484f22 0x04810071e001e005 0x082408038f000f00

def z174 : W := mkw 0x8862d58e06f41aa1 0xc44316ac7037a0d5 0x8818078e03c01e0a 0x4440c03c701e00f0

def z175 : W := mkw 0x25192270e909e44a 0x3928c91387484f22 0x04810071e001e005 0x082408038f000f00

def z176 : W := mkw 0x7c07f669a01dd400 0x03e03fb34d00eea0 0x15a37871e01fe015 0x18ad1bc38f00ff00

def z177 : W := mkw 0x0020998e14e61ba0 0xc00104cc70a730dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z178 : W := mkw 0x03bdba7bdd000000 0x001dedd3dee80000 0x342cf87ffc000017 0x81a167c3ffe00000

def z179 : W := mkw 0x1007f76da00d5400 0x00803fbb6d006aa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z180 : W := mkw 0x0346010480800000 0x001a300824040000 0x0000000000000000 0x0000000000000000

def z181 : W := mkw 0x0002d50c00000000 0x000016a860000000 0x3838ff8e0000001a 0x01c1c7fc70000000

def z182 : W := mkw 0x03e6910fc4800000 0x001f34887e240000 0x0408000fe0000003 0x002040007f000000

def z183 : W := mkw 0x78a6910fe4045e26 0x43c534887f2022f1 0x8408000fe0001e03 0x042040007f0000f0

def z184 : W := mkw 0x00eafd5f5e800000 0x000757eafaf40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z185 : W := mkw 0x8862dc0812161101 0x444316e04090b088 0x11227800001e0010 0x108913c00000f000

def z186 : W := mkw 0x8bffff7fdf961101 0x445ffffbfefcb088 0x3d3effffffde001f 0xd1e9f7fffffef000

def z187 : W := mkw 0x841ffffd9b7ba1c0 0x3c20ffffecdbdd0e 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z188 : W := mkw 0x00b9fe7b5f000000 0x0005cff3daf80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z189 : W := mkw 0x01a808125dc223ee 0xd80d404092ee111f 0x404400001fc001e0 0xc202200000fe000f

def z190 : W := mkw 0x21000232edc0e6ea 0x91080011976e0737 0x44c50071ffc1e1e5 0xca2628038ffe0f0f

def z191 : W := mkw 0xfc000080207fdfa1 0xc7e000040103fefd 0xc3c30000003fffe0 0x3e1e18000001ffff

def z192 : W := mkw 0x8c7bfffe1fffbbe1 0xfc63dffff0fffddf 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z193 : W := mkw 0x0000b04900000000 0x0000058248000000 0x3428f87fe0000017 0x01a147c3ff000000

def z194 : W := mkw 0x000000124c002262 0x0000000092600113 0x404400001c0001e0 0x8202200000e0000f

def z195 : W := mkw 0x03df6775cb800000 0x001efb3bae5c0000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z196 : W := mkw 0x000001966ce06ee2 0x8000000cb3670377 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z197 : W := mkw 0x0bffffffdfb41800 0x005ffffffefda0c0 0xbf3efffffffe1e1f 0xf5f9f7fffffff0f0

def z198 : W := mkw 0x875f6ff49bfba1c0 0x3c3afb7fa4dfdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z199 : W := mkw 0x21000232ed00e66a 0x1108001197680733 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z200 : W := mkw 0x010002b24de0a2ea 0x90080015926f0517 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z201 : W := mkw 0x02fffe791b000000 0x0017fff3c8d80000 0x3834fff01fc0001c 0xc1c1a7ff80fe0000

def z202 : W := mkw 0x010003b6cde0a0c0 0x1008001db66f0506 0x6edd87ffffe1e1ef 0xeb76ec3fffff0f0f

def z203 : W := mkw 0x139d2271e9096446 0x089ce9138f484b22 0x04810071e001e005 0x082408038f000f00

def z204 : W := mkw 0x0000010604800000 0x0000000830240000 0x281c878e1fc0000a 0xc140e43c70fe0000

def z205 : W := mkw 0x010000124dc022ea 0x90080000926e0117 0x404400001fc001e0 0xc202200000fe000f

def z206 : W := mkw 0x5caffc5b7c1f7766 0x4ae57fe2dbe0fbbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z207 : W := mkw 0x03f808125f800000 0x001fc04092fc0000 0x000400001fc00000 0xc000200000fe0000

def z208 : W := mkw 0x83f808125fc221c0 0x3c1fc04092fe110e 0x404400001fc001e0 0xc202200000fe000f

def z209 : W := mkw 0x94b9fef91b7fb1c4 0x7ca5cff7c8dbfd8e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z210 : W := mkw 0x001fff7d9b000000 0x0000fffbecd80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z211 : W := mkw 0xdc67fc49121f1101 0x46e33fe24890f888 0x11227800001e0010 0x108913c00000f000

def z212 : W := mkw 0xa5196ff49bfba9c8 0xbd28cb7fa4dfdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z213 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z214 : W := mkw 0x8400008000708080 0x3420000400038404 0x0000000000000000 0x0000000000000000

def z215 : W := mkw 0x200003a6a4e0cea0 0x8100001d35270675 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z216 : W := mkw 0x0000032480000000 0x0000001924000000 0x2c1887ffe000000f 0x0160c43fff000000

def z217 : W := mkw 0x3000b3eda02ddc00 0x0180059f6d016ee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z218 : W := mkw 0x040166f00979a0c0 0x10200b37804bcd06 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z219 : W := mkw 0xa4000080207befea 0xbd2000040103df7f 0xc3c30000003fffe0 0x3e1e18000001ffff

def z220 : W := mkw 0x200000802020cc00 0x0100000401010660 0x828100000021fe00 0x2c14080000010ff0

def z221 : W := mkw 0x318823f7ede9eeee 0x998c411fbf6f4f77 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z222 : W := mkw 0x18e2910f64845e27 0xc0c714887b2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z223 : W := mkw 0x0000023009000000 0x0000001180480000 0x281487f01fc0000c 0xc140a43f80fe0000

def z224 : W := mkw 0xa7fffffffffbefea 0xbd3fffffffffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z225 : W := mkw 0x80b808125f4223e6 0x7c05c04092fa111f 0x404400001fc001e0 0xc202200000fe000f

def z226 : W := mkw 0x5c07f76d801d1000 0x02e03fbb6c00e880 0x3d3affffe01e001f 0x11e9d7ffff00f000

def z227 : W := mkw 0xffffffffffffdfa1 0xc7fffffffffffefd 0xffffffffffffffff 0xffffffffffffffff

def z228 : W := mkw 0xa862dfaeb6f6dfa1 0xc54316fd75b7b6fd 0xffffffffffffffff 0xffffffffffffffff

def z229 : W := mkw 0x10a0980b74065726 0x408504c05ba032b9 0xf76ef80ffc3e1ff3 0xb7bb77c07fe1f0ff

def z230 : W := mkw 0x0020980a14000000 0x000104c050a00000 0x302cf80e1c000012 0x818167c070e00000

def z231 : W := mkw 0x000002b26d60e6e2 0x10000015936b0737 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z232 : W := mkw 0x84000000001b0100 0x2c2000000000d808 0x01020000001e0000 0x100810000000f000

def z233 : W := mkw 0x13f8b85b7f8f7766 0x489fc5c2dbfc7bbb 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z234 : W := mkw 0x0088001048002046 0x0804400082400102 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0x035f6f749b800000 0x001afb7ba4dc0000 0x3834fff01fc0001c 0xc1c1a7ff80fe0000

def z236 : W := mkw 0x8842458402f00881 0x8442122c20178044 0x0810078003c00008 0x4040803c001e0000

def z237 : W := mkw 0x23ffffffffa0cc00 0x011ffffffffd0660 0xbebdffffffe1fe1f 0xedf5efffffff0ff0

def z238 : W := mkw 0x10a8981b7c067766 0x488544c0dbe033bb 0xc44c000ffc001fe3 0x862260007fe000ff

def z239 : W := mkw 0x7906910fe4845e2a 0x83c834887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z240 : W := mkw 0x11a8b85b7dcf77ee 0xd88d45c2dbee7bbf 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z241 : W := mkw 0x8c7bfef81b7fb1c1 0x7c63dff7c0dbfd8e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z242 : W := mkw 0x740566e1a039c400 0x03a02b370d01ce20 0x3fb3fff1e03fe01d 0x39fd9fff8f01ff00

def z243 : W := mkw 0x0257440002000000 0x0012ba2000100000 0x0000000000000000 0x0000000000000000

def z244 : W := mkw 0x10000000000f1104 0x4880000000007888 0x01020000001e0000 0x100810000000f000

def z245 : W := mkw 0x7cafffedb03fdd04 0x4be57fff6d81fee8 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z246 : W := mkw 0xa5196ff6fffbefea 0xbd28cb7fb7ffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z247 : W := mkw 0x210003a4a1e0eeea 0x9108001d250f0777 0xcad1078003e1ffe8 0x6e56883c001f0fff

def z248 : W := mkw 0x0062dd0e16861320 0x400316e870b43099 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z249 : W := mkw 0x13ffff7fff896446 0x089ffffbfffc4b22 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z250 : W := mkw 0x10a8b85b5c0f3366 0x488545c2dae0799b 0x516678001c1e01f0 0x928b33c000e0f00f

def z251 : W := mkw 0xdc67fdcf16ff1ba1 0xc6e33fee78b7f8dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z252 : W := mkw 0x80004d8616f20ba0 0x8400026c30b7905d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z253 : W := mkw 0xa4196ef03b7befea 0xbd20cb7781dbdf7f 0xfbf7fff01ffffffc 0xffdfbfff80ffffff

def z254 : W := mkw 0x847bfffe1ffba1c0 0x3c23dffff0ffdd0e 0x7bfffffe1fffe1fe 0xfbdffffff0ffff0f

def z255 : W := mkw 0x875747a483f08080 0x343aba3d241f8404 0x0810078003c00008 0x4040803c001e0000

def z256 : W := mkw 0xa90003b6edf6ffeb 0xd548001db76fb7ff 0xefdf87ffffffffef 0xff7efc3fffffffff

def z257 : W := mkw 0x10a8b849100f1104 0x488545c248807888 0x11227800001e0010 0x108913c00000f000

def z258 : W := mkw 0xfcbfffffff7fffe6 0x7fe5fffffffbffff 0xffffffffffffffff 0xffffffffffffffff

def z259 : W := mkw 0x210003b4e920ec4a 0x1108001da7490762 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z260 : W := mkw 0x9862fdcf36ff5fa1 0xc4c317ee79b7fafd 0xffffffffffffffff 0xffffffffffffffff

def z261 : W := mkw 0xec1747a483708880 0x3760ba3d241b8444 0x0810078003c00008 0x4040803c001e0000

def z262 : W := mkw 0x7c0003a4a03ddc00 0x03e0001d2501eee0 0xaf9b87ffe03ffe0f 0x3d7cdc3fff01fff0

def z263 : W := mkw 0x200002b02960eeea 0x91000015814b0777 0xead587f01fe1ffec 0xef56ac3f80ff0fff

def z264 : W := mkw 0x83f808125fc203a1 0xc41fc04092fe101d 0x404400001fc001e0 0xc202200000fe000f

def z265 : W := mkw 0x8020dc8a167613a0 0x440106e450b3b09d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z266 : W := mkw 0x98eafc49121f1105 0x4cc757e24890f888 0x11227800001e0010 0x108913c00000f000

def z267 : W := mkw 0x8800018604f61ba1 0xc440000c3027b0dd 0xeb5e878e1ffe1fea 0xf75af43c70fff0ff

def z268 : W := mkw 0x0800008000341800 0x004000040001a0c0 0x83020000003e1e00 0x341810000001f0f0

def z269 : W := mkw 0x03ffff7fdf8b2140 0x081ffffbfefc590a 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z270 : W := mkw 0x98000080207f7fe7 0xccc000040103fbff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z271 : W := mkw 0xfc47f7eda2fddc81 0x87e23fbf6d17eee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z272 : W := mkw 0x8062dd0e16c203a1 0xc40316e870b6101d 0x787cff8e1fc001fa 0xc3c3e7fc70fe000f

def z273 : W := mkw 0x8411440002100000 0x24208a2000108000 0x0000000000000000 0x0000000000000000

def z274 : W := mkw 0x8010000003400080 0x34008000001a0004 0x0000000003c00000 0x40000000001e0000

def z275 : W := mkw 0x84196ee0123b8100 0x2c20cb770091dc08 0x3bb3fff0003fe01c 0x39dd9fff8001ff00

def z276 : W := mkw 0x8862dfbe1ff6bbe1 0xd44316fdf0ffb5df 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z277 : W := mkw 0x000002a000208000 0x0000001500010400 0x2a9187f00021e00c 0x29548c3f80010f00

def z278 : W := mkw 0x03ffffffdfe00aa0 0x801ffffffeff0055 0xfe7cffffffe01fff 0xe7f3e7ffffff00ff

def z279 : W := mkw 0x0377df2e97800000 0x001bbef974bc0000 0x383cff8e1fc0001a 0xc1c1e7fc70fe0000

def z280 : W := mkw 0x235747b6efe0eeea 0x911aba3db77f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z281 : W := mkw 0x2162dfbeffe0eeea 0x910b16fdf7ff0777 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z282 : W := mkw 0x13ffff7fff845626 0x409ffffbfffc22b1 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z283 : W := mkw 0x7c27ffefb43fdf20 0x43e13fff7da1fef9 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z284 : W := mkw 0xdc1ffc49121f1100 0x2ee0ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z285 : W := mkw 0x0067ff6f96800000 0x00033ffb7cb40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z286 : W := mkw 0x00004c0012000000 0x0000026000900000 0x3834ff801fc00018 0xc1c1a7fc00fe0000

def z287 : W := mkw 0x0020981a7c067762 0x400104c0d3e033bb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z288 : W := mkw 0x21000186e4e0eeea 0x9108000c37270777 0xc6c9000fe021ffe3 0x2e3648007f010fff

def z289 : W := mkw 0x21082bf6fdebefea 0x9908415fb7ef5f7f 0xffffffffffffffff 0xffffffffffffffff

def z290 : W := mkw 0x84196c501b5b21c0 0x3c20cb6280dad90e 0x516678001fde01f0 0xd28b33c000fef00f

def z291 : W := mkw 0x8862dc8812761ba1 0xc44316e44093b0dd 0xd3627800003e1ff0 0x369b13c00001f0ff

def z292 : W := mkw 0x13bdba7bfd0f7766 0x489dedd3dfe87bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z293 : W := mkw 0xfc07f7eda07fdfa1 0xc7e03fbf6d03fefd 0xfffbffffe03fffff 0x3fffdfffff01ffff

def z294 : W := mkw 0x0011462003000000 0x00008a3100180000 0x0810078003c00008 0x4040803c001e0000

def z295 : W := mkw 0x879d6ef1db7ba1c0 0x3c3ceb778edbdd0e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z296 : W := mkw 0x00a0000244000226 0x4005000012200011 0x0000000000000000 0x0000000000000000

def z297 : W := mkw 0x2962910ee4845e2b 0xc14b1488772422f1 0x8408000fe0001e03 0x042040007f0000f0

def z298 : W := mkw 0x0001666000000000 0x00000b3300000000 0x3830fff00000001c 0x01c187ff80000000

def z299 : W := mkw 0x8000448002700080 0x0400022400138004 0x0810078003c00008 0x4040803c001e0000

def z300 : W := mkw 0x84114ea013728180 0x34208a75009b940c 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z301 : W := mkw 0x5c000000001d1000 0x02e000000000e880 0x01020000001e0000 0x100810000000f000

def z302 : W := mkw 0x0000018400e00880 0x8000000c20070044 0x0810078003c00008 0x4040803c001e0000

def z303 : W := mkw 0x1802f5cd203d5c00 0x00c017ae6901eae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z304 : W := mkw 0x0018001009002040 0x3800c00080480102 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x01000106c4800000 0x0008000836240000 0x0408000fe0000003 0x002040007f000000

def z306 : W := mkw 0x841808901b7ba1c0 0x3c20c04480dbdd0e 0x43c700001fffe1e0 0xfa1e380000ffff0f

def z307 : W := mkw 0x98eafdcf16ff1ba5 0xccc757ee78b7f8dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z308 : W := mkw 0x7c07d7ada034dc00 0x03e03ebd6d01a6e0 0x8c18078fe0001e0b 0x0460c03c7f0000f0

def z309 : W := mkw 0x8060098616e20ba1 0xc403004c30b7105d 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z310 : W := mkw 0x1020b84b340f5720 0x408105c259a07ab9 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z311 : W := mkw 0x00196e701b0b2140 0x0800cb7380d8590a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z312 : W := mkw 0x85196ff6dffba1c0 0x3c28cb7fb6ffdd0e 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z313 : W := mkw 0x94b9fc5b7e1f7766 0x6ca5cfe2dbf0fbbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z314 : W := mkw 0xa80000802076ffeb 0xd54000040103b7ff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z315 : W := mkw 0x03fadd1e5f800000 0x001fd6e8f2fc0000 0x383cff8e1fc0001a 0xc1c1e7fc70fe0000

def z316 : W := mkw 0x7ffffffffffdfeea 0x93ffffffffffeff7 0xffffffffffffffff 0xffffffffffffffff

def z317 : W := mkw 0x200000002000e44a 0x1100000001000722 0x008100000001e000 0x0804080000000f00

def z318 : W := mkw 0x6f5747a483b08800 0x037aba3d241d8440 0x0810078003c00008 0x4040803c001e0000

def z319 : W := mkw 0x210003b6eda0cc00 0x0108001db76d0660 0xae9d87ffffe1fe0f 0xed74ec3fffff0ff0

def z320 : W := mkw 0x2100022081008008 0x1108001104080400 0x0000000000000000 0x0000000000000000

def z321 : W := mkw 0xdc1ffef91b7fb1c0 0x3ee0fff7c8dbfd8e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z322 : W := mkw 0x8862dd9e7ef67fe3 0xc44316ecf3f7b3ff 0xffffffffffffffff 0xffffffffffffffff

def z323 : W := mkw 0x0419204000090000 0x2820c90200004800 0x0000000000000000 0x0000000000000000

def z324 : W := mkw 0x10a8b84b140f1324 0x488545c258a07899 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z325 : W := mkw 0x0028b85a1c0f3360 0x480145c2d0e0799b 0xf3eff87e1c3ffff6 0xbf9f7fc3f0e1ffff

def z326 : W := mkw 0x210003a4a1e0cc88 0x9108001d250f0664 0xae9987ffe3e1fe0f 0x6d74cc3fff1f0ff0

def z327 : W := mkw 0x840828d0187ba1c0 0x3c20414680c3dd0e 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z328 : W := mkw 0x01000230c9000000 0x0008001186480000 0x04000071e0000005 0x002000038f000000

def z329 : W := mkw 0xa1180bb6ffe2efea 0xbd08c05db7ff177f 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z330 : W := mkw 0x0807f7ed80341800 0x00403fbf6c01a0c0 0xbf3affffe03e1e1f 0x35f9d7ffff01f0f0

def z331 : W := mkw 0x0008081018022140 0x0800404080c0110a 0x404400001c0001e0 0x8202200000e0000f

def z332 : W := mkw 0x010000104900204a 0x1008000082480102 0x0000000000000000 0x0000000000000000

def z333 : W := mkw 0x0000010604800a20 0x8000000830240051 0x8008000e00001e02 0x04004000700000f0

def z334 : W := mkw 0x07ffffffdfb98000 0x003ffffffefdcc00 0x3fbfffffffffe01f 0xf9fdffffffffff00

def z335 : W := mkw 0x77ffff7fff89c400 0x03bffffbfffc4e20 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z336 : W := mkw 0x30a8b8db7c6fffee 0xd98545c6dbe37fff 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z337 : W := mkw 0xb5b9ffffffffffee 0xfdadcfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z338 : W := mkw 0x04096ef0183ba140 0x08204b7780c1dd0a 0x7bf7fff01c3fe1fc 0xbbdfbfff80e1ff0f

def z339 : W := mkw 0x780693ada024dc00 0x03c0349d6d0126e0 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z340 : W := mkw 0x210002b0e960e4ca 0x11080015874b0726 0x6ed587f1ffe1e1ed 0xeb76ac3f8fff0f0f

def z341 : W := mkw 0x8be6dd8fd6f61ba1 0xc45f36ec7eb7b0dd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z342 : W := mkw 0x000828527c0b6762 0x0800414293e05b3b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z343 : W := mkw 0x7c67f7efa4bdde21 0xc3e33fbf7d25eef1 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z344 : W := mkw 0x84196ef01b708080 0x3420cb7780db8404 0x3834fff01fc0001c 0xc1c1a7ff80fe0000

def z345 : W := mkw 0x23e6910fe4804e2a 0x811f34887f240271 0x8408000fe0001e03 0x042040007f0000f0

def z346 : W := mkw 0x94a8b8db7c7ff7e6 0x7ca545c6dbe3ffbf 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z347 : W := mkw 0xf866dd8fb6f65fa1 0xc7c336ec7db7b2fd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z348 : W := mkw 0x040000000009a040 0x3820000000004d02 0x008100000001e000 0x0804080000000f00

def z349 : W := mkw 0x10a828537c0b6766 0x488541429be05b3b 0x44c50071fc01e1e5 0x8a2628038fe00f0f

def z350 : W := mkw 0x00a8b84910000000 0x000545c248800000 0x1020780000000010 0x008103c000000000

def z351 : W := mkw 0x97fffffffffff7e6 0x7cbfffffffffffbf 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x80e808125ec223e7 0xcc07404092f6111f 0x404400001fc001e0 0xc202200000fe000f

def z353 : W := mkw 0x03e6933fcd800000 0x001f3499fe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z354 : W := mkw 0x84796ef21ffba3e1 0xfc23cb7790ffdd1f 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z355 : W := mkw 0x010003b6cde00aa0 0x8008001db66f0055 0xee5c87ffffe01fef 0xe772e43fffff00ff

def z356 : W := mkw 0x5fffff7fdf9d1000 0x02fffffbfefce880 0x3d3effffffde001f 0xd1e9f7fffffef000

def z357 : W := mkw 0x10a0901b6c047666 0x40850480db6023b3 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z358 : W := mkw 0x8867ffef96f61ba1 0xc4433fff7cb7b0dd 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z359 : W := mkw 0x5c07f6e9003d9000 0x02e03fb74801ec80 0x3bb3fff0003fe01c 0x39dd9fff8001ff00

def z360 : W := mkw 0x8bfadd9e5ff61ba1 0xc45fd6ecf2ffb0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z361 : W := mkw 0x6fffffffdfb08800 0x037ffffffefd8440 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z362 : W := mkw 0x7c07f7eda03fff66 0x4be03fbf6d01fffb 0xfffbffffe03fffff 0x3fffdfffff01ffff

def z363 : W := mkw 0x2000000020004e2a 0x8100000001000271 0x8000000000001e00 0x04000000000000f0

def z364 : W := mkw 0x88004c8012761ba1 0xc44002640093b0dd 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z365 : W := mkw 0xa94247a483f08889 0x954a123d241f8444 0x0810078003c00008 0x4040803c001e0000

def z366 : W := mkw 0x03f808125f822366 0x481fc04092fc111b 0x404400001fc001e0 0xc202200000fe000f

def z367 : W := mkw 0x03e0000244800000 0x001f000012240000 0x0000000000000000 0x0000000000000000

def z368 : W := mkw 0x8b5747a483f00881 0x845aba3d241f8044 0x0810078003c00008 0x4040803c001e0000

def z369 : W := mkw 0x88424d8412f20981 0x8442126c2097904c 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z370 : W := mkw 0xfc17f7eda37ddc80 0x37e0bfbf6d1beee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z371 : W := mkw 0xad7bfffeffffffeb 0xfd6bdffff7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z372 : W := mkw 0x8962dfbedff61ba1 0xc44b16fdf6ffb0dd 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z373 : W := mkw 0x21000116ec806e6a 0x81080008b7640373 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z374 : W := mkw 0x108820536c096666 0x088441029b604b33 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z375 : W := mkw 0x887bfffe1ff61ba1 0xc443dffff0ffb0dd 0xfb7efffe1ffe1ffe 0xf7dbf7fff0fff0ff

def z376 : W := mkw 0x8062dd8e16f20180 0x040316ec70b7900c 0x7b7eff8e1ffe01fa 0xf3dbf7fc70fff00f

def z377 : W := mkw 0x5806900900041000 0x02c0348048002080 0x0000000000000000 0x0000000000000000

def z378 : W := mkw 0xf41d6ef1bb7be5c0 0x3fa0eb778ddbdf2e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z379 : W := mkw 0x7c0747a4a03ddc00 0x03e03a3d2501eee0 0x8b930780003ffe08 0x3c5c983c0001fff0

def z380 : W := mkw 0x310003b6edefffee 0xd988001db76f7fff 0xefdf87ffffffffef 0xff7efc3fffffffff

def z381 : W := mkw 0x94196ef03b7ff7e6 0x7ca0cb7781dbffbf 0xfbf7fff01ffffffc 0xffdfbfff80ffffff

def z382 : W := mkw 0x210003a6e5e0ceaa 0x9108001d372f0675 0x8c18078fe3c01e0b 0x4460c03c7f1e00f0

def z383 : W := mkw 0x03ffff7fdfc022ea 0x901ffffbfefe0117 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z384 : W := mkw 0x10a8b05b6c0d7666 0x48854582db606bb3 0x8489007fe001fe07 0x0c244803ff000ff0

def z385 : W := mkw 0x7807f76da0045c00 0x03c03fbb6d0022e0 0xbc38ffffe0001e1f 0x05e1c7ffff0000f0

def z386 : W := mkw 0x00a808125c000000 0x0005404092e00000 0x000400001c000000 0x8000200000e00000

def z387 : W := mkw 0x84196c501a1b2140 0x2c20cb6280d0d90a 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z388 : W := mkw 0x87ffffffdff08080 0x343ffffffeff8404 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z389 : W := mkw 0x001808101b000000 0x0000c04080d80000 0x000400001fc00000 0xc000200000fe0000

def z390 : W := mkw 0x6c0747a4a030cc00 0x03603a3d25018660 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z391 : W := mkw 0x0020080214020320 0x4001004010a01019 0x404400001c0001e0 0x8202200000e0000f

def z392 : W := mkw 0x8862990e16c61ba1 0xc44314c870b630dd 0xc04c000e1fc01fe2 0xc602600070fe00ff

def z393 : W := mkw 0x84196cc0127ba1c0 0x3c20cb660093dd0e 0x53e37800003fe1f0 0x3a9f1bc00001ff0f

def z394 : W := mkw 0x8862dd0e16961b21 0xc44316e870b4b0d9 0x912a780e001e1e12 0x148953c07000f0f0

def z395 : W := mkw 0x84196cc0127b0180 0x2c20cb660093d80c 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z396 : W := mkw 0x18aafddf7c3f7f66 0x48c557eefbe1fbfb 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z397 : W := mkw 0x0008285018000000 0x0000414280c00000 0x3024f8701c000014 0x818127c380e00000

def z398 : W := mkw 0x7f9ff7fde93ddc00 0x03fcffbfef49eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z399 : W := mkw 0x210003b489e0a8c8 0x9108001da44f0546 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z400 : W := mkw 0x03ffffffdfe0a0c0 0x101ffffffeff0506 0x7efdffffffe1e1ff 0xebf7efffffff0f0f

def z401 : W := mkw 0x00000000000b2140 0x080000000000590a 0x43c30000003fe1e0 0x3a1e18000001ff0f

def z402 : W := mkw 0xfffffffffffffdc0 0x3fffffffffffffee 0xffffffffffffffff 0xffffffffffffffff

def z403 : W := mkw 0x03ffff6d93800000 0x001ffffb6c9c0000 0x18307f8003c00018 0x40c183fc001e0000

def z404 : W := mkw 0x13ffff7fdf8f1104 0x489ffffbfefc7888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z405 : W := mkw 0x0802d40800141000 0x004016a04000a080 0x11227800001e0010 0x108913c00000f000

def z406 : W := mkw 0x90e8b85b7ecf77e7 0xcc8745c2dbf67bbf 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z407 : W := mkw 0x0019227009000000 0x0000c91380480000 0x0000007000000004 0x0000000380000000

def z408 : W := mkw 0x8018080012020100 0x2c00c04000901008 0x0000000000000000 0x0000000000000000

def z409 : W := mkw 0x0400008000398000 0x002000040001cc00 0x03830000003fe000 0x381c18000001ff00

def z410 : W := mkw 0x0401226000098000 0x0020091300004c00 0x008100700001e004 0x0804080380000f00

def z411 : W := mkw 0x7c000080207dfeea 0x93e000040103eff7 0xc3c30000003fffe0 0x3e1e18000001ffff

def z412 : W := mkw 0x0162df3edf800000 0x000b16f9f6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z413 : W := mkw 0x8c5347a403f08881 0xb4629a3d201f8444 0x0810078003c00008 0x4040803c001e0000

def z414 : W := mkw 0x6d0747b6edf0eeea 0x93683a3db76f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z415 : W := mkw 0x80086cd01a7b21c0 0x0c00436680d3d90e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z416 : W := mkw 0xa51147b6eff0eeea 0xb5288a3db77f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z417 : W := mkw 0x0bffff7fdf841a21 0xc05ffffbfefc20d1 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z418 : W := mkw 0x21000336ed80e44a 0x11080019b76c0722 0x2c9d87ffffc1e00f 0xc964ec3ffffe0f00

def z419 : W := mkw 0x00082af0196ba1c0 0x1800415780cb5d0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z420 : W := mkw 0x6d0747a481f08888 0x93683a3d240f8444 0x0810078003c00008 0x4040803c001e0000

def z421 : W := mkw 0x0000000204c002a0 0x8000000010260015 0x404400001fc001e0 0xc202200000fe000f

def z422 : W := mkw 0x01000336ed806662 0x00080019b76c0333 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z423 : W := mkw 0x5efffc49121d1000 0x02f7ffe24890e880 0x11227800001e0010 0x108913c00000f000

def z424 : W := mkw 0x23f80bb6ffe0eeea 0x911fc05db7ff0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z425 : W := mkw 0x3100b3ffededfeea 0x9188059fff6f6ff7 0xffffffffffffffff 0xffffffffffffffff

def z426 : W := mkw 0x039d6e71db000000 0x001ceb738ed80000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z427 : W := mkw 0x0100032481800000 0x00080019240c0000 0x0810078003c00008 0x4040803c001e0000

def z428 : W := mkw 0x4c07440000100000 0x02603a2000008000 0x0000000000000000 0x0000000000000000

def z429 : W := mkw 0x03f96e725f800000 0x001fcb7392fc0000 0x3834fff01fc0001c 0xc1c1a7ff80fe0000

def z430 : W := mkw 0x000003b60de0aae0 0x9000001db06f0557 0xeadd87fe1fe1ffee 0xef56ec3ff0ff0fff

def z431 : W := mkw 0x1401f6e9203dd400 0x00a00fb74901eea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z432 : W := mkw 0x30a8bbfffc2fff66 0x498545dfffe17ffb 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z433 : W := mkw 0x0802910c00041800 0x00401488600020c0 0x8008000e00001e02 0x04004000700000f0

def z434 : W := mkw 0x807808121fc223e1 0xfc03c04090fe111f 0x404400001fc001e0 0xc202200000fe000f

def z435 : W := mkw 0x00a8b85b5c022366 0x480545c2dae0111b 0x746cf87ffc0001f7 0x83a367c3ffe0000f

def z436 : W := mkw 0x00a8080010020104 0x4805404000801008 0x0000000000000000 0x0000000000000000

def z437 : W := mkw 0x816008125fc223eb 0xd40b004092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z438 : W := mkw 0x86fffef91b7ba1c0 0x3c37fff7c8dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z439 : W := mkw 0x00000000004022ea 0x9000000000020117 0x40400000000001e0 0x020200000000000f

def z440 : W := mkw 0x0000900800041000 0x0000048040002080 0xb32af80e003e1e12 0x359957c07001f0f0

def z441 : W := mkw 0x0006910d80000000 0x000034886c000000 0x0408000fe0000003 0x002040007f000000

def z442 : W := mkw 0x7c0166e0203ddc00 0x03e00b370101eee0 0xbbb3fff0003ffe1c 0x3ddd9fff8001fff0

def z443 : W := mkw 0x21000116edc06eea 0x91080008b76e0377 0xc44c000fffc01fe3 0xc62260007ffe00ff

def z444 : W := mkw 0x239d2271e900e44a 0x111ce9138f480722 0x04810071e001e005 0x082408038f000f00

def z445 : W := mkw 0x03574736cf800000 0x001aba39b67c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z446 : W := mkw 0x21000000e000440a 0x0108000007000220 0x04000001e0000001 0x002000000f000000

def z447 : W := mkw 0x7c00b0c9203ddc00 0x03e005864901eee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z448 : W := mkw 0x040146a000308000 0x00200a3500018400 0x0810078000000008 0x0040803c00000000

def z449 : W := mkw 0xfd1fffffffffffea 0xbfe8ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z450 : W := mkw 0x029d204100000000 0x0014e90208000000 0x0000000000000000 0x0000000000000000

def z451 : W := mkw 0x210003b6cde0aaea 0x9108001db66f0557 0x485407801fc001e8 0xc242a03c00fe000f

def z452 : W := mkw 0x7c07f54da01d5c00 0x03e03faa6d00eae0 0x952a780fe01e1e13 0x14a953c07f00f0f0

def z453 : W := mkw 0x240167e4a039cc00 0x01200b3f2501ce60 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z454 : W := mkw 0x840166e0007ba1c0 0x3c200b370003dd0e 0x7bf3fff0003fe1fc 0x3bdf9fff8001ff0f

def z455 : W := mkw 0x8c62dd8e16ffbbe1 0xfc6316ec70b7fddf 0xfbffff8e1ffffffa 0xffdffffc70ffffff

def z456 : W := mkw 0x7c000080203fff66 0x4be000040101fffb 0xc3c30000003fffe0 0x3e1e18000001ffff

def z457 : W := mkw 0x00000010094020c0 0x10000000804a0106 0x404400001fc001e0 0xc202200000fe000f

def z458 : W := mkw 0x7800000020045c00 0x03c00000010022e0 0x8000000000001e00 0x04000000000000f0

def z459 : W := mkw 0x88624d8616f20ba1 0xc443126c30b7905d 0x485407801fc001e8 0xc242a03c00fe000f

def z460 : W := mkw 0x11a8bb7ffd8f7766 0x488d45dbffec7bbb 0xffffffffffffffff 0xffffffffffffffff

def z461 : W := mkw 0x00196c4012000000 0x0000cb6200900000 0x1020780000000010 0x008103c000000000

def z462 : W := mkw 0x8862dd0e16961101 0x444316e870b4b088 0x393eff8e1fde001a 0xd1c9f7fc70fef000

def z463 : W := mkw 0x0000204000090000 0x0000010200004800 0x33a3f870003fe014 0x399d1fc38001ff00

def z464 : W := mkw 0x23e693bfede0eeea 0x911f349dff6f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z465 : W := mkw 0x03e6dd0fd6800000 0x001f36e87eb40000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z466 : W := mkw 0x21000336ed804e2a 0x81080019b76c0271 0xac1c87ffffc01e0f 0xc560e43ffffe00f0

def z467 : W := mkw 0x7c0522e1a03ddc00 0x03e029170d01eee0 0x87830071e03ffe05 0x3c3c18038f01fff0

def z468 : W := mkw 0x00a8b85b5c061320 0x400545c2dae03099 0xf76ef87ffc3e1ff7 0xb7bb77c3ffe1f0ff

def z469 : W := mkw 0x7d07f7ffedbddc00 0x03e83fbfff6deee0 0xbfbffffffffffe1f 0xfdfdfffffffffff0

def z470 : W := mkw 0x0407f7ed80398000 0x00203fbf6c01cc00 0x3fbbffffe03fe01f 0x39fddfffff01ff00

def z471 : W := mkw 0x1000b049000d1000 0x0080058248006880 0x11227800001e0010 0x108913c00000f000

def z472 : W := mkw 0x250167f6edf9eeea 0x91280b3fb76fcf77 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x14b9ba7b7d0ff766 0x78a5cdd3dbe87fbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z474 : W := mkw 0x841966f00b79a0c0 0x3c20cb37805bcd06 0x089107f003c1e00c 0x4844883f801e0f00

def z475 : W := mkw 0xfc67ffedb23fdd01 0x47e33fff6d91fee8 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z476 : W := mkw 0x7c1ffffdbb3ddc00 0x03e0ffffedd9eee0 0xbfbffffffffffe1f 0xfdfdfffffffffff0

def z477 : W := mkw 0x84196ef27f7be7e2 0x3c20cb7793fbdf3f 0xffffffffffffffff 0xffffffffffffffff

def z478 : W := mkw 0x8842458606f00aa1 0x8442122c30378055 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z479 : W := mkw 0x0000000264004622 0x0000000013200231 0x8408000fe0001e03 0x042040007f0000f0

def z480 : W := mkw 0x21a8bbfffde0eeea 0x910d45dfffef0777 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z481 : W := mkw 0x0800000000041a21 0xc0400000000020d1 0x8000000000001e00 0x04000000000000f0

def z482 : W := mkw 0x041966f00939a040 0x3820cb378049cd02 0x3bb3fff0003fe01c 0x39dd9fff8001ff00

def z483 : W := mkw 0x8842458402f61ba1 0xc442122c2017b0dd 0xcb52078003fe1fe8 0x765a903c001ff0ff

def z484 : W := mkw 0x33ffffffffefffee 0xd99fffffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x200000926c60eeea 0x9100000493630777 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z486 : W := mkw 0x000000800060a0c0 0x1000000400030506 0x42c100000021e1e0 0x2a16080000010f0f

def z487 : W := mkw 0x2100010480800808 0x8108000824040040 0x0000000000000000 0x0000000000000000

def z488 : W := mkw 0x8000080012420180 0x040000400092100c 0x404400001fc001e0 0xc202200000fe000f

def z489 : W := mkw 0x86fffc49121b0100 0x2c37ffe24890d808 0x11227800001e0010 0x108913c00000f000

def z490 : W := mkw 0x7d07f7efe4bdde2a 0x83e83fbf7f25eef1 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z491 : W := mkw 0x21196ff6ffe0eeea 0x9108cb7fb7ff0777 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z492 : W := mkw 0x041922f00969a0c0 0x3820c917804b4d06 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z493 : W := mkw 0x90b8b85b7f4f77e6 0x7c85c5c2dbfa7bbf 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z494 : W := mkw 0x8862918e04f61ba1 0xc443148c7027b0dd 0xc34a000e003e1fe2 0x361a50007001f0ff

def z495 : W := mkw 0x04192a70190ba140 0x3820c95380c85d0a 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z496 : W := mkw 0x98e2dd8f76f65fa7 0xc4c716ec7bb7b2fd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z497 : W := mkw 0x210003a6e4a0ce2a 0x8108001d37250671 0xae9987ffe021fe0f 0x2d74cc3fff010ff0

def z498 : W := mkw 0xa50003b6edfbefea 0xbd28001db76fdf7f 0xefdf87ffffffffef 0xff7efc3fffffffff

def z499 : W := mkw 0x0020980810061100 0x400104c040803088 0x11227800001e0010 0x108913c00000f000

def z500 : W := mkw 0x0000000020004400 0x0000000001000220 0xa689807fe021fe07 0x2d344c03ff010ff0

def z501 : W := mkw 0x7be6910fe4845c00 0x03df34887f2422e0 0x8408000fe0001e03 0x042040007f0000f0

def z502 : W := mkw 0x03f8b85b5f800000 0x001fc5c2dafc0000 0x342cf87fffc00017 0xc1a167c3fffe0000

def z503 : W := mkw 0x14a9fefb7c3ff766 0x48a54ff7dbe1ffbb 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z504 : W := mkw 0x8060980a16c613a1 0xc40304c050b6309d 0xf36ef80e1ffe1ff2 0xf79b77c070fff0ff

def z505 : W := mkw 0x31a8ba7bfd0ff76e 0x598d45d3dfe87fbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z506 : W := mkw 0x12fffc5b7e0f7766 0x4897ffe2dbf07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z507 : W := mkw 0x7806b14da00d5c00 0x03c0358a6d006ae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z508 : W := mkw 0x0842010400800801 0x8042100820040040 0x0000000000000000 0x0000000000000000

def z509 : W := mkw 0x8862dc8812761181 0x444316e44093b08c 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z510 : W := mkw 0x7c0767e5a039cc00 0x03e03b3f2d01ce60 0x0c9107f1e001e00d 0x0864883f8f000f00

def z511 : W := mkw 0x01196f76df800000 0x0008cb7bb6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z512 : W := mkw 0x10a808127c0f7766 0x4885404093e07bbb 0xc3c700001c3fffe0 0xbe1e380000e1ffff

def z513 : W := mkw 0x94996ef17b7be5c6 0x3ca4cb778bdbdf2e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z514 : W := mkw 0x80184c901b7221c0 0x3c00c26480db910e 0x7b76ff801ffe01f8 0xf3dbb7fc00fff00f

def z515 : W := mkw 0x0007472480000000 0x00003a3924000000 0x0810078000000008 0x0040803c00000000

def z516 : W := mkw 0x00a8b85b7c006662 0x000545c2dbe00333 0xf6edf87ffc21fff7 0xafb76fc3ffe10fff

def z517 : W := mkw 0x2107f7ffede0eeea 0x91083fbfff6f0777 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z518 : W := mkw 0x7405b269a00dd400 0x03a02d934d006ea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z519 : W := mkw 0x84b9fefb5f7ba1c0 0x3c25cff7dafbdd0e 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z520 : W := mkw 0x0315022081000000 0x0018a81104080000 0x0000000000000000 0x0000000000000000

def z521 : W := mkw 0x010000126dc066ea 0x90080000936e0337 0xe6cd807fffe1ffe7 0xef366c03ffff0fff

def z522 : W := mkw 0x00196ef01b60a0c0 0x1000cb7780db0506 0x7af5fff01fe1e1fc 0xebd7afff80ff0f0f

def z523 : W := mkw 0x0005226180000000 0x000029130c000000 0x04000071e0000005 0x002000038f000000

def z524 : W := mkw 0x8c7bfdce16ff1ba1 0xec63dfee70b7f8dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z525 : W := mkw 0x7caffffffc3ddc00 0x03e57fffffe1eee0 0xbfbffffffc3ffe1f 0xbdfdffffffe1fff0

def z526 : W := mkw 0x7fffffffffbfff66 0x4bfffffffffdfffb 0xffffffffffffffff 0xffffffffffffffff

def z527 : W := mkw 0x8860088216f61ba1 0xc443004410b7b0dd 0xc34600001ffe1fe0 0xf61a300000fff0ff

def z528 : W := mkw 0x0100000001c00088 0x90080000000e0004 0x0000000003c00000 0x40000000001e0000

def z529 : W := mkw 0x03ff4f36df800000 0x001ffa79b6fc0000 0x081407801fc00008 0xc040a03c00fe0000

def z530 : W := mkw 0x8040000002c00081 0x8402000000160004 0x0000000003c00000 0x40000000001e0000

def z531 : W := mkw 0x0000000000022366 0x480000000000111b 0x40400000000001e0 0x020200000000000f

def z532 : W := mkw 0x87f96ef25ffba1c0 0x3c3fcb7792ffdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z533 : W := mkw 0x8fffffffdfffbbe1 0xfc7ffffffefffddf 0xffffffffffffffff 0xffffffffffffffff

def z534 : W := mkw 0x10a8b9df7cef7fe6 0xc88545cefbe77bff 0xffffffffffffffff 0xffffffffffffffff

def z535 : W := mkw 0x790693bfede4feea 0x93c8349dff6f27f7 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z536 : W := mkw 0x7c1ff7fda93dfc40 0x3be0ffbfed49efe2 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z537 : W := mkw 0x03f808125fc022ea 0x901fc04092fe0117 0x404400001fc001e0 0xc202200000fe000f

def z538 : W := mkw 0x840002b0097ba1c0 0x3c200015804bdd0e 0x6bd787f01fffe1ec 0xfb5ebc3f80ffff0f

def z539 : W := mkw 0x7d07f7fde93dfc4a 0x13e83fbfef49efe2 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z540 : W := mkw 0x03fe991fdf800000 0x001ff4c8fefc0000 0x040c000fffc00003 0xc02060007ffe0000

def z541 : W := mkw 0x1000000020096446 0x0880000001004b22 0x008100000001e000 0x0804080000000f00

def z542 : W := mkw 0x8800000000161101 0x444000000000b088 0x01020000001e0000 0x100810000000f000

def z543 : W := mkw 0x1000204120094400 0x0080010209004a20 0x04810071e001e005 0x082408038f000f00

def z544 : W := mkw 0x7d0003b6edfdfeea 0x93e8001db76feff7 0xefdf87ffffffffef 0xff7efc3fffffffff

def z545 : W := mkw 0x03eeb95fdc800000 0x001f75cafee40000 0x342cf87ffc000017 0x81a167c3ffe00000

def z546 : W := mkw 0x9862dd8e36ff7fe7 0xccc316ec71b7fbff 0xfbffff8e1ffffffa 0xffdffffc70ffffff

def z547 : W := mkw 0x7c02d58c203ddc00 0x03e016ac6101eee0 0xbbbbff8e003ffe1a 0x3ddddffc7001fff0

def z548 : W := mkw 0x1000900920045400 0x00800480490022a0 0x8408000fe0001e03 0x042040007f0000f0

def z549 : W := mkw 0x20000220a000c400 0x0100001105000620 0x04810071e001e005 0x082408038f000f00

def z550 : W := mkw 0x0062dd8e16e00aa0 0x800316ec70b70055 0xfa7cff8e1fe01ffa 0xe7d3e7fc70ff00ff

def z551 : W := mkw 0x0802458400300800 0x0040122c20018040 0x0810078000000008 0x0040803c00000000

def z552 : W := mkw 0x31a093bfede4feee 0xd18d049dff6f27f7 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z553 : W := mkw 0x74adba7bfc0ff766 0x4ba56dd3dfe07fbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z554 : W := mkw 0x100000126c0f7766 0x4880000093607bbb 0xe7cf807ffc3fffe7 0xbf3e7c03ffe1ffff

def z555 : W := mkw 0x80000000004221c0 0x3c0000000002110e 0x40400000000001e0 0x020200000000000f

def z556 : W := mkw 0x10a8bafb7d6ff7e6 0x588545d7dbeb7fbf 0xffffffffffffffff 0xffffffffffffffff

def z557 : W := mkw 0x0398001049000000 0x001cc00082480000 0x0000000000000000 0x0000000000000000

def z558 : W := mkw 0x000002a001608080 0x10000015000b0404 0x0810078003c00008 0x4040803c001e0000

def z559 : W := mkw 0x801828501b4b21c0 0x3c00c14280da590e 0x73e7f8701fffe1f4 0xfb9f3fc380ffff0f

def z560 : W := mkw 0x149922716909e446 0x38a4c9138b484f22 0x04810071e001e005 0x082408038f000f00

def z561 : W := mkw 0x8bffffffdff00881 0x845ffffffeff8044 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z562 : W := mkw 0x0088205148000000 0x000441028a400000 0x04000071e0000005 0x002000038f000000

def z563 : W := mkw 0x039d2377cd800000 0x001ce91bbe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z564 : W := mkw 0x210002b0e960eeea 0x91080015874b0777 0xc6c10071e021ffe5 0x2e3608038f010fff

def z565 : W := mkw 0x079d2271c909a040 0x383ce9138e484d02 0x04810071e001e005 0x082408038f000f00

def z566 : W := mkw 0x210000926de0eeea 0x91080004936f0777 0xc2c500001fe1ffe0 0xee16280000ff0fff

def z567 : W := mkw 0x841146b00b70a0c0 0x34208a35805b8506 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z568 : W := mkw 0x10882851780b6546 0x088441428bc05b2a 0x77e7f871fc3fe1f5 0xbbbf3fc38fe1ff0f

def z569 : W := mkw 0x2000008000608888 0x9100000400030444 0x0000000000000000 0x0000000000000000

def z570 : W := mkw 0x7c06918da03ddc00 0x03e0348c6d01eee0 0x878b000fe03ffe03 0x3c3c58007f01fff0

def z571 : W := mkw 0x8c5b6ff41bfba9c1 0xbc62db7fa0dfdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z572 : W := mkw 0x10a8b859780f7546 0x488545c2cbc07baa 0x15a37871e01fe015 0x18ad1bc38f00ff00

def z573 : W := mkw 0x7407f76da009c400 0x03a03fbb6d004e20 0x3cb9ffffe001e01f 0x09e5cfffff000f00

def z574 : W := mkw 0x90a8fcdb7e7f77e6 0x4c8547e6dbf3fbbf 0xffffffffffffffff 0xffffffffffffffff

def z575 : W := mkw 0xa862dd8e36f6ffeb 0xd54316ec71b7b7ff 0xfbffff8e1ffffffa 0xffdffffc70ffffff

def z576 : W := mkw 0x0411022001008000 0x3020881100080400 0x0000000000000000 0x0000000000000000

def z577 : W := mkw 0xfc196ef03b7ffdc0 0x3fe0cb7781dbffee 0xfbf7fff01ffffffc 0xffdfbfff80ffffff

def z578 : W := mkw 0x00a0900b44000000 0x000504805a200000 0x0408000fe0000003 0x002040007f000000

def z579 : W := mkw 0x841146a0037ba1c0 0x3c208a35001bdd0e 0x4bd3078003ffe1e8 0x7a5e983c001fff0f

def z580 : W := mkw 0x1088b059680d7446 0x08844582cb406ba2 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z581 : W := mkw 0x04196e701b09a040 0x3820cb7380d84d02 0x38b5fff01fc1e01c 0xc9c5afff80fe0f00

def z582 : W := mkw 0x5c07f5cd003d1800 0x02e03fae6801e8c0 0xbb3aff8e003e1e1a 0x35d9d7fc7001f0f0

def z583 : W := mkw 0x7daffffffdffffee 0xdbed7fffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z584 : W := mkw 0x13ffff7fff8d5400 0x009ffffbfffc6aa0 0xbfbffffffffffe1f 0xfdfdfffffffffff0

def z585 : W := mkw 0x8c1bfffc1b7fb9c0 0x3c60dfffe0dbfdce 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z586 : W := mkw 0x10a0900b640f7766 0x488504805b207bbb 0xc7cb000fe03fffe3 0x3e3e58007f01ffff

def z587 : W := mkw 0x02fffc5b5e000000 0x0017ffe2daf00000 0x342cf87ffc000017 0x81a167c3ffe00000

def z588 : W := mkw 0x0000018400200800 0x0000000c20010040 0xaa18878e00201e0a 0x2550c43c700100f0

def z589 : W := mkw 0x02f8080012000000 0x0017c04000900000 0x0000000000000000 0x0000000000000000

def z590 : W := mkw 0x7d07f7eda1fddc88 0x93e83fbf6d0feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z591 : W := mkw 0x5caffc49101f1104 0x4ae57fe24880f888 0x11227800001e0010 0x108913c00000f000

def z592 : W := mkw 0x0008205008092040 0x0800410280404902 0x008100700001e004 0x0804080380000f00

def z593 : W := mkw 0x21209bbefde6ffea 0xd10904ddf7ef37ff 0xffffffffffffffff 0xffffffffffffffff

def z594 : W := mkw 0x7c8ff7fde83dfc46 0x0be47fbfef41efe2 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z595 : W := mkw 0x0862900800041001 0x4043148040002080 0x0000000000000000 0x0000000000000000

def z596 : W := mkw 0x12fffc49120f1104 0x4897ffe248907888 0x11227800001e0010 0x108913c00000f000

def z597 : W := mkw 0x00082840100b0100 0x0800414200805808 0x11227800001e0010 0x108913c00000f000

def z598 : W := mkw 0x1020980a340f7766 0x488104c051a07bbb 0xf3eff80e1c3ffff2 0xbf9f7fc070e1ffff

def z599 : W := mkw 0xfc07f7eda07ffdc0 0x3fe03fbf6d03ffee 0xfffbffffe03fffff 0x3fffdfffff01ffff

def z600 : W := mkw 0x7c07f7fda97dfcc0 0x13e03fbfed4befe6 0xffffffffffffffff 0xffffffffffffffff

def z601 : W := mkw 0x98eafc5b7e1f7767 0x4cc757e2dbf0fbbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z602 : W := mkw 0x8439fefa1f7fb3e0 0x7c21cff7d0fbfd9f 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z603 : W := mkw 0x2902d7beedf4feea 0x914816bdf76fa7f7 0xffffffffffffffff 0xffffffffffffffff

def z604 : W := mkw 0xa962dfae97f69ba9 0xd54b16fd74bfb4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z605 : W := mkw 0x23ffff7fff80e44a 0x111ffffbfffc0722 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z606 : W := mkw 0x21000336ed80ee6a 0x91080019b76c0773 0x8489007fe001fe07 0x0c244803ff000ff0

def z607 : W := mkw 0x8b77dfae97f61ba1 0xc45bbefd74bfb0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z608 : W := mkw 0x00a808127c026766 0x4805404093e0133b 0xe6cd807ffc21ffe7 0xaf366c03ffe10fff

def z609 : W := mkw 0x84192a701b4ba1c0 0x3c20c95380da5d0e 0x40c500701fc1e1e4 0xca06280380fe0f0f

def z610 : W := mkw 0x7c07f7ffec3dfe62 0x03e03fbfff61eff3 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z611 : W := mkw 0x10a8b849300f5504 0x488545c249807aa8 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z612 : W := mkw 0x10a8b859180f3144 0x488545c2c8c0798a 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z613 : W := mkw 0x03e7f76fc4800000 0x001f3fbb7e240000 0x3c38ffffe000001f 0x01e1c7ffff000000

def z614 : W := mkw 0x00a8981a5c063366 0x480544c0d2e0319b 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z615 : W := mkw 0x296293beede4feeb 0xd14b149df76f27f7 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z616 : W := mkw 0x98a8b8db7c7f7fe7 0xccc545c6dbe3fbff 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z617 : W := mkw 0x10a8b85b7c0d5400 0x008545c2dbe06aa0 0xb7aff87ffc3ffe17 0xbdbd7fc3ffe1fff0

def z618 : W := mkw 0x9bffffffffff7fe7 0xccdffffffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0x0042450402800000 0x0002122820140000 0x0810078003c00008 0x4040803c001e0000

def z620 : W := mkw 0x740000002009c400 0x03a0000001004e20 0x008100000001e000 0x0804080000000f00

def z621 : W := mkw 0x239d23f7ede0eeea 0x911ce91fbf6f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z622 : W := mkw 0x7effffedb23ddc00 0x03f7ffff6d91eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z623 : W := mkw 0x04196ef01b398000 0x0020cb7780d9cc00 0x3bb7fff01fffe01c 0xf9ddbfff80ffff00

def z624 : W := mkw 0x84004c80127ba1c0 0x3c2002640093dd0e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z625 : W := mkw 0x23ffff7fff804e2a 0x811ffffbfffc0271 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z626 : W := mkw 0x6c07d7ac80349800 0x03603ebd6401a4c0 0xbb3aff8e003e1e1a 0x35d9d7fc7001f0f0

def z627 : W := mkw 0xa4196ff4bb7bedc0 0x3d20cb7fa5dbdf6e 0xffffffffffffffff 0xffffffffffffffff

def z628 : W := mkw 0x039ff77dc9000000 0x001cffbbee480000 0x3c38ffffe000001f 0x01e1c7ffff000000

def z629 : W := mkw 0xec1f6ff49b7ba9c0 0x3f60fb7fa4dbdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z630 : W := mkw 0x01000336cdc022ea 0x90080019b66e0117 0x6c5c87ffffc001ef 0xc362e43ffffe000f

def z631 : W := mkw 0x00a828525c0b2366 0x4805414292e0591b 0x73e7f8701c3fe1f4 0xbb9f3fc380e1ff0f

def z632 : W := mkw 0xec67dfae96f69ba1 0xc7633efd74b7b4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z633 : W := mkw 0x84196ff61ffbabe0 0xbc20cb7fb0ffdd5f 0xfbfffffe1ffffffe 0xffdffffff0ffffff

def z634 : W := mkw 0x0862dd8e16b41800 0x004316ec70b5a0c0 0xbb3eff8e1ffe1e1a 0xf5d9f7fc70fff0f0

def z635 : W := mkw 0x200003b6ec20ee62 0x0100001db7610773 0xeedd87fffc21ffef 0xaf76ec3fffe10fff

def z636 : W := mkw 0x1080000160004406 0x008400000b000220 0x04000001e0000001 0x002000000f000000

def z637 : W := mkw 0x80196e701b4221c0 0x3c00cb7380da110e 0x7874fff01fc001fc 0xc3c3a7ff80fe000f

def z638 : W := mkw 0x8c73dfae17f69ba1 0xf4639efd70bfb4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z639 : W := mkw 0x78aeb95ffc0f7f66 0x4bc575caffe07bfb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z640 : W := mkw 0xa1600bb6ffe2efeb 0xd50b005db7ff177f 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z641 : W := mkw 0x8c7bfc48121f1101 0x6c63dfe24090f888 0x11227800001e0010 0x108913c00000f000

def z642 : W := mkw 0x7806d58da0345c00 0x03c036ac6d01a2e0 0xbf3aff8fe03e1e1b 0x35f9d7fc7f01f0f0

def z643 : W := mkw 0x200003a4a060eeea 0x9100001d25030777 0xeed987ffe021ffef 0x2f76cc3fff010fff

def z644 : W := mkw 0xfceffffffeffffe7 0xcfe77ffffff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z645 : W := mkw 0x6c00008000308800 0x0360000400018440 0x0000000000000000 0x0000000000000000

def z646 : W := mkw 0x0007f44900000000 0x00003fa248000000 0x1020780000000010 0x008103c000000000

def z647 : W := mkw 0x210003b6cde08888 0x9108001db66f0444 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z648 : W := mkw 0x235747a483e08888 0x911aba3d241f0444 0x0810078003c00008 0x4040803c001e0000

def z649 : W := mkw 0x2000018624e0eeea 0x9100000c31270777 0xeadd878e1fe1ffea 0xef56ec3c70ff0fff

def z650 : W := mkw 0x210003a685e08aa8 0x9108001d342f0455 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z651 : W := mkw 0x0000008000600080 0x0000000400030004 0x6a5487801fe001e8 0xe352a43c00ff000f

def z652 : W := mkw 0xabfffffffff6ffeb 0xd55fffffffffb7ff 0xffffffffffffffff 0xffffffffffffffff

def z653 : W := mkw 0x80180ab01b62a1c0 0x3c00c05580db150e 0x6ad587f01fe1e1ec 0xeb56ac3f80ff0f0f

def z654 : W := mkw 0x10a8b85b7c045626 0x408545c2dbe022b1 0xb42cf87ffc001e17 0x85a167c3ffe000f0

def z655 : W := mkw 0x03840001c0000000 0x001c20000e000000 0x04000001e0000001 0x002000000f000000

def z656 : W := mkw 0x6806010480000800 0x0340300824000040 0x0000000000000000 0x0000000000000000

def z657 : W := mkw 0x8000008000720180 0x040000040003900c 0x43420000003e01e0 0x321a10000001f00f

def z658 : W := mkw 0x5405204100090000 0x02a0290208004800 0x0000000000000000 0x0000000000000000

def z659 : W := mkw 0x10afff7ffc0f7766 0x48857ffbffe07bbb 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z660 : W := mkw 0x03ffff7fff806662 0x001ffffbfffc0333 0xfefdffffffe1ffff 0xeff7efffffff0fff

def z661 : W := mkw 0x02ffff6d92000000 0x0017fffb6c900000 0x3c38ffffe000001f 0x01e1c7ffff000000

def z662 : W := mkw 0xa5196ef0fb7be5ca 0x3d28cb7787dbdf2e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z663 : W := mkw 0x0000000204000220 0x0000000010200011 0xe24c800e1c201fe2 0xa712640070e100ff

def z664 : W := mkw 0x80004c0012120100 0x0400026000909008 0x11227800001e0010 0x108913c00000f000

def z665 : W := mkw 0xfc7fffffbfffffe1 0xffe3fffffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z666 : W := mkw 0x0060000204800221 0xc003000010240011 0x0000000000000000 0x0000000000000000

def z667 : W := mkw 0x010001964de02aea 0x9008000cb26f0157 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z668 : W := mkw 0x2007f7eda020cc00 0x01003fbf6d010660 0xbeb9ffffe021fe1f 0x2df5cfffff010ff0

def z669 : W := mkw 0xa94247b6eff0eeeb 0x954a123db77f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z670 : W := mkw 0x8962dd9e5ff63beb 0xd44b16ecf2ffb1df 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z671 : W := mkw 0x000002300900a040 0x1000001180480502 0x008100700001e004 0x0804080380000f00

def z672 : W := mkw 0x7c67ffefb6bddc00 0x03e33fff7db5eee0 0xbfbffffffffffe1f 0xfdfdfffffffffff0

def z673 : W := mkw 0x23ffffffdfe08888 0x911ffffffeff0444 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z674 : W := mkw 0x83ffff7fdfc221c0 0x3c1ffffbfefe110e 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z675 : W := mkw 0x7c07f4c9203ddc00 0x03e03fa64901eee0 0x93a37800003ffe10 0x3c9d1bc00001fff0

def z676 : W := mkw 0xa1004fb6fff2efea 0x9508027db7ff977f 0xffffffffffffffff 0xffffffffffffffff

def z677 : W := mkw 0x8842440002100001 0x0442122000108000 0x0000000000000000 0x0000000000000000

def z678 : W := mkw 0x03ffb37fcd800000 0x001ffd9bfe6c0000 0x0408007fe0000007 0x00204003ff000000

def z679 : W := mkw 0x00a8b85b5c0b2140 0x080545c2dae0590a 0x77eff87ffc3fe1f7 0xbbbf7fc3ffe1ff0f

def z680 : W := mkw 0x8c196ef01b7fbbe1 0xfc60cb7780dbfddf 0xfbf7fff01ffffffc 0xffdfbfff80ffffff

def z681 : W := mkw 0x10a0900900041004 0x4085048048002080 0x0000000000000000 0x0000000000000000

def z682 : W := mkw 0x7c0ffffdb83ffd40 0x0be07fffedc1ffea 0xfffffffffc3fffff 0xbfffffffffe1ffff

def z683 : W := mkw 0x8820988a14761ba1 0xc44104c450a3b0dd 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z684 : W := mkw 0x0862d58e04b41a21 0xc04316ac7025a0d1 0xbb3aff8e003e1e1a 0x35d9d7fc7001f0f0

def z685 : W := mkw 0x31a8b95ffc8f7f6e 0xc98d45caffe47bfb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z686 : W := mkw 0x7c07f7efa4fddea0 0x83e03fbf7d27eef5 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x748d2271e809e446 0x0ba469138f404f22 0x04810071e001e005 0x082408038f000f00

def z688 : W := mkw 0x0401644000190000 0x00200b220000c800 0x11227800001e0010 0x108913c00000f000

def z689 : W := mkw 0x1088204100090004 0x0884410208004800 0x0000000000000000 0x0000000000000000

def z690 : W := mkw 0x6405022080008000 0x0320281104000400 0x0000000000000000 0x0000000000000000

def z691 : W := mkw 0x10882051680f7766 0x488441028b407bbb 0xc7c30071e03fffe5 0x3e3e18038f01ffff

def z692 : W := mkw 0x85196ef25ffba3ea 0xbc28cb7792ffdd1f 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z693 : W := mkw 0x0862918e04e41aa1 0xc043148c702720d5 0xea5c878e1fe01fea 0xe752e43c70ff00ff

def z694 : W := mkw 0x0000448000300000 0x0000022400018000 0x3b32ff80003e0018 0x31d997fc0001f000

def z695 : W := mkw 0x8060080012020101 0x4403004000901008 0x0000000000000000 0x0000000000000000

def z696 : W := mkw 0x8862dd8e16f00881 0x844316ec70b78044 0x383cff8e1fc0001a 0xc1c1e7fc70fe0000

def z697 : W := mkw 0x0862990e14861b21 0xc04314c870a430d9 0xf36ef80e1c3e1ff2 0xb79b77c070e1f0ff

def z698 : W := mkw 0x18eab95f7c8f7f67 0xc8c755cafbe47bfb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z699 : W := mkw 0x88eafddf5ef61ba1 0xc44757eefaf7b0dd 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z700 : W := mkw 0x210003b4e9e0ecca 0x9108001da74f0766 0x0c9107f1e3c1e00d 0x4864883f8f1e0f00

def z701 : W := mkw 0x10a8b84b740f5726 0x488545c25ba07ab9 0x952a780fe01e1e13 0x14a953c07f00f0f0

def z702 : W := mkw 0x10082850380f7766 0x4880414281c07bbb 0xf3e7f8701c3ffff4 0xbf9f3fc380e1ffff

def z703 : W := mkw 0x70040001a0004400 0x038020000d000220 0x04000001e0000001 0x002000000f000000

def z704 : W := mkw 0x83ffff7fdfc203a1 0xc41ffffbfefe101d 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z705 : W := mkw 0x0c03f7ec003d9800 0x00601fbf6001ecc0 0xbbbbfffe003ffe1e 0x3ddddffff001fff0

def z706 : W := mkw 0x20000104a0004c00 0x0100000825000260 0x8408000fe0001e03 0x042040007f0000f0

def z707 : W := mkw 0x8060998e16e61ba1 0xc40304cc70b730dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z708 : W := mkw 0x7806b3eda02ddc00 0x03c0359f6d016ee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z709 : W := mkw 0x0862dd8e16f41aa0 0x804316ec70b7a0d5 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z710 : W := mkw 0xd866dd8f16f61ba1 0xc6c336ec78b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z711 : W := mkw 0xf4652a63b6cbc7a1 0xc7a329531db65e3d 0x44c50071ffc1e1e5 0xca2628038ffe0f0f

def z712 : W := mkw 0x7966910fe4845e2b 0xc3cb34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z713 : W := mkw 0x80186cd01b7b21c0 0x3c00c36680dbd90e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z714 : W := mkw 0x0c07f7ed803d9800 0x00603fbf6c01ecc0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z715 : W := mkw 0x3000b269a00dd400 0x018005934d006ea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z716 : W := mkw 0x07ffff7fdf890000 0x283ffffbfefc4800 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z717 : W := mkw 0xff57f7eda3fddc80 0x37fabfbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z718 : W := mkw 0x8f5747a483f08881 0xb47aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z719 : W := mkw 0xfd47f7eda3fddc89 0x97ea3fbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z720 : W := mkw 0x03ff4f36df822366 0x481ffa79b6fc111b 0x485407801fc001e8 0xc242a03c00fe000f

def z721 : W := mkw 0x21000336cd800808 0x81080019b66c0040 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z722 : W := mkw 0x80b808125e022366 0x6c05c04092f0111b 0x404400001c0001e0 0x8202200000e0000f

def z723 : W := mkw 0x6bffff7fdf800800 0x035ffffbfefc0040 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z724 : W := mkw 0x200001966ce0eeea 0x9100000cb3670777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z725 : W := mkw 0x84114eb01b72a1c0 0x34208a7580db950e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z726 : W := mkw 0x85196ef05b7ba1ca 0x3c28cb7782dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z727 : W := mkw 0x03ffb37fcd800000 0x001ffd9bfe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z728 : W := mkw 0xdfffff7fdf9f1101 0x46fffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z729 : W := mkw 0x4fffff7fdf900000 0x027ffffbfefc8000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z730 : W := mkw 0x7c01f6e9203ddc00 0x03e00fb74901eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z731 : W := mkw 0x00a808125c4223ee 0xd805404092e2111f 0x404400001c0001e0 0x8202200000e0000f

def z732 : W := mkw 0x13e8b85b7c8f7766 0x489f45c2dbe47bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z733 : W := mkw 0x31a8bbed91ef998c 0xd98d45df6c8f7ccc 0x19327f8003de0018 0x50c993fc001ef000

def z734 : W := mkw 0xfc000080207ddc81 0x87e000040103eee4 0x83830000003ffe00 0x3c1c18000001fff0

def z735 : W := mkw 0x8862dd8c12761981 0x444316ec6093b0cc 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z736 : W := mkw 0xa5196d46f69b4f2a 0xad28cb6a37b4da79 0x952a780fe01e1e13 0x14a953c07f00f0f0

def z737 : W := mkw 0x03ffdf3fdf800000 0x001ffef9fefc0000 0x0c1c078fffc0000b 0xc060e03c7ffe0000

def z738 : W := mkw 0x57ffff7fdf890000 0x02bffffbfefc4800 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z739 : W := mkw 0x20000080206befea 0x9900000401035f7f 0xc3c30000003fffe0 0x3e1e18000001ffff

def z740 : W := mkw 0x01000326c5800000 0x00080019362c0000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z741 : W := mkw 0x0000918e04e41aa0 0x8000048c702720d5 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z742 : W := mkw 0x98ca65d56af96cc7 0x8cc6532eab57cb66 0x0c9107f1e3c1e00d 0x4864883f8f1e0f00

def z743 : W := mkw 0x94b1d6ab6774d6a6 0x74a58eb55b3ba6b5 0x8c18078fe3c01e0b 0x4460c03c7f1e00f0

def z744 : W := mkw 0x1088b049200d5404 0x0884458249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z745 : W := mkw 0x290247a481f08888 0x9148123d240f8444 0x0810078003c00008 0x4040803c001e0000

def z746 : W := mkw 0x03fafd5f5f800000 0x001fd7eafafc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z747 : W := mkw 0x5bffff7fdf841000 0x02dffffbfefc2080 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z748 : W := mkw 0x8000dc8812761180 0x040006e44093b08c 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z749 : W := mkw 0x210002b2ed60e6ea 0x11080015976b0737 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z750 : W := mkw 0x03ffff7fdf800221 0xc01ffffbfefc0011 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z751 : W := mkw 0x01a80b36dd822366 0x480d4059b6ec111b 0x6c5c87ffffc001ef 0xc362e43ffffe000f

def z752 : W := mkw 0x5806b049200d5400 0x02c0358249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z753 : W := mkw 0x741922702909e440 0x3ba0c91381484f22 0x008100700001e004 0x0804080380000f00

def z754 : W := mkw 0x00086c501a0b2140 0x0800436280d0590a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z755 : W := mkw 0x300000802069eeee 0x9980000401034f77 0xc2c100000021ffe0 0x2e16080000010fff

def z756 : W := mkw 0x000002b02960e4c0 0x10000015814b0726 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z757 : W := mkw 0xa942d7aca3f4dc89 0x954a16bd651fa6e4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z758 : W := mkw 0x07ffff7fdf8ba140 0x383ffffbfefc5d0a 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z759 : W := mkw 0x7807f76da00d5c00 0x03c03fbb6d006ae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z760 : W := mkw 0x7f17f7eda13ddc00 0x03f8bfbf6d09eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z761 : W := mkw 0x88004d8616f61ba1 0xc440026c30b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z762 : W := mkw 0x2be6910fe4845e2b 0xc15f34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z763 : W := mkw 0x8862dc8a167613a1 0x444316e450b3b09d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z764 : W := mkw 0x13574724a38f7766 0x489aba39251c7bbb 0xcbd3078003ffffe8 0x7e5e983c001fffff

def z765 : W := mkw 0x13b8b85b7d0f7766 0x489dc5c2dbe87bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z766 : W := mkw 0x1c03f7ed203ddc00 0x00e01fbf6901eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z767 : W := mkw 0x300000802064feee 0xd1800004010327f7 0xc2c100000021ffe0 0x2e16080000010fff

def z768 : W := mkw 0x58aeb85b7c0f7766 0x4ac575c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z769 : W := mkw 0x1862910e24845e27 0xc0c31488712422f1 0x8008000e00001e02 0x04004000700000f0

def z770 : W := mkw 0x7c07f669a01dd400 0x03e03fb34d00eea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z771 : W := mkw 0x85196f76df9b0100 0x2c28cb7bb6fcd808 0x3d3effffffde001f 0xd1e9f7fffffef000

def z772 : W := mkw 0x7ff808927fbddc00 0x03ffc04493fdeee0 0x838700001ffffe00 0xfc1c380000fffff0

def z773 : W := mkw 0x10a8b859380f7544 0x488545c2c9c07baa 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z774 : W := mkw 0x78e6910fe4845e27 0xc3c734887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z775 : W := mkw 0x1800b0c9203d5c00 0x00c005864901eae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z776 : W := mkw 0x01004f36df800000 0x00080279b6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z777 : W := mkw 0x03f7df2fd7800000 0x001fbef97ebc0000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z778 : W := mkw 0x01000336cd80a040 0x10080019b66c0502 0x2c9d87ffffc1e00f 0xc964ec3ffffe0f00

def z779 : W := mkw 0x234603b6ede0eeea 0x911a301db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z780 : W := mkw 0x03df6777cf800000 0x001efb3bbe7c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z781 : W := mkw 0x000003b66de0eee2 0x9000001db36f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z782 : W := mkw 0x200047a4a030cc00 0x0100023d25018660 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z783 : W := mkw 0x7ca7f7eda03ddc04 0x43e53fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z784 : W := mkw 0x035fff7d9b800000 0x001afffbecdc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z785 : W := mkw 0x6c0747a480f08880 0x83603a3d24078444 0x0810078003c00008 0x4040803c001e0000

def z786 : W := mkw 0x00e2dd0f56800000 0x000716e87ab40000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z787 : W := mkw 0x8862dc8812761ba1 0xc44316e44093b0dd 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z788 : W := mkw 0xa862dd8e16f69ba9 0xd54316ec70b7b4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z789 : W := mkw 0xfc000080207fffe7 0xcfe000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z790 : W := mkw 0x0007ff6d92000000 0x00003ffb6c900000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z791 : W := mkw 0x200000802060e4ca 0x1100000401030726 0x42c100000021e1e0 0x2a16080000010f0f

def z792 : W := mkw 0x88424d8412f61ba1 0xc442126c2097b0dd 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z793 : W := mkw 0x8be2dd8e56f61ba1 0xc45f16ec72b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z794 : W := mkw 0x01a0933fcd800000 0x000d0499fe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z795 : W := mkw 0x0bffff7fdf941000 0x005ffffbfefca080 0x3d3effffffde001f 0xd1e9f7fffffef000

def z796 : W := mkw 0x040166e02039c400 0x00200b370101ce20 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z797 : W := mkw 0x0062df2e96800000 0x000316f974b40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z798 : W := mkw 0x002008125c022362 0x4001004092e0111b 0x404400001c0001e0 0x8202200000e0000f

def z799 : W := mkw 0x84796ef01b7ba1c1 0x7c23cb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z800 : W := mkw 0x9411f6e9237dd480 0x34a08fb7491beea4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z801 : W := mkw 0xa51167e4a3f9cc88 0xb5288b3f251fce64 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z802 : W := mkw 0x21082270e909e44a 0x1908411387484f22 0x04810071e001e005 0x082408038f000f00

def z803 : W := mkw 0x84a8b8db5c7ba1c0 0x3c2545c6dae3dd0e 0x77eff87ffc3fe1f7 0xbbbf7fc3ffe1ff0f

def z804 : W := mkw 0x241922702909e44a 0x3920c91381484f22 0x008100700001e004 0x0804080380000f00

def z805 : W := mkw 0x000808125c022362 0x0800404092e0111b 0x404400001c0001e0 0x8202200000e0000f

def z806 : W := mkw 0x03ffff7fdf8b0100 0x081ffffbfefc5808 0x3d3effffffde001f 0xd1e9f7fffffef000

def z807 : W := mkw 0xa962dd8e96f61ba9 0xc54b16ec74b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z808 : W := mkw 0x24192270a909e440 0x3920c91385484f22 0x04810071e001e005 0x082408038f000f00

def z809 : W := mkw 0x84016ef01b7ba1c0 0x14200b7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z810 : W := mkw 0x13ffff7fdf890004 0x089ffffbfefc4800 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z811 : W := mkw 0xa10047a483f08888 0x9508023d241f8444 0x0810078003c00008 0x4040803c001e0000

def z812 : W := mkw 0x84196cc0127ba1c0 0x3c20cb660093dd0e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z813 : W := mkw 0x5c00b049201d5400 0x02e005824900eaa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z814 : W := mkw 0x6c0747a480708888 0x93603a3d24038444 0x0810078000000008 0x0040803c00000000

def z815 : W := mkw 0x1088b059680f7766 0x48844582cb407bbb 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z816 : W := mkw 0x01a80b36dd800000 0x000d4059b6ec0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z817 : W := mkw 0x87e6918fc4fba1c0 0x3c3f348c7e27dd0e 0x47cb000fe03fe1e3 0x3a3e58007f01ff0f

def z818 : W := mkw 0x1000b049200f5720 0x4080058249007ab9 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z819 : W := mkw 0x280000802074feea 0x914000040103a7f7 0xc3c30000003fffe0 0x3e1e18000001ffff

def z820 : W := mkw 0x22fffcc93260eeea 0x9117ffe649930777 0xd2e178000021fff0 0x2e970bc000010fff

def z821 : W := mkw 0x749d2271e909e446 0x3ba4e9138f484f22 0x04810071e001e005 0x082408038f000f00

def z822 : W := mkw 0x84996ef05b7ba1c6 0x3c24cb7782dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z823 : W := mkw 0x650503b6ede0eeea 0x9328281db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z824 : W := mkw 0x9c000080207fffe7 0xfce000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z825 : W := mkw 0xd41d6ef11b7ba1c0 0x3ea0eb7788dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z826 : W := mkw 0x10a8b84b340f5724 0x488545c259a07ab9 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z827 : W := mkw 0x10000080206ff7e6 0x5880000401037fbf 0xc3c30000003fffe0 0x3e1e18000001ffff

def z828 : W := mkw 0x200000802060cc88 0x9100000401030664 0x828100000021fe00 0x2c14080000010ff0

def z829 : W := mkw 0x211803b6ede0eeea 0xb908c01db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z830 : W := mkw 0x30000080206dfeea 0x9180000401036ff7 0xc3c30000003fffe0 0x3e1e18000001ffff

def z831 : W := mkw 0x10000080206f7fe6 0xc880000401037bff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z832 : W := mkw 0x10a8981b5c063366 0x488544c0dae0319b 0x404400001c0001e0 0x8202200000e0000f

def z833 : W := mkw 0x210000906960eeea 0x91080004834b0777 0xc2c100000021ffe0 0x2e16080000010fff

def z834 : W := mkw 0x339d2271e909e44e 0x199ce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z835 : W := mkw 0x02fffe7b5f000000 0x0017fff3daf80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z836 : W := mkw 0x7be6910fe4845e26 0x43df34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z837 : W := mkw 0x11882271e9096446 0x088c41138f484b22 0x04810071e001e005 0x082408038f000f00

def z838 : W := mkw 0xef5747a483f08880 0x377aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z839 : W := mkw 0x0357472483800000 0x001aba39241c0000 0x2c1887ffe3c0000f 0x4160c43fff1e0000

def z840 : W := mkw 0xed4747a483f08889 0x976a3a3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z841 : W := mkw 0x87ffff7fdf9ba140 0x3c3ffffbfefcdd0a 0x3dbfffffffdfe01f 0xd9edfffffffeff00

def z842 : W := mkw 0x0019fe791b000000 0x0000cff3c8d80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z843 : W := mkw 0x84b96ef01b7ba1c4 0x7c25cb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z844 : W := mkw 0x7c1ff7eda03ddc00 0x2be0ffbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z845 : W := mkw 0x03e7ff6fd6800000 0x001f3ffb7eb40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z846 : W := mkw 0xa4000080207be5ca 0x3d2000040103df2e 0x43c30000003fe1e0 0x3a1e18000001ff0f

def z847 : W := mkw 0x141922702909e446 0x38a0c91381484f22 0x008100700001e004 0x0804080380000f00

def z848 : W := mkw 0x81e808125fc223ef 0xdc0f404092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z849 : W := mkw 0x03ffff7fdf892040 0x081ffffbfefc4902 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z850 : W := mkw 0x0106933fcd800000 0x00083499fe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z851 : W := mkw 0x0c7bb37e0d8dba61 0xf863dd9bf06c6dd3 0x8089007e0001fe06 0x0c044803f0000ff0

def z852 : W := mkw 0x0000032684800000 0x0000001934240000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z853 : W := mkw 0x01000336cd800220 0x00080019b66c0011 0xee5c87ffffe01fef 0xe772e43fffff00ff

def z854 : W := mkw 0x6caf4fb6dc32ab66 0x4b657a7db6e1955b 0x485407801c0001e8 0x8242a03c00e0000f

def z855 : W := mkw 0x00a808125d4223e6 0x5805404092ea111f 0x404400001fc001e0 0xc202200000fe000f

def z856 : W := mkw 0x7806910fa4845e20 0x83c034887d2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z857 : W := mkw 0x00b808125d022366 0x7805c04092e8111b 0x404400001c0001e0 0x8202200000e0000f

def z858 : W := mkw 0x30a8b8c9306fffee 0xd98545c649837fff 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z859 : W := mkw 0x8be6918fc4f61ba1 0xc45f348c7e27b0dd 0xc74a000fe03e1fe3 0x363a50007f01f0ff

def z860 : W := mkw 0x7c07f7eda07ddc88 0x93e03fbf6d03eee4 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z861 : W := mkw 0x5c07f6e9203dd400 0x02e03fb74901eea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z862 : W := mkw 0x9bffff7fdf9f1105 0x4cdffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z863 : W := mkw 0x0102d73ecd800000 0x000816b9f66c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z864 : W := mkw 0x80004c80127b21c0 0x0c0002640093d90e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z865 : W := mkw 0x0802d58c00741880 0x004016ac6003a0c4 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z866 : W := mkw 0xf800008020765fa1 0xc7c000040103b2fd 0xc3420000003e1fe0 0x361a10000001f0ff

def z867 : W := mkw 0x7c000080207ddc88 0x93e000040103eee4 0x83830000003ffe00 0x3c1c18000001fff0

def z868 : W := mkw 0x7c47f7eda2bddc00 0x03e23fbf6d15eee0 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z869 : W := mkw 0x200000802060ceaa 0x9100000401030675 0x8000000000001e00 0x04000000000000f0

def z870 : W := mkw 0x0862d58e04f41aa1 0xc04316ac7027a0d5 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z871 : W := mkw 0x01a808125c82236e 0xc80d404092e4111b 0x404400001c0001e0 0x8202200000e0000f

def z872 : W := mkw 0x03ffff7fdf820320 0x401ffffbfefc1019 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z873 : W := mkw 0x6c0767e4a039cc00 0x03603b3f2501ce60 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z874 : W := mkw 0x0357f77fcf800000 0x001abfbbfe7c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z875 : W := mkw 0x87996ef05b7ba1c0 0x3c3ccb7782dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z876 : W := mkw 0x03df6f75db800000 0x001efb7baedc0000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z877 : W := mkw 0x2862910e24845e2b 0xc1431488712422f1 0x8008000e00001e02 0x04004000700000f0

def z878 : W := mkw 0x0862998e14e61ba1 0xc04314cc70a730dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z879 : W := mkw 0x1006b14da00d5400 0x0080358a6d006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z880 : W := mkw 0x2862910ea4845e21 0xc1431488752422f1 0x8408000fe0001e03 0x042040007f0000f0

def z881 : W := mkw 0x01192376cd800000 0x0008c91bb66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z882 : W := mkw 0x1000b049200d7662 0x0080058249006bb3 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z883 : W := mkw 0x80604d8616f20ba1 0xc403026c30b7905d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z884 : W := mkw 0x03ffff7ddb800000 0x001ffffbeedc0000 0x1c307ff1e3c0001d 0x40e183ff8f1e0000

def z885 : W := mkw 0x98eafd5f5e9f1105 0x4cc757eafaf4f888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z886 : W := mkw 0x03eebb7fdd800000 0x001f75dbfeec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z887 : W := mkw 0x6c0000802070eeea 0x9360000401038777 0xc2c100000021ffe0 0x2e16080000010fff

def z888 : W := mkw 0x10a8b849300f7766 0x488545c249807bbb 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z889 : W := mkw 0x80004d8412720980 0x0400026c2093904c 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z890 : W := mkw 0x10e2910f64845626 0x408714887b2422b1 0x8408000fe0001e03 0x042040007f0000f0

def z891 : W := mkw 0x03ff6f77df800000 0x001ffb7bbefc0000 0x0c1407f1ffc0000d 0xc060a03f8ffe0000

def z892 : W := mkw 0x83ffff7fdf820101 0x441ffffbfefc1008 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z893 : W := mkw 0x80a808125e4223e6 0x4c05404092f2111f 0x404400001fc001e0 0xc202200000fe000f

def z894 : W := mkw 0x740000802069eeea 0x93a0000401034f77 0xc2c100000021ffe0 0x2e16080000010fff

def z895 : W := mkw 0x7c05b2e9a03ddc00 0x03e02d974d01eee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z896 : W := mkw 0x7be6910fe4845e2a 0x83df34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z897 : W := mkw 0x7c07f7eda07ddc80 0x03e03fbf6d03eee4 0xffffffffffffffff 0xffffffffffffffff

def z898 : W := mkw 0x80e808125e022367 0x4c07404092f0111b 0x404400001c0001e0 0x8202200000e0000f

def z899 : W := mkw 0x0000033489000000 0x00000019a4480000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z900 : W := mkw 0x780000802064feea 0x93c00004010327f7 0xc2c100000021ffe0 0x2e16080000010fff

def z901 : W := mkw 0x6c0747a481708880 0x13603a3d240b8444 0x0810078003c00008 0x4040803c001e0000

def z902 : W := mkw 0x1088b859780f7546 0x088445c2cbc07baa 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z903 : W := mkw 0x1020b85b7c0f7762 0x408105c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z904 : W := mkw 0x01a808125d822366 0x480d404092ec111b 0x404400001fc001e0 0xc202200000fe000f

def z905 : W := mkw 0xdcbffc49121f1104 0x6ee5ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z906 : W := mkw 0x000001164c800000 0x00000008b2640000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z907 : W := mkw 0x1000b849300f5500 0x008005c249807aa8 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z908 : W := mkw 0x7004b049a00d5400 0x038025824d006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z909 : W := mkw 0x0000900820045400 0x00000480410022a0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z910 : W := mkw 0x01082b76dd800000 0x0008415bb6ec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z911 : W := mkw 0xa5196ef09b7ba1c8 0x3d28cb7784dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z912 : W := mkw 0x869d6ef11b7ba1c0 0x3c34eb7788dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z913 : W := mkw 0x21000196ece06eea 0x8108000cb7670377 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z914 : W := mkw 0x0020990e14861320 0x400104c870a43099 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z915 : W := mkw 0x10e8b85b7c8f7767 0xc88745c2dbe47bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z916 : W := mkw 0x84184c901b7ba1c0 0x3c20c26480dbdd0e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z917 : W := mkw 0x23e003b6ede0eeea 0x911f001db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z918 : W := mkw 0x9afffc49121f1105 0x4cd7ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z919 : W := mkw 0xfc000080207fffea 0xbfe000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z920 : W := mkw 0x84086cd01a7ba1c0 0x3c20436680d3dd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z921 : W := mkw 0x00196ef01b6ba1c0 0x1800cb7780db5d0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z922 : W := mkw 0x0162dd0ed6800000 0x000b16e876b40000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z923 : W := mkw 0x240000802079eeea 0x912000040103cf77 0xc3c30000003fffe0 0x3e1e18000001ffff

def z924 : W := mkw 0x0066dd0f96800000 0x000336e87cb40000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z925 : W := mkw 0xfc67fcc9327fdfa1 0xc7e33fe64993fefd 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z926 : W := mkw 0xfc000080207fffe6 0x7fe000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z927 : W := mkw 0x8b9d22f1c9761ba1 0xc45ce9178e4bb0dd 0xc7420071e03e1fe5 0x363a10038f01f0ff

def z928 : W := mkw 0x18eab85b7c0f7767 0x48c755c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z929 : W := mkw 0x039d2375c9800000 0x001ce91bae4c0000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z930 : W := mkw 0x8060dc8a16f613a1 0xc40306e450b7b09d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z931 : W := mkw 0x0100b37fcd800000 0x0008059bfe6c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z932 : W := mkw 0x200003b6ece0eee2 0x8100001db7670777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z933 : W := mkw 0x7c02f5cd203ddc00 0x03e017ae6901eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z934 : W := mkw 0x8962dd8e56f61bab 0xc44b16ec72b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z935 : W := mkw 0x200000802062efee 0xd90000040103177f 0xc2c100000021ffe0 0x2e16080000010fff

def z936 : W := mkw 0x84196cd01a7b21c0 0x2c20cb6680d3d90e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z937 : W := mkw 0x3000b0c9202ddc00 0x0180058649016ee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z938 : W := mkw 0x87ffff7fdf9b2140 0x2c3ffffbfefcd90a 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z939 : W := mkw 0x000002324d000000 0x0000001192680000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z940 : W := mkw 0xa962de38fb16f54b 0x554b16f1c7d8b7aa 0x15a37871e01fe015 0x18ad1bc38f00ff00

def z941 : W := mkw 0x83f808125fc223e7 0xcc1fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z942 : W := mkw 0x98000080207f5fa1 0xc4c000040103fafd 0xc3c30000003fffe0 0x3e1e18000001ffff

def z943 : W := mkw 0x03f808125fc223ee 0xd81fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z944 : W := mkw 0x879d22f1c97ba1c0 0x3c3ce9178e4bdd0e 0x47c30071e03fe1e5 0x3a3e18038f01ff0f

def z945 : W := mkw 0x1862910f24845e21 0xc0c31488792422f1 0x8408000fe0001e03 0x042040007f0000f0

def z946 : W := mkw 0x1807f7eda03d5c00 0x00c03fbf6d01eae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z947 : W := mkw 0x03ffff6d93800000 0x001ffffb6c9c0000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z948 : W := mkw 0x690603b6ede0eeea 0x9348301db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z949 : W := mkw 0x03e6910fc4800000 0x001f34887e240000 0x2c1c878fffc0000b 0xc160e43c7ffe0000

def z950 : W := mkw 0xfc07f7eda07ddc81 0x87e03fbf6d03eee4 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z951 : W := mkw 0x801808125f4223e2 0x3c00c04092fa111f 0x404400001fc001e0 0xc202200000fe000f

def z952 : W := mkw 0x1000b1cd202d5c00 0x0080058e69016ae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z953 : W := mkw 0x01000336cd80204a 0x10080019b66c0102 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z954 : W := mkw 0x000000926c6066e2 0x0000000493630337 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z955 : W := mkw 0x01000336cd802262 0x00080019b66c0113 0x6c5c87ffffc001ef 0xc362e43ffffe000f

def z956 : W := mkw 0x03fe9b3fdf800000 0x001ff4d9fefc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z957 : W := mkw 0x010003b6ede0e6e2 0x1008001db76f0737 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z958 : W := mkw 0x3401f7eda03ddc00 0x01a00fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z959 : W := mkw 0x03ffff7fdf822140 0x081ffffbfefc110a 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z960 : W := mkw 0x03f9fe7b5f800000 0x001fcff3dafc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z961 : W := mkw 0x6d0003b6edf0eeea 0x9368001db76f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z962 : W := mkw 0x94b9fcc9327ff7e6 0x7ca5cfe64993ffbf 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z963 : W := mkw 0x11a0910fe4845626 0x408d04887f2422b1 0x8408000fe0001e03 0x042040007f0000f0

def z964 : W := mkw 0xa5194fb6dff2abea 0xbd28ca7db6ff955f 0x485407801fc001e8 0xc242a03c00fe000f

def z965 : W := mkw 0x039fff7ddb000000 0x001cfffbeed80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z966 : W := mkw 0x8062dd8e16f613a0 0x440316ec70b7b09d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z967 : W := mkw 0x2862918e24e4feeb 0xd143148c712727f7 0xc2c9000e0021ffe2 0x2e16480070010fff

def z968 : W := mkw 0x000008127c026762 0x0000004093e0133b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z969 : W := mkw 0x010003b6ede06ee2 0x8008001db76f0377 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z970 : W := mkw 0x7c17f7eda13ddc00 0x33e0bfbf6d09eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z971 : W := mkw 0x7d07f7eda1bddc00 0x03e83fbf6d0deee0 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z972 : W := mkw 0x03fadf3edf800000 0x001fd6f9f6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z973 : W := mkw 0x000828d0186b21c0 0x0800414680c3590e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z974 : W := mkw 0x1401b269200dd400 0x00a00d9349006ea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z975 : W := mkw 0x218803b6ede0eeee 0x990c401db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z976 : W := mkw 0x210003b6eda0ee62 0x0108001db76d0773 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z977 : W := mkw 0xa862dc883276ffeb 0xd54316e44193b7ff 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z978 : W := mkw 0x2902910ee4845e2a 0x81481488772422f1 0x8408000fe0001e03 0x042040007f0000f0

def z979 : W := mkw 0x0bffff7fdf800801 0x805ffffbfefc0040 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z980 : W := mkw 0x817808125fc223eb 0xfc0bc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z981 : W := mkw 0x00196e725f000000 0x0000cb7392f80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z982 : W := mkw 0x00efff7fde800000 0x00077ffbfef40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z983 : W := mkw 0x84196e701b1b2140 0x2c20cb7380d8d90a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z984 : W := mkw 0x3100b3eda1eddc88 0x9188059f6d0f6ee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z985 : W := mkw 0x84196ef01b7b8180 0x0420cb7780dbdc0c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z986 : W := mkw 0x01180b36df800000 0x0008c059b6fc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z987 : W := mkw 0x05192376cd89a040 0x3828c91bb66c4d02 0x2c9d87ffffc1e00f 0xc964ec3ffffe0f00

def z988 : W := mkw 0xa75747a483f08888 0xb53aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z989 : W := mkw 0x00a8b85b7c067762 0x400545c2dbe033bb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z990 : W := mkw 0x7800b049200d5c00 0x03c0058249006ae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z991 : W := mkw 0x200000926c60eeea 0x9100000493630777 0xc2c500001c21ffe0 0xae16280000e10fff

def z992 : W := mkw 0x10a8b85b7c0f7540 0x088545c2dbe07baa 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z993 : W := mkw 0x21000184a0e0eeea 0x9108000c25070777 0xc2c100000021ffe0 0x2e16080000010fff

def z994 : W := mkw 0x0bffff7fdf841001 0x405ffffbfefc2080 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z995 : W := mkw 0x00a8b85b5c0f3360 0x480545c2dae0799b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z996 : W := mkw 0x80182af01b6ba1c0 0x3c00c15780db5d0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z997 : W := mkw 0xfc000080207ddc80 0x37e000040103eee4 0x83830000003ffe00 0x3c1c18000001fff0

def z998 : W := mkw 0x210003b6ede0cea0 0x8108001db76f0675 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z999 : W := mkw 0x85196ef0db7ba1c0 0x3c28cb7786dbdd0e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z1000 : W := mkw 0x84004eb01b7ba1c0 0x3c20027580dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1001 : W := mkw 0x94000080207be5c6 0x3ca000040103df2e 0x43c30000003fe1e0 0x3a1e18000001ff0f

def z1002 : W := mkw 0x03e6d50fc6800000 0x001f36a87e340000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z1003 : W := mkw 0x10eafc49120f1104 0x488757e248907888 0x11227800001e0010 0x108913c00000f000

def z1004 : W := mkw 0x210003b4a9e0ecc8 0x9108001da54f0766 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1005 : W := mkw 0x00a8b95f5c800000 0x000545cafae40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1006 : W := mkw 0x7c07f7eda17ddc80 0x13e03fbf6d0beee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1007 : W := mkw 0x7c07f7eda0fddc80 0x83e03fbf6d07eee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1008 : W := mkw 0x200003a4a060cc80 0x0100001d25030664 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1009 : W := mkw 0x779d2271e909e440 0x3bbce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1010 : W := mkw 0xa9624fb6dff2abeb 0xd54b127db6ff955f 0x485407801fc001e8 0xc242a03c00fe000f

def z1011 : W := mkw 0x03ffff7fdf8b2366 0x481ffffbfefc591b 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z1012 : W := mkw 0x887add8e16f61ba1 0xec43d6ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1013 : W := mkw 0x1028b85b3c0f7760 0x488145c2d9e07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1014 : W := mkw 0xec62dd8e16f69ba1 0xc76316ec70b7b4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1015 : W := mkw 0x1000b05b6c0f7766 0x48800582db607bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1016 : W := mkw 0x8efffc49121f1101 0x6c77ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1017 : W := mkw 0x8b66dd8e96f61ba1 0xc45b36ec74b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1018 : W := mkw 0x10196e703b0f7766 0x4880cb7381d87bbb 0xfbf7fff01ffffffc 0xffdfbfff80ffffff

def z1019 : W := mkw 0xa800008020765fab 0xc54000040103b2fd 0xc3420000003e1fe0 0x361a10000001f0ff

def z1020 : W := mkw 0x84b94eb25f72a3e6 0x7c25ca7592fb951f 0x485407801fc001e8 0xc242a03c00fe000f

def z1021 : W := mkw 0x141922712909e440 0x38a0c91389484f22 0x04810071e001e005 0x082408038f000f00

def z1022 : W := mkw 0xa90003b6edf0eeeb 0x9548001db76f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1023 : W := mkw 0x80004c8012720ba0 0x840002640093905d 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z1024 : W := mkw 0x10b8b85b7f0f7766 0x4885c5c2dbf87bbb 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z1025 : W := mkw 0x241922f02969eeea 0xb920c917814b4f77 0xc2c100700021ffe4 0x2e16080380010fff

def z1026 : W := mkw 0xa80000802070eeeb 0x9540000401038777 0xc2c100000021ffe0 0x2e16080000010fff

def z1027 : W := mkw 0x0100032481800000 0x00080019240c0000 0x2c1887ffe3c0000f 0x4160c43fff1e0000

def z1028 : W := mkw 0x01afff7fdd800000 0x000d7ffbfeec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1029 : W := mkw 0x84000080207be7e2 0x3c2000040103df3f 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1030 : W := mkw 0x01eaff7fdf800000 0x000f57fbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1031 : W := mkw 0x8842d58e06f41aa1 0x844216ac7037a0d5 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1032 : W := mkw 0x80196ef01b72a1c0 0x1400cb7780db950e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1033 : W := mkw 0x5d07f45b4ddd32ea 0x92e83fa2da6ee997 0x516678001fde01f0 0xd28b33c000fef00f

def z1034 : W := mkw 0x01000230c9000000 0x0008001186480000 0x2c1487f1ffc0000d 0xc160a43f8ffe0000

def z1035 : W := mkw 0x80a808125c4223e7 0xcc05404092e2111f 0x404400001c0001e0 0x8202200000e0000f

def z1036 : W := mkw 0x841d6ef19b7ba1c0 0x3c20eb778cdbdd0e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z1037 : W := mkw 0x210002a0a160eeea 0x91080015050b0777 0xc2c100000021ffe0 0x2e16080000010fff

def z1038 : W := mkw 0x0020980a34065720 0x400104c051a032b9 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1039 : W := mkw 0x2020988a3466ffea 0xd10104c451a337ff 0xf3eff80e1c3ffff2 0xbf9f7fc070e1ffff

def z1040 : W := mkw 0x1008b859380f7766 0x488045c2c9c07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1041 : W := mkw 0x88eadd8e16f61ba5 0xcc4756ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1042 : W := mkw 0x03f7f76fc7800000 0x001fbfbb7e3c0000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z1043 : W := mkw 0x8c62dd8e16f69ba1 0xf46316ec70b7b4dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1044 : W := mkw 0x0000458604f00aa0 0x8000022c30278055 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1045 : W := mkw 0x200000802060ecc0 0x1100000401030766 0xc2c100000021ffe0 0x2e16080000010fff

def z1046 : W := mkw 0x03150336cd800000 0x0018a819b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1047 : W := mkw 0x8802dd8e16f61ba0 0x844016ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1048 : W := mkw 0x01600b36df800000 0x000b0059b6fc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1049 : W := mkw 0x8062dd8e16f20ba0 0x840316ec70b7905d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1050 : W := mkw 0x80004c801272a1c0 0x140002640093950e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z1051 : W := mkw 0xdc1fff7d9b1f1100 0x2ee0fffbecd8f888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1052 : W := mkw 0x200003b6ed60eee2 0x1100001db76b0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1053 : W := mkw 0x1001f669200d5400 0x00800fb349006aa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1054 : W := mkw 0x108828537c0b6766 0x088441429be05b3b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1055 : W := mkw 0x03ffff7fdf800220 0x001ffffbfefc0011 0xfe7cffffffe01fff 0xe7f3e7ffffff00ff

def z1056 : W := mkw 0x03460336cd800000 0x001a3019b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1057 : W := mkw 0x5d07f77fcd9d1000 0x02e83fbbfe6ce880 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1058 : W := mkw 0x041966f00979a0c0 0x3820cb37804bcd06 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1059 : W := mkw 0xec0747a480708881 0x87603a3d24038444 0x0810078000000008 0x0040803c00000000

def z1060 : W := mkw 0x31002271e909e44a 0x118801138f484f22 0x04810071e001e005 0x082408038f000f00

def z1061 : W := mkw 0x1000b2e9202dd400 0x0080059749016ea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1062 : W := mkw 0x0007f76f84800000 0x00003fbb7c240000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1063 : W := mkw 0x7c000080207ddea0 0x83e000040103eef5 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1064 : W := mkw 0x2120910ee4845e2a 0xc1090488772422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1065 : W := mkw 0x1401f449201d5400 0x00a00fa24900eaa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1066 : W := mkw 0xf81e991dbb467dc0 0x3fc0f4c8edda33ee 0xc44c000fffc01fe3 0xc62260007ffe00ff

def z1067 : W := mkw 0x7407f76da00dd400 0x03a03fbb6d006ea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1068 : W := mkw 0x12f8b85b7e0f7766 0x4897c5c2dbf07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1069 : W := mkw 0x5c07f76da01d5400 0x02e03fbb6d00eaa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1070 : W := mkw 0x04192af0196ba1c0 0x3820c95780cb5d0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1071 : W := mkw 0x90b8b85b7e0f7766 0x6c85c5c2dbf07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1072 : W := mkw 0x7c07f4c9203ddc00 0x03e03fa64901eee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1073 : W := mkw 0x8862dd0e16961321 0x444316e870b4b099 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1074 : W := mkw 0x841166f00b79a0c0 0x34208b37805bcd06 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1075 : W := mkw 0x108822716909e446 0x188441138b484f22 0x04810071e001e005 0x082408038f000f00

def z1076 : W := mkw 0x10a828535c0b2366 0x488541429ae0591b 0x404400001c0001e0 0x8202200000e0000f

def z1077 : W := mkw 0xfc17f7eda23ddc00 0x27e0bfbf6d11eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1078 : W := mkw 0xa00000802062efea 0xbd0000040103177f 0xc2c100000021ffe0 0x2e16080000010fff

def z1079 : W := mkw 0x8fffff7fdf9f1101 0x6c7ffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1080 : W := mkw 0x03ffff6fd7800000 0x001ffffb7ebc0000 0x1c387f8fe3c0001b 0x40e1c3fc7f1e0000

def z1081 : W := mkw 0x9cfbfc49121f1105 0x6ce7dfe24890f888 0x11227800001e0010 0x108913c00000f000

def z1082 : W := mkw 0x7f47f7eda0bddc00 0x03fa3fbf6d05eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1083 : W := mkw 0x7be6910fe4845e21 0xc3df34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1084 : W := mkw 0xb4000080207fffee 0xfda000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1085 : W := mkw 0x21a003b6ede0eeee 0xd10d001db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1086 : W := mkw 0x00e808125e822366 0x4807404092f4111b 0x404400001fc001e0 0xc202200000fe000f

def z1087 : W := mkw 0xcc1f6ef01b7ba1c0 0x3e60fb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1088 : W := mkw 0x03e00336cd800000 0x001f0019b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1089 : W := mkw 0x8820dc8a16761ba1 0xc44106e450b3b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1090 : W := mkw 0x210003a6a5e0cea8 0x9108001d352f0675 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1091 : W := mkw 0x11a8bb7fdd8f1104 0x488d45dbfeec7888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1092 : W := mkw 0x010002b26de0e6ea 0x90080015936f0737 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1093 : W := mkw 0x10b8b85b7d0f7766 0x7885c5c2dbe87bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1094 : W := mkw 0x294203b6ede0eeeb 0x914a101db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1095 : W := mkw 0x01882377cd800000 0x000c411bbe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1096 : W := mkw 0x03ffff7fdf863366 0x481ffffbfefc319b 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z1097 : W := mkw 0x7c06b1cda03ddc00 0x03e0358e6d01eee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1098 : W := mkw 0x000000802060e6e2 0x1000000401030737 0xc2c100000021ffe0 0x2e16080000010fff

def z1099 : W := mkw 0x83f808125fc223e6 0x7c1fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1100 : W := mkw 0x03ffff7fdf861100 0x401ffffbfefc3088 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1101 : W := mkw 0x80006cc0127b0180 0x040003660093d80c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1102 : W := mkw 0x01000106c4800000 0x0008000836240000 0x2c1c878fffc0000b 0xc160e43c7ffe0000

def z1103 : W := mkw 0x03fedd1fdf800000 0x001ff6e8fefc0000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z1104 : W := mkw 0x07ffff7fdf808000 0x303ffffbfefc0400 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1105 : W := mkw 0x179d2271e909e446 0x38bce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1106 : W := mkw 0x03ffff7fdf80a040 0x101ffffbfefc0502 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z1107 : W := mkw 0x84114ea0137ba1c0 0x3c208a75009bdd0e 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z1108 : W := mkw 0x0962933ecd841a21 0xc04b1499f66c20d1 0xac1c87ffffc01e0f 0xc560e43ffffe00f0

def z1109 : W := mkw 0x231503b6ede0eeea 0x9118a81db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1110 : W := mkw 0x8962df3edf961101 0x444b16f9f6fcb088 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1111 : W := mkw 0xdc7ffc49121f1101 0x6ee3ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1112 : W := mkw 0x84016ee0127ba1c0 0x3c200b770093dd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1113 : W := mkw 0x03bdbb7fdd800000 0x001deddbfeec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1114 : W := mkw 0x03f8bb7fdf800000 0x001fc5dbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1115 : W := mkw 0x200000902860eeea 0x9100000481430777 0xe2c580701c21ffe4 0xaf162c0380e10fff

def z1116 : W := mkw 0x10e8b85b7e8f7766 0x488745c2dbf47bbb 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z1117 : W := mkw 0x00a828527c0b6766 0x4805414293e05b3b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1118 : W := mkw 0x00a8981a7c067766 0x480544c0d3e033bb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1119 : W := mkw 0x200002b02960eeea 0x91000015814b0777 0xc2c100700021ffe4 0x2e16080380010fff

def z1120 : W := mkw 0x7c47f7eda0bddc01 0x83e23fbf6d05eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1121 : W := mkw 0x03ffff7fdf820104 0x481ffffbfefc1008 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1122 : W := mkw 0x74052271a909e440 0x13a029138d484f22 0x04810071e001e005 0x082408038f000f00

def z1123 : W := mkw 0x03574734cb800000 0x001aba39a65c0000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z1124 : W := mkw 0x0062dd8e16e61ba0 0xc00316ec70b730dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1125 : W := mkw 0x10a0b05b6c0d7666 0x40850582db606bb3 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1126 : W := mkw 0x03980336cd800000 0x001cc019b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1127 : W := mkw 0x03ffff7fdf890000 0x001ffffbfefc4800 0x3fbfffffffffe01f 0xf9fdffffffffff00

def z1128 : W := mkw 0x9842f5cd22fd5c81 0x84c217ae6917eae4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1129 : W := mkw 0x8c5b6ef01b7ba1c1 0x3c62db7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1130 : W := mkw 0x200003b6ade0eee0 0x9100001db56f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1131 : W := mkw 0x210003a6e4e0ceaa 0x8108001d37270675 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1132 : W := mkw 0x00bfff7fdf000000 0x0005fffbfef80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1133 : W := mkw 0x1be6910fe4845e27 0xc0df34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1134 : W := mkw 0x0000098614e20ba0 0x8000004c30a7105d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1135 : W := mkw 0x1008b85b7c0f7762 0x088045c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1136 : W := mkw 0xa00000802072efea 0x950000040103977f 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1137 : W := mkw 0x80f808125fc223e7 0xfc07c04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1138 : W := mkw 0x00a8ba7b5d000000 0x000545d3dae80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1139 : W := mkw 0xdc07fc49121f1100 0x06e03fe24890f888 0x11227800001e0010 0x108913c00000f000

def z1140 : W := mkw 0xdc67ff6f969f1101 0x46e33ffb7cb4f888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1141 : W := mkw 0x2000008020604eaa 0x8100000401030275 0xc240000000201fe0 0x26120000000100ff

def z1142 : W := mkw 0x90000080207f77e6 0x4c8000040103fbbf 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1143 : W := mkw 0x94000080207ff5c0 0x3ca000040103ffae 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1144 : W := mkw 0x01000336cd800a20 0x80080019b66c0051 0xac1c87ffffc01e0f 0xc560e43ffffe00f0

def z1145 : W := mkw 0x039d6f77df800000 0x001ceb7bbefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1146 : W := mkw 0xa84247a482f08881 0x8542123d24178444 0x0810078003c00008 0x4040803c001e0000

def z1147 : W := mkw 0x20a808927c62efee 0xd905404493e3177f 0xc2c500001c21ffe0 0xae16280000e10fff

def z1148 : W := mkw 0x200000802060cea0 0x8100000401030675 0xc2c100000021ffe0 0x2e16080000010fff

def z1149 : W := mkw 0x01209b3edd861320 0x400904d9f6ec3099 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z1150 : W := mkw 0x03eefd5fde800000 0x001f77eafef40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1151 : W := mkw 0x1000f4c9203d5400 0x008007a64901eaa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1152 : W := mkw 0x00e808125c822367 0xc807404092e4111b 0x404400001c0001e0 0x8202200000e0000f

def z1153 : W := mkw 0x03ffff7fdf80204a 0x101ffffbfefc0102 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1154 : W := mkw 0x11a8b85b7d0f776e 0x588d45c2dbe87bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1155 : W := mkw 0x03ffff7fdf802262 0x001ffffbfefc0113 0x7c7cffffffc001ff 0xc3e3e7fffffe000f

def z1156 : W := mkw 0x88e2dd8f56f61ba1 0xc44716ec7ab7b0dd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z1157 : W := mkw 0x7f57f7eda3fddc88 0x93fabfbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1158 : W := mkw 0x12eeb85b7c0f7766 0x489775c2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1159 : W := mkw 0xec5747a483f08881 0xb762ba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1160 : W := mkw 0x7400b049200dd400 0x03a0058249006ea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1161 : W := mkw 0x9419fc49121f1100 0x2ca0cfe24890f888 0x11227800001e0010 0x108913c00000f000

def z1162 : W := mkw 0x02ffff6f96800000 0x0017fffb7cb40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1163 : W := mkw 0x00a808125cc223e6 0xc805404092e6111f 0x404400001fc001e0 0xc202200000fe000f

def z1164 : W := mkw 0x6f5747a483f08888 0x937aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1165 : W := mkw 0x200093aca024dc00 0x0100049d650126e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1166 : W := mkw 0xfc57f7eda3fddc81 0xb7e2bfbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1167 : W := mkw 0x84082af0197ba1c0 0x3c20415780cbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1168 : W := mkw 0x9800008020765fa7 0xc4c000040103b2fd 0xc3420000003e1fe0 0x361a10000001f0ff

def z1169 : W := mkw 0x240000802069eeea 0xb920000401034f77 0xc2c100000021ffe0 0x2e16080000010fff

def z1170 : W := mkw 0x10a0b04b640f7766 0x488505825b207bbb 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z1171 : W := mkw 0xa4196ef01b7ba9c8 0xbd20cb7780dbdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1172 : W := mkw 0x200003b4a960eeea 0x9100001da54b0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1173 : W := mkw 0x80a808125c4223e6 0x7c05404092e2111f 0x404400001c0001e0 0x8202200000e0000f

def z1174 : W := mkw 0x000022f00969a0c0 0x10000117804b4d06 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1175 : W := mkw 0x7405b3eda02ddc00 0x03a02d9f6d016ee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1176 : W := mkw 0x7c67f7eda03ddc01 0x43e33fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1177 : W := mkw 0x0377df3edf800000 0x001bbef9f6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1178 : W := mkw 0x79a6910fe4845e2e 0xc3cd34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1179 : W := mkw 0x840166f0097ba1c0 0x3c200b37804bdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1180 : W := mkw 0x012008125dc223ea 0xd009004092ee111f 0x404400001fc001e0 0xc202200000fe000f

def z1181 : W := mkw 0x0000008020606ee2 0x8000000401030377 0xc2c100000021ffe0 0x2e16080000010fff

def z1182 : W := mkw 0x1802f449201d5400 0x00c017a24900eaa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1183 : W := mkw 0x10a8b85b7c0f5720 0x408545c2dbe07ab9 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1184 : W := mkw 0x011fff7fdf800000 0x0008fffbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1185 : W := mkw 0xec0747a480708880 0x37603a3d24038444 0x0810078000000008 0x0040803c00000000

def z1186 : W := mkw 0x8822dd8e16761ba0 0x444116ec70b3b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1187 : W := mkw 0x0062dd1e5e800000 0x000316e8f2f40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1188 : W := mkw 0x01000336cd80022a 0x80080019b66c0011 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1189 : W := mkw 0x3000b14da00d5c00 0x0180058a6d006ae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1190 : W := mkw 0x010808125dc223ea 0x9808404092ee111f 0x404400001fc001e0 0xc202200000fe000f

def z1191 : W := mkw 0xfc07f7eda07ddc80 0x37e03fbf6d03eee4 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1192 : W := mkw 0xfc1ffcc9327ffdc0 0x3fe0ffe64993ffee 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z1193 : W := mkw 0x200828d0386befea 0x9900414681c35f7f 0xf3e7f8701c3ffff4 0xbf9f3fc380e1ffff

def z1194 : W := mkw 0xfc000080207fffeb 0xd7e000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1195 : W := mkw 0x03ff4f36df800000 0x001ffa79b6fc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1196 : W := mkw 0x03ffff7fdf841000 0x001ffffbfefc2080 0xbf3efffffffe1e1f 0xf5f9f7fffffff0f0

def z1197 : W := mkw 0x000001166c806662 0x00000008b3640333 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1198 : W := mkw 0x8842dd8c12f61981 0x844216ec6097b0cc 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1199 : W := mkw 0x10b9fc49120f1104 0x4885cfe248907888 0x11227800001e0010 0x108913c00000f000

def z1200 : W := mkw 0x7e57f7eda23ddc00 0x03f2bfbf6d11eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1201 : W := mkw 0x779d2271e909e44a 0x13bce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1202 : W := mkw 0xdfffff7fdf9f1100 0x2efffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1203 : W := mkw 0x04196ef01b3ba140 0x0820cb7780d9dd0a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1204 : W := mkw 0x1020981a7c0f7766 0x488104c0d3e07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1205 : W := mkw 0x9862fc49121f1101 0x44c317e24890f888 0x11227800001e0010 0x108913c00000f000

def z1206 : W := mkw 0x97ffff7fdf9f1104 0x6cbffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1207 : W := mkw 0x80184eb01b72a1c0 0x3c00c27580db950e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1208 : W := mkw 0xec0747a482708880 0x07603a3d24138444 0x0810078003c00008 0x4040803c001e0000

def z1209 : W := mkw 0x010003b6cde0aae0 0x9008001db66f0557 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1210 : W := mkw 0x03ffff7fdf800226 0x401ffffbfefc0011 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1211 : W := mkw 0x5efffc49121f1104 0x4af7ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1212 : W := mkw 0x865f6ef01b7ba1c0 0x3c32fb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1213 : W := mkw 0x8a77dd8e16f61ba1 0xc453beec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1214 : W := mkw 0x8962dd8ed6f61ba1 0xc44b16ec76b7b0dd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z1215 : W := mkw 0xfc07f7eda27ddc80 0x07e03fbf6d13eee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1216 : W := mkw 0xfd17f7eda3fddc88 0xb7e8bfbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1217 : W := mkw 0x07ffff7fdf898000 0x003ffffbfefc4c00 0x3cbdffffffc1e01f 0xc9e5effffffe0f00

def z1218 : W := mkw 0x0017f76d83000000 0x0000bfbb6c180000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z1219 : W := mkw 0x02ffff7d9b000000 0x0017fffbecd80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1220 : W := mkw 0x0162933ecd800000 0x000b1499f66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1221 : W := mkw 0x3007f7eda02ddc00 0x01803fbf6d016ee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1222 : W := mkw 0x00b808125f022366 0x4805c04092f8111b 0x404400001fc001e0 0xc202200000fe000f

def z1223 : W := mkw 0x0007f77d89000000 0x00003fbbec480000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1224 : W := mkw 0x1007f449200d5400 0x00803fa249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1225 : W := mkw 0x21a80bb6dde2abee 0xd90d405db6ef155f 0x485407801fc001e8 0xc242a03c00fe000f

def z1226 : W := mkw 0xa00000802062efeb 0xd50000040103177f 0xc2c100000021ffe0 0x2e16080000010fff

def z1227 : W := mkw 0x88604c8216f61ba1 0xc443026410b7b0dd 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z1228 : W := mkw 0x01000336cd802040 0x00080019b66c0102 0x6edd87ffffe1e1ef 0xeb76ec3fffff0f0f

def z1229 : W := mkw 0xa4000080207bedc0 0x3d2000040103df6e 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1230 : W := mkw 0x03fffe79db000000 0x001ffff3ced80000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z1231 : W := mkw 0x7c07f54da01d5c00 0x03e03faa6d00eae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1232 : W := mkw 0x00996e715b000000 0x0004cb738ad80000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z1233 : W := mkw 0x25012270e909e44a 0x1128091387484f22 0x04810071e001e005 0x082408038f000f00

def z1234 : W := mkw 0x0862910e64845e23 0xc0431488732422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1235 : W := mkw 0x0000018624e04ea0 0x8000000c31270275 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1236 : W := mkw 0x80004c901a7221c0 0x0400026480d3910e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1237 : W := mkw 0x0357d72d83800000 0x001abeb96c1c0000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z1238 : W := mkw 0x90a8fc49121f1104 0x4c8547e24890f888 0x11227800001e0010 0x108913c00000f000

def z1239 : W := mkw 0x10a8b85b7c0d7662 0x008545c2dbe06bb3 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1240 : W := mkw 0x11a8b85b7d8f7766 0x488d45c2dbec7bbb 0xf7eff87ffffffff7 0xffbf7fc3ffffffff

def z1241 : W := mkw 0x01b9ff7fdf800000 0x000dcffbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1242 : W := mkw 0x0167ff7fdf800000 0x000b3ffbfefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1243 : W := mkw 0x11a8b85b7c8f776e 0xc88d45c2dbe47bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1244 : W := mkw 0x83f808125fc223ea 0xbc1fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1245 : W := mkw 0x03ffff7fdf802046 0x081ffffbfefc0102 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1246 : W := mkw 0x80196e701b4b21c0 0x3c00cb7380da590e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1247 : W := mkw 0x8020dd8e16f61ba0 0xc40106ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1248 : W := mkw 0x87ffff7fdf900000 0x243ffffbfefc8000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1249 : W := mkw 0x0377ff6f97800000 0x001bbffb7cbc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1250 : W := mkw 0x83ffff7fdf920100 0x041ffffbfefc9008 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1251 : W := mkw 0x8062dd0e16c613a1 0xc40316e870b6309d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1252 : W := mkw 0x239803b6ede0eeea 0x911cc01db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1253 : W := mkw 0x5405b049200d5400 0x02a02d8249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1254 : W := mkw 0xdefffc49121f1100 0x2ef7ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1255 : W := mkw 0x740567e5a039cc00 0x03a02b3f2d01ce60 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1256 : W := mkw 0x7c07f4c9207dfeea 0x93e03fa64903eff7 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z1257 : W := mkw 0x8c73dd8e16f61ba1 0xe4639eec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1258 : W := mkw 0x13ffff7fdf8d1000 0x009ffffbfefc6880 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1259 : W := mkw 0x001d6e719b000000 0x0000eb738cd80000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z1260 : W := mkw 0x03ffff7fdf8f3360 0x481ffffbfefc799b 0xffffffffffffffff 0xffffffffffffffff

def z1261 : W := mkw 0x871d6ef09b7ba1c0 0x3c38eb7784dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1262 : W := mkw 0x8862dd8e16f61980 0x044316ec70b7b0cc 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1263 : W := mkw 0xdceffc49121f1105 0x4ee77fe24890f888 0x11227800001e0010 0x108913c00000f000

def z1264 : W := mkw 0x0357676583800000 0x001abb3b2c1c0000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z1265 : W := mkw 0x01074736cd800000 0x00083a39b66c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1266 : W := mkw 0x84196ee0127b8180 0x2c20cb770093dc0c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1267 : W := mkw 0x01424736cf800000 0x000a1239b67c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1268 : W := mkw 0x210003b6ede0ecc0 0x1108001db76f0766 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1269 : W := mkw 0x84004c80127b8180 0x042002640093dc0c 0x7bf7ff801fffe1f8 0xfbdfbffc00ffff0f

def z1270 : W := mkw 0x758d2271e909e44e 0x1bac69138f484f22 0x04810071e001e005 0x082408038f000f00

def z1271 : W := mkw 0x0862dd8e16b61b20 0x404316ec70b5b0d9 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1272 : W := mkw 0x8802d58e04f61ba1 0xc44016ac7027b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1273 : W := mkw 0x280000802064feeb 0xd1400004010327f7 0xc2c100000021ffe0 0x2e16080000010fff

def z1274 : W := mkw 0x03e7f77fcd800000 0x001f3fbbfe6c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1275 : W := mkw 0x1099227169096446 0x0884c9138b484b22 0x04810071e001e005 0x082408038f000f00

def z1276 : W := mkw 0x7c07b36da00ddc00 0x03e03d9b6d006ee0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1277 : W := mkw 0x80086ef01b7ba1c0 0x1c00437780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1278 : W := mkw 0x806008125ec223e3 0xc403004092f6111f 0x404400001fc001e0 0xc202200000fe000f

def z1279 : W := mkw 0x67ffff7fdf808000 0x033ffffbfefc0400 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1280 : W := mkw 0x03fffd4fd6800000 0x001fffea7eb40000 0x3c3cff8fffc0001b 0xc1e1e7fc7ffe0000

def z1281 : W := mkw 0x00082850380b6540 0x0800414281c05b2a 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1282 : W := mkw 0x10a0910f64845e26 0xc08504887b2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1283 : W := mkw 0x0107f76d81800000 0x00083fbb6c0c0000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z1284 : W := mkw 0x251103b6ede0eeea 0xb128881db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1285 : W := mkw 0x84116ee0137b8180 0x34208b77009bdc0c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1286 : W := mkw 0x01052377cd800000 0x0008291bbe6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1287 : W := mkw 0x7c00b3eda03ddc00 0x03e0059f6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1288 : W := mkw 0x2407f7eda039cc00 0x01203fbf6d01ce60 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1289 : W := mkw 0x88004c8012761980 0x044002640093b0cc 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z1290 : W := mkw 0x80196ef01b7b21c0 0x0c00cb7780dbd90e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1291 : W := mkw 0x03e808125c822366 0x481f404092e4111b 0x404400001c0001e0 0x8202200000e0000f

def z1292 : W := mkw 0x1000b059280d7440 0x00800582c9406ba2 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1293 : W := mkw 0x03574726c7800000 0x001aba39363c0000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z1294 : W := mkw 0x03fd6e73df800000 0x001feb739efc0000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z1295 : W := mkw 0x0020dc0a16061320 0x400106e050b03099 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1296 : W := mkw 0x5c07f5cd203d5c00 0x02e03fae6901eae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1297 : W := mkw 0x210003b4e960ecca 0x1108001da74b0766 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1298 : W := mkw 0x8c196ef01b7ba9c1 0xbc60cb7780dbdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1299 : W := mkw 0x35992271e909e44e 0x39acc9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1300 : W := mkw 0x8bffff7fdf961321 0x445ffffbfefcb099 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z1301 : W := mkw 0xed1747a483f08888 0xb768ba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1302 : W := mkw 0x33e6910fe4845e2e 0xc19f34887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1303 : W := mkw 0x1400b0c9203dd400 0x00a005864901eea0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1304 : W := mkw 0x8afadd8e16f61ba1 0xc457d6ec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1305 : W := mkw 0x039ff77fcd800000 0x001cffbbfe6c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1306 : W := mkw 0x80004c80127613a0 0x440002640093b09d 0xfb76ff801ffe1ff8 0xf7dbb7fc00fff0ff

def z1307 : W := mkw 0x039d6671cb000000 0x001ceb338e580000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z1308 : W := mkw 0x0062fd4f16800000 0x000317ea78b40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1309 : W := mkw 0x000002326d006662 0x0000001193680333 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1310 : W := mkw 0x01000336edc066ea 0x90080019b76e0337 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1311 : W := mkw 0x1000b36da00d5400 0x0080059b6d006aa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1312 : W := mkw 0xab5747a483f08889 0x955aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1313 : W := mkw 0x03500336cf800000 0x001a8019b67c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1314 : W := mkw 0x0802d58c20345c00 0x004016ac6101a2e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1315 : W := mkw 0x00082a70190b2140 0x0800415380c8590a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1316 : W := mkw 0x3802f7eda03ddc00 0x01c017bf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1317 : W := mkw 0x03f7d73fcf800000 0x001fbeb9fe7c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1318 : W := mkw 0x3100910fe4845e2a 0x818804887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1319 : W := mkw 0x1088b05b6c0d7666 0x08844582db606bb3 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1320 : W := mkw 0x1000b04b240d5620 0x0080058259206ab1 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1321 : W := mkw 0x83ffff7fdf820100 0x2c1ffffbfefc1008 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1322 : W := mkw 0x8800008020767fe3 0xc44000040103b3ff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1323 : W := mkw 0x00196f749b000000 0x0000cb7ba4d80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1324 : W := mkw 0x0862dd0e16861b21 0xc04316e870b430d9 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1325 : W := mkw 0x13ffff7fdf8f3144 0x489ffffbfefc798a 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z1326 : W := mkw 0x0000204020094400 0x0000010201004a20 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1327 : W := mkw 0xa41147a483708880 0x35208a3d241b8444 0x0810078003c00008 0x4040803c001e0000

def z1328 : W := mkw 0x01196e70db000000 0x0008cb7386d80000 0x3c34fff1ffc0001d 0xc1e1a7ff8ffe0000

def z1329 : W := mkw 0x2000018624e0eeea 0x9100000c31270777 0xc2c9000e0021ffe2 0x2e16480070010fff

def z1330 : W := mkw 0x200003a6a4e0eeea 0x9100001d35270777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1331 : W := mkw 0x13ffff7fdf841004 0x409ffffbfefc2080 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1332 : W := mkw 0x8866dd8f96f61ba1 0xc44336ec7cb7b0dd 0xff7eff8ffffe1ffb 0xf7fbf7fc7ffff0ff

def z1333 : W := mkw 0x14b9b85b7c0f7766 0x68a5cdc2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1334 : W := mkw 0x8802dd8c12761ba1 0xc44016ec6093b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1335 : W := mkw 0x10a0b049200d5404 0x4085058249006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1336 : W := mkw 0x7c0167e4a03ddc00 0x03e00b3f2501eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1337 : W := mkw 0x21000336ed80e66a 0x11080019b76c0733 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1338 : W := mkw 0x100828527c0f7766 0x4880414293e07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1339 : W := mkw 0x0bffff7fdf861b21 0xc05ffffbfefc30d9 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z1340 : W := mkw 0xad5347a483f08889 0xb56a9a3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1341 : W := mkw 0x84996ef15b7ba1c0 0x3c24cb778adbdd0e 0x7ff7fff1ffffe1fd 0xfbffbfff8fffff0f

def z1342 : W := mkw 0x1002f54d200d5400 0x008017aa69006aa0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1343 : W := mkw 0x7e9ff7eda03ddc00 0x03f4ffbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1344 : W := mkw 0x1020b84b340f7766 0x488105c259a07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1345 : W := mkw 0x1005b269a00d5400 0x00802d934d006aa0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1346 : W := mkw 0x39e2910fe4845e2f 0xc1cf14887f2422f1 0x8408000fe0001e03 0x042040007f0000f0

def z1347 : W := mkw 0x03ffff7fdf80022a 0x801ffffbfefc0011 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1348 : W := mkw 0x88e2dd8e56f61ba7 0xc44716ec72b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1349 : W := mkw 0x039d2271c9000000 0x001ce9138e480000 0x2c1487f1ffc0000d 0xc160a43f8ffe0000

def z1350 : W := mkw 0x0047f76d82800000 0x00023fbb6c140000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z1351 : W := mkw 0x98eafcc9327f7fe7 0xccc757e64993fbff 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z1352 : W := mkw 0x03fd2b77df800000 0x001fe95bbefc0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1353 : W := mkw 0x21000336ed806e6a 0x81080019b76c0373 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1354 : W := mkw 0x04196ef01b79a0c0 0x1020cb7780dbcd06 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1355 : W := mkw 0x200000822460eeea 0x9100000411230777 0xe2cd800e1c21ffe2 0xaf166c0070e10fff

def z1356 : W := mkw 0x01a808125d02236e 0x580d404092e8111b 0x404400001c0001e0 0x8202200000e0000f

def z1357 : W := mkw 0x96fffc49121f1104 0x6cb7ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1358 : W := mkw 0x02f808125e022366 0x4817c04092f0111b 0x404400001c0001e0 0x8202200000e0000f

def z1359 : W := mkw 0x13ffff7fdf8f3366 0x489ffffbfefc799b 0x7d7effffffde01ff 0xd3ebf7fffffef00f

def z1360 : W := mkw 0x2807f7eda034dc00 0x01403fbf6d01a6e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1361 : W := mkw 0x7c17f7eda33ddc00 0x03e0bfbf6d19eee0 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1362 : W := mkw 0x200000802060ecca 0x9100000401030766 0x008100000001e000 0x0804080000000f00

def z1363 : W := mkw 0x03f96f76df800000 0x001fcb7bb6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1364 : W := mkw 0x86f96ef01b7ba1c0 0x3c37cb7780dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1365 : W := mkw 0x7d07f7eda0bddc08 0x83e83fbf6d05eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1366 : W := mkw 0x7d07f7eda13ddc08 0x13e83fbf6d09eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1367 : W := mkw 0x01000334c9800000 0x00080019a64c0000 0x0c1007f1e3c0000d 0x4060803f8f1e0000

def z1368 : W := mkw 0x01016776cd800000 0x00080b3bb66c0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1369 : W := mkw 0x03dff77dcb800000 0x001effbbee5c0000 0x3c38ffffe3c0001f 0x41e1c7ffff1e0000

def z1370 : W := mkw 0x1062dd0e368f7766 0x488316e871b47bbb 0xfbffff8e1ffffffa 0xffdffffc70ffffff

def z1371 : W := mkw 0x8bffff7fdf900001 0x045ffffbfefc8000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1372 : W := mkw 0x07ffff7fdf990000 0x003ffffbfefcc800 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1373 : W := mkw 0x2c03f7eca03ddc00 0x01601fbf6501eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1374 : W := mkw 0x200000802066ffea 0xd1000004010337ff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1375 : W := mkw 0xec196ef01b7ba9c0 0x3f60cb7780dbdd4e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1376 : W := mkw 0x83f808125fc223e1 0xfc1fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1377 : W := mkw 0xfc47f7eda23ddc01 0x07e23fbf6d11eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1378 : W := mkw 0xb8000080207fffef 0xddc000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1379 : W := mkw 0x00fbff7f5f800000 0x0007dffbfafc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1380 : W := mkw 0x000020526c096662 0x0000010293604b33 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1381 : W := mkw 0x7c07f76da01ddc00 0x03e03fbb6d00eee0 0x95ab787fe01ffe17 0x1cad5bc3ff00fff0

def z1382 : W := mkw 0x03ffff7fdf802040 0x001ffffbfefc0102 0x7efdffffffe1e1ff 0xebf7efffffff0f0f

def z1383 : W := mkw 0x10a0981b7c067766 0x408504c0dbe033bb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1384 : W := mkw 0xe866dd8e96f61ba1 0xc74336ec74b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1385 : W := mkw 0x216003b6ede0eeeb 0xd10b001db76f0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1386 : W := mkw 0x21000336cd808008 0x11080019b66c0400 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1387 : W := mkw 0xef5747a483f08881 0x877aba3d241f8444 0x0810078003c00008 0x4040803c001e0000

def z1388 : W := mkw 0x23ffff7fdf808008 0x111ffffbfefc0400 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1389 : W := mkw 0x7c000080207dfcc0 0x13e000040103efe6 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1390 : W := mkw 0xff57f7eda3fddc81 0x87fabfbf6d1feee4 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1391 : W := mkw 0x04096ef0197ba1c0 0x18204b7780cbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1392 : W := mkw 0x03ffff7fdf800a20 0x801ffffbfefc0051 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z1393 : W := mkw 0x007fff7f9f800000 0x0003fffbfcfc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1394 : W := mkw 0x03ffff7fdf802040 0x381ffffbfefc0102 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1395 : W := mkw 0x041922706909e442 0x3820c91383484f22 0x04810071e001e005 0x082408038f000f00

def z1396 : W := mkw 0x7ee7f7eda03ddc00 0x03f73fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1397 : W := mkw 0x000046b00970a0c0 0x10000235804b8506 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1398 : W := mkw 0x03b808125d022366 0x481dc04092e8111b 0x404400001c0001e0 0x8202200000e0000f

def z1399 : W := mkw 0x035f6f76df800000 0x001afb7bb6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1400 : W := mkw 0x1802b14d200d5c00 0x00c0158a69006ae0 0xb7abf87fe03ffe17 0x3dbd5fc3ff01fff0

def z1401 : W := mkw 0x200002b26d60eeea 0x91000015936b0777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1402 : W := mkw 0x8bffff7fdf961b21 0xc45ffffbfefcb0d9 0xbd3effffffde1e1f 0xd5e9f7fffffef0f0

def z1403 : W := mkw 0x5fffff7fdf9f1104 0x4afffffbfefcf888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1404 : W := mkw 0x7806d7ada034dc00 0x03c036bd6d01a6e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1405 : W := mkw 0x8820998e14f61ba1 0xc44104cc70a7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1406 : W := mkw 0x1000b049200f7540 0x0880058249007baa 0xf7ebf87fe03ffff7 0x3fbf5fc3ff01ffff

def z1407 : W := mkw 0x03e6932fc5800000 0x001f34997e2c0000 0x0c18078fe3c0000b 0x4060c03c7f1e0000

def z1408 : W := mkw 0xa4196cc0327befea 0xbd20cb660193df7f 0xd3e37800003ffff0 0x3e9f1bc00001ffff

def z1409 : W := mkw 0x23ffff7fdf800808 0x811ffffbfefc0040 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1410 : W := mkw 0x03ffff7fdf841220 0x401ffffbfefc2091 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z1411 : W := mkw 0xfc000080207fffe1 0xffe000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1412 : W := mkw 0x7c02d7aca03ddc00 0x03e016bd6501eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1413 : W := mkw 0x01209b3edd800000 0x000904d9f6ec0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1414 : W := mkw 0x779d2271e909e446 0x0bbce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1415 : W := mkw 0x250147a481f08888 0x91280a3d240f8444 0x0810078003c00008 0x4040803c001e0000

def z1416 : W := mkw 0x88ea4d965ef22be7 0xcc47526cb2f7915f 0x485407801fc001e8 0xc242a03c00fe000f

def z1417 : W := mkw 0x010001966de06eea 0x9008000cb36f0377 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1418 : W := mkw 0x8ae6dd8f16f61ba1 0xc45736ec78b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1419 : W := mkw 0x01114736cf800000 0x00088a39b67c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1420 : W := mkw 0x03e6df3fdf800000 0x001f36f9fefc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1421 : W := mkw 0x7c000080207fffee 0xdbe000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1422 : W := mkw 0x84096ef01a7ba1c0 0x0c204b7780d3dd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1423 : W := mkw 0x200023e4a029cc00 0x0100011f25014e60 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1424 : W := mkw 0x54adb85b7c0f7766 0x4aa56dc2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1425 : W := mkw 0x1407f7eda03dd400 0x00a03fbf6d01eea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1426 : W := mkw 0x03bdfe7bdf000000 0x001deff3def80000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1427 : W := mkw 0x88424d8616f20ba1 0x8442126c30b7905d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1428 : W := mkw 0xa50003b6edf0eeea 0xb528001db76f8777 0xeedd87ffffe1ffef 0xef76ec3fffff0fff

def z1429 : W := mkw 0x751d2271e909e44a 0x3ba8e9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1430 : W := mkw 0x1357f76da38d5400 0x009abfbb6d1c6aa0 0xbfbbffffe3fffe1f 0x7dfddfffff1ffff0

def z1431 : W := mkw 0x03ffff7fdf820100 0x001ffffbfefc1008 0x7f7efffffffe01ff 0xf3fbf7fffffff00f

def z1432 : W := mkw 0x0020988a146613a0 0x400104c450a3309d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1433 : W := mkw 0x00a8fc5b5e000000 0x000547e2daf00000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1434 : W := mkw 0xa40000802070eeea 0xb520000401038777 0xc2c100000021ffe0 0x2e16080000010fff

def z1435 : W := mkw 0x83f808125fc223eb 0xd41fc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1436 : W := mkw 0x7405f6e9a03dd400 0x03a02fb74d01eea0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1437 : W := mkw 0xac000080207fffeb 0xfd6000040103ffff 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1438 : W := mkw 0x810008125fc223ea 0x9408004092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1439 : W := mkw 0x88a8b8db5c761ba1 0xc44545c6dae3b0dd 0xf76ef87ffc3e1ff7 0xb7bb77c3ffe1f0ff

def z1440 : W := mkw 0x2100008264e0eeea 0x9108000413270777 0xc2c100000021ffe0 0x2e16080000010fff

def z1441 : W := mkw 0x94b9fe7b5f1f1104 0x6ca5cff3daf8f888 0x3d3effffffde001f 0xd1e9f7fffffef000

def z1442 : W := mkw 0x7806f5cda03d5c00 0x03c037ae6d01eae0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1443 : W := mkw 0x0822dd8e14f61ba0 0xc04116ec70a7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1444 : W := mkw 0x03fff77fcf800000 0x001fffbbfe7c0000 0x0c1807ffe3c0000f 0x4060c03fff1e0000

def z1445 : W := mkw 0x94996ef11b7ba1c4 0x3ca4cb7788dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1446 : W := mkw 0xfc000080207fdd80 0x07e000040103feec 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1447 : W := mkw 0x90e8b85b7e0f7767 0x4c8745c2dbf07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1448 : W := mkw 0xdefffc49121f1101 0x46f7ffe24890f888 0x11227800001e0010 0x108913c00000f000

def z1449 : W := mkw 0x6c07d7aca034dc00 0x03603ebd6501a6e0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1450 : W := mkw 0xe41d6ef09b7ba1c0 0x3f20eb7784dbdd0e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1451 : W := mkw 0xf4000080207be5c0 0x3fa000040103df2e 0x43c30000003fe1e0 0x3a1e18000001ff0f

def z1452 : W := mkw 0x12bdb85b7c0f7766 0x4895edc2dbe07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1453 : W := mkw 0x81b808125fc223ee 0xfc0dc04092fe111f 0x404400001fc001e0 0xc202200000fe000f

def z1454 : W := mkw 0x0028b85a7c0f7762 0x480145c2d3e07bbb 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1455 : W := mkw 0x01082b76dd8b2140 0x0808415bb6ec590a 0x7fffffffffffe1ff 0xfbffffffffffff0f

def z1456 : W := mkw 0x0000901a6c047662 0x00000480d36023b3 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1457 : W := mkw 0x03840337cd800000 0x001c2019be6c0000 0x2c1c87ffffc0000f 0xc160e43ffffe0000

def z1458 : W := mkw 0x98e2dd8f16f61ba5 0xc4c716ec78b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1459 : W := mkw 0x040166e000798080 0x00200b370003cc04 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1460 : W := mkw 0x04196e701b0ba140 0x3820cb7380d85d0a 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1461 : W := mkw 0x279d2271e909e44a 0x393ce9138f484f22 0x04810071e001e005 0x082408038f000f00

def z1462 : W := mkw 0x02fffd5f5e800000 0x0017ffeafaf40000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1463 : W := mkw 0x00000ab01962a1c0 0x1000005580cb150e 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1464 : W := mkw 0x00a8b85b7c0b6762 0x080545c2dbe05b3b 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1465 : W := mkw 0x80004c82167203a0 0x0400026410b3901d 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1466 : W := mkw 0x13ffff7fdf8f1324 0x489ffffbfefc7899 0xff7efffffffe1fff 0xf7fbf7fffffff0ff

def z1467 : W := mkw 0x017bff7edf800000 0x000bdffbf6fc0000 0x3c3cffffffc0001f 0xc1e1e7fffffe0000

def z1468 : W := mkw 0xcc67dd8e16f61ba1 0xc6633eec70b7b0dd 0xfb7eff8e1ffe1ffa 0xf7dbf7fc70fff0ff

def z1469 : W := mkw 0x7862910e24845e21 0xc3c31488712422f1 0x8008000e00001e02 0x04004000700000f0

def z1470 : W := mkw 0x7c8ff7eda03ddc04 0x0be47fbf6d01eee0 0xbfbbffffe03ffe1f 0x3dfddfffff01fff0

def z1471 : W := mkw 0xa80000802076dfa1 0xc54000040103b6fd 0xc3c30000003fffe0 0x3e1e18000001ffff

def z1472 : W := mkw 0x0bffff7fdf841800 0x005ffffbfefc20c0 0xbc3cffffffc01e1f 0xc5e1e7fffffe00f0

def z1473 : W := mkw 0x10a0b84b740f5726 0x408505c25ba07ab9 0xf7eff87ffc3ffff7 0xbfbf7fc3ffe1ffff

def z1474 : W := mkw 0x80004ea012728180 0x040002750093940c 0x7bf7fff01fffe1fc 0xfbdfbfff80ffff0f

def z1475 : W := mkw 0x03d74725c3800000 0x001eba392e1c0000 0x0c100781e3c00009 0x4060803c0f1e0000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z7,z0,z2,z8,z5,z6]),(0,[z7,z0,z2,z3,z8,z5,z6]),(1,[z9,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z5,z12,z6]),(0,[z11,z13,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z14]),(1,[z11,z15,z2,z3,z5,z6])],[(0,[z11,z0,z16,z2,z3,z5,z6]),(0,[z17,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z18,z6]),(0,[z19,z20,z0,z2,z3,z5,z6])],[(0,[z21,z0,z2,z22,z3,z5,z6]),(0,[z23,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z24,z5,z6]),(0,[z25,z11,z0,z2,z3,z5,z6]),(0,[z11,z26,z2,z27,z3,z5,z6]),(0,[z11,z26,z2,z28,z3,z5,z6]),(0,[z11,z0,z29,z2,z3,z5,z6]),(0,[z11,z30,z31,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z32,z6]),(1,[z11,z0,z33,z3,z5,z6]),(0,[z11,z0,z2,z34,z3,z5,z6])],[(0,[z35,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z36,z3,z5,z6]),(0,[z7,z10,z11,z0,z2,z5,z6]),(0,[z37,z0,z2,z3,z5,z38,z6]),(0,[z11,z0,z2,z39,z3,z5,z6]),(0,[z11,z30,z0,z2,z27,z5,z6]),(0,[z11,z0,z2,z40,z3,z41,z5]),(0,[z42,z11,z0,z2,z3,z5,z6]),(0,[z43,z11,z0,z2,z3,z44,z6]),(0,[z11,z45,z0,z2,z3,z5,z6])],[(0,[z11,z13,z0,z2,z3,z5,z46]),(0,[z47,z11,z0,z22,z3,z5,z6]),(0,[z11,z48,z0,z2,z3,z5,z6])],[(0,[z11,z30,z0,z49,z2,z5,z6]),(0,[z10,z11,z0,z2,z41,z5,z6]),(0,[z47,z11,z23,z0,z2,z3,z5]),(1,[z11,z0,z2,z3,z50,z6]),(0,[z11,z0,z51,z2,z3,z5,z6])],[(0,[z11,z0,z2,z52,z3,z5,z6]),(0,[z10,z11,z0,z2,z8,z5,z6]),(0,[z53,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z54,z6])],[(0,[z11,z0,z2,z3,z5,z55,z6]),(0,[z10,z11,z0,z2,z56,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z57]),(0,[z10,z11,z58,z0,z2,z5,z6]),(1,[z11,z59,z0,z2,z3,z5]),(0,[z11,z0,z2,z4,z5,z6,z60]),(1,[z11,z0,z2,z61,z3,z6])]],
   [[(0,[z21,z0,z2,z27,z3,z5,z6]),(0,[z62,z11,z0,z2,z3,z5,z6]),(0,[z7,z0,z2,z3,z5,z63,z6]),(0,[z11,z0,z64,z2,z3,z5,z6]),(0,[z11,z0,z2,z65,z3,z5,z6]),(0,[z11,z2,z28,z3,z66,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z67]),(0,[z11,z0,z2,z3,z5,z6,z68])],[(0,[z10,z21,z0,z2,z3,z5,z6]),(1,[z10,z11,z2,z28,z5,z6]),(0,[z19,z11,z0,z2,z3,z5,z6])],[(1,[z69,z16,z2,z3,z5,z6]),(0,[z70,z11,z0,z2,z71,z5,z6]),(0,[z72,z11,z0,z1,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z5,z73])],[(0,[z21,z0,z16,z2,z3,z5,z6]),(0,[z11,z74,z0,z2,z3,z5,z6]),(0,[z75,z11,z0,z2,z3,z5,z6]),(0,[z76,z11,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z77,z5,z6]),(0,[z11,z0,z2,z78,z3,z5,z6])],[(0,[z11,z0,z2,z79,z3,z5,z6]),(1,[z80,z0,z2,z3,z5,z6]),(0,[z81,z82,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z83,z84])],[(0,[z85,z21,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z36,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z84]),(0,[z19,z11,z0,z2,z3,z5,z46])],[(0,[z21,z48,z0,z2,z3,z5,z6]),(0,[z86,z11,z2,z3,z87,z5,z6]),(1,[z88,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z89,z6]),(0,[z11,z0,z2,z90,z91,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z92]),(0,[z11,z0,z2,z3,z93,z5,z6]),(0,[z11,z30,z0,z2,z41,z5,z6])]],
   [[(0,[z21,z70,z0,z2,z3,z5,z6]),(0,[z11,z94,z0,z2,z3,z5,z6]),(0,[z95,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z8,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z96]),(0,[z11,z0,z2,z3,z5,z6,z97]),(0,[z11,z0,z2,z98,z3,z5,z6])],[(0,[z0,z16,z2,z3,z5,z38,z6]),(0,[z11,z99,z0,z2,z3,z5,z6]),(0,[z21,z21,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z100,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z101]),(0,[z7,z102,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z56,z5,z6]),(0,[z11,z103,z0,z2,z3,z5,z6]),(0,[z11,z13,z0,z104,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z105,z6])],[(0,[z11,z0,z2,z3,z5,z6,z106]),(0,[z11,z0,z2,z3,z107,z5,z6]),(0,[z86,z11,z30,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z108]),(0,[z10,z11,z0,z2,z109,z5,z6]),(0,[z11,z58,z0,z2,z3,z44,z6]),(0,[z110,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z111,z16,z2,z3,z6]),(0,[z21,z0,z2,z3,z91,z5,z6]),(0,[z10,z103,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z112,z5,z6]),(0,[z11,z0,z2,z3,z113,z5,z6])],[(1,[z11,z0,z2,z98,z4,z5])],[(0,[z114,z11,z0,z2,z3,z5,z6]),(1,[z10,z0,z1,z2,z5,z6]),(0,[z11,z0,z115,z2,z3,z5,z6]),(0,[z11,z0,z116,z2,z3,z5,z6]),(0,[z81,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z117]),(0,[z118,z11,z0,z2,z3,z5,z6])],[(0,[z102,z11,z0,z2,z3,z38,z6]),(0,[z11,z119,z0,z2,z3,z5,z6])],[(1,[z11,z0,z2,z71,z5,z6]),(0,[z11,z0,z2,z120,z27,z3,z6]),(0,[z11,z0,z2,z3,z5,z6,z121])]],
   [[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z122,z5,z6]),(0,[z11,z0,z2,z123,z3,z5,z84])],[(0,[z124,z11,z0,z2,z3,z5,z6]),(0,[z102,z11,z31,z0,z2,z3,z6]),(0,[z125,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z126,z5,z6]),(0,[z81,z11,z0,z2,z3,z44,z6]),(0,[z11,z0,z2,z127,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z128])],[(0,[z70,z11,z30,z0,z2,z5,z6]),(0,[z21,z94,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z98,z3,z5,z6]),(0,[z11,z0,z2,z3,z129,z5,z6]),(0,[z10,z11,z0,z2,z5,z130,z6]),(0,[z11,z0,z2,z131,z3,z5,z6])],[(0,[z10,z72,z11,z0,z2,z5,z6]),(0,[z62,z0,z1,z2,z3,z5,z6]),(0,[z132,z11,z0,z2,z3,z5,z6]),(0,[z133,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z134,z2,z3,z5,z6])],[(0,[z11,z0,z0,z2,z3,z5,z6]),(0,[z102,z69,z0,z2,z3,z5,z6]),(0,[z10,z69,z11,z0,z2,z5,z6]),(0,[z19,z0,z1,z2,z3,z5,z6])],[(0,[z135,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z136]),(0,[z0,z1,z2,z3,z66,z5,z6]),(0,[z11,z137,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z138,z6]),(0,[z11,z30,z0,z2,z139,z5,z6])],[(0,[z70,z140,z0,z2,z3,z5,z6]),(0,[z141,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z142,z5,z6]),(0,[z0,z2,z3,z5,z6,z143,z144])],[(0,[z11,z0,z2,z3,z5,z145,z6]),(0,[z11,z0,z2,z146,z3,z5,z6]),(0,[z11,z31,z2,z3,z87,z5,z6]),(0,[z11,z147,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z148])]],
   [[(0,[z11,z0,z2,z149,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z5,z6]),(0,[z150,z11,z0,z2,z3,z5,z6]),(0,[z86,z10,z11,z0,z2,z5,z6]),(0,[z11,z48,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z151]),(0,[z152,z11,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z153,z60])],[(1,[z37,z0,z2,z3,z5,z73]),(0,[z10,z11,z154,z0,z2,z5,z6]),(0,[z11,z0,z2,z155,z3,z5,z6])],[(0,[z102,z140,z0,z2,z3,z5,z6]),(0,[z11,z156,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z157,z5,z6]),(0,[z11,z0,z2,z3,z5,z158,z6]),(0,[z11,z0,z26,z2,z3,z5,z6]),(1,[z11,z2,z3,z5,z6,z159]),(0,[z11,z0,z2,z3,z160,z5,z6]),(0,[z11,z0,z2,z3,z161,z5,z6])],[(0,[z11,z162,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z163,z3,z5,z6]),(1,[z11,z0,z3,z5,z6,z164]),(0,[z11,z165,z0,z2,z3,z5,z6]),(0,[z11,z154,z48,z0,z2,z3,z6])],[(0,[z166,z11,z0,z2,z3,z5,z6]),(0,[z11,z167,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z168,z5,z6]),(0,[z169,z11,z0,z2,z3,z5,z6]),(0,[z170,z11,z0,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z3,z44,z5]),(0,[z11,z0,z2,z3,z5,z6,z60]),(1,[z11,z0,z2,z3,z171,z6])],[(0,[z172,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z173,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z174,z6]),(1,[z11,z0,z2,z175,z3,z5]),(0,[z11,z0,z2,z176,z3,z5,z6])],[(0,[z70,z11,z16,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z44,z5,z6]),(0,[z177,z11,z0,z2,z3,z5,z6]),(0,[z11,z2,z28,z3,z87,z5,z6]),(0,[z43,z11,z31,z0,z2,z3,z6]),(0,[z178,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z98,z3,z5,z60]),(0,[z11,z0,z2,z98,z3,z4,z5]),(0,[z154,z45,z0,z2,z3,z5,z6])],[(0,[z11,z179,z0,z2,z3,z5,z6]),(0,[z180,z11,z0,z2,z3,z5,z6]),(0,[z181,z11,z0,z2,z3,z5,z6]),(1,[z182,z0,z2,z3,z138,z6]),(1,[z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z183,z3,z5,z6]),(0,[z184,z0,z2,z3,z5,z6,z46]),(0,[z0,z2,z3,z5,z185,z6,z186])]],
   [[(0,[z11,z0,z2,z3,z5,z187,z6]),(0,[z11,z30,z2,z3,z87,z5,z6]),(1,[z188,z0,z2,z3,z5,z6])],[(0,[z189,z11,z0,z2,z27,z5,z6]),(0,[z11,z0,z190,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z191,z60]),(0,[z11,z154,z0,z2,z3,z5,z192])],[(0,[z193,z11,z0,z2,z3,z5,z6]),(1,[z10,z21,z0,z2,z5,z6]),(0,[z21,z0,z2,z149,z3,z5,z6]),(0,[z81,z182,z11,z0,z2,z3,z6]),(0,[z194,z11,z0,z2,z3,z5,z6]),(1,[z195,z0,z2,z3,z5,z6]),(1,[z196,z11,z0,z3,z5,z6]),(0,[z11,z197,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z198,z6]),(0,[z70,z0,z2,z3,z5,z38,z6]),(0,[z11,z0,z199,z2,z3,z5,z6]),(0,[z43,z11,z0,z134,z3,z5,z6]),(0,[z200,z11,z0,z2,z3,z5,z6])],[(0,[z21,z182,z0,z2,z3,z5,z6]),(0,[z201,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z5,z192])],[(0,[z140,z0,z2,z3,z5,z63,z6]),(0,[z202,z11,z0,z2,z3,z5,z6]),(0,[z86,z11,z0,z3,z56,z5,z6]),(0,[z11,z99,z30,z0,z2,z5,z6]),(0,[z11,z147,z2,z3,z41,z5,z6]),(0,[z11,z154,z48,z0,z2,z3,z5])],[(0,[z11,z0,z203,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z60]),(0,[z204,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z3,z5,z6]),(0,[z19,z11,z2,z28,z3,z5,z6]),(0,[z205,z11,z0,z2,z4,z5,z6]),(0,[z11,z0,z2,z206,z3,z5,z6])],[(0,[z10,z207,z11,z0,z2,z5,z6])]],
   [[(0,[z11,z0,z2,z3,z208,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z209]),(0,[z10,z10,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z192]),(0,[z11,z0,z104,z3,z5,z185,z6]),(1,[z210,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z211])],[(0,[z141,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z90,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z212]),(1,[z11,z0,z104,z3,z5,z185])],[(0,[z213,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z214,z5,z6]),(0,[z86,z81,z11,z2,z3,z5,z6]),(0,[z86,z11,z0,z3,z5,z185,z6]),(1,[z11,z0,z2,z3,z5,z105]),(0,[z11,z0,z215,z2,z3,z5,z6])],[(0,[z216,z21,z0,z2,z3,z5,z6]),(0,[z150,z0,z1,z2,z3,z5,z6]),(1,[z11,z0,z2,z217,z5,z6]),(0,[z205,z11,z30,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z98,z5,z6]),(0,[z11,z218,z0,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z6,z219]),(0,[z11,z0,z104,z2,z3,z5,z101])],[(0,[z70,z11,z140,z2,z3,z5,z6]),(0,[z11,z0,z220,z2,z3,z5,z6]),(0,[z11,z0,z2,z221,z3,z5,z6]),(0,[z11,z0,z49,z3,z56,z5,z6]),(0,[z88,z11,z0,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z6,z191])],[(0,[z48,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z138,z5,z6]),(0,[z11,z0,z222,z2,z3,z5,z6]),(0,[z205,z11,z23,z0,z2,z5,z6]),(0,[z43,z11,z58,z0,z2,z3,z6])],[(0,[z223,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z224]),(1,[z30,z0,z1,z2,z5,z6]),(0,[z9,z0,z2,z27,z3,z5,z6]),(0,[z11,z0,z2,z3,z225,z5,z6]),(0,[z11,z0,z22,z3,z5,z185,z6]),(0,[z0,z2,z3,z56,z5,z89,z6]),(0,[z11,z15,z2,z3,z5,z6,z84])],[(0,[z10,z11,z0,z16,z2,z5,z6]),(0,[z11,z0,z2,z226,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z227]),(0,[z11,z154,z0,z2,z3,z5,z63]),(0,[z11,z0,z2,z3,z5,z6,z228]),(0,[z11,z229,z0,z2,z3,z5,z6])]],
   [[(0,[z230,z11,z0,z2,z3,z5,z6]),(0,[z231,z11,z0,z3,z5,z6,z144])],[(0,[z21,z150,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z232,z5,z6]),(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z0,z1,z2,z22,z3,z5,z6]),(0,[z11,z0,z233,z2,z3,z5,z6]),(0,[z80,z11,z0,z2,z3,z5,z6]),(0,[z234,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z49,z3,z5,z185,z6])],[(0,[z69,z70,z0,z2,z3,z5,z6]),(0,[z0,z16,z1,z2,z3,z5,z6]),(0,[z13,z0,z1,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z192]),(0,[z11,z58,z30,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z44,z5,z6]),(0,[z235,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z236,z6]),(0,[z11,z0,z2,z237,z3,z5,z6]),(0,[z11,z238,z0,z2,z3,z5,z6])],[(0,[z69,z21,z0,z2,z3,z5,z6]),(0,[z86,z21,z11,z0,z3,z5,z6])],[(0,[z11,z48,z0,z2,z3,z138,z6]),(1,[z11,z30,z2,z5,z236,z6]),(0,[z11,z0,z2,z239,z3,z5,z6]),(0,[z11,z0,z240,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z241]),(0,[z11,z0,z2,z242,z3,z5,z6])],[(0,[z243,z11,z0,z2,z3,z5,z6]),(0,[z11,z244,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z73]),(0,[z21,z0,z2,z3,z5,z63,z6]),(0,[z11,z0,z2,z3,z245,z5,z6]),(0,[z11,z30,z0,z2,z98,z5,z6]),(1,[z10,z103,z0,z2,z5,z6]),(1,[z11,z0,z2,z239,z3,z6]),(0,[z11,z0,z134,z2,z3,z6,z246])],[(0,[z11,z0,z247,z2,z3,z5,z6]),(0,[z248,z11,z0,z16,z2,z3,z5]),(0,[z11,z0,z249,z2,z3,z5,z6]),(0,[z11,z250,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z251]),(0,[z11,z0,z2,z3,z252,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z253]),(0,[z182,z11,z0,z2,z3,z38,z6]),(0,[z11,z0,z2,z3,z5,z254,z6]),(1,[z11,z23,z0,z2,z5,z60])]],
   [[(0,[z11,z140,z30,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z255,z6]),(0,[z11,z0,z2,z3,z5,z6,z256]),(0,[z11,z257,z0,z26,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z258]),(0,[z11,z0,z2,z3,z5,z6,z186]),(0,[z11,z0,z259,z2,z3,z5,z6])],[(0,[z70,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z16,z2,z5,z6]),(0,[z21,z0,z49,z2,z3,z5,z6]),(0,[z11,z0,z2,z27,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z260]),(0,[z11,z0,z2,z28,z3,z5,z6]),(0,[z11,z31,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z261,z84])],[(0,[z11,z0,z2,z262,z3,z5,z6]),(0,[z11,z0,z263,z2,z3,z5,z6]),(0,[z182,z11,z31,z0,z2,z3,z6]),(0,[z11,z0,z2,z3,z264,z5,z6]),(0,[z11,z0,z2,z120,z3,z5,z6]),(0,[z11,z0,z2,z3,z265,z5,z6]),(0,[z19,z11,z2,z3,z5,z6,z46]),(0,[z11,z0,z2,z3,z5,z6,z266]),(0,[z11,z0,z2,z3,z5,z6,z246]),(0,[z11,z58,z0,z2,z5,z6,z84])],[(0,[z11,z0,z111,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z267,z6]),(0,[z11,z268,z0,z2,z3,z5,z6]),(0,[z11,z269,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z270]),(0,[z11,z0,z2,z3,z5,z6,z271])],[(0,[z21,z0,z2,z3,z5,z236,z6]),(0,[z72,z11,z30,z0,z2,z5,z6]),(0,[z0,z1,z2,z36,z3,z5,z6]),(0,[z11,z0,z2,z3,z272,z5,z6]),(0,[z81,z102,z11,z0,z2,z3,z6]),(0,[z11,z30,z0,z2,z44,z5,z6])],[(0,[z213,z0,z1,z2,z3,z5,z6]),(0,[z102,z11,z0,z2,z3,z5,z6]),(0,[z150,z11,z0,z2,z3,z5,z73]),(0,[z11,z0,z2,z3,z273,z5,z6]),(0,[z11,z0,z2,z3,z274,z5,z6]),(0,[z11,z0,z2,z3,z275,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z276])],[(0,[z10,z11,z0,z2,z5,z38,z6]),(0,[z193,z11,z30,z0,z2,z5,z6]),(0,[z10,z80,z11,z0,z2,z5,z6]),(1,[z20,z0,z2,z3,z5,z6]),(0,[z277,z11,z0,z2,z3,z5,z6]),(0,[z11,z278,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z3,z44,z192])],[(0,[z47,z21,z0,z2,z3,z5,z6]),(0,[z7,z37,z0,z2,z3,z5,z6]),(0,[z279,z11,z0,z2,z3,z5,z6]),(0,[z47,z11,z13,z0,z2,z3,z5]),(0,[z11,z0,z104,z2,z98,z3,z5])]],
   [[(0,[z11,z0,z2,z280,z3,z5,z6]),(0,[z11,z0,z2,z281,z3,z5,z6]),(1,[z11,z0,z2,z120,z3,z6]),(0,[z11,z0,z282,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z283,z5,z6]),(0,[z11,z0,z2,z3,z50,z6,z101]),(1,[z11,z0,z3,z5,z6,z284]),(0,[z285,z11,z0,z2,z3,z5,z6])],[(0,[z286,z11,z0,z2,z3,z5,z6]),(0,[z287,z11,z2,z3,z5,z6,z101])],[(0,[z11,z0,z288,z2,z3,z5,z6]),(0,[z81,z11,z30,z2,z3,z5,z6]),(0,[z11,z0,z2,z289,z3,z5,z6]),(0,[z11,z0,z2,z3,z290,z5,z6]),(0,[z43,z11,z0,z49,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z291,z6]),(0,[z21,z0,z2,z28,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z144]),(0,[z21,z31,z0,z2,z3,z5,z6]),(0,[z11,z0,z292,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z293])],[(0,[z294,z11,z0,z2,z3,z5,z6]),(0,[z19,z21,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z246]),(0,[z11,z0,z2,z3,z5,z295,z6]),(0,[z86,z11,z30,z0,z2,z5,z6]),(0,[z296,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z91,z5,z6])],[(0,[z11,z30,z2,z3,z66,z5,z6]),(1,[z11,z0,z2,z297,z3,z6])],[(1,[z11,z0,z2,z3,z5,z6]),(0,[z298,z11,z0,z2,z3,z5,z6]),(0,[z86,z43,z11,z0,z3,z5,z6]),(0,[z213,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z299,z5,z6]),(0,[z11,z0,z2,z3,z300,z5,z6]),(0,[z11,z0,z49,z2,z4,z5,z6])],[(0,[z11,z0,z2,z301,z3,z5,z6]),(0,[z72,z11,z257,z0,z3,z5,z6]),(0,[z302,z11,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z87,z5,z6]),(0,[z10,z11,z0,z2,z5,z185,z6]),(0,[z11,z0,z303,z2,z3,z5,z6]),(0,[z304,z11,z0,z2,z3,z5,z6])]],
   [[(0,[z305,z21,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z306,z5,z6]),(0,[z11,z30,z0,z2,z5,z38,z6]),(0,[z150,z0,z2,z3,z138,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z307]),(0,[z11,z0,z2,z308,z3,z5,z6]),(1,[z11,z218,z0,z2,z3,z6]),(0,[z11,z0,z2,z3,z309,z5,z6]),(0,[z11,z58,z0,z2,z3,z6,z84]),(1,[z11,z310,z2,z3,z5,z6]),(0,[z11,z154,z0,z2,z3,z44,z6])],[(0,[z0,z1,z2,z98,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z6]),(1,[z150,z0,z2,z3,z5,z63])],[(0,[z311,z11,z0,z16,z2,z3,z6]),(0,[z11,z0,z2,z3,z5,z312,z6]),(0,[z0,z2,z3,z138,z5,z6,z73]),(0,[z205,z11,z0,z49,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z313]),(0,[z11,z0,z2,z3,z5,z6,z314]),(0,[z315,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z316,z5,z6]),(1,[z184,z0,z2,z3,z5,z6]),(0,[z184,z11,z0,z2,z3,z5,z6])],[(0,[z70,z0,z1,z2,z3,z5,z6]),(0,[z10,z11,z0,z26,z2,z5,z6])],[(0,[z11,z0,z317,z2,z3,z5,z6]),(0,[z11,z0,z2,z318,z3,z5,z6]),(0,[z11,z0,z319,z2,z3,z5,z6]),(0,[z86,z11,z2,z27,z3,z5,z6]),(0,[z11,z0,z320,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z46]),(0,[z11,z0,z2,z3,z5,z6,z321]),(0,[z11,z0,z2,z3,z50,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z322]),(1,[z11,z0,z2,z225,z5,z6]),(0,[z11,z31,z0,z2,z3,z87,z6]),(0,[z11,z323,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z297,z3,z6,z101]),(0,[z11,z324,z0,z2,z3,z5,z6]),(0,[z325,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z326,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z4,z5,z6]),(1,[z287,z11,z2,z3,z5,z6]),(0,[z11,z58,z0,z2,z3,z91,z6])]],
   [[(1,[z11,z0,z111,z2,z3,z6]),(0,[z11,z0,z2,z3,z327,z5,z6]),(0,[z328,z21,z0,z2,z3,z5,z6]),(0,[z102,z0,z1,z2,z3,z5,z6]),(0,[z37,z0,z2,z36,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z329])],[(0,[z11,z330,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z87,z5,z6]),(0,[z11,z30,z0,z2,z5,z185,z6]),(0,[z331,z11,z0,z2,z3,z5,z6]),(0,[z332,z11,z0,z2,z3,z5,z6]),(0,[z333,z11,z0,z2,z3,z5,z6]),(0,[z11,z334,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z335,z3,z5,z6])],[(0,[z11,z0,z2,z336,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z337]),(0,[z11,z338,z0,z2,z3,z5,z6]),(0,[z205,z11,z0,z2,z3,z5,z6]),(0,[z205,z11,z0,z22,z3,z5,z6])],[(0,[z11,z0,z2,z339,z3,z5,z6]),(0,[z11,z0,z340,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z312,z6]),(0,[z37,z21,z0,z2,z3,z5,z6]),(0,[z0,z1,z134,z2,z3,z5,z6]),(1,[z11,z0,z2,z3,z5,z341]),(0,[z37,z11,z13,z0,z2,z3,z5]),(0,[z10,z11,z30,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z57]),(1,[z342,z11,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z98,z5,z6]),(0,[z11,z0,z2,z3,z343,z5,z6])],[(0,[z150,z0,z16,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z6,z143]),(0,[z19,z11,z0,z104,z2,z3,z5]),(0,[z11,z218,z0,z2,z3,z41,z6]),(0,[z11,z0,z2,z3,z44,z6,z192])],[(0,[z11,z0,z2,z3,z344,z5,z6]),(0,[z11,z0,z2,z345,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z346]),(0,[z11,z30,z0,z26,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z347]),(0,[z11,z0,z215,z3,z5,z6,z60])],[(0,[z21,z0,z2,z3,z5,z6,z46]),(0,[z11,z0,z2,z3,z5,z6,z341]),(0,[z11,z348,z0,z2,z3,z5,z6]),(0,[z11,z349,z0,z2,z3,z5,z6]),(1,[z11,z2,z3,z5,z6,z153])]],
   [[(0,[z350,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z351]),(0,[z58,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z352,z5,z6,z46]),(0,[z353,z0,z2,z3,z56,z5,z6]),(0,[z11,z0,z2,z3,z5,z354,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z149,z3,z5,z6]),(0,[z102,z11,z30,z0,z2,z5,z6]),(0,[z355,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z4,z5,z6]),(0,[z11,z0,z2,z5,z236,z6,z271]),(0,[z11,z58,z0,z2,z3,z5,z6])],[(1,[z0,z2,z356,z3,z5,z6]),(0,[z11,z357,z0,z2,z3,z5,z6])],[(0,[z0,z1,z26,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z157,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z358]),(0,[z182,z0,z2,z3,z5,z63,z6]),(0,[z150,z11,z13,z0,z2,z3,z5]),(1,[z11,z0,z2,z5,z6,z271]),(0,[z11,z0,z2,z359,z3,z5,z6]),(0,[z11,z0,z134,z2,z90,z3,z6]),(0,[z11,z0,z104,z2,z3,z5,z185])],[(0,[z11,z0,z2,z3,z5,z6,z360]),(0,[z10,z11,z0,z2,z5,z6,z84]),(0,[z11,z0,z2,z361,z3,z5,z6]),(0,[z47,z19,z11,z0,z2,z3,z5])],[(0,[z11,z0,z2,z3,z362,z5,z6]),(0,[z43,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z60]),(0,[z11,z0,z363,z2,z3,z5,z6]),(1,[z11,z0,z2,z3,z5,z364]),(0,[z10,z11,z30,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z365]),(0,[z11,z0,z2,z3,z171,z5,z6])],[(0,[z0,z16,z2,z36,z3,z5,z6]),(0,[z366,z11,z0,z2,z3,z5,z6]),(1,[z311,z11,z0,z2,z3,z6]),(0,[z367,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z368]),(0,[z11,z257,z0,z3,z56,z5,z6]),(0,[z11,z30,z30,z0,z2,z5,z6]),(0,[z11,z2,z28,z3,z5,z236,z6]),(0,[z11,z0,z2,z3,z5,z369,z6]),(0,[z11,z0,z2,z3,z5,z6,z370]),(0,[z11,z0,z2,z239,z3,z41,z6]),(0,[z11,z0,z2,z3,z5,z6,z371])],[(0,[z69,z0,z2,z3,z5,z63,z6]),(0,[z11,z0,z2,z3,z5,z6,z372]),(0,[z43,z81,z11,z0,z2,z3,z6]),(0,[z11,z0,z373,z2,z3,z5,z6]),(0,[z205,z11,z0,z2,z22,z5,z6]),(0,[z11,z374,z0,z2,z3,z5,z6])]],
   [[(0,[z11,z0,z2,z3,z5,z6,z375]),(0,[z11,z0,z2,z3,z376,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z101]),(0,[z81,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z377,z3,z5,z6]),(0,[z43,z11,z0,z2,z3,z56,z6]),(0,[z11,z0,z2,z3,z5,z6,z378])],[(0,[z11,z0,z2,z379,z3,z5,z6]),(0,[z11,z0,z2,z380,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z381]),(0,[z10,z11,z0,z2,z149,z5,z6]),(0,[z7,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z382,z2,z3,z5,z6]),(0,[z11,z383,z0,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z171,z6,z60]),(0,[z11,z384,z0,z2,z3,z5,z6])],[(0,[z11,z16,z2,z28,z3,z5,z6]),(0,[z0,z2,z36,z3,z138,z5,z6]),(0,[z11,z0,z2,z385,z3,z5,z6]),(0,[z386,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z222,z2,z3,z6,z46])],[(0,[z21,z58,z0,z2,z3,z5,z6]),(0,[z72,z11,z0,z2,z3,z5,z6]),(1,[z11,z233,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z387,z5,z6]),(0,[z11,z0,z2,z3,z5,z388,z6]),(0,[z0,z2,z3,z5,z6,z219,z246]),(1,[z11,z154,z48,z0,z2,z3])],[(0,[z389,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z390,z3,z5,z6]),(0,[z391,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z392,z6]),(1,[z0,z2,z3,z5,z6,z83])],[(0,[z21,z11,z0,z1,z3,z5,z6]),(0,[z11,z0,z2,z3,z393,z5,z6]),(0,[z205,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z41,z5,z6]),(0,[z11,z0,z2,z3,z5,z394,z6]),(0,[z11,z0,z2,z3,z395,z5,z6]),(0,[z11,z0,z396,z2,z3,z5,z6])],[(0,[z397,z11,z0,z2,z3,z5,z6]),(0,[z0,z363,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z8,z5,z6]),(0,[z37,z11,z0,z2,z3,z5,z63]),(0,[z11,z0,z2,z3,z398,z5,z6]),(1,[z11,z0,z2,z173,z3,z5]),(0,[z81,z11,z26,z2,z3,z5,z6]),(0,[z43,z11,z30,z0,z2,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z84]),(0,[z47,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z399,z2,z3,z5,z6]),(0,[z11,z400,z0,z2,z3,z5,z6])],[(0,[z401,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z402]),(0,[z403,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z217,z3,z5,z6]),(1,[z0,z404,z2,z3,z5,z6])]],
   [[(1,[z11,z140,z30,z2,z5,z6]),(0,[z11,z405,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z153]),(0,[z11,z0,z2,z3,z5,z6,z406])],[(0,[z204,z21,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z372]),(0,[z407,z11,z0,z2,z3,z5,z6]),(1,[z81,z11,z2,z3,z6,z144]),(0,[z11,z0,z2,z3,z408,z5,z6]),(0,[z11,z0,z104,z2,z3,z5,z6])],[(0,[z11,z30,z16,z2,z3,z5,z6]),(0,[z7,z11,z30,z0,z2,z5,z6]),(1,[z11,z137,z2,z3,z5,z6]),(0,[z11,z409,z0,z2,z3,z5,z6]),(0,[z102,z0,z2,z3,z5,z38,z6]),(0,[z0,z2,z3,z5,z63,z6,z73]),(0,[z11,z30,z0,z2,z5,z6,z101]),(0,[z11,z0,z2,z3,z252,z5,z246]),(0,[z353,z11,z0,z2,z3,z5,z6]),(0,[z11,z410,z0,z2,z3,z5,z6])],[(1,[z21,z0,z1,z3,z5,z6]),(0,[z21,z23,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z149,z5,z6]),(0,[z0,z220,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z38,z6]),(0,[z86,z11,z0,z2,z3,z5,z6]),(0,[z86,z19,z11,z2,z3,z5,z6]),(1,[z0,z2,z411,z3,z5,z6]),(1,[z412,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z413])],[(0,[z10,z11,z0,z2,z66,z5,z6]),(0,[z11,z0,z2,z414,z3,z5,z6]),(0,[z11,z0,z2,z3,z415,z5,z6])],[(0,[z11,z0,z2,z3,z265,z5,z144]),(0,[z11,z0,z2,z3,z5,z6,z416]),(0,[z11,z417,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z63,z6]),(0,[z11,z0,z2,z3,z5,z6,z73]),(0,[z11,z0,z418,z2,z3,z5,z6]),(0,[z419,z11,z0,z2,z27,z3,z6]),(0,[z11,z0,z303,z2,z5,z6,z46]),(0,[z11,z2,z420,z3,z41,z5,z6]),(0,[z421,z11,z0,z2,z3,z5,z6]),(0,[z412,z11,z0,z2,z3,z5,z6])],[(0,[z422,z11,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z393,z5,z6]),(0,[z21,z0,z2,z3,z41,z5,z6]),(0,[z11,z0,z2,z423,z3,z5,z6]),(0,[z11,z0,z2,z424,z3,z5,z6]),(0,[z37,z182,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z425,z3,z5,z6]),(0,[z426,z48,z0,z2,z3,z5,z6])]],
   [[(0,[z21,z0,z2,z3,z8,z5,z6]),(0,[z0,z1,z2,z226,z3,z5,z6]),(1,[z231,z11,z0,z3,z5,z6]),(0,[z11,z13,z0,z2,z3,z44,z5]),(0,[z205,z11,z0,z2,z91,z5,z6])],[(0,[z427,z11,z0,z2,z3,z5,z6]),(0,[z223,z21,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z56,z5,z6]),(0,[z207,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z428,z3,z5,z6]),(0,[z43,z11,z257,z0,z3,z5,z6]),(0,[z11,z48,z0,z134,z2,z3,z6]),(0,[z429,z11,z0,z2,z3,z5,z6]),(0,[z430,z11,z0,z2,z3,z5,z6])],[(1,[z422,z11,z0,z3,z5,z6]),(0,[z11,z140,z30,z0,z2,z5,z6]),(0,[z11,z0,z431,z2,z3,z5,z6]),(0,[z11,z0,z2,z432,z3,z5,z6]),(0,[z11,z0,z49,z2,z3,z5,z6]),(0,[z11,z433,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z434,z5,z6])],[(0,[z21,z0,z104,z2,z3,z5,z6]),(0,[z81,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z236,z6]),(0,[z435,z11,z0,z2,z3,z5,z6]),(0,[z436,z10,z11,z0,z2,z5,z6]),(1,[z11,z0,z2,z3,z415,z6]),(0,[z11,z0,z2,z3,z437,z5,z6]),(0,[z11,z0,z2,z61,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z438,z6]),(0,[z439,z11,z0,z2,z3,z5,z6]),(1,[z207,z0,z2,z36,z5,z6]),(1,[z177,z11,z0,z2,z3,z5]),(0,[z440,z11,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z3,z252,z5]),(0,[z47,z11,z0,z2,z3,z44,z5]),(0,[z11,z48,z0,z2,z3,z44,z5])],[(0,[z441,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z442,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z5,z63]),(1,[z19,z11,z30,z2,z5,z6]),(0,[z81,z11,z0,z2,z3,z87,z6]),(0,[z11,z0,z443,z2,z3,z5,z6])],[(0,[z11,z0,z2,z444,z3,z5,z6]),(0,[z72,z0,z1,z2,z3,z5,z6]),(0,[z445,z257,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z66,z5,z6]),(0,[z11,z0,z446,z2,z3,z5,z6]),(1,[z11,z58,z0,z2,z6,z84])],[(0,[z70,z11,z0,z2,z447,z5,z6]),(1,[z419,z11,z0,z2,z3,z6]),(0,[z10,z11,z0,z326,z2,z5,z6]),(0,[z11,z0,z2,z109,z3,z5,z6]),(0,[z11,z448,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z449]),(0,[z11,z23,z0,z2,z3,z4,z5]),(0,[z11,z23,z0,z2,z3,z5,z60]),(0,[z11,z0,z2,z61,z3,z6,z60])]],
   [[(0,[z70,z0,z2,z36,z3,z5,z6]),(0,[z450,z11,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z253]),(0,[z11,z0,z451,z2,z3,z5,z6]),(0,[z11,z0,z2,z452,z3,z5,z6]),(0,[z11,z0,z2,z453,z3,z5,z6])],[(0,[z11,z0,z2,z3,z454,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z455]),(0,[z11,z0,z2,z456,z3,z5,z6]),(0,[z19,z11,z0,z2,z3,z44,z5]),(0,[z457,z11,z0,z2,z3,z5,z6])],[(0,[z311,z11,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z27,z3,z5,z6]),(0,[z0,z1,z2,z28,z3,z5,z6]),(0,[z11,z0,z2,z458,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z459,z6]),(0,[z11,z0,z2,z3,z5,z130,z6]),(1,[z353,z0,z2,z3,z5,z6])],[(0,[z11,z0,z460,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z246]),(0,[z7,z207,z0,z2,z3,z5,z6]),(0,[z37,z10,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z3,z5,z6]),(0,[z47,z11,z0,z2,z3,z5,z101])],[(0,[z11,z0,z2,z3,z5,z291,z6]),(0,[z461,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z462,z6]),(0,[z37,z150,z0,z2,z3,z5,z6]),(0,[z81,z11,z30,z0,z2,z5,z6]),(0,[z463,z11,z0,z2,z3,z5,z6]),(0,[z10,z80,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z144])],[(0,[z11,z0,z2,z464,z3,z5,z6]),(0,[z11,z23,z30,z0,z2,z5,z6]),(1,[z11,z0,z49,z41,z5,z6]),(0,[z465,z11,z0,z2,z3,z5,z6])],[(0,[z86,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z466,z2,z3,z5,z6]),(0,[z11,z0,z2,z467,z3,z5,z6]),(0,[z468,z11,z0,z2,z3,z5,z6]),(0,[z0,z2,z411,z3,z41,z5,z6]),(0,[z11,z15,z0,z2,z3,z5,z6])],[(0,[z85,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z49,z2,z22,z5,z6])]],
   [[(0,[z11,z0,z2,z3,z469,z5,z6]),(0,[z11,z470,z0,z2,z3,z5,z6]),(0,[z37,z0,z2,z3,z5,z6,z73]),(0,[z11,z471,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z472,z3,z5,z6]),(0,[z11,z0,z473,z2,z3,z5,z6])],[(0,[z86,z47,z11,z0,z3,z5,z6]),(0,[z0,z2,z65,z27,z3,z5,z6]),(0,[z11,z0,z2,z3,z474,z5,z6]),(0,[z11,z0,z134,z2,z3,z44,z6]),(0,[z11,z0,z2,z3,z5,z6,z475])],[(1,[z366,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z476,z5,z6]),(0,[z0,z2,z3,z138,z5,z38,z6]),(0,[z182,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z477,z6]),(0,[z11,z0,z2,z3,z5,z478,z6])],[(1,[z86,z21,z0,z3,z5,z6])],[(1,[z11,z0,z203,z2,z3,z5]),(1,[z11,z0,z2,z447,z5,z6]),(0,[z10,z11,z0,z2,z138,z5,z6]),(0,[z479,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z105,z84])],[(0,[z11,z0,z2,z480,z3,z5,z6]),(0,[z21,z0,z460,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z91,z5,z6]),(0,[z11,z30,z0,z2,z3,z5,z6]),(0,[z81,z11,z2,z28,z3,z5,z6]),(1,[z11,z0,z2,z453,z5,z6]),(0,[z11,z58,z0,z2,z90,z5,z6]),(1,[z45,z0,z2,z3,z5,z6])],[(0,[z140,z0,z1,z2,z3,z5,z6]),(0,[z11,z481,z0,z2,z3,z5,z6]),(1,[z86,z11,z30,z2,z5,z6]),(1,[z11,z147,z2,z3,z5,z6]),(1,[z43,z11,z0,z3,z6,z246]),(0,[z11,z482,z0,z2,z3,z5,z6])],[(0,[z439,z0,z1,z2,z3,z5,z6]),(0,[z150,z11,z0,z2,z3,z295,z6]),(0,[z188,z0,z2,z3,z5,z6,z144]),(0,[z11,z0,z3,z5,z185,z6,z101]),(0,[z11,z48,z0,z2,z90,z3,z6]),(1,[z11,z0,z215,z3,z5,z6])]],
   [[(0,[z10,z11,z0,z2,z22,z5,z6]),(0,[z196,z11,z0,z2,z3,z5,z6]),(0,[z210,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z483,z6]),(0,[z11,z0,z2,z484,z3,z5,z6]),(0,[z11,z0,z485,z2,z3,z5,z6]),(1,[z21,z0,z2,z3,z5,z6]),(0,[z486,z11,z0,z2,z3,z5,z6]),(0,[z86,z11,z2,z3,z5,z236,z6]),(0,[z11,z0,z487,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z488,z5,z6])],[(0,[z21,z0,z2,z3,z469,z5,z6]),(0,[z11,z0,z2,z3,z5,z489,z6]),(1,[z0,z2,z65,z3,z5,z6]),(0,[z133,z0,z2,z22,z3,z5,z6]),(0,[z11,z0,z2,z3,z490,z5,z6])],[(0,[z72,z11,z0,z149,z3,z5,z6]),(0,[z11,z0,z2,z491,z3,z5,z6]),(0,[z11,z30,z26,z2,z3,z5,z6]),(0,[z11,z492,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z261]),(0,[z11,z0,z2,z3,z5,z6,z493])],[(0,[z194,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z453,z5,z6,z246])],[(0,[z11,z0,z2,z3,z5,z494,z6]),(0,[z11,z48,z31,z0,z2,z3,z6]),(1,[z19,z11,z2,z3,z5,z46]),(0,[z11,z495,z0,z2,z3,z5,z6]),(0,[z43,z11,z0,z22,z3,z5,z6]),(0,[z43,z11,z0,z2,z3,z5,z6]),(0,[z287,z11,z0,z2,z3,z5,z6])],[(0,[z95,z21,z0,z2,z3,z5,z6]),(0,[z10,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z46]),(0,[z0,z317,z1,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z138,z5,z6]),(0,[z445,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z496]),(0,[z11,z0,z2,z3,z352,z5,z6]),(0,[z11,z58,z0,z49,z2,z5,z6]),(0,[z11,z0,z497,z2,z3,z5,z6])],[(0,[z21,z30,z0,z2,z3,z5,z6]),(1,[z102,z0,z2,z3,z38,z6]),(0,[z11,z0,z2,z3,z5,z6,z498]),(0,[z499,z11,z0,z2,z3,z5,z6]),(0,[z500,z11,z30,z0,z2,z5,z6]),(1,[z11,z2,z3,z5,z6,z365])]],
   [[(0,[z11,z0,z2,z501,z3,z5,z6]),(0,[z86,z11,z2,z28,z3,z5,z6]),(0,[z440,z11,z30,z0,z2,z5,z6]),(0,[z502,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z49,z2,z91,z5,z6]),(1,[z0,z2,z3,z5,z89,z6]),(0,[z11,z0,z503,z2,z3,z5,z6]),(0,[z210,z0,z2,z3,z5,z6,z84]),(0,[z11,z0,z2,z3,z5,z6,z192])],[(0,[z7,z11,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z134,z2,z5,z6]),(0,[z11,z0,z2,z3,z504,z5,z6]),(0,[z205,z11,z0,z2,z41,z5,z6]),(0,[z11,z0,z2,z505,z3,z5,z6])],[(0,[z69,z11,z16,z2,z3,z5,z6]),(0,[z11,z0,z506,z2,z3,z5,z6]),(0,[z7,z11,z0,z2,z36,z5,z6]),(0,[z11,z30,z0,z2,z22,z5,z6]),(1,[z11,z0,z431,z2,z5,z6]),(0,[z11,z0,z2,z507,z87,z5,z6]),(0,[z11,z13,z0,z2,z3,z5,z236])],[(0,[z0,z1,z2,z336,z3,z5,z6]),(1,[z103,z0,z2,z3,z5,z6]),(0,[z11,z508,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z509,z6]),(1,[z11,z0,z2,z437,z5,z6])],[],[(0,[z205,z21,z0,z2,z3,z5,z6]),(0,[z86,z11,z257,z2,z3,z5,z6]),(0,[z11,z0,z2,z510,z3,z5,z6]),(1,[z11,z0,z2,z40,z3,z5]),(0,[z11,z0,z2,z123,z3,z5,z6])],[(1,[z11,z31,z2,z3,z87,z6]),(0,[z511,z0,z2,z3,z5,z6,z246])],[(0,[z19,z37,z11,z0,z2,z3,z5]),(0,[z19,z150,z11,z0,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z6,z260]),(0,[z296,z11,z0,z2,z3,z5,z6]),(0,[z11,z154,z0,z2,z3,z5,z6])]],
   [[(0,[z207,z11,z0,z2,z3,z5,z6]),(0,[z11,z512,z0,z2,z3,z5,z6]),(0,[z463,z11,z30,z0,z2,z5,z6]),(0,[z10,z11,z13,z0,z2,z5,z6]),(0,[z11,z0,z2,z225,z5,z6,z144]),(0,[z11,z0,z2,z3,z5,z6,z513]),(1,[z511,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z514,z5,z6])],[(0,[z11,z140,z0,z2,z3,z5,z6]),(1,[z11,z30,z16,z2,z5,z6]),(0,[z515,z11,z0,z2,z3,z5,z6]),(0,[z516,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z517,z3,z5,z6]),(0,[z207,z11,z0,z2,z36,z5,z6]),(0,[z10,z11,z0,z2,z91,z5,z6]),(0,[z10,z11,z23,z0,z2,z5,z6]),(0,[z11,z0,z2,z518,z3,z5,z6]),(0,[z11,z0,z2,z90,z3,z44,z6])],[(0,[z21,z0,z2,z3,z5,z6,z192]),(0,[z10,z11,z0,z1,z2,z5,z6]),(0,[z19,z195,z0,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z5,z6,z60]),(0,[z11,z0,z3,z5,z6,z211,z60])],[(0,[z11,z0,z2,z3,z5,z519,z6]),(0,[z520,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z134,z2,z5,z6]),(0,[z234,z10,z11,z0,z2,z5,z6]),(0,[z521,z11,z0,z2,z3,z5,z6]),(0,[z81,z11,z31,z2,z3,z5,z6]),(0,[z19,z11,z0,z2,z3,z5,z236]),(0,[z465,z154,z0,z2,z3,z5,z6])],[(0,[z21,z72,z0,z2,z3,z5,z6]),(0,[z522,z11,z0,z2,z3,z5,z6]),(0,[z486,z0,z1,z2,z3,z5,z6]),(0,[z523,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z524])],[(0,[z11,z0,z2,z3,z525,z5,z6]),(0,[z11,z0,z2,z3,z526,z5,z6]),(0,[z11,z0,z2,z3,z5,z527,z6]),(0,[z528,z11,z0,z2,z3,z5,z6]),(0,[z529,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z530,z5,z6]),(0,[z531,z10,z11,z0,z2,z5,z6]),(0,[z11,z31,z0,z2,z3,z6,z144]),(0,[z11,z59,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z532,z6]),(0,[z11,z0,z2,z3,z5,z6,z533]),(0,[z11,z0,z534,z2,z3,z5,z6]),(0,[z11,z0,z2,z297,z3,z5,z6]),(0,[z11,z0,z2,z535,z3,z5,z6]),(0,[z11,z0,z2,z3,z536,z5,z6])],[(0,[z248,z11,z0,z2,z3,z5,z6]),(0,[z21,z11,z30,z0,z2,z5,z6]),(0,[z537,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z538,z5,z6]),(0,[z11,z0,z2,z77,z5,z6,z101]),(0,[z11,z0,z2,z3,z539,z5,z6])]],
   [[(0,[z19,z11,z30,z2,z3,z5,z6]),(0,[z10,z11,z48,z0,z2,z5,z6]),(0,[z10,z11,z2,z28,z3,z5,z6]),(0,[z11,z2,z3,z5,z236,z6,z46]),(0,[z540,z11,z0,z2,z3,z5,z6]),(0,[z285,z0,z2,z3,z5,z6,z60])],[(0,[z11,z541,z0,z2,z3,z5,z6]),(0,[z21,z154,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z542,z6]),(0,[z11,z543,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z219])],[(0,[z11,z0,z2,z3,z544,z5,z6]),(0,[z11,z30,z13,z0,z2,z5,z6]),(0,[z11,z0,z3,z5,z6,z164,z144]),(0,[z545,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z191])],[(0,[z422,z11,z0,z16,z3,z5,z6]),(0,[z21,z140,z0,z2,z3,z5,z6]),(0,[z140,z0,z2,z3,z138,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z546]),(0,[z11,z0,z2,z547,z3,z5,z6]),(0,[z11,z548,z0,z2,z3,z5,z6]),(0,[z11,z30,z2,z3,z5,z236,z6]),(0,[z11,z30,z0,z2,z91,z5,z6]),(0,[z11,z0,z2,z3,z5,z12,z6]),(0,[z11,z0,z549,z2,z3,z5,z6])],[(0,[z550,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z1,z2,z5,z6]),(0,[z11,z257,z0,z2,z3,z5,z6]),(0,[z11,z551,z0,z2,z3,z5,z6]),(0,[z231,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z552,z3,z5,z6]),(0,[z11,z0,z2,z553,z3,z5,z6])],[(0,[z37,z69,z0,z2,z3,z5,z6]),(1,[z21,z30,z0,z2,z5,z6]),(0,[z11,z554,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z555,z5,z6]),(0,[z11,z0,z556,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z41,z5,z6]),(0,[z557,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z38,z6]),(0,[z11,z257,z0,z3,z5,z185,z6]),(0,[z558,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z559,z5,z6]),(0,[z11,z0,z560,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z561])],[(0,[z562,z11,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z8,z5,z6]),(0,[z11,z471,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z90,z5,z6]),(1,[z563,z0,z2,z3,z5,z6])]],
   [[(0,[z10,z11,z140,z0,z2,z5,z6]),(0,[z11,z0,z564,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z112,z5,z6]),(0,[z11,z0,z33,z3,z5,z6,z84])],[(0,[z182,z11,z0,z2,z3,z5,z6]),(0,[z11,z565,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z126,z5,z6]),(0,[z10,z11,z0,z104,z2,z5,z6]),(1,[z11,z0,z2,z3,z265,z5])],[(0,[z21,z11,z257,z0,z3,z5,z6]),(0,[z0,z1,z104,z2,z3,z5,z6]),(0,[z11,z0,z566,z2,z3,z5,z6]),(0,[z11,z257,z26,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z96]),(0,[z11,z0,z2,z3,z56,z5,z6]),(0,[z47,z11,z0,z104,z3,z5,z6])],[(0,[z37,z140,z0,z2,z3,z5,z6]),(0,[z207,z0,z1,z2,z3,z5,z6]),(0,[z189,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z567,z5,z6]),(0,[z11,z2,z3,z5,z6,z365,z101]),(0,[z11,z568,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z71,z5,z6]),(0,[z0,z569,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z570,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z571])],[(0,[z69,z11,z0,z2,z3,z5,z6]),(0,[z11,z572,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z437,z5,z6,z101])],[(0,[z86,z21,z0,z2,z3,z5,z6]),(0,[z21,z257,z0,z2,z3,z5,z6]),(0,[z19,z10,z11,z0,z2,z5,z6]),(0,[z11,z31,z0,z134,z2,z3,z6]),(1,[z11,z0,z2,z352,z5,z6]),(0,[z11,z0,z2,z112,z5,z6,z246])],[(0,[z0,z1,z2,z3,z5,z6,z73]),(0,[z0,z1,z2,z3,z5,z63,z6]),(0,[z11,z0,z2,z3,z87,z5,z6]),(0,[z43,z11,z0,z2,z3,z6,z246]),(0,[z11,z0,z2,z3,z5,z185,z6])]],
   [[(0,[z140,z0,z16,z2,z3,z5,z6]),(0,[z213,z21,z0,z2,z3,z5,z6]),(1,[z21,z257,z0,z3,z5,z6]),(0,[z21,z207,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z38,z6]),(0,[z150,z11,z0,z2,z3,z5,z63]),(0,[z11,z0,z2,z573,z3,z5,z6]),(0,[z11,z154,z0,z2,z98,z3,z5])],[(1,[z11,z30,z2,z87,z5,z6]),(0,[z11,z30,z0,z2,z90,z5,z6]),(0,[z11,z0,z49,z2,z41,z5,z6]),(0,[z47,z11,z0,z49,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z574])],[(0,[z11,z0,z2,z3,z5,z6,z575]),(0,[z11,z576,z0,z2,z3,z5,z6])],[(0,[z11,z0,z569,z2,z3,z5,z6]),(0,[z0,z1,z49,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z577]),(0,[z11,z26,z2,z3,z87,z5,z6]),(0,[z11,z30,z0,z104,z2,z5,z6]),(0,[z11,z154,z30,z0,z2,z5,z6])],[(0,[z578,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z579,z5,z6]),(0,[z427,z21,z0,z2,z3,z5,z6]),(0,[z86,z11,z0,z27,z3,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z60]),(0,[z11,z20,z0,z2,z3,z5,z6])],[(0,[z386,z11,z0,z2,z3,z5,z6]),(0,[z207,z11,z233,z2,z3,z5,z6]),(1,[z11,z0,z2,z3,z295,z6]),(0,[z11,z0,z26,z2,z163,z5,z6]),(0,[z10,z11,z0,z0,z2,z5,z6]),(0,[z11,z23,z0,z104,z2,z3,z5]),(0,[z11,z580,z0,z2,z3,z5,z6])],[(0,[z11,z581,z0,z2,z3,z5,z6]),(0,[z500,z11,z0,z2,z3,z5,z6]),(1,[z11,z30,z26,z2,z5,z6]),(0,[z11,z0,z2,z3,z139,z5,z6]),(0,[z195,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z582,z3,z5,z6])],[(0,[z21,z0,z2,z2,z3,z5,z6]),(0,[z182,z11,z0,z2,z3,z5,z341]),(0,[z11,z0,z2,z3,z583,z5,z6]),(0,[z11,z0,z584,z2,z3,z5,z6]),(0,[z391,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z585]),(0,[z11,z0,z2,z3,z4,z5,z6]),(0,[z11,z48,z0,z2,z3,z6,z192])]],
   [[(0,[z30,z0,z1,z2,z3,z5,z6]),(0,[z11,z586,z0,z2,z3,z5,z6]),(0,[z102,z11,z0,z2,z3,z138,z6]),(0,[z587,z11,z0,z2,z3,z5,z6]),(0,[z588,z11,z0,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z87,z5,z6]),(0,[z21,z0,z2,z3,z5,z185,z6]),(0,[z11,z0,z2,z173,z27,z3,z5]),(0,[z47,z11,z0,z2,z3,z5,z6])],[(0,[z589,z11,z0,z2,z3,z5,z6]),(0,[z177,z11,z0,z2,z27,z3,z5]),(0,[z11,z0,z26,z2,z590,z5,z6]),(0,[z11,z0,z2,z591,z3,z5,z6]),(0,[z592,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z593,z3,z5,z6]),(0,[z11,z0,z2,z3,z594,z5,z6]),(0,[z0,z2,z22,z356,z3,z5,z6]),(0,[z342,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z77,z3,z5,z6])],[(1,[z72,z0,z1,z3,z5,z6]),(0,[z11,z30,z0,z584,z2,z5,z6]),(0,[z331,z10,z11,z0,z2,z5,z6]),(0,[z11,z595,z0,z2,z3,z5,z6])],[(0,[z11,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z596,z2,z3,z5,z6]),(0,[z182,z0,z1,z2,z3,z5,z6]),(0,[z207,z11,z137,z2,z3,z5,z6]),(0,[z11,z154,z0,z2,z3,z5,z73]),(0,[z86,z11,z0,z26,z3,z5,z6]),(0,[z597,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z203,z16,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z144]),(0,[z0,z1,z2,z3,z5,z462,z6]),(0,[z11,z598,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z420,z3,z5,z6]),(0,[z412,z0,z2,z3,z5,z6,z101]),(1,[z11,z2,z3,z5,z6,z261])],[(1,[z70,z140,z2,z3,z5,z6]),(0,[z11,z140,z2,z28,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z599]),(0,[z11,z30,z0,z2,z5,z6,z60]),(0,[z11,z0,z2,z3,z600,z5,z6])],[(0,[z21,z13,z0,z2,z3,z5,z6]),(0,[z102,z0,z2,z36,z3,z5,z6]),(0,[z10,z11,z0,z2,z36,z5,z6]),(0,[z11,z30,z0,z0,z2,z5,z6]),(0,[z11,z548,z30,z0,z2,z5,z6]),(1,[z11,z0,z303,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z601])]],
   [[(0,[z69,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z447,z3,z5,z6]),(0,[z182,z11,z0,z2,z3,z5,z364]),(0,[z11,z0,z2,z3,z5,z602,z6]),(0,[z11,z0,z2,z175,z3,z5,z6]),(0,[z47,z11,z154,z0,z2,z3,z5])],[(0,[z21,z0,z2,z3,z4,z5,z6]),(0,[z7,z0,z2,z3,z138,z5,z6]),(1,[z11,z257,z26,z3,z5,z6]),(1,[z11,z0,z2,z5,z6,z370]),(1,[z11,z0,z3,z5,z6,z211])],[(0,[z10,z70,z11,z0,z2,z5,z6]),(0,[z305,z11,z0,z2,z3,z5,z6]),(0,[z10,z11,z103,z0,z2,z5,z6]),(0,[z11,z0,z3,z5,z6,z266,z46]),(1,[z0,z2,z3,z5,z6,z186]),(0,[z11,z0,z2,z603,z3,z5,z6])],[(0,[z102,z21,z0,z2,z3,z5,z6]),(0,[z10,z21,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z73]),(0,[z10,z11,z0,z2,z5,z63,z6]),(0,[z11,z0,z2,z3,z5,z6,z604]),(0,[z10,z11,z0,z2,z28,z5,z6]),(0,[z82,z11,z0,z2,z3,z5,z6]),(1,[z11,z13,z2,z3,z5,z236]),(0,[z11,z0,z2,z605,z3,z5,z6]),(0,[z11,z0,z2,z98,z3,z44,z5]),(0,[z11,z0,z606,z2,z3,z5,z6]),(1,[z465,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z607]),(0,[z19,z11,z26,z2,z3,z5,z6]),(0,[z529,z11,z0,z2,z3,z5,z6]),(0,[z81,z11,z0,z2,z3,z6,z144]),(0,[z608,z11,z0,z2,z3,z5,z6]),(0,[z563,z0,z2,z3,z5,z185,z6]),(0,[z11,z0,z2,z3,z5,z6,z84]),(0,[z11,z0,z2,z3,z609,z5,z6])],[(0,[z11,z0,z2,z3,z610,z5,z6]),(1,[z269,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z164]),(0,[z19,z11,z154,z0,z2,z3,z5]),(1,[z0,z2,z3,z5,z6,z270]),(0,[z11,z611,z0,z2,z3,z5,z6]),(0,[z11,z612,z0,z2,z3,z5,z6]),(0,[z613,z11,z0,z2,z3,z5,z6]),(0,[z614,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z615,z3,z5,z6])],[(0,[z21,z11,z0,z2,z3,z5,z6]),(0,[z86,z72,z11,z0,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z616]),(0,[z436,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z590,z5,z6]),(0,[z11,z0,z2,z507,z3,z5,z6])],[(0,[z11,z617,z0,z2,z3,z5,z6]),(0,[z188,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z40,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z284,z84])]],
   [[(0,[z11,z0,z2,z3,z5,z6,z618]),(0,[z619,z11,z0,z2,z3,z5,z6]),(0,[z257,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z100,z5,z6]),(0,[z11,z0,z2,z620,z3,z5,z6]),(0,[z11,z0,z2,z621,z3,z5,z6]),(0,[z11,z543,z0,z2,z3,z5,z6]),(0,[z81,z11,z2,z3,z5,z6,z144]),(0,[z11,z0,z431,z2,z5,z6,z144]),(0,[z11,z0,z2,z3,z5,z6,z101])],[(0,[z69,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z622,z5,z6]),(0,[z11,z623,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z36,z5,z6]),(0,[z150,z11,z0,z2,z3,z624,z6]),(1,[z133,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z625,z3,z5,z6])],[(0,[z328,z11,z0,z2,z3,z5,z6]),(0,[z150,z0,z2,z3,z5,z63,z6]),(0,[z10,z11,z0,z2,z5,z236,z6]),(0,[z11,z0,z2,z626,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z627]),(0,[z628,z11,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z143]),(0,[z48,z417,z0,z2,z3,z5,z6])],[(0,[z47,z0,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z629])],[(0,[z630,z11,z0,z2,z3,z5,z6]),(0,[z11,z48,z0,z2,z3,z38,z6]),(0,[z11,z30,z0,z2,z5,z6,z73]),(0,[z11,z30,z0,z2,z5,z63,z6]),(0,[z11,z30,z0,z2,z28,z5,z6]),(0,[z11,z0,z134,z3,z56,z5,z6]),(0,[z631,z11,z0,z2,z3,z5,z6])],[(0,[z7,z0,z16,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z6,z84]),(0,[z37,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z632]),(0,[z43,z11,z48,z0,z2,z3,z6]),(0,[z11,z2,z3,z5,z6,z159,z246]),(0,[z11,z58,z0,z134,z2,z3,z6]),(0,[z11,z0,z2,z3,z5,z633,z6])],[(0,[z366,z11,z0,z16,z2,z5,z6]),(0,[z11,z0,z1,z2,z3,z5,z6]),(0,[z10,z205,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z87,z5,z6,z370])]],
   [[(0,[z43,z21,z0,z2,z3,z5,z6]),(0,[z11,z634,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z38,z63,z6]),(0,[z11,z0,z635,z2,z3,z5,z6]),(0,[z11,z636,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z518,z5,z6]),(0,[z11,z0,z2,z356,z3,z5,z6]),(1,[z426,z0,z2,z3,z5,z6])],[(0,[z0,z16,z2,z3,z5,z6,z73]),(0,[z0,z1,z2,z3,z5,z6,z192]),(0,[z7,z11,z0,z2,z8,z5,z6]),(0,[z11,z0,z2,z3,z637,z5,z6]),(0,[z10,z11,z0,z2,z5,z6,z144]),(0,[z11,z0,z2,z3,z5,z6,z638]),(0,[z11,z59,z0,z2,z3,z41,z5]),(0,[z563,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z639,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z640]),(0,[z11,z0,z2,z3,z5,z6,z641]),(0,[z11,z0,z2,z642,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z6,z101]),(0,[z11,z0,z643,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z644]),(0,[z10,z11,z0,z2,z5,z6,z246]),(0,[z47,z11,z0,z2,z98,z3,z5])],[(0,[z11,z179,z0,z16,z2,z5,z6]),(0,[z11,z0,z2,z645,z3,z5,z6]),(0,[z7,z70,z0,z2,z3,z5,z6]),(0,[z646,z11,z0,z2,z3,z5,z6]),(0,[z31,z0,z1,z2,z3,z5,z6]),(1,[z11,z0,z3,z5,z6,z266]),(0,[z11,z13,z2,z3,z5,z236,z6])],[(1,[z248,z11,z0,z2,z3,z5]),(0,[z11,z0,z647,z2,z3,z5,z6]),(0,[z7,z21,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z648,z3,z5,z6]),(0,[z11,z0,z649,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z236,z6]),(0,[z11,z0,z2,z3,z66,z5,z6]),(1,[z10,z80,z0,z2,z5,z6]),(1,[z11,z0,z2,z507,z5,z6]),(0,[z11,z0,z650,z2,z3,z5,z6]),(0,[z47,z11,z0,z3,z5,z6,z101]),(1,[z0,z2,z3,z5,z6,z314]),(0,[z11,z0,z33,z2,z3,z5,z6])],[(0,[z47,z11,z30,z0,z2,z5,z6]),(0,[z81,z11,z0,z134,z2,z3,z6]),(0,[z88,z0,z2,z3,z41,z5,z6]),(0,[z651,z11,z0,z2,z3,z5,z6]),(0,[z43,z11,z0,z2,z90,z3,z6]),(0,[z511,z11,z0,z2,z3,z5,z6])],[(0,[z257,z0,z404,z2,z3,z5,z6]),(1,[z11,z30,z2,z66,z5,z6]),(1,[z11,z0,z560,z2,z3,z5]),(0,[z205,z11,z58,z0,z2,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z652]),(0,[z207,z0,z2,z36,z3,z5,z6]),(1,[z445,z0,z2,z3,z5,z6]),(0,[z213,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z653,z5,z6]),(0,[z43,z11,z0,z3,z5,z6,z246]),(0,[z11,z0,z2,z90,z3,z6,z84]),(1,[z11,z0,z2,z123,z3,z5])]],
   [[(0,[z207,z11,z0,z2,z8,z5,z6]),(0,[z11,z654,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z459,z6])],[(0,[z21,z0,z1,z2,z3,z5,z6]),(0,[z655,z11,z0,z2,z3,z5,z6]),(0,[z182,z0,z2,z3,z138,z5,z6]),(0,[z11,z0,z2,z656,z3,z5,z6]),(0,[z11,z0,z560,z2,z3,z5,z144]),(0,[z11,z23,z0,z49,z2,z5,z6])],[(0,[z70,z182,z0,z2,z3,z5,z6]),(0,[z21,z0,z134,z2,z3,z5,z6]),(1,[z189,z11,z0,z2,z5,z6]),(0,[z11,z30,z0,z451,z2,z5,z6]),(0,[z19,z11,z30,z0,z2,z5,z6]),(0,[z11,z154,z13,z0,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z6,z83])],[(0,[z11,z0,z2,z3,z657,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z144]),(0,[z11,z0,z2,z658,z3,z5,z6]),(1,[z47,z11,z0,z3,z5,z101]),(0,[z11,z154,z23,z0,z2,z3,z5])],[(0,[z11,z0,z659,z2,z3,z5,z6]),(0,[z0,z2,z36,z3,z8,z5,z6]),(0,[z419,z11,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z246]),(0,[z11,z0,z2,z98,z4,z5,z6])],[(0,[z69,z0,z2,z3,z138,z5,z6]),(0,[z11,z660,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z217,z27,z5,z6]),(0,[z11,z0,z404,z2,z3,z5,z6]),(0,[z11,z58,z48,z0,z2,z3,z6]),(0,[z11,z0,z2,z3,z44,z5,z6])],[(0,[z21,z0,z2,z3,z66,z5,z6]),(0,[z102,z182,z0,z2,z3,z5,z6]),(0,[z10,z182,z11,z0,z2,z5,z6]),(0,[z661,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z662]),(0,[z11,z0,z2,z90,z3,z91,z6])],[(0,[z663,z11,z0,z2,z3,z5,z6]),(0,[z10,z11,z257,z0,z2,z5,z6]),(0,[z81,z269,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z87,z5,z6,z144]),(0,[z11,z0,z2,z3,z664,z5,z6])]],
   [[(0,[z47,z11,z257,z0,z3,z5,z6]),(0,[z342,z11,z2,z3,z5,z6,z246]),(0,[z11,z0,z2,z3,z5,z6,z665]),(0,[z666,z11,z0,z2,z3,z5,z6]),(0,[z667,z11,z0,z2,z3,z5,z6])],[(0,[z21,z0,z26,z2,z3,z5,z6]),(0,[z37,z0,z1,z2,z3,z5,z6]),(0,[z182,z11,z0,z2,z3,z138,z6]),(1,[z11,z0,z2,z163,z5,z6]),(0,[z11,z0,z2,z411,z3,z5,z6]),(0,[z11,z0,z104,z2,z3,z44,z5])],[(0,[z11,z0,z668,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z669]),(0,[z11,z0,z2,z3,z5,z6,z670]),(0,[z671,z11,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z314,z101])],[(0,[z69,z11,z140,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z672,z5,z6]),(1,[z86,z11,z27,z3,z5,z6]),(0,[z11,z0,z2,z673,z3,z5,z6])],[(1,[z11,z0,z596,z3,z5,z6]),(0,[z0,z2,z36,z3,z5,z63,z6]),(0,[z81,z11,z48,z0,z2,z3,z6]),(0,[z19,z11,z13,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z415,z6,z46]),(0,[z11,z0,z22,z3,z41,z5,z6]),(0,[z11,z0,z2,z3,z674,z5,z6]),(1,[z285,z0,z2,z3,z5,z6]),(0,[z11,z310,z0,z2,z3,z5,z6])],[(0,[z10,z11,z0,z2,z5,z6,z46]),(0,[z196,z11,z0,z3,z5,z6,z46])],[(0,[z182,z0,z16,z2,z3,z5,z6]),(0,[z81,z21,z0,z2,z3,z5,z6]),(1,[z11,z0,z2,z590,z5,z6]),(0,[z11,z0,z22,z3,z56,z5,z6]),(0,[z11,z0,z134,z2,z3,z56,z6])],[(1,[z11,z179,z0,z2,z5,z6]),(0,[z70,z150,z0,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z44,z5,z6]),(0,[z11,z0,z2,z675,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z38,z6]),(0,[z11,z0,z2,z3,z5,z364,z6]),(0,[z11,z0,z49,z3,z41,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z676])]],
   [[(0,[z216,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z677,z6]),(1,[z10,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z518,z5,z236,z6]),(0,[z11,z0,z2,z3,z5,z6,z159]),(0,[z11,z0,z2,z90,z3,z5,z6]),(0,[z678,z11,z0,z2,z3,z5,z6])],[(0,[z11,z30,z257,z0,z2,z5,z6])],[(0,[z69,z0,z16,z2,z3,z5,z6]),(0,[z102,z10,z11,z0,z2,z5,z6]),(0,[z679,z11,z0,z2,z3,z5,z6]),(0,[z37,z11,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z5,z6,z680]),(0,[z11,z681,z0,z2,z3,z5,z6]),(1,[z82,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z682,z5,z6]),(0,[z11,z31,z0,z2,z3,z44,z6]),(0,[z11,z0,z2,z3,z5,z6,z284])],[(0,[z11,z0,z2,z3,z5,z683,z6]),(0,[z70,z0,z2,z3,z5,z6,z73]),(0,[z0,z1,z2,z3,z56,z5,z6]),(0,[z102,z150,z0,z2,z3,z5,z6]),(0,[z10,z150,z11,z0,z2,z5,z6]),(0,[z11,z154,z0,z104,z2,z3,z5]),(0,[z11,z684,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z138,z5,z6]),(0,[z11,z30,z0,z2,z425,z5,z6]),(0,[z11,z0,z2,z685,z3,z5,z6]),(0,[z11,z0,z2,z3,z686,z5,z6]),(0,[z11,z0,z2,z91,z5,z6,z84]),(0,[z11,z310,z2,z3,z5,z6,z60]),(0,[z426,z11,z0,z2,z3,z5,z6])],[(0,[z11,z257,z0,z27,z3,z5,z6]),(0,[z11,z0,z2,z687,z3,z5,z6]),(1,[z11,z0,z222,z2,z3,z6])],[(0,[z21,z11,z0,z149,z3,z5,z6]),(0,[z11,z0,z2,z3,z624,z5,z6]),(0,[z11,z688,z0,z2,z3,z5,z6]),(0,[z47,z11,z0,z2,z3,z5,z185])],[(0,[z102,z0,z2,z3,z5,z6,z73]),(0,[z11,z689,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z6,z46]),(0,[z11,z0,z2,z690,z3,z5,z6]),(1,[z11,z2,z420,z3,z5,z6])]],
   [[(0,[z11,z0,z596,z16,z3,z5,z6]),(0,[z531,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z87,z5,z6]),(0,[z0,z1,z2,z3,z5,z185,z6]),(0,[z11,z691,z0,z2,z3,z5,z6]),(0,[z10,z11,z31,z0,z2,z5,z6]),(0,[z11,z0,z2,z22,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z692,z6]),(0,[z11,z693,z0,z2,z3,z5,z6]),(0,[z694,z11,z0,z2,z3,z5,z6])],[(0,[z21,z0,z2,z675,z3,z5,z6]),(0,[z150,z11,z30,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z27,z5,z6]),(1,[z81,z11,z30,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z270,z46]),(0,[z11,z0,z2,z3,z695,z5,z6])],[(0,[z11,z0,z2,z3,z5,z696,z6]),(0,[z21,z0,z2,z90,z3,z5,z6]),(0,[z154,z0,z1,z2,z3,z5,z6]),(0,[z11,z697,z0,z2,z3,z5,z6]),(0,[z11,z0,z698,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z6,z699]),(0,[z0,z1,z2,z3,z5,z6,z575]),(0,[z11,z172,z0,z2,z3,z5,z6]),(0,[z37,z11,z0,z2,z3,z5,z73]),(0,[z11,z26,z2,z3,z5,z236,z6]),(1,[z10,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z49,z2,z5,z6]),(0,[z11,z0,z700,z2,z3,z5,z6]),(0,[z11,z701,z0,z2,z3,z5,z6])],[(1,[z21,z0,z149,z3,z5,z6]),(0,[z9,z11,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z175,z3,z5,z246])],[(0,[z11,z702,z0,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z138,z5,z6]),(0,[z11,z0,z2,z703,z3,z5,z6]),(0,[z11,z0,z2,z3,z704,z5,z6]),(0,[z11,z705,z0,z2,z3,z5,z6])],[(1,[z11,z0,z2,z3,z624,z6]),(0,[z43,z10,z11,z0,z2,z5,z6]),(0,[z11,z0,z706,z2,z3,z5,z6]),(0,[z11,z0,z3,z56,z5,z6,z246]),(1,[z417,z0,z2,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z465,z0,z2,z3,z5,z341]),(0,[z86,z65,z27,z3,z5,z6]),(0,[z11,z0,z2,z3,z707,z5]),(0,[z11,z0,z2,z708,z5,z6])],[(0,[z85,z460,z2,z3,z5,z6]),(0,[z21,z2,z3,z5,z6,z365]),(0,[z11,z709,z0,z2,z3,z5]),(0,[z202,z0,z1,z3,z5,z6]),(0,[z86,z11,z30,z5,z185,z6]),(0,[z11,z0,z2,z3,z5,z710]),(0,[z11,z0,z2,z5,z6,z711])],[(0,[z69,z116,z2,z3,z5,z6]),(0,[z0,z1,z2,z77,z5,z6]),(0,[z11,z30,z2,z505,z5,z6]),(0,[z11,z0,z2,z712,z3,z6]),(0,[z342,z2,z3,z5,z6,z219]),(0,[z11,z15,z2,z91,z5,z6])],[(0,[z248,z11,z0,z2,z3,z5]),(0,[z86,z21,z257,z3,z5,z6]),(0,[z430,z21,z0,z3,z5,z6]),(0,[z189,z0,z2,z65,z5,z6]),(0,[z11,z0,z2,z3,z713,z6])],[(0,[z70,z598,z2,z3,z5,z6]),(0,[z21,z0,z431,z2,z5,z6]),(0,[z11,z714,z0,z2,z5,z6]),(0,[z11,z218,z0,z22,z3,z6]),(0,[z11,z0,z2,z715,z5,z6]),(1,[z11,z0,z2,z5,z711]),(0,[z11,z23,z2,z5,z153,z60]),(0,[z11,z3,z5,z6,z211,z153])],[(0,[z21,z0,z2,z437,z5,z6]),(0,[z30,z1,z2,z5,z236,z6]),(0,[z37,z0,z2,z3,z5,z73]),(0,[z231,z11,z30,z0,z5,z6])],[(0,[z10,z11,z0,z2,z5,z105]),(1,[z11,z59,z0,z49,z5]),(0,[z716,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z5,z6,z717]),(0,[z11,z2,z3,z5,z6,z718]),(0,[z11,z59,z30,z0,z2,z5]),(0,[z11,z0,z2,z5,z6,z719])],[(0,[z720,z11,z0,z2,z5,z6]),(0,[z172,z569,z2,z3,z5,z6]),(0,[z0,z721,z2,z3,z5,z6]),(0,[z11,z58,z0,z2,z600,z6]),(0,[z11,z0,z2,z722,z5,z6]),(1,[z11,z23,z0,z215,z5]),(0,[z11,z0,z61,z3,z6,z211])],[(0,[z81,z11,z30,z2,z139,z6]),(0,[z0,z2,z723,z3,z5,z6]),(0,[z342,z511,z2,z3,z5,z6])],[(0,[z11,z0,z724,z3,z5,z6]),(0,[z10,z11,z0,z2,z123,z5]),(0,[z47,z11,z0,z3,z5,z101])],[(0,[z9,z257,z0,z3,z5,z6]),(0,[z11,z0,z2,z3,z725,z6]),(0,[z10,z11,z165,z2,z5,z6]),(0,[z11,z0,z2,z3,z726,z6]),(0,[z727,z0,z2,z3,z5,z6]),(0,[z210,z0,z33,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z728]),(0,[z154,z417,z0,z2,z3,z5])],[(0,[z23,z0,z1,z2,z5,z60]),(0,[z0,z2,z729,z3,z5,z6]),(0,[z20,z30,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z239,z6])],[(0,[z419,z177,z11,z0,z2,z3]),(0,[z10,z11,z0,z2,z252,z5]),(0,[z196,z19,z11,z3,z5,z6]),(0,[z11,z0,z33,z3,z5,z105])],[(0,[z195,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z730,z5,z6]),(0,[z10,z21,z0,z2,z5,z6]),(0,[z11,z554,z30,z2,z5,z6]),(0,[z196,z11,z0,z3,z5,z6]),(0,[z88,z30,z0,z2,z5,z6])],[(0,[z102,z140,z30,z2,z5,z6]),(0,[z731,z0,z1,z2,z5,z6]),(0,[z11,z732,z2,z3,z5,z6]),(0,[z11,z0,z733,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z734]),(0,[z11,z0,z2,z3,z5,z735]),(0,[z43,z11,z0,z3,z6,z736]),(0,[z465,z154,z48,z0,z2,z3])]],
   [[(0,[z19,z11,z2,z163,z5,z6]),(0,[z737,z30,z0,z2,z5,z6]),(0,[z11,z30,z0,z560,z2,z5]),(0,[z11,z31,z2,z507,z87,z6]),(0,[z0,z2,z738,z3,z5,z6])],[(0,[z248,z11,z2,z28,z3,z5]),(0,[z0,z739,z2,z3,z5,z6])],[],[(0,[z248,z422,z11,z0,z3,z5]),(0,[z740,z0,z2,z3,z5,z6]),(0,[z302,z11,z30,z2,z5,z6]),(0,[z741,z11,z0,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z742])],[(0,[z210,z0,z2,z3,z5,z6]),(0,[z86,z419,z11,z2,z3,z6]),(0,[z81,z11,z2,z3,z6,z743]),(0,[z412,z0,z2,z77,z5,z6]),(0,[z11,z744,z0,z2,z5,z6]),(0,[z11,z2,z745,z3,z5,z6])],[(0,[z11,z0,z2,z590,z5,z6]),(0,[z746,z0,z2,z3,z5,z6]),(0,[z0,z2,z747,z3,z5,z6])],[(0,[z150,z0,z2,z3,z5,z683]),(0,[z21,z30,z257,z0,z5,z6]),(0,[z11,z30,z0,z2,z748,z5]),(0,[z43,z11,z0,z289,z3,z6]),(0,[z231,z81,z11,z0,z3,z6]),(0,[z11,z0,z749,z3,z5,z6])],[(0,[z86,z19,z21,z3,z5,z6]),(0,[z465,z0,z2,z3,z5,z73]),(0,[z196,z0,z3,z5,z6,z270]),(0,[z342,z11,z2,z175,z3,z5]),(0,[z750,z0,z2,z3,z5,z6])],[(0,[z11,z30,z2,z214,z5,z6]),(0,[z86,z21,z30,z0,z5,z6]),(0,[z10,z751,z0,z2,z5,z6]),(0,[z11,z2,z752,z5,z6,z159])],[(0,[z311,z11,z0,z596,z3,z6]),(0,[z11,z0,z2,z753,z3,z5]),(0,[z182,z0,z2,z3,z138,z341]),(0,[z754,z11,z0,z2,z3,z6]),(0,[z86,z189,z11,z27,z5,z6]),(0,[z0,z2,z755,z3,z5,z6])],[(0,[z11,z0,z2,z3,z38,z364]),(0,[z756,z11,z30,z0,z5,z6]),(0,[z11,z0,z2,z5,z6,z757]),(0,[z758,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z759,z5,z6]),(0,[z11,z0,z2,z760,z5,z6]),(0,[z21,z0,z2,z3,z265,z5]),(0,[z11,z0,z2,z3,z5,z761])],[(0,[z11,z0,z2,z762,z3,z6]),(0,[z0,z1,z2,z175,z3,z5]),(0,[z11,z0,z2,z3,z5,z763]),(0,[z81,z2,z3,z6,z143,z144])],[(0,[z764,z16,z2,z3,z5,z6]),(0,[z248,z0,z1,z2,z3,z5]),(0,[z11,z765,z2,z3,z5,z6]),(0,[z11,z31,z0,z2,z3,z364]),(0,[z11,z0,z766,z2,z5,z6])],[(0,[z11,z2,z420,z3,z5,z6]),(0,[z30,z0,z2,z5,z89,z6]),(0,[z11,z0,z560,z3,z5,z164]),(0,[z0,z2,z767,z3,z5,z6]),(0,[z11,z2,z768,z3,z5,z6])],[(0,[z11,z0,z769,z2,z3,z6]),(0,[z11,z0,z2,z770,z5,z6]),(0,[z19,z11,z30,z2,z5,z459]),(0,[z43,z11,z0,z3,z6,z676])]],
   [[(0,[z21,z0,z2,z352,z5,z6]),(0,[z0,z2,z3,z5,z771,z6]),(0,[z0,z2,z3,z772,z5,z6]),(0,[z86,z11,z733,z3,z5,z6]),(0,[z81,z11,z30,z2,z5,z6]),(0,[z11,z30,z2,z5,z236,z6]),(0,[z19,z11,z2,z3,z5,z574]),(0,[z11,z773,z2,z3,z5,z6])],[(0,[z516,z21,z0,z3,z5,z6]),(0,[z37,z30,z0,z2,z5,z73]),(0,[z9,z0,z2,z120,z3,z6]),(0,[z11,z2,z3,z87,z6,z212]),(0,[z10,z103,z0,z2,z5,z6]),(0,[z11,z0,z2,z774,z3,z6])],[(0,[z11,z0,z775,z2,z5,z6]),(0,[z776,z0,z2,z3,z5,z6]),(0,[z45,z0,z2,z3,z44,z6])],[(0,[z21,z30,z2,z87,z5,z6]),(0,[z21,z0,z149,z3,z5,z6]),(0,[z207,z0,z2,z675,z5,z6]),(0,[z0,z1,z2,z163,z5,z6]),(0,[z419,z11,z0,z2,z217,z6]),(0,[z777,z0,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z5,z60]),(0,[z778,z0,z2,z3,z5,z6])],[(0,[z69,z179,z16,z2,z5,z6]),(0,[z30,z16,z2,z36,z5,z6]),(0,[z11,z0,z779,z3,z5,z6]),(0,[z516,z11,z30,z2,z5,z6]),(0,[z47,z0,z1,z3,z5,z101]),(0,[z780,z0,z2,z3,z5,z6]),(0,[z30,z0,z2,z411,z5,z6]),(0,[z10,z11,z218,z0,z2,z6]),(0,[z781,z11,z0,z3,z5,z6]),(0,[z285,z2,z3,z5,z6,z153]),(0,[z11,z0,z782,z2,z5,z6])],[(0,[z11,z30,z0,z5,z6,z266])],[(0,[z182,z30,z16,z2,z5,z6]),(0,[z95,z0,z2,z675,z5,z6]),(0,[z11,z30,z2,z5,z255,z6]),(0,[z11,z154,z119,z0,z2,z3]),(0,[z11,z0,z2,z783,z5,z6]),(0,[z10,z784,z0,z2,z5,z6])],[(0,[z422,z0,z36,z3,z5,z6]),(0,[z86,z11,z460,z3,z5,z6]),(0,[z21,z0,z2,z3,z295,z6]),(0,[z81,z30,z1,z2,z5,z6]),(0,[z0,z1,z3,z5,z6,z498]),(0,[z11,z2,z785,z3,z5,z6])],[(0,[z0,z1,z104,z3,z5,z185]),(0,[z0,z2,z226,z8,z5,z6]),(0,[z7,z0,z2,z772,z5,z6]),(0,[z177,z11,z257,z0,z3,z5]),(0,[z786,z0,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z787]),(0,[z11,z0,z33,z3,z5,z6]),(0,[z218,z0,z2,z411,z3,z6])],[(0,[z248,z10,z11,z0,z2,z5]),(0,[z11,z30,z2,z5,z18,z6]),(0,[z11,z26,z3,z5,z6,z669])],[(0,[z11,z0,z2,z3,z5,z788]),(0,[z287,z1,z2,z3,z5,z6]),(0,[z426,z0,z2,z3,z295,z6]),(0,[z0,z2,z3,z5,z6,z789]),(0,[z47,z11,z0,z77,z3,z5]),(0,[z790,z0,z2,z3,z5,z6]),(0,[z154,z45,z48,z0,z2,z3])],[(0,[z0,z791,z2,z3,z5,z6]),(0,[z86,z353,z0,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z792]),(0,[z328,z0,z2,z3,z5,z291]),(0,[z11,z0,z2,z3,z5,z793]),(0,[z794,z0,z2,z3,z5,z6]),(0,[z795,z0,z2,z3,z5,z6])],[(0,[z11,z796,z0,z2,z5,z6]),(0,[z11,z30,z2,z283,z5,z6]),(0,[z797,z0,z2,z3,z5,z6]),(0,[z47,z11,z0,z3,z5,z228])],[(0,[z0,z111,z1,z2,z3,z6]),(0,[z422,z366,z11,z0,z5,z6]),(0,[z798,z11,z0,z2,z5,z6])]],
   [[(0,[z342,z1,z2,z3,z5,z6]),(0,[z10,z11,z2,z28,z5,z6]),(0,[z210,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z799,z6]),(0,[z325,z11,z0,z2,z3,z44])],[(0,[z11,z2,z87,z5,z6,z800]),(0,[z11,z30,z13,z2,z5,z236]),(0,[z10,z11,z0,z2,z61,z6]),(0,[z20,z154,z0,z2,z3,z5])],[(0,[z11,z0,z2,z3,z5,z6]),(0,[z248,z21,z0,z2,z3,z5]),(0,[z10,z422,z11,z0,z5,z6]),(0,[z11,z30,z0,z2,z5,z105]),(0,[z10,z0,z2,z5,z6,z270]),(0,[z11,z0,z2,z98,z536,z5])],[(0,[z21,z0,z3,z5,z6,z211]),(0,[z11,z0,z3,z5,z185,z307]),(0,[z11,z0,z2,z5,z6,z801]),(0,[z11,z0,z2,z802,z3,z5]),(0,[z11,z2,z3,z87,z6,z743])],[(0,[z0,z2,z3,z5,z803,z6]),(0,[z21,z0,z635,z3,z5,z6]),(0,[z21,z0,z414,z3,z5,z6]),(0,[z0,z1,z2,z804,z3,z5]),(0,[z0,z1,z2,z239,z3,z6]),(0,[z11,z30,z382,z2,z5,z6]),(0,[z11,z30,z2,z299,z5,z6]),(0,[z805,z11,z0,z2,z5,z6])],[(0,[z11,z30,z460,z2,z5,z6]),(0,[z88,z0,z2,z3,z5,z6]),(0,[z806,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z807]),(0,[z81,z11,z30,z2,z87,z6]),(0,[z269,z48,z0,z2,z3,z6]),(0,[z465,z13,z0,z2,z3,z5]),(0,[z11,z0,z2,z808,z3,z5]),(0,[z11,z0,z2,z3,z809,z6])],[(0,[z0,z810,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z123,z5]),(0,[z11,z23,z0,z2,z5,z228]),(0,[z11,z58,z0,z6,z284,z84])],[(0,[z184,z0,z2,z3,z5,z6]),(0,[z426,z0,z2,z3,z138,z6]),(0,[z737,z0,z2,z3,z5,z6]),(0,[z80,z103,z0,z2,z5,z6]),(0,[z88,z218,z0,z2,z3,z6]),(0,[z43,z11,z0,z112,z6,z246]),(0,[z11,z2,z112,z5,z6,z159])],[(0,[z86,z21,z94,z3,z5,z6]),(0,[z0,z2,z36,z772,z5,z6]),(0,[z11,z30,z0,z222,z2,z6]),(0,[z43,z11,z0,z377,z3,z6]),(0,[z11,z2,z3,z5,z6,z811])],[(0,[z140,z30,z2,z5,z63,z6]),(0,[z21,z0,z2,z3,z812,z6]),(0,[z47,z21,z0,z3,z5,z101]),(0,[z37,z0,z2,z3,z5,z372]),(0,[z11,z0,z2,z813,z5,z6]),(0,[z439,z0,z2,z226,z5,z6]),(0,[z0,z1,z2,z3,z624,z6]),(0,[z11,z2,z814,z3,z5,z6]),(0,[z11,z815,z2,z3,z5,z6]),(0,[z11,z0,z2,z453,z175,z5])],[(0,[z86,z21,z3,z5,z236,z6]),(0,[z11,z2,z28,z590,z5,z6]),(0,[z816,z0,z2,z3,z5,z6]),(0,[z19,z11,z534,z2,z3,z5]),(0,[z287,z11,z2,z297,z3,z6])],[(0,[z286,z0,z2,z3,z38,z6]),(0,[z11,z0,z2,z3,z817,z6]),(0,[z11,z818,z2,z3,z5,z6]),(0,[z132,z11,z30,z2,z5,z6]),(0,[z210,z0,z2,z3,z5,z105]),(0,[z0,z2,z819,z3,z5,z6])],[(0,[z10,z0,z1,z2,z5,z6]),(0,[z11,z0,z820,z3,z5,z6]),(0,[z11,z0,z2,z821,z3,z5]),(0,[z11,z0,z2,z3,z822,z6]),(0,[z11,z0,z823,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z824]),(0,[z11,z0,z2,z3,z6,z825])],[(0,[z0,z1,z2,z3,z44,z192]),(0,[z30,z0,z2,z65,z5,z6]),(0,[z419,z11,z26,z2,z3,z6]),(0,[z11,z30,z0,z2,z297,z6]),(0,[z11,z0,z2,z3,z748,z5]),(0,[z11,z826,z2,z3,z5,z6]),(0,[z827,z0,z2,z3,z5,z6])],[(0,[z0,z828,z2,z3,z5,z6]),(0,[z189,z11,z0,z2,z173,z5]),(0,[z19,z11,z30,z2,z5,z236]),(0,[z11,z0,z829,z3,z5,z6]),(0,[z154,z48,z417,z0,z2,z3])],[(0,[z311,z11,z30,z2,z3,z6]),(0,[z0,z1,z2,z120,z3,z6]),(0,[z0,z1,z3,z5,z6,z284]),(0,[z0,z2,z830,z3,z5,z6]),(0,[z11,z30,z2,z420,z5,z6])]],
   [[(0,[z831,z0,z2,z3,z5,z6])],[(0,[z11,z30,z374,z2,z5,z6]),(0,[z10,z11,z0,z5,z6,z164]),(0,[z10,z0,z2,z5,z6,z314]),(0,[z11,z0,z2,z703,z3,z44])],[(0,[z248,z0,z2,z36,z3,z5]),(0,[z21,z0,z2,z518,z5,z6]),(0,[z11,z30,z2,z126,z5,z6]),(0,[z10,z11,z0,z2,z265,z5]),(0,[z205,z11,z59,z0,z2,z5]),(0,[z11,z832,z0,z2,z5,z6]),(0,[z0,z833,z2,z3,z5,z6])],[(0,[z11,z0,z2,z834,z3,z5]),(0,[z11,z2,z3,z5,z742,z46])],[(0,[z11,z30,z2,z344,z5,z6]),(0,[z0,z1,z2,z297,z3,z6])],[(0,[z81,z1,z2,z3,z6,z144]),(0,[z86,z11,z30,z26,z5,z6]),(0,[z835,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z836,z3,z6]),(0,[z21,z0,z2,z507,z5,z6]),(0,[z11,z0,z837,z2,z3,z5]),(0,[z0,z2,z356,z3,z5,z6]),(0,[z137,z1,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z838]),(0,[z231,z81,z11,z3,z5,z6]),(0,[z839,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z840]),(0,[z0,z2,z3,z5,z841,z6]),(0,[z0,z2,z297,z3,z6,z314])],[(0,[z248,z366,z11,z0,z2,z5]),(0,[z842,z30,z0,z2,z5,z6]),(0,[z11,z30,z373,z2,z5,z6]),(0,[z196,z11,z0,z303,z5,z6])],[(0,[z21,z30,z2,z66,z5,z6]),(0,[z21,z0,z560,z2,z3,z5]),(0,[z147,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z843,z6]),(0,[z11,z2,z3,z5,z6,z742]),(0,[z11,z0,z2,z844,z5,z6])],[(0,[z21,z0,z2,z123,z3,z5]),(0,[z11,z30,z324,z2,z5,z6]),(0,[z81,z82,z2,z3,z6,z144]),(0,[z19,z2,z3,z5,z270,z46]),(0,[z511,z0,z2,z112,z5,z6]),(0,[z11,z0,z2,z3,z44,z633]),(0,[z845,z0,z2,z3,z5,z6])],[(1,[z311,z11,z30,z2,z6]),(0,[z72,z0,z404,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z164]),(0,[z353,z257,z0,z3,z5,z6]),(0,[z19,z195,z30,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z846]),(0,[z11,z23,z0,z2,z5,z68])],[(0,[z11,z30,z2,z362,z5,z6]),(0,[z11,z0,z847,z2,z3,z5]),(0,[z1,z2,z3,z5,z6,z261]),(0,[z11,z0,z2,z3,z624,z73]),(0,[z11,z0,z2,z848,z5,z6]),(0,[z849,z0,z2,z3,z5,z6]),(0,[z850,z0,z2,z3,z5,z6]),(0,[z285,z0,z3,z5,z6,z211]),(0,[z11,z310,z2,z4,z5,z6]),(0,[z11,z851,z0,z2,z3,z5])],[(0,[z852,z0,z2,z3,z5,z6]),(0,[z81,z182,z11,z30,z2,z6]),(0,[z11,z30,z2,z5,z6,z368]),(0,[z853,z0,z2,z3,z5,z6])],[(0,[z11,z13,z292,z2,z3,z5]),(0,[z47,z11,z0,z3,z5,z322]),(0,[z86,z419,z11,z27,z3,z6]),(0,[z11,z30,z2,z854,z5,z6]),(0,[z10,z11,z2,z5,z6,z261]),(0,[z10,z11,z2,z5,z6,z493]),(0,[z855,z11,z0,z2,z5,z6]),(0,[z11,z0,z2,z856,z3,z6]),(0,[z857,z11,z0,z2,z5,z6])],[(0,[z11,z30,z0,z2,z5,z6]),(0,[z366,z11,z0,z111,z2,z6]),(0,[z0,z2,z858,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z859]),(0,[z10,z11,z0,z2,z295,z6])],[(0,[z422,z11,z30,z16,z5,z6]),(0,[z81,z21,z30,z2,z5,z6]),(0,[z86,z11,z173,z27,z3,z5])]],
   [[(0,[z0,z1,z2,z860,z5,z6]),(0,[z11,z0,z2,z861,z5,z6]),(0,[z30,z0,z2,z5,z6,z186]),(0,[z0,z3,z5,z6,z266,z862]),(0,[z863,z0,z2,z3,z5,z6])],[(0,[z140,z2,z3,z5,z6,z346]),(0,[z11,z0,z2,z3,z864,z6]),(0,[z150,z30,z0,z2,z5,z63]),(0,[z11,z865,z0,z2,z3,z5]),(0,[z412,z0,z2,z3,z50,z6]),(0,[z11,z0,z104,z131,z3,z5]),(0,[z0,z2,z3,z5,z6,z866])],[(0,[z11,z0,z596,z203,z3,z5]),(0,[z10,z11,z137,z2,z5,z6]),(0,[z11,z0,z2,z173,z3,z5]),(0,[z11,z2,z77,z5,z6,z365]),(0,[z0,z215,z3,z5,z6,z191])],[(0,[z69,z422,z16,z3,z5,z6]),(0,[z0,z404,z2,z3,z5,z6]),(0,[z422,z11,z30,z3,z5,z6]),(0,[z223,z0,z2,z3,z312,z6]),(0,[z21,z0,z2,z163,z5,z6]),(0,[z21,z0,z491,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z341]),(0,[z0,z2,z867,z3,z5,z6]),(0,[z184,z30,z0,z2,z5,z6]),(0,[z0,z3,z5,z6,z284,z83]),(0,[z0,z2,z3,z5,z105,z83])],[(0,[z11,z140,z30,z2,z5,z6]),(0,[z21,z0,z649,z3,z5,z6])],[(0,[z11,z0,z2,z868,z5,z6]),(0,[z10,z182,z0,z2,z138,z6]),(0,[z11,z0,z2,z3,z6,z743])],[(0,[z21,z0,z596,z3,z5,z6]),(0,[z21,z172,z0,z3,z5,z6]),(0,[z11,z13,z2,z5,z236,z271]),(0,[z412,z0,z2,z297,z3,z6])],[(0,[z11,z0,z2,z415,z352,z6]),(0,[z47,z11,z0,z437,z5,z101])],[(0,[z0,z869,z2,z3,z5,z6]),(0,[z10,z11,z147,z2,z5,z6]),(0,[z10,z11,z59,z0,z2,z5]),(0,[z11,z870,z0,z2,z3,z5]),(0,[z871,z11,z0,z2,z5,z6]),(0,[z47,z11,z0,z2,z3,z50])],[(0,[z21,z179,z0,z2,z5,z6]),(0,[z21,z660,z0,z3,z5,z6]),(0,[z189,z11,z0,z2,z120,z6]),(0,[z872,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z743]),(0,[z11,z0,z222,z2,z352,z6]),(0,[z11,z0,z2,z3,z5,z105])],[(0,[z0,z2,z3,z5,z462,z73]),(0,[z182,z0,z2,z3,z142,z6]),(0,[z11,z0,z2,z217,z5,z6]),(0,[z11,z0,z2,z873,z5,z6]),(0,[z10,z874,z0,z2,z5,z6])],[(0,[z11,z0,z2,z3,z875,z6]),(0,[z10,z11,z611,z2,z5,z6]),(0,[z81,z188,z0,z2,z3,z6]),(0,[z876,z0,z2,z3,z5,z6]),(0,[z0,z49,z411,z41,z5,z6])],[(0,[z0,z1,z2,z877,z3,z6]),(0,[z102,z0,z2,z3,z295,z6]),(0,[z11,z878,z0,z2,z3,z5])],[(0,[z193,z30,z16,z2,z5,z6]),(0,[z11,z879,z0,z2,z5,z6]),(0,[z11,z0,z2,z880,z3,z6]),(0,[z881,z0,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z171,z6]),(0,[z11,z882,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z883,z5])],[(0,[z11,z30,z647,z2,z5,z6]),(0,[z10,z21,z2,z28,z5,z6]),(0,[z21,z0,z222,z2,z3,z6]),(0,[z884,z0,z2,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z5,z6,z885]),(0,[z886,z0,z2,z3,z5,z6]),(0,[z0,z2,z887,z3,z5,z6])],[(0,[z21,z888,z2,z3,z5,z6]),(0,[z0,z560,z1,z2,z3,z5]),(0,[z10,z11,z617,z2,z5,z6]),(0,[z150,z0,z2,z3,z5,z494]),(0,[z10,z9,z0,z2,z5,z6]),(0,[z558,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z3,z889,z5]),(0,[z11,z147,z2,z239,z3,z6])],[(0,[z140,z30,z16,z2,z5,z6]),(0,[z11,z0,z890,z2,z3,z6]),(0,[z891,z30,z0,z2,z5,z6]),(0,[z59,z0,z2,z411,z3,z5]),(0,[z0,z2,z437,z5,z6,z314])],[(0,[z141,z21,z0,z3,z5,z6]),(0,[z10,z0,z2,z356,z5,z6]),(0,[z0,z2,z3,z892,z5,z6]),(0,[z11,z0,z2,z893,z5,z6])],[(0,[z0,z2,z894,z3,z5,z6])],[(0,[z11,z30,z0,z2,z5,z364]),(0,[z391,z11,z0,z2,z5,z57]),(0,[z10,z511,z0,z2,z5,z6]),(0,[z805,z342,z11,z2,z5,z6])],[(0,[z311,z11,z30,z0,z2,z6]),(0,[z11,z0,z2,z895,z5,z6]),(0,[z11,z0,z225,z5,z6,z164])],[(0,[z248,z11,z30,z16,z2,z5]),(0,[z11,z0,z2,z896,z3,z6])],[(0,[z11,z58,z0,z2,z6,z627]),(0,[z11,z218,z2,z420,z3,z6]),(0,[z11,z0,z2,z897,z5,z6]),(0,[z11,z0,z2,z898,z5,z6])],[(0,[z21,z0,z2,z3,z624,z6]),(0,[z257,z1,z26,z3,z5,z6]),(0,[z11,z0,z49,z603,z5,z6]),(0,[z899,z0,z33,z3,z5,z6]),(0,[z0,z2,z900,z3,z5,z6])],[(0,[z21,z15,z2,z3,z5,z6]),(0,[z11,z2,z901,z3,z5,z6]),(0,[z47,z11,z0,z603,z3,z5])],[(0,[z30,z16,z2,z5,z6,z73]),(0,[z196,z0,z1,z3,z5,z6]),(0,[z0,z2,z3,z138,z817,z6]),(0,[z150,z0,z249,z2,z3,z5]),(0,[z86,z11,z2,z217,z5,z6]),(0,[z11,z495,z30,z2,z5,z6]),(0,[z11,z30,z503,z2,z5,z6]),(0,[z11,z0,z2,z50,z437,z6]),(0,[z11,z902,z2,z3,z5,z6])],[(0,[z11,z31,z64,z2,z3,z6]),(0,[z563,z30,z0,z2,z5,z6]),(0,[z11,z2,z28,z5,z6,z271]),(0,[z11,z903,z2,z3,z5,z6])],[(0,[z679,z16,z2,z3,z5,z6]),(0,[z7,z0,z2,z71,z5,z6]),(0,[z21,z904,z0,z2,z5,z6]),(0,[z11,z0,z3,z5,z6,z905]),(0,[z906,z196,z0,z3,z5,z6]),(0,[z11,z907,z2,z3,z5,z6]),(0,[z11,z0,z2,z908,z5,z6])],[(1,[z764,z2,z3,z5,z6]),(0,[z248,z140,z0,z2,z3,z5]),(0,[z366,z11,z0,z2,z5,z6]),(0,[z11,z103,z30,z2,z5,z6]),(0,[z842,z0,z2,z3,z5,z6]),(0,[z909,z287,z11,z2,z5,z6]),(0,[z11,z58,z15,z2,z6,z84]),(0,[z11,z58,z0,z33,z3,z6])],[(0,[z21,z0,z2,z3,z50,z6]),(0,[z86,z177,z11,z2,z3,z5]),(0,[z19,z11,z154,z30,z2,z5]),(0,[z10,z133,z0,z2,z5,z6]),(0,[z910,z0,z2,z3,z5,z6]),(0,[z11,z0,z215,z61,z3,z6])]],
   [[(0,[z0,z2,z820,z3,z5,z6]),(0,[z0,z2,z65,z120,z3,z6]),(0,[z11,z0,z2,z3,z6,z911]),(0,[z196,z19,z11,z2,z3,z5])],[(0,[z21,z59,z0,z2,z3,z5]),(0,[z21,z0,z2,z61,z3,z6]),(0,[z11,z0,z2,z3,z912,z6]),(0,[z756,z11,z0,z3,z5,z6]),(0,[z11,z0,z913,z3,z5,z6]),(0,[z11,z303,z2,z5,z236,z6]),(0,[z11,z0,z2,z453,z5,z6]),(0,[z11,z0,z33,z90,z3,z6])],[(0,[z914,z11,z0,z2,z3,z5]),(0,[z10,z103,z2,z28,z5,z6]),(0,[z43,z11,z0,z3,z6,z246]),(0,[z11,z915,z2,z3,z5,z6])],[(0,[z70,z140,z2,z71,z5,z6]),(0,[z0,z2,z61,z3,z6,z191])],[(0,[z10,z69,z16,z2,z5,z6]),(0,[z0,z596,z404,z3,z5,z6]),(0,[z248,z11,z0,z111,z2,z3]),(0,[z19,z11,z3,z5,z266,z46])],[(0,[z21,z0,z2,z77,z5,z6]),(0,[z11,z0,z2,z3,z916,z6]),(0,[z11,z0,z917,z3,z5,z6]),(0,[z287,z10,z11,z2,z5,z6]),(0,[z0,z2,z3,z265,z5,z143]),(0,[z287,z412,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z61,z60]),(0,[z11,z48,z851,z0,z2,z3])],[(0,[z11,z0,z3,z5,z6,z918]),(0,[z0,z2,z3,z5,z6,z919])],[(0,[z11,z0,z2,z3,z920,z6]),(0,[z80,z0,z2,z36,z5,z6]),(0,[z19,z11,z116,z2,z3,z5]),(0,[z11,z310,z2,z3,z5,z6]),(0,[z11,z218,z0,z2,z3,z6])],[(0,[z921,z11,z0,z2,z3,z6]),(0,[z10,z21,z0,z1,z5,z6]),(0,[z150,z0,z2,z3,z5,z63]),(0,[z11,z0,z123,z3,z5,z284])],[(0,[z21,z0,z566,z3,z5,z6]),(0,[z62,z0,z2,z3,z5,z575]),(0,[z19,z11,z2,z3,z5,z46]),(0,[z922,z0,z2,z3,z5,z6]),(0,[z0,z2,z923,z3,z5,z6]),(0,[z924,z0,z2,z3,z5,z6])],[(0,[z11,z30,z0,z2,z295,z6]),(0,[z30,z0,z404,z2,z5,z6])],[(0,[z0,z2,z3,z5,z6,z925]),(0,[z11,z0,z2,z3,z44,z533]),(0,[z11,z338,z30,z2,z5,z6]),(0,[z11,z30,z0,z2,z239,z6]),(0,[z0,z2,z3,z5,z6,z926])],[(0,[z0,z2,z3,z5,z89,z6]),(0,[z0,z2,z3,z5,z6,z927]),(0,[z177,z11,z30,z0,z2,z5]),(0,[z11,z30,z0,z2,z252,z5]),(0,[z11,z13,z2,z518,z5,z236]),(0,[z11,z928,z2,z3,z5,z6])],[(0,[z0,z16,z2,z3,z5,z341]),(0,[z311,z150,z0,z2,z3,z6]),(0,[z0,z2,z36,z71,z5,z6]),(0,[z102,z156,z0,z2,z3,z6]),(0,[z1,z2,z420,z3,z5,z6]),(0,[z929,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z225,z5,z6]),(0,[z11,z0,z2,z3,z930,z5])],[(0,[z435,z16,z2,z3,z5,z6]),(0,[z931,z30,z0,z2,z5,z6]),(0,[z11,z0,z932,z3,z5,z6])],[(0,[z11,z0,z111,z2,z3,z6]),(0,[z11,z0,z2,z933,z5,z6]),(0,[z19,z20,z2,z3,z5,z46]),(0,[z0,z2,z5,z6,z734,z271]),(0,[z11,z0,z2,z3,z5,z934])]],
   [[(0,[z196,z21,z0,z3,z5,z6]),(0,[z0,z935,z2,z3,z5,z6]),(0,[z81,z11,z431,z2,z5,z6])],[(0,[z11,z0,z2,z3,z936,z6])],[(0,[z0,z1,z2,z937,z5,z6]),(0,[z30,z1,z2,z87,z5,z6]),(0,[z0,z2,z3,z5,z938,z6]),(0,[z939,z231,z0,z3,z5,z6]),(0,[z11,z0,z2,z40,z239,z3]),(0,[z11,z0,z3,z5,z6,z940])],[(0,[z11,z0,z2,z941,z5,z6]),(0,[z30,z0,z2,z5,z6,z942]),(0,[z11,z0,z431,z560,z2,z5])],[(0,[z943,z11,z0,z2,z5,z6]),(0,[z511,z0,z2,z3,z5,z6]),(0,[z207,z137,z2,z36,z5,z6]),(0,[z0,z2,z3,z5,z944,z6]),(0,[z11,z30,z147,z2,z5,z6]),(0,[z11,z0,z104,z2,z77,z5]),(0,[z11,z851,z0,z2,z3,z6])],[(0,[z196,z11,z0,z222,z3,z6])],[(0,[z11,z0,z945,z2,z3,z6]),(0,[z11,z2,z3,z5,z6,z153])],[(0,[z0,z220,z2,z100,z5,z6])],[(0,[z21,z422,z0,z3,z5,z6]),(0,[z11,z0,z946,z2,z5,z6]),(0,[z11,z2,z163,z5,z236,z6]),(0,[z10,z947,z0,z2,z5,z6]),(0,[z11,z0,z948,z3,z5,z6]),(0,[z11,z2,z3,z6,z743,z144]),(0,[z949,z0,z2,z3,z5,z6])],[(0,[z311,z11,z179,z0,z2,z6]),(0,[z11,z0,z2,z5,z6,z950]),(0,[z182,z0,z2,z3,z393,z6]),(0,[z11,z30,z512,z2,z5,z6]),(0,[z11,z0,z2,z951,z5,z6]),(0,[z891,z0,z2,z3,z5,z6]),(0,[z11,z952,z0,z2,z5,z6]),(0,[z285,z0,z2,z61,z3,z6]),(0,[z953,z0,z2,z3,z5,z6]),(0,[z954,z11,z0,z3,z5,z6])],[(0,[z11,z0,z2,z5,z6,z271]),(0,[z955,z0,z2,z3,z5,z6])],[(0,[z956,z0,z2,z3,z5,z6]),(0,[z0,z2,z112,z5,z6,z219])],[(0,[z957,z11,z0,z3,z5,z6]),(0,[z21,z244,z0,z3,z5,z6]),(0,[z21,z2,z3,z5,z6,z159]),(0,[z11,z0,z2,z3,z5,z364]),(0,[z19,z150,z11,z30,z2,z5]),(0,[z11,z0,z2,z958,z5,z6]),(0,[z10,z959,z0,z2,z5,z6]),(0,[z960,z0,z2,z3,z5,z6]),(0,[z0,z2,z40,z411,z3,z5]),(0,[z11,z0,z215,z98,z3,z5]),(0,[z11,z0,z215,z3,z171,z6])],[(0,[z11,z30,z111,z16,z2,z6]),(0,[z11,z0,z961,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z962]),(0,[z11,z0,z963,z2,z3,z6]),(0,[z86,z11,z556,z3,z5,z6]),(0,[z11,z0,z2,z5,z6,z964]),(0,[z45,z30,z0,z2,z5,z6]),(0,[z11,z31,z2,z685,z3,z6]),(0,[z965,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z966,z5]),(0,[z21,z0,z2,z3,z171,z6]),(0,[z0,z2,z967,z3,z5,z6]),(0,[z678,z0,z2,z3,z138,z6]),(0,[z968,z11,z2,z3,z5,z6])],[(0,[z248,z11,z0,z596,z3,z5]),(0,[z969,z11,z0,z3,z5,z6]),(0,[z21,z0,z2,z175,z3,z5]),(0,[z11,z30,z2,z5,z6,z370]),(0,[z11,z0,z2,z970,z5,z6]),(0,[z287,z11,z104,z2,z3,z5])]],
   [[(0,[z21,z0,z480,z3,z5,z6]),(0,[z21,z0,z2,z971,z5,z6]),(0,[z21,z0,z621,z3,z5,z6]),(0,[z11,z257,z26,z590,z5,z6]),(0,[z972,z0,z2,z3,z5,z6]),(0,[z973,z11,z0,z2,z3,z6]),(0,[z11,z0,z974,z2,z5,z6])],[(0,[z422,z150,z0,z3,z5,z6])],[(0,[z11,z233,z2,z3,z5,z6]),(0,[z11,z0,z975,z3,z5,z6])],[(0,[z11,z0,z976,z3,z5,z6]),(0,[z10,z21,z257,z0,z5,z6]),(0,[z0,z2,z3,z5,z6,z977]),(0,[z563,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z83]),(0,[z86,z11,z593,z3,z5,z6]),(0,[z269,z30,z2,z3,z5,z6]),(0,[z11,z0,z2,z978,z3,z6])],[(0,[z81,z11,z556,z2,z3,z6]),(0,[z979,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z265,z5]),(0,[z11,z0,z2,z980,z5,z6]),(0,[z11,z0,z2,z90,z490,z6])],[(0,[z21,z0,z643,z3,z5,z6]),(0,[z10,z11,z0,z2,z50,z6])],[(0,[z0,z2,z3,z5,z817,z6]),(0,[z981,z0,z2,z3,z5,z6]),(0,[z982,z0,z2,z3,z5,z6])],[(0,[z248,z69,z16,z2,z3,z5]),(0,[z11,z0,z2,z3,z983,z6]),(0,[z1,z2,z814,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z862]),(0,[z11,z15,z33,z3,z5,z6])],[(0,[z86,z21,z460,z3,z5,z6]),(0,[z21,z0,z3,z5,z6,z641]),(0,[z11,z30,z2,z984,z5,z6])],[(0,[z204,z0,z2,z3,z5,z372]),(0,[z0,z2,z411,z3,z5,z6]),(0,[z11,z0,z2,z3,z985,z6]),(0,[z11,z137,z2,z36,z5,z6]),(1,[z11,z2,z854,z5,z6]),(0,[z10,z11,z154,z48,z0,z2]),(0,[z986,z0,z2,z3,z5,z6])],[(0,[z21,z0,z104,z3,z5,z185])],[(0,[z21,z257,z0,z3,z5,z6]),(0,[z987,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z988]),(0,[z989,z11,z2,z3,z5,z6]),(0,[z11,z0,z2,z990,z5,z6]),(0,[z11,z30,z2,z5,z6,z413]),(0,[z0,z991,z2,z3,z5,z6])],[(0,[z11,z992,z2,z3,z5,z6]),(0,[z37,z0,z2,z3,z5,z927]),(0,[z188,z31,z0,z2,z3,z6])],[(0,[z11,z30,z702,z2,z5,z6]),(0,[z440,z11,z0,z2,z5,z260]),(0,[z0,z560,z2,z3,z5,z143])],[(0,[z231,z11,z0,z3,z5,z6]),(0,[z11,z13,z473,z2,z3,z5]),(0,[z11,z0,z134,z2,z453,z6])]],
   [[(0,[z511,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z98,z5,z459]),(0,[z11,z30,z0,z2,z61,z6]),(0,[z10,z426,z0,z2,z5,z6]),(0,[z0,z993,z2,z3,z5,z6]),(0,[z994,z0,z2,z3,z5,z6])],[(0,[z914,z21,z0,z2,z3,z5]),(0,[z43,z21,z0,z3,z6,z246]),(0,[z11,z0,z2,z3,z295,z6]),(0,[z81,z11,z0,z2,z3,z364]),(0,[z0,z2,z3,z5,z63,z927]),(0,[z529,z99,z0,z2,z5,z6]),(0,[z11,z0,z2,z297,z437,z6]),(0,[z11,z0,z2,z90,z3,z105])],[(0,[z995,z11,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z996,z6]),(0,[z11,z0,z2,z3,z44,z97]),(0,[z0,z2,z3,z5,z6,z997])],[(0,[z30,z16,z2,z5,z38,z6]),(0,[z11,z30,z691,z2,z5,z6]),(0,[z43,z342,z11,z3,z6,z246]),(0,[z11,z0,z2,z3,z252,z5])],[(0,[z21,z0,z517,z3,z5,z6]),(0,[z11,z0,z998,z3,z5,z6]),(0,[z391,z11,z30,z2,z5,z6]),(0,[z103,z30,z2,z3,z5,z6]),(0,[z10,z11,z0,z5,z6,z211]),(0,[z231,z11,z3,z87,z5,z6])],[(0,[z11,z0,z2,z3,z999,z6]),(0,[z11,z0,z2,z3,z1000,z6]),(0,[z0,z2,z3,z5,z63,z106]),(0,[z931,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1001]),(0,[z1002,z0,z2,z3,z5,z6]),(0,[z210,z0,z2,z123,z3,z5])],[(0,[z11,z140,z2,z447,z5,z6]),(0,[z11,z0,z1003,z3,z5,z6]),(0,[z419,z11,z0,z2,z3,z6]),(0,[z10,z11,z0,z1004,z5,z6]),(0,[z19,z184,z0,z2,z3,z5]),(0,[z1005,z0,z2,z3,z5,z6]),(0,[z287,z2,z3,z5,z6,z314]),(0,[z285,z0,z2,z3,z171,z6])],[(0,[z21,z0,z2,z239,z3,z6]),(0,[z30,z1,z2,z66,z5,z6]),(0,[z11,z30,z598,z2,z5,z6]),(0,[z11,z0,z2,z1006,z5,z6]),(0,[z11,z0,z2,z1007,z5,z6]),(0,[z231,z11,z0,z225,z5,z6])],[(0,[z311,z69,z0,z2,z3,z6]),(0,[z86,z177,z11,z27,z3,z5]),(0,[z19,z11,z30,z2,z5,z46]),(0,[z11,z74,z30,z2,z5,z6]),(0,[z10,z11,z15,z2,z5,z6]),(0,[z11,z0,z2,z265,z225,z5]),(0,[z43,z11,z0,z3,z252,z246]),(0,[z11,z0,z1008,z3,z5,z6])],[(0,[z141,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z1009,z3,z5]),(0,[z11,z0,z2,z5,z6,z1010]),(0,[z1011,z0,z2,z3,z5,z6])],[(0,[z70,z140,z2,z3,z5,z6]),(0,[z21,z0,z3,z5,z6,z669]),(0,[z419,z189,z11,z0,z2,z6]),(0,[z11,z0,z2,z3,z5,z1012])],[(0,[z43,z11,z0,z453,z3,z6]),(0,[z11,z1013,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z5,z1014]),(0,[z11,z30,z586,z2,z5,z6])],[(0,[z11,z1015,z2,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z1016]),(0,[z182,z269,z0,z2,z3,z6]),(0,[z11,z30,z2,z5,z6,z601]),(0,[z0,z3,z5,z6,z143,z164]),(0,[z11,z218,z147,z2,z3,z6]),(0,[z11,z0,z3,z5,z6,z211]),(0,[z430,z11,z0,z2,z3,z44])],[(0,[z10,z11,z0,z596,z5,z6]),(0,[z0,z2,z3,z5,z6,z186])],[(0,[z11,z310,z3,z5,z6,z211])]],
   [[(0,[z7,z248,z0,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z1017]),(0,[z21,z0,z2,z3,z44,z192]),(0,[z141,z30,z1,z2,z5,z6]),(0,[z0,z2,z3,z44,z138,z73]),(0,[z11,z30,z0,z5,z6,z164]),(1,[z231,z81,z11,z3,z6]),(0,[z11,z0,z49,z408,z5,z6])],[(0,[z1018,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z265,z5]),(0,[z43,z11,z0,z453,z6,z246]),(0,[z0,z2,z3,z5,z6,z1019])],[(0,[z86,z21,z0,z3,z5,z6]),(0,[z21,z0,z2,z120,z3,z6]),(0,[z21,z0,z3,z5,z6,z284]),(0,[z11,z0,z2,z5,z1020,z6]),(0,[z11,z0,z1021,z2,z3,z5])],[(0,[z11,z0,z2,z447,z5,z6]),(0,[z102,z0,z2,z3,z519,z6]),(0,[z11,z0,z203,z2,z3,z5]),(0,[z11,z179,z0,z111,z2,z6]),(0,[z11,z0,z3,z5,z6,z1022]),(0,[z231,z188,z0,z3,z5,z6])],[(0,[z179,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z1023,z5]),(0,[z11,z30,z659,z2,z5,z6]),(0,[z45,z0,z2,z3,z5,z6]),(0,[z11,z30,z64,z2,z5,z6]),(0,[z11,z30,z2,z590,z5,z6]),(0,[z11,z23,z0,z5,z211,z60])],[(0,[z899,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z415,z6]),(0,[z11,z1024,z2,z3,z5,z6]),(0,[z86,z11,z30,z2,z5,z6]),(0,[z11,z26,z3,z5,z6,z416]),(0,[z10,z11,z0,z2,z171,z6])],[(0,[z0,z1,z380,z3,z5,z6]),(0,[z0,z2,z1025,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1026])],[(0,[z86,z21,z3,z87,z5,z6]),(0,[z10,z1027,z0,z2,z5,z6]),(0,[z21,z0,z2,z297,z3,z6]),(0,[z21,z0,z404,z3,z5,z6]),(0,[z565,z0,z2,z3,z5,z63]),(0,[z1028,z0,z2,z3,z5,z6])],[(0,[z468,z11,z30,z2,z5,z6]),(0,[z0,z2,z3,z1029,z5,z6]),(0,[z1030,z0,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z5,z1031]),(1,[z43,z342,z11,z3,z6])],[(0,[z11,z0,z2,z3,z1032,z6]),(0,[z30,z569,z1,z2,z5,z6]),(0,[z231,z0,z1,z3,z5,z6]),(0,[z11,z0,z2,z173,z120,z3]),(0,[z30,z0,z2,z5,z6,z219]),(0,[z196,z11,z0,z352,z5,z6]),(0,[z11,z0,z49,z1033,z5,z6])],[(0,[z1034,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1035,z5,z6]),(0,[z43,z11,z0,z3,z477,z6]),(0,[z30,z0,z2,z5,z6,z191]),(0,[z11,z0,z33,z123,z3,z5])],[(0,[z21,z0,z564,z3,z5,z6]),(0,[z11,z0,z2,z3,z1036,z6]),(0,[z0,z1037,z2,z3,z5,z6]),(0,[z1038,z11,z2,z3,z5,z6]),(0,[z11,z59,z0,z22,z3,z5]),(0,[z11,z0,z2,z175,z112,z5])],[(0,[z86,z30,z1,z2,z5,z6]),(0,[z0,z1039,z2,z3,z5,z6]),(0,[z11,z1040,z2,z3,z5,z6]),(0,[z119,z0,z2,z3,z138,z6]),(0,[z11,z0,z2,z518,z5,z6]),(0,[z11,z30,z2,z5,z6,z261]),(0,[z10,z11,z0,z2,z5,z1041]),(0,[z10,z1042,z0,z2,z5,z6]),(0,[z11,z0,z2,z4,z5,z57]),(0,[z0,z2,z352,z5,z6,z270]),(0,[z47,z11,z0,z658,z3,z5])],[(0,[z11,z0,z2,z3,z5,z1043]),(0,[z11,z26,z2,z984,z5,z6]),(0,[z342,z10,z11,z2,z5,z6]),(0,[z1044,z11,z0,z2,z3,z5]),(0,[z0,z1045,z33,z3,z5,z6])],[(0,[z11,z2,z3,z5,z6,z365]),(0,[z47,z10,z11,z0,z5,z101])],[(0,[z366,z11,z2,z28,z5,z6]),(0,[z0,z1,z49,z41,z5,z6]),(0,[z81,z11,z3,z6,z164,z144]),(0,[z1046,z0,z3,z5,z6,z266]),(0,[z11,z0,z2,z3,z5,z1047]),(0,[z1048,z0,z2,z3,z5,z6])]],
   [[(0,[z11,z0,z2,z3,z1049,z5]),(0,[z419,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z5,z6,z370]),(0,[z0,z1,z2,z3,z1050,z6]),(0,[z11,z0,z2,z507,z5,z6])],[(0,[z11,z30,z203,z16,z2,z5]),(0,[z140,z2,z3,z5,z6,z616]),(0,[z11,z30,z137,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z1051]),(0,[z7,z233,z2,z3,z5,z6]),(0,[z81,z11,z30,z134,z2,z6]),(0,[z11,z0,z431,z2,z5,z6]),(0,[z11,z0,z1052,z3,z5,z6]),(0,[z47,z11,z0,z3,z50,z101])],[(0,[z311,z0,z2,z3,z6,z73]),(0,[z86,z9,z0,z3,z5,z6]),(0,[z196,z10,z11,z0,z5,z6]),(0,[z11,z31,z2,z87,z6,z370]),(0,[z11,z0,z2,z437,z5,z6]),(0,[z11,z0,z446,z2,z3,z44]),(0,[z11,z58,z15,z2,z5,z6])],[(0,[z445,z0,z2,z3,z5,z6]),(0,[z10,z70,z140,z2,z5,z6]),(0,[z13,z1,z2,z3,z5,z236]),(0,[z511,z0,z2,z453,z5,z6]),(0,[z11,z0,z2,z123,z3,z5])],[(0,[z422,z11,z30,z0,z5,z6]),(0,[z0,z2,z3,z138,z6,z253]),(0,[z11,z1053,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z138,z364]),(0,[z19,z11,z320,z2,z3,z5]),(0,[z11,z2,z3,z87,z6,z629]),(0,[z11,z1054,z2,z3,z5,z6])],[(0,[z11,z0,z2,z5,z12,z60])],[(0,[z21,z0,z2,z3,z5,z341]),(0,[z0,z1045,z2,z3,z5,z6]),(0,[z1055,z0,z2,z3,z5,z6]),(0,[z189,z11,z0,z2,z5,z6]),(0,[z1056,z0,z3,z5,z6,z164]),(0,[z11,z31,z698,z2,z3,z6]),(0,[z210,z15,z2,z3,z5,z6])],[(0,[z0,z2,z1057,z3,z5,z6]),(0,[z11,z1058,z0,z2,z3,z6]),(0,[z47,z11,z0,z77,z5,z101]),(0,[z11,z2,z5,z6,z365,z719])],[(0,[z11,z2,z3,z5,z6,z1059]),(0,[z10,z195,z0,z2,z5,z6]),(0,[z43,z11,z0,z2,z3,z252]),(0,[z11,z15,z2,z3,z5,z105])],[(0,[z0,z1,z215,z3,z5,z6]),(0,[z11,z0,z2,z1060,z3,z5]),(0,[z11,z1061,z0,z2,z5,z6]),(0,[z1062,z0,z2,z3,z5,z6]),(0,[z0,z2,z1063,z3,z5,z6]),(0,[z11,z0,z104,z155,z3,z5])],[(0,[z959,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1064,z3,z6]),(0,[z11,z0,z352,z5,z6,z266]),(0,[z11,z2,z420,z239,z3,z6]),(0,[z11,z0,z1065,z2,z5,z6]),(0,[z11,z0,z2,z6,z1066,z84]),(0,[z391,z11,z310,z2,z5,z6])],[(0,[z366,z0,z1,z2,z5,z6]),(0,[z11,z0,z2,z1067,z5,z6]),(0,[z11,z1068,z2,z3,z5,z6]),(0,[z0,z1,z2,z1069,z5,z6]),(0,[z11,z1070,z0,z2,z3,z6]),(0,[z465,z30,z0,z2,z5,z6]),(0,[z11,z2,z3,z5,z6,z1071]),(0,[z11,z2,z3,z171,z6,z153])],[(0,[z86,z10,z21,z0,z5,z6]),(0,[z11,z218,z0,z2,z40,z3])],[(0,[z21,z0,z2,z1072,z5,z6]),(0,[z0,z1,z2,z3,z5,z1073]),(0,[z419,z10,z11,z0,z2,z6]),(0,[z11,z30,z635,z2,z5,z6]),(0,[z10,z11,z0,z2,z1074,z6]),(0,[z81,z11,z2,z3,z6,z574]),(0,[z11,z1075,z0,z2,z3,z5])],[(0,[z11,z30,z2,z526,z5,z6]),(0,[z231,z21,z0,z3,z5,z6]),(0,[z37,z20,z0,z2,z3,z5]),(0,[z11,z1076,z0,z2,z5,z6])],[(0,[z43,z0,z1,z3,z6,z246]),(0,[z86,z11,z27,z3,z5,z6]),(0,[z11,z0,z2,z5,z6,z1077]),(0,[z81,z11,z2,z163,z5,z6]),(1,[z11,z0,z3,z5,z940]),(0,[z0,z2,z3,z5,z6,z1078]),(0,[z0,z2,z3,z5,z6,z1079])]],
   [[(0,[z0,z317,z2,z3,z5,z462]),(0,[z0,z1,z3,z5,z6,z256]),(0,[z1080,z0,z2,z3,z5,z6]),(0,[z0,z431,z2,z5,z6,z143]),(0,[z11,z0,z3,z5,z6,z1081]),(0,[z11,z33,z3,z5,z6,z261])],[(0,[z69,z366,z16,z2,z5,z6]),(0,[z11,z0,z2,z1082,z5,z6]),(0,[z11,z0,z2,z1083,z3,z6]),(0,[z0,z2,z3,z138,z295,z6]),(0,[z0,z2,z3,z5,z6,z1084]),(0,[z11,z0,z1085,z3,z5,z6]),(0,[z0,z2,z5,z6,z997,z370]),(0,[z11,z0,z2,z3,z44,z602])],[(0,[z0,z1,z3,z5,z6,z266]),(0,[z11,z26,z733,z3,z5,z6]),(0,[z81,z10,z11,z2,z6,z144])],[(0,[z11,z179,z0,z2,z5,z6]),(0,[z1086,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z624,z6]),(0,[z86,z11,z3,z273,z5,z6]),(0,[z11,z0,z2,z3,z6,z1087]),(0,[z10,z82,z0,z2,z5,z6]),(0,[z1088,z0,z2,z3,z5,z6])],[(0,[z10,z11,z0,z203,z2,z5]),(0,[z11,z0,z2,z3,z5,z1089]),(0,[z10,z11,z30,z2,z5,z6]),(0,[z386,z103,z0,z2,z5,z6]),(0,[z10,z11,z0,z1090,z5,z6]),(0,[z231,z11,z0,z431,z5,z6])],[(0,[z419,z21,z0,z2,z3,z6]),(0,[z0,z1091,z2,z3,z5,z6]),(0,[z11,z30,z2,z685,z5,z6]),(0,[z11,z2,z3,z5,z236,z632]),(0,[z1092,z11,z0,z3,z5,z6]),(0,[z11,z1093,z2,z3,z5,z6])],[(0,[z11,z0,z1094,z3,z5,z6]),(0,[z1095,z0,z2,z3,z5,z6]),(0,[z1096,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z1097,z5,z6]),(0,[z0,z1,z2,z40,z3,z5]),(0,[z11,z30,z2,z5,z6,z561]),(0,[z10,z11,z0,z2,z44,z192]),(0,[z1098,z231,z0,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z276]),(0,[z11,z0,z104,z3,z5,z940])],[],[(0,[z69,z422,z0,z3,z5,z6]),(0,[z248,z0,z2,z3,z5,z38]),(0,[z11,z0,z2,z1099,z5,z6]),(0,[z70,z140,z30,z2,z5,z6]),(0,[z1100,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z1101,z6]),(0,[z11,z0,z222,z2,z3,z6]),(0,[z11,z218,z0,z49,z5,z6]),(0,[z11,z58,z0,z2,z6,z1066]),(0,[z0,z3,z5,z6,z211,z191])],[(0,[z11,z30,z0,z596,z5,z6]),(0,[z1102,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z1021,z2,z5])],[(0,[z305,z0,z2,z3,z393,z6]),(0,[z10,z30,z1,z2,z5,z6]),(0,[z1103,z0,z2,z3,z5,z6])],[(0,[z248,z11,z30,z0,z2,z5]),(0,[z21,z137,z2,z3,z5,z6]),(0,[z0,z303,z1,z2,z5,z6]),(0,[z182,z0,z2,z3,z817,z6])],[(0,[z311,z248,z11,z0,z2,z3]),(0,[z11,z0,z2,z352,z5,z6])],[(0,[z1104,z0,z2,z3,z5,z6]),(0,[z184,z0,z222,z2,z3,z6]),(0,[z11,z0,z2,z752,z5,z6]),(0,[z11,z0,z2,z77,z297,z6])],[(0,[z11,z0,z1105,z2,z3,z5]),(0,[z445,z30,z0,z2,z5,z6])]],
   [[(0,[z422,z11,z0,z203,z3,z5]),(0,[z11,z30,z2,z5,z696,z6]),(0,[z177,z0,z2,z65,z3,z5]),(0,[z11,z30,z2,z87,z5,z6]),(0,[z30,z0,z2,z830,z5,z6]),(0,[z47,z19,z11,z30,z2,z5]),(0,[z1106,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z1107,z6]),(0,[z69,z764,z2,z3,z5,z6]),(0,[z0,z203,z1,z2,z3,z5]),(0,[z1108,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z942]),(0,[z11,z23,z0,z2,z5,z260]),(0,[z188,z0,z3,z5,z6,z164])],[(0,[z11,z0,z1109,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1110]),(0,[z102,z679,z0,z2,z3,z6]),(0,[z231,z81,z11,z2,z3,z6]),(0,[z184,z0,z2,z352,z5,z6]),(0,[z11,z0,z2,z453,z252,z5]),(0,[z47,z287,z11,z3,z5,z101]),(0,[z11,z0,z3,z5,z6,z1111])],[(0,[z11,z0,z2,z3,z1112,z6]),(0,[z11,z30,z292,z2,z5,z6]),(0,[z30,z0,z2,z5,z6,z143]),(0,[z11,z705,z0,z2,z3,z44])],[(0,[z140,z30,z584,z2,z5,z6]),(0,[z86,z21,z30,z2,z5,z6]),(0,[z7,z0,z2,z8,z5,z6]),(0,[z86,z11,z30,z451,z5,z6]),(0,[z1113,z0,z2,z3,z5,z6]),(0,[z11,z15,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z415,z6]),(0,[z1,z2,z3,z5,z6,z153]),(0,[z1114,z0,z2,z3,z5,z6]),(0,[z188,z30,z0,z2,z5,z6]),(0,[z20,z0,z2,z3,z44,z5])],[(0,[z11,z0,z2,z3,z5,z787]),(0,[z47,z11,z0,z3,z5,z676])],[(0,[z150,z0,z2,z3,z295,z63]),(0,[z10,z11,z2,z5,z6,z153]),(0,[z0,z1115,z2,z3,z5,z6])],[(0,[z21,z58,z0,z2,z6,z84]),(0,[z86,z11,z120,z27,z3,z6]),(0,[z86,z11,z534,z3,z5,z6]),(0,[z11,z218,z0,z49,z2,z6]),(0,[z11,z0,z3,z5,z185,z940]),(0,[z310,z2,z3,z5,z6,z191])],[(0,[z11,z58,z0,z2,z6,z96])],[(0,[z72,z0,z1,z3,z5,z6]),(0,[z11,z1116,z2,z3,z5,z6]),(0,[z11,z30,z2,z432,z5,z6]),(0,[z47,z11,z23,z0,z49,z5]),(0,[z43,z11,z0,z472,z3,z6])],[(0,[z19,z21,z2,z3,z5,z46]),(0,[z1117,z11,z2,z3,z5,z6]),(0,[z1118,z11,z2,z3,z5,z6]),(0,[z11,z0,z2,z61,z3,z6]),(0,[z11,z0,z2,z5,z711,z60])],[(0,[z11,z257,z506,z3,z5,z6]),(0,[z741,z11,z30,z0,z2,z5]),(0,[z11,z147,z49,z41,z5,z6]),(0,[z0,z1119,z2,z3,z5,z6])],[(0,[z141,z2,z336,z3,z5,z6]),(0,[z10,z11,z0,z2,z5,z341]),(0,[z11,z30,z2,z5,z55,z6]),(0,[z11,z13,z0,z2,z3,z415])],[(0,[z69,z16,z2,z3,z5,z6]),(0,[z0,z2,z3,z138,z6,z381]),(0,[z678,z0,z2,z3,z5,z63]),(0,[z86,z11,z30,z27,z5,z6]),(0,[z231,z11,z0,z560,z3,z5]),(0,[z19,z11,z303,z2,z5,z6]),(0,[z88,z59,z0,z2,z3,z5]),(0,[z11,z154,z851,z0,z2,z3])],[(0,[z21,z0,z49,z41,z5,z6]),(0,[z102,z10,z0,z2,z38,z6]),(0,[z663,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z1120,z5,z6]),(0,[z11,z0,z2,z77,z5,z6]),(0,[z11,z59,z0,z49,z3,z5]),(0,[z0,z2,z239,z411,z3,z6])]],
   [[(0,[z366,z0,z2,z36,z5,z6]),(0,[z0,z1,z418,z3,z5,z6]),(0,[z11,z30,z116,z2,z5,z6]),(0,[z11,z257,z26,z3,z5,z6]),(0,[z1121,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1122,z3,z5]),(0,[z1123,z0,z2,z3,z5,z6])],[(0,[z1124,z11,z0,z2,z3,z5]),(0,[z11,z0,z2,z5,z6,z800]),(0,[z1056,z0,z2,z3,z5,z6]),(0,[z11,z1125,z2,z3,z5,z6]),(0,[z1126,z0,z2,z3,z5,z6])],[(0,[z465,z0,z2,z3,z5,z6]),(0,[z419,z11,z0,z2,z173,z3]),(0,[z1127,z30,z0,z2,z5,z6]),(0,[z11,z2,z5,z236,z6,z1128]),(0,[z11,z0,z3,z171,z6,z211])],[(0,[z248,z150,z0,z2,z3,z5]),(0,[z366,z103,z0,z2,z5,z6]),(0,[z904,z11,z0,z2,z5,z6]),(0,[z10,z11,z233,z2,z5,z6]),(0,[z11,z0,z2,z3,z6,z1129]),(0,[z10,z184,z0,z2,z5,z6])],[(0,[z0,z2,z3,z142,z5,z73]),(0,[z11,z0,z1130,z3,z5,z6]),(0,[z11,z0,z1131,z3,z5,z6])],[(0,[z102,z0,z2,z3,z187,z6]),(0,[z11,z30,z0,z2,z1101,z6]),(0,[z1132,z0,z2,z3,z5,z6]),(0,[z511,z0,z2,z3,z252,z5]),(0,[z45,z48,z0,z2,z3,z6])],[(0,[z11,z0,z1133,z2,z3,z6]),(0,[z11,z0,z2,z3,z812,z6]),(0,[z0,z1,z466,z3,z5,z6]),(0,[z1134,z11,z0,z2,z3,z5]),(0,[z11,z13,z2,z3,z5,z742]),(0,[z11,z1135,z2,z3,z5,z6]),(0,[z2,z3,z5,z6,z314,z365]),(0,[z0,z2,z3,z5,z6,z1136])],[(0,[z177,z11,z26,z2,z3,z5]),(0,[z11,z0,z2,z1137,z5,z6]),(0,[z1138,z0,z2,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z1139])],[(0,[z248,z11,z30,z2,z3,z5]),(0,[z1027,z0,z2,z3,z5,z6]),(0,[z21,z147,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1140])],[(0,[z21,z0,z215,z3,z5,z6]),(0,[z0,z1141,z2,z3,z5,z6]),(0,[z11,z58,z0,z2,z3,z105]),(0,[z0,z2,z3,z5,z6,z1142])],[(0,[z311,z0,z2,z3,z38,z6]),(0,[z529,z0,z2,z36,z5,z6]),(0,[z10,z11,z310,z2,z5,z6]),(0,[z75,z11,z58,z0,z2,z6]),(0,[z47,z287,z11,z0,z3,z5])],[(0,[z102,z0,z2,z3,z5,z341]),(1,[z11,z733,z3,z5,z6]),(0,[z30,z0,z2,z5,z6,z1143]),(0,[z11,z48,z0,z2,z3,z496]),(1,[z196,z19,z11,z3,z5]),(0,[z1144,z0,z2,z3,z5,z6])],[(0,[z80,z0,z2,z71,z5,z6])],[(0,[z720,z11,z30,z2,z5,z6]),(1,[z422,z11,z30,z5,z6]),(0,[z70,z94,z2,z3,z5,z6]),(0,[z10,z0,z2,z5,z89,z6]),(0,[z1145,z0,z2,z3,z5,z6]),(0,[z15,z2,z3,z5,z6,z83]),(0,[z11,z23,z0,z215,z3,z5])],[(0,[z86,z21,z27,z3,z5,z6]),(0,[z11,z0,z560,z2,z225,z5]),(0,[z11,z2,z3,z5,z6,z1146]),(0,[z11,z58,z0,z33,z6,z84])],[(0,[z11,z30,z0,z2,z624,z6]),(0,[z11,z2,z5,z6,z261,z370]),(1,[z11,z2,z3,z5,z742])]],
   [[(0,[z69,z111,z16,z2,z3,z6]),(0,[z11,z30,z0,z203,z2,z5]),(0,[z10,z0,z1147,z2,z5,z6]),(0,[z7,z0,z2,z476,z5,z6]),(0,[z9,z30,z0,z2,z5,z6]),(0,[z0,z1148,z215,z3,z5,z6])],[(0,[z1149,z0,z2,z3,z5,z6]),(0,[z285,z10,z0,z2,z5,z6]),(0,[z1150,z0,z2,z3,z5,z6]),(0,[z47,z412,z0,z3,z5,z101]),(0,[z11,z1151,z0,z2,z5,z6]),(0,[z1152,z11,z0,z2,z5,z6])],[(0,[z69,z115,z2,z3,z5,z6]),(0,[z37,z140,z30,z2,z5,z6]),(0,[z11,z30,z0,z945,z2,z6]),(0,[z81,z11,z48,z30,z2,z6]),(0,[z231,z11,z0,z3,z265,z5]),(0,[z47,z11,z3,z5,z365,z101])],[(0,[z10,z21,z30,z2,z5,z6]),(0,[z10,z11,z257,z26,z5,z6]),(0,[z10,z80,z0,z2,z5,z6]),(0,[z10,z0,z2,z411,z5,z6]),(0,[z11,z218,z0,z49,z41,z6]),(0,[z1153,z0,z2,z3,z5,z6]),(0,[z11,z1154,z2,z3,z5,z6])],[(0,[z1155,z0,z2,z3,z5,z6]),(0,[z11,z147,z2,z40,z3,z5]),(0,[z11,z851,z0,z2,z3,z44])],[(0,[z11,z0,z2,z3,z5,z1156]),(0,[z11,z30,z2,z5,z145,z6]),(0,[z11,z0,z2,z5,z6,z1128]),(0,[z11,z30,z0,z2,z50,z6]),(0,[z11,z30,z2,z66,z5,z6]),(0,[z11,z0,z560,z2,z3,z5]),(0,[z11,z0,z49,z600,z5,z6]),(0,[z342,z11,z2,z112,z5,z6]),(0,[z47,z11,z0,z77,z5,z6])],[(0,[z21,z366,z0,z2,z5,z6]),(0,[z86,z21,z11,z30,z5,z6]),(0,[z11,z0,z2,z1157,z5,z6]),(0,[z11,z1158,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z159]),(0,[z10,z872,z0,z2,z5,z6]),(0,[z11,z2,z3,z5,z6,z1159]),(0,[z11,z48,z0,z2,z3,z347])],[(0,[z21,z0,z2,z40,z3,z5]),(0,[z0,z431,z1,z2,z5,z6]),(0,[z0,z1,z423,z3,z5,z6]),(0,[z798,z287,z11,z2,z5,z6])],[(0,[z150,z0,z2,z3,z5,z291]),(0,[z21,z0,z281,z3,z5,z6]),(0,[z81,z426,z0,z2,z3,z6]),(0,[z43,z11,z58,z0,z49,z6]),(0,[z2,z3,z5,z6,z261,z83])],[(0,[z21,z189,z0,z2,z5,z6]),(0,[z11,z0,z2,z1160,z5,z6]),(0,[z11,z0,z3,z5,z6,z1161]),(0,[z0,z222,z2,z3,z6,z270]),(0,[z1162,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z175,z3,z5]),(0,[z1163,z11,z0,z2,z5,z6]),(0,[z47,z11,z0,z297,z3,z101])],[(0,[z11,z0,z2,z971,z5,z6]),(0,[z11,z2,z1164,z3,z5,z6]),(0,[z0,z1,z2,z112,z5,z6]),(0,[z11,z0,z1165,z2,z5,z6]),(0,[z19,z11,z0,z2,z3,z415]),(0,[z11,z0,z2,z5,z6,z1166])],[(0,[z21,z30,z16,z2,z5,z6]),(0,[z0,z1,z2,z98,z4,z5]),(0,[z182,z0,z2,z3,z138,z6]),(0,[z11,z30,z2,z5,z174,z6]),(0,[z11,z0,z77,z5,z185,z6])],[(0,[z188,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z1167,z6]),(0,[z9,z0,z2,z217,z5,z6]),(0,[z80,z30,z0,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z1168])],[(0,[z11,z2,z3,z5,z236,z604])],[(0,[z0,z1,z2,z71,z5,z6]),(0,[z11,z30,z698,z2,z5,z6]),(0,[z81,z269,z2,z3,z6,z144]),(0,[z43,z342,z11,z0,z3,z6]),(0,[z43,z11,z0,z175,z3,z246]),(0,[z210,z0,z3,z5,z6,z284]),(0,[z0,z2,z1169,z3,z5,z6])],[(0,[z11,z1170,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z1041]),(0,[z11,z543,z0,z2,z5,z459]),(0,[z11,z636,z0,z2,z3,z44])]],
   [[(0,[z0,z1,z647,z3,z5,z6]),(0,[z140,z30,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z6,z1171]),(0,[z11,z0,z1172,z3,z5,z6]),(0,[z11,z0,z2,z1173,z5,z6]),(0,[z11,z0,z2,z163,z5,z6]),(0,[z86,z11,z2,z518,z5,z6]),(0,[z11,z30,z326,z2,z5,z6]),(0,[z81,z11,z30,z2,z6,z96])],[(0,[z1174,z11,z0,z2,z3,z6]),(0,[z10,z80,z2,z28,z5,z6]),(0,[z285,z0,z215,z3,z5,z6])],[(0,[z72,z0,z820,z3,z5,z6]),(0,[z11,z0,z2,z1175,z5,z6]),(0,[z296,z11,z0,z2,z126,z6]),(0,[z331,z11,z15,z2,z5,z6])],[(0,[z11,z0,z596,z3,z5,z6]),(0,[z311,z11,z0,z203,z2,z3]),(0,[z11,z30,z0,z5,z6,z211]),(0,[z47,z11,z0,z593,z3,z5]),(0,[z19,z11,z2,z3,z5,z742]),(0,[z11,z0,z22,z5,z6,z475]),(0,[z11,z0,z2,z1176,z5,z6])],[(0,[z0,z596,z1,z3,z5,z6]),(0,[z86,z11,z2,z507,z5,z6]),(0,[z1177,z0,z2,z3,z5,z6]),(0,[z81,z82,z30,z2,z5,z6]),(0,[z10,z0,z2,z5,z6,z83]),(0,[z2,z3,z5,z6,z153,z191])],[(0,[z99,z30,z16,z2,z5,z6]),(0,[z310,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z1178,z3,z6]),(0,[z0,z303,z2,z5,z6,z270]),(0,[z11,z0,z104,z3,z5,z185])],[(0,[z11,z0,z2,z3,z1179,z6]),(0,[z10,z103,z30,z2,z5,z6]),(0,[z1180,z11,z0,z2,z5,z6]),(0,[z1181,z196,z0,z3,z5,z6]),(0,[z11,z0,z1182,z2,z5,z6])],[(0,[z21,z30,z94,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z219]),(0,[z11,z1183,z2,z3,z5,z6]),(0,[z11,z30,z15,z2,z5,z6]),(0,[z10,z563,z0,z2,z5,z6]),(0,[z1184,z0,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z191]),(0,[z11,z2,z3,z5,z6,z1185]),(0,[z11,z0,z2,z3,z5,z1186]),(0,[z194,z11,z147,z2,z5,z6])],[(0,[z1187,z0,z2,z3,z5,z6]),(0,[z1127,z0,z2,z3,z5,z6]),(0,[z10,z412,z0,z2,z5,z6]),(0,[z11,z0,z3,z5,z940,z101]),(0,[z1188,z0,z2,z3,z5,z6])],[(0,[z30,z0,z1,z2,z5,z6]),(1,[z0,z2,z772,z5,z6]),(0,[z10,z1121,z0,z2,z5,z6]),(0,[z11,z0,z2,z1189,z5,z6])],[(0,[z86,z11,z289,z3,z5,z6]),(0,[z1190,z11,z0,z2,z5,z6]),(0,[z11,z0,z303,z2,z415,z6])],[(0,[z11,z0,z2,z5,z6,z1191]),(0,[z0,z2,z3,z5,z6,z1192]),(0,[z355,z0,z1,z3,z5,z6]),(0,[z19,z11,z30,z2,z44,z5]),(0,[z43,z11,z3,z6,z159,z246]),(0,[z426,z154,z48,z0,z2,z3])],[(0,[z0,z1193,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z365]),(0,[z11,z26,z2,z217,z5,z6]),(0,[z0,z2,z3,z5,z6,z1194])],[(0,[z248,z69,z0,z2,z3,z5]),(0,[z11,z888,z2,z3,z5,z6]),(0,[z1195,z30,z0,z2,z5,z6])],[(0,[z102,z0,z2,z3,z312,z6]),(0,[z218,z0,z1,z2,z3,z6]),(0,[z11,z30,z115,z2,z5,z6]),(0,[z1196,z30,z0,z2,z5,z6]),(0,[z10,z11,z2,z5,z6,z365]),(0,[z11,z59,z2,z420,z3,z5])]],
   [[(0,[z10,z1,z2,z28,z5,z6]),(0,[z1197,z11,z0,z3,z5,z6]),(0,[z177,z11,z0,z2,z217,z5]),(0,[z11,z0,z2,z3,z1074,z6]),(0,[z10,z11,z0,z2,z5,z1198]),(0,[z19,z11,z222,z2,z3,z46]),(0,[z11,z2,z5,z6,z153,z271]),(0,[z47,z287,z11,z3,z5,z6])],[(0,[z11,z0,z2,z804,z3,z5]),(0,[z11,z0,z1199,z3,z5,z6]),(0,[z11,z0,z2,z239,z3,z6]),(0,[z11,z0,z3,z5,z185,z251])],[(0,[z463,z11,z0,z2,z6,z96]),(0,[z196,z184,z0,z3,z5,z6])],[(0,[z311,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z1200,z5,z6]),(0,[z189,z0,z1,z2,z5,z6]),(0,[z11,z30,z250,z2,z5,z6]),(0,[z19,z11,z30,z104,z2,z5]),(0,[z11,z0,z431,z5,z6,z164])],[(0,[z11,z0,z203,z111,z2,z3]),(0,[z21,z0,z1091,z3,z5,z6]),(0,[z11,z0,z2,z1201,z3,z5]),(0,[z81,z11,z2,z3,z6,z96]),(0,[z11,z30,z0,z2,z171,z6]),(0,[z11,z0,z431,z2,z265,z5]),(0,[z19,z11,z2,z352,z5,z46]),(0,[z88,z0,z2,z239,z3,z6]),(0,[z0,z3,z5,z6,z284,z1202])],[(0,[z11,z1203,z0,z2,z3,z6]),(0,[z11,z1204,z2,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z1205])],[(0,[z70,z0,z2,z3,z295,z6]),(0,[z11,z0,z2,z3,z624,z6]),(0,[z43,z10,z11,z0,z6,z246])],[(0,[z9,z0,z2,z3,z5,z6]),(0,[z182,z30,z0,z2,z138,z6]),(0,[z11,z0,z49,z239,z41,z6])],[(0,[z21,z30,z26,z2,z5,z6]),(0,[z10,z72,z0,z1,z5,z6]),(0,[z0,z1,z2,z590,z5,z6]),(0,[z419,z9,z0,z2,z3,z6]),(0,[z0,z3,z5,z6,z164,z1206])],[(0,[z150,z0,z2,z3,z624,z63]),(0,[z11,z30,z2,z5,z6,z271]),(0,[z10,z1155,z0,z2,z5,z6]),(0,[z11,z13,z2,z505,z3,z5]),(0,[z11,z0,z2,z3,z1207,z6]),(0,[z1126,z0,z3,z5,z6,z211]),(0,[z11,z2,z3,z5,z6,z1208])],[(0,[z422,z11,z179,z0,z5,z6]),(0,[z0,z1,z2,z217,z5,z6]),(0,[z1209,z11,z0,z3,z5,z6]),(0,[z1210,z0,z2,z3,z5,z6]),(0,[z10,z11,z2,z5,z6,z406])],[(0,[z11,z0,z1211,z3,z5,z6]),(0,[z70,z140,z2,z447,z5,z6]),(1,[z86,z21,z30,z5,z6]),(0,[z419,z11,z257,z0,z3,z6])],[(0,[z11,z0,z2,z3,z1212,z6]),(0,[z11,z0,z2,z3,z5,z1213]),(0,[z21,z0,z2,z3,z5,z1214]),(0,[z11,z0,z2,z120,z3,z6]),(0,[z528,z11,z30,z2,z5,z6]),(0,[z0,z3,z5,z6,z270,z266]),(0,[z11,z0,z3,z5,z6,z284]),(0,[z11,z0,z2,z3,z50,z6])],[(0,[z11,z0,z2,z5,z6,z1215]),(0,[z11,z0,z2,z5,z6,z1216]),(0,[z1217,z0,z2,z3,z5,z6])],[(0,[z1218,z0,z2,z5,z6,z370]),(0,[z11,z59,z0,z2,z3,z5])],[(0,[z21,z0,z263,z3,z5,z6]),(0,[z21,z2,z3,z5,z6,z261]),(0,[z11,z30,z257,z26,z5,z6]),(0,[z10,z0,z2,z5,z6,z186]),(0,[z1219,z0,z2,z3,z5,z6]),(0,[z11,z0,z3,z5,z105,z284])]],
   [[(0,[z11,z0,z326,z41,z5,z6]),(0,[z11,z310,z2,z61,z3,z6]),(0,[z1220,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z1221,z5,z6]),(0,[z21,z0,z303,z2,z5,z6]),(0,[z1222,z11,z0,z2,z5,z6]),(0,[z196,z11,z13,z0,z3,z5]),(0,[z11,z2,z3,z5,z236,z742]),(0,[z11,z0,z2,z297,z3,z6])],[(0,[z1223,z0,z2,z3,z5,z6])],[(0,[z80,z0,z2,z3,z5,z6]),(0,[z150,z30,z16,z2,z5,z6]),(0,[z21,z0,z2,z5,z6,z370]),(0,[z11,z1224,z0,z2,z5,z6]),(0,[z0,z363,z2,z3,z157,z6]),(0,[z11,z0,z2,z1225,z5,z6]),(0,[z11,z0,z49,z686,z5,z6]),(0,[z11,z0,z104,z2,z3,z50]),(0,[z0,z2,z3,z5,z6,z1226])],[(0,[z11,z0,z2,z3,z5,z1227]),(0,[z1228,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1229]),(0,[z11,z0,z2,z3,z6,z736]),(0,[z1230,z0,z2,z3,z5,z6])],[(0,[z21,z0,z3,z5,z6,z416]),(0,[z21,z13,z2,z3,z5,z236]),(0,[z37,z0,z2,z3,z5,z358]),(0,[z11,z0,z2,z1231,z5,z6]),(0,[z11,z30,z473,z2,z5,z6]),(0,[z1232,z0,z2,z3,z5,z6])],[(0,[z10,z0,z991,z2,z5,z6]),(0,[z11,z2,z3,z252,z5,z159]),(0,[z11,z0,z2,z1233,z3,z5])],[(0,[z906,z0,z2,z3,z5,z6]),(0,[z21,z0,z424,z3,z5,z6]),(0,[z11,z1234,z0,z2,z3,z6]),(0,[z1235,z11,z30,z0,z5,z6])],[(0,[z11,z0,z2,z3,z1236,z6]),(0,[z11,z30,z2,z5,z6,z313]),(0,[z11,z0,z49,z695,z5,z6]),(0,[z0,z2,z3,z50,z6,z314]),(0,[z11,z2,z123,z3,z5,z261]),(0,[z1237,z0,z2,z3,z5,z6])],[(0,[z11,z257,z733,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z1238])],[(0,[z21,z0,z2,z112,z5,z6]),(0,[z21,z30,z0,z149,z5,z6]),(0,[z11,z1239,z2,z3,z5,z6]),(0,[z0,z1,z3,z544,z5,z6])],[(0,[z287,z11,z2,z3,z5,z6]),(0,[z11,z0,z3,z265,z5,z164]),(0,[z43,z511,z0,z3,z6,z246])],[(0,[z21,z1240,z2,z3,z5,z6]),(0,[z0,z1,z33,z3,z5,z6]),(0,[z1241,z0,z2,z3,z5,z6]),(0,[z1242,z0,z2,z3,z5,z6]),(0,[z11,z1243,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z171,z60])],[(0,[z366,z11,z0,z596,z5,z6]),(0,[z11,z0,z596,z111,z3,z6]),(0,[z11,z0,z2,z860,z5,z6]),(0,[z35,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z1244,z5,z6]),(0,[z10,z1245,z0,z2,z5,z6])],[(0,[z21,z0,z247,z3,z5,z6]),(0,[z11,z0,z2,z3,z1246,z6]),(0,[z0,z1,z2,z3,z5,z788]),(0,[z331,z11,z30,z2,z5,z6]),(0,[z43,z342,z11,z3,z5,z6]),(0,[z11,z0,z453,z56,z5,z6]),(0,[z11,z23,z310,z2,z5,z60])],[(0,[z679,z11,z30,z2,z5,z6]),(0,[z11,z0,z2,z3,z1247,z5]),(0,[z0,z2,z3,z5,z1248,z6]),(0,[z353,z30,z0,z2,z5,z6]),(0,[z10,z1249,z0,z2,z5,z6]),(0,[z0,z2,z3,z1250,z5,z6])]],
   [[(0,[z248,z0,z2,z3,z5,z73]),(0,[z11,z0,z2,z3,z1251,z5]),(0,[z11,z0,z1252,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z341]),(0,[z11,z565,z48,z0,z2,z3]),(0,[z342,z11,z2,z3,z5,z6])],[(0,[z86,z21,z28,z3,z5,z6]),(0,[z11,z2,z1253,z5,z6,z365])],[(0,[z248,z11,z179,z0,z2,z5]),(0,[z11,z0,z3,z5,z6,z1254]),(0,[z10,z11,z31,z2,z87,z6]),(0,[z11,z0,z2,z1255,z5,z6])],[(0,[z16,z2,z379,z3,z5,z6]),(0,[z0,z2,z1256,z3,z5,z6]),(0,[z233,z2,z36,z3,z5,z6]),(0,[z11,z30,z2,z129,z5,z6]),(0,[z11,z0,z2,z3,z5,z1257]),(0,[z30,z0,z1258,z2,z5,z6]),(0,[z1259,z0,z2,z3,z5,z6]),(0,[z1260,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z1261,z6]),(0,[z11,z0,z2,z3,z5,z1262]),(0,[z11,z2,z297,z3,z6,z365])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z21,z0,z3,z5,z6,z266]),(0,[z21,z0,z464,z3,z5,z6]),(0,[z1195,z0,z2,z3,z5,z6]),(0,[z210,z10,z0,z2,z5,z6])],[(0,[z311,z269,z0,z2,z3,z6]),(0,[z0,z2,z3,z817,z38,z6]),(0,[z20,z30,z0,z2,z5,z6]),(0,[z11,z30,z0,z2,z44,z192]),(0,[z1196,z0,z2,z3,z5,z6]),(0,[z11,z154,z0,z2,z3,z378])],[(0,[z86,z47,z19,z11,z3,z5]),(0,[z9,z0,z2,z173,z3,z5]),(0,[z11,z0,z3,z5,z6,z1263]),(0,[z0,z2,z3,z252,z5,z219]),(0,[z11,z0,z33,z91,z5,z6]),(0,[z1264,z0,z2,z3,z5,z6])],[(0,[z11,z660,z30,z2,z5,z6]),(0,[z86,z419,z11,z0,z3,z6]),(0,[z86,z11,z425,z3,z5,z6]),(0,[z189,z9,z0,z2,z5,z6]),(0,[z11,z2,z163,z87,z5,z6]),(0,[z1265,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z415,z6,z270]),(0,[z11,z0,z2,z3,z1266,z6])],[(0,[z11,z0,z2,z877,z3,z6]),(1,[z269,z30,z2,z5,z6]),(0,[z1267,z0,z2,z3,z5,z6])],[(0,[z311,z11,z0,z2,z3,z6])],[(0,[z21,z0,z280,z3,z5,z6]),(0,[z11,z0,z1268,z3,z5,z6]),(0,[z11,z0,z2,z3,z1269,z6]),(0,[z11,z0,z2,z3,z171,z6])],[(0,[z0,z2,z36,z5,z6,z599])],[(0,[z11,z764,z2,z3,z5,z6]),(0,[z140,z2,z336,z3,z5,z6]),(0,[z0,z2,z3,z5,z63,z575]),(0,[z11,z30,z2,z168,z5,z6]),(0,[z11,z0,z2,z1270,z3,z5]),(0,[z2,z3,z5,z6,z219,z159]),(0,[z11,z310,z2,z3,z171,z6])],[(0,[z172,z16,z2,z3,z5,z6]),(0,[z11,z1271,z0,z2,z3,z5]),(0,[z11,z0,z2,z3,z5,z1031])],[(0,[z11,z0,z2,z3,z5,z1272]),(0,[z0,z1,z820,z3,z5,z6]),(0,[z37,z0,z2,z3,z295,z6]),(0,[z10,z11,z0,z2,z415,z6]),(0,[z11,z0,z2,z126,z6,z84]),(0,[z20,z2,z28,z3,z5,z6]),(0,[z0,z2,z1273,z3,z5,z6])]],
   [[(0,[z435,z11,z30,z2,z5,z6]),(0,[z11,z218,z30,z0,z2,z6]),(0,[z11,z30,z2,z639,z5,z6]),(0,[z1274,z0,z2,z3,z5,z6])],[(0,[z11,z1275,z0,z2,z3,z5]),(0,[z86,z9,z27,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z585])],[(0,[z11,z0,z2,z1276,z5,z6]),(0,[z11,z58,z0,z33,z5,z6])],[(0,[z21,z0,z199,z3,z5,z6]),(0,[z531,z11,z137,z2,z5,z6]),(1,[z0,z2,z3,z5,z927]),(0,[z11,z0,z2,z3,z1277,z6]),(1,[z20,z30,z2,z5,z6]),(0,[z30,z0,z2,z5,z6,z270]),(0,[z11,z2,z854,z66,z5,z6]),(0,[z231,z10,z11,z0,z5,z6])],[(0,[z11,z0,z2,z1278,z5,z6]),(0,[z0,z2,z1279,z3,z5,z6]),(0,[z196,z19,z11,z3,z5,z46]),(0,[z1280,z0,z2,z3,z5,z6])],[(0,[z81,z11,z2,z3,z6,z144]),(0,[z1281,z11,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z6,z1066])],[(0,[z11,z137,z2,z3,z5,z6]),(0,[z0,z2,z36,z100,z5,z6]),(0,[z11,z0,z2,z3,z44,z455]),(0,[z11,z30,z2,z5,z6,z153]),(0,[z11,z0,z3,z415,z6,z266])],[(0,[z21,z0,z1,z3,z5,z6]),(0,[z412,z0,z2,z3,z5,z6]),(0,[z486,z0,z2,z3,z6,z253]),(0,[z10,z11,z0,z2,z173,z5]),(0,[z188,z0,z2,z225,z5,z6]),(0,[z11,z1282,z0,z2,z3,z6])],[(0,[z21,z0,z2,z590,z5,z6]),(0,[z1283,z0,z2,z590,z5,z6]),(0,[z500,z11,z0,z425,z5,z6]),(0,[z10,z955,z0,z2,z5,z6]),(0,[z188,z0,z431,z2,z5,z6]),(0,[z11,z0,z1284,z3,z5,z6]),(0,[z511,z2,z3,z5,z6,z159]),(0,[z11,z2,z453,z5,z6,z159])],[(0,[z0,z2,z3,z38,z494,z6]),(0,[z10,z0,z404,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z1143]),(0,[z10,z11,z0,z2,z1285,z6])],[(0,[z0,z1,z2,z5,z6,z271]),(0,[z147,z2,z411,z3,z5,z6]),(0,[z1286,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z1287,z5,z6]),(0,[z11,z0,z2,z1288,z5,z6]),(0,[z11,z0,z2,z3,z5,z1289]),(0,[z81,z11,z115,z2,z3,z6]),(0,[z0,z1258,z2,z3,z5,z6]),(0,[z511,z0,z2,z175,z3,z5]),(0,[z417,z0,z2,z3,z44,z5])],[(0,[z69,z30,z16,z2,z5,z6]),(0,[z0,z1147,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z5,z341]),(0,[z11,z431,z2,z87,z5,z6]),(0,[z11,z0,z3,z5,z6,z736])],[(0,[z11,z0,z2,z3,z1290,z6]),(0,[z0,z1,z3,z5,z6,z164]),(0,[z11,z0,z2,z252,z112,z5])],[(0,[z422,z11,z0,z3,z5,z6])],[(0,[z0,z1,z319,z3,z5,z6]),(0,[z1291,z11,z0,z2,z5,z6]),(0,[z10,z0,z2,z65,z5,z6])]],
   [[(0,[z207,z0,z2,z36,z5,z6]),(0,[z177,z11,z0,z2,z3,z5]),(0,[z11,z1292,z2,z3,z5,z6]),(0,[z11,z2,z437,z5,z6,z365])],[(0,[z21,z2,z420,z3,z5,z6]),(0,[z0,z2,z3,z157,z38,z6]),(0,[z1293,z0,z2,z3,z5,z6]),(0,[z11,z58,z0,z33,z2,z6]),(0,[z1294,z0,z2,z3,z5,z6])],[(0,[z11,z30,z233,z2,z5,z6]),(0,[z30,z0,z2,z5,z6,z314]),(0,[z11,z2,z854,z3,z5,z6]),(0,[z269,z0,z2,z3,z44,z6]),(0,[z19,z195,z2,z3,z5,z46])],[(0,[z366,z11,z30,z2,z5,z6]),(0,[z366,z11,z0,z203,z2,z5]),(0,[z207,z103,z0,z2,z5,z6])],[(0,[z21,z0,z134,z3,z56,z6]),(0,[z1295,z11,z0,z2,z3,z5]),(0,[z81,z102,z11,z30,z2,z6]),(0,[z0,z2,z3,z5,z6,z1202])],[(0,[z0,z1,z2,z173,z3,z5]),(0,[z182,z0,z2,z3,z138,z364]),(0,[z11,z58,z0,z2,z105,z84])],[(0,[z353,z0,z2,z3,z5,z6]),(0,[z125,z11,z30,z2,z5,z6]),(0,[z47,z11,z689,z0,z3,z5]),(0,[z11,z0,z2,z1296,z5,z6]),(0,[z10,z11,z0,z5,z6,z284]),(0,[z10,z11,z0,z215,z5,z6]),(0,[z11,z0,z3,z6,z736,z246])],[(0,[z10,z150,z0,z2,z5,z63]),(0,[z19,z20,z30,z2,z5,z6]),(0,[z11,z0,z1297,z3,z5,z6])],[(0,[z11,z0,z2,z3,z6,z1298]),(0,[z0,z1,z2,z3,z983,z6]),(0,[z10,z11,z0,z975,z5,z6])],[(1,[z248,z11,z30,z2,z5]),(0,[z11,z30,z310,z2,z5,z6]),(0,[z81,z188,z2,z3,z6,z144]),(0,[z0,z2,z453,z5,z6,z219])],[(0,[z287,z21,z2,z3,z5,z6]),(0,[z287,z11,z30,z2,z5,z6]),(0,[z11,z0,z1090,z3,z5,z6]),(0,[z11,z31,z0,z2,z3,z265])],[(0,[z11,z0,z2,z1299,z3,z5]),(0,[z11,z0,z2,z854,z5,z6]),(0,[z11,z0,z2,z91,z692,z6]),(0,[z11,z23,z310,z2,z5,z6])],[(0,[z21,z0,z33,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z105]),(1,[z86,z419,z11,z3,z6]),(0,[z86,z47,z11,z30,z5,z6]),(0,[z0,z2,z3,z5,z6,z1300]),(0,[z88,z0,z49,z41,z5,z6]),(0,[z11,z2,z3,z5,z6,z1301])],[(0,[z20,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1302,z3,z6]),(0,[z11,z0,z1303,z2,z5,z6]),(0,[z11,z2,z420,z40,z3,z5]),(0,[z11,z0,z2,z3,z44,z192])],[(0,[z11,z0,z2,z3,z5,z1304]),(0,[z11,z257,z3,z5,z6,z601]),(0,[z11,z30,z2,z274,z5,z6]),(0,[z1305,z0,z2,z3,z5,z6])],[(0,[z11,z0,z2,z3,z1306,z5]),(0,[z11,z0,z2,z937,z5,z6]),(0,[z11,z30,z0,z5,z6,z1161]),(0,[z11,z30,z2,z474,z5,z6]),(0,[z342,z11,z30,z2,z5,z6]),(0,[z188,z0,z2,z3,z265,z5]),(0,[z1307,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z4,z5,z711])]],
   [[(0,[z69,z460,z2,z3,z5,z6]),(0,[z37,z541,z0,z2,z3,z5]),(0,[z205,z0,z1,z22,z5,z6]),(0,[z11,z30,z238,z2,z5,z6]),(0,[z47,z11,z30,z0,z5,z101]),(0,[z1308,z0,z2,z3,z5,z6])],[(0,[z311,z10,z11,z0,z2,z6]),(0,[z1309,z11,z0,z3,z5,z6])],[(0,[z11,z147,z2,z3,z5,z6]),(0,[z10,z11,z0,z2,z120,z6])],[(0,[z80,z0,z2,z8,z5,z6]),(0,[z412,z30,z0,z2,z5,z6]),(0,[z10,z0,z935,z2,z5,z6])],[(0,[z7,z422,z0,z3,z5,z6]),(0,[z1310,z11,z0,z3,z5,z6]),(0,[z21,z1311,z0,z2,z5,z6]),(0,[z196,z11,z30,z0,z5,z6])],[(0,[z11,z2,z3,z5,z6,z1312]),(0,[z1283,z0,z2,z3,z5,z6]),(0,[z1046,z0,z2,z3,z5,z6]),(0,[z88,z147,z2,z3,z5,z6]),(0,[z11,z15,z2,z123,z3,z5])],[(0,[z1313,z0,z2,z3,z5,z6]),(0,[z563,z0,z104,z3,z5,z185]),(1,[z11,z851,z0,z2,z3])],[(0,[z11,z1314,z0,z2,z5,z6]),(0,[z257,z404,z26,z3,z5,z6]),(0,[z563,z257,z0,z3,z5,z6]),(0,[z0,z33,z3,z5,z6,z83])],[(0,[z21,z30,z460,z2,z5,z6]),(0,[z1315,z11,z0,z2,z3,z6]),(0,[z86,z419,z11,z3,z5,z6]),(0,[z86,z563,z0,z3,z5,z6])],[(0,[z37,z10,z0,z2,z5,z73]),(0,[z10,z45,z0,z2,z5,z6])],[(0,[z19,z11,z2,z3,z5,z322]),(0,[z11,z0,z2,z1316,z5,z6]),(0,[z332,z11,z23,z0,z2,z5])],[(0,[z102,z0,z2,z3,z38,z6]),(0,[z1317,z0,z2,z3,z5,z6]),(0,[z11,z30,z0,z2,z415,z6]),(0,[z11,z0,z2,z1318,z3,z6]),(0,[z10,z11,z0,z33,z5,z6]),(0,[z11,z1319,z2,z3,z5,z6])],[(0,[z0,z1148,z2,z3,z5,z6])],[(0,[z502,z16,z2,z3,z5,z6]),(0,[z207,z233,z2,z36,z5,z6]),(0,[z81,z11,z2,z3,z265,z144]),(0,[z11,z0,z1033,z3,z5,z6]),(0,[z11,z2,z175,z3,z5,z159]),(0,[z11,z1320,z2,z3,z5,z6])],[(0,[z21,z0,z2,z98,z4,z5]),(0,[z86,z11,z3,z5,z677,z6]),(0,[z196,z11,z0,z3,z415,z6]),(0,[z11,z154,z0,z2,z3,z513]),(0,[z0,z2,z3,z1321,z5,z6])],[(0,[z141,z422,z0,z3,z5,z6]),(0,[z419,z11,z30,z0,z2,z6]),(0,[z342,z11,z2,z453,z5,z6])]],
   [[(0,[z0,z2,z3,z5,z1322,z6])],[(0,[z21,z0,z2,z71,z5,z6]),(0,[z0,z2,z3,z5,z63,z546]),(0,[z216,z0,z2,z469,z5,z6]),(0,[z0,z820,z149,z3,z5,z6]),(0,[z445,z257,z26,z3,z5,z6]),(0,[z1323,z0,z2,z3,z5,z6])],[(0,[z720,z11,z16,z2,z5,z6]),(0,[z366,z11,z233,z2,z5,z6]),(0,[z21,z0,z591,z3,z5,z6])],[(0,[z11,z1324,z0,z2,z3,z5]),(0,[z11,z0,z134,z2,z3,z252]),(0,[z0,z1325,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z143]),(0,[z81,z21,z2,z3,z6,z144]),(0,[z0,z1,z2,z453,z5,z6]),(0,[z11,z0,z2,z3,z44,z680]),(0,[z81,z11,z30,z2,z6,z144]),(0,[z30,z0,z2,z356,z5,z6]),(1,[z11,z2,z3,z6,z743]),(0,[z88,z0,z2,z40,z3,z5]),(0,[z1326,z342,z11,z2,z5,z6]),(0,[z11,z48,z0,z2,z3,z148])],[(0,[z11,z30,z16,z2,z5,z6])],[(0,[z43,z81,z11,z30,z2,z6]),(0,[z11,z2,z3,z5,z6,z1327]),(0,[z1328,z0,z2,z3,z5,z6]),(0,[z0,z1329,z2,z3,z5,z6])],[(0,[z751,z0,z2,z3,z5,z6]),(0,[z30,z1,z26,z2,z5,z6]),(0,[z11,z0,z1330,z3,z5,z6]),(0,[z177,z10,z11,z0,z2,z5]),(0,[z0,z1331,z2,z3,z5,z6]),(0,[z11,z0,z49,z40,z41,z5]),(0,[z210,z58,z0,z2,z6,z84]),(0,[z11,z0,z2,z98,z3,z171])],[(0,[z311,z182,z0,z2,z3,z6]),(0,[z939,z0,z2,z3,z5,z6]),(0,[z882,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z1332]),(0,[z10,z353,z0,z2,z5,z6]),(0,[z287,z11,z2,z437,z5,z6])],[(0,[z21,z0,z837,z2,z3,z5]),(0,[z325,z11,z30,z2,z5,z6]),(0,[z11,z1333,z2,z3,z5,z6]),(0,[z0,z3,z5,z6,z211,z728])],[(0,[z11,z0,z2,z1072,z5,z6]),(0,[z11,z0,z2,z3,z5,z1334]),(0,[z465,z0,z2,z3,z5,z63]),(0,[z269,z30,z0,z2,z5,z6]),(0,[z11,z1335,z0,z2,z5,z6]),(0,[z11,z0,z2,z5,z6,z1066]),(0,[z11,z0,z215,z4,z5,z6])],[(0,[z11,z0,z2,z1336,z5,z6]),(0,[z150,z20,z0,z2,z3,z5]),(0,[z11,z257,z26,z163,z5,z6]),(0,[z11,z30,z0,z5,z6,z1205]),(0,[z210,z2,z3,z5,z6,z261])],[(0,[z11,z0,z1337,z3,z5,z6]),(0,[z11,z1338,z2,z3,z5,z6]),(0,[z10,z445,z0,z2,z5,z6]),(0,[z1308,z30,z0,z2,z5,z6]),(0,[z1339,z0,z2,z3,z5,z6]),(0,[z11,z2,z3,z5,z6,z1340])],[(0,[z21,z0,z3,z5,z6,z164]),(0,[z426,z0,z2,z3,z38,z6]),(0,[z19,z184,z2,z3,z5,z46]),(0,[z852,z0,z215,z3,z5,z6])],[(0,[z311,z366,z11,z0,z2,z6]),(0,[z72,z30,z0,z1,z5,z6]),(0,[z86,z43,z81,z11,z3,z6]),(0,[z81,z11,z30,z2,z44,z6]),(0,[z11,z30,z2,z5,z6,z365]),(0,[z0,z2,z175,z3,z5,z219]),(0,[z11,z0,z2,z98,z5,z711])],[(0,[z11,z0,z2,z3,z1341,z6]),(0,[z70,z764,z2,z3,z5,z6]),(0,[z286,z0,z2,z3,z5,z73]),(0,[z11,z1342,z0,z2,z5,z6]),(0,[z11,z30,z2,z456,z5,z6]),(0,[z11,z30,z2,z553,z5,z6]),(0,[z43,z11,z0,z453,z5,z6])]],
   [[(0,[z0,z1,z2,z225,z5,z6]),(0,[z11,z2,z28,z854,z5,z6]),(0,[z11,z31,z2,z3,z6,z743]),(0,[z426,z31,z0,z2,z3,z6])],[(0,[z7,z311,z0,z2,z3,z6]),(0,[z21,z30,z0,z2,z5,z6]),(0,[z11,z30,z2,z5,z12,z6]),(0,[z614,z11,z30,z2,z5,z6]),(0,[z11,z0,z49,z425,z5,z6])],[(0,[z11,z0,z2,z1343,z5,z6]),(0,[z0,z1,z2,z437,z5,z6]),(0,[z11,z1344,z2,z3,z5,z6]),(0,[z11,z1345,z0,z2,z5,z6]),(0,[z11,z30,z0,z5,z6,z284]),(0,[z11,z30,z0,z215,z5,z6]),(0,[z11,z154,z48,z0,z2,z3])],[(0,[z182,z0,z282,z2,z3,z6]),(0,[z11,z0,z2,z1346,z3,z6]),(0,[z1347,z0,z2,z3,z5,z6])],[(0,[z194,z11,z30,z2,z5,z6]),(0,[z11,z30,z2,z387,z5,z6]),(0,[z11,z30,z2,z5,z388,z6]),(0,[z10,z11,z0,z2,z5,z1348]),(0,[z784,z0,z2,z3,z5,z6])],[(0,[z0,z2,z772,z8,z5,z6]),(0,[z11,z0,z303,z222,z2,z6]),(0,[z1349,z0,z2,z3,z5,z6]),(0,[z11,z58,z0,z2,z123,z84])],[(0,[z0,z2,z65,z173,z3,z5]),(0,[z1326,z11,z0,z2,z5,z6]),(0,[z909,z11,z0,z2,z5,z6]),(0,[z196,z11,z3,z5,z236,z6])],[(0,[z7,z0,z584,z2,z5,z6]),(0,[z102,z30,z0,z2,z38,z6]),(0,[z0,z2,z77,z5,z6,z314])],[(0,[z11,z16,z2,z447,z5,z6]),(0,[z11,z30,z396,z2,z5,z6]),(0,[z10,z269,z0,z2,z5,z6]),(0,[z10,z0,z2,z5,z6,z219]),(0,[z1350,z0,z2,z3,z5,z6])],[(0,[z521,z21,z0,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1351]),(0,[z10,z0,z2,z5,z6,z191])],[(0,[z422,z0,z3,z5,z6,z73]),(0,[z11,z0,z1004,z3,z5,z6]),(0,[z11,z0,z104,z221,z3,z5]),(0,[z1352,z0,z2,z3,z5,z6])],[(0,[z311,z11,z2,z28,z3,z6]),(0,[z11,z0,z1353,z3,z5,z6]),(0,[z59,z0,z1,z2,z3,z5]),(0,[z103,z30,z0,z2,z5,z6]),(0,[z1245,z0,z2,z3,z5,z6])],[(0,[z422,z182,z0,z3,z5,z6]),(0,[z21,z0,z2,z3,z5,z105]),(0,[z11,z1354,z0,z2,z3,z6]),(0,[z86,z11,z30,z425,z5,z6]),(0,[z0,z1355,z2,z3,z5,z6]),(0,[z1356,z11,z0,z2,z5,z6])],[(0,[z311,z422,z11,z0,z3,z6]),(0,[z11,z0,z3,z5,z6,z1357]),(0,[z21,z0,z2,z217,z5,z6]),(0,[z1358,z11,z0,z2,z5,z6]),(0,[z150,z0,z2,z3,z5,z927]),(0,[z0,z1359,z2,z3,z5,z6])],[(0,[z11,z0,z2,z1360,z5,z6]),(0,[z81,z11,z2,z3,z477,z6]),(0,[z0,z2,z65,z217,z5,z6]),(0,[z11,z30,z0,z2,z120,z6]),(0,[z11,z2,z5,z6,z159,z1216])],[(0,[z11,z0,z2,z1361,z5,z6]),(0,[z0,z1362,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z364]),(0,[z0,z1,z3,z5,z6,z92]),(1,[z0,z2,z3,z817,z6]),(0,[z234,z11,z0,z2,z5,z12]),(0,[z11,z59,z0,z49,z2,z5]),(0,[z1363,z0,z2,z3,z5,z6])]],
   [[(1,[z0,z820,z3,z5,z6]),(0,[z11,z0,z2,z3,z1364,z6]),(0,[z207,z0,z2,z772,z5,z6]),(0,[z11,z30,z2,z673,z5,z6]),(0,[z11,z0,z2,z1365,z5,z6]),(0,[z11,z0,z2,z1366,z5,z6]),(0,[z11,z30,z2,z206,z5,z6]),(0,[z81,z11,z2,z225,z6,z144]),(0,[z0,z2,z225,z5,z6,z143]),(0,[z412,z2,z3,z5,z6,z365]),(0,[z0,z2,z3,z171,z6,z191])],[(0,[z11,z0,z2,z3,z1023,z5]),(0,[z11,z13,z0,z2,z3,z624]),(0,[z10,z11,z0,z560,z2,z5]),(0,[z81,z11,z431,z2,z6,z144]),(0,[z19,z465,z0,z2,z3,z5]),(0,[z43,z11,z0,z2,z453,z6]),(1,[z47,z287,z11,z3,z5]),(0,[z58,z0,z2,z6,z83,z84])],[(0,[z11,z179,z0,z596,z5,z6]),(0,[z1367,z0,z2,z3,z5,z6]),(0,[z10,z20,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z415,z6]),(0,[z11,z0,z222,z3,z6,z266]),(1,[z43,z11,z0,z453,z6]),(0,[z1368,z0,z2,z3,z5,z6])],[(0,[z86,z177,z11,z0,z3,z5]),(0,[z10,z1369,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z40,z5]),(0,[z2,z420,z411,z3,z5,z6])],[(0,[z1370,z0,z2,z3,z5,z6]),(0,[z7,z0,z2,z672,z5,z6]),(0,[z0,z2,z3,z5,z6,z1371]),(0,[z19,z11,z30,z2,z5,z6]),(0,[z11,z30,z2,z5,z6,z1128]),(0,[z196,z19,z11,z0,z3,z5]),(0,[z1372,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1373,z5,z6])],[(0,[z0,z764,z2,z3,z5,z6]),(0,[z0,z1374,z2,z3,z5,z6]),(0,[z11,z58,z0,z2,z6,z84])],[(0,[z21,z30,z2,z5,z236,z6]),(0,[z10,z11,z240,z2,z5,z6]),(0,[z11,z0,z2,z77,z50,z6])],[(0,[z311,z0,z1,z2,z3,z6]),(0,[z11,z0,z2,z3,z6,z1375]),(0,[z1315,z21,z0,z2,z3,z6]),(0,[z86,z21,z30,z3,z5,z6]),(0,[z11,z0,z2,z1376,z5,z6]),(0,[z177,z189,z11,z0,z2,z5]),(0,[z11,z30,z700,z2,z5,z6]),(0,[z11,z30,z0,z33,z5,z6]),(0,[z10,z11,z0,z2,z175,z5]),(0,[z184,z0,z2,z3,z415,z6]),(0,[z11,z59,z147,z2,z3,z5])],[(0,[z0,z1,z2,z3,z265,z5]),(0,[z1,z2,z3,z5,z6,z159]),(0,[z7,z103,z0,z2,z5,z6]),(0,[z11,z2,z733,z3,z5,z6])],[(0,[z21,z23,z0,z2,z5,z60]),(0,[z11,z0,z2,z5,z6,z1377]),(0,[z285,z30,z0,z2,z5,z6]),(0,[z47,z11,z0,z2,z77,z5]),(0,[z11,z0,z2,z3,z44,z121])],[(0,[z11,z0,z2,z217,z120,z6]),(0,[z0,z2,z3,z5,z6,z1378]),(0,[z10,z11,z2,z5,z6,z159]),(0,[z231,z81,z11,z3,z6,z144]),(0,[z11,z23,z0,z215,z5,z60])],[(0,[z19,z30,z1,z2,z5,z6]),(0,[z11,z0,z303,z2,z5,z6]),(0,[z10,z465,z0,z2,z5,z6]),(0,[z1379,z0,z2,z3,z5,z6]),(0,[z1380,z11,z2,z3,z5,z6])],[(0,[z19,z1,z2,z3,z5,z46]),(0,[z11,z0,z2,z3,z1285,z6]),(0,[z11,z0,z49,z41,z5,z6]),(0,[z11,z3,z5,z6,z284,z261]),(0,[z11,z2,z3,z5,z105,z261])],[(0,[z11,z0,z2,z3,z1050,z6]),(0,[z11,z0,z2,z5,z6,z370]),(0,[z1350,z0,z2,z5,z6,z271]),(0,[z11,z0,z2,z1381,z5,z6]),(0,[z11,z23,z0,z215,z2,z5])],[(0,[z11,z30,z596,z16,z5,z6]),(0,[z311,z11,z30,z16,z2,z6]),(0,[z21,z0,z373,z3,z5,z6]),(0,[z1382,z0,z2,z3,z5,z6]),(0,[z1249,z0,z2,z3,z5,z6]),(0,[z11,z1383,z2,z3,z5,z6])],[(0,[z15,z1,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z1384]),(0,[z11,z0,z1385,z3,z5,z6])]],
   [[(0,[z184,z0,z303,z2,z5,z6])],[(0,[z269,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z270]),(0,[z11,z30,z31,z2,z87,z6]),(0,[z0,z1386,z2,z3,z5,z6]),(0,[z342,z11,z2,z3,z252,z5])],[(0,[z69,z203,z16,z2,z3,z5]),(0,[z342,z21,z2,z3,z5,z6]),(0,[z608,z11,z30,z2,z5,z6]),(0,[z11,z23,z0,z2,z3,z171])],[(0,[z11,z2,z3,z5,z6,z1387]),(0,[z0,z2,z3,z138,z5,z341]),(0,[z11,z30,z2,z610,z5,z6]),(0,[z0,z2,z1388,z3,z5,z6]),(0,[z1218,z0,z2,z3,z5,z6]),(0,[z0,z2,z1389,z3,z5,z6])],[(0,[z0,z1,z2,z3,z295,z6]),(0,[z11,z26,z414,z3,z5,z6])],[(0,[z311,z140,z0,z2,z3,z6]),(0,[z133,z0,z2,z3,z5,z6]),(0,[z947,z0,z2,z3,z5,z6]),(0,[z342,z11,z134,z2,z3,z6])],[(0,[z70,z702,z2,z3,z5,z6]),(0,[z86,z72,z11,z30,z5,z6]),(0,[z0,z1,z2,z3,z252,z5]),(0,[z11,z0,z2,z772,z5,z6]),(0,[z162,z0,z2,z3,z5,z73]),(0,[z86,z11,z217,z27,z5,z6]),(0,[z11,z257,z3,z5,z6,z313]),(0,[z631,z11,z30,z2,z5,z6]),(0,[z10,z11,z0,z5,z6,z266]),(0,[z11,z0,z2,z3,z5,z1198]),(0,[z11,z0,z215,z3,z5,z6])],[(0,[z140,z30,z2,z138,z5,z6]),(0,[z10,z21,z0,z149,z5,z6]),(0,[z11,z0,z2,z5,z6,z1390]),(0,[z0,z2,z3,z295,z63,z6]),(0,[z10,z1210,z0,z2,z5,z6])],[(0,[z21,z0,z2,z3,z5,z6]),(0,[z11,z0,z2,z1069,z5,z6]),(0,[z11,z1391,z0,z2,z3,z6]),(0,[z1392,z0,z2,z3,z5,z6]),(0,[z11,z310,z215,z3,z5,z6])],[(0,[z0,z2,z65,z3,z5,z6]),(0,[z86,z11,z30,z56,z5,z6]),(0,[z11,z30,z357,z2,z5,z6]),(0,[z10,z11,z580,z2,z5,z6]),(0,[z1393,z0,z2,z3,z5,z6]),(0,[z1394,z0,z2,z3,z5,z6]),(0,[z11,z23,z0,z2,z5,z711])],[(0,[z11,z0,z2,z3,z5,z1073]),(0,[z21,z218,z0,z2,z3,z6]),(0,[z21,z310,z2,z3,z5,z6]),(0,[z19,z37,z11,z30,z2,z5]),(0,[z11,z1395,z0,z2,z3,z5]),(0,[z11,z59,z0,z49,z41,z5]),(0,[z47,z0,z3,z5,z314,z101])],[(0,[z422,z0,z1,z3,z5,z6]),(0,[z11,z0,z2,z1396,z5,z6]),(0,[z1397,z11,z0,z2,z3,z6])],[(0,[z311,z21,z0,z2,z3,z6]),(0,[z426,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z44,z38,z63]),(0,[z11,z30,z612,z2,z5,z6])],[(0,[z177,z0,z1,z2,z3,z5]),(0,[z1398,z11,z0,z2,z5,z6]),(0,[z1399,z0,z2,z3,z5,z6]),(0,[z11,z30,z349,z2,z5,z6]),(0,[z231,z11,z31,z0,z3,z6]),(0,[z184,z13,z0,z2,z3,z5]),(0,[z11,z58,z2,z6,z261,z84]),(0,[z11,z0,z1400,z2,z5,z6])],[(0,[z11,z0,z1401,z3,z5,z6]),(0,[z11,z0,z2,z3,z624,z63]),(0,[z19,z11,z0,z2,z3,z624]),(0,[z11,z2,z420,z590,z5,z6]),(0,[z0,z2,z3,z5,z6,z1402])],[(0,[z10,z11,z0,z111,z2,z6]),(0,[z86,z81,z21,z3,z5,z6]),(0,[z86,z1,z27,z3,z5,z6]),(0,[z11,z0,z3,z5,z6,z266]),(0,[z0,z2,z3,z5,z6,z1206]),(0,[z43,z11,z0,z3,z6,z627])]],
   [[(0,[z21,z0,z2,z225,z5,z6]),(0,[z0,z2,z3,z5,z6,z314]),(0,[z0,z1,z3,z5,z6,z211]),(0,[z0,z2,z1403,z3,z5,z6]),(0,[z11,z0,z2,z1404,z5,z6]),(0,[z11,z215,z3,z5,z6,z153])],[(0,[z11,z0,z2,z3,z5,z1405]),(0,[z11,z1406,z2,z3,z5,z6]),(0,[z1407,z0,z2,z3,z5,z6]),(0,[z531,z80,z0,z2,z5,z6]),(0,[z10,z88,z0,z2,z5,z6]),(0,[z11,z0,z2,z1033,z5,z6]),(0,[z11,z23,z0,z2,z686,z5]),(0,[z285,z23,z0,z2,z5,z60])],[(0,[z21,z0,z111,z2,z3,z6]),(0,[z103,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1408]),(0,[z21,z0,z820,z3,z5,z6]),(0,[z86,z43,z11,z30,z5,z6]),(0,[z11,z26,z2,z518,z5,z6]),(0,[z0,z2,z1409,z3,z5,z6]),(0,[z10,z0,z2,z5,z6,z143]),(0,[z10,z11,z13,z2,z5,z236])],[(0,[z19,z11,z2,z3,z5,z260])],[(0,[z401,z11,z30,z2,z5,z6]),(0,[z1410,z0,z2,z3,z5,z6]),(0,[z184,z0,z3,z5,z6,z266]),(0,[z11,z0,z2,z40,z3,z5]),(0,[z11,z218,z59,z0,z2,z3]),(0,[z11,z154,z0,z2,z3,z662]),(0,[z0,z2,z3,z5,z6,z1411])],[(0,[z70,z0,z2,z3,z5,z341]),(0,[z11,z31,z2,z3,z87,z6]),(0,[z11,z0,z303,z5,z6,z266])],[(0,[z248,z20,z0,z2,z3,z5]),(0,[z0,z1,z2,z447,z5,z6]),(0,[z11,z0,z2,z1412,z5,z6]),(0,[z11,z30,z0,z2,z173,z5]),(0,[z11,z26,z2,z507,z5,z6]),(0,[z1413,z0,z2,z3,z5,z6]),(0,[z47,z287,z11,z2,z3,z5]),(1,[z11,z58,z0,z33,z6])],[(0,[z102,z269,z0,z2,z3,z6]),(0,[z0,z2,z3,z5,z927,z73]),(0,[z177,z11,z0,z2,z120,z3])],[(0,[z11,z179,z0,z203,z2,z5]),(0,[z11,z0,z2,z1414,z3,z5]),(0,[z11,z2,z1415,z3,z5,z6])],[(0,[z422,z140,z0,z3,z5,z6]),(0,[z70,z512,z2,z3,z5,z6]),(0,[z257,z0,z1091,z3,z5,z6]),(0,[z21,z2,z3,z5,z6,z153]),(0,[z86,z177,z11,z3,z5,z6]),(0,[z11,z0,z2,z5,z6,z1416]),(0,[z10,z11,z0,z222,z2,z6]),(0,[z11,z59,z0,z49,z5,z6])],[],[(0,[z422,z11,z0,z111,z3,z6]),(0,[z11,z30,z0,z2,z1318,z6]),(0,[z1417,z11,z0,z3,z5,z6]),(0,[z205,z11,z218,z0,z2,z6]),(0,[z11,z0,z2,z98,z539,z5]),(0,[z11,z851,z0,z2,z3,z192])],[(0,[z311,z0,z2,z36,z3,z6]),(0,[z11,z0,z2,z3,z5,z1418])],[(0,[z37,z0,z2,z3,z5,z699]),(0,[z21,z0,z2,z5,z6,z271]),(0,[z1419,z0,z2,z3,z5,z6]),(0,[z1088,z0,z3,z5,z6,z284])],[(0,[z11,z30,z2,z530,z5,z6]),(0,[z10,z11,z0,z2,z297,z6])],[(0,[z21,z0,z2,z3,z5,z364]),(0,[z0,z1,z2,z518,z5,z6]),(0,[z11,z30,z0,z2,z40,z5])]],
   [[(0,[z21,z0,z963,z2,z3,z6]),(0,[z285,z0,z2,z3,z5,z6]),(0,[z10,z11,z2,z420,z5,z6]),(0,[z1420,z0,z2,z3,z5,z6]),(0,[z0,z104,z3,z5,z185,z186])],[(0,[z21,z0,z485,z3,z5,z6]),(0,[z0,z2,z36,z5,z6,z293]),(0,[z0,z2,z1421,z3,z5,z6]),(0,[z1235,z11,z0,z3,z5,z6]),(0,[z133,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z1422,z6]),(0,[z1042,z0,z2,z3,z5,z6]),(0,[z11,z0,z1423,z2,z5,z6])],[(0,[z422,z0,z3,z5,z38,z6]),(0,[z248,z11,z30,z2,z5,z6]),(0,[z177,z21,z0,z2,z3,z5]),(0,[z11,z733,z27,z3,z5,z6]),(0,[z11,z0,z2,z217,z173,z5]),(1,[z103,z30,z2,z5,z6]),(0,[z11,z2,z28,z5,z6,z370]),(1,[z11,z218,z0,z49,z6]),(0,[z11,z2,z1424,z3,z5,z6]),(0,[z285,z310,z2,z3,z5,z6])],[(0,[z422,z11,z30,z2,z5,z6]),(0,[z11,z0,z1425,z2,z5,z6]),(0,[z19,z21,z30,z2,z5,z6]),(0,[z0,z1,z2,z507,z5,z6]),(0,[z11,z30,z2,z5,z6,z800]),(0,[z11,z30,z0,z2,z175,z5]),(0,[z10,z11,z0,z1085,z5,z6])],[(0,[z11,z30,z94,z2,z5,z6]),(0,[z233,z1,z2,z3,z5,z6]),(0,[z81,z11,z487,z2,z3,z6]),(0,[z11,z30,z568,z2,z5,z6])],[(0,[z531,z11,z30,z2,z5,z6]),(0,[z21,z233,z2,z3,z5,z6])],[(0,[z82,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z123,z3,z5]),(1,[z86,z177,z11,z3,z5]),(0,[z11,z30,z2,z5,z6,z159]),(0,[z10,z816,z0,z2,z5,z6]),(0,[z269,z2,z28,z3,z5,z6]),(0,[z1426,z0,z2,z3,z5,z6]),(1,[z47,z11,z0,z77,z5])],[(0,[z11,z0,z2,z3,z5,z1427]),(0,[z23,z0,z2,z5,z191,z60]),(0,[z11,z23,z0,z215,z5,z6])],[(0,[z529,z140,z30,z2,z5,z6]),(0,[z21,z0,z2,z173,z3,z5]),(0,[z43,z11,z30,z0,z6,z246]),(0,[z426,z30,z0,z2,z5,z6]),(0,[z11,z30,z2,z682,z5,z6])],[(0,[z11,z137,z2,z8,z5,z6]),(0,[z81,z269,z30,z2,z5,z6]),(0,[z11,z30,z229,z2,z5,z6])],[(0,[z11,z0,z3,z5,z6,z1428]),(0,[z21,z140,z30,z2,z5,z6]),(0,[z11,z0,z2,z1429,z3,z5]),(0,[z43,z342,z11,z2,z3,z6])],[(0,[z11,z0,z1430,z2,z5,z6]),(0,[z1431,z0,z2,z3,z5,z6]),(0,[z1432,z11,z0,z2,z3,z5]),(0,[z1433,z0,z2,z3,z5,z6])],[(0,[z43,z11,z681,z0,z3,z6])],[(0,[z1098,z0,z2,z3,z5,z6]),(0,[z58,z0,z1,z2,z6,z84]),(0,[z0,z2,z3,z5,z6,z1434])],[(0,[z0,z16,z2,z3,z295,z6]),(0,[z0,z222,z1,z2,z3,z6]),(0,[z10,z11,z2,z854,z5,z6]),(0,[z88,z2,z420,z3,z5,z6]),(0,[z11,z15,z3,z5,z6,z284]),(0,[z11,z0,z2,z3,z5,z711])],[(0,[z10,z11,z0,z2,z5,z6]),(0,[z311,z69,z16,z2,z3,z6]),(0,[z11,z0,z2,z1435,z5,z6]),(0,[z0,z1,z3,z5,z489,z6]),(0,[z188,z0,z560,z2,z3,z5]),(0,[z11,z0,z2,z1436,z5,z6]),(0,[z11,z49,z420,z41,z5,z6]),(0,[z0,z2,z123,z3,z5,z83])]],
   [[(0,[z21,z0,z288,z3,z5,z6]),(0,[z1181,z0,z2,z3,z5,z6])],[(0,[z11,z30,z506,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z1437]),(0,[z11,z58,z0,z2,z6,z68]),(0,[z11,z2,z61,z3,z6,z153]),(0,[z11,z0,z2,z1438,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1439]),(0,[z177,z9,z0,z2,z3,z5]),(0,[z11,z0,z2,z4,z5,z670]),(0,[z0,z1440,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1441]),(0,[z417,z0,z2,z3,z5,z6]),(0,[z419,z0,z2,z65,z3,z6]),(0,[z11,z0,z2,z1442,z5,z6])],[],[(0,[z69,z596,z16,z3,z5,z6]),(0,[z11,z30,z26,z2,z5,z6]),(0,[z11,z1443,z0,z2,z3,z5]),(0,[z11,z269,z30,z2,z5,z6]),(0,[z1444,z0,z2,z3,z5,z6])],[(0,[z468,z16,z2,z3,z5,z6]),(0,[z21,z0,z2,z3,z252,z5]),(0,[z11,z0,z2,z3,z5,z940])],[(0,[z140,z764,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z6,z1445]),(0,[z195,z30,z0,z2,z5,z6]),(0,[z103,z2,z28,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z1348]),(0,[z412,z0,z2,z437,z5,z6]),(0,[z0,z2,z3,z5,z6,z1446])],[(0,[z21,z0,z2,z3,z999,z6]),(0,[z11,z2,z3,z5,z6,z1447])],[(0,[z11,z0,z2,z3,z5,z1214]),(0,[z11,z0,z3,z5,z6,z1448]),(0,[z37,z468,z0,z2,z3,z5]),(0,[z10,z11,z0,z2,z822,z6]),(0,[z19,z11,z2,z3,z415,z46])],[(0,[z11,z0,z2,z1449,z5,z6]),(0,[z1174,z11,z30,z0,z2,z6]),(0,[z11,z0,z2,z3,z6,z1450]),(0,[z11,z147,z49,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z1451])],[(0,[z11,z30,z0,z111,z2,z6]),(0,[z11,z1452,z2,z3,z5,z6]),(0,[z11,z0,z2,z1453,z5,z6]),(0,[z11,z0,z49,z472,z5,z6])],[(0,[z529,z140,z2,z3,z5,z6]),(0,[z11,z30,z2,z648,z5,z6]),(0,[z11,z30,z199,z2,z5,z6]),(0,[z11,z2,z3,z5,z6,z261]),(0,[z11,z59,z0,z2,z239,z3])],[(0,[z422,z11,z28,z3,z5,z6]),(0,[z81,z11,z560,z2,z3,z144]),(0,[z1454,z11,z2,z3,z5,z6])],[(0,[z1455,z0,z2,z3,z5,z6]),(0,[z11,z1311,z0,z2,z5,z6]),(0,[z37,z0,z2,z3,z5,z341]),(0,[z81,z11,z0,z2,z3,z265]),(0,[z1456,z11,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z44,z128]),(0,[z1457,z0,z2,z3,z5,z6])],[(0,[z193,z16,z2,z3,z5,z6]),(0,[z11,z0,z2,z3,z5,z927]),(0,[z11,z0,z2,z3,z5,z1458]),(0,[z11,z20,z30,z2,z5,z6]),(0,[z43,z0,z3,z6,z219,z246])]],
   [[(0,[z0,z1,z2,z352,z5,z6]),(0,[z11,z1459,z0,z2,z3,z6]),(0,[z11,z0,z2,z1253,z5,z6])],[(0,[z436,z11,z0,z326,z5,z6])],[(0,[z7,z366,z0,z2,z5,z6]),(0,[z11,z1460,z0,z2,z3,z6]),(0,[z427,z94,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z63,z341]),(0,[z19,z11,z30,z2,z5,z260]),(0,[z82,z30,z0,z2,z5,z6]),(0,[z11,z697,z30,z2,z5,z6]),(0,[z30,z0,z2,z5,z6,z83]),(0,[z11,z13,z2,z3,z5,z236]),(0,[z19,z11,z303,z2,z5,z46]),(0,[z287,z11,z2,z3,z50,z6])],[(0,[z874,z0,z2,z3,z5,z6]),(0,[z0,z2,z867,z590,z5,z6]),(0,[z10,z188,z0,z2,z5,z6]),(0,[z11,z2,z3,z50,z6,z365])],[(0,[z11,z0,z2,z1461,z3,z5]),(0,[z1462,z0,z2,z3,z5,z6]),(0,[z1463,z11,z0,z2,z3,z6]),(0,[z205,z11,z0,z5,z6,z640])],[(0,[z10,z0,z828,z2,z5,z6]),(0,[z731,z11,z0,z2,z5,z6]),(0,[z10,z11,z0,z2,z843,z6]),(0,[z10,z417,z0,z2,z5,z6]),(0,[z231,z0,z3,z5,z6,z143]),(0,[z11,z218,z0,z49,z3,z6])],[(0,[z21,z0,z203,z2,z3,z5]),(0,[z21,z0,z2,z447,z5,z6]),(0,[z182,z0,z2,z3,z327,z6]),(0,[z102,z0,z2,z3,z817,z6]),(0,[z10,z11,z0,z2,z5,z364]),(0,[z19,z10,z11,z2,z5,z46])],[(0,[z7,z30,z16,z2,z5,z6]),(0,[z21,z0,z2,z453,z5,z6]),(0,[z11,z154,z48,z30,z0,z2]),(0,[z11,z0,z2,z112,z5,z6])],[(0,[z1464,z11,z2,z3,z5,z6]),(0,[z10,z80,z30,z2,z5,z6]),(0,[z287,z11,z2,z77,z5,z6]),(0,[z11,z0,z2,z98,z4,z5])],[(0,[z11,z1240,z2,z3,z5,z6]),(0,[z10,z11,z2,z318,z5,z6]),(0,[z11,z0,z2,z3,z1465,z5]),(0,[z86,z10,z11,z27,z5,z6]),(0,[z0,z1466,z2,z3,z5,z6])],[(0,[z11,z0,z2,z984,z5,z6]),(0,[z1369,z0,z2,z3,z5,z6]),(0,[z342,z11,z3,z56,z5,z6]),(0,[z287,z11,z3,z5,z185,z6])],[(0,[z11,z0,z2,z71,z5,z6]),(0,[z21,z30,z0,z1,z5,z6])],[(0,[z630,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z50,z6]),(0,[z11,z30,z0,z2,z1060,z5]),(0,[z1467,z0,z2,z3,z5,z6]),(0,[z47,z11,z0,z3,z5,z940])],[(0,[z11,z0,z2,z3,z6,z1171]),(0,[z0,z2,z3,z138,z6,z577]),(0,[z581,z0,z2,z3,z38,z6]),(0,[z11,z0,z2,z3,z5,z1468]),(0,[z193,z0,z584,z2,z5,z6])],[(0,[z248,z182,z0,z2,z3,z5]),(0,[z11,z30,z569,z2,z5,z6]),(0,[z7,z0,z2,z469,z5,z6]),(0,[z0,z1,z2,z61,z3,z6]),(0,[z11,z0,z2,z1469,z3,z6]),(0,[z11,z0,z2,z1470,z5,z6]),(0,[z0,z2,z3,z5,z6,z1471]),(0,[z1472,z0,z2,z3,z5,z6]),(0,[z11,z1473,z2,z3,z5,z6])],[(0,[z30,z16,z1,z2,z5,z6]),(0,[z417,z30,z0,z2,z5,z6]),(0,[z11,z0,z2,z3,z1474,z6]),(0,[z11,z0,z1033,z41,z5,z6]),(0,[z205,z11,z147,z2,z5,z6]),(0,[z1475,z0,z2,z3,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 484) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 484).take 473) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 957).take 477) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1434).take 97) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1531)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [484, 473, 477, 97] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 79).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 79).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 167).take 78).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 245).take 78).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 323).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 412).take 78).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 490).take 22).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [79, 88, 78, 78, 89, 78, 22] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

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

end PEqualNP.Outside.L_meta_91444

theorem PEqualNP.Outside.L_meta_91444 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901267968 * 2 ^ 32 + 3363864576) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901267968 * 2 ^ 32 + 3363864576) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91444.solve