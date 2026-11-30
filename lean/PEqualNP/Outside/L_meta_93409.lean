import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93409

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
  Nat.testBit (3903367296 * 2 ^ 32 + 3901261824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x80053b3b7075b6d2#64 ++ 0x020014ecedc1d6db#64 ++ 0xef0ffffff0ffffdf#64 ++ 0xbfbc3fffffc3ffff#64 : BitVec 256),
   (0x41728585b70adb49#64 ++ 0x0105ca1616dc2b6d#64 ++ 0x7ff38787ff0fffef#64 ++ 0xcdffce1e1ffc3fff#64 : BitVec 256),
   (0x22b8d8d8dbb38e07#64 ++ 0x508ae363636ece38#64 ++ 0xbbfcf8f8fff38e35#64 ++ 0x76eff3e3e3ffce38#64 : BitVec 256),
   (0x17df00ee0ddc0d80#64 ++ 0xc85f7c03b8377036#64 ++ 0xd7ff00ff0ffc0ff9#64 ++ 0xe75ffc03fc3ff03f#64 : BitVec 256),
   (0x0fefee000eef6000#64 ++ 0x383fbfb8003bbd80#64 ++ 0x1bffff000ffff03e#64 ++ 0x786ffffc003fffc0#64 : BitVec 256),
   (0xfcfff7f7e0000000#64 ++ 0x07f3ffdfdf800000#64 ++ 0xe2fffffff0000000#64 ++ 0x7f8bffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0fefee000eef6000 0x383fbfb8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1 : W := mkw 0x17df00ee0ddc0d80 0xc85f7c03b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z2 : W := mkw 0x1fffeec40fef6900 0xf87fffbb103fbda4 0x1bffff000ffff03e 0x786ffffc003fffc0

def z3 : W := mkw 0x22b8d8d8dbb38e07 0x508ae363636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z4 : W := mkw 0x41728585b70adb49 0x0105ca1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z5 : W := mkw 0x80053b3b7075b6d2 0x020014ecedc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z6 : W := mkw 0xfcfff7f7e0000000 0x07f3ffdfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z7 : W := mkw 0xa020fb11f223b257 0x128083ec47c88ec9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z8 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z9 : W := mkw 0x20b8d0d0c0000000 0x0082e34343000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z10 : W := mkw 0x40728585a0000000 0x0101ca1616800000 0x62f38787f0000000 0x4d8bce1e1fc00000

def z11 : W := mkw 0x8005333360000000 0x020014cccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z12 : W := mkw 0x020008081bb38e07 0x50080020206ece38 0x190000000ff38e35 0x00640000003fce38

def z13 : W := mkw 0x07cf00000ccc0000 0x081f3c0000333000 0x13ff00000ffc0038 0x604ffc00003ff000

def z14 : W := mkw 0x5fffefefbfffffc9 0xf97fffbfbeffffff 0xffffffffffffffff 0xffffffffffffffff

def z15 : W := mkw 0x501001efb1109fc9 0xc1404007bec4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z16 : W := mkw 0x168d006a08d40480 0xc85a3401a8235012 0x800c007800f00010 0x22003001e003c000

def z17 : W := mkw 0x40208501b202d249 0x0100821406c80b49 0x28008700f003f006 0x08a0021c03c00fc0

def z18 : W := mkw 0x55ff85e7b70adb49 0x0157fe179edc2b6d 0xffff87ffff0fffef 0xeffffe1ffffc3fff

def z19 : W := mkw 0x2ab8fed8dbb3ee07 0x70aae3fb636ecfb8 0xbbfcfff8fff3fe37 0x7eeff3ffe3ffcff8

def z20 : W := mkw 0xf0b8d1f7e0000000 0x07c2e347df800000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z21 : W := mkw 0x0e8d6a0008e52000 0x383a35a800239480 0x000c780000f00010 0x300031e00003c000

def z22 : W := mkw 0xbceff67240000000 0x06f3bfd9c9000000 0x82ffff7800000000 0x7a0bfffde0000000

def z23 : W := mkw 0xa2bdfbfbfbf7bed7 0x528af7efefefdefb 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x43728d8dbfbbdf4f 0x510dca3636feef7d 0x7ff38787ffffffff 0xcdffce1e1fffffff

def z25 : W := mkw 0xfdfff7f7f70adb49 0x07f7ffdfdfdc2b6d 0xffffffffff0fffef 0xfffffffffffc3fff

def z26 : W := mkw 0x00052a0000652000 0x000014a800019480 0x0b0fff0000fff01e 0x382c3ffc0003ffc0

def z27 : W := mkw 0x0feac4000e8a4000 0x383fab10003a2900 0x10f000000f000020 0x4043c000003c0000

def z28 : W := mkw 0x8000193b7075b6d2 0x02000064edc1d6db 0xed0000fff0ffffdf 0x87b40003ffc3ffff

def z29 : W := mkw 0xe825f733e0000000 0x07a097dccf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z30 : W := mkw 0x0000181850318602 0x000000606140c618 0xab0cf8f8f0f38e15 0x36ac33e3e3c3ce38

def z31 : W := mkw 0x41728484870a4909 0x0105ca12121c2924 0x10f000000f000020 0x4043c000003c0000

def z32 : W := mkw 0x000008081075b6d2 0x000000202041d6db 0x0d00000000ffffdf 0x803400000003ffff

def z33 : W := mkw 0x17df2aee0dfd2d80 0xc85f7cabb837f4b6 0xdfffffff0fffffff 0xff7ffffffc3fffff

def z34 : W := mkw 0x8000113b701096d2 0x02000044edc0425b 0xe40000fff0000fc1 0x87900003ffc0003f

def z35 : W := mkw 0x77ffddffffffdfcf 0xd9dfff77ffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z36 : W := mkw 0x15470026044c0180 0x88551c0098113006 0x44030007000c01c8 0x81100c001c003007

def z37 : W := mkw 0xe8b8f7d1e0000000 0x07a2e3df47800000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z38 : W := mkw 0x23b8d8d8dfff8f87 0xd88ee363637ffe3e 0xbffcf8f8ffff8ffd 0xf6fff3e3e3fffe3f

def z39 : W := mkw 0x60fad5d5e0000000 0x0183eb5757800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z40 : W := mkw 0x63faddddffbbdf4f 0x518feb7777feef7d 0xffffffffffffffff 0xffffffffffffffff

def z41 : W := mkw 0x01000000170adb49 0x00040000005c2b6d 0x1d0000000f0fffef 0x80740000003c3fff

def z42 : W := mkw 0x0000080800752492 0x000000202001d492 0x0000000000f00010 0x000000000003c000

def z43 : W := mkw 0x95472327244c31d0 0x8a551c8c9c9130c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z44 : W := mkw 0xbcbdf2f2c0000000 0x06f2f7cbcb000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z45 : W := mkw 0x8005323240000000 0x020014c8c9000000 0x800c787800000000 0x320031e1e0000000

def z46 : W := mkw 0xa0153bfbf175bed7 0x428054efefc5d6fb 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z47 : W := mkw 0x4d472705244c7148 0x29351c9c149131c5 0x44030707000c71ca 0x89100c1c1c0031c7

def z48 : W := mkw 0x8d472723244c70d0 0x2a351c9c8c9131c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z49 : W := mkw 0x07efc8000eef0000 0x181fbf20003bbc00 0x1bfff8000fff803c 0x706fffe0003ffe00

def z50 : W := mkw 0x97df3afe4dfd2d92 0xca5f7cebf937f4b6 0xd7ff78ff0ffc0ff9 0xf75ffde3fc3ff03f

def z51 : W := mkw 0x01000808177fffdb 0x00040020205dffff 0x1d0000000fffffff 0x80740000003fffff

def z52 : W := mkw 0x0fefee001feffb49 0x383fbfb8007fbfed 0x1fffff000fffffff 0xf87ffffc003fffff

def z53 : W := mkw 0x1fffeeee0fff6d80 0xf87fffbbb83ffdb6 0xdfffffff0fffffff 0xff7ffffffc3fffff

def z54 : W := mkw 0x201010d8d1108e07 0x4080404363444238 0xa00000f8f0000e01 0x06800003e3c00038

def z55 : W := mkw 0x2ffffed8dfffee07 0x78bffffb637fffb8 0xbbfffff8fffffe3f 0x7eefffffe3fffff8

def z56 : W := mkw 0xa2b8d9fbfbb39ed7 0x528ae367efeece7b 0xfffcf8fffff38ff5 0xf7fff3e3ffffce3f

def z57 : W := mkw 0x1fefee6a0eff6480 0xf87fbfb9a83bfd92 0x9bffff780ffff03e 0x7a6ffffde03fffc0

def z58 : W := mkw 0x0b20ee000eef6000 0x382c83b8003bbd80 0x1900ff000ffff03e 0x186403fc003fffc0

def z59 : W := mkw 0x4142050524085148 0x0105081414902145 0x44030707000c71ca 0x89100c1c1c0031c7

def z60 : W := mkw 0x80052323204430d0 0x0200148c8c8110c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z61 : W := mkw 0x0f472e000eef6000 0x383d1cb8003bbd80 0x190307000ffff03e 0x08640c1c003fffc0

def z62 : W := mkw 0x0000000811108e07 0x4000000020444238 0x0000000000000e01 0x0000000000000038

def z63 : W := mkw 0xfcfff7f7e04430d0 0x07f3ffdfdf8110c3 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z64 : W := mkw 0x82053b3b7bf7bed7 0x520814ecedefdefb 0xff0fffffffffffff 0xbffc3fffffffffff

def z65 : W := mkw 0xbc8d727240000000 0x06f235c9c9000000 0x800c787800000000 0x320031e1e0000000

def z66 : W := mkw 0x029800c809900c00 0x400a600320264030 0x93fc00f80ff00e31 0x664ff003e03fc038

def z67 : W := mkw 0x101000ee01100d80 0xc0404003b8044036 0xc40000ff00000fc1 0x87100003fc00003f

def z68 : W := mkw 0x2020d810d2238207 0x1080836043488e08 0x2800f800f0038004 0x10a003e003c00e00

def z69 : W := mkw 0x40100185b1009b49 0x0100400616c4026d 0x64000087f0000fc1 0x859000021fc0003f

def z70 : W := mkw 0x41100185b70adb49 0x0104400616dc2b6d 0x7d000087ff0fffef 0x85f400021ffc3fff

def z71 : W := mkw 0x4152058525085948 0x0105481614942165 0x57f307870f0c7feb 0xcd5fcc1e1c3c31ff

def z72 : W := mkw 0xe820f711e0000000 0x07a083dc47800000 0x2000ff00f0000000 0x188003fc03c00000

def z73 : W := mkw 0xfffff7ffeddc0d80 0xcfffffdfffb77036 0xf7fffffffffc0ff9 0xffdffffffffff03f

def z74 : W := mkw 0x7fffc4ee8ddc0d80 0xcdffff13ba377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z75 : W := mkw 0x2000105840100406 0x4080004161004010 0x8000007800000000 0x02000001e0000000

def z76 : W := mkw 0x80052b23206530d0 0x020014ac8c8194c3 0x4f0fff0700fff1de 0xb93c3ffc1c03ffc7

def z77 : W := mkw 0x0005002a00540480 0x00001400a8015012 0xc70f00ff00fc0fd9 0xa71c3c03fc03f03f

def z78 : W := mkw 0x14df00e600000000 0x00537c0398000000 0xc2ff00ff00000000 0x670bfc03fc000000

def z79 : W := mkw 0x20b8c0c080000000 0x0082e30302000000 0x00f0000000000000 0x4003c00000000000

def z80 : W := mkw 0x0288000008800000 0x000a200000220000 0x13fc00000ff00030 0x604ff000003fc000

def z81 : W := mkw 0x0200000808d40480 0xc808000020235012 0x0000000000f00010 0x000000000003c000

def z82 : W := mkw 0x0000010130009240 0x0000000404c00249 0x6f038787f00fffcf 0x8dbc0e1e1fc03fff

def z83 : W := mkw 0x2288585848b10406 0x508a21616122c410 0x800c787800f00010 0x320031e1e003c000

def z84 : W := mkw 0x22b8d0d0cb820805 0x508ae343432e0820 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z85 : W := mkw 0x0000002a00100480 0x00000000a8004012 0xc40000ff00000fc1 0x87100003fc00003f

def z86 : W := mkw 0x0000080810318602 0x000000202040c618 0x0900000000f38e15 0x002400000003ce38

def z87 : W := mkw 0xbc8d7a7a40752492 0x06f235e9e901d492 0x800c787800f00010 0x320031e1e003c000

def z88 : W := mkw 0xdcefe72720000000 0x0773bf9c9c800000 0x42ffff0700000000 0x790bfffc1c000000

def z89 : W := mkw 0xdd472727244c0180 0x8f751c9c9c913006 0x44030707000c01c8 0x89100c1c1c003007

def z90 : W := mkw 0x0fffee809fefea01 0x383fffba027fbfa8 0x3bffff80fffffe3f 0x7ceffffe03fffff8

def z91 : W := mkw 0x0200000809900c00 0x4008000020264030 0x110000000ff00e31 0x00440000003fc038

def z92 : W := mkw 0x0000010120000000 0x0000000404800000 0x62038787f0000000 0x0d880e1e1fc00000

def z93 : W := mkw 0x7cfac5c5a0000000 0x05f3eb1716800000 0x62f38787f0000000 0x4d8bce1e1fc00000

def z94 : W := mkw 0xfdfff7f7e44c0180 0x8ff7ffdfdf913006 0xe6fffffff00c01c8 0xff9bffffffc03007

def z95 : W := mkw 0x0100000005080900 0x0004000000142024 0x150000000f0c0fe9 0x80540000003c303f

def z96 : W := mkw 0x17da00c40d880900 0xc85f680310362024 0x10f000000f000020 0x4043c000003c0000

def z97 : W := mkw 0x80003b117021b252 0x020000ec45c086c9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z98 : W := mkw 0x101000c401000900 0xc040400310040024 0x0000000000000000 0x0000000000000000

def z99 : W := mkw 0x0020800002020000 0x0000820000080800 0x1bf080000f038024 0x406fc200003c0e00

def z100 : W := mkw 0x23fadcd8dfbbce07 0x508feb73637eef38 0xbbfffff8fffffe3f 0x7eefffffe3fffff8

def z101 : W := mkw 0x01628400060a4000 0x00058a1000182900 0x10f000000f000020 0x4043c000003c0000

def z102 : W := mkw 0x0fffeec80fff6c00 0x783fffbb203ffdb0 0x9bfffff80ffffe3f 0x7e6fffffe03ffff8

def z103 : W := mkw 0x030000081fdedfc9 0xc80c0000207f7b7f 0x1d0000000fffffff 0x80740000003fffff

def z104 : W := mkw 0x417785afb75edfc9 0x0105de16bedd7b7f 0xffff87ffffffffff 0xeffffe1fffffffff

def z105 : W := mkw 0x0000080012238207 0x1000002000488e08 0x0800000000038004 0x0020000000000e00

def z106 : W := mkw 0xdc47272720000000 0x07711c9c9c800000 0x4003070700000000 0x09000c1c1c000000

def z107 : W := mkw 0x07cf002a0cdc0480 0x081f3c00a8337012 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z108 : W := mkw 0x01628400170adb49 0x00058a10005c2b6d 0x1ff387000f0fffef 0xc87fce1c003c3fff

def z109 : W := mkw 0x37fac0c48f8a0905 0xd8dfeb03123e2824 0x10f000000f000020 0x4043c000003c0000

def z110 : W := mkw 0x800523233044b2d0 0x0200148c8cc112cb 0x6f038787f00fffcf 0x8dbc0e1e1fc03fff

def z111 : W := mkw 0x22b8c0c08b820805 0x508ae303022e0820 0x10f000000f000020 0x4043c000003c0000

def z112 : W := mkw 0xfefff7f7eb820805 0x57fbffdfdfae0820 0xf2ffffffff000020 0x7fcbfffffffc0000

def z113 : W := mkw 0xfefffffffbb38e07 0x57fbffffffeece38 0xfbfffffffff38e35 0x7fefffffffffce38

def z114 : W := mkw 0x030008000eef6000 0x380c0020003bbd80 0x190000000ffff03e 0x00640000003fffc0

def z115 : W := mkw 0xf01011f7e0000000 0x07c04047df800000 0xe00000fff0000000 0x07800003ffc00000

def z116 : W := mkw 0x34ffd0f6c0000000 0x00d3ff43db000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z117 : W := mkw 0x4042050520000000 0x0101081414800000 0x4003070700000000 0x09000c1c1c000000

def z118 : W := mkw 0x01628400060a4000 0x00058a1000182900 0x1bf387000f0ff02e 0x486fce1c003c3fc0

def z119 : W := mkw 0x1000002600000180 0x8040000098000006 0x44000007000001c0 0x811000001c000007

def z120 : W := mkw 0x029800c009800800 0x400a600300260020 0x10f000000f000020 0x4043c000003c0000

def z121 : W := mkw 0x0fefee2a0eff6480 0x383fbfb8a83bfd92 0xdfffffff0fffffff 0xff7ffffffc3fffff

def z122 : W := mkw 0x0030808093028a01 0x0000c202024c0a28 0x3bf08080ff038e25 0x44efc20203fc0e38

def z123 : W := mkw 0xd7ffbfffffffffdb 0xcb5ffeffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z124 : W := mkw 0x000000001202d249 0x0000000000480b49 0x080000000003f006 0x0020000000000fc0

def z125 : W := mkw 0x968d3a7a48f52492 0xca5a34e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z126 : W := mkw 0x8fefff3b7efff6d2 0x3a3fbffcedfbffdb 0xffffffffffffffff 0xffffffffffffffff

def z127 : W := mkw 0x2ffadcd8dfbbce07 0x78bfeb73637eef38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z128 : W := mkw 0x0152008405080900 0x0005480210142024 0x10f000000f000020 0x4043c000003c0000

def z129 : W := mkw 0x0fcf6a000ced2000 0x383f3da80033b480 0x13ff78000ffc0038 0x704ffde0003ff000

def z130 : W := mkw 0x97df3bff7dfdbfd2 0xca5f7ceffdf7f6ff 0xffffffffffffffff 0xffffffffffffffff

def z131 : W := mkw 0x8fefff117eeff252 0x3a3fbffc45fbbfc9 0x3bffff00fffff03e 0x78effffc03ffffc0

def z132 : W := mkw 0x5c42040400000000 0x0571081010000000 0x0000000000000000 0x0000000000000000

def z133 : W := mkw 0x80053a3a40752492 0x020014e8e901d492 0x800c787800f00010 0x320031e1e003c000

def z134 : W := mkw 0x517285efb71adfc9 0xc145ca17bedc6b7f 0xfff387ffff0fffef 0xcfffce1ffffc3fff

def z135 : W := mkw 0x7cfad4d4c0000000 0x05f3eb5353000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z136 : W := mkw 0x05470000044c0000 0x08151c0000113000 0x00030000000c0008 0x00000c0000003000

def z137 : W := mkw 0x83053b3b7dfdbfd2 0xca0c14ecedf7f6ff 0xff0fffffffffffff 0xbffc3fffffffffff

def z138 : W := mkw 0x030000000e8a4000 0x380c0000003a2900 0x100000000f000020 0x00400000003c0000

def z139 : W := mkw 0x41728585b70adb49 0x0105ca1616dc2b6d 0x38f08700ff03f026 0x48e3c21c03fc0fc0

def z140 : W := mkw 0xf01011fff1108e07 0x47c04047ffc44238 0xe00000fff0000e01 0x07800003ffc00038

def z141 : W := mkw 0x80053333604430d0 0x020014cccd8110c3 0xe60ffffff00c71ca 0xbf983fffffc031c7

def z142 : W := mkw 0x41728d8db77fffdb 0x0105ca3636ddffff 0x7ff38787ffffffff 0xcdffce1e1fffffff

def z143 : W := mkw 0x4142040404084108 0x0105081010102104 0x0000000000000000 0x0000000000000000

def z144 : W := mkw 0x0feacc000eab4000 0x383fab30003aad00 0x1bfcf8000ff38034 0x706ff3e0003fce00

def z145 : W := mkw 0x41628501b60ad249 0x01058a1406d82b49 0x3bf38700ff0ff02e 0x48efce1c03fc3fc0

def z146 : W := mkw 0x41728585b70adb49 0x0105ca1616dc2b6d 0x74f00087ff000fe1 0xc5d3c0021ffc003f

def z147 : W := mkw 0x15df00e6044c0180 0x88577c0398113006 0xc6ff00ff000c01c8 0xe71bfc03fc003007

def z148 : W := mkw 0x4fffef85bfeffb49 0x393fffbe16ffbfed 0x7fffff87ffffffff 0xfdfffffe1fffffff

def z149 : W := mkw 0x0feaee000eab6000 0x383fabb8003aad80 0x18f0ff000f03f026 0x5863c3fc003c0fc0

def z150 : W := mkw 0x41728585a70a4909 0x0105ca16169c2924 0x72f38787ff000020 0x4dcbce1e1ffc0000

def z151 : W := mkw 0x02a8c8000aa30000 0x100aa320002a8c00 0x1bfcf8000ff38034 0x706ff3e0003fce00

def z152 : W := mkw 0xf01533f7e0000000 0x07c054cfdf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z153 : W := mkw 0x40728585b202d249 0x0101ca1616c80b49 0x6af38787f003f006 0x4dabce1e1fc00fc0

def z154 : W := mkw 0xfffffffffdfdbfd2 0xcffffffffff7f6ff 0xffffffffffffffff 0xffffffffffffffff

def z155 : W := mkw 0xfcfffff7f021b252 0x07f3ffffdfc086c9 0xeafffffff003f006 0x7fabffffffc00fc0

def z156 : W := mkw 0x02b8c8809ba38a01 0x100ae322026e8e28 0x3bfcf880fff38e35 0x74eff3e203ffce38

def z157 : W := mkw 0x22b8c8c08ba30805 0x508ae323022e8c20 0x1bfcf8000ff38034 0x706ff3e0003fce00

def z158 : W := mkw 0x7cffc4e680000000 0x05f3ff139a000000 0xc2ff00ff00000000 0x670bfc03fc000000

def z159 : W := mkw 0x22b8d0d8c9900c00 0x408ae34363264030 0xb3fcf8f8fff00e31 0x76cff3e3e3ffc038

def z160 : W := mkw 0x80053b3b607534d2 0x020014eced81d4d3 0xc40f7f7f00fc71da 0xbb103dfdfc03f1c7

def z161 : W := mkw 0xe3ffffffffffffdf 0x538fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z162 : W := mkw 0xffffffffffbbdf4f 0x57fffffffffeef7d 0xffffffffffffffff 0xffffffffffffffff

def z163 : W := mkw 0xa28d7a7a48f52496 0x528a35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z164 : W := mkw 0x40728585b0009240 0x0101ca1616c00249 0x6ff38787f00fffcf 0xcdbfce1e1fc03fff

def z165 : W := mkw 0x00308181b3029a41 0x0000c20606cc0a69 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z166 : W := mkw 0x0820ee0002236000 0x302083b800088d80 0x0800ff000003f006 0x182003fc00000fc0

def z167 : W := mkw 0x030008081fffee07 0x780c0020207fffb8 0x190000000ffffe3f 0x00640000003ffff8

def z168 : W := mkw 0x37ffd8fedfff8f87 0xd8dfff63fb7ffe3e 0xfffff8ffffff8ffd 0xf7ffffe3fffffe3f

def z169 : W := mkw 0xdc77a7a7a0000000 0x0771de9e9e800000 0x62f38787f0000000 0x4d8bce1e1fc00000

def z170 : W := mkw 0x02adea000ae72000 0x100ab7a8002b9c80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z171 : W := mkw 0xa0bdf3f3e0000000 0x0282f7cfcf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z172 : W := mkw 0xfdfff7f7e70a4909 0x07f7ffdfdf9c2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z173 : W := mkw 0x17df00e60d880900 0xc85f7c0398362024 0xd2ff00ff0f000020 0x674bfc03fc3c0000

def z174 : W := mkw 0x0820c40002024000 0x3020831000080900 0x0000000000000000 0x0000000000000000

def z175 : W := mkw 0x8000113b701096d2 0x02000044edc0425b 0xef0387fff00fffcf 0x8fbc0e1fffc03fff

def z176 : W := mkw 0x4dffe785b70adb49 0x0137ff9e16dc2b6d 0x7fffff87ff0fffef 0xfdfffffe1ffc3fff

def z177 : W := mkw 0x0000101040000000 0x0000004041000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z178 : W := mkw 0x4072848480000000 0x0101ca1212000000 0x00f0000000000000 0x4003c00000000000

def z179 : W := mkw 0x0000000011009b49 0x000000000044026d 0x0400000000000fc1 0x801000000000003f

def z180 : W := mkw 0x41728585a4085148 0x0105ca1616902145 0x66f38787f00c71ca 0xcd9bce1e1fc031c7

def z181 : W := mkw 0x00a8c00000000000 0x0002a30000000000 0x02fcf80000000000 0x700bf3e000000000

def z182 : W := mkw 0x020000000b820805 0x50080000002e0820 0x100000000f000020 0x00400000003c0000

def z183 : W := mkw 0x8825ff3b7277f6d2 0x322097fcedc9dfdb 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z184 : W := mkw 0x0fefc4000ece4000 0x383fbf10003b3900 0x13ff00000ffc0038 0x604ffc00003ff000

def z185 : W := mkw 0xfcfff7f7f3028a01 0x07f3ffdfdfcc0a28 0xfbffffffff038e25 0x7feffffffffc0e38

def z186 : W := mkw 0x1fdf26ee0ddc6d80 0xe87f7c9bb83771b6 0xd7ff07ff0ffc7ffb 0xef5ffc1ffc3ff1ff

def z187 : W := mkw 0x36bdd8fadbf78e87 0xd8daf763eb6fde3a 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z188 : W := mkw 0x2288585858b18606 0x508a21616162c618 0xab0cf8f8f0f38e15 0x36ac33e3e3c3ce38

def z189 : W := mkw 0x00052a2a00752480 0x000014a8a801d492 0xcf0fffff00ffffdf 0xbf3c3ffffc03ffff

def z190 : W := mkw 0x020008000aa30000 0x10080020002a8c00 0x190000000ff38034 0x00640000003fce00

def z191 : W := mkw 0x0d472600044c6000 0x28351c9800113180 0x00030700000c700a 0x08000c1c000031c0

def z192 : W := mkw 0x030008081dfdbfd2 0xc80c00202077f6ff 0x1d0000000fffffff 0x80740000003fffff

def z193 : W := mkw 0x2cfff6d0c0000000 0x00b3ffdb43000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z194 : W := mkw 0xfdfff7f7e60a4000 0x07f7ffdfdf982900 0xfbffffffff0ff02e 0x7feffffffffc3fc0

def z195 : W := mkw 0xfcfff7f7f1009b49 0x07f3ffdfdfc4026d 0xe6fffffff0000fc1 0xff9bffffffc0003f

def z196 : W := mkw 0x02a8d8185ab38602 0x100aa360616ace18 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z197 : W := mkw 0x57ff84ee8fde4d89 0xc95ffe13ba3f7936 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z198 : W := mkw 0x57ff85efaddc0d80 0xc95ffe17beb77036 0xf7ff87fffffc0ff9 0xefdffe1ffffff03f

def z199 : W := mkw 0x0167ae00066f6000 0x00059eb80019bd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z200 : W := mkw 0x90153bff7175bfd2 0xc24054effdc5d6ff 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z201 : W := mkw 0x95473b3f747db7d2 0x8a551cecfdd1f6df 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z202 : W := mkw 0x41728585a70a5949 0x0105ca16169c2965 0x54f307070f0c71ea 0xc953cc1c1c3c31c7

def z203 : W := mkw 0x0000000010009240 0x0000000000400249 0x0d000000000fffcf 0x8034000000003fff

def z204 : W := mkw 0xc177bfbff77fffdb 0x0305defeffddffff 0xffffffffffffffff 0xffffffffffffffff

def z205 : W := mkw 0xeab8ffd9fbb38e07 0x57aae3ff67eece38 0xbbfcfff8fff38e35 0x7eeff3ffe3ffce38

def z206 : W := mkw 0xfdfff7f7e4085148 0x07f7ffdfdf902145 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z207 : W := mkw 0xfffff7ffffdedfc9 0xcfffffdfffff7b7f 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0xfcfff7f7f202d249 0x07f3ffdfdfc80b49 0xeafffffff003f006 0x7fabffffffc00fc0

def z209 : W := mkw 0xe825ff3bf075b6d2 0x07a097fcefc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z210 : W := mkw 0x2ffac4c08f8a4805 0x78bfeb13023e2920 0x10f000000f000020 0x4043c000003c0000

def z211 : W := mkw 0xfdfff7f7e44c6000 0x2ff7ffdfdf913180 0xe2fffffff00c700a 0x7f8bffffffc031c0

def z212 : W := mkw 0x81573bbf757dbfd2 0x02055ceefdd5f6ff 0xffffffffffffffff 0xffffffffffffffff

def z213 : W := mkw 0x0000191970319642 0x0000006465c0c659 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z214 : W := mkw 0x0000181840310402 0x000000606100c410 0x800c787800f00010 0x320031e1e003c000

def z215 : W := mkw 0x0200080808b10406 0x500800202022c410 0x0000000000f00010 0x000000000003c000

def z216 : W := mkw 0x0152018535089b40 0x0005480614d4226d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z217 : W := mkw 0x129800ee09900d80 0xc04a6003b8264036 0xd7fc00ff0ff00ff1 0xe75ff003fc3fc03f

def z218 : W := mkw 0x0305002a0ddc0d80 0xc80c1400a8377036 0xd70f00ff0ffc0ff9 0xa75c3c03fc3ff03f

def z219 : W := mkw 0x229858d8d9b18e07 0x508a61636366c638 0xa00c78f8f0f00e11 0x368031e3e3c3c038

def z220 : W := mkw 0x57fa84c48f8a4909 0xc95fea13123e2924 0x10f000000f000020 0x4043c000003c0000

def z221 : W := mkw 0x8005232320000000 0x0200148c8c800000 0x4003070700000000 0x09000c1c1c000000

def z222 : W := mkw 0xfcfff6f6c0000000 0x07f3ffdbdb000000 0x80fc787800000000 0x7203f1e1e0000000

def z223 : W := mkw 0x0010008091008a01 0x0000400202440228 0x20000080f0000e01 0x0480000203c00038

def z224 : W := mkw 0x030000080ddc0d80 0xc80c000020377036 0x150000000ffc0ff9 0x80540000003ff03f

def z225 : W := mkw 0x22b8d8d8cbb30c07 0x508ae363632ecc30 0x90fc78780ff00030 0x7243f1e1e03fc000

def z226 : W := mkw 0x0142000404080100 0x0005080010102004 0x44030007000c01c8 0x81100c001c003007

def z227 : W := mkw 0x0005012b305496c0 0x00001404acc1525b 0xef0f87fff0ffffdf 0xafbc3e1fffc3ffff

def z228 : W := mkw 0x7efac4c48b820805 0x55fbeb13122e0820 0x10f000000f000020 0x4043c000003c0000

def z229 : W := mkw 0x03052a000eef6000 0x380c14a8003bbd80 0x1b0fff000ffff03e 0x386c3ffc003fffc0

def z230 : W := mkw 0x41520585b508db49 0x0105481616d4236d 0x64030787f00c7fcb 0x8d900c1e1fc031ff

def z231 : W := mkw 0x4fefef01beeff249 0x393fbfbc06fbbfc9 0x3bffff00fffff03e 0x78effffc03ffffc0

def z232 : W := mkw 0xfcfff7f7f0009240 0x07f3ffdfdfc00249 0xeffffffff00fffcf 0xffbfffffffc03fff

def z233 : W := mkw 0x039800c80ddc0d80 0xc80e600320377036 0x97fc00f80ffc0ff9 0xe65ff003e03ff03f

def z234 : W := mkw 0xbfdf72fe4ddc0d80 0xceff7dcbf9377036 0xd7ff78ff0ffc0ff9 0xf75ffde3fc3ff03f

def z235 : W := mkw 0x101000e600000000 0x0040400398000000 0xc00000ff00000000 0x07000003fc000000

def z236 : W := mkw 0xf01011ffe1100d80 0xc7c04047ff844036 0xe40000fff0000fc1 0x87900003ffc0003f

def z237 : W := mkw 0x16df00ee09900c00 0x405b7c03b8264030 0xd3ff00ff0ff00e31 0x674ffc03fc3fc038

def z238 : W := mkw 0x40308185b3029b49 0x0100c20616cc0a6d 0x7ff08087ff038fe5 0xc5ffc2021ffc0e3f

def z239 : W := mkw 0xfffffff7ffeffb49 0x3fffffffdfffbfed 0xffffffffffffffff 0xffffffffffffffff

def z240 : W := mkw 0x030008081efff6d2 0x380c0020207bffdb 0x1d0000000fffffff 0x80740000003fffff

def z241 : W := mkw 0xfcffe7e7a0000000 0x07f3ff9f9e800000 0x40f3070700000000 0x4903cc1c1c000000

def z242 : W := mkw 0x01000000070a4909 0x00040000001c2924 0x100000000f000020 0x00400000003c0000

def z243 : W := mkw 0xcfffffbfffffffdb 0x3b3ffffeffffffff 0xffffffffffffffff 0xffffffffffffffff

def z244 : W := mkw 0x4ffac4848f8a4909 0x393feb12123e2924 0x10f000000f000020 0x4043c000003c0000

def z245 : W := mkw 0x8e8d7a3a48f52492 0x3a3a35e8e923d492 0x800c787800f00010 0x320031e1e003c000

def z246 : W := mkw 0xc01011bff1109fdb 0x03004046ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z247 : W := mkw 0x1fefee260eef6180 0xb87fbfb8983bbd86 0x5fffff070ffff1fe 0xf97ffffc1c3fffc7

def z248 : W := mkw 0x601011ddf1109f4f 0x4180404777c4427d 0xe40000fff0000fc1 0x87900003ffc0003f

def z249 : W := mkw 0x2ebdfad8dbf7ae07 0x78baf7eb636fdeb8 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z250 : W := mkw 0x40100185a0000000 0x0100400616800000 0x60000087f0000000 0x058000021fc00000

def z251 : W := mkw 0x00000008101096d2 0x000000002040425b 0x0400000000000fc1 0x801000000000003f

def z252 : W := mkw 0x0eadea000ae72000 0x383ab7a8002b9c80 0x1bfcf8000ff38034 0x706ff3e0003fce00

def z253 : W := mkw 0x2820fe10d223e207 0x30a083f843488f88 0x2800ff00f003f006 0x18a003fc03c00fc0

def z254 : W := mkw 0x02b880c89b928e01 0x400ae203226e4a38 0xbbfc80f8fff38e35 0x66eff203e3ffce38

def z255 : W := mkw 0x17df08ee1fff8f87 0xd85f7c23b87ffe3e 0xdfff00ff0fff8ffd 0xe77ffc03fc3ffe3f

def z256 : W := mkw 0x0288480008a10000 0x100a212000228400 0x000c780000f00010 0x300031e00003c000

def z257 : W := mkw 0xf07295f7e0000000 0x07c1ca57df800000 0xe2f387fff0000000 0x4f8bce1fffc00000

def z258 : W := mkw 0x2efffed8dbb38e07 0x50bbfffb636ece38 0xbbfffff8fff38e35 0x7eefffffe3ffce38

def z259 : W := mkw 0x0825ee0002676000 0x302097b800099d80 0x0b0fff0000fff01e 0x382c3ffc0003ffc0

def z260 : W := mkw 0x8005333b60540480 0x020014cced815012 0xe70ffffff0fc0fd9 0xbf9c3fffffc3f03f

def z261 : W := mkw 0x0000000000000000 0x0000000000000000 0x0b038700000ff00e 0x082c0e1c00003fc0

def z262 : W := mkw 0x17da00ee0d980d80 0xc85f6803b8366036 0xd4f000ff0f000fe1 0xc753c003fc3c003f

def z263 : W := mkw 0x301010fed1108f87 0xc0c04043fb44423e 0xe40000fff0000fc1 0x87900003ffc0003f

def z264 : W := mkw 0xa025fb3bf277b6d7 0x128097ecefc9dedb 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z265 : W := mkw 0x0fffee840fef6900 0x383fffba103fbda4 0x5fffff870fffffff 0xfd7ffffe1c3fffff

def z266 : W := mkw 0x0020c80002230000 0x1000832000088c00 0x0800f80000038004 0x102003e000000e00

def z267 : W := mkw 0x01000000060a4000 0x0004000000182900 0x190000000f0ff02e 0x00640000003c3fc0

def z268 : W := mkw 0x62b8d9ddfbb39f4f 0x518ae36777eece7d 0xfffcf8fffff38ff5 0xf7fff3e3ffffce3f

def z269 : W := mkw 0x17df00e60dcc0980 0xc85f7c0398373026 0x54f300070f0c01e8 0xc153cc001c3c3007

def z270 : W := mkw 0xfcfffffff075b6d2 0x07f3ffffffc1d6db 0xeffffffff0ffffdf 0xffbfffffffc3ffff

def z271 : W := mkw 0xfffff7f7ed880900 0xcfffffdfdfb62024 0xf2ffffffff000020 0x7fcbfffffffc0000

def z272 : W := mkw 0x0cefe60000000000 0x0033bf9800000000 0x02ffff0000000000 0x780bfffc00000000

def z273 : W := mkw 0x901011ff71109fd2 0xc2404047fdc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z274 : W := mkw 0xbc8d7b7b7075b6d2 0x06f235ededc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z275 : W := mkw 0x8000230120003050 0x0200008c048000c1 0x0000070000007002 0x0800001c000001c0

def z276 : W := mkw 0x0005082a1075b6d2 0x00001420a841d6db 0xcf0f00ff00ffffdf 0xa73c3c03fc03ffff

def z277 : W := mkw 0x9c05222200000000 0x0670148888000000 0x0000000000000000 0x0000000000000000

def z278 : W := mkw 0xdd77a7a7b70adb49 0x0775de9e9edc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z279 : W := mkw 0x8167bf3b767ff6d2 0x02059efcedd9ffdb 0xffffffffffffffff 0xffffffffffffffff

def z280 : W := mkw 0xfffff7f7ee8a4000 0x3fffffdfdfba2900 0xf2ffffffff000020 0x7fcbfffffffc0000

def z281 : W := mkw 0x0152008405080900 0x0005480210142024 0x57f300870f0c0fe9 0xc55fcc021c3c303f

def z282 : W := mkw 0x8000331160000000 0x020000cc45800000 0x2000ff00f0000000 0x188003fc03c00000

def z283 : W := mkw 0xbe8d727a48d40480 0xcefa35c9e9235012 0x800c787800f00010 0x320031e1e003c000

def z284 : W := mkw 0xc1472727244c71d8 0x03051c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z285 : W := mkw 0xfffffff7eeef6000 0x3fffffffdfbbbd80 0xfbfffffffffff03e 0x7fefffffffffffc0

def z286 : W := mkw 0x0d472e00046d6000 0x28351cb80011b580 0x0b0fff0000fff01e 0x382c3ffc0003ffc0

def z287 : W := mkw 0x178d006a0ddc0d80 0xc85e3401a8377036 0x950c00780ffc0ff9 0xa2543001e03ff03f

def z288 : W := mkw 0xc177b7b7f70adb49 0x0305dededfdc2b6d 0xffffffffff0fffef 0xfffffffffffc3fff

def z289 : W := mkw 0x22b8c0c09b828a05 0x508ae303026e0a28 0x3bf08080ff038e25 0x44efc20203fc0e38

def z290 : W := mkw 0x27ffd8d8dfff8e07 0x589fff63637ffe38 0xbbfff8f8ffff8e3d 0x76efffe3e3fffe38

def z291 : W := mkw 0x968d3b7b78f5b6d2 0xca5a34edede3d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z292 : W := mkw 0x57ff85efbfdedfc9 0xc95ffe17beff7b7f 0xffff87ffffffffff 0xeffffe1fffffffff

def z293 : W := mkw 0x029808c81bb38e07 0x500a6023206ece38 0x9bfc00f80ff38e35 0x666ff003e03fce38

def z294 : W := mkw 0x0fefef013eeff240 0x383fbfbc04fbbfc9 0x7fffff87ffffffff 0xfdfffffe1fffffff

def z295 : W := mkw 0x22b8c8c89bb38e07 0x508ae323226ece38 0x19f000000ff38e35 0x4067c000003fce38

def z296 : W := mkw 0x0062840000000000 0x00018a1000000000 0x02f3870000000000 0x480bce1c00000000

def z297 : W := mkw 0xc020bf11f223f25b 0x030082fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z298 : W := mkw 0x43facd85bfabdb49 0x110feb3616feaf6d 0x7fffff87ffffffff 0xfdfffffe1fffffff

def z299 : W := mkw 0x0c05220000442000 0x2830148800011080 0x0000000000000000 0x0000000000000000

def z300 : W := mkw 0x41628505260a5148 0x01058a1414982945 0x5ff387070f0ff1ee 0xc97fce1c1c3c3fc7

def z301 : W := mkw 0xf0153bfff075b6d2 0x07c054efffc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z302 : W := mkw 0x4000050120005048 0x0100001404800141 0x0000070000007002 0x0800001c000001c0

def z303 : W := mkw 0x131000ee0ddc0d80 0xc84c4003b8377036 0xd50000ff0ffc0ff9 0x87540003fc3ff03f

def z304 : W := mkw 0x0000000000000000 0x0000000000000000 0x47030087000c0fc9 0x851c0c021c00303f

def z305 : W := mkw 0x17da00cc0ddc0d80 0xc85f680330377036 0x15f000000ffc0ff9 0xc057c000003ff03f

def z306 : W := mkw 0x40100185b1009b49 0x0100400616c4026d 0x6f038787f00fffcf 0x8dbc0e1e1fc03fff

def z307 : W := mkw 0x0cefee0002236000 0x3033bfb800088d80 0x0affff000003f006 0x782bfffc00000fc0

def z308 : W := mkw 0x08006a0000212000 0x302001a800008480 0x0000780000000000 0x100001e000000000

def z309 : W := mkw 0x1447002600000000 0x00511c0098000000 0x4003000700000000 0x01000c001c000000

def z310 : W := mkw 0x2feffe584eff6406 0x78bfbff9613bfd90 0x9bffff780ffff03e 0x7a6ffffde03fffc0

def z311 : W := mkw 0x40728585b3028a01 0x0101ca1616cc0a28 0x7bf38787ff038e25 0x4defce1e1ffc0e38

def z312 : W := mkw 0x0352008c0ddc0d80 0xc80d480230377036 0x57f300870ffc0ff9 0xc55fcc021c3ff03f

def z313 : W := mkw 0x01628501360ad240 0x00058a1404d82b49 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z314 : W := mkw 0x20b8d0d0d3028a01 0x0082e343434c0a28 0xbbfcf8f8ff038e25 0x76eff3e3e3fc0e38

def z315 : W := mkw 0xdc472727204430d0 0x07711c9c9c8110c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z316 : W := mkw 0x030008080fff6d80 0xf80c0020203ffdb6 0x1d0000000fffffff 0x80740000003fffff

def z317 : W := mkw 0x4010008481000909 0x0100400212040024 0x0000000000000000 0x0000000000000000

def z318 : W := mkw 0x3ffffefedfffef87 0xf8fffffbfb7fffbe 0xffffffffffffffff 0xffffffffffffffff

def z319 : W := mkw 0xfcfffff7e2236000 0x37f3ffffdf888d80 0xeafffffff003f006 0x7fabffffffc00fc0

def z320 : W := mkw 0x80053b3b7075b6d2 0x020014ecedc1d6db 0xa80cff78f0f3f016 0x3aa033fde3c3cfc0

def z321 : W := mkw 0x6020dd11f223d24f 0x1180837447c88f49 0x2800ff00f003f006 0x18a003fc03c00fc0

def z322 : W := mkw 0xa28d7b7b78f5b6d6 0x528a35edede3d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z323 : W := mkw 0x023088889bb38e07 0x5008c222226ece38 0x3bf08080fff38e35 0x44efc20203ffce38

def z324 : W := mkw 0x00052a081075b6d2 0x000014a82041d6db 0x0f0fff0000ffffdf 0xb83c3ffc0003ffff

def z325 : W := mkw 0x80000123200010d0 0x020000048c800043 0x44000007000001c0 0x811000001c000007

def z326 : W := mkw 0x0052008400000000 0x0001480210000000 0x42f3008700000000 0x450bcc021c000000

def z327 : W := mkw 0x414205053408d348 0x0105081414d0234d 0x6f038787f00fffcf 0x8dbc0e1e1fc03fff

def z328 : W := mkw 0xfcfff7fff01096d2 0x07f3ffdfffc0425b 0xe6fffffff0000fc1 0xff9bffffffc0003f

def z329 : W := mkw 0x015700ae055c0d80 0x00055c02b8157036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z330 : W := mkw 0x9fffffff7fffffd2 0xfa7ffffffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z331 : W := mkw 0x169d00ee09d40d80 0xc85a7403b8275036 0xc40c00ff00f00fd1 0xa7103003fc03c03f

def z332 : W := mkw 0x0005002a00540480 0x00001400a8015012 0x800c007800f00010 0x22003001e003c000

def z333 : W := mkw 0x63fac4c48f8a490d 0x518feb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z334 : W := mkw 0x41728484970acb09 0x0105ca12125c2b2c 0x3bf08080ff038e25 0x44efc20203fc0e38

def z335 : W := mkw 0x201010d0c0000000 0x0080404343000000 0xa00000f8f0000000 0x06800003e3c00000

def z336 : W := mkw 0x01520084170adb49 0x00054802105c2b6d 0x5ff300870f0fffef 0xc57fcc021c3c3fff

def z337 : W := mkw 0x030008081fbbdf4f 0x500c0020207eef7d 0x1d0000000fffffff 0x80740000003fffff

def z338 : W := mkw 0xfcadf773e0000000 0x07f2b7ddcf800000 0xa00cff78f0000000 0x3a8033fde3c00000

def z339 : W := mkw 0x0820e60000000000 0x0020839800000000 0x0000ff0000000000 0x180003fc00000000

def z340 : W := mkw 0x22b8d0d8db928e07 0x508ae343636e4a38 0xb0f000f8ff000e21 0x46c3c003e3fc0038

def z341 : W := mkw 0x07cf08000eef6000 0x381f3c20003bbd80 0x1bff00000ffff03e 0x606ffc00003fffc0

def z342 : W := mkw 0x4d77a785b74efb49 0x2935de9e16dd3bed 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z343 : W := mkw 0xb000107240000000 0x06c00041c9000000 0x8000007800000000 0x02000001e0000000

def z344 : W := mkw 0xf17295f7f70adb49 0x07c5ca57dfdc2b6d 0xfff387ffff0fffef 0xcfffce1ffffc3fff

def z345 : W := mkw 0x80052b2b3075b6d2 0x020014acacc1d6db 0x4d03070700ffffdf 0x89340c1c1c03ffff

def z346 : W := mkw 0xbfeffe724eef6000 0x3effbff9c93bbd80 0x9bffff780ffff03e 0x7a6ffffde03fffc0

def z347 : W := mkw 0x01728480970aca01 0x0005ca12025c2b28 0x3bf38780ff0ffe2f 0x4cefce1e03fc3ff8

def z348 : W := mkw 0x701000c480000000 0x05c0400312000000 0x0000000000000000 0x0000000000000000

def z349 : W := mkw 0x1fffc4ee0fde4d80 0xf87fff13b83f7936 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z350 : W := mkw 0x0fefe6000ccc0000 0x083fbf9800333000 0x13ffff000ffc0038 0x784ffffc003ff000

def z351 : W := mkw 0x17df00ee1fdedfc9 0xc85f7c03b87f7b7f 0xdfff00ff0fffffff 0xe77ffc03fc3fffff

def z352 : W := mkw 0x7fffeec48eef6000 0x3dffffbb123bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z353 : W := mkw 0x40728585b1009b49 0x0101ca1616c4026d 0x66f38787f0000fc1 0xcd9bce1e1fc0003f

def z354 : W := mkw 0xfcfad5f7e0000000 0x07f3eb57df800000 0xe0f000fff0000000 0x4783c003ffc00000

def z355 : W := mkw 0x17cf006e0cdc0580 0xc85f3c01b8337016 0xc40f007f00fc01d8 0xa3103c01fc03f007

def z356 : W := mkw 0x2288404008800004 0x508a210100220000 0x0000000000000000 0x0000000000000000

def z357 : W := mkw 0xa01011fbf1109ed7 0x42804047efc4427b 0xe40000fff0000fc1 0x87900003ffc0003f

def z358 : W := mkw 0x41420505370adb49 0x0105081414dc2b6d 0x5d0307070f0fffef 0x89740c1c1c3c3fff

def z359 : W := mkw 0xfdfff7f7e5080900 0x07f7ffdfdf942024 0xf7ffffffff0c0fe9 0xffdffffffffc303f

def z360 : W := mkw 0x155700a6054c0980 0x88555c0298153026 0x57f300870f0c0fe9 0xc55fcc021c3c303f

def z361 : W := mkw 0x2fffeec08fef6805 0x78bfffbb023fbda0 0x1bffff000ffff03e 0x786ffffc003fffc0

def z362 : W := mkw 0x7cfac4c480000000 0x05f3eb1312000000 0x00f0000000000000 0x4003c00000000000

def z363 : W := mkw 0xf7df11ffeddc0d80 0xcfdf7c47ffb77036 0xf7ff00fffffc0ff9 0xe7dffc03fffff03f

def z364 : W := mkw 0x94df33f760000000 0x02537ccfdd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z365 : W := mkw 0x17df01ef3ddc9fc0 0xc85f7c07bcf7727f 0xffff87ffffffffff 0xeffffe1fffffffff

def z366 : W := mkw 0xfffffffffefff6d2 0x3ffffffffffbffdb 0xffffffffffffffff 0xffffffffffffffff

def z367 : W := mkw 0x0fefe6000e8a4000 0x383fbf98003a2900 0x12ffff000f000020 0x784bfffc003c0000

def z368 : W := mkw 0x101500ee01540d80 0xc0405403b8055036 0xc70f00ff00fc0fd9 0xa71c3c03fc03f03f

def z369 : W := mkw 0x07ef84000ece4000 0x081fbe10003b3900 0x1bff87000ffff03e 0x686ffe1c003fffc0

def z370 : W := mkw 0xdfdf27ef2ddc0d80 0xcf7f7c9fbcb77036 0xd7ff07ff0ffc0ff9 0xef5ffc1ffc3ff03f

def z371 : W := mkw 0xa2bdfbfbfbb38e07 0x528af7efefeece38 0xfbfffffffff38e35 0x7fefffffffffce38

def z372 : W := mkw 0xf830f7f7e0000000 0x07e0c3dfdf800000 0xe000fffff0000000 0x1f8003ffffc00000

def z373 : W := mkw 0x22a8d8584ab30406 0x508aa361612acc10 0x9bfcf8780ff38034 0x726ff3e1e03fce00

def z374 : W := mkw 0x80053b117065b252 0x020014ec45c196c9 0x2b0fff00f0fff01e 0x38ac3ffc03c3ffc0

def z375 : W := mkw 0x029818d859b18e02 0x400a60636166c638 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z376 : W := mkw 0x03eacc000eab4000 0x100fab30003aad00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z377 : W := mkw 0x07cf00080ddc0d80 0xc81f3c0020377036 0x17ff00000ffc0ff9 0xe05ffc00003ff03f

def z378 : W := mkw 0x03da00cc0d980d00 0x400f680330366034 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z379 : W := mkw 0x2088505040000000 0x0082214141000000 0x800c787800000000 0x320031e1e0000000

def z380 : W := mkw 0x80053b3b60752492 0x020014eced81d492 0xe20ffffff0f00010 0x3f883fffffc3c000

def z381 : W := mkw 0x0fefee081efff6d2 0x383fbfb8207bffdb 0x1fffff000fffffff 0xf87ffffc003fffff

def z382 : W := mkw 0xd000012720000000 0x074000049c800000 0x4000000700000000 0x010000001c000000

def z383 : W := mkw 0x0d42040004084000 0x2835081000102100 0x0000000000000000 0x0000000000000000

def z384 : W := mkw 0xdfefef272eef6000 0x3f7fbfbc9cbbbd80 0x5bffff070ffff03e 0x796ffffc1c3fffc0

def z385 : W := mkw 0x4820ef01b223f249 0x312083bc06c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z386 : W := mkw 0x8e8d7b3b78f5b6d2 0x3a3a35ecede3d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z387 : W := mkw 0xbc8d737360000000 0x06f235cdcd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z388 : W := mkw 0x80053b3b7075b6d2 0x020014ecedc1d6db 0xe40c78fff0f00fd1 0xb79031e3ffc3c03f

def z389 : W := mkw 0x2ffffed0ceef6000 0x38bffffb433bbd80 0xbbfffff8fffff03e 0x7eefffffe3ffffc0

def z390 : W := mkw 0x97df33ff6ddc0d80 0xca5f7ccffdb77036 0xf7fffffffffc0ff9 0xffdffffffffff03f

def z391 : W := mkw 0x0005183a50758682 0x00001460e941d61a 0xef0ff8fff0ff8fdd 0xb7bc3fe3ffc3fe3f

def z392 : W := mkw 0xb7fffbffffffbfd7 0xdadfffeffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z393 : W := mkw 0xc177a7a7b74efbd9 0x0305de9e9edd3bef 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z394 : W := mkw 0x4fffef85aeef6000 0x393fffbe16bbbd80 0x7bffff87fffff03e 0x7deffffe1fffffc0

def z395 : W := mkw 0x02a8c0000a820000 0x100aa300002a0800 0x10f000000f000020 0x4043c000003c0000

def z396 : W := mkw 0xaffffffbfffffed7 0x7abfffffeffffffb 0xffffffffffffffff 0xffffffffffffffff

def z397 : W := mkw 0x0feacc000eef6000 0x383fab30003bbd80 0x19f000000ffff03e 0x4067c000003fffc0

def z398 : W := mkw 0x83053b3b7efff6d2 0x3a0c14ecedfbffdb 0xff0fffffffffffff 0xbffc3fffffffffff

def z399 : W := mkw 0x0010008001000800 0x0000400200040020 0x13f000800f000e21 0x444fc002003c0038

def z400 : W := mkw 0xfc67f737e0000000 0x07f19fdcdf800000 0x6003ff07f0000000 0x19800ffc1fc00000

def z401 : W := mkw 0x80003b197075b6d2 0x020000ec65c1d6db 0x2d00ff00f0ffffdf 0x98b403fc03c3ffff

def z402 : W := mkw 0x0000000013028a01 0x00000000004c0a28 0x190000000f038e25 0x00640000003c0e38

def z403 : W := mkw 0xe820ff11f2238207 0x17a083fc47c88e08 0x2800ff00f0038004 0x18a003fc03c00e00

def z404 : W := mkw 0x41520185b5089b49 0x0105480616d4226d 0x77f30087ff0c0fe9 0xc5dfcc021ffc303f

def z405 : W := mkw 0x0000000800540480 0x0000000020015012 0x0500000000fc0fd9 0x801400000003f03f

def z406 : W := mkw 0x62faddddfbb38e07 0x518beb7777eece38 0xfbfffffffff38e35 0x7fefffffffffce38

def z407 : W := mkw 0x0005002200000000 0x0000140088000000 0xc20f00ff00000000 0x27083c03fc000000

def z408 : W := mkw 0x8000113360000000 0x02000044cd800000 0xe00000fff0000000 0x07800003ffc00000

def z409 : W := mkw 0x8035bbbbf377bed3 0x0200d6eeefcddefb 0xffffffffffffffff 0xffffffffffffffff

def z410 : W := mkw 0xf4df11f7e0000000 0x07d37c47df800000 0xe2ff00fff0000000 0x678bfc03ffc00000

def z411 : W := mkw 0x020008081bf7bed7 0x50080020206fdefb 0x1d0000000fffffff 0x80740000003fffff

def z412 : W := mkw 0x17df00ee0ddc0d80 0xc85f7c03b8377036 0x90fc00780ff00030 0x6243f001e03fc000

def z413 : W := mkw 0x41628505b60ad349 0x01058a1416d82b4d 0x6c038707f00ff1ce 0x89b00e1c1fc03fc7

def z414 : W := mkw 0x6820c40080000000 0x05a0831002000000 0x0000000000000000 0x0000000000000000

def z415 : W := mkw 0x0fefee081fffee07 0x783fbfb8207fffb8 0x1bffff000ffffe3f 0x786ffffc003ffff8

def z416 : W := mkw 0x0eefee0008e52000 0x383bbfb800239480 0x02ffff0000f00010 0x780bfffc0003c000

def z417 : W := mkw 0x068d000008c40000 0x081a340000231000 0x000c000000f00010 0x200030000003c000

def z418 : W := mkw 0xdcdf27e720000000 0x07737c9f9c800000 0xc2ff07ff00000000 0x6f0bfc1ffc000000

def z419 : W := mkw 0xfffff7f7eccc0000 0x0fffffdfdfb33000 0xf3fffffffffc0038 0x7fcffffffffff000

def z420 : W := mkw 0x1cffe6e600000000 0x0073ff9b98000000 0xc2ffffff00000000 0x7f0bfffffc000000

def z421 : W := mkw 0x009800c000000000 0x0002600300000000 0x82fc00f800000000 0x660bf003e0000000

def z422 : W := mkw 0x20b8d0d8d1108e07 0x4082e34363444238 0xa2fcf8f8f0000e01 0x768bf3e3e3c00038

def z423 : W := mkw 0x8005232b205434d0 0x0200148cac8150d3 0xc70f07ff00fc7fdb 0xaf1c3c1ffc03f1ff

def z424 : W := mkw 0x8005222200442090 0x0200148888011082 0x0000000000000000 0x0000000000000000

def z425 : W := mkw 0x0fefee000eef6000 0x383fbfb8003bbd80 0x10fc78000ff00030 0x7043f1e0003fc000

def z426 : W := mkw 0xbebdfafadbb38e07 0x56faf7ebeb6ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z427 : W := mkw 0x07ca00000c880000 0x081f280000322000 0x10f000000f000020 0x4043c000003c0000

def z428 : W := mkw 0x0d67a600064e6000 0x28359e9800193980 0x1bf387000f0ff02e 0x486fce1c003c3fc0

def z429 : W := mkw 0x80053b3360652000 0x020014eccd819480 0xeb0ffffff0fff01e 0x3fac3fffffc3ffc0

def z430 : W := mkw 0x0142040004084000 0x0005081000102100 0x00030700000c700a 0x08000c1c000031c0

def z431 : W := mkw 0x0000010120001040 0x0000000404800041 0x44030707000c71ca 0x89100c1c1c0031c7

def z432 : W := mkw 0x07df00840dcc0900 0x081f7c0210373024 0x57ff00870ffc0ff9 0xe55ffc021c3ff03f

def z433 : W := mkw 0x54ff85e7a0000000 0x0153fe179e800000 0xe2ff87fff0000000 0x6f8bfe1fffc00000

def z434 : W := mkw 0x0defe600044c6000 0x2837bf9800113180 0x02ffff00000c700a 0x780bfffc000031c0

def z435 : W := mkw 0xfdfffffff77fffdb 0x07f7ffffffddffff 0xffffffffffffffff 0xffffffffffffffff

def z436 : W := mkw 0x0962ee00062b6000 0x30258bb80018ad80 0x1bf3ff000f0ff02e 0x586fcffc003c3fc0

def z437 : W := mkw 0x80053a3a40752492 0x020014e8e901d492 0x8b0fff7800fff01e 0x3a2c3ffde003ffc0

def z438 : W := mkw 0x8cefff3b7075b6d2 0x0233bffcedc1d6db 0xeffffffff0ffffdf 0xffbfffffffc3ffff

def z439 : W := mkw 0x07cf2a000ced2000 0x081f3ca80033b480 0x1bffff000ffff03e 0x786ffffc003fffc0

def z440 : W := mkw 0x168d006a08d40480 0xc85a3401a8235012 0xc70f00ff00fc0fd9 0xa71c3c03fc03f03f

def z441 : W := mkw 0x2020d010c0000000 0x0080834043000000 0x2000f800f0000000 0x108003e003c00000

def z442 : W := mkw 0x55470527244c51c8 0x89551c149c913147 0x44030707000c71ca 0x89100c1c1c0031c7

def z443 : W := mkw 0x0030808080000000 0x0000c20202000000 0x22f08080f0000000 0x448bc20203c00000

def z444 : W := mkw 0x7dfac5c5b70adb49 0x05f7eb1716dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z445 : W := mkw 0x80053a3a5075b6d2 0x020014e8e941d6db 0x8d0c787800ffffdf 0xb23431e1e003ffff

def z446 : W := mkw 0x0ceac40000000000 0x0033ab1000000000 0x00f0000000000000 0x4003c00000000000

def z447 : W := mkw 0x1547002e045c0580 0x88551c00b8117016 0xc70f00ff00fc0fd9 0xa71c3c03fc03f03f

def z448 : W := mkw 0x8fefef232eef70d0 0x3a3fbfbc8cbbbdc3 0x5fffff070ffff1fe 0xf97ffffc1c3fffc7

def z449 : W := mkw 0xdc473f3f7075b6d2 0x07711cfcfdc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z450 : W := mkw 0xfcfff7ffe1100d80 0xc7f3ffdfff844036 0xe6fffffff0000fc1 0xff9bffffffc0003f

def z451 : W := mkw 0x2220d818dbb38e07 0x50888360636ece38 0x3900f800fff38e35 0x10e403e003ffce38

def z452 : W := mkw 0x0030808083020801 0x0000c202020c0820 0x10f000000f000020 0x4043c000003c0000

def z453 : W := mkw 0x0005220000000000 0x0000148800000000 0x020fff0000000000 0x38083ffc00000000

def z454 : W := mkw 0x97df11ff7ddc9fd2 0xca5f7c47fdf7727f 0xf7ff00fffffc0ff9 0xe7dffc03fffff03f

def z455 : W := mkw 0xbcdf72f640000000 0x06f37dcbd9000000 0xc2ff78ff00000000 0x770bfde3fc000000

def z456 : W := mkw 0xc172bf95f72bfb5b 0x0305cafe57dcafed 0x7ff3ff87ff0fffef 0xddffcffe1ffc3fff

def z457 : W := mkw 0x80053b3b70318602 0x020014ecedc0c618 0xeb0ffffff0f38e15 0x3fac3fffffc3ce38

def z458 : W := mkw 0x01308080970adb49 0x0004c202025c2b6d 0x3ff08080ff0fffef 0xc4ffc20203fc3fff

def z459 : W := mkw 0x37ffd0fecddc0d80 0xc8dfff43fb377036 0xf7fff8fffffc0ff9 0xf7dfffe3fffff03f

def z460 : W := mkw 0xeceff711e0000000 0x07b3bfdc47800000 0x22ffff00f0000000 0x788bfffc03c00000

def z461 : W := mkw 0x43728d85bfeffb49 0x390dca3616ffbfed 0x7ff38787ffffffff 0xcdffce1e1fffffff

def z462 : W := mkw 0x0aa8ee000aa36000 0x302aa3b8002a8d80 0x1bfcff000ff3f036 0x786ff3fc003fcfc0

def z463 : W := mkw 0xa0bdfbfbf075b6d2 0x0282f7efefc1d6db 0xeffffffff0ffffdf 0xffbfffffffc3ffff

def z464 : W := mkw 0x7efadcdcdbb38e07 0x55fbeb73736ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z465 : W := mkw 0x32b8d8fedbb38f87 0xd0cae363fb6ece3e 0xfffcf8fffff38ff5 0xf7fff3e3ffffce3f

def z466 : W := mkw 0x229858d849b10c06 0x508a61636126c430 0x93fc78f80ff00e31 0x764ff1e3e03fc038

def z467 : W := mkw 0x115200ee05180d80 0xc0454803b8146036 0xd7f300ff0f0c0fe9 0xc75fcc03fc3c303f

def z468 : W := mkw 0x22b8d8d0caa30000 0x108ae363432a8c00 0xbbfcf8f8fff38034 0x76eff3e3e3ffce00

def z469 : W := mkw 0x8000103a40100492 0x02000040e9004012 0x8000007800000000 0x02000001e0000000

def z470 : W := mkw 0x61fad5d5f70adb49 0x0187eb5757dc2b6d 0xffffffffff0fffef 0xfffffffffffc3fff

def z471 : W := mkw 0xc077bfbff075b6d2 0x0301defeffc1d6db 0xeffffffff0ffffdf 0xffbfffffffc3ffff

def z472 : W := mkw 0x87cf3b3b7cfdb6d2 0x0a1f3cecedf3f6db 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x829d3bfb79f5bed2 0x420a74efede7d6fb 0xffffffffffffffff 0xffffffffffffffff

def z474 : W := mkw 0x0e88400008800000 0x383a210000220000 0x0000000000000000 0x0000000000000000

def z475 : W := mkw 0x40308581b302da49 0x0100c21606cc0b69 0x3bf08780ff03fe27 0x4cefc21e03fc0ff8

def z476 : W := mkw 0xfeffffffe8b10406 0x57fbffffffa2c410 0xe2fffffff0f00010 0x7f8bffffffc3c000

def z477 : W := mkw 0x14df00ee00540480 0x00537c03b8015012 0xc7ff00ff00fc0fd9 0xe71ffc03fc03f03f

def z478 : W := mkw 0x030008081fff8f87 0xd80c0020207ffe3e 0x1d0000000fff8ffd 0x80740000003ffe3f

def z479 : W := mkw 0x8005333b701096d2 0x020014ccedc0425b 0xe60ffffff0000fc1 0xbf983fffffc0003f

def z480 : W := mkw 0x8820ff117223f252 0x322083fc45c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z481 : W := mkw 0x7cffe6c480000000 0x05f3ff9b12000000 0x02ffff0000000000 0x780bfffc00000000

def z482 : W := mkw 0x17da00c40d880900 0xc85f680310362024 0x57f300870f0c0fe9 0xc55fcc021c3c303f

def z483 : W := mkw 0x41728585a60a4000 0x0105ca1616982900 0x7bf38787ff0ff02e 0x4defce1e1ffc3fc0

def z484 : W := mkw 0x36ffd8fedbb38e07 0x50dbff63fb6ece38 0xfbfff8fffff38e35 0x77efffe3ffffce38

def z485 : W := mkw 0x37ffc0ee8fde0d85 0xd8dfff03ba3f7836 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z486 : W := mkw 0x00309898d3338e03 0x0000c262634cce38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z487 : W := mkw 0x41728484970adb49 0x0105ca12125c2b6d 0x1df000000f0fffef 0xc077c000003c3fff

def z488 : W := mkw 0x17df18fe5dfd8f82 0xc85f7c63f977f63e 0xfffff8ffffff8ffd 0xf7ffffe3fffffe3f

def z489 : W := mkw 0x15df00e605080900 0x00577c0398142024 0xd7ff00ff0f0c0fe9 0xe75ffc03fc3c303f

def z490 : W := mkw 0xffffffffefff6d80 0xffffffffffbffdb6 0xffffffffffffffff 0xffffffffffffffff

def z491 : W := mkw 0xfcfaf7d5e0000000 0x07f3ebdf57800000 0x20f0ff00f0000000 0x5883c3fc03c00000

def z492 : W := mkw 0xdd472727244c6000 0x2f751c9c9c913180 0x40030707000c700a 0x09000c1c1c0031c0

def z493 : W := mkw 0x14df00ee01100d80 0xc0537c03b8044036 0xc6ff00ff00000fc1 0xe71bfc03fc00003f

def z494 : W := mkw 0xe872f795e0000000 0x07a1cbde57800000 0x62f3ff87f0000000 0x5d8bcffe1fc00000

def z495 : W := mkw 0x37df58fe4dfd0d86 0xd8df7d63f937f436 0xd7ff78ff0ffc0ff9 0xf75ffde3fc3ff03f

def z496 : W := mkw 0x169d00ea09d40c80 0xc85a7403a8275032 0x93fc00f80ff00e31 0x664ff003e03fc038

def z497 : W := mkw 0x0000080002236000 0x3000002000088d80 0x080000000003f006 0x0020000000000fc0

def z498 : W := mkw 0x17df08ee0fff6d80 0xf85f7c23b83ffdb6 0xdfff00ff0fffffff 0xe77ffc03fc3fffff

def z499 : W := mkw 0x0288004808900400 0x400a200120224010 0x800c007800f00010 0x22003001e003c000

def z500 : W := mkw 0x80003b197031b652 0x020000ec65c0c6d9 0xab0cfff8f0f3fe17 0x3eac33ffe3c3cff8

def z501 : W := mkw 0x1fdf6aee0dfd2d80 0xf87f7dabb837f4b6 0xd7ff78ff0ffc0ff9 0xf75ffde3fc3ff03f

def z502 : W := mkw 0x1d472626044c6180 0xa8751c9898113186 0x44030707000c71ca 0x89100c1c1c0031c7

def z503 : W := mkw 0x80053a3a40752492 0x020014e8e901d492 0xc70f78ff00fc0fd9 0xb71c3de3fc03f03f

def z504 : W := mkw 0x0005000000440000 0x0000140000011000 0x030f000000fc0018 0x200c3c000003f000

def z505 : W := mkw 0xfefff7ffe8d40480 0xcffbffdfffa35012 0xe2fffffff0f00010 0x7f8bffffffc3c000

def z506 : W := mkw 0x221018d8dbb38e07 0x50884063636ece38 0xb90000f8fff38e35 0x06e40003e3ffce38

def z507 : W := mkw 0x029d00ea09d40c80 0x400a7403a8275032 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z508 : W := mkw 0x0000010130009240 0x0000000404c00249 0x28008700f003f006 0x08a0021c03c00fc0

def z509 : W := mkw 0x0005220000442000 0x0000148800011080 0x00030700000c700a 0x08000c1c000031c0

def z510 : W := mkw 0x17cf006a0cdc0480 0xc85f3c01a8337012 0x93ff00780ffc0038 0x624ffc01e03ff000

def z511 : W := mkw 0x0cefee0000652000 0x0033bfb800019480 0x0bffff0000fff01e 0x782ffffc0003ffc0

def z512 : W := mkw 0x1e8d6a6a08f52480 0xf87a35a9a823d492 0x800c787800f00010 0x320031e1e003c000

def z513 : W := mkw 0x4cffe785a0000000 0x0133ff9e16800000 0x62ffff87f0000000 0x7d8bfffe1fc00000

def z514 : W := mkw 0x94df3bff7075b6d2 0x02537ceffdc1d6db 0xeffffffff0ffffdf 0xffbfffffffc3ffff

def z515 : W := mkw 0xfc9d73f7e0000000 0x07f275cfdf800000 0xe00c78fff0000000 0x378031e3ffc00000

def z516 : W := mkw 0x22b8d9d9fbb39e47 0x508ae36767eece79 0xffffffffffffffff 0xffffffffffffffff

def z517 : W := mkw 0x0020840002024000 0x0000821000080900 0x080087000003f006 0x0820021c00000fc0

def z518 : W := mkw 0x22b8d8d8dbf7bed7 0x508ae363636fdefb 0xbffcf8f8ffffffff 0xf6fff3e3e3ffffff

def z519 : W := mkw 0x229810d8d9908e07 0x408a604363664238 0xb3fc00f8fff00e31 0x66cff003e3ffc038

def z520 : W := mkw 0xf2b8d9fffbb38e07 0x57cae367ffeece38 0xfbfcf8fffff38e35 0x77eff3e3ffffce38

def z521 : W := mkw 0x80003a1040212012 0x020000e841008480 0x0000780000000000 0x100001e000000000

def z522 : W := mkw 0xfefffff7e8e52000 0x3ffbffffdfa39480 0xe2fffffff0f00010 0x7f8bffffffc3c000

def z523 : W := mkw 0x00000000004430d0 0x00000000000110c3 0x04000000000c71ca 0x80100000000031c7

def z524 : W := mkw 0x030000000ccc0000 0x080c000000333000 0x110000000ffc0038 0x00440000003ff000

def z525 : W := mkw 0x0000000801100d80 0xc000000020044036 0x0400000000000fc1 0x801000000000003f

def z526 : W := mkw 0xa2bdfafadbf7ae97 0x528af7ebeb6fdeba 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z527 : W := mkw 0x01728484070a4900 0x0005ca12101c2924 0x5ff387870f0fffef 0xcd7fce1e1c3c3fff

def z528 : W := mkw 0x0fcf6e000ced6000 0x383f3db80033b580 0x000f7f0000fc701a 0x38003dfc0003f1c0

def z529 : W := mkw 0x0e8d6a0008e52000 0x383a35a800239480 0x0b0fff0000fff01e 0x382c3ffc0003ffc0

def z530 : W := mkw 0x80053b337065b2d2 0x020014eccdc196cb 0x6c03ff07f00ff1ce 0x99b00ffc1fc03fc7

def z531 : W := mkw 0xdc47373760000000 0x07711cdcdd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z532 : W := mkw 0x41728484870a4909 0x0105ca12121c2924 0x1bf387000f0ff02e 0x486fce1c003c3fc0

def z533 : W := mkw 0x1747002e0ddc0d80 0xc85d1c00b8377036 0x550300070ffc0ff9 0x81540c001c3ff03f

def z534 : W := mkw 0x7ffac4c48e8a4000 0x3dffeb13123a2900 0x10f000000f000020 0x4043c000003c0000

def z535 : W := mkw 0xc077b7b7e0000000 0x0301dededf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z536 : W := mkw 0x0f8d6a000eef6000 0x383e35a8003bbd80 0x190c78000ffff03e 0x306431e0003fffc0

def z537 : W := mkw 0x02b8c8c80bb30c00 0x500ae323202ecc30 0x9bfcf8f80ff38e35 0x766ff3e3e03fce38

def z538 : W := mkw 0x8000193b703196d2 0x02000064edc0c65b 0xef0cf8fff0f38fd5 0xb7bc33e3ffc3ce3f

def z539 : W := mkw 0x8ceff73360000000 0x0233bfdccd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z540 : W := mkw 0x0d67ee00066f6000 0x38359fb80019bd80 0x0803ff00000ff00e 0x18200ffc00003fc0

def z541 : W := mkw 0xa2b8fbd9fbb3be57 0x528ae3ef67eecef9 0xbbfcfff8fff3fe37 0x7eeff3ffe3ffcff8

def z542 : W := mkw 0x41728484870a4909 0x0105ca12121c2924 0x57f300870f0c0fe9 0xc55fcc021c3c303f

def z543 : W := mkw 0x23fad8dcdfbb8f07 0x508feb63737eee3c 0xfffff8ffffff8ffd 0xf7ffffe3fffffe3f

def z544 : W := mkw 0x000008001021b252 0x00000020004086c9 0x080000000003f006 0x0020000000000fc0

def z545 : W := mkw 0x228858585bb38e07 0x508a2161616ece38 0x990c78780ff38e35 0x326431e1e03fce38

def z546 : W := mkw 0x2e8d7a5848f52406 0x78ba35e96123d490 0x800c787800f00010 0x320031e1e003c000

def z547 : W := mkw 0x57df05ef2ddc5dc8 0xc95f7c17bcb77177 0xd7ff07ff0ffc7ffb 0xef5ffc1ffc3ff1ff

def z548 : W := mkw 0x63fadcdcdfbbcf0f 0x518feb73737eef3c 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z549 : W := mkw 0xdd47272724085148 0x07751c9c9c902145 0x44030707000c71ca 0x89100c1c1c0031c7

def z550 : W := mkw 0x04cf000000000000 0x00133c0000000000 0x02ff000000000000 0x600bfc0000000000

def z551 : W := mkw 0x0000010130009240 0x0000000404c00249 0x64000087f0000fc1 0x859000021fc0003f

def z552 : W := mkw 0x0000000010008200 0x0000000000400208 0x2b008080f0038e05 0x04ac020203c00e38

def z553 : W := mkw 0xfefffffffbf7bed7 0x57fbffffffefdefb 0xffffffffffffffff 0xffffffffffffffff

def z554 : W := mkw 0x1405002200440080 0x8850140088011002 0x0000000000000000 0x0000000000000000

def z555 : W := mkw 0x2030d8d8d3338e07 0x5080c363634cce38 0xa800f8f8f0038e05 0x16a003e3e3c00e38

def z556 : W := mkw 0x8000111170009252 0x0200004445c00249 0x20000000f0000000 0x0080000003c00000

def z557 : W := mkw 0x0800260000006000 0x2020009800000180 0x0000070000007002 0x0800001c000001c0

def z558 : W := mkw 0x2000581040210006 0x1080016041008400 0x0000780000000000 0x100001e000000000

def z559 : W := mkw 0x0feffe185effe602 0x383fbff8617bff98 0xbbfffff8fffffe3f 0x7eefffffe3fffff8

def z560 : W := mkw 0x47ff8585bfcedb49 0x091ffe1616ff3b6d 0x7fff8787ffffffff 0xedfffe1e1fffffff

def z561 : W := mkw 0x22b8c0c88b920c05 0x508ae303222e4830 0x93fc00f80ff00e31 0x664ff003e03fc038

def z562 : W := mkw 0x201000c081000805 0x4080400302040020 0x0000000000000000 0x0000000000000000

def z563 : W := mkw 0xffffffffffff8f87 0xdffffffffffffe3e 0xffffffffffff8ffd 0xfffffffffffffe3f

def z564 : W := mkw 0xfcfffff7f2238207 0x17f3ffffdfc88e08 0xeafffffff0038004 0x7fabffffffc00e00

def z565 : W := mkw 0x40000101b0009249 0x0100000406c00249 0x20000000f0000000 0x0080000003c00000

def z566 : W := mkw 0x6fffffddffffff4f 0x79bfffff77fffffd 0xffffffffffffffff 0xffffffffffffffff

def z567 : W := mkw 0x0000000800100400 0x0000000020004010 0x830c00f800f00e11 0x260c3003e003c038

def z568 : W := mkw 0x0fcf26000ccc6000 0x283f3c9800333180 0x13ff07000ffc703a 0x684ffc1c003ff1c0

def z569 : W := mkw 0xa800721040000000 0x06a001c841000000 0x0000780000000000 0x100001e000000000

def z570 : W := mkw 0xe972f795f70adb49 0x07a5cbde57dc2b6d 0x7ff3ff87ff0fffef 0xddffcffe1ffc3fff

def z571 : W := mkw 0xe820ff11e2236000 0x37a083fc47888d80 0x2800ff00f003f006 0x18a003fc03c00fc0

def z572 : W := mkw 0xbe8d7a7248e52000 0x3efa35e9c9239480 0x800c787800f00010 0x320031e1e003c000

def z573 : W := mkw 0xf01011f7f1009b49 0x07c04047dfc4026d 0xe40000fff0000fc1 0x87900003ffc0003f

def z574 : W := mkw 0x81053b3b777fffdb 0x020414ecedddffff 0xff0fffffffffffff 0xbffc3fffffffffff

def z575 : W := mkw 0x22b8d8d0dba38a07 0x508ae363436e8e28 0x38f0f800ff038024 0x50e3c3e003fc0e00

def z576 : W := mkw 0x0010008401000900 0x0000400210040024 0x4400008700000fc1 0x851000021c00003f

def z577 : W := mkw 0x57df01efbddc9fc9 0xc95f7c07bef7727f 0xf7ff00fffffc0ff9 0xe7dffc03fffff03f

def z578 : W := mkw 0x2feffe10deefe207 0x38bfbff8437bbf88 0x3bffff00fffff03e 0x78effffc03ffffc0

def z579 : W := mkw 0xf01011fff01096d2 0x07c04047ffc0425b 0xe40000fff0000fc1 0x87900003ffc0003f

def z580 : W := mkw 0x201018d8d1318e07 0x408040636344c638 0xab0cf8f8f0f38e15 0x36ac33e3e3c3ce38

def z581 : W := mkw 0x57fa85c5bf8adb49 0xc95fea1716fe2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z582 : W := mkw 0x0feac4000e8a4000 0x383fab10003a2900 0x1bf387000f0ff02e 0x486fce1c003c3fc0

def z583 : W := mkw 0x37df10fedddc8f87 0xc8df7c43fb77723e 0xf7ff00fffffc0ff9 0xe7dffc03fffff03f

def z584 : W := mkw 0x17ff84ee0fde4d80 0xc85ffe13b83f7936 0xdfff87ff0fffffff 0xef7ffe1ffc3fffff

def z585 : W := mkw 0x1fffe6ee0ddc0d80 0xc87fff9bb8377036 0xd7ffffff0ffc0ff9 0xff5ffffffc3ff03f

def z586 : W := mkw 0x01000000044c0180 0x8804000000113006 0x04000000000c01c8 0x8010000000003007

def z587 : W := mkw 0x001000c801100c00 0x4000400320044030 0x800000f800000e01 0x06000003e0000038

def z588 : W := mkw 0x0c8d620000000000 0x0032358800000000 0x000c780000000000 0x300031e000000000

def z589 : W := mkw 0x0200080008e52000 0x3808002000239480 0x0000000000f00010 0x000000000003c000

def z590 : W := mkw 0x17ff80ee9fde8f81 0xc85ffe03ba7f7a3e 0xffff80ffffff8ffd 0xe7fffe03fffffe3f

def z591 : W := mkw 0xc0153bbff175bfdb 0x030054eeffc5d6ff 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z592 : W := mkw 0x4fefef052eef7148 0x393fbfbc14bbbdc5 0x5fffff070ffff1fe 0xf97ffffc1c3fffc7

def z593 : W := mkw 0x23b8d8d8dfffee07 0x788ee363637fffb8 0xbbfcf8f8fffffe3f 0x76eff3e3e3fffff8

def z594 : W := mkw 0x07df00c80ddc0c00 0x481f7c0320377030 0x93ff00f80ffc0e39 0x664ffc03e03ff038

def z595 : W := mkw 0x0000101850108602 0x0000004061404218 0xa00000f8f0000e01 0x06800003e3c00038

def z596 : W := mkw 0x030008001feffb49 0x380c0020007fbfed 0x1d0000000fffffff 0x80740000003fffff

def z597 : W := mkw 0x4ffac585bf8adb49 0x393feb1616fe2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z598 : W := mkw 0x22a8d858dab38607 0x508aa361636ace18 0xa80cf878f0f38014 0x32a033e1e3c3ce00

def z599 : W := mkw 0xfcfff7ffe0540480 0x07f3ffdfff815012 0xe7fffffff0fc0fd9 0xff9fffffffc3f03f

def z600 : W := mkw 0x0020800092028201 0x0000820002480a08 0x28008000f0038004 0x00a0020003c00e00

def z601 : W := mkw 0x20b8d8d8d0318602 0x0082e3636340c618 0xabfcf8f8f0f38e15 0x76aff3e3e3c3ce38

def z602 : W := mkw 0x03a8c8000eef6000 0x380ea320003bbd80 0x1bfcf8000ffff03e 0x706ff3e0003fffc0

def z603 : W := mkw 0x8fefff336eef6000 0x3a3fbffccdbbbd80 0xfbfffffffffff03e 0x7fefffffffffffc0

def z604 : W := mkw 0x82adfb3b7af7b6d2 0x120ab7ecedebdedb 0xffffffffffffffff 0xffffffffffffffff

def z605 : W := mkw 0x01000101370adb49 0x0004000404dc2b6d 0x7f038787ff0fffef 0x8dfc0e1e1ffc3fff

def z606 : W := mkw 0x7ffac4c48d880900 0xcdffeb1312362024 0x10f000000f000020 0x4043c000003c0000

def z607 : W := mkw 0x17da00cc0d980d00 0xc85f680330366034 0x93fc00f80ff00e31 0x664ff003e03fc038

def z608 : W := mkw 0x3c88404000000000 0x04f2210100000000 0x0000000000000000 0x0000000000000000

def z609 : W := mkw 0xfcfff7fff1108e07 0x47f3ffdfffc44238 0xe2fffffff0000e01 0x7f8bffffffc00038

def z610 : W := mkw 0xe820f711f202d249 0x07a083dc47c80b49 0x2800ff00f003f006 0x18a003fc03c00fc0

def z611 : W := mkw 0x17df08ee1dfdbfd2 0xc85f7c23b877f6ff 0xdfff00ff0fffffff 0xe77ffc03fc3fffff

def z612 : W := mkw 0xfcfffff7e0652000 0x07f3ffffdf819480 0xebfffffff0fff01e 0x7fafffffffc3ffc0

def z613 : W := mkw 0x17df00c40dcc0900 0xc85f7c0310373024 0x13ff00000ffc0038 0x604ffc00003ff000

def z614 : W := mkw 0x01728084970a8b01 0x0005ca02125c2a2c 0x7ff38087ff0f8fed 0xc5ffce021ffc3e3f

def z615 : W := mkw 0x00052b013065b240 0x000014ac04c196c9 0x6f0fff87f0ffffdf 0xbdbc3ffe1fc3ffff

def z616 : W := mkw 0xfccf777760000000 0x07f33ddddd800000 0xc00f7f7f00000000 0x3b003dfdfc000000

def z617 : W := mkw 0x1fffeee60eef6000 0x387fffbb983bbd80 0xdbffffff0ffff03e 0x7f6ffffffc3fffc0

def z618 : W := mkw 0x4372858dbfdedfc9 0xc90dca1636ff7b7f 0x7ff38787ffffffff 0xcdffce1e1fffffff

def z619 : W := mkw 0x20001010d0008207 0x0080004043400208 0x20000000f0000000 0x0080000003c00000

def z620 : W := mkw 0x17cf00260ccc0180 0x885f3c0098333006 0x57ff00070ffc01f8 0xe15ffc001c3ff007

def z621 : W := mkw 0x0eadee000ae76000 0x383ab7b8002b9d80 0x080cff0000f3f016 0x382033fc0003cfc0

def z622 : W := mkw 0x617295ddf71adf4f 0x4185ca5777dc6b7d 0xfff387ffff0fffef 0xcfffce1ffffc3fff

def z623 : W := mkw 0xc1473f3f747df7da 0x03051cfcfdd1f7df 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z624 : W := mkw 0x0000080000210000 0x0000002000008400 0x0b0cf80000f38014 0x302c33e00003ce00

def z625 : W := mkw 0x80053b337021b252 0x020014eccdc086c9 0xea0ffffff003f006 0x3fa83fffffc00fc0

def z626 : W := mkw 0x80053a3a5075a692 0x020014e8e941d69a 0xab0cf8f8f0f38e15 0x36ac33e3e3c3ce38

def z627 : W := mkw 0x000009093075b6d2 0x0000002424c1d6db 0x6f038787f0ffffdf 0x8dbc0e1e1fc3ffff

def z628 : W := mkw 0x00002a0000212000 0x000000a800008480 0x0800ff000003f006 0x182003fc00000fc0

def z629 : W := mkw 0xc17295bff71adfdb 0x0305ca56ffdc6b7f 0xfff387ffff0fffef 0xcfffce1ffffc3fff

def z630 : W := mkw 0x8feffe3a4eff6492 0x3a3fbff8e93bfd92 0x9bffff780ffff03e 0x7a6ffffde03fffc0

def z631 : W := mkw 0x0eefee000aa30000 0x103bbfb8002a8c00 0x1bffff000ff38034 0x786ffffc003fce00

def z632 : W := mkw 0x41728585a5080900 0x0105ca1616942024 0x77f38787ff0c0fe9 0xcddfce1e1ffc303f

def z633 : W := mkw 0xffffffffffffee07 0x7fffffffffffffb8 0xfbfffffffffffe3f 0x7feffffffffffff8

def z634 : W := mkw 0xc025bf3bf277f6db 0x030096fcefc9dfdb 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z635 : W := mkw 0x01000000044c6000 0x2804000000113180 0x00000000000c700a 0x00000000000031c0

def z636 : W := mkw 0x20b8d8d0d2238207 0x1082e36343488e08 0xaafcf8f8f0038004 0x76abf3e3e3c00e00

def z637 : W := mkw 0xfcfffffff0318602 0x07f3ffffffc0c618 0xebfffffff0f38e15 0x7fafffffffc3ce38

def z638 : W := mkw 0x8005333b7054b6d2 0x020014ccedc152db 0xe40307fff00c7fcb 0x8f900c1fffc031ff

def z639 : W := mkw 0x40208501a0000000 0x0100821406800000 0x20008700f0000000 0x0880021c03c00000

def z640 : W := mkw 0x80003b3b7031b6d2 0x020000ecedc0c6db 0xec00fffff003ffc7 0x9fb003ffffc00fff

def z641 : W := mkw 0x1000006a00100480 0xc0400001a8004012 0x8000007800000000 0x02000001e0000000

def z642 : W := mkw 0x368d587a48f50486 0xd8da3561e923d412 0x800c787800f00010 0x320031e1e003c000

def z643 : W := mkw 0x0000181050218202 0x0000006041408608 0x2800f800f0038004 0x10a003e003c00e00

def z644 : W := mkw 0x2030d890d3238a07 0x1080c362434c8e28 0x3bf0f880ff038e25 0x54efc3e203fc0e38

def z645 : W := mkw 0x030000000d880900 0xc80c000000362024 0x100000000f000020 0x00400000003c0000

def z646 : W := mkw 0x4177af85b76ffb49 0x0105debe16ddbfed 0x7fffff87ffffffff 0xfdfffffe1fffffff

def z647 : W := mkw 0x557785a7b74edbc9 0x8955de169edd3b6f 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z648 : W := mkw 0x62b8ddd9fbb3de4f 0x518ae37767eecf79 0xbbfcfff8fff3fe37 0x7eeff3ffe3ffcff8

def z649 : W := mkw 0x22bdd8fadbf78e87 0x508af763eb6fde3a 0xfffff8ffffff8ffd 0xf7ffffe3fffffe3f

def z650 : W := mkw 0x0fefe6000ece6000 0x383fbf98003b3980 0x10f307000f0c702a 0x4843cc1c003c31c0

def z651 : W := mkw 0xfc5737f7e0000000 0x07f15cdfdf800000 0xe00307fff0000000 0x0f800c1fffc00000

def z652 : W := mkw 0x00053a185075a602 0x000014e86141d698 0xab0ffff8f0fffe1f 0x3eac3fffe3c3fff8

def z653 : W := mkw 0x0142000004080000 0x0005080000102000 0x13f300000f0c0028 0x404fcc00003c3000

def z654 : W := mkw 0x22b8d8d8c8b10406 0x508ae3636322c410 0xa2fcf8f8f0f00010 0x768bf3e3e3c3c000

def z655 : W := mkw 0xfefffff7eaa30000 0x17fbffffdfaa8c00 0xfbfffffffff38034 0x7fefffffffffce00

def z656 : W := mkw 0x2020c00082020005 0x1080830002080800 0x0000000000000000 0x0000000000000000

def z657 : W := mkw 0x1688004008800000 0xc85a200100220000 0x0000000000000000 0x0000000000000000

def z658 : W := mkw 0x8d473f3b747df6d2 0x2a351cfcedd1f7db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z659 : W := mkw 0x8005333370009240 0x020014cccdc00249 0xef0ffffff00fffcf 0xbfbc3fffffc03fff

def z660 : W := mkw 0x0fefee080fff6d80 0xf83fbfb8203ffdb6 0x1fffff000fffffff 0xf87ffffc003fffff

def z661 : W := mkw 0x4fffee848fef6909 0x393fffba123fbda4 0x1bffff000ffff03e 0x786ffffc003fffc0

def z662 : W := mkw 0x1542000404080100 0x8855080010102004 0x0000000000000000 0x0000000000000000

def z663 : W := mkw 0x148d006200000000 0x0052340188000000 0x800c007800000000 0x22003001e0000000

def z664 : W := mkw 0xe820ff11f021b252 0x07a083fc47c086c9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z665 : W := mkw 0x43fa85cdbf9adf49 0x410fea1736fe6b7d 0xffff87ffffffffff 0xeffffe1fffffffff

def z666 : W := mkw 0x63fac5c5bf8adb4d 0x518feb1716fe2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z667 : W := mkw 0x2020d818d2338607 0x108083606348ce18 0xab0cf8f8f0f38e15 0x36ac33e3e3c3ce38

def z668 : W := mkw 0x0100000004085148 0x0004000000102145 0x04000000000c71ca 0x80100000000031c7

def z669 : W := mkw 0x000018185075b6d2 0x000000606141d6db 0xaf0cf8f8f0ffffdf 0xb6bc33e3e3c3ffff

def z670 : W := mkw 0x17ffc8ee0fff0d80 0xd85fff23b83ffc36 0xdffff8ff0fff8ffd 0xf77fffe3fc3ffe3f

def z671 : W := mkw 0x0005002200440080 0x0000140088011002 0x44030007000c01c8 0x81100c001c003007

def z672 : W := mkw 0x203090d8d3128e07 0x4080c243634c4a38 0xbbf080f8ff038e25 0x46efc203e3fc0e38

def z673 : W := mkw 0x97df23ef2ddc3dd0 0xca5f7c8fbcb770f7 0xd7ff07ff0ffc7ffb 0xef5ffc1ffc3ff1ff

def z674 : W := mkw 0xbe8d7a7a48b10406 0x56fa35e9e922c410 0x800c787800f00010 0x320031e1e003c000

def z675 : W := mkw 0xe0001111e0000000 0x0780004447800000 0x20000000f0000000 0x0080000003c00000

def z676 : W := mkw 0x0c47260000000000 0x00311c9800000000 0x0003070000000000 0x08000c1c00000000

def z677 : W := mkw 0x0000080000652000 0x0000002000019480 0x0900000000fff01e 0x002400000003ffc0

def z678 : W := mkw 0xefefff11eeef6000 0x3fbfbffc47bbbd80 0x3bffff00fffff03e 0x78effffc03ffffc0

def z679 : W := mkw 0x020018185bb38e07 0x50080060616ece38 0xbb0cf8f8fff38e35 0x36ec33e3e3ffce38

def z680 : W := mkw 0x1ffac4c40f8a4900 0xf87feb13103e2924 0x10f000000f000020 0x4043c000003c0000

def z681 : W := mkw 0x41208501b70adb49 0x0104821406dc2b6d 0x3d008700ff0fffef 0x88f4021c03fc3fff

def z682 : W := mkw 0x22bdfad8dbf7ae07 0x508af7eb636fdeb8 0xbbfffff8fffffe3f 0x7eefffffe3fffff8

def z683 : W := mkw 0xc800270120000000 0x0720009c04800000 0x0000070000000000 0x0800001c00000000

def z684 : W := mkw 0x23b8d8d8dfbbdf4f 0x508ee363637eef7d 0xbffcf8f8ffffffff 0xf6fff3e3e3ffffff

def z685 : W := mkw 0x4972ef85b72bfb49 0x3125cbbe16dcafed 0x7ff3ff87ff0fffef 0xddffcffe1ffc3fff

def z686 : W := mkw 0x22a8d810daa38207 0x108aa360436a8e08 0x3bfcf800fff38034 0x70eff3e003ffce00

def z687 : W := mkw 0x02a8c8081bb38e07 0x500aa320206ece38 0x1bfcf8000ff38e35 0x706ff3e0003fce38

def z688 : W := mkw 0x40308585b302db49 0x0100c21616cc0b6d 0x6c008787f003ffc7 0x8db0021e1fc00fff

def z689 : W := mkw 0x8005113b705496d2 0x02001444edc1525b 0xe70f00fff0fc0fd9 0xa79c3c03ffc3f03f

def z690 : W := mkw 0x4000010520001148 0x0100000414800045 0x44000007000001c0 0x811000001c000007

def z691 : W := mkw 0x14da00c400000000 0x0053680310000000 0x00f0000000000000 0x4003c00000000000

def z692 : W := mkw 0x155700ee055c0d80 0xc8555c03b8157036 0xc40300ff000c0fc9 0x87100c03fc00303f

def z693 : W := mkw 0x37fad8dcdfbb8f07 0xd8dfeb63737eee3c 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z694 : W := mkw 0x6172dd95f72bdb4f 0x1185cb7657dcaf6d 0x7ff3ff87ff0fffef 0xddffcffe1ffc3fff

def z695 : W := mkw 0x40208501b202d249 0x0100821406c80b49 0x6f038787f00fffcf 0x8dbc0e1e1fc03fff

def z696 : W := mkw 0x41729d9df73bdf4b 0x0105ca7677dcef7d 0xffffffffffffffff 0xffffffffffffffff

def z697 : W := mkw 0xfcffffffe0752492 0x07f3ffffff81d492 0xe2fffffff0f00010 0x7f8bffffffc3c000

def z698 : W := mkw 0x0defe600060a4000 0x0037bf9800182900 0x1bffff000f0ff02e 0x786ffffc003c3fc0

def z699 : W := mkw 0x7dfac4c4870a4909 0x05f7eb13121c2924 0x10f000000f000020 0x4043c000003c0000

def z700 : W := mkw 0x03628c000eef6000 0x380d8a30003bbd80 0x1bf387000ffff03e 0x486fce1c003fffc0

def z701 : W := mkw 0x80003b117021b252 0x020000ec45c086c9 0x6f03ff87f00fffcf 0x9dbc0ffe1fc03fff

def z702 : W := mkw 0x17df00e60ccc0000 0x085f7c0398333000 0xd3ff00ff0ffc0038 0x674ffc03fc3ff000

def z703 : W := mkw 0x4020840082024009 0x0100821002080900 0x0000000000000000 0x0000000000000000

def z704 : W := mkw 0x00052a0000652000 0x000014a800019480 0x000c780000f00010 0x300031e00003c000

def z705 : W := mkw 0xfefff7ffe9900c00 0x47fbffdfffa64030 0xf3fffffffff00e31 0x7fcfffffffffc038

def z706 : W := mkw 0x16df00ee08d40480 0xc85b7c03b8235012 0xc2ff00ff00f00010 0x670bfc03fc03c000

def z707 : W := mkw 0xf872f7f7e0000000 0x07e1cbdfdf800000 0xe2f3fffff0000000 0x5f8bcfffffc00000

def z708 : W := mkw 0x2ffff6d0cf8a4805 0x78bfffdb433e2920 0xb2fffff8ff000020 0x7ecbffffe3fc0000

def z709 : W := mkw 0x34fad0d4c0000000 0x00d3eb4353000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z710 : W := mkw 0x03adea000eef6000 0x380eb7a8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z711 : W := mkw 0xfcfff7f7e1000900 0xc7f3ffdfdf840024 0xe2fffffff0000000 0x7f8bffffffc00000

def z712 : W := mkw 0xfcfff7f7e0442000 0x07f3ffdfdf811080 0xe2fffffff00c700a 0x7f8bffffffc031c0

def z713 : W := mkw 0x35ffd0f6c44c0180 0x88d7ff43db113006 0xe6fff8fff00c01c8 0xf79bffe3ffc03007

def z714 : W := mkw 0xa820ff11f223f257 0x32a083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z715 : W := mkw 0xfcfff7f7e00010d0 0x07f3ffdfdf800043 0xe6fffffff00001c0 0xff9bffffffc00007

def z716 : W := mkw 0x80052a2a1075b6d2 0x020014a8a841d6db 0x0d00000000ffffdf 0x803400000003ffff

def z717 : W := mkw 0xe820ff11f223b257 0x17a083fc47c88ec9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z718 : W := mkw 0x22b8d0d8cb920c05 0x508ae343632e4830 0xb3fcf8f8fff00e31 0x76cff3e3e3ffc038

def z719 : W := mkw 0xfcfaf7f7e0000000 0x07f3ebdfdf800000 0xe0f0fffff0000000 0x5f83c3ffffc00000

def z720 : W := mkw 0x0d472e08147df6d2 0x28351cb82051f7db 0x0d03070000ffffdf 0x88340c1c0003ffff

def z721 : W := mkw 0xe8a8f751e0000000 0x07a2a3dd47800000 0xa00cff78f0000000 0x3a8033fde3c00000

def z722 : W := mkw 0x2d5736d8d55cee07 0x68b55cdb635573b8 0xa00307f8f00c7e0b 0x0e800c1fe3c031f8

def z723 : W := mkw 0x0005193b707596c2 0x00001464edc1d65b 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z724 : W := mkw 0x4fefee040eef6108 0x393fbfb8103bbd84 0x1bffff000ffff03e 0x786ffffc003fffc0

def z725 : W := mkw 0x22b8d8d8dbb39ed7 0x508ae363636ece7b 0xbffcf8f8fff38ff5 0xf6fff3e3e3ffce3f

def z726 : W := mkw 0xfcfff7f7e1000900 0x07f3ffdfdf840024 0xe6fffffff0000fc1 0xff9bffffffc0003f

def z727 : W := mkw 0xfcfad5f7e0000000 0x07f3eb57df800000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z728 : W := mkw 0x029800cc09900d00 0x400a600330264034 0xd7fc00ff0ff00ff1 0xe75ff003fc3fc03f

def z729 : W := mkw 0xeb20f719eddc0d80 0xcfac83dc67b77036 0x3500ff00fffc0ff9 0x98d403fc03fff03f

def z730 : W := mkw 0x22a8d818dab38607 0x108aa360636ace18 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z731 : W := mkw 0x1830eeee03336d80 0xf060c3bbb80ccdb6 0xcc00ffff0003ffc7 0x9f3003fffc000fff

def z732 : W := mkw 0xfc8d7373e0000000 0x07f235cdcf800000 0xa00c7878f0000000 0x328031e1e3c00000

def z733 : W := mkw 0x07efae000eef6000 0x081fbeb8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z734 : W := mkw 0xfefff7f7e8800000 0x07fbffdfdfa20000 0xf3fffffffff00030 0x7fcfffffffffc000

def z735 : W := mkw 0x80053b3b60752480 0x020014eced81d492 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z736 : W := mkw 0xf0fad5f7e0000000 0x07c3eb57df800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z737 : W := mkw 0x01000808167ff6d2 0x000400202059ffdb 0x1d0000000fffffff 0x80740000003fffff

def z738 : W := mkw 0x1547082e147db7d2 0x88551c20b851f6df 0x4d03000700ffffdf 0x81340c001c03ffff

def z739 : W := mkw 0x56ad856bbad6d6c9 0xc95ab615aeeb5b5b 0xa80c8778f0f3f016 0x2aa0321de3c3cfc0

def z740 : W := mkw 0x9c05333360000000 0x067014cccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z741 : W := mkw 0x000508081075b6d2 0x000014202041d6db 0x0f0f000000ffffdf 0xa03c3c000003ffff

def z742 : W := mkw 0x60fad4d4c0000000 0x0183eb5353000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z743 : W := mkw 0x030008081fbbcf0f 0x500c0020207eef3c 0x190000000ff38e35 0x00640000003fce38

def z744 : W := mkw 0x030008081fbb8f07 0x500c0020207eee3c 0x1d0000000fff8ffd 0x80740000003ffe3f

def z745 : W := mkw 0x8000331160000000 0x020000cc45800000 0xa20cfff8f0000000 0x3e8833ffe3c00000

def z746 : W := mkw 0xdd472727244c0000 0x0f751c9c9c913000 0x40030707000c0008 0x09000c1c1c003000

def z747 : W := mkw 0xf01033f7e0000000 0x07c040cfdf800000 0xe000fffff0000000 0x1f8003ffffc00000

def z748 : W := mkw 0x72b8d8dcdbb38e07 0x55cae363736ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z749 : W := mkw 0x020008081ab38607 0x50080020206ace18 0x0800000000f38014 0x002000000003ce00

def z750 : W := mkw 0xa2bdf3f3eb820805 0x528af7cfcfae0820 0xf2ffffffff000020 0x7fcbfffffffc0000

def z751 : W := mkw 0xbd8d7272570adb49 0x06f635c9c95c2b6d 0x9d0c78780f0fffef 0xb27431e1e03c3fff

def z752 : W := mkw 0x4972c585b70adb49 0x3125cb1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z753 : W := mkw 0xf01011f7e0000000 0x07c04047df800000 0xe20cf8fff0000000 0x378833e3ffc00000

def z754 : W := mkw 0xde472f2f3bb38e07 0x57791cbcbceece38 0x590307070ff38e35 0x09640c1c1c3fce38

def z755 : W := mkw 0x6972c585b70adb49 0x05a5cb1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z756 : W := mkw 0xa0b8d1f3e0000000 0x0282e347cf800000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z757 : W := mkw 0xf01011fff1109f4f 0x47c04047ffc4427d 0xe40000fff0000fc1 0x87900003ffc0003f

def z758 : W := mkw 0xf31019f7eeef6000 0x3fcc4067dfbbbd80 0xf90000fffffff03e 0x07e40003ffffffc0

def z759 : W := mkw 0xf4df33f7e0000000 0x07d37ccfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z760 : W := mkw 0xfefff7f7ea820000 0x17fbffdfdfaa0800 0xf2ffffffff000020 0x7fcbfffffffc0000

def z761 : W := mkw 0x020008081bb39ed7 0x50080020206ece7b 0x1d0000000ff38ff5 0x80740000003fce3f

def z762 : W := mkw 0xf030d1f7e0000000 0x07c0c347df800000 0xe000f8fff0000000 0x178003e3ffc00000

def z763 : W := mkw 0x41728c8c977fffdb 0x0105ca32325dffff 0x1df000000fffffff 0xc077c000003fffff

def z764 : W := mkw 0x8fead53b7e9ad6d2 0x3a3fab54edfa6b5b 0xf4f000ffff000fe1 0xc7d3c003fffc003f

def z765 : W := mkw 0x415205853508db48 0x0105481614d4236d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z766 : W := mkw 0xdd472727244c6180 0xaf751c9c9c913186 0x44030707000c71ca 0x89100c1c1c0031c7

def z767 : W := mkw 0x0fefee040eef6100 0x383fbfb8103bbd84 0x5fffff070ffff1fe 0xf97ffffc1c3fffc7

def z768 : W := mkw 0x17da08cc1fbb8f07 0xd85f6823307eee3c 0x19f000000ff38e35 0x4067c000003fce38

def z769 : W := mkw 0x3e8d7a7a48f52486 0xf8fa35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z770 : W := mkw 0xe830f7d1e0000000 0x07a0c3df47800000 0xa000fff8f0000000 0x1e8003ffe3c00000

def z771 : W := mkw 0xc1472f2f377fffdb 0x03051cbcbcddffff 0x5d0307070fffffff 0x89740c1c1c3fffff

def z772 : W := mkw 0xc177bebec77f6d9b 0x0305defafb1dfdb6 0x90fc78780ff00030 0x7243f1e1e03fc000

def z773 : W := mkw 0x0142010134089240 0x0005080404d02249 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z774 : W := mkw 0xfcfff7f7e0442090 0x07f3ffdfdf811082 0xe2fffffff0000000 0x7f8bffffffc00000

def z775 : W := mkw 0xf4ffd1f7e0000000 0x07d3ff47df800000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z776 : W := mkw 0x22a8d858dab38607 0x508aa361636ace18 0xbbfcf878fff38034 0x72eff3e1e3ffce00

def z777 : W := mkw 0x81472327244c31d0 0x02051c8c9c9130c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z778 : W := mkw 0x5d728585b70adb49 0x0575ca1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z779 : W := mkw 0xf8b8f7f7e0000000 0x07e2e3dfdf800000 0xe2fcfffff0000000 0x7f8bf3ffffc00000

def z780 : W := mkw 0x5ffac4c48f8a4909 0xf97feb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z781 : W := mkw 0x0200080818b18606 0x500800202062c618 0x0900000000f38e15 0x002400000003ce38

def z782 : W := mkw 0x22b8d8d8dbb39e47 0x508ae363636ece79 0xbffcf8f8ffffffff 0xf6fff3e3e3ffffff

def z783 : W := mkw 0xa805733360000000 0x06a015cccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z784 : W := mkw 0x97df33f76d880900 0xca5f7ccfddb62024 0xf2ffffffff000020 0x7fcbfffffffc0000

def z785 : W := mkw 0x17da00ee0ddc0d80 0xc85f6803b8377036 0xd5f000ff0ffc0ff9 0xc757c003fc3ff03f

def z786 : W := mkw 0xfffff7f7eece4000 0x0fffffdfdfbb3900 0xfbfffffffffff03e 0x7fefffffffffffc0

def z787 : W := mkw 0xfdfff7f7e44c31d0 0x8ff7ffdfdf9130c7 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z788 : W := mkw 0x95df33f7644c31d0 0x8a577ccfdd9130c7 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z789 : W := mkw 0xae8d7a7a48f52496 0x7aba35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z790 : W := mkw 0xfdfff7f7e44c71d8 0x07f7ffdfdf9131c7 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z791 : W := mkw 0x22b8d8d0dba38a01 0x108ae363436e8e28 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z792 : W := mkw 0x74ffd5f7e0000000 0x01d3ff57df800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z793 : W := mkw 0xfcfff7f7e2024009 0x07f3ffdfdf880900 0xe2fffffff0000000 0x7f8bffffffc00000

def z794 : W := mkw 0x6ab8dcd8dbb38e07 0x55aae373636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z795 : W := mkw 0xbcadf272c0000000 0x06f2b7c9cb000000 0xa00cf878f0000000 0x328033e1e3c00000

def z796 : W := mkw 0x000008081175bed7 0x400000202045d6fb 0x0d00000000ffffdf 0x803400000003ffff

def z797 : W := mkw 0x2088505040000000 0x0082214141000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z798 : W := mkw 0xfdfff7f7e5080900 0x07f7ffdfdf942024 0xf2ffffffff000020 0x7fcbfffffffc0000

def z799 : W := mkw 0xfdfff7f7e70a4909 0x07f7ffdfdf9c2924 0xf7ffffffff0c0fe9 0xffdffffffffc303f

def z800 : W := mkw 0x14df10f640000000 0x00537c43d9000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z801 : W := mkw 0x17df22ee0ddc0d80 0xc85f7c8bb8377036 0xd7ffffff0ffc0ff9 0xff5ffffffc3ff03f

def z802 : W := mkw 0x0fcf6a000ced2000 0x383f3da80033b480 0x1bffff000ffff03e 0x786ffffc003fffc0

def z803 : W := mkw 0x03efee000eef6000 0x100fbfb8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z804 : W := mkw 0xc177b7b7e44c71d8 0x0305dededf9131c7 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z805 : W := mkw 0x4e9d6b85b9e5bb49 0x393a75ae16e796ed 0x640c7887f0f00fd1 0xb59031e21fc3c03f

def z806 : W := mkw 0x0ceff61040000000 0x0033bfd841000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z807 : W := mkw 0x8c47373360000000 0x02311cdccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z808 : W := mkw 0x0000080811318e07 0x400000202044c638 0x0900000000f38e15 0x002400000003ce38

def z809 : W := mkw 0x70b8d0d4c0000000 0x05c2e34353000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z810 : W := mkw 0xbcfff6f2c0000000 0x06f3ffdbcb000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z811 : W := mkw 0xfdfff7f7e44c7148 0x2ff7ffdfdf9131c5 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z812 : W := mkw 0x57df00ee8ddc0d89 0xc95f7c03ba377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z813 : W := mkw 0x209850d0c0000000 0x0082614343000000 0xa00c78f8f0000000 0x368031e3e3c00000

def z814 : W := mkw 0x21fad0d4c5080900 0x0087eb4353142024 0xf7fff8ffff0c0fe9 0xf7dfffe3fffc303f

def z815 : W := mkw 0x87cf33336ccc0000 0x0a1f3ccccdb33000 0xf3fffffffffc0038 0x7fcffffffffff000

def z816 : W := mkw 0x34bdd0f2c0000000 0x00d2f743cb000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z817 : W := mkw 0xf0bdf3f7e0000000 0x07c2f7cfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z818 : W := mkw 0x028808081bb38e07 0x500a2020206ece38 0x1bfc00000ff38e35 0x606ff000003fce38

def z819 : W := mkw 0x601011d9f1109e4f 0x4180404767c44279 0xa00000f8f0000e01 0x06800003e3c00038

def z820 : W := mkw 0x22b8d8d8c9b10c06 0x508ae3636326c430 0xb3fcf8f8fff00e31 0x76cff3e3e3ffc038

def z821 : W := mkw 0x63ca5d5d6cb9554e 0x518f297575b2e555 0xc40f7f7f00fc71da 0xbb103dfdfc03f1c7

def z822 : W := mkw 0x02b8d8d85bb38e02 0x500ae363616ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z823 : W := mkw 0x0000111160000000 0x0000004445800000 0xe20ffffff0000000 0x3f883fffffc00000

def z824 : W := mkw 0xb01011fff1109fd7 0xc2c04047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z825 : W := mkw 0x000008081277f6d2 0x300000202049dfdb 0x0d00000000ffffdf 0x803400000003ffff

def z826 : W := mkw 0x81472723244c70d0 0x02051c9c8c9131c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z827 : W := mkw 0x0005321040000000 0x000014c841000000 0xa20ffff8f0000000 0x3e883fffe3c00000

def z828 : W := mkw 0x000008081277f6db 0x000000202049dfdb 0x0d00000000ffffdf 0x803400000003ffff

def z829 : W := mkw 0x8020fb117223b252 0x120083ec45c88ec9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z830 : W := mkw 0x7cfff6d4c0000000 0x05f3ffdb53000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z831 : W := mkw 0xd4ffb7f7e0000000 0x0353fedfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z832 : W := mkw 0x60b8d5d1e0000000 0x0182e35747800000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z833 : W := mkw 0x22b8d8d8dbb3be57 0x508ae363636ecef9 0xbbfcf8f8fff3fe37 0x76eff3e3e3ffcff8

def z834 : W := mkw 0x3fefee400eef6000 0x3cffbfb9003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z835 : W := mkw 0x77df00ee8ddc0d80 0xcddf7c03ba377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z836 : W := mkw 0x1fdf40ee0ddc0d80 0xf87f7d03b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z837 : W := mkw 0x24ffd0d0c0000000 0x0093ff4343000000 0xa2fff8f8f0000000 0x768bffe3e3c00000

def z838 : W := mkw 0x3567d836d66f8387 0x98d59f60db59be0e 0x6c03f807f00f81cc 0x91b00fe01fc03e07

def z839 : W := mkw 0x22b8d8d8cbb30c07 0x508ae363632ecc30 0xb2fcf8f8fff00030 0x76cbf3e3e3ffc000

def z840 : W := mkw 0x02b8d898dbb38e03 0x100ae362636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z841 : W := mkw 0x203098d8d3338e07 0x4080c263634cce38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z842 : W := mkw 0x02a8ea000aa32000 0x100aa3a8002a8c80 0x1bfcff000ff3f036 0x786ff3fc003fcfc0

def z843 : W := mkw 0x17da00cc0d980d00 0xc85f680330366034 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z844 : W := mkw 0x0d67ae00066f6000 0x28359eb80019bd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z845 : W := mkw 0x03628c081fbbce07 0x500d8a30207eef38 0x1bf387000ffffe3f 0x486fce1c003ffff8

def z846 : W := mkw 0x8825f73360000000 0x022097dccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z847 : W := mkw 0x20bdf2d0c0000000 0x0082f7cb43000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z848 : W := mkw 0xa8b8f2d0c0000000 0x06a2e3cb43000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z849 : W := mkw 0x139800ee0ddc0d80 0xc84e6003b8377036 0xd7fc00ff0ffc0ff9 0xe75ff003fc3ff03f

def z850 : W := mkw 0xd01011fff1109fdb 0xc3404047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z851 : W := mkw 0x169d00ee09d40d80 0xc85a7403b8275036 0xd7fc00ff0ff00ff1 0xe75ff003fc3fc03f

def z852 : W := mkw 0xe820ff11f223f252 0x37a083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z853 : W := mkw 0xe0fff7f7e0000000 0x0383ffdfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z854 : W := mkw 0x0288181858b18602 0x000a20606162c618 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z855 : W := mkw 0x22b8d8d8cbb30c00 0x508ae363632ecc30 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z856 : W := mkw 0xbe8d7a7a48f52492 0x3efa35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z857 : W := mkw 0x155700ae055c0d80 0x88555c02b8157036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z858 : W := mkw 0x01628c00062b4000 0x00058a300018ad00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z859 : W := mkw 0x7ffac4c48f8a4900 0xfdffeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z860 : W := mkw 0x020008081af7b6d2 0x10080020206bdedb 0x1d0000000fffffff 0x80740000003fffff

def z861 : W := mkw 0xfffff7f7eece4000 0x3fffffdfdfbb3900 0xf3fffffffffc0038 0x7fcffffffffff000

def z862 : W := mkw 0x030008081fffdfcf 0xd80c0020207fff7f 0x1d0000000fffffff 0x80740000003fffff

def z863 : W := mkw 0x6ffac4c48f8a490d 0x79bfeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z864 : W := mkw 0x80053333600010d0 0x020014cccd800043 0xe60ffffff00001c0 0xbf983fffffc00007

def z865 : W := mkw 0x20b8d0d0c2020000 0x0082e34343080800 0xbbfcf8f8ff038024 0x76eff3e3e3fc0e00

def z866 : W := mkw 0xecfff7d1e0000000 0x07b3ffdf47800000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z867 : W := mkw 0xfcfff7f7e2020000 0x07f3ffdfdf880800 0xfbffffffff038024 0x7feffffffffc0e00

def z868 : W := mkw 0x22b8d8dcdbb38f07 0x508ae363736ece3c 0xfffcf8fffff38ff5 0xf7fff3e3ffffce3f

def z869 : W := mkw 0x17da00ee0d980d80 0xc85f6803b8366036 0xd7fc00ff0ff00ff1 0xe75ff003fc3fc03f

def z870 : W := mkw 0x01728185b70a9b41 0x0005ca0616dc2a6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z871 : W := mkw 0x32b8d8dcdbb38f07 0xd0cae363736ece3c 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z872 : W := mkw 0x0200080819b18e07 0x500800202066c638 0x0000000000f00e11 0x000000000003c038

def z873 : W := mkw 0xfdfff7f7e44c0000 0x0ff7ffdfdf913000 0xe2fffffff00c0008 0x7f8bffffffc03000

def z874 : W := mkw 0x8c053b3b7075b6d2 0x2a3014ecedc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z875 : W := mkw 0xfcfff7f7e0442000 0x2ff3ffdfdf811080 0xe2fffffff0000000 0x7f8bffffffc00000

def z876 : W := mkw 0xe820f711e0000000 0x07a083dc47800000 0xa20cfff8f0000000 0x3e8833ffe3c00000

def z877 : W := mkw 0x20b8d0d0c2020005 0x1082e34343080800 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z878 : W := mkw 0x3ffac4c48f8a4905 0xf8ffeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z879 : W := mkw 0x80053b3b70319642 0x020014ecedc0c659 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z880 : W := mkw 0x000009093075b6d2 0x0000002424c1d6db 0x4d03070700ffffdf 0x89340c1c1c03ffff

def z881 : W := mkw 0x16df00ee09d40c80 0x405b7c03b8275032 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z882 : W := mkw 0x95472327244c0180 0x8a551c8c9c913006 0x44030707000c01c8 0x89100c1c1c003007

def z883 : W := mkw 0xfdfff7f7e60a5148 0x07f7ffdfdf982945 0xffffffffff0ff1ee 0xfffffffffffc3fc7

def z884 : W := mkw 0x4fefee008eef6009 0x393fbfb8023bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z885 : W := mkw 0xc805373360000000 0x072014dccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z886 : W := mkw 0xfcfff7f7e1000805 0x47f3ffdfdf840020 0xe2fffffff0000000 0x7f8bffffffc00000

def z887 : W := mkw 0x8feff7336e8a4000 0x3a3fbfdccdba2900 0xf2ffffffff000020 0x7fcbfffffffc0000

def z888 : W := mkw 0x7efacccc9bb38e07 0x55fbeb33326ece38 0x19f000000ff38e35 0x4067c000003fce38

def z889 : W := mkw 0x8005333360440000 0x020014cccd811000 0xe30ffffff0fc0018 0x3f8c3fffffc3f000

def z890 : W := mkw 0x00052a081075b6d2 0x000014a82041d6db 0x0d03070000ffffdf 0x88340c1c0003ffff

def z891 : W := mkw 0x7cfacccc9075b6d2 0x05f3eb333241d6db 0x0df0000000ffffdf 0xc037c0000003ffff

def z892 : W := mkw 0xfcbdf3f7e0000000 0x07f2f7cfdf800000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z893 : W := mkw 0x0967ee00066f6000 0x30259fb80019bd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z894 : W := mkw 0x17df00ee0d980d00 0x405f7c03b8366034 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z895 : W := mkw 0x37df40ee0ddc0d84 0xd8df7d03b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z896 : W := mkw 0x00a8d01040000000 0x0002a34041000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z897 : W := mkw 0x2020d010c0000000 0x0080834043000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z898 : W := mkw 0x60b8d1d5e0000000 0x0182e34757800000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z899 : W := mkw 0x20a8d050c0000000 0x0082a34143000000 0xa00cf878f0000000 0x328033e1e3c00000

def z900 : W := mkw 0x97da3bd57da9bb52 0xca5f68ef55f6a6ed 0x38f0ff00ff03f026 0x58e3c3fc03fc0fc0

def z901 : W := mkw 0x2fefee008eef6005 0x38bfbfb8023bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z902 : W := mkw 0x03eacc000eef6000 0x380fab30003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z903 : W := mkw 0xe820ff11f223f249 0x37a083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z904 : W := mkw 0x8005333360440080 0x020014cccd811002 0xe60ffffff00c01c8 0xbf983fffffc03007

def z905 : W := mkw 0x8000092b3075b6d2 0x02000024acc1d6db 0x4d00000700ffffdf 0x813400001c03ffff

def z906 : W := mkw 0x1fdf22ee0ddc2d80 0xe87f7c8bb83770b6 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z907 : W := mkw 0xfdfff7f7e44c70d0 0x2ff7ffdfdf9131c3 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z908 : W := mkw 0x6fefee008eef6000 0x3dbfbfb8023bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z909 : W := mkw 0x2ab8dcd8dbb3ce07 0x70aae373636ecf38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z910 : W := mkw 0xa020d911f2239257 0x1280836447c88e49 0x2800f800f0038004 0x10a003e003c00e00

def z911 : W := mkw 0x000008081075b6d2 0x000000202041d6db 0x4f03008700ffffdf 0x853c0c021c03ffff

def z912 : W := mkw 0x22b8d8d8dbb38e07 0x508ae363636ece38 0xfffff8ffffff8ffd 0xf7ffffe3fffffe3f

def z913 : W := mkw 0x1747082e1fff8f87 0xd85d1c20b87ffe3e 0x5d0300070fff8ffd 0x81740c001c3ffe3f

def z914 : W := mkw 0x30b8d0f6c0000000 0x00c2e343db000000 0xe2fcf8fff0000000 0x778bf3e3ffc00000

def z915 : W := mkw 0x80003b197031b652 0x020000ec65c0c6d9 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z916 : W := mkw 0x27ffd0d0cccc0000 0x089fff4343333000 0xb3fff8f8fffc0038 0x76cfffe3e3fff000

def z917 : W := mkw 0x030008081fffff4f 0x780c0020207ffffd 0x1d0000000fffffff 0x80740000003fffff

def z918 : W := mkw 0xbe8d7a7a48f52480 0xfefa35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z919 : W := mkw 0xd5472727244c71d8 0x8b551c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z920 : W := mkw 0x8005333360442090 0x020014cccd811082 0xe20ffffff0000000 0x3f883fffffc00000

def z921 : W := mkw 0x97472b2f3dfdbfd2 0xca5d1cacbcf7f6ff 0x5d0307070fffffff 0x89740c1c1c3fffff

def z922 : W := mkw 0xfcfff7f7e0000180 0x87f3ffdfdf800006 0xe6fffffff00001c0 0xff9bffffffc00007

def z923 : W := mkw 0xfefff7f7e8800000 0x3ffbffdfdfa20000 0xe2fffffff0000000 0x7f8bffffffc00000

def z924 : W := mkw 0x01000808147df7da 0x000400202051f7df 0x0d00000000ffffdf 0x803400000003ffff

def z925 : W := mkw 0x030008081fffbfd7 0xd80c0020207ffeff 0x1d0000000fffffff 0x80740000003fffff

def z926 : W := mkw 0x43420d0d3fbbdf4f 0x510d083434feef7d 0x5d0307070fffffff 0x89740c1c1c3fffff

def z927 : W := mkw 0x7ffac4c48f8a4909 0x3dffeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z928 : W := mkw 0xf01011fff1109fd2 0xc7c04047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z929 : W := mkw 0x8005323240000000 0x020014c8c9000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z930 : W := mkw 0xe01011fff1109fdf 0x43804047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z931 : W := mkw 0x9fefee220eef6000 0x3e7fbfb8883bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z932 : W := mkw 0x00053a3a5075a682 0x000014e8e941d69a 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z933 : W := mkw 0x17cf006a0cdc0480 0xc85f3c01a8337012 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z934 : W := mkw 0x228848481bb38e07 0x508a2121206ece38 0x190000000ff38e35 0x00640000003fce38

def z935 : W := mkw 0xf01011fff1109ed7 0x47c04047ffc4427b 0xe40000fff0000fc1 0x87900003ffc0003f

def z936 : W := mkw 0x17cf002e0cdc0580 0x885f3c00b8337016 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z937 : W := mkw 0x95473337644c0180 0x8a551cccdd913006 0xe60ffffff00c01c8 0xbf983fffffc03007

def z938 : W := mkw 0x0fefee000eef6000 0x383fbfb8003bbd80 0x5fffff870fffffff 0xfd7ffffe1c3fffff

def z939 : W := mkw 0x0fefee220eef6000 0x383fbfb8883bbd80 0xdbffffff0ffff03e 0x7f6ffffffc3fffc0

def z940 : W := mkw 0x2030d898d3338e07 0x1080c362634cce38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z941 : W := mkw 0x1fefee620eef6000 0x387fbfb9883bbd80 0x9bffff780ffff03e 0x7a6ffffde03fffc0

def z942 : W := mkw 0x020008081ab38602 0x10080020206ace18 0x190000000ff38e35 0x00640000003fce38

def z943 : W := mkw 0x1fefee220eef6080 0xb87fbfb8883bbd82 0x1bffff000ffff03e 0x786ffffc003fffc0

def z944 : W := mkw 0x22b8d0d0c8800004 0x508ae34343220000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z945 : W := mkw 0xfffff7f7ef8a490d 0x57ffffdfdfbe2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z946 : W := mkw 0x0147002a045c0480 0x00051c00a8117012 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z947 : W := mkw 0x22b8d8d8dab38602 0x108ae363636ace18 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z948 : W := mkw 0x01728585370adb40 0x0005ca1614dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z949 : W := mkw 0x028d002a08d40480 0x000a3400a8235012 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z950 : W := mkw 0x07df00ea0ddc0c80 0x481f7c03a8377032 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z951 : W := mkw 0x2220c8089bb38e07 0x50888320226ece38 0x190000000ff38e35 0x00640000003fce38

def z952 : W := mkw 0x22b8d0d0c8800000 0x008ae34343220000 0xb3fcf8f8fff00030 0x76cff3e3e3ffc000

def z953 : W := mkw 0x22a8d8585ab38606 0x508aa361616ace18 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z954 : W := mkw 0xfcfff7f7e1000909 0x07f3ffdfdf840024 0xe2fffffff0000000 0x7f8bffffffc00000

def z955 : W := mkw 0xbc8d727240000000 0x06f235c9c9000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z956 : W := mkw 0x030008081ffffed7 0x780c0020207ffffb 0x1d0000000fffffff 0x80740000003fffff

def z957 : W := mkw 0x07df00ae0ddc0d80 0x081f7c02b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z958 : W := mkw 0xfffff7f7ef8a0905 0xdfffffdfdfbe2824 0xf2ffffffff000020 0x7fcbfffffffc0000

def z959 : W := mkw 0x6820ff11f223f24f 0x31a083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z960 : W := mkw 0x22b8d8d0cba30805 0x508ae363432e8c20 0xbbfcf8f8fff38034 0x76eff3e3e3ffce00

def z961 : W := mkw 0x20b8d1d1e0000000 0x0082e34747800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z962 : W := mkw 0xf820f773e0000000 0x07e083ddcf800000 0xa000ff78f0000000 0x1a8003fde3c00000

def z963 : W := mkw 0x000008081377bed3 0x00000020204ddefb 0x1d0000000fffffff 0x80740000003fffff

def z964 : W := mkw 0x8005333360000000 0x020014cccd800000 0xe00c78fff0000000 0x378031e3ffc00000

def z965 : W := mkw 0x0fefee000eef6180 0xb83fbfb8003bbd86 0x1fffff000ffff1fe 0xf87ffffc003fffc7

def z966 : W := mkw 0x8d473733644c6000 0x2a351cdccd913180 0xe20ffffff00c700a 0x3f883fffffc031c0

def z967 : W := mkw 0x0352088c1fbb8f07 0x500d4822307eee3c 0x5ff300870fff8ffd 0xc57fcc021c3ffe3f

def z968 : W := mkw 0x68b8d4d0c0000000 0x05a2e35343000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z969 : W := mkw 0xfcfff7f7e0000000 0x07f3ffdfdf800000 0xebfffffff00ff00e 0x7fafffffffc03fc0

def z970 : W := mkw 0x0eadee000ae76000 0x383ab7b8002b9d80 0x1bfcff000ff3f036 0x786ff3fc003fcfc0

def z971 : W := mkw 0xdd472727244c71d8 0x07751c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z972 : W := mkw 0x0aadee000ae76000 0x302ab7b8002b9d80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z973 : W := mkw 0xfcfff7f7e0003050 0x07f3ffdfdf8000c1 0xe2fffffff0007002 0x7f8bffffffc001c0

def z974 : W := mkw 0x01728581b70ada41 0x0005ca1606dc2b69 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z975 : W := mkw 0x8020bb11f223b253 0x020082ec47c88ec9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z976 : W := mkw 0x828d7a3a48f52492 0x120a35e8e923d492 0x800c787800f00010 0x320031e1e003c000

def z977 : W := mkw 0x000008081075a602 0x000000202041d698 0x0900000000fffe1f 0x002400000003fff8

def z978 : W := mkw 0x22b8dcd8dbb3ce07 0x508ae373636ecf38 0xbbfcfff8fff3fe37 0x7eeff3ffe3ffcff8

def z979 : W := mkw 0x41520185b5089b49 0x0105480616d4226d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z980 : W := mkw 0x2cbdf2d0c0000000 0x00b2f7cb43000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z981 : W := mkw 0xfcfff7f7e0000000 0x07f3ffdfdf800000 0xa0fcff78f0000000 0x7a83f3fde3c00000

def z982 : W := mkw 0x00052b2b3075b6c0 0x000014acacc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z983 : W := mkw 0xfefff7f7e8800000 0xcffbffdfdfa20000 0xe2fffffff0000000 0x7f8bffffffc00000

def z984 : W := mkw 0x97df22ee0ddc2d90 0xca5f7c8bb83770b6 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z985 : W := mkw 0xf01011fff1109fc9 0xc7c04047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z986 : W := mkw 0x0025aa0002672000 0x000096a800099c80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z987 : W := mkw 0xfffff7f7ed880900 0xcfffffdfdfb62024 0xf7ffffffff0c0fe9 0xffdffffffffc303f

def z988 : W := mkw 0x07cf002a0ddc0d80 0xc81f3c00a8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z989 : W := mkw 0xfcfff7f7e0440080 0x8ff3ffdfdf811002 0xe2fffffff0000000 0x7f8bffffffc00000

def z990 : W := mkw 0x030008081fffef87 0xf80c0020207fffbe 0x1d0000000fffffff 0x80740000003fffff

def z991 : W := mkw 0xfcfff7f7e0000000 0x07f3ffdfdf800000 0xe0fc78fff0000000 0x7783f1e3ffc00000

def z992 : W := mkw 0x02a8cc000aa34000 0x100aa330002a8d00 0x1bfcff000ff3f036 0x786ff3fc003fcfc0

def z993 : W := mkw 0xfdfff7f7e54c0980 0x8ff7ffdfdf953026 0xf7ffffffff0c0fe9 0xffdffffffffc303f

def z994 : W := mkw 0xbcdf73f760000000 0x06f37dcfdd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z995 : W := mkw 0x7cfad5d5e0000000 0x05f3eb5757800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z996 : W := mkw 0x82052b2b3bf7bed7 0x520814acacefdefb 0x5d0307070fffffff 0x89740c1c1c3fffff

def z997 : W := mkw 0x36b8d8d8dbb38e07 0xd8dae363636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z998 : W := mkw 0x62b8dcd8dbb3ce0f 0x518ae373636ecf38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z999 : W := mkw 0x8f472f2b3efff6d2 0x3a3d1cbcacfbffdb 0x5d0307070fffffff 0x89740c1c1c3fffff

def z1000 : W := mkw 0xbceff77360000000 0x06f3bfddcd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1001 : W := mkw 0x717285c5b70adb49 0x05c5ca1716dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1002 : W := mkw 0xfffff7f7eccc6000 0x2fffffdfdfb33180 0xf3fffffffffc703a 0x7fcffffffffff1c0

def z1003 : W := mkw 0xfcfff7f7e3020801 0x07f3ffdfdf8c0820 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1004 : W := mkw 0xfceff777e0000000 0x07f3bfdddf800000 0xe00fff7ff0000000 0x3b803ffdffc00000

def z1005 : W := mkw 0x023088889bb38e07 0x5008c222226ece38 0x19f000000ff38e35 0x4067c000003fce38

def z1006 : W := mkw 0x805733b760000000 0x02015ccedd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1007 : W := mkw 0xfdfff7f7e44c51c8 0x8ff7ffdfdf913147 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1008 : W := mkw 0xf01533f7e0000000 0x07c054cfdf800000 0xe00c78fff0000000 0x378031e3ffc00000

def z1009 : W := mkw 0x229858d8d9b18e07 0x508a61636366c638 0xb3fc78f8fff00e31 0x76cff1e3e3ffc038

def z1010 : W := mkw 0x22b8d8d8dbb38e07 0x508ae363636ece38 0xbbfffff8fffffe3f 0x7eefffffe3fffff8

def z1011 : W := mkw 0xf01011fff1109fdb 0x07c04047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z1012 : W := mkw 0x8067b73360000000 0x02019edccd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1013 : W := mkw 0x815733b765080900 0x02055ccedd942024 0xf7ffffffff0c0fe9 0xffdffffffffc303f

def z1014 : W := mkw 0xb005337360000000 0x06c014cdcd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1015 : W := mkw 0x229858d859b18e06 0x508a61636166c638 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1016 : W := mkw 0x8005333360001040 0x020014cccd800041 0xe60ffffff00c71ca 0xbf983fffffc031c7

def z1017 : W := mkw 0x8c8d733360000000 0x023235cccd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1018 : W := mkw 0xa2bde3e3abc638d5 0x528af78f8eaf18e3 0x54f307070f0c71ea 0xc953cc1c1c3c31c7

def z1019 : W := mkw 0x000008081175bfd2 0xc00000202045d6ff 0x0d00000000ffffdf 0x803400000003ffff

def z1020 : W := mkw 0x17df00ee0ddc6d80 0xe85f7c03b83771b6 0xd7ff00ff0ffc7ffb 0xe75ffc03fc3ff1ff

def z1021 : W := mkw 0xfdfff7f7e70a5949 0x07f7ffdfdf9c2965 0xf6ffffffff0c71ea 0xffdbfffffffc31c7

def z1022 : W := mkw 0xfffff7f7ef8a4900 0xffffffdfdfbe2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1023 : W := mkw 0x0fcf2e000ced6000 0x283f3cb80033b580 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1024 : W := mkw 0x020008081bf78e87 0x50080020206fde3a 0x1d0000000fff8ffd 0x80740000003ffe3f

def z1025 : W := mkw 0xfffff7f7eece6000 0x3fffffdfdfbb3980 0xf2ffffffff0c702a 0x7fcbfffffffc31c0

def z1026 : W := mkw 0x8000113360000000 0x02000044cd800000 0xe20cf8fff0000000 0x378833e3ffc00000

def z1027 : W := mkw 0xdd472727244c7148 0x2f751c9c9c9131c5 0x44030707000c71ca 0x89100c1c1c0031c7

def z1028 : W := mkw 0x030008081fbb8f07 0xd80c0020207eee3c 0x190000000ff38e35 0x00640000003fce38

def z1029 : W := mkw 0x2dfff6d0c44c6000 0x28b7ffdb43113180 0xa2fffff8f00c700a 0x7e8bffffe3c031c0

def z1030 : W := mkw 0x0feacc081fbbce07 0x783fab30207eef38 0x19f000000ff38e35 0x4067c000003fce38

def z1031 : W := mkw 0x020008081bb3de4f 0x50080020206ecf79 0x190000000ff3fe37 0x00640000003fcff8

def z1032 : W := mkw 0x5fdf04ee0ddc0d80 0xcd7f7c13b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1033 : W := mkw 0xfc5737f7e0000000 0x07f15cdfdf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1034 : W := mkw 0x020008081bb39e47 0x50080020206ece79 0x1d0000000fffffff 0x80740000003fffff

def z1035 : W := mkw 0x41728585b5089b40 0x0105ca1616d4226d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1036 : W := mkw 0x0fefee000eab4000 0x103fbfb8003aad00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1037 : W := mkw 0x8005333360003050 0x020014cccd8000c1 0xe20ffffff0007002 0x3f883fffffc001c0

def z1038 : W := mkw 0x2fefee400eef6004 0x78bfbfb9003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1039 : W := mkw 0x22b8d8d8dbb38f87 0xd08ae363636ece3e 0xbffcf8f8fff38ff5 0xf6fff3e3e3ffce3f

def z1040 : W := mkw 0x02b898d8dbb38e03 0x400ae263636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1041 : W := mkw 0x029808c81bb38e07 0x500a6023206ece38 0x19f000000ff38e35 0x4067c000003fce38

def z1042 : W := mkw 0x00000808103196d2 0x000000202040c65b 0x0d00000000f38fd5 0x803400000003ce3f

def z1043 : W := mkw 0xa01533f3e0000000 0x028054cfcf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1044 : W := mkw 0xfffff7f7ec880000 0x0fffffdfdfb22000 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1045 : W := mkw 0x1fdf26ee0ddc0d80 0xc87f7c9bb8377036 0xd7ff07ff0ffc0ff9 0xef5ffc1ffc3ff03f

def z1046 : W := mkw 0x0eefee000aa36000 0x303bbfb8002a8d80 0x1bffff000ff3f036 0x786ffffc003fcfc0

def z1047 : W := mkw 0x0000080810319642 0x000000202040c659 0x0d00000000ffffdf 0x803400000003ffff

def z1048 : W := mkw 0x030008081fbbce07 0x780c0020207eef38 0x190000000ff38e35 0x00640000003fce38

def z1049 : W := mkw 0x030008081fbbce07 0x500c0020207eef38 0x190000000ffffe3f 0x00640000003ffff8

def z1050 : W := mkw 0x37ffd0f6cf8a0905 0xd8dfff43db3e2824 0xf2fff8ffff000020 0x77cbffe3fffc0000

def z1051 : W := mkw 0x868d3a3a48f52492 0x0a1a34e8e923d492 0x800c787800f00010 0x320031e1e003c000

def z1052 : W := mkw 0x9447333760000000 0x02511cccdd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1053 : W := mkw 0x6172c585b70adb4d 0x1185cb1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1054 : W := mkw 0x029800c809900c00 0x400a600320264030 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1055 : W := mkw 0x3cb8d0d0c0000000 0x04f2e34343000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1056 : W := mkw 0xf81073f7e0000000 0x07e041cfdf800000 0xe00078fff0000000 0x178001e3ffc00000

def z1057 : W := mkw 0x0000080813338e03 0x00000020204cce38 0x190000000ff38e35 0x00640000003fce38

def z1058 : W := mkw 0x115700ee055c0d80 0xc0455c03b8157036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1059 : W := mkw 0x22b8d8d8dbb38e07 0x508ae363636ece38 0xb8fcf878fff38034 0x72e3f3e1e3ffce00

def z1060 : W := mkw 0x0152008c05180d00 0x0005480230146034 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1061 : W := mkw 0x9cfff7f760000000 0x0273ffdfdd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1062 : W := mkw 0x0feaee000eef6000 0x383fabb8003bbd80 0x19f0ff000ffff03e 0x5867c3fc003fffc0

def z1063 : W := mkw 0xfceff773e0000000 0x07f3bfddcf800000 0xa2ffff78f0000000 0x7a8bfffde3c00000

def z1064 : W := mkw 0xdc77b7b7e0000000 0x0771dededf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1065 : W := mkw 0x22b8d8d0daa38207 0x108ae363436a8e08 0xbbfcf8f8fff38034 0x76eff3e3e3ffce00

def z1066 : W := mkw 0xfcdf73f7e0000000 0x07f37dcfdf800000 0xe2ff78fff0000000 0x778bfde3ffc00000

def z1067 : W := mkw 0x517285c5b70adb49 0xc145ca1716dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1068 : W := mkw 0x07df00cc0ddc0d00 0x481f7c0330377034 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1069 : W := mkw 0x41420d0d347df7da 0x0105083434d1f7df 0x4d03070700ffffdf 0x89340c1c1c03ffff

def z1070 : W := mkw 0x0367ae000eef6000 0x380d9eb8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1071 : W := mkw 0x020008081bb3ee07 0x70080020206ecfb8 0x190000000ff3fe37 0x00640000003fcff8

def z1072 : W := mkw 0xfcfff7f7e2024000 0x07f3ffdfdf880900 0xeafffffff003f006 0x7fabffffffc00fc0

def z1073 : W := mkw 0x8005333360442000 0x020014cccd811080 0xe20ffffff00c700a 0x3f883fffffc031c0

def z1074 : W := mkw 0x01000808157dbfd2 0x000400202055f6ff 0x1d0000000fffffff 0x80740000003fffff

def z1075 : W := mkw 0x801011bbf1109ed3 0x02004046efc4427b 0xe40000fff0000fc1 0x87900003ffc0003f

def z1076 : W := mkw 0xbcbdf3f3e0000000 0x06f2f7cfcf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1077 : W := mkw 0x901533f760000000 0x024054cfdd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1078 : W := mkw 0x62b8d8dcdbb38f0f 0x518ae363736ece3c 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1079 : W := mkw 0xf09851f7e0000000 0x07c26147df800000 0xe00c78fff0000000 0x378031e3ffc00000

def z1080 : W := mkw 0xfdfff7f7e70a4900 0x07f7ffdfdf9c2924 0xffffffffff0fffef 0xfffffffffffc3fff

def z1081 : W := mkw 0x000008081075b6d2 0x000000202041d6db 0x0800000000f3f016 0x002000000003cfc0

def z1082 : W := mkw 0x22b8d0d0ca820000 0x108ae343432a0800 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1083 : W := mkw 0x8020bf117223f252 0x020082fc45c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1084 : W := mkw 0x17df00ee0cdc0480 0x085f7c03b8337012 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1085 : W := mkw 0x8035b3b3e0000000 0x0200d6cecf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1086 : W := mkw 0x80053b337065b240 0x020014eccdc196c9 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1087 : W := mkw 0x07cf2a000eef6000 0x381f3ca8003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1088 : W := mkw 0xdd472727244c51c8 0x8f751c9c9c913147 0x44030707000c71ca 0x89100c1c1c0031c7

def z1089 : W := mkw 0x020008081bf7ae97 0x50080020206fdeba 0x190000000ff38e35 0x00640000003fce38

def z1090 : W := mkw 0x20b8d0d0c1000805 0x4082e34343040020 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1091 : W := mkw 0xfffff7f7edcc0900 0xcfffffdfdfb73024 0xf3fffffffffc0038 0x7fcffffffffff000

def z1092 : W := mkw 0xfcfaf7d5e0000000 0x07f3ebdf57800000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z1093 : W := mkw 0xe877f7b7e0000000 0x07a1dfdedf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1094 : W := mkw 0xfffff7f7edcc0980 0xcfffffdfdfb73026 0xf6ffffffff0c01e8 0xffdbfffffffc3007

def z1095 : W := mkw 0x20b8d8d8d3338e03 0x0082e363634cce38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1096 : W := mkw 0xfefff7f7e8c40000 0x0ffbffdfdfa31000 0xe2fffffff0f00010 0x7f8bffffffc3c000

def z1097 : W := mkw 0x02309898dbb38e07 0x5008c262636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1098 : W := mkw 0xfcfff7f7e2020005 0x17f3ffdfdf880800 0xe2fffffff0000000 0x7f8bffffffc00000

def z1099 : W := mkw 0x84cf333360000000 0x02133ccccd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1100 : W := mkw 0x020008081bb3be57 0x50080020206ecef9 0x190000000ff3fe37 0x00640000003fcff8

def z1101 : W := mkw 0xfffff7f7edcc0900 0x0fffffdfdfb73024 0xf7fffffffffc0ff9 0xffdffffffffff03f

def z1102 : W := mkw 0x7cffd4f6c0000000 0x05f3ff53db000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z1103 : W := mkw 0xdcdf37f760000000 0x07737cdfdd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1104 : W := mkw 0x0fefee000ced2000 0x083fbfb80033b480 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1105 : W := mkw 0x2eb8d8d8dbb38e07 0x78bae363636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1106 : W := mkw 0x030008081dfd8f82 0xc80c00202077f63e 0x1d0000000fff8ffd 0x80740000003ffe3f

def z1107 : W := mkw 0xfcfff7f7e1000800 0x07f3ffdfdf840020 0xf3ffffffff000e21 0x7fcffffffffc0038

def z1108 : W := mkw 0x20b8d0d0c1000800 0x0082e34343040020 0xb3fcf8f8ff000e21 0x76cff3e3e3fc0038

def z1109 : W := mkw 0xa0b8f3d1e0000000 0x0282e3cf47800000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z1110 : W := mkw 0x5cffe7e7a0000000 0x0173ff9f9e800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1111 : W := mkw 0xfcfff7f7e0005048 0x07f3ffdfdf800141 0xe2fffffff0007002 0x7f8bffffffc001c0

def z1112 : W := mkw 0x15df00ee055c0d80 0x00577c03b8157036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1113 : W := mkw 0xacfff7f3e0000000 0x02b3ffdfcf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1114 : W := mkw 0x809d33f360000000 0x020274cfcd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1115 : W := mkw 0x8fefee220eef6090 0x3a3fbfb8883bbd82 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1116 : W := mkw 0xfdfff7f7e5085948 0x07f7ffdfdf942165 0xf7ffffffff0c7feb 0xffdffffffffc31ff

def z1117 : W := mkw 0xfc77f7f7e0000000 0x07f1dfdfdf800000 0xe003fffff0000000 0x1f800fffffc00000

def z1118 : W := mkw 0x01628501370adb49 0x00058a1404dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1119 : W := mkw 0xfcfff7f7e0000000 0x07f3ffdfdf800000 0xe7fffffff00c0fc9 0xff9fffffffc0303f

def z1120 : W := mkw 0x022088081bb38e07 0x50088220206ece38 0x1bf080000ff38e35 0x406fc200003fce38

def z1121 : W := mkw 0xfdfff7f7e64e6000 0x2ff7ffdfdf993980 0xfbffffffff0ff02e 0x7feffffffffc3fc0

def z1122 : W := mkw 0x00309090c0000000 0x0000c24243000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1123 : W := mkw 0x029818d85bb38e07 0x500a6063616ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1124 : W := mkw 0x0fefe6000ece4000 0x083fbf98003b3900 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1125 : W := mkw 0xbc9d72f2c0000000 0x06f275cbcb000000 0xa00c78f8f0000000 0x368031e3e3c00000

def z1126 : W := mkw 0x0010018131009a40 0x0000400604c40269 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1127 : W := mkw 0x22b8d8d8cab30406 0x508ae363632acc10 0xbbfcf8f8fff38034 0x76eff3e3e3ffce00

def z1128 : W := mkw 0x0feacc000eab4000 0x383fab30003aad00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1129 : W := mkw 0x07cf08081fff8e07 0x581f3c20207ffe38 0x1bff00000fff8e3d 0x606ffc00003ffe38

def z1130 : W := mkw 0xd005333760000000 0x074014ccdd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1131 : W := mkw 0xfc67f737e0000000 0x07f19fdcdf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1132 : W := mkw 0xe020ff11f223f25f 0x138083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1133 : W := mkw 0x039d00ea0ddc0d80 0xc80e7403a8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1134 : W := mkw 0x41728585b60ad240 0x0105ca1616d82b49 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1135 : W := mkw 0xfcbdf7f3e0000000 0x07f2f7dfcf800000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z1136 : W := mkw 0x02a8d8104aa30000 0x100aa360412a8c00 0xbbfcf8f8fff38034 0x76eff3e3e3ffce00

def z1137 : W := mkw 0xe8faf7d5e0000000 0x07a3ebdf57800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1138 : W := mkw 0x3fdf40ee0ddc0d80 0xccff7d03b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1139 : W := mkw 0x41628505360ad348 0x01058a1414d82b4d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1140 : W := mkw 0x0feacc081efff6d2 0x383fab30207bffdb 0x1df000000fffffff 0xc077c000003fffff

def z1141 : W := mkw 0xfcfff7f7e2024000 0x37f3ffdfdf880900 0xe2fffffff0000000 0x7f8bffffffc00000

def z1142 : W := mkw 0x030008081effe602 0x380c0020207bff98 0x190000000ffffe3f 0x00640000003ffff8

def z1143 : W := mkw 0x5fefee040eef6000 0x3d7fbfb8103bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1144 : W := mkw 0x9fdf22ee0ddc0d80 0xce7f7c8bb8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1145 : W := mkw 0x000008081175bfdb 0x000000202045d6ff 0x0d00000000ffffdf 0x803400000003ffff

def z1146 : W := mkw 0x22b8d8d8dbb39f4f 0x508ae363636ece7d 0xbffcf8f8fff38ff5 0xf6fff3e3e3ffce3f

def z1147 : W := mkw 0xe0b8d1d1e0000000 0x0782e34747800000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1148 : W := mkw 0xb68d7a7a48f52496 0xdada35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z1149 : W := mkw 0xa025f333e0000000 0x028097cccf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1150 : W := mkw 0x009810d040000000 0x0002604341000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1151 : W := mkw 0xf835f7f7e0000000 0x07e0d7dfdf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1152 : W := mkw 0x17df04ee0ddc4d80 0xc85f7c13b8377136 0xd7ff07ff0ffc7ffb 0xef5ffc1ffc3ff1ff

def z1153 : W := mkw 0x8005333360000000 0x020014cccd800000 0xe70ffffff00c0fc9 0xbf9c3fffffc0303f

def z1154 : W := mkw 0x000008081031b6d2 0x000000202040c6db 0x0c0000000003ffc7 0x8030000000000fff

def z1155 : W := mkw 0x9d472727244c71d0 0xaa751c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z1156 : W := mkw 0x948d337360000000 0x025234cdcd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1157 : W := mkw 0x43728c8c9fbbcf0f 0x510dca32327eef3c 0x19f000000ff38e35 0x4067c000003fce38

def z1158 : W := mkw 0x07efea000eef2000 0x181fbfa8003bbc80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1159 : W := mkw 0xdd472727244c31d0 0x8f751c9c9c9130c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z1160 : W := mkw 0x07cf08081cfdb6d2 0x081f3c202073f6db 0x1fff00000fffffff 0xe07ffc00003fffff

def z1161 : W := mkw 0x01472a00046d2000 0x00051ca80011b480 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1162 : W := mkw 0x028d2a0008e52000 0x000a34a800239480 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1163 : W := mkw 0xfcbdf7f7e0000000 0x07f2f7dfdf800000 0xe00cfffff0000000 0x3f8033ffffc00000

def z1164 : W := mkw 0x0f472e081fffee07 0x783d1cb8207fffb8 0x190307000ffffe3f 0x08640c1c003ffff8

def z1165 : W := mkw 0xe820f733e0000000 0x07a083dccf800000 0xe000fffff0000000 0x1f8003ffffc00000

def z1166 : W := mkw 0xfdfff7f7e4080000 0x07f7ffdfdf902000 0xf3ffffffff0c0028 0x7fcffffffffc3000

def z1167 : W := mkw 0xfffff7f7ef8a4805 0x7fffffdfdfbe2920 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1168 : W := mkw 0x0200080819f5bed2 0x400800202067d6fb 0x1d0000000fffffff 0x80740000003fffff

def z1169 : W := mkw 0x22b8d8d8d9b18e02 0x408ae3636366c638 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1170 : W := mkw 0xfccf777760000000 0x07f33ddddd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1171 : W := mkw 0x02a8c8081bb38e07 0x500aa320206ece38 0x19f000000ff38e35 0x4067c000003fce38

def z1172 : W := mkw 0xfffff7f7ee8a4000 0x3fffffdfdfba2900 0xfbffffffff0ff02e 0x7feffffffffc3fc0

def z1173 : W := mkw 0xb0b8d0f2c0000000 0x06c2e343cb000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1174 : W := mkw 0x0200080819b18e02 0x400800202066c638 0x190000000ff38e35 0x00640000003fce38

def z1175 : W := mkw 0x3eb8d8d8dbb38e07 0x54fae363636ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1176 : W := mkw 0xeceff733e0000000 0x07b3bfdccf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1177 : W := mkw 0x0ba8ee000eef6000 0x382ea3b8003bbd80 0x1bfcff000ffff03e 0x786ff3fc003fffc0

def z1178 : W := mkw 0xc047373760000000 0x03011cdcdd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1179 : W := mkw 0xfdfff7f7e44c6180 0xaff7ffdfdf913186 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1180 : W := mkw 0x030008081fffffd2 0xf80c0020207fffff 0x1d0000000fffffff 0x80740000003fffff

def z1181 : W := mkw 0xa08d737360000000 0x028235cdcd800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1182 : W := mkw 0xe0053333e0000000 0x078014cccf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1183 : W := mkw 0x8d472723244c6000 0x2a351c9c8c913180 0x40030707000c700a 0x09000c1c1c0031c0

def z1184 : W := mkw 0x201011d9f1109e47 0x4080404767c44279 0xe40000fff0000fc1 0x87900003ffc0003f

def z1185 : W := mkw 0x0fefee000eef6000 0x383fbfb8003bbd80 0x18fcff000ff3f036 0x7863f3fc003fcfc0

def z1186 : W := mkw 0x63facccc9fbbdf4f 0x518feb33327eef7d 0x1df000000fffffff 0xc077c000003fffff

def z1187 : W := mkw 0xc147373764085148 0x03051cdcdd902145 0xe60ffffff00c71ca 0xbf983fffffc031c7

def z1188 : W := mkw 0xbcfff2f6c0000000 0x06f3ffcbdb000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z1189 : W := mkw 0xcd472727244c71d8 0x2b351c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z1190 : W := mkw 0xfefff7f7e9800800 0x47fbffdfdfa60020 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1191 : W := mkw 0xe8bdf7f3e0000000 0x07a2f7dfcf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1192 : W := mkw 0x4010119df1109f4b 0x0100404677c4427d 0xe40000fff0000fc1 0x87900003ffc0003f

def z1193 : W := mkw 0x22b8d8d8dbb3ee07 0x708ae363636ecfb8 0xbbfcf8f8fff3fe37 0x76eff3e3e3ffcff8

def z1194 : W := mkw 0x2030d0d0c0000000 0x0080c34343000000 0xa000f8f8f0000000 0x168003e3e3c00000

def z1195 : W := mkw 0x1fefee040eef6100 0xb87fbfb8103bbd84 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1196 : W := mkw 0x000019197075b6d2 0x0000006465c1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1197 : W := mkw 0x01000808147db7d2 0x880400202051f6df 0x0d00000000ffffdf 0x803400000003ffff

def z1198 : W := mkw 0x03df00ee0ddc0d80 0x400f7c03b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1199 : W := mkw 0xbe8d7a7a48f52496 0x56fa35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z1200 : W := mkw 0xdceff73760000000 0x0773bfdcdd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1201 : W := mkw 0x000008081075b6d2 0x000000202041d6db 0x0400000000f00fd1 0x801000000003c03f

def z1202 : W := mkw 0x828d3a7a48f52492 0x420a34e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z1203 : W := mkw 0x801011bf71109fd2 0x02004046fdc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z1204 : W := mkw 0xa01011d9f1109e57 0x4280404767c44279 0xa00000f8f0000e01 0x06800003e3c00038

def z1205 : W := mkw 0x40209d11f223d24b 0x0100827447c88f49 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1206 : W := mkw 0x2020d911f2239247 0x1080836447c88e49 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1207 : W := mkw 0x000008081277b6d7 0x100000202049dedb 0x0d00000000ffffdf 0x803400000003ffff

def z1208 : W := mkw 0x0defee00066f6000 0x0037bfb80019bd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1209 : W := mkw 0x20b8d0d0c3020801 0x0082e343430c0820 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1210 : W := mkw 0x0000080813338e07 0x50000020204cce38 0x0800000000038e05 0x0020000000000e38

def z1211 : W := mkw 0x169d00ea09d40c80 0xc85a7403a8275032 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1212 : W := mkw 0x0000080812338607 0x100000202048ce18 0x0900000000f38e15 0x002400000003ce38

def z1213 : W := mkw 0xfcfff7f7e0440000 0x07f3ffdfdf811000 0xe3fffffff0fc0018 0x7f8fffffffc3f000

def z1214 : W := mkw 0xa0bdf3f3e04430d0 0x0282f7cfcf8110c3 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1215 : W := mkw 0x030008081fffffc9 0xf80c0020207fffff 0x1d0000000fffffff 0x80740000003fffff

def z1216 : W := mkw 0x4d728585b70adb49 0x2935ca1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1217 : W := mkw 0xfcfff7f7e0440080 0x07f3ffdfdf811002 0xe6fffffff00c01c8 0xff9bffffffc03007

def z1218 : W := mkw 0xfdfff7f7e4080100 0x8ff7ffdfdf902004 0xe2fffffff0000000 0x7f8bffffffc00000

def z1219 : W := mkw 0x0200080818f5b6d2 0xc80800202063d6db 0x0d00000000ffffdf 0x803400000003ffff

def z1220 : W := mkw 0xfdfff7f7e4084108 0x07f7ffdfdf902104 0xe2fffffff0000000 0x7f8bffffffc00000

def z1221 : W := mkw 0x80adf33360000000 0x0202b7cccd800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1222 : W := mkw 0x801011fb71109ed2 0x42004047edc4427b 0xe40000fff0000fc1 0x87900003ffc0003f

def z1223 : W := mkw 0x77fac4c48f8a490d 0xd9dfeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z1224 : W := mkw 0x03da00cc0ddc0d80 0xc80f680330377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1225 : W := mkw 0x57df04ee0ddc4d88 0xc95f7c13b8377136 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1226 : W := mkw 0x01000808147df6d2 0x280400202051f7db 0x0d00000000ffffdf 0x803400000003ffff

def z1227 : W := mkw 0x22b8d8d8dbb38e07 0x508ae363636ece38 0xb0fc78f8fff00e31 0x76c3f1e3e3ffc038

def z1228 : W := mkw 0x22b8d0d8d9908e07 0x408ae34363664238 0xb3fcf8f8fff00e31 0x76cff3e3e3ffc038

def z1229 : W := mkw 0x0020810132029240 0x0000820404c80a49 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1230 : W := mkw 0x17df00e60dcc0900 0x085f7c0398373024 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1231 : W := mkw 0xc177b7b7e70a4909 0x0305dededf9c2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1232 : W := mkw 0xdc472f2f3075b6d2 0x07711cbcbcc1d6db 0x4d03070700ffffdf 0x89340c1c1c03ffff

def z1233 : W := mkw 0x94053b3b7075b6d2 0x8a5014ecedc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1234 : W := mkw 0x20fad4d0c0000000 0x0083eb5343000000 0xa2fffff8f0000000 0x7e8bffffe3c00000

def z1235 : W := mkw 0xfc9d73f7e0000000 0x07f275cfdf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1236 : W := mkw 0x035700ae0ddc0d80 0xc80d5c02b8377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1237 : W := mkw 0x2ffad4d0ce8a4000 0x38bfeb53433a2900 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1238 : W := mkw 0x17da08cc1dfdbfd2 0xc85f68233077f6ff 0x1df000000fffffff 0xc077c000003fffff

def z1239 : W := mkw 0xfffff7f7ef8a4909 0x3fffffdfdfbe2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1240 : W := mkw 0xbe8d7a7a48f52492 0xcefa35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z1241 : W := mkw 0xfcadf773e0000000 0x07f2b7ddcf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1242 : W := mkw 0xc01533b7e0000000 0x030054cedf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1243 : W := mkw 0x0beaee000eab6000 0x302fabb8003aad80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1244 : W := mkw 0x01308181b70adb49 0x0004c20606dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1245 : W := mkw 0x029810d849900c00 0x400a604361264030 0xb3fcf8f8fff00e31 0x76cff3e3e3ffc038

def z1246 : W := mkw 0xc025b733e0000000 0x030096dccf800000 0xe20ffffff0000000 0x3f883fffffc00000

def z1247 : W := mkw 0x8167b733660a4000 0x02059edccd982900 0xfbffffffff0ff02e 0x7feffffffffc3fc0

def z1248 : W := mkw 0x17df00ee0ddc0d80 0xc85f7c03b8377036 0xd4fc00ff0ff00ff1 0xe753f003fc3fc03f

def z1249 : W := mkw 0x021008881bb38e07 0x50084022206ece38 0x1bf000800ff38e35 0x446fc002003fce38

def z1250 : W := mkw 0x0eadea000ae72000 0x383ab7a8002b9c80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1251 : W := mkw 0x02a8d8185bb38e07 0x500aa360616ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1252 : W := mkw 0x01628c08167ff6d2 0x00058a302059ffdb 0x1ff387000fffffff 0xc87fce1c003fffff

def z1253 : W := mkw 0x617285c5b70adb4d 0x4185ca1716dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1254 : W := mkw 0x201010d0c0000000 0x0080404343000000 0xa20cf8f8f0000000 0x368833e3e3c00000

def z1255 : W := mkw 0xfdfff7f7e60a4000 0x07f7ffdfdf982900 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1256 : W := mkw 0xfcfff6f6c0000000 0x07f3ffdbdb000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1257 : W := mkw 0x8005333b705496c0 0x020014ccedc1525b 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1258 : W := mkw 0x01000808173bdf4b 0x00040020205cef7d 0x1d0000000fffffff 0x80740000003fffff

def z1259 : W := mkw 0x0005103240000000 0x00001440c9000000 0xe20ff8fff0000000 0x37883fe3ffc00000

def z1260 : W := mkw 0x030008081cfdb6d2 0x080c00202073f6db 0x1d0000000fffffff 0x80740000003fffff

def z1261 : W := mkw 0xfcfff7f7e0001148 0x07f3ffdfdf800045 0xe6fffffff00001c0 0xff9bffffffc00007

def z1262 : W := mkw 0x029800ea09900c80 0x400a6003a8264032 0xd7fc00ff0ff00ff1 0xe75ff003fc3fc03f

def z1263 : W := mkw 0x030008081fffffdb 0xc80c0020207fffff 0x1d0000000fffffff 0x80740000003fffff

def z1264 : W := mkw 0x80002b093075b6d2 0x020000ac24c1d6db 0x0d00070000ffffdf 0x8834001c0003ffff

def z1265 : W := mkw 0x02a8c8000aa30000 0x100aa320002a8c00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1266 : W := mkw 0xfffff7f7eccc0180 0x8fffffdfdfb33006 0xf7fffffffffc01f8 0xffdffffffffff007

def z1267 : W := mkw 0x1fdf62ee0ddc0d80 0xc87f7d8bb8377036 0xd7ff78ff0ffc0ff9 0xf75ffde3fc3ff03f

def z1268 : W := mkw 0x1fefee400eef6000 0xf87fbfb9003bbd80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1269 : W := mkw 0x22b8d0d8db928e01 0x408ae343636e4a38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1270 : W := mkw 0xa0bdf2f2c0000000 0x0282f7cbcb000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1271 : W := mkw 0x7ffac4c48f8a490d 0x55ffeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z1272 : W := mkw 0x85472323244c30d0 0x0a151c8c8c9130c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z1273 : W := mkw 0x2ffaccc89fffee07 0x78bfeb33227fffb8 0x19f000000ffffe3f 0x4067c000003ffff8

def z1274 : W := mkw 0x20bdd0f2c0000000 0x0082f743cb000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z1275 : W := mkw 0x41628501b60ad249 0x01058a1406d82b49 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1276 : W := mkw 0x8005333360000000 0x020014cccd800000 0xeb0ffffff00ff00e 0x3fac3fffffc03fc0

def z1277 : W := mkw 0x1fefee260eef6000 0x387fbfb8983bbd80 0x5bffff070ffff03e 0x796ffffc1c3fffc0

def z1278 : W := mkw 0xfcfff7f7e0006000 0x27f3ffdfdf800180 0xe2fffffff0007002 0x7f8bffffffc001c0

def z1279 : W := mkw 0xfdfff7f7e4084000 0x07f7ffdfdf902100 0xe2fffffff00c700a 0x7f8bffffffc031c0

def z1280 : W := mkw 0x37df00ee8ddc0d85 0xc8df7c03ba377036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1281 : W := mkw 0xdd472727244c70d0 0x2f751c9c9c9131c3 0x44030707000c71ca 0x89100c1c1c0031c7

def z1282 : W := mkw 0xfefff7f7e8800004 0x57fbffdfdfa20000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1283 : W := mkw 0x22b8c8c89bf7bed7 0x508ae323226fdefb 0x1df000000fffffff 0xc077c000003fffff

def z1284 : W := mkw 0x02b8c8c89bb38e01 0x500ae323226ece38 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1285 : W := mkw 0x22b8d0d0c9800800 0x408ae34343260020 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1286 : W := mkw 0xfdfff7f7e70a4909 0x07f7ffdfdf9c2924 0xfbffffffff0ff02e 0x7feffffffffc3fc0

def z1287 : W := mkw 0x0000080810758682 0x000000202041d61a 0x0d00000000ff8fdd 0x803400000003fe3f

def z1288 : W := mkw 0x40308581b302da49 0x0100c21606cc0b69 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1289 : W := mkw 0x0152088c157dbfd2 0x000548223055f6ff 0x5ff300870fffffff 0xc57fcc021c3fffff

def z1290 : W := mkw 0x020008081bf78e87 0xd8080020206fde3a 0x190000000ff38e35 0x00640000003fce38

def z1291 : W := mkw 0x9c053b3b7075b6d2 0x067014ecedc1d6db 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1292 : W := mkw 0x63fad5d5ef8a490d 0x518feb5757be2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1293 : W := mkw 0x0010189851318e02 0x000040626144c638 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1294 : W := mkw 0x3cfff6f6c0000000 0x00f3ffdbdb000000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1295 : W := mkw 0xfffff7f7ef8a4909 0xcfffffdfdfbe2924 0xf2ffffffff000020 0x7fcbfffffffc0000

def z1296 : W := mkw 0x22b8d8d8dbb3de4f 0x508ae363636ecf79 0xbbfcf8f8fff3fe37 0x76eff3e3e3ffcff8

def z1297 : W := mkw 0x030008081fffffdf 0x500c0020207fffff 0x1d0000000fffffff 0x80740000003fffff

def z1298 : W := mkw 0x0fefee220eef6080 0x383fbfb8883bbd82 0x5fffff070ffff1fe 0xf97ffffc1c3fffc7

def z1299 : W := mkw 0x61fad5d5e4085148 0x0187eb5757902145 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1300 : W := mkw 0x01520185370adb49 0x0005480614dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1301 : W := mkw 0xe820ff11f223d24f 0x17a083fc47c88f49 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1302 : W := mkw 0x6020d911f223924f 0x1180836447c88e49 0x2800f800f0038004 0x10a003e003c00e00

def z1303 : W := mkw 0x01728484970acb01 0x0005ca12125c2b2c 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1304 : W := mkw 0x000008081075b6d2 0x000000202041d6db 0x0f03870000ffffdf 0x883c0e1c0003ffff

def z1305 : W := mkw 0x701011fff1109fcf 0xc1c04047ffc4427f 0xe40000fff0000fc1 0x87900003ffc0003f

def z1306 : W := mkw 0xe820ff11f223f25b 0x07a083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1307 : W := mkw 0x001500aa01540c80 0x00005402a8055032 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1308 : W := mkw 0xbc8d737360000000 0x06f235cdcd800000 0xa00cff78f0000000 0x3a8033fde3c00000

def z1309 : W := mkw 0x135200ee0ddc0d80 0xc84d4803b8377036 0xd7f300ff0ffc0ff9 0xc75fcc03fc3ff03f

def z1310 : W := mkw 0x40728585b3029a41 0x0101ca1616cc0a69 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1311 : W := mkw 0x0020981852338602 0x000082606148ce18 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1312 : W := mkw 0x030008081fffffdb 0x380c0020207fffff 0x1d0000000fffffff 0x80740000003fffff

def z1313 : W := mkw 0x07efcc000eef4000 0x181fbf30003bbd00 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1314 : W := mkw 0xf077b7f7e0000000 0x07c1dedfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1315 : W := mkw 0xccfff7b7e0000000 0x0333ffdedf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1316 : W := mkw 0x55728585b70adb49 0x8955ca1616dc2b6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1317 : W := mkw 0x7ffac4c48f8a4909 0xcdffeb13123e2924 0x10f000000f000020 0x4043c000003c0000

def z1318 : W := mkw 0x8deff733644c70d0 0x2a37bfdccd9131c3 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1319 : W := mkw 0x2cfad4d0c0000000 0x00b3eb5343000000 0xa2fcf8f8f0000000 0x768bf3e3e3c00000

def z1320 : W := mkw 0x21fad4d0c60a4000 0x0087eb5343182900 0xbbfffff8ff0ff02e 0x7eefffffe3fc3fc0

def z1321 : W := mkw 0x0eefee000ae72000 0x103bbfb8002b9c80 0x1bffff000ffff03e 0x786ffffc003fffc0

def z1322 : W := mkw 0xe825f733e0000000 0x07a097dccf800000 0xa00cff78f0000000 0x3a8033fde3c00000

def z1323 : W := mkw 0xbc8d737360000000 0x06f235cdcd800000 0xe00c78fff0000000 0x378031e3ffc00000

def z1324 : W := mkw 0x37fad0d4cd880900 0xc8dfeb4353362024 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1325 : W := mkw 0x229818d8d9b18e07 0x408a60636366c638 0xbbfcf8f8fff38e35 0x76eff3e3e3ffce38

def z1326 : W := mkw 0xc820ff11f223f25b 0x332083fc47c88fc9 0x2800ff00f003f006 0x18a003fc03c00fc0

def z1327 : W := mkw 0x221008c89bb38e07 0x50884023226ece38 0x190000000ff38e35 0x00640000003fce38

def z1328 : W := mkw 0x030008081fff8e07 0x580c0020207ffe38 0x190000000fff8e3d 0x00640000003ffe38

def z1329 : W := mkw 0x0200080818f5b6d6 0x500800202063d6db 0x0d00000000ffffdf 0x803400000003ffff

def z1330 : W := mkw 0x0feaee000eab6000 0x383fabb8003aad80 0x1bfcff000ff3f036 0x786ff3fc003fcfc0

def z1331 : W := mkw 0x37fac8cc9fff8f87 0xd8dfeb23327ffe3e 0x1df000000fff8ffd 0xc077c000003ffe3f

def z1332 : W := mkw 0x0005082a1075b6d2 0x00001420a841d6db 0x4d03000700ffffdf 0x81340c001c03ffff

def z1333 : W := mkw 0x5d472727244c71c8 0xa9751c9c9c9131c7 0x44030707000c71ca 0x89100c1c1c0031c7

def z1334 : W := mkw 0x129d00ee09d40d80 0xc04a7403b8275036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1335 : W := mkw 0x41728585a70a4900 0x0105ca16169c2924 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1336 : W := mkw 0x6cfff7d5e0000000 0x01b3ffdf57800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1337 : W := mkw 0xfcfff7f7e0001040 0x07f3ffdfdf800041 0xe6fffffff00c71ca 0xff9bffffffc031c7

def z1338 : W := mkw 0x9e8d7a7a48f52492 0xfa7a35e9e923d492 0x800c787800f00010 0x320031e1e003c000

def z1339 : W := mkw 0xfcdf77f7e0000000 0x07f37ddfdf800000 0xe00f7ffff0000000 0x3f803dffffc00000

def z1340 : W := mkw 0x61fad4d4c70a4909 0x0187eb53531c2924 0xb2fcf8f8ff000020 0x76cbf3e3e3fc0000

def z1341 : W := mkw 0xfdfff7f7e4084000 0x2ff7ffdfdf902100 0xe2fffffff0000000 0x7f8bffffffc00000

def z1342 : W := mkw 0x1fdf04ee0ddc4d80 0xe87f7c13b8377136 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1343 : W := mkw 0x020008081bf7ae07 0x78080020206fdeb8 0x190000000ff38e35 0x00640000003fce38

def z1344 : W := mkw 0x8000193b703196d2 0x02000064edc0c65b 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1345 : W := mkw 0x0200080818f5b6d2 0x380800202063d6db 0x0d00000000ffffdf 0x803400000003ffff

def z1346 : W := mkw 0x020008081bf7ae07 0x50080020206fdeb8 0x190000000ffffe3f 0x00640000003ffff8

def z1347 : W := mkw 0x020008081bb38f87 0xd0080020206ece3e 0x1d0000000ff38ff5 0x80740000003fce3f

def z1348 : W := mkw 0x13da00ee0d980d80 0xc04f6803b8366036 0xd7ff00ff0ffc0ff9 0xe75ffc03fc3ff03f

def z1349 : W := mkw 0x8005333360000000 0x020014cccd800000 0xa00cff78f0000000 0x3a8033fde3c00000

def z1350 : W := mkw 0x16df00ee09900d80 0xc05b7c03b8264036 0xd7ff00ff0ff00ff1 0xe75ffc03fc3fc03f

def z1351 : W := mkw 0x40729595e0000000 0x0101ca5657800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1352 : W := mkw 0x17df22ee0ddc2d80 0xc85f7c8bb83770b6 0xd7ff07ff0ffc7ffb 0xef5ffc1ffc3ff1ff

def z1353 : W := mkw 0x20fad0d4c0000000 0x0083eb4353000000 0xe2fff8fff0000000 0x778bffe3ffc00000

def z1354 : W := mkw 0x000008081075a692 0x000000202041d69a 0x0900000000f38e15 0x002400000003ce38

def z1355 : W := mkw 0x00053b197075b642 0x000014ec65c1d6d9 0xef0ffffff0ffffdf 0xbfbc3fffffc3ffff

def z1356 : W := mkw 0x17df00ee0ddc0d80 0xc85f7c03b8377036 0xdfff87ff0fffffff 0xef7ffe1ffc3fffff

def z1357 : W := mkw 0x0b62ee000eef6000 0x382d8bb8003bbd80 0x1bf3ff000ffff03e 0x586fcffc003fffc0

def z1358 : W := mkw 0x8000333360000000 0x020000cccd800000 0xe000fffff0000000 0x1f8003ffffc00000

def z1359 : W := mkw 0x28b8f6d0c0000000 0x00a2e3db43000000 0xa2fcfff8f0000000 0x7e8bf3ffe3c00000

def z1360 : W := mkw 0x020008081bb39f4f 0x50080020206ece7d 0x1d0000000ff38ff5 0x80740000003fce3f

def z1361 : W := mkw 0x40308185b3029b49 0x0100c20616cc0a6d 0x7ff38787ff0fffef 0xcdffce1e1ffc3fff

def z1362 : W := mkw 0xb4fff3f7e0000000 0x02d3ffcfdf800000 0xe2fffffff0000000 0x7f8bffffffc00000

def z1363 : W := mkw 0x000008081031b652 0x000000202040c6d9 0x0900000000f3fe17 0x002400000003cff8

def z1364 : W := mkw 0xfdfff7f7e4080100 0x07f7ffdfdf902004 0xe6fffffff00c01c8 0xff9bffffffc03007

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z7,z6]),(0,[z8,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z10,z4,z11,z5])],[(0,[z12,z13,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z14,z5,z6]),(0,[z0,z1,z3,z4,z15,z5,z6]),(0,[z0,z16,z3,z17,z4,z5,z6]),(0,[z0,z1,z3,z4,z18,z5,z6])],[(0,[z0,z1,z3,z19,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z20,z6]),(0,[z21,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z22,z6]),(0,[z0,z1,z9,z3,z4,z5,z23]),(0,[z12,z0,z1,z3,z4,z24,z5]),(1,[z0,z1,z3,z10,z5,z25])],[(0,[z26,z27,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z28,z5,z6]),(1,[z0,z1,z3,z4,z5,z29]),(0,[z30,z0,z1,z3,z31,z4,z6]),(0,[z32,z0,z1,z3,z4,z5,z23])],[(0,[z13,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z33,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z34,z5]),(0,[z0,z1,z3,z4,z35,z5,z6]),(0,[z0,z36,z1,z3,z4,z5,z37]),(0,[z0,z1,z3,z38,z4,z5,z6]),(0,[z0,z1,z3,z4,z39,z40,z5]),(0,[z41,z0,z1,z9,z3,z4,z5]),(0,[z42,z0,z1,z3,z4,z5,z6])],[(0,[z32,z0,z1,z3,z4,z34,z5]),(1,[z0,z1,z4,z5,z43,z6]),(1,[z0,z1,z3,z4,z5,z44]),(0,[z0,z1,z3,z4,z45,z11,z5])],[(0,[z0,z1,z3,z4,z5,z46,z6]),(0,[z0,z1,z3,z4,z47,z5,z6]),(1,[z0,z1,z4,z5,z48,z6]),(0,[z49,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z5,z23]),(0,[z0,z1,z9,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z50,z6])],[(0,[z32,z0,z1,z3,z4,z11,z5])]],
   [[(0,[z12,z0,z1,z3,z4,z34,z5]),(0,[z8,z12,z0,z1,z3,z4,z5]),(0,[z51,z0,z1,z3,z4,z5,z6]),(0,[z0,z52,z1,z3,z4,z5,z6])],[],[(1,[z13,z53,z3,z4,z5,z6]),(0,[z1,z54,z3,z55,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z56,z6]),(0,[z0,z1,z57,z3,z4,z5,z6]),(0,[z58,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z59,z4,z60,z5,z6]),(0,[z61,z0,z1,z9,z3,z4,z5]),(0,[z12,z0,z1,z3,z4,z11,z5])],[(0,[z62,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z63]),(0,[z12,z0,z1,z3,z4,z5,z64]),(0,[z0,z1,z3,z5,z65,z6,z25])],[(0,[z66,z0,z67,z3,z4,z5,z6]),(0,[z0,z67,z68,z3,z4,z5,z6]),(0,[z0,z1,z3,z69,z4,z5,z6]),(0,[z0,z1,z3,z70,z4,z5,z6]),(0,[z0,z1,z3,z71,z4,z5,z6]),(0,[z0,z3,z4,z5,z72,z6,z73]),(0,[z41,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z74,z5,z6])],[(0,[z0,z1,z75,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z76,z5,z6]),(0,[z77,z66,z0,z3,z4,z5,z6]),(0,[z0,z78,z1,z9,z3,z4,z5]),(0,[z0,z1,z79,z3,z4,z5,z6]),(1,[z12,z0,z1,z9,z4,z5])],[(0,[z80,z0,z1,z3,z4,z5,z6]),(0,[z81,z0,z1,z3,z4,z5,z6]),(0,[z82,z0,z16,z1,z3,z5,z6]),(1,[z0,z1,z83,z59,z5,z6]),(0,[z0,z1,z9,z83,z3,z4,z5]),(1,[z0,z1,z84,z3,z4,z5])],[(0,[z85,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z83,z3,z4,z5]),(0,[z86,z30,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z87,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z88,z6]),(0,[z0,z1,z4,z5,z89,z6,z73]),(0,[z0,z90,z1,z3,z4,z5,z6]),(0,[z91,z12,z0,z1,z3,z4,z5]),(0,[z92,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z93,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z94]),(0,[z95,z0,z1,z3,z4,z5,z6]),(0,[z0,z96,z3,z4,z97,z5,z6])],[(0,[z0,z98,z1,z3,z4,z5,z6]),(0,[z99,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z100,z4,z5,z6]),(0,[z101,z0,z1,z3,z4,z5,z6]),(0,[z0,z102,z1,z3,z4,z5,z6]),(0,[z103,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z17,z4,z5]),(0,[z0,z1,z3,z4,z104,z5,z6]),(0,[z12,z0,z1,z83,z3,z4,z5]),(0,[z105,z12,z0,z1,z3,z4,z5]),(1,[z12,z0,z1,z4,z5,z106])],[(0,[z107,z0,z1,z3,z4,z5,z6]),(0,[z108,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z109,z4,z5,z6]),(0,[z32,z0,z1,z3,z17,z4,z5]),(0,[z0,z1,z3,z4,z110,z5,z6]),(0,[z0,z1,z111,z3,z4,z5,z112]),(0,[z0,z1,z9,z4,z5,z6,z113])],[(0,[z114,z1,z3,z4,z5,z115,z6]),(1,[z66,z0,z1,z9,z4,z5]),(0,[z0,z1,z3,z116,z4,z5,z6]),(0,[z0,z1,z3,z17,z4,z11,z5]),(0,[z0,z1,z3,z117,z4,z5,z6])],[(0,[z13,z1,z53,z3,z4,z5,z6]),(0,[z118,z1,z54,z3,z4,z5,z6])],[(0,[z0,z119,z1,z3,z4,z5,z6]),(0,[z27,z0,z1,z3,z4,z5,z6]),(0,[z120,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z17,z4,z5]),(0,[z0,z121,z1,z3,z4,z5,z6]),(0,[z122,z0,z1,z3,z59,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z113])],[(0,[z0,z1,z53,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z123,z6]),(0,[z77,z0,z3,z17,z4,z5,z6]),(0,[z124,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z125,z6]),(0,[z30,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z126,z6]),(0,[z0,z1,z3,z127,z4,z5,z6]),(0,[z128,z0,z1,z3,z4,z5,z6]),(0,[z129,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z130]),(0,[z0,z1,z3,z4,z5,z131,z6]),(0,[z0,z1,z3,z4,z132,z5,z6]),(0,[z0,z1,z3,z31,z133,z5,z6])],[(0,[z0,z1,z3,z4,z134,z5,z6]),(0,[z0,z36,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z5,z130]),(1,[z0,z1,z3,z4,z135,z5])],[(0,[z136,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z137,z6]),(0,[z0,z1,z3,z4,z5,z44,z6])],[(0,[z138,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z139,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z23]),(0,[z0,z1,z3,z4,z5,z140,z6]),(1,[z0,z1,z3,z4,z141,z5]),(0,[z32,z0,z1,z3,z4,z142,z5])],[(0,[z26,z0,z1,z9,z3,z4,z5]),(0,[z27,z1,z3,z4,z34,z5,z6]),(0,[z32,z0,z36,z1,z3,z4,z5]),(0,[z12,z0,z1,z3,z4,z5,z130]),(0,[z122,z0,z1,z4,z60,z5,z6]),(0,[z122,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z3,z143,z4,z5,z6]),(0,[z144,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z3,z145,z4,z5,z6]),(0,[z0,z1,z3,z146,z4,z5,z6])],[(0,[z32,z66,z0,z1,z3,z4,z5]),(0,[z0,z147,z1,z3,z4,z5,z6])],[(1,[z118,z1,z3,z148,z5,z6]),(0,[z12,z0,z36,z1,z3,z4,z5]),(0,[z149,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z11,z5]),(0,[z32,z0,z1,z3,z150,z4,z5])]],
   [[(1,[z151,z1,z55,z4,z5,z6]),(0,[z26,z0,z1,z3,z4,z34,z6]),(0,[z26,z0,z1,z3,z4,z126,z6]),(0,[z27,z0,z1,z3,z4,z5,z152]),(0,[z0,z1,z3,z153,z4,z5,z6])],[(0,[z12,z66,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z154]),(0,[z0,z1,z3,z4,z5,z6,z155])],[(0,[z156,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z157,z3,z4,z5,z6]),(0,[z77,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z158,z5,z6]),(0,[z0,z1,z159,z4,z5,z6,z73]),(0,[z0,z1,z3,z4,z160,z5,z6]),(0,[z0,z1,z3,z4,z5,z161,z6]),(0,[z0,z1,z3,z4,z5,z6,z162]),(0,[z0,z1,z3,z4,z5,z163,z6]),(0,[z0,z1,z3,z164,z4,z5,z6])],[(0,[z32,z118,z0,z1,z3,z4,z5]),(0,[z165,z0,z1,z3,z4,z5,z6])],[(0,[z166,z0,z3,z4,z97,z5,z6]),(0,[z167,z0,z1,z3,z55,z4,z5]),(0,[z26,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z116,z168,z4,z5]),(0,[z0,z1,z3,z59,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z169,z6]),(1,[z170,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z171,z23]),(1,[z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z31,z4,z5,z172]),(0,[z32,z0,z173,z1,z3,z4,z5])],[(0,[z174,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z175,z5,z6]),(0,[z0,z1,z3,z4,z176,z5,z6]),(0,[z30,z0,z1,z3,z4,z60,z6]),(0,[z177,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z178,z4,z5,z6]),(0,[z0,z1,z3,z10,z5,z6,z25])],[(0,[z179,z0,z1,z3,z4,z5,z6]),(0,[z82,z0,z1,z83,z3,z5,z6]),(0,[z12,z0,z1,z3,z180,z4,z5]),(0,[z0,z1,z3,z10,z4,z5,z25])],[(0,[z151,z0,z1,z4,z60,z5,z6]),(0,[z151,z0,z1,z3,z4,z11,z5])]],
   [[(0,[z181,z0,z1,z3,z4,z5,z6]),(1,[z114,z1,z3,z4,z5,z115]),(0,[z182,z12,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z183,z6]),(0,[z184,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z185]),(0,[z0,z1,z111,z3,z4,z23,z6]),(1,[z41,z0,z1,z3,z5,z65])],[(1,[z0,z186,z3,z4,z5,z6]),(0,[z0,z1,z3,z187,z4,z5,z6]),(0,[z0,z1,z188,z3,z4,z5,z6])],[(0,[z189,z0,z1,z3,z4,z5,z6]),(0,[z190,z0,z1,z3,z4,z5,z6]),(0,[z191,z0,z1,z3,z4,z5,z20]),(0,[z192,z0,z1,z3,z4,z5,z130])],[(0,[z0,z1,z3,z193,z55,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z194]),(0,[z0,z1,z3,z4,z5,z6,z195]),(1,[z196,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z40,z11,z5]),(0,[z0,z1,z9,z3,z4,z5,z25]),(0,[z0,z1,z3,z4,z197,z5,z6])],[(0,[z0,z1,z3,z4,z198,z5,z6]),(0,[z32,z0,z1,z3,z4,z5,z25])],[(0,[z166,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z54,z3,z4,z11,z5]),(0,[z0,z1,z4,z5,z48,z126,z6]),(0,[z0,z1,z4,z60,z5,z23,z6]),(0,[z199,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z200,z6]),(0,[z107,z0,z3,z4,z5,z126,z6]),(0,[z0,z1,z3,z4,z5,z201,z6]),(0,[z0,z36,z68,z3,z4,z5,z6]),(0,[z0,z1,z3,z202,z4,z5,z6]),(0,[z203,z0,z1,z3,z4,z5,z6]),(0,[z51,z0,z1,z3,z4,z5,z204])]],
   [[(0,[z77,z13,z0,z3,z4,z5,z6]),(0,[z118,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z205,z6]),(0,[z122,z0,z1,z83,z4,z5,z6]),(0,[z0,z1,z3,z59,z4,z5,z206]),(0,[z12,z0,z1,z3,z4,z5,z25])],[(0,[z0,z1,z3,z4,z5,z6,z207]),(0,[z0,z1,z3,z4,z5,z6,z208]),(0,[z0,z1,z3,z4,z11,z5,z130]),(0,[z0,z1,z3,z4,z5,z209,z6]),(0,[z30,z0,z1,z111,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z23,z6])],[(0,[z0,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z210,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z211]),(1,[z27,z1,z3,z4,z34,z6]),(0,[z0,z1,z3,z4,z5,z212,z6]),(1,[z0,z16,z3,z17,z5,z6]),(0,[z213,z0,z1,z3,z4,z40,z6]),(0,[z214,z0,z1,z3,z4,z5,z6]),(0,[z215,z12,z0,z1,z3,z4,z5]),(0,[z82,z0,z1,z3,z4,z133,z6]),(0,[z82,z0,z1,z3,z4,z204,z6])],[(1,[z216,z0,z1,z3,z5,z6])],[(0,[z191,z0,z217,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z60,z5,z63]),(0,[z12,z0,z147,z1,z3,z4,z5]),(0,[z218,z0,z1,z3,z4,z5,z6])],[(0,[z166,z67,z1,z3,z4,z5,z6]),(0,[z0,z1,z219,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z220,z5,z6]),(0,[z0,z1,z3,z4,z221,z5,z6]),(0,[z0,z1,z3,z4,z5,z222,z6]),(0,[z0,z1,z3,z4,z5,z6,z25])],[(0,[z223,z0,z1,z3,z4,z5,z6]),(0,[z224,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z225,z3,z4,z5,z6])],[(0,[z191,z0,z1,z4,z5,z106,z6]),(0,[z66,z0,z1,z4,z5,z106,z6]),(0,[z226,z0,z1,z3,z4,z5,z6]),(0,[z227,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z228,z5,z6]),(0,[z203,z32,z0,z1,z3,z4,z5]),(0,[z229,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z230,z4,z5,z6]),(0,[z118,z12,z0,z1,z3,z4,z5]),(0,[z77,z0,z68,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z231,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z232])],[(0,[z233,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z234,z6])],[(0,[z0,z235,z1,z3,z4,z5,z6]),(1,[z151,z0,z1,z9,z4,z5]),(0,[z82,z118,z0,z1,z3,z5,z6]),(0,[z0,z1,z9,z3,z69,z4,z5]),(0,[z0,z1,z3,z4,z5,z236,z6]),(0,[z0,z237,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z238,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z239]),(0,[z32,z0,z1,z3,z69,z4,z5]),(0,[z66,z0,z3,z17,z4,z5,z6]),(0,[z8,z0,z1,z3,z4,z11,z5])],[(1,[z240,z0,z1,z3,z4,z5]),(0,[z66,z0,z3,z4,z97,z5,z6]),(0,[z0,z1,z3,z4,z5,z241,z6]),(0,[z242,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z243,z6]),(0,[z0,z1,z3,z4,z244,z5,z6]),(0,[z0,z1,z3,z4,z5,z245,z6]),(0,[z0,z1,z68,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z43,z6]),(0,[z0,z1,z3,z4,z5,z246,z6])],[(0,[z12,z0,z1,z3,z69,z4,z5]),(1,[z1,z247,z3,z4,z5,z6]),(1,[z1,z3,z4,z248,z5,z6]),(0,[z0,z1,z83,z59,z4,z5,z6])],[(0,[z13,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z3,z249,z4,z5,z6]),(0,[z0,z1,z3,z250,z4,z5,z6]),(0,[z251,z0,z1,z3,z4,z5,z6]),(1,[z213,z0,z1,z3,z4,z6]),(0,[z252,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z106]),(0,[z41,z0,z1,z3,z4,z11,z5])]],
   [[(0,[z0,z1,z3,z253,z4,z5,z6]),(0,[z254,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z40,z5]),(0,[z0,z1,z255,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z5,z106])],[(0,[z256,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z257,z6]),(0,[z0,z1,z3,z258,z4,z5,z6]),(0,[z259,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z260,z5,z6]),(0,[z0,z1,z59,z4,z40,z5,z6]),(0,[z32,z0,z1,z3,z4,z40,z5])],[(0,[z261,z0,z1,z3,z4,z5,z6]),(0,[z0,z262,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z263,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z264,z6]),(0,[z0,z265,z1,z3,z4,z5,z6])],[(1,[z0,z1,z159,z4,z5,z6]),(0,[z82,z0,z1,z111,z3,z4,z6]),(0,[z12,z0,z1,z3,z4,z5,z106])],[(0,[z32,z151,z0,z1,z3,z4,z5]),(0,[z26,z1,z54,z3,z4,z5,z6]),(0,[z0,z36,z1,z9,z3,z4,z5]),(0,[z77,z0,z3,z4,z5,z130,z6]),(0,[z12,z0,z1,z3,z4,z40,z5])],[(0,[z266,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z54,z3,z4,z5]),(0,[z267,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z268,z5,z6]),(0,[z27,z0,z1,z3,z4,z126,z6]),(0,[z27,z0,z1,z3,z4,z34,z6]),(0,[z0,z269,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z25]),(1,[z0,z1,z3,z4,z11,z270])],[(0,[z191,z0,z1,z3,z4,z5,z6]),(0,[z151,z0,z1,z55,z4,z5,z6]),(0,[z66,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z271])],[(0,[z12,z151,z0,z1,z3,z4,z5]),(0,[z272,z0,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z273,z130,z6]),(0,[z0,z1,z111,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z274,z6]),(0,[z251,z32,z0,z1,z3,z4,z5])]],
   [[(0,[z12,z0,z1,z54,z3,z4,z5]),(0,[z0,z1,z3,z4,z275,z5,z6]),(0,[z0,z78,z1,z3,z4,z11,z5]),(0,[z276,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z277,z6]),(0,[z0,z1,z3,z4,z5,z278,z6])],[(0,[z0,z1,z3,z4,z5,z279,z6]),(0,[z0,z1,z3,z4,z5,z6,z280]),(0,[z281,z0,z1,z9,z3,z4,z5]),(0,[z1,z3,z4,z5,z246,z204,z6])],[(0,[z0,z1,z3,z4,z282,z5,z6]),(0,[z0,z1,z3,z4,z5,z283,z6]),(0,[z0,z1,z4,z5,z284,z204,z6])],[(0,[z13,z0,z53,z3,z4,z5,z6])],[(1,[z272,z1,z3,z4,z5,z285]),(0,[z0,z78,z3,z4,z5,z6,z73]),(0,[z0,z1,z3,z4,z60,z5,z6]),(0,[z286,z0,z1,z3,z4,z5,z6]),(0,[z0,z287,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z288])],[],[(0,[z32,z191,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z24,z5,z6]),(0,[z0,z1,z289,z3,z4,z5,z6])],[(0,[z0,z1,z3,z290,z4,z5,z6]),(0,[z67,z1,z3,z4,z34,z5,z6]),(0,[z0,z1,z3,z4,z148,z5,z6]),(0,[z0,z16,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z291,z6]),(0,[z42,z32,z0,z1,z3,z4,z5])]],
   [[(0,[z0,z36,z1,z9,z4,z5,z6]),(0,[z281,z0,z3,z4,z292,z5,z6]),(0,[z0,z96,z1,z3,z4,z130,z6]),(0,[z0,z1,z9,z3,z4,z97,z5]),(0,[z293,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z113]),(0,[z0,z294,z1,z3,z4,z5,z6]),(1,[z0,z1,z295,z3,z4,z5])],[(0,[z12,z191,z0,z1,z3,z4,z5]),(0,[z281,z12,z0,z1,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z97,z5]),(0,[z32,z0,z1,z3,z4,z5,z113])],[(0,[z296,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z4,z5,z106,z6]),(1,[z0,z3,z4,z5,z297,z6])],[(0,[z0,z1,z3,z4,z298,z5,z6]),(0,[z299,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z300,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z301,z6]),(0,[z0,z1,z3,z302,z4,z5,z6]),(0,[z122,z0,z1,z4,z40,z5,z6]),(1,[z0,z1,z3,z4,z5,z63]),(0,[z181,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z295,z3,z4,z5,z6])],[(0,[z0,z303,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z97,z5]),(0,[z12,z0,z1,z3,z4,z5,z113])],[(0,[z26,z13,z1,z3,z4,z5,z6]),(1,[z191,z1,z54,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z115,z25]),(1,[z0,z36,z1,z9,z4,z5]),(0,[z304,z0,z1,z3,z4,z5,z6]),(0,[z32,z224,z0,z1,z3,z4,z5]),(0,[z30,z0,z1,z59,z4,z5,z6]),(0,[z12,z0,z1,z3,z3,z4,z5]),(0,[z0,z305,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z306,z4,z5,z6]),(0,[z307,z0,z1,z3,z4,z5,z6]),(1,[z122,z0,z1,z40,z5,z6])],[(0,[z308,z0,z1,z3,z4,z5,z6]),(0,[z26,z0,z1,z3,z4,z11,z5]),(1,[z0,z1,z3,z116,z4,z5]),(0,[z0,z309,z1,z3,z4,z5,z6]),(0,[z0,z36,z1,z68,z4,z5,z6]),(0,[z77,z0,z1,z3,z4,z130,z6]),(0,[z0,z1,z3,z310,z4,z5,z6]),(0,[z0,z1,z3,z311,z4,z5,z6]),(0,[z0,z1,z3,z10,z4,z5,z6]),(0,[z312,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z11,z5])]],
   [[(0,[z151,z1,z3,z69,z4,z5,z6]),(0,[z313,z0,z1,z3,z5,z126,z6]),(0,[z0,z68,z3,z17,z4,z5,z6]),(0,[z281,z0,z1,z3,z17,z5,z6]),(0,[z0,z1,z3,z4,z97,z11,z5]),(0,[z12,z224,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z11,z5,z106]),(0,[z0,z1,z3,z4,z133,z5,z6]),(0,[z0,z1,z314,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z315,z6])],[(0,[z316,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z317,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z94]),(0,[z0,z68,z3,z4,z97,z5,z6]),(0,[z0,z16,z1,z3,z292,z5,z6]),(0,[z0,z1,z3,z4,z11,z6,z270])],[(0,[z0,z1,z3,z318,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z319]),(0,[z0,z1,z3,z4,z320,z5,z6]),(0,[z0,z3,z4,z321,z40,z5,z6]),(0,[z0,z1,z3,z4,z5,z322,z6]),(0,[z323,z0,z1,z3,z4,z5,z6])],[(0,[z324,z0,z1,z3,z4,z5,z6])],[(0,[z13,z0,z67,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z325,z5,z6]),(0,[z326,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z327,z4,z5,z6]),(0,[z0,z1,z3,z4,z45,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z328]),(0,[z329,z0,z3,z4,z5,z204,z6])],[(0,[z0,z1,z3,z4,z5,z330,z6]),(0,[z0,z96,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z273,z6]),(1,[z0,z1,z3,z5,z125,z6]),(0,[z12,z0,z1,z255,z3,z4,z5]),(0,[z41,z0,z1,z3,z10,z5,z6])],[(0,[z0,z331,z1,z3,z4,z5,z6]),(0,[z332,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z159,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z333,z5,z6]),(0,[z30,z0,z1,z3,z4,z23,z6]),(0,[z0,z1,z3,z334,z4,z5,z6])]],
   [[(0,[z0,z1,z335,z3,z4,z5,z6]),(0,[z336,z0,z1,z3,z4,z5,z6]),(0,[z30,z122,z0,z1,z4,z5,z6]),(0,[z337,z0,z1,z3,z4,z40,z5]),(0,[z0,z1,z83,z3,z59,z5,z6])],[(0,[z0,z1,z3,z4,z5,z338,z6])],[(0,[z339,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z340,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z73,z285]),(0,[z341,z0,z1,z3,z4,z5,z6]),(0,[z30,z0,z1,z4,z5,z23,z6])],[(0,[z0,z1,z3,z4,z342,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z172]),(0,[z0,z1,z3,z4,z142,z5,z6])],[(0,[z0,z67,z1,z9,z3,z4,z5]),(0,[z216,z0,z1,z3,z5,z130,z6]),(0,[z122,z0,z1,z3,z133,z5,z6]),(0,[z0,z1,z3,z4,z39,z5,z6])],[(0,[z0,z1,z3,z4,z5,z343,z6]),(0,[z0,z1,z3,z4,z5,z344,z6]),(0,[z0,z1,z3,z4,z345,z5,z6]),(0,[z41,z0,z1,z3,z4,z5,z25]),(0,[z0,z1,z3,z4,z5,z346,z6])],[(0,[z347,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z348,z5,z6]),(0,[z0,z1,z349,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z6]),(0,[z350,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z73]),(0,[z0,z1,z83,z3,z4,z11,z5]),(0,[z0,z1,z351,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z352,z5,z6])],[(0,[z0,z1,z3,z4,z4,z5,z6]),(0,[z0,z1,z3,z353,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z354,z6]),(0,[z0,z1,z3,z4,z5,z72,z25]),(0,[z0,z355,z1,z3,z4,z5,z6]),(0,[z0,z1,z356,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z357,z23,z6]),(0,[z0,z1,z3,z5,z163,z23,z6]),(0,[z0,z1,z9,z3,z358,z4,z5])],[(1,[z224,z0,z3,z4,z5,z72]),(1,[z0,z1,z3,z5,z163,z6]),(0,[z0,z1,z3,z4,z11,z5,z113])],[(0,[z0,z1,z3,z4,z5,z6,z359]),(0,[z0,z360,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z361,z4,z5,z6]),(0,[z82,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z31,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z362,z6])],[(0,[z0,z53,z68,z3,z4,z5,z6]),(0,[z0,z1,z3,z55,z4,z5,z6]),(0,[z118,z0,z1,z3,z4,z11,z5]),(1,[z21,z1,z3,z69,z5,z6]),(0,[z1,z3,z4,z34,z5,z126,z6]),(0,[z0,z1,z3,z4,z5,z363,z6]),(1,[z0,z1,z3,z4,z5,z338]),(1,[z0,z1,z3,z4,z5,z364]),(0,[z0,z1,z365,z3,z4,z5,z6])],[(1,[z26,z1,z3,z4,z126,z6]),(0,[z0,z1,z3,z4,z5,z6,z366]),(0,[z272,z0,z1,z3,z4,z5,z115]),(0,[z0,z1,z3,z4,z5,z65,z115]),(0,[z36,z1,z247,z3,z4,z5,z6]),(1,[z0,z3,z4,z321,z5,z6]),(0,[z32,z367,z0,z1,z3,z4,z5])],[(0,[z0,z368,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z168,z4,z5]),(1,[z281,z0,z3,z292,z5,z6]),(0,[z369,z0,z1,z3,z4,z5,z6]),(0,[z224,z0,z3,z4,z5,z72,z6]),(0,[z0,z1,z3,z4,z5,z370,z6]),(0,[z0,z1,z3,z4,z5,z371,z6])],[(0,[z0,z1,z3,z4,z5,z372,z6]),(0,[z0,z1,z53,z3,z4,z5,z6]),(0,[z0,z1,z373,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z168,z4,z5]),(0,[z0,z1,z3,z4,z5,z204,z6])],[(0,[z0,z1,z3,z4,z374,z5,z6]),(0,[z151,z0,z1,z4,z5,z106,z6]),(0,[z32,z21,z0,z1,z3,z4,z5])]],
   [[(0,[z21,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z4,z5,z106,z6,z113])],[(0,[z151,z0,z1,z54,z4,z5,z6]),(0,[z0,z36,z1,z168,z4,z5,z6]),(0,[z12,z0,z1,z3,z168,z4,z5]),(0,[z0,z1,z3,z4,z292,z5,z6]),(1,[z375,z0,z1,z4,z5,z6]),(0,[z376,z0,z1,z3,z4,z5,z6]),(0,[z82,z0,z1,z3,z5,z204,z6])],[(0,[z12,z21,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z69,z4,z11,z5]),(0,[z377,z0,z1,z3,z4,z5,z6]),(0,[z66,z0,z36,z3,z4,z5,z6]),(0,[z378,z0,z3,z4,z40,z5,z6]),(0,[z0,z1,z379,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z206]),(0,[z82,z32,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z380,z5,z6]),(0,[z0,z381,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z382,z6]),(0,[z383,z0,z1,z3,z4,z5,z6]),(0,[z122,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z384,z6]),(0,[z0,z1,z3,z4,z11,z133,z5])],[(0,[z0,z1,z3,z4,z385,z5,z6]),(0,[z0,z1,z84,z3,z4,z5,z6])],[(0,[z151,z191,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z386,z6]),(0,[z0,z1,z3,z4,z5,z6,z285]),(0,[z0,z1,z3,z31,z4,z5,z387])],[(0,[z0,z1,z3,z4,z388,z5,z6]),(0,[z0,z1,z3,z389,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z390]),(0,[z0,z1,z3,z4,z11,z5,z371]),(0,[z92,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z11,z5,z6])],[(0,[z391,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z392,z6]),(0,[z0,z1,z3,z4,z5,z393,z6]),(0,[z0,z1,z3,z4,z394,z5,z6])]],
   [[(0,[z395,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z396,z6]),(0,[z0,z1,z186,z3,z4,z5,z6]),(0,[z0,z1,z68,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z357,z6]),(0,[z0,z1,z3,z4,z5,z387,z6]),(0,[z397,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z398,z6]),(0,[z399,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z389,z4,z5])],[(1,[z0,z1,z3,z4,z5,z211]),(0,[z26,z118,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z400,z6]),(0,[z0,z1,z3,z4,z401,z5,z6]),(0,[z402,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z135,z5,z6]),(0,[z0,z1,z3,z4,z5,z403,z6])],[(0,[z0,z1,z3,z404,z4,z5,z6]),(0,[z405,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z59,z4,z5,z44]),(0,[z0,z1,z79,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z406,z5,z6])],[(0,[z407,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z43,z130,z6]),(0,[z0,z1,z3,z4,z408,z11,z5])],[(0,[z114,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z409,z6]),(0,[z82,z30,z0,z1,z3,z4,z6]),(0,[z30,z0,z1,z3,z4,z11,z5])],[(0,[z0,z1,z3,z4,z5,z410,z6]),(0,[z151,z0,z1,z3,z4,z5,z6]),(0,[z411,z0,z1,z3,z4,z5,z6]),(0,[z0,z412,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z413,z4,z5,z6]),(0,[z0,z36,z1,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z414,z5,z6]),(1,[z0,z1,z4,z5,z89,z6]),(0,[z0,z1,z3,z4,z248,z5,z6]),(0,[z12,z0,z415,z1,z3,z4,z5]),(0,[z416,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z417,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z418,z6])],[(0,[z0,z1,z3,z4,z5,z6,z419]),(0,[z0,z1,z420,z3,z4,z5,z6]),(0,[z166,z1,z54,z3,z4,z5,z6]),(0,[z421,z0,z1,z3,z4,z5,z6]),(0,[z0,z36,z1,z3,z4,z5,z94]),(0,[z62,z12,z0,z1,z3,z4,z5])],[(0,[z0,z1,z422,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z115]),(0,[z0,z1,z3,z4,z423,z5,z6]),(0,[z0,z1,z3,z4,z424,z5,z6]),(0,[z425,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z426,z6])],[(0,[z427,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z53,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z5,z115]),(0,[z0,z1,z3,z4,z40,z5,z6]),(0,[z428,z0,z1,z3,z4,z5,z6]),(1,[z177,z0,z1,z3,z4,z5]),(1,[z329,z0,z3,z4,z5,z6]),(0,[z405,z32,z0,z1,z3,z4,z5])],[(0,[z151,z1,z3,z4,z34,z5,z6]),(1,[z0,z1,z3,z5,z245,z6]),(0,[z0,z1,z3,z4,z11,z5,z126]),(0,[z27,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z429,z5,z6]),(0,[z281,z0,z1,z3,z4,z11,z5]),(0,[z86,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z54,z3,z4,z5,z6]),(0,[z430,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z285]),(0,[z431,z0,z1,z3,z4,z5,z6]),(0,[z30,z0,z1,z9,z3,z4,z5])],[(0,[z12,z0,z1,z53,z3,z4,z5]),(0,[z432,z0,z1,z3,z4,z5,z6]),(0,[z82,z21,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z115,z6]),(0,[z12,z0,z1,z3,z4,z5,z115]),(0,[z0,z1,z3,z4,z433,z5,z6]),(0,[z12,z434,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z435])],[(1,[z191,z0,z1,z9,z4,z5]),(0,[z436,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z26,z1,z3,z69,z4,z5,z6]),(0,[z0,z1,z3,z4,z437,z5,z6]),(0,[z0,z1,z3,z4,z5,z438,z6]),(0,[z66,z0,z3,z168,z4,z5,z6])],[(0,[z281,z0,z1,z3,z133,z5,z6]),(1,[z77,z0,z3,z4,z130,z6]),(1,[z439,z1,z3,z4,z5,z6]),(0,[z0,z96,z1,z9,z3,z4,z5]),(0,[z224,z0,z78,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z64,z6]),(1,[z82,z0,z1,z3,z204,z6]),(0,[z0,z1,z3,z4,z5,z6,z270])],[(0,[z0,z1,z3,z4,z5,z25,z73]),(0,[z0,z1,z3,z4,z5,z65,z73]),(0,[z0,z1,z111,z4,z60,z5,z6]),(0,[z0,z440,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z65,z6])],[(0,[z0,z1,z441,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z442,z5,z6]),(0,[z439,z1,z3,z4,z5,z130,z6]),(0,[z443,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z444,z5,z6])],[(0,[z13,z0,z3,z4,z97,z5,z6]),(0,[z114,z0,z1,z3,z4,z5,z285]),(0,[z1,z3,z4,z248,z40,z5,z6]),(0,[z0,z1,z3,z4,z445,z5,z6]),(0,[z86,z32,z0,z1,z3,z4,z5])],[(0,[z13,z0,z1,z3,z4,z5,z372]),(0,[z446,z0,z1,z3,z4,z5,z6]),(0,[z224,z0,z1,z3,z4,z5,z6]),(1,[z30,z0,z1,z4,z23,z6]),(0,[z30,z12,z0,z1,z3,z4,z5]),(0,[z0,z447,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z448,z6]),(0,[z0,z1,z3,z4,z5,z449,z6])],[(0,[z0,z1,z3,z4,z5,z6,z450]),(0,[z0,z1,z451,z3,z4,z5,z6]),(0,[z452,z0,z1,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z7,z23,z6])],[(0,[z453,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z454,z6]),(0,[z0,z1,z3,z4,z5,z455,z6]),(0,[z0,z1,z3,z4,z5,z456,z6]),(0,[z122,z0,z1,z3,z40,z5,z6]),(0,[z0,z1,z3,z4,z457,z5,z6]),(0,[z458,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z77,z0,z1,z9,z3,z4,z5]),(0,[z375,z0,z1,z4,z5,z130,z6]),(0,[z0,z1,z3,z459,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z460,z6]),(1,[z0,z1,z3,z4,z5,z280]),(0,[z0,z1,z3,z4,z461,z5,z6]),(0,[z462,z36,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z463,z6]),(0,[z0,z1,z3,z4,z464,z5,z6])],[(0,[z0,z1,z3,z465,z4,z5,z6]),(0,[z0,z1,z466,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z5,z20]),(0,[z0,z467,z1,z3,z4,z5,z6]),(0,[z0,z1,z468,z4,z5,z6,z285]),(0,[z170,z1,z3,z4,z5,z23,z6]),(0,[z177,z0,z1,z9,z3,z4,z5]),(1,[z32,z0,z1,z3,z4,z11])],[(0,[z32,z166,z0,z1,z3,z4,z5]),(0,[z1,z54,z3,z4,z34,z5,z6]),(0,[z0,z1,z3,z4,z469,z5,z6]),(0,[z26,z1,z3,z4,z5,z126,z6]),(0,[z170,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z470,z5]),(0,[z0,z1,z3,z4,z5,z106,z6]),(0,[z0,z1,z3,z4,z5,z471,z6])],[(0,[z0,z1,z3,z4,z5,z472,z6]),(0,[z0,z1,z3,z4,z5,z473,z6]),(0,[z82,z0,z1,z9,z3,z4,z5])],[(0,[z13,z0,z1,z3,z4,z5,z6]),(0,[z474,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z475,z4,z5,z6]),(0,[z32,z77,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z364,z130]),(0,[z0,z1,z3,z4,z5,z6,z476]),(0,[z41,z0,z1,z3,z4,z5,z6]),(0,[z0,z477,z1,z3,z4,z5,z6])],[(0,[z12,z166,z0,z1,z3,z4,z5]),(0,[z478,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z479,z5,z6]),(0,[z281,z0,z1,z3,z4,z5,z338]),(0,[z77,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z112])],[(0,[z191,z1,z54,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z480,z6]),(0,[z0,z1,z3,z4,z481,z5,z6]),(0,[z272,z0,z1,z3,z4,z5,z285]),(0,[z0,z1,z3,z4,z5,z25,z285]),(0,[z0,z1,z3,z4,z5,z65,z285]),(1,[z0,z1,z3,z4,z5,z37]),(0,[z434,z0,z1,z3,z4,z5,z6]),(0,[z0,z482,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z270])],[(0,[z0,z1,z3,z483,z4,z5,z6]),(0,[z91,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z484,z4,z5,z6]),(0,[z0,z1,z3,z485,z4,z5,z6])],[(0,[z26,z151,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z115]),(0,[z375,z0,z1,z3,z4,z5,z6]),(0,[z486,z0,z1,z4,z5,z204,z6]),(0,[z0,z1,z3,z4,z221,z11,z5]),(0,[z0,z1,z3,z487,z4,z11,z5])],[(0,[z13,z1,z3,z4,z34,z5,z6]),(0,[z166,z0,z1,z9,z3,z4,z5]),(1,[z0,z217,z3,z4,z5,z6]),(1,[z313,z0,z1,z3,z5,z6]),(0,[z105,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z488,z3,z4,z5,z6]),(0,[z0,z489,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z150,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z490]),(0,[z77,z0,z1,z3,z4,z97,z6]),(0,[z0,z1,z3,z4,z5,z491,z6]),(0,[z0,z1,z9,z3,z4,z133,z5]),(0,[z0,z1,z3,z4,z11,z5,z204])],[(0,[z0,z1,z3,z4,z34,z11,z5]),(0,[z0,z1,z3,z4,z5,z492,z6]),(0,[z0,z493,z1,z3,z4,z5,z6]),(0,[z66,z0,z1,z168,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z494,z6]),(1,[z51,z0,z1,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z133,z5])],[(0,[z0,z67,z1,z3,z4,z11,z5]),(0,[z439,z0,z1,z3,z4,z5,z6]),(0,[z0,z78,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z362,z11,z5]),(0,[z32,z0,z1,z3,z4,z362,z5])]],
   [[(1,[z107,z0,z3,z4,z5,z6]),(0,[z30,z66,z0,z1,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z73]),(0,[z0,z1,z3,z495,z4,z5,z6]),(0,[z0,z496,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z297,z6]),(0,[z32,z41,z0,z1,z3,z4,z5])],[(0,[z497,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z5,z73]),(0,[z190,z12,z0,z1,z3,z4,z5]),(0,[z12,z0,z1,z3,z4,z133,z5]),(0,[z32,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z498,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z4,z5,z115]),(0,[z499,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z500,z5,z6]),(0,[z12,z0,z1,z3,z4,z362,z5])],[(0,[z0,z1,z3,z3,z4,z5,z6]),(0,[z0,z1,z501,z3,z4,z5,z6]),(1,[z478,z0,z1,z3,z4,z5])],[(0,[z0,z1,z502,z3,z4,z5,z6]),(0,[z0,z1,z3,z168,z4,z11,z5]),(0,[z0,z1,z3,z4,z503,z5,z6]),(0,[z12,z0,z1,z3,z4,z5,z73]),(0,[z12,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z65])],[(0,[z504,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z372]),(0,[z32,z281,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z505]),(0,[z0,z1,z3,z4,z5,z29,z6])],[(0,[z0,z1,z3,z4,z5,z5,z6]),(0,[z0,z1,z506,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z115,z6,z285]),(0,[z507,z0,z1,z3,z4,z5,z6])],[(0,[z21,z0,z1,z3,z69,z5,z6]),(0,[z478,z0,z1,z3,z168,z4,z5]),(0,[z508,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z333,z6])]],
   [[(0,[z509,z0,z1,z3,z4,z5,z6]),(0,[z378,z0,z1,z3,z4,z5,z6]),(0,[z329,z0,z1,z3,z4,z5,z6])],[(0,[z0,z510,z1,z3,z4,z5,z6]),(1,[z0,z1,z4,z5,z492,z6]),(0,[z0,z3,z17,z4,z292,z5,z6]),(0,[z511,z0,z1,z3,z4,z5,z6]),(0,[z32,z32,z0,z1,z3,z4,z5])],[(0,[z0,z1,z512,z3,z4,z5,z6]),(0,[z118,z0,z1,z3,z69,z5,z6]),(0,[z118,z0,z1,z3,z148,z5,z6]),(0,[z0,z1,z3,z4,z513,z5,z6]),(0,[z462,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z514,z6]),(1,[z0,z78,z3,z4,z5,z73]),(0,[z0,z1,z3,z180,z4,z5,z6])],[(0,[z1,z54,z3,z69,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z515,z6]),(0,[z21,z0,z1,z3,z4,z11,z5]),(1,[z462,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z345,z5]),(0,[z0,z1,z3,z516,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z172])],[(0,[z517,z0,z1,z3,z4,z5,z6]),(0,[z191,z0,z1,z3,z4,z11,z5]),(0,[z32,z27,z0,z1,z3,z4,z5]),(0,[z32,z114,z0,z1,z3,z4,z5]),(0,[z32,z0,z1,z3,z518,z4,z5])],[(0,[z0,z1,z519,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z520,z6]),(0,[z0,z1,z3,z4,z521,z5,z6]),(0,[z216,z0,z1,z3,z4,z5,z6]),(0,[z199,z1,z3,z4,z5,z204,z6])],[(1,[z0,z1,z3,z4,z5,z6]),(0,[z26,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z126]),(0,[z0,z1,z3,z17,z4,z5,z6]),(0,[z0,z1,z83,z3,z133,z5,z6]),(0,[z0,z1,z9,z111,z3,z4,z5])],[(0,[z118,z151,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z522]),(0,[z32,z0,z1,z3,z4,z5,z126]),(0,[z12,z27,z0,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z285]),(0,[z12,z114,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z97,z5,z6]),(0,[z32,z0,z1,z111,z3,z4,z5]),(0,[z523,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z9,z3,z4,z148,z5]),(0,[z21,z0,z1,z3,z133,z5,z6]),(0,[z32,z0,z1,z3,z4,z5,z285]),(0,[z177,z30,z0,z1,z3,z4,z5]),(1,[z0,z1,z4,z5,z284,z6]),(0,[z0,z1,z3,z133,z5,z204,z6])],[(0,[z13,z0,z1,z3,z4,z5,z419]),(0,[z524,z0,z1,z3,z4,z5,z6]),(1,[z166,z67,z3,z4,z5,z6]),(0,[z525,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z148,z5]),(0,[z0,z1,z3,z4,z5,z526,z6])],[(0,[z527,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z515]),(0,[z12,z0,z1,z3,z4,z5,z126]),(1,[z0,z1,z3,z4,z5,z359]),(0,[z528,z0,z1,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z7,z6]),(0,[z182,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z111,z3,z4,z5]),(0,[z529,z0,z1,z3,z4,z5,z6])],[(0,[z167,z0,z1,z3,z4,z5,z6]),(0,[z118,z0,z1,z3,z133,z5,z6]),(0,[z12,z0,z1,z3,z4,z5,z285]),(0,[z0,z1,z3,z4,z530,z5,z6]),(0,[z192,z0,z1,z3,z4,z5,z6]),(0,[z0,z96,z1,z3,z4,z5,z29]),(1,[z0,z1,z3,z4,z5,z531])],[(0,[z191,z0,z1,z9,z3,z4,z5]),(0,[z12,z0,z1,z3,z4,z148,z5]),(0,[z0,z1,z3,z532,z4,z5,z6]),(0,[z66,z0,z1,z9,z3,z4,z5]),(0,[z0,z533,z1,z3,z4,z5,z6])],[(0,[z26,z67,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z148,z11,z5]),(0,[z272,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z534,z5,z6]),(1,[z0,z1,z3,z4,z5,z535]),(0,[z536,z0,z1,z3,z4,z5,z6])],[(0,[z537,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z67,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z538,z5,z6]),(1,[z0,z1,z3,z4,z5,z539]),(0,[z27,z0,z1,z3,z4,z5,z280]),(0,[z540,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z541,z6]),(0,[z0,z1,z3,z542,z4,z5,z6]),(0,[z0,z1,z441,z9,z3,z4,z5]),(1,[z32,z0,z1,z3,z4,z5])],[(1,[z0,z1,z3,z4,z5,z194]),(0,[z0,z1,z3,z543,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z89,z6]),(1,[z165,z0,z1,z3,z5,z6]),(0,[z523,z32,z0,z1,z3,z4,z5])]],
   [[(1,[z0,z1,z3,z4,z5,z152]),(0,[z544,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z545,z3,z4,z5,z6])],[(0,[z0,z1,z1,z3,z4,z5,z6]),(0,[z12,z0,z67,z1,z3,z4,z5]),(0,[z0,z1,z3,z546,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z539,z6]),(1,[z0,z1,z468,z4,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z73]),(0,[z0,z1,z3,z4,z547,z5,z6]),(1,[z0,z1,z3,z4,z345,z5]),(1,[z1,z3,z4,z5,z246,z6]),(0,[z0,z1,z3,z4,z548,z5,z6]),(1,[z0,z1,z3,z4,z5,z387]),(0,[z0,z1,z3,z4,z5,z549,z6]),(0,[z41,z0,z1,z3,z5,z65,z6]),(0,[z0,z1,z295,z3,z4,z11,z5])],[(0,[z550,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z193,z4,z5]),(0,[z551,z0,z1,z3,z4,z5,z6]),(0,[z196,z0,z1,z3,z4,z5,z6]),(0,[z552,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z321,z5,z6]),(1,[z0,z1,z3,z4,z5,z206])],[(0,[z151,z166,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z193,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z171]),(0,[z0,z1,z3,z4,z5,z6,z553]),(0,[z0,z305,z1,z3,z4,z11,z5])],[(0,[z82,z281,z0,z1,z3,z5,z6]),(0,[z215,z0,z1,z3,z4,z5,z6])],[(0,[z0,z554,z1,z3,z4,z5,z6]),(0,[z0,z16,z1,z9,z3,z4,z5]),(0,[z0,z1,z83,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z135,z60,z5])],[(0,[z0,z1,z555,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z556,z5,z6]),(0,[z557,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z72,z115]),(0,[z0,z1,z558,z3,z4,z5,z6]),(1,[z376,z1,z3,z4,z5,z6]),(0,[z0,z559,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z531,z6]),(0,[z32,z0,z1,z84,z3,z4,z5])],[(0,[z0,z1,z3,z4,z560,z5,z6]),(0,[z27,z0,z1,z3,z4,z11,z5])]],
   [[(0,[z191,z0,z1,z9,z4,z5,z6]),(0,[z66,z0,z1,z9,z4,z5,z6]),(0,[z0,z1,z561,z3,z4,z5,z6]),(0,[z337,z0,z1,z3,z4,z5,z6]),(0,[z544,z32,z0,z1,z3,z4,z5])],[(1,[z167,z0,z1,z3,z4,z5]),(0,[z0,z1,z562,z3,z4,z5,z6]),(0,[z0,z1,z468,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z563]),(0,[z0,z1,z3,z4,z5,z6,z564]),(1,[z0,z1,z3,z4,z39,z5]),(0,[z0,z1,z9,z3,z31,z4,z5])],[(0,[z0,z1,z3,z565,z4,z5,z6]),(0,[z0,z1,z3,z4,z566,z5,z6]),(0,[z191,z0,z186,z3,z4,z5,z6]),(0,[z118,z0,z1,z3,z4,z5,z6]),(0,[z567,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z247,z3,z4,z5,z6]),(0,[z0,z36,z1,z4,z60,z5,z6]),(0,[z568,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z569,z6]),(0,[z32,z0,z96,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z570,z6]),(0,[z376,z1,z3,z4,z40,z5,z6]),(0,[z0,z1,z3,z4,z5,z171,z6]),(0,[z32,z0,z1,z3,z31,z4,z5]),(0,[z0,z173,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z571,z6]),(0,[z0,z1,z3,z4,z5,z572,z6]),(1,[z507,z0,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z270]),(0,[z0,z1,z3,z4,z5,z573,z6]),(0,[z0,z1,z3,z4,z5,z574,z6])],[(0,[z0,z1,z575,z3,z4,z5,z6]),(0,[z0,z3,z4,z97,z5,z130,z6]),(0,[z0,z96,z1,z3,z4,z11,z5]),(0,[z41,z0,z1,z3,z4,z5,z65]),(0,[z32,z0,z1,z3,z4,z5,z270])],[(0,[z576,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z577,z5,z6]),(0,[z0,z1,z3,z578,z4,z5,z6]),(0,[z12,z0,z96,z1,z3,z4,z5]),(0,[z12,z0,z1,z3,z31,z4,z5]),(0,[z0,z1,z3,z4,z5,z535,z6]),(0,[z0,z1,z3,z4,z5,z579,z6])],[(0,[z77,z166,z0,z3,z4,z5,z6]),(0,[z30,z151,z0,z1,z4,z5,z6]),(0,[z118,z0,z1,z3,z4,z5,z515]),(0,[z0,z1,z580,z3,z4,z5,z6]),(0,[z281,z66,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z581,z5,z6]),(0,[z582,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z583,z4,z5,z6]),(0,[z0,z1,z584,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z539,z126]),(0,[z0,z1,z3,z4,z5,z152,z6]),(0,[z66,z0,z1,z68,z4,z5,z6]),(0,[z0,z36,z1,z4,z5,z106,z6]),(0,[z213,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z204]),(0,[z12,z0,z1,z3,z4,z5,z270])]],
   [[(0,[z67,z1,z53,z3,z4,z5,z6]),(0,[z118,z1,z3,z4,z34,z5,z6]),(0,[z0,z1,z585,z3,z4,z5,z6]),(0,[z586,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z37,z6]),(0,[z32,z0,z1,z3,z4,z5,z204]),(0,[z0,z1,z3,z10,z4,z5,z65]),(0,[z0,z1,z3,z4,z5,z390,z6])],[(1,[z0,z1,z3,z4,z5,z419]),(0,[z114,z272,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z115,z73])],[(0,[z587,z0,z1,z3,z4,z5,z6]),(0,[z588,z0,z1,z3,z4,z5,z6]),(0,[z589,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z590,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z333,z40,z6])],[(0,[z191,z0,z1,z55,z4,z5,z6]),(0,[z118,z0,z1,z3,z4,z5,z194]),(0,[z0,z1,z3,z4,z5,z591,z6]),(0,[z77,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z9,z9,z3,z4,z5]),(0,[z12,z0,z1,z3,z4,z5,z204])],[(0,[z0,z16,z1,z3,z17,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z72]),(0,[z0,z1,z3,z4,z592,z5,z6]),(0,[z32,z0,z1,z9,z3,z4,z5])],[(0,[z272,z1,z3,z4,z5,z6,z285]),(0,[z0,z1,z3,z593,z4,z5,z6]),(0,[z0,z1,z3,z59,z4,z11,z5]),(0,[z0,z1,z111,z3,z31,z4,z6])],[(0,[z594,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z55,z4,z5]),(0,[z595,z0,z1,z3,z4,z5,z6]),(0,[z596,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z597,z5,z6]),(0,[z0,z1,z598,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z599]),(1,[z337,z0,z1,z3,z4,z5]),(0,[z0,z1,z335,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z65]),(0,[z12,z0,z1,z3,z4,z141,z5]),(0,[z177,z0,z1,z3,z4,z11,z5])],[(0,[z32,z0,z1,z3,z55,z4,z5]),(0,[z191,z0,z1,z3,z4,z5,z211]),(0,[z0,z1,z68,z3,z4,z5,z6]),(0,[z600,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z9,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z5,z65]),(0,[z0,z1,z601,z3,z4,z5,z6])]],
   [[(0,[z30,z191,z0,z1,z4,z5,z6]),(0,[z224,z0,z1,z3,z4,z5,z73]),(0,[z0,z1,z9,z3,z4,z5,z463]),(0,[z0,z1,z3,z4,z141,z5,z6]),(0,[z602,z0,z1,z3,z4,z5,z6]),(0,[z82,z0,z1,z3,z4,z11,z5]),(0,[z486,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z31,z4,z11,z5]),(0,[z0,z1,z3,z4,z11,z5,z603]),(0,[z367,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z604,z6]),(0,[z0,z1,z3,z55,z4,z11,z5]),(0,[z281,z0,z3,z4,z97,z5,z6]),(0,[z605,z0,z1,z3,z4,z5,z6])],[(0,[z12,z0,z1,z3,z55,z4,z5]),(0,[z0,z1,z3,z4,z606,z5,z6]),(0,[z0,z607,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z5,z65]),(0,[z0,z1,z3,z608,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z11,z6])],[(0,[z13,z166,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z609]),(0,[z0,z1,z3,z4,z408,z5,z6]),(0,[z32,z0,z1,z68,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z610,z6])],[(0,[z32,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z611,z3,z4,z5,z6])],[(0,[z8,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z612]),(0,[z0,z613,z1,z3,z4,z5,z6]),(0,[z614,z0,z1,z3,z4,z5,z6]),(1,[z199,z1,z3,z4,z5,z6])],[(0,[z615,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z68,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z616,z6]),(0,[z32,z0,z1,z3,z4,z5,z5])],[(0,[z166,z0,z1,z3,z4,z11,z5]),(0,[z77,z281,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z292,z11,z5]),(0,[z0,z1,z617,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z618,z5,z6]),(0,[z0,z1,z9,z3,z10,z4,z5]),(0,[z12,z12,z0,z1,z3,z4,z5])]],
   [[(1,[z0,z1,z9,z4,z5,z113]),(0,[z32,z0,z1,z3,z10,z4,z5])],[(0,[z0,z1,z619,z3,z4,z5,z6]),(0,[z0,z620,z1,z3,z4,z5,z6]),(0,[z621,z0,z1,z3,z4,z5,z6]),(1,[z192,z0,z1,z3,z4,z5]),(0,[z0,z96,z1,z3,z4,z97,z6]),(0,[z0,z1,z83,z3,z40,z5,z6]),(0,[z82,z0,z1,z3,z31,z5,z6]),(0,[z0,z1,z3,z4,z5,z603,z6]),(0,[z0,z1,z3,z4,z362,z6,z270])],[(0,[z0,z1,z3,z4,z622,z5,z6]),(0,[z118,z21,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z492,z6,z285]),(0,[z0,z1,z9,z3,z4,z292,z5]),(1,[z1,z3,z4,z5,z273,z6]),(0,[z0,z1,z3,z4,z5,z623,z6])],[(0,[z624,z0,z1,z3,z4,z5,z6]),(0,[z281,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z292,z5]),(0,[z0,z1,z3,z4,z5,z130,z6]),(0,[z0,z1,z3,z4,z5,z364,z6]),(0,[z0,z1,z3,z4,z625,z5,z6]),(0,[z507,z0,z3,z4,z5,z23,z6]),(0,[z12,z0,z1,z9,z4,z5,z6]),(0,[z12,z0,z1,z3,z10,z4,z5])],[(0,[z0,z1,z53,z9,z3,z4,z5]),(0,[z21,z1,z3,z69,z4,z5,z6]),(0,[z0,z3,z4,z5,z480,z126,z6]),(0,[z0,z1,z3,z4,z5,z72,z6]),(0,[z0,z1,z3,z4,z626,z5,z6]),(1,[z411,z0,z1,z3,z4,z5]),(0,[z0,z3,z4,z5,z297,z204,z6]),(0,[z627,z0,z1,z3,z4,z5,z6])],[(0,[z8,z32,z0,z1,z3,z4,z5])],[(0,[z628,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z292,z5]),(0,[z32,z122,z0,z1,z3,z4,z5]),(0,[z397,z0,z1,z3,z4,z11,z5])],[(0,[z118,z1,z3,z4,z148,z5,z6]),(0,[z0,z1,z3,z4,z5,z629,z6]),(0,[z281,z0,z1,z3,z4,z5,z359]),(0,[z0,z533,z1,z9,z3,z4,z5]),(0,[z61,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z470,z5,z6]),(0,[z0,z1,z3,z4,z5,z630,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z65,z72]),(0,[z411,z0,z1,z3,z4,z5,z23]),(1,[z0,z1,z3,z4,z5,z112]),(0,[z0,z1,z379,z9,z3,z4,z5]),(0,[z631,z0,z1,z3,z4,z5,z6]),(0,[z82,z12,z0,z1,z3,z4,z5])],[(0,[z1,z3,z69,z4,z34,z5,z6]),(0,[z30,z0,z36,z1,z4,z5,z6]),(0,[z0,z1,z3,z632,z4,z5,z6]),(0,[z122,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z111,z3,z4,z5,z6]),(0,[z0,z1,z3,z358,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z362,z5])],[(0,[z0,z1,z3,z4,z5,z6,z633]),(0,[z281,z0,z16,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z634,z6]),(0,[z0,z78,z1,z3,z4,z5,z73]),(0,[z407,z0,z1,z3,z4,z11,z5])],[(0,[z166,z0,z53,z3,z4,z5,z6]),(0,[z114,z0,z1,z3,z4,z11,z5]),(0,[z224,z0,z1,z3,z4,z5,z72]),(0,[z0,z1,z9,z3,z4,z60,z5])],[(0,[z635,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z636,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z637]),(0,[z32,z0,z1,z3,z4,z60,z5])],[(0,[z0,z1,z3,z4,z638,z5,z6]),(0,[z281,z0,z1,z3,z292,z5,z6]),(0,[z0,z1,z3,z639,z4,z5,z6])],[(0,[z0,z1,z3,z4,z640,z5,z6]),(0,[z0,z641,z1,z3,z4,z5,z6]),(0,[z32,z26,z0,z1,z3,z4,z5]),(0,[z32,z272,z0,z1,z3,z4,z5]),(0,[z0,z1,z111,z3,z4,z5,z531])],[(0,[z0,z1,z3,z4,z5,z480,z6]),(0,[z240,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z642,z4,z5,z6]),(0,[z643,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z644,z3,z4,z5,z6]),(0,[z0,z3,z17,z4,z97,z5,z6]),(0,[z645,z0,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z60,z5]),(0,[z32,z0,z381,z1,z3,z4,z5])]],
   [[(0,[z0,z1,z3,z4,z646,z5,z6]),(0,[z0,z68,z3,z168,z4,z5,z6]),(0,[z0,z1,z3,z4,z647,z5,z6]),(0,[z0,z1,z3,z4,z648,z5,z6]),(0,[z0,z1,z3,z649,z4,z5,z6]),(0,[z0,z1,z3,z5,z125,z130,z6]),(0,[z0,z1,z3,z4,z5,z284,z6]),(0,[z32,z0,z1,z611,z3,z4,z5])],[(0,[z12,z272,z0,z1,z3,z4,z5]),(0,[z122,z12,z0,z1,z3,z4,z5]),(0,[z650,z0,z1,z3,z4,z5,z6]),(0,[z32,z30,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z288,z6])],[(0,[z0,z1,z3,z4,z5,z651,z6]),(0,[z652,z0,z1,z3,z4,z5,z6]),(0,[z21,z0,z1,z3,z148,z5,z6]),(0,[z313,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z5,z245,z126,z6])],[(0,[z653,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z72,z285]),(0,[z114,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z654,z3,z4,z5,z6]),(0,[z0,z1,z3,z518,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z655]),(0,[z151,z0,z1,z9,z3,z4,z5]),(0,[z196,z0,z1,z4,z5,z126,z6]),(0,[z0,z1,z656,z3,z4,z5,z6]),(0,[z0,z657,z1,z3,z4,z5,z6]),(0,[z32,z0,z78,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z535,z204])],[(0,[z0,z1,z3,z4,z5,z658,z6]),(0,[z165,z0,z1,z3,z5,z23,z6]),(0,[z0,z1,z3,z4,z659,z5,z6])],[(0,[z0,z660,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z661,z5,z6]),(0,[z0,z1,z3,z4,z11,z5,z5])],[(0,[z191,z0,z1,z4,z60,z5,z6]),(0,[z66,z0,z1,z4,z60,z5,z6]),(0,[z66,z0,z1,z3,z4,z11,z5]),(0,[z0,z662,z1,z3,z4,z5,z6]),(0,[z0,z663,z1,z3,z4,z5,z6]),(0,[z12,z0,z78,z1,z3,z4,z5]),(0,[z0,z1,z111,z3,z4,z60,z6]),(0,[z421,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z31,z4,z204,z6]),(0,[z0,z1,z3,z31,z4,z133,z6]),(0,[z0,z1,z3,z4,z5,z664,z6])]],
   [[(0,[z272,z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z665,z5,z6]),(0,[z0,z1,z3,z4,z666,z5,z6]),(0,[z0,z1,z9,z3,z459,z4,z5]),(0,[z402,z12,z0,z1,z3,z4,z5])],[(1,[z66,z0,z168,z4,z5,z6]),(0,[z281,z0,z68,z3,z4,z5,z6]),(0,[z0,z1,z667,z3,z4,z5,z6]),(0,[z668,z0,z1,z3,z4,z5,z6]),(0,[z669,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z670,z3,z4,z5,z6]),(0,[z671,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z487,z4,z5,z6])],[(0,[z0,z1,z54,z9,z3,z4,z5]),(0,[z0,z1,z672,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z673,z6]),(0,[z0,z1,z3,z4,z5,z674,z6]),(0,[z0,z1,z3,z4,z282,z11,z5])],[(0,[z0,z1,z3,z4,z5,z675,z6]),(0,[z166,z0,z67,z3,z4,z5,z6]),(0,[z676,z0,z1,z3,z4,z5,z6]),(0,[z677,z0,z1,z3,z4,z5,z6]),(0,[z77,z0,z96,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z678,z6]),(1,[z1,z3,z4,z5,z357,z6]),(0,[z679,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z680,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z34,z5,z6]),(0,[z240,z0,z1,z3,z4,z5,z126]),(0,[z0,z1,z3,z681,z4,z5,z6]),(0,[z0,z78,z1,z3,z4,z5,z72]),(0,[z82,z122,z0,z1,z3,z5,z6]),(1,[z378,z0,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z59,z4,z5]),(0,[z0,z1,z3,z4,z60,z11,z5]),(0,[z453,z0,z1,z3,z4,z11,z5])],[(0,[z0,z67,z1,z3,z4,z5,z6]),(0,[z191,z0,z1,z54,z4,z5,z6]),(0,[z0,z1,z3,z682,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z683,z6]),(0,[z0,z96,z1,z3,z4,z5,z271]),(0,[z0,z1,z9,z3,z4,z5,z72]),(0,[z32,z0,z1,z3,z59,z4,z5]),(0,[z0,z1,z3,z684,z4,z5,z6]),(0,[z0,z1,z3,z4,z362,z5,z6])],[(0,[z0,z1,z3,z4,z685,z5,z6]),(0,[z0,z1,z686,z3,z4,z5,z6]),(0,[z687,z0,z1,z3,z4,z5,z6]),(0,[z32,z0,z16,z1,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z5,z72]),(0,[z0,z415,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z688,z4,z5,z6]),(0,[z0,z1,z3,z4,z689,z5,z6]),(0,[z151,z0,z1,z9,z4,z5,z6]),(0,[z0,z1,z3,z690,z4,z5,z6]),(0,[z1,z3,z69,z4,z148,z5,z6]),(0,[z0,z16,z1,z3,z4,z11,z5]),(0,[z0,z691,z1,z3,z4,z5,z6]),(1,[z486,z0,z1,z4,z5,z6])],[(0,[z1,z53,z54,z3,z4,z5,z6]),(0,[z0,z692,z1,z3,z4,z5,z6]),(0,[z0,z217,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z693,z4,z5,z6]),(0,[z12,z0,z1,z3,z59,z4,z5]),(0,[z443,z0,z1,z9,z3,z4,z5])],[(0,[z151,z1,z3,z55,z4,z5,z6]),(0,[z0,z1,z3,z4,z694,z5,z6]),(0,[z12,z0,z16,z1,z3,z4,z5]),(0,[z0,z1,z3,z695,z4,z5,z6]),(0,[z12,z0,z1,z3,z4,z5,z72]),(0,[z0,z1,z3,z4,z696,z5,z6]),(0,[z86,z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z697]),(0,[z698,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z699,z5,z6]),(0,[z700,z0,z1,z3,z4,z5,z6])],[(0,[z66,z0,z53,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z48,z6]),(0,[z0,z1,z3,z168,z4,z5,z6]),(0,[z0,z1,z3,z4,z701,z5,z6]),(0,[z224,z0,z1,z9,z3,z4,z5])],[(0,[z677,z32,z0,z1,z3,z4,z5])],[(0,[z151,z1,z53,z3,z4,z5,z6]),(0,[z0,z702,z1,z3,z4,z5,z6]),(0,[z0,z16,z1,z3,z133,z5,z6]),(0,[z0,z1,z3,z703,z4,z5,z6])],[(0,[z32,z13,z0,z1,z3,z4,z5]),(0,[z704,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z705]),(0,[z0,z1,z3,z4,z5,z6,z271]),(1,[z86,z0,z1,z3,z4,z5])],[(0,[z0,z706,z1,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z3,z4,z5,z707]),(0,[z151,z191,z1,z9,z4,z5]),(0,[z0,z1,z3,z708,z4,z5]),(0,[z192,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z709,z4,z5]),(0,[z710,z1,z3,z4,z5,z6])],[(0,[z191,z0,z217,z9,z4,z5])],[(0,[z166,z67,z9,z3,z4,z5]),(0,[z77,z439,z3,z4,z130,z6]),(0,[z0,z1,z5,z43,z125,z6]),(0,[z411,z0,z1,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z246]),(0,[z199,z1,z3,z4,z5,z535])],[(0,[z0,z1,z3,z4,z5,z711])],[(0,[z0,z1,z3,z4,z5,z712]),(0,[z191,z1,z54,z4,z5,z211]),(0,[z66,z0,z649,z4,z5,z6]),(0,[z0,z1,z9,z713,z4,z5])],[(0,[z12,z21,z1,z3,z69,z5]),(0,[z0,z1,z9,z4,z268,z5]),(0,[z375,z0,z4,z97,z5,z6])],[(0,[z0,z3,z4,z5,z714,z6]),(0,[z0,z1,z3,z4,z5,z715]),(0,[z77,z0,z3,z4,z212,z6]),(0,[z439,z1,z4,z5,z43,z6]),(0,[z0,z1,z3,z4,z5,z112])],[(0,[z12,z0,z1,z3,z4,z5]),(0,[z0,z1,z9,z686,z4,z5]),(0,[z3,z4,z248,z321,z5,z6]),(0,[z0,z1,z3,z4,z716,z5]),(0,[z0,z3,z4,z5,z717,z6]),(0,[z32,z0,z1,z718,z4,z5])],[(0,[z0,z1,z3,z4,z5,z719]),(0,[z13,z53,z3,z4,z5,z419]),(0,[z720,z0,z1,z3,z4,z5]),(0,[z32,z0,z3,z4,z5,z480]),(0,[z0,z173,z3,z4,z5,z73]),(0,[z32,z1,z3,z4,z248,z5]),(0,[z0,z1,z3,z4,z5,z721]),(0,[z199,z12,z1,z3,z4,z5])],[(0,[z0,z1,z722,z4,z5,z6]),(0,[z196,z107,z0,z4,z5,z6]),(0,[z723,z0,z1,z3,z4,z6]),(0,[z216,z1,z3,z5,z273,z6]),(0,[z1,z3,z4,z724,z5,z6]),(0,[z12,z0,z1,z601,z4,z5]),(0,[z32,z0,z1,z725,z4,z5])],[(0,[z0,z3,z4,z97,z183,z6]),(0,[z0,z1,z3,z4,z5,z726]),(0,[z0,z1,z3,z4,z5,z727]),(0,[z728,z0,z3,z4,z5,z6]),(0,[z0,z4,z5,z480,z48,z6]),(0,[z0,z3,z4,z5,z72,z729]),(0,[z32,z0,z1,z3,z4,z380])],[(0,[z0,z1,z730,z4,z5,z6]),(0,[z114,z1,z3,z4,z5,z115]),(0,[z86,z0,z1,z84,z4,z5]),(0,[z0,z1,z9,z4,z5,z371])],[(0,[z0,z731,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z732]),(0,[z733,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z111,z4,z60])],[(0,[z0,z1,z3,z4,z5,z734]),(0,[z13,z121,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z735,z6]),(0,[z0,z1,z3,z4,z5,z736]),(0,[z737,z0,z1,z3,z4,z5]),(0,[z0,z1,z468,z4,z5,z65]),(0,[z0,z738,z1,z3,z4,z5]),(0,[z281,z0,z3,z292,z5,z338]),(0,[z0,z3,z17,z739,z5,z6])],[(0,[z12,z378,z0,z3,z4,z5]),(0,[z0,z1,z3,z4,z333,z740])]],
   [[(0,[z741,z0,z1,z3,z4,z5]),(0,[z26,z313,z1,z3,z126,z6]),(0,[z329,z0,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z742,z5]),(0,[z743,z0,z1,z3,z4,z5]),(0,[z0,z305,z3,z4,z282,z5])],[(0,[z744,z0,z1,z3,z4,z5]),(0,[z281,z0,z3,z739,z5,z6])],[(0,[z0,z1,z3,z4,z745,z5])],[(0,[z0,z1,z4,z5,z746,z6]),(0,[z0,z1,z3,z4,z5,z747]),(0,[z62,z434,z1,z3,z4,z5])],[(0,[z67,z731,z3,z4,z5,z6]),(0,[z0,z1,z4,z748,z5,z6]),(0,[z749,z0,z1,z3,z4,z5]),(0,[z0,z1,z9,z83,z59,z5]),(0,[z0,z1,z3,z4,z5,z750]),(0,[z0,z1,z3,z10,z5,z751])],[(0,[z0,z1,z3,z752,z5,z6]),(0,[z615,z0,z1,z3,z4,z11]),(0,[z313,z0,z1,z5,z48,z6]),(0,[z0,z1,z3,z4,z5,z753]),(0,[z0,z1,z4,z5,z106,z754])],[(0,[z191,z1,z54,z9,z4,z5]),(0,[z0,z1,z3,z755,z5,z6]),(0,[z0,z147,z3,z4,z5,z73]),(0,[z0,z533,z3,z4,z5,z72]),(0,[z337,z376,z1,z3,z4,z5]),(0,[z32,z213,z0,z1,z3,z4]),(0,[z0,z1,z3,z4,z5,z740])],[(0,[z30,z462,z1,z4,z5,z6]),(0,[z216,z0,z1,z3,z5,z6]),(0,[z182,z0,z1,z3,z4,z141])],[(0,[z80,z0,z1,z9,z4,z5]),(0,[z136,z0,z1,z9,z4,z5]),(0,[z0,z1,z3,z4,z5,z756]),(0,[z30,z0,z1,z4,z473,z6]),(0,[z0,z16,z9,z3,z17,z5])],[(0,[z26,z196,z1,z4,z5,z6])],[(0,[z0,z3,z17,z694,z5,z6]),(0,[z1,z3,z4,z5,z757,z6])],[(0,[z114,z1,z3,z4,z5,z758]),(0,[z1,z3,z4,z248,z333,z6])],[(0,[z0,z1,z3,z4,z5,z759]),(0,[z0,z1,z3,z4,z5,z760]),(0,[z761,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z762])],[(0,[z32,z0,z1,z159,z4,z5])],[(0,[z276,z0,z1,z3,z4,z11]),(0,[z0,z1,z3,z4,z763,z5])],[(1,[z1,z3,z4,z764,z6]),(0,[z0,z1,z3,z765,z5,z6])]],
   [[(0,[z0,z1,z4,z5,z766,z6]),(0,[z767,z1,z3,z4,z5,z6]),(0,[z0,z768,z1,z3,z4,z5])],[(0,[z0,z1,z3,z769,z5,z6]),(0,[z337,z1,z3,z4,z248,z5]),(0,[z12,z0,z1,z4,z5,z284])],[(0,[z1,z3,z4,z248,z5,z6]),(0,[z0,z1,z3,z4,z5,z770]),(0,[z21,z1,z3,z5,z630,z6]),(0,[z30,z165,z0,z1,z23,z6]),(0,[z0,z1,z3,z4,z5,z771]),(0,[z0,z1,z295,z4,z5,z106]),(0,[z0,z1,z3,z4,z772,z6])],[(0,[z773,z0,z1,z3,z5,z6]),(0,[z0,z78,z159,z4,z5,z73]),(0,[z0,z1,z3,z4,z5,z774])],[(0,[z0,z1,z3,z4,z5,z754])],[(0,[z0,z1,z3,z4,z5,z775]),(0,[z0,z1,z776,z4,z5,z6]),(0,[z190,z415,z1,z3,z4,z5])],[(0,[z687,z0,z1,z9,z4,z5]),(0,[z0,z1,z4,z5,z777,z6]),(0,[z0,z1,z3,z778,z5,z6])],[(0,[z0,z1,z3,z4,z5,z779]),(0,[z77,z0,z3,z4,z472,z6]),(0,[z191,z217,z54,z4,z5,z6]),(0,[z77,z0,z3,z4,z473,z6]),(0,[z0,z78,z3,z4,z5,z729]),(0,[z199,z1,z9,z3,z4,z5])],[(0,[z0,z1,z3,z4,z780,z6]),(0,[z27,z1,z3,z4,z34,z11]),(1,[z213,z122,z0,z1,z6]),(0,[z781,z0,z1,z3,z4,z5])],[(0,[z313,z0,z1,z3,z11,z5]),(0,[z0,z1,z9,z451,z4,z5]),(0,[z32,z0,z1,z782,z4,z5])],[(0,[z0,z1,z3,z4,z5,z783]),(0,[z0,z1,z3,z4,z5,z784]),(0,[z122,z0,z1,z516,z5,z6]),(0,[z213,z378,z0,z3,z4,z6]),(0,[z0,z785,z3,z4,z11,z5])],[(0,[z0,z1,z3,z4,z5,z786])],[(0,[z77,z0,z9,z3,z4,z130]),(0,[z213,z122,z0,z1,z4,z6]),(0,[z411,z1,z3,z4,z5,z357])],[(0,[z0,z1,z680,z3,z4,z11]),(0,[z107,z0,z3,z4,z11,z5])],[(0,[z0,z1,z4,z5,z106,z94]),(0,[z0,z1,z3,z4,z5,z787]),(0,[z0,z1,z3,z4,z5,z788]),(0,[z0,z1,z4,z5,z754,z6]),(0,[z0,z1,z3,z4,z11,z449]),(0,[z82,z0,z1,z3,z535,z204])],[(0,[z0,z1,z3,z5,z789,z6]),(0,[z82,z12,z0,z1,z3,z204]),(0,[z0,z1,z3,z4,z5,z790])]],
   [[(0,[z0,z1,z791,z4,z5,z6]),(0,[z272,z1,z3,z4,z5,z285]),(0,[z0,z1,z3,z4,z792,z5]),(0,[z0,z1,z9,z4,z442,z5]),(0,[z0,z1,z3,z4,z5,z793])],[(0,[z620,z53,z3,z4,z5,z6]),(0,[z32,z0,z217,z3,z4,z5]),(0,[z0,z1,z3,z4,z11,z438]),(0,[z0,z1,z4,z794,z5,z6])],[(0,[z313,z240,z0,z1,z3,z5]),(0,[z0,z1,z3,z4,z5,z795]),(0,[z32,z0,z1,z3,z4,z625]),(0,[z32,z0,z3,z4,z321,z5])],[(0,[z796,z0,z1,z3,z4,z5]),(0,[z30,z0,z1,z9,z4,z23]),(0,[z0,z1,z797,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z798]),(0,[z0,z1,z3,z4,z5,z799]),(0,[z0,z800,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z11,z274])],[(0,[z0,z801,z3,z4,z5,z6]),(0,[z802,z1,z3,z4,z5,z6]),(0,[z803,z1,z3,z4,z5,z6])],[(0,[z0,z186,z3,z4,z5,z20]),(0,[z0,z1,z3,z4,z5,z804])],[(0,[z21,z1,z3,z805,z5,z6]),(0,[z313,z107,z0,z3,z5,z6]),(0,[z0,z9,z3,z4,z5,z480]),(0,[z324,z0,z1,z3,z4,z11]),(0,[z806,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z807]),(0,[z808,z0,z1,z3,z4,z5])],[(0,[z1,z3,z4,z34,z764,z6]),(0,[z293,z0,z1,z9,z4,z5]),(0,[z122,z0,z1,z424,z5,z6])],[],[(0,[z0,z1,z3,z4,z11,z5]),(0,[z0,z1,z4,z809,z5,z48]),(0,[z272,z1,z468,z4,z5,z285]),(0,[z77,z192,z0,z3,z4,z130]),(0,[z1,z3,z4,z11,z5,z357]),(0,[z165,z0,z1,z111,z3,z6])],[],[(0,[z0,z1,z3,z4,z5,z810]),(0,[z0,z1,z3,z4,z5,z811]),(0,[z0,z3,z4,z812,z5,z6]),(0,[z0,z1,z3,z4,z5,z94]),(0,[z281,z0,z9,z3,z292,z5])],[(0,[z13,z3,z4,z556,z5,z6]),(0,[z151,z167,z1,z55,z4,z5]),(0,[z0,z1,z813,z3,z4,z5]),(0,[z0,z1,z814,z3,z4,z5]),(0,[z224,z0,z611,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z815]),(0,[z0,z1,z3,z816,z4,z5])]],
   [[(0,[z0,z1,z9,z159,z4,z5]),(0,[z82,z486,z0,z1,z3,z6])],[(0,[z0,z1,z3,z4,z5,z817]),(0,[z407,z0,z3,z4,z5,z390])],[(0,[z818,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z5,z125,z6]),(0,[z1,z3,z4,z819,z5,z6]),(0,[z0,z1,z820,z4,z5,z6]),(1,[z0,z1,z821,z5,z6])],[(0,[z822,z0,z1,z4,z5,z6]),(0,[z823,z0,z1,z3,z4,z5])],[(0,[z177,z0,z1,z3,z4,z345]),(0,[z12,z170,z1,z3,z4,z5])],[(0,[z32,z0,z1,z468,z4,z5])],[(0,[z118,z1,z3,z148,z5,z6]),(0,[z0,z1,z468,z4,z11,z5])],[(0,[z0,z1,z9,z4,z5,z541]),(0,[z378,z0,z9,z3,z4,z5]),(0,[z30,z0,z1,z84,z4,z5])],[(0,[z1,z3,z4,z5,z824,z6]),(0,[z375,z0,z1,z5,z125,z6])],[(0,[z825,z0,z1,z3,z4,z5]),(0,[z0,z1,z83,z59,z5,z44])],[(0,[z166,z731,z3,z4,z5,z6]),(0,[z0,z1,z9,z4,z5,z48]),(0,[z91,z0,z1,z159,z4,z5]),(0,[z337,z0,z3,z4,z321,z5])],[(0,[z0,z1,z4,z5,z826,z6]),(0,[z376,z1,z3,z4,z11,z5])],[(0,[z26,z1,z3,z4,z604,z6]),(0,[z827,z0,z1,z3,z4,z5]),(0,[z0,z217,z3,z4,z5,z211]),(0,[z1,z54,z4,z5,z56,z6]),(0,[z0,z1,z159,z4,z5,z115]),(0,[z462,z1,z9,z4,z5,z6])],[],[(0,[z828,z0,z1,z3,z4,z5]),(0,[z375,z1,z4,z5,z273,z6]),(0,[z0,z147,z1,z9,z4,z5]),(0,[z0,z1,z3,z10,z470,z5])],[(0,[z0,z3,z4,z5,z829,z6]),(0,[z0,z1,z3,z4,z830,z5]),(0,[z0,z1,z3,z4,z5,z831]),(0,[z0,z1,z3,z4,z832,z5]),(0,[z170,z3,z4,z5,z7,z6])]],
   [[(0,[z1,z247,z3,z4,z5,z37]),(0,[z507,z0,z4,z60,z5,z6]),(0,[z507,z0,z3,z4,z11,z5])],[(0,[z0,z1,z4,z5,z89,z94]),(0,[z0,z1,z833,z4,z5,z6])],[(0,[z1,z3,z834,z4,z5,z6])],[(0,[z196,z0,z1,z4,z5,z6]),(0,[z0,z3,z4,z835,z5,z6]),(0,[z227,z281,z0,z3,z5,z6]),(0,[z12,z0,z1,z684,z4,z5])],[(0,[z32,z0,z1,z4,z5,z492])],[(0,[z0,z836,z3,z4,z5,z6]),(0,[z375,z0,z1,z4,z5,z364])],[(0,[z0,z1,z3,z837,z4,z5]),(0,[z12,z0,z1,z593,z4,z5]),(0,[z66,z0,z838,z4,z5,z6]),(0,[z0,z1,z839,z4,z5,z6])],[],[(0,[z840,z0,z1,z4,z5,z6]),(0,[z0,z1,z841,z4,z5,z6]),(0,[z842,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z38,z4,z5]),(0,[z0,z843,z3,z4,z5,z6]),(0,[z251,z367,z1,z3,z4,z5])],[(0,[z0,z1,z4,z5,z492,z211]),(0,[z191,z1,z4,z5,z384,z6]),(0,[z1,z3,z4,z764,z126,z6]),(0,[z0,z16,z3,z17,z5,z6]),(0,[z0,z1,z3,z11,z5,z125]),(0,[z844,z1,z3,z4,z5,z6])],[(0,[z107,z0,z3,z5,z245,z6])],[(0,[z845,z0,z1,z3,z4,z5]),(0,[z30,z507,z0,z4,z5,z6])],[(0,[z51,z0,z3,z4,z5,z297])],[(0,[z0,z1,z3,z4,z5,z846]),(0,[z1,z54,z722,z4,z5,z6]),(0,[z1,z3,z4,z5,z115,z758]),(0,[z32,z77,z0,z3,z4,z130]),(0,[z0,z3,z4,z11,z5,z7])],[(0,[z0,z1,z3,z4,z11,z445])],[(0,[z151,z0,z1,z84,z4,z5]),(0,[z0,z1,z847,z3,z4,z5])]],
   [[(0,[z0,z1,z3,z4,z5,z848]),(0,[z12,z0,z16,z3,z17,z5]),(0,[z0,z78,z1,z159,z4,z5]),(0,[z0,z1,z3,z632,z5,z25]),(0,[z0,z9,z3,z4,z321,z5])],[(0,[z151,z0,z1,z9,z4,z5]),(0,[z0,z849,z3,z4,z5,z6]),(0,[z191,z1,z54,z4,z5,z20]),(0,[z1,z4,z5,z273,z43,z6])],[(0,[z0,z1,z3,z805,z5,z6]),(0,[z1,z3,z4,z5,z850,z6]),(0,[z77,z12,z0,z3,z4,z130]),(0,[z32,z1,z3,z4,z5,z273]),(0,[z507,z0,z3,z5,z163,z6]),(0,[z12,z0,z1,z518,z4,z5])],[(0,[z0,z851,z3,z4,z5,z6]),(0,[z313,z0,z3,z5,z480,z6]),(0,[z0,z3,z4,z5,z852,z6]),(0,[z0,z16,z3,z739,z5,z6]),(0,[z0,z1,z3,z4,z5,z853])],[(0,[z151,z61,z1,z9,z4,z5]),(0,[z12,z0,z1,z314,z4,z5])],[(0,[z854,z0,z1,z4,z5,z6]),(0,[z66,z0,z4,z275,z5,z6]),(0,[z32,z0,z1,z3,z5,z163]),(0,[z0,z1,z111,z3,z4,z141])],[(0,[z0,z1,z855,z4,z5,z6]),(0,[z0,z1,z3,z5,z856,z6]),(0,[z213,z122,z0,z1,z3,z6]),(0,[z213,z0,z1,z3,z4,z6]),(0,[z0,z857,z3,z4,z5,z6])],[(0,[z0,z1,z9,z157,z4,z5]),(0,[z177,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z5,z245,z6]),(0,[z1,z9,z3,z4,z248,z5])],[(0,[z858,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z859,z6]),(0,[z860,z0,z1,z3,z4,z5]),(0,[z240,z0,z1,z4,z5,z48]),(0,[z0,z1,z3,z4,z5,z861])],[(0,[z191,z0,z1,z9,z4,z5]),(0,[z0,z1,z838,z4,z5,z6]),(0,[z862,z0,z1,z3,z4,z5])],[(0,[z0,z1,z468,z4,z5,z25]),(1,[z0,z3,z739,z5,z6])],[(0,[z0,z1,z3,z4,z863,z6]),(0,[z0,z1,z3,z4,z864,z5]),(0,[z0,z1,z865,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z271]),(0,[z32,z0,z1,z833,z4,z5])],[(0,[z0,z1,z3,z4,z5,z866]),(0,[z0,z1,z3,z4,z5,z867])],[(0,[z67,z3,z4,z5,z454,z6]),(0,[z0,z1,z868,z4,z5,z6]),(0,[z0,z869,z3,z4,z5,z6])]],
   [[(0,[z114,z381,z1,z3,z4,z5]),(0,[z30,z12,z0,z1,z4,z23])],[(0,[z870,z0,z1,z3,z5,z6]),(0,[z462,z0,z1,z9,z4,z5])],[(0,[z0,z1,z871,z4,z5,z6]),(0,[z0,z1,z9,z258,z4,z5])],[(0,[z191,z1,z4,z5,z448,z6]),(0,[z872,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z873]),(0,[z0,z1,z3,z4,z874,z6]),(0,[z0,z1,z3,z4,z5,z875]),(0,[z0,z1,z3,z4,z5,z876]),(0,[z12,z1,z3,z4,z5,z357]),(0,[z32,z0,z3,z4,z5,z297])],[(0,[z0,z1,z877,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z137]),(0,[z91,z0,z255,z3,z4,z5])],[(0,[z0,z1,z3,z878,z4,z6]),(0,[z0,z1,z3,z4,z879,z6]),(0,[z880,z0,z1,z3,z4,z5]),(0,[z0,z881,z3,z4,z5,z6])],[(0,[z32,z0,z1,z3,z5,z245]),(0,[z0,z1,z9,z4,z5,z492]),(0,[z32,z0,z1,z3,z4,z11]),(0,[z0,z1,z4,z5,z882,z6])],[(0,[z82,z0,z1,z3,z772,z6])],[(0,[z66,z0,z36,z9,z4,z5]),(0,[z462,z36,z1,z9,z4,z5]),(0,[z0,z3,z4,z5,z297,z6])],[(0,[z0,z1,z3,z4,z5,z883]),(0,[z1,z3,z4,z884,z5,z6])],[(0,[z0,z1,z3,z4,z5,z885])],[(0,[z3,z4,z5,z357,z7,z6]),(0,[z0,z1,z9,z225,z4,z5])],[(0,[z0,z1,z3,z4,z5,z886]),(0,[z0,z1,z3,z4,z5,z887]),(0,[z397,z1,z3,z4,z408,z5])],[(0,[z1,z722,z55,z4,z5,z6]),(0,[z32,z27,z1,z3,z4,z34]),(0,[z66,z0,z168,z4,z11,z5]),(1,[z0,z3,z4,z5,z729]),(0,[z0,z1,z3,z4,z11,z209]),(0,[z0,z1,z3,z4,z888,z5])],[(0,[z0,z1,z3,z4,z889,z5]),(0,[z890,z0,z1,z3,z4,z5]),(0,[z411,z0,z3,z4,z5,z7]),(1,[z0,z1,z3,z5,z751]),(0,[z0,z1,z3,z4,z891,z11])]],
   [[(0,[z313,z0,z1,z3,z5,z6]),(0,[z192,z0,z1,z3,z5,z125]),(0,[z0,z3,z4,z5,z297,z535])],[(0,[z0,z1,z3,z4,z5,z892]),(0,[z0,z785,z3,z4,z5,z6]),(0,[z893,z1,z3,z4,z5,z6]),(0,[z0,z894,z3,z4,z5,z6]),(0,[z0,z3,z895,z4,z5,z6])],[(0,[z156,z0,z1,z9,z4,z5]),(0,[z61,z1,z3,z4,z5,z115]),(0,[z82,z329,z0,z3,z204,z6])],[(0,[z896,z196,z0,z1,z4,z5]),(0,[z0,z1,z897,z3,z4,z5]),(0,[z82,z0,z1,z3,z11,z204])],[(0,[z12,z0,z3,z4,z5,z7]),(0,[z181,z1,z3,z389,z4,z5]),(0,[z329,z3,z4,z5,z246,z6])],[(0,[z0,z1,z3,z4,z898,z5]),(0,[z0,z1,z899,z3,z4,z5]),(0,[z0,z1,z3,z4,z900,z6])],[(0,[z66,z0,z1,z4,z135,z5]),(0,[z32,z165,z0,z1,z3,z5])],[(0,[z1,z54,z4,z268,z5,z6]),(0,[z1,z3,z901,z4,z5,z6]),(1,[z30,z165,z0,z1,z6])],[(0,[z902,z1,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z5,z163])],[(0,[z0,z1,z3,z4,z5,z372]),(0,[z32,z151,z1,z55,z4,z5])],[(0,[z66,z0,z9,z459,z4,z5])],[(0,[z66,z0,z53,z9,z4,z5]),(0,[z26,z196,z1,z4,z126,z6]),(0,[z114,z0,z1,z468,z4,z5])],[(0,[z12,z166,z67,z3,z4,z5]),(0,[z1,z3,z4,z5,z758,z6]),(0,[z0,z3,z4,z321,z333,z6])],[(0,[z0,z3,z4,z5,z903,z6]),(0,[z0,z1,z3,z4,z904,z5]),(0,[z254,z0,z1,z9,z4,z5]),(0,[z486,z199,z1,z4,z5,z6])],[(0,[z0,z1,z9,z465,z4,z5]),(0,[z0,z1,z3,z4,z905,z5]),(0,[z0,z906,z3,z4,z5,z6]),(0,[z350,z1,z3,z4,z5,z285]),(0,[z12,z1,z247,z3,z4,z5])],[(0,[z151,z0,z1,z4,z345,z5])]],
   [[(0,[z0,z1,z3,z4,z5,z907]),(0,[z32,z0,z1,z4,z5,z43]),(0,[z1,z3,z4,z908,z5,z6]),(0,[z0,z1,z3,z5,z163,z6])],[(0,[z0,z1,z909,z4,z5,z6]),(0,[z0,z3,z4,z5,z910,z6])],[(0,[z0,z1,z9,z4,z5,z655]),(0,[z21,z1,z3,z69,z5,z6]),(0,[z911,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z364])],[(0,[z26,z1,z3,z4,z126,z6]),(0,[z0,z3,z4,z321,z5,z6]),(0,[z402,z0,z1,z3,z24,z5])],[(0,[z32,z107,z0,z3,z4,z5]),(0,[z66,z0,z533,z9,z4,z5])],[(0,[z0,z1,z912,z4,z5,z6])],[(0,[z77,z66,z0,z9,z4,z5]),(0,[z0,z913,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z359]),(0,[z192,z439,z1,z3,z4,z5])],[(0,[z13,z53,z3,z4,z11,z5]),(0,[z0,z1,z3,z914,z4,z5]),(0,[z1,z3,z4,z805,z5,z6]),(0,[z0,z1,z3,z4,z915,z6]),(0,[z1,z3,z5,z273,z125,z6]),(0,[z30,z165,z0,z1,z5,z6]),(0,[z165,z0,z3,z5,z7,z6]),(0,[z51,z329,z0,z3,z4,z5])],[(0,[z0,z1,z3,z916,z4,z5]),(0,[z540,z67,z3,z4,z5,z6]),(0,[z917,z0,z1,z3,z4,z5]),(0,[z375,z0,z1,z4,z5,z6]),(0,[z0,z1,z159,z4,z5,z65])],[(0,[z0,z1,z3,z5,z918,z6])],[(0,[z0,z1,z4,z5,z919,z6]),(0,[z0,z1,z3,z4,z920,z5])],[(0,[z151,z1,z19,z4,z5,z6]),(0,[z1,z3,z4,z5,z758,z285]),(0,[z0,z1,z3,z4,z5,z921]),(0,[z0,z1,z83,z59,z11,z5]),(0,[z51,z0,z1,z4,z5,z284])],[(0,[z0,z1,z3,z4,z5,z152]),(0,[z0,z1,z718,z4,z5,z6])],[],[(0,[z0,z1,z3,z4,z5,z922]),(0,[z0,z1,z3,z4,z5,z923]),(0,[z12,z439,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z206]),(0,[z122,z376,z1,z40,z5,z6]),(0,[z0,z1,z9,z4,z5,z754])],[(0,[z12,z375,z0,z1,z4,z5]),(0,[z82,z0,z1,z3,z696,z6]),(0,[z32,z0,z1,z111,z4,z60])]],
   [[(0,[z196,z1,z4,z34,z5,z6]),(0,[z507,z170,z3,z4,z5,z6])],[(0,[z12,z0,z1,z4,z5,z89]),(0,[z32,z378,z0,z3,z4,z5]),(0,[z0,z1,z3,z4,z39,z333])],[(0,[z924,z0,z1,z3,z4,z5]),(0,[z0,z9,z3,z4,z5,z297]),(0,[z0,z1,z3,z4,z891,z5])],[(0,[z26,z1,z3,z4,z11,z126]),(0,[z0,z1,z4,z11,z5,z48]),(0,[z925,z0,z1,z3,z4,z5]),(0,[z376,z3,z4,z321,z5,z6]),(0,[z0,z1,z3,z4,z926,z5])],[(0,[z0,z1,z3,z4,z927,z6]),(0,[z1,z3,z4,z5,z928,z6]),(0,[z0,z1,z3,z5,z772,z6])],[(0,[z281,z66,z0,z9,z4,z5]),(0,[z82,z51,z0,z1,z3,z204])],[(0,[z0,z1,z4,z5,z89,z6]),(0,[z122,z0,z1,z9,z40,z5]),(0,[z0,z1,z3,z4,z929,z5])],[(0,[z166,z692,z3,z4,z5,z6]),(0,[z507,z0,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z930,z6]),(0,[z1,z3,z4,z5,z931,z6])],[(0,[z932,z0,z1,z3,z4,z6]),(0,[z0,z217,z3,z4,z5,z20]),(0,[z0,z933,z3,z4,z5,z6])],[(0,[z108,z0,z1,z3,z5,z65])],[(0,[z329,z0,z3,z4,z5,z6]),(0,[z199,z1,z3,z133,z5,z6]),(0,[z0,z1,z934,z3,z4,z5])],[(0,[z151,z1,z100,z4,z5,z6]),(0,[z0,z1,z9,z468,z4,z5])],[(0,[z191,z0,z1,z84,z4,z5])],[(0,[z151,z1,z55,z4,z11,z5]),(0,[z216,z439,z1,z3,z5,z6]),(0,[z30,z170,z1,z4,z23,z6]),(0,[z1,z3,z4,z5,z935,z6])],[(0,[z0,z936,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z937]),(0,[z938,z1,z3,z4,z5,z6]),(0,[z216,z375,z0,z1,z5,z6])],[(0,[z66,z0,z465,z4,z5,z6]),(0,[z0,z3,z739,z292,z5,z6]),(0,[z0,z3,z17,z5,z456,z6]),(0,[z32,z329,z0,z3,z4,z5]),(0,[z939,z1,z3,z4,z11,z5])]],
   [[(0,[z82,z0,z1,z3,z204,z6])],[(0,[z0,z1,z940,z4,z5,z6]),(0,[z1,z941,z3,z4,z5,z6]),(0,[z122,z0,z1,z696,z5,z6]),(0,[z170,z1,z3,z4,z11,z5]),(0,[z329,z0,z3,z4,z5,z535])],[(0,[z942,z0,z1,z3,z4,z5]),(1,[z1,z3,z4,z5,z758]),(0,[z337,z0,z1,z3,z4,z5]),(0,[z30,z0,z1,z516,z4,z6]),(0,[z669,z0,z1,z3,z4,z11]),(0,[z0,z1,z3,z5,z65,z751]),(0,[z32,z0,z1,z839,z4,z5])],[(0,[z0,z1,z9,z519,z4,z5]),(0,[z1,z943,z3,z4,z5,z6]),(0,[z165,z0,z1,z9,z3,z5]),(0,[z32,z0,z1,z4,z5,z284])],[(0,[z540,z0,z1,z9,z4,z5]),(0,[z0,z1,z4,z5,z364,z43]),(0,[z122,z337,z0,z1,z40,z5]),(0,[z30,z0,z1,z4,z23,z6]),(0,[z507,z0,z3,z4,z5,z171]),(0,[z0,z1,z944,z3,z4,z5])],[(0,[z0,z1,z3,z4,z333,z945])],[(0,[z66,z0,z67,z9,z4,z5]),(0,[z946,z0,z3,z4,z5,z6]),(0,[z0,z1,z947,z4,z5,z6]),(0,[z367,z1,z3,z4,z5,z285]),(0,[z281,z12,z0,z3,z292,z5]),(0,[z122,z1,z248,z40,z5,z6])],[(0,[z948,z0,z1,z3,z5,z6]),(0,[z949,z0,z3,z4,z5,z6]),(0,[z950,z0,z3,z4,z5,z6]),(0,[z0,z186,z3,z4,z11,z5]),(0,[z0,z1,z9,z4,z5,z56]),(0,[z0,z1,z9,z4,z5,z94]),(0,[z0,z1,z951,z3,z4,z5])],[(1,[z0,z1,z952,z4,z5]),(0,[z0,z1,z953,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z954]),(0,[z0,z1,z3,z4,z5,z955])],[(0,[z956,z0,z1,z3,z4,z5]),(0,[z337,z378,z0,z3,z4,z5]),(0,[z486,z0,z1,z9,z4,z5])],[],[(0,[z957,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z958]),(0,[z122,z0,z1,z39,z40,z5])],[(0,[z0,z1,z952,z4,z5,z419]),(0,[z0,z3,z4,z959,z5,z6]),(0,[z0,z1,z960,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z945]),(0,[z507,z3,z4,z5,z357,z6]),(0,[z0,z1,z961,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z962]),(0,[z1,z3,z4,z34,z591,z6]),(0,[z462,z1,z3,z4,z5,z37]),(0,[z963,z0,z1,z3,z4,z5])],[(0,[z1,z3,z722,z4,z5,z6]),(0,[z1,z3,z4,z5,z273,z364])],[(0,[z0,z1,z3,z4,z964,z5]),(0,[z698,z1,z3,z4,z5,z285]),(0,[z965,z1,z3,z4,z5,z6]),(0,[z82,z0,z1,z3,z409,z6])]],
   [[(0,[z0,z3,z4,z5,z480,z6]),(0,[z30,z0,z217,z4,z5,z6]),(0,[z3,z4,z5,z246,z297,z6])],[(0,[z0,z1,z3,z4,z5,z966]),(0,[z32,z0,z1,z3,z4,z534]),(0,[z967,z0,z1,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z273]),(0,[z0,z1,z4,z968,z5,z43]),(0,[z0,z1,z4,z5,z535,z284])],[(0,[z26,z1,z3,z4,z764,z6])],[],[(0,[z0,z1,z3,z4,z5,z969]),(0,[z26,z1,z3,z4,z279,z6]),(0,[z970,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z971,z6])],[(0,[z972,z1,z3,z4,z5,z6]),(0,[z51,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z973])],[(0,[z107,z0,z3,z4,z5,z6]),(0,[z0,z36,z1,z4,z135,z5]),(0,[z213,z0,z1,z59,z4,z6])],[(0,[z974,z0,z1,z3,z5,z6]),(0,[z0,z1,z4,z5,z43,z787]),(0,[z0,z3,z4,z5,z975,z6]),(0,[z0,z237,z1,z9,z4,z5])],[(0,[z0,z1,z3,z5,z976,z6]),(0,[z977,z0,z1,z3,z4,z5])],[(0,[z0,z1,z978,z4,z5,z6]),(0,[z0,z1,z3,z979,z5,z6]),(0,[z0,z1,z3,z980,z4,z5]),(0,[z12,z196,z0,z1,z4,z5]),(0,[z0,z1,z3,z4,z5,z981])],[(0,[z982,z0,z1,z3,z4,z6]),(0,[z1,z247,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z983]),(0,[z12,z0,z1,z3,z5,z125])],[(0,[z0,z1,z9,z484,z4,z5]),(0,[z0,z3,z4,z5,z984,z6])],[(0,[z434,z1,z3,z4,z5,z285]),(0,[z165,z507,z0,z3,z5,z6]),(0,[z486,z0,z1,z133,z5,z6])],[(0,[z1,z3,z4,z5,z985,z6]),(0,[z0,z1,z3,z4,z333,z6])],[(0,[z986,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z987])]],
   [[(0,[z988,z0,z3,z4,z5,z6]),(0,[z0,z1,z4,z11,z5,z492]),(0,[z281,z0,z3,z665,z5,z6]),(0,[z0,z1,z3,z4,z5,z989]),(0,[z0,z1,z159,z4,z11,z5])],[],[(0,[z990,z0,z1,z3,z4,z5]),(0,[z151,z1,z9,z389,z4,z5]),(0,[z0,z1,z3,z4,z5,z991]),(0,[z240,z0,z3,z4,z5,z480]),(0,[z0,z1,z59,z821,z5,z6])],[],[(0,[z992,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z993])],[(0,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z994]),(0,[z0,z1,z3,z4,z995,z5])],[(0,[z32,z170,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z996])],[(0,[z586,z0,z1,z9,z4,z5]),(0,[z0,z1,z997,z4,z5,z6]),(0,[z0,z1,z4,z998,z5,z6]),(0,[z213,z122,z0,z1,z40,z6]),(0,[z631,z0,z1,z9,z4,z5])],[(0,[z1,z3,z4,z5,z357,z6]),(0,[z0,z1,z3,z4,z5,z999]),(0,[z281,z0,z365,z3,z5,z6]),(0,[z12,z0,z1,z654,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1000])],[(0,[z0,z1,z3,z1001,z5,z6]),(0,[z0,z1,z3,z4,z5,z1002]),(0,[z0,z1,z3,z4,z5,z1003])],[(0,[z0,z1,z3,z4,z5,z1004]),(0,[z0,z1,z3,z4,z401,z11]),(0,[z1005,z0,z1,z3,z4,z5])],[(0,[z191,z0,z1,z4,z345,z5]),(0,[z0,z1,z3,z4,z5,z1006]),(0,[z0,z1,z3,z4,z5,z1007]),(0,[z0,z1,z3,z4,z5,z535]),(0,[z0,z1,z3,z4,z5,z1008]),(0,[z41,z0,z1,z3,z5,z751])],[(0,[z32,z0,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z5,z245])],[(0,[z0,z1,z1009,z4,z5,z6]),(0,[z1,z3,z4,z34,z200,z6]),(0,[z0,z1,z1010,z4,z5,z6]),(0,[z0,z78,z3,z459,z4,z5]),(0,[z376,z1,z3,z4,z333,z6]),(0,[z0,z1,z4,z5,z754,z113]),(0,[z0,z1,z782,z4,z5,z6]),(0,[z1,z3,z4,z5,z1011,z6])],[(0,[z1,z3,z69,z622,z5,z6])]],
   [[(0,[z0,z1,z468,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1012]),(0,[z1,z3,z4,z5,z246,z6]),(0,[z0,z1,z468,z4,z5,z73]),(0,[z0,z1,z3,z4,z5,z1013])],[(0,[z0,z1,z3,z193,z4,z5])],[(0,[z191,z1,z54,z4,z11,z5]),(0,[z86,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z171])],[(0,[z0,z1,z3,z4,z5,z1014]),(0,[z0,z1,z1015,z4,z5,z6]),(0,[z122,z0,z1,z40,z11,z5]),(0,[z122,z12,z0,z1,z40,z5]),(0,[z0,z1,z3,z4,z1016,z5])],[(0,[z0,z1,z3,z4,z5,z1017]),(0,[z1,z3,z69,z5,z629,z6]),(0,[z0,z1,z9,z4,z5,z520])],[(0,[z13,z53,z3,z4,z5,z372]),(0,[z0,z692,z1,z9,z4,z5]),(0,[z376,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z1018,z23,z6]),(0,[z30,z411,z0,z1,z4,z23])],[(0,[z12,z13,z53,z3,z4,z5]),(0,[z1019,z0,z1,z3,z4,z5]),(0,[z0,z1020,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z539,z48]),(0,[z0,z1,z3,z4,z11,z514]),(0,[z0,z1,z3,z4,z5,z1021]),(0,[z0,z1,z3,z10,z5,z25])],[(0,[z0,z1,z3,z4,z5,z1022]),(0,[z1023,z1,z3,z4,z5,z6]),(0,[z1024,z0,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z246,z535])],[(0,[z167,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1025])],[(0,[z0,z1,z3,z4,z1026,z5]),(0,[z0,z1,z4,z5,z1027,z6])],[(0,[z0,z1,z9,z4,z5,z205]),(0,[z0,z1,z3,z150,z5,z25])],[(0,[z247,z68,z3,z4,z5,z6]),(0,[z1028,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z1029,z4,z5]),(0,[z1030,z0,z1,z3,z4,z5]),(0,[z0,z1,z9,z4,z648,z5]),(0,[z1031,z0,z1,z3,z4,z5]),(0,[z378,z0,z3,z4,z39,z5]),(0,[z0,z3,z4,z1032,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1033]),(0,[z1034,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z10,z5,z288])],[(0,[z13,z53,z3,z4,z5,z6]),(0,[z216,z0,z1,z5,z43,z6]),(0,[z0,z1,z3,z1035,z5,z6])],[(0,[z1036,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z1037,z5]),(0,[z0,z489,z3,z4,z5,z73]),(0,[z1,z3,z1038,z4,z5,z6]),(0,[z165,z12,z0,z1,z3,z5])],[(0,[z0,z1,z1039,z4,z5,z6]),(0,[z12,z0,z1,z9,z4,z5])],[(0,[z107,z0,z9,z3,z4,z5]),(0,[z1040,z0,z1,z4,z5,z6]),(0,[z32,z0,z16,z3,z17,z5]),(0,[z0,z1,z83,z59,z5,z6]),(0,[z82,z0,z1,z356,z3,z6]),(0,[z0,z1,z84,z3,z4,z5]),(0,[z411,z507,z0,z3,z4,z5])],[],[(0,[z1041,z0,z1,z3,z4,z5]),(0,[z170,z1,z4,z60,z5,z6])],[(0,[z377,z0,z3,z4,z5,z72])],[(1,[z1,z722,z4,z5,z6]),(0,[z1042,z0,z1,z3,z4,z5]),(0,[z12,z462,z1,z3,z4,z5]),(0,[z0,z1,z9,z4,z5,z43]),(0,[z0,z1,z159,z4,z5,z25]),(0,[z12,z0,z1,z4,z5,z106]),(0,[z486,z12,z0,z1,z4,z5])],[(0,[z1,z502,z54,z4,z5,z6]),(0,[z151,z1,z722,z4,z5,z6]),(0,[z615,z118,z1,z3,z5,z6])],[(0,[z1,z3,z4,z34,z46,z6]),(0,[z82,z1,z3,z246,z204,z6]),(0,[z32,z486,z0,z1,z4,z5])],[(1,[z731,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1043]),(0,[z272,z1,z3,z389,z4,z5]),(0,[z281,z0,z3,z292,z11,z5]),(0,[z30,z0,z1,z3,z4,z345])],[(0,[z0,z1,z3,z4,z5,z1044]),(0,[z0,z702,z3,z4,z5,z73])],[(0,[z0,z1,z9,z506,z4,z5])],[(0,[z0,z1045,z3,z4,z5,z6]),(0,[z240,z0,z1,z3,z5,z245]),(0,[z1046,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z135,z5]),(0,[z82,z329,z0,z3,z5,z6])],[(0,[z66,z0,z116,z168,z4,z5]),(0,[z0,z1,z83,z59,z5,z206]),(0,[z199,z1,z4,z5,z284,z6])],[(0,[z0,z1,z3,z4,z141,z5]),(0,[z30,z0,z1,z4,z11,z23])]],
   [[(0,[z0,z1,z9,z3,z4,z5]),(0,[z30,z0,z1,z4,z409,z6]),(0,[z1047,z213,z0,z1,z3,z4])],[(0,[z1,z3,z4,z5,z273,z6]),(0,[z191,z1,z722,z4,z5,z6]),(0,[z1048,z0,z1,z3,z4,z5]),(0,[z27,z1,z9,z3,z4,z34])],[(0,[z1049,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z1050,z4,z5]),(0,[z12,z0,z1,z4,z5,z549]),(0,[z0,z1,z295,z4,z221,z5])],[(0,[z0,z1,z3,z5,z1051,z6]),(0,[z0,z1,z3,z4,z5,z1052]),(0,[z0,z1,z3,z1053,z5,z6]),(0,[z1054,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z1055,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1056]),(0,[z12,z0,z1,z3,z4,z333])],[(0,[z151,z559,z1,z4,z5,z6]),(0,[z114,z415,z1,z3,z4,z5]),(0,[z0,z36,z1,z116,z4,z5]),(0,[z1057,z0,z1,z3,z4,z5])],[(0,[z0,z1058,z3,z4,z5,z6]),(0,[z0,z1,z1059,z4,z5,z6]),(0,[z939,z1,z3,z4,z5,z6]),(0,[z122,z0,z321,z40,z5,z6]),(0,[z1060,z0,z3,z4,z5,z6]),(0,[z30,z0,z4,z7,z23,z6]),(0,[z170,z1,z3,z5,z163,z6]),(0,[z32,z1,z3,z4,z5,z357])],[(0,[z66,z0,z1,z116,z4,z5]),(0,[z66,z0,z9,z168,z4,z5]),(0,[z12,z66,z0,z168,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1061]),(0,[z1062,z1,z3,z4,z11,z5])],[(0,[z0,z1,z3,z4,z5,z1063])],[(0,[z313,z1,z3,z34,z5,z6])],[(1,[z1,z3,z805,z5,z6]),(0,[z0,z1,z3,z4,z5,z1064]),(0,[z486,z0,z1,z31,z4,z6])],[(0,[z0,z1,z1065,z4,z5,z6]),(0,[z118,z1,z3,z148,z5,z194]),(0,[z118,z12,z1,z3,z148,z5])],[(0,[z0,z1,z3,z4,z5,z1066]),(0,[z0,z1,z3,z1067,z5,z6]),(0,[z82,z0,z3,z297,z204,z6]),(0,[z41,z0,z1,z3,z5,z65])],[(0,[z1068,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z1069,z4,z5]),(0,[z82,z486,z0,z1,z204,z6]),(0,[z1070,z1,z3,z4,z5,z6]),(0,[z523,z0,z1,z84,z4,z5])],[]],
   [[(0,[z26,z1,z3,z4,z472,z6]),(0,[z1071,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1072]),(0,[z0,z1,z3,z4,z1073,z5]),(0,[z1,z247,z3,z4,z5,z94]),(0,[z0,z3,z4,z900,z130,z6]),(0,[z376,z1,z9,z3,z4,z5]),(0,[z32,z0,z1,z3,z4,z228])],[(0,[z1074,z0,z1,z3,z4,z5]),(0,[z1,z3,z4,z5,z1075,z6]),(0,[z0,z1,z3,z4,z5,z1076])],[(0,[z0,z1,z3,z4,z5,z1077]),(0,[z0,z1,z4,z1078,z5,z6]),(0,[z0,z1,z3,z4,z5,z1079])],[(0,[z0,z1,z9,z4,z5,z426])],[(0,[z0,z1,z3,z4,z5,z1080]),(0,[z1081,z0,z1,z3,z4,z5]),(0,[z30,z165,z0,z1,z4,z6])],[(0,[z0,z1,z4,z821,z5,z6]),(0,[z507,z0,z9,z3,z4,z5]),(1,[z0,z1,z4,z5,z754])],[(0,[z27,z1,z3,z4,z34,z6]),(0,[z0,z1,z1082,z3,z4,z5]),(0,[z439,z1,z3,z4,z11,z5]),(0,[z0,z1,z9,z545,z4,z5]),(0,[z42,z0,z1,z3,z150,z5])],[],[(0,[z177,z191,z0,z1,z4,z5]),(0,[z0,z3,z4,z5,z1083,z6]),(0,[z0,z1084,z3,z4,z5,z6]),(0,[z66,z0,z168,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1085]),(0,[z329,z0,z9,z3,z4,z5]),(0,[z329,z199,z3,z4,z5,z6])],[(0,[z0,z1,z9,z4,z5,z284])],[(0,[z0,z1,z3,z4,z1086,z6]),(0,[z240,z107,z0,z3,z4,z5])],[(0,[z177,z66,z0,z1,z4,z5]),(0,[z405,z0,z611,z3,z4,z5])],[(0,[z0,z36,z68,z9,z4,z5]),(0,[z1087,z1,z3,z4,z5,z6]),(0,[z12,z0,z1,z83,z59,z5]),(0,[z323,z0,z1,z9,z4,z5]),(0,[z32,z0,z1,z3,z4,z141]),(0,[z1,z3,z4,z11,z5,z246])],[(0,[z439,z1,z3,z5,z125,z6])],[(0,[z32,z166,z67,z3,z4,z5]),(0,[z0,z1,z4,z5,z1088,z6]),(0,[z0,z1,z3,z11,z5,z163]),(0,[z82,z199,z1,z3,z204,z6]),(0,[z1089,z0,z1,z3,z4,z5])],[(0,[z0,z1,z1090,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1091]),(0,[z66,z247,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1092]),(0,[z0,z1,z3,z4,z5,z1093])]],
   [[(0,[z27,z1,z3,z4,z34,z152]),(0,[z32,z1,z247,z3,z4,z5]),(0,[z1057,z486,z0,z1,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1094]),(0,[z0,z1,z1095,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1096]),(0,[z32,z0,z1,z3,z4,z260]),(0,[z30,z170,z1,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z357]),(0,[z0,z1,z9,z4,z464,z5]),(0,[z1097,z0,z1,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1098]),(0,[z0,z1,z59,z5,z393,z6])],[(0,[z0,z1,z3,z4,z5,z1099]),(0,[z12,z191,z1,z54,z4,z5]),(0,[z77,z0,z3,z4,z11,z130]),(0,[z1100,z0,z1,z3,z4,z5])],[],[(0,[z0,z1,z3,z4,z5,z1101]),(0,[z0,z1,z3,z4,z1102,z5]),(0,[z0,z1,z3,z4,z5,z1103]),(0,[z1104,z1,z3,z4,z5,z6]),(0,[z177,z0,z1,z295,z4,z5])],[(0,[z151,z166,z1,z9,z4,z5]),(0,[z118,z294,z1,z3,z5,z6]),(0,[z0,z1,z1105,z4,z5,z6]),(0,[z0,z1,z159,z4,z5,z6]),(0,[z1106,z0,z1,z3,z4,z5]),(0,[z0,z3,z5,z7,z163,z6])],[(0,[z77,z0,z3,z4,z364,z130]),(0,[z1,z3,z4,z5,z357,z171])],[(0,[z0,z217,z4,z60,z5,z6]),(0,[z0,z217,z3,z4,z11,z5]),(0,[z0,z1,z3,z4,z5,z1107]),(0,[z0,z1,z3,z4,z11,z270])],[(0,[z118,z1,z9,z3,z148,z5]),(0,[z0,z1,z1108,z3,z4,z5]),(0,[z439,z1,z3,z4,z5,z364])],[(0,[z272,z1,z4,z5,z492,z285]),(0,[z77,z0,z3,z4,z900,z6]),(0,[z0,z1,z3,z4,z5,z729]),(0,[z0,z1,z3,z4,z1018,z6])],[(0,[z190,z0,z1,z9,z4,z5]),(0,[z0,z1,z4,z5,z43,z6]),(0,[z0,z1,z3,z4,z5,z1109]),(0,[z679,z0,z1,z9,z4,z5])],[],[(0,[z0,z1,z4,z5,z746,z419]),(0,[z0,z1,z3,z4,z809,z5]),(0,[z77,z0,z4,z43,z130,z6]),(0,[z375,z439,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1018,z6])],[(0,[z0,z1,z3,z4,z1110,z5]),(0,[z216,z0,z1,z9,z3,z5])]],
   [[(0,[z196,z0,z1,z9,z4,z5]),(0,[z32,z439,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z11,z471])],[(0,[z0,z1,z3,z4,z5,z1111]),(0,[z32,z375,z0,z1,z4,z5]),(0,[z0,z1,z3,z180,z5,z25]),(0,[z0,z1,z4,z5,z284,z790]),(0,[z0,z1112,z3,z4,z5,z6])],[(0,[z12,z0,z1,z84,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1113]),(0,[z0,z1,z3,z4,z764,z6]),(0,[z0,z1,z3,z4,z11,z301]),(0,[z0,z1,z3,z4,z5,z1114]),(0,[z32,z0,z1,z4,z5,z89]),(0,[z51,z199,z1,z3,z4,z5])],[(0,[z1,z3,z4,z5,z1115,z6]),(0,[z0,z1,z3,z772,z204,z6])],[(0,[z0,z1,z3,z4,z5,z1116]),(0,[z1,z3,z4,z248,z39,z5])],[(0,[z0,z1,z468,z4,z5,z72]),(0,[z0,z1,z3,z4,z11,z463])],[(0,[z0,z1,z3,z4,z5,z1117]),(0,[z1118,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z1119])],[(0,[z151,z1,z4,z325,z5,z6]),(0,[z186,z54,z3,z4,z5,z6]),(0,[z1120,z0,z1,z3,z4,z5]),(0,[z272,z1,z3,z4,z5,z603]),(0,[z462,z1,z3,z4,z11,z5]),(0,[z378,z3,z4,z248,z5,z6])],[(0,[z191,z1,z54,z4,z5,z6]),(0,[z0,z36,z1,z9,z4,z5]),(0,[z66,z0,z1,z84,z4,z5])],[(0,[z122,z0,z1,z40,z5,z6]),(0,[z0,z1,z3,z4,z5,z1121]),(0,[z12,z507,z0,z3,z4,z5]),(0,[z1122,z0,z1,z3,z4,z5])],[(0,[z66,z0,z1,z9,z4,z5]),(0,[z0,z1,z3,z116,z4,z5]),(0,[z1123,z0,z1,z4,z5,z6]),(0,[z486,z0,z4,z5,z297,z6])],[(0,[z1,z3,z69,z805,z5,z6]),(0,[z86,z0,z1,z518,z4,z5])],[(0,[z1124,z1,z3,z4,z5,z6]),(0,[z378,z376,z3,z4,z5,z6]),(0,[z41,z0,z1,z3,z24,z5])],[(0,[z166,z67,z3,z4,z11,z5]),(1,[z82,z486,z0,z1,z6])],[]],
   [[],[(0,[z568,z53,z3,z4,z5,z6]),(0,[z537,z0,z1,z9,z4,z5]),(0,[z0,z1,z3,z4,z5,z1125]),(0,[z1126,z0,z1,z3,z5,z6]),(0,[z122,z378,z0,z40,z5,z6]),(0,[z92,z0,z1,z3,z5,z288])],[(0,[z0,z1,z1127,z4,z5,z6]),(0,[z26,z1,z3,z4,z539,z126]),(0,[z313,z196,z0,z1,z5,z6]),(0,[z1128,z1,z3,z4,z5,z6])],[(0,[z213,z0,z1,z83,z3,z6])],[(0,[z0,z9,z3,z4,z5,z7]),(0,[z165,z0,z1,z3,z11,z5])],[(0,[z1129,z0,z1,z3,z4,z5]),(0,[z216,z192,z0,z1,z3,z5])],[(0,[z0,z1,z3,z4,z5,z1130]),(0,[z0,z1,z3,z4,z5,z1131]),(0,[z82,z486,z0,z1,z5,z6])],[(0,[z151,z1,z55,z4,z5,z6]),(0,[z0,z3,z4,z5,z1132,z6]),(0,[z1133,z0,z3,z4,z5,z6])],[(0,[z0,z1,z3,z1134,z5,z6]),(0,[z375,z192,z0,z1,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1135]),(0,[z32,z0,z1,z3,z4,z659])],[(0,[z118,z1,z3,z298,z5,z6]),(0,[z118,z1,z3,z148,z5,z515]),(0,[z26,z12,z1,z3,z4,z126]),(0,[z1136,z0,z1,z4,z11,z5])],[(0,[z170,z1,z3,z4,z5,z6]),(0,[z32,z199,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1137])],[(0,[z224,z0,z3,z4,z5,z72]),(0,[z0,z3,z1138,z4,z5,z6]),(0,[z453,z1,z3,z4,z5,z603])],[(0,[z0,z1,z3,z1139,z5,z6]),(0,[z1140,z0,z1,z3,z4,z5]),(1,[z462,z1,z9,z4,z5]),(0,[z32,z122,z0,z1,z40,z5]),(0,[z215,z0,z1,z3,z180,z5]),(0,[z329,z12,z0,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1141]),(0,[z0,z1,z4,z5,z106,z211]),(0,[z0,z1,z4,z11,z5,z43]),(0,[z1142,z0,z1,z3,z4,z5]),(0,[z1,z3,z4,z1143,z5,z6]),(0,[z61,z1,z335,z3,z4,z5])]],
   [[(0,[z0,z3,z4,z11,z5,z480]),(0,[z0,z3,z4,z5,z1144,z6])],[(0,[z0,z186,z3,z4,z5,z6]),(0,[z1145,z0,z1,z3,z4,z5]),(0,[z281,z0,z3,z292,z5,z6]),(0,[z0,z1,z83,z821,z5,z6])],[(0,[z151,z1,z389,z4,z5,z6]),(0,[z0,z1,z3,z133,z386,z6]),(0,[z0,z1,z1146,z4,z5,z6]),(0,[z12,z0,z1,z4,z5,z48]),(0,[z105,z0,z147,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1147]),(0,[z0,z1,z3,z5,z1148,z6]),(0,[z0,z1,z3,z4,z5,z1149]),(0,[z1150,z0,z1,z3,z4,z5])],[(0,[z30,z0,z1,z4,z604,z6])],[(0,[z0,z1,z3,z4,z5,z1151]),(0,[z0,z1152,z3,z4,z5,z6]),(0,[z272,z1,z3,z4,z5,z758]),(0,[z0,z3,z838,z4,z5,z6]),(0,[z0,z36,z1,z713,z4,z5]),(0,[z0,z1,z3,z4,z1153,z5]),(0,[z281,z0,z3,z292,z5,z359]),(0,[z12,z1,z3,z4,z5,z246])],[(0,[z1154,z0,z1,z3,z4,z5]),(0,[z82,z199,z1,z3,z5,z6])],[],[(0,[z170,z1,z3,z4,z5,z171]),(0,[z329,z0,z3,z133,z5,z6])],[(0,[z32,z0,z3,z4,z5,z7]),(0,[z41,z0,z1,z3,z142,z5])],[(0,[z0,z1,z4,z5,z1155,z6]),(0,[z0,z1,z3,z4,z5,z1156]),(0,[z0,z1,z3,z4,z1157,z5])],[(0,[z196,z0,z1,z4,z5,z539]),(0,[z1158,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z1159,z6])],[(0,[z13,z53,z9,z3,z4,z5]),(0,[z1160,z0,z1,z3,z4,z5]),(0,[z1161,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z739,z5,z6])],[(0,[z1162,z1,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z5,z125])],[(0,[z0,z1,z3,z4,z5,z1163]),(0,[z0,z1,z3,z4,z5,z211]),(0,[z1164,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1165]),(0,[z30,z1,z4,z357,z23,z6]),(0,[z0,z1,z4,z11,z5,z882])],[(0,[z32,z313,z0,z1,z3,z5]),(0,[z1062,z1,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z729,z6]),(0,[z0,z4,z5,z297,z284,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z1166]),(0,[z0,z1,z3,z4,z5,z1167]),(0,[z1168,z0,z1,z3,z4,z5]),(0,[z0,z1,z1169,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1170])],[(0,[z1171,z0,z1,z3,z4,z5]),(0,[z177,z0,z1,z3,z4,z463]),(0,[z199,z1,z3,z4,z11,z5])],[(0,[z240,z0,z1,z3,z4,z5]),(0,[z439,z3,z4,z97,z5,z6])],[(0,[z86,z0,z1,z3,z4,z141]),(0,[z0,z1,z3,z4,z5,z1172])],[(0,[z1,z247,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1173]),(0,[z1174,z0,z1,z3,z4,z5]),(0,[z165,z411,z0,z1,z3,z5]),(0,[z0,z1,z3,z5,z751,z25])],[(0,[z0,z1,z9,z1029,z4,z5]),(0,[z0,z1,z1175,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1176]),(0,[z652,z151,z1,z4,z5,z6]),(0,[z12,z0,z186,z3,z4,z5]),(0,[z1177,z1,z3,z4,z5,z6])],[(0,[z26,z1,z9,z3,z4,z126]),(0,[z0,z1,z821,z40,z5,z6]),(0,[z0,z1,z3,z4,z5,z1178]),(0,[z627,z0,z1,z3,z4,z11])],[(0,[z66,z0,z1,z4,z345,z5])],[(0,[z0,z1,z3,z4,z5,z1179]),(0,[z151,z1,z9,z55,z4,z5]),(0,[z0,z1,z3,z5,z171,z163])],[],[(0,[z1180,z0,z1,z3,z4,z5]),(0,[z216,z12,z0,z1,z3,z5]),(0,[z12,z376,z1,z3,z4,z5])],[(0,[z439,z1,z3,z4,z5,z6]),(0,[z32,z281,z0,z3,z292,z5]),(0,[z77,z0,z3,z4,z130,z6]),(0,[z0,z1,z83,z84,z4,z5]),(0,[z0,z1,z3,z4,z891,z6])],[(0,[z32,z0,z1,z3,z4,z479]),(0,[z0,z1,z3,z4,z5,z1181])],[(0,[z118,z151,z1,z9,z4,z5])]],
   [[],[(0,[z0,z1,z3,z4,z5,z1182]),(0,[z0,z217,z4,z5,z106,z6]),(0,[z486,z1,z4,z5,z246,z6]),(0,[z0,z1,z4,z11,z5,z1183]),(0,[z203,z0,z1,z3,z142,z5])],[(0,[z0,z3,z4,z5,z900,z6]),(0,[z213,z0,z1,z9,z3,z4]),(0,[z1,z1184,z3,z4,z5,z6]),(0,[z0,z1,z4,z11,z5,z284])],[(0,[z13,z0,z1,z952,z4,z5]),(0,[z0,z1,z3,z11,z5,z245]),(0,[z0,z1,z3,z5,z539,z245]),(0,[z1185,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z1186,z5]),(0,[z177,z0,z1,z4,z5,z371])],[(0,[z942,z196,z0,z1,z4,z5]),(0,[z82,z0,z1,z3,z212,z6]),(0,[z0,z1,z3,z4,z5,z1187])],[(0,[z26,z151,z1,z9,z4,z5]),(0,[z0,z1,z3,z4,z5,z280]),(0,[z0,z1,z3,z4,z5,z1188]),(0,[z375,z0,z1,z9,z4,z5]),(0,[z421,z0,z3,z459,z4,z5])],[(0,[z0,z1,z4,z5,z1189,z6]),(0,[z21,z1,z9,z3,z69,z5]),(0,[z0,z1,z3,z4,z5,z1190]),(0,[z0,z1,z3,z4,z5,z1191]),(0,[z1,z3,z1192,z4,z5,z6]),(0,[z170,z1,z9,z3,z4,z5])],[(0,[z0,z1,z1193,z4,z5,z6]),(0,[z12,z0,z3,z4,z5,z480]),(0,[z12,z1,z3,z4,z248,z5]),(0,[z0,z1,z295,z3,z4,z5])],[(0,[z32,z13,z53,z3,z4,z5]),(0,[z213,z0,z1,z3,z4,z11]),(0,[z0,z3,z4,z11,z5,z297])],[(0,[z0,z1,z1194,z3,z4,z5]),(0,[z0,z1,z159,z4,z5,z285]),(0,[z177,z30,z0,z1,z4,z23])],[(0,[z0,z36,z1,z84,z4,z5]),(0,[z0,z1,z3,z4,z5,z63])],[(0,[z462,z1,z4,z60,z5,z6]),(0,[z0,z16,z3,z5,z50,z6]),(0,[z1,z4,z5,z246,z284,z6])],[(0,[z0,z186,z9,z3,z4,z5]),(0,[z1,z1195,z3,z4,z5,z6]),(0,[z823,z213,z0,z1,z3,z4]),(0,[z1196,z0,z1,z3,z4,z6])],[(0,[z0,z1,z9,z373,z4,z5]),(0,[z462,z1,z3,z4,z5,z94]),(0,[z1197,z0,z1,z3,z4,z5]),(0,[z1198,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z5,z1199,z6]),(0,[z0,z1,z111,z3,z4,z345])],[],[(0,[z0,z1,z3,z4,z5,z1200]),(0,[z1201,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z5,z1202,z6]),(0,[z1,z3,z4,z5,z1203,z6]),(0,[z1,z3,z4,z5,z1204,z6]),(0,[z30,z0,z1,z143,z4,z6]),(0,[z0,z3,z1205,z4,z5,z6]),(0,[z0,z1206,z3,z4,z5,z6])]],
   [[(0,[z0,z217,z3,z4,z5,z6]),(0,[z1207,z0,z1,z3,z4,z5]),(0,[z213,z337,z0,z1,z3,z4]),(0,[z1208,z1,z3,z4,z5,z6])],[(0,[z122,z0,z1,z333,z40,z6]),(0,[z165,z0,z1,z60,z5,z6]),(0,[z0,z1,z1209,z3,z4,z5])],[(0,[z1210,z0,z1,z3,z4,z5]),(0,[z272,z0,z1,z468,z4,z5]),(0,[z378,z0,z3,z4,z11,z5])],[(0,[z0,z1211,z3,z4,z5,z6])],[(0,[z13,z33,z3,z4,z5,z6]),(0,[z26,z107,z3,z4,z5,z6]),(0,[z0,z1,z84,z4,z60,z5])],[(0,[z1212,z0,z1,z3,z4,z5]),(0,[z486,z0,z1,z4,z11,z5])],[(0,[z26,z1,z4,z48,z126,z6])],[(0,[z0,z1,z3,z4,z5,z1213]),(0,[z191,z0,z186,z9,z4,z5]),(0,[z0,z1,z3,z4,z5,z1214]),(0,[z0,z533,z441,z3,z4,z5])],[(0,[z27,z1,z3,z4,z764,z6]),(0,[z32,z462,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z968,z5])],[(0,[z1215,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z1216,z5,z6]),(0,[z0,z1,z3,z483,z5,z25]),(0,[z12,z0,z1,z422,z4,z5]),(0,[z0,z1,z3,z4,z5,z1217]),(0,[z0,z1,z3,z4,z5,z1218]),(0,[z1219,z0,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1220])],[(0,[z82,z0,z1,z3,z279,z6]),(0,[z118,z1,z3,z469,z5,z6]),(0,[z0,z1,z3,z713,z4,z5]),(0,[z0,z1,z9,z466,z4,z5]),(0,[z12,z0,z1,z159,z4,z5]),(0,[z411,z0,z1,z3,z5,z163])],[(0,[z0,z1,z3,z4,z5,z1221])],[(0,[z151,z1,z53,z9,z4,z5]),(0,[z281,z0,z3,z521,z5,z6]),(0,[z82,z32,z0,z1,z3,z204])],[(0,[z0,z78,z3,z4,z5,z390])],[(0,[z32,z26,z1,z3,z4,z126]),(0,[z77,z216,z0,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z172]),(0,[z0,z1,z3,z4,z5,z751])]],
   [[(0,[z151,z0,z1,z193,z4,z5]),(0,[z224,z0,z3,z4,z5,z729]),(0,[z12,z0,z1,z3,z5,z163]),(0,[z0,z1,z3,z4,z891,z270])],[(0,[z1,z3,z4,z5,z1222,z6]),(0,[z66,z0,z543,z4,z5,z6]),(0,[z0,z1,z3,z4,z1223,z6]),(0,[z30,z165,z0,z1,z3,z6])],[(0,[z0,z1,z3,z4,z5,z338]),(0,[z213,z1,z3,z4,z248,z6]),(0,[z1224,z0,z3,z4,z5,z6]),(0,[z0,z3,z4,z1225,z5,z6])],[(0,[z151,z1,z9,z69,z4,z5]),(0,[z1226,z0,z1,z3,z4,z5])],[(0,[z0,z1,z1227,z4,z5,z6]),(0,[z0,z1,z3,z821,z5,z6]),(0,[z165,z170,z1,z3,z5,z6])],[(0,[z166,z67,z3,z4,z5,z6]),(0,[z0,z1,z952,z3,z4,z5])],[(0,[z0,z1,z1228,z4,z5,z6]),(0,[z1229,z0,z1,z3,z5,z6]),(0,[z0,z1230,z3,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z333]),(0,[z0,z1,z3,z4,z5,z1231])],[(0,[z0,z1,z3,z4,z5,z531]),(0,[z0,z1,z3,z4,z5,z1232]),(0,[z32,z0,z1,z3,z4,z574])],[(0,[z0,z1,z3,z4,z1233,z6]),(0,[z1122,z486,z0,z1,z4,z5])],[(0,[z0,z1,z1234,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1235]),(0,[z32,z66,z0,z168,z4,z5]),(0,[z0,z1,z9,z561,z4,z5]),(0,[z0,z1,z9,z4,z5,z89]),(0,[z443,z0,z1,z3,z470,z5]),(0,[z1236,z0,z3,z4,z5,z6])],[(0,[z191,z0,z1,z193,z4,z5]),(0,[z0,z1,z3,z1237,z4,z5]),(0,[z0,z1238,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z194]),(0,[z0,z1,z3,z4,z5,z1239]),(0,[z0,z1,z3,z5,z1240,z6]),(0,[z165,z0,z1,z3,z5,z6]),(0,[z12,z0,z1,z4,z5,z315])],[(0,[z107,z3,z4,z34,z5,z6]),(0,[z77,z375,z0,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1241]),(0,[z0,z1,z3,z4,z5,z387])],[(0,[z26,z313,z1,z3,z5,z6]),(0,[z0,z1,z5,z48,z245,z6]),(0,[z0,z1,z84,z4,z40,z5])],[(0,[z12,z0,z217,z3,z4,z5]),(0,[z32,z196,z0,z1,z4,z5]),(0,[z30,z0,z1,z3,z4,z141])]],
   [[(0,[z151,z1,z9,z4,z34,z5]),(0,[z0,z1,z3,z4,z5,z1242]),(0,[z1243,z1,z3,z4,z5,z6]),(0,[z12,z0,z3,z4,z321,z5]),(0,[z434,z0,z1,z9,z4,z5]),(0,[z199,z3,z4,z5,z297,z6])],[(0,[z0,z1,z952,z4,z5,z6])],[(0,[z32,z216,z0,z1,z3,z5]),(0,[z0,z3,z4,z5,z729,z73]),(0,[z0,z78,z4,z5,z89,z73])],[(0,[z30,z507,z0,z4,z23,z6]),(0,[z1244,z0,z1,z3,z5,z6]),(0,[z1245,z0,z1,z4,z11,z5])],[(0,[z0,z1,z9,z4,z5,z705]),(0,[z0,z1,z3,z4,z5,z1246])],[(0,[z0,z1,z3,z4,z39,z5])],[(0,[z0,z1,z3,z4,z5,z1247]),(0,[z0,z1,z3,z4,z28,z11]),(0,[z0,z3,z4,z321,z39,z5]),(0,[z12,z0,z1,z4,z5,z754])],[(0,[z731,z53,z3,z4,z5,z6]),(0,[z26,z240,z1,z3,z4,z126]),(0,[z30,z0,z1,z4,z171,z23])],[(0,[z177,z151,z0,z1,z4,z5]),(0,[z0,z1248,z3,z4,z5,z6]),(0,[z26,z1,z3,z245,z126,z6]),(0,[z700,z1,z3,z4,z5,z115]),(0,[z1249,z0,z1,z3,z4,z5]),(0,[z1250,z1,z3,z4,z5,z6]),(0,[z165,z1,z3,z5,z357,z6]),(0,[z165,z0,z1,z3,z5,z171])],[(0,[z0,z3,z5,z480,z245,z6]),(0,[z1251,z0,z1,z4,z5,z6])],[(0,[z0,z1,z502,z9,z4,z5]),(0,[z1252,z0,z1,z3,z4,z5]),(0,[z0,z36,z1,z4,z345,z5]),(0,[z0,z1,z1055,z4,z5,z284])],[(0,[z0,z1,z3,z1253,z5,z6]),(0,[z0,z1,z1254,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1255]),(0,[z118,z1,z3,z148,z11,z5]),(0,[z66,z0,z9,z17,z4,z5]),(0,[z32,z30,z0,z1,z4,z23]),(0,[z329,z0,z4,z5,z284,z6])],[(0,[z0,z1,z3,z4,z5,z419]),(0,[z66,z0,z459,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1256])],[(0,[z337,z0,z1,z3,z4,z333]),(0,[z32,z0,z1,z83,z59,z5])],[(0,[z0,z1,z3,z4,z1257,z6]),(0,[z213,z122,z0,z1,z5,z6]),(0,[z213,z12,z0,z1,z3,z4]),(0,[z1258,z0,z1,z3,z4,z5]),(0,[z486,z51,z0,z1,z4,z5])]],
   [[(0,[z1,z3,z5,z357,z163,z6])],[(0,[z12,z0,z1,z636,z4,z5])],[(0,[z1259,z0,z1,z3,z4,z5])],[(0,[z26,z107,z3,z4,z126,z6]),(0,[z12,z0,z1,z468,z4,z5]),(0,[z192,z0,z1,z4,z5,z43])],[(0,[z1260,z0,z1,z3,z4,z5]),(0,[z13,z731,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1261]),(0,[z1262,z0,z3,z4,z5,z6]),(0,[z341,z1,z3,z4,z5,z115]),(0,[z1263,z0,z1,z3,z4,z5])],[],[(0,[z196,z0,z4,z5,z480,z6])],[(0,[z0,z1,z3,z4,z1264,z5])],[(0,[z0,z1,z3,z4,z244,z11]),(0,[z213,z0,z1,z3,z4,z39]),(0,[z1265,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1266]),(0,[z0,z1267,z3,z4,z5,z6]),(0,[z196,z0,z1,z4,z11,z5]),(0,[z177,z0,z36,z1,z4,z5]),(0,[z1,z1268,z3,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z333])],[(0,[z53,z555,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z20]),(0,[z0,z1,z1269,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1270])],[(0,[z213,z0,z3,z4,z321,z6]),(0,[z0,z1,z3,z4,z1271,z6])],[(0,[z0,z1,z4,z5,z1272,z6]),(0,[z0,z1,z3,z1273,z4,z5]),(0,[z0,z1,z1274,z3,z4,z5])],[(0,[z77,z0,z3,z125,z130,z6]),(0,[z336,z0,z1,z3,z5,z65]),(0,[z0,z1,z3,z4,z345,z11])],[(0,[z0,z1,z3,z1275,z5,z6]),(0,[z0,z1,z3,z4,z1276,z5]),(0,[z1,z1277,z3,z4,z5,z6]),(0,[z0,z1,z3,z5,z364,z125])],[(0,[z0,z1,z3,z4,z5,z1278]),(0,[z0,z1,z3,z4,z5,z1279]),(0,[z0,z3,z1280,z4,z5,z6]),(0,[z12,z107,z0,z3,z4,z5]),(0,[z0,z1,z4,z5,z1281,z6]),(0,[z66,z0,z488,z4,z5,z6]),(0,[z0,z16,z3,z17,z11,z5]),(0,[z0,z1,z3,z4,z5,z1282]),(0,[z0,z1,z1283,z3,z4,z5]),(0,[z0,z1,z9,z295,z4,z5]),(0,[z544,z0,z173,z3,z4,z5])]],
   [[(0,[z1284,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z37]),(0,[z216,z0,z1,z3,z11,z5]),(0,[z0,z1,z1285,z3,z4,z5])],[(0,[z896,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1286]),(0,[z1287,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z1288,z5,z6]),(0,[z1289,z0,z1,z3,z4,z5]),(0,[z1290,z0,z1,z3,z4,z5])],[(0,[z12,z0,z1,z4,z5,z492]),(0,[z216,z0,z3,z97,z5,z6]),(0,[z0,z1,z3,z4,z1291,z6]),(0,[z0,z1,z3,z4,z1292,z5]),(0,[z30,z0,z1,z4,z1018,z6])],[(0,[z462,z1,z4,z5,z106,z6]),(0,[z0,z1,z9,z3,z5,z125]),(0,[z82,z486,z0,z1,z4,z6])],[(0,[z77,z216,z0,z3,z130,z6])],[(0,[z151,z1,z193,z55,z4,z5]),(0,[z66,z478,z0,z168,z4,z5]),(0,[z1293,z0,z1,z4,z5,z6])],[(0,[z0,z1,z3,z1294,z4,z5]),(0,[z0,z1,z3,z4,z5,z758]),(0,[z0,z1,z295,z4,z60,z5])],[(0,[z0,z3,z4,z739,z5,z6]),(0,[z1047,z0,z1,z3,z4,z5])],[(0,[z0,z3,z4,z5,z480,z539]),(0,[z0,z1,z3,z4,z5,z1295]),(0,[z0,z1,z1296,z4,z5,z6]),(0,[z192,z1,z3,z4,z5,z273]),(0,[z1297,z0,z1,z3,z4,z5])],[(0,[z1298,z1,z3,z4,z5,z6]),(0,[z224,z0,z1,z159,z4,z5]),(0,[z0,z305,z3,z4,z5,z72])],[(0,[z196,z240,z0,z1,z4,z5]),(0,[z478,z0,z1,z3,z4,z5]),(0,[z213,z376,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z1299,z5]),(0,[z0,z1,z9,z516,z4,z5]),(0,[z0,z1,z9,z4,z406,z5])],[(0,[z313,z0,z1,z3,z5,z539]),(0,[z1300,z0,z1,z3,z5,z6]),(0,[z1,z3,z4,z248,z11,z5]),(0,[z0,z3,z4,z5,z1301,z6])],[(0,[z32,z507,z0,z3,z4,z5])],[(0,[z0,z3,z4,z1302,z5,z6])],[(0,[z1303,z0,z1,z3,z5,z6]),(0,[z1,z3,z805,z148,z5,z6]),(0,[z77,z439,z3,z4,z5,z6])],[(0,[z1304,z0,z1,z3,z4,z5]),(0,[z107,z0,z3,z4,z5,z539]),(0,[z51,z1,z3,z4,z5,z246])]],
   [[(0,[z0,z1,z4,z5,z492,z6]),(0,[z1,z3,z4,z1305,z5,z6]),(0,[z12,z1,z3,z4,z5,z273])],[(0,[z77,z375,z0,z4,z130,z6]),(0,[z0,z78,z3,z4,z5,z73])],[(0,[z462,z1,z3,z4,z5,z6]),(0,[z151,z1,z682,z4,z5,z6]),(0,[z378,z0,z3,z4,z333,z6]),(0,[z0,z3,z4,z5,z1306,z6])],[(0,[z1,z247,z9,z3,z4,z5])],[(0,[z26,z3,z4,z480,z126,z6]),(0,[z77,z3,z4,z273,z130,z6]),(0,[z216,z0,z1,z3,z5,z364]),(0,[z1307,z0,z3,z4,z5,z6])],[(0,[z313,z12,z0,z1,z3,z5]),(0,[z0,z1,z3,z4,z220,z11]),(0,[z0,z1,z3,z4,z5,z1308])],[(0,[z0,z1309,z3,z4,z5,z6]),(0,[z0,z1,z3,z1310,z5,z6]),(0,[z0,z1,z3,z358,z5,z65])],[(0,[z1,z731,z3,z4,z5,z6]),(0,[z1311,z0,z1,z4,z5,z6]),(0,[z1312,z0,z1,z3,z4,z5]),(0,[z1313,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z284,z6])],[(0,[z0,z1,z9,z4,z5,z211]),(0,[z0,z1,z3,z4,z5,z1314])],[(0,[z0,z1,z3,z4,z5,z515]),(0,[z0,z1,z3,z4,z5,z1315]),(0,[z378,z0,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z7,z6]),(0,[z0,z1,z3,z1316,z5,z6]),(0,[z0,z1,z3,z4,z1317,z6]),(0,[z0,z1,z3,z5,z751,z6])],[(0,[z0,z186,z3,z4,z5,z211]),(0,[z227,z0,z1,z3,z4,z11]),(0,[z1,z3,z4,z11,z5,z273])],[(0,[z189,z0,z1,z3,z4,z11]),(0,[z313,z0,z1,z9,z3,z5]),(0,[z0,z1,z3,z4,z5,z1318]),(0,[z0,z1,z3,z1319,z4,z5]),(0,[z439,z1,z9,z3,z4,z5])],[(0,[z0,z1,z1320,z3,z4,z5]),(0,[z107,z0,z4,z5,z48,z6]),(0,[z486,z0,z1,z4,z5,z6]),(0,[z0,z1,z83,z5,z526,z6]),(0,[z30,z0,z1,z295,z4,z5]),(0,[z1321,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1322])],[(0,[z0,z1,z3,z4,z5,z539]),(0,[z0,z1,z3,z4,z5,z1323]),(0,[z0,z1,z3,z1324,z4,z5]),(0,[z122,z0,z1,z821,z5,z6])],[(0,[z0,z1,z1325,z4,z5,z6]),(0,[z0,z3,z4,z5,z1326,z6]),(0,[z0,z801,z3,z4,z11,z5])],[(0,[z118,z1,z3,z646,z5,z6]),(0,[z0,z1,z1327,z3,z4,z5])]],
   [[(0,[z1328,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z333,z11]),(0,[z1329,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z345,z5])],[(0,[z36,z1,z247,z9,z4,z5])],[(0,[z1330,z1,z3,z4,z5,z6]),(0,[z12,z0,z3,z4,z5,z297])],[(0,[z486,z0,z1,z4,z5,z535])],[(0,[z32,z0,z1,z4,z5,z48]),(0,[z0,z1,z3,z1331,z4,z5]),(0,[z1136,z0,z1,z4,z5,z6])],[(0,[z12,z0,z1,z3,z5,z245]),(0,[z1332,z0,z1,z3,z4,z5]),(0,[z82,z30,z122,z0,z1,z6])],[(0,[z0,z1,z4,z1333,z5,z6]),(0,[z0,z1334,z3,z4,z5,z6]),(0,[z196,z0,z1,z5,z245,z6]),(0,[z0,z1,z725,z4,z5,z6]),(0,[z32,z0,z1,z3,z4,z429]),(0,[z0,z3,z4,z5,z7,z171])],[(0,[z0,z1,z3,z4,z5,z29]),(0,[z32,z1,z3,z4,z5,z246])],[(0,[z191,z0,z1,z1029,z4,z5]),(0,[z0,z1,z4,z5,z48,z907]),(0,[z32,z0,z1,z960,z4,z5])],[(0,[z0,z1,z3,z1335,z5,z6]),(0,[z0,z1,z3,z4,z1336,z5]),(0,[z0,z1,z3,z4,z5,z44]),(0,[z0,z1,z3,z4,z5,z1337]),(0,[z82,z0,z1,z284,z204,z6]),(0,[z0,z1,z3,z487,z5,z65])],[(0,[z0,z1,z3,z5,z1338,z6]),(0,[z0,z1,z3,z4,z5,z1339]),(0,[z0,z1,z4,z5,z48,z6]),(0,[z1,z3,z4,z5,z764,z6]),(0,[z66,z0,z9,z4,z97,z5]),(0,[z1150,z375,z0,z1,z4,z5]),(0,[z0,z1,z379,z3,z358,z5]),(0,[z0,z1,z3,z4,z1340,z5]),(0,[z677,z381,z1,z3,z4,z5])],[(0,[z80,z53,z3,z4,z5,z6]),(0,[z166,z3,z4,z5,z131,z6]),(0,[z0,z1,z3,z4,z5,z1341]),(0,[z118,z1,z3,z805,z5,z6]),(0,[z30,z0,z1,z163,z23,z6])],[(0,[z12,z27,z1,z3,z4,z34])],[(0,[z0,z1342,z3,z4,z5,z6]),(0,[z0,z68,z4,z648,z5,z6]),(0,[z0,z1,z3,z4,z141,z270])],[(0,[z0,z217,z9,z3,z4,z5]),(0,[z1343,z0,z1,z3,z4,z5]),(0,[z190,z0,z1,z468,z4,z5])],[(0,[z0,z1,z9,z19,z4,z5]),(0,[z151,z0,z1,z4,z135,z5]),(0,[z0,z1,z3,z4,z1344,z6]),(0,[z32,z118,z1,z3,z148,z5]),(0,[z1345,z0,z1,z3,z4,z5]),(0,[z1346,z0,z1,z3,z4,z5])]],
   [[(0,[z0,z1,z3,z487,z45,z5])],[(0,[z0,z1,z84,z4,z5,z113]),(0,[z486,z329,z0,z4,z5,z6])],[(0,[z1347,z0,z1,z3,z4,z5]),(0,[z0,z1348,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z1349,z5]),(0,[z281,z0,z3,z104,z5,z6]),(0,[z0,z1,z4,z11,z5,z89]),(0,[z82,z0,z1,z9,z3,z204])],[(0,[z91,z0,z1,z9,z4,z5]),(0,[z391,z66,z0,z4,z5,z6])],[(0,[z0,z1350,z3,z4,z5,z6]),(0,[z224,z0,z255,z3,z4,z5]),(0,[z0,z1,z3,z1351,z4,z5]),(0,[z86,z30,z0,z1,z4,z23])],[(0,[z635,z0,z1,z9,z4,z5]),(0,[z32,z0,z1,z3,z4,z457])],[(0,[z0,z1352,z3,z4,z5,z6])],[(0,[z12,z151,z1,z55,z4,z5]),(1,[z0,z217,z9,z4,z5]),(0,[z0,z1,z9,z4,z47,z5]),(0,[z397,z1,z3,z4,z5,z115]),(0,[z0,z838,z168,z4,z5,z6]),(0,[z0,z1,z1353,z3,z4,z5])],[(0,[z191,z186,z54,z4,z5,z6]),(0,[z376,z1,z3,z4,z39,z5]),(0,[z1354,z0,z1,z3,z4,z5])],[(0,[z1355,z0,z1,z3,z4,z6]),(0,[z32,z0,z186,z3,z4,z5]),(0,[z32,z191,z1,z54,z4,z5]),(0,[z191,z0,z1,z4,z135,z5]),(0,[z0,z1356,z3,z4,z5,z6]),(0,[z27,z1,z3,z4,z34,z280]),(0,[z1357,z1,z3,z4,z5,z6]),(0,[z0,z3,z4,z321,z11,z5])],[(0,[z0,z1,z3,z4,z1358,z5]),(0,[z189,z13,z3,z4,z5,z6]),(0,[z0,z1,z3,z1359,z4,z5]),(0,[z0,z217,z9,z4,z5,z6]),(0,[z1245,z0,z1,z4,z5,z6])],[(0,[z151,z186,z3,z4,z5,z6]),(0,[z0,z217,z1,z9,z4,z5]),(0,[z1360,z0,z1,z3,z4,z5]),(0,[z0,z1,z4,z5,z1183,z6])],[(0,[z0,z1,z3,z1361,z5,z6]),(0,[z199,z1,z3,z4,z5,z6]),(0,[z1174,z375,z0,z1,z4,z5]),(0,[z411,z170,z1,z3,z4,z5])],[(0,[z462,z1,z9,z3,z4,z5]),(0,[z312,z0,z3,z4,z5,z72])],[(0,[z0,z1,z3,z4,z5,z1362]),(0,[z1363,z0,z1,z3,z4,z5]),(0,[z375,z0,z1,z4,z11,z5]),(0,[z12,z0,z1,z4,z5,z43]),(0,[z32,z376,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1364]),(0,[z0,z1,z9,z4,z5,z113])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 500).take 506) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1006).take 399) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1405)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [500, 506, 399] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 152).take 155).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 307).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 465).take 47).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [152, 155, 158, 47] = true :=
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

end PEqualNP.Outside.L_meta_93409

theorem PEqualNP.Outside.L_meta_93409 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903367296 * 2 ^ 32 + 3901261824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903367296 * 2 ^ 32 + 3901261824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93409.solve