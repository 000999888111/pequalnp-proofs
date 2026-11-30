import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90028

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
  Nat.testBit (3941264000 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x001b60d6c1adada0#64 ++ 0x000036c1ad835b5b#64 ++ 0x9c3fe1ffc3ffffbe#64 ++ 0xff387fc3ff87ffff#64 : BitVec 256),
   (0x29c70e315c62d691#64 ++ 0x26538e1c62b8c5ad#64 ++ 0xebc71e31fc63ffd7#64 ++ 0x3fd78e3c63f8c7ff#64 : BitVec 256),
   (0xd2f817c1af836308#64 ++ 0x9da5f02f835f06c6#64 ++ 0xf3f81fc1ff83e3e7#64 ++ 0xbfe7f03f83ff07c7#64 : BitVec 256),
   (0xfc001b6a36d47804#64 ++ 0x09f80036d46da8f0#64 ++ 0xfc001ffe3ffc7c7b#64 ++ 0xddf8003ffc7ff8f8#64 : BitVec 256),
   (0x7f6da0003b7b8003#64 ++ 0x82fedb400076f700#64 ++ 0x7fffe0003fff8003#64 ++ 0xeeffffc0007fff00#64 : BitVec 256),
   (0xffb6ddbdc0000000#64 ++ 0x73ff6dbb7b800000#64 ++ 0xffffffffc000007c#64 ++ 0x0bffffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0001200000288000 0x0000024000005100 0x0c07e000007c0000 0x40180fc00000f800

def z1 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z2 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z3 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z4 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z5 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z6 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xffffffffc000007c 0x0bffffffff800000

def z7 : W := mkw 0xd638f18ca3190002 0xd1ac71e319463200 0x1438e1ce039c0028 0xc02871c39c073800

def z8 : W := mkw 0xff6db9283b7b8003 0x83fedb725076f700 0xfffffffe3fff807b 0xeffffffffc7fff00

def z9 : W := mkw 0x7f6da000092b8003 0x82fedb4000125700 0x7fffe00000038000 0x2affffc000000700

def z10 : W := mkw 0x7f7da0c0bbfba103 0x82fefb418177f742 0xffffe1c1ffffe3a7 0xffffffc383ffffc7

def z11 : W := mkw 0x004002002e024208 0x8c008004005c0484 0x000000003c000001 0x0000000000780000

def z12 : W := mkw 0x004002000c024200 0x0400800400180484 0x000000003c03e383 0x34000000007807c7

def z13 : W := mkw 0x0009204201adada0 0x0000124084035b5b 0x1c3fe00003ffff82 0xfe387fc00007ffff

def z14 : W := mkw 0xffbffdffc1adada0 0x73ff7ffbff835b5b 0xffffffffc3fffffe 0xffffffffff87ffff

def z15 : W := mkw 0x7fa68c3140000000 0x22ff4d1862800000 0xfffffe31c0000054 0x0bfffffc63800000

def z16 : W := mkw 0x291f68f6d1edbdb1 0x22523ed1eda3db7b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z17 : W := mkw 0xff24992800000000 0x03fe493250000000 0xfffffffe00000078 0x0bfffffffc000000

def z18 : W := mkw 0xff6dbb6a3ffff807 0x8bfedb76d47ffff0 0xfffffffe3ffffc7b 0xfffffffffc7ffff8

def z19 : W := mkw 0x001b6096c12d8da0 0x000036c12d825b1b 0x0c3fe03fc07f9f9c 0x62187fc07f80ff3f

def z20 : W := mkw 0x7e6800003b530000 0x80fcd0000076a600 0x7ff800003fff8003 0xeefff000007fff00

def z21 : W := mkw 0x0001000000208480 0x0000020000004109 0x000000000063ff82 0x340000000000c7ff

def z22 : W := mkw 0x001860c6818d2920 0x000030c18d031a52 0x1438e1ce039c0028 0xc02871c39c073800

def z23 : W := mkw 0x00c006010c024200 0x0401800c02180484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z24 : W := mkw 0xffbeddfdc1812100 0x73ff7dbbfb830242 0xffffffffc383e3fe 0xbfffffffff8707c7

def z25 : W := mkw 0x001b6094c12985a0 0x000036c12982530b 0x003fe001c0038384 0x22007fc003800707

def z26 : W := mkw 0xfc001b2836505004 0x09f80036506ca0a0 0x60001e003c000041 0x00c0003c00780000

def z27 : W := mkw 0x2907083050609491 0x22520e1060a0c129 0x0807003000601c10 0x00100e006000c038

def z28 : W := mkw 0x7c00000032500000 0x00f800000064a000 0x7c0000003ffc0003 0xccf80000007ff800

def z29 : W := mkw 0x03b6c495c0000000 0x72076d892b800000 0x03ffe001c0000004 0x0207ffc003800000

def z30 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0x74001fce3f9c0069 0xc0e8003f9c7f3800

def z31 : W := mkw 0xfffdb7c1bffbe30b 0x9ffffb6f837ff7c6 0xffffffc1ffffe3e7 0xffffffff83ffffc7

def z32 : W := mkw 0xd3b6d595c0000000 0x73a76dab2b800000 0xf3ffffc1c0000064 0x0be7ffff83800000

def z33 : W := mkw 0x01df6495c92b87b1 0x2603bec92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z34 : W := mkw 0xfc187beeb7dd7924 0x09f830f7dd6fbaf2 0xfc38fffe3ffc7c7b 0xddf871fffc7ff8f8

def z35 : W := mkw 0x7c000a2036505000 0x00f80014406ca0a0 0xfc001e303ffc7c53 0xddf8003c607ff8f8

def z36 : W := mkw 0x7f65800018628001 0x02fecb000030c500 0x7fffe0003c638003 0x2effffc00078c700

def z37 : W := mkw 0x0105a00000288003 0x02020b4000005100 0x0007e00000000000 0x00000fc000000000

def z38 : W := mkw 0xfc1b7bfef7fdfda4 0x09f836f7fdeffbfb 0xfc3fffffffffffff 0xfff87fffffffffff

def z39 : W := mkw 0xfff6dfbdcc024200 0x77ffedbf7b980484 0xfffffffffc03e3ff 0x3ffffffffff807c7

def z40 : W := mkw 0xd6b0d58d80000000 0x51ad61ab1b000000 0xf7f8ffcfc000006c 0x0beff1ff9f800000

def z41 : W := mkw 0x001860c6818d2920 0x000030c18d031a52 0x9c38e1fe03fc7c3a 0xdd3871c3fc07f8f8

def z42 : W := mkw 0x01c7041148228691 0x26038e082290450d 0x03c70001c0038384 0x22078e0003800707

def z43 : W := mkw 0xd400114a22942804 0x09a8002294452850 0x140001ce039c0028 0xc02800039c073800

def z44 : W := mkw 0xd6f817cbaf976b0c 0x9dadf02f975f2ed6 0xf7f81fcfff9fe3ef 0xffeff03f9fff3fc7

def z45 : W := mkw 0xd638b1c0a399210a 0x99ac716381473242 0x1438e1c0039c0020 0xc02871c380073800

def z46 : W := mkw 0x2c00000010500000 0x005800000020a000 0x0c000000007c0000 0x401800000000f800

def z47 : W := mkw 0xfc493b6a3ffff807 0x89f89276d47ffff0 0xfc001ffe3ffffc7b 0xfdf8003ffc7ffff8

def z48 : W := mkw 0xfc1b79fec1adada0 0x01f836f3fd835b5b 0xfc3fffffc3fffffe 0xfff87fffff87ffff

def z49 : W := mkw 0x004922421defffb1 0x04009244843bdfff 0x000000003fffff83 0xf4000000007fffff

def z50 : W := mkw 0xfffc97c1bfd3630b 0x9ffff92f837fa6c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z51 : W := mkw 0x80925fffc4847804 0x790124bfff8908f0 0x80001fffc0007c7c 0x1100003fff8000f8

def z52 : W := mkw 0xffb6dffff6d47804 0x7bff6dbfffeda8f0 0xfffffffffffc7c7f 0xdffffffffffff8f8

def z53 : W := mkw 0x7f6480003a520003 0x82fec9000074a400 0x63c000003c000001 0x00c7800000780000

def z54 : W := mkw 0x0000004200842800 0x0000000084010850 0x9c0001fe03fc7c3a 0xdd380003fc07f8f8

def z55 : W := mkw 0xfdc71f7b7ef6fe95 0x2ffb8e3ef6fdedfd 0xffc71fffffffffff 0xffff8e3fffffffff

def z56 : W := mkw 0x2d07083a50749c95 0x225a0e1074a0e939 0x0c07003e007c1c18 0x40180e007c00f838

def z57 : W := mkw 0x29870c3150609491 0x22530e1862a0c129 0xebc71e31c0601c54 0x0bd78e3c6380c038

def z58 : W := mkw 0x0000004200842da0 0x000000008401085b 0x0000000000007f80 0x10000000000000ff

def z59 : W := mkw 0xd2e017012e024208 0x9da5c02e025c0484 0x63c01e003c000041 0x00c7803c00780000

def z60 : W := mkw 0x2d05a00010788003 0x025a0b400020f100 0x0c07e000007c0000 0x40180fc00000f800

def z61 : W := mkw 0x809017c184806308 0x1d01202f830900c6 0x80001fc1c00063e4 0x1100003f838000c7

def z62 : W := mkw 0x7fb6c495c0000000 0x72ff6d892b800000 0x7fffe001c0000004 0x0affffc003800000

def z63 : W := mkw 0xfc001b6a04847804 0x09f80036d40908f0 0xfc001ffe00007c78 0x19f8003ffc0000f8

def z64 : W := mkw 0x7f6c80003b530003 0x82fed9000076a600 0x73f800003f838003 0xaee7f000007f0700

def z65 : W := mkw 0x7f2da00001298000 0x02fe5b4000025300 0x7fffe00003ff8002 0xeeffffc00007ff00

def z66 : W := mkw 0x02f8048189030308 0x9405f00903120606 0x03f80001c0038384 0x2207f00003800707

def z67 : W := mkw 0xd01813c0a7816100 0x09a03027814f02c2 0xf0381fc1ff83e3e7 0xbfe0703f83ff07c7

def z68 : W := mkw 0x80925fbdc4005690 0x750124bf7b8800ad 0x80001fffc0007ffc 0x1100003fff8000ff

def z69 : W := mkw 0x036da000092b8003 0x8206db4000125700 0x03ffe00000038000 0x2207ffc000000700

def z70 : W := mkw 0x0010008080000000 0x0000200101000000 0x903801c1c0000024 0x0b20700383800000

def z71 : W := mkw 0x00c30e315c62d691 0x2401861c62b8c5ad 0x80001e31fc63ffd7 0x3500003c63f8c7ff

def z72 : W := mkw 0xfc093b6a37fdfda4 0x09f81276d46ffbfb 0xfc001ffe3ffffffb 0xfdf8003ffc7fffff

def z73 : W := mkw 0x004902403fe3f799 0x8c009204807fc7ef 0x000000003fe3ff83 0xb4000000007fc7ff

def z74 : W := mkw 0x004802423fd77b0c 0x8c009004847faef6 0x000000003fffff83 0xf4000000007fffff

def z75 : W := mkw 0x8080170104004208 0x1d01002e02080084 0x00001e0000000040 0x0000003c00000000

def z76 : W := mkw 0x80001b2804005004 0x09000036500800a0 0x00001e0000000040 0x0000003c00000000

def z77 : W := mkw 0x2d04800010500003 0x025a09000020a000 0x0000000000000000 0x0000000000000000

def z78 : W := mkw 0x0000024236d47804 0x08000004846da8f0 0x000000003ffc7c03 0xd4000000007ff8f8

def z79 : W := mkw 0xfffffdbdc92b8003 0xf3fffffb7b925700 0xffffffffc003807c 0x2bffffffff800700

def z80 : W := mkw 0xf9c71f717ee2f691 0x2ff38e3ee2fdc5ed 0xfbc71ff1ffe3fff7 0xbff78e3fe3ffc7ff

def z81 : W := mkw 0x294d2000196b8001 0x02529a400032d700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z82 : W := mkw 0xffb49da980000000 0x73ff693b53000000 0xf3f81fc1c0000064 0x0be7f03f83800000

def z83 : W := mkw 0xfc00196a32d43804 0x09f80032d465a870 0x1c0001fe03fc1c38 0xc0380003fc07f838

def z84 : W := mkw 0x004102001c62d691 0x040082040038c5ad 0x000000003c63ff83 0x340000000078c7ff

def z85 : W := mkw 0xd23811c0a3812108 0x99a4702381470242 0x103801c003800020 0x8020700380070000

def z86 : W := mkw 0x004802402f836308 0x8c009004805f06c6 0x000000003f83e383 0xb4000000007f07c7

def z87 : W := mkw 0xd2b0158180000000 0x11a5602b03000000 0xf3f81fc1c0000064 0x0be7f03f83800000

def z88 : W := mkw 0x00d806c18d836300 0x0401b00d831b06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z89 : W := mkw 0x00124094c00005a0 0x000024812980000b 0x00000001c0000384 0x0000000003800007

def z90 : W := mkw 0x29cf2e735defffb1 0x26539e5ce6bbdfff 0xebc71e31ffffffd7 0xffd78e3c63ffffff

def z91 : W := mkw 0x8090158180000000 0x1101202b03000000 0x80001fc1c0000064 0x0100003f83800000

def z92 : W := mkw 0x526920002b2b8000 0x80a4d24000565700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z93 : W := mkw 0xd2fb77d7efafefa8 0x9da5f6efafdf5fdf 0xffffffffffffffff 0xffffffffffffffff

def z94 : W := mkw 0x00012002002c8ca0 0x0000024004005919 0x00000000007c1c00 0x400000000000f838

def z95 : W := mkw 0xffe79f395c62d691 0x77ffcf3e72b8c5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z96 : W := mkw 0x2945000018628001 0x02528a000030c500 0x6bc700003c638003 0x2ed78e000078c700

def z97 : W := mkw 0x7fefae317f7bd693 0xa6ffdf5c62fef7ad 0xfffffe31ffffffd7 0xfffffffc63ffffff

def z98 : W := mkw 0x01c706115c62d691 0x26038e0c22b8c5ad 0x03c70001fc63ff87 0x36078e0003f8c7ff

def z99 : W := mkw 0x29c70e737ef6fe95 0x2e538e1ce6fdedfd 0xebc71e31ffffffd7 0xffd78e3c63ffffff

def z100 : W := mkw 0x7fffeef7ffffffb3 0xa6ffffddefffffff 0xffffffffffffffff 0xffffffffffffffff

def z101 : W := mkw 0xfc001b6836d07004 0x09f80036d06da0e0 0xf0001fc03f806063 0x9de0003f807f00c0

def z102 : W := mkw 0x00124094c0000000 0x0000248129800000 0x9c3fe1ffc000003c 0x0b387fc3ff800000

def z103 : W := mkw 0x28000a2014405000 0x00500014402880a0 0xe8001e303c607c53 0x1dd0003c6078c0f8

def z104 : W := mkw 0xd0c017412e826200 0x0da1802e825d04c4 0xf3c01fc1ff83e3e7 0xbfe7803f83ff07c7

def z105 : W := mkw 0xd000134026806000 0x09a00026804d00c0 0xf0001fc03f806063 0x9de0003f807f00c0

def z106 : W := mkw 0xd2f017c1ae826308 0x9da5e02f835d04c6 0xe3c01fc1fc0063e5 0x11c7803f83f800c7

def z107 : W := mkw 0xff7ffbfefffffda7 0x8bfefff7fdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z108 : W := mkw 0x7f36c094c0000000 0x02fe6d8129800000 0xffffe1ffc000003c 0x0bffffc3ff800000

def z109 : W := mkw 0x00c306114c22c680 0x0401860c2298458d 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z110 : W := mkw 0x00820e3144005690 0x2401041c628800ad 0x80001e31c0007fd4 0x1100003c638000ff

def z111 : W := mkw 0x2d07c83c50609491 0x625a0f9078a0c129 0x0c07e03e00601c18 0x00180fc07c00c038

def z112 : W := mkw 0xfff7dfbddc62d691 0x77ffefbf7bb8c5ad 0xfffffffffc63ffff 0x3ffffffffff8c7ff

def z113 : W := mkw 0x2dc7ae315c7ad693 0x265b8f5c62b8f5ad 0xefc7fe31fc7fffd7 0x7fdf8ffc63f8ffff

def z114 : W := mkw 0xfc00196a00842800 0x01f80032d4010850 0xfc001ffe03fc7c7a 0xddf8003ffc07f8f8

def z115 : W := mkw 0x00c0040108020200 0x0401800802100404 0x03c00001c0038384 0x2207800003800707

def z116 : W := mkw 0x02f806818d034308 0x9405f00d031a0686 0xe3f81e01fc03e3c7 0x3fc7f03c03f807c7

def z117 : W := mkw 0x29860c3140000000 0x22530c1862800000 0xebc71e31c0000054 0x0bd78e3c63800000

def z118 : W := mkw 0x2c000a6a36d47804 0x08580014d46da8f0 0x0c00003e3ffc7c1b 0xd41800007c7ff8f8

def z119 : W := mkw 0xffb6dfbdd4405000 0x73ff6dbf7ba880a0 0xfffffffffc607c7f 0x1ffffffffff8c0f8

def z120 : W := mkw 0x80901feb84847b0c 0x1d01203fd70908f6 0x80001fffc0007ffc 0x1100003fff8000ff

def z121 : W := mkw 0x2dc7ce3d5c62d691 0x665b8f9c7ab8c5ad 0xefc7fe3ffc63ffdf 0x3fdf8ffc7ff8c7ff

def z122 : W := mkw 0x7b6d00003b638001 0x82f6da000076c700 0x7bff00003fe38003 0xaef7fe00007fc700

def z123 : W := mkw 0xd630d18c80000000 0x51ac61a319000000 0x1438e1ce00000028 0x002871c39c000000

def z124 : W := mkw 0x7ffda481bb7b830b 0x96fffb490376f706 0x7fffe001ffff8387 0xeeffffc003ffff07

def z125 : W := mkw 0x2d4da0003b7b8003 0x825a9b400076f700 0x0c07e0003fff8003 0xe4180fc0007fff00

def z126 : W := mkw 0xfffeddbdeb030000 0xf3fffdbb7bd60600 0xffffffffff83807f 0xafffffffffff0700

def z127 : W := mkw 0x02f806c1af836308 0x9c05f00d835f06c6 0x03f80001ff83e387 0xb607f00003ff07c7

def z128 : W := mkw 0x29df6ef7ddefffb1 0x2653beddefbbdfff 0xffffffffffffffff 0xffffffffffffffff

def z129 : W := mkw 0x00036014402884a0 0x000006c028805109 0x0007e00000000000 0x00000fc000000000

def z130 : W := mkw 0x0002001040000000 0x0000040020800000 0x88070031c0000014 0x0b100e0063800000

def z131 : W := mkw 0x004000003a520003 0x800080000074a400 0x000000003c000001 0x0000000000780000

def z132 : W := mkw 0x7c1b60d6f3fdada0 0x00f836c1ade7fb5b 0xfc3fe1ffffffffbf 0xfff87fc3ffffffff

def z133 : W := mkw 0xd09017c1a6806308 0x1da1202f834d00c6 0xf0001fc1ff8063e7 0x9de0003f83ff00c7

def z134 : W := mkw 0x0324800000000000 0x0206490000000000 0x03ffe00000000000 0x0207ffc000000000

def z135 : W := mkw 0x2c00082a10541804 0x005800105420a830 0x0c00003e007c1c18 0x401800007c00f838

def z136 : W := mkw 0x2d06c83c40000000 0x625a0d9078800000 0x0c07e03e00000018 0x00180fc07c000000

def z137 : W := mkw 0xfffedffdef836308 0xfffffdbffbdf06c6 0xffffffffff83e3ff 0xbfffffffffff07c7

def z138 : W := mkw 0x7f6480003a520003 0x82fec9000074a400 0x7fffe0003c000001 0x0affffc000780000

def z139 : W := mkw 0x52e806012f034200 0x84a5d00c025e0684 0xf3f81e01ff83e3c7 0xbfe7f03c03ff07c7

def z140 : W := mkw 0x0003001040208480 0x0000060020804109 0x88070031c063ff96 0x3f100e006380c7ff

def z141 : W := mkw 0xfff6ddbdfa520003 0xf3ffedbb7bf4a400 0xfffffffffc00007d 0x0bfffffffff80000

def z142 : W := mkw 0x0001000010609491 0x000002000020c129 0x0000000000601c00 0x000000000000c038

def z143 : W := mkw 0x01c4040108020211 0x2603880802100404 0x03c0000000000000 0x0007800000000000

def z144 : W := mkw 0x001860c6818d2920 0x000030c18d031a52 0x9438e1cfc39fe3ae 0xff2871c39f873fc7

def z145 : W := mkw 0x29c70c3158629691 0x26538e1862b0c52d 0x0bc70031c0639f94 0x22178e006380c73f

def z146 : W := mkw 0x29076836506c9cb1 0x22520ed06ca0d939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z147 : W := mkw 0x2bb6ccb5c0000000 0x72576d996b800000 0xebfffe31c0000054 0x0bd7fffc63800000

def z148 : W := mkw 0x29df6eb5dd6bd7b1 0x2653bedd6bbad7af 0xebfffe31fc63ffd7 0x3fd7fffc63f8c7ff

def z149 : W := mkw 0xd3fdb7c1afabe30b 0x9fa7fb6f835f57c6 0xf3ffffc1ff83e3e7 0xbfe7ffff83ff07c7

def z150 : W := mkw 0xfd06db7e76d47804 0x6bfa0db6fceda8f0 0xfc07fffe3ffc7c7b 0xddf80ffffc7ff8f8

def z151 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z152 : W := mkw 0x001240d6c0842da0 0x00002481ad81085b 0x800001ffc0007fbc 0x11000003ff8000ff

def z153 : W := mkw 0x29870e315460d691 0x26530e1c62a8c1ad 0x88071e31c0607fd4 0x11100e3c6380c0ff

def z154 : W := mkw 0x01c70e314c22d691 0x26038e1c629845ad 0x83c71e31c003ffd4 0x33078e3c638007ff

def z155 : W := mkw 0x001240d6c0842da0 0x00002481ad81085b 0x9c0001ffc3fc7fbe 0xdd380003ff87f8ff

def z156 : W := mkw 0x2d07e83c50788003 0x625a0fd078a0f100 0x0c07e03e007c0018 0x40180fc07c00f800

def z157 : W := mkw 0x02fb64d7c9afafa8 0x9405f6c9af935f5f 0x9fffe1ffc3ffffbe 0xff3fffc3ff87ffff

def z158 : W := mkw 0x0000004200842800 0x0000000084010850 0x140001ce039c0028 0xc02800039c073800

def z159 : W := mkw 0xd2f817c3af876b08 0x9da5f02f875f0ed6 0xfff81fffffffffff 0xfffff03fffffffff

def z160 : W := mkw 0x7f7fe0d6fbffada3 0x82feffc1adf7ff5b 0xffffe1ffffffffbf 0xffffffc3ffffffff

def z161 : W := mkw 0x0000024026806000 0x08000004804d00c0 0x000000003f806003 0x94000000007f00c0

def z162 : W := mkw 0x7f24800032500000 0x02fe49000064a000 0x7fffe0003ffc0003 0xceffffc0007ff800

def z163 : W := mkw 0xfef81fe9af836308 0x9dfdf03fd35f06c6 0xfff81fffff83e3ff 0xbffff03fffff07c7

def z164 : W := mkw 0x28410a201c62d691 0x045082144038c5ad 0xe8001e303c63ffd3 0x3dd0003c6078c7ff

def z165 : W := mkw 0xfc037b7e76fcfca4 0x09f806f6fcedf9f9 0xfc07fffe3ffc7c7b 0xddf80ffffc7ff8f8

def z166 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0x63fffe01c0000044 0x02c7fffc03800000

def z167 : W := mkw 0x00092000012985a0 0x000012400002530b 0x0000000000038380 0x2000000000000707

def z168 : W := mkw 0x036da000092b8003 0x8206db4000125700 0x1fffe00003ff8002 0xee3fffc00007ff00

def z169 : W := mkw 0x03efa411492b8693 0xa607df482292570d 0x03ffe001c0038384 0x2207ffc003800707

def z170 : W := mkw 0xfbb61db1c0000000 0x33f76c3b63800000 0xfbff1ff1c0000074 0x0bf7fe3fe3800000

def z171 : W := mkw 0x004102423ef6fe95 0x0c008204847dedfd 0x000000003fffff83 0xf4000000007fffff

def z172 : W := mkw 0xd2f877c7af8f6b28 0x9da5f0ef8f5f1ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z173 : W := mkw 0xfc125bfef6d47da4 0x09f824b7fdeda8fb 0xfc001ffffffc7fff 0xddf8003ffffff8ff

def z174 : W := mkw 0xfef81febbfd77b0c 0x9dfdf03fd77faef6 0xfff81fffffffffff 0xfffff03fffffffff

def z175 : W := mkw 0x004922423ffff807 0x88009244847ffff0 0x000000003ffffc03 0xf4000000007ffff8

def z176 : W := mkw 0x80001b6a36d47804 0x09000036d46da8f0 0x80001ffe3ffc7c7b 0xd500003ffc7ff8f8

def z177 : W := mkw 0x0003605640acaca0 0x000006c0ac815959 0x9c07e1fe03fc7c3a 0xdd380fc3fc07f8f8

def z178 : W := mkw 0xfc00192a10541804 0x01f800325420a830 0xfc001ffe007c1c78 0x49f8003ffc00f838

def z179 : W := mkw 0xfefb7fffffffffac 0x9dfdf6ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z180 : W := mkw 0x8000114a00842804 0x0900002294010850 0x000001ce00000028 0x000000039c000000

def z181 : W := mkw 0x7fefac317b7b8003 0xa2ffdf5862f6f700 0xfffffe31ffff8057 0xeffffffc63ffff00

def z182 : W := mkw 0x83b6ddbdc0000000 0x73076dbb7b800000 0x83ffffffc000007c 0x0307ffffff800000

def z183 : W := mkw 0xfbff1ff1ffe3f799 0xbff7fe3fe3ffc7ef 0xfbff1ff1ffe3fff7 0xbff7fe3fe3ffc7ff

def z184 : W := mkw 0x2904082010401011 0x2252081040208020 0x0000000000000000 0x0000000000000000

def z185 : W := mkw 0x2d07e83e402c8ca0 0x625a0fd07c805919 0x0c07e03e007c1c18 0x40180fc07c00f838

def z186 : W := mkw 0xd63811caa395290c 0x99ac702395472a52 0x143801ce039c0028 0xc02870039c073800

def z187 : W := mkw 0xfff6dfbddc425211 0x77ffedbf7bb884a4 0xfffffffffc00007d 0x0bfffffffff80000

def z188 : W := mkw 0xf8001b6036c07000 0x09f00036c06d80e0 0xf8001ff03fe07c73 0x9df0003fe07fc0f8

def z189 : W := mkw 0x526800002b030000 0x80a4d00000560600 0x73f800003f838003 0xaee7f000007f0700

def z190 : W := mkw 0x004920003b7b8003 0x800092400076f700 0x000000003fff8003 0xe4000000007fff00

def z191 : W := mkw 0x80925dbdc0000000 0x710124bb7b800000 0x80001fffc000007c 0x0100003fff800000

def z192 : W := mkw 0xfc00192800000000 0x01f8003250000000 0xfc001ffe00000078 0x09f8003ffc000000

def z193 : W := mkw 0xffa49f2936505004 0x7bff493e526ca0a0 0x63c01e003c000041 0x00c7803c00780000

def z194 : W := mkw 0x00800e2104005210 0x2401001c420800a4 0x00001e0000000040 0x0000003c00000000

def z195 : W := mkw 0x526920003b7b8003 0x80a4d2400076f700 0x73f800003fff8003 0xeee7f000007fff00

def z196 : W := mkw 0x0000000000000000 0x0000000000000000 0x8800003000607c12 0x1d1000006000c0f8

def z197 : W := mkw 0x28030a305460d480 0x0050061460a8c1a9 0xe8071e31fc63ffd7 0x3fd00e3c63f8c7ff

def z198 : W := mkw 0xfc001b2836505004 0x09f80036506ca0a0 0xfc001ffe3c000079 0x09f8003ffc780000

def z199 : W := mkw 0x2d07a83050789493 0x225a0f5060a0f129 0x0c07e030007c1c10 0x40180fc06000f838

def z200 : W := mkw 0xd2bb75d7c1adada0 0x11a576ebaf835b5b 0xffffffffc3fffffe 0xffffffffff87ffff

def z201 : W := mkw 0x80125bfec4847da4 0x090024b7fd8908fb 0x80001fffc0007ffc 0x1100003fff8000ff

def z202 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x800001ffc3ffffbe 0xf5000003ff87ffff

def z203 : W := mkw 0x7fffe495fb7b8003 0xf2ffffc92bf6f700 0x7fffe001ffff8007 0xeeffffc003ffff00

def z204 : W := mkw 0x00036016402c8ca0 0x000006c02c805919 0x0c07e03e007c1c18 0x40180fc07c00f838

def z205 : W := mkw 0x7f7fe094fb7b85a3 0x82feffc129f6f70b 0x7fffe001ffff8387 0xeeffffc003ffff07

def z206 : W := mkw 0x0082041140000690 0x240104082280000d 0x00000001c0000384 0x0000000003800007

def z207 : W := mkw 0x2906083040000000 0x22520c1060800000 0x0807003000000010 0x00100e0060000000

def z208 : W := mkw 0x28000a6214c47800 0x00500014c42988f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z209 : W := mkw 0x7fedae213f7bd213 0xa6ffdb5c427ef7a4 0x7ffffe003fff8043 0xeefffffc007fff00

def z210 : W := mkw 0x001800c081812100 0x0000300181030242 0x903801c1c383e3a6 0xbf207003838707c7

def z211 : W := mkw 0x29d74eb5dc62d691 0x2653ae9d6bb8c5ad 0xfffffffffc63ffff 0x3ffffffffff8c7ff

def z212 : W := mkw 0x001340d6c0a4ada0 0x00002681ad81495b 0x880701ffc063ffbe 0x3f100e03ff80c7ff

def z213 : W := mkw 0x0000020014405000 0x00000004002880a0 0x000000003c607c03 0x140000000078c0f8

def z214 : W := mkw 0x0009204201adada0 0x0000124084035b5b 0x0000000003ffff82 0xf40000000007ffff

def z215 : W := mkw 0x2d05a82a107c9807 0x025a0b505420f930 0x0c07e03e007c1c18 0x40180fc07c00f838

def z216 : W := mkw 0x7d4500003a728001 0x02fa8a000074e500 0x7fc700003fff8003 0xeeff8e00007fff00

def z217 : W := mkw 0x00134094c0208480 0x0000268129804109 0x9c3fe1ffc063ffbe 0x3f387fc3ff80c7ff

def z218 : W := mkw 0xffb6dffdc4806308 0x7fff6dbffb8900c6 0xffffffffc00063fc 0x1bffffffff8000c7

def z219 : W := mkw 0x0009204201adada0 0x0000124084035b5b 0x9c0001fe03ffffba 0xfd380003fc07ffff

def z220 : W := mkw 0xffb6ddffc0842800 0x73ff6dbbff810850 0xffffffffc3fc7c7e 0xdfffffffff87f8f8

def z221 : W := mkw 0x01c7041148228691 0x26038e082290450d 0x8bc70031c063ff96 0x3f178e006380c7ff

def z222 : W := mkw 0x0000020036505004 0x08000004006ca0a0 0x000000003c000001 0x0000000000780000

def z223 : W := mkw 0x2800082010401000 0x0050001040208020 0x0800003000601c10 0x001000006000c038

def z224 : W := mkw 0x7bef0e317f63d691 0xa6f7de1c62fec7ad 0xfbff1e31ffe3ffd7 0xbff7fe3c63ffc7ff

def z225 : W := mkw 0xffb4958180000000 0x13ff692b03000000 0xffffffc1c0000064 0x0bffffff83800000

def z226 : W := mkw 0x7c00000000000000 0x00f8000000000000 0x7c00000000000000 0x08f8000000000000

def z227 : W := mkw 0x001a60d6c18d2da0 0x000034c1ad831a5b 0x9438e1ffc39c7fbc 0xd12871c3ff8738ff

def z228 : W := mkw 0x80d817c1af836308 0x9d01b02f835f06c6 0x80001fc1ff83e3e7 0xb500003f83ff07c7

def z229 : W := mkw 0x7f24800000000000 0x02fe490000000000 0x63c0000000000000 0x00c7800000000000

def z230 : W := mkw 0xffffdffdffe3f799 0xffffffbffbffc7ef 0xffffffffffe3ffff 0xbfffffffffffc7ff

def z231 : W := mkw 0x001920c081a9a100 0x0000324181035342 0x9c3fe1c1c3ffe3a6 0xff387fc38387ffc7

def z232 : W := mkw 0x7f7de0c6bbffa923 0x82fefbc18d77ff52 0x7fffe1ce3fff802b 0xeeffffc39c7fff00

def z233 : W := mkw 0x0009200001298000 0x0000124000025300 0x1c3fe00003ff8002 0xee387fc00007ff00

def z234 : W := mkw 0xfeb01febb6d47804 0x19fd603fd76da8f0 0xfff81ffffffc7c7f 0xdffff03ffffff8f8

def z235 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x63ffe0003c038001 0x22c7ffc000780700

def z236 : W := mkw 0xfdc41f293e525215 0x2ffb883e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z237 : W := mkw 0x294d20003b7b8003 0x82529a400076f700 0x6bc700003fff8003 0xeed78e00007fff00

def z238 : W := mkw 0x527b60d6ebafada0 0x80a4f6c1add75f5b 0xffffe1ffffffffbf 0xffffffc3ffffffff

def z239 : W := mkw 0x001240d6c0842da0 0x00002481ad81085b 0x9c3fe1ffc0007fbc 0x1b387fc3ff8000ff

def z240 : W := mkw 0x004922422fafefa8 0x8c009244845f5fdf 0x000000003fffff83 0xf4000000007fffff

def z241 : W := mkw 0xffa49f6b36d47804 0x7bff493ed66da8f0 0xffc01ffe3ffc7c7b 0xddff803ffc7ff8f8

def z242 : W := mkw 0x004922403ffbe30b 0x8c009244807ff7c6 0x000000003fffe383 0xf4000000007fffc7

def z243 : W := mkw 0xd638f1ce818d2920 0x51ac71e39d031a52 0x1438e1ce039c0028 0xc02871c39c073800

def z244 : W := mkw 0xfc481b6a3fd77b0c 0x8df89036d47faef6 0xfc001ffe3ffffffb 0xfdf8003ffc7fffff

def z245 : W := mkw 0xd000134236d47804 0x09a00026846da8f0 0xf0001fc03ffc7c63 0xdde0003f807ff8f8

def z246 : W := mkw 0xfd071b7a76f4fc95 0x2bfa0e36f4ede9f9 0xfc071ffe3ffc7c7b 0xddf80e3ffc7ff8f8

def z247 : W := mkw 0x001000c080802100 0x0000200181010042 0x800001c1c00063a4 0x11000003838000c7

def z248 : W := mkw 0xffa49d2900000000 0x73ff493a52000000 0x63c01e0000000040 0x00c7803c00000000

def z249 : W := mkw 0x5628a00023190002 0x80ac514000463200 0x1438e000039c0000 0xc02871c000073800

def z250 : W := mkw 0x7feda6013f7bc203 0x86ffdb4c027ef784 0xfffffe01ffffe3c7 0xfffffffc03ffffc7

def z251 : W := mkw 0x5669a0003b7b8003 0x80acd3400076f700 0x1438e0003fff8003 0xe42871c0007fff00

def z252 : W := mkw 0xfffffdbdfb7b8003 0xf3fffffb7bf6f700 0xffffffffffff807f 0xefffffffffffff00

def z253 : W := mkw 0xd2b017c184806308 0x1da5602f830900c6 0xf3f81fc1c00063e4 0x1be7f03f838000c7

def z254 : W := mkw 0x80925dffc0842da0 0x710124bbff81085b 0x80001fffc0007ffc 0x1100003fff8000ff

def z255 : W := mkw 0x0080040100000000 0x0001000802000000 0xe3c01e01c0000044 0x0bc7803c03800000

def z256 : W := mkw 0x005b62d6ddefffb1 0x0400b6c5adbbdfff 0x9c3fe1ffffffffbf 0xff387fc3ffffffff

def z257 : W := mkw 0xfd06d93c40000000 0x63fa0db278800000 0xfc07fffe00000078 0x09f80ffffc000000

def z258 : W := mkw 0x7c09200033798000 0x00f812400066f300 0x7c3fe0003fff8003 0xeef87fc0007fff00

def z259 : W := mkw 0xffb7ddbdd0609491 0x73ff6fbb7ba0c129 0xffffffffc0601c7c 0x0bffffffff80c038

def z260 : W := mkw 0x00c20e314c025690 0x2401841c629804ad 0xe3c01e31fc03ffd7 0x3fc7803c63f807ff

def z261 : W := mkw 0x28820e3154405690 0x2451041c62a880ad 0xe8001e31fc607fd7 0x1dd0003c63f8c0ff

def z262 : W := mkw 0x00136096c02c8ca0 0x000026c12d805919 0x9c3fe1ffc07c1c3c 0x4b387fc3ff80f838

def z263 : W := mkw 0x80821f7b44847e94 0x2d01043ef68908fd 0x80001fffc0007ffc 0x1100003fff8000ff

def z264 : W := mkw 0x2907083050609491 0x22520e1060a0c129 0x88070031c063ff96 0x3f100e006380c7ff

def z265 : W := mkw 0x7f6daa203f7bd003 0x82fedb54407ef7a0 0xfffffe303ffffc53 0xfffffffc607ffff8

def z266 : W := mkw 0x7fefa4117b7b8693 0xa6ffdf4822f6f70d 0x7fffe001ffff8387 0xeeffffc003ffff07

def z267 : W := mkw 0x0000000000000000 0x0000000000000000 0x80000001c003e386 0x3f000000038007c7

def z268 : W := mkw 0x2c00082810501004 0x005800105020a020 0x0000000000000000 0x0000000000000000

def z269 : W := mkw 0x0000024236d47804 0x08000004846da8f0 0x9c0001fe3ffc7c3b 0xdd380003fc7ff8f8

def z270 : W := mkw 0xff6db3403ffbe003 0x8bfedb66807ff7c0 0xffffffc03fffe063 0xffffffff807fffc0

def z271 : W := mkw 0x009b6ef7c5adffb0 0x240136ddef8b5bff 0x9c3fffffc3fffffe 0xff387fffff87ffff

def z272 : W := mkw 0x80d017c18c826308 0x1d01a02f831904c6 0xe3c01fc1fc03e3e7 0x3fc7803f83f807c7

def z273 : W := mkw 0xfc001b2836505004 0x09f80036506ca0a0 0xe8001e303c607c53 0x1dd0003c6078c0f8

def z274 : W := mkw 0xd23871c6a38d2928 0x99a470e38d471a52 0x1438e1ce039c0028 0xc02871c39c073800

def z275 : W := mkw 0x02e0040108020208 0x9405c00802100404 0x03c0000000000000 0x0007800000000000

def z276 : W := mkw 0x7f6fa8307b7b9493 0xa2fedf5060f6f729 0x7fffe0303fff9c13 0xeeffffc0607fff38

def z277 : W := mkw 0xfdc41f6b3ed67a15 0x2ffb883ed67dacf4 0xffc01ffe3ffc7c7b 0xddff803ffc7ff8f8

def z278 : W := mkw 0x7f24800000000000 0x02fe490000000000 0x7fffe00000000000 0x0affffc000000000

def z279 : W := mkw 0x80001b6a04847804 0x09000036d40908f0 0x80001ffe00007c78 0x1100003ffc0000f8

def z280 : W := mkw 0x001920c281adada0 0x0000324185035b5b 0x903801c1c3ffffa6 0xff2070038387ffff

def z281 : W := mkw 0x7f6580003a728003 0x82fecb000074e500 0x6bc700003c638003 0x2ed78e000078c700

def z282 : W := mkw 0x29c40e211c425211 0x2653881c423884a4 0x63c01e003c000041 0x00c7803c00780000

def z283 : W := mkw 0xfbfd17c1bfe3e309 0x9ff7fa2f837fc7c6 0xfbff1fc1ffe3e3e7 0xbff7fe3f83ffc7c7

def z284 : W := mkw 0xd2b25dbdc0000000 0x71a564bb7b800000 0xf3f81fffc000007c 0x0be7f03fff800000

def z285 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x803fe1ffc003ffbc 0x33007fc3ff8007ff

def z286 : W := mkw 0x001b6094c12985a0 0x000036c12982530b 0x1c3fe001c3ff8386 0xee387fc00387ff07

def z287 : W := mkw 0x28c00e211c425200 0x0451801c423884a4 0xebc01e31fc63ffd7 0x3fd7803c63f8c7ff

def z288 : W := mkw 0x7f6fe83c7b7b8003 0xe2fedfd078f6f700 0x7fffe03e3fff801b 0xeeffffc07c7fff00

def z289 : W := mkw 0xffffffffefafefa8 0xffffffffffdf5fdf 0xffffffffffffffff 0xffffffffffffffff

def z290 : W := mkw 0xd400114a22942804 0x09a8002294452850 0x9c0001fe03fc7c3a 0xdd380003fc07f8f8

def z291 : W := mkw 0x00492000092b8003 0x8000924000125700 0x0000000000038000 0x2000000000000700

def z292 : W := mkw 0x2bff0eb1dd63d799 0xb657fe1d63bac7af 0xebff1e31fc63ffd7 0x3fd7fe3c63f8c7ff

def z293 : W := mkw 0x809257d7c4846fa8 0x1d0124afaf8908df 0x80001fffc0007ffc 0x1100003fff8000ff

def z294 : W := mkw 0xd6f8b7c1af9b630a 0x9dadf16f835f36c6 0xf7f8ffc1ff9fe3e7 0xffeff1ff83ff3fc7

def z295 : W := mkw 0xd000114022802000 0x09a0002280450040 0x100001c003800020 0x8020000380070000

def z296 : W := mkw 0xffb6ddffe2942804 0x7bff6dbbffc52850 0xffffffffc39c007c 0xcbffffffff873800

def z297 : W := mkw 0xd400134a36d47804 0x09a80026946da8f0 0x140001ce3ffc7c2b 0xd42800039c7ff8f8

def z298 : W := mkw 0xff7df18cbb7b8003 0xd3fefbe31976f700 0x7fffe1ce3fff802b 0xeeffffc39c7fff00

def z299 : W := mkw 0xd2f01781ae024208 0x9da5e02f035c0484 0xf3f81fc1fc000065 0x0be7f03f83f80000

def z300 : W := mkw 0xd23b71d6e3adada8 0x99a476e3adc75b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z301 : W := mkw 0x001b60d4c1a9a5a0 0x000036c1a983534b 0x903fe1c1c383e3a6 0xbf207fc3838707c7

def z302 : W := mkw 0x001b00d0c1a1a580 0x00003601a183434b 0x983f01f1c3e3ffb6 0xbf307e03e387c7ff

def z303 : W := mkw 0xffedb7013f7bc20b 0x9fffdb6e027ef784 0x7ffffe003fff8043 0xeefffffc007fff00

def z304 : W := mkw 0x5668a0002b1b0002 0x80acd14000563600 0x77f8e0003f9f8003 0xeeeff1c0007f3f00

def z305 : W := mkw 0xd2fb17d1efa3e788 0x9da5f62fa3df47cf 0xfbff1ff1ffe3fff7 0xbff7fe3fe3ffc7ff

def z306 : W := mkw 0x03ffe495c92b8003 0xf207ffc92b925700 0x03ffe001c0038004 0x2207ffc003800700

def z307 : W := mkw 0xffb7ddbdc0208480 0x73ff6fbb7b804109 0xffffffffc063fffe 0x3fffffffff80c7ff

def z308 : W := mkw 0x0400a00000180002 0x0008014000003000 0x0400e000001c0000 0x400801c000003800

def z309 : W := mkw 0x0041000008228691 0x040082000010450d 0x0000000000038380 0x2000000000000707

def z310 : W := mkw 0x7dc70e317e72d691 0x26fb8e1c62fce5ad 0xffc71e31ffffffd7 0xffff8e3c63ffffff

def z311 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0x63c71e01fc0383c5 0x22c78e3c03f80707

def z312 : W := mkw 0x000b205241adada0 0x00001640a4835b5b 0x88070031c3ffff96 0xff100e006387ffff

def z313 : W := mkw 0xd2f81febaf877b0c 0x9da5f03fd75f0ef6 0xf3f81fffff83ffff 0xbfe7f03fffff07ff

def z314 : W := mkw 0x29860e3144005690 0x26530c1c628800ad 0xebc71e31c0007fd4 0x1bd78e3c638000ff

def z315 : W := mkw 0x036da0003b7b8003 0x8206db400076f700 0x03ffe0003fff8003 0xe607ffc0007fff00

def z316 : W := mkw 0x001b6094c12985a0 0x000036c12982530b 0x9c3fe1ffc00383bc 0x2b387fc3ff800707

def z317 : W := mkw 0x29964cb5c0000000 0x22532c996b800000 0xffffffffc000007c 0x0bffffffff800000

def z318 : W := mkw 0x0010408480000000 0x0000208109000000 0x1438e1ce00000028 0x002871c39c000000

def z319 : W := mkw 0xd2b25595c0000000 0x11a564ab2b800000 0xffffffffc000007c 0x0bffffffff800000

def z320 : W := mkw 0x000b201041298480 0x0000164020825309 0x9c3fe031c3ffff96 0xff387fc06387ffff

def z321 : W := mkw 0xfcc01f6b3ed67a04 0x0df9803ed67dacf4 0xffc01fffffffffff 0xffff803fffffffff

def z322 : W := mkw 0x0000082a00041804 0x0000001054000830 0x0000003e00001c18 0x000000007c000038

def z323 : W := mkw 0x0080060104004200 0x0401000c02080084 0x80001e01c00063c4 0x1100003c038000c7

def z324 : W := mkw 0xff249b6a36d47804 0x0bfe4936d46da8f0 0xfffffffe3ffc7c7b 0xdffffffffc7ff8f8

def z325 : W := mkw 0xffb6ddffc0842da0 0x73ff6dbbff81085b 0xffffffffc0007ffc 0x1bffffffff8000ff

def z326 : W := mkw 0x0002083040001490 0x2000041060800029 0x0000003000001c10 0x0000000060000038

def z327 : W := mkw 0x00c006010c024200 0x0401800c02180484 0x63c01e003c000041 0x00c7803c00780000

def z328 : W := mkw 0x299f6cf7c1adada0 0x22533ed9ef835b5b 0xffffffffc3fffffe 0xffffffffff87ffff

def z329 : W := mkw 0x0008200023190002 0x8000104000463200 0x00000000039c0000 0xc000000000073800

def z330 : W := mkw 0x0107001040208491 0x22020e0020804109 0x0007000000000000 0x00000e0000000000

def z331 : W := mkw 0x0000004222942804 0x0800000084452850 0x00000000039c0000 0xc000000000073800

def z332 : W := mkw 0xd2f81781af034308 0x9da5f02f035e0686 0x63f81e01fc0383c5 0x22c7f03c03f80707

def z333 : W := mkw 0xd2fb77d5efabe7a8 0x9da5f6efabdf57cf 0xf3ffffc1ff83e3e7 0xbfe7ffff83ff07c7

def z334 : W := mkw 0x03f7c495c8228691 0x7607ef892b90450d 0x03ffe001c0038384 0x2207ffc003800707

def z335 : W := mkw 0xfeb01da980000000 0x11fd603b53000000 0xfff81fffc000007c 0x0bfff03fff800000

def z336 : W := mkw 0xff7db1c0bbfba10b 0x9bfefb638177f742 0x7fffe1c03fff8023 0xeeffffc3807fff00

def z337 : W := mkw 0xfef817c1bfd36308 0x9dfdf02f837fa6c6 0xfff81fc1ffffe3e7 0xfffff03f83ffffc7

def z338 : W := mkw 0xfc001b6826806000 0x09f80036d04d00c0 0xfc001ffe3f80607b 0x9df8003ffc7f00c0

def z339 : W := mkw 0x0000000200040800 0x0000000004000810 0x0c00003e007c1c18 0x401800007c00f838

def z340 : W := mkw 0xffa49d2900000000 0x73ff493a52000000 0xffc01ffe00000078 0x09ff803ffc000000

def z341 : W := mkw 0x2dc70e3b5c76de95 0x265b8e1c76b8edbd 0xefc71e3ffc7fffdf 0x7fdf8e3c7ff8ffff

def z342 : W := mkw 0x80925dbdc0000000 0x710124bb7b800000 0x9c3fffffc000007c 0x0b387fffff800000

def z343 : W := mkw 0x7f6da0423bffa803 0x82fedb408477ff50 0xffffe1fe3ffffc3b 0xffffffc3fc7ffff8

def z344 : W := mkw 0x82f817c18d836308 0x9d05f02f831b06c6 0x83f81fc1c003e3e4 0x3307f03f838007c7

def z345 : W := mkw 0xfffdb581bb7b8003 0x93fffb6b0376f700 0xffffffc1ffff8067 0xefffffff83ffff00

def z346 : W := mkw 0x0002001040000480 0x0000040020800009 0x80000031c0007f94 0x11000000638000ff

def z347 : W := mkw 0xd400110800000000 0x01a8002210000000 0x140001ce00000028 0x002800039c000000

def z348 : W := mkw 0x80801d2900000000 0x7101003a52000000 0x00001e0000000040 0x0000003c00000000

def z349 : W := mkw 0x7f6480003a520003 0x82fec9000074a400 0x7fc000003ffc0003 0xccff8000007ff800

def z350 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0x6bc71e303c601c51 0x00d78e3c6078c038

def z351 : W := mkw 0xffe497013e52420b 0x9fffc92e027ca484 0x63c01e003c000041 0x00c7803c00780000

def z352 : W := mkw 0x00924ef7c4847fb0 0x2401249def8908ff 0x80001fffc0007ffc 0x1100003fff8000ff

def z353 : W := mkw 0x29d74ef7dce6ffb1 0x2653ae9defb9cdff 0xebc71ffffc63ffff 0x3fd78e3ffff8c7ff

def z354 : W := mkw 0xd000134226846800 0x09a00026844d08d0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z355 : W := mkw 0x809817c185816308 0x1d01302f830b02c6 0x90381fc1c383e3e6 0xbf20703f838707c7

def z356 : W := mkw 0xffff1ffbfff7ff9d 0xbffffe3ff7ffefff 0xffff1fffffffffff 0xfffffe3fffffffff

def z357 : W := mkw 0x7c00082a32541804 0x00f800105464a830 0x7c00003e3ffc1c1b 0xccf800007c7ff838

def z358 : W := mkw 0xfbff7ff7ffefffb9 0xbff7feffefffdfff 0xffffffffffffffff 0xffffffffffffffff

def z359 : W := mkw 0xffb7fdbdd0788003 0x73ff6ffb7ba0f100 0xffffffffc07c007c 0x4bffffffff80f800

def z360 : W := mkw 0x001b62d6f7fdfda4 0x080036c5adeffbfb 0x9c3fe1ffffffffbf 0xff387fc3ffffffff

def z361 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0xe0001ffe3c007c79 0x11c0003ffc7800f8

def z362 : W := mkw 0xd632d19cc0000000 0x51ac65a339800000 0x9c3fe1ffc000003c 0x0b387fc3ff800000

def z363 : W := mkw 0x004002001c425211 0x04008004003884a4 0x000000003c000001 0x0000000000780000

def z364 : W := mkw 0x29c50e211c62d211 0x26538a1c4238c5a4 0x6bc71e003c638043 0x2ed78e3c0078c700

def z365 : W := mkw 0xd3ff17d1efa3e799 0xbfa7fe2fa3df47cf 0xf3ff1fc1ff83e3e7 0xbfe7fe3f83ff07c7

def z366 : W := mkw 0x0000000210541804 0x000000000420a830 0x00000000007c1c00 0x400000000000f838

def z367 : W := mkw 0x294502001c62d691 0x06528a040038c5ad 0x6bc700003c63ff83 0x3ed78e000078c7ff

def z368 : W := mkw 0xd2b017c1a6806000 0x19a5602f834d00c0 0xf3f81fc1ff806067 0x9fe7f03f83ff00c0

def z369 : W := mkw 0x004922003f7bd693 0x84009244007ef7ad 0x000000003fffff83 0xf4000000007fffff

def z370 : W := mkw 0x29c7041158628691 0x26538e0822b0c50d 0x6bc70001fc638387 0x2ed78e0003f8c707

def z371 : W := mkw 0x00c806412f836308 0x8c01900c825f06c6 0xe3c01e01ff83e3c7 0xbfc7803c03ff07c7

def z372 : W := mkw 0xd04813402f836308 0x8da09026805f06c6 0xf0001fc03f83e3e3 0xbde0003f807f07c7

def z373 : W := mkw 0x03a4840100000000 0x7207490802000000 0x03c0000000000000 0x0007800000000000

def z374 : W := mkw 0xd01b73d6e7adeda0 0x09a036e7adcf5bdb 0xfc3fffffffffffff 0xfff87fffffffffff

def z375 : W := mkw 0xff36d9bcc0000000 0x73fe6db379800000 0x1c3fe1fe00000038 0x00387fc3fc000000

def z376 : W := mkw 0xfffc97c1af836308 0x9ffff92f835f06c6 0xffffffc1ff83e3e7 0xbfffffff83ff07c7

def z377 : W := mkw 0xffe49d293a520003 0xf3ffc93a5274a400 0x63c01e003c000041 0x00c7803c00780000

def z378 : W := mkw 0x01c706114c22c691 0x26038e0c2298458d 0xe3c71e01fc03e3c7 0x3fc78e3c03f807c7

def z379 : W := mkw 0x7c00000032500000 0x00f800000064a000 0x600000003c000001 0x00c0000000780000

def z380 : W := mkw 0x0001200010788003 0x000002400020f100 0x00000000007c0000 0x400000000000f800

def z381 : W := mkw 0x03ff0491c9238799 0xb607fe092392470f 0x03ff0001c0038384 0x2207fe0003800707

def z382 : W := mkw 0x02fb6495c92b87a8 0x9405f6c92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z383 : W := mkw 0xfc411b6a3ef6fe95 0x0df88236d47dedfd 0xfc001ffe3ffffffb 0xfdf8003ffc7fffff

def z384 : W := mkw 0x0009224237fdfda4 0x08001244846ffbfb 0x000000003fffff83 0xf4000000007fffff

def z385 : W := mkw 0x0003001040208480 0x0000060020804109 0x0807003000601c10 0x00100e006000c038

def z386 : W := mkw 0x001800c081812100 0x0000300181030242 0x103801c003800020 0x8020700380070000

def z387 : W := mkw 0xffa6dd3d40000000 0x73ff4dba7a800000 0x6fc7fe3e00000058 0x00df8ffc7c000000

def z388 : W := mkw 0x0002401640040ca0 0x000004802c800819 0x0000003e00001c18 0x000000007c000038

def z389 : W := mkw 0xa9965dbdc0000000 0x73532cbb7b800000 0xebc71fffc000007c 0x0bd78e3fff800000

def z390 : W := mkw 0x001360d6c0acada0 0x000026c1ad81595b 0x8c07e1ffc07c7fbc 0x51180fc3ff80f8ff

def z391 : W := mkw 0xad96ddbdc0000000 0x735b2dbb7b800000 0x8c07ffffc000007c 0x01180fffff800000

def z392 : W := mkw 0xd0001b6a26847804 0x09a00036d44d08f0 0xf0001ffe3f807c7b 0x9de0003ffc7f00f8

def z393 : W := mkw 0xff6db14a3bffa807 0x8bfedb629477ff50 0x7fffe1ce3fff802b 0xeeffffc39c7fff00

def z394 : W := mkw 0xac001b6a14d47804 0x09580036d429a8f0 0x8c001ffe007c7c78 0x5118003ffc00f8f8

def z395 : W := mkw 0xfffdbfebbffffb0f 0x9ffffb7fd77ffff6 0xffffffffffffffff 0xffffffffffffffff

def z396 : W := mkw 0x0008000001010000 0x0000100000020200 0x1038000003838002 0xae20700000070700

def z397 : W := mkw 0x0364800008020003 0x8206c90000100400 0x03c0000000000000 0x0007800000000000

def z398 : W := mkw 0x00036016402c8ca0 0x000006c02c805919 0x8c07e03fc07fff9e 0x7f180fc07f80ffff

def z399 : W := mkw 0xfc00192832500000 0x01f800325064a000 0xfc001ffe3ffc007b 0xcdf8003ffc7ff800

def z400 : W := mkw 0x29c70c3148228691 0x26538e186290450d 0xebc71e31c00383d4 0x2bd78e3c63800707

def z401 : W := mkw 0x2944000018420001 0x0252880000308400 0x63c000003c000001 0x00c7800000780000

def z402 : W := mkw 0x0400000a00140804 0x0008000014002810 0x0400000e001c0008 0x400800001c003800

def z403 : W := mkw 0xfbe41f213e425219 0xbff7c83e427c84a4 0x63c01e003c000041 0x00c7803c00780000

def z404 : W := mkw 0xd2f917c1bfe3f799 0x9da5f22f837fc7ef 0xf3f81fc1ffe3ffe7 0xbfe7f03f83ffc7ff

def z405 : W := mkw 0x2d07e016507c8ca3 0x025a0fc02ca0f919 0x0c07e03e007c1c18 0x40180fc07c00f838

def z406 : W := mkw 0x004920003b7b8003 0x800092400076f700 0x1c3fe0003fff8003 0xee387fc0007fff00

def z407 : W := mkw 0x0040000008020000 0x0000800000100400 0x63c000003c038003 0x2ec7800000780700

def z408 : W := mkw 0x0048000009030308 0x8400900000120606 0x0000000000038380 0x2000000000000707

def z409 : W := mkw 0x2bf7ceb5dc62d691 0x7657ef9d6bb8c5ad 0xebfffe31fc63ffd7 0x3fd7fffc63f8c7ff

def z410 : W := mkw 0xd230118080000000 0x11a4602301000000 0x103801c000000020 0x0020700380000000

def z411 : W := mkw 0xffe49f291c425211 0x77ffc93e523884a4 0x63c01e003c000041 0x00c7803c00780000

def z412 : W := mkw 0xffb6ddbdf2500000 0x73ff6dbb7be4a000 0xfffffffffffc007f 0xcffffffffffff800

def z413 : W := mkw 0xfc00114a32d42804 0x09f800229465a850 0x7c0001ce3ffc002b 0xccf800039c7ff800

def z414 : W := mkw 0x29840c2100000000 0x2253081842000000 0x63c01e0000000040 0x00c7803c00000000

def z415 : W := mkw 0xfc001b2814405000 0x01f80036502880a0 0xfc001ffe3c607c7b 0x1df8003ffc78c0f8

def z416 : W := mkw 0x7f6c80002b030000 0x82fed90000560600 0x7fffe0003f838003 0xaeffffc0007f0700

def z417 : W := mkw 0x004302105c62d691 0x0400860420b8c5ad 0x88070031fc63ff97 0x3f100e0063f8c7ff

def z418 : W := mkw 0xffefbf7b7ffffe97 0xafffdf7ef6fffffd 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0x0008004023812108 0x8800100080470242 0x0000000003800000 0x8000000000070000

def z420 : W := mkw 0x28000a6236d47804 0x08500014c46da8f0 0xe8001e303ffc7c53 0xddd0003c607ff8f8

def z421 : W := mkw 0x7f6da2423ffff807 0x8afedb44847ffff0 0x7fffe0003ffffc03 0xfeffffc0007ffff8

def z422 : W := mkw 0x2c00082800000000 0x0058001050000000 0x0c00003e00000018 0x001800007c000000

def z423 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x1c3fe1fe03fc1c38 0xc0387fc3fc07f838

def z424 : W := mkw 0x03fec495c9030308 0xf607fd892b920606 0x03ffe001c0038384 0x2207ffc003800707

def z425 : W := mkw 0x2d04800000000000 0x025a090000000000 0x0c07e00000000000 0x00180fc000000000

def z426 : W := mkw 0x809b77d7c5adefa8 0x1d0136efaf8b5bdf 0x9c3fffffc3fffffe 0xff387fffff87ffff

def z427 : W := mkw 0xffb6ddbfd0541804 0x73ff6dbb7fa0a830 0xffffffffc07c1c7c 0x4bffffffff80f838

def z428 : W := mkw 0x2947083058629491 0x22528e1060b0c529 0x6bc700303c639c13 0x2ed78e006078c738

def z429 : W := mkw 0xd000110000000000 0x01a0002200000000 0xf0001fc000000060 0x09e0003f80000000

def z430 : W := mkw 0x03bfe4d7c1adada0 0x72077fc9af835b5b 0x9fffe1ffc3ffffbe 0xff3fffc3ff87ffff

def z431 : W := mkw 0x00830e314420d690 0x2401061c628841ad 0x88071e31c063ffd6 0x3f100e3c6380c7ff

def z432 : W := mkw 0xfc821f7b76d47e94 0x2df9043ef6eda8fd 0xfc001ffffffc7fff 0xddf8003ffffff8ff

def z433 : W := mkw 0xfe381beab7d5790c 0x99fc7037d56faaf2 0xfc381ffe3ffc7c7b 0xddf8703ffc7ff8f8

def z434 : W := mkw 0x52f80481ab030308 0x94a5f00903560606 0x73f80001ff838387 0xaee7f00003ff0707

def z435 : W := mkw 0xd638d1cca3812108 0xd9ac71a399470242 0x1438e1ce03800028 0x802871c39c070000

def z436 : W := mkw 0xfffff7d7ffffefab 0x9fffffefafffffdf 0xffffffffffffffff 0xffffffffffffffff

def z437 : W := mkw 0xd4001b6a26947804 0x09a80036d44d28f0 0x94001ffe039c7c78 0xd128003ffc0738f8

def z438 : W := mkw 0xffffbff1fffbf79b 0xbfffff7fe3fff7ef 0xfffffff1fffffff7 0xffffffffe3ffffff

def z439 : W := mkw 0x29070a305460d491 0x22520e1460a8c1a9 0xe8071e303c607c53 0x1dd00e3c6078c0f8

def z440 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0x73f81fc03f800061 0x80e7f03f807f0000

def z441 : W := mkw 0xfff6dfbdee024208 0xffffedbf7bdc0484 0xfffffffffc00007d 0x0bfffffffff80000

def z442 : W := mkw 0xffbefdbde3190002 0xf3ff7dfb7bc63200 0xffffffffc39c007c 0xcbffffffff873800

def z443 : W := mkw 0xd41871cea39d2924 0x09a830e39d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z444 : W := mkw 0xd2f017818c024200 0x15a5e02f03180484 0xf3f81fc1fc03e3e7 0x3fe7f03f83f807c7

def z445 : W := mkw 0x7f26c83c40000000 0x62fe4d9078800000 0x7fffe03e00000018 0x0affffc07c000000

def z446 : W := mkw 0xd628b14a239d2806 0x89ac516294473a50 0x1438e1ce039c0028 0xc02871c39c073800

def z447 : W := mkw 0x7fe78e315c62d691 0x26ffcf1c62b8c5ad 0xfffffe31fc63ffd7 0x3ffffffc63f8c7ff

def z448 : W := mkw 0xd6b2ddbdc0000000 0x71ad65bb7b800000 0x9438ffffc000007c 0x012871ffff800000

def z449 : W := mkw 0x7f6fe0167b7f8ca3 0x82fedfc02cf6ff19 0x7fffe03e3fff9c1b 0xeeffffc07c7fff38

def z450 : W := mkw 0x005802c0af836308 0x8c00b005815f06c6 0x903801c1ff83e3a7 0xbf20700383ff07c7

def z451 : W := mkw 0xffb6dfbdc4005690 0x77ff6dbf7b8800ad 0xffffffffc0007ffc 0x1bffffffff8000ff

def z452 : W := mkw 0xff649b283e525007 0x8bfec936507ca4a0 0x63c01e003c000041 0x00c7803c00780000

def z453 : W := mkw 0x29c60e315c425211 0x26538c1c62b884a4 0xebc71e31fc000055 0x0bd78e3c63f80000

def z454 : W := mkw 0x001960c681ada920 0x000032c18d035b52 0x1c3fe1ce03ff802a 0xee387fc39c07ff00

def z455 : W := mkw 0x0400c00c00000000 0x4008018018000000 0x0400e00e00000008 0x000801c01c000000

def z456 : W := mkw 0xfff7dffffef6fe95 0x7fffefbffffdedfd 0xffffffffffffffff 0xffffffffffffffff

def z457 : W := mkw 0xd6f8d7cdaf836308 0xddadf1af9b5f06c6 0xf7f8ffcfff83e3ef 0xbfeff1ff9fff07c7

def z458 : W := mkw 0xd620910800000000 0x51ac412210000000 0x0000000000000000 0x0000000000000000

def z459 : W := mkw 0x29df0ef1dde3f791 0x2653be1de3bbc7ef 0xfbff1ff1ffe3fff7 0xbff7fe3fe3ffc7ff

def z460 : W := mkw 0xd220110022000008 0x99a4402200440000 0x0000000000000000 0x0000000000000000

def z461 : W := mkw 0x526000002a020000 0x80a4c00000540400 0x63c000003c000001 0x00c7800000780000

def z462 : W := mkw 0xfef81fe9bfd3730c 0x9dfdf03fd37fa6e6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z463 : W := mkw 0x7f6ca0003b5b0003 0x82fed9400076b600 0x77f8e0003f9c0001 0xc0eff1c0007f3800

def z464 : W := mkw 0x037fe0d6c9afada3 0x8206ffc1ad935f5b 0x9fffe1ffc3ffffbe 0xff3fffc3ff87ffff

def z465 : W := mkw 0x00c106011c62d691 0x0401820c0238c5ad 0xe3c01e01fc63ffc7 0x3fc7803c03f8c7ff

def z466 : W := mkw 0x526802402f836308 0x8ca4d004805f06c6 0x73f800003f83e383 0xbee7f000007f07c7

def z467 : W := mkw 0xd3fed7d5ef836308 0xffa7fdafabdf06c6 0xf3ffffc1ff83e3e7 0xbfe7ffff83ff07c7

def z468 : W := mkw 0x7f6da0423bffada3 0x82fedb408477ff5b 0x7fffe0003fffff83 0xfeffffc0007fffff

def z469 : W := mkw 0x295f60d6d9efada1 0x0252bec1adb3df5b 0xffffe1ffffffffbf 0xffffffc3ffffffff

def z470 : W := mkw 0x7fe48e213e525213 0xa6ffc91c427ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z471 : W := mkw 0xd27811c0ab832108 0x99a4f02381570642 0x73f801c03f838023 0xaee7f003807f0700

def z472 : W := mkw 0xfd05bb6a36fcf807 0x0bfa0b76d46df9f0 0xfc07fffe3ffc7c7b 0xddf80ffffc7ff8f8

def z473 : W := mkw 0x7f6fa0107b7b8483 0x82fedf4020f6f709 0xffffe031ffffff97 0xffffffc063ffffff

def z474 : W := mkw 0x001040c680842920 0x000020818d010852 0x000001ce00000028 0x000000039c000000

def z475 : W := mkw 0xffb6dffde6806000 0x7bff6dbffbcd00c0 0xffffffffff80607f 0x9fffffffffff00c0

def z476 : W := mkw 0x0000004200842800 0x0000000084010850 0x0000000003fc7c02 0xd40000000007f8f8

def z477 : W := mkw 0x03bfe495c12985a0 0x72077fc92b82530b 0x03ffe001c0038384 0x2207ffc003800707

def z478 : W := mkw 0x7f2da00033798003 0x82fe5b400066f300 0x1c3fe00003fc0000 0xc0387fc00007f800

def z479 : W := mkw 0x00db66d7cdafefa0 0x0401b6cdaf9b5fdf 0xffffffffffffffff 0xffffffffffffffff

def z480 : W := mkw 0x5638e0c6a39d2922 0x80ac71c18d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z481 : W := mkw 0x00820c3140000000 0x2001041862800000 0x80001e31c0000054 0x0100003c63800000

def z482 : W := mkw 0x29870c3140208480 0x22530e1862804109 0xebc71e31c063ffd6 0x3fd78e3c6380c7ff

def z483 : W := mkw 0xa9d71ff1dce2f799 0x3f53ae3fe3b9c5ef 0xebc71ff1fc63fff7 0x3fd78e3fe3f8c7ff

def z484 : W := mkw 0x7fe78e317e72d693 0xa6ffcf1c62fce5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z485 : W := mkw 0xff649b6a3ed67807 0x8bfec936d47dacf0 0xffc01ffe3ffc7c7b 0xddff803ffc7ff8f8

def z486 : W := mkw 0x563be0d6e3bdada2 0x80ac77c1adc77b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z487 : W := mkw 0x5220000000000000 0x00a4400000000000 0x73f8000000000000 0x0ae7f00000000000

def z488 : W := mkw 0x004800002b030000 0x8000900000560600 0x000000003f838003 0xa4000000007f0700

def z489 : W := mkw 0x7f25a00010788003 0x02fe4b400020f100 0x7fffe000007c0000 0x4affffc00000f800

def z490 : W := mkw 0x00006006000c0820 0x000000c00c001810 0x0400e00e001c0008 0x400801c01c003800

def z491 : W := mkw 0xd2e017012e024208 0x9da5c02e025c0484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z492 : W := mkw 0xfc001b2836505004 0x09f80036506ca0a0 0x7c001e003ffc0043 0xccf8003c007ff800

def z493 : W := mkw 0xfd451b6a3ef6f805 0x0bfa8a36d47dedf0 0xffc71ffe3ffffc7b 0xffff8e3ffc7ffff8

def z494 : W := mkw 0x0000020004005690 0x04000004000800ad 0x0000000000007f80 0x10000000000000ff

def z495 : W := mkw 0x0228a00001090002 0x8004514000021200 0x0038e00000000000 0x000071c000000000

def z496 : W := mkw 0x0000020004004000 0x0000000400080080 0xe0001e003c006043 0x1dc0003c007800c0

def z497 : W := mkw 0xfe30dbeeb6d47804 0x59fc61b7dd6da8f0 0xfc38fffe3ffc7c7b 0xddf871fffc7ff8f8

def z498 : W := mkw 0x29470a305c62d691 0x26528e1460b8c5ad 0x080700303c63ff93 0x34100e006078c7ff

def z499 : W := mkw 0x2d06c83e50541804 0x625a0d907ca0a830 0x0c07e03e007c1c18 0x40180fc07c00f838

def z500 : W := mkw 0xffedbd293b7b8003 0xf3ffdb7a5276f700 0x7ffffe003fff8043 0xeefffffc007fff00

def z501 : W := mkw 0x00924495c0000000 0x700124892b800000 0x00000001c0000004 0x0000000003800000

def z502 : W := mkw 0x2d1fe8fec1adada0 0x625a3fd1fd835b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z503 : W := mkw 0x7f6da2003f7bd693 0x86fedb44007ef7ad 0x7fffe0003fffff83 0xfeffffc0007fffff

def z504 : W := mkw 0x5000000022000000 0x00a0000000440000 0x700000003f800003 0x8ce00000007f0000

def z505 : W := mkw 0x2c00086a10d43804 0x00580010d421a870 0x9c0001fe03fc7c3a 0xdd380003fc07f8f8

def z506 : W := mkw 0x0268000009030000 0x8004d00000120600 0x03f8000000038000 0x2207f00000000700

def z507 : W := mkw 0xffbffdbdc1298000 0x73ff7ffb7b825300 0xffffffffc3ff807e 0xefffffffff87ff00

def z508 : W := mkw 0x037fe094c92b85a3 0x8206ffc12992570b 0x03ffe001c0038384 0x2207ffc003800707

def z509 : W := mkw 0xfee01f293e52520c 0x9dfdc03e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z510 : W := mkw 0x0000000000000000 0x0000000000000000 0x1c00000003fc0002 0xcc3800000007f800

def z511 : W := mkw 0x0000004200842800 0x0000000084010850 0x800001fe00007c38 0x11000003fc0000f8

def z512 : W := mkw 0x2905000010608001 0x02520a000020c100 0x0807000000600000 0x00100e000000c000

def z513 : W := mkw 0x004920423bffada3 0x800092408477ff5b 0x000000003fffff83 0xf4000000007fffff

def z514 : W := mkw 0x0002401440000000 0x0000048028800000 0x0c07e03e00000018 0x00180fc07c000000

def z515 : W := mkw 0x281b6af6d5edfda0 0x005036d5edabdbfb 0xfc3fffffffffffff 0xfff87fffffffffff

def z516 : W := mkw 0xd27813c0af836308 0x9da4f027815f06c6 0x103801c03f83e3a3 0xb4207003807f07c7

def z517 : W := mkw 0x80925ffdc4806308 0x7d0124bffb8900c6 0x80001fffc00063fc 0x1100003fff8000c7

def z518 : W := mkw 0xffbefdffc18d2920 0x73ff7dfbff831a52 0xffffffffc39c007c 0xcbffffffff873800

def z519 : W := mkw 0xffbffffff7fdfda4 0x7bff7fffffeffbfb 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x576da0002b3b8003 0x82aedb4000567700 0x17ffe000039f8000 0xe22fffc000073f00

def z521 : W := mkw 0xd2fa57d7ef876fa8 0x9da5f4afafdf0edf 0xf3f81fffff83ffff 0xbfe7f03fffff07ff

def z522 : W := mkw 0xfdc71f395c62d691 0x27fb8e3e72b8c5ad 0xffc71ffffc63ffff 0x3fff8e3ffff8c7ff

def z523 : W := mkw 0xd2f8158189030308 0x95a5f02b03120606 0xf3f81fc1c00383e4 0x2be7f03f83800707

def z524 : W := mkw 0x00124094c0000000 0x0000248129800000 0x800001ffc000003c 0x01000003ff800000

def z525 : W := mkw 0x0008004001812100 0x0000100080030242 0x000000000383e382 0xb4000000000707c7

def z526 : W := mkw 0x29c76e375c6edeb1 0x26538edc6eb8ddbd 0xefc7fe3ffc7fffdf 0x7fdf8ffc7ff8ffff

def z527 : W := mkw 0xd400134a26946804 0x09a80026944d28d0 0xf4001fce3f9c606b 0xdde8003f9c7f38c0

def z528 : W := mkw 0xfc901febb6d47b0c 0x1df9203fd76da8f6 0xfc001ffffffc7fff 0xddf8003ffffff8ff

def z529 : W := mkw 0x536da0002b2b8003 0x82a6db4000565700 0x73ffe0003f838003 0xaee7ffc0007f0700

def z530 : W := mkw 0xfff7ddbdc8228691 0x77ffefbb7b90450d 0xffffffffc00383fc 0x2bffffffff800707

def z531 : W := mkw 0xffb6dfffc4847804 0x7bff6dbfff8908f0 0xffffffffc0007c7c 0x1bffffffff8000f8

def z532 : W := mkw 0xff6dbb283f7bd007 0x8bfedb76507ef7a0 0x7ffffe003fff8043 0xeefffffc007fff00

def z533 : W := mkw 0x0041000018628001 0x000082000030c500 0x000000003c638003 0x240000000078c700

def z534 : W := mkw 0x000b6016412d8ca0 0x000016c02c825b19 0x1c3fe03e03ff9c1a 0xee387fc07c07ff38

def z535 : W := mkw 0x5620800000000000 0x00ac410000000000 0x1438e00000000000 0x002871c000000000

def z536 : W := mkw 0xfffeddbdc9030308 0xf7fffdbb7b920606 0xffffffffc00383fc 0x2bffffffff800707

def z537 : W := mkw 0x29860e3154405000 0x22530c1c62a880a0 0xebc71e31fc607c57 0x1fd78e3c63f8c0f8

def z538 : W := mkw 0x7e28a00033590002 0x80fc51400066b200 0x7c38e0003ffc0003 0xccf871c0007ff800

def z539 : W := mkw 0xd2a0150100000000 0x11a5402a02000000 0x63c01e0000000040 0x00c7803c00000000

def z540 : W := mkw 0x2d1fe0d6d1fdada3 0x025a3fc1ada3fb5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z541 : W := mkw 0x2fb6ccbdc0000000 0x725f6d997b800000 0x0fffe03fc000001c 0x021fffc07f800000

def z542 : W := mkw 0xffa49d2900000000 0x73ff493a52000000 0x7ffffe0000000040 0x0afffffc00000000

def z543 : W := mkw 0xfee01f6b3ed67a0c 0x9dfdc03ed67dacf4 0xffc01ffe3ffc7c7b 0xddff803ffc7ff8f8

def z544 : W := mkw 0x03b6c495c0000000 0x72076d892b800000 0x9fffe1ffc000003c 0x0b3fffc3ff800000

def z545 : W := mkw 0xd2f815c1ab832308 0x9da5f02b83570646 0x13f801c1c38383a4 0xa227f00383870707

def z546 : W := mkw 0xfffffffdfffbe30b 0xfffffffffbfff7c6 0xffffffffffffe3ff 0xffffffffffffffc7

def z547 : W := mkw 0xd2fa5ffdef836308 0xfda5f4bffbdf06c6 0xf3f81fffff83e3ff 0xbfe7f03fffff07c7

def z548 : W := mkw 0x0009200001298000 0x0000124000025300 0x0000000003ff8002 0xe40000000007ff00

def z549 : W := mkw 0xfd861f7b76d47804 0x2bfb0c3ef6eda8f0 0xffc71ffffffc7c7f 0xdfff8e3ffffff8f8

def z550 : W := mkw 0x7f6da82a3b7f9807 0x82fedb505476ff30 0x7fffe03e3fff9c1b 0xeeffffc07c7fff38

def z551 : W := mkw 0x2d04882800000000 0x625a091050000000 0x0000000000000000 0x0000000000000000

def z552 : W := mkw 0x2c03683e507c9ca4 0x005806d07ca0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z553 : W := mkw 0x0001000000208000 0x0000020000004100 0x0807000000638002 0x2e100e000000c700

def z554 : W := mkw 0x03fda481892b830b 0x9607fb4903125706 0x03ffe001c0038384 0x2207ffc003800707

def z555 : W := mkw 0x0000000032500000 0x000000000064a000 0x000000003ffc0003 0xc4000000007ff800

def z556 : W := mkw 0xfc925ffff6d47804 0x79f924bfffeda8f0 0xfc001ffffffc7c7f 0xddf8003ffffff8f8

def z557 : W := mkw 0xfddf7fffffffffb5 0x2ffbbeffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z558 : W := mkw 0x00124094c0000000 0x0000248129800000 0x003fe001c0000004 0x02007fc003800000

def z559 : W := mkw 0x29c506011c62c201 0x06538a0c0238c584 0xebc71e01fc63e3c7 0x3fd78e3c03f8c7c7

def z560 : W := mkw 0x00082042018d2920 0x0000104084031a52 0x00000000039c0000 0xc000000000073800

def z561 : W := mkw 0xfbe71f317e62d699 0xbff7ce3e62fcc5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z562 : W := mkw 0xfe28bb6a37dd7806 0x89fc5176d46fbaf0 0xfc38fffe3ffc7c7b 0xddf871fffc7ff8f8

def z563 : W := mkw 0xfc00196a22942804 0x09f80032d4452850 0xfc001ffe039c0078 0xc9f8003ffc073800

def z564 : W := mkw 0xd63bf1dec1adada0 0x51ac77e3bd835b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z565 : W := mkw 0x0008200001090000 0x0000104000021200 0x1438e000039c0000 0xc02871c000073800

def z566 : W := mkw 0xfc093b6a37fdf804 0x09f81276d46ffbf0 0xfc3ffffe3ffffc7b 0xfff87ffffc7ffff8

def z567 : W := mkw 0x80001b6a04847804 0x09000036d40908f0 0x9c001ffe03fc7c7a 0xdd38003ffc07f8f8

def z568 : W := mkw 0xa9d75fbddc62d691 0x7753aebf7bb8c5ad 0xebc71ffffc63ffff 0x3fd78e3ffff8c7ff

def z569 : W := mkw 0xfc181beab7d57904 0x09f83037d56faaf2 0xfc381fffffffffff 0xfff8703fffffffff

def z570 : W := mkw 0xd23813c0a7816108 0x99a47027814f02c2 0xf0381fc03f806063 0x9de0703f807f00c0

def z571 : W := mkw 0x0000000000000000 0x0000000000000000 0x1c3fe00000000000 0x0a387fc000000000

def z572 : W := mkw 0xd26813402f836000 0x89a4d026805f06c0 0xf3f81fc03f83e063 0xbfe7f03f807f07c0

def z573 : W := mkw 0x5228000023010000 0x80a4500000460200 0x1038000003800000 0x8020700000070000

def z574 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x143fe1cfc39f83ac 0xe2287fc39f873f07

def z575 : W := mkw 0xfe30d9ac80000000 0x51fc61b359000000 0xfc38fffe00000078 0x09f871fffc000000

def z576 : W := mkw 0xd2f937c1bffbe30b 0x9da5f26f837ff7c6 0xf3f81fc1ffffe3e7 0xffe7f03f83ffffc7

def z577 : W := mkw 0x7c00024236d47804 0x08f80004846da8f0 0x7c0000003ffc7c03 0xdcf80000007ff8f8

def z578 : W := mkw 0x7c4920003b7b8003 0x80f892400076f700 0x7c0000003fff8003 0xecf80000007fff00

def z579 : W := mkw 0x0145000008228001 0x02028a0000104500 0x03c7000000038000 0x22078e0000000700

def z580 : W := mkw 0xa8001b6a14c47804 0x09500036d42988f0 0xe8001ffe3c607c7b 0x1dd0003ffc78c0f8

def z581 : W := mkw 0x0090048180000308 0x1401200903000006 0x00000001c0000384 0x0000000003800007

def z582 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x63c000003fff8003 0xe4c78000007fff00

def z583 : W := mkw 0x2d86cc3d40000000 0x625b0d987a800000 0xefc7fe3fc000005c 0x0bdf8ffc7f800000

def z584 : W := mkw 0xfe681b6a3fd77804 0x89fcd036d47faef0 0xfff81ffe3ffffc7b 0xfffff03ffc7ffff8

def z585 : W := mkw 0xfffc9fe9af836308 0xfffff93fd35f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z586 : W := mkw 0x527800c0ab832100 0x80a4f00181570642 0xf3f801c1ff83e3a7 0xbfe7f00383ff07c7

def z587 : W := mkw 0x5629a00023398002 0x80ac534000467300 0x1c3fe00003ff8002 0xee387fc00007ff00

def z588 : W := mkw 0xffbffdbdc12985a0 0x73ff7ffb7b82530b 0xffffffffc00383fc 0x2bffffffff800707

def z589 : W := mkw 0xd2b815c181812100 0x11a5702b83030242 0xf3f81fc1c383e3e6 0xbfe7f03f838707c7

def z590 : W := mkw 0x0018008081010100 0x0000300101020202 0x00380001c0038384 0x2200700003800707

def z591 : W := mkw 0x2c000a2a14545804 0x005800145428a8b0 0xec001e3e3c7c7c5b 0x5dd8003c7c78f8f8

def z592 : W := mkw 0x801b7bfec5adfda4 0x090036f7fd8b5bfb 0x9c3fffffc3fffffe 0xff387fffff87ffff

def z593 : W := mkw 0xd2fa57d5ef836308 0x9da5f4afabdf06c6 0xffffffffff83e3ff 0xbfffffffffff07c7

def z594 : W := mkw 0xfaf81fe1bfc37308 0x9df5f03fc37f86e6 0xfbf81ff1ffe3fff7 0xbff7f03fe3ffc7ff

def z595 : W := mkw 0xd41b71dee3bdada4 0x09a836e3bdc77b5b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z596 : W := mkw 0x001240d6c0842800 0x00002481ad810850 0x9c3fe1ffc3fc7c3e 0xdf387fc3ff87f8f8

def z597 : W := mkw 0x801011c080802108 0x1900202381010042 0x000001c000000020 0x0000000380000000

def z598 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xe3c01fffc000007c 0x01c7803fff800000

def z599 : W := mkw 0xffffffbdff7bd693 0xf7ffffff7bfef7ad 0xffffffffffffffff 0xffffffffffffffff

def z600 : W := mkw 0x2f6da000197b8003 0x825edb400032f700 0x0fffe000007f8000 0x621fffc00000ff00

def z601 : W := mkw 0x7c00004232d42800 0x00f800008465a850 0xfc0001fe3ffc7c3b 0xddf80003fc7ff8f8

def z602 : W := mkw 0xd2b815c1a3812108 0x99a5702b83470242 0xf3f81fc1c3800064 0x8be7f03f83870000

def z603 : W := mkw 0xd2e017412e826208 0x9da5c02e825d04c4 0xf3c01fc03f806063 0x9de7803f807f00c0

def z604 : W := mkw 0x0106c01440000000 0x62020d8028800000 0x0007e00000000000 0x00000fc000000000

def z605 : W := mkw 0x28000a2014405000 0x00500014402880a0 0x60001e003c000041 0x00c0003c00780000

def z606 : W := mkw 0x001b6094c12985a0 0x000036c12982530b 0x883fe031c063ff96 0x3f107fc06380c7ff

def z607 : W := mkw 0x0009200001298000 0x0000124000025300 0x003fe00000038000 0x22007fc000000700

def z608 : W := mkw 0x2b6da000196b8003 0x8256db400032d700 0x6bffe0003c638003 0x2ed7ffc00078c700

def z609 : W := mkw 0x0000024204847804 0x08000004840908f0 0x0000000000007c00 0x10000000000000f8

def z610 : W := mkw 0xd7b6d59dc0000000 0x73af6dab3b800000 0x17ffe1cfc000002c 0x022fffc39f800000

def z611 : W := mkw 0x2d16c8bcc0000000 0x625a2d9179800000 0x9c3fe1ffc000003c 0x0b387fc3ff800000

def z612 : W := mkw 0xfdc71f397e72d695 0x2ffb8e3e72fce5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z613 : W := mkw 0xd2f937c1afabe308 0x9da5f26f835f57c6 0xffffffc1ffffe3e7 0xffffffff83ffffc7

def z614 : W := mkw 0x7f65a0003a7a8003 0x82fecb400074f500 0x6fc7e0003c7c0001 0x40df8fc00078f800

def z615 : W := mkw 0xfffedfffffd77b0c 0xfffffdbfffffaef6 0xffffffffffffffff 0xffffffffffffffff

def z616 : W := mkw 0x29c60e315c425691 0x26538c1c62b884ad 0xe3c01e31fc007fd5 0x11c7803c63f800ff

def z617 : W := mkw 0xd2e817012f034208 0x9da5d02e025e0684 0x73f81e003f838043 0xaee7f03c007f0700

def z618 : W := mkw 0x02f804c189832308 0x9405f00983130646 0x93f801c1c383e3a6 0xbf27f003838707c7

def z619 : W := mkw 0x0230c08480000000 0x5004618109000000 0x0038e00000000000 0x000071c000000000

def z620 : W := mkw 0x29450a201c62d001 0x02528a144038c5a0 0xebc71e303c63fc53 0x3fd78e3c6078c7f8

def z621 : W := mkw 0x005b62d6efafefa8 0x8c00b6c5addf5fdf 0x9c3fe1ffffffffbf 0xff387fc3ffffffff

def z622 : W := mkw 0x29c70c3158628001 0x22538e1862b0c500 0xebc71e31fc638057 0x2fd78e3c63f8c700

def z623 : W := mkw 0xfc125bfef6d47804 0x09f824b7fdeda8f0 0xfc3ffffffffc7c7f 0xdff87ffffffff8f8

def z624 : W := mkw 0x001960c681adada0 0x000032c18d035b5b 0x1438e1ce03ffffaa 0xf42871c39c07ffff

def z625 : W := mkw 0xd2f81581ab030000 0x91a5f02b03560600 0xf3f81fc1ff838067 0xafe7f03f83ff0700

def z626 : W := mkw 0x2947001058628481 0x02528e0020b0c509 0xebc70031fc63ff97 0x3fd78e0063f8c7ff

def z627 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0x60001e003ffc7c43 0xd4c0003c007ff8f8

def z628 : W := mkw 0xfd861d3940000000 0x23fb0c3a72800000 0xffc71fffc000007c 0x0bff8e3fff800000

def z629 : W := mkw 0x001800c281852900 0x0000300185030a52 0x9c3801ffc3ffffbe 0xff387003ff87ffff

def z630 : W := mkw 0xfffffdfffbffada3 0xf3fffffbfff7ff5b 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x7f2ca00023190002 0x82fe594000463200 0x7fffe000039c0000 0xcaffffc000073800

def z632 : W := mkw 0xd2f817c3bfd77b0c 0x9da5f02f877faef6 0xf3f81fc1ffffffe7 0xffe7f03f83ffffff

def z633 : W := mkw 0xd2e817412f836308 0x9da5d02e825f06c6 0x63c01e003f83e3c3 0xb4c7803c007f07c7

def z634 : W := mkw 0x0002483c40000000 0x6000049078800000 0x0000003e00000018 0x000000007c000000

def z635 : W := mkw 0x0000024004806308 0x0c000004800900c6 0x0000000000006380 0x10000000000000c7

def z636 : W := mkw 0x809b7dffc1adada0 0x710136fbff835b5b 0x9c3fffffc3fffffe 0xff387fffff87ffff

def z637 : W := mkw 0x29cf2e315d6bd691 0x26539e5c62bad7ad 0xfffffe31ffffffd7 0xfffffffc63ffffff

def z638 : W := mkw 0x29c40e211c425211 0x2653881c423884a4 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z639 : W := mkw 0x2d0da00011798003 0x025a1b400022f300 0x1c3fe00003ff8002 0xee387fc00007ff00

def z640 : W := mkw 0xfc925dbdc0000000 0x71f924bb7b800000 0xfc001fffc000007c 0x09f8003fff800000

def z641 : W := mkw 0x00000a2004005000 0x00000014400800a0 0x80001e3000007c50 0x1100003c600000f8

def z642 : W := mkw 0x7f3fe0d6c1adada0 0x02fe7fc1ad835b5b 0xffffe1ffc3ffffbe 0xffffffc3ff87ffff

def z643 : W := mkw 0xffb4ddad80000000 0x73ff69bb5b000000 0x77f8ffce00000068 0x00eff1ff9c000000

def z644 : W := mkw 0x29c70e735ce6fe91 0x26538e1ce6b9cdfd 0xffc71fffffffffff 0xffff8e3fffffffff

def z645 : W := mkw 0xd2b817c1a7816308 0x9da5702f834f02c6 0x90381fc1c38063e4 0x9120703f838700c7

def z646 : W := mkw 0x29cf2e317f7bd693 0xa6539e5c62fef7ad 0xebc71e31ffffffd7 0xffd78e3c63ffffff

def z647 : W := mkw 0xfc031b7a76f4fc84 0x09f80636f4ede9f9 0xfc071fffffffffff 0xfff80e3fffffffff

def z648 : W := mkw 0x001a40d4c1812100 0x00003481a9830242 0x9c3fe1ffc383e3be 0xbf387fc3ff8707c7

def z649 : W := mkw 0xffe49f292e024208 0xffffc93e525c0484 0x63c01e003c000041 0x00c7803c00780000

def z650 : W := mkw 0xfbfc1fe1bfc37319 0xbff7f83fc37f86e6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z651 : W := mkw 0x5400000022100000 0x00a8000000442000 0x14000000039c0000 0xc028000000073800

def z652 : W := mkw 0xfc00134036d06000 0x09f80026806da0c0 0xfc001fc03ffc6063 0xddf8003f807ff8c0

def z653 : W := mkw 0x0009204201ada800 0x0000124084035b50 0x9c3fe1fe03fffc3a 0xff387fc3fc07fff8

def z654 : W := mkw 0xd400110822100004 0x09a8002210442000 0x0000000000000000 0x0000000000000000

def z655 : W := mkw 0x0186041140000000 0x22030c0822800000 0x03c70001c0000004 0x02078e0003800000

def z656 : W := mkw 0x29c60e314c024200 0x26538c1c62980484 0xebc71e31fc03e3d7 0x3fd78e3c63f807c7

def z657 : W := mkw 0xffa69d3940000000 0x73ff4d3a72800000 0xebc71e31c0000054 0x0bd78e3c63800000

def z658 : W := mkw 0x7d05a00032788003 0x02fa0b400064f100 0x7c07e0003ffc0003 0xccf80fc0007ff800

def z659 : W := mkw 0x000b605641adada0 0x000016c0ac835b5b 0x0c07e03e03ffff9a 0xf4180fc07c07ffff

def z660 : W := mkw 0x2800000010400000 0x0050000000208000 0x680000003c600003 0x0cd000000078c000

def z661 : W := mkw 0x80921ff1c4807798 0x3d01243fe38900ef 0x80001ff1c0007ff4 0x1100003fe38000ff

def z662 : W := mkw 0x8000192800000000 0x0100003250000000 0x80001ffe00000078 0x0100003ffc000000

def z663 : W := mkw 0x001b6094c1298000 0x000036c129825300 0x9c3fe1ffc3ff803e 0xef387fc3ff87ff00

def z664 : W := mkw 0xfbf71fb1dc62d691 0x37f7ee3f63b8c5ad 0xfbff1ff1fc63fff7 0x3ff7fe3fe3f8c7ff

def z665 : W := mkw 0xffb6dfbdf6505004 0x7bff6dbf7beca0a0 0xfffffffffc00007d 0x0bfffffffff80000

def z666 : W := mkw 0x02b0048180000000 0x1005600903000000 0x03f80001c0000004 0x0207f00003800000

def z667 : W := mkw 0xd23811c0a3812108 0x99a4702381470242 0x903801c1c383e3a6 0xbf207003838707c7

def z668 : W := mkw 0x29c40e211c425211 0x2653881c423884a4 0xebc01e303c607c53 0x1dd7803c6078c0f8

def z669 : W := mkw 0x29cf0e717fe3f799 0xae539e1ce2ffc7ef 0xebc71e31ffe3ffd7 0xbfd78e3c63ffc7ff

def z670 : W := mkw 0x0003001040208480 0x0000060020804109 0x00070001c0038384 0x22000e0003800707

def z671 : W := mkw 0xffffffffddefffb1 0x77ffffffffbbdfff 0xffffffffffffffff 0xffffffffffffffff

def z672 : W := mkw 0xfc00192800000000 0x01f8003250000000 0x60001e0000000040 0x00c0003c00000000

def z673 : W := mkw 0xd2fa1ff1ef837798 0xbda5f43fe3df06ef 0xf3f81ff1ff83fff7 0xbfe7f03fe3ff07ff

def z674 : W := mkw 0xff34d18c80000000 0x53fe69a319000000 0x7fffe1ce00000028 0x0affffc39c000000

def z675 : W := mkw 0x0238008081010108 0x9004700101020202 0x0038000000000000 0x0000700000000000

def z676 : W := mkw 0x2c1b68fed1fdbda4 0x005836d1fda3fb7b 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z677 : W := mkw 0xfffffffffffff807 0xfbfffffffffffff0 0xfffffffffffffc7f 0xfffffffffffffff8

def z678 : W := mkw 0x8010518c80000000 0x510020a319000000 0x000001ce00000028 0x000000039c000000

def z679 : W := mkw 0x001a60d6c18d2920 0x000034c1ad831a52 0x9c3fe1ffc39c003c 0xcb387fc3ff873800

def z680 : W := mkw 0x005b60d6fbffada3 0x8000b6c1adf7ff5b 0x9c3fe1ffffffffbf 0xff387fc3ffffffff

def z681 : W := mkw 0x0000004000802000 0x0000000080010040 0x900001c003806022 0x9d200003800700c0

def z682 : W := mkw 0xfff7ddbdd8628001 0x73ffefbb7bb0c500 0xfffffffffc63807f 0x2ffffffffff8c700

def z683 : W := mkw 0x2d45a000187a8003 0x025a8b400030f500 0x6fc7e0003c7f8003 0x6edf8fc00078ff00

def z684 : W := mkw 0x001a40d6c1852da0 0x00003481ad830a5b 0x903801ffc383ffbe 0xbf207003ff8707ff

def z685 : W := mkw 0xd630d1cea2942804 0x59ac61a39d452850 0x1438e1ce039c0028 0xc02871c39c073800

def z686 : W := mkw 0x29c50e211c62d691 0x26538a1c4238c5ad 0x63c01e003c63ffc3 0x34c7803c0078c7ff

def z687 : W := mkw 0x01df64d7c9afafb1 0x2603bec9af935f5f 0x9fffe1ffc3ffffbe 0xff3fffc3ff87ffff

def z688 : W := mkw 0x2befae315d6bd693 0xa657df5c62bad7ad 0xebfffe31fc63ffd7 0x3fd7fffc63f8c7ff

def z689 : W := mkw 0x0018608481090120 0x000030c109021202 0x0038e00000000000 0x000071c000000000

def z690 : W := mkw 0xd000130026004000 0x09a00026004c0080 0x60001e003c000041 0x00c0003c00780000

def z691 : W := mkw 0xffbeddfde3812108 0xfbff7dbbfbc70242 0xffffffffc380007c 0x8bffffffff870000

def z692 : W := mkw 0xfc001b2a36545804 0x09f80036546ca8b0 0x6c001e3e3c7c1c59 0x40d8003c7c78f838

def z693 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c0001fe00000038 0x09380003fc000000

def z694 : W := mkw 0x2800082000000000 0x0050001040000000 0xe8001e3000000050 0x09d0003c60000000

def z695 : W := mkw 0x5620800022100002 0x80ac410000442000 0x0000000000000000 0x0000000000000000

def z696 : W := mkw 0x7f7fe094fb7b8003 0x82feffc129f6f700 0xffffe1ffffff803f 0xefffffc3ffffff00

def z697 : W := mkw 0x8000134004806000 0x09000026800900c0 0x80001fc000006060 0x1100003f800000c0

def z698 : W := mkw 0xa9c71f7b5ce6fe95 0x2f538e3ef6b9cdfd 0xebc71ffffc63ffff 0x3fd78e3ffff8c7ff

def z699 : W := mkw 0xd2f937c3afafefa8 0x9da5f26f875f5fdf 0xf3f81fc1ffffffe7 0xffe7f03f83ffffff

def z700 : W := mkw 0x001b60d6c1adada0 0x000036c1ad835b5b 0x003fe001c3ffff86 0xf6007fc00387ffff

def z701 : W := mkw 0xfbfe1ff1ef836308 0xbff7fc3fe3df06c6 0xfbff1ff1ff83e3f7 0xbff7fe3fe3ff07c7

def z702 : W := mkw 0xfc1259bcc0000000 0x01f824b379800000 0xfc3fffffc000007c 0x0bf87fffff800000

def z703 : W := mkw 0x2904000000000000 0x0252080000000000 0x6bc7000000000000 0x0ad78e0000000000

def z704 : W := mkw 0x0003005240a4ac80 0x00000600a4814959 0x9c0701ffc3ffffbe 0xff380e03ff87ffff

def z705 : W := mkw 0xffb7fdbfc02c8ca0 0x73ff6ffb7f805919 0xffffffffc07c1c7c 0x4bffffffff80f838

def z706 : W := mkw 0x7f6da2403ffbe30b 0x8efedb44807ff7c6 0x7fffe0003fffe383 0xfeffffc0007fffc7

def z707 : W := mkw 0x82f817c18d836308 0x9d05f02f831b06c6 0xe3f81fc1fc03e3e7 0x3fc7f03f83f807c7

def z708 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0x7ffffffe00000078 0x00fffffffc000000

def z709 : W := mkw 0x2d07e83c50789493 0x625a0fd078a0f129 0x0c07e03e007c1c18 0x40180fc07c00f838

def z710 : W := mkw 0xfb3f19f0f3e1b599 0xbbf67e33e1e7c36b 0x183f01f003e01c30 0x80307e03e007c038

def z711 : W := mkw 0x2907283050789493 0x22520e5060a0f129 0x08070030007c1c10 0x40100e006000f838

def z712 : W := mkw 0x29dc6ee79dcf7b31 0x2653b8ddcf3b9ef6 0x77f8ffce3f9c0069 0xc0eff1ff9c7f3800

def z713 : W := mkw 0xd400134a26946804 0x09a80026944d28d0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z714 : W := mkw 0xfc00192a32541804 0x01f800325464a830 0xfc001ffe3ffc1c7b 0xcdf8003ffc7ff838

def z715 : W := mkw 0x03b6c6d7f6d47804 0x7a076d8dafeda8f0 0x03ffe001fffc7c07 0xd607ffc003fff8f8

def z716 : W := mkw 0x00c006010c024200 0x0401800c02180484 0x63c01e01fc0383c5 0x22c7803c03f80707

def z717 : W := mkw 0xa8001b6a36d47804 0x09500036d46da8f0 0xe8001ffe3ffc7c7b 0xddd0003ffc7ff8f8

def z718 : W := mkw 0xd4c0174b2e966a04 0x0da9802e965d2cd4 0xf7c01fcfff9fe3ef 0xffef803f9fff3fc7

def z719 : W := mkw 0xd6b2d59dc0000000 0x51ad65ab3b800000 0xffffffffc000007c 0x0bffffffff800000

def z720 : W := mkw 0x80d017818c024200 0x1501a02f03180484 0xe3c01fc1fc03e3e7 0x3fc7803f83f807c7

def z721 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0x7c001ffe3ffc1c79 0xc0f8003ffc7ff838

def z722 : W := mkw 0x29c60e315c425691 0x26538c1c62b884ad 0xe3c01e31fc03ffd7 0x3fc7803c63f807ff

def z723 : W := mkw 0xd23811c2a3852908 0x99a4702385470a52 0x143801ce039c0028 0xc02870039c073800

def z724 : W := mkw 0xd2f8b7c1af8b630a 0x9da5f16f835f16c6 0xf3f8ffc1ff83e3e7 0xbfe7f1ff83ff07c7

def z725 : W := mkw 0xff6db1083b7b8003 0x83fedb621076f700 0x7fffe1ce3fff802b 0xeeffffc39c7fff00

def z726 : W := mkw 0xd2f877c5af8b6328 0x9da5f0ef8b5f16c6 0xf3f8ffc1ff83e3e7 0xbfe7f1ff83ff07c7

def z727 : W := mkw 0x7f6580003a728001 0x02fecb000074e500 0x7fffe0003fff8003 0xeeffffc0007fff00

def z728 : W := mkw 0xfd049b6a36d47807 0x0bfa0936d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z729 : W := mkw 0x80db7dbdfb7b8003 0xf101b6fb7bf6f700 0x80001fffffff807f 0xe500003fffffff00

def z730 : W := mkw 0x7f2da00033798000 0x02fe5b400066f300 0x7fffe0003fff8003 0xeeffffc0007fff00

def z731 : W := mkw 0x7f76c0d6fad62da3 0x82feed81adf5ac5b 0xe3c001fffc007fbd 0x11c78003fff800ff

def z732 : W := mkw 0xd638f1cea39d2924 0x59ac71e39d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z733 : W := mkw 0xffb6ddbdd0401000 0x73ff6dbb7ba08020 0xffffffffc0601c7c 0x0bffffffff80c038

def z734 : W := mkw 0xff249b6a04847804 0x0bfe4936d40908f0 0xfffffffe00007c78 0x1bfffffffc0000f8

def z735 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xe3ffffffc000007c 0x03c7ffffff800000

def z736 : W := mkw 0x03ffe495c92b85a3 0xf207ffc92b92570b 0x03ffe001c0038384 0x2207ffc003800707

def z737 : W := mkw 0xffb49da980000000 0x13ff693b53000000 0xffffffffc000007c 0x0bffffffff800000

def z738 : W := mkw 0xfc00196a32d42800 0x01f80032d465a850 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z739 : W := mkw 0xd2f815c1ab832100 0x91a5f02b83570642 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z740 : W := mkw 0x29c60e314c025690 0x26538c1c629804ad 0xebc71e31fc03ffd7 0x3fd78e3c63f807ff

def z741 : W := mkw 0xff26d93c40000000 0x63fe4db278800000 0xfffffffe00000078 0x0bfffffffc000000

def z742 : W := mkw 0x7f6da0002b2b8000 0x82fedb4000565700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z743 : W := mkw 0x00c006010c024200 0x0401800c02180484 0xebc01e31fc63ffd7 0x3fd7803c63f8c7ff

def z744 : W := mkw 0x02e806010d034200 0x8405d00c021a0684 0xe3f81e01fc03e3c7 0x3fc7f03c03f807c7

def z745 : W := mkw 0x001b6094c1298480 0x000036c129825309 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z746 : W := mkw 0x004922423ffffda7 0x88009244847ffffb 0x000000003fffff83 0xf4000000007fffff

def z747 : W := mkw 0x29c70c3158628481 0x22538e1862b0c509 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z748 : W := mkw 0xd671d38c9c62d691 0x55ace3a71938c5ad 0x1438e1ce3c63ffab 0x342871c39c78c7ff

def z749 : W := mkw 0xafb6ddbdc0000000 0x735f6dbb7b800000 0x8fffffffc000007c 0x031fffffff800000

def z750 : W := mkw 0x7f6da0003b7b85a3 0x82fedb400076f70b 0x7fffe0003fff8383 0xeeffffc0007fff07

def z751 : W := mkw 0x00492000092b8000 0x0000924000125700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z752 : W := mkw 0xd5c7155b6ab6ae95 0x2fab8e2ab6d56d5d 0x17c701cfc39f83ac 0xe22f8e039f873f07

def z753 : W := mkw 0x00c006011c425200 0x0401800c023884a4 0xe3c01e01fc63ffc7 0x3fc7803c03f8c7ff

def z754 : W := mkw 0xad95b7c194f8e30b 0x1f5b2b6f8329f1c6 0x8c07ffc1c07c63e4 0x51180fff8380f8c7

def z755 : W := mkw 0x00c806010d034308 0x8401900c021a0686 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z756 : W := mkw 0xd000134236d47804 0x09a00026846da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z757 : W := mkw 0x7f6480003a520003 0x82fec9000074a400 0x7fffe0003ffc0003 0xceffffc0007ff800

def z758 : W := mkw 0x2907483c50609491 0x62520e9078a0c129 0x0807003e00601c18 0x00100e007c00c038

def z759 : W := mkw 0x7c000a6236d47800 0x00f80014c46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z760 : W := mkw 0x000b205241adac80 0x00001640a4835b59 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z761 : W := mkw 0x83b6ddbdc0000000 0x73076dbb7b800000 0x9fffffffc000007c 0x0b3fffffff800000

def z762 : W := mkw 0x80c017410c826200 0x0d01802e821904c4 0xe3c01fc1fc03e3e7 0x3fc7803f83f807c7

def z763 : W := mkw 0xd6f8f7cfaf8f6b28 0xddadf1ef9f5f1ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z764 : W := mkw 0x7f2ca00033590002 0x82fe59400066b200 0x7fffe0003ffc0003 0xceffffc0007ff800

def z765 : W := mkw 0xfd041b6a36d47815 0x2bfa0836d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z766 : W := mkw 0xff6db1083b7b8007 0x8bfedb621076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z767 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xffc71ffffc63ffff 0x3fff8e3ffff8c7ff

def z768 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0xfc001fffffffffff 0xfff8003fffffffff

def z769 : W := mkw 0xd7b6ddbdc0000000 0x73af6dbb7b800000 0x97ffffffc000007c 0x032fffffff800000

def z770 : W := mkw 0x7f6ca0002b1b0002 0x82fed94000563600 0x7fffe0003f9f8003 0xeeffffc0007f3f00

def z771 : W := mkw 0x00d006c18c826300 0x0401a00d831904c6 0xe3c01fc1fc03e3e7 0x3fc7803f83f807c7

def z772 : W := mkw 0x7f6da8283b7b9007 0x82fedb505076f720 0x7fffe0003fff8003 0xeeffffc0007fff00

def z773 : W := mkw 0x2d07c83e50749c95 0x625a0f907ca0e939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z774 : W := mkw 0x7f6da8203b7b9013 0xa2fedb504076f720 0x7fffe0003fff8003 0xeeffffc0007fff00

def z775 : W := mkw 0xd2e377176e2ecea8 0x9da5c6ee2edc5d9d 0x6fc7fe3e3c7c1c59 0x40df8ffc7c78f838

def z776 : W := mkw 0xfd049b6a36d47804 0x6bfa0936d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z777 : W := mkw 0x29076834506894b1 0x22520ed068a0d129 0x0807e03000601c10 0x00100fc06000c038

def z778 : W := mkw 0x56aaae3167195692 0xa4ad555c62ce32ad 0x9438fe31c39c7fd4 0xd12871fc638738ff

def z779 : W := mkw 0xfc001b2836505000 0x01f80036506ca0a0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z780 : W := mkw 0xd0c017010c024200 0x05a1802e02180484 0xf3c01fc1fc03e3e7 0x3fe7803f83f807c7

def z781 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0xffffe001ffffe387 0xffffffc003ffffc7

def z782 : W := mkw 0xffb6ddbde2000000 0x73ff6dbb7bc40000 0xffffffffff80007f 0x8fffffffffff0000

def z783 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xffffffc1ff83e3e7 0xbfffffff83ff07c7

def z784 : W := mkw 0x7e6920003b7b8000 0x80fcd2400076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z785 : W := mkw 0xd2f017c1ae826308 0x9da5e02f835d04c6 0xe3c01fc1fc03e3e7 0x3fc7803f83f807c7

def z786 : W := mkw 0xff6db9283b7b8003 0x83fedb725076f700 0x7ffffe003fff8043 0xeefffffc007fff00

def z787 : W := mkw 0xac001b6a36d47804 0x09580036d46da8f0 0x8c001ffe3ffc7c7b 0xd518003ffc7ff8f8

def z788 : W := mkw 0x2b6da000196b8003 0x8256db400032d700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z789 : W := mkw 0x01c70e314c22d691 0x26038e1c629845ad 0xe3c71e31fc03ffd7 0x3fc78e3c63f807ff

def z790 : W := mkw 0xffb6ddbdd0500003 0x73ff6dbb7ba0a000 0xffffffffc000007c 0x0bffffffff800000

def z791 : W := mkw 0xffadbd6b01adada0 0x73ff5b7ad6035b5b 0x63c01e0003ffffc2 0xf4c7803c0007ffff

def z792 : W := mkw 0x2ef80cab99571b0c 0x945df0195732ae36 0x0ff8003fc07f9f9c 0x621ff0007f80ff3f

def z793 : W := mkw 0xffb6ddbdf2500000 0x73ff6dbb7be4a000 0xfffffffffc00007d 0x0bfffffffff80000

def z794 : W := mkw 0xfc1b7bbcf779d5a4 0x09f836f779eef3ab 0x603ffe01fc0383c5 0x22c07ffc03f80707

def z795 : W := mkw 0x001340d6c0a4ac80 0x00002681ad814959 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z796 : W := mkw 0xd2f877c7af8f6b28 0x9da5f0ef8f5f1ed6 0xfff8ffffffffffff 0xfffff1ffffffffff

def z797 : W := mkw 0x80925fffc4847b0c 0x7d0124bfff8908f6 0x80001fffc0007ffc 0x1100003fff8000ff

def z798 : W := mkw 0xabb6ddbdc0000000 0x73576dbb7b800000 0xebffffffc000007c 0x0bd7ffffff800000

def z799 : W := mkw 0x2d96ccbdc0000000 0x625b2d997b800000 0xffffffffc000007c 0x0bffffffff800000

def z800 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xffffffffc003e3fe 0x3fffffffff8007c7

def z801 : W := mkw 0x00924495c0000000 0x000124892b800000 0xffffffffc000007c 0x0bffffffff800000

def z802 : W := mkw 0x52e006012e024200 0x84a5c00c025c0484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z803 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xffffffffc0607c7e 0x1fffffffff80c0f8

def z804 : W := mkw 0x02f806c1af836308 0x9c05f00d835f06c6 0xe3f81e01ff83e3c7 0xbfc7f03c03ff07c7

def z805 : W := mkw 0x00c006412e826200 0x0c01800c825d04c4 0xe3c01e01ff83e3c7 0xbfc7803c03ff07c7

def z806 : W := mkw 0x29c706115c62c681 0x06538e0c22b8c58d 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z807 : W := mkw 0xffb6ddbdd0501004 0x73ff6dbb7ba0a020 0xffffffffc000007c 0x0bffffffff800000

def z808 : W := mkw 0xd2e017010c024200 0x15a5c02e02180484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z809 : W := mkw 0x001920c281ada900 0x0000324185035b52 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z810 : W := mkw 0x80925fffc4847e94 0x7d0124bfff8908fd 0x80001fffc0007ffc 0x1100003fff8000ff

def z811 : W := mkw 0x2dc7ee3d5c7ad693 0x665b8fdc7ab8f5ad 0xefc7fe3ffc7fffdf 0x7fdf8ffc7ff8ffff

def z812 : W := mkw 0xd638d1cea395290c 0xd9ac71a39d472a52 0x1438e1ce039c0028 0xc02871c39c073800

def z813 : W := mkw 0xffb6ddbdc0001490 0x73ff6dbb7b800029 0xffffffffc0001c7c 0x0bffffffff800038

def z814 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0x77ffffcfc000006c 0x02efffff9f800000

def z815 : W := mkw 0x29c76e355c6ad6b1 0x26538edc6ab8d5ad 0xebc7fe31fc63ffd7 0x3fd78ffc63f8c7ff

def z816 : W := mkw 0x2d4da000197b8003 0x025a9b400032f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z817 : W := mkw 0xd0001b6a36d47804 0x09a00036d46da8f0 0xf0001ffe3ffc7c7b 0xdde0003ffc7ff8f8

def z818 : W := mkw 0x28000a6236d47804 0x08500014c46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z819 : W := mkw 0xd2f857cdaf836308 0xdda5f0af9b5f06c6 0xf3f81fcfff83e3ef 0xbfe7f03f9fff07c7

def z820 : W := mkw 0x2907083250749c95 0x22520e1064a0e939 0x08070030007c1c10 0x40100e006000f838

def z821 : W := mkw 0x02f806818d034308 0x9405f00d031a0686 0x63f81e01fc0383c5 0x22c7f03c03f80707

def z822 : W := mkw 0x52e806412f836308 0x8ca5d00c825f06c6 0xf3f81e01ff83e3c7 0xbfe7f03c03ff07c7

def z823 : W := mkw 0x2d07083050709491 0x225a0e1060a0e129 0x0c070030007c1c10 0x40180e006000f838

def z824 : W := mkw 0x7f25a00032788003 0x02fe4b400064f100 0x7fffe0003ffc0003 0xceffffc0007ff800

def z825 : W := mkw 0xffb4ddad80000000 0x73ff69bb5b000000 0x7fffffce00000068 0x0affffff9c000000

def z826 : W := mkw 0xfe209b6a36d47806 0x89fc4136d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z827 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0xe0001ffe3ffc7c7b 0xd5c0003ffc7ff8f8

def z828 : W := mkw 0x7f6da8203b7b9003 0x82fedb504076f720 0x7fffe0303fff9c13 0xeeffffc0607fff38

def z829 : W := mkw 0x2907087250e4bc91 0x22520e10e4a1c979 0x9c0701fe03fc7c3a 0xdd380e03fc07f8f8

def z830 : W := mkw 0x2907483450609491 0x22520e9068a0c129 0x0c07e03e00601c18 0x00180fc07c00c038

def z831 : W := mkw 0x02e006010c024208 0x9405c00c02180484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z832 : W := mkw 0xffe49f293e52520c 0xffffc93e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z833 : W := mkw 0x00c106010c22c680 0x0401820c0218458d 0xe3c01e01fc63ffc7 0x3fc7803c03f8c7ff

def z834 : W := mkw 0xffe49f293e525217 0xafffc93e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z835 : W := mkw 0xffb4d58d80000000 0x53ff69ab1b000000 0xffffffcfc000006c 0x0bffffff9f800000

def z836 : W := mkw 0xffb6ddbde2000008 0xfbff6dbb7bc40000 0xffffffffc000007c 0x0bffffffff800000

def z837 : W := mkw 0x00c006410c826200 0x0401800c821904c4 0xf3c01fc1ff83e3e7 0xbfe7803f83ff07c7

def z838 : W := mkw 0xd6f817c9af836308 0x9dadf02f935f06c6 0xf7f81fcfff83e3ef 0xbfeff03f9fff07c7

def z839 : W := mkw 0xd0d017c1ae826308 0x1da1a02f835d04c6 0xf3c01fc1ff83e3e7 0xbfe7803f83ff07c7

def z840 : W := mkw 0xd7b6d59dc0000000 0x73af6dab3b800000 0xf7ffffcfc000006c 0x0befffff9f800000

def z841 : W := mkw 0xd2f817818d034308 0x95a5f02f031a0686 0xf3f81fc1fc03e3e7 0x3fe7f03f83f807c7

def z842 : W := mkw 0xffb6ddbde2100004 0x7bff6dbb7bc42000 0xffffffffc000007c 0x0bffffffff800000

def z843 : W := mkw 0xd2e017412e826208 0x9da5c02e825d04c4 0xf3c01fc1ff83e3e7 0xbfe7803f83ff07c7

def z844 : W := mkw 0xd638f1cea39d2926 0x89ac71e39d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z845 : W := mkw 0xd23851c6a3852928 0x99a470a38d470a52 0x103801ce03800028 0x802070039c070000

def z846 : W := mkw 0x7f6da0003b7b9493 0x82fedb400076f729 0x7fffe0003fff9c03 0xeeffffc0007fff38

def z847 : W := mkw 0xd2e017012e024208 0x9da5c02e025c0484 0x63c01e01fc0383c5 0x22c7803c03f80707

def z848 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0x63c71e01fc63ffc7 0x36c78e3c03f8c7ff

def z849 : W := mkw 0x2907a83050689493 0x22520f5060a0d129 0x0807e03000601c10 0x00100fc06000c038

def z850 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xe3c71e31fc03ffd5 0x33c78e3c63f807ff

def z851 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xe3c01e31fc63ffd7 0x35c7803c63f8c7ff

def z852 : W := mkw 0x036da0003b7b8003 0x8206db400076f700 0x1fffe0003fff8003 0xee3fffc0007fff00

def z853 : W := mkw 0x2907c83450609491 0x62520f9068a0c129 0x0807e03000601c10 0x00100fc06000c038

def z854 : W := mkw 0x7f6ca0003b5b0003 0x82fed9400076b600 0x7fffe0003f9c0001 0xcaffffc0007f3800

def z855 : W := mkw 0x80d817c1af836308 0x9d01b02f835f06c6 0xe3c01fc1ff83e3e7 0xbfc7803f83ff07c7

def z856 : W := mkw 0x03ffe495c92b87b1 0x7607ffc92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z857 : W := mkw 0x7f6da8283b7b8003 0xe2fedb505076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z858 : W := mkw 0x00d006818c024200 0x0401a00d03180484 0xf3f81fc1fc03e3e7 0x3fe7f03f83f807c7

def z859 : W := mkw 0xd6f8f7cdaf9b630a 0xddadf1ef9b5f36c6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z860 : W := mkw 0xd638f1cea39d2922 0xd1ac71e39d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z861 : W := mkw 0x00db6495c92b87a0 0x0401b6c92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z862 : W := mkw 0xd6f8d7cfaf976b0c 0xddadf1af9f5f2ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z863 : W := mkw 0x03ff6495c92b87b9 0xb607fec92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z864 : W := mkw 0xffb6ddbdc0000690 0x77ff6dbb7b80000d 0xffffffffc00003fc 0x0bffffffff800007

def z865 : W := mkw 0x004922423fffffb5 0x0c009244847fffff 0x000000003fffff83 0xf4000000007fffff

def z866 : W := mkw 0x2d07e83e507c9ca7 0x025a0fd07ca0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z867 : W := mkw 0x2d07e836507c9cb3 0x225a0fd06ca0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z868 : W := mkw 0x29c70e314c22c680 0x26538e1c6298458d 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z869 : W := mkw 0xd2b817c1a7816100 0x19a5702f834f02c2 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z870 : W := mkw 0x7f2fa83073799493 0xa2fe5f5060e6f329 0x1c3fe03003fc1c10 0xc0387fc06007f838

def z871 : W := mkw 0xd23811c2a395290c 0x99a4702385472a52 0x103801c0039c0020 0xc020700380073800

def z872 : W := mkw 0x00c006430c866a00 0x0401800c86190cd4 0xffc01fffffffffff 0xffff803fffffffff

def z873 : W := mkw 0x009246d7c4846fa0 0x0401248daf8908df 0x80001fffc0007ffc 0x1100003fff8000ff

def z874 : W := mkw 0x291f68f6d1edbdb1 0x22523ed1eda3db7b 0x1c3fe1fe03fc1c38 0xc0387fc3fc07f838

def z875 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xe3f81fc1fc03e3e5 0x33c7f03f83f807c7

def z876 : W := mkw 0x29c72e315c7ad693 0x26538e5c62b8f5ad 0xebc71e31fc7fffd7 0x7fd78e3c63f8ffff

def z877 : W := mkw 0x836dbb6a0daff807 0x8b06db76d41b5ff0 0x83fffffe0003fc78 0x3307fffffc0007f8

def z878 : W := mkw 0x7f24824236d47804 0x0afe4904846da8f0 0x7fffe0003ffc7c03 0xdeffffc0007ff8f8

def z879 : W := mkw 0x2d07083850609491 0x225a0e1070a0c129 0x0c07003e00601c18 0x00180e007c00c038

def z880 : W := mkw 0xfeb25dbdc0000000 0x11fd64bb7b800000 0xffffffffc000007c 0x0bffffffff800000

def z881 : W := mkw 0x2f6da0003b7b8003 0x825edb400076f700 0x0fffe0003fff8003 0xe61fffc0007fff00

def z882 : W := mkw 0xff37d9bcd0609491 0x73fe6fb379a0c129 0x1c3fe1fe00601c38 0x00387fc3fc00c038

def z883 : W := mkw 0x00d866c78d8f6b20 0x0401b0cd8f1b1ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z884 : W := mkw 0x29c74e355c62d691 0x26538e9c6ab8c5ad 0xefc7fe3ffc63ffdf 0x3fdf8ffc7ff8c7ff

def z885 : W := mkw 0x03ffe495c92b8693 0xf607ffc92b92570d 0x03ffe001c0038384 0x2207ffc003800707

def z886 : W := mkw 0xffe49f293e52520f 0x9fffc93e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z887 : W := mkw 0x80925fffc4846fa8 0x7d0124bfff8908df 0x80001fffc0007ffc 0x1100003fff8000ff

def z888 : W := mkw 0x80d817c18d836308 0x1d01b02f831b06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z889 : W := mkw 0xd2f817c3af876b08 0x9da5f02f875f0ed6 0xf7f81fcfff9fe3ef 0xffeff03f9fff3fc7

def z890 : W := mkw 0x80925fffc4847da4 0x790124bfff8908fb 0x80001fffc0007ffc 0x1100003fff8000ff

def z891 : W := mkw 0xd6f0d78d8c024200 0x55ade1af1b180484 0xf7f8ffcffc03e3ef 0x3feff1ff9ff807c7

def z892 : W := mkw 0x536da0002b2b8003 0x82a6db4000565700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z893 : W := mkw 0x29c60e315c425200 0x26538c1c62b884a4 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z894 : W := mkw 0x28c10e211c62d691 0x0451821c4238c5ad 0xebc01e31fc63ffd7 0x3fd7803c63f8c7ff

def z895 : W := mkw 0x7fb6ccb5c0000000 0x22ff6d996b800000 0xffffffffc000007c 0x0bffffffff800000

def z896 : W := mkw 0xfd965dbdc0000000 0x23fb2cbb7b800000 0xffffffffc000007c 0x0bffffffff800000

def z897 : W := mkw 0x004922423ffffe97 0x8c009244847ffffd 0x000000003fffff83 0xf4000000007fffff

def z898 : W := mkw 0x004922420dafefa0 0x04009244841b5fdf 0x000000003fffff83 0xf4000000007fffff

def z899 : W := mkw 0x001a40d6c1852900 0x00003481ad830a52 0x9c3fe1ffc3ffffbe 0xff387fc3ff87ffff

def z900 : W := mkw 0x2d07e83e506c9cb1 0x625a0fd07ca0d939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z901 : W := mkw 0xfd049b6a36d47804 0x0bfa0936d46da8f0 0xfc07fffe3ffc7c7b 0xddf80ffffc7ff8f8

def z902 : W := mkw 0xd2b25dbdc0000000 0x71a564bb7b800000 0xffffffffc000007c 0x0bffffffff800000

def z903 : W := mkw 0xd3b6d595c0000000 0x73a76dab2b800000 0xffffffffc000007c 0x0bffffffff800000

def z904 : W := mkw 0xd0c817412f836308 0x8da1902e825f06c6 0xf3c01fc1ff83e3e7 0xbfe7803f83ff07c7

def z905 : W := mkw 0xd2f817c18d836300 0x15a5f02f831b06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z906 : W := mkw 0x2dc78e315c72d693 0x265b8f1c62b8e5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z907 : W := mkw 0x2907283050689491 0x22520e5060a0d129 0x0c07e030007c1c10 0x40180fc06000f838

def z908 : W := mkw 0x2907083050609491 0x22520e1060a0c129 0x8807003000607c12 0x1d100e006000c0f8

def z909 : W := mkw 0xfc001b6a36d47804 0x09f80036d46da8f0 0xfc3ffffe3ffc7c7b 0xdff87ffffc7ff8f8

def z910 : W := mkw 0x80925fffc4847fac 0x1d0124bfff8908ff 0x80001fffc0007ffc 0x1100003fff8000ff

def z911 : W := mkw 0x80925ff7c4847fb8 0x3d0124bfef8908ff 0x80001fffc0007ffc 0x1100003fff8000ff

def z912 : W := mkw 0xd2f817c3af876b08 0x9da5f02f875f0ed6 0xf3f81fffff83ffff 0xbfe7f03fffff07ff

def z913 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0x63f81e01ff83e3c7 0xb6c7f03c03ff07c7

def z914 : W := mkw 0x576da0002b3b8003 0x82aedb4000567700 0x77ffe0003f9f8003 0xeeefffc0007f3f00

def z915 : W := mkw 0x29c74e3d5c62d691 0x66538e9c7ab8c5ad 0xebc71e3ffc63ffdf 0x3fd78e3c7ff8c7ff

def z916 : W := mkw 0xd2f81781af034308 0x9da5f02f035e0686 0xe3f81e01fc03e3c7 0x3fc7f03c03f807c7

def z917 : W := mkw 0xffa49d2900000000 0x73ff493a52000000 0xfffffffe00000078 0x0bfffffffc000000

def z918 : W := mkw 0xffa69d3940000000 0x23ff4d3a72800000 0xffffffffc000007c 0x0bffffffff800000

def z919 : W := mkw 0xfe209b6a36d47804 0x59fc4136d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z920 : W := mkw 0x7f6da8283b7b8003 0x82fedb505076f700 0x7fffe03e3fff801b 0xeeffffc07c7fff00

def z921 : W := mkw 0x00c00e210c025200 0x0401801c421804a4 0xe3c01e31fc03ffd7 0x3fc7803c63f807ff

def z922 : W := mkw 0xd2f837c3af8f6b28 0x9da5f06f875f1ed6 0xf3f81fc1ff9fe3e7 0xffe7f03f83ff3fc7

def z923 : W := mkw 0xd2f01781ae024208 0x9da5e02f035c0484 0xf3f81fc1fc03e3e7 0x3fe7f03f83f807c7

def z924 : W := mkw 0x56e8a6012f1b4202 0x84add14c025e3684 0xf7f8fe01ff9fe3c7 0xffeff1fc03ff3fc7

def z925 : W := mkw 0xffb6ddbdc0000000 0x73ff6dbb7b800000 0xffffffffc3fc007e 0xcfffffffff87f800

def z926 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0x73f81fc1ff8383e5 0xa2e7f03f83ff0707

def z927 : W := mkw 0x01c706114c22c691 0x26038e0c2298458d 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z928 : W := mkw 0xd2f81781af034308 0x9da5f02f035e0686 0xf3f81fc1fc0383e5 0x2be7f03f83f80707

def z929 : W := mkw 0xffe49f293e525213 0xf7ffc93e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z930 : W := mkw 0xf8001b6236c47800 0x09f00036c46d88f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z931 : W := mkw 0xd2e817412f836308 0x9da5d02e825f06c6 0xe3c01e01ff83e3c7 0xbfc7803c03ff07c7

def z932 : W := mkw 0x2d07a83a507c9c97 0x225a0f5074a0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z933 : W := mkw 0x7f6da0003b7b8483 0x82fedb400076f709 0x7fffe0003fffff83 0xfeffffc0007fffff

def z934 : W := mkw 0x2d07883050709493 0x225a0f1060a0e129 0x0807003000601c10 0x00100e006000c038

def z935 : W := mkw 0x02f806c18d836308 0x9405f00d831b06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z936 : W := mkw 0x00c806012f034200 0x8401900c025e0684 0xe3c01e01ff83e3c7 0xbfc7803c03ff07c7

def z937 : W := mkw 0x2d07e83e507c8ca3 0x625a0fd07ca0f919 0x0c07e03e007c1c18 0x40180fc07c00f838

def z938 : W := mkw 0xd2f8d7c5af836308 0xdda5f1af8b5f06c6 0xf3f8ffc1ff83e3e7 0xbfe7f1ff83ff07c7

def z939 : W := mkw 0xffb6ddbdd0500000 0x73ff6dbb7ba0a000 0xffffffffc07c007c 0x4bffffffff80f800

def z940 : W := mkw 0x52e006010c024200 0x04a5c00c02180484 0xf3f81e01fc03e3c7 0x3fe7f03c03f807c7

def z941 : W := mkw 0x52f806c1af836300 0x84a5f00d835f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z942 : W := mkw 0xd2f817c3af876b08 0x9da5f02f875f0ed6 0xf3f81fc1ffffffe7 0xffe7f03f83ffffff

def z943 : W := mkw 0x03ffe495c92b87ab 0x9607ffc92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z944 : W := mkw 0xd0c017012e024200 0x0da1802e025c0484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z945 : W := mkw 0xd6f817c1af936308 0x9dadf02f835f26c6 0xf7f81fc1ff9fe3e7 0xffeff03f83ff3fc7

def z946 : W := mkw 0x52f80681af034308 0x94a5f00d035e0686 0xf3f81e01ff83e3c7 0xbfe7f03c03ff07c7

def z947 : W := mkw 0x2d4eca7c6f836308 0xee5a9d94f8df06c6 0x0c07e03e3f83e39b 0xb4180fc07c7f07c7

def z948 : W := mkw 0x00c306115c62d691 0x0401860c22b8c5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z949 : W := mkw 0xd27813c0af836100 0x89a4f027815f06c2 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z950 : W := mkw 0xd6f897c1af836308 0x9dadf12f835f06c6 0xf7f8ffc1ff83e3e7 0xbfeff1ff83ff07c7

def z951 : W := mkw 0x2dc70e315c72d691 0x265b8e1c62b8e5ad 0xefc71e31fc7fffd7 0x7fdf8e3c63f8ffff

def z952 : W := mkw 0xd2f817c3af877b0c 0x9da5f02f875f0ef6 0xf3f81fc1ff83ffe7 0xbfe7f03f83ff07ff

def z953 : W := mkw 0xfbb65db5c0000000 0x33f76cbb6b800000 0xffffffffc000007c 0x0bffffffff800000

def z954 : W := mkw 0xffb6d595c0000000 0x13ff6dab2b800000 0xffffffffc000007c 0x0bffffffff800000

def z955 : W := mkw 0x29c50e211c62d691 0x26538a1c4238c5ad 0xe3c01e01fc63ffc7 0x3fc7803c03f8c7ff

def z956 : W := mkw 0x02f006818c024200 0x1405e00d03180484 0xe3f81e01fc03e3c7 0x3fc7f03c03f807c7

def z957 : W := mkw 0xff34d9ac80000000 0x53fe69b359000000 0xfffffffe00000078 0x0bfffffffc000000

def z958 : W := mkw 0x2907083a50649c95 0x22520e1074a0c939 0x0807003e00601c18 0x00100e007c00c038

def z959 : W := mkw 0xff36d9bcc0000000 0x03fe6db379800000 0xffffffffc000007c 0x0bffffffff800000

def z960 : W := mkw 0x2d07883850609491 0x625a0f1070a0c129 0x0807003000601c10 0x00100e006000c038

def z961 : W := mkw 0xd6f817c9af93630c 0x9dadf02f935f26c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z962 : W := mkw 0x00c806410d836300 0x0401900c821b06c6 0xe3c01e01ff83e3c7 0xbfc7803c03ff07c7

def z963 : W := mkw 0x00d006818c024308 0x1401a00d03180486 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z964 : W := mkw 0x536da0003b7b8003 0x82a6db400076f700 0x73ffe0003fff8003 0xeee7ffc0007fff00

def z965 : W := mkw 0xd6f897c1af93630a 0x9dadf12f835f26c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z966 : W := mkw 0xfc001b6a26846800 0x09f80036d44d08d0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z967 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xfffffe31fc63ffd7 0x3ffffffc63f8c7ff

def z968 : W := mkw 0xfc001b6a14c47800 0x01f80036d42988f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z969 : W := mkw 0xffb6ddbdc00005a0 0x73ff6dbb7b80000b 0xffffffffc00003fc 0x0bffffffff800007

def z970 : W := mkw 0x7f6da000196b8001 0x02fedb400032d700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z971 : W := mkw 0x00d806818d034300 0x0401b00d031a0686 0xe3f81e01fc03e3c7 0x3fc7f03c03f807c7

def z972 : W := mkw 0x03ffe495c92b87b3 0xa607ffc92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z973 : W := mkw 0x29c70e315c62d691 0x26538e1c62b8c5ad 0xffc71e31ffffffd7 0xffff8e3c63ffffff

def z974 : W := mkw 0xd0001b6a26847804 0x09a00036d44d08f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z975 : W := mkw 0xfc001b6a36d47b0c 0x0df80036d46da8f6 0xfc001ffe3ffc7ffb 0xddf8003ffc7ff8ff

def z976 : W := mkw 0x2dc70e395c62d691 0x265b8e1c72b8c5ad 0xefc71e3ffc63ffdf 0x3fdf8e3c7ff8c7ff

def z977 : W := mkw 0x00c006012e024208 0x8c01800c025c0484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z978 : W := mkw 0x50c006012e024200 0x04a1800c025c0484 0xf3c01e01ff83e3c7 0xbfe7803c03ff07c7

def z979 : W := mkw 0xff6db1003b7b800b 0x9bfedb620076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z980 : W := mkw 0x2907483650649cb1 0x22520e906ca0c939 0x0807003e00601c18 0x00100e007c00c038

def z981 : W := mkw 0xfd041b6a36d47804 0x0bfa0836d46da8f0 0xffc71ffe3ffc7c7b 0xdfff8e3ffc7ff8f8

def z982 : W := mkw 0x004922423ffffb0f 0x8c009244847ffff6 0x000000003fffff83 0xf4000000007fffff

def z983 : W := mkw 0xd2f837c1af8b6308 0x9da5f06f835f16c6 0xf7f8ffc1ff9fe3e7 0xffeff1ff83ff3fc7

def z984 : W := mkw 0x5669a0002b3b8002 0x80acd34000567700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z985 : W := mkw 0x29c7ae315c6ad693 0x26538f5c62b8d5ad 0xebc7fe31fc63ffd7 0x3fd78ffc63f8c7ff

def z986 : W := mkw 0x28c30e315c62d680 0x0451861c62b8c5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z987 : W := mkw 0x29c7ce355c62d691 0x66538f9c6ab8c5ad 0xebc7fe31fc63ffd7 0x3fd78ffc63f8c7ff

def z988 : W := mkw 0xd4001b6a36d47804 0x09a80036d46da8f0 0x94001ffe3ffc7c7b 0xd528003ffc7ff8f8

def z989 : W := mkw 0x2dc78e395c62d691 0x665b8f1c72b8c5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z990 : W := mkw 0xff6db1003b7b8003 0x83fedb620076f700 0xffffffc03fff8063 0xefffffff807fff00

def z991 : W := mkw 0x2d07e83e507c9ca4 0x625a0fd07ca0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z992 : W := mkw 0xd638b1caa39d290e 0x99ac716395473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z993 : W := mkw 0x004922423fffefab 0x8c009244847fffdf 0x000000003fffff83 0xf4000000007fffff

def z994 : W := mkw 0xd63871cea39d292c 0x99ac70e39d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z995 : W := mkw 0x00c006010c025690 0x0401800c021804ad 0xe3c01e01fc03ffc7 0x3fc7803c03f807ff

def z996 : W := mkw 0x004922423fffffb3 0x84009244847fffff 0x000000003fffff83 0xf4000000007fffff

def z997 : W := mkw 0x00c206114c024680 0x0401840c2298048d 0xe3c01e31fc03ffd7 0x3fc7803c63f807ff

def z998 : W := mkw 0xd638f1c6a39d292a 0x99ac71e38d473a52 0x1438e1ce039c0028 0xc02871c39c073800

def z999 : W := mkw 0xd2f817cbaf876b0c 0x9da5f02f975f0ed6 0xf3f81fcfff83e3ef 0xbfe7f03f9fff07c7

def z1000 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x7fffe0003ffc0001 0xc0ffffc0007ff800

def z1001 : W := mkw 0xd638f1cea38d2928 0xd9ac71e39d471a52 0x1438e1ce039c0028 0xc02871c39c073800

def z1002 : W := mkw 0xfc925dbdf2500000 0x71f924bb7be4a000 0xfc001ffffffc007f 0xcdf8003ffffff800

def z1003 : W := mkw 0x294d20003b7b8003 0x82529a400076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1004 : W := mkw 0xd2f837c1af9b630a 0x9da5f06f835f36c6 0xf3f81fc1ff9fe3e7 0xffe7f03f83ff3fc7

def z1005 : W := mkw 0xd2f817c3af976b0c 0x9da5f02f875f2ed6 0xf3f81fc1ff9fe3e7 0xffe7f03f83ff3fc7

def z1006 : W := mkw 0xd23811caa385290c 0x99a4702395470a52 0x103801ce03800028 0x802070039c070000

def z1007 : W := mkw 0x01c706115c62d691 0x26038e0c22b8c5ad 0xe3c71e01fc63ffc7 0x3fc78e3c03f8c7ff

def z1008 : W := mkw 0xd2f857c7af876b28 0x9da5f0af8f5f0ed6 0xf3f81fcfff83e3ef 0xbfe7f03f9fff07c7

def z1009 : W := mkw 0xffb6ddbdc0000308 0x77ff6dbb7b800006 0xffffffffc00003fc 0x0bffffffff800007

def z1010 : W := mkw 0x0000024204846800 0x00000004840908d0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z1011 : W := mkw 0x00c006410c826308 0x0c01800c821904c6 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z1012 : W := mkw 0x03ffe495c92b87a8 0xf607ffc92b92570f 0x03ffe001c0038384 0x2207ffc003800707

def z1013 : W := mkw 0x526920003b7b8003 0x80a4d2400076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1014 : W := mkw 0xd6f817cbaf976b0c 0x9dadf02f975f2ed6 0xfff81fffffffffff 0xfffff03fffffffff

def z1015 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0xffffe0303ffffc13 0xffffffc0607ffff8

def z1016 : W := mkw 0xd0d817c1af836300 0x0da1b02f835f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1017 : W := mkw 0x004922423fffffac 0x8c009244847fffff 0x000000003fffff83 0xf4000000007fffff

def z1018 : W := mkw 0x7f6da8203b7b8003 0x82fedb504076f700 0xfffffe303fff8053 0xeffffffc607fff00

def z1019 : W := mkw 0xd2e817412f836200 0x8da5d02e825f06c4 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1020 : W := mkw 0x80925fffc4847fb4 0x2d0124bfff8908ff 0x80001fffc0007ffc 0x1100003fff8000ff

def z1021 : W := mkw 0xfd07197a72f4bc95 0x2bfa0e32f4e5e979 0x1c0701fe03fc1c38 0xc0380e03fc07f838

def z1022 : W := mkw 0xffb6ddbdd0401011 0x73ff6dbb7ba08020 0xffffffffc000007c 0x0bffffffff800000

def z1023 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xe3c01fc1ff83e3e7 0xb5c7803f83ff07c7

def z1024 : W := mkw 0xd6f8b7cbaf9f6b0e 0x9dadf16f975f3ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z1025 : W := mkw 0xa8001b6a14c47804 0x09500036d42988f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z1026 : W := mkw 0xd6f877cfaf9f6b2c 0x9dadf0ef9f5f3ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z1027 : W := mkw 0xa9965dbdc0000000 0x73532cbb7b800000 0xffffffffc000007c 0x0bffffffff800000

def z1028 : W := mkw 0x2bb6ccb5c0000000 0x72576d996b800000 0xffffffffc000007c 0x0bffffffff800000

def z1029 : W := mkw 0xff6db1083b7b8003 0xd3fedb621076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1030 : W := mkw 0x00c806010d034200 0x0401900c021a0684 0xf3f81e01ff83e3c7 0xbfe7f03c03ff07c7

def z1031 : W := mkw 0x29c72e315c6ad691 0x26538e5c62b8d5ad 0xefc7fe31fc7fffd7 0x7fdf8ffc63f8ffff

def z1032 : W := mkw 0xd6f8f7c7af9f6b2a 0x9dadf1ef8f5f3ed6 0xf7f8ffcfff9fe3ef 0xffeff1ff9fff3fc7

def z1033 : W := mkw 0xffb6ddbde2100000 0x73ff6dbb7bc42000 0xffffffffc39c007c 0xcbffffffff873800

def z1034 : W := mkw 0x2b6da0003b7b8003 0x8256db400076f700 0x6bffe0003fff8003 0xeed7ffc0007fff00

def z1035 : W := mkw 0xffb6ddbde2100002 0xf3ff6dbb7bc42000 0xffffffffc000007c 0x0bffffffff800000

def z1036 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xfff81fffff83e3ff 0xbffff03fffff07c7

def z1037 : W := mkw 0xd3b6ddbdc0000000 0x73a76dbb7b800000 0xf3ffffffc000007c 0x0be7ffffff800000

def z1038 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x77ffe0003f9f8001 0xe2efffc0007f3f00

def z1039 : W := mkw 0x7f6da0003b7b830b 0x86fedb400076f706 0x7fffe0003fff8383 0xeeffffc0007fff07

def z1040 : W := mkw 0x29072832506c9cb1 0x22520e5064a0d939 0x08070030007c1c10 0x40100e006000f838

def z1041 : W := mkw 0x28c20e315c425690 0x2451841c62b884ad 0xebc01e31fc63ffd7 0x3fd7803c63f8c7ff

def z1042 : W := mkw 0xd2f81581ab030308 0x95a5f02b03560606 0xf3f81fc1ff8383e7 0xafe7f03f83ff0707

def z1043 : W := mkw 0x2d07883050609491 0x225a0f1060a0c129 0x0c07e03000601c10 0x00180fc06000c038

def z1044 : W := mkw 0x7f6c80003b530000 0x82fed9000076a600 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1045 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0xffffe1fe3fff803b 0xefffffc3fc7fff00

def z1046 : W := mkw 0xffb6ddbdd0400000 0x73ff6dbb7ba08000 0xfffffffffc60007f 0x0ffffffffff8c000

def z1047 : W := mkw 0xd2f81781af034308 0x9da5f02f035e0686 0x73f81e01ff8383c7 0xaee7f03c03ff0707

def z1048 : W := mkw 0x29870e315460d480 0x22530e1c62a8c1a9 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z1049 : W := mkw 0x7b6d20003b6b8001 0x82f6da400076d700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1050 : W := mkw 0x004922423fefffb9 0x8c009244847fdfff 0x000000003fffff83 0xf4000000007fffff

def z1051 : W := mkw 0xfc4939283b7b8003 0x81f892725076f700 0xfc001ffe3fff807b 0xedf8003ffc7fff00

def z1052 : W := mkw 0xd2e817012f034208 0x9da5d02e025e0684 0xf3f81e01ff83e3c7 0xbfe7f03c03ff07c7

def z1053 : W := mkw 0x29c40e211c425211 0x2653881c423884a4 0xebc01e31fc63ffd7 0x3fd7803c63f8c7ff

def z1054 : W := mkw 0x2d07083850709495 0x225a0e1070a0e129 0x0807003000601c10 0x00100e006000c038

def z1055 : W := mkw 0x2dc78e315c62d691 0x265b8f1c62b8c5ad 0xefc7fe31fc63ffd7 0x3fdf8ffc63f8c7ff

def z1056 : W := mkw 0x7f6da0003b7b8693 0x86fedb400076f70d 0x7fffe0003fff8383 0xeeffffc0007fff07

def z1057 : W := mkw 0xfe201b6a36d4780c 0x99fc4036d46da8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z1058 : W := mkw 0x80925fffc4847fb0 0x750124bfff8908ff 0x80001fffc0007ffc 0x1100003fff8000ff

def z1059 : W := mkw 0x2907083050609491 0x22520e1060a0c129 0x0007000000000000 0x00000e0000000000

def z1060 : W := mkw 0xd2f017c1ae826200 0x1da5e02f835d04c4 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1061 : W := mkw 0xffb6ddbdc0000480 0x73ff6dbb7b800009 0xffffffffc0007ffc 0x1bffffffff8000ff

def z1062 : W := mkw 0xd6f897c9af836308 0xddadf12f935f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1063 : W := mkw 0xff249b6a36d47804 0x0bfe4936d46da8f0 0xffc01ffe3ffc7c7b 0xddff803ffc7ff8f8

def z1064 : W := mkw 0x80001b6a36d47804 0x09000036d46da8f0 0x9c001ffe3ffc7c7b 0xdd38003ffc7ff8f8

def z1065 : W := mkw 0x7f6da0003b7b8003 0x82fedb400076f700 0x63ffe0003fff8003 0xe6c7ffc0007fff00

def z1066 : W := mkw 0x576da0003b7b8003 0x82aedb400076f700 0x17ffe0003fff8003 0xe62fffc0007fff00

def z1067 : W := mkw 0xd2f857c5af836308 0x9da5f0af8b5f06c6 0xf7f8ffcfff83e3ef 0xbfeff1ff9fff07c7

def z1068 : W := mkw 0x80c017010c024208 0x1d01802e02180484 0xe3c01e01fc03e3c7 0x3fc7803c03f807c7

def z1069 : W := mkw 0x2dc70e395c72d695 0x265b8e1c72b8e5ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z1070 : W := mkw 0x00d806c1af836308 0x8c01b00d835f06c6 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1071 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xfff81fc1ffffe3e7 0xfffff03f83ffffc7

def z1072 : W := mkw 0xd23831c2a38d2928 0x99a4706385471a52 0x103801c0039c0020 0xc020700380073800

def z1073 : W := mkw 0xfe201b6a36d47804 0x09fc4036d46da8f0 0xfff81ffe3ffc7c7b 0xdffff03ffc7ff8f8

def z1074 : W := mkw 0x29c506011c62d691 0x06538a0c0238c5ad 0xebc71e01fc63ffc7 0x3fd78e3c03f8c7ff

def z1075 : W := mkw 0xfe209b6a36d47804 0x09fc4136d46da8f0 0xfc38fffe3ffc7c7b 0xddf871fffc7ff8f8

def z1076 : W := mkw 0x00c30e315c62d691 0x2401861c62b8c5ad 0xe3c01e31fc63ffd7 0x3fc7803c63f8c7ff

def z1077 : W := mkw 0x2d07683e507c9cb5 0x225a0ed07ca0f939 0x0c07e03e007c1c18 0x40180fc07c00f838

def z1078 : W := mkw 0xd2f81781af034200 0x95a5f02f035e0684 0xf3f81fc1ff83e3e7 0xbfe7f03f83ff07c7

def z1079 : W := mkw 0x7d4d20003b7b8001 0x02fa9a400076f700 0x7fffe0003fff8003 0xeeffffc0007fff00

def z1080 : W := mkw 0x29470a305c62d481 0x02528e1460b8c5a9 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z1081 : W := mkw 0xd2f017c18c826308 0x1da5e02f831904c6 0xf3f81fc1fc03e3e7 0x3fe7f03f83f807c7

def z1082 : W := mkw 0xffe49f293e525215 0x7fffc93e527ca4a4 0x63c01e003c000041 0x00c7803c00780000

def z1083 : W := mkw 0x2c000a6a14d47804 0x00580014d429a8f0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z1084 : W := mkw 0xd2f817c1af836308 0x9da5f02f835f06c6 0xfbf81ff1ffe3fff7 0xbff7f03fe3ffc7ff

def z1085 : W := mkw 0xfc00134236d46800 0x09f80026846da8d0 0xfc001ffe3ffc7c7b 0xddf8003ffc7ff8f8

def z1086 : W := mkw 0x00c30e314c22d690 0x2401861c629845ad 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

def z1087 : W := mkw 0x2907083250649c91 0x22520e1064a0c939 0x0c07003e007c1c18 0x40180e007c00f838

def z1088 : W := mkw 0x29c50e211c62d201 0x06538a1c4238c5a4 0xebc71e31fc63ffd7 0x3fd78e3c63f8c7ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z4,z7,z5,z6]),(1,[z1,z2,z4,z5,z8,z6]),(0,[z1,z2,z9,z3,z4,z5,z6])],[(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6]),(0,[z1,z12,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z14]),(0,[z1,z2,z3,z15,z4,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z17,z18]),(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z20,z3,z4,z5,z6])],[(0,[z21,z1,z2,z3,z4,z5,z6]),(1,[z22,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z24]),(0,[z25,z2,z3,z4,z26,z5,z6]),(0,[z1,z27,z2,z28,z3,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z1,z23,z2,z3,z5,z6,z31]),(0,[z1,z2,z3,z4,z32,z5,z6])],[(0,[z1,z33,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z34,z6]),(0,[z1,z2,z35,z3,z4,z5,z6]),(0,[z1,z2,z36,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6])],[(0,[z1,z27,z2,z3,z5,z38,z6]),(0,[z1,z23,z2,z3,z5,z6,z39]),(0,[z1,z2,z3,z4,z40,z5,z6]),(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z1,z42,z3,z4,z43,z5,z6]),(1,[z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z1,z2,z46,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z47,z6]),(0,[z1,z2,z3,z4,z5,z48,z6])],[(1,[z1,z49,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z50]),(0,[z1,z2,z51,z4,z5,z6,z52])]],
   [[(0,[z1,z2,z53,z3,z4,z5,z6]),(0,[z54,z1,z42,z2,z3,z4,z6]),(0,[z1,z27,z2,z3,z5,z55,z6]),(0,[z1,z2,z56,z3,z4,z5,z6]),(0,[z1,z57,z2,z3,z4,z5,z6])],[(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z59,z5,z6]),(1,[z1,z23,z27,z3,z5,z6]),(1,[z1,z2,z60,z61,z5,z6]),(0,[z1,z2,z3,z62,z4,z5,z6]),(0,[z1,z2,z3,z4,z63,z5,z6])],[(0,[z1,z2,z64,z3,z4,z5,z6]),(0,[z54,z2,z3,z4,z5,z38,z6]),(0,[z1,z2,z65,z3,z4,z5,z6])],[(0,[z1,z27,z2,z53,z3,z5,z6]),(0,[z1,z66,z2,z3,z59,z5,z6]),(0,[z1,z2,z3,z67,z4,z5,z6]),(0,[z1,z2,z3,z68,z4,z5,z6]),(0,[z1,z69,z2,z28,z4,z5,z6])],[(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z1,z71,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z72,z6]),(0,[z1,z73,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z76,z4,z5,z6]),(0,[z1,z2,z77,z3,z4,z5,z6]),(0,[z78,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z79]),(0,[z1,z2,z3,z4,z80,z5,z6])],[(1,[z1,z81,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z82,z6]),(0,[z1,z23,z2,z3,z83,z5,z6]),(0,[z1,z84,z3,z85,z4,z5,z6]),(0,[z1,z86,z2,z3,z87,z5,z6])]],
   [[(0,[z1,z88,z2,z3,z4,z5,z6]),(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z90,z3,z4,z5,z6]),(0,[z1,z2,z3,z91,z4,z5,z6]),(0,[z1,z2,z28,z3,z4,z5,z6])],[(0,[z1,z2,z92,z4,z93,z5,z6]),(0,[z94,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z95]),(0,[z1,z96,z2,z97,z4,z5,z6]),(0,[z1,z98,z2,z3,z4,z5,z6]),(0,[z1,z2,z99,z3,z4,z5,z6])],[(0,[z1,z2,z3,z100,z4,z5,z6]),(0,[z1,z2,z3,z4,z101,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z14]),(0,[z1,z23,z103,z2,z3,z5,z6]),(1,[z1,z2,z3,z104,z5,z6]),(0,[z1,z66,z2,z3,z105,z5,z6])],[(0,[z1,z2,z3,z106,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z107,z6]),(0,[z1,z2,z108,z3,z4,z5,z6]),(0,[z1,z109,z3,z4,z93,z5,z6]),(0,[z1,z110,z2,z3,z4,z5,z6]),(0,[z1,z2,z111,z3,z5,z6,z112]),(0,[z1,z2,z113,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z114,z5,z6]),(0,[z1,z115,z23,z2,z3,z5,z6]),(1,[z1,z116,z2,z3,z5,z6]),(0,[z1,z117,z3,z4,z5,z6,z112]),(0,[z1,z2,z118,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z119]),(0,[z1,z2,z3,z120,z4,z5,z6]),(1,[z1,z121,z3,z4,z5,z6])],[(1,[z1,z88,z2,z3,z5,z6]),(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z1,z84,z3,z4,z123,z5,z6]),(0,[z1,z2,z3,z124,z4,z5,z6]),(0,[z1,z2,z125,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z126]),(0,[z1,z127,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z23,z2,z128,z3,z5,z6]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z14])],[(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z1,z2,z132,z3,z4,z5,z6]),(0,[z1,z2,z3,z133,z4,z5,z6]),(0,[z1,z134,z2,z3,z4,z5,z6]),(0,[z1,z66,z2,z135,z3,z4,z6]),(0,[z1,z2,z136,z3,z5,z6,z137])],[(0,[z1,z2,z138,z3,z4,z5,z6]),(0,[z1,z23,z66,z2,z3,z5,z6]),(0,[z1,z2,z3,z104,z4,z5,z6])],[(0,[z1,z2,z139,z3,z4,z5,z6]),(1,[z1,z84,z23,z3,z5,z6]),(0,[z1,z2,z3,z87,z4,z5,z6])],[(0,[z140,z2,z128,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z141]),(0,[z1,z23,z103,z3,z4,z5,z6]),(0,[z142,z1,z2,z3,z4,z5,z6]),(1,[z1,z117,z3,z4,z5,z112]),(1,[z1,z86,z2,z136,z3,z5])],[(0,[z1,z143,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z87,z5,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z1,z145,z2,z3,z4,z5,z6])],[(0,[z1,z146,z2,z128,z3,z5,z6]),(1,[z1,z23,z3,z5,z6,z112]),(0,[z1,z2,z147,z3,z4,z5,z6])],[(0,[z1,z2,z148,z3,z4,z5,z6]),(0,[z1,z23,z29,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z1,z2,z3,z4,z5,z150,z6])]],
   [[(0,[z151,z1,z2,z3,z4,z5,z6]),(0,[z22,z1,z3,z85,z4,z5,z6]),(0,[z152,z1,z96,z2,z4,z5,z6]),(0,[z1,z42,z27,z2,z3,z5,z6]),(0,[z1,z153,z2,z3,z4,z5,z6]),(0,[z1,z154,z2,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z1,z157,z2,z3,z4,z5,z6])],[(0,[z158,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z159,z5,z6]),(0,[z54,z1,z2,z3,z4,z26,z6])],[(1,[z140,z128,z3,z4,z5,z6]),(0,[z1,z117,z2,z3,z4,z5,z112])],[(0,[z2,z53,z3,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z52])],[(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z162,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z163,z6]),(0,[z1,z164,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z165,z6]),(0,[z1,z2,z3,z4,z5,z166,z6]),(0,[z167,z1,z2,z3,z4,z5,z6]),(0,[z1,z168,z2,z3,z4,z5,z6]),(0,[z1,z169,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z170,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(0,[z1,z60,z113,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z18,z6])],[(0,[z22,z1,z2,z3,z172,z5,z6]),(0,[z1,z2,z3,z4,z5,z173,z6]),(0,[z25,z1,z2,z3,z105,z4,z6])]],
   [[(0,[z1,z81,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z59,z5,z174,z6]),(0,[z1,z2,z3,z4,z159,z5,z6]),(1,[z1,z175,z2,z3,z4,z5]),(1,[z1,z2,z3,z176,z4,z6]),(0,[z177,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z178,z5,z6])],[(0,[z1,z2,z3,z4,z5,z179,z6]),(0,[z25,z1,z103,z2,z3,z4,z6]),(0,[z1,z27,z2,z3,z26,z5,z6]),(1,[z102,z2,z3,z4,z5,z14]),(0,[z1,z2,z3,z180,z4,z5,z6]),(0,[z1,z84,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z181,z4,z5,z6]),(0,[z1,z2,z28,z3,z182,z4,z5]),(0,[z1,z2,z121,z3,z4,z5,z6])],[(0,[z1,z3,z85,z4,z183,z5,z6]),(0,[z1,z103,z3,z4,z5,z55,z6])],[(0,[z1,z184,z2,z3,z4,z5,z6]),(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z1,z3,z4,z186,z5,z174,z6]),(0,[z1,z2,z162,z4,z5,z6,z52])],[(0,[z102,z1,z23,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z187]),(0,[z1,z2,z3,z4,z188,z5,z6]),(0,[z1,z2,z189,z3,z5,z6,z31]),(1,[z1,z190,z2,z191,z4,z5]),(0,[z1,z2,z3,z4,z192,z5,z52]),(0,[z1,z2,z3,z4,z5,z193,z6])],[(0,[z1,z194,z2,z3,z4,z5,z6]),(0,[z1,z27,z96,z2,z3,z5,z6]),(0,[z1,z110,z2,z97,z4,z5,z6]),(0,[z1,z27,z2,z3,z43,z5,z6]),(0,[z1,z2,z195,z3,z4,z5,z6])],[(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z152,z1,z23,z2,z3,z5,z6]),(0,[z1,z197,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z198,z5,z6]),(1,[z1,z2,z199,z3,z5,z6]),(0,[z1,z2,z3,z200,z4,z5,z6]),(0,[z1,z2,z3,z51,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z172,z5,z6]),(0,[z54,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z201,z4,z5,z6]),(0,[z202,z1,z2,z3,z4,z5,z6]),(0,[z1,z86,z2,z136,z3,z5,z6]),(0,[z1,z2,z3,z203,z4,z5,z6])],[(0,[z204,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z205,z4,z5,z6]),(0,[z1,z206,z2,z3,z4,z5,z6]),(0,[z1,z207,z2,z3,z4,z5,z6]),(0,[z1,z2,z60,z3,z5,z6,z31])],[],[(1,[z1,z208,z2,z3,z4,z6]),(0,[z1,z2,z3,z209,z4,z5,z6]),(0,[z210,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z211,z3,z4,z5,z6]),(0,[z212,z1,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z60,z3,z5,z6]),(0,[z1,z27,z2,z3,z61,z5,z6]),(0,[z213,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z189,z5,z6,z31])],[(0,[z102,z1,z27,z2,z3,z5,z6]),(0,[z214,z1,z2,z3,z87,z4,z5]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z1,z86,z2,z3,z4,z5,z137])],[(0,[z1,z23,z3,z4,z43,z5,z6]),(0,[z1,z2,z216,z3,z4,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6])],[(0,[z25,z1,z2,z3,z4,z38,z6]),(0,[z1,z2,z3,z85,z4,z5,z6]),(0,[z1,z2,z3,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z218]),(0,[z219,z1,z2,z3,z4,z5,z6])],[(0,[z152,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z220]),(0,[z1,z221,z2,z3,z4,z5,z6]),(0,[z222,z1,z2,z3,z4,z5,z6]),(0,[z1,z223,z27,z2,z3,z5,z6]),(0,[z1,z2,z224,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z225,z6]),(0,[z1,z2,z226,z3,z4,z5,z6])]],
   [[(0,[z214,z1,z23,z2,z3,z5,z6]),(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z2,z3,z228,z4,z5,z6])],[(0,[z1,z2,z229,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z230]),(0,[z231,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z232,z4,z5,z6]),(0,[z233,z1,z2,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z60,z61,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z234,z6])],[(1,[z1,z146,z2,z3,z5,z6]),(0,[z152,z1,z2,z189,z4,z5,z6]),(0,[z210,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z235,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z236,z6]),(0,[z1,z237,z2,z3,z4,z5,z6]),(0,[z1,z2,z238,z3,z4,z5,z6]),(0,[z239,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(1,[z1,z240,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z1,z242,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z243,z5,z6]),(0,[z1,z3,z97,z85,z4,z5,z6]),(0,[z1,z2,z3,z4,z123,z5,z6]),(0,[z1,z2,z3,z4,z5,z174,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z1,z2,z3,z245,z4,z5,z6])],[(0,[z1,z49,z2,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z5,z6])],[(0,[z1,z27,z3,z85,z4,z5,z6]),(0,[z1,z117,z2,z3,z4,z123,z5])]],
   [[(0,[z233,z2,z3,z160,z4,z5,z6]),(0,[z214,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z246,z6]),(0,[z1,z103,z2,z3,z4,z55,z6]),(1,[z1,z2,z3,z4,z192,z52])],[(0,[z247,z1,z2,z3,z4,z5,z6]),(0,[z54,z25,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z248,z6,z14]),(0,[z214,z1,z86,z2,z3,z4,z5]),(0,[z1,z96,z2,z249,z4,z5,z6]),(0,[z1,z2,z3,z250,z4,z5,z6]),(0,[z1,z2,z251,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z252]),(0,[z1,z2,z3,z253,z4,z5,z6])],[(0,[z1,z2,z3,z254,z4,z5,z6]),(0,[z1,z255,z23,z2,z3,z5,z6]),(0,[z1,z256,z2,z3,z4,z5,z6]),(1,[z1,z2,z28,z4,z18,z6]),(0,[z1,z2,z3,z4,z5,z257,z6])],[(0,[z1,z81,z2,z128,z4,z5,z6]),(0,[z1,z2,z258,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z259]),(0,[z1,z260,z2,z3,z4,z5,z6]),(0,[z1,z261,z2,z3,z4,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6])],[(0,[z1,z23,z117,z2,z3,z5,z6]),(0,[z1,z2,z3,z263,z4,z5,z6]),(0,[z1,z190,z2,z4,z5,z18,z6])],[(0,[z1,z264,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z265,z4,z5,z6]),(0,[z1,z2,z3,z266,z4,z5,z6])],[(0,[z267,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z268,z3,z4,z5,z6]),(0,[z269,z1,z2,z3,z4,z5,z6]),(0,[z1,z23,z23,z2,z3,z5,z6]),(0,[z1,z23,z2,z3,z61,z5,z6]),(1,[z1,z84,z3,z4,z123,z5]),(0,[z1,z2,z3,z4,z5,z270,z6]),(0,[z78,z1,z29,z2,z3,z4,z5])]],
   [[(0,[z1,z271,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z249,z3,z5,z6]),(1,[z1,z2,z3,z272,z5,z6])],[(0,[z1,z2,z3,z4,z273,z5,z6]),(0,[z1,z2,z3,z274,z4,z5,z6]),(0,[z1,z275,z2,z3,z4,z5,z6]),(0,[z78,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z276,z4,z5,z6]),(0,[z1,z27,z2,z189,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z277,z6]),(0,[z1,z110,z249,z3,z4,z5,z6]),(0,[z1,z2,z278,z279,z4,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z281,z3,z4,z5,z6]),(0,[z1,z27,z282,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z283,z5,z6]),(0,[z1,z27,z2,z3,z85,z5,z6]),(0,[z1,z2,z3,z284,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z6])],[(0,[z1,z2,z279,z191,z4,z5,z6]),(0,[z1,z287,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z288,z4,z5,z6]),(0,[z1,z2,z3,z4,z192,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z289]),(0,[z1,z69,z27,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z290,z5,z6]),(0,[z210,z2,z3,z4,z93,z5,z6]),(0,[z1,z291,z2,z3,z4,z5,z6]),(1,[z1,z287,z3,z4,z5,z6]),(0,[z1,z2,z292,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z137])],[(0,[z102,z1,z117,z2,z3,z4,z5]),(0,[z1,z23,z27,z2,z3,z5,z6]),(0,[z1,z27,z2,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z2,z3,z4,z5,z6]),(1,[z1,z2,z293,z4,z5,z6]),(1,[z1,z2,z3,z294,z5,z6]),(0,[z1,z2,z3,z295,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z296]),(0,[z1,z2,z3,z4,z297,z5,z6]),(0,[z1,z2,z3,z4,z5,z298,z6]),(0,[z78,z1,z2,z3,z4,z5,z52])],[(0,[z1,z2,z3,z299,z4,z5,z6]),(0,[z1,z66,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z300,z4,z5,z6]),(0,[z301,z1,z2,z3,z4,z5,z6])],[(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z302,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z303]),(0,[z1,z23,z2,z3,z105,z5,z6]),(0,[z1,z27,z2,z304,z3,z5,z6]),(0,[z1,z27,z2,z3,z279,z5,z6]),(1,[z1,z2,z278,z4,z5,z252])],[(0,[z214,z2,z3,z4,z5,z248,z6]),(0,[z1,z23,z3,z97,z4,z5,z6])],[(0,[z1,z2,z3,z4,z305,z5,z6]),(0,[z1,z23,z2,z3,z160,z5,z6]),(1,[z1,z2,z3,z182,z4,z5]),(0,[z1,z69,z2,z4,z5,z6,z252]),(0,[z1,z306,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z307]),(0,[z1,z308,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z135,z3,z5,z6]),(0,[z1,z309,z2,z3,z4,z5,z6]),(0,[z1,z2,z310,z3,z4,z5,z6])],[(0,[z204,z1,z2,z3,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z294,z5,z6]),(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z313,z5,z6]),(0,[z1,z314,z2,z3,z4,z5,z6]),(0,[z1,z2,z135,z3,z5,z174,z6]),(0,[z1,z315,z2,z3,z4,z5,z6])]],
   [[(0,[z54,z1,z2,z3,z159,z5,z6]),(0,[z25,z1,z42,z2,z3,z4,z6]),(0,[z1,z42,z2,z3,z4,z43,z6]),(0,[z1,z66,z2,z135,z3,z5,z6]),(0,[z316,z1,z2,z3,z4,z5,z6])],[(0,[z1,z317,z2,z128,z3,z4,z5]),(0,[z318,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z319,z4,z5]),(0,[z320,z1,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z321,z6]),(0,[z1,z23,z27,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z4,z5,z6]),(0,[z322,z1,z2,z3,z4,z5,z6])],[(0,[z22,z282,z2,z3,z4,z5,z6]),(0,[z25,z1,z23,z2,z3,z5,z6]),(0,[z1,z249,z3,z97,z4,z5,z6]),(0,[z1,z323,z23,z2,z3,z5,z6]),(0,[z1,z23,z2,z28,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z324,z6])],[(0,[z233,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z325]),(0,[z54,z1,z66,z2,z3,z4,z6]),(0,[z214,z1,z117,z2,z3,z4,z5]),(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z1,z327,z23,z2,z3,z5,z6]),(0,[z1,z328,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z18,z6])],[(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z1,z330,z27,z2,z3,z5,z6]),(0,[z331,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z324,z6])],[(0,[z1,z2,z3,z332,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z38,z6]),(0,[z1,z2,z3,z4,z333,z5,z6]),(0,[z1,z334,z2,z3,z4,z5,z6]),(0,[z1,z2,z28,z4,z5,z18,z6]),(0,[z1,z2,z3,z4,z5,z52,z252]),(0,[z1,z2,z135,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z335,z6])],[(0,[z214,z1,z2,z3,z4,z5,z6]),(0,[z1,z110,z2,z249,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z336,z6]),(0,[z1,z2,z3,z4,z5,z337,z6]),(0,[z1,z2,z136,z3,z87,z4,z5]),(0,[z1,z2,z3,z4,z338,z5,z6])],[(0,[z339,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z340,z6]),(0,[z1,z23,z2,z3,z5,z55,z6]),(0,[z1,z27,z2,z3,z40,z5,z6]),(0,[z1,z2,z341,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z342,z4,z5,z6]),(0,[z1,z2,z3,z343,z4,z5,z6]),(1,[z1,z103,z3,z4,z55,z6]),(0,[z1,z2,z3,z344,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z345])],[(0,[z346,z1,z2,z3,z4,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z14])],[(0,[z1,z23,z2,z53,z3,z5,z6]),(0,[z25,z1,z27,z2,z3,z5,z6]),(0,[z1,z27,z2,z3,z192,z5,z6]),(0,[z1,z2,z3,z4,z347,z5,z6])],[(0,[z1,z2,z3,z348,z4,z5,z6]),(0,[z1,z2,z349,z3,z4,z5,z6])],[(0,[z1,z350,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z351]),(0,[z1,z2,z3,z191,z4,z5,z52])],[(1,[z1,z352,z2,z4,z5,z6]),(0,[z1,z2,z353,z3,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z6]),(0,[z1,z2,z3,z354,z4,z5,z6])],[(0,[z1,z2,z3,z355,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z356]),(0,[z1,z2,z357,z3,z4,z5,z6]),(0,[z1,z190,z2,z3,z191,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z358,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z359]),(0,[z1,z360,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z361,z5,z6]),(0,[z1,z2,z3,z87,z5,z6,z137])],[(0,[z1,z2,z3,z4,z362,z5,z6]),(0,[z1,z103,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z87,z4,z5,z137])],[(0,[z1,z363,z2,z3,z4,z5,z6]),(0,[z1,z364,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z365,z5,z6]),(0,[z1,z84,z2,z3,z4,z5,z112]),(0,[z1,z2,z278,z3,z4,z324,z6]),(0,[z366,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z172,z5,z6]),(0,[z1,z2,z191,z4,z5,z6,z252])],[(0,[z1,z2,z3,z319,z4,z93,z5]),(0,[z78,z1,z2,z3,z279,z4,z6]),(0,[z1,z367,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z368,z4,z5,z6])],[(0,[z1,z369,z2,z3,z4,z5,z6]),(0,[z1,z370,z2,z3,z4,z5,z6])],[(0,[z204,z2,z3,z59,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z6,z14]),(0,[z1,z27,z2,z3,z97,z5,z6]),(1,[z1,z371,z2,z3,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6])]],
   [[(0,[z1,z373,z2,z3,z4,z5,z6]),(0,[z1,z2,z189,z3,z61,z5,z6]),(0,[z1,z2,z3,z374,z4,z5,z6])],[(0,[z1,z33,z2,z128,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z375,z6]),(0,[z1,z2,z3,z4,z5,z6,z376]),(0,[z1,z2,z3,z4,z5,z6,z377]),(0,[z1,z378,z2,z3,z4,z5,z6])],[(0,[z1,z2,z379,z3,z4,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6])],[(0,[z1,z381,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z191,z4,z5])],[(0,[z1,z382,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z383,z6]),(0,[z1,z2,z60,z3,z61,z5,z6])],[(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z385,z1,z27,z2,z3,z5,z6])],[(0,[z386,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z387,z6]),(0,[z1,z3,z85,z4,z5,z6,z112])],[(0,[z152,z1,z2,z160,z4,z5,z6]),(0,[z388,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z389,z4,z5,z6]),(0,[z1,z116,z2,z3,z43,z5,z6]),(0,[z1,z2,z28,z191,z4,z5,z6])]],
   [[(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z391,z4,z5,z6]),(0,[z1,z2,z3,z392,z4,z5,z6]),(0,[z1,z190,z2,z3,z4,z5,z252])],[(0,[z1,z2,z3,z4,z5,z393,z6]),(0,[z1,z2,z3,z394,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z395]),(0,[z1,z2,z278,z3,z176,z4,z6])],[(0,[z396,z1,z2,z3,z4,z5,z6])],[(0,[z1,z397,z2,z3,z4,z5,z6]),(0,[z1,z86,z23,z2,z3,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z52]),(0,[z1,z287,z3,z4,z5,z174,z6])],[(0,[z1,z115,z2,z3,z4,z5,z6]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z399,z5,z6]),(0,[z1,z400,z2,z3,z4,z5,z6])],[(0,[z1,z401,z2,z3,z4,z5,z6]),(0,[z1,z402,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z403,z5,z6]),(0,[z1,z27,z2,z3,z5,z18,z6]),(0,[z1,z27,z2,z278,z3,z5,z6]),(0,[z1,z2,z3,z4,z404,z5,z6]),(0,[z1,z190,z2,z3,z4,z192,z5])]],
   [[(0,[z1,z2,z405,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z26,z5,z6]),(0,[z1,z406,z2,z3,z4,z5,z6]),(0,[z1,z323,z2,z3,z4,z5,z6]),(0,[z1,z407,z23,z2,z3,z5,z6]),(0,[z1,z2,z60,z189,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z252]),(0,[z1,z408,z2,z3,z4,z5,z6]),(0,[z1,z2,z409,z3,z4,z5,z6])],[(0,[z102,z2,z3,z4,z5,z6,z14]),(0,[z1,z2,z3,z410,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z411]),(0,[z1,z2,z28,z3,z4,z5,z412])],[(0,[z1,z23,z2,z3,z97,z5,z6]),(0,[z1,z2,z3,z4,z413,z5,z6]),(0,[z1,z2,z3,z191,z4,z5,z6])],[(0,[z1,z414,z2,z3,z4,z5,z6]),(1,[z54,z2,z3,z4,z38,z6]),(0,[z1,z23,z42,z2,z3,z5,z6]),(0,[z1,z86,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z112]),(0,[z1,z2,z3,z4,z415,z5,z6]),(0,[z1,z2,z4,z5,z18,z6,z252]),(0,[z1,z2,z416,z3,z4,z5,z6])],[(0,[z2,z3,z59,z4,z93,z5,z6]),(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z1,z417,z2,z3,z4,z5,z6]),(0,[z1,z23,z96,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z418]),(0,[z1,z23,z2,z3,z43,z5,z6]),(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z1,z420,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z421,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z248,z6]),(0,[z1,z3,z4,z123,z5,z6,z112]),(0,[z1,z2,z422,z3,z4,z5,z6])],[(0,[z1,z2,z249,z3,z4,z5,z6]),(0,[z423,z1,z23,z2,z3,z5,z6]),(0,[z1,z424,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z317,z2,z3,z4,z5,z6]),(0,[z1,z84,z2,z3,z4,z123,z5]),(0,[z1,z2,z425,z3,z4,z5,z6]),(0,[z1,z2,z3,z426,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z427])],[(0,[z282,z2,z128,z3,z4,z5,z6]),(0,[z1,z428,z2,z3,z4,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z252])],[(0,[z1,z2,z3,z429,z4,z5,z6]),(0,[z1,z430,z2,z3,z4,z5,z6])],[(0,[z1,z431,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z432,z6]),(0,[z1,z2,z3,z4,z5,z433,z6]),(0,[z1,z2,z434,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z435,z5,z6]),(0,[z1,z29,z2,z3,z4,z192,z5])],[(0,[z1,z2,z3,z4,z5,z6,z436]),(0,[z1,z2,z3,z4,z437,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z438]),(0,[z1,z439,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z440,z4,z5,z6]),(1,[z1,z2,z92,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z441]),(1,[z214,z2,z3,z4,z5,z248]),(0,[z1,z2,z3,z4,z5,z6,z442])],[(0,[z1,z2,z3,z4,z443,z5,z6]),(0,[z1,z2,z3,z444,z4,z5,z6]),(0,[z1,z2,z445,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z446,z5,z6]),(0,[z1,z2,z3,z447,z4,z5,z6])],[(0,[z1,z2,z293,z4,z93,z5,z6]),(0,[z1,z240,z2,z3,z4,z93,z5]),(0,[z1,z2,z3,z4,z448,z5,z6]),(0,[z1,z2,z199,z3,z97,z5,z6])]],
   [[(0,[z1,z2,z3,z449,z4,z5,z6]),(0,[z1,z450,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z6,z52])],[(0,[z1,z2,z3,z4,z5,z6,z451]),(0,[z1,z27,z2,z3,z183,z5,z6]),(0,[z1,z2,z3,z4,z5,z452,z6])],[(0,[z1,z453,z2,z3,z4,z5,z6]),(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z1,z455,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z456]),(1,[z1,z2,z3,z457,z5,z6]),(0,[z78,z1,z2,z3,z4,z192,z6]),(1,[z1,z2,z51,z4,z5,z6])],[(0,[z140,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z458,z5,z6]),(0,[z1,z2,z459,z3,z4,z5,z6]),(0,[z1,z2,z249,z3,z272,z5,z6]),(0,[z1,z23,z2,z3,z5,z18,z6]),(0,[z1,z27,z2,z3,z276,z5,z6])],[(0,[z1,z2,z3,z460,z4,z5,z6]),(0,[z1,z2,z461,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z105,z4,z6]),(0,[z1,z2,z3,z4,z5,z462,z6]),(1,[z1,z2,z139,z3,z5,z6]),(0,[z1,z371,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z123,z457,z5,z6])],[(0,[z1,z2,z463,z3,z4,z5,z6]),(0,[z54,z1,z103,z2,z3,z4,z6]),(0,[z1,z23,z2,z3,z250,z5,z6]),(0,[z1,z27,z2,z3,z123,z5,z6]),(0,[z1,z190,z27,z2,z3,z5,z6]),(0,[z1,z27,z2,z3,z5,z174,z6]),(0,[z1,z464,z2,z3,z4,z5,z6]),(0,[z1,z465,z136,z3,z4,z5,z6])],[(0,[z1,z2,z189,z4,z5,z6,z31]),(0,[z1,z2,z3,z4,z5,z6,z31]),(0,[z1,z2,z466,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z467,z5,z6])]],
   [[(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z468,z4,z5,z6]),(0,[z1,z469,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z470,z4,z5,z6]),(0,[z1,z2,z3,z471,z4,z5,z6]),(0,[z1,z2,z3,z272,z4,z5,z6]),(0,[z1,z12,z23,z2,z3,z5,z6]),(0,[z1,z23,z3,z4,z183,z5,z6]),(0,[z1,z223,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z39]),(0,[z1,z27,z2,z3,z5,z246,z6]),(0,[z1,z2,z3,z4,z457,z5,z6]),(0,[z1,z2,z3,z4,z5,z472,z6]),(0,[z1,z86,z2,z136,z3,z4,z5])],[(0,[z1,z2,z3,z473,z4,z5,z6]),(0,[z22,z1,z128,z3,z4,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z1,z96,z3,z97,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z112]),(0,[z1,z69,z2,z3,z4,z18,z6]),(0,[z1,z2,z3,z4,z5,z6,z475])],[(0,[z140,z1,z27,z2,z3,z5,z6]),(0,[z476,z1,z2,z3,z4,z5,z6]),(0,[z1,z477,z2,z3,z4,z5,z6]),(0,[z1,z2,z249,z3,z294,z5,z6]),(0,[z1,z23,z2,z478,z3,z5,z6]),(0,[z1,z479,z2,z3,z4,z5,z6])],[(0,[z1,z2,z480,z3,z4,z5,z6]),(0,[z210,z1,z2,z3,z4,z5,z6]),(0,[z1,z481,z2,z3,z4,z5,z6]),(0,[z1,z2,z304,z3,z4,z5,z6])],[(0,[z140,z1,z23,z3,z4,z5,z6])],[(0,[z1,z352,z2,z3,z4,z5,z6]),(0,[z1,z482,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z483,z4,z5,z6])],[(0,[z140,z22,z2,z3,z4,z5,z6]),(0,[z140,z1,z128,z3,z4,z5,z6]),(1,[z1,z2,z3,z105,z174,z6])]],
   [[(0,[z1,z2,z3,z484,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z485,z6]),(0,[z102,z1,z84,z2,z3,z4,z5]),(0,[z1,z2,z486,z3,z4,z5,z6]),(1,[z1,z23,z103,z3,z5,z6]),(0,[z1,z23,z2,z189,z3,z5,z6]),(1,[z1,z2,z111,z3,z5,z6]),(0,[z1,z2,z487,z3,z4,z5,z6]),(0,[z1,z488,z2,z3,z4,z5,z6]),(0,[z1,z2,z489,z3,z4,z5,z6]),(0,[z1,z136,z121,z3,z4,z5,z6])],[(0,[z490,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z491,z4,z5,z6]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z4,z5,z493,z6]),(0,[z494,z1,z2,z3,z4,z5,z6]),(0,[z1,z495,z2,z3,z4,z5,z6]),(0,[z496,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z497,z6]),(0,[z1,z190,z2,z191,z4,z5,z6]),(0,[z1,z498,z2,z3,z4,z5,z6])],[(0,[z1,z23,z282,z2,z3,z5,z6]),(0,[z1,z2,z3,z93,z5,z174,z6]),(0,[z1,z23,z2,z3,z85,z5,z6]),(0,[z1,z2,z3,z4,z83,z5,z6]),(0,[z1,z29,z27,z2,z3,z5,z6]),(0,[z1,z103,z2,z3,z4,z43,z6]),(0,[z1,z2,z499,z3,z4,z5,z6])],[(1,[z140,z1,z23,z3,z5,z6]),(0,[z54,z1,z2,z3,z4,z38,z6]),(0,[z1,z2,z3,z4,z5,z6,z500]),(0,[z1,z27,z2,z3,z191,z5,z6]),(0,[z1,z175,z2,z3,z4,z5,z18]),(0,[z1,z501,z2,z3,z4,z5,z6]),(0,[z1,z2,z502,z3,z4,z5,z6])],[(0,[z1,z2,z3,z503,z4,z5,z6]),(0,[z1,z2,z504,z3,z4,z5,z6])],[(0,[z1,z2,z505,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z183,z5,z6]),(0,[z1,z506,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z507]),(0,[z1,z23,z2,z2,z3,z5,z6]),(0,[z1,z2,z28,z278,z4,z5,z6]),(0,[z78,z1,z190,z2,z3,z4,z5])],[(0,[z1,z508,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z137]),(0,[z1,z2,z3,z4,z5,z509,z6])]],
   [[(0,[z510,z1,z2,z3,z4,z5,z6]),(0,[z511,z1,z2,z3,z4,z5,z6]),(0,[z1,z512,z27,z2,z3,z5,z6])],[(0,[z1,z513,z2,z3,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z1,z515,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z516,z4,z5,z6]),(0,[z1,z2,z3,z517,z4,z5,z6]),(0,[z1,z2,z4,z192,z5,z8,z6])],[(0,[z1,z23,z2,z3,z123,z5,z6]),(0,[z1,z23,z2,z3,z279,z5,z6]),(0,[z1,z23,z2,z3,z5,z174,z6])],[(0,[z1,z2,z3,z4,z5,z6,z518]),(1,[z233,z2,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z519]),(0,[z1,z255,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z18,z6,z52])],[(0,[z214,z1,z84,z2,z3,z4,z5]),(0,[z1,z2,z520,z3,z4,z5,z6]),(0,[z1,z69,z2,z3,z279,z4,z6])],[(0,[z1,z2,z3,z4,z5,z38,z6]),(0,[z423,z1,z2,z3,z4,z5,z6]),(0,[z1,z69,z2,z279,z4,z5,z6])],[(0,[z1,z2,z3,z4,z521,z5,z6]),(0,[z1,z69,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z412]),(0,[z1,z2,z3,z4,z5,z522,z6]),(0,[z1,z2,z3,z523,z4,z5,z6])],[(0,[z524,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z525,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z526,z3,z4,z5,z6]),(1,[z1,z23,z3,z97,z5,z6]),(0,[z1,z23,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z527,z5,z6]),(0,[z1,z2,z3,z4,z5,z528,z6]),(0,[z1,z2,z529,z3,z4,z5,z6])],[(0,[z233,z152,z2,z3,z4,z5,z6]),(0,[z1,z103,z3,z85,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z530]),(0,[z1,z2,z3,z4,z5,z6,z531])],[(0,[z233,z1,z110,z2,z4,z5,z6]),(0,[z1,z2,z3,z319,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z532,z6]),(0,[z1,z533,z2,z3,z4,z5,z6]),(0,[z1,z110,z27,z2,z3,z5,z6]),(1,[z1,z23,z3,z43,z5,z6]),(0,[z534,z1,z2,z3,z4,z5,z6]),(0,[z1,z66,z2,z3,z4,z5,z6])],[(0,[z1,z2,z535,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z536]),(0,[z1,z537,z2,z3,z4,z5,z6])],[(0,[z25,z1,z2,z3,z4,z26,z6]),(0,[z1,z110,z23,z3,z4,z5,z6]),(0,[z1,z2,z538,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z412])],[(0,[z140,z1,z282,z3,z4,z5,z6]),(0,[z1,z2,z3,z539,z4,z5,z6]),(0,[z1,z2,z540,z3,z4,z5,z6]),(0,[z1,z2,z541,z3,z4,z5,z6]),(0,[z1,z66,z2,z3,z4,z174,z6]),(1,[z1,z2,z3,z87,z5,z137])],[(0,[z1,z146,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z1,z2,z3,z4,z5,z543,z6])],[(0,[z1,z544,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z191,z5,z6]),(0,[z1,z2,z3,z545,z4,z5,z6]),(0,[z1,z3,z4,z43,z5,z55,z6]),(0,[z1,z2,z56,z3,z5,z55,z6]),(0,[z1,z2,z3,z4,z5,z6,z546]),(0,[z1,z2,z3,z4,z547,z5,z6])]],
   [[(0,[z548,z1,z2,z3,z4,z5,z6]),(0,[z233,z1,z2,z61,z4,z5,z6]),(0,[z1,z2,z3,z160,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z549,z6]),(0,[z1,z2,z3,z550,z4,z5,z6])],[(0,[z1,z352,z2,z128,z4,z5,z6]),(0,[z1,z2,z551,z3,z4,z5,z6]),(0,[z1,z2,z552,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z192,z5,z6])],[],[(0,[z553,z1,z2,z3,z4,z5,z6]),(0,[z1,z88,z2,z128,z3,z5,z6]),(0,[z142,z1,z27,z2,z3,z5,z6]),(0,[z1,z554,z2,z3,z4,z5,z6]),(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z278,z3,z191,z4,z5]),(0,[z78,z1,z2,z278,z3,z4,z5])],[(0,[z1,z2,z199,z3,z4,z5,z6]),(0,[z144,z1,z27,z2,z3,z5,z6]),(1,[z1,z260,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z556,z6])],[(0,[z1,z2,z3,z4,z5,z557,z6]),(0,[z558,z1,z2,z3,z4,z5,z6]),(0,[z1,z330,z2,z3,z4,z5,z6]),(0,[z1,z559,z2,z3,z4,z5,z6])],[(0,[z560,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z561,z5,z6])],[(0,[z1,z2,z3,z4,z5,z562,z6]),(0,[z151,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z563,z5,z6]),(0,[z1,z2,z3,z4,z564,z5,z6])]],
   [[(0,[z565,z1,z2,z3,z4,z5,z6]),(0,[z22,z1,z2,z3,z491,z5,z6]),(0,[z233,z1,z2,z53,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z566,z6]),(0,[z1,z2,z3,z567,z4,z5,z6]),(0,[z1,z84,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z568,z4,z5,z6])],[(0,[z1,z27,z2,z128,z3,z5,z6]),(0,[z1,z208,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z569,z6]),(0,[z1,z2,z3,z279,z4,z6,z52]),(0,[z1,z2,z135,z3,z105,z4,z6])],[(1,[z1,z2,z3,z491,z5,z6]),(0,[z1,z2,z3,z570,z4,z5,z6])],[(0,[z571,z1,z2,z3,z4,z5,z6]),(1,[z1,z382,z2,z3,z4,z6]),(0,[z25,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z182,z4,z5,z6]),(0,[z1,z2,z3,z572,z4,z5,z6])],[(0,[z1,z327,z2,z3,z4,z5,z6]),(0,[z1,z2,z573,z3,z4,z5,z6]),(0,[z1,z2,z478,z3,z4,z5,z6]),(0,[z574,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z575,z6]),(0,[z1,z2,z3,z4,z576,z5,z6])],[(0,[z1,z2,z577,z3,z4,z5,z6]),(0,[z1,z2,z578,z3,z4,z5,z6])],[(0,[z1,z512,z2,z3,z4,z5,z6]),(0,[z1,z579,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6]),(0,[z1,z27,z2,z3,z527,z5,z6]),(0,[z1,z27,z2,z3,z87,z5,z6]),(0,[z1,z581,z2,z3,z4,z5,z6])],[(0,[z54,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z582,z3,z4,z5,z6]),(0,[z496,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z85,z4,z43,z5,z6]),(0,[z1,z2,z583,z3,z4,z5,z6]),(0,[z1,z84,z117,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z584,z6])]],
   [[(1,[z1,z2,z3,z354,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z585]),(0,[z1,z84,z27,z2,z3,z5,z6])],[(0,[z1,z2,z586,z3,z4,z5,z6]),(0,[z1,z2,z3,z104,z5,z55,z6])],[(0,[z1,z2,z587,z3,z4,z5,z6]),(0,[z1,z382,z2,z3,z4,z93,z6]),(0,[z1,z2,z3,z4,z5,z6,z588]),(0,[z1,z2,z3,z589,z4,z5,z6]),(0,[z1,z84,z23,z3,z4,z5,z6]),(0,[z1,z184,z27,z2,z3,z5,z6]),(0,[z1,z315,z2,z4,z192,z5,z6])],[(0,[z590,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z591,z3,z4,z5,z6]),(0,[z1,z103,z2,z3,z4,z5,z6]),(0,[z1,z2,z28,z3,z279,z4,z6]),(0,[z1,z2,z3,z592,z4,z5,z6]),(0,[z1,z2,z136,z3,z4,z5,z6])],[(0,[z1,z49,z2,z128,z3,z4,z5]),(0,[z204,z210,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z43,z44,z5,z6])],[(0,[z152,z2,z53,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z593,z5,z6]),(0,[z1,z2,z3,z4,z594,z5,z6]),(0,[z1,z2,z3,z4,z595,z5,z6]),(0,[z596,z1,z2,z3,z4,z5,z6])],[(0,[z214,z102,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z597,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z54,z1,z27,z2,z3,z5,z6]),(0,[z2,z3,z4,z26,z5,z38,z6]),(0,[z1,z2,z3,z4,z5,z6,z599]),(0,[z1,z2,z3,z444,z5,z6,z112]),(0,[z1,z2,z600,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z601,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z26,z5,z6]),(0,[z1,z27,z16,z2,z3,z5,z6]),(0,[z1,z207,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z602,z4,z5,z6]),(0,[z1,z260,z60,z3,z4,z5,z6]),(0,[z1,z190,z2,z278,z4,z5,z6])],[(0,[z22,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z3,z603,z4,z5,z6]),(0,[z1,z190,z23,z2,z3,z5,z6]),(0,[z1,z371,z2,z3,z123,z5,z6]),(1,[z1,z2,z3,z4,z5,z17]),(0,[z1,z604,z2,z3,z4,z5,z6]),(1,[z1,z315,z2,z4,z5,z6])],[(0,[z1,z605,z2,z3,z4,z5,z6]),(1,[z1,z23,z3,z183,z5,z6]),(0,[z606,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z111,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z607,z1,z2,z3,z4,z5,z6]),(1,[z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z608,z3,z4,z5,z6]),(0,[z1,z2,z278,z3,z4,z192,z5])],[(0,[z1,z240,z2,z3,z4,z5,z6]),(0,[z609,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z43,z5,z6]),(0,[z1,z2,z3,z4,z610,z5,z6])],[(0,[z385,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z611,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z612,z6]),(0,[z1,z23,z2,z278,z3,z5,z6]),(0,[z1,z2,z3,z105,z5,z174,z6])],[(0,[z1,z2,z3,z4,z613,z5,z6]),(0,[z1,z2,z614,z3,z4,z5,z6]),(0,[z1,z3,z274,z4,z93,z5,z6]),(1,[z1,z27,z3,z85,z5,z6]),(1,[z1,z2,z56,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z615])]],
   [[(0,[z1,z616,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z617,z4,z5,z6]),(0,[z1,z618,z2,z3,z4,z5,z6]),(0,[z1,z619,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z279,z4,z5,z6]),(0,[z1,z620,z2,z3,z4,z5,z6]),(0,[z1,z621,z2,z3,z4,z5,z6]),(0,[z1,z465,z2,z3,z4,z5,z6])],[(1,[z1,z317,z2,z3,z4,z5]),(0,[z22,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z252]),(0,[z1,z2,z189,z3,z4,z5,z6]),(0,[z1,z622,z2,z3,z4,z5,z6]),(1,[z1,z2,z162,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z623,z6]),(1,[z1,z110,z23,z3,z5,z6]),(0,[z624,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z625,z4,z5,z6])],[(0,[z22,z1,z23,z3,z4,z5,z6]),(0,[z1,z626,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z627,z5,z6]),(1,[z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z628,z6]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z629,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z630]),(0,[z204,z1,z2,z3,z93,z5,z6]),(0,[z1,z27,z2,z60,z3,z5,z6]),(0,[z1,z2,z631,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z4,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6])],[(0,[z1,z2,z3,z633,z4,z5,z6]),(0,[z267,z1,z23,z2,z3,z5,z6]),(0,[z1,z2,z60,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z636,z4,z5,z6])],[(0,[z1,z2,z637,z3,z4,z5,z6]),(0,[z210,z1,z2,z3,z93,z5,z6]),(0,[z1,z27,z2,z3,z93,z5,z6]),(0,[z1,z109,z2,z3,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z375,z6])],[(0,[z1,z638,z2,z3,z4,z5,z6]),(0,[z1,z2,z639,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z248,z6]),(0,[z1,z2,z3,z4,z5,z640,z6]),(0,[z1,z2,z3,z176,z4,z5,z6]),(0,[z1,z2,z3,z105,z4,z174,z6])]],
   [[(0,[z641,z1,z2,z3,z4,z5,z6]),(0,[z1,z117,z2,z3,z4,z5,z6]),(0,[z1,z2,z642,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z8,z6])],[(0,[z1,z2,z3,z4,z5,z643,z6]),(0,[z1,z2,z644,z3,z4,z5,z6]),(0,[z1,z2,z3,z645,z4,z5,z6]),(0,[z1,z2,z646,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z647,z6]),(0,[z140,z1,z3,z85,z4,z5,z6]),(0,[z648,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z649]),(0,[z78,z1,z29,z2,z3,z4,z6])],[(1,[z1,z33,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z650,z5,z6]),(0,[z233,z1,z96,z2,z4,z5,z6]),(0,[z1,z2,z651,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z652,z5,z6]),(0,[z653,z1,z2,z3,z4,z5,z6]),(1,[z78,z1,z29,z2,z3,z4])],[(0,[z1,z2,z3,z4,z654,z5,z6]),(0,[z1,z23,z3,z4,z5,z6,z112]),(0,[z1,z655,z2,z3,z4,z5,z6]),(1,[z1,z465,z3,z4,z5,z6])],[(0,[z102,z1,z2,z3,z87,z4,z5]),(0,[z1,z116,z2,z3,z4,z5,z6]),(0,[z1,z86,z2,z3,z4,z5,z6]),(0,[z1,z656,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z657,z6]),(0,[z1,z27,z2,z136,z3,z5,z6]),(0,[z1,z2,z658,z3,z4,z5,z6]),(0,[z659,z1,z2,z3,z4,z5,z6])]],
   [[],[(0,[z1,z407,z2,z3,z4,z5,z6]),(0,[z1,z660,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z661,z4,z5,z6]),(0,[z1,z2,z3,z662,z4,z5,z6])],[(0,[z1,z208,z2,z128,z3,z4,z6]),(0,[z102,z1,z2,z3,z4,z5,z248]),(0,[z1,z2,z3,z4,z5,z6,z259]),(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z664,z5,z6])],[(0,[z1,z2,z3,z59,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z665]),(1,[z1,z3,z4,z186,z5,z6]),(0,[z1,z666,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z667,z4,z5,z6]),(0,[z1,z668,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z321,z6]),(0,[z1,z2,z669,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z6,z52])],[(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z671]),(0,[z1,z2,z3,z293,z4,z5,z6]),(0,[z1,z2,z3,z4,z672,z5,z6]),(0,[z1,z2,z3,z4,z673,z5,z6]),(0,[z1,z2,z3,z4,z5,z674,z6]),(0,[z1,z110,z23,z2,z3,z5,z6]),(0,[z1,z23,z2,z3,z5,z6,z252]),(0,[z1,z27,z117,z2,z3,z5,z6]),(0,[z1,z42,z103,z3,z4,z5,z6])],[(0,[z54,z1,z2,z3,z332,z5,z6]),(0,[z25,z1,z66,z2,z3,z4,z6]),(0,[z1,z2,z139,z3,z97,z5,z6]),(0,[z1,z675,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z444,z5,z6]),(0,[z1,z2,z676,z3,z4,z5,z6])],[(0,[z152,z1,z110,z2,z4,z5,z6]),(1,[z1,z109,z3,z4,z5,z6]),(0,[z1,z2,z279,z4,z5,z18,z6]),(0,[z1,z2,z3,z4,z5,z6,z677])]],
   [[(0,[z1,z2,z3,z678,z4,z5,z6]),(0,[z1,z27,z2,z3,z5,z6,z31]),(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z680,z2,z3,z4,z5,z6])],[(0,[z681,z1,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z249,z3,z5,z6]),(0,[z1,z23,z2,z3,z5,z6,z112]),(1,[z1,z42,z3,z4,z43,z6])],[(0,[z233,z1,z23,z2,z3,z5,z6]),(0,[z1,z23,z2,z3,z93,z5,z6]),(1,[z1,z3,z274,z4,z5,z6]),(0,[z102,z1,z86,z2,z3,z4,z5]),(0,[z1,z110,z96,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z682]),(1,[z1,z110,z249,z4,z5,z6]),(0,[z1,z2,z683,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z55,z6]),(0,[z1,z2,z278,z4,z5,z6,z252]),(0,[z1,z2,z3,z4,z192,z6,z52])],[(0,[z1,z282,z2,z3,z4,z5,z6]),(0,[z1,z2,z128,z3,z4,z5,z6]),(0,[z22,z1,z282,z3,z4,z5,z6]),(1,[z210,z2,z3,z93,z5,z6]),(0,[z204,z1,z2,z3,z59,z5,z6]),(0,[z1,z23,z2,z3,z5,z248,z6]),(1,[z1,z96,z97,z4,z5,z6]),(0,[z684,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z685,z5,z6])],[(0,[z1,z66,z2,z3,z93,z5,z6]),(0,[z1,z686,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z97,z4,z5,z6]),(0,[z1,z687,z2,z3,z4,z5,z6]),(0,[z1,z2,z688,z3,z4,z5,z6])],[(0,[z152,z1,z2,z61,z4,z5,z6]),(0,[z210,z1,z2,z3,z59,z5,z6]),(0,[z1,z27,z2,z3,z59,z5,z6])],[(0,[z689,z1,z2,z3,z4,z5,z6]),(0,[z204,z1,z27,z2,z3,z5,z6]),(0,[z1,z2,z3,z690,z4,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z248]),(0,[z1,z96,z2,z3,z4,z5,z6]),(0,[z1,z42,z2,z3,z4,z55,z6]),(1,[z1,z69,z2,z279,z4,z6]),(0,[z1,z190,z69,z2,z4,z5,z6])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(1,[z152,z2,z53,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z691]),(0,[z1,z190,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z692,z5,z6]),(0,[z693,z1,z2,z3,z4,z5,z6]),(0,[z1,z27,z27,z2,z3,z5,z6]),(0,[z1,z694,z2,z3,z4,z5,z6])],[(0,[z1,z2,z695,z3,z4,z5,z6]),(0,[z1,z2,z3,z696,z4,z5,z6]),(0,[z1,z110,z3,z85,z4,z5,z6]),(0,[z1,z2,z3,z697,z4,z5,z6]),(0,[z1,z2,z3,z698,z4,z5,z6])],[(0,[z233,z1,z27,z2,z3,z5,z6]),(1,[z1,z2,z3,z332,z5,z6]),(0,[z151,z1,z23,z2,z3,z5,z6]),(0,[z326,z1,z27,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z699,z5,z6]),(0,[z1,z23,z2,z136,z3,z5,z6]),(0,[z700,z1,z2,z3,z4,z5,z6])],[(0,[z140,z1,z2,z3,z4,z5,z6]),(0,[z1,z23,z479,z2,z3,z5,z6]),(0,[z1,z23,z69,z2,z3,z5,z6]),(0,[z1,z27,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z4,z701,z5,z6]),(0,[z1,z2,z28,z3,z4,z18,z6])],[(0,[z152,z1,z2,z53,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z702,z6]),(0,[z1,z703,z2,z3,z4,z5,z6]),(0,[z704,z1,z2,z3,z4,z5,z6])],[(0,[z233,z1,z2,z189,z4,z5,z6]),(0,[z1,z27,z2,z3,z160,z5,z6]),(0,[z1,z2,z3,z354,z4,z93,z6]),(0,[z1,z2,z3,z4,z5,z6,z705]),(0,[z1,z23,z2,z3,z5,z6,z137]),(0,[z1,z2,z61,z4,z5,z6,z31])],[(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z27,z2,z135,z3,z5,z6]),(1,[z1,z113,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z5,z6]),(0,[z1,z2,z3,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z326,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z23,z2,z3,z5,z708]),(0,[z1,z84,z3,z4,z5,z375]),(0,[z1,z117,z3,z4,z5,z112]),(0,[z1,z2,z162,z4,z5,z6])],[(0,[z1,z2,z709,z3,z5,z6]),(0,[z1,z3,z710,z183,z5,z6]),(0,[z1,z42,z27,z3,z43,z6]),(0,[z1,z711,z2,z3,z5,z6])],[(0,[z140,z712,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z713,z6]),(0,[z1,z2,z3,z4,z714,z6]),(0,[z1,z715,z2,z3,z4,z52])],[(0,[z1,z716,z2,z3,z5,z6]),(0,[z1,z2,z3,z717,z4,z6]),(0,[z1,z2,z3,z718,z5,z6]),(0,[z1,z27,z2,z3,z719,z5]),(0,[z1,z2,z3,z720,z5,z6]),(0,[z1,z29,z2,z577,z3,z4])],[(0,[z1,z2,z3,z4,z721,z6]),(0,[z1,z103,z644,z3,z4,z6]),(0,[z1,z27,z2,z3,z182,z5]),(0,[z1,z190,z2,z4,z324,z6]),(0,[z1,z2,z162,z4,z192,z52])],[(0,[z1,z722,z3,z4,z5,z6]),(0,[z1,z3,z723,z159,z5,z6]),(0,[z1,z2,z3,z724,z5,z6]),(0,[z1,z23,z287,z3,z5,z6]),(0,[z1,z23,z3,z483,z5,z6]),(0,[z1,z2,z4,z5,z725,z6])],[(0,[z140,z128,z3,z4,z5,z6]),(0,[z1,z2,z3,z726,z5,z6]),(0,[z1,z27,z2,z3,z192,z52]),(0,[z1,z2,z727,z4,z5,z6])],[(0,[z1,z2,z3,z4,z728,z6]),(0,[z1,z2,z3,z710,z5,z6]),(0,[z1,z2,z191,z729,z4,z5])]],
   [[(0,[z1,z23,z3,z265,z5,z6]),(0,[z1,z2,z4,z5,z8,z52])],[(0,[z1,z2,z730,z4,z5,z6]),(0,[z1,z117,z211,z3,z4,z5])],[(0,[z1,z23,z3,z273,z5,z6]),(0,[z2,z731,z160,z4,z5,z6]),(0,[z1,z3,z4,z732,z5,z6]),(0,[z1,z27,z2,z3,z5,z733]),(0,[z1,z2,z4,z5,z734,z6]),(0,[z78,z1,z29,z2,z3,z4])],[(0,[z1,z23,z637,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z735]),(0,[z1,z736,z2,z3,z4,z6]),(0,[z1,z465,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z737]),(0,[z1,z2,z279,z191,z4,z52])],[(0,[z1,z2,z3,z4,z738,z6])],[(0,[z1,z2,z3,z739,z5,z6]),(0,[z1,z27,z2,z3,z319,z5]),(0,[z102,z2,z3,z4,z5,z14]),(0,[z1,z23,z465,z3,z5,z6]),(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z741]),(0,[z1,z2,z578,z191,z4,z5])],[(0,[z1,z2,z742,z4,z5,z6]),(0,[z54,z1,z743,z3,z5,z6]),(0,[z1,z744,z2,z3,z5,z6])],[(0,[z140,z208,z128,z3,z4,z6]),(0,[z745,z2,z3,z4,z5,z6]),(0,[z1,z2,z278,z4,z5,z8])]],
   [[(0,[z1,z109,z3,z5,z174,z6]),(0,[z214,z27,z2,z3,z5,z248])],[(0,[z1,z208,z81,z2,z4,z6]),(0,[z1,z23,z3,z5,z6,z296])],[(0,[z1,z746,z2,z3,z4,z5]),(0,[z1,z747,z3,z4,z5,z6])],[(0,[z210,z3,z274,z93,z5,z6]),(0,[z1,z2,z199,z3,z5,z6]),(0,[z1,z3,z85,z44,z5,z6]),(0,[z1,z3,z4,z748,z5,z112]),(0,[z1,z111,z121,z3,z5,z6]),(0,[z1,z84,z371,z3,z123,z5]),(0,[z1,z2,z3,z749,z4,z5])],[(0,[z1,z2,z750,z4,z5,z6]),(0,[z1,z23,z3,z447,z5,z6]),(0,[z1,z751,z2,z4,z5,z6]),(1,[z1,z3,z4,z752,z6]),(0,[z1,z190,z2,z421,z4,z5]),(0,[z1,z753,z3,z4,z5,z6])],[(0,[z1,z49,z352,z2,z4,z5]),(0,[z496,z1,z2,z3,z321,z6])],[(0,[z1,z23,z3,z305,z5,z6]),(0,[z144,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z754,z5,z6]),(0,[z1,z755,z2,z3,z5,z6])],[(0,[z1,z23,z3,z5,z6,z307]),(0,[z140,z146,z128,z3,z5,z6]),(0,[z1,z208,z2,z3,z4,z6]),(0,[z1,z2,z3,z756,z4,z6]),(0,[z1,z2,z757,z4,z5,z6]),(0,[z1,z2,z9,z279,z4,z6]),(0,[z1,z758,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z759,z3,z4,z6]),(0,[z1,z240,z2,z293,z4,z5]),(0,[z760,z2,z3,z4,z5,z6]),(0,[z1,z2,z278,z4,z399,z5]),(0,[z1,z287,z3,z105,z5,z6])],[(0,[z1,z146,z81,z2,z5,z6]),(0,[z1,z3,z274,z4,z5,z6]),(0,[z1,z2,z3,z761,z4,z5]),(0,[z1,z110,z249,z4,z5,z6]),(0,[z1,z2,z3,z762,z5,z6])],[(0,[z210,z2,z3,z93,z5,z6]),(0,[z1,z2,z3,z763,z5,z6]),(0,[z1,z23,z35,z3,z5,z6]),(0,[z1,z23,z2,z3,z324,z6]),(0,[z1,z2,z764,z4,z5,z6]),(0,[z1,z2,z4,z192,z8,z52])],[(0,[z1,z23,z2,z162,z5,z6]),(0,[z1,z27,z2,z3,z765,z6]),(0,[z1,z103,z3,z4,z752,z6]),(0,[z1,z287,z3,z105,z174,z6]),(0,[z1,z287,z135,z3,z5,z6])],[(0,[z1,z49,z33,z2,z3,z4]),(0,[z1,z2,z4,z5,z766,z6]),(0,[z1,z767,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z17,z324])],[(0,[z1,z23,z646,z3,z5,z6]),(0,[z1,z69,z2,z279,z4,z6])],[(0,[z1,z2,z3,z4,z768,z6]),(0,[z1,z23,z98,z3,z5,z6])],[(0,[z1,z146,z2,z3,z5,z6]),(0,[z1,z23,z382,z2,z3,z6]),(0,[z1,z2,z3,z4,z769,z5]),(0,[z1,z27,z2,z770,z5,z6]),(0,[z1,z223,z287,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z352,z317,z2,z4,z5]),(0,[z1,z771,z2,z3,z5,z6]),(0,[z1,z240,z2,z3,z4,z5]),(0,[z1,z2,z772,z4,z5,z6]),(0,[z1,z96,z139,z97,z5,z6]),(0,[z1,z2,z773,z3,z5,z6]),(0,[z1,z2,z162,z4,z324,z6])],[(0,[z1,z2,z774,z4,z5,z6]),(0,[z1,z2,z304,z5,z6,z31]),(0,[z1,z715,z2,z3,z4,z6])],[(0,[z2,z3,z775,z93,z5,z6]),(0,[z1,z2,z3,z4,z776,z6]),(0,[z1,z777,z2,z3,z5,z6]),(0,[z1,z96,z778,z4,z5,z6]),(0,[z1,z2,z3,z4,z779,z6]),(0,[z1,z2,z4,z5,z324,z252]),(0,[z1,z2,z3,z780,z5,z6])],[(0,[z1,z33,z317,z2,z3,z4]),(0,[z233,z2,z238,z4,z5,z6]),(0,[z1,z293,z274,z4,z5,z6]),(0,[z1,z27,z2,z28,z18,z6]),(0,[z1,z27,z2,z162,z5,z6])],[(0,[z210,z479,z2,z3,z5,z6]),(0,[z1,z109,z92,z4,z5,z6]),(0,[z1,z23,z2,z781,z5,z6]),(0,[z1,z2,z3,z4,z5,z782]),(1,[z1,z2,z754,z5,z6])],[(0,[z1,z2,z3,z783,z5,z6]),(0,[z1,z2,z784,z4,z5,z6]),(0,[z1,z110,z249,z272,z5,z6]),(0,[z1,z86,z136,z121,z3,z5])],[(0,[z1,z2,z3,z785,z5,z6])],[(0,[z1,z2,z4,z5,z8,z6])]],
   [[(0,[z1,z2,z4,z5,z786,z6]),(0,[z1,z23,z2,z278,z5,z252]),(0,[z1,z2,z3,z4,z5,z733])],[(0,[z140,z1,z88,z3,z5,z6]),(0,[z1,z240,z2,z3,z354,z4]),(0,[z1,z23,z409,z3,z5,z6]),(0,[z1,z2,z3,z787,z4,z6])],[(0,[z22,z1,z23,z3,z5,z6]),(0,[z1,z2,z788,z4,z5,z6]),(0,[z1,z109,z293,z4,z5,z6]),(0,[z302,z1,z23,z3,z5,z6]),(0,[z1,z789,z3,z4,z5,z6])],[(0,[z21,z1,z23,z3,z5,z6]),(0,[z1,z2,z61,z521,z5,z6]),(0,[z1,z2,z3,z4,z5,z790]),(0,[z2,z3,z4,z5,z248,z791])],[],[(0,[z1,z2,z3,z105,z159,z6]),(0,[z1,z110,z249,z294,z5,z6]),(0,[z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z792,z3,z5,z6])],[(0,[z1,z49,z2,z3,z4,z5]),(0,[z1,z23,z3,z232,z5,z6]),(0,[z1,z2,z3,z4,z5,z793]),(0,[z210,z2,z293,z93,z5,z6]),(0,[z2,z3,z4,z5,z794,z6]),(0,[z795,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z796,z5,z6]),(0,[z1,z2,z797,z4,z5,z6])],[(0,[z1,z23,z537,z3,z5,z6]),(0,[z1,z2,z729,z4,z5,z252])]],
   [[(0,[z385,z1,z109,z3,z5,z6]),(0,[z1,z2,z3,z798,z4,z5]),(0,[z1,z27,z2,z278,z5,z252]),(0,[z1,z2,z60,z61,z5,z6]),(0,[z1,z2,z792,z3,z174,z6])],[(0,[z1,z33,z27,z2,z3,z6]),(0,[z1,z2,z799,z3,z4,z5]),(0,[z214,z2,z3,z4,z5,z791]),(0,[z1,z23,z2,z3,z5,z800]),(0,[z1,z801,z2,z3,z4,z5]),(0,[z1,z27,z2,z3,z5,z412])],[(0,[z1,z2,z802,z3,z5,z6]),(0,[z1,z23,z103,z3,z83,z6]),(0,[z1,z2,z3,z105,z321,z6]),(0,[z1,z23,z121,z3,z5,z6])],[(0,[z1,z109,z3,z319,z4,z5])],[(0,[z1,z2,z3,z4,z5,z803]),(0,[z1,z2,z293,z4,z5,z6]),(0,[z144,z2,z3,z93,z5,z6]),(0,[z1,z2,z3,z294,z5,z6]),(0,[z1,z23,z42,z3,z43,z6]),(0,[z1,z3,z4,z43,z752,z6])],[(0,[z1,z2,z770,z4,z5,z6]),(0,[z1,z804,z2,z3,z5,z6]),(0,[z78,z1,z2,z3,z4,z47]),(0,[z1,z2,z4,z8,z6,z52])],[(0,[z1,z81,z2,z4,z5,z6]),(0,[z1,z3,z85,z172,z5,z6]),(0,[z1,z3,z274,z319,z4,z5]),(0,[z25,z687,z2,z3,z4,z6]),(0,[z1,z23,z103,z3,z321,z6])],[(0,[z1,z27,z2,z92,z5,z6]),(0,[z1,z66,z2,z3,z333,z6]),(0,[z1,z260,z3,z5,z6,z31]),(0,[z1,z2,z278,z4,z5,z252]),(0,[z1,z805,z2,z3,z5,z6])]],
   [[(0,[z1,z806,z3,z4,z5,z6]),(1,[z1,z715,z2,z3,z4])],[(0,[z1,z417,z23,z3,z5,z6]),(0,[z1,z2,z3,z104,z5,z6]),(0,[z1,z3,z4,z43,z433,z6]),(0,[z1,z2,z3,z182,z4,z5]),(0,[z1,z2,z191,z4,z5,z531])],[(0,[z1,z23,z208,z2,z3,z6]),(0,[z1,z88,z317,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z807]),(0,[z1,z2,z3,z808,z5,z6]),(0,[z1,z110,z27,z249,z5,z6]),(0,[z1,z27,z121,z3,z5,z6]),(0,[z809,z2,z3,z4,z5,z6])],[(0,[z1,z2,z810,z4,z5,z6]),(0,[z1,z811,z3,z4,z5,z6])],[(0,[z2,z712,z3,z4,z5,z6]),(0,[z1,z23,z103,z3,z55,z6]),(0,[z1,z2,z191,z4,z5,z412])],[(0,[z1,z88,z2,z3,z5,z6]),(0,[z1,z3,z4,z812,z5,z6])],[(0,[z140,z23,z479,z3,z5,z6]),(0,[z1,z23,z3,z276,z5,z6]),(0,[z1,z103,z3,z4,z321,z6]),(0,[z1,z3,z4,z752,z55,z6]),(0,[z1,z2,z162,z4,z5,z252])],[(0,[z560,z1,z23,z3,z5,z6]),(0,[z1,z27,z2,z3,z5,z813]),(0,[z1,z3,z4,z123,z748,z5]),(0,[z1,z2,z279,z4,z324,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z814]),(0,[z1,z815,z3,z4,z5,z6]),(0,[z213,z1,z23,z3,z5,z6]),(0,[z1,z23,z3,z404,z5,z6]),(0,[z1,z2,z4,z18,z6,z412]),(0,[z1,z2,z3,z4,z324,z6])],[(0,[z140,z352,z128,z4,z5,z6]),(0,[z1,z2,z816,z4,z5,z6]),(0,[z1,z110,z23,z249,z5,z6]),(0,[z1,z84,z23,z3,z5,z112]),(0,[z1,z84,z3,z4,z748,z5]),(0,[z1,z2,z3,z817,z4,z6])],[(0,[z54,z23,z2,z3,z38,z6]),(0,[z1,z42,z3,z43,z44,z6]),(0,[z1,z2,z3,z662,z4,z52])],[(0,[z1,z818,z2,z3,z4,z6]),(0,[z54,z2,z3,z374,z4,z6]),(0,[z1,z2,z778,z4,z5,z6]),(0,[z1,z2,z3,z819,z5,z6]),(0,[z1,z86,z2,z136,z3,z5]),(0,[z1,z820,z2,z3,z5,z6])],[(0,[z1,z33,z146,z2,z3,z6]),(0,[z1,z821,z2,z3,z5,z6]),(0,[z1,z431,z23,z3,z5,z6]),(0,[z1,z23,z350,z3,z5,z6]),(0,[z1,z2,z822,z3,z5,z6]),(0,[z1,z23,z3,z413,z5,z6]),(0,[z1,z103,z3,z4,z55,z6]),(0,[z1,z84,z3,z123,z457,z5])],[(0,[z1,z23,z3,z5,z6,z112]),(0,[z1,z23,z3,z415,z5,z6]),(0,[z1,z2,z823,z3,z5,z6]),(0,[z1,z2,z28,z4,z17,z18]),(0,[z1,z2,z4,z5,z17,z252]),(0,[z1,z2,z824,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z825]),(0,[z1,z23,z109,z3,z5,z6]),(0,[z1,z2,z3,z4,z826,z6]),(0,[z1,z2,z3,z4,z827,z6]),(0,[z1,z2,z828,z4,z5,z6])],[(0,[z1,z829,z2,z3,z5,z6]),(0,[z1,z23,z3,z180,z5,z6])]],
   [[(0,[z1,z23,z2,z3,z319,z5]),(0,[z1,z2,z3,z159,z5,z6]),(0,[z1,z830,z2,z3,z5,z6])],[(0,[z1,z3,z274,z172,z5,z6]),(0,[z1,z831,z2,z3,z5,z6]),(0,[z1,z110,z23,z478,z5,z6]),(0,[z2,z3,z4,z5,z6,z832])],[(0,[z204,z1,z109,z3,z5,z6]),(0,[z54,z27,z2,z3,z38,z6]),(0,[z1,z833,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z834]),(0,[z1,z23,z2,z5,z8,z6]),(0,[z1,z27,z2,z3,z5,z835])],[(0,[z1,z2,z3,z4,z5,z836]),(0,[z1,z837,z2,z3,z5,z6]),(0,[z214,z23,z2,z3,z5,z248]),(0,[z1,z23,z620,z3,z5,z6]),(0,[z1,z2,z3,z838,z5,z6])],[(0,[z1,z240,z3,z274,z4,z5]),(0,[z1,z2,z3,z839,z5,z6]),(0,[z1,z2,z3,z4,z840,z5]),(0,[z1,z2,z3,z841,z5,z6]),(0,[z1,z2,z60,z754,z5,z6]),(0,[z1,z29,z715,z2,z3,z4])],[(0,[z1,z2,z3,z4,z5,z842]),(0,[z1,z2,z3,z843,z5,z6]),(0,[z1,z23,z3,z484,z5,z6]),(0,[z1,z23,z3,z5,z6,z438]),(0,[z1,z23,z310,z3,z5,z6])],[(0,[z1,z3,z4,z844,z5,z6]),(0,[z1,z3,z845,z4,z5,z6]),(0,[z210,z1,z109,z3,z5,z6]),(0,[z1,z23,z221,z3,z5,z6]),(0,[z606,z1,z23,z3,z5,z6]),(0,[z1,z2,z846,z4,z5,z6]),(0,[z1,z2,z3,z847,z5,z6])],[(0,[z1,z848,z3,z4,z5,z6]),(0,[z1,z23,z3,z443,z5,z6]),(0,[z641,z1,z23,z3,z5,z6]),(0,[z1,z23,z428,z3,z5,z6]),(0,[z1,z23,z3,z446,z5,z6]),(0,[z1,z23,z164,z3,z5,z6]),(0,[z1,z27,z559,z3,z5,z6]),(0,[z1,z2,z3,z176,z4,z6]),(0,[z1,z175,z2,z3,z4,z5]),(0,[z1,z849,z2,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z172,z5,z6]),(0,[z1,z850,z3,z4,z5,z6]),(0,[z1,z851,z3,z4,z5,z6]),(0,[z1,z852,z2,z4,z5,z6]),(0,[z1,z853,z2,z3,z5,z6])],[(0,[z1,z2,z854,z4,z5,z6]),(0,[z1,z2,z3,z855,z5,z6]),(0,[z1,z407,z2,z250,z5,z6])],[(0,[z346,z1,z23,z3,z5,z6]),(0,[z2,z3,z4,z794,z38,z6]),(0,[z1,z23,z3,z5,z6,z451]),(0,[z1,z23,z315,z2,z5,z6]),(0,[z1,z27,z2,z5,z8,z6]),(0,[z1,z2,z3,z4,z748,z5])],[(0,[z1,z856,z2,z3,z4,z6])],[(0,[z1,z382,z27,z2,z3,z6]),(0,[z1,z382,z2,z3,z319,z4]),(0,[z1,z2,z857,z4,z5,z6]),(0,[z1,z858,z2,z3,z5,z6]),(0,[z1,z27,z3,z435,z5,z6]),(0,[z1,z190,z2,z191,z4,z5])],[(0,[z1,z2,z3,z354,z159,z6]),(0,[z1,z2,z28,z4,z5,z17])],[(0,[z1,z2,z136,z3,z5,z259]),(0,[z1,z86,z465,z136,z3,z5])],[(0,[z1,z2,z278,z4,z324,z252]),(0,[z1,z2,z3,z859,z5,z6])]],
   [[(0,[z1,z3,z4,z860,z5,z6]),(0,[z1,z861,z2,z3,z4,z6]),(0,[z1,z29,z2,z4,z5,z8]),(0,[z1,z2,z3,z862,z5,z6])],[(0,[z1,z863,z2,z3,z4,z6]),(0,[z1,z23,z459,z3,z5,z6]),(0,[z1,z2,z3,z354,z319,z4]),(0,[z1,z2,z3,z4,z5,z864]),(0,[z1,z465,z3,z5,z6,z137]),(0,[z78,z1,z2,z4,z8,z6])],[(0,[z1,z865,z2,z3,z4,z5]),(0,[z1,z2,z866,z3,z5,z6]),(0,[z1,z2,z189,z5,z6,z31])],[(0,[z1,z2,z867,z3,z5,z6]),(0,[z1,z3,z354,z274,z4,z6]),(0,[z1,z23,z103,z3,z43,z6]),(0,[z1,z27,z2,z846,z5,z6])],[(0,[z1,z49,z23,z2,z3,z5])],[(0,[z1,z103,z3,z104,z55,z6])],[(0,[z1,z84,z23,z3,z123,z5]),(0,[z1,z23,z2,z28,z18,z6]),(0,[z78,z1,z190,z2,z4,z18])],[(0,[z1,z146,z317,z2,z3,z5]),(0,[z1,z109,z3,z354,z4,z6]),(0,[z1,z868,z3,z4,z5,z6]),(0,[z1,z2,z3,z869,z5,z6]),(0,[z1,z23,z870,z3,z5,z6]),(0,[z454,z1,z23,z3,z5,z6]),(0,[z1,z3,z871,z4,z5,z6])]],
   [[(0,[z1,z109,z66,z3,z5,z6]),(0,[z1,z23,z498,z3,z5,z6])],[(0,[z1,z23,z2,z3,z354,z6]),(0,[z1,z872,z2,z3,z5,z6]),(0,[z1,z873,z2,z4,z5,z6]),(0,[z1,z69,z27,z2,z279,z6])],[(0,[z1,z874,z2,z3,z5,z6]),(0,[z1,z2,z3,z875,z5,z6]),(0,[z1,z382,z2,z92,z4,z6]),(0,[z1,z23,z224,z3,z5,z6]),(0,[z1,z876,z3,z4,z5,z6]),(0,[z1,z69,z2,z877,z4,z6]),(0,[z1,z2,z279,z877,z4,z6]),(0,[z1,z2,z878,z3,z4,z5]),(0,[z1,z2,z879,z3,z5,z6])],[(0,[z158,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z4,z713,z6]),(0,[z1,z2,z3,z4,z5,z880])],[(0,[z1,z2,z3,z4,z719,z5]),(0,[z1,z2,z731,z4,z5,z6]),(0,[z1,z23,z260,z3,z5,z6]),(0,[z1,z190,z2,z729,z4,z5]),(0,[z1,z2,z881,z4,z5,z6])],[(0,[z1,z23,z482,z3,z5,z6]),(0,[z1,z86,z2,z3,z699,z5]),(0,[z1,z23,z96,z97,z5,z6]),(0,[z1,z3,z5,z882,z6,z112])],[(0,[z196,z1,z23,z3,z5,z6]),(0,[z1,z23,z883,z3,z5,z6]),(0,[z1,z884,z3,z4,z5,z6]),(0,[z1,z885,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z886]),(0,[z1,z2,z278,z176,z4,z252])],[(0,[z214,z1,z84,z23,z3,z5]),(0,[z1,z23,z367,z3,z5,z6]),(0,[z1,z2,z3,z4,z192,z52])]],
   [[(0,[z1,z49,z146,z2,z3,z5]),(0,[z152,z2,z426,z4,z5,z6]),(0,[z1,z2,z887,z4,z5,z6]),(0,[z1,z23,z111,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z708]),(0,[z1,z2,z3,z888,z5,z6]),(0,[z1,z27,z2,z3,z354,z6]),(0,[z54,z2,z3,z332,z38,z6]),(0,[z1,z873,z23,z2,z5,z6]),(0,[z1,z2,z28,z4,z18,z6])],[(0,[z1,z2,z3,z889,z5,z6]),(0,[z2,z3,z731,z4,z5,z6]),(1,[z1,z743,z3,z5,z6]),(0,[z1,z2,z890,z4,z5,z6]),(0,[z331,z1,z23,z3,z5,z6])],[(0,[z210,z2,z92,z93,z5,z6]),(0,[z1,z2,z3,z891,z5,z6]),(0,[z1,z2,z278,z4,z5,z412]),(0,[z1,z3,z105,z186,z174,z6])],[(0,[z1,z23,z3,z5,z6,z518]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z1,z110,z478,z4,z5,z6]),(0,[z1,z23,z2,z3,z5,z412]),(1,[z1,z3,z710,z5,z6]),(0,[z1,z23,z669,z3,z5,z6]),(0,[z1,z893,z3,z4,z5,z6]),(0,[z1,z894,z3,z4,z5,z6])],[(0,[z1,z2,z3,z895,z4,z5]),(0,[z1,z2,z3,z4,z5,z896]),(0,[z210,z240,z2,z3,z93,z5]),(0,[z1,z27,z638,z3,z5,z6]),(0,[z1,z27,z96,z97,z5,z6]),(0,[z1,z897,z2,z3,z4,z5]),(0,[z1,z898,z2,z3,z4,z5]),(0,[z609,z1,z2,z278,z4,z5]),(0,[z899,z2,z3,z4,z5,z6])],[(0,[z1,z2,z900,z3,z5,z6]),(0,[z1,z23,z145,z3,z5,z6]),(0,[z1,z84,z3,z4,z123,z5]),(0,[z1,z2,z3,z4,z901,z6])],[(0,[z1,z2,z3,z902,z4,z5]),(0,[z1,z2,z3,z272,z5,z6]),(0,[z1,z23,z3,z5,z522,z6])]],
   [[(0,[z1,z23,z616,z3,z5,z6]),(0,[z1,z2,z3,z4,z903,z5]),(0,[z1,z323,z2,z478,z5,z6]),(0,[z1,z103,z27,z3,z55,z6]),(0,[z1,z2,z3,z904,z5,z6]),(0,[z326,z1,z260,z3,z5,z6]),(0,[z1,z2,z4,z324,z6,z252]),(0,[z1,z2,z162,z191,z4,z5])],[(0,[z1,z2,z3,z905,z5,z6]),(0,[z1,z2,z92,z4,z5,z6]),(0,[z214,z2,z3,z4,z5,z248]),(0,[z1,z23,z3,z527,z5,z6]),(0,[z1,z23,z2,z51,z5,z6]),(0,[z1,z27,z341,z3,z5,z6]),(0,[z1,z2,z754,z5,z6,z31]),(1,[z1,z2,z877,z4,z6])],[(0,[z1,z2,z781,z4,z5,z6]),(0,[z1,z906,z3,z4,z5,z6]),(0,[z1,z23,z2,z92,z5,z6]),(0,[z1,z3,z43,z718,z5,z6]),(0,[z217,z1,z23,z3,z5,z6]),(0,[z1,z2,z162,z4,z5,z412])],[(0,[z1,z907,z2,z3,z5,z6]),(0,[z210,z2,z3,z775,z5,z6]),(0,[z1,z908,z2,z3,z5,z6])],[(0,[z152,z1,z110,z23,z5,z6])],[(0,[z1,z287,z3,z4,z5,z6]),(0,[z1,z2,z3,z40,z5,z137])],[(0,[z1,z2,z3,z4,z909,z6]),(0,[z1,z2,z51,z4,z5,z6])],[(0,[z1,z2,z910,z4,z5,z6])]],
   [[(0,[z1,z2,z911,z4,z5,z6]),(0,[z1,z2,z3,z912,z5,z6]),(0,[z1,z2,z3,z913,z5,z6]),(0,[z1,z2,z3,z4,z5,z791]),(0,[z1,z96,z199,z97,z5,z6]),(0,[z1,z778,z3,z4,z5,z6]),(0,[z1,z2,z914,z4,z5,z6]),(0,[z1,z915,z3,z4,z5,z6])],[(0,[z1,z2,z3,z916,z5,z6]),(0,[z1,z23,z439,z3,z5,z6]),(0,[z1,z27,z2,z51,z5,z6]),(0,[z1,z190,z2,z4,z5,z17]),(0,[z1,z2,z278,z729,z4,z5])],[(0,[z1,z249,z778,z4,z5,z6]),(0,[z1,z260,z3,z61,z5,z6])],[(0,[z1,z2,z3,z4,z5,z917]),(0,[z1,z2,z870,z3,z5,z6]),(0,[z1,z27,z2,z828,z5,z6])],[(0,[z1,z2,z3,z4,z765,z6])],[(0,[z1,z88,z208,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z918]),(0,[z1,z23,z3,z5,z393,z6])],[(0,[z1,z2,z3,z4,z919,z6]),(0,[z1,z199,z3,z85,z5,z6]),(0,[z1,z2,z3,z4,z18,z412]),(0,[z1,z2,z920,z4,z5,z6])],[(0,[z1,z23,z3,z561,z5,z6]),(0,[z144,z184,z2,z3,z5,z6]),(0,[z1,z921,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z319,z4,z5]),(0,[z1,z23,z3,z563,z5,z6])],[(0,[z1,z2,z3,z922,z5,z6]),(0,[z1,z2,z3,z923,z5,z6]),(0,[z267,z479,z2,z3,z5,z6])],[(0,[z1,z2,z924,z3,z5,z6]),(0,[z1,z23,z3,z68,z5,z6]),(0,[z1,z3,z186,z44,z5,z6])],[(0,[z140,z22,z23,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z925]),(0,[z1,z23,z103,z3,z5,z6])],[(0,[z1,z2,z3,z926,z5,z6]),(0,[z1,z927,z3,z4,z5,z6]),(0,[z1,z23,z3,z503,z5,z6])],[(0,[z1,z2,z3,z928,z5,z6]),(0,[z2,z3,z4,z5,z6,z929]),(0,[z679,z1,z23,z3,z5,z6]),(0,[z1,z3,z4,z752,z5,z6]),(0,[z1,z715,z2,z3,z4,z5])],[(0,[z140,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z4,z930,z6]),(0,[z490,z1,z23,z3,z5,z6]),(0,[z1,z110,z23,z97,z5,z6]),(0,[z1,z23,z57,z3,z5,z6]),(0,[z1,z2,z3,z4,z17,z52])]],
   [[(0,[z1,z2,z3,z931,z5,z6]),(0,[z1,z23,z3,z661,z5,z6]),(0,[z1,z69,z2,z4,z63,z6]),(0,[z1,z2,z162,z4,z192,z5])],[(0,[z1,z23,z3,z473,z5,z6]),(0,[z1,z23,z33,z2,z3,z6]),(0,[z1,z870,z3,z97,z5,z6]),(0,[z1,z2,z932,z3,z5,z6])],[(0,[z210,z2,z3,z319,z93,z5]),(0,[z1,z240,z27,z2,z3,z5]),(0,[z78,z1,z2,z162,z4,z5])],[(0,[z1,z2,z933,z4,z5,z6]),(0,[z1,z2,z934,z3,z5,z6]),(0,[z1,z86,z2,z3,z5,z375])],[(0,[z1,z352,z2,z4,z5,z6]),(0,[z1,z935,z2,z3,z5,z6]),(0,[z1,z199,z113,z3,z5,z6]),(0,[z1,z23,z69,z2,z279,z6]),(1,[z1,z2,z4,z18,z412]),(1,[z1,z2,z4,z324,z252]),(0,[z1,z936,z2,z3,z5,z6])],[(0,[z1,z352,z27,z2,z5,z6]),(0,[z1,z743,z2,z3,z5,z6]),(0,[z1,z42,z3,z4,z752,z6])],[(0,[z1,z2,z937,z3,z5,z6]),(0,[z574,z1,z23,z3,z5,z6]),(0,[z1,z23,z3,z594,z5,z6]),(0,[z1,z2,z3,z938,z5,z6]),(0,[z1,z2,z3,z4,z5,z939])],[(0,[z1,z23,z3,z5,z882,z6]),(0,[z1,z23,z2,z3,z5,z17]),(0,[z1,z2,z940,z3,z5,z6])]],
   [[(0,[z54,z2,z3,z159,z38,z6]),(0,[z1,z23,z3,z5,z6,z599]),(0,[z1,z2,z60,z276,z5,z6]),(0,[z1,z2,z3,z527,z174,z6]),(0,[z1,z2,z3,z279,z4,z412]),(0,[z1,z190,z2,z4,z5,z640])],[(0,[z1,z2,z941,z3,z5,z6]),(0,[z1,z240,z23,z2,z3,z5]),(0,[z1,z2,z3,z942,z5,z6]),(0,[z1,z69,z2,z4,z5,z412])],[(0,[z1,z943,z2,z3,z4,z6]),(0,[z1,z2,z3,z944,z5,z6]),(0,[z1,z2,z3,z945,z5,z6]),(0,[z1,z2,z3,z4,z5,z412])],[(0,[z1,z778,z97,z4,z5,z6]),(0,[z1,z2,z946,z3,z5,z6]),(0,[z1,z2,z947,z3,z5,z6])],[(0,[z1,z352,z23,z2,z5,z6]),(0,[z1,z208,z146,z2,z3,z6]),(0,[z1,z2,z293,z319,z4,z5]),(0,[z1,z948,z3,z4,z5,z6]),(0,[z1,z111,z3,z85,z5,z6])],[(0,[z140,z423,z23,z3,z5,z6]),(0,[z22,z23,z282,z3,z5,z6]),(1,[z2,z731,z4,z5,z6]),(0,[z1,z2,z3,z949,z5,z6]),(0,[z142,z1,z23,z3,z5,z6])],[(0,[z1,z2,z3,z950,z5,z6]),(0,[z1,z23,z3,z43,z5,z6]),(0,[z1,z371,z2,z3,z5,z6]),(0,[z1,z951,z3,z4,z5,z6]),(0,[z1,z2,z3,z952,z5,z6])],[(0,[z1,z2,z3,z4,z953,z5]),(0,[z1,z2,z3,z4,z5,z954]),(0,[z1,z955,z3,z4,z5,z6]),(0,[z1,z743,z3,z4,z5,z6]),(0,[z1,z23,z3,z5,z612,z6]),(0,[z1,z27,z2,z3,z5,z17])]],
   [[(0,[z1,z49,z27,z2,z3,z5]),(0,[z1,z240,z2,z92,z4,z5]),(0,[z1,z23,z153,z3,z5,z6]),(0,[z1,z2,z478,z61,z5,z6]),(0,[z1,z378,z27,z3,z5,z6])],[(0,[z2,z53,z731,z4,z5,z6]),(0,[z1,z84,z23,z3,z5,z39]),(0,[z1,z23,z402,z3,z5,z6]),(0,[z78,z1,z2,z3,z4,z17]),(0,[z1,z956,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z800]),(0,[z1,z2,z189,z613,z5,z6]),(0,[z1,z683,z97,z4,z5,z6]),(0,[z1,z110,z23,z250,z5,z6]),(0,[z1,z84,z27,z3,z123,z5])],[(0,[z385,z1,z23,z3,z5,z6]),(0,[z1,z23,z197,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z957]),(0,[z1,z73,z23,z3,z5,z6]),(0,[z1,z958,z2,z3,z5,z6])],[(0,[z22,z1,z883,z3,z5,z6]),(0,[z233,z469,z2,z4,z5,z6]),(0,[z54,z2,z3,z4,z794,z6]),(0,[z2,z3,z4,z5,z791,z14])],[(0,[z1,z883,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z959]),(0,[z2,z3,z775,z4,z5,z6]),(0,[z1,z2,z28,z4,z324,z6])],[(0,[z1,z2,z960,z3,z5,z6]),(0,[z1,z27,z2,z774,z5,z6])],[]],
   [[(0,[z1,z352,z146,z2,z5,z6]),(0,[z1,z2,z3,z961,z5,z6]),(0,[z1,z23,z626,z3,z5,z6]),(0,[z1,z962,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z813]),(0,[z1,z2,z3,z729,z4,z5])],[(0,[z1,z287,z27,z3,z5,z6]),(0,[z1,z963,z2,z3,z5,z6]),(0,[z1,z2,z279,z4,z556,z6]),(0,[z78,z1,z2,z3,z62,z4])],[(0,[z1,z801,z23,z2,z3,z5]),(0,[z1,z2,z964,z4,z5,z6])],[(0,[z1,z23,z264,z3,z5,z6]),(0,[z1,z2,z3,z87,z593,z5]),(0,[z1,z207,z2,z3,z5,z259])],[(0,[z1,z2,z3,z965,z5,z6]),(0,[z1,z2,z3,z4,z966,z6])],[(0,[z1,z967,z3,z4,z5,z6]),(0,[z1,z92,z274,z4,z5,z6]),(0,[z102,z2,z3,z4,z5,z791]),(0,[z1,z103,z3,z104,z5,z6]),(0,[z1,z715,z2,z3,z4,z192])],[(0,[z1,z352,z208,z2,z4,z6]),(0,[z1,z2,z3,z4,z968,z6]),(0,[z1,z27,z656,z3,z5,z6]),(0,[z1,z2,z3,z877,z4,z6])],[(0,[z1,z382,z2,z3,z4,z6]),(0,[z1,z117,z111,z3,z5,z112]),(0,[z1,z2,z3,z4,z8,z52])]],
   [[(0,[z1,z2,z3,z4,z5,z969]),(1,[z1,z778,z4,z5,z6]),(0,[z1,z23,z3,z710,z5,z6]),(0,[z1,z134,z2,z4,z5,z252])],[(0,[z1,z2,z970,z4,z5,z6]),(0,[z1,z971,z2,z3,z5,z6]),(1,[z2,z3,z4,z5,z791])],[],[(0,[z1,z972,z2,z3,z4,z6]),(0,[z1,z973,z3,z4,z5,z6]),(0,[z1,z2,z3,z974,z4,z6]),(0,[z54,z2,z3,z4,z38,z6]),(0,[z1,z2,z3,z4,z5,z835]),(0,[z1,z23,z3,z5,z6,z259]),(0,[z1,z23,z3,z664,z5,z6]),(0,[z1,z2,z3,z4,z975,z6]),(0,[z1,z976,z3,z4,z5,z6])],[(0,[z1,z2,z3,z354,z4,z6])],[(0,[z1,z977,z2,z3,z5,z6]),(0,[z1,z2,z978,z3,z5,z6]),(0,[z1,z86,z465,z3,z5,z6])],[(0,[z1,z2,z4,z5,z979,z6]),(0,[z233,z1,z110,z23,z5,z6]),(0,[z1,z980,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z981,z6]),(0,[z1,z23,z3,z673,z5,z6]),(0,[z1,z2,z877,z4,z18,z6]),(1,[z1,z2,z729,z4,z5]),(0,[z142,z1,z465,z3,z5,z6])],[(0,[z140,z23,z128,z3,z5,z6]),(0,[z1,z240,z109,z3,z4,z5]),(0,[z1,z2,z3,z4,z752,z6]),(0,[z1,z982,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z983,z5,z6]),(0,[z1,z2,z984,z4,z5,z6]),(0,[z1,z23,z117,z3,z5,z112]),(0,[z1,z27,z3,z710,z5,z6]),(0,[z1,z260,z60,z61,z5,z6]),(0,[z1,z985,z3,z4,z5,z6]),(0,[z1,z2,z4,z399,z18,z6])],[(0,[z1,z23,z81,z2,z5,z6]),(0,[z1,z986,z3,z4,z5,z6]),(0,[z1,z84,z90,z3,z4,z5]),(0,[z1,z987,z3,z4,z5,z6])],[(0,[z1,z352,z33,z2,z4,z6]),(0,[z1,z2,z3,z4,z988,z6]),(0,[z1,z117,z3,z444,z5,z112])],[(0,[z1,z989,z3,z4,z5,z6]),(0,[z54,z1,z23,z103,z3,z6]),(0,[z1,z2,z4,z5,z990,z6])],[(0,[z1,z2,z991,z3,z5,z6]),(0,[z1,z23,z3,z685,z5,z6]),(0,[z1,z84,z371,z3,z5,z6]),(0,[z1,z3,z4,z992,z5,z6]),(0,[z1,z2,z279,z4,z5,z17])],[(0,[z140,z317,z128,z3,z4,z5]),(0,[z1,z993,z2,z3,z4,z5]),(0,[z1,z3,z4,z994,z5,z6]),(0,[z1,z23,z2,z3,z768,z6]),(0,[z1,z995,z3,z4,z5,z6]),(1,[z1,z2,z4,z8,z52])],[(0,[z1,z996,z2,z3,z4,z5]),(0,[z1,z208,z317,z2,z3,z4]),(0,[z210,z2,z3,z354,z93,z6]),(0,[z1,z2,z61,z754,z5,z6]),(0,[z1,z2,z28,z182,z4,z18])],[(0,[z140,z27,z128,z3,z5,z6]),(0,[z1,z287,z3,z93,z5,z6]),(0,[z102,z328,z2,z3,z4,z5]),(1,[z1,z3,z4,z748,z5])]],
   [[(0,[z1,z997,z3,z4,z5,z6]),(0,[z1,z27,z117,z3,z5,z112])],[(0,[z1,z27,z81,z2,z5,z6]),(0,[z1,z3,z4,z998,z5,z6]),(0,[z1,z2,z3,z457,z5,z6]),(0,[z1,z175,z27,z2,z3,z5]),(0,[z1,z2,z189,z754,z5,z6])],[(0,[z1,z23,z480,z3,z5,z6]),(0,[z1,z330,z2,z3,z527,z6])],[(0,[z54,z515,z2,z3,z4,z6]),(0,[z1,z2,z139,z3,z5,z6]),(0,[z1,z2,z3,z999,z5,z6]),(0,[z1,z27,z3,z85,z5,z6]),(0,[z1,z2,z56,z3,z5,z6]),(0,[z1,z27,z2,z984,z5,z6]),(0,[z326,z1,z2,z304,z5,z6]),(0,[z555,z1,z2,z4,z18,z6]),(0,[z1,z2,z162,z279,z4,z6]),(0,[z1,z2,z3,z4,z399,z52])],[(0,[z1,z2,z1000,z4,z5,z6]),(0,[z1,z3,z4,z1001,z5,z6])],[(0,[z1,z317,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z1002,z6]),(0,[z78,z1,z2,z3,z4,z324]),(0,[z1,z2,z51,z4,z192,z52]),(0,[z78,z1,z715,z2,z3,z4])],[(0,[z1,z1003,z2,z4,z5,z6]),(0,[z1,z110,z23,z3,z5,z6]),(0,[z1,z2,z3,z1004,z5,z6])],[(0,[z1,z27,z2,z3,z5,z6]),(0,[z140,z33,z128,z3,z4,z6]),(0,[z1,z712,z3,z4,z5,z6]),(0,[z152,z23,z2,z53,z5,z6]),(0,[z1,z743,z3,z159,z5,z6]),(0,[z102,z2,z3,z200,z4,z5]),(0,[z1,z3,z104,z43,z5,z6]),(0,[z1,z2,z3,z1005,z5,z6]),(0,[z1,z3,z1006,z4,z5,z6]),(0,[z1,z1007,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z1008,z5,z6]),(0,[z1,z2,z293,z354,z4,z6]),(0,[z1,z175,z23,z2,z3,z5]),(0,[z1,z23,z3,z186,z5,z6]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1,z2,z28,z877,z4,z6])],[(0,[z1,z33,z81,z2,z4,z6]),(0,[z214,z256,z2,z3,z4,z5]),(0,[z1010,z1,z2,z3,z4,z6]),(0,[z1,z23,z113,z3,z5,z6]),(0,[z1,z2,z3,z4,z324,z252]),(0,[z1,z1011,z2,z3,z5,z6])],[(0,[z1,z1012,z2,z3,z4,z6]),(0,[z1,z2,z877,z4,z5,z6])],[(0,[z1,z23,z71,z3,z5,z6])],[(0,[z1,z208,z27,z2,z3,z6])],[(0,[z1,z23,z3,z30,z5,z6])],[(0,[z1,z2,z1013,z4,z5,z6]),(0,[z1,z2,z3,z105,z174,z6])],[(0,[z1,z33,z2,z3,z4,z6]),(0,[z152,z27,z2,z53,z5,z6]),(0,[z1,z2,z3,z4,z794,z6]),(0,[z1,z2,z111,z3,z5,z6]),(0,[z1,z190,z27,z2,z191,z5])]],
   [[(0,[z1,z2,z3,z1014,z5,z6]),(0,[z1,z27,z3,z186,z5,z6])],[(0,[z1,z2,z1015,z4,z5,z6]),(0,[z1,z2,z3,z1016,z5,z6]),(0,[z1,z1017,z2,z3,z4,z5]),(0,[z1,z23,z154,z3,z5,z6]),(0,[z1,z27,z113,z3,z5,z6]),(0,[z1,z2,z1018,z4,z5,z6])],[(0,[z1,z81,z317,z2,z4,z5]),(0,[z1,z2,z3,z1019,z5,z6])],[(0,[z1,z2,z1020,z4,z5,z6]),(0,[z1,z2,z3,z5,z1021,z6]),(0,[z142,z1,z2,z3,z40,z5])],[(0,[z22,z1,z88,z3,z5,z6]),(0,[z1,z88,z33,z2,z3,z6]),(0,[z1,z260,z27,z3,z5,z6])],[(0,[z1,z49,z208,z2,z3,z4]),(0,[z210,z109,z3,z93,z5,z6]),(0,[z1,z27,z2,z3,z5,z1022]),(0,[z1,z512,z2,z276,z5,z6])],[(0,[z1,z287,z3,z59,z5,z6]),(0,[z1,z190,z23,z2,z191,z5]),(0,[z1,z23,z3,z44,z5,z6])],[(0,[z1,z2,z3,z1023,z5,z6]),(0,[z1,z23,z3,z80,z5,z6]),(0,[z1,z3,z4,z186,z5,z6]),(0,[z1,z27,z3,z45,z5,z6]),(0,[z1,z2,z3,z1024,z5,z6])]],
   [[(0,[z1,z2,z3,z1025,z4,z6]),(0,[z1,z2,z3,z1026,z5,z6]),(0,[z1,z3,z97,z272,z5,z6])],[(0,[z1,z2,z92,z319,z4,z5]),(0,[z1,z3,z4,z748,z5,z6])],[(0,[z1,z2,z3,z1027,z4,z5]),(0,[z1,z2,z1028,z3,z4,z5]),(0,[z233,z2,z160,z4,z5,z6]),(0,[z1,z27,z526,z3,z5,z6]),(0,[z1,z23,z3,z5,z6,z95]),(0,[z1,z23,z2,z3,z176,z6]),(0,[z1,z2,z3,z444,z5,z6])],[(0,[z1,z109,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1029,z6]),(0,[z1,z382,z3,z274,z4,z6]),(0,[z1,z369,z23,z3,z5,z6])],[(0,[z1,z1030,z2,z3,z5,z6]),(0,[z1,z1031,z3,z4,z5,z6]),(0,[z1,z2,z3,z1032,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1033]),(0,[z1,z42,z3,z4,z43,z6])],[(0,[z1,z23,z3,z5,z6,z119]),(0,[z1,z23,z688,z3,z5,z6]),(0,[z1,z2,z1034,z4,z5,z6]),(0,[z1,z86,z2,z947,z3,z5])],[(0,[z1,z2,z3,z4,z5,z1035]),(0,[z1,z2,z3,z1036,z5,z6]),(0,[z1,z96,z97,z4,z5,z6]),(0,[z1,z23,z3,z97,z5,z6]),(0,[z1,z2,z3,z4,z1037,z5])]],
   [[(0,[z1,z2,z1038,z4,z5,z6]),(0,[z1,z110,z353,z4,z5,z6]),(0,[z1,z2,z1039,z4,z5,z6])],[(0,[z1,z1040,z2,z3,z5,z6]),(0,[z1,z751,z23,z2,z5,z6]),(0,[z1,z583,z3,z4,z5,z112]),(0,[z1,z1041,z3,z4,z5,z6]),(0,[z1,z2,z3,z1042,z5,z6]),(0,[z1,z2,z1043,z3,z5,z6])],[(0,[z1,z110,z3,z272,z5,z6]),(0,[z1,z27,z2,z3,z176,z6]),(0,[z1,z2,z754,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z8])],[(0,[z152,z2,z53,z4,z5,z6]),(0,[z102,z1,z84,z23,z3,z5]),(0,[z1,z2,z28,z4,z18,z412]),(0,[z1,z2,z1044,z4,z5,z6])],[(0,[z1,z2,z1045,z4,z5,z6]),(0,[z2,z3,z4,z5,z791,z6]),(0,[z1,z2,z3,z87,z5,z137])],[(0,[z1,z3,z723,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1046])],[(0,[z1,z2,z3,z332,z5,z6]),(0,[z1,z23,z2,z3,z721,z6]),(0,[z1,z898,z23,z2,z3,z5])],[(0,[z1,z2,z3,z1047,z5,z6]),(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z324,z6]),(0,[z1,z103,z56,z3,z55,z6]),(0,[z1,z2,z4,z5,z18,z412])]],
   [[(0,[z1,z23,z292,z3,z5,z6])],[(0,[z1,z2,z1049,z4,z5,z6]),(0,[z1,z1050,z2,z3,z4,z5]),(0,[z1,z371,z3,z5,z6,z112])],[(0,[z233,z23,z2,z160,z5,z6]),(0,[z1,z382,z2,z293,z4,z6]),(0,[z1,z2,z3,z4,z5,z1051]),(0,[z1,z2,z947,z3,z5,z137])],[(0,[z712,z128,z3,z4,z5,z6]),(0,[z140,z49,z128,z3,z4,z5]),(0,[z1,z2,z3,z1052,z5,z6]),(0,[z1,z23,z3,z274,z5,z6]),(0,[z629,z2,z3,z93,z5,z6]),(0,[z1,z23,z668,z3,z5,z6]),(0,[z1,z260,z3,z4,z5,z6]),(0,[z1,z113,z3,z4,z5,z6])],[(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1,z2,z1054,z3,z5,z6]),(0,[z494,z1,z23,z3,z5,z6]),(0,[z1,z2,z3,z87,z5,z39]),(0,[z1,z1055,z3,z4,z5,z6]),(0,[z1,z2,z3,z191,z4,z324])],[(0,[z1,z49,z81,z2,z4,z5]),(0,[z1,z2,z1056,z4,z5,z6])],[(0,[z1,z23,z211,z3,z5,z6])],[(0,[z1,z240,z382,z2,z3,z4]),(0,[z102,z23,z2,z3,z5,z14]),(0,[z1,z23,z3,z718,z5,z6]),(0,[z1,z175,z2,z28,z4,z18])]],
   [[(0,[z1,z2,z3,z4,z1057,z6])],[(0,[z1,z2,z3,z491,z5,z6]),(0,[z1,z2,z1058,z4,z5,z6]),(0,[z1,z1059,z2,z3,z5,z6]),(0,[z1,z23,z686,z3,z5,z6]),(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z2,z4,z18,z52,z252])],[(0,[z1,z2,z3,z4,z5,z1061]),(0,[z1,z2,z3,z1062,z5,z6]),(0,[z233,z27,z2,z160,z5,z6]),(0,[z1,z2,z3,z4,z1063,z6]),(0,[z1,z2,z136,z947,z3,z5])],[(0,[z140,z81,z128,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1022]),(0,[z1,z27,z3,z274,z5,z6]),(0,[z1,z27,z2,z3,z840,z5]),(0,[z1,z2,z792,z3,z105,z6])],[(0,[z1,z2,z3,z1064,z4,z6]),(0,[z1,z42,z148,z3,z4,z6]),(0,[z1,z2,z189,z250,z5,z6]),(0,[z1,z2,z162,z4,z18,z6])],[(0,[z1,z2,z1065,z4,z5,z6]),(0,[z1,z23,z27,z3,z5,z6]),(0,[z1,z3,z85,z710,z5,z6]),(0,[z1,z2,z1066,z4,z5,z6])],[(0,[z1,z2,z3,z354,z174,z6]),(0,[z1,z23,z148,z3,z5,z6]),(0,[z1,z2,z3,z5,z882,z6]),(0,[z1,z23,z3,z188,z5,z6]),(0,[z1,z42,z116,z3,z43,z6]),(0,[z1,z2,z792,z3,z4,z6])],[(0,[z1,z2,z3,z1067,z5,z6]),(0,[z1,z2,z3,z1068,z5,z6]),(0,[z1,z1069,z3,z4,z5,z6]),(0,[z25,z1,z23,z103,z3,z6]),(0,[z102,z27,z2,z3,z5,z14]),(0,[z1010,z1,z23,z2,z3,z6]),(0,[z1,z12,z2,z3,z5,z375])]],
   [[(0,[z1,z1070,z2,z3,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z3,z1072,z4,z5,z6]),(0,[z1,z84,z23,z3,z5,z375]),(0,[z1,z23,z261,z3,z5,z6]),(0,[z1,z117,z3,z4,z748,z5])],[(0,[z1,z23,z3,z172,z5,z6]),(0,[z1,z66,z2,z3,z354,z6]),(0,[z1,z110,z778,z4,z5,z6]),(0,[z1,z23,z861,z2,z3,z6]),(0,[z1,z27,z2,z914,z5,z6]),(0,[z1,z2,z729,z4,z5,z6]),(0,[z1,z2,z947,z3,z87,z5])],[(0,[z140,z88,z128,z3,z5,z6]),(0,[z1,z23,z2,z293,z5,z6]),(0,[z1,z2,z3,z4,z1073,z6]),(0,[z1,z1074,z3,z4,z5,z6])],[(0,[z1,z352,z88,z2,z5,z6])],[(0,[z1,z88,z81,z2,z5,z6]),(0,[z233,z2,z731,z4,z5,z6]),(0,[z210,z382,z2,z3,z93,z6]),(0,[z1,z66,z2,z3,z159,z6]),(0,[z1,z465,z27,z3,z5,z6])],[(0,[z1,z2,z3,z4,z1075,z6])],[(0,[z152,z271,z2,z4,z5,z6]),(0,[z214,z621,z2,z3,z4,z5]),(0,[z1,z255,z2,z3,z5,z39]),(0,[z1,z23,z314,z3,z5,z6]),(0,[z1,z1076,z3,z4,z5,z6])],[(0,[z1,z23,z317,z2,z3,z5]),(0,[z1,z2,z1077,z3,z5,z6]),(0,[z1,z23,z199,z3,z5,z6]),(0,[z1,z2,z3,z1078,z5,z6]),(0,[z1,z23,z2,z1000,z5,z6]),(0,[z1,z60,z113,z61,z5,z6])]],
   [[(0,[z1,z2,z1079,z4,z5,z6]),(0,[z474,z1,z23,z3,z5,z6]),(0,[z1,z23,z223,z3,z5,z6]),(0,[z1,z116,z2,z3,z5,z6]),(0,[z1,z315,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z17])],[(0,[z1,z23,z3,z183,z5,z6]),(0,[z1,z121,z3,z4,z5,z6]),(0,[z1,z315,z27,z2,z5,z6]),(0,[z78,z1,z2,z278,z279,z4])],[(0,[z1,z23,z2,z3,z5,z6]),(0,[z1,z27,z2,z293,z5,z6]),(0,[z1,z23,z3,z5,z6,z230]),(0,[z1,z3,z4,z710,z5,z6]),(0,[z1,z190,z2,z4,z5,z8]),(1,[z1,z2,z947,z3,z5])],[(0,[z1,z1080,z3,z4,z5,z6]),(0,[z1,z2,z3,z1081,z5,z6])],[(0,[z140,z479,z3,z4,z5,z6]),(0,[z1,z96,z637,z4,z5,z6]),(0,[z320,z1,z23,z3,z5,z6]),(0,[z1,z23,z2,z3,z182,z5]),(0,[z2,z3,z4,z5,z6,z1082]),(0,[z1,z2,z3,z4,z192,z324]),(0,[z1,z2,z947,z3,z4,z5]),(0,[z1,z315,z2,z4,z192,z52])],[(0,[z1,z2,z1083,z3,z4,z6]),(0,[z152,z2,z731,z4,z5,z6]),(0,[z1,z109,z382,z3,z4,z6]),(0,[z1,z2,z92,z354,z4,z6])],[(0,[z1,z2,z3,z1084,z5,z6]),(0,[z1,z49,z88,z2,z3,z5]),(0,[z1,z2,z3,z4,z1085,z6]),(0,[z1,z1086,z3,z4,z5,z6]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z1,z23,z3,z243,z5,z6]),(0,[z1,z23,z2,z3,z192,z52])],[(0,[z1,z27,z317,z2,z3,z5]),(0,[z1,z109,z27,z3,z5,z6]),(0,[z1,z1087,z2,z3,z5,z6]),(0,[z1,z84,z23,z3,z5,z6]),(0,[z1,z23,z3,z568,z5,z6]),(0,[z1,z1088,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 535).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1060).take 116) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1176)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [535, 525, 116] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 113).take 128).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 241).take 15).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [113, 128, 15] = true :=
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

end PEqualNP.Outside.L_meta_90028

theorem PEqualNP.Outside.L_meta_90028 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264000 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264000 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_90028.solve