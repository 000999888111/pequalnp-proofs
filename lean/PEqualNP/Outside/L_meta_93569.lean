import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93569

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
  Nat.testBit (4008241856 * 2 ^ 32 + 4008225408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00046c2b8010d956#64 ++ 0x00023615c0086cab#64 ++ 0xf68cfc7f8231ffff#64 ++ 0x7b467e3fc118ffff#64 : BitVec 256),
   (0x02311598b4c62cca#64 ++ 0x01188acc5a631665#64 ++ 0xff731f99fdce3ccf#64 ++ 0xffb98fccfee71e67#64 : BitVec 256),
   (0x1982a2e15e0b470c#64 ++ 0x0cc15170af05a386#64 ++ 0xbb83e3e1fe0fc70f#64 ++ 0xddc1f1f0ff07e387#64 : BitVec 256),
   (0x45d803d40f6006a0#64 ++ 0x22ec01ea07b00350#64 ++ 0xddfc03fe0ff007f1#64 ++ 0xeefe01ff07f803f8#64 : BitVec 256),
   (0xa1efd8000bbdb000#64 ++ 0x50f7ec0005ded800#64 ++ 0xeffffc000ffff801#64 ++ 0xf7fffe0007fffc00#64 : BitVec 256),
   (0x71ffff7fe0000000#64 ++ 0xb8ffffbff0000000#64 ++ 0x71fffffff0000001#64 ++ 0xb8fffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [9, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z1 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z2 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z3 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z4 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x71fffffff0000001 0xb8fffffff8000000

def z5 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z6 : W := mkw 0xa3ffd9903fffb488 0x51ffecc81fffda44 0xefffff807ffff801 0xf7ffffc03ffffc00

def z7 : W := mkw 0x0000000000000000 0x0000000000000000 0xd48c007e023007f1 0x6a46003f011803f8

def z8 : W := mkw 0xf1ffff7feb399000 0xf8ffffbff59cc800 0x71fffffff231c001 0xb8fffffff918e000

def z9 : W := mkw 0x0221108014c62cca 0x011088400a631665 0xef731c000dce3ccf 0xf7b98e0006e71e67

def z10 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x100003fff0000000 0x080001fff8000000

def z11 : W := mkw 0x47f917dcbfe62eea 0x23fc8bee5ff31775 0xffff1ffffffe3fff 0xffff8fffffff1fff

def z12 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z13 : W := mkw 0x02100598b4420cca 0x010802cc5a210665 0x10000399f00004ce 0x080001ccf8000267

def z14 : W := mkw 0x180022e15402470c 0x0c001170aa012386 0x100003e1f000070e 0x080001f0f8000387

def z15 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x8a0000000e0fc70e 0x450000000707e387

def z16 : W := mkw 0xa9efd8801fbff70c 0x54f7ec400fdffb86 0xeffffc000fffff0f 0xf7fffe0007ffff87

def z17 : W := mkw 0x41d8035400000000 0x20ec01aa00000000 0x51fc03fe00000001 0xa8fe01ff00000000

def z18 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0xfffffffffffff801 0xfffffffffffffc00

def z19 : W := mkw 0x800000000bbdb000 0x4000000005ded800 0x8e0000000ffff800 0x4700000007fffc00

def z20 : W := mkw 0x0200008014c62488 0x010000400a631244 0x080000000dce0000 0x0400000006e70000

def z21 : W := mkw 0x0231119034c62488 0x011888c81a631244 0x097303807dce0000 0x84b981c03ee70000

def z22 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0x090303807c0e0000 0x848181c03e070000

def z23 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x0173038070000000 0x80b981c038000000

def z24 : W := mkw 0xa027d800009db000 0x5013ec00004ed800 0xe68ffc00023ff801 0x7347fe00011ffc00

def z25 : W := mkw 0x0021140880842842 0x00108a0440421421 0xff731c198dce3ccf 0xffb98e0cc6e71e67

def z26 : W := mkw 0x0200008014420cca 0x010000400a210665 0x00000000000004ce 0x0000000000000267

def z27 : W := mkw 0x61ffdd1ea0000000 0xb0ffee8f50000000 0x61fffc1e00000001 0xb0fffe0f00000000

def z28 : W := mkw 0x02000408b002084a 0x0100020458010425 0x00000001f000000e 0x00000000f8000007

def z29 : W := mkw 0x71ca824440000000 0xb8e5412220000000 0x0000000000000000 0x0000000000000000

def z30 : W := mkw 0x023135b9b4c66dce 0x01189adcda6336e7 0xfff3fff9ffcfffcf 0xfff9fffcffe7ffe7

def z31 : W := mkw 0x00044c0a80109852 0x0002260540084c29 0x440c1c1e003038f0 0x22060e0f00181c78

def z32 : W := mkw 0x1982a6e9de0b4f4e 0x0cc15374ef05a7a7 0xff83fff9fe0fffcf 0xffc1fffcff07ffe7

def z33 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z34 : W := mkw 0xb1effa614bbdb000 0x58f7fd30a5ded800 0xffffffe1fffff801 0xfffffff0fffffc00

def z35 : W := mkw 0xf1ffff7fe09db000 0xf8ffffbff04ed800 0x73fffffff00ff801 0xb9fffffff807fc00

def z36 : W := mkw 0xe07d5d1ea1b4b000 0xf03eae8f50da5800 0x447c1c1e01f03800 0x223e0e0f00f81c00

def z37 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x2200fc018001f80e 0x11007e00c000fc07

def z38 : W := mkw 0x0010019004400480 0x000800c802200240 0xdd7003980dc004c1 0xeeb801cc06e00260

def z39 : W := mkw 0x50146f7fe0000000 0xa80a37bff0000000 0x708cfffff0000001 0x38467ffff8000000

def z40 : W := mkw 0xa1eb90000bad2000 0x50f5c80005d69000 0x097300000dce0000 0x84b9800006e70000

def z41 : W := mkw 0x1982a2e14e094704 0x0cc15170a704a382 0x9980e3e00e01c701 0xccc071f00700e380

def z42 : W := mkw 0x018002c00e000600 0x00c0016007000300 0x998003e00e000701 0xccc001f007000380

def z43 : W := mkw 0x44580114016000a0 0x222c008a00b00050 0x447c001e01f000f0 0x223e000f00f80078

def z44 : W := mkw 0xa027d800009db000 0x5013ec00004ed800 0x2203fc00000ff800 0x1101fe000007fc00

def z45 : W := mkw 0x02211408a0842842 0x01108a0450421421 0x00001c0000003800 0x00000e0000001c00

def z46 : W := mkw 0x0021100000842000 0x0010880000421000 0xef731c000dce3801 0xf7b98e0006e71c00

def z47 : W := mkw 0x71ceee6fc0000000 0xb8e77737e0000000 0x708cfc7f80000001 0x38467e3fc0000000

def z48 : W := mkw 0x060000801fe62eea 0x030000400ff31775 0x8e0000000ffe3ffe 0x4700000007ff1fff

def z49 : W := mkw 0x463117dcb4c62eea 0x23188bee5a631775 0xff731ffffdce3fff 0xffb98ffffee71fff

def z50 : W := mkw 0x098280801e0b470c 0x04c140400f05a386 0xab83e0000e0fc70f 0xd5c1f0000707e387

def z51 : W := mkw 0x0200048894c62cca 0x010002444a631665 0xfe001c198dce3ccf 0x7f000e0cc6e71e67

def z52 : W := mkw 0x01c800000b200000 0x00e4000005900000 0xcdfc00000ff00001 0xe6fe000007f80000

def z53 : W := mkw 0x7037ff7fe0000000 0xb81bffbff0000000 0x3003fffff0000000 0x1801fffff8000000

def z54 : W := mkw 0x71ffff7fe0000842 0xb8ffffbff0000421 0xf7fffffff0003ccf 0xfbfffffff8001e67

def z55 : W := mkw 0x018002c00e000600 0x00c0016007000300 0x090003800c000000 0x848001c006000000

def z56 : W := mkw 0x0004480000109000 0x0002240000084800 0xe68cfc000231f801 0x73467e000118fc00

def z57 : W := mkw 0xa1cee8230b39d114 0x50e77411859ce88a 0x008ce0660231c330 0x004670330118e198

def z58 : W := mkw 0x71fffffff4020408 0xb8fffffffa010204 0xfbfffffffc0e040f 0xfdfffffffe070207

def z59 : W := mkw 0x79ceeae75e0b470c 0xbce77573af05a386 0xbb8fe3e7fe0fc70f 0xddc7f1f3ff07e387

def z60 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xce701c180dce3cce 0x67380e0c06e71e67

def z61 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0xef731c180dce38c1 0xf7b98e0c06e71c60

def z62 : W := mkw 0x1182a2e14e000600 0x08c15170a7000300 0xb983e3e1fe000701 0xdcc1f1f0ff000380

def z63 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xcdfc03800ff00001 0xe6fe01c007f80000

def z64 : W := mkw 0x45d803540b6002a0 0x22ec01aa05b00150 0x44fc007e03f003f0 0x227e003f01f801f8

def z65 : W := mkw 0x1182a26140004104 0x08c15130a0002082 0xb383e3e1f201c70f 0xd9c1f1f0f900e387

def z66 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0x0080e0600201c300 0x004070300100e180

def z67 : W := mkw 0xa3ffdd98bfffbcca 0x51ffeecc5fffde65 0xffffff99fffffccf 0xffffffccfffffe67

def z68 : W := mkw 0x5000226740000000 0xa8001133a0000000 0x0000006600000000 0x0000003300000000

def z69 : W := mkw 0x0182800000000000 0x00c1400000000000 0x2183e00000000001 0x90c1f00000000000

def z70 : W := mkw 0xb9effae15fbff70c 0x5cf7fd70afdffb86 0xffffffe1ffffff0f 0xfffffff0ffffff87

def z71 : W := mkw 0x0000202100004104 0x0000101080002082 0xb280e0618201c70f 0x59407030c100e387

def z72 : W := mkw 0x45dc6fff8f70dff6 0x22ee37ffc7b86ffb 0xfffcffff8ff1ffff 0xfffe7fffc7f8ffff

def z73 : W := mkw 0x000468230010d114 0x000234118008688a 0x008ce0660231c330 0x004670330118e198

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x508c007e00000001 0x2846003f00000000

def z75 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x097003800dc00000 0x84b801c006e00000

def z76 : W := mkw 0x45d803d41f6206a8 0x22ec01ea0fb10354 0xffff03fffffe07ff 0xffff81ffffff03ff

def z77 : W := mkw 0xa06d580001b4b000 0x5036ac0000da5800 0x447c1c0001f03800 0x223e0e0000f81c00

def z78 : W := mkw 0x5992a7fffe0b470c 0xacc953ffff05a386 0xbb83e3fffe0fc70f 0xddc1f1ffff07e387

def z79 : W := mkw 0x607d5d1ea0000000 0xb03eae8f50000000 0x407c1c1e00000000 0x203e0e0f00000000

def z80 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x71731f99f0000001 0xb8b98fccf8000000

def z81 : W := mkw 0xf1fb93546bad2000 0xf8fdc9aa35d69000 0x097303807dce0000 0x84b981c03ee70000

def z82 : W := mkw 0xf1ffdb546bbdb000 0xf8ffedaa35ded800 0xefffff807ffff801 0xf7ffffc03ffffc00

def z83 : W := mkw 0x71ceea6740000000 0xb8e77533a0000000 0x008ce06600000000 0x0046703300000000

def z84 : W := mkw 0x0000242b80004956 0x00001215c00024ab 0x1000007f800007fe 0x0800003fc00003ff

def z85 : W := mkw 0x0000000010020008 0x0000000008010004 0x22030001f00e000e 0x11018000f8070007

def z86 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x0983e3e07e0fc300 0x84c1f1f03f07e180

def z87 : W := mkw 0x45d807dc8f600ee2 0x22ec03ee47b00771 0xfffc1fff8ff03fff 0xfffe0fffc7f81fff

def z88 : W := mkw 0x0000008014020408 0x000000400a010204 0xbb030381fc0e040f 0xdd8181c0fe070207

def z89 : W := mkw 0x607d5d1ea0000000 0xb03eae8f50000000 0x717f1f9ff0000001 0xb8bf8fcff8000000

def z90 : W := mkw 0x018280000a090000 0x00c1400005048000 0xab83e0000e0fc001 0xd5c1f0000707e000

def z91 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0x75731f99f1c038c1 0xbab98fccf8e01c60

def z92 : W := mkw 0x0010011000000000 0x0008008800000000 0x5170039800000001 0xa8b801cc00000000

def z93 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x8e0000000dce3cce 0x4700000006e71e67

def z94 : W := mkw 0x02046cab94d6fdde 0x01023655ca6b7eef 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z95 : W := mkw 0x5ddaa3f55f6b47ac 0x2eed51faafb5a3d6 0xffffe3ffffffc7ff 0xfffff1ffffffe3ff

def z96 : W := mkw 0x18028000500b0008 0x0c01400028058004 0x00030000700e0000 0x0001800038070000

def z97 : W := mkw 0xe5ffdbd40ffdb6a0 0x72ffedea07fedb50 0xfffffffe0ffffff1 0xffffffff07fffff8

def z98 : W := mkw 0x0000040880000842 0x0000020440000421 0xf6001c1980003ccf 0x7b000e0cc0001e67

def z99 : W := mkw 0x71ffdf5ee0000000 0xb8ffefaf70000000 0x417f1f9e70000000 0xa0bf8fcf38000000

def z100 : W := mkw 0xf1ceea674b399000 0xf8e77533a59cc800 0x008ce0660231c000 0x004670330118e000

def z101 : W := mkw 0xa1efdc088bbdb842 0x50f7ee0445dedc21 0xfffffc198ffffccf 0xfffffe0cc7fffe67

def z102 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x2b731f81fdce380e 0x95b98fc0fee71c07

def z103 : W := mkw 0x00311518a0000842 0x00188a8c50000421 0xf7731f99f0003ccf 0xfbb98fccf8001e67

def z104 : W := mkw 0x01e910000ba42000 0x00f4880005d21000 0xefff1c000ffe3801 0xf7ff8e0007ff1c00

def z105 : W := mkw 0xa1effc2b8bbdf956 0x50f7fe15c5defcab 0xfffffc7f8fffffff 0xfffffe3fc7ffffff

def z106 : W := mkw 0xf1ffff7febbdf956 0xf8ffffbff5defcab 0xffffffffffffffff 0xffffffffffffffff

def z107 : W := mkw 0x44100114004000a0 0x2208008a00200050 0x0000001e000000f0 0x0000000f00000078

def z108 : W := mkw 0x459003d40e4006a0 0x22c801ea07200350 0x998003fe0e0007f1 0xccc001ff070003f8

def z109 : W := mkw 0x45d803540b200220 0x22ec01aa05900110 0x51fc03fe02300331 0xa8fe01ff01180198

def z110 : W := mkw 0x3027fc2be010d956 0x9813fe15f0086cab 0x2203fc01f001f80e 0x1101fe00f800fc07

def z111 : W := mkw 0x00100518a0000000 0x0008028c50000000 0x10000399f0000000 0x080001ccf8000000

def z112 : W := mkw 0x0031111020000000 0x0018888810000000 0x0173038070000000 0x80b981c038000000

def z113 : W := mkw 0x5010035460000000 0xa80801aa30000000 0x0000038070000000 0x000001c038000000

def z114 : W := mkw 0xa06d580001b4b000 0x5036ac0000da5800 0xef7f1c000dfe3801 0xf7bf8e0006ff1c00

def z115 : W := mkw 0xf9ffffffffbff70c 0xfcffffffffdffb86 0xffffffffffffff0f 0xffffffffffffff87

def z116 : W := mkw 0xa1eff8230bbdf114 0x50f7fc1185def88a 0xeffffc660ffffb31 0xf7fffe3307fffd98

def z117 : W := mkw 0x45d827ff8f604ff6 0x22ec13ffc7b027fb 0xddfc03ff8ff007ff 0xeefe01ffc7f803ff

def z118 : W := mkw 0x45f917dcaf6006a0 0x22fc8bee57b00350 0xfdff1ffffff007f1 0xfeff8ffffff803f8

def z119 : W := mkw 0x01c800000b200000 0x00e4000005900000 0xddfc007e0ff007f1 0xeefe003f07f803f8

def z120 : W := mkw 0x040000800f6006a0 0x0200004007b00350 0x8c0000000ff007f0 0x4600000007f803f8

def z121 : W := mkw 0x0186c8000a199000 0x00c36400050cc800 0xef8ffc000e3ff801 0xf7c7fe00071ffc00

def z122 : W := mkw 0x018280801e0b0408 0x00c140400f058204 0xbb83e381fe0fc40f 0xddc1f1c0ff07e207

def z123 : W := mkw 0x1186ee6bc0000000 0x08c37735e0000000 0x718ffffff0000001 0xb8c7fffff8000000

def z124 : W := mkw 0x1982a2e15e0b0608 0x0cc15170af058304 0x3983e3e1fc0e0001 0x9cc1f1f0fe070000

def z125 : W := mkw 0x1802a021500b410c 0x0c015010a805a086 0x2203e001f00fc00e 0x1101f000f807e007

def z126 : W := mkw 0x0048000001200000 0x0024000000900000 0x447c000001f00000 0x223e000000f80000

def z127 : W := mkw 0x021025bbb4424dde 0x010812ddda2126ef 0x100003fff00007fe 0x080001fff80003ff

def z128 : W := mkw 0x1986eeebde1bdf5e 0x0cc37775ef0defaf 0xff8ffffffe3fffff 0xffc7ffffff1fffff

def z129 : W := mkw 0x06311598bfe62eea 0x03188acc5ff31775 0xff731f99fffe3fff 0xffb98fccffff1fff

def z130 : W := mkw 0x1982a261500b410c 0x0cc15130a805a086 0x3383e3e1f00fc00f 0x99c1f1f0f807e007

def z131 : W := mkw 0x71ffff7fe0109852 0xb8ffffbff0084c29 0x75fffffff03038f1 0xbafffffff8181c78

def z132 : W := mkw 0x02211408b086284a 0x01108a0458431425 0x22031c01f00e380e 0x11018e00f8071c07

def z133 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z134 : W := mkw 0x55d827ffef6006a0 0xaaec13fff7b00350 0xddfc03fffff007f1 0xeefe01fffff803f8

def z135 : W := mkw 0x44580114016000a0 0x222c008a00b00050 0xd4fc007e03f007f1 0x6a7e003f01f803f8

def z136 : W := mkw 0x04000080044006a0 0x0200004002200350 0x00000000000007f0 0x00000000000003f8

def z137 : W := mkw 0x080020a11e0b470c 0x040010508f05a386 0xba80e0618e0fc70f 0x5d407030c707e387

def z138 : W := mkw 0x0002800000090000 0x0001400000048000 0x2203e000000fc000 0x1101f0000007e000

def z139 : W := mkw 0x840000800ffdb6a0 0x4200004007fedb50 0x8e0000000ffffff0 0x4700000007fffff8

def z140 : W := mkw 0x3023900060000000 0x9811c80030000000 0x0003000070000000 0x0001800038000000

def z141 : W := mkw 0x1bb3b7f9fecf6fce 0x0dd9dbfcff67b7e7 0xfff3fff9ffcfffcf 0xfff9fffcffe7ffe7

def z142 : W := mkw 0x0010059884400cc2 0x000802cc42200661 0xff701f998dc03ccf 0xffb80fccc6e01e67

def z143 : W := mkw 0x79fffffffe0b470c 0xbcffffffff05a386 0xfbfffffffe0fc70f 0xfdffffffff07e387

def z144 : W := mkw 0x71fffb7760000000 0xb8fffdbbb0000000 0x01ffe3e670000000 0x80fff1f338000000

def z145 : W := mkw 0x02357dbbb4d6fdde 0x011abeddda6b7eef 0xffffffffffffffff 0xffffffffffffffff

def z146 : W := mkw 0x1bb7fffbfedfffde 0x0ddbfffdff6fffef 0xffffffffffffffff 0xffffffffffffffff

def z147 : W := mkw 0x13b3b7f9f4c62cca 0x09d9dbfcfa631665 0xfff3fff9fdce3ccf 0xfff9fffcfee71e67

def z148 : W := mkw 0x000448000010d956 0x0002240000086cab 0xe68cfc000231ffff 0x73467e000118ffff

def z149 : W := mkw 0x75fb93d46f6006a0 0xbafdc9ea37b00350 0xddff03fe7ff007f1 0xeeff81ff3ff803f8

def z150 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x40fcfc7e00000000 0x207e7e3f00000000

def z151 : W := mkw 0xa1a7d8000a9db000 0x50d3ec00054ed800 0xab83fc000e0ff801 0xd5c1fe000707fc00

def z152 : W := mkw 0x3027fc2be0000000 0x9813fe15f0000000 0x2003fc01f0000000 0x1001fe00f8000000

def z153 : W := mkw 0x02100518a04008c2 0x0108028c50200461 0x00000018000000c0 0x0000000c00000060

def z154 : W := mkw 0x0a311598becf6fce 0x05188acc5f67b7e7 0xff731f99ffcfffcf 0xffb98fccffe7ffe7

def z155 : W := mkw 0x73ffff7fe0c428c2 0xb9ffffbff0621461 0x75fffffff1c038c1 0xbafffffff8e01c60

def z156 : W := mkw 0xa06fd80001bdb000 0x5037ec0000ded800 0x667ffc0001fff800 0x333ffe0000fffc00

def z157 : W := mkw 0x180022e15402470c 0x0c001170aa012386 0xb280e3e1f201c70f 0x594071f0f900e387

def z158 : W := mkw 0x02355d1aa0d4b8d2 0x011aae8d506a5c69 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z159 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0x44701c1801c038c0 0x22380e0c00e01c60

def z160 : W := mkw 0x45c802440b200220 0x22e4012205900110 0x008c006602300330 0x0046003301180198

def z161 : W := mkw 0x441003d4044006a0 0x220801ea02200350 0x100003fe000007f0 0x080001ff000003f8

def z162 : W := mkw 0x5031377fe0000000 0xa8189bbff0000000 0x71731ffff0000001 0xb8b98ffff8000000

def z163 : W := mkw 0x1982a2615a0b430c 0x0cc15130ad05a186 0x2283e061f20fc30e 0x1141f030f907e187

def z164 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x8a80e0600e0fc70e 0x454070300707e387

def z165 : W := mkw 0x0021100000000000 0x0010880000000000 0x61731c0000000001 0xb0b98e0000000000

def z166 : W := mkw 0xa227dc08b09fb84a 0x5113ee04584fdc25 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z167 : W := mkw 0xa3fb91903fef2488 0x51fdc8c81ff79244 0x097303807dce0000 0x84b981c03ee70000

def z168 : W := mkw 0xb9eff8215bbff10c 0x5cf7fc10addff886 0xeffffc01fffff80f 0xf7fffe00fffffc07

def z169 : W := mkw 0xb9effeebdfbfff5e 0x5cf7ff75efdfffaf 0xffffffffffffffff 0xffffffffffffffff

def z170 : W := mkw 0x75ffff7fe16000a0 0xbaffffbff0b00050 0x75fffffff1f000f1 0xbafffffff8f80078

def z171 : W := mkw 0x000000000a090000 0x0000000005048000 0x8a0000000e0fc000 0x450000000707e000

def z172 : W := mkw 0x31effc2be0000000 0x98f7fe15f0000000 0x61fffc01f0000001 0xb0fffe00f8000000

def z173 : W := mkw 0xe5decbd40f7996a0 0x72ef65ea07bccb50 0xddfce3fe0ff1c7f1 0xeefe71ff07f8e3f8

def z174 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xfffffc7e0ffffff1 0xfffffe3f07fffff8

def z175 : W := mkw 0xa027fc2b809df956 0x5013fe15c04efcab 0x2203fc01800ff80e 0x1101fe00c007fc07

def z176 : W := mkw 0xf1effa674bbdb000 0xf8f7fd33a5ded800 0xeffffc660ffff801 0xf7fffe3307fffc00

def z177 : W := mkw 0x4dd803d41f6b47ac 0x26ec01ea0fb5a3d6 0xdffc03fe0fffc7ff 0xeffe01ff07ffe3ff

def z178 : W := mkw 0x1000226140000000 0x08001130a0000000 0x100003e1f0000000 0x080001f0f8000000

def z179 : W := mkw 0x01c800000b200000 0x00e4000005900000 0x008c000002300000 0x0046000001180000

def z180 : W := mkw 0x206d580000000000 0x1036ac0000000000 0x407c1c0000000000 0x203e0e0000000000

def z181 : W := mkw 0x000000000010d956 0x0000000000086cab 0x860000000231fffe 0x430000000118ffff

def z182 : W := mkw 0xa1cec8000b399000 0x50e76400059cc800 0x008ce0000231c000 0x004670000118e000

def z183 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x19730399fdce04ce 0x8cb981ccfee70267

def z184 : W := mkw 0x1182824040000000 0x08c1412020000000 0x0103038070000000 0x808181c038000000

def z185 : W := mkw 0x21ffdd18a0000000 0x10ffee8c50000000 0x71ffff99f0000001 0xb8ffffccf8000000

def z186 : W := mkw 0xa3efd8801fffbcca 0x51f7ec400fffde65 0xeffffc000ffffccf 0xf7fffe0007fffe67

def z187 : W := mkw 0x71ffdb5460000000 0xb8ffedaa30000000 0x61ffff8070000001 0xb0ffffc038000000

def z188 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x0080e06000000000 0x0040703000000000

def z189 : W := mkw 0x73fb93d474c62488 0xb9fdc9ea3a631244 0x097303807dce0000 0x84b981c03ee70000

def z190 : W := mkw 0xe1ffdd1eabbdb000 0xf0ffee8f55ded800 0xeffffc1e0ffff801 0xf7fffe0f07fffc00

def z191 : W := mkw 0x080000801402470c 0x040000400a012386 0x000000000000070e 0x0000000000000387

def z192 : W := mkw 0x00046c2b80000000 0x00023615c0000000 0x708cfc7f80000001 0x38467e3fc0000000

def z193 : W := mkw 0x21efd80000109000 0x10f7ec0000084800 0xe7fffc000231f801 0xf3fffe000118fc00

def z194 : W := mkw 0x73ffff7ff086284a 0xb9ffffbff8431425 0x73fffffff00e380f 0xb9fffffff8071c07

def z195 : W := mkw 0x0000008014020408 0x000000400a010204 0x8a0000000c0e040e 0x4500000006070207

def z196 : W := mkw 0x1a3137f9f4c66fce 0x0d189bfcfa6337e7 0xff731ff9fdce3fcf 0xffb98ffcfee71fe7

def z197 : W := mkw 0x02311598b4420cca 0x01188acc5a210665 0x71731f99f00004cf 0xb8b98fccf8000267

def z198 : W := mkw 0x45c802440b200220 0x22e4012205900110 0x0000000000000000 0x0000000000000000

def z199 : W := mkw 0xe5fb93d40fed26a0 0x72fdc9ea07f69350 0x097303800dce0000 0x84b981c006e70000

def z200 : W := mkw 0x0004480000109000 0x0002240000084800 0x2200fc000001f800 0x11007e000000fc00

def z201 : W := mkw 0x47d803d41fe62eea 0x23ec01ea0ff31775 0xdffc03fe0ffe3fff 0xeffe01ff07ff1fff

def z202 : W := mkw 0xa1efd8000b399000 0x50f7ec00059cc800 0x61fffc000231c001 0xb0fffe000118e000

def z203 : W := mkw 0x445803d4056006a0 0x222c01ea02b00350 0x547c03fe01f007f0 0x2a3e01ff00f803f8

def z204 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0xbb030381fe0fc70f 0xdd8181c0ff07e387

def z205 : W := mkw 0x5c1023f5544247ac 0x2e0811faaa2123d6 0x100003fff00007fe 0x080001fff80003ff

def z206 : W := mkw 0x0010011000400080 0x0008008800200040 0x4470001801c000c0 0x2238000c00e00060

def z207 : W := mkw 0x002558000094b000 0x0012ac00004a5800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z208 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x73fffffff001f80f 0xb9fffffff800fc07

def z209 : W := mkw 0x040000800f6006a0 0x0200004007b00350 0x080000000dc00000 0x0400000006e00000

def z210 : W := mkw 0xe5ffdbd40ffdb6a0 0x72ffedea07fedb50 0xefffff800ffff801 0xf7ffffc007fffc00

def z211 : W := mkw 0x1d82a2e15f6b47ac 0x0ec15170afb5a3d6 0xbf83e3e1ffffc7ff 0xdfc1f1f0ffffe3ff

def z212 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x190303e1fc0e070e 0x8c8181f0fe070387

def z213 : W := mkw 0x00046c2b80109000 0x00023615c0084800 0xf68cfc7f8231f801 0x7b467e3fc118fc00

def z214 : W := mkw 0x73fb97dcf4c62cca 0xb9fdcbee7a631665 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z215 : W := mkw 0xa27d5d18a1f4b8c2 0x513eae8c50fa5c61 0x447c1c1801f038c0 0x223e0e0c00f81c60

def z216 : W := mkw 0x41f9175ca0000000 0x20fc8bae50000000 0x71ff1ffff0000001 0xb8ff8ffff8000000

def z217 : W := mkw 0x00311598a4400480 0x00188acc52200240 0xfd731f99fdc004c1 0xfeb98fccfee00260

def z218 : W := mkw 0x541027ffe44006a0 0xaa0813fff2200350 0x100003fff00007f0 0x080001fff80003f8

def z219 : W := mkw 0x0010019004400480 0x000800c802200240 0x097003800dc00000 0x84b801c006e00000

def z220 : W := mkw 0x0000000000000000 0x0000000000000000 0x440c001e003000f0 0x2206000f00180078

def z221 : W := mkw 0x0000040a80000852 0x0000020540000429 0x0000001e000000f0 0x0000000f00000078

def z222 : W := mkw 0x000004088010d956 0x0000020440086cab 0xf6001c198231ffff 0x7b000e0cc118ffff

def z223 : W := mkw 0x080000801e0b0608 0x040000400f058304 0x080000000c0e0000 0x0400000006070000

def z224 : W := mkw 0x00311598b4020408 0x00188acc5a010204 0xfb731f99fc0e040f 0xfdb98fccfe070207

def z225 : W := mkw 0x00046c2b80109852 0x00023615c0084c29 0x748cfc7f803038f1 0x3a467e3fc0181c78

def z226 : W := mkw 0x000020a11402450c 0x000010508a012286 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z227 : W := mkw 0x71ceee6fc010d956 0xb8e77737e0086cab 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z228 : W := mkw 0x523137fff4c62cca 0xa9189bfffa631665 0xff731ffffdce3ccf 0xffb98ffffee71e67

def z229 : W := mkw 0x080000000a094304 0x040000000504a182 0x000000000201c300 0x000000000100e180

def z230 : W := mkw 0xa1ceec2b8b39d956 0x50e77615c59cecab 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z231 : W := mkw 0x1186ee6bc010d956 0x08c37735e0086cab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z232 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x2b73fc000dcff800 0x95b9fe0006e7fc00

def z233 : W := mkw 0x73fffffff4c62cca 0xb9fffffffa631665 0xfffffffffdce3ccf 0xfffffffffee71e67

def z234 : W := mkw 0xf1ffff7febad2000 0xf8ffffbff5d69000 0x79fffffffdce0001 0xbcfffffffee70000

def z235 : W := mkw 0x7dffffffff6b47ac 0xbeffffffffb5a3d6 0xffffffffffffc7ff 0xffffffffffffe3ff

def z236 : W := mkw 0x3027fc2be010d956 0x9813fe15f0086cab 0xf68ffc7ff231ffff 0x7b47fe3ff918ffff

def z237 : W := mkw 0x71ffff7fe0109000 0xb8ffffbff0084800 0xf7fffffff231f801 0xfbfffffff918fc00

def z238 : W := mkw 0x50146f7fe010d956 0xa80a37bff0086cab 0xf68cfffff231ffff 0x7b467ffff918ffff

def z239 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xff8fe3fffe3fc7ff 0xffc7f1ffff1fe3ff

def z240 : W := mkw 0x02357dbbb4d6fdde 0x011abeddda6b7eef 0xff73ff99fdcffccf 0xffb9ffccfee7fe67

def z241 : W := mkw 0x02357d3ba0d4f9d6 0x011abe9dd06a7ceb 0xf6fcfc7f83f1ffff 0x7b7e7e3fc1f8ffff

def z242 : W := mkw 0xb9effa614bbdf304 0x5cf7fd30a5def982 0xeffffc600ffffb01 0xf7fffe3007fffd80

def z243 : W := mkw 0x21efd80000000000 0x10f7ec0000000000 0x61fffc0000000001 0xb0fffe0000000000

def z244 : W := mkw 0x0021100000842000 0x0010880000421000 0x44701c0001c03800 0x22380e0000e01c00

def z245 : W := mkw 0x000000000010d114 0x000000000008688a 0x000000000231c330 0x000000000118e198

def z246 : W := mkw 0x0000202100000000 0x0000101080000000 0x3080e06180000001 0x18407030c0000000

def z247 : W := mkw 0x0000000000000000 0x0000000000000000 0xc48c000002300001 0x6246000001180000

def z248 : W := mkw 0x0000202100004104 0x0000101080002082 0xf68ce07f8231c7ff 0x7b46703fc118e3ff

def z249 : W := mkw 0x71fbb77fe0000000 0xb8fddbbff0000000 0x117303fff0000000 0x88b981fff8000000

def z250 : W := mkw 0x79ffff7fea094304 0xbcffffbff504a182 0x71fffffff201c301 0xb8fffffff900e180

def z251 : W := mkw 0x707d7f7fe0000000 0xb83ebfbff0000000 0x507c1ffff0000000 0x283e0ffff8000000

def z252 : W := mkw 0x1806ec2bd01bd95e 0x0c037615e80decaf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z253 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xf600fc198001fccf 0x7b007e0cc000fe67

def z254 : W := mkw 0x5192a77fe0000000 0xa8c953bff0000000 0x3183e3fff0000001 0x98c1f1fff8000000

def z255 : W := mkw 0x55daa3f54f6006a0 0x2aed51faa7b00350 0xfdffe3fffff007f1 0xfefff1fffff803f8

def z256 : W := mkw 0x445801940f6006a0 0x222c00ca07b00350 0xcc7c001e0ff007f0 0x663e000f07f803f8

def z257 : W := mkw 0xf5ffffffeffdb6a0 0xfafffffff7fedb50 0xfffffffffffffff1 0xfffffffffffffff8

def z258 : W := mkw 0x19caa2e15f2b470c 0x0ce55170af95a386 0xffffe3e1ffffc70f 0xfffff1f0ffffe387

def z259 : W := mkw 0x1982a6ebde0b4f5e 0x0cc15375ef05a7af 0xbb83e3fffe0fc7ff 0xddc1f1ffff07e3ff

def z260 : W := mkw 0x0000000000000000 0x0000000000000000 0x1000007e000007f0 0x0800003f000003f8

def z261 : W := mkw 0x0180024000000000 0x00c0012000000000 0x118003e000000001 0x88c001f000000000

def z262 : W := mkw 0x39effae15e0b470c 0x1cf7fd70af05a386 0xfbffffe1fe0fc70f 0xfdfffff0ff07e387

def z263 : W := mkw 0x73fffffff4c62488 0xb9fffffffa631244 0x79fffffffdce0001 0xbcfffffffee70000

def z264 : W := mkw 0x018282c00e090600 0x00c1416007048300 0xbb83e3e00e0fc701 0xddc1f1f00707e380

def z265 : W := mkw 0xa1eff8210bbdf104 0x50f7fc1085def882 0xfffffc618fffff0f 0xfffffe30c7ffff87

def z266 : W := mkw 0xa1effc2b8bbdb000 0x50f7fe15c5ded800 0xfffffc7f8ffff801 0xfffffe3fc7fffc00

def z267 : W := mkw 0x45f913d40fe426a0 0x22fc89ea07f21350 0xffff1ffe0ffe3ff1 0xffff8fff07ff1ff8

def z268 : W := mkw 0x5dcaa2e55f2b472c 0x2ee55172af95a396 0xbb8fe3e7fe3fc73f 0xddc7f1f3ff1fe39f

def z269 : W := mkw 0x05c800800f6006a0 0x02e4004007b00350 0xcdfc00000ff007f1 0xe6fe000007f803f8

def z270 : W := mkw 0x000468230010d114 0x000234118008688a 0x0000e0000001c000 0x000070000000e000

def z271 : W := mkw 0x800448000bbdb000 0x4002240005ded800 0xee8cfc000ffff801 0x77467e0007fffc00

def z272 : W := mkw 0x01c8000000000000 0x00e4000000000000 0x41fc000000000001 0xa0fe000000000000

def z273 : W := mkw 0x6079111420000000 0xb03c888a10000000 0x0070000000000000 0x0038000000000000

def z274 : W := mkw 0x41d8035400000000 0x20ec01aa00000000 0x0170038000000000 0x80b801c000000000

def z275 : W := mkw 0xa006c80000199000 0x50036400000cc800 0x0000e0000001c000 0x000070000000e000

def z276 : W := mkw 0x75ffffffef6006a0 0xbafffffff7b00350 0xfdfffffffff007f1 0xfefffffffff803f8

def z277 : W := mkw 0x080000801e1bdf5e 0x040000400f0defaf 0x8e0000000e3ffffe 0x47000000071fffff

def z278 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x54701f99f1c03cce 0x2a380fccf8e01e67

def z279 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xbf030381fdce3ccf 0xdf8181c0fee71e67

def z280 : W := mkw 0x0000000000000000 0x0000000000000000 0x31030381f0000001 0x988181c0f8000000

def z281 : W := mkw 0xa27d5d98b5f6bcca 0x513eaecc5afb5e65 0xff7f1f99fdfe3ccf 0xffbf8fccfeff1e67

def z282 : W := mkw 0x000000000010d956 0x0000000000086cab 0x020000000001f80e 0x010000000000fc07

def z283 : W := mkw 0x00357d3ba0000000 0x001abe9dd0000000 0x71fffffff0000001 0xb8fffffff8000000

def z284 : W := mkw 0x1a33b5b9f4cf6dce 0x0d19dadcfa67b6e7 0xff73ff99fdcffccf 0xffb9ffccfee7fe67

def z285 : W := mkw 0xa237dd98b4dfbcca 0x511beecc5a6fde65 0xff73ff99fdcffccf 0xffb9ffccfee7fe67

def z286 : W := mkw 0xb9ceea614b39d304 0x5ce77530a59ce982 0x008ce0600231c300 0x004670300118e180

def z287 : W := mkw 0x0231119034c62cca 0x011888c81a631665 0x8f7303807dce3cce 0xc7b981c03ee71e67

def z288 : W := mkw 0x023135bbb4c66dde 0x01189addda6336ef 0xff731ffffdce3fff 0xffb98ffffee71fff

def z289 : W := mkw 0x0021100000842000 0x0010880000421000 0x22031c00000e3800 0x11018e0000071c00

def z290 : W := mkw 0xa1eb90000bad2000 0x50f5c80005d69000 0xabf3e0000fcfc001 0xd5f9f00007e7e000

def z291 : W := mkw 0x3037fd3be0000000 0x981bfe9df0000000 0x7173ff99f0000001 0xb8b9ffccf8000000

def z292 : W := mkw 0x47f913d43fe626a8 0x23fc89ea1ff31354 0xddff03fe7ffe07f1 0xeeff81ff3fff03f8

def z293 : W := mkw 0xa06d58000bbdb000 0x5036ac0005ded800 0xce7c1c000ffff800 0x673e0e0007fffc00

def z294 : W := mkw 0x1b82a2e15ecf6fce 0x0dc15170af67b7e7 0xbf83e3e1ffcfffcf 0xdfc1f1f0ffe7ffe7

def z295 : W := mkw 0x441027ff84404ff6 0x220813ffc22027fb 0x100003ff800007fe 0x080001ffc00003ff

def z296 : W := mkw 0xa1cec8000b399000 0x50e76400059cc800 0xab8fe0000e3fc001 0xd5c7f000071fe000

def z297 : W := mkw 0x5dda83d45f6b06a8 0x2eed41ea2fb58354 0xddff03fe7ffe07f1 0xeeff81ff3fff03f8

def z298 : W := mkw 0x00311518a0842000 0x00188a8c50421000 0xff731f99fdce3801 0xffb98fccfee71c00

def z299 : W := mkw 0x21effc2b80000000 0x10f7fe15c0000000 0x71fffc7f80000001 0xb8fffe3fc0000000

def z300 : W := mkw 0x45dc4bd40f7096a0 0x22ee25ea07b84b50 0xfffcfffe0ff1fff1 0xfffe7fff07f8fff8

def z301 : W := mkw 0x61fd5f5ea0000000 0xb0feafaf50000000 0x51fc1ffe00000001 0xa8fe0fff00000000

def z302 : W := mkw 0x4010051ea0000000 0xa008028f50000000 0x0000001e00000000 0x0000000f00000000

def z303 : W := mkw 0x0200008014d6fdde 0x010000400a6b7eef 0x8e0000000ffffffe 0x4700000007ffffff

def z304 : W := mkw 0xa1ffdd18abbdb000 0x50ffee8c55ded800 0xffffff99fffff801 0xffffffccfffffc00

def z305 : W := mkw 0x71ffff7feb200000 0xb8ffffbff5900000 0xfdfffffffff00001 0xfefffffffff80000

def z306 : W := mkw 0x00044c0a80000000 0x0002260540000000 0x400c1c1e00000000 0x20060e0f00000000

def z307 : W := mkw 0xa3fb9598bfef2cca 0x51fdcacc5ff79665 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z308 : W := mkw 0x75ffff7feb200220 0xbaffffbff5900110 0x71fffffff2300331 0xb8fffffff9180198

def z309 : W := mkw 0xa0239000008d2000 0x5011c80000469000 0x00030000000e0000 0x0001800000070000

def z310 : W := mkw 0x441003d4044006a0 0x220801ea02200350 0x0000038000000000 0x000001c000000000

def z311 : W := mkw 0x08000000100b410c 0x040000000805a086 0x02000000000fc00e 0x010000000007e007

def z312 : W := mkw 0x51d8277fe0000000 0xa8ec13bff0000000 0x51fc03fff0000001 0xa8fe01fff8000000

def z313 : W := mkw 0x441003d4044006a0 0x220801ea02200350 0xdd7003fe0dc007f1 0xeeb801ff06e003f8

def z314 : W := mkw 0x0210019014c62cca 0x010800c80a631665 0xdf7003980dce3ccf 0xefb801cc06e71e67

def z315 : W := mkw 0x0231119034c62488 0x011888c81a631244 0xbb730381fdce040f 0xddb981c0fee70207

def z316 : W := mkw 0x45dc6bf70f70d7b4 0x22ee35fb87b86bda 0xddfce3fe0ff1c7f1 0xeefe71ff07f8e3f8

def z317 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x8d7003800ff007f0 0xc6b801c007f803f8

def z318 : W := mkw 0xa1efd80001b4b000 0x50f7ec0000da5800 0x65fffc0001f03801 0xb2fffe0000f81c00

def z319 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x09fc03e60ff00330 0x84fe01f307f80198

def z320 : W := mkw 0xa1eb90000bad2000 0x50f5c80005d69000 0xef731c000dce3801 0xf7b98e0006e71c00

def z321 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x32031f99f00e3cce 0x19018fccf8071e67

def z322 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0x998303e07e0e0701 0xccc181f03f070380

def z323 : W := mkw 0x45cc6e6f8b30db76 0x22e63737c5986dbb 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z324 : W := mkw 0x0000040880000842 0x0000020440000421 0x10000019800004ce 0x0800000cc0000267

def z325 : W := mkw 0x00046c2b80004104 0x00023615c0002082 0xf28cfc7f8201c70f 0x79467e3fc100e387

def z326 : W := mkw 0x0000242b80004956 0x00001215c00024ab 0xf6001c7f80003fff 0x7b000e3fc0001fff

def z327 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x09ffe0000fffc000 0x84fff00007ffe000

def z328 : W := mkw 0x1182a2614a090000 0x08c15130a5048000 0xbb83e3e1fe0fc001 0xddc1f1f0ff07e000

def z329 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x2173ff81f0000000 0x90b9ffc0f8000000

def z330 : W := mkw 0x21efd8000a090000 0x10f7ec0005048000 0xebfffc000e0fc001 0xf5fffe000707e000

def z331 : W := mkw 0x0021108014862408 0x001088400a431204 0xff731f81fdce3c0f 0xffb98fc0fee71e07

def z332 : W := mkw 0x23ffdd98b4c62cca 0x11ffeecc5a631665 0xffffff99fdce3ccf 0xffffffccfee71e67

def z333 : W := mkw 0x00046c2b80004956 0x00023615c00024ab 0x708cfc7f800007ff 0x38467e3fc00003ff

def z334 : W := mkw 0x31a7fe6be0000000 0x98d3ff35f0000000 0x3183ffe1f0000001 0x98c1fff0f8000000

def z335 : W := mkw 0x00046c2b80000000 0x00023615c0000000 0x2000fc0180000000 0x10007e00c0000000

def z336 : W := mkw 0x0000040880000842 0x0000020440000421 0x44001c18000038c0 0x22000e0c00001c60

def z337 : W := mkw 0x0000242b80004956 0x00001215c00024ab 0xb280e07f8201c7ff 0x5940703fc100e3ff

def z338 : W := mkw 0x08046cab9e1bdf5e 0x04023655cf0defaf 0xfe8cfc7f8e3fffff 0x7f467e3fc71fffff

def z339 : W := mkw 0x0000202300004114 0x000010118000208a 0x0000006600000330 0x0000003300000198

def z340 : W := mkw 0x802110000bbdb000 0x4010880005ded800 0xef731c000ffff801 0xf7b98e0007fffc00

def z341 : W := mkw 0x45da83d40f6906a0 0x22ed41ea07b48350 0xffffe3fe0fffc7f1 0xfffff1ff07ffe3f8

def z342 : W := mkw 0x880000801fbff70c 0x440000400fdffb86 0x8e0000000fffff0e 0x4700000007ffff87

def z343 : W := mkw 0x1bb3b3f17ecf678c 0x0dd9d9f8bf67b3c6 0xbbf3e3e1ffcfc70f 0xddf9f1f0ffe7e387

def z344 : W := mkw 0x21cec80000000000 0x10e7640000000000 0x008ce00000000000 0x0046700000000000

def z345 : W := mkw 0x0000040880000842 0x0000020440000421 0x22001c018000380e 0x11000e00c0001c07

def z346 : W := mkw 0x0000008004000400 0x0000004002000200 0x990003800c000401 0xcc8001c006000200

def z347 : W := mkw 0x040000000b200220 0x0200000005900110 0x0000000002300330 0x0000000001180198

def z348 : W := mkw 0x1000242be0000000 0x88001215f0000000 0x00000001f0000000 0x00000000f8000000

def z349 : W := mkw 0x3227fc2bf086284a 0x9913fe15f8431425 0x2203fc01f00e380e 0x1101fe00f8071c07

def z350 : W := mkw 0x18046eebd412df5e 0x0c023775ea096faf 0xf68cfffff231ffff 0x7b467ffff918ffff

def z351 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x4d7f1c000dfe3800 0xa6bf8e0006ff1c00

def z352 : W := mkw 0x45c802c40f6006a0 0x22e4016207b00350 0x8c8c00660ff007f0 0x4646003307f803f8

def z353 : W := mkw 0x00044c0a80109852 0x0002260540084c29 0xd48c1c7e02303ff1 0x6a460e3f01181ff8

def z354 : W := mkw 0xb027fc2be09db000 0xd813fe15f04ed800 0x2203fc01f00ff800 0x1101fe00f807fc00

def z355 : W := mkw 0x71ffff7fe0004104 0xb8ffffbff0002082 0xf3fffffff201c70f 0xf9fffffff900e387

def z356 : W := mkw 0x0000008014020408 0x000000400a010204 0x10000381f000040e 0x080001c0f8000207

def z357 : W := mkw 0x1802a2e1540b470c 0x0c015170aa05a386 0x3203e3e1f00fc70e 0x1901f1f0f807e387

def z358 : W := mkw 0x0000000000000842 0x0000000000000421 0x8600000000003cce 0x4300000000001e67

def z359 : W := mkw 0x43f917dcb4c62cca 0x21fc8bee5a631665 0xffff1ffffdce3ccf 0xffff8ffffee71e67

def z360 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0xab83e0600e0fc301 0xd5c1f0300707e180

def z361 : W := mkw 0xc5d803d40ffdb6a0 0x62ec01ea07fedb50 0xdffc03fe0ffffff1 0xeffe01ff07fffff8

def z362 : W := mkw 0x1802a0a1540b450c 0x0c015050aa05a286 0xbb03e381fc0fc40f 0xdd81f1c0fe07e207

def z363 : W := mkw 0x607d7d3fa0000000 0xb03ebe9fd0000000 0x70fcfc7f80000001 0x387e7e3fc0000000

def z364 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x2b03e381fc0fc00e 0x9581f1c0fe07e007

def z365 : W := mkw 0x0231119034c62488 0x011888c81a631244 0xdd7303987dce04c1 0xeeb981cc3ee70260

def z366 : W := mkw 0x0000008004400480 0x0000004002200240 0x8c0000000dc004c0 0x4600000006e00260

def z367 : W := mkw 0x0000000000000000 0x0000000000000000 0x9080006002000701 0x4840003001000380

def z368 : W := mkw 0x647d5d1ea16000a0 0xb23eae8f50b00050 0x447c1c1e01f000f0 0x223e0e0f00f80078

def z369 : W := mkw 0x71effe6fe0000000 0xb8f7ff37f0000000 0x208ffc67f0000000 0x1047fe33f8000000

def z370 : W := mkw 0x41c8024400000000 0x20e4012200000000 0x008c006600000000 0x0046003300000000

def z371 : W := mkw 0x19b3b7f9fe0b470c 0x0cd9dbfcff05a386 0xfbf3fff9fe0fc70f 0xfdf9fffcff07e387

def z372 : W := mkw 0x000002c004000600 0x0000016002000300 0x100003e000000700 0x080001f000000380

def z373 : W := mkw 0x0000040880000000 0x0000020440000000 0x70001c1980000001 0x38000e0cc0000000

def z374 : W := mkw 0x01cc48000b309000 0x00e6240005984800 0xeffcfc000ff1f801 0xf7fe7e0007f8fc00

def z375 : W := mkw 0x02257c2bb096f95e 0x0112be15d84b7caf 0xf68ffc7ff23fffff 0x7b47fe3ff91fffff

def z376 : W := mkw 0x0000000000000000 0x0000000000000000 0x84000000023007f0 0x42000000011803f8

def z377 : W := mkw 0x0000000000004956 0x00000000000024ab 0x00000000000007fe 0x00000000000003ff

def z378 : W := mkw 0x627d5d1ea0c428c2 0xb13eae8f50621461 0x447c1c1e01c038c0 0x223e0e0f00e01c60

def z379 : W := mkw 0x45d80354016000a0 0x22ec01aa00b00050 0x55fc03fe01f000f1 0xaafe01ff00f80078

def z380 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0x3183e3e1f201c301 0x98c1f1f0f900e180

def z381 : W := mkw 0x11b3b779e0000000 0x08d9dbbcf0000000 0x71f3fff9f0000001 0xb8f9fffcf8000000

def z382 : W := mkw 0x5ddaa3f54f6947a4 0x2eed51faa7b4a3d2 0xddfce3fe0ff1c7f1 0xeefe71ff07f8e3f8

def z383 : W := mkw 0x198282404a090200 0x0cc1412025048100 0x0000000000000000 0x0000000000000000

def z384 : W := mkw 0xb827f821509ff10c 0x5c13fc10a84ff886 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z385 : W := mkw 0x79fffffff402470c 0xbcfffffffa012386 0x71fffffff000070f 0xb8fffffff8000387

def z386 : W := mkw 0x45c802440b200220 0x22e4012205900110 0xd48c007e023007f1 0x6a46003f011803f8

def z387 : W := mkw 0x73fffffff4420cca 0xb9fffffffa210665 0x71fffffff00004cf 0xb8fffffff8000267

def z388 : W := mkw 0x441003d4044006a0 0x220801ea02200350 0xd48c03fe023007f1 0x6a4601ff011803f8

def z389 : W := mkw 0x607d7d3fa010d956 0xb03ebe9fd0086cab 0xf6fcfc7f8231ffff 0x7b7e7e3fc118ffff

def z390 : W := mkw 0x0000242b80004956 0x00001215c00024ab 0x000000018000000e 0x00000000c0000007

def z391 : W := mkw 0x1992a3f15e4b478c 0x0cc951f8af25a3c6 0xfff3e3f9ffcfc7cf 0xfff9f1fcffe7e3e7

def z392 : W := mkw 0x79ffff7ff00b410c 0xbcffffbff805a086 0x73fffffff00fc00f 0xb9fffffff807e007

def z393 : W := mkw 0xa027d800009db000 0x5013ec00004ed800 0xef73fc000dcff801 0xf7b9fe0006e7fc00

def z394 : W := mkw 0x1982a0215a0b410c 0x0cc15010ad05a086 0xab83e001fe0fc00f 0xd5c1f000ff07e007

def z395 : W := mkw 0x1802a021500b410c 0x0c015010a805a086 0xb283e061f20fc70f 0x5941f030f907e387

def z396 : W := mkw 0x44146fff8450dff6 0x220a37ffc2286ffb 0xf68cffff8231ffff 0x7b467fffc118ffff

def z397 : W := mkw 0x80000000009db000 0x40000000004ed800 0x02000000000ff800 0x010000000007fc00

def z398 : W := mkw 0x0000242b80000000 0x00001215c0000000 0x1000007f80000000 0x0800003fc0000000

def z399 : W := mkw 0x73fffffff4d6fdde 0xb9fffffffa6b7eef 0xffffffffffffffff 0xffffffffffffffff

def z400 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x540c1c7f80303ffe 0x2a060e3fc0181fff

def z401 : W := mkw 0xb9eb92c05faf2608 0x5cf5c9602fd79304 0x097303807dce0000 0x84b981c03ee70000

def z402 : W := mkw 0x71fbb37560000000 0xb8fdd9bab0000000 0x31f3e3e1f0000001 0x98f9f1f0f8000000

def z403 : W := mkw 0x461007dcb4420eea 0x230803ee5a210775 0x100003fff00007fe 0x080001fff80003ff

def z404 : W := mkw 0x4679151ca1e428e2 0x233c8a8e50f21471 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z405 : W := mkw 0xa02558000094b000 0x5012ac00004a5800 0x00001c0000003800 0x00000e0000001c00

def z406 : W := mkw 0x31effa6140000000 0x18f7fd30a0000000 0x71ffffe1f0000001 0xb8fffff0f8000000

def z407 : W := mkw 0x45d803d4044006a0 0x22ec01ea02200350 0x51fc03fe000007f1 0xa8fe01ff000003f8

def z408 : W := mkw 0x0000242b8010d956 0x00001215c0086cab 0x9600007f8231fffe 0x4b00003fc118ffff

def z409 : W := mkw 0xb9efdac05fbfb608 0x5cf7ed602fdfdb04 0xefffff807ffff801 0xf7ffffc03ffffc00

def z410 : W := mkw 0x41d8035400000000 0x20ec01aa00000000 0xd5fc03fe023007f1 0xeafe01ff011803f8

def z411 : W := mkw 0xa027fc2b809df956 0x5013fe15c04efcab 0xf68ffc7f823fffff 0x7b47fe3fc11fffff

def z412 : W := mkw 0x02257c2bb096f95e 0x0112be15d84b7caf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z413 : W := mkw 0xa06d580001b4b000 0x5036ac0000da5800 0xe6fcfc0003f1f801 0x737e7e0001f8fc00

def z414 : W := mkw 0x4058011400000000 0x202c008a00000000 0x407c001e00000000 0x203e000f00000000

def z415 : W := mkw 0x41d803d40e000600 0x20ec01ea07000300 0xd9fc03fe0e000701 0xecfe01ff07000380

def z416 : W := mkw 0x0000000000004104 0x0000000000002082 0x820000000201c70e 0x410000000100e387

def z417 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x108ce07f8231c7fe 0x0846703fc118e3ff

def z418 : W := mkw 0x0000202100004104 0x0000101080002082 0x100000618000070e 0x08000030c0000387

def z419 : W := mkw 0x47f913d43fe626a8 0x23fc89ea1ff31354 0x097303807dce0000 0x84b981c03ee70000

def z420 : W := mkw 0x041001900f6006a0 0x020800c807b00350 0xdd7003980ff007f1 0xeeb801cc07f803f8

def z421 : W := mkw 0x71deeb7740000000 0xb8ef75bba0000000 0x51fce3fe00000001 0xa8fe71ff00000000

def z422 : W := mkw 0x41dc6f7f8010d956 0x20ee37bfc0086cab 0xf7fcffff8231ffff 0xfbfe7fffc118ffff

def z423 : W := mkw 0x61ffdb5400000000 0x30ffedaa00000000 0x71fffffe00000001 0xb8ffffff00000000

def z424 : W := mkw 0x02146dbbb452ddde 0x010a36ddda296eef 0xf68cfffff231ffff 0x7b467ffff918ffff

def z425 : W := mkw 0x018000000a000000 0x00c0000005000000 0x898000000e000001 0xc4c0000007000000

def z426 : W := mkw 0x180020215002410c 0x0c001010a8012086 0x00000001f000000e 0x00000000f8000007

def z427 : W := mkw 0x0000242980004946 0x00001214c00024a3 0xf680fc798201ffcf 0x7b407e3cc100ffe7

def z428 : W := mkw 0x604c480600000000 0xb026240300000000 0x000c000600000000 0x0006000300000000

def z429 : W := mkw 0x00044c0a80109852 0x0002260540084c29 0xf60c1c1f80303cff 0x7b060e0fc0181e7f

def z430 : W := mkw 0x51daa37540000000 0x28ed51baa0000000 0x71ffe3fff0000001 0xb8fff1fff8000000

def z431 : W := mkw 0xa1efd8801fbfb408 0x50f7ec400fdfda04 0xffffff81fffffc0f 0xffffffc0fffffe07

def z432 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xdd7003980dc004c1 0xeeb801cc06e00260

def z433 : W := mkw 0x71ffff7fea090000 0xb8ffffbff5048000 0xfbfffffffe0fc001 0xfdffffffff07e000

def z434 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x59fc03fe0dc00001 0xacfe01ff06e00000

def z435 : W := mkw 0xa1ffd9900ffdb480 0x50ffecc807feda40 0xffffff980ffffcc1 0xffffffcc07fffe60

def z436 : W := mkw 0xa027d8000bbdb000 0x5013ec0005ded800 0xae03fc000ffff800 0x5701fe0007fffc00

def z437 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x228cfc678231fb3e 0x11467e33c118fd9f

def z438 : W := mkw 0x01a390000a8d2000 0x00d1c80005469000 0xeff3fc000fcff801 0xf7f9fe0007e7fc00

def z439 : W := mkw 0x1982a2e15402470c 0x0cc15170aa012386 0x3183e3e1f000070f 0x98c1f1f0f8000387

def z440 : W := mkw 0xa1cec8000b399000 0x50e76400059cc800 0xcdfce0000ff1c001 0xe6fe700007f8e000

def z441 : W := mkw 0x0010019004400480 0x000800c802200240 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z442 : W := mkw 0x71ffff7fe0004956 0xb8ffffbff00024ab 0x71fffffff00007ff 0xb8fffffff80003ff

def z443 : W := mkw 0x0000000000000000 0x0000000000000000 0xb20000018000040f 0x59000000c0000207

def z444 : W := mkw 0x5ddaa3f55f6b47ac 0x2eed51faafb5a3d6 0xbbf3e3e1ffcfc70f 0xddf9f1f0ffe7e387

def z445 : W := mkw 0xf3ffffffffffbcca 0xf9ffffffffffde65 0xfffffffffffffccf 0xfffffffffffffe67

def z446 : W := mkw 0x0000202100004104 0x0000101080002082 0x0080e0600201c300 0x004070300100e180

def z447 : W := mkw 0x0004480200109010 0x0002240100084808 0x000c000600300030 0x0006000300180018

def z448 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0xbb030381fc0e040f 0xdd8181c0fe070207

def z449 : W := mkw 0x02355d98b4d6bcca 0x011aaecc5a6b5e65 0xffffff99fffffccf 0xffffffccfffffe67

def z450 : W := mkw 0x02311518b0c628ca 0x01188a8c58631465 0x66731c19f1ce38ce 0x33398e0cf8e71c67

def z451 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0xab83e3807e0fc001 0xd5c1f1c03f07e000

def z452 : W := mkw 0x1002a02140000000 0x08015010a0000000 0x2003e001f0000000 0x1001f000f8000000

def z453 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x228ffc00023ff800 0x1147fe00011ffc00

def z454 : W := mkw 0x71deef7fe0000000 0xb8ef77bff0000000 0x108ce3fff0000000 0x084671fff8000000

def z455 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xffff1ffffffe3fff 0xffff8fffffff1fff

def z456 : W := mkw 0x607d5d1ea0109852 0xb03eae8f50084c29 0x447c1c1e003038f0 0x223e0e0f00181c78

def z457 : W := mkw 0x5010277fe0004956 0xa80813bff00024ab 0x100003fff00007fe 0x080001fff80003ff

def z458 : W := mkw 0x71ceea6740000000 0xb8e77533a0000000 0x318fe3e7f0000001 0x98c7f1f3f8000000

def z459 : W := mkw 0x0186ec2b8a19d956 0x00c37615c50cecab 0xff8ffc7f8e3fffff 0xffc7fe3fc71fffff

def z460 : W := mkw 0x01c802c00f200600 0x00e4016007900300 0xddfc03e00ff00701 0xeefe01f007f80380

def z461 : W := mkw 0x00044c0a80109852 0x0002260540084c29 0xe68cfc1e0231f8f1 0x73467e0f0118fc78

def z462 : W := mkw 0x59daa3f55e0b470c 0x2ced51faaf05a386 0xfbffe3fffe0fc70f 0xfdfff1ffff07e387

def z463 : W := mkw 0x02311518b086284a 0x01188a8c58431425 0x73731f99f00e380f 0xb9b98fccf8071c07

def z464 : W := mkw 0x47fd7fffbff6fffe 0x23febfffdffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z465 : W := mkw 0x800000000bad2000 0x4000000005d69000 0x080000000dce0000 0x0400000006e70000

def z466 : W := mkw 0x4010035400000000 0x200801aa00000000 0x100003fe00000000 0x080001ff00000000

def z467 : W := mkw 0x71fb975ce0000000 0xb8fdcbae70000000 0x71731f99f0000001 0xb8b98fccf8000000

def z468 : W := mkw 0x1bb397d8fecf2eca 0x0dd9cbec7f679765 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z469 : W := mkw 0x000000800e000600 0x0000004007000300 0x880000000e000700 0x4400000007000380

def z470 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf5fffffff23007f1 0xfafffffff91803f8

def z471 : W := mkw 0x0200000000c428c2 0x0100000000621461 0x0400000001c038c0 0x0200000000e01c60

def z472 : W := mkw 0x445c4d1e817098f2 0x222e268f40b84c79 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z473 : W := mkw 0x040000800f6006a0 0x0200004007b00350 0xdc8c007e0ff007f1 0x6e46003f07f803f8

def z474 : W := mkw 0x0000000000000000 0x0000000000000000 0xa280e0000201c001 0x514070000100e000

def z475 : W := mkw 0xa1eb90000bad2000 0x50f5c80005d69000 0xcdff00000ffe0001 0xe6ff800007ff0000

def z476 : W := mkw 0x1800226140004304 0x0c001130a0002182 0x0000006000000300 0x0000003000000180

def z477 : W := mkw 0x00046c2b8010d114 0x00023615c008688a 0x708cfc7f8231c331 0x38467e3fc118e198

def z478 : W := mkw 0x3027fc2be0000000 0x9813fe15f0000000 0x708ffc7ff0000001 0x3847fe3ff8000000

def z479 : W := mkw 0xb9a7fae15e9ff70c 0x5cd3fd70af4ffb86 0xbb83ffe1fe0fff0f 0xddc1fff0ff07ff87

def z480 : W := mkw 0x04000000016000a0 0x0200000000b00050 0x0400000001f000f0 0x0200000000f80078

def z481 : W := mkw 0x0c0000801f6b47ac 0x060000400fb5a3d6 0x8e0000000fffc7fe 0x4700000007ffe3ff

def z482 : W := mkw 0x45dc6fff8f6006a0 0x22ee37ffc7b00350 0xfdfcffff8ff007f1 0xfefe7fffc7f803f8

def z483 : W := mkw 0x00044c0a8010d956 0x0002260540086cab 0xc60c1c1e0231fffe 0x63060e0f0118ffff

def z484 : W := mkw 0x00211408a0000000 0x00108a0450000000 0x20031c01f0000000 0x10018e00f8000000

def z485 : W := mkw 0x180002c054020608 0x0c0001602a010304 0x0000038070000000 0x000001c038000000

def z486 : W := mkw 0x4448000401200020 0x2224000200900010 0x000c000600300030 0x0006000300180018

def z487 : W := mkw 0x45c802c40f200620 0x22e4016207900310 0x998c03e60e300731 0xccc601f307180398

def z488 : W := mkw 0x4679159cb5e62cea 0x233c8ace5af31675 0xff7f1f9ffdfe3cff 0xffbf8fcffeff1e7f

def z489 : W := mkw 0x21efd8000b200000 0x10f7ec0005900000 0xedfffc000ff00001 0xf6fffe0007f80000

def z490 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x51ff03fe70000001 0xa8ff81ff38000000

def z491 : W := mkw 0x018002c01e020608 0x00c001600f010304 0xbb8303e1fe0e070f 0xddc181f0ff070387

def z492 : W := mkw 0xa1efdac00fbdb600 0x50f7ed6007dedb00 0xffffffe00fffff01 0xfffffff007ffff80

def z493 : W := mkw 0xb1effc2bebbdb000 0xd8f7fe15f5ded800 0xeffffc01fffff801 0xf7fffe00fffffc00

def z494 : W := mkw 0x71ceea674010d114 0xb8e77533a008688a 0x008ce0660231c330 0x004670330118e198

def z495 : W := mkw 0x79fffffffe0b0608 0xbcffffffff058304 0x79fffffffc0e0001 0xbcfffffffe070000

def z496 : W := mkw 0xe5fb93d40fed26a0 0x72fdc9ea07f69350 0xddff03fe0ffe07f1 0xeeff81ff07ff03f8

def z497 : W := mkw 0x820000801fffbcca 0x410000400fffde65 0x8e0000000ffffcce 0x4700000007fffe67

def z498 : W := mkw 0x19a3b2e15e8f670c 0x0cd1d970af47b386 0xfff3ffe1ffcfff0f 0xfff9fff0ffe7ff87

def z499 : W := mkw 0xa5efd8800ffdb6a0 0x52f7ec4007fedb50 0xeffffc000ffffff1 0xf7fffe0007fffff8

def z500 : W := mkw 0x9982a2e15fbff70c 0x4cc15170afdffb86 0xbf83e3e1ffffff0f 0xdfc1f1f0ffffff87

def z501 : W := mkw 0x0231111020c42080 0x0118888810621040 0x0070000001c00000 0x0038000000e00000

def z502 : W := mkw 0x020000001086284a 0x0100000008431425 0x02000000000e380e 0x0100000000071c07

def z503 : W := mkw 0x1182a2e154020408 0x08c15170aa010204 0xbb83e3e1fc0e040f 0xddc1f1f0fe070207

def z504 : W := mkw 0x02100598b4420cca 0x010802cc5a210665 0xdd700399fdc004cf 0xeeb801ccfee00267

def z505 : W := mkw 0x1986eae15e1bd70c 0x0cc37570af0deb86 0xff8fffe1fe3fff0f 0xffc7fff0ff1fff87

def z506 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x1080e3e1f201c70e 0x084071f0f900e387

def z507 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x728cfc7f8001f80f 0x39467e3fc000fc07

def z508 : W := mkw 0x000468230010d956 0x0002341180086cab 0x868ce0660231fffe 0x434670330118ffff

def z509 : W := mkw 0x02311598a4c42cc2 0x01188acc52621661 0xdd701f980dc03cc1 0xeeb80fcc06e01e60

def z510 : W := mkw 0x0000000000000000 0x0000000000000000 0xcd7000000dc00001 0xe6b8000006e00000

def z511 : W := mkw 0x5dda83d45f6b06a8 0x2eed41ea2fb58354 0x097303807dce0000 0x84b981c03ee70000

def z512 : W := mkw 0x75fb93d46f6006a0 0xbafdc9ea37b00350 0x097303807dc00000 0x84b981c03ee00000

def z513 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x40701c1800000000 0x20380e0c00000000

def z514 : W := mkw 0x45dc4fde8f709ef2 0x22ee27ef47b84f79 0xddfc1ffe0ff03ff1 0xeefe0fff07f81ff8

def z515 : W := mkw 0x198282c05e0b470c 0x0cc141602f05a386 0x8b0303807e0fc70e 0xc58181c03f07e387

def z516 : W := mkw 0x019003d00e400680 0x00c801e807200340 0xddf003f80fc007c1 0xeef801fc07e003e0

def z517 : W := mkw 0x018002c00e000600 0x00c0016007000300 0xdd8c03fe0e3007f1 0xeec601ff071803f8

def z518 : W := mkw 0x5dcaa2654b294324 0x2ee55132a594a192 0x008ce0660231c330 0x004670330118e198

def z519 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x448cfc7e0231fbf0 0x22467e3f0118fdf8

def z520 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x4d731f987dce38c0 0xa6b98fcc3ee71c60

def z521 : W := mkw 0x1986eeebde1bdf5e 0x0cc37775ef0defaf 0xbb83ffe1fe0fff0f 0xddc1fff0ff07ff87

def z522 : W := mkw 0xa06d5c0a81b4b852 0x5036ae0540da5c29 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z523 : W := mkw 0xa069100001a42000 0x5034880000d21000 0x0070000001c00000 0x0038000000e00000

def z524 : W := mkw 0xe7ffdfdcbfffbeea 0x73ffefee5fffdf75 0xffffffffffffffff 0xffffffffffffffff

def z525 : W := mkw 0x79fb93d47e0b0608 0xbcfdc9ea3f058304 0x097303807c0e0000 0x84b981c03e070000

def z526 : W := mkw 0x0000000000000000 0x0000000000000000 0xd4000018000004c1 0x6a00000c00000260

def z527 : W := mkw 0x521027fff4420cca 0xa90813fffa210665 0x100003fff00004ce 0x080001fff8000267

def z528 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0xf6701c1981c03ccf 0x7b380e0cc0e01e67

def z529 : W := mkw 0xa04c480001309000 0x5026240000984800 0x000c000000300000 0x0006000000180000

def z530 : W := mkw 0x41d803540b200000 0x20ec01aa05900000 0xddfc03fe0ff00001 0xeefe01ff07f80000

def z531 : W := mkw 0x040000800f70dff6 0x0200004007b86ffb 0x8e0000000ff1fffe 0x4700000007f8ffff

def z532 : W := mkw 0x01846eeb8e10df56 0x00c23775c7086fab 0xff8cffff8e31ffff 0xffc67fffc718ffff

def z533 : W := mkw 0x5dd823f55f6247ac 0x2eec11faafb123d6 0xddfc03fffff007ff 0xeefe01fffff803ff

def z534 : W := mkw 0x0221100030862008 0x0110880018431004 0x00030000700e0000 0x0001800038070000

def z535 : W := mkw 0x1a1027f9f4424fce 0x0d0813fcfa2127e7 0x100003f9f00007ce 0x080001fcf80003e7

def z536 : W := mkw 0x627d5d9eb4c62cca 0xb13eaecf5a631665 0xff7f1f9ffdce3ccf 0xffbf8fcffee71e67

def z537 : W := mkw 0x180022e15402470c 0x0c001170aa012386 0xbb0303e1fc0e070f 0xdd8181f0fe070387

def z538 : W := mkw 0x65fd5fdeaf6006a0 0xb2feafef57b00350 0xddfc1ffe0ff007f1 0xeefe0fff07f803f8

def z539 : W := mkw 0x02311598b4c62488 0x01188acc5a631244 0x79731f99fdce0001 0xbcb98fccfee70000

def z540 : W := mkw 0x02100598b4420cca 0x010802cc5a210665 0xbb030399fc0e04cf 0xdd8181ccfe070267

def z541 : W := mkw 0x75deebf74f6006a0 0xbaef75fba7b00350 0xddfce3fe0ff007f1 0xeefe71ff07f803f8

def z542 : W := mkw 0x0000000000000000 0x0000000000000000 0xe6001c0000003801 0x73000e0000001c00

def z543 : W := mkw 0x00044c0880109842 0x0002260440084c21 0xf68cfc198231fccf 0x7b467e0cc118fe67

def z544 : W := mkw 0x5ddeefffdf7bdffe 0x2eef77ffefbdefff 0xffffffffffffffff 0xffffffffffffffff

def z545 : W := mkw 0xa3efdc08bbbfb84a 0x51f7ee045ddfdc25 0xeffffc01fffff80f 0xf7fffe00fffffc07

def z546 : W := mkw 0x0004480000000000 0x0002240000000000 0x608cfc0000000001 0x30467e0000000000

def z547 : W := mkw 0x000468230010d114 0x000234118008688a 0xb28ce0678231c73f 0x59467033c118e39f

def z548 : W := mkw 0x45c802440b200220 0x22e4012205900110 0xcdfc00660ff00331 0xe6fe003307f80198

def z549 : W := mkw 0x03b117d8bec62eca 0x01d88bec5f631765 0xfff31ff9ffce3fcf 0xfff98ffcffe71fe7

def z550 : W := mkw 0x000000000b200000 0x0000000005900000 0x8c0000000ff00000 0x4600000007f80000

def z551 : W := mkw 0xe5efda440bbdb220 0x72f7ed2205ded910 0xeffffc660ffffb31 0xf7fffe3307fffd98

def z552 : W := mkw 0xe47d591401f4b0a0 0x723eac8a00fa5850 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z553 : W := mkw 0xa3ffdd18abfdb8c2 0x51ffee8c55fedc61 0xeffffc180ffff8c1 0xf7fffe0c07fffc60

def z554 : W := mkw 0x71ffff7fe010d114 0xb8ffffbff008688a 0x71fffffff231c331 0xb8fffffff918e198

def z555 : W := mkw 0x02211408b086284a 0x01108a0458431425 0xf6031c19f00e3ccf 0x7b018e0cf8071e67

def z556 : W := mkw 0x0000000000109000 0x0000000000084800 0x860000000231f800 0x430000000118fc00

def z557 : W := mkw 0xa1efd800009db000 0x50f7ec00004ed800 0x63fffc00000ff801 0xb1fffe000007fc00

def z558 : W := mkw 0x01ca80000b290000 0x00e5400005948000 0xefffe0000fffc001 0xf7fff00007ffe000

def z559 : W := mkw 0x1806ec2bd01bd95e 0x0c037615e80decaf 0xf68ffc7ff23fffff 0x7b47fe3ff91fffff

def z560 : W := mkw 0x02211488b4c62cca 0x01108a445a631665 0xae031c01fdce3cce 0x57018e00fee71e67

def z561 : W := mkw 0x3237fdbbf4c62cca 0x991bfeddfa631665 0xff73ff99fdce3ccf 0xffb9ffccfee71e67

def z562 : W := mkw 0x1986eae35e1bd71c 0x0cc37571af0deb8e 0xbb8fe3e7fe3fc73f 0xddc7f1f3ff1fe39f

def z563 : W := mkw 0x0004480000109000 0x0002240000084800 0x008ce0000231c000 0x004670000118e000

def z564 : W := mkw 0x0182a0210a094104 0x00c150108504a082 0xbb83e0618e0fc70f 0xddc1f030c707e387

def z565 : W := mkw 0x0000000000109852 0x0000000000084c29 0x04000000003038f0 0x0200000000181c78

def z566 : W := mkw 0x45cc6a670b30d334 0x22e635338598699a 0x008ce0660231c330 0x004670330118e198

def z567 : W := mkw 0x00357d3ba010d956 0x001abe9dd0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z568 : W := mkw 0x818280000bbdb000 0x40c1400005ded800 0xaf83e0000ffff801 0xd7c1f00007fffc00

def z569 : W := mkw 0x75ffffffef6006a0 0xbafffffff7b00350 0x79fffffffdc00001 0xbcfffffffee00000

def z570 : W := mkw 0x02211488b4862c4a 0x01108a445a431625 0xbb031f81fc0e3c0f 0xdd818fc0fe071e07

def z571 : W := mkw 0xe5ffd9140bfdb0a0 0x72ffec8a05fed850 0xeffffc1e0ffff8f1 0xf7fffe0f07fffc78

def z572 : W := mkw 0x180026ebd4024f5e 0x0c001375ea0127af 0x100003fff00007fe 0x080001fff80003ff

def z573 : W := mkw 0x0000048894020c4a 0x000002444a010625 0xff031f99fc0e3ccf 0xff818fccfe071e67

def z574 : W := mkw 0x0004480000109000 0x0002240000084800 0xf68cfc7e0231fff1 0x7b467e3f0118fff8

def z575 : W := mkw 0x00257c2b8094f956 0x0012be15c04a7cab 0xfffffc7f8fffffff 0xfffffe3fc7ffffff

def z576 : W := mkw 0x3006e82340000000 0x98037411a0000000 0x0000e00000000000 0x0000700000000000

def z577 : W := mkw 0x45d823f50f6047a4 0x22ec11fa87b023d2 0xfffce3ff8ff1c7ff 0xfffe71ffc7f8e3ff

def z578 : W := mkw 0xa1cec8000b399000 0x50e76400059cc800 0xe68cfc000231f801 0x73467e000118fc00

def z579 : W := mkw 0x81c800000bbdb000 0x40e4000005ded800 0xcffc00000ffff801 0xe7fe000007fffc00

def z580 : W := mkw 0x1986ee6bca19db56 0x0cc37735e50cedab 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z581 : W := mkw 0x41d803d404400480 0x20ec01ea02200240 0xddfc03fe0dc004c1 0xeefe01ff06e00260

def z582 : W := mkw 0xa1ed58000bb4b000 0x50f6ac0005da5800 0xcdfc1c000ff03801 0xe6fe0e0007f81c00

def z583 : W := mkw 0x01d801900f600480 0x00ec00c807b00240 0xddfc03980ff004c1 0xeefe01cc07f80260

def z584 : W := mkw 0x01cc6c2b8b30d956 0x00e63615c5986cab 0xfffcfc7f8ff1ffff 0xfffe7e3fc7f8ffff

def z585 : W := mkw 0x47f917dcafe42ee2 0x23fc8bee57f21771 0xddfc1ffe0ff03ff1 0xeefe0fff07f81ff8

def z586 : W := mkw 0x0000008014020408 0x000000400a010204 0x090303807c0e0000 0x848181c03e070000

def z587 : W := mkw 0x581027fff402470c 0xac0813fffa012386 0x100003fff000070e 0x080001fff8000387

def z588 : W := mkw 0x1802a02140094104 0x0c015010a004a082 0x0000e0000001c000 0x000070000000e000

def z589 : W := mkw 0x21eb900000000000 0x10f5c80000000000 0x0173000000000000 0x80b9800000000000

def z590 : W := mkw 0x441003d40f6006a0 0x220801ea07b00350 0x9c0003fe0ff007f0 0x4e0001ff07f803f8

def z591 : W := mkw 0x198022e15e02470c 0x0cc01170af012386 0x998003e1fe00070f 0xccc001f0ff000387

def z592 : W := mkw 0x02100598b4c62cca 0x010802cc5a631665 0x9e000399fdce3cce 0x4f0001ccfee71e67

def z593 : W := mkw 0x1b92a7f9fe4b4fce 0x0dc953fcff25a7e7 0xbb83e3f9fe0fc7cf 0xddc1f1fcff07e3e7

def z594 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x660cfc1f8031f8fe 0x33067e0fc018fc7f

def z595 : W := mkw 0x180022e15e0b470c 0x0c001170af05a386 0x9a0003e1fe0fc70e 0x4d0001f0ff07e387

def z596 : W := mkw 0x800000000bbdf956 0x4000000005defcab 0x8e0000000ffffffe 0x4700000007ffffff

def z597 : W := mkw 0x45d803d40f70dff6 0x22ec01ea07b86ffb 0xdffc03fe0ff1ffff 0xeffe01ff07f8ffff

def z598 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x44fcfc0003f1f800 0x227e7e0001f8fc00

def z599 : W := mkw 0x018280000a090000 0x00c1400005048000 0x0080e0000201c000 0x004070000100e000

def z600 : W := mkw 0x0000040880000842 0x0000020440000421 0xf68c1c7f82303fff 0x7b460e3fc1181fff

def z601 : W := mkw 0x02100598b4420cca 0x010802cc5a210665 0xf6001f99f0003ccf 0x7b000fccf8001e67

def z602 : W := mkw 0xa3fffdbbbffffdde 0x51fffedddffffeef 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0xa1efd8000bad2000 0x50f7ec0005d69000 0x69fffc000dce0001 0xb4fffe0006e70000

def z604 : W := mkw 0x79ceea674a094304 0xbce77533a504a182 0x008ce0660201c300 0x004670330100e180

def z605 : W := mkw 0x018280000a090000 0x00c1400005048000 0x090300000c0e0000 0x8481800006070000

def z606 : W := mkw 0x02355d9ab4d6bcda 0x011aaecd5a6b5e6d 0xff7f1f9ffdfe3cff 0xffbf8fcffeff1e7f

def z607 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x197003fe0dc007f0 0x8cb801ff06e003f8

def z608 : W := mkw 0x0000202100004104 0x0000101080002082 0x2200e0018001c00e 0x11007000c000e007

def z609 : W := mkw 0x1982a2e15e1bdf5e 0x0cc15170af0defaf 0xbf83e3e1fe3fffff 0xdfc1f1f0ff1fffff

def z610 : W := mkw 0x45d801140b6000a0 0x22ec008a05b00050 0xcdfc001e0ff000f1 0xe6fe000f07f80078

def z611 : W := mkw 0x5ffbb7fdffef6fee 0x2ffddbfefff7b7f7 0xffffffffffffffff 0xffffffffffffffff

def z612 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xe68cfc018231f80f 0x73467e00c118fc07

def z613 : W := mkw 0x0231119034c62488 0x011888c81a631244 0xef731f807dce3801 0xf7b98fc03ee71c00

def z614 : W := mkw 0x71ffffffee000600 0xb8fffffff7000300 0xf9fffffffe000701 0xfcffffffff000380

def z615 : W := mkw 0x000468230010d114 0x000234118008688a 0xd48ce07e0231c7f1 0x6a46703f0118e3f8

def z616 : W := mkw 0x707ffd3fe0000000 0xb83ffe9ff0000000 0x607ffc1ff0000000 0x303ffe0ff8000000

def z617 : W := mkw 0x0000000000842000 0x0000000000421000 0x8e0000000dce3800 0x4700000006e71c00

def z618 : W := mkw 0x00146dbb8450ddd6 0x000a36ddc2286eeb 0xfffcffff8ff1ffff 0xfffe7fffc7f8ffff

def z619 : W := mkw 0xa1cec8000bbdb000 0x50e7640005ded800 0x8e8ce0000ffff800 0x4746700007fffc00

def z620 : W := mkw 0x21efd80000842000 0x10f7ec0000421000 0xeffffc000dce3801 0xf7fffe0006e71c00

def z621 : W := mkw 0x00044c0a80109852 0x0002260540084c29 0x00001c0000003800 0x00000e0000001c00

def z622 : W := mkw 0x0004480000109000 0x0002240000084800 0x440c1c0000303800 0x22060e0000181c00

def z623 : W := mkw 0x79fbb3f57e0b470c 0xbcfdd9fabf05a386 0xbbf3e3e1fe0fc70f 0xddf9f1f0ff07e387

def z624 : W := mkw 0x02311598b4d6fdde 0x01188acc5a6b7eef 0xff731f99ffffffff 0xffb98fccffffffff

def z625 : W := mkw 0x44580114016000a0 0x222c008a00b00050 0x0070000001c00000 0x0038000000e00000

def z626 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x99f003e00fc00701 0xccf801f007e00380

def z627 : W := mkw 0x04046cab8f70dff6 0x02023655c7b86ffb 0xfe8cfc7f8ff1ffff 0x7f467e3fc7f8ffff

def z628 : W := mkw 0x20255c0aa0000000 0x9012ae0550000000 0x00001c0000000000 0x00000e0000000000

def z629 : W := mkw 0x000000000010d956 0x0000000000086cab 0xd68c007e0231ffff 0x6b46003f0118ffff

def z630 : W := mkw 0x79fffffffe1bdf5e 0xbcffffffff0defaf 0xfffffffffe3fffff 0xffffffffff1fffff

def z631 : W := mkw 0x0010019004400480 0x000800c802200240 0x10000398000004c0 0x080001cc00000260

def z632 : W := mkw 0xe5ffffff8ffdfff6 0x72ffffffc7fefffb 0xffffffff8fffffff 0xffffffffc7ffffff

def z633 : W := mkw 0x71ffff7fe0842000 0xb8ffffbff0421000 0xfffffffffdce3801 0xfffffffffee71c00

def z634 : W := mkw 0xe1ffdb540bbdb000 0x70ffedaa05ded800 0xfffffffe0ffff801 0xffffffff07fffc00

def z635 : W := mkw 0x5d92a3f55e4b47ac 0x2ec951faaf25a3d6 0xbb83e3fffe0fc7ff 0xddc1f1ffff07e3ff

def z636 : W := mkw 0x0a0000801ecf6fce 0x050000400f67b7e7 0x8e0000000fcfffce 0x4700000007e7ffe7

def z637 : W := mkw 0xe5fd5bd40ff4b6a0 0x72feadea07fa5b50 0xddfc1ffe0ff03ff1 0xeefe0fff07f81ff8

def z638 : W := mkw 0x000468230010d114 0x000234118008688a 0xe68cfc660231fb31 0x73467e330118fd98

def z639 : W := mkw 0x058002c00f6006a0 0x02c0016007b00350 0x9d8003e00ff007f1 0xcec001f007f803f8

def z640 : W := mkw 0x000468210010d104 0x0002341080086882 0xf68cfc618231ff0f 0x7b467e30c118ff87

def z641 : W := mkw 0x7bfffffffecf6fce 0xbdffffffff67b7e7 0xffffffffffcfffcf 0xffffffffffe7ffe7

def z642 : W := mkw 0xe5ceca440b399220 0x72e76522059cc910 0x008ce0660231c330 0x004670330118e198

def z643 : W := mkw 0xa1eb90000bbdb000 0x50f5c80005ded800 0x8f7300000ffff800 0xc7b9800007fffc00

def z644 : W := mkw 0x2027d80000000000 0x1013ec0000000000 0x2003fc0000000000 0x1001fe0000000000

def z645 : W := mkw 0x75ceea674b200220 0xbae77533a5900110 0x008ce06602300330 0x0046703301180198

def z646 : W := mkw 0x80046c2b8bbdf956 0x40023615c5defcab 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z647 : W := mkw 0x41dc6f7f80000000 0x20ee37bfc0000000 0x71fcffff80000001 0xb8fe7fffc0000000

def z648 : W := mkw 0xb9ceeae15f3bd70c 0x5ce77570af9deb86 0xbb8fe3e1fe3fc70f 0xddc7f1f0ff1fe387

def z649 : W := mkw 0x000020210010d956 0x0000101080086cab 0xb680e0618231ffff 0x5b407030c118ffff

def z650 : W := mkw 0x0010019014420488 0x000800c80a210244 0xff730399fdce04cf 0xffb981ccfee70267

def z651 : W := mkw 0xf1ffff7fe1b4b000 0xf8ffffbff0da5800 0x75fffffff1f03801 0xbafffffff8f81c00

def z652 : W := mkw 0x65ffdbd40f6006a0 0x32ffedea07b00350 0xfdfffffe0ff007f1 0xfeffffff07f803f8

def z653 : W := mkw 0x03b39598becf2cca 0x01d9cacc5f679665 0xfff3ff99ffcffccf 0xfff9ffccffe7fe67

def z654 : W := mkw 0x0031119004c42480 0x001888c802621240 0xff731f980dce3cc1 0xffb98fcc06e71e60

def z655 : W := mkw 0x0210019034420488 0x010800c81a210244 0x0000038070000000 0x000001c038000000

def z656 : W := mkw 0x1802a0a15e0b470c 0x0c015050af05a386 0xaa03e001fe0fc70e 0x5501f000ff07e387

def z657 : W := mkw 0xa1ca80000b290000 0x50e5400005948000 0x0000000000000000 0x0000000000000000

def z658 : W := mkw 0xa1efdc0a8bbdb852 0x50f7ee0545dedc29 0xeffffc1e0ffff8f1 0xf7fffe0f07fffc78

def z659 : W := mkw 0xa1efd8000bbdf956 0x50f7ec0005defcab 0xeffffc000fffffff 0xf7fffe0007ffffff

def z660 : W := mkw 0x018002400a000200 0x00c0012005000100 0x0080006002000300 0x0040003001000180

def z661 : W := mkw 0x00046c2b80000000 0x00023615c0000000 0xf48cfc7f823007f1 0x7a467e3fc11803f8

def z662 : W := mkw 0x0000000000000000 0x0000000000000000 0xab0300000c0e0001 0xd581800006070000

def z663 : W := mkw 0x21effc2b8010d956 0x10f7fe15c0086cab 0xf7fffc7f8231ffff 0xfbfffe3fc118ffff

def z664 : W := mkw 0x3827fc2bf00b410c 0x9c13fe15f805a086 0x2203fc01f00fc00e 0x1101fe00f807e007

def z665 : W := mkw 0x39a7feebfe0b470c 0x9cd3ff75ff05a386 0xbb83ffe1fe0fc70f 0xddc1fff0ff07e387

def z666 : W := mkw 0x098002c01e0b470c 0x04c001600f05a386 0x9b8003e00e0fc70f 0xcdc001f00707e387

def z667 : W := mkw 0x77ffffffffe62eea 0xbbfffffffff31775 0xfffffffffffe3fff 0xffffffffffff1fff

def z668 : W := mkw 0xb9ebb2e15faf670c 0x5cf5d970afd7b386 0xbbf3e3e1ffcfc70f 0xddf9f1f0ffe7e387

def z669 : W := mkw 0x1a23b429f08f694e 0x0d11da14f847b4a7 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z670 : W := mkw 0x1ba3b6e9fe8f6f4e 0x0dd1db74ff47b7a7 0xbb83ffe1fe0fff0f 0xddc1fff0ff07ff87

def z671 : W := mkw 0x1986eeebde0b470c 0x0cc37775ef05a386 0xfb8ffffffe0fc70f 0xfdc7ffffff07e387

def z672 : W := mkw 0xbbfffff9ffffffce 0x5dfffffcffffffe7 0xfffffff9ffffffcf 0xfffffffcffffffe7

def z673 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x108c03fe023007f0 0x084601ff011803f8

def z674 : W := mkw 0x44580194056004a0 0x222c00ca02b00250 0xdd7c039e0df004f1 0xeebe01cf06f80278

def z675 : W := mkw 0x800000000b399000 0x40000000059cc800 0x000000000231c000 0x000000000118e000

def z676 : W := mkw 0x02211408b086284a 0x01108a0458431425 0xef731c01fdce380f 0xf7b98e00fee71c07

def z677 : W := mkw 0x75ffffffef70dff6 0xbafffffff7b86ffb 0xfffffffffff1ffff 0xfffffffffff8ffff

def z678 : W := mkw 0x0000000000000000 0x0000000000000000 0x008c006602300330 0x0046003301180198

def z679 : W := mkw 0x1bb393d07ecf2688 0x0dd9c9e83f679344 0x097303807dce0000 0x84b981c03ee70000

def z680 : W := mkw 0x018022e10e004704 0x00c0117087002382 0xbb80e3e18e01c70f 0xddc071f0c700e387

def z681 : W := mkw 0x00046c2b80000842 0x00023615c0000421 0xf68cfc7f80003ccf 0x7b467e3fc0001e67

def z682 : W := mkw 0x8000000001b4b000 0x4000000000da5800 0x0400000001f03800 0x0200000000f81c00

def z683 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x3200fc7f8001fffe 0x19007e3fc000ffff

def z684 : W := mkw 0xfdfffbf55ffff7ac 0x7efffdfaaffffbd6 0xffffffffffffffff 0xffffffffffffffff

def z685 : W := mkw 0xa06d7c2b81b4f956 0x5036be15c0da7cab 0xf6fcfc7f83f1ffff 0x7b7e7e3fc1f8ffff

def z686 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0xb280e0618201c70f 0x59407030c100e387

def z687 : W := mkw 0x47d807dcbf620eea 0x23ec03ee5fb10775 0xddfc03fffff007ff 0xeefe01fffff803ff

def z688 : W := mkw 0x4400024400000220 0x2200012200000110 0x0000006600000330 0x0000003300000198

def z689 : W := mkw 0x71effa6740000000 0xb8f7fd33a0000000 0x61fffc6600000001 0xb0fffe3300000000

def z690 : W := mkw 0x47f917dcbfe62eea 0x23fc8bee5ff31775 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z691 : W := mkw 0x03f91598bfe62cca 0x01fc8acc5ff31665 0xffff1f99fffe3ccf 0xffff8fccffff1e67

def z692 : W := mkw 0x0021100000842000 0x0010880000421000 0x097300000dce0000 0x84b9800006e70000

def z693 : W := mkw 0x75ffffffe44006a0 0xbafffffff2200350 0x71fffffff00007f1 0xb8fffffff80003f8

def z694 : W := mkw 0x0004682300000000 0x0002341180000000 0x008ce06600000000 0x0046703300000000

def z695 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xb280fc618201ff0f 0x59407e30c100ff87

def z696 : W := mkw 0x71ffffffe4400480 0xb8fffffff2200240 0xfdfffffffdc004c1 0xfefffffffee00260

def z697 : W := mkw 0x445c6d3f8170d9f6 0x222e369fc0b86cfb 0xf6fcfc7f83f1ffff 0x7b7e7e3fc1f8ffff

def z698 : W := mkw 0x02357dbbb4c62cca 0x011abeddda631665 0xfffffffffdce3ccf 0xfffffffffee71e67

def z699 : W := mkw 0x01c800000b200000 0x00e4000005900000 0x097000000dc00000 0x84b8000006e00000

def z700 : W := mkw 0x00046cab9412dd5e 0x00023655ca096eaf 0xff8ffffffe3fffff 0xffc7ffffff1fffff

def z701 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xa600fc018231fffe 0x53007e00c118ffff

def z702 : W := mkw 0x82311598bfffbcca 0x41188acc5fffde65 0xff731f99fffffccf 0xffb98fccfffffe67

def z703 : W := mkw 0x1986ea634a19d314 0x0cc37531a50ce98a 0x008ce0660231c330 0x004670330118e198

def z704 : W := mkw 0x0000242b80004956 0x00001215c00024ab 0xd48c007f823007ff 0x6a46003fc11803ff

def z705 : W := mkw 0xa1effc2b8bbdf956 0x50f7fe15c5defcab 0xeffffc018ffff80f 0xf7fffe00c7fffc07

def z706 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x4d7c039e0df000f0 0xa6be01cf06f80078

def z707 : W := mkw 0x0200008014c62488 0x010000400a631244 0x8e0000000dce3800 0x4700000006e71c00

def z708 : W := mkw 0x80311518abbdb000 0x40188a8c55ded800 0xff731f99fffff801 0xffb98fccfffffc00

def z709 : W := mkw 0x5ddaa3754b294324 0x2eed51baa594a192 0x71ffe3fff231c331 0xb8fff1fff918e198

def z710 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x0400000001c03cce 0x0200000000e01e67

def z711 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0xf7fffffff231f80f 0xfbfffffff918fc07

def z712 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x117303fe70000000 0x88b981ff38000000

def z713 : W := mkw 0x1802a261500b410c 0x0c015130a805a086 0x3203e3e1f00fc00e 0x1901f1f0f807e007

def z714 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xbb731f81fdce3c0f 0xddb98fc0fee71e07

def z715 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x11730399f0000000 0x88b981ccf8000000

def z716 : W := mkw 0x020024ab94c66dde 0x01001255ca6336ef 0x9e00007f8dce3ffe 0x4f00003fc6e71fff

def z717 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xffffff81fffff801 0xffffffc0fffffc00

def z718 : W := mkw 0xa3decd98bf7b9cca 0x51ef66cc5fbdce65 0x108ce399f231c4ce 0x084671ccf918e267

def z719 : W := mkw 0x080024ab9e0b4f5e 0x04001255cf05a7af 0x9a00007f8e0fc7fe 0x4d00003fc707e3ff

def z720 : W := mkw 0x707fff7fe0000000 0xb83fffbff0000000 0x707ffffff0000000 0x383ffffff8000000

def z721 : W := mkw 0x1982a2e35e0b471c 0x0cc15171af05a38e 0xbb83e3e7fe0fc73f 0xddc1f1f3ff07e39f

def z722 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0x080000000c0e0000 0x0400000006070000

def z723 : W := mkw 0x31a3924060000000 0x98d1c92030000000 0x0103038070000000 0x808181c038000000

def z724 : W := mkw 0x3037fd3be010d956 0x981bfe9df0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z725 : W := mkw 0x45d803d41f6206a8 0x22ec01ea0fb10354 0xddff03fe7ffe07f1 0xeeff81ff3fff03f8

def z726 : W := mkw 0x31effe6bc0000000 0x18f7ff35e0000000 0x71fffffff0000001 0xb8fffffff8000000

def z727 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x100003fff00007f0 0x080001fff80003f8

def z728 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xff8fe3e1fe3fc70f 0xffc7f1f0ff1fe387

def z729 : W := mkw 0x71ffff7fe0842000 0xb8ffffbff0421000 0x73fffffff00e3801 0xb9fffffff8071c00

def z730 : W := mkw 0x71ffdb5460000000 0xb8ffedaa30000000 0x01ffe38070000000 0x80fff1c038000000

def z731 : W := mkw 0x0dca80801f6b47ac 0x06e540400fb5a3d6 0xefffe0000fffc7ff 0xf7fff00007ffe3ff

def z732 : W := mkw 0x8200008015f6bcca 0x410000400afb5e65 0x8e0000000dfe3cce 0x4700000006ff1e67

def z733 : W := mkw 0xa07d5d18a1b4b000 0x503eae8c50da5800 0x757f1f99f1f03801 0xbabf8fccf8f81c00

def z734 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x7dfffffffdfe3801 0xbefffffffeff1c00

def z735 : W := mkw 0x51da835440000000 0x28ed41aa20000000 0x51ff03fe70000001 0xa8ff81ff38000000

def z736 : W := mkw 0xb027fc2be09df956 0xd813fe15f04efcab 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z737 : W := mkw 0x71caa26540000000 0xb8e55132a0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z738 : W := mkw 0x45dc6fff8f70dff6 0x22ee37ffc7b86ffb 0x2b70ff818dc1f80e 0x95b87fc0c6e0fc07

def z739 : W := mkw 0x71fbb37760000000 0xb8fdd9bbb0000000 0x017303e670000000 0x80b981f338000000

def z740 : W := mkw 0x080000801e0b0608 0x040000400f058304 0x8a0000000e0fc000 0x450000000707e000

def z741 : W := mkw 0x1982a2614a090200 0x0cc15130a5048100 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z742 : W := mkw 0x441003d4044006a0 0x220801ea02200350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z743 : W := mkw 0x1986eae35e1bdf5e 0x0cc37571af0defaf 0x8e8ce0660e3ffffe 0x47467033071fffff

def z744 : W := mkw 0x080000801e0b0608 0x040000400f058304 0x880000000e0e0700 0x4400000007070380

def z745 : W := mkw 0x080020a11e0b470c 0x040010508f05a386 0xaa00e0018e0fc70e 0x55007000c707e387

def z746 : W := mkw 0x5031175ce0000000 0xa8188bae70000000 0x71731f99f0000001 0xb8b98fccf8000000

def z747 : W := mkw 0x1982a2e15e4b478c 0x0cc15170af25a3c6 0xbf83e3e1ffcfc7cf 0xdfc1f1f0ffe7e3e7

def z748 : W := mkw 0x0221108014c62cca 0x011088400a631665 0xff731f81fdce3ccf 0xffb98fc0fee71e67

def z749 : W := mkw 0x1bb3b779eacd6bc6 0x0dd9dbbcf566b5e3 0x44f0fc7803c1fbc0 0x22787e3c01e0fde0

def z750 : W := mkw 0x7dffff7feb294324 0xbeffffbff594a192 0x71fffffff231c331 0xb8fffffff918e198

def z751 : W := mkw 0xd010277febbdb000 0xe80813bff5ded800 0x9e0003fffffff800 0x4f0001fffffffc00

def z752 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x2bfffc000ffff800 0x95fffe0007fffc00

def z753 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0xfffffffffffffff1 0xfffffffffffffff8

def z754 : W := mkw 0x00100518a0000842 0x0008028c50000421 0xf6001f99f0003ccf 0x7b000fccf8001e67

def z755 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xffff1ffffdce3ccf 0xffff8ffffee71e67

def z756 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x4c701c180dce38c0 0x26380e0c06e71c60

def z757 : W := mkw 0xa1ebb42b8bad6956 0x50f5da15c5d6b4ab 0x1973007f8dce07fe 0x8cb9803fc6e703ff

def z758 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xcefcfc000ffff800 0x677e7e0007fffc00

def z759 : W := mkw 0x75ffff7fe16000a0 0xbaffffbff0b00050 0xf5fffffff3f007f1 0xfafffffff9f803f8

def z760 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xf7731f99f0003801 0xfbb98fccf8001c00

def z761 : W := mkw 0x50146f7fe0109852 0xa80a37bff0084c29 0x540c1ffff03038f0 0x2a060ffff8181c78

def z762 : W := mkw 0x71ffff7fe0400080 0xb8ffffbff0200040 0x75fffffff1c000c1 0xbafffffff8e00060

def z763 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x1080e3e1f0000000 0x084071f0f8000000

def z764 : W := mkw 0x5010237560000000 0xa80811bab0000000 0x100003e1f0000000 0x080001f0f8000000

def z765 : W := mkw 0x73ffff7fe0d4f9d6 0xb9ffffbff06a7ceb 0xf7fffffff3f1ffff 0xfbfffffff9f8ffff

def z766 : W := mkw 0x02311518a04008c2 0x01188a8c50200461 0x71731f99f00000c1 0xb8b98fccf8000060

def z767 : W := mkw 0x71ffdf5ee0000000 0xb8ffefaf70000000 0x61ffff9e70000001 0xb0ffffcf38000000

def z768 : W := mkw 0x71ffff7fe0109000 0xb8ffffbff0084800 0x75fffffff0303801 0xbafffffff8181c00

def z769 : W := mkw 0x802558000bbdb000 0x4012ac0005ded800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z770 : W := mkw 0x00239000008d2000 0x0011c80000469000 0xef73fc000dcff801 0xf7b9fe0006e7fc00

def z771 : W := mkw 0x1982a2615a0b410c 0x0cc15130ad05a086 0xbb83e3e1fe0fc00f 0xddc1f1f0ff07e007

def z772 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xfffc03ff8ff007ff 0xfffe01ffc7f803ff

def z773 : W := mkw 0x08046cab9e1bdf5e 0x04023655cf0defaf 0xaa00fc018e0fff0e 0x55007e00c707ff87

def z774 : W := mkw 0x77ffff7fe1e428e2 0xbbffffbff0f21471 0x75fffffff1f038f1 0xbafffffff8f81c78

def z775 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z776 : W := mkw 0x1182a26140004104 0x08c15130a0002082 0x3183e3e1f201c301 0x98c1f1f0f900e180

def z777 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0xd48c03fff23007f1 0x6a4601fff91803f8

def z778 : W := mkw 0x00046cab9412dd5e 0x00023655ca096eaf 0xfe8cfc7f8e3fffff 0x7f467e3fc71fffff

def z779 : W := mkw 0x7037ff7fe0000000 0xb81bffbff0000000 0x7173fffff0000001 0xb8b9fffff8000000

def z780 : W := mkw 0x21ffd91020000000 0x10ffec8810000000 0x61ffff8070000001 0xb0ffffc038000000

def z781 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x3b83e3e1fc0fc00f 0x9dc1f1f0fe07e007

def z782 : W := mkw 0x1186ea6140000000 0x08c37530a0000000 0x718fffe1f0000001 0xb8c7fff0f8000000

def z783 : W := mkw 0x50146f7fe0109000 0xa80a37bff0084800 0xf68cfffff231f801 0x7b467ffff918fc00

def z784 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xccfc007e0ff007f0 0x667e003f07f803f8

def z785 : W := mkw 0x1982a0a15e0b450c 0x0cc15050af05a286 0xbb83e381fe0fc40f 0xddc1f1c0ff07e207

def z786 : W := mkw 0x820000801ffffdde 0x410000400ffffeef 0x8e0000000ffffffe 0x4700000007ffffff

def z787 : W := mkw 0x1182a2e15e0b0408 0x08c15170af058204 0xbb83e3e1fe0fc40f 0xddc1f1f0ff07e207

def z788 : W := mkw 0xb1efda404bbdb000 0x58f7ed2025ded800 0xefffff807ffff801 0xf7ffffc03ffffc00

def z789 : W := mkw 0xf1ffdb546bbdb000 0xf8ffedaa35ded800 0xfffffffe7ffff801 0xffffffff3ffffc00

def z790 : W := mkw 0xa06fd8000bbdb000 0x5037ec0005ded800 0xee7ffc000ffff800 0x773ffe0007fffc00

def z791 : W := mkw 0x0c0000801f6b06a8 0x060000400fb58354 0x080000000dce0000 0x0400000006e70000

def z792 : W := mkw 0x71deeb7760000000 0xb8ef75bbb0000000 0x008ce3e670000000 0x004671f338000000

def z793 : W := mkw 0x31effe6bc010d956 0x18f7ff35e0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z794 : W := mkw 0x31a3b26160000000 0x98d1d930b0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z795 : W := mkw 0x05c800800f6006a0 0x02e4004007b00350 0xddfc007e0ff007f1 0xeefe003f07f803f8

def z796 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x2103e381f0000000 0x9081f1c0f8000000

def z797 : W := mkw 0x0031353ba0000000 0x00189a9dd0000000 0x71731ffff0000001 0xb8b98ffff8000000

def z798 : W := mkw 0x040000801f6206a8 0x020000400fb10354 0x8e0000000ffe07fe 0x4700000007ff03ff

def z799 : W := mkw 0xf5ffff7febbdb220 0xfaffffbff5ded910 0xfffffffffffffb31 0xfffffffffffffd98

def z800 : W := mkw 0x000448000010d956 0x0002240000086cab 0xf68cfc7e0231ffff 0x7b467e3f0118ffff

def z801 : W := mkw 0xf1ffff7fe1b4f956 0xf8ffffbff0da7cab 0xf7fffffff3f1ffff 0xfbfffffff9f8ffff

def z802 : W := mkw 0x71ffff7fe0109852 0xb8ffffbff0084c29 0xf7fffffff0303cff 0xfbfffffff8181e7f

def z803 : W := mkw 0x1802a021500b410c 0x0c015010a805a086 0x3303e381f00fc00f 0x9981f1c0f807e007

def z804 : W := mkw 0x03c800801fe62cca 0x01e400400ff31665 0xcffc00000ffe3ccf 0xe7fe000007ff1e67

def z805 : W := mkw 0x71fb93546b200000 0xb8fdc9aa35900000 0xcdff03807ff00001 0xe6ff81c03ff80000

def z806 : W := mkw 0x5a1027fff4424fce 0xad0813fffa2127e7 0x100003fff00007ce 0x080001fff80003e7

def z807 : W := mkw 0x51caa26540000000 0x28e55132a0000000 0x318fe3e7f0000001 0x98c7f1f3f8000000

def z808 : W := mkw 0x0200008014420cca 0x010000400a210665 0x8a0000000c0e04ce 0x4500000006070267

def z809 : W := mkw 0x79ffff7fea094304 0xbcffffbff504a182 0xf3fffffff201c70f 0xf9fffffff900e387

def z810 : W := mkw 0x098280801e0b470c 0x04c140400f05a386 0xbb83e381fe0fc70f 0xddc1f1c0ff07e387

def z811 : W := mkw 0x5010277fe0000852 0xa80813bff0000429 0x100003fff00000f0 0x080001fff8000078

def z812 : W := mkw 0x45d801140b6000a0 0x22ec008a05b00050 0xddfc007e0ff007f1 0xeefe003f07f803f8

def z813 : W := mkw 0x4c5801941f6b47ac 0x262c00ca0fb5a3d6 0xce7c001e0fffc7fe 0x673e000f07ffe3ff

def z814 : W := mkw 0x00311518a0400080 0x00188a8c50200040 0x75731f99f1c000c1 0xbab98fccf8e00060

def z815 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x70001ffff0000001 0x38000ffff8000000

def z816 : W := mkw 0x44580114016000a0 0x222c008a00b00050 0x44fc007e03f003f0 0x227e003f01f801f8

def z817 : W := mkw 0x060000801fe626a8 0x030000400ff31354 0x080000000dce0000 0x0400000006e70000

def z818 : W := mkw 0x0231111020c42080 0x0118888810621040 0x0173038071c00000 0x80b981c038e00000

def z819 : W := mkw 0x19b3b779ea094304 0x0cd9dbbcf504a182 0x71f3fff9f201c301 0xb8f9fffcf900e180

def z820 : W := mkw 0x5458277fe16000a0 0xaa2c13bff0b00050 0x547c03fff1f000f0 0x2a3e01fff8f80078

def z821 : W := mkw 0x080000801e1bd71c 0x040000400f0deb8e 0x8a0000000e3fc73e 0x45000000071fe39f

def z822 : W := mkw 0x71fbb77fe0000000 0xb8fddbbff0000000 0x31f3e3fff0000001 0x98f9f1fff8000000

def z823 : W := mkw 0xe67d5d1ca1f4b8e2 0x733eae8e50fa5c71 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z824 : W := mkw 0x687d5d9ebe0b470c 0xb43eaecf5f05a386 0xca7c1c1e0e0fc70e 0x653e0e0f0707e387

def z825 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xbb03e381fc0fc40f 0xdd81f1c0fe07e207

def z826 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0x54701f99f1c038c0 0x2a380fccf8e01c60

def z827 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xbf83e3e1fe3fc7ff 0xdfc1f1f0ff1fe3ff

def z828 : W := mkw 0xabefd8801fffffce 0x55f7ec400fffffe7 0xeffffc000fffffcf 0xf7fffe0007ffffe7

def z829 : W := mkw 0x3427fcabef6006a0 0x9a13fe55f7b00350 0xac03fc01fff007f0 0x5601fe00fff803f8

def z830 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x75fffffff3f1f801 0xbafffffff9f8fc00

def z831 : W := mkw 0x51f9377fe0000000 0xa8fc9bbff0000000 0x71ff1ffff0000001 0xb8ff8ffff8000000

def z832 : W := mkw 0x73ffff7fe0c428c2 0xb9ffffbff0621461 0xf7fffffff1c03ccf 0xfbfffffff8e01e67

def z833 : W := mkw 0x19caa2e15f2b470c 0x0ce55170af95a386 0xffffe3ffffffc7ff 0xfffff1ffffffe3ff

def z834 : W := mkw 0x0a046cab9edfffde 0x05023655cf6fffef 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z835 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x73fffffff23ff801 0xb9fffffff91ffc00

def z836 : W := mkw 0xa3ffdd98bfffbcca 0x51ffeecc5fffde65 0xeffffc180ffffccf 0xf7fffe0c07fffe67

def z837 : W := mkw 0xf1ffdf5cebbdb000 0xf8ffefae75ded800 0xffffff99fffff801 0xffffffccfffffc00

def z838 : W := mkw 0x00311518a0000842 0x00188a8c50000421 0x75731f99f00038c1 0xbab98fccf8001c60

def z839 : W := mkw 0x01eb90000bad2000 0x00f5c80005d69000 0xeffffc000ffff801 0xf7fffe0007fffc00

def z840 : W := mkw 0x0200008014420488 0x010000400a210244 0x0000000000000000 0x0000000000000000

def z841 : W := mkw 0x0c0000801f6b06a8 0x060000400fb58354 0x8c0000000ffe07f0 0x4600000007ff03f8

def z842 : W := mkw 0x0221148894c62cca 0x01108a444a631665 0xff731c198dce3ccf 0xffb98e0cc6e71e67

def z843 : W := mkw 0x02211488b4c62cca 0x01108a445a631665 0x8e001c000dce3cce 0x47000e0006e71e67

def z844 : W := mkw 0x11b7ff7be0000000 0x08dbffbdf0000000 0x71fffffff0000001 0xb8fffffff8000000

def z845 : W := mkw 0x020024ab94424dde 0x01001255ca2126ef 0x1000007f800007fe 0x0800003fc00003ff

def z846 : W := mkw 0x1d82a2e15f6b47ac 0x0ec15170afb5a3d6 0xbb83e3e1ffcfc70f 0xddc1f1f0ffe7e387

def z847 : W := mkw 0x1010253be0000000 0x8808129df0000000 0x10000399f0000000 0x080001ccf8000000

def z848 : W := mkw 0x820000801fef2cca 0x410000400ff79665 0x8e0000000dce3cce 0x4700000006e71e67

def z849 : W := mkw 0x1800226140004304 0x0c001130a0002182 0x100003e1f0000300 0x080001f0f8000180

def z850 : W := mkw 0x0200008014862c4a 0x010000400a431625 0x8a0000000c0e3c0e 0x4500000006071e07

def z851 : W := mkw 0x21efd8000094b000 0x10f7ec00004a5800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z852 : W := mkw 0x10046c2be010d956 0x88023615f0086cab 0xf68cfc7ff231ffff 0x7b467e3ff918ffff

def z853 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x5d731f99fdce3cce 0xaeb98fccfee71e67

def z854 : W := mkw 0x060000801fe626a8 0x030000400ff31354 0x8c0000000ffe07f0 0x4600000007ff03f8

def z855 : W := mkw 0xa9effcab9fbfff5e 0x54f7fe55cfdfffaf 0xfffffc7f8fffffff 0xfffffe3fc7ffffff

def z856 : W := mkw 0x0021100000842000 0x0010880000421000 0xeff3fc000fcff801 0xf7f9fe0007e7fc00

def z857 : W := mkw 0xa9eb90801faf670c 0x54f5c8400fd7b386 0x8b7300000fcfc70e 0xc5b9800007e7e387

def z858 : W := mkw 0xa9cec8801f3bd70c 0x54e764400f9deb86 0x8a8ce0000e3fc70e 0x45467000071fe387

def z859 : W := mkw 0xa06d58000bbdb000 0x5036ac0005ded800 0xeefcfc000ffff801 0x777e7e0007fffc00

def z860 : W := mkw 0x707d7f7fe010d956 0xb83ebfbff0086cab 0x547c1ffff0303ffe 0x2a3e0ffff8181fff

def z861 : W := mkw 0x607d5d1ea0109852 0xb03eae8f50084c29 0xf77f1f9ff0303cff 0xfbbf8fcff8181e7f

def z862 : W := mkw 0x080020a11e0b470c 0x040010508f05a386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z863 : W := mkw 0x082110801e8f670c 0x041088400f47b386 0xef731c000fcfff0f 0xf7b98e0007e7ff87

def z864 : W := mkw 0x080000801e1bd70c 0x040000400f0deb86 0x8e0000000e3fff0e 0x47000000071fff87

def z865 : W := mkw 0x0a00008014cf6dce 0x050000400a67b6e7 0x8e0000000dcffcce 0x4700000006e7fe67

def z866 : W := mkw 0x5010277fe0004104 0xa80813bff0002082 0x100003fff000070e 0x080001fff8000387

def z867 : W := mkw 0x080000801e0b0608 0x040000400f058304 0x8a0000000c0e040e 0x4500000006070207

def z868 : W := mkw 0x5982a2e75e0b470c 0xacc15173af05a386 0xbb83e3e7fe0fc70f 0xddc1f1f3ff07e387

def z869 : W := mkw 0x71ffff7fe0004114 0xb8ffffbff000208a 0x71fffffff0000331 0xb8fffffff8000198

def z870 : W := mkw 0x1982a2e1540b450c 0x0cc15170aa05a286 0xbb83e3e1fc0fc40f 0xddc1f1f0fe07e207

def z871 : W := mkw 0x5031135460000000 0xa81889aa30000000 0x0173038070000000 0x80b981c038000000

def z872 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xff8ffc7f8e3fffff 0xffc7fe3fc71fffff

def z873 : W := mkw 0x4231159eb4c62cca 0xa1188acf5a631665 0xff731f9ffdce3ccf 0xffb98fcffee71e67

def z874 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0xf7fffffff001fccf 0xfbfffffff800fe67

def z875 : W := mkw 0x880000801f3bd70c 0x440000400f9deb86 0x8a0000000e3fc70e 0x45000000071fe387

def z876 : W := mkw 0x31a7fe6be010d956 0x98d3ff35f0086cab 0xb383ffe1f201ff0f 0xd9c1fff0f900ff87

def z877 : W := mkw 0x73ceeae754c62cca 0xb9e77573aa631665 0x8e8ce0660dce3cce 0x4746703306e71e67

def z878 : W := mkw 0x55daa375416000a0 0x2aed51baa0b00050 0x75ffe3fff1f000f1 0xbafff1fff8f80078

def z879 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0xab0300000e0fc70f 0xd58180000707e387

def z880 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0x0183e3e07201c300 0x80c1f1f03900e180

def z881 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x0a0000000dce380e 0x0500000006e71c07

def z882 : W := mkw 0x45d803d41f6206a8 0x22ec01ea0fb10354 0xdffc03fe0ffe07ff 0xeffe01ff07ff03ff

def z883 : W := mkw 0x019003d00e400680 0x00c801e807200340 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z884 : W := mkw 0x71ffff7fea000000 0xb8ffffbff5000000 0xf9fffffffe000001 0xfcffffffff000000

def z885 : W := mkw 0x880000801faf2608 0x440000400fd79304 0x080000000dce0000 0x0400000006e70000

def z886 : W := mkw 0x82046cab9ffffdde 0x41023655cffffeef 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z887 : W := mkw 0x0600008015e62cea 0x030000400af31675 0x8e0000000dfe3cfe 0x4700000006ff1e7f

def z888 : W := mkw 0x1182824040000000 0x08c1412020000000 0x118303e070000001 0x88c181f038000000

def z889 : W := mkw 0x1182a26140004104 0x08c15130a0002082 0x3383e3e1f001c00f 0x99c1f1f0f800e007

def z890 : W := mkw 0x445801940f6006a0 0x222c00ca07b00350 0xdcfc007e0ff007f1 0x6e7e003f07f803f8

def z891 : W := mkw 0x01f91518a0000000 0x00fc8a8c50000000 0x71ff1f99f0000001 0xb8ff8fccf8000000

def z892 : W := mkw 0x1182a2614a094104 0x08c15130a504a082 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z893 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xfbfffffffc0e0001 0xfdfffffffe070000

def z894 : W := mkw 0x73ffff7fe0d4b8d2 0xb9ffffbff06a5c69 0x75fffffff1f038f1 0xbafffffff8f81c78

def z895 : W := mkw 0x1182a26140004104 0x08c15130a0002082 0x3183e3e1f000070f 0x98c1f1f0f8000387

def z896 : W := mkw 0x75fb9354616000a0 0xbafdc9aa30b00050 0x0173038071c00000 0x80b981c038e00000

def z897 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x6f7ffc000dfff800 0xb7bffe0006fffc00

def z898 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x5173039870000001 0xa8b981cc38000000

def z899 : W := mkw 0x31a7fe6be0000000 0x98d3ff35f0000000 0x718ffffff0000001 0xb8c7fffff8000000

def z900 : W := mkw 0x5010035460000000 0xa80801aa30000000 0x100003fe70000000 0x080001ff38000000

def z901 : W := mkw 0x5c5aa135516b41ac 0x2e2d509aa8b5a0d6 0x667fe01ff1ffc0fe 0x333ff00ff8ffe07f

def z902 : W := mkw 0xf1ffff7fe09df956 0xf8ffffbff04efcab 0xf7fffffff23fffff 0xfbfffffff91fffff

def z903 : W := mkw 0x0200008014d6bcca 0x010000400a6b5e65 0x8e0000000ffffcce 0x4700000007fffe67

def z904 : W := mkw 0x5192a77fe0000000 0xa8c953bff0000000 0x1080e3fff0000000 0x084071fff8000000

def z905 : W := mkw 0x0000202100000000 0x0000101080000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z906 : W := mkw 0x0c0000801e4b47ac 0x060000400f25a3d6 0x8a0000000e0fc7fe 0x450000000707e3ff

def z907 : W := mkw 0x705c6f7fe0000000 0xb82e37bff0000000 0x100c03fff0000000 0x080601fff8000000

def z908 : W := mkw 0x00044c0880109842 0x0002260440084c21 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z909 : W := mkw 0x1982a261500b410c 0x0cc15130a805a086 0xb383e3e1f20fc70f 0xd9c1f1f0f907e387

def z910 : W := mkw 0x08000080140b470c 0x040000400a05a386 0x02000000000fc70e 0x010000000007e387

def z911 : W := mkw 0x1986cecade1b9e5a 0x0cc367656f0dcf2d 0x4d0f1f9e7c3e38f0 0xa6878fcf3e1f1c78

def z912 : W := mkw 0x1186ee6bc010d956 0x08c37735e0086cab 0x3383ffe1f001f80f 0x99c1fff0f800fc07

def z913 : W := mkw 0x47e9164cbba62a6a 0x23f48b265dd31535 0x228f1c67f23e3b3e 0x11478e33f91f1d9f

def z914 : W := mkw 0x00357d3ba094f956 0x001abe9dd04a7cab 0xffffffffffffffff 0xffffffffffffffff

def z915 : W := mkw 0x5182a26740000000 0xa8c15133a0000000 0x3183e3e7f0000001 0x98c1f1f3f8000000

def z916 : W := mkw 0x607d5d1ea0000000 0xb03eae8f50000000 0x417f1f9e70000000 0xa0bf8fcf38000000

def z917 : W := mkw 0x41d803540b200000 0x20ec01aa05900000 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z918 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xfff31ff9ffce3fcf 0xfff98ffcffe71fe7

def z919 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x718fe3fff0000001 0xb8c7f1fff8000000

def z920 : W := mkw 0x018280801e0b0408 0x00c140400f058204 0xab83e0000e0fc40f 0xd5c1f0000707e207

def z921 : W := mkw 0x5010237760000000 0xa80811bbb0000000 0x000003e670000000 0x000001f338000000

def z922 : W := mkw 0x041001900f6006a0 0x020800c807b00350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z923 : W := mkw 0x7037ff7fe0000000 0xb81bffbff0000000 0x2003ff81f0000000 0x1001ffc0f8000000

def z924 : W := mkw 0x0182800000000000 0x00c1400000000000 0x3183e381f0000001 0x98c1f1c0f8000000

def z925 : W := mkw 0x75ffff7fe04000a0 0xbaffffbff0200050 0x71fffffff00000f1 0xb8fffffff8000078

def z926 : W := mkw 0x0048000001200000 0x0024000000900000 0xd4fc007e03f007f1 0x6a7e003f01f803f8

def z927 : W := mkw 0x79ffff7fea090200 0xbcffffbff5048100 0x71fffffff0000001 0xb8fffffff8000000

def z928 : W := mkw 0x1000266bc0000000 0x08001335e0000000 0x100003fff0000000 0x080001fff8000000

def z929 : W := mkw 0x31a7fe6be0000000 0x98d3ff35f0000000 0x2103ff81f0000000 0x9081ffc0f8000000

def z930 : W := mkw 0x21ffdd18a0109842 0x10ffee8c50084c21 0xf7ffff99f231fccf 0xfbffffccf918fe67

def z931 : W := mkw 0x71ffff7fe0004104 0xb8ffffbff0002082 0x71fffffff201c301 0xb8fffffff900e180

def z932 : W := mkw 0xadefd8801ffff7ac 0x56f7ec400ffffbd6 0xeffffc000fffffff 0xf7fffe0007ffffff

def z933 : W := mkw 0xb827fc2bd09ff95e 0x5c13fe15e84ffcaf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z934 : W := mkw 0x51d8277fe0000000 0xa8ec13bff0000000 0x108c03fff0000000 0x084601fff8000000

def z935 : W := mkw 0x0a00008014c66fce 0x050000400a6337e7 0x8e0000000dce3fce 0x4700000006e71fe7

def z936 : W := mkw 0x45d803540b6002a0 0x22ec01aa05b00150 0xd4fc007e03f007f1 0x6a7e003f01f803f8

def z937 : W := mkw 0x1002a26140000000 0x08015130a0000000 0x3003e3e1f0000000 0x1801f1f0f8000000

def z938 : W := mkw 0x02311518a0c42080 0x01188a8c50621040 0x71731f99f1c00001 0xb8b98fccf8e00000

def z939 : W := mkw 0x71deef7fe010d956 0xb8ef77bff0086cab 0xf68cfffff231ffff 0x7b467ffff918ffff

def z940 : W := mkw 0x0000008014020408 0x000000400a010204 0x080000000c0e0000 0x0400000006070000

def z941 : W := mkw 0x0200008014420cca 0x010000400a210665 0x8c0000000dc004ce 0x4600000006e00267

def z942 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xeffffc660ffffb31 0xf7fffe3307fffd98

def z943 : W := mkw 0x3037fd3be010d956 0x981bfe9df0086cab 0xf773ff99f001fccf 0xfbb9ffccf800fe67

def z944 : W := mkw 0x06311598b4c62eea 0x03188acc5a631775 0xff731f99fdce3fff 0xffb98fccfee71fff

def z945 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x2373ff81f001f80e 0x91b9ffc0f800fc07

def z946 : W := mkw 0x0000000000000000 0x0000000000000000 0xbb030381fc0e0001 0xdd8181c0fe070000

def z947 : W := mkw 0x0ba390801ecf6fce 0x05d1c8400f67b7e7 0xeff3fc000fcfffcf 0xf7f9fe0007e7ffe7

def z948 : W := mkw 0x5192835460000000 0xa8c941aa30000000 0x0103038070000000 0x808181c038000000

def z949 : W := mkw 0x0c0020a11f6b47ac 0x060010508fb5a3d6 0xfe8ce07f8fffc7ff 0x7f46703fc7ffe3ff

def z950 : W := mkw 0x51daa77fe0000000 0xa8ed53bff0000000 0x71ffe3fff0000001 0xb8fff1fff8000000

def z951 : W := mkw 0x31a7fe6be010d956 0x98d3ff35f0086cab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z952 : W := mkw 0x71ffdb5460109000 0xb8ffedaa30084800 0xe7ffff807231f801 0xf3ffffc03918fc00

def z953 : W := mkw 0x51d8035460000000 0xa8ec01aa30000000 0x0170038070000000 0x80b801c038000000

def z954 : W := mkw 0x71ffff7fe0004956 0xb8ffffbff00024ab 0xf3fffffff201c7ff 0xf9fffffff900e3ff

def z955 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0xf58fe3fff23007f1 0xfac7f1fff91803f8

def z956 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x0880e0600e0fc300 0x044070300707e180

def z957 : W := mkw 0x02311518a0842842 0x01188a8c50421421 0x71731f99f0003801 0xb8b98fccf8001c00

def z958 : W := mkw 0x31effe6be0000000 0x98f7ff35f0000000 0x71ffffe1f0000001 0xb8fffff0f8000000

def z959 : W := mkw 0x29efd8801e0b470c 0x14f7ec400f05a386 0xebfffc000e0fc70f 0xf5fffe000707e387

def z960 : W := mkw 0xf9ceea674b39d304 0xfce77533a59ce982 0x008ce0660231c300 0x004670330118e180

def z961 : W := mkw 0x020000801fe62cca 0x010000400ff31665 0x8e0000000ffe3cce 0x4700000007ff1e67

def z962 : W := mkw 0x00311518a0842842 0x00188a8c50421421 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z963 : W := mkw 0x50357f7fe0000000 0xa81abfbff0000000 0x71fffffff0000001 0xb8fffffff8000000

def z964 : W := mkw 0x0010011020000000 0x0008008810000000 0x0000038070000000 0x000001c038000000

def z965 : W := mkw 0x71ffff7feb30d956 0xb8ffffbff5986cab 0xfffffffffff1ffff 0xfffffffffff8ffff

def z966 : W := mkw 0x0010011000000000 0x0008008800000000 0x71730399f0000001 0xb8b981ccf8000000

def z967 : W := mkw 0x0200008014c62488 0x010000400a631244 0x8a0000000dce040e 0x4500000006e70207

def z968 : W := mkw 0x81cc48000bbdb000 0x40e6240005ded800 0xeffcfc000ffff801 0xf7fe7e0007fffc00

def z969 : W := mkw 0x00028080140b0408 0x000140400a058204 0xbb03e381fc0fc40f 0xdd81f1c0fe07e207

def z970 : W := mkw 0x0c046cab9f7bdffe 0x06023655cfbdefff 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z971 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x417f039e70000000 0xa0bf81cf38000000

def z972 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xab83e381fe0fc00f 0xd5c1f1c0ff07e007

def z973 : W := mkw 0x79fb93546a090200 0xbcfdc9aa35048100 0x0173038070000000 0x80b981c038000000

def z974 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x61731f8070000001 0xb0b98fc038000000

def z975 : W := mkw 0xe437dbd404ddb6a0 0x721bedea026edb50 0x3203fffe000ffff0 0x1901ffff0007fff8

def z976 : W := mkw 0x71fbb77fe0000000 0xb8fddbbff0000000 0x51ff03fff0000001 0xa8ff81fff8000000

def z977 : W := mkw 0x71ceea674010d114 0xb8e77533a008688a 0xb38fe3e7f231c73f 0xd9c7f1f3f918e39f

def z978 : W := mkw 0x0000048894020c4a 0x000002444a010625 0xfe001c198c0e3ccf 0x7f000e0cc6071e67

def z979 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x3080e3fff0000001 0x184071fff8000000

def z980 : W := mkw 0x180022e15e0b470c 0x0c001170af05a386 0x8a0000600e0fc70e 0x450000300707e387

def z981 : W := mkw 0x0000040880000000 0x0000020440000000 0x71031f99f0000001 0xb8818fccf8000000

def z982 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xc68cfc7e0231fffe 0x63467e3f0118ffff

def z983 : W := mkw 0x8c0000801ffff7ac 0x460000400ffffbd6 0x8e0000000ffffffe 0x4700000007ffffff

def z984 : W := mkw 0x75ffff7fe16000a0 0xbaffffbff0b00050 0x71fffffff1c00001 0xb8fffffff8e00000

def z985 : W := mkw 0x06046cab9ff6fffe 0x03023655cffb7fff 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z986 : W := mkw 0x080000801e0b4f5e 0x040000400f05a7af 0x8a0000000e0fc7fe 0x450000000707e3ff

def z987 : W := mkw 0x00311518a0842000 0x00188a8c50421000 0x75731f99f1c03801 0xbab98fccf8e01c00

def z988 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x9a8000600e0fc70f 0x4d4000300707e387

def z989 : W := mkw 0x51daa37540004104 0x28ed51baa0002082 0xf7ffe3fff231c7ff 0xfbfff1fff918e3ff

def z990 : W := mkw 0x000020a11402450c 0x000010508a012286 0xba80e0618e0fc70f 0x5d407030c707e387

def z991 : W := mkw 0xa227fc2bb09ff95e 0x5113fe15d84ffcaf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z992 : W := mkw 0x1186ee6bca199000 0x08c37735e50cc800 0xff8ffffffe3ff801 0xffc7ffffff1ffc00

def z993 : W := mkw 0x45d80354016000a0 0x22ec01aa00b00050 0xd5fc03fe03f007f1 0xeafe01ff01f803f8

def z994 : W := mkw 0x4631159cb4c62cea 0x23188ace5a631675 0xff731f9ffdce3cff 0xffb98fcffee71e7f

def z995 : W := mkw 0x000000801412dd5e 0x000000400a096eaf 0x8e0000000e3ffffe 0x47000000071fffff

def z996 : W := mkw 0xfdceea654b39d324 0x7ee77532a59ce992 0x008ce0660231c330 0x004670330118e198

def z997 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x508c03fff0000001 0x284601fff8000000

def z998 : W := mkw 0x41f9175ca0000000 0x20fc8bae50000000 0x71731f99f0000001 0xb8b98fccf8000000

def z999 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x01ff03e670000000 0x80ff81f338000000

def z1000 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x71fffffff00007f1 0xb8fffffff80003f8

def z1001 : W := mkw 0x75ffff7feb200220 0xbaffffbff5900110 0xf5fffffff23007f1 0xfafffffff91803f8

def z1002 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xffff03fe0ffe07f1 0xffff81ff07ff03f8

def z1003 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x308ffffff0000000 0x1847fffff8000000

def z1004 : W := mkw 0x098002c01e0b470c 0x04c001600f05a386 0x8a8000600e0fc70e 0x454000300707e387

def z1005 : W := mkw 0x01b39518aa090000 0x00d9ca8c55048000 0xfbf3ff99fe0fc001 0xfdf9ffccff07e000

def z1006 : W := mkw 0xa1efda400bbdb000 0x50f7ed2005ded800 0xffffffe00ffff801 0xfffffff007fffc00

def z1007 : W := mkw 0x1a27fc2bf09ff95e 0x0d13fe15f84ffcaf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z1008 : W := mkw 0x0a0000801ecf678c 0x050000400f67b3c6 0x8a0000000fcfc70e 0x4500000007e7e387

def z1009 : W := mkw 0x61fd5f5ea0000000 0xb0feafaf50000000 0x71ff1ffff0000001 0xb8ff8ffff8000000

def z1010 : W := mkw 0xa1fb9518abad2000 0x50fdca8c55d69000 0x79731f99fdce0001 0xbcb98fccfee70000

def z1011 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x3b03e3e1fc0fc70e 0x9d81f1f0fe07e387

def z1012 : W := mkw 0x79ffff7fea19d314 0xbcffffbff50ce98a 0x71fffffff231c331 0xb8fffffff918e198

def z1013 : W := mkw 0x71ffff7fe0000842 0xb8ffffbff0000421 0xf7fffffff2303fff 0xfbfffffff9181fff

def z1014 : W := mkw 0x098000801e0b470c 0x04c000400f05a386 0x8b8000000e0fc70f 0xc5c000000707e387

def z1015 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x0080e0600201c70e 0x004070300100e387

def z1016 : W := mkw 0x5192a37540000000 0x28c951baa0000000 0x3183e3fff0000001 0x98c1f1fff8000000

def z1017 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x080000000dce04ce 0x0400000006e70267

def z1018 : W := mkw 0x71ffff7fe0004104 0xb8ffffbff0002082 0xf7fffffff231c7ff 0xfbfffffff918e3ff

def z1019 : W := mkw 0x1186ea634010d114 0x08c37531a008688a 0x318fe3e7f231c331 0x98c7f1f3f918e198

def z1020 : W := mkw 0x51da835440000000 0x28ed41aa20000000 0x0173038070000000 0x80b981c038000000

def z1021 : W := mkw 0x2037dd18a0000000 0x101bee8c50000000 0x7173ff99f0000001 0xb8b9ffccf8000000

def z1022 : W := mkw 0x0221108014c62488 0x011088400a631244 0x097300000dce0000 0x84b9800006e70000

def z1023 : W := mkw 0xf1ffff7fe1b4b852 0xf8ffffbff0da5c29 0x75fffffff1f038f1 0xbafffffff8f81c78

def z1024 : W := mkw 0x018280000a090000 0x00c1400005048000 0xbb83e381fe0fc001 0xddc1f1c0ff07e000

def z1025 : W := mkw 0x1802a2e15e0b470c 0x0c015170af05a386 0xba03e3e1fe0fc70e 0x5d01f1f0ff07e387

def z1026 : W := mkw 0x080000801e0b4f4e 0x040000400f05a7a7 0x8e0000000e0fffce 0x470000000707ffe7

def z1027 : W := mkw 0x71deef7fe010d956 0xb8ef77bff0086cab 0x108ce3fff231c7fe 0x084671fff918e3ff

def z1028 : W := mkw 0xf1fb935461a42000 0xf8fdc9aa30d21000 0x0173038071c00000 0x80b981c038e00000

def z1029 : W := mkw 0x71fffb7560000000 0xb8fffdbab0000000 0x71ffffe1f0000001 0xb8fffff0f8000000

def z1030 : W := mkw 0x521027fff4424dde 0xa90813fffa2126ef 0x100003fff00007fe 0x080001fff80003ff

def z1031 : W := mkw 0x00046c2b80000000 0x00023615c0000000 0x718ffffff0000001 0xb8c7fffff8000000

def z1032 : W := mkw 0x627d5d9eb4c62cca 0xb13eaecf5a631665 0xce7c1c1e0dce3cce 0x673e0e0f06e71e67

def z1033 : W := mkw 0x71fb975ce0000000 0xb8fdcbae70000000 0x71ff1ffff0000001 0xb8ff8ffff8000000

def z1034 : W := mkw 0x0200008014d6bcda 0x010000400a6b5e6d 0x8e0000000dfe3cfe 0x4700000006ff1e7f

def z1035 : W := mkw 0x5231377fe0c428c2 0xa9189bbff0621461 0x54701ffff1c038c0 0x2a380ffff8e01c60

def z1036 : W := mkw 0x55d8277feb200220 0xaaec13bff5900110 0x108c03fff2300330 0x084601fff9180198

def z1037 : W := mkw 0x5196ef7fe0000000 0xa8cb77bff0000000 0x718ffffff0000001 0xb8c7fffff8000000

def z1038 : W := mkw 0x02211488b4862c4a 0x01108a445a431625 0xff731f81fdce3c0f 0xffb98fc0fee71e07

def z1039 : W := mkw 0x44580194056004a0 0x222c00ca02b00250 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1040 : W := mkw 0x820000801fffb488 0x410000400fffda44 0x8e0000000ffff800 0x4700000007fffc00

def z1041 : W := mkw 0x1802a0a15e0b470c 0x0c015050af05a386 0xbb03e381fe0fc70f 0xdd81f1c0ff07e387

def z1042 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xef731f81fdce380f 0xf7b98fc0fee71c07

def z1043 : W := mkw 0x01b39518a0000000 0x00d9ca8c50000000 0x71f3ff99f0000001 0xb8f9ffccf8000000

def z1044 : W := mkw 0x51d8237540000000 0x28ec11baa0000000 0x51fc03fff0000001 0xa8fe01fff8000000

def z1045 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x2b73ff81fdcff800 0x95b9ffc0fee7fc00

def z1046 : W := mkw 0x51dc6f7fe0000000 0xa8ee37bff0000000 0x71fcfffff0000001 0xb8fe7ffff8000000

def z1047 : W := mkw 0x00357d3ba0000000 0x001abe9dd0000000 0x7173ff99f0000001 0xb8b9ffccf8000000

def z1048 : W := mkw 0x880468a11fbff70c 0x440234508fdffb86 0xfe8cfc618fffff0f 0x7f467e30c7ffff87

def z1049 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x3283e3e1f20fc70e 0x1941f1f0f907e387

def z1050 : W := mkw 0x1182a2614a000000 0x08c15130a5000000 0xb983e3e1fe000001 0xdcc1f1f0ff000000

def z1051 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xeffffc000ffffff1 0xf7fffe0007fffff8

def z1052 : W := mkw 0x73fb975ce0c428c2 0xb9fdcbae70621461 0x45731f9871c038c0 0xa2b98fcc38e01c60

def z1053 : W := mkw 0x080280801e0b470c 0x040140400f05a386 0xaa03e0000e0fc70e 0x5501f0000707e387

def z1054 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x110303e1f0000000 0x888181f0f8000000

def z1055 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0xbb83e3e1fe0fc301 0xddc1f1f0ff07e180

def z1056 : W := mkw 0x71b7ff7fe0000000 0xb8dbffbff0000000 0x3183fffff0000001 0x98c1fffff8000000

def z1057 : W := mkw 0xf1ffff7fe1309000 0xf8ffffbff0984800 0x71fffffff0300001 0xb8fffffff8180000

def z1058 : W := mkw 0x71deef7fe0000000 0xb8ef77bff0000000 0x51fce3fff0000001 0xa8fe71fff8000000

def z1059 : W := mkw 0x4dd803d41f6b06a8 0x26ec01ea0fb58354 0xddfc03fe0ffe07f1 0xeefe01ff07ff03f8

def z1060 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xab03e381fe0fc70e 0xd581f1c0ff07e387

def z1061 : W := mkw 0x71fb935460842000 0xb8fdc9aa30421000 0xef731f807dce3801 0xf7b98fc03ee71c00

def z1062 : W := mkw 0x021025b9b4424dce 0x010812dcda2126e7 0x100003f9f00007ce 0x080001fcf80003e7

def z1063 : W := mkw 0x71ffdf5ee0000000 0xb8ffefaf70000000 0x01731f8070000000 0x80b98fc038000000

def z1064 : W := mkw 0x02311518b086284a 0x01188a8c58431425 0xff731f99fdce380f 0xffb98fccfee71c07

def z1065 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xee001c000dce3ccf 0x77000e0006e71e67

def z1066 : W := mkw 0x5010277fe0000842 0xa80813bff0000421 0x100003fff00004ce 0x080001fff8000267

def z1067 : W := mkw 0x00311518a0000842 0x00188a8c50000421 0x71731f99f00004cf 0xb8b98fccf8000267

def z1068 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xfb731f99fc0e0001 0xfdb98fccfe070000

def z1069 : W := mkw 0x0200008014d6fdde 0x010000400a6b7eef 0x8e0000000dcffcce 0x4700000006e7fe67

def z1070 : W := mkw 0x1982a261500b410c 0x0cc15130a805a086 0x2303e381f00fc00e 0x9181f1c0f807e007

def z1071 : W := mkw 0x50357f7fe010d956 0xa81abfbff0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1072 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x11f303e070000001 0x88f981f038000000

def z1073 : W := mkw 0x71ffff7fe0000852 0xb8ffffbff0000429 0x71fffffff00000f1 0xb8fffffff8000078

def z1074 : W := mkw 0x0221108014c62488 0x011088400a631244 0xef731c000dce3801 0xf7b98e0006e71c00

def z1075 : W := mkw 0xf1fffb776bbdb000 0xf8fffdbbb5ded800 0x09ffe3e67fffc000 0x84fff1f33fffe000

def z1076 : W := mkw 0x020468a314d6fdde 0x010234518a6b7eef 0x8e8ce0660ffffffe 0x4746703307ffffff

def z1077 : W := mkw 0x1186ea6340000000 0x08c37531a0000000 0x318fe3e7f0000001 0x98c7f1f3f8000000

def z1078 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xde0000180dce3ccf 0x6f00000c06e71e67

def z1079 : W := mkw 0x5010277fe0004956 0xa80813bff00024ab 0x100003fff000000e 0x080001fff8000007

def z1080 : W := mkw 0x080020a11e0b470c 0x040010508f05a386 0x8a80e0600e0fc70e 0x454070300707e387

def z1081 : W := mkw 0x5810277fe0004304 0xac0813bff0002182 0x100003fff0000300 0x080001fff8000180

def z1082 : W := mkw 0x71fd7f7fe0000000 0xb8febfbff0000000 0x51fc1ffff0000001 0xa8fe0ffff8000000

def z1083 : W := mkw 0xa9eb90801faf2608 0x54f5c8400fd79304 0x097300000dce0000 0x84b9800006e70000

def z1084 : W := mkw 0xf037ff7fe09db000 0xf81bffbff04ed800 0x3203fffff00ff800 0x1901fffff807fc00

def z1085 : W := mkw 0x080024ab94024f5e 0x04001255ca0127af 0x1000007f800007fe 0x0800003fc00003ff

def z1086 : W := mkw 0x5210277fe04008c2 0xa90813bff0200461 0x100003fff00000c0 0x080001fff8000060

def z1087 : W := mkw 0xf9ffff7feb39d304 0xfcffffbff59ce982 0x71fffffff231c301 0xb8fffffff918e180

def z1088 : W := mkw 0x88046cab9fbfff5e 0x44023655cfdfffaf 0xfe8cfc7f8fffffff 0x7f467e3fc7ffffff

def z1089 : W := mkw 0x02357d3ba0d4b8d2 0x011abe9dd06a5c69 0x75fffffff1f038f1 0xbafffffff8f81c78

def z1090 : W := mkw 0x55d803d46f6006a0 0xaaec01ea37b00350 0xddfc03fe7ff007f1 0xeefe01ff3ff803f8

def z1091 : W := mkw 0x00100518a0000000 0x0008028c50000000 0x70001f99f0000001 0x38000fccf8000000

def z1092 : W := mkw 0x71ffff7fe0004946 0xb8ffffbff00024a3 0xf7fffffff201ffcf 0xfbfffffff900ffe7

def z1093 : W := mkw 0xf1ffff7fe0199000 0xf8ffffbff00cc800 0x71fffffff001c001 0xb8fffffff800e000

def z1094 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf1fffffff2000701 0xf8fffffff9000380

def z1095 : W := mkw 0x4031175ca0000000 0x20188bae50000000 0x71731ffff0000001 0xb8b98ffff8000000

def z1096 : W := mkw 0xa9efd8801fbfb608 0x54f7ec400fdfdb04 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1097 : W := mkw 0x41f9135420000000 0x20fc89aa10000000 0x51ff03fe70000001 0xa8ff81ff38000000

def z1098 : W := mkw 0x11a3b26140000000 0x08d1d930a0000000 0x71f3ffe1f0000001 0xb8f9fff0f8000000

def z1099 : W := mkw 0x11caa26140000000 0x08e55130a0000000 0x71ffe3e1f0000001 0xb8fff1f0f8000000

def z1100 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xabf3fc000fcff801 0xd5f9fe0007e7fc00

def z1101 : W := mkw 0x45d803540b6002a0 0x22ec01aa05b00150 0xcdfc007e0ff003f1 0xe6fe003f07f801f8

def z1102 : W := mkw 0x0031119014c62488 0x001888c80a631244 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z1103 : W := mkw 0x71fffb7760000000 0xb8fffdbbb0000000 0x51ffe3fe70000001 0xa8fff1ff38000000

def z1104 : W := mkw 0x45d803540b6002a0 0x22ec01aa05b00150 0x55fc03fe03f003f1 0xaafe01ff01f801f8

def z1105 : W := mkw 0x198282c05e0b470c 0x0cc141602f05a386 0x8a0000000e0fc70e 0x450000000707e387

def z1106 : W := mkw 0x73ffff7fe0842842 0xb9ffffbff0421421 0x71fffffff0003801 0xb8fffffff8001c00

def z1107 : W := mkw 0x5dceea674b39d334 0x2ee77533a59ce99a 0x008ce0660231c330 0x004670330118e198

def z1108 : W := mkw 0x0800008014020608 0x040000400a010304 0x0000000000000000 0x0000000000000000

def z1109 : W := mkw 0x0c000080144247ac 0x060000400a2123d6 0x00000000000007fe 0x00000000000003ff

def z1110 : W := mkw 0x00313539a0004104 0x00189a9cd0002082 0xf3f3fff9f201c70f 0xf9f9fffcf900e387

def z1111 : W := mkw 0x002558000094b000 0x0012ac00004a5800 0xef73fc000dcff801 0xf7b9fe0006e7fc00

def z1112 : W := mkw 0xf1ceea674b39d114 0xf8e77533a59ce88a 0x008ce0660231c330 0x004670330118e198

def z1113 : W := mkw 0x8200008014dfbcca 0x410000400a6fde65 0x8e0000000dcffcce 0x4700000006e7fe67

def z1114 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x8e0000000ffe3ffe 0x4700000007ff1fff

def z1115 : W := mkw 0x01cec8000b399000 0x00e76400059cc800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1116 : W := mkw 0x01c802c00f200600 0x00e4016007900300 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1117 : W := mkw 0x707d5f5ee0000000 0xb83eafaf70000000 0x407c1f9e70000000 0x203e0fcf38000000

def z1118 : W := mkw 0x0010253ba0004956 0x0008129dd00024ab 0x100003fff00007fe 0x080001fff80003ff

def z1119 : W := mkw 0x45da83d40f6006a0 0x22ed41ea07b00350 0xfdffe3fe0ff007f1 0xfefff1ff07f803f8

def z1120 : W := mkw 0x080004889e0b4f4e 0x040002444f05a7a7 0xfe001c198e0fffcf 0x7f000e0cc707ffe7

def z1121 : W := mkw 0x5010277fe0000842 0xa80813bff0000421 0xf6001ffff0003ccf 0x7b000ffff8001e67

def z1122 : W := mkw 0x44580114016000a0 0x222c008a00b00050 0x547c007e01f007f0 0x2a3e003f00f803f8

def z1123 : W := mkw 0x13b3b779e0c428c2 0x09d9dbbcf0621461 0x75f3fff9f1c038c1 0xbaf9fffcf8e01c60

def z1124 : W := mkw 0xf1ffff7fe1b4b000 0xf8ffffbff0da5800 0xfffffffffdfe3801 0xfffffffffeff1c00

def z1125 : W := mkw 0x098280801e0b0608 0x04c140400f058304 0x090300000c0e0000 0x8481800006070000

def z1126 : W := mkw 0x00311598b4862408 0x00188acc5a431204 0xff731f99fdce3c0f 0xffb98fccfee71e07

def z1127 : W := mkw 0x71ceea6740000000 0xb8e77533a0000000 0x108ce3e7f0000000 0x084671f3f8000000

def z1128 : W := mkw 0x71ffff7fe0004956 0xb8ffffbff00024ab 0xf5fffffff23007ff 0xfafffffff91803ff

def z1129 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0x0183e3e070000000 0x80c1f1f038000000

def z1130 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0xb383e3e1f201c70f 0xd9c1f1f0f900e387

def z1131 : W := mkw 0x71ffff7fe0004104 0xb8ffffbff0002082 0x71fffffff000070f 0xb8fffffff8000387

def z1132 : W := mkw 0xf1ffdf5eebbdb000 0xf8ffefaf75ded800 0x4d7f1f9e7dfe3800 0xa6bf8fcf3eff1c00

def z1133 : W := mkw 0x0a311598becf6fce 0x05188acc5f67b7e7 0xce701c180fcfffce 0x67380e0c07e7ffe7

def z1134 : W := mkw 0x71fbb77de0000000 0xb8fddbbef0000000 0x71f3fff9f0000001 0xb8f9fffcf8000000

def z1135 : W := mkw 0x51deef7fc0000000 0x28ef77bfe0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1136 : W := mkw 0x41f9135420000000 0x20fc89aa10000000 0x0173038070000000 0x80b981c038000000

def z1137 : W := mkw 0x3027fc2be0000000 0x9813fe15f0000000 0x3103ff81f0000001 0x9881ffc0f8000000

def z1138 : W := mkw 0x1802a2e1540b470c 0x0c015170aa05a386 0xbb03e3e1fc0fc70f 0xdd81f1f0fe07e387

def z1139 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xbe0000018dce3ccf 0x5f000000c6e71e67

def z1140 : W := mkw 0x71ffdf5ee0109852 0xb8ffefaf70084c29 0x457f1f9e703038f0 0xa2bf8fcf38181c78

def z1141 : W := mkw 0x75fb93546b200220 0xbafdc9aa35900110 0x0173038070000000 0x80b981c038000000

def z1142 : W := mkw 0x0231119034c62cca 0x011888c81a631665 0x8e7000000dce3cce 0x4738000006e71e67

def z1143 : W := mkw 0x71ffff7feb290000 0xb8ffffbff5948000 0xffffffffffffc001 0xffffffffffffe000

def z1144 : W := mkw 0xf1fb9354608d2000 0xf8fdc9aa30469000 0x01730380700e0000 0x80b981c038070000

def z1145 : W := mkw 0x19caa2e15f2b470c 0x0ce55170af95a386 0xbbf3e3e1ffcfc70f 0xddf9f1f0ffe7e387

def z1146 : W := mkw 0x5031377fe0000000 0xa8189bbff0000000 0x30031ffff0000000 0x18018ffff8000000

def z1147 : W := mkw 0x180022e15402470c 0x0c001170aa012386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1148 : W := mkw 0x880000801fbfff5e 0x440000400fdfffaf 0x8e0000000ffffffe 0x4700000007ffffff

def z1149 : W := mkw 0x7033b77fe0000000 0xb819dbbff0000000 0x100303fff0000000 0x080181fff8000000

def z1150 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x75fffffff03000f1 0xbafffffff8180078

def z1151 : W := mkw 0x75ffff7feb6002a0 0xbaffffbff5b00150 0x75fffffff3f003f1 0xbafffffff9f801f8

def z1152 : W := mkw 0xf9ffff7febbdf304 0xfcffffbff5def982 0xfffffffffffffb01 0xfffffffffffffd80

def z1153 : W := mkw 0x1982a2e1540b470c 0x0cc15170aa05a386 0x3383e3e1f00fc70f 0x99c1f1f0f807e387

def z1154 : W := mkw 0x7079377fe0000000 0xb83c9bbff0000000 0x107003fff0000000 0x083801fff8000000

def z1155 : W := mkw 0x10102779e0000000 0x080813bcf0000000 0x100003f9f0000000 0x080001fcf8000000

def z1156 : W := mkw 0xf1ffff7fe09db000 0xf8ffffbff04ed800 0xfffffffffdcff801 0xfffffffffee7fc00

def z1157 : W := mkw 0x07e910801fe62eea 0x03f488400ff31775 0xefff1c000ffe3fff 0xf7ff8e0007ff1fff

def z1158 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x21f3e38070000001 0x90f9f1c038000000

def z1159 : W := mkw 0x1986ee6bca19d314 0x0cc37735e50ce98a 0x718ffffff231c331 0xb8c7fffff918e198

def z1160 : W := mkw 0xf1effa674bbdb000 0xf8f7fd33a5ded800 0xffffffe7fffff801 0xfffffff3fffffc00

def z1161 : W := mkw 0xb1fffd3bebbdb000 0xd8fffe9df5ded800 0xffffff99fffff801 0xffffffccfffffc00

def z1162 : W := mkw 0x1182a66be0000000 0x88c15335f0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z1163 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xf3731f99f000040f 0xf9b98fccf8000207

def z1164 : W := mkw 0x00146d3ba0000000 0x000a369dd0000000 0x708cfffff0000001 0x38467ffff8000000

def z1165 : W := mkw 0x01ed58000bb4b000 0x00f6ac0005da5800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1166 : W := mkw 0x41d8035400000000 0x20ec01aa00000000 0x71ff03fff0000001 0xb8ff81fff8000000

def z1167 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xff7f1f9ffdfe3cff 0xffbf8fcffeff1e7f

def z1168 : W := mkw 0x71ffdb5460000000 0xb8ffedaa30000000 0x71fffffe70000001 0xb8ffffff38000000

def z1169 : W := mkw 0x1802a2e1540b470c 0x0c015170aa05a386 0xb283e3e1f20fc70f 0x5941f1f0f907e387

def z1170 : W := mkw 0x71fb935460842000 0xb8fdc9aa30421000 0x097303807dce0000 0x84b981c03ee70000

def z1171 : W := mkw 0x080020a11e0b470c 0x040010508f05a386 0x9a0000618e0fc70e 0x4d000030c707e387

def z1172 : W := mkw 0x02257c2ba094f956 0x0112be15d04a7cab 0x2200fc018001f80e 0x11007e00c000fc07

def z1173 : W := mkw 0x1031353be0000000 0x88189a9df0000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1174 : W := mkw 0xf1fbb3756bad2000 0xf8fdd9bab5d69000 0xbbf3e3e1ffcfc001 0xddf9f1f0ffe7e000

def z1175 : W := mkw 0x1000266bc0004956 0x08001335e00024ab 0x100003fff00007fe 0x080001fff80003ff

def z1176 : W := mkw 0x0031111020842000 0x0018888810421000 0x097303807dce0000 0x84b981c03ee70000

def z1177 : W := mkw 0xa027d8000bbdb000 0x5013ec0005ded800 0xef73fc000ffff801 0xf7b9fe0007fffc00

def z1178 : W := mkw 0xf1ffff7fe09df956 0xf8ffffbff04efcab 0x73fffffff00ff80f 0xb9fffffff807fc07

def z1179 : W := mkw 0x0000000000000000 0x0000000000000000 0x10000381f0000000 0x080001c0f8000000

def z1180 : W := mkw 0x0010059894420cca 0x000802cc4a210665 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z1181 : W := mkw 0x445803d4056006a0 0x222c01ea02b00350 0xd4fc03fe03f007f1 0x6a7e01ff01f803f8

def z1182 : W := mkw 0x71ffff7fe0004956 0xb8ffffbff00024ab 0xf7fffffff0003fff 0xfbfffffff8001fff

def z1183 : W := mkw 0x020000801ec62eca 0x010000400f631765 0x8e0000000fce3fce 0x4700000007e71fe7

def z1184 : W := mkw 0x75ffff7feb30d334 0xbaffffbff598699a 0x71fffffff231c331 0xb8fffffff918e198

def z1185 : W := mkw 0x75da83d44f6006a0 0xbaed41ea27b00350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1186 : W := mkw 0x45d803d4056006a0 0x22ec01ea02b00350 0x55fc03fe01f007f1 0xaafe01ff00f803f8

def z1187 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xcf7000000dce3ccf 0xe7b8000006e71e67

def z1188 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x2b83e3e1fe0fc30e 0x95c1f1f0ff07e187

def z1189 : W := mkw 0x02355d18a0d4b8c2 0x011aae8c506a5c61 0x447c1c1801f038c0 0x223e0e0c00f81c60

def z1190 : W := mkw 0x800000801fbfb408 0x400000400fdfda04 0x8e0000000ffffc0e 0x4700000007fffe07

def z1191 : W := mkw 0xe1ffdd1eabbdb000 0xf0ffee8f55ded800 0xffffff9ffffff801 0xffffffcffffffc00

def z1192 : W := mkw 0x1802a0a15e0b470c 0x0c015050af05a386 0x8a00e0000e0fc70e 0x450070000707e387

def z1193 : W := mkw 0x79ffff7fea19db56 0xbcffffbff50cedab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1194 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x71ff1ffff0000001 0xb8ff8ffff8000000

def z1195 : W := mkw 0x021025bbb4424dde 0x010812ddda2126ef 0x10000399f00004ce 0x080001ccf8000267

def z1196 : W := mkw 0x51fbb77de0000000 0x28fddbbef0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1197 : W := mkw 0x000000801e0b0408 0x000000400f058204 0x8a0000000e0fc40e 0x450000000707e207

def z1198 : W := mkw 0x71fffb7760000000 0xb8fffdbbb0000000 0x61ffffe670000001 0xb0fffff338000000

def z1199 : W := mkw 0x31efda4040000000 0x18f7ed2020000000 0x61ffff8070000001 0xb0ffffc038000000

def z1200 : W := mkw 0xb9effa614b39d304 0x5cf7fd30a59ce982 0x71ffffe1f231c301 0xb8fffff0f918e180

def z1201 : W := mkw 0x445803d40f6006a0 0x222c01ea07b00350 0xdc7c03fe0ff007f0 0x6e3e01ff07f803f8

def z1202 : W := mkw 0xe5efda440bbdb220 0x72f7ed2205ded910 0xfffffc7e0ffffff1 0xfffffe3f07fffff8

def z1203 : W := mkw 0x1000024040000000 0x0800012020000000 0x0000038070000000 0x000001c038000000

def z1204 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x73fffffff231fb3f 0xb9fffffff918fd9f

def z1205 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x517003fff0000001 0xa8b801fff8000000

def z1206 : W := mkw 0x0c0000801f6247ac 0x060000400fb123d6 0x8c0000000ff007fe 0x4600000007f803ff

def z1207 : W := mkw 0xf1ffdb546b399000 0xf8ffedaa359cc800 0x01ffe3807231c000 0x80fff1c03918e000

def z1208 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x3173fffff0000000 0x98b9fffff8000000

def z1209 : W := mkw 0x71ffff7fea094104 0xb8ffffbff504a082 0xfbfffffffe0fc70f 0xfdffffffff07e387

def z1210 : W := mkw 0xf1ffff7fe1b4b000 0xf8ffffbff0da5800 0xf7fffffff3f1f801 0xfbfffffff9f8fc00

def z1211 : W := mkw 0x5dcaa2e55f6b47ac 0x2ee55172afb5a3d6 0x8e8ce0660fffc7fe 0x4746703307ffe3ff

def z1212 : W := mkw 0x0221108014c62cca 0x011088400a631665 0xce701c000dce3cce 0x67380e0006e71e67

def z1213 : W := mkw 0x023579b334d6f59c 0x011abcd99a6b7ace 0x09ffe3e67fffc330 0x84fff1f33fffe198

def z1214 : W := mkw 0x00311518a010d956 0x00188a8c50086cab 0xf7731f99f231ffff 0xfbb98fccf918ffff

def z1215 : W := mkw 0x3037fd3be0000000 0x981bfe9df0000000 0x3003ff99f0000000 0x1801ffccf8000000

def z1216 : W := mkw 0x098280801e0b470c 0x04c140400f05a386 0x8a80e0000e0fc70e 0x454070000707e387

def z1217 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xba80e0618e0fc70f 0x5d407030c707e387

def z1218 : W := mkw 0x118282404a090000 0x08c1412025048000 0x090303807c0e0000 0x848181c03e070000

def z1219 : W := mkw 0x02355d1aa0d4b8d2 0x011aae8d506a5c69 0x44701c1801c038c0 0x22380e0c00e01c60

def z1220 : W := mkw 0xa1fffd3babbdf956 0x50fffe9dd5defcab 0xffffffffffffffff 0xffffffffffffffff

def z1221 : W := mkw 0x038280801ecf2cca 0x01c140400f679665 0xaf83e0000fcffccf 0xd7c1f00007e7fe67

def z1222 : W := mkw 0xb1a7fe6bea9db000 0xd8d3ff35f54ed800 0xbb83ffe1fe0ff801 0xddc1fff0ff07fc00

def z1223 : W := mkw 0x1182a669c0000000 0x08c15334e0000000 0x7183fff9f0000001 0xb8c1fffcf8000000

def z1224 : W := mkw 0x0031111020842000 0x0018888810421000 0xef731f807dce3801 0xf7b98fc03ee71c00

def z1225 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x517f1ffff0000000 0xa8bf8ffff8000000

def z1226 : W := mkw 0x627d5d1ea0d4b8d2 0xb13eae8f506a5c69 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z1227 : W := mkw 0x71ffff7fe1200000 0xb8ffffbff0900000 0x75fffffff1f00001 0xbafffffff8f80000

def z1228 : W := mkw 0xf1fb975cebad2000 0xf8fdcbae75d69000 0xff731f99fdce3801 0xffb98fccfee71c00

def z1229 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf3fffffff201c001 0xf9fffffff900e000

def z1230 : W := mkw 0xb1ceea614b399000 0x58e77530a59cc800 0x318fe3e1f231c001 0x98c7f1f0f918e000

def z1231 : W := mkw 0xf1ffff7fe1a42000 0xf8ffffbff0d21000 0x71fffffff1c00001 0xb8fffffff8e00000

def z1232 : W := mkw 0x1186ee6bc0000000 0x08c37735e0000000 0x3183ffe1f0000001 0x98c1fff0f8000000

def z1233 : W := mkw 0x61ffdd1ea0000000 0xb0ffee8f50000000 0x71ffff9ff0000001 0xb8ffffcff8000000

def z1234 : W := mkw 0x5010277fe010d956 0xa80813bff0086cab 0x960003fff231fffe 0x4b0001fff918ffff

def z1235 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x50701f99f0000000 0x28380fccf8000000

def z1236 : W := mkw 0x71fb93546a090000 0xb8fdc9aa35048000 0xabf3e3807e0fc001 0xd5f9f1c03f07e000

def z1237 : W := mkw 0x00211408a0000000 0x00108a0450000000 0x31031f81f0000001 0x98818fc0f8000000

def z1238 : W := mkw 0x61ffdf5ca0000000 0x30ffefae50000000 0x71fffffff0000001 0xb8fffffff8000000

def z1239 : W := mkw 0x0c0000801f2b472c 0x060000400f95a396 0x8a0000000e3fc73e 0x45000000071fe39f

def z1240 : W := mkw 0x71ffff7feb309000 0xb8ffffbff5984800 0xfffffffffff1f801 0xfffffffffff8fc00

def z1241 : W := mkw 0x75ffff7feb200220 0xbaffffbff5900110 0x71fffffff0000001 0xb8fffffff8000000

def z1242 : W := mkw 0x1982a2e15f2b470c 0x0cc15170af95a386 0xbf83e3e1ffffc70f 0xdfc1f1f0ffffe387

def z1243 : W := mkw 0x020020a114c66dce 0x010010508a6336e7 0xbe80e0618fcfffcf 0x5f407030c7e7ffe7

def z1244 : W := mkw 0x00357d3ba094b000 0x001abe9dd04a5800 0xfffffffffffff801 0xfffffffffffffc00

def z1245 : W := mkw 0x4031151ea0000000 0xa0188a8f50000000 0x71731f9ff0000001 0xb8b98fcff8000000

def z1246 : W := mkw 0x71fbb37560000000 0xb8fdd9bab0000000 0x01f3e3e070000000 0x80f9f1f038000000

def z1247 : W := mkw 0xb1effe6bebbdb000 0xd8f7ff35f5ded800 0xffffffe1fffff801 0xfffffff0fffffc00

def z1248 : W := mkw 0x71ffff7fe0000842 0xb8ffffbff0000421 0x73fffffff000380f 0xb9fffffff8001c07

def z1249 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x7b731f99fdce380f 0xbdb98fccfee71c07

def z1250 : W := mkw 0xf1fb93546bad2000 0xf8fdc9aa35d69000 0xddff03fe7ffe0001 0xeeff81ff3fff0000

def z1251 : W := mkw 0x1802a0a1540b450c 0x0c015050aa05a286 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1252 : W := mkw 0x75ffff7fe170d9f6 0xbaffffbff0b86cfb 0xf7fffffff3f1ffff 0xfbfffffff9f8ffff

def z1253 : W := mkw 0xa9eff8a11fbff70c 0x54f7fc508fdffb86 0xfffffc618fffff0f 0xfffffe30c7ffff87

def z1254 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x548cfc7f8231fffe 0x2a467e3fc118ffff

def z1255 : W := mkw 0x31ffff79e0000000 0x18ffffbcf0000000 0x71fffff9f0000001 0xb8fffffcf8000000

def z1256 : W := mkw 0x45d803d40f6906a0 0x22ec01ea07b48350 0xdffc03fe0fffc7f1 0xeffe01ff07ffe3f8

def z1257 : W := mkw 0x0200008014c66dce 0x010000400a6336e7 0x8e0000000fcfffce 0x4700000007e7ffe7

def z1258 : W := mkw 0x1192a37140000000 0x08c951b8a0000000 0x71f3e3f9f0000001 0xb8f9f1fcf8000000

def z1259 : W := mkw 0x71ffff7fe0004104 0xb8ffffbff0002082 0x73fffffff001c00f 0xb9fffffff800e007

def z1260 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0x45731f9871c038c0 0xa2b98fcc38e01c60

def z1261 : W := mkw 0x51daa3754b290000 0x28ed51baa5948000 0xffffe3ffffffc001 0xfffff1ffffffe000

def z1262 : W := mkw 0x02044c8a94d6bcda 0x010226454a6b5e6d 0xce0c1c1e0dfe3cfe 0x67060e0f06ff1e7f

def z1263 : W := mkw 0x5000226740000000 0xa8001133a0000000 0x100003e7f0000000 0x080001f3f8000000

def z1264 : W := mkw 0xf1efda444bbdb000 0xf8f7ed2225ded800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1265 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xfe701c198dce3ccf 0x7f380e0cc6e71e67

def z1266 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xf5ff1ffff23007f1 0xfaff8ffff91803f8

def z1267 : W := mkw 0x71ffff7fe0842000 0xb8ffffbff0421000 0x79fffffffdce0001 0xbcfffffffee70000

def z1268 : W := mkw 0x1186ea6140109000 0x08c37530a0084800 0xf78fffe1f231f801 0xfbc7fff0f918fc00

def z1269 : W := mkw 0x1182a2614a090000 0x08c15130a5048000 0x3183e3e1f201c001 0x98c1f1f0f900e000

def z1270 : W := mkw 0x0a0000801ecf2eca 0x050000400f679765 0x8e0000000dce3cce 0x4700000006e71e67

def z1271 : W := mkw 0x71ca824440000000 0xb8e5412220000000 0x0103038070000000 0x808181c038000000

def z1272 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0xb383e3e1f201c001 0xd9c1f1f0f900e000

def z1273 : W := mkw 0x5012a77fe0000000 0xa80953bff0000000 0x3003e3fff0000000 0x1801f1fff8000000

def z1274 : W := mkw 0xa027d800009db000 0x5013ec00004ed800 0x2b73fc000dcff800 0x95b9fe0006e7fc00

def z1275 : W := mkw 0x0000008014020408 0x000000400a010204 0xba0000018c0e040f 0x5d000000c6070207

def z1276 : W := mkw 0x080000801e02470c 0x040000400f012386 0x880000000e00070e 0x4400000007000387

def z1277 : W := mkw 0x71fb93546010d956 0xb8fdc9aa30086cab 0x877303807231fffe 0xc3b981c03918ffff

def z1278 : W := mkw 0x8a0000801fffffce 0x450000400fffffe7 0x8e0000000fffffce 0x4700000007ffffe7

def z1279 : W := mkw 0x55caa2654b200220 0x2ae55132a5900110 0x318fe3e7f2300331 0x98c7f1f3f9180198

def z1280 : W := mkw 0xb86d7ae155b6f70c 0x5c36bd70aadb7b86 0x547c1fe1f1f03f0e 0x2a3e0ff0f8f81f87

def z1281 : W := mkw 0x0021100000000000 0x0010880000000000 0x71731f81f0000001 0xb8b98fc0f8000000

def z1282 : W := mkw 0x51d8277feb200000 0xa8ec13bff5900000 0xddfc03fffff00001 0xeefe01fffff80000

def z1283 : W := mkw 0x71ffdf5ee0000000 0xb8ffefaf70000000 0x717f1f9ff0000001 0xb8bf8fcff8000000

def z1284 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x54fc03fe03f007f0 0x2a7e01ff01f803f8

def z1285 : W := mkw 0xf1ffff7febbdb842 0xf8ffffbff5dedc21 0xfffffffffffffccf 0xfffffffffffffe67

def z1286 : W := mkw 0x08046cab9e0b470c 0x04023655cf05a386 0xfa8cfc7f8e0fc70f 0x7d467e3fc707e387

def z1287 : W := mkw 0xe07d5d1ea1b4b852 0xf03eae8f50da5c29 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z1288 : W := mkw 0x0a00008014424fce 0x050000400a2127e7 0x00000000000007ce 0x00000000000003e7

def z1289 : W := mkw 0x5992a77fea094304 0xacc953bff504a182 0x1080e3fff201c300 0x084071fff900e180

def z1290 : W := mkw 0x31ceea6140000000 0x18e77530a0000000 0x318fe3e1f0000001 0x98c7f1f0f8000000

def z1291 : W := mkw 0x79ffff7fe0094104 0xbcffffbff004a082 0x71fffffff001c001 0xb8fffffff800e000

def z1292 : W := mkw 0xa26d588015f6bcca 0x5136ac400afb5e65 0xce7c1c000dfe3cce 0x673e0e0006ff1e67

def z1293 : W := mkw 0x75ffff7feb200220 0xbaffffbff5900110 0xfdfffffffff00331 0xfefffffffff80198

def z1294 : W := mkw 0x5058277fe0000000 0xa82c13bff0000000 0x507c03fff0000000 0x283e01fff8000000

def z1295 : W := mkw 0x08046cab9412df5e 0x04023655ca096faf 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z1296 : W := mkw 0x71fffb776010d114 0xb8fffdbbb008688a 0x01ffe3e67231c330 0x80fff1f33918e198

def z1297 : W := mkw 0x41fd7f7fa0000000 0x20febfbfd0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1298 : W := mkw 0x1000226140000000 0x08001130a0000000 0x3080e3e1f0000001 0x184071f0f8000000

def z1299 : W := mkw 0x018282c01e0b0608 0x00c141600f058304 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1300 : W := mkw 0x4658019415e62cea 0x232c00ca0af31675 0xce7c001e0dfe3cfe 0x673e000f06ff1e7f

def z1301 : W := mkw 0x11a3b26140842000 0x08d1d930a0421000 0xfff3ffe1fdce3801 0xfff9fff0fee71c00

def z1302 : W := mkw 0x73ffff7fe0c428c2 0xb9ffffbff0621461 0xfffffffffdce38c1 0xfffffffffee71c60

def z1303 : W := mkw 0x0225588014d6fdde 0x0112ac400a6b7eef 0xeffffc000fffffff 0xf7fffe0007ffffff

def z1304 : W := mkw 0xe5da83d40f6906a0 0x72ed41ea07b48350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1305 : W := mkw 0x6079111420000000 0xb03c888a10000000 0x0173038070000000 0x80b981c038000000

def z1306 : W := mkw 0x00311518a0842000 0x00188a8c50421000 0x79731f99fdce0001 0xbcb98fccfee70000

def z1307 : W := mkw 0x51b3b77fe0000000 0xa8d9dbbff0000000 0x71f3fffff0000001 0xb8f9fffff8000000

def z1308 : W := mkw 0x4010075ca0000000 0x200803ae50000000 0x100003fff0000000 0x080001fff8000000

def z1309 : W := mkw 0xf1ffff7fe09db000 0xf8ffffbff04ed800 0xf7fffffff23ff801 0xfbfffffff91ffc00

def z1310 : W := mkw 0x47d803d43f6206a8 0x23ec01ea1fb10354 0xddfc03fe7ff007f1 0xeefe01ff3ff803f8

def z1311 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xeffffc1e0ffff8f1 0xf7fffe0f07fffc78

def z1312 : W := mkw 0x55da83d44f6006a0 0x2aed41ea27b00350 0xddff03fe7ff007f1 0xeeff81ff3ff803f8

def z1313 : W := mkw 0x5196ef7fe010d956 0xa8cb77bff0086cab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z1314 : W := mkw 0x0010253ba0000000 0x0008129dd0000000 0x100003fff0000000 0x080001fff8000000

def z1315 : W := mkw 0x5031377fe0004956 0xa8189bbff00024ab 0xf7731ffff0003fff 0xfbb98ffff8001fff

def z1316 : W := mkw 0x0986ecab9e1bdf5e 0x04c37655cf0defaf 0xff8ffc7f8e3fffff 0xffc7fe3fc71fffff

def z1317 : W := mkw 0x1182a2614a090000 0x08c15130a5048000 0x3983e3e1fc0e0001 0x9cc1f1f0fe070000

def z1318 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x75fffffff231fbf1 0xbafffffff918fdf8

def z1319 : W := mkw 0xf3ffff7fe1f4b8c2 0xf9ffffbff0fa5c61 0x75fffffff1f038c1 0xbafffffff8f81c60

def z1320 : W := mkw 0x1d82a2e15f6b47ac 0x0ec15170afb5a3d6 0xff8fe3ffffffc7ff 0xffc7f1ffffffe3ff

def z1321 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0xbb83e3e1fc0e0001 0xddc1f1f0fe070000

def z1322 : W := mkw 0x1d82a2e15e4b47ac 0x0ec15170af25a3d6 0xbb83e3e1fe0fc7ff 0xddc1f1f0ff07e3ff

def z1323 : W := mkw 0x51dc6f7fe010d956 0xa8ee37bff0086cab 0xf7fcfffff231ffff 0xfbfe7ffff918ffff

def z1324 : W := mkw 0x0c0000801f6b47ac 0x060000400fb5a3d6 0x8a0000000fcfc70e 0x4500000007e7e387

def z1325 : W := mkw 0x4479151ca16000a0 0x223c8a8e50b00050 0x757f1f9ff1f000f1 0xbabf8fcff8f80078

def z1326 : W := mkw 0xa27d5d98bfffbcca 0x513eaecc5fffde65 0xce7c1c180ffffcce 0x673e0e0c07fffe67

def z1327 : W := mkw 0xe5efda440bbdb220 0x72f7ed2205ded910 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1328 : W := mkw 0x0031111020000000 0x0018888810000000 0x61731f8070000001 0xb0b98fc038000000

def z1329 : W := mkw 0x880000801e9ff70c 0x440000400f4ffb86 0x8a0000000e0fff0e 0x450000000707ff87

def z1330 : W := mkw 0xa06d580001b4b000 0x5036ac0000da5800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1331 : W := mkw 0x71ffff7fea090000 0xb8ffffbff5048000 0x79fffffffc0e0001 0xbcfffffffe070000

def z1332 : W := mkw 0xf1ffff7fe08d2000 0xf8ffffbff0469000 0x71fffffff00e0001 0xb8fffffff8070000

def z1333 : W := mkw 0xf1fffb754bbdb000 0x78fffdbaa5ded800 0xfffffffffffff801 0xfffffffffffffc00

def z1334 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xff731f99fffe3fff 0xffb98fccffff1fff

def z1335 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x41ff038070000001 0xa0ff81c038000000

def z1336 : W := mkw 0x02046cab94c62cca 0x01023655ca631665 0xfe8cfc7f8dce3ccf 0x7f467e3fc6e71e67

def z1337 : W := mkw 0x5e1027fdf4424fee 0x2f0813fefa2127f7 0x100003fff00007fe 0x080001fff80003ff

def z1338 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x6bfffc000dcff801 0xb5fffe0006e7fc00

def z1339 : W := mkw 0x098280801e0b0608 0x04c140400f058304 0xab83e0000e0fc001 0xd5c1f0000707e000

def z1340 : W := mkw 0x71fb975ce0000000 0xb8fdcbae70000000 0x11730399f0000000 0x88b981ccf8000000

def z1341 : W := mkw 0x71fb975ce0000842 0xb8fdcbae70000421 0xf7731f99f0003ccf 0xfbb98fccf8001e67

def z1342 : W := mkw 0x080468a31e1bd71c 0x040234518f0deb8e 0x8a8ce0660e3fc73e 0x45467033071fe39f

def z1343 : W := mkw 0x6079151ca0000000 0xb03c8a8e50000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1344 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xfb8fe3fffe0fc70f 0xfdc7f1ffff07e387

def z1345 : W := mkw 0x00311518a0000842 0x00188a8c50000421 0x73731f99f000380f 0xb9b98fccf8001c07

def z1346 : W := mkw 0x21fb9518a0000000 0x10fdca8c50000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1347 : W := mkw 0x1182a2614a000200 0x08c15130a5000100 0x3183e3e1f2000301 0x98c1f1f0f9000180

def z1348 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xfffffc600fffff01 0xfffffe3007ffff80

def z1349 : W := mkw 0x5192a77fe0004956 0xa8c953bff00024ab 0xb383e3fff201c7ff 0xd9c1f1fff900e3ff

def z1350 : W := mkw 0xf1ffff7fe094b000 0xf8ffffbff04a5800 0x71fffffff0003801 0xb8fffffff8001c00

def z1351 : W := mkw 0x0021100000842000 0x0010880000421000 0xff731f81fdce3801 0xffb98fc0fee71c00

def z1352 : W := mkw 0x1982a26140094104 0x0cc15130a004a082 0x3183e3e1f001c001 0x98c1f1f0f800e000

def z1353 : W := mkw 0x180022e15402470c 0x0c001170aa012386 0x000000600000070e 0x0000003000000387

def z1354 : W := mkw 0x02100598b4c62cca 0x010802cc5a631665 0x8e0000180dce3cce 0x4700000c06e71e67

def z1355 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xfff3ff99ffcffccf 0xfff9ffccffe7fe67

def z1356 : W := mkw 0x71ffff7fea8d2000 0xb8ffffbff5469000 0xffffffffffcff801 0xffffffffffe7fc00

def z1357 : W := mkw 0x41fd7f7fa010d956 0x20febfbfd0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1358 : W := mkw 0x71ffff7fe0004956 0xb8ffffbff00024ab 0x71fffffff000000f 0xb8fffffff8000007

def z1359 : W := mkw 0xf1ffff7feb39d956 0xf8ffffbff59cecab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1360 : W := mkw 0x0600008014420eea 0x030000400a210775 0x00000000000007fe 0x00000000000003ff

def z1361 : W := mkw 0x0800008014024f5e 0x040000400a0127af 0x00000000000007fe 0x00000000000003ff

def z1362 : W := mkw 0x81a390000bbdb000 0x40d1c80005ded800 0xeff3fc000ffff801 0xf7f9fe0007fffc00

def z1363 : W := mkw 0x00100518a0000000 0x0008028c50000000 0x51700399f0000001 0xa8b801ccf8000000

def z1364 : W := mkw 0xa0257c2b8094f956 0x5012be15c04a7cab 0x2200fc018001f80e 0x11007e00c000fc07

def z1365 : W := mkw 0x21efd80000000000 0x10f7ec0000000000 0x71ffff81f0000001 0xb8ffffc0f8000000

def z1366 : W := mkw 0x79ffff7fe0004304 0xbcffffbff0002182 0x71fffffff0000301 0xb8fffffff8000180

def z1367 : W := mkw 0xb1effe6bcbbdf956 0x58f7ff35e5defcab 0xffffffffffffffff 0xffffffffffffffff

def z1368 : W := mkw 0x71fbb77fe0000000 0xb8fddbbff0000000 0x01730381f0000000 0x80b981c0f8000000

def z1369 : W := mkw 0xa1eb90000bad2000 0x50f5c80005d69000 0xeff3fc000fcff801 0xf7f9fe0007e7fc00

def z1370 : W := mkw 0x1182a66bc0000000 0x08c15335e0000000 0x3183e3fff0000001 0x98c1f1fff8000000

def z1371 : W := mkw 0xb1ebb2614bad2000 0x58f5d930a5d69000 0x39f3e3e1fdce0001 0x9cf9f1f0fee70000

def z1372 : W := mkw 0x11b3b779ea8d2000 0x08d9dbbcf5469000 0xfff3fff9ffcff801 0xfff9fffcffe7fc00

def z1373 : W := mkw 0x73ffff7fe04008c2 0xb9ffffbff0200461 0x71fffffff00000c1 0xb8fffffff8000060

def z1374 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xfd731f99fdc00001 0xfeb98fccfee00000

def z1375 : W := mkw 0x71ffff7fe0000842 0xb8ffffbff0000421 0x75fffffff00038c1 0xbafffffff8001c60

def z1376 : W := mkw 0x71ffff7feba42000 0xb8ffffbff5d21000 0xfffffffffffe3801 0xffffffffffff1c00

def z1377 : W := mkw 0x0200008014424dde 0x010000400a2126ef 0x00000000000007fe 0x00000000000003ff

def z1378 : W := mkw 0x71ceee6fc0000000 0xb8e77737e0000000 0x718ffffff0000001 0xb8c7fffff8000000

def z1379 : W := mkw 0xa86d58801fbff70c 0x5436ac400fdffb86 0xce7c1c000fffff0e 0x673e0e0007ffff87

def z1380 : W := mkw 0x0a0000801edfffde 0x050000400f6fffef 0x8e0000000ffffffe 0x4700000007ffffff

def z1381 : W := mkw 0x0180024000000000 0x00c0012000000000 0x318303e1f0000001 0x98c181f0f8000000

def z1382 : W := mkw 0x5010237540000000 0x280811baa0000000 0x100003fff0000000 0x080001fff8000000

def z1383 : W := mkw 0x50146f7fe0000000 0xa80a37bff0000000 0x3000fffff0000000 0x18007ffff8000000

def z1384 : W := mkw 0x71ffff7fe094f956 0xb8ffffbff04a7cab 0xffffffffffffffff 0xffffffffffffffff

def z1385 : W := mkw 0x75ffff7fe1200020 0xbaffffbff0900010 0x71fffffff0300031 0xb8fffffff8180018

def z1386 : W := mkw 0x020000801452ddde 0x010000400a296eef 0x860000000231fffe 0x430000000118ffff

def z1387 : W := mkw 0x71fb93546a090000 0xb8fdc9aa35048000 0x097303807c0e0000 0x84b981c03e070000

def z1388 : W := mkw 0x11b3935060000000 0x08d9c9a830000000 0x0173038070000000 0x80b981c038000000

def z1389 : W := mkw 0x10046e6bc010d956 0x08023735e0086cab 0xf68cfffff231ffff 0x7b467ffff918ffff

def z1390 : W := mkw 0x0021108014862408 0x001088400a431204 0xef731c000dce3c0f 0xf7b98e0006e71e07

def z1391 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0xb383e3e1f000040f 0xd9c1f1f0f8000207

def z1392 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x00000381f0000000 0x000001c0f8000000

def z1393 : W := mkw 0x7016ef7fe0000000 0xb80b77bff0000000 0x1000e3fff0000000 0x080071fff8000000

def z1394 : W := mkw 0x08000080140b450c 0x040000400a05a286 0x8a0000000c0fc40e 0x450000000607e207

def z1395 : W := mkw 0x0000008014020c4a 0x000000400a010625 0x8e0000000c0e3cce 0x4700000006071e67

def z1396 : W := mkw 0x71daa77fe0000000 0xb8ed53bff0000000 0x100003fff0000000 0x080001fff8000000

def z1397 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xef73fc000dcff801 0xf7b9fe0006e7fc00

def z1398 : W := mkw 0x0000000000000000 0x0000000000000000 0x0103038070000000 0x808181c038000000

def z1399 : W := mkw 0x50146f7fe0000000 0xa80a37bff0000000 0x500c1ffff0000000 0x28060ffff8000000

def z1400 : W := mkw 0x000000801e020608 0x000000400f010304 0x8a0000000e0e070e 0x4500000007070387

def z1401 : W := mkw 0x71ffff7fe010d114 0xb8ffffbff008688a 0xf7fffffff231fb31 0xfbfffffff918fd98

def z1402 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf5fffffff2300001 0xfafffffff9180000

def z1403 : W := mkw 0x71ffdb5660000000 0xb8ffedab30000000 0x017f038670000000 0x80bf81c338000000

def z1404 : W := mkw 0x51deef7fc010d956 0x28ef77bfe0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1405 : W := mkw 0x1186ee6bca19d956 0x08c37735e50cecab 0xff8ffffffe3fffff 0xffc7ffffff1fffff

def z1406 : W := mkw 0x71ffff7fe094b000 0xb8ffffbff04a5800 0xfffffffffffff801 0xfffffffffffffc00

def z1407 : W := mkw 0x45da83d40f6906a0 0x22ed41ea07b48350 0xddfce3fe0ff1c7f1 0xeefe71ff07f8e3f8

def z1408 : W := mkw 0x607d7d3fa0000000 0xb03ebe9fd0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1409 : W := mkw 0x0200008014c66dde 0x010000400a6336ef 0x8e0000000dce3ffe 0x4700000006e71fff

def z1410 : W := mkw 0x71deeb7740000000 0xb8ef75bba0000000 0x71ffe3fff0000001 0xb8fff1fff8000000

def z1411 : W := mkw 0x5dcaa2e55f6b47ac 0x2ee55172afb5a3d6 0xbf8fe3e7ffffc7ff 0xdfc7f1f3ffffe3ff

def z1412 : W := mkw 0xb9effa614bbdf304 0x5cf7fd30a5def982 0xffffffe1fffffb01 0xfffffff0fffffd80

def z1413 : W := mkw 0x70357f7fe0000000 0xb81abfbff0000000 0x10001ffff0000000 0x08000ffff8000000

def z1414 : W := mkw 0xf1ffff7febbdb852 0xf8ffffbff5dedc29 0xfffffffffffff8f1 0xfffffffffffffc78

def z1415 : W := mkw 0xa1ffdd18abbdb842 0x50ffee8c55dedc21 0xffffff99fffffccf 0xffffffccfffffe67

def z1416 : W := mkw 0x4079151ca0000000 0x203c8a8e50000000 0x717f1f9ff0000001 0xb8bf8fcff8000000

def z1417 : W := mkw 0x880000801fbfb608 0x440000400fdfdb04 0x8e0000000ffff800 0x4700000007fffc00

def z1418 : W := mkw 0xb1ffff79ebbdb000 0x58ffffbcf5ded800 0xfffffff9fffff801 0xfffffffcfffffc00

def z1419 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x8e0000000e3fc7fe 0x47000000071fe3ff

def z1420 : W := mkw 0xa1efd8020bbdb010 0x50f7ec0105ded808 0xeffffc060ffff831 0xf7fffe0307fffc18

def z1421 : W := mkw 0x0200048894c62cca 0x010002444a631665 0xce001c180dce3cce 0x67000e0c06e71e67

def z1422 : W := mkw 0x01f91518ab200000 0x00fc8a8c55900000 0xfdff1f99fff00001 0xfeff8fccfff80000

def z1423 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x080000000e0fc300 0x040000000707e180

def z1424 : W := mkw 0x01a7d8000a9db000 0x00d3ec00054ed800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1425 : W := mkw 0x19caa2e15f2b470c 0x0ce55170af95a386 0xbb8fe3e1fe3fc70f 0xddc7f1f0ff1fe387

def z1426 : W := mkw 0x118282404a090000 0x08c1412025048000 0xab83e3807e0fc001 0xd5c1f1c03f07e000

def z1427 : W := mkw 0x5dcaa2e55f2b472c 0x2ee55172af95a396 0xffffe3e7ffffc73f 0xfffff1f3ffffe39f

def z1428 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xfffc1ffe0ff03ff1 0xfffe0fff07f81ff8

def z1429 : W := mkw 0x71fb975ce0000000 0xb8fdcbae70000000 0x21731f81f0000000 0x90b98fc0f8000000

def z1430 : W := mkw 0xf1ffff7fe1bdb000 0xf8ffffbff0ded800 0x77fffffff1fff801 0xbbfffffff8fffc00

def z1431 : W := mkw 0x0000008014862408 0x000000400a431204 0x8e0000000dce3c0e 0x4700000006e71e07

def z1432 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf3fffffff000040f 0xf9fffffff8000207

def z1433 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xbb83e3fffe0fc7ff 0xddc1f1ffff07e3ff

def z1434 : W := mkw 0x44580354016002a0 0x222c01aa00b00150 0x447c007e01f003f0 0x223e003f00f801f8

def z1435 : W := mkw 0x1982a26140004304 0x0cc15130a0002182 0x3183e3e1f0000301 0x98c1f1f0f8000180

def z1436 : W := mkw 0xf5ffff7fe1f4b0a0 0xfaffffbff0fa5850 0x75fffffff1f038f1 0xbafffffff8f81c78

def z1437 : W := mkw 0x1182a26140000000 0x08c15130a0000000 0xb183e3e1f2000701 0xd8c1f1f0f9000380

def z1438 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0xfffcfc7f8ff1ffff 0xfffe7e3fc7f8ffff

def z1439 : W := mkw 0x79ffff7fea094304 0xbcffffbff504a182 0xfbfffffffe0fc301 0xfdffffffff07e180

def z1440 : W := mkw 0x467d5d1ea1f4b8f2 0x233eae8f50fa5c79 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z1441 : W := mkw 0x71ffff7fe0842842 0xb8ffffbff0421421 0xfffffffffdce3ccf 0xfffffffffee71e67

def z1442 : W := mkw 0xe1ffdf5cabbdb000 0x70ffefae55ded800 0xfffffffffffff801 0xfffffffffffffc00

def z1443 : W := mkw 0xf1ffff7feb399000 0xf8ffffbff59cc800 0xfdfffffffff1c001 0xfefffffffff8e000

def z1444 : W := mkw 0x71ffff7feb200000 0xb8ffffbff5900000 0x71fffffff2300001 0xb8fffffff9180000

def z1445 : W := mkw 0xf1ffff7feb399000 0xf8ffffbff59cc800 0xfbfffffffe3fc001 0xfdffffffff1fe000

def z1446 : W := mkw 0x0000040880000842 0x0000020440000421 0xf7031f99f0003ccf 0xfb818fccf8001e67

def z1447 : W := mkw 0xa3ffdd18a1f4b8c2 0x51ffee8c50fa5c61 0x75ffff99f1f038c1 0xbaffffccf8f81c60

def z1448 : W := mkw 0x060000801f620eea 0x030000400fb10775 0x8c0000000ff007fe 0x4600000007f803ff

def z1449 : W := mkw 0x11a3b669e0000000 0x08d1db34f0000000 0x3183ffe1f0000001 0x98c1fff0f8000000

def z1450 : W := mkw 0x9182a2614bbdb000 0x48c15130a5ded800 0xbf83e3e1fffff801 0xdfc1f1f0fffffc00

def z1451 : W := mkw 0x31a7fa6140000000 0x18d3fd30a0000000 0x3183ffe1f0000001 0x98c1fff0f8000000

def z1452 : W := mkw 0x45f9175cab200220 0x22fc8bae55900110 0x71ff1ffff2300331 0xb8ff8ffff9180198

def z1453 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x71fffffff231c7ff 0xb8fffffff918e3ff

def z1454 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xaf731f81fdce3cce 0xd7b98fc0fee71e67

def z1455 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xfffffc7e0ffff801 0xfffffe3f07fffc00

def z1456 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf7fffffff0003801 0xfbfffffff8001c00

def z1457 : W := mkw 0x02355d9ab4d6fdde 0x011aaecd5a6b7eef 0xce7c1c1e0ffffffe 0x673e0e0f07ffffff

def z1458 : W := mkw 0x0000202100004104 0x0000101080002082 0xb383e3e1f201c70f 0xd9c1f1f0f900e387

def z1459 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x4dfc03fe0ff003f0 0xa6fe01ff07f801f8

def z1460 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xff83e3f9fe0fc7cf 0xffc1f1fcff07e3e7

def z1461 : W := mkw 0x1182a2e15402450c 0x08c15170aa012286 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1462 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x617fff9ff0000000 0xb0bfffcff8000000

def z1463 : W := mkw 0x4dc802c41f2b472c 0x26e401620f95a396 0x8a8c00660e3fc73e 0x45460033071fe39f

def z1464 : W := mkw 0xa3efd8801ffffdde 0x51f7ec400ffffeef 0xeffffc000fffffff 0xf7fffe0007ffffff

def z1465 : W := mkw 0xa3effcab9ffffdde 0x51f7fe55cffffeef 0xfffffc7f8fffffff 0xfffffe3fc7ffffff

def z1466 : W := mkw 0xa5efd8000bbdb220 0x52f7ec0005ded910 0xeffffc000ffffb31 0xf7fffe0007fffd98

def z1467 : W := mkw 0x5031377fe0842000 0xa8189bbff0421000 0xff731ffffdce3801 0xffb98ffffee71c00

def z1468 : W := mkw 0x707d7f7fe0000000 0xb83ebfbff0000000 0x717f1ffff0000001 0xb8bf8ffff8000000

def z1469 : W := mkw 0x71fbb37560000000 0xb8fdd9bab0000000 0x71ffe3fff0000001 0xb8fff1fff8000000

def z1470 : W := mkw 0x11b3b779e0004946 0x08d9dbbcf00024a3 0xf7f3fff9f201ffcf 0xfbf9fffcf900ffe7

def z1471 : W := mkw 0x1802a2e1540b470c 0x0c015170aa05a386 0x2203e381f00fc00e 0x1101f1c0f807e007

def z1472 : W := mkw 0xf1ceea674b399000 0xf8e77533a59cc800 0xbb8fe3e7fe3fc001 0xddc7f1f3ff1fe000

def z1473 : W := mkw 0x0182a0a11e0b450c 0x00c150508f05a286 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1474 : W := mkw 0x11b39758e0000000 0x08d9cbac70000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1475 : W := mkw 0x11caa2614b200000 0x08e55130a5900000 0xfdffe3e1fff00001 0xfefff1f0fff80000

def z1476 : W := mkw 0x00355d18a0109000 0x001aae8c50084800 0xf7ffff99f231f801 0xfbffffccf918fc00

def z1477 : W := mkw 0x0200048894c62cca 0x010002444a631665 0xae001c018dce3cce 0x57000e00c6e71e67

def z1478 : W := mkw 0xa06fd80001bdb000 0x5037ec0000ded800 0xef7ffc000dfff801 0xf7bffe0006fffc00

def z1479 : W := mkw 0xb1effa6141b4b000 0x58f7fd30a0da5800 0x75ffffe1f1f03801 0xbafffff0f8f81c00

def z1480 : W := mkw 0x02357d3ba0d4f9d6 0x011abe9dd06a7ceb 0xf7fffffff3f1ffff 0xfbfffffff9f8ffff

def z1481 : W := mkw 0x21fb911020000000 0x10fdc88810000000 0x0173038070000000 0x80b981c038000000

def z1482 : W := mkw 0x0231119034c62488 0x011888c81a631244 0x087000000dce0000 0x0438000006e70000

def z1483 : W := mkw 0xa3eb90801fef2cca 0x51f5c8400ff79665 0x8f7300000dce3cce 0xc7b9800006e71e67

def z1484 : W := mkw 0x31effa614010d104 0x18f7fd30a0086882 0xf7ffffe1f231ff0f 0xfbfffff0f918ff87

def z1485 : W := mkw 0x0031353ba0004956 0x00189a9dd00024ab 0x71731ffff00007ff 0xb8b98ffff80003ff

def z1486 : W := mkw 0x5ffb93d47fef26a8 0x2ffdc9ea3ff79354 0x097303807dce0000 0x84b981c03ee70000

def z1487 : W := mkw 0x00257c2b8094f956 0x0012be15c04a7cab 0x2203fc01800ff80e 0x1101fe00c007fc07

def z1488 : W := mkw 0x11b3b37160000000 0x08d9d9b8b0000000 0x31f3e3e1f0000001 0x98f9f1f0f8000000

def z1489 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x21ffffe7f0000000 0x90fffff3f8000000

def z1490 : W := mkw 0x21fffd3ba0000000 0x10fffe9dd0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1491 : W := mkw 0x71ceea6740000000 0xb8e77533a0000000 0x018fe3e670000000 0x80c7f1f338000000

def z1492 : W := mkw 0x0031111020000000 0x0018888810000000 0x5173039870000001 0xa8b981cc38000000

def z1493 : W := mkw 0x71fffb7760000000 0xb8fffdbbb0000000 0x0173e38070000000 0x80b9f1c038000000

def z1494 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x000000000201c70e 0x000000000100e387

def z1495 : W := mkw 0x000000801402450c 0x000000400a012286 0x8a0000000e0fc70e 0x450000000707e387

def z1496 : W := mkw 0x080000801402470c 0x040000400a012386 0x820000000201c70e 0x410000000100e387

def z1497 : W := mkw 0x71fb975ee0000000 0xb8fdcbaf70000000 0x0173039e70000000 0x80b981cf38000000

def z1498 : W := mkw 0xf1fffb776bbdb000 0xf8fffdbbb5ded800 0xefffffe67ffff801 0xf7fffff33ffffc00

def z1499 : W := mkw 0x10313779e0000000 0x08189bbcf0000000 0x71731ff9f0000001 0xb8b98ffcf8000000

def z1500 : W := mkw 0x3227fc2bf096f95e 0x9913fe15f84b7caf 0x2203fc01f00ff80e 0x1101fe00f807fc07

def z1501 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x73fffffff001ffff 0xb9fffffff800ffff

def z1502 : W := mkw 0x71ffff7fe0000842 0xb8ffffbff0000421 0x71fffffff00004cf 0xb8fffffff8000267

def z1503 : W := mkw 0x75ffff7feb30db76 0xbaffffbff5986dbb 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1504 : W := mkw 0x59caa2e55e0b470c 0x2ce55172af05a386 0xbb8fe3e7fe0fc70f 0xddc7f1f3ff07e387

def z1505 : W := mkw 0x080000801e4b478c 0x040000400f25a3c6 0x8e0000000fcfc7ce 0x4700000007e7e3e7

def z1506 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xfdff03fffff007f1 0xfeff81fffff803f8

def z1507 : W := mkw 0x71fbb37560004104 0xb8fdd9bab0002082 0xb3f3e3e1f201c70f 0xd9f9f1f0f900e387

def z1508 : W := mkw 0x0200008014420cca 0x010000400a210665 0x8600000000003cce 0x4300000000001e67

def z1509 : W := mkw 0x1802a0a1540b450c 0x0c015050aa05a286 0x3203e381f00fc40e 0x1901f1c0f807e207

def z1510 : W := mkw 0x01b11758a0000000 0x00d88bac50000000 0x71f31ff9f0000001 0xb8f98ffcf8000000

def z1511 : W := mkw 0x098280801e0b470c 0x04c140400f05a386 0x8b0300000e0fc70e 0xc58180000707e387

def z1512 : W := mkw 0x5010075ce0000000 0xa80803ae70000000 0x10000399f0000000 0x080001ccf8000000

def z1513 : W := mkw 0xf1ffff7febbdf104 0xf8ffffbff5def882 0xffffffffffffff0f 0xffffffffffffff87

def z1514 : W := mkw 0xf1ffdf5eebbdb000 0xf8ffefaf75ded800 0xefffff9e7ffff801 0xf7ffffcf3ffffc00

def z1515 : W := mkw 0x47f9175ca1e428e2 0x23fc8bae50f21471 0x75ff1ffff1f038f1 0xbaff8ffff8f81c78

def z1516 : W := mkw 0xf1ffff7febbdf956 0xf8ffffbff5defcab 0xfffffffffffff80f 0xfffffffffffffc07

def z1517 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x50fcfffff0000000 0x287e7ffff8000000

def z1518 : W := mkw 0x445803d4056006a0 0x222c01ea02b00350 0xdd7c03fe0df007f1 0xeebe01ff06f803f8

def z1519 : W := mkw 0x51daa37540000000 0x28ed51baa0000000 0x31f3e3e1f0000001 0x98f9f1f0f8000000

def z1520 : W := mkw 0x0c0000801f7bdffe 0x060000400fbdefff 0x8e0000000ffffffe 0x4700000007ffffff

def z1521 : W := mkw 0xa1a7d8000a9db000 0x50d3ec00054ed800 0xeff3fc000fcff801 0xf7f9fe0007e7fc00

def z1522 : W := mkw 0x71ffff7fe010d114 0xb8ffffbff008688a 0xf3fffffff231c73f 0xf9fffffff918e39f

def z1523 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x7173ff99f0000001 0xb8b9ffccf8000000

def z1524 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x0a0000000c0fc00e 0x050000000607e007

def z1525 : W := mkw 0x75ffff7fe17098f2 0xbaffffbff0b84c79 0x75fffffff1f038f1 0xbafffffff8f81c78

def z1526 : W := mkw 0x1182a26140090000 0x08c15130a0048000 0x3383e3e1f00fc001 0x99c1f1f0f807e000

def z1527 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0x080000000c0e070e 0x0400000006070387

def z1528 : W := mkw 0x71effa6740000000 0xb8f7fd33a0000000 0x71ffffe7f0000001 0xb8fffff3f8000000

def z1529 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0xefffff81fffff801 0xf7ffffc0fffffc00

def z1530 : W := mkw 0x080020a11402470c 0x040010508a012386 0x100000618000070e 0x08000030c0000387

def z1531 : W := mkw 0x0000242980004946 0x00001214c00024a3 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z1532 : W := mkw 0xa3cec8801fffbcca 0x51e764400fffde65 0x8e8ce0000ffffcce 0x4746700007fffe67

def z1533 : W := mkw 0x080000801402470c 0x040000400a012386 0x8a0000000c0e070e 0x4500000006070387

def z1534 : W := mkw 0x0a0000801e4b4fce 0x050000400f25a7e7 0x8a0000000e0fc7ce 0x450000000707e3e7

def z1535 : W := mkw 0x71ffff7fe0109000 0xb8ffffbff0084800 0xf7fffffff231fff1 0xfbfffffff918fff8

def z1536 : W := mkw 0x45c802440b200220 0x22e4012205900110 0xddfc007e0ff007f1 0xeefe003f07f803f8

def z1537 : W := mkw 0x08044c8a9e1bdf5e 0x040226454f0defaf 0xce0c1c1e0e3ffffe 0x67060e0f071fffff

def z1538 : W := mkw 0x23efd88014c62cca 0x11f7ec400a631665 0xeffffc000dce3ccf 0xf7fffe0006e71e67

def z1539 : W := mkw 0x21fffd3ba010d956 0x10fffe9dd0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1540 : W := mkw 0x1033b539e0000000 0x0819da9cf0000000 0x7173ff99f0000001 0xb8b9ffccf8000000

def z1541 : W := mkw 0x060000801ff6fffe 0x030000400ffb7fff 0x8e0000000ffffffe 0x4700000007ffffff

def z1542 : W := mkw 0x0031111020000000 0x0018888810000000 0x31730381f0000001 0x98b981c0f8000000

def z1543 : W := mkw 0xe07d5d1ea1b4b000 0xf03eae8f50da5800 0xff7f1f9ffdfe3801 0xffbf8fcffeff1c00

def z1544 : W := mkw 0x30339518e0000000 0x9819ca8c70000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1545 : W := mkw 0x71ffdb5460000000 0xb8ffedaa30000000 0x2173ff8070000000 0x90b9ffc038000000

def z1546 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x11ffe3fff0000000 0x88fff1fff8000000

def z1547 : W := mkw 0x5410277fe0000220 0xaa0813bff0000110 0x100003fff0000330 0x080001fff8000198

def z1548 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x31f3ffe1f0000001 0x98f9fff0f8000000

def z1549 : W := mkw 0x080000801f2b470c 0x040000400f95a386 0x8e0000000fffc70e 0x4700000007ffe387

def z1550 : W := mkw 0x75ffff7feb6000a0 0xbaffffbff5b00050 0xfdfffffffff000f1 0xfefffffffff80078

def z1551 : W := mkw 0x11b7ff7be010d956 0x08dbffbdf0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1552 : W := mkw 0x1002a02140000000 0x08015010a0000000 0x3103e381f0000001 0x9881f1c0f8000000

def z1553 : W := mkw 0x5c1027ffd4424ffe 0x2e0813ffea2127ff 0x100003fff00007fe 0x080001fff80003ff

def z1554 : W := mkw 0x060004889fe62eea 0x030002444ff31775 0xfe8c1c7f8ffe3fff 0x7f460e3fc7ff1fff

def z1555 : W := mkw 0x71ffdb5460000000 0xb8ffedaa30000000 0x417f1f8070000000 0xa0bf8fc038000000

def z1556 : W := mkw 0x21efd8000a8d2000 0x10f7ec0005469000 0xeffffc000fcff801 0xf7fffe0007e7fc00

def z1557 : W := mkw 0x73fb935460c42080 0xb9fdc9aa30621040 0x0173038071c00000 0x80b981c038e00000

def z1558 : W := mkw 0x607d5d1ea0000000 0xb03eae8f50000000 0x507c1f9ff0000000 0x283e0fcff8000000

def z1559 : W := mkw 0x01d801900f600480 0x00ec00c807b00240 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1560 : W := mkw 0x50146f7fe0000000 0xa80a37bff0000000 0x108ce3fff0000000 0x084671fff8000000

def z1561 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xab83e0600e0fc70f 0xd5c1f0300707e387

def z1562 : W := mkw 0x02046cab9452ddde 0x01023655ca296eef 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z1563 : W := mkw 0x02100518a04008c2 0x0108028c50200461 0x10000399f00000c0 0x080001ccf8000060

def z1564 : W := mkw 0xf1ffff7feb39d114 0xf8ffffbff59ce88a 0x71fffffff231c331 0xb8fffffff918e198

def z1565 : W := mkw 0x0986c8801e1bdf5e 0x04c364400f0defaf 0xef8ffc000e3fffff 0xf7c7fe00071fffff

def z1566 : W := mkw 0xb9effae15fbff70c 0x5cf7fd70afdffb86 0xeffffc600fffff0f 0xf7fffe3007ffff87

def z1567 : W := mkw 0x3027fe6be0000000 0x9813ff35f0000000 0x3003ffe1f0000000 0x1801fff0f8000000

def z1568 : W := mkw 0x71ffff7fea19d956 0xb8ffffbff50cecab 0xfffffffffe3fffff 0xffffffffff1fffff

def z1569 : W := mkw 0x5192a37560000000 0xa8c951bab0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z1570 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0xf3fffffff201ff0f 0xf9fffffff900ff87

def z1571 : W := mkw 0x09c800801f2b470c 0x04e400400f95a386 0xcffc00000fffc70f 0xe7fe000007ffe387

def z1572 : W := mkw 0x31b7ff7be0000000 0x98dbffbdf0000000 0x71f3fff9f0000001 0xb8f9fffcf8000000

def z1573 : W := mkw 0x060000801fe62eea 0x030000400ff31775 0x8e0000000dce3cce 0x4700000006e71e67

def z1574 : W := mkw 0x860000801fffbeea 0x430000400fffdf75 0x8e0000000ffffffe 0x4700000007ffffff

def z1575 : W := mkw 0x080020a11402470c 0x040010508a012386 0xb280e0618201c70f 0x59407030c100e387

def z1576 : W := mkw 0x5dda83d45f6b06a8 0x2eed41ea2fb58354 0xffffe3fe7fffc7f1 0xfffff1ff3fffe3f8

def z1577 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x02000000000e3cce 0x0100000000071e67

def z1578 : W := mkw 0x45da83d41f6b06a8 0x22ed41ea0fb58354 0xffffe3ffffffc7ff 0xfffff1ffffffe3ff

def z1579 : W := mkw 0x1192a779e0000000 0x08c953bcf0000000 0x3183e3f9f0000001 0x98c1f1fcf8000000

def z1580 : W := mkw 0x1000226140000000 0x08001130a0000000 0x310303e1f0000001 0x988181f0f8000000

def z1581 : W := mkw 0x71ffff7feb200000 0xb8ffffbff5900000 0xfdfffffffff007f1 0xfefffffffff803f8

def z1582 : W := mkw 0xf1fb93546b290000 0xf8fdc9aa35948000 0x0173038070000000 0x80b981c038000000

def z1583 : W := mkw 0x0231119034c62488 0x011888c81a631244 0xff731f81fdce3c0f 0xffb98fc0fee71e07

def z1584 : W := mkw 0xf1ffff7febad2000 0xf8ffffbff5d69000 0xfbffffffffcfc001 0xfdffffffffe7e000

def z1585 : W := mkw 0x7037ff7fe0000000 0xb81bffbff0000000 0x708ffffff0000001 0x3847fffff8000000

def z1586 : W := mkw 0x080000801e1bdf5e 0x040000400f0defaf 0x8a0000000e0fff0e 0x450000000707ff87

def z1587 : W := mkw 0x79caa2e55e0b470c 0xbce55172af05a386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1588 : W := mkw 0x00355d18a0000000 0x001aae8c50000000 0x71ffff99f0000001 0xb8ffffccf8000000

def z1589 : W := mkw 0x0221108014c62cca 0x011088400a631665 0xae031c000dce3cce 0x57018e0006e71e67

def z1590 : W := mkw 0x198282c05e0b0608 0x0cc141602f058304 0xbb83e381fe0fc40f 0xddc1f1c0ff07e207

def z1591 : W := mkw 0x707d7f7fe0000000 0xb83ebfbff0000000 0x70fcfffff0000001 0x387e7ffff8000000

def z1592 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x21731f81f0000000 0x90b98fc0f8000000

def z1593 : W := mkw 0xa1fb91102bad2000 0x50fdc88815d69000 0x097303807dce0000 0x84b981c03ee70000

def z1594 : W := mkw 0x1dcaa2e15f6b47ac 0x0ee55170afb5a3d6 0xffffe3e1ffffc7ff 0xfffff1f0ffffe3ff

def z1595 : W := mkw 0x0982a0a11e0b470c 0x04c150508f05a386 0xbb83e0618e0fc70f 0xddc1f030c707e387

def z1596 : W := mkw 0x71ffff7fe0109852 0xb8ffffbff0084c29 0xf7fffffff231f8f1 0xfbfffffff918fc78

def z1597 : W := mkw 0x1182a66bc0004956 0x08c15335e00024ab 0x3183e3fff00007ff 0x98c1f1fff80003ff

def z1598 : W := mkw 0x02100598b4420cca 0x010802cc5a210665 0x00000018000004ce 0x0000000c00000267

def z1599 : W := mkw 0x00357d3ba010d114 0x001abe9dd008688a 0x71fffffff231c331 0xb8fffffff918e198

def z1600 : W := mkw 0x0200008014c62488 0x010000400a631244 0x8c0000000dce04c0 0x4600000006e70260

def z1601 : W := mkw 0xa1efd8801fbfb408 0x50f7ec400fdfda04 0xeffffc000ffffc0f 0xf7fffe0007fffe07

def z1602 : W := mkw 0xa1fffd3babbdb000 0x50fffe9dd5ded800 0xfffffffffffff801 0xfffffffffffffc00

def z1603 : W := mkw 0xa1ffd9102bbdb000 0x50ffec8815ded800 0xefffff807ffff801 0xf7ffffc03ffffc00

def z1604 : W := mkw 0x1000226140004104 0x08001130a0002082 0x100003e1f000070e 0x080001f0f8000387

def z1605 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xfff3e3e1ffcfc70f 0xfff9f1f0ffe7e387

def z1606 : W := mkw 0x4679159cbfe62eea 0x233c8ace5ff31775 0xce7c1c1e0ffe3ffe 0x673e0e0f07ff1fff

def z1607 : W := mkw 0x3186ea6340000000 0x98c37531a0000000 0x3183e3e1f0000001 0x98c1f1f0f8000000

def z1608 : W := mkw 0xa7efd8801fffbeea 0x53f7ec400fffdf75 0xeffffc000fffffff 0xf7fffe0007ffffff

def z1609 : W := mkw 0xa27d5d1aa1f4b8d2 0x513eae8d50fa5c69 0x447c1c1e01f038f0 0x223e0e0f00f81c78

def z1610 : W := mkw 0x41f9175ca0000842 0x20fc8bae50000421 0xf7ff1ffff2303fff 0xfbff8ffff9181fff

def z1611 : W := mkw 0x1802a0a1540b450c 0x0c015050aa05a286 0x2b03e381fc0fc00e 0x9581f1c0fe07e007

def z1612 : W := mkw 0x1182824040000000 0x08c1412020000000 0x2183e38070000001 0x90c1f1c038000000

def z1613 : W := mkw 0x71ceee6fc010d956 0xb8e77737e0086cab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z1614 : W := mkw 0x5190277fe0000000 0xa8c813bff0000000 0x118003fff0000001 0x88c001fff8000000

def z1615 : W := mkw 0x75fb93546b200220 0xbafdc9aa35900110 0x01ff03e672300330 0x80ff81f339180198

def z1616 : W := mkw 0x0200048894c62cca 0x010002444a631665 0x9e0000198dce3cce 0x4f00000cc6e71e67

def z1617 : W := mkw 0x71ffff7fe0109852 0xb8ffffbff0084c29 0xf5fffffff2303ff1 0xfafffffff9181ff8

def z1618 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xff83ffe1fe0fff0f 0xffc1fff0ff07ff87

def z1619 : W := mkw 0x0000008014020408 0x000000400a010204 0xab0300000c0e040f 0xd581800006070207

def z1620 : W := mkw 0x71ffff7fe010d114 0xb8ffffbff008688a 0xf5fffffff231c7f1 0xfafffffff918e3f8

def z1621 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x77fffffff031f8ff 0xbbfffffff818fc7f

def z1622 : W := mkw 0xb1a7fa61409db000 0x58d3fd30a04ed800 0x3383ffe1f00ff801 0x99c1fff0f807fc00

def z1623 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x3b731f99fdce3cce 0x9db98fccfee71e67

def z1624 : W := mkw 0x71ffff7fe0109010 0xb8ffffbff0084808 0x71fffffff0300031 0xb8fffffff8180018

def z1625 : W := mkw 0x71fffb7540000000 0x38fffdbaa0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1626 : W := mkw 0x1a1027fbf4424fde 0x0d0813fdfa2127ef 0x100003fff00007fe 0x080001fff80003ff

def z1627 : W := mkw 0x5031377fe0000000 0xa8189bbff0000000 0x50701ffff0000000 0x28380ffff8000000

def z1628 : W := mkw 0x82044c889fffbcca 0x410226444fffde65 0xfe8cfc198ffffccf 0x7f467e0cc7fffe67

def z1629 : W := mkw 0x7033935460000000 0xb819c9aa30000000 0x0003038070000000 0x000181c038000000

def z1630 : W := mkw 0xb9caa2e15f2b470c 0x5ce55170af95a386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1631 : W := mkw 0x00313539a0000000 0x00189a9cd0000000 0x71f3fff9f0000001 0xb8f9fffcf8000000

def z1632 : W := mkw 0x75fb9354616000a0 0xbafdc9aa30b00050 0x457f039e71f000f0 0xa2bf81cf38f80078

def z1633 : W := mkw 0x0231159ab4c62cda 0x01188acd5a63166d 0xff731f9ffdce3cff 0xffb98fcffee71e7f

def z1634 : W := mkw 0xa3efdc889fffbcca 0x51f7ee444fffde65 0xfffffc198ffffccf 0xfffffe0cc7fffe67

def z1635 : W := mkw 0x1a1025b9f4424dce 0x0d0812dcfa2126e7 0x10000399f00004ce 0x080001ccf8000267

def z1636 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x19fc03fe0ff007f0 0x8cfe01ff07f803f8

def z1637 : W := mkw 0x7079135460000000 0xb83c89aa30000000 0x0070038070000000 0x003801c038000000

def z1638 : W := mkw 0x1982a2615a0b430c 0x0cc15130ad05a186 0x3383e3e1f20fc30f 0x99c1f1f0f907e187

def z1639 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x79ffffffffffc001 0xbcffffffffffe000

def z1640 : W := mkw 0x71ffff7fea090000 0xb8ffffbff5048000 0x71fffffff201c001 0xb8fffffff900e000

def z1641 : W := mkw 0x198282404a090200 0x0cc1412025048100 0x0103038070000000 0x808181c038000000

def z1642 : W := mkw 0x71ffff7fe010d104 0xb8ffffbff0086882 0xf7fffffff231ff0f 0xfbfffffff918ff87

def z1643 : W := mkw 0x5010075ee0000000 0xa80803af70000000 0x0000039e70000000 0x000001cf38000000

def z1644 : W := mkw 0x5dd803d45f6206a8 0x2eec01ea2fb10354 0xddfc03fe7ff007f1 0xeefe01ff3ff803f8

def z1645 : W := mkw 0xf1ffff7febad2000 0xf8ffffbff5d69000 0xfdfffffffffe0001 0xfeffffffffff0000

def z1646 : W := mkw 0x45d803d41f6206a8 0x22ec01ea0fb10354 0xddfc03fffff007ff 0xeefe01fffff803ff

def z1647 : W := mkw 0xa1efda400bbdb200 0x50f7ed2005ded900 0xeffffc600ffffb01 0xf7fffe3007fffd80

def z1648 : W := mkw 0x607d7d3fa010d956 0xb03ebe9fd0086cab 0xf7fffffff231ffff 0xfbfffffff918ffff

def z1649 : W := mkw 0x41d803d404400480 0x20ec01ea02200240 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1650 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x41731f9870000000 0xa0b98fcc38000000

def z1651 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0x31730381f0000001 0x98b981c0f8000000

def z1652 : W := mkw 0x707ffd3fe0000000 0xb83ffe9ff0000000 0x717fff9ff0000001 0xb8bfffcff8000000

def z1653 : W := mkw 0x41f9175caba42000 0x20fc8bae55d21000 0xffff1ffffffe3801 0xffff8fffffff1c00

def z1654 : W := mkw 0xa037dd18a09db000 0x501bee8c504ed800 0x7373ff99f00ff801 0xb9b9ffccf807fc00

def z1655 : W := mkw 0x71ffff7fe0090000 0xb8ffffbff0048000 0x73fffffff00fc001 0xb9fffffff807e000

def z1656 : W := mkw 0x71ffff7fe010d956 0xb8ffffbff0086cab 0x75fffffff0303fff 0xbafffffff8181fff

def z1657 : W := mkw 0x50146f7fe010d114 0xa80a37bff008688a 0x108ce3fff231c330 0x084671fff918e198

def z1658 : W := mkw 0x73ffff7fe0c42080 0xb9ffffbff0621040 0x71fffffff1c00001 0xb8fffffff8e00000

def z1659 : W := mkw 0xa227d88014dfbcca 0x5113ec400a6fde65 0xae03fc000dcffcce 0x5701fe0006e7fe67

def z1660 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0xba0000018e0fc70f 0x5d000000c707e387

def z1661 : W := mkw 0x71ffff7fe0842000 0xb8ffffbff0421000 0x75fffffff1c03801 0xbafffffff8e01c00

def z1662 : W := mkw 0x1982a2614a094304 0x0cc15130a504a182 0x1080e3e1f201c300 0x084071f0f900e180

def z1663 : W := mkw 0x3033911060000000 0x9819c88830000000 0x0173038070000000 0x80b981c038000000

def z1664 : W := mkw 0xb037fd3be09db000 0xd81bfe9df04ed800 0xff73ff99fdcff801 0xffb9ffccfee7fc00

def z1665 : W := mkw 0x00357d3ba010d956 0x001abe9dd0086cab 0x7373ff99f001f80f 0xb9b9ffccf800fc07

def z1666 : W := mkw 0x018022e11e02470c 0x00c011708f012386 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1667 : W := mkw 0x5031377fe0000000 0xa8189bbff0000000 0x117303fff0000000 0x88b981fff8000000

def z1668 : W := mkw 0x207d5d18a0000000 0x103eae8c50000000 0x717f1f99f0000001 0xb8bf8fccf8000000

def z1669 : W := mkw 0x1186ee6bc0109852 0x08c37735e0084c29 0x758ffffff03038f1 0xbac7fffff8181c78

def z1670 : W := mkw 0x820000801fef2488 0x410000400ff79244 0x080000000dce0000 0x0400000006e70000

def z1671 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xff731ffffdce3fff 0xffb98ffffee71fff

def z1672 : W := mkw 0x71fbb77fe0004956 0xb8fddbbff00024ab 0x117303fff00007fe 0x88b981fff80003ff

def z1673 : W := mkw 0xf3ffff7febfdb8c2 0xf9ffffbff5fedc61 0xfffffffffffff8c1 0xfffffffffffffc60

def z1674 : W := mkw 0xf1ffff7febb4b000 0xf8ffffbff5da5800 0xfdfffffffff03801 0xfefffffffff81c00

def z1675 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0xde8c007e0e3fc7ff 0x6f46003f071fe3ff

def z1676 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xf5fffffff00004c1 0xfafffffff8000260

def z1677 : W := mkw 0x71fb935460000000 0xb8fdc9aa30000000 0xd5ff03fe723007f1 0xeaff81ff391803f8

def z1678 : W := mkw 0x51d8277fe0004956 0xa8ec13bff00024ab 0xd5fc03fff23007ff 0xeafe01fff91803ff

def z1679 : W := mkw 0x5d82a2e55e0b472c 0x2ec15172af05a396 0xbb83e3e7fe0fc73f 0xddc1f1f3ff07e39f

def z1680 : W := mkw 0x71ffdf5ee0000000 0xb8ffefaf70000000 0x51ff1ffe70000001 0xa8ff8fff38000000

def z1681 : W := mkw 0xa827d8801e9ff70c 0x5413ec400f4ffb86 0xaa03fc000e0fff0e 0x5501fe000707ff87

def z1682 : W := mkw 0x1182a2614010d956 0x08c15130a0086cab 0xb783e3e1f231ffff 0xdbc1f1f0f918ffff

def z1683 : W := mkw 0x5192a77fea090000 0xa8c953bff5048000 0xbb83e3fffe0fc001 0xddc1f1ffff07e000

def z1684 : W := mkw 0x0600008014c62eea 0x030000400a631775 0x8e0000000dce3ffe 0x4700000006e71fff

def z1685 : W := mkw 0x02357dbbb4d6fdde 0x011abeddda6b7eef 0xfefcfc7f8fffffff 0x7f7e7e3fc7ffffff

def z1686 : W := mkw 0xf1fb93546bbdb000 0xf8fdc9aa35ded800 0x8f7303807ffff800 0xc7b981c03ffffc00

def z1687 : W := mkw 0xb9ceeae15fbff70c 0x5ce77570afdffb86 0x8e8ce0600fffff0e 0x4746703007ffff87

def z1688 : W := mkw 0x71ffff7fe0109000 0xb8ffffbff0084800 0x71fffffff231c001 0xb8fffffff918e000

def z1689 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xfffffc180ffffcc1 0xfffffe0c07fffe60

def z1690 : W := mkw 0x00146d3ba010d956 0x000a369dd0086cab 0xf68cfffff231ffff 0x7b467ffff918ffff

def z1691 : W := mkw 0xf07d7f7fe1b4b000 0xf83ebfbff0da5800 0x547c1ffff1f03800 0x2a3e0ffff8f81c00

def z1692 : W := mkw 0x1182824040000000 0x08c1412020000000 0x31030381f0000001 0x988181c0f8000000

def z1693 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xffff1f99fffe3ccf 0xffff8fccffff1e67

def z1694 : W := mkw 0x0021148894862c4a 0x00108a444a431625 0xff731f99fdce3ccf 0xffb98fccfee71e67

def z1695 : W := mkw 0x0000008014020408 0x000000400a010204 0xbb83e381fe0fc40f 0xddc1f1c0ff07e207

def z1696 : W := mkw 0xe1efd8060bbdb000 0xf0f7ec0305ded800 0xeffffc060ffff801 0xf7fffe0307fffc00

def z1697 : W := mkw 0x71deef7fe0000000 0xb8ef77bff0000000 0x318fe3fff0000001 0x98c7f1fff8000000

def z1698 : W := mkw 0xf1ffff7fea9db000 0xf8ffffbff54ed800 0xfbfffffffe0ff801 0xfdffffffff07fc00

def z1699 : W := mkw 0x0000000000000000 0x0000000000000000 0xb3030381f000040f 0xd98181c0f8000207

def z1700 : W := mkw 0xf1fbb77febad2000 0xf8fddbbff5d69000 0x197303fffdce0000 0x8cb981fffee70000

def z1701 : W := mkw 0x0210019014c62cca 0x010800c80a631665 0xce7000180dce3cce 0x6738000c06e71e67

def z1702 : W := mkw 0x71ffff7fea000200 0xb8ffffbff5000100 0x71fffffff2000301 0xb8fffffff9000180

def z1703 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xaf0300000dce3ccf 0xd781800006e71e67

def z1704 : W := mkw 0x0a0024a99ecf6fce 0x05001254cf67b7e7 0xfe80fc798fcfffcf 0x7f407e3cc7e7ffe7

def z1705 : W := mkw 0xb9efda404bbdb200 0x5cf7ed2025ded900 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1706 : W := mkw 0x31eb924040000000 0x18f5c92020000000 0x0173038070000000 0x80b981c038000000

def z1707 : W := mkw 0xfdfb93d45fef26a8 0x7efdc9ea2ff79354 0x097303807dce0000 0x84b981c03ee70000

def z1708 : W := mkw 0xa2355d18a0d4b8c2 0x511aae8c506a5c61 0x44701c1801c038c0 0x22380e0c00e01c60

def z1709 : W := mkw 0x1000266be0000000 0x88001335f0000000 0x100003e1f0000000 0x080001f0f8000000

def z1710 : W := mkw 0x461027ffb4424ffe 0x230813ffda2127ff 0x100003fff00007fe 0x080001fff80003ff

def z1711 : W := mkw 0x71da835460000000 0xb8ed41aa30000000 0x0000038070000000 0x000001c038000000

def z1712 : W := mkw 0x080448801e1bd70c 0x040224400f0deb86 0xee8cfc000e3fff0f 0x77467e00071fff87

def z1713 : W := mkw 0x51d8035460000000 0xa8ec01aa30000000 0x51fc03fe70000001 0xa8fe01ff38000000

def z1714 : W := mkw 0x5dda83d44f6906a0 0x2eed41ea27b48350 0xddfc03fe0ff007f1 0xeefe01ff07f803f8

def z1715 : W := mkw 0x0200048894420cca 0x010002444a210665 0x10000019800004ce 0x0800000cc0000267

def z1716 : W := mkw 0x080000801e0b470c 0x040000400f05a386 0xaa80e0000e0fc70f 0x554070000707e387

def z1717 : W := mkw 0x79ceeae75e0b470c 0xbce77573af05a386 0x8a8ce0660e0fc70e 0x454670330707e387

def z1718 : W := mkw 0x1180226140000000 0x08c01130a0000000 0x118003e1f0000001 0x88c001f0f8000000

def z1719 : W := mkw 0xf5ffff7feb399220 0xfaffffbff59cc910 0x71fffffff231c331 0xb8fffffff918e198

def z1720 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0x4dfffc000ffff800 0xa6fffe0007fffc00

def z1721 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0xfffce3fe0ff1c7f1 0xfffe71ff07f8e3f8

def z1722 : W := mkw 0x31fffd3be0000000 0x98fffe9df0000000 0x71ffff99f0000001 0xb8ffffccf8000000

def z1723 : W := mkw 0xa027d800009db000 0x5013ec00004ed800 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1724 : W := mkw 0x00100518a0000000 0x0008028c50000000 0x31030399f0000001 0x988181ccf8000000

def z1725 : W := mkw 0x5010277fe0004114 0xa80813bff000208a 0x100003fff0000330 0x080001fff8000198

def z1726 : W := mkw 0x00355d1aa0000000 0x001aae8d50000000 0x717f1f9ff0000001 0xb8bf8fcff8000000

def z1727 : W := mkw 0xb1eb92404bad2000 0x58f5c92025d69000 0x097303807dce0000 0x84b981c03ee70000

def z1728 : W := mkw 0xb1efd8006bbdb000 0xd8f7ec0035ded800 0xeffffc007ffff801 0xf7fffe003ffffc00

def z1729 : W := mkw 0x71fbb37560000000 0xb8fdd9bab0000000 0x117303e1f0000000 0x88b981f0f8000000

def z1730 : W := mkw 0xf1ffff7feb399000 0xf8ffffbff59cc800 0xf7fffffff231f801 0xfbfffffff918fc00

def z1731 : W := mkw 0x000468210010d104 0x0002341080086882 0xf68cfc7f8231ffff 0x7b467e3fc118ffff

def z1732 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0xf7731f99f1c03ccf 0xfbb98fccf8e01e67

def z1733 : W := mkw 0x5192a77fe0000000 0xa8c953bff0000000 0x110303fff0000000 0x888181fff8000000

def z1734 : W := mkw 0x71ffff7fe0109000 0xb8ffffbff0084800 0x73fffffff001f801 0xb9fffffff800fc00

def z1735 : W := mkw 0xe5efd8040bbdb020 0x72f7ec0205ded810 0xeffffc060ffff831 0xf7fffe0307fffc18

def z1736 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xfffffc018ffffc0f 0xfffffe00c7fffe07

def z1737 : W := mkw 0xb1effe6bcbbdb000 0x58f7ff35e5ded800 0xfffffffffffff801 0xfffffffffffffc00

def z1738 : W := mkw 0xb1effa614bbdf104 0x58f7fd30a5def882 0xffffffe1ffffff0f 0xfffffff0ffffff87

def z1739 : W := mkw 0x71fb93546b200000 0xb8fdc9aa35900000 0x097303807dc00000 0x84b981c03ee00000

def z1740 : W := mkw 0x45d803d40f6006a0 0x22ec01ea07b00350 0x5d7c03fe0df007f0 0xaebe01ff06f803f8

def z1741 : W := mkw 0x51d8277fe0000000 0xa8ec13bff0000000 0x117003fff0000000 0x88b801fff8000000

def z1742 : W := mkw 0x880000801faf670c 0x440000400fd7b386 0x8a0000000fcfc70e 0x4500000007e7e387

def z1743 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0x1983e3e1fe0fc70e 0x8cc1f1f0ff07e387

def z1744 : W := mkw 0x0204488014d6bcca 0x010224400a6b5e65 0xee8cfc000ffffccf 0x77467e0007fffe67

def z1745 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0x30031f99f0000000 0x18018fccf8000000

def z1746 : W := mkw 0x0000008014420488 0x000000400a210244 0x8e0000000dce04ce 0x4700000006e70267

def z1747 : W := mkw 0xe27d5d1ea1f4b8c2 0xf13eae8f50fa5c61 0x447c1c1e01f038c0 0x223e0e0f00f81c60

def z1748 : W := mkw 0xf1ffff7feb290000 0xf8ffffbff5948000 0x71fffffff0000001 0xb8fffffff8000000

def z1749 : W := mkw 0x0200048894420cca 0x010002444a210665 0xf6001c1980003ccf 0x7b000e0cc0001e67

def z1750 : W := mkw 0x5dda83d45f6b06a8 0x2eed41ea2fb58354 0xffff03fffffe07ff 0xffff81ffffff03ff

def z1751 : W := mkw 0x71ffdf5ce0000000 0xb8ffefae70000000 0x71ffff99f0000001 0xb8ffffccf8000000

def z1752 : W := mkw 0x02257cab94d6fdde 0x0112be55ca6b7eef 0xfffffc7f8fffffff 0xfffffe3fc7ffffff

def z1753 : W := mkw 0x1986eeebde1bdf5e 0x0cc37775ef0defaf 0xfe8cfc7f8e3fffff 0x7f467e3fc71fffff

def z1754 : W := mkw 0x79fbb3756a094304 0xbcfdd9bab504a182 0x01f3e3e07201c300 0x80f9f1f03900e180

def z1755 : W := mkw 0x5dcaa2e55f2b472c 0x2ee55172af95a396 0xbb83e3e1fe0fc70f 0xddc1f1f0ff07e387

def z1756 : W := mkw 0xf1ffff7febbdf114 0xf8ffffbff5def88a 0xfffffffffffffb31 0xfffffffffffffd98

def z1757 : W := mkw 0x0200008014c62cca 0x010000400a631665 0x0c0000000dce38c0 0x0600000006e71c60

def z1758 : W := mkw 0x31ebb26140000000 0x18f5d930a0000000 0x31f3e3e1f0000001 0x98f9f1f0f8000000

def z1759 : W := mkw 0x0e0000801fef6fee 0x070000400ff7b7f7 0x8e0000000ffffffe 0x4700000007ffffff

def z1760 : W := mkw 0x71fbb77fe0000000 0xb8fddbbff0000000 0x71731ffff0000001 0xb8b98ffff8000000

def z1761 : W := mkw 0xf1ffff7febbdb000 0xf8ffffbff5ded800 0x7bfffffffdcff801 0xbdfffffffee7fc00

def z1762 : W := mkw 0x000020a11402450c 0x000010508a012286 0xbb03e381fc0fc40f 0xdd81f1c0fe07e207

def z1763 : W := mkw 0x4010051ea0000000 0xa008028f50000000 0x1000039ff0000000 0x080001cff8000000

def z1764 : W := mkw 0xf5ffff7febfdb0a0 0xfaffffbff5fed850 0xfffffffffffff8f1 0xfffffffffffffc78

def z1765 : W := mkw 0xe7fb93d43fef26a8 0x73fdc9ea1ff79354 0x097303807dce0000 0x84b981c03ee70000

def z1766 : W := mkw 0x1d82a2e15f2b472c 0x0ec15170af95a396 0xbb83e3e1fe3fc73f 0xddc1f1f0ff1fe39f

def z1767 : W := mkw 0x0a0000801ecf2688 0x050000400f679344 0x080000000dce0000 0x0400000006e70000

def z1768 : W := mkw 0x19caa2e15e0b470c 0x0ce55170af05a386 0xfbffe3e1fe0fc70f 0xfdfff1f0ff07e387

def z1769 : W := mkw 0xa1ffdd18ab399000 0x50ffee8c559cc800 0x71ffff99f231c001 0xb8ffffccf918e000

def z1770 : W := mkw 0x02046cab94d6fdde 0x01023655ca6b7eef 0xae00fc018dcffcce 0x57007e00c6e7fe67

def z1771 : W := mkw 0xf1deef7feb399000 0xf8ef77bff59cc800 0x108ce3fff231c000 0x084671fff918e000

def z1772 : W := mkw 0x00311518a0000000 0x00188a8c50000000 0xf5731f99f00004c1 0xfab98fccf8000260

def z1773 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x61ffff81f0000001 0xb0ffffc0f8000000

def z1774 : W := mkw 0x10046e6bc0000000 0x08023735e0000000 0x708cfffff0000001 0x38467ffff8000000

def z1775 : W := mkw 0x71fb975ce0000000 0xb8fdcbae70000000 0x41731f9870000000 0xa0b98fcc38000000

def z1776 : W := mkw 0xa3ffdd18abfdb8c2 0x51ffee8c55fedc61 0xffffff99fffff8c1 0xffffffccfffffc60

def z1777 : W := mkw 0x47c802c41fe62eea 0x23e401620ff31775 0x8e8c00660ffe3ffe 0x4746003307ff1fff

def z1778 : W := mkw 0x5410277fe04000a0 0xaa0813bff0200050 0x100003fff00000f0 0x080001fff8000078

def z1779 : W := mkw 0xf1fffb756bbdb000 0xf8fffdbab5ded800 0xffffffe1fffff801 0xfffffff0fffffc00

def z1780 : W := mkw 0x7037ff7fe010d956 0xb81bffbff0086cab 0x3203fffff001fffe 0x1901fffff800ffff

def z1781 : W := mkw 0xb9ceea634b39d314 0x5ce77531a59ce98a 0x008ce0660231c330 0x004670330118e198

def z1782 : W := mkw 0xe1efda440bbdb000 0x70f7ed2205ded800 0xeffffc660ffff801 0xf7fffe3307fffc00

def z1783 : W := mkw 0xa1efd800009db000 0x50f7ec00004ed800 0xeffffc000dcff801 0xf7fffe0006e7fc00

def z1784 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x6f731f99fdce38ce 0xb7b98fccfee71c67

def z1785 : W := mkw 0x45da83d40f6906a0 0x22ed41ea07b48350 0xddff03fe0ffe07f1 0xeeff81ff07ff03f8

def z1786 : W := mkw 0xa1efd8000bbdb000 0x50f7ec0005ded800 0xaf73fc000ffff800 0xd7b9fe0007fffc00

def z1787 : W := mkw 0x75ffff7fe0000220 0xbaffffbff0000110 0x71fffffff0000331 0xb8fffffff8000198

def z1788 : W := mkw 0x02311518a0c428c2 0x01188a8c50621461 0xff731f99fdce38c1 0xffb98fccfee71c60

def z1789 : W := mkw 0x1000226140004104 0x08001130a0002082 0xb280e3e1f201c70f 0x594071f0f900e387

def z1790 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0xfdfffffffdc00001 0xfefffffffee00000

def z1791 : W := mkw 0x00355d1aa0109852 0x001aae8d50084c29 0x757f1f9ff03038f1 0xbabf8fcff8181c78

def z1792 : W := mkw 0xf1ffdb5461b4b000 0xf8ffedaa30da5800 0x457f1f8071f03800 0xa2bf8fc038f81c00

def z1793 : W := mkw 0x080000801e8f670c 0x040000400f47b386 0x8e0000000fcfff0e 0x4700000007e7ff87

def z1794 : W := mkw 0xf1ffdb54609db000 0xf8ffedaa304ed800 0x2373ff80700ff800 0x91b9ffc03807fc00

def z1795 : W := mkw 0x71deef7fe0000000 0xb8ef77bff0000000 0x708cfffff0000001 0x38467ffff8000000

def z1796 : W := mkw 0x0000000000000000 0x0000000000000000 0xddfc007e0ff007f1 0xeefe003f07f803f8

def z1797 : W := mkw 0x3037fd3be0000000 0x981bfe9df0000000 0x71fffffff0000001 0xb8fffffff8000000

def z1798 : W := mkw 0x1986ee6bca19db56 0x0cc37735e50cedab 0xf78ffffff231ffff 0xfbc7fffff918ffff

def z1799 : W := mkw 0x41d8075ca0000000 0x20ec03ae50000000 0x51fc03fff0000001 0xa8fe01fff8000000

def z1800 : W := mkw 0x71fbb37560000000 0xb8fdd9bab0000000 0x2173e381f0000000 0x90b9f1c0f8000000

def z1801 : W := mkw 0xf1ffff7febad2000 0xf8ffffbff5d69000 0xfffffffffdce3801 0xfffffffffee71c00

def z1802 : W := mkw 0x1182a669c0000842 0x08c15334e0000421 0xf783fff9f0003ccf 0xfbc1fffcf8001e67

def z1803 : W := mkw 0x71effe6fe0000000 0xb8f7ff37f0000000 0x318fffe7f0000001 0x98c7fff3f8000000

def z1804 : W := mkw 0x020000801ecf2cca 0x010000400f679665 0x8e0000000fcffcce 0x4700000007e7fe67

def z1805 : W := mkw 0x080000801412df5e 0x040000400a096faf 0x860000000231fffe 0x430000000118ffff

def z1806 : W := mkw 0x0010011000400080 0x0008008800200040 0xd4fc007e03f007f1 0x6a7e003f01f803f8

def z1807 : W := mkw 0xa3eb90801fef2488 0x51f5c8400ff79244 0x097300000dce0000 0x84b9800006e70000

def z1808 : W := mkw 0x5010277fe0000000 0xa80813bff0000000 0x310303fff0000001 0x988181fff8000000

def z1809 : W := mkw 0x71ffff7fea199000 0xb8ffffbff50cc800 0xfffffffffe3ff801 0xffffffffff1ffc00

def z1810 : W := mkw 0x0200008014c62cca 0x010000400a631665 0xde8c007e0ffe3fff 0x6f46003f07ff1fff

def z1811 : W := mkw 0xa9efd8801fbfff5e 0x54f7ec400fdfffaf 0xeffffc000fffffff 0xf7fffe0007ffffff

def z1812 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0xef731c180dce3ccf 0xf7b98e0c06e71e67

def z1813 : W := mkw 0x7037ff7fe010d956 0xb81bffbff0086cab 0xf68ffffff231ffff 0x7b47fffff918ffff

def z1814 : W := mkw 0x71ffff7fe0109852 0xb8ffffbff0084c29 0x71fffffff0003801 0xb8fffffff8001c00

def z1815 : W := mkw 0x02311598b4c62cca 0x01188acc5a631665 0x44701c1801c03cce 0x22380e0c00e01e67

def z1816 : W := mkw 0xa3efd8801fffb488 0x51f7ec400fffda44 0xeffffc000ffff801 0xf7fffe0007fffc00

def z1817 : W := mkw 0x50146f7fe010d956 0xa80a37bff0086cab 0x3200fffff001f80e 0x19007ffff800fc07

def z1818 : W := mkw 0x0221108014c62cca 0x011088400a631665 0x8f7300000dce3cce 0xc7b9800006e71e67

def z1819 : W := mkw 0x20355d1aa0000000 0x901aae8d50000000 0x71731f99f0000001 0xb8b98fccf8000000

def z1820 : W := mkw 0x707d7f7fe010d956 0xb83ebfbff0086cab 0xf6fcfffff231ffff 0x7b7e7ffff918ffff

def z1821 : W := mkw 0x00311518a0842000 0x00188a8c50421000 0x73731f99f00e3801 0xb9b98fccf8071c00

def z1822 : W := mkw 0x1982a2e15e0b470c 0x0cc15170af05a386 0xbb8fe3e7fe3fc73f 0xddc7f1f3ff1fe39f

def z1823 : W := mkw 0x71ffff7fe010d114 0xb8ffffbff008688a 0x71fffffff001c001 0xb8fffffff800e000

def z1824 : W := mkw 0x71ffff7feb200000 0xb8ffffbff5900000 0x79fffffffdc00001 0xbcfffffffee00000

def z1825 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x71fffffff2300331 0xb8fffffff9180198

def z1826 : W := mkw 0x5dcaa2e55f2b472c 0x2ee55172af95a396 0xff8fe3fffe3fc7ff 0xffc7f1ffff1fe3ff

def z1827 : W := mkw 0x0a0000801e8f6f4e 0x050000400f47b7a7 0x8a0000000e0fff0e 0x450000000707ff87

def z1828 : W := mkw 0x71ffff7fe0000000 0xb8ffffbff0000000 0x41fffffe70000000 0xa0ffffff38000000

def z1829 : W := mkw 0x3037fd3be0000000 0x981bfe9df0000000 0x2173ff81f0000000 0x90b9ffc0f8000000

def z1830 : W := mkw 0x5010277fe0004104 0xa80813bff0002082 0xb280e3fff201c70f 0x594071fff900e387

def z1831 : W := mkw 0x0000008014020408 0x000000400a010204 0x000000000000040e 0x0000000000000207

def z1832 : W := mkw 0x1b82a2e15ecf6fce 0x0dc15170af67b7e7 0x8e80e0600fcfffce 0x4740703007e7ffe7

def z1833 : W := mkw 0x71ffff7fe0109842 0xb8ffffbff0084c21 0xf7fffffff231fccf 0xfbfffffff918fe67

def z1834 : W := mkw 0x00100518a0000842 0x0008028c50000421 0x10000399f00004ce 0x080001ccf8000267

def z1835 : W := mkw 0x71fffb7760000000 0xb8fffdbbb0000000 0x31ffe3e7f0000001 0x98fff1f3f8000000

def z1836 : W := mkw 0x00046c2b8010d956 0x00023615c0086cab 0x328cfc7f8231fffe 0x19467e3fc118ffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z8]),(0,[z0,z9,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z3,z11,z12,z5]),(0,[z0,z13,z1,z14,z2,z3,z4]),(0,[z0,z1,z15,z2,z3,z5,z16]),(0,[z0,z1,z2,z17,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z19,z5])],[(0,[z0,z20,z21,z1,z2,z3,z5]),(0,[z0,z1,z22,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z4,z24,z5]),(0,[z0,z25,z1,z2,z3,z4,z5]),(1,[z0,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z27,z4,z5])],[(0,[z0,z28,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z29,z4,z5]),(0,[z0,z1,z30,z2,z3,z4,z5]),(0,[z31,z0,z1,z22,z3,z4,z5])],[(0,[z0,z1,z2,z32,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z5,z34]),(1,[z0,z1,z2,z3,z5,z35]),(0,[z0,z1,z2,z3,z5,z36,z18])],[(0,[z37,z0,z38,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z39,z40,z5]),(0,[z0,z1,z41,z2,z3,z4,z5]),(0,[z0,z42,z1,z2,z43,z4,z5])],[(0,[z0,z21,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z44,z5]),(0,[z0,z45,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z14,z2,z3,z4])],[],[(0,[z0,z1,z2,z3,z47,z4,z5]),(1,[z0,z1,z48,z2,z3,z5]),(0,[z0,z1,z2,z3,z49,z4,z5]),(0,[z0,z1,z2,z3,z19,z5,z18]),(1,[z0,z1,z50,z2,z3,z5])],[],[(1,[z0,z51,z1,z2,z3,z5]),(0,[z0,z52,z1,z2,z3,z53,z5])],[(0,[z0,z1,z2,z3,z4,z54,z5]),(0,[z0,z55,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z12,z5]),(0,[z56,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z57,z5]),(0,[z0,z1,z2,z3,z4,z58,z5]),(0,[z0,z1,z2,z3,z4,z59,z5]),(1,[z0,z60,z1,z2,z3,z5]),(0,[z0,z61,z1,z2,z3,z4,z5]),(0,[z0,z1,z62,z2,z3,z4,z5])],[(0,[z0,z1,z2,z63,z3,z4,z5]),(0,[z0,z1,z2,z64,z3,z4,z5])],[(0,[z0,z1,z65,z2,z3,z4,z5])],[]],
   [[(0,[z0,z1,z33,z66,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z5,z67])],[(0,[z0,z1,z2,z3,z68,z4,z5]),(0,[z0,z69,z1,z2,z3,z4,z5]),(0,[z0,z1,z14,z2,z3,z4,z70])],[(0,[z71,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z72,z12,z5]),(0,[z0,z1,z50,z2,z3,z4,z5])],[(0,[z73,z0,z1,z2,z3,z5,z18]),(0,[z74,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z75,z3,z10,z5]),(1,[z0,z1,z2,z76,z4,z5]),(0,[z0,z1,z15,z2,z3,z5,z70]),(0,[z0,z1,z15,z2,z3,z77,z5]),(0,[z0,z1,z2,z3,z10,z78,z5])],[(0,[z0,z1,z2,z3,z10,z79,z5])],[(0,[z73,z21,z1,z2,z3,z4,z5]),(0,[z0,z80,z80,z1,z2,z3,z5]),(0,[z0,z1,z15,z3,z79,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z81])],[(0,[z0,z1,z2,z3,z23,z5,z82]),(0,[z0,z1,z2,z3,z83,z23,z5]),(0,[z0,z1,z2,z3,z23,z5,z18]),(0,[z84,z1,z2,z3,z4,z40,z5])],[(0,[z85,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z86,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z87,z4,z5]),(0,[z88,z0,z1,z2,z3,z12,z5]),(1,[z0,z1,z2,z3,z89,z5]),(0,[z0,z46,z90,z1,z2,z3,z4]),(0,[z0,z91,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z44,z5])],[(0,[z0,z1,z2,z3,z12,z19,z5]),(0,[z0,z92,z1,z2,z3,z4,z5]),(0,[z0,z93,z94,z1,z2,z3,z5])],[(0,[z7,z0,z1,z2,z95,z4,z5]),(0,[z0,z42,z1,z2,z3,z10,z5])],[(0,[z0,z1,z96,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z23,z5,z97]),(0,[z0,z1,z2,z3,z4,z5,z82])],[(0,[z98,z0,z1,z33,z2,z3,z5]),(0,[z71,z0,z1,z2,z3,z99,z5]),(0,[z0,z1,z2,z3,z4,z5,z100])],[(0,[z0,z1,z2,z3,z4,z5,z101]),(1,[z0,z102,z2,z3,z4,z5]),(0,[z7,z0,z102,z2,z3,z4,z5]),(0,[z0,z103,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z12,z5]),(0,[z0,z104,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z5,z105,z106]),(0,[z0,z1,z2,z107,z3,z4,z5]),(0,[z0,z1,z2,z108,z3,z4,z5])],[(0,[z98,z0,z1,z15,z2,z3,z5]),(0,[z71,z0,z1,z22,z3,z4,z5]),(0,[z0,z93,z1,z2,z109,z3,z5])]],
   [[(0,[z31,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z110,z3,z4,z5]),(1,[z0,z111,z1,z2,z3,z5]),(0,[z0,z1,z2,z43,z4,z5,z97]),(0,[z0,z1,z2,z3,z4,z5,z97])],[(0,[z0,z1,z2,z3,z12,z5,z105]),(0,[z0,z112,z1,z2,z3,z23,z5]),(1,[z0,z1,z2,z3,z113,z5]),(0,[z0,z1,z2,z3,z4,z114,z5]),(0,[z0,z1,z3,z95,z79,z4,z5]),(0,[z0,z1,z2,z3,z5,z18,z115])],[(0,[z0,z1,z2,z3,z4,z5,z116]),(0,[z37,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z117,z4,z5]),(0,[z0,z80,z1,z2,z3,z118,z5])],[(0,[z0,z1,z22,z3,z95,z4,z5]),(0,[z37,z0,z1,z2,z3,z23,z5]),(0,[z0,z119,z1,z2,z4,z5,z105])],[(0,[z0,z93,z1,z120,z2,z3,z5])],[(0,[z0,z121,z1,z2,z3,z4,z5]),(0,[z0,z38,z1,z15,z2,z3,z5]),(1,[z0,z46,z2,z3,z4,z67]),(1,[z0,z122,z1,z3,z4,z5])],[(0,[z0,z93,z1,z2,z3,z4,z5])],[(1,[z0,z1,z123,z2,z3,z5]),(0,[z0,z1,z124,z2,z3,z4,z5])],[(0,[z0,z93,z1,z1,z2,z3,z5]),(0,[z0,z1,z125,z2,z43,z4,z5]),(0,[z0,z126,z1,z2,z3,z4,z5])],[(1,[z0,z127,z1,z2,z3,z4]),(0,[z0,z80,z1,z2,z128,z3,z5]),(1,[z0,z103,z1,z2,z3,z5]),(0,[z0,z90,z1,z33,z2,z3,z5]),(0,[z0,z1,z129,z2,z3,z4,z5]),(0,[z0,z1,z130,z2,z3,z4,z5])],[(0,[z0,z1,z123,z2,z128,z3,z5]),(0,[z0,z1,z2,z3,z4,z131,z5]),(0,[z0,z132,z1,z2,z3,z10,z5]),(0,[z0,z80,z1,z2,z43,z3,z5]),(0,[z133,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z134,z5]),(0,[z0,z1,z2,z3,z10,z19,z5])],[(0,[z0,z1,z2,z135,z3,z4,z5]),(0,[z0,z1,z136,z2,z3,z5,z18])],[(0,[z0,z1,z137,z2,z3,z23,z5]),(0,[z138,z0,z1,z2,z3,z4,z5]),(0,[z0,z90,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z139,z5])],[(0,[z0,z1,z2,z140,z3,z23,z5]),(0,[z84,z0,z13,z1,z2,z3,z4]),(0,[z88,z0,z1,z141,z3,z4,z5]),(0,[z133,z0,z1,z15,z2,z3,z5])],[(0,[z0,z1,z22,z2,z3,z4,z5]),(0,[z1,z2,z75,z3,z72,z4,z5])],[(0,[z0,z142,z1,z2,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z12,z5]),(0,[z0,z80,z1,z2,z3,z95,z5])]],
   [[(0,[z0,z1,z2,z3,z143,z5,z18]),(1,[z0,z1,z130,z3,z4,z5])],[],[(1,[z0,z1,z2,z3,z144,z5]),(0,[z0,z1,z145,z2,z3,z12,z5]),(0,[z0,z1,z2,z146,z3,z4,z5]),(0,[z0,z1,z33,z147,z2,z3,z5]),(0,[z0,z1,z14,z2,z3,z5,z18]),(0,[z148,z0,z1,z2,z3,z10,z5])],[(0,[z0,z1,z15,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z4,z149,z5]),(0,[z0,z1,z2,z3,z150,z4,z5]),(0,[z0,z1,z2,z3,z4,z151,z5]),(0,[z0,z1,z2,z152,z3,z10,z5])],[(0,[z0,z153,z1,z2,z3,z4,z5]),(0,[z0,z26,z13,z1,z2,z3,z5]),(0,[z0,z1,z15,z154,z2,z3,z5])],[(0,[z0,z1,z2,z141,z3,z12,z5]),(0,[z0,z46,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z155,z5]),(0,[z0,z80,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z156,z5])],[(0,[z0,z1,z157,z2,z3,z4,z5])],[(1,[z98,z145,z2,z3,z4,z5]),(0,[z0,z21,z1,z2,z3,z12,z5]),(0,[z0,z1,z120,z2,z3,z4,z5])],[(0,[z0,z1,z158,z145,z3,z4,z5]),(0,[z88,z0,z1,z66,z3,z4,z5]),(0,[z0,z93,z159,z1,z2,z3,z5])],[(0,[z0,z1,z2,z160,z3,z23,z5]),(0,[z0,z1,z2,z161,z3,z5,z18])],[(0,[z0,z93,z1,z2,z141,z3,z5]),(0,[z0,z80,z1,z2,z3,z5,z97]),(1,[z0,z1,z2,z3,z162,z5])],[(0,[z71,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z163,z2,z3,z4,z5]),(1,[z0,z1,z164,z2,z3,z5])],[(0,[z0,z165,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z166]),(0,[z0,z1,z125,z2,z3,z10,z5]),(0,[z0,z1,z2,z161,z3,z4,z44])],[(0,[z0,z1,z2,z3,z4,z5,z167]),(0,[z0,z1,z2,z3,z4,z5,z168]),(1,[z0,z1,z33,z3,z143,z5])],[(0,[z0,z1,z2,z3,z89,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z169]),(0,[z0,z1,z2,z43,z3,z170,z5]),(0,[z171,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z172,z3,z4,z5])]],
   [[(1,[z88,z0,z141,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z173]),(0,[z0,z1,z2,z3,z4,z5,z36])],[(0,[z0,z1,z2,z3,z4,z5,z174]),(0,[z0,z1,z2,z3,z4,z175,z5]),(0,[z0,z1,z33,z33,z2,z3,z5])],[(0,[z0,z1,z2,z3,z83,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z176]),(0,[z0,z1,z2,z3,z177,z4,z5])],[(1,[z0,z1,z178,z2,z3,z5])],[],[(0,[z0,z179,z1,z2,z3,z4,z5]),(0,[z0,z93,z1,z14,z2,z3,z5]),(0,[z0,z1,z2,z180,z3,z4,z5])],[(0,[z181,z0,z93,z1,z2,z3,z5]),(0,[z84,z0,z93,z1,z2,z3,z5]),(0,[z0,z93,z1,z2,z3,z182,z5])],[(0,[z0,z132,z145,z2,z3,z4,z5]),(0,[z181,z0,z1,z2,z3,z23,z5]),(0,[z84,z0,z1,z2,z3,z23,z5]),(0,[z0,z183,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z54,z5]),(0,[z0,z1,z2,z3,z113,z23,z5]),(0,[z0,z93,z1,z2,z161,z3,z5]),(0,[z0,z1,z184,z33,z2,z3,z5])],[(1,[z73,z21,z2,z3,z4,z5]),(0,[z0,z1,z2,z128,z3,z23,z5]),(0,[z0,z1,z2,z185,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z5,z97])],[(1,[z0,z1,z2,z3,z5,z186])],[(0,[z0,z1,z2,z3,z187,z4,z5]),(0,[z0,z1,z188,z33,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z189,z5]),(0,[z0,z1,z2,z3,z4,z5,z190]),(0,[z0,z1,z191,z14,z2,z3,z5])],[(0,[z0,z112,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z39,z5]),(0,[z0,z2,z160,z3,z11,z4,z5])],[(0,[z0,z1,z120,z2,z3,z23,z5])],[(0,[z37,z0,z1,z2,z3,z4,z5]),(0,[z192,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z193,z3,z12,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z194,z5]),(0,[z195,z0,z1,z15,z2,z3,z5])],[(0,[z0,z1,z2,z196,z3,z4,z5]),(0,[z0,z197,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z198,z3,z4,z5]),(0,[z0,z1,z2,z95,z4,z5,z97]),(0,[z0,z1,z2,z3,z4,z5,z199]),(0,[z0,z1,z2,z3,z44,z5,z35])],[(0,[z200,z0,z1,z2,z3,z4,z5]),(0,[z0,z93,z1,z2,z3,z201,z5]),(0,[z0,z1,z2,z3,z4,z202,z5]),(0,[z0,z1,z2,z203,z3,z4,z5])],[],[(0,[z31,z0,z1,z128,z3,z4,z5]),(0,[z0,z1,z204,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z205,z4,z5])],[(0,[z56,z0,z80,z1,z2,z3,z5]),(0,[z0,z206,z1,z2,z3,z4,z5])],[(0,[z181,z192,z1,z2,z3,z4,z5]),(1,[z192,z1,z2,z3,z12,z5])],[(1,[z0,z207,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z208,z5]),(0,[z0,z1,z209,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z210]),(0,[z0,z1,z137,z2,z3,z4,z5]),(0,[z0,z1,z120,z211,z3,z4,z5])],[(0,[z0,z1,z145,z2,z3,z5,z18]),(0,[z0,z1,z2,z140,z3,z4,z5]),(0,[z0,z1,z212,z2,z3,z4,z5])],[(0,[z0,z1,z2,z43,z3,z10,z5]),(0,[z213,z0,z1,z2,z3,z4,z5])],[(0,[z0,z52,z1,z2,z3,z5,z18])],[(0,[z0,z1,z2,z141,z3,z5,z18])],[(0,[z0,z1,z2,z3,z23,z214,z5]),(1,[z0,z1,z3,z4,z5,z215])],[(0,[z98,z0,z1,z2,z3,z10,z5]),(0,[z1,z2,z3,z23,z4,z12,z5]),(0,[z0,z1,z2,z216,z3,z4,z5]),(0,[z0,z217,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z218,z4,z5]),(0,[z0,z52,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z3,z4,z5,z18])],[(0,[z0,z219,z1,z2,z3,z4,z5]),(0,[z220,z0,z1,z2,z3,z4,z5]),(0,[z221,z0,z1,z2,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z2,z75,z3,z23,z5]),(0,[z222,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z83,z5]),(0,[z0,z1,z15,z2,z3,z4,z5])]],
   [[(0,[z31,z0,z1,z33,z2,z3,z5]),(1,[z0,z1,z223,z2,z3,z5]),(0,[z7,z0,z132,z1,z2,z4,z5]),(0,[z0,z80,z1,z2,z3,z72,z5]),(1,[z0,z159,z66,z3,z4,z5]),(0,[z0,z80,z1,z2,z152,z3,z5]),(0,[z0,z224,z1,z2,z3,z4,z5]),(0,[z225,z0,z1,z2,z3,z4,z5])],[],[(0,[z88,z0,z80,z1,z2,z3,z5]),(0,[z0,z66,z2,z141,z3,z4,z5])],[],[(0,[z226,z0,z1,z145,z3,z4,z5]),(0,[z0,z1,z2,z3,z227,z4,z5]),(0,[z0,z1,z2,z3,z228,z4,z5])],[(0,[z192,z1,z2,z3,z4,z12,z5]),(0,[z0,z1,z229,z2,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z4,z5]),(0,[z0,z38,z1,z33,z2,z3,z5]),(0,[z0,z42,z93,z1,z2,z3,z5]),(0,[z0,z93,z1,z125,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z230,z5]),(0,[z0,z1,z33,z231,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z232,z5]),(0,[z0,z42,z1,z2,z3,z23,z5]),(0,[z0,z2,z3,z83,z4,z233,z5]),(0,[z0,z1,z3,z95,z4,z5,z70])],[(1,[z0,z20,z1,z2,z3,z5]),(0,[z0,z1,z33,z22,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z234]),(0,[z0,z1,z2,z3,z4,z235,z5]),(0,[z0,z1,z120,z130,z3,z4,z5]),(0,[z0,z1,z2,z236,z3,z4,z5])],[],[(0,[z0,z127,z1,z2,z3,z4,z5]),(0,[z37,z0,z1,z2,z95,z4,z5])],[(0,[z0,z1,z2,z3,z4,z237,z5]),(0,[z0,z1,z125,z3,z79,z4,z5]),(1,[z0,z90,z1,z3,z4,z70]),(0,[z0,z1,z2,z3,z10,z238,z5])],[(0,[z0,z1,z2,z239,z3,z4,z5]),(0,[z0,z1,z240,z2,z3,z4,z5]),(0,[z0,z93,z1,z2,z3,z5,z105]),(0,[z0,z1,z241,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z242]),(0,[z0,z1,z2,z3,z11,z5,z18]),(0,[z0,z1,z33,z2,z243,z3,z5]),(0,[z0,z90,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z3,z40,z5,z18]),(0,[z0,z244,z1,z2,z3,z4,z5]),(0,[z0,z80,z42,z1,z2,z3,z5]),(0,[z133,z0,z1,z2,z3,z10,z5])],[(0,[z245,z0,z1,z2,z3,z4,z5]),(0,[z246,z0,z1,z2,z3,z4,z5]),(0,[z7,z0,z1,z2,z75,z4,z5]),(0,[z247,z0,z1,z2,z3,z4,z5]),(0,[z84,z0,z1,z2,z3,z4,z40]),(0,[z0,z80,z1,z66,z2,z3,z5]),(0,[z248,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z184,z22,z2,z3,z5])],[(1,[z181,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z249,z4,z5]),(0,[z0,z1,z2,z3,z4,z250,z5]),(0,[z0,z1,z2,z3,z251,z4,z5])]],
   [[(0,[z0,z80,z1,z145,z2,z3,z5]),(0,[z71,z0,z1,z128,z3,z4,z5]),(0,[z0,z1,z252,z2,z3,z4,z5]),(0,[z253,z0,z1,z2,z3,z4,z5]),(0,[z0,z93,z1,z2,z3,z5,z186]),(0,[z0,z1,z191,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z254,z77,z5]),(1,[z0,z9,z1,z2,z3,z5])],[(0,[z0,z1,z33,z2,z3,z255,z5])],[(0,[z0,z1,z33,z2,z256,z3,z5])],[(0,[z7,z0,z1,z2,z3,z12,z5]),(0,[z181,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z12,z5]),(0,[z84,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z141,z3,z5]),(0,[z0,z90,z159,z1,z3,z4,z5]),(0,[z0,z26,z93,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z113,z4,z5]),(0,[z0,z1,z2,z11,z95,z4,z5]),(0,[z0,z1,z33,z2,z3,z143,z5]),(0,[z0,z1,z2,z3,z5,z18,z257])],[(0,[z0,z1,z2,z128,z3,z4,z5]),(0,[z0,z1,z2,z3,z40,z5,z234]),(0,[z0,z52,z1,z258,z3,z4,z5])],[(0,[z192,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z12,z5,z18]),(0,[z0,z132,z1,z2,z3,z23,z5]),(0,[z56,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z259,z3,z4,z5])],[(0,[z260,z0,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z72,z4,z5]),(0,[z0,z261,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z262,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z263,z5]),(0,[z0,z264,z1,z2,z3,z4,z5]),(0,[z0,z9,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z265]),(0,[z0,z1,z2,z3,z4,z5,z266]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z1,z147,z2,z3,z4,z5]),(0,[z0,z1,z2,z161,z4,z44,z5])],[(0,[z56,z1,z2,z3,z4,z5,z105]),(0,[z0,z1,z2,z3,z267,z4,z5])],[(0,[z71,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z12,z5,z97]),(0,[z0,z1,z160,z3,z268,z4,z5]),(0,[z0,z1,z269,z2,z3,z10,z5])],[(0,[z73,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z72,z5,z18])],[(0,[z0,z1,z33,z2,z3,z233,z5]),(1,[z0,z1,z2,z3,z238,z5])],[(0,[z270,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z23,z271,z5]),(0,[z0,z1,z15,z14,z2,z3,z5]),(0,[z0,z272,z1,z2,z3,z4,z5])],[(0,[z73,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z273,z4,z5]),(0,[z37,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z274,z3,z23,z5]),(0,[z0,z1,z2,z160,z95,z4,z5]),(0,[z0,z1,z33,z2,z160,z3,z5]),(0,[z0,z46,z80,z1,z2,z3,z5]),(0,[z0,z1,z15,z2,z3,z182,z5]),(1,[z0,z1,z2,z3,z5,z8])]],
   [[(0,[z0,z1,z2,z3,z4,z275,z5]),(0,[z0,z1,z33,z2,z3,z276,z5])],[(0,[z0,z1,z277,z2,z3,z4,z5]),(0,[z0,z1,z65,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z10,z95,z5]),(0,[z0,z1,z15,z2,z161,z3,z5]),(0,[z0,z278,z1,z2,z3,z4,z5])],[(0,[z71,z1,z2,z128,z3,z4,z5]),(1,[z7,z1,z2,z72,z4,z5]),(0,[z56,z0,z1,z2,z3,z237,z5]),(0,[z88,z0,z1,z2,z3,z5,z18]),(0,[z0,z279,z1,z2,z3,z4,z5])],[(0,[z0,z1,z33,z2,z3,z10,z5])],[(1,[z1,z2,z3,z23,z12,z5]),(0,[z181,z1,z2,z3,z23,z4,z5]),(0,[z0,z66,z2,z3,z4,z182,z5]),(0,[z0,z80,z2,z3,z4,z233,z5])],[(1,[z0,z112,z1,z2,z3,z5]),(0,[z280,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z281]),(0,[z0,z52,z1,z2,z161,z4,z5])],[(0,[z282,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z3,z268,z4,z5])],[(0,[z0,z283,z1,z145,z2,z3,z5]),(0,[z0,z42,z1,z3,z95,z4,z5]),(0,[z0,z1,z2,z284,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z285]),(0,[z0,z1,z2,z3,z10,z5,z18])],[(0,[z0,z1,z209,z2,z3,z12,z5]),(0,[z0,z1,z125,z2,z3,z23,z5]),(0,[z0,z1,z33,z2,z3,z40,z5]),(0,[z0,z1,z2,z3,z4,z5,z286])],[(0,[z0,z287,z1,z2,z3,z4,z5]),(0,[z0,z1,z288,z2,z3,z4,z5]),(0,[z0,z289,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z290,z5]),(0,[z0,z159,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z291,z160,z3,z5])],[(0,[z0,z1,z2,z3,z292,z4,z5]),(0,[z0,z1,z2,z75,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z293,z5]),(0,[z0,z1,z2,z3,z4,z5,z34])],[(0,[z0,z93,z1,z2,z294,z3,z5]),(0,[z0,z93,z1,z2,z3,z5,z67]),(0,[z0,z1,z2,z3,z77,z5,z18])],[(0,[z0,z1,z2,z295,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z296,z5]),(1,[z0,z1,z2,z203,z4,z5]),(1,[z0,z1,z2,z3,z53,z5]),(0,[z0,z1,z2,z243,z3,z10,z5])],[(0,[z0,z1,z2,z3,z297,z4,z5]),(0,[z0,z1,z178,z33,z2,z3,z5]),(0,[z0,z1,z231,z2,z3,z4,z5]),(1,[z0,z298,z1,z2,z3,z5]),(0,[z0,z111,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z299,z3,z4,z5]),(0,[z0,z1,z66,z2,z3,z10,z5]),(0,[z0,z1,z125,z43,z3,z4,z5])]],
   [[(0,[z0,z103,z1,z2,z3,z12,z5]),(0,[z0,z93,z1,z2,z3,z79,z5])],[(0,[z0,z93,z2,z3,z83,z4,z5])],[(0,[z0,z1,z2,z3,z300,z4,z5]),(0,[z0,z42,z1,z2,z3,z4,z5]),(0,[z0,z42,z1,z125,z3,z4,z5])],[(0,[z0,z1,z2,z110,z3,z12,z5])],[(0,[z0,z1,z33,z2,z3,z11,z5]),(0,[z0,z93,z1,z2,z3,z44,z5]),(0,[z0,z1,z2,z3,z301,z4,z5]),(0,[z0,z1,z2,z302,z3,z4,z5]),(0,[z0,z1,z2,z3,z53,z4,z5]),(1,[z0,z1,z2,z3,z5,z81])],[(0,[z0,z303,z1,z145,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z304]),(0,[z0,z1,z223,z15,z2,z3,z5]),(0,[z0,z52,z1,z2,z3,z305,z5])],[(0,[z306,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z273,z23,z5]),(0,[z0,z1,z2,z3,z4,z5,z307]),(0,[z0,z1,z2,z3,z4,z308,z5])],[(0,[z0,z1,z2,z3,z4,z309,z5]),(0,[z0,z1,z2,z310,z3,z4,z5]),(0,[z0,z1,z311,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z312,z4,z5])],[(0,[z0,z38,z132,z2,z3,z4,z5]),(0,[z0,z1,z2,z313,z3,z4,z5]),(1,[z0,z1,z2,z3,z251,z5]),(0,[z0,z314,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z305,z5])],[(1,[z0,z283,z1,z2,z3,z5]),(0,[z192,z0,z80,z1,z2,z3,z5]),(0,[z0,z93,z1,z2,z3,z12,z5]),(1,[z0,z1,z2,z3,z187,z5]),(0,[z0,z13,z1,z2,z3,z5,z18])],[(0,[z0,z315,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z82]),(0,[z0,z111,z13,z1,z2,z3,z5]),(0,[z0,z1,z3,z4,z77,z5,z70]),(1,[z0,z1,z2,z3,z5,z18])],[],[(0,[z0,z1,z2,z3,z316,z4,z5]),(0,[z0,z1,z2,z317,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z152,z4,z276,z5])],[(0,[z1,z22,z2,z128,z3,z4,z5]),(0,[z0,z90,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z318,z5])],[(0,[z0,z1,z2,z319,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z320,z5]),(0,[z0,z1,z15,z125,z2,z3,z5]),(0,[z0,z321,z1,z2,z3,z4,z5])],[(0,[z88,z0,z46,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z5,z18])]],
   [[(0,[z0,z26,z1,z2,z3,z4,z5])],[(0,[z0,z21,z1,z2,z3,z5,z18]),(0,[z0,z1,z22,z2,z3,z12,z5]),(0,[z0,z1,z322,z2,z3,z4,z5]),(0,[z0,z80,z1,z15,z2,z3,z5])],[(0,[z0,z132,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z3,z10,z5,z5])],[(0,[z181,z0,z1,z2,z3,z12,z5]),(1,[z56,z1,z2,z3,z4,z105]),(1,[z0,z1,z2,z3,z5,z234]),(0,[z0,z1,z2,z323,z3,z4,z5])],[(0,[z324,z0,z1,z2,z3,z4,z5]),(0,[z325,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z214,z5]),(0,[z326,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z81,z18])],[(0,[z0,z1,z2,z3,z4,z327,z5]),(0,[z0,z93,z1,z2,z3,z19,z5]),(1,[z0,z1,z328,z2,z3,z5])],[(1,[z0,z1,z2,z3,z329,z5]),(0,[z7,z0,z1,z2,z3,z329,z5]),(0,[z0,z38,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z330,z3,z4,z5]),(0,[z0,z331,z2,z3,z4,z5,z70])],[(0,[z98,z0,z93,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z131,z5]),(0,[z0,z1,z2,z3,z182,z5,z8]),(0,[z0,z1,z2,z17,z3,z276,z5]),(0,[z0,z1,z2,z332,z3,z4,z5])],[(0,[z98,z0,z1,z2,z3,z23,z5]),(0,[z31,z0,z159,z1,z3,z4,z5]),(0,[z0,z1,z120,z2,z3,z12,z5]),(0,[z148,z0,z1,z2,z3,z4,z5]),(0,[z333,z0,z1,z2,z3,z4,z5])],[(0,[z0,z112,z21,z1,z2,z3,z5]),(0,[z0,z1,z2,z274,z3,z4,z5]),(0,[z88,z0,z1,z15,z2,z3,z5]),(0,[z0,z159,z1,z3,z95,z4,z5]),(1,[z0,z1,z2,z3,z250,z5]),(0,[z0,z1,z2,z152,z3,z4,z5])],[(1,[z0,z42,z1,z95,z4,z5]),(0,[z0,z42,z1,z2,z95,z4,z5]),(1,[z0,z1,z2,z334,z3,z5]),(0,[z0,z1,z2,z17,z3,z10,z5])],[(0,[z335,z0,z1,z2,z3,z4,z5])],[(0,[z336,z0,z1,z2,z3,z4,z5]),(0,[z0,z122,z1,z2,z3,z4,z5])],[(0,[z37,z0,z132,z1,z2,z4,z5]),(0,[z0,z80,z1,z2,z3,z5,z304]),(0,[z0,z1,z2,z185,z3,z5,z67]),(0,[z0,z1,z125,z3,z4,z5,z70]),(0,[z0,z1,z33,z2,z3,z5,z70]),(0,[z0,z1,z33,z2,z3,z77,z5])]],
   [[(0,[z337,z0,z1,z2,z3,z4,z5])],[(0,[z0,z159,z1,z3,z4,z77,z5]),(1,[z0,z1,z338,z2,z3,z5]),(1,[z0,z2,z3,z4,z5,z286])],[(0,[z0,z1,z2,z3,z23,z143,z5]),(1,[z280,z0,z1,z2,z3,z5])],[(0,[z339,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z340,z5]),(0,[z0,z1,z2,z3,z341,z4,z5]),(0,[z0,z1,z2,z3,z342,z5,z70])],[(0,[z0,z1,z2,z343,z3,z4,z5]),(1,[z0,z1,z2,z3,z155,z5]),(0,[z0,z1,z2,z344,z3,z4,z5]),(0,[z0,z1,z125,z2,z3,z4,z5]),(1,[z0,z1,z258,z3,z4,z5])],[(0,[z345,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z83,z12,z5]),(0,[z0,z1,z2,z3,z4,z40,z97]),(0,[z346,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z347,z2,z3,z4,z5]),(0,[z0,z93,z1,z2,z43,z3,z5]),(0,[z0,z1,z348,z2,z3,z10,z5])],[(0,[z0,z159,z1,z2,z3,z4,z5]),(0,[z0,z159,z1,z125,z3,z4,z5]),(0,[z0,z1,z2,z349,z3,z4,z5]),(0,[z0,z90,z93,z1,z2,z3,z5]),(0,[z0,z1,z350,z2,z3,z4,z5])],[(0,[z0,z90,z1,z2,z3,z23,z5])],[(0,[z0,z1,z223,z22,z2,z3,z5]),(1,[z0,z1,z120,z2,z152,z5])],[(0,[z0,z1,z2,z3,z113,z5,z105])],[(0,[z0,z1,z2,z3,z4,z351,z5]),(0,[z0,z1,z2,z352,z3,z4,z5]),(1,[z0,z1,z33,z125,z3,z5])],[(0,[z0,z1,z2,z3,z23,z233,z5]),(0,[z56,z0,z46,z1,z2,z3,z4]),(0,[z353,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z3,z4,z143,z5]),(0,[z0,z1,z2,z3,z5,z354,z18])],[(0,[z71,z0,z1,z2,z3,z355,z5]),(0,[z37,z0,z1,z2,z75,z4,z5]),(0,[z0,z1,z2,z3,z39,z4,z5]),(0,[z356,z0,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z83,z5]),(0,[z0,z1,z2,z3,z254,z4,z5]),(0,[z0,z52,z1,z357,z3,z4,z5])],[(0,[z71,z0,z1,z2,z3,z10,z5]),(0,[z7,z0,z80,z1,z2,z3,z5]),(1,[z0,z80,z1,z2,z3,z5]),(0,[z358,z0,z93,z1,z2,z3,z5])],[(0,[z98,z0,z145,z2,z3,z4,z5]),(1,[z226,z0,z1,z3,z4,z5]),(0,[z73,z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z2,z3,z23,z276,z5]),(0,[z0,z1,z2,z359,z3,z4,z5])],[(1,[z0,z52,z1,z2,z4,z97])]],
   [[(0,[z0,z1,z2,z109,z3,z4,z5])],[(0,[z0,z60,z1,z33,z2,z3,z5])],[(0,[z0,z1,z2,z152,z3,z23,z5])],[(0,[z98,z73,z1,z2,z3,z4,z5]),(0,[z0,z1,z360,z2,z3,z4,z5]),(0,[z0,z90,z1,z14,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z97,z18])],[(0,[z0,z80,z1,z22,z2,z3,z5]),(0,[z0,z1,z2,z3,z79,z23,z5]),(0,[z0,z93,z1,z2,z17,z3,z5]),(0,[z0,z1,z2,z3,z182,z5,z18]),(0,[z0,z52,z1,z33,z2,z3,z5]),(0,[z0,z90,z1,z2,z341,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z361])],[(0,[z0,z1,z145,z15,z2,z3,z5]),(0,[z71,z0,z159,z1,z3,z4,z5]),(1,[z0,z1,z362,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z5,z67]),(0,[z0,z1,z2,z3,z4,z5,z115]),(1,[z0,z1,z2,z17,z276,z5])],[(1,[z0,z1,z158,z3,z4,z5]),(0,[z0,z207,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z75,z3,z5]),(0,[z0,z1,z2,z3,z23,z40,z5]),(0,[z0,z1,z2,z3,z4,z271,z5])],[(0,[z0,z93,z21,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z363,z4,z5]),(0,[z0,z1,z364,z2,z3,z4,z5]),(0,[z0,z365,z1,z2,z3,z4,z5]),(0,[z0,z112,z80,z1,z2,z3,z5]),(0,[z366,z0,z93,z1,z2,z3,z5]),(0,[z0,z52,z1,z15,z2,z3,z5])],[(0,[z367,z0,z1,z2,z3,z4,z5]),(0,[z0,z132,z1,z2,z160,z4,z5]),(0,[z0,z80,z1,z2,z243,z3,z5]),(0,[z0,z1,z2,z3,z368,z4,z5])],[(0,[z37,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z369,z4,z5]),(0,[z0,z1,z2,z370,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z79,z5])],[(0,[z7,z37,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z40,z5]),(0,[z0,z1,z2,z371,z3,z4,z5]),(0,[z372,z0,z1,z2,z3,z4,z5])],[(0,[z0,z52,z1,z2,z4,z5,z97])],[(0,[z7,z0,z1,z2,z72,z4,z5]),(0,[z0,z1,z15,z2,z3,z44,z5])],[(0,[z0,z1,z125,z2,z95,z4,z5])],[(0,[z0,z1,z33,z2,z3,z23,z5]),(0,[z0,z91,z1,z2,z3,z4,z5])]],
   [[(0,[z373,z0,z1,z2,z3,z4,z5]),(0,[z0,z374,z1,z2,z3,z4,z5]),(0,[z0,z375,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z161,z43,z4,z5]),(0,[z0,z1,z178,z2,z3,z10,z5])],[(0,[z376,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z105,z18]),(0,[z0,z80,z1,z2,z3,z143,z5]),(0,[z0,z1,z2,z3,z78,z4,z5])],[(0,[z0,z1,z15,z2,z3,z12,z5]),(1,[z0,z1,z2,z3,z308,z5]),(0,[z377,z0,z1,z2,z3,z5,z18])],[],[(0,[z0,z1,z2,z3,z378,z4,z5]),(0,[z0,z1,z2,z3,z238,z4,z5])],[(0,[z7,z0,z52,z1,z2,z4,z5]),(0,[z0,z1,z15,z2,z379,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z257])],[(0,[z98,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z184,z2,z3,z23,z5]),(0,[z0,z38,z2,z3,z11,z4,z5]),(0,[z0,z92,z80,z1,z2,z3,z5]),(1,[z0,z1,z380,z2,z3,z5])],[(1,[z0,z1,z2,z3,z208,z5]),(1,[z0,z1,z381,z2,z3,z5])],[(0,[z0,z1,z2,z160,z3,z12,z5]),(0,[z0,z1,z338,z2,z3,z4,z5])],[(0,[z37,z0,z1,z2,z72,z4,z5]),(0,[z0,z1,z2,z3,z382,z4,z5])],[(0,[z0,z1,z383,z2,z3,z4,z5]),(0,[z7,z0,z1,z2,z4,z44,z5]),(0,[z0,z80,z1,z2,z3,z233,z5]),(0,[z0,z1,z2,z3,z4,z5,z384])],[(0,[z0,z1,z66,z2,z3,z23,z5]),(0,[z0,z1,z2,z334,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z177,z5]),(0,[z0,z1,z2,z3,z4,z385,z5]),(0,[z0,z1,z2,z3,z276,z5,z18])],[(0,[z0,z1,z2,z386,z3,z4,z5]),(0,[z0,z80,z1,z2,z160,z3,z5])],[(0,[z7,z0,z1,z2,z3,z5,z18]),(0,[z0,z80,z1,z2,z3,z276,z5]),(0,[z0,z1,z2,z3,z4,z387,z5]),(0,[z0,z1,z14,z2,z3,z10,z5])],[(0,[z0,z1,z2,z388,z3,z4,z5]),(0,[z0,z1,z362,z160,z3,z4,z5]),(0,[z0,z90,z1,z3,z4,z5,z70])],[(0,[z0,z1,z15,z2,z3,z19,z5]),(0,[z0,z1,z2,z3,z389,z4,z5])]],
   [[(0,[z390,z0,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z10,z5]),(0,[z0,z1,z2,z3,z4,z5,z16])],[(0,[z0,z80,z1,z33,z2,z3,z5]),(0,[z0,z1,z15,z2,z2,z3,z5]),(0,[z0,z1,z2,z4,z44,z5,z97])],[(0,[z192,z0,z1,z15,z2,z3,z5]),(0,[z56,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z391,z3,z4,z5]),(0,[z0,z94,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z392,z5])],[(0,[z37,z0,z1,z2,z3,z208,z5]),(1,[z0,z1,z2,z3,z4,z393]),(0,[z0,z90,z1,z2,z3,z4,z5]),(0,[z0,z1,z394,z2,z3,z4,z5])],[(0,[z133,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z135,z4,z5]),(0,[z0,z1,z395,z2,z3,z4,z5]),(0,[z0,z1,z2,z161,z3,z10,z5])],[(0,[z0,z80,z1,z2,z3,z40,z5]),(1,[z0,z80,z93,z2,z3,z5]),(0,[z0,z1,z2,z256,z3,z4,z5])],[(0,[z84,z0,z1,z2,z3,z12,z5]),(0,[z0,z159,z1,z2,z3,z12,z5])],[(1,[z0,z1,z2,z3,z99,z5]),(0,[z0,z1,z15,z2,z3,z5,z105]),(0,[z0,z1,z2,z3,z44,z5,z18])],[(0,[z0,z1,z2,z128,z3,z12,z5]),(0,[z0,z1,z2,z396,z3,z4,z5])],[(0,[z37,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z43,z3,z23,z5]),(1,[z0,z1,z2,z3,z237,z5])],[(0,[z358,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z364,z3,z4,z5]),(0,[z7,z0,z1,z364,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z397,z5]),(0,[z0,z1,z2,z243,z3,z4,z18]),(0,[z398,z0,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z3,z4,z399,z5]),(0,[z0,z93,z1,z2,z3,z72,z5]),(0,[z88,z0,z1,z33,z2,z3,z5]),(0,[z0,z93,z1,z2,z152,z3,z5]),(0,[z400,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z401])],[(1,[z0,z1,z2,z3,z402,z5]),(0,[z31,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z23,z5,z70]),(0,[z0,z1,z2,z3,z23,z77,z5]),(0,[z0,z1,z2,z3,z403,z4,z5]),(0,[z0,z132,z2,z160,z3,z4,z5])],[(0,[z31,z0,z1,z2,z3,z23,z5]),(0,[z0,z1,z15,z2,z43,z3,z5]),(0,[z0,z1,z2,z3,z4,z170,z5])],[(0,[z0,z1,z2,z3,z404,z4,z5]),(0,[z0,z1,z2,z3,z4,z405,z5]),(1,[z0,z1,z2,z406,z3,z5]),(0,[z0,z1,z2,z406,z3,z5,z70])]],
   [[(0,[z0,z1,z33,z3,z95,z4,z5]),(0,[z0,z1,z2,z3,z79,z4,z5]),(1,[z0,z1,z2,z3,z254,z5]),(0,[z0,z1,z2,z407,z3,z4,z5])],[(1,[z0,z1,z15,z33,z3,z5]),(0,[z408,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z409]),(0,[z0,z1,z2,z410,z3,z4,z5]),(0,[z0,z46,z66,z2,z3,z4,z5]),(0,[z0,z38,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z70])],[(0,[z0,z38,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z4,z411,z5]),(0,[z0,z1,z269,z2,z3,z4,z5])],[(1,[z0,z412,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z413,z5]),(0,[z0,z1,z2,z3,z10,z40,z5]),(0,[z366,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z414,z3,z4,z5]),(0,[z0,z1,z2,z415,z3,z4,z5]),(0,[z213,z0,z1,z2,z3,z5,z18])],[(0,[z416,z0,z1,z15,z2,z3,z5])],[(0,[z417,z0,z1,z2,z3,z4,z5])],[(0,[z0,z93,z1,z2,z128,z3,z5])],[(0,[z418,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z17,z3,z23,z5]),(0,[z0,z93,z1,z66,z2,z3,z5]),(0,[z0,z1,z2,z3,z419,z4,z5]),(0,[z0,z1,z3,z79,z4,z143,z5]),(0,[z0,z1,z2,z3,z5,z100,z18])],[(0,[z0,z165,z80,z1,z2,z3,z5]),(0,[z0,z1,z420,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z421,z4,z5]),(0,[z133,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z143,z5])],[(0,[z133,z0,z1,z2,z3,z23,z5]),(0,[z0,z1,z33,z125,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z312,z5])],[(0,[z0,z145,z2,z3,z11,z4,z5]),(0,[z0,z0,z1,z2,z3,z23,z5]),(0,[z0,z93,z1,z380,z2,z3,z5]),(0,[z0,z1,z2,z422,z3,z4,z5]),(0,[z0,z1,z2,z3,z423,z4,z5])],[(0,[z0,z93,z1,z2,z3,z95,z5]),(0,[z0,z1,z380,z2,z3,z4,z5]),(0,[z0,z424,z1,z2,z3,z4,z5]),(0,[z0,z425,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z17,z3,z5])],[(0,[z0,z132,z21,z2,z3,z4,z5]),(0,[z0,z1,z2,z75,z3,z12,z5]),(0,[z0,z1,z426,z2,z3,z4,z5])],[(0,[z427,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z428,z4,z5]),(0,[z429,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z5,z18]),(0,[z0,z1,z2,z3,z430,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z431])],[(0,[z0,z1,z164,z2,z3,z4,z5])],[(0,[z0,z1,z2,z432,z3,z4,z5]),(0,[z0,z1,z184,z2,z3,z4,z5]),(0,[z0,z1,z2,z379,z3,z4,z5]),(0,[z0,z90,z1,z2,z3,z433,z5])],[(0,[z0,z1,z2,z3,z12,z399,z5]),(0,[z0,z1,z2,z3,z95,z23,z5]),(0,[z0,z1,z2,z3,z4,z233,z5]),(0,[z0,z93,z1,z2,z3,z5,z18])],[(0,[z0,z1,z2,z434,z3,z4,z5]),(0,[z195,z88,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z435])],[(0,[z0,z1,z145,z33,z2,z3,z5]),(0,[z0,z42,z1,z2,z3,z12,z5]),(0,[z0,z1,z188,z2,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z4,z393]),(0,[z0,z13,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z312,z44,z5])],[(0,[z7,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z291,z3,z4,z5]),(0,[z0,z111,z1,z2,z3,z4,z5]),(1,[z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z436,z5]),(0,[z0,z1,z2,z3,z4,z276,z5]),(0,[z0,z52,z1,z2,z3,z10,z5])],[(0,[z0,z1,z66,z2,z3,z4,z5]),(0,[z437,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z201,z4,z5]),(0,[z0,z1,z2,z3,z5,z18,z106])],[(0,[z98,z0,z1,z2,z3,z144,z5]),(0,[z0,z1,z2,z3,z4,z355,z5]),(0,[z71,z0,z93,z1,z2,z3,z5]),(1,[z0,z438,z1,z2,z3,z4]),(0,[z0,z93,z1,z2,z3,z5,z97]),(0,[z0,z46,z1,z33,z2,z3,z5]),(0,[z0,z1,z439,z2,z3,z4,z5])],[(0,[z71,z0,z1,z2,z3,z23,z5]),(1,[z0,z1,z2,z185,z3,z5])],[(0,[z0,z1,z2,z3,z4,z440,z5]),(1,[z0,z1,z2,z3,z5,z34]),(0,[z0,z1,z191,z2,z3,z5,z18])],[(1,[z0,z441,z1,z2,z4,z5]),(0,[z0,z1,z22,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z442,z5]),(0,[z0,z46,z1,z15,z2,z3,z5]),(0,[z0,z1,z357,z2,z3,z4,z5])],[(0,[z443,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z444,z4,z5]),(0,[z84,z0,z1,z2,z3,z187,z5]),(0,[z0,z80,z1,z2,z3,z5,z70]),(0,[z0,z80,z1,z2,z3,z77,z5]),(0,[z0,z1,z2,z3,z5,z18,z445])],[(0,[z446,z0,z1,z2,z3,z4,z5]),(0,[z447,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z448,z2,z3,z4,z5]),(0,[z0,z21,z1,z15,z2,z3,z5]),(0,[z181,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z449,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z10,z83,z5]),(0,[z0,z450,z1,z2,z3,z4,z5])],[(0,[z0,z1,z451,z2,z3,z4,z5]),(0,[z0,z1,z452,z33,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z453,z5]),(0,[z0,z46,z1,z2,z3,z454,z5]),(0,[z0,z1,z15,z338,z2,z3,z5])],[(1,[z0,z455,z2,z3,z4,z5]),(0,[z7,z0,z455,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z456,z4,z5]),(0,[z0,z1,z2,z3,z4,z105,z97]),(0,[z0,z1,z2,z3,z4,z293,z5])],[(0,[z0,z1,z22,z2,z135,z4,z5]),(1,[z0,z1,z2,z3,z457,z5]),(0,[z0,z1,z2,z3,z12,z143,z5]),(1,[z0,z1,z2,z3,z458,z5]),(0,[z0,z1,z3,z4,z5,z215,z67]),(0,[z0,z459,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z243,z3,z18])],[(0,[z0,z460,z1,z2,z3,z4,z5])],[(1,[z31,z1,z22,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z304]),(0,[z461,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z462,z4,z5]),(0,[z0,z463,z1,z2,z3,z4,z5]),(0,[z0,z1,z120,z2,z3,z5,z18])],[(0,[z0,z1,z2,z3,z464,z4,z5]),(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z0,z132,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z43,z3,z4,z5]),(0,[z0,z1,z2,z17,z4,z276,z5])],[(0,[z0,z1,z2,z3,z11,z10,z5]),(0,[z0,z80,z132,z1,z2,z3,z5])],[(0,[z0,z102,z1,z2,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z249,z5]),(1,[z0,z1,z2,z3,z305,z5])],[(0,[z0,z1,z2,z3,z4,z465,z5]),(0,[z0,z1,z2,z211,z3,z4,z5]),(0,[z0,z1,z2,z466,z3,z10,z5])],[(1,[z0,z1,z184,z2,z3,z5])],[(0,[z31,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z14,z2,z3,z5]),(0,[z0,z90,z1,z2,z3,z4,z77])],[(0,[z73,z0,z1,z2,z3,z467,z5]),(0,[z0,z1,z2,z3,z12,z233,z5]),(0,[z0,z132,z1,z2,z11,z4,z5]),(0,[z0,z1,z33,z2,z3,z182,z5]),(0,[z0,z1,z2,z3,z10,z5,z70])],[(0,[z0,z1,z2,z468,z3,z4,z5]),(0,[z0,z1,z2,z243,z3,z23,z5]),(0,[z469,z0,z1,z15,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z470,z5]),(0,[z195,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z33,z2,z161,z3,z5])],[(0,[z73,z0,z145,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z276,z5]),(0,[z0,z1,z2,z152,z3,z12,z5]),(0,[z0,z471,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z243,z3,z4,z19])],[(0,[z0,z1,z2,z472,z3,z4,z5]),(0,[z0,z1,z66,z2,z3,z89,z5]),(0,[z0,z38,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z83,z5,z18])]],
   [[(0,[z0,z1,z2,z3,z79,z12,z5]),(0,[z0,z1,z473,z2,z3,z23,z5])],[(0,[z474,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z475,z5]),(0,[z56,z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z476,z2,z3,z4,z5]),(0,[z0,z298,z1,z2,z3,z4,z5])],[(0,[z192,z0,z1,z33,z2,z3,z5]),(0,[z56,z0,z1,z33,z2,z3,z5]),(0,[z477,z0,z1,z2,z3,z4,z5])],[(0,[z0,z80,z1,z2,z75,z3,z5]),(0,[z0,z1,z2,z3,z10,z143,z5])],[(0,[z0,z1,z15,z2,z3,z72,z5]),(0,[z37,z0,z52,z1,z2,z4,z5]),(0,[z0,z1,z2,z478,z3,z4,z5]),(0,[z0,z1,z15,z2,z152,z3,z5]),(0,[z0,z1,z2,z17,z3,z4,z5])],[(1,[z0,z1,z2,z216,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z479])],[(0,[z0,z1,z2,z3,z12,z40,z5]),(0,[z0,z1,z2,z3,z5,z67,z18]),(0,[z0,z1,z480,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z72,z10,z5]),(0,[z0,z1,z125,z2,z3,z12,z5]),(1,[z0,z1,z481,z2,z3,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z482,z4,z5]),(0,[z0,z1,z2,z3,z76,z4,z5]),(0,[z483,z0,z1,z33,z2,z3,z5])],[(0,[z37,z0,z1,z2,z4,z44,z5]),(0,[z56,z0,z1,z2,z3,z4,z105]),(0,[z0,z484,z1,z2,z3,z4,z5])],[(0,[z0,z1,z485,z2,z3,z4,z5]),(0,[z0,z1,z2,z486,z3,z4,z5]),(0,[z0,z1,z2,z487,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z4,z67]),(0,[z0,z1,z2,z3,z488,z4,z5]),(0,[z0,z1,z2,z489,z3,z4,z5]),(1,[z0,z1,z2,z3,z10,z18])],[(0,[z0,z1,z455,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z490,z4,z5])],[(1,[z0,z1,z2,z4,z175,z5]),(0,[z0,z1,z2,z3,z10,z233,z5])],[(1,[z0,z1,z2,z3,z4,z232]),(0,[z7,z0,z1,z2,z3,z4,z232]),(1,[z0,z1,z2,z3,z490,z5]),(0,[z88,z0,z1,z2,z3,z10,z5]),(0,[z0,z491,z1,z2,z3,z4,z5]),(0,[z0,z1,z328,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z492]),(1,[z0,z331,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z493])],[(0,[z0,z1,z2,z3,z494,z4,z5]),(0,[z0,z80,z13,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z233,z5,z18]),(0,[z0,z1,z2,z3,z95,z4,z5]),(0,[z0,z1,z2,z3,z10,z276,z5])]],
   [[(0,[z0,z1,z15,z2,z128,z3,z5]),(0,[z0,z1,z2,z3,z4,z495,z5]),(0,[z0,z1,z2,z3,z12,z465,z5]),(0,[z181,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z161,z3,z23,z5]),(0,[z84,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z496]),(0,[z0,z46,z1,z2,z3,z4,z67]),(0,[z0,z1,z2,z3,z497,z5,z67])],[(1,[z0,z1,z239,z3,z4,z5]),(0,[z7,z0,z1,z239,z3,z4,z5]),(1,[z0,z1,z15,z3,z79,z5])],[(0,[z98,z0,z21,z2,z3,z4,z5]),(0,[z0,z1,z2,z498,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z10,z5])],[(1,[z0,z1,z137,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z499])],[(0,[z0,z1,z381,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z11,z5]),(0,[z0,z471,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z500,z5])],[(0,[z71,z0,z1,z2,z3,z4,z5]),(1,[z0,z93,z2,z3,z83,z5]),(0,[z0,z1,z2,z3,z4,z77,z5])],[(0,[z73,z0,z1,z2,z3,z4,z5]),(0,[z0,z501,z1,z2,z3,z4,z5]),(0,[z0,z502,z93,z1,z2,z3,z5]),(0,[z0,z1,z15,z2,z3,z95,z5])],[(1,[z37,z1,z2,z75,z4,z5]),(0,[z0,z1,z2,z160,z3,z308,z5])],[(0,[z0,z1,z503,z2,z3,z4,z5]),(0,[z477,z0,z93,z1,z2,z3,z5]),(0,[z0,z504,z1,z2,z3,z4,z5])],[(0,[z37,z0,z1,z2,z3,z490,z5]),(0,[z0,z1,z2,z3,z23,z4,z5]),(0,[z0,z1,z2,z505,z3,z4,z5])],[(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z88,z0,z1,z2,z64,z4,z5]),(0,[z0,z1,z33,z125,z2,z3,z5]),(0,[z0,z26,z1,z2,z3,z5,z18])],[(1,[z0,z1,z2,z3,z249,z5]),(0,[z0,z1,z2,z43,z160,z4,z5]),(0,[z0,z93,z1,z2,z3,z202,z5]),(0,[z0,z1,z506,z2,z3,z4,z5]),(0,[z507,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z44,z105]),(0,[z280,z88,z0,z1,z2,z3,z5]),(0,[z0,z132,z1,z2,z3,z5,z18]),(0,[z508,z0,z1,z2,z3,z4,z5]),(0,[z0,z509,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z5,z18])],[],[(0,[z0,z93,z1,z145,z2,z3,z5]),(0,[z0,z159,z1,z141,z3,z4,z5]),(0,[z510,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z511,z4,z5]),(0,[z0,z1,z2,z3,z4,z512,z5]),(1,[z0,z1,z357,z3,z4,z5])],[(0,[z280,z0,z1,z2,z3,z4,z5]),(0,[z0,z513,z1,z2,z3,z4,z5]),(0,[z0,z1,z120,z2,z152,z3,z5])]],
   [[],[(0,[z0,z1,z2,z3,z514,z4,z5]),(0,[z0,z1,z515,z2,z3,z4,z5]),(0,[z0,z516,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z5,z97])],[(0,[z0,z517,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z518,z4,z5])],[(0,[z0,z1,z2,z3,z467,z4,z5]),(0,[z519,z0,z1,z2,z3,z4,z5])],[(0,[z0,z520,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z521,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z10,z5])],[(0,[z0,z1,z2,z43,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z522,z5]),(0,[z0,z13,z1,z33,z2,z3,z5]),(0,[z171,z0,z1,z15,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z523,z5]),(0,[z7,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z524]),(1,[z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z161,z3,z4,z97])],[(0,[z0,z1,z145,z2,z3,z10,z5]),(0,[z0,z1,z2,z3,z4,z525,z5])],[(0,[z526,z0,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z23,z5]),(0,[z0,z1,z381,z2,z141,z3,z5]),(0,[z0,z1,z2,z3,z527,z4,z5]),(0,[z0,z1,z178,z2,z3,z4,z5]),(0,[z0,z1,z2,z243,z3,z4,z5])],[(0,[z98,z0,z1,z2,z3,z12,z5]),(0,[z0,z528,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z529,z5]),(0,[z0,z159,z1,z66,z3,z4,z5]),(1,[z0,z38,z2,z11,z4,z5]),(0,[z0,z1,z2,z152,z17,z3,z5]),(0,[z0,z1,z2,z530,z3,z4,z5])],[(0,[z31,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z531,z2,z3,z4,z5]),(0,[z195,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z141,z3,z10,z5]),(0,[z0,z46,z1,z2,z3,z10,z5]),(0,[z0,z532,z1,z2,z3,z4,z5]),(0,[z0,z1,z14,z3,z95,z4,z5])],[],[(0,[z73,z0,z93,z1,z2,z3,z5]),(0,[z0,z21,z1,z2,z3,z10,z5]),(0,[z0,z1,z473,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z40,z5,z105])],[(0,[z73,z0,z1,z2,z3,z23,z5]),(0,[z0,z21,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z12,z5,z70]),(0,[z0,z1,z2,z3,z12,z77,z5]),(0,[z88,z0,z2,z141,z3,z4,z5])],[(1,[z0,z1,z2,z3,z454,z5]),(0,[z0,z1,z311,z2,z3,z4,z5]),(0,[z0,z1,z125,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z533,z4,z5]),(0,[z0,z1,z136,z2,z3,z4,z5])],[(0,[z0,z441,z1,z145,z2,z4,z5]),(0,[z0,z534,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z23,z23,z5]),(0,[z84,z0,z1,z2,z3,z5,z18]),(0,[z0,z159,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z162,z4,z5]),(0,[z0,z1,z14,z3,z4,z77,z5])],[],[(0,[z0,z1,z277,z2,z128,z3,z5]),(0,[z0,z1,z2,z128,z3,z5,z18]),(0,[z0,z52,z1,z2,z3,z23,z5]),(0,[z0,z1,z33,z2,z141,z3,z5]),(1,[z0,z1,z2,z535,z3,z4]),(0,[z0,z1,z2,z3,z536,z4,z5])],[(0,[z0,z1,z2,z3,z402,z4,z5])],[(0,[z0,z412,z1,z145,z2,z4,z5]),(0,[z0,z46,z13,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z215]),(0,[z0,z1,z537,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z538,z4,z5])],[(0,[z37,z0,z1,z15,z2,z3,z5]),(0,[z0,z539,z1,z2,z3,z4,z5]),(0,[z0,z1,z14,z125,z3,z4,z5]),(0,[z0,z1,z14,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z286,z70]),(0,[z0,z540,z1,z2,z3,z4,z5])],[(0,[z0,z90,z1,z2,z3,z12,z5]),(0,[z0,z80,z1,z120,z2,z3,z5])],[(0,[z133,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z541,z5]),(0,[z0,z69,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z134,z4,z5])],[(0,[z0,z1,z2,z3,z4,z393,z5])],[(0,[z542,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z123,z2,z3,z4,z5]),(0,[z543,z0,z1,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z3,z544,z4,z5]),(0,[z0,z122,z1,z3,z4,z5,z67]),(0,[z0,z1,z2,z3,z4,z342,z5])],[(0,[z0,z1,z2,z3,z4,z5,z545]),(0,[z0,z1,z2,z161,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z497,z5]),(0,[z0,z1,z2,z3,z4,z433,z5])],[(0,[z546,z0,z1,z2,z3,z4,z5]),(1,[z195,z0,z1,z2,z3,z5]),(0,[z547,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z548,z3,z4,z5]),(0,[z0,z1,z549,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z77,z5]),(0,[z550,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z10,z19])],[(0,[z0,z1,z158,z2,z3,z4,z5]),(0,[z71,z31,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z551]),(1,[z0,z1,z2,z3,z5,z16]),(0,[z0,z1,z2,z3,z4,z5,z552])]],
   [[(0,[z0,z1,z2,z3,z457,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z553])],[(0,[z98,z0,z1,z2,z3,z54,z5]),(0,[z73,z0,z1,z2,z3,z554,z5]),(0,[z0,z20,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z5,z67])],[(0,[z0,z555,z1,z2,z3,z4,z5]),(0,[z398,z0,z1,z2,z3,z4,z5]),(0,[z556,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z11,z23,z5]),(0,[z0,z1,z2,z3,z4,z557,z5])],[(0,[z0,z502,z1,z2,z3,z4,z5])],[(0,[z192,z0,z1,z2,z3,z10,z5]),(0,[z0,z558,z1,z2,z3,z4,z5]),(0,[z0,z1,z559,z2,z3,z4,z5])],[(0,[z0,z1,z2,z410,z3,z12,z5]),(0,[z0,z438,z1,z2,z3,z4,z5]),(0,[z0,z1,z481,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z79,z5]),(0,[z0,z560,z1,z2,z3,z4,z5])],[(1,[z84,z1,z2,z3,z4,z40]),(0,[z0,z1,z15,z33,z3,z4,z5]),(0,[z225,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z561,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z228,z5])],[(0,[z0,z1,z2,z562,z3,z4,z5]),(0,[z563,z0,z1,z2,z3,z4,z5]),(0,[z88,z31,z0,z1,z3,z4,z5]),(0,[z0,z564,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z535,z3,z4,z5]),(0,[z0,z1,z178,z14,z2,z3,z5])],[(0,[z565,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z566,z3,z4,z5]),(0,[z0,z1,z2,z75,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z5,z106]),(0,[z0,z52,z1,z2,z3,z4,z97])],[(0,[z0,z1,z2,z3,z4,z554,z5]),(0,[z0,z80,z567,z1,z2,z3,z5]),(0,[z0,z1,z33,z2,z3,z44,z5]),(0,[z0,z1,z2,z3,z4,z568,z5])],[(0,[z0,z1,z2,z3,z4,z569,z5]),(0,[z0,z159,z1,z2,z3,z155,z5]),(0,[z0,z80,z159,z1,z2,z3,z5]),(0,[z0,z1,z2,z334,z43,z3,z5]),(1,[z0,z1,z231,z2,z3,z5])],[(0,[z0,z570,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z571]),(0,[z0,z1,z229,z15,z2,z3,z5])],[(0,[z0,z1,z14,z2,z3,z23,z5]),(0,[z0,z80,z93,z2,z3,z4,z5]),(0,[z0,z93,z1,z33,z2,z3,z5]),(1,[z0,z13,z2,z3,z4,z182])],[(0,[z98,z1,z145,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z445]),(1,[z0,z1,z2,z3,z170,z5])],[(0,[z0,z1,z572,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z12,z5]),(0,[z0,z80,z93,z1,z2,z3,z5])],[(0,[z573,z0,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z23,z5]),(0,[z88,z0,z2,z3,z4,z182,z5]),(0,[z0,z93,z1,z15,z2,z3,z5]),(0,[z0,z42,z1,z2,z3,z5,z18]),(0,[z574,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z93,z1,z2,z3,z40,z5]),(0,[z0,z575,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z162,z182,z5]),(0,[z0,z90,z1,z2,z203,z4,z5]),(0,[z0,z1,z348,z2,z3,z4,z5])],[(0,[z0,z1,z2,z576,z3,z4,z5])],[(0,[z0,z119,z1,z2,z3,z4,z5]),(0,[z88,z0,z159,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z577,z4,z5])],[(0,[z0,z1,z2,z3,z4,z578,z5]),(0,[z7,z0,z1,z2,z43,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z66,z2,z3,z5]),(1,[z0,z1,z125,z43,z4,z5]),(0,[z0,z1,z2,z3,z4,z579,z5])],[],[(0,[z0,z1,z2,z161,z95,z4,z5]),(0,[z0,z1,z191,z15,z2,z3,z5])],[(0,[z0,z80,z1,z14,z2,z3,z5]),(0,[z0,z20,z93,z1,z2,z3,z5])],[(0,[z0,z1,z2,z243,z3,z12,z5]),(0,[z88,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z580,z3,z4,z5])],[(0,[z181,z0,z1,z15,z2,z3,z5]),(0,[z88,z0,z1,z2,z3,z23,z5]),(0,[z84,z0,z1,z15,z2,z3,z5]),(0,[z0,z1,z2,z581,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z582,z5])],[(0,[z0,z1,z66,z2,z3,z12,z5]),(0,[z0,z583,z1,z2,z3,z4,z5]),(0,[z0,z584,z1,z2,z3,z4,z5])],[(0,[z0,z21,z2,z3,z11,z4,z5]),(0,[z0,z1,z2,z3,z585,z4,z5]),(0,[z0,z60,z1,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z19,z5]),(0,[z0,z1,z15,z2,z3,z318,z5]),(0,[z0,z90,z1,z2,z3,z251,z5])],[],[(0,[z0,z303,z1,z2,z3,z4,z5]),(0,[z586,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z291,z3,z5]),(0,[z0,z1,z33,z2,z2,z3,z5]),(0,[z0,z1,z120,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z587,z4,z5])],[(0,[z0,z1,z2,z3,z10,z23,z5]),(0,[z0,z1,z2,z406,z3,z4,z5]),(0,[z0,z52,z1,z2,z3,z4,z5])],[]],
   [[(0,[z37,z0,z1,z2,z43,z4,z5]),(0,[z0,z1,z588,z2,z3,z4,z5]),(0,[z0,z1,z120,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z4,z19])],[(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z2,z589,z3,z4,z5]),(0,[z0,z1,z2,z590,z3,z4,z5])],[],[(0,[z0,z1,z33,z2,z3,z5,z105])],[(0,[z0,z1,z2,z3,z456,z12,z5]),(0,[z0,z1,z591,z2,z3,z4,z5])],[(0,[z0,z592,z1,z2,z3,z4,z5])],[(0,[z84,z56,z1,z2,z3,z4,z5]),(0,[z0,z13,z2,z3,z4,z182,z5]),(0,[z0,z1,z2,z3,z4,z5,z35])],[(1,[z0,z1,z2,z3,z355,z5]),(0,[z0,z1,z2,z593,z3,z4,z5]),(0,[z594,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z595,z2,z3,z4,z5])],[(0,[z7,z0,z1,z2,z3,z10,z5]),(0,[z0,z38,z1,z2,z160,z4,z5]),(0,[z0,z80,z1,z2,z371,z3,z5]),(0,[z0,z2,z3,z4,z182,z5,z67]),(0,[z0,z1,z2,z152,z3,z5,z18]),(1,[z0,z1,z2,z3,z10,z5])],[],[(1,[z0,z1,z2,z3,z442,z5]),(0,[z0,z93,z1,z2,z3,z83,z5]),(0,[z0,z1,z33,z2,z43,z3,z5]),(0,[z0,z1,z2,z3,z79,z5,z18])],[(0,[z0,z1,z2,z3,z4,z596,z5]),(0,[z0,z80,z52,z1,z2,z3,z5]),(0,[z0,z567,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z597,z4,z5]),(0,[z0,z1,z14,z2,z3,z4,z77])],[(0,[z0,z1,z2,z3,z4,z598,z5]),(0,[z0,z599,z1,z2,z3,z4,z5]),(0,[z373,z0,z80,z1,z2,z3,z5]),(0,[z0,z331,z1,z2,z3,z4,z5])],[(0,[z600,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z11,z4,z5]),(0,[z0,z1,z2,z43,z11,z4,z5])],[(0,[z0,z1,z223,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z329,z4,z5]),(0,[z0,z601,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z4,z18])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z602]),(0,[z0,z1,z2,z3,z4,z603,z5]),(0,[z0,z1,z2,z3,z458,z4,z5]),(0,[z0,z1,z2,z3,z4,z604,z5]),(0,[z0,z1,z2,z466,z3,z4,z5])],[(0,[z0,z605,z1,z2,z3,z4,z5])],[(0,[z0,z1,z606,z2,z3,z4,z5]),(0,[z0,z93,z1,z22,z2,z3,z5]),(0,[z0,z38,z1,z2,z3,z12,z5])],[(0,[z98,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z145,z2,z3,z23,z5]),(0,[z0,z1,z2,z607,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z11,z5])],[(0,[z608,z0,z1,z2,z3,z4,z5]),(0,[z31,z0,z80,z1,z2,z3,z5]),(0,[z37,z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z2,z609,z3,z4,z5]),(0,[z0,z1,z2,z4,z175,z5,z105]),(0,[z0,z52,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z610,z3,z4,z5])],[(0,[z0,z441,z1,z2,z3,z4,z5]),(0,[z37,z0,z1,z33,z2,z3,z5]),(0,[z84,z0,z46,z1,z2,z3,z4]),(1,[z0,z1,z2,z64,z4,z5]),(0,[z0,z1,z2,z3,z611,z4,z5]),(0,[z0,z46,z93,z1,z2,z3,z5]),(0,[z612,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z141,z3,z23,z5]),(0,[z0,z46,z1,z2,z3,z23,z5]),(0,[z56,z0,z13,z1,z2,z3,z4]),(0,[z88,z0,z90,z1,z3,z4,z5]),(0,[z0,z93,z1,z2,z243,z3,z5])],[(0,[z0,z1,z2,z17,z3,z12,z5]),(0,[z0,z613,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z589,z3,z23,z5]),(0,[z0,z38,z1,z2,z11,z4,z5]),(0,[z0,z42,z1,z15,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z614,z5]),(0,[z0,z1,z33,z2,z17,z3,z5]),(0,[z0,z1,z2,z3,z68,z10,z5])],[(0,[z0,z412,z1,z2,z3,z4,z5]),(0,[z88,z0,z1,z3,z95,z4,z5]),(0,[z615,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z616,z4,z5]),(0,[z0,z1,z50,z2,z3,z10,z5])],[(0,[z0,z0,z1,z2,z3,z12,z5]),(0,[z0,z80,z1,z2,z3,z4,z5]),(0,[z617,z0,z93,z1,z2,z3,z5]),(1,[z0,z1,z33,z3,z95,z5])],[(1,[z0,z303,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z470,z5]),(0,[z7,z0,z1,z2,z3,z470,z5]),(0,[z0,z1,z2,z3,z23,z182,z5]),(0,[z0,z1,z2,z3,z118,z4,z5])],[(0,[z0,z618,z1,z2,z3,z4,z5]),(0,[z0,z80,z1,z1,z2,z3,z5])],[(0,[z0,z1,z125,z22,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z619,z5]),(0,[z0,z1,z2,z620,z3,z4,z5])],[(0,[z621,z0,z1,z2,z3,z4,z5]),(0,[z622,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z23,z5,z67]),(0,[z0,z1,z2,z3,z23,z623,z5]),(0,[z0,z438,z1,z2,z141,z3,z4]),(0,[z0,z93,z1,z2,z3,z143,z5]),(0,[z0,z90,z1,z2,z3,z4,z70])]],
   [[(0,[z0,z1,z624,z2,z3,z4,z5]),(0,[z88,z0,z1,z3,z4,z77,z5])],[(0,[z0,z1,z2,z625,z3,z4,z5]),(0,[z0,z1,z2,z626,z3,z4,z5]),(0,[z0,z1,z2,z535,z141,z3,z4]),(0,[z0,z1,z66,z2,z3,z5,z18]),(0,[z133,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z182,z5]),(0,[z0,z1,z627,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z467,z5]),(0,[z0,z1,z2,z3,z494,z12,z5]),(0,[z0,z1,z2,z3,z95,z12,z5]),(0,[z0,z1,z2,z628,z3,z4,z5]),(0,[z629,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z630,z5]),(1,[z0,z1,z277,z2,z3,z5]),(0,[z0,z159,z66,z2,z3,z4,z5]),(0,[z0,z631,z1,z2,z3,z4,z5]),(0,[z0,z484,z80,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z623,z5]),(1,[z0,z1,z2,z161,z4,z44])],[(0,[z0,z1,z2,z3,z4,z5,z632]),(0,[z88,z0,z1,z2,z3,z4,z5]),(0,[z88,z0,z1,z125,z3,z4,z5]),(0,[z0,z1,z15,z33,z2,z3,z5])],[(0,[z0,z13,z1,z2,z3,z4,z97]),(1,[z0,z1,z191,z2,z3,z5])],[(0,[z0,z127,z1,z145,z2,z3,z4]),(0,[z0,z1,z2,z3,z23,z44,z5]),(0,[z0,z1,z2,z3,z4,z633,z5])],[(0,[z71,z0,z1,z2,z3,z12,z5]),(0,[z0,z132,z1,z15,z2,z3,z5]),(0,[z0,z93,z1,z2,z3,z233,z5]),(0,[z0,z1,z15,z15,z2,z3,z5])],[(0,[z73,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z5,z634]),(0,[z0,z1,z2,z3,z635,z4,z5])],[(0,[z0,z1,z2,z3,z99,z4,z5]),(0,[z0,z1,z636,z2,z3,z4,z5]),(0,[z0,z93,z1,z2,z160,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z637]),(0,[z0,z1,z2,z3,z10,z4,z5])],[(0,[z0,z93,z1,z2,z3,z276,z5]),(0,[z638,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z70,z18])],[(0,[z0,z1,z2,z3,z23,z12,z5]),(0,[z0,z46,z1,z2,z3,z4,z97]),(0,[z0,z1,z639,z2,z3,z4,z5])],[(0,[z640,z0,z1,z2,z3,z4,z5])],[(0,[z0,z93,z1,z2,z75,z3,z5]),(0,[z0,z1,z2,z3,z4,z641,z5]),(0,[z0,z93,z1,z2,z3,z10,z5])],[(0,[z0,z1,z128,z3,z95,z4,z5]),(0,[z192,z0,z93,z1,z2,z3,z5]),(0,[z56,z0,z93,z1,z2,z3,z5]),(0,[z0,z80,z1,z2,z141,z3,z5]),(0,[z0,z1,z2,z43,z3,z5,z18])]],
   [[(0,[z192,z0,z1,z2,z3,z23,z5]),(0,[z56,z0,z1,z2,z3,z23,z5])],[],[(0,[z0,z283,z1,z2,z3,z4,z5]),(0,[z37,z1,z2,z75,z3,z4,z5]),(0,[z0,z1,z66,z2,z3,z250,z5]),(0,[z0,z1,z2,z3,z4,z5,z642])],[(0,[z98,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z362,z2,z3,z4,z5]),(0,[z246,z0,z1,z33,z2,z3,z5])],[(0,[z31,z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z643,z5]),(0,[z0,z1,z2,z644,z3,z4,z5])],[],[(0,[z0,z1,z22,z2,z3,z10,z5]),(0,[z0,z1,z2,z3,z72,z23,z5])],[(0,[z7,z0,z38,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z645,z5]),(0,[z0,z1,z2,z3,z4,z646,z5])],[(0,[z88,z0,z1,z2,z76,z4,z5])],[(0,[z0,z1,z2,z647,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z182,z5]),(0,[z181,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z23,z19,z5]),(0,[z84,z0,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z648]),(0,[z649,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z144,z4,z5]),(0,[z0,z93,z13,z1,z2,z3,z5]),(0,[z0,z650,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z651]),(0,[z0,z1,z120,z2,z17,z4,z5]),(0,[z0,z1,z2,z3,z5,z18,z18])],[(0,[z0,z80,z1,z2,z3,z182,z5])],[(1,[z0,z1,z2,z297,z4,z5]),(0,[z0,z159,z1,z15,z2,z3,z5]),(0,[z0,z1,z120,z2,z3,z276,z5]),(0,[z0,z1,z2,z3,z652,z4,z5])],[(0,[z0,z80,z1,z2,z161,z3,z5]),(0,[z0,z261,z1,z33,z2,z3,z5]),(0,[z0,z1,z653,z2,z3,z4,z5])],[(0,[z0,z1,z636,z2,z141,z3,z5]),(0,[z0,z80,z1,z2,z3,z5,z67]),(0,[z0,z654,z1,z2,z3,z4,z5])],[(0,[z0,z1,z145,z2,z3,z4,z5]),(0,[z0,z655,z1,z2,z3,z4,z5]),(0,[z0,z1,z223,z2,z3,z12,z5]),(0,[z0,z93,z1,z2,z3,z11,z5]),(0,[z0,z1,z2,z3,z255,z4,z5]),(0,[z0,z1,z120,z2,z3,z10,z5])]],
   [[(0,[z0,z1,z33,z2,z3,z72,z5]),(0,[z84,z0,z1,z2,z3,z4,z105]),(0,[z0,z1,z2,z3,z268,z4,z5]),(0,[z0,z1,z33,z2,z152,z3,z5]),(0,[z0,z90,z1,z2,z3,z5,z18])],[(0,[z0,z207,z1,z145,z2,z3,z4]),(0,[z0,z1,z2,z3,z23,z5,z105]),(0,[z133,z0,z1,z2,z3,z5,z18])],[(0,[z0,z1,z2,z141,z3,z4,z5]),(0,[z0,z80,z1,z2,z3,z79,z5]),(0,[z0,z46,z1,z2,z3,z4,z5])],[(0,[z31,z0,z1,z2,z3,z131,z5]),(0,[z0,z1,z2,z3,z12,z5,z106]),(0,[z0,z111,z80,z1,z2,z3,z5]),(0,[z0,z1,z15,z2,z3,z83,z5])],[(0,[z31,z0,z1,z2,z3,z402,z5]),(0,[z0,z1,z2,z160,z3,z4,z551])],[(1,[z0,z91,z1,z2,z3,z5]),(0,[z0,z1,z656,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z657,z5]),(0,[z0,z1,z2,z3,z4,z5,z658]),(0,[z0,z1,z2,z3,z4,z5,z659]),(0,[z0,z1,z2,z3,z4,z5,z105]),(0,[z0,z80,z1,z2,z3,z44,z5])],[(0,[z21,z1,z145,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z619,z5]),(0,[z0,z1,z328,z2,z3,z5,z18])],[(1,[z0,z1,z2,z3,z4,z174]),(0,[z7,z0,z1,z2,z3,z4,z174]),(0,[z0,z1,z14,z2,z3,z12,z5]),(0,[z0,z159,z1,z2,z3,z458,z5]),(0,[z617,z0,z1,z2,z3,z4,z5])],[(0,[z0,z660,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z95,z5,z18]),(0,[z0,z1,z452,z2,z3,z4,z5]),(0,[z661,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z10,z182,z5])],[(0,[z0,z1,z15,z22,z2,z3,z5]),(0,[z0,z80,z1,z2,z3,z12,z5]),(0,[z0,z80,z90,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z186]),(0,[z0,z1,z2,z3,z4,z5,z354])],[(0,[z0,z1,z33,z2,z128,z3,z5])],[(0,[z662,z0,z1,z2,z3,z4,z5])],[(0,[z226,z0,z1,z2,z3,z4,z5]),(1,[z0,z567,z1,z2,z3,z5])],[(0,[z0,z1,z2,z161,z3,z12,z5]),(0,[z0,z1,z15,z2,z243,z3,z5])]],
   [[],[],[(0,[z0,z46,z2,z3,z4,z5,z67]),(0,[z0,z1,z33,z2,z3,z95,z5]),(0,[z0,z1,z2,z663,z3,z4,z5])],[(1,[z71,z1,z128,z3,z4,z5]),(0,[z7,z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z457,z12,z5]),(0,[z0,z13,z1,z2,z3,z23,z5]),(1,[z0,z93,z1,z2,z3,z5]),(0,[z469,z0,z1,z2,z3,z4,z5])],[(0,[z7,z0,z1,z2,z3,z23,z5]),(1,[z0,z1,z2,z3,z23,z5]),(0,[z0,z20,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z664,z3,z4,z5]),(1,[z0,z1,z14,z3,z4,z77]),(0,[z0,z1,z2,z665,z3,z4,z5]),(0,[z0,z1,z666,z2,z3,z4,z5])],[(0,[z73,z0,z21,z2,z3,z4,z5]),(0,[z88,z71,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z667,z5])],[(0,[z56,z0,z1,z2,z3,z4,z40]),(0,[z0,z80,z1,z164,z2,z3,z5]),(0,[z0,z1,z2,z3,z430,z95,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z668]),(0,[z0,z1,z2,z669,z3,z4,z5]),(0,[z0,z1,z2,z670,z3,z4,z5])],[(0,[z0,z1,z2,z671,z3,z4,z5]),(0,[z0,z1,z2,z3,z29,z23,z5]),(0,[z0,z1,z2,z3,z4,z5,z551]),(0,[z0,z80,z1,z2,z3,z19,z5]),(0,[z0,z42,z1,z33,z2,z3,z5]),(0,[z0,z1,z33,z2,z3,z5,z18]),(0,[z0,z1,z15,z2,z3,z143,z5])],[(0,[z0,z1,z2,z3,z4,z5,z672]),(0,[z0,z1,z2,z673,z3,z4,z5]),(0,[z0,z13,z1,z2,z3,z4,z182]),(0,[z0,z1,z154,z2,z3,z4,z5]),(0,[z0,z1,z2,z302,z3,z10,z5])],[(0,[z0,z1,z2,z674,z3,z4,z5]),(0,[z0,z80,z1,z125,z2,z3,z5]),(0,[z0,z93,z1,z2,z3,z5,z70]),(0,[z0,z93,z1,z2,z3,z77,z5]),(1,[z0,z1,z2,z3,z342,z5])],[(0,[z0,z21,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z4,z675,z5]),(0,[z0,z1,z2,z3,z454,z4,z5]),(0,[z0,z676,z1,z2,z3,z4,z5])],[(0,[z192,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z193,z3,z4,z5]),(0,[z56,z0,z1,z2,z3,z4,z5]),(0,[z0,z38,z80,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z497,z5]),(1,[z0,z1,z2,z3,z433,z5])],[(0,[z31,z1,z22,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z677,z5]),(0,[z0,z1,z33,z2,z3,z5,z97])],[(1,[z0,z1,z211,z3,z4,z5])],[(0,[z678,z0,z1,z2,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z4,z182])]],
   [[(0,[z0,z80,z1,z2,z3,z5,z105]),(0,[z0,z1,z2,z3,z5,z5,z18])],[(0,[z0,z1,z2,z679,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z233,z5]),(1,[z0,z1,z2,z341,z4,z5]),(0,[z0,z1,z120,z2,z152,z4,z5])],[(0,[z0,z1,z2,z3,z72,z4,z5]),(0,[z0,z680,z1,z2,z3,z4,z5]),(1,[z0,z132,z2,z160,z4,z5]),(0,[z681,z0,z1,z2,z3,z4,z5]),(0,[z483,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z682,z5]),(0,[z683,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z243,z3,z5,z18])],[(0,[z0,z1,z15,z2,z160,z3,z5]),(1,[z0,z1,z2,z3,z633,z5]),(0,[z0,z1,z2,z530,z3,z5,z18])],[(0,[z0,z93,z132,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z684]),(0,[z0,z1,z15,z2,z3,z276,z5])],[(0,[z0,z1,z2,z3,z4,z685,z5])],[(0,[z0,z1,z686,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z687,z4,z5])],[(0,[z0,z1,z15,z2,z75,z3,z5]),(1,[z0,z1,z2,z3,z5,z106]),(0,[z0,z1,z2,z3,z4,z5,z67]),(0,[z0,z1,z15,z2,z3,z10,z5])],[(1,[z0,z1,z2,z3,z554,z5]),(0,[z0,z132,z1,z33,z2,z3,z5]),(0,[z0,z1,z2,z688,z3,z4,z5]),(0,[z0,z46,z1,z2,z3,z633,z5]),(0,[z0,z1,z2,z3,z689,z4,z5]),(0,[z0,z1,z2,z3,z77,z5,z651])],[(0,[z0,z1,z2,z3,z4,z44,z40])],[(0,[z0,z1,z22,z2,z297,z4,z5]),(0,[z0,z1,z2,z3,z690,z4,z5])],[(0,[z0,z1,z2,z3,z23,z149,z5]),(0,[z0,z1,z43,z3,z95,z4,z5])],[(1,[z0,z1,z65,z2,z3,z5]),(1,[z0,z119,z1,z2,z4,z5]),(0,[z0,z1,z15,z2,z3,z40,z5])],[(0,[z0,z1,z2,z160,z3,z10,z5])],[(0,[z0,z1,z2,z294,z3,z4,z5]),(0,[z0,z1,z691,z2,z3,z4,z5]),(0,[z0,z1,z2,z258,z3,z4,z5])],[(0,[z0,z692,z1,z2,z3,z4,z5]),(0,[z416,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z125,z128,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z5,z105]),(0,[z0,z1,z2,z3,z4,z44,z5]),(0,[z0,z1,z2,z3,z4,z693,z5])]],
   [[(0,[z694,z0,z1,z2,z3,z4,z5]),(0,[z695,z0,z1,z2,z3,z4,z5])],[(0,[z0,z52,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z696,z5]),(1,[z0,z1,z2,z3,z430,z5])],[(0,[z71,z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z697,z3,z4,z5])],[(0,[z73,z0,z80,z1,z2,z3,z5]),(1,[z0,z94,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z12,z5])],[(0,[z0,z1,z2,z3,z12,z677,z5]),(0,[z377,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z698,z2,z3,z4,z5]),(0,[z0,z80,z1,z2,z17,z3,z5]),(1,[z0,z1,z2,z3,z5,z651])],[(0,[z0,z1,z2,z216,z3,z11,z5])],[(0,[z0,z1,z15,z2,z3,z11,z5])],[(0,[z0,z80,z21,z1,z2,z3,z5]),(0,[z0,z699,z1,z2,z3,z4,z5]),(0,[z0,z700,z1,z2,z3,z4,z5]),(0,[z508,z0,z80,z1,z2,z3,z5]),(0,[z0,z93,z93,z1,z2,z3,z5]),(0,[z0,z1,z481,z2,z3,z95,z5]),(0,[z701,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z702,z5])],[(0,[z0,z1,z2,z703,z3,z4,z5]),(0,[z0,z93,z1,z2,z3,z23,z5]),(0,[z0,z1,z48,z2,z3,z4,z5]),(1,[z0,z80,z2,z3,z233,z5])],[(0,[z181,z0,z1,z2,z3,z10,z5]),(0,[z84,z0,z1,z2,z3,z10,z5]),(0,[z0,z159,z1,z2,z3,z10,z5])],[(0,[z0,z159,z1,z33,z2,z3,z5]),(0,[z0,z38,z1,z2,z3,z5,z18]),(0,[z280,z0,z80,z1,z2,z3,z5]),(0,[z0,z513,z80,z1,z2,z3,z5]),(0,[z704,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z113,z10,z5])],[(0,[z0,z1,z2,z128,z3,z10,z5]),(0,[z84,z0,z1,z2,z3,z442,z5]),(1,[z0,z1,z636,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z5,z705]),(0,[z0,z1,z2,z3,z12,z630,z5]),(0,[z0,z80,z1,z2,z352,z3,z5]),(0,[z0,z298,z1,z2,z3,z5,z18])],[(0,[z0,z1,z2,z706,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z5,z67]),(0,[z0,z13,z1,z2,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z338,z22,z2,z3,z5]),(0,[z0,z455,z2,z3,z4,z174]),(0,[z681,z1,z2,z3,z12,z5]),(0,[z0,z707,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z708,z5]),(0,[z0,z1,z2,z3,z709,z5]),(0,[z0,z710,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z711,z5]),(0,[z0,z1,z2,z3,z712,z5]),(0,[z0,z1,z713,z3,z10,z5])],[(0,[z0,z714,z2,z3,z4,z5]),(0,[z0,z93,z2,z3,z494,z5]),(0,[z0,z715,z1,z2,z3,z5]),(0,[z0,z716,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z717]),(0,[z88,z0,z141,z3,z5,z18]),(0,[z0,z46,z2,z3,z67,z18]),(0,[z0,z1,z33,z3,z5,z215]),(0,[z0,z13,z2,z3,z4,z718])],[(0,[z0,z441,z455,z2,z4,z5]),(0,[z37,z1,z15,z2,z75,z5]),(0,[z0,z1,z719,z2,z3,z5]),(0,[z0,z1,z33,z163,z3,z5]),(0,[z0,z1,z2,z3,z720,z5]),(0,[z0,z1,z178,z2,z3,z293]),(0,[z0,z1,z311,z2,z379,z5])],[(0,[z0,z111,z9,z2,z3,z5])],[(0,[z0,z13,z1,z2,z3,z457]),(0,[z84,z424,z1,z2,z3,z4])],[(0,[z0,z51,z145,z2,z3,z5]),(0,[z0,z1,z721,z3,z4,z5]),(0,[z0,z1,z722,z2,z3,z5]),(0,[z0,z1,z2,z723,z3,z5]),(0,[z0,z438,z1,z2,z3,z10]),(0,[z0,z1,z2,z724,z3,z5]),(0,[z0,z1,z15,z211,z3,z5])],[(0,[z0,z1,z2,z725,z4,z5]),(0,[z0,z1,z2,z726,z3,z5]),(0,[z0,z1,z2,z3,z727,z5]),(0,[z0,z1,z728,z3,z4,z5]),(0,[z0,z1,z2,z175,z5,z18]),(0,[z0,z1,z2,z3,z729,z5]),(0,[z0,z132,z15,z2,z160,z5]),(0,[z0,z1,z362,z95,z4,z5]),(0,[z0,z1,z2,z3,z730,z5]),(0,[z0,z1,z731,z2,z3,z5])],[(0,[z0,z207,z1,z33,z2,z3]),(0,[z0,z1,z2,z3,z732,z5])],[(0,[z0,z1,z2,z3,z733,z5])],[(0,[z0,z1,z2,z3,z5,z734]),(0,[z0,z1,z2,z735,z297,z5]),(0,[z0,z1,z2,z216,z3,z5]),(0,[z0,z1,z33,z362,z3,z5]),(0,[z0,z1,z185,z3,z5,z215]),(0,[z0,z1,z2,z203,z251,z5])],[(0,[z0,z441,z207,z1,z2,z4]),(0,[z73,z21,z2,z3,z5,z18]),(0,[z0,z1,z2,z5,z736,z106]),(0,[z661,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z10,z340]),(0,[z0,z1,z178,z14,z3,z77])],[(0,[z0,z1,z2,z3,z737,z5]),(0,[z1,z2,z3,z738,z4,z5]),(0,[z0,z1,z2,z23,z175,z5]),(0,[z0,z1,z2,z3,z739,z5]),(0,[z0,z1,z481,z2,z3,z5]),(0,[z0,z1,z14,z3,z4,z582]),(0,[z0,z1,z15,z125,z43,z5])],[(0,[z0,z455,z2,z3,z23,z5]),(0,[z148,z1,z2,z3,z23,z5]),(0,[z0,z1,z740,z2,z3,z5]),(0,[z0,z80,z93,z2,z3,z5])],[(0,[z0,z1,z184,z2,z135,z5]),(0,[z0,z1,z2,z673,z4,z44])],[(0,[z0,z1,z741,z2,z3,z5]),(0,[z0,z1,z2,z742,z4,z5]),(0,[z0,z1,z2,z3,z99,z5]),(0,[z0,z1,z2,z743,z3,z5]),(0,[z0,z1,z744,z2,z3,z5]),(0,[z0,z1,z745,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z82]),(0,[z0,z1,z2,z3,z746,z5]),(0,[z0,z1,z747,z3,z4,z5]),(1,[z0,z2,z3,z4,z718]),(0,[z0,z1,z2,z3,z19,z16]),(0,[z0,z748,z2,z3,z10,z5])],[(0,[z226,z0,z1,z33,z3,z5]),(0,[z0,z207,z283,z1,z2,z3]),(0,[z0,z1,z15,z65,z3,z5]),(0,[z0,z1,z2,z3,z457,z19]),(0,[z0,z159,z749,z3,z4,z5]),(0,[z0,z1,z2,z3,z750,z5]),(0,[z0,z1,z2,z243,z3,z751])]],
   [[(0,[z0,z1,z2,z3,z4,z752]),(0,[z0,z1,z2,z3,z174,z753]),(0,[z0,z1,z2,z4,z175,z5]),(0,[z0,z80,z279,z2,z3,z5]),(0,[z0,z754,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z232]),(0,[z0,z1,z2,z3,z490,z5]),(0,[z0,z755,z2,z3,z4,z5]),(0,[z0,z756,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z40,z757]),(0,[z0,z1,z15,z294,z3,z5])],[(0,[z0,z1,z2,z3,z4,z758]),(0,[z0,z93,z1,z130,z3,z5])],[(0,[z0,z1,z2,z3,z759,z5]),(0,[z0,z1,z2,z3,z40,z82]),(0,[z0,z760,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z761,z5]),(0,[z0,z1,z64,z95,z4,z5]),(0,[z0,z1,z2,z3,z762,z5]),(0,[z0,z80,z1,z3,z268,z5]),(0,[z0,z1,z763,z2,z3,z5])],[(0,[z226,z0,z1,z3,z12,z5]),(0,[z0,z1,z2,z3,z764,z5]),(0,[z0,z1,z2,z3,z765,z5]),(0,[z0,z1,z473,z2,z152,z5]),(0,[z0,z1,z15,z3,z79,z5]),(0,[z195,z0,z154,z2,z3,z5]),(0,[z0,z766,z1,z2,z3,z5])],[(0,[z7,z1,z2,z738,z4,z5]),(0,[z0,z52,z1,z2,z12,z97]),(0,[z0,z93,z1,z2,z3,z551])],[(0,[z226,z0,z283,z1,z3,z5]),(0,[z0,z1,z158,z33,z3,z5]),(0,[z0,z1,z2,z3,z767,z5]),(0,[z0,z1,z2,z3,z768,z5]),(0,[z0,z1,z2,z3,z23,z551]),(0,[z0,z1,z2,z3,z23,z769]),(0,[z0,z38,z80,z2,z11,z5]),(0,[z0,z80,z2,z3,z49,z5]),(0,[z0,z770,z1,z2,z3,z4]),(0,[z0,z1,z771,z3,z5,z18])],[(0,[z0,z1,z2,z772,z4,z5]),(0,[z567,z1,z2,z128,z3,z5]),(0,[z0,z1,z773,z2,z3,z5]),(0,[z0,z1,z223,z3,z456,z5]),(0,[z0,z1,z2,z3,z457,z465]),(0,[z0,z1,z2,z3,z774,z5]),(0,[z0,z80,z52,z1,z2,z97]),(0,[z775,z1,z33,z2,z3,z5]),(0,[z0,z1,z15,z33,z3,z5])],[(0,[z0,z93,z1,z158,z3,z5]),(0,[z0,z1,z776,z2,z3,z5]),(0,[z0,z1,z2,z3,z777,z5]),(0,[z0,z778,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z779,z5]),(0,[z0,z93,z2,z3,z83,z5]),(0,[z0,z26,z13,z2,z3,z182])],[(0,[z0,z1,z2,z780,z3,z5]),(0,[z0,z1,z781,z3,z4,z5]),(0,[z0,z1,z782,z2,z3,z5]),(0,[z0,z1,z2,z3,z783,z5]),(0,[z0,z1,z2,z784,z4,z5]),(0,[z0,z1,z785,z3,z4,z5]),(0,[z0,z1,z14,z3,z77,z18])],[(0,[z0,z412,z1,z2,z4,z5]),(0,[z0,z441,z1,z15,z2,z5]),(0,[z0,z1,z2,z3,z786,z5]),(0,[z0,z127,z1,z33,z2,z3]),(0,[z73,z112,z21,z2,z3,z5]),(0,[z37,z1,z2,z75,z4,z5]),(0,[z508,z112,z1,z2,z3,z5]),(0,[z0,z1,z33,z371,z3,z5]),(0,[z0,z1,z787,z3,z4,z5]),(0,[z358,z94,z1,z2,z3,z5]),(0,[z0,z13,z2,z3,z10,z182]),(0,[z0,z1,z33,z2,z3,z788])],[(0,[z7,z1,z2,z72,z12,z5]),(0,[z0,z1,z2,z3,z5,z789]),(0,[z0,z1,z362,z3,z12,z5]),(0,[z0,z1,z204,z33,z3,z5])],[(0,[z0,z1,z158,z3,z12,z5]),(0,[z0,z1,z2,z3,z4,z790])],[(0,[z0,z1,z2,z738,z4,z5]),(0,[z0,z1,z791,z2,z3,z5]),(0,[z1,z231,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z792,z5]),(0,[z0,z1,z2,z161,z4,z151]),(0,[z0,z1,z2,z793,z3,z5])],[(0,[z0,z103,z20,z2,z3,z5]),(0,[z0,z1,z2,z794,z3,z5]),(0,[z0,z1,z2,z3,z249,z5]),(0,[z0,z1,z795,z2,z113,z5]),(0,[z0,z438,z1,z636,z2,z3]),(0,[z0,z1,z50,z3,z5,z70])]],
   [[(0,[z0,z1,z239,z3,z4,z174]),(0,[z0,z1,z33,z664,z3,z5])],[(0,[z0,z1,z796,z2,z3,z5]),(0,[z0,z1,z2,z410,z677,z5]),(0,[z0,z797,z1,z2,z3,z5]),(0,[z0,z1,z798,z2,z76,z5]),(0,[z0,z159,z66,z3,z5,z18]),(0,[z0,z1,z2,z3,z5,z799]),(0,[z800,z1,z2,z3,z10,z5])],[(0,[z0,z303,z412,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z801]),(0,[z0,z1,z2,z3,z802,z5]),(0,[z0,z80,z1,z803,z3,z5]),(0,[z0,z1,z804,z2,z3,z5]),(0,[z0,z1,z328,z3,z95,z5])],[(0,[z0,z1,z2,z3,z805,z5]),(0,[z56,z0,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z806,z4]),(0,[z0,z1,z2,z3,z807,z5]),(0,[z0,z808,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z809,z5]),(0,[z0,z1,z184,z3,z623,z5]),(0,[z0,z1,z810,z3,z10,z5])],[(0,[z0,z1,z2,z3,z811,z5]),(0,[z0,z1,z2,z812,z4,z5]),(0,[z0,z132,z2,z160,z4,z551]),(0,[z0,z1,z2,z3,z813,z5]),(0,[z0,z814,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z815,z5]),(0,[z0,z1,z2,z816,z4,z5]),(0,[z0,z1,z817,z2,z3,z5]),(0,[z0,z80,z1,z2,z64,z5]),(0,[z0,z1,z481,z211,z3,z5])],[(0,[z0,z818,z1,z2,z3,z5]),(0,[z0,z93,z1,z2,z3,z232]),(0,[z88,z0,z1,z137,z3,z5]),(0,[z0,z1,z2,z535,z3,z23]),(0,[z0,z1,z2,z819,z3,z5]),(0,[z0,z1,z2,z3,z820,z5]),(0,[z0,z1,z2,z3,z10,z751])],[(0,[z98,z303,z145,z2,z3,z5]),(0,[z0,z1,z821,z2,z3,z5]),(0,[z0,z1,z2,z3,z822,z5]),(0,[z1,z184,z231,z2,z3,z5]),(0,[z700,z1,z2,z3,z12,z5]),(0,[z0,z1,z3,z4,z5,z823]),(0,[z0,z1,z3,z824,z143,z5])],[(0,[z0,z1,z825,z3,z4,z5]),(0,[z0,z331,z2,z3,z23,z5]),(0,[z0,z91,z2,z3,z233,z5]),(0,[z0,z122,z1,z3,z5,z18]),(0,[z0,z1,z191,z2,z3,z318]),(0,[z0,z90,z1,z3,z251,z70])],[(0,[z0,z1,z33,z2,z3,z5]),(0,[z0,z80,z2,z3,z57,z5]),(0,[z0,z826,z1,z2,z3,z5])],[(0,[z0,z1,z827,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z828]),(0,[z0,z165,z1,z2,z3,z304]),(0,[z0,z1,z2,z152,z829,z5])],[(0,[z0,z1,z239,z3,z23,z5]),(0,[z1,z2,z3,z12,z5,z81]),(0,[z0,z1,z125,z43,z23,z5]),(0,[z0,z1,z2,z3,z5,z830]),(0,[z88,z0,z284,z3,z4,z5]),(0,[z0,z438,z159,z1,z3,z4]),(0,[z0,z1,z2,z3,z831,z5])],[(0,[z0,z1,z15,z2,z3,z5]),(0,[z71,z1,z338,z2,z3,z5]),(0,[z0,z1,z2,z3,z832,z5]),(0,[z325,z1,z2,z3,z12,z5]),(0,[z0,z1,z833,z3,z4,z5]),(0,[z0,z1,z834,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z835]),(0,[z0,z80,z676,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z836])],[(0,[z0,z1,z2,z3,z5,z837]),(0,[z0,z838,z1,z2,z3,z5]),(0,[z0,z102,z2,z3,z4,z232]),(0,[z280,z0,z1,z3,z95,z5]),(0,[z0,z839,z1,z2,z3,z4]),(0,[z0,z1,z3,z95,z458,z5]),(0,[z0,z80,z1,z357,z3,z5])],[(0,[z0,z840,z1,z2,z3,z5]),(0,[z0,z1,z841,z2,z3,z5]),(0,[z0,z842,z1,z2,z3,z5]),(0,[z0,z93,z1,z2,z535,z3]),(0,[z0,z46,z2,z3,z4,z285]),(0,[z0,z843,z1,z2,z3,z5]),(0,[z0,z331,z2,z3,z342,z5]),(0,[z0,z1,z2,z3,z499,z18]),(0,[z0,z1,z136,z2,z5,z354])]],
   [[(0,[z0,z1,z844,z2,z3,z5]),(0,[z615,z21,z2,z3,z4,z5]),(0,[z181,z1,z338,z2,z3,z5]),(0,[z0,z80,z2,z561,z3,z5]),(0,[z0,z845,z1,z2,z3,z5]),(0,[z0,z60,z188,z2,z3,z5]),(0,[z0,z52,z1,z357,z4,z97]),(0,[z0,z52,z1,z2,z53,z97])],[(0,[z0,z80,z1,z364,z3,z5]),(0,[z0,z1,z846,z3,z12,z5]),(0,[z0,z80,z51,z2,z3,z5]),(0,[z0,z122,z13,z1,z3,z4])],[(0,[z0,z159,z66,z3,z250,z5]),(0,[z0,z1,z847,z2,z3,z5]),(0,[z0,z1,z2,z3,z454,z5]),(0,[z0,z1,z33,z2,z784,z5])],[(0,[z0,z1,z2,z3,z848,z5]),(0,[z0,z1,z849,z2,z3,z5]),(0,[z0,z850,z1,z2,z3,z5])],[(0,[z0,z1,z2,z851,z3,z12]),(0,[z1,z852,z2,z3,z10,z5])],[(0,[z0,z853,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z3,z174]),(0,[z0,z80,z90,z1,z3,z70]),(0,[z0,z52,z93,z1,z2,z97]),(0,[z0,z1,z2,z3,z10,z176])],[(0,[z0,z1,z15,z124,z3,z5]),(0,[z0,z51,z2,z3,z29,z5]),(0,[z0,z1,z2,z535,z3,z4]),(0,[z0,z1,z125,z380,z3,z5])],[(0,[z0,z1,z854,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z855]),(0,[z0,z80,z122,z1,z3,z5]),(0,[z0,z111,z13,z2,z3,z182])],[(0,[z0,z455,z2,z3,z4,z5]),(0,[z0,z856,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z857]),(0,[z0,z1,z2,z3,z5,z858]),(0,[z0,z1,z33,z2,z3,z859]),(0,[z377,z1,z2,z3,z5,z81])],[(0,[z0,z1,z2,z3,z860,z5]),(0,[z0,z1,z357,z3,z23,z5]),(0,[z0,z1,z2,z10,z175,z5]),(0,[z0,z1,z2,z3,z458,z5]),(0,[z0,z1,z125,z3,z458,z5]),(0,[z0,z2,z3,z4,z182,z718]),(0,[z0,z1,z2,z243,z3,z18])],[(0,[z0,z1,z33,z2,z135,z5]),(0,[z0,z1,z2,z3,z861,z5]),(0,[z0,z1,z2,z3,z12,z393]),(0,[z0,z1,z862,z3,z23,z5]),(0,[z0,z1,z2,z3,z77,z82]),(0,[z1,z2,z236,z3,z23,z5])],[(0,[z98,z145,z2,z3,z5,z18]),(0,[z0,z1,z2,z135,z12,z5]),(0,[z0,z159,z66,z3,z155,z5]),(0,[z0,z38,z48,z2,z11,z5]),(0,[z0,z1,z863,z2,z3,z5])],[(0,[z0,z1,z2,z3,z413,z18]),(0,[z7,z618,z1,z2,z4,z5]),(0,[z0,z159,z1,z137,z3,z5]),(0,[z0,z1,z864,z2,z3,z5]),(0,[z0,z1,z865,z2,z3,z5])],[(0,[z0,z1,z2,z3,z866,z5]),(0,[z0,z1,z15,z2,z135,z5]),(0,[z0,z1,z125,z334,z43,z5])],[(0,[z0,z1,z867,z2,z3,z5]),(0,[z0,z1,z2,z161,z44,z18]),(0,[z0,z1,z3,z10,z868,z5])],[(0,[z0,z1,z2,z3,z869,z5]),(0,[z71,z1,z128,z3,z10,z5]),(0,[z0,z159,z3,z4,z5,z281]),(0,[z0,z1,z870,z3,z4,z5]),(0,[z0,z1,z2,z3,z10,z190])]],
   [[(0,[z0,z1,z2,z3,z871,z5]),(0,[z872,z1,z2,z3,z4,z5]),(0,[z88,z0,z1,z341,z4,z5]),(0,[z0,z1,z15,z2,z161,z44]),(0,[z0,z2,z873,z3,z4,z5]),(0,[z0,z1,z14,z3,z10,z77]),(1,[z0,z1,z2,z3,z751])],[(0,[z0,z1,z364,z3,z12,z5]),(0,[z0,z1,z2,z3,z874,z5]),(0,[z0,z1,z2,z3,z875,z5])],[(0,[z0,z1,z2,z876,z3,z5]),(0,[z0,z1,z137,z3,z79,z5]),(0,[z408,z1,z2,z3,z23,z5]),(0,[z0,z298,z66,z2,z3,z5]),(0,[z0,z80,z2,z3,z877,z5]),(0,[z0,z1,z2,z3,z878,z5])],[(0,[z0,z303,z127,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z769]),(0,[z7,z1,z2,z72,z5,z18]),(0,[z0,z1,z2,z3,z4,z551]),(0,[z0,z1,z879,z2,z3,z5]),(0,[z0,z1,z33,z656,z3,z5]),(0,[z0,z1,z120,z2,z177,z5]),(0,[z0,z331,z90,z3,z4,z5])],[(0,[z0,z38,z2,z11,z23,z5]),(0,[z0,z1,z880,z2,z3,z5]),(0,[z56,z80,z1,z2,z3,z105]),(0,[z0,z1,z2,z64,z10,z5])],[(0,[z0,z881,z102,z2,z3,z5]),(0,[z0,z1,z65,z3,z77,z5]),(0,[z0,z1,z137,z33,z3,z5]),(0,[z0,z93,z1,z2,z882,z5]),(0,[z0,z1,z33,z211,z3,z5]),(0,[z0,z1,z2,z489,z3,z18])],[(0,[z0,z883,z1,z2,z4,z5]),(0,[z31,z1,z15,z22,z3,z5]),(0,[z0,z42,z1,z95,z12,z5]),(0,[z0,z132,z33,z2,z160,z5]),(0,[z0,z1,z2,z3,z884,z5])],[(0,[z0,z412,z1,z15,z2,z5]),(0,[z0,z102,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z885,z5]),(0,[z0,z1,z3,z268,z5,z18]),(0,[z0,z1,z2,z3,z886,z5])],[(0,[z0,z1,z311,z33,z3,z5]),(0,[z0,z1,z887,z2,z3,z5]),(0,[z0,z1,z666,z33,z3,z5])],[(0,[z0,z1,z137,z22,z3,z5]),(0,[z0,z1,z888,z2,z3,z5]),(0,[z0,z1,z889,z2,z3,z5]),(0,[z0,z1,z2,z890,z23,z5]),(0,[z0,z1,z3,z10,z268,z5]),(0,[z0,z224,z93,z2,z3,z5]),(0,[z0,z891,z1,z2,z3,z5]),(0,[z0,z1,z892,z3,z5,z18])],[(0,[z0,z102,z15,z2,z3,z5]),(0,[z0,z103,z2,z3,z233,z5]),(0,[z84,z1,z2,z3,z4,z40]),(0,[z0,z1,z2,z3,z893,z5]),(0,[z0,z331,z3,z95,z4,z5])],[(0,[z0,z1,z2,z3,z894,z5]),(0,[z0,z1,z895,z2,z3,z5]),(0,[z0,z1,z33,z125,z43,z5]),(0,[z0,z1,z2,z3,z896,z5])],[(0,[z0,z1,z2,z3,z4,z897]),(0,[z0,z1,z2,z3,z898,z5])],[(0,[z0,z1,z2,z899,z3,z5]),(0,[z0,z1,z33,z239,z3,z5]),(0,[z0,z1,z2,z3,z900,z5]),(0,[z0,z1,z65,z3,z143,z5]),(0,[z0,z1,z3,z268,z4,z393]),(0,[z0,z1,z3,z901,z4,z5]),(0,[z0,z1,z43,z901,z4,z5]),(0,[z0,z1,z2,z341,z10,z5])],[(0,[z0,z1,z231,z2,z3,z5]),(0,[z0,z1,z258,z3,z12,z5]),(0,[z0,z1,z2,z3,z5,z902]),(0,[z0,z1,z15,z609,z3,z5]),(0,[z0,z903,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z904,z5]),(0,[z0,z132,z2,z160,z10,z5]),(0,[z0,z1,z2,z203,z5,z18])],[(0,[z905,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z535,z3,z10]),(0,[z0,z1,z906,z2,z3,z5])]],
   [[(0,[z0,z1,z15,z239,z3,z5]),(0,[z7,z1,z2,z72,z329,z5]),(0,[z0,z1,z2,z3,z907,z5]),(0,[z908,z1,z2,z3,z4,z5]),(0,[z0,z331,z3,z4,z77,z5]),(0,[z0,z2,z3,z5,z286,z18])],[(0,[z0,z1,z909,z3,z12,z5]),(0,[z0,z51,z2,z3,z83,z5]),(0,[z0,z1,z33,z3,z623,z5]),(0,[z701,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z10,z271]),(0,[z0,z1,z2,z3,z170,z5]),(0,[z0,z1,z910,z357,z3,z5]),(0,[z0,z1,z2,z3,z10,z18])],[(0,[z1,z22,z911,z3,z4,z5]),(0,[z0,z455,z2,z95,z4,z5]),(0,[z0,z1,z380,z3,z95,z5]),(0,[z0,z60,z2,z3,z83,z5]),(0,[z0,z46,z15,z2,z3,z67]),(0,[z225,z1,z223,z2,z3,z5])],[(0,[z73,z80,z21,z2,z3,z5]),(0,[z0,z1,z912,z2,z3,z5]),(0,[z0,z1,z33,z515,z3,z5]),(0,[z0,z93,z129,z2,z3,z5]),(0,[z0,z1,z2,z161,z10,z44])],[(0,[z0,z2,z160,z913,z4,z5]),(0,[z0,z1,z33,z3,z78,z5]),(0,[z0,z1,z120,z2,z5,z354]),(0,[z0,z914,z1,z2,z3,z5])],[(0,[z0,z331,z2,z3,z4,z5]),(0,[z0,z159,z1,z341,z4,z5]),(0,[z617,z0,z1,z2,z3,z186]),(0,[z0,z46,z2,z185,z3,z67]),(0,[z0,z122,z1,z185,z3,z5]),(0,[z0,z1,z2,z3,z915,z5]),(0,[z0,z331,z125,z3,z4,z5]),(0,[z0,z331,z90,z1,z3,z4])],[(0,[z0,z1,z2,z3,z916,z5]),(0,[z0,z1,z2,z917,z5,z106]),(0,[z181,z1,z2,z3,z5,z81]),(0,[z88,z0,z80,z141,z3,z5])],[(0,[z0,z918,z2,z3,z4,z5]),(0,[z0,z1,z919,z2,z3,z5]),(0,[z0,z920,z1,z2,z3,z5]),(0,[z0,z331,z14,z2,z3,z4])],[(0,[z0,z1,z2,z3,z921,z5]),(0,[z0,z1,z239,z3,z4,z5]),(0,[z0,z1,z922,z2,z23,z5]),(0,[z0,z119,z1,z2,z923,z5]),(0,[z0,z119,z1,z2,z10,z5]),(0,[z0,z1,z125,z43,z4,z5])],[(0,[z0,z93,z412,z1,z2,z5]),(0,[z31,z1,z184,z22,z3,z5]),(0,[z7,z93,z1,z2,z72,z5]),(0,[z0,z1,z636,z2,z535,z3]),(0,[z0,z46,z122,z1,z3,z4]),(0,[z0,z924,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z925,z5]),(0,[z0,z926,z1,z2,z4,z5]),(0,[z148,z1,z2,z3,z113,z5])],[(0,[z0,z1,z2,z3,z927,z5]),(0,[z0,z1,z137,z2,z3,z5]),(0,[z7,z0,z1,z33,z95,z5]),(0,[z0,z1,z15,z328,z3,z5])],[(0,[z0,z1,z928,z2,z3,z5]),(0,[z0,z1,z2,z929,z3,z5]),(0,[z0,z1,z2,z930,z3,z5])],[(0,[z0,z1,z2,z3,z931,z5]),(0,[z0,z93,z1,z2,z175,z5]),(0,[z0,z1,z2,z3,z5,z932])],[(0,[z0,z1,z2,z4,z5,z933]),(0,[z0,z1,z2,z3,z10,z643]),(0,[z0,z13,z1,z2,z3,z82]),(0,[z0,z1,z15,z3,z268,z5]),(0,[z0,z1,z2,z95,z4,z551]),(0,[z0,z1,z2,z3,z934,z393]),(0,[z0,z513,z1,z164,z3,z5]),(0,[z0,z1,z935,z2,z3,z5])],[(0,[z0,z1,z2,z936,z4,z5]),(0,[z574,z1,z2,z3,z12,z5]),(0,[z280,z0,z1,z2,z64,z5]),(0,[z0,z1,z937,z357,z3,z5])],[(0,[z98,z93,z145,z2,z3,z5]),(0,[z0,z938,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z939,z5])]],
   [[(0,[z940,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z174,z18]),(0,[z84,z93,z1,z2,z3,z40]),(0,[z0,z941,z1,z2,z3,z5]),(0,[z0,z13,z2,z3,z182,z8])],[(0,[z0,z1,z2,z3,z4,z942]),(0,[z0,z1,z2,z943,z3,z5]),(0,[z84,z1,z2,z3,z23,z40]),(0,[z0,z1,z2,z291,z3,z5]),(0,[z0,z93,z197,z2,z3,z5]),(0,[z0,z944,z2,z3,z5,z18])],[(0,[z0,z441,z1,z2,z12,z5]),(0,[z0,z1,z2,z3,z945,z5]),(0,[z946,z0,z1,z2,z3,z5]),(0,[z0,z1,z947,z2,z3,z5]),(0,[z0,z1,z14,z341,z4,z5])],[(0,[z0,z80,z1,z2,z297,z5]),(0,[z0,z1,z184,z2,z890,z5]),(0,[z0,z1,z2,z43,z4,z174]),(0,[z1,z2,z3,z12,z189,z5]),(0,[z0,z1,z33,z125,z256,z5])],[(0,[z98,z145,z15,z2,z3,z5]),(0,[z0,z1,z2,z3,z948,z5]),(0,[z1,z2,z3,z238,z23,z5]),(0,[z0,z60,z1,z125,z3,z5])],[(0,[z225,z1,z2,z3,z12,z5]),(0,[z0,z1,z949,z2,z3,z5]),(0,[z0,z46,z2,z3,z4,z431]),(0,[z0,z1,z357,z3,z4,z5]),(0,[z0,z1,z2,z3,z950,z5]),(0,[z0,z1,z2,z951,z3,z5])],[(0,[z0,z1,z862,z3,z4,z5]),(0,[z0,z1,z2,z3,z952,z5]),(0,[z0,z1,z2,z243,z3,z34])],[(0,[z0,z13,z2,z3,z23,z182]),(0,[z0,z1,z2,z3,z953,z5]),(0,[z88,z0,z46,z90,z3,z4]),(0,[z0,z9,z66,z2,z3,z5]),(0,[z0,z80,z314,z2,z3,z5]),(0,[z0,z1,z33,z3,z177,z5]),(0,[z0,z1,z2,z3,z954,z5])],[(0,[z71,z700,z1,z3,z4,z5]),(0,[z0,z1,z955,z2,z3,z5]),(0,[z0,z1,z956,z2,z3,z5]),(0,[z0,z957,z1,z2,z3,z5]),(0,[z0,z1,z258,z3,z53,z5])],[(0,[z1,z2,z3,z12,z5,z199]),(0,[z195,z0,z1,z294,z3,z5]),(0,[z0,z1,z2,z958,z3,z5]),(0,[z0,z1,z2,z959,z3,z5]),(0,[z0,z2,z3,z4,z5,z960]),(0,[z0,z1,z2,z829,z3,z5]),(0,[z0,z961,z1,z2,z3,z5])],[(0,[z0,z962,z2,z3,z4,z5])],[(0,[z31,z1,z22,z3,z12,z5]),(0,[z0,z1,z2,z929,z135,z5]),(0,[z0,z1,z2,z12,z175,z5])],[(0,[z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z2,z3,z963,z5]),(0,[z0,z964,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z965,z5]),(0,[z0,z962,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z923,z5]),(0,[z0,z966,z1,z2,z3,z5])],[(0,[z0,z967,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z23,z968]),(0,[z0,z1,z2,z3,z551,z18])],[(0,[z0,z1,z137,z184,z3,z5]),(0,[z0,z1,z796,z364,z3,z5]),(0,[z0,z1,z2,z3,z442,z5]),(0,[z0,z1,z2,z3,z4,z757]),(0,[z88,z0,z636,z141,z3,z5]),(0,[z0,z1,z2,z152,z256,z5]),(0,[z969,z0,z1,z3,z4,z5])],[(0,[z0,z1,z2,z917,z4,z5]),(0,[z0,z1,z2,z3,z4,z718]),(0,[z0,z1,z970,z2,z3,z5])]],
   [[(0,[z56,z1,z2,z3,z237,z105]),(0,[z0,z38,z2,z11,z4,z5]),(0,[z0,z1,z2,z243,z3,z304]),(0,[z0,z1,z2,z3,z971,z5]),(0,[z0,z90,z3,z4,z286,z70])],[(0,[z0,z1,z972,z3,z4,z5]),(0,[z0,z1,z2,z3,z973,z5])],[(0,[z0,z1,z2,z3,z974,z5]),(0,[z0,z1,z2,z901,z4,z5]),(0,[z0,z1,z125,z901,z4,z5]),(0,[z0,z1,z2,z161,z4,z975])],[(0,[z0,z1,z2,z3,z976,z5]),(0,[z0,z1,z2,z3,z977,z5]),(0,[z0,z1,z120,z2,z110,z5]),(0,[z978,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z297,z23,z5])],[(0,[z0,z1,z2,z3,z979,z5]),(0,[z0,z1,z2,z890,z4,z5]),(0,[z0,z102,z239,z3,z4,z5]),(0,[z192,z1,z231,z2,z3,z5]),(0,[z0,z103,z2,z3,z399,z5]),(0,[z0,z1,z980,z2,z3,z5]),(0,[z0,z1,z258,z3,z5,z18])],[(0,[z73,z21,z15,z2,z3,z5]),(0,[z981,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z788]),(0,[z982,z1,z2,z3,z4,z5]),(0,[z0,z132,z160,z268,z4,z5]),(0,[z0,z1,z33,z3,z59,z5]),(0,[z0,z1,z2,z3,z983,z5])],[(0,[z0,z1,z2,z3,z984,z5]),(0,[z0,z1,z2,z3,z10,z174]),(0,[z0,z80,z438,z1,z2,z3]),(0,[z0,z1,z985,z2,z3,z5])],[(0,[z0,z1,z986,z2,z3,z5]),(0,[z0,z987,z1,z2,z3,z5])],[(0,[z0,z1,z988,z2,z3,z5]),(0,[z0,z1,z2,z3,z989,z5]),(0,[z990,z0,z1,z2,z3,z5]),(0,[z0,z1,z328,z14,z3,z5])],[(0,[z0,z93,z127,z1,z2,z3]),(0,[z0,z1,z2,z4,z5,z991]),(0,[z0,z1,z992,z2,z3,z5]),(0,[z0,z1,z2,z993,z4,z5]),(0,[z0,z1,z919,z239,z3,z5]),(0,[z649,z1,z2,z3,z23,z5]),(0,[z0,z42,z1,z430,z95,z5])],[(0,[z0,z93,z1,z747,z3,z5]),(0,[z0,z26,z1,z2,z3,z186]),(0,[z0,z13,z2,z3,z182,z18]),(0,[z0,z2,z3,z994,z4,z5]),(0,[z0,z1,z2,z330,z3,z18]),(0,[z0,z111,z2,z3,z228,z5])],[(0,[z84,z0,z1,z2,z3,z34]),(0,[z995,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z996]),(0,[z0,z1,z33,z3,z635,z5])],[(0,[z0,z1,z2,z3,z997,z5]),(0,[z0,z1,z2,z998,z3,z5]),(0,[z0,z132,z2,z291,z160,z5]),(0,[z0,z1,z2,z3,z999,z5]),(0,[z0,z1,z3,z79,z824,z5])],[(0,[z73,z1,z231,z2,z3,z5]),(0,[z0,z1,z2,z3,z1000,z5]),(0,[z0,z1,z2,z3,z10,z34])],[(0,[z226,z0,z1,z3,z5,z18]),(0,[z0,z1,z2,z3,z1001,z5]),(0,[z0,z1,z123,z125,z3,z5]),(0,[z0,z1,z2,z388,z4,z44]),(0,[z0,z1,z2,z76,z10,z5]),(0,[z0,z1,z2,z1002,z4,z5]),(0,[z0,z1,z2,z3,z1003,z5]),(0,[z0,z1,z3,z268,z308,z5])]],
   [[(0,[z0,z207,z1,z2,z3,z12]),(0,[z0,z1,z2,z3,z470,z5]),(0,[z0,z1,z1004,z2,z3,z5]),(0,[z0,z93,z1,z258,z3,z5]),(0,[z0,z1,z33,z2,z161,z44]),(0,[z0,z1,z341,z4,z5,z70]),(0,[z0,z90,z1,z406,z3,z70])],[(0,[z0,z441,z93,z1,z2,z5]),(0,[z71,z1,z128,z3,z355,z5]),(0,[z0,z1005,z1,z2,z3,z5]),(0,[z0,z1,z33,z2,z3,z1006])],[(0,[z0,z1,z2,z1007,z4,z5]),(0,[z0,z1,z1008,z2,z3,z5]),(0,[z0,z1,z2,z3,z1009,z5]),(0,[z0,z1,z2,z3,z304,z70])],[(0,[z0,z93,z102,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1010]),(0,[z0,z52,z1,z2,z4,z975])],[(0,[z0,z1,z922,z2,z4,z5]),(0,[z0,z1,z1011,z3,z4,z5]),(0,[z0,z1,z2,z3,z12,z232]),(0,[z0,z80,z1,z2,z3,z393]),(0,[z0,z80,z1,z14,z3,z77])],[(0,[z0,z1,z2,z3,z1012,z5]),(0,[z195,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1013,z5]),(0,[z0,z1,z2,z3,z10,z19])],[(0,[z31,z1,z33,z22,z3,z5]),(0,[z0,z1,z362,z3,z5,z18]),(0,[z0,z1,z2,z3,z5,z16]),(0,[z0,z1,z1014,z2,z3,z5]),(0,[z0,z1,z1015,z2,z3,z5])],[(0,[z0,z1,z158,z3,z5,z18]),(0,[z0,z1,z277,z2,z3,z5]),(0,[z0,z1,z65,z125,z3,z5]),(0,[z1,z2,z3,z5,z105,z81]),(0,[z0,z91,z229,z2,z3,z5]),(0,[z0,z1,z2,z3,z1016,z5])],[(0,[z71,z80,z1,z128,z3,z5]),(0,[z0,z1,z239,z3,z12,z5]),(0,[z0,z1017,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z304]),(0,[z0,z298,z13,z2,z3,z5]),(0,[z0,z1,z2,z3,z1018,z5]),(0,[z0,z1,z2,z4,z44,z975])],[(0,[z0,z1,z1019,z2,z3,z5]),(0,[z0,z102,z2,z3,z10,z5])],[(0,[z0,z132,z240,z2,z4,z5]),(0,[z0,z80,z698,z2,z3,z5]),(0,[z0,z1,z2,z3,z1020,z5]),(0,[z0,z93,z154,z2,z3,z5]),(0,[z0,z46,z122,z3,z4,z5]),(0,[z0,z1,z3,z497,z5,z215]),(0,[z0,z1,z2,z1021,z3,z5])],[(0,[z0,z1022,z1,z2,z3,z5]),(0,[z71,z1,z128,z3,z23,z5]),(0,[z0,z1,z2,z3,z470,z174]),(0,[z0,z112,z2,z3,z214,z5]),(0,[z0,z1,z2,z3,z5,z1023]),(0,[z280,z0,z1,z164,z3,z5]),(0,[z0,z1024,z1,z2,z3,z5]),(0,[z0,z1,z1025,z3,z4,z5]),(0,[z0,z1,z2,z4,z975,z97])],[(0,[z0,z1,z1026,z2,z3,z5]),(0,[z0,z1,z2,z3,z1027,z5]),(0,[z0,z1,z14,z3,z23,z77]),(0,[z1,z2,z422,z3,z23,z5]),(0,[z0,z1,z362,z3,z4,z393]),(0,[z0,z1,z2,z3,z5,z1028])],[(0,[z0,z1,z2,z3,z1029,z5]),(0,[z7,z1,z2,z697,z4,z5]),(0,[z0,z1,z2,z3,z1030,z12]),(0,[z56,z1,z15,z2,z3,z105]),(0,[z1031,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1032,z5]),(0,[z0,z1,z211,z3,z10,z5])],[(0,[z0,z412,z1,z2,z12,z5]),(0,[z0,z1,z158,z3,z737,z5]),(0,[z0,z1,z2,z3,z1033,z5]),(0,[z37,z1,z2,z75,z12,z5]),(0,[z0,z93,z1,z3,z5,z215]),(0,[z0,z52,z1,z33,z2,z97])],[(0,[z0,z1034,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1035,z5]),(0,[z0,z1,z2,z3,z1036,z5]),(0,[z0,z1,z328,z3,z5,z115])]],
   [[(0,[z0,z1,z2,z3,z1037,z5]),(0,[z0,z1,z2,z64,z23,z5]),(0,[z0,z1038,z2,z3,z4,z5]),(0,[z0,z1,z33,z2,z890,z5])],[(0,[z0,z1,z2,z1039,z4,z5]),(0,[z0,z1,z2,z3,z1040,z5]),(0,[z0,z1,z1041,z3,z4,z5])],[(0,[z0,z1042,z2,z3,z4,z5]),(0,[z477,z1,z2,z3,z12,z5]),(0,[z0,z46,z33,z2,z3,z67]),(0,[z0,z1043,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1044,z5])],[(0,[z7,z1,z364,z72,z4,z5]),(0,[z0,z1,z2,z3,z5,z1045]),(0,[z0,z1,z2,z3,z1046,z5]),(0,[z0,z1047,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1048,z5]),(0,[z56,z575,z1,z2,z3,z4]),(0,[z0,z66,z3,z4,z5,z648]),(0,[z0,z1,z1049,z3,z4,z5]),(0,[z0,z13,z2,z3,z4,z182]),(0,[z0,z1,z1050,z2,z3,z5])],[(0,[z0,z127,z1,z2,z3,z12]),(0,[z0,z1,z2,z3,z4,z1051]),(0,[z0,z962,z2,z3,z5,z106]),(0,[z0,z1,z2,z3,z1052,z5]),(0,[z0,z1,z1053,z2,z3,z5])],[(0,[z0,z1,z184,z3,z95,z5]),(0,[z0,z20,z2,z3,z494,z5]),(0,[z0,z1,z357,z3,z12,z5])],[(0,[z0,z1,z1054,z2,z3,z5]),(0,[z0,z93,z1,z362,z3,z5]),(0,[z0,z1,z1055,z2,z3,z5]),(0,[z0,z1,z2,z3,z1056,z5])],[(0,[z0,z517,z1,z95,z4,z5]),(0,[z84,z1,z2,z3,z39,z40]),(0,[z0,z1,z2,z3,z5,z1057]),(0,[z0,z1,z2,z3,z1058,z5])],[(0,[z0,z1,z2,z1059,z4,z5]),(0,[z0,z1,z1060,z3,z4,z5]),(0,[z0,z1,z2,z3,z1061,z5])],[(0,[z0,z1062,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z968]),(0,[z0,z1,z2,z341,z23,z5]),(0,[z0,z159,z66,z3,z458,z5]),(0,[z0,z1,z2,z3,z1063,z5]),(0,[z0,z1,z130,z3,z276,z5]),(0,[z0,z1064,z2,z3,z4,z5]),(0,[z800,z1,z2,z3,z4,z5])],[(0,[z0,z132,z2,z160,z23,z5]),(0,[z0,z1065,z1,z2,z3,z5]),(0,[z0,z46,z2,z3,z454,z67])],[(0,[z0,z1,z2,z3,z1066,z5]),(0,[z0,z1,z33,z671,z3,z5]),(1,[z0,z962,z2,z3,z5]),(0,[z0,z1067,z1,z2,z3,z5]),(0,[z0,z1068,z1,z2,z3,z5])],[(0,[z0,z1069,z1,z2,z3,z5]),(0,[z0,z1,z1070,z3,z23,z5]),(0,[z0,z46,z449,z2,z3,z4]),(0,[z0,z1,z810,z3,z4,z5]),(0,[z0,z1,z2,z3,z1071,z5]),(0,[z0,z1,z2,z3,z1072,z5]),(0,[z0,z1,z130,z3,z10,z5])],[(0,[z0,z1,z2,z3,z1073,z5]),(0,[z0,z102,z2,z3,z470,z5]),(0,[z0,z1074,z1,z2,z3,z5]),(0,[z0,z1,z33,z3,z268,z5])],[(0,[z0,z207,z1,z158,z3,z4])],[(0,[z0,z1,z2,z3,z5,z1075]),(0,[z0,z1076,z1,z2,z3,z5]),(0,[z0,z1,z1077,z2,z3,z5]),(0,[z0,z1078,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1079,z5]),(0,[z0,z1,z2,z917,z12,z5]),(0,[z0,z1,z2,z161,z23,z44]),(0,[z0,z38,z93,z2,z11,z5]),(0,[z0,z1,z2,z3,z4,z751])]],
   [[(0,[z0,z1,z2,z297,z4,z5]),(0,[z0,z1,z2,z3,z393,z18]),(0,[z0,z80,z9,z2,z3,z5])],[(0,[z98,z207,z145,z2,z3,z4]),(0,[z0,z1,z1080,z2,z3,z5]),(0,[z222,z1,z2,z3,z23,z5]),(0,[z0,z438,z93,z1,z2,z3]),(0,[z0,z1,z2,z3,z1081,z5]),(0,[z0,z1,z2,z3,z1082,z5]),(0,[z0,z1,z2,z3,z5,z1083]),(0,[z0,z1,z2,z341,z433,z5]),(0,[z0,z1,z2,z3,z5,z1084])],[(0,[z0,z80,z1,z2,z76,z5]),(0,[z0,z1,z1085,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1086,z5]),(0,[z0,z1,z2,z3,z5,z1087]),(0,[z0,z1,z2,z3,z1088,z5])],[(0,[z98,z145,z33,z2,z3,z5]),(0,[z0,z1,z1089,z2,z3,z5]),(0,[z0,z1,z2,z113,z1090,z5]),(0,[z0,z1091,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1092,z5]),(0,[z0,z1,z2,z3,z10,z619]),(0,[z0,z1,z2,z17,z134,z5])],[(0,[z0,z1,z2,z135,z5,z18]),(0,[z0,z1,z209,z2,z110,z5]),(0,[z0,z1,z2,z3,z5,z1093]),(0,[z0,z93,z463,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1094,z5]),(0,[z0,z80,z2,z3,z5,z286]),(0,[z0,z1,z2,z1095,z3,z5])],[(0,[z31,z1,z241,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1096]),(0,[z0,z1,z2,z3,z113,z82])],[(0,[z0,z1,z2,z1097,z3,z5]),(0,[z0,z438,z1,z381,z2,z3]),(0,[z0,z1,z1098,z2,z3,z5]),(0,[z0,z331,z90,z2,z3,z4]),(0,[z0,z1,z1099,z258,z3,z5])],[(0,[z0,z1,z137,z128,z3,z5]),(0,[z0,z1,z2,z3,z4,z1100]),(0,[z0,z1,z2,z3,z23,z788]),(0,[z0,z1,z2,z1101,z4,z5]),(0,[z0,z1102,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1103,z5]),(0,[z0,z93,z132,z2,z160,z5]),(0,[z372,z0,z1,z95,z4,z5]),(0,[z0,z1,z15,z2,z1104,z5]),(0,[z0,z1,z2,z3,z557,z18])],[(0,[z0,z1,z1105,z2,z3,z5]),(0,[z0,z1,z2,z3,z409,z18]),(0,[z0,z455,z2,z3,z12,z5]),(0,[z0,z1,z364,z3,z5,z18]),(0,[z88,z0,z3,z4,z529,z5]),(0,[z0,z1,z2,z3,z1106,z5]),(0,[z0,z1,z2,z548,z4,z97])],[(0,[z0,z2,z3,z1107,z4,z5]),(0,[z0,z1,z15,z2,z297,z5]),(0,[z0,z1,z1108,z2,z3,z5]),(0,[z88,z0,z141,z3,z10,z5]),(0,[z0,z924,z122,z1,z3,z5]),(0,[z0,z1,z1109,z2,z3,z5]),(0,[z0,z1,z33,z665,z3,z5]),(0,[z1,z852,z2,z3,z4,z5])],[(0,[z0,z1110,z1,z2,z3,z5]),(0,[z0,z1111,z1,z2,z3,z4]),(0,[z0,z2,z3,z5,z1112,z106]),(0,[z0,z1,z15,z3,z5,z36]),(0,[z0,z1,z2,z3,z1113,z5])],[(0,[z0,z441,z303,z1,z2,z5]),(0,[z0,z1,z2,z3,z355,z5]),(0,[z0,z1,z841,z2,z297,z5]),(0,[z0,z1114,z455,z2,z3,z5]),(0,[z0,z38,z455,z2,z4,z5])],[(0,[z0,z1115,z1,z2,z3,z4]),(0,[z0,z1116,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z859]),(0,[z0,z1,z2,z3,z10,z266]),(0,[z0,z1,z2,z3,z1117,z5]),(0,[z0,z962,z2,z3,z5,z105]),(0,[z0,z1,z33,z2,z64,z5]),(0,[z0,z298,z2,z3,z233,z5]),(0,[z0,z1,z3,z824,z4,z5])]],
   [[(0,[z0,z1118,z1,z2,z3,z5]),(0,[z0,z42,z1,z95,z5,z18]),(0,[z0,z1,z33,z2,z1119,z5])],[(0,[z0,z1,z1120,z2,z3,z5]),(0,[z0,z1,z2,z3,z1121,z5]),(0,[z280,z88,z0,z141,z3,z5])],[(0,[z0,z127,z1,z158,z3,z4]),(0,[z0,z1,z364,z135,z4,z5]),(0,[z0,z1,z2,z3,z105,z82]),(0,[z1,z2,z3,z389,z23,z5]),(0,[z0,z1,z2,z1122,z4,z5]),(0,[z0,z1,z15,z2,z64,z5]),(0,[z0,z1,z1123,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1124])],[(0,[z0,z1,z1125,z2,z3,z5]),(0,[z56,z1,z2,z4,z175,z105]),(0,[z0,z1126,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1127,z5]),(0,[z0,z1,z2,z3,z1128,z5])],[(0,[z0,z1,z1129,z2,z3,z5]),(0,[z0,z1,z1130,z2,z3,z5]),(0,[z0,z1,z2,z3,z77,z304])],[(0,[z98,z127,z145,z2,z3,z4]),(0,[z0,z132,z2,z386,z4,z5]),(0,[z0,z1,z2,z3,z1131,z5]),(0,[z0,z1,z2,z3,z5,z1132]),(0,[z0,z1,z1133,z2,z3,z5]),(0,[z0,z1,z787,z3,z5,z18])],[(0,[z0,z1,z2,z3,z1134,z5]),(0,[z73,z21,z33,z2,z3,z5]),(0,[z0,z1,z2,z3,z1135,z5]),(0,[z0,z1,z2,z3,z12,z551]),(0,[z0,z1,z2,z1136,z3,z5]),(0,[z0,z1,z2,z1137,z3,z5]),(0,[z0,z1,z2,z882,z4,z5]),(0,[z0,z1,z1138,z3,z4,z5]),(0,[z0,z93,z1,z2,z203,z5]),(0,[z0,z1,z2,z3,z19,z186]),(0,[z0,z9,z2,z3,z83,z5]),(0,[z0,z15,z2,z3,z5,z286])],[(0,[z71,z1,z128,z3,z4,z5]),(0,[z0,z1139,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1140,z5]),(0,[z0,z438,z1,z33,z2,z3]),(0,[z0,z1,z2,z3,z1141,z5]),(0,[z0,z1,z33,z357,z3,z5]),(0,[z0,z1,z191,z328,z3,z5])],[(0,[z0,z1142,z1,z2,z3,z5]),(0,[z0,z1,z364,z3,z329,z5]),(0,[z0,z1,z2,z3,z1143,z5]),(0,[z0,z1,z14,z3,z4,z77]),(0,[z0,z1,z2,z3,z5,z1144])],[(0,[z0,z1,z1145,z3,z4,z5]),(0,[z0,z52,z1,z2,z3,z82]),(0,[z0,z1,z2,z3,z1146,z5])],[(0,[z0,z1,z1147,z3,z4,z5]),(0,[z0,z1,z2,z3,z1148,z5]),(0,[z7,z455,z2,z72,z4,z5]),(0,[z0,z1,z33,z364,z3,z5]),(0,[z0,z119,z1,z2,z4,z97]),(0,[z0,z1,z15,z357,z3,z5]),(0,[z0,z52,z1,z2,z305,z97])],[(0,[z0,z1,z713,z3,z4,z5])],[(0,[z0,z881,z1,z2,z3,z5]),(0,[z0,z1,z2,z64,z4,z5]),(0,[z0,z1,z125,z64,z4,z5]),(0,[z0,z438,z66,z2,z3,z4]),(0,[z0,z1,z2,z152,z352,z5])],[(0,[z0,z1,z15,z364,z3,z5]),(0,[z0,z1,z2,z3,z1149,z5]),(0,[z84,z1,z2,z3,z12,z40]),(0,[z0,z1,z15,z62,z3,z5]),(0,[z0,z1,z2,z5,z736,z18])],[(0,[z0,z1,z2,z3,z1150,z5]),(0,[z0,z1,z2,z64,z1151,z5]),(1,[z775,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1152]),(0,[z0,z1,z362,z3,z308,z5]),(0,[z0,z80,z1,z2,z3,z717]),(0,[z0,z1,z1153,z3,z4,z5])],[(0,[z0,z1,z184,z2,z297,z5]),(0,[z0,z1,z452,z2,z256,z5]),(0,[z0,z1,z2,z3,z218,z18])]],
   [[(0,[z0,z1,z2,z3,z1154,z5]),(0,[z0,z1,z1155,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1156]),(0,[z0,z1,z2,z3,z497,z5])],[(0,[z353,z1,z22,z3,z4,z5]),(0,[z0,z1,z1157,z2,z3,z5]),(0,[z0,z1,z803,z3,z4,z5]),(0,[z0,z1,z2,z3,z1158,z5])],[(0,[z0,z1,z2,z1159,z3,z5]),(0,[z0,z93,z1,z2,z3,z174]),(0,[z56,z1,z2,z3,z249,z105]),(0,[z0,z1,z2,z3,z5,z1160]),(0,[z0,z298,z132,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1161]),(0,[z373,z567,z1,z2,z3,z5]),(0,[z0,z331,z93,z2,z3,z5]),(0,[z0,z1,z33,z3,z95,z5]),(0,[z0,z1,z1162,z2,z3,z5])],[(0,[z0,z303,z1,z2,z3,z5]),(0,[z0,z412,z1,z33,z2,z5]),(0,[z0,z1163,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z23,z174]),(0,[z88,z0,z1,z65,z3,z5]),(0,[z0,z80,z2,z3,z214,z5]),(0,[z0,z1164,z1,z2,z3,z5])],[(0,[z0,z1165,z1,z2,z3,z4]),(0,[z519,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z1166,z76,z5]),(0,[z0,z1,z328,z3,z143,z5]),(1,[z0,z1,z2,z829,z5])],[(0,[z0,z1167,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1168,z5]),(0,[z0,z1,z1169,z3,z4,z5]),(0,[z0,z502,z1,z2,z109,z5]),(0,[z0,z1,z2,z3,z1170,z5]),(0,[z0,z1,z2,z341,z4,z5])],[(0,[z226,z0,z412,z1,z4,z5]),(0,[z0,z1,z2,z3,z23,z859]),(0,[z0,z1,z1171,z2,z3,z5]),(0,[z0,z1172,z1,z2,z4,z5]),(0,[z0,z132,z2,z160,z4,z5]),(0,[z0,z1,z1173,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1174]),(0,[z0,z1,z1175,z2,z3,z5]),(0,[z0,z1,z2,z3,z824,z5])],[(0,[z0,z1176,z1,z2,z3,z5]),(0,[z0,z1,z2,z1059,z12,z5]),(0,[z0,z331,z2,z3,z12,z5]),(0,[z0,z1,z1070,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1177])],[(0,[z0,z1,z2,z3,z467,z5]),(0,[z0,z1,z2,z3,z5,z1178]),(0,[z1179,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z268,z4,z551]),(0,[z0,z1,z15,z3,z378,z5]),(0,[z477,z20,z1,z2,z3,z5]),(0,[z0,z748,z2,z3,z4,z5]),(1,[z0,z331,z90,z3,z4])],[(0,[z0,z1180,z2,z3,z4,z5]),(0,[z0,z1,z2,z1181,z4,z5]),(0,[z0,z93,z455,z2,z3,z5]),(0,[z0,z1,z2,z3,z1182,z5]),(0,[z0,z1183,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1184,z5]),(0,[z0,z1,z125,z43,z12,z5]),(0,[z507,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z23,z1185,z5]),(0,[z0,z26,z1,z2,z3,z202]),(0,[z0,z1,z15,z2,z1186,z5]),(0,[z0,z1,z2,z161,z4,z44]),(0,[z0,z1187,z1,z2,z3,z5])],[(0,[z0,z1,z1188,z3,z4,z5]),(0,[z0,z441,z1,z2,z5,z18]),(0,[z0,z1,z1189,z3,z4,z5]),(0,[z0,z1,z2,z3,z1190,z5]),(0,[z0,z159,z66,z3,z10,z5]),(0,[z0,z1,z2,z3,z5,z1191]),(0,[z0,z1,z1192,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1193,z5]),(0,[z56,z1,z33,z2,z3,z105]),(0,[z0,z1,z15,z2,z3,z393]),(0,[z0,z1,z2,z3,z551,z799]),(0,[z0,z13,z2,z3,z162,z182]),(0,[z0,z1,z191,z2,z3,z5]),(0,[z0,z1,z15,z14,z3,z77])],[(0,[z0,z1194,z1,z2,z3,z5]),(0,[z0,z80,z1,z2,z3,z232]),(0,[z0,z1195,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1196,z5]),(0,[z1197,z0,z1,z2,z3,z5])],[(0,[z37,z93,z1,z2,z75,z5]),(0,[z0,z80,z1,z2,z3,z758])]],
   [[(0,[z0,z1,z2,z3,z1198,z5]),(0,[z0,z1,z2,z4,z1185,z5]),(0,[z0,z1,z2,z1199,z3,z5]),(0,[z0,z119,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z5,z1200]),(0,[z0,z1,z2,z1201,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1202]),(0,[z0,z1,z1203,z2,z3,z5]),(0,[z0,z1,z2,z3,z1204,z5]),(0,[z0,z1,z2,z3,z1205,z5]),(0,[z0,z1,z33,z3,z235,z5]),(0,[z0,z1,z1206,z2,z3,z5])],[(0,[z0,z455,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z5,z1207]),(0,[z775,z1,z2,z3,z4,z5]),(0,[z0,z80,z42,z1,z95,z5]),(0,[z0,z93,z1,z211,z3,z5])],[(0,[z0,z1,z2,z3,z1208,z5]),(0,[z0,z1,z2,z829,z276,z5])],[(0,[z0,z1,z2,z3,z1209,z5]),(0,[z0,z80,z13,z2,z3,z182]),(0,[z0,z46,z2,z3,z10,z67]),(0,[z0,z122,z1,z3,z10,z5])],[(0,[z31,z1,z22,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z788]),(0,[z0,z1,z2,z3,z5,z1210]),(0,[z0,z102,z2,z3,z23,z5]),(0,[z1,z2,z3,z238,z5,z105]),(0,[z0,z1,z2,z3,z598,z18]),(0,[z0,z1,z2,z3,z1211,z5]),(0,[z0,z1212,z1,z2,z3,z5])],[(0,[z1213,z145,z2,z3,z4,z5]),(0,[z7,z1,z2,z72,z4,z232]),(0,[z0,z1214,z1,z2,z3,z5]),(0,[z0,z1,z2,z17,z149,z5]),(0,[z0,z80,z1,z2,z535,z3]),(0,[z0,z80,z147,z2,z3,z5])],[(0,[z0,z94,z1,z2,z3,z5]),(0,[z88,z775,z1,z2,z3,z5]),(0,[z88,z0,z438,z1,z3,z4]),(0,[z88,z0,z498,z3,z4,z5]),(0,[z88,z0,z298,z2,z3,z5]),(0,[z0,z13,z1,z2,z3,z304]),(0,[z0,z1,z2,z1215,z3,z5]),(0,[z0,z1,z1216,z2,z3,z5])],[(0,[z0,z1,z1217,z2,z3,z5]),(0,[z0,z1,z1218,z2,z3,z5]),(0,[z0,z1,z1219,z3,z4,z5]),(0,[z0,z159,z1,z65,z3,z5]),(0,[z0,z1,z2,z3,z603,z18]),(0,[z0,z1,z2,z3,z5,z1220]),(0,[z0,z93,z1,z125,z43,z5]),(0,[z0,z1,z1221,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1222]),(0,[z0,z1,z50,z33,z3,z5])],[(0,[z0,z1,z1223,z2,z3,z5]),(0,[z192,z567,z1,z2,z3,z5]),(0,[z0,z46,z103,z2,z3,z5]),(0,[z0,z1,z211,z3,z23,z5]),(0,[z0,z38,z2,z913,z4,z5])],[(0,[z0,z441,z1,z33,z2,z5]),(0,[z7,z1,z239,z72,z4,z5]),(0,[z0,z1224,z1,z2,z3,z5]),(0,[z280,z0,z1,z2,z76,z5])],[(0,[z0,z1,z2,z3,z1225,z5]),(0,[z0,z119,z1,z2,z4,z174])],[(0,[z0,z1,z3,z1226,z4,z5]),(0,[z31,z1,z22,z135,z4,z5]),(0,[z31,z567,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z308,z393]),(0,[z0,z1,z33,z164,z3,z5]),(0,[z0,z1,z2,z3,z1227,z5])],[(0,[z0,z1,z2,z3,z5,z1228]),(0,[z0,z1,z2,z3,z1229,z5]),(0,[z0,z962,z2,z3,z12,z5]),(0,[z88,z0,z60,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1230])],[(0,[z0,z207,z412,z1,z2,z4]),(0,[z0,z1,z2,z3,z5,z1231]),(0,[z0,z1114,z1,z2,z3,z5]),(0,[z0,z1,z1232,z2,z3,z5]),(0,[z0,z1,z2,z193,z3,z18]),(0,[z88,z0,z93,z141,z3,z5]),(0,[z0,z1,z2,z3,z1233,z5]),(0,[z0,z1,z178,z125,z3,z5])],[(0,[z0,z455,z2,z3,z329,z5]),(0,[z0,z1,z2,z3,z1234,z5]),(0,[z0,z1235,z1,z2,z3,z5]),(0,[z0,z1,z50,z302,z3,z5])]],
   [[(0,[z0,z1,z223,z2,z1059,z5]),(0,[z0,z1,z2,z3,z1236,z5]),(0,[z0,z1237,z1,z2,z3,z5]),(0,[z0,z42,z1,z15,z95,z5])],[(0,[z0,z1194,z455,z2,z3,z5]),(0,[z0,z1,z636,z2,z3,z5]),(0,[z0,z1,z2,z3,z1238,z5]),(0,[z0,z1,z1239,z2,z3,z5])],[(0,[z0,z441,z283,z1,z2,z5]),(0,[z0,z1,z2,z3,z1240,z5]),(0,[z0,z1,z258,z161,z4,z5])],[(0,[z0,z1,z2,z3,z1241,z5]),(0,[z0,z38,z2,z11,z12,z5]),(0,[z84,z1,z2,z3,z187,z40]),(0,[z0,z2,z3,z4,z182,z242]),(0,[z0,z1,z1242,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1243,z1,z2,z3,z5]),(0,[z0,z159,z606,z3,z4,z5]),(0,[z31,z1,z22,z3,z131,z5]),(0,[z0,z93,z624,z2,z3,z5]),(0,[z0,z1,z2,z274,z149,z5]),(0,[z0,z80,z1,z2,z341,z5]),(0,[z0,z13,z2,z196,z3,z4])],[(0,[z1,z145,z231,z2,z3,z5]),(0,[z0,z1244,z1,z2,z3,z5]),(0,[z31,z1,z22,z3,z402,z5])],[(0,[z98,z145,z2,z3,z10,z5]),(0,[z71,z1,z231,z2,z3,z5]),(0,[z0,z1,z231,z3,z95,z5])],[(0,[z0,z119,z1,z2,z23,z5]),(0,[z0,z1,z33,z95,z5,z97]),(0,[z0,z2,z1245,z3,z5,z286])],[(0,[z37,z1,z2,z738,z4,z5]),(0,[z0,z1,z130,z3,z23,z5]),(0,[z0,z1,z2,z3,z1246,z5]),(0,[z0,z1,z33,z160,z95,z5]),(0,[z0,z1,z2,z3,z5,z1247])],[(0,[z0,z1,z2,z3,z1248,z5]),(0,[z905,z226,z0,z1,z3,z5]),(0,[z0,z1249,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1250]),(0,[z0,z1,z33,z3,z813,z5])],[(0,[z0,z1,z1251,z3,z4,z5]),(0,[z0,z1,z2,z3,z1252,z5]),(0,[z0,z1,z2,z3,z5,z1253]),(0,[z0,z1,z2,z3,z113,z271]),(0,[z1254,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z1255,z3,z5]),(0,[z0,z1,z15,z2,z1256,z5])],[(0,[z0,z1257,z1,z2,z3,z5]),(0,[z0,z1,z2,z161,z3,z82]),(0,[z0,z1,z1258,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1259,z5]),(0,[z0,z1,z33,z2,z297,z5]),(0,[z0,z1260,z1,z2,z3,z5]),(0,[z0,z91,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1261,z5])],[(0,[z0,z1262,z1,z2,z3,z5]),(0,[z0,z1,z2,z993,z12,z5]),(0,[z0,z1,z2,z3,z1263,z5]),(0,[z0,z1,z48,z2,z3,z5]),(0,[z0,z1,z639,z95,z4,z5]),(0,[z0,z1,z50,z2,z3,z5])],[(0,[z0,z1,z223,z2,z993,z5]),(0,[z0,z1,z2,z3,z23,z1264]),(0,[z0,z46,z80,z2,z3,z67]),(0,[z0,z1,z2,z17,z118,z5])],[(0,[z0,z1,z2,z3,z4,z174]),(0,[z0,z46,z122,z2,z3,z4]),(0,[z0,z1,z33,z262,z3,z5]),(0,[z0,z331,z2,z3,z5,z18])]],
   [[(0,[z0,z1265,z1,z2,z3,z5]),(0,[z0,z1266,z1,z2,z3,z5]),(0,[z1,z2,z3,z113,z238,z5]),(0,[z0,z60,z1,z2,z3,z5]),(0,[z0,z9,z2,z3,z68,z5])],[(0,[z0,z1,z2,z3,z1267,z5]),(0,[z0,z1,z1268,z2,z3,z5]),(0,[z0,z119,z1,z2,z113,z5]),(0,[z0,z1,z1269,z2,z3,z5])],[(1,[z1213,z2,z3,z4,z5]),(0,[z0,z127,z412,z1,z2,z4]),(0,[z0,z1,z1270,z2,z3,z5]),(0,[z0,z1,z239,z3,z5,z18]),(0,[z37,z1,z2,z75,z208,z5]),(0,[z0,z1,z2,z3,z1271,z5]),(0,[z0,z1,z1272,z2,z3,z5]),(0,[z0,z1,z2,z3,z1273,z5]),(0,[z0,z1,z258,z3,z305,z5]),(0,[z0,z1,z357,z3,z53,z5])],[(0,[z0,z1,z2,z3,z4,z1274]),(0,[z1275,z0,z1,z2,z3,z5]),(0,[z0,z1,z1276,z2,z3,z5])],[(0,[z0,z775,z1,z2,z3,z5]),(0,[z0,z1,z380,z3,z143,z5])],[(0,[z0,z567,z1,z2,z3,z5]),(1,[z1,z2,z3,z1277,z5]),(0,[z0,z1,z2,z3,z1278,z5]),(0,[z0,z1,z2,z3,z1279,z5])],[(0,[z0,z1,z65,z3,z630,z5]),(0,[z280,z0,z1,z2,z3,z717]),(1,[z0,z1,z3,z4,z1280]),(0,[z0,z1281,z331,z2,z3,z5]),(0,[z0,z1,z2,z3,z1282,z5])],[(0,[z0,z1,z2,z3,z1283,z5]),(0,[z0,z1,z2,z135,z759,z5]),(0,[z0,z1,z2,z1284,z4,z5]),(0,[z0,z1,z120,z130,z152,z5])],[(0,[z0,z1,z2,z3,z5,z1285]),(0,[z98,z226,z145,z3,z4,z5]),(0,[z0,z412,z1,z2,z5,z18]),(0,[z73,z21,z2,z3,z10,z5]),(0,[z37,z1,z2,z75,z5,z18]),(0,[z0,z1,z1286,z2,z3,z5]),(0,[z0,z1,z3,z5,z1287,z106])],[(0,[z0,z1,z2,z3,z5,z717]),(0,[z0,z1,z1288,z2,z535,z3]),(0,[z0,z1,z2,z3,z1289,z5]),(0,[z0,z1,z2,z1290,z3,z5]),(0,[z469,z0,z1,z2,z177,z5]),(0,[z171,z0,z1,z2,z3,z16]),(0,[z0,z1,z2,z203,z10,z5])],[(0,[z0,z93,z1,z2,z3,z5]),(0,[z0,z119,z1,z2,z5,z106]),(0,[z0,z1,z2,z3,z1291,z5]),(0,[z0,z1,z2,z3,z5,z1292]),(0,[z0,z122,z1,z15,z3,z5])],[(0,[z0,z1,z2,z3,z23,z5]),(0,[z0,z207,z1,z2,z3,z18]),(0,[z0,z1,z364,z3,z4,z232]),(0,[z0,z1,z2,z3,z329,z232]),(0,[z0,z42,z1,z481,z95,z5])],[(0,[z0,z119,z1,z15,z2,z5]),(0,[z88,z0,z141,z64,z4,z5]),(0,[z0,z159,z3,z518,z4,z5]),(0,[z0,z80,z1,z130,z3,z5])],[(0,[z0,z1,z15,z380,z3,z5]),(0,[z0,z46,z3,z4,z215,z67]),(0,[z0,z1,z2,z3,z1293,z5]),(0,[z0,z1,z125,z256,z4,z5]),(0,[z0,z1,z2,z3,z1294,z5]),(0,[z0,z1,z1295,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1296,z5]),(0,[z226,z0,z441,z1,z4,z5]),(0,[z0,z1,z2,z1297,z3,z5]),(0,[z0,z1,z1298,z2,z3,z5]),(0,[z0,z1299,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1300,z5]),(0,[z0,z1,z1301,z2,z3,z5]),(0,[z0,z1,z328,z125,z3,z5]),(0,[z0,z1,z2,z3,z1302,z5])],[(0,[z0,z1303,z1,z2,z3,z5]),(0,[z0,z1,z239,z3,z329,z5]),(0,[z0,z331,z90,z3,z4,z70]),(0,[z0,z1,z328,z3,z5,z70]),(0,[z0,z1,z357,z3,z5,z18])]],
   [[(0,[z0,z1,z2,z4,z5,z1304]),(0,[z0,z1,z2,z3,z1305,z5]),(0,[z0,z1306,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1307,z5]),(0,[z0,z1,z2,z1308,z3,z5]),(0,[z0,z80,z1,z2,z3,z551])],[(0,[z0,z102,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1309]),(0,[z0,z1,z15,z3,z456,z5]),(0,[z0,z1,z2,z3,z342,z5])],[(0,[z195,z0,z1,z2,z1104,z5])],[(0,[z0,z80,z1,z158,z3,z5]),(0,[z0,z1,z2,z1310,z4,z5]),(0,[z0,z1,z2,z3,z4,z1311]),(0,[z0,z1,z2,z1312,z23,z5]),(0,[z0,z1,z2,z113,z175,z5]),(0,[z88,z0,z535,z141,z3,z4]),(0,[z0,z1,z2,z3,z433,z5]),(0,[z0,z1,z2,z3,z1313,z5])],[(0,[z0,z1314,z127,z1,z2,z3]),(0,[z0,z1,z2,z3,z1315,z5]),(0,[z0,z2,z3,z913,z4,z5]),(0,[z0,z111,z1,z2,z3,z5]),(0,[z0,z1,z1316,z2,z3,z5])],[(0,[z88,z0,z30,z3,z4,z5]),(0,[z0,z1,z2,z3,z113,z5]),(0,[z0,z1,z1317,z2,z3,z5]),(0,[z0,z1,z2,z3,z1318,z5]),(0,[z0,z1,z2,z3,z5,z1319]),(0,[z0,z1,z211,z3,z4,z5])],[(0,[z0,z13,z2,z3,z12,z182]),(0,[z0,z1,z1320,z3,z23,z5]),(0,[z0,z1,z1321,z2,z3,z5]),(0,[z0,z46,z1,z2,z341,z4]),(0,[z416,z1,z338,z2,z3,z5]),(0,[z0,z1,z1322,z3,z4,z5]),(0,[z0,z1,z2,z3,z1323,z5])],[(0,[z226,z0,z127,z1,z3,z4]),(0,[z0,z1,z1324,z2,z3,z5]),(0,[z1,z2,z75,z3,z238,z5]),(0,[z1,z338,z2,z3,z12,z5]),(0,[z84,z80,z1,z2,z3,z40]),(0,[z280,z0,z1,z2,z3,z758]),(0,[z0,z491,z1,z95,z4,z5]),(0,[z0,z1,z2,z1325,z3,z5]),(0,[z0,z93,z2,z3,z604,z5]),(0,[z0,z558,z1,z3,z4,z70])],[(0,[z1,z2,z3,z4,z757,z105]),(0,[z88,z0,z438,z3,z4,z5]),(0,[z0,z1,z362,z3,z4,z551]),(0,[z0,z1,z2,z3,z5,z1326])],[(0,[z0,z1,z2,z3,z4,z1327]),(0,[z0,z1,z2,z95,z4,z174]),(0,[z0,z1328,z1,z2,z3,z5]),(0,[z0,z298,z2,z3,z11,z5]),(0,[z0,z1,z2,z3,z1329,z5]),(0,[z0,z1,z2,z917,z5,z18])],[(0,[z0,z1,z2,z3,z4,z1330]),(0,[z0,z93,z1,z2,z135,z5]),(0,[z0,z1,z2,z3,z1331,z5]),(0,[z0,z1,z2,z3,z5,z1332]),(0,[z195,z0,z1,z2,z64,z5]),(0,[z0,z1,z2,z3,z633,z5]),(0,[z0,z1,z2,z3,z5,z1333]),(0,[z0,z1,z191,z3,z5,z36])],[(0,[z0,z1,z123,z2,z3,z5]),(0,[z0,z1334,z2,z3,z4,z5]),(0,[z0,z1,z901,z95,z4,z5])],[(0,[z0,z102,z2,z3,z4,z174]),(0,[z0,z1,z2,z3,z1335,z5])],[(0,[z0,z103,z1,z2,z3,z5]),(0,[z0,z1,z33,z2,z3,z393]),(0,[z0,z80,z592,z2,z3,z5]),(0,[z0,z93,z1,z2,z161,z44]),(0,[z0,z1,z33,z14,z3,z77])],[(0,[z0,z1,z33,z395,z3,z5]),(0,[z0,z1336,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z106]),(0,[z0,z1,z2,z76,z23,z5]),(0,[z0,z1,z2,z175,z5,z1178]),(0,[z88,z0,z1,z328,z3,z5]),(0,[z0,z1,z2,z3,z1337,z4]),(0,[z280,z0,z147,z2,z3,z5])],[(0,[z0,z1,z2,z3,z554,z5]),(0,[z0,z127,z1,z2,z3,z18]),(0,[z0,z1,z2,z3,z4,z1338]),(0,[z0,z1,z1339,z2,z3,z5]),(0,[z56,z1,z2,z3,z10,z105]),(0,[z0,z93,z159,z66,z3,z5]),(0,[z0,z1,z2,z3,z1340,z5])]],
   [[(0,[z84,z1,z2,z3,z238,z5]),(0,[z0,z1,z2,z3,z10,z579]),(0,[z213,z1,z2,z3,z5,z106])],[(0,[z0,z1,z2,z3,z1341,z5]),(0,[z0,z1,z158,z3,z894,z5]),(0,[z0,z1,z1342,z2,z3,z5]),(0,[z0,z1,z2,z3,z1343,z5]),(0,[z0,z1,z1344,z3,z4,z5]),(0,[z94,z1,z2,z3,z12,z5]),(0,[z0,z90,z1,z498,z3,z4]),(0,[z0,z2,z3,z4,z5,z718]),(0,[z0,z1,z33,z394,z3,z5])],[(0,[z0,z207,z1,z2,z3,z10]),(0,[z73,z21,z2,z3,z467,z5]),(0,[z31,z0,z1,z328,z3,z5]),(0,[z0,z1345,z1,z2,z3,z5]),(0,[z1,z2,z3,z12,z512,z5]),(0,[z56,z1,z2,z3,z105,z106]),(0,[z0,z1,z2,z1346,z3,z5]),(0,[z0,z1,z1347,z2,z3,z5]),(0,[z0,z1,z2,z4,z5,z975]),(0,[z398,z1,z2,z3,z238,z5])],[(0,[z0,z1,z2,z3,z4,z1348]),(0,[z0,z1,z65,z2,z3,z5]),(0,[z31,z93,z1,z22,z3,z5]),(0,[z0,z1,z2,z297,z12,z5]),(0,[z0,z1,z2,z3,z492,z18])],[(0,[z71,z1,z15,z128,z3,z5]),(0,[z0,z1,z2,z3,z1349,z5]),(0,[z0,z1,z130,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1350]),(0,[z0,z1351,z1,z2,z3,z5])],[(0,[z73,z1213,z2,z3,z4,z5]),(0,[z0,z1,z1352,z2,z3,z5]),(0,[z0,z1,z1353,z2,z3,z5]),(0,[z0,z1,z14,z2,z3,z34]),(0,[z0,z1354,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z144,z5]),(0,[z0,z1355,z2,z3,z4,z5]),(1,[z1,z911,z3,z4,z5]),(0,[z0,z438,z1,z2,z3,z1356]),(0,[z0,z1,z2,z1357,z3,z5]),(0,[z0,z1,z2,z3,z182,z34]),(0,[z0,z1,z3,z4,z5,z1280])],[(0,[z0,z1,z2,z3,z1358,z5]),(0,[z0,z1,z2,z3,z5,z1359]),(0,[z0,z1,z1360,z2,z3,z5])],[(0,[z0,z1,z1361,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1362]),(0,[z0,z1363,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z430,z5]),(0,[z0,z1,z33,z595,z3,z5]),(0,[z0,z1,z50,z3,z79,z5]),(0,[z0,z1,z2,z4,z1364,z5])],[(0,[z0,z1,z2,z1365,z3,z5]),(0,[z0,z1,z2,z3,z1366,z5]),(0,[z483,z1,z184,z2,z3,z5]),(0,[z0,z90,z1,z3,z10,z70])],[(0,[z0,z1,z2,z3,z4,z1264]),(0,[z0,z1,z2,z3,z5,z1367]),(0,[z0,z1,z394,z43,z4,z5]),(0,[z0,z1,z2,z3,z1368,z5])],[(0,[z0,z1,z2,z3,z4,z1369]),(0,[z1,z2,z911,z3,z4,z5]),(0,[z1,z2,z3,z12,z525,z5]),(0,[z0,z1,z1370,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1371]),(0,[z0,z1,z1372,z2,z3,z5]),(0,[z0,z1,z2,z3,z1373,z5]),(0,[z0,z1,z2,z3,z16,z18]),(0,[z0,z1374,z1,z2,z3,z5])],[(0,[z195,z0,z91,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1375,z5]),(0,[z0,z93,z1,z239,z3,z5]),(0,[z7,z584,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z1376,z5]),(0,[z0,z1,z2,z3,z186,z18]),(0,[z0,z1,z2,z3,z5,z651])],[(0,[z0,z1377,z127,z1,z2,z3]),(0,[z0,z1,z2,z3,z1378,z5]),(0,[z1,z2,z738,z72,z4,z5]),(0,[z7,z0,z1,z258,z4,z5]),(0,[z0,z13,z288,z2,z3,z4]),(0,[z0,z1,z2,z3,z162,z5]),(0,[z0,z1,z2,z3,z5,z1379])],[(0,[z0,z1,z1380,z2,z3,z5]),(0,[z0,z283,z412,z1,z2,z5]),(0,[z88,z0,z1,z50,z3,z5]),(0,[z0,z1381,z1,z2,z3,z5]),(0,[z0,z1,z3,z813,z95,z5]),(0,[z0,z1,z2,z3,z1382,z5]),(0,[z0,z1,z2,z3,z19,z751])]],
   [[(0,[z0,z1,z2,z3,z1383,z5]),(0,[z0,z46,z2,z3,z23,z67]),(0,[z0,z122,z1,z3,z23,z5]),(0,[z0,z1,z798,z2,z3,z5]),(0,[z0,z111,z1,z2,z3,z304])],[(0,[z0,z1,z2,z3,z1384,z5]),(0,[z0,z1,z2,z3,z1385,z5]),(0,[z0,z80,z2,z3,z233,z5]),(0,[z0,z1386,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1387,z5]),(0,[z0,z1,z120,z2,z829,z5]),(0,[z0,z1,z2,z3,z10,z493])],[(0,[z0,z283,z1,z158,z3,z5]),(0,[z0,z455,z364,z3,z4,z5]),(0,[z0,z1,z1388,z2,z3,z5]),(0,[z0,z1,z1389,z2,z3,z5]),(0,[z0,z1,z1099,z2,z3,z5])],[(0,[z0,z1,z184,z2,z1312,z5]),(0,[z0,z159,z1,z328,z3,z5]),(0,[z0,z1390,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z751,z18])],[(0,[z0,z1,z1391,z2,z3,z5]),(0,[z73,z0,z298,z2,z3,z5]),(0,[z0,z1,z2,z3,z1392,z5]),(0,[z0,z1,z2,z3,z1393,z5]),(0,[z0,z1,z1394,z362,z3,z5])],[(0,[z98,z283,z145,z2,z3,z5]),(0,[z1395,z0,z1,z2,z3,z5]),(0,[z0,z42,z1,z10,z95,z5])],[(0,[z0,z207,z80,z1,z2,z3]),(0,[z0,z127,z1,z2,z3,z10]),(0,[z0,z1,z223,z65,z3,z5]),(0,[z0,z1,z362,z291,z3,z5]),(1,[z0,z2,z3,z877,z5])],[(0,[z0,z1,z2,z3,z1396,z5]),(0,[z0,z1,z2,z589,z3,z82]),(0,[z84,z1,z2,z3,z5,z81]),(0,[z0,z80,z1,z258,z3,z5]),(0,[z0,z1,z2,z829,z17,z5])],[(0,[z0,z1213,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1397]),(0,[z1398,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1399,z5]),(0,[z0,z1,z2,z3,z457,z106]),(0,[z1400,z0,z1,z2,z3,z5]),(0,[z0,z46,z2,z3,z497,z67]),(0,[z0,z122,z1,z3,z497,z5]),(0,[z0,z1,z2,z3,z1401,z5])],[(0,[z0,z1,z2,z3,z1402,z5]),(0,[z0,z46,z1,z2,z3,z457]),(0,[z0,z1,z2,z3,z1151,z5]),(0,[z0,z1,z2,z3,z1403,z5]),(0,[z0,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1404,z5]),(0,[z0,z1,z258,z4,z5,z97]),(0,[z0,z52,z1,z258,z4,z97]),(0,[z0,z1,z1405,z2,z3,z5])],[(0,[z226,z0,z1,z3,z10,z5]),(0,[z0,z207,z1,z2,z3,z1406]),(0,[z71,z1,z128,z3,z12,z5]),(0,[z0,z80,z102,z2,z3,z5]),(0,[z0,z1,z2,z1407,z4,z5]),(0,[z0,z93,z1,z3,z268,z5])],[(0,[z0,z1,z2,z3,z1277,z5]),(0,[z0,z103,z2,z3,z182,z5]),(0,[z0,z1,z14,z3,z12,z77]),(0,[z0,z1,z33,z2,z76,z5]),(0,[z0,z52,z1,z2,z10,z97])],[(0,[z0,z1,z2,z3,z1408,z5]),(0,[z37,z0,z1,z33,z95,z5]),(0,[z0,z1409,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z35])],[(0,[z0,z207,z1,z2,z3,z23]),(0,[z0,z93,z2,z3,z702,z5]),(0,[z0,z1,z15,z2,z341,z5])],[(0,[z0,z1,z2,z3,z5,z753]),(0,[z0,z1,z15,z2,z76,z5]),(0,[z0,z1,z2,z3,z1410,z5]),(0,[z0,z1,z2,z3,z5,z186]),(0,[z0,z1,z3,z1411,z4,z5]),(0,[z0,z1,z2,z3,z5,z1412]),(0,[z0,z93,z2,z3,z645,z5]),(0,[z0,z1,z2,z3,z1413,z5])],[(0,[z0,z1,z2,z3,z5,z1414]),(0,[z0,z1,z2,z1312,z4,z5]),(0,[z0,z1,z2,z3,z1392,z174]),(0,[z0,z1,z2,z64,z12,z5]),(0,[z0,z1,z2,z3,z5,z1415]),(0,[z0,z1,z137,z3,z273,z5]),(0,[z0,z66,z749,z3,z4,z5]),(0,[z0,z1,z2,z1416,z3,z5]),(0,[z0,z90,z1,z341,z4,z70])]],
   [[(0,[z0,z1,z2,z3,z1417,z5]),(0,[z0,z438,z1,z2,z3,z12]),(0,[z0,z1,z2,z3,z5,z1418]),(0,[z0,z2,z913,z11,z4,z5]),(0,[z0,z1,z269,z2,z152,z5])],[(0,[z0,z1,z1419,z2,z3,z5]),(0,[z7,z1,z2,z72,z10,z5]),(0,[z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z487,z95,z4,z5]),(0,[z0,z2,z3,z4,z877,z5])],[(0,[z0,z51,z1,z2,z3,z5]),(0,[z98,z145,z2,z3,z23,z5]),(0,[z0,z1,z158,z3,z10,z5]),(0,[z0,z1,z2,z3,z4,z1420]),(0,[z0,z1421,z1,z2,z3,z5]),(0,[z0,z1,z1320,z3,z4,z5]),(0,[z0,z1422,z1,z2,z3,z5]),(0,[z0,z46,z1,z2,z3,z186]),(0,[z0,z2,z3,z5,z286,z1087])],[(0,[z0,z1,z1423,z2,z3,z5]),(0,[z0,z1424,z1,z2,z3,z4]),(0,[z0,z1,z2,z851,z3,z4]),(0,[z0,z1,z381,z2,z535,z3]),(0,[z0,z1,z1425,z3,z4,z5]),(0,[z982,z80,z1,z2,z3,z5])],[(0,[z0,z1,z1426,z2,z3,z5]),(0,[z0,z1,z2,z3,z67,z34]),(0,[z0,z1,z3,z1427,z4,z5]),(0,[z0,z1,z191,z2,z3,z16])],[(0,[z0,z1,z2,z1428,z4,z5]),(0,[z0,z1,z2,z3,z1429,z5]),(0,[z0,z80,z1,z3,z5,z215]),(0,[z0,z1,z2,z3,z5,z1430]),(0,[z0,z1,z125,z43,z5,z18]),(0,[z1431,z0,z331,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1432,z5]),(0,[z0,z1,z1433,z3,z4,z5]),(0,[z0,z1,z2,z1434,z4,z5]),(0,[z0,z1,z1435,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1436])],[(0,[z0,z1,z1437,z2,z3,z5]),(0,[z0,z69,z1,z2,z3,z34])],[(0,[z0,z1,z2,z341,z12,z5]),(0,[z574,z1,z2,z3,z4,z105]),(0,[z1438,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1439,z5])],[(0,[z0,z1,z3,z1440,z4,z5]),(0,[z0,z132,z2,z160,z12,z5]),(0,[z0,z90,z1,z65,z3,z5]),(0,[z0,z1,z2,z3,z1441,z5]),(0,[z0,z80,z2,z3,z536,z5])],[(0,[z0,z1,z2,z76,z4,z5]),(0,[z0,z1,z2,z3,z5,z1442]),(0,[z0,z1,z2,z3,z5,z1443]),(0,[z0,z1,z2,z3,z1444,z5]),(0,[z0,z1,z771,z3,z4,z5])],[(0,[z192,z1,z2,z3,z12,z5]),(0,[z88,z0,z141,z3,z23,z5]),(0,[z0,z1,z2,z1137,z64,z5]),(0,[z0,z1,z2,z3,z5,z1445]),(0,[z0,z1,z33,z11,z95,z5]),(0,[z0,z1,z2,z3,z4,z1006]),(0,[z1446,z0,z1,z2,z3,z5])],[(0,[z0,z207,z1,z2,z3,z4]),(0,[z0,z1,z3,z23,z5,z215]),(0,[z0,z111,z1,z2,z3,z619]),(0,[z0,z1,z2,z3,z5,z1447]),(0,[z0,z1,z1448,z2,z3,z5])],[(0,[z0,z1,z1449,z2,z3,z5]),(0,[z0,z1,z2,z3,z1450,z5]),(0,[z0,z1,z2,z1451,z3,z5])],[(0,[z0,z455,z15,z2,z3,z5]),(0,[z0,z1,z2,z161,z12,z44]),(0,[z0,z1,z2,z3,z1452,z5]),(0,[z0,z1,z2,z3,z1453,z5])],[(0,[z0,z441,z132,z2,z4,z5]),(0,[z226,z0,z207,z1,z3,z4]),(0,[z94,z21,z1,z2,z3,z5]),(0,[z0,z1454,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1455]),(0,[z0,z2,z3,z4,z5,z1112]),(0,[z0,z1,z2,z3,z89,z5]),(0,[z0,z90,z153,z1,z3,z4]),(0,[z0,z90,z1,z15,z3,z70])]],
   [[(0,[z0,z1,z2,z3,z1456,z5]),(0,[z0,z1,z3,z5,z215,z1319])],[(0,[z0,z127,z1,z2,z3,z23]),(0,[z0,z1314,z1,z2,z3,z5]),(0,[z0,z1,z1457,z2,z3,z5]),(0,[z0,z1,z322,z95,z4,z5]),(0,[z0,z1,z3,z4,z5,z215]),(0,[z1458,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1459,z4,z5]),(0,[z0,z1,z364,z43,z4,z5]),(0,[z0,z1,z473,z2,z140,z5]),(0,[z88,z0,z438,z141,z3,z4]),(0,[z0,z261,z1,z2,z255,z5])],[(0,[z0,z1,z1460,z3,z4,z5]),(0,[z0,z80,z412,z1,z2,z5]),(0,[z0,z1,z1461,z3,z4,z5]),(0,[z0,z1,z2,z3,z1462,z5]),(0,[z7,z80,z1,z2,z72,z5]),(0,[z0,z119,z1,z2,z12,z5]),(0,[z0,z1,z2,z3,z1463,z5]),(0,[z0,z1281,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1464]),(0,[z73,z21,z2,z3,z23,z5]),(0,[z0,z1,z223,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1465]),(0,[z0,z159,z66,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1466]),(0,[z0,z1,z2,z291,z3,z393]),(0,[z0,z80,z1,z3,z1411,z5]),(0,[z0,z298,z26,z2,z3,z5]),(0,[z0,z93,z1,z357,z3,z5]),(1,[z0,z46,z122,z3,z4]),(0,[z0,z1,z2,z3,z1467,z5]),(0,[z0,z331,z2,z406,z3,z5])],[(0,[z0,z1,z65,z22,z3,z5]),(0,[z7,z1,z2,z72,z470,z5]),(0,[z0,z1,z2,z203,z23,z5]),(0,[z0,z1,z2,z3,z1468,z5])],[(0,[z0,z1,z2,z3,z1469,z5]),(0,[z0,z1,z1470,z2,z3,z5]),(0,[z0,z80,z1,z2,z175,z5]),(0,[z0,z119,z1,z1471,z4,z5]),(0,[z0,z1,z2,z3,z5,z1472]),(0,[z0,z80,z560,z2,z3,z5])],[(0,[z0,z1473,z1,z3,z4,z5]),(0,[z0,z1,z1474,z2,z3,z5]),(0,[z0,z1,z2,z109,z276,z5]),(0,[z0,z42,z1,z901,z4,z5]),(0,[z0,z1,z33,z2,z3,z717]),(0,[z0,z1,z1475,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z293]),(0,[z0,z962,z2,z3,z5,z18])],[(0,[z0,z207,z1,z15,z2,z3]),(0,[z37,z1,z2,z75,z490,z5]),(0,[z0,z1,z15,z503,z3,z5]),(0,[z0,z1,z33,z2,z1201,z5])],[(0,[z98,z80,z145,z2,z3,z5]),(0,[z0,z1,z2,z3,z1030,z4]),(0,[z0,z1476,z1,z2,z3,z5]),(0,[z0,z460,z1,z95,z4,z5])],[(0,[z0,z1477,z1,z2,z3,z5]),(0,[z0,z1,z2,z410,z276,z5]),(0,[z0,z1,z2,z3,z4,z1478]),(0,[z0,z1,z164,z3,z79,z5]),(0,[z0,z1,z2,z3,z5,z1479]),(0,[z0,z1,z1480,z2,z3,z5])],[(0,[z0,z1,z2,z3,z659,z18]),(0,[z0,z1,z2,z1481,z3,z5])],[(0,[z0,z1482,z1,z2,z3,z5]),(0,[z0,z1,z911,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1483]),(0,[z0,z122,z1,z3,z4,z5]),(0,[z775,z80,z1,z2,z3,z5]),(0,[z0,z46,z2,z3,z4,z67]),(0,[z0,z1,z33,z3,z392,z5])],[(0,[z0,z1,z2,z1484,z3,z5]),(0,[z0,z1485,z1,z2,z3,z5]),(0,[z280,z0,z1,z125,z3,z5]),(0,[z0,z38,z2,z11,z5,z18]),(0,[z0,z1,z95,z4,z5,z492]),(0,[z0,z1,z2,z203,z433,z5]),(0,[z0,z1126,z2,z3,z5,z18])],[(0,[z1,z2,z3,z1486,z4,z5]),(0,[z0,z1487,z1,z2,z4,z5]),(0,[z0,z1,z2,z829,z4,z5])],[(0,[z0,z1,z1488,z2,z3,z5]),(0,[z0,z1,z3,z1226,z12,z5]),(0,[z0,z1,z2,z3,z10,z393])]],
   [[(0,[z0,z1,z2,z3,z1489,z5]),(0,[z0,z127,z1,z2,z3,z4]),(0,[z226,z0,z1,z15,z3,z5]),(0,[z0,z1,z2,z1490,z3,z5]),(0,[z0,z1,z2,z3,z1491,z5]),(0,[z0,z1,z2,z135,z10,z5]),(0,[z1,z2,z3,z1277,z4,z5]),(0,[z88,z0,z1,z164,z3,z5]),(0,[z0,z1,z33,z2,z1312,z5])],[(0,[z0,z441,z1,z158,z4,z5]),(0,[z0,z1492,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z431,z18]),(0,[z0,z1,z2,z3,z1493,z5]),(0,[z0,z80,z132,z2,z160,z5]),(0,[z0,z1,z1494,z2,z3,z5]),(0,[z0,z1,z178,z3,z78,z5])],[(0,[z1495,z0,z1,z2,z3,z5]),(0,[z192,z1,z2,z3,z1277,z5]),(0,[z0,z1,z1496,z2,z3,z5]),(0,[z366,z0,z1,z2,z201,z5]),(0,[z0,z33,z2,z3,z5,z286]),(0,[z0,z1,z2,z3,z1497,z5])],[(0,[z20,z94,z1,z2,z3,z5]),(0,[z0,z1,z2,z175,z5,z106])],[(0,[z0,z1,z2,z3,z5,z1498]),(0,[z98,z441,z145,z2,z4,z5]),(0,[z71,z1,z33,z128,z3,z5]),(0,[z0,z1,z223,z2,z135,z5]),(0,[z0,z1,z1419,z239,z3,z5]),(0,[z0,z1,z1239,z3,z268,z5]),(0,[z0,z1,z1499,z2,z3,z5])],[(0,[z0,z1,z2,z1500,z4,z5]),(0,[z0,z25,z80,z2,z3,z5]),(0,[z195,z0,z1,z380,z3,z5]),(0,[z0,z1,z33,z3,z462,z5]),(0,[z0,z1,z2,z3,z1501,z5])],[(0,[z0,z1,z2,z3,z1502,z5]),(0,[z0,z1,z2,z10,z297,z5]),(0,[z0,z1,z364,z3,z10,z5]),(0,[z0,z1,z2,z3,z1503,z5]),(0,[z0,z1,z2,z64,z5,z18]),(0,[z0,z1,z3,z1504,z4,z5]),(0,[z0,z2,z3,z342,z5,z286])],[(0,[z0,z1,z2,z3,z12,z5]),(0,[z0,z132,z455,z2,z4,z5]),(0,[z0,z1,z33,z2,z3,z232]),(0,[z0,z2,z3,z12,z5,z1112]),(0,[z0,z1,z1505,z2,z3,z5]),(0,[z0,z38,z2,z216,z11,z5]),(0,[z0,z80,z1,z2,z1506,z5])],[(0,[z0,z1,z158,z15,z3,z5]),(0,[z73,z21,z2,z3,z554,z5]),(0,[z0,z1,z2,z3,z1507,z5]),(0,[z0,z1508,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z308,z551]),(0,[z0,z1,z1509,z3,z4,z5]),(0,[z0,z1510,z1,z2,z3,z5]),(0,[z0,z1,z33,z2,z3,z758])],[(0,[z7,z1,z2,z3,z238,z5]),(0,[z0,z1,z3,z12,z5,z215]),(0,[z213,z1,z2,z3,z12,z5]),(0,[z0,z1,z1511,z2,z3,z5]),(0,[z0,z558,z1,z2,z4,z97])],[(0,[z0,z1,z15,z2,z3,z232]),(0,[z56,z93,z1,z2,z3,z105]),(0,[z0,z1,z33,z125,z95,z5])],[(0,[z0,z1377,z1,z2,z3,z5]),(0,[z56,z1,z2,z3,z23,z105]),(0,[z0,z159,z66,z3,z23,z5]),(0,[z0,z80,z2,z3,z228,z5]),(0,[z0,z331,z15,z2,z3,z5])],[(0,[z0,z127,z1,z15,z2,z3]),(0,[z0,z1,z2,z3,z1512,z5]),(0,[z0,z90,z1,z3,z4,z431]),(0,[z0,z298,z2,z3,z5,z445])],[(0,[z0,z1,z2,z3,z5,z1513]),(0,[z0,z1,z2,z3,z5,z1514]),(0,[z31,z1,z223,z22,z3,z5]),(0,[z195,z88,z0,z141,z3,z5]),(0,[z0,z1,z2,z3,z1515,z5]),(0,[z0,z80,z1,z2,z203,z5]),(0,[z0,z1,z2,z341,z251,z5])],[(0,[z98,z145,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1516]),(0,[z567,z1,z2,z3,z23,z5]),(0,[z0,z1,z2,z3,z1517,z5]),(0,[z0,z1,z2,z1518,z4,z5]),(0,[z0,z1,z15,z3,z500,z5])],[(0,[z0,z1,z33,z2,z535,z3])]],
   [[(0,[z0,z1,z123,z3,z95,z5]),(0,[z0,z1,z2,z3,z1519,z5]),(0,[z0,z1,z362,z43,z4,z5]),(0,[z0,z122,z93,z1,z3,z5]),(0,[z0,z2,z3,z5,z1112,z18])],[(0,[z0,z1,z1520,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1521]),(0,[z0,z1,z2,z3,z1522,z5])],[(0,[z0,z1,z2,z3,z1523,z5]),(0,[z0,z1,z65,z128,z3,z5]),(0,[z0,z1,z2,z3,z12,z174]),(0,[z0,z1,z164,z2,z3,z5]),(0,[z0,z2,z749,z3,z4,z5]),(0,[z0,z1,z15,z2,z535,z3]),(0,[z0,z2,z3,z4,z718,z67])],[(0,[z0,z1,z1524,z2,z3,z5]),(0,[z0,z1,z2,z3,z1525,z5]),(0,[z0,z1,z33,z2,z3,z790]),(0,[z0,z1,z258,z3,z10,z5])],[(0,[z0,z80,z127,z1,z2,z3]),(0,[z1197,z0,z122,z1,z3,z5]),(0,[z0,z1,z2,z3,z44,z34]),(0,[z0,z1,z33,z3,z143,z5]),(0,[z0,z1,z1526,z2,z3,z5])],[(0,[z0,z455,z2,z3,z4,z232]),(0,[z0,z90,z1,z3,z23,z70]),(0,[z0,z1,z1527,z2,z3,z5]),(0,[z0,z1,z2,z3,z1528,z5]),(0,[z0,z46,z476,z2,z3,z4]),(1,[z0,z2,z913,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1529]),(0,[z0,z1,z1530,z2,z3,z5]),(0,[z1531,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1532]),(0,[z0,z1,z1533,z2,z3,z5]),(0,[z0,z1,z3,z4,z1280,z70])],[(0,[z248,z1,z128,z3,z4,z5]),(0,[z88,z0,z141,z3,z4,z5]),(0,[z0,z1,z1534,z2,z3,z5]),(0,[z0,z1,z2,z3,z1535,z5])],[(0,[z0,z1,z2,z1536,z4,z5]),(0,[z0,z1,z1537,z2,z3,z5]),(0,[z1,z2,z3,z23,z12,z5]),(0,[z0,z1,z65,z3,z95,z5]),(0,[z0,z1,z2,z1506,z4,z5]),(0,[z0,z1,z2,z1538,z3,z5]),(0,[z0,z1,z2,z1539,z3,z5]),(0,[z0,z1,z1540,z2,z3,z5])],[(0,[z0,z112,z1,z2,z3,z5]),(0,[z98,z94,z1,z2,z3,z5]),(0,[z0,z1,z1541,z2,z3,z5]),(0,[z73,z93,z21,z2,z3,z5]),(0,[z0,z1542,z1,z2,z3,z5]),(0,[z0,z455,z239,z3,z4,z5]),(0,[z0,z46,z2,z3,z4,z718]),(0,[z0,z90,z1,z2,z3,z34])],[(0,[z0,z1,z364,z3,z470,z5]),(0,[z0,z1,z2,z76,z12,z5]),(0,[z0,z1,z2,z3,z5,z1543]),(0,[z0,z1,z3,z10,z5,z215]),(0,[z0,z1,z14,z593,z3,z4]),(0,[z0,z1,z178,z2,z3,z5]),(0,[z0,z1,z14,z2,z3,z16])],[(0,[z0,z90,z1,z3,z342,z70]),(0,[z0,z1,z2,z3,z4,z975])],[(0,[z0,z1,z2,z1544,z3,z5]),(0,[z0,z1,z892,z3,z4,z5]),(0,[z0,z1,z2,z3,z1545,z5])],[(0,[z0,z1,z2,z3,z1546,z5]),(0,[z0,z564,z1,z33,z3,z5]),(0,[z88,z0,z438,z2,z3,z4]),(0,[z0,z1,z33,z2,z341,z5]),(0,[z0,z90,z1,z3,z433,z70]),(0,[z0,z1,z191,z14,z3,z77])],[(0,[z0,z1,z2,z3,z1547,z5])],[(0,[z0,z1,z2,z3,z54,z5]),(0,[z0,z1,z2,z3,z1548,z5]),(0,[z0,z1,z1549,z258,z3,z5])]],
   [[(0,[z73,z21,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1550,z5])],[(0,[z226,z0,z80,z1,z3,z5]),(0,[z0,z1,z184,z125,z3,z5]),(0,[z7,z1,z2,z72,z4,z174]),(0,[z0,z1,z2,z203,z4,z5]),(0,[z0,z1,z2,z3,z53,z5])],[(0,[z181,z94,z1,z2,z3,z5]),(0,[z0,z298,z1,z2,z3,z5]),(0,[z0,z46,z2,z3,z633,z67])],[(0,[z0,z1,z33,z3,z444,z5]),(0,[z56,z119,z1,z2,z4,z105]),(0,[z0,z1,z1551,z2,z3,z5]),(0,[z0,z1,z1552,z362,z3,z5])],[(0,[z0,z1,z2,z3,z1553,z4]),(0,[z0,z102,z2,z3,z12,z5]),(0,[z0,z1,z1554,z2,z3,z5]),(0,[z0,z1,z362,z3,z10,z5]),(0,[z0,z1,z14,z3,z4,z1280]),(0,[z0,z1,z2,z3,z1555,z5])],[(0,[z0,z1,z311,z130,z3,z5])],[(0,[z31,z1,z911,z3,z4,z5]),(0,[z37,z80,z1,z2,z75,z5]),(0,[z0,z1,z2,z1556,z3,z4]),(0,[z0,z1,z2,z3,z1557,z5]),(0,[z0,z122,z1,z33,z3,z5]),(0,[z0,z1,z2,z3,z1558,z5]),(0,[z0,z1,z14,z3,z77,z651]),(0,[z0,z1064,z2,z3,z5,z18])],[(0,[z0,z441,z1,z2,z10,z5]),(0,[z0,z1559,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z1560,z5]),(0,[z0,z52,z1,z2,z23,z97]),(0,[z0,z159,z1,z50,z3,z5]),(0,[z0,z93,z1,z2,z1104,z5]),(0,[z0,z46,z653,z2,z3,z4]),(0,[z0,z13,z9,z2,z3,z5])],[(0,[z0,z103,z93,z2,z3,z5]),(0,[z0,z1,z211,z3,z12,z5]),(0,[z1,z2,z3,z4,z757,z5]),(0,[z88,z0,z91,z2,z3,z5]),(0,[z0,z1,z1561,z2,z3,z5]),(0,[z0,z1562,z1,z2,z3,z5]),(0,[z0,z1563,z1,z2,z3,z5]),(0,[z0,z1,z15,z2,z882,z5])],[(0,[z0,z93,z1,z2,z297,z5]),(0,[z0,z80,z119,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1564]),(0,[z0,z52,z1,z2,z97,z18])],[(0,[z0,z1,z1565,z2,z3,z5]),(0,[z0,z1,z2,z535,z3,z12]),(0,[z88,z0,z141,z76,z4,z5]),(0,[z0,z1,z2,z3,z934,z5])],[(0,[z0,z38,z15,z2,z11,z5]),(0,[z0,z1,z2,z3,z5,z1566])],[(0,[z0,z80,z287,z2,z3,z5]),(0,[z333,z1,z2,z3,z12,z5]),(0,[z0,z159,z15,z66,z3,z5]),(0,[z0,z1,z178,z2,z3,z34]),(0,[z0,z1,z2,z3,z251,z5]),(0,[z0,z1,z2,z1567,z3,z5]),(0,[z0,z1,z357,z3,z305,z5])],[(0,[z0,z412,z1,z158,z4,z5]),(0,[z0,z1,z2,z297,z5,z18]),(0,[z7,z1,z2,z72,z23,z5]),(0,[z0,z1,z2,z3,z187,z5]),(0,[z0,z1,z2,z3,z1568,z5]),(0,[z0,z1,z2,z3,z1569,z5]),(0,[z0,z1,z2,z3,z156,z18]),(0,[z0,z1,z2,z3,z1570,z5]),(0,[z0,z1,z1571,z2,z3,z5]),(0,[z0,z90,z1,z3,z70,z18])],[(0,[z0,z1,z158,z3,z23,z5]),(0,[z0,z455,z33,z2,z3,z5]),(0,[z0,z1,z2,z1572,z3,z5])],[(0,[z0,z1,z1573,z2,z3,z5]),(0,[z1,z2,z3,z23,z1277,z5]),(0,[z84,z1,z2,z3,z40,z18]),(0,[z0,z93,z1,z2,z64,z5]),(0,[z0,z1,z2,z3,z1574,z5]),(0,[z0,z80,z1,z125,z43,z5]),(0,[z0,z1,z1575,z2,z3,z5])]],
   [[(0,[z98,z412,z145,z2,z4,z5]),(0,[z71,z0,z1,z328,z3,z5]),(0,[z31,z1,z22,z3,z10,z5]),(0,[z0,z1,z2,z1576,z4,z5]),(0,[z0,z80,z1,z362,z3,z5]),(0,[z0,z1577,z1,z2,z3,z5]),(0,[z0,z1,z2,z1578,z4,z5]),(0,[z0,z1,z1579,z2,z3,z5]),(0,[z0,z1,z1580,z2,z3,z5]),(0,[z0,z1,z2,z1245,z3,z5])],[(0,[z0,z441,z2,z11,z4,z5]),(0,[z1,z2,z75,z738,z4,z5]),(0,[z0,z1,z3,z268,z23,z5]),(0,[z56,z1,z2,z3,z4,z757]),(0,[z0,z119,z1,z2,z1581,z5]),(0,[z0,z1,z362,z64,z4,z5]),(0,[z0,z1,z2,z3,z5,z1582])],[(0,[z0,z1583,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1584]),(0,[z0,z1,z2,z3,z1585,z5]),(0,[z0,z132,z2,z913,z4,z5]),(0,[z1431,z0,z1,z2,z3,z5]),(0,[z0,z1,z15,z3,z368,z5])],[(0,[z0,z283,z127,z1,z2,z3]),(0,[z0,z1,z1586,z2,z3,z5]),(0,[z0,z1,z3,z23,z1587,z5]),(0,[z0,z1588,z1,z2,z3,z5]),(0,[z0,z1589,z1,z2,z3,z5])],[],[(0,[z0,z1,z1590,z3,z4,z5]),(0,[z0,z1,z2,z3,z1591,z5]),(0,[z0,z1592,z102,z2,z3,z5]),(0,[z0,z1,z239,z3,z4,z232]),(0,[z0,z1,z2,z3,z5,z1593]),(0,[z0,z1,z33,z130,z3,z5]),(0,[z0,z90,z1,z3,z4,z1280]),(0,[z0,z1,z1594,z3,z10,z5])],[(0,[z98,z0,z298,z2,z3,z5]),(0,[z0,z1,z2,z4,z44,z705]),(0,[z0,z1,z2,z3,z457,z105]),(0,[z0,z1,z1595,z2,z3,z5]),(0,[z195,z0,z1,z2,z76,z5]),(0,[z0,z1,z2,z1104,z4,z5]),(0,[z0,z1,z15,z2,z1059,z5]),(0,[z0,z1,z2,z3,z1596,z5]),(0,[z0,z1,z795,z2,z10,z5])],[(0,[z98,z567,z1,z2,z3,z5]),(1,[z0,z1,z892,z3,z5]),(0,[z0,z1,z130,z3,z12,z5]),(0,[z56,z1,z2,z3,z4,z105]),(0,[z0,z1,z1597,z2,z3,z5]),(0,[z0,z1598,z1,z2,z3,z5])],[(0,[z192,z1,z2,z3,z238,z5]),(0,[z84,z1,z2,z3,z40,z234]),(0,[z0,z1,z1394,z2,z3,z5]),(0,[z0,z60,z1,z3,z95,z5]),(0,[z0,z1,z15,z130,z3,z5])],[(0,[z0,z1599,z1,z2,z3,z5]),(0,[z0,z1600,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1601]),(0,[z0,z1,z33,z2,z3,z551]),(0,[z0,z42,z93,z1,z95,z5]),(0,[z0,z264,z1,z95,z4,z5])],[(0,[z0,z1,z2,z3,z5,z788]),(0,[z0,z93,z1,z364,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1602]),(0,[z0,z1,z2,z3,z5,z1603]),(0,[z0,z1,z1604,z2,z3,z5]),(0,[z1,z2,z3,z12,z646,z5]),(0,[z88,z0,z381,z141,z3,z5]),(0,[z0,z1,z33,z3,z824,z5])],[(0,[z7,z1,z15,z2,z72,z5]),(0,[z0,z1,z2,z3,z70,z82]),(0,[z0,z1,z1605,z3,z4,z5]),(0,[z0,z1,z2,z3,z1606,z5]),(0,[z0,z1,z15,z2,z3,z551])],[(0,[z0,z1,z2,z1607,z3,z5]),(0,[z0,z471,z1,z380,z3,z5])],[(0,[z0,z20,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1608]),(0,[z0,z1,z15,z3,z824,z5])],[(0,[z0,z1,z3,z4,z5,z1609]),(0,[z0,z103,z21,z2,z3,z5]),(0,[z0,z1,z2,z1610,z3,z5]),(0,[z0,z1,z15,z2,z175,z5]),(0,[z280,z0,z1,z2,z1506,z5]),(0,[z0,z1,z3,z4,z77,z1280])]],
   [[(0,[z98,z145,z2,z3,z144,z5]),(0,[z0,z2,z3,z23,z5,z286]),(0,[z84,z1,z33,z2,z3,z40]),(0,[z0,z1,z2,z334,z3,z5]),(0,[z0,z1,z125,z334,z3,z5])],[(0,[z0,z1,z1611,z3,z4,z5]),(0,[z0,z1,z1612,z2,z3,z5]),(0,[z0,z1,z2,z3,z1613,z5]),(0,[z0,z1,z847,z2,z3,z551]),(0,[z0,z93,z91,z2,z3,z5]),(0,[z0,z1,z2,z3,z1614,z5]),(0,[z0,z90,z1,z3,z4,z70])],[(0,[z0,z1,z2,z3,z1615,z5]),(0,[z0,z1616,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1617,z5]),(0,[z0,z2,z406,z3,z5,z286])],[(0,[z84,z1,z15,z2,z3,z40]),(0,[z0,z93,z2,z3,z5,z100])],[(0,[z0,z1,z1618,z3,z4,z5]),(0,[z71,z1,z128,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z1280])],[(0,[z0,z1,z338,z2,z3,z5]),(0,[z0,z1,z2,z3,z1581,z5]),(0,[z1619,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z286]),(0,[z0,z1,z2,z3,z1620,z5]),(0,[z0,z1,z2,z3,z1621,z5]),(0,[z0,z1,z2,z3,z5,z1622])],[(0,[z0,z1,z2,z3,z329,z174]),(0,[z0,z1623,z2,z3,z4,z5]),(0,[z181,z1,z2,z3,z23,z5]),(0,[z0,z1,z892,z3,z5,z106])],[(0,[z0,z1,z2,z3,z1406,z5]),(0,[z0,z1,z2,z3,z1624,z5]),(0,[z88,z0,z141,z3,z12,z5]),(0,[z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1625,z5]),(0,[z0,z1,z2,z3,z5,z751])],[(0,[z0,z1,z2,z1626,z3,z4]),(0,[z0,z1,z2,z3,z1627,z5])],[(0,[z0,z1,z2,z3,z10,z232]),(0,[z0,z1,z2,z3,z1628,z5]),(0,[z0,z1,z2,z3,z1629,z5]),(0,[z0,z1,z33,z391,z3,z5]),(0,[z0,z13,z15,z2,z3,z182]),(0,[z0,z1,z50,z14,z3,z5])],[(0,[z0,z1,z3,z4,z5,z1630]),(0,[z0,z1631,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1632,z5]),(0,[z0,z93,z1,z2,z3,z393]),(0,[z0,z93,z1,z14,z3,z77]),(0,[z0,z1,z2,z17,z255,z5])],[(0,[z0,z1633,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1287]),(0,[z0,z1,z2,z3,z23,z393]),(0,[z0,z1,z2,z3,z5,z1634]),(0,[z0,z1,z2,z3,z202,z18]),(0,[z0,z93,z2,z3,z877,z5]),(0,[z0,z1,z2,z1635,z3,z4]),(0,[z0,z331,z33,z2,z3,z5])],[(0,[z0,z1,z2,z1636,z4,z5]),(0,[z0,z1,z2,z135,z23,z5]),(0,[z0,z1,z2,z3,z1637,z5]),(0,[z0,z93,z1,z1638,z3,z5]),(0,[z0,z1,z2,z3,z10,z634])],[(0,[z0,z1,z2,z3,z5,z1639]),(0,[z0,z1,z239,z3,z10,z5]),(0,[z88,z0,z9,z2,z3,z5]),(0,[z0,z1,z2,z3,z1640,z5]),(0,[z0,z80,z60,z2,z3,z5])],[(0,[z0,z1,z1641,z2,z3,z5]),(0,[z280,z0,z1,z2,z784,z5]),(1,[z0,z749,z3,z4,z5]),(0,[z0,z122,z1,z1434,z4,z5]),(0,[z0,z1,z33,z125,z3,z5]),(0,[z0,z1,z2,z3,z1642,z5])],[(0,[z0,z1,z2,z3,z1643,z5]),(0,[z0,z1,z2,z1644,z4,z5]),(0,[z0,z1,z2,z3,z5,z1645]),(0,[z0,z1,z2,z1646,z4,z5]),(0,[z0,z159,z66,z3,z89,z5]),(0,[z0,z1,z2,z3,z4,z1647]),(0,[z0,z1,z2,z3,z1648,z5]),(0,[z0,z1,z2,z3,z393,z1156]),(0,[z0,z42,z1,z33,z95,z5]),(0,[z0,z1,z334,z3,z95,z5]),(0,[z0,z1,z211,z3,z5,z18])]],
   [[],[(0,[z0,z80,z1,z2,z3,z5]),(0,[z0,z1,z2,z1649,z4,z5]),(0,[z0,z1650,z1,z2,z3,z5]),(0,[z0,z93,z539,z2,z3,z5]),(0,[z0,z1,z2,z3,z1651,z5]),(0,[z0,z1,z2,z3,z1652,z5]),(0,[z0,z1,z2,z1653,z3,z5]),(0,[z0,z1,z2,z3,z1654,z5]),(0,[z0,z1,z2,z3,z1655,z5]),(0,[z0,z1,z2,z3,z1656,z5])],[(0,[z0,z1,z2,z3,z1657,z5]),(0,[z0,z1,z2,z3,z1658,z5]),(0,[z0,z1,z364,z3,z23,z5]),(1,[z0,z1,z2,z3,z717]),(0,[z0,z1,z2,z3,z5,z1659]),(0,[z0,z1,z2,z341,z5,z18])],[(0,[z0,z1,z1660,z2,z3,z5]),(0,[z0,z412,z1,z2,z10,z5]),(0,[z37,z1,z2,z75,z10,z5]),(0,[z0,z132,z2,z160,z5,z18]),(0,[z0,z52,z1,z2,z4,z97])],[(0,[z0,z1,z2,z3,z238,z5]),(0,[z0,z1,z2,z3,z1661,z5]),(0,[z0,z650,z2,z11,z4,z5]),(0,[z0,z1,z1662,z2,z3,z5])],[(0,[z1,z911,z128,z3,z4,z5]),(0,[z0,z1,z2,z1663,z3,z5]),(0,[z1,z2,z663,z3,z23,z5]),(0,[z0,z119,z93,z1,z2,z5]),(0,[z0,z1,z291,z3,z268,z5]),(0,[z0,z1,z2,z3,z5,z1664]),(0,[z0,z90,z93,z1,z3,z70]),(0,[z0,z122,z1,z1578,z4,z5])],[(0,[z98,z145,z2,z3,z54,z5]),(0,[z0,z1665,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z8])],[(0,[z0,z1666,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1667,z5]),(0,[z0,z42,z1,z95,z23,z5]),(0,[z0,z1,z2,z1090,z23,z5]),(0,[z0,z1,z3,z868,z4,z5]),(0,[z0,z1,z2,z1668,z3,z5])],[(0,[z0,z1,z1669,z2,z3,z5]),(0,[z0,z1,z2,z3,z1670,z5]),(0,[z56,z1,z2,z3,z113,z105]),(0,[z0,z159,z1,z164,z3,z5]),(0,[z0,z1,z3,z915,z5,z215]),(0,[z0,z1,z14,z3,z254,z77])],[(0,[z7,z1,z2,z72,z4,z5]),(0,[z0,z1671,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1672,z5]),(0,[z0,z1,z2,z3,z5,z1673]),(0,[z0,z132,z2,z160,z4,z393]),(0,[z0,z80,z1,z2,z784,z5]),(0,[z0,z1,z2,z3,z5,z1674]),(0,[z0,z1,z2,z17,z276,z5]),(0,[z0,z1,z2,z161,z44,z35])],[(0,[z0,z1,z158,z3,z4,z5]),(0,[z0,z1,z2,z3,z997,z232]),(0,[z0,z1,z1675,z2,z3,z5]),(0,[z0,z1,z2,z3,z10,z568]),(0,[z0,z1,z357,z3,z10,z5])],[(0,[z0,z1,z184,z2,z3,z788]),(0,[z0,z1,z892,z2,z3,z5]),(0,[z0,z438,z1,z2,z3,z18]),(0,[z0,z1,z2,z3,z587,z18]),(0,[z0,z1,z3,z5,z1287,z18])],[(0,[z0,z455,z2,z43,z4,z5]),(0,[z0,z80,z1,z2,z3,z174])],[(0,[z0,z1,z2,z3,z1676,z5]),(0,[z0,z1,z2,z3,z470,z232]),(0,[z0,z1,z2,z3,z1677,z5]),(0,[z508,z1,z2,z3,z23,z5]),(0,[z0,z119,z1,z2,z5,z18]),(0,[z0,z1,z3,z268,z4,z5]),(0,[z0,z1,z2,z3,z527,z18])],[(0,[z0,z1,z2,z3,z232,z18]),(0,[z0,z1,z2,z3,z1678,z5]),(0,[z1,z2,z3,z5,z81,z106]),(0,[z0,z1,z3,z1679,z4,z5])],[(0,[z0,z1,z2,z3,z1680,z5]),(0,[z0,z1,z258,z3,z23,z5]),(0,[z0,z1,z33,z3,z522,z5]),(0,[z0,z1,z1471,z3,z4,z5]),(0,[z0,z1,z2,z620,z3,z18]),(0,[z0,z1,z2,z3,z5,z1681])]],
   [[(0,[z0,z1,z1524,z364,z3,z5]),(0,[z0,z1,z1682,z2,z3,z5]),(0,[z0,z119,z1,z2,z4,z44]),(0,[z0,z1,z33,z258,z3,z5]),(0,[z0,z1,z2,z3,z1683,z5]),(0,[z0,z1,z1684,z2,z3,z5])],[(0,[z71,z1,z277,z128,z3,z5]),(0,[z0,z80,z1,z2,z135,z5]),(0,[z0,z1,z892,z3,z5,z105]),(0,[z88,z0,z1,z380,z3,z5]),(0,[z0,z1,z1685,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1686])],[(0,[z0,z1,z3,z12,z5,z1287]),(0,[z0,z1,z2,z3,z5,z1687]),(0,[z0,z1,z15,z258,z3,z5])],[(0,[z0,z1,z2,z3,z1688,z5]),(0,[z0,z51,z21,z2,z3,z5]),(0,[z31,z1,z22,z297,z4,z5]),(0,[z0,z80,z455,z2,z3,z5]),(0,[z0,z1,z269,z348,z2,z5])],[(0,[z0,z1,z2,z3,z4,z1689]),(0,[z0,z1690,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1691]),(0,[z0,z1,z2,z530,z276,z5])],[(0,[z0,z1,z1692,z2,z3,z5]),(0,[z1,z231,z22,z2,z3,z5]),(0,[z0,z1693,z2,z3,z4,z5]),(0,[z0,z1,z1461,z3,z12,z5]),(0,[z0,z80,z159,z66,z3,z5])],[(0,[z0,z1694,z2,z3,z4,z5]),(0,[z0,z159,z66,z3,z12,z5]),(0,[z1695,z0,z1,z3,z4,z5]),(0,[z88,z0,z33,z141,z3,z5]),(0,[z0,z1,z2,z43,z4,z551]),(0,[z0,z1,z120,z211,z152,z5]),(0,[z0,z1,z2,z466,z134,z5])],[(0,[z0,z1,z2,z3,z4,z1696]),(0,[z0,z1,z2,z3,z1697,z5]),(0,[z0,z9,z2,z3,z5,z67]),(0,[z0,z1,z2,z3,z5,z1698])],[(0,[z226,z0,z1,z3,z23,z5]),(0,[z0,z1,z1638,z3,z4,z5]),(0,[z0,z46,z93,z2,z3,z67])],[(0,[z98,z1213,z2,z3,z4,z5]),(0,[z31,z80,z1,z22,z3,z5]),(0,[z88,z0,z15,z141,z3,z5])],[(0,[z0,z1,z2,z3,z208,z5]),(0,[z1699,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z81]),(0,[z0,z1,z2,z3,z5,z1700]),(0,[z0,z119,z1,z33,z2,z5]),(0,[z88,z0,z1,z2,z3,z717]),(0,[z0,z38,z33,z2,z11,z5]),(0,[z0,z1701,z1,z2,z3,z5]),(0,[z0,z90,z1,z33,z3,z70])],[(0,[z0,z159,z33,z66,z3,z5]),(0,[z0,z1,z2,z3,z1702,z5]),(0,[z0,z91,z66,z2,z3,z5]),(0,[z0,z80,z1,z211,z3,z5]),(0,[z0,z80,z2,z332,z3,z5]),(0,[z982,z1,z33,z2,z3,z5]),(0,[z0,z1703,z1,z2,z3,z5])],[(0,[z0,z1,z2,z4,z5,z736]),(0,[z0,z1,z1704,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1705]),(0,[z0,z1,z846,z3,z4,z5]),(0,[z0,z1,z2,z1706,z3,z5]),(0,[z1,z2,z3,z4,z5,z1707]),(0,[z0,z90,z1,z2,z3,z16]),(0,[z0,z2,z3,z10,z5,z286]),(0,[z0,z1,z3,z4,z5,z1708])],[(0,[z0,z46,z2,z3,z12,z67]),(0,[z0,z122,z1,z3,z12,z5]),(0,[z0,z1,z178,z3,z95,z5]),(0,[z0,z1,z1709,z2,z3,z5])]],
   [[(0,[z0,z283,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1710,z4]),(0,[z0,z455,z2,z3,z10,z5]),(0,[z0,z1,z362,z3,z23,z5]),(0,[z0,z1,z2,z3,z1711,z5]),(0,[z0,z1,z1712,z2,z3,z5]),(0,[z0,z1,z2,z3,z1713,z5]),(0,[z0,z60,z66,z2,z3,z5]),(0,[z0,z1,z2,z291,z3,z551])],[(0,[z0,z1,z2,z3,z5,z18]),(0,[z0,z1,z2,z1714,z4,z5]),(0,[z0,z1,z2,z3,z5,z82]),(0,[z0,z90,z1,z3,z12,z70]),(0,[z0,z1715,z1,z2,z3,z5]),(0,[z0,z1,z1716,z2,z3,z5]),(0,[z0,z1,z2,z3,z1717,z5]),(0,[z0,z1,z15,z3,z5,z215])],[(0,[z0,z1,z231,z125,z3,z5]),(0,[z0,z26,z2,z3,z5,z100])],[(0,[z0,z441,z1,z2,z23,z5]),(0,[z0,z1,z223,z2,z297,z5]),(0,[z1,z2,z3,z1277,z12,z5]),(0,[z0,z1,z2,z1166,z3,z5]),(0,[z0,z1,z2,z3,z1356,z5]),(0,[z0,z1,z1718,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1719])],[(0,[z0,z1,z2,z3,z4,z1720]),(0,[z21,z1213,z2,z3,z4,z5]),(0,[z0,z1,z2,z1721,z4,z5]),(0,[z0,z80,z1,z239,z3,z5]),(0,[z0,z52,z1,z2,z4,z174]),(0,[z0,z1,z1288,z2,z3,z5]),(0,[z0,z1,z2,z1722,z3,z5]),(0,[z0,z1,z910,z2,z3,z5]),(0,[z0,z1,z2,z379,z276,z5])],[(0,[z0,z46,z1,z2,z3,z82]),(0,[z56,z1,z2,z3,z105,z18]),(0,[z0,z570,z2,z160,z4,z5]),(0,[z0,z1,z125,z43,z170,z5]),(0,[z0,z2,z3,z5,z18,z960])],[(0,[z0,z1,z2,z3,z4,z1723]),(0,[z7,z102,z2,z72,z4,z5]),(0,[z181,z1,z2,z3,z1277,z5]),(0,[z0,z1,z3,z4,z77,z553]),(0,[z0,z159,z1,z380,z3,z5]),(0,[z0,z1,z2,z913,z4,z5]),(0,[z0,z1724,z1,z2,z3,z5]),(0,[z0,z1,z50,z178,z3,z5]),(0,[z0,z1,z2,z161,z312,z44])],[(0,[z0,z1,z2,z3,z1725,z5]),(0,[z0,z1726,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z393]),(0,[z0,z1,z2,z3,z5,z1727]),(0,[z0,z1,z2,z1256,z4,z5]),(0,[z0,z944,z2,z3,z4,z5]),(0,[z0,z1,z2,z530,z5,z257])],[(0,[z0,z1,z2,z135,z4,z5]),(0,[z0,z1,z125,z135,z4,z5]),(0,[z0,z1,z184,z2,z3,z859]),(0,[z0,z1,z2,z1500,z12,z5]),(0,[z0,z1,z2,z3,z23,z1728]),(0,[z0,z1,z2,z1186,z4,z5]),(0,[z0,z1,z2,z3,z1729,z5]),(0,[z0,z2,z873,z3,z10,z5])],[(0,[z0,z1,z2,z4,z44,z174]),(0,[z0,z1,z15,z362,z3,z5]),(0,[z0,z1,z33,z161,z95,z5])],[(0,[z0,z1,z2,z3,z5,z1730]),(0,[z0,z1,z2,z3,z5,z234]),(0,[z280,z0,z1,z371,z3,z5]),(0,[z0,z1,z2,z3,z877,z5]),(0,[z0,z13,z1,z2,z3,z186]),(0,[z1731,z1,z2,z3,z4,z5])],[(0,[z0,z1,z3,z4,z1587,z5]),(0,[z0,z1732,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1733,z5]),(0,[z0,z1,z2,z3,z1734,z5]),(0,[z0,z1,z2,z3,z4,z1735]),(0,[z0,z1,z2,z3,z10,z551]),(0,[z0,z1,z125,z610,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1736]),(0,[z31,z1,z22,z3,z23,z5]),(0,[z7,z1,z33,z2,z72,z5])],[(0,[z0,z1,z2,z3,z5,z1737]),(0,[z0,z1,z2,z3,z5,z1738]),(0,[z0,z1,z2,z3,z237,z5]),(0,[z0,z1,z328,z2,z3,z5]),(0,[z0,z1,z2,z3,z1739,z5])],[(0,[z0,z1,z364,z3,z4,z5]),(0,[z0,z1,z2,z1740,z4,z5]),(0,[z0,z1,z2,z3,z329,z5]),(0,[z0,z1,z2,z3,z1741,z5]),(0,[z0,z1,z2,z3,z1742,z5]),(0,[z0,z132,z362,z160,z4,z5])],[(0,[z0,z1,z1743,z3,z4,z5]),(0,[z37,z1,z2,z4,z411,z5]),(0,[z0,z1,z33,z2,z175,z5]),(0,[z704,z1,z2,z3,z4,z40]),(0,[z280,z775,z1,z2,z3,z5]),(0,[z0,z52,z1,z15,z2,z97])]],
   [[(0,[z0,z1,z2,z3,z131,z5]),(0,[z1,z627,z2,z3,z12,z5]),(0,[z0,z1744,z1,z2,z3,z5]),(0,[z195,z0,z1,z2,z882,z5]),(0,[z88,z0,z653,z3,z4,z5]),(0,[z0,z1745,z1,z2,z3,z5]),(0,[z1746,z0,z1,z2,z3,z5])],[(0,[z98,z145,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z402,z5]),(0,[z0,z1,z2,z1649,z12,z5]),(0,[z0,z438,z1,z2,z3,z907]),(0,[z0,z217,z93,z2,z3,z5]),(0,[z0,z1,z937,z2,z3,z5])],[(0,[z0,z441,z127,z1,z2,z4]),(0,[z0,z1,z795,z2,z23,z5]),(0,[z84,z1,z2,z3,z10,z40]),(0,[z0,z1,z2,z3,z250,z5]),(0,[z0,z1,z3,z4,z5,z1747])],[(0,[z0,z1,z2,z3,z5,z1748]),(0,[z0,z1,z2,z1090,z4,z5]),(0,[z0,z1,z2,z1713,z175,z5]),(0,[z0,z42,z1,z95,z4,z5]),(0,[z0,z1,z125,z406,z3,z5]),(0,[z0,z1,z2,z406,z3,z5]),(0,[z0,z1749,z1,z2,z3,z5])],[(0,[z600,z145,z2,z3,z4,z5]),(0,[z0,z1,z2,z1750,z4,z5]),(0,[z0,z1,z2,z3,z1751,z5]),(0,[z0,z455,z2,z3,z470,z5]),(0,[z483,z1,z2,z3,z23,z5]),(0,[z84,z1,z2,z3,z442,z40]),(0,[z0,z1,z2,z76,z5,z18]),(1,[z0,z1,z901,z4,z5]),(0,[z0,z1,z2,z3,z254,z5]),(0,[z0,z1752,z1,z2,z3,z5])],[(0,[z0,z1,z2,z12,z5,z736]),(0,[z280,z0,z60,z2,z3,z5]),(0,[z0,z1,z2,z1753,z3,z5])],[(0,[z0,z1,z2,z3,z1754,z5]),(0,[z0,z298,z2,z3,z5,z67])],[(0,[z98,z158,z145,z3,z4,z5]),(0,[z1,z1213,z2,z3,z4,z5]),(0,[z0,z1,z3,z1755,z4,z5]),(0,[z0,z1,z2,z3,z5,z1756]),(0,[z112,z567,z1,z2,z3,z5]),(0,[z37,z1,z2,z511,z4,z5]),(0,[z0,z1,z1552,z2,z3,z5]),(0,[z0,z1,z15,z2,z993,z5])],[(0,[z0,z1757,z1,z2,z3,z5]),(0,[z0,z1,z2,z1758,z3,z5]),(0,[z0,z1,z1759,z2,z3,z5]),(0,[z0,z80,z2,z359,z3,z5])],[(0,[z0,z1,z2,z3,z1760,z5]),(0,[z0,z1,z364,z3,z4,z174]),(0,[z0,z1,z2,z3,z232,z1761]),(0,[z1762,z0,z1,z3,z4,z5]),(0,[z37,z375,z1,z2,z4,z5]),(0,[z280,z0,z1,z2,z3,z5]),(0,[z280,z982,z1,z2,z3,z5]),(0,[z0,z13,z33,z2,z3,z182]),(0,[z0,z1,z130,z152,z3,z5])],[(0,[z84,z1,z2,z3,z4,z757]),(0,[z0,z1,z2,z1763,z3,z5]),(0,[z0,z1,z2,z3,z5,z1764]),(0,[z0,z1,z2,z10,z1090,z5])],[(0,[z0,z207,z303,z1,z2,z3]),(0,[z0,z1,z2,z3,z457,z18]),(0,[z0,z119,z1,z833,z4,z5]),(0,[z0,z1,z2,z3,z155,z5]),(0,[z1,z2,z3,z4,z5,z1765]),(0,[z0,z132,z2,z160,z308,z5]),(0,[z0,z1,z1766,z3,z4,z5]),(0,[z0,z1,z258,z3,z4,z5]),(0,[z0,z90,z1,z203,z4,z70])],[(0,[z0,z1,z1767,z2,z3,z5]),(0,[z0,z1,z1768,z3,z4,z5])],[(0,[z0,z1,z3,z268,z12,z5]),(0,[z0,z438,z1,z2,z3,z23]),(0,[z0,z749,z141,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1769]),(0,[z0,z298,z93,z2,z3,z5]),(0,[z0,z331,z2,z3,z10,z5])],[(0,[z0,z102,z2,z3,z5,z18]),(0,[z0,z1770,z1,z2,z3,z5]),(0,[z0,z1,z909,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1771])],[(0,[z0,z1772,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1773,z5]),(0,[z0,z1,z892,z3,z12,z5]),(0,[z0,z1,z1774,z2,z3,z5]),(0,[z0,z1,z120,z2,z152,z5]),(0,[z0,z1,z2,z3,z312,z5])]],
   [[(0,[z0,z103,z145,z2,z3,z5]),(0,[z0,z1,z2,z3,z1775,z5]),(0,[z0,z1,z125,z43,z10,z5]),(0,[z0,z1,z33,z2,z1506,z5]),(0,[z0,z1,z2,z3,z5,z1776])],[(0,[z71,z1,z128,z3,z99,z5]),(0,[z71,z93,z1,z128,z3,z5]),(0,[z0,z374,z1,z2,z3,z18]),(0,[z0,z1,z2,z3,z1777,z5]),(0,[z0,z13,z1,z2,z341,z4]),(0,[z0,z1,z2,z3,z1778,z5]),(0,[z0,z1,z2,z3,z10,z436])],[(0,[z0,z303,z1,z158,z3,z5]),(0,[z0,z1,z2,z3,z5,z1779]),(0,[z0,z1,z2,z3,z1780,z5]),(0,[z0,z1,z2,z1119,z4,z5])],[(0,[z226,z0,z303,z1,z3,z5]),(0,[z73,z21,z2,z3,z12,z5]),(0,[z0,z2,z3,z4,z5,z1781]),(0,[z0,z1,z2,z3,z735,z5]),(0,[z0,z1,z2,z3,z4,z1782]),(0,[z0,z1,z2,z3,z4,z1783]),(0,[z0,z92,z1,z2,z118,z5]),(0,[z0,z1,z3,z95,z5,z34]),(0,[z0,z1,z1322,z3,z5,z18])],[(0,[z0,z1784,z2,z3,z4,z5]),(0,[z71,z1,z911,z3,z4,z5]),(0,[z0,z1,z2,z203,z12,z5])],[(0,[z226,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z1785,z4,z5]),(0,[z0,z1,z2,z3,z23,z232]),(0,[z0,z2,z3,z877,z233,z5]),(0,[z0,z1,z2,z3,z318,z18])],[(0,[z0,z1,z2,z3,z4,z1786]),(0,[z0,z1,z2,z3,z1787,z5]),(0,[z0,z1,z33,z2,z203,z5]),(1,[z0,z1,z3,z824,z5]),(0,[z0,z1788,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z1747,z18])],[(0,[z0,z1,z1789,z2,z3,z5])],[(0,[z567,z21,z1,z2,z3,z5]),(0,[z0,z1,z364,z95,z4,z5]),(1,[z1,z2,z738,z4,z5]),(0,[z0,z1,z2,z193,z3,z106]),(0,[z0,z1,z2,z3,z1790,z5])],[(0,[z0,z1791,z1,z2,z3,z5]),(0,[z0,z1,z15,z2,z203,z5]),(0,[z0,z1,z1549,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1792]),(0,[z0,z93,z13,z2,z3,z182]),(0,[z0,z1,z1793,z2,z3,z5])],[(0,[z0,z102,z364,z3,z4,z5]),(0,[z0,z102,z2,z3,z329,z5]),(0,[z0,z1,z2,z3,z5,z1794]),(0,[z0,z1,z15,z439,z3,z5])],[(0,[z1495,z226,z0,z1,z3,z5]),(0,[z0,z1,z2,z3,z1795,z5]),(0,[z0,z1,z2,z3,z5,z1761]),(0,[z0,z1,z362,z3,z4,z5]),(0,[z0,z438,z1,z2,z3,z4]),(0,[z1796,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1797,z3,z5]),(0,[z0,z1,z2,z185,z3,z5]),(0,[z0,z1,z2,z1798,z3,z5]),(0,[z0,z1,z2,z1799,z3,z5]),(0,[z0,z1,z2,z3,z1800,z5])],[(0,[z0,z1,z2,z3,z5,z1801]),(0,[z0,z1,z125,z3,z5,z34]),(0,[z0,z1,z2,z3,z5,z34])],[(0,[z0,z1,z1802,z2,z3,z5]),(0,[z0,z441,z1,z2,z4,z5]),(0,[z0,z412,z1,z2,z23,z5]),(0,[z0,z1,z135,z95,z4,z5]),(0,[z37,z1,z2,z75,z23,z5]),(0,[z0,z1,z2,z3,z1803,z5]),(0,[z0,z1804,z1,z2,z3,z5]),(0,[z0,z1,z1805,z2,z3,z5])]],
   [[(0,[z37,z0,z1,z258,z4,z5]),(0,[z0,z1,z2,z3,z457,z40]),(0,[z0,z2,z3,z12,z5,z286]),(1,[z88,z0,z438,z3,z4]),(0,[z0,z1806,z1,z2,z4,z5]),(0,[z0,z122,z3,z4,z182,z5])],[(0,[z0,z207,z93,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z1807]),(0,[z0,z1,z130,z3,z5,z18]),(1,[z0,z1,z2,z4,z975])],[(0,[z71,z1,z123,z128,z3,z5]),(0,[z0,z1,z2,z3,z1808,z5]),(0,[z0,z484,z1,z2,z352,z5]),(0,[z0,z2,z3,z83,z877,z5]),(0,[z0,z13,z2,z3,z4,z642])],[(0,[z0,z1,z2,z3,z1809,z5]),(0,[z0,z1810,z1,z2,z3,z5]),(0,[z0,z1,z3,z807,z268,z5]),(0,[z0,z1,z481,z3,z79,z5])],[(0,[z0,z1,z2,z3,z5,z1811]),(0,[z0,z1,z239,z3,z470,z5]),(0,[z0,z1,z2,z3,z4,z1728]),(0,[z1,z2,z3,z227,z23,z5]),(0,[z0,z1,z120,z2,z201,z5]),(0,[z246,z1,z231,z2,z3,z5]),(0,[z0,z1,z2,z3,z34,z97])],[(0,[z0,z1,z15,z2,z3,z174]),(1,[z1,z2,z3,z4,z757]),(0,[z0,z1,z1155,z2,z535,z3]),(0,[z0,z1,z2,z535,z3,z18]),(0,[z0,z1812,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1813,z5])],[(0,[z0,z207,z1,z2,z3,z1396]),(0,[z0,z1,z2,z3,z1814,z5]),(0,[z0,z1,z2,z3,z457,z5]),(0,[z0,z1,z2,z243,z3,z82]),(0,[z0,z1,z481,z33,z3,z5]),(0,[z0,z1815,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1816]),(0,[z0,z1,z2,z3,z1817,z5]),(0,[z0,z1818,z1,z2,z3,z5]),(0,[z0,z331,z80,z2,z3,z5]),(0,[z0,z80,z1,z2,z161,z44])],[(0,[z31,z1,z22,z3,z4,z5]),(0,[z0,z1,z2,z295,z3,z18]),(0,[z0,z438,z1,z15,z2,z3]),(0,[z0,z38,z2,z11,z10,z5]),(0,[z0,z1,z2,z3,z5,z304]),(0,[z0,z46,z122,z3,z4,z67]),(0,[z0,z1,z2,z1819,z3,z5]),(0,[z0,z1,z2,z3,z1820,z5]),(0,[z0,z1821,z1,z2,z3,z5])],[(0,[z0,z441,z80,z1,z2,z5]),(0,[z226,z0,z93,z1,z3,z5]),(0,[z0,z1,z1822,z3,z4,z5]),(0,[z0,z1,z2,z3,z1823,z5]),(0,[z0,z112,z51,z2,z3,z5]),(0,[z0,z1,z2,z3,z1824,z5]),(0,[z0,z1,z2,z3,z308,z5]),(0,[z0,z1,z33,z125,z255,z5])],[(0,[z0,z1,z2,z3,z1825,z5]),(0,[z0,z1,z3,z1826,z4,z5]),(0,[z56,z1,z2,z3,z12,z105]),(0,[z88,z0,z749,z3,z4,z5]),(0,[z0,z1,z1827,z2,z3,z5]),(0,[z0,z93,z1,z2,z341,z5])],[(0,[z0,z1,z2,z3,z1828,z5]),(0,[z0,z1,z2,z1829,z3,z5]),(0,[z0,z93,z1,z2,z76,z5]),(0,[z0,z1,z2,z3,z305,z5])],[(0,[z0,z1,z2,z3,z1830,z5]),(0,[z1,z223,z338,z2,z3,z5]),(0,[z0,z1592,z1,z2,z3,z5]),(0,[z1831,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1832,z3,z5]),(0,[z0,z46,z1,z2,z3,z304]),(0,[z0,z1,z2,z3,z1833,z5]),(0,[z0,z1,z3,z5,z215,z18])],[(0,[z73,z20,z21,z2,z3,z5]),(0,[z0,z1,z184,z2,z3,z5]),(0,[z629,z1,z2,z3,z23,z5]),(0,[z0,z1,z380,z2,z3,z5]),(0,[z0,z1,z1594,z3,z4,z5])],[(0,[z0,z1,z22,z2,z3,z788]),(0,[z0,z1834,z1,z2,z3,z5]),(0,[z0,z1,z795,z2,z4,z5]),(0,[z0,z1,z381,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1835,z5]),(0,[z37,z1,z33,z2,z75,z5]),(0,[z0,z1,z749,z3,z4,z5]),(0,[z1836,z1,z2,z3,z4,z5]),(0,[z0,z93,z2,z3,z5,z286]),(0,[z0,z1,z406,z3,z95,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 467) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 467).take 468) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 935).take 478) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1413).take 327) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1740)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [467, 468, 478, 327] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 88).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 184).take 87).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 271).take 81).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 352).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 441).take 71).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [88, 96, 87, 81, 89, 71] = true :=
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

end PEqualNP.Outside.L_meta_93569

theorem PEqualNP.Outside.L_meta_93569 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 4008225408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 4008225408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93569.solve